module

public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual
import TauCeti.CategoryTheory.Semisimple.Monoidal
import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Orthogonal Fusion-Subcategory Modularity and Low-Level $\mathfrak{sl}_2$ Identifications

Establishes categorical modularity for $S$-orthogonal fusion subcategories of a categorical modular
realization (`fusionSubcatProp`, `HasModularRealization.restrict`,
`ExistsModularRealization.restrict`) directly on `ObjectProperty.FullSubcategory` and `TauCeti`'s
canonical finite semisimple spherical ribbon category infrastructure, together with (Lean with
standard axioms)
Verlinde identifications of level-$1$ $\mathfrak{sl}_2$ with the semion modular fusion ring and of
the level-$3$ adjoint $\mathfrak{sl}_2$ subring $\mathrm{PSU}(2)_3$ with the Fibonacci modular
fusion ring.

## Main declarations

- Fusion subcategory support property and categorical structure: `fusionSubcatProp`,
  `instIsClosedUnderSubobjectsFusionSubcatProp`, `instIsClosedUnderQuotientsFusionSubcatProp`,
  `instContainsZeroFusionSubcatProp`, `instIsClosedUnderBinaryProductsFusionSubcatProp`,
  `instIsClosedUnderFiniteProductsFusionSubcatProp`,
  `instIsFiniteSemisimpleCategoryFusionSubcatProp`, `fusionSubcatProp_isMonoidal`,
  `fusionSubcatPropRigidCategory`, `fusionSubcatPropPivotalCategory`,
  `fusionSubcatProp_sphericalCategory`, `fusionSubcatPropBalancedCategory`,
  `fusionSubcatProp_ribbonCategory`.
- Orthogonal fusion-subcategory realization transport: `HasModularRealization.restrict`,
  `ExistsModularRealization.restrict`.
- Low-level $\mathfrak{sl}_2$ Verlinde identifications: `sl2Alcove1EquivZMod2`,
  `sl2AdjointSet1EquivBool`, `IsSl2KacPetersonRing.equivSemion`,
  `IsSl2KacPetersonRing.adjointLevel3EquivFibonacci`,
  `ExistsModularRealization.semion_of_sl2_one`,
  `ExistsModularRealization.sl2AdjointRestrict`,
  `ExistsModularRealization.fibonacci_of_sl2_three`.

## References

* Takahilo Tanaka, Yu Nakayama, *Infinitely many new renormalization group flows between
  Virasoro minimal models from non-invertible symmetries*, arXiv:2407.21353 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing
open scoped ZeroObject

universe v u

/-! ### Fusion-Subcategory Support Property and Abelian Semisimple Closure -/

section FusionSubcatAbelian

variable {I : Type*} {C : Type u} [Category.{v} C] [Abelian C]
  [TauCeti.IsFiniteSemisimpleCategory C]

/-- The object property of objects in a finite semisimple abelian category `C` whose simple
constituents all lie in a finite subset `J : Finset I` along a bijection
`e : I ≃ TauCeti.SimpleClasses C`. -/
def fusionSubcatProp (e : I ≃ TauCeti.SimpleClasses C) (J : Finset I) : ObjectProperty C :=
  fun X ↦ ∀ S : TauCeti.SimpleClasses C, TauCeti.simpleMultiplicities X S ≠ 0 → e.symm S ∈ J

/-- Definitional unfolding of `fusionSubcatProp`. -/
lemma fusionSubcatProp_iff (e : I ≃ TauCeti.SimpleClasses C) (J : Finset I) (X : C) :
    fusionSubcatProp e J X ↔
      ∀ S : TauCeti.SimpleClasses C, TauCeti.simpleMultiplicities X S ≠ 0 → e.symm S ∈ J :=
  Iff.rfl

/-- `fusionSubcatProp e J` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsFusionSubcatProp (e : I ≃ TauCeti.SimpleClasses C)
    (J : Finset I) : (fusionSubcatProp e J).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY S hS := by
    rw [← TauCeti.SimpleClasses.classOf_repr S,
      TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
    obtain ⟨g, hg⟩ := hS
    have hgf : g ≫ f ≠ 0 := fun h0 ↦ hg ((cancel_mono f).mp (by simpa using h0))
    refine hY S ?_
    rw [← TauCeti.SimpleClasses.classOf_repr S,
      TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact ⟨g ≫ f, hgf⟩

/-- `fusionSubcatProp e J` is closed under quotients. -/
instance instIsClosedUnderQuotientsFusionSubcatProp (e : I ≃ TauCeti.SimpleClasses C)
    (J : Finset I) : (fusionSubcatProp e J).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX S hS := by
    rw [← TauCeti.SimpleClasses.classOf_repr S,
      TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff,
      TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple] at hS
    obtain ⟨g, hg⟩ := hS
    have hfg : f ≫ g ≠ 0 := fun h0 ↦ hg ((cancel_epi f).mp (by simpa using h0))
    refine hX S ?_
    rw [← TauCeti.SimpleClasses.classOf_repr S,
      TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff,
      TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple]
    exact ⟨f ≫ g, hfg⟩

/-- `fusionSubcatProp e J` contains the zero object. -/
instance instContainsZeroFusionSubcatProp (e : I ≃ TauCeti.SimpleClasses C) (J : Finset I) :
    (fusionSubcatProp e J).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun S hS ↦ by simp at hS⟩

/-- `fusionSubcatProp e J` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsFusionSubcatProp (e : I ≃ TauCeti.SimpleClasses C)
    (J : Finset I) : (fusionSubcatProp e J).IsClosedUnderBinaryProducts := by
  refine ⟨fun X ⟨p⟩ ↦ ?_⟩
  have h1 : fusionSubcatProp e J (p.diag.obj ⟨WalkingPair.left⟩) := p.prop_diag_obj ⟨.left⟩
  have h2 : fusionSubcatProp e J (p.diag.obj ⟨WalkingPair.right⟩) := p.prop_diag_obj ⟨.right⟩
  have hiso : X ≅ p.diag.obj ⟨WalkingPair.left⟩ ⊞ p.diag.obj ⟨WalkingPair.right⟩ := by
    let c : BinaryFan (p.diag.obj ⟨WalkingPair.left⟩) (p.diag.obj ⟨WalkingPair.right⟩) :=
      BinaryFan.mk (p.cone.π.app ⟨.left⟩) (p.cone.π.app ⟨.right⟩)
    have hc : IsLimit c := (IsLimit.equivOfNatIsoOfIso
      (diagramIsoPair p.diag) p.cone c
      (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [c]))).toFun p.isLimit
    exact IsLimit.conePointUniqueUpToIso hc (prodIsProd _ _) ≪≫ (biprod.isoProd _ _).symm
  refine (fusionSubcatProp e J).prop_of_iso hiso.symm fun S hS ↦ ?_
  rw [TauCeti.simpleMultiplicities_biprod, add_apply] at hS
  by_cases hS1 : TauCeti.simpleMultiplicities (p.diag.obj ⟨WalkingPair.left⟩) S ≠ 0
  · exact h1 S hS1
  · push Not at hS1
    exact h2 S (by omega)

/-- `fusionSubcatProp e J` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsFusionSubcatProp (e : I ≃ TauCeti.SimpleClasses C)
    (J : Finset I) : (fusionSubcatProp e J).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- An object in `(fusionSubcatProp e J).FullSubcategory` is simple if and only if its underlying
object in `C` is simple. -/
theorem simple_fusionSubcat_iff (e : I ≃ TauCeti.SimpleClasses C) (J : Finset I)
    (A : (fusionSubcatProp e J).FullSubcategory) : Simple A ↔ Simple A.obj := by
  let P := fusionSubcatProp e J
  have _ : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  constructor
  · intro hA
    refine ⟨fun {Z} f _ ↦ ?_⟩
    let Z' : P.FullSubcategory := ⟨Z, P.prop_of_mono f A.property⟩
    let f' : Z' ⟶ A := P.homMk f
    have _ : Mono f' := P.ι.mono_of_mono_map (by simpa [f'] using ‹Mono f›)
    change IsIso (P.ι.map f') ↔ f ≠ 0
    rw [isIso_iff_of_reflects_iso f' P.ι, Simple.mono_isIso_iff_nonzero f',
      ne_eq, ne_eq, not_iff_not]
    exact ⟨fun h0 ↦ by simpa [f'] using congrArg P.ι.map h0,
      fun h0 ↦ P.ι.map_injective (by simpa [f'] using h0)⟩
  · intro hA
    have _ : Simple (P.ι.obj A) := hA
    exact P.ι.simple_of_simple_obj A

/-- Every simple representative `(e i).repr` for `i ∈ J` satisfies `fusionSubcatProp e J`. -/
theorem fusionSubcatProp_repr (e : I ≃ TauCeti.SimpleClasses C) (J : Finset I)
    {i : I} (hi : i ∈ J) : fusionSubcatProp e J (e i).repr := by
  intro S hS
  rw [TauCeti.simpleMultiplicities_simple, TauCeti.SimpleClasses.classOf_repr] at hS
  have hmem : S ∈ (Finsupp.single (e i) 1).support := Finsupp.mem_support_iff.mpr hS
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hmem), Equiv.symm_apply_apply]
  exact hi

/-- The full subcategory cut out by `fusionSubcatProp e J` is finite semisimple. -/
instance instIsFiniteSemisimpleCategoryFusionSubcatProp (e : I ≃ TauCeti.SimpleClasses C)
    (J : Finset I) :
    TauCeti.IsFiniteSemisimpleCategory (fusionSubcatProp e J).FullSubcategory where
  exists_biproduct_simples X := by
    let P := fusionSubcatProp e J
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X.obj
    let _ := hι
    let _ := hf
    let _ := hbf
    have hPf (a : ι) : P (f a) := by
      have hnz : biproduct.ι f a ≫ d.inv ≠ 0 :=
        fun h ↦ Simple.not_isZero (f a) (.of_mono_eq_zero _ h)
      have hmul : TauCeti.simpleMultiplicities X.obj (TauCeti.SimpleClasses.classOf (f a)) ≠ 0 :=
        (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff X.obj (f a)).2 ⟨_, hnz⟩
      have hmem : e.symm (TauCeti.SimpleClasses.classOf (f a)) ∈ J := X.property _ hmul
      intro S hS
      rw [TauCeti.simpleMultiplicities_simple] at hS
      have hSmem : S ∈ (Finsupp.single (TauCeti.SimpleClasses.classOf (f a)) 1).support :=
        Finsupp.mem_support_iff.mpr hS
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hSmem)]
      exact hmem
    let f' : ι → P.FullSubcategory := fun a ↦ ⟨f a, hPf a⟩
    have hf' (a : ι) : Simple (f' a) := (simple_fusionSubcat_iff e J (f' a)).2 (hf a)
    let _ : HasFiniteBiproducts P.FullSubcategory := Abelian.hasFiniteBiproducts
    have _ : PreservesBiproduct f' P.ι := preservesBiproduct_of_preservesProduct P.ι
    let iso : X ≅ ⨁ f' := P.ι.preimageIso (d ≪≫ (P.ι.mapBiproduct f').symm)
    exact ⟨ι, inferInstance, f', hf', inferInstance, ⟨iso⟩⟩

private lemma simpleMultiplicities_fullSubcategory (e : I ≃ TauCeti.SimpleClasses C)
    (J : Finset I) (X : (fusionSubcatProp e J).FullSubcategory)
    (S : TauCeti.SimpleClasses (fusionSubcatProp e J).FullSubcategory) :
    let _ : Simple S.repr.obj := (simple_fusionSubcat_iff e J S.repr).1 S.property
    TauCeti.simpleMultiplicities X S =
      TauCeti.simpleMultiplicities X.obj (TauCeti.SimpleClasses.classOf S.repr.obj) := by
  dsimp only
  let P := fusionSubcatProp e J
  let _ : Simple S.repr.obj := (simple_fusionSubcat_iff e J S.repr).1 S.property
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι
  let _ := hf
  let _ := hbf
  have hfobj (a : ι) : Simple (f a).obj := (simple_fusionSubcat_iff e J (f a)).1 (hf a)
  let _ := hfobj
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have _ : PreservesBiproduct f P.ι := preservesBiproduct_of_preservesProduct P.ι
  let d' : X.obj ≅ ⨁ fun a ↦ (f a).obj := P.ι.mapIso d ≪≫ P.ι.mapBiproduct f
  rw [TauCeti.simpleMultiplicities_apply_eq_card f d S,
    TauCeti.simpleMultiplicities_apply_eq_card (fun a ↦ (f a).obj) d'
      (TauCeti.SimpleClasses.classOf S.repr.obj)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
  conv_lhs => rw [← TauCeti.SimpleClasses.classOf_repr S]
  rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso,
    TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
  exact ⟨fun ⟨i⟩ ↦ ⟨P.ι.mapIso i⟩, fun ⟨i⟩ ↦ ⟨P.ι.preimageIso i⟩⟩

end FusionSubcatAbelian

/-! ### Full-Subcategory Duality Helpers -/

section FullSubcatMonoidalHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Right mates computed in a full monoidal subcategory agree with ambient right mates when
evaluations agree on underlying morphisms. -/
theorem rightMate_fullSubcategory {P : ObjectProperty C} [P.IsMonoidal]
    {X X' Y Y' : P.FullSubcategory}
    (pX : ExactPairing X.obj X'.obj) (pY : ExactPairing Y.obj Y'.obj)
    (qX : ExactPairing X X') (qY : ExactPairing Y Y')
    (heX : (@ExactPairing.evaluation P.FullSubcategory _ _ X X' qX).hom =
      @ExactPairing.evaluation C _ _ X.obj X'.obj pX)
    (heY : (@ExactPairing.evaluation P.FullSubcategory _ _ Y Y' qY).hom =
      @ExactPairing.evaluation C _ _ Y.obj Y'.obj pY)
    (f : X ⟶ Y) :
    (ExactPairing.rightMate qX qY f).hom = ExactPairing.rightMate pX pY f.hom := by
  refine @ExactPairing.rightHom_ext C _ _ X.obj X'.obj Y'.obj pX _ _ ?_
  have h1 := congrArg InducedCategory.Hom.hom
    (@ExactPairing.rightMate_comp_evaluation P.FullSubcategory _ _ X X' Y Y' qX qY f)
  have h2 := @ExactPairing.rightMate_comp_evaluation C _ _ X.obj X'.obj Y.obj Y'.obj pX pY f.hom
  change (ExactPairing.rightMate qX qY f).hom ▷ X.obj ≫
      (@ExactPairing.evaluation P.FullSubcategory _ _ X X' qX).hom =
    Y'.obj ◁ f.hom ≫ (@ExactPairing.evaluation P.FullSubcategory _ _ Y Y' qY).hom at h1
  rw [heX, heY] at h1
  exact h1.trans h2.symm

end FullSubcatMonoidalHelpers

/-! ### Monoidal, Braided, Rigid, Pivotal, Spherical, Balanced, and Ribbon Structures -/

section FusionSubcatModular

variable {I : Type*} [Fintype I] [DecidableEq I] {M : ModularFusionRing I}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
  [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
  {e : I ≃ TauCeti.SimpleClasses C}

/-- `fusionSubcatProp e J` is a monoidal object property whenever `J` contains `M.unit` and is
closed under fusion in `M`. -/
theorem fusionSubcatProp_isMonoidal (h : IsModularRealization M C e) {J : Finset I}
    (hunit : M.unit ∈ J) (hfusion : ∀ i ∈ J, ∀ j ∈ J, ∀ k : I, M.fusion i j k ≠ 0 → k ∈ J) :
    (fusionSubcatProp e J).IsMonoidal where
  prop_unit := by
    intro S hS
    rw [TauCeti.simpleMultiplicities_simple] at hS
    have hmem : S ∈ (Finsupp.single (TauCeti.SimpleClasses.classOf (𝟙_ C)) 1).support :=
      Finsupp.mem_support_iff.mpr hS
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hmem), ← h.map_unit,
      Equiv.symm_apply_apply]
    exact hunit
  prop_tensor X Y hX hY S hS := by
    rw [← TauCeti.SimpleClasses.classOf_repr S,
      TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
    obtain ⟨f, hf⟩ := hS
    obtain ⟨W, hW, g, jW, hg, hjW⟩ := TauCeti.exists_simple_of_nonzero_to_tensor_left hf
    let _ := hW
    obtain ⟨V, hV, g', jV, hg', hjV⟩ := TauCeti.exists_simple_of_nonzero_to_tensor_right hg
    let _ := hV
    let i := e.symm (TauCeti.SimpleClasses.classOf W)
    let j := e.symm (TauCeti.SimpleClasses.classOf V)
    let k := e.symm S
    have hi : i ∈ J :=
      hX _ ((TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff X W).2 ⟨jW, hjW⟩)
    have hj : j ∈ J :=
      hY _ ((TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff Y V).2 ⟨jV, hjV⟩)
    have hWiso : W ≅ (e i).repr := by
      simpa [i] using (TauCeti.SimpleClasses.classOfReprIso W).symm
    have hViso : V ≅ (e j).repr := by
      simpa [j] using (TauCeti.SimpleClasses.classOfReprIso V).symm
    have hnz : g' ≫ (tensorIso hWiso hViso).hom ≠ 0 :=
      fun h0 ↦ hg' ((cancel_mono (tensorIso hWiso hViso).hom).mp (by simpa using h0))
    have hmul : TauCeti.simpleMultiplicities ((e i).repr ⊗ (e j).repr) (e k) ≠ 0 := by
      have h' := (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff
        ((e i).repr ⊗ (e j).repr) S.repr).2 ⟨g' ≫ (tensorIso hWiso hViso).hom, hnz⟩
      simpa [k] using h'
    rw [h.map_fusion i j k] at hmul
    exact hfusion i hi j hj k hmul

private lemma dual_classOf_repr (h : IsModularRealization M C e) (i : I) :
    e.symm (TauCeti.SimpleClasses.classOf (e i).reprᘁ) = M.dual i := by
  let k := e.symm (TauCeti.SimpleClasses.classOf (e i).reprᘁ)
  have hkiso : (e i).reprᘁ ≅ (e k).repr := by
    simpa [k] using (TauCeti.SimpleClasses.classOfReprIso (e i).reprᘁ).symm
  have hcoev : η_ (e i).repr (e i).reprᘁ ≠ 0 :=
    TauCeti.coevaluation_ne_zero (Simple.not_isZero (e i).repr)
  have hnz : η_ (e i).repr (e i).reprᘁ ≫ (e i).repr ◁ hkiso.hom ≠ 0 :=
    fun h0 ↦ hcoev ((cancel_mono ((e i).repr ◁ hkiso.hom)).mp (by simpa using h0))
  have hmul : TauCeti.simpleMultiplicities ((e i).repr ⊗ (e k).repr) (e M.unit) ≠ 0 := by
    rw [h.map_unit, TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff]
    exact ⟨_, hnz⟩
  rw [h.map_fusion i k M.unit, M.fusion_dual i k] at hmul
  simpa using hmul

/-- `fusionSubcatProp e J` is closed under right duals whenever `J` is closed under `M.dual`. -/
theorem fusionSubcatProp_rightDual (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) {X : C} (hX : fusionSubcatProp e J X) :
    fusionSubcatProp e J (Xᘁ) := by
  intro S hS
  rw [← TauCeti.SimpleClasses.classOf_repr S,
    TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff] at hS
  obtain ⟨f, hf⟩ := hS
  obtain ⟨g, hg⟩ := TauCeti.exists_nonzero_rightDual_of_nonzero_from_simple hf
  have hgp : g ≫ (TauCeti.pivotalIsoApp X).inv ≠ 0 :=
    fun h0 ↦ hg ((cancel_mono (TauCeti.pivotalIsoApp X).inv).mp (by simpa using h0))
  have hmem : e.symm (TauCeti.SimpleClasses.classOf S.reprᘁ) ∈ J :=
    hX _ ((TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff X S.reprᘁ).2 ⟨_, hgp⟩)
  have heq : TauCeti.SimpleClasses.classOf S.reprᘁ =
      TauCeti.SimpleClasses.classOf (e (e.symm S)).reprᘁ := by
    rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    have hiso : S.repr ≅ (e (e.symm S)).repr := by rw [Equiv.apply_symm_apply]
    exact ⟨hiso.rightAdjointMate.symm⟩
  rw [heq, dual_classOf_repr h (e.symm S)] at hmem
  simpa only [M.dual_dual] using hdual _ hmem

/-- `fusionSubcatProp e J` is closed under left duals whenever `J` is closed under `M.dual`. -/
theorem fusionSubcatProp_leftDual (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) {X : C} (hX : fusionSubcatProp e J X) :
    fusionSubcatProp e J (ᘁX) :=
  (fusionSubcatProp e J).prop_of_iso (TauCeti.leftDualIsoRightDual X).symm
    (fusionSubcatProp_rightDual h hdual hX)

/-- The full monoidal subcategory cut out by `fusionSubcatProp e J` inherits a rigid structure
whenever `J` is closed under duality. -/
@[instance_reducible]
noncomputable def fusionSubcatPropRigidCategory (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal] :
    RigidCategory (fusionSubcatProp e J).FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, fusionSubcatProp_rightDual h hdual X.property⟩
      exact := ObjectProperty.exactPairingFullSubcategory X
        ⟨X.objᘁ, fusionSubcatProp_rightDual h hdual X.property⟩ }
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, fusionSubcatProp_leftDual h hdual X.property⟩
      exact := ObjectProperty.exactPairingFullSubcategory
        ⟨ᘁX.obj, fusionSubcatProp_leftDual h hdual X.property⟩ X }

private lemma fusionSubcat_eval_hom (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal]
    (X : (fusionSubcatProp e J).FullSubcategory) :
    let _ := fusionSubcatPropRigidCategory h hdual
    (ε_ X (Xᘁ)).hom = ε_ X.obj X.objᘁ :=
  ObjectProperty.exactPairingFullSubcategory_evaluation_hom X
    ⟨X.objᘁ, fusionSubcatProp_rightDual h hdual X.property⟩

private lemma fusionSubcat_coeval_hom (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal]
    (X : (fusionSubcatProp e J).FullSubcategory) :
    let _ := fusionSubcatPropRigidCategory h hdual
    (η_ X (Xᘁ)).hom = η_ X.obj X.objᘁ :=
  ObjectProperty.exactPairingFullSubcategory_coevaluation_hom X
    ⟨X.objᘁ, fusionSubcatProp_rightDual h hdual X.property⟩

/-- Right adjoint mates in `(fusionSubcatProp e J).FullSubcategory` agree with ambient right
adjoint mates on underlying morphisms. -/
theorem rightAdjointMate_fusionSubcat (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal]
    {X Y : (fusionSubcatProp e J).FullSubcategory} (f : X ⟶ Y) :
    let _ := fusionSubcatPropRigidCategory h hdual
    (fᘁ).hom = (f.hom)ᘁ := by
  let _ := fusionSubcatPropRigidCategory h hdual
  dsimp only
  rw [TauCeti.rightAdjointMate_eq_rightMate f, TauCeti.rightAdjointMate_eq_rightMate f.hom]
  exact rightMate_fullSubcategory _ _ _ _
    (fusionSubcat_eval_hom h hdual X) (fusionSubcat_eval_hom h hdual Y) f

private lemma tensor_evaluation_fusionSubcat (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal]
    (X Y : (fusionSubcatProp e J).FullSubcategory) :
    let _ := fusionSubcatPropRigidCategory h hdual
    (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom = ε_ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) := by
  let _ := fusionSubcatPropRigidCategory h hdual
  dsimp only
  have h1 : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (α_ Yᘁ Xᘁ (X ⊗ Y)).hom ≫
        Yᘁ ◁ ((α_ Xᘁ X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom) ≫ ε_ Y Yᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  have h2 : ε_ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) =
      (α_ Y.objᘁ X.objᘁ (X.obj ⊗ Y.obj)).hom ≫
        Y.objᘁ ◁ ((α_ X.objᘁ X.obj Y.obj).inv ≫ ε_ X.obj X.objᘁ ▷ Y.obj ≫ (λ_ Y.obj).hom) ≫
          ε_ Y.obj Y.objᘁ := by
    rw [ExactPairing.tensor_evaluation]; monoidal
  rw [h1, h2]
  change (α_ Y.objᘁ X.objᘁ (X.obj ⊗ Y.obj)).hom ≫
      Y.objᘁ ◁ ((α_ X.objᘁ X.obj Y.obj).inv ≫ (ε_ X Xᘁ).hom ▷ Y.obj ≫ (λ_ Y.obj).hom) ≫
      (ε_ Y Yᘁ).hom = _
  rw [fusionSubcat_eval_hom h hdual X, fusionSubcat_eval_hom h hdual Y]

/-- Naturality of the restricted pivotal isomorphism on `(fusionSubcatProp e J).FullSubcategory`. -/
theorem fusionSubcatProp_pivotalIso_naturality (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal]
    {X Y : (fusionSubcatProp e J).FullSubcategory} (f : X ⟶ Y) :
    let _ := fusionSubcatPropRigidCategory h hdual
    f ≫ ((fusionSubcatProp e J).isoMk (TauCeti.pivotalIsoApp Y.obj)).hom =
      ((fusionSubcatProp e J).isoMk (TauCeti.pivotalIsoApp X.obj)).hom ≫
        (TauCeti.doubleRightDualFunctor (fusionSubcatProp e J).FullSubcategory).map f := by
  let _ := fusionSubcatPropRigidCategory h hdual
  refine ObjectProperty.hom_ext _ ?_
  change f.hom ≫ (TauCeti.pivotalIsoApp Y.obj).hom =
    (TauCeti.pivotalIsoApp X.obj).hom ≫ ((fᘁ)ᘁ).hom
  rw [rightAdjointMate_fusionSubcat h hdual (fᘁ), rightAdjointMate_fusionSubcat h hdual f]
  exact TauCeti.pivotalIsoApp_hom_naturality f.hom

/-- Monoidality of the restricted pivotal isomorphism on
`(fusionSubcatProp e J).FullSubcategory`. -/
theorem fusionSubcatProp_pivotalIso_isMonoidal (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal] :
    let _ := fusionSubcatPropRigidCategory h hdual
    NatTrans.IsMonoidal
      (NatIso.ofComponents (F := 𝟭 (fusionSubcatProp e J).FullSubcategory)
        (G := TauCeti.doubleRightDualFunctor (fusionSubcatProp e J).FullSubcategory)
        (fun X ↦ (fusionSubcatProp e J).isoMk (TauCeti.pivotalIsoApp X.obj))
        (fun f ↦ fusionSubcatProp_pivotalIso_naturality h hdual f)).hom := by
  let P := fusionSubcatProp e J
  let _ := fusionSubcatPropRigidCategory h hdual
  refine
    { unit := ObjectProperty.hom_ext _ ?_
      tensor := fun X Y ↦ ObjectProperty.hom_ext _ ?_ }
  · have hε : (Functor.LaxMonoidal.ε (TauCeti.doubleRightDualFunctor P.FullSubcategory)).hom =
        Functor.LaxMonoidal.ε (TauCeti.doubleRightDualFunctor C) := by
      rw [TauCeti.doubleRightDualFunctor_ε, TauCeti.doubleRightDualFunctor_ε]
      have hi : ((rightDualIso (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
          exactPairingUnit).inv).hom =
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv := by
        rw [ExactPairing.rightDualIso_inv, ExactPairing.rightDualIso_inv]
        exact rightMate_fullSubcategory (RightRigidCategory.rightDual (𝟙_ C)).exact
          exactPairingUnit (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
          exactPairingUnit (fusionSubcat_eval_hom h hdual (𝟙_ P.FullSubcategory)) rfl (𝟙 _)
      have hh : ((rightDualIso (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
          exactPairingUnit).hom).hom =
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
        rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom]
        exact rightMate_fullSubcategory exactPairingUnit
          (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
          (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
          rfl (fusionSubcat_eval_hom h hdual (𝟙_ P.FullSubcategory)) (𝟙 _)
      let U₁ : P.FullSubcategory := (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).rightDual
      have hrm :
          (ExactPairing.rightMate
            (RightRigidCategory.rightDual U₁).exact
            (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
            (rightDualIso (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
              exactPairingUnit).hom).hom =
          ExactPairing.rightMate
            (RightRigidCategory.rightDual
              (RightRigidCategory.rightDual (𝟙_ C)).rightDual).exact
            (RightRigidCategory.rightDual (𝟙_ C)).exact
            (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
              exactPairingUnit).hom :=
        (rightMate_fullSubcategory
          (RightRigidCategory.rightDual (RightRigidCategory.rightDual (𝟙_ C)).rightDual).exact
          (RightRigidCategory.rightDual (𝟙_ C)).exact
          (RightRigidCategory.rightDual U₁).exact
          (RightRigidCategory.rightDual (𝟙_ P.FullSubcategory)).exact
          (fusionSubcat_eval_hom h hdual U₁)
          (fusionSubcat_eval_hom h hdual (𝟙_ P.FullSubcategory)) _).trans
          (congrArg (ExactPairing.rightMate _ _) hh)
      exact congrArg₂ (· ≫ ·) hi hrm
    rw [Functor.LaxMonoidal.id_ε, Category.id_comp]
    exact (TauCeti.pivotalIsoApp_unit_hom (C := C)).trans hε.symm
  · have hμ : (Functor.LaxMonoidal.μ (TauCeti.doubleRightDualFunctor P.FullSubcategory) X Y).hom =
        Functor.LaxMonoidal.μ (TauCeti.doubleRightDualFunctor C) X.obj Y.obj := by
      rw [TauCeti.doubleRightDualFunctor_μ, TauCeti.doubleRightDualFunctor_μ]
      have hti : ((rightDualTensorIso (Yᘁ : P.FullSubcategory) (Xᘁ : P.FullSubcategory)).inv).hom =
          (rightDualTensorIso (Y.objᘁ : C) (X.objᘁ : C)).inv := by
        refine @ExactPairing.rightHom_ext C _ _ (Y.objᘁ ⊗ X.objᘁ) ((Y.objᘁ ⊗ X.objᘁ)ᘁ)
          ((X.objᘁ)ᘁ ⊗ (Y.objᘁ)ᘁ) HasRightDual.exact _ _ ?_
        have h1 := congrArg InducedCategory.Hom.hom
          (TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation
            (Yᘁ : P.FullSubcategory) (Xᘁ : P.FullSubcategory))
        have h2 := TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation
          (Y.objᘁ : C) (X.objᘁ : C)
        change ((rightDualTensorIso (Yᘁ : P.FullSubcategory)
              (Xᘁ : P.FullSubcategory)).inv).hom ▷ (Y.objᘁ ⊗ X.objᘁ) ≫
            (ε_ ((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory))
              (((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory))ᘁ)).hom =
          (ε_ ((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory))
            ((((Xᘁ : P.FullSubcategory)ᘁ) ⊗ ((Yᘁ : P.FullSubcategory)ᘁ)))).hom at h1
        rw [fusionSubcat_eval_hom h hdual ((Yᘁ : P.FullSubcategory) ⊗ (Xᘁ : P.FullSubcategory)),
          tensor_evaluation_fusionSubcat h hdual
            (Yᘁ : P.FullSubcategory) (Xᘁ : P.FullSubcategory)] at h1
        exact h1.trans h2.symm
      have hth : ((rightDualTensorIso X Y).hom).hom = (rightDualTensorIso X.obj Y.obj).hom := by
        refine @ExactPairing.rightHom_ext C _ _ (X.obj ⊗ Y.obj) (Y.objᘁ ⊗ X.objᘁ) ((X.obj ⊗ Y.obj)ᘁ)
          inferInstance _ _ ?_
        have h1 := congrArg InducedCategory.Hom.hom
          (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X Y)
        have h2 := TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation X.obj Y.obj
        change ((rightDualTensorIso X Y).hom).hom ▷ (X.obj ⊗ Y.obj) ≫
            (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom =
          (ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ)).hom at h1
        rw [fusionSubcat_eval_hom h hdual (X ⊗ Y),
          tensor_evaluation_fusionSubcat h hdual X Y] at h1
        exact h1.trans h2.symm
      have hmate : (((rightDualTensorIso X Y).hom)ᘁ).hom =
          ((rightDualTensorIso X.obj Y.obj).hom)ᘁ :=
        (rightAdjointMate_fusionSubcat h hdual (rightDualTensorIso X Y).hom).trans
          (congrArg rightAdjointMate hth)
      exact congrArg₂ (· ≫ ·) hti hmate
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp]
    exact (TauCeti.pivotalIsoApp_tensor_hom X.obj Y.obj).trans
      (congrArg (((TauCeti.pivotalIsoApp X.obj).hom ⊗ₘ (TauCeti.pivotalIsoApp Y.obj).hom) ≫ ·)
        hμ.symm)

/-- The full subcategory cut out by `fusionSubcatProp e J` inherits a pivotal structure. -/
@[instance_reducible]
noncomputable def fusionSubcatPropPivotalCategory (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal] :
    @TauCeti.PivotalCategory (fusionSubcatProp e J).FullSubcategory _ _
      (fusionSubcatPropRigidCategory h hdual) :=
  let _ := fusionSubcatPropRigidCategory h hdual
  { pivotalIso := NatIso.ofComponents (F := 𝟭 (fusionSubcatProp e J).FullSubcategory)
      (G := TauCeti.doubleRightDualFunctor (fusionSubcatProp e J).FullSubcategory)
      (fun X ↦ (fusionSubcatProp e J).isoMk (TauCeti.pivotalIsoApp X.obj))
      (fun f ↦ fusionSubcatProp_pivotalIso_naturality h hdual f)
    pivotalIso_isMonoidal := fusionSubcatProp_pivotalIso_isMonoidal h hdual }

private lemma leftTrace_fullSubcategory (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal]
    {X : (fusionSubcatProp e J).FullSubcategory} (f : X ⟶ X) :
    let _ := fusionSubcatPropRigidCategory h hdual
    let _ := fusionSubcatPropPivotalCategory h hdual
    (TauCeti.leftTrace f).hom = TauCeti.leftTrace f.hom := by
  let _ := fusionSubcatPropRigidCategory h hdual
  let _ := fusionSubcatPropPivotalCategory h hdual
  dsimp only
  rw [TauCeti.leftTrace_eq_pivotalIsoApp f, TauCeti.leftTrace_eq_pivotalIsoApp f.hom]
  have hinv : ((TauCeti.pivotalIsoApp X).inv).hom = (TauCeti.pivotalIsoApp X.obj).inv := by
    rw [← TauCeti.pivotalIso_inv_app]; rfl
  change (η_ (Xᘁ) ((Xᘁ)ᘁ)).hom ≫ X.objᘁ ◁ ((TauCeti.pivotalIsoApp X).inv).hom ≫
      X.objᘁ ◁ f.hom ≫ (ε_ X (Xᘁ)).hom = _
  rw [fusionSubcat_coeval_hom h hdual (Xᘁ), fusionSubcat_eval_hom h hdual X, hinv]
  rfl

private lemma rightTrace_fullSubcategory (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal]
    {X : (fusionSubcatProp e J).FullSubcategory} (f : X ⟶ X) :
    let _ := fusionSubcatPropRigidCategory h hdual
    let _ := fusionSubcatPropPivotalCategory h hdual
    (TauCeti.rightTrace f).hom = TauCeti.rightTrace f.hom := by
  let _ := fusionSubcatPropRigidCategory h hdual
  let _ := fusionSubcatPropPivotalCategory h hdual
  dsimp only
  rw [TauCeti.rightTrace_eq_pivotalIsoApp f, TauCeti.rightTrace_eq_pivotalIsoApp f.hom]
  have hhom : ((TauCeti.pivotalIsoApp X).hom).hom = (TauCeti.pivotalIsoApp X.obj).hom := by
    rw [← TauCeti.pivotalIso_hom_app]; rfl
  change (η_ X (Xᘁ)).hom ≫ f.hom ▷ X.objᘁ ≫ ((TauCeti.pivotalIsoApp X).hom).hom ▷ X.objᘁ ≫
      (ε_ (Xᘁ) ((Xᘁ)ᘁ)).hom = _
  rw [fusionSubcat_coeval_hom h hdual X, fusionSubcat_eval_hom h hdual (Xᘁ), hhom]
  rfl

/-- The full subcategory cut out by `fusionSubcatProp e J` inherits a spherical structure. -/
theorem fusionSubcatProp_sphericalCategory (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal] :
    let _ := fusionSubcatPropRigidCategory h hdual
    let _ := fusionSubcatPropPivotalCategory h hdual
    TauCeti.SphericalCategory (fusionSubcatProp e J).FullSubcategory := by
  let _ := fusionSubcatPropRigidCategory h hdual
  let _ := fusionSubcatPropPivotalCategory h hdual
  refine ⟨fun {X} f ↦ ObjectProperty.hom_ext _ ?_⟩
  exact (leftTrace_fullSubcategory h hdual f).trans
    ((TauCeti.SphericalCategory.leftTrace_eq_rightTrace f.hom).trans
      (rightTrace_fullSubcategory h hdual f).symm)

/-- The full subcategory cut out by `fusionSubcatProp e J` inherits a balanced structure. -/
@[instance_reducible]
noncomputable def fusionSubcatPropBalancedCategory {J : Finset I}
    [(fusionSubcatProp e J).IsMonoidal] :
    TauCeti.BalancedCategory (fusionSubcatProp e J).FullSubcategory where
  twist := NatIso.ofComponents
    (fun X ↦ (fusionSubcatProp e J).isoMk (TauCeti.BalancedCategory.twist.app X.obj))
    (fun f ↦ ObjectProperty.hom_ext _ (TauCeti.BalancedCategory.twist.hom.naturality f.hom))
  twist_tensor X Y :=
    ObjectProperty.hom_ext _ (TauCeti.BalancedCategory.twist_tensor X.obj Y.obj)

/-- The full subcategory cut out by `fusionSubcatProp e J` inherits a ribbon structure. -/
theorem fusionSubcatProp_ribbonCategory (h : IsModularRealization M C e) {J : Finset I}
    (hdual : ∀ i ∈ J, M.dual i ∈ J) [(fusionSubcatProp e J).IsMonoidal] :
    let _ := fusionSubcatPropRigidCategory h hdual
    let _ := fusionSubcatPropBalancedCategory (e := e) (J := J)
    TauCeti.RibbonCategory (fusionSubcatProp e J).FullSubcategory := by
  let _ := fusionSubcatPropRigidCategory h hdual
  let _ := fusionSubcatPropBalancedCategory (e := e) (J := J)
  refine ⟨fun X ↦ ObjectProperty.hom_ext _ ?_⟩
  rw [rightAdjointMate_fusionSubcat h hdual]
  exact TauCeti.RibbonCategory.twist_rightDual X.obj

/-- The tensor unit of `(fusionSubcatProp e J).FullSubcategory` is simple. -/
instance instSimpleUnitFusionSubcatProp {J : Finset I} [(fusionSubcatProp e J).IsMonoidal] :
    Simple (𝟙_ (fusionSubcatProp e J).FullSubcategory) :=
  (simple_fusionSubcat_iff e J (𝟙_ (fusionSubcatProp e J).FullSubcategory)).2 inferInstance

/-- The endomorphism space of the tensor unit in `(fusionSubcatProp e J).FullSubcategory` is
finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalEndUnitFusionSubcatProp {J : Finset I}
    [(fusionSubcatProp e J).IsMonoidal] :
    FiniteDimensional ℂ
      (𝟙_ (fusionSubcatProp e J).FullSubcategory ⟶ 𝟙_ (fusionSubcatProp e J).FullSubcategory) :=
  (LinearEquiv.mk
    ⟨⟨fun f : 𝟙_ (fusionSubcatProp e J).FullSubcategory ⟶
        𝟙_ (fusionSubcatProp e J).FullSubcategory ↦ f.hom, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun g ↦ ObjectProperty.homMk g) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm.finiteDimensional

/-- Orthogonal fusion-subcategory restriction of a categorical modular realization: if `C`
realizes `M` via `e`, then `(fusionSubcatProp e J).FullSubcategory` realizes
`M.restrict J hunit hdual hfusion horthog`. -/
theorem HasModularRealization.restrict {J : Finset I}
    (h : IsModularRealization M C e) (hunit : M.unit ∈ J)
    (hdual : ∀ i ∈ J, M.dual i ∈ J)
    (hfusion : ∀ i ∈ J, ∀ j ∈ J, ∀ k : I, M.fusion i j k ≠ 0 → k ∈ J)
    (horthog : ∀ i ∈ J, ∀ j ∈ J, ∑ k ∈ J, M.sMatrix i k * star (M.sMatrix j k) =
      if i = j then ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) else 0) :
    let _ := fusionSubcatProp_isMonoidal h hunit hfusion
    let _ := fusionSubcatPropRigidCategory h hdual
    let _ := fusionSubcatPropPivotalCategory h hdual
    let _ := fusionSubcatProp_sphericalCategory h hdual
    let _ := fusionSubcatPropBalancedCategory (e := e) (J := J)
    let _ := fusionSubcatProp_ribbonCategory h hdual
    HasModularRealization (M.restrict J hunit hdual hfusion horthog)
      (fusionSubcatProp e J).FullSubcategory := by
  let P := fusionSubcatProp e J
  let _ := fusionSubcatProp_isMonoidal h hunit hfusion
  let _ := fusionSubcatPropRigidCategory h hdual
  let _ := fusionSubcatPropPivotalCategory h hdual
  let _ := fusionSubcatProp_sphericalCategory h hdual
  let _ := fusionSubcatPropBalancedCategory (e := e) (J := J)
  let _ := fusionSubcatProp_ribbonCategory h hdual
  let objOf (a : {i // i ∈ J}) : P.FullSubcategory :=
      ⟨(e a.val).repr, fusionSubcatProp_repr e J a.property⟩
  have hSimpleObj (a : {i // i ∈ J}) : Simple (objOf a) :=
    (simple_fusionSubcat_iff e J (objOf a)).2 inferInstance
  let _ := hSimpleObj
  let eJ : {i // i ∈ J} ≃ TauCeti.SimpleClasses P.FullSubcategory :=
    { toFun := fun a ↦ TauCeti.SimpleClasses.classOf (objOf a)
      invFun := fun S ↦
        let _ : Simple S.repr.obj := (simple_fusionSubcat_iff e J S.repr).1 S.property
        ⟨e.symm (TauCeti.SimpleClasses.classOf S.repr.obj),
          S.repr.property _ (by simp)⟩
      left_inv := fun a ↦ by
        apply Subtype.ext
        let _ : Simple (TauCeti.SimpleClasses.classOf (objOf a)).repr.obj :=
          (simple_fusionSubcat_iff e J _).1 inferInstance
        have hiso : (TauCeti.SimpleClasses.classOf (objOf a)).repr.obj ≅ (e a.val).repr :=
          P.ι.mapIso (TauCeti.SimpleClasses.classOfReprIso (objOf a))
        have hcl : TauCeti.SimpleClasses.classOf
            (TauCeti.SimpleClasses.classOf (objOf a)).repr.obj = e a.val := by
          rw [← TauCeti.SimpleClasses.classOf_repr (e a.val),
            TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
          exact ⟨hiso⟩
        dsimp only
        rw [hcl, Equiv.symm_apply_apply]
      right_inv := fun S ↦ by
        let _ : Simple S.repr.obj := (simple_fusionSubcat_iff e J S.repr).1 S.property
        dsimp only
        conv_rhs => rw [← TauCeti.SimpleClasses.classOf_repr S]
        rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
        have hiso : (e (e.symm (TauCeti.SimpleClasses.classOf S.repr.obj))).repr ≅ S.repr.obj := by
          rw [Equiv.apply_symm_apply]
          exact TauCeti.SimpleClasses.classOfReprIso S.repr.obj
        exact ⟨P.isoMk hiso⟩ }
  have hEndEquiv (f : 𝟙_ P.FullSubcategory ⟶ 𝟙_ P.FullSubcategory) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ P.FullSubcategory) (End.of f) =
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of f.hom) := by
    rw [TauCeti.endAlgEquivOfSimple_apply_eq_iff]
    exact ObjectProperty.hom_ext _
      (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of f.hom)).symm
  let hiso (a : {i // i ∈ J}) : (eJ a).repr.obj ≅ (e a.val).repr :=
    P.ι.mapIso (TauCeti.SimpleClasses.classOfReprIso (objOf a))
  refine ⟨eJ, ?_, fun a b c ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · change TauCeti.SimpleClasses.classOf (objOf ⟨M.unit, hunit⟩) =
      TauCeti.SimpleClasses.classOf (𝟙_ P.FullSubcategory)
    rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    have hu : (e M.unit).repr ≅ 𝟙_ C := by
      rw [h.map_unit]; exact TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)
    exact ⟨P.isoMk hu⟩
  · have hmul := simpleMultiplicities_fullSubcategory e J ((eJ a).repr ⊗ (eJ b).repr) (eJ c)
    let _ : Simple (eJ c).repr.obj := (simple_fusionSubcat_iff e J _).1 inferInstance
    have hcl : TauCeti.SimpleClasses.classOf (eJ c).repr.obj = e c.val := by
      rw [← TauCeti.SimpleClasses.classOf_repr (e c.val),
        TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
      exact ⟨hiso c⟩
    rw [hmul, hcl]
    change TauCeti.simpleMultiplicities ((eJ a).repr.obj ⊗ (eJ b).repr.obj) (e c.val) =
      M.fusion a.val b.val c.val
    rw [TauCeti.simpleMultiplicities_eq_of_iso (tensorIso (hiso a) (hiso b)),
      h.map_fusion a.val b.val c.val]
  · rw [hEndEquiv, ← TauCeti.trace_id]
    have htr : (TauCeti.trace (𝟙 (eJ a).repr)).hom = TauCeti.quantumDim (eJ a).repr.obj := by
      rw [TauCeti.trace_eq_leftTrace, leftTrace_fullSubcategory h hdual,
        ← TauCeti.trace_eq_leftTrace]
      exact TauCeti.trace_id (eJ a).repr.obj
    rw [htr, TauCeti.quantumDim_congr (hiso a)]
    exact h.map_qdim a.val
  · refine ObjectProperty.hom_ext _ ?_
    change TauCeti.BalancedCategory.twist.hom.app (eJ a).repr.obj =
      M.twist a.val • 𝟙 (eJ a).repr.obj
    have hnat := TauCeti.BalancedCategory.twist.hom.naturality (hiso a).hom
    dsimp only [Functor.id_map, Functor.id_obj] at hnat
    rw [h.map_twist a.val, Linear.comp_smul, Category.comp_id] at hnat
    have hinv := congrArg (· ≫ (hiso a).inv) hnat
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.smul_comp] using hinv.symm
  · rw [hEndEquiv]
    have hhl : (hopfLink (eJ a).repr (eJ b).repr).hom =
        hopfLink (eJ a).repr.obj (eJ b).repr.obj := by
      rw [hopfLink_def, hopfLink_def, TauCeti.trace_eq_leftTrace,
        leftTrace_fullSubcategory h hdual, ← TauCeti.trace_eq_leftTrace]
      rfl
    rw [hhl, hopfLink_eq_of_iso (hiso a) (hiso b)]
    exact h.map_sMatrix a.val b.val

end FusionSubcatModular

/-- **Orthogonal fusion-subcategory modularity**: if a modular fusion ring `M` admits a
categorical modular realization, then so does its restriction `M.restrict J hunit hdual hfusion
horthog` to any $S$-orthogonal fusion-closed subset `J`. -/
theorem ExistsModularRealization.restrict {I : Type*} [Fintype I] [DecidableEq I]
    {M : ModularFusionRing I} {J : Finset I} (hunit : M.unit ∈ J)
    (hdual : ∀ i ∈ J, M.dual i ∈ J)
    (hfusion : ∀ i ∈ J, ∀ j ∈ J, ∀ k : I, M.fusion i j k ≠ 0 → k ∈ J)
    (horthog : ∀ i ∈ J, ∀ j ∈ J, ∑ k ∈ J, M.sMatrix i k * star (M.sMatrix j k) =
      if i = j then ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) else 0)
    (h : ExistsModularRealization M) :
    ExistsModularRealization (M.restrict J hunit hdual hfusion horthog) := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, e, he⟩ := h
  let _ := fusionSubcatProp_isMonoidal he hunit hfusion
  let _ := fusionSubcatPropRigidCategory he hdual
  let _ := fusionSubcatPropPivotalCategory he hdual
  let _ := fusionSubcatProp_sphericalCategory he hdual
  let _ := fusionSubcatPropBalancedCategory (e := e) (J := J)
  let _ := fusionSubcatProp_ribbonCategory he hdual
  exact ⟨(fusionSubcatProp e J).FullSubcategory, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    HasModularRealization.restrict he hunit hdual hfusion horthog⟩

/-! ### standard Lean axioms Verlinde Identifications for Low-Level $\mathfrak{sl}_2$ -/

private lemma sl2SMatrix_eq_div_sin (k : ℕ) (j l : sl2Alcove k) :
    sl2SMatrix k j l =
      Real.sin (Real.pi * ((j.val : ℝ) + 1) * ((l.val : ℝ) + 1) / ((k : ℝ) + 2)) /
        Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  rw [sl2SMatrix_def, sl2SMatrixKP_def, sl2SMatrixKP_def]
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  exact mul_div_mul_left _ _ hsq

private lemma semion_unit_eq' : ModularFusionRing.semion.unit = 0 := rfl

private lemma semion_twist_eq' (x : ZMod 2) :
    ModularFusionRing.semion.twist x = if x = 0 then 1 else Complex.I := rfl

private lemma semion_sMatrix_eq' (x y : ZMod 2) :
    ModularFusionRing.semion.sMatrix x y = if x = 0 ∨ y = 0 then 1 else -1 := rfl

private lemma fibonacci_unit_eq' : ModularFusionRing.fibonacci.unit = false := rfl

private lemma fibonacci_twist_eq' (b : Bool) :
    ModularFusionRing.fibonacci.twist b =
      if b then Complex.exp (4 * Real.pi * Complex.I / 5) else 1 := rfl

private lemma fibonacci_sMatrix_eq' (a b : Bool) :
    ModularFusionRing.fibonacci.sMatrix a b = match a, b with
      | false, false => 1
      | false, true | true, false => (Real.goldenRatio : ℂ)
      | true, true => -1 := rfl

/-- Explicit label bijection between `sl2Alcove 1` and `ZMod 2`. -/
def sl2Alcove1EquivZMod2 : sl2Alcove 1 ≃ ZMod 2 where
  toFun j := if j = 0 then 0 else 1
  invFun x := if x = 0 then 0 else 1
  left_inv j := by fin_cases j <;> decide
  right_inv x := by
    have hx : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with rfl | rfl <;> decide

/-- `sl2Alcove1EquivZMod2` sends the vacuum `0` to `0 : ZMod 2`. -/
@[simp] lemma sl2Alcove1EquivZMod2_zero : sl2Alcove1EquivZMod2 0 = 0 := rfl

/-- `sl2Alcove1EquivZMod2` sends the spin-`1` label `1` to `1 : ZMod 2`. -/
@[simp] lemma sl2Alcove1EquivZMod2_one : sl2Alcove1EquivZMod2 1 = 1 := rfl

private lemma sl2AdjointSet1_eq (j : sl2AdjointSet 1) :
    j = ⟨0, mem_sl2AdjointSet_iff.mpr ⟨0, rfl⟩⟩ ∨
      j = ⟨2, mem_sl2AdjointSet_iff.mpr ⟨1, rfl⟩⟩ := by
  rcases j with ⟨j, hj⟩
  have hev : Even j.val := mem_sl2AdjointSet_iff.mp hj
  fin_cases j
  · exact Or.inl (Subtype.ext rfl)
  · exfalso; rcases hev with ⟨p, hp⟩; dsimp at hp; omega
  · exact Or.inr (Subtype.ext rfl)
  · exfalso; rcases hev with ⟨p, hp⟩; dsimp at hp; omega

/-- Explicit label bijection between `sl2AdjointSet 1` (at level $k = 3$) and `Bool`. -/
def sl2AdjointSet1EquivBool : sl2AdjointSet 1 ≃ Bool where
  toFun j := decide (j.val ≠ 0)
  invFun b := if b then ⟨2, mem_sl2AdjointSet_iff.mpr ⟨1, rfl⟩⟩
    else ⟨0, mem_sl2AdjointSet_iff.mpr ⟨0, rfl⟩⟩
  left_inv j := by rcases sl2AdjointSet1_eq j with rfl | rfl <;> exact Subtype.ext rfl
  right_inv b := by cases b <;> rfl

/-- `sl2AdjointSet1EquivBool` sends the vacuum `0` to `false`. -/
@[simp] lemma sl2AdjointSet1EquivBool_zero :
    sl2AdjointSet1EquivBool ⟨0, mem_sl2AdjointSet_iff.mpr ⟨0, rfl⟩⟩ = false := rfl

/-- `sl2AdjointSet1EquivBool` sends the adjoint spin-`2` label to `true`. -/
@[simp] lemma sl2AdjointSet1EquivBool_two :
    sl2AdjointSet1EquivBool ⟨2, mem_sl2AdjointSet_iff.mpr ⟨1, rfl⟩⟩ = true := rfl

private lemma sl2Twist_one_one : sl2Twist 1 1 = Complex.I := by
  rw [sl2Twist_def]
  have hval : ((1 : sl2Alcove 1).val : ℂ) = 1 := by simp
  rw [hval, show Real.pi * Complex.I * (1 * (1 + 2)) / (2 * (((1 : ℕ) : ℂ) + 2)) =
      Real.pi / 2 * Complex.I by norm_num; ring, Complex.exp_pi_div_two_mul_I]

private lemma sl2SMatrix_one_zero_one : sl2SMatrix 1 0 1 = 1 := by
  rw [sl2SMatrix_eq_div_sin]
  have hsin : Real.sin (Real.pi / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hval0 : ((0 : sl2Alcove 1).val : ℝ) = 0 := by simp
  have hval1 : ((1 : sl2Alcove 1).val : ℝ) = 1 := by simp
  rw [hval0, hval1,
    show Real.pi * (0 + 1) * (1 + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi - Real.pi / 3 by
      norm_num; ring,
    show Real.pi / (((1 : ℕ) : ℝ) + 2) = Real.pi / 3 by norm_num,
    Real.sin_pi_sub, div_self hsin]

private lemma sl2SMatrix_one_one_one : sl2SMatrix 1 1 1 = -1 := by
  rw [sl2SMatrix_eq_div_sin]
  have hsin : Real.sin (Real.pi / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hval1 : ((1 : sl2Alcove 1).val : ℝ) = 1 := by simp
  rw [hval1,
    show Real.pi * (1 + 1) * (1 + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi / 3 + Real.pi by
      norm_num; ring,
    show Real.pi / (((1 : ℕ) : ℝ) + 2) = Real.pi / 3 by norm_num,
    Real.sin_add_pi, neg_div, div_self hsin]

private lemma sl2Twist_three_two :
    sl2Twist 3 2 = Complex.exp (4 * Real.pi * Complex.I / 5) := by
  rw [sl2Twist_def]
  have hval : ((2 : sl2Alcove 3).val : ℂ) = 2 := by simp
  rw [hval]
  congr 1
  norm_num
  ring

private lemma sl2SMatrix_three_zero_two : sl2SMatrix 3 0 2 = Real.goldenRatio := by
  rw [sl2SMatrix_eq_div_sin]
  have hsin : Real.sin (Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hval0 : ((0 : sl2Alcove 3).val : ℝ) = 0 := by simp
  have hval2 : ((2 : sl2Alcove 3).val : ℝ) = 2 := by simp
  rw [hval0, hval2,
    show Real.pi * (0 + 1) * (2 + 1) / (((3 : ℕ) : ℝ) + 2) = Real.pi - 2 * (Real.pi / 5) by
      norm_num; ring,
    show Real.pi / (((3 : ℕ) : ℝ) + 2) = Real.pi / 5 by norm_num,
    Real.sin_pi_sub, Real.sin_two_mul, Real.cos_pi_div_five, Real.goldenRatio]
  field_simp [hsin]
  ring

private lemma sl2SMatrix_three_two_two : sl2SMatrix 3 2 2 = -1 := by
  rw [sl2SMatrix_eq_div_sin]
  have hsin : Real.sin (Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hval2 : ((2 : sl2Alcove 3).val : ℝ) = 2 := by simp
  rw [hval2,
    show Real.pi * (2 + 1) * (2 + 1) / (((3 : ℕ) : ℝ) + 2) = -(Real.pi / 5) + 2 * Real.pi by
      norm_num; ring,
    show Real.pi / (((3 : ℕ) : ℝ) + 2) = Real.pi / 5 by norm_num,
    Real.sin_add_two_pi, Real.sin_neg, neg_div, div_self hsin]

namespace IsSl2KacPetersonRing

/-- **Level-$1$ $\mathfrak{sl}_2$ Verlinde identification**: any `IsSl2KacPetersonRing 1 M` is
equivalent to `ModularFusionRing.semion`. -/
def equivSemion {M : ModularFusionRing (sl2Alcove 1)} (hM : IsSl2KacPetersonRing 1 M) :
    M.Equiv ModularFusionRing.semion :=
  ModularFusionRing.equivOfSMatrixAndTwist sl2Alcove1EquivZMod2
    (by rw [hM.unit_eq, semion_unit_eq']; rfl)
    (fun i j ↦ by
      rw [semion_sMatrix_eq', hM.sMatrix_eq]
      fin_cases i <;> fin_cases j
      · change (if (0 : ZMod 2) = 0 ∨ (0 : ZMod 2) = 0 then (1 : ℂ) else -1) =
          (sl2SMatrix 1 0 0 : ℂ)
        simp
      · change (if (0 : ZMod 2) = 0 ∨ (1 : ZMod 2) = 0 then (1 : ℂ) else -1) =
          (sl2SMatrix 1 0 1 : ℂ)
        rw [sl2SMatrix_one_zero_one]; simp
      · change (if (1 : ZMod 2) = 0 ∨ (0 : ZMod 2) = 0 then (1 : ℂ) else -1) =
          (sl2SMatrix 1 1 0 : ℂ)
        rw [sl2SMatrix_symm, sl2SMatrix_one_zero_one]; simp
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        change (if (1 : ZMod 2) = 0 ∨ (1 : ZMod 2) = 0 then (1 : ℂ) else -1) =
          (sl2SMatrix 1 1 1 : ℂ)
        rw [sl2SMatrix_one_one_one]; simp [h10])
    (fun i ↦ by
      rw [semion_twist_eq', hM.twist_eq]
      fin_cases i
      · change (if (0 : ZMod 2) = 0 then (1 : ℂ) else Complex.I) = sl2Twist 1 0
        simp
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        change (if (1 : ZMod 2) = 0 then (1 : ℂ) else Complex.I) = sl2Twist 1 1
        rw [sl2Twist_one_one]; simp [h10])

/-- The underlying label bijection of `IsSl2KacPetersonRing.equivSemion` is
`sl2Alcove1EquivZMod2`. -/
@[simp] lemma equivSemion_toEquiv {M : ModularFusionRing (sl2Alcove 1)}
    (hM : IsSl2KacPetersonRing 1 M) :
    hM.equivSemion.toEquiv = sl2Alcove1EquivZMod2 := rfl

/-- **Level-$3$ adjoint $\mathfrak{sl}_2$ Verlinde identification**: the adjoint even-spin
subring `adjointRestrict (n := 1) hM` ($\mathrm{PSU}(2)_3$) of any `IsSl2KacPetersonRing 3 M` is
equivalent to `ModularFusionRing.fibonacci`. -/
noncomputable def adjointLevel3EquivFibonacci {M : ModularFusionRing (sl2Alcove 3)}
    (hM : IsSl2KacPetersonRing 3 M) :
    (IsSl2KacPetersonRing.adjointRestrict (n := 1) hM).Equiv ModularFusionRing.fibonacci :=
  ModularFusionRing.equivOfSMatrixAndTwist sl2AdjointSet1EquivBool
    (by
      rw [fibonacci_unit_eq']
      have hu : (IsSl2KacPetersonRing.adjointRestrict (n := 1) hM).unit.val = 0 := hM.unit_eq
      change decide ((IsSl2KacPetersonRing.adjointRestrict (n := 1) hM).unit.val ≠ 0) = false
      simp [hu])
    (fun i j ↦ by
      have hs : (IsSl2KacPetersonRing.adjointRestrict (n := 1) hM).sMatrix i j =
          (sl2SMatrix 3 i.val j.val : ℂ) := hM.sMatrix_eq i.val j.val
      rw [fibonacci_sMatrix_eq', hs]
      rcases sl2AdjointSet1_eq i with rfl | rfl <;> rcases sl2AdjointSet1_eq j with rfl | rfl
      · change (1 : ℂ) = (sl2SMatrix 3 0 0 : ℂ); simp
      · change (Real.goldenRatio : ℂ) = (sl2SMatrix 3 0 2 : ℂ)
        rw [sl2SMatrix_three_zero_two]
      · change (Real.goldenRatio : ℂ) = (sl2SMatrix 3 2 0 : ℂ)
        rw [sl2SMatrix_symm, sl2SMatrix_three_zero_two]
      · change (-1 : ℂ) = (sl2SMatrix 3 2 2 : ℂ)
        rw [sl2SMatrix_three_two_two]; norm_num)
    (fun i ↦ by
      have ht : (IsSl2KacPetersonRing.adjointRestrict (n := 1) hM).twist i = sl2Twist 3 i.val :=
        hM.twist_eq i.val
      rw [fibonacci_twist_eq', ht]
      rcases sl2AdjointSet1_eq i with rfl | rfl
      · change (1 : ℂ) = sl2Twist 3 0; simp
      · change Complex.exp (4 * Real.pi * Complex.I / 5) = sl2Twist 3 2
        exact sl2Twist_three_two.symm)

/-- The underlying label bijection of `IsSl2KacPetersonRing.adjointLevel3EquivFibonacci` is
`sl2AdjointSet1EquivBool`. -/
@[simp] lemma adjointLevel3EquivFibonacci_toEquiv {M : ModularFusionRing (sl2Alcove 3)}
    (hM : IsSl2KacPetersonRing 3 M) :
    hM.adjointLevel3EquivFibonacci.toEquiv = sl2AdjointSet1EquivBool := rfl

end IsSl2KacPetersonRing

/-- Any categorical modular realization of a level-$1$ $\mathfrak{sl}_2$ Kac--Peterson ring
realizes `ModularFusionRing.semion`. -/
theorem ExistsModularRealization.semion_of_sl2_one {M : ModularFusionRing (sl2Alcove 1)}
    (hM : IsSl2KacPetersonRing 1 M) (h : ExistsModularRealization M) :
    ExistsModularRealization ModularFusionRing.semion :=
  h.of_equiv hM.equivSemion

/-- Any categorical modular realization of an odd-level $\mathfrak{sl}_2$ Kac--Peterson ring
restricts to a categorical modular realization of its adjoint even-spin subring
`hM.adjointRestrict`. -/
theorem ExistsModularRealization.sl2AdjointRestrict {n : ℕ}
    {M : ModularFusionRing (sl2Alcove (2 * n + 1))} (hM : IsSl2KacPetersonRing (2 * n + 1) M)
    (h : ExistsModularRealization M) :
    ExistsModularRealization hM.adjointRestrict :=
  h.restrict _ _ _ _

/-- Any categorical modular realization of a level-$3$ $\mathfrak{sl}_2$ Kac--Peterson ring
induces a categorical modular realization of `ModularFusionRing.fibonacci`. -/
theorem ExistsModularRealization.fibonacci_of_sl2_three {M : ModularFusionRing (sl2Alcove 3)}
    (hM : IsSl2KacPetersonRing 3 M) (h : ExistsModularRealization M) :
    ExistsModularRealization ModularFusionRing.fibonacci :=
  (ExistsModularRealization.sl2AdjointRestrict (n := 1) hM h).of_equiv
    hM.adjointLevel3EquivFibonacci

end CategoryTheory
