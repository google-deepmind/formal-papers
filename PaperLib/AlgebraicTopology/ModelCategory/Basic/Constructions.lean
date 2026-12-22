module

public import PaperLib.CategoryTheory.RegularCategory.Coslice
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# Retract Stability, Slice/Coslice, and Binary Product Model Category Constructions

This module develops foundational categorical constructions for closed model categories
(`HomotopicalAlgebra.ModelCategory`): retract stability of cofibrant and fibrant objects; slice
object characterizations (`Over S`) and the coslice model structure (`Under S`); and the binary
product model structure (`C × D`) together with componentwise limits, colimits, lifting, and
factorizations.

## Main declarations

- `HomotopicalAlgebra.IsCofibrant.of_retract`, `CategoryTheory.Retract.isCofibrant`,
  `HomotopicalAlgebra.IsFibrant.of_retract`, `CategoryTheory.Retract.isFibrant`.
- `HomotopicalAlgebra.isCofibrant_over_iff`, `HomotopicalAlgebra.isFibrant_over_iff`,
  `HomotopicalAlgebra.isCofibrant_under_iff`, `HomotopicalAlgebra.isFibrant_under_iff`.
- `HomotopicalAlgebra.ModelCategory.prod`, `HomotopicalAlgebra.isCofibrant_prod_iff`,
  `HomotopicalAlgebra.isFibrant_prod_iff`.
-/

@[expose] public section

universe w' w v v₁ v₂ u u₁ u₂

open CategoryTheory Category Limits MorphismProperty

/-! ### Part 1: Retract Stability of Cofibrant and Fibrant Objects -/

namespace HomotopicalAlgebra

section RetractObjects

variable {C : Type u} [Category.{v} C]

/-- Cofibrant objects are closed under categorical retracts whenever cofibrations are closed under
arrow retracts. -/
theorem IsCofibrant.of_retract [CategoryWithCofibrations C] [HasInitial C]
    [(cofibrations C).IsStableUnderRetracts] {X Y : C} (r : Retract X Y) (hY : IsCofibrant Y) :
    IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff] at hY ⊢
  exact MorphismProperty.of_retract
    { i := Arrow.homMk (𝟙 (⊥_ C)) r.i (initial.hom_ext _ _)
      r := Arrow.homMk (𝟙 (⊥_ C)) r.r (initial.hom_ext _ _)
      retract := by ext <;> simp } hY

/-- Fibrant objects are closed under categorical retracts whenever fibrations are closed under
arrow retracts. -/
theorem IsFibrant.of_retract [CategoryWithFibrations C] [HasTerminal C]
    [(fibrations C).IsStableUnderRetracts] {X Y : C} (r : Retract X Y) (hY : IsFibrant Y) :
    IsFibrant X := by
  rw [isFibrant_iff, fibration_iff] at hY ⊢
  exact MorphismProperty.of_retract
    { i := Arrow.homMk r.i (𝟙 (⊤_ C)) (terminal.hom_ext _ _)
      r := Arrow.homMk r.r (𝟙 (⊤_ C)) (terminal.hom_ext _ _)
      retract := by ext <;> simp } hY

end RetractObjects

end HomotopicalAlgebra

namespace CategoryTheory.Retract

variable {C : Type u} [Category.{v} C]

/-- If `X` is a retract of a cofibrant object `Y`, then `X` is cofibrant. -/
theorem isCofibrant [HomotopicalAlgebra.CategoryWithCofibrations C] [HasInitial C]
    [(HomotopicalAlgebra.cofibrations C).IsStableUnderRetracts] {X Y : C}
    (r : Retract X Y) (hY : HomotopicalAlgebra.IsCofibrant Y) :
    HomotopicalAlgebra.IsCofibrant X :=
  HomotopicalAlgebra.IsCofibrant.of_retract r hY

/-- If `X` is a retract of a fibrant object `Y`, then `X` is fibrant. -/
theorem isFibrant [HomotopicalAlgebra.CategoryWithFibrations C] [HasTerminal C]
    [(HomotopicalAlgebra.fibrations C).IsStableUnderRetracts] {X Y : C}
    (r : Retract X Y) (hY : HomotopicalAlgebra.IsFibrant Y) :
    HomotopicalAlgebra.IsFibrant X :=
  HomotopicalAlgebra.IsFibrant.of_retract r hY

end CategoryTheory.Retract

/-! ### Part 2: Slice (`Over S`) and Coslice (`Under S`) Object Characterizations -/

namespace HomotopicalAlgebra

section OverObjects

variable {C : Type u} [Category.{v} C] {S : C}

/-- An object `X` of `Over S` is cofibrant if and only if `X.left` is cofibrant in `C`. -/
@[simp, grind =]
theorem isCofibrant_over_iff [CategoryWithCofibrations C] [(cofibrations C).RespectsIso]
    [HasInitial C] (X : Over S) : IsCofibrant X ↔ IsCofibrant X.left := by
  have : (cofibrations (Over S)).RespectsIso := by
    rw [cofibrations_over_def, MorphismProperty.over_eq_inverseImage]; infer_instance
  have hInit : IsInitial (Over.mk (initial.to S)) :=
    IsInitial.ofUniqueHom (fun Y ↦ Over.homMk (initial.to Y.left))
      (fun Y m ↦ Over.OverMorphism.ext (initial.hom_ext _ _))
  rw [isCofibrant_iff_of_isInitial (Over.homMk (initial.to X.left) : Over.mk (initial.to S) ⟶ X)
    hInit, cofibrations_over_iff, isCofibrant_iff]; rfl

/-- An object `X` of `Over S` is fibrant if and only if `X.hom` is a fibration in `C`. -/
@[simp, grind =]
theorem isFibrant_over_iff [CategoryWithFibrations C] [(fibrations C).RespectsIso]
    (X : Over S) : IsFibrant X ↔ Fibration X.hom := by
  have : (fibrations (Over S)).RespectsIso := by
    rw [fibrations_over_def, MorphismProperty.over_eq_inverseImage]; infer_instance
  rw [isFibrant_iff_of_isTerminal (Over.homMk X.hom : X ⟶ Over.mk (𝟙 S)) Over.mkIdTerminal,
    fibrations_over_iff]; rfl

end OverObjects

section UnderObjects

variable {C : Type u} [Category.{v} C] {S : C}

/-- An object `X` of `Under S` is cofibrant if and only if `X.hom` is a cofibration in `C`. -/
@[simp (high), grind =]
theorem isCofibrant_under_iff [CategoryWithCofibrations C] [(cofibrations C).RespectsIso]
    (X : Under S) : IsCofibrant X ↔ Cofibration X.hom := by
  have : (cofibrations (Under S)).RespectsIso := by
    rw [cofibrations_under_def, MorphismProperty.under_eq_inverseImage]; infer_instance
  rw [isCofibrant_iff_of_isInitial
    (Under.homMk X.hom (id_comp X.hom) : Under.mk (𝟙 S) ⟶ X) Under.mkIdInitial,
    cofibrations_under_iff]; rfl

/-- An object `X` of `Under S` is fibrant if and only if `X.right` is fibrant in `C`. -/
@[simp (high), grind =]
theorem isFibrant_under_iff [CategoryWithFibrations C] [(fibrations C).RespectsIso]
    [HasTerminal C] (X : Under S) : IsFibrant X ↔ IsFibrant X.right := by
  have : (fibrations (Under S)).RespectsIso := by
    rw [fibrations_under_def, MorphismProperty.under_eq_inverseImage]; infer_instance
  have hTerm : IsTerminal (Under.mk (terminal.from S)) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦ Under.homMk (terminal.from Y.right) (terminal.hom_ext _ _))
      (fun Y m ↦ Under.UnderMorphism.ext (terminal.hom_ext _ _))
  rw [isFibrant_iff_of_isTerminal
    (Under.homMk (terminal.from X.right) (terminal.hom_ext _ _) :
      X ⟶ Under.mk (terminal.from S)) hTerm, fibrations_under_iff, isFibrant_iff]; rfl

end UnderObjects

end HomotopicalAlgebra

/-! ### Part 3: Binary Product (`C × D`) Model Category -/

namespace CategoryTheory

section ProductLimits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Componentwise limits of shape `J` in `C × D`. -/
instance instHasLimitsOfShapeProd {J : Type w} [Category.{w'} J]
    [HasLimitsOfShape J C] [HasLimitsOfShape J D] : HasLimitsOfShape J (C × D) where
  has_limit F := by
    let c₁ := limit.cone (F ⋙ CategoryTheory.Prod.fst C D)
    let c₂ := limit.cone (F ⋙ CategoryTheory.Prod.snd C D)
    let hc₁ := limit.isLimit (F ⋙ CategoryTheory.Prod.fst C D)
    let hc₂ := limit.isLimit (F ⋙ CategoryTheory.Prod.snd C D)
    exact HasLimit.mk
      ⟨{ pt := (c₁.pt, c₂.pt)
         π := { app := fun j ↦ (c₁.π.app j, c₂.π.app j)
                naturality := fun _ _ f ↦ Prod.ext (c₁.π.naturality f) (c₂.π.naturality f) } },
       { lift := fun s ↦ (hc₁.lift ((CategoryTheory.Prod.fst C D).mapCone s),
           hc₂.lift ((CategoryTheory.Prod.snd C D).mapCone s))
         fac := fun s j ↦ Prod.ext (hc₁.fac ((CategoryTheory.Prod.fst C D).mapCone s) j)
           (hc₂.fac ((CategoryTheory.Prod.snd C D).mapCone s) j)
         uniq := fun s m w ↦ Prod.ext
           (hc₁.uniq ((CategoryTheory.Prod.fst C D).mapCone s) m.1
             fun j ↦ congrArg _root_.Prod.fst (w j))
           (hc₂.uniq ((CategoryTheory.Prod.snd C D).mapCone s) m.2
             fun j ↦ congrArg _root_.Prod.snd (w j)) }⟩

/-- Componentwise colimits of shape `J` in `C × D`. -/
instance instHasColimitsOfShapeProd {J : Type w} [Category.{w'} J]
    [HasColimitsOfShape J C] [HasColimitsOfShape J D] : HasColimitsOfShape J (C × D) where
  has_colimit F := by
    let c₁ := colimit.cocone (F ⋙ CategoryTheory.Prod.fst C D)
    let c₂ := colimit.cocone (F ⋙ CategoryTheory.Prod.snd C D)
    let hc₁ := colimit.isColimit (F ⋙ CategoryTheory.Prod.fst C D)
    let hc₂ := colimit.isColimit (F ⋙ CategoryTheory.Prod.snd C D)
    exact HasColimit.mk
      ⟨{ pt := (c₁.pt, c₂.pt)
         ι := { app := fun j ↦ (c₁.ι.app j, c₂.ι.app j)
                naturality := fun _ _ f ↦ Prod.ext (c₁.ι.naturality f) (c₂.ι.naturality f) } },
       { desc := fun s ↦ (hc₁.desc ((CategoryTheory.Prod.fst C D).mapCocone s),
           hc₂.desc ((CategoryTheory.Prod.snd C D).mapCocone s))
         fac := fun s j ↦ Prod.ext (hc₁.fac ((CategoryTheory.Prod.fst C D).mapCocone s) j)
           (hc₂.fac ((CategoryTheory.Prod.snd C D).mapCocone s) j)
         uniq := fun s m w ↦ Prod.ext
           (hc₁.uniq ((CategoryTheory.Prod.fst C D).mapCocone s) m.1
             fun j ↦ congrArg _root_.Prod.fst (w j))
           (hc₂.uniq ((CategoryTheory.Prod.snd C D).mapCocone s) m.2
             fun j ↦ congrArg _root_.Prod.snd (w j)) }⟩

/-- Finite limits exist in `C × D` whenever they exist in `C` and in `D`. -/
instance instHasFiniteLimitsProd [HasFiniteLimits C] [HasFiniteLimits D] :
    HasFiniteLimits (C × D) where out _ _ _ := inferInstance

/-- Finite colimits exist in `C × D` whenever they exist in `C` and in `D`. -/
instance instHasFiniteColimitsProd [HasFiniteColimits C] [HasFiniteColimits D] :
    HasFiniteColimits (C × D) where out _ _ _ := inferInstance

namespace HasLiftingProperty

/-- Componentwise diagonal lifting in `C × D`. -/
instance instProd {A B X Y : C × D} (i : A ⟶ B) (p : X ⟶ Y)
    [HasLiftingProperty i.1 p.1] [HasLiftingProperty i.2 p.2] : HasLiftingProperty i p where
  sq_hasLift sq :=
    let sq₁ : CommSq _ i.1 p.1 _ := ⟨congrArg _root_.Prod.fst sq.w⟩
    let sq₂ : CommSq _ i.2 p.2 _ := ⟨congrArg _root_.Prod.snd sq.w⟩
    ⟨⟨{ l := (sq₁.lift, sq₂.lift)
        fac_left := Prod.ext sq₁.fac_left sq₂.fac_left
        fac_right := Prod.ext sq₁.fac_right sq₂.fac_right }⟩⟩

end HasLiftingProperty

private lemma MorphismProperty.prod_eq_inf_inverseImage
    (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) :
    W₁.prod W₂ = W₁.inverseImage (CategoryTheory.Prod.fst C D) ⊓
      W₂.inverseImage (CategoryTheory.Prod.snd C D) := rfl

namespace MorphismProperty.HasFactorization

/-- Componentwise factorizations in `C × D`. -/
instance instProd
    (W₁ W₂ : MorphismProperty C) (W₁' W₂' : MorphismProperty D)
    [W₁.HasFactorization W₂] [W₁'.HasFactorization W₂'] :
    (W₁.prod W₁').HasFactorization (W₂.prod W₂') where
  nonempty_mapFactorizationData f :=
    let d₁ := W₁.factorizationData W₂ f.1
    let d₂ := W₁'.factorizationData W₂' f.2
    ⟨{ Z := (d₁.Z, d₂.Z), i := (d₁.i, d₂.i), p := (d₁.p, d₂.p)
       fac := Prod.ext d₁.fac d₂.fac, hi := ⟨d₁.hi, d₂.hi⟩, hp := ⟨d₁.hp, d₂.hp⟩ }⟩

end MorphismProperty.HasFactorization

end ProductLimits

end CategoryTheory

namespace HomotopicalAlgebra

section ProductModelCategory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Componentwise cofibrations on `C × D`. -/
instance instCategoryWithCofibrationsProd [CategoryWithCofibrations C]
    [CategoryWithCofibrations D] : CategoryWithCofibrations (C × D) :=
  ⟨(cofibrations C).prod (cofibrations D)⟩

/-- Definitional equality identifying `cofibrations (C × D)` with the componentwise product
`(cofibrations C).prod (cofibrations D)`. -/
lemma cofibrations_prod_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [CategoryWithCofibrations C] [CategoryWithCofibrations D] :
    cofibrations (C × D) = (cofibrations C).prod (cofibrations D) := rfl

/-- A morphism in `C × D` is a cofibration iff both of its components are cofibrations. -/
@[simp, grind =]
lemma cofibration_prod_iff [CategoryWithCofibrations C] [CategoryWithCofibrations D]
    {X Y : C × D} (f : X ⟶ Y) : Cofibration f ↔ Cofibration f.1 ∧ Cofibration f.2 := by
  simp only [cofibration_iff, cofibrations_prod_def]; rfl

/-- Componentwise fibrations on `C × D`. -/
instance instCategoryWithFibrationsProd [CategoryWithFibrations C]
    [CategoryWithFibrations D] : CategoryWithFibrations (C × D) :=
  ⟨(fibrations C).prod (fibrations D)⟩

/-- Definitional equality identifying `fibrations (C × D)` with the componentwise product
`(fibrations C).prod (fibrations D)`. -/
lemma fibrations_prod_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [CategoryWithFibrations C] [CategoryWithFibrations D] :
    fibrations (C × D) = (fibrations C).prod (fibrations D) := rfl

/-- A morphism in `C × D` is a fibration iff both of its components are fibrations. -/
@[simp, grind =]
lemma fibration_prod_iff [CategoryWithFibrations C] [CategoryWithFibrations D]
    {X Y : C × D} (f : X ⟶ Y) : Fibration f ↔ Fibration f.1 ∧ Fibration f.2 := by
  simp only [fibration_iff, fibrations_prod_def]; rfl

/-- Componentwise weak equivalences on `C × D`. -/
instance instCategoryWithWeakEquivalencesProd [CategoryWithWeakEquivalences C]
    [CategoryWithWeakEquivalences D] : CategoryWithWeakEquivalences (C × D) :=
  ⟨(weakEquivalences C).prod (weakEquivalences D)⟩

/-- Definitional equality identifying `weakEquivalences (C × D)` with the componentwise product
`(weakEquivalences C).prod (weakEquivalences D)`. -/
lemma weakEquivalences_prod_def (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D] :
    weakEquivalences (C × D) = (weakEquivalences C).prod (weakEquivalences D) := rfl

/-- A morphism in `C × D` is a weak equivalence iff both of its components are weak
equivalences. -/
@[simp, grind =]
lemma weakEquivalence_prod_iff [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D]
    {X Y : C × D} (f : X ⟶ Y) : WeakEquivalence f ↔ WeakEquivalence f.1 ∧ WeakEquivalence f.2 := by
  simp only [weakEquivalence_iff, weakEquivalences_prod_def]; rfl

/-- Trivial cofibrations in `C × D` are componentwise trivial cofibrations. -/
@[simp, grind =]
theorem trivialCofibrations_prod_eq (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] :
    trivialCofibrations (C × D) = (trivialCofibrations C).prod (trivialCofibrations D) :=
  MorphismProperty.ext _ _ fun _ _ _ ↦ and_and_and_comm

/-- Trivial fibrations in `C × D` are componentwise trivial fibrations. -/
@[simp, grind =]
theorem trivialFibrations_prod_eq (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] :
    trivialFibrations (C × D) = (trivialFibrations C).prod (trivialFibrations D) :=
  MorphismProperty.ext _ _ fun _ _ _ ↦ and_and_and_comm

namespace ModelCategory

/-- The binary product closed model category structure on `C × D`. -/
instance prod [ModelCategory C] [ModelCategory D] : ModelCategory (C × D) where
  cm2 := by
    rw [weakEquivalences_prod_def, MorphismProperty.prod_eq_inf_inverseImage]; infer_instance
  cm3a := by
    rw [weakEquivalences_prod_def, MorphismProperty.prod_eq_inf_inverseImage]; infer_instance
  cm3b := by
    rw [fibrations_prod_def, MorphismProperty.prod_eq_inf_inverseImage]; infer_instance
  cm3c := by
    rw [cofibrations_prod_def, MorphismProperty.prod_eq_inf_inverseImage]; infer_instance
  cm4a i p hi hw hp := by
    obtain ⟨_, _⟩ := (cofibration_prod_iff i).mp hi
    obtain ⟨_, _⟩ := (weakEquivalence_prod_iff i).mp hw
    obtain ⟨_, _⟩ := (fibration_prod_iff p).mp hp
    infer_instance
  cm4b i p hi hp hw := by
    obtain ⟨_, _⟩ := (cofibration_prod_iff i).mp hi
    obtain ⟨_, _⟩ := (fibration_prod_iff p).mp hp
    obtain ⟨_, _⟩ := (weakEquivalence_prod_iff p).mp hw
    infer_instance
  cm5a := by rw [trivialCofibrations_prod_eq, fibrations_prod_def]; infer_instance
  cm5b := by rw [cofibrations_prod_def, trivialFibrations_prod_eq]; infer_instance

end ModelCategory

/-- A pair `X : C × D` is cofibrant if and only if `X.1` and `X.2` are cofibrant. -/
@[simp (high), grind =]
theorem isCofibrant_prod_iff [CategoryWithCofibrations C] [CategoryWithCofibrations D]
    [(cofibrations C).RespectsIso] [(cofibrations D).RespectsIso]
    [HasInitial C] [HasInitial D] (X : C × D) :
    IsCofibrant X ↔ IsCofibrant X.1 ∧ IsCofibrant X.2 := by
  have : (cofibrations (C × D)).RespectsIso := by
    rw [cofibrations_prod_def, MorphismProperty.prod_eq_inf_inverseImage]; infer_instance
  have hInit : IsInitial (⊥_ C, ⊥_ D) :=
    IsInitial.ofUniqueHom (fun Y ↦ (initial.to Y.1, initial.to Y.2))
      (fun Y m ↦ Prod.ext (initial.hom_ext _ _) (initial.hom_ext _ _))
  rw [isCofibrant_iff_of_isInitial ((initial.to X.1, initial.to X.2) : (⊥_ C, ⊥_ D) ⟶ X) hInit,
    cofibration_prod_iff, isCofibrant_iff, isCofibrant_iff]

/-- A pair `X : C × D` is fibrant if and only if `X.1` and `X.2` are fibrant. -/
@[simp (high), grind =]
theorem isFibrant_prod_iff [CategoryWithFibrations C] [CategoryWithFibrations D]
    [(fibrations C).RespectsIso] [(fibrations D).RespectsIso]
    [HasTerminal C] [HasTerminal D] (X : C × D) :
    IsFibrant X ↔ IsFibrant X.1 ∧ IsFibrant X.2 := by
  have : (fibrations (C × D)).RespectsIso := by
    rw [fibrations_prod_def, MorphismProperty.prod_eq_inf_inverseImage]; infer_instance
  have hTerm : IsTerminal (⊤_ C, ⊤_ D) :=
    IsTerminal.ofUniqueHom (fun Y ↦ (terminal.from Y.1, terminal.from Y.2))
      (fun Y m ↦ Prod.ext (terminal.hom_ext _ _) (terminal.hom_ext _ _))
  rw [isFibrant_iff_of_isTerminal ((terminal.from X.1, terminal.from X.2) : X ⟶ (⊤_ C, ⊤_ D))
    hTerm, fibration_prod_iff, isFibrant_iff, isFibrant_iff]

end ProductModelCategory

end HomotopicalAlgebra
