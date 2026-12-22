module

public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Extremal
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.DerivedAdjunction

import PaperLib.AlgebraicTopology.ModelCategory.Basic.Saturation

/-!
# Quillen Equivalences, Derived Equivalence Criterion, and Extremal Separation Witnesses

This module defines Quillen equivalences (`Adjunction.IsQuillenEquivalence`), proves Quillen's
five-way derived equivalence criterion (`Adjunction.isQuillenEquivalence_tfae`), constructs the
induced homotopy-category equivalence `Adjunction.derivedEquivalence`, establishes permanence under
identities, opposites, and composition, and supplies `[Nontrivial]` extremal model-category
separation witnesses distinguishing left/right Quillen functors, Quillen adjunctions, and Quillen
equivalences.

## Main declarations

- `CategoryTheory.Adjunction.IsQuillenEquivalence`,
  `CategoryTheory.Adjunction.isQuillenEquivalence_iff_symm`,
  `CategoryTheory.Adjunction.isQuillenEquivalence_iff_isIso_derivedAdjunction`,
  `CategoryTheory.Adjunction.isQuillenEquivalence_iff_isEquivalence_totalLeftDerived`,
  `CategoryTheory.Adjunction.isQuillenEquivalence_iff_isEquivalence_totalRightDerived`,
  `CategoryTheory.Adjunction.isQuillenEquivalence_tfae`,
  `CategoryTheory.Adjunction.derivedEquivalence`.
- `HomotopicalAlgebra.discreteToRightIndiscreteAdj`,
  `HomotopicalAlgebra.leftToRightIndiscreteAdj`,
  `HomotopicalAlgebra.rightToLeftIndiscreteAdj`,
  `HomotopicalAlgebra.not_isQuillenEquivalence_discreteToRightIndiscreteAdj_of_not_isIso`,
  `HomotopicalAlgebra.nontrivial_isQuillen_not_isQuillenEquivalence_bool`,
  `HomotopicalAlgebra.nontrivial_isQuillenEquivalence_distinct_bool`,
  `HomotopicalAlgebra.nontrivial_isQuillen_and_not`.

## References

* Reid Barton, *A short proof of the Frobenius property for generic fibrations*,
  arXiv:2402.04227 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v v₁ v₂ v₃ v₄ v₅ u u₁ u₂ u₃ u₄ u₅

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra

/-! ### Part 1: Quillen Equivalences and Quillen's Derived Equivalence Criterion -/

namespace CategoryTheory.Adjunction

section IsQuillenEquivalence

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
variable {F : C ⥤ D} {G : D ⥤ C}

/-- A Quillen adjunction `adj : F ⊣ G` between model categories `C` and `D` is a *Quillen
equivalence* if for every cofibrant `X : C`, every fibrant `Y : D`, and every morphism
`f : F.obj X ⟶ Y` in `D`, `f` is a weak equivalence in `D` if and only if its right adjunct
`adj.homEquiv X Y f : X ⟶ G.obj Y` is a weak equivalence in `C`. -/
class IsQuillenEquivalence (adj : F ⊣ G) : Prop extends adj.IsQuillen where
  /-- Right-adjunct invariance of weak equivalences on cofibrant sources and fibrant targets. -/
  weakEquivalence_iff_homEquiv :
    ∀ {X : C} {Y : D} [IsCofibrant X] [IsFibrant Y] (f : F.obj X ⟶ Y),
      WeakEquivalence f ↔ WeakEquivalence (adj.homEquiv X Y f)

/-- Propositional equality unfolding `adj.IsQuillenEquivalence`. -/
theorem isQuillenEquivalence_def (adj : F ⊣ G) :
    adj.IsQuillenEquivalence =
      (adj.IsQuillen ∧
        ∀ ⦃X : C⦄ ⦃Y : D⦄ [IsCofibrant X] [IsFibrant Y] (f : F.obj X ⟶ Y),
          WeakEquivalence f ↔ WeakEquivalence (adj.homEquiv X Y f)) :=
  propext
    ⟨fun h ↦ ⟨h.toIsQuillen, fun _ _ _ _ f ↦
        @IsQuillenEquivalence.weakEquivalence_iff_homEquiv _ _ _ _ _ _ _ _ adj h _ _ ‹_› ‹_› f⟩,
      fun ⟨hq, he⟩ ↦ @IsQuillenEquivalence.mk _ _ _ _ _ _ _ _ adj hq (fun f ↦ he f)⟩

/-- Logical equivalence unfolding `adj.IsQuillenEquivalence`. -/
@[grind =]
theorem isQuillenEquivalence_iff (adj : F ⊣ G) :
    adj.IsQuillenEquivalence ↔
      adj.IsQuillen ∧
        ∀ ⦃X : C⦄ ⦃Y : D⦄ [IsCofibrant X] [IsFibrant Y] (f : F.obj X ⟶ Y),
          WeakEquivalence f ↔ WeakEquivalence (adj.homEquiv X Y f) := by
  rw [isQuillenEquivalence_def]

/-- Right-adjunct weak-equivalence invariance for a Quillen equivalence `adj : F ⊣ G`. -/
theorem weakEquivalence_homEquiv_iff (adj : F ⊣ G) [adj.IsQuillenEquivalence]
    {X : C} {Y : D} [IsCofibrant X] [IsFibrant Y] (f : F.obj X ⟶ Y) :
    WeakEquivalence (adj.homEquiv X Y f) ↔ WeakEquivalence f :=
  (IsQuillenEquivalence.weakEquivalence_iff_homEquiv (adj := adj) f).symm

/-- Left-adjunct weak-equivalence invariance for a Quillen equivalence `adj : F ⊣ G`. -/
theorem weakEquivalence_homEquiv_symm_iff (adj : F ⊣ G) [adj.IsQuillenEquivalence]
    {X : C} {Y : D} [IsCofibrant X] [IsFibrant Y] (g : X ⟶ G.obj Y) :
    WeakEquivalence ((adj.homEquiv X Y).symm g) ↔ WeakEquivalence g := by
  simpa only [Equiv.apply_symm_apply] using
    IsQuillenEquivalence.weakEquivalence_iff_homEquiv (adj := adj) ((adj.homEquiv X Y).symm g)

/-- Under `[adj.IsQuillen]`, `adj.IsQuillenEquivalence` reduces to the right-adjunct condition. -/
theorem isQuillenEquivalence_iff_of_isQuillen (adj : F ⊣ G) [adj.IsQuillen] :
    adj.IsQuillenEquivalence ↔
      ∀ ⦃X : C⦄ ⦃Y : D⦄ [IsCofibrant X] [IsFibrant Y] (f : F.obj X ⟶ Y),
        WeakEquivalence f ↔ WeakEquivalence (adj.homEquiv X Y f) :=
  ⟨fun h _ _ _ _ f ↦
    @IsQuillenEquivalence.weakEquivalence_iff_homEquiv _ _ _ _ _ _ _ _ adj h _ _ ‹_› ‹_› f,
    fun h ↦ ⟨fun f ↦ h f⟩⟩

/-- Dual left-adjunct characterization of Quillen equivalences: for `adj : F ⊣ G` `[adj.IsQuillen]`,
`adj` is a Quillen equivalence iff for every cofibrant `X : C`, fibrant `Y : D`, and
`g : X ⟶ G.obj Y`, `g` is a weak equivalence iff `(adj.homEquiv X Y).symm g` is a weak
equivalence. -/
theorem isQuillenEquivalence_iff_symm (adj : F ⊣ G) [adj.IsQuillen] :
    adj.IsQuillenEquivalence ↔
      ∀ ⦃X : C⦄ ⦃Y : D⦄ [IsCofibrant X] [IsFibrant Y] (g : X ⟶ G.obj Y),
        WeakEquivalence g ↔ WeakEquivalence ((adj.homEquiv X Y).symm g) := by
  rw [adj.isQuillenEquivalence_iff_of_isQuillen]
  exact ⟨fun h X Y _ _ g ↦ by
      simpa only [Equiv.apply_symm_apply] using (h ((adj.homEquiv X Y).symm g)).symm,
    fun h X Y _ _ f ↦ by
      simpa only [Equiv.symm_apply_apply] using (h (adj.homEquiv X Y f)).symm⟩

section DerivedEquivalenceCriterion

variable {H₁ : Type u₃} [Category.{v₃} H₁] {H₂ : Type u₄} [Category.{v₄} H₂]
variable (adj : F ⊣ G)
variable (L₁ : C ⥤ H₁) [L₁.IsLocalization (weakEquivalences C)]
variable (L₂ : D ⥤ H₂) [L₂.IsLocalization (weakEquivalences D)]

/-- For a Quillen equivalence `adj`, `(adj.derivedAdjunction L₁ L₂).unit` is an isomorphism. -/
instance instIsIsoDerivedAdjunctionUnit [adj.IsQuillenEquivalence] :
    IsIso (adj.derivedAdjunction L₁ L₂).unit := by
  rw [NatTrans.isIso_iff_isIso_app]; intro Z
  have := Localization.essSurj L₁ (weakEquivalences C)
  let q := factorizationData (cofibrations C) (trivialFibrations C) (initial.to (L₁.objPreimage Z))
  have : IsCofibrant q.Z := by
    rw [isCofibrant_iff_of_isInitial q.i initialIsInitial]; infer_instance
  have : IsIso (L₁.map q.p) :=
    Localization.inverts L₁ (weakEquivalences C) q.p (mem_weakEquivalences q.p)
  rw [← NatTrans.isIso_app_iff_of_iso (adj.derivedAdjunction L₁ L₂).unit
    (asIso (L₁.map q.p) ≪≫ L₁.objObjPreimageIso Z)]
  let r := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from (F.obj q.Z))
  have : IsFibrant r.Z := by rw [isFibrant_iff_of_isTerminal r.p terminalIsTerminal]; infer_instance
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff r.i).mp r.hi
  have : IsIso (L₂.map r.i) :=
    Localization.inverts L₂ (weakEquivalences D) r.i (mem_weakEquivalences r.i)
  have hadj_weq : WeakEquivalence (adj.homEquiv q.Z r.Z r.i) :=
    (adj.weakEquivalence_homEquiv_iff r.i).mpr inferInstance
  have : IsIso (L₁.map (adj.homEquiv q.Z r.Z r.i)) :=
    Localization.inverts L₁ (weakEquivalences C) _ hadj_weq.mem
  let v := (adj.totalRightDerived L₁ L₂).map ((adj.totalLeftDerivedCounit L₁ L₂).app q.Z) ≫
    (adj.totalRightDerived L₁ L₂).map (L₂.map r.i)
  have hnat : (adj.totalRightDerivedUnit L₁ L₂).app (F.obj q.Z) ≫
      (adj.totalRightDerived L₁ L₂).map (L₂.map r.i) =
      L₁.map (G.map r.i) ≫ (adj.totalRightDerivedUnit L₁ L₂).app r.Z :=
    ((adj.totalRightDerivedUnit L₁ L₂).naturality r.i).symm
  have hcomp : (adj.derivedAdjunction L₁ L₂).unit.app (L₁.obj q.Z) ≫ v =
      L₁.map (adj.homEquiv q.Z r.Z r.i) ≫ (adj.totalRightDerivedUnit L₁ L₂).app r.Z := by
    dsimp only [v]
    rw [← assoc, adj.derivedAdjunction_unit_app_comp L₁ L₂ q.Z, assoc, hnat,
      ← assoc, ← L₁.map_comp, Adjunction.homEquiv_unit]
  have : IsIso ((adj.derivedAdjunction L₁ L₂).unit.app (L₁.obj q.Z) ≫ v) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_right ((adj.derivedAdjunction L₁ L₂).unit.app (L₁.obj q.Z)) v

/-- For a Quillen equivalence `adj`, `(adj.derivedAdjunction L₁ L₂).counit` is an isomorphism. -/
instance instIsIsoDerivedAdjunctionCounit [adj.IsQuillenEquivalence] :
    IsIso (adj.derivedAdjunction L₁ L₂).counit := by
  rw [NatTrans.isIso_iff_isIso_app]; intro W
  have := Localization.essSurj L₂ (weakEquivalences D)
  let r :=
    factorizationData (trivialCofibrations D) (fibrations D) (terminal.from (L₂.objPreimage W))
  have : IsFibrant r.Z := by rw [isFibrant_iff_of_isTerminal r.p terminalIsTerminal]; infer_instance
  have : IsIso (L₂.map r.i) :=
    Localization.inverts L₂ (weakEquivalences D) r.i (mem_weakEquivalences r.i)
  rw [← NatTrans.isIso_app_iff_of_iso (adj.derivedAdjunction L₁ L₂).counit
    ((asIso (L₂.map r.i)).symm ≪≫ L₂.objObjPreimageIso W)]
  let q := factorizationData (cofibrations C) (trivialFibrations C) (initial.to (G.obj r.Z))
  have : IsCofibrant q.Z := by
    rw [isCofibrant_iff_of_isInitial q.i initialIsInitial]; infer_instance
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff q.p).mp q.hp
  have : IsIso (L₁.map q.p) :=
    Localization.inverts L₁ (weakEquivalences C) q.p (mem_weakEquivalences q.p)
  have hadj_weq : WeakEquivalence ((adj.homEquiv q.Z r.Z).symm q.p) :=
    (adj.weakEquivalence_homEquiv_symm_iff q.p).mpr inferInstance
  have : IsIso (L₂.map ((adj.homEquiv q.Z r.Z).symm q.p)) :=
    Localization.inverts L₂ (weakEquivalences D) _ hadj_weq.mem
  let u := (adj.totalLeftDerived L₁ L₂).map (L₁.map q.p) ≫
    (adj.totalLeftDerived L₁ L₂).map ((adj.totalRightDerivedUnit L₁ L₂).app r.Z)
  have hnat : (adj.totalLeftDerived L₁ L₂).map (L₁.map q.p) ≫
      (adj.totalLeftDerivedCounit L₁ L₂).app (G.obj r.Z) =
      (adj.totalLeftDerivedCounit L₁ L₂).app q.Z ≫ L₂.map (F.map q.p) :=
    (adj.totalLeftDerivedCounit L₁ L₂).naturality q.p
  have hcomp : u ≫ (adj.derivedAdjunction L₁ L₂).counit.app (L₂.obj r.Z) =
      (adj.totalLeftDerivedCounit L₁ L₂).app q.Z ≫ L₂.map ((adj.homEquiv q.Z r.Z).symm q.p) := by
    dsimp only [u]
    rw [assoc, adj.derivedAdjunction_counit_app_comp L₁ L₂ r.Z, ← assoc, hnat,
      assoc, ← L₂.map_comp, Adjunction.homEquiv_counit]
  have : IsIso (u ≫ (adj.derivedAdjunction L₁ L₂).counit.app (L₂.obj r.Z)) := by
    rw [hcomp]; infer_instance
  exact IsIso.of_isIso_comp_left u ((adj.derivedAdjunction L₁ L₂).counit.app (L₂.obj r.Z))

/-- For a Quillen equivalence `adj`, `adj.totalLeftDerived L₁ L₂` is an equivalence. -/
instance instIsEquivalenceTotalLeftDerived [adj.IsQuillenEquivalence] :
    (adj.totalLeftDerived L₁ L₂).IsEquivalence :=
  (adj.derivedAdjunction L₁ L₂).toEquivalence.isEquivalence_functor

/-- For a Quillen equivalence `adj`, `adj.totalRightDerived L₁ L₂` is an equivalence. -/
instance instIsEquivalenceTotalRightDerived [adj.IsQuillenEquivalence] :
    (adj.totalRightDerived L₁ L₂).IsEquivalence :=
  (adj.derivedAdjunction L₁ L₂).toEquivalence.isEquivalence_inverse

/-- The canonical equivalence `H₁ ≌ H₂` induced by a Quillen equivalence `adj : F ⊣ G`. -/
noncomputable def derivedEquivalence [adj.IsQuillenEquivalence] : H₁ ≌ H₂ :=
  (adj.derivedAdjunction L₁ L₂).toEquivalence

/-- Definitional unfolding of `adj.derivedEquivalence L₁ L₂`. -/
lemma derivedEquivalence_def [adj.IsQuillenEquivalence] :
    adj.derivedEquivalence L₁ L₂ = (adj.derivedAdjunction L₁ L₂).toEquivalence := rfl

/-- The forward functor of `adj.derivedEquivalence L₁ L₂` is `adj.totalLeftDerived L₁ L₂`. -/
@[simp] theorem derivedEquivalence_functor [adj.IsQuillenEquivalence] :
    (adj.derivedEquivalence L₁ L₂).functor = adj.totalLeftDerived L₁ L₂ := rfl

/-- The inverse functor of `adj.derivedEquivalence L₁ L₂` is `adj.totalRightDerived L₁ L₂`. -/
@[simp] theorem derivedEquivalence_inverse [adj.IsQuillenEquivalence] :
    (adj.derivedEquivalence L₁ L₂).inverse = adj.totalRightDerived L₁ L₂ := rfl

/-- The unit morphism of `adj.derivedEquivalence L₁ L₂` is the unit of `derivedAdjunction`. -/
@[simp] theorem derivedEquivalence_unitIso_hom [adj.IsQuillenEquivalence] :
    (adj.derivedEquivalence L₁ L₂).unitIso.hom = (adj.derivedAdjunction L₁ L₂).unit := rfl

/-- The counit morphism of `adj.derivedEquivalence L₁ L₂` is the counit of `derivedAdjunction`. -/
@[simp] theorem derivedEquivalence_counitIso_hom [adj.IsQuillenEquivalence] :
    (adj.derivedEquivalence L₁ L₂).counitIso.hom = (adj.derivedAdjunction L₁ L₂).counit := rfl

private lemma isQuillenEquivalence_of_isIso_derivedAdjunction [adj.IsQuillen]
    [IsIso (adj.derivedAdjunction L₁ L₂).unit] [IsIso (adj.derivedAdjunction L₁ L₂).counit] :
    adj.IsQuillenEquivalence := by
  rw [adj.isQuillenEquivalence_iff_of_isQuillen]; intro X Y _ _ f
  have : (adj.totalRightDerived L₁ L₂).IsEquivalence :=
    (adj.derivedAdjunction L₁ L₂).toEquivalence.isEquivalence_inverse
  let g : (adj.totalLeftDerived L₁ L₂).obj (L₁.obj X) ⟶ L₂.obj Y :=
    (adj.totalLeftDerivedCounit L₁ L₂).app X ≫ L₂.map f
  have hnat : (adj.totalRightDerivedUnit L₁ L₂).app (F.obj X) ≫
      (adj.totalRightDerived L₁ L₂).map (L₂.map f) =
      L₁.map (G.map f) ≫ (adj.totalRightDerivedUnit L₁ L₂).app Y :=
    ((adj.totalRightDerivedUnit L₁ L₂).naturality f).symm
  have hEq : (adj.derivedAdjunction L₁ L₂).unit.app (L₁.obj X) ≫
      (adj.totalRightDerived L₁ L₂).map g =
      L₁.map (adj.homEquiv X Y f) ≫ (adj.totalRightDerivedUnit L₁ L₂).app Y := by
    dsimp only [g]
    rw [Functor.map_comp, ← assoc, adj.derivedAdjunction_unit_app_comp L₁ L₂ X, assoc, hnat,
      ← assoc, ← L₁.map_comp, Adjunction.homEquiv_unit]
  rw [← isIso_map_iff_weakEquivalence L₂ f,
    ← isIso_map_iff_weakEquivalence L₁ (adj.homEquiv X Y f),
    ← isIso_comp_left_iff ((adj.totalLeftDerivedCounit L₁ L₂).app X) (L₂.map f),
    show IsIso g ↔ IsIso ((adj.totalRightDerived L₁ L₂).map g) from
      ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_fully_faithful (adj.totalRightDerived L₁ L₂) g⟩,
    ← isIso_comp_left_iff ((adj.derivedAdjunction L₁ L₂).unit.app (L₁.obj X)),
    hEq, isIso_comp_right_iff]

/-- `adj : F ⊣ G` is a Quillen equivalence iff both the unit and counit of
`adj.derivedAdjunction L₁ L₂` are natural isomorphisms. -/
theorem isQuillenEquivalence_iff_isIso_derivedAdjunction [adj.IsQuillen] :
    adj.IsQuillenEquivalence ↔
      IsIso (adj.derivedAdjunction L₁ L₂).unit ∧ IsIso (adj.derivedAdjunction L₁ L₂).counit :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ adj.isQuillenEquivalence_of_isIso_derivedAdjunction L₁ L₂⟩

/-- `adj : F ⊣ G` is a Quillen equivalence iff `adj.totalLeftDerived L₁ L₂` is an equivalence. -/
theorem isQuillenEquivalence_iff_isEquivalence_totalLeftDerived [adj.IsQuillen] :
    adj.IsQuillenEquivalence ↔ (adj.totalLeftDerived L₁ L₂).IsEquivalence :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ adj.isQuillenEquivalence_of_isIso_derivedAdjunction L₁ L₂⟩

/-- `adj : F ⊣ G` is a Quillen equivalence iff `adj.totalRightDerived L₁ L₂` is an equivalence. -/
theorem isQuillenEquivalence_iff_isEquivalence_totalRightDerived [adj.IsQuillen] :
    adj.IsQuillenEquivalence ↔ (adj.totalRightDerived L₁ L₂).IsEquivalence :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ adj.isQuillenEquivalence_of_isIso_derivedAdjunction L₁ L₂⟩

/-- `adj.totalLeftDerived L₁ L₂` is an equivalence iff `adj.totalRightDerived L₁ L₂` is an
equivalence. -/
theorem isEquivalence_totalLeftDerived_iff_totalRightDerived [adj.IsQuillen] :
    (adj.totalLeftDerived L₁ L₂).IsEquivalence ↔ (adj.totalRightDerived L₁ L₂).IsEquivalence :=
  (adj.isQuillenEquivalence_iff_isEquivalence_totalLeftDerived L₁ L₂).symm.trans
    (adj.isQuillenEquivalence_iff_isEquivalence_totalRightDerived L₁ L₂)

/-- **Quillen's derived equivalence criterion**: `adj.IsQuillenEquivalence`, the left-adjunct
weak-equivalence condition, natural-isomorphism invertibility of the derived unit and counit,
`(adj.totalLeftDerived L₁ L₂).IsEquivalence`, and `(adj.totalRightDerived L₁ L₂).IsEquivalence`
are all equivalent. -/
theorem isQuillenEquivalence_tfae [adj.IsQuillen] :
    List.TFAE
      [ adj.IsQuillenEquivalence,
        ∀ ⦃X : C⦄ ⦃Y : D⦄ [IsCofibrant X] [IsFibrant Y] (g : X ⟶ G.obj Y),
          WeakEquivalence g ↔ WeakEquivalence ((adj.homEquiv X Y).symm g),
        IsIso (adj.derivedAdjunction L₁ L₂).unit ∧ IsIso (adj.derivedAdjunction L₁ L₂).counit,
        (adj.totalLeftDerived L₁ L₂).IsEquivalence,
        (adj.totalRightDerived L₁ L₂).IsEquivalence ] := by
  tfae_have 1 ↔ 2 := adj.isQuillenEquivalence_iff_symm
  tfae_have 1 ↔ 3 := adj.isQuillenEquivalence_iff_isIso_derivedAdjunction L₁ L₂
  tfae_have 1 ↔ 4 := adj.isQuillenEquivalence_iff_isEquivalence_totalLeftDerived L₁ L₂
  tfae_have 1 ↔ 5 := adj.isQuillenEquivalence_iff_isEquivalence_totalRightDerived L₁ L₂
  tfae_finish

end DerivedEquivalenceCriterion

/-- The identity adjunction on any model category `C` is a Quillen equivalence. -/
instance instIsQuillenEquivalenceId : (Adjunction.id (C := C)).IsQuillenEquivalence where
  weakEquivalence_iff_homEquiv {X _} _ _ f := by
    rw [Adjunction.homEquiv_unit]
    change WeakEquivalence f ↔ WeakEquivalence (𝟙 X ≫ f)
    rw [id_comp]

/-- `adj : F ⊣ G` is a Quillen equivalence iff `adj.op : G.op ⊣ F.op` (`Dᵒᵖ ⥤ Cᵒᵖ`) is a Quillen
equivalence. -/
theorem op_isQuillenEquivalence_iff (adj : F ⊣ G) :
    adj.op.IsQuillenEquivalence ↔ adj.IsQuillenEquivalence := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : adj.IsQuillen := adj.op_isQuillen_iff.mp h.toIsQuillen
    rw [adj.isQuillenEquivalence_iff_symm]; intro X Y _ _ g
    have hX : IsFibrant (Opposite.op X) := by rwa [isFibrant_op_iff]
    have hY : IsCofibrant (Opposite.op Y) := by rwa [isCofibrant_op_iff]
    have hOp := @IsQuillenEquivalence.weakEquivalence_iff_homEquiv
      _ _ _ _ _ _ _ _ adj.op h (Opposite.op Y) (Opposite.op X) hY hX g.op
    have hEq : (adj.op.homEquiv (Opposite.op Y) (Opposite.op X) g.op).unop =
        (adj.homEquiv X Y).symm g := by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]; rfl
    rwa [weakEquivalences_op_iff, ← weakEquivalences_unop_iff, hEq] at hOp
  · have : adj.op.IsQuillen := inferInstance
    rw [adj.op.isQuillenEquivalence_iff_of_isQuillen]; intro X Y hX hY f
    have : IsFibrant X.unop := (isCofibrant_op_iff X).mp hX
    have : IsCofibrant Y.unop := (isFibrant_op_iff Y).mp hY
    have hEq : (adj.op.homEquiv X Y f).unop = (adj.homEquiv Y.unop X.unop).symm f.unop := by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]; rfl
    rw [← weakEquivalences_unop_iff f, ← weakEquivalences_unop_iff (adj.op.homEquiv X Y f), hEq]
    exact (adj.weakEquivalence_homEquiv_symm_iff f.unop).symm

/-- If `adj : F ⊣ G` is a Quillen equivalence, then `adj.op : G.op ⊣ F.op` is a Quillen
equivalence. -/
instance instIsQuillenEquivalenceOp (adj : F ⊣ G) [adj.IsQuillenEquivalence] :
    adj.op.IsQuillenEquivalence := adj.op_isQuillenEquivalence_iff.mpr ‹_›

/-- Any composite of two Quillen equivalences is again a Quillen equivalence. -/
instance instIsQuillenEquivalenceComp {E : Type u₅} [Category.{v₅} E] [ModelCategory E]
    {F' : D ⥤ E} {G' : E ⥤ D} (adj : F ⊣ G) (adj' : F' ⊣ G')
    [adj.IsQuillenEquivalence] [adj'.IsQuillenEquivalence] :
    (adj.comp adj').IsQuillenEquivalence where
  weakEquivalence_iff_homEquiv {X Z} _ _ f := by
    have : IsCofibrant (F.obj X) := adj.isCofibrant_leftAdjoint_obj
    have : IsFibrant (G'.obj Z) := adj'.isFibrant_rightAdjoint_obj
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply]
    exact (adj'.weakEquivalence_homEquiv_iff (X := F.obj X) (Y := Z) f).symm.trans
      (adj.weakEquivalence_homEquiv_iff (adj'.homEquiv (F.obj X) Z f)).symm

end IsQuillenEquivalence

end CategoryTheory.Adjunction

/-! ### Part 2: Extremal Comparison Adjunctions and `[Nontrivial]` Separation Witnesses -/

namespace HomotopicalAlgebra

section ExtremalAdjunctions

variable (C : Type u) [Category.{v} C]

/-- Identity functor from `DiscreteHomotopy C` to `RightIndiscreteHomotopy C`. -/
def discreteToRightIndiscrete : DiscreteHomotopy C ⥤ RightIndiscreteHomotopy C where
  obj X := RightIndiscreteHomotopy.of (DiscreteHomotopy.toBase X)
  map f := RightIndiscreteHomotopy.homMk (DiscreteHomotopy.homToBase f)

/-- Identity functor from `RightIndiscreteHomotopy C` to `DiscreteHomotopy C`. -/
def rightIndiscreteToDiscrete : RightIndiscreteHomotopy C ⥤ DiscreteHomotopy C where
  obj Y := DiscreteHomotopy.of (RightIndiscreteHomotopy.toBase Y)
  map g := DiscreteHomotopy.homMk (RightIndiscreteHomotopy.homToBase g)

/-- Identity adjunction `discreteToRightIndiscrete C ⊣ rightIndiscreteToDiscrete C`. -/
def discreteToRightIndiscreteAdj :
    discreteToRightIndiscrete C ⊣ rightIndiscreteToDiscrete C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ DiscreteHomotopy.homMk (RightIndiscreteHomotopy.homToBase f)
          invFun := fun g ↦ RightIndiscreteHomotopy.homMk (DiscreteHomotopy.homToBase g)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl, homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Identity functor from `LeftIndiscreteHomotopy C` to `RightIndiscreteHomotopy C`. -/
def leftToRightIndiscrete : LeftIndiscreteHomotopy C ⥤ RightIndiscreteHomotopy C where
  obj X := RightIndiscreteHomotopy.of (LeftIndiscreteHomotopy.toBase X)
  map f := RightIndiscreteHomotopy.homMk (LeftIndiscreteHomotopy.homToBase f)

/-- Identity functor from `RightIndiscreteHomotopy C` to `LeftIndiscreteHomotopy C`. -/
def rightToLeftIndiscrete : RightIndiscreteHomotopy C ⥤ LeftIndiscreteHomotopy C where
  obj Y := LeftIndiscreteHomotopy.of (RightIndiscreteHomotopy.toBase Y)
  map g := LeftIndiscreteHomotopy.homMk (RightIndiscreteHomotopy.homToBase g)

/-- Identity adjunction `leftToRightIndiscrete C ⊣ rightToLeftIndiscrete C`. -/
def leftToRightIndiscreteAdj : leftToRightIndiscrete C ⊣ rightToLeftIndiscrete C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ LeftIndiscreteHomotopy.homMk (RightIndiscreteHomotopy.homToBase f)
          invFun := fun g ↦ RightIndiscreteHomotopy.homMk (LeftIndiscreteHomotopy.homToBase g)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl, homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Reverse identity adjunction `rightToLeftIndiscrete C ⊣ leftToRightIndiscrete C`. -/
def rightToLeftIndiscreteAdj : rightToLeftIndiscrete C ⊣ leftToRightIndiscrete C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ RightIndiscreteHomotopy.homMk (LeftIndiscreteHomotopy.homToBase f)
          invFun := fun g ↦ LeftIndiscreteHomotopy.homMk (RightIndiscreteHomotopy.homToBase g)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl, homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- `discreteToRightIndiscrete C` is always left Quillen. -/
instance instIsLeftQuillenDiscreteToRightIndiscrete :
    (discreteToRightIndiscrete C).IsLeftQuillen where

/-- `rightIndiscreteToDiscrete C` is always right Quillen. -/
instance instIsRightQuillenRightIndiscreteToDiscrete :
    (rightIndiscreteToDiscrete C).IsRightQuillen where
  map_weakEquivalence_of_fibration g hg _ := by
    rw [RightIndiscreteHomotopy.fibration_iff'] at hg
    rw [DiscreteHomotopy.weakEquivalence_iff']
    exact inferInstanceAs (IsIso ((rightIndiscreteToDiscrete C).map g))

/-- `discreteToRightIndiscreteAdj C` is always a Quillen adjunction. -/
instance instIsQuillenDiscreteToRightIndiscreteAdj :
    (discreteToRightIndiscreteAdj C).IsQuillen where

/-- `leftToRightIndiscrete C` is always left Quillen. -/
instance instIsLeftQuillenLeftToRightIndiscrete : (leftToRightIndiscrete C).IsLeftQuillen where

/-- `rightToLeftIndiscrete C` is always right Quillen. -/
instance instIsRightQuillenRightToLeftIndiscrete : (rightToLeftIndiscrete C).IsRightQuillen where

/-- `leftToRightIndiscreteAdj C` is always a Quillen adjunction. -/
instance instIsQuillenLeftToRightIndiscreteAdj : (leftToRightIndiscreteAdj C).IsQuillen where

/-- On any finitely bicomplete category `C`, `leftToRightIndiscreteAdj C` is a Quillen equivalence
between the left-indiscrete and right-indiscrete model structures. -/
instance instIsQuillenEquivalenceLeftToRightIndiscreteAdj
    [HasFiniteLimits C] [HasFiniteColimits C] :
    (leftToRightIndiscreteAdj C).IsQuillenEquivalence where
  weakEquivalence_iff_homEquiv _ := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

variable {C}

/-- Whenever a finitely bicomplete category `C` possesses a morphism `f : A ⟶ B` that is not an
isomorphism, the Quillen adjunction `discreteToRightIndiscreteAdj C` is **not** a Quillen
equivalence. -/
theorem not_isQuillenEquivalence_discreteToRightIndiscreteAdj_of_not_isIso
    [HasFiniteLimits C] [HasFiniteColimits C] {A B : C} {f : A ⟶ B} (hf : ¬ IsIso f) :
    ¬ (discreteToRightIndiscreteAdj C).IsQuillenEquivalence := by
  intro _
  have : IsFibrant (RightIndiscreteHomotopy.of (⊤_ C)) := by
    rw [RightIndiscreteHomotopy.isFibrant_iff_nonempty_isTerminal]
    exact ⟨IsTerminal.ofUniqueHom
      (fun Z ↦ RightIndiscreteHomotopy.homMk (terminal.from (RightIndiscreteHomotopy.toBase Z)))
      (fun _ m ↦ congrArg RightIndiscreteHomotopy.homMk
        (terminal.hom_ext (RightIndiscreteHomotopy.homToBase m) _))⟩
  have hIsoTerm : ∀ Z : C, IsIso (terminal.from Z) := fun Z ↦ by
    have : IsCofibrant (DiscreteHomotopy.of Z) :=
      (DiscreteHomotopy.isCofibrant_iff' _).mpr trivial
    let tZ : (discreteToRightIndiscrete C).obj (DiscreteHomotopy.of Z) ⟶
        RightIndiscreteHomotopy.of (⊤_ C) := RightIndiscreteHomotopy.homMk (terminal.from Z)
    have hweq : WeakEquivalence
        ((discreteToRightIndiscreteAdj C).homEquiv
          (DiscreteHomotopy.of Z) (RightIndiscreteHomotopy.of (⊤_ C)) tZ) :=
      ((discreteToRightIndiscreteAdj C).weakEquivalence_homEquiv_iff tZ).mpr inferInstance
    rw [DiscreteHomotopy.weakEquivalence_iff'] at hweq
    have hEq : DiscreteHomotopy.homToBase
        ((discreteToRightIndiscreteAdj C).homEquiv
          (DiscreteHomotopy.of Z) (RightIndiscreteHomotopy.of (⊤_ C)) tZ) =
        terminal.from Z := by
      rw [discreteToRightIndiscreteAdj, Adjunction.mkOfHomEquiv_homEquiv]; rfl
    let e := @asIso _ _ _ _ _ hweq
    exact ⟨⟨DiscreteHomotopy.homToBase e.inv, hEq ▸ e.hom_inv_id, hEq ▸ e.inv_hom_id⟩⟩
  have : IsIso (terminal.from A) := hIsoTerm A
  have : IsIso (terminal.from B) := hIsoTerm B
  have : IsIso (f ≫ terminal.from B) := by
    rwa [Subsingleton.elim (f ≫ terminal.from B) (terminal.from A)]
  exact hf (IsIso.of_isIso_comp_right f (terminal.from B))

/-- Whenever `C` possesses a non-isomorphism `f`, `rightToLeftIndiscrete C` is not left Quillen. -/
theorem not_isLeftQuillen_rightToLeftIndiscrete_of_not_isIso
    {A B : C} {f : A ⟶ B} (hf : ¬ IsIso f) :
    ¬ (rightToLeftIndiscrete C).IsLeftQuillen := fun _ ↦
  hf ((LeftIndiscreteHomotopy.cofibration_iff' (LeftIndiscreteHomotopy.homMk f)).mp
    (Functor.IsLeftQuillen.map_cofibration (F := rightToLeftIndiscrete C)
      (RightIndiscreteHomotopy.homMk f)))

/-- Whenever `C` possesses a non-isomorphism `f`, `leftToRightIndiscrete C` is not right Quillen. -/
theorem not_isRightQuillen_leftToRightIndiscrete_of_not_isIso
    {A B : C} {f : A ⟶ B} (hf : ¬ IsIso f) :
    ¬ (leftToRightIndiscrete C).IsRightQuillen := fun _ ↦
  hf ((RightIndiscreteHomotopy.fibration_iff' (RightIndiscreteHomotopy.homMk f)).mp
    (Functor.IsRightQuillen.map_fibration (G := leftToRightIndiscrete C)
      (LeftIndiscreteHomotopy.homMk f)))

/-- Whenever `C` possesses a non-isomorphism `f`, `rightToLeftIndiscreteAdj C` is not Quillen. -/
theorem not_isQuillen_rightToLeftIndiscreteAdj_of_not_isIso
    {A B : C} {f : A ⟶ B} (hf : ¬ IsIso f) :
    ¬ (rightToLeftIndiscreteAdj C).IsQuillen := by
  rw [Adjunction.isQuillen_iff]
  exact not_isLeftQuillen_rightToLeftIndiscrete_of_not_isIso hf

/-- On `Bool`, `discreteToRightIndiscreteAdj Bool` is Quillen and not a Quillen equivalence. -/
theorem not_isQuillenEquivalence_discreteToRightIndiscreteAdj_bool :
    ¬ (discreteToRightIndiscreteAdj Bool).IsQuillenEquivalence :=
  not_isQuillenEquivalence_discreteToRightIndiscreteAdj_of_not_isIso
    (f := homOfLE (Bool.false_le true)) fun _ ↦
      Bool.false_ne_true (leOfHom (inv (homOfLE (Bool.false_le true))) rfl)

/-- On `Type u`, `discreteToRightIndiscreteAdj (Type u)` is Quillen and not a Quillen
equivalence. -/
theorem not_isQuillenEquivalence_discreteToRightIndiscreteAdj_type :
    ¬ (discreteToRightIndiscreteAdj (Type u)).IsQuillenEquivalence := by
  let f : ULift.{u} Bool ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
  refine not_isQuillenEquivalence_discreteToRightIndiscreteAdj_of_not_isIso (f := f) fun h ↦ ?_
  cases ULift.up.inj (((isIso_iff_bijective f).mp h).1 rfl :
    (ULift.up false : ULift.{u} Bool) = ULift.up true)

/-- `[Nontrivial]` separation witness on `Bool` showing `IsQuillen` strictly weaker than
`IsQuillenEquivalence`. -/
theorem nontrivial_isQuillen_not_isQuillenEquivalence_bool :
    Nontrivial (DiscreteHomotopy Bool) ∧ Nontrivial (RightIndiscreteHomotopy Bool) ∧
      (discreteToRightIndiscreteAdj Bool).IsQuillen ∧
      ¬ (discreteToRightIndiscreteAdj Bool).IsQuillenEquivalence :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_isQuillenEquivalence_discreteToRightIndiscreteAdj_bool⟩

/-- `[Nontrivial]` witness on `Bool` of a Quillen equivalence between distinct model category
structures on the same category. -/
theorem nontrivial_isQuillenEquivalence_distinct_bool :
    Nontrivial (LeftIndiscreteHomotopy Bool) ∧ Nontrivial (RightIndiscreteHomotopy Bool) ∧
      ModelCategory.leftIndiscrete Bool ≠ ModelCategory.rightIndiscrete Bool ∧
      (leftToRightIndiscreteAdj Bool).IsQuillenEquivalence :=
  ⟨inferInstance, inferInstance, ModelCategory.extremal_pairwise_ne_bool.2.2, inferInstance⟩

/-- `[Nontrivial]` positive and negative witnesses for `Adjunction.IsQuillen` on `Bool`. -/
theorem nontrivial_isQuillen_and_not :
    Nontrivial (LeftIndiscreteHomotopy Bool) ∧ Nontrivial (RightIndiscreteHomotopy Bool) ∧
      (leftToRightIndiscreteAdj Bool).IsQuillen ∧ ¬ (rightToLeftIndiscreteAdj Bool).IsQuillen :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_isQuillen_rightToLeftIndiscreteAdj_of_not_isIso
      (f := homOfLE (Bool.false_le true)) fun _ ↦
        Bool.false_ne_true (leOfHom (inv (homOfLE (Bool.false_le true))) rfl)⟩

/-- `[Nontrivial]` positive and negative witnesses for `Functor.IsLeftQuillen` on `Bool`. -/
theorem nontrivial_isLeftQuillen_and_not :
    Nontrivial (LeftIndiscreteHomotopy Bool) ∧ Nontrivial (RightIndiscreteHomotopy Bool) ∧
      (leftToRightIndiscrete Bool).IsLeftQuillen ∧ ¬ (rightToLeftIndiscrete Bool).IsLeftQuillen :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_isLeftQuillen_rightToLeftIndiscrete_of_not_isIso
      (f := homOfLE (Bool.false_le true)) fun _ ↦
        Bool.false_ne_true (leOfHom (inv (homOfLE (Bool.false_le true))) rfl)⟩

/-- `[Nontrivial]` positive and negative witnesses for `Functor.IsRightQuillen` on `Bool`. -/
theorem nontrivial_isRightQuillen_and_not :
    Nontrivial (LeftIndiscreteHomotopy Bool) ∧ Nontrivial (RightIndiscreteHomotopy Bool) ∧
      (rightToLeftIndiscrete Bool).IsRightQuillen ∧ ¬ (leftToRightIndiscrete Bool).IsRightQuillen :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_isRightQuillen_leftToRightIndiscrete_of_not_isIso
      (f := homOfLE (Bool.false_le true)) fun _ ↦
        Bool.false_ne_true (leOfHom (inv (homOfLE (Bool.false_le true))) rfl)⟩

end ExtremalAdjunctions

end HomotopicalAlgebra
