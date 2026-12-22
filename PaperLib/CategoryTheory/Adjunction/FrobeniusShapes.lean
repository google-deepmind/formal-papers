module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.CategoryTheory.SingleObj
public import PaperLib.CategoryTheory.Adjunction.Frobenius

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Monoid, Strongly Connected, Coproduct-Small, and Discrete Frobenius Shapes

Specializing Frobenius diagram shapes (`CategoryTheory.IsFrobeniusCategory C I`) to concrete index
categories links ambidextrous limits and colimits to monoids with adjoined units, strong
connectivity of connected shapes, coproduct-smallness, and finite biproducts in preadditive
categories.

## Main declarations

- `isFrobeniusCategory_singleObj_of_unique`, `isFrobeniusCategory_singleObj_punit`,
  `isFrobeniusCategory_singleObj_withOne_of_unique`,
  `isFrobeniusCategory_singleObj_withOne_punit_of_hasLimitsOfShape`,
  `isFrobeniusCategory_singleObj_withOne_punit`, `isFrobeniusCategory_singleObj_withOne_of_group`:
  Frobenius single-object monoid shapes (`PUnit`, `WithOne M` for unique `M`, and `WithOne G`).
- `initialStepObj`, `initialStepDiagram`,
  `nonempty_hom_of_isFrobeniusCategory_of_exists_not_isInitial`: initial-object step diagrams and
  strong connectivity of small connected Frobenius shapes under non-initiality.
- `IsCoproductSmall`, `isCoproductSmall_iff`, `Retract.isCoproductSmall`,
  `IsCoproductSmall.of_iso`, `Iso.isCoproductSmall_iff`, `Equivalence.isCoproductSmall_iff`,
  `isCoproductSmall_of_isZero`, `Limits.coprodToProdMatrix`: coproduct-small objects, retract and
  equivalence permanence, and the canonical matrix morphism `∐ X ⟶ ∏ᶜ X`.
- `isFrobeniusCategory_discrete_of_finite`, `isIso_coprodToProdMatrix_of_isFrobeniusCategory`,
  `finite_of_isFrobeniusCategory_discrete`, `isFrobeniusCategory_discrete_iff_finite`,
  `isCoproductSmall_moduleCat_self`, `isFrobeniusCategory_moduleCat_discrete_iff_finite`:
  preadditive discrete finiteness theorem and module-category specialization.
- `isFrobeniusCategory_discrete_of_unique`, `isFrobeniusCategory_type_discrete_punit`,
  `not_isFrobeniusCategory_type_discrete_pempty`, `not_isFrobeniusCategory_type_discrete_bool`,
  `not_isFrobeniusCategory_type_walking_arrow`,
  `not_isFrobeniusCategory_moduleCat_int_discrete_nat`: `Type u` and `ModuleCat ℤ` witnesses.

## References

* Alexandru Chirvasitu, *When is the diagonal functor Frobenius?*, arXiv:0902.4012 (2009)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace CategoryTheory

open Category _root_.CategoryTheory.Functor Limits

/-! ### 1. Idempotent monoids, `WithOne G`, and strong connectivity -/

section MonoidShapesAndStrongConnectivity
universe w v u

/-- Every single-object category attached to a unique monoid `M` is Frobenius in every `C`. -/
instance isFrobeniusCategory_singleObj_of_unique {C : Type u} [Category.{v} C]
    (M : Type w) [Monoid M] [Unique M] : IsFrobeniusCategory C (SingleObj M) := by
  rw [isFrobeniusCategory_iff]
  let s₀ := SingleObj.star M
  let e : C ≌ SingleObj M ⥤ C :=
    { functor := Functor.const (SingleObj M), inverse := (evaluation (SingleObj M) C).obj s₀
      unitIso := Iso.refl (𝟭 C)
      counitIso := NatIso.ofComponents
        (fun F ↦ NatIso.ofComponents (fun x ↦ eqToIso (congrArg F.obj (Subsingleton.elim s₀ x)))
          (fun {x y} m ↦ by
            obtain rfl := Subsingleton.elim x s₀; obtain rfl := Subsingleton.elim y s₀
            obtain rfl := Subsingleton.elim m (𝟙 s₀); simp))
        (fun α ↦ by ext x; obtain rfl := Subsingleton.elim x s₀; simp) }
  have : (Functor.const (SingleObj M) : C ⥤ SingleObj M ⥤ C).IsEquivalence :=
    e.isEquivalence_functor
  infer_instance

/-- The trivial single-object category `SingleObj PUnit` is Frobenius in every category `C`. -/
instance isFrobeniusCategory_singleObj_punit {C : Type u} [Category.{v} C] :
    IsFrobeniusCategory C (SingleObj PUnit.{w + 1}) := inferInstance

section WithOneUnique
variable {C : Type u} [Category.{v} C]

private lemma withOne_unique_mul_default {M : Type w} [Semigroup M] [Unique M] (m : WithOne M) :
    m * ((default : M) : WithOne M) = ((default : M) : WithOne M) := by
  induction m using WithOne.recOneCoe with
  | one => simp
  | coe _ => rw [← WithOne.coe_mul]; exact congrArg _ (Subsingleton.elim _ _)

private lemma withOne_unique_default_mul {M : Type w} [Semigroup M] [Unique M] (m : WithOne M) :
    ((default : M) : WithOne M) * m = ((default : M) : WithOne M) := by
  induction m using WithOne.recOneCoe with
  | one => simp
  | coe _ => rw [← WithOne.coe_mul]; exact congrArg _ (Subsingleton.elim _ _)

@[simps, implicit_reducible]
private def idempotentCone {M : Type w} [Semigroup M] [Unique M]
    (F : SingleObj (WithOne M) ⥤ C) : Cone F where
  pt := F.obj (SingleObj.star (WithOne M))
  π := { app := fun _ ↦ F.map (((default : M) : WithOne M) : SingleObj.star (WithOne M) ⟶ _)
         naturality := fun {x y} m ↦ by
           obtain rfl := Subsingleton.elim x (SingleObj.star (WithOne M))
           obtain rfl := Subsingleton.elim y (SingleObj.star (WithOne M))
           dsimp; rw [id_comp, ← F.map_comp]
           exact congrArg F.map (withOne_unique_mul_default m).symm }

@[simps, implicit_reducible]
private def idempotentCocone {M : Type w} [Semigroup M] [Unique M]
    (F : SingleObj (WithOne M) ⥤ C) : Cocone F where
  pt := F.obj (SingleObj.star (WithOne M))
  ι := { app := fun _ ↦ F.map (((default : M) : WithOne M) : SingleObj.star (WithOne M) ⟶ _)
         naturality := fun {x y} m ↦ by
           obtain rfl := Subsingleton.elim x (SingleObj.star (WithOne M))
           obtain rfl := Subsingleton.elim y (SingleObj.star (WithOne M))
           dsimp; rw [comp_id, ← F.map_comp]
           exact congrArg F.map (withOne_unique_default_mul m) }

@[simps]
private noncomputable def singleObjWithOneUniqueIso {M : Type w} [Semigroup M] [Unique M]
    (F : SingleObj (WithOne M) ⥤ C) [HasLimit F] [HasColimit F] : limit F ≅ colimit F :=
  let s₀ := SingleObj.star (WithOne M)
  let e₀ : s₀ ⟶ s₀ := ((default : M) : WithOne M)
  { hom := limit.π F s₀ ≫ colimit.ι F s₀
    inv := colimit.desc F (idempotentCocone F) ≫ limit.lift F (idempotentCone F)
    hom_inv_id := by
      apply limit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀
      have he : (e₀ ≫ e₀ : s₀ ⟶ s₀) = e₀ := withOne_unique_mul_default e₀
      rw [assoc, assoc, assoc, limit.lift_π, ← assoc (colimit.ι F s₀), colimit.ι_desc]
      dsimp; rw [← F.map_comp, he, limit.w F e₀, id_comp]
    inv_hom_id := by
      apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀
      have he : (e₀ ≫ e₀ : s₀ ⟶ s₀) = e₀ := withOne_unique_mul_default e₀
      rw [assoc, colimit.ι_desc_assoc, limit.lift_π_assoc]
      dsimp; rw [← F.map_comp_assoc, he, colimit.w F e₀, comp_id] }

/-- For any unique semigroup `M`, `SingleObj (WithOne M)` is a Frobenius diagram shape whenever
`C` has limits and colimits of shape `SingleObj (WithOne M)`. -/
theorem isFrobeniusCategory_singleObj_withOne_of_unique (M : Type w) [Semigroup M] [Unique M]
    [HasLimitsOfShape (SingleObj (WithOne M)) C] [HasColimitsOfShape (SingleObj (WithOne M)) C] :
    IsFrobeniusCategory C (SingleObj (WithOne M)) := by
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  exact ⟨NatIso.ofComponents (fun F ↦ singleObjWithOneUniqueIso F) fun α ↦ by
    change limMap α ≫ limit.π _ _ ≫ colimit.ι _ _ = (limit.π _ _ ≫ colimit.ι _ _) ≫ colimMap α
    rw [limMap_π_assoc, assoc, ι_colimMap]⟩

/-- Specialization of `isFrobeniusCategory_singleObj_withOne_of_unique` to `WithOne PUnit`. -/
theorem isFrobeniusCategory_singleObj_withOne_punit_of_hasLimitsOfShape
    [HasLimitsOfShape (SingleObj (WithOne PUnit.{w + 1})) C]
    [HasColimitsOfShape (SingleObj (WithOne PUnit.{w + 1})) C] :
    IsFrobeniusCategory C (SingleObj (WithOne PUnit.{w + 1})) :=
  isFrobeniusCategory_singleObj_withOne_of_unique PUnit.{w + 1}

/-- In a complete and cocomplete category `C`, `SingleObj (WithOne PUnit.{v + 1})` is Frobenius. -/
instance isFrobeniusCategory_singleObj_withOne_punit [HasLimits C] [HasColimits C] :
    IsFrobeniusCategory C (SingleObj (WithOne PUnit.{v + 1})) := by
  have := hasLimitsOfSizeShrink.{v, 0, 0, v} C
  have := hasColimitsOfSizeShrink.{v, 0, 0, v} C
  exact aux
where
  aux [HasLimitsOfSize.{v, 0} C] [HasColimitsOfSize.{v, 0} C] :
      IsFrobeniusCategory C (SingleObj (WithOne PUnit.{v + 1})) :=
    isFrobeniusCategory_singleObj_withOne_of_unique PUnit.{v + 1}

end WithOneUnique

section WithOneGroup

private def punitToWithOneGroupHom (G : Type v) [Monoid G] :
    WithOne PUnit.{v + 1} →* WithOne G :=
  WithOne.mapMulHom ⟨fun _ ↦ (1 : G), fun _ _ ↦ (mul_one 1).symm⟩

@[implicit_reducible]
private def restrictIdemFunctor (G : Type v) [Monoid G] :
    SingleObj (WithOne PUnit.{v + 1}) ⥤ SingleObj (WithOne G) :=
  (punitToWithOneGroupHom G).toFunctor

variable {C : Type u} [Category.{v} C] {G : Type v} [Group G]

@[implicit_reducible]
private def toWithOneEnd (g : G) : SingleObj.star (WithOne G) ⟶ SingleObj.star (WithOne G) :=
  (g : WithOne G)

private lemma idem_lift_π_map [HasLimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C]
    (F : SingleObj (WithOne G) ⥤ C) (g : G) :
    let F₀ := restrictIdemFunctor G ⋙ F
    let sM := SingleObj.star (WithOne PUnit.{v + 1})
    (limit.π F₀ sM ≫ F.map (toWithOneEnd g) ≫ limit.lift F₀ (idempotentCone F₀)) ≫
      limit.π F₀ sM = limit.π F₀ sM ≫ F.map (toWithOneEnd g) := by
  intro F₀ sM; rw [assoc, assoc, limit.lift_π]
  dsimp [idempotentCone, F₀, restrictIdemFunctor, punitToWithOneGroupHom]; rw [← F.map_comp]
  have hmul : toWithOneEnd g ≫ toWithOneEnd (1 : G) = toWithOneEnd g := by
    change ((1 : G) : WithOne G) * (g : WithOne G) = (g : WithOne G)
    rw [← WithOne.coe_mul, one_mul]
  exact congrArg (limit.π F₀ sM ≫ F.map ·) hmul

private lemma map_idem_ι_desc [HasColimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C]
    (F : SingleObj (WithOne G) ⥤ C) (g : G) :
    let F₀ := restrictIdemFunctor G ⋙ F
    let sM := SingleObj.star (WithOne PUnit.{v + 1})
    colimit.ι F₀ sM ≫ colimit.desc F₀ (idempotentCocone F₀) ≫
      F.map (toWithOneEnd g) ≫ colimit.ι F₀ sM = F.map (toWithOneEnd g) ≫ colimit.ι F₀ sM := by
  intro F₀ sM; rw [colimit.ι_desc_assoc]
  dsimp [idempotentCocone, F₀, restrictIdemFunctor, punitToWithOneGroupHom]
  rw [← assoc, ← F.map_comp]
  have hmul : toWithOneEnd (1 : G) ≫ toWithOneEnd g = toWithOneEnd g := by
    change (g : WithOne G) * ((1 : G) : WithOne G) = (g : WithOne G)
    rw [← WithOne.coe_mul, mul_one]
  exact congrArg (F.map · ≫ colimit.ι F₀ sM) hmul

@[simps, implicit_reducible]
private noncomputable def groupLimActionObj
    [HasLimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C]
    (F : SingleObj (WithOne G) ⥤ C) : SingleObj G ⥤ C where
  obj _ := limit (restrictIdemFunctor G ⋙ F)
  map g := limit.π (restrictIdemFunctor G ⋙ F) (SingleObj.star _) ≫
    F.map (toWithOneEnd g) ≫ limit.lift (restrictIdemFunctor G ⋙ F) (idempotentCone _)
  map_id x := by
    obtain rfl := Subsingleton.elim x (SingleObj.star G)
    apply limit.hom_ext; intro y
    obtain rfl := Subsingleton.elim y (SingleObj.star (WithOne PUnit.{v + 1}))
    rw [show (𝟙 (SingleObj.star G) : G) = 1 from rfl, idem_lift_π_map F 1, id_comp]
    exact limit.w (restrictIdemFunctor G ⋙ F)
      ((PUnit.unit : WithOne PUnit.{v + 1}) : SingleObj.star _ ⟶ _)
  map_comp {x y z} g h := by
    obtain rfl := Subsingleton.elim x (SingleObj.star G)
    obtain rfl := Subsingleton.elim y (SingleObj.star G)
    obtain rfl := Subsingleton.elim z (SingleObj.star G)
    apply limit.hom_ext; intro w
    obtain rfl := Subsingleton.elim w (SingleObj.star (WithOne PUnit.{v + 1}))
    rw [show (g ≫ h : G) = h * g from rfl, idem_lift_π_map F (h * g), assoc, idem_lift_π_map F h,
      ← assoc, idem_lift_π_map F g, assoc, ← F.map_comp]; rfl

@[simps, implicit_reducible]
private noncomputable def groupLimActionFunctor
    [HasLimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C] :
    (SingleObj (WithOne G) ⥤ C) ⥤ (SingleObj G ⥤ C) where
  obj := groupLimActionObj
  map {F₁ F₂} α := SingleObj.natTrans (limMap (Functor.whiskerLeft (restrictIdemFunctor G) α))
    fun g ↦ by
      apply limit.hom_ext; intro x
      obtain rfl := Subsingleton.elim x (SingleObj.star (WithOne PUnit.{v + 1})); dsimp
      rw [assoc, limMap_π, ← assoc, idem_lift_π_map F₁ g, assoc]
      have hnat := α.naturality (toWithOneEnd g)
      change _ ≫ F₁.map (toWithOneEnd g) ≫ α.app (SingleObj.star (WithOne G)) = _
      rw [hnat, assoc (limMap _), idem_lift_π_map F₂ g, limMap_π_assoc]; rfl

@[simps, implicit_reducible]
private noncomputable def groupColimActionObj
    [HasColimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C]
    (F : SingleObj (WithOne G) ⥤ C) : SingleObj G ⥤ C where
  obj _ := colimit (restrictIdemFunctor G ⋙ F)
  map g := colimit.desc (restrictIdemFunctor G ⋙ F) (idempotentCocone _) ≫
    F.map (toWithOneEnd g) ≫ colimit.ι (restrictIdemFunctor G ⋙ F) (SingleObj.star _)
  map_id x := by
    obtain rfl := Subsingleton.elim x (SingleObj.star G)
    apply colimit.hom_ext; intro y
    obtain rfl := Subsingleton.elim y (SingleObj.star (WithOne PUnit.{v + 1}))
    rw [show (𝟙 (SingleObj.star G) : G) = 1 from rfl, map_idem_ι_desc F 1, comp_id]
    exact colimit.w (restrictIdemFunctor G ⋙ F)
      ((PUnit.unit : WithOne PUnit.{v + 1}) : SingleObj.star _ ⟶ _)
  map_comp {x y z} g h := by
    obtain rfl := Subsingleton.elim x (SingleObj.star G)
    obtain rfl := Subsingleton.elim y (SingleObj.star G)
    obtain rfl := Subsingleton.elim z (SingleObj.star G)
    apply colimit.hom_ext; intro w
    obtain rfl := Subsingleton.elim w (SingleObj.star (WithOne PUnit.{v + 1}))
    rw [show (g ≫ h : G) = h * g from rfl, map_idem_ι_desc F (h * g), ← assoc, map_idem_ι_desc F g,
      assoc, map_idem_ι_desc F h, ← F.map_comp_assoc]; rfl

@[simps, implicit_reducible]
private noncomputable def groupColimActionFunctor
    [HasColimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C] :
    (SingleObj (WithOne G) ⥤ C) ⥤ (SingleObj G ⥤ C) where
  obj := groupColimActionObj
  map {F₁ F₂} α := SingleObj.natTrans (colimMap (Functor.whiskerLeft (restrictIdemFunctor G) α))
    fun g ↦ by
      apply colimit.hom_ext; intro x
      obtain rfl := Subsingleton.elim x (SingleObj.star (WithOne PUnit.{v + 1})); dsimp
      rw [← assoc, map_idem_ι_desc F₁ g, assoc, ι_colimMap, ι_colimMap_assoc, map_idem_ι_desc F₂ g]
      dsimp [restrictIdemFunctor]; exact α.naturality_assoc (toWithOneEnd g) _

private noncomputable def groupActionIntertwinerIso
    [HasLimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C]
    [HasColimitsOfShape (SingleObj (WithOne PUnit.{v + 1})) C] :
    groupLimActionFunctor (C := C) (G := G) ≅ groupColimActionFunctor :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun _ ↦ singleObjWithOneUniqueIso (restrictIdemFunctor G ⋙ F))
      (fun {x y} g ↦ by
        obtain rfl := Subsingleton.elim x (SingleObj.star G)
        obtain rfl := Subsingleton.elim y (SingleObj.star G)
        dsimp [singleObjWithOneUniqueIso]
        rw [← assoc _ (limit.π _ _), idem_lift_π_map F g]; simp only [assoc]
        rw [map_idem_ι_desc F g]))
    (fun _ ↦ by
      ext _
      simp only [NatTrans.comp_app, groupLimActionFunctor_map, groupColimActionFunctor_map,
        SingleObj.natTrans_app, NatIso.ofComponents_hom_app, singleObjWithOneUniqueIso_hom,
        limMap_π_assoc, assoc, ι_colimMap])

private noncomputable def withOneGroupLimIso [HasLimitsOfSize.{v, 0} C] :
    (lim : (SingleObj (WithOne G) ⥤ C) ⥤ C) ≅ groupLimActionFunctor ⋙ lim :=
  let sM := SingleObj.star (WithOne PUnit.{v + 1})
  let sG := SingleObj.star G
  let sW := SingleObj.star (WithOne G)
  NatIso.ofComponents
    (fun F ↦
      let F₀ := restrictIdemFunctor G ⋙ F
      { hom := limit.lift (groupLimActionObj F)
          { pt := limit F
            π := { app := fun _ ↦ limit.lift F₀ ((limit.cone F).whisker (restrictIdemFunctor G))
                   naturality := fun {x y} g ↦ by
                     obtain rfl := Subsingleton.elim x sG; obtain rfl := Subsingleton.elim y sG
                     dsimp; rw [id_comp]; apply limit.hom_ext; intro z
                     obtain rfl := Subsingleton.elim z sM
                     rw [assoc, idem_lift_π_map F g, limit.lift_π, ← assoc, limit.lift_π]
                     exact (limit.w F (toWithOneEnd g)).symm } }
        inv := limit.lift F
          { pt := limit (groupLimActionObj F)
            π := { app := fun _ ↦ limit.π (groupLimActionObj F) sG ≫ limit.π F₀ sM
                   naturality := fun {x y} m ↦ by
                     obtain rfl := Subsingleton.elim x sW; obtain rfl := Subsingleton.elim y sW
                     dsimp; rw [id_comp]
                     induction m using WithOne.recOneCoe with
                     | one =>
                       rw [show ((1 : WithOne G) : sW ⟶ sW) = 𝟙 sW from rfl, F.map_id, comp_id]
                     | coe g =>
                       let gEnd : sG ⟶ sG := g
                       have hw := limit.w (groupLimActionObj F) (j := sG) (j' := sG) gEnd
                       change _ = (limit.π (groupLimActionObj F) sG ≫ limit.π F₀ sM) ≫
                         F.map (toWithOneEnd g)
                       rw [assoc, ← idem_lift_π_map F g, ← assoc]
                       exact congrArg (· ≫ _) hw.symm } }
        hom_inv_id := by
          apply limit.hom_ext; intro x; obtain rfl := Subsingleton.elim x sW; simp; rfl
        inv_hom_id := by
          apply limit.hom_ext; intro x; obtain rfl := Subsingleton.elim x sG
          dsimp; rw [assoc, limit.lift_π]; dsimp [F₀]; apply limit.hom_ext; intro y
          obtain rfl := Subsingleton.elim y sM; simp })
    (fun _ ↦ by
      apply limit.hom_ext; intro x; obtain rfl := Subsingleton.elim x sG
      dsimp; rw [assoc, limit.lift_π, assoc, limMap_π, limit.lift_π_assoc]
      dsimp; apply limit.hom_ext; intro y; obtain rfl := Subsingleton.elim y sM; simp)

private noncomputable def withOneGroupColimIso [HasColimitsOfSize.{v, 0} C] :
    (colim : (SingleObj (WithOne G) ⥤ C) ⥤ C) ≅ groupColimActionFunctor ⋙ colim :=
  let sM := SingleObj.star (WithOne PUnit.{v + 1})
  let sG := SingleObj.star G
  let sW := SingleObj.star (WithOne G)
  NatIso.ofComponents
    (fun F ↦
      let F₀ := restrictIdemFunctor G ⋙ F
      { hom := colimit.desc F
          { pt := colimit (groupColimActionObj F)
            ι := { app := fun _ ↦ colimit.ι F₀ sM ≫ colimit.ι (groupColimActionObj F) sG
                   naturality := fun {x y} m ↦ by
                     obtain rfl := Subsingleton.elim x sW; obtain rfl := Subsingleton.elim y sW
                     dsimp; rw [comp_id]
                     induction m using WithOne.recOneCoe with
                     | one =>
                       rw [show ((1 : WithOne G) : sW ⟶ sW) = 𝟙 sW from rfl, F.map_id, id_comp]
                     | coe g =>
                       let gEnd : sG ⟶ sG := g
                       have hw := congrArg (colimit.ι F₀ sM ≫ ·)
                         (colimit.w (groupColimActionObj F) (j := sG) (j' := sG) gEnd)
                       dsimp [groupColimActionObj] at hw
                       have hm := congrArg (· ≫ colimit.ι (groupColimActionObj F) sG)
                         (map_idem_ι_desc F g)
                       simp only [assoc] at hw hm ⊢; exact hm.symm.trans hw } }
        inv := colimit.desc (groupColimActionObj F)
          { pt := colimit F
            ι := { app := fun _ ↦
                     colimit.desc F₀ ((colimit.cocone F).whisker (restrictIdemFunctor G))
                   naturality := fun {x y} g ↦ by
                     obtain rfl := Subsingleton.elim x sG; obtain rfl := Subsingleton.elim y sG
                     dsimp; rw [comp_id]; apply colimit.hom_ext; intro z
                     obtain rfl := Subsingleton.elim z sM
                     rw [← assoc, map_idem_ι_desc F g, assoc, colimit.ι_desc]
                     dsimp [restrictIdemFunctor]; exact colimit.w F (toWithOneEnd g) } }
        hom_inv_id := by
          apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x sW; simp; rfl
        inv_hom_id := by
          apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x sG
          dsimp; rw [colimit.ι_desc_assoc]; dsimp [F₀]; apply colimit.hom_ext; intro y
          obtain rfl := Subsingleton.elim y sM; simp })
    (fun _ ↦ by
      apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x sW
      dsimp; rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
      dsimp; simp only [assoc]; rw [ι_colimMap, SingleObj.natTrans_app, ι_colimMap_assoc]; rfl)

/-- For a group `G` in a complete and cocomplete category `C`, if `SingleObj G` is a Frobenius
diagram shape in `C`, then `SingleObj (WithOne G)` is also a Frobenius diagram shape in `C`. -/
theorem isFrobeniusCategory_singleObj_withOne_of_group [HasLimits C] [HasColimits C]
    [IsFrobeniusCategory C (SingleObj G)] : IsFrobeniusCategory C (SingleObj (WithOne G)) := by
  have := hasLimitsOfSizeShrink.{v, 0, 0, v} C
  have := hasColimitsOfSizeShrink.{v, 0, 0, v} C
  obtain ⟨eG⟩ :=
    (isFrobeniusCategory_iff_nonempty_lim_iso_colim (C := C) (I := SingleObj G)).mp inferInstance
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  exact ⟨withOneGroupLimIso ≪≫ Functor.isoWhiskerRight groupActionIntertwinerIso lim ≪≫
    Functor.isoWhiskerLeft groupColimActionFunctor eG ≪≫ withOneGroupColimIso.symm⟩

end WithOneGroup

section InitialStep
variable {C : Type u} [Category.{v} C] [HasInitial C] {I : Type v} [SmallCategory I]

/-- Object value of `CategoryTheory.initialStepDiagram` at `z : I`. -/
noncomputable def initialStepObj (j : I) (c : C) (z : I) : C :=
  @dite _ (Nonempty (z ⟶ j)) (Classical.propDecidable _) (fun _ ↦ ⊥_ C) (fun _ ↦ c)

/-- On objects admitting a morphism to `j`, `initialStepObj j c z` equals `⊥_ C`. -/
lemma initialStepObj_pos (j : I) (c : C) {z : I} (hz : Nonempty (z ⟶ j)) :
    initialStepObj j c z = ⊥_ C :=
  dite_eq_left hz

/-- On objects admitting no morphism to `j`, `initialStepObj j c z` equals `c`. -/
lemma initialStepObj_neg (j : I) (c : C) {z : I} (hz : ¬ Nonempty (z ⟶ j)) :
    initialStepObj j c z = c :=
  dite_eq_right hz

/-- Step diagram `I ⥤ C` associated to `j : I` and `c : C`, sending `{z | Nonempty (z ⟶ j)}` to
`⊥_ C` and its complement to `c`. -/
@[implicit_reducible]
noncomputable def initialStepDiagram (j : I) (c : C) : I ⥤ C where
  obj := initialStepObj j c
  map {x y} f :=
    @dite _ (Nonempty (x ⟶ j)) (Classical.propDecidable _)
      (fun hx ↦ eqToHom (initialStepObj_pos j c hx) ≫ initial.to _)
      (fun hx ↦ @dite _ (Nonempty (y ⟶ j)) (Classical.propDecidable _)
        (fun hy ↦ False.elim (hx (hy.elim fun g ↦ ⟨f ≫ g⟩)))
        (fun hy ↦ eqToHom ((initialStepObj_neg j c hx).trans (initialStepObj_neg j c hy).symm)))
  map_id x := by
    classical
    by_cases hx : Nonempty (x ⟶ j)
    · exact (initialIsInitial.ofIso (eqToIso (initialStepObj_pos j c hx)).symm).hom_ext _ _
    · rw [dite_eq_right hx, dite_eq_right hx, eqToHom_refl]
  map_comp {x y z} f g := by
    classical
    by_cases hx : Nonempty (x ⟶ j)
    · exact (initialIsInitial.ofIso (eqToIso (initialStepObj_pos j c hx)).symm).hom_ext _ _
    · have hy : ¬ Nonempty (y ⟶ j) := fun ⟨h⟩ ↦ hx ⟨f ≫ h⟩
      have hz : ¬ Nonempty (z ⟶ j) := fun ⟨h⟩ ↦ hy ⟨g ≫ h⟩
      simp only [dite_eq_right hx, dite_eq_right hy, dite_eq_right hz, eqToHom_trans]

/-- Definitional formula for `CategoryTheory.initialStepDiagram` on objects. -/
lemma initialStepDiagram_def (j : I) (c : C) (z : I) :
    (initialStepDiagram j c).obj z = initialStepObj j c z := rfl

@[simp, grind =]
lemma initialStepDiagram_obj_of_nonempty (j : I) (c : C) {z : I} (hz : Nonempty (z ⟶ j)) :
    (initialStepDiagram j c).obj z = ⊥_ C := initialStepObj_pos j c hz

/-- When `z ⟶ j` is empty, `(initialStepDiagram j c).obj z` evaluates to `c`. -/
lemma initialStepDiagram_obj_of_not_nonempty (j : I) (c : C) {z : I} (hz : ¬ Nonempty (z ⟶ j)) :
    (initialStepDiagram j c).obj z = c := initialStepObj_neg j c hz

@[simps, implicit_reducible]
private noncomputable def initialStepCone (j : I) (c : C) : Cone (initialStepDiagram j c) where
  pt := ⊥_ C
  π := { app := fun z ↦ initial.to ((initialStepDiagram j c).obj z)
         naturality := fun _ _ _ ↦ initial.hom_ext _ _ }

private noncomputable def isLimitInitialStepCone [IsConnected I] (j : I) (c : C) :
    IsLimit (initialStepCone j c) :=
  let hj : Nonempty (j ⟶ j) := ⟨𝟙 j⟩
  { lift := fun s ↦ s.π.app j ≫ eqToHom (initialStepDiagram_obj_of_nonempty j c hj)
    fac := fun s z ↦ by
      dsimp
      let m₀ : s.pt ⟶ ⊥_ C := s.π.app j ≫ eqToHom (initialStepDiagram_obj_of_nonempty j c hj)
      let P : I → ULift.{v} Prop := fun w ↦ ULift.up (m₀ ≫ initial.to _ = s.π.app w)
      have hInitObj {u : I} (hu : Nonempty (u ⟶ j)) : IsInitial ((initialStepDiagram j c).obj u) :=
        initialIsInitial.ofIso (eqToIso (initialStepDiagram_obj_of_nonempty j c hu)).symm
      have hPj : (P j).down := by
        have hid : eqToHom (initialStepDiagram_obj_of_nonempty j c hj) ≫
            initial.to ((initialStepDiagram j c).obj j) = 𝟙 _ := (hInitObj hj).hom_ext _ _
        change (s.π.app j ≫ eqToHom _) ≫ initial.to _ = s.π.app j; rw [assoc, hid, comp_id]
      have hAllA (u : I) (hu : Nonempty (u ⟶ j)) : (P u).down := by
        obtain ⟨g⟩ := id hu
        have hmap : (initialStepDiagram j c).map g ≫
            eqToHom (initialStepDiagram_obj_of_nonempty j c hj) ≫
            initial.to ((initialStepDiagram j c).obj u) = 𝟙 _ := (hInitObj hu).hom_ext _ _
        have h1 := congrArg (· ≫ eqToHom (initialStepDiagram_obj_of_nonempty j c hj) ≫
          initial.to ((initialStepDiagram j c).obj u)) (s.w g)
        change (s.π.app u ≫ (initialStepDiagram j c).map g) ≫ _ = s.π.app j ≫ _ at h1
        rw [assoc, hmap, comp_id] at h1; exact (assoc _ _ _).trans h1.symm
      have hStep (u w : I) (f : u ⟶ w) : P u = P w := by
        apply ULift.ext; apply propext; refine ⟨fun huP ↦ ?_, fun hwP ↦ ?_⟩
        · have huEq : m₀ ≫ initial.to _ = s.π.app u := huP
          change m₀ ≫ initial.to _ = s.π.app w
          rw [← s.w f, ← huEq, assoc m₀]; exact congrArg (m₀ ≫ ·) (initial.hom_ext _ _)
        · by_cases hu : Nonempty (u ⟶ j)
          · exact hAllA u hu
          · have hw_not : ¬ Nonempty (w ⟶ j) := fun ⟨g⟩ ↦ hu ⟨f ≫ g⟩
            have heqUW := (initialStepDiagram_obj_of_not_nonempty j c hu).trans
              (initialStepDiagram_obj_of_not_nonempty j c hw_not).symm
            have hmap : (initialStepDiagram j c).map f = eqToHom heqUW := by
              dsimp [initialStepDiagram]; rw [dite_eq_right hu, dite_eq_right hw_not]
            have hw := s.w f; rw [hmap] at hw
            have hwEq : m₀ ≫ initial.to _ = s.π.app w := hwP
            change m₀ ≫ initial.to _ = s.π.app u
            rw [← cancel_mono (eqToHom heqUW), hw, ← hwEq, assoc]
            exact congrArg (m₀ ≫ ·) (initial.hom_ext _ _)
      exact (congrArg ULift.down (constant_of_preserves_morphisms P hStep z j)).mpr hPj
    uniq := fun s m hm ↦ by
      dsimp [initialStepCone] at m hm ⊢
      have h1 := congrArg (· ≫ eqToHom (initialStepDiagram_obj_of_nonempty j c hj)) (hm j)
      rwa [assoc, initialIsInitial.hom_ext (initial.to _ ≫ _) (𝟙 (⊥_ C)), comp_id] at h1 }

end InitialStep

/-- If a complete and cocomplete category `C` contains a non-initial object `c`, then every small
connected Frobenius diagram shape `I` in `C` is strongly connected (`Nonempty (i ⟶ j)` for all
`i, j : I`). -/
theorem nonempty_hom_of_isFrobeniusCategory_of_exists_not_isInitial
    {C : Type u} [Category.{v} C] [HasLimits C] [HasColimits C]
    (hc : ∃ c : C, ¬ Nonempty (IsInitial c)) {I : Type v} [SmallCategory I] [IsConnected I]
    [IsFrobeniusCategory C I] (i j : I) : Nonempty (i ⟶ j) := by
  by_contra hij; obtain ⟨c, hcNotInit⟩ := hc
  let F : I ⥤ C := initialStepDiagram j c
  obtain ⟨eFrob⟩ :=
    (isFrobeniusCategory_iff_nonempty_lim_iso_colim (C := C) (I := I)).mp inferInstance
  have hColimInit : IsInitial (colimit F) :=
    (initialIsInitial.ofIso ((isLimitInitialStepCone j c).conePointUniqueUpToIso
      (limit.isLimit F))).ofIso (eFrob.app F)
  let Q : ObjectProperty I := fun z ↦ ¬ Nonempty (z ⟶ j)
  let B := Q.FullSubcategory
  have hiQ : Q i := hij
  let k₀ : ConnectedComponents B := ConnectedComponents.mk ⟨i, hiQ⟩
  let g₀ (Z : C) : c ⟶ Z :=
    eqToHom (initialStepDiagram_obj_of_not_nonempty j c hiQ).symm ≫ colimit.ι F i ≫ hColimInit.to Z
  refine hcNotInit ⟨IsInitial.ofUniqueHom g₀ fun Z g ↦ ?_⟩
  let coconeOf (φ : ConnectedComponents B → (c ⟶ Z)) : Cocone F :=
    { pt := Z
      ι := { app := fun z ↦ @dite _ (Nonempty (z ⟶ j)) (Classical.propDecidable _)
               (fun hz ↦ eqToHom (initialStepDiagram_obj_of_nonempty j c hz) ≫ initial.to Z)
               (fun hz ↦ eqToHom (initialStepDiagram_obj_of_not_nonempty j c hz) ≫
                 φ (ConnectedComponents.mk ⟨z, hz⟩))
             naturality := fun u w f ↦ by
               by_cases hu : Nonempty (u ⟶ j)
               · exact (initialIsInitial.ofIso
                   (eqToIso (initialStepDiagram_obj_of_nonempty j c hu)).symm).hom_ext _ _
               · have hw : ¬ Nonempty (w ⟶ j) := fun ⟨h⟩ ↦ hu ⟨f ≫ h⟩
                 dsimp [F, initialStepDiagram]
                 rw [comp_id, dite_eq_right hu, dite_eq_right hw, dite_eq_right hw,
                   dite_eq_right hu]
                 have hmk : ConnectedComponents.mk (⟨u, hu⟩ : B) =
                     ConnectedComponents.mk (⟨w, hw⟩ : B) :=
                   Quotient.sound (Zigzag.of_hom (ObjectProperty.homMk f))
                 rw [← hmk, eqToHom_trans_assoc] } }
  let φ₁ : ConnectedComponents B → (c ⟶ Z) := fun k ↦
    @ite _ (k = k₀) (Classical.propDecidable _) g (g₀ Z)
  let φ₂ : ConnectedComponents B → (c ⟶ Z) := fun _ ↦ g₀ Z
  have hApp : (coconeOf φ₁).ι.app i = (coconeOf φ₂).ι.app i := by
    rw [← colimit.ι_desc (coconeOf φ₁) i, ← colimit.ι_desc (coconeOf φ₂) i,
      hColimInit.hom_ext (colimit.desc F (coconeOf φ₁)) (colimit.desc F (coconeOf φ₂))]
  dsimp [coconeOf, φ₁, φ₂] at hApp
  rw [dite_eq_right hiQ, dite_eq_right hiQ,
    ite_eq_left (rfl : ConnectedComponents.mk ⟨i, hiQ⟩ = k₀)] at hApp
  rwa [cancel_epi (eqToHom (initialStepDiagram_obj_of_not_nonempty j c hiQ))] at hApp

end MonoidShapesAndStrongConnectivity

/-! ### 2. Coproduct-small objects and discrete Frobenius shapes -/

section CoproductSmallAndDiscreteShapes
universe w v v' u u'

/-- An object `X : C` is `w`-*coproduct-small* (`IsCoproductSmall.{w} X`) if every morphism
`f : X ⟶ ∐ Y` into a `w`-indexed coproduct (whose finite subcoproducts exist) factors through the
coproduct over some `Finset J`. -/
class IsCoproductSmall {C : Type u} [Category.{v} C] (X : C) : Prop where
  /-- Finite-subcoproduct factorization of morphisms out of `X`. -/
  exists_finset_factorization :
    ∀ ⦃J : Type w⦄ (Y : J → C) [HasCoproduct Y] [∀ F : Finset J, HasCoproduct (fun j : F ↦ Y j.val)]
      (f : X ⟶ ∐ Y),
      ∃ (F : Finset J) (g : X ⟶ ∐ fun j : F ↦ Y j.val),
        f = g ≫ Limits.Sigma.desc fun j : F ↦ Limits.Sigma.ι Y j.val

@[simp, grind =]
theorem isCoproductSmall_iff {C : Type u} [Category.{v} C] (X : C) :
    IsCoproductSmall.{w} X ↔
      ∀ ⦃J : Type w⦄ (Y : J → C) [HasCoproduct Y]
        [∀ F : Finset J, HasCoproduct (fun j : F ↦ Y j.val)] (f : X ⟶ ∐ Y),
        ∃ (F : Finset J) (g : X ⟶ ∐ fun j : F ↦ Y j.val),
          f = g ≫ Limits.Sigma.desc fun j : F ↦ Limits.Sigma.ι Y j.val :=
  ⟨fun h ↦ h.exists_finset_factorization, fun h ↦ ⟨h⟩⟩

/-- Retracts of `w`-coproduct-small objects are `w`-coproduct-small. -/
theorem Retract.isCoproductSmall {C : Type u} [Category.{v} C] {X Y : C} (r : Retract X Y)
    [hY : IsCoproductSmall.{w} Y] : IsCoproductSmall.{w} X where
  exists_finset_factorization {_} Z _ _ f := by
    obtain ⟨F, g, hg⟩ := hY.exists_finset_factorization Z (r.r ≫ f)
    exact ⟨F, r.i ≫ g, by rw [assoc, ← hg, ← assoc, r.retract, id_comp]⟩

/-- Transport `CategoryTheory.IsCoproductSmall` along an isomorphism. -/
theorem IsCoproductSmall.of_iso {C : Type u} [Category.{v} C] {X Y : C} (e : X ≅ Y)
    [IsCoproductSmall.{w} X] : IsCoproductSmall.{w} Y := e.symm.retract.isCoproductSmall

/-- Isomorphic objects are simultaneously `w`-coproduct-small. -/
theorem Iso.isCoproductSmall_iff {C : Type u} [Category.{v} C] {X Y : C} (e : X ≅ Y) :
    IsCoproductSmall.{w} X ↔ IsCoproductSmall.{w} Y :=
  ⟨fun _ ↦ IsCoproductSmall.of_iso e, fun _ ↦ IsCoproductSmall.of_iso e.symm⟩

private lemma isCoproductSmall_map_equivalence {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (eqv : C ≌ D) (A : C) [hA : IsCoproductSmall.{w} A] :
    IsCoproductSmall.{w} (eqv.functor.obj A) := by
  refine ⟨fun {J} Y _ _ f ↦ ?_⟩
  have hCoprodY : HasCoproduct (fun j : J ↦ eqv.inverse.obj (Y j)) :=
    HasColimit.mk ⟨_, isColimitOfHasCoproductOfPreservesColimit eqv.inverse Y⟩
  have hCoprodFin (F : Finset J) : HasCoproduct (fun j : F ↦ eqv.inverse.obj (Y j.val)) :=
    HasColimit.mk ⟨_, isColimitOfHasCoproductOfPreservesColimit eqv.inverse (fun j : F ↦ Y j.val)⟩
  let eY : eqv.inverse.obj (∐ Y) ≅ ∐ fun j : J ↦ eqv.inverse.obj (Y j) :=
    PreservesCoproduct.iso eqv.inverse Y
  obtain ⟨F, g', hg'⟩ := hA.exists_finset_factorization (fun j : J ↦ eqv.inverse.obj (Y j))
    (eqv.unitIso.hom.app A ≫ eqv.inverse.map f ≫ eY.hom)
  let eYF : eqv.inverse.obj (∐ fun j : F ↦ Y j.val) ≅ ∐ fun j : F ↦ eqv.inverse.obj (Y j.val) :=
    PreservesCoproduct.iso eqv.inverse (fun j : F ↦ Y j.val)
  let g : eqv.functor.obj A ⟶ ∐ fun j : F ↦ Y j.val :=
    eqv.functor.map (g' ≫ eYF.inv) ≫ eqv.counitIso.hom.app (∐ fun j : F ↦ Y j.val)
  refine ⟨F, g, eqv.inverse.map_injective ?_⟩
  rw [← cancel_epi (eqv.unitIso.hom.app A), ← cancel_mono eY.hom, assoc, hg']
  have hdesc :
      Limits.Sigma.desc (fun j : F ↦ Limits.Sigma.ι (fun i ↦ eqv.inverse.obj (Y i)) j.val) =
        eYF.inv ≫ eqv.inverse.map (Limits.Sigma.desc fun j : F ↦ Limits.Sigma.ι Y j.val) ≫
          eY.hom := by
    apply Limits.Sigma.hom_ext; intro j; rw [Limits.Sigma.ι_comp_desc]
    have h1 : Limits.Sigma.ι (fun k : F ↦ eqv.inverse.obj (Y k.val)) j ≫ eYF.inv =
        eqv.inverse.map (Limits.Sigma.ι (fun k : F ↦ Y k.val) j) := by
      dsimp [eYF]; exact ι_comp_sigmaComparison _ _ _
    have h2 : eqv.inverse.map (Limits.Sigma.ι Y j.val) ≫ eY.hom =
        Limits.Sigma.ι (fun i ↦ eqv.inverse.obj (Y i)) j.val := by
      rw [← cancel_mono eY.inv, assoc, eY.hom_inv_id, comp_id]
      dsimp [eY]; exact (ι_comp_sigmaComparison _ _ _).symm
    rw [← assoc, h1, ← assoc, ← eqv.inverse.map_comp, Limits.Sigma.ι_comp_desc, h2]
  have hunit := congrArg
    (· ≫ eqv.inverse.map (eqv.counitIso.hom.app (∐ fun j : F ↦ Y j.val)) ≫
      eqv.inverse.map (Limits.Sigma.desc fun j : F ↦ Limits.Sigma.ι Y j.val) ≫ eY.hom)
    (eqv.unitIso.hom.naturality (g' ≫ eYF.inv)).symm
  dsimp [g] at hunit ⊢; simp only [eqv.inverse.map_comp, assoc] at hunit ⊢
  rw [hunit, eqv.unit_inverse_comp_assoc, hdesc]

/-- Categorical equivalences preserve and reflect `CategoryTheory.IsCoproductSmall`. -/
theorem Equivalence.isCoproductSmall_iff {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] (e : C ≌ D) (X : C) :
    IsCoproductSmall.{w} (e.functor.obj X) ↔ IsCoproductSmall.{w} X :=
  ⟨fun _ ↦ (Iso.isCoproductSmall_iff (e.unitIso.app X).symm).mp
    (isCoproductSmall_map_equivalence e.symm (e.functor.obj X)),
   fun _ ↦ isCoproductSmall_map_equivalence e X⟩

/-- Every zero object is `w`-coproduct-small. -/
theorem isCoproductSmall_of_isZero {C : Type u} [Category.{v} C] {X : C} (hX : IsZero X) :
    IsCoproductSmall.{w} X where
  exists_finset_factorization {_} _ _ _ _ := ⟨∅, hX.to_ _, hX.eq_of_src _ _⟩

namespace Limits

/-- Canonical identity-on-diagonal matrix morphism `∐ X ⟶ ∏ᶜ X` in a preadditive category. -/
noncomputable def coprodToProdMatrix {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} (X : J → C) [HasCoproduct X] [HasProduct X] : ∐ X ⟶ ∏ᶜ X :=
  Limits.Sigma.desc fun j ↦ Limits.Pi.lift fun k ↦
    @dite _ (j = k) (Classical.propDecidable _) (fun h ↦ eqToHom (by subst h; rfl)) (fun _ ↦ 0)

/-- Definitional formula for `CategoryTheory.Limits.coprodToProdMatrix`. -/
lemma coprodToProdMatrix_def {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} (X : J → C) [HasCoproduct X] [HasProduct X] :
    coprodToProdMatrix X = Limits.Sigma.desc fun j ↦ Limits.Pi.lift fun k ↦
      @dite _ (j = k) (Classical.propDecidable _) (fun h ↦ eqToHom (by subst h; rfl)) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem ι_coprodToProdMatrix_π_same {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} (X : J → C) [HasCoproduct X] [HasProduct X] (j : J) :
    Limits.Sigma.ι X j ≫ coprodToProdMatrix X ≫ Limits.Pi.π X j = 𝟙 (X j) := by
  rw [coprodToProdMatrix_def, Limits.Sigma.ι_comp_desc_assoc, Limits.Pi.lift_comp_π,
    dite_eq_left (rfl : j = j), eqToHom_refl]

/-- Off-diagonal `(j, k)` matrix entry (`j ≠ k`) of `coprodToProdMatrix X` vanishes. -/
theorem ι_coprodToProdMatrix_π_of_ne {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} (X : J → C) [HasCoproduct X] [HasProduct X] {j k : J} (h : j ≠ k) :
    Limits.Sigma.ι X j ≫ coprodToProdMatrix X ≫ Limits.Pi.π X k = 0 := by
  rw [coprodToProdMatrix_def, Limits.Sigma.ι_comp_desc_assoc, Limits.Pi.lift_comp_π,
    dite_eq_right h]

end Limits

section PreadditiveDiscrete
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasLimits C] [HasColimits C]

/-- In a complete and cocomplete preadditive category, every finite discrete category `Discrete J`
is a Frobenius diagram shape. -/
instance isFrobeniusCategory_discrete_of_finite {J : Type v} [Finite J] :
    IsFrobeniusCategory C (Discrete J) := by
  cases nonempty_fintype J
  rw [isFrobeniusCategory_iff_nonempty_colim_iso_lim]
  let cHom (F : Discrete J ⥤ C) : colimit F ⟶ limit F :=
    colimit.desc F
      { pt := limit F
        ι := Discrete.natTrans fun ⟨j⟩ ↦ limit.lift F
          { pt := F.obj ⟨j⟩
            π := Discrete.natTrans fun ⟨k⟩ ↦ @dite _ (j = k) (Classical.propDecidable _)
              (fun h ↦ eqToHom (by subst h; rfl)) (fun _ ↦ 0) } }
  have hcEntry (F : Discrete J ⥤ C) (i k : J) : colimit.ι F ⟨i⟩ ≫ cHom F ≫ limit.π F ⟨k⟩ =
      @dite _ (i = k) (Classical.propDecidable _)
        (fun h ↦ eqToHom (by subst h; rfl)) (fun _ ↦ 0) := by
    dsimp [cHom]; rw [colimit.ι_desc_assoc]; dsimp; rw [limit.lift_π]; rfl
  refine ⟨NatIso.ofComponents
    (fun F ↦
      { hom := cHom F, inv := ∑ j : J, limit.π F ⟨j⟩ ≫ colimit.ι F ⟨j⟩
        hom_inv_id := by
          apply colimit.hom_ext; rintro ⟨i⟩; dsimp
          rw [comp_id, Preadditive.comp_sum, Preadditive.comp_sum]
          refine (Finset.sum_eq_single i ?_ (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
          · intro j _ hji; rw [← assoc, ← assoc, assoc (colimit.ι F ⟨i⟩), hcEntry F i j,
              dite_eq_right (Ne.symm hji), zero_comp]
          · rw [← assoc, ← assoc, assoc (colimit.ι F ⟨i⟩), hcEntry F i i,
              dite_eq_left (rfl : i = i), eqToHom_refl, id_comp]
        inv_hom_id := by
          apply limit.hom_ext; rintro ⟨k⟩; dsimp; rw [id_comp, assoc, Preadditive.sum_comp]
          refine (Finset.sum_eq_single k ?_ (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
          · intro j _ hjk; rw [assoc, hcEntry F j k, dite_eq_right hjk, comp_zero]
          · rw [assoc, hcEntry F k k, dite_eq_left (rfl : k = k), eqToHom_refl, comp_id] })
    (fun {F G} α ↦ by
      classical
      apply colimit.hom_ext; rintro ⟨i⟩; apply limit.hom_ext; rintro ⟨k⟩; dsimp; simp only [assoc]
      rw [ι_colimMap_assoc, hcEntry G i k, limMap_π, ← assoc (cHom F), ← assoc (colimit.ι F ⟨i⟩),
        hcEntry F i k]
      split_ifs with h
      · subst h; simp
      · rw [comp_zero, zero_comp])⟩

/-- When `Discrete J` is Frobenius in a complete and cocomplete preadditive category `C`,
`coprodToProdMatrix X : ∐ X ⟶ ∏ᶜ X` is an isomorphism for every `X : J → C`. -/
theorem isIso_coprodToProdMatrix_of_isFrobeniusCategory {J : Type v}
    [IsFrobeniusCategory C (Discrete J)] (X : J → C) :
    IsIso (Limits.coprodToProdMatrix X) := by
  obtain ⟨Φ⟩ :=
    (isFrobeniusCategory_iff_nonempty_colim_iso_lim (C := C) (I := Discrete J)).mp inferInstance
  let D : Discrete J ⥤ C := Discrete.functor X
  let φ : ∐ X ⟶ ∏ᶜ X := Φ.hom.app D
  let ψ : ∏ᶜ X ⟶ ∐ X := Φ.inv.app D
  let eEnd (k : J) : D ⟶ D := Discrete.natTrans fun ⟨j⟩ ↦
    @dite _ (j = k) (Classical.propDecidable _) (fun _ ↦ 𝟙 (D.obj ⟨j⟩)) (fun _ ↦ 0)
  have heAppSame (k : J) : (eEnd k).app ⟨k⟩ = 𝟙 (D.obj ⟨k⟩) := dite_eq_left rfl
  have heAppNe {j k : J} (h : j ≠ k) : (eEnd k).app ⟨j⟩ = 0 := dite_eq_right h
  have hNatHom (k : J) : colimMap (eEnd k) ≫ φ = φ ≫ limMap (eEnd k) := Φ.hom.naturality (eEnd k)
  have hNatInv (k : J) : limMap (eEnd k) ≫ ψ = ψ ≫ colimMap (eEnd k) := Φ.inv.naturality (eEnd k)
  have hOffDiag {j m : J} (hjm : j ≠ m) : Limits.Sigma.ι X j ≫ φ ≫ Limits.Pi.π X m = 0 := by
    have hι : Limits.Sigma.ι X j ≫ colimMap (eEnd j) = Limits.Sigma.ι X j := by
      change colimit.ι D ⟨j⟩ ≫ colimMap (eEnd j) = colimit.ι D ⟨j⟩
      rw [ι_colimMap, heAppSame, id_comp]
    have hπ : limMap (eEnd j) ≫ Limits.Pi.π X m = 0 := by
      change limMap (eEnd j) ≫ limit.π D ⟨m⟩ = 0; rw [limMap_π, heAppNe (Ne.symm hjm), comp_zero]
    rw [← hι, assoc, ← assoc (colimMap (eEnd j)), hNatHom j, assoc φ, hπ, comp_zero, comp_zero]
  let d (k : J) : X k ⟶ X k := Limits.Sigma.ι X k ≫ φ ≫ Limits.Pi.π X k
  have hdIso (k : J) : IsIso (d k) := by
    let injK : X k ⟶ ∏ᶜ X := Limits.Pi.lift fun m ↦
      @dite _ (k = m) (Classical.propDecidable _) (fun h ↦ eqToHom (by subst h; rfl)) (fun _ ↦ 0)
    let projK : ∐ X ⟶ X k := Limits.Sigma.desc fun j ↦
      @dite _ (j = k) (Classical.propDecidable _) (fun h ↦ eqToHom (by subst h; rfl)) (fun _ ↦ 0)
    have hπinj : Limits.Pi.π X k ≫ injK = limMap (eEnd k) := by
      apply Limits.Pi.hom_ext; intro m
      change (Limits.Pi.π X k ≫ injK) ≫ Limits.Pi.π X m = limMap (eEnd k) ≫ limit.π D ⟨m⟩
      rw [assoc, Limits.Pi.lift_comp_π, limMap_π]
      by_cases hkm : k = m
      · subst hkm; rw [dite_eq_left (rfl : k = k), heAppSame k, eqToHom_refl]; rfl
      · rw [dite_eq_right hkm, heAppNe (Ne.symm hkm), comp_zero, comp_zero]
    have hprojι : projK ≫ Limits.Sigma.ι X k = colimMap (eEnd k) := by
      apply Limits.Sigma.hom_ext; intro j
      change Limits.Sigma.ι X j ≫ projK ≫ Limits.Sigma.ι X k = colimit.ι D ⟨j⟩ ≫ colimMap (eEnd k)
      rw [Limits.Sigma.ι_comp_desc_assoc, ι_colimMap]
      by_cases hjk : j = k
      · subst hjk; rw [dite_eq_left (rfl : j = j), heAppSame j, eqToHom_refl]; rfl
      · rw [dite_eq_right hjk, heAppNe hjk, zero_comp]; exact zero_comp.symm
    have hιproj : Limits.Sigma.ι X k ≫ projK = 𝟙 (X k) := by
      rw [Limits.Sigma.ι_comp_desc, dite_eq_left (rfl : k = k), eqToHom_refl]
    have hinjπ : injK ≫ Limits.Pi.π X k = 𝟙 (X k) := by
      rw [Limits.Pi.lift_comp_π, dite_eq_left (rfl : k = k), eqToHom_refl]
    refine ⟨injK ≫ ψ ≫ projK, ?_, ?_⟩
    · have h1 : φ ≫ (Limits.Pi.π X k ≫ injK) ≫ ψ = colimMap (eEnd k) := by
        rw [hπinj, hNatInv k, ← assoc, show φ ≫ ψ = 𝟙 (∐ X) from Φ.hom_inv_id_app D, id_comp]
      dsimp [d]; rw [assoc, assoc, ← assoc (Limits.Pi.π X k), ← assoc (Limits.Pi.π X k ≫ injK),
        ← assoc φ, h1, ← hprojι, ← assoc (Limits.Sigma.ι X k), ← assoc, hιproj, id_comp, hιproj]
    · have h1 : ψ ≫ (projK ≫ Limits.Sigma.ι X k) ≫ φ = limMap (eEnd k) := by
        rw [hprojι, hNatHom k, ← assoc, show ψ ≫ φ = 𝟙 (∏ᶜ X) from Φ.inv_hom_id_app D, id_comp]
      dsimp [d]; rw [assoc, assoc, ← assoc projK, ← assoc (projK ≫ _), ← assoc ψ, h1,
        ← hπinj, assoc, hinjπ, comp_id, hinjπ]
  let Δ : ∏ᶜ X ≅ ∏ᶜ X :=
    { hom := Limits.Pi.map d, inv := Limits.Pi.map fun k ↦ @inv _ _ _ _ (d k) (hdIso k)
      hom_inv_id := by
        apply Limits.Pi.hom_ext; intro k; rw [assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc,
          id_comp, @IsIso.hom_inv_id _ _ _ _ (d k) (hdIso k), comp_id]
      inv_hom_id := by
        apply Limits.Pi.hom_ext; intro k; rw [assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc,
          id_comp, @IsIso.inv_hom_id _ _ _ _ (d k) (hdIso k), comp_id] }
  have hMatEq : Limits.coprodToProdMatrix X ≫ Δ.hom = φ := by
    apply Limits.Sigma.hom_ext; intro j; apply Limits.Pi.hom_ext; intro m
    dsimp [Δ]; simp only [assoc]; rw [Limits.Pi.map_π, ← assoc (Limits.coprodToProdMatrix X),
      ← assoc (Limits.Sigma.ι X j)]
    by_cases hjm : j = m
    · subst hjm; rw [Limits.ι_coprodToProdMatrix_π_same, id_comp]
    · rw [Limits.ι_coprodToProdMatrix_π_of_ne X hjm, zero_comp, hOffDiag hjm]
  have : IsIso φ := inferInstanceAs (IsIso (Φ.app D).hom)
  rw [show Limits.coprodToProdMatrix X = φ ≫ Δ.inv by rw [← hMatEq, assoc, Δ.hom_inv_id, comp_id]]
  infer_instance

/-- If `C` contains a non-zero `v`-coproduct-small object and `Discrete J` (`J : Type v`) is a
Frobenius diagram shape in `C`, then `J` is finite. -/
theorem finite_of_isFrobeniusCategory_discrete
    (hX : ∃ X : C, ¬ Limits.IsZero X ∧ IsCoproductSmall.{v} X)
    {J : Type v} [IsFrobeniusCategory C (Discrete J)] : Finite J := by
  obtain ⟨X, hX_nz, hX_small⟩ := hX
  let Y : J → C := fun _ ↦ X
  have hMatIso : IsIso (Limits.coprodToProdMatrix Y) :=
    isIso_coprodToProdMatrix_of_isFrobeniusCategory Y
  let f : X ⟶ ∐ Y := (Limits.Pi.lift fun _ ↦ 𝟙 X) ≫ inv (Limits.coprodToProdMatrix Y)
  obtain ⟨F, g, hg⟩ := hX_small.exists_finset_factorization Y f
  have hMem (k : J) : k ∈ F := by
    by_contra hk
    have hlhs : f ≫ Limits.coprodToProdMatrix Y ≫ Limits.Pi.π Y k = 𝟙 X := by
      dsimp [f]; rw [assoc, IsIso.inv_hom_id_assoc, Limits.Pi.lift_comp_π]
    have hsub : Limits.Sigma.desc (fun j : F ↦ Limits.Sigma.ι Y j.val) ≫
        Limits.coprodToProdMatrix Y ≫ Limits.Pi.π Y k = 0 := by
      apply Limits.Sigma.hom_ext; intro j; rw [Limits.Sigma.ι_comp_desc_assoc, comp_zero,
        Limits.ι_coprodToProdMatrix_π_of_ne Y (fun hjk : j.val = k ↦ hk (hjk ▸ j.property))]
    rw [hg, assoc, hsub, comp_zero] at hlhs
    exact hX_nz ((IsZero.iff_id_eq_zero X).mpr hlhs.symm)
  let _ : Fintype J := ⟨F, hMem⟩; exact Finite.of_fintype J

/-- **Coproduct-Small Discrete Finiteness Theorem**: in a complete and cocomplete preadditive
category `C` with at least one non-zero `v`-coproduct-small object, `Discrete J` (`J : Type v`) is
Frobenius in `C` if and only if `J` is finite. -/
theorem isFrobeniusCategory_discrete_iff_finite
    (hX : ∃ X : C, ¬ Limits.IsZero X ∧ IsCoproductSmall.{v} X) {J : Type v} :
    IsFrobeniusCategory C (Discrete J) ↔ Finite J :=
  ⟨fun _ ↦ finite_of_isFrobeniusCategory_discrete hX, fun _ ↦ inferInstance⟩

end PreadditiveDiscrete

section ConcreteWitnesses

/-- For any ring `R : Type u`, `ModuleCat.of R R` is `u`-coproduct-small in `ModuleCat.{u} R`. -/
instance isCoproductSmall_moduleCat_self (R : Type u) [Ring R] :
    IsCoproductSmall.{u} (ModuleCat.of R R) where
  exists_finset_factorization {J} Y _ _ f := by
    classical
    let eDS : ∐ Y ≅ ModuleCat.of R (DirectSum J fun j ↦ Y j) := ModuleCat.coprodIsoDirectSum Y
    let x : DirectSum J (fun j ↦ Y j) := (f ≫ eDS.hom).hom (1 : R)
    let F : Finset J := DFinsupp.support x
    let g : ModuleCat.of R R ⟶ ∐ fun j : F ↦ Y j.val :=
      ∑ j : F, ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y j.val) (x j.val)) ≫
        Limits.Sigma.ι (fun i : F ↦ Y i.val) j
    refine ⟨F, g, ?_⟩
    rw [← cancel_mono eDS.hom]; ext : 1; apply LinearMap.ext_ring
    have hsum : (g ≫ Limits.Sigma.desc fun j : F ↦ Limits.Sigma.ι Y j.val) ≫ eDS.hom =
        ∑ j : F, ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y j.val) (x j.val)) ≫
          ModuleCat.ofHom (DirectSum.lof R J (fun i ↦ Y i) j.val) := by
      change ((∑ j : F, _) ≫ _) ≫ _ = _
      rw [Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hι : Limits.Sigma.ι (fun i : F ↦ Y i.val) j ≫
          Limits.Sigma.desc (fun i : F ↦ Limits.Sigma.ι Y i.val) = Limits.Sigma.ι Y j.val :=
        Limits.Sigma.ι_comp_desc _ j
      rw [assoc (ModuleCat.ofHom _), hι, assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
    rw [hsum, ModuleCat.hom_sum, LinearMap.sum_apply]
    have hterm : (∑ d : F, (ModuleCat.ofHom (LinearMap.toSpanSingleton R (Y d.val) (x d.val)) ≫
          ModuleCat.ofHom (DirectSum.lof R J (fun i ↦ Y i) d.val)).hom 1) =
        ∑ d : F, DirectSum.lof R J (fun i ↦ Y i) d.val (x d.val) :=
      Finset.sum_congr rfl fun d _ ↦ by
        change DirectSum.lof R J (fun i ↦ Y i) d.val ((1 : R) • x d.val) = _; rw [one_smul]
    rw [hterm, Finset.sum_coe_sort F (fun i ↦ DirectSum.lof R J (fun k ↦ Y k) i (x i))]
    exact (DirectSum.sum_support_of x).symm

/-- Over any nontrivial ring `R : Type u`, `Discrete J` (`J : Type u`) is Frobenius in
`ModuleCat.{u} R` if and only if `J` is finite. -/
theorem isFrobeniusCategory_moduleCat_discrete_iff_finite (R : Type u) [Ring R] [Nontrivial R]
    {J : Type u} : IsFrobeniusCategory (ModuleCat.{u} R) (Discrete J) ↔ Finite J := by
  refine isFrobeniusCategory_discrete_iff_finite ⟨ModuleCat.of R R, ?_, inferInstance⟩
  rw [ModuleCat.isZero_of_iff_subsingleton]; exact not_subsingleton R

/-- Every singleton discrete category `Discrete J` (`[Unique J]`) is Frobenius in every `C`. -/
instance isFrobeniusCategory_discrete_of_unique {C : Type u} [Category.{v} C]
    (J : Type w) [Unique J] : IsFrobeniusCategory C (Discrete J) := by
  have e : SingleObj PUnit.{1} ≌ Discrete J :=
    { functor := { obj := fun _ ↦ ⟨default⟩, map := fun _ ↦ 𝟙 _ }
      inverse := { obj := fun _ ↦ SingleObj.star PUnit.{1}, map := fun _ ↦ 𝟙 _ }
      unitIso := Iso.refl _
      counitIso := NatIso.ofComponents (fun ⟨j⟩ ↦ Discrete.eqToIso (Subsingleton.elim default j))
        (fun _ ↦ Subsingleton.elim _ _) }
  exact e.isFrobeniusCategory_congr_right.mp inferInstance

/-- Positive benchmark: `Discrete PUnit` is a Frobenius diagram shape in `Type u`. -/
theorem isFrobeniusCategory_type_discrete_punit :
    IsFrobeniusCategory (Type u) (Discrete PUnit.{w + 1}) := inferInstance

/-- Negative benchmark: `Discrete PEmpty` is not a Frobenius diagram shape in `Type u` because
`Type u` has no zero object. -/
theorem not_isFrobeniusCategory_type_discrete_pempty :
    ¬ IsFrobeniusCategory (Type u) (Discrete PEmpty.{w + 1}) := by
  have hLim : HasLimitsOfShape (Discrete PEmpty.{w + 1}) (Type u) :=
    { has_limit := fun _ ↦ HasLimit.mk ⟨⟨PUnit.{u + 1}, isEmptyElim, isEmptyElim⟩,
        { lift := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit, fac := fun _ ↦ isEmptyElim
          uniq := fun _ _ _ ↦ by ext }⟩ }
  have hColim : HasColimitsOfShape (Discrete PEmpty.{w + 1}) (Type u) :=
    { has_colimit := fun _ ↦ HasColimit.mk ⟨⟨PEmpty.{u + 1}, isEmptyElim, isEmptyElim⟩,
        { desc := fun _ ↦ TypeCat.ofHom PEmpty.elim, fac := fun _ ↦ isEmptyElim
          uniq := fun _ _ _ ↦ by ext x; exact PEmpty.elim x }⟩ }
  rw [isFrobeniusCategory_of_isEmpty_iff_hasZeroObject]
  intro hZ
  let hZero : IsZero hZ.zero.choose := hZ.zero.choose_spec
  let q : PUnit.{u + 1} ⟶ PEmpty.{u + 1} := hZero.from_ PUnit.{u + 1} ≫ hZero.to_ PEmpty.{u + 1}
  exact PEmpty.elim (q PUnit.unit)

/-- Negative benchmark: `Discrete (ULift Bool)` is not a Frobenius diagram shape in `Type u`
because products and coproducts do not coincide on `Type u`. -/
theorem not_isFrobeniusCategory_type_discrete_bool :
    ¬ IsFrobeniusCategory (Type u) (Discrete (ULift.{w} Bool)) := by
  rw [(Discrete.equivalence (Equiv.ulift (α := Bool))).isFrobeniusCategory_congr_right]
  have := hasSmallestLimitsOfHasLimits (Type u)
  have := hasSmallestColimitsOfHasColimits (Type u)
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  rintro ⟨e⟩
  let F : Discrete Bool ⥤ Type u := Discrete.functor fun b ↦ cond b PUnit.{u + 1} PEmpty.{u + 1}
  let q : PUnit.{u + 1} ⟶ PEmpty.{u + 1} :=
    colimit.ι F ⟨true⟩ ≫ (e.app F).inv ≫ limit.π F ⟨false⟩
  exact PEmpty.elim (q PUnit.unit)

/-- Negative benchmark: the walking arrow `AsSmall.{u} (Fin 2)` is not a Frobenius diagram shape
in `Type u` because `Type u` has a non-initial object while `(1 : Fin 2) ⟶ 0` is empty. -/
theorem not_isFrobeniusCategory_type_walking_arrow :
    ¬ IsFrobeniusCategory (Type u) (AsSmall.{u} (Fin 2)) := by
  intro hFrob
  have hConnFin : IsConnected (Fin 2) := IsConnected.of_induct (j₀ := (0 : Fin 2)) fun _ h0 hp j ↦
    (hp (homOfLE (Fin.zero_le j))).mp h0
  have hConn : IsConnected (AsSmall.{u} (Fin 2)) := isConnected_of_equivalent AsSmall.equiv
  have hNotInit : ∃ X : Type u, ¬ Nonempty (IsInitial X) :=
    ⟨PUnit.{u + 1}, fun ⟨hI⟩ ↦ PEmpty.elim (hI.to PEmpty.{u + 1} PUnit.unit)⟩
  obtain ⟨f⟩ := nonempty_hom_of_isFrobeniusCategory_of_exists_not_isInitial hNotInit
    (AsSmall.up.obj (1 : Fin 2)) (AsSmall.up.obj (0 : Fin 2))
  exact Nat.not_succ_le_zero 0 (leOfHom (AsSmall.down.map f))

/-- Negative benchmark: `Discrete ℕ` is not a Frobenius diagram shape in `ModuleCat.{0} ℤ` because
`ℕ` is infinite while `ℤ` is non-zero and coproduct-small. -/
theorem not_isFrobeniusCategory_moduleCat_int_discrete_nat :
    ¬ IsFrobeniusCategory (ModuleCat.{0} ℤ) (Discrete ℕ) := by
  rw [isFrobeniusCategory_moduleCat_discrete_iff_finite ℤ]; exact Infinite.not_finite

end ConcreteWitnesses
end CoproductSmallAndDiscreteShapes
end CategoryTheory
