module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.Order.InitialSeg
import Mathlib.SetTheory.Cardinal.Order

/-!
# Accessibility of Equifier Categories

Given a parallel pair of functors `F G : K ⥤ L` and a parallel pair of natural transformations
`φ ψ : F ⟶ G`, the **equifier** `CategoryTheory.Equifier φ ψ` is the full subcategory of `K`
spanned by objects `X` at which `φ.app X = ψ.app X` (`CategoryTheory.ObjectProperty.equifier φ ψ`).

We establish:
1. Creation and closure of `J`-shaped colimits in `Equifier φ ψ` whenever `F` preserves colimits
   of shape `J` (no colimit preservation is needed for `G`).
2. Positselski's asymmetric Equifier Accessibility Theorem: if `κ` is a regular cardinal, `μ < κ`
   is an infinite cardinal, `K` is a `κ`-accessible category admitting colimits of
   `μ.ord.ToType`-indexed chains, `F` and `G` are `κ`-accessible, and `F` preserves
   `μ.ord.ToType`-chain colimits and sends `κ`-presentable objects to `κ`-presentable objects
   (with **no** accessibility or chain-colimit hypothesis on `L`, and **no** `μ`-chain or
   `κ`-presentable preservation assumed for `G`), then `Equifier φ ψ` is `κ`-accessible and an
   object `E : Equifier φ ψ` is `κ`-presentable in `Equifier φ ψ` if and only if `E.obj` is
   `κ`-presentable in `K`.
3. Concrete examples and a sharpness counterexample on `Type 0`.

## Main declarations

- `CategoryTheory.ObjectProperty.equifier`, `CategoryTheory.Equifier`,
  `CategoryTheory.Equifier.forget`: the equifier property, full subcategory, and forgetful functor.
- `CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_equifier`,
  `CategoryTheory.Equifier.instHasColimitsOfShape`,
  `CategoryTheory.Equifier.instHasCardinalFilteredColimits`: colimit closure and existence in
  `Equifier φ ψ` when `F` preserves colimits of shape `J` (resp. is `κ`-accessible).
- `CategoryTheory.Equifier.isCardinalPresentable_of_obj`: an object `E : Equifier φ ψ` with
  `κ`-presentable underlying object `E.obj` is `κ`-presentable in `Equifier φ ψ`.
- `CategoryTheory.Equifier.isCardinalAccessibleCategory`,
  `CategoryTheory.Equifier.isCardinalPresentable_iff`: the asymmetric Equifier Accessibility
  Theorem (`κ`-accessibility of `Equifier φ ψ` and exact characterization of its `κ`-presentable
  objects).
- `CategoryTheory.Equifier.nat_isCardinalAccessible_and_presentable_witness`,
  `CategoryTheory.Equifier.not_isClosedUnderColimits_when_F_fails`: a concrete accessibility
  example and a sharpness counterexample on `Type 0`.

## References

* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

universe w w' v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits Opposite

section Definition

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
variable {F G : K ⥤ L}

@[expose] public section

/-- The object property on `K` picking out objects `X` where `φ.app X = ψ.app X`. -/
def ObjectProperty.equifier (φ ψ : F ⟶ G) : ObjectProperty K :=
  fun X ↦ φ.app X = ψ.app X

@[simp, grind =]
lemma ObjectProperty.equifier_iff (φ ψ : F ⟶ G) (X : K) :
    ObjectProperty.equifier φ ψ X ↔ φ.app X = ψ.app X :=
  Iff.rfl

instance ObjectProperty.instIsClosedUnderIsomorphismsEquifier (φ ψ : F ⟶ G) :
    (ObjectProperty.equifier φ ψ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    change φ.app Y = ψ.app Y
    rw [← Category.id_comp (φ.app Y), ← Category.id_comp (ψ.app Y),
      ← F.map_id, ← e.inv_hom_id, F.map_comp, Category.assoc, Category.assoc,
      φ.naturality, ψ.naturality, hX]

/-- The equifier category of a parallel pair of natural transformations `φ ψ : F ⟶ G`, defined
as the full subcategory of `K` spanned by objects `X` with `φ.app X = ψ.app X`. -/
abbrev Equifier (φ ψ : F ⟶ G) :=
  (ObjectProperty.equifier φ ψ).FullSubcategory

namespace Equifier

/-- The full and faithful forgetful inclusion `Equifier φ ψ ⥤ K`. -/
abbrev forget (φ ψ : F ⟶ G) : Equifier φ ψ ⥤ K :=
  (ObjectProperty.equifier φ ψ).ι

lemma app_eq {φ ψ : F ⟶ G} (X : Equifier φ ψ) : φ.app X.obj = ψ.app X.obj :=
  X.property

/-- Construct an object of `Equifier φ ψ` from `X : K` and a proof that `φ.app X = ψ.app X`. -/
@[simps]
def mk {φ ψ : F ⟶ G} (X : K) (hX : φ.app X = ψ.app X) : Equifier φ ψ :=
  ⟨X, hX⟩

/-- Construct an isomorphism in `Equifier φ ψ` from an isomorphism of underlying objects in `K`. -/
@[simps!]
def mkIso {φ ψ : F ⟶ G} {X Y : Equifier φ ψ} (e : X.obj ≅ Y.obj) : X ≅ Y :=
  ObjectProperty.isoMk (ObjectProperty.equifier φ ψ) e

end Equifier

end

end Definition

section Colimits

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
variable {F G : K ⥤ L}

@[expose] public section

/-- If `F` preserves colimits of shape `J`, then `ObjectProperty.equifier φ ψ` is closed under
colimits of shape `J` (no colimit preservation hypothesis on `G` is required). -/
instance ObjectProperty.isClosedUnderColimitsOfShape_equifier (φ ψ : F ⟶ G)
    (J : Type w) [Category.{w'} J] [PreservesColimitsOfShape J F] :
    (ObjectProperty.equifier φ ψ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    change φ.app X = ψ.app X
    have hcF : IsColimit (F.mapCocone p.cocone) := isColimitOfPreserves F p.isColimit
    refine hcF.hom_ext fun j ↦ ?_
    dsimp [Functor.mapCocone]
    rw [φ.naturality, ψ.naturality]
    have hj : φ.app (p.diag.obj j) = ψ.app (p.diag.obj j) := p.prop_diag_obj j
    rw [hj]

namespace Equifier

/-- When `K` has colimits of shape `J` and `F` preserves them, `Equifier φ ψ` has colimits of
shape `J`. -/
instance instHasColimitsOfShape (φ ψ : F ⟶ G) (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J K] [PreservesColimitsOfShape J F] :
    HasColimitsOfShape J (Equifier φ ψ) :=
  inferInstance

/-- When `K` has `κ`-filtered colimits and `F` is `κ`-accessible, `Equifier φ ψ` has `κ`-filtered
colimits. -/
instance instHasCardinalFilteredColimits (φ ψ : F ⟶ G) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K κ] [F.IsCardinalAccessible κ] :
    HasCardinalFilteredColimits.{w} (Equifier φ ψ) κ where
  hasColimitsOfShape' J _ _ := by
    have : HasColimitsOfShape J K :=
      HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- When `K` has `κ`-filtered colimits and `F` is `κ`-accessible, `Equifier.forget φ ψ` is
`κ`-accessible. -/
instance instIsCardinalAccessibleForget (φ ψ : F ⟶ G) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K κ] [F.IsCardinalAccessible κ] :
    (Equifier.forget φ ψ).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J K :=
      HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

/-- If `K` has `κ`-filtered colimits and `F` is `κ`-accessible, then any object `E : Equifier φ ψ`
whose underlying object `E.obj` is `κ`-presentable in `K` is `κ`-presentable in `Equifier φ ψ`. -/
lemma isCardinalPresentable_of_obj (φ ψ : F ⟶ G) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K κ] [F.IsCardinalAccessible κ]
    (E : Equifier φ ψ) [IsCardinalPresentable E.obj κ] :
    IsCardinalPresentable E κ := by
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ?_
  have : HasColimitsOfShape J K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have hcK : IsColimit ((forget φ ψ).mapCocone c) := isColimitOfPreserves (forget φ ψ) hc
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, p, hp⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcK g.hom
    exact ⟨j, ObjectProperty.homMk p, ObjectProperty.hom_ext _ hp⟩
  · obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcK f₁.hom f₂.hom
      (congrArg InducedCategory.Hom.hom hf)
    exact ⟨j', a, ObjectProperty.hom_ext _ ha⟩

end Equifier

end

end Colimits

section Accessibility

namespace Equifier

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
variable {F G : K ⥤ L} (φ ψ : F ⟶ G)
variable {κ : Cardinal.{w}} [hκ : Fact κ.IsRegular]
variable {μ : Cardinal.{w}}

/-- Helper: cardinality of arrows in a thin category `A` of cardinality `< κ` is `< κ`. -/
private lemma hasCardinalLT_arrow_of_isThin {A : Type w} [SmallCategory A] [Quiver.IsThin A]
    (hA : HasCardinalLT A κ) : HasCardinalLT (Arrow A) κ := by
  have hinj : Function.Injective (fun a : Arrow A ↦ (a.left, a.right)) := by
    intro a b hab
    cases a; cases b
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    congr 1
    exact Subsingleton.elim _ _
  have hprod : HasCardinalLT (A × A) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt] at hA ⊢
    rw [Cardinal.mk_prod]
    simpa only [Cardinal.lift_id] using Cardinal.mul_lt_of_lt hκ.out.aleph0_le hA hA
  exact hprod.of_injective _ hinj

omit hκ in
/-- Helper: initial segment `Set.Iio j` of `μ.ord.ToType` has cardinality `< κ` when `μ < κ`. -/
private lemma hasCardinalLT_Iio_ord {j : μ.ord.ToType} (hμκ : μ < κ) :
    HasCardinalLT (Set.Iio j) κ := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  refine lt_of_le_of_lt (Cardinal.mk_subtype_le _) ?_
  simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hμκ

omit hκ in
/-- Helper: `μ.ord.ToType` itself has cardinality `< κ` when `μ < κ`. -/
private lemma hasCardinalLT_ord (hμκ : μ < κ) :
    HasCardinalLT μ.ord.ToType κ := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hμκ

/-- Helper: `μ.ord.ToType` has `OrderBot` when `μ` is infinite. -/
@[instance_reducible]
private noncomputable def orderBotOrdToType (hμ_inf : Cardinal.aleph0 ≤ μ) :
    OrderBot μ.ord.ToType := by
  have : Nonempty μ.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le hμ_inf).ne'
  exact WellFoundedLT.toOrderBot _

/-- Partial chain of length `≤ j` in `J_C := CostructuredArrow (isCardinalPresentable K κ).ι X.obj`
such that every successor step `α ↦ Order.succ α` equalizes `φ` and `ψ` after applying `G`. -/
private structure PartialChain (X : Equifier φ ψ) (j : μ.ord.ToType) where
  diag : Set.Iic j ⥤ CostructuredArrow (isCardinalPresentable K κ).ι X.obj
  eq_step : ∀ (a : μ.ord.ToType) (ha : a < j) (hsa : Order.succ a ≤ j),
    φ.app (diag.obj ⟨a, ha.le⟩).left.obj ≫
      G.map (diag.map (homOfLE (x := (⟨a, ha.le⟩ : Set.Iic j))
        (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom =
    ψ.app (diag.obj ⟨a, ha.le⟩).left.obj ≫
      G.map (diag.map (homOfLE (x := (⟨a, ha.le⟩ : Set.Iic j))
        (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom

/-- Restriction of a `PartialChain` along `i ≤ j`. -/
private noncomputable def PartialChain.restrict {φ ψ : F ⟶ G}
    {X : Equifier φ ψ} {i j : μ.ord.ToType} (hij : i ≤ j) (c : PartialChain (κ := κ) φ ψ X j) :
    PartialChain (κ := κ) φ ψ X i where
  diag := Monotone.functor (f := fun x : Set.Iic i ↦ (⟨x.val, x.property.trans hij⟩ : Set.Iic j))
      (fun _ _ h ↦ h) ⋙ c.diag
  eq_step a ha hsa := c.eq_step a (lt_of_lt_of_le ha hij) (hsa.trans hij)

/-- Contravariant functor `μ.ord.ToTypeᵒᵖ ⥤ Type _` of compatible partial chains. -/
private noncomputable def partialChainFunctor (X : Equifier φ ψ) :
    (μ.ord.ToType)ᵒᵖ ⥤ Type (max w u₁ v₁) where
  obj j := PartialChain (κ := κ) φ ψ X j.unop
  map {j i} f := TypeCat.ofHom fun c ↦ c.restrict (leOfHom f.unop)
  map_id _ := by
    ext c
    cases c with
    | mk d h =>
      change PartialChain.mk _ _ = PartialChain.mk d h
      congr 1
  map_comp _ _ := by
    ext c
    cases c with
    | mk d h =>
      change PartialChain.mk _ _ = PartialChain.mk _ _
      congr 1

/-- Canonical dense colimit cocone for `(isCardinalPresentable K κ).ι` at `X : K`. -/
private noncomputable def denseColimitCocone [IsCardinalAccessibleCategory.{w} K κ] (X : K) :
    IsColimit ((Functor.LeftExtension.mk (𝟭 K)
      (isCardinalPresentable K κ).ι.rightUnitor.inv).coconeAt X) :=
  (Functor.IsDense.isDenseAt (F := (isCardinalPresentable K κ).ι) X).some

/-- Core single-step equalization lemma: in
`J_C := CostructuredArrow (isCardinalPresentable K κ).ι X.obj`, for any `S : J_C`, there exists
a morphism `u : S ⟶ T` in `J_C` such that
`φ.app S.left.obj ≫ G.map u.left.hom = ψ.app S.left.obj ≫ G.map u.left.hom`. -/
private lemma exists_equalizing_step
    [IsCardinalAccessibleCategory.{w} K κ] [Functor.IsCardinalAccessible G κ]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (X : Equifier φ ψ)
    (S : CostructuredArrow (isCardinalPresentable K κ).ι X.obj) :
    ∃ (T : CostructuredArrow (isCardinalPresentable K κ).ι X.obj) (u : S ⟶ T),
      φ.app S.left.obj ≫ G.map u.left.hom = ψ.app S.left.obj ≫ G.map u.left.hom := by
  let J_C := CostructuredArrow (isCardinalPresentable K κ).ι X.obj
  have hJ_filt : IsCardinalFiltered J_C κ := inferInstance
  have hJ_ord : IsFiltered J_C := isFiltered_of_isCardinalFiltered J_C κ
  have hJ_ess : EssentiallySmall.{w} J_C := inferInstance
  let cX := (Functor.LeftExtension.mk (𝟭 K)
    (isCardinalPresentable K κ).ι.rightUnitor.inv).coconeAt X.obj
  have hcX : IsColimit cX := denseColimitCocone X.obj
  have hG_pres : PreservesColimitsOfShape J_C G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ J_C
  have hcGX : IsColimit (G.mapCocone cX) := isColimitOfPreserves G hcX
  have hFS_pres : IsCardinalPresentable (F.obj S.left.obj) κ := hF_pres S.left.obj S.left.property
  have hcomm : φ.app S.left.obj ≫ (G.mapCocone cX).ι.app S =
      ψ.app S.left.obj ≫ (G.mapCocone cX).ι.app S := by
    dsimp [cX, Functor.LeftExtension.coconeAt]
    rw [Category.id_comp]
    have hnatφ := φ.naturality S.hom
    have hnatψ := ψ.naturality S.hom
    change F.map S.hom ≫ φ.app X.obj = φ.app S.left.obj ≫ G.map S.hom at hnatφ
    change F.map S.hom ≫ ψ.app X.obj = ψ.app S.left.obj ≫ G.map S.hom at hnatψ
    rw [← hnatφ, ← hnatψ, X.property]
  obtain ⟨T, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcGX
    (φ.app S.left.obj) (ψ.app S.left.obj) hcomm
  exact ⟨T, u, hu⟩

/-- Core closing-up lemma: for any `X : Equifier φ ψ` and any starting object
`S₀ : CostructuredArrow (isCardinalPresentable K κ).ι X.obj`, there exists an object
`E : Equifier φ ψ` with `IsCardinalPresentable E.obj κ` and a factorization of `S₀.hom` through
a morphism `E ⟶ X`. -/
private lemma exists_equifier_lift
    [IsCardinalAccessibleCategory.{w} K κ] [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible G κ] [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ)
    (X : Equifier φ ψ)
    (S₀ : CostructuredArrow (isCardinalPresentable K κ).ι X.obj) :
    ∃ (E : Equifier φ ψ), IsCardinalPresentable E.obj κ ∧
      ∃ (f : E ⟶ X) (g : S₀.left.obj ⟶ E.obj), g ≫ f.hom = S₀.hom := by
  let J_C := CostructuredArrow (isCardinalPresentable K κ).ι X.obj
  have hJ_filt : IsCardinalFiltered J_C κ := inferInstance
  have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ_inf
  let _ : OrderBot μ.ord.ToType := orderBotOrdToType hμ_inf
  let M := partialChainFunctor (κ := κ) (μ := μ) φ ψ X
  -- Build WellOrderInductionData for M.
  let d : M.WellOrderInductionData := Functor.WellOrderInductionData.ofExists
    (fun j hj c ↦ by
      let c' : PartialChain (κ := κ) φ ψ X j := c
      let Sj : J_C := c'.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩
      obtain ⟨T, u, hu⟩ := exists_equalizing_step φ ψ hF_pres X Sj
      let diag' : Set.Iic (Order.succ j) ⥤ J_C :=
        { obj := fun x ↦ if hx : x.val ≤ j then c'.diag.obj ⟨x.val, hx⟩ else T
          map := fun {x y} f ↦ by
            by_cases hx : x.val ≤ j
            · by_cases hy : y.val ≤ j
              · exact eqToHom (by simp [hx]) ≫
                  c'.diag.map (homOfLE (x := ⟨x.val, hx⟩) (y := ⟨y.val, hy⟩) (leOfHom f)) ≫
                  eqToHom (by simp [hy])
              · exact eqToHom (by simp [hx]) ≫
                  c'.diag.map (homOfLE (x := ⟨x.val, hx⟩) (y := ⟨j, Set.mem_Iic.2 le_rfl⟩) hx) ≫
                  u ≫ eqToHom (by simp [hy])
            · have hy : ¬ y.val ≤ j := fun h ↦ hx ((leOfHom f : x.val ≤ y.val).trans h)
              exact eqToHom (by simp [hx]) ≫ 𝟙 T ≫ eqToHom (by simp [hy])
          map_id := fun x ↦ by
            by_cases hx : x.val ≤ j
            · simp [hx]
            · simp [hx]
          map_comp := fun {x y z} f g ↦ by
            by_cases hx : x.val ≤ j
            · by_cases hy : y.val ≤ j
              · by_cases hz : z.val ≤ j
                · simp only [hx, hy, hz, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
                    eqToHom_refl, Category.id_comp]
                  rw [← Functor.map_comp_assoc]; rfl
                · simp [hx, hy, hz, ← Functor.map_comp_assoc]
              · have hz : ¬ z.val ≤ j := fun h ↦ hy ((leOfHom g : y.val ≤ z.val).trans h)
                simp [hx, hy, hz]
            · have hy : ¬ y.val ≤ j := fun h ↦ hx ((leOfHom f : x.val ≤ y.val).trans h)
              have hz : ¬ z.val ≤ j := fun h ↦ hy ((leOfHom g : y.val ≤ z.val).trans h)
              simp [hx, hy, hz] }
      let pc' : PartialChain (κ := κ) φ ψ X (Order.succ j) :=
        { diag := diag'
          eq_step := fun a ha hsa ↦ by
            have haj : a ≤ j := (Order.lt_succ_iff_of_not_isMax hj).1 ha
            rcases haj.lt_or_eq with hlt | rfl
            · have hsaj : Order.succ a ≤ j := Order.succ_le_of_lt hlt
              have h1 := c'.eq_step a hlt hsaj
              have hda : diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩ =
                  c'.diag.obj ⟨a, Set.mem_Iic.2 hlt.le⟩ :=
                dite_eq_left hlt.le
              have hdsa : diag'.obj ⟨Order.succ a, hsa⟩ =
                  c'.diag.obj ⟨Order.succ a, Set.mem_Iic.2 hsaj⟩ :=
                dite_eq_left hsaj
              have hm : diag'.map (homOfLE
                  (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic (Order.succ j)))
                  (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a)) =
                  eqToHom hda ≫
                  c'.diag.map (homOfLE (x := (⟨a, Set.mem_Iic.2 hlt.le⟩ : Set.Iic j))
                    (y := ⟨Order.succ a, Set.mem_Iic.2 hsaj⟩) (Order.le_succ a)) ≫
                  eqToHom hdsa.symm := by
                simp [diag', hlt.le, hsaj]
              change φ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (diag'.map (homOfLE
                    (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic (Order.succ j)))
                    (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom =
                ψ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (diag'.map (homOfLE
                    (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic (Order.succ j)))
                    (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom
              rw [hm]
              have hcomp : ∀ {A B C D : J_C} (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D),
                  G.map (p ≫ q ≫ r).left.hom =
                    G.map p.left.hom ≫ G.map q.left.hom ≫ G.map r.left.hom := by
                intro _ _ _ _ p q r
                rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left,
                  InducedCategory.comp_hom, InducedCategory.comp_hom, G.map_comp, G.map_comp]
              rw [hcomp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
              have hφ : φ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (eqToHom hda).left.hom =
                  F.map (eqToHom hda).left.hom ≫
                  φ.app (c'.diag.obj ⟨a, Set.mem_Iic.2 hlt.le⟩).left.obj :=
                (φ.naturality _).symm
              have hψ : ψ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (eqToHom hda).left.hom =
                  F.map (eqToHom hda).left.hom ≫
                  ψ.app (c'.diag.obj ⟨a, Set.mem_Iic.2 hlt.le⟩).left.obj :=
                (ψ.naturality _).symm
              rw [hφ, hψ, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
                ← Category.assoc (φ.app _), ← Category.assoc (ψ.app _), h1]
            · have hns : ¬ Order.succ a ≤ a := not_le.2 (Order.lt_succ_of_not_isMax hj)
              have hda : diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩ = Sj := dite_eq_left le_rfl
              have hdsa : diag'.obj ⟨Order.succ a, hsa⟩ = T := dite_eq_right hns
              have hm : diag'.map (homOfLE
                  (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic (Order.succ a)))
                  (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a)) =
                  eqToHom hda ≫ u ≫ eqToHom hdsa.symm := by
                simp [diag', hns]
              change φ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (diag'.map (homOfLE
                    (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic (Order.succ a)))
                    (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom =
                ψ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (diag'.map (homOfLE
                    (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic (Order.succ a)))
                    (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom
              rw [hm]
              have hcomp : ∀ {A B C D : J_C} (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D),
                  G.map (p ≫ q ≫ r).left.hom =
                    G.map p.left.hom ≫ G.map q.left.hom ≫ G.map r.left.hom := by
                intro _ _ _ _ p q r
                rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left,
                  InducedCategory.comp_hom, InducedCategory.comp_hom, G.map_comp, G.map_comp]
              rw [hcomp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
              have hφ : φ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (eqToHom hda).left.hom =
                  F.map (eqToHom hda).left.hom ≫ φ.app Sj.left.obj :=
                (φ.naturality _).symm
              have hψ : ψ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                  G.map (eqToHom hda).left.hom =
                  F.map (eqToHom hda).left.hom ≫ ψ.app Sj.left.obj :=
                (ψ.naturality _).symm
              rw [hφ, hψ, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
                ← Category.assoc (φ.app _), ← Category.assoc (ψ.app _), hu] }
      refine ⟨pc', ?_⟩
      change pc'.restrict (Order.le_succ j) = c'
      have hdiag_eq : (pc'.restrict (Order.le_succ j)).diag = c'.diag := by
        refine Functor.ext (fun x ↦ dite_eq_left (Set.mem_Iic.1 x.property)) (fun x y f ↦ ?_)
        change (if hx : x.val ≤ j then
            if hy : y.val ≤ j then
              eqToHom _ ≫ c'.diag.map (homOfLE (x := ⟨x.val, Set.mem_Iic.2 hx⟩)
                (y := ⟨y.val, Set.mem_Iic.2 hy⟩) (leOfHom f)) ≫ eqToHom _
            else _
          else _) = eqToHom _ ≫ c'.diag.map f ≫ eqToHom _
        rw [dite_eq_left (Set.mem_Iic.1 x.property), dite_eq_left (Set.mem_Iic.1 y.property)]
        have : homOfLE (x := (⟨x.val, Set.mem_Iic.2 (Set.mem_Iic.1 x.property)⟩ : Set.Iic j))
            (y := ⟨y.val, Set.mem_Iic.2 (Set.mem_Iic.1 y.property)⟩) (leOfHom f) = f :=
          Subsingleton.elim _ _
        rw [this]
      cases hpc : pc'.restrict (Order.le_succ j)
      cases hc : c'
      have : _ = _ := hdiag_eq
      rw [hpc, hc] at this
      simp only at this
      subst this
      rfl
    )
    (fun j hj s ↦ by
      -- Limit step `j < μ`: take a cocone in the `κ`-filtered category `J_C` over `Set.Iio j`.
      let sx (x : Set.Iio j) : PartialChain (κ := κ) φ ψ X x.val := s.val (op x)
      have hsx {x y : Set.Iio j} (hxy : x.val ≤ y.val) : (sx y).restrict hxy = sx x :=
        s.property (homOfLE (x := x) (y := y) hxy).op
      have hIio : HasCardinalLT (Arrow (Set.Iio j)) κ :=
        hasCardinalLT_arrow_of_isThin (hasCardinalLT_Iio_ord hμκ)
      let D_Iio : Set.Iio j ⥤ J_C :=
        { obj := fun x ↦ (sx x).diag.obj ⟨x.val, Set.mem_Iic.2 le_rfl⟩
          map := fun {x y} f ↦ by
            have hle : x.val ≤ y.val := leOfHom f
            have hcompat : (sx y).restrict hle = sx x := hsx hle
            have hobj : (sx x).diag.obj ⟨x.val, Set.mem_Iic.2 le_rfl⟩ =
                (sx y).diag.obj ⟨x.val, Set.mem_Iic.2 hle⟩ := by
              rw [← hcompat]; rfl
            exact eqToHom hobj ≫
              (sx y).diag.map (homOfLE (x := (⟨x.val, Set.mem_Iic.2 hle⟩ : Set.Iic y.val))
                (y := ⟨y.val, Set.mem_Iic.2 le_rfl⟩) hle)
          map_id := fun x ↦ by simp
          map_comp := fun {x y z} f g ↦ by
            have hle_xy : x.val ≤ y.val := leOfHom f
            have hle_yz : y.val ≤ z.val := leOfHom g
            have hle_xz : x.val ≤ z.val := hle_xy.trans hle_yz
            have hxy : (sx y).restrict hle_xy = sx x := hsx hle_xy
            have hyz : (sx z).restrict hle_yz = sx y := hsx hle_yz
            have hxz : (sx z).restrict hle_xz = sx x := hsx hle_xz
            have hobj_xy : (sx x).diag.obj ⟨x.val, Set.mem_Iic.2 le_rfl⟩ =
                (sx y).diag.obj ⟨x.val, Set.mem_Iic.2 hle_xy⟩ := by rw [← hxy]; rfl
            have hobj_yz : (sx y).diag.obj ⟨y.val, Set.mem_Iic.2 le_rfl⟩ =
                (sx z).diag.obj ⟨y.val, Set.mem_Iic.2 hle_yz⟩ := by rw [← hyz]; rfl
            have hobj_xz : (sx x).diag.obj ⟨x.val, Set.mem_Iic.2 le_rfl⟩ =
                (sx z).diag.obj ⟨x.val, Set.mem_Iic.2 hle_xz⟩ := by rw [← hxz]; rfl
            have hmap : ∀ (cy : PartialChain (κ := κ) φ ψ X y.val)
                (hcy : (sx z).restrict hle_yz = cy)
                (h1 : (sx x).diag.obj ⟨x.val, Set.mem_Iic.2 le_rfl⟩ =
                  cy.diag.obj ⟨x.val, Set.mem_Iic.2 hle_xy⟩)
                (h2 : cy.diag.obj ⟨y.val, Set.mem_Iic.2 le_rfl⟩ =
                  (sx z).diag.obj ⟨y.val, Set.mem_Iic.2 hle_yz⟩),
                eqToHom h1 ≫
                cy.diag.map (homOfLE (x := (⟨x.val, Set.mem_Iic.2 hle_xy⟩ : Set.Iic y.val))
                  (y := ⟨y.val, Set.mem_Iic.2 le_rfl⟩) hle_xy) =
                eqToHom hobj_xz ≫
                (sx z).diag.map (homOfLE (x := (⟨x.val, Set.mem_Iic.2 hle_xz⟩ : Set.Iic z.val))
                  (y := ⟨y.val, Set.mem_Iic.2 hle_yz⟩) hle_xy) ≫
                eqToHom h2.symm := by
              rintro _ rfl h1 h2
              change eqToHom hobj_xz ≫
                (sx z).diag.map (homOfLE (x := (⟨x.val, Set.mem_Iic.2 hle_xz⟩ : Set.Iic z.val))
                  (y := ⟨y.val, Set.mem_Iic.2 hle_yz⟩) hle_xy) =
                eqToHom hobj_xz ≫
                (sx z).diag.map (homOfLE (x := (⟨x.val, Set.mem_Iic.2 hle_xz⟩ : Set.Iic z.val))
                  (y := ⟨y.val, Set.mem_Iic.2 hle_yz⟩) hle_xy) ≫ 𝟙 _
              rw [Category.comp_id]
            change eqToHom hobj_xz ≫ _ = (eqToHom hobj_xy ≫ _) ≫ (eqToHom hobj_yz ≫ _)
            rw [hmap (sx y) hyz hobj_xy hobj_yz, Category.assoc, Category.assoc]
            simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            rw [← Functor.map_comp]
            rfl }
      let coc : Cocone D_Iio := IsCardinalFiltered.cocone (κ := κ) D_Iio hIio
      let diag' : Set.Iic j ⥤ J_C :=
        { obj := fun x ↦ if hx : x.val < j then D_Iio.obj ⟨x.val, hx⟩ else coc.pt
          map := fun {x y} f ↦ by
            by_cases hx : x.val < j
            · by_cases hy : y.val < j
              · exact eqToHom (by simp [hx]) ≫
                  D_Iio.map (homOfLE (x := ⟨x.val, hx⟩) (y := ⟨y.val, hy⟩) (leOfHom f)) ≫
                  eqToHom (by simp [hy])
              · exact eqToHom (by simp [hx]) ≫ coc.ι.app ⟨x.val, hx⟩ ≫ eqToHom (by simp [hy])
            · have hy : ¬ y.val < j := fun h ↦ hx (lt_of_le_of_lt (leOfHom f : x.val ≤ y.val) h)
              exact eqToHom (by simp [hx]) ≫ 𝟙 coc.pt ≫ eqToHom (by simp [hy])
          map_id := fun x ↦ by
            by_cases hx : x.val < j
            · simp [hx]
            · simp [hx]
          map_comp := fun {x y z} f g ↦ by
            by_cases hx : x.val < j
            · by_cases hy : y.val < j
              · by_cases hz : z.val < j
                · simp only [hx, hy, hz, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
                    eqToHom_refl, Category.id_comp]
                  rw [← Functor.map_comp_assoc]
                · simp only [hx, hy, hz, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
                    eqToHom_refl, Category.id_comp]
                  rw [← Category.assoc (D_Iio.map _), coc.w]
              · have hz : ¬ z.val < j := fun h ↦ hy (lt_of_le_of_lt (leOfHom g : y.val ≤ z.val) h)
                simp [hx, hy, hz]
            · have hy : ¬ y.val < j := fun h ↦ hx (lt_of_le_of_lt (leOfHom f : x.val ≤ y.val) h)
              have hz : ¬ z.val < j := fun h ↦ hy (lt_of_le_of_lt (leOfHom g : y.val ≤ z.val) h)
              simp [hx, hy, hz] }
      let pc' : PartialChain (κ := κ) φ ψ X j :=
        { diag := diag'
          eq_step := fun a ha hsa ↦ by
            have hsaj : Order.succ a < j := (Order.IsSuccLimit.succ_lt_iff hj).2 ha
            have hcompat : (sx ⟨Order.succ a, hsaj⟩).restrict (Order.le_succ a) = sx ⟨a, ha⟩ :=
              hsx (x := ⟨a, ha⟩) (y := ⟨Order.succ a, hsaj⟩) (Order.le_succ a)
            have hstep := (sx ⟨Order.succ a, hsaj⟩).eq_step a
              (Order.lt_succ_of_not_isMax (not_isMax a)) le_rfl
            have h1 : diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩ =
                (sx ⟨Order.succ a, hsaj⟩).diag.obj ⟨a, Set.mem_Iic.2 (Order.le_succ a)⟩ := by
              rw [show diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩ = D_Iio.obj ⟨a, ha⟩ from dite_eq_left ha]
              change (sx ⟨a, ha⟩).diag.obj ⟨a, Set.mem_Iic.2 le_rfl⟩ = _
              rw [← hcompat]; rfl
            have h2 : diag'.obj ⟨Order.succ a, hsa⟩ =
                (sx ⟨Order.succ a, hsaj⟩).diag.obj ⟨Order.succ a, Set.mem_Iic.2 le_rfl⟩ := by
              exact dite_eq_left hsaj
            have hmap : diag'.map (homOfLE (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic j))
                (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a)) =
                eqToHom h1 ≫
                (sx ⟨Order.succ a, hsaj⟩).diag.map (homOfLE
                  (x := (⟨a, Set.mem_Iic.2 (Order.le_succ a)⟩ : Set.Iic (Order.succ a)))
                  (y := ⟨Order.succ a, Set.mem_Iic.2 le_rfl⟩) (Order.le_succ a)) ≫
                eqToHom h2.symm := by
              have hstep0 : diag'.map (homOfLE (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic j))
                  (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a)) =
                  eqToHom (dite_eq_left ha) ≫
                  D_Iio.map (homOfLE (x := ⟨a, ha⟩) (y := ⟨Order.succ a, hsaj⟩) (Order.le_succ a)) ≫
                  eqToHom (dite_eq_left hsaj).symm := by
                simp only [diag', ha, hsaj, ↓reduceDIte]
              rw [hstep0]
              change eqToHom _ ≫ (eqToHom _ ≫ _) ≫ eqToHom _ = _
              simp [Category.assoc]
            change φ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                G.map (diag'.map (homOfLE (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic j))
                  (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom =
              ψ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                G.map (diag'.map (homOfLE (x := (⟨a, Set.mem_Iic.2 ha.le⟩ : Set.Iic j))
                  (y := ⟨Order.succ a, hsa⟩) (Order.le_succ a))).left.hom
            rw [hmap]
            have hcomp : ∀ {A B C D : J_C} (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D),
                G.map (p ≫ q ≫ r).left.hom =
                  G.map p.left.hom ≫ G.map q.left.hom ≫ G.map r.left.hom := by
              intro _ _ _ _ p q r
              rw [CostructuredArrow.comp_left, CostructuredArrow.comp_left,
                InducedCategory.comp_hom, InducedCategory.comp_hom, G.map_comp, G.map_comp]
            rw [hcomp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
            have hφ : φ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                G.map (eqToHom h1).left.hom =
                F.map (eqToHom h1).left.hom ≫
                φ.app ((sx ⟨Order.succ a, hsaj⟩).diag.obj
                  ⟨a, Set.mem_Iic.2 (Order.le_succ a)⟩).left.obj :=
              (φ.naturality _).symm
            have hψ : ψ.app (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ≫
                G.map (eqToHom h1).left.hom =
                F.map (eqToHom h1).left.hom ≫
                ψ.app ((sx ⟨Order.succ a, hsaj⟩).diag.obj
                  ⟨a, Set.mem_Iic.2 (Order.le_succ a)⟩).left.obj :=
              (ψ.naturality _).symm
            rw [hφ, hψ, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
              ← Category.assoc (φ.app _), ← Category.assoc (ψ.app _), hstep] }
      have hrestrict : ∀ (i : μ.ord.ToType) (hi : i < j),
          pc'.restrict hi.le = sx ⟨i, hi⟩ := by
        intro i hi
        have hdiag_eq : (pc'.restrict hi.le).diag = (sx ⟨i, hi⟩).diag := by
          refine Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
          · have hxj : x.val < j := lt_of_le_of_lt x.property hi
            have hcompat : (sx ⟨i, hi⟩).restrict x.property = sx ⟨x.val, hxj⟩ :=
              hsx (x := ⟨x.val, hxj⟩) (y := ⟨i, hi⟩) x.property
            change diag'.obj ⟨x.val, Set.mem_Iic.2 (x.property.trans hi.le)⟩ =
              (sx ⟨i, hi⟩).diag.obj x
            rw [show diag'.obj ⟨x.val, Set.mem_Iic.2 (x.property.trans hi.le)⟩ =
                (sx ⟨x.val, hxj⟩).diag.obj ⟨x.val, Set.mem_Iic.2 le_rfl⟩ from dite_eq_left hxj]
            rw [← hcompat]; rfl
          · have hxj : x.val < j := lt_of_le_of_lt x.property hi
            have hyj : y.val < j := lt_of_le_of_lt y.property hi
            have hcy : (sx ⟨i, hi⟩).restrict y.property = sx ⟨y.val, hyj⟩ :=
              hsx (x := ⟨y.val, hyj⟩) (y := ⟨i, hi⟩) y.property
            have hcx : (sx ⟨i, hi⟩).restrict x.property = sx ⟨x.val, hxj⟩ :=
              hsx (x := ⟨x.val, hxj⟩) (y := ⟨i, hi⟩) x.property
            have hsub : ∀ (cy : PartialChain (κ := κ) φ ψ X y.val)
                (hcy' : (sx ⟨i, hi⟩).restrict y.property = cy)
                (h1 : (sx ⟨x.val, hxj⟩).diag.obj ⟨x.val, Set.mem_Iic.2 le_rfl⟩ =
                  cy.diag.obj ⟨x.val, Set.mem_Iic.2 (leOfHom f)⟩),
                eqToHom h1 ≫
                cy.diag.map (homOfLE (x := (⟨x.val, Set.mem_Iic.2 (leOfHom f)⟩ : Set.Iic y.val))
                  (y := ⟨y.val, Set.mem_Iic.2 le_rfl⟩) (leOfHom f)) =
                eqToHom (by rw [← hcx]; rfl) ≫
                (sx ⟨i, hi⟩).diag.map f ≫
                eqToHom (by rw [← hcy']; rfl) := by
              rintro _ rfl h1
              change eqToHom (by rw [← hcx]; rfl) ≫ (sx ⟨i, hi⟩).diag.map f =
                eqToHom (by rw [← hcx]; rfl) ≫ (sx ⟨i, hi⟩).diag.map f ≫ 𝟙 _
              rw [Category.comp_id]
            have hstep : diag'.map
                (homOfLE (x := (⟨x.val, Set.mem_Iic.2 (x.property.trans hi.le)⟩ : Set.Iic j))
                  (y := ⟨y.val, Set.mem_Iic.2 (y.property.trans hi.le)⟩) (leOfHom f)) =
                eqToHom (dite_eq_left hxj) ≫
                D_Iio.map (homOfLE (x := ⟨x.val, hxj⟩) (y := ⟨y.val, hyj⟩) (leOfHom f)) ≫
                eqToHom (dite_eq_left hyj).symm := by
              simp only [diag', hxj, hyj, ↓reduceDIte]
            change diag'.map (homOfLE (x :=
              (⟨x.val, Set.mem_Iic.2 (x.property.trans hi.le)⟩ : Set.Iic j))
                (y := ⟨y.val, Set.mem_Iic.2 (y.property.trans hi.le)⟩) (leOfHom f)) =
              eqToHom _ ≫ (sx ⟨i, hi⟩).diag.map f ≫ eqToHom _
            rw [hstep]
            change eqToHom _ ≫ (eqToHom _ ≫ (sx ⟨y.val, hyj⟩).diag.map _) ≫ eqToHom _ = _
            rw [hsub (sx ⟨y.val, hyj⟩) hcy _]
            simp
        cases hpc : pc'.restrict hi.le
        cases hsi : sx ⟨i, hi⟩
        have : _ = _ := hdiag_eq
        rw [hpc, hsi] at this
        simp only at this
        subst this
        rfl
      exact ⟨pc', hrestrict⟩)
  -- Initial value at `⊥ : μ.ord.ToType`: constant chain on `S₀`.
  let val₀ : M.obj (op ⊥) :=
    { diag := (Functor.const (Set.Iic (⊥ : μ.ord.ToType))).obj S₀
      eq_step := fun a ha _ ↦ False.elim (not_lt_bot ha) }
  let sec : M.sections := d.sectionsMk val₀
  let seci (i : μ.ord.ToType) : PartialChain (κ := κ) φ ψ X i := sec.val (op i)
  have hsec {i j : μ.ord.ToType} (hij : i ≤ j) : (seci j).restrict hij = seci i :=
    sec.property (homOfLE hij).op
  -- Assemble the full chain `D : μ.ord.ToType ⥤ J_C` from the global section `sec`.
  let D : μ.ord.ToType ⥤ J_C :=
    { obj := fun i ↦ (seci i).diag.obj ⟨i, Set.mem_Iic.2 le_rfl⟩
      map := fun {i j} f ↦ by
        have hle : i ≤ j := leOfHom f
        have hcompat : (seci j).restrict hle = seci i := hsec hle
        exact eqToHom (by rw [← hcompat]; rfl) ≫
          (seci j).diag.map (homOfLE (x := (⟨i, Set.mem_Iic.2 hle⟩ : Set.Iic j))
            (y := ⟨j, Set.mem_Iic.2 le_rfl⟩) hle)
      map_id := fun i ↦ by simp
      map_comp := fun {i j k} f g ↦ by
        have hle_ij : i ≤ j := leOfHom f
        have hle_jk : j ≤ k := leOfHom g
        have hle_ik : i ≤ k := hle_ij.trans hle_jk
        have hij : (seci j).restrict hle_ij = seci i := hsec hle_ij
        have hjk : (seci k).restrict hle_jk = seci j := hsec hle_jk
        have hik : (seci k).restrict hle_ik = seci i := hsec hle_ik
        have hobj_ij : (seci i).diag.obj ⟨i, Set.mem_Iic.2 le_rfl⟩ =
            (seci j).diag.obj ⟨i, Set.mem_Iic.2 hle_ij⟩ := by rw [← hij]; rfl
        have hobj_jk : (seci j).diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩ =
            (seci k).diag.obj ⟨j, Set.mem_Iic.2 hle_jk⟩ := by rw [← hjk]; rfl
        have hobj_ik : (seci i).diag.obj ⟨i, Set.mem_Iic.2 le_rfl⟩ =
            (seci k).diag.obj ⟨i, Set.mem_Iic.2 hle_ik⟩ := by rw [← hik]; rfl
        have hmap : ∀ (cj : PartialChain (κ := κ) φ ψ X j)
            (hcj : (seci k).restrict hle_jk = cj)
            (h1 : (seci i).diag.obj ⟨i, Set.mem_Iic.2 le_rfl⟩ =
              cj.diag.obj ⟨i, Set.mem_Iic.2 hle_ij⟩)
            (h2 : cj.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩ =
              (seci k).diag.obj ⟨j, Set.mem_Iic.2 hle_jk⟩),
            eqToHom h1 ≫
            cj.diag.map (homOfLE (x := (⟨i, Set.mem_Iic.2 hle_ij⟩ : Set.Iic j))
              (y := ⟨j, Set.mem_Iic.2 le_rfl⟩) hle_ij) =
            eqToHom hobj_ik ≫
            (seci k).diag.map (homOfLE (x := (⟨i, Set.mem_Iic.2 hle_ik⟩ : Set.Iic k))
              (y := ⟨j, Set.mem_Iic.2 hle_jk⟩) hle_ij) ≫
            eqToHom h2.symm := by
          rintro _ rfl h1 h2
          change eqToHom hobj_ik ≫
            (seci k).diag.map (homOfLE (x := (⟨i, Set.mem_Iic.2 hle_ik⟩ : Set.Iic k))
              (y := ⟨j, Set.mem_Iic.2 hle_jk⟩) hle_ij) =
            eqToHom hobj_ik ≫
            (seci k).diag.map (homOfLE (x := (⟨i, Set.mem_Iic.2 hle_ik⟩ : Set.Iic k))
              (y := ⟨j, Set.mem_Iic.2 hle_jk⟩) hle_ij) ≫ 𝟙 _
          rw [Category.comp_id]
        change eqToHom hobj_ik ≫ _ = (eqToHom hobj_ij ≫ _) ≫ (eqToHom hobj_jk ≫ _)
        rw [hmap (seci j) hjk hobj_ij hobj_jk, Category.assoc, Category.assoc]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Functor.map_comp]
        rfl }
  -- Underlying diagram in `K` and its colimit `cE.pt := colimit D_K`.
  let D_K : μ.ord.ToType ⥤ K :=
    D ⋙ CostructuredArrow.proj (isCardinalPresentable K κ).ι X.obj ⋙
      (isCardinalPresentable K κ).ι
  let cE : Cocone D_K := colimit.cocone D_K
  have hcE : IsColimit cE := colimit.isColimit D_K
  -- Cocone to `X.obj` gives `f_hom : cE.pt ⟶ X.obj`.
  let cToX : Cocone D_K :=
    { pt := X.obj
      ι :=
        { app := fun i ↦ (D.obj i).hom
          naturality := fun i j u ↦ by
            dsimp [D_K]
            rw [Category.comp_id]
            exact CostructuredArrow.w (D.map u) } }
  let f_hom : cE.pt ⟶ X.obj := hcE.desc cToX
  -- Step 1: `cE.pt` is `κ`-presentable in `K` since `#(Arrow μ.ord.ToType) < κ`.
  have hE_pres : IsCardinalPresentable cE.pt κ := by
    have hArrow : HasCardinalLT (Arrow μ.ord.ToType) κ :=
      hasCardinalLT_arrow_of_isThin (hasCardinalLT_ord hμκ)
    have (i : μ.ord.ToType) : IsCardinalPresentable (D_K.obj i) κ := (D.obj i).left.property
    exact isCardinalPresentable_of_isColimit cE hcE κ hArrow
  -- Step 2: `cE.pt` lies in `equifier φ ψ` because `F` preserves `μ.ord.ToType`-colimits.
  have hE_eq : φ.app cE.pt = ψ.app cE.pt := by
    have hcFE : IsColimit (F.mapCocone cE) := isColimitOfPreserves F hcE
    refine hcFE.hom_ext fun i ↦ ?_
    dsimp [Functor.mapCocone]
    rw [φ.naturality, ψ.naturality]
    have hstep_i : φ.app (D_K.obj i) ≫ G.map (D_K.map (homOfLE (Order.le_succ i))) =
        ψ.app (D_K.obj i) ≫ G.map (D_K.map (homOfLE (Order.le_succ i))) := by
      have hcompat : (seci (Order.succ i)).restrict (Order.le_succ i) = seci i :=
        hsec (Order.le_succ i)
      have hstep := (seci (Order.succ i)).eq_step i
        (Order.lt_succ_of_not_isMax (not_isMax i)) le_rfl
      have h1 : D.obj i =
          (seci (Order.succ i)).diag.obj ⟨i, Set.mem_Iic.2 (Order.le_succ i)⟩ := by
        change (seci i).diag.obj ⟨i, Set.mem_Iic.2 le_rfl⟩ = _
        rw [← hcompat]; rfl
      have hDmap : D.map (homOfLE (Order.le_succ i)) =
          eqToHom h1 ≫
          (seci (Order.succ i)).diag.map (homOfLE
            (x := (⟨i, Set.mem_Iic.2 (Order.le_succ i)⟩ : Set.Iic (Order.succ i)))
            (y := ⟨Order.succ i, Set.mem_Iic.2 le_rfl⟩) (Order.le_succ i)) := rfl
      change φ.app (D.obj i).left.obj ≫ G.map (D.map (homOfLE (Order.le_succ i))).left.hom =
        ψ.app (D.obj i).left.obj ≫ G.map (D.map (homOfLE (Order.le_succ i))).left.hom
      rw [hDmap]
      have hcomp2 : ∀ {A B C : J_C} (p : A ⟶ B) (q : B ⟶ C),
          G.map (p ≫ q).left.hom = G.map p.left.hom ≫ G.map q.left.hom := by
        intro _ _ _ p q
        rw [CostructuredArrow.comp_left, InducedCategory.comp_hom, G.map_comp]
      rw [hcomp2, ← Category.assoc, ← Category.assoc]
      have hφ : φ.app (D.obj i).left.obj ≫ G.map (eqToHom h1).left.hom =
          F.map (eqToHom h1).left.hom ≫
          φ.app ((seci (Order.succ i)).diag.obj ⟨i, Set.mem_Iic.2 (Order.le_succ i)⟩).left.obj :=
        (φ.naturality _).symm
      have hψ : ψ.app (D.obj i).left.obj ≫ G.map (eqToHom h1).left.hom =
          F.map (eqToHom h1).left.hom ≫
          ψ.app ((seci (Order.succ i)).diag.obj ⟨i, Set.mem_Iic.2 (Order.le_succ i)⟩).left.obj :=
        (ψ.naturality _).symm
      rw [hφ, hψ, Category.assoc, Category.assoc, hstep]
    have hw : D_K.map (homOfLE (Order.le_succ i)) ≫ cE.ι.app (Order.succ i) = cE.ι.app i :=
      cE.w (homOfLE (Order.le_succ i))
    rw [← hw, G.map_comp, ← Category.assoc, ← Category.assoc, hstep_i]
  -- Step 3: connect `S₀` to `E := ⟨cE.pt, hE_eq⟩` via stage `⊥`.
  have hbot : D.obj ⊥ = S₀ := by
    have h0 : seci ⊥ = val₀ := d.sectionsMk_val_op_bot val₀
    change (seci ⊥).diag.obj ⟨⊥, Set.mem_Iic.2 le_rfl⟩ = S₀
    rw [h0]
    rfl
  let g_hom : S₀.left.obj ⟶ cE.pt := (eqToHom hbot.symm).left.hom ≫ cE.ι.app ⊥
  refine ⟨⟨cE.pt, hE_eq⟩, hE_pres, ObjectProperty.homMk f_hom, g_hom, ?_⟩
  change ((eqToHom hbot.symm).left.hom ≫ cE.ι.app ⊥) ≫ f_hom = S₀.hom
  rw [Category.assoc, hcE.fac cToX ⊥]
  exact CostructuredArrow.w (eqToHom hbot.symm)

/-- The property of objects in `Equifier φ ψ` whose underlying object in `K` is `κ`-presentable
is essentially `w`-small and forms a `κ`-filtered generator of `Equifier φ ψ`. -/
private lemma isCardinalFilteredGenerator_equifier
    [IsCardinalAccessibleCategory.{w} K κ] [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    let P : ObjectProperty (Equifier φ ψ) := fun E ↦ IsCardinalPresentable E.obj κ
    ObjectProperty.EssentiallySmall.{w} P ∧ P.IsCardinalFilteredGenerator κ := by
  let P : ObjectProperty (Equifier φ ψ) := fun E ↦ IsCardinalPresentable E.obj κ
  have hloc : LocallySmall.{w} (Equifier φ ψ) := inferInstance
  have hP_ess_cat : EssentiallySmall.{w} P.FullSubcategory := by
    let incl : P.FullSubcategory ⥤ (isCardinalPresentable K κ).FullSubcategory :=
      { obj := fun E ↦ ⟨E.obj.obj, E.property⟩
        map := fun f ↦ ObjectProperty.homMk f.hom.hom }
    have hfull : incl.Full :=
      { map_surjective := fun f ↦ ⟨ObjectProperty.homMk (ObjectProperty.homMk f.hom), rfl⟩ }
    have hfaith : incl.Faithful :=
      { map_injective := fun h ↦ ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
          (congrArg (fun m ↦ m.hom) h)) }
    have hsmall : EssentiallySmall.{w} (isCardinalPresentable K κ).FullSubcategory := inferInstance
    let e := equivSmallModel.{w} (isCardinalPresentable K κ).FullSubcategory
    exact essentiallySmall_of_fully_faithful (incl ⋙ e.functor)
  have hP_ess : ObjectProperty.EssentiallySmall.{w} P :=
    (ObjectProperty.exists_equivalence_iff.{w, w} P).1
      ⟨SmallModel.{w} P.FullSubcategory, inferInstance, ⟨equivSmallModel.{w} P.FullSubcategory⟩⟩
  have hP_gen : P.IsCardinalFilteredGenerator κ := by
    refine ObjectProperty.IsCardinalFilteredGenerator.mk'.{max u₁ v₁, v₁} ?_ ?_
    · intro E hE
      have : IsCardinalPresentable E.obj κ := hE
      exact isCardinalPresentable_of_obj φ ψ κ E
    · intro X
      let J_E := CostructuredArrow P.ι X
      let J_C := CostructuredArrow (isCardinalPresentable K κ).ι X.obj
      -- Projection functor `π : J_E ⥤ J_C`.
      let π : J_E ⥤ J_C :=
        { obj := fun d ↦ CostructuredArrow.mk (Y := (⟨d.left.obj.obj, d.left.property⟩ :
              (isCardinalPresentable K κ).FullSubcategory)) d.hom.hom
          map := fun f ↦ CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.hom)
            (congrArg InducedCategory.Hom.hom (CostructuredArrow.w f)) }
      -- `J_E` is `κ`-filtered.
      have hJE_filt : IsCardinalFiltered J_E κ :=
        { nonempty_cocone := fun {A _} diag hA ↦ by
            let cocC : Cocone (diag ⋙ π) := IsCardinalFiltered.cocone (κ := κ) (diag ⋙ π) hA
            obtain ⟨E, hE_pres, f, g, hgf⟩ :=
              exists_equifier_lift φ ψ hF_pres hμ_inf hμκ X cocC.pt
            let dE : J_E := CostructuredArrow.mk (Y := (⟨E, hE_pres⟩ : P.FullSubcategory)) f
            let cocE : Cocone diag :=
              { pt := dE
                ι :=
                  { app := fun a ↦
                      CostructuredArrow.homMk (ObjectProperty.homMk (ObjectProperty.homMk
                        ((cocC.ι.app a).left.hom ≫ g)))
                        (ObjectProperty.hom_ext _ (by
                          dsimp [dE]
                          rw [Category.assoc, hgf]
                          exact CostructuredArrow.w (cocC.ι.app a)))
                    naturality := fun a b u ↦ by
                      ext
                      change (diag.map u).left.hom.hom ≫ ((cocC.ι.app b).left.hom ≫ g) =
                        ((cocC.ι.app a).left.hom ≫ g) ≫ 𝟙 E.obj
                      rw [Category.comp_id, ← Category.assoc]
                      have hw := congrArg (fun m ↦ m.left.hom) (cocC.w u)
                      change (diag.map u).left.hom.hom ≫ (cocC.ι.app b).left.hom =
                        (cocC.ι.app a).left.hom at hw
                      rw [hw] } }
            exact ⟨cocE⟩ }
      have hJE_ord : IsFiltered J_E := isFiltered_of_isCardinalFiltered J_E κ
      have hJC_ord : IsFiltered J_C := isFiltered_of_isCardinalFiltered J_C κ
      -- `π : J_E ⥤ J_C` is `Final`.
      have hπ_final : π.Final := by
        rw [Functor.final_iff_of_isFiltered]
        refine ⟨fun S₀ ↦ ?_, fun {S₀ d} g₁ g₂ ↦ ?_⟩
        · obtain ⟨E, hE_pres, f, g, hgf⟩ := exists_equifier_lift φ ψ hF_pres hμ_inf hμκ X S₀
          exact ⟨CostructuredArrow.mk (Y := (⟨E, hE_pres⟩ : P.FullSubcategory)) f,
            ⟨CostructuredArrow.homMk (ObjectProperty.homMk g) hgf⟩⟩
        · let S_coeq : J_C := IsFiltered.coeq g₁ g₂
          let h_coeq : π.obj d ⟶ S_coeq := IsFiltered.coeqHom g₁ g₂
          obtain ⟨E, hE_pres, f, g, hgf⟩ :=
            exists_equifier_lift φ ψ hF_pres hμ_inf hμκ X S_coeq
          let dE : J_E := CostructuredArrow.mk (Y := (⟨E, hE_pres⟩ : P.FullSubcategory)) f
          let u : d ⟶ dE := CostructuredArrow.homMk
            (ObjectProperty.homMk (ObjectProperty.homMk (h_coeq.left.hom ≫ g)))
            (ObjectProperty.hom_ext _ (by
              dsimp [dE]
              rw [Category.assoc, hgf]
              exact CostructuredArrow.w h_coeq))
          refine ⟨dE, u, ?_⟩
          ext
          change g₁.left.hom ≫ (h_coeq.left.hom ≫ g) = g₂.left.hom ≫ (h_coeq.left.hom ≫ g)
          rw [← Category.assoc, ← Category.assoc]
          have hcond := congrArg (fun m ↦ m.left.hom) (IsFiltered.coeq_condition g₁ g₂)
          change g₁.left.hom ≫ h_coeq.left.hom = g₂.left.hom ≫ h_coeq.left.hom at hcond
          rw [hcond]
      -- `J_E` is essentially `w`-small.
      have hJE_ess : EssentiallySmall.{w} J_E := inferInstance
      -- Transfer the dense colimit cocone on `J_C` to `J_E` via `hπ_final`, then reflect.
      let cX_C := (Functor.LeftExtension.mk (𝟭 K)
        (isCardinalPresentable K κ).ι.rightUnitor.inv).coconeAt X.obj
      have hcX_C : IsColimit cX_C := denseColimitCocone X.obj
      have hcX_wh : IsColimit (cX_C.whisker π) :=
        (Functor.Final.isColimitWhiskerEquiv π cX_C).symm hcX_C
      let cX_E := (Functor.LeftExtension.mk (𝟭 (Equifier φ ψ))
        P.ι.rightUnitor.inv).coconeAt X
      have hcX_E : IsColimit cX_E := by
        have hF_J : PreservesColimitsOfShape J_E F :=
          F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ J_E
        let hnat : (CostructuredArrow.proj P.ι X ⋙ P.ι) ⋙ forget φ ψ ≅
            π ⋙ (CostructuredArrow.proj (isCardinalPresentable K κ).ι X.obj ⋙
              (isCardinalPresentable K κ).ι ⋙ 𝟭 K) :=
          NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
            dsimp [π]
            simp)
        have hpre : IsColimit ((Cocone.precompose hnat.hom).obj (cX_C.whisker π)) :=
          (IsColimit.precomposeHomEquiv hnat _).symm hcX_wh
        have hcX_E_forget : IsColimit ((forget φ ψ).mapCocone cX_E) := by
          refine IsColimit.ofIsoColimit hpre (Cocone.ext (Iso.refl _) fun d ↦ ?_)
          dsimp [hnat, π, cX_C, cX_E, Functor.LeftExtension.coconeAt]
          simp
        exact isColimitOfReflects (forget φ ψ) hcX_E_forget
      exact ⟨J_E, inferInstance, hJE_ess, hJE_filt,
        ⟨⟨⟨CostructuredArrow.proj P.ι X ⋙ P.ι ⋙ 𝟭 (Equifier φ ψ), cX_E.ι, hcX_E⟩,
          fun d ↦ d.left.property⟩⟩⟩
  exact ⟨hP_ess, hP_gen⟩

public section

/-- Positselski's Asymmetric Equifier Accessibility Theorem: if `κ` is a regular cardinal,
`μ < κ` is an infinite cardinal, `K` is a `κ`-accessible category admitting colimits of
`μ.ord.ToType`-indexed chains, `F` and `G` are `κ`-accessible, and `F` preserves
`μ.ord.ToType`-chain colimits and sends `κ`-presentable objects to `κ`-presentable objects, then
`Equifier φ ψ` is `κ`-accessible (with **no** accessibility or chain-colimit hypothesis required on
`L`, and **no** `μ`-chain or `κ`-presentable preservation required for `G`). -/
theorem isCardinalAccessibleCategory
    [IsCardinalAccessibleCategory.{w} K κ] [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Equifier φ ψ) κ := by
  obtain ⟨hP_ess, hP_gen⟩ :=
    isCardinalFilteredGenerator_equifier φ ψ hF_pres hμ_inf hμκ
  exact { exists_generator := ⟨_, hP_ess, hP_gen⟩ }

/-- Characterization of `κ`-presentable objects in `Equifier φ ψ`: under the hypotheses of the
asymmetric Equifier Accessibility Theorem, an object `E : Equifier φ ψ` is `κ`-presentable in
`Equifier φ ψ` if and only if its underlying object `E.obj` is `κ`-presentable in `K`. -/
theorem isCardinalPresentable_iff
    [IsCardinalAccessibleCategory.{w} K κ] [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ)
    (E : Equifier φ ψ) :
    IsCardinalPresentable E κ ↔ IsCardinalPresentable E.obj κ := by
  constructor
  · intro hE
    obtain ⟨_, hP_gen⟩ :=
      isCardinalFilteredGenerator_equifier φ ψ hF_pres hμ_inf hμκ
    let P : ObjectProperty (Equifier φ ψ) := fun Z ↦ IsCardinalPresentable Z.obj κ
    have hP_retract : P.IsStableUnderRetracts :=
      { of_retract := fun {Y Z} r hZ ↦
          have : IsCardinalPresentable ((forget φ ψ).obj Z) κ := hZ
          (r.map (forget φ ψ)).isCardinalPresentable κ }
    have hmem : (isCardinalPresentable (Equifier φ ψ) κ) E := hE
    rw [hP_gen.isPresentable_eq_retractClosure, ObjectProperty.retractClosure_eq_self] at hmem
    exact hmem
  · intro hE
    exact isCardinalPresentable_of_obj φ ψ κ E

end

end Equifier

end Accessibility

end CategoryTheory

@[expose] public section

namespace CategoryTheory

open Limits Opposite

section Witnesses

namespace Equifier

/-- Concrete example: taking `K = L = Type 0`, `F = G = 𝟭 (Type 0)`,
`φ = ψ = 𝟙 (𝟭 (Type 0))`, `κ = ℵ₁`, and `μ = ℵ₀`, `Equifier φ ψ` is `ℵ₁`-accessible and
`⟨ℕ, rfl⟩` is `ℵ₁`-presentable in `Equifier φ ψ`. -/
theorem nat_isCardinalAccessible_and_presentable_witness :
    let φ : 𝟭 (Type 0) ⟶ 𝟭 (Type 0) := 𝟙 _
    let _ : Fact (Order.succ Cardinal.aleph0.{0}).IsRegular :=
      ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    IsCardinalAccessibleCategory.{0} (Equifier φ φ) (Order.succ Cardinal.aleph0.{0}) ∧
      IsCardinalPresentable (Equifier.mk (φ := φ) (ψ := φ) ℕ rfl)
        (Order.succ Cardinal.aleph0.{0}) := by
  let φ : 𝟭 (Type 0) ⟶ 𝟭 (Type 0) := 𝟙 _
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have hμκ : Cardinal.aleph0.{0} < κ := Order.lt_succ _
  have hacc : IsCardinalAccessibleCategory.{0} (Equifier φ φ) κ :=
    isCardinalAccessibleCategory φ φ (μ := Cardinal.aleph0.{0}) (fun _ h ↦ h) le_rfl hμκ
  have hnat : IsCardinalPresentable (ℕ : Type 0) κ := by
    rw [Types.isCardinalPresentable_iff, hasCardinalLT_iff_cardinal_mk_lt]
    simpa using hμκ
  refine ⟨hacc, (isCardinalPresentable_iff φ φ (μ := Cardinal.aleph0.{0})
    (fun _ h ↦ h) le_rfl hμκ (Equifier.mk (φ := φ) (ψ := φ) ℕ rfl)).2 hnat⟩

/-- Sharpness witness: when `F` does not preserve colimits of shape `J` (here
`J = Discrete (ULift Bool)` and `F` is the squaring functor `X ↦ X × X` on `Type 0` with `φ = 𝟙 F`
and `ψ` swapping the two coordinates), the equifier `X × X` has `φ.app X = ψ.app X` iff
`Subsingleton X`, which is **not** closed under binary coproducts (`PUnit ⊕ PUnit ≃ Bool`). -/
theorem not_isClosedUnderColimits_when_F_fails :
    ∃ (F : Type 0 ⥤ Type 0) (φ ψ : F ⟶ F),
      ObjectProperty.equifier φ ψ PUnit ∧
      ¬ ObjectProperty.equifier φ ψ (PUnit ⊕ PUnit) := by
  let F : Type 0 ⥤ Type 0 :=
    { obj := fun X ↦ X × X
      map := fun f ↦ TypeCat.ofHom fun p ↦ (f p.1, f p.2) }
  let φ : F ⟶ F := 𝟙 F
  let ψ : F ⟶ F :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ (p.2, p.1)
      naturality := fun _ _ _ ↦ rfl }
  refine ⟨F, φ, ψ, ?_, ?_⟩
  · ext ⟨⟨⟩, ⟨⟩⟩
  · intro h
    have h1 := congrArg (fun f ↦ f (Sum.inl PUnit.unit, Sum.inr PUnit.unit)) h
    have h2 : (Sum.inl PUnit.unit : PUnit.{1} ⊕ PUnit.{1}) = Sum.inr PUnit.unit := by
      simpa [φ, ψ, F] using congrArg _root_.Prod.fst h1
    exact Sum.inl_ne_inr h2

end Equifier

end Witnesses

end CategoryTheory
