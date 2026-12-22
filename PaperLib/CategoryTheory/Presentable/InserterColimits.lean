module

public import Mathlib.CategoryTheory.Inserter.Limits
public import Mathlib.CategoryTheory.Presentable.Basic

/-!
# Colimit Creation and Presentable Objects in Inserter Categories

Given a parallel pair of functors `F G : K ⥤ L`, the forgetful projection
`Inserter.proj F G : Inserter F G ⥤ K` creates colimits of every shape `J` preserved by `F`
(with no colimit-preservation hypothesis on `G`). Building on
`Mathlib.CategoryTheory.Inserter.Limits` (which supplies `coconeOfPreserves`,
`isColimitCoconeOfPreserves`, `hasColimitsOfShape`, and `preservesColimitsOfShape_proj`), when `K`
has `κ`-filtered colimits and `F` is `κ`-accessible, `Inserter F G` has `κ`-filtered colimits and
`Inserter.proj F G` is `κ`-accessible. Moreover, if `G` is also `κ`-accessible, any object
`E : Inserter F G` whose underlying object `E.obj` and `F.obj E.obj` are `κ`-presentable is
`κ`-presentable in `Inserter F G`.

## Main declarations

- `CategoryTheory.Inserter.createsColimitProj`,
  `CategoryTheory.Inserter.createsColimitsOfShapeProj`: creation of `J`-shaped colimits by
  `Inserter.proj F G` when `F` preserves them.
- `CategoryTheory.Inserter.hasCardinalFilteredColimits`,
  `CategoryTheory.Inserter.isCardinalAccessible_proj`: `κ`-filtered colimits in `Inserter F G`
  and `κ`-accessibility of `Inserter.proj F G`.
- `CategoryTheory.Inserter.isCardinalPresentable_of_obj`: sufficient condition for
  `κ`-presentability in `Inserter F G`.

## References

* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w w' v₁ v₂ u₁ u₂

namespace Inserter

section Colimits

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
variable {F G : K ⥤ L}
variable {J : Type w} [Category.{w'} J]

/-- When `F` preserves the colimit of `D ⋙ proj F G`, `proj F G` creates the colimit of `D`. -/
@[instance_reducible]
noncomputable def createsColimitProj (D : J ⥤ Inserter F G)
    [PreservesColimit (D ⋙ proj F G) F] : CreatesColimit D (proj F G) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone := coconeOfPreserves hc
      validLift := Cocone.ext (Iso.refl c.pt) fun j ↦ Category.comp_id (c.ι.app j)
      makesColimit := isColimitCoconeOfPreserves hc }

/-- When `F` preserves colimits of shape `J`, `proj F G` creates colimits of shape `J`. -/
@[instance_reducible]
noncomputable def createsColimitsOfShapeProj [PreservesColimitsOfShape J F] :
    CreatesColimitsOfShape J (proj F G) where
  CreatesColimit := fun {D} ↦ createsColimitProj D

/-- When `K` has `κ`-filtered colimits and `F` is `κ`-accessible, `Inserter F G` has `κ`-filtered
colimits. -/
theorem hasCardinalFilteredColimits (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K κ] [F.IsCardinalAccessible κ] :
    HasCardinalFilteredColimits.{w} (Inserter F G) κ where
  hasColimitsOfShape' J _ _ := by
    have : HasColimitsOfShape J K :=
      HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    let _ := createsColimitsOfShapeProj (F := F) (G := G) (J := J)
    infer_instance

/-- When `K` has `κ`-filtered colimits and `F` is `κ`-accessible, `Inserter.proj F G` is
`κ`-accessible. -/
theorem isCardinalAccessible_proj (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K κ] [F.IsCardinalAccessible κ] :
    (proj F G).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : HasColimitsOfShape J K :=
      HasCardinalFilteredColimits.hasColimitsOfShape K κ J
    have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    let _ := createsColimitsOfShapeProj (F := F) (G := G) (J := J)
    infer_instance

/-- If `K` has `κ`-filtered colimits, `F` and `G` are `κ`-accessible, and both `E.obj` and
`F.obj E.obj` are `κ`-presentable, then `E` is `κ`-presentable in `Inserter F G`. -/
lemma isCardinalPresentable_of_obj (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [HasCardinalFilteredColimits.{w} K κ]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    (E : Inserter F G) [IsCardinalPresentable E.obj κ]
    [IsCardinalPresentable (F.obj E.obj) κ] :
    IsCardinalPresentable E κ := by
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ?_
  have : HasColimitsOfShape J K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ J
  have : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have : PreservesColimitsOfShape J G := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have _ := isCardinalAccessible_proj (F := F) (G := G) κ
  have hJ_ord : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  have hcK : IsColimit ((proj F G).mapCocone c) := isColimitOfPreserves (proj F G) hc
  have hcGK : IsColimit (G.mapCocone ((proj F G).mapCocone c)) := isColimitOfPreserves G hcK
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, p, hp⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcK g.hom
    have hp' : p ≫ (c.ι.app j).hom = g.hom := hp
    have hcomm_colim : (F.map p ≫ (D.obj j).hom) ≫ G.map (c.ι.app j).hom =
        (E.hom ≫ G.map p) ≫ G.map (c.ι.app j).hom := by
      have hcj : F.map (c.ι.app j).hom ≫ c.pt.hom =
          (D.obj j).hom ≫ G.map (c.ι.app j).hom :=
        (c.ι.app j).comm
      rw [Category.assoc, ← hcj, ← F.map_comp_assoc, hp', g.comm,
        Category.assoc, ← G.map_comp, hp']
    obtain ⟨k, u, hu⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' κ hcGK
        (F.map p ≫ (D.obj j).hom) (E.hom ≫ G.map p) hcomm_colim
    have hpu_comm : F.map (p ≫ (D.map u).hom) ≫ (D.obj k).hom =
        E.hom ≫ G.map (p ≫ (D.map u).hom) := by
      rw [F.map_comp, Category.assoc, (D.map u).comm, ← Category.assoc]
      simpa [G.map_comp, Category.assoc] using hu
    refine ⟨k, ⟨p ≫ (D.map u).hom, hpu_comm⟩, ?_⟩
    apply hom_ext
    change (p ≫ (D.map u).hom) ≫ (c.ι.app k).hom = g.hom
    have hcw : (D.map u).hom ≫ (c.ι.app k).hom = (c.ι.app j).hom :=
      congrArg Hom.hom (c.w u)
    rw [Category.assoc, hcw, hp']
  · obtain ⟨j', a, ha⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' κ hcK f₁.hom f₂.hom (congrArg Hom.hom hf)
    exact ⟨j', a, hom_ext ha⟩

end Colimits

end Inserter

end CategoryTheory
