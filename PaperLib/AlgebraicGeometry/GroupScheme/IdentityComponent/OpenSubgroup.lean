module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Subobject

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Open Subgroup Schemes and Automatic Clopenness over a Field

This module develops open-immersion lifts in `Over S`, open subgroup schemes `OpenSubgroupScheme G`
over arbitrary base schemes (with isomorphism transport and base change), the open-subgroup
criterion equipping an open subscheme closed under identity, multiplication, and inversion with its
unique compatible group-scheme structure, and automatic closedness of open subgroup schemes over a
field together with the canonical embedding `OpenSubgroupScheme.toClosedSubgroupScheme`.

## Main declarations

* `TauCeti.openImmersionOverLift`, `TauCeti.openSubgroupMorphismProperty`,
  `TauCeti.OpenSubgroupScheme`, `TauCeti.OpenSubgroupScheme.mapIso`,
  `TauCeti.OpenSubgroupScheme.baseChange`,
  `TauCeti.OpenSubgroupScheme.toClosedSubgroupScheme`
* `TauCeti.GroupScheme.grpObjOfOpenImmersion`,
  `TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_range_subset`,
  `TauCeti.GroupScheme.eq_grpObjOfOpenImmersion`,
  `TauCeti.GroupScheme.isCommMonObj_grpObjOfOpenImmersion`,
  `TauCeti.GroupScheme.isClosedImmersion_of_isOpenImmersion_grpHom`,
  `TauCeti.GroupScheme.isClopen_range_of_isOpenImmersion_grpHom`
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

/-! ### Open-immersion lifts in `Over S` and open subgroup subobjects -/

namespace TauCeti

section OpenImmersionOverLift

variable {S : Scheme.{u}} {X Y Z : Over S}

/-- Factor `f : Z ⟶ Y` in `Over S` through an open immersion `j : X ⟶ Y` when
`Set.range f.left ⊆ Set.range j.left`. -/
noncomputable def openImmersionOverLift (j : X ⟶ Y) (f : Z ⟶ Y) [IsOpenImmersion j.left]
    (h : Set.range f.left ⊆ Set.range j.left) : Z ⟶ X :=
  Over.homMk (IsOpenImmersion.lift j.left f.left h) (by
    rw [← j.w, ← Category.assoc, IsOpenImmersion.lift_fac, f.w])

/-- Explicit formula for `openImmersionOverLift` via `Over.homMk` and `IsOpenImmersion.lift`. -/
theorem openImmersionOverLift_def (j : X ⟶ Y) (f : Z ⟶ Y) [IsOpenImmersion j.left]
    (h : Set.range f.left ⊆ Set.range j.left) :
    openImmersionOverLift j f h = Over.homMk (IsOpenImmersion.lift j.left f.left h) (by
      rw [← j.w, ← Category.assoc, IsOpenImmersion.lift_fac, f.w]) := by rfl

/-- The underlying scheme morphism of `openImmersionOverLift j f h` is
`IsOpenImmersion.lift j.left f.left h`. -/
@[simp, grind =]
theorem openImmersionOverLift_left (j : X ⟶ Y) (f : Z ⟶ Y) [IsOpenImmersion j.left]
    (h : Set.range f.left ⊆ Set.range j.left) :
    (openImmersionOverLift j f h).left = IsOpenImmersion.lift j.left f.left h := by rfl

/-- Composing `openImmersionOverLift j f h` with `j` recovers `f`. -/
@[reassoc (attr := simp)]
theorem openImmersionOverLift_comp (j : X ⟶ Y) (f : Z ⟶ Y) [IsOpenImmersion j.left]
    (h : Set.range f.left ⊆ Set.range j.left) :
    openImmersionOverLift j f h ≫ j = f := by ext; simp

/-- Uniqueness of the lift of `f` through an open immersion `j` in `Over S`. -/
theorem eq_openImmersionOverLift {j : X ⟶ Y} {f : Z ⟶ Y} [IsOpenImmersion j.left]
    (h : Set.range f.left ⊆ Set.range j.left) {g : Z ⟶ X} (hg : g ≫ j = f) :
    g = openImmersionOverLift j f h := by
  have : Mono j := Over.mono_of_mono_left j
  exact (cancel_mono j).1 (hg.trans (openImmersionOverLift_comp j f h).symm)

end OpenImmersionOverLift

/-- The morphism property on `Grp (Over S)` selecting homomorphisms whose underlying scheme
morphism is an open immersion. -/
def openSubgroupMorphismProperty (S : Scheme.{u}) : MorphismProperty (Grp (Over S)) :=
  MorphismProperty.inverseImage (@IsOpenImmersion) (Grp.forget _ ⋙ Over.forget _)

/-- Explicit definition of `openSubgroupMorphismProperty`. -/
theorem openSubgroupMorphismProperty_def (S : Scheme.{u}) :
    openSubgroupMorphismProperty S =
      MorphismProperty.inverseImage (@IsOpenImmersion) (Grp.forget _ ⋙ Over.forget _) := by rfl

/-- `openSubgroupMorphismProperty S` is invariant under isomorphisms in `Grp (Over S)`. -/
instance openSubgroupMorphismProperty_respectsIso (S : Scheme.{u}) :
    (openSubgroupMorphismProperty S).RespectsIso := by
  rw [openSubgroupMorphismProperty_def]
  exact MorphismProperty.RespectsIso.inverseImage (@IsOpenImmersion) (Grp.forget _ ⋙ Over.forget _)

/-- Membership in `openSubgroupMorphismProperty S` is equivalent to `IsOpenImmersion` on the
underlying scheme morphism. -/
@[simp, grind =]
lemma openSubgroupMorphismProperty_iff (S : Scheme.{u}) {H G : Grp (Over S)} (f : H ⟶ G) :
    openSubgroupMorphismProperty S f ↔ IsOpenImmersion f.hom.hom.left := by rfl

/-- An open subgroup scheme of `G` is a subobject of `G` in `Grp (Over S)` whose representative
arrow is an open immersion on underlying schemes. -/
abbrev OpenSubgroupScheme {S : Scheme.{u}} (G : Grp (Over S)) : Type _ :=
  {P : Subobject G // openSubgroupMorphismProperty S P.arrow}

namespace OpenSubgroupScheme

section ArbitraryBase

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- The representative arrow of an open subgroup scheme is an open immersion on schemes. -/
instance isOpenImmersion_arrow (P : OpenSubgroupScheme G) :
    IsOpenImmersion P.val.arrow.hom.hom.left :=
  (openSubgroupMorphismProperty_iff S P.val.arrow).1 P.property

/-- Construct an open subgroup scheme from an open-immersion homomorphism `j : H ⟶ G`. -/
noncomputable def mk {H : Grp (Over S)} (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    OpenSubgroupScheme G :=
  ⟨Subobject.mk j, by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk j,
      (openSubgroupMorphismProperty S).cancel_left_of_respectsIso]
    exact (openSubgroupMorphismProperty_iff S j).2 inferInstance⟩

/-- The underlying subobject of `OpenSubgroupScheme.mk j` is `Subobject.mk j`. -/
@[simp, grind =]
lemma coe_mk {H : Grp (Over S)} (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    (mk j).val = Subobject.mk j := by rfl

/-- Canonical isomorphism of the open subgroup scheme `mk j` with the source `H` of `j`. -/
noncomputable def mkIso {H : Grp (Over S)} (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    ((mk j).val : Grp (Over S)) ≅ H :=
  eqToIso (congrArg (fun P : Subobject G ↦ (P : Grp (Over S))) (coe_mk j)) ≪≫
    Subobject.underlyingIso j

/-- Composing `(mkIso j).inv` with the representative arrow of `mk j` recovers `j`. -/
@[simp]
lemma mkIso_inv_comp_arrow {H : Grp (Over S)} (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    (mkIso j).inv ≫ (mk j).val.arrow = j := by
  have harrow :
      (eqToIso (congrArg (fun P : Subobject G ↦ (P : Grp (Over S))) (coe_mk j))).inv ≫
          (mk j).val.arrow = (Subobject.mk j).arrow :=
    Subobject.arrow_congr (Subobject.mk j) (mk j).val (coe_mk j).symm
  rw [mkIso, Iso.trans_inv, Category.assoc, harrow, Subobject.underlyingIso_arrow]

private lemma openSubgroupMorphismProperty_map_arrow {H : Grp (Over S)} (e : G ≅ H)
    {P : Subobject G} (hP : openSubgroupMorphismProperty S P.arrow) :
    openSubgroupMorphismProperty S ((Subobject.map e.hom).obj P).arrow := by
  induction P using Subobject.ind with
  | _ f =>
    rw [← Subobject.underlyingIso_hom_comp_eq_mk f,
      (openSubgroupMorphismProperty S).cancel_left_of_respectsIso] at hP
    rw [Subobject.map_mk, ← Subobject.underlyingIso_hom_comp_eq_mk (f ≫ e.hom),
      (openSubgroupMorphismProperty S).cancel_left_of_respectsIso,
      (openSubgroupMorphismProperty S).cancel_right_of_respectsIso]
    exact hP

/-- Order isomorphism transporting open subgroup schemes along `e : G ≅ H`. -/
noncomputable def mapIso {H : Grp (Over S)} (e : G ≅ H) :
    OpenSubgroupScheme G ≃o OpenSubgroupScheme H where
  toFun P := ⟨(Subobject.map e.hom).obj P.val, openSubgroupMorphismProperty_map_arrow e P.property⟩
  invFun P := ⟨(Subobject.map e.inv).obj P.val,
    openSubgroupMorphismProperty_map_arrow e.symm P.property⟩
  left_inv P := Subtype.ext ((Subobject.mapIsoToOrderIso e).symm_apply_apply P.val)
  right_inv P := Subtype.ext ((Subobject.mapIsoToOrderIso e).apply_symm_apply P.val)
  map_rel_iff' := (Subobject.mapIsoToOrderIso e).map_rel_iff

/-- The underlying subobject of `mapIso e P` is `(Subobject.map e.hom).obj P.1`. -/
@[simp, grind =]
lemma coe_mapIso {H : Grp (Over S)} (e : G ≅ H) (P : OpenSubgroupScheme G) :
    (mapIso e P).val = (Subobject.map e.hom).obj P.val := by rfl

/-- The underlying subobject of `(mapIso e).symm P` is `(Subobject.map e.inv).obj P.1`. -/
@[simp, grind =]
lemma coe_mapIso_symm {H : Grp (Over S)} (e : G ≅ H) (P : OpenSubgroupScheme H) :
    ((mapIso e).symm P).val = (Subobject.map e.inv).obj P.val := by rfl

/-- Transport along a composite isomorphism `e ≪≫ e'` agrees with iterated transport. -/
@[simp]
lemma mapIso_trans {H K : Grp (Over S)} (e : G ≅ H) (e' : H ≅ K) (P : OpenSubgroupScheme G) :
    mapIso (e ≪≫ e') P = mapIso e' (mapIso e P) :=
  Subtype.ext (Subobject.map_comp e.hom e'.hom P.val)

/-- Postcomposing an open subgroup immersion with a group-scheme isomorphism preserves openness. -/
instance isOpenImmersion_comp_iso_hom {H K : Grp (Over S)} (j : K ⟶ G)
    [IsOpenImmersion j.hom.hom.left] (e : G ≅ H) :
    IsOpenImmersion (j ≫ e.hom).hom.hom.left := by
  rw [← openSubgroupMorphismProperty_iff,
    (openSubgroupMorphismProperty S).cancel_right_of_respectsIso, openSubgroupMorphismProperty_iff]
  infer_instance

/-- Transporting `mk j` along `e : G ≅ H` yields `mk (j ≫ e.hom)`. -/
@[simp]
lemma mapIso_mk {H K : Grp (Over S)} (e : G ≅ H) (j : K ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    mapIso e (mk j) = mk (j ≫ e.hom) :=
  Subtype.ext (by rw [coe_mapIso, coe_mk, coe_mk, Subobject.map_mk])

/-- Postcomposing an open subgroup immersion with the inverse of a group-scheme isomorphism
preserves openness. -/
instance isOpenImmersion_comp_iso_inv {H K : Grp (Over S)} (j : K ⟶ H)
    [IsOpenImmersion j.hom.hom.left] (e : G ≅ H) :
    IsOpenImmersion (j ≫ e.inv).hom.hom.left :=
  isOpenImmersion_comp_iso_hom j e.symm

/-- Transporting `mk j` along `(mapIso e).symm` yields `mk (j ≫ e.inv)`. -/
@[simp]
lemma mapIso_symm_mk {H K : Grp (Over S)} (e : G ≅ H) (j : K ⟶ H)
    [IsOpenImmersion j.hom.hom.left] :
    (mapIso e).symm (mk j) = mk (j ≫ e.inv) :=
  Subtype.ext (by rw [coe_mapIso_symm, coe_mk, coe_mk, Subobject.map_mk])

/-- Base change of an open subgroup immersion along `s : T ⟶ S` is an open immersion. -/
instance isOpenImmersion_pullback_mapGrp_map {T : Scheme.{u}} (s : T ⟶ S) {H : Grp (Over S)}
    (j : H ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    IsOpenImmersion ((Over.pullback s).mapGrp.map j).hom.hom.left :=
  MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left s j.hom.hom).flip inferInstance

/-- Base change of an open subgroup scheme `P` of `G` along `s : T ⟶ S`. -/
noncomputable def baseChange {T : Scheme.{u}} (s : T ⟶ S) (P : OpenSubgroupScheme G) :
    OpenSubgroupScheme ((Over.pullback s).mapGrp.obj G) :=
  mk ((Over.pullback s).mapGrp.map P.val.arrow)

/-- Explicit formula for `OpenSubgroupScheme.baseChange`. -/
theorem baseChange_def {T : Scheme.{u}} (s : T ⟶ S) (P : OpenSubgroupScheme G) :
    baseChange s P = mk ((Over.pullback s).mapGrp.map P.val.arrow) := by rfl

/-- Base-changing `mk j` along `s : T ⟶ S` yields `mk ((Over.pullback s).mapGrp.map j)`. -/
@[simp]
theorem baseChange_mk {T : Scheme.{u}} (s : T ⟶ S) {H : Grp (Over S)} (j : H ⟶ G)
    [IsOpenImmersion j.hom.hom.left] :
    baseChange s (mk j) = mk ((Over.pullback s).mapGrp.map j) := by
  refine Subtype.ext ?_
  rw [coe_mk, baseChange_def, coe_mk]
  refine Subobject.mk_eq_mk_of_comm _ _ ((Over.pullback s).mapGrp.mapIso (mkIso j)) ?_
  rw [Functor.mapIso_hom, ← Functor.map_comp, ← (Iso.inv_comp_eq _).1 (mkIso_inv_comp_arrow j)]

/-- Base change preserves inclusions of open subgroup schemes. -/
theorem baseChange_mono {T : Scheme.{u}} (s : T ⟶ S) : Monotone (baseChange (G := G) s) := by
  intro P Q h
  refine Subtype.coe_le_coe.1 ?_
  rw [baseChange_def, baseChange_def, coe_mk, coe_mk]
  exact Subobject.mk_le_mk_of_comm
    ((Over.pullback s).mapGrp.map (Subobject.ofLE _ _ (Subtype.coe_le_coe.2 h)))
    (by rw [← Functor.map_comp, Subobject.ofLE_arrow])

end ArbitraryBase

end OpenSubgroupScheme

end TauCeti

/-! ### The open-subgroup criterion and automatic clopenness over a field -/

namespace TauCeti.GroupScheme

section OpenSubgroupCriterion

variable {S : Scheme.{u}} {H G : Over S} [GrpObj G]

/-- Construct the compatible group-object structure on an open subscheme `j : H ⟶ G` over `S`
closed under the ambient identity, multiplication, and inversion ranges. -/
@[instance_reducible]
noncomputable def grpObjOfOpenImmersion (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) : GrpObj H := by
  have : Mono j := Over.mono_of_mono_left j
  exact grpObjOfMono j (openImmersionOverLift j η[G] he)
    (openImmersionOverLift j ((j ⊗ₘ j) ≫ μ[G]) hm) (openImmersionOverLift j (j ≫ ι[G]) hi)
    (by simp) (by simp) (by simp)

/-- Explicit expression for `grpObjOfOpenImmersion` via `grpObjOfMono`. -/
theorem grpObjOfOpenImmersion_def (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) :
    grpObjOfOpenImmersion j he hm hi =
      @grpObjOfMono _ _ _ H G _ j (Over.mono_of_mono_left j) (openImmersionOverLift j η[G] he)
        (openImmersionOverLift j ((j ⊗ₘ j) ≫ μ[G]) hm) (openImmersionOverLift j (j ≫ ι[G]) hi)
        (by simp) (by simp) (by simp) := by rfl

/-- The unit morphism of `grpObjOfOpenImmersion` is the open-immersion lift of `η[G]`. -/
@[simp]
theorem grpObjOfOpenImmersion_one (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) :
    (grpObjOfOpenImmersion j he hm hi).one = openImmersionOverLift j η[G] he := by
  rw [grpObjOfOpenImmersion_def, grpObjOfMono_one]

/-- The multiplication morphism of `grpObjOfOpenImmersion` is the open-immersion lift of
`(j ⊗ₘ j) ≫ μ[G]`. -/
@[simp]
theorem grpObjOfOpenImmersion_mul (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) :
    (grpObjOfOpenImmersion j he hm hi).mul = openImmersionOverLift j ((j ⊗ₘ j) ≫ μ[G]) hm := by
  rw [grpObjOfOpenImmersion_def, grpObjOfMono_mul]

/-- The inversion morphism of `grpObjOfOpenImmersion` is the open-immersion lift of `j ≫ ι[G]`. -/
@[simp]
theorem grpObjOfOpenImmersion_inv (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) :
    (grpObjOfOpenImmersion j he hm hi).inv = openImmersionOverLift j (j ≫ ι[G]) hi := by
  rw [grpObjOfOpenImmersion_def, grpObjOfMono_inv]

/-- `j : H ⟶ G` is a monoid-object homomorphism for `grpObjOfOpenImmersion`. -/
theorem isMonHom_grpObjOfOpenImmersion (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) :
    let := grpObjOfOpenImmersion j he hm hi; IsMonHom j := by
  let := grpObjOfOpenImmersion j he hm hi; exact ⟨by simp, by simp⟩

/-- **The open-subgroup criterion.** An open immersion `j : H ⟶ G` over `S` admits a compatible
group-scheme structure on `H` if and only if the ranges of the ambient identity, restricted
multiplication, and restricted inversion lie in `Set.range j.left`. -/
theorem exists_grpObj_isMonHom_iff_range_subset (j : H ⟶ G) [IsOpenImmersion j.left] :
    (∃ h : GrpObj H, let := h; IsMonHom j) ↔
      Set.range η[G].left ⊆ Set.range j.left ∧
      Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left ∧
      Set.range (j ≫ ι[G]).left ⊆ Set.range j.left := by
  constructor
  · rintro ⟨h, hj⟩
    let := h; let := hj
    refine ⟨?_, ?_, ?_⟩
    · rw [← IsMonHom.one_hom j]; rintro _ ⟨x, rfl⟩; exact ⟨η[H].left x, rfl⟩
    · rw [← IsMonHom.mul_hom j]; rintro _ ⟨x, rfl⟩; exact ⟨μ[H].left x, rfl⟩
    · rw [← GrpObj.inv_hom j]; rintro _ ⟨x, rfl⟩; exact ⟨ι[H].left x, rfl⟩
  · rintro ⟨he, hm, hi⟩
    exact ⟨grpObjOfOpenImmersion j he hm hi, isMonHom_grpObjOfOpenImmersion j he hm hi⟩

/-- The compatible group-object structure on `H` supplied by `grpObjOfOpenImmersion` is unique. -/
theorem eq_grpObjOfOpenImmersion (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) (h : GrpObj H)
    (hj : @IsMonHom _ _ _ H G h.toMonObj inferInstance j) :
    h = grpObjOfOpenImmersion j he hm hi := by
  have : Mono j := Over.mono_of_mono_left j
  exact grpObj_eq_of_mono j _ _ hj (isMonHom_grpObjOfOpenImmersion j he hm hi)

/-- An open subgroup scheme of a commutative group scheme is commutative. -/
theorem isCommMonObj_grpObjOfOpenImmersion [IsCommMonObj G] (j : H ⟶ G) [IsOpenImmersion j.left]
    (he : Set.range η[G].left ⊆ Set.range j.left)
    (hm : Set.range ((j ⊗ₘ j) ≫ μ[G]).left ⊆ Set.range j.left)
    (hi : Set.range (j ≫ ι[G]).left ⊆ Set.range j.left) :
    let := grpObjOfOpenImmersion j he hm hi
    IsCommMonObj H := by
  let := grpObjOfOpenImmersion j he hm hi
  have : Mono j := Over.mono_of_mono_left j
  have := isMonHom_grpObjOfOpenImmersion j he hm hi
  exact isCommMonObj_of_mono j

end OpenSubgroupCriterion

section ClopenOverField

/-- **Automatic closedness of open subgroup schemes over a field.** Every homomorphism `j : H ⟶ G`
of group schemes over `Spec K` (for a field `K`) whose underlying scheme morphism is an open
immersion is also a closed immersion. -/
theorem isClosedImmersion_of_isOpenImmersion_grpHom {K : Type u} [Field K]
    {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H] (j : H ⟶ G) [IsMonHom j]
    [IsOpenImmersion j.left] : IsClosedImmersion j.left := by
  refine IsClosedImmersion.of_isPreimmersion j.left ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  let s : Spec (G.left.residueField x) ⟶ Spec (.of K) := G.left.fromSpecResidueField x ≫ G.hom
  let GK : Grp (Over (Spec (.of K))) := .mk G
  let HK : Grp (Over (Spec (.of K))) := .mk H
  let jK : HK ⟶ GK := Grp.homMk j
  have hjK_open : IsOpenImmersion jK.hom.hom.left := by
    change IsOpenImmersion j.left
    infer_instance
  let GLx : Grp (Over (Spec (G.left.residueField x))) := (Over.pullback s).mapGrp.obj GK
  let HLx : Grp (Over (Spec (G.left.residueField x))) := (Over.pullback s).mapGrp.obj HK
  let jLx : HLx ⟶ GLx := (Over.pullback s).mapGrp.map jK
  have hjL_open : IsOpenImmersion jLx.hom.hom.left :=
    OpenSubgroupScheme.isOpenImmersion_pullback_mapGrp_map s jK
  let pL : pullback G.hom s ⟶ G.left := pullback.fst G.hom s
  have hrange_jL : Set.range jLx.hom.hom.left = pL ⁻¹' Set.range j.left := by
    have hop := Scheme.preimage_opensRange_of_isPullback
      (g := j.left) (g' := jLx.hom.hom.left) (Over.isPullback_pullback_map_left s j).flip
    ext w
    change w ∈ jLx.hom.hom.left.opensRange ↔ pL w ∈ j.left.opensRange
    rw [← hop]; rfl
  let xLift : Spec (G.left.residueField x) ⟶ pullback G.hom s :=
    pullback.lift (G.left.fromSpecResidueField x) (𝟙 _) (by simp [s])
  let xTilde : 𝟙_ (Over (Spec (G.left.residueField x))) ⟶ GLx.X :=
    Over.homMk xLift (pullback.lift_snd _ _ _)
  let transIso := TauCeti.leftTranslation xTilde
  have : IsIso transIso.hom.left := inferInstance
  let tHom : HLx.X.left ⟶ GLx.X.left := jLx.hom.hom.left ≫ transIso.hom.left
  have htHom_open : IsOpenImmersion tHom := inferInstance
  let Wx : Set GLx.X.left := Set.range tHom
  have hWx_open : IsOpen Wx := tHom.isOpenEmbedding.isOpen_range
  let ptL : Spec (G.left.residueField x) := IsLocalRing.closedPoint _
  have hx_mem_Wx : xTilde.left ptL ∈ Wx := by
    have hone : η[HLx.X] ≫ jLx.hom.hom ≫ transIso.hom = xTilde := by
      rw [IsMonHom.one_hom_assoc, MonObj.one_eq_one, TauCeti.comp_leftTranslation_hom, mul_one,
        toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have heval := congrArg (fun f ↦ f.left ptL) hone
    exact ⟨η[HLx.X].left ptL,
      by simpa only [tHom, Over.comp_left, Scheme.Hom.comp_apply] using heval⟩
  have hpL_x : pL (xTilde.left ptL) = x := by
    have hcomp : xLift ≫ pL = G.left.fromSpecResidueField x := pullback.lift_fst _ _ _
    have hmem : (xLift ≫ pL) ptL ∈ ({x} : Set G.left) := by
      rw [hcomp, ← Scheme.range_fromSpecResidueField]
      exact ⟨ptL, rfl⟩
    exact hmem
  have hdisj : Wx ∩ Set.range jLx.hom.hom.left = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨y, hy⟩, hz_in⟩
    let Z : Over (Spec (G.left.residueField x)) :=
      Over.mk (GLx.X.left.fromSpecResidueField z ≫ GLx.X.hom)
    let ζ : Z ⟶ GLx.X := Over.homMk (GLx.X.left.fromSpecResidueField z) rfl
    have hζ_range : Set.range ζ.left ⊆ Set.range jLx.hom.hom.left := by
      change Set.range (GLx.X.left.fromSpecResidueField z) ⊆ _
      rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
      exact hz_in
    let h₁ : Z ⟶ HLx.X := openImmersionOverLift jLx.hom.hom ζ hζ_range
    let ζ' : Z ⟶ GLx.X := ζ ≫ transIso.inv
    have hζ'_range : Set.range ζ'.left ⊆ Set.range jLx.hom.hom.left := by
      rintro _ ⟨w, rfl⟩
      have hw : ζ.left w = z := by
        have hmem : ζ.left w ∈ ({z} : Set GLx.X.left) := by
          rw [← Scheme.range_fromSpecResidueField]
          exact ⟨w, rfl⟩
        exact hmem
      have hzy : transIso.inv.left z = jLx.hom.hom.left y := by
        have h1 := congrArg transIso.inv.left hy.symm
        simpa [tHom, ← Scheme.Hom.comp_apply, ← Over.comp_left] using h1
      exact ⟨y, hzy.symm.trans
        (by simpa [ζ', Over.comp_left] using congrArg transIso.inv.left hw.symm)⟩
    let h₂ : Z ⟶ HLx.X := openImmersionOverLift jLx.hom.hom ζ' hζ'_range
    have hprod : (h₁ * h₂⁻¹) ≫ jLx.hom.hom = toUnit Z ≫ xTilde := by
      rw [MonObj.mul_comp, GrpObj.inv_comp]
      dsimp only [h₁, h₂]
      rw [openImmersionOverLift_comp, openImmersionOverLift_comp]
      change ζ * (ζ ≫ (TauCeti.leftTranslation xTilde).inv)⁻¹ = toUnit Z ≫ xTilde
      rw [TauCeti.leftTranslation_inv, TauCeti.comp_leftTranslation_hom, GrpObj.comp_inv]
      group
    let ptZ : Spec (GLx.X.left.residueField z) := IsLocalRing.closedPoint _
    have hpt : Z.hom ptZ = ptL := Subsingleton.elim _ _
    have hx_in_jL : xTilde.left ptL ∈ Set.range jLx.hom.hom.left := by
      refine ⟨(h₁ * h₂⁻¹).left ptZ, ?_⟩
      have heval := congrArg (fun f ↦ f.left ptZ) hprod
      simpa only [Over.comp_left, Over.toUnit_left, Scheme.Hom.comp_apply, hpt] using heval
    rw [hrange_jL] at hx_in_jL
    exact hx (hpL_x ▸ hx_in_jL)
  refine ⟨pL '' Wx, ?_, pL.isOpenMap Wx hWx_open, ⟨xTilde.left ptL, hx_mem_Wx, hpL_x⟩⟩
  rintro _ ⟨z, hzW, rfl⟩ hz_in
  have hz_jL : z ∈ Set.range jLx.hom.hom.left := by rwa [hrange_jL]
  exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzW, hz_jL⟩

/-- Over a field `K`, the range of any open-immersion homomorphism of group schemes is clopen. -/
theorem isClopen_range_of_isOpenImmersion_grpHom {K : Type u} [Field K]
    {G H : Over (Spec (.of K))} [GrpObj G] [GrpObj H] (j : H ⟶ G) [IsMonHom j]
    [IsOpenImmersion j.left] : IsClopen (Set.range j.left) :=
  have : IsClosedImmersion j.left := isClosedImmersion_of_isOpenImmersion_grpHom j
  ⟨j.left.isClosedEmbedding.isClosed_range, j.left.isOpenEmbedding.isOpen_range⟩

end ClopenOverField

end TauCeti.GroupScheme

namespace TauCeti.OpenSubgroupScheme

section OverField

variable {K : Type u} [Field K] {G : Grp (Over (Spec (.of K)))}

/-- Over a field `K`, the representative arrow of any open subgroup scheme is a closed immersion. -/
instance isClosedImmersion_arrow_of_field (P : OpenSubgroupScheme G) :
    IsClosedImmersion P.val.arrow.hom.hom.left :=
  TauCeti.GroupScheme.isClosedImmersion_of_isOpenImmersion_grpHom P.val.arrow.hom.hom

/-- Canonical coercion from open subgroup schemes to closed subgroup schemes over a field `K`. -/
def toClosedSubgroupScheme (P : OpenSubgroupScheme G) : ClosedSubgroupScheme G :=
  ⟨P.val, (closedSubgroupMorphismProperty_iff _ _).2 inferInstance⟩

/-- Explicit definition of `OpenSubgroupScheme.toClosedSubgroupScheme`. -/
theorem toClosedSubgroupScheme_def (P : OpenSubgroupScheme G) :
    P.toClosedSubgroupScheme =
      ⟨P.val, (closedSubgroupMorphismProperty_iff _ _).2 inferInstance⟩ := by
  rfl

/-- The underlying subobject of `P.toClosedSubgroupScheme` is `P.1`. -/
@[simp, grind =]
theorem coe_toClosedSubgroupScheme (P : OpenSubgroupScheme G) :
    P.toClosedSubgroupScheme.val = P.val := by rfl

/-- `toClosedSubgroupScheme` is injective on open subgroup schemes over a field `K`. -/
theorem toClosedSubgroupScheme_injective :
    Function.Injective (toClosedSubgroupScheme (G := G)) := fun _ _ h ↦
  Subtype.ext (by simpa only [← coe_toClosedSubgroupScheme] using congrArg Subtype.val h)

/-- `toClosedSubgroupScheme` reflects and preserves the order on subgroup schemes over a field
`K`. -/
@[simp, grind =]
theorem toClosedSubgroupScheme_le_iff {P Q : OpenSubgroupScheme G} :
    P.toClosedSubgroupScheme ≤ Q.toClosedSubgroupScheme ↔ P ≤ Q := by
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, coe_toClosedSubgroupScheme,
    coe_toClosedSubgroupScheme]

/-- Converting `OpenSubgroupScheme.mk j` to a closed subgroup scheme over a field `K` yields
`ClosedSubgroupScheme.mk j`. -/
@[simp]
theorem toClosedSubgroupScheme_mk {H : Grp (Over (Spec (.of K)))} (j : H ⟶ G)
    [IsOpenImmersion j.hom.hom.left] :
    (mk j).toClosedSubgroupScheme =
      have : IsClosedImmersion j.hom.hom.left :=
        TauCeti.GroupScheme.isClosedImmersion_of_isOpenImmersion_grpHom j.hom.hom
      ClosedSubgroupScheme.mk j := by
  refine Subtype.ext ?_
  rw [coe_toClosedSubgroupScheme, coe_mk, ClosedSubgroupScheme.coe_mk]

end OverField

end TauCeti.OpenSubgroupScheme
