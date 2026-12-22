module

public import PaperLib.CategoryTheory.NoetherianForm.BasicExt
public import PaperLib.GroupTheory.QuotientGroup.Butterfly
public import Mathlib.Algebra.Category.Grp.Basic

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The Noetherian Form of Groups and Subgroups

This module constructs the motivating concrete example of a noetherian form, given by the
forgetful functor `grpFormFunctor : GrpSubgroupPair.{u} ⥤ GrpCat.{u}` from pairs `(G, H)` of a
group `G` together with a subgroup `H ≤ G`:

1. **Category of group–subgroup pairs**: `GrpSubgroupPair.{u}` has objects `(G, H)` with
   `G : GrpCat.{u}` and `H : Subgroup G`, and morphisms `(G, H) ⟶ (K, L)` given by group
   homomorphisms `f : G ⟶ K` satisfying `Subgroup.map f.hom H ≤ L`. The forgetful functor
   `grpFormFunctor` is faithful and amnestic (`instFaithfulGrpForm`, `instIsAmnesticGrpForm`).
2. **Fiber identification**: each fiber `Functor.Fiber grpFormFunctor G` is canonically order-
   isomorphic to `Subgroup G` via `fiberOrderIso G`, identifying `SubRel f` with
   `Subgroup.map f.hom _ ≤ _`.
3. **Noetherian form structure**:
   - Axiom (D) (`instIsGaloisFormGrpForm`): direct and inverse images correspond under
     `fiberOrderIso` to `Subgroup.map f.hom` and `Subgroup.comap f.hom`.
   - Bounded lattice fibers (`instIsBoundedLatticeFibersGrpForm`) and Axiom (A)
     (`instIsModularFormGrpForm`): `Subgroup.comap_map_eq` and `Subgroup.map_comap_eq` realize
     the modular reciprocity identities `f⁻¹(f(X)) = X ⊔ ker f` and `f(f⁻¹(Y)) = Y ⊓ im f`.
   - Kernels, images, normality, conormality, embeddings, projections, and relative normality:
     `ker f` corresponds to `f.hom.ker`, `im f` to `f.hom.range`, `IsNormal` to `Subgroup.Normal`,
     `IsConormal` holds for every subgroup, `IsEmbed` corresponds to injectivity, `IsProj` to
     surjectivity, and `IsRelNormal` to `Subgroup.IsNormalStep`.
   - Axioms (F) and (B) (`instIsNoetherianFormGrpForm`): proved via the First Isomorphism Theorem
     (`QuotientGroup.quotientKerEquivRange`) and `Subgroup.sup_normal`.
4. **Duality and concrete non-abelian witnesses**: `grpFormFunctor.op` is automatically a
   noetherian form under standard Lean axioms, and `DihedralGroup 4` provides an explicit
   non-abelian witness with a non-normal subgroup `⟨sr 0⟩` that is relatively normal inside the
   Klein four-subgroup as well as a failure of full modularity in its fiber lattice.

## Main declarations

- `CategoryTheory.NoetherianForm.GrpSubgroupPair`,
  `CategoryTheory.NoetherianForm.grpFormFunctor`,
  `CategoryTheory.NoetherianForm.fiberOrderIso`.
- `CategoryTheory.NoetherianForm.instIsGaloisFormGrpForm`,
  `CategoryTheory.NoetherianForm.instIsBoundedLatticeFibersGrpForm`,
  `CategoryTheory.NoetherianForm.instIsModularFormGrpForm`,
  `CategoryTheory.NoetherianForm.instIsNoetherianFormGrpForm`.
- `CategoryTheory.NoetherianForm.isNormal_grpFormFunctor_iff`,
  `CategoryTheory.NoetherianForm.isConormal_grpFormFunctor`,
  `CategoryTheory.NoetherianForm.isEmbed_grpFormFunctor_iff`,
  `CategoryTheory.NoetherianForm.isProj_grpFormFunctor_iff`,
  `CategoryTheory.NoetherianForm.isRelNormal_grpFormFunctor_iff`.
- `CategoryTheory.NoetherianForm.isNoetherianForm_grpFormFunctor_op`,
  `CategoryTheory.NoetherianForm.isRelNormal_dihedralFourRefl_klein`,
  `CategoryTheory.NoetherianForm.not_isNormal_dihedralFourReflFiber`,
  `CategoryTheory.NoetherianForm.dihedralFour_fiber_nonmodular`.

## References

* Kishan Dayaram, Amartya Goswami, Zurab Janelidze, *Isbell's subfactor projections in a
  noetherian form*, arXiv:2408.05731 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace CategoryTheory.NoetherianForm

open CategoryTheory CategoryTheory.Functor Category

section CategoryAndFiber

/-- A pair `(G, H)` consisting of a bundled group `G : GrpCat.{u}` and a subgroup `H ≤ G`. -/
structure GrpSubgroupPair : Type (u + 1) where
  /-- The ambient group. -/
  grp : GrpCat.{u}
  /-- The distinguished subgroup of `grp`. -/
  sub : Subgroup grp

namespace GrpSubgroupPair

/-- A morphism `(G, H) ⟶ (K, L)` in `GrpSubgroupPair` is a group homomorphism `f : G ⟶ K`
carrying `H` into `L`. -/
abbrev Hom (X Y : GrpSubgroupPair.{u}) : Type u :=
  { f : X.grp ⟶ Y.grp // Subgroup.map f.hom X.sub ≤ Y.sub }

/-- Category structure on `GrpSubgroupPair`. -/
instance instCategory : Category.{u} GrpSubgroupPair.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.grp, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by
    rw [GrpCat.hom_comp, ← Subgroup.map_map]
    exact (Subgroup.map_mono f.property).trans g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Extensionality for morphisms in `GrpSubgroupPair`. -/
@[ext]
lemma hom_ext {X Y : GrpSubgroupPair.{u}} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  Subtype.ext h

/-- The underlying group homomorphism of an identity morphism in `GrpSubgroupPair`. -/
@[simp]
lemma id_val (X : GrpSubgroupPair.{u}) : (𝟙 X : X ⟶ X).val = 𝟙 X.grp := rfl

/-- The underlying group homomorphism of a composition in `GrpSubgroupPair`. -/
@[simp]
lemma comp_val {X Y Z : GrpSubgroupPair.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := rfl

end GrpSubgroupPair

/-- Forgetful functor `(G, H) ↦ G` from `GrpSubgroupPair` to `GrpCat`. -/
@[expose]
def grpFormFunctor : GrpSubgroupPair.{u} ⥤ GrpCat.{u} where
  obj X := X.grp
  map f := f.val

/-- Object action of `grpFormFunctor`. -/
@[simp]
lemma grpFormFunctor_obj (X : GrpSubgroupPair.{u}) : grpFormFunctor.obj X = X.grp := rfl

/-- Morphism action of `grpFormFunctor`. -/
@[simp]
lemma grpFormFunctor_map {X Y : GrpSubgroupPair.{u}} (f : X ⟶ Y) :
    grpFormFunctor.map f = f.val := rfl

/-- The forgetful functor `grpFormFunctor` is faithful. -/
instance instFaithfulGrpForm : grpFormFunctor.{u}.Faithful where
  map_injective h := Subtype.ext h

private lemma heq_of_isHomLift {G H : GrpCat.{u}} (f : G ⟶ H)
    {X Y : GrpSubgroupPair.{u}} (φ : X ⟶ Y) (h : grpFormFunctor.IsHomLift f φ) :
    HEq φ.val f := by
  cases h
  rfl

private lemma isHomLift_of_eq {G H : GrpCat.{u}} (f : G ⟶ H)
    {S : Subgroup G} {T : Subgroup H}
    (φ : ({ grp := G, sub := S } : GrpSubgroupPair.{u}) ⟶ { grp := H, sub := T })
    (h : φ.val = f) : grpFormFunctor.IsHomLift f φ := by
  subst h
  exact IsHomLift.map (p := grpFormFunctor) φ

/-- The forgetful functor `grpFormFunctor` is amnestic. -/
instance instIsAmnesticGrpForm : grpFormFunctor.{u}.IsAmnestic := by
  refine IsAmnestic.of_faithful fun {G} {X Y} ⟨e⟩ ↦ ?_
  rcases X with ⟨⟨G₁, S₁⟩, h₁⟩
  rcases Y with ⟨⟨G₂, S₂⟩, h₂⟩
  have h₁' : G₁ = G := h₁
  have h₂' : G₂ = G := h₂
  cases h₁'
  cases h₂'
  have hhom : e.hom.val.val = 𝟙 G :=
    eq_of_heq (heq_of_isHomLift (𝟙 G) e.hom.val e.hom.property)
  have hinv : e.inv.val.val = 𝟙 G :=
    eq_of_heq (heq_of_isHomLift (𝟙 G) e.inv.val e.inv.property)
  have h12 : S₁ ≤ S₂ := by
    intro x hx
    have hx' : (e.hom.val.val).hom x ∈ S₂ := e.hom.val.property ⟨x, hx, rfl⟩
    have heq : (e.hom.val.val).hom x = x := congrArg (fun (f : G ⟶ G) ↦ f.hom x) hhom
    exact heq ▸ hx'
  have h21 : S₂ ≤ S₁ := by
    intro x hx
    have hx' : (e.inv.val.val).hom x ∈ S₁ := e.inv.val.property ⟨x, hx, rfl⟩
    have heq : (e.inv.val.val).hom x = x := congrArg (fun (f : G ⟶ G) ↦ f.hom x) hinv
    exact heq ▸ hx'
  have hS : S₁ = S₂ := le_antisymm h12 h21
  cases hS
  rfl

private lemma subRel_grpFormFunctor_iff_aux {G H : GrpCat.{u}} (f : G ⟶ H)
    (X : Fiber grpFormFunctor.{u} G) (Y : Fiber grpFormFunctor.{u} H) :
    grpFormFunctor.SubRel f X Y ↔
      Subgroup.map f.hom (Subgroup.map (eqToHom X.property).hom X.val.sub) ≤
        Subgroup.map (eqToHom Y.property).hom Y.val.sub := by
  rcases X with ⟨⟨G', S⟩, hX⟩
  rcases Y with ⟨⟨H', T⟩, hY⟩
  have hX' : G' = G := hX
  have hY' : H' = H := hY
  cases hX'
  cases hY'
  have hXeq : Subgroup.map (eqToHom hX).hom S = S :=
    Subgroup.ext fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hYeq : Subgroup.map (eqToHom hY).hom T = T :=
    Subgroup.ext fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  change grpFormFunctor.SubRel f ⟨⟨G, S⟩, hX⟩ ⟨⟨H, T⟩, hY⟩ ↔
    Subgroup.map f.hom (Subgroup.map (eqToHom hX).hom S) ≤ Subgroup.map (eqToHom hY).hom T
  rw [hXeq, hYeq]
  constructor
  · rintro ⟨φ, hφ⟩
    have hmap : φ.val = f := eq_of_heq (heq_of_isHomLift f φ hφ)
    intro y ⟨x, hx, hxy⟩
    have hx' : φ.val.hom x ∈ T := φ.property ⟨x, hx, rfl⟩
    have hfx : φ.val.hom x = f.hom x := congrArg (fun (g : G ⟶ H) ↦ g.hom x) hmap
    exact hxy ▸ hfx ▸ hx'
  · intro hle
    exact ⟨⟨f, hle⟩, isHomLift_of_eq f ⟨f, hle⟩ rfl⟩

/-- Canonical order isomorphism identifying the fiber of `grpFormFunctor` over `G` with the
subgroup lattice `Subgroup G`. -/
@[expose]
def fiberOrderIso (G : GrpCat.{u}) : Fiber grpFormFunctor.{u} G ≃o Subgroup G where
  toFun X := Subgroup.map (eqToHom X.property).hom X.val.sub
  invFun K := ⟨⟨G, K⟩, rfl⟩
  left_inv X := by
    rcases X with ⟨⟨G', S⟩, h⟩
    apply Subtype.ext
    have h' : G' = G := h
    cases h'
    exact congrArg (GrpSubgroupPair.mk G)
      (Subgroup.ext fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩)
  right_inv K :=
    Subgroup.ext fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  map_rel_iff' {X Y} := by
    change Subgroup.map (eqToHom X.property).hom X.val.sub ≤
        Subgroup.map (eqToHom Y.property).hom Y.val.sub ↔ X ≤ Y
    rw [fiber_le_iff_subRel, subRel_grpFormFunctor_iff_aux, GrpCat.hom_id, Subgroup.map_id]

/-- Formula for `fiberOrderIso` on an arbitrary fiber element. -/
lemma fiberOrderIso_apply (G : GrpCat.{u}) (X : Fiber grpFormFunctor.{u} G) :
    fiberOrderIso G X = Subgroup.map (eqToHom X.property).hom X.val.sub := rfl

/-- Evaluating `fiberOrderIso G` on a canonical pair `⟨⟨G, K⟩, rfl⟩`. -/
@[simp]
lemma fiberOrderIso_mk (G : GrpCat.{u}) (K : Subgroup G) :
    fiberOrderIso G ⟨⟨G, K⟩, rfl⟩ = K :=
  (fiberOrderIso G).apply_symm_apply K

/-- Explicit formula for `(fiberOrderIso G).symm`. -/
lemma fiberOrderIso_symm_apply (G : GrpCat.{u}) (K : Subgroup G) :
    (fiberOrderIso G).symm K = ⟨⟨G, K⟩, rfl⟩ := rfl

/-- Characterization of `grpFormFunctor.SubRel f X Y` in terms of `Subgroup.map`. -/
lemma subRel_grpFormFunctor_iff {G H : GrpCat.{u}} (f : G ⟶ H)
    (X : Fiber grpFormFunctor.{u} G) (Y : Fiber grpFormFunctor.{u} H) :
    grpFormFunctor.SubRel f X Y ↔
      Subgroup.map f.hom (fiberOrderIso G X) ≤ fiberOrderIso H Y :=
  subRel_grpFormFunctor_iff_aux f X Y

end CategoryAndFiber

section GaloisModularAndNoetherian

/-- Axiom (D): `grpFormFunctor` is a Galois form, with direct and inverse images induced by
`Subgroup.map` and `Subgroup.comap`. -/
instance instIsGaloisFormGrpForm : grpFormFunctor.{u}.IsGaloisForm where
  exists_galois {G H} f := by
    refine ⟨fun X ↦ (fiberOrderIso H).symm (Subgroup.map f.hom (fiberOrderIso G X)),
      fun Y ↦ (fiberOrderIso G).symm (Subgroup.comap f.hom (fiberOrderIso H Y)), ?_, ?_⟩
    · intro X Y
      rw [(fiberOrderIso H).symm_apply_le, subRel_grpFormFunctor_iff]
    · intro X Y
      rw [subRel_grpFormFunctor_iff, Subgroup.map_le_iff_le_comap,
        (fiberOrderIso G).le_symm_apply]
  exists_subRel_mid {E G H} g f W Y hWY := by
    rw [subRel_grpFormFunctor_iff, GrpCat.hom_comp, ← Subgroup.map_map] at hWY
    refine ⟨(fiberOrderIso G).symm (Subgroup.map g.hom (fiberOrderIso E W)), ?_, ?_⟩
    · rw [subRel_grpFormFunctor_iff, OrderIso.apply_symm_apply]
    · rw [subRel_grpFormFunctor_iff, OrderIso.apply_symm_apply]
      exact hWY

/-- Direct image along `f` in `grpFormFunctor` corresponds to `Subgroup.map f.hom`. -/
@[simp]
theorem fiberOrderIso_dirImage {G H : GrpCat.{u}} (f : G ⟶ H)
    (X : Fiber grpFormFunctor.{u} G) :
    fiberOrderIso H (grpFormFunctor.dirImage f X) = Subgroup.map f.hom (fiberOrderIso G X) := by
  have hd := grpFormFunctor.dirImage_unique f
    (fun A ↦ (fiberOrderIso H).symm (Subgroup.map f.hom (fiberOrderIso G A))) ?_
  · rw [← hd, OrderIso.apply_symm_apply]
  · intro A B
    rw [(fiberOrderIso H).symm_apply_le, subRel_grpFormFunctor_iff]

/-- Explicit formula for `grpFormFunctor.dirImage`. -/
theorem dirImage_grpFormFunctor_eq {G H : GrpCat.{u}} (f : G ⟶ H)
    (X : Fiber grpFormFunctor.{u} G) :
    grpFormFunctor.dirImage f X =
      (fiberOrderIso H).symm (Subgroup.map f.hom (fiberOrderIso G X)) :=
  (fiberOrderIso H).injective (by rw [fiberOrderIso_dirImage, OrderIso.apply_symm_apply])

/-- Inverse image along `f` in `grpFormFunctor` corresponds to `Subgroup.comap f.hom`. -/
@[simp]
theorem fiberOrderIso_invImage {G H : GrpCat.{u}} (f : G ⟶ H)
    (Y : Fiber grpFormFunctor.{u} H) :
    fiberOrderIso G (grpFormFunctor.invImage f Y) = Subgroup.comap f.hom (fiberOrderIso H Y) := by
  have hu := grpFormFunctor.invImage_unique f
    (fun B ↦ (fiberOrderIso G).symm (Subgroup.comap f.hom (fiberOrderIso H B))) ?_
  · rw [← hu, OrderIso.apply_symm_apply]
  · intro A B
    rw [subRel_grpFormFunctor_iff, Subgroup.map_le_iff_le_comap, (fiberOrderIso G).le_symm_apply]

/-- Explicit formula for `grpFormFunctor.invImage`. -/
theorem invImage_grpFormFunctor_eq {G H : GrpCat.{u}} (f : G ⟶ H)
    (Y : Fiber grpFormFunctor.{u} H) :
    grpFormFunctor.invImage f Y =
      (fiberOrderIso G).symm (Subgroup.comap f.hom (fiberOrderIso H Y)) :=
  (fiberOrderIso G).injective (by rw [fiberOrderIso_invImage, OrderIso.apply_symm_apply])

/-- Every fiber of `grpFormFunctor` is a bounded lattice, transported from `Subgroup G`. -/
instance instIsBoundedLatticeFibersGrpForm : grpFormFunctor.{u}.IsBoundedLatticeFibers where
  exists_bot G := ⟨(fiberOrderIso G).symm ⊥, fun X ↦ by
    rw [(fiberOrderIso G).symm_apply_le]
    exact bot_le⟩
  exists_top G := ⟨(fiberOrderIso G).symm ⊤, fun X ↦ by
    rw [(fiberOrderIso G).le_symm_apply]
    exact le_top⟩
  exists_inf {G} X Y :=
    ⟨(fiberOrderIso G).symm (fiberOrderIso G X ⊓ fiberOrderIso G Y),
      by rw [(fiberOrderIso G).symm_apply_le]; exact inf_le_left,
      by rw [(fiberOrderIso G).symm_apply_le]; exact inf_le_right,
      fun Z hZX hZY ↦ by
        rw [(fiberOrderIso G).le_symm_apply]
        exact le_inf ((fiberOrderIso G).map_rel_iff.2 hZX) ((fiberOrderIso G).map_rel_iff.2 hZY)⟩
  exists_sup {G} X Y :=
    ⟨(fiberOrderIso G).symm (fiberOrderIso G X ⊔ fiberOrderIso G Y),
      by rw [(fiberOrderIso G).le_symm_apply]; exact le_sup_left,
      by rw [(fiberOrderIso G).le_symm_apply]; exact le_sup_right,
      fun Z hXZ hYZ ↦ by
        rw [(fiberOrderIso G).symm_apply_le]
        exact sup_le ((fiberOrderIso G).map_rel_iff.2 hXZ) ((fiberOrderIso G).map_rel_iff.2 hYZ)⟩

/-- `fiberOrderIso` preserves the least element `⊥`. -/
@[simp]
lemma fiberOrderIso_bot (G : GrpCat.{u}) :
    fiberOrderIso G (⊥ : Fiber grpFormFunctor.{u} G) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [← (fiberOrderIso G).apply_symm_apply ⊥, (fiberOrderIso G).le_iff_le]
  exact bot_le

/-- `fiberOrderIso` preserves the greatest element `⊤`. -/
@[simp]
lemma fiberOrderIso_top (G : GrpCat.{u}) :
    fiberOrderIso G (⊤ : Fiber grpFormFunctor.{u} G) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← (fiberOrderIso G).apply_symm_apply ⊤, (fiberOrderIso G).le_iff_le]
  exact le_top

/-- `fiberOrderIso` preserves binary meets. -/
lemma fiberOrderIso_inf (G : GrpCat.{u}) (X Y : Fiber grpFormFunctor.{u} G) :
    fiberOrderIso G (X ⊓ Y) = fiberOrderIso G X ⊓ fiberOrderIso G Y :=
  map_inf (fiberOrderIso G) X Y

/-- `fiberOrderIso` preserves binary joins. -/
lemma fiberOrderIso_sup (G : GrpCat.{u}) (X Y : Fiber grpFormFunctor.{u} G) :
    fiberOrderIso G (X ⊔ Y) = fiberOrderIso G X ⊔ fiberOrderIso G Y :=
  map_sup (fiberOrderIso G) X Y

/-- `(fiberOrderIso G).symm` preserves `⊥`. -/
lemma fiberOrderIso_symm_bot (G : GrpCat.{u}) :
    (fiberOrderIso G).symm ⊥ = (⊥ : Fiber grpFormFunctor.{u} G) :=
  (fiberOrderIso G).injective (by simp)

/-- `(fiberOrderIso G).symm` preserves `⊤`. -/
lemma fiberOrderIso_symm_top (G : GrpCat.{u}) :
    (fiberOrderIso G).symm ⊤ = (⊤ : Fiber grpFormFunctor.{u} G) :=
  (fiberOrderIso G).injective (by simp)

/-- `(fiberOrderIso G).symm` preserves binary meets. -/
lemma fiberOrderIso_symm_inf (G : GrpCat.{u}) (H K : Subgroup G) :
    (fiberOrderIso G).symm (H ⊓ K) = (fiberOrderIso G).symm H ⊓ (fiberOrderIso G).symm K :=
  (fiberOrderIso G).injective (by simp)

/-- `(fiberOrderIso G).symm` preserves binary joins. -/
lemma fiberOrderIso_symm_sup (G : GrpCat.{u}) (H K : Subgroup G) :
    (fiberOrderIso G).symm (H ⊔ K) = (fiberOrderIso G).symm H ⊔ (fiberOrderIso G).symm K :=
  (fiberOrderIso G).injective (by simp)

/-- The form kernel `grpFormFunctor.ker f` corresponds to `f.hom.ker`. -/
@[simp]
theorem fiberOrderIso_ker {G H : GrpCat.{u}} (f : G ⟶ H) :
    fiberOrderIso G (grpFormFunctor.ker f) = f.hom.ker := by
  rw [ker_def, fiberOrderIso_invImage, fiberOrderIso_bot, MonoidHom.comap_bot]

/-- Explicit formula for `grpFormFunctor.ker f`. -/
theorem ker_grpFormFunctor_eq {G H : GrpCat.{u}} (f : G ⟶ H) :
    grpFormFunctor.ker f = (fiberOrderIso G).symm f.hom.ker :=
  (fiberOrderIso G).injective (by rw [fiberOrderIso_ker, OrderIso.apply_symm_apply])

/-- The form image `grpFormFunctor.im f` corresponds to `f.hom.range`. -/
@[simp]
theorem fiberOrderIso_im {G H : GrpCat.{u}} (f : G ⟶ H) :
    fiberOrderIso H (grpFormFunctor.im f) = f.hom.range := by
  rw [im_def, fiberOrderIso_dirImage, fiberOrderIso_top, Subgroup.map_top]

/-- Explicit formula for `grpFormFunctor.im f`. -/
theorem im_grpFormFunctor_eq {G H : GrpCat.{u}} (f : G ⟶ H) :
    grpFormFunctor.im f = (fiberOrderIso H).symm f.hom.range :=
  (fiberOrderIso H).injective (by rw [fiberOrderIso_im, OrderIso.apply_symm_apply])

/-- Axiom (A): `grpFormFunctor` is a modular form. -/
instance instIsModularFormGrpForm : grpFormFunctor.{u}.IsModularForm where
  invImage_dirImage {G H} f X := by
    apply (fiberOrderIso G).injective
    rw [fiberOrderIso_invImage, fiberOrderIso_dirImage, Subgroup.comap_map_eq,
      fiberOrderIso_sup, fiberOrderIso_ker]
  dirImage_invImage {G H} f Y := by
    apply (fiberOrderIso H).injective
    rw [fiberOrderIso_dirImage, fiberOrderIso_invImage, Subgroup.map_comap_eq, inf_comm,
      fiberOrderIso_inf, fiberOrderIso_im]

/-- A subgroup in the fiber of `grpFormFunctor` over `G` is form-normal if and only if it is a
normal subgroup of `G`. -/
theorem isNormal_grpFormFunctor_iff {G : GrpCat.{u}} (X : Fiber grpFormFunctor.{u} G) :
    grpFormFunctor.IsNormal X ↔ (fiberOrderIso G X).Normal := by
  constructor
  · rintro ⟨H, f, rfl⟩
    rw [fiberOrderIso_ker]
    exact f.hom.normal_ker
  · intro hN
    let K : Subgroup G := fiberOrderIso G X
    refine ⟨GrpCat.of (G ⧸ K), GrpCat.ofHom (QuotientGroup.mk' K), ?_⟩
    apply (fiberOrderIso G).injective
    rw [fiberOrderIso_ker, GrpCat.hom_ofHom, QuotientGroup.ker_mk']

/-- Variant of `isNormal_grpFormFunctor_iff` for `K : Subgroup G`. -/
theorem isNormal_grpFormFunctor_symm_iff {G : GrpCat.{u}} (K : Subgroup G) :
    grpFormFunctor.IsNormal ((fiberOrderIso G).symm K) ↔ K.Normal := by
  rw [isNormal_grpFormFunctor_iff, OrderIso.apply_symm_apply]

/-- Every subgroup in a fiber of `grpFormFunctor` is conormal (via subgroup inclusion). -/
theorem isConormal_grpFormFunctor {G : GrpCat.{u}} (X : Fiber grpFormFunctor.{u} G) :
    grpFormFunctor.IsConormal X := by
  let K : Subgroup G := fiberOrderIso G X
  refine ⟨GrpCat.of K, GrpCat.ofHom K.subtype, ?_⟩
  apply (fiberOrderIso G).injective
  rw [fiberOrderIso_im, GrpCat.hom_ofHom, Subgroup.range_subtype]

/-- Equivalence `grpFormFunctor.IsConormal X ↔ True`. -/
theorem isConormal_grpFormFunctor_iff {G : GrpCat.{u}} (X : Fiber grpFormFunctor.{u} G) :
    grpFormFunctor.IsConormal X ↔ True :=
  iff_true_intro (isConormal_grpFormFunctor X)

/-- Every subgroup `K : Subgroup G` is conormal in the fiber of `grpFormFunctor` over `G`. -/
theorem isConormal_grpFormFunctor_symm {G : GrpCat.{u}} (K : Subgroup G) :
    grpFormFunctor.IsConormal ((fiberOrderIso G).symm K) :=
  isConormal_grpFormFunctor _

/-- Characterization of embeddings `IsEmbedAt X ι` in `grpFormFunctor`. -/
theorem isEmbedAt_grpFormFunctor_iff {G D : GrpCat.{u}} (X : Fiber grpFormFunctor.{u} G)
    (ι : D ⟶ G) :
    grpFormFunctor.IsEmbedAt X ι ↔
      Function.Injective ι.hom ∧ ι.hom.range = fiberOrderIso G X := by
  constructor
  · intro hι
    have him : ι.hom.range = fiberOrderIso G X := by
      rw [← fiberOrderIso_im ι, hι.im_eq grpFormFunctor (isConormal_grpFormFunctor X)]
    have hker : ι.hom.ker = ⊥ := by
      have hmono : Mono ι := hι.mono
      exact GrpCat.ker_eq_bot_of_mono ι
    exact ⟨(MonoidHom.ker_eq_bot_iff ι.hom).1 hker, him⟩
  · rintro ⟨hinj, hrng⟩
    refine ⟨?_, fun H f hf ↦ ?_⟩
    · rw [← (fiberOrderIso G).map_rel_iff, fiberOrderIso_im, hrng]
    · have hle : f.hom.range ≤ ι.hom.range := by
        rw [hrng, ← fiberOrderIso_im f]
        exact (fiberOrderIso G).map_rel_iff.2 hf
      let e : D ≃* ι.hom.range := MonoidHom.ofInjective hinj
      let f' : H ⟶ D :=
        GrpCat.ofHom
          (e.symm.toMonoidHom.comp (f.hom.codRestrict ι.hom.range fun h ↦ hle ⟨h, rfl⟩))
      refine ⟨f', ?_, fun g hg ↦ ?_⟩
      · apply GrpCat.hom_ext
        ext h
        change ι.hom (e.symm ⟨f.hom h, _⟩) = f.hom h
        exact MonoidHom.apply_ofInjective_symm hinj ⟨f.hom h, _⟩
      · apply GrpCat.hom_ext
        ext h
        apply hinj
        have hcomp : (g ≫ ι) h = (f' ≫ ι) h := by
          have h1 : f' ≫ ι = f := by
            apply GrpCat.hom_ext
            ext x
            change ι.hom (e.symm ⟨f.hom x, _⟩) = f.hom x
            exact MonoidHom.apply_ofInjective_symm hinj ⟨f.hom x, _⟩
          rw [hg, h1]
        simpa [GrpCat.comp_apply] using hcomp

/-- Canonical embedding associated to `K : Subgroup G` given by `K.subtype`. -/
theorem isEmbedAt_grpFormFunctor_subtype (G : GrpCat.{u}) (K : Subgroup G) :
    grpFormFunctor.IsEmbedAt ((fiberOrderIso G).symm K) (GrpCat.ofHom K.subtype) := by
  rw [isEmbedAt_grpFormFunctor_iff, GrpCat.hom_ofHom, OrderIso.apply_symm_apply]
  exact ⟨Subtype.coe_injective, K.range_subtype⟩

/-- A morphism in `GrpCat` is a form embedding if and only if it is injective. -/
theorem isEmbed_grpFormFunctor_iff {D G : GrpCat.{u}} (ι : D ⟶ G) :
    grpFormFunctor.IsEmbed ι ↔ Function.Injective ι.hom := by
  rw [isEmbed_def, isEmbedAt_grpFormFunctor_iff, fiberOrderIso_im]
  exact and_iff_left rfl

/-- Characterization of projections `IsProjAt X π` in `grpFormFunctor`. -/
theorem isProjAt_grpFormFunctor_iff {G Q : GrpCat.{u}} (X : Fiber grpFormFunctor.{u} G)
    (π : G ⟶ Q) :
    grpFormFunctor.IsProjAt X π ↔
      Function.Surjective π.hom ∧
        π.hom.ker = Subgroup.normalClosure (fiberOrderIso G X : Set G) := by
  constructor
  · intro hπ
    have hepi : Epi π := hπ.epi
    have hsurj : Function.Surjective π.hom := (GrpCat.epi_iff_surjective π).1 hepi
    have hle₁ : Subgroup.normalClosure (fiberOrderIso G X : Set G) ≤ π.hom.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rw [← fiberOrderIso_ker π]
      exact (fiberOrderIso G).map_rel_iff.2 hπ.1
    have hle₂ : π.hom.ker ≤ Subgroup.normalClosure (fiberOrderIso G X : Set G) := by
      let N : Subgroup G := Subgroup.normalClosure (fiberOrderIso G X : Set G)
      let h : G ⟶ GrpCat.of (G ⧸ N) := GrpCat.ofHom (QuotientGroup.mk' N)
      have hXle : X ≤ grpFormFunctor.ker h := by
        rw [← (fiberOrderIso G).map_rel_iff, fiberOrderIso_ker, GrpCat.hom_ofHom,
          QuotientGroup.ker_mk']
        exact Subgroup.le_normalClosure
      obtain ⟨h', hh', _⟩ := hπ.2 h hXle
      have hker : π.hom.ker ≤ (π ≫ h').hom.ker := by
        intro x hx
        rw [MonoidHom.mem_ker] at hx
        rw [GrpCat.hom_comp, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
          hx, map_one]
      rwa [hh', GrpCat.hom_ofHom, QuotientGroup.ker_mk'] at hker
    exact ⟨hsurj, le_antisymm hle₂ hle₁⟩
  · rintro ⟨hsurj, hker⟩
    refine ⟨?_, fun E h hX ↦ ?_⟩
    · rw [← (fiberOrderIso G).map_rel_iff, fiberOrderIso_ker, hker]
      exact Subgroup.le_normalClosure
    · have hle : π.hom.ker ≤ h.hom.ker := by
        rw [hker]
        refine Subgroup.normalClosure_le_normal ?_
        rw [← fiberOrderIso_ker h]
        exact (fiberOrderIso G).map_rel_iff.2 hX
      let φ : Q →* E := π.hom.liftOfSurjective hsurj ⟨h.hom, hle⟩
      refine ⟨GrpCat.ofHom φ, ?_, fun k hk ↦ ?_⟩
      · apply GrpCat.hom_ext
        rw [GrpCat.hom_comp, GrpCat.hom_ofHom]
        exact π.hom.liftOfRightInverse_comp _ _ ⟨h.hom, hle⟩
      · apply GrpCat.hom_ext
        rw [GrpCat.hom_ofHom]
        have hcomp : k.hom.comp π.hom = h.hom := by
          rw [← GrpCat.hom_comp, hk]
        exact π.hom.eq_liftOfRightInverse _ _ h.hom hle k.hom hcomp

/-- For a normal subgroup `X`, `IsProjAt X π` holds iff `π` is surjective with kernel `X`. -/
theorem isProjAt_grpFormFunctor_iff_of_isNormal {G Q : GrpCat.{u}}
    {X : Fiber grpFormFunctor.{u} G} (hX : grpFormFunctor.IsNormal X) (π : G ⟶ Q) :
    grpFormFunctor.IsProjAt X π ↔
      Function.Surjective π.hom ∧ π.hom.ker = fiberOrderIso G X := by
  have : (fiberOrderIso G X).Normal := (isNormal_grpFormFunctor_iff X).1 hX
  rw [isProjAt_grpFormFunctor_iff, Subgroup.normalClosure_eq_self]

/-- Canonical projection associated to a normal subgroup `N : Subgroup G` given by
`QuotientGroup.mk' N`. -/
theorem isProjAt_grpFormFunctor_mk' (G : GrpCat.{u}) (N : Subgroup G) [N.Normal] :
    grpFormFunctor.IsProjAt ((fiberOrderIso G).symm N) (GrpCat.ofHom (QuotientGroup.mk' N)) := by
  rw [isProjAt_grpFormFunctor_iff_of_isNormal ((isNormal_grpFormFunctor_symm_iff N).2 ‹_›),
    GrpCat.hom_ofHom, OrderIso.apply_symm_apply]
  exact ⟨QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩

/-- A morphism in `GrpCat` is a form projection if and only if it is surjective. -/
theorem isProj_grpFormFunctor_iff {G Q : GrpCat.{u}} (π : G ⟶ Q) :
    grpFormFunctor.IsProj π ↔ Function.Surjective π.hom := by
  rw [isProj_def, isProjAt_grpFormFunctor_iff_of_isNormal (grpFormFunctor.isNormal_ker π),
    fiberOrderIso_ker]
  exact and_iff_left rfl

/-- Axioms (F) and (B): `grpFormFunctor : GrpSubgroupPair.{u} ⥤ GrpCat.{u}` is a noetherian
form. -/
instance instIsNoetherianFormGrpForm : grpFormFunctor.{u}.IsNoetherianForm where
  exists_factorization {G H} f := by
    let Q : GrpCat.{u} := GrpCat.of (G ⧸ f.hom.ker)
    let I : GrpCat.{u} := GrpCat.of f.hom.range
    let π : G ⟶ Q := GrpCat.ofHom (QuotientGroup.mk' f.hom.ker)
    let h : Q ≅ I := (QuotientGroup.quotientKerEquivRange f.hom).toGrpIso
    let ι : I ⟶ H := GrpCat.ofHom f.hom.range.subtype
    refine ⟨Q, I, π, h, ι, ?_, ?_, ?_⟩
    · rw [isProjAt_grpFormFunctor_iff_of_isNormal (grpFormFunctor.isNormal_ker f),
        fiberOrderIso_ker, GrpCat.hom_ofHom]
      exact ⟨QuotientGroup.mk'_surjective f.hom.ker, QuotientGroup.ker_mk' f.hom.ker⟩
    · rw [isEmbedAt_grpFormFunctor_iff, fiberOrderIso_im, GrpCat.hom_ofHom]
      exact ⟨Subtype.coe_injective, f.hom.range.range_subtype⟩
    · apply GrpCat.hom_ext
      ext x
      rfl
  isNormal_sup {G} {X Y} hX hY := by
    have : (fiberOrderIso G X).Normal := (isNormal_grpFormFunctor_iff X).1 hX
    have : (fiberOrderIso G Y).Normal := (isNormal_grpFormFunctor_iff Y).1 hY
    rw [isNormal_grpFormFunctor_iff, fiberOrderIso_sup]
    infer_instance
  isConormal_inf {G} {X Y} _ _ :=
    isConormal_grpFormFunctor (X ⊓ Y)

/-- Relative normality `grpFormFunctor.IsRelNormal X Y` coincides with `Subgroup.IsNormalStep`
(`X ≤ Y ∧ (X.subgroupOf Y).Normal`). -/
theorem isRelNormal_grpFormFunctor_iff {G : GrpCat.{u}}
    (X Y : Fiber grpFormFunctor.{u} G) :
    grpFormFunctor.IsRelNormal X Y ↔
      Subgroup.IsNormalStep (fiberOrderIso G X) (fiberOrderIso G Y) := by
  let H : Subgroup G := fiberOrderIso G X
  let K : Subgroup G := fiberOrderIso G Y
  let D : GrpCat.{u} := GrpCat.of K
  let ι : D ⟶ G := GrpCat.ofHom K.subtype
  have hι : grpFormFunctor.IsEmbedAt Y ι := by
    rw [isEmbedAt_grpFormFunctor_iff, GrpCat.hom_ofHom]
    exact ⟨Subtype.coe_injective, Subgroup.range_subtype K⟩
  constructor
  · intro hrel
    have hle : H ≤ K := (fiberOrderIso G).map_rel_iff.2 hrel.le
    have hnorm : grpFormFunctor.IsNormal (grpFormFunctor.invImage ι X) :=
      hrel.invImage_isNormal grpFormFunctor hι
    rw [isNormal_grpFormFunctor_iff, fiberOrderIso_invImage, GrpCat.hom_ofHom,
      Subgroup.comap_subtype] at hnorm
    exact ⟨hle, hnorm⟩
  · rintro ⟨hle, hnorm⟩
    refine grpFormFunctor.isRelNormal_of_isEmbedAt
      ((fiberOrderIso G).map_rel_iff.1 hle) (isConormal_grpFormFunctor Y) hι ?_
    rwa [isNormal_grpFormFunctor_iff, fiberOrderIso_invImage, GrpCat.hom_ofHom,
      Subgroup.comap_subtype]

/-- Variant of `isRelNormal_grpFormFunctor_iff` for subgroups of `G`. -/
theorem isRelNormal_grpFormFunctor_symm_iff {G : GrpCat.{u}} (H K : Subgroup G) :
    grpFormFunctor.IsRelNormal ((fiberOrderIso G).symm H) ((fiberOrderIso G).symm K) ↔
      Subgroup.IsNormalStep H K := by
  rw [isRelNormal_grpFormFunctor_iff, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

/-- Concrete instantiation of the first half of the Less Restricted Modular Law for subgroups. -/
theorem subgroup_modularLaw_of_isNormalStep_left {G : Type u} [Group G] {A B C S : Subgroup G}
    (hBS : Subgroup.IsNormalStep B S) (hCS : C ≤ S) (hAC : A ≤ C) :
    (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) := by
  have hrel : grpFormFunctor.IsRelNormal ((fiberOrderIso (GrpCat.of G)).symm B)
      ((fiberOrderIso (GrpCat.of G)).symm S) :=
    (isRelNormal_grpFormFunctor_symm_iff (G := GrpCat.of G) B S).2 hBS
  have h1 := grpFormFunctor.lessRestrictedModularLaw_left hrel
    ((fiberOrderIso (GrpCat.of G)).symm.map_rel_iff.2 hCS)
    (isConormal_grpFormFunctor_symm (G := GrpCat.of G) C)
    ((fiberOrderIso (GrpCat.of G)).symm.map_rel_iff.2 hAC)
  have h2 := congrArg (fiberOrderIso (GrpCat.of G)) h1
  rw [fiberOrderIso_inf, fiberOrderIso_sup, fiberOrderIso_sup, fiberOrderIso_inf,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h2
  exact h2

/-- Concrete instantiation of the second half of the Less Restricted Modular Law for subgroups. -/
theorem subgroup_modularLaw_of_isNormalStep_right {G : Type u} [Group G] {A B C S : Subgroup G}
    (hBS : B ≤ S) (hCS : C ≤ S) (hAS : Subgroup.IsNormalStep A S) (hAC : A ≤ C) :
    (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) := by
  have hrel : grpFormFunctor.IsRelNormal ((fiberOrderIso (GrpCat.of G)).symm A)
      ((fiberOrderIso (GrpCat.of G)).symm S) :=
    (isRelNormal_grpFormFunctor_symm_iff (G := GrpCat.of G) A S).2 hAS
  have h1 := grpFormFunctor.lessRestrictedModularLaw_right
    (isConormal_grpFormFunctor_symm (G := GrpCat.of G) B)
    ((fiberOrderIso (GrpCat.of G)).symm.map_rel_iff.2 hBS)
    ((fiberOrderIso (GrpCat.of G)).symm.map_rel_iff.2 hCS)
    hrel
    ((fiberOrderIso (GrpCat.of G)).symm.map_rel_iff.2 hAC)
  have h2 := congrArg (fiberOrderIso (GrpCat.of G)) h1
  rw [fiberOrderIso_inf, fiberOrderIso_sup, fiberOrderIso_sup, fiberOrderIso_inf,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h2
  exact h2

end GaloisModularAndNoetherian

section DualAndWitnesses

open Opposite

/-- By functorial duality, the opposite functor `grpFormFunctor.op` is also a noetherian
form. -/
theorem isNoetherianForm_grpFormFunctor_op : grpFormFunctor.{u}.op.IsNoetherianForm :=
  inferInstance

/-- In the dual form `grpFormFunctor.op`, every subgroup in any fiber `op G` is normal. -/
theorem isNormal_grpFormFunctor_op {G : GrpCat.{u}}
    (X : Fiber grpFormFunctor.{u}.op (op G)) :
    grpFormFunctor.op.IsNormal X := by
  rw [← fiberToOp_fiberOfOp X, isNormal_op_iff]
  exact isConormal_grpFormFunctor (fiberOfOp X)

/-- In the dual form `grpFormFunctor.op`, a subgroup is conormal iff its opposite is normal in
`G`. -/
theorem isConormal_grpFormFunctor_op_iff {G : GrpCat.{u}}
    (X : Fiber grpFormFunctor.{u}.op (op G)) :
    grpFormFunctor.op.IsConormal X ↔ (fiberOrderIso G (fiberOfOp X)).Normal := by
  rw [← fiberToOp_fiberOfOp X, isConormal_op_iff, fiberToOp_fiberOfOp,
    isNormal_grpFormFunctor_iff]

/-- The order-`2` reflection subgroup `⟨sr 0⟩` viewed in the fiber over `DihedralGroup 4`. -/
@[expose]
def dihedralFourReflFiber : Fiber grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) :=
  (fiberOrderIso (GrpCat.of (DihedralGroup 4))).symm Subgroup.dihedralFourReflSubgroup

/-- The order-`4` Klein four-subgroup `⟨r 2, sr 0⟩` viewed in the fiber over
`DihedralGroup 4`. -/
@[expose]
def dihedralFourKleinFiber : Fiber grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) :=
  (fiberOrderIso (GrpCat.of (DihedralGroup 4))).symm Subgroup.dihedralFourKleinSubgroup

/-- Definitional unfolding of `dihedralFourReflFiber`. -/
lemma dihedralFourReflFiber_def :
    dihedralFourReflFiber =
      (fiberOrderIso (GrpCat.of (DihedralGroup 4))).symm Subgroup.dihedralFourReflSubgroup := rfl

/-- Definitional unfolding of `dihedralFourKleinFiber`. -/
lemma dihedralFourKleinFiber_def :
    dihedralFourKleinFiber =
      (fiberOrderIso (GrpCat.of (DihedralGroup 4))).symm Subgroup.dihedralFourKleinSubgroup := rfl

/-- `dihedralFourReflFiber` corresponds to `Subgroup.dihedralFourReflSubgroup`. -/
@[simp]
lemma fiberOrderIso_dihedralFourReflFiber :
    fiberOrderIso (GrpCat.of (DihedralGroup 4)) dihedralFourReflFiber =
      Subgroup.dihedralFourReflSubgroup :=
  OrderIso.apply_symm_apply _ _

/-- `dihedralFourKleinFiber` corresponds to `Subgroup.dihedralFourKleinSubgroup`. -/
@[simp]
lemma fiberOrderIso_dihedralFourKleinFiber :
    fiberOrderIso (GrpCat.of (DihedralGroup 4)) dihedralFourKleinFiber =
      Subgroup.dihedralFourKleinSubgroup :=
  OrderIso.apply_symm_apply _ _

/-- `dihedralFourReflFiber` is *not* normal in `grpFormFunctor` over `DihedralGroup 4`. -/
theorem not_isNormal_dihedralFourReflFiber :
    ¬ grpFormFunctor.IsNormal dihedralFourReflFiber := by
  rw [isNormal_grpFormFunctor_iff, fiberOrderIso_dihedralFourReflFiber]
  exact Subgroup.not_normal_dihedralFourReflSubgroup

/-- `dihedralFourKleinFiber` is normal in `grpFormFunctor` over `DihedralGroup 4`. -/
theorem isNormal_dihedralFourKleinFiber :
    grpFormFunctor.IsNormal dihedralFourKleinFiber := by
  rw [isNormal_grpFormFunctor_iff, fiberOrderIso_dihedralFourKleinFiber]
  exact Subgroup.instNormalDihedralFourKleinSubgroup

/-- `dihedralFourReflFiber` is relatively normal inside `dihedralFourKleinFiber`. -/
theorem isRelNormal_dihedralFourRefl_klein :
    grpFormFunctor.IsRelNormal dihedralFourReflFiber dihedralFourKleinFiber := by
  rw [isRelNormal_grpFormFunctor_iff, fiberOrderIso_dihedralFourReflFiber,
    fiberOrderIso_dihedralFourKleinFiber]
  exact Subgroup.isNormalStep_dihedralFourRefl_klein

/-- Even though `dihedralFourReflFiber` is not form-normal, it is conormal. -/
theorem isConormal_dihedralFourReflFiber :
    grpFormFunctor.IsConormal dihedralFourReflFiber :=
  isConormal_grpFormFunctor _

/-- In the dual form `grpFormFunctor.op`, `fiberToOp dihedralFourReflFiber` is normal but not
conormal, witnessing asymmetry of the dual form. -/
theorem isNormal_and_not_isConormal_op_dihedralFourReflFiber :
    grpFormFunctor.op.IsNormal (fiberToOp dihedralFourReflFiber) ∧
      ¬ grpFormFunctor.op.IsConormal (fiberToOp dihedralFourReflFiber) := by
  refine ⟨isNormal_grpFormFunctor_op _, ?_⟩
  rw [isConormal_grpFormFunctor_op_iff, fiberOfOp_fiberToOp, fiberOrderIso_dihedralFourReflFiber]
  exact Subgroup.not_normal_dihedralFourReflSubgroup

/-- Non-degeneracy of the chain `⊥ < ⟨sr 0⟩ < ⟨r 2, sr 0⟩ < ⊤` in the fiber over
`DihedralGroup 4`. -/
theorem dihedralFour_strict_chain :
    (⊥ : Fiber grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4))) < dihedralFourReflFiber ∧
      dihedralFourReflFiber < dihedralFourKleinFiber ∧
      dihedralFourKleinFiber < (⊤ : Fiber grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← (fiberOrderIso _).lt_iff_lt, fiberOrderIso_bot, fiberOrderIso_dihedralFourReflFiber]
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hmem : DihedralGroup.sr 0 ∈ Subgroup.dihedralFourReflSubgroup :=
      Subgroup.mem_dihedralFourReflSubgroup_iff.mpr (Or.inr rfl)
    rw [← h, Subgroup.mem_bot] at hmem
    cases hmem
  · rw [← (fiberOrderIso _).lt_iff_lt, fiberOrderIso_dihedralFourReflFiber,
      fiberOrderIso_dihedralFourKleinFiber]
    refine lt_of_le_of_ne Subgroup.isNormalStep_dihedralFourRefl_klein.le fun h ↦ ?_
    have hmem : DihedralGroup.r 2 ∈ Subgroup.dihedralFourKleinSubgroup :=
      Subgroup.mem_dihedralFourKleinSubgroup_iff.mpr (Or.inr (Or.inl rfl))
    rw [← h, Subgroup.mem_dihedralFourReflSubgroup_iff] at hmem
    revert hmem
    decide
  · rw [← (fiberOrderIso _).lt_iff_lt, fiberOrderIso_dihedralFourKleinFiber, fiberOrderIso_top]
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hmem : DihedralGroup.r 1 ∈ (⊤ : Subgroup (DihedralGroup 4)) := Subgroup.mem_top _
    rw [← h, Subgroup.mem_dihedralFourKleinSubgroup_iff] at hmem
    revert hmem
    decide

/-- The fiber lattice `Fiber grpFormFunctor (GrpCat.of (DihedralGroup 4))` is genuinely
non-modular: taking `X = ⟨sr 0⟩ ≤ Z = ⟨r 2, sr 0⟩` and `Y = ⟨sr 1⟩` gives
`(X ⊔ Y) ⊓ Z ≠ X ⊔ (Y ⊓ Z)`. -/
theorem dihedralFour_fiber_nonmodular :
    ∃ X Y Z : Fiber grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)),
      X ≤ Z ∧ (X ⊔ Y) ⊓ Z ≠ X ⊔ (Y ⊓ Z) := by
  let Y₀ : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.sr 1)
  let Y : Fiber grpFormFunctor.{0} (GrpCat.of (DihedralGroup 4)) :=
    (fiberOrderIso (GrpCat.of (DihedralGroup 4))).symm Y₀
  refine ⟨dihedralFourReflFiber, Y, dihedralFourKleinFiber,
    isRelNormal_dihedralFourRefl_klein.le, fun heq ↦ ?_⟩
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ Subgroup.dihedralFourReflSubgroup :=
    Subgroup.mem_dihedralFourReflSubgroup_iff.mpr (Or.inr rfl)
  have hsr1 : DihedralGroup.sr (1 : ZMod 4) ∈ Y₀ :=
    Subgroup.mem_zpowers (DihedralGroup.sr 1)
  have hprod_eq : DihedralGroup.sr (1 : ZMod 4) *
      (DihedralGroup.sr 0 * DihedralGroup.sr 1) = DihedralGroup.sr (2 : ZMod 4) := by decide
  have hsr2_sup : DihedralGroup.sr (2 : ZMod 4) ∈ Subgroup.dihedralFourReflSubgroup ⊔ Y₀ := by
    rw [← hprod_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hsr1)
      (Subgroup.mul_mem _ (Subgroup.mem_sup_left hsr0) (Subgroup.mem_sup_right hsr1))
  have hsr2_klein : DihedralGroup.sr (2 : ZMod 4) ∈ Subgroup.dihedralFourKleinSubgroup :=
    Subgroup.mem_dihedralFourKleinSubgroup_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hYinf : Y₀ ⊓ Subgroup.dihedralFourKleinSubgroup = ⊥ := by
    let S₁ : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = DihedralGroup.sr 1}
        one_mem' := Or.inl rfl
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> decide
        inv_mem' := by rintro a (rfl | rfl) <;> decide }
    have hYle : Y₀ ≤ S₁ := Subgroup.zpowers_le.mpr (Or.inr rfl)
    rw [Subgroup.eq_bot_iff_forall]
    intro x ⟨hxY, hxV⟩
    rcases hYle hxY with rfl | rfl
    · rfl
    · have hxV' : DihedralGroup.sr 1 ∈ Subgroup.dihedralFourKleinSubgroup := hxV
      rw [Subgroup.mem_dihedralFourKleinSubgroup_iff] at hxV'
      revert hxV'
      decide
  have heq' := congrArg (fiberOrderIso (GrpCat.of (DihedralGroup 4))) heq
  dsimp only [Y] at heq'
  rw [fiberOrderIso_inf, fiberOrderIso_sup, fiberOrderIso_sup, fiberOrderIso_inf,
    fiberOrderIso_dihedralFourReflFiber, fiberOrderIso_dihedralFourKleinFiber,
    OrderIso.apply_symm_apply, hYinf, sup_bot_eq] at heq'
  have hsr2_lhs : DihedralGroup.sr (2 : ZMod 4) ∈
      (Subgroup.dihedralFourReflSubgroup ⊔ Y₀) ⊓ Subgroup.dihedralFourKleinSubgroup :=
    ⟨hsr2_sup, hsr2_klein⟩
  rw [heq', Subgroup.mem_dihedralFourReflSubgroup_iff] at hsr2_lhs
  revert hsr2_lhs
  decide

end DualAndWitnesses

end CategoryTheory.NoetherianForm
