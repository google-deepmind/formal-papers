module

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Order.Category.BoolAlg
public import Mathlib.Topology.Category.Profinite.Basic

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Categorical Stone Duality Between Boolean Algebras and Profinite Spaces

This module lifts point-set and algebraic Stone duality from
`PaperLib.Order.BooleanAlgebra.StoneDuality` to the categorical duality equivalence
`BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` between the opposite of the category of Boolean algebras and the
category of profinite (compact Hausdorff totally disconnected) topological spaces. As immediate
categorical consequences of the completeness and cocompleteness of `Profinite.{u}`, we obtain
unconditional completeness (`CategoryTheory.Limits.HasLimits BoolAlg.{u}`) and cocompleteness
(`CategoryTheory.Limits.HasColimits BoolAlg.{u}`) of `BoolAlg.{u}`, accompanied by concrete
nontrivial object witnesses.

## Main declarations

- `BoolAlg.stoneSpecFunctor`: contravariant Stone spectrum functor
  `BoolAlg.{u}ᵒᵖ ⥤ Profinite.{u}` sending `B ↦ Profinite.of (StoneSpectrum B.unop)` and
  `f ↦ CompHausLike.ofHom _ (StoneSpectrum.comap f.unop.hom)`.
- `Profinite.clopensFunctor`: contravariant clopen Boolean algebra functor
  `Profinite.{u} ⥤ BoolAlg.{u}ᵒᵖ` sending
  `X ↦ Opposite.op (BoolAlg.of (TopologicalSpace.Clopens X))` and
  `g ↦ (BoolAlg.ofHom (TopologicalSpace.Clopens.comapHom g.hom.hom)).op`.
- `BoolAlg.stoneDualityUnitIso`: unit natural isomorphism
  `𝟭 BoolAlg.{u}ᵒᵖ ≅ BoolAlg.stoneSpecFunctor.{u} ⋙ Profinite.clopensFunctor.{u}` induced
  pointwise by `(BoolAlg.Iso.mk (StoneSpectrum.clopensOrderIso B.unop)).symm.op`.
- `BoolAlg.stoneDualityCounitIso`: counit natural isomorphism
  `Profinite.clopensFunctor.{u} ⋙ BoolAlg.stoneSpecFunctor.{u} ≅ 𝟭 Profinite.{u}` induced
  pointwise by `(CompHausLike.isoOfHomeo (StoneSpectrum.evalHomeomorph X)).symm`.
- `BoolAlg.stoneDualityEquivalence`: the categorical Stone duality equivalence
  `BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` satisfying the triangle identity strictly on
  `BoolAlg.stoneDualityUnitIso` and `BoolAlg.stoneDualityCounitIso`.
- `BoolAlg.instIsEquivalenceStoneSpecFunctor`, `Profinite.instIsEquivalenceClopensFunctor`:
  equivalence-functor instances for both directions of Stone duality.
- `BoolAlg.instHasLimits`, `BoolAlg.instHasColimits`: unconditional completeness and cocompleteness
  of `BoolAlg.{u}` transported from `Profinite.hasColimits` and `Profinite.hasLimits`.
- `BoolAlg.stoneDualityUnitIso_twoElem_nontrivial`,
  `BoolAlg.stoneDualityCounitIso_uliftBool_nontrivial`: concrete nontrivial object witnesses on
  `BoolAlg.of (PUnit.{u + 1} → Bool)` and `Profinite.of (ULift.{u} Bool)`.

## References

* Richard Garner, Alyssa Renata, Nicolas Wu, *Stone Duality for Monads*, arXiv:2603.25710 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Opposite

universe u

/-! ### Contravariant Stone duality functors -/

section Functors

namespace BoolAlg

/-- The contravariant Stone spectrum functor `BoolAlg.{u}ᵒᵖ ⥤ Profinite.{u}` sending a Boolean
algebra `B` to its profinite Stone space `StoneSpectrum B.unop` and a morphism `f` to its
continuous spectral pullback `StoneSpectrum.comap f.unop.hom`. -/
def stoneSpecFunctor : BoolAlg.{u}ᵒᵖ ⥤ Profinite.{u} where
  obj B := Profinite.of (StoneSpectrum B.unop)
  map f := CompHausLike.ofHom _ (StoneSpectrum.comap f.unop.hom)
  map_id B := by
    change CompHausLike.ofHom _ (StoneSpectrum.comap (BoundedLatticeHom.id B.unop)) =
      𝟙 (Profinite.of (StoneSpectrum B.unop))
    rw [StoneSpectrum.comap_id]
    rfl
  map_comp f g := by
    change CompHausLike.ofHom _ (StoneSpectrum.comap (f.unop.hom.comp g.unop.hom)) =
      CompHausLike.ofHom _ (StoneSpectrum.comap f.unop.hom) ≫
        CompHausLike.ofHom _ (StoneSpectrum.comap g.unop.hom)
    rw [StoneSpectrum.comap_comp]
    rfl

@[simp, grind =] lemma stoneSpecFunctor_obj (B : BoolAlg.{u}ᵒᵖ) :
    stoneSpecFunctor.obj B = Profinite.of (StoneSpectrum B.unop) := rfl

@[simp, grind =] lemma stoneSpecFunctor_map {A B : BoolAlg.{u}ᵒᵖ} (f : A ⟶ B) :
    stoneSpecFunctor.map f = CompHausLike.ofHom _ (StoneSpectrum.comap f.unop.hom) := rfl

/-- Pointwise evaluation of `BoolAlg.stoneSpecFunctor` on a morphism. -/
lemma stoneSpecFunctor_map_apply {A B : BoolAlg.{u}ᵒᵖ} (f : A ⟶ B) (U : StoneSpectrum A.unop) :
    stoneSpecFunctor.map f U = StoneSpectrum.comap f.unop.hom U := rfl

end BoolAlg

namespace Profinite

/-- The contravariant clopen Boolean algebra functor `Profinite.{u} ⥤ BoolAlg.{u}ᵒᵖ` sending a
profinite space `X` to the opposite of its Boolean algebra of clopen subsets
`TopologicalSpace.Clopens X` and a continuous map `g` to the opposite of its clopen pullback
`TopologicalSpace.Clopens.comapHom g.hom.hom`. -/
def clopensFunctor : Profinite.{u} ⥤ BoolAlg.{u}ᵒᵖ where
  obj X := Opposite.op (BoolAlg.of (TopologicalSpace.Clopens X))
  map g := (BoolAlg.ofHom (TopologicalSpace.Clopens.comapHom g.hom.hom)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    change BoolAlg.ofHom (TopologicalSpace.Clopens.comapHom (ContinuousMap.id X)) =
      𝟙 (BoolAlg.of (TopologicalSpace.Clopens X))
    rw [TopologicalSpace.Clopens.comapHom_id]
    rfl
  map_comp g h := by
    apply Quiver.Hom.unop_inj
    change BoolAlg.ofHom (TopologicalSpace.Clopens.comapHom (h.hom.hom.comp g.hom.hom)) =
      BoolAlg.ofHom (TopologicalSpace.Clopens.comapHom h.hom.hom) ≫
        BoolAlg.ofHom (TopologicalSpace.Clopens.comapHom g.hom.hom)
    rw [TopologicalSpace.Clopens.comapHom_comp]
    rfl

@[simp, grind =] lemma clopensFunctor_obj (X : Profinite.{u}) :
    clopensFunctor.obj X = Opposite.op (BoolAlg.of (TopologicalSpace.Clopens X)) := rfl

@[simp, grind =] lemma clopensFunctor_map {X Y : Profinite.{u}} (g : X ⟶ Y) :
    clopensFunctor.map g =
      (BoolAlg.ofHom (TopologicalSpace.Clopens.comapHom g.hom.hom)).op := rfl

/-- Pointwise evaluation of `Profinite.clopensFunctor` on a morphism. -/
lemma clopensFunctor_map_unop_apply {X Y : Profinite.{u}} (g : X ⟶ Y)
    (V : TopologicalSpace.Clopens Y) :
    (clopensFunctor.map g).unop V = TopologicalSpace.Clopens.comap g.hom.hom V := rfl

end Profinite

end Functors

/-! ### Unit and counit natural isomorphisms and categorical Stone duality -/

section CategoricalDuality

namespace BoolAlg

/-- The unit natural isomorphism
`𝟭 BoolAlg.{u}ᵒᵖ ≅ BoolAlg.stoneSpecFunctor.{u} ⋙ Profinite.clopensFunctor.{u}` whose component at
`B : BoolAlg.{u}ᵒᵖ` is `(BoolAlg.Iso.mk (StoneSpectrum.clopensOrderIso B.unop)).symm.op`. -/
noncomputable def stoneDualityUnitIso :
    𝟭 BoolAlg.{u}ᵒᵖ ≅ BoolAlg.stoneSpecFunctor.{u} ⋙ Profinite.clopensFunctor.{u} :=
  NatIso.ofComponents
    (fun B ↦ (BoolAlg.Iso.mk (StoneSpectrum.clopensOrderIso B.unop)).symm.op)
    (fun {A B} f ↦ by
      apply Quiver.Hom.unop_inj
      ext K
      let K' : TopologicalSpace.Clopens (StoneSpectrum B.unop) := K
      apply (StoneSpectrum.clopensOrderIso A.unop).injective
      change StoneSpectrum.clopensOrderIso A.unop
          (f.unop ((StoneSpectrum.clopensOrderIso B.unop).symm K')) =
        StoneSpectrum.clopensOrderIso A.unop
          ((StoneSpectrum.clopensOrderIso A.unop).symm
            (TopologicalSpace.Clopens.comap (StoneSpectrum.comap f.unop.hom) K'))
      rw [OrderIso.apply_symm_apply, ← StoneSpectrum.clopens_comap_comap_clopensOrderIso,
        OrderIso.apply_symm_apply])

/-- Definitional component formula for `BoolAlg.stoneDualityUnitIso`. -/
lemma stoneDualityUnitIso_app_def (B : BoolAlg.{u}ᵒᵖ) :
    stoneDualityUnitIso.app B =
      (BoolAlg.Iso.mk (StoneSpectrum.clopensOrderIso B.unop)).symm.op := rfl

@[simp, grind =] lemma stoneDualityUnitIso_hom_app (B : BoolAlg.{u}ᵒᵖ) :
    stoneDualityUnitIso.hom.app B =
      (BoolAlg.ofHom (StoneSpectrum.clopensOrderIso B.unop).symm.toBoundedLatticeHom).op := rfl

@[simp, grind =] lemma stoneDualityUnitIso_inv_app (B : BoolAlg.{u}ᵒᵖ) :
    stoneDualityUnitIso.inv.app B =
      (BoolAlg.ofHom (StoneSpectrum.clopensOrderIso B.unop).toBoundedLatticeHom).op := rfl

/-- Pointwise evaluation of `(BoolAlg.stoneDualityUnitIso.hom.app B).unop`. -/
lemma stoneDualityUnitIso_hom_app_unop_apply (B : BoolAlg.{u}ᵒᵖ)
    (K : TopologicalSpace.Clopens (StoneSpectrum B.unop)) :
    (stoneDualityUnitIso.hom.app B).unop K = (StoneSpectrum.clopensOrderIso B.unop).symm K := rfl

/-- Pointwise evaluation of `(BoolAlg.stoneDualityUnitIso.inv.app B).unop`. -/
lemma stoneDualityUnitIso_inv_app_unop_apply (B : BoolAlg.{u}ᵒᵖ) (a : B.unop) :
    (stoneDualityUnitIso.inv.app B).unop a = StoneSpectrum.basicClopen a := rfl

/-- The counit natural isomorphism
`Profinite.clopensFunctor.{u} ⋙ BoolAlg.stoneSpecFunctor.{u} ≅ 𝟭 Profinite.{u}` whose component at
`X : Profinite.{u}` is `(CompHausLike.isoOfHomeo (StoneSpectrum.evalHomeomorph X)).symm`. -/
noncomputable def stoneDualityCounitIso :
    Profinite.clopensFunctor.{u} ⋙ BoolAlg.stoneSpecFunctor.{u} ≅ 𝟭 Profinite.{u} :=
  NatIso.ofComponents
    (fun X ↦ (CompHausLike.isoOfHomeo (StoneSpectrum.evalHomeomorph X)).symm)
    (fun {X Y} g ↦ by
      ext U
      let U' : StoneSpectrum (TopologicalSpace.Clopens X) := U
      apply (StoneSpectrum.evalHomeomorph Y).injective
      change StoneSpectrum.evalHomeomorph Y
          ((StoneSpectrum.evalHomeomorph Y).symm
            (StoneSpectrum.comap (TopologicalSpace.Clopens.comapHom g.hom.hom) U')) =
        StoneSpectrum.evalHomeomorph Y (g ((StoneSpectrum.evalHomeomorph X).symm U'))
      rw [Homeomorph.apply_symm_apply]
      apply SetLike.ext
      intro V
      change TopologicalSpace.Clopens.comap g.hom.hom V ∈ U' ↔
        g ((StoneSpectrum.evalHomeomorph X).symm U') ∈ V
      have hmem :
          TopologicalSpace.Clopens.comap g.hom.hom V ∈
              StoneSpectrum.evalPoint X ((StoneSpectrum.evalHomeomorph X).symm U') ↔
            g ((StoneSpectrum.evalHomeomorph X).symm U') ∈ V :=
        TopologicalSpace.Clopens.mem_comap
      rwa [StoneSpectrum.evalPoint_evalHomeomorph_symm] at hmem)

/-- Definitional component formula for `BoolAlg.stoneDualityCounitIso`. -/
lemma stoneDualityCounitIso_app_def (X : Profinite.{u}) :
    stoneDualityCounitIso.app X =
      (CompHausLike.isoOfHomeo (StoneSpectrum.evalHomeomorph X)).symm := rfl

@[simp, grind =] lemma stoneDualityCounitIso_hom_app (X : Profinite.{u}) :
    stoneDualityCounitIso.hom.app X =
      (CompHausLike.isoOfHomeo (StoneSpectrum.evalHomeomorph X)).inv := rfl

@[simp, grind =] lemma stoneDualityCounitIso_inv_app (X : Profinite.{u}) :
    stoneDualityCounitIso.inv.app X =
      (CompHausLike.isoOfHomeo (StoneSpectrum.evalHomeomorph X)).hom := rfl

/-- Pointwise evaluation of `BoolAlg.stoneDualityCounitIso.hom.app X`. -/
lemma stoneDualityCounitIso_hom_app_apply (X : Profinite.{u})
    (U : StoneSpectrum (TopologicalSpace.Clopens X)) :
    stoneDualityCounitIso.hom.app X U = (StoneSpectrum.evalHomeomorph X).symm U := rfl

/-- Pointwise evaluation of `BoolAlg.stoneDualityCounitIso.inv.app X`. -/
lemma stoneDualityCounitIso_inv_app_apply (X : Profinite.{u}) (x : X) :
    stoneDualityCounitIso.inv.app X x = StoneSpectrum.evalPoint X x := rfl

/-- **Categorical Stone Duality**: the opposite of the category of Boolean algebras is equivalent
to the category of profinite spaces via `BoolAlg.stoneSpecFunctor` and `Profinite.clopensFunctor`,
with unit `BoolAlg.stoneDualityUnitIso` and counit `BoolAlg.stoneDualityCounitIso`. -/
noncomputable def stoneDualityEquivalence : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u} where
  functor := BoolAlg.stoneSpecFunctor.{u}
  inverse := Profinite.clopensFunctor.{u}
  unitIso := BoolAlg.stoneDualityUnitIso.{u}
  counitIso := BoolAlg.stoneDualityCounitIso.{u}
  functor_unitIso_comp B := by
    ext U
    let U' : StoneSpectrum B.unop := U
    apply (StoneSpectrum.evalHomeomorph (StoneSpectrum B.unop)).injective
    change StoneSpectrum.evalHomeomorph (StoneSpectrum B.unop)
        ((StoneSpectrum.evalHomeomorph (StoneSpectrum B.unop)).symm
          (StoneSpectrum.comap
            (StoneSpectrum.clopensOrderIso B.unop).symm.toBoundedLatticeHom U')) =
      StoneSpectrum.evalHomeomorph (StoneSpectrum B.unop) U'
    rw [Homeomorph.apply_symm_apply]
    apply SetLike.ext
    intro K
    exact StoneSpectrum.mem_clopensOrderIso_symm_iff

@[simp, grind =] lemma stoneDualityEquivalence_functor :
    stoneDualityEquivalence.{u}.functor = BoolAlg.stoneSpecFunctor.{u} := rfl

@[simp, grind =] lemma stoneDualityEquivalence_inverse :
    stoneDualityEquivalence.{u}.inverse = Profinite.clopensFunctor.{u} := rfl

@[simp, grind =] lemma stoneDualityEquivalence_unitIso :
    stoneDualityEquivalence.{u}.unitIso = BoolAlg.stoneDualityUnitIso.{u} := rfl

@[simp, grind =] lemma stoneDualityEquivalence_counitIso :
    stoneDualityEquivalence.{u}.counitIso = BoolAlg.stoneDualityCounitIso.{u} := rfl

/-- `BoolAlg.stoneSpecFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceStoneSpecFunctor :
    BoolAlg.stoneSpecFunctor.{u}.IsEquivalence :=
  stoneDualityEquivalence.{u}.isEquivalence_functor

end BoolAlg

namespace Profinite

/-- `Profinite.clopensFunctor` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceClopensFunctor :
    Profinite.clopensFunctor.{u}.IsEquivalence :=
  BoolAlg.stoneDualityEquivalence.{u}.isEquivalence_inverse

end Profinite

end CategoricalDuality

/-! ### Completeness and cocompleteness of `BoolAlg` -/

section LimitsAndColimits

namespace BoolAlg

/-- The category `BoolAlg.{u}` of Boolean algebras is complete: small limits in `BoolAlg.{u}`
exist by transporting small colimits in `Profinite.{u}` across `BoolAlg.stoneDualityEquivalence`
and dualizing via `CategoryTheory.Limits.hasLimits_of_hasColimits_op`. -/
instance instHasLimits : CategoryTheory.Limits.HasLimits BoolAlg.{u} := by
  have : CategoryTheory.Limits.HasColimits BoolAlg.{u}ᵒᵖ :=
    CategoryTheory.Adjunction.has_colimits_of_equivalence BoolAlg.stoneSpecFunctor.{u}
  exact CategoryTheory.Limits.hasLimits_of_hasColimits_op

/-- The category `BoolAlg.{u}` of Boolean algebras is cocomplete: small colimits in `BoolAlg.{u}`
exist by transporting small limits in `Profinite.{u}` across `BoolAlg.stoneDualityEquivalence`
and dualizing via `CategoryTheory.Limits.hasColimits_of_hasLimits_op`. -/
instance instHasColimits : CategoryTheory.Limits.HasColimits BoolAlg.{u} := by
  have : CategoryTheory.Limits.HasLimits BoolAlg.{u}ᵒᵖ :=
    CategoryTheory.Adjunction.has_limits_of_equivalence BoolAlg.stoneSpecFunctor.{u}
  exact CategoryTheory.Limits.hasColimits_of_hasLimits_op

end BoolAlg

end LimitsAndColimits

/-! ### Nontrivial concrete witnesses -/

section Witnesses

namespace BoolAlg

/-- Concrete nontrivial algebraic witness: on the two-element Boolean algebra
`B = BoolAlg.of (PUnit.{u + 1} → Bool)`, `B` is nontrivial and the unit isomorphism
`BoolAlg.stoneDualityUnitIso` sends `⊥` and `⊤` to distinct clopen sets of `StoneSpectrum B` with
inverse round-trip on every element. -/
theorem stoneDualityUnitIso_twoElem_nontrivial :
    let B : BoolAlg.{u} := BoolAlg.of (PUnit.{u + 1} → Bool)
    Nontrivial B ∧
      (stoneDualityUnitIso.inv.app (Opposite.op B)).unop (⊥ : B) ≠
        (stoneDualityUnitIso.inv.app (Opposite.op B)).unop (⊤ : B) ∧
      ∀ a : B,
        (stoneDualityUnitIso.hom.app (Opposite.op B)).unop
          ((stoneDualityUnitIso.inv.app (Opposite.op B)).unop a) = a := by
  intro B
  refine ⟨⟨⟨(⊥ : B), (⊤ : B), fun h ↦ Bool.false_ne_true (congrFun h PUnit.unit)⟩⟩,
    ?_, fun a ↦ ?_⟩
  · intro h
    rw [stoneDualityUnitIso_inv_app_unop_apply, stoneDualityUnitIso_inv_app_unop_apply] at h
    exact Bool.false_ne_true (congrFun (StoneSpectrum.basicClopen_injective h) PUnit.unit)
  · rw [stoneDualityUnitIso_inv_app_unop_apply, stoneDualityUnitIso_hom_app_unop_apply]
    exact (StoneSpectrum.clopensOrderIso B).symm_apply_apply a

/-- Concrete nontrivial spatial witness: on the two-point discrete profinite space
`X = Profinite.of (ULift.{u} Bool)`, `X` is nontrivial and the counit isomorphism
`BoolAlg.stoneDualityCounitIso` separates `ULift.up false` and `ULift.up true` with inverse
round-trip on every point. -/
theorem stoneDualityCounitIso_uliftBool_nontrivial :
    let X : Profinite.{u} := Profinite.of (ULift.{u} Bool)
    Nontrivial X ∧
      stoneDualityCounitIso.inv.app X (ULift.up false) ≠
        stoneDualityCounitIso.inv.app X (ULift.up true) ∧
      ∀ x : X,
        stoneDualityCounitIso.hom.app X (stoneDualityCounitIso.inv.app X x) = x := by
  intro X
  refine ⟨⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (congrArg ULift.down h)⟩⟩,
    ?_, fun x ↦ ?_⟩
  · intro h
    rw [stoneDualityCounitIso_inv_app_apply, stoneDualityCounitIso_inv_app_apply] at h
    exact Bool.false_ne_true (congrArg ULift.down (StoneSpectrum.evalPoint_injective h))
  · rw [stoneDualityCounitIso_inv_app_apply, stoneDualityCounitIso_hom_app_apply]
    exact StoneSpectrum.evalHomeomorph_symm_evalPoint x

end BoolAlg

end Witnesses
