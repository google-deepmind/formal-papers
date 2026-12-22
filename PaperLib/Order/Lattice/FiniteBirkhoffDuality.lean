/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Order.Category.FinBddDistLat

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Order.Preorder.Finite
import PaperLib.Order.Lattice.AntichainBirkhoff

/-!
# Finite Birkhoff Duality and Continuity of the Underlying-Poset Forgetful Functor

This module establishes finite completeness of the categories `FinPartOrd` (finite posets and
monotone maps) and `FinBddDistLat` (finite bounded distributive lattices and bounded lattice
homomorphisms), constructs the functorial Birkhoff–Wraith duality equivalence
`FinPartOrdᵒᵖ ≌ FinBddDistLat` via hom-posets and lattice homomorphisms into `Bool`, proves that
the contravariant `FinPartOrd`-valued dualizing functor `P ↦ (P →o Bool)` is right adjoint to its
opposite, and deduces preservation of all limits (and in particular finite limits) by the
forgetful inclusion `forget₂ FinBddDistLat FinPartOrd`, together with sharpness counterexamples for
colimits. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Order.birkhoffDualFunctor`, `Order.birkhoffDualInverse`, `Order.birkhoffDualityEquiv`:
  functorial Birkhoff–Wraith duality `FinPartOrd.{u}ᵒᵖ ≌ FinBddDistLat.{u}` sending `P` to
  `(P →o Bool)` and `L` to `BoundedLatticeHom L Bool`.
- `Order.birkhoffDualObjOrderIso`, `Order.birkhoffDualInverseObjEquiv`: explicit order-isomorphism
  and bijection interfaces exposing the underlying carriers of `birkhoffDualFunctor.obj` and
  `birkhoffDualInverse.obj`.
- `Order.finPartOrdHomBool`, `Order.finPartOrdHomBoolObjOrderIso`,
  `Order.finPartOrdHomBoolAdjunction`: the contravariant internal-hom functor `P ↦ (P →o Bool)` on
  `FinPartOrd.{u}`, its carrier order isomorphism, and its self-adjunction
  `finPartOrdHomBool.rightOp ⊣ finPartOrdHomBool`.
- `Order.birkhoffDualCompForgetIso`: natural isomorphism identifying
  `birkhoffDualFunctor ⋙ forget₂ FinBddDistLat FinPartOrd` with `finPartOrdHomBool`.

## Main results

- `Order.hasFiniteLimits_finPartOrd`, `Order.hasLimitsOfShape_finPartOrd`: finite completeness of
  `FinPartOrd.{u}` via compatible sections.
- `Order.hasFiniteLimits_finBddDistLat`, `Order.hasLimitsOfShape_finBddDistLat`: finite
  completeness of `FinBddDistLat.{u}` via compatible sections.
- `Order.preservesLimitsOfSize_forget₂_finBddDistLat_finPartOrd`,
  `Order.preservesFiniteLimits_forget₂_finBddDistLat_finPartOrd`: continuity of
  `forget₂ FinBddDistLat.{u} FinPartOrd.{u}` derived via Birkhoff duality and the right-adjoint
  dualizing functor.
- `Order.birkhoffDual_empty_iso_punit`,
  `Order.not_preservesInitial_forget₂_finBddDistLat_finPartOrd`,
  `Order.not_preservesBinaryCoproducts_forget₂_finBddDistLat_finPartOrd`: empty-poset base case and
  counterexamples showing that `forget₂ FinBddDistLat FinPartOrd` does not preserve initial objects
  or binary coproducts.

## References

- Garrett Birkhoff, *Rings of sets*, Duke Mathematical Journal 3 (1937), 443–454,
  `doi:10.1215/s0012-7094-37-00334-x`
- Garrett Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications 25,
  1940
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ISBN `0-521-78451-4`, `doi:10.1017/cbo9780511809088`
- Emily Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN `048680903X`
* Chiara Sarti, Jamie Vicary, *Posetal Diagrams for Logically-Structured Semistrict Higher
  Categories*, arXiv:2305.11637 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace Order

universe u

section FiniteLimits

private structure CompatibleSection {J : Type} [Category J] (Obj : J → Type u)
    (act : ∀ {j₁ j₂ : J}, (j₁ ⟶ j₂) → Obj j₁ → Obj j₂) : Type u where
  val : ∀ j : J, Obj j
  compat : ∀ {j₁ j₂ : J} (f : j₁ ⟶ j₂), act f (val j₁) = val j₂

private lemma compatibleSection_ext {J : Type} [Category J] {Obj : J → Type u}
    {act : ∀ {j₁ j₂ : J}, (j₁ ⟶ j₂) → Obj j₁ → Obj j₂}
    {x y : CompatibleSection Obj act} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [CompatibleSection.mk.injEq]; exact h

private noncomputable def finPartOrdLimitCone {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ FinPartOrd.{u}) : LimitCone F := by
  classical
  let S := CompatibleSection (fun j ↦ (F.obj j : Type u)) (fun f x ↦ F.map f x)
  let _ : PartialOrder S :=
    PartialOrder.lift CompatibleSection.val (fun _ _ h ↦ compatibleSection_ext h)
  let _ : Fintype S :=
    Fintype.ofInjective CompatibleSection.val (fun _ _ h ↦ compatibleSection_ext h)
  exact
    { cone :=
        { pt := FinPartOrd.of S
          π :=
            { app := fun j ↦ FinPartOrd.ofHom
                ⟨fun x ↦ x.val j, fun _ _ h ↦ h j⟩
              naturality := fun {j₁ j₂} f ↦ by
                apply FinPartOrd.hom_ext
                ext x
                exact (x.compat f).symm } }
      isLimit :=
        { lift := fun s ↦ FinPartOrd.ofHom
            ⟨fun a ↦ ⟨fun j ↦ s.π.app j a, fun f ↦ by
              have hw := ConcreteCategory.congr_hom (s.w f) a
              simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                FinPartOrd.comp_apply] using hw⟩,
              fun _ _ h j ↦ (s.π.app j).hom.hom.monotone h⟩
          fac := fun s j ↦ by
            apply FinPartOrd.hom_ext
            ext a
            rfl
          uniq := fun s m hm ↦ by
            apply FinPartOrd.hom_ext
            ext a
            apply compatibleSection_ext
            funext j
            exact ConcreteCategory.congr_hom (hm j) a } }

/-- `FinPartOrd.{u}` admits all finite limits. -/
theorem hasFiniteLimits_finPartOrd : HasFiniteLimits FinPartOrd.{u} where
  out _ _ _ := { has_limit := fun F ↦ { exists_limit := ⟨finPartOrdLimitCone F⟩ } }

/-- `FinPartOrd.{u}` admits limits indexed by any small finite category `J`. -/
theorem hasLimitsOfShape_finPartOrd (J : Type*) [SmallCategory J] [FinCategory J] :
    HasLimitsOfShape J FinPartOrd.{u} :=
  @Limits.hasLimitsOfShape_of_hasFiniteLimits FinPartOrd.{u} _ hasFiniteLimits_finPartOrd J _ _

private noncomputable def finBddDistLatLimitCone {J : Type} [SmallCategory J] [FinCategory J]
    (F : J ⥤ FinBddDistLat.{u}) : LimitCone F := by
  classical
  let S := CompatibleSection (fun j ↦ (F.obj j : Type u)) (fun f x ↦ F.map f x)
  let _ : Max S :=
    ⟨fun x y ↦ ⟨fun j ↦ x.val j ⊔ y.val j, fun f ↦ by
      change (F.map f).hom (x.val _ ⊔ y.val _) = _
      rw [map_sup, x.compat f, y.compat f]⟩⟩
  let _ : Min S :=
    ⟨fun x y ↦ ⟨fun j ↦ x.val j ⊓ y.val j, fun f ↦ by
      change (F.map f).hom (x.val _ ⊓ y.val _) = _
      rw [map_inf, x.compat f, y.compat f]⟩⟩
  let _ : LE S := ⟨fun x y ↦ ∀ j, x.val j ≤ y.val j⟩
  let _ : LT S := ⟨fun x y ↦ x ≤ y ∧ ¬ y ≤ x⟩
  let _ : DistribLattice S := Function.Injective.distribLattice CompatibleSection.val
    (fun _ _ h ↦ compatibleSection_ext h)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let _ : BoundedOrder S :=
    { top := ⟨fun _ ↦ ⊤, fun f ↦ map_top (F.map f).hom⟩
      bot := ⟨fun _ ↦ ⊥, fun f ↦ map_bot (F.map f).hom⟩
      le_top := fun _ _ ↦ le_top
      bot_le := fun _ _ ↦ bot_le }
  let _ : Fintype S :=
    Fintype.ofInjective CompatibleSection.val (fun _ _ h ↦ compatibleSection_ext h)
  exact
    { cone :=
        { pt := FinBddDistLat.of S
          π :=
            { app := fun j ↦ FinBddDistLat.ofHom
                { toFun := fun x ↦ x.val j
                  map_sup' := fun _ _ ↦ rfl
                  map_inf' := fun _ _ ↦ rfl
                  map_top' := rfl
                  map_bot' := rfl }
              naturality := fun {j₁ j₂} f ↦ by
                apply FinBddDistLat.ext
                intro x
                exact (x.compat f).symm } }
      isLimit :=
        { lift := fun s ↦ FinBddDistLat.ofHom
            { toFun := fun a ↦ ⟨fun j ↦ s.π.app j a, fun f ↦ by
                have hw := ConcreteCategory.congr_hom (s.w f) a
                simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                  FinBddDistLat.comp_apply] using hw⟩
              map_sup' := fun a b ↦ by
                apply compatibleSection_ext
                funext j
                exact (s.π.app j).hom.map_sup' a b
              map_inf' := fun a b ↦ by
                apply compatibleSection_ext
                funext j
                exact (s.π.app j).hom.map_inf' a b
              map_top' := by
                apply compatibleSection_ext
                funext j
                exact (s.π.app j).hom.map_top'
              map_bot' := by
                apply compatibleSection_ext
                funext j
                exact (s.π.app j).hom.map_bot' }
          fac := fun s j ↦ by
            apply FinBddDistLat.ext
            intro a
            rfl
          uniq := fun s m hm ↦ by
            apply FinBddDistLat.ext
            intro a
            apply compatibleSection_ext
            funext j
            exact ConcreteCategory.congr_hom (hm j) a } }

/-- `FinBddDistLat.{u}` admits all finite limits. -/
theorem hasFiniteLimits_finBddDistLat : HasFiniteLimits FinBddDistLat.{u} where
  out _ _ _ := { has_limit := fun F ↦ { exists_limit := ⟨finBddDistLatLimitCone F⟩ } }

/-- `FinBddDistLat.{u}` admits limits indexed by any small finite category `J`. -/
theorem hasLimitsOfShape_finBddDistLat (J : Type*) [SmallCategory J] [FinCategory J] :
    HasLimitsOfShape J FinBddDistLat.{u} :=
  @Limits.hasLimitsOfShape_of_hasFiniteLimits FinBddDistLat.{u} _ hasFiniteLimits_finBddDistLat
    J _ _

end FiniteLimits

section BirkhoffDuality

/-- The contravariant Birkhoff dual functor `FinPartOrd.{u}ᵒᵖ ⥤ FinBddDistLat.{u}`, sending a
finite poset `P` to the finite bounded distributive lattice `P →o Bool` of monotone Boolean
predicates (order filters of `P`) and `f : P ⟶ Q` to precomposition `(- ∘ f)`. -/
@[expose] noncomputable def birkhoffDualFunctor : FinPartOrd.{u}ᵒᵖ ⥤ FinBddDistLat.{u} :=
  let instDist (X : Type u) [PartialOrder X] : DistribLattice (X →o Bool) :=
    { sup := fun f g ↦ ⟨fun x ↦ f x ⊔ g x, fun _ _ h ↦ sup_le_sup (f.mono h) (g.mono h)⟩
      le_sup_left := fun _ _ _ ↦ le_sup_left
      le_sup_right := fun _ _ _ ↦ le_sup_right
      sup_le := fun _ _ _ h₁ h₂ x ↦ sup_le (h₁ x) (h₂ x)
      inf := fun f g ↦ ⟨fun x ↦ f x ⊓ g x, fun _ _ h ↦ inf_le_inf (f.mono h) (g.mono h)⟩
      inf_le_left := fun _ _ _ ↦ inf_le_left
      inf_le_right := fun _ _ _ ↦ inf_le_right
      le_inf := fun _ _ _ h₁ h₂ x ↦ le_inf (h₁ x) (h₂ x)
      le_sup_inf := fun _ _ _ _ ↦ le_sup_inf }
  let instBdd (X : Type u) [PartialOrder X] : BoundedOrder (X →o Bool) :=
    { top := ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl⟩
      bot := ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl⟩
      le_top := fun _ _ ↦ le_top
      bot_le := fun _ _ ↦ bot_le }
  let instFin (X : Type u) [PartialOrder X] [Fintype X] : Fintype (X →o Bool) :=
    let _ := Classical.decEq X
    Fintype.ofInjective (fun f : X →o Bool ↦ (f : X → Bool)) DFunLike.coe_injective
  { obj := fun P ↦
      let _ := instDist P.unop
      let _ := instBdd P.unop
      let _ := instFin P.unop
      FinBddDistLat.of (P.unop →o Bool)
    map := fun {P Q} f ↦
      let _ := instDist P.unop
      let _ := instDist Q.unop
      let _ := instBdd P.unop
      let _ := instBdd Q.unop
      let _ := instFin P.unop
      let _ := instFin Q.unop
      FinBddDistLat.ofHom
        { toFun := fun φ ↦ φ.comp f.unop.hom.hom
          map_sup' := fun _ _ ↦ rfl
          map_inf' := fun _ _ ↦ rfl
          map_top' := rfl
          map_bot' := rfl }
    map_id := fun P ↦ by
      apply FinBddDistLat.ext
      intro φ
      ext x
      rfl
    map_comp := fun f g ↦ by
      apply FinBddDistLat.ext
      intro φ
      ext x
      rfl }

/-- The inverse Birkhoff duality functor `FinBddDistLat.{u} ⥤ FinPartOrd.{u}ᵒᵖ`, sending a
finite bounded distributive lattice `L` to the finite poset `BoundedLatticeHom L Bool` under the
pointwise order and `g : L₁ ⟶ L₂` to precomposition `(- ∘ g)`. -/
@[expose] noncomputable def birkhoffDualInverse : FinBddDistLat.{u} ⥤ FinPartOrd.{u}ᵒᵖ :=
  let instPO (L : Type u) [DistribLattice L] [BoundedOrder L] :
      PartialOrder (BoundedLatticeHom L Bool) :=
    PartialOrder.lift (fun f : BoundedLatticeHom L Bool ↦ (f : L → Bool))
      DFunLike.coe_injective
  let instFin (L : Type u) [DistribLattice L] [BoundedOrder L] [Fintype L] :
      Fintype (BoundedLatticeHom L Bool) :=
    let _ := Classical.decEq L
    Fintype.ofInjective (fun f : BoundedLatticeHom L Bool ↦ (f : L → Bool))
      DFunLike.coe_injective
  { obj := fun L ↦
      let _ := instPO L
      let _ := instFin L
      Opposite.op (FinPartOrd.of (BoundedLatticeHom L Bool))
    map := fun {L₁ L₂} g ↦
      let _ := instPO L₁
      let _ := instPO L₂
      let _ := instFin L₁
      let _ := instFin L₂
      Quiver.Hom.op (FinPartOrd.ofHom
        { toFun := fun h ↦ h.comp g.hom
          monotone' := fun _ _ hle x ↦ hle (g x) })
    map_id := fun L ↦ by
      apply Quiver.Hom.unop_inj
      apply FinPartOrd.hom_ext
      ext h x
      rfl
    map_comp := fun f g ↦ by
      apply Quiver.Hom.unop_inj
      apply FinPartOrd.hom_ext
      ext h x
      rfl }

/-- Canonical order isomorphism identifying `birkhoffDualFunctor.obj P` with `P.unop →o Bool`
equipped with the pointwise order. -/
@[expose] noncomputable def birkhoffDualObjOrderIso (P : FinPartOrd.{u}ᵒᵖ) :
    (birkhoffDualFunctor.obj P : Type u) ≃o (P.unop →o Bool) where
  toFun φ := φ
  invFun φ := φ
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Pointwise order characterization on `birkhoffDualFunctor.obj P` via
`birkhoffDualObjOrderIso`. -/
@[simp] lemma birkhoffDualObjOrderIso_le_iff (P : FinPartOrd.{u}ᵒᵖ)
    (φ₁ φ₂ : birkhoffDualFunctor.obj P) :
    φ₁ ≤ φ₂ ↔ ∀ x : P.unop, birkhoffDualObjOrderIso P φ₁ x ≤
      birkhoffDualObjOrderIso P φ₂ x := Iff.rfl

/-- Evaluation of `birkhoffDualFunctor.map f` via `birkhoffDualObjOrderIso` as precomposition. -/
@[simp, grind =] lemma birkhoffDualFunctor_map_apply {P Q : FinPartOrd.{u}ᵒᵖ} (f : P ⟶ Q)
    (φ : birkhoffDualFunctor.obj P) (x : Q.unop) :
    (birkhoffDualObjOrderIso Q (birkhoffDualFunctor.map f φ)) x =
      (birkhoffDualObjOrderIso P φ) (f.unop x) := rfl

/-- Canonical bijection identifying `(birkhoffDualInverse.obj L).unop` with
`BoundedLatticeHom L Bool`, together with the pointwise order compatibility. -/
@[expose] noncomputable def birkhoffDualInverseObjEquiv (L : FinBddDistLat.{u}) :
    ((birkhoffDualInverse.obj L).unop : Type u) ≃ BoundedLatticeHom L Bool where
  toFun h := h
  invFun h := h
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise order characterization on `(birkhoffDualInverse.obj L).unop` via
`birkhoffDualInverseObjEquiv`. -/
@[simp] lemma birkhoffDualInverseObjEquiv_le_iff (L : FinBddDistLat.{u})
    (h₁ h₂ : (birkhoffDualInverse.obj L).unop) :
    h₁ ≤ h₂ ↔ ∀ x : L, birkhoffDualInverseObjEquiv L h₁ x ≤
      birkhoffDualInverseObjEquiv L h₂ x := Iff.rfl

/-- Evaluation of `(birkhoffDualInverse.map g).unop` via `birkhoffDualInverseObjEquiv` as
precomposition. -/
@[simp, grind =] lemma birkhoffDualInverse_map_apply {L₁ L₂ : FinBddDistLat.{u}} (g : L₁ ⟶ L₂)
    (h : (birkhoffDualInverse.obj L₂).unop) (x : L₁) :
    birkhoffDualInverseObjEquiv L₁ ((birkhoffDualInverse.map g).unop h) x =
      birkhoffDualInverseObjEquiv L₂ h (g x) := rfl

section UnitConstruction

private local instance instOrderHomDistribLattice {X : Type u} [PartialOrder X] :
    DistribLattice (X →o Bool) where
  sup f g := ⟨fun x ↦ f x ⊔ g x, fun _ _ h ↦ sup_le_sup (f.mono h) (g.mono h)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf f g := ⟨fun x ↦ f x ⊓ g x, fun _ _ h ↦ inf_le_inf (f.mono h) (g.mono h)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  le_sup_inf _ _ _ _ := le_sup_inf

private local instance instOrderHomBoundedOrder {X : Type u} [PartialOrder X] :
    BoundedOrder (X →o Bool) where
  top := ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl⟩
  bot := ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

private noncomputable def principalUpperBool (X : Type u) [PartialOrder X] (a : X) :
    X →o Bool where
  toFun z := by classical exact decide (a ≤ z)
  monotone' _ _ h := by
    classical
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    intro haz
    exact haz.trans h

private lemma principalUpperBool_apply {X : Type u} [PartialOrder X] (a z : X) :
    principalUpperBool X a z = true ↔ a ≤ z := by
  classical
  change decide (a ≤ z) = true ↔ a ≤ z
  exact decide_eq_true_iff

private lemma finset_sup_bool_eq_true {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ a ∈ s, f a = true := by
  change s.sup f = ⊤ ↔ ∃ a ∈ s, f a = ⊤
  simpa only [top_le_iff] using
    Finset.le_sup_iff (s := s) (f := f) (a := (⊤ : Bool)) (by decide)

private lemma finset_sup_orderHomBool_apply {X : Type u} [PartialOrder X]
    (s : Finset X) (f : X → X →o Bool) (z : X) :
    (s.sup f) z = true ↔ ∃ a ∈ s, (f a) z = true := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, false_and, exists_false]
    change false = true ↔ False
    decide
  | @insert a s has ih =>
    rw [Finset.sup_insert]
    change ((f a z || (s.sup f) z) = true) ↔ _
    rw [Bool.or_eq_true, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private lemma orderHomBool_eq_finset_sup {X : Type u} [PartialOrder X] [Fintype X]
    (φ : X →o Bool) :
    (Finset.univ.filter (fun a ↦ φ a = true)).sup (principalUpperBool X) = φ := by
  classical
  ext z
  apply Bool.eq_iff_iff.mpr
  rw [finset_sup_orderHomBool_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, principalUpperBool_apply]
  exact ⟨fun ⟨a, ha, haz⟩ ↦ by
    have hle := φ.monotone haz
    rw [ha] at hle
    exact Bool.eq_true_of_true_le hle,
    fun hz ↦ ⟨z, hz, le_rfl⟩⟩

private lemma principalUpperBool_inf {X : Type u} [PartialOrder X] [Fintype X]
    [DecidableLE X] (a b : X) :
    principalUpperBool X a ⊓ principalUpperBool X b =
      (Finset.univ.filter (fun c ↦ a ≤ c ∧ b ≤ c)).sup (principalUpperBool X) := by
  classical
  ext z
  apply Bool.eq_iff_iff.mpr
  rw [finset_sup_orderHomBool_apply]
  change (principalUpperBool X a z && principalUpperBool X b z) = true ↔ _
  rw [Bool.and_eq_true, principalUpperBool_apply, principalUpperBool_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, principalUpperBool_apply]
  exact ⟨fun ⟨haz, hbz⟩ ↦ ⟨z, ⟨haz, hbz⟩, le_rfl⟩,
    fun ⟨c, ⟨hac, hbc⟩, hcz⟩ ↦ ⟨hac.trans hcz, hbc.trans hcz⟩⟩

private noncomputable def evalPointIso (P : FinPartOrd.{u}) :
    P ≃o (birkhoffDualInverse.obj (birkhoffDualFunctor.obj (Opposite.op P))).unop := by
  let L := birkhoffDualFunctor.obj (Opposite.op P)
  refine OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x : P ↦ (birkhoffDualInverseObjEquiv L).symm
        { toFun := fun φ ↦ (birkhoffDualObjOrderIso (Opposite.op P) φ) x
          map_sup' := fun _ _ ↦ rfl
          map_inf' := fun _ _ ↦ rfl
          map_top' := rfl
          map_bot' := rfl })
      (fun a b ↦ ?_)) ?_
  · -- Step 1: Order-reflection via principal upper-set indicators `principalUpperBool P a`.
    constructor
    · intro h
      have h' : (principalUpperBool P a) a ≤ (principalUpperBool P a) b :=
        h ((birkhoffDualObjOrderIso (Opposite.op P)).symm (principalUpperBool P a))
      have haa : principalUpperBool P a a = true := (principalUpperBool_apply a a).mpr le_rfl
      rw [haa] at h'
      exact (principalUpperBool_apply a b).mp (Bool.eq_true_of_true_le h')
    · intro hab φ
      exact (birkhoffDualObjOrderIso (Opposite.op P) φ).monotone hab
  · -- Step 2: Surjectivity via the greatest element of `S = {a | h' (principalUpperBool P a)}`.
    intro h
    classical
    let h' : BoundedLatticeHom (P →o Bool) Bool := birkhoffDualInverseObjEquiv L h
    let S : Finset P := Finset.univ.filter (fun a ↦ h' (principalUpperBool P a) = true)
    have htop : (⊤ : P →o Bool) =
        (Finset.univ.filter (fun a ↦ (⊤ : P →o Bool) a = true)).sup (principalUpperBool P) :=
      (orderHomBool_eq_finset_sup (⊤ : P →o Bool)).symm
    have hS_ne : S.Nonempty := by
      have h1 : h' ⊤ = true := map_top h'
      change h' (⊤ : P →o Bool) = true at h1
      rw [htop, map_finset_sup, finset_sup_bool_eq_true] at h1
      rcases h1 with ⟨a, _, ha⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    have hS_dir : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a ≤ c ∧ b ≤ c := by
      intro a ha b hb
      have hha : h' (principalUpperBool P a) = true := (Finset.mem_filter.mp ha).2
      have hhb : h' (principalUpperBool P b) = true := (Finset.mem_filter.mp hb).2
      have hab : h' (principalUpperBool P a ⊓ principalUpperBool P b) = true := by
        have hmin : h' (principalUpperBool P a) ⊓ h' (principalUpperBool P b) = true := by
          rw [hha, hhb]; rfl
        exact (map_inf h' (principalUpperBool P a) (principalUpperBool P b)).trans hmin
      rw [principalUpperBool_inf, map_finset_sup, finset_sup_bool_eq_true] at hab
      rcases hab with ⟨c, hc, hhc⟩
      rw [Finset.mem_filter] at hc
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hhc⟩, hc.2.1, hc.2.2⟩
    obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_maximal hS_ne
    have hx₀_top : ∀ a ∈ S, a ≤ x₀ := by
      intro a ha
      obtain ⟨c, hc, hac, hx₀c⟩ := hS_dir a ha x₀ hx₀
      exact hac.trans (hx₀_max hc hx₀c)
    -- Step 3: Verify `h'` coincides with evaluation at `x₀` by decomposing `φ'` into principals.
    refine ⟨x₀, ?_⟩
    apply (birkhoffDualInverseObjEquiv L).injective
    apply BoundedLatticeHom.ext
    intro φ
    apply Bool.eq_iff_iff.mpr
    let φ' : P →o Bool := birkhoffDualObjOrderIso (Opposite.op P) φ
    have hφ : φ' =
        (Finset.univ.filter (fun a ↦ φ' a = true)).sup (principalUpperBool P) :=
      (orderHomBool_eq_finset_sup φ').symm
    change (φ' x₀ = true) ↔ (h' φ = true)
    conv_rhs =>
      rw [show h' φ = h' φ' from rfl, hφ, map_finset_sup, finset_sup_bool_eq_true]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · intro hx
      exact ⟨x₀, hx, (Finset.mem_filter.mp hx₀).2⟩
    · rintro ⟨a, haφ, haS⟩
      have hax : a ≤ x₀ := hx₀_top a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩)
      have hmono := φ'.monotone hax
      rw [haφ] at hmono
      exact Bool.eq_true_of_true_le hmono

end UnitConstruction

section CounitConstruction

private noncomputable def supIrredChar {L : Type u} [DistribLattice L] [BoundedOrder L]
    {J : L} (hJ : SupIrred J) : BoundedLatticeHom L Bool where
  toFun z := by classical exact decide (J ≤ z)
  map_sup' a b := by
    classical
    apply Bool.eq_iff_iff.mpr
    change (decide (J ≤ a ⊔ b) = true) ↔ ((decide (J ≤ a) || decide (J ≤ b)) = true)
    rw [Bool.or_eq_true]
    simp only [decide_eq_true_eq]
    exact ⟨fun h ↦ (supIrred_iff_ne_bot_and_le_sup_or.mp hJ).2 a b h,
      fun h ↦ h.elim (fun hJa ↦ hJa.trans le_sup_left) (fun hJb ↦ hJb.trans le_sup_right)⟩
  map_inf' a b := by
    classical
    apply Bool.eq_iff_iff.mpr
    change (decide (J ≤ a ⊓ b) = true) ↔ ((decide (J ≤ a) && decide (J ≤ b)) = true)
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, le_inf_iff]
  map_top' := by
    classical
    simp only [le_top, decide_true]; rfl
  map_bot' := by
    classical
    have hne : ¬ J ≤ ⊥ := fun h ↦
      (supIrred_iff_ne_bot_and_le_sup_or.mp hJ).1 (le_bot_iff.mp h)
    simp only [hne, decide_false]; rfl

private lemma supIrredChar_apply_eq_true {L : Type u} [DistribLattice L] [BoundedOrder L]
    {J : L} (hJ : SupIrred J) (z : L) :
    supIrredChar hJ z = true ↔ J ≤ z := by
  classical
  change decide (J ≤ z) = true ↔ J ≤ z
  exact decide_eq_true_iff

private lemma exists_supIrred_eq_supIrredChar {L : Type u} [DistribLattice L] [BoundedOrder L]
    [Finite L] (h : BoundedLatticeHom L Bool) :
    ∃ (J : L) (hJ : SupIrred J), (∀ z : L, J ≤ z ↔ h z = true) ∧ h = supIrredChar hJ := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let F : Finset L := Finset.univ.filter (fun z : L ↦ h z = true)
  let J : L := F.inf id
  have hhJ : h J = true := by
    change h (F.inf id) = ⊤
    rw [map_finset_inf, Finset.inf_eq_top_iff]
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hJ_le_iff : ∀ z : L, J ≤ z ↔ h z = true := by
    intro z
    refine ⟨fun hJz ↦ ?_,
      fun hz ↦ Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩
    have hmono := OrderHomClass.mono h hJz
    rw [hhJ] at hmono
    exact Bool.eq_true_of_true_le hmono
  have hJ_irred : SupIrred J := by
    rw [supIrred_iff_ne_bot_and_le_sup_or]
    refine ⟨fun hbot ↦ ?_, fun a b hab ↦ ?_⟩
    · have h0 : h ⊥ = true := hbot ▸ hhJ
      rw [map_bot] at h0
      exact Bool.false_ne_true h0
    · have h1 : h (a ⊔ b) = true := (hJ_le_iff (a ⊔ b)).mp hab
      rw [map_sup] at h1
      change (h a || h b) = true at h1
      rw [Bool.or_eq_true] at h1
      exact h1.elim (fun ha ↦ Or.inl ((hJ_le_iff a).mpr ha))
        (fun hb ↦ Or.inr ((hJ_le_iff b).mpr hb))
  refine ⟨J, hJ_irred, hJ_le_iff, ?_⟩
  apply BoundedLatticeHom.ext
  intro z
  apply Bool.eq_iff_iff.mpr
  rw [supIrredChar_apply_eq_true]
  exact (hJ_le_iff z).symm

private noncomputable def evalLatticeIso (L : FinBddDistLat.{u}) :
    L ≃o birkhoffDualFunctor.obj (birkhoffDualInverse.obj L) := by
  let P := birkhoffDualInverse.obj L
  let eval (x : L) : birkhoffDualFunctor.obj P :=
    (birkhoffDualObjOrderIso P).symm
      { toFun := fun h ↦ (birkhoffDualInverseObjEquiv L h) x
        monotone' := fun _ _ hle ↦ (birkhoffDualInverseObjEquiv_le_iff L _ _).mp hle x }
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff eval (fun x y ↦ ?_)) ?_
  · -- Step 1: Order-reflection via join-irreducible separation (`le_iff_forall_supIrred`).
    constructor
    · intro hxy
      rw [le_iff_forall_supIrred]
      intro J hJ hJx
      let χ : P.unop := (birkhoffDualInverseObjEquiv L).symm (supIrredChar hJ)
      have hstep : supIrredChar hJ x ≤ supIrredChar hJ y := hxy χ
      have h1 : supIrredChar hJ x = true := (supIrredChar_apply_eq_true hJ x).mpr hJx
      rw [h1] at hstep
      exact (supIrredChar_apply_eq_true hJ y).mp (Bool.eq_true_of_true_le hstep)
    · intro hxy
      rw [OrderIso.le_symm_apply]
      intro h
      exact OrderHomClass.mono (birkhoffDualInverseObjEquiv L h) hxy
  · -- Step 2: Surjectivity via the join of all join-irreducibles accepted by `Φ`.
    intro Φ
    classical
    let Φ' : P.unop →o Bool := birkhoffDualObjOrderIso P Φ
    let S : Finset L := Finset.univ.filter (fun J : L ↦ ∃ hJ : SupIrred J,
      Φ' ((birkhoffDualInverseObjEquiv L).symm (supIrredChar hJ)) = true)
    let x : L := S.sup id
    refine ⟨x, ?_⟩
    apply (birkhoffDualObjOrderIso P).injective
    ext h
    apply Bool.eq_iff_iff.mpr
    let h' : BoundedLatticeHom L Bool := birkhoffDualInverseObjEquiv L h
    obtain ⟨J_h, hJh_irred, hJh_le_iff, hh'_eq⟩ := exists_supIrred_eq_supIrredChar h'
    have hh_eq : h = (birkhoffDualInverseObjEquiv L).symm (supIrredChar hJh_irred) := by
      apply (birkhoffDualInverseObjEquiv L).injective
      rw [Equiv.apply_symm_apply]
      exact hh'_eq
    change (h' x = true) ↔ (Φ' h = true)
    rw [← hJh_le_iff x, hJh_irred.le_finset_sup_iff]
    conv_rhs => rw [hh_eq]
    constructor
    · rintro ⟨J, hJS, hJhJ⟩
      rcases (Finset.mem_filter.mp hJS).2 with ⟨hJ, hΦJ⟩
      have hle : (birkhoffDualInverseObjEquiv L).symm (supIrredChar hJ) ≤
          (birkhoffDualInverseObjEquiv L).symm (supIrredChar hJh_irred) := by
        rw [birkhoffDualInverseObjEquiv_le_iff]
        intro z
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Bool.le_iff_imp,
          supIrredChar_apply_eq_true, supIrredChar_apply_eq_true]
        intro hJz
        exact hJhJ.trans hJz
      have hmono := Φ'.monotone hle
      rw [hΦJ] at hmono
      exact Bool.eq_true_of_true_le hmono
    · intro hΦ
      exact ⟨J_h, Finset.mem_filter.mpr ⟨Finset.mem_univ J_h, hJh_irred, hΦ⟩, le_rfl⟩

end CounitConstruction

private noncomputable def birkhoffUnitInvNatIso :
    birkhoffDualFunctor.{u} ⋙ birkhoffDualInverse.{u} ≅ 𝟭 FinPartOrd.{u}ᵒᵖ :=
  NatIso.ofComponents
    (fun P ↦ (FinPartOrd.Iso.mk (evalPointIso P.unop)).op)
    (fun {P Q} f ↦ by
      apply Quiver.Hom.unop_inj
      apply FinPartOrd.hom_ext
      ext x
      apply (birkhoffDualInverseObjEquiv (birkhoffDualFunctor.obj P)).injective
      apply BoundedLatticeHom.ext
      intro φ
      rfl)

private noncomputable def birkhoffCounitInvNatIso :
    𝟭 FinBddDistLat.{u} ≅ birkhoffDualInverse.{u} ⋙ birkhoffDualFunctor.{u} :=
  NatIso.ofComponents
    (fun L ↦ FinBddDistLat.Iso.mk (evalLatticeIso L))
    (fun {L₁ L₂} g ↦ by
      apply FinBddDistLat.ext
      intro x
      apply (birkhoffDualObjOrderIso (birkhoffDualInverse.obj L₂)).injective
      ext h
      rfl)

/-- Functorial Birkhoff--Wraith duality equivalence `FinPartOrd.{u}ᵒᵖ ≌ FinBddDistLat.{u}`:
the contravariant functor `P ↦ (P →o Bool)` and `L ↦ BoundedLatticeHom L Bool` form an adjoint
equivalence of categories. -/
noncomputable def birkhoffDualityEquiv : FinPartOrd.{u}ᵒᵖ ≌ FinBddDistLat.{u} where
  functor := birkhoffDualFunctor
  inverse := birkhoffDualInverse
  unitIso := birkhoffUnitInvNatIso.symm
  counitIso := birkhoffCounitInvNatIso.symm
  functor_unitIso_comp P := by
    have hcomp : birkhoffDualFunctor.map (birkhoffUnitInvNatIso.symm.hom.app P) =
        birkhoffCounitInvNatIso.hom.app (birkhoffDualFunctor.obj P) := by
      apply FinBddDistLat.ext
      intro φ
      apply (birkhoffDualObjOrderIso
        (birkhoffDualInverse.obj (birkhoffDualFunctor.obj P))).injective
      ext h
      have hback := (evalPointIso P.unop).apply_symm_apply h
      have happ := DFunLike.congr_fun
        (congrArg (birkhoffDualInverseObjEquiv (birkhoffDualFunctor.obj P)) hback) φ
      have hL : (birkhoffDualObjOrderIso (birkhoffDualInverse.obj (birkhoffDualFunctor.obj P))
          (birkhoffDualFunctor.map (birkhoffUnitInvNatIso.symm.hom.app P) φ)) h =
          (birkhoffDualObjOrderIso P φ) ((evalPointIso P.unop).symm h) := rfl
      have hR : (birkhoffDualObjOrderIso (birkhoffDualInverse.obj (birkhoffDualFunctor.obj P))
          (birkhoffCounitInvNatIso.hom.app (birkhoffDualFunctor.obj P) φ)) h =
          birkhoffDualInverseObjEquiv (birkhoffDualFunctor.obj P) h φ := rfl
      rw [hL, hR]
      change ((birkhoffDualInverseObjEquiv (birkhoffDualFunctor.obj P))
        ((evalPointIso P.unop) ((evalPointIso P.unop).symm h))) φ = _
      exact happ
    rw [hcomp]
    exact birkhoffCounitInvNatIso.symm.inv_hom_id_app (birkhoffDualFunctor.obj P)

end BirkhoffDuality

section ForgetfulContinuity

/-- The contravariant internal-hom functor `P ↦ (P →o Bool)` from `FinPartOrd.{u}ᵒᵖ` to
`FinPartOrd.{u}`. -/
@[expose] noncomputable def finPartOrdHomBool : FinPartOrd.{u}ᵒᵖ ⥤ FinPartOrd.{u} :=
  let instFin (X : Type u) [PartialOrder X] [Fintype X] : Fintype (X →o Bool) :=
    let _ := Classical.decEq X
    Fintype.ofInjective (fun f : X →o Bool ↦ (f : X → Bool)) DFunLike.coe_injective
  { obj := fun P ↦
      let _ := instFin P.unop
      FinPartOrd.of (P.unop →o Bool)
    map := fun {P Q} f ↦
      let _ := instFin P.unop
      let _ := instFin Q.unop
      FinPartOrd.ofHom
        { toFun := fun φ ↦ φ.comp f.unop.hom.hom
          monotone' := fun _ _ hle x ↦ hle (f.unop x) }
    map_id := fun P ↦ by
      apply FinPartOrd.hom_ext
      ext φ x
      rfl
    map_comp := fun f g ↦ by
      apply FinPartOrd.hom_ext
      ext φ x
      rfl }

/-- Canonical order isomorphism identifying `finPartOrdHomBool.obj P` with `P.unop →o Bool`. -/
@[expose] noncomputable def finPartOrdHomBoolObjOrderIso (P : FinPartOrd.{u}ᵒᵖ) :
    (finPartOrdHomBool.obj P : Type u) ≃o (P.unop →o Bool) where
  toFun φ := φ
  invFun φ := φ
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Pointwise order characterization on `finPartOrdHomBool.obj P` via
`finPartOrdHomBoolObjOrderIso`. -/
@[simp] lemma finPartOrdHomBoolObjOrderIso_le_iff (P : FinPartOrd.{u}ᵒᵖ)
    (φ₁ φ₂ : finPartOrdHomBool.obj P) :
    φ₁ ≤ φ₂ ↔ ∀ x : P.unop, finPartOrdHomBoolObjOrderIso P φ₁ x ≤
      finPartOrdHomBoolObjOrderIso P φ₂ x := Iff.rfl

/-- Evaluation of `finPartOrdHomBool.map f` via `finPartOrdHomBoolObjOrderIso` as
precomposition. -/
@[simp, grind =] lemma finPartOrdHomBool_map_apply {P Q : FinPartOrd.{u}ᵒᵖ} (f : P ⟶ Q)
    (φ : finPartOrdHomBool.obj P) (x : Q.unop) :
    finPartOrdHomBoolObjOrderIso Q (finPartOrdHomBool.map f φ) x =
      finPartOrdHomBoolObjOrderIso P φ (f.unop x) := rfl

/-- Self-adjunction `finPartOrdHomBool.rightOp ⊣ finPartOrdHomBool` induced by currying and
swapping arguments of monotone maps `P × Q →o Bool`. -/
noncomputable def finPartOrdHomBoolAdjunction :
    finPartOrdHomBool.{u}.rightOp ⊣ finPartOrdHomBool.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ ConcreteCategory.ofHom (C := FinPartOrd)
            ({ toFun := fun x ↦ (finPartOrdHomBoolObjOrderIso Y).symm
                { toFun := fun y ↦ finPartOrdHomBoolObjOrderIso (Opposite.op X)
                    (f.unop y) x
                  monotone' := fun _ _ hy ↦
                    (finPartOrdHomBoolObjOrderIso_le_iff _ _ _).mp
                      (f.unop.hom.hom.monotone hy) x }
               monotone' := fun _ _ hx ↦ by
                rw [OrderIso.le_symm_apply]
                intro y
                exact (finPartOrdHomBoolObjOrderIso _ (f.unop y)).monotone hx } :
              X →o finPartOrdHomBool.obj Y)
          invFun := fun g ↦ Quiver.Hom.op (ConcreteCategory.ofHom (C := FinPartOrd)
            ({ toFun := fun y ↦ (finPartOrdHomBoolObjOrderIso (Opposite.op X)).symm
                { toFun := fun x ↦ finPartOrdHomBoolObjOrderIso Y (g x) y
                  monotone' := fun _ _ hx ↦
                    (finPartOrdHomBoolObjOrderIso_le_iff Y _ _).mp (g.hom.hom.monotone hx) y }
               monotone' := fun _ _ hy ↦ by
                rw [OrderIso.le_symm_apply]
                intro x
                exact (finPartOrdHomBoolObjOrderIso Y (g x)).monotone hy } :
              Y.unop →o finPartOrdHomBool.obj (Opposite.op X)))
          left_inv := fun f ↦ by
            apply Quiver.Hom.unop_inj
            apply FinPartOrd.hom_ext
            ext y
            apply (finPartOrdHomBoolObjOrderIso _).injective
            ext x
            rfl
          right_inv := fun g ↦ by
            apply FinPartOrd.hom_ext
            ext x
            apply (finPartOrdHomBoolObjOrderIso _).injective
            ext y
            rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        apply Quiver.Hom.unop_inj
        apply FinPartOrd.hom_ext
        ext y
        apply (finPartOrdHomBoolObjOrderIso _).injective
        ext x
        rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        apply FinPartOrd.hom_ext
        ext x
        apply (finPartOrdHomBoolObjOrderIso _).injective
        ext y
        rfl }

/-- Natural isomorphism identifying `birkhoffDualFunctor ⋙ forget₂ FinBddDistLat FinPartOrd` with
`finPartOrdHomBool`. -/
noncomputable def birkhoffDualCompForgetIso :
    birkhoffDualFunctor.{u} ⋙ forget₂ FinBddDistLat.{u} FinPartOrd.{u} ≅
      finPartOrdHomBool.{u} :=
  NatIso.ofComponents
    (fun P ↦ FinPartOrd.Iso.mk
      { toFun := fun φ ↦ φ
        invFun := fun φ ↦ φ
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl })
    (fun _ ↦ by
      apply FinPartOrd.hom_ext
      ext φ
      rfl)

/-- The forgetful inclusion `forget₂ FinBddDistLat.{u} FinPartOrd.{u}` preserves all limits (of any
size), proved via Birkhoff duality `birkhoffDualityEquiv` and the right-adjoint functor
`finPartOrdHomBool`. -/
theorem preservesLimitsOfSize_forget₂_finBddDistLat_finPartOrd.{w₁, w₂} :
    Limits.PreservesLimitsOfSize.{w₁, w₂} (forget₂ FinBddDistLat.{u} FinPartOrd.{u}) := by
  have : birkhoffDualInverse.{u}.IsEquivalence := birkhoffDualityEquiv.symm.isEquivalence_functor
  have : Limits.PreservesLimitsOfSize.{w₁, w₂} birkhoffDualInverse.{u} :=
    Adjunction.isEquivalencePreservesLimits birkhoffDualInverse.{u}
  have : Limits.PreservesLimitsOfSize.{w₁, w₂} finPartOrdHomBool.{u} :=
    finPartOrdHomBoolAdjunction.rightAdjoint_preservesLimits
  have : Limits.PreservesLimitsOfSize.{w₁, w₂}
      (birkhoffDualInverse.{u} ⋙ finPartOrdHomBool.{u}) :=
    Limits.comp_preservesLimits birkhoffDualInverse.{u} finPartOrdHomBool.{u}
  have hiso : birkhoffDualInverse.{u} ⋙ finPartOrdHomBool.{u} ≅
      forget₂ FinBddDistLat.{u} FinPartOrd.{u} :=
    (Functor.isoWhiskerLeft birkhoffDualInverse.{u} birkhoffDualCompForgetIso.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      (Functor.isoWhiskerRight birkhoffDualityEquiv.counitIso
        (forget₂ FinBddDistLat.{u} FinPartOrd.{u})) ≪≫
      Functor.leftUnitor _
  exact Limits.preservesLimits_of_natIso hiso

/-- The forgetful inclusion `forget₂ FinBddDistLat.{u} FinPartOrd.{u}` preserves all finite
limits. -/
theorem preservesFiniteLimits_forget₂_finBddDistLat_finPartOrd :
    Limits.PreservesFiniteLimits (forget₂ FinBddDistLat.{u} FinPartOrd.{u}) :=
  have : Limits.PreservesLimitsOfSize.{0, 0} (forget₂ FinBddDistLat.{u} FinPartOrd.{u}) :=
    preservesLimitsOfSize_forget₂_finBddDistLat_finPartOrd
  Limits.PreservesLimitsOfSize.preservesFiniteLimits _

end ForgetfulContinuity

section SharpnessAndBaseCases

/-- The Birkhoff dual of the empty finite poset `PEmpty.{u + 1}` is isomorphic in `FinBddDistLat`
to the terminal one-element lattice `PUnit.{u + 1}`. -/
theorem birkhoffDual_empty_iso_punit :
    Nonempty (birkhoffDualFunctor.{u}.obj (Opposite.op (FinPartOrd.of PEmpty.{u + 1})) ≅
      FinBddDistLat.of PUnit.{u + 1}) :=
  ⟨FinBddDistLat.Iso.mk
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ (birkhoffDualObjOrderIso _).symm ⟨PEmpty.elim, fun x ↦ PEmpty.elim x⟩
      left_inv := fun φ ↦ by
        apply (birkhoffDualObjOrderIso _).injective
        ext x
        exact PEmpty.elim x
      right_inv := fun ⟨⟩ ↦ rfl
      map_rel_iff' := by
        intro a b
        constructor
        · intro _ x
          exact PEmpty.elim x
        · intro _
          exact le_rfl }⟩

private def uliftBoolLat : FinBddDistLat.{u} :=
  FinBddDistLat.of (ULift.{u} Bool)

private def isInitialUliftBool : IsInitial uliftBoolLat.{u} :=
  IsInitial.ofUniqueHom
    (fun L ↦ FinBddDistLat.ofHom
      { toFun := fun b ↦ if b.down then ⊤ else ⊥
        map_sup' := by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> simp
        map_inf' := by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> simp
        map_top' := rfl
        map_bot' := rfl })
    (fun L m ↦ by
      apply FinBddDistLat.ext
      rintro ⟨_ | _⟩
      · exact map_bot m.hom
      · exact map_top m.hom)

/-- The forgetful functor `forget₂ FinBddDistLat.{u} FinPartOrd.{u}` does not preserve initial
objects (hence does not preserve finite colimits): the initial lattice `ULift Bool` is nonempty,
whereas any initial object of `FinPartOrd.{u}` must be empty. -/
theorem not_preservesInitial_forget₂_finBddDistLat_finPartOrd :
    ¬ Limits.PreservesColimitsOfShape (Discrete PEmpty.{1})
      (forget₂ FinBddDistLat.{u} FinPartOrd.{u}) := by
  intro hpres
  obtain ⟨hcolim⟩ := Limits.PreservesColimit.preserves
    (F := forget₂ FinBddDistLat.{u} FinPartOrd.{u}) isInitialUliftBool
  let emptyObj : FinPartOrd.{u} := FinPartOrd.of PEmpty.{u + 1}
  let cocone : Cocone (Functor.empty FinBddDistLat.{u} ⋙
      forget₂ FinBddDistLat.{u} FinPartOrd.{u}) :=
    { pt := emptyObj
      ι :=
        { app := fun j ↦ PEmpty.elim j.as
          naturality := fun j ↦ PEmpty.elim j.as } }
  let m : ((forget₂ FinBddDistLat.{u} FinPartOrd.{u}).mapCocone
      (asEmptyCocone uliftBoolLat.{u})).pt ⟶ emptyObj :=
    hcolim.desc cocone
  exact PEmpty.elim (m ⟨false⟩)

/-- The forgetful functor `forget₂ FinBddDistLat.{u} FinPartOrd.{u}` does not preserve binary
coproducts: in `FinBddDistLat`, the initial object `ULift Bool` satisfies
`(ULift Bool) ⨿ (ULift Bool) ≅ ULift Bool` (of cardinality `2`), whereas its coproduct in
`FinPartOrd` has cardinality at least `4`. -/
theorem not_preservesBinaryCoproducts_forget₂_finBddDistLat_finPartOrd :
    ¬ Limits.PreservesColimitsOfShape (Discrete WalkingPair)
      (forget₂ FinBddDistLat.{u} FinPartOrd.{u}) := by
  intro hpres
  let I := uliftBoolLat.{u}
  let c : BinaryCofan I I := BinaryCofan.mk (𝟙 I) (𝟙 I)
  have hc : IsColimit c :=
    BinaryCofan.isColimitMk (fun s ↦ isInitialUliftBool.to s.pt)
      (fun s ↦ isInitialUliftBool.hom_ext _ _)
      (fun s ↦ isInitialUliftBool.hom_ext _ _)
      (fun s m _ _ ↦ isInitialUliftBool.hom_ext _ _)
  obtain ⟨hcolim⟩ :=
    Limits.PreservesColimit.preserves
      (F := forget₂ FinBddDistLat.{u} FinPartOrd.{u}) hc
  let target : FinPartOrd.{u} := FinPartOrd.of (ULift.{u} (Fin 4))
  let f₀ : (forget₂ FinBddDistLat.{u} FinPartOrd.{u}).obj I ⟶ target := FinPartOrd.ofHom
    { toFun := fun b ↦ ⟨if b.down then (1 : Fin 4) else 0⟩
      monotone' := by
        rintro ⟨_ | _⟩ ⟨_ | _⟩ h
        · exact le_rfl
        · exact Fin.zero_le _
        · change (true ≤ false) at h
          exact absurd h (by decide)
        · exact le_rfl }
  let f₁ : (forget₂ FinBddDistLat.{u} FinPartOrd.{u}).obj I ⟶ target := FinPartOrd.ofHom
    { toFun := fun b ↦ ⟨if b.down then (3 : Fin 4) else 2⟩
      monotone' := by
        rintro ⟨_ | _⟩ ⟨_ | _⟩ h
        · exact le_rfl
        · simp [Fin.le_def]
        · change (true ≤ false) at h
          exact absurd h (by decide)
        · exact le_rfl }
  let cocone : Cocone (pair I I ⋙ forget₂ FinBddDistLat.{u} FinPartOrd.{u}) :=
    { pt := target
      ι := Discrete.natTrans fun j ↦ match j with
        | ⟨WalkingPair.left⟩ => f₀
        | ⟨WalkingPair.right⟩ => f₁ }
  let d : ((forget₂ FinBddDistLat.{u} FinPartOrd.{u}).mapCocone c).pt ⟶ target :=
    hcolim.desc cocone
  have h0 : d ⟨false⟩ = ⟨0⟩ := by
    have hfac := ConcreteCategory.congr_hom (hcolim.fac cocone ⟨WalkingPair.left⟩) ⟨false⟩
    change d ⟨false⟩ = f₀ ⟨false⟩ at hfac
    exact hfac
  have h2 : d ⟨false⟩ = ⟨2⟩ := by
    have hfac := ConcreteCategory.congr_hom (hcolim.fac cocone ⟨WalkingPair.right⟩) ⟨false⟩
    change d ⟨false⟩ = f₁ ⟨false⟩ at hfac
    exact hfac
  have h02 : (⟨0⟩ : ULift.{u} (Fin 4)) = ⟨2⟩ := h0.symm.trans h2
  exact absurd (congrArg ULift.down h02) (by decide)

end SharpnessAndBaseCases

end Order
