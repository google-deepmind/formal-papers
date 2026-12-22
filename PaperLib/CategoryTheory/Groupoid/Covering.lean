module

public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Data.ZMod.Basic

/-!
# Covering Morphisms of Groupoids and the Monodromy Equivalence

In Brown's and Higgins's algebraic theory of groupoids, a *covering morphism* of groupoids is a
functor `p : E ⥤ G` enjoying unique arrow lifting from any chosen upstairs source object, i.e., a
covariant discrete opfibration (`CategoryTheory.Functor.IsDiscreteOpfibration`). This module
develops the fiber-transport monodromy functor, opfibration–fibration symmetry on groupoids,
outward star bijectivity, vertex-group injectivity, fiber transport equivalences, stabilizer and
orbit–stabilizer identifications, unique functor lifting and the loop-subgroup lifting criterion on
pointed connected groupoids, the category-of-elements covering construction, and the strict
monodromy equivalence over a base category or groupoid.

## Main declarations

- `CategoryTheory.Functor.monodromy`, `CategoryTheory.Functor.monodromy_def`,
  `CategoryTheory.Functor.monodromy_obj`, `CategoryTheory.Functor.monodromy_map_apply_val`,
  `CategoryTheory.Functor.fiberEquivSubtype`: covariant monodromy functor `G ⥤ Type u₁` of a
  discrete opfibration `p : E ⥤ G` acting on object fibers `{ e : E // p.obj e = x }` by unique
  lifting.
- `CategoryTheory.Functor.outwardStar`,
  `CategoryTheory.Functor.isDiscreteOpfibration_iff_forall_bijective_outwardStar`,
  `CategoryTheory.Functor.isDiscreteOpfibration_iff_isDiscreteFibration`: outward star map
  characterization of discrete opfibrations and equivalence between discrete opfibrations and
  discrete fibrations on categories with invertible morphisms (`[IsGroupoid E] [IsGroupoid G]`).
- `CategoryTheory.Functor.mapVertexGroup_injective`,
  `CategoryTheory.Functor.monodromyEquiv`,
  `CategoryTheory.Functor.obj_surjective_of_isPreconnected`,
  `CategoryTheory.Functor.cardinal_mk_monodromy_obj_eq`,
  `CategoryTheory.Functor.nat_card_monodromy_obj_eq`: vertex-group injectivity, fiber transport
  equivalences along isomorphisms, surjectivity on objects over preconnected groupoids, and
  equicardinality of fibers.
- `CategoryTheory.Functor.instMulActionEndMonodromy`,
  `CategoryTheory.Functor.instMulActionVertexGroupOpMonodromy`,
  `CategoryTheory.Functor.monodromy_map_self_eq_self_iff`,
  `CategoryTheory.Functor.stabilizer_end_monodromy_eq_range_mapEnd`,
  `CategoryTheory.Functor.stabilizer_vertexGroupOp_monodromy_eq_op_range`,
  `CategoryTheory.Functor.isPretransitive_end_monodromy`,
  `CategoryTheory.Functor.quotientStabilizerEndEquivMonodromyObj`: left monodromy actions of
  `End x` and `(x ⟶ x)ᵐᵒᵖ` on fibers, identification of point stabilizers with vertex-group
  images, transitivity for preconnected total groupoids, and the orbit–stabilizer fiber bijection.
- `CategoryTheory.Functor.lift_eq_of_isDiscreteOpfibration`,
  `CategoryTheory.Functor.exists_lift_of_isDiscreteOpfibration_iff`,
  `CategoryTheory.Functor.existsUnique_lift_of_isDiscreteOpfibration_iff`: uniqueness and exact
  existence criterion for functor lifts from a groupoid with a weakly initial basepoint.
- `CategoryTheory.Functor.Elements.instIsDiscreteOpfibrationπ`,
  `CategoryTheory.Functor.Elements.monodromyπIsoULift`,
  `CategoryTheory.Functor.Elements.monodromyπIso`,
  `CategoryTheory.Functor.toElementsMonodromy`,
  `CategoryTheory.Functor.fromElementsMonodromy`,
  `CategoryTheory.Functor.elementsMonodromyEquivalence`,
  `CategoryTheory.Functor.grpdIsoElementsMonodromy`,
  `CategoryTheory.Functor.isDiscreteOpfibration_iff_exists_iso_elements`: discrete opfibration
  property of `Functor.Elements.π F`, natural isomorphism `(π F).monodromy ≅ F`, strict mutual
  inverses between `E` and `p.monodromy.Elements` over the base, isomorphism in `Grpd`, and
  characterization of covering morphisms via categories of elements, together with `[Nontrivial]`
  positive and negative witnesses.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃ w

namespace Functor

section MonodromyAndStars

variable {E : Type u₁} [Category.{v₁} E] {G : Type u₂} [Category.{v₂} G]

private lemma sigma_target_eq_iff {C : Type*} [Category* C] {x y₁ y₂ : C}
    {φ₁ : x ⟶ y₁} {φ₂ : x ⟶ y₂} :
    (⟨y₁, φ₁⟩ : Σ z : C, (x ⟶ z)) = ⟨y₂, φ₂⟩ ↔
      ∃ hy : y₁ = y₂, φ₁ ≫ eqToHom hy = φ₂ where
  mp := by rintro ⟨⟩; exact ⟨rfl, Category.comp_id _⟩
  mpr := by rintro ⟨rfl, hφ⟩; rw [eqToHom_refl, Category.comp_id] at hφ; subst hφ; rfl

/-- The *monodromy functor* `G ⥤ Type u₁` associated to a covariant discrete opfibration
`p : E ⥤ G`, sending each object `x : G` to its object fiber `{ e : E // p.obj e = x }` and each
morphism `u : x ⟶ y` to the unique-lift endpoint transport map
`s ↦ ⟨IsDiscreteOpfibration.liftObj p s.1 (eqToHom s.2 ≫ u), _⟩`. -/
@[implicit_reducible]
noncomputable def monodromy (p : E ⥤ G) [p.IsDiscreteOpfibration] : G ⥤ Type u₁ where
  obj x := { e : E // p.obj e = x }
  map u := ↾fun s ↦
    ⟨IsDiscreteOpfibration.liftObj p s.val (eqToHom s.property ≫ u),
     IsDiscreteOpfibration.liftObj_proj p s.val (eqToHom s.property ≫ u)⟩
  map_id x := by
    ext ⟨e, he⟩; subst he; simp
  map_comp u v := by
    ext ⟨e, he⟩; subst he; simpa using IsDiscreteOpfibration.liftObj_comp p e u v

/-- Explicit unfolding of `Functor.monodromy`. -/
lemma monodromy_def (p : E ⥤ G) [p.IsDiscreteOpfibration] :
    p.monodromy =
      { obj := fun x ↦ { e : E // p.obj e = x }
        map := fun u ↦ ↾fun s ↦
          ⟨IsDiscreteOpfibration.liftObj p s.val (eqToHom s.property ≫ u),
           IsDiscreteOpfibration.liftObj_proj p s.val (eqToHom s.property ≫ u)⟩
        map_id := p.monodromy.map_id
        map_comp := p.monodromy.map_comp } := rfl

@[simp, grind =]
lemma monodromy_obj (p : E ⥤ G) [p.IsDiscreteOpfibration] (x : G) :
    p.monodromy.obj x = { e : E // p.obj e = x } := rfl

@[simp, grind =]
lemma monodromy_map_apply_val (p : E ⥤ G) [p.IsDiscreteOpfibration] {x y : G} (u : x ⟶ y)
    (s : { e : E // p.obj e = x }) :
    (dsimp% (p.monodromy.map u) s).val =
        IsDiscreteOpfibration.liftObj p s.val (eqToHom s.property ≫ u) := rfl

/-- Canonical identification between Mathlib's fiber type `p.Fiber x` and the subtype fiber
`{ e : E // p.obj e = x }` (`p.monodromy.obj x` when `[p.IsDiscreteOpfibration]`). -/
@[simps]
def fiberEquivSubtype (p : E ⥤ G) (x : G) :
    p.Fiber x ≃ { e : E // p.obj e = x } where
  toFun s := ⟨s.val, s.property⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma fiberEquivSubtype_def (p : E ⥤ G) (x : G) :
    p.fiberEquivSubtype x =
      { toFun := fun s ↦ ⟨s.val, s.property⟩, invFun := fun s ↦ ⟨s.val, s.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := rfl

/-- Monodromy transport along an identity morphism fixes every element of the fiber. -/
lemma monodromy_map_id_apply (p : E ⥤ G) [p.IsDiscreteOpfibration] (x : G)
    (s : { e : E // p.obj e = x }) : p.monodromy.map (𝟙 x) s = s :=
  ConcreteCategory.congr_hom (p.monodromy.map_id x) s

/-- Monodromy transport along a composite `u ≫ v` equals transport along `u` followed by `v`. -/
lemma monodromy_map_comp_apply (p : E ⥤ G) [p.IsDiscreteOpfibration] {x y z : G}
    (u : x ⟶ y) (v : y ⟶ z) (s : { e : E // p.obj e = x }) :
    p.monodromy.map (u ≫ v) s = p.monodromy.map v (p.monodromy.map u s) :=
  ConcreteCategory.congr_hom (p.monodromy.map_comp u v) s

/-- Any hom-lift `φ : e ⟶ e'` over `u : x ⟶ y` transports `⟨e, hx⟩` to `⟨e', hy⟩` under
`p.monodromy.map u`. -/
lemma eq_monodromy_map_of_isHomLift (p : E ⥤ G) [p.IsDiscreteOpfibration]
    {x y : G} {e e' : E} (hx : p.obj e = x) (hy : p.obj e' = y)
    (u : x ⟶ y) (φ : e ⟶ e') [p.IsHomLift u φ] :
    p.monodromy.map u ⟨e, hx⟩ = ⟨e', hy⟩ :=
  Subtype.ext (IsDiscreteOpfibration.eq_liftObj_of_isHomLift p (eqToHom hx ≫ u) φ).symm

@[simp, grind =]
lemma monodromy_map_map_self (p : E ⥤ G) [p.IsDiscreteOpfibration] {e e' : E} (φ : e ⟶ e') :
    (dsimp% p.monodromy.map (p.map φ) ⟨e, rfl⟩) = ⟨e', rfl⟩ :=
  eq_monodromy_map_of_isHomLift p rfl rfl (p.map φ) φ

/-- The *outward star map* at `e : E` of a functor `p : E ⥤ G`, sending each outgoing pair
`⟨e', φ⟩` (`φ : e ⟶ e'`) to `⟨p.obj e', p.map φ⟩`. -/
def outwardStar (p : E ⥤ G) (e : E) :
    (Σ e' : E, (e ⟶ e')) → (Σ y : G, (p.obj e ⟶ y)) :=
  fun ⟨e', φ⟩ ↦ ⟨p.obj e', p.map φ⟩

lemma outwardStar_def (p : E ⥤ G) (e : E) :
    p.outwardStar e = fun ⟨e', φ⟩ ↦ ⟨p.obj e', p.map φ⟩ := rfl

@[simp, grind =]
lemma outwardStar_apply_fst (p : E ⥤ G) (e : E) (s : Σ e' : E, (e ⟶ e')) :
    (p.outwardStar e s).1 = p.obj s.1 := rfl

@[simp, grind =]
lemma outwardStar_apply_snd (p : E ⥤ G) (e : E) (s : Σ e' : E, (e ⟶ e')) :
    (p.outwardStar e s).2 = p.map s.2 := rfl

/-- A functor `p : E ⥤ G` between arbitrary categories is a discrete opfibration if and only if
for every object `e : E`, the outward star map `p.outwardStar e` is bijective. -/
theorem isDiscreteOpfibration_iff_forall_bijective_outwardStar (p : E ⥤ G) :
    p.IsDiscreteOpfibration ↔ ∀ e : E, Function.Bijective (p.outwardStar e) := by
  rw [isDiscreteOpfibration_iff]
  constructor
  · intro hp e
    refine ⟨fun ⟨e₁, φ₁⟩ ⟨e₂, φ₂⟩ h ↦ ?_, fun ⟨y, u⟩ ↦ ?_⟩
    · obtain ⟨hy, hmap⟩ := sigma_target_eq_iff.mp h
      have hlift₁ : p.IsHomLift (p.map φ₂) φ₁ :=
        IsHomLift.of_commsq p (p.map φ₂) φ₁ rfl hy (by simpa using hmap)
      have hlift₂ : p.IsHomLift (p.map φ₂) φ₂ := IsHomLift.map (p := p) φ₂
      obtain ⟨_, _, huniq⟩ := hp (p.map φ₂)
      exact (huniq ⟨e₁, φ₁⟩ hlift₁).trans (huniq ⟨e₂, φ₂⟩ hlift₂).symm
    · obtain ⟨⟨e', φ⟩, hφ, _⟩ := hp u
      have : p.IsHomLift u φ := hφ
      have hy : p.obj e' = y := IsHomLift.codomain_eq p u φ
      subst hy
      have hu : u = p.map φ := IsHomLift.eq_of_isHomLift p u φ
      subst hu
      exact ⟨⟨e', φ⟩, rfl⟩
  · intro hbij e y u
    obtain ⟨⟨e', φ⟩, hφ_eq⟩ := (hbij e).surjective ⟨y, u⟩
    obtain ⟨hy, hmap⟩ := sigma_target_eq_iff.mp hφ_eq
    subst hy; rw [eqToHom_refl, Category.comp_id] at hmap; subst hmap
    refine ⟨⟨e', φ⟩, IsHomLift.map (p := p) φ, fun ⟨e'', φ'⟩ hφ' ↦ ?_⟩
    have : p.IsHomLift (p.map φ) φ' := hφ'
    have hy' : p.obj e'' = p.obj e' := IsHomLift.codomain_eq p (p.map φ) φ'
    have hfac : p.map φ' = p.map φ ≫ eqToHom hy'.symm := by
      simpa using IsHomLift.fac' p (p.map φ) φ'
    exact (hbij e).injective (sigma_target_eq_iff.mpr ⟨hy', by simp [hfac]⟩)

/-- Between categories in which every morphism is invertible (`[IsGroupoid E] [IsGroupoid G]`), a
functor `p : E ⥤ G` is a covariant discrete opfibration if and only if it is a contravariant
discrete fibration. -/
theorem isDiscreteOpfibration_iff_isDiscreteFibration (p : E ⥤ G)
    [IsGroupoid E] [IsGroupoid G] :
    p.IsDiscreteOpfibration ↔ p.IsDiscreteFibration where
  mp hp := by
    refine IsDiscreteFibration.of_exists_unique ?_ ?_
    · intro x R f
      let ψ : x ⟶ IsDiscreteOpfibration.liftObj p x (CategoryTheory.inv f) :=
        IsDiscreteOpfibration.liftHom p x (CategoryTheory.inv f)
      exact ⟨_, CategoryTheory.inv ψ, by
        simpa using (inferInstance :
          p.IsHomLift (CategoryTheory.inv (CategoryTheory.inv f)) (CategoryTheory.inv ψ))⟩
    · intro x y₁ y₂ R f φ₁ φ₂ h₁ h₂
      have : p.IsHomLift f φ₁ := h₁; have : p.IsHomLift f φ₂ := h₂
      obtain ⟨hy, hcomp⟩ :=
        @IsDiscreteOpfibration.eq_of_isHomLift _ _ _ _ p hp _ _ _ _
          (CategoryTheory.inv f) (CategoryTheory.inv φ₁) (CategoryTheory.inv φ₂)
          inferInstance inferInstance
      subst hy; rw [eqToHom_refl, Category.comp_id] at hcomp
      exact ⟨rfl, by simpa using IsIso.inv_eq_inv.mp hcomp⟩
  mpr hf := by
    refine IsDiscreteOpfibration.of_exists_unique ?_ ?_
    · intro x S u
      let ψ : IsDiscreteFibration.liftObj p x (CategoryTheory.inv u) ⟶ x :=
        IsDiscreteFibration.liftHom p x (CategoryTheory.inv u)
      exact ⟨_, CategoryTheory.inv ψ, by
        simpa using (inferInstance :
          p.IsHomLift (CategoryTheory.inv (CategoryTheory.inv u)) (CategoryTheory.inv ψ))⟩
    · intro x y₁ y₂ S u φ₁ φ₂ h₁ h₂
      have : p.IsHomLift u φ₁ := h₁; have : p.IsHomLift u φ₂ := h₂
      have hy : y₁ = y₂ :=
        @IsDiscreteFibration.domain_eq_of_isHomLift _ _ _ _ p hf _ _ _ _ _
          (CategoryTheory.inv u) (CategoryTheory.inv φ₁) (CategoryTheory.inv φ₂)
          inferInstance inferInstance
      subst hy
      have hhom : CategoryTheory.inv φ₁ = CategoryTheory.inv φ₂ :=
        @IsDiscreteFibration.hom_ext_of_isHomLift _ _ _ _ p hf _ _ _ _
          (CategoryTheory.inv u) (CategoryTheory.inv φ₁) (CategoryTheory.inv φ₂)
          inferInstance inferInstance
      exact ⟨rfl, by simpa using IsIso.inv_eq_inv.mp hhom⟩

/-- Every invertible morphism `u : x ⟶ y` in `G` (in particular every morphism when `G` is a
groupoid) induces a bijection `p.monodromyEquiv u` between the fibers of `p` over `x` and `y` with
inverse `p.monodromy.map (inv u)`. -/
@[simps]
noncomputable def monodromyEquiv (p : E ⥤ G) [p.IsDiscreteOpfibration] {x y : G}
    (u : x ⟶ y) [IsIso u] :
    { e : E // p.obj e = x } ≃ { e : E // p.obj e = y } where
  toFun := p.monodromy.map u
  invFun := p.monodromy.map (CategoryTheory.inv u)
  left_inv s := by rw [← monodromy_map_comp_apply, IsIso.hom_inv_id, monodromy_map_id_apply]
  right_inv t := by rw [← monodromy_map_comp_apply, IsIso.inv_hom_id, monodromy_map_id_apply]

lemma monodromyEquiv_def (p : E ⥤ G) [p.IsDiscreteOpfibration] {x y : G}
    (u : x ⟶ y) [IsIso u] :
    p.monodromyEquiv u =
      { toFun := p.monodromy.map u, invFun := p.monodromy.map (CategoryTheory.inv u)
        left_inv := (p.monodromyEquiv u).left_inv
        right_inv := (p.monodromyEquiv u).right_inv } := rfl

@[simp, grind =]
lemma monodromyEquiv_refl (p : E ⥤ G) [p.IsDiscreteOpfibration] (x : G) :
    p.monodromyEquiv (𝟙 x) = Equiv.refl _ := by ext; simp

@[simp, grind =]
lemma monodromyEquiv_trans (p : E ⥤ G) [p.IsDiscreteOpfibration] {x y z : G}
    (u : x ⟶ y) (v : y ⟶ z) [IsIso u] [IsIso v] :
    (p.monodromyEquiv u).trans (p.monodromyEquiv v) = p.monodromyEquiv (u ≫ v) := by ext; simp

/-- Over a preconnected groupoid `G`, any discrete opfibration `p : E ⥤ G` from a nonempty domain
`E` is surjective on objects. -/
theorem obj_surjective_of_isPreconnected (p : E ⥤ G) [p.IsDiscreteOpfibration]
    [IsGroupoid G] [IsPreconnected G] [Nonempty E] :
    Function.Surjective p.obj := by
  let gG : Groupoid G := Groupoid.ofIsGroupoid
  intro y
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨u⟩ := nonempty_hom_of_preconnected_groupoid (p.obj e₀) y
  exact ⟨(p.monodromy.map u ⟨e₀, rfl⟩).val, (p.monodromy.map u ⟨e₀, rfl⟩).property⟩

/-- Over a preconnected groupoid `G`, all fibers of a discrete opfibration `p : E ⥤ G` have equal
cardinalities (`Cardinal.mk`). -/
theorem cardinal_mk_monodromy_obj_eq (p : E ⥤ G) [p.IsDiscreteOpfibration]
    [IsGroupoid G] [IsPreconnected G] (x y : G) :
    Cardinal.mk (p.monodromy.obj x) = Cardinal.mk (p.monodromy.obj y) := by
  let gG : Groupoid G := Groupoid.ofIsGroupoid
  obtain ⟨u⟩ := nonempty_hom_of_preconnected_groupoid x y
  exact Cardinal.mk_congr (p.monodromyEquiv u)

/-- Over a preconnected groupoid `G`, all fibers of a discrete opfibration `p : E ⥤ G` have equal
finite cardinalities (`Nat.card`). -/
theorem nat_card_monodromy_obj_eq (p : E ⥤ G) [p.IsDiscreteOpfibration]
    [IsGroupoid G] [IsPreconnected G] (x y : G) :
    Nat.card (p.monodromy.obj x) = Nat.card (p.monodromy.obj y) := by
  let gG : Groupoid G := Groupoid.ofIsGroupoid
  obtain ⟨u⟩ := nonempty_hom_of_preconnected_groupoid x y
  exact Nat.card_congr (p.monodromyEquiv u)

/-- Left action of the endomorphism monoid `End x` (`r * r' = r'.asHom ≫ r.asHom`) on the fiber
`{ e : E // p.obj e = x }` via `r • s = p.monodromy.map r.asHom s`. -/
@[instance_reducible]
noncomputable def mulActionEndMonodromy (p : E ⥤ G) [p.IsDiscreteOpfibration] (x : G) :
    MulAction (End x) { e : E // p.obj e = x } where
  smul r s := p.monodromy.map r.asHom s
  one_smul s := monodromy_map_id_apply p x s
  mul_smul r₁ r₂ s := monodromy_map_comp_apply p r₂.asHom r₁.asHom s

/-- Typeclass instance for the left monodromy action of `End x` on `{ e : E // p.obj e = x }`. -/
noncomputable instance instMulActionEndMonodromy (p : E ⥤ G) [p.IsDiscreteOpfibration] (x : G) :
    MulAction (End x) { e : E // p.obj e = x } :=
  mulActionEndMonodromy p x

@[simp, grind =]
lemma end_smul_monodromy_apply (p : E ⥤ G) [p.IsDiscreteOpfibration] {x : G}
    (r : End x) (s : { e : E // p.obj e = x }) :
    r • s = p.monodromy.map r.asHom s := rfl

end MonodromyAndStars

section GroupoidCoveringProperties

variable {C : Type u₃} [Category.{v₃} C] [IsGroupoid C]
variable {E : Type u₁} [Groupoid.{v₁} E] {G : Type u₂} [Groupoid.{v₂} G]

/-- Every covering morphism `p : E ⥤ G` of groupoids induces an injective group homomorphism
`p.mapVertexGroup e : (e ⟶ e) →* (p.obj e ⟶ p.obj e)` on vertex groups at every `e : E`. -/
theorem mapVertexGroup_injective (p : E ⥤ G) [p.IsDiscreteOpfibration] (e : E) :
    Function.Injective (p.mapVertexGroup e) :=
  (IsDiscreteOpfibration.faithful p).map_injective

/-- Left action of the opposite vertex group `(x ⟶ x)ᵐᵒᵖ` (`γ * δ = op (δ.unop ≫ γ.unop)`) on the
fiber `{ e : E // p.obj e = x }` via `γ • s = p.monodromy.map γ.unop s`. -/
@[instance_reducible]
noncomputable def mulActionVertexGroupOpMonodromy
    (p : E ⥤ G) [p.IsDiscreteOpfibration] (x : G) :
    MulAction (x ⟶ x)ᵐᵒᵖ { e : E // p.obj e = x } where
  smul γ s := p.monodromy.map γ.unop s
  one_smul s := monodromy_map_id_apply p x s
  mul_smul γ₁ γ₂ s := monodromy_map_comp_apply p γ₂.unop γ₁.unop s

/-- Typeclass instance for the left monodromy action of `(x ⟶ x)ᵐᵒᵖ` on
`{ e : E // p.obj e = x }`. -/
noncomputable instance instMulActionVertexGroupOpMonodromy
    (p : E ⥤ G) [p.IsDiscreteOpfibration] (x : G) :
    MulAction (x ⟶ x)ᵐᵒᵖ { e : E // p.obj e = x } :=
  mulActionVertexGroupOpMonodromy p x

@[simp, grind =]
lemma vertexGroupOp_smul_monodromy_apply (p : E ⥤ G) [p.IsDiscreteOpfibration] {x : G}
    (γ : (x ⟶ x)ᵐᵒᵖ) (s : { e : E // p.obj e = x }) :
    γ • s = p.monodromy.map γ.unop s := rfl

/-- A loop `γ : p.obj e ⟶ p.obj e` fixes `⟨e, rfl⟩` under monodromy transport if and only if `γ`
lies in the image subgroup `(p.mapVertexGroup e).range` of the vertex group at `e`. -/
theorem monodromy_map_self_eq_self_iff (p : E ⥤ G) [p.IsDiscreteOpfibration]
    (e : E) (γ : p.obj e ⟶ p.obj e) :
    p.monodromy.map γ ⟨e, rfl⟩ = ⟨e, rfl⟩ ↔ γ ∈ (p.mapVertexGroup e).range where
  mp h := by
    have hv := (monodromy_map_apply_val p γ ⟨e, rfl⟩).symm.trans (congrArg Subtype.val h)
    rw [eqToHom_refl, Category.id_comp] at hv
    let φ : e ⟶ e := IsDiscreteOpfibration.liftHom p e γ ≫ eqToHom hv
    have : p.IsHomLift γ φ := inferInstance
    exact ⟨φ, (IsHomLift.eq_of_isHomLift p γ φ).symm⟩
  mpr := by rintro ⟨φ, rfl⟩; exact monodromy_map_map_self p φ

/-- Under the left monodromy action of `End (p.obj e)`, the stabilizer of `⟨e, rfl⟩` equals the
image subgroup `(p.mapEnd e).range` of `p.mapEnd e : End e →* End (p.obj e)`. -/
theorem stabilizer_end_monodromy_eq_range_mapEnd (p : E ⥤ G) [p.IsDiscreteOpfibration] (e : E) :
    MulAction.stabilizer (End (p.obj e)) (⟨e, rfl⟩ : { e' : E // p.obj e' = p.obj e }) =
      (p.mapEnd e).range := by
  ext r
  rw [MulAction.mem_stabilizer_iff, end_smul_monodromy_apply, monodromy_map_self_eq_self_iff]
  constructor
  · rintro ⟨φ, hφ⟩; exact ⟨.of φ, End.ext hφ⟩
  · rintro ⟨φ, rfl⟩; exact ⟨φ.asHom, rfl⟩

/-- Under the left monodromy action of `(p.obj e ⟶ p.obj e)ᵐᵒᵖ`, the stabilizer of `⟨e, rfl⟩`
equals the opposite subgroup `(p.mapVertexGroup e).range.op`. -/
theorem stabilizer_vertexGroupOp_monodromy_eq_op_range
    (p : E ⥤ G) [p.IsDiscreteOpfibration] (e : E) :
    MulAction.stabilizer (p.obj e ⟶ p.obj e)ᵐᵒᵖ
        (⟨e, rfl⟩ : { e' : E // p.obj e' = p.obj e }) =
      (p.mapVertexGroup e).range.op := by
  ext γ
  rw [MulAction.mem_stabilizer_iff, vertexGroupOp_smul_monodromy_apply,
    monodromy_map_self_eq_self_iff, Subgroup.mem_op]

/-- When the total groupoid `E` is preconnected, the monodromy action of `End (p.obj e)` on the
fiber `{ e' : E // p.obj e' = p.obj e }` is pretransitive (hence transitive since `⟨e, rfl⟩`
inhabits the fiber). -/
theorem isPretransitive_end_monodromy (p : E ⥤ G) [p.IsDiscreteOpfibration]
    [IsPreconnected E] (e : E) :
    MulAction.IsPretransitive (End (p.obj e)) { e' : E // p.obj e' = p.obj e } where
  exists_smul_eq := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    obtain ⟨α⟩ := nonempty_hom_of_preconnected_groupoid e₁ e₂
    let γ : p.obj e ⟶ p.obj e := eqToHom he₁.symm ≫ p.map α ≫ eqToHom he₂
    have : p.IsHomLift γ α := IsHomLift.of_fac p γ α he₁ he₂ rfl
    exact ⟨.of γ, eq_monodromy_map_of_isHomLift p he₁ he₂ γ α⟩

/-- Orbit–stabilizer bijection identifying the coset space
`End (p.obj e) ⧸ MulAction.stabilizer (End (p.obj e)) ⟨e, rfl⟩` with the fiber
`{ e' : E // p.obj e' = p.obj e }` whenever `E` is preconnected. -/
noncomputable def quotientStabilizerEndEquivMonodromyObj (p : E ⥤ G) [p.IsDiscreteOpfibration]
    [IsPreconnected E] (e : E) :
    End (p.obj e) ⧸ MulAction.stabilizer (End (p.obj e))
        (⟨e, rfl⟩ : { e' : E // p.obj e' = p.obj e }) ≃
      { e' : E // p.obj e' = p.obj e } := by
  have htrans := isPretransitive_end_monodromy p e
  exact (MulAction.orbitEquivQuotientStabilizer (End (p.obj e))
    (⟨e, rfl⟩ : { e' : E // p.obj e' = p.obj e })).symm.trans
    ((Set.equivOfEq (MulAction.orbit_eq_univ (End (p.obj e))
      (⟨e, rfl⟩ : { e' : E // p.obj e' = p.obj e }))).trans (Equiv.Set.univ _))

@[simp, grind =]
lemma quotientStabilizerEndEquivMonodromyObj_mk (p : E ⥤ G) [p.IsDiscreteOpfibration]
    [IsPreconnected E] (e : E) (r : End (p.obj e)) :
    p.quotientStabilizerEndEquivMonodromyObj e (QuotientGroup.mk r) =
      p.monodromy.map r.asHom ⟨e, rfl⟩ := rfl

/-- **Unique functor lifting for covering morphisms.** Let `p : E ⥤ G` be a covering morphism of
groupoids and let `C` be a groupoid with an object `c₀ : C` admitting a morphism to every object of
`C`. Any two lifts `L₁, L₂ : C ⥤ E` satisfying `L₁ ⋙ p = F`, `L₂ ⋙ p = F`, and
`L₁.obj c₀ = L₂.obj c₀` are equal. -/
theorem lift_eq_of_isDiscreteOpfibration (p : E ⥤ G) [p.IsDiscreteOpfibration]
    {F : C ⥤ G} {c₀ : C} (hconn : ∀ c : C, Nonempty (c₀ ⟶ c))
    {L₁ L₂ : C ⥤ E} (hL₁ : L₁ ⋙ p = F) (hL₂ : L₂ ⋙ p = F)
    (hc₀ : L₁.obj c₀ = L₂.obj c₀) : L₁ = L₂ := by
  have hlift : ∀ {a b : C} (u : a ⟶ b), p.IsHomLift (F.map u) (L₁.map u) ∧
      p.IsHomLift (F.map u) (L₂.map u) := fun u ↦
    ⟨IsHomLift.of_commsq p (F.map u) (L₁.map u) (Functor.congr_obj hL₁ _) (Functor.congr_obj hL₁ _)
      (by simpa using (eqToIso hL₁).hom.naturality u),
     IsHomLift.of_commsq p (F.map u) (L₂.map u) (Functor.congr_obj hL₂ _) (Functor.congr_obj hL₂ _)
      (by simpa using (eqToIso hL₂).hom.naturality u)⟩
  have h_from_c₀ : ∀ {c : C} (f : c₀ ⟶ c),
      ∃ hc : L₁.obj c = L₂.obj c, L₁.map f ≫ eqToHom hc = eqToHom hc₀ ≫ L₂.map f := fun f ↦ by
    have := (hlift f).1; have := (hlift f).2
    exact IsDiscreteOpfibration.eq_of_isHomLift p
      (eqToHom (Functor.congr_obj hL₁ c₀) ≫ F.map f) (L₁.map f) (eqToHom hc₀ ≫ L₂.map f)
  have hobj : ∀ c : C, L₁.obj c = L₂.obj c := fun c ↦ let ⟨f⟩ := hconn c; (h_from_c₀ f).1
  refine Functor.ext hobj (fun c d g ↦ ?_)
  obtain ⟨f⟩ := hconn c
  have hf := (h_from_c₀ f).2
  have hfg := (h_from_c₀ (f ≫ g)).2
  rw [L₁.map_comp, L₂.map_comp] at hfg
  have hcancel : L₁.map g ≫ eqToHom (hobj d) = eqToHom (hobj c) ≫ L₂.map g :=
    (cancel_epi (L₁.map f)).mp <| by
      rw [← Category.assoc, hfg, ← Category.assoc (eqToHom hc₀), ← hf, Category.assoc]
  calc
    L₁.map g = (L₁.map g ≫ eqToHom (hobj d)) ≫ eqToHom (hobj d).symm := by simp
    _ = (eqToHom (hobj c) ≫ L₂.map g) ≫ eqToHom (hobj d).symm := by rw [hcancel]
    _ = eqToHom (hobj c) ≫ L₂.map g ≫ eqToHom (hobj d).symm := Category.assoc _ _ _

/-- **Existence criterion for functor lifts along a covering morphism.** Given a covering morphism
`p : E ⥤ G` of groupoids, a groupoid `C` with basepoint `c₀ : C` admitting a morphism to every
object of `C`, a functor `F : C ⥤ G`, and a basepoint lift `e₀ : E` with
`he₀ : p.obj e₀ = F.obj c₀`, a lift `L : C ⥤ E` with `L ⋙ p = F` and `L.obj c₀ = e₀` exists if
and only if for every loop `γ : c₀ ⟶ c₀`,
`eqToHom he₀ ≫ F.map γ ≫ eqToHom he₀.symm ∈ (p.mapVertexGroup e₀).range`. -/
theorem exists_lift_of_isDiscreteOpfibration_iff (p : E ⥤ G) [p.IsDiscreteOpfibration]
    (F : C ⥤ G) (c₀ : C) (hconn : ∀ c : C, Nonempty (c₀ ⟶ c))
    (e₀ : E) (he₀ : p.obj e₀ = F.obj c₀) :
    (∃ L : C ⥤ E, L ⋙ p = F ∧ L.obj c₀ = e₀) ↔
      ∀ γ : c₀ ⟶ c₀,
        eqToHom he₀ ≫ F.map γ ≫ eqToHom he₀.symm ∈ (p.mapVertexGroup e₀).range := by
  constructor
  · rintro ⟨L, hLp, hLc₀⟩ γ
    have hmap : p.map (L.map γ) =
        eqToHom (Functor.congr_obj hLp c₀) ≫ F.map γ ≫ eqToHom (Functor.congr_obj hLp c₀).symm :=
      Functor.congr_hom hLp γ
    refine ⟨eqToHom hLc₀.symm ≫ L.map γ ≫ eqToHom hLc₀, ?_⟩
    simp [eqToHom_map, hmap]
  · intro hloop
    classical
    let τ : ∀ c : C, c₀ ⟶ c := fun c ↦ if h : c = c₀ then eqToHom h.symm else (hconn c).some
    have hτ₀ : τ c₀ = 𝟙 c₀ := by simp [τ]
    let yObj : C → E := fun c ↦ IsDiscreteOpfibration.liftObj p e₀ (eqToHom he₀ ≫ F.map (τ c))
    let τLift : ∀ c : C, e₀ ⟶ yObj c :=
      fun c ↦ IsDiscreteOpfibration.liftHom p e₀ (eqToHom he₀ ≫ F.map (τ c))
    have hy₀ : yObj c₀ = e₀ := by
      dsimp [yObj]; rw [hτ₀, F.map_id, Category.comp_id]
      have : p.IsHomLift (eqToHom he₀) (𝟙 e₀) := IsHomLift.id_lift_eqToHom_domain he₀ rfl
      exact (IsDiscreteOpfibration.eq_liftObj_of_isHomLift p (eqToHom he₀) (𝟙 e₀)).symm
    have hy_proj : ∀ c : C, p.obj (yObj c) = F.obj c :=
      fun c ↦ IsDiscreteOpfibration.liftObj_proj p e₀ (eqToHom he₀ ≫ F.map (τ c))
    have hτ_map : ∀ c : C,
        p.map (τLift c) = eqToHom he₀ ≫ F.map (τ c) ≫ eqToHom (hy_proj c).symm :=
      fun c ↦ by simpa using IsHomLift.fac' p (eqToHom he₀ ≫ F.map (τ c)) (τLift c)
    let loopHom : ∀ c d : C, (c ⟶ d) → (e₀ ⟶ e₀) := fun c d g ↦
      Classical.choose (hloop (τ c ≫ g ≫ CategoryTheory.inv (τ d)))
    have hloop_spec : ∀ {c d : C} (g : c ⟶ d),
        p.map (loopHom c d g) =
          eqToHom he₀ ≫ F.map (τ c ≫ g ≫ CategoryTheory.inv (τ d)) ≫ eqToHom he₀.symm :=
      fun g ↦ Classical.choose_spec (hloop (τ _ ≫ g ≫ CategoryTheory.inv (τ _)))
    let mapG : ∀ c d : C, (c ⟶ d) → (yObj c ⟶ yObj d) :=
      fun c d g ↦ CategoryTheory.inv (τLift c) ≫ loopHom c d g ≫ τLift d
    have hmapG_proj : ∀ {c d : C} (g : c ⟶ d),
        p.map (mapG c d g) = eqToHom (hy_proj c) ≫ F.map g ≫ eqToHom (hy_proj d).symm := by
      intro c d g
      have hinv_c : p.map (CategoryTheory.inv (τLift c)) =
          eqToHom (hy_proj c) ≫ F.map (CategoryTheory.inv (τ c)) ≫ eqToHom he₀.symm := by
        rw [Functor.map_inv]
        apply IsIso.inv_eq_of_hom_inv_id
        rw [hτ_map c]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          ← F.map_comp_assoc, IsIso.hom_inv_id, F.map_id, eqToHom_trans]
      dsimp [mapG]
      rw [p.map_comp, p.map_comp, hinv_c, hloop_spec g, hτ_map d]
      simp only [F.map_comp, Functor.map_inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, IsIso.inv_hom_id_assoc]
    have hp_faith : p.Faithful := IsDiscreteOpfibration.faithful p
    let L₀ : C ⥤ E :=
      { obj := yObj
        map := fun {a b} g ↦ mapG a b g
        map_id := fun a ↦ hp_faith.map_injective (by rw [hmapG_proj, p.map_id]; simp)
        map_comp := fun f g ↦ hp_faith.map_injective (by
          rw [hmapG_proj, p.map_comp, hmapG_proj, hmapG_proj]; simp) }
    exact ⟨L₀, Functor.ext hy_proj (fun _ _ g ↦ hmapG_proj g), hy₀⟩

/-- Unique existence (`∃!`) formulation of the functor lifting criterion along a covering morphism
of groupoids. -/
theorem existsUnique_lift_of_isDiscreteOpfibration_iff (p : E ⥤ G) [p.IsDiscreteOpfibration]
    (F : C ⥤ G) (c₀ : C) (hconn : ∀ c : C, Nonempty (c₀ ⟶ c))
    (e₀ : E) (he₀ : p.obj e₀ = F.obj c₀) :
    (∃! L : C ⥤ E, L ⋙ p = F ∧ L.obj c₀ = e₀) ↔
      ∀ γ : c₀ ⟶ c₀,
        eqToHom he₀ ≫ F.map γ ≫ eqToHom he₀.symm ∈ (p.mapVertexGroup e₀).range where
  mp := fun ⟨L, hL, _⟩ ↦
    (exists_lift_of_isDiscreteOpfibration_iff p F c₀ hconn e₀ he₀).mp ⟨L, hL⟩
  mpr hloop := by
    obtain ⟨L, hLp, hLc₀⟩ :=
      (exists_lift_of_isDiscreteOpfibration_iff p F c₀ hconn e₀ he₀).mpr hloop
    exact ⟨L, ⟨hLp, hLc₀⟩, fun L' ⟨hL'p, hL'c₀⟩ ↦
      lift_eq_of_isDiscreteOpfibration p hconn hL'p hLp (hL'c₀.trans hLc₀.symm)⟩

/-- Subgroup-inclusion specialization of `exists_lift_of_isDiscreteOpfibration_iff` when `C` carries
a `Groupoid` structure (`(F.mapVertexGroup c₀).range.map ... ≤ (p.mapVertexGroup e₀).range`). -/
theorem exists_lift_of_isDiscreteOpfibration_eq_iff {D : Type u₃} [Groupoid.{v₃} D]
    (p : E ⥤ G) [p.IsDiscreteOpfibration] (F : D ⥤ G) (c₀ : D)
    (hconn : ∀ c : D, Nonempty (c₀ ⟶ c)) (e₀ : E) (he₀ : p.obj e₀ = F.obj c₀) :
    (∃ L : D ⥤ E, L ⋙ p = F ∧ L.obj c₀ = e₀) ↔
      (F.mapVertexGroup c₀).range.map (Groupoid.vertexGroupIsomOfMap (eqToHom he₀.symm)).toMonoidHom
        ≤ (p.mapVertexGroup e₀).range := by
  rw [exists_lift_of_isDiscreteOpfibration_iff p F c₀ hconn e₀ he₀]
  constructor
  · rintro hloop _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    simpa using hloop γ
  · intro hle γ
    have hmem : (Groupoid.vertexGroupIsomOfMap (eqToHom he₀.symm)) (F.map γ) ∈
        (F.mapVertexGroup c₀).range.map
          (Groupoid.vertexGroupIsomOfMap (eqToHom he₀.symm)).toMonoidHom :=
      ⟨F.map γ, ⟨γ, rfl⟩, rfl⟩
    simpa using hle hmem

end GroupoidCoveringProperties

end Functor

namespace Functor.Elements

section AnyUniverse

variable {C : Type u₁} [Category.{v₁} C] (F : C ⥤ Type w)

/-- For any functor `F : C ⥤ Type w` on an arbitrary category `C`, the forgetful projection
`Functor.Elements.π F : F.Elements ⥤ C` from the category of elements is a discrete opfibration. -/
instance instIsDiscreteOpfibrationπ : (π F).IsDiscreteOpfibration := by
  refine Functor.IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro x S u
    exact ⟨F.elementsMk S (F.map u x.val), homMk u rfl,
      IsHomLift.map (p := π F) (homMk (x := x) (y := F.elementsMk S (F.map u x.val)) u rfl)⟩
  · intro x y₁ y₂ S u φ₁ φ₂ h₁ h₂
    have hy₁ : y₁.obj = S := @IsHomLift.codomain_eq _ _ _ _ (π F) _ _ _ _ u φ₁ h₁
    have hy₂ : y₂.obj = S := @IsHomLift.codomain_eq _ _ _ _ (π F) _ _ _ _ u φ₂ h₂
    have hφ₁ : φ₁.hom = u ≫ eqToHom hy₁.symm := by
      simpa using @IsHomLift.fac' _ _ _ _ (π F) _ _ _ _ u φ₁ h₁
    have hφ₂ : φ₂.hom = u ≫ eqToHom hy₂.symm := by
      simpa using @IsHomLift.fac' _ _ _ _ (π F) _ _ _ _ u φ₂ h₂
    have hy : y₁ = y₂ := ext y₁ y₂ (hy₁.trans hy₂.symm) <| by
      rw [← φ₁.map_val, ← φ₂.map_val, hφ₁, hφ₂, F.map_comp, F.map_comp,
        types_comp_apply, types_comp_apply, ← types_comp_apply (F.map (eqToHom hy₁.symm)),
        ← F.map_comp, eqToHom_trans]
    subst hy
    exact ⟨rfl, hom_ext (by simpa using hφ₁.trans hφ₂.symm)⟩

/-- Natural isomorphism `(π F).monodromy ≅ F ⋙ uliftFunctor.{u₁}` for a functor `F : C ⥤ Type w`
with `C : Type u₁` in an arbitrary universe `w`. -/
noncomputable def monodromyπIsoULift : (π F).monodromy ≅ F ⋙ uliftFunctor.{u₁} :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso
      { toFun := fun s ↦ ULift.up (F.map (eqToHom s.property) s.val.val)
        invFun := fun v ↦ ⟨F.elementsMk X v.down, rfl⟩
        left_inv := fun ⟨⟨v⟩, hX⟩ ↦ by
          change (π F).obj (F.elementsMk _ v) = X at hX; dsimp at hX; subst hX; simp
        right_inv := fun ⟨v⟩ ↦ by simp })
    (fun {X Y} u ↦ by
      ext ⟨z, hz⟩; subst hz
      let tgt : F.Elements := F.elementsMk Y (F.map u z.val)
      let φ : z ⟶ tgt := homMk u rfl
      have : (π F).IsHomLift u φ := IsHomLift.map (p := π F) φ
      simp [Functor.eq_monodromy_map_of_isHomLift (π F) rfl rfl u φ, tgt])

@[simp, grind =]
lemma monodromyπIsoULift_hom_app_apply (X : C) (s : { z : F.Elements // z.obj = X }) :
    (dsimp% (monodromyπIsoULift F).hom.app X s) =
        ULift.up (F.map (eqToHom s.property) s.val.val) := rfl

@[simp, grind =]
lemma monodromyπIsoULift_inv_app_apply (X : C) (v : ULift.{u₁} (F.obj X)) :
    (dsimp% (monodromyπIsoULift F).inv.app X v) = ⟨F.elementsMk X v.down, rfl⟩ := rfl

end AnyUniverse

section DominantUniverse

variable {C : Type u₁} [Category.{v₁} C] (F : C ⥤ Type (max u₁ w))

/-- Natural isomorphism `(π F).monodromy ≅ F` identifying the monodromy functor of the category-of-
elements projection `π F : F.Elements ⥤ C` with `F` itself via fiber evaluation
`s ↦ F.map (eqToHom s.2) s.1.val`. -/
@[simps! hom_app inv_app]
noncomputable def monodromyπIso : (π F).monodromy ≅ F :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso
      { toFun := fun s ↦ F.map (eqToHom s.property) s.val.val
        invFun := fun v ↦ ⟨F.elementsMk X v, rfl⟩
        left_inv := fun ⟨⟨v⟩, hX⟩ ↦ by
          change (π F).obj (F.elementsMk _ v) = X at hX; dsimp at hX; subst hX; simp
        right_inv := fun v ↦ by simp })
    (fun {X Y} u ↦ by
      ext ⟨z, hz⟩; subst hz
      let tgt : F.Elements := F.elementsMk Y (F.map u z.val)
      let φ : z ⟶ tgt := homMk u rfl
      have : (π F).IsHomLift u φ := IsHomLift.map (p := π F) φ
      simp [Functor.eq_monodromy_map_of_isHomLift (π F) rfl rfl u φ, tgt])

/-- Evaluating the forward map of `monodromyπIso F` on the canonical element
`⟨F.elementsMk X v, rfl⟩` recovers `v : F.obj X`. -/
@[grind =]
lemma monodromyπIso_hom_app_mk (X : C) (v : F.obj X) :
    (monodromyπIso F).hom.app X ⟨F.elementsMk X v, rfl⟩ = v := by simp

end DominantUniverse

end Functor.Elements

namespace Functor

section ElementsMonodromyEquivalence

variable {E : Type u₁} [Category.{v₁} E] {C : Type u₂} [Category.{v₂} C]

private lemma elements_eqToHom_hom {F : C ⥤ Type w} {x y : F.Elements} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h; rfl

/-- Canonical comparison functor `E ⥤ p.monodromy.Elements` over `C` for a discrete opfibration
`p : E ⥤ C`, sending `e` to `(p.obj e, ⟨e, rfl⟩)` and `φ : e ⟶ e'` to `p.map φ`. -/
@[simps]
noncomputable def toElementsMonodromy (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    E ⥤ p.monodromy.Elements where
  obj e := p.monodromy.elementsMk (p.obj e) ⟨e, rfl⟩
  map φ := Functor.Elements.homMk (p.map φ) (p.monodromy_map_map_self φ)

lemma toElementsMonodromy_def (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.toElementsMonodromy =
      { obj := fun e ↦ p.monodromy.elementsMk (p.obj e) ⟨e, rfl⟩
        map := fun φ ↦ Functor.Elements.homMk (p.map φ) (p.monodromy_map_map_self φ) } := rfl

private lemma map_liftHom_fromElements (p : E ⥤ C) [p.IsDiscreteOpfibration]
    {z₁ z₂ : p.monodromy.Elements} (f : z₁ ⟶ z₂) :
    p.map (IsDiscreteOpfibration.liftHom p z₁.val.val (eqToHom z₁.val.property ≫ f.hom) ≫
      eqToHom ((monodromy_map_apply_val p f.hom z₁.val).symm.trans
        (congrArg Subtype.val f.map_val))) =
      eqToHom z₁.val.property ≫ f.hom ≫ eqToHom z₂.val.property.symm := by
  have hlift : p.IsHomLift f.hom
      (IsDiscreteOpfibration.liftHom p z₁.val.val (eqToHom z₁.val.property ≫ f.hom)) := by
    have := IsDiscreteOpfibration.instIsHomLiftLiftHom p z₁.val.val
        (eqToHom z₁.val.property ≫ f.hom)
    exact (IsHomLift.lift_eqToHom_comp_iff p f.hom _ z₁.val.property).mp this
  rw [p.map_comp, @IsHomLift.fac' _ _ _ _ p _ _ _ _ f.hom _ hlift, eqToHom_map]
  simp

/-- Strict inverse functor `p.monodromy.Elements ⥤ E` over `C` for a discrete opfibration
`p : E ⥤ C`, sending `(x, ⟨e, he⟩)` to `e` and each arrow in `p.monodromy.Elements` to its unique
`p`-lift out of `e`. -/
@[simps]
noncomputable def fromElementsMonodromy (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.monodromy.Elements ⥤ E where
  obj z := z.val.val
  map {z₁ z₂} f :=
    IsDiscreteOpfibration.liftHom p z₁.val.val (eqToHom z₁.val.property ≫ f.hom) ≫
      eqToHom ((monodromy_map_apply_val p f.hom z₁.val).symm.trans
        (congrArg Subtype.val f.map_val))
  map_id z := (IsDiscreteOpfibration.faithful p).map_injective <| by
    rw [map_liftHom_fromElements p (𝟙 z), p.map_id]; simp
  map_comp f g := (IsDiscreteOpfibration.faithful p).map_injective <| by
    rw [map_liftHom_fromElements p (f ≫ g), p.map_comp, map_liftHom_fromElements p f,
      map_liftHom_fromElements p g]; simp

lemma fromElementsMonodromy_def (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.fromElementsMonodromy =
      { obj := fun z ↦ z.val.val
        map := fun f ↦
          IsDiscreteOpfibration.liftHom p _ (eqToHom _ ≫ f.hom) ≫
            eqToHom ((monodromy_map_apply_val p f.hom _).symm.trans
              (congrArg Subtype.val f.map_val))
        map_id := p.fromElementsMonodromy.map_id
        map_comp := p.fromElementsMonodromy.map_comp } := rfl

/-- `toElementsMonodromy` commutes strictly with the base projections (`π ∘ Ψ_p = p`). -/
@[simp, grind =]
theorem toElementsMonodromy_comp_π (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.toElementsMonodromy ⋙ Functor.Elements.π p.monodromy = p := rfl

/-- `fromElementsMonodromy` commutes strictly with the base projections (`p ∘ Φ_p = π`). -/
@[simp, grind =]
theorem fromElementsMonodromy_comp (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.fromElementsMonodromy ⋙ p = Functor.Elements.π p.monodromy :=
  Functor.ext (fun z ↦ z.val.property) (fun _ _ f ↦ map_liftHom_fromElements p f)

/-- `toElementsMonodromy` followed by `fromElementsMonodromy` is strictly equal to `𝟭 E`. -/
@[simp, grind =]
theorem toElementsMonodromy_comp_fromElementsMonodromy
    (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.toElementsMonodromy ⋙ p.fromElementsMonodromy = 𝟭 E := by
  have hobj : ∀ e : E, (p.toElementsMonodromy ⋙ p.fromElementsMonodromy).obj e = (𝟭 E).obj e :=
    fun e ↦ by simp
  refine Functor.ext hobj (fun e₁ e₂ φ ↦ (IsDiscreteOpfibration.faithful p).map_injective ?_)
  have hlhs := Functor.congr_hom p.fromElementsMonodromy_comp (p.toElementsMonodromy.map φ)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    Functor.Elements.π_obj, Functor.Elements.π_map, toElementsMonodromy_map_hom, p.map_comp,
    eqToHom_map] at hlhs ⊢
  exact hlhs

/-- `fromElementsMonodromy` followed by `toElementsMonodromy` is strictly equal to
`𝟭 p.monodromy.Elements`. -/
@[simp, grind =]
theorem fromElementsMonodromy_comp_toElementsMonodromy
    (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    p.fromElementsMonodromy ⋙ p.toElementsMonodromy = 𝟭 p.monodromy.Elements := by
  have hobj : ∀ z : p.monodromy.Elements,
      (p.fromElementsMonodromy ⋙ p.toElementsMonodromy).obj z = (𝟭 p.monodromy.Elements).obj z := by
    intro ⟨⟨e, he⟩⟩
    refine Functor.Elements.ext _ _ he ?_
    subst he
    exact monodromy_map_id_apply p (p.obj e) ⟨e, rfl⟩
  refine Functor.ext hobj (fun z₁ z₂ f ↦ Functor.Elements.hom_ext ?_)
  rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, elements_eqToHom_hom,
    elements_eqToHom_hom]
  exact map_liftHom_fromElements p f

/-- Canonical categorical equivalence `E ≌ p.monodromy.Elements` between the total category of any
discrete opfibration `p : E ⥤ C` and the category of elements of its monodromy functor. -/
@[simps functor inverse]
noncomputable def elementsMonodromyEquivalence (p : E ⥤ C) [p.IsDiscreteOpfibration] :
    E ≌ p.monodromy.Elements where
  functor := p.toElementsMonodromy
  inverse := p.fromElementsMonodromy
  unitIso := eqToIso p.toElementsMonodromy_comp_fromElementsMonodromy.symm
  counitIso := eqToIso p.fromElementsMonodromy_comp_toElementsMonodromy
  functor_unitIso_comp e := by
    apply Functor.Elements.hom_ext
    simp only [Functor.comp_obj, Functor.id_obj, eqToIso.hom, eqToHom_app, eqToHom_map,
      Functor.Elements.id_hom, eqToHom_trans, eqToHom_refl]

end ElementsMonodromyEquivalence

section GrpdIsoAndCharacterization

/-- Canonical isomorphism `Grpd.of E ≅ Grpd.of p.monodromy.Elements` in `Grpd` for a covering
morphism `p : E ⥤ G` of groupoids sharing object and morphism universe levels. -/
@[simps]
noncomputable def grpdIsoElementsMonodromy {E G : Type u₁} [Groupoid.{v₁} E] [Groupoid.{v₁} G]
    (p : E ⥤ G) [p.IsDiscreteOpfibration] :
    Grpd.of E ≅ Grpd.of p.monodromy.Elements where
  hom := p.toElementsMonodromy
  inv := p.fromElementsMonodromy
  hom_inv_id := p.toElementsMonodromy_comp_fromElementsMonodromy
  inv_hom_id := p.fromElementsMonodromy_comp_toElementsMonodromy

/-- A functor `p : E ⥤ C` (with `E : Type u₁`, `C : Type u₂`) is a discrete opfibration if and only
if there exist a functor `F : C ⥤ Type u₁` and mutually inverse functors `Ψ : E ⥤ F.Elements` and
`Φ : F.Elements ⥤ E` with `Ψ ⋙ Functor.Elements.π F = p`. -/
theorem isDiscreteOpfibration_iff_exists_iso_elements {E : Type u₁} [Category.{v₁} E]
    {C : Type u₂} [Category.{v₂} C] (p : E ⥤ C) :
    p.IsDiscreteOpfibration ↔
      ∃ (F : C ⥤ Type u₁) (Ψ : E ⥤ F.Elements) (Φ : F.Elements ⥤ E),
        Ψ ⋙ Φ = 𝟭 E ∧ Φ ⋙ Ψ = 𝟭 F.Elements ∧ Ψ ⋙ Functor.Elements.π F = p where
  mp _ :=
    ⟨p.monodromy, p.toElementsMonodromy, p.fromElementsMonodromy,
     p.toElementsMonodromy_comp_fromElementsMonodromy,
     p.fromElementsMonodromy_comp_toElementsMonodromy,
     p.toElementsMonodromy_comp_π⟩
  mpr := by
    rintro ⟨F, Ψ, Φ, hΨΦ, hΦΨ, rfl⟩
    have hΨ_faith : Ψ.Faithful :=
      { map_injective := fun {x y} f₁ f₂ h ↦ by
          have h₁ := Functor.congr_hom hΨΦ f₁
          have h₂ := Functor.congr_hom hΨΦ f₂
          simp only [Functor.comp_map, Functor.id_map] at h₁ h₂
          calc
            f₁ = eqToHom (Functor.congr_obj hΨΦ x).symm ≫ Φ.map (Ψ.map f₁) ≫
                  eqToHom (Functor.congr_obj hΨΦ y) := by simp [h₁]
            _ = eqToHom (Functor.congr_obj hΨΦ x).symm ≫ Φ.map (Ψ.map f₂) ≫
                  eqToHom (Functor.congr_obj hΨΦ y) := by rw [congrArg Φ.map h]
            _ = f₂ := by simp [h₂] }
    have hΨ_opfib : Ψ.IsDiscreteOpfibration := by
      refine IsDiscreteOpfibration.of_exists_unique ?_ ?_
      · intro e z u
        let φ : e ⟶ Φ.obj z := eqToHom (Functor.congr_obj hΨΦ e).symm ≫ Φ.map u
        refine ⟨Φ.obj z, φ, IsHomLift.of_fac' Ψ u φ rfl (Functor.congr_obj hΦΨ z) ?_⟩
        dsimp [φ]
        have hnat := Functor.congr_hom hΦΨ u
        simp only [Functor.comp_map, Functor.id_map] at hnat
        rw [Ψ.map_comp, eqToHom_map, hnat]
        simp
      · intro e e₁ e₂ z u φ₁ φ₂ h₁ h₂
        have he₁ : e₁ = Φ.obj z := (Functor.congr_obj hΨΦ e₁).symm.trans
          (congrArg Φ.obj (@IsHomLift.codomain_eq _ _ _ _ Ψ _ _ _ _ u φ₁ h₁))
        have he₂ : e₂ = Φ.obj z := (Functor.congr_obj hΨΦ e₂).symm.trans
          (congrArg Φ.obj (@IsHomLift.codomain_eq _ _ _ _ Ψ _ _ _ _ u φ₂ h₂))
        cases he₁.trans he₂.symm
        refine ⟨rfl, ?_⟩
        rw [eqToHom_refl, Category.comp_id]
        exact hΨ_faith.map_injective
          ((@IsHomLift.fac' _ _ _ _ Ψ _ _ _ _ u φ₁ h₁).trans
            (@IsHomLift.fac' _ _ _ _ Ψ _ _ _ _ u φ₂ h₂).symm)
    exact inferInstance

end GrpdIsoAndCharacterization

end Functor

namespace Groupoid

/-- Parity action endomorphism monoid homomorphism `Multiplicative ℤ →* End Bool` sending each
integer `n` to parity toggling `b ↦ xor (decide (n % 2 ≠ 0)) b`. -/
def parityEndHom : Multiplicative ℤ →* End Bool where
  toFun g := .of (↾fun b : Bool ↦ xor (decide (g.toAdd % (2 : ℤ) ≠ 0)) b)
  map_one' := by
    ext b; change xor (decide ((1 : Multiplicative ℤ).toAdd % (2 : ℤ) ≠ 0)) b = b; simp
  map_mul' g f := by
    ext b
    change xor (decide ((g * f).toAdd % (2 : ℤ) ≠ 0)) b =
      xor (decide (g.toAdd % (2 : ℤ) ≠ 0)) (xor (decide (f.toAdd % (2 : ℤ) ≠ 0)) b)
    rw [toAdd_mul]
    rcases Int.emod_two_eq_zero_or_one g.toAdd with hg | hg <;>
      rcases Int.emod_two_eq_zero_or_one f.toAdd with hf | hf <;>
      { have hgf := Int.add_emod g.toAdd f.toAdd 2
        rw [hg, hf] at hgf
        cases b <;> simp [hg, hf, hgf] }

/-- Parity action functor `SingleObj (Multiplicative ℤ) ⥤ Type 0` sending the unique object to
`Bool` and each integer `n` to parity toggling, modeling the connected 2-sheeted covering of
`Bℤ`. -/
def parityActionFunctor : SingleObj (Multiplicative ℤ) ⥤ Type 0 :=
  SingleObj.functor parityEndHom

lemma parityActionFunctor_def :
    parityActionFunctor = SingleObj.functor parityEndHom := rfl

@[simp, grind =]
lemma parityActionFunctor_obj (x : SingleObj (Multiplicative ℤ)) :
    parityActionFunctor.obj x = Bool := rfl

/-- Positive non-vacuity witness: the category of elements of `parityActionFunctor` over
`SingleObj (Multiplicative ℤ)` is a nontrivial 2-sheeted groupoid covering whose object map is not
injective and whose fibers have cardinality `2`. -/
theorem exists_nontrivial_covering :
    ∃ E G : Grpd.{0, 0}, Nontrivial E ∧
      ∃ (p : E ⥤ G) (hp : p.IsDiscreteOpfibration),
        p.IsDiscreteFibration ∧
        ¬ Function.Injective p.obj ∧
        ∀ x : G, Nat.card (@Functor.monodromy _ _ _ _ p hp |>.obj x) = 2 := by
  have hE : Nontrivial parityActionFunctor.Elements :=
    ⟨parityActionFunctor.elementsMk (SingleObj.star _) false,
     parityActionFunctor.elementsMk (SingleObj.star _) true,
     fun h ↦ Bool.false_ne_true (congrArg Functor.Elements.val h)⟩
  have hp : (Functor.Elements.π parityActionFunctor).IsDiscreteOpfibration :=
    Functor.Elements.instIsDiscreteOpfibrationπ parityActionFunctor
  refine ⟨Grpd.of parityActionFunctor.Elements, Grpd.of (SingleObj (Multiplicative ℤ)), hE,
    Functor.Elements.π parityActionFunctor, hp,
    ((Functor.Elements.π parityActionFunctor).isDiscreteOpfibration_iff_isDiscreteFibration).mp hp,
    ?_, ?_⟩
  · intro hinj
    exact Bool.false_ne_true (congrArg Functor.Elements.val <|
      @hinj (parityActionFunctor.elementsMk (SingleObj.star _) false)
        (parityActionFunctor.elementsMk (SingleObj.star _) true) rfl)
  · intro (x : SingleObj (Multiplicative ℤ))
    refine (Nat.card_congr
      ((Functor.Elements.monodromyπIso parityActionFunctor).app x).toEquiv).trans ?_
    rw [parityActionFunctor_obj]
    simp

/-- Negative non-vacuity witness: the product of the trivial group homomorphism
`SingleObj (Multiplicative (ZMod 2)) ⥤ SingleObj PUnit` with `𝟭 (Discrete Bool)` is a functor
between nontrivial small groupoids that fails `IsDiscreteOpfibration` and `IsDiscreteFibration`. -/
theorem exists_nontrivial_not_covering :
    ∃ E G : Grpd.{0, 0}, Nontrivial E ∧ Nontrivial G ∧
      ∃ p : E ⥤ G, ¬ p.IsDiscreteOpfibration ∧ ¬ p.IsDiscreteFibration := by
  let E := SingleObj (Multiplicative (ZMod 2)) × Discrete Bool
  let G := SingleObj PUnit × Discrete Bool
  let f : Multiplicative (ZMod 2) →* PUnit :=
    { toFun := fun _ ↦ PUnit.unit, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let p : E ⥤ G := f.toFunctor.prod (𝟭 (Discrete Bool))
  have hE : Nontrivial E :=
    ⟨(SingleObj.star _, Discrete.mk false), (SingleObj.star _, Discrete.mk true),
     fun h ↦ Bool.false_ne_true (congrArg (Discrete.as ∘ _root_.Prod.snd) h)⟩
  have hG : Nontrivial G :=
    ⟨(SingleObj.star _, Discrete.mk false), (SingleObj.star _, Discrete.mk true),
     fun h ↦ Bool.false_ne_true (congrArg (Discrete.as ∘ _root_.Prod.snd) h)⟩
  have hnot_op : ¬ p.IsDiscreteOpfibration := fun hp ↦ by
    have hf := @Functor.IsDiscreteOpfibration.faithful _ _ _ _ p hp
    let e₀ : E := (SingleObj.star (Multiplicative (ZMod 2)), Discrete.mk false)
    let φ₀ : e₀ ⟶ e₀ := (Multiplicative.ofAdd (0 : ZMod 2), 𝟙 (Discrete.mk false))
    let φ₁ : e₀ ⟶ e₀ := (Multiplicative.ofAdd (1 : ZMod 2), 𝟙 (Discrete.mk false))
    exact zero_ne_one (congrArg (Multiplicative.toAdd ∘ _root_.Prod.fst) <|
      hf.map_injective (Prod.ext rfl rfl : p.map φ₀ = p.map φ₁))
  exact ⟨Grpd.of E, Grpd.of G, hE, hG, p, hnot_op, fun hfib ↦
    hnot_op ((p.isDiscreteOpfibration_iff_isDiscreteFibration).mpr hfib)⟩

end Groupoid

end CategoryTheory
