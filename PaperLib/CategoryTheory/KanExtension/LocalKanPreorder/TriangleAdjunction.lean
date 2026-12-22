/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.Bicategory.Functor.Lax
public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Triangle Adjunction Characterizations, Weak Local Kan Extensions, and Monoidal Preorders

Foundational categorical results connecting adjunction characterizations, weak (local) left Kan
extensions in locally thin bicategories, and monoidal preorders viewed as single-object
bicategories, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Triangle adjunctions**: characterization of adjoint functors `L ⊣ R` via unique factoring
   adjuncts `L.map f ≫ ε.app d` and `η.app c ≫ R.map g`, together with equivalence to the standard
   left and right triangle identities (`CategoryTheory.IsTriangleAdjunction`).
2. **Weak (local) left Kan extensions**: left extensions in a bicategory admitting mediating
   2-morphisms without requiring uniqueness (`CategoryTheory.Bicategory.LeftExtension.IsWeakKan`),
   and equivalence with standard `IsKan` when the target hom-category is thin.
3. **Monoidal preorders as single-object bicategories**: the 2-morphism preorder
   `CategoryTheory.Bicategory.HomLe` on 1-morphisms of a single-object bicategory, bottom-identity
   conditions (`CategoryTheory.Bicategory.IsBottomIdentity`), and composition monotonicity for lax
   functors out of locally discrete categories (`CategoryTheory.LaxFunctor.homLe_mapComp`).
4. **Preordered monoids as single-object strict locally thin bicategories**: delooping a preordered
   monoid with monotone left and right multiplication to a strict locally thin single-object
   bicategory (`CategoryTheory.OrderedMonoidSingleObj`).

## Main definitions

* `CategoryTheory.IsTriangleAdjunction`: characterization of an adjunction `(L, R, η, ε)` via
  the unique factoring adjuncts `L.map f ≫ ε.app d` and `η.app c ≫ R.map g`.
* `CategoryTheory.Adjunction.mkOfTriangle`: constructs an adjunction `L ⊣ R` from a witness of
  `IsTriangleAdjunction L R η ε`.
* `CategoryTheory.intCastFunctor`, `CategoryTheory.intFloorFunctor`,
  `CategoryTheory.intCastAdjunction`: concrete Galois-connection adjunction between `ℤ` and `ℝ`.
* `CategoryTheory.Bicategory.LeftExtension.IsWeakKan`: existence of a mediating 2-morphism out
  of a left extension without requiring uniqueness.
* `CategoryTheory.Bicategory.HomLe`, `CategoryTheory.Bicategory.isoOfHomLe`,
  `CategoryTheory.Bicategory.IsBottomIdentity`: 2-morphism preorder on 1-morphisms of a
  single-object bicategory and bottom-identity typeclass.
* `CategoryTheory.OrderedMonoidSingleObj`, `CategoryTheory.OrderedMonoidSingleObj.homOfLE`:
  single-object strict locally thin bicategory associated to a preordered monoid.

## Main results

* `CategoryTheory.isTriangleAdjunction_iff_triangle_identities`,
  `CategoryTheory.Adjunction.isTriangleAdjunction`: equivalence between `IsTriangleAdjunction` and
  the triangle identities.
* `CategoryTheory.intCastAdjunction_isTriangleAdjunction`,
  `CategoryTheory.intCastAdjunction_nontrivial_counit`: triangle adjunction instance and nontrivial
  non-isomorphic counit witness at `(3 / 2 : ℝ)`.
* `CategoryTheory.Bicategory.LeftExtension.IsKan.isWeakKan`,
  `CategoryTheory.Bicategory.LeftExtension.isKan_iff_isWeakKan_of_isThin`: every left Kan
  extension is weakly Kan, and the two notions coincide when `b ⟶ c` is thin.
* `CategoryTheory.Bicategory.homLe_refl`, `CategoryTheory.Bicategory.homLe_trans`,
  `CategoryTheory.Bicategory.homLe_whiskerLeft`, `CategoryTheory.Bicategory.homLe_whiskerRight`,
  `CategoryTheory.Bicategory.homLe_comp`, `CategoryTheory.LaxFunctor.homLe_mapComp`:
  preorder, whiskering, horizontal composition, and lax-functor monotonicity for `HomLe`.
* `CategoryTheory.OrderedMonoidSingleObj.homLe_iff_le`,
  `CategoryTheory.OrderedMonoidSingleObj.isBottomIdentity_iff_one_le`,
  `CategoryTheory.OrderedMonoidSingleObj.map_comp_mul_le`: reduction of `HomLe`,
  `IsBottomIdentity`, and lax-functor composition monotonicity to `≤` and `1 ≤ m` in `M`.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics
  5, Springer-Verlag, New York, 1998, Ch. IV (§1, §5) and Ch. X (§3–§4),
  doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, Ch. 4 (§4.1–§4.2) and Ch. 6,
  ISBN 048680903X.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics 50, Cambridge University Press, 1994, Ch. 3 and Ch. 7, ISBN 0-521-44178-1.
* T. Leinster, *Higher Operads, Higher Categories*, London Mathematical Society Lecture Note
  Series 298, Cambridge University Press, 2004, Ch. 1–2, ISBN 978-0-521-53215-0 (following
  J. Bénabou, *Introduction to bicategories*, Lecture Notes in Mathematics 47, Springer, 1967).
* Matthew Pugh, Jo Grundy, Corina Cirstea, Nick Harris, *Learning Is a Kan Extension*,
  arXiv:2502.13810 (2025) (source licensed under CC BY 4.0).

## Tags

adjunction, triangle identities, weak Kan extension, bicategory, monoidal preorder, ordered monoid
-/

public section

namespace CategoryTheory

section TriangleAdjunction

universe u₁ u₂ v₁ v₂

/-- Triangle-adjunction condition for functors `L : C ⥤ D` and `R : D ⥤ C` with natural
transformations `η : 𝟭 C ⟶ L ⋙ R` and `ε : R ⋙ L ⟶ 𝟭 D`: for every `f : c ⟶ R.obj d`,
`L.map f ≫ ε.app d` is the unique morphism `h : L.obj c ⟶ d` satisfying `η.app c ≫ R.map h = f`,
and for every `g : L.obj c ⟶ d`, `η.app c ≫ R.map g` is the unique morphism `k : c ⟶ R.obj d`
satisfying `L.map k ≫ ε.app d = g`. -/
@[expose] def IsTriangleAdjunction {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (R : D ⥤ C) (η : 𝟭 C ⟶ L ⋙ R) (ε : R ⋙ L ⟶ 𝟭 D) : Prop :=
  (∀ {c : C} {d : D} (f : c ⟶ R.obj d),
    η.app c ≫ R.map (L.map f ≫ ε.app d) = f ∧
      ∀ {h : L.obj c ⟶ d}, η.app c ≫ R.map h = f → h = L.map f ≫ ε.app d) ∧
  (∀ {c : C} {d : D} (g : L.obj c ⟶ d),
    L.map (η.app c ≫ R.map g) ≫ ε.app d = g ∧
      ∀ {k : c ⟶ R.obj d}, L.map k ≫ ε.app d = g → k = η.app c ≫ R.map g)

/-- Definitional unfolding of `IsTriangleAdjunction`. -/
theorem isTriangleAdjunction_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (R : D ⥤ C) (η : 𝟭 C ⟶ L ⋙ R) (ε : R ⋙ L ⟶ 𝟭 D) :
    IsTriangleAdjunction L R η ε ↔
      (∀ {c : C} {d : D} (f : c ⟶ R.obj d),
        η.app c ≫ R.map (L.map f ≫ ε.app d) = f ∧
          ∀ {h : L.obj c ⟶ d}, η.app c ≫ R.map h = f → h = L.map f ≫ ε.app d) ∧
      (∀ {c : C} {d : D} (g : L.obj c ⟶ d),
        L.map (η.app c ≫ R.map g) ≫ ε.app d = g ∧
          ∀ {k : c ⟶ R.obj d}, L.map k ≫ ε.app d = g → k = η.app c ≫ R.map g) :=
  Iff.rfl

namespace IsTriangleAdjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} {η : 𝟭 C ⟶ L ⋙ R} {ε : R ⋙ L ⟶ 𝟭 D}

/-- Existence part of the left transpose for `IsTriangleAdjunction`. -/
theorem unit_comp_map_adjunct (h : IsTriangleAdjunction L R η ε)
    {c : C} {d : D} (f : c ⟶ R.obj d) :
    η.app c ≫ R.map (L.map f ≫ ε.app d) = f :=
  (h.1 f).1

/-- Uniqueness part of the left transpose for `IsTriangleAdjunction`. -/
theorem eq_map_comp_counit (h : IsTriangleAdjunction L R η ε)
    {c : C} {d : D} {f : c ⟶ R.obj d} {k : L.obj c ⟶ d}
    (hk : η.app c ≫ R.map k = f) :
    k = L.map f ≫ ε.app d :=
  (h.1 f).2 hk

/-- Existence part of the right transpose for `IsTriangleAdjunction`. -/
theorem map_adjunct_comp_counit (h : IsTriangleAdjunction L R η ε)
    {c : C} {d : D} (g : L.obj c ⟶ d) :
    L.map (η.app c ≫ R.map g) ≫ ε.app d = g :=
  (h.2 g).1

/-- Uniqueness part of the right transpose for `IsTriangleAdjunction`. -/
theorem eq_unit_comp_map (h : IsTriangleAdjunction L R η ε)
    {c : C} {d : D} {g : L.obj c ⟶ d} {k : c ⟶ R.obj d}
    (hk : L.map k ≫ ε.app d = g) :
    k = η.app c ≫ R.map g :=
  (h.2 g).2 hk

end IsTriangleAdjunction

/-- Equivalence between `IsTriangleAdjunction` and the standard left and right triangle
identities. -/
theorem isTriangleAdjunction_iff_triangle_identities
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (L : C ⥤ D) (R : D ⥤ C) (η : 𝟭 C ⟶ L ⋙ R) (ε : R ⋙ L ⟶ 𝟭 D) :
    IsTriangleAdjunction L R η ε ↔
      (∀ d : D, η.app (R.obj d) ≫ R.map (ε.app d) = 𝟙 (R.obj d)) ∧
        (∀ c : C, L.map (η.app c) ≫ ε.app (L.obj c) = 𝟙 (L.obj c)) := by
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun d ↦ ?_, fun c ↦ ?_⟩
    · have h := (hL (𝟙 (R.obj d))).1
      rw [Functor.map_id, Category.id_comp] at h
      exact h
    · have h := (hR (𝟙 (L.obj c))).1
      dsimp only [Functor.comp_obj] at h
      rw [Functor.map_id, Category.comp_id] at h
      exact h
  · rintro ⟨hR, hL⟩
    refine ⟨fun {c d} f ↦ ⟨?_, fun {h} hh ↦ ?_⟩, fun {c d} g ↦ ⟨?_, fun {k} hk ↦ ?_⟩⟩
    · rw [Functor.map_comp, ← Category.assoc]
      have hnat := η.naturality f
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat ⊢
      rw [← hnat, Category.assoc, hR d, Category.comp_id]
    · rw [← hh, Functor.map_comp, Category.assoc]
      have hnat := ε.naturality h
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat ⊢
      rw [hnat, ← Category.assoc, hL c, Category.id_comp]
    · rw [Functor.map_comp, Category.assoc]
      have hnat := ε.naturality g
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat ⊢
      rw [hnat, ← Category.assoc, hL c, Category.id_comp]
    · rw [← hk, Functor.map_comp, ← Category.assoc]
      have hnat := η.naturality k
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat ⊢
      rw [← hnat, Category.assoc, hR d, Category.comp_id]

/-- Construct a Mathlib adjunction `L ⊣ R` from a witness of `IsTriangleAdjunction L R η ε`. -/
@[expose, simps]
def Adjunction.mkOfTriangle {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (η : 𝟭 C ⟶ L ⋙ R) (ε : R ⋙ L ⟶ 𝟭 D)
    (h : IsTriangleAdjunction L R η ε) : L ⊣ R where
  unit := η
  counit := ε
  left_triangle_components c :=
    ((isTriangleAdjunction_iff_triangle_identities L R η ε).mp h).2 c
  right_triangle_components d :=
    ((isTriangleAdjunction_iff_triangle_identities L R η ε).mp h).1 d

/-- Every Mathlib adjunction `L ⊣ R` satisfies `IsTriangleAdjunction` with its unit and counit. -/
theorem Adjunction.isTriangleAdjunction {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    IsTriangleAdjunction L R adj.unit adj.counit :=
  (isTriangleAdjunction_iff_triangle_identities L R adj.unit adj.counit).mpr
    ⟨adj.right_triangle_components, adj.left_triangle_components⟩

/-- The monotone inclusion `ℤ → ℝ` as a functor between preorder categories. -/
@[expose] noncomputable def intCastFunctor : ℤ ⥤ ℝ :=
  (Int.gc_coe_floor (α := ℝ)).monotone_l.functor

/-- Action of `intCastFunctor` on objects. -/
@[simp]
theorem intCastFunctor_obj (z : ℤ) : intCastFunctor.obj z = (z : ℝ) :=
  rfl

/-- The floor map `ℝ → ℤ` as a functor between preorder categories. -/
@[expose] noncomputable def intFloorFunctor : ℝ ⥤ ℤ :=
  (Int.gc_coe_floor (α := ℝ)).monotone_u.functor

/-- Action of `intFloorFunctor` on objects. -/
@[simp]
theorem intFloorFunctor_obj (x : ℝ) : intFloorFunctor.obj x = ⌊x⌋ :=
  rfl

/-- Adjunction `intCastFunctor ⊣ intFloorFunctor` induced by the Galois connection between integer
inclusion and floor on `ℝ`. -/
@[expose] noncomputable def intCastAdjunction : intCastFunctor ⊣ intFloorFunctor :=
  (Int.gc_coe_floor (α := ℝ)).adjunction

/-- The `Int.cast` / `Int.floor` adjunction satisfies `IsTriangleAdjunction`. -/
theorem intCastAdjunction_isTriangleAdjunction :
    IsTriangleAdjunction intCastFunctor intFloorFunctor
      intCastAdjunction.unit intCastAdjunction.counit :=
  intCastAdjunction.isTriangleAdjunction

/-- Nontriviality check for `intCastAdjunction`: `intFloorFunctor.obj (3 / 2) = 1` and the counit
component at `(3 / 2 : ℝ)` is not an isomorphism. -/
theorem intCastAdjunction_nontrivial_counit :
    intFloorFunctor.obj (3 / 2 : ℝ) = 1 ∧
      ¬ IsIso (intCastAdjunction.counit.app (3 / 2 : ℝ)) := by
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨hfl, fun hiso ↦ ?_⟩
  have hle : (3 / 2 : ℝ) ≤ (intCastFunctor.obj (intFloorFunctor.obj (3 / 2 : ℝ))) :=
    (inv (intCastAdjunction.counit.app (3 / 2 : ℝ))).le
  change (3 / 2 : ℝ) ≤ ((⌊(3 / 2 : ℝ)⌋ : ℤ) : ℝ) at hle
  rw [hfl] at hle
  norm_num at hle

end TriangleAdjunction

namespace Bicategory.LeftExtension

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b} {g : a ⟶ c}

/-- Weak (local) left Kan extension: for every left extension `s : LeftExtension f g`, there
exists a mediating 2-morphism `α : t.extension ⟶ s.extension` factoring `s.unit` through `t.unit`,
without requiring uniqueness of `α`. -/
@[expose] def IsWeakKan (t : LeftExtension f g) : Prop :=
  ∀ s : LeftExtension f g, ∃ α : t.extension ⟶ s.extension, t.unit ≫ f ◁ α = s.unit

/-- Unfolding characterization of `Bicategory.LeftExtension.IsWeakKan`. -/
@[simp, grind =]
theorem isWeakKan_iff (t : LeftExtension f g) :
    t.IsWeakKan ↔
      ∀ s : LeftExtension f g, ∃ α : t.extension ⟶ s.extension, t.unit ≫ f ◁ α = s.unit :=
  Iff.rfl

/-- Transfer `IsWeakKan` across an isomorphism of left extensions. -/
theorem IsWeakKan.ofIso {s t : LeftExtension f g} (i : s ≅ t) (hs : s.IsWeakKan) :
    t.IsWeakKan := by
  intro u
  obtain ⟨α, hα⟩ := hs u
  refine ⟨i.inv.right ≫ α, ?_⟩
  rw [whiskerLeft_comp, ← Category.assoc, LeftExtension.w i.inv, hα]

/-- Equivalence of `IsWeakKan` across an isomorphism of left extensions. -/
theorem isWeakKan_iff_of_iso {s t : LeftExtension f g} (i : s ≅ t) :
    s.IsWeakKan ↔ t.IsWeakKan :=
  ⟨fun hs ↦ hs.ofIso i, fun ht ↦ ht.ofIso i.symm⟩

/-- Every left Kan extension is a weak left Kan extension. -/
theorem IsKan.isWeakKan {t : LeftExtension f g} (ht : t.IsKan) : t.IsWeakKan :=
  fun s ↦ ⟨ht.desc s, ht.fac s⟩

/-- In a bicategory whose hom-category `b ⟶ c` is thin, a left extension `t : LeftExtension f g`
admits a left Kan extension structure if and only if it satisfies `IsWeakKan`. -/
theorem isKan_iff_isWeakKan_of_isThin [Quiver.IsThin (b ⟶ c)] (t : LeftExtension f g) :
    Nonempty t.IsKan ↔ t.IsWeakKan := by
  refine ⟨fun ⟨ht⟩ ↦ ht.isWeakKan, fun ht ↦ ?_⟩
  refine ⟨IsKan.mk (fun s ↦ LeftExtension.homMk (ht s).choose (ht s).choose_spec) ?_⟩
  intro s τ
  ext
  exact Subsingleton.elim _ _

end Bicategory.LeftExtension

namespace Bicategory

section MonoidalPreorder

universe w v u

variable {S : Type u} [Bicategory.{w, v} S] [Subsingleton S]

/-- Ordering on 1-morphisms of a single-object bicategory `S`, defined by the existence of a
2-morphism after aligning objects via `Subsingleton.elim`. -/
@[expose] def HomLe {a b c d : S} (u : a ⟶ b) (v : c ⟶ d) : Prop :=
  Nonempty (u ≫ eqToHom (Subsingleton.elim b d) ⟶ eqToHom (Subsingleton.elim a c) ≫ v)

/-- Definitional characterization of `Bicategory.HomLe`. -/
theorem homLe_def {a b c d : S} (u : a ⟶ b) (v : c ⟶ d) :
    HomLe u v ↔
      Nonempty (u ≫ eqToHom (Subsingleton.elim b d) ⟶ eqToHom (Subsingleton.elim a c) ≫ v) :=
  Iff.rfl

/-- When endpoints coincide, `Bicategory.HomLe u v` reduces to the existence of a 2-morphism
`u ⟶ v`. -/
@[simp, grind =]
theorem homLe_self_iff {a b : S} (u v : a ⟶ b) : HomLe u v ↔ Nonempty (u ⟶ v) := by
  constructor
  · rintro ⟨η⟩
    refine ⟨(ρ_ u).inv ≫ ?_ ≫ (λ_ v).hom⟩
    simpa only [eqToHom_refl] using η
  · rintro ⟨η⟩
    refine ⟨(ρ_ u).hom ≫ η ≫ (λ_ v).inv⟩

/-- Construct `HomLe u v` from an explicit 2-morphism `u ⟶ v`. -/
theorem homLe_of_hom {a b : S} {u v : a ⟶ b} (η : u ⟶ v) : HomLe u v :=
  (homLe_self_iff u v).mpr ⟨η⟩

/-- Reflexivity of `Bicategory.HomLe`. -/
@[refl]
theorem homLe_refl {a b : S} (u : a ⟶ b) : HomLe u u :=
  homLe_of_hom (𝟙 u)

/-- Transitivity of `Bicategory.HomLe`. -/
theorem homLe_trans {a₁ b₁ a₂ b₂ a₃ b₃ : S}
    {u : a₁ ⟶ b₁} {v : a₂ ⟶ b₂} {w : a₃ ⟶ b₃}
    (huv : HomLe u v) (hvw : HomLe v w) : HomLe u w := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : a₁ = a₃ := Subsingleton.elim _ _
  obtain rfl : b₁ = b₂ := Subsingleton.elim _ _
  obtain rfl : b₁ = b₃ := Subsingleton.elim _ _
  rw [homLe_self_iff] at huv hvw ⊢
  obtain ⟨η⟩ := huv
  obtain ⟨θ⟩ := hvw
  exact ⟨η ≫ θ⟩

/-- Left whiskering preserves `Bicategory.HomLe`. -/
theorem homLe_whiskerLeft {a b c d : S} (w : a ⟶ b) {u : b ⟶ c} {v : b ⟶ d}
    (h : HomLe u v) : HomLe (w ≫ u) (w ≫ v) := by
  obtain rfl : c = d := Subsingleton.elim _ _
  rw [homLe_self_iff] at h ⊢
  obtain ⟨η⟩ := h
  exact ⟨w ◁ η⟩

/-- Right whiskering preserves `Bicategory.HomLe`. -/
theorem homLe_whiskerRight {a b c d : S} {u : a ⟶ c} {v : b ⟶ c}
    (h : HomLe u v) (w : c ⟶ d) : HomLe (u ≫ w) (v ≫ w) := by
  obtain rfl : a = b := Subsingleton.elim _ _
  rw [homLe_self_iff] at h ⊢
  obtain ⟨η⟩ := h
  exact ⟨η ▷ w⟩

/-- Horizontal composition of 1-morphisms preserves `Bicategory.HomLe`. -/
theorem homLe_comp {a b c a' b' c' : S}
    {u₁ : a ⟶ b} {u₂ : b ⟶ c} {v₁ : a' ⟶ b'} {v₂ : b' ⟶ c'}
    (h₁ : HomLe u₁ v₁) (h₂ : HomLe u₂ v₂) : HomLe (u₁ ≫ u₂) (v₁ ≫ v₂) := by
  obtain rfl : a = a' := Subsingleton.elim _ _
  obtain rfl : b = b' := Subsingleton.elim _ _
  obtain rfl : c = c' := Subsingleton.elim _ _
  exact homLe_trans (homLe_whiskerRight h₁ u₂) (homLe_whiskerLeft v₁ h₂)

/-- In a single-object locally thin bicategory, mutually comparable parallel 1-morphisms are
2-isomorphic. -/
@[expose] noncomputable def isoOfHomLe [∀ x y : S, Quiver.IsThin (x ⟶ y)] {a b : S} {u v : a ⟶ b}
    (huv : HomLe u v) (hvu : HomLe v u) : u ≅ v :=
  iso_of_both_ways ((homLe_self_iff u v).mp huv).some ((homLe_self_iff v u).mp hvu).some

variable (S) in
/-- A single-object bicategory `S` has a bottom identity when `𝟙 x` precedes every 1-morphism
`u : x ⟶ y` under `Bicategory.HomLe`. -/
class IsBottomIdentity : Prop where
  /-- Every 1-morphism lies above the identity 1-morphism under `Bicategory.HomLe`. -/
  id_homLe : ∀ {x y : S} (u : x ⟶ y), HomLe (𝟙 x) u

/-- Characterization of `Bicategory.IsBottomIdentity`. -/
@[simp, grind =]
theorem isBottomIdentity_iff :
    IsBottomIdentity S ↔ ∀ {x y : S} (u : x ⟶ y), HomLe (𝟙 x) u :=
  ⟨fun h _ _ u ↦ h.id_homLe u, fun h ↦ ⟨h⟩⟩

/-- In a single-object bicategory with a bottom identity, `𝟙 x` precedes every 1-morphism `u`
under `Bicategory.HomLe`, even when `u`'s source `y` is only propositionally equal to `x`. -/
theorem IsBottomIdentity.homLe_id_left [IsBottomIdentity S]
    {x y z : S} (u : y ⟶ z) : HomLe (𝟙 x) u := by
  obtain rfl : x = y := Subsingleton.elim _ _
  exact IsBottomIdentity.id_homLe u

end MonoidalPreorder

end Bicategory

namespace LaxFunctor

open Bicategory

universe u₁ v₁ u₂ v₂ w₂

/-- Monotonicity of a lax functor `F : LocallyDiscrete P ⥤ᴸ S` into a single-object bicategory `S`:
for composable morphisms `f` and `g` in `P`, `F.map f.toLoc ≫ F.map g.toLoc` precedes
`F.map (f ≫ g).toLoc` under `Bicategory.HomLe`. -/
theorem homLe_mapComp {P : Type u₁} [Category.{v₁} P]
    {S : Type u₂} [Bicategory.{w₂, v₂} S] [Subsingleton S]
    (F : LocallyDiscrete P ⥤ᴸ S) {x y z : P} (f : x ⟶ y) (g : y ⟶ z) :
    Bicategory.HomLe (F.map f.toLoc ≫ F.map g.toLoc) (F.map (f ≫ g).toLoc) :=
  Bicategory.homLe_of_hom (F.mapComp f.toLoc g.toLoc)

/-- For a lax functor `F : LocallyDiscrete P ⥤ᴸ S`, there exists a 2-morphism from
`F.map f.toLoc ≫ F.map g.toLoc` to `F.map (f ≫ g).toLoc`. -/
theorem map_comp_le {P : Type u₁} [Category.{v₁} P]
    {S : Type u₂} [Bicategory.{w₂, v₂} S]
    (F : LocallyDiscrete P ⥤ᴸ S) {x y z : P} (f : x ⟶ y) (g : y ⟶ z) :
    Nonempty (F.map f.toLoc ≫ F.map g.toLoc ⟶ F.map (f ≫ g).toLoc) :=
  ⟨F.mapComp f.toLoc g.toLoc⟩

end LaxFunctor

section OrderedMonoid

universe u

/-- Promote a preordered monoid `M` to a single-object strict locally thin bicategory
(a monoidal preorder). -/
@[ext]
structure OrderedMonoidSingleObj (M : Type u) : Type u where
  /-- Construct the unique object of `OrderedMonoidSingleObj M`. -/
  star ::

namespace OrderedMonoidSingleObj

/-- `OrderedMonoidSingleObj M` has a unique object. -/
instance instUnique (M : Type u) : Unique (OrderedMonoidSingleObj M) where
  default := ⟨⟩
  uniq _ := rfl

section

open Bicategory

variable {M : Type u}

/-- `CategoryStruct` on `OrderedMonoidSingleObj M` with hom-type `M`, identity `1`, and
composition given by multiplication. -/
instance instCategoryStruct [One M] [Mul M] :
    CategoryStruct (OrderedMonoidSingleObj M) where
  Hom _ _ := M
  id _ := 1
  comp x y := x * y

/-- The identity 1-morphism on `OrderedMonoidSingleObj M` is `1 : M`. -/
@[simp]
theorem id_eq_one [One M] [Mul M] (x : OrderedMonoidSingleObj M) : (𝟙 x : M) = 1 :=
  rfl

/-- Composition of 1-morphisms in `OrderedMonoidSingleObj M` is multiplication in `M`. -/
@[simp]
theorem comp_eq_mul [One M] [Mul M] {x y z : OrderedMonoidSingleObj M}
    (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g : M) = (f : M) * g :=
  rfl

variable [Preorder M]

/-- The hom-categories of `OrderedMonoidSingleObj M` are thin because 2-morphisms come from the
preorder on `M`. -/
instance instIsThinHom [One M] [Mul M] (x y : OrderedMonoidSingleObj M) :
    Quiver.IsThin (x ⟶ y) :=
  fun _ _ ↦ Preorder.subsingleton_hom _ _

variable [Monoid M] [MulLeftMono M] [MulRightMono M]

/-- `Bicategory` structure on `OrderedMonoidSingleObj M` induced by a preordered monoid with
monotone left and right multiplication. -/
instance instBicategory : Bicategory (OrderedMonoidSingleObj M) where
  homCategory _ _ := Preorder.smallCategory M
  whiskerLeft f _ _ η := homOfLE (mul_le_mul_right η.le f)
  whiskerRight η h := homOfLE (mul_le_mul_left η.le h)
  associator f g h := eqToIso (mul_assoc f g h)
  leftUnitor f := eqToIso (one_mul f)
  rightUnitor f := eqToIso (mul_one f)

/-- `OrderedMonoidSingleObj M` is a strict bicategory. -/
instance instStrict : Bicategory.Strict (OrderedMonoidSingleObj M) where
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Construct a 2-morphism in `OrderedMonoidSingleObj M` from an inequality in `M`. -/
@[expose] def homOfLE {x y : OrderedMonoidSingleObj M} {u v : x ⟶ y} (h : (u : M) ≤ v) : u ⟶ v :=
  CategoryTheory.homOfLE h

/-- Extract the underlying inequality in `M` from a 2-morphism in `OrderedMonoidSingleObj M`. -/
theorem leOfHom {x y : OrderedMonoidSingleObj M} {u v : x ⟶ y} (η : u ⟶ v) : (u : M) ≤ v :=
  CategoryTheory.leOfHom η

/-- `Bicategory.HomLe` on `OrderedMonoidSingleObj M` coincides with the preorder `≤` on `M`. -/
@[grind =]
theorem homLe_iff_le {a b c d : OrderedMonoidSingleObj M} (u : a ⟶ b) (v : c ⟶ d) :
    Bicategory.HomLe u v ↔ (u : M) ≤ v := by
  obtain rfl : a = c := Subsingleton.elim _ _
  obtain rfl : b = d := Subsingleton.elim _ _
  rw [Bicategory.homLe_self_iff]
  exact ⟨fun ⟨η⟩ ↦ leOfHom η, fun h ↦ ⟨homOfLE h⟩⟩

/-- Existence of a 2-morphism in `OrderedMonoidSingleObj M` coincides with `≤` on `M`. -/
@[simp, grind =]
theorem nonempty_hom_iff_le {a b : OrderedMonoidSingleObj M} (u v : a ⟶ b) :
    Nonempty (u ⟶ v) ↔ (u : M) ≤ v :=
  ⟨fun ⟨η⟩ ↦ leOfHom η, fun h ↦ ⟨homOfLE h⟩⟩

/-- When `1` is a bottom element of `M`, `OrderedMonoidSingleObj M` has a bottom identity. -/
instance instIsBottomIdentity [IsBotOneClass M] :
    Bicategory.IsBottomIdentity (OrderedMonoidSingleObj M) where
  id_homLe {x _} u := by
    rw [homLe_iff_le, id_eq_one]
    exact one_le

/-- `OrderedMonoidSingleObj M` satisfies `Bicategory.IsBottomIdentity` whenever `1 ≤ m` for all
`m : M`. -/
theorem isBottomIdentity_of_one_le (h : ∀ m : M, (1 : M) ≤ m) :
    Bicategory.IsBottomIdentity (OrderedMonoidSingleObj M) where
  id_homLe {x _} u := by
    rw [homLe_iff_le, id_eq_one]
    exact h u

/-- `OrderedMonoidSingleObj M` satisfies `Bicategory.IsBottomIdentity` if and only if `1 ≤ m`
for every `m : M`. -/
theorem isBottomIdentity_iff_one_le :
    Bicategory.IsBottomIdentity (OrderedMonoidSingleObj M) ↔ ∀ m : M, (1 : M) ≤ m := by
  refine ⟨fun h m ↦ ?_, isBottomIdentity_of_one_le⟩
  have hle : Bicategory.HomLe (𝟙 (default : OrderedMonoidSingleObj M))
      (m : (default : OrderedMonoidSingleObj M) ⟶ default) :=
    Bicategory.IsBottomIdentity.id_homLe (S := OrderedMonoidSingleObj M)
      (x := default) (y := default) m
  rwa [homLe_iff_le, id_eq_one] at hle

/-- Monotonicity of composition for a lax functor into `OrderedMonoidSingleObj M` in terms of
multiplication and `≤` in `M`. -/
theorem map_comp_mul_le {P : Type*} [Category P]
    (F : LocallyDiscrete P ⥤ᴸ OrderedMonoidSingleObj M)
    {x y z : P} (f : x ⟶ y) (g : y ⟶ z) :
    (F.map f.toLoc : M) * F.map g.toLoc ≤ F.map (f ≫ g).toLoc := by
  rw [← homLe_iff_le (a := F.obj ⟨x⟩) (b := F.obj ⟨z⟩)
    (c := F.obj ⟨x⟩) (d := F.obj ⟨z⟩), ← comp_eq_mul]
  exact F.homLe_mapComp f g

example : Bicategory.IsBottomIdentity (OrderedMonoidSingleObj (Multiplicative ℕ)) :=
  isBottomIdentity_of_one_le fun _ ↦ Nat.zero_le _

end

end OrderedMonoidSingleObj

end OrderedMonoid

end CategoryTheory
