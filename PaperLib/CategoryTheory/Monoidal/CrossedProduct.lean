module

public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Defs
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import TauCeti.CategoryTheory.Monoidal.Functor

/-!
# Categorical Group Actions and Twisted Crossed Product Monoidal Categories

This module formalizes group actions on `k`-linear monoidal categories
(`CategoryTheory.MonoidalCategory.MonoidalGroupAction`), twisting an action by a `G`-invariant
normalized `2`-cocycle valued in monoidal natural automorphisms of the identity functor, and the
homogeneous $K$-graded twisted crossed product `k`-linear monoidal category
`HomogeneousCrossedProduct A ω` ($\bigsqcup_{\sigma \in K} \mathcal{C}_\sigma$, whose additive
matrix envelope is the direct-sum twisted crossed product $\mathcal{C} \rtimes_\omega K$) for an
arbitrary (possibly infinite) group `K` and an arbitrary (not necessarily
strict or finite-dimensional) `k`-linear monoidal category `C`.

## Main declarations

* `CategoryTheory.MonoidalCategory.MonoidalGroupAction`: weak action of a group `G` by `k`-linear
  monoidal autoequivalences on a `k`-linear monoidal category `C`, with `mulIso`, `oneIso`,
  associativity, and unit coherences.
* `MonoidalGroupAction.actEquiv`, `MonoidalGroupAction.instIsEquivalenceAct`,
  `MonoidalGroupAction.isMonoidal_actEquiv`: bundled monoidal autoequivalences `C ≌ C` induced by
  the action.
* `MonoidalGroupAction.trivial`, `MonoidalGroupAction.restrict`, `MonoidalGroupAction.twist`:
  trivial action, restriction along a group homomorphism, and twisting by a `G`-invariant
  normalized `2`-cocycle `c : G → G → Aut (LaxMonoidalFunctor.of (𝟭 C))`.
* `CategoryTheory.MonoidalCategory.HomogeneousCrossedProduct`: the twisted crossed product category
  $\mathcal{C} \rtimes_\omega K$ with objects `mk V σ`, degree-graded `Hom` spaces without
  `[DecidableEq K]`, `Preadditive`, `Linear k`, `MonoidalCategory`, `MonoidalPreadditive`, and
  `MonoidalLinear k` instances, where `(α_ X Y Z).inv` carries `(ω.ω X.deg Y.deg Z.deg : k)` and
  `(α_ X Y Z).hom` carries `((ω.ω X.deg Y.deg Z.deg)⁻¹ : k)`.
* `HomogeneousCrossedProduct.mkHom`, `HomogeneousCrossedProduct.mkHomLinearEquiv`,
  `HomogeneousCrossedProduct.ofObj`, `HomogeneousCrossedProduct.ofGroup`,
  `HomogeneousCrossedProduct.ofGroupMulIso`, `HomogeneousCrossedProduct.ofGroupInvIso`,
  `HomogeneousCrossedProduct.ofGroupInvIsoLeft`: morphism embeddings, canonical object and group
  embeddings, and two-sided invertibility isomorphisms for `ofGroup σ`.

## References

* Noah Lanier, *Anomalous Actions of Groups on Tensor Categories*, arXiv:2505.01826 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe w uG uH u v

namespace CategoryTheory.MonoidalCategory

/-! ### Group Actions on `k`-Linear Monoidal Categories -/

/-- A weak action of a group `G` on a `k`-linear monoidal category `C` by `k`-linear monoidal
autoequivalences. Multiplication witnesses `mulIso g h : act h ⋙ act g ≅ act (g * h)` compose
coherently up to `assoc`, and `oneIso : act 1 ≅ 𝟭 C` satisfies `left_unit` and `right_unit`. -/
structure MonoidalGroupAction (k : Type w) [CommRing k] (G : Type uG) [Group G]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] where
  /-- The underlying functor assigned to each group element `g : G`. -/
  act : G → (C ⥤ C)
  /-- Each functor `act g` is additive. -/
  [actAdditive : ∀ g : G, (act g).Additive]
  /-- Each functor `act g` is `k`-linear. -/
  [actLinear : ∀ g : G, (act g).Linear k]
  /-- Each functor `act g` is strong monoidal. -/
  [actMonoidal : ∀ g : G, (act g).Monoidal]
  /-- Composition isomorphism `g_* ∘ h_* ≅ (gh)_*`. -/
  mulIso : ∀ g h : G, act h ⋙ act g ≅ act (g * h)
  /-- Each composition isomorphism `mulIso g h` is monoidal. -/
  [mulIsoMonoidal : ∀ g h : G, NatTrans.IsMonoidal (mulIso g h).hom]
  /-- Unit isomorphism `1_* ≅ Id_C`. -/
  oneIso : act 1 ≅ 𝟭 C
  /-- The unit isomorphism `oneIso` is monoidal. -/
  [oneIsoMonoidal : NatTrans.IsMonoidal oneIso.hom]
  /-- Associativity coherence for `mulIso`. -/
  assoc : ∀ (g h l : G) (V : C),
    (act g).map ((mulIso h l).hom.app V) ≫ (mulIso g (h * l)).hom.app V ≫
        eqToHom (congrArg (fun x ↦ (act x).obj V) (mul_assoc g h l).symm) =
      (mulIso g h).hom.app ((act l).obj V) ≫ (mulIso (g * h) l).hom.app V
  /-- Left unitality coherence for `mulIso` and `oneIso`. -/
  left_unit : ∀ (g : G) (V : C),
    (mulIso 1 g).hom.app V ≫ eqToHom (congrArg (fun x ↦ (act x).obj V) (one_mul g)) =
      oneIso.hom.app ((act g).obj V)
  /-- Right unitality coherence for `mulIso` and `oneIso`. -/
  right_unit : ∀ (g : G) (V : C),
    (mulIso g 1).hom.app V ≫ eqToHom (congrArg (fun x ↦ (act x).obj V) (mul_one g)) =
      (act g).map (oneIso.hom.app V)

attribute [instance] MonoidalGroupAction.actAdditive MonoidalGroupAction.actLinear
  MonoidalGroupAction.actMonoidal MonoidalGroupAction.mulIsoMonoidal
  MonoidalGroupAction.oneIsoMonoidal

namespace MonoidalGroupAction

section Basic

variable {k : Type w} [CommRing k] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

attribute [reassoc] assoc left_unit right_unit

private lemma eqToHom_act_map (A : MonoidalGroupAction k G C) {g₁ g₂ : G} (h : g₁ = g₂)
    {V W : C} (f : V ⟶ W) :
    (A.act g₁).map f ≫ eqToHom (congrArg (fun x ↦ (A.act x).obj W) h) =
      eqToHom (congrArg (fun x ↦ (A.act x).obj V) h) ≫ (A.act g₂).map f := by
  subst h; simp

private lemma mulIso_hom_eqToHom_left (A : MonoidalGroupAction k G C)
    {a b : G} (e : a = b) (c : G) (V : C) :
    eqToHom (congrArg (fun x ↦ (A.act x).obj ((A.act c).obj V)) e) ≫
        (A.mulIso b c).hom.app V =
      (A.mulIso a c).hom.app V ≫ eqToHom (congrArg (fun x ↦ (A.act (x * c)).obj V) e) := by
  subst e; simp

private lemma mulIso_hom_eqToHom_right (A : MonoidalGroupAction k G C)
    (a : G) {b c : G} (e : b = c) (V : C) :
    (A.act a).map (eqToHom (congrArg (fun x ↦ (A.act x).obj V) e)) ≫ (A.mulIso a c).hom.app V =
      (A.mulIso a b).hom.app V ≫ eqToHom (congrArg (fun x ↦ (A.act (a * x)).obj V) e) := by
  subst e; simp

private lemma mulIso_inv_eqToHom_left (A : MonoidalGroupAction k G C)
    {a b : G} (e : a = b) (c : G) (V : C) :
    eqToHom (congrArg (fun x ↦ (A.act (x * c)).obj V) e) ≫ (A.mulIso b c).inv.app V =
      (A.mulIso a c).inv.app V ≫
        eqToHom (congrArg (fun x ↦ (A.act x).obj ((A.act c).obj V)) e) := by
  subst e; simp

private lemma mulIso_inv_eqToHom_right (A : MonoidalGroupAction k G C)
    (a : G) {b c : G} (e : b = c) (V : C) :
    eqToHom (congrArg (fun x ↦ (A.act (a * x)).obj V) e) ≫ (A.mulIso a c).inv.app V =
      (A.mulIso a b).inv.app V ≫
        (A.act a).map (eqToHom (congrArg (fun x ↦ (A.act x).obj V) e)) := by
  subst e; simp

private lemma isMonoidal_eqToHom_act (A : MonoidalGroupAction k G C) {g₁ g₂ : G} (h : g₁ = g₂) :
    NatTrans.IsMonoidal (eqToIso (congrArg A.act h)).hom := by
  subst h; exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (A.act g₁)))

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] in
private lemma eqToHom_split {α : Type*} {F : α → C} {a b c : α}
    (p : F a = F c) (p₁ : F a = F b) (p₂ : F b = F c) :
    eqToHom p = eqToHom p₁ ≫ eqToHom p₂ := by
  simp

/-- Inverse form of `MonoidalGroupAction.assoc` relating `(A.mulIso _ _).inv`. -/
@[reassoc]
theorem assoc_inv (A : MonoidalGroupAction k G C) (g h l : G) (V : C) :
    eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc g h l)) ≫
        (A.mulIso g (h * l)).inv.app V ≫ (A.act g).map ((A.mulIso h l).inv.app V) =
      (A.mulIso (g * h) l).inv.app V ≫ (A.mulIso g h).inv.app ((A.act l).obj V) := by
  rw [← cancel_epi ((A.mulIso g h).hom.app ((A.act l).obj V) ≫
      (A.mulIso (g * h) l).hom.app V)]
  have hL : ((A.mulIso g h).hom.app ((A.act l).obj V) ≫ (A.mulIso (g * h) l).hom.app V) ≫
      eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc g h l)) ≫
      (A.mulIso g (h * l)).inv.app V ≫ (A.act g).map ((A.mulIso h l).inv.app V) =
      𝟙 ((A.act g).obj ((A.act h).obj ((A.act l).obj V))) := by
    rw [← A.assoc g h l V]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [eqToHom_trans, eqToHom_refl]
    rw [Category.id_comp]
    slice_lhs 2 3 => rw [Iso.hom_inv_id_app]
    simp [← Functor.map_comp]
  exact hL.trans (by simp : ((A.mulIso g h).hom.app ((A.act l).obj V) ≫
    (A.mulIso (g * h) l).hom.app V) ≫ (A.mulIso (g * h) l).inv.app V ≫
    (A.mulIso g h).inv.app ((A.act l).obj V) = _).symm

/-- Inverse form of `MonoidalGroupAction.left_unit`. -/
@[reassoc]
theorem left_unit_inv (A : MonoidalGroupAction k G C) (g : G) (V : C) :
    eqToHom (congrArg (fun x ↦ (A.act x).obj V) (one_mul g).symm) ≫
        (A.mulIso 1 g).inv.app V =
      A.oneIso.inv.app ((A.act g).obj V) := by
  rw [← cancel_epi (A.oneIso.hom.app ((A.act g).obj V))]
  have hL : A.oneIso.hom.app ((A.act g).obj V) ≫
      eqToHom (congrArg (fun x ↦ (A.act x).obj V) (one_mul g).symm) ≫
      (A.mulIso 1 g).inv.app V = 𝟙 ((A.act 1).obj ((A.act g).obj V)) := by
    rw [← A.left_unit g V]; simp [Category.assoc]
  exact hL.trans (Iso.hom_inv_id_app A.oneIso ((A.act g).obj V)).symm

/-- Inverse form of `MonoidalGroupAction.right_unit`. -/
@[reassoc]
theorem right_unit_inv (A : MonoidalGroupAction k G C) (g : G) (V : C) :
    eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_one g).symm) ≫
        (A.mulIso g 1).inv.app V =
      (A.act g).map (A.oneIso.inv.app V) := by
  rw [← cancel_epi ((A.act g).map (A.oneIso.hom.app V))]
  have hL : (A.act g).map (A.oneIso.hom.app V) ≫
      eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_one g).symm) ≫
      (A.mulIso g 1).inv.app V = 𝟙 ((A.act g).obj ((A.act 1).obj V)) := by
    rw [← A.right_unit g V]; simp [Category.assoc]
  exact hL.trans (by simp [← Functor.map_comp])

private lemma actEquiv_triangle (A : MonoidalGroupAction k G C) (g : G) (V : C) :
    (A.act g).map (A.oneIso.inv.app V ≫
        eqToHom (congrArg (fun x ↦ (A.act x).obj V) (inv_mul_cancel g).symm) ≫
        (A.mulIso g⁻¹ g).inv.app V) ≫
      (A.mulIso g g⁻¹).hom.app ((A.act g).obj V) ≫
        eqToHom (congrArg (fun x ↦ (A.act x).obj ((A.act g).obj V)) (mul_inv_cancel g)) ≫
        A.oneIso.hom.app ((A.act g).obj V) = 𝟙 ((A.act g).obj V) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← A.right_unit_inv g V]
  slice_lhs 2 3 => rw [← A.mulIso_inv_eqToHom_right g (inv_mul_cancel g).symm V]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [eqToHom_trans]
  have hass := A.assoc_inv g g⁻¹ g V
  rw [eqToHom_comp_iff] at hass
  slice_lhs 2 3 => rw [hass]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [eqToHom_trans]
  slice_lhs 3 5 => rw [Iso.inv_hom_id_app_assoc]
  slice_lhs 2 3 => rw [← A.mulIso_inv_eqToHom_left (mul_inv_cancel g) g V]
  slice_lhs 1 2 => rw [eqToHom_trans]
  slice_lhs 1 2 => rw [A.left_unit_inv g V]
  exact Iso.inv_hom_id_app A.oneIso ((A.act g).obj V)

/-- The autoequivalence `C ≌ C` induced by `g : G`, with functor `A.act g` and inverse
`A.act g⁻¹`. -/
def actEquiv (A : MonoidalGroupAction k G C) (g : G) : C ≌ C where
  functor := A.act g
  inverse := A.act g⁻¹
  unitIso := (A.mulIso g⁻¹ g ≪≫ eqToIso (congrArg A.act (inv_mul_cancel g)) ≪≫ A.oneIso).symm
  counitIso := A.mulIso g g⁻¹ ≪≫ eqToIso (congrArg A.act (mul_inv_cancel g)) ≪≫ A.oneIso
  functor_unitIso_comp V := by simpa [Category.assoc] using A.actEquiv_triangle g V

@[simp]
theorem actEquiv_functor (A : MonoidalGroupAction k G C) (g : G) :
    (A.actEquiv g).functor = A.act g := rfl

@[simp]
theorem actEquiv_inverse (A : MonoidalGroupAction k G C) (g : G) :
    (A.actEquiv g).inverse = A.act g⁻¹ := rfl

@[simp]
theorem actEquiv_unitIso (A : MonoidalGroupAction k G C) (g : G) :
    (A.actEquiv g).unitIso =
      (A.mulIso g⁻¹ g ≪≫ eqToIso (congrArg A.act (inv_mul_cancel g)) ≪≫ A.oneIso).symm := rfl

@[simp]
theorem actEquiv_counitIso (A : MonoidalGroupAction k G C) (g : G) :
    (A.actEquiv g).counitIso =
      A.mulIso g g⁻¹ ≪≫ eqToIso (congrArg A.act (mul_inv_cancel g)) ≪≫ A.oneIso := rfl

/-- Each action functor `A.act g` is an equivalence of categories. -/
instance instIsEquivalenceAct (A : MonoidalGroupAction k G C) (g : G) :
    (A.act g).IsEquivalence :=
  (A.actEquiv g).isEquivalence_functor

/-- The forward functor of `A.actEquiv g` is monoidal. -/
instance instMonoidalActEquivFunctor (A : MonoidalGroupAction k G C) (g : G) :
    (A.actEquiv g).functor.Monoidal :=
  A.actMonoidal g

/-- The inverse functor of `A.actEquiv g` is monoidal. -/
instance instMonoidalActEquivInverse (A : MonoidalGroupAction k G C) (g : G) :
    (A.actEquiv g).inverse.Monoidal :=
  A.actMonoidal g⁻¹

/-- Each unit transformation of `A.actEquiv g` is monoidal. -/
instance instIsMonoidalActEquivUnit (A : MonoidalGroupAction k G C) (g : G) :
    NatTrans.IsMonoidal (A.actEquiv g).unit := by
  have : NatTrans.IsMonoidal (eqToIso (congrArg A.act (inv_mul_cancel g))).hom :=
    A.isMonoidal_eqToHom_act (inv_mul_cancel g)
  have : NatTrans.IsMonoidal
      (eqToIso (congrArg A.act (inv_mul_cancel g)) ≪≫ A.oneIso).hom :=
    NatTrans.IsMonoidal.comp _ _
  have : NatTrans.IsMonoidal (A.mulIso g⁻¹ g ≪≫
      eqToIso (congrArg A.act (inv_mul_cancel g)) ≪≫ A.oneIso).hom :=
    NatTrans.IsMonoidal.comp _ _
  exact inferInstanceAs (NatTrans.IsMonoidal (A.mulIso g⁻¹ g ≪≫
    eqToIso (congrArg A.act (inv_mul_cancel g)) ≪≫ A.oneIso).inv)

/-- Each equivalence `A.actEquiv g` is a monoidal equivalence with respect to `A.actMonoidal g`
and `A.actMonoidal g⁻¹`. -/
theorem isMonoidal_actEquiv (A : MonoidalGroupAction k G C) (g : G) :
    (A.actEquiv g).IsMonoidal :=
  Equivalence.isMonoidal_of_isMonoidal_unit (A.actEquiv g)

private lemma isMonoidal_eqActNatIso (A : MonoidalGroupAction k G C) {g₁ g₂ : G} (h : g₁ = g₂)
    (nat : ∀ {X Y : C} (f : X ⟶ Y), (A.act g₁).map f ≫
      (eqToIso (congrArg (fun x ↦ (A.act x).obj Y) h)).hom =
      (eqToIso (congrArg (fun x ↦ (A.act x).obj X) h)).hom ≫ (A.act g₂).map f) :
    NatTrans.IsMonoidal (NatIso.ofComponents
      (fun V ↦ eqToIso (congrArg (fun x ↦ (A.act x).obj V) h)) nat).hom := by
  subst h; refine ⟨by simp, fun X Y ↦ by simp⟩

/-- Restriction of a monoidal group action `A : MonoidalGroupAction k G C` along a group
homomorphism `φ : H →* G`. -/
def restrict {H : Type uH} [Group H] (A : MonoidalGroupAction k G C) (φ : H →* G) :
    MonoidalGroupAction k H C where
  act h := A.act (φ h)
  actAdditive h := A.actAdditive (φ h)
  actLinear h := A.actLinear (φ h)
  actMonoidal h := A.actMonoidal (φ h)
  mulIso h₁ h₂ := A.mulIso (φ h₁) (φ h₂) ≪≫ NatIso.ofComponents
    (fun V ↦ eqToIso (congrArg (fun x ↦ (A.act x).obj V) (φ.map_mul h₁ h₂).symm))
    (fun f ↦ by exact eqToHom_act_map A (φ.map_mul h₁ h₂).symm f)
  mulIsoMonoidal h₁ h₂ := by
    have : NatTrans.IsMonoidal (NatIso.ofComponents
        (fun V ↦ eqToIso (congrArg (fun x ↦ (A.act x).obj V) (φ.map_mul h₁ h₂).symm))
        (fun f ↦ eqToHom_act_map A (φ.map_mul h₁ h₂).symm f)).hom :=
      A.isMonoidal_eqActNatIso (φ.map_mul h₁ h₂).symm _
    exact NatTrans.IsMonoidal.comp _ _
  oneIso := NatIso.ofComponents
    (fun V ↦ eqToIso (congrArg (fun x ↦ (A.act x).obj V) φ.map_one))
    (fun f ↦ by exact eqToHom_act_map A φ.map_one f) ≪≫ A.oneIso
  oneIsoMonoidal := by
    have : NatTrans.IsMonoidal (NatIso.ofComponents
        (fun V ↦ eqToIso (congrArg (fun x ↦ (A.act x).obj V) φ.map_one))
        (fun f ↦ eqToHom_act_map A φ.map_one f)).hom :=
      A.isMonoidal_eqActNatIso φ.map_one _
    exact NatTrans.IsMonoidal.comp _ _
  assoc h₁ h₂ h₃ V := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, NatIso.ofComponents_hom_app, eqToIso.hom]
    rw [Functor.map_comp, Category.assoc, Category.assoc]
    slice_lhs 2 3 => rw [A.mulIso_hom_eqToHom_right (φ h₁) (φ.map_mul h₂ h₃).symm V]
    simp only [Category.assoc, eqToHom_trans]
    slice_rhs 2 3 => rw [A.mulIso_hom_eqToHom_left (φ.map_mul h₁ h₂).symm (φ h₃) V]
    simp only [Category.assoc, eqToHom_trans]
    rw [eqToHom_split (F := fun x ↦ (A.act x).obj V) _
        (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc (φ h₁) (φ h₂) (φ h₃)).symm)
        (congrArg (fun x ↦ (A.act x).obj V)
          (by rw [mul_assoc, ← φ.map_mul, ← φ.map_mul, mul_assoc])),
      ← Category.assoc _ (eqToHom _) _, ← Category.assoc _ _ (eqToHom _),
      A.assoc (φ h₁) (φ h₂) (φ h₃) V, Category.assoc]
  left_unit h V := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, NatIso.ofComponents_hom_app, eqToIso.hom]
    rw [Category.assoc, eqToHom_trans,
      eqToHom_split (F := fun x ↦ (A.act x).obj V) _
        (congrArg (fun x ↦ (A.act (x * φ h)).obj V) φ.map_one)
        (congrArg (fun x ↦ (A.act x).obj V) (one_mul (φ h))),
      ← Category.assoc, ← A.mulIso_hom_eqToHom_left φ.map_one (φ h) V, Category.assoc,
      A.left_unit (φ h) V]
  right_unit h V := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, NatIso.ofComponents_hom_app, eqToIso.hom]
    rw [Functor.map_comp, Category.assoc, eqToHom_trans,
      eqToHom_split (F := fun x ↦ (A.act x).obj V) _
        (congrArg (fun x ↦ (A.act (φ h * x)).obj V) φ.map_one)
        (congrArg (fun x ↦ (A.act x).obj V) (mul_one (φ h))),
      ← Category.assoc, ← A.mulIso_hom_eqToHom_right (φ h) φ.map_one V, Category.assoc,
      A.right_unit (φ h) V]

@[simp]
theorem restrict_act {H : Type uH} [Group H] (A : MonoidalGroupAction k G C) (φ : H →* G)
    (h : H) : (A.restrict φ).act h = A.act (φ h) := rfl

@[simp]
theorem restrict_mulIso_hom_app {H : Type uH} [Group H] (A : MonoidalGroupAction k G C)
    (φ : H →* G) (h₁ h₂ : H) (V : C) :
    ((A.restrict φ).mulIso h₁ h₂).hom.app V =
      (A.mulIso (φ h₁) (φ h₂)).hom.app V ≫
        eqToHom (congrArg (fun x ↦ (A.act x).obj V) (φ.map_mul h₁ h₂).symm) := rfl

@[simp]
theorem restrict_mulIso_inv_app {H : Type uH} [Group H] (A : MonoidalGroupAction k G C)
    (φ : H →* G) (h₁ h₂ : H) (V : C) :
    ((A.restrict φ).mulIso h₁ h₂).inv.app V =
      eqToHom (congrArg (fun x ↦ (A.act x).obj V) (φ.map_mul h₁ h₂)) ≫
        (A.mulIso (φ h₁) (φ h₂)).inv.app V := rfl

@[simp]
theorem restrict_oneIso_hom_app {H : Type uH} [Group H] (A : MonoidalGroupAction k G C)
    (φ : H →* G) (V : C) :
    (A.restrict φ).oneIso.hom.app V =
      eqToHom (congrArg (fun x ↦ (A.act x).obj V) φ.map_one) ≫ A.oneIso.hom.app V := rfl

@[simp]
theorem restrict_oneIso_inv_app {H : Type uH} [Group H] (A : MonoidalGroupAction k G C)
    (φ : H →* G) (V : C) :
    (A.restrict φ).oneIso.inv.app V =
      A.oneIso.inv.app V ≫ eqToHom (congrArg (fun x ↦ (A.act x).obj V) φ.map_one.symm) := rfl

end Basic

section TwistAux

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma twist_one_left {G : Type uG} [Group G]
    (c : G → G → Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (hc_cocycle : ∀ g h l : G, c (g * h) l * c g h = c h l * c g (h * l))
    (hc_one : c 1 1 = 1) (g : G) : c 1 g = 1 := by
  have h := hc_cocycle 1 1 g; rw [one_mul, hc_one, mul_one] at h
  exact (mul_left_cancel (show c 1 g * 1 = c 1 g * c 1 g by simpa using h)).symm

private lemma twist_one_right {G : Type uG} [Group G]
    (c : G → G → Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (hc_cocycle : ∀ g h l : G, c (g * h) l * c g h = c h l * c g (h * l))
    (hc_one : c 1 1 = 1) (g : G) : c g 1 = 1 := by
  have h := hc_cocycle g 1 1; rw [mul_one, hc_one, one_mul] at h
  exact mul_right_cancel (show c g 1 * c g 1 = 1 * c g 1 by simpa using h)

private lemma isMonoidal_twistWhiskerNatIso (F : C ⥤ C) [F.Monoidal]
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    NatTrans.IsMonoidal (NatIso.ofComponents
      (fun V ↦ (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.app (F.obj V))
      (fun f ↦ (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.naturality (F.map f))).hom := by
  let γ := (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso
  refine ⟨?_, fun X Y ↦ ?_⟩
  · change Functor.LaxMonoidal.ε F ≫ γ.hom.app (F.obj (𝟙_ C)) = Functor.LaxMonoidal.ε F
    have hnat := γ.hom.naturality (Functor.LaxMonoidal.ε F)
    have hunit : γ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
      simpa using NatTrans.IsMonoidal.unit (τ := γ.hom)
    dsimp at hnat; simpa [hunit] using hnat
  · change Functor.LaxMonoidal.μ F X Y ≫ γ.hom.app (F.obj (X ⊗ Y)) =
      (γ.hom.app (F.obj X) ⊗ₘ γ.hom.app (F.obj Y)) ≫ Functor.LaxMonoidal.μ F X Y
    have hnat := γ.hom.naturality (Functor.LaxMonoidal.μ F X Y)
    have hten : γ.hom.app (F.obj X ⊗ F.obj Y) =
        γ.hom.app (F.obj X) ⊗ₘ γ.hom.app (F.obj Y) := by
      simpa using NatTrans.IsMonoidal.tensor (τ := γ.hom) (F.obj X) (F.obj Y)
    dsimp at hnat; rw [← hten, ← hnat]

end TwistAux

section Twist

variable {k : Type w} [CommRing k] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Twist a monoidal group action `A : MonoidalGroupAction k G C` by a `G`-invariant normalized
`2`-cocycle `c : G → G → Aut (LaxMonoidalFunctor.of (𝟭 C))`, replacing `mulIso g h` by
`A.mulIso g h ≪≫ isoWhiskerLeft (A.act (g * h)) (forgetAut (𝟭 C) (c g h)).asIso`. -/
def twist (A : MonoidalGroupAction k G C)
    (c : G → G → Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (hc_cocycle : ∀ g h l : G, c (g * h) l * c g h = c h l * c g (h * l))
    (hc_one : c 1 1 = 1)
    (hc_inv : ∀ (g h₁ h₂ : G) (V : C),
      (A.act g).map ((LaxMonoidalFunctor.forgetAut (𝟭 C) (c h₁ h₂)).asIso.hom.app V) =
        (LaxMonoidalFunctor.forgetAut (𝟭 C) (c h₁ h₂)).asIso.hom.app ((A.act g).obj V)) :
    MonoidalGroupAction k G C where
  act := A.act
  actAdditive := A.actAdditive
  actLinear := A.actLinear
  actMonoidal := A.actMonoidal
  mulIso g h := A.mulIso g h ≪≫ NatIso.ofComponents
    (fun V ↦ (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g h)).asIso.app ((A.act (g * h)).obj V))
    (fun f ↦ (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g h)).asIso.hom.naturality
      ((A.act (g * h)).map f))
  mulIsoMonoidal g h := by
    have : NatTrans.IsMonoidal (NatIso.ofComponents
        (fun V ↦ (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g h)).asIso.app ((A.act (g * h)).obj V))
        (fun f ↦ (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g h)).asIso.hom.naturality
          ((A.act (g * h)).map f))).hom :=
      isMonoidal_twistWhiskerNatIso (A.act (g * h)) (c g h)
    exact NatTrans.IsMonoidal.comp _ _
  oneIso := A.oneIso
  oneIsoMonoidal := A.oneIsoMonoidal
  assoc g h l V := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, NatIso.ofComponents_hom_app, Iso.app_hom]
    rw [Functor.map_comp, Category.assoc, hc_inv g h l ((A.act (h * l)).obj V)]
    have hnat1 := (LaxMonoidalFunctor.forgetAut (𝟭 C) (c h l)).asIso.hom.naturality
      ((A.mulIso g (h * l)).hom.app V)
    have hnat2 := (LaxMonoidalFunctor.forgetAut (𝟭 C) (c h l)).asIso.hom.naturality
      (eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc g h l).symm))
    have hnat3 := (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g h)).asIso.hom.naturality
      ((A.mulIso (g * h) l).hom.app V)
    have hnat_eq := (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g (h * l))).asIso.hom.naturality
      (eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc g h l).symm))
    dsimp at hnat1 hnat2 hnat3 hnat_eq
    slice_lhs 2 3 => rw [← hnat1]
    slice_lhs 4 5 => rw [← hnat_eq]
    slice_lhs 3 4 => rw [← hnat2]
    slice_lhs 1 3 => rw [A.assoc g h l V]
    slice_rhs 2 3 => rw [← hnat3]
    simp only [Category.assoc]
    congr 2
    have hc := congrArg (fun u : Aut (LaxMonoidalFunctor.of (𝟭 C)) ↦
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app ((A.act ((g * h) * l)).obj V))
      (hc_cocycle g h l)
    have hcomm := congrArg (fun η : 𝟭 C ⟶ 𝟭 C ↦ η.app ((A.act ((g * h) * l)).obj V))
      (NatTrans.id_comm ((LaxMonoidalFunctor.forgetAut (𝟭 C) (c h l)).asIso.hom)
        ((LaxMonoidalFunctor.forgetAut (𝟭 C) (c g (h * l))).asIso.hom))
    dsimp at hcomm
    rw [hcomm]
    simpa [Aut.mul_asIso] using hc.symm
  left_unit g V := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, NatIso.ofComponents_hom_app, Iso.app_hom]
    rw [twist_one_left c hc_cocycle hc_one g]
    simpa using A.left_unit g V
  right_unit g V := by
    dsimp only [Iso.trans_hom, NatTrans.comp_app, NatIso.ofComponents_hom_app, Iso.app_hom]
    rw [twist_one_right c hc_cocycle hc_one g]
    simpa using A.right_unit g V

section TwistAPI

variable (A : MonoidalGroupAction k G C)
  (c : G → G → Aut (LaxMonoidalFunctor.of (𝟭 C)))
  (hc_cocycle : ∀ g h l : G, c (g * h) l * c g h = c h l * c g (h * l))
  (hc_one : c 1 1 = 1)
  (hc_inv : ∀ (g h₁ h₂ : G) (V : C),
    (A.act g).map ((LaxMonoidalFunctor.forgetAut (𝟭 C) (c h₁ h₂)).asIso.hom.app V) =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) (c h₁ h₂)).asIso.hom.app ((A.act g).obj V))

@[simp] theorem twist_act (g : G) :
    (A.twist c hc_cocycle hc_one hc_inv).act g = A.act g := rfl
@[simp] theorem twist_mulIso_hom_app (g h : G) (V : C) :
    ((A.twist c hc_cocycle hc_one hc_inv).mulIso g h).hom.app V =
      (A.mulIso g h).hom.app V ≫
        (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g h)).asIso.hom.app ((A.act (g * h)).obj V) := rfl
@[simp] theorem twist_mulIso_inv_app (g h : G) (V : C) :
    ((A.twist c hc_cocycle hc_one hc_inv).mulIso g h).inv.app V =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) (c g h)).asIso.inv.app ((A.act (g * h)).obj V) ≫
        (A.mulIso g h).inv.app V := rfl
@[simp] theorem twist_oneIso : (A.twist c hc_cocycle hc_one hc_inv).oneIso = A.oneIso := rfl

end TwistAPI

end Twist

section Trivial

/-- The trivial group action of `G` on `C`, sending every group element to `𝟭 C`. -/
def trivial (k : Type w) [CommRing k] (G : Type uG) [Group G]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    MonoidalGroupAction k G C where
  act _ := 𝟭 C
  mulIso _ _ := Iso.refl (𝟭 C)
  mulIsoMonoidal _ _ := ⟨by simp, fun _ _ ↦ by simp⟩
  oneIso := Iso.refl (𝟭 C)
  oneIsoMonoidal := ⟨by simp, fun _ _ ↦ by simp⟩
  assoc _ _ _ _ := by simp
  left_unit _ _ := by simp
  right_unit _ _ := by simp

@[simp] theorem trivial_act (k : Type w) [CommRing k] (G : Type uG) [Group G]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (g : G) :
    (trivial k G C).act g = 𝟭 C := rfl
@[simp] theorem trivial_mulIso (k : Type w) [CommRing k] (G : Type uG) [Group G]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (g h : G) :
    (trivial k G C).mulIso g h = Iso.refl (𝟭 C) := rfl
@[simp] theorem trivial_oneIso (k : Type w) [CommRing k] (G : Type uG) [Group G]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    (trivial k G C).oneIso = Iso.refl (𝟭 C) := rfl

end Trivial

end MonoidalGroupAction

/-! ### Twisted Crossed Product Category `HomogeneousCrossedProduct A ω` -/

/-- Objects `[V, σ]` of the twisted crossed product `k`-linear monoidal category
$\mathcal{C} \rtimes_\omega K$ attached to a monoidal group action `A : MonoidalGroupAction k K C`
and a normalized `3`-cocycle `ω : NormalizedThreeCocycle K k`. -/
@[ext]
structure HomogeneousCrossedProduct {k : Type w} [CommRing k] {K : Type uG} [Group K]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (A : MonoidalGroupAction k K C) (ω : NormalizedThreeCocycle K k) : Type (max u uG) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The grading degree in `K`. -/
  deg : K

namespace HomogeneousCrossedProduct

section Category

variable {k : Type w} [CommRing k] {K : Type uG} [Group K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A : MonoidalGroupAction k K C} {ω : NormalizedThreeCocycle K k}

@[simp] theorem mk_obj (V : C) (σ : K) : (mk (A := A) (ω := ω) V σ).obj = V := rfl
@[simp] theorem mk_deg (V : C) (σ : K) : (mk (A := A) (ω := ω) V σ).deg = σ := rfl

/-- Morphisms in `HomogeneousCrossedProduct A ω` from `[V, σ]` to `[W, τ]` are maps
`σ = τ → (V ⟶ W)` in `C`, requiring zero `[DecidableEq K]` in the type. -/
@[ext]
structure Hom (X Y : HomogeneousCrossedProduct A ω) : Type v where
  /-- The underlying morphism in `C` whenever `X.deg = Y.deg`. -/
  toFun : X.deg = Y.deg → (X.obj ⟶ Y.obj)

/-- Category structure on `HomogeneousCrossedProduct A ω`, composing degree-respecting maps in `C`
and returning `0` whenever degrees fail to match. -/
instance instCategory : Category.{v} (HomogeneousCrossedProduct A ω) where
  Hom X Y := Hom X Y
  id X := ⟨fun _ ↦ 𝟙 X.obj⟩
  comp {X Y Z} f g := ⟨fun h ↦ by
    classical
    exact if hxy : X.deg = Y.deg then f.toFun hxy ≫ g.toFun (hxy.symm.trans h) else 0⟩
  id_comp {X Y} f := by
    apply Hom.ext; funext h
    classical
    simp
  comp_id {X Y} f := by
    apply Hom.ext; funext h
    classical
    simp [h]
  assoc {W X Y Z} f g k := by
    apply Hom.ext; funext h
    classical
    by_cases hwx : W.deg = X.deg <;> by_cases hxy : X.deg = Y.deg
    · simp [hwx, hxy, Category.assoc]
    · have hwy : W.deg ≠ Y.deg := fun heq ↦ hxy (hwx.symm.trans heq); simp [hwx, hxy]
    · have hwy : W.deg ≠ Y.deg := fun heq ↦ hwx (heq.trans hxy.symm); simp [hxy, hwy]
    · simp [hwx]

@[ext]
theorem hom_ext {X Y : HomogeneousCrossedProduct A ω} {f g : X ⟶ Y}
    (h : ∀ hd : X.deg = Y.deg, f.toFun hd = g.toFun hd) : f = g :=
  Hom.ext (funext h)

@[simp] theorem id_toFun (X : HomogeneousCrossedProduct A ω) (h : X.deg = X.deg) :
    (𝟙 X : X ⟶ X).toFun h = 𝟙 X.obj := rfl

/-- Underlying composition in `C` of composable homogeneous morphisms. -/
theorem comp_toFun {X Y Z : HomogeneousCrossedProduct A ω} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h₁ : X.deg = Y.deg) (h₂ : Y.deg = Z.deg) :
    (f ≫ g).toFun (h₁.trans h₂) = f.toFun h₁ ≫ g.toFun h₂ := by
  classical
  change (if hxy : X.deg = Y.deg then f.toFun hxy ≫ g.toFun (hxy.symm.trans (h₁.trans h₂))
    else 0) = _
  simp [h₁]

/-- Arbitrary-proof form of `comp_toFun`. -/
theorem comp_toFun_eq {X Y Z : HomogeneousCrossedProduct A ω} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h₁ : X.deg = Y.deg) (h : X.deg = Z.deg) :
    (f ≫ g).toFun h = f.toFun h₁ ≫ g.toFun (h₁.symm.trans h) :=
  comp_toFun f g h₁ (h₁.symm.trans h)

/-- Equivalence between `X ⟶ Y` and `(X.deg = Y.deg → (X.obj ⟶ Y.obj))`. -/
def homEquivPi (X Y : HomogeneousCrossedProduct A ω) :
    (X ⟶ Y) ≃ (X.deg = Y.deg → (X.obj ⟶ Y.obj)) where
  toFun f := f.toFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive group structure on `X ⟶ Y` induced pointwise from `C`. -/
instance instAddCommGroupHom (X Y : HomogeneousCrossedProduct A ω) : AddCommGroup (X ⟶ Y) where
  add f g := ⟨fun h ↦ f.toFun h + g.toFun h⟩
  add_assoc _ _ _ := hom_ext fun _ ↦ add_assoc _ _ _
  zero := ⟨fun _ ↦ 0⟩
  zero_add _ := hom_ext fun _ ↦ zero_add _
  add_zero _ := hom_ext fun _ ↦ add_zero _
  nsmul n f := ⟨fun h ↦ n • f.toFun h⟩
  nsmul_zero _ := hom_ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := hom_ext fun _ ↦ succ_nsmul _ _
  neg f := ⟨fun h ↦ -f.toFun h⟩
  sub f g := ⟨fun h ↦ f.toFun h - g.toFun h⟩
  sub_eq_add_neg _ _ := hom_ext fun _ ↦ sub_eq_add_neg _ _
  zsmul z f := ⟨fun h ↦ z • f.toFun h⟩
  zsmul_zero' _ := hom_ext fun _ ↦ zero_zsmul _
  zsmul_succ' n f := hom_ext fun h ↦ SubNegMonoid.zsmul_succ' n (f.toFun h)
  zsmul_neg' n f := hom_ext fun h ↦ SubNegMonoid.zsmul_neg' n (f.toFun h)
  neg_add_cancel _ := hom_ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := hom_ext fun _ ↦ add_comm _ _

@[simp] theorem zero_toFun {X Y : HomogeneousCrossedProduct A ω} (h : X.deg = Y.deg) :
    (0 : X ⟶ Y).toFun h = 0 := rfl
@[simp] theorem add_toFun {X Y : HomogeneousCrossedProduct A ω} (f g : X ⟶ Y) (h : X.deg = Y.deg) :
    (f + g).toFun h = f.toFun h + g.toFun h := rfl
@[simp] theorem neg_toFun {X Y : HomogeneousCrossedProduct A ω} (f : X ⟶ Y) (h : X.deg = Y.deg) :
    (-f).toFun h = -f.toFun h := rfl
@[simp] theorem sub_toFun {X Y : HomogeneousCrossedProduct A ω} (f g : X ⟶ Y) (h : X.deg = Y.deg) :
    (f - g).toFun h = f.toFun h - g.toFun h := rfl

/-- Any morphism between objects of distinct degrees in `K` vanishes. -/
theorem hom_eq_zero_of_deg_ne {X Y : HomogeneousCrossedProduct A ω} (h : X.deg ≠ Y.deg)
    (f : X ⟶ Y) : f = 0 := hom_ext fun hd ↦ False.elim (h hd)

/-- A morphism vanishing on equal degrees is `0`. -/
theorem eq_zero_of_toFun_eq_zero {X Y : HomogeneousCrossedProduct A ω} {f : X ⟶ Y}
    (h : ∀ hd : X.deg = Y.deg, f.toFun hd = 0) : f = 0 := hom_ext h

private lemma zero_comp_aux {X Y Z : HomogeneousCrossedProduct A ω} (g : Y ⟶ Z) :
    (0 : X ⟶ Y) ≫ g = 0 := by
  refine hom_ext fun h ↦ ?_
  classical
  change (if hxy : X.deg = Y.deg then (0 : X.obj ⟶ Y.obj) ≫ g.toFun (hxy.symm.trans h)
    else 0) = 0
  simp

/-- Preadditive category structure on `HomogeneousCrossedProduct A ω`. -/
instance instPreadditive : Preadditive (HomogeneousCrossedProduct A ω) where
  homGroup := instAddCommGroupHom
  add_comp {X Y Z} f₁ f₂ g := by
    refine hom_ext fun h ↦ ?_
    by_cases hxy : X.deg = Y.deg
    · simp [comp_toFun_eq _ _ hxy h, Preadditive.add_comp]
    · simp only [hom_eq_zero_of_deg_ne hxy f₁, hom_eq_zero_of_deg_ne hxy f₂, add_zero,
        zero_comp_aux, zero_toFun]
  comp_add {X Y Z} f g₁ g₂ := by
    refine hom_ext fun h ↦ ?_
    by_cases hxy : X.deg = Y.deg
    · simp [comp_toFun_eq _ _ hxy h, Preadditive.comp_add]
    · simp only [hom_eq_zero_of_deg_ne hxy f, zero_comp_aux, zero_toFun, add_zero]

/-- `k`-module structure on `X ⟶ Y` induced pointwise from `C`. -/
instance instModuleHom (X Y : HomogeneousCrossedProduct A ω) : Module k (X ⟶ Y) where
  smul r f := ⟨fun h ↦ r • f.toFun h⟩
  one_smul _ := hom_ext fun _ ↦ one_smul k _
  mul_smul _ _ _ := hom_ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := hom_ext fun _ ↦ smul_zero _
  smul_add _ _ _ := hom_ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := hom_ext fun _ ↦ add_smul _ _ _
  zero_smul _ := hom_ext fun _ ↦ zero_smul k _

@[simp] theorem smul_toFun {X Y : HomogeneousCrossedProduct A ω} (r : k) (f : X ⟶ Y)
    (h : X.deg = Y.deg) : (r • f).toFun h = r • f.toFun h := rfl

/-- `k`-linear category structure on `HomogeneousCrossedProduct A ω`. -/
instance instLinear : Linear k (HomogeneousCrossedProduct A ω) where
  homModule := instModuleHom
  smul_comp {X Y Z} r f g := by
    refine hom_ext fun h ↦ ?_
    by_cases hxy : X.deg = Y.deg
    · simp [comp_toFun_eq _ _ hxy h]
    · simp only [hom_eq_zero_of_deg_ne hxy f, smul_zero, Limits.zero_comp, zero_toFun]
  comp_smul {X Y Z} f r g := by
    refine hom_ext fun h ↦ ?_
    by_cases hxy : X.deg = Y.deg
    · simp [comp_toFun_eq _ _ hxy h]
    · simp only [hom_eq_zero_of_deg_ne hxy f, Limits.zero_comp, zero_toFun, smul_zero]

@[simp] theorem eqToHom_toFun {X Y : HomogeneousCrossedProduct A ω} (h : X = Y)
    (hd : X.deg = Y.deg) :
    (eqToHom h).toFun hd = eqToHom (congrArg HomogeneousCrossedProduct.obj h) := by subst h; simp

/-- Embed a morphism `f : V ⟶ W` in `C` as `[f, σ] : [V, σ] ⟶ [W, σ]` in
`HomogeneousCrossedProduct A ω`. -/
def mkHom {V W : C} (f : V ⟶ W) (σ : K) : mk (A := A) (ω := ω) V σ ⟶ mk W σ := ⟨fun _ ↦ f⟩

@[simp] theorem mkHom_toFun {V W : C} (f : V ⟶ W) (σ : K)
    (h : (mk (A := A) (ω := ω) V σ).deg = (mk W σ).deg) :
    (mkHom (A := A) (ω := ω) f σ).toFun h = f := rfl
@[simp] theorem mkHom_zero (V W : C) (σ : K) :
    mkHom (A := A) (ω := ω) (0 : V ⟶ W) σ = 0 := hom_ext fun _ ↦ rfl
@[simp] theorem mkHom_add {V W : C} (f g : V ⟶ W) (σ : K) :
    mkHom (A := A) (ω := ω) (f + g) σ = mkHom f σ + mkHom g σ := hom_ext fun _ ↦ rfl
@[simp] theorem mkHom_neg {V W : C} (f : V ⟶ W) (σ : K) :
    mkHom (A := A) (ω := ω) (-f) σ = -mkHom f σ := hom_ext fun _ ↦ rfl
@[simp] theorem mkHom_sub {V W : C} (f g : V ⟶ W) (σ : K) :
    mkHom (A := A) (ω := ω) (f - g) σ = mkHom f σ - mkHom g σ := hom_ext fun _ ↦ rfl
@[simp] theorem mkHom_smul {V W : C} (r : k) (f : V ⟶ W) (σ : K) :
    mkHom (A := A) (ω := ω) (r • f) σ = r • mkHom f σ := hom_ext fun _ ↦ rfl
@[simp] theorem mkHom_id (V : C) (σ : K) :
    mkHom (A := A) (ω := ω) (𝟙 V) σ = 𝟙 (mk V σ) := hom_ext fun _ ↦ rfl
@[simp] theorem mkHom_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (σ : K) :
    mkHom (A := A) (ω := ω) f σ ≫ mkHom g σ = mkHom (f ≫ g) σ :=
  hom_ext fun _ ↦ comp_toFun_eq (mkHom f σ) (mkHom g σ) rfl rfl

/-- `mkHom (·) σ` is injective for every degree `σ : K`. -/
theorem mkHom_injective (V W : C) (σ : K) :
    Function.Injective (fun f : V ⟶ W ↦ mkHom (A := A) (ω := ω) f σ) :=
  fun _ _ h ↦ congrArg (fun m ↦ m.toFun rfl) h

/-- Every morphism `[V, σ] ⟶ [W, σ]` is of the form `mkHom (f.toFun rfl) σ`. -/
theorem eq_mkHom {V W : C} {σ : K} (f : mk (A := A) (ω := ω) V σ ⟶ mk W σ) :
    f = mkHom (f.toFun rfl) σ := hom_ext fun _ ↦ rfl

/-- The canonical `k`-linear equivalence `(V ⟶ W) ≃ₗ[k] (mk V σ ⟶ mk W σ)`. -/
def mkHomLinearEquiv (V W : C) (σ : K) :
    (V ⟶ W) ≃ₗ[k] (mk (A := A) (ω := ω) V σ ⟶ mk W σ) where
  toFun f := mkHom f σ
  invFun f := f.toFun rfl
  left_inv _ := rfl
  right_inv f := (eq_mkHom f).symm
  map_add' f g := mkHom_add f g σ
  map_smul' r f := mkHom_smul r f σ

@[simp] theorem mkHomLinearEquiv_apply (V W : C) (σ : K) (f : V ⟶ W) :
    mkHomLinearEquiv (A := A) (ω := ω) V W σ f = mkHom f σ := rfl
@[simp] theorem mkHomLinearEquiv_symm_apply (V W : C) (σ : K)
    (f : mk (A := A) (ω := ω) V σ ⟶ mk W σ) :
    (mkHomLinearEquiv (A := A) (ω := ω) V W σ).symm f = f.toFun rfl := rfl

/-- Lift an isomorphism `V ≅ W` in `C` to an isomorphism `[V, σ] ≅ [W, σ]`. -/
def mkIso {V W : C} (e : V ≅ W) (σ : K) : mk (A := A) (ω := ω) V σ ≅ mk W σ where
  hom := mkHom e.hom σ
  inv := mkHom e.inv σ
  hom_inv_id := by rw [mkHom_comp, Iso.hom_inv_id, mkHom_id]
  inv_hom_id := by rw [mkHom_comp, Iso.inv_hom_id, mkHom_id]

@[simp] theorem mkIso_hom {V W : C} (e : V ≅ W) (σ : K) :
    (mkIso (A := A) (ω := ω) e σ).hom = mkHom e.hom σ := rfl
@[simp] theorem mkIso_inv {V W : C} (e : V ≅ W) (σ : K) :
    (mkIso (A := A) (ω := ω) e σ).inv = mkHom e.inv σ := rfl

/-- A morphism `mkHom f σ` is an isomorphism in `HomogeneousCrossedProduct A ω` iff `f` is an
isomorphism in `C`. -/
theorem isIso_mkHom_iff {V W : C} (f : V ⟶ W) (σ : K) :
    IsIso (mkHom (A := A) (ω := ω) f σ) ↔ IsIso f := by
  constructor
  · intro _
    refine ⟨(inv (mkHom (A := A) (ω := ω) f σ)).toFun rfl, ?_, ?_⟩
    · have h := congrArg (fun m ↦ m.toFun rfl) (IsIso.hom_inv_id (mkHom (A := A) (ω := ω) f σ))
      rwa [comp_toFun_eq (mkHom f σ) (inv (mkHom f σ)) rfl rfl, mkHom_toFun, id_toFun] at h
    · have h := congrArg (fun m ↦ m.toFun rfl) (IsIso.inv_hom_id (mkHom (A := A) (ω := ω) f σ))
      rwa [comp_toFun_eq (inv (mkHom f σ)) (mkHom f σ) rfl rfl, mkHom_toFun, id_toFun] at h
  · intro _
    exact (mkIso (A := A) (ω := ω) (asIso f) σ).isIso_hom

/-- A homogeneous morphism `f : X ⟶ Y` (`X.deg = Y.deg`) is an isomorphism iff its underlying
morphism `f.toFun h` in `C` is an isomorphism. -/
theorem isIso_iff_isIso_toFun_of_deg_eq {X Y : HomogeneousCrossedProduct A ω} (f : X ⟶ Y)
    (h : X.deg = Y.deg) : IsIso f ↔ IsIso (f.toFun h) := by
  rcases X with ⟨V, σ⟩; rcases Y with ⟨W, τ⟩
  dsimp at h; subst h
  rw [eq_mkHom f, isIso_mkHom_iff]; rfl

/-- Construct `IsIso f` from an `IsIso (f.toFun h)` instance on the underlying morphism in `C`. -/
theorem isIso_of_isIso_toFun {X Y : HomogeneousCrossedProduct A ω} (f : X ⟶ Y)
    (h : X.deg = Y.deg) [IsIso (f.toFun h)] : IsIso f :=
  (isIso_iff_isIso_toFun_of_deg_eq f h).mpr inferInstance

end Category

/-! ### Monoidal, Preadditive-Monoidal, and Linear-Monoidal Structure -/

section Monoidal

variable {k : Type w} [CommRing k] {K : Type uG} [Group K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A : MonoidalGroupAction k K C} {ω : NormalizedThreeCocycle K k}

/-- Monoidal category data on `HomogeneousCrossedProduct A ω` with tensor product
`[V, σ] ⊗ [W, τ] = [V ⊗ σ_* W, στ]`, tensor unit `[𝟙_ C, 1]`, and associator `(α_ X Y Z)`
whose `.inv` carries `(ω.ω X.deg Y.deg Z.deg : k)` and `.hom` carries
`((ω.ω X.deg Y.deg Z.deg)⁻¹ : k)`. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (HomogeneousCrossedProduct A ω) where
  tensorObj X Y := ⟨X.obj ⊗ (A.act X.deg).obj Y.obj, X.deg * Y.deg⟩
  whiskerLeft X _ _ f := ⟨fun h ↦ X.obj ◁ (A.act X.deg).map (f.toFun (mul_left_cancel h))⟩
  whiskerRight f Y := ⟨fun h ↦
    f.toFun (mul_right_cancel h) ▷ (A.act _).obj Y.obj ≫
      _ ◁ eqToHom (congrArg (fun g ↦ (A.act g).obj Y.obj) (mul_right_cancel h))⟩
  tensorUnit := ⟨𝟙_ C, 1⟩
  associator X Y Z :=
    { hom := ⟨fun _ ↦
        (((ω.ω X.deg Y.deg Z.deg)⁻¹ : kˣ) : k) •
          ((α_ X.obj ((A.act X.deg).obj Y.obj) ((A.act (X.deg * Y.deg)).obj Z.obj)).hom ≫
            X.obj ◁ ((A.act X.deg).obj Y.obj ◁ (A.mulIso X.deg Y.deg).inv.app Z.obj) ≫
            X.obj ◁ Functor.LaxMonoidal.μ (A.act X.deg) Y.obj ((A.act Y.deg).obj Z.obj))⟩
      inv := ⟨fun _ ↦
        (ω.ω X.deg Y.deg Z.deg : k) •
          (X.obj ◁ Functor.OplaxMonoidal.δ (A.act X.deg) Y.obj ((A.act Y.deg).obj Z.obj) ≫
            X.obj ◁ ((A.act X.deg).obj Y.obj ◁ (A.mulIso X.deg Y.deg).hom.app Z.obj) ≫
            (α_ X.obj ((A.act X.deg).obj Y.obj) ((A.act (X.deg * Y.deg)).obj Z.obj)).inv)⟩
      hom_inv_id := by
        refine hom_ext fun _ ↦ ?_
        rw [comp_toFun_eq _ _ (mul_assoc X.deg Y.deg Z.deg), id_toFun]
        dsimp only
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
          show (((ω.ω X.deg Y.deg Z.deg)⁻¹ : kˣ) : k) * (ω.ω X.deg Y.deg Z.deg : k) = 1 by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
          one_smul]
        simp only [Category.assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
        slice_lhs 2 3 => simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_app]
        simp
      inv_hom_id := by
        refine hom_ext fun _ ↦ ?_
        rw [comp_toFun_eq _ _ (mul_assoc X.deg Y.deg Z.deg).symm, id_toFun]
        dsimp only
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
          show (ω.ω X.deg Y.deg Z.deg : k) * (((ω.ω X.deg Y.deg Z.deg)⁻¹ : kˣ) : k) = 1 by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
          one_smul]
        simp only [Category.assoc]
        slice_lhs 3 4 => rw [Iso.inv_hom_id]
        simp only [Category.id_comp]
        slice_lhs 2 3 => simp only [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
        simp [Functor.Monoidal.whiskerLeft_δ_μ] }
  leftUnitor X :=
    { hom := ⟨fun _ ↦ (λ_ ((A.act 1).obj X.obj)).hom ≫ A.oneIso.hom.app X.obj⟩
      inv := ⟨fun _ ↦ A.oneIso.inv.app X.obj ≫ (λ_ ((A.act 1).obj X.obj)).inv⟩
      hom_inv_id := hom_ext fun _ ↦ by
        rw [comp_toFun_eq _ _ (one_mul X.deg), id_toFun]; dsimp only
        rw [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id]
      inv_hom_id := hom_ext fun _ ↦ by
        rw [comp_toFun_eq _ _ (one_mul X.deg).symm, id_toFun]; dsimp only
        rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app]; rfl }
  rightUnitor X :=
    { hom := ⟨fun _ ↦ X.obj ◁ Functor.OplaxMonoidal.η (A.act X.deg) ≫ (ρ_ X.obj).hom⟩
      inv := ⟨fun _ ↦ (ρ_ X.obj).inv ≫ X.obj ◁ Functor.LaxMonoidal.ε (A.act X.deg)⟩
      hom_inv_id := hom_ext fun _ ↦ by
        rw [comp_toFun_eq _ _ (mul_one X.deg), id_toFun]; dsimp only
        rw [Category.assoc, Iso.hom_inv_id_assoc, Functor.Monoidal.whiskerLeft_η_ε]
      inv_hom_id := hom_ext fun _ ↦ by
        rw [comp_toFun_eq _ _ (mul_one X.deg).symm, id_toFun]; dsimp only
        rw [Category.assoc, Functor.Monoidal.whiskerLeft_ε_η_assoc, Iso.inv_hom_id] }

@[simp] theorem tensorObj_obj (X Y : HomogeneousCrossedProduct A ω) :
    (X ⊗ Y).obj = X.obj ⊗ (A.act X.deg).obj Y.obj := rfl
@[simp] theorem tensorObj_deg (X Y : HomogeneousCrossedProduct A ω) :
    (X ⊗ Y).deg = X.deg * Y.deg := rfl
@[simp] theorem tensorUnit_obj : (𝟙_ (HomogeneousCrossedProduct A ω)).obj = 𝟙_ C := rfl
@[simp] theorem tensorUnit_deg : (𝟙_ (HomogeneousCrossedProduct A ω)).deg = 1 := rfl

@[simp] theorem whiskerLeft_toFun (X : HomogeneousCrossedProduct A ω)
    {Y₁ Y₂ : HomogeneousCrossedProduct A ω} (f : Y₁ ⟶ Y₂) (h : (X ⊗ Y₁).deg = (X ⊗ Y₂).deg) :
    (X ◁ f).toFun h = X.obj ◁ (A.act X.deg).map (f.toFun (mul_left_cancel h)) := rfl

@[simp] theorem whiskerRight_toFun {X₁ X₂ : HomogeneousCrossedProduct A ω} (f : X₁ ⟶ X₂)
    (Y : HomogeneousCrossedProduct A ω) (h : (X₁ ⊗ Y).deg = (X₂ ⊗ Y).deg) :
    (f ▷ Y).toFun h = f.toFun (mul_right_cancel h) ▷ (A.act X₁.deg).obj Y.obj ≫
      X₂.obj ◁ eqToHom (congrArg (fun g ↦ (A.act g).obj Y.obj) (mul_right_cancel h)) := rfl

@[simp] theorem associator_hom_toFun (X Y Z : HomogeneousCrossedProduct A ω)
    (h : ((X ⊗ Y) ⊗ Z).deg = (X ⊗ (Y ⊗ Z)).deg) :
    (α_ X Y Z).hom.toFun h =
      (((ω.ω X.deg Y.deg Z.deg)⁻¹ : kˣ) : k) •
        ((α_ X.obj ((A.act X.deg).obj Y.obj) ((A.act (X.deg * Y.deg)).obj Z.obj)).hom ≫
          X.obj ◁ ((A.act X.deg).obj Y.obj ◁ (A.mulIso X.deg Y.deg).inv.app Z.obj) ≫
          X.obj ◁ Functor.LaxMonoidal.μ (A.act X.deg) Y.obj ((A.act Y.deg).obj Z.obj)) := rfl

@[simp] theorem associator_inv_toFun (X Y Z : HomogeneousCrossedProduct A ω)
    (h : (X ⊗ (Y ⊗ Z)).deg = ((X ⊗ Y) ⊗ Z).deg) :
    (α_ X Y Z).inv.toFun h =
      (ω.ω X.deg Y.deg Z.deg : k) •
        (X.obj ◁ Functor.OplaxMonoidal.δ (A.act X.deg) Y.obj ((A.act Y.deg).obj Z.obj) ≫
          X.obj ◁ ((A.act X.deg).obj Y.obj ◁ (A.mulIso X.deg Y.deg).hom.app Z.obj) ≫
          (α_ X.obj ((A.act X.deg).obj Y.obj) ((A.act (X.deg * Y.deg)).obj Z.obj)).inv) := rfl

@[simp] theorem leftUnitor_hom_toFun (X : HomogeneousCrossedProduct A ω)
    (h : (𝟙_ (HomogeneousCrossedProduct A ω) ⊗ X).deg = X.deg) :
    (λ_ X).hom.toFun h = (λ_ ((A.act 1).obj X.obj)).hom ≫ A.oneIso.hom.app X.obj := rfl
@[simp] theorem leftUnitor_inv_toFun (X : HomogeneousCrossedProduct A ω)
    (h : X.deg = (𝟙_ (HomogeneousCrossedProduct A ω) ⊗ X).deg) :
    (λ_ X).inv.toFun h = A.oneIso.inv.app X.obj ≫ (λ_ ((A.act 1).obj X.obj)).inv := rfl
@[simp] theorem rightUnitor_hom_toFun (X : HomogeneousCrossedProduct A ω)
    (h : (X ⊗ 𝟙_ (HomogeneousCrossedProduct A ω)).deg = X.deg) :
    (ρ_ X).hom.toFun h = X.obj ◁ Functor.OplaxMonoidal.η (A.act X.deg) ≫ (ρ_ X.obj).hom := rfl
@[simp] theorem rightUnitor_inv_toFun (X : HomogeneousCrossedProduct A ω)
    (h : X.deg = (X ⊗ 𝟙_ (HomogeneousCrossedProduct A ω)).deg) :
    (ρ_ X).inv.toFun h = (ρ_ X.obj).inv ≫ X.obj ◁ Functor.LaxMonoidal.ε (A.act X.deg) := rfl

private lemma whiskerLeft_zero_aux {X Y₁ Y₂ : HomogeneousCrossedProduct A ω} :
    X ◁ (0 : Y₁ ⟶ Y₂) = 0 :=
  hom_ext fun _ ↦ by
    rw [whiskerLeft_toFun, zero_toFun, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero,
      zero_toFun]

private lemma zero_whiskerRight_aux {X₁ X₂ Y : HomogeneousCrossedProduct A ω} :
    (0 : X₁ ⟶ X₂) ▷ Y = 0 :=
  hom_ext fun _ ↦ by
    rw [whiskerRight_toFun, zero_toFun, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      zero_toFun]

private lemma whiskerLeft_id_aux (X Y : HomogeneousCrossedProduct A ω) :
    X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  hom_ext fun _ ↦ by
    rw [whiskerLeft_toFun, id_toFun, Functor.map_id, MonoidalCategory.whiskerLeft_id, id_toFun]; rfl

private lemma id_whiskerRight_aux (X Y : HomogeneousCrossedProduct A ω) :
    𝟙 X ▷ Y = 𝟙 (X ⊗ Y) :=
  hom_ext fun _ ↦ by
    rw [whiskerRight_toFun, id_toFun, MonoidalCategory.id_whiskerRight, eqToHom_refl,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, id_toFun]; rfl

private lemma tensorHom_comp_tensorHom_aux
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : HomogeneousCrossedProduct A ω}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  by_cases h1 : X₁.deg = Y₁.deg; swap
  · rw [hom_eq_zero_of_deg_ne h1 f₁]; change (0 ▷ X₂ ≫ _) ≫ _ = (0 ≫ _) ▷ X₂ ≫ _
    rw [zero_whiskerRight_aux, Limits.zero_comp, Limits.zero_comp, Limits.zero_comp,
      zero_whiskerRight_aux, Limits.zero_comp]
  by_cases h2 : X₂.deg = Y₂.deg; swap
  · rw [hom_eq_zero_of_deg_ne h2 f₂]; change (_ ≫ Y₁ ◁ 0) ≫ _ = _ ▷ X₂ ≫ Z₁ ◁ (0 ≫ _)
    rw [whiskerLeft_zero_aux, Limits.comp_zero, Limits.zero_comp, Limits.zero_comp,
      whiskerLeft_zero_aux, Limits.comp_zero]
  by_cases h3 : Y₁.deg = Z₁.deg; swap
  · rw [hom_eq_zero_of_deg_ne h3 g₁]; change _ ≫ (0 ▷ Y₂ ≫ _) = (_ ≫ 0) ▷ X₂ ≫ _
    rw [zero_whiskerRight_aux, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero,
      zero_whiskerRight_aux, Limits.zero_comp]
  by_cases h4 : Y₂.deg = Z₂.deg; swap
  · rw [hom_eq_zero_of_deg_ne h4 g₂]; change _ ≫ (_ ≫ Z₁ ◁ 0) = _ ▷ X₂ ≫ Z₁ ◁ (_ ≫ 0)
    rw [whiskerLeft_zero_aux, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero,
      whiskerLeft_zero_aux, Limits.comp_zero]
  rcases X₁ with ⟨V₁, a₁⟩; rcases Y₁ with ⟨W₁, b₁⟩; rcases Z₁ with ⟨U₁, c₁⟩
  rcases X₂ with ⟨V₂, a₂⟩; rcases Y₂ with ⟨W₂, b₂⟩; rcases Z₂ with ⟨U₂, c₂⟩
  dsimp at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4
  refine hom_ext fun _ ↦ ?_
  change (((f₁ ▷ mk V₂ a₂) ≫ (mk W₁ a₁ ◁ f₂)) ≫
      ((g₁ ▷ mk W₂ a₂) ≫ (mk U₁ a₁ ◁ g₂))).toFun _ =
    (((f₁ ≫ g₁) ▷ mk V₂ a₂) ≫ (mk U₁ a₁ ◁ (f₂ ≫ g₂))).toFun _
  rw [comp_toFun_eq (f₁ ▷ mk V₂ a₂ ≫ mk W₁ a₁ ◁ f₂) (g₁ ▷ mk W₂ a₂ ≫ mk U₁ a₁ ◁ g₂) rfl _,
    comp_toFun_eq (f₁ ▷ mk V₂ a₂) (mk W₁ a₁ ◁ f₂) rfl rfl,
    comp_toFun_eq ((f₁ ≫ g₁) ▷ mk V₂ a₂) (mk U₁ a₁ ◁ (f₂ ≫ g₂)) rfl _,
    comp_toFun_eq (g₁ ▷ mk W₂ a₂) (mk U₁ a₁ ◁ g₂) rfl rfl]
  simp only [whiskerRight_toFun, whiskerLeft_toFun, mk_obj, mk_deg, eqToHom_refl,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, Functor.map_comp,
    comp_toFun_eq f₁ g₁ rfl rfl, comp_toFun_eq f₂ g₂ rfl rfl]
  slice_lhs 2 3 => rw [whisker_exchange]
  slice_lhs 1 2 => rw [← comp_whiskerRight]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp]

private lemma associator_naturality_aux {X₁ X₂ X₃ Y₁ Y₂ Y₃ : HomogeneousCrossedProduct A ω}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  by_cases h1 : X₁.deg = Y₁.deg; swap
  · rw [hom_eq_zero_of_deg_ne h1 f₁]
    change ((0 ▷ X₂ ≫ _) ▷ X₃ ≫ _) ≫ _ = _ ≫ (0 ▷ (X₂ ⊗ X₃) ≫ _)
    rw [zero_whiskerRight_aux, Limits.zero_comp, zero_whiskerRight_aux, Limits.zero_comp,
      Limits.zero_comp, zero_whiskerRight_aux, Limits.zero_comp, Limits.comp_zero]
  by_cases h2 : X₂.deg = Y₂.deg; swap
  · rw [hom_eq_zero_of_deg_ne h2 f₂]
    change ((_ ≫ Y₁ ◁ 0) ▷ X₃ ≫ _) ≫ _ = _ ≫ (_ ≫ Y₁ ◁ (0 ▷ X₃ ≫ _))
    rw [whiskerLeft_zero_aux, Limits.comp_zero, zero_whiskerRight_aux, Limits.zero_comp,
      Limits.zero_comp, zero_whiskerRight_aux, Limits.zero_comp, whiskerLeft_zero_aux,
      Limits.comp_zero, Limits.comp_zero]
  by_cases h3 : X₃.deg = Y₃.deg; swap
  · rw [hom_eq_zero_of_deg_ne h3 f₃]
    change (_ ≫ (Y₁ ⊗ Y₂) ◁ 0) ≫ _ = _ ≫ (_ ≫ Y₁ ◁ (_ ≫ Y₂ ◁ 0))
    rw [whiskerLeft_zero_aux, Limits.comp_zero, Limits.zero_comp, whiskerLeft_zero_aux,
      Limits.comp_zero, whiskerLeft_zero_aux, Limits.comp_zero, Limits.comp_zero]
  rcases X₁ with ⟨V₁, g₁⟩; rcases X₂ with ⟨V₂, g₂⟩; rcases X₃ with ⟨V₃, g₃⟩
  rcases Y₁ with ⟨W₁, k₁⟩; rcases Y₂ with ⟨W₂, k₂⟩; rcases Y₃ with ⟨W₃, k₃⟩
  dsimp at h1 h2 h3; subst h1; subst h2; subst h3
  refine hom_ext fun _ ↦ ?_
  change ((((f₁ ▷ mk V₂ g₂ ≫ mk W₁ g₁ ◁ f₂) ▷ mk V₃ g₃) ≫
      (mk W₁ g₁ ⊗ mk W₂ g₂) ◁ f₃) ≫ (α_ (mk W₁ g₁) (mk W₂ g₂) (mk W₃ g₃)).hom).toFun _ =
    ((α_ (mk V₁ g₁) (mk V₂ g₂) (mk V₃ g₃)).hom ≫
      (f₁ ▷ (mk V₂ g₂ ⊗ mk V₃ g₃) ≫
        mk W₁ g₁ ◁ (f₂ ▷ mk V₃ g₃ ≫ mk W₂ g₂ ◁ f₃))).toFun _
  rw [comp_toFun_eq ((f₁ ▷ mk V₂ g₂ ≫ mk W₁ g₁ ◁ f₂) ▷ mk V₃ g₃ ≫ (mk W₁ g₁ ⊗ mk W₂ g₂) ◁ f₃)
      (α_ (mk W₁ g₁) (mk W₂ g₂) (mk W₃ g₃)).hom rfl _,
    comp_toFun_eq (α_ (mk V₁ g₁) (mk V₂ g₂) (mk V₃ g₃)).hom _ (mul_assoc g₁ g₂ g₃) _,
    comp_toFun_eq ((f₁ ▷ mk V₂ g₂ ≫ mk W₁ g₁ ◁ f₂) ▷ mk V₃ g₃) ((mk W₁ g₁ ⊗ mk W₂ g₂) ◁ f₃) rfl rfl,
    comp_toFun_eq (f₁ ▷ (mk V₂ g₂ ⊗ mk V₃ g₃)) _ rfl _]
  simp only [whiskerRight_toFun, whiskerLeft_toFun, associator_hom_toFun, tensorObj_obj,
    tensorObj_deg, mk_obj, mk_deg, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [comp_toFun_eq (f₁ ▷ mk V₂ g₂) (mk W₁ g₁ ◁ f₂) rfl rfl,
    comp_toFun_eq (f₂ ▷ mk V₃ g₃) (mk W₂ g₂ ◁ f₃) rfl rfl]
  simp only [whiskerRight_toFun, whiskerLeft_toFun, mk_obj, mk_deg, eqToHom_refl,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, Linear.comp_smul, Linear.smul_comp]
  congr 1; simp only [Category.assoc]
  have h1 : (f₁.toFun rfl ▷ (A.act g₁).obj V₂ ≫ W₁ ◁ (A.act g₁).map (f₂.toFun rfl)) ▷
      (A.act (g₁ * g₂)).obj V₃ ≫
      (W₁ ⊗ (A.act g₁).obj W₂) ◁ (A.act (g₁ * g₂)).map (f₃.toFun rfl) ≫
      (α_ W₁ ((A.act g₁).obj W₂) ((A.act (g₁ * g₂)).obj W₃)).hom =
      (α_ V₁ ((A.act g₁).obj V₂) ((A.act (g₁ * g₂)).obj V₃)).hom ≫
      f₁.toFun rfl ▷ ((A.act g₁).obj V₂ ⊗ (A.act (g₁ * g₂)).obj V₃) ≫
      W₁ ◁ ((A.act g₁).map (f₂.toFun rfl) ▷ (A.act (g₁ * g₂)).obj V₃ ≫
        (A.act g₁).obj W₂ ◁ (A.act (g₁ * g₂)).map (f₃.toFun rfl)) := by
    simp only [← tensorHom_def]
    rw [← Category.assoc, ← tensorHom_def, associator_naturality]
  slice_lhs 1 3 => rw [h1]
  simp only [Category.assoc]
  slice_rhs 3 4 => rw [whisker_exchange]
  slice_rhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  simp only [← MonoidalCategory.whiskerLeft_comp]; congr 1
  simp only [← tensorHom_def]
  have hnat := ((A.mulIso g₁ g₂).inv).naturality (f₃.toFun rfl)
  dsimp at hnat
  have hstep1 : ((A.act g₁).map (f₂.toFun rfl) ⊗ₘ (A.act (g₁ * g₂)).map (f₃.toFun rfl)) ≫
      ((A.act g₁).obj W₂ ◁ (A.mulIso g₁ g₂).inv.app W₃) =
      ((A.act g₁).obj V₂ ◁ (A.mulIso g₁ g₂).inv.app V₃) ≫
      ((A.act g₁).map (f₂.toFun rfl) ⊗ₘ (A.act g₁).map ((A.act g₂).map (f₃.toFun rfl))) := by
    have hex2 : (A.act g₁).map (f₂.toFun rfl) ▷ (A.act (g₁ * g₂)).obj V₃ ≫
        (A.act g₁).obj W₂ ◁ (A.mulIso g₁ g₂).inv.app V₃ =
        (A.act g₁).obj V₂ ◁ (A.mulIso g₁ g₂).inv.app V₃ ≫
          (A.act g₁).map (f₂.toFun rfl) ▷ (A.act g₁).obj ((A.act g₂).obj V₃) :=
      (whisker_exchange ((A.act g₁).map (f₂.toFun rfl)) ((A.mulIso g₁ g₂).inv.app V₃)).symm
    simp only [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hnat]
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hex2, Category.assoc]; rfl
  rw [← Category.assoc, hstep1, Category.assoc, Functor.LaxMonoidal.μ_natural]

private lemma leftUnitor_naturality_aux {X Y : HomogeneousCrossedProduct A ω} (f : X ⟶ Y) :
    𝟙_ (HomogeneousCrossedProduct A ω) ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  by_cases h : X.deg = Y.deg; swap
  · rw [hom_eq_zero_of_deg_ne h f, whiskerLeft_zero_aux, Limits.zero_comp, Limits.comp_zero]
  rcases X with ⟨V, g⟩; rcases Y with ⟨W, g'⟩
  dsimp at h; subst h
  refine hom_ext fun _ ↦ ?_
  rw [comp_toFun_eq (𝟙_ (HomogeneousCrossedProduct A ω) ◁ f) (λ_ (mk W g)).hom rfl _,
    comp_toFun_eq (λ_ (mk V g)).hom f (one_mul g) _]
  simp only [whiskerLeft_toFun, leftUnitor_hom_toFun, tensorUnit_obj, tensorUnit_deg, mk_obj,
    Category.assoc]
  have hnat := A.oneIso.hom.naturality (f.toFun rfl)
  dsimp at hnat
  rw [leftUnitor_naturality_assoc, ← Category.assoc, ← hnat]; simp

private lemma rightUnitor_naturality_aux {X Y : HomogeneousCrossedProduct A ω} (f : X ⟶ Y) :
    f ▷ 𝟙_ (HomogeneousCrossedProduct A ω) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  by_cases h : X.deg = Y.deg; swap
  · rw [hom_eq_zero_of_deg_ne h f, zero_whiskerRight_aux, Limits.zero_comp, Limits.comp_zero]
  rcases X with ⟨V, g⟩; rcases Y with ⟨W, g'⟩
  dsimp at h; subst h
  refine hom_ext fun _ ↦ ?_
  rw [comp_toFun_eq (f ▷ 𝟙_ (HomogeneousCrossedProduct A ω)) (ρ_ (mk W g)).hom rfl _,
    comp_toFun_eq (ρ_ (mk V g)).hom f (mul_one g) _]
  simp only [whiskerRight_toFun, rightUnitor_hom_toFun, tensorUnit_obj, mk_obj, mk_deg,
    eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

private lemma triangle_aux (X Y : HomogeneousCrossedProduct A ω) :
    (α_ X (𝟙_ (HomogeneousCrossedProduct A ω)) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y := by
  refine hom_ext fun _ ↦ ?_
  rw [comp_toFun_eq (α_ X (𝟙_ (HomogeneousCrossedProduct A ω)) Y).hom _ (mul_assoc X.deg 1 Y.deg) _]
  rcases X with ⟨V, g⟩; rcases Y with ⟨W, h⟩
  simp only [associator_hom_toFun, whiskerLeft_toFun, leftUnitor_hom_toFun, rightUnitor_hom_toFun,
    whiskerRight_toFun, tensorObj_deg, tensorUnit_obj, tensorUnit_deg, mk_obj, mk_deg, ω.one_mid,
    inv_one, Units.val_one, one_smul, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  have hlunit : Functor.LaxMonoidal.μ (A.act g) (𝟙_ C) ((A.act 1).obj W) ≫
      (A.act g).map (λ_ ((A.act 1).obj W)).hom =
      Functor.OplaxMonoidal.η (A.act g) ▷ (A.act g).obj ((A.act 1).obj W) ≫
        (λ_ ((A.act g).obj ((A.act 1).obj W))).hom := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε (A.act g) ▷ (A.act g).obj ((A.act 1).obj W)),
      ← Functor.LaxMonoidal.left_unitality, ← comp_whiskerRight_assoc,
      Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp]
  have hex : (A.act g).obj (𝟙_ C) ◁ (A.mulIso g 1).inv.app W ≫
      Functor.OplaxMonoidal.η (A.act g) ▷ (A.act g).obj ((A.act 1).obj W) =
      Functor.OplaxMonoidal.η (A.act g) ▷ (A.act (g * 1)).obj W ≫
        𝟙_ C ◁ (A.mulIso g 1).inv.app W :=
    whisker_exchange (Functor.OplaxMonoidal.η (A.act g)) ((A.mulIso g 1).inv.app W)
  have hlun : 𝟙_ C ◁ (A.mulIso g 1).inv.app W ≫ (λ_ ((A.act g).obj ((A.act 1).obj W))).hom =
      (λ_ ((A.act (g * 1)).obj W)).hom ≫ (A.mulIso g 1).inv.app W :=
    leftUnitor_naturality ((A.mulIso g 1).inv.app W)
  slice_lhs 3 4 =>
    rw [← MonoidalCategory.whiskerLeft_comp, hlunit, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 2 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, hex, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 =>
    rw [← MonoidalCategory.whiskerLeft_comp, hlun, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 4 5 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← A.right_unit g W, Iso.inv_hom_id_app_assoc]
  slice_lhs 1 2 => rw [← associator_naturality_middle]
  slice_lhs 2 3 => rw [MonoidalCategory.triangle]

private lemma pentagon_aux (W X Y Z : HomogeneousCrossedProduct A ω) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  refine hom_ext fun _ ↦ ?_
  rw [comp_toFun_eq ((α_ W X Y).hom ▷ Z) _ (congrArg (· * Z.deg) (mul_assoc W.deg X.deg Y.deg)) _,
    comp_toFun_eq (α_ W (X ⊗ Y) Z).hom _ (mul_assoc W.deg (X.deg * Y.deg) Z.deg) _,
    comp_toFun_eq (α_ (W ⊗ X) Y Z).hom _ (mul_assoc (W.deg * X.deg) Y.deg Z.deg) _]
  rcases W with ⟨V₁, g₁⟩; rcases X with ⟨V₂, g₂⟩
  rcases Y with ⟨V₃, g₃⟩; rcases Z with ⟨V₄, g₄⟩
  simp only [whiskerRight_toFun, whiskerLeft_toFun, associator_hom_toFun, tensorObj_obj,
    tensorObj_deg, mk_obj, mk_deg, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul,
    smul_smul]
  have hpent : (((ω.ω g₂ g₃ g₄)⁻¹ : kˣ) : k) * (((ω.ω g₁ (g₂ * g₃) g₄)⁻¹ : kˣ) : k) *
        (((ω.ω g₁ g₂ g₃)⁻¹ : kˣ) : k) =
      (((ω.ω g₁ g₂ (g₃ * g₄))⁻¹ : kˣ) : k) * (((ω.ω (g₁ * g₂) g₃ g₄)⁻¹ : kˣ) : k) := by
    have h := congrArg (fun u : kˣ ↦ ((u⁻¹ : kˣ) : k)) (ω.pentagon g₁ g₂ g₃ g₄)
    simp only [mul_inv, Units.val_mul] at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  rw [hpent]
  congr 1
  simp only [comp_whiskerRight, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  slice_rhs 3 4 => rw [associator_naturality_right]
  slice_rhs 2 3 => rw [associator_naturality_right]
  slice_rhs 1 2 => rw [← MonoidalCategory.pentagon]
  slice_lhs 4 5 => rw [associator_naturality_right]
  slice_lhs 3 4 => rw [associator_naturality_middle]
  slice_lhs 2 3 => rw [associator_naturality_middle]
  simp only [Category.assoc]
  congr 2
  simp only [← MonoidalCategory.whiskerLeft_comp]; congr 1
  slice_lhs 2 3 => rw [← whisker_exchange]
  slice_lhs 3 4 => rw [← whisker_exchange]
  slice_lhs 4 6 =>
    dsimp only [Functor.comp_obj]
    rw [Functor.LaxMonoidal.associativity (A.act g₁) V₂ ((A.act g₂).obj V₃)
      ((A.act (g₂ * g₃)).obj V₄)]
  slice_lhs 3 4 => dsimp only [Functor.comp_obj]; rw [associator_naturality_right]
  slice_lhs 2 3 => dsimp only [Functor.comp_obj]; rw [associator_naturality_right]
  slice_lhs 1 2 => dsimp only [Functor.comp_obj]; rw [associator_naturality_middle]
  simp only [Category.assoc]
  congr 1
  slice_lhs 5 6 => rw [← Functor.LaxMonoidal.μ_natural_right]
  slice_lhs 6 7 => rw [← Functor.LaxMonoidal.μ_natural_right]
  slice_lhs 4 5 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.LaxMonoidal.μ_natural_right,
      MonoidalCategory.whiskerLeft_comp]
  have hten := NatTrans.IsMonoidal.tensor (τ := (A.mulIso g₁ g₂).inv) V₃ ((A.act g₃).obj V₄)
  dsimp at hten
  slice_rhs 2 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, hten, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  slice_lhs 1 6 => simp only [← MonoidalCategory.whiskerLeft_comp]
  slice_rhs 1 5 => simp only [← MonoidalCategory.whiskerLeft_comp]
  congr 1; congr 1
  have hex_rhs : (A.act (g₁ * g₂)).obj V₃ ◁ (A.mulIso (g₁ * g₂) g₃).inv.app V₄ ≫
      (A.mulIso g₁ g₂).inv.app V₃ ▷ (A.act (g₁ * g₂)).obj ((A.act g₃).obj V₄) =
      (A.mulIso g₁ g₂).inv.app V₃ ▷ (A.act ((g₁ * g₂) * g₃)).obj V₄ ≫
        (A.act g₁).obj ((A.act g₂).obj V₃) ◁ (A.mulIso (g₁ * g₂) g₃).inv.app V₄ :=
    whisker_exchange ((A.mulIso g₁ g₂).inv.app V₃) ((A.mulIso (g₁ * g₂) g₃).inv.app V₄)
  slice_rhs 1 2 => rw [hex_rhs]
  simp only [Category.assoc]
  refine congrArg
    (((A.mulIso g₁ g₂).inv.app V₃ ▷ (A.act (g₁ * g₂ * g₃)).obj V₄) ≫ ·) ?_
  slice_lhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      A.assoc_inv g₁ g₂ g₃ V₄, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]; rfl

/-- Monoidal category structure on `HomogeneousCrossedProduct A ω`. -/
instance instMonoidalCategory : MonoidalCategory (HomogeneousCrossedProduct A ω) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id := private fun X₁ X₂ ↦ by
    change (𝟙 X₁ ▷ X₂) ≫ (X₁ ◁ 𝟙 X₂) = 𝟙 (X₁ ⊗ X₂)
    rw [id_whiskerRight_aux, whiskerLeft_id_aux, Category.id_comp]
  tensorHom_comp_tensorHom := private tensorHom_comp_tensorHom_aux
  whiskerLeft_id := private whiskerLeft_id_aux
  id_whiskerRight := private id_whiskerRight_aux
  associator_naturality := private associator_naturality_aux
  leftUnitor_naturality := private leftUnitor_naturality_aux
  rightUnitor_naturality := private rightUnitor_naturality_aux
  pentagon := private pentagon_aux
  triangle := private triangle_aux

/-- `HomogeneousCrossedProduct A ω` is a monoidal preadditive category. -/
instance instMonoidalPreadditive : MonoidalPreadditive (HomogeneousCrossedProduct A ω) where
  whiskerLeft_zero := by
    intros
    exact hom_ext fun _ ↦ by
      rw [whiskerLeft_toFun, zero_toFun, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero,
        zero_toFun]
  zero_whiskerRight := by
    intros
    exact hom_ext fun _ ↦ by
      rw [whiskerRight_toFun, zero_toFun, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
        zero_toFun]
  whiskerLeft_add {X Y Z} f g := hom_ext fun _ ↦ by
    rw [whiskerLeft_toFun, add_toFun, add_toFun, Functor.map_add,
      MonoidalPreadditive.whiskerLeft_add, whiskerLeft_toFun, whiskerLeft_toFun]
  add_whiskerRight {X Y Z} f g := hom_ext fun _ ↦ by
    rw [whiskerRight_toFun, add_toFun, add_toFun, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, whiskerRight_toFun, whiskerRight_toFun]

/-- `HomogeneousCrossedProduct A ω` is a `k`-linear monoidal category. -/
instance instMonoidalLinear : MonoidalLinear k (HomogeneousCrossedProduct A ω) where
  whiskerLeft_smul X Y Z r f := hom_ext fun _ ↦ by
    rw [whiskerLeft_toFun, smul_toFun, smul_toFun, Functor.map_smul,
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_toFun]
  smul_whiskerRight r X Y f Z := hom_ext fun _ ↦ by
    rw [whiskerRight_toFun, smul_toFun, smul_toFun, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, whiskerRight_toFun]

/-- Underlying morphism in `C` of a tensor product of two homogeneous morphisms. -/
theorem tensorHom_toFun {X₁ Y₁ X₂ Y₂ : HomogeneousCrossedProduct A ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h₁ : X₁.deg = Y₁.deg) (h₂ : X₂.deg = Y₂.deg) :
    (f ⊗ₘ g).toFun (congrArg₂ (· * ·) h₁ h₂) =
      f.toFun h₁ ▷ (A.act X₁.deg).obj X₂.obj ≫
        Y₁.obj ◁ eqToHom (congrArg (fun t ↦ (A.act t).obj X₂.obj) h₁) ≫
        Y₁.obj ◁ (A.act Y₁.deg).map (g.toFun h₂) := by
  rw [tensorHom_def, comp_toFun_eq (f ▷ X₂) (Y₁ ◁ g) (congrArg (· * X₂.deg) h₁),
    whiskerRight_toFun, whiskerLeft_toFun, Category.assoc]

/-- Arbitrary-proof form of `tensorHom_toFun`. -/
theorem tensorHom_toFun_eq {X₁ Y₁ X₂ Y₂ : HomogeneousCrossedProduct A ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h₁ : X₁.deg = Y₁.deg) (h₂ : X₂.deg = Y₂.deg) (h : (X₁ ⊗ X₂).deg = (Y₁ ⊗ Y₂).deg) :
    (f ⊗ₘ g).toFun h =
      f.toFun h₁ ▷ (A.act X₁.deg).obj X₂.obj ≫
        Y₁.obj ◁ eqToHom (congrArg (fun t ↦ (A.act t).obj X₂.obj) h₁) ≫
        Y₁.obj ◁ (A.act Y₁.deg).map (g.toFun h₂) :=
  tensorHom_toFun f g h₁ h₂

/-- Tensoring a morphism on the left with mismatched degrees yields `0`. -/
theorem tensorHom_eq_zero_of_deg_ne_left {X₁ Y₁ X₂ Y₂ : HomogeneousCrossedProduct A ω}
    (h : X₁.deg ≠ Y₁.deg) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : f ⊗ₘ g = 0 := by
  rw [hom_eq_zero_of_deg_ne h f, tensorHom_def, MonoidalPreadditive.zero_whiskerRight,
    Limits.zero_comp]

/-- Tensoring a morphism on the right with mismatched degrees yields `0`. -/
theorem tensorHom_eq_zero_of_deg_ne_right {X₁ Y₁ X₂ Y₂ : HomogeneousCrossedProduct A ω}
    (h : X₂.deg ≠ Y₂.deg) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : f ⊗ₘ g = 0 := by
  rw [hom_eq_zero_of_deg_ne h g, tensorHom_def, MonoidalPreadditive.whiskerLeft_zero,
    Limits.comp_zero]

@[simp]
theorem whiskerLeft_mkHom {V W₁ W₂ : C} (σ τ : K) (f : W₁ ⟶ W₂) :
    mk (A := A) (ω := ω) V σ ◁ mkHom f τ = mkHom (V ◁ (A.act σ).map f) (σ * τ) :=
  hom_ext fun _ ↦ rfl

@[simp]
theorem whiskerRight_mkHom {V₁ V₂ W : C} (f : V₁ ⟶ V₂) (σ τ : K) :
    mkHom (A := A) (ω := ω) f σ ▷ mk W τ = mkHom (f ▷ (A.act σ).obj W) (σ * τ) :=
  hom_ext fun _ ↦ by simp

@[simp]
theorem tensorHom_mkHom {V₁ W₁ V₂ W₂ : C} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂) (σ τ : K) :
    mkHom (A := A) (ω := ω) f σ ⊗ₘ mkHom g τ = mkHom (f ⊗ₘ (A.act σ).map g) (σ * τ) := by
  rw [tensorHom_def, whiskerRight_mkHom, whiskerLeft_mkHom, mkHom_comp, tensorHom_def]

/-! ### Object and Group Embeddings -/
/-- Embed an object `V : C` into `HomogeneousCrossedProduct A ω` as `[V, 1]`. -/
def ofObj (V : C) : HomogeneousCrossedProduct A ω := ⟨V, 1⟩

/-- Embed a group element `σ : K` into `HomogeneousCrossedProduct A ω` as `[𝟙_ C, σ]`. -/
def ofGroup (σ : K) : HomogeneousCrossedProduct A ω := ⟨𝟙_ C, σ⟩

@[simp] theorem ofObj_obj (V : C) : (ofObj (A := A) (ω := ω) V).obj = V := rfl
@[simp] theorem ofObj_deg (V : C) : (ofObj (A := A) (ω := ω) V).deg = 1 := rfl
@[simp] theorem ofGroup_obj (σ : K) : (ofGroup (A := A) (ω := ω) σ).obj = 𝟙_ C := rfl
@[simp] theorem ofGroup_deg (σ : K) : (ofGroup (A := A) (ω := ω) σ).deg = σ := rfl

/-- Canonical identification `ofObj (𝟙_ C) ≅ 𝟙_ (HomogeneousCrossedProduct A ω)`. -/
def ofObjOneIso : ofObj (A := A) (ω := ω) (𝟙_ C) ≅ 𝟙_ (HomogeneousCrossedProduct A ω) :=
  Iso.refl _

@[simp] theorem ofObjOneIso_hom :
    (ofObjOneIso (A := A) (ω := ω)).hom = 𝟙 (ofObj (𝟙_ C)) := rfl

@[simp] theorem ofObjOneIso_inv :
    (ofObjOneIso (A := A) (ω := ω)).inv = 𝟙 (ofObj (𝟙_ C)) := rfl

/-- Canonical isomorphism `ofObj V ⊗ ofObj W ≅ ofObj (V ⊗ W)`. -/
def ofObjTensorIso (V W : C) :
    ofObj (A := A) (ω := ω) V ⊗ ofObj W ≅ ofObj (V ⊗ W) where
  hom := ⟨fun _ ↦ V ◁ A.oneIso.hom.app W⟩
  inv := ⟨fun _ ↦ V ◁ A.oneIso.inv.app W⟩
  hom_inv_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (mul_one (1 : K)) _, id_toFun]
    dsimp only [tensorObj_obj, ofObj_obj, ofObj_deg]
    simp [← MonoidalCategory.whiskerLeft_comp]
  inv_hom_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (mul_one (1 : K)).symm _, id_toFun]
    dsimp only [tensorObj_obj, ofObj_obj, ofObj_deg]
    simp [← MonoidalCategory.whiskerLeft_comp]

@[simp] theorem ofObjTensorIso_hom_toFun (V W : C)
    (h : (ofObj (A := A) (ω := ω) V ⊗ ofObj W).deg = (ofObj (V ⊗ W)).deg) :
    (ofObjTensorIso (A := A) (ω := ω) V W).hom.toFun h = V ◁ A.oneIso.hom.app W := rfl

@[simp] theorem ofObjTensorIso_inv_toFun (V W : C)
    (h : (ofObj (A := A) (ω := ω) (V ⊗ W)).deg = (ofObj V ⊗ ofObj W).deg) :
    (ofObjTensorIso (A := A) (ω := ω) V W).inv.toFun h = V ◁ A.oneIso.inv.app W := rfl

/-- Canonical isomorphism `ofObj V ⊗ ofGroup σ ≅ mk V σ`. -/
def ofObjTensorOfGroupIso (V : C) (σ : K) :
    ofObj (A := A) (ω := ω) V ⊗ ofGroup σ ≅ mk V σ where
  hom := ⟨fun _ ↦ V ◁ Functor.OplaxMonoidal.η (A.act 1) ≫ (ρ_ V).hom⟩
  inv := ⟨fun _ ↦ (ρ_ V).inv ≫ V ◁ Functor.LaxMonoidal.ε (A.act 1)⟩
  hom_inv_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (one_mul σ) _, id_toFun]
    dsimp only [tensorObj_obj, ofObj_obj, ofObj_deg, ofGroup_obj]
    rw [Category.assoc, Iso.hom_inv_id_assoc, Functor.Monoidal.whiskerLeft_η_ε]
  inv_hom_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (one_mul σ).symm _, id_toFun]
    dsimp only [tensorObj_obj, ofObj_obj, ofObj_deg, ofGroup_obj, mk_obj]
    rw [Category.assoc, Functor.Monoidal.whiskerLeft_ε_η_assoc, Iso.inv_hom_id]

@[simp] theorem ofObjTensorOfGroupIso_hom_toFun (V : C) (σ : K)
    (h : (ofObj (A := A) (ω := ω) V ⊗ ofGroup σ).deg = (mk V σ).deg) :
    (ofObjTensorOfGroupIso (A := A) (ω := ω) V σ).hom.toFun h =
      V ◁ Functor.OplaxMonoidal.η (A.act 1) ≫ (ρ_ V).hom := rfl

@[simp] theorem ofObjTensorOfGroupIso_inv_toFun (V : C) (σ : K)
    (h : (mk (A := A) (ω := ω) V σ).deg = (ofObj V ⊗ ofGroup σ).deg) :
    (ofObjTensorOfGroupIso (A := A) (ω := ω) V σ).inv.toFun h =
      (ρ_ V).inv ≫ V ◁ Functor.LaxMonoidal.ε (A.act 1) := rfl

/-- Canonical isomorphism `ofGroup σ ⊗ ofObj V ≅ mk ((A.act σ).obj V) σ`. -/
def ofGroupTensorOfObjIso (σ : K) (V : C) :
    ofGroup (A := A) (ω := ω) σ ⊗ ofObj V ≅ mk ((A.act σ).obj V) σ where
  hom := ⟨fun _ ↦ (λ_ ((A.act σ).obj V)).hom⟩
  inv := ⟨fun _ ↦ (λ_ ((A.act σ).obj V)).inv⟩
  hom_inv_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (mul_one σ) _, id_toFun]
    simp
  inv_hom_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (mul_one σ).symm _, id_toFun]
    simp

@[simp] theorem ofGroupTensorOfObjIso_hom_toFun (σ : K) (V : C)
    (h : (ofGroup (A := A) (ω := ω) σ ⊗ ofObj V).deg = (mk ((A.act σ).obj V) σ).deg) :
    (ofGroupTensorOfObjIso (A := A) (ω := ω) σ V).hom.toFun h =
      (λ_ ((A.act σ).obj V)).hom := rfl

@[simp] theorem ofGroupTensorOfObjIso_inv_toFun (σ : K) (V : C)
    (h : (mk (A := A) (ω := ω) ((A.act σ).obj V) σ).deg = (ofGroup σ ⊗ ofObj V).deg) :
    (ofGroupTensorOfObjIso (A := A) (ω := ω) σ V).inv.toFun h =
      (λ_ ((A.act σ).obj V)).inv := rfl

/-- Canonical identification `ofGroup 1 ≅ 𝟙_ (HomogeneousCrossedProduct A ω)`. -/
def ofGroupOneIso : ofGroup (A := A) (ω := ω) 1 ≅ 𝟙_ (HomogeneousCrossedProduct A ω) :=
  Iso.refl _

@[simp] theorem ofGroupOneIso_hom :
    (ofGroupOneIso (A := A) (ω := ω)).hom = 𝟙 (ofGroup 1) := rfl

@[simp] theorem ofGroupOneIso_inv :
    (ofGroupOneIso (A := A) (ω := ω)).inv = 𝟙 (ofGroup 1) := rfl

/-- Canonical isomorphism `ofGroup σ ⊗ ofGroup τ ≅ ofGroup (σ * τ)`. -/
def ofGroupMulIso (σ τ : K) :
    ofGroup (A := A) (ω := ω) σ ⊗ ofGroup τ ≅ ofGroup (σ * τ) where
  hom := ⟨fun _ ↦ (λ_ ((A.act σ).obj (𝟙_ C))).hom ≫ Functor.OplaxMonoidal.η (A.act σ)⟩
  inv := ⟨fun _ ↦ Functor.LaxMonoidal.ε (A.act σ) ≫ (λ_ ((A.act σ).obj (𝟙_ C))).inv⟩
  hom_inv_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (rfl : σ * τ = σ * τ) _, id_toFun]
    dsimp only [tensorObj_obj, ofGroup_obj, ofGroup_deg]
    rw [Category.assoc, Functor.Monoidal.η_ε_assoc, Iso.hom_inv_id]
  inv_hom_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (rfl : σ * τ = σ * τ) _, id_toFun]
    dsimp only [tensorObj_obj, ofGroup_obj, ofGroup_deg]
    rw [Category.assoc, Iso.inv_hom_id_assoc, Functor.Monoidal.ε_η]

@[simp] theorem ofGroupMulIso_hom_toFun (σ τ : K)
    (h : (ofGroup (A := A) (ω := ω) σ ⊗ ofGroup τ).deg = (ofGroup (σ * τ)).deg) :
    (ofGroupMulIso (A := A) (ω := ω) σ τ).hom.toFun h =
      (λ_ ((A.act σ).obj (𝟙_ C))).hom ≫ Functor.OplaxMonoidal.η (A.act σ) := rfl

@[simp] theorem ofGroupMulIso_inv_toFun (σ τ : K)
    (h : (ofGroup (A := A) (ω := ω) (σ * τ)).deg = (ofGroup σ ⊗ ofGroup τ).deg) :
    (ofGroupMulIso (A := A) (ω := ω) σ τ).inv.toFun h =
      Functor.LaxMonoidal.ε (A.act σ) ≫ (λ_ ((A.act σ).obj (𝟙_ C))).inv := rfl

/-- Right invertibility isomorphism `ofGroup σ ⊗ ofGroup σ⁻¹ ≅ 𝟙_`. -/
def ofGroupInvIso (σ : K) :
    ofGroup (A := A) (ω := ω) σ ⊗ ofGroup σ⁻¹ ≅ 𝟙_ (HomogeneousCrossedProduct A ω) where
  hom := ⟨fun _ ↦ (λ_ ((A.act σ).obj (𝟙_ C))).hom ≫ Functor.OplaxMonoidal.η (A.act σ)⟩
  inv := ⟨fun _ ↦ Functor.LaxMonoidal.ε (A.act σ) ≫ (λ_ ((A.act σ).obj (𝟙_ C))).inv⟩
  hom_inv_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (mul_inv_cancel σ) _, id_toFun]
    dsimp only [tensorObj_obj, ofGroup_obj, ofGroup_deg]
    rw [Category.assoc, Functor.Monoidal.η_ε_assoc, Iso.hom_inv_id]
  inv_hom_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (mul_inv_cancel σ).symm _, id_toFun]
    dsimp only [tensorObj_obj, ofGroup_obj, ofGroup_deg, tensorUnit_obj]
    rw [Category.assoc, Iso.inv_hom_id_assoc, Functor.Monoidal.ε_η]

@[simp] theorem ofGroupInvIso_hom_toFun (σ : K)
    (h : (ofGroup (A := A) (ω := ω) σ ⊗ ofGroup σ⁻¹).deg =
      (𝟙_ (HomogeneousCrossedProduct A ω)).deg) :
    (ofGroupInvIso (A := A) (ω := ω) σ).hom.toFun h =
      (λ_ ((A.act σ).obj (𝟙_ C))).hom ≫ Functor.OplaxMonoidal.η (A.act σ) := rfl

@[simp] theorem ofGroupInvIso_inv_toFun (σ : K)
    (h : (𝟙_ (HomogeneousCrossedProduct A ω)).deg =
      (ofGroup (A := A) (ω := ω) σ ⊗ ofGroup σ⁻¹).deg) :
    (ofGroupInvIso (A := A) (ω := ω) σ).inv.toFun h =
      Functor.LaxMonoidal.ε (A.act σ) ≫ (λ_ ((A.act σ).obj (𝟙_ C))).inv := rfl

/-- Left invertibility isomorphism `ofGroup σ⁻¹ ⊗ ofGroup σ ≅ 𝟙_`. -/
def ofGroupInvIsoLeft (σ : K) :
    ofGroup (A := A) (ω := ω) σ⁻¹ ⊗ ofGroup σ ≅ 𝟙_ (HomogeneousCrossedProduct A ω) where
  hom := ⟨fun _ ↦ (λ_ ((A.act σ⁻¹).obj (𝟙_ C))).hom ≫ Functor.OplaxMonoidal.η (A.act σ⁻¹)⟩
  inv := ⟨fun _ ↦ Functor.LaxMonoidal.ε (A.act σ⁻¹) ≫ (λ_ ((A.act σ⁻¹).obj (𝟙_ C))).inv⟩
  hom_inv_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (inv_mul_cancel σ) _, id_toFun]
    dsimp only [tensorObj_obj, ofGroup_obj, ofGroup_deg]
    rw [Category.assoc, Functor.Monoidal.η_ε_assoc, Iso.hom_inv_id]
  inv_hom_id := hom_ext fun _ ↦ by
    rw [comp_toFun_eq _ _ (inv_mul_cancel σ).symm _, id_toFun]
    dsimp only [tensorObj_obj, ofGroup_obj, ofGroup_deg, tensorUnit_obj]
    rw [Category.assoc, Iso.inv_hom_id_assoc, Functor.Monoidal.ε_η]

@[simp] theorem ofGroupInvIsoLeft_hom_toFun (σ : K)
    (h : (ofGroup (A := A) (ω := ω) σ⁻¹ ⊗ ofGroup σ).deg =
      (𝟙_ (HomogeneousCrossedProduct A ω)).deg) :
    (ofGroupInvIsoLeft (A := A) (ω := ω) σ).hom.toFun h =
      (λ_ ((A.act σ⁻¹).obj (𝟙_ C))).hom ≫ Functor.OplaxMonoidal.η (A.act σ⁻¹) := rfl

@[simp] theorem ofGroupInvIsoLeft_inv_toFun (σ : K)
    (h : (𝟙_ (HomogeneousCrossedProduct A ω)).deg =
      (ofGroup (A := A) (ω := ω) σ⁻¹ ⊗ ofGroup σ).deg) :
    (ofGroupInvIsoLeft (A := A) (ω := ω) σ).inv.toFun h =
      Functor.LaxMonoidal.ε (A.act σ⁻¹) ≫ (λ_ ((A.act σ⁻¹).obj (𝟙_ C))).inv := rfl

end Monoidal

end HomogeneousCrossedProduct

end CategoryTheory.MonoidalCategory
