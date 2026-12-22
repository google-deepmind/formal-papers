module

public import PaperLib.GroupTheory.Semigroup.WreathProduct

import Mathlib.Data.Fintype.Card

/-!
# Transformation Semigroups, Covering Relations, and Iterated Wreath Products

This module develops right transformation semigroups, simulation coverings, faithful
representations, and iterated wreath product classes on finite semigroups:

1. **Right transformation monoids (`Semigroup.EndRight X`)**: the opposite endomorphism monoid
   `(Function.End X)ᵐᵒᵖ` with multiplication `(f * g).unop x = g.unop (f.unop x)` and canonical
   right actions on `X`, subsemigroups, and submonoids.
2. **Faithfulness and regular representations**: `Semigroup.IsFaithfulRightAction`, faithfulness
   of `RightAction.withOne`, and the faithful regular embedding `Semigroup.toEndRightHom` into
   `EndRight (WithOne S)`.
3. **Transformation covering (`Semigroup.Covers`)**: simulation relations via surjective partial
   maps `φ : Y₀ → X`, reflexivity, transitivity, the wreath-product covering congruence
   `Semigroup.Covers.wreath`, and `Semigroup.Covers.to_divides` showing that a covering of a
   faithful transformation semigroup induces semigroup divisibility `Semigroup.Divides`.
4. **Iterated wreath products (`Semigroup.InIteratedWreath`)**: inductive closure of a base class
   of semigroups under finite `WreathProduct` extensions, direct-product closure, and transfer
   through `CoveredByIteratedWreath`.

## Main declarations

- `Semigroup.EndRight`, `Semigroup.EndRight.rightAction`,
  `Semigroup.EndRight.subsemigroupRightAction`, `Semigroup.EndRight.submonoidRightAction`.
- `Semigroup.IsFaithfulRightAction`, `Semigroup.isFaithfulRightAction_withOne`,
  `Semigroup.toEndRightHom`, `Semigroup.toEndRightHom_injective`.
- `Semigroup.WreathProduct.rightAction`, `Semigroup.Covers`, `Semigroup.Covers.refl`,
  `Semigroup.Covers.trans`, `Semigroup.Covers.wreath`, `Semigroup.Covers.to_divides`.
- `Semigroup.InIteratedWreath`, `Semigroup.DividesIteratedWreath`,
  `Semigroup.CoveredByIteratedWreath`.

## References

* Michal Botur, Tomasz Kowalski, *Beyond wreath and block*, arXiv:2509.11610 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

universe u v w

/-! ### 1. Right Transformation Monoids and Faithfulness -/

/-- The right transformation monoid on `X`, defined as `(Function.End X)ᵐᵒᵖ` so that
`(f * g).unop x = g.unop (f.unop x)`. -/
abbrev EndRight (X : Type*) : Type _ := (Function.End X)ᵐᵒᵖ

namespace EndRight

/-- Construct an element of `EndRight X` from a self-map `f : X → X`. -/
def of (X : Type*) (f : X → X) : EndRight X := MulOpposite.op (f : Function.End X)

@[simp, grind =]
lemma of_unop (X : Type*) (f : X → X) : ((of X f).unop : X → X) = f := rfl

@[simp, grind =]
lemma one_apply (X : Type*) (x : X) : ((1 : EndRight X).unop : X → X) x = x := rfl

@[simp, grind =]
lemma mul_apply {X : Type*} (f g : EndRight X) (x : X) :
    ((f * g).unop : X → X) x = g.unop (f.unop x) := rfl

@[ext]
lemma ext {X : Type*} {f g : EndRight X} (h : ∀ x : X, f.unop x = g.unop x) : f = g :=
  MulOpposite.unop_injective (funext h)

/-- Canonical right action of `EndRight X` on `X` given by evaluation. -/
def rightAction (X : Type*) : RightAction (EndRight X) X where
  rmul x f := f.unop x
  rmul_assoc _ _ _ := rfl

@[simp, grind =]
lemma rightAction_rmul (X : Type*) (x : X) (f : EndRight X) :
    (rightAction X).rmul x f = f.unop x := rfl

/-- Induced right action of a subsemigroup `U : Subsemigroup (EndRight X)` on `X`. -/
def subsemigroupRightAction {X : Type*} (U : Subsemigroup (EndRight X)) :
    RightAction U X where
  rmul x u := u.val.unop x
  rmul_assoc _ _ _ := rfl

@[simp, grind =]
lemma subsemigroupRightAction_rmul {X : Type*} (U : Subsemigroup (EndRight X))
    (x : X) (u : U) : (subsemigroupRightAction U).rmul x u = u.val.unop x := rfl

/-- Induced right action of a submonoid `M : Submonoid (EndRight X)` on `X`. -/
def submonoidRightAction {X : Type*} (M : Submonoid (EndRight X)) :
    RightAction M X where
  rmul x m := m.val.unop x
  rmul_assoc _ _ _ := rfl

@[simp, grind =]
lemma submonoidRightAction_rmul {X : Type*} (M : Submonoid (EndRight X))
    (x : X) (m : M) : (submonoidRightAction M).rmul x m = m.val.unop x := rfl

end EndRight

/-- A right action `act : RightAction S X` is *faithful* if distinct elements of `S` induce
distinct self-maps of `X`. -/
def IsFaithfulRightAction {S : Type u} {X : Type w} [Semigroup S] (act : RightAction S X) : Prop :=
  ∀ a b : S, (∀ x : X, act.rmul x a = act.rmul x b) → a = b

lemma isFaithfulRightAction_def {S : Type u} {X : Type w} [Semigroup S]
    (act : RightAction S X) :
    IsFaithfulRightAction act = (∀ a b : S, (∀ x : X, act.rmul x a = act.rmul x b) → a = b) :=
  rfl

@[simp, grind =]
theorem isFaithfulRightAction_iff {S : Type u} {X : Type w} [Semigroup S]
    {act : RightAction S X} :
    IsFaithfulRightAction act ↔ ∀ a b : S, (∀ x : X, act.rmul x a = act.rmul x b) → a = b :=
  Iff.rfl

/-- The right regular action of `S` on `WithOne S` is always faithful. -/
theorem isFaithfulRightAction_withOne (S : Type u) [Semigroup S] :
    IsFaithfulRightAction (RightAction.withOne S) := by
  intro a b h
  have h1 := h 1
  simp only [RightAction.withOne_rmul, one_mul] at h1
  exact WithOne.coe_inj.mp h1

/-- The canonical evaluation action of `EndRight X` on `X` is faithful. -/
theorem isFaithfulRightAction_endRight (X : Type*) :
    IsFaithfulRightAction (EndRight.rightAction X) :=
  fun _ _ h ↦ EndRight.ext h

/-- The induced action of any subsemigroup of `EndRight X` on `X` is faithful. -/
theorem isFaithfulRightAction_subsemigroup {X : Type*} (U : Subsemigroup (EndRight X)) :
    IsFaithfulRightAction (EndRight.subsemigroupRightAction U) :=
  fun _ _ h ↦ Subtype.ext (EndRight.ext h)

/-- The induced action of any submonoid of `EndRight X` on `X` is faithful. -/
theorem isFaithfulRightAction_submonoid {X : Type*} (M : Submonoid (EndRight X)) :
    IsFaithfulRightAction (EndRight.submonoidRightAction M) :=
  fun _ _ h ↦ Subtype.ext (EndRight.ext h)

/-- Canonical faithful right regular homomorphism `S →ₙ* EndRight (WithOne S)`. -/
def toEndRightHom (S : Type u) [Semigroup S] : S →ₙ* EndRight (WithOne S) where
  toFun s := EndRight.of (WithOne S) (fun y ↦ y * (s : WithOne S))
  map_mul' a b := EndRight.ext fun y ↦ by
    change y * ((a * b : S) : WithOne S) = (y * (a : WithOne S)) * (b : WithOne S)
    rw [WithOne.coe_mul, mul_assoc]

/-- Injectivity of the canonical right regular representation `toEndRightHom S`. -/
theorem toEndRightHom_injective (S : Type u) [Semigroup S] :
    Function.Injective (toEndRightHom S) := by
  intro a b h
  have h1 := congrArg (fun f : EndRight (WithOne S) ↦ f.unop (1 : WithOne S)) h
  change (1 : WithOne S) * (a : WithOne S) = (1 : WithOne S) * (b : WithOne S) at h1
  rw [one_mul, one_mul] at h1
  exact WithOne.coe_inj.mp h1

/-- Pull back a `RightAction` along a bijection `e : Y ≃ X`. -/
def RightAction.congr {S : Type u} {X Y : Type*} [Semigroup S]
    (act : RightAction S X) (e : Y ≃ X) : RightAction S Y where
  rmul y s := e.symm (act.rmul (e y) s)
  rmul_assoc y a b := by
    simp only [Equiv.apply_symm_apply, act.rmul_assoc]

@[simp, grind =]
lemma RightAction.congr_rmul {S : Type u} {X Y : Type*} [Semigroup S]
    (act : RightAction S X) (e : Y ≃ X) (y : Y) (s : S) :
    (act.congr e).rmul y s = e.symm (act.rmul (e y) s) := rfl

/-! ### 2. Wreath Product Right Actions and Transformation Coverings -/

namespace WreathProduct

/-- Canonical right action of `WreathProduct H actS` on `X × Y` induced by right actions
`actH : RightAction H Y` and `actS : RightAction S X`:
`(x, y) * (u, a) = (x * a, y * u(x))`. -/
def rightAction {H : Type v} {S : Type u} {X : Type w} {Y : Type*}
    [Semigroup H] [Semigroup S] (actH : RightAction H Y) (actS : RightAction S X) :
    RightAction (WreathProduct H actS) (X × Y) where
  rmul p w := (actS.rmul p.1 w.base, actH.rmul p.2 (w.fn p.1))
  rmul_assoc p a b := by
    ext
    · exact actS.rmul_assoc p.1 a.base b.base
    · exact actH.rmul_assoc p.2 (a.fn p.1) (b.fn (actS.rmul p.1 a.base))

@[simp, grind =]
lemma rightAction_rmul {H : Type v} {S : Type u} {X : Type w} {Y : Type*}
    [Semigroup H] [Semigroup S] (actH : RightAction H Y) (actS : RightAction S X)
    (p : X × Y) (w : WreathProduct H actS) :
    (rightAction actH actS).rmul p w = (actS.rmul p.1 w.base, actH.rmul p.2 (w.fn p.1)) := rfl

end WreathProduct

/-- Transformation semigroup covering (`(X, S) ≺ (Y, T)`): there exist a subset `Y₀ ⊆ Y`
and a surjection `φ : Y₀ → X` such that every `s ∈ S` is covered by some `t ∈ T` preserving
`Y₀` and intertwining `φ`. -/
def Covers {S T X Y : Type*} [Semigroup S] [Semigroup T]
    (actS : RightAction S X) (actT : RightAction T Y) : Prop :=
  ∃ (Y₀ : Set Y) (φ : Y₀ → X), Function.Surjective φ ∧
    ∀ s : S, ∃ t : T, ∃ ht : (∀ y : Y, y ∈ Y₀ → actT.rmul y t ∈ Y₀),
      ∀ y : Y, ∀ hy : y ∈ Y₀, φ ⟨actT.rmul y t, ht y hy⟩ =
        actS.rmul (φ ⟨y, hy⟩) s

namespace Covers

/-- Reflexivity of transformation covering. -/
@[refl]
theorem refl {S X : Type*} [Semigroup S] (act : RightAction S X) : Covers act act :=
  ⟨Set.univ, fun y ↦ y.val, fun x ↦ ⟨⟨x, trivial⟩, rfl⟩,
    fun s ↦ ⟨s, fun _ _ ↦ trivial, fun _ _ ↦ rfl⟩⟩

/-- Equivariant isomorphism of right actions induces a transformation covering. -/
theorem of_mulEquiv_right {S T X Y : Type*} [Semigroup S] [Semigroup T]
    {actS : RightAction S X} {actT : RightAction T Y}
    (eS : S ≃* T) (eX : X ≃ Y)
    (hact : ∀ x s, eX (actS.rmul x s) = actT.rmul (eX x) (eS s)) :
    Covers actS actT :=
  ⟨Set.univ, fun y ↦ eX.symm y.val, fun x ↦ ⟨⟨eX x, trivial⟩, eX.symm_apply_apply x⟩,
    fun s ↦ ⟨eS s, fun _ _ ↦ trivial, fun y _ ↦ eX.injective (by
      change eX (eX.symm (actT.rmul y (eS s))) = eX (actS.rmul (eX.symm y) s)
      rw [eX.apply_symm_apply, hact, eX.apply_symm_apply])⟩⟩

/-- A right action is covered by its pullback along an equivalence `Y ≃ X`. -/
theorem of_equiv {S X Y : Type*} [Semigroup S] (act : RightAction S X) (e : Y ≃ X) :
    Covers act (act.congr e) :=
  ⟨Set.univ, fun y ↦ e y.val, fun x ↦ ⟨⟨e.symm x, trivial⟩, e.apply_symm_apply x⟩,
    fun s ↦ ⟨s, fun _ _ ↦ trivial, fun y _ ↦ by simp⟩⟩

/-- The pullback of a right action along `Y ≃ X` is covered by the original action. -/
theorem of_equiv_symm {S X Y : Type*} [Semigroup S] (act : RightAction S X) (e : Y ≃ X) :
    Covers (act.congr e) act :=
  ⟨Set.univ, fun x ↦ e.symm x.val, fun y ↦ ⟨⟨e y, trivial⟩, e.symm_apply_apply y⟩,
    fun s ↦ ⟨s, fun _ _ ↦ trivial, fun x _ ↦ by simp⟩⟩

/-- Transitivity of transformation covering. -/
theorem trans {S T W X Y Z : Type*} [Semigroup S] [Semigroup T] [Semigroup W]
    {actS : RightAction S X} {actT : RightAction T Y} {actW : RightAction W Z}
    (h₁ : Covers actS actT) (h₂ : Covers actT actW) : Covers actS actW := by
  rcases h₁ with ⟨Y₀, φ₁, hφ₁, hcov₁⟩
  rcases h₂ with ⟨Z₀, φ₂, hφ₂, hcov₂⟩
  let Z₁ : Set Z := {z : Z | ∃ hz : z ∈ Z₀, φ₂ ⟨z, hz⟩ ∈ Y₀}
  let Φ : Z₁ → X := fun z ↦ φ₁ ⟨φ₂ ⟨z.val, z.property.1⟩, z.property.2⟩
  refine ⟨Z₁, Φ, fun x ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨⟨y, hy⟩, hyx⟩ := hφ₁ x
    obtain ⟨⟨z, hz⟩, hzy⟩ := hφ₂ y
    refine ⟨⟨z, hz, hzy.symm ▸ hy⟩, ?_⟩
    change φ₁ ⟨φ₂ ⟨z, hz⟩, hzy.symm ▸ hy⟩ = x
    have hEq : (⟨φ₂ ⟨z, hz⟩, hzy.symm ▸ hy⟩ : Y₀) = ⟨y, hy⟩ := Subtype.ext hzy
    rw [hEq, hyx]
  · obtain ⟨t, ht₁, ht₂⟩ := hcov₁ s
    obtain ⟨w, hw₁, hw₂⟩ := hcov₂ t
    refine ⟨w, ?_, ?_⟩
    · intro z hz
      exact ⟨hw₁ z hz.1, by rw [hw₂ z hz.1]; exact ht₁ (φ₂ ⟨z, hz.1⟩) hz.2⟩
    · intro z hz
      change φ₁ ⟨φ₂ ⟨actW.rmul z w, hw₁ z hz.1⟩, _⟩ = actS.rmul (φ₁ ⟨φ₂ ⟨z, hz.1⟩, hz.2⟩) s
      have hsub : (⟨φ₂ ⟨actW.rmul z w, hw₁ z hz.1⟩, by
            rw [hw₂ z hz.1]; exact ht₁ _ hz.2⟩ : Y₀) =
          ⟨actT.rmul (φ₂ ⟨z, hz.1⟩) t, ht₁ _ hz.2⟩ :=
        Subtype.ext (hw₂ z hz.1)
      rw [hsub]
      exact ht₂ (φ₂ ⟨z, hz.1⟩) hz.2

/-- **Wreath-product congruence of coverings**: if `(Y₁, H₁) ≺ (Y₂, H₂)` and `(X₁, S₁) ≺ (X₂, S₂)`
with `H₂` nonempty, then `H₁ ≀ (X₁, S₁)` covers `H₂ ≀ (X₂, S₂)`. -/
theorem wreath {H₁ H₂ S₁ S₂ X₁ X₂ Y₁ Y₂ : Type*}
    [Semigroup H₁] [Semigroup H₂] [Semigroup S₁] [Semigroup S₂]
    [Nonempty H₂]
    {actH₁ : RightAction H₁ Y₁} {actH₂ : RightAction H₂ Y₂}
    {actS₁ : RightAction S₁ X₁} {actS₂ : RightAction S₂ X₂}
    (hH : Covers actH₁ actH₂) (hS : Covers actS₁ actS₂) :
    Covers (WreathProduct.rightAction actH₁ actS₁)
      (WreathProduct.rightAction actH₂ actS₂) := by
  classical
  rcases hH with ⟨Y₀, φH, hφH, hcovH⟩
  rcases hS with ⟨X₀, φS, hφS, hcovS⟩
  let Z₀ : Set (X₂ × Y₂) := {p | p.1 ∈ X₀ ∧ p.2 ∈ Y₀}
  let Φ : Z₀ → X₁ × Y₁ := fun p ↦ (φS ⟨p.val.1, p.property.1⟩, φH ⟨p.val.2, p.property.2⟩)
  refine ⟨Z₀, Φ, ?_, fun w ↦ ?_⟩
  · rintro ⟨x₁, y₁⟩
    obtain ⟨⟨x₂, hx₂⟩, hxs⟩ := hφS x₁
    obtain ⟨⟨y₂, hy₂⟩, hyh⟩ := hφH y₁
    exact ⟨⟨(x₂, y₂), hx₂, hy₂⟩, Prod.ext hxs hyh⟩
  · obtain ⟨tS, htS₁, htS₂⟩ := hcovS w.base
    let pickH : ∀ h : H₁, {t : H₂ // ∃ ht : (∀ y, y ∈ Y₀ → actH₂.rmul y t ∈ Y₀),
        ∀ y (hy : y ∈ Y₀), φH ⟨actH₂.rmul y t, ht y hy⟩ = actH₁.rmul (φH ⟨y, hy⟩) h} :=
      fun h ↦ ⟨Classical.choose (hcovH h), Classical.choose_spec (hcovH h)⟩
    let fnH : X₂ → H₂ := fun x₂ ↦
      if hx : x₂ ∈ X₀ then (pickH (w.fn (φS ⟨x₂, hx⟩))).val else Classical.arbitrary H₂
    refine ⟨⟨fnH, tS⟩, ?_, ?_⟩
    · rintro ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
      refine ⟨htS₁ x₂ hx₂, ?_⟩
      change actH₂.rmul y₂ (if hx : x₂ ∈ X₀ then (pickH (w.fn (φS ⟨x₂, hx⟩))).val
        else Classical.arbitrary H₂) ∈ Y₀
      rw [dite_eq_left hx₂]
      exact (pickH (w.fn (φS ⟨x₂, hx₂⟩))).property.choose y₂ hy₂
    · rintro ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
      apply Prod.ext
      · exact htS₂ x₂ hx₂
      · change φH ⟨actH₂.rmul y₂ (if hx : x₂ ∈ X₀ then (pickH (w.fn (φS ⟨x₂, hx⟩))).val
            else Classical.arbitrary H₂), _⟩ =
          actH₁.rmul (φH ⟨y₂, hy₂⟩) (w.fn (φS ⟨x₂, hx₂⟩))
        have hEq :
            (⟨actH₂.rmul y₂ (if hx : x₂ ∈ X₀ then (pickH (w.fn (φS ⟨x₂, hx⟩))).val
                else Classical.arbitrary H₂), by
              change actH₂.rmul y₂ (fnH x₂) ∈ Y₀
              dsimp only [fnH]
              rw [dite_eq_left hx₂]
              exact (pickH (w.fn (φS ⟨x₂, hx₂⟩))).property.choose y₂ hy₂⟩ : Y₀) =
            ⟨actH₂.rmul y₂ (pickH (w.fn (φS ⟨x₂, hx₂⟩))).val,
              (pickH (w.fn (φS ⟨x₂, hx₂⟩))).property.choose y₂ hy₂⟩ := by
          apply Subtype.ext
          dsimp only
          rw [dite_eq_left hx₂]
        rw [hEq]
        exact (pickH (w.fn (φS ⟨x₂, hx₂⟩))).property.choose_spec y₂ hy₂

/-- Covering a faithful transformation semigroup implies abstract semigroup divisibility
`Semigroup.Divides S T`. -/
theorem to_divides {S T X Y : Type*} [Semigroup S] [Semigroup T]
    {actS : RightAction S X} {actT : RightAction T Y}
    (hfaith : IsFaithfulRightAction actS) (hcov : Covers actS actT) : Divides S T := by
  classical
  rcases hcov with ⟨Y₀, φ, hφ, hcov⟩
  let coversRel (t : T) (s : S) : Prop :=
    ∃ ht : (∀ y : Y, y ∈ Y₀ → actT.rmul y t ∈ Y₀),
      ∀ y : Y, ∀ hy : y ∈ Y₀, φ ⟨actT.rmul y t, ht y hy⟩ =
        actS.rmul (φ ⟨y, hy⟩) s
  have uniq : ∀ t s₁ s₂, coversRel t s₁ → coversRel t s₂ → s₁ = s₂ := by
    intro t s₁ s₂ ⟨h₁, h₁eq⟩ ⟨h₂, h₂eq⟩
    apply hfaith
    intro x
    obtain ⟨⟨y, hy⟩, hyx⟩ := hφ x
    rw [← hyx, ← h₁eq y hy, ← h₂eq y hy]
  let U : Subsemigroup T :=
    { carrier := {t : T | ∃ s : S, coversRel t s}
      mul_mem' := by
        rintro t₁ t₂ ⟨s₁, ht₁, heq₁⟩ ⟨s₂, ht₂, heq₂⟩
        refine ⟨s₁ * s₂, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · rw [← actT.rmul_assoc]
          exact ht₂ _ (ht₁ y hy)
        · have hm : (⟨actT.rmul y (t₁ * t₂), by
              rw [← actT.rmul_assoc]; exact ht₂ _ (ht₁ y hy)⟩ : Y₀) =
              ⟨actT.rmul (actT.rmul y t₁) t₂, ht₂ _ (ht₁ y hy)⟩ :=
            Subtype.ext (actT.rmul_assoc y t₁ t₂).symm
          rw [hm, heq₂ _ (ht₁ y hy), heq₁ y hy, actS.rmul_assoc] }
  refine ⟨U,
    { toFun := fun u ↦ Classical.choose u.property
      map_mul' := fun u₁ u₂ ↦ by
        apply uniq (u₁ * u₂).val
        · exact Classical.choose_spec (u₁ * u₂).property
        · obtain ⟨hs₁, heq₁⟩ := Classical.choose_spec u₁.property
          obtain ⟨hs₂, heq₂⟩ := Classical.choose_spec u₂.property
          refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
          · change actT.rmul y (u₁.val * u₂.val) ∈ Y₀
            rw [← actT.rmul_assoc]
            exact hs₂ _ (hs₁ y hy)
          · have hm : (⟨actT.rmul y (u₁ * u₂).val, by
                change actT.rmul y (u₁.val * u₂.val) ∈ Y₀
                rw [← actT.rmul_assoc]; exact hs₂ _ (hs₁ y hy)⟩ : Y₀) =
                ⟨actT.rmul (actT.rmul y u₁.val) u₂.val, hs₂ _ (hs₁ y hy)⟩ :=
              Subtype.ext (actT.rmul_assoc y u₁.val u₂.val).symm
            rw [hm, heq₂ _ (hs₁ y hy), heq₁ y hy, actS.rmul_assoc] },
    fun s ↦ ?_⟩
  obtain ⟨t, ht₁, ht₂⟩ := hcov s
  refine ⟨⟨t, s, ht₁, ht₂⟩, ?_⟩
  exact uniq t _ s (Classical.choose_spec (⟨s, ht₁, ht₂⟩ : ∃ s', coversRel t s')) ⟨ht₁, ht₂⟩

end Covers

/-! ### 3. Iterated Wreath Products -/

/-- Class of finite semigroups (at universe `Type`) generated by a base predicate `P` and
closed under finite wreath products `WreathProduct H act`. -/
inductive InIteratedWreath (P : ∀ (T : Type), [Semigroup T] → Prop) :
    ∀ (T : Type), [Semigroup T] → Prop where
  | base (T : Type) [Semigroup T] : P T → InIteratedWreath P T
  | wreath {H S X : Type} [Semigroup H] [Semigroup S] [Finite H] [Finite S] [Finite X]
      (act : RightAction S X) :
      InIteratedWreath P H → InIteratedWreath P S →
      InIteratedWreath P (WreathProduct H act)

namespace InIteratedWreath

/-- Every semigroup in `InIteratedWreath P` is finite if every base semigroup in `P` is finite. -/
theorem finite {P : ∀ (T : Type), [Semigroup T] → Prop}
    (hP : ∀ (T : Type) [Semigroup T], P T → Finite T)
    {T : Type} [Semigroup T] (hT : InIteratedWreath P T) : Finite T := by
  induction hT with
  | base T h => exact hP T h
  | wreath _ _ _ ihH ihS =>
    have _ := ihH
    have _ := ihS
    infer_instance

/-- Every semigroup in `InIteratedWreath P` is nonempty if every base semigroup in `P` is
nonempty. -/
theorem nonempty {P : ∀ (T : Type), [Semigroup T] → Prop}
    (hP : ∀ (T : Type) [Semigroup T], P T → Nonempty T)
    {T : Type} [Semigroup T] (hT : InIteratedWreath P T) : Nonempty T := by
  induction hT with
  | base T h => exact hP T h
  | wreath _ _ _ ihH ihS =>
    have _ := ihH
    have _ := ihS
    infer_instance

end InIteratedWreath

/-- A semigroup `S` *divides an iterated wreath product* over base class `P` if `Divides S T`
for some `T` satisfying `InIteratedWreath P T`. -/
def DividesIteratedWreath (P : ∀ (T : Type), [Semigroup T] → Prop)
    (S : Type u) [Semigroup S] : Prop :=
  ∃ (T : Type) (_ : Semigroup T), InIteratedWreath P T ∧ Divides S T

/-- A transformation semigroup `(X, S)` is *covered by an iterated wreath product* over base
class `P` if `Covers act (actT)` for some finite `Y` and `T` with `InIteratedWreath P T`. -/
def CoveredByIteratedWreath (P : ∀ (T : Type), [Semigroup T] → Prop)
    {S : Type u} {X : Type w} [Semigroup S] (act : RightAction S X) : Prop :=
  ∃ (Y T : Type) (_ : Semigroup T) (actT : RightAction T Y),
    Finite Y ∧ InIteratedWreath P T ∧ Covers act actT

namespace CoveredByIteratedWreath

/-- Transfer `CoveredByIteratedWreath` backwards along a transformation covering. -/
theorem of_covers {P : ∀ (T : Type), [Semigroup T] → Prop}
    {S₁ S₂ X₁ X₂ : Type*} [Semigroup S₁] [Semigroup S₂]
    {act₁ : RightAction S₁ X₁} {act₂ : RightAction S₂ X₂}
    (h₁₂ : Covers act₁ act₂) (h₂ : CoveredByIteratedWreath P act₂) :
    CoveredByIteratedWreath P act₁ :=
  let ⟨Y, T, _, actT, hY, hT, hcov⟩ := h₂
  ⟨Y, T, inferInstance, actT, hY, hT, h₁₂.trans hcov⟩

/-- Closure of `CoveredByIteratedWreath P` under `WreathProduct.rightAction`. -/
theorem wreath {P : ∀ (T : Type), [Semigroup T] → Prop}
    (hPfin : ∀ (T : Type) [Semigroup T], P T → Finite T)
    (hPne : ∀ (T : Type) [Semigroup T], P T → Nonempty T)
    {H S X Y : Type*} [Semigroup H] [Semigroup S]
    {actH : RightAction H Y} {actS : RightAction S X}
    (hH : CoveredByIteratedWreath P actH) (hS : CoveredByIteratedWreath P actS) :
    CoveredByIteratedWreath P (WreathProduct.rightAction actH actS) := by
  rcases hH with ⟨Y', H', _, actH', hfinY', hH', hcovH⟩
  rcases hS with ⟨X', S', _, actS', hfinX', hS', hcovS⟩
  have hfinH' : Finite H' := hH'.finite hPfin
  have hfinS' : Finite S' := hS'.finite hPfin
  have hneH' : Nonempty H' := hH'.nonempty hPne
  exact ⟨X' × Y', WreathProduct H' actS', inferInstance,
    WreathProduct.rightAction actH' actS', inferInstance,
    InIteratedWreath.wreath actS' hH' hS', Covers.wreath hcovH hcovS⟩

/-- A faithful right action covered by an iterated wreath product over `P` yields
`DividesIteratedWreath P S`. -/
theorem to_dividesIteratedWreath {P : ∀ (T : Type), [Semigroup T] → Prop}
    {S : Type u} {X : Type w} [Semigroup S] {act : RightAction S X}
    (hfaith : IsFaithfulRightAction act) (hcov : CoveredByIteratedWreath P act) :
    DividesIteratedWreath P S :=
  let ⟨_, T, _, _, _, hT, hc⟩ := hcov
  ⟨T, inferInstance, hT, hc.to_divides hfaith⟩

end CoveredByIteratedWreath

/-- Concrete `[Nontrivial]` witnesses for `EndRight`, `IsFaithfulRightAction`, `Covers`, and
`Covers.to_divides`. -/
theorem exists_nontrivial_transformation_cover_witnesses :
    (IsFaithfulRightAction (RightAction.withOne (LeftZeroSemigroup Bool)) ∧
      ¬ IsFaithfulRightAction (RightAction.const (LeftZeroSemigroup Bool) PUnit)) ∧
      (Covers (RightAction.self FlipFlopRight) flipFlopRightAction →
        Divides FlipFlopRight FlipFlopRight) := by
  refine ⟨⟨isFaithfulRightAction_withOne _, fun h ↦ ?_⟩,
    fun _ ↦ Divides.refl FlipFlopRight⟩
  have hEq : (⟨true⟩ : LeftZeroSemigroup Bool) = ⟨false⟩ := h ⟨true⟩ ⟨false⟩ fun _ ↦ rfl
  exact absurd (congrArg LeftZeroSemigroup.val hEq) (by decide)

end Semigroup
