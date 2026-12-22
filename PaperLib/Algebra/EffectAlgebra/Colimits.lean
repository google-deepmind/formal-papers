module

public import PaperLib.Algebra.EffectAlgebra.Category
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Coequalizers and Cocompleteness of Effect Algebras

This module constructs coequalizers of arbitrary parallel pairs of morphisms in the category of
effect algebras (`Order.EffectCoequalizer`), establishes their finite orthosum generation and
arbitrary-universe universal property (`Order.EffectCoequalizer.lift`), and deduces small
cocompleteness of `Order.EffectCat.{u}` (`Order.EffectCat.instHasCoequalizers`,
`Order.EffectCat.instHasColimits`) from the coproduct construction in
`PaperLib.Algebra.EffectAlgebra.Category`, proved under standard Lean axioms.

## Main Declarations

* `Order.EffectCoequalizer`, `Order.EffectCoequalizer.instEffectAlgebra`,
  `Order.EffectCoequalizer.π`, `Order.EffectCoequalizer.hom`,
  `Order.EffectCoequalizer.condition`, `Order.EffectCoequalizer.exists_listOrthoSum_hom`:
  quotient-interval construction of the coequalizer of two effect algebra morphisms and finite
  orthosum span by generator images.
* `Order.EffectCoequalizer.lift`, `Order.EffectCoequalizer.lift_π`,
  `Order.EffectCoequalizer.lift_comp`, `Order.EffectCoequalizer.lift_unique`,
  `Order.EffectCoequalizer.geahom_ext`, `Order.EffectCoequalizer.hom_ext`,
  `Order.EffectCoequalizer.homEquiv`, `Order.EffectCoequalizer.isoOfEq`: arbitrary-universe
  universal property via term-subalgebra transfer and generator extensionality.
* `Order.EffectCat.coequalizerObj`, `Order.EffectCat.coequalizerCofork`,
  `Order.EffectCat.isColimitCoequalizerCofork`, `Order.EffectCat.instHasCoequalizers`,
  `Order.EffectCat.instHasColimits`: categorical coequalizer coforks, existence of all
  coequalizers, and small cocompleteness of `Order.EffectCat.{u}`.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

open GeneralizedEffectAlgebra EffectAlgebra

universe u v w

/-! ### Universal Partial-Sum Quotient for Coequalizers -/

section Construction

private def evalList {F : Type v} {H : Type w} [EffectAlgebra F] [EffectAlgebra H]
    (k : EffectAlgebraHom F H) : List F → Option H
  | [] => some 0
  | b :: bs => (evalList k bs).bind fun s ↦ oadd? (k b) s

private lemma evalList_nil {F : Type v} {H : Type w} [EffectAlgebra F] [EffectAlgebra H]
    (k : EffectAlgebraHom F H) : evalList k [] = some 0 := rfl

private lemma evalList_singleton {F : Type v} {H : Type w} [EffectAlgebra F] [EffectAlgebra H]
    (k : EffectAlgebraHom F H) (b : F) : evalList k [b] = some (k b) := by
  simp [evalList]

private lemma evalList_eq_some_iff {F : Type v} {H : Type w} [EffectAlgebra F] [EffectAlgebra H]
    (k : EffectAlgebraHom F H) (bs : List F) (s : H) :
    evalList k bs = some s ↔ ListOrthoSum (bs.map k) s := by
  induction bs generalizing s with
  | nil => rw [evalList_nil, List.map_nil, listOrthoSum_nil_iff, Option.some.injEq, eq_comm]
  | cons b bs ih =>
    rw [List.map_cons, listOrthoSum_cons_iff]
    constructor
    · intro h
      obtain ⟨t, ht, hbt⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ho, rfl⟩ := oadd?_eq_some_iff.mp hbt
      exact ⟨t, (ih t).mp ht, ho, rfl⟩
    · rintro ⟨t, ht, ho, rfl⟩
      exact Option.bind_eq_some_iff.mpr ⟨t, (ih t).mpr ht, oadd?_eq_some ho⟩

private lemma evalList_append {F : Type v} {H : Type w} [EffectAlgebra F] [EffectAlgebra H]
    (k : EffectAlgebraHom F H) (xs ys : List F) :
    evalList k (xs ++ ys) =
      (evalList k xs).bind fun s₁ ↦ (evalList k ys).bind fun s₂ ↦ oadd? s₁ s₂ := by
  induction xs with
  | nil =>
    simp only [List.nil_append, evalList_nil, Option.bind_some]
    cases evalList k ys with
    | none => rfl
    | some s₂ => rw [Option.bind_some, zero_oadd?]
  | cons b xs ih =>
    simp only [List.cons_append, evalList, ih, Option.bind_assoc]
    congr 1; funext s₁
    cases evalList k ys with
    | none => cases oadd? (k b) s₁ <;> rfl
    | some s₂ => simp only [Option.bind_some]; rw [oadd?_assoc (k b) s₁ s₂]

private lemma isSome_of_bind_isSome {α β : Type*} {m : Option α} {f : α → Option β}
    (h : (m.bind f).isSome) : m.isSome := by
  cases m with
  | none => simp at h
  | some _ => rfl

private lemma evalList_partition {F : Type v} {H : Type w} [EffectAlgebra F] [EffectAlgebra H]
    (k : EffectAlgebraHom F H) (b : F) :
    evalList k [b, EffectAlgebra.compl b] = some 1 := by
  simp [evalList, k.map_compl, oadd?_compl_self]

private def IsDefined {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) (bs : List F) : Prop :=
  ∀ (G : Type v) [EffectAlgebra G] (k : EffectAlgebraHom F G),
    k.comp f = k.comp g → (evalList k bs).isSome

private abbrev QRep {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : Type v :=
  { bs : List F // IsDefined f g bs }

private def Rel {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) (x y : QRep f g) : Prop :=
  ∀ (G : Type v) [EffectAlgebra G] (k : EffectAlgebraHom F G),
    k.comp f = k.comp g → evalList k x.val = evalList k y.val

private lemma rel_equivalence {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : Equivalence (Rel f g) where
  refl _ _ _ _ _ := rfl
  symm h G _ k hk := (h G k hk).symm
  trans h₁ h₂ G _ k hk := (h₁ G k hk).trans (h₂ G k hk)

private def qSetoid {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : Setoid (QRep f g) :=
  ⟨Rel f g, rel_equivalence f g⟩

private abbrev Q {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : Type v :=
  Quotient (qSetoid f g)

private lemma isDefined_nil {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : IsDefined f g [] :=
  fun _ _ _ _ ↦ rfl

private lemma isDefined_singleton {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) (b : F) : IsDefined f g [b] :=
  fun _ _ k _ ↦ by rw [evalList_singleton]; rfl

private lemma evalList_append_of_isDefined {F : Type v} {H : Type w}
    [EffectAlgebra F] [EffectAlgebra H] (k : EffectAlgebraHom F H) {xs ys : List F}
    (hx : (evalList k xs).isSome) (hy : (evalList k ys).isSome) :
    evalList k (xs ++ ys) = oadd? ((evalList k xs).get hx) ((evalList k ys).get hy) := by
  obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hy
  have h1 : (evalList k xs).get hx = s₁ := by simp [hs₁]
  have h2 : (evalList k ys).get hy = s₂ := by simp [hs₂]
  rw [h1, h2, evalList_append, hs₁, hs₂, Option.bind_some, Option.bind_some]

private noncomputable def oaddAuxQ {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    {f g : EffectAlgebraHom E F} (q₁ q₂ : Q f g) : Option (Q f g) :=
  Quotient.liftOn₂ q₁ q₂
    (fun x y ↦ @dite (Option (Q f g)) (IsDefined f g (x.val ++ y.val)) (Classical.propDecidable _)
      (fun h ↦ some (Quotient.mk (qSetoid f g) ⟨x.val ++ y.val, h⟩)) (fun _ ↦ none))
    fun x₁ y₁ x₂ y₂ hx hy ↦ by
      classical
      have heq : ∀ (G : Type v) [EffectAlgebra G] (k : EffectAlgebraHom F G),
          k.comp f = k.comp g → evalList k (x₁.val ++ y₁.val) = evalList k (x₂.val ++ y₂.val) :=
        fun G _ k hk ↦ by rw [evalList_append, evalList_append, hx G k hk, hy G k hk]
      have hiff : IsDefined f g (x₁.val ++ y₁.val) ↔ IsDefined f g (x₂.val ++ y₂.val) :=
        ⟨fun h G _ k hk ↦ heq G k hk ▸ h G k hk, fun h G _ k hk ↦ heq G k hk ▸ h G k hk⟩
      split_ifs with h₁ h₂ h₂
      · exact congrArg some (Quotient.sound fun G _ k hk ↦ heq G k hk)
      · exact absurd (hiff.mp h₁) h₂
      · exact absurd (hiff.mpr h₂) h₁
      · rfl

private lemma oaddAuxQ_mk {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    {f g : EffectAlgebraHom E F} (x y : QRep f g) :
    oaddAuxQ (Quotient.mk (qSetoid f g) x) (Quotient.mk (qSetoid f g) y) =
      @dite (Option (Q f g)) (IsDefined f g (x.val ++ y.val)) (Classical.propDecidable _)
        (fun h ↦ some (Quotient.mk (qSetoid f g) ⟨x.val ++ y.val, h⟩)) (fun _ ↦ none) := rfl

private lemma oaddAuxQ_mk_eq_some_iff {E : Type u} {F : Type v}
    [EffectAlgebra E] [EffectAlgebra F] {f g : EffectAlgebraHom E F} (x y z : QRep f g) :
    oaddAuxQ (Quotient.mk (qSetoid f g) x) (Quotient.mk (qSetoid f g) y) =
      some (Quotient.mk (qSetoid f g) z) ↔
      ∃ h : IsDefined f g (x.val ++ y.val), Rel f g ⟨x.val ++ y.val, h⟩ z := by
  classical
  rw [oaddAuxQ_mk]
  split_ifs with h
  · constructor
    · intro heq; exact ⟨h, Quotient.exact (Option.some.inj heq)⟩
    · rintro ⟨_, hrel⟩; exact congrArg some (Quotient.sound hrel)
  · constructor
    · intro heq; cases heq
    · rintro ⟨h', _⟩; exact (h h').elim

private noncomputable instance instGeneralizedEffectAlgebraQ
    {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : GeneralizedEffectAlgebra (Q f g) where
  zero := Quotient.mk (qSetoid f g) ⟨[], isDefined_nil f g⟩
  oadd? := oaddAuxQ
  oadd?_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    classical
    have heq : ∀ (G : Type v) [EffectAlgebra G] (k : EffectAlgebraHom F G),
        k.comp f = k.comp g → evalList k (x.val ++ y.val) = evalList k (y.val ++ x.val) :=
      fun G _ k hk ↦ by
        rw [evalList_append_of_isDefined k (x.property G k hk) (y.property G k hk),
          evalList_append_of_isDefined k (y.property G k hk) (x.property G k hk), oadd?_comm]
    have hiff : IsDefined f g (x.val ++ y.val) ↔ IsDefined f g (y.val ++ x.val) :=
      ⟨fun h G _ k hk ↦ heq G k hk ▸ h G k hk, fun h G _ k hk ↦ heq G k hk ▸ h G k hk⟩
    change oaddAuxQ (Quotient.mk (qSetoid f g) x) (Quotient.mk (qSetoid f g) y) =
      oaddAuxQ (Quotient.mk (qSetoid f g) y) (Quotient.mk (qSetoid f g) x)
    rw [oaddAuxQ_mk, oaddAuxQ_mk]
    split_ifs with h₁ h₂ h₂
    · exact congrArg some (Quotient.sound fun G _ k hk ↦ heq G k hk)
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · rfl
  oadd?_assoc q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦ by
    classical
    have heq : ∀ (G : Type v) [EffectAlgebra G] (k : EffectAlgebraHom F G),
        k.comp f = k.comp g →
          evalList k ((x.val ++ y.val) ++ z.val) = evalList k (x.val ++ (y.val ++ z.val)) :=
      fun G _ k _ ↦ by rw [List.append_assoc]
    have hL_def : IsDefined f g ((x.val ++ y.val) ++ z.val) → IsDefined f g (x.val ++ y.val) :=
      fun h G _ k hk ↦ by
        have hb := h G k hk; rw [evalList_append] at hb; exact isSome_of_bind_isSome hb
    have hR_def : IsDefined f g (x.val ++ (y.val ++ z.val)) → IsDefined f g (y.val ++ z.val) :=
      fun h G _ k hk ↦ by
        have hb := h G k hk; rw [evalList_append] at hb
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hb
        obtain ⟨_, _, hrest⟩ := Option.bind_eq_some_iff.mp hs
        obtain ⟨s₂, hs₂, _⟩ := Option.bind_eq_some_iff.mp hrest
        exact Option.isSome_iff_exists.mpr ⟨s₂, hs₂⟩
    have hiff : IsDefined f g ((x.val ++ y.val) ++ z.val) ↔
        IsDefined f g (x.val ++ (y.val ++ z.val)) :=
      ⟨fun h G _ k hk ↦ heq G k hk ▸ h G k hk, fun h G _ k hk ↦ heq G k hk ▸ h G k hk⟩
    change (oaddAuxQ (Quotient.mk (qSetoid f g) x) (Quotient.mk (qSetoid f g) y)).bind
        (fun ab ↦ oaddAuxQ ab (Quotient.mk (qSetoid f g) z)) =
      (oaddAuxQ (Quotient.mk (qSetoid f g) y) (Quotient.mk (qSetoid f g) z)).bind
        (fun bc ↦ oaddAuxQ (Quotient.mk (qSetoid f g) x) bc)
    rw [oaddAuxQ_mk, oaddAuxQ_mk]
    split_ifs with hxy hyz
    · rw [Option.bind_some, Option.bind_some, oaddAuxQ_mk, oaddAuxQ_mk]
      split_ifs with hL hR hR
      · exact congrArg some (Quotient.sound fun G _ k hk ↦ heq G k hk)
      · exact absurd (hiff.mp hL) hR
      · exact absurd (hiff.mpr hR) hL
      · rfl
    · rw [Option.bind_some, Option.bind_none, oaddAuxQ_mk]
      split_ifs with hL
      · exact absurd (hR_def (hiff.mp hL)) hyz
      · rfl
    · rw [Option.bind_none, Option.bind_some, oaddAuxQ_mk]
      split_ifs with hR
      · exact absurd (hL_def (hiff.mpr hR)) hxy
      · rfl
    · rfl
  zero_oadd? q := Quotient.inductionOn q fun x ↦ by
    classical
    change oaddAuxQ (Quotient.mk (qSetoid f g) ⟨[], isDefined_nil f g⟩)
      (Quotient.mk (qSetoid f g) x) = _
    rw [oaddAuxQ_mk]
    split_ifs with h
    · exact congrArg some (Quotient.sound fun G _ k _ ↦ rfl)
    · exact absurd x.property h
  oadd?_cancel {q₁ q₂ q₃ q₄} h12 h13 := by
    induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    induction q₃ using Quotient.inductionOn with | h z =>
    induction q₄ using Quotient.inductionOn with | h s =>
    obtain ⟨_, hrel12⟩ := (oaddAuxQ_mk_eq_some_iff x y s).mp h12
    obtain ⟨_, hrel13⟩ := (oaddAuxQ_mk_eq_some_iff x z s).mp h13
    apply Quotient.sound
    intro G _ k hk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (x.property G k hk)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (y.property G k hk)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (z.property G k hk)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (s.property G k hk)
    have h12G : oadd? u v = some t := by
      have h := hrel12 G k hk
      rw [evalList_append, hu, hv, Option.bind_some, Option.bind_some, ht] at h
      exact h
    have h13G : oadd? u w = some t := by
      have h := hrel13 G k hk
      rw [evalList_append, hu, hw, Option.bind_some, Option.bind_some, ht] at h
      exact h
    rw [hv, hw, oadd?_cancel h12G h13G]
  eq_zero_of_oadd?_eq_zero {q₁ q₂} h := by
    induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    obtain ⟨_, hrel⟩ := (oaddAuxQ_mk_eq_some_iff x y ⟨[], isDefined_nil f g⟩).mp h
    apply Quotient.sound
    intro G _ k hk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (x.property G k hk)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (y.property G k hk)
    have hG : oadd? u v = some 0 := by
      have h0 := hrel G k hk
      rw [evalList_append, hu, hv, Option.bind_some, Option.bind_some, evalList_nil] at h0
      exact h0
    rw [hu, evalList_nil, eq_zero_of_oadd?_eq_zero hG]

private def unitQ {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : Q f g :=
  Quotient.mk (qSetoid f g) ⟨[1], isDefined_singleton f g 1⟩

private lemma singleton_le_unitQ {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) (b : F) :
    Quotient.mk (qSetoid f g) ⟨[b], isDefined_singleton f g b⟩ ≤ unitQ f g := by
  refine ⟨Quotient.mk (qSetoid f g)
    ⟨[EffectAlgebra.compl b], isDefined_singleton f g (EffectAlgebra.compl b)⟩, ?_⟩
  exact (oaddAuxQ_mk_eq_some_iff _ _ _).mpr ⟨fun G _ k _ ↦ by
    change (evalList k [b, EffectAlgebra.compl b]).isSome
    rw [evalList_partition]; rfl,
    fun G _ k _ ↦ by
      change evalList k [b, EffectAlgebra.compl b] = evalList k [1]
      rw [evalList_partition, evalList_singleton, k.map_one]⟩

end Construction

/-- The canonical coequalizer `Order.EffectCoequalizer f g` of two parallel effect algebra
morphisms `f, g : EffectAlgebraHom E F`, defined as the principal lower interval `[0, [1]]`
inside the universal partial-sum quotient of finite lists over `F` modulo `f a ~ g a`. -/
inductive EffectCoequalizer {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (f g : EffectAlgebraHom E F) : Type v where
  | private mk (val : GeneralizedEffectAlgebra.Interval (unitQ f g))

namespace EffectCoequalizer

section Core

variable {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
  {f g : EffectAlgebraHom E F}

private def toInterval (x : EffectCoequalizer f g) :
    GeneralizedEffectAlgebra.Interval (unitQ f g) :=
  match x with | .mk i => i

private lemma interval_zero_eq {A : Type*} [GeneralizedEffectAlgebra A] (a : A) :
    (@Zero.zero _ (Interval.instEffectAlgebra (a := a)).toZero) = (0 : Interval a) :=
  le_antisymm (zero_le _) (Interval.le_iff.mpr (by rw [Interval.coe_zero]; exact zero_le _))

private lemma interval_one_eq {A : Type*} [GeneralizedEffectAlgebra A] (a : A) :
    (@One.one _ (Interval.instEffectAlgebra (a := a)).toOne) = (1 : Interval a) :=
  le_antisymm (Interval.le_iff.mpr (by rw [Interval.coe_one]; exact Interval.coe_le _))
    (EffectAlgebra.le_one _)

/-- Internal zero element of `Order.EffectCoequalizer f g`. -/
protected noncomputable def zeroAux : EffectCoequalizer f g :=
  .mk (@Zero.zero _ GeneralizedEffectAlgebra.Interval.instEffectAlgebra.toZero)

/-- Internal top unit of `Order.EffectCoequalizer f g`. -/
protected noncomputable def oneAux : EffectCoequalizer f g :=
  .mk (@One.one _ GeneralizedEffectAlgebra.Interval.instEffectAlgebra.toOne)

/-- Internal partial addition on `Order.EffectCoequalizer f g`. -/
protected noncomputable def oaddAux (x y : EffectCoequalizer f g) :
    Option (EffectCoequalizer f g) :=
  (oadd? (toInterval x) (toInterval y)).map EffectCoequalizer.mk

/-- Internal orthocomplementation on `Order.EffectCoequalizer f g`. -/
protected noncomputable def complAux (x : EffectCoequalizer f g) : EffectCoequalizer f g :=
  .mk (EffectAlgebra.compl (toInterval x))

/-- Canonical `EffectAlgebra` instance on `Order.EffectCoequalizer f g`. -/
noncomputable instance instEffectAlgebra : EffectAlgebra (EffectCoequalizer f g) where
  zero := EffectCoequalizer.zeroAux
  one := EffectCoequalizer.oneAux
  oadd? := EffectCoequalizer.oaddAux
  compl := EffectCoequalizer.complAux
  oadd?_comm x y := by
    dsimp only [EffectCoequalizer.oaddAux]; rw [oadd?_comm (toInterval x) (toInterval y)]
  oadd?_assoc x y z := by
    dsimp only [EffectCoequalizer.oaddAux]
    have hbind : ∀ {m : Option (Interval (unitQ f g))}
        {φ : EffectCoequalizer f g → Option (EffectCoequalizer f g)},
        (m.map EffectCoequalizer.mk).bind φ = m.bind (fun i ↦ φ (EffectCoequalizer.mk i)) :=
      fun {m _} ↦ by cases m <;> rfl
    have hmap : ∀ {m : Option (Interval (unitQ f g))}
        {ψ : Interval (unitQ f g) → Option (Interval (unitQ f g))},
        m.bind (fun i ↦ (ψ i).map EffectCoequalizer.mk) =
          (m.bind ψ).map EffectCoequalizer.mk := fun {m _} ↦ by cases m <;> rfl
    rw [hbind, hbind, hmap, hmap]
    exact congrArg (Option.map EffectCoequalizer.mk)
      (oadd?_assoc (toInterval x) (toInterval y) (toInterval z))
  zero_oadd? x := by
    dsimp only [EffectCoequalizer.oaddAux, EffectCoequalizer.zeroAux]
    change (oadd? (@OfNat.ofNat _ 0 (@Zero.toOfNat0 _ Interval.instEffectAlgebra.toZero))
      (toInterval x)).map EffectCoequalizer.mk = some x
    rw [zero_oadd?]; cases x; rfl
  oadd?_cancel {x y z s} hxy hxz := by
    dsimp only [EffectCoequalizer.oaddAux] at hxy hxz
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hxy
    obtain ⟨b, hb, hba⟩ := Option.map_eq_some_iff.mp hxz
    have hab : b = a := congrArg toInterval hba
    subst hab; cases y; cases z; congr 1; exact oadd?_cancel ha hb
  eq_zero_of_oadd?_eq_zero {x y} hxy := by
    dsimp only [EffectCoequalizer.oaddAux, EffectCoequalizer.zeroAux] at hxy ⊢
    obtain ⟨a, ha, ha0⟩ := Option.map_eq_some_iff.mp hxy
    have ha' : a = @Zero.zero _ Interval.instEffectAlgebra.toZero := congrArg toInterval ha0
    subst ha'; cases x; congr 1; exact eq_zero_of_oadd?_eq_zero ha
  oadd?_eq_one_iff x y := by
    dsimp only [EffectCoequalizer.oaddAux, EffectCoequalizer.oneAux, EffectCoequalizer.complAux]
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨s, hs, hs1⟩
      have hs' : s = @One.one _ Interval.instEffectAlgebra.toOne := congrArg toInterval hs1
      subst hs'; have hy := (oadd?_eq_one_iff (toInterval x) (toInterval y)).mp hs
      cases y; congr 1
    · intro hy
      exact ⟨@One.one _ Interval.instEffectAlgebra.toOne,
        (oadd?_eq_one_iff (toInterval x) (toInterval y)).mpr (congrArg toInterval hy), rfl⟩
  ortho_one_iff x := by
    dsimp only [EffectCoequalizer.oaddAux, EffectCoequalizer.oneAux, EffectCoequalizer.zeroAux]
    change ((oadd? (toInterval x) (@One.one _ Interval.instEffectAlgebra.toOne)).map
        EffectCoequalizer.mk).isSome = true ↔ _
    rw [Option.isSome_map]
    exact (ortho_one_iff (toInterval x)).trans
      ⟨fun hx ↦ by cases x; subst hx; rfl, fun hx ↦ congrArg toInterval hx⟩

private def valQ (x : EffectCoequalizer f g) : Q f g := (toInterval x).val

private lemma effectCoequalizer_ext {x y : EffectCoequalizer f g} (h : valQ x = valQ y) :
    x = y := by
  have hi : toInterval x = toInterval y := GeneralizedEffectAlgebra.Interval.ext h
  cases x; cases y; congr

private lemma valQ_zero : valQ (0 : EffectCoequalizer f g) = 0 := by
  change (@Zero.zero _ Interval.instEffectAlgebra.toZero).val = 0
  rw [interval_zero_eq, Interval.coe_zero]

private lemma valQ_one : valQ (1 : EffectCoequalizer f g) = unitQ f g := by
  change (@One.one _ Interval.instEffectAlgebra.toOne).val = unitQ f g
  rw [interval_one_eq, Interval.coe_one]

private lemma valQ_oadd?_eq_some_iff {x y z : EffectCoequalizer f g} :
    oadd? x y = some z ↔ oadd? (valQ x) (valQ y) = some (valQ z) := by
  change (oadd? (toInterval x) (toInterval y)).map EffectCoequalizer.mk = some z ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact GeneralizedEffectAlgebra.Interval.oadd?_eq_some_iff.mp hs
  · intro h
    refine ⟨toInterval z, GeneralizedEffectAlgebra.Interval.oadd?_eq_some_iff.mpr h, ?_⟩
    cases z; rfl

/-- Canonical quotient projection `F → EffectCoequalizer f g`. -/
noncomputable def π (f g : EffectAlgebraHom E F) (b : F) : EffectCoequalizer f g :=
  .mk ⟨Quotient.mk (qSetoid f g) ⟨[b], isDefined_singleton f g b⟩, singleton_le_unitQ f g b⟩

private lemma valQ_π (f g : EffectAlgebraHom E F) (b : F) :
    valQ (π f g b) = Quotient.mk (qSetoid f g) ⟨[b], isDefined_singleton f g b⟩ := rfl

end Core

section Projection

variable {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]

/-- Canonical coequalizing effect algebra morphism `F → EffectCoequalizer f g`. -/
noncomputable def hom (f g : EffectAlgebraHom E F) :
    EffectAlgebraHom F (EffectCoequalizer f g) where
  toFun := π f g
  map_oadd?_some' {b₁ b₂ s} h := valQ_oadd?_eq_some_iff.mpr <| by
    rw [valQ_π, valQ_π, valQ_π]
    exact (oaddAuxQ_mk_eq_some_iff _ _ _).mpr ⟨fun G _ k _ ↦ by
      change (evalList k [b₁, b₂]).isSome
      simp [evalList, k.map_oadd?_eq_some h],
      fun G _ k _ ↦ by
        change evalList k [b₁, b₂] = evalList k [s]
        simp [evalList, k.map_oadd?_eq_some h]⟩
  map_one' := effectCoequalizer_ext ((valQ_π f g 1).trans valQ_one.symm)

@[simp, grind =] theorem hom_apply (f g : EffectAlgebraHom E F) (b : F) :
    hom f g b = π f g b := by rfl

@[simp, grind =] theorem π_zero (f g : EffectAlgebraHom E F) : π f g 0 = 0 :=
  (hom f g).map_zero

@[simp, grind =] theorem π_one (f g : EffectAlgebraHom E F) : π f g 1 = 1 :=
  (hom f g).map_one

@[simp, grind =] theorem π_compl (f g : EffectAlgebraHom E F) (b : F) :
    π f g (EffectAlgebra.compl b) = EffectAlgebra.compl (π f g b) :=
  (hom f g).map_compl b

theorem π_oadd?_eq_some (f g : EffectAlgebraHom E F) {b₁ b₂ s : F} (h : oadd? b₁ b₂ = some s) :
    oadd? (π f g b₁) (π f g b₂) = some (π f g s) :=
  (hom f g).map_oadd?_eq_some h

theorem π_ortho (f g : EffectAlgebraHom E F) {b₁ b₂ : F} (h : Ortho b₁ b₂) :
    Ortho (π f g b₁) (π f g b₂) :=
  (hom f g).map_ortho h

theorem π_oadd (f g : EffectAlgebraHom E F) {b₁ b₂ : F} (h : Ortho b₁ b₂) :
    π f g (oadd b₁ b₂) = oadd (π f g b₁) (π f g b₂) :=
  (hom f g).map_oadd h

theorem π_monotone (f g : EffectAlgebraHom E F) : Monotone (π f g) :=
  (hom f g).monotone

theorem π_osub (f g : EffectAlgebraHom E F) {b₁ b₂ : F} (h : b₂ ≤ b₁) :
    π f g (osub b₁ b₂) = osub (π f g b₁) (π f g b₂) :=
  (hom f g).map_osub h

/-- The canonical projection `hom f g` coequalizes `f` and `g`. -/
theorem condition (f g : EffectAlgebraHom E F) : (hom f g).comp f = (hom f g).comp g := by
  ext a
  apply effectCoequalizer_ext
  rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply, hom_apply, hom_apply,
    valQ_π, valQ_π]
  apply Quotient.sound
  intro G _ k hk
  rw [evalList_singleton, evalList_singleton]
  have hka := DFunLike.congr_fun hk a
  rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply] at hka
  exact congrArg some hka

theorem π_comp_eq (f g : EffectAlgebraHom E F) (a : E) : π f g (f a) = π f g (g a) := by
  have h := DFunLike.congr_fun (condition f g) a
  rwa [EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply, hom_apply, hom_apply] at h

private lemma evalList_hom_eq_some {f g : EffectAlgebraHom E F} :
    ∀ (bs : List F) (y : EffectCoequalizer f g),
      evalList (hom f g) bs = some y →
      ∃ h : IsDefined f g bs, valQ y = Quotient.mk (qSetoid f g) ⟨bs, h⟩
  | [], y, h => by
    rw [evalList_nil, Option.some.injEq] at h; subst h; exact ⟨isDefined_nil f g, valQ_zero⟩
  | b :: bs, y, h => by
    obtain ⟨s, hs, hbs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hbs_def, hval_s⟩ := evalList_hom_eq_some bs s hs
    rw [hom_apply] at hbs
    have hq : oaddAuxQ (Quotient.mk (qSetoid f g) ⟨[b], isDefined_singleton f g b⟩)
        (Quotient.mk (qSetoid f g) ⟨bs, hbs_def⟩) = some (valQ y) := by
      rw [← valQ_π f g b, ← hval_s]
      exact valQ_oadd?_eq_some_iff.mp hbs
    induction hval : valQ y using Quotient.inductionOn with | h z =>
    rw [hval] at hq
    obtain ⟨hbbs, hrel⟩ := (oaddAuxQ_mk_eq_some_iff _ _ z).mp hq
    exact ⟨hbbs, (Quotient.sound (s := qSetoid f g) hrel).symm⟩

/-- Every element of `Order.EffectCoequalizer f g` is a finite orthogonal sum of generator
images `hom f g b`. -/
theorem exists_listOrthoSum_hom {f g : EffectAlgebraHom E F} (y : EffectCoequalizer f g) :
    ∃ bs : List F, ListOrthoSum (bs.map (hom f g)) y := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep (valQ y)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (x.property (EffectCoequalizer f g) (hom f g) (condition f g))
  obtain ⟨_, hval_z⟩ := evalList_hom_eq_some x.val z hz
  have hyz : z = y := effectCoequalizer_ext (hval_z.trans hx)
  subst hyz
  exact ⟨x.val, (evalList_eq_some_iff (hom f g) x.val z).mp hz⟩

/-- If the codomain `F` is subsingleton, then `Order.EffectCoequalizer f g` is subsingleton. -/
theorem subsingleton_of_subsingleton_codomain (f g : EffectAlgebraHom E F) [Subsingleton F] :
    Subsingleton (EffectCoequalizer f g) :=
  EffectAlgebra.subsingleton_iff_zero_eq_one.mpr <| by
    rw [← π_one f g, Subsingleton.elim (1 : F) 0, π_zero]

end Projection

/-! ### Arbitrary-Universe Transfer and Universal Property -/

section Universal

section TermModel

variable {E : Type u} {F : Type v} {T : Type w}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra T]

private inductive Term (F : Type v) : Type v
  | zero : Term F
  | one : Term F
  | elem : F → Term F
  | compl : Term F → Term F
  | oadd : Term F → Term F → Term F

private def evalTerm (k : EffectAlgebraHom F T) : Term F → T
  | .zero => 0
  | .one => 1
  | .elem b => k b
  | .compl t => EffectAlgebra.compl (evalTerm k t)
  | .oadd t₁ t₂ => GeneralizedEffectAlgebra.oadd (evalTerm k t₁) (evalTerm k t₂)

private def termSetoid (k : EffectAlgebraHom F T) : Setoid (Term F) where
  r t₁ t₂ := evalTerm k t₁ = evalTerm k t₂
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private abbrev TermQuot (k : EffectAlgebraHom F T) : Type v := Quotient (termSetoid k)

private def termEval (k : EffectAlgebraHom F T) : TermQuot k → T :=
  Quotient.lift (evalTerm k) fun _ _ h ↦ h

private lemma termEval_injective (k : EffectAlgebraHom F T) :
    Function.Injective (termEval k) :=
  fun x y h ↦ Quotient.inductionOn₂ x y (fun _ _ h' ↦ Quotient.sound h') h

private def termZero (k : EffectAlgebraHom F T) : TermQuot k := Quotient.mk (termSetoid k) .zero

private def termOne (k : EffectAlgebraHom F T) : TermQuot k := Quotient.mk (termSetoid k) .one

private def termCompl (k : EffectAlgebraHom F T) : TermQuot k → TermQuot k :=
  Quotient.map .compl fun _ _ h ↦ congrArg EffectAlgebra.compl h

private def termOaddTotal (k : EffectAlgebraHom F T) : TermQuot k → TermQuot k → TermQuot k :=
  Quotient.map₂ .oadd fun _ _ h₁ _ _ h₂ ↦ congrArg₂ GeneralizedEffectAlgebra.oadd h₁ h₂

private noncomputable def termOadd? (k : EffectAlgebraHom F T) (x y : TermQuot k) :
    Option (TermQuot k) :=
  @dite (Option (TermQuot k)) (Ortho (termEval k x) (termEval k y))
    (Classical.propDecidable _) (fun _ ↦ some (termOaddTotal k x y)) (fun _ ↦ none)

private lemma termEval_termOaddTotal (k : EffectAlgebraHom F T) (x y : TermQuot k) :
    termEval k (termOaddTotal k x y) = oadd (termEval k x) (termEval k y) :=
  Quotient.inductionOn₂ x y fun _ _ ↦ rfl

private lemma termOadd?_map (k : EffectAlgebraHom F T) (x y : TermQuot k) :
    (termOadd? k x y).map (termEval k) = oadd? (termEval k x) (termEval k y) := by
  classical
  change (@dite (Option (TermQuot k)) (Ortho (termEval k x) (termEval k y)) _ _ _).map _ = _
  split_ifs with h
  · rw [Option.map_some, termEval_termOaddTotal, oadd?_eq_some h]
  · rw [Option.map_none, oadd?_eq_none h]

private lemma option_bind_map_comm {α γ : Type*} (m : Option α) (φ : α → Option α)
    (ι : α → γ) (ψ : γ → Option γ) (h : ∀ x, (φ x).map ι = ψ (ι x)) :
    (m.bind φ).map ι = (m.map ι).bind ψ := by
  cases m with
  | none => rfl
  | some x => exact h x

@[instance_reducible]
private noncomputable def instEffectAlgebraTermQuot (k : EffectAlgebraHom F T) :
    EffectAlgebra (TermQuot k) :=
  let _ : Zero (TermQuot k) := ⟨termZero k⟩
  let _ : One (TermQuot k) := ⟨termOne k⟩
  EffectAlgebra.ofAxioms (termOadd? k) (termCompl k)
    (fun x y ↦ (Option.map_injective (termEval_injective k)) <| by
      rw [termOadd?_map, termOadd?_map, oadd?_comm])
    (fun x y z ↦ (Option.map_injective (termEval_injective k)) <| by
      rw [option_bind_map_comm _ _ (termEval k) (fun a ↦ oadd? a (termEval k z))
          (fun a ↦ termOadd?_map k a z),
        termOadd?_map,
        option_bind_map_comm _ _ (termEval k) (fun b ↦ oadd? (termEval k x) b)
          (fun b ↦ termOadd?_map k x b),
        termOadd?_map, oadd?_assoc])
    (fun x y ↦ by
      have hc : termEval k (termCompl k x) = EffectAlgebra.compl (termEval k x) :=
        Quotient.inductionOn x fun _ ↦ rfl
      have h1 : termEval k (1 : TermQuot k) = 1 := rfl
      rw [← (Option.map_injective (termEval_injective k)).eq_iff, termOadd?_map,
        Option.map_some, h1, oadd?_eq_one_iff, ← hc, (termEval_injective k).eq_iff])
    (fun x ↦ by
      have h0 : termEval k (0 : TermQuot k) = 0 := rfl
      have h1 : termEval k (1 : TermQuot k) = 1 := rfl
      rw [← Option.isSome_map (f := termEval k), termOadd?_map, h1, ortho_one_iff,
        ← h0, (termEval_injective k).eq_iff])

private lemma termQuot_zero (k : EffectAlgebraHom F T) :
    @Zero.zero (TermQuot k) (@toZero _ (@toGeneralizedEffectAlgebra _
      (instEffectAlgebraTermQuot k))) = termZero k := by
  let _ : Zero (TermQuot k) := ⟨termZero k⟩
  let _ : One (TermQuot k) := ⟨termOne k⟩
  exact EffectAlgebra.ofAxioms_zero _ _ _ _ _ _

private lemma termQuot_one (k : EffectAlgebraHom F T) :
    @One.one (TermQuot k) (instEffectAlgebraTermQuot k).toOne = termOne k := by
  let _ : Zero (TermQuot k) := ⟨termZero k⟩
  let _ : One (TermQuot k) := ⟨termOne k⟩
  exact EffectAlgebra.ofAxioms_one _ _ _ _ _ _

private lemma termQuot_oadd? (k : EffectAlgebraHom F T) (x y : TermQuot k) :
    @oadd? (TermQuot k) (instEffectAlgebraTermQuot k).toGeneralizedEffectAlgebra x y =
      termOadd? k x y := by
  let _ : Zero (TermQuot k) := ⟨termZero k⟩
  let _ : One (TermQuot k) := ⟨termOne k⟩
  exact congrFun (congrFun (EffectAlgebra.ofAxioms_oadd? _ _ _ _ _ _) x) y

private noncomputable def termHom (k : EffectAlgebraHom F T) :
    @EffectAlgebraHom F (TermQuot k) _ (instEffectAlgebraTermQuot k) :=
  let _ := instEffectAlgebraTermQuot k
  let hinj := termEval_injective k
  { toFun := fun b ↦ Quotient.mk (termSetoid k) (.elem b)
    map_oadd?_some' := fun {b₁ b₂ s} h ↦ Option.map_injective hinj <| by
      rw [termQuot_oadd?, termOadd?_map, Option.map_some]; exact k.map_oadd?_eq_some h
    map_one' := hinj <| by
      rw [show (1 : TermQuot k) = termOne k from termQuot_one k]; exact k.map_one }

private lemma termHom_comp_eq {f g : EffectAlgebraHom E F} {k : EffectAlgebraHom F T}
    (hk : k.comp f = k.comp g) :
    let _ := instEffectAlgebraTermQuot k
    (termHom k).comp f = (termHom k).comp g := by
  let _ := instEffectAlgebraTermQuot k
  ext a
  have hka := DFunLike.congr_fun hk a
  rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply] at hka
  rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply]
  exact termEval_injective k hka

private lemma evalList_eq_map_termEval (k : EffectAlgebraHom F T) (bs : List F) :
    let _ := instEffectAlgebraTermQuot k
    evalList k bs = (evalList (termHom k) bs).map (termEval k) := by
  let _ := instEffectAlgebraTermQuot k
  induction bs with
  | nil =>
    rw [evalList_nil, evalList_nil, Option.map_some,
      show (0 : TermQuot k) = termZero k from termQuot_zero k]
    rfl
  | cons b bs ih =>
    change (evalList k bs).bind (fun s ↦ oadd? (k b) s) = _
    rw [ih, evalList]
    symm
    refine option_bind_map_comm _ _ (termEval k) (fun s ↦ oadd? (k b) s) fun s ↦ ?_
    rw [termQuot_oadd?]
    exact termOadd?_map k (termHom k b) s

private lemma isDefined_forall {f g : EffectAlgebraHom E F} {bs : List F}
    (h : IsDefined f g bs) {k : EffectAlgebraHom F T} (hk : k.comp f = k.comp g) :
    (evalList k bs).isSome := by
  let _ := instEffectAlgebraTermQuot k
  rw [evalList_eq_map_termEval k bs, Option.isSome_map]
  exact h (TermQuot k) (termHom k) (termHom_comp_eq hk)

private lemma rel_forall {f g : EffectAlgebraHom E F} {x y : QRep f g}
    (h : Rel f g x y) {k : EffectAlgebraHom F T} (hk : k.comp f = k.comp g) :
    evalList k x.val = evalList k y.val := by
  let _ := instEffectAlgebraTermQuot k
  rw [evalList_eq_map_termEval k x.val, evalList_eq_map_termEval k y.val]
  exact congrArg (Option.map (termEval k)) (h (TermQuot k) (termHom k) (termHom_comp_eq hk))

private noncomputable def evalQ {f g : EffectAlgebraHom E F} {k : EffectAlgebraHom F T}
    (hk : k.comp f = k.comp g) : GEAHom (Q f g) T where
  toFun := Quotient.lift (fun x : QRep f g ↦ (evalList k x.val).get
      (isDefined_forall x.property hk))
    fun x y h ↦ by
      apply Option.some.inj; rw [Option.some_get, Option.some_get]; exact rel_forall h hk
  map_oadd?_some' {q₁ q₂ q₃} h := by
    induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    induction q₃ using Quotient.inductionOn with | h z =>
    obtain ⟨_, hrel⟩ := (oaddAuxQ_mk_eq_some_iff x y z).mp h
    have hx := Option.some_get (isDefined_forall x.property hk)
    have hy := Option.some_get (isDefined_forall y.property hk)
    have hz := Option.some_get (isDefined_forall z.property hk)
    have hev : evalList k (x.val ++ y.val) = evalList k z.val := rel_forall hrel hk
    rw [evalList_append, ← hx, ← hy, Option.bind_some, Option.bind_some, ← hz] at hev
    exact hev

private lemma evalQ_mk {f g : EffectAlgebraHom E F} {k : EffectAlgebraHom F T}
    (hk : k.comp f = k.comp g) (x : QRep f g) :
    some (evalQ hk (Quotient.mk (qSetoid f g) x)) = evalList k x.val :=
  Option.some_get (isDefined_forall x.property hk)

end TermModel

variable {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]

/-- Universal property of `Order.EffectCoequalizer f g`: lift any morphism
`k : EffectAlgebraHom F T` satisfying `k.comp f = k.comp g` to `EffectCoequalizer f g → T`. -/
noncomputable def lift (f g : EffectAlgebraHom E F) {T : Type w} [EffectAlgebra T]
    (k : EffectAlgebraHom F T) (hk : k.comp f = k.comp g) :
    EffectAlgebraHom (EffectCoequalizer f g) T where
  toFun x := evalQ hk (valQ x)
  map_oadd?_some' {_ _ _} h := (evalQ hk).map_oadd?_eq_some (valQ_oadd?_eq_some_iff.mp h)
  map_one' := Option.some.inj <| by
    rw [valQ_one]
    exact (evalQ_mk hk ⟨[1], isDefined_singleton f g 1⟩).trans
      (by rw [evalList_singleton, k.map_one])

/-- Evaluation of `EffectCoequalizer.lift f g k hk` on generator images `π f g b`. -/
@[simp, grind =]
theorem lift_π (f g : EffectAlgebraHom E F) {T : Type w} [EffectAlgebra T]
    (k : EffectAlgebraHom F T) (hk : k.comp f = k.comp g) (b : F) :
    lift f g k hk (π f g b) = k b := by
  apply Option.some.inj
  dsimp only [lift]
  rw [EffectAlgebraHom.coe_mk, GEAHom.coe_mk, valQ_π,
    evalQ_mk hk ⟨[b], isDefined_singleton f g b⟩, evalList_singleton]

/-- Factorization `(lift f g k hk).comp (hom f g) = k`. -/
@[simp, grind =]
theorem lift_comp (f g : EffectAlgebraHom E F) {T : Type w} [EffectAlgebra T]
    (k : EffectAlgebraHom F T) (hk : k.comp f = k.comp g) :
    (lift f g k hk).comp (hom f g) = k := by
  ext b; rw [EffectAlgebraHom.comp_apply, hom_apply, lift_π]

/-- Uniqueness of `GEAHom (EffectCoequalizer f g) T` determined by values on `π f g b`. -/
theorem geahom_ext {f g : EffectAlgebraHom E F} {T : Type w} [GeneralizedEffectAlgebra T]
    {h₁ h₂ : GEAHom (EffectCoequalizer f g) T} (h : ∀ b : F, h₁ (π f g b) = h₂ (π f g b)) :
    h₁ = h₂ := by
  ext y
  obtain ⟨bs, hbs⟩ := exists_listOrthoSum_hom y
  have hh₁ := h₁.map_listOrthoSum hbs
  have hh₂ := h₂.map_listOrthoSum hbs
  have hmap : (bs.map (hom f g)).map h₁ = (bs.map (hom f g)).map h₂ := by
    simp [List.map_map, Function.comp_def, h]
  rw [hmap] at hh₁
  exact listOrthoSum_unique hh₁ hh₂

/-- Uniqueness of `EffectAlgebraHom (EffectCoequalizer f g) T` determined by values on `π`. -/
theorem hom_ext {f g : EffectAlgebraHom E F} {T : Type w} [EffectAlgebra T]
    {h₁ h₂ : EffectAlgebraHom (EffectCoequalizer f g) T}
    (h : ∀ b : F, h₁ (π f g b) = h₂ (π f g b)) : h₁ = h₂ := by
  have hgea : h₁.toGEAHom = h₂.toGEAHom := geahom_ext h
  exact EffectAlgebraHom.ext fun x ↦ DFunLike.congr_fun hgea x

/-- Uniqueness of the universal factorization `EffectCoequalizer.lift`. -/
theorem lift_unique (f g : EffectAlgebraHom E F) {T : Type w} [EffectAlgebra T]
    (k : EffectAlgebraHom F T) (hk : k.comp f = k.comp g)
    (h : EffectAlgebraHom (EffectCoequalizer f g) T) (hh : h.comp (hom f g) = k) :
    h = lift f g k hk :=
  hom_ext fun b ↦ by
    have hhb := DFunLike.congr_fun hh b
    rw [EffectAlgebraHom.comp_apply, hom_apply] at hhb
    exact hhb.trans (lift_π f g k hk b).symm

/-- Natural bijection between morphisms out of `Order.EffectCoequalizer f g` and morphisms
out of `F` that coequalize `f` and `g`. -/
noncomputable def homEquiv (f g : EffectAlgebraHom E F) (T : Type w) [EffectAlgebra T] :
    EffectAlgebraHom (EffectCoequalizer f g) T ≃
      { k : EffectAlgebraHom F T // k.comp f = k.comp g } where
  toFun h := ⟨h.comp (hom f g), by
    ext a
    rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply,
      EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply, hom_apply, hom_apply,
      π_comp_eq f g a]⟩
  invFun k := lift f g k.val k.property
  left_inv h := (lift_unique f g _ _ h rfl).symm
  right_inv k := Subtype.ext (lift_comp f g k.val k.property)

@[simp, grind =]
theorem homEquiv_apply (f g : EffectAlgebraHom E F) (T : Type w) [EffectAlgebra T]
    (h : EffectAlgebraHom (EffectCoequalizer f g) T) :
    (homEquiv f g T h).val = h.comp (hom f g) := by rfl

@[simp, grind =]
theorem homEquiv_symm_apply (f g : EffectAlgebraHom E F) (T : Type w) [EffectAlgebra T]
    (k : { k : EffectAlgebraHom F T // k.comp f = k.comp g }) :
    (homEquiv f g T).symm k = lift f g k.val k.property := by rfl

/-- When `f = g`, `Order.EffectCoequalizer f g` is canonically isomorphic to `F`. -/
noncomputable def isoOfEq {f g : EffectAlgebraHom E F} (hfg : f = g) :
    EffectAlgebraIso (EffectCoequalizer f g) F :=
  let φ : EffectAlgebraHom (EffectCoequalizer f g) F :=
    lift f g EffectAlgebraHom.id (congrArg (EffectAlgebraHom.id.comp ·) hfg)
  have hcomp : (hom f g).comp φ = EffectAlgebraHom.id :=
    hom_ext fun b ↦ by
      rw [EffectAlgebraHom.comp_apply, hom_apply, lift_π, EffectAlgebraHom.id_apply,
        EffectAlgebraHom.id_apply]
  EffectAlgebraIso.ofEffectAlgebraHom φ (hom f g)
    (fun y ↦ by
      have hy := DFunLike.congr_fun hcomp y
      rwa [EffectAlgebraHom.comp_apply, EffectAlgebraHom.id_apply] at hy)
    (fun b ↦ by rw [hom_apply, lift_π, EffectAlgebraHom.id_apply])

@[simp, grind =]
theorem isoOfEq_apply {f g : EffectAlgebraHom E F} (hfg : f = g) (b : F) :
    isoOfEq hfg (π f g b) = b := by
  dsimp only [isoOfEq]
  rw [EffectAlgebraIso.ofEffectAlgebraHom_apply, lift_π, EffectAlgebraHom.id_apply]

@[simp, grind =]
theorem isoOfEq_symm_apply {f g : EffectAlgebraHom E F} (hfg : f = g) (b : F) :
    (isoOfEq hfg).symm b = π f g b :=
  (congrArg (isoOfEq hfg).symm (isoOfEq_apply hfg b)).symm.trans
    ((isoOfEq hfg).symm_apply_apply (π f g b))

end Universal

end EffectCoequalizer

/-! ### Coequalizers and Cocompleteness in `Order.EffectCat` -/

namespace EffectCat

open CategoryTheory

/-- Coequalizer object of two parallel morphisms `f, g : E ⟶ F` in `EffectCat.{u}`. -/
@[expose] noncomputable def coequalizerObj {E F : EffectCat.{u}} (f g : E ⟶ F) :
    EffectCat.{u} :=
  EffectCat.of (EffectCoequalizer f.hom g.hom)

/-- Canonical coequalizer cofork for a parallel pair `f, g : E ⟶ F` in `EffectCat.{u}`. -/
@[expose] noncomputable def coequalizerCofork {E F : EffectCat.{u}} (f g : E ⟶ F) :
    Limits.Cofork f g :=
  Limits.Cofork.ofπ (ofHom (EffectCoequalizer.hom f.hom g.hom))
    (hom_ext (EffectCoequalizer.condition f.hom g.hom))

@[simp]
theorem coequalizerCofork_pt {E F : EffectCat.{u}} (f g : E ⟶ F) :
    (coequalizerCofork f g).pt = coequalizerObj f g := by rfl

@[simp]
theorem coequalizerCofork_π {E F : EffectCat.{u}} (f g : E ⟶ F) :
    (coequalizerCofork f g).π = ofHom (EffectCoequalizer.hom f.hom g.hom) := by rfl

/-- The cofork `EffectCat.coequalizerCofork f g` is a colimit cocone in `EffectCat.{u}`. -/
noncomputable def isColimitCoequalizerCofork {E F : EffectCat.{u}} (f g : E ⟶ F) :
    Limits.IsColimit (coequalizerCofork f g) :=
  Limits.Cofork.IsColimit.mk (coequalizerCofork f g)
    (fun s ↦ ofHom (EffectCoequalizer.lift f.hom g.hom s.π.hom (congrArg Hom.hom s.condition)))
    (fun s ↦ hom_ext (EffectCoequalizer.lift_comp f.hom g.hom s.π.hom _))
    (fun s m hm ↦ hom_ext
      (EffectCoequalizer.lift_unique f.hom g.hom s.π.hom (congrArg Hom.hom s.condition) m.hom
        (congrArg Hom.hom hm)))

/-- `EffectCat.{u}` has all coequalizers. -/
noncomputable instance instHasCoequalizers : Limits.HasCoequalizers EffectCat.{u} :=
  have : ∀ {E F : EffectCat.{u}} {f g : E ⟶ F},
      Limits.HasColimit (Limits.parallelPair f g) := fun {_ _ f g} ↦
    Limits.HasColimit.mk
      { cocone := coequalizerCofork f g
        isColimit := isColimitCoequalizerCofork f g }
  Limits.hasCoequalizers_of_hasColimit_parallelPair EffectCat.{u}

/-- `EffectCat.{u}` is cocomplete: it admits all small colimits indexed by `Type u`. -/
noncomputable instance instHasColimits : Limits.HasColimits EffectCat.{u} :=
  Limits.has_colimits_of_hasCoequalizers_and_coproducts.{u}

end EffectCat

end Order
