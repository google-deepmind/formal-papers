module

public import Mathlib.Data.PFunctor.Univariate.Basic
public import PaperLib.Data.W.Basic

/-!
# Polynomial Functors, Lenses, Free Monads, and Sums

This module develops foundational categorical and monadic infrastructure for univariate polynomial
functors `P : _root_.PFunctor.{uA, uB}` (`X ↦ Σ a : P.A, P.B a → X`) at full universe generality:

- Yoneda natural transformations `PaperLib.PFunctor.NatHom P F` into arbitrary type-indexed
  functors `F : Type uB → Type v`;
- morphisms of polynomial functors (`PaperLib.PFunctor.Lens P Q`), identity and composition
  (`Lens.id`, `Lens.comp`), category laws (`Lens.id_comp`, `Lens.comp_id`, `Lens.comp_assoc`), and
  the Yoneda equivalence `PaperLib.PFunctor.lensEquivNatHom : Lens P Q ≃ NatHom P Q.Obj`;
- the free monad `PaperLib.PFunctor.Free P C` on a polynomial functor `P` with operations
  `Free.call`, `Free.bind`, `Free.map`, full monad and functor simplification laws, `Monad` and
  `LawfulMonad` instances on `Free P`, the canonical tree equivalence
  `Free.equivWType : Free P C ≃ WType (Free.treeArity P C)`, and unconditional well-foundedness
  `Free.wellFounded_isDirectSubtree` of the direct subtree relation `Free.IsDirectSubtree`
  deduced from `WType.wellFounded_isChild`;
- Kleisli effect implementations `PaperLib.PFunctor.Impl P Q := NatHom P (Free Q)` and the
  canonical embedding `Impl.ofLens : Lens P Q → Impl P Q`;
- indexed sums `PaperLib.PFunctor.sigma U P`, binary coproducts `PaperLib.PFunctor.sum P Q`, and
  the initial empty polynomial `PaperLib.PFunctor.zero`, together with their universal lenses,
  extensionality principles, hom equivalences (`sigmaHomEquiv`, `sumHomEquiv`), free-monad liftings
  (`Free.liftSigma`, `Free.liftSumInl`, `Free.liftSumInr`), and closed-program equivalences
  (`Free.zeroEquiv`, `Impl.closedEquiv`).

## Main declarations

- `PaperLib.PFunctor.NatHom`, `PaperLib.PFunctor.natHom_def`: dependent Yoneda representation of
  natural transformations out of `P`.
- `PaperLib.PFunctor.Lens`, `PaperLib.PFunctor.Lens.id`, `PaperLib.PFunctor.Lens.comp`,
  `PaperLib.PFunctor.Lens.id_comp`, `PaperLib.PFunctor.Lens.comp_id`,
  `PaperLib.PFunctor.Lens.comp_assoc`, `PaperLib.PFunctor.lensEquivNatHom`: polynomial lenses,
  categorical composition, and the Yoneda equivalence `Lens P Q ≃ NatHom P Q.Obj`.
- `PaperLib.PFunctor.Free`, `PaperLib.PFunctor.Free.call`, `PaperLib.PFunctor.Free.bind`,
  `PaperLib.PFunctor.Free.map`, `PaperLib.PFunctor.Free.instMonad`,
  `PaperLib.PFunctor.Free.instLawfulMonad`: free monad over `P` and its monad laws.
- `PaperLib.PFunctor.Free.treeLabel`, `PaperLib.PFunctor.Free.treeArity`,
  `PaperLib.PFunctor.Free.toWType`, `PaperLib.PFunctor.Free.ofWType`,
  `PaperLib.PFunctor.Free.equivWType`, `PaperLib.PFunctor.Free.IsDirectSubtree`,
  `PaperLib.PFunctor.Free.wellFounded_isDirectSubtree`: `WType` representation and unconditional
  well-foundedness of `Free P C`.
- `PaperLib.PFunctor.Impl`, `PaperLib.PFunctor.Impl.ofLens`: Kleisli implementations between
  polynomial functors.
- `PaperLib.PFunctor.sigma`, `PaperLib.PFunctor.sigma.inl`, `PaperLib.PFunctor.sigma.desc`,
  `PaperLib.PFunctor.sigma.desc_comp_inl`, `PaperLib.PFunctor.sigma.hom_ext`,
  `PaperLib.PFunctor.sigmaHomEquiv`, `PaperLib.PFunctor.Free.liftSigma`: indexed coproducts of
  polynomial functors.
- `PaperLib.PFunctor.sum`, `PaperLib.PFunctor.sum.inl`, `PaperLib.PFunctor.sum.inr`,
  `PaperLib.PFunctor.sum.elim`, `PaperLib.PFunctor.sum.elim_comp_inl`,
  `PaperLib.PFunctor.sum.elim_comp_inr`, `PaperLib.PFunctor.sum.hom_ext`,
  `PaperLib.PFunctor.sumHomEquiv`, `PaperLib.PFunctor.Free.liftSumInl`,
  `PaperLib.PFunctor.Free.liftSumInr`: binary coproducts of polynomial functors.
- `PaperLib.PFunctor.zero`, `PaperLib.PFunctor.zero.elim`, `PaperLib.PFunctor.Free.zeroEquiv`,
  `PaperLib.PFunctor.Impl.closedEquiv`: empty polynomial functor and closed program equivalences.

## References

* C. B. Aberlé, *Compositional Program Verification with Polynomial Functors in Dependent Type
  Theory*, arXiv:2604.01303 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PFunctor

open _root_.PFunctor

universe uA uB uC uD uE uF uG uH v w

section NatHomSection

/-- Yoneda representation `(a : P.A) → F (P.B a)` of natural transformations from a polynomial
functor `P : _root_.PFunctor.{uA, uB}` to `F : Type uB → Type v`. -/
abbrev NatHom (P : _root_.PFunctor.{uA, uB}) (F : Type uB → Type v) : Type (max uA v) :=
  (a : P.A) → F (P.B a)

/-- Unfolding characterization of `PaperLib.PFunctor.NatHom`. -/
lemma natHom_def (P : _root_.PFunctor.{uA, uB}) (F : Type uB → Type v) :
    NatHom P F = ((a : P.A) → F (P.B a)) :=
  rfl

end NatHomSection

section LensSection

/-- A lens (morphism of polynomial functors) from `P` to `Q`, consisting of a covariant map
`fwd : P.A → Q.A` on shapes and a family of contravariant maps `bwd a : Q.B (fwd a) → P.B a` on
positions. -/
@[ext]
structure Lens (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    Type (max uA uB uC uD) where
  /-- Covariant map on shapes. -/
  fwd : P.A → Q.A
  /-- Contravariant map on positions above each shape `a : P.A`. -/
  bwd : ∀ a : P.A, Q.B (fwd a) → P.B a

namespace Lens

/-- The identity lens on a polynomial functor `P`. -/
@[expose]
def id (P : _root_.PFunctor.{uA, uB}) : Lens P P where
  fwd := _root_.id
  bwd _ := _root_.id

/-- Composition `g.comp f` of polynomial lenses `f : Lens P Q` and `g : Lens Q R`. -/
@[expose]
def comp {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} (g : Lens Q R) (f : Lens P Q) : Lens P R where
  fwd a := g.fwd (f.fwd a)
  bwd a r := f.bwd a (g.bwd (f.fwd a) r)

@[simp, grind =] lemma id_fwd (P : _root_.PFunctor.{uA, uB}) (a : P.A) :
    (Lens.id P).fwd a = a := rfl

@[simp, grind =] lemma id_bwd (P : _root_.PFunctor.{uA, uB}) (a : P.A) (q : P.B a) :
    (Lens.id P).bwd a q = q := rfl

@[simp, grind =] lemma comp_fwd {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} (g : Lens Q R) (f : Lens P Q) (a : P.A) :
    (g.comp f).fwd a = g.fwd (f.fwd a) := rfl

@[simp, grind =] lemma comp_bwd {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} (g : Lens Q R) (f : Lens P Q) (a : P.A)
    (r : R.B (g.fwd (f.fwd a))) :
    (g.comp f).bwd a r = f.bwd a (g.bwd (f.fwd a) r) := rfl

/-- Left identity law for lens composition. -/
@[simp, grind =] theorem id_comp {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    (f : Lens P Q) : (Lens.id Q).comp f = f := rfl

/-- Right identity law for lens composition. -/
@[simp, grind =] theorem comp_id {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    (f : Lens P Q) : f.comp (Lens.id P) = f := rfl

/-- Associativity of lens composition. -/
@[simp, grind =] theorem comp_assoc {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} {S : _root_.PFunctor.{uG, uH}}
    (h : Lens R S) (g : Lens Q R) (f : Lens P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Lens

/-- Yoneda equivalence identifying lenses `Lens P Q` with dependent families
`NatHom P Q.Obj = (a : P.A) → Q (P.B a)`. -/
@[expose]
def lensEquivNatHom (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    Lens P Q ≃ NatHom P Q.Obj where
  toFun f a := Obj.mk (f.fwd a) (f.bwd a)
  invFun η :=
    { fwd a := Obj.fst (η a)
      bwd a := Obj.snd (η a) }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma lensEquivNatHom_apply {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (f : Lens P Q) (a : P.A) :
    lensEquivNatHom P Q f a = Obj.mk (f.fwd a) (f.bwd a) := rfl

@[simp, grind =] lemma lensEquivNatHom_symm_fwd {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (η : NatHom P Q.Obj) (a : P.A) :
    ((lensEquivNatHom P Q).symm η).fwd a = Obj.fst (η a) := rfl

@[simp, grind =] lemma lensEquivNatHom_symm_bwd {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (η : NatHom P Q.Obj) (a : P.A) (q : Q.B (Obj.fst (η a))) :
    ((lensEquivNatHom P Q).symm η).bwd a q = Obj.snd (η a) q := rfl

end LensSection

section FreeSection

/-- Free monad generated by a polynomial functor `P : _root_.PFunctor.{uA, uB}` over a leaf type
`C : Type v`, representing well-founded interaction trees with leaves `pure c` and internal
operation nodes `callBind a k`. -/
inductive Free (P : _root_.PFunctor.{uA, uB}) (C : Type v) : Type (max uA uB v) where
  /-- Return a pure leaf value `c : C`. -/
  | pure (c : C) : Free P C
  /-- Invoke operation `a : P.A` and continue with `k : P.B a → Free P C`. -/
  | callBind (a : P.A) (k : P.B a → Free P C) : Free P C

namespace Free

/-- Generic single-operation tree `callBind a pure : Free P (P.B a)`. -/
@[expose]
def call {P : _root_.PFunctor.{uA, uB}} (a : P.A) : Free P (P.B a) :=
  .callBind a .pure

/-- Unfolding characterization of `Free.call`. -/
lemma call_def {P : _root_.PFunctor.{uA, uB}} (a : P.A) : call a = callBind a pure := rfl

/-- Monadic substitution (grafting) on `Free P`: replaces each leaf `pure c` with `k c`. -/
@[expose]
def bind {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    (x : Free P C) (k : C → Free P D) : Free P D :=
  match x with
  | .pure c => k c
  | .callBind a cont => .callBind a (fun b ↦ bind (cont b) k)

/-- Covariant functorial action on `Free P`, applying `f : C → D` to every leaf value. -/
@[expose]
def map {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    (f : C → D) (x : Free P C) : Free P D :=
  match x with
  | .pure c => .pure (f c)
  | .callBind a cont => .callBind a (fun b ↦ map f (cont b))

@[simp, grind =] lemma pure_bind {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    (c : C) (k : C → Free P D) : (pure c).bind k = k c := rfl

@[simp, grind =] lemma callBind_bind {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    (a : P.A) (cont : P.B a → Free P C) (k : C → Free P D) :
    (callBind a cont).bind k = callBind a (fun b ↦ (cont b).bind k) := rfl

@[simp, grind =] theorem bind_pure {P : _root_.PFunctor.{uA, uB}} {C : Type v} (x : Free P C) :
    x.bind pure = x := by
  induction x with
  | pure _ => rfl
  | callBind _ _ ih => simp only [callBind_bind, ih]

@[simp, grind =] theorem bind_assoc {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    {E : Type uE} (x : Free P C) (k₁ : C → Free P D) (k₂ : D → Free P E) :
    (x.bind k₁).bind k₂ = x.bind (fun c ↦ (k₁ c).bind k₂) := by
  induction x with
  | pure _ => rfl
  | callBind _ _ ih => simp only [callBind_bind, ih]

@[simp, grind =] lemma call_bind {P : _root_.PFunctor.{uA, uB}} {D : Type w}
    (a : P.A) (k : P.B a → Free P D) : (call a).bind k = callBind a k := rfl

@[simp, grind =] lemma map_pure {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    (f : C → D) (c : C) : (pure c : Free P C).map f = pure (f c) := rfl

@[simp, grind =] lemma map_callBind {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    (f : C → D) (a : P.A) (cont : P.B a → Free P C) :
    (callBind a cont).map f = callBind a (fun b ↦ (cont b).map f) := rfl

@[simp, grind =] theorem map_bind {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    {E : Type uE} (f : C → D) (x : Free P C) (k : D → Free P E) :
    (x.map f).bind k = x.bind (fun c ↦ k (f c)) := by
  induction x with
  | pure _ => rfl
  | callBind _ _ ih => simp only [map_callBind, callBind_bind, ih]

@[simp, grind =] theorem map_id {P : _root_.PFunctor.{uA, uB}} {C : Type v} (x : Free P C) :
    x.map id = x := by
  induction x with
  | pure _ => rfl
  | callBind _ _ ih => simp only [map_callBind, ih]

@[simp, grind =] theorem map_comp {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w}
    {E : Type uE} (g : D → E) (f : C → D) (x : Free P C) :
    (x.map f).map g = x.map (g ∘ f) := by
  induction x with
  | pure _ => rfl
  | callBind _ _ ih => simp only [map_callBind, ih]

/-- Canonical `Monad` instance on `Free.{uA, uB, w} P`. -/
instance instMonad (P : _root_.PFunctor.{uA, uB}) : Monad (Free.{uA, uB, w} P) where
  pure := pure
  bind := bind
  map := map

/-- Canonical `LawfulMonad` instance on `Free.{uA, uB, w} P`. -/
instance instLawfulMonad (P : _root_.PFunctor.{uA, uB}) : LawfulMonad (Free.{uA, uB, w} P) :=
  LawfulMonad.mk' (Free.{uA, uB, w} P)
    (id_map := map_id)
    (pure_bind := pure_bind)
    (bind_assoc := bind_assoc)
    (bind_pure_comp := fun f x ↦ by
      induction x with
      | pure _ => rfl
      | callBind a cont ih =>
        change callBind a (fun b ↦ bind (cont b) (fun c ↦ pure (f c))) =
          callBind a (fun b ↦ map f (cont b))
        congr 1
        funext b
        exact ih b)

section WTypeEquiv

/-- Node label type `C ⊕ P.A` for representing `Free P C` as a `WType`. -/
abbrev treeLabel (P : _root_.PFunctor.{uA, uB}) (C : Type v) : Type (max uA v) :=
  C ⊕ P.A

/-- Unfolding characterization of `Free.treeLabel`. -/
lemma treeLabel_def (P : _root_.PFunctor.{uA, uB}) (C : Type v) :
    treeLabel P C = (C ⊕ P.A) := rfl

/-- Branching arity family over `treeLabel P C`: empty `PEmpty.{uB + 1}` on pure leaves and `P.B a`
on operation nodes. -/
@[expose, implicit_reducible]
def treeArity (P : _root_.PFunctor.{uA, uB}) (C : Type v) : treeLabel P C → Type uB
  | .inl _ => PEmpty.{uB + 1}
  | .inr a => P.B a

/-- Unfolding characterization of `Free.treeArity`. -/
lemma treeArity_def (P : _root_.PFunctor.{uA, uB}) (C : Type v) (lbl : treeLabel P C) :
    treeArity P C lbl = match lbl with | .inl _ => PEmpty.{uB + 1} | .inr a => P.B a := rfl

/-- Embedding of `Free P C` into `WType (treeArity P C)`. -/
@[expose]
def toWType {P : _root_.PFunctor.{uA, uB}} {C : Type v} : Free P C → WType (treeArity P C)
  | .pure c => ⟨.inl c, PEmpty.elim⟩
  | .callBind a k => ⟨.inr a, fun b ↦ toWType (k b)⟩

/-- Decoding from `WType (treeArity P C)` back to `Free P C`. -/
@[expose]
def ofWType {P : _root_.PFunctor.{uA, uB}} {C : Type v} : WType (treeArity P C) → Free P C
  | ⟨.inl c, _⟩ => .pure c
  | ⟨.inr a, f⟩ => .callBind a (fun b ↦ ofWType (f b))

/-- Canonical equivalence between the free monad `Free P C` and the well-founded tree type
`WType (Free.treeArity P C)`. -/
@[expose]
def equivWType (P : _root_.PFunctor.{uA, uB}) (C : Type v) : Free P C ≃ WType (treeArity P C) where
  toFun := toWType
  invFun := ofWType
  left_inv x := by
    induction x with
    | pure _ => rfl
    | callBind a k ih =>
      change callBind a (fun b ↦ ofWType (toWType (k b))) = callBind a k
      simp only [ih]
  right_inv w := by
    induction w with
    | mk lbl f ih =>
      cases lbl with
      | inl c =>
        change (WType.mk (Sum.inl c) PEmpty.elim : WType (treeArity P C)) = WType.mk (Sum.inl c) f
        congr 1
        exact funext (fun e ↦ PEmpty.elim e)
      | inr a =>
        change (WType.mk (Sum.inr a) (fun b ↦ toWType (ofWType (f b))) : WType (treeArity P C)) =
          WType.mk (Sum.inr a) f
        congr 1
        exact funext ih

@[simp, grind =] lemma equivWType_pure {P : _root_.PFunctor.{uA, uB}} {C : Type v} (c : C) :
    equivWType P C (pure c) =
      (WType.mk (Sum.inl c) PEmpty.elim : WType (treeArity P C)) := rfl

@[simp, grind =] lemma equivWType_callBind {P : _root_.PFunctor.{uA, uB}} {C : Type v}
    (a : P.A) (k : P.B a → Free P C) :
    equivWType P C (callBind a k) =
      (WType.mk (Sum.inr a) (fun b ↦ equivWType P C (k b)) : WType (treeArity P C)) := rfl

@[simp, grind =] lemma equivWType_symm_mk_inl {P : _root_.PFunctor.{uA, uB}} {C : Type v}
    (c : C) (f : PEmpty.{uB + 1} → WType (treeArity P C)) :
    (equivWType P C).symm (WType.mk (Sum.inl c) f) = pure c := rfl

@[simp, grind =] lemma equivWType_symm_mk_inr {P : _root_.PFunctor.{uA, uB}} {C : Type v}
    (a : P.A) (f : P.B a → WType (treeArity P C)) :
    (equivWType P C).symm (WType.mk (Sum.inr a) f) =
      callBind a (fun b ↦ (equivWType P C).symm (f b)) := rfl

/-- Direct subtree relation on `Free P C`: `IsDirectSubtree x y` holds when `y = callBind a k`
and `x = k b` for some `b : P.B a`. -/
@[expose]
def IsDirectSubtree {P : _root_.PFunctor.{uA, uB}} {C : Type v} (x : Free P C) : Free P C → Prop
  | .pure _ => False
  | .callBind _ k => ∃ b, k b = x

/-- Unfolding characterization of `Free.IsDirectSubtree`. -/
lemma isDirectSubtree_def {P : _root_.PFunctor.{uA, uB}} {C : Type v} (x y : Free P C) :
    IsDirectSubtree x y ↔
      match y with
      | .pure _ => False
      | .callBind _ k => ∃ b, k b = x := Iff.rfl

@[simp, grind =] lemma isDirectSubtree_pure {P : _root_.PFunctor.{uA, uB}} {C : Type v}
    (x : Free P C) (c : C) :
    IsDirectSubtree x (pure c) ↔ False := Iff.rfl

@[simp, grind =] lemma isDirectSubtree_callBind {P : _root_.PFunctor.{uA, uB}} {C : Type v}
    (x : Free P C) (a : P.A) (k : P.B a → Free P C) :
    IsDirectSubtree x (callBind a k) ↔ ∃ b : P.B a, k b = x := Iff.rfl

/-- Characterization of `Free.IsDirectSubtree` in terms of `WType.IsChild` across
`Free.equivWType`. -/
theorem isDirectSubtree_iff_isChild_equivWType {P : _root_.PFunctor.{uA, uB}} {C : Type v}
    (x y : Free P C) :
    IsDirectSubtree x y ↔ WType.IsChild (equivWType P C x) (equivWType P C y) := by
  cases y with
  | pure c =>
    simp only [isDirectSubtree_pure, equivWType_pure, WType.isChild_mk_iff, false_iff]
    rintro ⟨e, _⟩
    exact PEmpty.elim e
  | callBind a k =>
    simp only [isDirectSubtree_callBind, equivWType_callBind, WType.isChild_mk_iff,
      (equivWType P C).injective.eq_iff]
    exact Iff.rfl

/-- Unconditional well-foundedness of `Free.IsDirectSubtree` on `Free P C`, deduced from
`WType.wellFounded_isChild` via `Free.equivWType`. -/
theorem wellFounded_isDirectSubtree {P : _root_.PFunctor.{uA, uB}} {C : Type v} :
    WellFounded (IsDirectSubtree (P := P) (C := C)) :=
  Subrelation.wf (fun h ↦ (isDirectSubtree_iff_isChild_equivWType _ _).mp h)
    (InvImage.wf (equivWType P C) WType.wellFounded_isChild)

/-- Typeclass instance registering unconditional well-foundedness of `Free.IsDirectSubtree`. -/
instance instWellFoundedIsDirectSubtree {P : _root_.PFunctor.{uA, uB}} {C : Type v} :
    WellFounded (IsDirectSubtree (P := P) (C := C)) :=
  wellFounded_isDirectSubtree

/-- Well-founded relation instance on `Free P C` induced by `Free.IsDirectSubtree`. -/
instance instWellFoundedRelation {P : _root_.PFunctor.{uA, uB}} {C : Type v} :
    WellFoundedRelation (Free P C) :=
  ⟨IsDirectSubtree, wellFounded_isDirectSubtree⟩

end WTypeEquiv

end Free

end FreeSection

section ImplSection

/-- Kleisli morphism (effect implementation) from `P` to `Q`, assigning to each operation
`a : P.A` a free `Q`-program returning `P.B a`. -/
abbrev Impl (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    Type (max uA uB uC uD) :=
  NatHom P (Free Q)

/-- Unfolding characterization of `PaperLib.PFunctor.Impl`. -/
lemma impl_def (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    Impl P Q = NatHom P (Free Q) := rfl

namespace Impl

/-- Embed a lens `f : Lens P Q` into a one-step Kleisli implementation `Impl P Q`. -/
@[expose]
def ofLens {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}} (f : Lens P Q) :
    Impl P Q :=
  fun a ↦ Free.callBind (f.fwd a) (fun q ↦ Free.pure (f.bwd a q))

@[simp, grind =] lemma ofLens_apply {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    (f : Lens P Q) (a : P.A) :
    ofLens f a = Free.callBind (f.fwd a) (fun q ↦ Free.pure (f.bwd a q)) := rfl

end Impl

end ImplSection

section SigmaSection

/-- Indexed coproduct (sigma) of a family of polynomial functors
`P : U → _root_.PFunctor.{uA, uB}`. -/
@[expose, implicit_reducible]
def sigma (U : Type w) (P : U → _root_.PFunctor.{uA, uB}) : _root_.PFunctor.{max w uA, uB} where
  A := Σ u : U, (P u).A
  B
    | ⟨u, a⟩ => (P u).B a

@[simp, grind =] lemma sigma_A (U : Type w) (P : U → _root_.PFunctor.{uA, uB}) :
    (sigma U P).A = (Σ u : U, (P u).A) := rfl

@[simp, grind =] lemma sigma_B (U : Type w) (P : U → _root_.PFunctor.{uA, uB}) (u : U)
    (a : (P u).A) :
    (sigma U P).B ⟨u, a⟩ = (P u).B a := rfl

namespace sigma

/-- Canonical injection lens from `P u` into the indexed sum `sigma U P`. -/
@[expose]
def inl {U : Type w} {P : U → _root_.PFunctor.{uA, uB}} (u : U) : Lens (P u) (sigma U P) where
  fwd a := ⟨u, a⟩
  bwd _ b := b

@[simp, grind =] lemma inl_fwd {U : Type w} {P : U → _root_.PFunctor.{uA, uB}} (u : U)
    (a : (P u).A) :
    (inl (P := P) u).fwd a = ⟨u, a⟩ := rfl

@[simp, grind =] lemma inl_bwd {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    (u : U) (a : (P u).A) (b : (P u).B a) :
    (inl (P := P) u).bwd a b = b := rfl

/-- Coproduct eliminator (universal mediator) out of `sigma U P`. -/
@[expose]
def desc {U : Type w} {P : U → _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    (f : ∀ u : U, Lens (P u) Q) : Lens (sigma U P) Q where
  fwd
    | ⟨u, a⟩ => (f u).fwd a
  bwd
    | ⟨u, a⟩ => (f u).bwd a

@[simp, grind =] lemma desc_fwd {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (f : ∀ u : U, Lens (P u) Q) (u : U) (a : (P u).A) :
    (desc f).fwd ⟨u, a⟩ = (f u).fwd a := rfl

@[simp, grind =] lemma desc_bwd {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (f : ∀ u : U, Lens (P u) Q) (u : U) (a : (P u).A)
    (q : Q.B ((f u).fwd a)) :
    (desc f).bwd ⟨u, a⟩ q = (f u).bwd a q := rfl

/-- Universal computation law for `sigma.desc`: precomposing with `sigma.inl u` recovers
`f u`. -/
@[simp, grind =] theorem desc_comp_inl {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (f : ∀ u : U, Lens (P u) Q) (u : U) :
    (desc f).comp (inl u) = f u := rfl

/-- Extensionality for lenses out of `sigma U P`: two lenses `h₁, h₂ : Lens (sigma U P) Q`
are equal if they agree after precomposition with `sigma.inl u` for all `u : U`. -/
@[ext]
theorem hom_ext {U : Type w} {P : U → _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {h₁ h₂ : Lens (sigma U P) Q}
    (h : ∀ u : U, h₁.comp (inl u) = h₂.comp (inl u)) :
    h₁ = h₂ := by
  cases h₁ with
  | mk fwd₁ bwd₁ =>
    cases h₂ with
    | mk fwd₂ bwd₂ =>
      have hfwd : fwd₁ = fwd₂ := by
        funext ⟨u, a⟩
        exact congrArg (fun k : Lens (P u) Q ↦ k.fwd a) (h u)
      subst hfwd
      congr 1
      funext ⟨u, a⟩ q
      have hbu : (fun a' q' ↦ bwd₁ ⟨u, a'⟩ q') = (fun a' q' ↦ bwd₂ ⟨u, a'⟩ q') :=
        eq_of_heq (Lens.mk.inj (h u)).2
      exact congrFun (congrFun hbu a) q

end sigma

/-- Universal property equivalence for indexed sums of polynomial functors:
`Lens (sigma U P) Q ≃ (∀ u : U, Lens (P u) Q)`. -/
@[expose]
def sigmaHomEquiv (U : Type w) (P : U → _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    Lens (sigma U P) Q ≃ (∀ u : U, Lens (P u) Q) where
  toFun h u := h.comp (sigma.inl u)
  invFun f := sigma.desc f
  left_inv _ := sigma.hom_ext (fun _ ↦ rfl)
  right_inv f := funext (fun u ↦ sigma.desc_comp_inl f u)

@[simp, grind =] lemma sigmaHomEquiv_apply {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (h : Lens (sigma U P) Q) (u : U) :
    sigmaHomEquiv U P Q h u = h.comp (sigma.inl u) := rfl

@[simp, grind =] lemma sigmaHomEquiv_symm_apply {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (f : ∀ u : U, Lens (P u) Q) :
    (sigmaHomEquiv U P Q).symm f = sigma.desc f := rfl

/-- Lift a free program over component `P u` into the indexed sum `sigma U P`. -/
@[expose]
def Free.liftSigma {U : Type w} {P : U → _root_.PFunctor.{uA, uB}} {C : Type v}
    (u : U) : Free (P u) C → Free (sigma U P) C
  | .pure c => .pure c
  | .callBind a k => .callBind (⟨u, a⟩ : (sigma U P).A) (fun b ↦ Free.liftSigma u (k b))

@[simp, grind =] lemma Free.liftSigma_pure {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {C : Type v} (u : U) (c : C) :
    Free.liftSigma u (.pure c : Free (P u) C) = .pure c := rfl

@[simp, grind =] lemma Free.liftSigma_callBind {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {C : Type v} (u : U) (a : (P u).A) (k : (P u).B a → Free (P u) C) :
    Free.liftSigma u (.callBind a k) =
      .callBind (⟨u, a⟩ : (sigma U P).A) (fun b ↦ Free.liftSigma u (k b)) := rfl

@[simp, grind =] theorem Free.liftSigma_bind {U : Type w} {P : U → _root_.PFunctor.{uA, uB}}
    {C : Type v} {D : Type uE} (u : U) (x : Free (P u) C) (k : C → Free (P u) D) :
    Free.liftSigma u (x.bind k) = (Free.liftSigma u x).bind (fun c ↦ Free.liftSigma u (k c)) := by
  induction x with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.callBind_bind, Free.liftSigma_callBind, Free.liftSigma_callBind, Free.callBind_bind]
    simp only [ih]

end SigmaSection

section SumSection

/-- Binary coproduct (sum) `sum P Q` of two polynomial functors `P` and `Q` sharing position
universe `uB`. -/
@[expose, implicit_reducible]
def sum (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uB}) :
    _root_.PFunctor.{max uA uC, uB} where
  A := P.A ⊕ Q.A
  B
    | .inl a => P.B a
    | .inr c => Q.B c

@[simp, grind =] lemma sum_A (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uB}) :
    (sum P Q).A = (P.A ⊕ Q.A) := rfl

@[simp, grind =] lemma sum_B_inl (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uB})
    (a : P.A) : (sum P Q).B (.inl a) = P.B a := rfl

@[simp, grind =] lemma sum_B_inr (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uB})
    (c : Q.A) : (sum P Q).B (.inr c) = Q.B c := rfl

namespace sum

/-- Left coproduct injection lens `P → sum P Q`. -/
@[expose]
def inl {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}} : Lens P (sum P Q) where
  fwd a := .inl a
  bwd _ b := b

/-- Right coproduct injection lens `Q → sum P Q`. -/
@[expose]
def inr {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}} : Lens Q (sum P Q) where
  fwd c := .inr c
  bwd _ b := b

@[simp, grind =] lemma inl_fwd {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    (a : P.A) : (inl : Lens P (sum P Q)).fwd a = .inl a := rfl

@[simp, grind =] lemma inl_bwd {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    (a : P.A) (b : P.B a) :
    (inl : Lens P (sum P Q)).bwd a b = b := rfl

@[simp, grind =] lemma inr_fwd {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    (c : Q.A) : (inr : Lens Q (sum P Q)).fwd c = .inr c := rfl

@[simp, grind =] lemma inr_bwd {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    (c : Q.A) (b : Q.B c) :
    (inr : Lens Q (sum P Q)).bwd c b = b := rfl

/-- Binary coproduct eliminator `sum.elim f g : Lens (sum P Q) R` from `f : Lens P R` and
`g : Lens Q R`. -/
@[expose]
def elim {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    {R : _root_.PFunctor.{uD, uE}} (f : Lens P R) (g : Lens Q R) : Lens (sum P Q) R where
  fwd
    | .inl a => f.fwd a
    | .inr c => g.fwd c
  bwd
    | .inl a => f.bwd a
    | .inr c => g.bwd c

@[simp, grind =] lemma elim_fwd_inl {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    {R : _root_.PFunctor.{uD, uE}} (f : Lens P R) (g : Lens Q R) (a : P.A) :
    (elim f g).fwd (.inl a) = f.fwd a := rfl

@[simp, grind =] lemma elim_fwd_inr {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    {R : _root_.PFunctor.{uD, uE}} (f : Lens P R) (g : Lens Q R) (c : Q.A) :
    (elim f g).fwd (.inr c) = g.fwd c := rfl

@[simp, grind =] lemma elim_bwd_inl {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    {R : _root_.PFunctor.{uD, uE}} (f : Lens P R) (g : Lens Q R) (a : P.A)
    (r : R.B (f.fwd a)) :
    (elim f g).bwd (.inl a) r = f.bwd a r := rfl

@[simp, grind =] lemma elim_bwd_inr {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    {R : _root_.PFunctor.{uD, uE}} (f : Lens P R) (g : Lens Q R) (c : Q.A)
    (r : R.B (g.fwd c)) :
    (elim f g).bwd (.inr c) r = g.bwd c r := rfl

/-- Left computation law for `sum.elim`: precomposing with `sum.inl` recovers `f`. -/
@[simp, grind =] theorem elim_comp_inl {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {R : _root_.PFunctor.{uD, uE}}
    (f : Lens P R) (g : Lens Q R) :
    (elim f g).comp inl = f := rfl

/-- Right computation law for `sum.elim`: precomposing with `sum.inr` recovers `g`. -/
@[simp, grind =] theorem elim_comp_inr {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {R : _root_.PFunctor.{uD, uE}}
    (f : Lens P R) (g : Lens Q R) :
    (elim f g).comp inr = g := rfl

/-- Extensionality for lenses out of `sum P Q`: two lenses `h₁, h₂ : Lens (sum P Q) R` are
equal if they agree after precomposing with `sum.inl` and `sum.inr`. -/
@[ext]
theorem hom_ext {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}}
    {R : _root_.PFunctor.{uD, uE}} {h₁ h₂ : Lens (sum P Q) R}
    (hl : h₁.comp inl = h₂.comp inl)
    (hr : h₁.comp inr = h₂.comp inr) :
    h₁ = h₂ := by
  rcases h₁ with ⟨fwd₁, bwd₁⟩
  rcases h₂ with ⟨fwd₂, bwd₂⟩
  have hfwd : fwd₁ = fwd₂ := by
    funext x
    cases x with
    | inl a => exact congrArg (fun k : Lens P R ↦ k.fwd a) hl
    | inr c => exact congrArg (fun k : Lens Q R ↦ k.fwd c) hr
  subst hfwd
  congr 1
  funext x r
  cases x with
  | inl a => exact congrFun (congrFun (eq_of_heq (Lens.mk.inj hl).2) a) r
  | inr c => exact congrFun (congrFun (eq_of_heq (Lens.mk.inj hr).2) c) r

end sum

/-- Universal property equivalence for binary coproducts of polynomial functors:
`Lens (sum P Q) R ≃ Lens P R × Lens Q R`. -/
@[expose]
def sumHomEquiv (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uB})
    (R : _root_.PFunctor.{uD, uE}) :
    Lens (sum P Q) R ≃ Lens P R × Lens Q R where
  toFun h := (h.comp sum.inl, h.comp sum.inr)
  invFun fg := sum.elim fg.1 fg.2
  left_inv _ := sum.hom_ext rfl rfl
  right_inv fg := Prod.ext (sum.elim_comp_inl fg.1 fg.2) (sum.elim_comp_inr fg.1 fg.2)

@[simp, grind =] lemma sumHomEquiv_apply {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {R : _root_.PFunctor.{uD, uE}} (h : Lens (sum P Q) R) :
    sumHomEquiv P Q R h = (h.comp sum.inl, h.comp sum.inr) := rfl

@[simp, grind =] lemma sumHomEquiv_symm_apply {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {R : _root_.PFunctor.{uD, uE}} (fg : Lens P R × Lens Q R) :
    (sumHomEquiv P Q R).symm fg = sum.elim fg.1 fg.2 := rfl

/-- Lift a free program over `P` into the left summand of `sum P Q`. -/
@[expose]
def Free.liftSumInl {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}} {C : Type v} :
    Free P C → Free (sum P Q) C
  | .pure c => .pure c
  | .callBind a k => .callBind (Sum.inl a : (sum P Q).A) (fun b ↦ Free.liftSumInl (k b))

/-- Lift a free program over `Q` into the right summand of `sum P Q`. -/
@[expose]
def Free.liftSumInr {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uB}} {C : Type v} :
    Free Q C → Free (sum P Q) C
  | .pure c => .pure c
  | .callBind c k => .callBind (Sum.inr c : (sum P Q).A) (fun b ↦ Free.liftSumInr (k b))

@[simp, grind =] lemma Free.liftSumInl_pure {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {C : Type v} (c : C) :
    Free.liftSumInl (Q := Q) (.pure c : Free P C) = .pure c := rfl

@[simp, grind =] lemma Free.liftSumInl_callBind {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {C : Type v} (a : P.A) (k : P.B a → Free P C) :
    Free.liftSumInl (Q := Q) (.callBind a k) =
      .callBind (Sum.inl a : (sum P Q).A) (fun b ↦ Free.liftSumInl (k b)) := rfl

@[simp, grind =] theorem Free.liftSumInl_bind {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {C : Type v} {D : Type w} (x : Free P C) (k : C → Free P D) :
    Free.liftSumInl (Q := Q) (x.bind k) =
      (Free.liftSumInl (Q := Q) x).bind (fun c ↦ Free.liftSumInl (Q := Q) (k c)) := by
  induction x with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.callBind_bind, Free.liftSumInl_callBind, Free.liftSumInl_callBind, Free.callBind_bind]
    simp only [ih]

@[simp, grind =] lemma Free.liftSumInr_pure {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {C : Type v} (c : C) :
    Free.liftSumInr (P := P) (.pure c : Free Q C) = .pure c := rfl

@[simp, grind =] lemma Free.liftSumInr_callBind {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {C : Type v} (c : Q.A) (k : Q.B c → Free Q C) :
    Free.liftSumInr (P := P) (.callBind c k) =
      .callBind (Sum.inr c : (sum P Q).A) (fun b ↦ Free.liftSumInr (k b)) := rfl

@[simp, grind =] theorem Free.liftSumInr_bind {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uB}} {C : Type v} {D : Type w} (x : Free Q C) (k : C → Free Q D) :
    Free.liftSumInr (P := P) (x.bind k) =
      (Free.liftSumInr (P := P) x).bind (fun c ↦ Free.liftSumInr (P := P) (k c)) := by
  induction x with
  | pure _ => rfl
  | callBind c cont ih =>
    rw [Free.callBind_bind, Free.liftSumInr_callBind, Free.liftSumInr_callBind, Free.callBind_bind]
    simp only [ih]

end SumSection

section ZeroSection

/-- Initial (empty) polynomial functor with no operations (`A := PEmpty.{uA + 1}`). -/
@[expose, implicit_reducible]
def zero : _root_.PFunctor.{uA, uB} where
  A := PEmpty.{uA + 1}
  B := PEmpty.elim

@[simp, grind =] lemma zero_A : (zero.{uA, uB}).A = PEmpty.{uA + 1} := rfl

namespace zero

/-- Unique lens out of the empty polynomial functor `PaperLib.PFunctor.zero`. -/
@[expose]
def elim {P : _root_.PFunctor.{uC, uD}} : Lens zero.{uA, uB} P where
  fwd := PEmpty.elim
  bwd a := PEmpty.elim a

/-- Extensionality for lenses out of `PaperLib.PFunctor.zero`: any two lenses out of `zero` are
equal. -/
@[ext]
theorem hom_ext {P : _root_.PFunctor.{uC, uD}} (f g : Lens zero.{uA, uB} P) : f = g := by
  rcases f with ⟨fwd₁, bwd₁⟩
  rcases g with ⟨fwd₂, bwd₂⟩
  have hfwd : fwd₁ = fwd₂ := funext (fun a ↦ PEmpty.elim a)
  subst hfwd
  congr 1
  funext a
  exact PEmpty.elim a

end zero

/-- Canonical equivalence identifying free programs over `PaperLib.PFunctor.zero` with pure leaf
values in `C`. -/
@[expose]
def Free.zeroEquiv (C : Type v) : Free zero.{uA, uB} C ≃ C where
  toFun
    | .pure c => c
    | .callBind a _ => PEmpty.elim a
  invFun := Free.pure
  left_inv x := by
    cases x with
    | pure _ => rfl
    | callBind a _ => exact PEmpty.elim a
  right_inv _ := rfl

@[simp, grind =] lemma Free.zeroEquiv_pure {C : Type v} (c : C) :
    Free.zeroEquiv.{uA, uB} C (.pure c) = c := rfl

@[simp, grind =] lemma Free.zeroEquiv_symm_apply {C : Type v} (c : C) :
    (Free.zeroEquiv.{uA, uB} C).symm c = .pure c := rfl

/-- Canonical equivalence identifying closed implementations `Impl P PaperLib.PFunctor.zero` with
dependent sections `(a : P.A) → P.B a`. -/
@[expose]
def Impl.closedEquiv (P : _root_.PFunctor.{uA, uB}) :
    Impl P zero.{uC, uD} ≃ (∀ a : P.A, P.B a) :=
  Equiv.piCongrRight (fun a ↦ Free.zeroEquiv.{uC, uD} (P.B a))

@[simp, grind =] lemma Impl.closedEquiv_apply {P : _root_.PFunctor.{uA, uB}}
    (f : Impl P zero.{uC, uD}) (a : P.A) :
    Impl.closedEquiv P f a = Free.zeroEquiv (P.B a) (f a) := rfl

@[simp, grind =] lemma Impl.closedEquiv_symm_apply {P : _root_.PFunctor.{uA, uB}}
    (s : ∀ a : P.A, P.B a) (a : P.A) :
    (Impl.closedEquiv.{uA, uB, uC, uD} P).symm s a = .pure (s a) := rfl

end ZeroSection

end PaperLib.PFunctor
