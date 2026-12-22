/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.Semialgebra
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety

import Mathlib.Tactic.FinCases

/-!
# Algebraic Presentations of Monads and Semialgebras

This module formalizes concrete universal-algebraic presentations of monads and Eilenberg–Moore
semialgebras on `Type w` via equational varieties `FirstOrder.Language.Variety`, constructs the
syntactic semialgebra variety `FirstOrder.Language.Variety.semialgebraVariety` obtained by
adjoining an idempotent unary operation symbol together with operation-absorption and relativized
defining equations, states the open Semialgebra Presentation Conjecture (Petrişan and Sarkis,
EPTCS 351, 2021), and proves unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) both the fixed-point retract model theorem and the base case for
the empty variety presenting `Monad.id (Type w)`.

## Main definitions

- `FirstOrder.Language.Variety.modelCatForget`: concrete forgetful functor on
  `Variety.ModelCat V` to `Type w`.
- `FirstOrder.Language.Variety.PresentsMonad`,
  `FirstOrder.Language.Variety.PresentsSemialgebra`: concrete algebraic presentations of
  `M.Algebra` and `M.Semialgebra` over `Type w`.
- `FirstOrder.Language.WithIdempotentUnaryFunc`,
  `FirstOrder.Language.withIdempotentUnary`,
  `FirstOrder.Language.idemTerm`,
  `FirstOrder.Language.Term.embedIdempotentUnary`,
  `FirstOrder.Language.Term.substIdempotentUnary`,
  `FirstOrder.Language.idemOp`,
  `FirstOrder.Language.reductIdempotentUnary`: signature extension `Σ ⊔ {idem : 1}`, term
  translations `t ↦ t` and `t(x₁, …, xₙ) ↦ t(idem x₁, …, idem xₙ)`, interpretation of `idem`,
  and `L`-reduct.
- `FirstOrder.Language.Variety.semialgebraEquations`,
  `FirstOrder.Language.Variety.semialgebraVariety`: syntactic semialgebra variety `(Σ^s, E^s)`.
- `FirstOrder.Language.Variety.IdemFixedPoint`,
  `FirstOrder.Language.Variety.idemFixedPointStructure`: fixed-point retract
  `{x : M // idem x = x}` of a `V.semialgebraVariety`-model `M` and its canonical `L`-structure.
- `FirstOrder.Language.Variety.SemialgebraPresentationConjecture`: statement of the open
  Semialgebra Presentation Conjecture.
- `FirstOrder.Language.Variety.emptyVariety`: the empty equational variety over
  `Language.empty`.

## Main results

- `FirstOrder.Language.Variety.PresentsMonad.nonempty_catIso`,
  `FirstOrder.Language.Variety.PresentsMonad.nonempty_equiv`,
  `FirstOrder.Language.Variety.PresentsMonad.congr_iso`: categorical isomorphism/equivalence
  consequences and monad-isomorphism invariance of `PresentsMonad`.
- `FirstOrder.Language.Variety.PresentsSemialgebra.nonempty_catIso`,
  `FirstOrder.Language.Variety.PresentsSemialgebra.nonempty_equiv`: categorical isomorphism and
  equivalence consequences of `PresentsSemialgebra`.
- `FirstOrder.Language.realize_idemTerm`,
  `FirstOrder.Language.realize_embedIdempotentUnary`,
  `FirstOrder.Language.realize_substIdempotentUnary`: term realization identities on
  `L.withIdempotentUnary`-structures.
- `FirstOrder.Language.Variety.semialgebraVariety_models_iff`,
  `FirstOrder.Language.Variety.models_idemFixedPoint`: semantic characterization of
  `V.semialgebraVariety` and canonical `V`-algebra theorem for `IdemFixedPoint L M`.
- `FirstOrder.Language.Variety.emptyVariety_presentsMonad_id`,
  `FirstOrder.Language.Variety.semialgebraVariety_emptyVariety_presentsSemialgebra_id`:
  unconditional verification of the conjecture for `emptyVariety` presenting `Monad.id (Type w)`.

## References

- D. Petrişan and R. Sarkis, *Semialgebras and Weak Distributive Laws*, Electronic Proceedings in
  Theoretical Computer Science **351** (2021), 222–239, `doi:10.4204/eptcs.351.14`,
  `arXiv:2106.13489`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Cambridge
  University Press, 1994, `doi:10.1017/cbo9780511525865`.

## Tags

universal algebra, monads, semialgebras, equational varieties, algebraic presentations
-/

public section

namespace FirstOrder.Language

open CategoryTheory

universe u v w

section Presentations

namespace Variety

variable {L : Language.{u, v}}

/-- Concrete forgetful functor from `Variety.ModelCat V` to `Type w` sending each model to its
underlying carrier type and each homomorphism to its underlying function. -/
@[expose, simps]
def modelCatForget (V : L.Variety) : ModelCat.{u, v, w} V ⥤ Type w where
  obj A := A
  map f := ↾f.hom

attribute [grind =] modelCatForget_obj modelCatForget_map

/-- An equational variety `V : L.Variety` concretely presents a monad `M : Monad (Type w)` when
there exist mutually inverse functors between `Variety.ModelCat V` and `M.Algebra` commuting
strictly with the forgetful functors to `Type w`. -/
@[expose]
def PresentsMonad (V : L.Variety) (M : Monad (Type w)) : Prop :=
  ∃ (F : ModelCat.{u, v, w} V ⥤ M.Algebra) (G : M.Algebra ⥤ ModelCat.{u, v, w} V),
    F ⋙ G = 𝟭 (ModelCat.{u, v, w} V) ∧
      G ⋙ F = 𝟭 M.Algebra ∧
      F ⋙ M.forget = V.modelCatForget

/-- Definitional unfolding of `Variety.PresentsMonad`. -/
theorem presentsMonad_def (V : L.Variety) (M : Monad (Type w)) :
    PresentsMonad.{u, v, w} V M =
      ∃ (F : ModelCat.{u, v, w} V ⥤ M.Algebra) (G : M.Algebra ⥤ ModelCat.{u, v, w} V),
        F ⋙ G = 𝟭 (ModelCat.{u, v, w} V) ∧
          G ⋙ F = 𝟭 M.Algebra ∧
          F ⋙ M.forget = V.modelCatForget := rfl

/-- Characterization of `Variety.PresentsMonad`. -/
@[grind =]
theorem presentsMonad_iff (V : L.Variety) (M : Monad (Type w)) :
    PresentsMonad.{u, v, w} V M ↔
      ∃ (F : ModelCat.{u, v, w} V ⥤ M.Algebra) (G : M.Algebra ⥤ ModelCat.{u, v, w} V),
        F ⋙ G = 𝟭 (ModelCat.{u, v, w} V) ∧
          G ⋙ F = 𝟭 M.Algebra ∧
          F ⋙ M.forget = V.modelCatForget := Iff.rfl

private def catIsoOfStrictIso {C₁ : Type (w + 1)} [Category.{w} C₁] {C₂ : Type (w + 1)}
    [Category.{w} C₂] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₁) (hFG : F ⋙ G = 𝟭 C₁)
    (hGF : G ⋙ F = 𝟭 C₂) : Cat.of.{w, w + 1} C₁ ≅ Cat.of.{w, w + 1} C₂ where
  hom := F.toCatHom
  inv := G.toCatHom
  hom_inv_id := congrArg Functor.toCatHom hFG
  inv_hom_id := congrArg Functor.toCatHom hGF

private def equivOfStrictIso {C₁ : Type*} [Category C₁] {C₂ : Type*} [Category C₂]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₁) (hFG : F ⋙ G = 𝟭 C₁) (hGF : G ⋙ F = 𝟭 C₂) : C₁ ≌ C₂ where
  functor := F
  inverse := G
  unitIso := eqToIso hFG.symm
  counitIso := eqToIso hGF
  functor_unitIso_comp _ := by
    simp only [Functor.id_obj, Functor.comp_obj, eqToIso.hom, eqToHom_app, eqToHom_map,
      eqToHom_trans, eqToHom_refl]

/-- Any concrete monad presentation over a `Type 0`-signature induces an isomorphism in `Cat`
between `Variety.ModelCat V` and `M.Algebra`. -/
theorem PresentsMonad.nonempty_catIso {L₀ : Language.{0, 0}} {V : L₀.Variety}
    {M : Monad (Type w)} (h : PresentsMonad.{0, 0, w} V M) :
    Nonempty (Cat.of.{w, w + 1} (ModelCat.{0, 0, w} V) ≅ Cat.of.{w, w + 1} M.Algebra) := by
  rcases h with ⟨F, G, hFG, hGF, _⟩
  exact ⟨catIsoOfStrictIso F G hFG hGF⟩

/-- Any concrete monad presentation induces an equivalence of categories
`Variety.ModelCat V ≌ M.Algebra`. -/
theorem PresentsMonad.nonempty_equiv {V : L.Variety} {M : Monad (Type w)}
    (h : PresentsMonad.{u, v, w} V M) :
    Nonempty (ModelCat.{u, v, w} V ≌ M.Algebra) := by
  rcases h with ⟨F, G, hFG, hGF, _⟩
  exact ⟨equivOfStrictIso F G hFG hGF⟩

private lemma algebra_eqToHom_f {M : Monad (Type w)} {X Y : M.Algebra} (h : X = Y) (z : X.A) :
    (eqToHom h).f z = cast (congrArg Monad.Algebra.A h) z := by
  subst h
  rfl

private theorem algebraFunctorOfMonadHom_comp {M₁ M₂ : Monad (Type w)} (f : M₁ ⟶ M₂)
    (g : M₂ ⟶ M₁) (hgf : g ≫ f = 𝟙 M₂) :
    Monad.algebraFunctorOfMonadHom f ⋙ Monad.algebraFunctorOfMonadHom g = 𝟭 M₂.Algebra := by
  have hobj : ∀ A : M₂.Algebra,
      (Monad.algebraFunctorOfMonadHom g).obj ((Monad.algebraFunctorOfMonadHom f).obj A) = A := by
    intro A
    cases A with | mk X a u asc =>
    dsimp [Monad.algebraFunctorOfMonadHom]
    congr 1
    have hi : g.app X ≫ f.app X = 𝟙 (M₂.obj X) :=
      NatTrans.congr_app (congrArg MonadHom.toNatTrans hgf) X
    rw [← Category.assoc, hi, Category.id_comp]
  refine CategoryTheory.Functor.ext hobj fun A B φ ↦ ?_
  ext x
  change φ.f x = (eqToHom (hobj B).symm).f (φ.f ((eqToHom (hobj A)).f x))
  rw [algebra_eqToHom_f, algebra_eqToHom_f]
  rfl

private lemma presentsMonad_of_monadIso {V : L.Variety} {M₁ M₂ : Monad (Type w)} (e : M₁ ≅ M₂)
    (h : PresentsMonad.{u, v, w} V M₁) : PresentsMonad.{u, v, w} V M₂ := by
  rcases h with ⟨F, G, hFG, hGF, hforget⟩
  refine ⟨F ⋙ Monad.algebraFunctorOfMonadHom e.inv,
    Monad.algebraFunctorOfMonadHom e.hom ⋙ G, ?_, ?_, hforget⟩
  · calc (F ⋙ Monad.algebraFunctorOfMonadHom e.inv) ⋙ (Monad.algebraFunctorOfMonadHom e.hom ⋙ G)
        = F ⋙ (Monad.algebraFunctorOfMonadHom e.inv ⋙ Monad.algebraFunctorOfMonadHom e.hom) ⋙ G :=
          rfl
      _ = F ⋙ 𝟭 M₁.Algebra ⋙ G := by rw [algebraFunctorOfMonadHom_comp e.inv e.hom e.hom_inv_id]
      _ = 𝟭 (ModelCat.{u, v, w} V) := hFG
  · calc (Monad.algebraFunctorOfMonadHom e.hom ⋙ G) ⋙ (F ⋙ Monad.algebraFunctorOfMonadHom e.inv)
        = Monad.algebraFunctorOfMonadHom e.hom ⋙ (G ⋙ F) ⋙ Monad.algebraFunctorOfMonadHom e.inv :=
          rfl
      _ = Monad.algebraFunctorOfMonadHom e.hom ⋙ 𝟭 M₁.Algebra ⋙
            Monad.algebraFunctorOfMonadHom e.inv := by rw [hGF]
      _ = 𝟭 M₂.Algebra := algebraFunctorOfMonadHom_comp e.hom e.inv e.inv_hom_id

/-- Concrete monad presentations are invariant under monad isomorphisms `M₁ ≅ M₂`. -/
theorem PresentsMonad.congr_iso {V : L.Variety} {M₁ M₂ : Monad (Type w)} (e : M₁ ≅ M₂) :
    PresentsMonad.{u, v, w} V M₁ ↔ PresentsMonad.{u, v, w} V M₂ :=
  ⟨presentsMonad_of_monadIso e, presentsMonad_of_monadIso e.symm⟩

/-- An equational variety `V : L.Variety` concretely presents the semialgebras of
`M : Monad (Type w)` when there exist mutually inverse functors between `Variety.ModelCat V` and
`M.Semialgebra` commuting strictly with the forgetful functors to `Type w`. -/
@[expose]
def PresentsSemialgebra (V : L.Variety) (M : Monad (Type w)) : Prop :=
  ∃ (F : ModelCat.{u, v, w} V ⥤ M.Semialgebra) (G : M.Semialgebra ⥤ ModelCat.{u, v, w} V),
    F ⋙ G = 𝟭 (ModelCat.{u, v, w} V) ∧
      G ⋙ F = 𝟭 M.Semialgebra ∧
      F ⋙ Monad.Semialgebra.forget M = V.modelCatForget

/-- Definitional unfolding of `Variety.PresentsSemialgebra`. -/
theorem presentsSemialgebra_def (V : L.Variety) (M : Monad (Type w)) :
    PresentsSemialgebra.{u, v, w} V M =
      ∃ (F : ModelCat.{u, v, w} V ⥤ M.Semialgebra) (G : M.Semialgebra ⥤ ModelCat.{u, v, w} V),
        F ⋙ G = 𝟭 (ModelCat.{u, v, w} V) ∧
          G ⋙ F = 𝟭 M.Semialgebra ∧
          F ⋙ Monad.Semialgebra.forget M = V.modelCatForget := rfl

/-- Characterization of `Variety.PresentsSemialgebra`. -/
@[grind =]
theorem presentsSemialgebra_iff (V : L.Variety) (M : Monad (Type w)) :
    PresentsSemialgebra.{u, v, w} V M ↔
      ∃ (F : ModelCat.{u, v, w} V ⥤ M.Semialgebra) (G : M.Semialgebra ⥤ ModelCat.{u, v, w} V),
        F ⋙ G = 𝟭 (ModelCat.{u, v, w} V) ∧
          G ⋙ F = 𝟭 M.Semialgebra ∧
          F ⋙ Monad.Semialgebra.forget M = V.modelCatForget := Iff.rfl

/-- Any concrete semialgebra presentation over a `Type 0`-signature induces an isomorphism in `Cat`
between `Variety.ModelCat V` and `M.Semialgebra`. -/
theorem PresentsSemialgebra.nonempty_catIso {L₀ : Language.{0, 0}} {V : L₀.Variety}
    {M : Monad (Type w)} (h : PresentsSemialgebra.{0, 0, w} V M) :
    Nonempty (Cat.of.{w, w + 1} (ModelCat.{0, 0, w} V) ≅ Cat.of.{w, w + 1} M.Semialgebra) := by
  rcases h with ⟨F, G, hFG, hGF, _⟩
  exact ⟨catIsoOfStrictIso F G hFG hGF⟩

/-- Any concrete semialgebra presentation induces an equivalence of categories
`Variety.ModelCat V ≌ M.Semialgebra`. -/
theorem PresentsSemialgebra.nonempty_equiv {V : L.Variety} {M : Monad (Type w)}
    (h : PresentsSemialgebra.{u, v, w} V M) :
    Nonempty (ModelCat.{u, v, w} V ≌ M.Semialgebra) := by
  rcases h with ⟨F, G, hFG, hGF, _⟩
  exact ⟨equivOfStrictIso F G hFG hGF⟩

end Variety

end Presentations

section SemialgebraVariety

/-- Operation symbols of `L.withIdempotentUnary`, adjoining a fresh unary symbol `idem` to the
operation symbols of `L`. -/
inductive WithIdempotentUnaryFunc (L : Language.{u, v}) : ℕ → Type u
  | of {n : ℕ} (f : L.Functions n) : WithIdempotentUnaryFunc L n
  | idem : WithIdempotentUnaryFunc L 1

/-- Language obtained from `L` by adjoining one fresh unary operation symbol `idem` and keeping
the same relation symbols as `L`. -/
@[expose]
def withIdempotentUnary (L : Language.{u, v}) : Language.{u, v} where
  Functions := WithIdempotentUnaryFunc L
  Relations := L.Relations

/-- If `L` is algebraic (has no relation symbols), then `L.withIdempotentUnary` is algebraic. -/
instance instIsAlgebraicWithIdempotentUnary (L : Language.{u, v}) [h : L.IsAlgebraic] :
    L.withIdempotentUnary.IsAlgebraic :=
  fun n ↦ h n

/-- Apply the adjoined unary operation symbol `idem` to a term `t`. -/
@[expose]
def idemTerm {L : Language.{u, v}} {α : Type*} (t : L.withIdempotentUnary.Term α) :
    L.withIdempotentUnary.Term α :=
  .func .idem ![t]

/-- Embed an `L`-term into `L.withIdempotentUnary.Term α` without modifying variables. -/
@[expose]
def Term.embedIdempotentUnary {L : Language.{u, v}} {α : Type*} :
    L.Term α → L.withIdempotentUnary.Term α
  | .var x => .var x
  | .func f ts => .func (.of f) fun i ↦ (ts i).embedIdempotentUnary

/-- Embedding a variable term leaves it unchanged. -/
@[simp, grind =]
lemma Term.embedIdempotentUnary_var {L : Language.{u, v}} {α : Type*} (x : α) :
    (Term.var x : L.Term α).embedIdempotentUnary = .var x := rfl

/-- Embedding a function application maps `f` to `WithIdempotentUnaryFunc.of f`. -/
@[simp, grind =]
lemma Term.embedIdempotentUnary_func {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    (Term.func f ts).embedIdempotentUnary =
      .func (.of f) fun i ↦ (ts i).embedIdempotentUnary := rfl

/-- Translate an `L`-term `t(x₁, …, xₙ)` into the `L.withIdempotentUnary`-term
`t(idem x₁, …, idem xₙ)`. -/
@[expose]
def Term.substIdempotentUnary {L : Language.{u, v}} {α : Type*} :
    L.Term α → L.withIdempotentUnary.Term α
  | .var x => idemTerm (.var x)
  | .func f ts => .func (.of f) fun i ↦ (ts i).substIdempotentUnary

/-- Relativizing a variable term wraps it in `idemTerm`. -/
@[simp, grind =]
lemma Term.substIdempotentUnary_var {L : Language.{u, v}} {α : Type*} (x : α) :
    (Term.var x : L.Term α).substIdempotentUnary = idemTerm (.var x) := rfl

/-- Relativizing a function application distributes over its argument terms. -/
@[simp, grind =]
lemma Term.substIdempotentUnary_func {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    (Term.func f ts).substIdempotentUnary =
      .func (.of f) fun i ↦ (ts i).substIdempotentUnary := rfl

/-- Interpretation of the adjoined unary operation `idem` on an `L.withIdempotentUnary`-structure
`M`. -/
@[expose]
def idemOp (L : Language.{u, v}) (M : Type w) [L.withIdempotentUnary.Structure M] (x : M) : M :=
  Structure.funMap (L := L.withIdempotentUnary) .idem ![x]

/-- Realizing `idemTerm t` evaluates `idemOp L M` at `t.realize v`. -/
@[simp, grind =]
lemma realize_idemTerm {L : Language.{u, v}} {M : Type w} [L.withIdempotentUnary.Structure M]
    {α : Type*} (v : α → M) (t : L.withIdempotentUnary.Term α) :
    (idemTerm t).realize v = idemOp L M (t.realize v) := by
  dsimp [idemTerm, idemOp, Term.realize]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Underlying `L`-structure reduct of an `L.withIdempotentUnary`-structure `M`. -/
@[expose, instance_reducible]
def reductIdempotentUnary (L : Language.{u, v}) (M : Type w)
    [L.withIdempotentUnary.Structure M] : L.Structure M where
  funMap f v := Structure.funMap (L := L.withIdempotentUnary) (.of f) v
  RelMap r v := Structure.RelMap (L := L.withIdempotentUnary) r v

/-- Realizing `t.embedIdempotentUnary` in `M` agrees with realizing `t` in the `L`-reduct of `M`. -/
theorem realize_embedIdempotentUnary {L : Language.{u, v}} {M : Type w}
    [L.withIdempotentUnary.Structure M] {α : Type*} (v : α → M) (t : L.Term α) :
    t.embedIdempotentUnary.realize v =
      @Term.realize L M (reductIdempotentUnary L M) α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    let _ : L.Structure M := reductIdempotentUnary L M
    simp only [Term.embedIdempotentUnary_func, Term.realize_func]
    change Structure.funMap (L := L.withIdempotentUnary) (.of f) _ =
      Structure.funMap (L := L.withIdempotentUnary) (.of f) _
    congr 1
    funext i
    exact ih i

/-- Realizing `t.substIdempotentUnary` at `v` agrees with realizing `t` at
`fun x ↦ idemOp L M (v x)` in the `L`-reduct of `M`. -/
theorem realize_substIdempotentUnary {L : Language.{u, v}} {M : Type w}
    [L.withIdempotentUnary.Structure M] {α : Type*} (v : α → M) (t : L.Term α) :
    t.substIdempotentUnary.realize v =
      @Term.realize L M (reductIdempotentUnary L M) α (fun x ↦ idemOp L M (v x)) t := by
  induction t with
  | var x =>
    let _ : L.Structure M := reductIdempotentUnary L M
    simp [Term.substIdempotentUnary_var]
  | func f ts ih =>
    let _ : L.Structure M := reductIdempotentUnary L M
    simp only [Term.substIdempotentUnary_func, Term.realize_func]
    change Structure.funMap (L := L.withIdempotentUnary) (.of f) _ =
      Structure.funMap (L := L.withIdempotentUnary) (.of f) _
    congr 1
    funext i
    exact ih i

namespace Variety

variable {L : Language.{u, v}}

/-- Defining finitary equations of the syntactic semialgebra variety `V.semialgebraVariety` over
`L.withIdempotentUnary`:
1. idempotence `idem (idem x₀) = idem x₀`,
2. output absorption `idem (op(x₀, …, x_{n-1})) = op(x₀, …, x_{n-1})` for all `op : L.Functions n`,
3. input absorption `op(x₀, …, x_{n-1}) = op(idem x₀, …, idem x_{n-1})` for all
   `op : L.Functions n`,
4. relativized equations `t(idem x₀, …, idem x_{n-1}) = s(idem x₀, …, idem x_{n-1})` for all
   `(n, t, s) ∈ V.equations`. -/
@[expose]
def semialgebraEquations (V : L.Variety) : Set L.withIdempotentUnary.FinEquation :=
  {⟨1, (idemTerm (idemTerm (.var 0)), idemTerm (.var 0))⟩} ∪
    {e | ∃ (n : ℕ) (op : L.Functions n),
      e = ⟨n, (idemTerm (.func (.of op) Term.var), .func (.of op) Term.var)⟩} ∪
    {e | ∃ (n : ℕ) (op : L.Functions n),
      e = ⟨n, (.func (.of op) Term.var, .func (.of op) fun i ↦ idemTerm (.var i))⟩} ∪
    ((fun e : L.FinEquation ↦
      (⟨e.1, (e.2.1.substIdempotentUnary, e.2.2.substIdempotentUnary)⟩ :
        L.withIdempotentUnary.FinEquation)) '' V.equations)

/-- The syntactic semialgebra variety `(Σ^s, E^s)` associated to `V : L.Variety`. -/
@[expose]
def semialgebraVariety (V : L.Variety) : L.withIdempotentUnary.Variety where
  equations := V.semialgebraEquations

/-- Semantic characterization of models of `V.semialgebraVariety`. -/
theorem semialgebraVariety_models_iff (V : L.Variety) (M : Type w)
    [L.withIdempotentUnary.Structure M] :
    V.semialgebraVariety.Models M ↔
      (∀ x : M, idemOp L M (idemOp L M x) = idemOp L M x) ∧
      (∀ (n : ℕ) (op : L.Functions n) (v : Fin n → M),
        idemOp L M (Structure.funMap (L := L.withIdempotentUnary) (.of op) v) =
          Structure.funMap (L := L.withIdempotentUnary) (.of op) v) ∧
      (∀ (n : ℕ) (op : L.Functions n) (v : Fin n → M),
        Structure.funMap (L := L.withIdempotentUnary) (.of op) v =
          Structure.funMap (L := L.withIdempotentUnary) (.of op) fun i ↦ idemOp L M (v i)) ∧
      (∀ e ∈ V.equations, ∀ v : Fin e.1 → M,
        @Term.realize L M (reductIdempotentUnary L M) (Fin e.1) (fun i ↦ idemOp L M (v i)) e.2.1 =
          @Term.realize L M (reductIdempotentUnary L M) (Fin e.1) (fun i ↦ idemOp L M (v i))
            e.2.2) := by
  simp only [Variety.models_iff, semialgebraVariety, semialgebraEquations]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have hid := h ⟨1, (idemTerm (idemTerm (.var 0)), idemTerm (.var 0))⟩
        (Or.inl (Or.inl (Or.inl rfl)))
      rw [satisfiesEquation_iff] at hid
      simpa using hid ![x]
    · intro n op v
      have hout := h ⟨n, (idemTerm (.func (.of op) Term.var), .func (.of op) Term.var)⟩
        (Or.inl (Or.inl (Or.inr ⟨n, op, rfl⟩)))
      rw [satisfiesEquation_iff] at hout
      simpa [Term.realize] using hout v
    · intro n op v
      have hin := h ⟨n, (.func (.of op) Term.var, .func (.of op) fun i ↦ idemTerm (.var i))⟩
        (Or.inl (Or.inr ⟨n, op, rfl⟩))
      rw [satisfiesEquation_iff] at hin
      simpa [Term.realize] using hin v
    · intro e he v
      have hl := h ⟨e.1, (e.2.1.substIdempotentUnary, e.2.2.substIdempotentUnary)⟩
        (Or.inr ⟨e, he, rfl⟩)
      rw [satisfiesEquation_iff] at hl
      simpa only [realize_substIdempotentUnary] using hl v
  · rintro ⟨hidem, hout, hin, hlift⟩ e he
    rw [satisfiesEquation_iff]
    rcases he with ((rfl | ⟨n, op, rfl⟩) | ⟨n, op, rfl⟩) | ⟨e₀, he₀, rfl⟩
    · intro v
      simpa using hidem (v 0)
    · intro v
      simpa [Term.realize] using hout n op v
    · intro v
      simpa [Term.realize] using hin n op v
    · intro v
      simpa only [realize_substIdempotentUnary] using hlift e₀ he₀ v

/-- Fixed-point subset `{x : M // idemOp L M x = x}` of the adjoined unary operation on `M`. -/
@[expose]
def IdemFixedPoint (L : Language.{u, v}) (M : Type w) [L.withIdempotentUnary.Structure M] :
    Type w :=
  {x : M // idemOp L M x = x}

/-- Canonical `L`-structure on `IdemFixedPoint L M` whenever `M` models `V.semialgebraVariety`,
closed under every `L`-operation by output absorption. -/
@[expose, instance_reducible]
def idemFixedPointStructure {V : L.Variety} {M : Type w} [L.withIdempotentUnary.Structure M]
    (hM : V.semialgebraVariety.Models M) : L.Structure (IdemFixedPoint L M) where
  funMap f v :=
    ⟨Structure.funMap (L := L.withIdempotentUnary) (.of f) (fun i ↦ (v i).val),
      ((semialgebraVariety_models_iff V M).mp hM).2.1 _ f (fun i ↦ (v i).val)⟩
  RelMap r v := Structure.RelMap (L := L.withIdempotentUnary) r (fun i ↦ (v i).val)

private lemma coe_realize_idemFixedPoint {V : L.Variety} {M : Type w}
    [L.withIdempotentUnary.Structure M] (hM : V.semialgebraVariety.Models M) {α : Type*}
    (v : α → IdemFixedPoint L M) (t : L.Term α) :
    (@Term.realize L (IdemFixedPoint L M) (idemFixedPointStructure hM) α v t).val =
      @Term.realize L M (reductIdempotentUnary L M) α (fun a ↦ idemOp L M (v a).val) t := by
  induction t with
  | var a => exact (v a).property.symm
  | func f ts ih =>
    let _ : L.Structure (IdemFixedPoint L M) := idemFixedPointStructure hM
    let _ : L.Structure M := reductIdempotentUnary L M
    simp only [Term.realize_func]
    change Structure.funMap (L := L.withIdempotentUnary) (.of f) _ =
      Structure.funMap (L := L.withIdempotentUnary) (.of f) _
    congr 1
    funext i
    exact ih i

/-- Whenever `M` models `V.semialgebraVariety`, its fixed-point retract `IdemFixedPoint L M`
models the original variety `V`. -/
theorem models_idemFixedPoint {V : L.Variety} {M : Type w} [L.withIdempotentUnary.Structure M]
    (hM : V.semialgebraVariety.Models M) :
    @Variety.Models L V (IdemFixedPoint L M) (idemFixedPointStructure hM) := by
  let _ : L.Structure (IdemFixedPoint L M) := idemFixedPointStructure hM
  rw [Variety.models_iff]
  intro e he
  rw [satisfiesEquation_iff]
  intro v
  apply Subtype.ext
  rw [coe_realize_idemFixedPoint hM v e.2.1, coe_realize_idemFixedPoint hM v e.2.2]
  exact ((semialgebraVariety_models_iff V M).mp hM).2.2.2 e he (fun i ↦ (v i).val)

/-- **Semialgebra Presentation Conjecture** (Petrişan and Sarkis, EPTCS 351, 2021): for every
finitary algebraic language `L`, every equational variety `V : L.Variety`, and every monad `M` on
`Type w`, if `V` concretely presents `M`, then `V.semialgebraVariety` concretely presents the
semialgebras of `M`. -/
@[expose]
def SemialgebraPresentationConjecture : Prop :=
  ∀ {L : Language.{u, 0}} [L.IsAlgebraic] (V : L.Variety) (M : Monad (Type w)),
    V.PresentsMonad M → V.semialgebraVariety.PresentsSemialgebra M

/-- Definitional unfolding of `Variety.SemialgebraPresentationConjecture`. -/
theorem semialgebraPresentationConjecture_def :
    SemialgebraPresentationConjecture.{u, w} =
      (∀ {L : Language.{u, 0}} [L.IsAlgebraic] (V : L.Variety) (M : Monad (Type w)),
        V.PresentsMonad M → V.semialgebraVariety.PresentsSemialgebra M) := rfl

/-- Characterization of `Variety.SemialgebraPresentationConjecture`. -/
@[grind =]
theorem semialgebraPresentationConjecture_iff :
    SemialgebraPresentationConjecture.{u, w} ↔
      ∀ {L : Language.{u, 0}} [L.IsAlgebraic] (V : L.Variety) (M : Monad (Type w)),
        V.PresentsMonad M → V.semialgebraVariety.PresentsSemialgebra M := Iff.rfl

end Variety

end SemialgebraVariety

section EmptyBaseCase

namespace Variety

/-- The empty equational variety over `Language.empty` (zero operations, zero equations). -/
@[expose]
def emptyVariety : Language.empty.Variety := ⟨∅⟩

private lemma modelCat_eqToHom_hom {L₀ : Language.{u, v}} {V : L₀.Variety}
    {X Y : ModelCat.{u, v, w} V} (h : X = Y) (z : X) :
    (eqToHom h).hom z = cast (congrArg Quasivariety.ModelCat.carrier h) z := by
  subst h
  rfl

private lemma semialgebra_eqToHom_f {M : Monad (Type w)} {X Y : M.Semialgebra} (h : X = Y)
    (z : X.A) : (eqToHom h).f z = cast (congrArg Monad.Semialgebra.A h) z := by
  subst h
  rfl

private lemma emptyStructure_unique {M : Type w} (s₁ s₂ : Language.empty.Structure M) :
    s₁ = s₂ := by
  cases s₁ with | mk f₁ r₁ =>
  cases s₂ with | mk f₂ r₂ =>
  congr
  · funext n op; exact Empty.elim op
  · funext n r; exact Empty.elim r

private def emptyModelCatToIdAlgebra :
    ModelCat.{0, 0, w} emptyVariety ⥤ (Monad.id (Type w)).Algebra where
  obj A :=
    { A := A
      a := ↾(_root_.id : A → A)
      unit := rfl
      assoc := rfl }
  map f :=
    { f := ↾f.hom
      h := rfl }

private lemma models_emptyVariety (M : Type w) [Language.empty.Structure M] :
    emptyVariety.Models M := by
  rw [Variety.models_iff]
  intro _ he
  exact False.elim he

private def idAlgebraToEmptyModelCat :
    (Monad.id (Type w)).Algebra ⥤ ModelCat.{0, 0, w} emptyVariety where
  obj X :=
    @ModelCat.of Language.empty emptyVariety X.A Language.emptyStructure
      (@models_emptyVariety X.A Language.emptyStructure)
  map f :=
    { hom :=
        { toFun := f.f
          map_fun' := fun {_} op _ ↦ Empty.elim op
          map_rel' := fun {_} r _ ↦ Empty.elim r } }

/-- The empty variety `emptyVariety` over `Language.empty` concretely presents
`Monad.id (Type w)`. -/
theorem emptyVariety_presentsMonad_id :
    PresentsMonad.{0, 0, w} emptyVariety (Monad.id (Type w)) := by
  refine ⟨emptyModelCatToIdAlgebra, idAlgebraToEmptyModelCat, ?_, ?_, rfl⟩
  · have hobj : ∀ A : ModelCat.{0, 0, w} emptyVariety,
        idAlgebraToEmptyModelCat.obj (emptyModelCatToIdAlgebra.obj A) = A := by
      intro A
      cases A with | mk carrier models =>
      rename_i str
      have hstr : Language.emptyStructure = str := emptyStructure_unique _ _
      dsimp only [idAlgebraToEmptyModelCat, emptyModelCatToIdAlgebra]
      rw [ModelCat.of_def, Quasivariety.ModelCat.of_def]
      subst hstr
      congr 1
    refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_
    ext x
    change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
    rw [modelCat_eqToHom_hom, modelCat_eqToHom_hom]
    rfl
  · have hobj : ∀ X : (Monad.id (Type w)).Algebra,
        emptyModelCatToIdAlgebra.obj (idAlgebraToEmptyModelCat.obj X) = X := by
      intro X
      have hu : X.a = 𝟙 X.A := X.unit
      cases X with | mk A a u asc =>
      dsimp at hu
      subst hu
      rfl
    refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
    ext x
    change f.f x = (eqToHom (hobj Y).symm).f (f.f ((eqToHom (hobj X)).f x))
    rw [algebra_eqToHom_f, algebra_eqToHom_f]
    rfl

@[instance_reducible]
private def emptyIdemStructureOfOp {M : Type w} (e : M → M) :
    Language.empty.withIdempotentUnary.Structure M where
  funMap {n} op v :=
    match op with
    | .of f => Empty.elim f
    | .idem => e (v 0)
  RelMap {_} r _ := Empty.elim r

private lemma emptyIdemStructure_eq {M : Type w}
    (str : Language.empty.withIdempotentUnary.Structure M) :
    emptyIdemStructureOfOp (idemOp Language.empty M) = str := by
  cases str with | mk f r =>
  dsimp [emptyIdemStructureOfOp, idemOp]
  congr
  · funext n op v
    cases op with
    | of g => exact Empty.elim g
    | idem =>
      have hv : ![v 0] = v := funext fun i ↦ by fin_cases i; rfl
      exact congrArg (f .idem) hv
  · funext n rel
    exact Empty.elim rel

private def emptySemiModelCatToIdSemialgebra :
    ModelCat.{0, 0, w} emptyVariety.semialgebraVariety ⥤
      (Monad.id (Type w)).Semialgebra where
  obj A :=
    { A := A
      a := ↾(idemOp Language.empty A)
      assoc := by
        ext x
        exact (((semialgebraVariety_models_iff emptyVariety A).mp A.models_variety).1 x).symm }
  map f :=
    { f := ↾f.hom
      h := by
        ext x
        have hfun := f.hom.map_fun .idem ![x]
        have hx : (⇑f.hom ∘ ![x]) = ![f.hom x] := funext fun i ↦ by fin_cases i; rfl
        rw [hx] at hfun
        exact hfun.symm }

private def idSemialgebraToEmptySemiModelCat :
    (Monad.id (Type w)).Semialgebra ⥤
      ModelCat.{0, 0, w} emptyVariety.semialgebraVariety where
  obj X :=
    @ModelCat.of Language.empty.withIdempotentUnary emptyVariety.semialgebraVariety X.A
      (emptyIdemStructureOfOp X.a) <| by
      rw [@semialgebraVariety_models_iff _ emptyVariety X.A (emptyIdemStructureOfOp X.a)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x
        exact congrArg (fun φ : X.A ⟶ X.A ↦ φ x) X.assoc.symm
      · intro _ op; exact Empty.elim op
      · intro _ op; exact Empty.elim op
      · intro _ he; exact False.elim he
  map {X Y} f :=
    { hom :=
        @Hom.mk Language.empty.withIdempotentUnary X.A Y.A
          (emptyIdemStructureOfOp X.a) (emptyIdemStructureOfOp Y.a)
          f.f
          (by
            intro n op v
            cases op with
            | of g => exact Empty.elim g
            | idem =>
              exact (congrArg (fun φ : X.A ⟶ Y.A ↦ φ (v 0)) f.h).symm)
          (fun {_} r _ ↦ Empty.elim r) }

/-- Unconditional verification of `SemialgebraPresentationConjecture` for `emptyVariety` presenting
`Monad.id (Type w)`: `emptyVariety.semialgebraVariety` concretely presents
`(Monad.id (Type w)).Semialgebra`. -/
theorem semialgebraVariety_emptyVariety_presentsSemialgebra_id :
    PresentsSemialgebra.{0, 0, w} emptyVariety.semialgebraVariety (Monad.id (Type w)) := by
  refine ⟨emptySemiModelCatToIdSemialgebra, idSemialgebraToEmptySemiModelCat, ?_, ?_, rfl⟩
  · have hobj : ∀ A : ModelCat.{0, 0, w} emptyVariety.semialgebraVariety,
        idSemialgebraToEmptySemiModelCat.obj (emptySemiModelCatToIdSemialgebra.obj A) = A := by
      intro A
      have hstr := emptyIdemStructure_eq A.str
      cases A with | mk carrier models =>
      rename_i str
      dsimp only [idSemialgebraToEmptySemiModelCat, emptySemiModelCatToIdSemialgebra] at hstr ⊢
      rw [ModelCat.of_def, Quasivariety.ModelCat.of_def]
      congr 1
      exact proof_irrel_heq _ _
    refine CategoryTheory.Functor.ext hobj fun A B f ↦ ?_
    ext x
    change f.hom x = (eqToHom (hobj B).symm).hom (f.hom ((eqToHom (hobj A)).hom x))
    rw [modelCat_eqToHom_hom, modelCat_eqToHom_hom]
    rfl
  · have hobj : ∀ X : (Monad.id (Type w)).Semialgebra,
        emptySemiModelCatToIdSemialgebra.obj (idSemialgebraToEmptySemiModelCat.obj X) = X := by
      intro X
      cases X
      rfl
    refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
    apply Monad.Semialgebra.hom_ext
    ext x
    change f.f x = (eqToHom (hobj Y).symm).f (f.f ((eqToHom (hobj X)).f x))
    rw [semialgebra_eqToHom_f, semialgebra_eqToHom_f]
    rfl

end Variety

end EmptyBaseCase

end FirstOrder.Language
