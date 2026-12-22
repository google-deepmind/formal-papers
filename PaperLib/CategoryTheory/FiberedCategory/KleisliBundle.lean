/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FiberedCategory.IndexedBundle
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.Control.Monad.Writer
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Co-Kleisli and Bi-Kleisli Indexed Bundle Categories

This module develops deterministic co-Kleisli and monadic bi-Kleisli contravariant indexed
categories over `Type u`, their canonical identity sections, tensorial strengths and Kock
commutative monads (`CategoryTheory.CommMonad`) on `Type u`, equivalences with `CommApplicative`,
`CategoryTheory.Cokleisli`, and `CategoryTheory.Kleisli`, and concrete commutative monad instances
for `Id`, powersets (`Set`, `SetM`), discrete probability mass functions (`PMF`), and
additive-monoid writer transformers (`CategoryTheory.AddWriterT`, `CategoryTheory.AddWriter`, and
`AddWriterT R PMF`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `CategoryTheory.CommMonad`: Kock commutative monad mixin on `LawfulMonad M` via Kleisli bind
  interchange.
- `CategoryTheory.AddWriterT`, `CategoryTheory.AddWriter`: additive-monoid writer monad
  transformer and pure additive writer monad via `Multiplicative R`.
- `CategoryTheory.typesProdComonad`, `CategoryTheory.typesProdComonadReindex`,
  `CategoryTheory.coKleisliIndexedCat`: cartesian context comonad $X \mapsto C \times X$,
  co-Kleisli reindexing, and contravariant indexed category
  $\mathrm{co\text{-}Kl} : (\mathrm{Type}\;u)^{\mathrm{op}} \to \mathbf{Cat}$.
- `CategoryTheory.coKleisliIdSection`, `CategoryTheory.coKleisliIdSectionFunctor`: canonical
  dependent identity section and strict section functor for `coKleisliIndexedCat`.
- `CategoryTheory.monadStrength`, `CategoryTheory.monadCostrength`,
  `CategoryTheory.monadStrengthNatTrans`: right tensorial strength, left tensorial costrength,
  and naturality transformation $X \times M(-) \Rightarrow M(X \times -)$ on `Type u`.
- `CategoryTheory.BiKleisliObj`, `CategoryTheory.BiKleisliObj.instCategory`,
  `CategoryTheory.BiKleisliObj.toKleisliReaderT`,
  `CategoryTheory.BiKleisliObj.fromKleisliReaderT`,
  `CategoryTheory.BiKleisliObj.equivKleisliReaderT`, `CategoryTheory.BiKleisliObj.reindex`:
  bi-Kleisli fiber categories, currying equivalence with `Kleisli (ofTypeMonad (ReaderT C M))`,
  and reindexing functors.
- `CategoryTheory.biKleisliIndexedCat`, `CategoryTheory.biKleisliSection`,
  `CategoryTheory.biKleisliSectionFunctor`, `CategoryTheory.coKleisliIsoBiKleisliId`: monadic
  bi-Kleisli indexed category, canonical identity section, and natural isomorphism
  $\mathrm{co\text{-}Kl} \cong \mathrm{bi\text{-}Kl}_{\mathrm{Id}}$.

## Main results

- `CategoryTheory.commMonad_iff`, `CategoryTheory.CommMonad.toCommApplicative`,
  `CategoryTheory.commMonad_of_commApplicative`, `CategoryTheory.commMonad_iff_commApplicative`:
  characterizations equating `CommMonad` on `Type u` with `CommApplicative`.
- `CategoryTheory.monadStrength_pure`, `CategoryTheory.monadStrength_unit`,
  `CategoryTheory.monadStrength_assoc`, `CategoryTheory.double_monadStrength_eq`: unit,
  associativity, and Kock double-strength coincidence for tensorial strength.
- `CategoryTheory.instIsSectionCoKleisliIdSectionFunctor`,
  `CategoryTheory.instIsSectionBiKleisliSectionFunctor`: strict section properties of the
  co-Kleisli and bi-Kleisli identity sections.
- `CategoryTheory.CommMonad.instId`, `CategoryTheory.commMonad_set`,
  `CategoryTheory.CommMonad.instSetM`, `CategoryTheory.CommMonad.instPMF`,
  `CategoryTheory.CommMonad.instWriterT`, `CategoryTheory.lawfulMonad_addWriterT`,
  `CategoryTheory.commMonad_addWriterT`, `CategoryTheory.lawfulMonad_addWriter`,
  `CategoryTheory.commMonad_addWriter`, `CategoryTheory.lawfulMonad_addWriterTPMF`,
  `CategoryTheory.commMonad_addWriterTPMF`: lawful and commutative monad instances for `Id`,
  `Set`, `SetM`, `PMF`, `WriterT ω M`, `AddWriterT`, `AddWriter`, and `AddWriterT R PMF`.
- `CategoryTheory.exists_nontrivial_commMonad`,
  `CategoryTheory.exists_nontrivial_lawfulMonad_not_commMonad`,
  `CategoryTheory.exists_nontrivial_not_lawfulMonad`: nontrivial separation witnesses on `ℕ`.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*,
  Encyclopedia of Mathematics, vol. 51, Cambridge University Press, 1994, Ch. 4 and Ch. 8,
  ISBN 0-521-44179-X, doi:10.1017/cbo9780511525865.
* K. Cho and B. Jacobs, "Disintegration and Bayesian inversion via string diagrams",
  *Math. Structures Comput. Sci.* **29** (2019), no. 7, 938–971,
  doi:10.1017/S0960129518000488.
* A. Kock, "Monads on symmetric monoidal closed categories", *Arch. Math. (Basel)* **21** (1970),
  1–10, doi:10.1007/bf01220868.
* A. Kock, "Strong functors and monoidal monads", *Arch. Math. (Basel)* **23** (1972),
  113–120, doi:10.1007/bf01304852.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics, vol. 5, Springer-Verlag, New York, 1998, Ch. VI, ISBN 978-0-387-98403-2,
  doi:10.1007/978-1-4757-4721-8, MR1712872.
* Daniel Romero Schellhorn, Till Mossakowski, Björn Gehrke, *NeSyCat Torch: A Differentiable
  Tensor Implementation of Categorical Semantics for Neurosymbolic Learning*, arXiv:2606.19279
  (2026) (source licensed under CC BY 4.0).

## Tags

co-Kleisli category, bi-Kleisli category, indexed category, commutative monad, tensorial strength,
writer monad transformer
-/

public section

section CommutativeMonads

namespace CategoryTheory

universe u v

/-- Mixin typeclass expressing that a monad `M : Type u → Type v` is a Kock commutative monad: a
`LawfulMonad` whose Kleisli extensions commute in independent arguments. -/
class CommMonad (M : Type u → Type v) [_root_.Monad M] : Prop extends LawfulMonad M where
  /-- Fubini-style interchange of independent `bind` operations. -/
  bind_comm : ∀ {α β γ : Type u} (ma : M α) (mb : M β) (k : α → β → M γ),
    (ma >>= fun a ↦ mb >>= fun b ↦ k a b) = (mb >>= fun b ↦ ma >>= fun a ↦ k a b)

/-- Explicit characterization of `CommMonad`. -/
@[grind =]
lemma commMonad_iff (M : Type u → Type v) [_root_.Monad M] :
    CommMonad M ↔ LawfulMonad M ∧
      ∀ {α β γ : Type u} (ma : M α) (mb : M β) (k : α → β → M γ),
        (ma >>= fun a ↦ mb >>= fun b ↦ k a b) = (mb >>= fun b ↦ ma >>= fun a ↦ k a b) :=
  ⟨fun h ↦ ⟨h.toLawfulMonad, h.bind_comm⟩, fun ⟨_, hc⟩ ↦ { bind_comm := hc }⟩

namespace CommMonad

/-- Every commutative monad is a commutative applicative functor (lower priority avoids diamonds
with Mathlib `CommApplicative` instances such as `Id` and `Set`). -/
instance (priority := 100) toCommApplicative {M : Type u → Type v} [_root_.Monad M]
    [CommMonad M] : CommApplicative M where
  commutative_prod ma mb := by
    simp only [map_eq_pure_bind, seq_eq_bind_map, bind_assoc, pure_bind]
    exact CommMonad.bind_comm ma mb (fun a b ↦ pure (a, b))

end CommMonad

/-- Every lawful monad on `Type u` whose underlying applicative structure is commutative satisfies
`CommMonad`. -/
theorem commMonad_of_commApplicative {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M]
    [CommApplicative M] : CommMonad M where
  bind_comm ma mb k := by
    have h := CommApplicative.commutative_prod ma mb
    simp only [map_eq_pure_bind, seq_eq_bind_map, bind_assoc, pure_bind] at h
    have h2 := congrArg (fun p : M (_ × _) ↦ p >>= fun ab ↦ k ab.1 ab.2) h
    simpa only [bind_assoc, pure_bind] using h2

/-- For a `LawfulMonad` on `Type u`, Kock monad commutativity (`CommMonad`) is equivalent to
applicative commutativity (`CommApplicative`). -/
theorem commMonad_iff_commApplicative {M : Type u → Type u} [_root_.Monad M] [LawfulMonad M] :
    CommMonad M ↔ CommApplicative M :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ commMonad_of_commApplicative⟩

namespace CommMonad

/-- The identity monad `Id` is a commutative monad. -/
instance instId : CommMonad Id.{u} where
  bind_comm _ _ _ := rfl

end CommMonad

attribute [local instance] Set.monad in
/-- Under `Set.monad`, the powerset functor `Set` on `Type u` is a commutative monad. -/
theorem commMonad_set : CommMonad Set.{u} :=
  commMonad_of_commApplicative

namespace CommMonad

/-- The powerset monad `SetM` on `Type u` is a commutative monad. -/
instance instSetM : CommMonad SetM.{u} :=
  have : CommApplicative SetM.{u} := Set.instCommApplicative
  commMonad_of_commApplicative

/-- The discrete probability mass function monad `PMF` on `Type u` is a commutative monad. -/
instance instPMF : CommMonad PMF.{u} where
  bind_comm mx my k := PMF.bind_comm mx my k

/-- For any commutative monoid `ω` and commutative monad `M`, the writer monad transformer
`WriterT ω M` is a commutative monad. -/
instance instWriterT {M : Type u → Type v} [_root_.Monad M] [CommMonad M] {ω : Type u}
    [CommMonoid ω] : CommMonad (WriterT ω M) where
  bind_comm mx my k := by
    ext
    simp only [WriterT.run_bind, map_eq_pure_bind, bind_assoc, pure_bind]
    rw [CommMonad.bind_comm mx.run my.run]
    refine congrArg (Bind.bind my.run) (funext fun ⟨b, wb⟩ ↦ ?_)
    refine congrArg (Bind.bind mx.run) (funext fun ⟨a, wa⟩ ↦ ?_)
    refine congrArg (Bind.bind (k a b).run) (funext fun ⟨c, wc⟩ ↦ ?_)
    rw [← mul_assoc, ← mul_assoc, mul_comm wa wb]

end CommMonad

/-- Additive-monoid writer monad transformer $X \mapsto M(X \times \mathrm{Multiplicative}\;R)$,
realized via `WriterT (Multiplicative R) M`. -/
abbrev AddWriterT (R : Type u) (M : Type u → Type v) : Type u → Type v :=
  WriterT (Multiplicative R) M

/-- Pure additive-monoid writer (reward-transformer) monad
$X \mapsto X \times \mathrm{Multiplicative}\;R$, realized via `Writer (Multiplicative R)`. -/
abbrev AddWriter (R : Type u) : Type u → Type u :=
  Writer (Multiplicative R)

/-- For any additive monoid `R` and lawful monad `M`, `AddWriterT R M` is a lawful monad. -/
theorem lawfulMonad_addWriterT (R : Type u) [AddMonoid R] (M : Type u → Type v) [_root_.Monad M]
    [LawfulMonad M] : LawfulMonad (AddWriterT R M) :=
  inferInstance

/-- For any commutative additive monoid `R` and commutative monad `M`, `AddWriterT R M` is a
commutative monad. -/
theorem commMonad_addWriterT (R : Type u) [AddCommMonoid R] (M : Type u → Type v) [_root_.Monad M]
    [CommMonad M] : CommMonad (AddWriterT R M) :=
  inferInstance

/-- For any additive monoid `R`, the additive writer monad `AddWriter R` is a lawful monad. -/
theorem lawfulMonad_addWriter (R : Type u) [AddMonoid R] : LawfulMonad (AddWriter R) :=
  inferInstance

/-- For any commutative additive monoid `R`, the additive writer monad `AddWriter R` is a
commutative monad. -/
theorem commMonad_addWriter (R : Type u) [AddCommMonoid R] : CommMonad (AddWriter R) :=
  inferInstance

/-- For any additive monoid `R`, the stochastic reward-distribution monad `AddWriterT R PMF` is a
lawful monad. -/
theorem lawfulMonad_addWriterTPMF (R : Type u) [AddMonoid R] : LawfulMonad (AddWriterT R PMF) :=
  inferInstance

/-- For any commutative additive monoid `R`, the stochastic reward-distribution monad
`AddWriterT R PMF` is a commutative monad. -/
theorem commMonad_addWriterTPMF (R : Type u) [AddCommMonoid R] : CommMonad (AddWriterT R PMF) :=
  inferInstance

/-- There exists a monad on `Type` with nontrivial carrier on `ℕ` satisfying `CommMonad`. -/
lemma exists_nontrivial_commMonad :
    ∃ (M : Type → Type) (_ : _root_.Monad M) (_ : Nontrivial (M ℕ)), CommMonad M := by
  refine ⟨SetM, inferInstance, ⟨(∅ : Set ℕ), (Set.univ : Set ℕ), fun h ↦ ?_⟩, inferInstance⟩
  have h0 := Set.ext_iff.mp h 0
  simp at h0

/-- There exists a lawful monad on `Type` with nontrivial carrier on `ℕ` failing `CommMonad`. -/
lemma exists_nontrivial_lawfulMonad_not_commMonad :
    ∃ (M : Type → Type) (_ : _root_.Monad M) (_ : Nontrivial (M ℕ)) (_ : LawfulMonad M),
      ¬ CommMonad M := by
  let mx : Writer (Function.End ℕ) ℕ := WriterT.mk (M := Id) (0, (fun _ ↦ 0 : Function.End ℕ))
  let my : Writer (Function.End ℕ) ℕ := WriterT.mk (M := Id) (0, (Nat.succ : Function.End ℕ))
  let k : ℕ → ℕ → Writer (Function.End ℕ) ℕ :=
    fun _ _ ↦ WriterT.mk (M := Id) (0, (1 : Function.End ℕ))
  refine ⟨Writer (Function.End ℕ), inferInstance,
    ⟨WriterT.mk (M := Id) (0, 1), WriterT.mk (M := Id) (1, 1), fun h ↦ ?_⟩,
    inferInstance, fun hComm ↦ ?_⟩
  · cases congrArg (fun x : Writer (Function.End ℕ) ℕ ↦ x.run.1) h
  · have hEq := @CommMonad.bind_comm (Writer (Function.End ℕ)) _ hComm ℕ ℕ ℕ mx my k
    have hEval : (WriterT.run (mx >>= fun a ↦ my >>= fun b ↦ k a b)).2 0 =
        (WriterT.run (my >>= fun b ↦ mx >>= fun a ↦ k a b)).2 0 :=
      congrFun (congrArg (fun x : Writer (Function.End ℕ) ℕ ↦ (x.run.2 : ℕ → ℕ)) hEq) 0
    have hL : (WriterT.run (mx >>= fun a ↦ my >>= fun b ↦ k a b)).2 0 = 0 := rfl
    have hR : (WriterT.run (my >>= fun b ↦ mx >>= fun a ↦ k a b)).2 0 = 1 := rfl
    rw [hL, hR] at hEval
    cases hEval

private structure ResetTag (X : Type) where
  val : X
  tag : ℕ

private instance instMonadResetTag : _root_.Monad ResetTag where
  pure x := ⟨x, 1⟩
  bind p k := ⟨(k p.val).val, 0⟩

/-- There exists a `Monad` instance on `Type` with nontrivial carrier on `ℕ` failing
`LawfulMonad`. -/
lemma exists_nontrivial_not_lawfulMonad :
    ∃ (M : Type → Type) (_ : _root_.Monad M) (_ : Nontrivial (M ℕ)), ¬ LawfulMonad M := by
  refine ⟨ResetTag, inferInstance, ⟨⟨0, 1⟩, ⟨1, 1⟩, fun h ↦ by cases h⟩, fun hL ↦ ?_⟩
  have : LawfulMonad ResetTag := hL
  cases bind_pure (⟨0, 1⟩ : ResetTag ℕ)

end CategoryTheory

end CommutativeMonads

section CoKleisliAndTensorialStrength

namespace CategoryTheory

open Opposite

universe u

/-- Explicit cartesian context comonad $X \mapsto C \times X$ on `Type u`, with counit
$\varepsilon_X(c, x) = x$ and comultiplication $\delta_X(c, x) = (c, (c, x))$. -/
@[expose, simps]
def typesProdComonad (C : Type u) : Comonad (Type u) where
  obj X := C × X
  map f := ↾fun p ↦ (p.1, f p.2)
  ε := { app := fun _ ↦ ↾fun p ↦ p.2 }
  δ := { app := fun _ ↦ ↾fun p ↦ (p.1, p) }

/-- Explicit unfolding of `typesProdComonad`. -/
lemma typesProdComonad_def (C : Type u) : typesProdComonad C =
    { obj := fun X ↦ C × X, map := fun f ↦ ↾fun p ↦ (p.1, f p.2),
      ε := { app := fun _ ↦ ↾fun p ↦ p.2 }, δ := { app := fun _ ↦ ↾fun p ↦ (p.1, p) } } := rfl

/-- Reindexing functor $f^* : \mathrm{Cokleisli}(C' \times -) \to \mathrm{Cokleisli}(C \times -)$
along a base map $f : C \to C'$ in `Type u`, precomposing on the context component. -/
@[expose, simps]
def typesProdComonadReindex {C C' : Type u} (f : C ⟶ C') :
    Cokleisli (typesProdComonad C') ⥤ Cokleisli (typesProdComonad C) where
  obj A := .mk _ A.of
  map φ := .mk <| ↾fun p ↦ φ.of (f p.1, p.2)

/-- Explicit unfolding of `typesProdComonadReindex`. -/
lemma typesProdComonadReindex_def {C C' : Type u} (f : C ⟶ C') : typesProdComonadReindex f =
    { obj := fun A ↦ .mk _ A.of, map := fun φ ↦ .mk <| ↾fun p ↦ φ.of (f p.1, p.2) } := rfl

/-- Canonical co-Kleisli contravariant indexed category
$\mathrm{co\text{-}Kl} : (\mathrm{Type}\;u)^{\mathrm{op}} \to \mathbf{Cat}$ sending $C$ to
`Cokleisli (typesProdComonad C)`. -/
@[expose, simps]
def coKleisliIndexedCat : (Type u)ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj C := Cat.of (Cokleisli (typesProdComonad (unop C)))
  map f := (typesProdComonadReindex f.unop).toCatHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Explicit unfolding of `coKleisliIndexedCat`. -/
lemma coKleisliIndexedCat_def : coKleisliIndexedCat.{u} =
    { obj := fun C ↦ Cat.of (Cokleisli (typesProdComonad (unop C))),
      map := fun f ↦ (typesProdComonadReindex f.unop).toCatHom,
      map_id := fun _ ↦ by ext; rfl, map_comp := fun _ _ ↦ by ext; rfl } := rfl

/-- Canonical dependent identity section $S_{\mathrm{id}}(C) = C$,
$S_{\mathrm{id}}(f)_\sharp(c, c_0) = f(c_0)$ of `coKleisliIndexedCat`. -/
@[expose, simps]
def coKleisliIdSection : IndexedBundle.DepSection coKleisliIndexedCat.{u} where
  obj C := .mk _ C
  map f := .mk <| ↾fun p ↦ f p.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Explicit unfolding of `coKleisliIdSection`. -/
lemma coKleisliIdSection_def : coKleisliIdSection.{u} =
    { obj := fun C ↦ .mk _ C, map := fun f ↦ .mk <| ↾fun p ↦ f p.2,
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } := rfl

/-- Canonical strict section functor $S_{\mathrm{id}} : \mathrm{Type}\;u \to
\int \mathrm{co\text{-}Kl}$. -/
@[expose, simps!]
def coKleisliIdSectionFunctor : Type u ⥤ IndexedBundle coKleisliIndexedCat.{u} :=
  coKleisliIdSection.toFunctor

/-- Explicit unfolding of `coKleisliIdSectionFunctor`. -/
lemma coKleisliIdSectionFunctor_def :
    coKleisliIdSectionFunctor.{u} = coKleisliIdSection.toFunctor :=
  rfl

/-- `coKleisliIdSectionFunctor` is a strict section of
`IndexedBundle.forget coKleisliIndexedCat`. -/
instance instIsSectionCoKleisliIdSectionFunctor :
    IndexedBundle.IsSection coKleisliIdSectionFunctor.{u} where
  comp_forget := rfl

/-- Canonical right tensorial strength $\sigma_{X,Y} : X \times M Y \to M(X \times Y)$ of a monad
`M` on `Type u`, defined by
$\sigma_{X,Y}(x, m) = (m \mathbin{\gg=} \lambda y.\,\mathrm{pure}(x, y))$. -/
@[expose]
def monadStrength (M : Type u → Type u) [_root_.Monad M] {X Y : Type u} (p : X × M Y) :
    M (X × Y) :=
  p.2 >>= fun y ↦ pure (p.1, y)

/-- Evaluation formula for `monadStrength M` on a pair `p : X × M Y`. -/
@[simp, grind =]
lemma monadStrength_apply (M : Type u → Type u) [_root_.Monad M] {X Y : Type u} (p : X × M Y) :
    monadStrength M p = (p.2 >>= fun y ↦ pure (p.1, y)) :=
  rfl

/-- Explicit unfolding of `monadStrength`. -/
lemma monadStrength_def (M : Type u → Type u) [_root_.Monad M] {X Y : Type u} :
    monadStrength M (X := X) (Y := Y) = fun p ↦ p.2 >>= fun y ↦ pure (p.1, y) :=
  rfl

/-- Dual left tensorial costrength $\sigma'_{X,Y} : M X \times Y \to M(X \times Y)$ of a monad `M`
on `Type u`, defined by
$\sigma'_{X,Y}(m, y) = (m \mathbin{\gg=} \lambda x.\,\mathrm{pure}(x, y))$. -/
@[expose]
def monadCostrength (M : Type u → Type u) [_root_.Monad M] {X Y : Type u} (p : M X × Y) :
    M (X × Y) :=
  p.1 >>= fun x ↦ pure (x, p.2)

/-- Evaluation formula for `monadCostrength M` on a pair `p : M X × Y`. -/
@[simp, grind =]
lemma monadCostrength_apply (M : Type u → Type u) [_root_.Monad M] {X Y : Type u} (p : M X × Y) :
    monadCostrength M p = (p.1 >>= fun x ↦ pure (x, p.2)) :=
  rfl

/-- Explicit unfolding of `monadCostrength`. -/
lemma monadCostrength_def (M : Type u → Type u) [_root_.Monad M] {X Y : Type u} :
    monadCostrength M (X := X) (Y := Y) = fun p ↦ p.1 >>= fun x ↦ pure (x, p.2) :=
  rfl

/-- Naturality of `monadStrength` in the second variable packaged as a natural transformation
$X \times M(-) \Rightarrow M(X \times -)$ on `Type u`. -/
@[expose, simps]
def monadStrengthNatTrans (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (X : Type u) :
    ofTypeFunctor M ⋙ (typesProdComonad X).toFunctor ⟶
      (typesProdComonad X).toFunctor ⋙ ofTypeFunctor M where
  app Y := ↾(monadStrength M (X := X) (Y := Y))
  naturality {Y₁ Y₂} g := by
    ext ⟨x, (my : M Y₁)⟩
    change monadStrength M (x, g.hom <$> my) =
      (fun q : X × Y₁ ↦ (q.1, g.hom q.2)) <$> monadStrength M (x, my)
    simp only [monadStrength_apply, map_eq_pure_bind, bind_assoc, pure_bind]

/-- Explicit unfolding of `monadStrengthNatTrans`. -/
lemma monadStrengthNatTrans_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    (X : Type u) :
    monadStrengthNatTrans M X =
      { app := fun Y ↦ ↾(monadStrength M (X := X) (Y := Y))
        naturality := (monadStrengthNatTrans M X).naturality } :=
  rfl

/-- Compatibility of `monadStrength` with the monadic unit `pure`. -/
@[grind =]
theorem monadStrength_pure (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] {X Y : Type u}
    (x : X) (y : Y) :
    monadStrength M (x, (pure y : M Y)) = pure (x, y) :=
  pure_bind y (fun y' ↦ pure (x, y'))

/-- Left-unit coherence $((\mathrm{snd}) \mathbin{<\$>} \sigma_{\mathrm{PUnit}, Y}(*, m)) = m$ of
`monadStrength` for a lawful monad. -/
@[grind =]
theorem monadStrength_unit (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] {Y : Type u}
    (u : PUnit.{u + 1}) (my : M Y) :
    _root_.Prod.snd <$> monadStrength M (u, my) = my := by
  simp only [monadStrength_apply, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]

/-- Tensorial strength associativity law
$\sigma_{X, Y \times Z}(x, \sigma_{Y,Z}(y, m_Z)) =
\alpha \mathbin{<\$>} \sigma_{X \times Y, Z}((x, y), m_Z)$
for a lawful monad on `Type u`. -/
theorem monadStrength_assoc (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    {X Y Z : Type u} (x : X) (y : Y) (mz : M Z) :
    monadStrength M (x, monadStrength M (y, mz)) =
      (fun p : (X × Y) × Z ↦ (p.1.1, (p.1.2, p.2))) <$> monadStrength M ((x, y), mz) := by
  simp only [monadStrength_apply, map_eq_pure_bind, bind_assoc, pure_bind]

/-- Coincidence of the two canonical double strengths
$\mathrm{joinM}(\sigma \mathbin{<\$>} \sigma'(m_X, m_Y)) =
\mathrm{joinM}(\sigma' \mathbin{<\$>} \sigma(m_X, m_Y))$
for a commutative monad `M` on `Type u`. -/
theorem double_monadStrength_eq (M : Type u → Type u) [_root_.Monad M] [CommMonad M]
    {X Y : Type u} (mx : M X) (my : M Y) :
    joinM (monadStrength M <$> monadCostrength M (mx, my)) =
      joinM (monadCostrength M <$> monadStrength M (mx, my)) := by
  simp only [joinM, monadStrength_apply, monadCostrength_apply, map_eq_pure_bind, bind_assoc,
    pure_bind, id_eq]
  exact CommMonad.bind_comm mx my (fun x y ↦ pure (x, y))

end CategoryTheory

end CoKleisliAndTensorialStrength

section BiKleisliIndexedCategory

namespace CategoryTheory

open Opposite

universe u

/-- Wrapped object of the bi-Kleisli fiber category $\mathrm{bi\text{-}Kl}_M(C)$ over context
$C : \mathrm{Type}\;u$ for an effect constructor $M : \mathrm{Type}\;u \to \mathrm{Type}\;u$. -/
@[ext]
structure BiKleisliObj (M : Type u → Type u) (C : Type u) where
  /-- Constructor wrapping a fiber type over context `C`. -/
  mk ::
  /-- The underlying fiber type $A$. -/
  val : Type u

namespace BiKleisliObj

/-- Category structure on `BiKleisliObj M C` for a lawful monad `M`, with morphisms $A \to B$
given by context-dependent Kleisli arrows $C \times A \to M B$ and composition
$(f \gg g)(c, a) = (f(c, a) \mathbin{\gg=} \lambda b.\, g(c, b))$. -/
@[simps id comp]
instance instCategory (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (C : Type u) :
    Category.{u} (BiKleisliObj M C) where
  Hom A B := C × A.val → M B.val
  id _ p := pure p.2
  comp f g p := f p >>= fun b ↦ g (p.1, b)
  id_comp f := by funext p; exact pure_bind p.2 (fun b ↦ f (p.1, b))
  comp_id f := by funext p; exact bind_pure (f p)
  assoc f g k := by funext p; exact bind_assoc (f p) (fun b ↦ g (p.1, b)) (fun d ↦ k (p.1, d))

/-- Forward currying functor from `BiKleisliObj M C` to `Kleisli (ofTypeMonad (ReaderT C M))`. -/
@[expose, simps]
def toKleisliReaderT (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (C : Type u) :
    BiKleisliObj M C ⥤ Kleisli (ofTypeMonad (ReaderT C M)) where
  obj A := .mk _ A.val
  map f := .mk <| ↾fun a c ↦ f (c, a)
  map_id _ := rfl
  map_comp f g := by
    ext a
    funext c
    change (f (c, a) >>= fun b ↦ g (c, b)) =
      (ReaderT.run (joinM ((fun x c' ↦ g (c', x)) <$> ReaderT.mk (fun c' ↦ f (c', a))))) c
    simp only [joinM, id_eq, map_eq_pure_bind, ReaderT.run_bind, bind_assoc, pure_bind]
    rfl

/-- Explicit unfolding of `toKleisliReaderT`. -/
lemma toKleisliReaderT_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (C : Type u) :
    toKleisliReaderT M C =
      { obj := fun A ↦ .mk _ A.val
        map := fun f ↦ .mk <| ↾fun a c ↦ f (c, a)
        map_id := fun _ ↦ rfl
        map_comp := (toKleisliReaderT M C).map_comp } :=
  rfl

/-- Inverse uncurrying functor from `Kleisli (ofTypeMonad (ReaderT C M))` to `BiKleisliObj M C`. -/
@[expose, simps]
def fromKleisliReaderT (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M]
    (C : Type u) : Kleisli (ofTypeMonad (ReaderT C M)) ⥤ BiKleisliObj M C where
  obj A := ⟨A.of⟩
  map f p := f.of p.2 p.1
  map_id _ := rfl
  map_comp f g := by
    funext p
    change (ReaderT.run (joinM ((fun x ↦ ReaderT.mk (g.of x)) <$>
      ReaderT.mk (f.of p.2)))) p.1 = (f.of p.2 p.1 >>= fun b ↦ g.of b p.1)
    simp only [joinM, id_eq, map_eq_pure_bind, ReaderT.run_bind, bind_assoc, pure_bind]
    rfl

/-- Explicit unfolding of `fromKleisliReaderT`. -/
lemma fromKleisliReaderT_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (C : Type u) :
    fromKleisliReaderT M C =
      { obj := fun A ↦ ⟨A.of⟩
        map := fun f p ↦ f.of p.2 p.1
        map_id := fun _ ↦ rfl
        map_comp := (fromKleisliReaderT M C).map_comp } :=
  rfl

/-- Canonical equivalence of categories identifying the bi-Kleisli fiber category
`BiKleisliObj M C` with Mathlib's `Kleisli (ofTypeMonad (ReaderT C M))` via currying. -/
@[expose, simps]
def equivKleisliReaderT (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (C : Type u) :
    BiKleisliObj M C ≌ Kleisli (ofTypeMonad (ReaderT C M)) where
  functor := toKleisliReaderT M C
  inverse := fromKleisliReaderT M C
  unitIso := Iso.refl (𝟭 (BiKleisliObj M C))
  counitIso := Iso.refl (fromKleisliReaderT M C ⋙ toKleisliReaderT M C)
  functor_unitIso_comp _ := Category.comp_id _

/-- Explicit unfolding of `equivKleisliReaderT`. -/
lemma equivKleisliReaderT_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] (C : Type u) :
    equivKleisliReaderT M C =
      { functor := toKleisliReaderT M C
        inverse := fromKleisliReaderT M C
        unitIso := Iso.refl (𝟭 (BiKleisliObj M C))
        counitIso := Iso.refl (fromKleisliReaderT M C ⋙ toKleisliReaderT M C)
        functor_unitIso_comp := fun _ ↦ Category.comp_id _ } :=
  rfl

/-- Reindexing functor $f^* : \mathrm{bi\text{-}Kl}_M(C') \to \mathrm{bi\text{-}Kl}_M(C)$ along a
base morphism $f : C \to C'$ in `Type u`. -/
@[expose, simps]
def reindex (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] {C C' : Type u} (f : C ⟶ C') :
    BiKleisliObj M C' ⥤ BiKleisliObj M C where
  obj A := ⟨A.val⟩
  map φ p := φ (f p.1, p.2)

/-- Explicit unfolding of `BiKleisliObj.reindex`. -/
lemma reindex_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] {C C' : Type u}
    (f : C ⟶ C') :
    reindex M f = { obj := fun A ↦ ⟨A.val⟩, map := fun φ p ↦ φ (f p.1, p.2) } :=
  rfl

end BiKleisliObj

/-- Bi-Kleisli contravariant indexed category
$\mathrm{bi\text{-}Kl}_M : (\mathrm{Type}\;u)^{\mathrm{op}} \to \mathbf{Cat}$ associated to a
lawful monad `M` on `Type u`. -/
@[expose, simps]
def biKleisliIndexedCat (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    (Type u)ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj C := Cat.of (BiKleisliObj M (unop C))
  map f := (BiKleisliObj.reindex M f.unop).toCatHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Explicit unfolding of `biKleisliIndexedCat`. -/
lemma biKleisliIndexedCat_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    biKleisliIndexedCat M =
      { obj := fun C ↦ Cat.of (BiKleisliObj M (unop C)),
        map := fun f ↦ (BiKleisliObj.reindex M f.unop).toCatHom,
        map_id := fun _ ↦ by ext; rfl, map_comp := fun _ _ ↦ by ext; rfl } := rfl

/-- Canonical monadic identity dependent section $S_M(C) = C$,
$S_M(f)_\sharp(c, c_0) = \mathrm{pure}(f(c_0))$ of `biKleisliIndexedCat M`. -/
@[expose, simps]
def biKleisliSection (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    IndexedBundle.DepSection (biKleisliIndexedCat M) where
  obj C := ⟨C⟩
  map f p := pure (f p.2)
  map_id _ := rfl
  map_comp {C₁ C₂ C₃} f g := by
    have hId : ∀ (hEq :
        ((biKleisliIndexedCat M).map f.op).toFunctor.obj
          (((biKleisliIndexedCat M).map g.op).toFunctor.obj ⟨C₃⟩) =
        ((biKleisliIndexedCat M).map (f ≫ g).op).toFunctor.obj ⟨C₃⟩),
        eqToHom hEq = 𝟙 _ := fun _ ↦ rfl
    rw [hId]
    change (fun p : C₁ × C₁ ↦ pure ((f ≫ g) p.2)) =
      ((fun p : C₁ × C₁ ↦ pure (f p.2)) : (⟨C₁⟩ : BiKleisliObj M C₁) ⟶ ⟨C₂⟩) ≫
        (((fun p : C₁ × C₂ ↦ pure (g p.2)) : (⟨C₂⟩ : BiKleisliObj M C₁) ⟶ ⟨C₃⟩) ≫
          𝟙 (⟨C₃⟩ : BiKleisliObj M C₁))
    rw [Category.comp_id]
    funext p
    exact (pure_bind (f p.2) (fun b ↦ pure (g b))).symm

/-- Explicit unfolding of `biKleisliSection`. -/
lemma biKleisliSection_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    biKleisliSection M =
      { obj := fun C ↦ ⟨C⟩
        map := fun f p ↦ pure (f p.2)
        map_id := fun _ ↦ rfl
        map_comp := (biKleisliSection M).map_comp } :=
  rfl

/-- Canonical strict section functor $S_M : \mathrm{Type}\;u \to \int \mathrm{bi\text{-}Kl}_M$ for
a lawful monad `M`. -/
@[expose, simps!]
def biKleisliSectionFunctor (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    Type u ⥤ IndexedBundle (biKleisliIndexedCat M) :=
  (biKleisliSection M).toFunctor

/-- Explicit unfolding of `biKleisliSectionFunctor`. -/
lemma biKleisliSectionFunctor_def (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    biKleisliSectionFunctor M = (biKleisliSection M).toFunctor :=
  rfl

/-- For every lawful monad `M`, `biKleisliSectionFunctor M` is a strict section of
`IndexedBundle.forget (biKleisliIndexedCat M)`. -/
instance instIsSectionBiKleisliSectionFunctor (M : Type u → Type u) [_root_.Monad M]
    [LawfulMonad M] :
    IndexedBundle.IsSection (biKleisliSectionFunctor M) where
  comp_forget := rfl

/-- Canonical natural isomorphism $\mathrm{co\text{-}Kl} \cong \mathrm{bi\text{-}Kl}_{\mathrm{Id}}$
identifying the deterministic co-Kleisli indexed category with the bi-Kleisli indexed category of
the identity monad `Id`. -/
@[expose, simps!]
def coKleisliIsoBiKleisliId :
    coKleisliIndexedCat.{u} ≅ biKleisliIndexedCat Id.{u} :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := Functor.toCatHom { obj := fun A ↦ ⟨A.of⟩, map := fun φ p ↦ φ.of p }
        inv := Functor.toCatHom { obj := fun A ↦ .mk _ A.val, map := fun φ ↦ .mk (↾φ) }
        hom_inv_id := by ext; rfl
        inv_hom_id := by ext; rfl })
    (fun _ ↦ by ext; rfl)

/-- Explicit unfolding of `coKleisliIsoBiKleisliId`. -/
lemma coKleisliIsoBiKleisliId_def :
    coKleisliIsoBiKleisliId.{u} =
      NatIso.ofComponents
        (fun C ↦
          { hom := Functor.toCatHom
              ({ obj := fun A ↦ ⟨A.of⟩
                 map := fun φ p ↦ φ.of p } :
                Cokleisli (typesProdComonad (unop C)) ⥤ BiKleisliObj Id.{u} (unop C))
            inv := Functor.toCatHom
              ({ obj := fun A ↦ .mk _ A.val
                 map := fun φ ↦ .mk (↾φ) } :
                BiKleisliObj Id.{u} (unop C) ⥤ Cokleisli (typesProdComonad (unop C)))
            hom_inv_id := by ext; rfl
            inv_hom_id := by ext; rfl })
        (fun _ ↦ by ext; rfl) :=
  rfl

end CategoryTheory

end BiKleisliIndexedCategory
