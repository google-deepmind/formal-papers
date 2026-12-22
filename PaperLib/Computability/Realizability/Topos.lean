module

public import PaperLib.Computability.Realizability.Defs
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Relative Realizability Categories and Binary Products

This module constructs the relative realizability category $\mathsf{RT}(A, A')$ (`RTObj`, `RTHom`)
over a partial combinatory algebra `A` equipped with an elementary sub-PCA `A'`, proves reflexivity,
transitivity, and symmetry of relative entailment on strict extensional functional relations
(`RTFuncRel.Entails.refl`, `RTFuncRel.Entails.trans`, `RTFuncRel.Entails.symm`), defines relational
identities and composition (`RTFuncRel.id`, `RTFuncRel.comp`), equips `RTObj A'` with its category
structure (`RTObj.instCategory`), and constructs binary products (`RTObj.prodObj`,
`RTObj.fstRTHom`, `RTObj.sndRTHom`, `RTObj.prodLiftRTHom`, `RTObj.prodHomEquiv`,
`RTObj.prodMapRTHom`) under standard Lean axioms.

## Main declarations

- `Realizability.RTObj`, `Realizability.RTObj.extent`, `Realizability.RTObj.extentLeftComb`,
  `Realizability.RTObj.extentRightComb`: objects of $\mathsf{RT}(A, A')$, existence predicates
  $\mathsf{E}_X(x) = (x =_X x)$, and left/right extent combinators in `A'`.
- `Realizability.RTFuncRel`, `Realizability.RTFuncRel.Entails`,
  `Realizability.RTFuncRel.Entails.symm`, `Realizability.RTFuncRel.instSetoid`,
  `Realizability.RTFuncRel.id`, `Realizability.RTFuncRel.comp`: strict extensional functional
  relations, symmetric entailment, identity, and relational composition.
- `Realizability.RTHom`, `Realizability.RTHom.mk`, `Realizability.RTHom.id`,
  `Realizability.RTHom.comp`, `Realizability.RTObj.instCategory`: entailment-equivalence classes of
  functional relations and the category $\mathsf{RT}(A, A')$.
- `Realizability.RTObj.prodObj`, `Realizability.RTObj.fstFuncRel`,
  `Realizability.RTObj.sndFuncRel`, `Realizability.RTObj.prodLiftFuncRel`,
  `Realizability.RTObj.fstRTHom`, `Realizability.RTObj.sndRTHom`,
  `Realizability.RTObj.prodLiftRTHom`, `Realizability.RTObj.prodHomEquiv`,
  `Realizability.RTObj.prodMapRTHom`: binary products and product functoriality in
  $\mathsf{RT}(A, A')$.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Realizability

open PartialCombinatoryAlgebra CategoryTheory

universe u v w z v₁ v₂ v₃

section TermHelpers

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

private lemma mem_eval_app {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp a b) :
    c ∈ (t₁.app t₂).eval env := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma mem_eval_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {env : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp₂ f a b) :
    c ∈ ((t₀.app t₁).app t₂).eval env :=
  let ⟨_, hu, huc⟩ := mem_papp₂_iff.mp hc; mem_eval_app (mem_eval_app hf ha hu) hb huc

private lemma mem_eval_app₃ {n : ℕ} {t₀ t₁ t₂ t₃ : PCATerm A n} {env : Fin n → A}
    {f a b c d : A} (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env)
    (hc : c ∈ t₃.eval env) (hd : d ∈ papp₃ f a b c) :
    d ∈ (((t₀.app t₁).app t₂).app t₃).eval env :=
  let ⟨_, hu, hud⟩ := mem_papp₃_iff.mp hd; mem_eval_app (mem_eval_app₂ hf ha hb hu) hc hud

private lemma mem_eval_pair_term {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) :
    pair a b ∈ ((PCATerm.const pairComb).app t₁ |>.app t₂).eval env :=
  mem_eval_app₂ (Part.mem_some pairComb) ha hb (by simp only [papp₂_pairComb, Part.mem_some_iff])

private lemma mem_eval_capp {n : ℕ} (c : A) {t : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t.eval env) (hb : b ∈ papp c a) : b ∈ ((PCATerm.const c).app t).eval env :=
  mem_eval_app (Part.mem_some c) ha hb

private lemma mem_eval_capp₂ {n : ℕ} (c : A) {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b d : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hd : d ∈ papp₂ c a b) :
    d ∈ (((PCATerm.const c).app t₁).app t₂).eval env :=
  mem_eval_app₂ (Part.mem_some c) ha hb hd

private lemma mem_eval_capp₃ {n : ℕ} (c : A) {t₁ t₂ t₃ : PCATerm A n} {env : Fin n → A}
    {a b e d : A} (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (he : e ∈ t₃.eval env)
    (hd : d ∈ papp₃ c a b e) :
    d ∈ ((((PCATerm.const c).app t₁).app t₂).app t₃).eval env :=
  mem_eval_app₃ (Part.mem_some c) ha hb he hd

private lemma mem_ev₁_0 (x : A) : x ∈ (PCATerm.var (0 : Fin 1)).eval ![x] := Part.mem_some x

private lemma mem_ev₂_0 (x y : A) : x ∈ (PCATerm.var (0 : Fin 2)).eval ![x, y] := Part.mem_some x

private lemma mem_ev₂_1 (x y : A) : y ∈ (PCATerm.var (1 : Fin 2)).eval ![x, y] := Part.mem_some y

private lemma mem_ev₃_0 (x y z : A) : x ∈ (PCATerm.var (0 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some x

private lemma mem_ev₃_1 (x y z : A) : y ∈ (PCATerm.var (1 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some y

private lemma mem_ev₃_2 (x y z : A) : z ∈ (PCATerm.var (2 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some z

private def pairMapComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.app (.const fstComb) (.var 0))))
    (.app (.const g) (.app (.const sndComb) (.var 0))))

private lemma pairMapComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairMapComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, fstComb_mem A', trivial⟩, hg, sndComb_mem A', trivial⟩

private lemma mem_papp_pairMapComb {f g p u v a b : A}
    (hu : u ∈ papp fstComb p) (hv : v ∈ papp sndComb p) (ha : a ∈ papp f u) (hb : b ∈ papp g v) :
    pair a b ∈ papp (pairMapComb f g) p :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 p) hu) ha)
    (mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 p) hv) hb))

private def pairSplitComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.var 0))) (.app (.const g) (.var 0)))

private lemma pairSplitComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairSplitComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, trivial⟩, hg, trivial⟩

private lemma mem_papp_pairSplitComb {f g x a b : A} (ha : a ∈ papp f x) (hb : b ∈ papp g x) :
    pair a b ∈ papp (pairSplitComb f g) x :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (mem_ev₁_0 x) ha)
    (mem_eval_capp _ (mem_ev₁_0 x) hb))

private def pairOp₂Comb (op₁ op₂ : A) : A :=
  abst₂ (.app (.app (.const pairComb)
    (.app (.app (.const op₁) (.app (.const fstComb) (.var 0))) (.app (.const fstComb) (.var 1))))
    (.app (.app (.const op₂) (.app (.const sndComb) (.var 0))) (.app (.const sndComb) (.var 1))))

private lemma pairOp₂Comb_mem {op₁ op₂ : A} (h₁ : op₁ ∈ A') (h₂ : op₂ ∈ A') :
    pairOp₂Comb op₁ op₂ ∈ A' :=
  abst₂_mem ⟨⟨pairComb_mem A', ⟨h₁, fstComb_mem A', trivial⟩, fstComb_mem A', trivial⟩,
    ⟨h₂, sndComb_mem A', trivial⟩, sndComb_mem A', trivial⟩

private lemma mem_papp₂_pairOp₂Comb {op₁ op₂ r₁ r₂ a₁ a₂ b₁ b₂ c₁ c₂ : A}
    (ha₁ : a₁ ∈ papp fstComb r₁) (ha₂ : a₂ ∈ papp fstComb r₂)
    (hb₁ : b₁ ∈ papp sndComb r₁) (hb₂ : b₂ ∈ papp sndComb r₂)
    (hc₁ : c₁ ∈ papp₂ op₁ a₁ a₂) (hc₂ : c₂ ∈ papp₂ op₂ b₁ b₂) :
    pair c₁ c₂ ∈ papp₂ (pairOp₂Comb op₁ op₂) r₁ r₂ :=
  mem_papp₂_abst₂ (mem_eval_pair_term
    (mem_eval_capp₂ _ (mem_eval_capp _ (mem_ev₂_0 r₁ r₂) ha₁)
      (mem_eval_capp _ (mem_ev₂_1 r₁ r₂) ha₂) hc₁)
    (mem_eval_capp₂ _ (mem_eval_capp _ (mem_ev₂_0 r₁ r₂) hb₁)
      (mem_eval_capp _ (mem_ev₂_1 r₁ r₂) hb₂) hc₂))

private def projTransSymmComb (proj symm tr : A) : A :=
  abst₂ (.app (.app (.const tr) (.app (.const symm) (.app (.const proj) (.var 0))))
    (.app (.const proj) (.var 1)))

private lemma projTransSymmComb_mem {proj symm tr : A}
    (hp : proj ∈ A') (hs : symm ∈ A') (ht : tr ∈ A') : projTransSymmComb proj symm tr ∈ A' :=
  abst₂_mem ⟨⟨ht, hs, hp, trivial⟩, hp, trivial⟩

private lemma mem_papp₂_projTransSymmComb {proj symm tr u₁ u₂ q₁ q₁' q₂ d : A}
    (hq₁ : q₁ ∈ papp proj u₁) (hq₂ : q₂ ∈ papp proj u₂)
    (hq₁' : q₁' ∈ papp symm q₁) (hd : d ∈ papp₂ tr q₁' q₂) :
    d ∈ papp₂ (projTransSymmComb proj symm tr) u₁ u₂ :=
  mem_papp₂_abst₂ (mem_eval_capp₂ _ (mem_eval_capp _ (mem_eval_capp _ (mem_ev₂_0 u₁ u₂) hq₁) hq₁')
    (mem_eval_capp _ (mem_ev₂_1 u₁ u₂) hq₂) hd)

private def extTransSymmComb (proj symm tr : A) : A :=
  abst₃ (.app (.app (.const tr) (.app (.app (.const tr)
    (.app (.const symm) (.app (.const proj) (.var 0)))) (.app (.const proj) (.var 2)))) (.var 1))

private lemma extTransSymmComb_mem {proj symm tr : A}
    (hp : proj ∈ A') (hs : symm ∈ A') (ht : tr ∈ A') : extTransSymmComb proj symm tr ∈ A' :=
  abst₃_mem ⟨⟨ht, ⟨ht, hs, hp, trivial⟩, hp, trivial⟩, trivial⟩

private lemma mem_papp₃_extTransSymmComb {proj symm tr e q r a a' u m d : A}
    (ha : a ∈ papp proj e) (ha' : a' ∈ papp symm a) (hu : u ∈ papp proj r)
    (hm : m ∈ papp₂ tr a' u) (hd : d ∈ papp₂ tr m q) :
    d ∈ papp₃ (extTransSymmComb proj symm tr) e q r :=
  mem_papp₃_abst₃ (mem_eval_capp₂ _
    (mem_eval_capp₂ _ (mem_eval_capp _ (mem_eval_capp _ (mem_ev₃_0 e q r) ha) ha')
      (mem_eval_capp _ (mem_ev₃_2 e q r) hu) hm)
    (mem_ev₃_1 e q r) hd)

end TermHelpers

/-! ### Objects of $\mathsf{RT}(A, A')$ and existence predicates -/

/-- An object of the relative realizability category $\mathsf{RT}(A, A')$, consisting of a carrier
type equipped with a partial equivalence relation `(x =_X y) ⊆ A` realized in `A'`. -/
structure RTObj.{u', v'} {A : Type u'} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : Type (max u' (v' + 1)) where
  /-- Underlying carrier type $|X|$. -/
  carrier : Type v'
  /-- Partial equality predicate $(x =_X y) \subseteq A$. -/
  eqRel : carrier → carrier → Set A
  /-- Existence of a symmetry realizer in `A'` for `eqRel`. -/
  exists_symm : ∃ r ∈ A', ∀ (x y : carrier) (p : A), p ∈ eqRel x y → ∃ q ∈ papp r p, q ∈ eqRel y x
  /-- Existence of a transitivity realizer in `A'` for `eqRel`. -/
  exists_trans : ∃ r ∈ A', ∀ (x y z : carrier) (p q : A),
    p ∈ eqRel x y → q ∈ eqRel y z → ∃ d ∈ papp₂ r p q, d ∈ eqRel x z

namespace RTObj

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Two `RTObj` structures on the same carrier type are equal when their equality predicates
coincide. -/
theorem mk_eq_mk {C : Type v} {eq₁ eq₂ : C → C → Set A} {hs₁ hs₂} {ht₁ ht₂} (h : eq₁ = eq₂) :
    RTObj.mk (A' := A') C eq₁ hs₁ ht₁ = RTObj.mk C eq₂ hs₂ ht₂ := by subst h; rfl

/-- Chosen symmetry realizer in `A'` for `X : RTObj A'`. -/
noncomputable def symmComb (X : RTObj.{u, v} A') : A := X.exists_symm.choose

@[simp] lemma symmComb_mem (X : RTObj.{u, v} A') : X.symmComb ∈ A' := X.exists_symm.choose_spec.1

/-- Symmetry of `X.eqRel` realized by `X.symmComb`. -/
theorem symm_eqRel {X : RTObj.{u, v} A'} {x y : X.carrier} {p : A} (hp : p ∈ X.eqRel x y) :
    ∃ q ∈ papp X.symmComb p, q ∈ X.eqRel y x := X.exists_symm.choose_spec.2 x y p hp

/-- Chosen transitivity realizer in `A'` for `X : RTObj A'`. -/
noncomputable def transComb (X : RTObj.{u, v} A') : A := X.exists_trans.choose

@[simp] lemma transComb_mem (X : RTObj.{u, v} A') : X.transComb ∈ A' := X.exists_trans.choose_spec.1

/-- Transitivity of `X.eqRel` realized by `X.transComb`. -/
theorem trans_eqRel {X : RTObj.{u, v} A'} {x y z : X.carrier} {p q : A}
    (hp : p ∈ X.eqRel x y) (hq : q ∈ X.eqRel y z) :
    ∃ d ∈ papp₂ X.transComb p q, d ∈ X.eqRel x z := X.exists_trans.choose_spec.2 x y z p q hp hq

/-- Existence predicate (extent) $\mathsf{E}_X(x) = (x =_X x) \subseteq A$ of `X : RTObj A'`. -/
@[expose] def extent (X : RTObj.{u, v} A') (x : X.carrier) : Set A := X.eqRel x x

lemma extent_def (X : RTObj.{u, v} A') (x : X.carrier) : X.extent x = X.eqRel x x := rfl

@[simp, grind =] lemma mem_extent_iff {X : RTObj.{u, v} A'} {x : X.carrier} {p : A} :
    p ∈ X.extent x ↔ p ∈ X.eqRel x x := Iff.rfl

/-- Combinator in `A'` mapping any realizer of `x =_X y` to `X.extent x`. -/
noncomputable def extentLeftComb (X : RTObj.{u, v} A') : A :=
  abst₁ (((PCATerm.const X.transComb).app (.var 0)).app ((PCATerm.const X.symmComb).app (.var 0)))

@[simp] lemma extentLeftComb_mem (X : RTObj.{u, v} A') : X.extentLeftComb ∈ A' :=
  abst₁_mem ⟨⟨X.transComb_mem, trivial⟩, X.symmComb_mem, trivial⟩

/-- Any realizer of `x =_X y` yields a realizer in `X.extent x` via `X.extentLeftComb`. -/
theorem extent_left_of_eqRel {X : RTObj.{u, v} A'} {x y : X.carrier} {p : A}
    (hp : p ∈ X.eqRel x y) : ∃ q ∈ papp X.extentLeftComb p, q ∈ X.extent x := by
  obtain ⟨s, hs, hsyx⟩ := X.symm_eqRel hp; obtain ⟨q, hq, hqxx⟩ := X.trans_eqRel hp hsyx
  exact ⟨q, mem_papp_abst₁ (mem_eval_capp₂ _ (mem_ev₁_0 p) (mem_eval_capp _ (mem_ev₁_0 p) hs) hq),
    hqxx⟩

/-- Combinator in `A'` mapping any realizer of `x =_X y` to `X.extent y`. -/
noncomputable def extentRightComb (X : RTObj.{u, v} A') : A :=
  bCombApp₂ X.extentLeftComb X.symmComb

@[simp] lemma extentRightComb_mem (X : RTObj.{u, v} A') : X.extentRightComb ∈ A' :=
  bCombApp₂_mem X.extentLeftComb_mem X.symmComb_mem

/-- Any realizer of `x =_X y` yields a realizer in `X.extent y` via `X.extentRightComb`. -/
theorem extent_right_of_eqRel {X : RTObj.{u, v} A'} {x y : X.carrier} {p : A}
    (hp : p ∈ X.eqRel x y) : ∃ q ∈ papp X.extentRightComb p, q ∈ X.extent y := by
  obtain ⟨s, hs, hsyx⟩ := X.symm_eqRel hp; obtain ⟨q, hq, hqyy⟩ := X.extent_left_of_eqRel hsyx
  exact ⟨q, mem_papp_bCombApp₂ hs hq, hqyy⟩

end RTObj

/-! ### Functional relations, symmetric entailment, morphisms, and binary products -/

/-- A strict, extensional, single-valued, total functional relation `X ⇸ Y` realized in `A'`. -/
structure RTFuncRel {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
    (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : Type (max u v w) where
  /-- Underlying relational predicate `F(x, y) ⊆ A`. -/
  rel : X.carrier → Y.carrier → Set A
  /-- Left strictness: `u ∈ F(x, y)` yields an `A'`-realized witness in `X.extent x`. -/
  exists_strict_left : ∃ r ∈ A', ∀ (x : X.carrier) (y : Y.carrier) (u : A),
    u ∈ rel x y → ∃ p ∈ papp r u, p ∈ X.extent x
  /-- Right strictness: `u ∈ F(x, y)` yields an `A'`-realized witness in `Y.extent y`. -/
  exists_strict_right : ∃ r ∈ A', ∀ (x : X.carrier) (y : Y.carrier) (u : A),
    u ∈ rel x y → ∃ q ∈ papp r u, q ∈ Y.extent y
  /-- Extensionality with respect to `X.eqRel` and `Y.eqRel` realized in `A'`. -/
  exists_extensional : ∃ r ∈ A', ∀ (x x' : X.carrier) (y y' : Y.carrier) (p q u : A),
    p ∈ X.eqRel x x' → q ∈ Y.eqRel y y' → u ∈ rel x y → ∃ d ∈ papp₃ r p q u, d ∈ rel x' y'
  /-- Single-valuedness up to `Y.eqRel` realized in `A'`. -/
  exists_singleValued : ∃ r ∈ A', ∀ (x : X.carrier) (y y' : Y.carrier) (u v : A),
    u ∈ rel x y → v ∈ rel x y' → ∃ d ∈ papp₂ r u v, d ∈ Y.eqRel y y'
  /-- Totality on `X.extent` realized in `A'`. -/
  exists_total : ∃ r ∈ A', ∀ (x : X.carrier) (p : A),
    p ∈ X.extent x → ∃ y : Y.carrier, ∃ u ∈ papp r p, u ∈ rel x y

namespace RTFuncRel

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} {Z : RTObj.{u, z} A'}

/-- Chosen left-strictness combinator in `A'` for `F : RTFuncRel X Y`. -/
noncomputable def strictLeftComb (F : RTFuncRel X Y) : A := F.exists_strict_left.choose

@[simp] lemma strictLeftComb_mem (F : RTFuncRel X Y) : F.strictLeftComb ∈ A' :=
  F.exists_strict_left.choose_spec.1

/-- Left strictness of `F : RTFuncRel X Y` realized by `F.strictLeftComb`. -/
theorem strict_left {F : RTFuncRel X Y} {x : X.carrier} {y : Y.carrier} {u : A}
    (hu : u ∈ F.rel x y) : ∃ p ∈ papp F.strictLeftComb u, p ∈ X.extent x :=
  F.exists_strict_left.choose_spec.2 x y u hu

/-- Chosen right-strictness combinator in `A'` for `F : RTFuncRel X Y`. -/
noncomputable def strictRightComb (F : RTFuncRel X Y) : A := F.exists_strict_right.choose

@[simp] lemma strictRightComb_mem (F : RTFuncRel X Y) : F.strictRightComb ∈ A' :=
  F.exists_strict_right.choose_spec.1

/-- Right strictness of `F : RTFuncRel X Y` realized by `F.strictRightComb`. -/
theorem strict_right {F : RTFuncRel X Y} {x : X.carrier} {y : Y.carrier} {u : A}
    (hu : u ∈ F.rel x y) : ∃ q ∈ papp F.strictRightComb u, q ∈ Y.extent y :=
  F.exists_strict_right.choose_spec.2 x y u hu

/-- Combined paired strictness realizer in `A'` extracting both left and right extent realizers. -/
theorem exists_strict_pair (F : RTFuncRel X Y) :
    ∃ r ∈ A', ∀ (x : X.carrier) (y : Y.carrier) (u : A), u ∈ F.rel x y →
      ∃ d ∈ papp r u, (∃ p ∈ papp fstComb d, p ∈ X.extent x) ∧
        (∃ q ∈ papp sndComb d, q ∈ Y.extent y) :=
  ⟨pairSplitComb F.strictLeftComb F.strictRightComb,
    pairSplitComb_mem F.strictLeftComb_mem F.strictRightComb_mem, fun _ _ _ hu ↦
      let ⟨p, hp, hpx⟩ := F.strict_left hu; let ⟨q, hq, hqy⟩ := F.strict_right hu
      ⟨pair p q, mem_papp_pairSplitComb hp hq, ⟨p, by simp, hpx⟩, ⟨q, by simp, hqy⟩⟩⟩

/-- Chosen extensionality combinator in `A'` for `F : RTFuncRel X Y`. -/
noncomputable def extensionalComb (F : RTFuncRel X Y) : A := F.exists_extensional.choose

@[simp] lemma extensionalComb_mem (F : RTFuncRel X Y) : F.extensionalComb ∈ A' :=
  F.exists_extensional.choose_spec.1

/-- Extensionality of `F : RTFuncRel X Y` realized by `F.extensionalComb`. -/
theorem extensional {F : RTFuncRel X Y} {x x' : X.carrier} {y y' : Y.carrier} {p q u : A}
    (hp : p ∈ X.eqRel x x') (hq : q ∈ Y.eqRel y y') (hu : u ∈ F.rel x y) :
    ∃ d ∈ papp₃ F.extensionalComb p q u, d ∈ F.rel x' y' :=
  F.exists_extensional.choose_spec.2 x x' y y' p q u hp hq hu

/-- Chosen single-valuedness combinator in `A'` for `F : RTFuncRel X Y`. -/
noncomputable def singleValuedComb (F : RTFuncRel X Y) : A := F.exists_singleValued.choose

@[simp] lemma singleValuedComb_mem (F : RTFuncRel X Y) : F.singleValuedComb ∈ A' :=
  F.exists_singleValued.choose_spec.1

/-- Single-valuedness of `F : RTFuncRel X Y` realized by `F.singleValuedComb`. -/
theorem singleValued {F : RTFuncRel X Y} {x : X.carrier} {y y' : Y.carrier} {u v : A}
    (hu : u ∈ F.rel x y) (hv : v ∈ F.rel x y') :
    ∃ d ∈ papp₂ F.singleValuedComb u v, d ∈ Y.eqRel y y' :=
  F.exists_singleValued.choose_spec.2 x y y' u v hu hv

/-- Chosen totality combinator in `A'` for `F : RTFuncRel X Y`. -/
noncomputable def totalComb (F : RTFuncRel X Y) : A := F.exists_total.choose

@[simp] lemma totalComb_mem (F : RTFuncRel X Y) : F.totalComb ∈ A' := F.exists_total.choose_spec.1

/-- Totality of `F : RTFuncRel X Y` realized by `F.totalComb`. -/
theorem total {F : RTFuncRel X Y} {x : X.carrier} {p : A} (hp : p ∈ X.extent x) :
    ∃ y : Y.carrier, ∃ u ∈ papp F.totalComb p, u ∈ F.rel x y :=
  F.exists_total.choose_spec.2 x p hp

/-- Relative entailment $F \vdash G$ between functional relations `F, G : RTFuncRel X Y`. -/
def Entails (F G : RTFuncRel X Y) : Prop :=
  ∃ r ∈ A', ∀ (x : X.carrier) (y : Y.carrier) (u : A), u ∈ F.rel x y → ∃ v ∈ papp r u, v ∈ G.rel x y

lemma entails_def (F G : RTFuncRel X Y) :
    F.Entails G = ∃ r ∈ A', ∀ (x : X.carrier) (y : Y.carrier) (u : A),
      u ∈ F.rel x y → ∃ v ∈ papp r u, v ∈ G.rel x y := by rfl

@[simp, grind =] lemma entails_iff {F G : RTFuncRel X Y} :
    F.Entails G ↔ ∃ r ∈ A', ∀ (x : X.carrier) (y : Y.carrier) (u : A),
      u ∈ F.rel x y → ∃ v ∈ papp r u, v ∈ G.rel x y := by rfl

/-- Entailment of functional relations is reflexive, witnessed by `iComb ∈ A'`. -/
theorem Entails.refl (F : RTFuncRel X Y) : F.Entails F :=
  ⟨iComb, iComb_mem A', fun _ _ u hu ↦ ⟨u, by simp, hu⟩⟩

/-- Entailment of functional relations is transitive, witnessed by `bCombApp₂`. -/
theorem Entails.trans {F G H : RTFuncRel X Y} (h₁ : F.Entails G) (h₂ : G.Entails H) :
    F.Entails H := by
  rcases h₁ with ⟨r₁, hr₁, hFG⟩; rcases h₂ with ⟨r₂, hr₂, hGH⟩
  refine ⟨bCombApp₂ r₂ r₁, bCombApp₂_mem hr₂ hr₁, fun x y u hu ↦ ?_⟩
  obtain ⟨v, hv, hGv⟩ := hFG x y u hu; obtain ⟨d, hd, hHd⟩ := hGH x y v hGv
  exact ⟨d, mem_papp_bCombApp₂ hv hd, hHd⟩

/-- Entailment of functional relations is symmetric: $F \vdash G \implies G \vdash F$. -/
theorem Entails.symm {F G : RTFuncRel X Y} (h : F.Entails G) : G.Entails F := by
  rcases h with ⟨rFG, hrFG, hFG⟩
  let tP : PCATerm A 1 := .app (.const G.strictLeftComb) (.var 0)
  let tU₀ : PCATerm A 1 := .app (.const F.totalComb) tP
  let tQ : PCATerm A 1 := .app (.app (.const G.singleValuedComb) (.app (.const rFG) tU₀)) (.var 0)
  refine ⟨abst₁ (.app (.app (.app (.const F.extensionalComb) tP) tQ) tU₀),
    abst₁_mem ⟨⟨⟨F.extensionalComb_mem, G.strictLeftComb_mem, trivial⟩,
      ⟨G.singleValuedComb_mem, hrFG, F.totalComb_mem, G.strictLeftComb_mem, trivial⟩, trivial⟩,
      F.totalComb_mem, G.strictLeftComb_mem, trivial⟩, fun x y v hv ↦ ?_⟩
  obtain ⟨px, hpx, hpx_mem⟩ := G.strict_left hv; obtain ⟨y₀, u₀, hu₀, hu₀_mem⟩ := F.total hpx_mem
  obtain ⟨v₀, hv₀, hv₀_mem⟩ := hFG x y₀ u₀ hu₀_mem
  obtain ⟨qy, hqy, hqy_mem⟩ := G.singleValued hv₀_mem hv
  obtain ⟨d, hd, hd_mem⟩ := F.extensional hpx_mem hqy_mem hu₀_mem
  have eP := mem_eval_capp _ (mem_ev₁_0 v) hpx; have eU₀ := mem_eval_capp _ eP hu₀
  exact ⟨d, mem_papp_abst₁ (mem_eval_capp₃ _ eP
    (mem_eval_capp₂ _ (mem_eval_capp _ eU₀ hv₀) (mem_ev₁_0 v) hqy) eU₀ hd), hd_mem⟩

/-- Symmetry equivalence `F.Entails G ↔ G.Entails F` on `RTFuncRel X Y`. -/
theorem entails_comm {F G : RTFuncRel X Y} : F.Entails G ↔ G.Entails F :=
  ⟨Entails.symm, Entails.symm⟩

/-- Equivalence relation (`Setoid`) on `RTFuncRel X Y` induced by `Entails`. -/
instance instSetoid (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : Setoid (RTFuncRel X Y) where
  r := Entails
  iseqv := ⟨Entails.refl, Entails.symm, Entails.trans⟩

/-- Identity functional relation on `X`, given by `X.eqRel`. -/
def id (X : RTObj.{u, v} A') : RTFuncRel X X where
  rel := X.eqRel
  exists_strict_left := ⟨X.extentLeftComb, X.extentLeftComb_mem, fun _ _ _ ↦ X.extent_left_of_eqRel⟩
  exists_strict_right := ⟨X.extentRightComb, X.extentRightComb_mem, fun _ _ _ ↦
    X.extent_right_of_eqRel⟩
  exists_extensional := ⟨extTransSymmComb iComb X.symmComb X.transComb,
    extTransSymmComb_mem (iComb_mem A') X.symmComb_mem X.transComb_mem,
    fun _ _ _ _ _ _ _ hp hq hu ↦ by
      obtain ⟨p', hp', hp'_mem⟩ := X.symm_eqRel hp
      obtain ⟨m, hm, hm_mem⟩ := X.trans_eqRel hp'_mem hu
      obtain ⟨d, hd, hd_mem⟩ := X.trans_eqRel hm_mem hq
      exact ⟨d, mem_papp₃_extTransSymmComb (by simp) hp' (by simp) hm hd, hd_mem⟩⟩
  exists_singleValued := ⟨projTransSymmComb iComb X.symmComb X.transComb,
    projTransSymmComb_mem (iComb_mem A') X.symmComb_mem X.transComb_mem, fun _ _ _ _ _ hu hv ↦ by
      obtain ⟨u', hu', hu'_mem⟩ := X.symm_eqRel hu
      obtain ⟨d, hd, hd_mem⟩ := X.trans_eqRel hu'_mem hv
      exact ⟨d, mem_papp₂_projTransSymmComb (by simp) (by simp) hu' hd, hd_mem⟩⟩
  exists_total := ⟨iComb, iComb_mem A', fun x p hp ↦ ⟨x, p, by simp, hp⟩⟩

@[simp, grind =] lemma mem_rel_id_iff {x x' : X.carrier} {r : A} :
    r ∈ (RTFuncRel.id X).rel x x' ↔ r ∈ X.eqRel x x' := by rfl

/-- Relational composition `G.comp F : RTFuncRel X Z` of `F : RTFuncRel X Y` and
`G : RTFuncRel Y Z`. -/
def comp (G : RTFuncRel Y Z) (F : RTFuncRel X Y) : RTFuncRel X Z where
  rel x z := {d : A | ∃ y : Y.carrier,
    (∃ u ∈ papp fstComb d, u ∈ F.rel x y) ∧ (∃ v ∈ papp sndComb d, v ∈ G.rel y z)}
  exists_strict_left := ⟨bCombApp₂ F.strictLeftComb fstComb,
    bCombApp₂_mem F.strictLeftComb_mem (fstComb_mem A'), fun _ _ _ ⟨_, ⟨u, hu, hFu⟩, _⟩ ↦
      let ⟨p, hp, hpx⟩ := F.strict_left hFu; ⟨p, mem_papp_bCombApp₂ hu hp, hpx⟩⟩
  exists_strict_right := ⟨bCombApp₂ G.strictRightComb sndComb,
    bCombApp₂_mem G.strictRightComb_mem (sndComb_mem A'), fun _ _ _ ⟨_, _, ⟨v, hv, hGv⟩⟩ ↦
      let ⟨q, hq, hqz⟩ := G.strict_right hGv; ⟨q, mem_papp_bCombApp₂ hv hq, hqz⟩⟩
  exists_extensional := by
    let tU : PCATerm A 3 := .app (.const fstComb) (.var 2)
    let tV : PCATerm A 3 := .app (.const sndComb) (.var 2)
    let tPy : PCATerm A 3 := .app (.const F.strictRightComb) tU
    have htU : tU.ConstsIn A' := ⟨fstComb_mem A', trivial⟩
    have htV : tV.ConstsIn A' := ⟨sndComb_mem A', trivial⟩
    have htPy : tPy.ConstsIn A' := ⟨F.strictRightComb_mem, htU⟩
    refine ⟨abst₃ (.app (.app (.const pairComb)
      (.app (.app (.app (.const F.extensionalComb) (.var 0)) tPy) tU))
      (.app (.app (.app (.const G.extensionalComb) tPy) (.var 1)) tV)),
      abst₃_mem ⟨⟨pairComb_mem A', ⟨⟨F.extensionalComb_mem, trivial⟩, htPy⟩, htU⟩,
        ⟨⟨G.extensionalComb_mem, htPy⟩, trivial⟩, htV⟩,
      fun _ _ _ _ p q d hp hq ⟨y, ⟨u, hu, hFu⟩, ⟨v, hv, hGv⟩⟩ ↦ ?_⟩
    obtain ⟨py, hpy, hpy_mem⟩ := F.strict_right hFu
    obtain ⟨u', hu', hFu'⟩ := F.extensional hp hpy_mem hFu
    obtain ⟨v', hv', hGv'⟩ := G.extensional hpy_mem hq hGv
    have eU := mem_eval_capp _ (mem_ev₃_2 p q d) hu; have eV := mem_eval_capp _ (mem_ev₃_2 p q d) hv
    have ePy := mem_eval_capp _ eU hpy
    exact ⟨pair u' v', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp₃ _ (mem_ev₃_0 p q d) ePy eU hu')
      (mem_eval_capp₃ _ ePy (mem_ev₃_1 p q d) eV hv')),
      ⟨y, ⟨u', by simp, hFu'⟩, ⟨v', by simp, hGv'⟩⟩⟩
  exists_singleValued := by
    let tU₁ : PCATerm A 2 := .app (.const fstComb) (.var 0)
    let tV₁ : PCATerm A 2 := .app (.const sndComb) (.var 0)
    let tQy : PCATerm A 2 := .app (.app (.const F.singleValuedComb) tU₁)
      (.app (.const fstComb) (.var 1))
    let tV₁' : PCATerm A 2 := .app (.app (.app (.const G.extensionalComb) tQy)
      (.app (.const G.strictRightComb) tV₁)) tV₁
    have htU₁ : tU₁.ConstsIn A' := ⟨fstComb_mem A', trivial⟩
    have htV₁ : tV₁.ConstsIn A' := ⟨sndComb_mem A', trivial⟩
    refine ⟨abst₂ (.app (.app (.const G.singleValuedComb) tV₁') (.app (.const sndComb) (.var 1))),
      abst₂_mem ⟨⟨G.singleValuedComb_mem, ⟨⟨G.extensionalComb_mem,
        ⟨F.singleValuedComb_mem, htU₁⟩, fstComb_mem A', trivial⟩, G.strictRightComb_mem, htV₁⟩,
        htV₁⟩, sndComb_mem A', trivial⟩,
      fun _ _ _ d₁ d₂ ⟨_, ⟨u₁, hu₁, hFu₁⟩, ⟨v₁, hv₁, hGv₁⟩⟩
        ⟨_, ⟨u₂, hu₂, hFu₂⟩, ⟨v₂, hv₂, hGv₂⟩⟩ ↦ ?_⟩
    obtain ⟨qy, hqy, hqy_mem⟩ := F.singleValued hFu₁ hFu₂
    obtain ⟨qz₁, hqz₁, hqz₁_mem⟩ := G.strict_right hGv₁
    obtain ⟨v₁', hv₁', hGv₁'⟩ := G.extensional hqy_mem hqz₁_mem hGv₁
    obtain ⟨qz, hqz, hqz_mem⟩ := G.singleValued hGv₁' hGv₂
    have eV₁ := mem_eval_capp _ (mem_ev₂_0 d₁ d₂) hv₁
    exact ⟨qz, mem_papp₂_abst₂ (mem_eval_capp₂ _
      (mem_eval_capp₃ _ (mem_eval_capp₂ _ (mem_eval_capp _ (mem_ev₂_0 d₁ d₂) hu₁)
        (mem_eval_capp _ (mem_ev₂_1 d₁ d₂) hu₂) hqy) (mem_eval_capp _ eV₁ hqz₁) eV₁ hv₁')
      (mem_eval_capp _ (mem_ev₂_1 d₁ d₂) hv₂) hqz), hqz_mem⟩
  exists_total := by
    let cG := bCombApp₂ G.totalComb (bCombApp₂ F.strictRightComb F.totalComb)
    refine ⟨pairSplitComb F.totalComb cG, pairSplitComb_mem F.totalComb_mem
      (bCombApp₂_mem G.totalComb_mem (bCombApp₂_mem F.strictRightComb_mem F.totalComb_mem)),
      fun _ _ hp ↦ ?_⟩
    obtain ⟨y, u, hu, hFu⟩ := F.total hp; obtain ⟨py, hpy, hpy_mem⟩ := F.strict_right hFu
    obtain ⟨z, v, hv, hGv⟩ := G.total hpy_mem
    exact ⟨z, pair u v, mem_papp_pairSplitComb hu
      (mem_papp_bCombApp₂ (mem_papp_bCombApp₂ hu hpy) hv),
      ⟨y, ⟨u, by simp, hFu⟩, ⟨v, by simp, hGv⟩⟩⟩

@[simp, grind =] lemma mem_rel_comp_iff {G : RTFuncRel Y Z} {F : RTFuncRel X Y}
    {x : X.carrier} {z : Z.carrier} {d : A} :
    d ∈ (G.comp F).rel x z ↔ ∃ y : Y.carrier,
      (∃ u ∈ papp fstComb d, u ∈ F.rel x y) ∧ (∃ v ∈ papp sndComb d, v ∈ G.rel y z) := by rfl

/-- Relational composition respects `Entails` in both arguments. -/
theorem Entails.comp {F₁ F₂ : RTFuncRel X Y} {G₁ G₂ : RTFuncRel Y Z}
    (hG : G₁.Entails G₂) (hF : F₁.Entails F₂) : (G₁.comp F₁).Entails (G₂.comp F₂) := by
  rcases hF with ⟨rF, hrF, hF'⟩; rcases hG with ⟨rG, hrG, hG'⟩
  refine ⟨pairMapComb rF rG, pairMapComb_mem hrF hrG,
    fun x z _ ⟨y, ⟨u₁, hu₁, hFu₁⟩, ⟨v₁, hv₁, hGv₁⟩⟩ ↦ ?_⟩
  obtain ⟨u₂, hu₂, hFu₂⟩ := hF' x y u₁ hFu₁; obtain ⟨v₂, hv₂, hGv₂⟩ := hG' y z v₁ hGv₁
  exact ⟨pair u₂ v₂, mem_papp_pairMapComb hu₁ hv₁ hu₂ hv₂,
    ⟨y, ⟨u₂, by simp, hFu₂⟩, ⟨v₂, by simp, hGv₂⟩⟩⟩

/-- Left identity law up to symmetric entailment: `(id Y).comp F` is entailed by `F`. -/
theorem entails_id_comp (F : RTFuncRel X Y) : F.Entails ((RTFuncRel.id Y).comp F) :=
  ⟨pairSplitComb iComb F.strictRightComb,
    pairSplitComb_mem (iComb_mem A') F.strictRightComb_mem, fun _ y u hu ↦
      let ⟨q, hq, hqy⟩ := F.strict_right hu
      ⟨pair u q, mem_papp_pairSplitComb (by simp) hq,
        ⟨y, ⟨u, by simp, hu⟩, ⟨q, by simp, hqy⟩⟩⟩⟩

/-- Right identity law up to symmetric entailment: `F.comp (id X)` is entailed by `F`. -/
theorem entails_comp_id (F : RTFuncRel X Y) : F.Entails (F.comp (RTFuncRel.id X)) :=
  ⟨pairSplitComb F.strictLeftComb iComb,
    pairSplitComb_mem F.strictLeftComb_mem (iComb_mem A'), fun x _ u hu ↦
      let ⟨p, hp, hpx⟩ := F.strict_left hu
      ⟨pair p u, mem_papp_pairSplitComb hp (by simp),
        ⟨x, ⟨p, by simp, hpx⟩, ⟨u, by simp, hu⟩⟩⟩⟩

/-- Associativity of relational composition up to entailment. -/
theorem comp_assoc_entails {W : RTObj.{u, v₁} A'} (H : RTFuncRel Z W) (G : RTFuncRel Y Z)
    (F : RTFuncRel X Y) : ((H.comp G).comp F).Entails (H.comp (G.comp F)) := by
  let tGH : PCATerm A 1 := .app (.const sndComb) (.var 0)
  have htGH : tGH.ConstsIn A' := ⟨sndComb_mem A', trivial⟩
  refine ⟨abst₁ (.app (.app (.const pairComb)
    (.app (.app (.const pairComb) (.app (.const fstComb) (.var 0))) (.app (.const fstComb) tGH)))
    (.app (.const sndComb) tGH)),
    abst₁_mem ⟨⟨pairComb_mem A', ⟨pairComb_mem A', fstComb_mem A', trivial⟩,
      fstComb_mem A', htGH⟩, sndComb_mem A', htGH⟩,
    fun _ _ d ⟨y, ⟨u, hu, hFu⟩, ⟨dGH, hdGH, ⟨z, ⟨v, hv, hGv⟩, ⟨t, ht, hHt⟩⟩⟩⟩ ↦ ?_⟩
  have eGH := mem_eval_capp _ (mem_ev₁_0 d) hdGH
  exact ⟨pair (pair u v) t, mem_papp_abst₁ (mem_eval_pair_term
    (mem_eval_pair_term (mem_eval_capp _ (mem_ev₁_0 d) hu) (mem_eval_capp _ eGH hv))
    (mem_eval_capp _ eGH ht)),
    ⟨z, ⟨pair u v, by simp, ⟨y, ⟨u, by simp, hFu⟩, ⟨v, by simp, hGv⟩⟩⟩, ⟨t, by simp, hHt⟩⟩⟩

end RTFuncRel

/-- Morphisms in the relative realizability category $\mathsf{RT}(A, A')$, defined as entailment
equivalence classes of strict extensional functional relations `RTFuncRel X Y`. -/
@[expose] def RTHom {A : Type u} [PartialCombinatoryAlgebra A] (A' : ElementarySubPCA A)
    (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : Type (max u v w) :=
  Quotient (RTFuncRel.instSetoid X Y)

namespace RTHom

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} {Z : RTObj.{u, z} A'}

/-- Quotient projection sending a functional relation `F` to its morphism class `[F]`. -/
def mk (F : RTFuncRel X Y) : RTHom A' X Y := Quotient.mk (RTFuncRel.instSetoid X Y) F

@[simp, grind =] lemma mk_eq_mk_iff {F G : RTFuncRel X Y} :
    RTHom.mk F = RTHom.mk G ↔ F.Entails G := by exact ⟨Quotient.exact, fun h ↦ Quotient.sound h⟩

/-- Quotient induction principle for `RTHom A' X Y`. -/
@[elab_as_elim] theorem ind {motive : RTHom A' X Y → Prop}
    (mk : ∀ F : RTFuncRel X Y, motive (RTHom.mk F)) (f : RTHom A' X Y) : motive f :=
  Quotient.inductionOn f mk

/-- Binary quotient induction principle for `RTHom`. -/
@[elab_as_elim] theorem ind₂ {X₁ : RTObj.{u, v} A'} {Y₁ : RTObj.{u, w} A'}
    {X₂ : RTObj.{u, z} A'} {Y₂ : RTObj.{u, v₁} A'}
    {motive : RTHom A' X₁ Y₁ → RTHom A' X₂ Y₂ → Prop}
    (mk : ∀ (F : RTFuncRel X₁ Y₁) (G : RTFuncRel X₂ Y₂), motive (RTHom.mk F) (RTHom.mk G))
    (f : RTHom A' X₁ Y₁) (g : RTHom A' X₂ Y₂) : motive f g := Quotient.inductionOn₂ f g mk

/-- Ternary quotient induction principle for `RTHom`. -/
@[elab_as_elim] theorem ind₃ {W : RTObj.{u, v₁} A'}
    {motive : RTHom A' X Y → RTHom A' Y Z → RTHom A' Y W → Prop}
    (mk : ∀ (F : RTFuncRel X Y) (G₁ : RTFuncRel Y Z) (G₂ : RTFuncRel Y W),
      motive (RTHom.mk F) (RTHom.mk G₁) (RTHom.mk G₂))
    (f : RTHom A' X Y) (g₁ : RTHom A' Y Z) (g₂ : RTHom A' Y W) : motive f g₁ g₂ :=
  Quotient.inductionOn₃ f g₁ g₂ mk

/-- Lifts a map on `RTFuncRel X Y` invariant under `RTFuncRel.Entails` to `RTHom A' X Y`. -/
def lift {α : Sort*} (φ : RTFuncRel X Y → α)
    (hφ : ∀ F G : RTFuncRel X Y, F.Entails G → φ F = φ G) (f : RTHom A' X Y) : α :=
  Quotient.lift φ hφ f

@[simp, grind =] lemma lift_mk {α : Sort*} (φ : RTFuncRel X Y → α)
    (hφ : ∀ F G : RTFuncRel X Y, F.Entails G → φ F = φ G) (F : RTFuncRel X Y) :
    RTHom.lift φ hφ (RTHom.mk F) = φ F := by rfl

/-- Identity morphism on `X : RTObj A'`. -/
def id (X : RTObj.{u, v} A') : RTHom A' X X := RTHom.mk (RTFuncRel.id X)

lemma id_def (X : RTObj.{u, v} A') : RTHom.id X = RTHom.mk (RTFuncRel.id X) := by rfl

/-- Composition `g.comp f : RTHom A' X Z` of `f : RTHom A' X Y` and `g : RTHom A' Y Z`. -/
def comp (g : RTHom A' Y Z) (f : RTHom A' X Y) : RTHom A' X Z :=
  Quotient.lift₂ (fun G F ↦ RTHom.mk (G.comp F))
    (fun _ _ _ _ hG hF ↦ RTHom.mk_eq_mk_iff.mpr (RTFuncRel.Entails.comp hG hF)) g f

@[simp, grind =] lemma comp_mk (G : RTFuncRel Y Z) (F : RTFuncRel X Y) :
    (RTHom.mk G).comp (RTHom.mk F) = RTHom.mk (G.comp F) := by rfl

@[simp] theorem id_comp (f : RTHom A' X Y) : (RTHom.id Y).comp f = f :=
  RTHom.ind (fun F ↦ RTHom.mk_eq_mk_iff.mpr (RTFuncRel.entails_id_comp F).symm) f

@[simp] theorem comp_id (f : RTHom A' X Y) : f.comp (RTHom.id X) = f :=
  RTHom.ind (fun F ↦ RTHom.mk_eq_mk_iff.mpr (RTFuncRel.entails_comp_id F).symm) f

/-- Associativity of composition of morphisms in $\mathsf{RT}(A, A')$. -/
theorem comp_assoc {W : RTObj.{u, v₁} A'} (h : RTHom A' Z W) (g : RTHom A' Y Z)
    (f : RTHom A' X Y) : (h.comp g).comp f = h.comp (g.comp f) :=
  Quotient.inductionOn₃ h g f fun H G F ↦
    RTHom.mk_eq_mk_iff.mpr (RTFuncRel.comp_assoc_entails H G F)

end RTHom

namespace RTObj

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Category instance on `RTObj.{u, v} A'` with hom-sets `RTHom A' X Y`. -/
instance instCategory (A' : ElementarySubPCA A) :
    Category.{max u v} (RTObj.{u, v} A') where
  Hom X Y := RTHom A' X Y
  id X := RTHom.id X
  comp f g := g.comp f
  id_comp := RTHom.comp_id
  comp_id := RTHom.id_comp
  assoc f g h := (RTHom.comp_assoc h g f).symm

lemma cat_id_eq (X : RTObj.{u, v} A') : (𝟙 X : RTHom A' X X) = RTHom.id X := by rfl

lemma cat_comp_eq {X Y Z : RTObj.{u, v} A'} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : RTHom A' X Z) = g.comp f := by rfl

section BinaryProducts

variable {Z : RTObj.{u, z} A'} {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'}

/-- Binary product object $X \times Y$ in $\mathsf{RT}(A, A')$. -/
@[expose] def prodObj (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : RTObj.{u, max v w} A' where
  carrier := X.carrier × Y.carrier
  eqRel p p' := {r : A | (∃ a ∈ papp fstComb r, a ∈ X.eqRel p.1 p'.1) ∧
    (∃ b ∈ papp sndComb r, b ∈ Y.eqRel p.2 p'.2)}
  exists_symm := by
    refine ⟨pairMapComb X.symmComb Y.symmComb, pairMapComb_mem X.symmComb_mem Y.symmComb_mem,
      fun _ _ _ ⟨⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ ↦ ?_⟩
    obtain ⟨a', ha', ha'x⟩ := X.symm_eqRel hax; obtain ⟨b', hb', hb'y⟩ := Y.symm_eqRel hby
    exact ⟨pair a' b', mem_papp_pairMapComb ha hb ha' hb', ⟨a', by simp, ha'x⟩,
      ⟨b', by simp, hb'y⟩⟩
  exists_trans := by
    refine ⟨pairOp₂Comb X.transComb Y.transComb, pairOp₂Comb_mem X.transComb_mem Y.transComb_mem,
      fun _ _ _ _ _ ⟨⟨a₁, ha₁, hx₁⟩, ⟨b₁, hb₁, hy₁⟩⟩ ⟨⟨a₂, ha₂, hx₂⟩, ⟨b₂, hb₂, hy₂⟩⟩ ↦ ?_⟩
    obtain ⟨a₃, ha₃, hx₃⟩ := X.trans_eqRel hx₁ hx₂; obtain ⟨b₃, hb₃, hy₃⟩ := Y.trans_eqRel hy₁ hy₂
    exact ⟨pair a₃ b₃, mem_papp₂_pairOp₂Comb ha₁ ha₂ hb₁ hb₂ ha₃ hb₃,
      ⟨a₃, by simp, hx₃⟩, ⟨b₃, by simp, hy₃⟩⟩

@[simp, grind =] lemma mem_eqRel_prodObj_iff {p p' : X.carrier × Y.carrier} {r : A} :
    r ∈ (X.prodObj Y).eqRel p p' ↔
      (∃ a ∈ papp fstComb r, a ∈ X.eqRel p.1 p'.1) ∧
        (∃ b ∈ papp sndComb r, b ∈ Y.eqRel p.2 p'.2) := Iff.rfl

/-- Pairing realizers of `x =_X x'` and `y =_Y y'` realizes `(x, y) =_{X × Y} (x', y')`. -/
theorem pair_mem_eqRel_prodObj {x x' : X.carrier} {y y' : Y.carrier} {a b : A}
    (ha : a ∈ X.eqRel x x') (hb : b ∈ Y.eqRel y y') :
    pair a b ∈ (X.prodObj Y).eqRel (x, y) (x', y') :=
  ⟨⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩

/-- Functional relation representing the first projection $\pi_1 : X \times Y \to X$. -/
def fstFuncRel (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : RTFuncRel (X.prodObj Y) X where
  rel p x' := {r : A | (∃ a ∈ papp fstComb r, a ∈ X.eqRel p.1 x') ∧
    (∃ b ∈ papp sndComb r, b ∈ Y.extent p.2)}
  exists_strict_left := ⟨pairMapComb X.extentLeftComb iComb,
    pairMapComb_mem X.extentLeftComb_mem (iComb_mem A'),
    fun _ _ _ ⟨⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ ↦ by
      obtain ⟨a₀, ha₀, hax₀⟩ := X.extent_left_of_eqRel hax
      exact ⟨pair a₀ b, mem_papp_pairMapComb ha hb ha₀ (by simp),
        ⟨a₀, by simp, hax₀⟩, ⟨b, by simp, hby⟩⟩⟩
  exists_strict_right := ⟨bCombApp₂ X.extentRightComb fstComb,
    bCombApp₂_mem X.extentRightComb_mem (fstComb_mem A'), fun _ _ _ ⟨⟨a, ha, hax⟩, _⟩ ↦
      let ⟨q, hq, hqx⟩ := X.extent_right_of_eqRel hax; ⟨q, mem_papp_bCombApp₂ ha hq, hqx⟩⟩
  exists_extensional := by
    let cX := extTransSymmComb fstComb X.symmComb X.transComb
    have hcX : cX ∈ A' := extTransSymmComb_mem (fstComb_mem A') X.symmComb_mem X.transComb_mem
    refine ⟨abst₃ (.app (.app (.const pairComb)
      (.app (.app (.app (.const cX) (.var 0)) (.var 1)) (.var 2)))
      (.app (.const Y.extentRightComb) (.app (.const sndComb) (.var 0)))),
      abst₃_mem ⟨⟨pairComb_mem A', ⟨⟨hcX, trivial⟩, trivial⟩, trivial⟩,
        Y.extentRightComb_mem, sndComb_mem A', trivial⟩,
      fun _ _ _ _ e q r ⟨⟨ap, hap, hxp⟩, ⟨bp, hbp, hyp⟩⟩ hqx ⟨⟨ar, har, hxr⟩, _⟩ ↦ ?_⟩
    obtain ⟨ap', hap', hxp'⟩ := X.symm_eqRel hxp; obtain ⟨m, hm, hxm⟩ := X.trans_eqRel hxp' hxr
    obtain ⟨a', ha', hx'⟩ := X.trans_eqRel hxm hqx
    obtain ⟨b', hb', hy'⟩ := Y.extent_right_of_eqRel hyp
    exact ⟨pair a' b', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp₃ _ (mem_ev₃_0 e q r) (mem_ev₃_1 e q r) (mem_ev₃_2 e q r)
        (mem_papp₃_extTransSymmComb hap hap' har hm ha'))
      (mem_eval_capp _ (mem_eval_capp _ (mem_ev₃_0 e q r) hbp) hb')),
      ⟨a', by simp, hx'⟩, ⟨b', by simp, hy'⟩⟩
  exists_singleValued := ⟨projTransSymmComb fstComb X.symmComb X.transComb,
    projTransSymmComb_mem (fstComb_mem A') X.symmComb_mem X.transComb_mem,
    fun _ _ _ _ _ ⟨⟨a₁, ha₁, hx₁⟩, _⟩ ⟨⟨a₂, ha₂, hx₂⟩, _⟩ ↦ by
      obtain ⟨a₁', ha₁', hx₁'⟩ := X.symm_eqRel hx₁; obtain ⟨d, hd, hxd⟩ := X.trans_eqRel hx₁' hx₂
      exact ⟨d, mem_papp₂_projTransSymmComb ha₁ ha₂ ha₁' hd, hxd⟩⟩
  exists_total := ⟨iComb, iComb_mem A', fun p r hr ↦ ⟨p.1, r, by simp, hr⟩⟩

@[simp, grind =] lemma mem_rel_fstFuncRel_iff {p : X.carrier × Y.carrier} {x' : X.carrier} {r : A} :
    r ∈ (fstFuncRel X Y).rel p x' ↔ (∃ a ∈ papp fstComb r, a ∈ X.eqRel p.1 x') ∧
      (∃ b ∈ papp sndComb r, b ∈ Y.extent p.2) := by rfl

/-- Functional relation representing the second projection $\pi_2 : X \times Y \to Y$. -/
def sndFuncRel (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : RTFuncRel (X.prodObj Y) Y where
  rel p y' := {r : A | (∃ a ∈ papp fstComb r, a ∈ X.extent p.1) ∧
    (∃ b ∈ papp sndComb r, b ∈ Y.eqRel p.2 y')}
  exists_strict_left := ⟨pairMapComb iComb Y.extentLeftComb,
    pairMapComb_mem (iComb_mem A') Y.extentLeftComb_mem,
    fun _ _ _ ⟨⟨a, ha, hax⟩, ⟨b, hb, hby⟩⟩ ↦ by
      obtain ⟨b₀, hb₀, hby₀⟩ := Y.extent_left_of_eqRel hby
      exact ⟨pair a b₀, mem_papp_pairMapComb ha hb (by simp) hb₀,
        ⟨a, by simp, hax⟩, ⟨b₀, by simp, hby₀⟩⟩⟩
  exists_strict_right := ⟨bCombApp₂ Y.extentRightComb sndComb,
    bCombApp₂_mem Y.extentRightComb_mem (sndComb_mem A'), fun _ _ _ ⟨_, ⟨b, hb, hby⟩⟩ ↦
      let ⟨q, hq, hqy⟩ := Y.extent_right_of_eqRel hby; ⟨q, mem_papp_bCombApp₂ hb hq, hqy⟩⟩
  exists_extensional := by
    let cY := extTransSymmComb sndComb Y.symmComb Y.transComb
    have hcY : cY ∈ A' := extTransSymmComb_mem (sndComb_mem A') Y.symmComb_mem Y.transComb_mem
    refine ⟨abst₃ (.app (.app (.const pairComb)
      (.app (.const X.extentRightComb) (.app (.const fstComb) (.var 0))))
      (.app (.app (.app (.const cY) (.var 0)) (.var 1)) (.var 2))),
      abst₃_mem ⟨⟨pairComb_mem A', X.extentRightComb_mem, fstComb_mem A', trivial⟩,
        ⟨⟨hcY, trivial⟩, trivial⟩, trivial⟩,
      fun _ _ _ _ e q r ⟨⟨ap, hap, hxp⟩, ⟨bp, hbp, hyp⟩⟩ hqy ⟨_, ⟨br, hbr, hyr⟩⟩ ↦ ?_⟩
    obtain ⟨a', ha', hx'⟩ := X.extent_right_of_eqRel hxp
    obtain ⟨bp', hbp', hyp'⟩ := Y.symm_eqRel hyp; obtain ⟨m, hm, hym⟩ := Y.trans_eqRel hyp' hyr
    obtain ⟨b', hb', hy'⟩ := Y.trans_eqRel hym hqy
    exact ⟨pair a' b', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp _ (mem_eval_capp _ (mem_ev₃_0 e q r) hap) ha')
      (mem_eval_capp₃ _ (mem_ev₃_0 e q r) (mem_ev₃_1 e q r) (mem_ev₃_2 e q r)
        (mem_papp₃_extTransSymmComb hbp hbp' hbr hm hb'))),
      ⟨a', by simp, hx'⟩, ⟨b', by simp, hy'⟩⟩
  exists_singleValued := ⟨projTransSymmComb sndComb Y.symmComb Y.transComb,
    projTransSymmComb_mem (sndComb_mem A') Y.symmComb_mem Y.transComb_mem,
    fun _ _ _ _ _ ⟨_, ⟨b₁, hb₁, hy₁⟩⟩ ⟨_, ⟨b₂, hb₂, hy₂⟩⟩ ↦ by
      obtain ⟨b₁', hb₁', hy₁'⟩ := Y.symm_eqRel hy₁; obtain ⟨d, hd, hyd⟩ := Y.trans_eqRel hy₁' hy₂
      exact ⟨d, mem_papp₂_projTransSymmComb hb₁ hb₂ hb₁' hd, hyd⟩⟩
  exists_total := ⟨iComb, iComb_mem A', fun p r hr ↦ ⟨p.2, r, by simp, hr⟩⟩

@[simp, grind =] lemma mem_rel_sndFuncRel_iff {p : X.carrier × Y.carrier} {y' : Y.carrier} {r : A} :
    r ∈ (sndFuncRel X Y).rel p y' ↔ (∃ a ∈ papp fstComb r, a ∈ X.extent p.1) ∧
      (∃ b ∈ papp sndComb r, b ∈ Y.eqRel p.2 y') := by rfl

/-- Functional relation representing binary product pairing
$\langle F, G \rangle : Z \to X \times Y$. -/
def prodLiftFuncRel (F : RTFuncRel Z X) (G : RTFuncRel Z Y) : RTFuncRel Z (X.prodObj Y) where
  rel z₀ p := {r : A | (∃ u ∈ papp fstComb r, u ∈ F.rel z₀ p.1) ∧
    (∃ v ∈ papp sndComb r, v ∈ G.rel z₀ p.2)}
  exists_strict_left := ⟨bCombApp₂ F.strictLeftComb fstComb,
    bCombApp₂_mem F.strictLeftComb_mem (fstComb_mem A'), fun _ _ _ ⟨⟨u, hu, hFu⟩, _⟩ ↦
      let ⟨p, hp, hpz⟩ := F.strict_left hFu; ⟨p, mem_papp_bCombApp₂ hu hp, hpz⟩⟩
  exists_strict_right := ⟨pairMapComb F.strictRightComb G.strictRightComb,
    pairMapComb_mem F.strictRightComb_mem G.strictRightComb_mem,
    fun _ _ _ ⟨⟨u, hu, hFu⟩, ⟨v, hv, hGv⟩⟩ ↦ by
      obtain ⟨qx, hqx, hqx_mem⟩ := F.strict_right hFu
      obtain ⟨qy, hqy, hqy_mem⟩ := G.strict_right hGv
      exact ⟨pair qx qy, mem_papp_pairMapComb hu hv hqx hqy,
        ⟨qx, by simp, hqx_mem⟩, ⟨qy, by simp, hqy_mem⟩⟩⟩
  exists_extensional := by
    refine ⟨abst₃ (.app (.app (.const pairComb)
      (.app (.app (.app (.const F.extensionalComb) (.var 0)) (.app (.const fstComb) (.var 1)))
        (.app (.const fstComb) (.var 2))))
      (.app (.app (.app (.const G.extensionalComb) (.var 0)) (.app (.const sndComb) (.var 1)))
        (.app (.const sndComb) (.var 2)))),
      abst₃_mem ⟨⟨pairComb_mem A', ⟨⟨F.extensionalComb_mem, trivial⟩, fstComb_mem A', trivial⟩,
        fstComb_mem A', trivial⟩, ⟨⟨G.extensionalComb_mem, trivial⟩, sndComb_mem A', trivial⟩,
        sndComb_mem A', trivial⟩,
      fun _ _ _ _ pz q r hpz ⟨⟨qx, hqx, hqx_mem⟩, ⟨qy, hqy, hqy_mem⟩⟩
        ⟨⟨u, hu, hFu⟩, ⟨v, hv, hGv⟩⟩ ↦ ?_⟩
    obtain ⟨u', hu', hFu'⟩ := F.extensional hpz hqx_mem hFu
    obtain ⟨v', hv', hGv'⟩ := G.extensional hpz hqy_mem hGv
    exact ⟨pair u' v', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp₃ _ (mem_ev₃_0 pz q r)
        (mem_eval_capp _ (mem_ev₃_1 pz q r) hqx) (mem_eval_capp _ (mem_ev₃_2 pz q r) hu) hu')
      (mem_eval_capp₃ _ (mem_ev₃_0 pz q r)
        (mem_eval_capp _ (mem_ev₃_1 pz q r) hqy) (mem_eval_capp _ (mem_ev₃_2 pz q r) hv) hv')),
      ⟨u', by simp, hFu'⟩, ⟨v', by simp, hGv'⟩⟩
  exists_singleValued := ⟨pairOp₂Comb F.singleValuedComb G.singleValuedComb,
    pairOp₂Comb_mem F.singleValuedComb_mem G.singleValuedComb_mem,
    fun _ _ _ _ _ ⟨⟨u₁, hu₁, hFu₁⟩, ⟨v₁, hv₁, hGv₁⟩⟩ ⟨⟨u₂, hu₂, hFu₂⟩, ⟨v₂, hv₂, hGv₂⟩⟩ ↦ by
      obtain ⟨qx, hqx, hqx_mem⟩ := F.singleValued hFu₁ hFu₂
      obtain ⟨qy, hqy, hqy_mem⟩ := G.singleValued hGv₁ hGv₂
      exact ⟨pair qx qy, mem_papp₂_pairOp₂Comb hu₁ hu₂ hv₁ hv₂ hqx hqy,
        ⟨qx, by simp, hqx_mem⟩, ⟨qy, by simp, hqy_mem⟩⟩⟩
  exists_total := ⟨pairSplitComb F.totalComb G.totalComb,
    pairSplitComb_mem F.totalComb_mem G.totalComb_mem, fun _ _ hpz ↦ by
      obtain ⟨x, u, hu, hFu⟩ := F.total hpz; obtain ⟨y, v, hv, hGv⟩ := G.total hpz
      exact ⟨(x, y), pair u v, mem_papp_pairSplitComb hu hv,
        ⟨u, by simp, hFu⟩, ⟨v, by simp, hGv⟩⟩⟩

@[simp, grind =] lemma mem_rel_prodLiftFuncRel_iff {F : RTFuncRel Z X} {G : RTFuncRel Z Y}
    {z₀ : Z.carrier} {p : X.carrier × Y.carrier} {r : A} :
    r ∈ (prodLiftFuncRel F G).rel z₀ p ↔ (∃ u ∈ papp fstComb r, u ∈ F.rel z₀ p.1) ∧
      (∃ v ∈ papp sndComb r, v ∈ G.rel z₀ p.2) := by rfl

/-- First projection morphism $\pi_1 : X \times Y \to X$ in $\mathsf{RT}(A, A')$. -/
def fstRTHom (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : RTHom A' (X.prodObj Y) X :=
  RTHom.mk (fstFuncRel X Y)

lemma fstRTHom_def (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') :
    fstRTHom X Y = RTHom.mk (fstFuncRel X Y) := by rfl

/-- Second projection morphism $\pi_2 : X \times Y \to Y$ in $\mathsf{RT}(A, A')$. -/
def sndRTHom (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') : RTHom A' (X.prodObj Y) Y :=
  RTHom.mk (sndFuncRel X Y)

lemma sndRTHom_def (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') :
    sndRTHom X Y = RTHom.mk (sndFuncRel X Y) := by rfl

/-- Universal binary product pairing $\langle f, g \rangle : Z \to X \times Y$ in
$\mathsf{RT}(A, A')$. -/
def prodLiftRTHom (f : RTHom A' Z X) (g : RTHom A' Z Y) : RTHom A' Z (X.prodObj Y) :=
  Quotient.lift₂ (fun F G ↦ RTHom.mk (prodLiftFuncRel F G))
    (fun _ _ _ _ hF hG ↦ RTHom.mk_eq_mk_iff.mpr <| by
      rcases hF with ⟨rF, hrF, hF'⟩; rcases hG with ⟨rG, hrG, hG'⟩
      refine ⟨pairMapComb rF rG, pairMapComb_mem hrF hrG,
        fun z₀ p _ ⟨⟨u₁, hu₁, hFu₁⟩, ⟨v₁, hv₁, hGv₁⟩⟩ ↦ ?_⟩
      obtain ⟨u₂, hu₂, hFu₂⟩ := hF' z₀ p.1 u₁ hFu₁; obtain ⟨v₂, hv₂, hGv₂⟩ := hG' z₀ p.2 v₁ hGv₁
      exact ⟨pair u₂ v₂, mem_papp_pairMapComb hu₁ hv₁ hu₂ hv₂,
        ⟨u₂, by simp, hFu₂⟩, ⟨v₂, by simp, hGv₂⟩⟩) f g

@[simp, grind =] lemma prodLiftRTHom_mk (F : RTFuncRel Z X) (G : RTFuncRel Z Y) :
    prodLiftRTHom (RTHom.mk F) (RTHom.mk G) = RTHom.mk (prodLiftFuncRel F G) := by rfl

private def projLiftCancelComb (proj ext sl : A) : A :=
  let tU : PCATerm A 1 := .app (.const proj) (.app (.const fstComb) (.var 0))
  abst₁ (.app (.app (.app (.const ext) (.app (.const sl) tU))
    (.app (.const proj) (.app (.const sndComb) (.var 0)))) tU)

private lemma projLiftCancelComb_mem {proj ext sl : A}
    (hp : proj ∈ A') (he : ext ∈ A') (hs : sl ∈ A') : projLiftCancelComb proj ext sl ∈ A' :=
  let htU : (PCATerm.app (.const proj) (.app (.const fstComb) (.var (0 : Fin 1)))).ConstsIn A' :=
    ⟨hp, fstComb_mem A', trivial⟩
  abst₁_mem ⟨⟨⟨he, hs, htU⟩, hp, sndComb_mem A', trivial⟩, htU⟩

private lemma mem_papp_projLiftCancelComb {proj ext sl d r s u pz a u' : A}
    (hr : r ∈ papp fstComb d) (hu : u ∈ papp proj r) (hpz : pz ∈ papp sl u)
    (hs : s ∈ papp sndComb d) (ha : a ∈ papp proj s) (hu' : u' ∈ papp₃ ext pz a u) :
    u' ∈ papp (projLiftCancelComb proj ext sl) d :=
  let eU := mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 d) hr) hu
  mem_papp_abst₁ (mem_eval_capp₃ _ (mem_eval_capp _ eU hpz)
    (mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 d) hs) ha) eU hu')

@[simp] theorem fstRTHom_comp_prodLiftRTHom (f : RTHom A' Z X) (g : RTHom A' Z Y) :
    (fstRTHom X Y).comp (prodLiftRTHom f g) = f :=
  RTHom.ind₂ (fun F G ↦ RTHom.mk_eq_mk_iff.mpr
    ⟨projLiftCancelComb fstComb F.extensionalComb F.strictLeftComb,
      projLiftCancelComb_mem (fstComb_mem A') F.extensionalComb_mem F.strictLeftComb_mem,
      fun _ _ _ ⟨_, ⟨_, hr, ⟨_, hu, hFu⟩, _⟩, ⟨_, hs, ⟨_, ha, hax⟩, _⟩⟩ ↦ by
        obtain ⟨pz, hpz, hpz_mem⟩ := F.strict_left hFu
        obtain ⟨u', hu', hFu'⟩ := F.extensional hpz_mem hax hFu
        exact ⟨u', mem_papp_projLiftCancelComb hr hu hpz hs ha hu', hFu'⟩⟩) f g

@[simp] theorem sndRTHom_comp_prodLiftRTHom (f : RTHom A' Z X) (g : RTHom A' Z Y) :
    (sndRTHom X Y).comp (prodLiftRTHom f g) = g :=
  RTHom.ind₂ (fun F G ↦ RTHom.mk_eq_mk_iff.mpr
    ⟨projLiftCancelComb sndComb G.extensionalComb G.strictLeftComb,
      projLiftCancelComb_mem (sndComb_mem A') G.extensionalComb_mem G.strictLeftComb_mem,
      fun _ _ _ ⟨_, ⟨_, hr, _, ⟨_, hv, hGv⟩⟩, ⟨_, hs, _, ⟨_, hb, hby⟩⟩⟩ ↦ by
        obtain ⟨pz, hpz, hpz_mem⟩ := G.strict_left hGv
        obtain ⟨v', hv', hGv'⟩ := G.extensional hpz_mem hby hGv
        exact ⟨v', mem_papp_projLiftCancelComb hr hv hpz hs hb hv', hGv'⟩⟩) f g

@[simp] theorem prodLiftRTHom_fst_snd (h : RTHom A' Z (X.prodObj Y)) :
    prodLiftRTHom ((fstRTHom X Y).comp h) ((sndRTHom X Y).comp h) = h :=
  RTHom.ind (fun H ↦ RTHom.mk_eq_mk_iff.mpr <| RTFuncRel.Entails.symm <| by
    let cP := pairSplitComb iComb H.strictRightComb
    refine ⟨pairSplitComb cP cP,
      pairSplitComb_mem (pairSplitComb_mem (iComb_mem A') H.strictRightComb_mem)
        (pairSplitComb_mem (iComb_mem A') H.strictRightComb_mem), fun _ p u hu ↦ ?_⟩
    obtain ⟨qp, hqp, hqp_mem⟩ := H.strict_right hu
    have hPair : pair u qp ∈ papp cP u := mem_papp_pairSplitComb (by simp) hqp
    exact ⟨pair (pair u qp) (pair u qp), mem_papp_pairSplitComb hPair hPair,
      ⟨pair u qp, by simp, ⟨p, ⟨u, by simp, hu⟩, ⟨qp, by simp, hqp_mem⟩⟩⟩,
      ⟨pair u qp, by simp, ⟨p, ⟨u, by simp, hu⟩, ⟨qp, by simp, hqp_mem⟩⟩⟩⟩) h

/-- Universal binary product equivalence
$\mathrm{Hom}(Z, X \times Y) \simeq \mathrm{Hom}(Z, X) \times \mathrm{Hom}(Z, Y)$ in
$\mathsf{RT}(A, A')$. -/
def prodHomEquiv (Z : RTObj.{u, z} A') (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') :
    RTHom A' Z (X.prodObj Y) ≃ RTHom A' Z X × RTHom A' Z Y :=
  ⟨fun h ↦ ((fstRTHom X Y).comp h, (sndRTHom X Y).comp h), fun fg ↦ prodLiftRTHom fg.1 fg.2,
    prodLiftRTHom_fst_snd,
    fun _ ↦ Prod.ext (fstRTHom_comp_prodLiftRTHom _ _) (sndRTHom_comp_prodLiftRTHom _ _)⟩

@[simp, grind =] lemma prodHomEquiv_apply (h : RTHom A' Z (X.prodObj Y)) :
    prodHomEquiv Z X Y h = ((fstRTHom X Y).comp h, (sndRTHom X Y).comp h) := by rfl

@[simp, grind =] lemma prodHomEquiv_symm_apply (fg : RTHom A' Z X × RTHom A' Z Y) :
    (prodHomEquiv Z X Y).symm fg = prodLiftRTHom fg.1 fg.2 := by rfl

/-- Functorial action $f \times g : X_1 \times Y_1 \to X_2 \times Y_2$ of `prodObj` on
morphisms. -/
def prodMapRTHom {X₁ : RTObj.{u, v} A'} {X₂ : RTObj.{u, w} A'}
    {Y₁ : RTObj.{u, z} A'} {Y₂ : RTObj.{u, v₁} A'}
    (f : RTHom A' X₁ X₂) (g : RTHom A' Y₁ Y₂) : RTHom A' (X₁.prodObj Y₁) (X₂.prodObj Y₂) :=
  prodLiftRTHom (f.comp (fstRTHom X₁ Y₁)) (g.comp (sndRTHom X₁ Y₁))

lemma prodMapRTHom_def {X₁ : RTObj.{u, v} A'} {X₂ : RTObj.{u, w} A'}
    {Y₁ : RTObj.{u, z} A'} {Y₂ : RTObj.{u, v₁} A'}
    (f : RTHom A' X₁ X₂) (g : RTHom A' Y₁ Y₂) :
    prodMapRTHom f g = prodLiftRTHom (f.comp (fstRTHom X₁ Y₁)) (g.comp (sndRTHom X₁ Y₁)) := by rfl

@[simp] theorem prodMapRTHom_id (X : RTObj.{u, v} A') (Y : RTObj.{u, w} A') :
    prodMapRTHom (RTHom.id X) (RTHom.id Y) = RTHom.id (X.prodObj Y) := by
  rw [prodMapRTHom_def, RTHom.id_comp, RTHom.id_comp]
  simpa only [RTHom.comp_id] using prodLiftRTHom_fst_snd (RTHom.id (X.prodObj Y))

/-- Composition law for `prodMapRTHom` on binary product objects. -/
theorem prodMapRTHom_comp {X₁ : RTObj.{u, v} A'} {X₂ : RTObj.{u, w} A'} {X₃ : RTObj.{u, z} A'}
    {Y₁ : RTObj.{u, v₁} A'} {Y₂ : RTObj.{u, v₂} A'} {Y₃ : RTObj.{u, v₃} A'}
    (f₂ : RTHom A' X₂ X₃) (f₁ : RTHom A' X₁ X₂) (g₂ : RTHom A' Y₂ Y₃) (g₁ : RTHom A' Y₁ Y₂) :
    (prodMapRTHom f₂ g₂).comp (prodMapRTHom f₁ g₁) = prodMapRTHom (f₂.comp f₁) (g₂.comp g₁) := by
  apply (prodHomEquiv (X₁.prodObj Y₁) X₃ Y₃).injective
  ext
  · simp only [prodHomEquiv_apply, prodMapRTHom_def]
    rw [← RTHom.comp_assoc, fstRTHom_comp_prodLiftRTHom, RTHom.comp_assoc,
      fstRTHom_comp_prodLiftRTHom, fstRTHom_comp_prodLiftRTHom, RTHom.comp_assoc]
  · simp only [prodHomEquiv_apply, prodMapRTHom_def]
    rw [← RTHom.comp_assoc, sndRTHom_comp_prodLiftRTHom, RTHom.comp_assoc,
      sndRTHom_comp_prodLiftRTHom, sndRTHom_comp_prodLiftRTHom, RTHom.comp_assoc]

end BinaryProducts

end RTObj

end Realizability
end
