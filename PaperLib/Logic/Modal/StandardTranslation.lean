/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.NeighborhoodModal.UltrafilterExtension
public import PaperLib.ModelTheory.Saturation.Basic

/-!
# First-Order Kripke Correspondence, Standard Translation, and Saturation Bridges

This module develops the first-order correspondence languages, canonical structure bijections,
classical standard translations, and saturation preservation bridges for both unimodal and
multimodal propositional Kripke semantics, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.kripkeLanguage`, `PaperLib.FirstOrder.Language.kripkePropRel`,
  `PaperLib.FirstOrder.Language.kripkeAccRel`,
  `PaperLib.FirstOrder.Language.instIsRelationalKripkeLanguage`: purely relational unimodal
  first-order correspondence signature $\mathcal{L}_{\mathrm{Kr}}(K)$.
- `PaperLib.SetRel.toKripkeStructure`, `PaperLib.SetRel.ofKripkeStructure`,
  `PaperLib.SetRel.equivKripkeStructure`, `PaperLib.Digraph.equivKripkeStructure`: canonical
  bijections between relational / directed-graph Kripke models and
  $\mathcal{L}_{\mathrm{Kr}}(K)$-structures.
- `PaperLib.ModalFormula.standardTranslation`: unimodal standard translation
  $\mathrm{ST}_x(\varphi)$ over arbitrary free-variable types.
- `PaperLib.FirstOrder.Language.multiFrameLanguage`,
  `PaperLib.FirstOrder.Language.multiKripkeLanguage`,
  `PaperLib.FirstOrder.Language.frameToKripkeLHom`: multimodal frame and model correspondence
  signatures $\mathcal{L}_{\mathrm{Fr}}(I)$ and $\mathcal{L}_{\mathrm{Kr}}(I, P)$ and the
  canonical expansion homomorphism between them.
- `PaperLib.MultiModal.toFrameStructure`, `PaperLib.MultiModal.ofFrameStructure`,
  `PaperLib.MultiModal.equivFrameStructure`, `PaperLib.MultiModal.KripkeFrame.toStructure`,
  `PaperLib.MultiModal.toKripkeStructure`, `PaperLib.MultiModal.ofKripkeStructure`,
  `PaperLib.MultiModal.equivKripkeStructure`: canonical bijections for multimodal Kripke frames and
  models.
- `PaperLib.MultiModal.Formula.standardTranslation`: multimodal standard translation
  $\mathrm{ST}_x(\varphi)$ into $\mathcal{L}_{\mathrm{Kr}}(I, P)$.

## Main results

- `PaperLib.FirstOrder.Language.realize_all_toBoundedFormula1`: universal-quantifier realization
  bridge for `FirstOrder.Language.toBoundedFormula1`.
- `PaperLib.SetRel.realize_standardTranslation_iff`,
  `PaperLib.SetRel.satisfies_iff_realize_standardTranslation`,
  `PaperLib.SetRel.satisfies_iff_realize_standardTranslation_unit`,
  `PaperLib.Digraph.satisfies_iff_realize_standardTranslation_unit`,
  `PaperLib.ModalFormula.modalEquiv_iff_forall_realize_standardTranslation`: adequacy of the
  unimodal standard translation and first-order characterization of modal equivalence.
- `PaperLib.FirstOrder.Language.IsLambdaSaturated.of_lhom`: pullback of $\lambda$-saturation
  along first-order language expansions.
- `PaperLib.MultiModal.Formula.realize_standardTranslation_iff`,
  `PaperLib.MultiModal.Formula.kripkeSatisfies_iff_realize_standardTranslation`,
  `PaperLib.MultiModal.Formula.kripkeSatisfies_iff_realize_standardTranslation_unit`: adequacy of
  the multimodal standard translation.
- `PaperLib.MultiModal.IsKripkeModallySaturated.of_isLambdaSaturated_aleph0`,
  `PaperLib.MultiModal.IsKripkeModallySaturated.sigma`,
  `PaperLib.MultiModal.IsKripkeModallySaturated.induce`: $\aleph_0$-saturation implies modal
  saturation, and preservation under disjoint unions and upward-closed generated submodels.

## References

- P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical
  Computer Science 53, Cambridge University Press, 2001, doi:10.1017/cbo9781107050884.
- H. Andréka, J. van Benthem, and I. Németi, *Back and Forth Between Modal Logic and Classical
  Logic*, Logic J. IGPL 3 (1995), 685–720, doi:10.1093/jigpal/3.5.685.
- V. Goranko and M. Otto, *Model theory of modal logic*, in *Handbook of Modal Logic*,
  Studies in Logic and Practical Reasoning, Elsevier, 2007, 249–329,
  doi:10.1016/s1570-2464(07)80008-5.
- J. van Benthem, *Modal Frame Classes Revisited*, Fundamenta Informaticae 18 (1993), 303–317,
  doi:10.3233/fi-1993-182-416.
- W. Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0-521-58713-1.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, Cambridge
  University Press, 2012, doi:10.1017/cbo9781139015417.
* Zalán Molnár, *Ultrafilter extensions of bounded graphs are elementary*, arXiv:2405.17101
  (2024) (source licensed under CC BY 4.0).

## Tags

modal logic, standard translation, Kripke frame, first-order correspondence, modal saturation
-/

public section

section UnimodalStandardTranslation

open FirstOrder FirstOrder.Language SetRel Digraph ModalFormula

/- Explicit universe variables keep `K : Type u`, `α : Type v`, and `Wᵢ : Type wᵢ` independent. -/
universe u v w w₁ w₂

namespace PaperLib

namespace FirstOrder.Language

/-- First-order Kripke correspondence signature $\mathcal{L}_{\mathrm{Kr}}(K)$ over a
propositional-variable type $K$, with no function symbols, unary relation symbols indexed by $K$
(for atomic valuations), and a single binary relation symbol `PUnit.unit` (for accessibility). -/
@[expose]
def kripkeLanguage (K : Type u) : FirstOrder.Language.{0, u} where
  Functions := fun _ ↦ PEmpty
  Relations | 1 => K | 2 => PUnit.{u + 1} | _ => PEmpty.{u + 1}

/-- Definitional expansion of `PaperLib.FirstOrder.Language.kripkeLanguage`. -/
lemma kripkeLanguage_def (K : Type u) :
    kripkeLanguage K =
      { Functions := fun _ ↦ PEmpty
        Relations := fun | 1 => K | 2 => PUnit.{u + 1} | _ => PEmpty.{u + 1} } := rfl

/-- `PaperLib.FirstOrder.Language.kripkeLanguage` has no $n$-ary function symbols (`PEmpty`) for
any $n$. -/
@[simp, grind =]
theorem kripkeLanguage_functions (K : Type u) (n : ℕ) :
    (kripkeLanguage K).Functions n = PEmpty := rfl

/-- Unary relation symbols of `PaperLib.FirstOrder.Language.kripkeLanguage` are indexed by $K$. -/
@[simp, grind =]
theorem kripkeLanguage_relations_one (K : Type u) :
    (kripkeLanguage K).Relations 1 = K := rfl

/-- Binary relation symbols of `PaperLib.FirstOrder.Language.kripkeLanguage` form `PUnit.{u + 1}`.
-/
@[simp, grind =]
theorem kripkeLanguage_relations_two (K : Type u) :
    (kripkeLanguage K).Relations 2 = PUnit.{u + 1} := rfl

/-- Unary atomic-valuation relation symbol $P_k$ in `(kripkeLanguage K).Relations 1` corresponding
to a propositional variable $k \in K$. -/
abbrev kripkePropRel {K : Type u} (k : K) : (kripkeLanguage K).Relations 1 := k

/-- Binary accessibility relation symbol $E$ in `(kripkeLanguage K).Relations 2`. -/
abbrev kripkeAccRel (K : Type u) : (kripkeLanguage K).Relations 2 := PUnit.unit

/-- The first-order Kripke correspondence language has no function symbols. -/
@[expose]
instance instIsRelationalKripkeLanguage (K : Type u) : (kripkeLanguage K).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Universal-quantifier companion to `FirstOrder.Language.realize_ex_toBoundedFormula1`: realizing
`(toBoundedFormula1 φ).all` at $v$ is equivalent to realizing $\varphi$ at $(v, x)$ for every $x$.
-/
@[simp, grind =]
theorem realize_all_toBoundedFormula1 {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {I : Type*} (φ : L.Formula (I ⊕ Unit)) (v : I → M) :
    Formula.Realize (toBoundedFormula1 φ).all v ↔
      ∀ x : M, φ.Realize (Sum.elim v (fun _ : Unit ↦ x)) := by
  simp only [Formula.Realize, BoundedFormula.realize_all, Nat.succ_eq_add_one, Nat.reduceAdd,
    realize_toBoundedFormula1, Fin.snoc, Fin.isValue, Fin.val_eq_zero, lt_self_iff_false,
    ↓reduceDIte, Fin.reduceLast, cast_eq]

end FirstOrder.Language

namespace SetRel

variable {K : Type u} {W : Type w}

/-- Canonical first-order `(kripkeLanguage K)`-structure $\mathbf{S}_{R, V}$ on $W$ associated to
an accessibility relation `R : SetRel W W` and atomic valuation `V : K → Set W`, interpreting each
unary relation symbol $P_k$ ($k \in K$) as `V k` and the binary relation symbol $E$ as `R`. -/
@[expose, instance_reducible]
def toKripkeStructure (R : SetRel W W) (V : K → Set W) :
    (FirstOrder.Language.kripkeLanguage K).Structure W where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 1, k => xs 0 ∈ V k | 2, PUnit.unit => (xs 0, xs 1) ∈ R
    | 0, r => r.elim | _ + 3, r => r.elim

/-- Definitional expansion of `PaperLib.SetRel.toKripkeStructure`. -/
lemma toKripkeStructure_def (R : SetRel W W) (V : K → Set W) :
    toKripkeStructure R V =
      { funMap := fun f ↦ f.elim
        RelMap := fun {n} r xs ↦ match n, r with
          | 1, k => xs 0 ∈ V k | 2, PUnit.unit => (xs 0, xs 1) ∈ R
          | 0, r => r.elim | _ + 3, r => r.elim } := rfl

/-- Unary relation interpretation in `PaperLib.SetRel.toKripkeStructure` evaluates atomic
valuation. -/
@[simp]
theorem toKripkeStructure_relMap_one (R : SetRel W W) (V : K → Set W) (k : K)
    (xs : Fin 1 → W) :
    @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W (toKripkeStructure R V) 1
        (FirstOrder.Language.kripkePropRel k) xs ↔
      xs 0 ∈ V k := Iff.rfl

/-- Binary relation interpretation in `PaperLib.SetRel.toKripkeStructure` evaluates Kripke
accessibility. -/
@[simp]
theorem toKripkeStructure_relMap_two (R : SetRel W W) (V : K → Set W)
    (u : (FirstOrder.Language.kripkeLanguage K).Relations 2) (xs : Fin 2 → W) :
    @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W (toKripkeStructure R V) 2 u xs ↔
      (xs 0, xs 1) ∈ R := by
  cases u
  rfl

/-- Inverse construction recovering the accessibility relation and valuation
`(R_S, V_S) : SetRel W W × (K → Set W)` from any first-order `(kripkeLanguage K)`-structure $S$ on
$W$. -/
@[expose]
def ofKripkeStructure (S : (FirstOrder.Language.kripkeLanguage K).Structure W) :
    SetRel W W × (K → Set W) :=
  ({p |
      @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W S 2
        (FirstOrder.Language.kripkeAccRel K) (Fin.cases p.1 (fun _ ↦ p.2))},
    fun k ↦
      {w |
        @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W S 1
          (FirstOrder.Language.kripkePropRel k) (fun _ ↦ w)})

/-- Definitional expansion of `PaperLib.SetRel.ofKripkeStructure`. -/
lemma ofKripkeStructure_def (S : (FirstOrder.Language.kripkeLanguage K).Structure W) :
    ofKripkeStructure S =
      ({p |
          @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W S 2
            (FirstOrder.Language.kripkeAccRel K) (Fin.cases p.1 (fun _ ↦ p.2))},
        fun k ↦
          {w |
            @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W S 1
              (FirstOrder.Language.kripkePropRel k) (fun _ ↦ w)}) :=
  rfl

/-- Accessibility membership in `(PaperLib.SetRel.ofKripkeStructure S).1` coincides with the binary
`FirstOrder.Language.Structure.RelMap` of $S$. -/
@[simp, grind =]
theorem mem_ofKripkeStructure_fst (S : (FirstOrder.Language.kripkeLanguage K).Structure W)
    (w v : W) :
    (w, v) ∈ (ofKripkeStructure S).1 ↔
      @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W S 2
        (FirstOrder.Language.kripkeAccRel K) (Fin.cases w (fun _ ↦ v)) :=
  Iff.rfl

/-- Valuation membership in `(PaperLib.SetRel.ofKripkeStructure S).2` coincides with the unary
`FirstOrder.Language.Structure.RelMap` of $S$. -/
@[simp, grind =]
theorem mem_ofKripkeStructure_snd (S : (FirstOrder.Language.kripkeLanguage K).Structure W) (k : K)
    (w : W) :
    w ∈ (ofKripkeStructure S).2 k ↔
      @Structure.RelMap (FirstOrder.Language.kripkeLanguage K) W S 1
        (FirstOrder.Language.kripkePropRel k) (fun _ ↦ w) := Iff.rfl

/-- Recovering `(R, V)` from `toKripkeStructure R V` via `PaperLib.SetRel.ofKripkeStructure` yields
`(R, V)`. -/
@[simp]
theorem ofKripkeStructure_toKripkeStructure (R : SetRel W W) (V : K → Set W) :
    ofKripkeStructure (toKripkeStructure R V) = (R, V) := rfl

/-- Converting `PaperLib.SetRel.ofKripkeStructure S` back to a first-order structure yields $S$.
-/
@[simp, grind =]
theorem toKripkeStructure_ofKripkeStructure
    (S : (FirstOrder.Language.kripkeLanguage K).Structure W) :
    toKripkeStructure (ofKripkeStructure S).1 (ofKripkeStructure S).2 = S := by
  ext n f xs
  · exact f.elim
  · match n, f with
    | 0, r => exact r.elim
    | 1, k =>
      have hxs : (fun _ : Fin 1 ↦ xs 0) = xs :=
        funext fun i ↦ congr_arg xs (Subsingleton.elim 0 i)
      exact (mem_ofKripkeStructure_snd S k (xs 0)).trans (by rw [hxs])
    | 2, PUnit.unit =>
      have hxs : Fin.cases (xs 0) (fun _ : Fin 1 ↦ xs 1) = xs := by
        ext i
        refine Fin.cases rfl (fun j ↦ ?_) i
        rw [Subsingleton.elim j 0]
        rfl
      exact (mem_ofKripkeStructure_fst S (xs 0) (xs 1)).trans (by rw [hxs])
    | _ + 3, r => exact r.elim

variable (K W) in
/-- Canonical bijection between pairs `(R, V) : SetRel W W × (K → Set W)` on $W$ and first-order
structures over `PaperLib.FirstOrder.Language.kripkeLanguage K` on $W$. -/
@[expose]
def equivKripkeStructure :
    SetRel W W × (K → Set W) ≃ (FirstOrder.Language.kripkeLanguage K).Structure W where
  toFun p := toKripkeStructure p.1 p.2
  invFun := ofKripkeStructure
  left_inv p := ofKripkeStructure_toKripkeStructure p.1 p.2
  right_inv := toKripkeStructure_ofKripkeStructure

/-- Forward evaluation of `PaperLib.SetRel.equivKripkeStructure` unfolds to
`PaperLib.SetRel.toKripkeStructure`. -/
@[simp, grind =]
theorem equivKripkeStructure_apply (p : SetRel W W × (K → Set W)) :
    equivKripkeStructure K W p = toKripkeStructure p.1 p.2 := rfl

/-- Inverse evaluation of `PaperLib.SetRel.equivKripkeStructure` unfolds to
`PaperLib.SetRel.ofKripkeStructure`. -/
@[simp, grind =]
theorem equivKripkeStructure_symm_apply
    (S : (FirstOrder.Language.kripkeLanguage K).Structure W) :
    (equivKripkeStructure K W).symm S = ofKripkeStructure S := rfl

end SetRel

namespace Digraph

variable {K : Type u} {W : Type w}

variable (K W) in
/-- Canonical bijection between pairs `(G, V) : Digraph W × (K → Set W)` on $W$ and first-order
structures over `PaperLib.FirstOrder.Language.kripkeLanguage K` on $W$, obtained by composing
`Digraph.equivSetRel` with `PaperLib.SetRel.equivKripkeStructure`. -/
@[expose]
def equivKripkeStructure :
    Digraph W × (K → Set W) ≃ (FirstOrder.Language.kripkeLanguage K).Structure W :=
  (Equiv.prodCongr (equivSetRel W).toEquiv (Equiv.refl (K → Set W))).trans
    (SetRel.equivKripkeStructure K W)

variable (K W) in
/-- Definitional expansion of `PaperLib.Digraph.equivKripkeStructure` via `Digraph.equivSetRel`
and `PaperLib.SetRel.equivKripkeStructure`. -/
lemma equivKripkeStructure_def :
    equivKripkeStructure K W =
      (Equiv.prodCongr (equivSetRel W).toEquiv (Equiv.refl (K → Set W))).trans
        (SetRel.equivKripkeStructure K W) := rfl

/-- Forward evaluation of `PaperLib.Digraph.equivKripkeStructure` sends `(G, V)` to
`PaperLib.SetRel.toKripkeStructure G.toSetRel V`. -/
@[simp, grind =]
theorem equivKripkeStructure_apply (p : Digraph W × (K → Set W)) :
    equivKripkeStructure K W p = SetRel.toKripkeStructure p.1.toSetRel p.2 := rfl

/-- Inverse evaluation of `PaperLib.Digraph.equivKripkeStructure` recovers
`(Digraph.ofSetRel (SetRel.ofKripkeStructure S).1, (SetRel.ofKripkeStructure S).2)`. -/
@[simp, grind =]
theorem equivKripkeStructure_symm_apply
    (S : (FirstOrder.Language.kripkeLanguage K).Structure W) :
    (equivKripkeStructure K W).symm S =
      (ofSetRel (SetRel.ofKripkeStructure S).1, (SetRel.ofKripkeStructure S).2) := rfl

end Digraph

namespace ModalFormula

/-- Classical standard translation $\mathrm{ST}_x(\varphi)$ of a modal formula $\varphi$ at a free
variable $x : \alpha$ into a first-order formula of
`PaperLib.FirstOrder.Language.kripkeLanguage K`. -/
@[expose]
def standardTranslation {K : Type u} :
    ∀ {α : Type v}, α → ModalFormula K → (FirstOrder.Language.kripkeLanguage K).Formula α
  | _, x, .var k => (FirstOrder.Language.kripkePropRel k).formula₁ (.var x)
  | _, _, .top => ⊤
  | _, _, .bot => ⊥
  | _, x, .and φ ψ => standardTranslation x φ ⊓ standardTranslation x ψ
  | _, x, .or φ ψ => standardTranslation x φ ⊔ standardTranslation x ψ
  | _, x, .neg φ => ∼(standardTranslation x φ)
  | _, x, .box φ =>
    (toBoundedFormula1
      (((FirstOrder.Language.kripkeAccRel K).formula₂ (.var (Sum.inl x)) (.var (Sum.inr ()))).imp
        (standardTranslation (Sum.inr ()) φ))).all
  | _, x, .dia φ =>
    (toBoundedFormula1
      ((FirstOrder.Language.kripkeAccRel K).formula₂ (.var (Sum.inl x)) (.var (Sum.inr ())) ⊓
        standardTranslation (Sum.inr ()) φ)).ex

/-- Structural match expansion of `PaperLib.ModalFormula.standardTranslation`. -/
lemma standardTranslation_def {K : Type u} {α : Type v} (x : α) (φ : ModalFormula K) :
    standardTranslation x φ = match φ with
      | .var k => (FirstOrder.Language.kripkePropRel k).formula₁ (.var x)
      | .top => ⊤
      | .bot => ⊥
      | .and ψ χ => standardTranslation x ψ ⊓ standardTranslation x χ
      | .or ψ χ => standardTranslation x ψ ⊔ standardTranslation x χ
      | .neg ψ => ∼(standardTranslation x ψ)
      | .box ψ =>
        (toBoundedFormula1
          (((FirstOrder.Language.kripkeAccRel K).formula₂
              (.var (Sum.inl x)) (.var (Sum.inr ()))).imp
            (standardTranslation (Sum.inr ()) ψ))).all
      | .dia ψ =>
        (toBoundedFormula1
          ((FirstOrder.Language.kripkeAccRel K).formula₂
              (.var (Sum.inl x)) (.var (Sum.inr ())) ⊓
            standardTranslation (Sum.inr ()) ψ)).ex := by
  cases φ <;> rfl

/-- Standard translation clause for propositional variables: $\mathrm{ST}_x(p_k) = P_k(x)$. -/
@[simp, grind =]
theorem standardTranslation_var {K : Type u} {α : Type v} (x : α) (k : K) :
    standardTranslation x (ModalFormula.var k) =
      (FirstOrder.Language.kripkePropRel k).formula₁ (.var x) := rfl

/-- Standard translation clause for verum: $\mathrm{ST}_x(\top) = \top$. -/
@[simp, grind =]
theorem standardTranslation_top {K : Type u} {α : Type v} (x : α) :
    standardTranslation x (ModalFormula.top : ModalFormula K) = ⊤ := rfl

/-- Standard translation clause for falsum: $\mathrm{ST}_x(\bot) = \bot$. -/
@[simp, grind =]
theorem standardTranslation_bot {K : Type u} {α : Type v} (x : α) :
    standardTranslation x (ModalFormula.bot : ModalFormula K) = ⊥ := rfl

/-- Standard translation clause for conjunction:
$\mathrm{ST}_x(\varphi \land \psi) = \mathrm{ST}_x(\varphi) \land \mathrm{ST}_x(\psi)$. -/
@[simp, grind =]
theorem standardTranslation_and {K : Type u} {α : Type v} (x : α) (φ ψ : ModalFormula K) :
    standardTranslation x (φ.and ψ) = standardTranslation x φ ⊓ standardTranslation x ψ := rfl

/-- Standard translation clause for disjunction:
$\mathrm{ST}_x(\varphi \lor \psi) = \mathrm{ST}_x(\varphi) \lor \mathrm{ST}_x(\psi)$. -/
@[simp, grind =]
theorem standardTranslation_or {K : Type u} {α : Type v} (x : α) (φ ψ : ModalFormula K) :
    standardTranslation x (φ.or ψ) = standardTranslation x φ ⊔ standardTranslation x ψ := rfl

/-- Standard translation clause for negation:
$\mathrm{ST}_x(\neg \varphi) = \neg \mathrm{ST}_x(\varphi)$. -/
@[simp, grind =]
theorem standardTranslation_neg {K : Type u} {α : Type v} (x : α) (φ : ModalFormula K) :
    standardTranslation x φ.neg = ∼(standardTranslation x φ) := rfl

/-- Standard translation clause for necessity:
$\mathrm{ST}_x(\Box \varphi) = \forall y\, (E(x, y) \to \mathrm{ST}_y(\varphi))$. -/
@[simp, grind =]
theorem standardTranslation_box {K : Type u} {α : Type v} (x : α) (φ : ModalFormula K) :
    standardTranslation x φ.box =
      (toBoundedFormula1
        (((FirstOrder.Language.kripkeAccRel K).formula₂
            (.var (Sum.inl x)) (.var (Sum.inr ()))).imp
          (standardTranslation (Sum.inr ()) φ))).all := rfl

/-- Standard translation clause for possibility:
$\mathrm{ST}_x(\Diamond \varphi) = \exists y\, (E(x, y) \land \mathrm{ST}_y(\varphi))$. -/
@[simp, grind =]
theorem standardTranslation_dia {K : Type u} {α : Type v} (x : α) (φ : ModalFormula K) :
    standardTranslation x φ.dia =
      (toBoundedFormula1
        ((FirstOrder.Language.kripkeAccRel K).formula₂
            (.var (Sum.inl x)) (.var (Sum.inr ())) ⊓
          standardTranslation (Sum.inr ()) φ)).ex := rfl

end ModalFormula

namespace SetRel

variable {K : Type u} {W : Type w}

/-- Adequacy of the standard translation at an arbitrary variable assignment $v : \alpha \to W$:
$\mathbf{S}_{R, V} \models \mathrm{ST}_x(\varphi)[v]$ if and only if
$(R, V), v(x) \models \varphi$. -/
@[simp]
theorem realize_standardTranslation_iff (R : SetRel W W) (V : K → Set W) {α : Type v}
    (φ : ModalFormula K) (x : α) (v : α → W) :
    @Formula.Realize (FirstOrder.Language.kripkeLanguage K) W (toKripkeStructure R V) α
        (ModalFormula.standardTranslation x φ) v ↔
      φ.Satisfies R V (v x) := by
  let _ : (FirstOrder.Language.kripkeLanguage K).Structure W := toKripkeStructure R V
  induction φ generalizing α with
  | var k => simp
  | top => simp
  | bot => simp
  | and φ ψ ihφ ihψ => simp [ihφ x v, ihψ x v]
  | or φ ψ ihφ ihψ => simp [ihφ x v, ihψ x v]
  | neg φ ih => simp [ih x v]
  | box φ ih =>
    simp only [ModalFormula.satisfies_box, ModalFormula.standardTranslation_box,
      FirstOrder.Language.realize_all_toBoundedFormula1, Formula.realize_imp, Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, toKripkeStructure_relMap_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦
      ih (Sum.inr ()) (Sum.elim v (fun _ : Unit ↦ y))
  | dia φ ih =>
    simp only [ModalFormula.satisfies_dia, ModalFormula.standardTranslation_dia,
      realize_ex_toBoundedFormula1, Formula.realize_inf, Formula.realize_rel₂, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, toKripkeStructure_relMap_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦
      ih (Sum.inr ()) (Sum.elim v (fun _ : Unit ↦ y))

/-- Adequacy of the standard translation for any world $w$ and assignment $v : \alpha \to W$ with
$v(x) = w$: $(R, V), w \models \varphi \iff \mathbf{S}_{R, V} \models \mathrm{ST}_x(\varphi)[v]$. -/
theorem satisfies_iff_realize_standardTranslation (R : SetRel W W) (V : K → Set W) {α : Type v}
    (φ : ModalFormula K) (x : α) (v : α → W) {w : W} (hx : v x = w) :
    φ.Satisfies R V w ↔
      @Formula.Realize (FirstOrder.Language.kripkeLanguage K) W (toKripkeStructure R V) α
        (ModalFormula.standardTranslation x φ) v := by
  rw [← hx, realize_standardTranslation_iff R V φ x v]

/-- Single-variable adequacy of the standard translation over `Unit`:
$(R, V), w \models \varphi \iff \mathbf{S}_{R, V} \models \mathrm{ST}_{()}(\varphi)[() \mapsto w]$.
-/
theorem satisfies_iff_realize_standardTranslation_unit (R : SetRel W W) (V : K → Set W) (w : W)
    (φ : ModalFormula K) :
    φ.Satisfies R V w ↔
      @Formula.Realize (FirstOrder.Language.kripkeLanguage K) W (toKripkeStructure R V) Unit
        (ModalFormula.standardTranslation () φ) (fun _ ↦ w) :=
  (realize_standardTranslation_iff R V φ () (fun _ ↦ w)).symm

/-- Non-vacuity witness on $\mathbb{Z}$: a nontrivial world carrier $\mathbb{Z}$ equipped with a
nonempty shift accessibility relation, a parity valuation, and a modal formula of positive modal
depth ($\Diamond p_0 \land \Box \neg p_1$) whose standard translation is realized at $0$. -/
theorem exists_nontrivial_realize_standardTranslation :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (_ : R.Nonempty) (w : W)
      (φ : ModalFormula ℕ) (_ : 0 < φ.modalDepth),
      @Formula.Realize (FirstOrder.Language.kripkeLanguage ℕ) W (toKripkeStructure R V) Unit
        (ModalFormula.standardTranslation () φ) (fun _ ↦ w) := by
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  let V : ℕ → Set ℤ := fun k ↦ if k = 0 then {z : ℤ | z % 2 = 1} else {z : ℤ | z % 2 = 0}
  let φ : ModalFormula ℕ := (ModalFormula.dia (.var 0)).and (.box (.neg (.var 1)))
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, R, V, ⟨(0, 1), rfl⟩, 0, φ, ?_, ?_⟩
  · simp [φ]
  · rw [← satisfies_iff_realize_standardTranslation_unit R V 0 φ]
    simp only [φ, ModalFormula.satisfies_and, ModalFormula.satisfies_dia,
      ModalFormula.satisfies_var, ModalFormula.satisfies_box, ModalFormula.satisfies_neg, R, V,
      ↓reduceIte, Nat.one_ne_zero, Set.mem_ofPred_eq]
    refine ⟨⟨1, by omega, by omega⟩, fun v hv ↦ ?_⟩
    omega

/-- Non-tautology witness on $\mathbb{Z}$: a nontrivial world carrier $\mathbb{Z}$ equipped with a
nonempty shift accessibility relation, a parity valuation, and a satisfiable modal formula of
positive modal depth ($\Diamond p_0$) whose standard translation fails to be realized at $0$. -/
theorem exists_nontrivial_not_realize_standardTranslation :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (_ : R.Nonempty) (w u : W)
      (φ : ModalFormula ℕ) (_ : 0 < φ.modalDepth),
      @Formula.Realize (FirstOrder.Language.kripkeLanguage ℕ) W (toKripkeStructure R V) Unit
        (ModalFormula.standardTranslation () φ) (fun _ ↦ u) ∧
      ¬ @Formula.Realize (FirstOrder.Language.kripkeLanguage ℕ) W (toKripkeStructure R V) Unit
        (ModalFormula.standardTranslation () φ) (fun _ ↦ w) := by
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | z % 2 = 0}
  let φ : ModalFormula ℕ := ModalFormula.dia (.var 0)
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, R, V, ⟨(0, 1), rfl⟩, 0, 1, φ, ?_, ?_, ?_⟩
  · simp [φ]
  · rw [← satisfies_iff_realize_standardTranslation_unit R V 1 φ]
    simp only [φ, ModalFormula.satisfies_dia, ModalFormula.satisfies_var, R, V, Set.mem_ofPred_eq]
    exact ⟨2, by omega, by omega⟩
  · rw [← satisfies_iff_realize_standardTranslation_unit R V 0 φ]
    simp only [φ, ModalFormula.satisfies_dia, ModalFormula.satisfies_var, R, V, Set.mem_ofPred_eq]
    rintro ⟨v, hv, hev⟩
    omega

end SetRel

namespace Digraph

variable {K : Type u} {W : Type w}

/-- Single-variable adequacy of the standard translation for directed graphs (`Digraph.Satisfies`):
$(G, V), w \models \varphi$ if and only if `PaperLib.Digraph.equivKripkeStructure K W (G, V)`
realizes $\mathrm{ST}_{()}(\varphi)$ at $() \mapsto w$. -/
theorem satisfies_iff_realize_standardTranslation_unit (G : Digraph W) (V : K → Set W) (w : W)
    (φ : ModalFormula K) :
    G.Satisfies V w φ ↔
      @Formula.Realize (FirstOrder.Language.kripkeLanguage K) W
          (equivKripkeStructure K W (G, V)) Unit (ModalFormula.standardTranslation () φ)
          (fun _ ↦ w) := by
  rw [Digraph.satisfies_iff, equivKripkeStructure_apply]
  exact SetRel.satisfies_iff_realize_standardTranslation_unit G.toSetRel V w φ

end Digraph

namespace ModalFormula

variable {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Pointed relational Kripke structures $(W_1, R_1, V_1, w_1)$ and $(W_2, R_2, V_2, w_2)$ are
modally equivalent if and only if their first-order correspondence structures realize the same
standard-translated formulas $\mathrm{ST}_{()}(\varphi)$ over `Unit`. -/
theorem modalEquiv_iff_forall_realize_standardTranslation (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁)
    (w₁ : W₁) (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂) :
    ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ ↔
      ∀ φ : ModalFormula K,
        @Formula.Realize (FirstOrder.Language.kripkeLanguage K) W₁
            (SetRel.toKripkeStructure R₁ V₁) Unit (standardTranslation () φ) (fun _ ↦ w₁) ↔
          @Formula.Realize (FirstOrder.Language.kripkeLanguage K) W₂
            (SetRel.toKripkeStructure R₂ V₂) Unit (standardTranslation () φ) (fun _ ↦ w₂) := by
  rw [modalEquiv_iff]
  exact forall_congr' fun φ ↦
    iff_congr (SetRel.satisfies_iff_realize_standardTranslation_unit R₁ V₁ w₁ φ)
      (SetRel.satisfies_iff_realize_standardTranslation_unit R₂ V₂ w₂ φ)

end ModalFormula

end PaperLib

end UnimodalStandardTranslation

section MultimodalCorrespondenceLanguages

open Cardinal FirstOrder FirstOrder.Language

universe u v w

namespace PaperLib.FirstOrder.Language

/-- First-order correspondence signature $\mathcal{L}_{\mathrm{Fr}}(I)$ for $I$-indexed Kripke
frames, with no function symbols and binary relation symbols indexed by `I`. -/
@[expose]
def multiFrameLanguage (I : Type u) : FirstOrder.Language.{0, u} where
  Functions := fun _ ↦ PEmpty
  Relations | 2 => I | _ => PEmpty.{u + 1}

/-- Definitional expansion of `PaperLib.FirstOrder.Language.multiFrameLanguage`. -/
lemma multiFrameLanguage_def (I : Type u) :
    multiFrameLanguage I =
      { Functions := fun _ ↦ PEmpty
        Relations := fun | 2 => I | _ => PEmpty.{u + 1} } := rfl

/-- `PaperLib.FirstOrder.Language.multiFrameLanguage` has no function symbols (`PEmpty`). -/
@[simp, grind =]
theorem multiFrameLanguage_functions (I : Type u) (n : ℕ) :
    (multiFrameLanguage I).Functions n = PEmpty := rfl

/-- Binary relation symbols of `multiFrameLanguage I` are indexed by `I`. -/
@[simp, grind =]
theorem multiFrameLanguage_relations_two (I : Type u) :
    (multiFrameLanguage I).Relations 2 = I := rfl

/-- Binary accessibility relation symbol $E_i$ in `(multiFrameLanguage I).Relations 2`. -/
abbrev multiFrameAccRel {I : Type u} (i : I) : (multiFrameLanguage I).Relations 2 := i

/-- `PaperLib.FirstOrder.Language.multiFrameLanguage` is purely relational. -/
@[expose]
instance instIsRelationalMultiFrameLanguage (I : Type u) :
    (multiFrameLanguage I).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- First-order correspondence signature $\mathcal{L}_{\mathrm{Kr}}(I, P)$ for multimodal Kripke
models, with unary relation symbols `ULift.{u} P` and binary relation symbols `ULift.{v} I`. -/
@[expose]
def multiKripkeLanguage (I : Type u) (P : Type v) :
    FirstOrder.Language.{0, max u v} where
  Functions := fun _ ↦ PEmpty
  Relations | 1 => ULift.{u} P | 2 => ULift.{v} I | _ => PEmpty.{max u v + 1}

/-- Definitional expansion of `PaperLib.FirstOrder.Language.multiKripkeLanguage`. -/
lemma multiKripkeLanguage_def (I : Type u) (P : Type v) :
    multiKripkeLanguage I P =
      { Functions := fun _ ↦ PEmpty
        Relations := fun
          | 1 => ULift.{u} P | 2 => ULift.{v} I | _ => PEmpty.{max u v + 1} } := rfl

/-- `PaperLib.FirstOrder.Language.multiKripkeLanguage` has no function symbols (`PEmpty`). -/
@[simp, grind =]
theorem multiKripkeLanguage_functions (I : Type u) (P : Type v) (n : ℕ) :
    (multiKripkeLanguage I P).Functions n = PEmpty := rfl

/-- Unary relation symbols of `multiKripkeLanguage I P` form `ULift.{u} P`. -/
@[simp, grind =]
theorem multiKripkeLanguage_relations_one (I : Type u) (P : Type v) :
    (multiKripkeLanguage I P).Relations 1 = ULift.{u} P := rfl

/-- Binary relation symbols of `multiKripkeLanguage I P` form `ULift.{v} I`. -/
@[simp, grind =]
theorem multiKripkeLanguage_relations_two (I : Type u) (P : Type v) :
    (multiKripkeLanguage I P).Relations 2 = ULift.{v} I := rfl

/-- Unary atomic-valuation relation symbol $P_p$ in `(multiKripkeLanguage I P).Relations 1`. -/
abbrev multiKripkePropRel {I : Type u} {P : Type v} (p : P) :
    (multiKripkeLanguage I P).Relations 1 := ULift.up p

/-- Binary accessibility relation symbol $E_i$ in `(multiKripkeLanguage I P).Relations 2`. -/
abbrev multiKripkeAccRel {I : Type u} {P : Type v} (i : I) :
    (multiKripkeLanguage I P).Relations 2 := ULift.up i

/-- `PaperLib.FirstOrder.Language.multiKripkeLanguage` is purely relational. -/
@[expose]
instance instIsRelationalMultiKripkeLanguage (I : Type u) (P : Type v) :
    (multiKripkeLanguage I P).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Canonical language embedding from `multiFrameLanguage I` into `multiKripkeLanguage I P`,
sending each binary relation symbol `i : I` to `ULift.up i`. -/
@[expose]
def frameToKripkeLHom (I : Type u) (P : Type v) :
    multiFrameLanguage I →ᴸ multiKripkeLanguage I P where
  onFunction := fun {_} f ↦ f.elim
  onRelation := fun {n} r ↦ match n, r with
    | 2, i => ULift.up i
    | 0, r => r.elim | 1, r => r.elim | _ + 3, r => r.elim

/-- Definitional expansion of `PaperLib.FirstOrder.Language.frameToKripkeLHom`. -/
lemma frameToKripkeLHom_def (I : Type u) (P : Type v) :
    frameToKripkeLHom I P =
      { onFunction := fun {_} f ↦ f.elim
        onRelation := fun {n} r ↦ match n, r with
          | 2, i => ULift.up i
          | 0, r => r.elim | 1, r => r.elim | _ + 3, r => r.elim } := rfl

/-- Evaluation of `frameToKripkeLHom` on binary accessibility symbols. -/
@[simp, grind =]
theorem frameToKripkeLHom_onRelation_two (I : Type u) (P : Type v) (i : I) :
    (frameToKripkeLHom I P).onRelation (multiFrameAccRel i) = multiKripkeAccRel i := rfl

/-- `PaperLib.FirstOrder.Language.frameToKripkeLHom` is an injective language homomorphism. -/
theorem frameToKripkeLHom_injective (I : Type u) (P : Type v) :
    (frameToKripkeLHom I P).Injective := by
  refine ⟨fun {_} a _ ↦ a.elim, fun {n} r₁ r₂ h ↦ ?_⟩
  match n with
  | 0 | 1 | _ + 3 => exact r₁.elim
  | 2 => exact ULift.up.inj h

/-- Pulling back $\lambda$-saturation along an expansion `g : L₁ →ᴸ L₂`: if `L₂` is
$\lambda$-saturated on `M` and `g.IsExpansionOn M`, then `L₁` is $\lambda$-saturated on `M`. -/
theorem IsLambdaSaturated.of_lhom {L₁ : Language.{u, v}} {L₂ : Language} {M : Type w}
    {s₁ : L₁.Structure M} {s₂ : L₂.Structure M} (g : L₁ →ᴸ L₂) [g.IsExpansionOn M]
    {lam : Cardinal.{w}} (hsat : L₂.IsLambdaSaturated M lam) :
    L₁.IsLambdaSaturated M lam := by
  let _ := s₁; let _ := s₂
  rw [isLambdaSaturated_iff_forall_directed_one_type] at hsat ⊢
  intro J hJ a p h_top h_inf h_sat
  let p' : Set (L₂.Formula (J ⊕ Unit)) := g.onFormula '' p
  have h_top' : (⊤ : L₂.Formula (J ⊕ Unit)) ∈ p' := ⟨⊤, h_top, rfl⟩
  have h_inf' : ∀ φ ∈ p', ∀ ψ ∈ p', φ ⊓ ψ ∈ p' := by
    rintro _ ⟨φ₁, h₁, rfl⟩ _ ⟨φ₂, h₂, rfl⟩
    exact ⟨φ₁ ⊓ φ₂, h_inf φ₁ h₁ φ₂ h₂, rfl⟩
  have h_sat' : ∀ φ ∈ p', ∃ x : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ x)) := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨x, hx⟩ := h_sat φ hφ
    exact ⟨x, (LHom.realize_onFormula g φ).mpr hx⟩
  obtain ⟨c, hc⟩ := hsat hJ a p' h_top' h_inf' h_sat'
  exact ⟨c, fun φ hφ ↦ (LHom.realize_onFormula g φ).mp (hc (g.onFormula φ) ⟨φ, hφ, rfl⟩)⟩

end PaperLib.FirstOrder.Language

end MultimodalCorrespondenceLanguages

section MultimodalStandardTranslationAndSaturation

open Cardinal FirstOrder FirstOrder.Language MultiModal

universe u v w w₁ w₂

namespace PaperLib.MultiModal

section CorrespondenceStructures

variable {I : Type u} {P : Type v} {W : Type w}

/-- Canonical first-order `(multiFrameLanguage I)`-structure on `W` interpreting `i` as `R i`. -/
@[expose, instance_reducible]
def toFrameStructure (R : I → SetRel W W) :
    (FirstOrder.Language.multiFrameLanguage I).Structure W where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 2, i => (xs 0, xs 1) ∈ R i
    | 0, r => r.elim | 1, r => r.elim | _ + 3, r => r.elim

/-- Definitional expansion of `PaperLib.MultiModal.toFrameStructure`. -/
lemma toFrameStructure_def (R : I → SetRel W W) :
    toFrameStructure R =
      { funMap := fun f ↦ f.elim
        RelMap := fun {n} r xs ↦ match n, r with
          | 2, i => (xs 0, xs 1) ∈ R i
          | 0, r => r.elim | 1, r => r.elim | _ + 3, r => r.elim } := rfl

/-- Binary relation interpretation in `toFrameStructure` evaluates accessibility. -/
@[simp]
theorem toFrameStructure_relMap_two (R : I → SetRel W W) (i : I) (xs : Fin 2 → W) :
    @Structure.RelMap (FirstOrder.Language.multiFrameLanguage I) W (toFrameStructure R) 2
        (FirstOrder.Language.multiFrameAccRel i) xs ↔ (xs 0, xs 1) ∈ R i := Iff.rfl

/-- Inverse construction recovering `I → SetRel W W` from
`(multiFrameLanguage I).Structure W`. -/
@[expose]
def ofFrameStructure (S : (FirstOrder.Language.multiFrameLanguage I).Structure W) :
    I → SetRel W W :=
  fun i ↦ {p : W × W |
    @Structure.RelMap (FirstOrder.Language.multiFrameLanguage I) W S 2
      (FirstOrder.Language.multiFrameAccRel i) (Fin.cases p.1 (fun _ ↦ p.2))}

/-- Definitional expansion of `PaperLib.MultiModal.ofFrameStructure`. -/
lemma ofFrameStructure_def (S : (FirstOrder.Language.multiFrameLanguage I).Structure W) :
    ofFrameStructure S =
      fun i ↦ {p : W × W |
        @Structure.RelMap (FirstOrder.Language.multiFrameLanguage I) W S 2
          (FirstOrder.Language.multiFrameAccRel i) (Fin.cases p.1 (fun _ ↦ p.2))} := rfl

/-- Accessibility membership in `PaperLib.MultiModal.ofFrameStructure S i`. -/
@[simp, grind =]
theorem mem_ofFrameStructure_iff (S : (FirstOrder.Language.multiFrameLanguage I).Structure W)
    (i : I) (w v : W) :
    (w, v) ∈ ofFrameStructure S i ↔
      @Structure.RelMap (FirstOrder.Language.multiFrameLanguage I) W S 2
        (FirstOrder.Language.multiFrameAccRel i) (Fin.cases w (fun _ ↦ v)) := Iff.rfl

/-- Recovering `R` from `toFrameStructure R` yields `R`. -/
@[simp]
theorem ofFrameStructure_toFrameStructure (R : I → SetRel W W) :
    ofFrameStructure (toFrameStructure R) = R := rfl

/-- Converting `ofFrameStructure S` back to a `(multiFrameLanguage I)`-structure yields `S`. -/
@[simp, grind =]
theorem toFrameStructure_ofFrameStructure
    (S : (FirstOrder.Language.multiFrameLanguage I).Structure W) :
    toFrameStructure (ofFrameStructure S) = S := by
  ext n f xs
  · exact f.elim
  · match n, f with
    | 0, r => exact r.elim
    | 1, r => exact r.elim
    | 2, i =>
      have hxs : Fin.cases (xs 0) (fun _ : Fin 1 ↦ xs 1) = xs := by
        ext j; refine Fin.cases rfl (fun k ↦ ?_) j; rw [Subsingleton.elim k 0]; rfl
      exact (mem_ofFrameStructure_iff S i (xs 0) (xs 1)).trans (by rw [hxs])
    | _ + 3, r => exact r.elim

variable (I W) in
/-- Canonical bijection between `I → SetRel W W` and `(multiFrameLanguage I).Structure W`. -/
@[expose]
noncomputable def equivFrameStructure :
    (I → SetRel W W) ≃ (FirstOrder.Language.multiFrameLanguage I).Structure W where
  toFun := toFrameStructure
  invFun := ofFrameStructure
  left_inv := ofFrameStructure_toFrameStructure
  right_inv := toFrameStructure_ofFrameStructure

/-- Forward evaluation of `PaperLib.MultiModal.equivFrameStructure`. -/
@[simp, grind =]
theorem equivFrameStructure_apply (R : I → SetRel W W) :
    equivFrameStructure I W R = toFrameStructure R := rfl

/-- Inverse evaluation of `PaperLib.MultiModal.equivFrameStructure`. -/
@[simp, grind =]
theorem equivFrameStructure_symm_apply
    (S : (FirstOrder.Language.multiFrameLanguage I).Structure W) :
    (equivFrameStructure I W).symm S = ofFrameStructure S := rfl

/-- Canonical `(multiFrameLanguage I)`-structure on `F.World` induced by `F.rel`. -/
@[expose, instance_reducible]
def KripkeFrame.toStructure (F : KripkeFrame.{u, w} I) :
    (FirstOrder.Language.multiFrameLanguage I).Structure F.World :=
  toFrameStructure F.rel

/-- Definitional expansion of `PaperLib.MultiModal.KripkeFrame.toStructure`. -/
lemma KripkeFrame.toStructure_def (F : KripkeFrame.{u, w} I) :
    KripkeFrame.toStructure F = toFrameStructure F.rel := rfl

/-- Binary relation interpretation in `KripkeFrame.toStructure` evaluates `F.rel`. -/
theorem KripkeFrame.toStructure_relMap_two (F : KripkeFrame.{u, w} I) (i : I)
    (xs : Fin 2 → F.World) :
    @Structure.RelMap (FirstOrder.Language.multiFrameLanguage I) F.World
        (KripkeFrame.toStructure F) 2 (FirstOrder.Language.multiFrameAccRel i) xs ↔
      (xs 0, xs 1) ∈ F.rel i := Iff.rfl

/-- Canonical first-order `(multiKripkeLanguage I P)`-structure on `W` associated to `(R, V)`. -/
@[expose, instance_reducible]
def toKripkeStructure (R : I → SetRel W W) (V : P → Set W) :
    (FirstOrder.Language.multiKripkeLanguage I P).Structure W where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 1, ⟨p⟩ => xs 0 ∈ V p
    | 2, ⟨i⟩ => (xs 0, xs 1) ∈ R i
    | 0, r => r.elim | _ + 3, r => r.elim

/-- Definitional expansion of `PaperLib.MultiModal.toKripkeStructure`. -/
lemma toKripkeStructure_def (R : I → SetRel W W) (V : P → Set W) :
    toKripkeStructure R V =
      { funMap := fun f ↦ f.elim
        RelMap := fun {n} r xs ↦ match n, r with
          | 1, ⟨p⟩ => xs 0 ∈ V p
          | 2, ⟨i⟩ => (xs 0, xs 1) ∈ R i
          | 0, r => r.elim | _ + 3, r => r.elim } := rfl

/-- Unary relation interpretation in `toKripkeStructure` evaluates atomic valuation. -/
@[simp]
theorem toKripkeStructure_relMap_one (R : I → SetRel W W) (V : P → Set W) (p : P)
    (xs : Fin 1 → W) :
    @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W (toKripkeStructure R V) 1
        (FirstOrder.Language.multiKripkePropRel p) xs ↔ xs 0 ∈ V p := Iff.rfl

/-- Binary relation interpretation in `toKripkeStructure` evaluates accessibility. -/
@[simp]
theorem toKripkeStructure_relMap_two (R : I → SetRel W W) (V : P → Set W) (i : I)
    (xs : Fin 2 → W) :
    @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W (toKripkeStructure R V) 2
        (FirstOrder.Language.multiKripkeAccRel i) xs ↔ (xs 0, xs 1) ∈ R i := Iff.rfl

/-- Inverse construction recovering `(R, V)` from any `(multiKripkeLanguage I P).Structure W`. -/
@[expose]
def ofKripkeStructure (S : (FirstOrder.Language.multiKripkeLanguage I P).Structure W) :
    (I → SetRel W W) × (P → Set W) :=
  (fun i ↦ {p : W × W |
      @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W S 2
        (FirstOrder.Language.multiKripkeAccRel i) (Fin.cases p.1 (fun _ ↦ p.2))},
    fun p ↦ {w : W |
      @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W S 1
        (FirstOrder.Language.multiKripkePropRel p) (fun _ ↦ w)})

/-- Definitional expansion of `PaperLib.MultiModal.ofKripkeStructure`. -/
lemma ofKripkeStructure_def (S : (FirstOrder.Language.multiKripkeLanguage I P).Structure W) :
    ofKripkeStructure S =
      (fun i ↦ {p : W × W |
          @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W S 2
            (FirstOrder.Language.multiKripkeAccRel i) (Fin.cases p.1 (fun _ ↦ p.2))},
        fun p ↦ {w : W |
          @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W S 1
            (FirstOrder.Language.multiKripkePropRel p) (fun _ ↦ w)}) := rfl

/-- Accessibility membership in `(PaperLib.MultiModal.ofKripkeStructure S).1`. -/
@[simp, grind =]
theorem mem_ofKripkeStructure_fst
    (S : (FirstOrder.Language.multiKripkeLanguage I P).Structure W) (i : I) (w v : W) :
    (w, v) ∈ (ofKripkeStructure S).1 i ↔
      @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W S 2
        (FirstOrder.Language.multiKripkeAccRel i) (Fin.cases w (fun _ ↦ v)) := Iff.rfl

/-- Valuation membership in `(PaperLib.MultiModal.ofKripkeStructure S).2`. -/
@[simp, grind =]
theorem mem_ofKripkeStructure_snd
    (S : (FirstOrder.Language.multiKripkeLanguage I P).Structure W) (p : P) (w : W) :
    w ∈ (ofKripkeStructure S).2 p ↔
      @Structure.RelMap (FirstOrder.Language.multiKripkeLanguage I P) W S 1
        (FirstOrder.Language.multiKripkePropRel p) (fun _ ↦ w) := Iff.rfl

/-- Recovering `(R, V)` from `toKripkeStructure R V` yields `(R, V)`. -/
@[simp]
theorem ofKripkeStructure_toKripkeStructure (R : I → SetRel W W) (V : P → Set W) :
    ofKripkeStructure (toKripkeStructure R V) = (R, V) := rfl

/-- Converting `ofKripkeStructure S` back to `(multiKripkeLanguage I P).Structure W` yields `S`. -/
@[simp, grind =]
theorem toKripkeStructure_ofKripkeStructure
    (S : (FirstOrder.Language.multiKripkeLanguage I P).Structure W) :
    toKripkeStructure (ofKripkeStructure S).1 (ofKripkeStructure S).2 = S := by
  ext n f xs
  · exact f.elim
  · match n, f with
    | 0, r => exact r.elim
    | 1, ⟨p⟩ =>
      have hxs : (fun _ : Fin 1 ↦ xs 0) = xs :=
        funext fun j ↦ congr_arg xs (Subsingleton.elim 0 j)
      exact (mem_ofKripkeStructure_snd S p (xs 0)).trans (by rw [hxs])
    | 2, ⟨i⟩ =>
      have hxs : Fin.cases (xs 0) (fun _ : Fin 1 ↦ xs 1) = xs := by
        ext j; refine Fin.cases rfl (fun k ↦ ?_) j; rw [Subsingleton.elim k 0]; rfl
      exact (mem_ofKripkeStructure_fst S i (xs 0) (xs 1)).trans (by rw [hxs])
    | _ + 3, r => exact r.elim

variable (I P W) in
/-- Canonical bijection between multimodal Kripke models and
`(multiKripkeLanguage I P)`-structures. -/
@[expose]
noncomputable def equivKripkeStructure :
    (I → SetRel W W) × (P → Set W) ≃ (FirstOrder.Language.multiKripkeLanguage I P).Structure W
    where
  toFun p := toKripkeStructure p.1 p.2
  invFun := ofKripkeStructure
  left_inv p := ofKripkeStructure_toKripkeStructure p.1 p.2
  right_inv := toKripkeStructure_ofKripkeStructure

/-- Forward evaluation of `PaperLib.MultiModal.equivKripkeStructure`. -/
@[simp, grind =]
theorem equivKripkeStructure_apply (p : (I → SetRel W W) × (P → Set W)) :
    equivKripkeStructure I P W p = toKripkeStructure p.1 p.2 := rfl

/-- Inverse evaluation of `PaperLib.MultiModal.equivKripkeStructure`. -/
@[simp, grind =]
theorem equivKripkeStructure_symm_apply
    (S : (FirstOrder.Language.multiKripkeLanguage I P).Structure W) :
    (equivKripkeStructure I P W).symm S = ofKripkeStructure S := rfl

/-- `toKripkeStructure R V` is an expansion of `toFrameStructure R` along
`PaperLib.FirstOrder.Language.frameToKripkeLHom I P`. -/
theorem frameToKripkeLHom_isExpansionOn (R : I → SetRel W W) (V : P → Set W) :
    @LHom.IsExpansionOn _ _ (FirstOrder.Language.frameToKripkeLHom I P) W
      (toFrameStructure R) (toKripkeStructure R V) := by
  let _ := toFrameStructure R
  let _ := toKripkeStructure R V
  refine ⟨fun {n} f _ ↦ f.elim, fun {n} r xs ↦ ?_⟩
  match n, r with
  | 0, r => exact r.elim
  | 1, r => exact r.elim
  | 2, i => rfl
  | _ + 3, r => exact r.elim

end CorrespondenceStructures

section StandardTranslationAndSaturation

variable {I : Type u} {P : Type v} {W : Type w}

namespace Formula

/-- Standard translation $\mathrm{ST}_x(\varphi)$ of a multimodal formula $\varphi$ at free
variable $x : \alpha$ into a first-order formula of
`PaperLib.FirstOrder.Language.multiKripkeLanguage I P`. -/
@[expose]
def standardTranslation {I : Type u} {P : Type v} :
    ∀ {α : Type w₁}, α → MultiModal.Formula I P →
      (FirstOrder.Language.multiKripkeLanguage I P).Formula α
  | _, _, .bot => ⊥
  | _, x, .var p => (FirstOrder.Language.multiKripkePropRel p).formula₁ (.var x)
  | _, x, .neg φ => ∼(standardTranslation x φ)
  | _, x, .and φ ψ => standardTranslation x φ ⊓ standardTranslation x ψ
  | _, x, .box i φ =>
    (toBoundedFormula1
      (((FirstOrder.Language.multiKripkeAccRel i).formula₂
          (.var (Sum.inl x)) (.var (Sum.inr ()))).imp
        (standardTranslation (Sum.inr ()) φ))).all

/-- Structural match expansion of `PaperLib.MultiModal.Formula.standardTranslation`. -/
lemma standardTranslation_def {α : Type w₁} (x : α) (φ : MultiModal.Formula I P) :
    standardTranslation x φ = match φ with
      | .bot => ⊥
      | .var p => (FirstOrder.Language.multiKripkePropRel p).formula₁ (.var x)
      | .neg ψ => ∼(standardTranslation x ψ)
      | .and ψ χ => standardTranslation x ψ ⊓ standardTranslation x χ
      | .box i ψ =>
        (toBoundedFormula1
          (((FirstOrder.Language.multiKripkeAccRel i).formula₂
              (.var (Sum.inl x)) (.var (Sum.inr ()))).imp
            (standardTranslation (Sum.inr ()) ψ))).all := by
  cases φ <;> rfl

/-- Standard translation clause for $\bot$. -/
@[simp, grind =]
theorem standardTranslation_bot {α : Type w₁} (x : α) :
    standardTranslation x (MultiModal.Formula.bot : MultiModal.Formula I P) = ⊥ := rfl

/-- Standard translation clause for propositional variables: $\mathrm{ST}_x(p) = P_p(x)$. -/
@[simp, grind =]
theorem standardTranslation_var {α : Type w₁} (x : α) (p : P) :
    standardTranslation x (MultiModal.Formula.var p : MultiModal.Formula I P) =
      (FirstOrder.Language.multiKripkePropRel p).formula₁ (.var x) := rfl

/-- Standard translation clause for negation:
$\mathrm{ST}_x(\neg \varphi) = \neg \mathrm{ST}_x(\varphi)$. -/
@[simp, grind =]
theorem standardTranslation_neg {α : Type w₁} (x : α) (φ : MultiModal.Formula I P) :
    standardTranslation x φ.neg = ∼(standardTranslation x φ) := rfl

/-- Standard translation clause for conjunction:
$\mathrm{ST}_x(\varphi \land \psi) = \mathrm{ST}_x(\varphi) \land \mathrm{ST}_x(\psi)$. -/
@[simp, grind =]
theorem standardTranslation_and {α : Type w₁} (x : α) (φ ψ : MultiModal.Formula I P) :
    standardTranslation x (φ.and ψ) =
      standardTranslation x φ ⊓ standardTranslation x ψ := rfl

/-- Standard translation clause for necessity:
$\mathrm{ST}_x(\Box_i \varphi) = \forall y\, (E_i(x, y) \to \mathrm{ST}_y(\varphi))$. -/
@[simp, grind =]
theorem standardTranslation_box {α : Type w₁} (x : α) (i : I) (φ : MultiModal.Formula I P) :
    standardTranslation x (MultiModal.Formula.box i φ) =
      (toBoundedFormula1
        (((FirstOrder.Language.multiKripkeAccRel i).formula₂
            (.var (Sum.inl x)) (.var (Sum.inr ()))).imp
          (standardTranslation (Sum.inr ()) φ))).all := rfl

/-- Adequacy of the multimodal standard translation:
$\mathbf{S}_{R, V} \models \mathrm{ST}_x(\varphi)[v]$ iff $(R, V), v(x) \models \varphi$. -/
@[simp]
theorem realize_standardTranslation_iff (R : I → SetRel W W) (V : P → Set W) {α : Type w₁}
    (φ : MultiModal.Formula I P) (x : α) (v : α → W) :
    @FirstOrder.Language.Formula.Realize (FirstOrder.Language.multiKripkeLanguage I P) W
        (toKripkeStructure R V) α (standardTranslation x φ) v ↔
      φ.KripkeSatisfies R V (v x) := by
  let _ : (FirstOrder.Language.multiKripkeLanguage I P).Structure W := toKripkeStructure R V
  induction φ generalizing α with
  | bot => simp
  | var p => simp
  | neg φ ih => simp [ih x v]
  | and φ ψ ihφ ihψ => simp [ihφ x v, ihψ x v]
  | box i φ ih =>
    simp only [MultiModal.Formula.kripkeSatisfies_box, standardTranslation_box,
      FirstOrder.Language.realize_all_toBoundedFormula1,
      FirstOrder.Language.Formula.realize_imp, FirstOrder.Language.Formula.realize_rel₂,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, toKripkeStructure_relMap_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦
      ih (Sum.inr ()) (Sum.elim v (fun _ : Unit ↦ y))

/-- Satisfaction in terms of first-order realization of the standard translation. -/
theorem kripkeSatisfies_iff_realize_standardTranslation (R : I → SetRel W W) (V : P → Set W)
    {α : Type w₁} (φ : MultiModal.Formula I P) (x : α) (v : α → W) {w : W} (hx : v x = w) :
    φ.KripkeSatisfies R V w ↔
      @FirstOrder.Language.Formula.Realize (FirstOrder.Language.multiKripkeLanguage I P) W
        (toKripkeStructure R V) α (standardTranslation x φ) v := by
  rw [← hx, realize_standardTranslation_iff]

/-- Single-variable adequacy of the standard translation over `Unit`. -/
theorem kripkeSatisfies_iff_realize_standardTranslation_unit (R : I → SetRel W W) (V : P → Set W)
    (w : W) (φ : MultiModal.Formula I P) :
    φ.KripkeSatisfies R V w ↔
      @FirstOrder.Language.Formula.Realize (FirstOrder.Language.multiKripkeLanguage I P) W
        (toKripkeStructure R V) Unit (standardTranslation () φ) (fun _ ↦ w) :=
  (realize_standardTranslation_iff R V φ () (fun _ ↦ w)).symm

end Formula

/-- Every $\aleph_0$-saturated `(multiKripkeLanguage I P)`-structure `toKripkeStructure R V` is
modally saturated (`IsKripkeModallySaturated R V`). -/
theorem IsKripkeModallySaturated.of_isLambdaSaturated_aleph0 {R : I → SetRel W W} {V : P → Set W}
    (hsat : @IsLambdaSaturated (FirstOrder.Language.multiKripkeLanguage I P) W
      (toKripkeStructure R V) ℵ₀) :
    IsKripkeModallySaturated R V := by
  classical
  let _ : (FirstOrder.Language.multiKripkeLanguage I P).Structure W := toKripkeStructure R V
  rw [isKripkeModallySaturated_iff]
  intro i w Δ hfin
  rw [MultiModal.Formula.kripkeFinitelySatisfiableIn_iff] at hfin
  let a : PUnit.{w + 1} → W := fun _ ↦ w
  have ha : Cardinal.mk PUnit.{w + 1} < ℵ₀ := mk_lt_aleph0 _
  let p :
      Set ((FirstOrder.Language.multiKripkeLanguage I P).Formula (PUnit.{w + 1} ⊕ Unit)) :=
    {θ | ∃ s : Finset (MultiModal.Formula I P), (s : Set (MultiModal.Formula I P)) ⊆ Δ ∧
      ∀ x : W, (w, x) ∈ R i → (∀ φ ∈ s, φ.KripkeSatisfies R V x) →
        θ.Realize (Sum.elim a (fun _ : Unit ↦ x))}
  have h_top :
      (⊤ : (FirstOrder.Language.multiKripkeLanguage I P).Formula (PUnit.{w + 1} ⊕ Unit)) ∈ p :=
    ⟨∅, Finset.coe_empty ▸ Set.empty_subset Δ,
      fun _ _ _ ↦ FirstOrder.Language.Formula.realize_top.mpr trivial⟩
  have h_inf : ∀ θ₁ ∈ p, ∀ θ₂ ∈ p, θ₁ ⊓ θ₂ ∈ p := by
    rintro θ₁ ⟨s₁, hs₁, h₁⟩ θ₂ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ ∪ s₂, ?_, fun x hx hsatx ↦ FirstOrder.Language.Formula.realize_inf.mpr
      ⟨h₁ x hx fun φ hφ ↦ hsatx φ (Finset.mem_union_left _ hφ),
        h₂ x hx fun φ hφ ↦ hsatx φ (Finset.mem_union_right _ hφ)⟩⟩
    rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂
  have h_real : ∀ θ ∈ p, ∃ x : W, θ.Realize (Sum.elim a (fun _ : Unit ↦ x)) := by
    rintro θ ⟨s, hs, hθ⟩
    obtain ⟨x, hx, hsatx⟩ := MultiModal.Formula.kripkeSatisfiableIn_iff.mp (hfin s hs)
    exact ⟨x, hθ x hx hsatx⟩
  obtain ⟨c, hc⟩ := hsat.exists_realize_of_directed_one_type ha a p h_top h_inf h_real
  let edge :
      (FirstOrder.Language.multiKripkeLanguage I P).Formula (PUnit.{w + 1} ⊕ Unit) :=
    (FirstOrder.Language.multiKripkeAccRel i).formula₂
      (.var (Sum.inl PUnit.unit)) (.var (Sum.inr ()))
  have hedge : edge ∈ p := by
    refine ⟨∅, Finset.coe_empty ▸ Set.empty_subset Δ, fun x hx _ ↦ ?_⟩
    simpa only [edge, a, FirstOrder.Language.Formula.realize_rel₂, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, toKripkeStructure_relMap_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hx
  have hc_succ : (w, c) ∈ R i := by
    simpa only [edge, a, FirstOrder.Language.Formula.realize_rel₂, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, toKripkeStructure_relMap_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hc edge hedge
  rw [MultiModal.Formula.kripkeSatisfiableIn_iff]
  refine ⟨c, hc_succ, fun φ hφ ↦ ?_⟩
  have hφ_mem :
      Formula.standardTranslation (Sum.inr () : PUnit.{w + 1} ⊕ Unit) φ ∈ p := by
    refine ⟨{φ}, by simpa using hφ, fun x _ hsatx ↦ ?_⟩
    exact (Formula.kripkeSatisfies_iff_realize_standardTranslation R V φ (Sum.inr ())
      (Sum.elim a (fun _ : Unit ↦ x)) rfl).mp (hsatx φ (Finset.mem_singleton_self φ))
  exact (Formula.kripkeSatisfies_iff_realize_standardTranslation R V φ (Sum.inr ())
    (Sum.elim a (fun _ : Unit ↦ c)) rfl).mpr (hc _ hφ_mem)

/-- The disjoint union of modally saturated multimodal Kripke models is modally saturated. -/
theorem IsKripkeModallySaturated.sigma {J : Type w₁} {W : J → Type w}
    {R : ∀ j : J, I → SetRel (W j) (W j)} {V : ∀ j : J, P → Set (W j)}
    (h : ∀ j : J, IsKripkeModallySaturated (R j) (V j)) :
    IsKripkeModallySaturated (sigmaRel R) (sigmaVal V) := by
  rw [isKripkeModallySaturated_iff]
  intro i ⟨j, w⟩ Δ hfin
  rw [MultiModal.Formula.kripkeFinitelySatisfiableIn_iff] at hfin
  have hfin_j :
      MultiModal.Formula.KripkeFinitelySatisfiableIn (R j) (V j) {v | (w, v) ∈ R j i} Δ := by
    rw [MultiModal.Formula.kripkeFinitelySatisfiableIn_iff]
    intro s hs
    obtain ⟨⟨j', v⟩, hjv, hsat⟩ := MultiModal.Formula.kripkeSatisfiableIn_iff.mp (hfin s hs)
    rw [Set.mem_ofPred_eq, sigma_mk_mem_sigmaRel_iff] at hjv
    obtain ⟨rfl, hwv⟩ := hjv
    rw [MultiModal.Formula.kripkeSatisfiableIn_iff]
    exact ⟨v, hwv, fun φ hφ ↦
      (MultiModal.Formula.kripkeSatisfies_sigmaRel_iff R V j v φ).mp (hsat φ hφ)⟩
  obtain ⟨v, hv, hsat⟩ := MultiModal.Formula.kripkeSatisfiableIn_iff.mp
    ((isKripkeModallySaturated_iff.mp (h j)) i w Δ hfin_j)
  rw [MultiModal.Formula.kripkeSatisfiableIn_iff]
  exact ⟨⟨j, v⟩, sigma_mk_mem_sigmaRel_same_iff.mpr hv, fun φ hφ ↦
    (MultiModal.Formula.kripkeSatisfies_sigmaRel_iff R V j v φ).mpr (hsat φ hφ)⟩

/-- Any upward-closed generated submodel of a modally saturated multimodal Kripke model is
modally saturated. -/
theorem IsKripkeModallySaturated.induce {R : I → SetRel W W} {V : P → Set W} {U : Set W}
    (hU : IsKripkeUpwardClosed R U) (h : IsKripkeModallySaturated R V) :
    IsKripkeModallySaturated (induceRel R U) (restrictVal U V) := by
  rw [isKripkeModallySaturated_iff]
  intro i u Δ hfin
  rw [MultiModal.Formula.kripkeFinitelySatisfiableIn_iff] at hfin
  have hfin_amb :
      MultiModal.Formula.KripkeFinitelySatisfiableIn R V {v | (u.val, v) ∈ R i} Δ := by
    rw [MultiModal.Formula.kripkeFinitelySatisfiableIn_iff]
    intro s hs
    obtain ⟨v, huv, hsat⟩ := MultiModal.Formula.kripkeSatisfiableIn_iff.mp (hfin s hs)
    rw [Set.mem_ofPred_eq, mem_induceRel_iff] at huv
    rw [MultiModal.Formula.kripkeSatisfiableIn_iff]
    exact ⟨v.val, huv, fun φ hφ ↦ (hU.satisfies_induceRel_iff V v φ).mp (hsat φ hφ)⟩
  obtain ⟨v, hv, hsat⟩ := MultiModal.Formula.kripkeSatisfiableIn_iff.mp
    ((isKripkeModallySaturated_iff.mp h) i u.val Δ hfin_amb)
  have hvU : v ∈ U := (isKripkeUpwardClosed_iff.mp hU) i u.property hv
  rw [MultiModal.Formula.kripkeSatisfiableIn_iff]
  exact ⟨⟨v, hvU⟩, mem_induceRel_iff.mpr hv,
    fun φ hφ ↦ (hU.satisfies_induceRel_iff V ⟨v, hvU⟩ φ).mpr (hsat φ hφ)⟩

end StandardTranslationAndSaturation

end PaperLib.MultiModal

end MultimodalStandardTranslationAndSaturation
