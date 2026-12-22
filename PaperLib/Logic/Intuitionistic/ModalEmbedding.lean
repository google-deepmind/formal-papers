/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Intuitionistic.InteriorAlgebra
public import PaperLib.Logic.Intuitionistic.Kripke
public import PaperLib.Logic.NonClassical.KripkeSemantics

/-!
# The Gödel–McKinsey–Tarski Modal Embedding of Intuitionistic Logic into $\mathbf{S4}$

Gödel–McKinsey–Tarski modal box translation from intuitionistic propositional logic (`IntFormula P`)
into unimodal syntax (`UnimodalFormula P`) over `P : Type u`, and its algebraic, relational, and
finite-model faithfulness across interior ($\mathbf{S4}$) modal algebras and reflexive-transitive
Kripke frames, all proved unconditionally under standard Lean axioms:

1. **Syntactic Translation (`PaperLib.IntFormula.toModalFormula`)**: prefixes
   `UnimodalFormula.box` to atomic variables and implications while translating falsum, conjunction,
   and disjunction homomorphically via classical modal connectives, and injects `IntFormula P` into
   `UnimodalFormula P`.
2. **Algebraic Evaluation Identity in Interior Algebras**: in any interior algebra `A`, modal
   evaluation of `PaperLib.IntFormula.toModalFormula χ` under `v : P → A` lies in
   `ModalAlgebra.OpenElem A` and equals Heyting evaluation of `χ` under
   `PaperLib.ModalAlgebra.openValuation v : P → ModalAlgebra.OpenElem A`.
3. **Relational Kripke Forcing Identity on Preorders**: on any preorder `(W, ≤)` and valuation
   `U : P → Set W`, modal satisfaction of `PaperLib.IntFormula.toModalFormula χ` coincides with
   intuitionistic forcing under `PaperLib.Order.interiorKripkeValuation U : P → UpperSet W`,
   equating `UnimodalFormula.FrameValid` of `PaperLib.IntFormula.toModalFormula χ` with
   `IntFormula.KripkeValidOn W χ`.
4. **Full Faithfulness and Finite $\mathbf{S4}$ Completeness**: equivalences (`List.TFAE` and
   pairwise `iff`s) of `IntProvable Γ φ` with semantic consequence across interior algebras,
   preorders, and partial orders; empty-context completeness across finite partially ordered
   $\mathbf{S4}$ frames and finite interior algebras; and `Fin 2` separation of raw classical
   excluded middle from its $\Box$-translated counterpart.

## Main definitions

- `PaperLib.UnimodalFormula.map`: functorial variable renaming on `UnimodalFormula`.
- `PaperLib.IntFormula.toModalFormula`: Gödel–McKinsey–Tarski box translation from
  `IntFormula P` to `UnimodalFormula P`.
- `PaperLib.ModalAlgebra.openValuation`: $\Box$-open valuation `P → ModalAlgebra.OpenElem A`
  induced by a modal valuation in an interior algebra.
- `PaperLib.Order.interiorKripkeValuation`: persistent interior Kripke valuation
  `P → UpperSet W` on a preorder.
- `PaperLib.KripkeFrame.ComplexAlgebra.instFinite`: finiteness of the full complex algebra over a
  finite Kripke frame.

## Main results

- `PaperLib.UnimodalFormula.map_id`, `PaperLib.UnimodalFormula.map_comp`,
  `PaperLib.UnimodalFormula.evalModalAlgebra_map`, `PaperLib.UnimodalFormula.satisfies_map`:
  functoriality and semantic naturality of variable renaming on `UnimodalFormula`.
- `PaperLib.IntFormula.toModalFormula_map`, `PaperLib.IntFormula.toModalFormula_injective`:
  naturality and syntactic injectivity of the Gödel–McKinsey–Tarski translation.
- `PaperLib.IntFormula.evalModalAlgebra_toModalFormula`,
  `PaperLib.IntFormula.isOpenElem_evalModalAlgebra_toModalFormula`,
  `PaperLib.IntFormula.toOpenElem_evalModalAlgebra_toModalFormula`,
  `PaperLib.IntFormula.evalModalAlgebra_toModalFormula_eq_top_iff`: algebraic evaluation identity
  in interior algebras.
- `PaperLib.IntFormula.satisfies_toModalFormula_iff`,
  `PaperLib.IntFormula.truthSet_toModalFormula`,
  `PaperLib.IntFormula.frameValid_toModalFormula_iff`: relational Kripke forcing and frame-validity
  bridge on preorders.
- `PaperLib.IntProvable.goedel_mckinsey_tarski_tfae`,
  `PaperLib.IntProvable.iff_forall_interiorAlgebra_evalModalAlgebra_eq_top`,
  `PaperLib.IntProvable.iff_forall_preorder_satisfies_toModalFormula`,
  `PaperLib.IntProvable.iff_forall_partialOrder_satisfies_toModalFormula`: strong faithfulness over
  an arbitrary intuitionistic theory `Γ`.
- `PaperLib.IntProvable.empty_iff_forall_finite_poset_frameValid_toModalFormula_univ`,
  `PaperLib.IntProvable.empty_iff_forall_finite_poset_frameValid_toModalFormula`,
  `PaperLib.IntProvable.empty_iff_forall_finite_interiorAlgebra_evalModalAlgebra_eq_top_univ`,
  `PaperLib.IntProvable.empty_iff_forall_finite_interiorAlgebra_evalModalAlgebra_eq_top`,
  `PaperLib.IntProvable.empty_goedel_mckinsey_tarski_tfae`,
  `PaperLib.UnimodalFormula.frameValid_em`,
  `PaperLib.IntFormula.not_frameValid_toModalFormula_em_fin2`,
  `PaperLib.IntFormula.exists_nontrivial_s4_frameValid_and_not_frameValid_toModalFormula`: finite
  $\mathbf{S4}$ frame and finite interior algebra completeness and `Fin 2` separation witnesses.

## References

- J. C. C. McKinsey and A. Tarski, *Some theorems about the sentential calculi of Lewis and
  Heyting*, Journal of Symbolic Logic **13** (1948), no. 1, 1–15, doi:10.2307/2268135.
- H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics*, Monografie Matematyczne
  **41**, PWN, Warsaw, 1963.
- L. Esakia, *Heyting Algebras: Duality Theory*, Trends in Logic **50**, Springer, 2019,
  doi:10.1007/978-3-030-12096-2.
- P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical
  Computer Science **53**, Cambridge University Press, 2001, doi:10.1017/cbo9781107050884.
* Safal Raman Aryal, *Intuitionistic logic, dual intuitionistic logic, and modality*,
  arXiv:2411.07363 (2024) (source licensed under CC BY 4.0).

## Tags

intuitionistic logic, modal logic, S4, Godel-McKinsey-Tarski translation, interior algebra,
Kripke semantics, finite model property
-/

public section

universe u v w

namespace PaperLib

/-! ### Functorial Variable Renaming on Unimodal Formulas -/

namespace UnimodalFormula
section Map
variable {P : Type u} {Q : Type v} {R : Type w}

/-- Functorial variable renaming `f_* : UnimodalFormula P → UnimodalFormula Q` along
`f : P → Q`. -/
@[expose]
def map (f : P → Q) : _root_.UnimodalFormula P → _root_.UnimodalFormula Q
  | .var p => .var (f p)
  | .bot => .bot
  | .imp φ ψ => .imp (map f φ) (map f ψ)
  | .box φ => .box (map f φ)

/-- Definitional unfolding of `PaperLib.UnimodalFormula.map`. -/
lemma map_def (f : P → Q) (φ : _root_.UnimodalFormula P) :
    map f φ = _root_.UnimodalFormula.casesOn φ (fun p ↦ _root_.UnimodalFormula.var (f p))
      _root_.UnimodalFormula.bot (fun ψ χ ↦ _root_.UnimodalFormula.imp (map f ψ) (map f χ))
      (fun ψ ↦ _root_.UnimodalFormula.box (map f ψ)) := by cases φ <;> rfl

/-- Variable renaming maps an atomic variable `var p` to `var (f p)`. -/
@[simp, grind =] lemma map_var (f : P → Q) (p : P) :
    map f (_root_.UnimodalFormula.var p) = _root_.UnimodalFormula.var (f p) := rfl

/-- Variable renaming fixes falsum `bot`. -/
@[simp, grind =] lemma map_bot (f : P → Q) :
    map f (_root_.UnimodalFormula.bot : _root_.UnimodalFormula P) =
      _root_.UnimodalFormula.bot := rfl

/-- Variable renaming commutes with classical implication `imp`. -/
@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : _root_.UnimodalFormula P) :
    map f (_root_.UnimodalFormula.imp φ ψ) = _root_.UnimodalFormula.imp (map f φ) (map f ψ) := rfl

/-- Variable renaming commutes with necessity `box`. -/
@[simp, grind =] lemma map_box (f : P → Q) (φ : _root_.UnimodalFormula P) :
    map f (_root_.UnimodalFormula.box φ) = _root_.UnimodalFormula.box (map f φ) := rfl

/-- Variable renaming commutes with derived classical negation `UnimodalFormula.neg`. -/
@[simp, grind =] lemma map_neg (f : P → Q) (φ : _root_.UnimodalFormula P) :
    map f φ.neg = (map f φ).neg := by
  rw [_root_.UnimodalFormula.neg_def, _root_.UnimodalFormula.neg_def, map_imp, map_bot]

/-- Variable renaming fixes derived verum `UnimodalFormula.top`. -/
@[simp, grind =] lemma map_top (f : P → Q) :
    map f (_root_.UnimodalFormula.top : _root_.UnimodalFormula P) =
      _root_.UnimodalFormula.top := by
  rw [_root_.UnimodalFormula.top_def, _root_.UnimodalFormula.top_def, map_neg, map_bot]

/-- Variable renaming commutes with derived disjunction `UnimodalFormula.or`. -/
@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : _root_.UnimodalFormula P) :
    map f (φ.or ψ) = (map f φ).or (map f ψ) := by
  rw [_root_.UnimodalFormula.or_def, _root_.UnimodalFormula.or_def, map_imp, map_neg]

/-- Variable renaming commutes with derived conjunction `UnimodalFormula.and`. -/
@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : _root_.UnimodalFormula P) :
    map f (φ.and ψ) = (map f φ).and (map f ψ) := by
  rw [_root_.UnimodalFormula.and_def, _root_.UnimodalFormula.and_def, map_neg, map_imp, map_neg]

/-- Variable renaming commutes with derived possibility `UnimodalFormula.diamond`. -/
@[simp, grind =] lemma map_diamond (f : P → Q) (φ : _root_.UnimodalFormula P) :
    map f φ.diamond = (map f φ).diamond := by
  rw [_root_.UnimodalFormula.diamond_def, _root_.UnimodalFormula.diamond_def, map_neg, map_box,
    map_neg]

/-- Renaming variables along `id` fixes every modal formula. -/
@[simp, grind =] theorem map_id (φ : _root_.UnimodalFormula P) : map id φ = φ := by
  induction φ <;> simp [*]

/-- Variable renaming on `UnimodalFormula` commutes with function composition. -/
@[simp, grind =] theorem map_comp (g : Q → R) (f : P → Q) (φ : _root_.UnimodalFormula P) :
    map (g ∘ f) φ = map g (map f φ) := by
  induction φ <;> simp [*]

/-- Evaluating `map f φ` in a modal algebra equals evaluating `φ` under `v ∘ f`. -/
@[simp, grind =] theorem evalModalAlgebra_map {A : Type*} [_root_.ModalAlgebra A] (f : P → Q)
    (v : Q → A) (φ : _root_.UnimodalFormula P) :
    _root_.UnimodalFormula.evalModalAlgebra v (map f φ) =
      _root_.UnimodalFormula.evalModalAlgebra (v ∘ f) φ := by
  induction φ <;> simp [*]

/-- Kripke satisfaction of `map f φ` under `U` coincides with satisfaction of `φ` under `U ∘ f`. -/
@[simp, grind =] theorem satisfies_map {W : Type*} (S : W → W → Prop) (f : P → Q)
    (U : Q → Set W) (w : W) (φ : _root_.UnimodalFormula P) :
    _root_.UnimodalFormula.satisfies S U w (map f φ) ↔
      _root_.UnimodalFormula.satisfies S (U ∘ f) w φ := by
  induction φ generalizing w <;> simp [*]

end Map
end UnimodalFormula

/-! ### Syntactic Gödel–McKinsey–Tarski Modal Translation -/

namespace IntFormula
section ToModalFormula
variable {P : Type u} {Q : Type v}

/-- The Gödel–McKinsey–Tarski modal box translation $(-)^{\Box} : \mathrm{Form}_{\mathrm{IPC}}(P)
\to \mathcal{L}_{\Box}(P)$, sending atomic variables `p` to `□p`, falsum to `⊥`, conjunction and
disjunction homomorphically to classical modal `and` and `or`, and implication `φ → ψ` to
`□(φ^□ → ψ^□)`. -/
@[expose]
def toModalFormula : _root_.IntFormula P → _root_.UnimodalFormula P
  | .var p => .box (.var p)
  | .bot => .bot
  | .and φ ψ => (toModalFormula φ).and (toModalFormula ψ)
  | .or φ ψ => (toModalFormula φ).or (toModalFormula ψ)
  | .imp φ ψ => .box ((toModalFormula φ).imp (toModalFormula ψ))

/-- Definitional unfolding of `PaperLib.IntFormula.toModalFormula`. -/
lemma toModalFormula_def (φ : _root_.IntFormula P) :
    toModalFormula φ = _root_.IntFormula.casesOn φ (fun p ↦ .box (.var p)) .bot
      (fun ψ χ ↦ (toModalFormula ψ).and (toModalFormula χ))
      (fun ψ χ ↦ (toModalFormula ψ).or (toModalFormula χ))
      (fun ψ χ ↦ .box ((toModalFormula ψ).imp (toModalFormula χ))) := by cases φ <;> rfl

/-- Atomic variables translate under `PaperLib.IntFormula.toModalFormula` to `□(var p)`. -/
@[simp, grind =] lemma toModalFormula_var (p : P) :
    toModalFormula (_root_.IntFormula.var p) = .box (.var p) := rfl

/-- Falsum `bot` translates under `PaperLib.IntFormula.toModalFormula` to
`UnimodalFormula.bot`. -/
@[simp, grind =] lemma toModalFormula_bot :
    toModalFormula (_root_.IntFormula.bot : _root_.IntFormula P) = .bot := rfl

/-- Conjunction translates homomorphically under `PaperLib.IntFormula.toModalFormula`. -/
@[simp, grind =] lemma toModalFormula_and (φ ψ : _root_.IntFormula P) :
    toModalFormula (φ.and ψ) = (toModalFormula φ).and (toModalFormula ψ) := rfl

/-- Disjunction translates homomorphically under `PaperLib.IntFormula.toModalFormula`. -/
@[simp, grind =] lemma toModalFormula_or (φ ψ : _root_.IntFormula P) :
    toModalFormula (φ.or ψ) = (toModalFormula φ).or (toModalFormula ψ) := rfl

/-- Implication translates under `PaperLib.IntFormula.toModalFormula` to `□(φ^□ → ψ^□)`. -/
@[simp, grind =] lemma toModalFormula_imp (φ ψ : _root_.IntFormula P) :
    toModalFormula (φ.imp ψ) = .box ((toModalFormula φ).imp (toModalFormula ψ)) := rfl

/-- Intuitionistic negation translates to boxed classical negation: `(¬φ)^□ = □(¬(φ^□))`. -/
@[simp, grind =] theorem toModalFormula_neg (φ : _root_.IntFormula P) :
    toModalFormula φ.neg = .box (toModalFormula φ).neg := by
  rw [_root_.IntFormula.neg_def, toModalFormula_imp, toModalFormula_bot,
    _root_.UnimodalFormula.neg_def]

/-- Intuitionistic verum translates to boxed classical verum: `⊤^□ = □⊤`. -/
@[simp, grind =] theorem toModalFormula_top :
    toModalFormula (_root_.IntFormula.top : _root_.IntFormula P) = .box .top := by
  rw [_root_.IntFormula.top_def, toModalFormula_imp, toModalFormula_bot,
    _root_.UnimodalFormula.top_def, _root_.UnimodalFormula.neg_def]

/-- Intuitionistic bi-implication translates to the conjunction of boxed classical
implications. -/
@[grind =] theorem toModalFormula_biimp (φ ψ : _root_.IntFormula P) :
    toModalFormula (φ.biimp ψ) =
      (_root_.UnimodalFormula.box ((toModalFormula φ).imp (toModalFormula ψ))).and
        (_root_.UnimodalFormula.box ((toModalFormula ψ).imp (toModalFormula φ))) := by
  rw [_root_.IntFormula.biimp_def, toModalFormula_and, toModalFormula_imp, toModalFormula_imp]

/-- Naturality of the Gödel–McKinsey–Tarski translation under variable renaming `f : P → Q`. -/
@[simp, grind =] theorem toModalFormula_map (f : P → Q) (φ : _root_.IntFormula P) :
    toModalFormula (φ.map f) = UnimodalFormula.map f (toModalFormula φ) := by
  induction φ <;> simp [*]

/-- The Gödel–McKinsey–Tarski translation `PaperLib.IntFormula.toModalFormula` is syntactically
injective. -/
theorem toModalFormula_injective :
    Function.Injective (toModalFormula : _root_.IntFormula P → _root_.UnimodalFormula P) := by
  intro φ
  induction φ with
  | var p =>
    intro ψ h
    cases ψ with
    | var q =>
      exact congrArg _root_.IntFormula.var
        (_root_.UnimodalFormula.var.inj (_root_.UnimodalFormula.box.inj h))
    | bot => cases h
    | and _ _ =>
      rw [toModalFormula_var, toModalFormula_and, _root_.UnimodalFormula.and_def,
        _root_.UnimodalFormula.neg_def] at h
      cases h
    | or _ _ =>
      rw [toModalFormula_var, toModalFormula_or, _root_.UnimodalFormula.or_def] at h
      cases h
    | imp _ _ => cases _root_.UnimodalFormula.box.inj h
  | bot =>
    intro ψ h
    cases ψ with
    | bot => rfl
    | var _ | imp _ _ => cases h
    | and _ _ =>
      rw [toModalFormula_bot, toModalFormula_and, _root_.UnimodalFormula.and_def,
        _root_.UnimodalFormula.neg_def] at h
      cases h
    | or _ _ =>
      rw [toModalFormula_bot, toModalFormula_or, _root_.UnimodalFormula.or_def] at h
      cases h
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | and ψ₁ ψ₂ =>
      rw [toModalFormula_and, toModalFormula_and, _root_.UnimodalFormula.and_def,
        _root_.UnimodalFormula.and_def, _root_.UnimodalFormula.neg_def,
        _root_.UnimodalFormula.neg_def, _root_.UnimodalFormula.neg_def,
        _root_.UnimodalFormula.neg_def] at h
      have h' := _root_.UnimodalFormula.imp.inj (_root_.UnimodalFormula.imp.inj h).1
      exact congrArg₂ _root_.IntFormula.and (ih₁ h'.1)
        (ih₂ (_root_.UnimodalFormula.imp.inj h'.2).1)
    | var _ | bot | imp _ _ =>
      rw [toModalFormula_and, _root_.UnimodalFormula.and_def, _root_.UnimodalFormula.neg_def] at h
      cases h
    | or _ _ =>
      rw [toModalFormula_and, toModalFormula_or, _root_.UnimodalFormula.and_def,
        _root_.UnimodalFormula.or_def, _root_.UnimodalFormula.neg_def,
        _root_.UnimodalFormula.neg_def] at h
      have himp := (_root_.UnimodalFormula.imp.inj h).1
      rw [_root_.UnimodalFormula.neg_def] at himp
      cases (_root_.UnimodalFormula.imp.inj himp).2
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | or ψ₁ ψ₂ =>
      rw [toModalFormula_or, toModalFormula_or, _root_.UnimodalFormula.or_def,
        _root_.UnimodalFormula.or_def, _root_.UnimodalFormula.neg_def,
        _root_.UnimodalFormula.neg_def] at h
      exact congrArg₂ _root_.IntFormula.or
        (ih₁ (_root_.UnimodalFormula.imp.inj (_root_.UnimodalFormula.imp.inj h).1).1)
        (ih₂ (_root_.UnimodalFormula.imp.inj h).2)
    | var _ | bot | imp _ _ =>
      rw [toModalFormula_or, _root_.UnimodalFormula.or_def] at h
      cases h
    | and _ _ =>
      rw [toModalFormula_or, toModalFormula_and, _root_.UnimodalFormula.or_def,
        _root_.UnimodalFormula.and_def, _root_.UnimodalFormula.neg_def,
        _root_.UnimodalFormula.neg_def] at h
      have himp := (_root_.UnimodalFormula.imp.inj h).1
      rw [_root_.UnimodalFormula.neg_def] at himp
      cases (_root_.UnimodalFormula.imp.inj himp).2
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | imp ψ₁ ψ₂ =>
      have h' := _root_.UnimodalFormula.imp.inj (_root_.UnimodalFormula.box.inj h)
      exact congrArg₂ _root_.IntFormula.imp (ih₁ h'.1) (ih₂ h'.2)
    | var _ => cases _root_.UnimodalFormula.box.inj h
    | bot => cases h
    | and _ _ =>
      rw [toModalFormula_imp, toModalFormula_and, _root_.UnimodalFormula.and_def,
        _root_.UnimodalFormula.neg_def] at h
      cases h
    | or _ _ =>
      rw [toModalFormula_imp, toModalFormula_or, _root_.UnimodalFormula.or_def] at h
      cases h

/-- Injectivity of `PaperLib.IntFormula.toModalFormula` in `↔` form. -/
@[simp, grind =] lemma toModalFormula_inj {φ ψ : _root_.IntFormula P} :
    toModalFormula φ = toModalFormula ψ ↔ φ = ψ :=
  toModalFormula_injective.eq_iff

end ToModalFormula
end IntFormula

/-! ### Algebraic Evaluation Identity in Interior ($\mathbf{S4}$) Modal Algebras -/

namespace ModalAlgebra
section OpenValuation
variable {P : Type u} {A : Type*} [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A]

/-- Open valuation $v_{\mathcal{O}} : P \to \mathcal{O}(A)$ induced by a modal valuation
`v : P → A` in an interior algebra `A`, defined by $v_{\mathcal{O}}(p) = \Box v(p)$. -/
@[expose]
def openValuation (v : P → A) : P → _root_.ModalAlgebra.OpenElem A :=
  fun p ↦ _root_.ModalAlgebra.toOpenElem (v p)

/-- Definitional unfolding of `PaperLib.ModalAlgebra.openValuation`. -/
lemma openValuation_def (v : P → A) :
    openValuation v = fun p ↦ _root_.ModalAlgebra.toOpenElem (v p) := rfl

/-- Pointwise evaluation of `PaperLib.ModalAlgebra.openValuation v` at a variable `p : P`. -/
@[simp, grind =] lemma openValuation_apply (v : P → A) (p : P) :
    openValuation v p = _root_.ModalAlgebra.toOpenElem (v p) := rfl

/-- Underlying element of `PaperLib.ModalAlgebra.openValuation v p` in `A` is `box (v p)`. -/
@[simp, norm_cast, grind =] lemma coe_openValuation_apply (v : P → A) (p : P) :
    ((openValuation v p : _root_.ModalAlgebra.OpenElem A) : A) = _root_.ModalAlgebra.box (v p) :=
  _root_.ModalAlgebra.coe_toOpenElem (v p)

/-- When `v₀ : P → ModalAlgebra.OpenElem A` already takes $\Box$-open values, `openValuation`
applied to its coercion into `A` recovers `v₀`. -/
@[simp] theorem openValuation_coe (v₀ : P → _root_.ModalAlgebra.OpenElem A) :
    openValuation (fun p ↦ (v₀ p : A)) = v₀ := by
  funext p
  exact _root_.ModalAlgebra.toOpenElem_coe (v₀ p)

/-- Naturality of `PaperLib.ModalAlgebra.openValuation` along a modal homomorphism
`f : ModalHom A B` between interior algebras. -/
@[simp] theorem openElemHom_comp_openValuation {B : Type*} [_root_.ModalAlgebra B]
    [_root_.ModalAlgebra.IsInteriorAlgebra B] (f : ModalHom A B) (v : P → A) :
    f.openElemHom ∘ openValuation v = openValuation (f ∘ v) := by
  funext p
  exact ModalHom.openElemHom_toOpenElem f (v p)

end OpenValuation
end ModalAlgebra

namespace IntFormula
section InteriorEvaluation
variable {P : Type u} {A : Type*} [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A]

/-- Algebraic evaluation identity for the Gödel–McKinsey–Tarski translation: in any interior
algebra `A` under any modal valuation `v : P → A`, evaluating `toModalFormula χ` in `A` coincides
with the underlying element of the Heyting evaluation of `χ` in `ModalAlgebra.OpenElem A` under
`PaperLib.ModalAlgebra.openValuation v`. -/
@[simp, grind =] theorem evalModalAlgebra_toModalFormula (v : P → A) (χ : _root_.IntFormula P) :
    _root_.UnimodalFormula.evalModalAlgebra v (toModalFormula χ) =
      ((χ.eval (ModalAlgebra.openValuation v) : _root_.ModalAlgebra.OpenElem A) : A) := by
  induction χ with
  | var _ | bot => simp
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ | imp _ _ ihφ ihψ => simp [ihφ, ihψ]

/-- For every intuitionistic formula `χ` and modal valuation `v : P → A` in an interior algebra,
`UnimodalFormula.evalModalAlgebra v (toModalFormula χ)` is $\Box$-open (`box x = x`). -/
theorem isOpenElem_evalModalAlgebra_toModalFormula (v : P → A) (χ : _root_.IntFormula P) :
    _root_.ModalAlgebra.IsOpenElem
      (_root_.UnimodalFormula.evalModalAlgebra v (toModalFormula χ)) := by
  rw [evalModalAlgebra_toModalFormula]
  exact (χ.eval (ModalAlgebra.openValuation v)).isOpenElem

/-- Applying `ModalAlgebra.toOpenElem` to the modal evaluation of `toModalFormula χ` recovers
`χ.eval (PaperLib.ModalAlgebra.openValuation v)`. -/
@[grind =] theorem toOpenElem_evalModalAlgebra_toModalFormula (v : P → A)
    (χ : _root_.IntFormula P) :
    _root_.ModalAlgebra.toOpenElem (_root_.UnimodalFormula.evalModalAlgebra v (toModalFormula χ)) =
      χ.eval (ModalAlgebra.openValuation v) := by
  rw [evalModalAlgebra_toModalFormula, _root_.ModalAlgebra.toOpenElem_coe]

/-- Top-element bridge in an interior algebra: `toModalFormula χ` evaluates to `⊤` in `A` under `v`
if and only if `χ` evaluates to `⊤` in `ModalAlgebra.OpenElem A` under
`PaperLib.ModalAlgebra.openValuation v`. -/
@[grind =] theorem evalModalAlgebra_toModalFormula_eq_top_iff (v : P → A)
    (χ : _root_.IntFormula P) :
    _root_.UnimodalFormula.evalModalAlgebra v (toModalFormula χ) = ⊤ ↔
      χ.eval (ModalAlgebra.openValuation v) = ⊤ := by
  rw [evalModalAlgebra_toModalFormula, ← _root_.ModalAlgebra.OpenElem.coe_top,
    _root_.ModalAlgebra.OpenElem.coe_inj]

/-- When `v₀ : P → ModalAlgebra.OpenElem A` already assigns $\Box$-open elements, modal evaluation
of `toModalFormula χ` under `(↑) ∘ v₀` equals `((χ.eval v₀ : ModalAlgebra.OpenElem A) : A)`. -/
theorem evalModalAlgebra_coe_toModalFormula (v₀ : P → _root_.ModalAlgebra.OpenElem A)
    (χ : _root_.IntFormula P) :
    _root_.UnimodalFormula.evalModalAlgebra (fun p ↦ (v₀ p : A)) (toModalFormula χ) =
      ((χ.eval v₀ : _root_.ModalAlgebra.OpenElem A) : A) := by
  rw [evalModalAlgebra_toModalFormula, ModalAlgebra.openValuation_coe]

end InteriorEvaluation
end IntFormula

/-! ### Relational Kripke Forcing Identity on Preorders -/

namespace Order
section InteriorKripkeValuation
variable {P : Type u} {W : Type*} [Preorder W]

/-- Persistent interior Kripke valuation $U^{\circ} : P \to \mathcal{U}(W)$ induced by a subset
valuation `U : P → Set W` on a preorder `(W, ≤)`, sending `p` to the upper set
$\Box_{\le}(U(p)) = \{w \in W \mid \forall u \ge w,\, u \in U(p)\}$. -/
@[expose]
def interiorKripkeValuation (U : P → Set W) (p : P) : UpperSet W :=
  ⟨_root_.KripkeFrame.boxRel (· ≤ ·) (U p), fun _ _ hab ha _ hbc ↦ ha _ (hab.trans hbc)⟩

/-- Underlying carrier set of `PaperLib.Order.interiorKripkeValuation U p` is
`boxRel (· ≤ ·) (U p)`. -/
@[simp, grind =] lemma coe_interiorKripkeValuation (U : P → Set W) (p : P) :
    (interiorKripkeValuation U p : Set W) = _root_.KripkeFrame.boxRel (· ≤ ·) (U p) := rfl

/-- Membership in `PaperLib.Order.interiorKripkeValuation U p` is universal membership in `U p`
above `w`. -/
@[grind =] lemma mem_interiorKripkeValuation_iff {U : P → Set W} {p : P} {w : W} :
    w ∈ interiorKripkeValuation U p ↔ ∀ u, w ≤ u → u ∈ U p := Iff.rfl

/-- When `V : P → UpperSet W` is already persistent, `interiorKripkeValuation` applied to its set
coercion recovers `V`. -/
@[simp] theorem interiorKripkeValuation_coe (V : P → UpperSet W) :
    interiorKripkeValuation (fun p ↦ (V p : Set W)) = V := by
  funext p
  ext w
  exact Set.ext_iff.mp (_root_.KripkeFrame.boxRel_preorder_eq_self_iff.mpr (V p).upper) w

/-- Preorder pseudo-epimorphisms commute with `PaperLib.Order.interiorKripkeValuation` via
`UpperSet.comap`. -/
theorem interiorKripkeValuation_preimage_of_pseudoEpimorphism {W' : Type*} [Preorder W']
    {F : Type*} [FunLike F W W'] [PseudoEpimorphismClass F W W'] (f : F) (U' : P → Set W')
    (p : P) :
    interiorKripkeValuation (fun q ↦ f ⁻¹' U' q) p =
      UpperSet.comap (OrderHom.ofClass f) (interiorKripkeValuation U' p) := by
  ext w
  change (∀ u, w ≤ u → f u ∈ U' p) ↔ ∀ u', f w ≤ u' → u' ∈ U' p
  refine ⟨fun h u' hfwu' ↦ ?_, fun h u hwu ↦ h (f u) (OrderHomClass.monotone f hwu)⟩
  obtain ⟨u, hwu, rfl⟩ := exists_map_eq_of_map_le f hfwu'
  exact h u hwu

end InteriorKripkeValuation
end Order

namespace IntFormula
section RelationalKripkeBridge
variable {P : Type u} {W : Type*} [Preorder W]

/-- Relational Kripke forcing identity for the Gödel–McKinsey–Tarski translation: on any preorder
`(W, ≤)`, modal satisfaction of `toModalFormula χ` under `U : P → Set W` at `w : W` coincides with
intuitionistic Kripke forcing of `χ` under `PaperLib.Order.interiorKripkeValuation U`. -/
@[simp, grind =] theorem satisfies_toModalFormula_iff (U : P → Set W) (w : W)
    (χ : _root_.IntFormula P) :
    _root_.UnimodalFormula.satisfies (· ≤ ·) U w (toModalFormula χ) ↔
      _root_.IntFormula.Forces (Order.interiorKripkeValuation U) w χ := by
  induction χ generalizing w with
  | var _ | bot => simp [Order.mem_interiorKripkeValuation_iff]
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ => simp [ihφ, ihψ]
  | imp _ _ ihφ ihψ =>
    simp only [toModalFormula_imp, _root_.UnimodalFormula.satisfies_box,
      _root_.UnimodalFormula.satisfies_imp, _root_.IntFormula.forces_imp]
    exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ imp_congr (ihφ u) (ihψ u)

/-- On any preorder `(W, ≤)`, for a persistent valuation `V : P → UpperSet W`, modal Kripke
satisfaction of `toModalFormula χ` under `(↑) ∘ V` coincides with `Forces V w χ`. -/
theorem satisfies_coe_toModalFormula_iff (V : P → UpperSet W) (w : W)
    (χ : _root_.IntFormula P) :
    _root_.UnimodalFormula.satisfies (· ≤ ·) (fun p ↦ (V p : Set W)) w (toModalFormula χ) ↔
      _root_.IntFormula.Forces V w χ := by
  rw [satisfies_toModalFormula_iff, Order.interiorKripkeValuation_coe]

/-- The modal truth set of `toModalFormula χ` on `(W, ≤)` under `U : P → Set W` equals the
underlying set of `forcingUpperSet (PaperLib.Order.interiorKripkeValuation U) χ`. -/
@[simp, grind =] theorem truthSet_toModalFormula (U : P → Set W) (χ : _root_.IntFormula P) :
    _root_.UnimodalFormula.truthSet (· ≤ ·) U (toModalFormula χ) =
      (_root_.IntFormula.forcingUpperSet (Order.interiorKripkeValuation U) χ : Set W) := by
  ext w
  simp

/-- Frame validity bridge on any preorder `(W, ≤)`: `toModalFormula χ` is unimodally frame-valid
on `(W, ≤)` across all subset valuations `U : P → Set W` if and only if `χ` is intuitionistically
Kripke-valid on `W` across all persistent valuations `V : P → UpperSet W`. -/
@[grind =] theorem frameValid_toModalFormula_iff (χ : _root_.IntFormula P) :
    _root_.UnimodalFormula.FrameValid ((· ≤ ·) : W → W → Prop) (toModalFormula χ) ↔
      _root_.IntFormula.KripkeValidOn W χ := by
  simp only [_root_.UnimodalFormula.frameValid_iff, _root_.IntFormula.kripkeValidOn_iff,
    _root_.IntFormula.validInKripke_iff]
  exact ⟨fun h V w ↦ (satisfies_coe_toModalFormula_iff V w χ).mp
      (h (fun p ↦ (V p : Set W)) w),
    fun h U w ↦ (satisfies_toModalFormula_iff U w χ).mpr
      (h (Order.interiorKripkeValuation U) w)⟩

end RelationalKripkeBridge
end IntFormula

/-! ### Full Gödel–McKinsey–Tarski Faithfulness and Finite $\mathbf{S4}$ Completeness -/

namespace KripkeFrame.ComplexAlgebra

/-- The full complex algebra `KripkeFrame.ComplexAlgebra R` over any finite Kripke frame `W` is
finite. -/
instance instFinite {W : Type*} [Finite W] (R : W → W → Prop) :
    Finite (_root_.KripkeFrame.ComplexAlgebra R) :=
  Finite.of_equiv (Set W) _root_.KripkeFrame.ComplexAlgebra.ofSet

end KripkeFrame.ComplexAlgebra

namespace IntProvable
section GoedelMcKinseyTarski
variable {P : Type u} {Γ : Set (_root_.IntFormula P)} {φ : _root_.IntFormula P}

/-- Soundness of `IntProvable Γ φ` in arbitrary interior ($\mathbf{S4}$) modal algebras via the
Gödel–McKinsey–Tarski translation. -/
theorem evalModalAlgebra_toModalFormula_eq_top {A : Type*} [_root_.ModalAlgebra A]
    [_root_.ModalAlgebra.IsInteriorAlgebra A] {v : P → A} (hprov : _root_.IntProvable Γ φ)
    (hΓ : ∀ ψ ∈ Γ, _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula ψ) = ⊤) :
    _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula φ) = ⊤ :=
  (IntFormula.evalModalAlgebra_toModalFormula_eq_top_iff v φ).mpr <|
    hprov.eval_eq_top <| _root_.IntFormula.modelsTheory_iff.mpr fun ψ hψ ↦
      (IntFormula.evalModalAlgebra_toModalFormula_eq_top_iff v ψ).mp (hΓ ψ hψ)

/-- Local soundness of `IntProvable Γ φ` on arbitrary preorders `(W, ≤)` and arbitrary subset
valuations `U : P → Set W` via the Gödel–McKinsey–Tarski translation. -/
theorem satisfies_toModalFormula_of_forall {W : Type*} [Preorder W] {U : P → Set W} {w : W}
    (hprov : _root_.IntProvable Γ φ)
    (hΓ : ∀ ψ ∈ Γ,
      _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula ψ)) :
    _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula φ) :=
  (IntFormula.satisfies_toModalFormula_iff U w φ).mpr <|
    hprov.forces_of_forall_forces fun ψ hψ ↦
      (IntFormula.satisfies_toModalFormula_iff U w ψ).mp (hΓ ψ hψ)

/-- Strong algebraic faithfulness of the Gödel–McKinsey–Tarski translation: `Γ ⊢_IPC φ` holds iff
`toModalFormula φ` evaluates to `⊤` in every interior algebra `A : Type u` under every modal
valuation `v : P → A` sending each `toModalFormula ψ` (`ψ ∈ Γ`) to `⊤`. -/
theorem iff_forall_interiorAlgebra_evalModalAlgebra_eq_top :
    _root_.IntProvable Γ φ ↔
      ∀ (A : Type u) [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A] (v : P → A),
        (∀ ψ ∈ Γ,
          _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula ψ) = ⊤) →
          _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula φ) = ⊤ := by
  refine ⟨fun h _ _ _ _ hΓ ↦ evalModalAlgebra_toModalFormula_eq_top h hΓ, fun hall ↦ ?_⟩
  let H := IntLindenbaum Γ
  let A :=
    _root_.KripkeFrame.ComplexAlgebra ((· ≤ ·) : HeytingSpectrum H → HeytingSpectrum H → Prop)
  let e := HeytingAlgebra.toComplexOpenElemHom H
  let v₀ : P → _root_.ModalAlgebra.OpenElem A := e ∘ fun p ↦ IntLindenbaum.mk Γ (.var p)
  have hΓ : ∀ ψ ∈ Γ,
      _root_.UnimodalFormula.evalModalAlgebra (fun p ↦ (v₀ p : A))
        (IntFormula.toModalFormula ψ) = ⊤ := by
    intro ψ hψ
    rw [IntFormula.evalModalAlgebra_coe_toModalFormula, ← HeytingHomClass.map_intFormula_eval e,
      IntLindenbaum.eval_mk_var, IntLindenbaum.mk_eq_top_iff.mpr (.hyp hψ), map_top,
      _root_.ModalAlgebra.OpenElem.coe_top]
  have hφ := hall A (fun p ↦ (v₀ p : A)) hΓ
  rw [IntFormula.evalModalAlgebra_coe_toModalFormula, ← _root_.ModalAlgebra.OpenElem.coe_top,
    _root_.ModalAlgebra.OpenElem.coe_inj, ← HeytingHomClass.map_intFormula_eval e,
    IntLindenbaum.eval_mk_var, ← map_top e] at hφ
  exact IntLindenbaum.mk_eq_top_iff.mp (HeytingAlgebra.toComplexOpenElemHom_injective H hφ)

/-- Strong relational faithfulness over preorders: `Γ ⊢_IPC φ` holds iff on every preorder
`W : Type u`, under every modal valuation `U : P → Set W`, and at every world `w : W` satisfying
`toModalFormula ψ` for all `ψ ∈ Γ`, `w` satisfies `toModalFormula φ`. -/
theorem iff_forall_preorder_satisfies_toModalFormula :
    _root_.IntProvable Γ φ ↔
      ∀ (W : Type u) [Preorder W] (U : P → Set W) (w : W),
        (∀ ψ ∈ Γ,
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula ψ)) →
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula φ) := by
  refine ⟨fun h _ _ _ _ hΓ ↦ satisfies_toModalFormula_of_forall h hΓ, fun hall ↦ ?_⟩
  rw [_root_.IntProvable.iff_kripkeEntails, _root_.IntFormula.kripkeEntails_iff]
  intro W _ V w hΓ
  exact (IntFormula.satisfies_coe_toModalFormula_iff V w φ).mp <|
    hall W (fun p ↦ (V p : Set W)) w fun ψ hψ ↦
      (IntFormula.satisfies_coe_toModalFormula_iff V w ψ).mpr (hΓ ψ hψ)

/-- Strong relational faithfulness over partial orders: `Γ ⊢_IPC φ` holds iff on every partial
order `W : Type u`, under every modal valuation `U : P → Set W`, and at every world `w : W`
satisfying `toModalFormula ψ` for all `ψ ∈ Γ`, `w` satisfies `toModalFormula φ`. -/
theorem iff_forall_partialOrder_satisfies_toModalFormula :
    _root_.IntProvable Γ φ ↔
      ∀ (W : Type u) [PartialOrder W] (U : P → Set W) (w : W),
        (∀ ψ ∈ Γ,
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula ψ)) →
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula φ) := by
  refine ⟨fun h _ _ _ _ hΓ ↦ satisfies_toModalFormula_of_forall h hΓ, fun hall ↦ ?_⟩
  rw [_root_.IntProvable.iff_forall_partialOrder_forces]
  intro W _ V w hΓ
  exact (IntFormula.satisfies_coe_toModalFormula_iff V w φ).mp <|
    hall W (fun p ↦ (V p : Set W)) w fun ψ hψ ↦
      (IntFormula.satisfies_coe_toModalFormula_iff V w ψ).mpr (hΓ ψ hψ)

/-- Four-way `List.TFAE` for strong faithfulness of the Gödel–McKinsey–Tarski embedding over an
arbitrary intuitionistic theory `Γ : Set (IntFormula P)`:
1. Intuitionistic Hilbert provability `IntProvable Γ φ`;
2. Algebraic consequence in all interior ($\mathbf{S4}$) modal algebras `A : Type u`;
3. Local relational modal consequence across all preorders `W : Type u`;
4. Local relational modal consequence across all partial orders `W : Type u`. -/
theorem goedel_mckinsey_tarski_tfae (Γ : Set (_root_.IntFormula P)) (φ : _root_.IntFormula P) :
    [_root_.IntProvable Γ φ,
      ∀ (A : Type u) [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A] (v : P → A),
        (∀ ψ ∈ Γ,
          _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula ψ) = ⊤) →
          _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula φ) = ⊤,
      ∀ (W : Type u) [Preorder W] (U : P → Set W) (w : W),
        (∀ ψ ∈ Γ,
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula ψ)) →
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula φ),
      ∀ (W : Type u) [PartialOrder W] (U : P → Set W) (w : W),
        (∀ ψ ∈ Γ,
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula ψ)) →
          _root_.UnimodalFormula.satisfies (· ≤ ·) U w (IntFormula.toModalFormula φ)].TFAE := by
  tfae_have 1 ↔ 2 := iff_forall_interiorAlgebra_evalModalAlgebra_eq_top
  tfae_have 1 ↔ 3 := iff_forall_preorder_satisfies_toModalFormula
  tfae_have 3 → 4 := fun h W _ U w hΓ ↦ h W U w hΓ
  tfae_have 4 → 1 := iff_forall_partialOrder_satisfies_toModalFormula.mpr
  tfae_finish

/-- Universe-polymorphic empty-context finite $\mathbf{S4}$ poset frame completeness across
`Type v`. -/
theorem empty_iff_forall_finite_poset_frameValid_toModalFormula_univ :
    _root_.IntProvable (∅ : Set (_root_.IntFormula P)) φ ↔
      ∀ (W : Type v) [PartialOrder W] [Finite W],
        _root_.UnimodalFormula.FrameValid ((· ≤ ·) : W → W → Prop)
          (IntFormula.toModalFormula φ) := by
  rw [_root_.IntProvable.iff_forall_finite_poset_kripkeValidOn_univ]
  exact forall_congr' fun W ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    (IntFormula.frameValid_toModalFormula_iff φ).symm

/-- Empty-context finite $\mathbf{S4}$ poset frame completeness (`Type 0`): `∅ ⊢_IPC φ` holds iff
`toModalFormula φ` is unimodally frame-valid on every finite partially ordered frame `W : Type`. -/
theorem empty_iff_forall_finite_poset_frameValid_toModalFormula :
    _root_.IntProvable (∅ : Set (_root_.IntFormula P)) φ ↔
      ∀ (W : Type) [PartialOrder W] [Finite W],
        _root_.UnimodalFormula.FrameValid ((· ≤ ·) : W → W → Prop)
          (IntFormula.toModalFormula φ) :=
  empty_iff_forall_finite_poset_frameValid_toModalFormula_univ.{u, 0}

/-- Universe-polymorphic empty-context finite interior algebra completeness across `Type v`. -/
theorem empty_iff_forall_finite_interiorAlgebra_evalModalAlgebra_eq_top_univ :
    _root_.IntProvable (∅ : Set (_root_.IntFormula P)) φ ↔
      ∀ (A : Type v) [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A]
        [Finite A] (v : P → A),
        _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula φ) = ⊤ := by
  refine ⟨fun h _ _ _ _ v ↦
    (IntFormula.evalModalAlgebra_toModalFormula_eq_top_iff v φ).mpr
      (h.eval_eq_top (_root_.IntFormula.modelsTheory_empty _)),
    fun hall ↦ empty_iff_forall_finite_poset_frameValid_toModalFormula_univ.{u, v}.mpr
      fun W _ _ U w ↦ ?_⟩
  let R : W → W → Prop := (· ≤ ·)
  have htop := hall (_root_.KripkeFrame.ComplexAlgebra R)
    (fun p ↦ _root_.KripkeFrame.ComplexAlgebra.ofSet (R := R) (U p))
  have hset : _root_.KripkeFrame.ComplexAlgebra.ofSet (R := R)
      (_root_.UnimodalFormula.truthSet R U (IntFormula.toModalFormula φ)) = ⊤ := by
    rw [_root_.UnimodalFormula.ofSet_truthSet_eq_evalModalAlgebra]
    exact htop
  have hw : w ∈ (⊤ : _root_.KripkeFrame.ComplexAlgebra R) := trivial
  rw [← hset, _root_.KripkeFrame.ComplexAlgebra.mem_ofSet_iff,
    _root_.UnimodalFormula.mem_truthSet_iff] at hw
  exact hw

/-- Empty-context finite interior algebra completeness (`Type 0`): `∅ ⊢_IPC φ` holds iff
`toModalFormula φ` evaluates to `⊤` in every finite interior modal algebra `A : Type` under every
valuation `v : P → A`. -/
theorem empty_iff_forall_finite_interiorAlgebra_evalModalAlgebra_eq_top :
    _root_.IntProvable (∅ : Set (_root_.IntFormula P)) φ ↔
      ∀ (A : Type) [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A]
        [Finite A] (v : P → A),
        _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula φ) = ⊤ :=
  empty_iff_forall_finite_interiorAlgebra_evalModalAlgebra_eq_top_univ.{u, 0}

/-- Five-way `List.TFAE` for empty-context Gödel–McKinsey–Tarski completeness across finite
partially ordered $\mathbf{S4}$ frames and finite interior ($\mathbf{S4}$) algebras (in `Type` and
`Type u`):
1. `IntProvable ∅ φ`;
2. Frame validity of `toModalFormula φ` on all finite partial orders `W : Type`;
3. Frame validity of `toModalFormula φ` on all finite partial orders `W : Type u`;
4. Algebraic validity of `toModalFormula φ` in all finite interior algebras `A : Type`;
5. Algebraic validity of `toModalFormula φ` in all finite interior algebras `A : Type u`. -/
theorem empty_goedel_mckinsey_tarski_tfae (φ : _root_.IntFormula P) :
    [_root_.IntProvable (∅ : Set (_root_.IntFormula P)) φ,
      ∀ (W : Type) [PartialOrder W] [Finite W],
        _root_.UnimodalFormula.FrameValid ((· ≤ ·) : W → W → Prop)
          (IntFormula.toModalFormula φ),
      ∀ (W : Type u) [PartialOrder W] [Finite W],
        _root_.UnimodalFormula.FrameValid ((· ≤ ·) : W → W → Prop)
          (IntFormula.toModalFormula φ),
      ∀ (A : Type) [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A]
        [Finite A] (v : P → A),
        _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula φ) = ⊤,
      ∀ (A : Type u) [_root_.ModalAlgebra A] [_root_.ModalAlgebra.IsInteriorAlgebra A]
        [Finite A] (v : P → A),
        _root_.UnimodalFormula.evalModalAlgebra v (IntFormula.toModalFormula φ) = ⊤].TFAE := by
  tfae_have 1 ↔ 2 := empty_iff_forall_finite_poset_frameValid_toModalFormula
  tfae_have 1 ↔ 3 := empty_iff_forall_finite_poset_frameValid_toModalFormula_univ
  tfae_have 1 ↔ 4 := empty_iff_forall_finite_interiorAlgebra_evalModalAlgebra_eq_top
  tfae_have 1 ↔ 5 := empty_iff_forall_finite_interiorAlgebra_evalModalAlgebra_eq_top_univ
  tfae_finish

end GoedelMcKinseyTarski
end IntProvable

/-! ### Nontrivial Separation Witnesses (`Fin 2` Excluded-Middle Separation) -/

section Witnesses

/-- Every raw classical excluded-middle modal formula `φ.or φ.neg` is valid on every unimodal
Kripke frame `(W, R)`. -/
theorem UnimodalFormula.frameValid_em {P W : Type*} (R : W → W → Prop)
    (φ : _root_.UnimodalFormula P) :
    _root_.UnimodalFormula.FrameValid R (φ.or φ.neg) := fun U w ↦ by
  classical
  rw [_root_.UnimodalFormula.satisfies_or, _root_.UnimodalFormula.satisfies_neg]
  exact em (_root_.UnimodalFormula.satisfies R U w φ)

namespace IntFormula

/-- On the two-element $\mathbf{S4}$ chain `(Fin 2, ≤)`, the translated excluded-middle formula
`toModalFormula ((var p).or (var p).neg)` (`□p ∨ □¬□p`) is NOT frame-valid: under `U _ = {1}`,
world `0` satisfies neither `□p` (since `0 ∉ U p`) nor `□¬□p` (since `0 ≤ 1` and `1` satisfies
`□p`). -/
theorem not_frameValid_toModalFormula_em_fin2 {P : Type u} (p : P) :
    ¬ _root_.UnimodalFormula.FrameValid ((· ≤ ·) : Fin 2 → Fin 2 → Prop)
      (toModalFormula ((_root_.IntFormula.var p).or (_root_.IntFormula.var p).neg)) := by
  intro hvalid
  have h0 := hvalid (fun _ ↦ {(1 : Fin 2)}) (0 : Fin 2)
  rw [toModalFormula_or, toModalFormula_var, toModalFormula_neg, toModalFormula_var,
    _root_.UnimodalFormula.satisfies_or, _root_.UnimodalFormula.satisfies_box,
    _root_.UnimodalFormula.satisfies_box] at h0
  rcases h0 with hleft | hright
  · have h01 : (0 : Fin 2) = 1 := by simpa using hleft 0 le_rfl
    exact absurd h01 (by decide)
  · have h1not := hright 1 (by decide : (0 : Fin 2) ≤ 1)
    rw [_root_.UnimodalFormula.satisfies_neg, _root_.UnimodalFormula.satisfies_box] at h1not
    refine h1not fun u h1u ↦ ?_
    have hu1 : u = (1 : Fin 2) := le_antisymm (Fin.le_last u) h1u
    simp [hu1]

/-- Non-vacuity and non-tautology witness on a nontrivial finite $\mathbf{S4}$ poset `(Fin 2, ≤)`:
`toModalFormula top` is frame-valid while `toModalFormula ((var p).or (var p).neg)` is not. -/
theorem exists_nontrivial_s4_frameValid_and_not_frameValid_toModalFormula {P : Type u} (p : P) :
    ∃ (W : Type) (_ : PartialOrder W) (_ : Finite W) (_ : Nontrivial W),
      _root_.UnimodalFormula.FrameValid ((· ≤ ·) : W → W → Prop)
          (toModalFormula (_root_.IntFormula.top : _root_.IntFormula P)) ∧
        ¬ _root_.UnimodalFormula.FrameValid ((· ≤ ·) : W → W → Prop)
          (toModalFormula ((_root_.IntFormula.var p).or (_root_.IntFormula.var p).neg)) :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    (frameValid_toModalFormula_iff _root_.IntFormula.top).mpr _root_.IntProvable.top.kripkeValidOn,
    not_frameValid_toModalFormula_em_fin2 p⟩

end IntFormula
end Witnesses

end PaperLib
