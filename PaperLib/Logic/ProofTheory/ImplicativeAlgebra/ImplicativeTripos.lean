module

public import PaperLib.CategoryTheory.Logic.SetTripos
public import PaperLib.Logic.ProofTheory.ImplicativeAlgebra.Basic
public import Mathlib.Order.Antisymmetrization

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.FinCases

/-!
# Entailment Quotients and Implicative Triposes

Formalizes the fiberwise predicate logic and categorical `Set`-based tripos induced by an
implicative algebra (Miquel, 2020) under standard Lean axioms: the indexed entailment preorder on
`X → A`, the poset reflection `ImplicativeAlgebra.FiberQuot` and its Heyting and Boolean algebra
structures, contravariant reindexing homomorphisms, existential and universal quantifier adjoints,
pullback Beck–Chevalley commutation, the generic predicate over `A`, the bundled implicative
tripos functors into `HeytAlg` and `BoolAlg`, and the complete Heyting algebra fiber quotient
order isomorphism with a concrete `Bool` nontriviality witness.

## Main declarations

- `ImplicativeAlgebra.Entails`, `ImplicativeAlgebra.entails_def`, `ImplicativeAlgebra.FiberQuot`,
  `ImplicativeAlgebra.FiberQuot.mk`, `ImplicativeAlgebra.FiberQuot.lift`,
  `ImplicativeAlgebra.instHeytingAlgebraFiberQuot`, `ImplicativeAlgebra.FiberQuot.peirce_le`,
  `ImplicativeAlgebra.FiberQuot.top_le_sup_compl`,
  `ImplicativeAlgebra.instBooleanAlgebraFiberQuot`.
- `ImplicativeAlgebra.FiberQuot.reindexHom`, `ImplicativeAlgebra.FiberQuot.existsWitness`,
  `ImplicativeAlgebra.FiberQuot.forallWitness`, `ImplicativeAlgebra.FiberQuot.existsMap`,
  `ImplicativeAlgebra.FiberQuot.forallMap`,
  `ImplicativeAlgebra.FiberQuot.galoisConnection_existsMap`,
  `ImplicativeAlgebra.FiberQuot.galoisConnection_forallMap`,
  `ImplicativeAlgebra.FiberQuot.existsMap_reindexHom_of_isPullback`,
  `ImplicativeAlgebra.FiberQuot.forallMap_reindexHom_of_isPullback`,
  `ImplicativeAlgebra.FiberQuot.genericPred`,
  `ImplicativeAlgebra.FiberQuot.surjective_reindexHom_genericPred`.
- `ImplicativeAlgebra.triposFunctor`, `ImplicativeAlgebra.reindex_triposFunctor`,
  `ImplicativeAlgebra.instIsSetTriposTriposFunctor`, `ImplicativeAlgebra.existsMap_triposFunctor`,
  `ImplicativeAlgebra.forallMap_triposFunctor`,
  `ImplicativeAlgebra.isGenericPredicate_genericPred_triposFunctor`,
  `ImplicativeAlgebra.instIsClassicalSetTriposTriposFunctor`,
  `ImplicativeAlgebra.boolTriposFunctor`, `ImplicativeAlgebra.boolTriposFunctor_comp_forget`,
  `ImplicativeAlgebra.boolTriposFunctorCompForgetIso`,
  `ImplicativeAlgebra.instIsSetTriposBoolTriposFunctorCompForget`,
  `Order.Frame.fiberQuotOrderIso`, `Order.Frame.bool_nontrivial_fiberQuot_unit`.

## References

* Alexandre Miquel, *Implicative algebras II: completeness w.r.t. Set-based triposes*,
  arXiv:2011.09085 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u

open CategoryTheory Opposite

/-! ### Entailment Preorder, Fiber Quotients, and Heyting/Boolean Structure -/

namespace ImplicativeAlgebra

open ImplicativeStructure

section EntailmentAndQuotient

variable {A : Type*} [ImplicativeStructure A]

private lemma abstract1_mem {S : Set A} [IsSeparator A S] (e : CombExpr (Fin 1) A)
    (hc : e.consts ⊆ S) : (e.abstractList [0]).eval (fun _ ↦ (⊤ : A)) ∈ S :=
  CombExpr.eval_abstractList_mem_separator e [0] (fun x ↦ by fin_cases x; simp) hc (fun _ ↦ ⊤)

private lemma abstract2_mem {S : Set A} [IsSeparator A S] (e : CombExpr (Fin 2) A)
    (hc : e.consts ⊆ S) : (e.abstractList [0, 1]).eval (fun _ ↦ (⊤ : A)) ∈ S :=
  CombExpr.eval_abstractList_mem_separator e [0, 1] (fun x ↦ by fin_cases x <;> simp) hc
    (fun _ ↦ ⊤)

private lemma abstract3_mem {S : Set A} [IsSeparator A S] (e : CombExpr (Fin 3) A)
    (hc : e.consts ⊆ S) : (e.abstractList [0, 1, 2]).eval (fun _ ↦ (⊤ : A)) ∈ S :=
  CombExpr.eval_abstractList_mem_separator e [0, 1, 2] (fun x ↦ by fin_cases x <;> simp) hc
    (fun _ ↦ ⊤)

private lemma abstract4_mem {S : Set A} [IsSeparator A S] (e : CombExpr (Fin 4) A)
    (hc : e.consts ⊆ S) : (e.abstractList [0, 1, 2, 3]).eval (fun _ ↦ (⊤ : A)) ∈ S :=
  CombExpr.eval_abstractList_mem_separator e [0, 1, 2, 3] (fun x ↦ by fin_cases x <;> simp) hc
    (fun _ ↦ ⊤)

private def vec2 {α : Type*} (a b : α) : Fin 2 → α | ⟨0, _⟩ => a | ⟨1, _⟩ => b

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

private def vec4 {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private lemma app_abstract1_le (e : CombExpr (Fin 1) A) (a : A) :
    app ((e.abstractList [0]).eval (fun _ ↦ ⊤)) a ≤ e.eval (fun _ ↦ a) := by
  have heq : [(0, a)].foldl (fun σ p ↦ Function.update σ p.1 p.2) (fun _ : Fin 1 ↦ (⊤ : A)) =
      fun _ ↦ a := by ext i; fin_cases i; simp [Function.update]
  simpa [heq] using CombExpr.foldl_app_eval_abstractList_le e [(0, a)] (fun _ ↦ ⊤)

private lemma app_abstract2_le (e : CombExpr (Fin 2) A) (a b : A) :
    app (app ((e.abstractList [0, 1]).eval (fun _ ↦ ⊤)) a) b ≤ e.eval (vec2 a b) := by
  have heq : [(0, a), (1, b)].foldl (fun σ p ↦ Function.update σ p.1 p.2)
      (fun _ : Fin 2 ↦ (⊤ : A)) = vec2 a b := by
    ext i; fin_cases i <;> simp [Function.update, vec2]
  simpa [heq] using CombExpr.foldl_app_eval_abstractList_le e [(0, a), (1, b)] (fun _ ↦ ⊤)

private lemma app_abstract3_le (e : CombExpr (Fin 3) A) (a b c : A) :
    app (app (app ((e.abstractList [0, 1, 2]).eval (fun _ ↦ ⊤)) a) b) c ≤
      e.eval (vec3 a b c) := by
  have heq : [(0, a), (1, b), (2, c)].foldl (fun σ p ↦ Function.update σ p.1 p.2)
      (fun _ : Fin 3 ↦ (⊤ : A)) = vec3 a b c := by
    ext i; fin_cases i <;> simp [Function.update, vec3]
  simpa [heq] using CombExpr.foldl_app_eval_abstractList_le e [(0, a), (1, b), (2, c)] (fun _ ↦ ⊤)

private lemma app_abstract4_le (e : CombExpr (Fin 4) A) (a b c d : A) :
    app (app (app (app ((e.abstractList [0, 1, 2, 3]).eval (fun _ ↦ ⊤)) a) b) c) d ≤
      e.eval (vec4 a b c d) := by
  have heq : [(0, a), (1, b), (2, c), (3, d)].foldl (fun σ p ↦ Function.update σ p.1 p.2)
      (fun _ : Fin 4 ↦ (⊤ : A)) = vec4 a b c d := by
    ext i; fin_cases i <;> simp [Function.update, vec4]
  simpa [heq] using
    CombExpr.foldl_app_eval_abstractList_le e [(0, a), (1, b), (2, c), (3, d)] (fun _ ↦ ⊤)

/-- Entailment preorder on `X → A` relative to `S`: `⨅ x : X, imp (a x) (b x) ∈ S`. -/
def Entails (S : Set A) {X : Type*} (a b : X → A) : Prop := (⨅ x : X, imp (a x) (b x)) ∈ S

/-- Definitional unfolding of `ImplicativeAlgebra.Entails`. -/
theorem entails_def (S : Set A) {X : Type*} (a b : X → A) :
    Entails S a b ↔ (⨅ x : X, imp (a x) (b x)) ∈ S := by rfl

/-- Reflexivity of `Entails S` on `X → A`. -/
theorem Entails.refl {S : Set A} [IsSeparator A S] {X : Type*} (a : X → A) : Entails S a a :=
  IsSeparator.mem_of_le IsSeparator.iComb_mem (le_iInf fun x ↦ iComb_le (a x))

/-- Transitivity of `Entails S` on `X → A`. -/
theorem Entails.trans {S : Set A} [IsSeparator A S] {X : Type*} {a b c : X → A}
    (hab : Entails S a b) (hbc : Entails S b c) : Entails S a c := by
  let e : CombExpr (Fin 3) A := .app (.var 0) (.app (.var 1) (.var 2))
  refine IsSeparator.mem_of_le
    (IsSeparator.app_mem (IsSeparator.app_mem (abstract3_mem e (by simp [e])) hbc) hab)
    (le_iInf fun x ↦ app_le_iff.mp ?_)
  have hred := app_abstract3_le e (⨅ y : X, imp (b y) (c y)) (⨅ y : X, imp (a y) (b y)) (a x)
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, vec3] at hred
  exact hred.trans ((app_mono le_rfl (app_le_iff.mpr (iInf_le (fun y ↦ imp (a y) (b y)) x))).trans
    (app_le_iff.mpr (iInf_le (fun y ↦ imp (b y) (c y)) x)))

/-- The relation `Entails S` forms a preorder on `X → A`. -/
instance instIsPreorderEntails {S : Set A} [IsSeparator A S] {X : Type*} :
    IsPreorder (X → A) (Entails S) where
  refl := Entails.refl
  trans _ _ _ := Entails.trans

/-- The fiber quotient poset `A^X / S[X]` obtained as the antisymmetrization of `Entails S`. -/
@[expose] def FiberQuot (S : Set A) [IsSeparator A S] (X : Type*) : Type _ :=
  Antisymmetrization (X → A) (Entails S)

namespace FiberQuot

/-- Canonical quotient map sending `a : X → A` to its equivalence class in `FiberQuot S X`. -/
@[expose] def mk (S : Set A) [IsSeparator A S] {X : Type*} (a : X → A) : FiberQuot S X :=
  toAntisymmetrization (Entails S) a

/-- Definitional unfolding of `FiberQuot.mk`. -/
theorem mk_def (S : Set A) [IsSeparator A S] {X : Type*} (a : X → A) :
    mk S a = toAntisymmetrization (Entails S) a := by rfl

/-- Induction principle on `FiberQuot S X`. -/
protected theorem ind {S : Set A} [IsSeparator A S] {X : Type*}
    {P : FiberQuot S X → Prop} (h : ∀ a, P (mk S a)) (q : FiberQuot S X) : P q := by
  exact Quotient.ind h q

/-- Binary induction principle on `FiberQuot S X`. -/
protected theorem ind₂ {S : Set A} [IsSeparator A S] {X : Type*}
    {P : FiberQuot S X → FiberQuot S X → Prop} (h : ∀ a b, P (mk S a) (mk S b))
    (q₁ q₂ : FiberQuot S X) : P q₁ q₂ := by exact Quotient.ind₂ h q₁ q₂

/-- Ternary induction principle on `FiberQuot S X`. -/
protected theorem ind₃ {S : Set A} [IsSeparator A S] {X : Type*}
    {P : FiberQuot S X → FiberQuot S X → FiberQuot S X → Prop}
    (h : ∀ a b c, P (mk S a) (mk S b) (mk S c)) (q₁ q₂ q₃ : FiberQuot S X) : P q₁ q₂ q₃ := by
  exact Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- Surjectivity of `FiberQuot.mk S`. -/
theorem mk_surjective (S : Set A) [IsSeparator A S] {X : Type*} :
    Function.Surjective (mk S (X := X)) := by exact Quotient.mk_surjective

/-- Lift a function on representatives `X → A` respecting bi-entailment to `FiberQuot S X`. -/
def lift (S : Set A) [IsSeparator A S] {X : Type*} {β : Sort*} (f : (X → A) → β)
    (hf : ∀ a b, Entails S a b ∧ Entails S b a → f a = f b) : FiberQuot S X → β :=
  Quotient.lift f hf

/-- Evaluation of `FiberQuot.lift` on a representative `mk S a`. -/
@[simp, grind =] theorem lift_mk (S : Set A) [IsSeparator A S] {X : Type*} {β : Sort*}
    (f : (X → A) → β) (hf : ∀ a b, Entails S a b ∧ Entails S b a → f a = f b) (a : X → A) :
    lift S f hf (mk S a) = f a := by rfl

end FiberQuot

section HeytingStructure

variable {S : Set A} [IsSeparator A S] {X : Type*}

private lemma churchPair_mem :
    ∃ p : A, p ∈ S ∧ ∀ c d : A, app (app p c) d ≤ churchAnd c d := by
  let e : CombExpr (Fin 3) A := .app (.app (.var 2) (.var 0)) (.var 1)
  refine ⟨(e.abstractList [0, 1, 2]).eval (fun _ ↦ ⊤), abstract3_mem e (by simp [e]), ?_⟩
  intro c d; refine le_iInf fun f ↦ app_le_iff.mp ?_
  have hred := app_abstract3_le e c d (imp c (imp d f))
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, vec3] at hred
  exact hred.trans ((app_mono (app_imp_le _ _) le_rfl).trans (app_imp_le _ _))

/-- Left projection entailment `churchAnd (a x) (b x) ⊢ a x` in `Entails S`. -/
theorem Entails.churchAnd_left (a b : X → A) :
    Entails S (fun x ↦ churchAnd (a x) (b x)) a := by
  let e : CombExpr (Fin 1) A := .app (.var 0) (.const (kComb A))
  refine IsSeparator.mem_of_le (abstract1_mem e (by simp [e, IsSeparator.kComb_mem]))
    (le_iInf fun x ↦ app_le_iff.mp ?_)
  have hred := app_abstract1_le e (churchAnd (a x) (b x))
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, CombExpr.eval_const] at hred
  exact hred.trans
    (app_le_iff.mpr <| (iInf_le _ (a x)).trans (imp_anti_left (kComb_le _ _) _))

/-- Right projection entailment `churchAnd (a x) (b x) ⊢ b x` in `Entails S`. -/
theorem Entails.churchAnd_right (a b : X → A) :
    Entails S (fun x ↦ churchAnd (a x) (b x)) b := by
  let ki := app (kComb A) (iComb A)
  have hki : ki ∈ S := IsSeparator.app_mem IsSeparator.kComb_mem IsSeparator.iComb_mem
  let e : CombExpr (Fin 1) A := .app (.var 0) (.const ki)
  refine IsSeparator.mem_of_le (abstract1_mem e (by simp [e, hki]))
    (le_iInf fun x ↦ app_le_iff.mp ?_)
  have hred := app_abstract1_le e (churchAnd (a x) (b x))
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, CombExpr.eval_const] at hred
  have hki_le : ki ≤ imp (a x) (imp (b x) (b x)) :=
    (app_mono (kComb_le (imp (b x) (b x)) (a x)) (iComb_le (b x))).trans (app_imp_le _ _)
  exact hred.trans (app_le_iff.mpr <| (iInf_le _ (b x)).trans (imp_anti_left hki_le _))

/-- Pairing rule for Church conjunction in `Entails S`. -/
theorem Entails.churchAnd {a b c : X → A} (ha : Entails S c a) (hb : Entails S c b) :
    Entails S c (fun x ↦ ImplicativeStructure.churchAnd (a x) (b x)) := by
  obtain ⟨pairComb, hpair_mem, hpair_le⟩ := churchPair_mem (S := S)
  let e : CombExpr (Fin 3) A :=
    .app (.app (.const pairComb) (.app (.var 0) (.var 2))) (.app (.var 1) (.var 2))
  refine IsSeparator.mem_of_le
    (IsSeparator.app_mem (IsSeparator.app_mem (abstract3_mem e (by simp [e, hpair_mem])) ha) hb)
    (le_iInf fun x ↦ app_le_iff.mp ?_)
  have hred := app_abstract3_le e (⨅ y : X, imp (c y) (a y)) (⨅ y : X, imp (c y) (b y)) (c x)
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, CombExpr.eval_const, vec3] at hred
  exact hred.trans ((app_mono (app_mono le_rfl
    (app_le_iff.mpr (iInf_le (fun y ↦ imp (c y) (a y)) x)))
    (app_le_iff.mpr (iInf_le (fun y ↦ imp (c y) (b y)) x))).trans (hpair_le (a x) (b x)))

/-- Left injection entailment `a x ⊢ churchOr (a x) (b x)` in `Entails S`. -/
theorem Entails.churchOr_left (a b : X → A) :
    Entails S a (fun x ↦ churchOr (a x) (b x)) := by
  let e : CombExpr (Fin 3) A := .app (.var 1) (.var 0)
  refine IsSeparator.mem_of_le (abstract3_mem e (by simp [e])) (le_iInf fun x ↦ ?_)
  dsimp only; rw [churchOr_def, imp_iInf]
  refine le_iInf fun c ↦ app_le_iff.mp (app_le_iff.mp (app_le_iff.mp ?_))
  have hred := app_abstract3_le e (a x) (imp (a x) c) (imp (b x) c)
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, vec3] at hred
  exact hred.trans (app_imp_le _ _)

/-- Right injection entailment `b x ⊢ churchOr (a x) (b x)` in `Entails S`. -/
theorem Entails.churchOr_right (a b : X → A) :
    Entails S b (fun x ↦ churchOr (a x) (b x)) := by
  let e : CombExpr (Fin 3) A := .app (.var 2) (.var 0)
  refine IsSeparator.mem_of_le (abstract3_mem e (by simp [e])) (le_iInf fun x ↦ ?_)
  dsimp only; rw [churchOr_def, imp_iInf]
  refine le_iInf fun c ↦ app_le_iff.mp (app_le_iff.mp (app_le_iff.mp ?_))
  have hred := app_abstract3_le e (b x) (imp (a x) c) (imp (b x) c)
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, vec3] at hred
  exact hred.trans (app_imp_le _ _)

/-- Case analysis rule for Church disjunction in `Entails S`. -/
theorem Entails.churchOr {a b c : X → A} (ha : Entails S a c) (hb : Entails S b c) :
    Entails S (fun x ↦ ImplicativeStructure.churchOr (a x) (b x)) c := by
  let e : CombExpr (Fin 3) A := .app (.app (.var 2) (.var 0)) (.var 1)
  refine IsSeparator.mem_of_le
    (IsSeparator.app_mem (IsSeparator.app_mem (abstract3_mem e (by simp [e])) ha) hb)
    (le_iInf fun x ↦ app_le_iff.mp ?_)
  have hred := app_abstract3_le e (⨅ y : X, imp (a y) (c y)) (⨅ y : X, imp (b y) (c y))
    (ImplicativeStructure.churchOr (a x) (b x))
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, vec3] at hred
  exact hred.trans (app_le_iff.mpr <| app_le_iff.mpr <|
    (iInf_le _ (c x)).trans (ImplicativeStructure.imp_mono (iInf_le (fun y ↦ imp (a y) (c y)) x)
      (imp_anti_left (iInf_le (fun y ↦ imp (b y) (c y)) x) _)))

/-- Mixed variance of pointwise implication under `Entails S`. -/
theorem Entails.imp_mono {a a' b b' : X → A} (ha : Entails S a' a) (hb : Entails S b b') :
    Entails S (fun x ↦ imp (a x) (b x)) (fun x ↦ imp (a' x) (b' x)) := by
  let e : CombExpr (Fin 4) A := .app (.var 1) (.app (.var 2) (.app (.var 0) (.var 3)))
  refine IsSeparator.mem_of_le
    (IsSeparator.app_mem (IsSeparator.app_mem (abstract4_mem e (by simp [e])) ha) hb)
    (le_iInf fun x ↦ app_le_iff.mp (app_le_iff.mp ?_))
  have hred := app_abstract4_le e
    (⨅ y : X, imp (a' y) (a y)) (⨅ y : X, imp (b y) (b' y)) (imp (a x) (b x)) (a' x)
  simp only [e, CombExpr.eval_app, CombExpr.eval_var, vec4] at hred
  exact hred.trans ((app_mono le_rfl ((app_mono le_rfl
    (app_le_iff.mpr (iInf_le (fun y ↦ imp (a' y) (a y)) x))).trans (app_imp_le _ _))).trans
    (app_le_iff.mpr (iInf_le (fun y ↦ imp (b y) (b' y)) x)))

/-- Residuation between pointwise implication and Church conjunction in `Entails S`. -/
theorem Entails.imp_iff {a b c : X → A} :
    Entails S c (fun x ↦ imp (a x) (b x)) ↔
      Entails S (fun x ↦ ImplicativeStructure.churchAnd (c x) (a x)) b := by
  constructor
  · intro hq
    let e : CombExpr (Fin 2) A := .app (.var 1) (.var 0)
    refine IsSeparator.mem_of_le (IsSeparator.app_mem (abstract2_mem e (by simp [e])) hq)
      (le_iInf fun x ↦ app_le_iff.mp ?_)
    have hred := app_abstract2_le e
      (⨅ y : X, imp (c y) (imp (a y) (b y))) (ImplicativeStructure.churchAnd (c x) (a x))
    simp only [e, CombExpr.eval_app, CombExpr.eval_var, vec2] at hred
    exact hred.trans (app_le_iff.mpr <| (iInf_le _ (b x)).trans
      (imp_anti_left (iInf_le (fun y ↦ imp (c y) (imp (a y) (b y))) x) _))
  · intro hp
    obtain ⟨pairComb, hpair_mem, hpair_le⟩ := churchPair_mem (S := S)
    let e : CombExpr (Fin 3) A := .app (.var 0) (.app (.app (.const pairComb) (.var 1)) (.var 2))
    refine IsSeparator.mem_of_le
      (IsSeparator.app_mem (abstract3_mem e (by simp [e, hpair_mem])) hp)
      (le_iInf fun x ↦ app_le_iff.mp (app_le_iff.mp ?_))
    have hred := app_abstract3_le e
      (⨅ y : X, imp (ImplicativeStructure.churchAnd (c y) (a y)) (b y)) (c x) (a x)
    simp only [e, CombExpr.eval_app, CombExpr.eval_var, CombExpr.eval_const, vec3] at hred
    exact hred.trans ((app_mono le_rfl (hpair_le (c x) (a x))).trans
      (app_le_iff.mpr (iInf_le _ x)))

/-- Canonical `HeytingAlgebra` structure on the fiber quotient `FiberQuot S X`. -/
instance instHeytingAlgebraFiberQuot : HeytingAlgebra (FiberQuot S X) where
  le := Quotient.lift₂ (Entails S) fun _ _ _ _ h₁ h₂ ↦ propext
    ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl a := by obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a; exact Entails.refl x
  le_trans a b c := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    obtain ⟨z, rfl⟩ := FiberQuot.mk_surjective S c
    exact Entails.trans
  le_antisymm a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    exact fun hab hba ↦ Quotient.sound ⟨hab, hba⟩
  sup := Quotient.map₂ (fun a b x ↦ churchOr (a x) (b x)) fun _ _ ha _ _ hb ↦
    ⟨Entails.churchOr
      (ha.1.trans (Entails.churchOr_left _ _)) (hb.1.trans (Entails.churchOr_right _ _)),
     Entails.churchOr
      (ha.2.trans (Entails.churchOr_left _ _)) (hb.2.trans (Entails.churchOr_right _ _))⟩
  le_sup_left a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    exact Entails.churchOr_left x y
  le_sup_right a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    exact Entails.churchOr_right x y
  sup_le a b c := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    obtain ⟨z, rfl⟩ := FiberQuot.mk_surjective S c
    exact fun h₁ h₂ ↦ Entails.churchOr h₁ h₂
  inf := Quotient.map₂ (fun a b x ↦ churchAnd (a x) (b x)) fun _ _ ha _ _ hb ↦
    ⟨Entails.churchAnd
      ((Entails.churchAnd_left _ _).trans ha.1) ((Entails.churchAnd_right _ _).trans hb.1),
     Entails.churchAnd
      ((Entails.churchAnd_left _ _).trans ha.2) ((Entails.churchAnd_right _ _).trans hb.2)⟩
  inf_le_left a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    exact Entails.churchAnd_left x y
  inf_le_right a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    exact Entails.churchAnd_right x y
  le_inf a b c := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    obtain ⟨z, rfl⟩ := FiberQuot.mk_surjective S c
    exact fun h₁ h₂ ↦ Entails.churchAnd h₁ h₂
  top := FiberQuot.mk S (fun _ ↦ ⊤)
  le_top a := by
    obtain ⟨f, rfl⟩ := FiberQuot.mk_surjective S a
    have htop : (⨅ x : X, imp (f x) (⊤ : A)) = ⊤ := by simp only [imp_top, iInf_top]
    change (⨅ x : X, imp (f x) (⊤ : A)) ∈ S
    rw [htop]; exact IsSeparator.top_mem
  bot := FiberQuot.mk S (fun _ ↦ ⊥)
  bot_le a := by
    obtain ⟨f, rfl⟩ := FiberQuot.mk_surjective S a
    exact IsSeparator.mem_of_le IsSeparator.iComb_mem <| le_iInf fun x ↦
      (iComb_le (f x)).trans (imp_anti_left bot_le (f x))
  himp := Quotient.map₂ (fun a b x ↦ imp (a x) (b x))
    fun _ _ ha _ _ hb ↦ ⟨Entails.imp_mono ha.2 hb.1, Entails.imp_mono ha.1 hb.2⟩
  le_himp_iff a b c := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    obtain ⟨z, rfl⟩ := FiberQuot.mk_surjective S c
    exact Entails.imp_iff
  compl := Quotient.map (fun a x ↦ imp (a x) ⊥)
    fun _ _ ha ↦ ⟨Entails.imp_mono ha.2 (Entails.refl _), Entails.imp_mono ha.1 (Entails.refl _)⟩
  himp_bot a := by obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a; rfl

namespace FiberQuot

/-- Order characterization on `FiberQuot S X`: `mk S a ≤ mk S b ↔ Entails S a b`. -/
@[simp, grind =] theorem mk_le_mk_iff {a b : X → A} : mk S a ≤ mk S b ↔ Entails S a b := by rfl

/-- Equality characterization on `FiberQuot S X`. -/
@[simp, grind =] theorem mk_eq_mk_iff {a b : X → A} :
    mk S a = mk S b ↔ Entails S a b ∧ Entails S b a := by exact Quotient.eq

/-- Quotient class of constant `⊥` in `FiberQuot S X` is `⊥`. -/
@[simp, grind =] theorem mk_bot : mk S (fun _ : X ↦ (⊥ : A)) = ⊥ := by rfl

/-- Quotient class of constant `⊤` in `FiberQuot S X` is `⊤`. -/
@[simp, grind =] theorem mk_top : mk S (fun _ : X ↦ (⊤ : A)) = ⊤ := by rfl

/-- Pointwise Church conjunction descends to `⊓` on `FiberQuot S X`. -/
@[simp] theorem mk_inf (a b : X → A) :
    mk S (fun x ↦ churchAnd (a x) (b x)) = mk S a ⊓ mk S b := by rfl

/-- Pointwise Church disjunction descends to `⊔` on `FiberQuot S X`. -/
@[simp] theorem mk_sup (a b : X → A) :
    mk S (fun x ↦ churchOr (a x) (b x)) = mk S a ⊔ mk S b := by rfl

/-- Pointwise implication descends to `⇨` on `FiberQuot S X`. -/
@[simp] theorem mk_himp (a b : X → A) : mk S (fun x ↦ imp (a x) (b x)) = mk S a ⇨ mk S b := by rfl

/-- Pointwise negation `a x → ⊥` descends to `ᶜ` on `FiberQuot S X`. -/
theorem mk_compl (a : X → A) : mk S (fun x ↦ imp (a x) ⊥) = (mk S a)ᶜ := by rfl

end FiberQuot

/-- Peirce's law holds in `FiberQuot S X` whenever `S` is a classical separator. -/
theorem FiberQuot.peirce_le {S : Set A} [IsClassicalSeparator A S] {X : Type*}
    (p q : FiberQuot S X) : ((p ⇨ q) ⇨ p) ≤ p := by
  obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S p
  obtain ⟨b, rfl⟩ := FiberQuot.mk_surjective S q
  exact IsSeparator.mem_of_le IsClassicalSeparator.ccComb_mem
    (le_iInf fun x ↦ ccComb_le (a x) (b x))

/-- Excluded middle `⊤ ≤ p ⊔ pᶜ` in `FiberQuot S X` when `S` is classical. -/
theorem FiberQuot.top_le_sup_compl {S : Set A} [IsClassicalSeparator A S] {X : Type*}
    (p : FiberQuot S X) : ⊤ ≤ p ⊔ pᶜ := by
  let q := p ⊔ pᶜ
  have hqc : qᶜ ≤ q := (compl_le_compl le_sup_left).trans le_sup_right
  have htop : (⊤ : FiberQuot S X) ≤ (q ⇨ ⊥) ⇨ q := by
    rw [himp_bot q]; exact top_le_iff.mpr (himp_eq_top_iff.mpr hqc)
  exact htop.trans (FiberQuot.peirce_le q ⊥)

/-- Canonical `BooleanAlgebra` structure on `FiberQuot S X` when `S` is a classical separator. -/
instance instBooleanAlgebraFiberQuot {S : Set A} [IsClassicalSeparator A S] {X : Type*} :
    BooleanAlgebra (FiberQuot S X) where
  __ := instHeytingAlgebraFiberQuot
  __ := GeneralizedHeytingAlgebra.toDistribLattice
  inf_compl_le_bot _ := inf_compl_eq_bot.le
  top_le_sup_compl := FiberQuot.top_le_sup_compl
  sdiff_eq _ _ := by rfl
  himp_eq p q := by
    have hc : IsCompl p pᶜ := IsCompl.of_le inf_compl_eq_bot.le (FiberQuot.top_le_sup_compl p)
    exact eq_of_forall_le_iff fun c ↦ le_himp_iff.trans hc.le_sup_right_iff_inf_left_le.symm

end HeytingStructure

/-! ### Reindexing, Induced Quantifiers, Beck–Chevalley, and Generic Predicate -/

namespace FiberQuot

section Quantifiers

/-- Reindexing Heyting algebra homomorphism `f^* : FiberQuot S Y → FiberQuot S X`. -/
def reindexHom (S : Set A) [IsSeparator A S] {X Y : Type*} (f : X → Y) :
    HeytingHom (FiberQuot S Y) (FiberQuot S X) where
  toFun := Quotient.map' (fun b ↦ b ∘ f) fun _ _ h ↦
    ⟨IsSeparator.mem_of_le h.1 (le_iInf fun x ↦ iInf_le _ (f x)),
     IsSeparator.mem_of_le h.2 (le_iInf fun x ↦ iInf_le _ (f x))⟩
  map_sup' a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    rfl
  map_inf' a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    rfl
  map_bot' := by rfl
  map_himp' a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    rfl

/-- Evaluation of `reindexHom S f` on a representative `mk S b`. -/
@[simp, grind =] theorem reindexHom_mk (S : Set A) [IsSeparator A S] {X Y : Type*}
    (f : X → Y) (b : Y → A) : reindexHom S f (mk S b) = mk S (b ∘ f) := by rfl

/-- Identity reindexing is the identity Heyting homomorphism. -/
theorem reindexHom_id (S : Set A) [IsSeparator A S] (X : Type*) :
    reindexHom S (id : X → X) = HeytingHom.id (FiberQuot S X) := by
  exact HeytingHom.ext fun q ↦ by obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S q; rfl

/-- Functoriality of reindexing under function composition: `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem reindexHom_comp (S : Set A) [IsSeparator A S] {X Y Z : Type*} (g : Y → Z) (f : X → Y) :
    reindexHom S (g ∘ f) = (reindexHom S f).comp (reindexHom S g) := by
  exact HeytingHom.ext fun q ↦ by obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S q; rfl

/-- Representative formula for existential quantification along `f : X → Y`. -/
def existsWitness {X Y : Type*} (f : X → Y) (a : X → A) (y : Y) : A :=
  ⨅ c : A, imp (sInf ((fun x ↦ imp (a x) c) '' (f ⁻¹' {y}))) c

/-- Definitional unfolding of `FiberQuot.existsWitness`. -/
theorem existsWitness_def {X Y : Type*} (f : X → Y) (a : X → A) (y : Y) :
    existsWitness f a y = ⨅ c : A, imp (sInf ((fun x ↦ imp (a x) c) '' (f ⁻¹' {y}))) c := by rfl

/-- Representative formula for universal quantification along `f : X → Y`. -/
def forallWitness {X Y : Type*} (f : X → Y) (a : X → A) (y : Y) : A := sInf (a '' (f ⁻¹' {y}))

/-- Definitional unfolding of `FiberQuot.forallWitness`. -/
theorem forallWitness_def {X Y : Type*} (f : X → Y) (a : X → A) (y : Y) :
    forallWitness f a y = sInf (a '' (f ⁻¹' {y})) := by rfl

/-- Representative adjunction equivalence for `existsWitness`. -/
theorem entails_existsWitness_iff {S : Set A} [IsSeparator A S] {X Y : Type*}
    (f : X → Y) (a : X → A) (b : Y → A) :
    Entails S (existsWitness f a) b ↔ Entails S a (b ∘ f) := by
  constructor
  · intro hp
    let packExpr : CombExpr (Fin 2) A := .app (.var 1) (.var 0)
    let packComb : A := (packExpr.abstractList [0, 1]).eval (fun _ ↦ ⊤)
    have hpack : packComb ∈ S := abstract2_mem packExpr (by simp [packExpr])
    let e1Expr : CombExpr (Fin 2) A := .app (.var 0) (.app (.const packComb) (.var 1))
    refine IsSeparator.mem_of_le
      (IsSeparator.app_mem (abstract2_mem e1Expr (by simp [e1Expr, hpack])) hp)
      (le_iInf fun x ↦ app_le_iff.mp ?_)
    have hpack_le : app packComb (a x) ≤ existsWitness f a (f x) := by
      refine le_iInf fun c ↦ app_le_iff.mp ?_
      let k0 : A := sInf ((fun x' ↦ imp (a x') c) '' (f ⁻¹' {f x}))
      have hk0 : k0 ≤ imp (a x) c := sInf_le ⟨x, rfl, rfl⟩
      have hred := app_abstract2_le packExpr (a x) k0
      simp only [packExpr, CombExpr.eval_app, CombExpr.eval_var, vec2] at hred
      exact hred.trans ((app_mono hk0 le_rfl).trans (app_imp_le _ _))
    have hred1 := app_abstract2_le e1Expr (⨅ y : Y, imp (existsWitness f a y) (b y)) (a x)
    simp only [e1Expr, CombExpr.eval_app, CombExpr.eval_var, CombExpr.eval_const, vec2] at hred1
    exact hred1.trans ((app_mono le_rfl hpack_le).trans (app_le_iff.mpr (iInf_le _ (f x))))
  · intro hq
    let e2Expr : CombExpr (Fin 2) A := .app (.var 1) (.var 0)
    refine IsSeparator.mem_of_le
      (IsSeparator.app_mem (abstract2_mem e2Expr (by simp [e2Expr])) hq)
      (le_iInf fun y ↦ app_le_iff.mp ?_)
    let q : A := ⨅ x : X, imp (a x) (b (f x))
    have hq_le : q ≤ sInf ((fun x ↦ imp (a x) (b y)) '' (f ⁻¹' {y})) := by
      refine le_sInf fun z ⟨x, hx, hz⟩ ↦ ?_
      have hx' : f x = y := hx
      rw [← hz, ← hx']; exact iInf_le _ x
    have hred2 := app_abstract2_le e2Expr q (existsWitness f a y)
    simp only [e2Expr, CombExpr.eval_app, CombExpr.eval_var, vec2] at hred2
    exact hred2.trans (app_le_iff.mpr ((iInf_le _ (b y)).trans (imp_anti_left hq_le _)))

/-- Representative adjunction equivalence for `forallWitness`. -/
theorem entails_forallWitness_iff {S : Set A} {X Y : Type*}
    (f : X → Y) (b : Y → A) (a : X → A) :
    Entails S b (forallWitness f a) ↔ Entails S (b ∘ f) a := by
  have himp : (⨅ y : Y, imp (b y) (forallWitness f a y)) = ⨅ x : X, imp (b (f x)) (a x) := by
    refine le_antisymm
      (le_iInf fun x ↦ (iInf_le _ (f x)).trans <| by
        rw [forallWitness_def, imp_sInf]; exact sInf_le ⟨a x, ⟨x, rfl, rfl⟩, rfl⟩)
      (le_iInf fun y ↦ ?_)
    rw [forallWitness_def, imp_sInf]
    refine le_sInf fun z ⟨c, ⟨x, hx, hcx⟩, hcz⟩ ↦ ?_
    have hfx : f x = y := hx
    rw [← hcz, ← hcx, ← hfx]; exact iInf_le _ x
  exact Iff.of_eq (congrArg (· ∈ S) himp)

/-- Existential quantifier map `∃_f : FiberQuot S X →o FiberQuot S Y` left adjoint to `f^*`. -/
def existsMap (S : Set A) [IsSeparator A S] {X Y : Type*} (f : X → Y) :
    FiberQuot S X →o FiberQuot S Y where
  toFun := Quotient.map' (existsWitness f) fun _ _ h ↦
    ⟨(entails_existsWitness_iff f _ _).mpr <|
        h.1.trans ((entails_existsWitness_iff f _ _).mp (Entails.refl _)),
     (entails_existsWitness_iff f _ _).mpr <|
        h.2.trans ((entails_existsWitness_iff f _ _).mp (Entails.refl _))⟩
  monotone' a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    exact fun h ↦ (entails_existsWitness_iff f x _).mpr <|
      (mk_le_mk_iff.mp h).trans ((entails_existsWitness_iff f y _).mp (Entails.refl _))

/-- Universal quantifier map `∀_f : FiberQuot S X →o FiberQuot S Y` right adjoint to `f^*`. -/
def forallMap (S : Set A) [IsSeparator A S] {X Y : Type*} (f : X → Y) :
    FiberQuot S X →o FiberQuot S Y where
  toFun := Quotient.map' (forallWitness f) fun _ _ h ↦
    ⟨(entails_forallWitness_iff f _ _).mpr <|
        ((entails_forallWitness_iff f _ _).mp (Entails.refl _)).trans h.1,
     (entails_forallWitness_iff f _ _).mpr <|
        ((entails_forallWitness_iff f _ _).mp (Entails.refl _)).trans h.2⟩
  monotone' a b := by
    obtain ⟨x, rfl⟩ := FiberQuot.mk_surjective S a
    obtain ⟨y, rfl⟩ := FiberQuot.mk_surjective S b
    exact fun h ↦ (entails_forallWitness_iff f _ y).mpr <|
      ((entails_forallWitness_iff f _ x).mp (Entails.refl _)).trans (mk_le_mk_iff.mp h)

/-- Evaluation of `existsMap S f` on a representative `mk S a`. -/
@[simp, grind =] theorem existsMap_mk (S : Set A) [IsSeparator A S] {X Y : Type*}
    (f : X → Y) (a : X → A) : existsMap S f (mk S a) = mk S (existsWitness f a) := by rfl

/-- Evaluation of `forallMap S f` on a representative `mk S a`. -/
@[simp, grind =] theorem forallMap_mk (S : Set A) [IsSeparator A S] {X Y : Type*}
    (f : X → Y) (a : X → A) : forallMap S f (mk S a) = mk S (forallWitness f a) := by rfl

/-- Existential quantifier adjunction `∃_f ⊣ f^*`. -/
theorem galoisConnection_existsMap (S : Set A) [IsSeparator A S] {X Y : Type*} (f : X → Y) :
    GaloisConnection (existsMap S f) (reindexHom S f) := fun p q ↦ by
  obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S p
  obtain ⟨b, rfl⟩ := FiberQuot.mk_surjective S q
  exact entails_existsWitness_iff f a b

/-- Universal quantifier adjunction `f^* ⊣ ∀_f`. -/
theorem galoisConnection_forallMap (S : Set A) [IsSeparator A S] {X Y : Type*} (f : X → Y) :
    GaloisConnection (reindexHom S f) (forallMap S f) := fun q p ↦ by
  obtain ⟨b, rfl⟩ := FiberQuot.mk_surjective S q
  obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S p
  exact (entails_forallWitness_iff f b a).symm

/-- Adjunction equivalence `existsMap S f p ≤ q ↔ p ≤ reindexHom S f q`. -/
theorem existsMap_le_iff (S : Set A) [IsSeparator A S] {X Y : Type*} (f : X → Y)
    (p : FiberQuot S X) (q : FiberQuot S Y) :
    existsMap S f p ≤ q ↔ p ≤ reindexHom S f q := galoisConnection_existsMap S f p q

/-- Adjunction equivalence `q ≤ forallMap S f p ↔ reindexHom S f q ≤ p`. -/
theorem le_forallMap_iff (S : Set A) [IsSeparator A S] {X Y : Type*} (f : X → Y)
    (q : FiberQuot S Y) (p : FiberQuot S X) :
    q ≤ forallMap S f p ↔ reindexHom S f q ≤ p := (galoisConnection_forallMap S f q p).symm

private lemma image_preimage_eq_of_isPullback {W X₁ X₂ Y : Type u}
    {f₁ : W → X₁} {f₂ : W → X₂} {g₁ : X₁ → Y} {g₂ : X₂ → Y}
    (h : IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂))
    (x₁ : X₁) : f₂ '' (f₁ ⁻¹' {x₁}) = g₂ ⁻¹' {g₁ x₁} := by
  ext x₂; refine ⟨?_, fun hx₂ ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    have hcomm : g₁ (f₁ w) = g₂ (f₂ w) := ConcreteCategory.congr_hom h.w w
    have hw' : f₁ w = x₁ := hw
    simpa [Set.mem_preimage, Set.mem_singleton_iff, hw'] using hcomm.symm
  · obtain ⟨w, hw₁, hw₂⟩ := Limits.Types.exists_of_isPullback h x₁ x₂ hx₂.symm
    exact ⟨w, hw₁, hw₂⟩

/-- Existential pullback Beck–Chevalley identity `∃_{f₁} (f₂^* p) = g₁^* (∃_{g₂} p)`. -/
theorem existsMap_reindexHom_of_isPullback (S : Set A) [IsSeparator A S]
    {W X₁ X₂ Y : Type u} {f₁ : W → X₁} {f₂ : W → X₂} {g₁ : X₁ → Y} {g₂ : X₂ → Y}
    (h : IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂))
    (p : FiberQuot S X₂) :
    existsMap S f₁ (reindexHom S f₂ p) = reindexHom S g₁ (existsMap S g₂ p) := by
  obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S p
  simp only [reindexHom_mk, existsMap_mk]; congr 1; ext x₁
  simp only [existsWitness_def, Function.comp_apply]; congr 1; ext c; congr 1
  rw [← image_preimage_eq_of_isPullback h x₁, Set.image_image]

/-- Universal pullback Beck–Chevalley identity `∀_{f₁} (f₂^* p) = g₁^* (∀_{g₂} p)`. -/
theorem forallMap_reindexHom_of_isPullback (S : Set A) [IsSeparator A S]
    {W X₁ X₂ Y : Type u} {f₁ : W → X₁} {f₂ : W → X₂} {g₁ : X₁ → Y} {g₂ : X₂ → Y}
    (h : IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂))
    (p : FiberQuot S X₂) :
    forallMap S f₁ (reindexHom S f₂ p) = reindexHom S g₁ (forallMap S g₂ p) := by
  obtain ⟨a, rfl⟩ := FiberQuot.mk_surjective S p
  simp only [reindexHom_mk, forallMap_mk]; congr 1; ext x₁
  simp only [forallWitness_def, Function.comp_apply]
  rw [← image_preimage_eq_of_isPullback h x₁, Set.image_image]

/-- Generic predicate `tr_A := [id_A] : FiberQuot S A`. -/
def genericPred (S : Set A) [IsSeparator A S] : FiberQuot S A := mk S id

/-- Definitional unfolding of `FiberQuot.genericPred`. -/
theorem genericPred_def (S : Set A) [IsSeparator A S] : genericPred S = mk S id := by rfl

/-- Every element of `FiberQuot S X` arises by reindexing `genericPred S` along `σ : X → A`. -/
theorem surjective_reindexHom_genericPred (S : Set A) [IsSeparator A S] (X : Type*) :
    Function.Surjective (fun σ : X → A ↦ reindexHom S σ (genericPred S)) := by
  intro q; obtain ⟨a, rfl⟩ := mk_surjective S q; exact ⟨a, rfl⟩

end Quantifiers

end FiberQuot

end EntailmentAndQuotient

/-! ### Bundled Implicative Tripos Functors -/

section TriposFunctor

variable (A : Type u) [ImplicativeStructure A]

/-- The implicative tripos functor `(Type u)ᵒᵖ ⥤ HeytAlg.{u}` sending `op X` to
`HeytAlg.of (FiberQuot S X)` and `f` to `HeytAlg.ofHom (FiberQuot.reindexHom S f.unop.hom)`. -/
@[expose] def triposFunctor (S : Set A) [IsSeparator A S] : (Type u)ᵒᵖ ⥤ HeytAlg.{u} where
  obj X := HeytAlg.of (FiberQuot S (unop X))
  map f := HeytAlg.ofHom (FiberQuot.reindexHom S f.unop.hom)
  map_id X := by ext q; exact DFunLike.congr_fun (FiberQuot.reindexHom_id S (unop X)) q
  map_comp f g := by
    ext q; exact DFunLike.congr_fun (FiberQuot.reindexHom_comp S f.unop.hom g.unop.hom) q

/-- Reindexing in `triposFunctor A S` agrees with `FiberQuot.reindexHom S f`. -/
@[simp, grind =] theorem reindex_triposFunctor (S : Set A) [IsSeparator A S]
    {X Y : Type u} (f : X → Y) (q : FiberQuot S Y) :
    SetTripos.reindex (triposFunctor A S) f q = FiberQuot.reindexHom S f q := by rfl

/-- Reindexing in `triposFunctor A S` evaluated on a representative `FiberQuot.mk S b`. -/
theorem reindex_triposFunctor_mk (S : Set A) [IsSeparator A S] {X Y : Type u}
    (f : X → Y) (b : Y → A) :
    SetTripos.reindex (triposFunctor A S) f (FiberQuot.mk S b) = FiberQuot.mk S (b ∘ f) := by rfl

/-- Every implicative algebra `(A, S)` induces a `Set`-based tripos `triposFunctor A S`. -/
instance instIsSetTriposTriposFunctor (S : Set A) [IsSeparator A S] :
    IsSetTripos (triposFunctor A S) := by
  refine IsSetTripos.ofExistsBeckChevalley (triposFunctor A S)
    (fun f ↦ ⟨⟨FiberQuot.existsMap S f, FiberQuot.galoisConnection_existsMap S f⟩,
      ⟨FiberQuot.forallMap S f, FiberQuot.galoisConnection_forallMap S f⟩⟩) ?_
    ⟨A, FiberQuot.genericPred S, FiberQuot.surjective_reindexHom_genericPred S⟩
  intro W X₁ X₂ Y f₁ f₂ g₁ g₂ hpb ex₁ ex₂ hex₁ hex₂ p
  rw [hex₁.l_unique (FiberQuot.galoisConnection_existsMap S f₁) (fun _ ↦ rfl),
    hex₂.l_unique (FiberQuot.galoisConnection_existsMap S g₂) (fun _ ↦ rfl)]
  exact FiberQuot.existsMap_reindexHom_of_isPullback S hpb p

/-- Existential quantification in `triposFunctor A S` agrees with `FiberQuot.existsMap S f`. -/
@[simp, grind =] theorem existsMap_triposFunctor (S : Set A) [IsSeparator A S]
    {X Y : Type u} (f : X → Y) :
    SetTripos.existsMap (triposFunctor A S) f = FiberQuot.existsMap S f :=
  SetTripos.existsMap_eq_of_galoisConnection (triposFunctor A S) f
    (FiberQuot.existsMap S f) (FiberQuot.galoisConnection_existsMap S f)

/-- Universal quantification in `triposFunctor A S` agrees with `FiberQuot.forallMap S f`. -/
@[simp, grind =] theorem forallMap_triposFunctor (S : Set A) [IsSeparator A S]
    {X Y : Type u} (f : X → Y) :
    SetTripos.forallMap (triposFunctor A S) f = FiberQuot.forallMap S f :=
  SetTripos.forallMap_eq_of_galoisConnection (triposFunctor A S) f
    (FiberQuot.forallMap S f) (FiberQuot.galoisConnection_forallMap S f)

/-- `FiberQuot.genericPred S` over `A` is a generic predicate for `triposFunctor A S`. -/
theorem isGenericPredicate_genericPred_triposFunctor (S : Set A) [IsSeparator A S] :
    SetTripos.IsGenericPredicate (triposFunctor A S) (FiberQuot.genericPred S) :=
  FiberQuot.surjective_reindexHom_genericPred S

/-- When `S` is a classical separator, `triposFunctor A S` is a classical `Set`-based tripos. -/
instance instIsClassicalSetTriposTriposFunctor (S : Set A) [IsClassicalSeparator A S] :
    IsClassicalSetTripos (triposFunctor A S) where
  sup_compl_eq_top _ p := top_unique (FiberQuot.top_le_sup_compl p)

/-- Boolean-algebra-valued implicative tripos functor `(Type u)ᵒᵖ ⥤ BoolAlg.{u}` induced by a
classical separator `S`. -/
@[expose] def boolTriposFunctor (S : Set A) [IsClassicalSeparator A S] :
    (Type u)ᵒᵖ ⥤ BoolAlg.{u} where
  obj X := BoolAlg.of (FiberQuot S (unop X))
  map f :=
    let h := FiberQuot.reindexHom S f.unop.hom
    BoolAlg.ofHom
      { toFun := h, map_sup' := map_sup h, map_inf' := map_inf h,
        map_top' := map_top h, map_bot' := map_bot h }
  map_id X := by ext q; exact DFunLike.congr_fun (FiberQuot.reindexHom_id S (unop X)) q
  map_comp f g := by
    ext q; exact DFunLike.congr_fun (FiberQuot.reindexHom_comp S f.unop.hom g.unop.hom) q

/-- Post-composing `boolTriposFunctor A S` with `forget₂ BoolAlg HeytAlg` recovers
`triposFunctor A S` definitionally. -/
theorem boolTriposFunctor_comp_forget (S : Set A) [IsClassicalSeparator A S] :
    boolTriposFunctor A S ⋙ forget₂ BoolAlg HeytAlg = triposFunctor A S := by rfl

/-- Canonical natural isomorphism between `boolTriposFunctor A S ⋙ forget₂ BoolAlg HeytAlg` and
`triposFunctor A S`. -/
def boolTriposFunctorCompForgetIso (S : Set A) [IsClassicalSeparator A S] :
    boolTriposFunctor A S ⋙ forget₂ BoolAlg HeytAlg ≅ triposFunctor A S := Iso.refl _

/-- `boolTriposFunctor A S ⋙ forget₂ BoolAlg HeytAlg` is a `Set`-based tripos. -/
instance instIsSetTriposBoolTriposFunctorCompForget (S : Set A) [IsClassicalSeparator A S] :
    IsSetTripos (boolTriposFunctor A S ⋙ forget₂ BoolAlg HeytAlg) :=
  instIsSetTriposTriposFunctor A S

end TriposFunctor

end ImplicativeAlgebra

/-! ### Complete Heyting Algebra Fiber Isomorphism and `Bool` Benchmark -/

namespace Order.Frame

section FrameFiberIso

attribute [local instance] Order.Frame.toImplicativeStructure isSeparator_singleton_top

/-- The fiber quotient `FiberQuot {(⊤ : H)} X` of a frame `H` is canonically order-isomorphic
to the function space `X → H`. -/
def fiberQuotOrderIso (H : Type*) [Order.Frame H] (X : Type*) :
    ImplicativeAlgebra.FiberQuot {(⊤ : H)} X ≃o (X → H) where
  toFun := ImplicativeAlgebra.FiberQuot.lift {(⊤ : H)} id fun a b h ↦ funext fun x ↦ by
    have h1 : (⨅ y : X, a y ⇨ b y) = ⊤ := h.1
    have h2 : (⨅ y : X, b y ⇨ a y) = ⊤ := h.2
    exact le_antisymm (himp_eq_top_iff.mp (iInf_eq_top.mp h1 x))
      (himp_eq_top_iff.mp (iInf_eq_top.mp h2 x))
  invFun := ImplicativeAlgebra.FiberQuot.mk {(⊤ : H)}
  left_inv q := by
    obtain ⟨a, rfl⟩ := ImplicativeAlgebra.FiberQuot.mk_surjective {(⊤ : H)} q
    rfl
  right_inv _ := by rfl
  map_rel_iff' {p q} := by
    obtain ⟨a, rfl⟩ := ImplicativeAlgebra.FiberQuot.mk_surjective {(⊤ : H)} p
    obtain ⟨b, rfl⟩ := ImplicativeAlgebra.FiberQuot.mk_surjective {(⊤ : H)} q
    simp only [ImplicativeAlgebra.FiberQuot.mk_le_mk_iff, ImplicativeAlgebra.entails_def,
      Set.mem_singleton_iff]
    change (∀ x : X, a x ≤ b x) ↔ (⨅ x : X, a x ⇨ b x) = ⊤
    simp only [iInf_eq_top, himp_eq_top_iff]

/-- Forward action of `Order.Frame.fiberQuotOrderIso` on a representative. -/
@[simp, grind =] theorem fiberQuotOrderIso_apply_mk (H : Type*) [Order.Frame H] (X : Type*)
    (a : X → H) :
    fiberQuotOrderIso H X (ImplicativeAlgebra.FiberQuot.mk {(⊤ : H)} a) = a := by rfl

/-- Inverse action of `Order.Frame.fiberQuotOrderIso`. -/
@[simp, grind =] theorem fiberQuotOrderIso_symm_apply (H : Type*) [Order.Frame H] (X : Type*)
    (a : X → H) :
    (fiberQuotOrderIso H X).symm a = ImplicativeAlgebra.FiberQuot.mk {(⊤ : H)} a := by rfl

end FrameFiberIso

section BoolNontrivial

attribute [local instance] Order.Frame.toImplicativeStructure bool_isSeparator_singleton_top

/-- The fiber quotient `FiberQuot {(⊤ : Bool)} Unit` is nontrivial. -/
theorem bool_nontrivial_fiberQuot_unit :
    Nontrivial (ImplicativeAlgebra.FiberQuot {(⊤ : Bool)} Unit) := by
  refine ⟨⟨ImplicativeAlgebra.FiberQuot.mk {(⊤ : Bool)} (fun _ ↦ false),
    ImplicativeAlgebra.FiberQuot.mk {(⊤ : Bool)} (fun _ ↦ true), fun h ↦ ?_⟩⟩
  have hle := ImplicativeAlgebra.FiberQuot.mk_le_mk_iff.mp h.symm.le
  rw [ImplicativeAlgebra.entails_def, Set.mem_singleton_iff] at hle
  have h1 : (true : Bool) ⇨ false = true := iInf_eq_top.mp hle ()
  simp at h1

end BoolNontrivial

end Order.Frame
