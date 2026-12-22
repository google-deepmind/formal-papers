/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability

import Mathlib.Algebra.Field.ULift
import PaperLib.ModelTheory.MultiSorted.RobinsonConsistency
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Substructure
import PaperLib.RingTheory.Henselian.Valuation

/-!
# Finitary First-Order Beth Definability for Valued Fields

This module proves **Beth's Definability Theorem for Valued Fields** under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) by bridging single-sorted compactness
(`FirstOrder.Language.Theory.models_iff_finset_models`) and universe transfer
(`FirstOrder.Language.Theory.ModelsBoundedFormula.realize_formula`) with the multi-sorted binary
Craig Interpolation Theorem (`FirstOrder.MSLanguage.Sublanguage.craig_interpolation`).

Specifically, if $T \supseteq T_{\mathrm{vf}}$ is an $\mathcal{L}_{\mathrm{val}}$-theory of
valued fields such that any two models $(F, u_1), (F, u_2) \models T$ on the same underlying field
$F$ satisfy $u_1 = u_2$, then there exists a parameter-free $\mathcal{L}_{\mathrm{ring}}$-formula
$\psi(x)$ defining the valuation subring $u$ uniformly in every model $(F, u) \models T$ across
all universes.

## Main definitions

No new public definitions; this module operates on `FirstOrder.Language.valuedRing`,
`FirstOrder.Language.Theory.valuedField`, `FirstOrder.ValuedField.valStructure`, and
`FirstOrder.ValuedField.ValElemEquiv` (from `PaperLib.ModelTheory.Algebra.ValuedField`, re-exported
by `PaperLib.ModelTheory.Algebra.ValuedFieldDefinability`) together with
`ValuationSubring.IsZeroDefinable` from `PaperLib.ModelTheory.Algebra.ValuedFieldDefinability`.

## Main results

- `FirstOrder.ValuedField.exists_ringFormula_of_unique_model`: explicit parameter-free
  $\mathcal{L}_{\mathrm{ring}}$-definability from implicit uniqueness over models of $T$.
- `FirstOrder.ValuedField.beth_definability_valuedField`: equivalence between implicit
  uniqueness and uniform parameter-free $\mathcal{L}_{\mathrm{ring}}$-definability across models
  of $T$.
- `ValuationSubring.isZeroDefinable_of_unique_valElemEquiv`: specialization to
  $T = \mathrm{Th}_{\mathcal{L}_{\mathrm{val}}}(K, A)$, giving `A.IsZeroDefinable` whenever no
  field carries two distinct valuation subrings $\mathcal{L}_{\mathrm{val}}$-elementarily
  equivalent to `A`.
- `FirstOrder.ValuedField.exists_ringFormula_completeTheory_top_rat`: positive non-vacuity result
  on $(\mathbb{Q}, \top)$.
- `FirstOrder.ValuedField.not_exists_ringFormula_valuedField`: sharpness counterexample showing
  that `Theory.valuedField` alone admits distinct valuation subrings on $\mathbb{Q}$ (`5`-adic vs
  `⊤`) and therefore admits no uniform defining $\mathcal{L}_{\mathrm{ring}}$-formula.

## References

- E. W. Beth, *On Padoa's Method in the Theory of Definition*, Indag. Math. **15** (1953),
  330–339, `doi:10.1016/s1385-7258(53)50042-3`.
- W. Craig, *Three uses of the Herbrand-Gentzen theorem in relating model theory and proof theory*,
  J. Symbolic Logic **22** (1957), 269–285, `doi:10.2307/2963594`.
- C. C. Chang and H. J. Keisler, *Model Theory*, Studies in Logic and the Foundations of
  Mathematics **73**, North-Holland, 1990, `doi:10.1016/s0049-237x(08)x7004-1`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511551574`, ISBN `978-0-521-30442-9`.
- A. J. Engler and A. Prestel, *Valued Fields*, Springer, 2005, `doi:10.1007/3-540-30035-x`.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, Cambridge University
  Press, 2012, `doi:10.1017/cbo9781139015417`.
* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).

## Tags

Beth definability, Craig interpolation, valued fields, first-order logic, model theory
-/

public section

universe u w

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace FirstOrder.ValuedField

section PrivateBridge

private abbrev LValC : Language.{0, 0} := Language.valuedRing[[Fin 1]]

private abbrev LRingC : Language.{0, 0} := Language.ring[[Fin 1]]

private abbrev LTwo : Language.{0, 0} :=
  ((Language.ring.sum valRelLang).sum valRelLang)[[Fin 1]]

private noncomputable def jRingToValC : LRingC →ᴸ LValC where
  onFunction := fun {_} f ↦
    match f with
    | Sum.inl g => Sum.inl (Sum.inl g)
    | Sum.inr c => Sum.inr c
  onRelation := fun {_} r ↦
    match r with
    | Sum.inl e => Empty.elim e
    | Sum.inr e => Empty.elim e

private noncomputable def jValCToTwo₁ : LValC →ᴸ LTwo where
  onFunction := fun {_} f ↦
    match f with
    | Sum.inl (Sum.inl g) => Sum.inl (Sum.inl (Sum.inl g))
    | Sum.inl (Sum.inr e) => Empty.elim e
    | Sum.inr c => Sum.inr c
  onRelation := fun {_} r ↦
    match r with
    | Sum.inl (Sum.inl e) => Empty.elim e
    | Sum.inl (Sum.inr s) => Sum.inl (Sum.inl (Sum.inr s))
    | Sum.inr e => Empty.elim e

private noncomputable def jValCToTwo₂ : LValC →ᴸ LTwo where
  onFunction := fun {_} f ↦
    match f with
    | Sum.inl (Sum.inl g) => Sum.inl (Sum.inl (Sum.inl g))
    | Sum.inl (Sum.inr e) => Empty.elim e
    | Sum.inr c => Sum.inr c
  onRelation := fun {_} r ↦
    match r with
    | Sum.inl (Sum.inl e) => Empty.elim e
    | Sum.inl (Sum.inr s) => Sum.inl (Sum.inr s)
    | Sum.inr e => Empty.elim e

private noncomputable def kValToTwo₁ : Language.valuedRing →ᴸ LTwo :=
  jValCToTwo₁.comp (Language.valuedRing.lhomWithConstants (Fin 1))

private noncomputable def kValToTwo₂ : Language.valuedRing →ᴸ LTwo :=
  jValCToTwo₂.comp (Language.valuedRing.lhomWithConstants (Fin 1))

private noncomputable def valAtConst : LValC.Sentence :=
  Relations.boundedFormula₁
    (Sum.inl (Sum.inr ()) : LValC.Relations 1)
    (Constants.term (Sum.inr (0 : Fin 1) : LValC.Functions 0))

private lemma realize_valAtConst {M : Type 0} (str : LValC.Structure M) :
    @Sentence.Realize LValC M str valAtConst ↔
      str.RelMap (Sum.inl (Sum.inr ()) : LValC.Relations 1)
        ![str.funMap (Sum.inr (0 : Fin 1) : LValC.Functions 0) Fin.elim0] := by
  let _ := str
  dsimp only [valAtConst, Sentence.Realize, Formula.Realize, Relations.boundedFormula₁,
    Relations.boundedFormula, Constants.term, BoundedFormula.Realize, Term.realize]
  refine iff_of_eq (congrArg (str.RelMap _) ?_)
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
  dsimp only [Term.realize]
  congr 1
  funext j
  exact j.elim0

private abbrev LMS : MSLanguage.{0, 0, 0} Unit := MSLanguage.ofSingleSorted LTwo

private def subL₁ : LMS.Sublanguage where
  functions _ _ _ := Set.univ
  relations n _ := {r | ∃ r₁ : valRelLang.Relations n, r = Sum.inl (Sum.inl (Sum.inr r₁))}

private def subL₂ : LMS.Sublanguage where
  functions _ _ _ := Set.univ
  relations n _ := {r | ∃ r₂ : valRelLang.Relations n, r = Sum.inl (Sum.inr r₂)}

private lemma subL_sup_eq_top : subL₁ ⊔ subL₂ = (⊤ : LMS.Sublanguage) := by
  apply MSLanguage.Sublanguage.ext
  · funext n σ s
    ext f
    simp [subL₁, subL₂]
  · funext n σ
    ext r
    simp only [MSLanguage.Sublanguage.sup_relations, MSLanguage.Sublanguage.top_relations,
      Set.mem_union, Set.mem_univ, iff_true]
    rcases r with ((e | r₁) | r₂) | e
    · exact Empty.elim e
    · exact Or.inl ⟨r₁, rfl⟩
    · exact Or.inr ⟨r₂, rfl⟩
    · exact Empty.elim e

private lemma subL_inf_relations_empty (n : ℕ) (σ : Fin n → Unit) :
    (subL₁ ⊓ subL₂).relations n σ = ∅ := by
  ext r
  simp only [MSLanguage.Sublanguage.inf_relations, Set.mem_inter_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
  rw [hr₁] at hr₂
  cases Sum.inl_injective hr₂

private noncomputable def equivSubL₁ :
    MSLanguage.LEquiv (MSLanguage.ofSingleSorted LValC) subL₁.toLanguage where
  toLHom :=
    { onFunction := fun {_ _ _} f ↦ ⟨jValCToTwo₁.onFunction f, trivial⟩
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl (Sum.inl e) => Empty.elim e
        | Sum.inl (Sum.inr r₁) => ⟨Sum.inl (Sum.inl (Sum.inr r₁)), ⟨r₁, rfl⟩⟩
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {_ _ _} f ↦
        match f.val with
        | Sum.inl (Sum.inl (Sum.inl g)) => Sum.inl (Sum.inl g)
        | Sum.inl (Sum.inl (Sum.inr e)) => Empty.elim e
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr c => Sum.inr c
      onRelation := fun {_ _} r ↦
        match r.val, r.property with
        | Sum.inl (Sum.inl (Sum.inr r₁)), _ => Sum.inl (Sum.inr r₁) }
  left_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext n σ s f
      rcases f with (g | e) | c
      · rfl
      · exact Empty.elim e
      · rfl
    · funext n σ r
      rcases r with (e | r₁) | e
      · exact Empty.elim e
      · rfl
      · exact Empty.elim e
  right_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext n σ s f
      rcases f with ⟨((g | e) | e) | c, _⟩
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e
      · rfl
    · funext n σ r
      rcases r with ⟨_, ⟨r₁, rfl⟩⟩
      rfl

private noncomputable def equivSubL₂ :
    MSLanguage.LEquiv (MSLanguage.ofSingleSorted LValC) subL₂.toLanguage where
  toLHom :=
    { onFunction := fun {_ _ _} f ↦ ⟨jValCToTwo₂.onFunction f, trivial⟩
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl (Sum.inl e) => Empty.elim e
        | Sum.inl (Sum.inr r₂) => ⟨Sum.inl (Sum.inr r₂), ⟨r₂, rfl⟩⟩
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {_ _ _} f ↦
        match f.val with
        | Sum.inl (Sum.inl (Sum.inl g)) => Sum.inl (Sum.inl g)
        | Sum.inl (Sum.inl (Sum.inr e)) => Empty.elim e
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr c => Sum.inr c
      onRelation := fun {_ _} r ↦
        match r.val, r.property with
        | Sum.inl (Sum.inr r₂), _ => Sum.inl (Sum.inr r₂) }
  left_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext n σ s f
      rcases f with (g | e) | c
      · rfl
      · exact Empty.elim e
      · rfl
    · funext n σ r
      rcases r with (e | r₂) | e
      · exact Empty.elim e
      · rfl
      · exact Empty.elim e
  right_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext n σ s f
      rcases f with ⟨((g | e) | e) | c, _⟩
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e
      · rfl
    · funext n σ r
      rcases r with ⟨_, ⟨r₂, rfl⟩⟩
      rfl

private noncomputable def equivSubLInf :
    MSLanguage.LEquiv (MSLanguage.ofSingleSorted LRingC) (subL₁ ⊓ subL₂).toLanguage where
  toLHom :=
    { onFunction := fun {_ _ _} f ↦
        ⟨jValCToTwo₁.onFunction (jRingToValC.onFunction f), ⟨trivial, trivial⟩⟩
      onRelation := fun {_ _} r ↦
        match r with
        | Sum.inl e => Empty.elim e
        | Sum.inr e => Empty.elim e }
  invLHom :=
    { onFunction := fun {_ _ _} f ↦
        match f.val with
        | Sum.inl (Sum.inl (Sum.inl g)) => Sum.inl g
        | Sum.inl (Sum.inl (Sum.inr e)) => Empty.elim e
        | Sum.inl (Sum.inr e) => Empty.elim e
        | Sum.inr c => Sum.inr c
      onRelation := fun {n σ} r ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp
            (subL_inf_relations_empty n σ) r.val r.property) }
  left_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext n σ s f
      rcases f with g | c <;> rfl
    · funext n σ r
      rcases r with e | e <;> exact Empty.elim e
  right_inv := by
    refine MSLanguage.LHom.ext ?_ ?_
    · funext n σ s f
      rcases f with ⟨((g | e) | e) | c, _⟩
      · rfl
      · exact Empty.elim e
      · exact Empty.elim e
      · rfl
    · funext n σ r
      exact False.elim (Set.eq_empty_iff_forall_notMem.mp
          (subL_inf_relations_empty n σ) r.val r.property)

private lemma toLHom_comp_equivSubL₁ :
    subL₁.toLHom.comp equivSubL₁.toLHom = MSLanguage.LHom.equivSingleSorted.symm jValCToTwo₁ := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext n σ s f; rfl
  · funext n σ r
    rcases r with (e | r₁) | e
    · exact Empty.elim e
    · rfl
    · exact Empty.elim e

private lemma toLHom_comp_equivSubL₂ :
    subL₂.toLHom.comp equivSubL₂.toLHom = MSLanguage.LHom.equivSingleSorted.symm jValCToTwo₂ := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext n σ s f; rfl
  · funext n σ r
    rcases r with (e | r₂) | e
    · exact Empty.elim e
    · rfl
    · exact Empty.elim e

private lemma inclusion_inf_left_comp_equivSubLInf :
    (MSLanguage.Sublanguage.inclusion (L₁ := subL₁ ⊓ subL₂) (L₂ := subL₁) inf_le_left).comp
      equivSubLInf.toLHom =
      equivSubL₁.toLHom.comp (MSLanguage.LHom.equivSingleSorted.symm jRingToValC) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext n σ s f; rcases f with g | c <;> rfl
  · funext n σ r; rcases r with e | e <;> exact Empty.elim e

private lemma inclusion_inf_right_comp_equivSubLInf :
    (MSLanguage.Sublanguage.inclusion (L₁ := subL₁ ⊓ subL₂) (L₂ := subL₂) inf_le_right).comp
      equivSubLInf.toLHom =
      equivSubL₂.toLHom.comp (MSLanguage.LHom.equivSingleSorted.symm jRingToValC) := by
  refine MSLanguage.LHom.ext ?_ ?_
  · funext n σ s f; rcases f with g | c <;> rfl
  · funext n σ r; rcases r with e | e <;> exact Empty.elim e

private def conjList : List Language.valuedRing.Sentence → Language.valuedRing.Sentence
  | [] => ⊤
  | σ :: l => σ ⊓ conjList l

private lemma realize_conjList {M : Type*} [Language.valuedRing.Structure M] :
    ∀ l : List Language.valuedRing.Sentence,
      M ⊨ conjList l ↔ ∀ σ ∈ l, M ⊨ σ
  | [] => by simp [conjList]
  | σ :: l => by
    simp only [conjList, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
      List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl (realize_conjList l)

private lemma unique_type_zero_of_unique_univ {T : Language.valuedRing.Theory}
    (huniq : ∀ (F : Type u) [_root_.Field F] (u₁ u₂ : ValuationSubring F),
      @Theory.Model _ F (valStructure u₁) T →
      @Theory.Model _ F (valStructure u₂) T → u₁ = u₂)
    (F₀ : Type 0) [_root_.Field F₀] (u₁ u₂ : ValuationSubring F₀)
    (h₁ : @Theory.Model _ F₀ (valStructure u₁) T)
    (h₂ : @Theory.Model _ F₀ (valStructure u₂) T) : u₁ = u₂ := by
  let e : ULift.{u} F₀ ≃+* F₀ := ULift.ringEquiv
  let u₁' : ValuationSubring (ULift.{u} F₀) := u₁.comap e.toRingHom
  let u₂' : ValuationSubring (ULift.{u} F₀) := u₂.comap e.toRingHom
  have heq_equiv : ∀ (B : ValuationSubring F₀), ValElemEquiv (B.comap e.toRingHom) B := fun B ↦ by
    let _ := valStructure (B.comap e.toRingHom)
    let _ := valStructure B
    let eVal : Language.valuedRing.Equiv (ULift.{u} F₀) F₀ :=
      { toEquiv := e.toEquiv
        map_fun' := fun {_} f x ↦ by
          rcases f with f | f
          · cases f with
            | add => exact map_add e (x 0) (x 1)
            | mul => exact map_mul e (x 0) (x 1)
            | neg => exact map_neg e (x 0)
            | zero => exact map_zero e
            | one => exact map_one e
          · exact Empty.elim f
        map_rel' := fun {n} r _ ↦ by
          rcases r with r | r
          · exact Empty.elim r
          · cases n with
            | zero => exact Empty.elim r
            | succ m =>
              cases m with
              | zero => exact Iff.rfl
              | succ _ => exact Empty.elim r }
    exact eVal.toElementaryEmbedding.elementarilyEquivalent
  have h₁' : @Theory.Model _ (ULift.{u} F₀) (valStructure u₁') T := by
    let _ := valStructure u₁'
    let _ := valStructure u₁
    exact (heq_equiv u₁).theory_model_iff.mpr h₁
  have h₂' : @Theory.Model _ (ULift.{u} F₀) (valStructure u₂') T := by
    let _ := valStructure u₂'
    let _ := valStructure u₂
    exact (heq_equiv u₂).theory_model_iff.mpr h₂
  have hu' : u₁' = u₂' := huniq (ULift.{u} F₀) u₁' u₂' h₁' h₂'
  ext x
  exact ValuationSubring.ext_iff.mp hu' (ULift.up x)

private lemma msLHom_realize_equivSingleSorted {L₀ L₁ : Language.{0, 0}} (ϕ : L₀ →ᴸ L₁)
    (M : Type 0) (str₁ : L₁.Structure M) (σ : L₀.Sentence) :
    @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ M)
      (MSLanguage.MSStructure.equivSingleSorted.symm str₁)
      ((MSLanguage.LHom.equivSingleSorted.symm ϕ).onSentence
        (MSLanguage.MSSentence.equivSingleSorted.symm σ)) ↔
      @Sentence.Realize L₁ M str₁ (ϕ.onSentence σ) := by
  let _ : L₁.Structure M := str₁
  let str₀ : L₀.Structure M := @LHom.reduct _ _ ϕ M str₁
  have hexp₀ : @LHom.IsExpansionOn _ _ ϕ M str₀ str₁ := @LHom.isExpansionOn_reduct _ _ ϕ M str₁
  let strMS₁ : (MSLanguage.ofSingleSorted L₁).MSStructure (fun _ : Unit ↦ M) :=
    MSLanguage.MSStructure.equivSingleSorted.symm str₁
  let _ := strMS₁
  let ϕMS := MSLanguage.LHom.equivSingleSorted.symm ϕ
  let strMS₀ : (MSLanguage.ofSingleSorted L₀).MSStructure (fun _ : Unit ↦ M) :=
    @MSLanguage.LHom.reduct _ _ _ ϕMS (fun _ : Unit ↦ M) strMS₁
  let _ := strMS₀
  have hexpMS : @MSLanguage.LHom.IsExpansionOn _ _ _ ϕMS (fun _ : Unit ↦ M) strMS₀ strMS₁ :=
    MSLanguage.LHom.isExpansionOn_reduct ϕMS (fun _ : Unit ↦ M)
  have h₁ := @MSLanguage.LHom.realize_onSentence _ _ _ (fun _ : Unit ↦ M) strMS₀ strMS₁ ϕMS
    hexpMS (MSLanguage.MSSentence.equivSingleSorted.symm σ)
  have h₂ := @LHom.realize_onSentence L₀ L₁ M str₀ str₁ ϕ hexp₀ σ
  have hiff := @MSLanguage.MSSentence.realize_equivSingleSorted L₀ M str₀
    (MSLanguage.MSSentence.equivSingleSorted.symm σ)
  rw [Equiv.apply_symm_apply] at hiff
  exact h₁.trans (hiff.symm.trans h₂.symm)

private lemma isExpansionOn_lequiv_symm {S : Type*} {L₁ L₂ : MSLanguage S}
    (e : MSLanguage.LEquiv L₁ L₂) (M : S → Type*) (str₁ : L₁.MSStructure M) :
    @MSLanguage.LHom.IsExpansionOn _ _ _ e.toLHom M str₁
      (@MSLanguage.LHom.reduct _ _ _ e.symm.toLHom M str₁) := by
  let _ := str₁
  let _ : L₂.MSStructure M := @MSLanguage.LHom.reduct _ _ _ e.symm.toLHom M str₁
  refine ⟨fun f z ↦ ?_, fun r ↦ ?_⟩
  · change str₁.funMap (e.invLHom.onFunction (e.toLHom.onFunction f)) z = str₁.funMap f z
    rw [← MSLanguage.LHom.comp_onFunction, e.left_inv]
    rfl
  · change str₁.relMap (e.invLHom.onRelation (e.toLHom.onRelation r)) = str₁.relMap r
    rw [← MSLanguage.LHom.comp_onRelation, e.left_inv]
    rfl

private lemma models_two_imp_valAtConst {T : Language.valuedRing.Theory}
    (hvf : Theory.valuedField ⊆ T)
    (huniq₀ : ∀ (F₀ : Type 0) [_root_.Field F₀] (u₁ u₂ : ValuationSubring F₀),
      @Theory.Model _ F₀ (valStructure u₁) T →
      @Theory.Model _ F₀ (valStructure u₂) T → u₁ = u₂) :
    (kValToTwo₁.onTheory T ∪ kValToTwo₂.onTheory T) ⊨ᵇ
      (jValCToTwo₁.onSentence valAtConst ⟹ jValCToTwo₂.onSentence valAtConst) := by
  rw [Theory.models_sentence_iff]
  intro M
  let strM : LTwo.Structure M := inferInstance
  let S₁ : Language.valuedRing.Structure M := @LHom.reduct _ _ kValToTwo₁ M strM
  let S₂ : Language.valuedRing.Structure M := @LHom.reduct _ _ kValToTwo₂ M strM
  have hexp_k₁ : @LHom.IsExpansionOn _ _ kValToTwo₁ M S₁ strM :=
    @LHom.isExpansionOn_reduct _ _ kValToTwo₁ M strM
  have hexp_k₂ : @LHom.IsExpansionOn _ _ kValToTwo₂ M S₂ strM :=
    @LHom.isExpansionOn_reduct _ _ kValToTwo₂ M strM
  let SC₁ : LValC.Structure M := @LHom.reduct _ _ jValCToTwo₁ M strM
  let SC₂ : LValC.Structure M := @LHom.reduct _ _ jValCToTwo₂ M strM
  have hexp_j₁ : @LHom.IsExpansionOn _ _ jValCToTwo₁ M SC₁ strM :=
    @LHom.isExpansionOn_reduct _ _ jValCToTwo₁ M strM
  have hexp_j₂ : @LHom.IsExpansionOn _ _ jValCToTwo₂ M SC₂ strM :=
    @LHom.isExpansionOn_reduct _ _ jValCToTwo₂ M strM
  have hM_T₁ : @Theory.Model _ M S₁ T := by
    refine (@Theory.model_iff _ M S₁ T).mpr fun σ hσ ↦ ?_
    exact (@LHom.realize_onSentence _ _ M S₁ strM kValToTwo₁ hexp_k₁ σ).mp
      (M.is_model.realize_of_mem _ (Or.inl ⟨σ, hσ, rfl⟩))
  have hM_T₂ : @Theory.Model _ M S₂ T := by
    refine (@Theory.model_iff _ M S₂ T).mpr fun σ hσ ↦ ?_
    exact (@LHom.realize_onSentence _ _ M S₂ strM kValToTwo₂ hexp_k₂ σ).mp
      (M.is_model.realize_of_mem _ (Or.inr ⟨σ, hσ, rfl⟩))
  have hM_vf₁ : @Theory.Model _ M S₁ Theory.valuedField :=
    @Theory.Model.mono _ M S₁ _ _ hM_T₁ hvf
  have hM_vf₂ : @Theory.Model _ M S₂ Theory.valuedField :=
    @Theory.Model.mono _ M S₂ _ _ hM_T₂ hvf
  let fldM : _root_.Field M := @fieldOfModelValuedField M S₁ hM_vf₁
  let _ : _root_.Field M := fldM
  let u₁ : ValuationSubring M := @valuationSubringOfModel M S₁ hM_vf₁
  have hfun₂ : ∀ {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → M),
      S₂.funMap (Sum.inl f) x = (FirstOrder.Ring.compatibleRingOfRing M).funMap f x := by
    intro n f x
    have hS₁ := @valStructure_valuationSubringOfModel M S₁ hM_vf₁
    exact (congrArg (fun S ↦ S.funMap (Sum.inl f) x) hS₁).symm
  obtain ⟨u₂, hu₂_mem, hu₂_sent⟩ := exists_valuationSubring_eq_valStructure S₂ hfun₂ hM_vf₂
  have hval₁_eq : @valStructure M fldM u₁ = S₁ :=
    @valStructure_valuationSubringOfModel M S₁ hM_vf₁
  have hmod₁ : @Theory.Model _ M (valStructure u₁) T := hval₁_eq.symm ▸ hM_T₁
  have hmod₂ : @Theory.Model _ M (valStructure u₂) T :=
    (@Theory.model_iff _ M (valStructure u₂) T).mpr fun σ hσ ↦
      (hu₂_sent σ).mpr (hM_T₂.realize_of_mem σ hσ)
  have hu_eq : u₁ = u₂ := huniq₀ M u₁ u₂ hmod₁ hmod₂
  let c_elem : M := strM.funMap (Sum.inr (0 : Fin 1) : LTwo.Functions 0) Fin.elim0
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
  intro hc₁
  have hc₁' : @Sentence.Realize LValC M SC₁ valAtConst :=
    (@LHom.realize_onSentence _ _ M SC₁ strM jValCToTwo₁ hexp_j₁ valAtConst).mp hc₁
  have hc_in_u₁ : c_elem ∈ u₁ := by
    have hrel₁ := (realize_valAtConst SC₁).mp hc₁'
    have hsame : SC₁.RelMap (Sum.inl (Sum.inr ()) : LValC.Relations 1)
        ![SC₁.funMap (Sum.inr (0 : Fin 1) : LValC.Functions 0) Fin.elim0] =
        (c_elem ∈ u₁) := by
      change S₁.RelMap Language.valuedRing.valRel ![c_elem] = (c_elem ∈ u₁)
      rw [← hval₁_eq]
      rfl
    exact hsame ▸ hrel₁
  have hc_in_u₂ : c_elem ∈ u₂ := hu_eq ▸ hc_in_u₁
  have hrel₂ : S₂.RelMap Language.valuedRing.valRel ![c_elem] := (hu₂_mem c_elem).mp hc_in_u₂
  have hc₂' : @Sentence.Realize LValC M SC₂ valAtConst :=
    (realize_valAtConst SC₂).mpr hrel₂
  exact (@LHom.realize_onSentence _ _ M SC₂ strM jValCToTwo₂ hexp_j₂ valAtConst).mpr hc₂'

private lemma models_single_two_imp_valAtConst {S_fin : Finset LTwo.Sentence}
    (hS_ent : (S_fin : LTwo.Theory) ⊨ᵇ
      (jValCToTwo₁.onSentence valAtConst ⟹ jValCToTwo₂.onSentence valAtConst))
    (T₀ : List Language.valuedRing.Sentence)
    (f_src : ∀ χ ∈ S_fin, Language.valuedRing.Sentence)
    (hT₀ : ∀ χ (hχ : χ ∈ S_fin), f_src χ hχ ∈ T₀)
    (hf_eq : ∀ χ (hχ : χ ∈ S_fin),
      χ = kValToTwo₁.onSentence (f_src χ hχ) ∨ χ = kValToTwo₂.onSentence (f_src χ hχ)) :
    let σ₀ : Language.valuedRing.Sentence := conjList T₀
    let σc : LValC.Sentence := (Language.valuedRing.lhomWithConstants (Fin 1)).onSentence σ₀
    ∀ (M : Type 0) [LTwo.Structure M],
      M ⊨ jValCToTwo₁.onSentence (σc ⊓ valAtConst) →
      M ⊨ jValCToTwo₂.onSentence (σc ⟹ valAtConst) := by
  intro σ₀ σc M strM h₁
  have _ : Nonempty M :=
    ⟨strM.funMap (Sum.inl (Sum.inl (Sum.inl .zero)) : LTwo.Functions 0) Fin.elim0⟩
  let S₁ : Language.valuedRing.Structure M := @LHom.reduct _ _ kValToTwo₁ M strM
  let S₂ : Language.valuedRing.Structure M := @LHom.reduct _ _ kValToTwo₂ M strM
  have hexp_k₁ : @LHom.IsExpansionOn _ _ kValToTwo₁ M S₁ strM :=
    @LHom.isExpansionOn_reduct _ _ kValToTwo₁ M strM
  have hexp_k₂ : @LHom.IsExpansionOn _ _ kValToTwo₂ M S₂ strM :=
    @LHom.isExpansionOn_reduct _ _ kValToTwo₂ M strM
  let SC₁ : LValC.Structure M := @LHom.reduct _ _ jValCToTwo₁ M strM
  let SC₂ : LValC.Structure M := @LHom.reduct _ _ jValCToTwo₂ M strM
  have hexp_j₁ : @LHom.IsExpansionOn _ _ jValCToTwo₁ M SC₁ strM :=
    @LHom.isExpansionOn_reduct _ _ jValCToTwo₁ M strM
  have hexp_j₂ : @LHom.IsExpansionOn _ _ jValCToTwo₂ M SC₂ strM :=
    @LHom.isExpansionOn_reduct _ _ jValCToTwo₂ M strM
  have h₁_red : @Sentence.Realize _ M SC₁ (σc ⊓ valAtConst) :=
    (@LHom.realize_onSentence _ _ M SC₁ strM jValCToTwo₁ hexp_j₁ (σc ⊓ valAtConst)).mp h₁
  refine (@LHom.realize_onSentence _ _ M SC₂ strM jValCToTwo₂ hexp_j₂ (σc ⟹ valAtConst)).mpr ?_
  have h₁_split : @Sentence.Realize _ M SC₁ σc ∧ @Sentence.Realize _ M SC₁ valAtConst := by
    simpa [Sentence.Realize, Formula.Realize] using h₁_red
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp]
  intro h₂_σc
  have hk₁_eq : kValToTwo₁.onSentence σ₀ = jValCToTwo₁.onSentence σc :=
    congrFun (LHom.comp_onBoundedFormula jValCToTwo₁
      (Language.valuedRing.lhomWithConstants (Fin 1))) σ₀
  have hk₂_eq : kValToTwo₂.onSentence σ₀ = jValCToTwo₂.onSentence σc :=
    congrFun (LHom.comp_onBoundedFormula jValCToTwo₂
      (Language.valuedRing.lhomWithConstants (Fin 1))) σ₀
  have hM_σ₀₁ : @Sentence.Realize _ M S₁ σ₀ :=
    (@LHom.realize_onSentence _ _ M S₁ strM kValToTwo₁ hexp_k₁ σ₀).mp
      (hk₁_eq.symm ▸
        (@LHom.realize_onSentence _ _ M SC₁ strM jValCToTwo₁ hexp_j₁ σc).mpr h₁_split.1)
  have hM_σ₀₂ : @Sentence.Realize _ M S₂ σ₀ :=
    (@LHom.realize_onSentence _ _ M S₂ strM kValToTwo₂ hexp_k₂ σ₀).mp
      (hk₂_eq.symm ▸
        (@LHom.realize_onSentence _ _ M SC₂ strM jValCToTwo₂ hexp_j₂ σc).mpr h₂_σc)
  have hM_Sfin : M ⊨ (S_fin : LTwo.Theory) := by
    rw [Theory.model_iff]
    intro χ hχ
    rcases hf_eq χ hχ with h_inl | h_inr
    · rw [h_inl]
      exact (@LHom.realize_onSentence _ _ M S₁ strM kValToTwo₁ hexp_k₁ _).mpr
        ((@realize_conjList M S₁ T₀).mp hM_σ₀₁ _ (hT₀ χ hχ))
    · rw [h_inr]
      exact (@LHom.realize_onSentence _ _ M S₂ strM kValToTwo₂ hexp_k₂ _).mpr
        ((@realize_conjList M S₂ T₀).mp hM_σ₀₂ _ (hT₀ χ hχ))
  have himp : M ⊨ (jValCToTwo₁.onSentence valAtConst ⟹ jValCToTwo₂.onSentence valAtConst) :=
    hS_ent.realize_sentence M
  have hc₁ : M ⊨ jValCToTwo₁.onSentence valAtConst :=
    (@LHom.realize_onSentence _ _ M SC₁ strM jValCToTwo₁ hexp_j₁ valAtConst).mpr h₁_split.2
  have hc₂ : M ⊨ jValCToTwo₂.onSentence valAtConst := by
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at himp
    exact himp hc₁
  exact (@LHom.realize_onSentence _ _ M SC₂ strM jValCToTwo₂ hexp_j₂ valAtConst).mp hc₂

private lemma msModels_craig_premise {σc : LValC.Sentence}
    (hent_single_two : ∀ (M : Type 0) [LTwo.Structure M],
      M ⊨ jValCToTwo₁.onSentence (σc ⊓ valAtConst) →
      M ⊨ jValCToTwo₂.onSentence (σc ⟹ valAtConst)) :
    let φ₁_MS : subL₁.toLanguage.MSSentence :=
      equivSubL₁.onSentence (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⊓ valAtConst))
    let φ₂_MS : subL₂.toLanguage.MSSentence :=
      equivSubL₂.onSentence (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst))
    let inc₁ := MSLanguage.Sublanguage.inclusion (L₁ := subL₁) (L₂ := subL₁ ⊔ subL₂) le_sup_left
    let inc₂ := MSLanguage.Sublanguage.inclusion (L₁ := subL₂) (L₂ := subL₁ ⊔ subL₂) le_sup_right
    MSLanguage.MSTheory.ModelsBoundedFormula
      ({inc₁.onSentence φ₁_MS} : (subL₁ ⊔ subL₂).toLanguage.MSTheory)
      (inc₂.onSentence φ₂_MS) := by
  intro φ₁_MS φ₂_MS inc₁ inc₂
  rw [MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff]
  intro M₀ instM₀ hM₀
  have htop_comp₁ : (subL₁ ⊔ subL₂).toLHom.comp inc₁ = subL₁.toLHom :=
    MSLanguage.Sublanguage.toLHom_comp_inclusion le_sup_left
  have htop_comp₂ : (subL₁ ⊔ subL₂).toLHom.comp inc₂ = subL₂.toLHom :=
    MSLanguage.Sublanguage.toLHom_comp_inclusion le_sup_right
  let strLMS : LMS.MSStructure M₀ :=
    { funMap := fun f x ↦ instM₀.funMap ⟨f, by rw [subL_sup_eq_top]; trivial⟩ x
      relMap := fun r ↦ instM₀.relMap ⟨r, by rw [subL_sup_eq_top]; trivial⟩ }
  let _ := strLMS
  have hexp_sup : (subL₁ ⊔ subL₂).toLHom.IsExpansionOn M₀ := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hM₀_eq : (fun _ : Unit ↦ M₀ ()) = M₀ := funext fun u ↦ by cases u; rfl
  let strUnit : LMS.MSStructure (fun _ : Unit ↦ M₀ ()) := hM₀_eq ▸ strLMS
  let strTwo : LTwo.Structure (M₀ ()) :=
    MSLanguage.MSStructure.equivSingleSorted strUnit
  have h₁_raw : MSLanguage.MSSentence.Realize M₀ (inc₁.onSentence φ₁_MS) :=
    hM₀ _ (Set.mem_singleton _)
  have h₁_LMS : MSLanguage.MSSentence.Realize M₀
      ((subL₁ ⊔ subL₂).toLHom.onSentence (inc₁.onSentence φ₁_MS)) :=
    ((subL₁ ⊔ subL₂).toLHom.realize_onSentence _).mpr h₁_raw
  change MSLanguage.MSSentence.Realize M₀
      ((subL₁ ⊔ subL₂).toLHom.onBoundedFormula (inc₁.onBoundedFormula φ₁_MS)) at h₁_LMS
  rw [← MSLanguage.LHom.comp_onBoundedFormula, htop_comp₁] at h₁_LMS
  dsimp only [φ₁_MS] at h₁_LMS
  rw [MSLanguage.LEquiv.onSentence_apply] at h₁_LMS
  change MSLanguage.MSSentence.Realize M₀
      (subL₁.toLHom.onBoundedFormula (equivSubL₁.toLHom.onBoundedFormula _)) at h₁_LMS
  rw [← MSLanguage.LHom.comp_onBoundedFormula, toLHom_comp_equivSubL₁] at h₁_LMS
  have h₁_two : @Sentence.Realize LTwo (M₀ ()) strTwo
      (jValCToTwo₁.onSentence (σc ⊓ valAtConst)) := by
    have htr := msLHom_realize_equivSingleSorted jValCToTwo₁ (M₀ ()) strTwo (σc ⊓ valAtConst)
    rw [Equiv.symm_apply_apply] at htr
    cases hM₀_eq
    exact htr.mp h₁_LMS
  have h₂_two : @Sentence.Realize LTwo (M₀ ()) strTwo
      (jValCToTwo₂.onSentence (σc ⟹ valAtConst)) :=
    @hent_single_two (M₀ ()) strTwo h₁_two
  have h₂_LMS : MSLanguage.MSSentence.Realize M₀
      ((MSLanguage.LHom.equivSingleSorted.symm jValCToTwo₂).onSentence
        (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst))) := by
    have htr := msLHom_realize_equivSingleSorted jValCToTwo₂ (M₀ ()) strTwo (σc ⟹ valAtConst)
    rw [Equiv.symm_apply_apply] at htr
    cases hM₀_eq
    exact htr.mpr h₂_two
  change MSLanguage.MSSentence.Realize M₀
      ((MSLanguage.LHom.equivSingleSorted.symm jValCToTwo₂).onBoundedFormula
        (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst))) at h₂_LMS
  rw [← toLHom_comp_equivSubL₂, MSLanguage.LHom.comp_onBoundedFormula] at h₂_LMS
  change MSLanguage.MSSentence.Realize M₀ (subL₂.toLHom.onBoundedFormula φ₂_MS) at h₂_LMS
  rw [← htop_comp₂, MSLanguage.LHom.comp_onBoundedFormula] at h₂_LMS
  exact ((subL₁ ⊔ subL₂).toLHom.realize_onSentence _).mp h₂_LMS

private lemma realize_interpolant_zero {T : Language.valuedRing.Theory}
    {σ₀ : Language.valuedRing.Sentence}
    (hT_ent_σ₀ : ∀ (F₀ : Type 0) [Language.valuedRing.Structure F₀] [F₀ ⊨ T], F₀ ⊨ σ₀)
    {θ_MS : (subL₁ ⊓ subL₂).toLanguage.MSSentence}
    (hθ₁ : MSLanguage.MSTheory.ModelsBoundedFormula
      ({equivSubL₁.onSentence (MSLanguage.MSSentence.equivSingleSorted.symm
        ((Language.valuedRing.lhomWithConstants (Fin 1)).onSentence σ₀ ⊓ valAtConst))} :
        subL₁.toLanguage.MSTheory)
      ((MSLanguage.Sublanguage.inclusion inf_le_left).onSentence θ_MS))
    (hθ₂ : MSLanguage.MSTheory.ModelsBoundedFormula
      ({(MSLanguage.Sublanguage.inclusion inf_le_right).onSentence θ_MS} :
        subL₂.toLanguage.MSTheory)
      (equivSubL₂.onSentence (MSLanguage.MSSentence.equivSingleSorted.symm
        ((Language.valuedRing.lhomWithConstants (Fin 1)).onSentence σ₀ ⟹ valAtConst)))) :
    let θ_ringC : LRingC.Sentence :=
      MSLanguage.MSSentence.equivSingleSorted (equivSubLInf.symm.onSentence θ_MS)
    let ψ : Language.ring.Formula (Fin 1) := Formula.equivSentence.symm θ_ringC
    ∀ (F₀ : Type 0) [_root_.Field F₀] (u : ValuationSubring F₀),
      @Theory.Model _ F₀ (valStructure u) T →
      ∀ x : F₀, x ∈ u ↔
        @Language.Formula.Realize Language.ring F₀
          (FirstOrder.Ring.compatibleRingOfRing F₀).toStructure _ ψ ![x] := by
  intro θ_ringC ψ F₀ _ u huT x
  let σc : LValC.Sentence := (Language.valuedRing.lhomWithConstants (Fin 1)).onSentence σ₀
  let φ₁_MS : subL₁.toLanguage.MSSentence :=
    equivSubL₁.onSentence (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⊓ valAtConst))
  let φ₂_MS : subL₂.toLanguage.MSSentence :=
    equivSubL₂.onSentence (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst))
  let strRing₀ : Language.ring.Structure F₀ :=
    (FirstOrder.Ring.compatibleRingOfRing F₀).toStructure
  let _ := strRing₀
  let _ : Language.valuedRing.Structure F₀ := valStructure u
  have _ : Language.valuedRing.ringLHom.IsExpansionOn F₀ := valStructure_isExpansionOn u
  let strCon : (Language.constantsOn (Fin 1)).Structure F₀ := constantsOn.structure ![x]
  let strValC : LValC.Structure F₀ :=
    @Language.withConstantsStructure Language.valuedRing F₀ (valStructure u) (Fin 1) strCon
  let strRingC : LRingC.Structure F₀ :=
    @Language.withConstantsStructure Language.ring F₀ strRing₀ (Fin 1) strCon
  have hexp_valC : @LHom.IsExpansionOn _ _ (Language.valuedRing.lhomWithConstants (Fin 1)) F₀
      (valStructure u) strValC :=
    @LHom.sumInl_isExpansionOn _ _ F₀ (valStructure u) strCon
  have hreduct_j : @LHom.reduct _ _ jRingToValC F₀ strValC = strRingC := by
    dsimp [strValC, strRingC, Language.withConstantsStructure, jRingToValC, LHom.reduct]
    congr 1
    · funext n f z
      rcases f with f | c
      · exact valStructure_funMap_inl u f z
      · rfl
    · funext n r xs
      rcases r with e | e <;> exact Empty.elim e
  have hσc_true : @Sentence.Realize LValC F₀ strValC σc :=
    (@LHom.realize_onSentence _ _ F₀ (valStructure u) strValC
      (Language.valuedRing.lhomWithConstants (Fin 1)) hexp_valC σ₀).mpr (hT_ent_σ₀ F₀)
  have hvalAtConst_iff : @Sentence.Realize LValC F₀ strValC valAtConst ↔ x ∈ u :=
    realize_valAtConst strValC
  have hψ_iff_θ : @Language.Formula.Realize Language.ring F₀ strRing₀ _ ψ ![x] ↔
      @Sentence.Realize LRingC F₀ strRingC θ_ringC :=
    @Formula.realize_equivSentence_symm Language.ring F₀ strRing₀ (Fin 1) θ_ringC ![x]
  rw [hψ_iff_θ, ← hvalAtConst_iff]
  let strMS_ValC : (MSLanguage.ofSingleSorted LValC).MSStructure (fun _ : Unit ↦ F₀) :=
    MSLanguage.MSStructure.equivSingleSorted.symm strValC
  let strSub₁ : subL₁.toLanguage.MSStructure (fun _ : Unit ↦ F₀) :=
    @MSLanguage.LHom.reduct _ _ _ equivSubL₁.symm.toLHom (fun _ : Unit ↦ F₀) strMS_ValC
  let strSub₂ : subL₂.toLanguage.MSStructure (fun _ : Unit ↦ F₀) :=
    @MSLanguage.LHom.reduct _ _ _ equivSubL₂.symm.toLHom (fun _ : Unit ↦ F₀) strMS_ValC
  have hexp_e₁ : @MSLanguage.LHom.IsExpansionOn _ _ _ equivSubL₁.toLHom (fun _ : Unit ↦ F₀)
      strMS_ValC strSub₁ := isExpansionOn_lequiv_symm equivSubL₁ (fun _ : Unit ↦ F₀) strMS_ValC
  have hexp_e₂ : @MSLanguage.LHom.IsExpansionOn _ _ _ equivSubL₂.toLHom (fun _ : Unit ↦ F₀)
      strMS_ValC strSub₂ := isExpansionOn_lequiv_symm equivSubL₂ (fun _ : Unit ↦ F₀) strMS_ValC
  have hθ_eq_MS : equivSubLInf.toLHom.onSentence
      (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC) = θ_MS := by
    dsimp [θ_ringC]
    rw [Equiv.symm_apply_apply]
    exact equivSubLInf.onSentence.apply_symm_apply θ_MS
  have hexp_j : @LHom.IsExpansionOn _ _ jRingToValC F₀ strRingC strValC :=
    hreduct_j ▸ @LHom.isExpansionOn_reduct _ _ jRingToValC F₀ strValC
  constructor
  · intro hvc
    have hφ₁_ValC : @Sentence.Realize LValC F₀ strValC (σc ⊓ valAtConst) := by
      simpa [Sentence.Realize, Formula.Realize] using And.intro hσc_true hvc
    have hφ₁_sub₁ : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₁ φ₁_MS := by
      let _ := strMS_ValC
      let _ := strSub₁
      dsimp only [φ₁_MS]
      rw [MSLanguage.LEquiv.onSentence_apply, equivSubL₁.toLHom.realize_onSentence]
      have h := @MSLanguage.MSSentence.realize_equivSingleSorted LValC F₀ strValC
        (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⊓ valAtConst))
      rw [Equiv.apply_symm_apply] at h
      exact h.mp hφ₁_ValC
    have hinc₁_θ : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₁
        ((MSLanguage.Sublanguage.inclusion inf_le_left).onSentence θ_MS) := by
      let _ := strSub₁
      exact MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff.mp hθ₁ (fun _ : Unit ↦ F₀)
        fun χ hχ ↦ by rcases Set.mem_singleton_iff.mp hχ with rfl; exact hφ₁_sub₁
    rw [← hθ_eq_MS] at hinc₁_θ
    change @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₁
        ((MSLanguage.Sublanguage.inclusion inf_le_left).onBoundedFormula
          (equivSubLInf.toLHom.onBoundedFormula
            (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC))) at hinc₁_θ
    rw [← MSLanguage.LHom.comp_onBoundedFormula,
      inclusion_inf_left_comp_equivSubLInf, MSLanguage.LHom.comp_onBoundedFormula] at hinc₁_θ
    have h_in_ValC : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strMS_ValC
        ((MSLanguage.LHom.equivSingleSorted.symm jRingToValC).onSentence
          (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC)) := by
      let _ := strMS_ValC
      let _ := strSub₁
      exact (equivSubL₁.toLHom.realize_onSentence _).mp hinc₁_θ
    have h_j : @Sentence.Realize LValC F₀ strValC (jRingToValC.onSentence θ_ringC) :=
      (msLHom_realize_equivSingleSorted jRingToValC F₀ strValC θ_ringC).mp h_in_ValC
    exact (@LHom.realize_onSentence _ _ F₀ strRingC strValC jRingToValC hexp_j θ_ringC).mp h_j
  · intro hθ_rc
    have h_j : @Sentence.Realize LValC F₀ strValC (jRingToValC.onSentence θ_ringC) :=
      (@LHom.realize_onSentence _ _ F₀ strRingC strValC jRingToValC hexp_j θ_ringC).mpr hθ_rc
    have h_in_ValC : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strMS_ValC
        ((MSLanguage.LHom.equivSingleSorted.symm jRingToValC).onSentence
          (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC)) :=
      (msLHom_realize_equivSingleSorted jRingToValC F₀ strValC θ_ringC).mpr h_j
    have hinc₂_θ : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₂
        ((MSLanguage.Sublanguage.inclusion inf_le_right).onSentence θ_MS) := by
      rw [← hθ_eq_MS]
      change @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₂
          ((MSLanguage.Sublanguage.inclusion inf_le_right).onBoundedFormula
            (equivSubLInf.toLHom.onBoundedFormula
              (MSLanguage.MSSentence.equivSingleSorted.symm θ_ringC)))
      rw [← MSLanguage.LHom.comp_onBoundedFormula,
        inclusion_inf_right_comp_equivSubLInf, MSLanguage.LHom.comp_onBoundedFormula]
      let _ := strMS_ValC
      let _ := strSub₂
      exact (equivSubL₂.toLHom.realize_onSentence _).mpr h_in_ValC
    have hφ₂_sub₂ : @MSLanguage.MSSentence.Realize _ _ (fun _ : Unit ↦ F₀) strSub₂ φ₂_MS := by
      let _ := strSub₂
      exact MSLanguage.MSTheory.modelsBoundedFormula_sentence_iff.mp hθ₂ (fun _ : Unit ↦ F₀)
        fun χ hχ ↦ by rcases Set.mem_singleton_iff.mp hχ with rfl; exact hinc₂_θ
    have hφ₂_ValC : @Sentence.Realize LValC F₀ strValC (σc ⟹ valAtConst) := by
      let _ := strMS_ValC
      let _ := strSub₂
      dsimp only [φ₂_MS] at hφ₂_sub₂
      rw [MSLanguage.LEquiv.onSentence_apply, equivSubL₂.toLHom.realize_onSentence] at hφ₂_sub₂
      have h := @MSLanguage.MSSentence.realize_equivSingleSorted LValC F₀ strValC
        (MSLanguage.MSSentence.equivSingleSorted.symm (σc ⟹ valAtConst))
      rw [Equiv.apply_symm_apply] at h
      exact h.mpr hφ₂_sub₂
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp] at hφ₂_ValC
    exact hφ₂_ValC hσc_true

private lemma models_defForm_of_zero {T : Language.valuedRing.Theory}
    (hvf : Theory.valuedField ⊆ T) (ψ : Language.ring.Formula (Fin 1))
    (hψ_zero : ∀ (F₀ : Type 0) [_root_.Field F₀] (u : ValuationSubring F₀),
      @Theory.Model _ F₀ (valStructure u) T →
      ∀ x : F₀, x ∈ u ↔
        @Language.Formula.Realize Language.ring F₀
          (FirstOrder.Ring.compatibleRingOfRing F₀).toStructure _ ψ ![x]) :
    ∀ (F : Type w) [_root_.Field F] (u : ValuationSubring F),
      @Theory.Model _ F (valStructure u) T →
      ∀ x : F, x ∈ u ↔
        @Language.Formula.Realize Language.ring F
          (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ ψ ![x] := by
  let defForm : Language.valuedRing.Formula (Fin 1) :=
    BoundedFormula.iff
      (valPred (ringTerm (Term.var (Sum.inl (0 : Fin 1)))))
      (Language.valuedRing.ringLHom.onFormula ψ)
  have hT_ent_defForm : T ⊨ᵇ defForm := by
    rw [Theory.models_formula_iff]
    intro M v
    let strM : Language.valuedRing.Structure M := inferInstance
    have hM_vf : @Theory.Model _ M strM Theory.valuedField :=
      @Theory.Model.mono _ M strM _ _ M.is_model hvf
    let fldM : _root_.Field M := @fieldOfModelValuedField M strM hM_vf
    let _ : _root_.Field M := fldM
    let uM : ValuationSubring M := @valuationSubringOfModel M strM hM_vf
    have hval_eq : @valStructure M fldM uM = strM :=
      @valStructure_valuationSubringOfModel M strM hM_vf
    have hmod_uM : @Theory.Model _ M (valStructure uM) T := hval_eq.symm ▸ M.is_model
    have hiff_uM := hψ_zero M uM hmod_uM (v 0)
    have hv_eq : ![v 0] = v := by ext i; fin_cases i; rfl
    rw [hv_eq] at hiff_uM
    have hreal_uM :
        @Language.Formula.Realize Language.valuedRing M (valStructure uM) _ defForm v := by
      let _ : Language.ring.Structure M := (FirstOrder.Ring.compatibleRingOfRing M).toStructure
      let _ : Language.valuedRing.Structure M := valStructure uM
      have _ : Language.valuedRing.ringLHom.IsExpansionOn M := valStructure_isExpansionOn uM
      dsimp only [defForm]
      rw [Formula.Realize, BoundedFormula.realize_iff, realize_valPred]
      have hrf : @BoundedFormula.Realize _ M (valStructure uM) _ _
          (Language.valuedRing.ringLHom.onFormula ψ) v default ↔
          @Language.Formula.Realize _ M (valStructure uM) _
            (Language.valuedRing.ringLHom.onFormula ψ) v := Iff.rfl
      rw [hrf, realize_ringLHom_onFormula]
      simpa using hiff_uM
    exact @Eq.ndrec _ (valStructure uM)
      (fun S ↦ @Language.Formula.Realize Language.valuedRing M S _ defForm v)
      hreal_uM strM hval_eq
  intro F _ u huT x
  let _ : Language.ring.Structure F := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
  let _ : Language.valuedRing.Structure F := valStructure u
  have _ : Language.valuedRing.ringLHom.IsExpansionOn F := valStructure_isExpansionOn u
  have hreal : @Language.Formula.Realize Language.valuedRing F (valStructure u) _ defForm ![x] :=
    hT_ent_defForm.realize_formula F (v := ![x])
  dsimp only [defForm] at hreal
  rw [Formula.Realize, BoundedFormula.realize_iff, realize_valPred] at hreal
  have hrf : @BoundedFormula.Realize _ F (valStructure u) _ _
      (Language.valuedRing.ringLHom.onFormula ψ) ![x] default ↔
      @Language.Formula.Realize _ F (valStructure u) _
        (Language.valuedRing.ringLHom.onFormula ψ) ![x] := Iff.rfl
  rw [hrf, realize_ringLHom_onFormula] at hreal
  simpa using hreal

private lemma valElemEquiv_of_model_completeTheory {K : Type u} {F : Type w}
    [_root_.Field K] [_root_.Field F] (A : ValuationSubring K) (u : ValuationSubring F)
    (hu : @Theory.Model _ F (valStructure u)
      (@Language.completeTheory Language.valuedRing K (valStructure A))) :
    ValElemEquiv A u := by
  rw [valElemEquiv_iff]
  intro σ
  let _ := valStructure A
  let _ := valStructure u
  constructor
  · intro hK
    exact hu.realize_of_mem σ hK
  · intro hF
    by_contra hnK
    have hnot_mem : σ.not ∈ @Language.completeTheory Language.valuedRing K (valStructure A) := hnK
    exact (hu.realize_of_mem σ.not hnot_mem) hF

end PrivateBridge

/-- **Beth Definability for Valued Fields (Explicit Formula Extraction).** Let `T` be an
$\mathcal{L}_{\mathrm{val}}$-theory containing `Theory.valuedField`. If any two valuation subrings
`u₁, u₂` on the same field `F : Type u` modeling `T` are equal, then there exists a parameter-free
$\mathcal{L}_{\mathrm{ring}}$-formula `ψ` defining `u` in every model `(F, u)` of `T` across all
universes. -/
theorem exists_ringFormula_of_unique_model {T : Language.valuedRing.Theory}
    (hvf : Theory.valuedField ⊆ T)
    (huniq : ∀ (F : Type u) [_root_.Field F] (u₁ u₂ : ValuationSubring F),
      @Theory.Model _ F (valStructure u₁) T →
      @Theory.Model _ F (valStructure u₂) T → u₁ = u₂) :
    ∃ ψ : Language.ring.Formula (Fin 1),
      ∀ (F : Type w) [_root_.Field F] (u : ValuationSubring F),
        @Theory.Model _ F (valStructure u) T →
        ∀ x : F, x ∈ u ↔
          @Language.Formula.Realize Language.ring F
            (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ ψ ![x] := by
  classical
  -- Step 1: Descend implicit uniqueness to `Type 0` and establish semantic entailment in `LTwo`.
  have huniq₀ : ∀ (F₀ : Type 0) [_root_.Field F₀] (u₁ u₂ : ValuationSubring F₀),
      @Theory.Model _ F₀ (valStructure u₁) T →
      @Theory.Model _ F₀ (valStructure u₂) T → u₁ = u₂ :=
    fun F₀ _ u₁ u₂ h₁ h₂ ↦ unique_type_zero_of_unique_univ huniq F₀ u₁ u₂ h₁ h₂
  have hent_two := models_two_imp_valAtConst hvf huniq₀
  -- Step 2: Compactness extracts a finite conjunction `σ₀` entailed by `T`.
  obtain ⟨S_fin, hS_sub, hS_ent⟩ := Theory.models_iff_finset_models.mp hent_two
  have hex_src : ∀ χ ∈ S_fin, ∃ σ ∈ T,
      χ = kValToTwo₁.onSentence σ ∨ χ = kValToTwo₂.onSentence σ := by
    intro χ hχ
    rcases hS_sub hχ with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
    · exact ⟨σ, hσ, Or.inl rfl⟩
    · exact ⟨σ, hσ, Or.inr rfl⟩
  choose f_src hf_mem hf_eq using hex_src
  let T₀ : Finset Language.valuedRing.Sentence :=
      S_fin.attach.image (fun x ↦ f_src x.val x.property)
  let σ₀ : Language.valuedRing.Sentence := conjList T₀.toList
  have hT_ent_σ₀ : ∀ (F₀ : Type 0) [Language.valuedRing.Structure F₀] [F₀ ⊨ T], F₀ ⊨ σ₀ := by
    intro F₀ _ hFT
    rw [realize_conjList]
    intro σ hσ
    rw [Finset.mem_toList, Finset.mem_image] at hσ
    obtain ⟨⟨χ, hχ⟩, _, rfl⟩ := hσ
    exact hFT.realize_of_mem _ (hf_mem χ hχ)
  have hT₀_mem : ∀ χ (hχ : χ ∈ S_fin), f_src χ hχ ∈ T₀.toList := fun χ hχ ↦
    Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨⟨χ, hχ⟩, Finset.mem_attach _ _, rfl⟩)
  have hent_single_two := models_single_two_imp_valAtConst hS_ent T₀.toList f_src hT₀_mem hf_eq
  -- Step 3: Lift to `(subL₁ ⊔ subL₂).toLanguage` and apply multi-sorted Craig interpolation.
  have hent_MS := msModels_craig_premise hent_single_two
  obtain ⟨θ_MS, hθ₁, hθ₂⟩ := MSLanguage.Sublanguage.craig_interpolation hent_MS
  let θ_ringC : LRingC.Sentence :=
    MSLanguage.MSSentence.equivSingleSorted (equivSubLInf.symm.onSentence θ_MS)
  let ψ : Language.ring.Formula (Fin 1) := Formula.equivSentence.symm θ_ringC
  -- Step 4: Verify `ψ` on every `Type 0` model `(F₀, u)` and lift to arbitrary `Type w`.
  have hψ_zero := realize_interpolant_zero hT_ent_σ₀ hθ₁ hθ₂
  exact ⟨ψ, models_defForm_of_zero hvf ψ hψ_zero⟩

/-- **Beth's Definability Theorem for Valued Fields.** For any $\mathcal{L}_{\mathrm{val}}$-theory
`T` extending `Theory.valuedField`, implicit uniqueness of the valuation subring on models in
`Type u` is equivalent to the existence of a single parameter-free
$\mathcal{L}_{\mathrm{ring}}$-formula `ψ` defining the valuation subring in every model of `T` in
`Type u`. -/
theorem beth_definability_valuedField {T : Language.valuedRing.Theory}
    (hvf : Theory.valuedField ⊆ T) :
    (∀ (F : Type u) [_root_.Field F] (u₁ u₂ : ValuationSubring F),
      @Theory.Model _ F (valStructure u₁) T →
      @Theory.Model _ F (valStructure u₂) T → u₁ = u₂) ↔
    ∃ ψ : Language.ring.Formula (Fin 1),
      ∀ (F : Type u) [_root_.Field F] (u : ValuationSubring F),
        @Theory.Model _ F (valStructure u) T →
        ∀ x : F, x ∈ u ↔
          @Language.Formula.Realize Language.ring F
            (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ ψ ![x] := by
  constructor
  · exact fun huniq ↦ exists_ringFormula_of_unique_model.{u, u} hvf huniq
  · rintro ⟨ψ, hψ⟩ F _ u₁ u₂ h₁ h₂
    ext x
    exact (hψ F u₁ h₁ x).trans (hψ F u₂ h₂ x).symm

/-- Positive non-vacuity result: on $(\mathbb{Q}, \top)$, the complete valued-field theory
uniquely determines the trivial valuation subring and hence admits a uniform parameter-free
$\mathcal{L}_{\mathrm{ring}}$-definition via `exists_ringFormula_of_unique_model`. -/
theorem exists_ringFormula_completeTheory_top_rat :
    let T := @Language.completeTheory Language.valuedRing ℚ (valStructure (⊤ : ValuationSubring ℚ))
    Theory.valuedField ⊆ T ∧
    ∃ ψ : Language.ring.Formula (Fin 1),
      ∀ (F : Type 0) [_root_.Field F] (u : ValuationSubring F),
        @Theory.Model _ F (valStructure u) T →
        ∀ x : F, x ∈ u ↔
          @Language.Formula.Realize Language.ring F
            (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ ψ ![x] := by
  let T := @Language.completeTheory Language.valuedRing ℚ (valStructure (⊤ : ValuationSubring ℚ))
  have hvf : Theory.valuedField ⊆ T := fun σ hσ ↦
    (model_valuedField (⊤ : ValuationSubring ℚ)).realize_of_mem σ hσ
  refine ⟨hvf, exists_ringFormula_of_unique_model.{0, 0} hvf ?_⟩
  intro F _ u₁ u₂ h₁ h₂
  have htop : ∀ (u : ValuationSubring F), @Theory.Model _ F (valStructure u) T → u = ⊤ := by
    intro u hu
    have heq : ValElemEquiv (⊤ : ValuationSubring ℚ) u :=
      valElemEquiv_of_model_completeTheory (⊤ : ValuationSubring ℚ) u hu
    by_contra hne
    exact (heq.ne_top_iff.mpr hne) rfl
  rw [htop u₁ h₁, htop u₂ h₂]

/-- Sharpness counterexample: `Theory.valuedField` alone admits distinct valuation subrings on
`ℚ` (`ratFiveValuationSubring` and `⊤`), so no single parameter-free
$\mathcal{L}_{\mathrm{ring}}$-formula defines the valuation subring across all models of
`Theory.valuedField`. -/
theorem not_exists_ringFormula_valuedField :
    ¬ ∃ ψ : Language.ring.Formula (Fin 1),
      ∀ (F : Type 0) [_root_.Field F] (u : ValuationSubring F),
        @Theory.Model _ F (valStructure u) Theory.valuedField →
        ∀ x : F, x ∈ u ↔
          @Language.Formula.Realize Language.ring F
            (FirstOrder.Ring.compatibleRingOfRing F).toStructure _ ψ ![x] := by
  intro h
  have huniq := (beth_definability_valuedField.{0} (Set.Subset.refl Theory.valuedField)).mpr h
  let u₀ : ValuationSubring ℚ := ValuationSubring.ratFiveValuationSubring
  have hne : u₀ ≠ ⊤ := by
    intro htop
    have hmem : (5⁻¹ : ℚ) ∈ u₀ := htop ▸ ValuationSubring.mem_top _
    have hndvd : ¬ 5 ∣ (5⁻¹ : ℚ).den := ValuationSubring.mem_ratFiveValuationSubring_iff.mp hmem
    norm_num at hndvd
  exact hne (huniq ℚ u₀ ⊤ (model_valuedField u₀) (model_valuedField ⊤))

end FirstOrder.ValuedField

namespace ValuationSubring

open FirstOrder.ValuedField

/-- **Beth Definability Criterion for $\emptyset$-Definability.**
Let `A` be a valuation subring of a field `K : Type u`. If for every field `F : Type u` and any two
valuation subrings `u₁, u₂ : ValuationSubring F` satisfying `ValElemEquiv A u₁` and
`ValElemEquiv A u₂` we have `u₁ = u₂`, then `A` is $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$ (`A.IsZeroDefinable`). -/
theorem isZeroDefinable_of_unique_valElemEquiv {K : Type u} [_root_.Field K]
    (A : ValuationSubring K)
    (huniq : ∀ (F : Type u) [_root_.Field F] (u₁ u₂ : ValuationSubring F),
      ValElemEquiv A u₁ → ValElemEquiv A u₂ → u₁ = u₂) :
    A.IsZeroDefinable := by
  let T : Language.valuedRing.Theory :=
    @Language.completeTheory Language.valuedRing K (valStructure A)
  have hvf : Theory.valuedField ⊆ T := fun σ hσ ↦
    (model_valuedField A).realize_of_mem σ hσ
  have hmod_equiv : ∀ {F : Type u} [_root_.Field F] (u : ValuationSubring F),
      @Theory.Model _ F (valStructure u) T → ValElemEquiv A u :=
    fun u hu ↦ FirstOrder.ValuedField.valElemEquiv_of_model_completeTheory A u hu
  obtain ⟨ψ, hψ⟩ :=
    FirstOrder.ValuedField.exists_ringFormula_of_unique_model.{u, u} hvf
      (fun F _ u₁ u₂ h₁ h₂ ↦ huniq F u₁ u₂ (hmod_equiv u₁ h₁) (hmod_equiv u₂ h₂))
  have hA_mod : @Theory.Model _ K (valStructure A) T :=
    (@Theory.model_iff _ K (valStructure A) T).mpr fun _ h ↦ h
  exact ⟨ψ, hψ K A hA_mod⟩

end ValuationSubring
