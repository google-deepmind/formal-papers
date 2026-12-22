/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Interpretation.PiecewiseInfimum
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.Halting.Completeness
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.ModelTheory.Interpretation.PiecewiseCoding
import PaperLib.ModelTheory.Interpretation.PiecewiseValidityCoding
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.RE

/-!
# Complexity of Piecewise Interpretability and Essential Undecidability

This module develops the recursion-theoretic and complexity-theoretic infrastructure for piecewise
multi-dimensional first-order interpretations under standard Lean axioms:

- uniform recursive enumerability of consequence codes for a uniformly RE family of theories;
- invariance, characterization, and transfer of `Theory.IsEssentiallyUndecidable` under
  `Theory.PiecewiseInterprets` and `theoryInf`;
- `REPred` classification of `PiecewiseInterprets` into a fixed finite theory and `Σ⁰₃`
  (`TauCeti.ArithmeticalHierarchy.IsSigma ∅ 3`) classification of `PiecewiseInterprets` into a
  fixed RE theory over computable signatures with finite target signature.

## Main results

- `FirstOrder.Language.Theory.rePred_consequenceCodes_family`: uniform `REPred` of consequence
  codes for a uniform RE family of theories over a computable language.
- `FirstOrder.Language.Theory.IsEssentiallyUndecidable.undecidable_of_piecewiseInterprets`,
  `FirstOrder.Language.Theory.isEssentiallyUndecidable_iff_forall_piecewiseInterprets`,
  `FirstOrder.Language.Theory.IsEssentiallyUndecidable.of_piecewiseInterprets`,
  `FirstOrder.Language.Theory.IsEssentiallyUndecidable.theoryInf`: essential undecidability
  characterization, transfer, and closure under `theoryInf`.
- `FirstOrder.Language.Theory.rePred_piecewiseInterprets_of_finite`: `REPred` upper bound for
  piecewise interpretability into a fixed finite theory.
- `FirstOrder.Language.Theory.isSigma_three_piecewiseInterprets`: `Σ⁰₃` upper bound for
  piecewise interpretability from a uniform RE family of theories into a fixed RE theory.

## References

- A. Tarski, A. Mostowski, and R. M. Robinson, *Undecidable Theories*, North-Holland, 1953.
- H. Putnam, "Decidability and essential undecidability", *J. Symbolic Logic* **22** (1957),
  doi:10.2307/2964057.
- P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in
  Mathematical Logic, Springer-Verlag, 1993, doi:10.1007/978-3-662-22156-3.
- A. Visser, "An overview of interpretability logic", 1996.
- P. Lindström, *Aspects of Incompleteness*, Lecture Notes in Logic **10**, Springer-Verlag, 1997,
  doi:10.1007/978-3-662-21635-4.
- A. Visser, "Categories of theories and interpretations", in *Logic in Tehran*, Lecture Notes in
  Logic, Cambridge University Press, 2017, doi:10.1017/9781316755747.019.
-/

public section

namespace FirstOrder.Language

open FirstOrder BoundedFormula TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

/-! ### 1. Computable/RE Helper Combinators and Uniform RE Consequence Families -/

section UniformConsequenceFamily

private lemma computablePred_comp_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) :=
  hp.computable_of_manyOneReducible ⟨f, hf, fun _ ↦ Iff.rfl⟩

private lemma computablePred_eq' {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a := by
  classical
  exact Computable.computablePred (p := fun a ↦ f a = g a)
    ((Primrec.eq (α := β)).decide.to_comp.comp hf hg)

private lemma computablePred_mem_domStage_const {α : Type*} [Primcodable α]
    (c : Nat.Partrec.Code) {x s : α → ℕ} (hx : Computable x) (hs : Computable s) :
    ComputablePred fun a ↦ x a ∈ c.domStage (s a) :=
  ComputablePred.computable_of_manyOneReducible
    ⟨fun a ↦ ((c, s a), x a), ((Computable.const c).pair hs).pair hx, fun _ ↦ Iff.rfl⟩
    Nat.Partrec.Code.primrecRel_mem_domStage.computablePred

private lemma mem_domSet_iff_exists_domStage {α : Type*} [Primcodable α]
    (c : Nat.Partrec.Code) (a : α) :
    a ∈ c.domSet ↔ ∃ s : ℕ, Encodable.encode a ∈ c.domStage s := by
  rw [Nat.Partrec.Code.mem_domSet]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 (Part.get_mem h)
    exact ⟨s, Nat.Partrec.Code.mem_domStage.2 (Option.isSome_iff_exists.2 ⟨_, hs⟩)⟩
  · rintro ⟨s, hs⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Nat.Partrec.Code.mem_domStage.1 hs)
    exact (Nat.Partrec.Code.evaln_sound hy).1

private lemma exists_code_iff_domStage {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) :
    ∃ c : Nat.Partrec.Code, ∀ a : α, p a ↔ ∃ s : ℕ, Encodable.encode a ∈ c.domStage s := by
  obtain ⟨c, hc⟩ := (Nat.Partrec.Code.rePred_iff_exists_domSet (W := {a | p a})).1 hp
  refine ⟨c, fun a ↦ ?_⟩
  have hmem : a ∈ c.domSet ↔ p a := by rw [hc]; rfl
  exact hmem.symm.trans (mem_domSet_iff_exists_domStage c a)

private abbrev IndexedRel (L : Language.{0, 0}) : ℕ → Type
  | 0 => ℕ ⊕ L.Relations 0
  | k + 1 => L.Relations (k + 1)

private abbrev indexedLang (L : Language.{0, 0}) : Language.{0, 0} :=
  ⟨L.Functions, IndexedRel L⟩

private def indexedInl {L : Language.{0, 0}} : L →ᴸ indexedLang L where
  onFunction {_} f := f
  onRelation {n} R := match n with
    | 0 => Sum.inr R
    | _ + 1 => R

private def idxMarker (L : Language.{0, 0}) (n : ℕ) : (indexedLang L).Sentence :=
  BoundedFormula.rel (L := indexedLang L) (n := 0) (Sum.inl n : IndexedRel L 0) Fin.elim0

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (hp.not.and hq.not).not.of_eq fun _ ↦ by simp only [not_and, not_not, or_iff_not_imp_left]

private instance instComputableLanguageIndexedLang (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputableLanguage (indexedLang L) where
  encodeFunc {n} f := ComputableLanguage.encodeFunc (L := L) (n := n) f
  encodeFunc_injective {n} _ _ h := ComputableLanguage.encodeFunc_injective (L := L) (n := n) h
  encodeRel {n} R := match n, R with
    | 0, .inl k => 2 * k
    | 0, .inr R₀ => 2 * ComputableLanguage.encodeRel (L := L) R₀ + 1
    | _ + 1, R => ComputableLanguage.encodeRel (L := L) R
  encodeRel_injective {n} R S h := by
    cases n with
    | zero =>
      rcases R with k₁ | R₁ <;> rcases S with k₂ | R₂ <;> dsimp only at h
      · exact congrArg Sum.inl (by omega)
      · omega
      · omega
      · exact congrArg Sum.inr (ComputableLanguage.encodeRel_injective (L := L) (by omega))
    | succ k => exact ComputableLanguage.encodeRel_injective (L := L) h
  computablePred_funcRange := ComputableLanguage.computablePred_funcRange (L := L)
  computablePred_relRange := by
    have h0 : ComputablePred fun p : ℕ × ℕ ↦ p.1 = 0 :=
      computablePred_eq' Computable.fst (Computable.const 0)
    have hmod : ComputablePred fun p : ℕ × ℕ ↦ p.2 % 2 = 0 :=
      computablePred_eq' (Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2))
        (Computable.const 0)
    have hhalf : Computable fun p : ℕ × ℕ ↦ (0, p.2 / 2) :=
      (Computable.const 0).pair
        (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))
    have hrel0 := computablePred_comp_bool (ComputableLanguage.computablePred_relRange (L := L))
      hhalf
    have hrel := ComputableLanguage.computablePred_relRange (L := L)
    have hp := computablePred_or (h0.and (computablePred_or hmod (hmod.not.and hrel0)))
      (h0.not.and hrel)
    refine hp.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · cases n with
      | zero =>
        rintro (⟨_, h⟩ | ⟨hne, _⟩)
        · rcases h with h | ⟨hodd, R, hR⟩
          · refine ⟨Sum.inl (c / 2), ?_⟩; dsimp only; omega
          · refine ⟨Sum.inr R, ?_⟩; dsimp only at hodd hR ⊢; omega
        · exact False.elim (hne rfl)
      | succ k =>
        rintro (⟨h0, _⟩ | ⟨_, R, hR⟩)
        · exact absurd h0 (Nat.succ_ne_zero k)
        · exact ⟨R, hR⟩
    · rintro ⟨R, hR⟩
      cases n with
      | zero =>
        refine .inl ⟨rfl, ?_⟩
        rcases R with k | R₀ <;> dsimp only at hR
        · exact .inl (by omega)
        · exact .inr ⟨by dsimp only; omega, R₀, by dsimp only; omega⟩
      | succ k => exact .inr ⟨Nat.succ_ne_zero k, R, hR⟩

private lemma primrec_encodeSentence_indexedInl (L : Language.{0, 0}) [ComputableLanguage L] :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ σ : L.Sentence,
      g (encodeSentence σ) = encodeSentence ((indexedInl (L := L)).onSentence σ) := by
  refine LHom.primrec_encodeSentence indexedInl
    (gf := fun _ f ↦ f) (gr := fun n r ↦ if n = 0 then 2 * r + 1 else r)
    Primrec.snd.to₂ ?_ (fun _ ↦ rfl) (fun {n} R ↦ ?_)
  · exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) Primrec.snd).to₂
  · cases n <;> rfl

private lemma realize_idxMarker_iff {L : Language.{0, 0}} (n : ℕ)
    {M : Type*} [(indexedLang L).Structure M] :
    M ⊨ idxMarker L n ↔
      Structure.RelMap (L := indexedLang L) (n := 0) (Sum.inl n) (Fin.elim0 : Fin 0 → M) := by
  rw [Sentence.Realize, Formula.Realize, idxMarker, BoundedFormula.Realize]
  simp [Subsingleton.elim _ (Fin.elim0 : Fin 0 → M)]

private lemma encodeSentence_imp' {L : Language.{0, 0}} [ComputableLanguage L]
    (φ ψ : L.Sentence) :
    encodeSentence (φ ⟹ ψ) = impCode (encodeSentence φ) (encodeSentence ψ) := rfl

private def familyUnion {L : Language.{0, 0}} (T : ℕ → L.Theory) : (indexedLang L).Theory :=
  ⋃ n, (fun σ ↦ idxMarker L n ⟹ (indexedInl (L := L)).onSentence σ) '' T n

@[instance_reducible]
private def indexedExpand {L : Language.{0, 0}} (M : Type*) [L.Structure M] (n : ℕ) :
    (indexedLang L).Structure M where
  funMap := Structure.funMap (L := L)
  RelMap {k} R x := match k, R with
    | 0, .inl m => m = n
    | 0, .inr R₀ => Structure.RelMap (L := L) R₀ x
    | _ + 1, R => Structure.RelMap (L := L) R x

private lemma familyUnion_entails_iff {L : Language.{0, 0}} (T : ℕ → L.Theory) (n : ℕ)
    (σ : L.Sentence) :
    familyUnion T ⊨ᵇ (idxMarker L n ⟹ (indexedInl (L := L)).onSentence σ) ↔ T n ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  constructor
  · intro h M
    let _ : (indexedLang L).Structure M := indexedExpand M n
    have _ : (indexedInl (L := L)).IsExpansionOn M :=
      ⟨fun {_} _ _ ↦ rfl, fun {k} R x ↦ by cases k <;> rfl⟩
    have hUT : (M : Type) ⊨ familyUnion T := (Theory.model_iff _).mpr fun ψ hψ ↦ by
      rcases Set.mem_iUnion.1 hψ with ⟨k, φ, hφ, rfl⟩
      rw [Sentence.realize_imp, realize_idxMarker_iff]
      intro hk
      change k = n at hk
      rcases hk with rfl
      exact (LHom.realize_onSentence (M : Type) indexedInl φ).2
        (Theory.realize_sentence_of_mem (T k) hφ)
    have hImp := h (Theory.ModelType.of (familyUnion T) M)
    change (M : Type) ⊨ (idxMarker L n ⟹ (indexedInl (L := L)).onSentence σ) at hImp
    rw [Sentence.realize_imp, realize_idxMarker_iff] at hImp
    exact (LHom.realize_onSentence (M : Type) indexedInl σ).1 (hImp rfl)
  · intro h M
    rw [Sentence.realize_imp]
    intro hn
    let _ : L.Structure M := (indexedInl (L := L)).reduct M
    have _ : (indexedInl (L := L)).IsExpansionOn M := ⟨fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ rfl⟩
    have _ : (M : Type) ⊨ T n := (Theory.model_iff _).mpr fun φ hφ ↦ by
      have hmem : (idxMarker L n ⟹ (indexedInl (L := L)).onSentence φ) ∈ familyUnion T :=
        Set.mem_iUnion.2 ⟨n, φ, hφ, rfl⟩
      have himp := Theory.realize_sentence_of_mem (familyUnion T) hmem (M := M)
      rw [Sentence.realize_imp] at himp
      exact (LHom.realize_onSentence (M : Type) indexedInl φ).1 (himp hn)
    exact (LHom.realize_onSentence (M : Type) indexedInl σ).2 (h (Theory.ModelType.of (T n) M))

/-- Uniform recursive enumerability of consequence codes for a uniform RE family of theories. -/
theorem Theory.rePred_consequenceCodes_family {L : Language.{0, 0}} [ComputableLanguage L]
    {T : ℕ → L.Theory}
    (hT : REPred fun p : ℕ × ℕ ↦ theoryCodes L (T p.1) p.2) :
    REPred fun p : ℕ × ℕ ↦ (T p.1).consequenceCodes p.2 := by
  -- Step 1: Compile marker sentences `P_n` and guarded implications `P_n → ι(σ)` primitively.
  obtain ⟨g, hg_prim, hg⟩ := primrec_encodeSentence_indexedInl L
  obtain ⟨cT, hcT_iff⟩ := exists_code_iff_domStage hT
  have hmarker : Primrec fun n : ℕ ↦ encodeSentence (idxMarker L n) := by
    have h0 : ∀ n : ℕ, encodeSentence (idxMarker L n) =
        relCode 0 (2 * n) (Encodable.encode ([] : List ℕ)) := fun n ↦ by
      rw [encodeSentence_def, encodeFormula_def, idxMarker, encodeBoundedFormula_rel]
      simp only [List.ofFn_zero]
      rfl
    exact (primrec_relCode.comp (((Primrec.const 0).pair
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).pair
        (Primrec.const (Encodable.encode ([] : List ℕ))))).of_eq fun n ↦ (h0 n).symm
  have himp_prim : Primrec₂ fun n c : ℕ ↦
      impCode (encodeSentence (idxMarker L n)) (g c) :=
    primrec₂_impCode.comp (hmarker.comp Primrec.fst) (hg_prim.comp Primrec.snd)
  -- Step 2: Show the amalgamated theory `familyUnion T` is recursively enumerable.
  have hUT_re : (familyUnion T).IsRE := by
    rw [Theory.isRE_iff]
    have hfn : Computable fun p : ℕ × ℕ ↦ p.2.unpair.1 :=
      Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)
    have hfm : Computable fun p : ℕ × ℕ ↦ p.2.unpair.2.unpair.1 :=
      Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)))
    have hfs : Computable fun p : ℕ × ℕ ↦ p.2.unpair.2.unpair.2 :=
      Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)))
    have henc : Computable fun p : ℕ × ℕ ↦
        Encodable.encode (p.2.unpair.1, p.2.unpair.2.unpair.1) :=
      Computable.encode.comp (hfn.pair hfm)
    have hmem : ComputablePred fun p : ℕ × ℕ ↦
        Encodable.encode (p.2.unpair.1, p.2.unpair.2.unpair.1) ∈
          cT.domStage p.2.unpair.2.unpair.2 :=
      computablePred_mem_domStage_const cT henc hfs
    have heq : ComputablePred fun p : ℕ × ℕ ↦
        p.1 = impCode (encodeSentence (idxMarker L p.2.unpair.1))
          (g p.2.unpair.2.unpair.1) :=
      computablePred_eq' Computable.fst (himp_prim.to_comp.comp hfn hfm)
    have hboth : REPred fun c : ℕ ↦ ∃ k : ℕ,
        Encodable.encode (k.unpair.1, k.unpair.2.unpair.1) ∈ cT.domStage k.unpair.2.unpair.2 ∧
        c = impCode (encodeSentence (idxMarker L k.unpair.1)) (g k.unpair.2.unpair.1) :=
      ComputablePred.rePred_exists
        (p := fun c k ↦ Encodable.encode (k.unpair.1, k.unpair.2.unpair.1) ∈
          cT.domStage k.unpair.2.unpair.2 ∧
          c = impCode (encodeSentence (idxMarker L k.unpair.1)) (g k.unpair.2.unpair.1))
        (hmem.and heq)
    refine hboth.of_eq fun c ↦ ⟨?_, ?_⟩
    · rintro ⟨k, hk_stage, hceq⟩
      obtain ⟨σ, hσmem, hσeq⟩ := (hcT_iff (_, _)).2 ⟨_, hk_stage⟩
      dsimp only at hσmem hσeq
      refine ⟨idxMarker L k.unpair.1 ⟹ (indexedInl (L := L)).onSentence σ,
        Set.mem_iUnion.2 ⟨_, σ, hσmem, rfl⟩, ?_⟩
      rw [hceq, ← hσeq, encodeSentence_imp', hg σ]
    · rintro ⟨ψ, hψmem, rfl⟩
      rcases Set.mem_iUnion.1 hψmem with ⟨n, σ, hσmem, rfl⟩
      obtain ⟨s, hs⟩ := (hcT_iff (n, encodeSentence σ)).1 ⟨σ, hσmem, rfl⟩
      refine ⟨Nat.pair n (Nat.pair (encodeSentence σ) s), ?_⟩
      simp only [Nat.unpair_pair]
      exact ⟨hs, by rw [encodeSentence_imp', hg σ]⟩
  -- Step 3: Reduce `(T n).consequenceCodes` to `(familyUnion T).consequenceCodes` via `himp_prim`.
  have hUT_conseq : REPred (familyUnion T).consequenceCodes :=
    Theory.isRE_consequenceCodes_of_isRE hUT_re
  have hred : (fun p : ℕ × ℕ ↦ (familyUnion T).consequenceCodes
      (impCode (encodeSentence (idxMarker L p.1)) (g p.2))) ≤₀
      (familyUnion T).consequenceCodes :=
    ⟨fun p ↦ impCode (encodeSentence (idxMarker L p.1)) (g p.2), himp_prim.to_comp,
      fun _ ↦ Iff.rfl⟩
  refine (REPred.and (computablePred_comp_bool (computablePred_isSentenceCode L)
      Computable.snd).to_re (hUT_conseq.of_manyOneReducible hred)).of_eq
    fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hσeq⟩, hconseq⟩
    obtain ⟨ψ, hψent, hψeq⟩ := hconseq
    dsimp only at hσeq hψeq
    have hψeq' : encodeSentence ψ =
        encodeSentence (idxMarker L n ⟹ (indexedInl (L := L)).onSentence σ) := by
      rw [hψeq, ← hσeq, encodeSentence_imp', hg σ]
    have hψ := encodeSentence_injective hψeq'
    subst hψ
    exact ⟨σ, (familyUnion_entails_iff T n σ).1 hψent, hσeq⟩
  · rintro ⟨σ, hσent, rfl⟩
    refine ⟨⟨σ, rfl⟩, idxMarker L n ⟹ (indexedInl (L := L)).onSentence σ,
      (familyUnion_entails_iff T n σ).2 hσent, ?_⟩
    dsimp only
    rw [encodeSentence_imp', hg σ]

end UniformConsequenceFamily

/-! ### 2. Essential Undecidability under Piecewise Interpretability and Infima -/

section EssentialUndecidability

/-- If `U` is essentially undecidable and `V` is satisfiable and piecewise interprets `U`, then
`V` is undecidable (over computable signatures with finite target signature). -/
theorem Theory.IsEssentiallyUndecidable.undecidable_of_piecewiseInterprets
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {U : L₂.Theory} {V : L₁.Theory} (hU : U.IsEssentiallyUndecidable)
    (hV : V.IsSatisfiable) (hI : V.PiecewiseInterprets U) :
    V.IsUndecidable := by
  obtain ⟨I, hIvia⟩ := hI
  let U' : L₂.Theory := {σ | V ⊨ᵇ I.translateSentence σ}
  have hsub : U ⊆ U' := fun σ hσ ↦ hIvia.2 σ hσ
  have hQuotModel : ∀ (M : Theory.ModelType V) {w : Fin I.paramDim → M}
      (hw : I.paramFormula.Realize w default),
      let hVal := hIvia.validIn_of_models M
      let Q := I.InterpretedQuotient M w (hVal.validAt hw).equivalence
      let _ : L₂.Structure Q := (hVal.validAt hw).quotientStructure
      Nonempty Q ∧ Q ⊨ U' := fun M {w} hw ↦ by
    let hVal := hIvia.validIn_of_models M
    let Q := I.InterpretedQuotient M w (hVal.validAt hw).equivalence
    let _ : L₂.Structure Q := (hVal.validAt hw).quotientStructure
    refine ⟨let ⟨x, hx⟩ := (hVal.validAt hw).nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩,
      (Theory.model_iff _).mpr fun σ hσ ↦
        (I.realize_translateSentence_quotient_iff hVal σ).1
          (Theory.models_sentence_iff.1 hσ M) w hw⟩
  have hsatU' : U'.IsSatisfiable := by
    obtain ⟨M⟩ := hV
    obtain ⟨w, hw⟩ := (hIvia.validIn_of_models M).nonempty_param
    let hVal := hIvia.validIn_of_models M
    let Q := I.InterpretedQuotient M w (hVal.validAt hw).equivalence
    let _ : L₂.Structure Q := (hVal.validAt hw).quotientStructure
    obtain ⟨_, _⟩ := hQuotModel M hw
    exact Theory.Model.isSatisfiable Q
  have hU'_undec : U'.IsUndecidable := hU.2 U' hsub hsatU'
  have hequiv : ∀ σ : L₂.Sentence, U' ⊨ᵇ σ ↔ V ⊨ᵇ I.translateSentence σ := fun σ ↦ by
    refine ⟨fun h ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
      fun h ↦ Theory.models_sentence_of_mem h⟩
    have hVal : I.ValidIn M := hIvia.validIn_of_models M
    refine (I.realize_translateSentence_quotient_iff hVal σ).2 fun w hw ↦ ?_
    let Q := I.InterpretedQuotient M w (hVal.validAt hw).equivalence
    let _ : L₂.Structure Q := (hVal.validAt hw).quotientStructure
    obtain ⟨_, _⟩ := hQuotModel M hw
    exact Theory.models_sentence_iff.1 h (Theory.ModelType.of U' Q)
  intro hdecV
  exact hU'_undec (Theory.isDecidable_of_computable_reduction I.translateSentence
    (computable_encodeSentence_translateSentence I) hequiv hdecV)

/-- A theory `U` in a computable finite signature is essentially undecidable iff `U` is
satisfiable and every satisfiable theory (in a computable language) piecewise interpreting `U` is
undecidable. -/
theorem Theory.isEssentiallyUndecidable_iff_forall_piecewiseInterprets
    {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (U : L.Theory) :
    U.IsEssentiallyUndecidable ↔
      U.IsSatisfiable ∧ ∀ {L₁ : Language.{0, 0}} [ComputableLanguage L₁]
        (V : L₁.Theory), V.IsSatisfiable → V.PiecewiseInterprets U → V.IsUndecidable := by
  constructor
  · intro hU
    refine ⟨hU.1, fun V hV hI ↦ hU.undecidable_of_piecewiseInterprets hV hI⟩
  · rintro ⟨hsat, h⟩
    refine ⟨hsat, fun T' hsub hT'sat ↦ ?_⟩
    exact h T' hT'sat ((Theory.PiecewiseInterprets.refl U).mono_left hsub)

/-- Essential undecidability transfers backwards along piecewise interpretability for satisfiable
theories over computable signatures (with finite target signature). -/
theorem Theory.IsEssentiallyUndecidable.of_piecewiseInterprets
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {U : L₂.Theory} {V : L₁.Theory} (hU : U.IsEssentiallyUndecidable)
    (hV : V.IsSatisfiable) (hI : V.PiecewiseInterprets U) :
    V.IsEssentiallyUndecidable :=
  ⟨hV, fun _ hsub hsat ↦ hU.undecidable_of_piecewiseInterprets hsat (hI.mono_left hsub)⟩

private lemma primrec_encodeSentence_propInl (L₁ L₂ : Language.{0, 0})
    [ComputableLanguage L₁] [ComputableLanguage L₂] :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ σ : L₁.Sentence,
      g (encodeSentence σ) = encodeSentence ((propInl (L₁ := L₁) (L₂ := L₂)).onSentence σ) :=
  LHom.primrec_encodeSentence propInl
    (gf := fun _ c ↦ 2 * c) (gr := fun _ c ↦ 2 * c + 1)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma primrec_encodeSentence_propInr (L₁ L₂ : Language.{0, 0})
    [ComputableLanguage L₁] [ComputableLanguage L₂] :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ σ : L₂.Sentence,
      g (encodeSentence σ) = encodeSentence ((propInr (L₁ := L₁) (L₂ := L₂)).onSentence σ) :=
  LHom.primrec_encodeSentence propInr
    (gf := fun _ c ↦ 2 * c + 1) (gr := fun _ c ↦ 2 * c + 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
    (Primrec.succ.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Primrec.snd))).to₂
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma propLang_expand_left {L₁ L₂ : Language.{0, 0}} (M : Type*) [Nonempty M]
    [L₁.Structure M] (U : L₁.Theory) (V : L₂.Theory) (hM : M ⊨ U) :
    ∃ _ : (propLang L₁ L₂).Structure M, M ⊨ theoryInf U V := by
  classical
  let s : (propLang L₁ L₂).Structure M :=
    { funMap := fun f x ↦ match f with
        | .inl f₁ => Structure.funMap (L := L₁) f₁ x
        | .inr _ => Classical.arbitrary M
      RelMap := fun R x ↦ match R with
        | .marker => True
        | .inl R₁ => Structure.RelMap (L := L₁) R₁ x
        | .inr _ => False }
  let _ : (propLang L₁ L₂).Structure M := s
  have _ : (propInl (L₁ := L₁) (L₂ := L₂)).IsExpansionOn M := ⟨fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ rfl⟩
  have hmark : M ⊨ propMarker L₁ L₂ := by
    rw [propMarker_def]; change True; trivial
  refine ⟨s, (Theory.model_iff _).mpr ?_⟩
  rintro _ hσ
  rcases (mem_theoryInf.1 hσ) with ⟨φ, hφ, rfl⟩ | ⟨_, _, rfl⟩
  · rw [Sentence.realize_imp, LHom.realize_onSentence]
    exact fun _ ↦ Theory.realize_sentence_of_mem U hφ
  · rw [Sentence.realize_imp, Sentence.realize_not]
    exact fun hn ↦ False.elim (hn hmark)

private lemma undecidable_of_lHom_models {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] (f : L₁ →ᴸ L₂)
    (hf : ∃ g : ℕ → ℕ, Primrec g ∧ ∀ σ : L₁.Sentence,
      g (encodeSentence σ) = encodeSentence (f.onSentence σ))
    {U : L₁.Theory} (hU : U.IsEssentiallyUndecidable)
    {W : L₂.Theory} (hsub : ∀ σ ∈ U, W ⊨ᵇ f.onSentence σ)
    (hsat : W.IsSatisfiable) : W.IsUndecidable := by
  let U' : L₁.Theory := {σ | W ⊨ᵇ f.onSentence σ}
  have hReductModel : ∀ M : Theory.ModelType W,
      let _ : L₁.Structure M := f.reduct M
      (M : Type) ⊨ U' := fun M ↦ by
    let _ : L₁.Structure M := f.reduct M
    have _ : f.IsExpansionOn M := ⟨fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ rfl⟩
    exact (Theory.model_iff _).mpr fun σ hσ ↦
      (LHom.realize_onSentence (M : Type) f σ).1 (Theory.models_sentence_iff.1 hσ M)
  have hU'sat : U'.IsSatisfiable := by
    obtain ⟨M⟩ := hsat
    let _ : L₁.Structure M := f.reduct M
    have _ : (M : Type) ⊨ U' := hReductModel M
    exact Theory.Model.isSatisfiable (M : Type)
  have hU'undec : U'.IsUndecidable := hU.2 U' hsub hU'sat
  have hequiv : ∀ σ : L₁.Sentence, U' ⊨ᵇ σ ↔ W ⊨ᵇ f.onSentence σ := fun σ ↦ by
    refine ⟨fun h ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
      fun h ↦ Theory.models_sentence_of_mem h⟩
    let _ : L₁.Structure M := f.reduct M
    have _ : f.IsExpansionOn M := ⟨fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ rfl⟩
    have _ : (M : Type) ⊨ U' := hReductModel M
    exact (LHom.realize_onSentence (M : Type) f σ).2
      (Theory.models_sentence_iff.1 h (Theory.ModelType.of U' M))
  obtain ⟨g, hg_prim, hg⟩ := hf
  intro hdec
  exact hU'undec (Theory.isDecidable_of_computable_reduction f.onSentence
    ⟨g, hg_prim.to_comp, hg⟩ hequiv hdec)

private lemma undecidable_of_insert_imp_lHom {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] (f : L₁ →ᴸ L₂)
    (hf : ∃ g : ℕ → ℕ, Primrec g ∧ ∀ σ : L₁.Sentence,
      g (encodeSentence σ) = encodeSentence (f.onSentence σ))
    {U : L₁.Theory} (hU : U.IsEssentiallyUndecidable)
    {W : L₂.Theory} {τ : L₂.Sentence}
    (himp : ∀ σ ∈ U, (τ ⟹ f.onSentence σ) ∈ W)
    (hsat : (insert τ W).IsSatisfiable) : W.IsUndecidable := by
  have hsub : ∀ σ ∈ U, insert τ W ⊨ᵇ f.onSentence σ := fun σ hσ ↦
    Theory.models_sentence_iff.2 fun M ↦ by
      have h1 : (M : Type) ⊨ τ := Theory.realize_sentence_of_mem (insert τ W) (Set.mem_insert _ _)
      have h2 : (M : Type) ⊨ (τ ⟹ f.onSentence σ) :=
        Theory.realize_sentence_of_mem (insert τ W) (Set.mem_insert_of_mem _ (himp σ hσ))
      rw [Sentence.realize_imp] at h2
      exact h2 h1
  intro hdec
  have hdec' : (insert τ W).IsDecidable := by
    have hunion : insert τ W = W ∪ {τ} := (Set.insert_eq _ _).trans (Set.union_comm _ _)
    rw [hunion]
    exact hdec.union_finite (Set.finite_singleton _)
  exact undecidable_of_lHom_models f hf hU hsub hsat hdec'

/-- The piecewise interpretability infimum `theoryInf U V` of two essentially undecidable theories
is essentially undecidable. -/
theorem Theory.IsEssentiallyUndecidable.theoryInf {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    {U : L₁.Theory} {V : L₂.Theory}
    (hU : U.IsEssentiallyUndecidable) (hV : V.IsEssentiallyUndecidable) :
    (theoryInf U V).IsEssentiallyUndecidable := by
  refine ⟨?_, fun W hsub hsat ↦ ?_⟩
  · obtain ⟨M⟩ := hU.1
    obtain ⟨s, hmod⟩ := propLang_expand_left M U V M.is_model
    exact Theory.Model.isSatisfiable (M : Type)
  · let W₁ : (propLang L₁ L₂).Theory := insert (propMarker L₁ L₂) W
    by_cases hsat₁ : W₁.IsSatisfiable
    · exact undecidable_of_insert_imp_lHom propInl (primrec_encodeSentence_propInl L₁ L₂) hU
        (fun σ hσ ↦ hsub (mem_theoryInf.2 (.inl ⟨σ, hσ, rfl⟩))) hsat₁
    · have hsat₂ : (insert (∼(propMarker L₁ L₂)) W).IsSatisfiable := by
        obtain ⟨M⟩ := hsat
        have _ : (M : Type) ⊨ insert (∼(propMarker L₁ L₂)) W :=
          (Theory.model_iff _).mpr fun σ hσ ↦ by
            rcases Set.mem_insert_iff.1 hσ with rfl | hσW
            · rw [Sentence.realize_not]
              intro hmark
              apply hsat₁
              have _ : (M : Type) ⊨ W₁ := (Theory.model_iff _).mpr fun τ hτ ↦
                (Set.mem_insert_iff.1 hτ).elim (fun h ↦ h ▸ hmark)
                  (fun h ↦ Theory.realize_sentence_of_mem W h)
              exact Theory.Model.isSatisfiable (M : Type)
            · exact Theory.realize_sentence_of_mem W hσW
        exact Theory.Model.isSatisfiable (M : Type)
      exact undecidable_of_insert_imp_lHom propInr (primrec_encodeSentence_propInr L₁ L₂) hV
        (fun σ hσ ↦ hsub (mem_theoryInf.2 (.inr ⟨σ, hσ, rfl⟩))) hsat₂

end EssentialUndecidability

/-! ### 3. RE and `Σ⁰₃` Bounds for Piecewise Interpretability -/

section ComplexityBounds

private lemma isSigma_one_forall_mem_list {α : Type*} [Primcodable α]
    {q : α × ℕ → Prop} (hq : REPred q) {fl : α → List ℕ} (hfl : Computable fl) :
    IsSigma ∅ 1 fun a : α ↦ ∀ c ∈ fl a, q (a, c) := by
  -- Step 1: Extract a stage-enumeration code for `q` and check bounded stage lists computably.
  obtain ⟨cQ, hcQ'⟩ := exists_code_iff_domStage hq
  have hstep : ComputablePred fun z : (α × ℕ) × ℕ ↦
      ¬ (Encodable.encode (z.1.1, (fl z.1.1).getD z.2 0) ∈
        cQ.domStage ((Denumerable.ofNat (List ℕ) z.1.2).getD z.2 0)) := by
    have ha : Computable fun z : (α × ℕ) × ℕ ↦ z.1.1 :=
      Computable.fst.comp Computable.fst
    have hys : Computable fun z : (α × ℕ) × ℕ ↦ Denumerable.ofNat (List ℕ) z.1.2 :=
      (Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp Computable.fst)
    have hflz : Computable fun z : (α × ℕ) × ℕ ↦ fl z.1.1 := hfl.comp ha
    have hgetC : Computable fun z : (α × ℕ) × ℕ ↦ (fl z.1.1).getD z.2 0 :=
      (Primrec.list_getD 0).to_comp.comp hflz Computable.snd
    have hgetS : Computable fun z : (α × ℕ) × ℕ ↦
        (Denumerable.ofNat (List ℕ) z.1.2).getD z.2 0 :=
      (Primrec.list_getD 0).to_comp.comp hys Computable.snd
    exact (computablePred_mem_domStage_const cQ
      (Computable.encode.comp (ha.pair hgetC)) hgetS).not
  have hexLt : ComputablePred fun z : (α × ℕ) × ℕ ↦
      ∃ i < z.2, ¬ (Encodable.encode (z.1.1, (fl z.1.1).getD i 0) ∈
        cQ.domStage ((Denumerable.ofNat (List ℕ) z.1.2).getD i 0)) :=
    ComputablePred.exists_lt (p := fun (u : α × ℕ) (i : ℕ) ↦
      ¬ (Encodable.encode (u.1, (fl u.1).getD i 0) ∈
        cQ.domStage ((Denumerable.ofNat (List ℕ) u.2).getD i 0))) hstep
  have hallLt : ComputablePred fun p : α × ℕ ↦
      ∀ i < (fl p.1).length, Encodable.encode (p.1, (fl p.1).getD i 0) ∈
        cQ.domStage ((Denumerable.ofNat (List ℕ) p.2).getD i 0) :=
    (computablePred_comp_bool hexLt.not
      (Computable.id.pair (Primrec.list_length.to_comp.comp (hfl.comp Computable.fst)))).of_eq
      fun p ↦ by simp only [not_exists, not_and, not_not]; rfl
  have hlen : ComputablePred fun p : α × ℕ ↦
      (Denumerable.ofNat (List ℕ) p.2).length = (fl p.1).length :=
    computablePred_eq'
      (Primrec.list_length.to_comp.comp ((Primrec.ofNat (List ℕ)).to_comp.comp Computable.snd))
      (Primrec.list_length.to_comp.comp (hfl.comp Computable.fst))
  -- Step 2: Project out the coded witness stage list to obtain a `Σ⁰₁` predicate.
  have hex : REPred fun a : α ↦ ∃ e : ℕ,
      (Denumerable.ofNat (List ℕ) e).length = (fl a).length ∧
      ∀ i < (fl a).length, Encodable.encode (a, (fl a).getD i 0) ∈
        cQ.domStage ((Denumerable.ofNat (List ℕ) e).getD i 0) :=
    ComputablePred.rePred_exists (p := fun a e ↦
      (Denumerable.ofNat (List ℕ) e).length = (fl a).length ∧
      ∀ i < (fl a).length, Encodable.encode (a, (fl a).getD i 0) ∈
        cQ.domStage ((Denumerable.ofNat (List ℕ) e).getD i 0))
      (hlen.and hallLt)
  refine isSigma_one_empty_iff_rePred.2 (hex.of_eq fun a ↦ ⟨?_, ?_⟩)
  · rintro ⟨e, _, hall⟩ c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    refine (hcQ' (a, _)).2 ⟨(Denumerable.ofNat (List ℕ) e).getD i 0, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hi] using hall i hi
  · intro hall
    have hfin : ∀ i : Fin (fl a).length,
        ∃ s : ℕ, Encodable.encode (a, (fl a)[i.val]) ∈ cQ.domStage s :=
      fun i ↦ (hcQ' (a, _)).1 (hall _ (List.getElem_mem i.isLt))
    choose ys hys using hfin
    refine ⟨Encodable.encode (List.ofFn ys), ?_⟩
    simp only [Denumerable.ofNat_encode, List.length_ofFn, true_and]
    intro i hi
    simpa [List.getD_eq_getElem?_getD, hi] using hys ⟨i, hi⟩

private def defaultRawPiecewiseInterp : RawPiecewiseInterp :=
  ⟨0, [], 0, 0, [], [], [], []⟩

private lemma piecewiseInterprets_iff_raw {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    (S : L₁.Theory) (T : L₂.Theory) :
    S.PiecewiseInterprets T ↔
      ∃ r : RawPiecewiseInterp, r.WellFormed L₁ L₂ ∧
        (∀ c ∈ r.rawValidityCodes L₂, S.consequenceCodes c) ∧
        (∀ σ ∈ T, S.consequenceCodes (r.translateSentenceCode (encodeSentence σ))) := by
  constructor
  · rintro ⟨I, hval, htrans⟩
    refine ⟨I.toRaw, I.wellFormed_toRaw, fun c hc ↦ ?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := (I.rawValidityCodes_toRaw c).1 hc
      exact ⟨σ, hval σ hσ, rfl⟩
    · exact ⟨I.translateSentence σ, htrans σ hσ, (I.translateSentenceCode_toRaw σ).symm⟩
  · rintro ⟨r, hr, hval, htrans⟩
    refine ⟨r.toInterp hr, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨τ, hτent, hτeq⟩ := hval (encodeSentence σ)
        ((r.rawValidityCodes_toInterp hr _).2 ⟨σ, hσ, rfl⟩)
      exact encodeSentence_injective hτeq ▸ hτent
    · obtain ⟨τ, hτent, hτeq⟩ := htrans σ hσ
      rw [r.translateSentenceCode_toInterp hr σ] at hτeq
      exact encodeSentence_injective hτeq ▸ hτent

private lemma computable_decodeRaw_getD :
    Computable fun e : ℕ ↦ (Encodable.decode (α := RawPiecewiseInterp) e).getD
      defaultRawPiecewiseInterp := by
  have hdec : Primrec (Encodable.decode (α := RawPiecewiseInterp)) := Primrec.decode
  have hopt : Primrec (fun p : Option RawPiecewiseInterp × RawPiecewiseInterp ↦ p.1.getD p.2) :=
    (Primrec.option_casesOn Primrec.fst Primrec.snd Primrec.snd.to₂).of_eq
      fun ⟨o, d⟩ ↦ by cases o <;> rfl
  exact (hopt.comp (hdec.pair (Primrec.const defaultRawPiecewiseInterp))).to_comp

private lemma computablePred_decodeRaw_isSome :
    ComputablePred fun e : ℕ ↦ (Encodable.decode (α := RawPiecewiseInterp) e).isSome = true := by
  have hdec : Primrec (Encodable.decode (α := RawPiecewiseInterp)) := Primrec.decode
  have his : Primrec fun o : Option RawPiecewiseInterp ↦ o.isSome :=
    (Primrec.option_casesOn Primrec.id (Primrec.const false)
      (Primrec.const true).to₂).of_eq fun o ↦ by cases o <;> rfl
  exact Computable.computablePred (p := fun e : ℕ ↦
    (Encodable.decode (α := RawPiecewiseInterp) e).isSome = true) (his.comp hdec).to_comp

/-- For a uniform RE family `S : ℕ → L₁.Theory` and a fixed finite theory `T : L₂.Theory` over
computable signatures (with `L₂` finite), `fun n ↦ (S n).PiecewiseInterprets T` is `REPred`. -/
theorem Theory.rePred_piecewiseInterprets_of_finite {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {S : ℕ → L₁.Theory} (hS : REPred fun p : ℕ × ℕ ↦ theoryCodes L₁ (S p.1) p.2)
    {T : L₂.Theory} (hT : T.Finite) :
    REPred fun n ↦ (S n).PiecewiseInterprets T := by
  -- Step 1: Collect the finite target axiom codes and build the `Σ⁰₁` matrix on raw records.
  let cs : List ℕ := hT.toFinset.toList.map encodeSentence
  have hS_conseq : REPred fun p : ℕ × ℕ ↦ (S p.1).consequenceCodes p.2 :=
    Theory.rePred_consequenceCodes_family hS
  have hS_conseq' : REPred fun z : (ℕ × RawPiecewiseInterp) × ℕ ↦
      (S z.1.1).consequenceCodes z.2 :=
    hS_conseq.of_manyOneReducible
      ⟨fun z ↦ (z.1.1, z.2), (Computable.fst.comp Computable.fst).pair Computable.snd,
        fun _ ↦ Iff.rfl⟩
  have hlist_prim : Primrec fun q : ℕ × RawPiecewiseInterp ↦
      q.2.rawValidityCodes L₂ ++ cs.map q.2.translateSentenceCode :=
    Primrec.list_append.comp
      ((RawPiecewiseInterp.primrec_rawValidityCodes L₂).comp Primrec.snd)
      (Primrec.list_map (Primrec.const cs)
        (RawPiecewiseInterp.primrec₂_translateSentenceCode.comp
          (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)
  have hval_trans : IsSigma ∅ 1 fun q : ℕ × RawPiecewiseInterp ↦
      ∀ c ∈ q.2.rawValidityCodes L₂ ++ cs.map q.2.translateSentenceCode,
        (S q.1).consequenceCodes c :=
    isSigma_one_forall_mem_list hS_conseq' hlist_prim.to_comp
  have hvalid : IsSigma ∅ 1 fun q : ℕ × RawPiecewiseInterp ↦ q.2.WellFormed L₁ L₂ :=
    (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.mpr
      (computablePred_comp_bool (RawPiecewiseInterp.computablePred_wellFormed L₁ L₂)
        Computable.snd)).one_of_zero
  have hq : IsSigma ∅ 1 fun q : ℕ × RawPiecewiseInterp ↦
      q.2.WellFormed L₁ L₂ ∧
        ∀ c ∈ q.2.rawValidityCodes L₂ ++ cs.map q.2.translateSentenceCode,
          (S q.1).consequenceCodes c :=
    hvalid.and hval_trans
  -- Step 2: Pull back along raw-record decoding and existentially project over raw record codes.
  have hdec : IsSigma ∅ 1 fun p : ℕ × ℕ ↦
      (Encodable.decode (α := RawPiecewiseInterp) p.2).isSome = true ∧
        ((Encodable.decode (α := RawPiecewiseInterp) p.2).getD defaultRawPiecewiseInterp).WellFormed
          L₁ L₂ ∧
        ∀ c ∈ ((Encodable.decode (α := RawPiecewiseInterp) p.2).getD
            defaultRawPiecewiseInterp).rawValidityCodes L₂ ++
          cs.map ((Encodable.decode (α := RawPiecewiseInterp) p.2).getD
            defaultRawPiecewiseInterp).translateSentenceCode,
          (S p.1).consequenceCodes c :=
    ((TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.mpr
      (computablePred_comp_bool computablePred_decodeRaw_isSome Computable.snd)).one_of_zero).and
      (hq.preimage (Computable.fst.pair
        (computable_decodeRaw_getD.comp Computable.snd)).computableIn)
  refine isSigma_one_empty_iff_rePred.1 (hdec.exists_nat.of_eq fun n ↦ ?_)
  rw [piecewiseInterprets_iff_raw]
  constructor
  · rintro ⟨e, hsome, hr, hcs⟩
    obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.1 hsome
    rw [hr_eq, Option.getD_some] at hr hcs
    refine ⟨r, hr, fun c hc ↦ hcs c (List.mem_append.2 (.inl hc)), fun σ hσ ↦ ?_⟩
    refine hcs _ (List.mem_append.2 (.inr (List.mem_map.2 ⟨encodeSentence σ, ?_, rfl⟩)))
    exact List.mem_map.2 ⟨σ, Finset.mem_toList.2 (hT.mem_toFinset.2 hσ), rfl⟩
  · rintro ⟨r, hr, hvr, htr⟩
    refine ⟨Encodable.encode r, ?_⟩
    simp only [Encodable.encodek, Option.isSome_some, Option.getD_some, List.mem_append,
      List.mem_map, true_and]
    refine ⟨hr, fun c hc ↦ ?_⟩
    rcases hc with hc | ⟨c₀, hc₀, rfl⟩
    · exact hvr c hc
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hc₀
      exact htr σ (by simpa [cs] using hσ)

/-- For a uniform RE family `S : ℕ → L₁.Theory` and a fixed RE theory `T : L₂.Theory` over
computable signatures (with `L₂` finite), `fun n ↦ (S n).PiecewiseInterprets T` lies in `Σ⁰₃`
(`TauCeti.ArithmeticalHierarchy.IsSigma ∅ 3`). -/
theorem Theory.isSigma_three_piecewiseInterprets {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {S : ℕ → L₁.Theory} (hS : REPred fun p : ℕ × ℕ ↦ theoryCodes L₁ (S p.1) p.2)
    {T : L₂.Theory} (hT : T.IsRE) :
    IsSigma ∅ 3 fun n ↦ (S n).PiecewiseInterprets T := by
  -- Step 1: Fix stage-enumeration codes for `(S n).consequenceCodes` and `T`.
  have hS_conseq : REPred fun p : ℕ × ℕ ↦ (S p.1).consequenceCodes p.2 :=
    Theory.rePred_consequenceCodes_family hS
  have hS_conseq' : REPred fun z : (ℕ × RawPiecewiseInterp) × ℕ ↦
      (S z.1.1).consequenceCodes z.2 :=
    hS_conseq.of_manyOneReducible
      ⟨fun z ↦ (z.1.1, z.2), (Computable.fst.comp Computable.fst).pair Computable.snd,
        fun _ ↦ Iff.rfl⟩
  obtain ⟨cS, hcS_iff⟩ := exists_code_iff_domStage hS_conseq
  obtain ⟨cT, hcT_iff⟩ := exists_code_iff_domStage hT
  -- Step 2: Classify well-formedness, finite validity checks, and axiom translation as `Π⁰₂`.
  have hvalid : IsPi ∅ 2 fun q : ℕ × RawPiecewiseInterp ↦ q.2.WellFormed L₁ L₂ :=
    (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.mpr
      (computablePred_comp_bool (RawPiecewiseInterp.computablePred_wellFormed L₁ L₂)
        Computable.snd)).pi_succ.succ
  have hval : IsPi ∅ 2 fun q : ℕ × RawPiecewiseInterp ↦
      ∀ c ∈ q.2.rawValidityCodes L₂, (S q.1).consequenceCodes c :=
    (isSigma_one_forall_mem_list hS_conseq'
      ((RawPiecewiseInterp.primrec_rawValidityCodes L₂).to_comp.comp Computable.snd)).pi_succ
  have hP : ComputablePred fun z : (ℕ × RawPiecewiseInterp) × ℕ ↦
      z.2.unpair.1 ∈ cT.domStage z.2.unpair.2 :=
    computablePred_mem_domStage_const cT
      (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))
      (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))
  have htr_prim : Primrec fun w : ((ℕ × RawPiecewiseInterp) × ℕ) × ℕ ↦
      w.1.1.2.translateSentenceCode w.1.2.unpair.1 :=
    RawPiecewiseInterp.primrec₂_translateSentenceCode.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
  have hQ : ComputablePred fun w : ((ℕ × RawPiecewiseInterp) × ℕ) × ℕ ↦
      Encodable.encode (w.1.1.1, w.1.1.2.translateSentenceCode w.1.2.unpair.1) ∈
        cS.domStage w.2 :=
    computablePred_mem_domStage_const cS
      (Computable.encode.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair htr_prim.to_comp))
      Computable.snd
  have h1 : IsSigma ∅ 1 fun z : (ℕ × RawPiecewiseInterp) × ℕ ↦
      ¬ (z.2.unpair.1 ∈ cT.domStage z.2.unpair.2) :=
    (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.mpr hP.not).one_of_zero
  have h2 : IsSigma ∅ 1 fun z : (ℕ × RawPiecewiseInterp) × ℕ ↦
      ∃ t : ℕ, Encodable.encode (z.1.1, z.1.2.translateSentenceCode z.2.unpair.1) ∈
        cS.domStage t :=
    isSigma_succ_iff.2 ⟨_,
      isPi_zero_iff.2
        (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.mpr hQ),
      fun _ ↦ Iff.rfl⟩
  have hmat : IsSigma ∅ 1 fun z : (ℕ × RawPiecewiseInterp) × ℕ ↦
      z.2.unpair.1 ∈ cT.domStage z.2.unpair.2 →
        ∃ t : ℕ, Encodable.encode (z.1.1, z.1.2.translateSentenceCode z.2.unpair.1) ∈
          cS.domStage t :=
    (h1.or h2).of_eq fun _ ↦ imp_iff_not_or.symm
  have htrans : IsPi ∅ 2 fun q : ℕ × RawPiecewiseInterp ↦
      ∀ k : ℕ, k.unpair.1 ∈ cT.domStage k.unpair.2 →
        ∃ t : ℕ, Encodable.encode (q.1, q.2.translateSentenceCode k.unpair.1) ∈
          cS.domStage t :=
    isPi_succ_iff.2 ⟨_, hmat, fun _ ↦ Iff.rfl⟩
  -- Step 3: Pull back along raw-record decoding and existentially quantify over codes (`Σ⁰₃`).
  have hbody := hvalid.and (hval.and htrans)
  have hdec := ((TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.mpr
    (computablePred_comp_bool computablePred_decodeRaw_isSome Computable.snd)).pi_succ.succ).and
    (hbody.preimage (Computable.fst.pair
      (computable_decodeRaw_getD.comp Computable.snd)).computableIn)
  refine isSigma_succ_iff.2 ⟨_, hdec, fun n ↦ ?_⟩
  rw [piecewiseInterprets_iff_raw]
  constructor
  · rintro ⟨r, hr, hvr, htr⟩
    refine ⟨Encodable.encode r, ?_⟩
    simp only [Encodable.encodek, Option.isSome_some, Option.getD_some, true_and]
    refine ⟨hr, hvr, fun k hk ↦ ?_⟩
    obtain ⟨σ, hσ, hσeq⟩ := (hcT_iff k.unpair.1).2 ⟨k.unpair.2, hk⟩
    exact (hcS_iff (n, r.translateSentenceCode k.unpair.1)).1 (hσeq ▸ htr σ hσ)
  · rintro ⟨e, hsome, hr, hvr, htr⟩
    obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.1 hsome
    rw [hr_eq, Option.getD_some] at hr hvr htr
    refine ⟨r, hr, hvr, fun σ hσ ↦ ?_⟩
    obtain ⟨s, hs⟩ := (hcT_iff (encodeSentence σ)).1 ⟨σ, hσ, rfl⟩
    have htr' := htr (Nat.pair (encodeSentence σ) s) (by simpa using hs)
    simp only [Nat.unpair_pair] at htr'
    exact (hcS_iff _).2 htr'

end ComplexityBounds

end FirstOrder.Language
