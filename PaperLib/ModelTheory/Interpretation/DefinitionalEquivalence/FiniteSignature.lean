module

public import PaperLib.ModelTheory.Interpretation.DefinitionalEquivalence.Equivalence
public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import TauCeti.ModelTheory.Algebra.Group.Basic

import PaperLib.ModelTheory.Interpretation.DefinitionalEquivalence.EffectiveTranslation
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Computability.Halting
import TauCeti.Computability.RE

/-!
# Definitional Equivalence Over Finite Signatures: Complexity Invariance and Witnesses

This module establishes the invariance of decidability, recursive enumerability of consequences,
RE-axiomatizability, finite axiomatizability, essential undecidability, and hereditary
undecidability under definitional equivalence
(`PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent`) over finite signatures,
together with concrete algebraic, negative-separation, and sharpness witnesses:

1. **Invariance over finite signatures (`FiniteSignatureInvariance`)**:
   - `AreDefinitionallyEquivalent.isDecidable_iff` and `.isUndecidable_iff`
   - `AreDefinitionallyEquivalent.rePred_consequenceCodes_iff`
   - `Theory.IsREAxiomatizable`, `isREAxiomatizable_iff_rePred_consequenceCodes`,
     `AreDefinitionallyEquivalent.isREAxiomatizable_iff`, and
     `AreDefinitionallyEquivalent.isDecidable_of_isComplete_of_isREAxiomatizable`
   - `Theory.IsFinitelyAxiomatizable` and `AreDefinitionallyEquivalent.isFinitelyAxiomatizable_iff`
     (valid in arbitrary signature universes over finite signatures)
   - `AreDefinitionallyEquivalent.isEssentiallyUndecidable_iff`
   - `Theory.HasFiniteEssentiallyUndecidableSubtheory`,
     `AreDefinitionallyEquivalent.hasFiniteEssentiallyUndecidableSubtheory_iff`,
     `AreDefinitionallyEquivalent.isHereditarilyUndecidable_of_finite_essentiallyUndecidable`, and
     `AreDefinitionallyEquivalent.isHereditarilyUndecidable_iff_of_isFinitelyAxiomatizable`
2. **Non-vacuity, separation, and sharpness witnesses (`Witnesses`)**:
   - `mulOnlyLanguage`, `mulGroupTheory`, and `areDefinitionallyEquivalent_mulGroup_group`:
     definitional equivalence between the multiplication-only axiomatization of groups and
     `FirstOrder.Language.Theory.group` over `Language.group` (`{1, ⁻¹ , *}`);
   - `exists_not_areDefinitionallyEquivalent`: non-equivalent theories over `Language.empty`;
   - `exists_areDefinitionallyEquivalent_decidable_undecidable`: infinite-signature sharpness
     counterexample showing decidability is not preserved when finite-signature hypotheses are
     dropped.

## Main definitions

- `PaperLib.FirstOrder.Language.Theory.IsREAxiomatizable`,
  `PaperLib.FirstOrder.Language.Theory.IsFinitelyAxiomatizable`,
  `PaperLib.FirstOrder.Language.Theory.HasFiniteEssentiallyUndecidableSubtheory`
- `PaperLib.FirstOrder.Language.Theory.mulOnlyLanguage`,
  `PaperLib.FirstOrder.Language.Theory.mulOnlySymbol`,
  `PaperLib.FirstOrder.Language.Theory.mulGroupTheory`,
  `PaperLib.FirstOrder.Language.Theory.infNullaryLanguage`

## Main results

- `PaperLib.FirstOrder.Language.Theory.isREAxiomatizable_iff_rePred_consequenceCodes`
- `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.isDecidable_iff`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.isUndecidable_iff`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.rePred_consequenceCodes_iff`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.isREAxiomatizable_iff`,
  `AreDefinitionallyEquivalent.isDecidable_of_isComplete_of_isREAxiomatizable`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.isFinitelyAxiomatizable_iff`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.isEssentiallyUndecidable_iff`,
  `AreDefinitionallyEquivalent.hasFiniteEssentiallyUndecidableSubtheory_iff`,
  `AreDefinitionallyEquivalent.isHereditarilyUndecidable_of_finite_essentiallyUndecidable`,
  `AreDefinitionallyEquivalent.isHereditarilyUndecidable_iff_of_isFinitelyAxiomatizable`
- `PaperLib.FirstOrder.Language.Theory.areDefinitionallyEquivalent_mulGroup_group`,
  `PaperLib.FirstOrder.Language.Theory.exists_not_areDefinitionallyEquivalent`,
  `PaperLib.FirstOrder.Language.Theory.exists_areDefinitionallyEquivalent_decidable_undecidable`

## References

- Alfred Tarski, Andrzej Mostowski, and Raphael M. Robinson (1953), *Undecidable Theories*,
  Studies in Logic and the Foundations of Mathematics, North-Holland, Amsterdam.
- K. L. de Bouvère (1965), *Logical Synonymity*, Indagationes Mathematicae 27, pp. 622--629,
  `doi:10.1016/s1385-7258(65)50063-9`.
- Charles C. Pinter (1978), *Properties Preserved under Definitional Equivalence and
  Interpretations*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 24,
  pp. 481--488, `doi:10.1002/malq.19780243102`.
- Wilfrid Hodges (1993), *Model Theory*, Encyclopedia of Mathematics and its Applications 42,
  Cambridge University Press, `doi:10.1017/cbo9780511551574`.
- Herbert B. Enderton (2001), *A Mathematical Introduction to Logic*, 2nd ed., Academic Press,
  `doi:10.1016/c2009-0-22107-6`.
* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u u₁ u₂ v v₁ v₂ w

open FirstOrder
open FirstOrder.Language
open FirstOrder.Language.BoundedFormula

namespace PaperLib.FirstOrder.Language.Theory

open _root_.FirstOrder.Language.Theory

/-! ### 1. Invariance Under Definitional Equivalence Over Finite Signatures -/

section FiniteSignatureInvariance

private lemma models_mono {L : Language.{u, v}} {T T' : L.Theory} {φ : L.Sentence}
    (h : T ⊨ᵇ φ) (hsub : T ⊆ T') : T' ⊨ᵇ φ :=
  models_sentence_iff.2 fun M ↦ by
    have _ : M ⊨ T := Model.mono M.is_model hsub
    exact h.realize_sentence M

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∧ q a :=
  (hp.bind (hq.comp Computable.fst).to₂).of_eq fun a ↦ Part.ext fun x ↦ by simp

private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {g : α → β} (hp : REPred p) (hg : Computable g) :
    REPred fun a ↦ p (g a) :=
  Partrec.comp hp hg

private lemma rePred_consequenceCodes_of_reduction {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] [Finite (Σ n, L₁.Functions n)]
    [Finite (Σ n, L₁.Relations n)] {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (I : L₂.SyntacticInterpretation L₁)
    (hred : ∀ σ : L₁.Sentence, T₁ ⊨ᵇ σ ↔ T₂ ⊨ᵇ I.translateSentence σ)
    (hre : REPred T₂.consequenceCodes) : REPred T₁.consequenceCodes := by
  obtain ⟨g, hg, hgs⟩ :=
    SyntacticInterpretation.computable_encode_translateSentence_of_finite I
  refine (rePred_and (computablePred_isSentenceCode L₁).to_re
    (rePred_comp hre hg)).of_eq fun c ↦ ?_
  constructor
  · rintro ⟨⟨σ, rfl⟩, ⟨τ, hτ, heq⟩⟩
    rw [hgs σ] at heq
    exact ⟨σ, (hred σ).2 ((encodeSentence_injective heq) ▸ hτ), rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, rfl⟩, ⟨I.translateSentence σ, (hred σ).1 hσ, (hgs σ).symm⟩⟩

/-- A theory `T` over a computable language `L` is *computably (RE) axiomatizable* if it is
semantically equivalent to some computably enumerable theory `T₀`. -/
def IsREAxiomatizable {L : Language.{0, 0}} [ComputableLanguage L] (T : L.Theory) : Prop :=
  ∃ T₀ : L.Theory, T₀.IsRE ∧ ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T₀ ⊨ᵇ σ

/-- Definitional unfolding of `Theory.IsREAxiomatizable`. -/
lemma isREAxiomatizable_def {L : Language.{0, 0}} [ComputableLanguage L] (T : L.Theory) :
    IsREAxiomatizable T =
      (∃ T₀ : L.Theory, T₀.IsRE ∧ ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T₀ ⊨ᵇ σ) := by
  unfold IsREAxiomatizable; rfl

/-- Characterization of `Theory.IsREAxiomatizable`. -/
@[grind =]
lemma isREAxiomatizable_iff {L : Language.{0, 0}} [ComputableLanguage L] (T : L.Theory) :
    IsREAxiomatizable T ↔ ∃ T₀ : L.Theory, T₀.IsRE ∧ ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T₀ ⊨ᵇ σ := by
  unfold IsREAxiomatizable; rfl

/-- A theory `T` is RE-axiomatizable if and only if its consequence-code set `T.consequenceCodes`
is computably enumerable (`REPred`). -/
theorem isREAxiomatizable_iff_rePred_consequenceCodes {L : Language.{0, 0}} [ComputableLanguage L]
    (T : L.Theory) : IsREAxiomatizable T ↔ REPred T.consequenceCodes := by
  constructor
  · rintro ⟨T₀, hre, heqv⟩
    have hcons : T.consequenceCodes = T₀.consequenceCodes :=
      funext fun _ ↦ propext (exists_congr fun σ ↦ and_congr_left fun _ ↦ heqv σ)
    rw [hcons]
    exact isRE_consequenceCodes_of_isRE hre
  · intro hre
    let T₀ : L.Theory := { σ : L.Sentence | T.consequenceCodes (encodeSentence σ) }
    refine ⟨T₀, ?_, fun σ ↦ ?_⟩
    · refine (rePred_and (computablePred_isSentenceCode L).to_re hre).of_eq fun c ↦ ?_
      simp only [theoryCodes_iff, T₀, Set.mem_ofPred_eq, isSentenceCode_iff]
      constructor
      · rintro ⟨⟨σ, rfl⟩, hmod⟩; exact ⟨σ, hmod, rfl⟩
      · rintro ⟨σ, hmod, rfl⟩; exact ⟨⟨σ, rfl⟩, hmod⟩
    · constructor
      · intro hmod
        exact models_sentence_of_mem (by simpa [T₀, consequenceCodes_encodeSentence_iff] using hmod)
      · intro hmod
        rw [models_sentence_iff]
        intro M
        have hM₀ : M ⊨ T₀ := (model_iff T₀).2 fun τ hτ ↦ by
          have hTτ : T ⊨ᵇ τ := (consequenceCodes_encodeSentence_iff T τ).1 hτ
          exact hTτ.realize_sentence M
        exact hmod.realize_sentence M

/-- A first-order theory `T` is *finitely axiomatizable* if there exists a finite theory `F`
with the same semantic consequences as `T`. -/
def IsFinitelyAxiomatizable {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∃ F : L.Theory, F.Finite ∧ ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ F ⊨ᵇ σ

/-- Definitional unfolding of `Theory.IsFinitelyAxiomatizable`. -/
lemma isFinitelyAxiomatizable_def {L : Language.{u, v}} (T : L.Theory) :
    IsFinitelyAxiomatizable T =
      (∃ F : L.Theory, F.Finite ∧ ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ F ⊨ᵇ σ) := by
  unfold IsFinitelyAxiomatizable; rfl

/-- Characterization of `Theory.IsFinitelyAxiomatizable`. -/
@[grind =]
lemma isFinitelyAxiomatizable_iff {L : Language.{u, v}} (T : L.Theory) :
    IsFinitelyAxiomatizable T ↔
      ∃ F : L.Theory, F.Finite ∧ ∀ σ : L.Sentence, T ⊨ᵇ σ ↔ F ⊨ᵇ σ := by
  unfold IsFinitelyAxiomatizable; rfl

/-- Predicate asserting that `T` contains a finite essentially undecidable subtheory `T₀ ⊆ T`. -/
def HasFiniteEssentiallyUndecidableSubtheory {L : Language.{0, 0}} [ComputableLanguage L]
    (T : L.Theory) : Prop :=
  ∃ T₀ : L.Theory, T₀ ⊆ T ∧ T₀.Finite ∧ T₀.IsEssentiallyUndecidable

/-- Definitional unfolding of `Theory.HasFiniteEssentiallyUndecidableSubtheory`. -/
lemma hasFiniteEssentiallyUndecidableSubtheory_def {L : Language.{0, 0}} [ComputableLanguage L]
    (T : L.Theory) :
    HasFiniteEssentiallyUndecidableSubtheory T =
      (∃ T₀ : L.Theory, T₀ ⊆ T ∧ T₀.Finite ∧ T₀.IsEssentiallyUndecidable) := by
  unfold HasFiniteEssentiallyUndecidableSubtheory; rfl

/-- Characterization of `Theory.HasFiniteEssentiallyUndecidableSubtheory`. -/
@[grind =]
lemma hasFiniteEssentiallyUndecidableSubtheory_iff {L : Language.{0, 0}} [ComputableLanguage L]
    (T : L.Theory) :
    HasFiniteEssentiallyUndecidableSubtheory T ↔
      ∃ T₀ : L.Theory, T₀ ⊆ T ∧ T₀.Finite ∧ T₀.IsEssentiallyUndecidable := by
  unfold HasFiniteEssentiallyUndecidableSubtheory; rfl

/-- **Decidability invariance**: definitionally equivalent theories over finite computable
signatures are either both decidable or both undecidable. -/
theorem AreDefinitionallyEquivalent.isDecidable_iff {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    T₁.IsDecidable ↔ T₂.IsDecidable := by
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  constructor
  · intro hdec₁
    obtain ⟨g, hg, hgs⟩ :=
      SyntacticInterpretation.computable_encode_translateSentence_of_finite
        (definitionalInterp h₂ h₁)
    exact isDecidable_of_computable_reduction _ ⟨g, hg, hgs⟩
      (fun τ ↦ by rw [← translatedSentence_def]; exact (models_translatedSentence_iff h₂ h₁ τ).symm)
      hdec₁
  · intro hdec₂
    obtain ⟨g, hg, hgs⟩ :=
      SyntacticInterpretation.computable_encode_translateSentence_of_finite
        (definitionalInterp h₁ h₂)
    exact isDecidable_of_computable_reduction _ ⟨g, hg, hgs⟩
      (fun σ ↦ by rw [← translatedSentence_def]; exact (models_translatedSentence_iff h₁ h₂ σ).symm)
      hdec₂

/-- **Undecidability invariance**: definitionally equivalent theories over finite computable
signatures are simultaneously undecidable. -/
theorem AreDefinitionallyEquivalent.isUndecidable_iff {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    T₁.IsUndecidable ↔ T₂.IsUndecidable :=
  not_congr h.isDecidable_iff

/-- **Recursive enumerability of consequences**: `REPred T₁.consequenceCodes ↔ REPred
T₂.consequenceCodes` for definitionally equivalent theories over finite signatures. -/
theorem AreDefinitionallyEquivalent.rePred_consequenceCodes_iff {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    REPred T₁.consequenceCodes ↔ REPred T₂.consequenceCodes := by
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  exact ⟨fun hre₁ ↦ rePred_consequenceCodes_of_reduction (definitionalInterp h₂ h₁)
      (fun τ ↦ by rw [← translatedSentence_def]; exact (models_translatedSentence_iff h₂ h₁ τ).symm)
      hre₁,
    fun hre₂ ↦ rePred_consequenceCodes_of_reduction (definitionalInterp h₁ h₂)
      (fun σ ↦ by rw [← translatedSentence_def]; exact (models_translatedSentence_iff h₁ h₂ σ).symm)
      hre₂⟩

/-- **RE-axiomatizability invariance** over finite computable signatures. -/
theorem AreDefinitionallyEquivalent.isREAxiomatizable_iff {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    IsREAxiomatizable T₁ ↔ IsREAxiomatizable T₂ := by
  rw [isREAxiomatizable_iff_rePred_consequenceCodes, isREAxiomatizable_iff_rePred_consequenceCodes]
  exact h.rePred_consequenceCodes_iff

/-- **Post's Theorem under definitional equivalence**: if `T₁` is complete and `T₂` is
RE-axiomatizable over finite signatures with `AreDefinitionallyEquivalent T₁ T₂`, then both `T₁`
and `T₂` are decidable. -/
theorem AreDefinitionallyEquivalent.isDecidable_of_isComplete_of_isREAxiomatizable
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂)
    (hcomp₁ : T₁.IsComplete) (hre₂ : IsREAxiomatizable T₂) :
    T₁.IsDecidable ∧ T₂.IsDecidable := by
  obtain ⟨T₁₀, hre₁₀, heqv⟩ := h.isREAxiomatizable_iff.2 hre₂
  have hcomp₁₀ : T₁₀.IsComplete := (isComplete_congr heqv).1 hcomp₁
  have hdec₁ : T₁.IsDecidable :=
    (isDecidable_congr heqv).2 (isDecidable_of_isComplete_of_isRE hcomp₁₀ hre₁₀)
  exact ⟨hdec₁, h.isDecidable_iff.1 hdec₁⟩

private def roundTripBridgeTheory {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (I₁₂ : L₂.SyntacticInterpretation L₁) (I₂₁ : L₁.SyntacticInterpretation L₂) : L₂.Theory :=
  (Set.range fun s : Σ n, L₁.Functions n ↦
      existsUniqueSentence (I₁₂.funFormula s.2)) ∪
    (Set.range fun s : Σ n, L₂.Functions n ↦
      univCloseFinAddOne ((funGraphFormula s.2).iff
        (I₁₂.translateFormula false (I₂₁.funFormula s.2)))) ∪
    (Set.range fun s : Σ n, L₂.Relations n ↦
      univCloseFin ((relDefFormula s.2).iff
        (I₁₂.translateFormula false (I₂₁.relFormula s.2))))

private lemma roundTripBridgeTheory_finite {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₂.Functions n)]
    [Finite (Σ n, L₂.Relations n)]
    (I₁₂ : L₂.SyntacticInterpretation L₁) (I₂₁ : L₁.SyntacticInterpretation L₂) :
    (roundTripBridgeTheory I₁₂ I₂₁).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

private lemma roundTripBridgeTheory_entailed {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L'' : Language.{max u₁ u₂, max v₁ v₂}} {ι₁ : L₁ →ᴸ L''} {ι₂ : L₂ →ᴸ L''}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T'' : L''.Theory}
    (h₁ : IsDefinitionalExtension ι₁ T₁ T'') (h₂ : IsDefinitionalExtension ι₂ T₂ T'') :
    ∀ χ ∈ roundTripBridgeTheory (definitionalInterp h₁ h₂) (definitionalInterp h₂ h₁),
      T₂ ⊨ᵇ χ := by
  rintro χ ((⟨⟨n, f⟩, rfl⟩ | ⟨⟨n, g⟩, rfl⟩) | ⟨⟨n, S⟩, rfl⟩)
  · exact models_existsUnique_funFormula h₁ h₂ f
  · rw [models_sentence_iff]
    intro M''
    rw [realize_univCloseFinAddOne]
    intro x y
    exact (roundTrip_funGraph_models_formula h₁ h₂ g).realize_formula (M := M'')
      (v := Sum.elim x (fun _ ↦ y))
  · rw [models_sentence_iff]
    intro M''
    rw [realize_univCloseFin]
    intro x
    exact (roundTrip_relDef_models_formula h₁ h₂ S).realize_formula (M := M'') (v := x)

private lemma roundTripBridge_model_extension {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (I₁₂ : L₂.SyntacticInterpretation L₁) (I₂₁ : L₁.SyntacticInterpretation L₂)
    (hdom₁₂ : I₁₂.domFormula = ⊤)
    (heq₁₂ : I₁₂.eqFormula = Term.var (Sum.inl 0) =' Term.var (Sum.inl 1))
    (hdom₂₁ : I₂₁.domFormula = ⊤)
    (heq₂₁ : I₂₁.eqFormula = Term.var (Sum.inl 0) =' Term.var (Sum.inl 1))
    (M₂ : Type w) [instM₂ : L₂.Structure M₂]
    (hbridge : M₂ ⊨ roundTripBridgeTheory I₁₂ I₂₁) :
    ∃ S₁ : L₁.Structure M₂,
      @SyntacticInterpretation.Interprets L₂ L₁ I₁₂ M₂ instM₂ M₂ S₁ _root_.id ∧
      @SyntacticInterpretation.Interprets L₁ L₂ I₂₁ M₂ S₁ M₂ instM₂ _root_.id := by
  classical
  have huniq₁₂ : ∀ {n : ℕ} (f : L₁.Functions n),
      ∀ x : Fin n → M₂, ∃! y : M₂,
        (I₁₂.funFormula f).Realize (Sum.elim x (fun _ ↦ y)) default := by
    intro n f
    have hsat : M₂ ⊨ existsUniqueSentence (I₁₂.funFormula f) :=
      hbridge.realize_of_mem _ (Set.subset_union_left <| Set.subset_union_left ⟨⟨n, f⟩, rfl⟩)
    rwa [realize_existsUniqueSentence] at hsat
  let S₁ : L₁.Structure M₂ :=
    { funMap := fun {_n} f x ↦ Classical.choose (huniq₁₂ f x).exists
      RelMap := fun {_n} R x ↦ (I₁₂.relFormula R).Realize x default }
  have hI₁₂ : @SyntacticInterpretation.Interprets L₂ L₁ I₁₂ M₂ instM₂ M₂ S₁ _root_.id := by
    have hds : I₁₂.domSet M₂ = Set.univ := by
      ext a; simp only [SyntacticInterpretation.mem_domSet_iff, hdom₁₂, BoundedFormula.realize_top,
        Set.mem_univ]
    refine ⟨fun b ↦ ⟨b, by simp [hds], rfl⟩, fun {a₁ a₂} _ _ ↦ ?_,
      fun {n} f zs y _ _ ↦ ?_, fun {n} R zs _ ↦ Iff.rfl⟩
    · have h1 : (Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) (1 : Fin 2) : M₂) = a₂ := rfl
      simp [heq₁₂, Term.realize, h1]
    · let hspec := Classical.choose_spec (huniq₁₂ f zs).exists
      change (I₁₂.funFormula f).Realize (Sum.elim zs (fun _ ↦ y)) default ↔
        Classical.choose (huniq₁₂ f zs).exists = y
      exact ⟨fun hy ↦ (huniq₁₂ f zs).unique hspec hy, fun h ↦ h ▸ hspec⟩
  have hI₂₁ : @SyntacticInterpretation.Interprets L₁ L₂ I₂₁ M₂ S₁ M₂ instM₂ _root_.id := by
    let _ := S₁
    have hds₁₂ : I₁₂.domSet M₂ = Set.univ := by
      ext a; simp only [SyntacticInterpretation.mem_domSet_iff, hdom₁₂, BoundedFormula.realize_top,
        Set.mem_univ]
    have hds₂₁ : I₂₁.domSet M₂ = Set.univ := by
      ext a; simp only [SyntacticInterpretation.mem_domSet_iff, hdom₂₁, BoundedFormula.realize_top,
        Set.mem_univ]
    refine ⟨fun b ↦ ⟨b, by simp [hds₂₁], rfl⟩, fun {a₁ a₂} _ _ ↦ ?_,
      fun {n} g zs y _ _ ↦ ?_, fun {n} S zs _ ↦ ?_⟩
    · have h1 : (Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) (1 : Fin 2) : M₂) = a₂ := rfl
      simp [heq₂₁, Term.realize, h1]
    · have hsat : M₂ ⊨ univCloseFinAddOne ((funGraphFormula g).iff
          (I₁₂.translateFormula false (I₂₁.funFormula g))) :=
        hbridge.realize_of_mem _ (Set.subset_union_left <| Set.subset_union_right ⟨⟨n, g⟩, rfl⟩)
      rw [realize_univCloseFinAddOne] at hsat
      have hfg := hsat zs y
      rw [Formula.realize_iff, realize_funGraphFormula] at hfg
      have htr := I₁₂.realize_translateFormula_iff hI₁₂ (I₂₁.funFormula g) false
        (v := Sum.elim zs (fun _ ↦ y)) (fun _ ↦ by simp [hds₁₂])
        (xs := default) (fun i ↦ i.elim0)
      rw [Function.id_comp] at htr
      exact htr.symm.trans hfg.symm
    · have hsat : M₂ ⊨ univCloseFin ((relDefFormula S).iff
          (I₁₂.translateFormula false (I₂₁.relFormula S))) :=
        hbridge.realize_of_mem _ (Set.subset_union_right ⟨⟨n, S⟩, rfl⟩)
      rw [realize_univCloseFin] at hsat
      have hrS := hsat zs
      rw [Formula.realize_iff, realize_relDefFormula] at hrS
      have htr := I₁₂.realize_translateFormula_iff hI₁₂ (I₂₁.relFormula S) false
        (v := zs) (fun _ ↦ by simp [hds₁₂]) (xs := default) (fun i ↦ i.elim0)
      rw [Function.id_comp] at htr
      exact htr.symm.trans hrS.symm
  exact ⟨S₁, hI₁₂, hI₂₁⟩

private lemma finite_axiomatizable_forward {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [Finite (Σ n, L₁.Functions n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    IsFinitelyAxiomatizable T₁ → IsFinitelyAxiomatizable T₂ := by
  rintro ⟨F₁, hF₁fin, heqv⟩
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  let I₁₂ := definitionalInterp h₁ h₂
  let I₂₁ := definitionalInterp h₂ h₁
  let F₂ : L₂.Theory := (I₁₂.translateSentence '' F₁) ∪ roundTripBridgeTheory I₁₂ I₂₁
  refine ⟨F₂, (hF₁fin.image _).union (roundTripBridgeTheory_finite I₁₂ I₂₁), fun τ ↦ ⟨?_, ?_⟩⟩
  · intro hτ
    rw [models_sentence_iff]
    intro M₂
    have hM₂F₂ : M₂ ⊨ F₂ := M₂.is_model
    obtain ⟨S₁, hI₁₂, hI₂₁⟩ := roundTripBridge_model_extension I₁₂ I₂₁
      (definitionalInterp_domFormula h₁ h₂) (definitionalInterp_eqFormula h₁ h₂)
      (definitionalInterp_domFormula h₂ h₁) (definitionalInterp_eqFormula h₂ h₁) M₂
      (Model.mono hM₂F₂ Set.subset_union_right)
    let _ := S₁
    have hSF₁ : M₂ ⊨ F₁ := (model_iff F₁).2 fun σ hσ ↦
      (I₁₂.realize_translateSentence_iff hI₁₂ σ).1
        (hM₂F₂.realize_of_mem _ (Set.subset_union_left ⟨σ, hσ, rfl⟩))
    have hST₁ : M₂ ⊨ T₁ := (model_iff T₁).2 fun σ hσ ↦
      ((heqv σ).1 (models_sentence_of_mem hσ)).realize_sentence M₂
    have hMT₂ : @Theory.Model L₂ M₂ _ T₂ := (model_iff T₂).2 fun τ' hτ' ↦
      (I₂₁.realize_translateSentence_iff hI₂₁ τ').1
        (by
          have hmod := (models_translatedSentence_iff h₂ h₁ τ').2 (models_sentence_of_mem hτ')
          rw [translatedSentence_def] at hmod
          exact hmod.realize_sentence M₂)
    exact hτ.realize_sentence M₂
  · intro hτ
    rw [models_sentence_iff]
    intro M₂
    have hMF₁ : M₂ ⊨ I₁₂.translateSentence '' F₁ := by
      rw [model_iff]
      rintro _ ⟨σ, hσ, rfl⟩
      have hmod := (models_translatedSentence_iff h₁ h₂ σ).2
        ((heqv σ).2 (models_sentence_of_mem hσ))
      rw [translatedSentence_def] at hmod
      exact hmod.realize_sentence M₂
    have hMbridge : M₂ ⊨ roundTripBridgeTheory I₁₂ I₂₁ := (model_iff _).2 fun χ hχ ↦
      (roundTripBridgeTheory_entailed h₁ h₂ χ hχ).realize_sentence M₂
    have hMF₂ : M₂ ⊨ F₂ := Model.union hMF₁ hMbridge
    exact hτ.realize_sentence M₂

/-- **Finite axiomatizability invariance**: definitionally equivalent theories over finite
signatures (in arbitrary universes) are simultaneously finitely axiomatizable. -/
theorem AreDefinitionallyEquivalent.isFinitelyAxiomatizable_iff
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    IsFinitelyAxiomatizable T₁ ↔ IsFinitelyAxiomatizable T₂ :=
  ⟨finite_axiomatizable_forward h, finite_axiomatizable_forward h.symm⟩

private lemma essentiallyUndecidable_forward {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    T₁.IsEssentiallyUndecidable → T₂.IsEssentiallyUndecidable := by
  intro hess₁
  have hsat₂ : T₂.IsSatisfiable := h.isSatisfiable_iff.1 hess₁.1
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  let I₁₂ := definitionalInterp h₁ h₂
  let I₂₁ := definitionalInterp h₂ h₁
  refine ⟨hsat₂, fun T₂' hsub₂ hsat₂' hdec₂' ↦ ?_⟩
  let T₁' : L₁.Theory := T₁ ∪ (I₂₁.translateSentence '' T₂')
  have hsat₁' : T₁'.IsSatisfiable := by
    obtain ⟨M₂⟩ := hsat₂'
    have hMT₂ : M₂ ⊨ T₂ := Model.mono M₂.is_model hsub₂
    let _ : L₁.Structure M₂ := translatedStructure h₁ h₂ M₂
    have hMT₁ : M₂ ⊨ T₁ := translatedStructure_models h₁ h₂ M₂
    have hI₂₁ := definitionalInterp_interprets_rev h₂ h₁ M₂
    have himg : M₂ ⊨ I₂₁.translateSentence '' T₂' := by
      rw [model_iff]; rintro _ ⟨τ, hτ, rfl⟩
      exact (I₂₁.realize_translateSentence_iff hI₂₁ τ).2 (M₂.is_model.realize_of_mem τ hτ)
    have hMT₁' : M₂ ⊨ T₁' := Model.union hMT₁ himg
    exact Model.isSatisfiable M₂
  have hred : ∀ σ : L₁.Sentence, T₁' ⊨ᵇ σ ↔ T₂' ⊨ᵇ I₁₂.translateSentence σ := by
    intro σ
    rw [models_sentence_iff, models_sentence_iff]
    constructor
    · intro hmod M₂
      have hMT₂ : M₂ ⊨ T₂ := Model.mono M₂.is_model hsub₂
      let S₁ : L₁.Structure M₂ := translatedStructure h₁ h₂ M₂
      have hMT₁ : @Theory.Model L₁ M₂ S₁ T₁ := translatedStructure_models h₁ h₂ M₂
      have hI₁₂ := definitionalInterp_interprets h₁ h₂ M₂
      have hI₂₁ := definitionalInterp_interprets_rev h₂ h₁ M₂
      let _ := S₁
      have himg : M₂ ⊨ I₂₁.translateSentence '' T₂' := by
        rw [model_iff]; rintro _ ⟨τ, hτ, rfl⟩
        exact (I₂₁.realize_translateSentence_iff hI₂₁ τ).2 (M₂.is_model.realize_of_mem τ hτ)
      have hMT₁' : M₂ ⊨ T₁' := Model.union hMT₁ himg
      exact (I₁₂.realize_translateSentence_iff hI₁₂ σ).2 (hmod (ModelType.of T₁' M₂))
    · intro hmod M₁
      have hMT₁ : M₁ ⊨ T₁ := Model.mono M₁.is_model Set.subset_union_left
      let S₂ : L₂.Structure M₁ := translatedStructure h₂ h₁ M₁
      have _ : @Theory.Model L₂ M₁ S₂ T₂ := translatedStructure_models h₂ h₁ M₁
      have hI₂₁ := definitionalInterp_interprets h₂ h₁ M₁
      have hI₁₂ := definitionalInterp_interprets_rev h₁ h₂ M₁
      have hMT₂' : @Theory.Model L₂ M₁ S₂ T₂' := by
        let _ := S₂
        rw [model_iff]
        intro τ hτ
        exact (I₂₁.realize_translateSentence_iff hI₂₁ τ).1
          (M₁.is_model.realize_of_mem _ (Set.subset_union_right ⟨τ, hτ, rfl⟩))
      exact (I₁₂.realize_translateSentence_iff hI₁₂ σ).1 (hmod (ModelType.of T₂' M₁))
  obtain ⟨g, hg, hgs⟩ :=
    SyntacticInterpretation.computable_encode_translateSentence_of_finite I₁₂
  exact hess₁.2 T₁' Set.subset_union_left hsat₁'
    (isDecidable_of_computable_reduction _ ⟨g, hg, hgs⟩ hred hdec₂')

/-- **Essential undecidability invariance** under definitional equivalence over finite computable
signatures. -/
theorem AreDefinitionallyEquivalent.isEssentiallyUndecidable_iff {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    T₁.IsEssentiallyUndecidable ↔ T₂.IsEssentiallyUndecidable :=
  ⟨essentiallyUndecidable_forward h, essentiallyUndecidable_forward h.symm⟩

private lemma compact_entailed_subtheory {L : Language.{u, v}} {T B : L.Theory}
    (hBfin : B.Finite) (hBent : ∀ χ ∈ B, T ⊨ᵇ χ) :
    ∃ G : L.Theory, G ⊆ T ∧ G.Finite ∧ ∀ χ ∈ B, G ⊨ᵇ χ := by
  classical
  have hsub : ∀ χ : L.Sentence, χ ∈ B →
      ∃ s : Finset L.Sentence, (s : L.Theory) ⊆ T ∧ (s : L.Theory) ⊨ᵇ χ := by
    intro χ hχ
    have hprov : T.Provable χ := (provable_iff_models T χ).2 (hBent χ hχ)
    obtain ⟨s, hs, hsp⟩ := exists_finset_provable hprov
    exact ⟨s, hs, (provable_iff_models (s : L.Theory) χ).1 hsp⟩
  choose s_of hs_sub hs_mod using fun (χ : {x // x ∈ B}) ↦ hsub χ.val χ.property
  let G : L.Theory := ⋃ χ : {x // x ∈ B}, (s_of χ : L.Theory)
  have _ : Finite {x // x ∈ B} := hBfin.to_subtype
  refine ⟨G, ?_, Set.finite_iUnion fun χ ↦ Finset.finite_toSet _, fun χ hχ ↦ ?_⟩
  · rintro ψ hψ
    simp only [G, Set.mem_iUnion] at hψ
    obtain ⟨⟨χ, hχ⟩, hψs⟩ := hψ
    exact hs_sub ⟨χ, hχ⟩ hψs
  · exact models_mono (hs_mod ⟨χ, hχ⟩)
      (Set.subset_iUnion (fun x : {x // x ∈ B} ↦ (s_of x : L.Theory)) ⟨χ, hχ⟩)

private lemma hasFiniteEssentiallyUndecidableSubtheory_forward {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂)
    (hsat₁ : T₁.IsSatisfiable) :
    HasFiniteEssentiallyUndecidableSubtheory T₁ →
      HasFiniteEssentiallyUndecidableSubtheory T₂ := by
  have hsat₂ : T₂.IsSatisfiable := h.isSatisfiable_iff.1 hsat₁
  rintro ⟨F₁, hsub₁, hfin₁, hess₁⟩
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  let I₁₂ := definitionalInterp h₁ h₂
  let I₂₁ := definitionalInterp h₂ h₁
  obtain ⟨H₁₀, hH₁₀_sub, hH₁₀_fin, hH₁₀_ent⟩ := compact_entailed_subtheory
    (roundTripBridgeTheory_finite I₂₁ I₁₂) (roundTripBridgeTheory_entailed h₂ h₁)
  let H₁ : L₁.Theory := F₁ ∪ H₁₀
  have hH₁_sub : H₁ ⊆ T₁ := Set.union_subset hsub₁ hH₁₀_sub
  have hH₁_fin : H₁.Finite := hfin₁.union hH₁₀_fin
  have hH₁_ent : ∀ χ ∈ roundTripBridgeTheory I₂₁ I₁₂, H₁ ⊨ᵇ χ :=
    fun χ hχ ↦ models_mono (hH₁₀_ent χ hχ) Set.subset_union_right
  let F₂ : L₂.Theory := (I₁₂.translateSentence '' H₁) ∪ roundTripBridgeTheory I₁₂ I₂₁
  have hF₂_fin : F₂.Finite := (hH₁_fin.image _).union (roundTripBridgeTheory_finite I₁₂ I₂₁)
  have hF₂_ent : ∀ χ ∈ F₂, T₂ ⊨ᵇ χ := by
    rintro χ (⟨σ, hσ, rfl⟩ | hχ)
    · rw [← translatedSentence_def]
      exact (models_translatedSentence_iff h₁ h₂ σ).2 (models_sentence_of_mem (hH₁_sub hσ))
    · exact roundTripBridgeTheory_entailed h₁ h₂ χ hχ
  obtain ⟨G₂, hG₂_sub, hG₂_fin, hG₂_ent⟩ := compact_entailed_subtheory hF₂_fin hF₂_ent
  have hsat_G₂ : G₂.IsSatisfiable := hsat₂.mono hG₂_sub
  refine ⟨G₂, hG₂_sub, hG₂_fin, hsat_G₂, fun T₂' hsub₂' hsat₂' hdec₂' ↦ ?_⟩
  let T₁' : L₁.Theory := H₁ ∪ (I₂₁.translateSentence '' T₂')
  have hsat₁' : T₁'.IsSatisfiable := by
    obtain ⟨M₂⟩ := hsat₂'
    have hMF₂ : M₂ ⊨ F₂ := (model_iff F₂).2 fun χ hχ ↦
      (models_mono (hG₂_ent χ hχ) hsub₂').realize_sentence M₂
    obtain ⟨S₁', hI₁₂', hI₂₁'⟩ := roundTripBridge_model_extension I₁₂ I₂₁
      (definitionalInterp_domFormula h₁ h₂) (definitionalInterp_eqFormula h₁ h₂)
      (definitionalInterp_domFormula h₂ h₁) (definitionalInterp_eqFormula h₂ h₁) M₂
      (Model.mono hMF₂ Set.subset_union_right)
    let _ := S₁'
    have hSH₁ : M₂ ⊨ H₁ := (model_iff H₁).2 fun σ hσ ↦
      (I₁₂.realize_translateSentence_iff hI₁₂' σ).1
        (hMF₂.realize_of_mem _ (Set.subset_union_left ⟨σ, hσ, rfl⟩))
    have hST₂' : M₂ ⊨ I₂₁.translateSentence '' T₂' := by
      rw [model_iff]; rintro _ ⟨τ, hτ, rfl⟩
      exact (I₂₁.realize_translateSentence_iff hI₂₁' τ).2 (M₂.is_model.realize_of_mem τ hτ)
    have hST₁' : M₂ ⊨ T₁' := Model.union hSH₁ hST₂'
    exact Model.isSatisfiable M₂
  have hred : ∀ σ : L₁.Sentence, T₁' ⊨ᵇ σ ↔ T₂' ⊨ᵇ I₁₂.translateSentence σ := by
    intro σ
    rw [models_sentence_iff, models_sentence_iff]
    constructor
    · intro hmod M₂
      have hMF₂ : M₂ ⊨ F₂ := (model_iff F₂).2 fun χ hχ ↦
        (models_mono (hG₂_ent χ hχ) hsub₂').realize_sentence M₂
      obtain ⟨S₁, hI₁₂, hI₂₁⟩ := roundTripBridge_model_extension I₁₂ I₂₁
        (definitionalInterp_domFormula h₁ h₂) (definitionalInterp_eqFormula h₁ h₂)
        (definitionalInterp_domFormula h₂ h₁) (definitionalInterp_eqFormula h₂ h₁) M₂
        (Model.mono hMF₂ Set.subset_union_right)
      let _ := S₁
      have hSH₁ : M₂ ⊨ H₁ := (model_iff H₁).2 fun σ' hσ' ↦
        (I₁₂.realize_translateSentence_iff hI₁₂ σ').1
          (hMF₂.realize_of_mem _ (Set.subset_union_left ⟨σ', hσ', rfl⟩))
      have hST₂' : M₂ ⊨ I₂₁.translateSentence '' T₂' := by
        rw [model_iff]; rintro _ ⟨τ, hτ, rfl⟩
        exact (I₂₁.realize_translateSentence_iff hI₂₁ τ).2 (M₂.is_model.realize_of_mem τ hτ)
      have hST₁' : M₂ ⊨ T₁' := Model.union hSH₁ hST₂'
      exact (I₁₂.realize_translateSentence_iff hI₁₂ σ).2 (hmod (ModelType.of T₁' M₂))
    · intro hmod M₁
      have hMH₁ : M₁ ⊨ H₁ := Model.mono M₁.is_model Set.subset_union_left
      have hMbridge : M₁ ⊨ roundTripBridgeTheory I₂₁ I₁₂ := (model_iff _).2 fun χ hχ ↦
        (hH₁_ent χ hχ).realize_sentence (ModelType.of H₁ M₁)
      obtain ⟨S₂, hI₂₁, hI₁₂⟩ := roundTripBridge_model_extension I₂₁ I₁₂
        (definitionalInterp_domFormula h₂ h₁) (definitionalInterp_eqFormula h₂ h₁)
        (definitionalInterp_domFormula h₁ h₂) (definitionalInterp_eqFormula h₁ h₂) M₁
        hMbridge
      let _ := S₂
      have hST₂' : M₁ ⊨ T₂' := (model_iff T₂').2 fun τ hτ ↦
        (I₂₁.realize_translateSentence_iff hI₂₁ τ).1
          (M₁.is_model.realize_of_mem _ (Set.subset_union_right ⟨τ, hτ, rfl⟩))
      exact (I₁₂.realize_translateSentence_iff hI₁₂ σ).1 (hmod (ModelType.of T₂' M₁))
  obtain ⟨g, hg, hgs⟩ :=
    SyntacticInterpretation.computable_encode_translateSentence_of_finite I₁₂
  exact hess₁.2 T₁' (Set.subset_union_left.trans Set.subset_union_left) hsat₁'
    (isDecidable_of_computable_reduction _ ⟨g, hg, hgs⟩ hred hdec₂')

/-- **Existence of a finite essentially undecidable subtheory**: for satisfiable theories over
finite computable signatures, containing a finite essentially undecidable subtheory is invariant
under definitional equivalence. -/
theorem AreDefinitionallyEquivalent.hasFiniteEssentiallyUndecidableSubtheory_iff
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂)
    (hsat : T₁.IsSatisfiable) :
    HasFiniteEssentiallyUndecidableSubtheory T₁ ↔
      HasFiniteEssentiallyUndecidableSubtheory T₂ :=
  ⟨hasFiniteEssentiallyUndecidableSubtheory_forward h hsat,
    hasFiniteEssentiallyUndecidableSubtheory_forward h.symm (h.isSatisfiable_iff.1 hsat)⟩

/-- **Hereditary undecidability transfer from finite essentially undecidable subtheories**:
if a satisfiable theory `T₁` contains a finite essentially undecidable subtheory and
`AreDefinitionallyEquivalent T₁ T₂` over finite signatures, then `T₂` is hereditarily undecidable.
-/
theorem AreDefinitionallyEquivalent.isHereditarilyUndecidable_of_finite_essentiallyUndecidable
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂)
    (hsat : T₁.IsSatisfiable) (hsub : HasFiniteEssentiallyUndecidableSubtheory T₁) :
    T₂.IsHereditarilyUndecidable := by
  obtain ⟨G₂, hG₂sub, hG₂fin, hG₂ess⟩ :=
    (h.hasFiniteEssentiallyUndecidableSubtheory_iff hsat).1 hsub
  exact Theory.isHereditarilyUndecidable_of_finite_essentiallyUndecidable
    (h.isSatisfiable_iff.1 hsat) hG₂sub hG₂fin hG₂ess

/-- **Hereditary undecidability invariance for finitely axiomatizable theories** over finite
computable signatures. -/
theorem AreDefinitionallyEquivalent.isHereditarilyUndecidable_iff_of_isFinitelyAxiomatizable
    {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    [Finite (Σ n, L₂.Functions n)] [Finite (Σ n, L₂.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂)
    (hfin₁ : IsFinitelyAxiomatizable T₁) :
    T₁.IsHereditarilyUndecidable ↔ T₂.IsHereditarilyUndecidable := by
  obtain ⟨F₁, hF₁fin, heqv₁⟩ := hfin₁
  obtain ⟨F₂, hF₂fin, heqv₂⟩ := h.isFinitelyAxiomatizable_iff.1 ⟨F₁, hF₁fin, heqv₁⟩
  exact ⟨fun hh ↦ isHereditarilyUndecidable_of_finite_axiomatization hF₂fin heqv₂
      (h.isUndecidable_iff.1 hh.isUndecidable),
    fun hh ↦ isHereditarilyUndecidable_of_finite_axiomatization hF₁fin heqv₁
      (h.isUndecidable_iff.2 hh.isUndecidable)⟩

end FiniteSignatureInvariance

end PaperLib.FirstOrder.Language.Theory

/-! ### 2. Non-Vacuity, Separation, and Infinite-Signature Sharpness Witnesses -/

section Witnesses

namespace PaperLib.FirstOrder.Language.Theory

open _root_.FirstOrder.Language.Theory
open TauCeti

/-- The signature with a single binary multiplication symbol (`PUnit` at arity `2`). -/
@[expose] def mulOnlyLanguage : Language.{0, 0} where
  Functions
    | 2 => PUnit
    | _ => Empty
  Relations _ := Empty

/-- The single binary multiplication function symbol of `mulOnlyLanguage`. -/
abbrev mulOnlySymbol : mulOnlyLanguage.Functions 2 := PUnit.unit

instance instFiniteSigmaFunctionsMulOnly : Finite (Σ n, mulOnlyLanguage.Functions n) := by
  have e : (Σ n, mulOnlyLanguage.Functions n) ≃ PUnit :=
    { toFun := fun ⟨n, f⟩ ↦ match n with | 2 => f | 0 => f.elim | 1 => f.elim | _ + 3 => f.elim
      invFun := fun u ↦ ⟨2, u⟩
      left_inv := fun ⟨n, f⟩ ↦ by
        rcases n with _ | _ | _ | _ <;> [exact f.elim; exact f.elim; rfl; exact f.elim]
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv PUnit e.symm

instance instFiniteSigmaRelationsMulOnly : Finite (Σ n, mulOnlyLanguage.Relations n) :=
  Finite.of_equiv Empty
    ⟨Empty.elim, fun ⟨_, r⟩ ↦ r.elim, fun x ↦ x.elim, fun ⟨_, r⟩ ↦ r.elim⟩

local infixl:70 " ⋆ " => Functions.apply₂ (L := mulOnlyLanguage) mulOnlySymbol

/-- Multiplication-only first-order axiomatization of groups over `mulOnlyLanguage`: associativity
and existence of a left identity admitting left inverses. -/
def mulGroupTheory : mulOnlyLanguage.Theory :=
  { ∀' ∀' ∀' (((&0 ⋆ &1) ⋆ &2) =' (&0 ⋆ (&1 ⋆ &2))),
    ∃' ((∀' ((&0 ⋆ &1) =' &1)) ⊓ (∀' ∃' ((&2 ⋆ &1) =' &0))) }

private def mulToGroupLHom : mulOnlyLanguage →ᴸ Language.group where
  onFunction {n} := match n with
    | 2 => fun _ ↦ TauCeti.Group.mulFunc
    | 0 => fun f ↦ f.elim
    | 1 => fun f ↦ f.elim
    | _ + 3 => fun f ↦ f.elim
  onRelation {_} r := r.elim

private lemma mulToGroupLHom_injective : mulToGroupLHom.Injective := by
  refine ⟨fun {n} ↦ ?_, fun {n} r ↦ r.elim⟩
  rcases n with _ | _ | _ | _ <;> intro a b _
  · exact a.elim
  · exact a.elim
  · rfl
  · exact a.elim

private def mulGroupFullTheory : Language.group.Theory :=
  Theory.group ∪ mulToGroupLHom.onTheory mulGroupTheory

private lemma mulToGroupLHom_on_mul {α : Type*} (t s : mulOnlyLanguage.Term α) :
    mulToGroupLHom.onTerm (t ⋆ s) =
      (mulToGroupLHom.onTerm t * mulToGroupLHom.onTerm s : Language.group.Term α) := by
  simp only [Functions.apply₂, LHom.onTerm]
  change Term.func TauCeti.Group.mulFunc _ = Term.func TauCeti.Group.mulFunc _
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_mulOnly {α : Type*} {M : Type w} [S : mulOnlyLanguage.Structure M]
    (t s : mulOnlyLanguage.Term α) (v : α → M) :
    @Term.realize mulOnlyLanguage M S _ v (t ⋆ s) =
      @Structure.funMap mulOnlyLanguage M S 2 mulOnlySymbol ![t.realize v, s.realize v] := by
  simp only [Functions.apply₂, Term.realize]
  congr 1; ext i; fin_cases i <;> rfl

private lemma groupTheory_laws {M : Type w} [Language.group.Structure M]
    (hM : M ⊨ Theory.group) :
    (∀ a b c : M, Structure.funMap TauCeti.Group.mulFunc
        ![Structure.funMap TauCeti.Group.mulFunc ![a, b], c] =
      Structure.funMap TauCeti.Group.mulFunc
        ![a, Structure.funMap TauCeti.Group.mulFunc ![b, c] ]) ∧
    (∀ a : M, Structure.funMap TauCeti.Group.mulFunc
        ![Structure.funMap TauCeti.Group.oneFunc ![], a] = a) ∧
    (∀ a : M, Structure.funMap TauCeti.Group.mulFunc
        ![Structure.funMap TauCeti.Group.invFunc ![a], a] =
      Structure.funMap TauCeti.Group.oneFunc ![]) := by
  let : _root_.Group M := TauCeti.Group.groupOfModel M
  simp only [← TauCeti.Group.groupOfModel_one M, ← TauCeti.Group.groupOfModel_inv M,
    ← TauCeti.Group.groupOfModel_mul M]
  exact ⟨mul_assoc, one_mul, inv_mul_cancel⟩

private lemma lhom_realize_onSentence {L L' : Language.{u, v}} {M : Type w}
    (S₁ : L.Structure M) (S₂ : L'.Structure M) (φ : L →ᴸ L')
    (hexp : @LHom.IsExpansionOn L L' φ M S₁ S₂) (σ : L.Sentence) :
    @Sentence.Realize L' M S₂ (φ.onSentence σ) ↔ @Sentence.Realize L M S₁ σ := by
  let _ := S₁; let _ := S₂; let _ := hexp
  exact LHom.realize_onSentence M φ σ

private lemma lhom_realize_onFormula {L L' : Language.{u, v}} {M : Type w} {α : Type*}
    (S₁ : L.Structure M) (S₂ : L'.Structure M) (φ : L →ᴸ L')
    (hexp : @LHom.IsExpansionOn L L' φ M S₁ S₂) (ψ : L.Formula α) (v : α → M) :
    @Formula.Realize L' M S₂ α (φ.onFormula ψ) v ↔ @Formula.Realize L M S₁ α ψ v := by
  let _ := S₁; let _ := S₂; let _ := hexp
  exact LHom.realize_onFormula φ ψ

private lemma group_models_mulGroupFullTheory {M : Type w} [Language.group.Structure M]
    (hM : M ⊨ Theory.group) : M ⊨ mulGroupFullTheory := by
  refine Model.union hM ?_
  rw [model_iff]
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨hAssoc, hOne, hInv⟩ := groupTheory_laws hM
  let Sred : mulOnlyLanguage.Structure M := mulToGroupLHom.reduct M
  have hexp := @LHom.isExpansionOn_reduct mulOnlyLanguage Language.group mulToGroupLHom M _
  rw [@lhom_realize_onSentence mulOnlyLanguage Language.group M Sred _ mulToGroupLHom hexp σ]
  have hmul : ∀ a b : M, @Structure.funMap mulOnlyLanguage M Sred 2 mulOnlySymbol ![a, b] =
      Structure.funMap (L := Language.group) TauCeti.Group.mulFunc ![a, b] := fun _ _ ↦ rfl
  rcases hσ with rfl | rfl
  · simpa [Sentence.Realize, Formula.Realize, @realize_mulOnly _ M Sred, Fin.snoc, hmul] using
      hAssoc
  · simpa [Sentence.Realize, Formula.Realize, @realize_mulOnly _ M Sred, Fin.snoc, hmul] using
      ⟨Structure.funMap (L := Language.group) TauCeti.Group.oneFunc ![], hOne,
        fun x ↦ ⟨Structure.funMap (L := Language.group) TauCeti.Group.invFunc ![x], hInv x⟩⟩

private lemma id_onSentence_eq' {L : Language.{u, v}} (σ : L.Sentence) :
    (LHom.id L).onSentence σ = σ :=
  congrFun (LHom.id_onBoundedFormula (L := L)) σ

private lemma group_one_iff {M : Type w} [_root_.Group M] (y : M) :
    (1 : M) = y ↔ y * y = y :=
  ⟨by rintro rfl; exact one_mul 1,
   fun hy ↦ (mul_left_cancel (hy.trans (mul_one y).symm)).symm⟩

private lemma group_inv_iff {M : Type w} [_root_.Group M] (x y : M) :
    x⁻¹ = y ↔ (y * x) * (y * x) = y * x :=
  ⟨by rintro rfl; simp,
   fun hy ↦ (eq_inv_of_mul_eq_one_left (mul_left_cancel (hy.trans (mul_one _).symm))).symm⟩

/-- The multiplication-only axiomatization of groups (`mulGroupTheory`) is definitionally
equivalent to `FirstOrder.Language.Theory.group` in `Language.group` (`{1, ⁻¹ , *}`). -/
theorem areDefinitionallyEquivalent_mulGroup_group :
    AreDefinitionallyEquivalent mulGroupTheory Theory.group := by
  let h₁ : IsDefinitionalExtension mulToGroupLHom mulGroupTheory mulGroupFullTheory := by
    refine ⟨mulToGroupLHom_injective, Set.subset_union_right, fun σ ↦ ?_,
      fun {n} f ↦ ?_, fun r ↦ r.elim⟩
    · constructor
      · intro hmod
        rw [models_sentence_iff]
        intro M
        let S₀ : mulOnlyLanguage.Structure M := inferInstance
        have hAssoc : M ⊨ ∀' ∀' ∀' (((&0 ⋆ &1) ⋆ &2) =' (&0 ⋆ (&1 ⋆ &2))) :=
          M.is_model.realize_of_mem _ (Set.mem_insert _ _)
        have hEx : M ⊨ ∃' ((∀' ((&0 ⋆ &1) =' &1)) ⊓ (∀' ∃' ((&2 ⋆ &1) =' &0))) :=
          M.is_model.realize_of_mem _ (Set.mem_insert_of_mem _ rfl)
        have hAssoc' : ∀ a b c : M,
            @Structure.funMap mulOnlyLanguage M S₀ 2 mulOnlySymbol
              ![@Structure.funMap mulOnlyLanguage M S₀ 2 mulOnlySymbol ![a, b], c] =
            @Structure.funMap mulOnlyLanguage M S₀ 2 mulOnlySymbol
              ![a, @Structure.funMap mulOnlyLanguage M S₀ 2 mulOnlySymbol ![b, c] ] := by
          simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using hAssoc
        have hEx' : ∃ e : M,
            (∀ a : M, @Structure.funMap mulOnlyLanguage M S₀ 2 mulOnlySymbol ![e, a] = a) ∧
            (∀ a : M, ∃ b : M,
              @Structure.funMap mulOnlyLanguage M S₀ 2 mulOnlySymbol ![b, a] = e) := by
          simpa [Sentence.Realize, Formula.Realize, Fin.snoc] using hEx
        obtain ⟨e, he, hinv⟩ := hEx'
        let mulM : Mul M :=
          ⟨fun a b ↦ @Structure.funMap mulOnlyLanguage M S₀ 2 mulOnlySymbol ![a, b]⟩
        let oneM : One M := ⟨e⟩
        let invM : Inv M := ⟨fun x ↦ Classical.choose (hinv x)⟩
        let grpM : _root_.Group M := @_root_.Group.ofLeftAxioms M mulM invM oneM
          hAssoc' he (fun a ↦ Classical.choose_spec (hinv a))
        let Sgrp : Language.group.Structure M := @TauCeti.Group.structureOfGroup M oneM invM mulM
        have hMG : @Theory.Model Language.group M Sgrp Theory.group :=
          @TauCeti.Group.model_group M grpM
        have hMfull : @Theory.Model Language.group M Sgrp mulGroupFullTheory :=
          @group_models_mulGroupFullTheory M Sgrp hMG
        have hred : @LHom.reduct _ _ mulToGroupLHom M Sgrp = S₀ := by
          apply Language.Structure.ext
          · funext n f xs
            rcases n with _ | _ | _ | _
            · exact f.elim
            · exact f.elim
            · have hxs : xs = ![xs 0, xs 1] := by ext i; fin_cases i <;> rfl
              rw [hxs]
              exact @TauCeti.Group.funMap_mul M oneM invM mulM ![xs 0, xs 1]
            · exact f.elim
          · funext n r; exact r.elim
        have hsent : @Sentence.Realize Language.group M Sgrp (mulToGroupLHom.onSentence σ) :=
          @ModelsBoundedFormula.realize_sentence Language.group mulGroupFullTheory
            (mulToGroupLHom.onSentence σ) hmod M Sgrp hMfull inferInstance
        have hexp := @LHom.isExpansionOn_reduct mulOnlyLanguage Language.group mulToGroupLHom M Sgrp
        have hsent' : @Sentence.Realize mulOnlyLanguage M
            (@LHom.reduct _ _ mulToGroupLHom M Sgrp) σ :=
          (@lhom_realize_onSentence mulOnlyLanguage Language.group M
            (@LHom.reduct _ _ mulToGroupLHom M Sgrp) Sgrp mulToGroupLHom hexp σ).1 hsent
        exact (congrArg (fun S : mulOnlyLanguage.Structure M ↦
          @Sentence.Realize mulOnlyLanguage M S σ) hred).mp hsent'
      · intro hmod
        rw [models_sentence_iff]
        intro M
        let Sred : mulOnlyLanguage.Structure M := mulToGroupLHom.reduct M
        have hexp := @LHom.isExpansionOn_reduct mulOnlyLanguage Language.group mulToGroupLHom M _
        have hM₁ : @Theory.Model mulOnlyLanguage M Sred mulGroupTheory := by
          rw [@model_iff mulOnlyLanguage M Sred mulGroupTheory]
          intro τ hτ
          have hmem := M.is_model.realize_of_mem _ (Set.subset_union_right ⟨τ, hτ, rfl⟩)
          exact (@lhom_realize_onSentence mulOnlyLanguage Language.group M Sred _
            mulToGroupLHom hexp τ).1 hmem
        have hsent : @Sentence.Realize mulOnlyLanguage M Sred σ :=
          @ModelsBoundedFormula.realize_sentence mulOnlyLanguage mulGroupTheory σ hmod M Sred
            hM₁ inferInstance
        exact (@lhom_realize_onSentence mulOnlyLanguage Language.group M Sred _
          mulToGroupLHom hexp σ).2 hsent
    · rcases n with _ | _ | _ | _
      · have hf : f = TauCeti.Group.oneFunc := by cases f; rfl
        subst hf
        refine ⟨(Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inr 0))) ='
            Term.var (Sum.inl (Sum.inr 0)), models_formula_iff.2 fun M v ↦ ?_⟩
        have hMG : M ⊨ Theory.group := Model.mono M.is_model Set.subset_union_left
        obtain ⟨hAssoc, hOne, hInv⟩ := groupTheory_laws hMG
        let oneM : One M := ⟨Structure.funMap (L := Language.group) TauCeti.Group.oneFunc ![]⟩
        let invM : Inv M :=
          ⟨fun x ↦ Structure.funMap (L := Language.group) TauCeti.Group.invFunc ![x]⟩
        let mulM : Mul M :=
          ⟨fun x y ↦ Structure.funMap (L := Language.group) TauCeti.Group.mulFunc ![x, y]⟩
        let grpM : _root_.Group M := @_root_.Group.ofLeftAxioms M mulM invM oneM hAssoc hOne hInv
        let Sred : mulOnlyLanguage.Structure M := mulToGroupLHom.reduct M
        have hexp := @LHom.isExpansionOn_reduct mulOnlyLanguage Language.group mulToGroupLHom M _
        rw [Formula.realize_iff, realize_funGraphFormula_apply,
          @lhom_realize_onFormula mulOnlyLanguage Language.group M _ Sred _ mulToGroupLHom hexp]
        have h1 : Structure.funMap (L := Language.group) TauCeti.Group.oneFunc (v ∘ Sum.inl) =
            @OfNat.ofNat M 1 (@One.toOfNat1 M oneM) := by
          have hs : (v ∘ Sum.inl : Fin 0 → M) = ![] := by ext i; exact i.elim0
          rw [hs]; rfl
        have hmul_red : @Formula.Realize mulOnlyLanguage M Sred _
            ((Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inr 0))) ='
              Term.var (Sum.inl (Sum.inr 0))) v ↔
            @HMul.hMul M M M (@instHMul M mulM) (v (.inr 0)) (v (.inr 0)) = v (.inr 0) := by
          simp only [Formula.Realize, BoundedFormula.realize_bdEqual,
            @realize_mulOnly _ M Sred, Term.realize_var, Sum.elim_inl]
          rfl
        rw [h1, hmul_red]
        exact @group_one_iff M grpM (v (.inr 0))
      · have hf : f = TauCeti.Group.invFunc := by cases f; rfl
        subst hf
        refine ⟨((Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inl 0))) ⋆
            (Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inl 0)))) ='
            (Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inl 0))),
          models_formula_iff.2 fun M v ↦ ?_⟩
        have hMG : M ⊨ Theory.group := Model.mono M.is_model Set.subset_union_left
        obtain ⟨hAssoc, hOne, hInv⟩ := groupTheory_laws hMG
        let oneM : One M := ⟨Structure.funMap (L := Language.group) TauCeti.Group.oneFunc ![]⟩
        let invM : Inv M :=
          ⟨fun x ↦ Structure.funMap (L := Language.group) TauCeti.Group.invFunc ![x]⟩
        let mulM : Mul M :=
          ⟨fun x y ↦ Structure.funMap (L := Language.group) TauCeti.Group.mulFunc ![x, y]⟩
        let grpM : _root_.Group M := @_root_.Group.ofLeftAxioms M mulM invM oneM hAssoc hOne hInv
        let Sred : mulOnlyLanguage.Structure M := mulToGroupLHom.reduct M
        have hexp := @LHom.isExpansionOn_reduct mulOnlyLanguage Language.group mulToGroupLHom M _
        rw [Formula.realize_iff, realize_funGraphFormula_apply,
          @lhom_realize_onFormula mulOnlyLanguage Language.group M _ Sred _ mulToGroupLHom hexp]
        have hinv : Structure.funMap (L := Language.group) TauCeti.Group.invFunc (v ∘ Sum.inl) =
            @Inv.inv M invM (v (.inl 0)) := by
          have hs : (v ∘ Sum.inl : Fin 1 → M) = ![v (.inl 0)] := by
            ext i; rw [Fin.eq_zero i]; rfl
          rw [hs]; rfl
        have hmul_red : ∀ a b : M,
            @Structure.funMap mulOnlyLanguage M Sred 2 mulOnlySymbol ![a, b] =
              @HMul.hMul M M M (@instHMul M mulM) a b := fun _ _ ↦ rfl
        have hformula_red : @Formula.Realize mulOnlyLanguage M Sred _
            (((Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inl 0))) ⋆
              (Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inl 0)))) ='
              (Term.var (Sum.inl (Sum.inr 0)) ⋆ Term.var (Sum.inl (Sum.inl 0)))) v ↔
            @HMul.hMul M M M (@instHMul M mulM)
              (@HMul.hMul M M M (@instHMul M mulM) (v (.inr 0)) (v (.inl 0)))
              (@HMul.hMul M M M (@instHMul M mulM) (v (.inr 0)) (v (.inl 0))) =
              @HMul.hMul M M M (@instHMul M mulM) (v (.inr 0)) (v (.inl 0)) := by
          simp only [Formula.Realize, BoundedFormula.realize_bdEqual,
            @realize_mulOnly _ M Sred, Term.realize_var, Sum.elim_inl, hmul_red]
        rw [hinv, hformula_red]
        exact @group_inv_iff M grpM (v (.inl 0)) (v (.inr 0))
      · have hf : f = TauCeti.Group.mulFunc := by cases f; rfl
        subst hf
        refine ⟨funGraphFormula mulOnlySymbol, models_formula_iff.2 fun M v ↦ ?_⟩
        rw [Formula.realize_iff, onFormula_funGraphFormula]
        rfl
      · exact (by cases f)
  let h₂ : IsDefinitionalExtension (LHom.id Language.group) Theory.group mulGroupFullTheory := by
    refine ⟨⟨fun {n} _ _ h ↦ h, fun {n} r ↦ r.elim⟩, ?_, fun σ ↦ ?_,
      fun f ↦ ⟨funGraphFormula f, models_formula_iff.2 fun M v ↦ ?_⟩, fun r ↦ r.elim⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      rw [id_onSentence_eq']
      exact Set.subset_union_left hσ
    · constructor
      · intro hmod
        rw [models_sentence_iff]
        intro M
        have _ : M ⊨ mulGroupFullTheory := group_models_mulGroupFullTheory M.is_model
        simpa [id_onSentence_eq'] using hmod.realize_sentence M
      · intro hmod
        rw [models_sentence_iff]
        intro M
        have _ : M ⊨ Theory.group := Model.mono M.is_model Set.subset_union_left
        simpa [id_onSentence_eq'] using hmod.realize_sentence M
    · rw [Formula.realize_iff, onFormula_funGraphFormula]
      rfl
  exact ⟨Language.group, mulToGroupLHom, LHom.id Language.group, mulGroupFullTheory, h₁, h₂⟩

/-- **Negative separation witness**: over `Language.empty`, the theory of 1-element structures and
the theory of `≥ 2`-element structures are not definitionally equivalent. -/
theorem exists_not_areDefinitionallyEquivalent :
    ∃ (T₁ T₂ : Language.empty.Theory), ¬ AreDefinitionallyEquivalent T₁ T₂ := by
  let T₁ : Language.empty.Theory := { ∀' ∀' (&0 =' &1) }
  let T₂ : Language.empty.Theory := { ∃' ∃' (∼(&0 =' &1)) }
  refine ⟨T₁, T₂, fun ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ ↦ ?_⟩
  let SPU : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  have hPU₁ : @Theory.Model Language.empty PUnit.{1} SPU T₁ :=
    (@model_iff Language.empty PUnit.{1} SPU T₁).2 fun σ hσ ↦ by
      rcases hσ with rfl
      simp [Sentence.Realize, Formula.Realize]
  let S₂ := @translatedStructure _ _ _ _ _ _ _ _ h₂ h₁ PUnit.{1} SPU hPU₁ _
  have hPU₂ : @Theory.Model Language.empty PUnit.{1} S₂ T₂ :=
    @translatedStructure_models _ _ _ _ _ _ _ _ h₂ h₁ PUnit.{1} SPU hPU₁ _
  have hneq := @Theory.Model.realize_of_mem Language.empty PUnit.{1} S₂ T₂ hPU₂ _
    (Set.mem_singleton _)
  simp only [Sentence.Realize, Formula.Realize, realize_ex, realize_not, realize_bdEqual] at hneq
  rcases hneq with ⟨_, _, hab⟩
  exact hab trivial

/-- Infinite-signature sharpness witness: a countable language of nullary predicates where
definitional equivalence holds between a decidable empty-signature theory and an undecidable
infinite-signature theory. -/
@[expose] def infNullaryLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => ℕ
    | _ + 1 => Empty

instance instComputableLanguageInfNullary : ComputableLanguage infNullaryLanguage where
  encodeFunc f := f.elim
  encodeFunc_injective {n} a := a.elim
  encodeRel {n} r := match n with
    | 0 => r
    | _ + 1 => r.elim
  encodeRel_injective {n} := match n with
    | 0 => fun _ _ h ↦ h
    | _ + 1 => fun r ↦ r.elim
  computablePred_funcRange := by
    have hc : ComputablePred fun _ : ℕ × ℕ ↦ False := (Computable.const false).computablePred
    exact hc.of_eq fun ⟨n, r⟩ ↦ by simp [infNullaryLanguage]
  computablePred_relRange := by
    refine ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide.to_comp).computablePred.of_eq
      fun p ↦ ?_
    rcases p with ⟨n, r⟩
    rcases n with _ | n
    · simp only [true_iff]; exact ⟨r, rfl⟩
    · simp [infNullaryLanguage]

/-- **Sharpness of the finite-signature hypothesis**: without `[Finite (Σ n, L.Relations n)]`,
definitional equivalence need not preserve decidability. -/
theorem exists_areDefinitionallyEquivalent_decidable_undecidable :
    ∃ (L₁ L₂ : Language.{0, 0}) (_ : ComputableLanguage L₁) (_ : ComputableLanguage L₂)
      (T₁ : L₁.Theory) (T₂ : L₂.Theory),
      AreDefinitionallyEquivalent T₁ T₂ ∧ T₁.IsDecidable ∧ ¬ T₂.IsDecidable := by
  classical
  let H : ℕ → Prop := fun n ↦ ∃ c : Nat.Partrec.Code, Encodable.encode c = n ∧ (c.eval 0).Dom
  let SPU₀ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  let T₁ : Language.empty.Theory := @Language.completeTheory Language.empty PUnit.{1} SPU₀
  let infRel : ℕ → infNullaryLanguage.Relations 0 := fun n ↦ n
  let infRelInv : infNullaryLanguage.Relations 0 → ℕ := fun r ↦ r
  let R₀ : ℕ → infNullaryLanguage.Sentence := fun n ↦
    Relations.boundedFormula (L := infNullaryLanguage) (infRel n) default
  let ι₀ : Language.empty →ᴸ infNullaryLanguage := LHom.ofIsEmpty Language.empty infNullaryLanguage
  let T₂ : infNullaryLanguage.Theory :=
    ι₀.onTheory T₁ ∪ Set.range fun n : ℕ ↦ if H n then R₀ n else ∼(R₀ n)
  let SPU : infNullaryLanguage.Structure PUnit.{1} :=
    ⟨fun f ↦ f.elim, fun {n} ↦ match n with
      | 0 => fun r _ ↦ H (infRelInv r)
      | _ + 1 => fun r ↦ r.elim⟩
  have hR₀ : ∀ (M : Type) (S : infNullaryLanguage.Structure M) (n : ℕ),
      @BoundedFormula.Realize infNullaryLanguage M S Empty 0 (R₀ n) default default ↔
        @Structure.RelMap infNullaryLanguage M S 0 (infRel n) default := fun M S n ↦ by
    let _ := S
    dsimp [R₀]
    rw [BoundedFormula.realize_rel]
    have hsub : (fun i : Fin 0 ↦ Term.realize (Sum.elim (default : Empty → M)
        (default : Fin 0 → M)) ((default : Fin 0 → infNullaryLanguage.Term (Empty ⊕ Fin 0)) i)) =
        (default : Fin 0 → M) := Subsingleton.elim _ _
    rw [hsub]
  have hPU₂ : @Theory.Model infNullaryLanguage PUnit.{1} SPU T₂ := by
    let _ := SPU
    rw [model_iff]
    rintro χ (⟨σ, hσ, rfl⟩ | ⟨n, rfl⟩)
    · have hexp : @LHom.IsExpansionOn Language.empty infNullaryLanguage ι₀ PUnit.{1} SPU₀ SPU :=
        ⟨fun {n} f ↦ f.elim, fun {n} r ↦ r.elim⟩
      rw [@lhom_realize_onSentence Language.empty infNullaryLanguage PUnit.{1} SPU₀ SPU ι₀ hexp σ]
      exact hσ
    · by_cases hn : H n
      · simp only [hn, ↓reduceIte, Sentence.Realize, Formula.Realize]
        rw [hR₀]; exact hn
      · simp only [hn, ↓reduceIte, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not]
        rw [hR₀]; exact hn
  have hExt : IsDefinitionalExtension ι₀ T₁ T₂ := by
    refine ⟨⟨fun {n} f ↦ f.elim, fun {n} r ↦ r.elim⟩, Set.subset_union_left, fun σ ↦ ?_,
      fun f ↦ f.elim, fun {n} r ↦ ?_⟩
    · constructor
      · intro hmod
        rw [models_sentence_iff]
        intro M
        let S : infNullaryLanguage.Structure M :=
          ⟨fun f ↦ f.elim, fun {n} ↦ match n with
            | 0 => fun r _ ↦ H (infRelInv r)
            | _ + 1 => fun r ↦ r.elim⟩
        have hexp : @LHom.IsExpansionOn Language.empty infNullaryLanguage ι₀ M _ S :=
          ⟨fun {n} f ↦ f.elim, fun {n} r ↦ r.elim⟩
        have hMT₂ : @Theory.Model infNullaryLanguage M S T₂ := by
          let _ := S
          rw [model_iff]
          rintro χ (⟨σ', hσ', rfl⟩ | ⟨n, rfl⟩)
          · rw [@lhom_realize_onSentence Language.empty infNullaryLanguage M _ S ι₀ hexp σ']
            exact M.is_model.realize_of_mem σ' hσ'
          · by_cases hn : H n
            · simp only [hn, ↓reduceIte, Sentence.Realize, Formula.Realize]
              rw [hR₀]; exact hn
            · simp only [hn, ↓reduceIte, Sentence.Realize, Formula.Realize,
                BoundedFormula.realize_not]
              rw [hR₀]; exact hn
        have hsent : @Sentence.Realize infNullaryLanguage M S (ι₀.onSentence σ) :=
          @ModelsBoundedFormula.realize_sentence infNullaryLanguage T₂ _ hmod M S hMT₂ inferInstance
        exact (@lhom_realize_onSentence Language.empty infNullaryLanguage M _ S ι₀ hexp σ).1 hsent
      · intro hmod
        rw [models_sentence_iff]
        intro M
        let Sred := ι₀.reduct M
        have hexp := @LHom.isExpansionOn_reduct Language.empty infNullaryLanguage ι₀ M _
        have hM₁ : @Theory.Model Language.empty M Sred T₁ := by
          rw [@model_iff Language.empty M Sred T₁]
          intro τ hτ
          have hmem := M.is_model.realize_of_mem _ (Set.subset_union_left ⟨τ, hτ, rfl⟩)
          exact (@lhom_realize_onSentence Language.empty infNullaryLanguage M Sred _
            ι₀ hexp τ).1 hmem
        have hsent : @Sentence.Realize Language.empty M Sred σ :=
          @ModelsBoundedFormula.realize_sentence Language.empty T₁ σ hmod M Sred hM₁ inferInstance
        exact (@lhom_realize_onSentence Language.empty infNullaryLanguage M Sred _
          ι₀ hexp σ).2 hsent
    · rcases n with _ | _
      · refine ⟨if H (infRelInv r) then ⊤ else ⊥, models_formula_iff.2 fun M v ↦ ?_⟩
        let Sred := ι₀.reduct M
        have hexp := @LHom.isExpansionOn_reduct Language.empty infNullaryLanguage ι₀ M _
        rw [Formula.realize_iff, realize_relDefFormula,
          @lhom_realize_onFormula Language.empty infNullaryLanguage (↑M) _ Sred _ ι₀ hexp]
        have hr : infRel (infRelInv r) = r := rfl
        have hv : (default : Fin 0 → ↑M) = v := Subsingleton.elim _ _
        have hmem : (if H (infRelInv r) then R₀ (infRelInv r) else ∼(R₀ (infRelInv r))) ∈ T₂ :=
          Set.subset_union_right ⟨infRelInv r, rfl⟩
        have hsat := M.is_model.realize_of_mem _ hmem
        by_cases hn : H (infRelInv r)
        · simp only [hn, ↓reduceIte, Sentence.Realize, Formula.Realize] at hsat
          have hsat' := (hR₀ (↑M) inferInstance (infRelInv r)).1 hsat
          rw [hr, hv] at hsat'
          simp [hn, Formula.Realize, hsat']
        · simp only [hn, ↓reduceIte, Sentence.Realize, Formula.Realize,
            BoundedFormula.realize_not] at hsat
          have hsat' : ¬ @Structure.RelMap infNullaryLanguage M inferInstance 0
              (infRel (infRelInv r)) default :=
            fun h ↦ hsat ((hR₀ (↑M) inferInstance (infRelInv r)).2 h)
          rw [hr, hv] at hsat'
          simp [hn, Formula.Realize, hsat']
      · exact r.elim
  refine ⟨Language.empty, infNullaryLanguage, inferInstance, inferInstance, T₁, T₂,
    ⟨infNullaryLanguage, ι₀, LHom.id infNullaryLanguage, T₂,
      hExt, IsDefinitionalExtension.refl T₂⟩,
    isDecidable_completeTheory_punit, fun hdec₂ ↦ ?_⟩
  have hred : ∀ c : Nat.Partrec.Code, (c.eval 0).Dom ↔
      T₂.consequenceCodes (encodeSentence (R₀ (Encodable.encode c))) := by
    intro c
    rw [consequenceCodes_encodeSentence_iff]
    constructor
    · intro hc
      have hcH : H (Encodable.encode c) := ⟨c, rfl, hc⟩
      exact models_sentence_of_mem (Set.subset_union_right ⟨Encodable.encode c, by simp [hcH]⟩)
    · intro hmod
      by_contra hc
      have hncH : ¬ H (Encodable.encode c) := fun ⟨c', heq, hc'⟩ ↦
        hc (Encodable.encode_injective heq ▸ hc')
      have hsat : @Sentence.Realize infNullaryLanguage PUnit.{1} SPU (R₀ (Encodable.encode c)) :=
        @ModelsBoundedFormula.realize_sentence infNullaryLanguage T₂ _ hmod PUnit.{1} SPU hPU₂
          inferInstance
      dsimp [Sentence.Realize, Formula.Realize] at hsat
      rw [hR₀] at hsat
      exact hncH hsat
  have hcomp : Computable fun c : Nat.Partrec.Code ↦
      encodeSentence (R₀ (Encodable.encode c)) := by
    have henc : ∀ c : Nat.Partrec.Code,
        encodeSentence (R₀ (Encodable.encode c)) =
          relCode 0 (Encodable.encode c) (Encodable.encode ([] : List ℕ)) := fun c ↦ by
      simp [R₀, encodeSentence_def, encodeFormula_def, Relations.boundedFormula]
      rfl
    refine (primrec_relCode.comp
      (((Primrec.const 0).pair Primrec.encode).pair
        (Primrec.const (Encodable.encode ([] : List ℕ))))).to_comp.of_eq
      fun c ↦ (henc c).symm
  exact _root_.ComputablePred.halting_problem 0
    ((Computable.computablePred (hdec₂.decide.comp hcomp)).of_eq fun c ↦ by simp [hred c])

end PaperLib.FirstOrder.Language.Theory

end Witnesses
