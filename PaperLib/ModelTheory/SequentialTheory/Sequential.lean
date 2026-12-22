module

public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import PaperLib.ModelTheory.Interpretation.InterpretationBridges
import TauCeti.ModelTheory.Semantics

/-!
# Pudlák Sequential Theories, Finite Tuple Coding, and Solovay Cut Shortening

This module formalizes Pudlák's notion of a sequential first-order theory
(`FirstOrder.Language.Theory.IsSequentialVia`, `FirstOrder.Language.Theory.IsSequential`) via
Robinson's arithmetic $\mathsf{Q}$ (`FirstOrder.Arithmetic.robinsonQ`) and Pudlák's
sequence-extension axiom (`FirstOrder.Language.pudlakSeqExtensionSentence`), establishes
extensionalization of the coding formula (`FirstOrder.Language.extSeqFormula`) and finite tuple
coding in arbitrary models of sequential theories (`FirstOrder.Language.exists_seqCode_extend`,
`FirstOrder.Language.exists_seqCode_of_tuple`), defines definable cuts of arithmetic
interpretations (`FirstOrder.Language.SyntacticInterpretation.IsDefinableCut`), proves Solovay's
three-step cut-shortening theorem
(`FirstOrder.Language.SyntacticInterpretation.exists_isDefinableCut_of_inductive`), and provides
`[Nontrivial]` positive and negative witnesses (`FirstOrder.Arithmetic.peanoTheory_isSequential`,
`FirstOrder.Language.not_isSequential_completeTheory_fin_two`,
`FirstOrder.Language.SyntacticInterpretation.isDefinableCut_top_paMinusTheory`,
`FirstOrder.Language.SyntacticInterpretation.not_isDefinableCut_bot_paMinusTheory`).

## Main declarations

- `FirstOrder.Language.pudlakSeqExtensionSentence`,
  `FirstOrder.Language.realize_pudlakSeqExtensionSentence_iff`,
  `FirstOrder.Language.Theory.IsSequentialVia`, `FirstOrder.Language.Theory.IsSequential`,
  `FirstOrder.Language.Theory.IsSequentialVia.interpretsVia_robinsonQ`,
  `FirstOrder.Language.Theory.IsSequentialVia.interpretsVia_theoryR`,
  `FirstOrder.Language.Theory.IsSequential.interprets_robinsonQ`,
  `FirstOrder.Language.Theory.IsSequential.interprets_theoryR`,
  `FirstOrder.Language.Theory.IsSequentialVia.of_entails`,
  `FirstOrder.Language.Theory.IsSequentialVia.mono`,
  `FirstOrder.Language.Theory.IsSequential.of_entails`,
  `FirstOrder.Language.Theory.IsSequential.mono`,
  `FirstOrder.Language.Theory.IsSequentialVia.onLHom`,
  `FirstOrder.Language.Theory.IsSequential.onLHom`: Pudlák sequentiality and functoriality.
- `FirstOrder.Language.extSeqFormula`, `FirstOrder.Language.realize_extSeqFormula_iff`,
  `FirstOrder.Language.Theory.IsSequentialVia.extSeq`,
  `FirstOrder.Language.exists_seqCode_extend`, `FirstOrder.Language.exists_seqCode_of_tuple`:
  index-extensional sequence coding and finite tuple coding.
- `FirstOrder.Language.SyntacticInterpretation.cutSubsetDomSentence`,
  `FirstOrder.Language.SyntacticInterpretation.cutClosedSuccSentence`,
  `FirstOrder.Language.SyntacticInterpretation.cutClosedAddSentence`,
  `FirstOrder.Language.SyntacticInterpretation.cutClosedMulSentence`,
  `FirstOrder.Language.SyntacticInterpretation.cutDownwardClosedSentence`,
  `FirstOrder.Language.SyntacticInterpretation.IsDefinableCut`,
  `FirstOrder.Language.SyntacticInterpretation.isDefinableCut_iff_forall_model`,
  `FirstOrder.Language.SyntacticInterpretation.exists_isDefinableCut_of_inductive`: definable cuts
  and Solovay's three-step cut shortening.
- `FirstOrder.Arithmetic.peanoTheory_isSequential`,
  `FirstOrder.Language.not_isSequential_completeTheory_fin_two`,
  `FirstOrder.Language.SyntacticInterpretation.isDefinableCut_top_paMinusTheory`,
  `FirstOrder.Language.SyntacticInterpretation.not_isDefinableCut_bot_paMinusTheory`:
  `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

namespace FirstOrder.Language
open FirstOrder FirstOrder.Arithmetic BoundedFormula

section PrivateHelpers
universe u v u₁ v₁ w w'

private lemma fin_snoc_default1 {α : Type*} (a : α) : Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_quad {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_five {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

private lemma realize_subst1 {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 1) (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 2) (t₀ t₁ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 3) (t₀ t₁ t₂ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_domAt {L : Language.{u, v}} {L' : Language.{u₁, v₁}} {M : Type w}
    [L.Structure M] {k : ℕ} (I : L.SyntacticInterpretation L') (i : Fin k) (xs : Fin k → M) :
    (relabelVars (fun _ ↦ Sum.inr i) I.domFormula).Realize Empty.elim xs ↔ xs i ∈ I.domSet M := by
  rw [realize_relabelVars, SyntacticInterpretation.mem_domSet_iff]; rfl

private lemma realize_eqAt {L : Language.{u, v}} {L' : Language.{u₁, v₁}} {M : Type w}
    [L.Structure M] {k : ℕ} (I : L.SyntacticInterpretation L') (i j : Fin k) (xs : Fin k → M) :
    (relabelVars (Fin.cases (Sum.inr i) fun _ ↦ Sum.inr j) I.eqFormula).Realize Empty.elim xs ↔
      I.eqFormula.Realize (Fin.cases (xs i) fun _ ↦ xs j) default :=
  (realize_relabelVars _ _ _ _).trans <| iff_of_eq <|
    congrArg (I.eqFormula.Realize · default) (funext fun u ↦ Fin.cases rfl (fun _ ↦ rfl) u)

private lemma realize_translate2 {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {I : L.SyntacticInterpretation Language.arithmetic}
    {π : M → N} (hI : I.Interprets M N π) (ψ : Language.arithmetic.BoundedFormula Empty 2)
    {a b : M} (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M) :
    (I.translateFormula false ψ).Realize Empty.elim ![a, b] ↔
      ψ.Realize Empty.elim ![π a, π b] := by
  rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
    (xs := ![a, b]) (fun j ↦ by fin_cases j <;> assumption),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim,
    show π ∘ ![a, b] = ![π a, π b] by ext j; fin_cases j <;> rfl]

private lemma realize_translate3 {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M]
    [Language.arithmetic.Structure N] {I : L.SyntacticInterpretation Language.arithmetic}
    {π : M → N} (hI : I.Interprets M N π) (ψ : Language.arithmetic.BoundedFormula Empty 3)
    {a b c : M} (ha : a ∈ I.domSet M) (hb : b ∈ I.domSet M) (hc : c ∈ I.domSet M) :
    (I.translateFormula false ψ).Realize Empty.elim ![a, b, c] ↔
      ψ.Realize Empty.elim ![π a, π b, π c] := by
  rw [I.realize_translateFormula_iff hI ψ false (v := Empty.elim) (fun e ↦ e.elim)
    (xs := ![a, b, c]) (fun j ↦ by fin_cases j <;> assumption),
    Subsingleton.elim (π ∘ Empty.elim) Empty.elim,
    show π ∘ ![a, b, c] = ![π a, π b, π c] by ext j; fin_cases j <;> rfl]

private lemma realize_bvar_vec6 {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (a₀ a₁ a₂ a₃ a₄ a₅ : M) :
    ((&0 : L.Term (Empty ⊕ Fin 6)).realize (Sum.elim Empty.elim ![a₀, a₁, a₂, a₃, a₄, a₅]) = a₀) ∧
    ((&1 : L.Term (Empty ⊕ Fin 6)).realize (Sum.elim Empty.elim ![a₀, a₁, a₂, a₃, a₄, a₅]) = a₁) ∧
    ((&2 : L.Term (Empty ⊕ Fin 6)).realize (Sum.elim Empty.elim ![a₀, a₁, a₂, a₃, a₄, a₅]) = a₂) ∧
    ((&3 : L.Term (Empty ⊕ Fin 6)).realize (Sum.elim Empty.elim ![a₀, a₁, a₂, a₃, a₄, a₅]) = a₃) ∧
    ((&4 : L.Term (Empty ⊕ Fin 6)).realize (Sum.elim Empty.elim ![a₀, a₁, a₂, a₃, a₄, a₅]) = a₄) ∧
    ((&5 : L.Term (Empty ⊕ Fin 6)).realize (Sum.elim Empty.elim ![a₀, a₁, a₂, a₃, a₄, a₅]) = a₅) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma realize_arith_ops {N : Type w'} [Language.arithmetic.Structure N] :
    (∀ x y : N, ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' (&0 + 1)).Realize
        Empty.elim ![x, y] ↔ y = Structure.funMap addFunc ![x, Structure.funMap oneFunc ![] ]) ∧
    (∀ x y z : N, ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 + &1)).Realize
        Empty.elim ![x, y, z] ↔ z = Structure.funMap addFunc ![x, y]) ∧
    (∀ x y z : N, ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 * &1)).Realize
        Empty.elim ![x, y, z] ↔ z = Structure.funMap mulFunc ![x, y]) ∧
    (∀ x y : N, (Term.le (L := Language.arithmetic) (&0) (&1) :
        Language.arithmetic.BoundedFormula Empty 2).Realize Empty.elim ![x, y] ↔
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, y]) ∧
    (∀ x y : N, (Term.lt (L := Language.arithmetic) (&0) (&1) :
        Language.arithmetic.BoundedFormula Empty 2).Realize Empty.elim ![x, y] ↔
      Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![x, y] ∧
        ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![y, x]) := by
  let _ := addOfStructure N; let _ := oneOfStructure N; let _ := zeroOfStructure N
  let _ := mulOfStructure N; let _ := FirstOrder.Arithmetic.leOfStructure N
  let _ := compatibleArithmeticOfStructure N
  refine ⟨fun _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp only [BoundedFormula.realize_bdEqual, realize_add, realize_one]; rfl
  · simp only [BoundedFormula.realize_bdEqual, realize_add]; rfl
  · simp only [BoundedFormula.realize_bdEqual, realize_mul]; rfl
  · simp only [Term.realize_le, leOfStructure_le_iff]; rfl
  · simp only [Term.lt, BoundedFormula.realize_inf, BoundedFormula.realize_not, Term.realize_le,
      leOfStructure_le_iff]; rfl

end PrivateHelpers

/-! ### 1. Pudlák's Sequentiality Definition and Functoriality -/

section PudlakSequentiality
universe u v u₁ v₁ w w'
variable {L : Language.{u, v}} {L₁ : Language.{u₁, v₁}}

/-- Pudlák's sequence-extension sentence for an arithmetic interpretation `I` and coding formula
`β(y, i, w)` (`&0 = y`, `&1 = i`, `&2 = w`): every sequence `w` can be extended at any interpreted
index `k` by any element `x` of the ambient universe. -/
def pudlakSeqExtensionSentence (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.Sentence :=
  let domAt (j : Fin 6) : L.BoundedFormula Empty 6 :=
    relabelVars (fun _ ↦ Sum.inr j) I.domFormula
  let leIK : L.BoundedFormula Empty 6 :=
    (I.translateFormula false (Term.le (L := Language.arithmetic) (&0) (&1) :
      Language.arithmetic.BoundedFormula Empty 2)).substBound ![&4, &2]
  let ltIK : L.BoundedFormula Empty 6 :=
    (I.translateFormula false (Term.lt (L := Language.arithmetic) (&0) (&1) :
      Language.arithmetic.BoundedFormula Empty 2)).substBound ![&4, &2]
  let eqIK : L.BoundedFormula Empty 6 :=
    relabelVars (Fin.cases (Sum.inr (4 : Fin 6)) fun _ ↦ Sum.inr 2) I.eqFormula
  ∀' ∀' ∀' ∃' ∀' ∀' ((domAt 2 ⊓ domAt 4 ⊓ leIK) ⟹
    (β.substBound ![&5, &4, &3] ⇔ ((ltIK ⊓ β.substBound ![&5, &4, &0]) ⊔ (eqIK ⊓ (&5 =' &1)))))

/-- Definitional equation unfolding `pudlakSeqExtensionSentence`. -/
theorem pudlakSeqExtensionSentence_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) :
    pudlakSeqExtensionSentence I β =
      ∀' ∀' ∀' ∃' ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (2 : Fin 6)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (4 : Fin 6)) I.domFormula ⊓
          (I.translateFormula false (Term.le (L := Language.arithmetic) (&0) (&1) :
            Language.arithmetic.BoundedFormula Empty 2)).substBound ![&4, &2]) ⟹
        (β.substBound ![&5, &4, &3] ⇔
          (((I.translateFormula false (Term.lt (L := Language.arithmetic) (&0) (&1) :
              Language.arithmetic.BoundedFormula Empty 2)).substBound ![&4, &2] ⊓
            β.substBound ![&5, &4, &0]) ⊔
          (relabelVars (Fin.cases (Sum.inr (4 : Fin 6)) fun _ ↦ Sum.inr 2) I.eqFormula ⊓
            (&5 =' &1))))) := rfl

private lemma realize_pudlakSeqExtensionSentence_raw
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3)
    (M : Type w) [L.Structure M] :
    (M ⊨ pudlakSeqExtensionSentence I β) ↔
      ∀ w x k : M, ∃ w' : M, ∀ i y : M,
        k ∈ I.domSet M → i ∈ I.domSet M →
        (I.translateFormula false (Term.le (L := Language.arithmetic) (&0) (&1) :
          Language.arithmetic.BoundedFormula Empty 2)).Realize Empty.elim ![i, k] →
        (β.Realize Empty.elim ![y, i, w'] ↔
          ((I.translateFormula false (Term.lt (L := Language.arithmetic) (&0) (&1) :
              Language.arithmetic.BoundedFormula Empty 2)).Realize Empty.elim ![i, k] ∧
            β.Realize Empty.elim ![y, i, w]) ∨
          (I.eqFormula.Realize (Fin.cases i fun _ ↦ k) default ∧ y = x)) := by
  rw [pudlakSeqExtensionSentence_def]
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_domAt, realize_eqAt, realize_subst2, realize_subst3, fin_snoc_default1,
    fin_snoc_single, fin_snoc_pair, fin_snoc_triple, fin_snoc_quad, fin_snoc_five]
  refine forall₃_congr fun w x k ↦ exists_congr fun w' ↦ forall₂_congr fun i y ↦ ?_
  have ⟨h0, h1, h2, h3, h4, h5⟩ := realize_bvar_vec6 (L := L) w x k w' i y
  rw [h0, h1, h2, h3, h4, h5]
  change ((k ∈ I.domSet M ∧ i ∈ I.domSet M) ∧ _) → _ ↔ _
  exact ⟨fun h hk hi hle ↦ h ⟨⟨hk, hi⟩, hle⟩, fun h ⟨⟨hk, hi⟩, hle⟩ ↦ h hk hi hle⟩

/-- Semantic characterization of `pudlakSeqExtensionSentence I β` under a semantic interpretation
`hI : I.Interprets M N π`. -/
theorem realize_pudlakSeqExtensionSentence_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) :
    (M ⊨ pudlakSeqExtensionSentence I β) ↔
      ∀ w x k : M, ∃ w' : M, ∀ i y : M,
        k ∈ I.domSet M → i ∈ I.domSet M →
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π i, π k] →
        (β.Realize Empty.elim ![y, i, w'] ↔
          ((Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π i, π k] ∧
              ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π k, π i]) ∧
            β.Realize Empty.elim ![y, i, w]) ∨
          (π i = π k ∧ y = x)) := by
  rw [realize_pudlakSeqExtensionSentence_raw]
  refine forall₃_congr fun _ _ k ↦ exists_congr fun _ ↦ forall₂_congr fun i _ ↦
    forall_congr' fun hk ↦ forall_congr' fun hi ↦ ?_
  rw [realize_translate2 hI _ hi hk, realize_translate2 hI _ hi hk, hI.eqFormula_iff hi hk,
    (realize_arith_ops (N := N)).2.2.2.1, (realize_arith_ops (N := N)).2.2.2.2]

namespace Theory

/-- A theory `T` is *sequential via `(I, β)`* if `T` interprets Robinson's arithmetic `robinsonQ`
via `I` and entails Pudlák's sequence-extension sentence `pudlakSeqExtensionSentence I β`. -/
def IsSequentialVia (T : L.Theory) (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : Prop :=
  T.InterpretsVia robinsonQ I ∧ T ⊨ᵇ pudlakSeqExtensionSentence I β

theorem isSequentialVia_def (T : L.Theory) (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) :
    T.IsSequentialVia I β =
      (T.InterpretsVia robinsonQ I ∧ T ⊨ᵇ pudlakSeqExtensionSentence I β) := rfl

@[grind =] theorem isSequentialVia_iff (T : L.Theory)
    (I : L.SyntacticInterpretation Language.arithmetic) (β : L.BoundedFormula Empty 3) :
    T.IsSequentialVia I β ↔
      T.InterpretsVia robinsonQ I ∧ T ⊨ᵇ pudlakSeqExtensionSentence I β := Iff.rfl

/-- A first-order theory `T` is *sequential* (Pudlák) if there exist an arithmetic interpretation
`I` and a ternary sequence-coding formula `β` such that `T.IsSequentialVia I β`. -/
def IsSequential (T : L.Theory) : Prop := ∃ I β, T.IsSequentialVia I β

theorem isSequential_def (T : L.Theory) : T.IsSequential = ∃ I β, T.IsSequentialVia I β := rfl

@[grind =] theorem isSequential_iff (T : L.Theory) :
    T.IsSequential ↔ ∃ I β, T.IsSequentialVia I β := Iff.rfl

/-- Every theory sequential via `(I, β)` interprets `robinsonQ` via `I`. -/
theorem IsSequentialVia.interpretsVia_robinsonQ {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T.IsSequentialVia I β) : T.InterpretsVia robinsonQ I := h.1

/-- Every theory sequential via `(I, β)` interprets `theoryR` via `I`. -/
theorem IsSequentialVia.interpretsVia_theoryR {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T.IsSequentialVia I β) : T.InterpretsVia theoryR I := by
  refine ⟨h.1.1, fun σ hσ ↦ models_sentence_iff.2 fun M ↦ ?_⟩
  have hV := h.1.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have _ : Q ⊨ robinsonQ := h.1.models_quotient M
  have _ : Q ⊨ theoryR := models_theoryR_of_models_robinsonQ Q
  exact (I.realize_translateSentence_iff hV.interprets_quotient σ).mpr
    (realize_sentence_of_mem theoryR hσ)

/-- Every sequential theory interprets Robinson's arithmetic `robinsonQ`. -/
theorem IsSequential.interprets_robinsonQ {T : L.Theory} (h : T.IsSequential) :
    T.Interprets robinsonQ := let ⟨I, _, hI⟩ := h; ⟨I, hI.interpretsVia_robinsonQ⟩

/-- Every sequential theory interprets Tarski–Mostowski–Robinson's `theoryR`. -/
theorem IsSequential.interprets_theoryR {T : L.Theory} (h : T.IsSequential) :
    T.Interprets theoryR := let ⟨I, _, hI⟩ := h; ⟨I, hI.interpretsVia_theoryR⟩

/-- Transfer of `Theory.IsSequentialVia` along semantic entailment. -/
theorem IsSequentialVia.of_entails {T₁ T₂ : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T₁.IsSequentialVia I β) (hent : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) : T₂.IsSequentialVia I β :=
  ⟨h.1.of_entails hent, models_of_models_theory hent h.2⟩

/-- Monotonicity of `Theory.IsSequentialVia` under theory inclusion. -/
theorem IsSequentialVia.mono {T₁ T₂ : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T₁.IsSequentialVia I β) (hsub : T₁ ⊆ T₂) : T₂.IsSequentialVia I β :=
  h.of_entails fun _ hτ ↦ models_sentence_of_mem (hsub hτ)

/-- Transfer of `Theory.IsSequential` along semantic entailment. -/
theorem IsSequential.of_entails {T₁ T₂ : L.Theory} (h : T₁.IsSequential)
    (hent : ∀ σ ∈ T₁, T₂ ⊨ᵇ σ) : T₂.IsSequential :=
  let ⟨I, β, hI⟩ := h; ⟨I, β, hI.of_entails hent⟩

/-- Monotonicity of `Theory.IsSequential` under theory inclusion. -/
theorem IsSequential.mono {T₁ T₂ : L.Theory} (h : T₁.IsSequential) (hsub : T₁ ⊆ T₂) :
    T₂.IsSequential := let ⟨I, β, hI⟩ := h; ⟨I, β, hI.mono hsub⟩

/-- Lifting `T.IsSequentialVia I β` along a language homomorphism `g : L →ᴸ L₁`. -/
theorem IsSequentialVia.onLHom {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T.IsSequentialVia I β) (g : L →ᴸ L₁) :
    (g.onTheory T).IsSequentialVia (I.onLHom g) (g.onBoundedFormula β) := by
  refine ⟨h.1.onLHom g, models_sentence_iff.2 fun M ↦ ?_⟩
  let _ : L.Structure M := g.reduct M
  have _ : M ⊨ T := (LHom.onTheory_model g T).mp M.is_model
  have hM := (realize_pudlakSeqExtensionSentence_raw I β M).mp (h.2.realize_sentence M)
  rw [realize_pudlakSeqExtensionSentence_raw]
  have hdom : ∀ a : M, a ∈ (I.onLHom g).domSet M ↔ a ∈ I.domSet M := fun a ↦ by
    simp only [SyntacticInterpretation.mem_domSet_iff, SyntacticInterpretation.onLHom_domFormula,
      LHom.realize_onBoundedFormula]
  have heq : ∀ a b : M, (I.onLHom g).eqFormula.Realize (Fin.cases a fun _ ↦ b) default ↔
      I.eqFormula.Realize (Fin.cases a fun _ ↦ b) default := fun a b ↦ by
    simp only [SyntacticInterpretation.onLHom_eqFormula, LHom.realize_onBoundedFormula]
  have htr : ∀ (φ : Language.arithmetic.BoundedFormula Empty 2) (a b : M),
      ((I.onLHom g).translateFormula false φ).Realize Empty.elim ![a, b] ↔
        (I.translateFormula false φ).Realize Empty.elim ![a, b] := fun φ a b ↦ by
    rw [SyntacticInterpretation.onLHom_translateFormula, LHom.realize_onBoundedFormula]
  have hβ : ∀ y i w : M, (g.onBoundedFormula β).Realize Empty.elim ![y, i, w] ↔
      β.Realize Empty.elim ![y, i, w] := fun _ _ _ ↦ LHom.realize_onBoundedFormula g β
  simpa only [hdom, heq, htr, hβ] using hM

/-- Lifting `T.IsSequential` along a language homomorphism `g : L →ᴸ L₁`. -/
theorem IsSequential.onLHom {T : L.Theory} (h : T.IsSequential) (g : L →ᴸ L₁) :
    (g.onTheory T).IsSequential :=
  let ⟨I, β, hI⟩ := h; ⟨I.onLHom g, g.onBoundedFormula β, hI.onLHom g⟩

end Theory
end PudlakSequentiality

/-! ### 2. Extensionalized Sequence Predicate and Finite Tuple Coding -/

section ExtensionalCoding
universe u v w w'
variable {L : Language.{u, v}}

/-- Index-extensionalized sequence predicate `∃ i', I.dom(i') ∧ I.eq(i', i) ∧ β(y, i', w)`
(`&0 = y`, `&1 = i`, `&2 = w`), ensuring invariance under `I.eqFormula` on the index coordinate. -/
def extSeqFormula (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) : L.BoundedFormula Empty 3 :=
  ∃' (relabelVars (fun _ ↦ Sum.inr (3 : Fin 4)) I.domFormula ⊓
    relabelVars (Fin.cases (Sum.inr (3 : Fin 4)) fun _ ↦ Sum.inr 1) I.eqFormula ⊓
    β.substBound ![&0, &3, &2])

theorem extSeqFormula_def (I : L.SyntacticInterpretation Language.arithmetic)
    (β : L.BoundedFormula Empty 3) :
    extSeqFormula I β =
      ∃' (relabelVars (fun _ ↦ Sum.inr (3 : Fin 4)) I.domFormula ⊓
        relabelVars (Fin.cases (Sum.inr (3 : Fin 4)) fun _ ↦ Sum.inr 1) I.eqFormula ⊓
        β.substBound ![&0, &3, &2]) := rfl

/-- Semantic characterization of `extSeqFormula I β` under `hI : I.Interprets M N π`: it
quantifies over all `I.domSet`-representatives `i'` of `π i`. -/
theorem realize_extSeqFormula_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {y i w : M} (hi : i ∈ I.domSet M) :
    (extSeqFormula I β).Realize Empty.elim ![y, i, w] ↔
      ∃ i' ∈ I.domSet M, π i' = π i ∧ β.Realize Empty.elim ![y, i', w] := by
  rw [extSeqFormula_def]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_domAt, realize_eqAt,
    realize_subst3, fin_snoc_triple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine exists_congr fun i' ↦ ⟨fun ⟨⟨hi', heq⟩, hβ⟩ ↦ ⟨hi', (hI.eqFormula_iff hi' hi).mp heq, hβ⟩,
    fun ⟨hi', hπ, hβ⟩ ↦ ⟨⟨hi', (hI.eqFormula_iff hi' hi).mpr hπ⟩, hβ⟩⟩

/-- `extSeqFormula I β` respects `π` on the index coordinate across `I.domSet M`. -/
theorem realize_extSeqFormula_congr
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N] {π : M → N}
    (hI : I.Interprets M N π) {y i₁ i₂ w : M} (hi₁ : i₁ ∈ I.domSet M) (hi₂ : i₂ ∈ I.domSet M)
    (hπ : π i₁ = π i₂) :
    (extSeqFormula I β).Realize Empty.elim ![y, i₁, w] ↔
      (extSeqFormula I β).Realize Empty.elim ![y, i₂, w] := by
  rw [realize_extSeqFormula_iff hI hi₁, realize_extSeqFormula_iff hI hi₂, hπ]

/-- Replacing `β` by `extSeqFormula I β` preserves `Theory.IsSequentialVia`. -/
theorem Theory.IsSequentialVia.extSeq {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (h : T.IsSequentialVia I β) : T.IsSequentialVia I (extSeqFormula I β) := by
  refine ⟨h.1, Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  have hV := h.1.validIn_of_models M
  let _ : Language.arithmetic.Structure (I.InterpretedQuotient M hV.equivalence) :=
    hV.quotientStructure
  have hI := hV.interprets_quotient
  have hβ := (realize_pudlakSeqExtensionSentence_iff hI).mp (h.2.realize_sentence M)
  rw [realize_pudlakSeqExtensionSentence_iff hI]; intro w x k
  obtain ⟨w', hw'⟩ := hβ w x k
  refine ⟨w', fun i y hk hi hle ↦ ?_⟩
  rw [realize_extSeqFormula_iff hI hi, realize_extSeqFormula_iff hI hi]; refine ⟨?_, ?_⟩
  · rintro ⟨i', hi', hπi, hβ'⟩
    rcases (hw' i' y hk hi' (hπi.symm ▸ hle)).mp hβ' with ⟨hlt, hβw⟩ | ⟨hEq, hyx⟩
    · exact Or.inl ⟨hπi ▸ hlt, i', hi', hπi, hβw⟩
    · exact Or.inr ⟨hπi.symm.trans hEq, hyx⟩
  · rintro (⟨hlt, i', hi', hπi, hβw⟩ | ⟨hEq, hyx⟩)
    · exact ⟨i', hi', hπi, (hw' i' y hk hi' (hπi.symm ▸ hle)).mpr (Or.inl ⟨hπi.symm ▸ hlt, hβw⟩)⟩
    · exact ⟨i, hi, rfl, (hw' i y hk hi hle).mpr (Or.inr ⟨hEq, hyx⟩)⟩

/-- One-step finite sequence extension at numeral index `k` in any model `M ⊨ T` of a sequential
theory `T.IsSequentialVia I β`. -/
theorem exists_seqCode_extend {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    (w x : M) (k : ℕ) {km : M} (hkm : km ∈ I.domSet M)
    (hkm_eq : (hSeq.interpretsVia_robinsonQ.validIn_of_models M).proj km =
      @evalNumeral _ (hSeq.interpretsVia_robinsonQ.validIn_of_models M).quotientStructure k) :
    ∃ w' : M, ∀ i ≤ k, ∀ im ∈ I.domSet M,
      (hSeq.interpretsVia_robinsonQ.validIn_of_models M).proj im =
        @evalNumeral _ (hSeq.interpretsVia_robinsonQ.validIn_of_models M).quotientStructure i →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, im, w'] ↔
        (i < k ∧ (extSeqFormula I β).Realize Empty.elim ![y, im, w]) ∨ (i = k ∧ y = x) := by
  let hV := hSeq.interpretsVia_robinsonQ.validIn_of_models M
  let Q := I.InterpretedQuotient M hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have _ : Q ⊨ robinsonQ := hSeq.interpretsVia_robinsonQ.models_quotient M
  have _ : Q ⊨ theoryR := models_theoryR_of_models_robinsonQ Q
  obtain ⟨w', hw'⟩ := (realize_pudlakSeqExtensionSentence_iff hV.interprets_quotient).mp
    (hSeq.extSeq.2.realize_sentence M) w x km
  refine ⟨w', fun i hik im him him_eq y ↦ ?_⟩
  have hle : Structure.RelMap (leSymb : Language.arithmetic.Relations 2)
      ![hV.proj im, hV.proj km] := by
    rw [him_eq, hkm_eq, evalNumeral_le_evalNumeral_iff]; exact hik
  rw [hw' im y hkm him hle, him_eq, hkm_eq, evalNumeral_le_evalNumeral_iff,
    evalNumeral_le_evalNumeral_iff, evalNumeral_injective.eq_iff,
    show (i ≤ k ∧ ¬ k ≤ i) ↔ i < k by omega]

/-- **Finite Tuple Coding in Sequential Theories**: in any nonempty model `M ⊨ T` of a sequential
theory `T.IsSequentialVia I β`, every finite tuple `xs : Fin k → M` is coded by an element `w : M`
under `extSeqFormula I β`. -/
theorem exists_seqCode_of_tuple {T : L.Theory}
    {I : L.SyntacticInterpretation Language.arithmetic} {β : L.BoundedFormula Empty 3}
    (hSeq : T.IsSequentialVia I β) {M : Type w} [Nonempty M] [L.Structure M] [M ⊨ T]
    {k : ℕ} (xs : Fin k → M) :
    ∃ w : M, ∀ i : Fin k, ∀ im ∈ I.domSet M,
      (hSeq.interpretsVia_robinsonQ.validIn_of_models M).proj im =
        @evalNumeral _ (hSeq.interpretsVia_robinsonQ.validIn_of_models M).quotientStructure i.val →
      ∀ y : M, (extSeqFormula I β).Realize Empty.elim ![y, im, w] ↔ y = xs i := by
  let hV := hSeq.interpretsVia_robinsonQ.validIn_of_models M
  let _ : Language.arithmetic.Structure (I.InterpretedQuotient M hV.equivalence) :=
    hV.quotientStructure
  induction k with
  | zero => exact ⟨Classical.arbitrary M, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (xs ∘ Fin.castSucc)
    obtain ⟨km, hkm, hkm_eq⟩ := hV.interprets_quotient.surjOn_dom (evalNumeral _ k)
    obtain ⟨w', hw'⟩ := exists_seqCode_extend hSeq w (xs (Fin.last k)) k hkm hkm_eq
    refine ⟨w', fun i im him him_eq y ↦ ?_⟩
    rw [hw' i.val (Nat.lt_succ_iff.mp i.isLt) im him him_eq y]
    revert him_eq; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> intro him_eq
    · simp only [Fin.val_last, lt_self_iff_false, false_and, true_and, false_or]
    · simp only [Fin.val_castSucc, j.isLt, true_and, ne_of_lt j.isLt, false_and, or_false]
      exact hw j im him (by simpa [Fin.val_castSucc] using him_eq) y

end ExtensionalCoding

/-! ### 3. Definable Cuts and Solovay's 3-Step Cut Shortening -/

section DefinableCuts
universe u v w w'
variable {L : Language.{u, v}}

namespace SyntacticInterpretation

/-- Sentence asserting that a unary formula `J` implies membership in `I.domFormula`. -/
def cutSubsetDomSentence (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) : L.Sentence :=
  ∀' (J ⟹ relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula)

theorem cutSubsetDomSentence_def (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) :
    I.cutSubsetDomSentence J =
      ∀' (J ⟹ relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula) := rfl

@[simp, grind =] theorem realize_cutSubsetDomSentence_iff
    (I : L.SyntacticInterpretation Language.arithmetic) (M : Type w) [L.Structure M]
    (J : L.BoundedFormula Empty 1) :
    (M ⊨ I.cutSubsetDomSentence J) ↔ ∀ x : M, J.Realize Empty.elim ![x] → x ∈ I.domSet M := by
  rw [cutSubsetDomSentence_def]
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_domAt, fin_snoc_default1, Matrix.cons_val_zero]

private lemma realize_cutBinRelSentence_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (J : L.BoundedFormula Empty 1) (ψ : Language.arithmetic.BoundedFormula Empty 2) :
    (M ⊨ (∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
        relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓
        J.substBound ![&0] ⊓ I.translateFormula false ψ) ⟹ J.substBound ![&1]) : L.Sentence)) ↔
      ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → J.Realize Empty.elim ![x] →
        ψ.Realize Empty.elim ![π x, π y] → J.Realize Empty.elim ![y] := by
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_domAt, realize_subst1,
    fin_snoc_default1, fin_snoc_single, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine forall₂_congr fun x y ↦ ⟨fun h hx hy hJx hψ ↦
      h ⟨⟨⟨hx, hy⟩, hJx⟩, (realize_translate2 hI ψ hx hy).mpr hψ⟩,
    fun h ⟨⟨⟨hx, hy⟩, hJx⟩, htr⟩ ↦ h hx hy hJx ((realize_translate2 hI ψ hx hy).mp htr)⟩

private lemma realize_cutBinOpSentence_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (J : L.BoundedFormula Empty 1) (ψ : Language.arithmetic.BoundedFormula Empty 3) :
    (M ⊨ (∀' ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 3)) I.domFormula ⊓
        relabelVars (fun _ ↦ Sum.inr (1 : Fin 3)) I.domFormula ⊓
        relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⊓
        J.substBound ![&0] ⊓ J.substBound ![&1] ⊓ I.translateFormula false ψ) ⟹
      J.substBound ![&2]) : L.Sentence)) ↔
      ∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
        J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
        ψ.Realize Empty.elim ![π x, π y, π z] → J.Realize Empty.elim ![z] := by
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_domAt, realize_subst1,
    fin_snoc_default1, fin_snoc_single, fin_snoc_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine forall₃_congr fun x y z ↦ ⟨fun h hx hy hz hJx hJy hψ ↦
      h ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hJx⟩, hJy⟩, (realize_translate3 hI ψ hx hy hz).mpr hψ⟩,
    fun h ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hJx⟩, hJy⟩, htr⟩ ↦
      h hx hy hz hJx hJy ((realize_translate3 hI ψ hx hy hz).mp htr)⟩

/-- Sentence asserting that `J` is closed under `+_I 1_I` on `I.domFormula`. -/
def cutClosedSuccSentence (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) : L.Sentence :=
  ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓ J.substBound ![&0] ⊓
      I.translateFormula false ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' (&0 + 1))) ⟹
    J.substBound ![&1])

theorem cutClosedSuccSentence_def (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) :
    I.cutClosedSuccSentence J =
      ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓ J.substBound ![&0] ⊓
          I.translateFormula false ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 2)) =' (&0 + 1))) ⟹
        J.substBound ![&1]) := rfl

theorem realize_cutClosedSuccSentence_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (J : L.BoundedFormula Empty 1) :
    (M ⊨ I.cutClosedSuccSentence J) ↔
      ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → J.Realize Empty.elim ![x] →
        π y = Structure.funMap addFunc ![π x, Structure.funMap oneFunc ![] ] →
        J.Realize Empty.elim ![y] := by
  rw [cutClosedSuccSentence_def, realize_cutBinRelSentence_iff hI]
  simp only [(realize_arith_ops (N := N)).1]

/-- Sentence asserting that `J` is closed under interpreted addition `+_I` on `I.domFormula`. -/
def cutClosedAddSentence (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) : L.Sentence :=
  ∀' ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 3)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (1 : Fin 3)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⊓
      J.substBound ![&0] ⊓ J.substBound ![&1] ⊓
      I.translateFormula false ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 + &1))) ⟹
    J.substBound ![&2])

theorem cutClosedAddSentence_def (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) :
    I.cutClosedAddSentence J =
      ∀' ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 3)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (1 : Fin 3)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⊓
          J.substBound ![&0] ⊓ J.substBound ![&1] ⊓
          I.translateFormula false ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 + &1))) ⟹
        J.substBound ![&2]) := rfl

theorem realize_cutClosedAddSentence_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (J : L.BoundedFormula Empty 1) :
    (M ⊨ I.cutClosedAddSentence J) ↔
      ∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
        J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
        π z = Structure.funMap addFunc ![π x, π y] → J.Realize Empty.elim ![z] := by
  rw [cutClosedAddSentence_def, realize_cutBinOpSentence_iff hI]
  simp only [(realize_arith_ops (N := N)).2.1]

/-- Sentence asserting that `J` is closed under interpreted multiplication `*_I` on
`I.domFormula`. -/
def cutClosedMulSentence (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) : L.Sentence :=
  ∀' ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 3)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (1 : Fin 3)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⊓
      J.substBound ![&0] ⊓ J.substBound ![&1] ⊓
      I.translateFormula false ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 * &1))) ⟹
    J.substBound ![&2])

theorem cutClosedMulSentence_def (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) :
    I.cutClosedMulSentence J =
      ∀' ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 3)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (1 : Fin 3)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⊓
          J.substBound ![&0] ⊓ J.substBound ![&1] ⊓
          I.translateFormula false ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 * &1))) ⟹
        J.substBound ![&2]) := rfl

theorem realize_cutClosedMulSentence_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (J : L.BoundedFormula Empty 1) :
    (M ⊨ I.cutClosedMulSentence J) ↔
      ∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
        J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
        π z = Structure.funMap mulFunc ![π x, π y] → J.Realize Empty.elim ![z] := by
  rw [cutClosedMulSentence_def, realize_cutBinOpSentence_iff hI]
  simp only [(realize_arith_ops (N := N)).2.2.1]

/-- Sentence asserting that `J` is downward closed under `≤_I` on `I.domFormula`. -/
def cutDownwardClosedSentence (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) : L.Sentence :=
  ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
      relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓ J.substBound ![&0] ⊓
      I.translateFormula false (Term.le (L := Language.arithmetic) (&1) (&0))) ⟹
    J.substBound ![&1])

theorem cutDownwardClosedSentence_def (I : L.SyntacticInterpretation Language.arithmetic)
    (J : L.BoundedFormula Empty 1) :
    I.cutDownwardClosedSentence J =
      ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (0 : Fin 2)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓ J.substBound ![&0] ⊓
          I.translateFormula false (Term.le (L := Language.arithmetic) (&1) (&0))) ⟹
        J.substBound ![&1]) := rfl

theorem realize_cutDownwardClosedSentence_iff
    {I : L.SyntacticInterpretation Language.arithmetic} {M : Type w} {N : Type w'}
    [L.Structure M] [Language.arithmetic.Structure N] {π : M → N} (hI : I.Interprets M N π)
    (J : L.BoundedFormula Empty 1) :
    (M ⊨ I.cutDownwardClosedSentence J) ↔
      ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → J.Realize Empty.elim ![x] →
        Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![π y, π x] →
        J.Realize Empty.elim ![y] := by
  rw [cutDownwardClosedSentence_def, realize_cutBinRelSentence_iff hI]
  let _ := FirstOrder.Arithmetic.leOfStructure N
  simp only [Term.realize_le, leOfStructure_le_iff]; rfl

/-- A unary `L`-formula `J` is a *$T$-provable definable cut* of an arithmetic interpretation `I`
if it is `I`-extensional over `T` and `T` entails that `J` is contained in `I.domFormula`,
contains `0_I`, is closed under `+_I 1_I`, `+_I`, and `*_I`, and is downward closed under `≤_I`. -/
def IsDefinableCut (I : L.SyntacticInterpretation Language.arithmetic) (T : L.Theory)
    (J : L.BoundedFormula Empty 1) : Prop :=
  I.IsExtensional T J ∧ T ⊨ᵇ I.cutSubsetDomSentence J ∧ T ⊨ᵇ I.atNumeral J 0 ∧
  T ⊨ᵇ I.cutClosedSuccSentence J ∧ T ⊨ᵇ I.cutClosedAddSentence J ∧
  T ⊨ᵇ I.cutClosedMulSentence J ∧ T ⊨ᵇ I.cutDownwardClosedSentence J

theorem isDefinableCut_def (I : L.SyntacticInterpretation Language.arithmetic) (T : L.Theory)
    (J : L.BoundedFormula Empty 1) :
    I.IsDefinableCut T J =
      (I.IsExtensional T J ∧ T ⊨ᵇ I.cutSubsetDomSentence J ∧ T ⊨ᵇ I.atNumeral J 0 ∧
        T ⊨ᵇ I.cutClosedSuccSentence J ∧ T ⊨ᵇ I.cutClosedAddSentence J ∧
        T ⊨ᵇ I.cutClosedMulSentence J ∧ T ⊨ᵇ I.cutDownwardClosedSentence J) := rfl

@[grind =] theorem isDefinableCut_iff (I : L.SyntacticInterpretation Language.arithmetic)
    (T : L.Theory) (J : L.BoundedFormula Empty 1) :
    I.IsDefinableCut T J ↔
      I.IsExtensional T J ∧ T ⊨ᵇ I.cutSubsetDomSentence J ∧ T ⊨ᵇ I.atNumeral J 0 ∧
        T ⊨ᵇ I.cutClosedSuccSentence J ∧ T ⊨ᵇ I.cutClosedAddSentence J ∧
        T ⊨ᵇ I.cutClosedMulSentence J ∧ T ⊨ᵇ I.cutDownwardClosedSentence J := Iff.rfl

/-- Model-level characterization of `I.IsDefinableCut T J` when `T` proves `I.validityTheory`. -/
theorem isDefinableCut_iff_forall_model (I : L.SyntacticInterpretation Language.arithmetic)
    {T : L.Theory} (hV : ∀ σ ∈ I.validityTheory, T ⊨ᵇ σ) (J : L.BoundedFormula Empty 1) :
    I.IsDefinableCut T J ↔
      ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T],
        let hVM : I.ValidIn M := (models_validityTheory_iff I M).mp <|
          (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
        let _ : Language.arithmetic.Structure (I.InterpretedQuotient M hVM.equivalence) :=
          hVM.quotientStructure
        (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hVM.proj x = hVM.proj y →
          (J.Realize Empty.elim ![x] ↔ J.Realize Empty.elim ![y])) ∧
        (∀ x : M, J.Realize Empty.elim ![x] → x ∈ I.domSet M) ∧
        (∃ x : M, x ∈ I.domSet M ∧ hVM.proj x = evalNumeral _ 0 ∧ J.Realize Empty.elim ![x]) ∧
        (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → J.Realize Empty.elim ![x] →
          hVM.proj y = Structure.funMap addFunc ![hVM.proj x, Structure.funMap oneFunc ![] ] →
          J.Realize Empty.elim ![y]) ∧
        (∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
          J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
          hVM.proj z = Structure.funMap addFunc ![hVM.proj x, hVM.proj y] →
          J.Realize Empty.elim ![z]) ∧
        (∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
          J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
          hVM.proj z = Structure.funMap mulFunc ![hVM.proj x, hVM.proj y] →
          J.Realize Empty.elim ![z]) ∧
        (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → J.Realize Empty.elim ![x] →
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hVM.proj y, hVM.proj x] →
          J.Realize Empty.elim ![y]) := by
  rw [isDefinableCut_iff, isExtensional_iff]; simp only [Theory.models_sentence_iff]
  have hM : ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T],
      let hVM : I.ValidIn M := (models_validityTheory_iff I M).mp <|
        (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
      let _ := hVM.quotientStructure
      (M ⊨ I.extensionalitySentence J) ↔
        ∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hVM.proj x = hVM.proj y →
          (J.Realize Empty.elim ![x] ↔ J.Realize Empty.elim ![y]) := by
    intro M _ _ _
    let hVM : I.ValidIn M := (models_validityTheory_iff I M).mp <|
      (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
    let _ := hVM.quotientStructure; dsimp only; rw [realize_extensionalitySentence_iff]
    exact forall₂_congr fun _ _ ↦ forall_congr' fun hx ↦ forall_congr' fun hy ↦
      imp_congr_left (hVM.interprets_quotient.eqFormula_iff hx hy)
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ M _ _ _ ↦ ?_, fun h ↦ ?_⟩
  · let hVM : I.ValidIn M := (models_validityTheory_iff I M).mp <|
      (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
    let _ := hVM.quotientStructure; have hI := hVM.interprets_quotient
    let M' : Theory.ModelType.{u, v, max u v} T := Theory.ModelType.of T M
    exact ⟨(hM M).mp (h1 M'), (realize_cutSubsetDomSentence_iff I M J).mp (h2 M'),
      (I.realize_atNumeral_iff hI J 0).mp (h3 M'),
      (realize_cutClosedSuccSentence_iff hI J).mp (h4 M'),
      (realize_cutClosedAddSentence_iff hI J).mp (h5 M'),
      (realize_cutClosedMulSentence_iff hI J).mp (h6 M'),
      (realize_cutDownwardClosedSentence_iff hI J).mp (h7 M')⟩
  · let hVM (M : Theory.ModelType.{u, v, max u v} T) : I.ValidIn M :=
      (models_validityTheory_iff I M).mp <|
        (Theory.model_iff I.validityTheory).mpr fun σ hσ ↦ (hV σ hσ).realize_sentence M
    refine ⟨fun M ↦ (hM M).mpr (h M).1,
      fun M ↦ (realize_cutSubsetDomSentence_iff I M J).mpr (h M).2.1,
      fun M ↦ by let _ := (hVM M).quotientStructure
                 exact (I.realize_atNumeral_iff (hVM M).interprets_quotient J 0).mpr (h M).2.2.1,
      fun M ↦ by let _ := (hVM M).quotientStructure
                 exact (realize_cutClosedSuccSentence_iff (hVM M).interprets_quotient J).mpr
                   (h M).2.2.2.1,
      fun M ↦ by let _ := (hVM M).quotientStructure
                 exact (realize_cutClosedAddSentence_iff (hVM M).interprets_quotient J).mpr
                   (h M).2.2.2.2.1,
      fun M ↦ by let _ := (hVM M).quotientStructure
                 exact (realize_cutClosedMulSentence_iff (hVM M).interprets_quotient J).mpr
                   (h M).2.2.2.2.2.1,
      fun M ↦ by let _ := (hVM M).quotientStructure
                 exact (realize_cutDownwardClosedSentence_iff (hVM M).interprets_quotient J).mpr
                   (h M).2.2.2.2.2.2⟩

private lemma solovay_cut_properties {N : Type*} [CommSemiring N] [LinearOrder N]
    [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [SuccAddOrder N] {P : N → Prop}
    (h0 : P 0) (hsucc : ∀ x : N, P x → P (x + 1)) :
    let P₀ (x : N) : Prop := ∀ y : N, y ≤ x → P y
    let P₁ (x : N) : Prop := ∀ y : N, P₀ y → P₀ (y + x)
    let P₂ (x : N) : Prop := ∀ y : N, P₁ y → P₁ (y * x)
    (∀ x, P₂ x → P x) ∧ P₂ 0 ∧ (∀ x, P₂ x → P₂ (x + 1)) ∧
    (∀ x y, P₂ x → P₂ y → P₂ (x + y)) ∧ (∀ x y, P₂ x → P₂ y → P₂ (x * y)) ∧
    (∀ x y, P₂ x → y ≤ x → P₂ y) := by
  dsimp only
  let P₀ (x : N) : Prop := ∀ y : N, y ≤ x → P y
  let P₁ (x : N) : Prop := ∀ y : N, P₀ y → P₀ (y + x)
  let P₂ (x : N) : Prop := ∀ y : N, P₁ y → P₁ (y * x)
  have hP₀_0 : P₀ 0 := fun y hy ↦ (le_antisymm hy zero_le).symm ▸ h0
  have hP₀_down : ∀ {x z : N}, P₀ x → z ≤ x → P₀ z := fun hx hzx y hyz ↦ hx y (hyz.trans hzx)
  have hP₀_succ : ∀ {x : N}, P₀ x → P₀ (x + 1) := fun {x} hx y hy ↦
    (le_or_gt y x).elim (hx y) fun hgt ↦
      (le_antisymm hy (Order.add_one_le_iff.mpr hgt)).symm ▸ hsucc x (hx x le_rfl)
  have hP₁_0 : P₁ 0 := fun y hy ↦ by rwa [add_zero]
  have hP₁_down : ∀ {x z : N}, P₁ x → z ≤ x → P₁ z := fun hx hzx y hy ↦
    hP₀_down (hx y hy) (add_le_add_right hzx y)
  have hP₁_succ : ∀ {x : N}, P₁ x → P₁ (x + 1) := fun hx y hy ↦ by
    rw [← add_assoc]; exact hP₀_succ (hx y hy)
  have hP₁_add : ∀ {x₁ x₂ : N}, P₁ x₁ → P₁ x₂ → P₁ (x₁ + x₂) := fun hx₁ hx₂ y hy ↦ by
    rw [← add_assoc]; exact hx₂ _ (hx₁ y hy)
  have hP₁_1 : P₁ 1 := by simpa only [zero_add] using hP₁_succ hP₁_0
  refine ⟨fun x hx ↦ (by simpa only [zero_add] using
      (by simpa only [one_mul] using hx 1 hP₁_1 : P₁ x) 0 hP₀_0 : P₀ x) x le_rfl,
    fun y _ ↦ by rwa [mul_zero],
    fun x hx y hy ↦ by rw [mul_add, mul_one]; exact hP₁_add (hx y hy) hy,
    fun x₁ x₂ hx₁ hx₂ y hy ↦ by rw [mul_add]; exact hP₁_add (hx₁ y hy) (hx₂ y hy),
    fun x₁ x₂ hx₁ hx₂ y hy ↦ by rw [← mul_assoc]; exact hx₂ _ (hx₁ y hy),
    fun x z hx hzx y hy ↦ hP₁_down (hx y hy) (mul_le_mul_of_nonneg_left hzx zero_le)⟩

private lemma solovay_closure_step_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [Language.arithmetic.Structure N]
    {π : M → N} (hI : I.Interprets M N π) {J : L.BoundedFormula Empty 1} {P : N → Prop}
    (hJP : ∀ x : M, J.Realize Empty.elim ![x] ↔ x ∈ I.domSet M ∧ P (π x))
    (op : N → N → N) (opEq : Language.arithmetic.BoundedFormula Empty 3)
    (hop : ∀ a b c : N, opEq.Realize Empty.elim ![a, b, c] ↔ c = op b a) (x : M) :
    (relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula ⊓
      ∀' ∀' ((relabelVars (fun _ ↦ Sum.inr (1 : Fin 3)) I.domFormula ⊓
          relabelVars (fun _ ↦ Sum.inr (2 : Fin 3)) I.domFormula ⊓
          J.substBound ![&1] ⊓ I.translateFormula false opEq) ⟹
        J.substBound ![&2])).Realize Empty.elim ![x] ↔
      x ∈ I.domSet M ∧ ∀ b : N, P b → P (op b (π x)) := by
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_domAt, realize_subst1, fin_snoc_single, fin_snoc_pair, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine and_congr_right fun hx ↦ ⟨fun h b hb ↦ ?_, fun h y z ⟨⟨⟨hy, hz⟩, hJy⟩, hopM⟩ ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hI.surjOn_dom b
    obtain ⟨z, hz, hπz⟩ := hI.surjOn_dom (op (π y) (π x))
    exact hπz ▸ ((hJP z).mp (h y z ⟨⟨⟨hy, hz⟩, (hJP y).mpr ⟨hy, hb⟩⟩,
      (realize_translate3 hI opEq hx hy hz).mpr ((hop _ _ _).mpr hπz)⟩)).2
  · exact (hJP z).mpr ⟨hz, ((hop _ _ _).mp ((realize_translate3 hI opEq hx hy hz).mp hopM)) ▸
      h (π y) ((hJP y).mp hJy).2⟩

private def solovayShorten (I : L.SyntacticInterpretation Language.arithmetic)
    (Φ : L.BoundedFormula Empty 1) : L.BoundedFormula Empty 1 :=
  let dom1 : L.BoundedFormula Empty 1 := relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula
  let dom2_1 : L.BoundedFormula Empty 2 := relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula
  let dom3 (j : Fin 3) : L.BoundedFormula Empty 3 := relabelVars (fun _ ↦ Sum.inr j) I.domFormula
  let le10 := I.translateFormula false (Term.le (L := Language.arithmetic) (&1) (&0))
  let addEq : Language.arithmetic.BoundedFormula Empty 3 :=
    (&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&1 + &0)
  let mulEq : Language.arithmetic.BoundedFormula Empty 3 :=
    (&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&1 * &0)
  let J₀ := dom1 ⊓ ∀' ((dom2_1 ⊓ le10) ⟹ Φ.substBound ![&1])
  let J₁ := dom1 ⊓ ∀' ∀' ((dom3 1 ⊓ dom3 2 ⊓ J₀.substBound ![&1] ⊓
    I.translateFormula false addEq) ⟹ J₀.substBound ![&2])
  dom1 ⊓ ∀' ∀' ((dom3 1 ⊓ dom3 2 ⊓ J₁.substBound ![&1] ⊓
    I.translateFormula false mulEq) ⟹ J₁.substBound ![&2])

private lemma realize_solovayShorten_iff {I : L.SyntacticInterpretation Language.arithmetic}
    {M : Type w} {N : Type w'} [L.Structure M] [CommSemiring N] [LinearOrder N]
    [CompatibleArithmetic N] {π : M → N} (hI : I.Interprets M N π)
    {Φ : L.BoundedFormula Empty 1} {P : N → Prop}
    (hΦP : ∀ x ∈ I.domSet M, Φ.Realize Empty.elim ![x] ↔ P (π x)) (x : M) :
    (solovayShorten I Φ).Realize Empty.elim ![x] ↔
      x ∈ I.domSet M ∧ ∀ b : N, (∀ c : N, (∀ d ≤ c, P d) → ∀ d ≤ c + b, P d) →
        ∀ c : N, (∀ d ≤ c, P d) → ∀ d ≤ c + b * π x, P d := by
  have hJ₀ : ∀ u : M, (relabelVars (fun _ ↦ Sum.inr (0 : Fin 1)) I.domFormula ⊓
      ∀' ((relabelVars (fun _ ↦ Sum.inr (1 : Fin 2)) I.domFormula ⊓
        I.translateFormula false (Term.le (L := Language.arithmetic) (&1) (&0))) ⟹
          Φ.substBound ![&1])).Realize Empty.elim ![u] ↔
      u ∈ I.domSet M ∧ (fun a ↦ ∀ d ≤ a, P d) (π u) := fun u ↦ by
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_domAt, realize_subst1, fin_snoc_single, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine and_congr_right fun hu ↦ ⟨fun h d hd ↦ ?_, fun h y ⟨hy, hle⟩ ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hI.surjOn_dom d
      exact (hΦP y hy).mp (h y ⟨hy, (realize_translate2 hI _ hu hy).mpr (by simpa using hd)⟩)
    · exact (hΦP y hy).mpr (h (π y) (by simpa using (realize_translate2 hI _ hu hy).mp hle))
  have hJ₁ := solovay_closure_step_iff (P := fun a ↦ ∀ d ≤ a, P d) hI hJ₀ (· + ·)
    ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&1 + &0)) fun _ _ _ ↦ by
      simp [BoundedFormula.realize_bdEqual]
  exact solovay_closure_step_iff (P := fun a ↦ ∀ c, (∀ d ≤ c, P d) → ∀ d ≤ c + a, P d)
    hI hJ₁ (· * ·) ((&2 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&1 * &0)) (fun _ _ _ ↦ by
      simp [BoundedFormula.realize_bdEqual]) x

/-- **Solovay's 3-Step Cut Shortening**: given `T.InterpretsVia paMinusTheory I` and an
`I`-extensional unary formula `Φ` that `T`-provably contains `0_I` and is closed under `+_I 1_I`,
there exists a $T$-provable definable cut `J` of `I` contained in `Φ`. -/
theorem exists_isDefinableCut_of_inductive
    {T : L.Theory} {I : L.SyntacticInterpretation Language.arithmetic}
    (hI : T.InterpretsVia paMinusTheory I)
    {Φ : L.BoundedFormula Empty 1} (hext : I.IsExtensional T Φ)
    (h0 : T ⊨ᵇ I.atNumeral Φ 0) (hsucc : T ⊨ᵇ I.cutClosedSuccSentence Φ) :
    ∃ J : L.BoundedFormula Empty 1, I.IsDefinableCut T J ∧ T ⊨ᵇ ∀' (J ⟹ Φ) := by
  let J := solovayShorten I Φ
  have hOne : ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T],
      let hVM := hI.validIn_of_models M
      let _ := hVM.quotientStructure
      ((∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → hVM.proj x = hVM.proj y →
          (J.Realize Empty.elim ![x] ↔ J.Realize Empty.elim ![y])) ∧
        (∀ x : M, J.Realize Empty.elim ![x] → x ∈ I.domSet M) ∧
        (∃ x : M, x ∈ I.domSet M ∧ hVM.proj x = evalNumeral _ 0 ∧ J.Realize Empty.elim ![x]) ∧
        (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → J.Realize Empty.elim ![x] →
          hVM.proj y = Structure.funMap addFunc ![hVM.proj x, Structure.funMap oneFunc ![] ] →
          J.Realize Empty.elim ![y]) ∧
        (∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
          J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
          hVM.proj z = Structure.funMap addFunc ![hVM.proj x, hVM.proj y] →
          J.Realize Empty.elim ![z]) ∧
        (∀ x y z : M, x ∈ I.domSet M → y ∈ I.domSet M → z ∈ I.domSet M →
          J.Realize Empty.elim ![x] → J.Realize Empty.elim ![y] →
          hVM.proj z = Structure.funMap mulFunc ![hVM.proj x, hVM.proj y] →
          J.Realize Empty.elim ![z]) ∧
        (∀ x y : M, x ∈ I.domSet M → y ∈ I.domSet M → J.Realize Empty.elim ![x] →
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![hVM.proj y, hVM.proj x] →
          J.Realize Empty.elim ![y])) ∧ (M ⊨ (∀' (J ⟹ Φ) : L.Sentence)) := by
    intro M _ _ _
    let hVM := hI.validIn_of_models M
    let Q := I.InterpretedQuotient M hVM.equivalence
    let _ : Language.arithmetic.Structure Q := hVM.quotientStructure
    have _ : Q ⊨ paMinusTheory := hI.models_quotient M
    let _ := commSemiringOfPaMinus Q; let _ := linearOrderOfPaMinus Q
    let _ := compatibleArithmeticOfPaMinus Q; have _ := isStrictOrderedRingOfPaMinus Q
    have _ := canonicallyOrderedAddOfPaMinus Q; have _ := succAddOrderOfPaMinus Q
    have hIM := hVM.interprets_quotient
    let P (a : Q) : Prop := ∃ x ∈ I.domSet M, hVM.proj x = a ∧ Φ.Realize Empty.elim ![x]
    have hextM := (realize_extensionalitySentence_iff I M Φ).mp (hext.realize_sentence M)
    have hsM := (realize_cutClosedSuccSentence_iff hIM Φ).mp (hsucc.realize_sentence M)
    have hΦP : ∀ x ∈ I.domSet M, Φ.Realize Empty.elim ![x] ↔ P (hVM.proj x) :=
      fun x hx ↦ ⟨fun hΦx ↦ ⟨x, hx, rfl, hΦx⟩, fun ⟨x', hx', hπ, hΦx'⟩ ↦
        (hextM x x' hx hx' ((hIM.eqFormula_iff hx hx').mpr hπ.symm)).mpr hΦx'⟩
    have hP0 : P 0 := by
      simpa only [evalNumeral_eq_natCast, Nat.cast_zero] using
        (I.realize_atNumeral_iff hIM Φ 0).mp (h0.realize_sentence M)
    have hPsucc : ∀ a : Q, P a → P (a + 1) := by
      rintro a ⟨x, hx, rfl, hΦx⟩; obtain ⟨y, hy, hπy⟩ := hIM.surjOn_dom (hVM.proj x + 1)
      exact ⟨y, hy, hπy, hsM x y hx hy hΦx (by simpa [funMap_add, funMap_one] using hπy)⟩
    have hJ := realize_solovayShorten_iff (P := P) hIM hΦP
    obtain ⟨hP₂P, hP₂0, hP₂s, hP₂a, hP₂m, hP₂d⟩ := solovay_cut_properties hP0 hPsucc
    refine ⟨⟨fun x y hx hy hπ ↦ by
          rw [hJ, hJ, hπ]; exact and_congr_left fun _ ↦ ⟨fun _ ↦ hy, fun _ ↦ hx⟩,
        fun x hx ↦ ((hJ x).mp hx).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx, hπx⟩ := hIM.surjOn_dom 0
      exact ⟨x, hx, by simpa [evalNumeral_eq_natCast] using hπx, (hJ x).mpr ⟨hx, hπx ▸ hP₂0⟩⟩
    · intro x y _ hy hJx hπy
      exact (hJ y).mpr ⟨hy, (by simpa [funMap_add, funMap_one] using hπy :
        hVM.proj y = hVM.proj x + 1) ▸ hP₂s _ ((hJ x).mp hJx).2⟩
    · intro x y z _ _ hz hJx hJy hπz
      exact (hJ z).mpr ⟨hz, (by simpa [funMap_add] using hπz :
        hVM.proj z = hVM.proj x + hVM.proj y) ▸ hP₂a _ _ ((hJ x).mp hJx).2 ((hJ y).mp hJy).2⟩
    · intro x y z _ _ hz hJx hJy hπz
      exact (hJ z).mpr ⟨hz, (by simpa [funMap_mul] using hπz :
        hVM.proj z = hVM.proj x * hVM.proj y) ▸ hP₂m _ _ ((hJ x).mp hJx).2 ((hJ y).mp hJy).2⟩
    · intro x y _ hy hJx hle
      exact (hJ y).mpr ⟨hy, hP₂d _ _ ((hJ x).mp hJx).2
        ((relMap_le ![hVM.proj y, hVM.proj x]).mp hle)⟩
    · simp only [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, fin_snoc_default1]
      intro x hx; obtain ⟨hxdom, hP₂x⟩ := (hJ x).mp hx; exact (hΦP x hxdom).mpr (hP₂P _ hP₂x)
  exact ⟨J, (isDefinableCut_iff_forall_model I hI.1 J).mpr fun M _ _ _ ↦ (hOne M).1,
    Theory.models_sentence_iff.2 fun M ↦ (hOne M).2⟩

end SyntacticInterpretation
end DefinableCuts

/-! ### 4. Concrete Sequentiality and `[Nontrivial]` Witnesses -/

/-- Negative `[Nontrivial]` witness for `Theory.IsSequential`: the complete theory of the
two-element structure `Fin 2` in `Language.empty` is not sequential, since any interpreted quotient
of `Fin 2` is finite while `theoryR` forces infinitely many distinct numerals. -/
theorem not_isSequential_completeTheory_fin_two :
    ¬ (@Language.completeTheory Language.empty (Fin 2) Language.emptyStructure).IsSequential := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  rintro hSeq; obtain ⟨I, hI⟩ := hSeq.interprets_theoryR
  have hV := hI.validIn_of_models (Fin 2)
  let Q := I.InterpretedQuotient (Fin 2) hV.equivalence
  let _ : Language.arithmetic.Structure Q := hV.quotientStructure
  have _ : Q ⊨ theoryR := hI.models_quotient (Fin 2)
  have _ : Finite Q := Finite.of_surjective (I.quotientMk hV.equivalence) Quotient.mk_surjective
  have _ : Infinite Q := Infinite.of_injective _ (evalNumeral_injective (M := Q))
  exact not_finite Q

namespace SyntacticInterpretation

/-- Positive `[Nontrivial]` witness for `SyntacticInterpretation.IsDefinableCut`: `⊤` is a
definable cut of the identity interpretation over `paMinusTheory`. -/
theorem isDefinableCut_top_paMinusTheory :
    (SyntacticInterpretation.id Language.arithmetic).IsDefinableCut paMinusTheory ⊤ := by
  refine (isDefinableCut_iff_forall_model (SyntacticInterpretation.id Language.arithmetic)
    (Theory.InterpretsVia.id paMinusTheory).1 ⊤).mpr fun M _ _ _ ↦ ?_
  let hVM := (Theory.InterpretsVia.id paMinusTheory).validIn_of_models M
  let _ : Language.arithmetic.Structure _ := hVM.quotientStructure
  obtain ⟨x, hx, hπx⟩ := hVM.interprets_quotient.surjOn_dom (evalNumeral _ 0)
  exact ⟨fun _ _ _ _ _ ↦ Iff.rfl, fun _ _ ↦ by simp, ⟨x, hx, hπx, by simp⟩,
    fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Negative `[Nontrivial]` witness for `SyntacticInterpretation.IsDefinableCut`: `⊥` is not a
definable cut of the identity interpretation over `paMinusTheory`, as witnessed on `ℕ`. -/
theorem not_isDefinableCut_bot_paMinusTheory :
    ¬ (SyntacticInterpretation.id Language.arithmetic).IsDefinableCut paMinusTheory ⊥ := fun h ↦ by
  obtain ⟨_, _, _, hbot⟩ :=
    ((SyntacticInterpretation.id Language.arithmetic).realize_atNumeral_iff
      (interprets_id ℕ) ⊥ 0).mp (h.2.2.1.realize_sentence ℕ)
  exact hbot

end SyntacticInterpretation
end FirstOrder.Language

namespace FirstOrder.Arithmetic
open FirstOrder FirstOrder.Language BoundedFormula

/-- **Peano Arithmetic is Sequential**: `peanoTheory` is sequential via the identity interpretation
and Gödel's $\beta$-function `betaFormula.substBound ![&2, &1, &0]`. -/
theorem peanoTheory_isSequential : peanoTheory.IsSequential := by
  refine ⟨SyntacticInterpretation.id Language.arithmetic, betaFormula.substBound ![&2, &1, &0],
    paMinusTheory_interpretsVia_robinsonQ.mono_left paMinusTheory_subset_peanoTheory,
    Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  let _ := commSemiringOfPaMinus M; let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  rw [realize_pudlakSeqExtensionSentence_iff (SyntacticInterpretation.interprets_id M)]
  intro w x k
  obtain ⟨w', hpres, hval⟩ := exists_betaFormula_extend_of_models_peanoTheory w k x
  refine ⟨w', fun i y _ _ hle ↦ ?_⟩
  have hle' : i ≤ k := (relMap_le ![i, k]).mp hle
  have hsub : ∀ c : M, (betaFormula.substBound ![&2, &1, &0]).Realize Empty.elim ![y, i, c] ↔
      betaFormula.Realize Empty.elim ![c, i, y] := fun c ↦
    (realize_substBound _ _ _ _).trans <| iff_of_eq <|
      congrArg (betaFormula.Realize Empty.elim) (funext fun j ↦ by fin_cases j <;> rfl)
  rw [hsub w', hsub w]
  simp only [relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ← lt_iff_le_not_ge]
  rcases lt_or_eq_of_le hle' with hlt | rfl
  · simp only [hlt, true_and, ne_of_lt hlt, false_and, or_false]; exact hpres i hlt y
  · simp only [lt_irrefl, false_and, true_and, false_or]
    obtain ⟨r, _, huniq⟩ := existsUnique_betaFormula_of_models_peanoTheory w' i
    exact ⟨fun hy ↦ (huniq y hy).trans (huniq x hval).symm, fun hy ↦ hy ▸ hval⟩

end FirstOrder.Arithmetic
