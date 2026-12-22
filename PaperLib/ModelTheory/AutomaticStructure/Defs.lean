module

public import PaperLib.ModelTheory.AutomaticStructure.Convolution
public import Mathlib.ModelTheory.Basic

/-!
# Automatic Presentations and Automatic First-Order Structures

This module formalizes automatic and injective automatic presentations of first-order structures
over finite alphabets following Khoussainov and Nerode (1995) and Blumensath and Grädel (2000):

1. **Automatic and injective automatic presentations** (`FirstOrder.Language.AutomaticPresentation`,
   `FirstOrder.Language.InjectiveAutomaticPresentation`): regular naming languages, surjective or
   bijective naming maps onto an `L`-structure `M`, synchronous regularity of equality, function
   graphs, and relations, `FinDFA` accessors (`domainDFA`, `eqDFA`, `funcDFA`, `relDFA`), and
   promotion (`InjectiveAutomaticPresentation.toAutomaticPresentation`).
2. **Alphabet and isomorphism invariance** (`reindexAlphabet`, `mapEquiv`): transport along
   alphabet equivalences `α ≃ β` and first-order isomorphisms `M ≃[L] N`, with identity,
   composition, and promotion compatibility lemmas.
3. **Structure-level automaticity predicates** (`FirstOrder.Language.IsAutomaticStructure`,
   `FirstOrder.Language.IsInjectiveAutomaticStructure`): canonical `Prop` predicates indexed over
   `Fin k` alphabets, universe-polymorphic finite-alphabet characterizations
   (`isAutomaticStructure_iff_exists_fintype`, `isInjectiveAutomaticStructure_iff_exists_fintype`),
   inclusion of injective automaticity in automaticity, and invariance under `L`-isomorphisms.
4. **Finite-structure automaticity** (`InjectiveAutomaticPresentation.ofSelfAlphabet`,
   `AutomaticPresentation.ofSelfAlphabet`, `isInjectiveAutomaticStructure_of_fintype`,
   `isAutomaticStructure_of_fintype`): canonical length-`1` word presentation over `M` witnessing
   that every finite `L`-structure is both injective-automatic and automatic.

## Main declarations

* `FirstOrder.Language.AutomaticPresentation`,
  `FirstOrder.Language.AutomaticPresentation.domainDFA`,
  `FirstOrder.Language.AutomaticPresentation.eqDFA`,
  `FirstOrder.Language.AutomaticPresentation.funcDFA`,
  `FirstOrder.Language.AutomaticPresentation.relDFA`: automatic presentations and their effective
  `FinDFA` accessors.
* `FirstOrder.Language.InjectiveAutomaticPresentation`,
  `FirstOrder.Language.InjectiveAutomaticPresentation.toAutomaticPresentation`: injective automatic
  presentations and their canonical promotion via `FinDFA.diagEqConv`.
* `FirstOrder.Language.AutomaticPresentation.reindexAlphabet`,
  `FirstOrder.Language.InjectiveAutomaticPresentation.reindexAlphabet`,
  `FirstOrder.Language.AutomaticPresentation.mapEquiv`,
  `FirstOrder.Language.InjectiveAutomaticPresentation.mapEquiv`: invariance under alphabet
  equivalences and `L`-isomorphisms.
* `FirstOrder.Language.IsAutomaticStructure`,
  `FirstOrder.Language.IsInjectiveAutomaticStructure`,
  `FirstOrder.Language.isAutomaticStructure_iff_exists_fintype`,
  `FirstOrder.Language.isInjectiveAutomaticStructure_iff_exists_fintype`,
  `FirstOrder.Language.IsAutomaticStructure.congr_equiv`,
  `FirstOrder.Language.IsInjectiveAutomaticStructure.congr_equiv`: structure-level automaticity
  predicates, finite-alphabet equivalences, and isomorphism invariance.
* `FirstOrder.Language.InjectiveAutomaticPresentation.ofSelfAlphabet`,
  `FirstOrder.Language.AutomaticPresentation.ofSelfAlphabet`,
  `FirstOrder.Language.isInjectiveAutomaticStructure_of_fintype`,
  `FirstOrder.Language.isAutomaticStructure_of_fintype`: length-`1` word presentations and
  automaticity of finite `L`-structures.

## References

* Alexander Rybalov, *On the Diophantine problem related to power circuits*, arXiv:2601.00835
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open FirstOrder

namespace FirstOrder.Language

section Presentations

/-- An automatic presentation (Khoussainov & Nerode 1995; Blumensath & Grädel 2000) of a
first-order `L`-structure `M` over an alphabet `α`, consisting of a regular language `domain` of
naming words, a surjective naming map `evalWord` onto `M`, and synchronously regular pullbacks for
equality on `M` and for all function graphs and relations of `L`. -/
structure AutomaticPresentation (L : Language) (α : Type*) (M : Type*) [L.Structure M] where
  /-- Regular language of domain words over `α`. -/
  domain : _root_.Language α
  /-- Regularity of `domain`. -/
  isRegular_domain : domain.IsRegular
  /-- Surjective naming map from domain words onto `M`. -/
  evalWord : {w : List α // w ∈ domain} → M
  /-- Every element of `M` has at least one representative word in `domain`. -/
  surjective_evalWord : Function.Surjective evalWord
  /-- Synchronous regularity of equality pullbacks on `domain²`. -/
  isRegular_eq :
    (_root_.Language.convolveSet {w : Fin 2 → List α |
      ∃ (h0 : w 0 ∈ domain) (h1 : w 1 ∈ domain),
        evalWord ⟨w 0, h0⟩ = evalWord ⟨w 1, h1⟩}).IsRegular
  /-- Synchronous regularity of the graph of every `n`-ary function symbol of `L`. -/
  isRegular_func : ∀ {n : ℕ} (f : L.Functions n),
    (_root_.Language.convolveSet {w : Fin (n + 1) → List α |
      ∃ hw : ∀ i, w i ∈ domain,
        Structure.funMap f (fun i : Fin n ↦ evalWord ⟨w i.castSucc, hw i.castSucc⟩) =
          evalWord ⟨w (Fin.last n), hw (Fin.last n)⟩}).IsRegular
  /-- Synchronous regularity of every `n`-ary relation symbol of `L`. -/
  isRegular_rel : ∀ {n : ℕ} (R : L.Relations n),
    (_root_.Language.convolveSet {w : Fin n → List α |
      ∃ hw : ∀ i, w i ∈ domain,
        Structure.RelMap R (fun i : Fin n ↦ evalWord ⟨w i, hw i⟩)}).IsRegular

/-- An injective automatic presentation of a first-order `L`-structure `M` over an alphabet `α`,
consisting of a regular language `domain` of naming words, a bijective naming map `evalWord` onto
`M`, and synchronously regular pullbacks for all function graphs and relations of `L`. -/
structure InjectiveAutomaticPresentation (L : Language) (α : Type*) (M : Type*)
    [L.Structure M] where
  /-- Regular language of domain words over `α`. -/
  domain : _root_.Language α
  /-- Regularity of `domain`. -/
  isRegular_domain : domain.IsRegular
  /-- Bijective naming map from domain words onto `M`. -/
  evalWord : {w : List α // w ∈ domain} → M
  /-- Every element of `M` has a unique representative word in `domain`. -/
  bijective_evalWord : Function.Bijective evalWord
  /-- Synchronous regularity of the graph of every `n`-ary function symbol of `L`. -/
  isRegular_func : ∀ {n : ℕ} (f : L.Functions n),
    (_root_.Language.convolveSet {w : Fin (n + 1) → List α |
      ∃ hw : ∀ i, w i ∈ domain,
        Structure.funMap f (fun i : Fin n ↦ evalWord ⟨w i.castSucc, hw i.castSucc⟩) =
          evalWord ⟨w (Fin.last n), hw (Fin.last n)⟩}).IsRegular
  /-- Synchronous regularity of every `n`-ary relation symbol of `L`. -/
  isRegular_rel : ∀ {n : ℕ} (R : L.Relations n),
    (_root_.Language.convolveSet {w : Fin n → List α |
      ∃ hw : ∀ i, w i ∈ domain,
        Structure.RelMap R (fun i : Fin n ↦ evalWord ⟨w i, hw i⟩)}).IsRegular

namespace AutomaticPresentation

variable {L : Language} {α : Type*} {M : Type*} [L.Structure M]

/-- Two automatic presentations are equal if they have the same naming domain and agree pointwise on
all domain words. -/
@[ext]
theorem ext {P₁ P₂ : L.AutomaticPresentation α M} (hdom : P₁.domain = P₂.domain)
    (heval : ∀ (w : List α) (hw₁ : w ∈ P₁.domain) (hw₂ : w ∈ P₂.domain),
      P₁.evalWord ⟨w, hw₁⟩ = P₂.evalWord ⟨w, hw₂⟩) : P₁ = P₂ := by
  rcases P₁ with ⟨d₁, _, ev₁, _, _, _, _⟩; rcases P₂ with ⟨d₂, _, ev₂, _, _, _, _⟩
  subst hdom; congr; exact funext fun ⟨w, hw⟩ ↦ heval w hw hw

/-- Effective `FinDFA` recognizing the naming domain `P.domain`. -/
noncomputable def domainDFA (P : L.AutomaticPresentation α M) : FinDFA α :=
  FinDFA.ofRegular P.isRegular_domain

/-- Definitional unfolding of `AutomaticPresentation.domainDFA`. -/
theorem domainDFA_def (P : L.AutomaticPresentation α M) :
    P.domainDFA = FinDFA.ofRegular P.isRegular_domain := rfl

@[simp, grind =]
theorem accepts_domainDFA (P : L.AutomaticPresentation α M) :
    P.domainDFA.accepts = P.domain :=
  FinDFA.accepts_ofRegular P.isRegular_domain

/-- Effective `FinDFA` recognizing the synchronous naming-equality relation of `P`. -/
noncomputable def eqDFA (P : L.AutomaticPresentation α M) : FinDFA (Fin 2 → Option α) :=
  FinDFA.ofRegular P.isRegular_eq

/-- Definitional unfolding of `AutomaticPresentation.eqDFA`. -/
theorem eqDFA_def (P : L.AutomaticPresentation α M) :
    P.eqDFA = FinDFA.ofRegular P.isRegular_eq := rfl

@[simp, grind =]
theorem accepts_eqDFA (P : L.AutomaticPresentation α M) :
    P.eqDFA.accepts =
      _root_.Language.convolveSet {w : Fin 2 → List α |
        ∃ (h0 : w 0 ∈ P.domain) (h1 : w 1 ∈ P.domain),
          P.evalWord ⟨w 0, h0⟩ = P.evalWord ⟨w 1, h1⟩} :=
  FinDFA.accepts_ofRegular P.isRegular_eq

/-- Effective `FinDFA` recognizing the synchronous graph of an `n`-ary function symbol `f` under
`P`. -/
noncomputable def funcDFA (P : L.AutomaticPresentation α M) {n : ℕ} (f : L.Functions n) :
    FinDFA (Fin (n + 1) → Option α) :=
  FinDFA.ofRegular (P.isRegular_func f)

/-- Definitional unfolding of `AutomaticPresentation.funcDFA`. -/
theorem funcDFA_def (P : L.AutomaticPresentation α M) {n : ℕ} (f : L.Functions n) :
    P.funcDFA f = FinDFA.ofRegular (P.isRegular_func f) := rfl

@[simp, grind =]
theorem accepts_funcDFA (P : L.AutomaticPresentation α M) {n : ℕ} (f : L.Functions n) :
    (P.funcDFA f).accepts =
      _root_.Language.convolveSet {w : Fin (n + 1) → List α |
        ∃ hw : ∀ i, w i ∈ P.domain,
          Structure.funMap f (fun i : Fin n ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩) =
            P.evalWord ⟨w (Fin.last n), hw (Fin.last n)⟩} :=
  FinDFA.accepts_ofRegular (P.isRegular_func f)

/-- Effective `FinDFA` recognizing the synchronous pullback of an `n`-ary relation symbol `R` under
`P`. -/
noncomputable def relDFA (P : L.AutomaticPresentation α M) {n : ℕ} (R : L.Relations n) :
    FinDFA (Fin n → Option α) :=
  FinDFA.ofRegular (P.isRegular_rel R)

/-- Definitional unfolding of `AutomaticPresentation.relDFA`. -/
theorem relDFA_def (P : L.AutomaticPresentation α M) {n : ℕ} (R : L.Relations n) :
    P.relDFA R = FinDFA.ofRegular (P.isRegular_rel R) := rfl

@[simp, grind =]
theorem accepts_relDFA (P : L.AutomaticPresentation α M) {n : ℕ} (R : L.Relations n) :
    (P.relDFA R).accepts =
      _root_.Language.convolveSet {w : Fin n → List α |
        ∃ hw : ∀ i, w i ∈ P.domain,
          Structure.RelMap R (fun i : Fin n ↦ P.evalWord ⟨w i, hw i⟩)} :=
  FinDFA.accepts_ofRegular (P.isRegular_rel R)

end AutomaticPresentation

namespace InjectiveAutomaticPresentation

variable {L : Language} {α : Type*} {M : Type*} [L.Structure M]

/-- Two injective automatic presentations are equal if they have the same naming domain and agree
pointwise on all domain words. -/
@[ext]
theorem ext {P₁ P₂ : L.InjectiveAutomaticPresentation α M} (hdom : P₁.domain = P₂.domain)
    (heval : ∀ (w : List α) (hw₁ : w ∈ P₁.domain) (hw₂ : w ∈ P₂.domain),
      P₁.evalWord ⟨w, hw₁⟩ = P₂.evalWord ⟨w, hw₂⟩) : P₁ = P₂ := by
  rcases P₁ with ⟨d₁, _, ev₁, _, _, _⟩; rcases P₂ with ⟨d₂, _, ev₂, _, _, _⟩
  subst hdom; congr; exact funext fun ⟨w, hw⟩ ↦ heval w hw hw

/-- Injectivity of the naming map `P.evalWord` of an injective automatic presentation. -/
theorem injective_evalWord (P : L.InjectiveAutomaticPresentation α M) :
    Function.Injective P.evalWord :=
  P.bijective_evalWord.injective

/-- Surjectivity of the naming map `P.evalWord` of an injective automatic presentation. -/
theorem surjective_evalWord (P : L.InjectiveAutomaticPresentation α M) :
    Function.Surjective P.evalWord :=
  P.bijective_evalWord.surjective

@[simp, grind =]
theorem evalWord_eq_iff (P : L.InjectiveAutomaticPresentation α M)
    {u v : {w : List α // w ∈ P.domain}} :
    P.evalWord u = P.evalWord v ↔ u = v :=
  P.injective_evalWord.eq_iff

/-- Every injective automatic presentation is an automatic presentation, with synchronous equality
recognized by the diagonal equality automaton `FinDFA.diagEqConv` on `P.domain`. -/
def toAutomaticPresentation (P : L.InjectiveAutomaticPresentation α M) :
    L.AutomaticPresentation α M where
  domain := P.domain
  isRegular_domain := P.isRegular_domain
  evalWord := P.evalWord
  surjective_evalWord := P.surjective_evalWord
  isRegular_eq := by
    let D := FinDFA.ofRegular P.isRegular_domain
    have hacc : (FinDFA.diagEqConv D).accepts =
        _root_.Language.convolveSet {w : Fin 2 → List α |
          ∃ (h0 : w 0 ∈ P.domain) (h1 : w 1 ∈ P.domain),
            P.evalWord ⟨w 0, h0⟩ = P.evalWord ⟨w 1, h1⟩} := by
      rw [FinDFA.accepts_diagEqConv, FinDFA.accepts_ofRegular]
      congr 1; ext w
      simp only [Set.mem_ofPred_eq, P.evalWord_eq_iff, Subtype.mk.injEq]
      exact ⟨fun ⟨h0, h1, heq⟩ ↦ ⟨h0, h1, heq⟩, fun ⟨h0, h1, heq⟩ ↦ ⟨h0, h1, heq⟩⟩
    exact hacc ▸ (FinDFA.diagEqConv D).isRegular_accepts
  isRegular_func := P.isRegular_func
  isRegular_rel := P.isRegular_rel

/-- Definitional characterization of `InjectiveAutomaticPresentation.toAutomaticPresentation`. -/
theorem toAutomaticPresentation_def (P : L.InjectiveAutomaticPresentation α M) :
    P.toAutomaticPresentation.domain = P.domain ∧
      P.toAutomaticPresentation.evalWord = P.evalWord :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem toAutomaticPresentation_domain (P : L.InjectiveAutomaticPresentation α M) :
    P.toAutomaticPresentation.domain = P.domain := rfl

@[simp, grind =]
theorem toAutomaticPresentation_evalWord (P : L.InjectiveAutomaticPresentation α M) :
    P.toAutomaticPresentation.evalWord = P.evalWord := rfl

end InjectiveAutomaticPresentation

end Presentations

section Invariance

private lemma mem_map_equiv_iff {α β : Type*} (e : α ≃ β) {D : _root_.Language α} {w : List β} :
    w ∈ _root_.Language.map e D ↔ w.map e.symm ∈ D := by
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_,
    fun hw ↦ ⟨w.map e.symm, hw, by simp [List.map_map, Function.comp_def]⟩⟩
  subst h
  have heq : (u.map e).map e.symm = u := by simp [List.map_map, Function.comp_def]
  rw [heq]; exact hu

private lemma isRegular_map_equiv {α β : Type*} (e : α ≃ β) {D : _root_.Language α}
    (hD : D.IsRegular) : (_root_.Language.map e D).IsRegular := by
  obtain ⟨σ, hσ, A, hA⟩ := hD
  refine ⟨σ, hσ, A.comap e.symm, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval_comap, DFA.comap_accept, ← DFA.mem_accepts, hA, mem_map_equiv_iff]

private def paddedTupleEquiv {α β : Type*} (e : α ≃ β) (n : ℕ) :
    (Fin n → Option α) ≃ (Fin n → Option β) where
  toFun c i := (c i).map e
  invFun c i := (c i).map e.symm
  left_inv c := funext fun i ↦ by dsimp; cases c i <;> simp
  right_inv c := funext fun i ↦ by dsimp; cases c i <;> simp

private lemma convolveTuple_map_equiv {α β : Type*} (e : α ≃ β) {n : ℕ} (w : Fin n → List α) :
    List.convolveTuple (fun i ↦ (w i).map e) =
      (List.convolveTuple w).map (paddedTupleEquiv e n) := by
  have hmax : List.tupleMaxLength (fun i ↦ (w i).map e) = List.tupleMaxLength w := by
    simp [List.tupleMaxLength_def]
  rw [List.convolveTuple_def, List.convolveTuple_def, hmax, List.map_map]
  exact List.map_congr_left fun _ _ ↦ funext fun _ ↦ by simp [paddedTupleEquiv]

private lemma isRegular_convolveSet_map_equiv {α β : Type*} (e : α ≃ β) {n : ℕ}
    {S : Set (Fin n → List α)} {T : Set (Fin n → List β)}
    (hST : ∀ w', w' ∈ T ↔ (fun i ↦ (w' i).map e.symm) ∈ S)
    (hS : (_root_.Language.convolveSet S).IsRegular) :
    (_root_.Language.convolveSet T).IsRegular := by
  have heq : _root_.Language.convolveSet T =
      _root_.Language.map (paddedTupleEquiv e n) (_root_.Language.convolveSet S) := by
    ext u
    rw [mem_map_equiv_iff, _root_.Language.mem_convolveSet_iff, _root_.Language.mem_convolveSet_iff]
    constructor
    · rintro ⟨w', hw', rfl⟩
      have hsymm : paddedTupleEquiv e.symm n = (paddedTupleEquiv e n).symm := rfl
      exact ⟨fun i ↦ (w' i).map e.symm, (hST w').mp hw',
        by rw [convolveTuple_map_equiv e.symm w', hsymm]⟩
    · rintro ⟨w, hw, heq⟩
      refine ⟨fun i ↦ (w i).map e,
        (hST _).mpr (by simpa [List.map_map, Function.comp_def] using hw), ?_⟩
      rw [convolveTuple_map_equiv e w]
      apply List.map_injective_iff.mpr (paddedTupleEquiv e n).symm.injective
      simpa [List.map_map, Function.comp_def] using heq
  exact heq ▸ isRegular_map_equiv (paddedTupleEquiv e n) hS

private lemma isRegular_convolveSet_congr {α : Type*} {n : ℕ} {S T : Set (Fin n → List α)}
    (hST : ∀ w, w ∈ T ↔ w ∈ S) (hS : (_root_.Language.convolveSet S).IsRegular) :
    (_root_.Language.convolveSet T).IsRegular :=
  Set.ext hST ▸ hS

namespace AutomaticPresentation

section Reindex

variable {L : Language} {α β γ : Type*} {M : Type*} [L.Structure M]

/-- Membership of `w` in `_root_.Language.map e P.domain` pulls back along `e.symm` to
`P.domain`. -/
theorem mem_domain_map_symm (P : L.AutomaticPresentation α M) {e : α ≃ β} {w : List β}
    (hw : w ∈ _root_.Language.map e P.domain) : w.map e.symm ∈ P.domain :=
  (mem_map_equiv_iff e).mp hw

/-- Transports an automatic presentation `P` of `M` over `α` along an alphabet equivalence
`e : α ≃ β` to an automatic presentation of `M` over `β`. -/
def reindexAlphabet (P : L.AutomaticPresentation α M) (e : α ≃ β) :
    L.AutomaticPresentation β M where
  domain := _root_.Language.map e P.domain
  isRegular_domain := by exact isRegular_map_equiv e P.isRegular_domain
  evalWord u := P.evalWord ⟨u.val.map e.symm, P.mem_domain_map_symm u.property⟩
  surjective_evalWord m := by
    obtain ⟨⟨w, hw⟩, rfl⟩ := P.surjective_evalWord m
    refine ⟨⟨w.map e, (mem_map_equiv_iff e).mpr ?_⟩,
      congrArg P.evalWord (Subtype.ext (by simp [List.map_map, Function.comp_def]))⟩
    have heq : (w.map e).map e.symm = w := by simp [List.map_map, Function.comp_def]
    rw [heq]; exact hw
  isRegular_eq := by
    refine isRegular_convolveSet_map_equiv e (fun w' ↦ ?_) P.isRegular_eq
    simp only [Set.mem_ofPred_eq, mem_map_equiv_iff]
  isRegular_func f := by
    refine isRegular_convolveSet_map_equiv e (fun w' ↦ ?_) (P.isRegular_func f)
    simp only [Set.mem_ofPred_eq, mem_map_equiv_iff]
  isRegular_rel R := by
    refine isRegular_convolveSet_map_equiv e (fun w' ↦ ?_) (P.isRegular_rel R)
    simp only [Set.mem_ofPred_eq, mem_map_equiv_iff]

/-- Definitional characterization of `AutomaticPresentation.reindexAlphabet`. -/
theorem reindexAlphabet_def (P : L.AutomaticPresentation α M) (e : α ≃ β) :
    (P.reindexAlphabet e).domain = _root_.Language.map e P.domain ∧
      ∀ (w : List β) (hw : w ∈ (P.reindexAlphabet e).domain),
        (P.reindexAlphabet e).evalWord ⟨w, hw⟩ =
          P.evalWord ⟨w.map e.symm, P.mem_domain_map_symm hw⟩ :=
  ⟨rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem reindexAlphabet_domain (P : L.AutomaticPresentation α M) (e : α ≃ β) :
    (P.reindexAlphabet e).domain = _root_.Language.map e P.domain := rfl

@[simp, grind =]
theorem reindexAlphabet_evalWord_mk (P : L.AutomaticPresentation α M) (e : α ≃ β)
    (w : List β) (hw : w ∈ _root_.Language.map e P.domain) :
    (P.reindexAlphabet e).evalWord ⟨w, hw⟩ =
      P.evalWord ⟨w.map e.symm, P.mem_domain_map_symm hw⟩ := rfl

@[simp, grind =]
theorem reindexAlphabet_refl (P : L.AutomaticPresentation α M) :
    P.reindexAlphabet (_root_.Equiv.refl α) = P :=
  ext (_root_.Language.map_id P.domain) fun _ _ _ ↦ congrArg P.evalWord (Subtype.ext (by simp))

@[simp, grind =]
theorem reindexAlphabet_trans (P : L.AutomaticPresentation α M) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (P.reindexAlphabet e₁).reindexAlphabet e₂ = P.reindexAlphabet (e₁.trans e₂) :=
  ext (by simp [Function.comp_def]) fun _ _ _ ↦
    congrArg P.evalWord (Subtype.ext (by simp [List.map_map, Function.comp_def]))

end Reindex

section MapEquiv

variable {L : Language} {α : Type*} {M : Type*} [L.Structure M]

/-- Transports an automatic presentation `P` of `M` along a first-order isomorphism `ϕ : M ≃[L] N`
to an automatic presentation of `N` over the same alphabet. -/
def mapEquiv (P : L.AutomaticPresentation α M) {N : Type*} [L.Structure N] (ϕ : M ≃[L] N) :
    L.AutomaticPresentation α N where
  domain := P.domain
  isRegular_domain := P.isRegular_domain
  evalWord u := ϕ (P.evalWord u)
  surjective_evalWord := ϕ.surjective.comp P.surjective_evalWord
  isRegular_eq := by
    refine isRegular_convolveSet_congr (fun w ↦ ?_) P.isRegular_eq
    simp only [Set.mem_ofPred_eq, ϕ.injective.eq_iff]
  isRegular_func f := by
    refine isRegular_convolveSet_congr (fun w ↦ exists_congr fun hw ↦ ?_) (P.isRegular_func f)
    change Structure.funMap f (ϕ ∘ fun i ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩) =
      ϕ (P.evalWord ⟨w (Fin.last _), hw (Fin.last _)⟩) ↔ _
    rw [← ϕ.map_fun, ϕ.injective.eq_iff]
  isRegular_rel R := by
    refine isRegular_convolveSet_congr (fun w ↦ exists_congr fun hw ↦ ?_) (P.isRegular_rel R)
    exact ϕ.map_rel R _

/-- Definitional characterization of `AutomaticPresentation.mapEquiv`. -/
theorem mapEquiv_def (P : L.AutomaticPresentation α M) {N : Type*} [L.Structure N]
    (ϕ : M ≃[L] N) :
    (P.mapEquiv ϕ).domain = P.domain ∧ (P.mapEquiv ϕ).evalWord = fun u ↦ ϕ (P.evalWord u) :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem mapEquiv_domain (P : L.AutomaticPresentation α M) {N : Type*} [L.Structure N]
    (ϕ : M ≃[L] N) : (P.mapEquiv ϕ).domain = P.domain := rfl

@[simp, grind =]
theorem mapEquiv_evalWord (P : L.AutomaticPresentation α M) {N : Type*} [L.Structure N]
    (ϕ : M ≃[L] N) (u : {w : List α // w ∈ P.domain}) :
    (P.mapEquiv ϕ).evalWord u = ϕ (P.evalWord u) := rfl

@[simp, grind =]
theorem mapEquiv_refl (P : L.AutomaticPresentation α M) : P.mapEquiv (Equiv.refl L M) = P :=
  ext rfl fun _ _ _ ↦ by simp

@[simp, grind =]
theorem mapEquiv_comp (P : L.AutomaticPresentation α M) {N K : Type*}
    [L.Structure N] [L.Structure K] (ϕ₁ : M ≃[L] N) (ϕ₂ : N ≃[L] K) :
    (P.mapEquiv ϕ₁).mapEquiv ϕ₂ = P.mapEquiv (ϕ₂.comp ϕ₁) :=
  ext rfl fun _ _ _ ↦ rfl

end MapEquiv

end AutomaticPresentation

namespace InjectiveAutomaticPresentation

section Reindex

variable {L : Language} {α β γ : Type*} {M : Type*} [L.Structure M]

/-- Membership of `w` in `_root_.Language.map e P.domain` pulls back along `e.symm` to
`P.domain`. -/
theorem mem_domain_map_symm (P : L.InjectiveAutomaticPresentation α M) {e : α ≃ β} {w : List β}
    (hw : w ∈ _root_.Language.map e P.domain) : w.map e.symm ∈ P.domain :=
  (mem_map_equiv_iff e).mp hw

/-- Transports an injective automatic presentation `P` of `M` over `α` along an alphabet equivalence
`e : α ≃ β` to an injective automatic presentation of `M` over `β`. -/
def reindexAlphabet (P : L.InjectiveAutomaticPresentation α M) (e : α ≃ β) :
    L.InjectiveAutomaticPresentation β M where
  domain := _root_.Language.map e P.domain
  isRegular_domain := (P.toAutomaticPresentation.reindexAlphabet e).isRegular_domain
  evalWord u := P.evalWord ⟨u.val.map e.symm, P.mem_domain_map_symm u.property⟩
  bijective_evalWord := by
    refine ⟨fun u₁ u₂ h ↦ ?_, (P.toAutomaticPresentation.reindexAlphabet e).surjective_evalWord⟩
    have hmap : u₁.val.map e.symm = u₂.val.map e.symm :=
        congrArg Subtype.val (P.injective_evalWord h)
    exact Subtype.ext (List.map_injective_iff.mpr e.symm.injective hmap)
  isRegular_func := (P.toAutomaticPresentation.reindexAlphabet e).isRegular_func
  isRegular_rel := (P.toAutomaticPresentation.reindexAlphabet e).isRegular_rel

/-- Definitional characterization of `InjectiveAutomaticPresentation.reindexAlphabet`. -/
theorem reindexAlphabet_def (P : L.InjectiveAutomaticPresentation α M) (e : α ≃ β) :
    (P.reindexAlphabet e).domain = _root_.Language.map e P.domain ∧
      ∀ (w : List β) (hw : w ∈ (P.reindexAlphabet e).domain),
        (P.reindexAlphabet e).evalWord ⟨w, hw⟩ =
          P.evalWord ⟨w.map e.symm, P.mem_domain_map_symm hw⟩ :=
  ⟨rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem reindexAlphabet_domain (P : L.InjectiveAutomaticPresentation α M) (e : α ≃ β) :
    (P.reindexAlphabet e).domain = _root_.Language.map e P.domain := rfl

@[simp, grind =]
theorem reindexAlphabet_evalWord_mk (P : L.InjectiveAutomaticPresentation α M) (e : α ≃ β)
    (w : List β) (hw : w ∈ _root_.Language.map e P.domain) :
    (P.reindexAlphabet e).evalWord ⟨w, hw⟩ =
      P.evalWord ⟨w.map e.symm, P.mem_domain_map_symm hw⟩ := rfl

@[simp, grind =]
theorem toAutomaticPresentation_reindexAlphabet (P : L.InjectiveAutomaticPresentation α M)
    (e : α ≃ β) :
    (P.reindexAlphabet e).toAutomaticPresentation =
      P.toAutomaticPresentation.reindexAlphabet e :=
  AutomaticPresentation.ext rfl fun _ _ _ ↦ rfl

@[simp, grind =]
theorem reindexAlphabet_refl (P : L.InjectiveAutomaticPresentation α M) :
    P.reindexAlphabet (_root_.Equiv.refl α) = P :=
  ext (_root_.Language.map_id P.domain) fun _ _ _ ↦ congrArg P.evalWord (Subtype.ext (by simp))

@[simp, grind =]
theorem reindexAlphabet_trans (P : L.InjectiveAutomaticPresentation α M)
    (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (P.reindexAlphabet e₁).reindexAlphabet e₂ = P.reindexAlphabet (e₁.trans e₂) :=
  ext (by simp [Function.comp_def]) fun _ _ _ ↦
    congrArg P.evalWord (Subtype.ext (by simp [List.map_map, Function.comp_def]))

end Reindex

section MapEquiv

variable {L : Language} {α : Type*} {M : Type*} [L.Structure M]

/-- Transports an injective automatic presentation `P` of `M` along a first-order isomorphism
`ϕ : M ≃[L] N` to an injective automatic presentation of `N` over the same alphabet. -/
def mapEquiv (P : L.InjectiveAutomaticPresentation α M) {N : Type*} [L.Structure N]
    (ϕ : M ≃[L] N) : L.InjectiveAutomaticPresentation α N where
  domain := P.domain
  isRegular_domain := P.isRegular_domain
  evalWord u := ϕ (P.evalWord u)
  bijective_evalWord := ϕ.bijective.comp P.bijective_evalWord
  isRegular_func := (P.toAutomaticPresentation.mapEquiv ϕ).isRegular_func
  isRegular_rel := (P.toAutomaticPresentation.mapEquiv ϕ).isRegular_rel

/-- Definitional characterization of `InjectiveAutomaticPresentation.mapEquiv`. -/
theorem mapEquiv_def (P : L.InjectiveAutomaticPresentation α M) {N : Type*} [L.Structure N]
    (ϕ : M ≃[L] N) :
    (P.mapEquiv ϕ).domain = P.domain ∧ (P.mapEquiv ϕ).evalWord = fun u ↦ ϕ (P.evalWord u) :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem mapEquiv_domain (P : L.InjectiveAutomaticPresentation α M) {N : Type*} [L.Structure N]
    (ϕ : M ≃[L] N) : (P.mapEquiv ϕ).domain = P.domain := rfl

@[simp, grind =]
theorem mapEquiv_evalWord (P : L.InjectiveAutomaticPresentation α M) {N : Type*} [L.Structure N]
    (ϕ : M ≃[L] N) (u : {w : List α // w ∈ P.domain}) :
    (P.mapEquiv ϕ).evalWord u = ϕ (P.evalWord u) := rfl

@[simp, grind =]
theorem toAutomaticPresentation_mapEquiv (P : L.InjectiveAutomaticPresentation α M)
    {N : Type*} [L.Structure N] (ϕ : M ≃[L] N) :
    (P.mapEquiv ϕ).toAutomaticPresentation = P.toAutomaticPresentation.mapEquiv ϕ :=
  AutomaticPresentation.ext rfl fun _ _ _ ↦ rfl

@[simp, grind =]
theorem mapEquiv_refl (P : L.InjectiveAutomaticPresentation α M) :
    P.mapEquiv (Equiv.refl L M) = P :=
  ext rfl fun _ _ _ ↦ by simp

@[simp, grind =]
theorem mapEquiv_comp (P : L.InjectiveAutomaticPresentation α M) {N K : Type*}
    [L.Structure N] [L.Structure K] (ϕ₁ : M ≃[L] N) (ϕ₂ : N ≃[L] K) :
    (P.mapEquiv ϕ₁).mapEquiv ϕ₂ = P.mapEquiv (ϕ₂.comp ϕ₁) :=
  ext rfl fun _ _ _ ↦ rfl

end MapEquiv

end InjectiveAutomaticPresentation

end Invariance

section AutomaticStructures

/-- A first-order `L`-structure `M` is automatic if it admits an automatic presentation over some
canonical finite alphabet `Fin k`. -/
def IsAutomaticStructure (L : Language) (M : Type*) [L.Structure M] : Prop :=
  ∃ k : ℕ, Nonempty (L.AutomaticPresentation (Fin k) M)

/-- Definitional unfolding of `FirstOrder.Language.IsAutomaticStructure`. -/
theorem isAutomaticStructure_def (L : Language) (M : Type*) [L.Structure M] :
    L.IsAutomaticStructure M = ∃ k : ℕ, Nonempty (L.AutomaticPresentation (Fin k) M) := rfl

@[simp, grind =]
theorem isAutomaticStructure_iff {L : Language} {M : Type*} [L.Structure M] :
    L.IsAutomaticStructure M ↔ ∃ k : ℕ, Nonempty (L.AutomaticPresentation (Fin k) M) := Iff.rfl

/-- A first-order `L`-structure `M` is injective-automatic if it admits an injective automatic
presentation over some canonical finite alphabet `Fin k`. -/
def IsInjectiveAutomaticStructure (L : Language) (M : Type*) [L.Structure M] : Prop :=
  ∃ k : ℕ, Nonempty (L.InjectiveAutomaticPresentation (Fin k) M)

/-- Definitional unfolding of `FirstOrder.Language.IsInjectiveAutomaticStructure`. -/
theorem isInjectiveAutomaticStructure_def (L : Language) (M : Type*) [L.Structure M] :
    L.IsInjectiveAutomaticStructure M =
      ∃ k : ℕ, Nonempty (L.InjectiveAutomaticPresentation (Fin k) M) := rfl

@[simp, grind =]
theorem isInjectiveAutomaticStructure_iff {L : Language} {M : Type*} [L.Structure M] :
    L.IsInjectiveAutomaticStructure M ↔
      ∃ k : ℕ, Nonempty (L.InjectiveAutomaticPresentation (Fin k) M) := Iff.rfl

/-- Every injective-automatic `L`-structure is automatic. -/
theorem IsInjectiveAutomaticStructure.isAutomaticStructure {L : Language} {M : Type*}
    [L.Structure M] (h : L.IsInjectiveAutomaticStructure M) : L.IsAutomaticStructure M := by
  obtain ⟨k, ⟨P⟩⟩ := h; exact ⟨k, ⟨P.toAutomaticPresentation⟩⟩

/-- Any automatic presentation of `M` over a finite alphabet `α` witnesses
`L.IsAutomaticStructure M`. -/
theorem AutomaticPresentation.isAutomaticStructure {L : Language} {α : Type*} [Finite α]
    {M : Type*} [L.Structure M] (P : L.AutomaticPresentation α M) :
    L.IsAutomaticStructure M := by
  let _ := Fintype.ofFinite α
  exact ⟨Fintype.card α, ⟨P.reindexAlphabet (Fintype.equivFin α)⟩⟩

/-- Any injective automatic presentation of `M` over a finite alphabet `α` witnesses
`L.IsInjectiveAutomaticStructure M`. -/
theorem InjectiveAutomaticPresentation.isInjectiveAutomaticStructure {L : Language} {α : Type*}
    [Finite α] {M : Type*} [L.Structure M] (P : L.InjectiveAutomaticPresentation α M) :
    L.IsInjectiveAutomaticStructure M := by
  let _ := Fintype.ofFinite α
  exact ⟨Fintype.card α, ⟨P.reindexAlphabet (Fintype.equivFin α)⟩⟩

/-- Any injective automatic presentation of `M` over a finite alphabet `α` also witnesses
`L.IsAutomaticStructure M`. -/
theorem InjectiveAutomaticPresentation.isAutomaticStructure {L : Language} {α : Type*}
    [Finite α] {M : Type*} [L.Structure M] (P : L.InjectiveAutomaticPresentation α M) :
    L.IsAutomaticStructure M :=
  P.isInjectiveAutomaticStructure.isAutomaticStructure

/-- Universe-polymorphic finite-alphabet characterization of `L.IsAutomaticStructure M`: `M` is
automatic if and only if it admits an automatic presentation over some `Fintype` alphabet in
`Type v`. -/
theorem isAutomaticStructure_iff_exists_fintype.{v} {L : Language} {M : Type*} [L.Structure M] :
    L.IsAutomaticStructure M ↔
      ∃ (α : Type v) (_ : Fintype α), Nonempty (L.AutomaticPresentation α M) :=
  ⟨fun ⟨k, ⟨P⟩⟩ ↦ ⟨ULift.{v} (Fin k), inferInstance, ⟨P.reindexAlphabet _root_.Equiv.ulift.symm⟩⟩,
   fun ⟨α, hα, ⟨P⟩⟩ ↦ by let _ : Fintype α := hα; exact P.isAutomaticStructure⟩

/-- Universe-polymorphic finite-alphabet characterization of `L.IsInjectiveAutomaticStructure M`:
`M` is injective-automatic if and only if it admits an injective automatic presentation over some
`Fintype` alphabet in `Type v`. -/
theorem isInjectiveAutomaticStructure_iff_exists_fintype.{v} {L : Language} {M : Type*}
    [L.Structure M] :
    L.IsInjectiveAutomaticStructure M ↔
      ∃ (α : Type v) (_ : Fintype α), Nonempty (L.InjectiveAutomaticPresentation α M) :=
  ⟨fun ⟨k, ⟨P⟩⟩ ↦ ⟨ULift.{v} (Fin k), inferInstance, ⟨P.reindexAlphabet _root_.Equiv.ulift.symm⟩⟩,
   fun ⟨α, hα, ⟨P⟩⟩ ↦ by let _ : Fintype α := hα; exact P.isInjectiveAutomaticStructure⟩

/-- Automaticity of `L`-structures is invariant under first-order `L`-isomorphisms. -/
theorem IsAutomaticStructure.congr_equiv {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (ϕ : M ≃[L] N) :
    L.IsAutomaticStructure M ↔ L.IsAutomaticStructure N :=
  ⟨fun ⟨k, ⟨P⟩⟩ ↦ ⟨k, ⟨P.mapEquiv ϕ⟩⟩, fun ⟨k, ⟨P⟩⟩ ↦ ⟨k, ⟨P.mapEquiv ϕ.symm⟩⟩⟩

/-- Injective automaticity of `L`-structures is invariant under first-order `L`-isomorphisms. -/
theorem IsInjectiveAutomaticStructure.congr_equiv {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (ϕ : M ≃[L] N) :
    L.IsInjectiveAutomaticStructure M ↔ L.IsInjectiveAutomaticStructure N :=
  ⟨fun ⟨k, ⟨P⟩⟩ ↦ ⟨k, ⟨P.mapEquiv ϕ⟩⟩, fun ⟨k, ⟨P⟩⟩ ↦ ⟨k, ⟨P.mapEquiv ϕ.symm⟩⟩⟩

end AutomaticStructures

section FiniteStructures

private def singletonSetLang {γ : Type*} (A : Set γ) : _root_.Language γ :=
  {w : List γ | ∃ c ∈ A, w = [c]}

private lemma mem_singletonSetLang_iff {γ : Type*} {A : Set γ} {w : List γ} :
    w ∈ singletonSetLang A ↔ ∃ c ∈ A, w = [c] := Iff.rfl

private noncomputable def singletonSetDFA {γ : Type*} (A : Set γ) : DFA γ (Fin 3) where
  step q c := by classical exact if q = 0 then (if c ∈ A then 1 else 2) else 2
  start := 0
  accept := {1}

private lemma evalFrom_singletonSetDFA_two {γ : Type*} (A : Set γ) (u : List γ) :
    (singletonSetDFA A).evalFrom 2 u = 2 := by
  induction u with
  | nil => rfl
  | cons c _ ih =>
    have hstep : (singletonSetDFA A).step 2 c = 2 := by simp [singletonSetDFA]
    rw [DFA.evalFrom_cons, hstep]; exact ih

private lemma isRegular_singletonSetLang {γ : Type*} (A : Set γ) :
    (singletonSetLang A).IsRegular := by
  refine ⟨Fin 3, inferInstance, singletonSetDFA A, ?_⟩
  ext w; rw [DFA.mem_accepts, mem_singletonSetLang_iff]
  rcases w with _ | ⟨c, _ | ⟨d, u⟩⟩
  · simp [singletonSetDFA, DFA.eval]
  · classical
    simp only [DFA.eval, DFA.evalFrom_singleton, singletonSetDFA, ↓reduceIte,
      Set.mem_singleton_iff, List.cons.injEq, and_true, exists_eq_right']
    by_cases hc : c ∈ A <;> simp [hc]
  · have hstep2 :
        (singletonSetDFA A).step ((singletonSetDFA A).step (singletonSetDFA A).start c) d = 2 := by
      classical by_cases hc : c ∈ A <;> simp [singletonSetDFA, hc]
    change (singletonSetDFA A).evalFrom
        ((singletonSetDFA A).step ((singletonSetDFA A).step (singletonSetDFA A).start c) d) u ∈
      ({1} : Set (Fin 3)) ↔ ∃ a ∈ A, c :: d :: u = [a]
    rw [hstep2, evalFrom_singletonSetDFA_two]; simp

private def nilDFA (γ : Type*) : DFA γ (Fin 2) := ⟨fun _ _ ↦ 1, 0, {0}⟩

private lemma evalFrom_nilDFA_one {γ : Type*} (u : List γ) : (nilDFA γ).evalFrom 1 u = 1 := by
  induction u with | nil => rfl | cons _ _ ih => exact ih

private lemma isRegular_one (γ : Type*) : (1 : _root_.Language γ).IsRegular := by
  refine ⟨Fin 2, inferInstance, nilDFA γ, ?_⟩
  ext w; rw [DFA.mem_accepts, _root_.Language.mem_one]
  rcases w with _ | ⟨c, u⟩
  · simp [nilDFA, DFA.eval]
  · change (nilDFA γ).evalFrom 1 u ∈ ({0} : Set (Fin 2)) ↔ c :: u = []
    rw [evalFrom_nilDFA_one]; simp

private lemma isRegular_convolveSet_fin_zero {γ : Type*} {S : Set (Fin 0 → List γ)}
    (hconst : (∀ w, w ∈ S) ∨ (∀ w, w ∉ S)) :
    (_root_.Language.convolveSet S).IsRegular := by
  rcases hconst with hall | hnone
  · have heq : _root_.Language.convolveSet S = 1 := by
      ext u; rw [_root_.Language.mem_convolveSet_iff, _root_.Language.mem_one]
      exact ⟨fun ⟨w, _, h⟩ ↦ h.symm.trans (List.convolveTuple_zero w),
        fun h ↦ ⟨Fin.elim0, hall Fin.elim0, h ▸ List.convolveTuple_zero _⟩⟩
    exact heq ▸ isRegular_one (Fin 0 → Option γ)
  · have heq : _root_.Language.convolveSet S = (FinDFA.emptyLang (Fin 0 → Option γ)).accepts := by
      ext u; rw [FinDFA.accepts_emptyLang, _root_.Language.mem_convolveSet_iff]
      simp only [_root_.Language.notMem_zero, iff_false]
      exact fun ⟨w, hw, _⟩ ↦ hnone w hw
    exact heq ▸ (FinDFA.emptyLang (Fin 0 → Option γ)).isRegular_accepts

private lemma convolveTuple_of_length_eq_one {γ : Type*} {m : ℕ} {w : Fin (m + 1) → List γ}
    (hw : ∀ i, (w i).length = 1) :
    List.convolveTuple w = [fun i ↦ some ((w i)[0]'(by rw [hw i]; exact Nat.one_pos))] := by
  have hmax : List.tupleMaxLength w = 1 :=
    le_antisymm (List.tupleMaxLength_le_iff.mpr fun i ↦ (hw i).le)
      (by simpa [hw 0] using List.le_tupleMaxLength w 0)
  rw [List.convolveTuple_def, hmax]
  change [fun i ↦ (w i)[0]?] = _
  exact congrArg List.singleton (funext fun i ↦
    List.getElem?_eq_getElem (by rw [hw i]; exact Nat.one_pos))

private lemma isRegular_convolveSet_length_one_succ {γ : Type*} {m : ℕ}
    (S : (Fin (m + 1) → γ) → Prop) :
    (_root_.Language.convolveSet {w : Fin (m + 1) → List γ |
      ∃ hw : ∀ i, (w i).length = 1,
        S (fun i ↦ (w i)[0]'(by rw [hw i]; exact Nat.one_pos))}).IsRegular := by
  let A : Set (Fin (m + 1) → Option γ) := {c | ∃ x, S x ∧ c = fun i ↦ some (x i)}
  have heq :
      _root_.Language.convolveSet {w : Fin (m + 1) → List γ |
        ∃ hw : ∀ i, (w i).length = 1,
          S (fun i ↦ (w i)[0]'(by rw [hw i]; exact Nat.one_pos))} = singletonSetLang A := by
    ext u; rw [_root_.Language.mem_convolveSet_iff, mem_singletonSetLang_iff]
    exact ⟨fun ⟨w, ⟨hw, hS⟩, h⟩ ↦
        ⟨_, ⟨_, hS, rfl⟩, h.symm.trans (convolveTuple_of_length_eq_one hw)⟩,
      fun ⟨_, ⟨x, hSx, rfl⟩, h⟩ ↦ ⟨fun i ↦ [x i], ⟨fun _ ↦ rfl, hSx⟩,
        (convolveTuple_of_length_eq_one fun _ ↦ rfl).trans h.symm⟩⟩
  exact heq ▸ isRegular_singletonSetLang A

/-- Canonical injective presentation of any `L`-structure `M` over the alphabet `M` itself, naming
each element `m : M` by its length-`1` word `[m]` (which is an automatic presentation whenever `M`
is finite). -/
noncomputable def InjectiveAutomaticPresentation.ofSelfAlphabet (L : Language) (M : Type*)
    [L.Structure M] : L.InjectiveAutomaticPresentation M M where
  domain := {w : List M | w.length = 1}
  isRegular_domain := by
    have hdom : ({w : List M | w.length = 1} : _root_.Language M) =
        singletonSetLang (Set.univ : Set M) := by
      ext w; change w.length = 1 ↔ w ∈ singletonSetLang (Set.univ : Set M)
      rw [mem_singletonSetLang_iff]; simp [List.length_eq_one_iff]
    exact hdom ▸ isRegular_singletonSetLang (Set.univ : Set M)
  evalWord u := u.val[0]'(by have h : u.val.length = 1 := u.property; omega)
  bijective_evalWord := by
    refine ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h ↦ ?_, fun m ↦ ⟨⟨[m], rfl⟩, rfl⟩⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show w₁.length = 1 from hw₁)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show w₂.length = 1 from hw₂)
    cases h; rfl
  isRegular_func {n} f := by
    exact isRegular_convolveSet_length_one_succ fun x ↦
      Structure.funMap f (fun i : Fin n ↦ x i.castSucc) = x (Fin.last n)
  isRegular_rel {n} R := by
    cases n with
    | zero =>
      refine isRegular_convolveSet_fin_zero ?_
      let e0 : Fin 0 → M := Fin.elim0
      by_cases hR : Structure.RelMap R e0
      · refine Or.inl fun w ↦ ⟨fun i ↦ Fin.elim0 i, ?_⟩
        have hfun : (fun i : Fin 0 ↦ (w i)[0]'(Fin.elim0 i)) = e0 := funext fun i ↦ Fin.elim0 i
        rw [hfun]; exact hR
      · refine Or.inr fun w ⟨hw, hRw⟩ ↦ hR ?_
        have hfun : (fun i : Fin 0 ↦
            (w i)[0]'(by have h : (w i).length = 1 := hw i; omega)) = e0 :=
          funext fun i ↦ Fin.elim0 i
        rwa [← hfun]
    | succ _ => exact isRegular_convolveSet_length_one_succ fun x ↦ Structure.RelMap R x

@[simp, grind =]
theorem InjectiveAutomaticPresentation.ofSelfAlphabet_domain (L : Language) (M : Type*)
    [L.Structure M] :
    (InjectiveAutomaticPresentation.ofSelfAlphabet L M).domain = {w : List M | w.length = 1} := rfl

@[simp, grind =]
theorem InjectiveAutomaticPresentation.ofSelfAlphabet_evalWord_singleton (L : Language) (M : Type*)
    [L.Structure M] (m : M) :
    (InjectiveAutomaticPresentation.ofSelfAlphabet L M).evalWord ⟨[m], rfl⟩ = m := rfl

/-- Canonical presentation of any `L`-structure `M` over the alphabet `M` via length-`1` words. -/
noncomputable def AutomaticPresentation.ofSelfAlphabet (L : Language) (M : Type*)
    [L.Structure M] : L.AutomaticPresentation M M :=
  (InjectiveAutomaticPresentation.ofSelfAlphabet L M).toAutomaticPresentation

/-- Definitional unfolding of `AutomaticPresentation.ofSelfAlphabet`. -/
theorem AutomaticPresentation.ofSelfAlphabet_def (L : Language) (M : Type*)
    [L.Structure M] :
    AutomaticPresentation.ofSelfAlphabet L M =
      (InjectiveAutomaticPresentation.ofSelfAlphabet L M).toAutomaticPresentation := rfl

@[simp, grind =]
theorem AutomaticPresentation.ofSelfAlphabet_domain (L : Language) (M : Type*)
    [L.Structure M] :
    (AutomaticPresentation.ofSelfAlphabet L M).domain = {w : List M | w.length = 1} := rfl

@[simp, grind =]
theorem AutomaticPresentation.ofSelfAlphabet_evalWord_singleton (L : Language) (M : Type*)
    [L.Structure M] (m : M) :
    (AutomaticPresentation.ofSelfAlphabet L M).evalWord ⟨[m], rfl⟩ = m := rfl

/-- Every finite `L`-structure is injective-automatic. -/
theorem isInjectiveAutomaticStructure_of_fintype (L : Language) (M : Type*)
    [Finite M] [L.Structure M] : L.IsInjectiveAutomaticStructure M :=
  (InjectiveAutomaticPresentation.ofSelfAlphabet L M).isInjectiveAutomaticStructure

/-- Every finite `L`-structure is automatic. -/
theorem isAutomaticStructure_of_fintype (L : Language) (M : Type*)
    [Finite M] [L.Structure M] : L.IsAutomaticStructure M :=
  (isInjectiveAutomaticStructure_of_fintype L M).isAutomaticStructure

end FiniteStructures

end FirstOrder.Language
