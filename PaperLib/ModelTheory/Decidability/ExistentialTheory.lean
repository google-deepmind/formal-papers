module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.ModelTheory.Complexity

import Mathlib.Computability.Halting

/-!
# Existential Theories and Existential Decidability

This module defines the existential theory `L.existentialTheory M` of an `L`-structure `M`—the set
of existential sentences (`BoundedFormula.IsExistential`) satisfied by `M`—together with effective
decidability and undecidability predicates (`IsExistentiallyDecidable`,
`IsExistentiallyUndecidable`) over computable languages `ComputableLanguage L`.

We establish computability of the syntactic Gödel-code predicates for quantifier-free formulas,
existential bounded formulas, and existential sentences; prove invariance of existential theories
and existential decidability under isomorphisms and elementary equivalence; show that decidability
of the complete theory of a nonempty structure implies existential decidability (so existential
undecidability implies undecidability of the complete theory); provide many-one computable
reduction criteria for existential decidability and undecidability; and construct non-vacuity and
separation witnesses.

## Main declarations

- `FirstOrder.Language.existentialTheory`, `FirstOrder.Language.mem_existentialTheory_iff`,
  `FirstOrder.Language.existentialTheory_subset_completeTheory`,
  `FirstOrder.Language.models_existentialTheory`.
- `FirstOrder.Language.Embedding.existentialTheory_subset`,
  `FirstOrder.Language.Equiv.existentialTheory_eq`,
  `FirstOrder.Language.ElementarilyEquivalent.existentialTheory_eq`.
- `FirstOrder.Language.IsExistentiallyDecidable`,
  `FirstOrder.Language.IsExistentiallyUndecidable`, and invariance under `≃[L]` and `≡[L]`.
- `FirstOrder.Language.isQFBoundedFormulaCode`,
  `FirstOrder.Language.isExistentialBoundedFormulaCode`,
  `FirstOrder.Language.isExistentialSentenceCode`, and their `ComputablePred` witnesses.
- `FirstOrder.Language.Theory.IsDecidable.isExistentiallyDecidable`,
  `FirstOrder.Language.IsExistentiallyUndecidable.isUndecidable_completeTheory`.
- `FirstOrder.Language.IsExistentiallyDecidable.of_computable_reduction`,
  `FirstOrder.Language.IsExistentiallyUndecidable.of_computable_reduction`.
- `FirstOrder.Language.isExistentiallyDecidable_subsingleton`,
  `FirstOrder.Language.isExistentiallyDecidable_punit`,
  `FirstOrder.Language.exists_nontrivial_isExistentiallyUndecidable`.

- `def:ext_existential_theory`, `prop:ext_preservation`, `def:ext_existential_decidable`,
  `thm:ext_syntactic_codes_computable`, `thm:ext_complete_to_existential`,
  `thm:ext_computable_reduction`, `prop:ext_subsingleton_decidable` (cf. Hodges, *Model Theory*,
  Cambridge University Press, 1993, §2.4; Marker, *Model Theory: An Introduction*, Springer, 2002,
  §2.1).

## References

* Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete
  subgroups*, arXiv:2408.13900 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Existential Theory of a Structure -/

section ExistentialTheory

variable {L : Language.{u, v}}

/-- The *existential theory* of an `L`-structure `M` is the set of existential `L`-sentences
satisfied by `M`. -/
def existentialTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] : L.Theory :=
  {σ : L.Sentence | σ.IsExistential ∧ M ⊨ σ}

theorem existentialTheory_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.existentialTheory M = {σ : L.Sentence | σ.IsExistential ∧ M ⊨ σ} := by rfl

@[simp, grind =]
theorem mem_existentialTheory_iff {M : Type w} [L.Structure M] {σ : L.Sentence} :
    σ ∈ L.existentialTheory M ↔ σ.IsExistential ∧ M ⊨ σ := Iff.rfl

/-- The existential theory of `M` is contained in the complete theory of `M`. -/
theorem existentialTheory_subset_completeTheory (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : L.existentialTheory M ⊆ L.completeTheory M :=
  fun _ hσ ↦ mem_completeTheory.mpr hσ.2

/-- Every `L`-structure `M` models its own existential theory. -/
theorem models_existentialTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    M ⊨ L.existentialTheory M :=
  (Theory.model_iff (L.existentialTheory M)).mpr fun _ hσ ↦ hσ.2

/-- First-order embeddings preserve existential sentences upward: if `M ↪[L] N`, then
`L.existentialTheory M ⊆ L.existentialTheory N`. -/
theorem Embedding.existentialTheory_subset {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    L.existentialTheory M ⊆ L.existentialTheory N := by
  intro σ ⟨hex, hM⟩
  refine ⟨hex, ?_⟩
  have hM' : BoundedFormula.Realize σ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) := by
    simpa [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using hM
  have hN := hex.realize_embedding f (v := (Empty.elim : Empty → M))
    (xs := (Fin.elim0 : Fin 0 → M)) hM'
  simpa [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (f ∘ (Empty.elim : Empty → M)) (default : Empty → N),
    Subsingleton.elim (f ∘ (Fin.elim0 : Fin 0 → M)) (default : Fin 0 → N)] using hN

/-- Isomorphic `L`-structures have identical existential theories. -/
theorem Equiv.existentialTheory_eq {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    L.existentialTheory M = L.existentialTheory N :=
  Set.Subset.antisymm e.toEmbedding.existentialTheory_subset
    e.symm.toEmbedding.existentialTheory_subset

/-- Elementarily equivalent `L`-structures have identical existential theories. -/
theorem ElementarilyEquivalent.existentialTheory_eq {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (h : ElementarilyEquivalent L M N) :
    L.existentialTheory M = L.existentialTheory N := by
  ext σ
  simp only [mem_existentialTheory_iff, h.realize_sentence]

end ExistentialTheory

/-! ### 2. Existential Decidability and Undecidability -/

section ExistentialDecidability

/-- An `L`-structure `M` over a computable language `L` is *existentially decidable* if the set of
Gödel codes of sentences in `L.existentialTheory M` is computable. -/
def IsExistentiallyDecidable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type w) [L.Structure M] : Prop :=
  ComputablePred (L.theoryCodes (L.existentialTheory M))

theorem isExistentiallyDecidable_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type w) [L.Structure M] :
    L.IsExistentiallyDecidable M = ComputablePred (L.theoryCodes (L.existentialTheory M)) := by
  rfl

@[simp, grind =]
theorem isExistentiallyDecidable_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] :
    L.IsExistentiallyDecidable M ↔ ComputablePred (L.theoryCodes (L.existentialTheory M)) :=
  Iff.rfl

/-- An `L`-structure `M` over a computable language `L` is *existentially undecidable* if its
existential theory is not decidable. -/
def IsExistentiallyUndecidable (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type w) [L.Structure M] : Prop :=
  ¬ L.IsExistentiallyDecidable M

theorem isExistentiallyUndecidable_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type w) [L.Structure M] :
    L.IsExistentiallyUndecidable M = ¬ L.IsExistentiallyDecidable M := by rfl

@[simp, grind =]
theorem isExistentiallyUndecidable_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] :
    L.IsExistentiallyUndecidable M ↔ ¬ L.IsExistentiallyDecidable M := Iff.rfl

/-- Elementarily equivalent structures have the same existential decidability. -/
theorem ElementarilyEquivalent.isExistentiallyDecidable_iff {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (h : ElementarilyEquivalent L M N) :
    L.IsExistentiallyDecidable M ↔ L.IsExistentiallyDecidable N := by
  simp only [Language.isExistentiallyDecidable_iff, h.existentialTheory_eq]

/-- Elementarily equivalent structures have the same existential undecidability. -/
theorem ElementarilyEquivalent.isExistentiallyUndecidable_iff {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (h : ElementarilyEquivalent L M N) :
    L.IsExistentiallyUndecidable M ↔ L.IsExistentiallyUndecidable N :=
  not_congr h.isExistentiallyDecidable_iff

/-- Isomorphic structures have the same existential decidability. -/
theorem Equiv.isExistentiallyDecidable_iff {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : L.IsExistentiallyDecidable M ↔ L.IsExistentiallyDecidable N := by
  simp only [Language.isExistentiallyDecidable_iff, e.existentialTheory_eq]

/-- Isomorphic structures have the same existential undecidability. -/
theorem Equiv.isExistentiallyUndecidable_iff {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : L.IsExistentiallyUndecidable M ↔ L.IsExistentiallyUndecidable N :=
  not_congr e.isExistentiallyDecidable_iff

end ExistentialDecidability

/-! ### 3. Effective Recognition of Quantifier-Free and Existential Formula Codes -/

section SyntacticCodes

private lemma computablePred_and' {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact Computable.computablePred <|
    (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun _ ↦ by simp

private lemma computablePred_comp' {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical exact Computable.computablePred (hp.decide.comp hf)

private lemma computable_nat_strong_rec' {σ : Type*} [Primcodable σ] (f : ℕ → σ)
    {step : List σ → Option σ} (hstep : Computable step)
    (H : ∀ c, step ((List.range c).map f) = some (f c)) : Computable f :=
  (Computable.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ f c) (hstep.comp Computable.snd).to₂
    fun _ c ↦ H c).comp (Computable.const PUnit.unit) Computable.id

private lemma list_getElem?_range_map' {α : Type*} (f : ℕ → α) (c x : ℕ) :
    ((List.range c).map f)[x]? = if x < c then some (f x) else none := by
  by_cases hx : x < c
  · simp [hx]
  · simp only [hx, ↓reduceIte,
      List.getElem?_eq_none (show ((List.range c).map f).length ≤ x by simp; omega)]

private def hasNoAllCode (c : ℕ) : Bool :=
  match c.unpair.1 with
  | 0 | 1 | 2 => true
  | 3 => (if _ : c.unpair.2.unpair.1 < c then hasNoAllCode c.unpair.2.unpair.1 else false) &&
      (if _ : c.unpair.2.unpair.2 < c then hasNoAllCode c.unpair.2.unpair.2 else false)
  | _ => false
termination_by c

private lemma computable_hasNoAllCode : Computable hasNoAllCode := by
  have htag : Computable fun hist : List Bool ↦ hist.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.list_length)
  have hbody : Computable fun hist : List Bool ↦ hist.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.list_length)
  have hget (idx : List Bool → ℕ) (hidx : Computable idx) :
      Computable fun hist : List Bool ↦ (hist[idx hist]?).getD false :=
    Computable.option_getD (Computable.list_getElem?.comp Computable.id hidx)
      (Computable.const false)
  have hstep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
    (Computable.const (some true))
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
      (Computable.const (some true))
      (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 2))
        (Computable.const (some true))
        (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3))
          (Computable.option_some.comp (Primrec.and.to_comp.comp
            (hget _ (Computable.fst.comp (Computable.unpair.comp hbody)))
            (hget _ (Computable.snd.comp (Computable.unpair.comp hbody)))))
          (Computable.const (some false)))))
  refine computable_nat_strong_rec' _ hstep fun c ↦ ?_
  conv_rhs => rw [hasNoAllCode]
  simp only [Bool.cond_decide, List.length_map, List.length_range, list_getElem?_range_map']
  rcases h : c.unpair.1 with _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> rfl
  · simp

private lemma isQF_imp_iff {L : Language.{u, v}} {α : Type*} {k : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α k) : (φ₁.imp φ₂).IsQF ↔ φ₁.IsQF ∧ φ₂.IsQF := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁.imp h₂⟩
  cases h with
  | of_isAtomic ha => cases ha
  | imp h₁ h₂ => exact ⟨h₁, h₂⟩

private lemma lt_pair_imp_left (a b : ℕ) : a < Nat.pair 3 (Nat.pair a b) := by
  rw [← impCode_def]; exact lt_impCode_left a b

private lemma lt_pair_imp_right (a b : ℕ) : b < Nat.pair 3 (Nat.pair a b) := by
  rw [← impCode_def]; exact lt_impCode_right a b

private lemma hasNoAllCode_encodeBoundedFormula {L : Language.{0, 0}} [ComputableLanguage L]
    {k : ℕ} (φ : L.BoundedFormula Empty k) :
    hasNoAllCode (encodeBoundedFormula φ) = true ↔ φ.IsQF := by
  induction φ with
  | falsum =>
    rw [hasNoAllCode]
    simp [encodeBoundedFormula_falsum, falsumCode_def, BoundedFormula.IsQF.falsum]
  | equal t₁ t₂ =>
    rw [hasNoAllCode]
    simp only [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair, true_iff]
    exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
  | rel R ts =>
    rw [hasNoAllCode]
    simp only [encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair, true_iff]
    exact (BoundedFormula.IsAtomic.rel R ts).isQF
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [hasNoAllCode]
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair, lt_pair_imp_left,
      lt_pair_imp_right, ↓reduceDIte, Bool.and_eq_true, ih₁, ih₂, isQF_imp_iff]
  | all ψ =>
    rw [hasNoAllCode]
    simp [encodeBoundedFormula_all, allCode_def, BoundedFormula.not_all_isQF]

/-- Predicate asserting that `c` is the Gödel code of a quantifier-free `L`-bounded formula with
`k` bound variables and no free variables. -/
def isQFBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) : Prop :=
  ∃ φ : L.BoundedFormula Empty k, φ.IsQF ∧ encodeBoundedFormula φ = c

theorem isQFBoundedFormulaCode_def (L : Language.{0, 0}) [ComputableLanguage L] (k c : ℕ) :
    isQFBoundedFormulaCode L k c =
      (∃ φ : L.BoundedFormula Empty k, φ.IsQF ∧ encodeBoundedFormula φ = c) := by rfl

@[simp, grind =]
theorem isQFBoundedFormulaCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (k c : ℕ) :
    isQFBoundedFormulaCode L k c ↔
      ∃ φ : L.BoundedFormula Empty k, φ.IsQF ∧ encodeBoundedFormula φ = c := Iff.rfl

/-- Quantifier-free bounded-formula syntactic validity is computable over every computable
language `L`. -/
theorem computablePred_isQFBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isQFBoundedFormulaCode L p.1 p.2 := by
  have hnoAll : ComputablePred fun p : ℕ × ℕ ↦ hasNoAllCode p.2 = true :=
    Computable.computablePred ((computable_hasNoAllCode.comp Computable.snd).of_eq fun _ ↦ by simp)
  refine (computablePred_and' (computablePred_isBoundedFormulaCode L) hnoAll).of_eq fun p ↦ ?_
  rcases p with ⟨k, c⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨φ, rfl⟩, hq⟩
    exact ⟨φ, (hasNoAllCode_encodeBoundedFormula φ).mp hq, rfl⟩
  · rintro ⟨φ, hq, rfl⟩
    exact ⟨⟨φ, rfl⟩, (hasNoAllCode_encodeBoundedFormula φ).mpr hq⟩

private def exBodyOf (c : ℕ) : ℕ :=
  c.unpair.2.unpair.1.unpair.2.unpair.2.unpair.1

private lemma primrec_exBodyOf : Primrec exBodyOf :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))))

private lemma exBodyOf_exCode (d : ℕ) : exBodyOf (exCode d) = d := by
  simp [exBodyOf, exCode_def, negCode_def, allCode_def, impCode_def]

private lemma lt_exCode (d : ℕ) : d < exCode d := by
  rw [exCode_def, negCode_def, negCode_def]
  exact lt_trans (lt_impCode_left d falsumCode)
    (lt_trans (lt_allCode _) (lt_impCode_left _ falsumCode))

private def stripExCode (c : ℕ) : ℕ × ℕ :=
  let d := exBodyOf c
  if _ : exCode d = c ∧ d < c then
    let p := stripExCode d
    (p.1 + 1, p.2)
  else
    (0, c)
termination_by c

private lemma computable_stripExCode : Computable stripExCode := by
  have hc : Computable fun hist : List (ℕ × ℕ) ↦ hist.length := Computable.list_length
  have hd : Computable fun hist : List (ℕ × ℕ) ↦ exBodyOf hist.length :=
    primrec_exBodyOf.to_comp.comp hc
  have hcond : Computable fun hist : List (ℕ × ℕ) ↦
      decide (exCode (exBodyOf hist.length) = hist.length ∧ exBodyOf hist.length < hist.length) :=
    Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (primrec_exCode.to_comp.comp hd) hc)
      (Primrec.nat_lt.decide.to_comp.comp hd hc)
  have hrec : Computable fun hist : List (ℕ × ℕ) ↦ (hist[exBodyOf hist.length]?).getD (0, 0) :=
    Computable.option_getD (Computable.list_getElem?.comp Computable.id hd)
      (Computable.const (0, 0))
  have hstep := Computable.option_some.comp (Computable.cond hcond
    ((Primrec.succ.to_comp.comp (Computable.fst.comp hrec)).pair (Computable.snd.comp hrec))
    ((Computable.const 0).pair hc))
  refine computable_nat_strong_rec' _ hstep fun c ↦ ?_
  conv_rhs => rw [stripExCode]
  simp only [Bool.cond_decide, List.length_map, List.length_range, list_getElem?_range_map',
    Option.some.injEq]
  by_cases h : exCode (exBodyOf c) = c ∧ exBodyOf c < c
  · simp [h]
  · simp [h]

private lemma isExistential_ex_iff {L : Language.{u, v}} {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) : φ.ex.IsExistential ↔ φ.IsExistential := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.ex⟩
  generalize heq : φ.ex = ψ at h
  cases h with
  | of_isQF hqf => exact False.elim (φ.not_ex_isQF (heq ▸ hqf))
  | ex hex =>
    cases heq
    exact hex

private lemma eq_ex_of_encodeBoundedFormula_eq_exCode {L : Language.{0, 0}} [ComputableLanguage L]
    {k d : ℕ} {ψ : L.BoundedFormula Empty k} (h : encodeBoundedFormula ψ = exCode d) :
    ∃ φ : L.BoundedFormula Empty (k + 1), ψ = φ.ex ∧ encodeBoundedFormula φ = d := by
  rw [exCode_def, negCode_def, negCode_def] at h
  cases ψ with
  | falsum => simp [falsumCode_def, impCode_def] at h
  | equal _ _ => simp [equalCode_def, impCode_def] at h
  | rel _ _ => simp [relCode_def, impCode_def] at h
  | all _ => simp [allCode_def, impCode_def] at h
  | imp α β =>
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.pair_eq_pair, true_and] at h
    obtain ⟨hα, hβ⟩ := h
    have hβ' : encodeBoundedFormula β =
        encodeBoundedFormula (BoundedFormula.falsum : L.BoundedFormula Empty k) :=
      hβ.trans encodeBoundedFormula_falsum.symm
    obtain rfl : β = .falsum := encodeBoundedFormula_injective hβ'
    cases α with
    | falsum => simp [falsumCode_def, allCode_def] at hα
    | equal _ _ => simp [equalCode_def, allCode_def] at hα
    | rel _ _ => simp [relCode_def, allCode_def] at hα
    | imp _ _ => simp [impCode_def, allCode_def] at hα
    | all γ =>
      simp only [encodeBoundedFormula_all, allCode_def, Nat.pair_eq_pair, true_and] at hα
      cases γ with
      | falsum => simp [falsumCode_def] at hα
      | equal _ _ => simp [equalCode_def] at hα
      | rel _ _ => simp [relCode_def] at hα
      | all _ => simp [allCode_def] at hα
      | imp φ δ =>
        simp only [encodeBoundedFormula_imp, impCode_def, Nat.pair_eq_pair, true_and] at hα
        obtain ⟨hφ, hδ⟩ := hα
        have hδ' : encodeBoundedFormula δ =
            encodeBoundedFormula (BoundedFormula.falsum : L.BoundedFormula Empty (k + 1)) :=
          hδ.trans encodeBoundedFormula_falsum.symm
        obtain rfl : δ = .falsum := encodeBoundedFormula_injective hδ'
        exact ⟨φ, rfl, hφ⟩

/-- Predicate asserting that `c` is the Gödel code of an existential `L`-bounded formula with `k`
bound variables and no free variables. -/
def isExistentialBoundedFormulaCode (L : Language.{0, 0}) [ComputableLanguage L]
    (k c : ℕ) : Prop :=
  ∃ φ : L.BoundedFormula Empty k, φ.IsExistential ∧ encodeBoundedFormula φ = c

theorem isExistentialBoundedFormulaCode_def (L : Language.{0, 0}) [ComputableLanguage L]
    (k c : ℕ) :
    isExistentialBoundedFormulaCode L k c =
      (∃ φ : L.BoundedFormula Empty k, φ.IsExistential ∧ encodeBoundedFormula φ = c) := by rfl

@[simp, grind =]
theorem isExistentialBoundedFormulaCode_iff {L : Language.{0, 0}} [ComputableLanguage L]
    (k c : ℕ) :
    isExistentialBoundedFormulaCode L k c ↔
      ∃ φ : L.BoundedFormula Empty k, φ.IsExistential ∧ encodeBoundedFormula φ = c := Iff.rfl

private lemma isExistentialBoundedFormulaCode_iff_stripExCode (L : Language.{0, 0})
    [ComputableLanguage L] (k c : ℕ) :
    isExistentialBoundedFormulaCode L k c ↔
      isQFBoundedFormulaCode L (k + (stripExCode c).1) (stripExCode c).2 := by
  induction c using Nat.strong_induction_on generalizing k with
  | ind c ih =>
    rw [stripExCode]
    by_cases h : exCode (exBodyOf c) = c ∧ exBodyOf c < c
    · simp only [h, and_self, ↓reduceDIte]
      have hstep : isExistentialBoundedFormulaCode L k c ↔
          isExistentialBoundedFormulaCode L (k + 1) (exBodyOf c) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨ψ, hψ, hcode⟩
          obtain ⟨φ, rfl, hφ⟩ := eq_ex_of_encodeBoundedFormula_eq_exCode (hcode.trans h.1.symm)
          exact ⟨φ, (isExistential_ex_iff φ).mp hψ, hφ⟩
        · rintro ⟨φ, hφ, hcode⟩
          exact ⟨φ.ex, hφ.ex, by rw [encodeBoundedFormula_ex, hcode, h.1]⟩
      rw [hstep, ih (exBodyOf c) h.2 (k + 1), show k + 1 + (stripExCode (exBodyOf c)).1 =
        k + ((stripExCode (exBodyOf c)).1 + 1) by omega]
    · simp only [h, ↓reduceDIte]
      rw [Nat.add_zero]
      refine ⟨?_, fun ⟨φ, hqf, hcode⟩ ↦ ⟨φ, hqf.isExistential, hcode⟩⟩
      rintro ⟨ψ, hψ, hcode⟩
      cases hψ with
      | of_isQF hqf => exact ⟨ψ, hqf, hcode⟩
      | ex _ =>
        exfalso
        refine h ?_
        rw [← hcode, encodeBoundedFormula_ex, exBodyOf_exCode]
        exact ⟨rfl, lt_exCode _⟩

/-- Existential bounded-formula syntactic validity is computable over every computable
language `L`. -/
theorem computablePred_isExistentialBoundedFormulaCode (L : Language.{0, 0})
    [ComputableLanguage L] :
    ComputablePred fun p : ℕ × ℕ ↦ isExistentialBoundedFormulaCode L p.1 p.2 := by
  have hmap : Computable fun p : ℕ × ℕ ↦ (p.1 + (stripExCode p.2).1, (stripExCode p.2).2) :=
    (Primrec.nat_add.to_comp.comp Computable.fst
      (Computable.fst.comp (computable_stripExCode.comp Computable.snd))).pair
      (Computable.snd.comp (computable_stripExCode.comp Computable.snd))
  exact (computablePred_comp' (computablePred_isQFBoundedFormulaCode L) hmap).of_eq fun ⟨k, c⟩ ↦
    (isExistentialBoundedFormulaCode_iff_stripExCode L k c).symm

/-- Predicate asserting that `c` is the Gödel code of an existential `L`-sentence. -/
def isExistentialSentenceCode (L : Language.{0, 0}) [ComputableLanguage L] (c : ℕ) : Prop :=
  ∃ σ : L.Sentence, σ.IsExistential ∧ encodeSentence σ = c

theorem isExistentialSentenceCode_def (L : Language.{0, 0}) [ComputableLanguage L] (c : ℕ) :
    isExistentialSentenceCode L c = (∃ σ : L.Sentence, σ.IsExistential ∧ encodeSentence σ = c) :=
  by rfl

@[simp, grind =]
theorem isExistentialSentenceCode_iff {L : Language.{0, 0}} [ComputableLanguage L] (c : ℕ) :
    isExistentialSentenceCode L c ↔ ∃ σ : L.Sentence, σ.IsExistential ∧ encodeSentence σ = c :=
  Iff.rfl

/-- Existential sentence syntactic validity is computable over every computable language `L`. -/
theorem computablePred_isExistentialSentenceCode (L : Language.{0, 0}) [ComputableLanguage L] :
    ComputablePred (isExistentialSentenceCode L) :=
  (computablePred_comp' (computablePred_isExistentialBoundedFormulaCode L)
    ((Computable.const 0).pair Computable.id)).of_eq fun _ ↦ Iff.rfl

end SyntacticCodes

/-! ### 4. Relation to Full-Theory Decidability and Computable Reductions -/

section Reductions

/-- If the complete theory of a nonempty `L`-structure `M` is decidable, then `M` is existentially
decidable. -/
theorem Theory.IsDecidable.isExistentiallyDecidable {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [Nonempty M] [L.Structure M] (h : (L.completeTheory M).IsDecidable) :
    L.IsExistentiallyDecidable M := by
  have hcomp : ComputablePred (L.theoryCodes (L.completeTheory M)) :=
    (Theory.completeTheory_isDeductivelyClosed M).isDecidable_iff.mp h
  refine (computablePred_and' (computablePred_isExistentialSentenceCode L) hcomp).of_eq fun c ↦
    ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hex, rfl⟩, ⟨τ, hτ, heq⟩⟩
    obtain rfl : σ = τ := encodeSentence_injective heq.symm
    exact ⟨σ, ⟨hex, mem_completeTheory.mp hτ⟩, rfl⟩
  · rintro ⟨σ, ⟨hex, hM⟩, rfl⟩
    exact ⟨⟨σ, hex, rfl⟩, ⟨σ, mem_completeTheory.mpr hM, rfl⟩⟩

/-- Contrapositive of `Theory.IsDecidable.isExistentiallyDecidable`: if a nonempty `L`-structure `M`
is existentially undecidable, then its complete theory `L.completeTheory M` is undecidable. -/
theorem IsExistentiallyUndecidable.isUndecidable_completeTheory {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type w} [Nonempty M] [L.Structure M]
    (h : L.IsExistentiallyUndecidable M) : (L.completeTheory M).IsUndecidable :=
  fun hdec ↦ h hdec.isExistentiallyDecidable

/-- Many-one computable reduction of existential sentences transfers existential decidability
backwards from `(L₂, M₂)` to `(L₁, M₁)`. -/
theorem IsExistentiallyDecidable.of_computable_reduction {L₁ L₂ : Language.{0, 0}}
    [ComputableLanguage L₁] [ComputableLanguage L₂] {M₁ : Type w₁} {M₂ : Type w₂}
    [L₁.Structure M₁] [L₂.Structure M₂] (f : L₁.Sentence → L₂.Sentence)
    (hf_comp : ∃ g : ℕ → ℕ, Computable g ∧ ∀ σ : L₁.Sentence, σ.IsExistential →
      g (encodeSentence σ) = encodeSentence (f σ))
    (hf_ex : ∀ σ : L₁.Sentence, σ.IsExistential → (f σ).IsExistential)
    (hf_iff : ∀ σ : L₁.Sentence, σ.IsExistential → (M₁ ⊨ σ ↔ M₂ ⊨ f σ))
    (hdec : L₂.IsExistentiallyDecidable M₂) : L₁.IsExistentiallyDecidable M₁ := by
  obtain ⟨g, hg, hgf⟩ := hf_comp
  refine (computablePred_and' (computablePred_isExistentialSentenceCode L₁)
    (computablePred_comp' hdec hg)).of_eq fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hex, rfl⟩, ⟨τ, hτ, heq⟩⟩
    rw [hgf σ hex] at heq
    obtain rfl : τ = f σ := encodeSentence_injective heq
    exact ⟨σ, ⟨hex, (hf_iff σ hex).mpr hτ.2⟩, rfl⟩
  · rintro ⟨σ, ⟨hex, hM₁⟩, rfl⟩
    exact ⟨⟨σ, hex, rfl⟩, ⟨f σ, ⟨hf_ex σ hex, (hf_iff σ hex).mp hM₁⟩, (hgf σ hex).symm⟩⟩

/-- Many-one computable reduction criterion for existential undecidability: if an undecidable
predicate `P : α → Prop` on a `Primcodable` type `α` reduces via a computable map
`a ↦ encodeSentence (f a)` to truth of existential sentences `f a` in `M`, then `M` is
existentially undecidable. -/
theorem IsExistentiallyUndecidable.of_computable_reduction {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type w} [L.Structure M] {α : Type*} [Primcodable α]
    {P : α → Prop} (hP : ¬ ComputablePred P) (f : α → L.Sentence)
    (hf_comp : Computable fun a ↦ encodeSentence (f a))
    (hf_ex : ∀ a, (f a).IsExistential) (hf_iff : ∀ a, M ⊨ f a ↔ P a) :
    L.IsExistentiallyUndecidable M := by
  intro hdec
  refine hP ((computablePred_comp' hdec hf_comp).of_eq fun a ↦ ?_)
  rw [theoryCodes_encodeSentence_iff, mem_existentialTheory_iff]
  exact ⟨fun ⟨_, hM⟩ ↦ (hf_iff a).mp hM, fun ha ↦ ⟨hf_ex a, (hf_iff a).mpr ha⟩⟩

end Reductions

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

private def evalAlgSubsingleton (nonemptyFlag : Bool) (c : ℕ) : Bool :=
  match c.unpair.1 with
  | 0 => false
  | 1 => nonemptyFlag
  | 3 =>
      (!(if _ : c.unpair.2.unpair.1 < c then
          evalAlgSubsingleton nonemptyFlag c.unpair.2.unpair.1 else false)) ||
      (if _ : c.unpair.2.unpair.2 < c then
        evalAlgSubsingleton nonemptyFlag c.unpair.2.unpair.2 else false)
  | 4 =>
      if nonemptyFlag then
        if _ : c.unpair.2 < c then evalAlgSubsingleton nonemptyFlag c.unpair.2 else false
      else true
  | _ => false
termination_by c

private lemma computable_evalAlgSubsingleton (b : Bool) : Computable (evalAlgSubsingleton b) := by
  have htag : Computable fun hist : List Bool ↦ hist.length.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.list_length)
  have hbody : Computable fun hist : List Bool ↦ hist.length.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.list_length)
  have hget (idx : List Bool → ℕ) (hidx : Computable idx) :
      Computable fun hist : List Bool ↦ (hist[idx hist]?).getD false :=
    Computable.option_getD (Computable.list_getElem?.comp Computable.id hidx)
      (Computable.const false)
  cases b with
  | false =>
    have hstep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
      (Computable.const (some false))
      (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
        (Computable.const (some false))
        (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3))
          (Computable.option_some.comp (Primrec.or.to_comp.comp
            (Primrec.not.to_comp.comp
              (hget _ (Computable.fst.comp (Computable.unpair.comp hbody))))
            (hget _ (Computable.snd.comp (Computable.unpair.comp hbody)))))
          (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 4))
            (Computable.const (some true)) (Computable.const (some false)))))
    refine computable_nat_strong_rec' _ hstep fun c ↦ ?_
    conv_rhs => rw [evalAlgSubsingleton]
    simp only [Bool.cond_decide, List.length_map, List.length_range, list_getElem?_range_map']
    rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
    · simp
    · simp
    · simp
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> rfl
    · simp
    · simp
  | true =>
    have hstep := Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
      (Computable.const (some false))
      (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1))
        (Computable.const (some true))
        (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3))
          (Computable.option_some.comp (Primrec.or.to_comp.comp
            (Primrec.not.to_comp.comp
              (hget _ (Computable.fst.comp (Computable.unpair.comp hbody))))
            (hget _ (Computable.snd.comp (Computable.unpair.comp hbody)))))
          (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 4))
            (Computable.option_some.comp (hget _ hbody)) (Computable.const (some false)))))
    refine computable_nat_strong_rec' _ hstep fun c ↦ ?_
    conv_rhs => rw [evalAlgSubsingleton]
    simp only [Bool.cond_decide, List.length_map, List.length_range, list_getElem?_range_map']
    rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
    · simp
    · simp
    · simp
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> rfl
    · simp

private lemma evalAlgSubsingleton_true_iff {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsAlgebraic] {M : Type w} [L.Structure M] [Nonempty M] [Subsingleton M] {k : ℕ}
    (φ : L.BoundedFormula Empty k) (xs : Fin k → M) :
    evalAlgSubsingleton true (encodeBoundedFormula φ) = true ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum =>
    rw [evalAlgSubsingleton]
    simp [encodeBoundedFormula_falsum, falsumCode_def, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    rw [evalAlgSubsingleton]
    simp only [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair, BoundedFormula.Realize]
    exact iff_of_true trivial (Subsingleton.elim _ _)
  | rel R _ => exact isEmptyElim R
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [evalAlgSubsingleton]
    have h₁ := ih₁ xs; have h₂ := ih₂ xs
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair, lt_pair_imp_left,
      lt_pair_imp_right, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true',
      BoundedFormula.realize_imp]
    cases he₁ : evalAlgSubsingleton true (encodeBoundedFormula φ₁) <;>
      cases he₂ : evalAlgSubsingleton true (encodeBoundedFormula φ₂) <;> simp_all
  | all φ ih =>
    rw [evalAlgSubsingleton]
    have hlt : encodeBoundedFormula φ < Nat.pair 4 (encodeBoundedFormula φ) := by
      rw [← allCode_def]; exact lt_allCode _
    simp only [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair, ↓reduceIte, hlt,
      ↓reduceDIte, BoundedFormula.realize_all]
    let m₀ : M := Classical.arbitrary M
    exact ⟨fun h x ↦ (ih (Fin.snoc xs x)).mp h, fun h ↦ (ih (Fin.snoc xs m₀)).mpr (h m₀)⟩

private lemma evalAlgSubsingleton_false_iff {L : Language.{0, 0}} [ComputableLanguage L]
    [L.IsAlgebraic] {M : Type w} [L.Structure M] (hemp : IsEmpty M) {k : ℕ}
    (φ : L.BoundedFormula Empty k) (hk : k = 0) (xs : Fin k → M) :
    evalAlgSubsingleton false (encodeBoundedFormula φ) = true ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum =>
    rw [evalAlgSubsingleton]
    simp [encodeBoundedFormula_falsum, falsumCode_def, BoundedFormula.Realize]
  | equal t₁ _ =>
    exact False.elim (hemp.false (t₁.realize (Sum.elim Empty.elim xs)))
  | rel R _ => exact isEmptyElim R
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [evalAlgSubsingleton]
    have h₁ := ih₁ hk xs; have h₂ := ih₂ hk xs
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair, lt_pair_imp_left,
      lt_pair_imp_right, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true',
      BoundedFormula.realize_imp]
    cases he₁ : evalAlgSubsingleton false (encodeBoundedFormula φ₁) <;>
      cases he₂ : evalAlgSubsingleton false (encodeBoundedFormula φ₂) <;> simp_all
  | all _ _ =>
    rw [evalAlgSubsingleton]
    simp only [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair, Bool.false_eq_true,
      ↓reduceIte, BoundedFormula.realize_all, true_iff]
    exact fun x ↦ (hemp.false x).elim

/-- Every subsingleton structure `M` over a computable algebraic language `L` (in particular
`Language.empty`, `Language.ring`, `Language.semiring`, or `Language.group`) is existentially
decidable. -/
theorem isExistentiallyDecidable_subsingleton (L : Language.{0, 0}) [ComputableLanguage L]
    [L.IsAlgebraic] (M : Type w) [L.Structure M] [Subsingleton M] :
    L.IsExistentiallyDecidable M := by
  by_cases hne : Nonempty M
  · have hval : ComputablePred fun c ↦ evalAlgSubsingleton true c = true :=
      Computable.computablePred ((computable_evalAlgSubsingleton true).of_eq fun _ ↦ by simp)
    refine (computablePred_and' (computablePred_isExistentialSentenceCode L) hval).of_eq fun _ ↦
      ⟨?_, ?_⟩
    · rintro ⟨⟨σ, hex, rfl⟩, hev⟩
      refine ⟨σ, ⟨hex, ?_⟩, rfl⟩
      simpa [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim,
        Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
        (evalAlgSubsingleton_true_iff σ Fin.elim0).mp hev
    · rintro ⟨σ, ⟨hex, hM⟩, rfl⟩
      refine ⟨⟨σ, hex, rfl⟩, (evalAlgSubsingleton_true_iff (M := M) σ Fin.elim0).mpr ?_⟩
      simpa [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim,
        Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using hM
  · have hemp : IsEmpty M := not_nonempty_iff.mp hne
    have hval : ComputablePred fun c ↦ evalAlgSubsingleton false c = true :=
      Computable.computablePred ((computable_evalAlgSubsingleton false).of_eq fun _ ↦ by simp)
    refine (computablePred_and' (computablePred_isExistentialSentenceCode L) hval).of_eq fun _ ↦
      ⟨?_, ?_⟩
    · rintro ⟨⟨σ, hex, rfl⟩, hev⟩
      refine ⟨σ, ⟨hex, ?_⟩, rfl⟩
      simpa [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim,
        Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
        (evalAlgSubsingleton_false_iff hemp σ rfl Fin.elim0).mp hev
    · rintro ⟨σ, ⟨hex, hM⟩, rfl⟩
      refine ⟨⟨σ, hex, rfl⟩, (evalAlgSubsingleton_false_iff hemp σ rfl Fin.elim0).mpr ?_⟩
      simpa [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim,
        Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using hM

/-- The one-element structure `PUnit` in the empty language is existentially decidable. -/
theorem isExistentiallyDecidable_punit :
    @IsExistentiallyDecidable Language.empty _ PUnit.{1} Language.emptyStructure := by
  let _inst : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  exact isExistentiallyDecidable_subsingleton Language.empty PUnit.{1}

private def arithZeroSym : Language.arithmetic.Functions 0 := .inl .zero

private def arithOneSym : Language.arithmetic.Functions 0 := .inl .one

private def arithAddSym : Language.arithmetic.Functions 2 := .inl .add

private def arithLeSym : Language.arithmetic.Relations 2 := .inr .le

private def arithNumeral : ℕ → Language.arithmetic.Term (Empty ⊕ Fin 0)
  | 0 => Term.func arithZeroSym Fin.elim0
  | n + 1 => Term.func arithAddSym ![arithNumeral n, Term.func arithOneSym Fin.elim0]

private structure HaltingNat : Type where
  val : ℕ

private local instance instNontrivialHaltingNat : Nontrivial HaltingNat :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩

private local instance instStructureHaltingNat : Language.arithmetic.Structure HaltingNat where
  funMap {n} f ts := match n, f with
    | 0, .inl .zero => ⟨0⟩
    | 0, .inl .one => ⟨1⟩
    | 2, .inl .add => ⟨(ts 0).val + (ts 1).val⟩
    | 2, .inl .mul => ⟨(ts 0).val * (ts 1).val⟩
    | _, .inr e => e.elim
  RelMap {n} r ts := match n, r with
    | _, .inl e => e.elim
    | 2, .inr .le =>
        ∃ c : Nat.Partrec.Code, Encodable.encode c = (ts 0).val ∧ (c.eval 0).Dom

/-- Separation witness: there exists a computable language `L` and a nontrivial `L`-structure `M`
whose existential theory is undecidable. -/
theorem exists_nontrivial_isExistentiallyUndecidable :
    ∃ (L : Language.{0, 0}) (_ : ComputableLanguage L) (M : Type) (_ : Nontrivial M)
      (_ : L.Structure M), L.IsExistentiallyUndecidable M := by
  refine ⟨Language.arithmetic, inferInstance, HaltingNat, inferInstance, inferInstance, ?_⟩
  have hnum_eval : ∀ (v : Empty ⊕ Fin 0 → HaltingNat) (n : ℕ),
      (Term.realize v (arithNumeral n)).val = n := by
    intro v n
    induction n with
    | zero => rfl
    | succ k ih =>
      change (Term.realize v (arithNumeral k)).val + 1 = k + 1
      rw [ih]
  let f : Nat.Partrec.Code → Language.arithmetic.Sentence := fun c ↦
    BoundedFormula.rel arithLeSym ![arithNumeral (Encodable.encode c), arithNumeral 0]
  have hf_ex : ∀ c, (f c).IsExistential := fun _ ↦
    (BoundedFormula.IsAtomic.rel _ _).isExistential
  have hf_iff : ∀ c, (HaltingNat ⊨ f c) ↔ (c.eval 0).Dom := by
    intro c
    change (∃ c' : Nat.Partrec.Code,
      Encodable.encode c' =
        (Term.realize (_ : Empty ⊕ Fin 0 → HaltingNat) (arithNumeral (Encodable.encode c))).val ∧
        (c'.eval 0).Dom) ↔ (c.eval 0).Dom
    rw [hnum_eval]
    exact ⟨fun ⟨c', heq, hdom⟩ ↦ Encodable.encode_injective heq ▸ hdom, fun hdom ↦ ⟨c, rfl, hdom⟩⟩
  let zCode : ℕ := encodeTerm (arithNumeral 0)
  let oCode : ℕ := encodeTerm (Term.func arithOneSym Fin.elim0 :
    Language.arithmetic.Term (Empty ⊕ Fin 0))
  let addCode : ℕ := ComputableLanguage.encodeFunc arithAddSym
  let leCode : ℕ := ComputableLanguage.encodeRel arithLeSym
  let stepCode : ℕ → ℕ := fun x ↦ funcCode 2 addCode (Encodable.encode [x, oCode])
  have hnum_code : ∀ n : ℕ, encodeTerm (arithNumeral n) = stepCode^[n] zCode := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change funcCode 2 addCode (Encodable.encode (List.ofFn _)) = stepCode _
      rw [← ih]
      rfl
  have hstep_prim : Primrec stepCode :=
    primrec_funcCode.comp
      ((Primrec.const (2, addCode)).pair
        (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [oCode]))))
  have hnum_prim : Primrec fun n : ℕ ↦ encodeTerm (arithNumeral n) :=
    (Primrec.nat_iterate Primrec.id (Primrec.const zCode)
      (hstep_prim.comp Primrec.snd).to₂).of_eq fun n ↦ (hnum_code n).symm
  have hf_code : ∀ c : Nat.Partrec.Code, encodeSentence (f c) =
      relCode 2 leCode
        (Encodable.encode [encodeTerm (arithNumeral (Encodable.encode c)), zCode]) :=
    fun _ ↦ rfl
  have hf_prim : Primrec fun c : Nat.Partrec.Code ↦ encodeSentence (f c) :=
    (primrec_relCode.comp
      ((Primrec.const (2, leCode)).pair
        (Primrec.encode.comp
          (Primrec.list_cons.comp (hnum_prim.comp Primrec.encode)
            (Primrec.const [zCode]))))).of_eq
      fun c ↦ (hf_code c).symm
  exact IsExistentiallyUndecidable.of_computable_reduction
    (ComputablePred.halting_problem 0) f hf_prim.to_comp hf_ex hf_iff

end Witnesses

end FirstOrder.Language
