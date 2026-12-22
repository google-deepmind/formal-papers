module

public import PaperLib.ModelTheory.Semantics.Lindenbaum.Basic
public import Mathlib.ModelTheory.Topology.Types

import Mathlib.Topology.Connected.Separation

/-!
# Stone Duality Between Formula Lindenbaum–Tarski Algebras and Type Spaces

This module establishes compactness and the Baire property for the Stone space $S_{\alpha}(T)$
(`T.CompleteType α`), characterizes clopen subsets as basic cylinders $V_{\widehat{\varphi}}$ of
formulas, equates semantic entailment and equivalence with inclusion and equality of basic
cylinders, and constructs the Stone duality order isomorphism
$\mathbf{B}(T, \alpha) \simeq \mathrm{Clopen}(S_{\alpha}(T))$.

## Main declarations

- `FirstOrder.Language.Theory.CompleteType.instCompactSpace`,
  `FirstOrder.Language.Theory.CompleteType.instBaireSpace`: compactness and Baire property of the
  space of complete $\alpha$-types over $T$.
- `FirstOrder.Language.Theory.CompleteType.bot_not_mem`,
  `FirstOrder.Language.Theory.CompleteType.typesWith_bot`,
  `FirstOrder.Language.Theory.CompleteType.mem_sup_iff`,
  `FirstOrder.Language.Theory.CompleteType.typesWith_sup`,
  `FirstOrder.Language.Theory.CompleteType.mem_imp_iff`,
  `FirstOrder.Language.Theory.CompleteType.typesWith_foldr_sup`,
  `FirstOrder.Language.Theory.CompleteType.isClopen_iff_exists_sentence`,
  `FirstOrder.Language.Theory.CompleteType.isClopen_iff_exists_formula`: Boolean operations on
  basic cylinders and clopen definability in $S_{\alpha}(T)$.
- `FirstOrder.Language.Theory.imp_iff_typesWith_subset`,
  `FirstOrder.Language.Theory.iff_iff_typesWith_eq`: correspondence between semantic entailment
  or equivalence and cylinder inclusion or equality.
- `FirstOrder.Language.Formula.clopenTypesWith`,
  `FirstOrder.Language.Theory.Lindenbaum.clopensOrderIso`: bundled clopen basic cylinders and the
  Stone duality order isomorphism $\mathbf{B}(T, \alpha) \simeq \mathrm{Clopen}(S_{\alpha}(T))$.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

open FirstOrder Set TopologicalSpace

namespace Theory

/-! ### 1. Stone Space Topology and Clopen Definability -/

namespace CompleteType

section StoneLemmas

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}

/-- The Stone space $S_{\alpha}(T)$ of complete $\alpha$-types over $T$ is compact. -/
instance instCompactSpace : CompactSpace (T.CompleteType α) := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F _
  refine ⟨⟨{φ | T.typesWith φ ∈ F}, ?_, ?_⟩, ?_⟩
  · intro φ hφ
    exact F.mem_of_superset Filter.univ_mem fun p _ ↦ p.subset hφ
  · rw [Theory.IsMaximal, Theory.isSatisfiable_iff_isFinitelySatisfiable]
    refine ⟨fun x hx ↦ ?_, fun φ ↦ ?_⟩
    · have hmem : ∀ φ ∈ x, T.typesWith φ ∈ F.toFilter := fun φ hφ ↦ hx hφ
      rw [← Filter.biInter_finset_mem x] at hmem
      obtain ⟨p, hp⟩ := F.neBot.nonempty_of_mem hmem
      have hsub : (x : Set _) ⊆ p.toTheory := by rwa [Set.mem_iInter₂] at hp
      exact p.isMaximal.1.mono hsub
    · simp only [Set.mem_ofPred_eq, CompleteType.typesWith_not]
      exact Ultrafilter.mem_or_compl_mem F (T.typesWith φ)
  · refine ⟨Set.mem_univ _, ?_⟩
    rw [nhds_generateFrom]
    apply le_iInf₂
    rintro _ ⟨hφ, φ, rfl⟩
    rwa [Filter.le_principal_iff]

/-- The Stone space `T.CompleteType α` is a Baire space (being compact Hausdorff). -/
instance instBaireSpace : BaireSpace (T.CompleteType α) :=
  BaireSpace.of_t2Space_locallyCompactSpace

private theorem mem_iff_realize_of_model (p : T.CompleteType α) (M : Type*)
    [L[[α]].Structure M] [Nonempty M] [M ⊨ (p : L[[α]].Theory)] (σ : L[[α]].Sentence) :
    σ ∈ p ↔ M ⊨ σ :=
  (p.isMaximal.mem_iff_models σ).trans (p.isMaximal.isComplete.realize_sentence_iff σ M).symm

/-- Falsehood never belongs to a complete type. -/
@[simp]
theorem bot_not_mem (p : T.CompleteType α) : (⊥ : L[[α]].Sentence) ∉ p := by
  obtain ⟨M⟩ := p.isMaximal.1
  rw [mem_iff_realize_of_model p M]
  simp [Sentence.Realize, Formula.Realize]

/-- The basic cylinder of `⊥` in $S_{\alpha}(T)$ is empty. -/
@[simp]
theorem typesWith_bot : T.typesWith (α := α) ⊥ = ∅ :=
  eq_empty_of_forall_notMem fun p ↦ bot_not_mem p

/-- A complete type contains a disjunction iff it contains at least one disjunct. -/
@[simp]
theorem mem_sup_iff (p : T.CompleteType α) (σ τ : L[[α]].Sentence) :
    σ ⊔ τ ∈ p ↔ σ ∈ p ∨ τ ∈ p := by
  obtain ⟨M⟩ := p.isMaximal.1
  rw [mem_iff_realize_of_model p M, mem_iff_realize_of_model p M, mem_iff_realize_of_model p M]
  exact BoundedFormula.realize_sup

/-- Basic cylinders commute with binary disjunction. -/
theorem typesWith_sup (σ τ : L[[α]].Sentence) :
    T.typesWith (σ ⊔ τ) = T.typesWith σ ∪ T.typesWith τ := by
  ext p; exact mem_sup_iff p σ τ

/-- A complete type contains an implication iff membership of the antecedent implies membership of
the consequent. -/
@[simp]
theorem mem_imp_iff (p : T.CompleteType α) (σ τ : L[[α]].Sentence) :
    σ.imp τ ∈ p ↔ (σ ∈ p → τ ∈ p) := by
  obtain ⟨M⟩ := p.isMaximal.1
  rw [mem_iff_realize_of_model p M, mem_iff_realize_of_model p M, mem_iff_realize_of_model p M]
  exact BoundedFormula.realize_imp

/-- Basic cylinders commute with finite list disjunctions. -/
theorem typesWith_foldr_sup (l : List L[[α]].Sentence) :
    T.typesWith (l.foldr (· ⊔ ·) ⊥) = ⋃ σ ∈ l, T.typesWith σ := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [typesWith_sup, ih]

/-- A subset $U \subseteq S_{\alpha}(T)$ is clopen iff $U = V_{\sigma}$ for some
$\mathcal{L}_{\alpha}$-sentence $\sigma$. -/
theorem isClopen_iff_exists_sentence {U : Set (T.CompleteType α)} :
    IsClopen U ↔ ∃ σ : L[[α]].Sentence, U = T.typesWith σ := by
  refine ⟨fun hU ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ _root_.CompleteType.isClopen_typesWith σ⟩
  let S : Set L[[α]].Sentence := {σ | T.typesWith σ ⊆ U}
  have hcov : U ⊆ ⋃ σ : S, T.typesWith σ.val := by
    intro p hp
    obtain ⟨_, ⟨⟨σ, rfl⟩, hpV, hVU⟩⟩ :=
      (_root_.CompleteType.isTopologicalBasis_range_typesWith (T := T) (α := α)).mem_nhds_iff.1
        (hU.isOpen.mem_nhds hp)
    exact mem_iUnion.2 ⟨⟨σ, hVU⟩, hpV⟩
  obtain ⟨s, hs⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun σ : S ↦ T.typesWith σ.val) (fun σ ↦ _root_.CompleteType.isOpen_typesWith σ.val) hcov
  refine ⟨(s.toList.map Subtype.val).foldr (· ⊔ ·) ⊥, ?_⟩
  rw [typesWith_foldr_sup]
  apply Subset.antisymm
  · refine hs.trans fun p hp ↦ ?_
    rcases mem_iUnion₂.1 hp with ⟨σ, hσs, hpσ⟩
    exact mem_iUnion₂.2 ⟨σ.val, List.mem_map.2 ⟨σ, Finset.mem_toList.2 hσs, rfl⟩, hpσ⟩
  · intro p hp
    rcases mem_iUnion₂.1 hp with ⟨_, hτ, hpτ⟩
    rcases List.mem_map.1 hτ with ⟨σ, _, rfl⟩
    exact σ.property hpτ

/-- Stone's clopen definability theorem for complete types: a subset $U \subseteq S_{\alpha}(T)$
is clopen if and only if $U = V_{\widehat{\varphi}}$ for some $\mathcal{L}$-formula $\varphi$ in
free variables $\alpha$. -/
theorem isClopen_iff_exists_formula {U : Set (T.CompleteType α)} :
    IsClopen U ↔ ∃ φ : L.Formula α, U = T.typesWith (Formula.equivSentence φ) :=
  isClopen_iff_exists_sentence.trans
    ⟨fun ⟨σ, h⟩ ↦ ⟨Formula.equivSentence.symm σ, by simpa using h⟩,
      fun ⟨φ, h⟩ ↦ ⟨Formula.equivSentence φ, h⟩⟩

end StoneLemmas

end CompleteType

/-! ### 2. Entailment via Basic Cylinders and Stone Duality Isomorphism -/

section StoneEntailment

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}

/-- Semantic entailment $\varphi \Longrightarrow_T \psi$ between $\mathcal{L}$-formulas in free
variables $\alpha$ is equivalent to inclusion $V_{\widehat{\varphi}} \subseteq
V_{\widehat{\psi}}$ of their clopen cylinders in the Stone space $S_{\alpha}(T)$. -/
theorem imp_iff_typesWith_subset {φ ψ : L.Formula α} :
    (φ ⟹[T] ψ) ↔
      T.typesWith (Formula.equivSentence φ) ⊆ T.typesWith (Formula.equivSentence ψ) := by
  change T ⊨ᵇ (φ.imp ψ) ↔ _
  have heq : Formula.equivSentence (φ.imp ψ) =
      (Formula.equivSentence φ).imp (Formula.equivSentence ψ) := rfl
  rw [models_formula_iff_onTheory_models_equivSentence, heq,
    ← CompleteType.setOfPred_mem_eq_univ_iff]
  simp only [eq_univ_iff_forall, mem_ofPred_eq, CompleteType.mem_imp_iff, subset_def,
    CompleteType.mem_typesWith_iff]

/-- Semantic equivalence $\varphi \Leftrightarrow_T \psi$ between $\mathcal{L}$-formulas in free
variables $\alpha$ is equivalent to equality $V_{\widehat{\varphi}} = V_{\widehat{\psi}}$ of their
clopen cylinders in $S_{\alpha}(T)$. -/
theorem iff_iff_typesWith_eq {φ ψ : L.Formula α} :
    (φ ⇔[T] ψ) ↔
      T.typesWith (Formula.equivSentence φ) = T.typesWith (Formula.equivSentence ψ) := by
  rw [iff_iff_imp_and_imp, imp_iff_typesWith_subset, imp_iff_typesWith_subset,
    ← Subset.antisymm_iff]

end StoneEntailment

end Theory

namespace Formula

variable {L : Language.{u, v}} (T : L.Theory) {α : Type w}

/-- The bundled clopen subset $V_{\widehat{\varphi}} \in \mathrm{Clopen}(S_{\alpha}(T))$ of
complete $\alpha$-types over $T$ containing the formula $\varphi$. -/
def clopenTypesWith (φ : L.Formula α) : Clopens (T.CompleteType α) :=
  ⟨T.typesWith (Formula.equivSentence φ),
    _root_.CompleteType.isClopen_typesWith (Formula.equivSentence φ)⟩

/-- Explicit definition of `Formula.clopenTypesWith`. -/
theorem clopenTypesWith_def (φ : L.Formula α) :
    clopenTypesWith T φ =
      ⟨T.typesWith (Formula.equivSentence φ),
        _root_.CompleteType.isClopen_typesWith (Formula.equivSentence φ)⟩ := rfl

/-- The underlying set of `clopenTypesWith T φ` is `T.typesWith (Formula.equivSentence φ)`. -/
@[simp]
theorem coe_clopenTypesWith (φ : L.Formula α) :
    (clopenTypesWith T φ : Set (T.CompleteType α)) = T.typesWith (Formula.equivSentence φ) := rfl

/-- A complete type belongs to `clopenTypesWith T φ` iff it contains `Formula.equivSentence φ`. -/
@[simp, grind =]
theorem mem_clopenTypesWith (φ : L.Formula α) (p : T.CompleteType α) :
    p ∈ clopenTypesWith T φ ↔ Formula.equivSentence φ ∈ p := Iff.rfl

end Formula

namespace Theory.Lindenbaum

section StoneDuality

variable {L : Language.{u, v}} (T : L.Theory) (α : Type w)

/-- Stone duality between the formula Lindenbaum–Tarski Boolean algebra $\mathbf{B}(T, \alpha)$
and the Boolean algebra $\mathrm{Clopen}(S_{\alpha}(T))$ of clopen subsets of the space of
complete $\alpha$-types over $T$. -/
noncomputable def clopensOrderIso : T.Lindenbaum α ≃o Clopens (T.CompleteType α) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (Quotient.lift (Formula.clopenTypesWith T) fun _ _ (h : _ ⇔[T] _) ↦
        Clopens.ext (iff_iff_typesWith_eq.1 h))
      (BoundedLindenbaum.ind₂ fun _ _ ↦ imp_iff_typesWith_subset.symm))
    fun U ↦ by
      obtain ⟨φ, hφ⟩ := CompleteType.isClopen_iff_exists_formula.1 U.isClopen
      exact ⟨BoundedLindenbaum.mk φ, Clopens.ext hφ.symm⟩

/-- `clopensOrderIso` sends `mk φ` to the clopen basic cylinder `Formula.clopenTypesWith T φ`. -/
theorem clopensOrderIso_mk (φ : L.Formula α) :
    clopensOrderIso T α (BoundedLindenbaum.mk φ) = Formula.clopenTypesWith T φ :=
  rfl

/-- The underlying set of `clopensOrderIso T α [φ]_T` is `T.typesWith (Formula.equivSentence φ)`. -/
@[simp]
theorem coe_clopensOrderIso_mk (φ : L.Formula α) :
    (clopensOrderIso T α (BoundedLindenbaum.mk φ) : Set (T.CompleteType α)) =
      T.typesWith (Formula.equivSentence φ) := by
  rw [clopensOrderIso_mk, Formula.coe_clopenTypesWith]

/-- A complete type belongs to `clopensOrderIso T α [φ]_T` iff it contains `Formula.equivSentence
φ`. -/
@[simp, grind =]
theorem mem_clopensOrderIso_mk (φ : L.Formula α) (p : T.CompleteType α) :
    p ∈ clopensOrderIso T α (BoundedLindenbaum.mk φ) ↔ Formula.equivSentence φ ∈ p := by
  rw [clopensOrderIso_mk, Formula.mem_clopenTypesWith]

/-- `(clopensOrderIso T α).symm` maps `clopenTypesWith T φ` to `[φ]_T`. -/
@[simp]
theorem clopensOrderIso_symm_clopenTypesWith (φ : L.Formula α) :
    (clopensOrderIso T α).symm (Formula.clopenTypesWith T φ) = BoundedLindenbaum.mk φ :=
  (clopensOrderIso T α).symm_apply_eq.2 (clopensOrderIso_mk T α φ).symm

end StoneDuality

end Theory.Lindenbaum

end FirstOrder.Language
