module

public import PaperLib.ModelTheory.Semantics.Diagram.Basic

import TauCeti.ModelTheory.Complexity

/-!
# Universal Diagram Embeddability and the Łoś–Tarski Preservation Theorem

This module establishes the universal diagram embeddability criterion relating
$M \models T_{\forall}$, satisfiability of $T_M \cup \mathrm{Diag}_{\mathcal{L}}(M)$, and
embeddability of $M$ into a nonempty model of $T$, develops prenex universal conjunctions, and
proves the Łoś–Tarski substructure preservation theorem for first-order sentences and theories
across arbitrary universes.

## Main declarations

- `FirstOrder.Language.Embedding.model_universalConsequences`,
  `FirstOrder.Language.Theory.model_universalConsequences_iff_isSatisfiable_diagram`,
  `FirstOrder.Language.Theory.isSatisfiable_diagram_iff_exists_embedding`,
  `FirstOrder.Language.Theory.model_universalConsequences_iff_exists_embedding`,
  `FirstOrder.Language.Theory.universalConsequences_tfae`: the three-way universal diagram
  embeddability equivalence between $M \models T_{\forall}$, satisfiability of
  $T_M \cup \mathrm{Diag}_{\mathcal{L}}(M)$, and embeddability of $M$ into a nonempty model of $T$.
- `FirstOrder.Language.BoundedFormula.IsUniversal.castLE`,
  `FirstOrder.Language.BoundedFormula.IsUniversal.liftAt`,
  `FirstOrder.Language.BoundedFormula.IsUniversal.exists_inf`,
  `FirstOrder.Language.Theory.exists_isUniversal_iff_finset`,
  `FirstOrder.Language.Theory.models_of_embedding_of_iff_isUniversal`,
  `FirstOrder.Language.Theory.los_tarski_sentence_iff`,
  `FirstOrder.Language.Theory.los_tarski_sentence_ulift_iff`,
  `FirstOrder.Language.Theory.models_of_embedding_iff_forall_substructure`,
  `FirstOrder.Language.Theory.models_of_embedding_iff_universalConsequences`,
  `FirstOrder.Language.Theory.models_of_embedding_iff_exists_isUniversal`,
  `FirstOrder.Language.Theory.los_tarski_tfae`,
  `FirstOrder.Language.Theory.models_of_universalConsequences_any_universe`,
  `FirstOrder.Language.Theory.models_of_embedding_any_universe`: prenex universal conjunctions and
  the Łoś–Tarski substructure preservation theorem for sentences and theories.
-/

@[expose] public section

universe u v w w' w₁ w₂

namespace FirstOrder.Language

open FirstOrder

/-! ### Universal diagram embeddability criterion -/

section UniversalDiagramEmbeddability

variable {L : Language.{u, v}}

private lemma isQF_constantsVarsEquiv {γ α : Type*} {n : ℕ} {φ : L[[γ]].BoundedFormula α n}
    (hφ : φ.IsQF) : (BoundedFormula.constantsVarsEquiv φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isQF_relabelEquiv {α β : Type*} (g : α ≃ β) {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsQF) : (BoundedFormula.relabelEquiv g φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isQF_equivSentence_symm {γ : Type*} {φ : L[[γ]].Sentence} (hφ : φ.IsQF) :
    (Formula.equivSentence.symm φ).IsQF :=
  isQF_relabelEquiv (Equiv.sumEmpty γ Empty) (isQF_constantsVarsEquiv hφ)

private lemma isQF_restrictFreeVar {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

private lemma isUniversal_iAlls_of_isQF {α β : Type*} [Finite β] {φ : L.Formula (α ⊕ β)}
    (hφ : φ.IsQF) : (φ.iAlls β).IsUniversal := by
  dsimp only [Formula.iAlls]
  exact (hφ.relabel _).isUniversal.alls

/-- Any $\mathcal{L}$-structure $M$ that embeds into a nonempty model $N \models T$ (in any
universe) satisfies all universal consequences $T_{\forall}$ of $T$. -/
theorem Embedding.model_universalConsequences {T : L.Theory} {M : Type w} [L.Structure M]
    {N : Type w'} [L.Structure N] [Nonempty N] [N ⊨ T] (f : M ↪[L] N) :
    M ⊨ T.universalConsequences := by
  have : N ⊨ T.universalConsequences := Theory.model_universalConsequences_of_model
  exact Theory.IsUniversal.models_of_embedding f

/-- For any $\mathcal{L}$-theory $T$ and $\mathcal{L}$-structure $M$, $M \models
T_{\forall}$ if and only if the $\mathcal{L}_M$-theory $T_M \cup \mathrm{Diag}_{\mathcal{L}}(M)$
is satisfiable. -/
theorem Theory.model_universalConsequences_iff_isSatisfiable_diagram {T : L.Theory}
    {M : Type w} [L.Structure M] :
    M ⊨ T.universalConsequences ↔
      ((L.lhomWithConstants M).onTheory T ∪ L.diagram M).IsSatisfiable := by
  refine ⟨fun hMU ↦ ?_, fun ⟨N₀⟩ ↦ ?_⟩
  · rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    classical
    let D : Finset L[[M]].Sentence := F.filter (· ∈ L.diagram M)
    let δ : L[[M]].Sentence := Formula.iInf fun φ : ↥D ↦ (φ : L[[M]].Sentence)
    have hδQF : δ.IsQF :=
      BoundedFormula.IsQF.iInf fun φ ↦ (mem_diagram.mp (Finset.mem_filter.mp φ.property).2).1
    have hMδ : M ⊨ δ := by
      rw [Sentence.Realize, Formula.realize_iInf]
      intro φ
      exact (mem_diagram.mp (Finset.mem_filter.mp φ.property).2).2
    let ψ : L.Formula M := Formula.equivSentence.symm δ
    have hψQF : ψ.IsQF := isQF_equivSentence_symm hδQF
    have hMψ : ψ.Realize (id : M → M) :=
      (Formula.realize_equivSentence_symm_con M δ).mpr hMδ
    let ψ₀ : L.Formula ↥ψ.freeVarFinset := ψ.restrictFreeVar id
    have hψ₀QF : ψ₀.IsQF := isQF_restrictFreeVar hψQF id
    let θ : L.Sentence :=
      (Formula.relabel Sum.inr ψ₀.not).iAlls ↥ψ.freeVarFinset
    have hθU : θ.IsUniversal := by
      have hrel : (Formula.relabel (Sum.inr : ↥ψ.freeVarFinset → Empty ⊕ ↥ψ.freeVarFinset)
          ψ₀.not).IsQF :=
        hψ₀QF.not.relabel _
      exact isUniversal_iAlls_of_isQF hrel
    have hMnotθ : ¬ M ⊨ θ := by
      rw [Sentence.Realize, Formula.realize_iAlls]
      intro hall
      have hsub := hall Subtype.val
      rw [Formula.realize_relabel, Formula.realize_not] at hsub
      apply hsub
      have hval : (fun a : Empty ⊕ ↥ψ.freeVarFinset ↦
          Sum.elim (default : Empty → M) (Subtype.val : ↥ψ.freeVarFinset → M) a) ∘
          (Sum.inr : ↥ψ.freeVarFinset → Empty ⊕ ↥ψ.freeVarFinset) =
          (Subtype.val : ↥ψ.freeVarFinset → M) :=
        rfl
      rw [hval]
      exact (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
        (v := Subtype.val) (xs := default) id (fun _ ↦ rfl)).mpr hMψ
    have hnotModels : ¬ T ⊨ᵇ θ := fun hTθ ↦
      hMnotθ (Theory.realize_sentence_of_mem T.universalConsequences ⟨hθU, hTθ⟩)
    obtain ⟨N₀⟩ := Classical.not_not.mp ((Theory.models_iff_not_satisfiable θ).not.mp hnotModels)
    let N₁ : Theory.ModelType.{u, v, max (max u v) w} (T ∪ {θ.not}) :=
      Theory.ModelType.ulift.{u, v, max u v, w} N₀
    have hN₁T : (N₁ : Type (max (max u v) w)) ⊨ T :=
      N₁.is_model.mono Set.subset_union_left
    have hN₁notθ : ¬ (N₁ : Type (max (max u v) w)) ⊨ θ := by
      have hmem : (N₁ : Type (max (max u v) w)) ⊨ θ.not :=
        Theory.realize_sentence_of_mem (T ∪ {θ.not}) (Set.mem_union_right _ rfl)
      exact (Sentence.realize_not N₁).mp hmem
    rw [Sentence.Realize, Formula.realize_iAlls, not_forall] at hN₁notθ
    obtain ⟨v₀, hv₀⟩ := hN₁notθ
    rw [Formula.realize_relabel, Formula.realize_not, not_not] at hv₀
    have hv₀' : ψ₀.Realize v₀ := by
      simpa only [Function.comp_def, Sum.elim_inr] using hv₀
    let d₀ : N₁ := Classical.choice N₁.nonempty'
    let v : M → N₁ := fun m ↦ if hm : m ∈ ψ.freeVarFinset then v₀ ⟨m, hm⟩ else d₀
    have hN₁ψ : ψ.Realize v :=
      (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
        (v := v₀) (xs := default) v (fun a ↦ by simp [v])).mp hv₀'
    have hN₁δ : @Sentence.Realize L[[M]] N₁
        (@withConstantsStructure L N₁ _ M (constantsOn.structure v)) δ := by
      have hsymm := (Formula.realize_equivSentence_symm (M := (N₁ : Type (max (max u v) w)))
        δ v).mp hN₁ψ
      exact hsymm
    let _ : (constantsOn M).Structure N₁ := constantsOn.structure v
    have hN₁onT : (N₁ : Type (max (max u v) w)) ⊨ (L.lhomWithConstants M).onTheory T :=
      (LHom.onTheory_model (L.lhomWithConstants M) T).mpr hN₁T
    have hN₁F : (N₁ : Type (max (max u v) w)) ⊨ (F : L[[M]].Theory) := by
      refine ⟨fun φ hφF ↦ ?_⟩
      rcases hF hφF with hφT | hφD
      · exact Theory.realize_sentence_of_mem ((L.lhomWithConstants M).onTheory T) hφT
      · rw [Sentence.Realize, Formula.realize_iInf] at hN₁δ
        exact hN₁δ ⟨φ, Finset.mem_filter.mpr ⟨hφF, hφD⟩⟩
    exact Theory.Model.isSatisfiable (N₁ : Type (max (max u v) w))
  · let _ : L.Structure N₀ := (L.lhomWithConstants M).reduct N₀
    have _ : (L.lhomWithConstants M).IsExpansionOn N₀ :=
      (L.lhomWithConstants M).isExpansionOn_reduct N₀
    have _ : (N₀ : Type (max (max u w) v)) ⊨ T :=
      (LHom.onTheory_model (L.lhomWithConstants M) T).mp (N₀.is_model.mono Set.subset_union_left)
    have _ : (N₀ : Type (max (max u w) v)) ⊨ L.diagram M :=
      N₀.is_model.mono Set.subset_union_right
    exact (Embedding.ofModelsDiagram L M N₀).model_universalConsequences

/-- Satisfiability of $T_M \cup \mathrm{Diag}_{\mathcal{L}}(M)$ is equivalent to the existence of
a nonempty model $N \models T$ in `Type (max u v w)` together with an $\mathcal{L}$-embedding
$M \hookrightarrow N$. -/
theorem Theory.isSatisfiable_diagram_iff_exists_embedding {T : L.Theory}
    {M : Type w} [L.Structure M] :
    ((L.lhomWithConstants M).onTheory T ∪ L.diagram M).IsSatisfiable ↔
      ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T),
        Nonempty (M ↪[L] N) := by
  refine ⟨fun ⟨N₀⟩ ↦ ?_, fun ⟨N, _, _, _, ⟨f⟩⟩ ↦ ?_⟩
  · let _ : L.Structure N₀ := (L.lhomWithConstants M).reduct N₀
    have _ : (L.lhomWithConstants M).IsExpansionOn N₀ :=
      (L.lhomWithConstants M).isExpansionOn_reduct N₀
    have hNT : (N₀ : Type (max u v w)) ⊨ T :=
      (LHom.onTheory_model (L.lhomWithConstants M) T).mp (N₀.is_model.mono Set.subset_union_left)
    have _ : (N₀ : Type (max u v w)) ⊨ L.diagram M :=
      N₀.is_model.mono Set.subset_union_right
    exact ⟨N₀, inferInstance, inferInstance, hNT, ⟨Embedding.ofModelsDiagram L M N₀⟩⟩
  · have : M ⊨ T.universalConsequences := f.model_universalConsequences
    exact model_universalConsequences_iff_isSatisfiable_diagram.mp this

/-- Universal embeddability criterion: an $\mathcal{L}$-structure $M$ models $T_{\forall}$
if and only if $M$ embeds into some nonempty model $N \models T$ in `Type (max u v w)`. -/
theorem Theory.model_universalConsequences_iff_exists_embedding {T : L.Theory}
    {M : Type w} [L.Structure M] :
    M ⊨ T.universalConsequences ↔
      ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T),
        Nonempty (M ↪[L] N) :=
  model_universalConsequences_iff_isSatisfiable_diagram.trans
    isSatisfiable_diagram_iff_exists_embedding

/-- Three-way universal diagram embeddability equivalence (`List.TFAE`) for a theory $T$ and an
$\mathcal{L}$-structure $M$. -/
theorem Theory.universalConsequences_tfae (T : L.Theory) (M : Type w) [L.Structure M] :
    List.TFAE
      [M ⊨ T.universalConsequences,
       ((L.lhomWithConstants M).onTheory T ∪ L.diagram M).IsSatisfiable,
       ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T),
         Nonempty (M ↪[L] N)] := by
  tfae_have 1 ↔ 2 := model_universalConsequences_iff_isSatisfiable_diagram
  tfae_have 2 ↔ 3 := isSatisfiable_diagram_iff_exists_embedding
  tfae_finish

end UniversalDiagramEmbeddability

/-! ### Prenex universal conjunctions and the Łoś–Tarski preservation theorem -/

section LosTarski

variable {L : Language.{u, v}}

/-- Bound-arity weakening `castLE` preserves universal bounded formulas. -/
theorem BoundedFormula.IsUniversal.castLE {α : Type*} {l n : ℕ} {φ : L.BoundedFormula α l}
    (hφ : φ.IsUniversal) {h : l ≤ n} : (φ.castLE h).IsUniversal := by
  induction hφ generalizing n with
  | of_isQF hq => exact hq.castLE.isUniversal
  | all _ ih => exact ih.all

/-- Bound-variable lifting `liftAt` preserves universal bounded formulas. -/
theorem BoundedFormula.IsUniversal.liftAt {α : Type*} {n k m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsUniversal) : (φ.liftAt k m).IsUniversal := by
  induction hφ with
  | of_isQF hq => exact hq.liftAt.isUniversal
  | all _ ih => exact ih.castLE.all

private lemma exists_isUniversal_inf_of_isQF {α : Type*} {n : ℕ}
    {θ₂ : L.BoundedFormula α n} (h₂ : θ₂.IsUniversal) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsQF →
      ∃ η : L.BoundedFormula α n, η.IsUniversal ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | @of_isQF _ φ₂ hq₂ =>
    intro θ₁ h₁
    exact ⟨θ₁ ⊓ φ₂, (h₁.inf hq₂).isUniversal, Theory.Iff.refl _⟩
  | @all m ψ _ ih =>
    intro θ₁ h₁
    obtain ⟨η, hηU, hηEq⟩ := ih h₁.liftAt
    refine ⟨η.all, hηU.all, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_all]
    have hstep : ∀ a : M,
        ((θ₁.liftAt 1 m ⊓ ψ).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun ⟨hθ₁, hψ⟩ a ↦ ⟨hθ₁, hψ a⟩, fun h ↦ ?_⟩
    obtain ⟨a₀⟩ : Nonempty M := inferInstance
    exact ⟨(h a₀).1, fun a ↦ (h a).2⟩

/-- The binary conjunction of any two universal bounded $\mathcal{L}$-formulas is semantically
equivalent over the empty theory (`⇔[∅]`, i.e., on all nonempty $\mathcal{L}$-structures) to a
single universal bounded $\mathcal{L}$-formula. -/
theorem BoundedFormula.IsUniversal.exists_inf {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n} (h₁ : θ₁.IsUniversal) (h₂ : θ₂.IsUniversal) :
    ∃ η : L.BoundedFormula α n, η.IsUniversal ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  revert θ₂ h₂
  induction h₁ with
  | of_isQF hq₁ =>
    intro θ₂ h₂
    exact exists_isUniversal_inf_of_isQF h₂ hq₁
  | @all m ψ _ ih =>
    intro θ₂ h₂
    obtain ⟨η, hηU, hηEq⟩ := ih h₂.liftAt
    refine ⟨η.all, hηU.all, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_all]
    have hstep : ∀ a : M,
        ((ψ ⊓ θ₂.liftAt 1 m).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc]
    refine ⟨fun ⟨hψ, hθ₂⟩ a ↦ ⟨hψ a, hθ₂⟩, fun h ↦ ?_⟩
    obtain ⟨a₀⟩ : Nonempty M := inferInstance
    exact ⟨fun a ↦ (h a).1, (h a₀).2⟩

/-- Every finite set of universal $\mathcal{L}$-sentences is semantically equivalent on all
nonempty $\mathcal{L}$-structures (in every universe) to a single universal
$\mathcal{L}$-sentence. -/
theorem Theory.exists_isUniversal_iff_finset {s : Finset L.Sentence}
    (hs : ∀ θ ∈ s, θ.IsUniversal) :
    ∃ θ : L.Sentence, θ.IsUniversal ∧
      (∀ (M : Type*) [L.Structure M] [Nonempty M], M ⊨ θ ↔ M ⊨ (s : L.Theory)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊤, BoundedFormula.IsQF.top.isUniversal, fun M _ _ ↦ ?_⟩
    simp
  | @insert φ s' hnotmem ih =>
    have hφ : φ.IsUniversal := hs φ (Finset.mem_insert_self φ s')
    obtain ⟨η, hηU, hηM⟩ := ih fun ψ hψ ↦ hs ψ (Finset.mem_insert_of_mem hψ)
    obtain ⟨θ, hθU, hθEq⟩ := hφ.exists_inf hηU
    refine ⟨θ, hθU, fun M _ _ ↦ ?_⟩
    have hiff : M ⊨ (φ ⊓ η) ↔ M ⊨ θ := hθEq.models_sentence_iff
    rw [← hiff, Sentence.realize_inf, hηM M, Finset.coe_insert, Theory.model_insert_iff]

/-- Any $\mathcal{L}$-sentence semantically equivalent modulo $T$ to a universal sentence is
preserved downward along $\mathcal{L}$-embeddings between nonempty models of $T$ across arbitrary
universes. -/
theorem Theory.models_of_embedding_of_iff_isUniversal {T : L.Theory} {φ θ : L.Sentence}
    (hθ : θ.IsUniversal) (hiff : φ ⇔[T] θ)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) (hN : N ⊨ φ) :
    M ⊨ φ := by
  have hNθ : N ⊨ θ := (hiff.models_sentence_iff (M := N)).mp hN
  have hMθ : M ⊨ θ := by
    have hbd := hθ.realize_embedding f (v := (default : Empty → M)) (xs := (default : Fin 0 → M))
    rw [Subsingleton.elim (f ∘ default) default, Subsingleton.elim (f ∘ default) default] at hbd
    exact hbd hNθ
  exact (hiff.models_sentence_iff (M := M)).mpr hMθ

/-- Łoś–Tarski theorem for sentences: an $\mathcal{L}$-sentence $\varphi$ is preserved downward
along $\mathcal{L}$-embeddings between nonempty models of $T$ in `Type (max u v)` if and only if
$\varphi$ is semantically equivalent modulo $T$ to a universal $\mathcal{L}$-sentence. -/
theorem Theory.los_tarski_sentence_iff {T : L.Theory} {φ : L.Sentence} :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [M ⊨ T] [N ⊨ T], (M ↪[L] N) → N ⊨ φ → M ⊨ φ) ↔
      ∃ θ : L.Sentence, θ.IsUniversal ∧ (φ ⇔[T] θ) := by
  refine ⟨fun hpres ↦ ?_, fun ⟨θ, hθ, hiff⟩ M N _ _ _ _ _ _ f hN ↦
    models_of_embedding_of_iff_isUniversal hθ hiff f hN⟩
  let U : L.Theory := (T ∪ {φ}).universalConsequences
  have hTU : (T ∪ U) ⊨ᵇ φ := by
    rw [models_iff_not_satisfiable]
    rintro ⟨M₀⟩
    have hM₀TU : (M₀ : Type (max u v)) ⊨ T ∪ U :=
      M₀.is_model.mono Set.subset_union_left
    have hM₀T : (M₀ : Type (max u v)) ⊨ T := hM₀TU.mono Set.subset_union_left
    have hM₀U : (M₀ : Type (max u v)) ⊨ U := hM₀TU.mono Set.subset_union_right
    have hM₀nφ : ¬ (M₀ : Type (max u v)) ⊨ φ := by
      have hmem : (M₀ : Type (max u v)) ⊨ φ.not :=
        realize_sentence_of_mem ((T ∪ U) ∪ {φ.not}) (Set.mem_union_right _ rfl)
      exact (Sentence.realize_not M₀).mp hmem
    obtain ⟨N₀, _, _, hN₀Tφ, ⟨f⟩⟩ :=
      (model_universalConsequences_iff_exists_embedding (T := T ∪ {φ})
        (M := (M₀ : Type (max u v)))).mp hM₀U
    have hN₀T : N₀ ⊨ T := hN₀Tφ.mono Set.subset_union_left
    have hN₀φ : N₀ ⊨ φ :=
      model_singleton_iff.mp (hN₀Tφ.mono Set.subset_union_right)
    exact hM₀nφ (hpres M₀ N₀ f hN₀φ)
  obtain ⟨F, hFsub, hFφ⟩ := models_iff_finset_models.mp hTU
  classical
  let U₀ : Finset L.Sentence := F.filter (· ∈ U)
  have hFU₀ : (F : L.Theory) ⊆ T ∪ (U₀ : L.Theory) := by
    intro ψ hψF
    rcases hFsub hψF with hψT | hψU
    · exact Or.inl hψT
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hψF, hψU⟩))
  have hTU₀φ : (T ∪ (U₀ : L.Theory)) ⊨ᵇ φ :=
    models_of_models_theory (fun _ hψ ↦ models_sentence_of_mem (hFU₀ hψ)) hFφ
  obtain ⟨θ, hθU, hθM⟩ := exists_isUniversal_iff_finset (s := U₀) fun η hη ↦
    (mem_universalConsequences.mp (Finset.mem_filter.mp hη).2).1
  refine ⟨θ, hθU, ?_⟩
  rw [Theory.Iff, models_sentence_iff]
  intro M
  rw [Sentence.realize_iff]
  refine ⟨fun hMφ ↦ ?_, fun hMθ ↦ ?_⟩
  · have hMTφ : (M : Type (max u v)) ⊨ T ∪ {φ} :=
      M.is_model.union (model_singleton_iff.mpr hMφ)
    have hMU₀ : (M : Type (max u v)) ⊨ (U₀ : L.Theory) := ⟨fun η hη ↦
      ((mem_universalConsequences.mp (Finset.mem_filter.mp hη).2).2).realize_sentence M⟩
    exact (hθM M).mpr hMU₀
  · have hMU₀ : (M : Type (max u v)) ⊨ (U₀ : L.Theory) := (hθM M).mp hMθ
    have hMTU₀ : (M : Type (max u v)) ⊨ T ∪ (U₀ : L.Theory) := M.is_model.union hMU₀
    exact hTU₀φ.realize_sentence M

/-- Cross-universe Łoś–Tarski theorem for sentences: downward preservation of $\varphi$ along
$\mathcal{L}$-embeddings from `Type (max u v w₁)` into `Type (max u v w₂)` between nonempty models
of $T$ is equivalent to semantic equivalence of $\varphi$ with a universal sentence modulo $T$. -/
theorem Theory.los_tarski_sentence_ulift_iff {T : L.Theory} {φ : L.Sentence} :
    (∀ (M : Type (max u v w₁)) (N : Type (max u v w₂)) [L.Structure M] [L.Structure N]
      [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T], (M ↪[L] N) → N ⊨ φ → M ⊨ φ) ↔
      ∃ θ : L.Sentence, θ.IsUniversal ∧ (φ ⇔[T] θ) := by
  refine ⟨fun hpres ↦ los_tarski_sentence_iff.mp fun M₀ N₀ _ _ _ _ _ _ f hN₀φ ↦ ?_,
    fun ⟨θ, hθ, hiff⟩ M N _ _ _ _ _ _ f hN ↦
      models_of_embedding_of_iff_isUniversal hθ hiff f hN⟩
  let eM := (_root_.Equiv.ulift.{w₁, max u v}.symm : M₀ ≃ ULift.{w₁} M₀)
  let eN := (_root_.Equiv.ulift.{w₂, max u v}.symm : N₀ ≃ ULift.{w₂} N₀)
  let M₁ := eM.bundledInduced L
  let N₁ := eN.bundledInduced L
  let isoM : M₀ ≃[L] M₁ := eM.bundledInducedEquiv L
  let isoN : N₀ ≃[L] N₁ := eN.bundledInducedEquiv L
  have hM₁ne : Nonempty M₁ := eM.symm.nonempty
  have hN₁ne : Nonempty N₁ := eN.symm.nonempty
  have hM₁T : (M₁ : Type (max u v w₁)) ⊨ T := StrongHomClass.theory_model isoM
  have hN₁T : (N₁ : Type (max u v w₂)) ⊨ T := StrongHomClass.theory_model isoN
  have hN₁φ : (N₁ : Type (max u v w₂)) ⊨ φ := (StrongHomClass.realize_sentence isoN φ).mp hN₀φ
  let f₁ : M₁ ↪[L] N₁ := isoN.toEmbedding.comp (f.comp isoM.symm.toEmbedding)
  have hM₁φ : (M₁ : Type (max u v w₁)) ⊨ φ := hpres M₁ N₁ f₁ hN₁φ
  exact (StrongHomClass.realize_sentence isoM φ).mpr hM₁φ

/-- Embedding preservation of an $\mathcal{L}$-theory $T$ on nonempty structures in
`Type (max u v w)` is equivalent to preservation of $T$ on all nonempty substructures. -/
theorem Theory.models_of_embedding_iff_forall_substructure {T : L.Theory} :
    (∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [N ⊨ T], (M ↪[L] N) → M ⊨ T) ↔
      (∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N] [N ⊨ T]
        (S : L.Substructure N), Nonempty S → S ⊨ T) := by
  refine ⟨fun hemb N _ _ _ S hSne ↦ hemb S N S.subtype, fun hsub M N _ _ hMne _ _ f ↦ ?_⟩
  obtain ⟨m₀⟩ := hMne
  have hRne : Nonempty f.toHom.range := ⟨⟨f m₀, f.toHom.mem_range_self m₀⟩⟩
  have hRT : f.toHom.range ⊨ T := hsub N f.toHom.range hRne
  exact StrongHomClass.theory_model f.equivRange.symm

/-- Embedding preservation of an $\mathcal{L}$-theory $T$ on nonempty structures in
`Type (max u v w)` is equivalent to every nonempty model of $T_{\forall}$ modeling $T$. -/
theorem Theory.models_of_embedding_iff_universalConsequences {T : L.Theory} :
    (∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [N ⊨ T], (M ↪[L] N) → M ⊨ T) ↔
      (∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M],
        M ⊨ T.universalConsequences → M ⊨ T) := by
  refine ⟨fun hemb M _ _ hMU ↦ ?_, fun hU M N _ _ _ _ _ f ↦ hU M f.model_universalConsequences⟩
  obtain ⟨N, _, _, hNT, ⟨f⟩⟩ :=
    (model_universalConsequences_iff_exists_embedding (T := T) (M := M)).mp hMU
  exact hemb M N f

/-- Embedding preservation of an $\mathcal{L}$-theory $T$ on nonempty structures in
`Type (max u v w)` is equivalent to the existence of a universal $\mathcal{L}$-theory $T'$ having
the exact same nonempty models as $T$ in `Type (max u v w)`. -/
theorem Theory.models_of_embedding_iff_exists_isUniversal {T : L.Theory} :
    (∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      [N ⊨ T], (M ↪[L] N) → M ⊨ T) ↔
      ∃ T' : L.Theory, T'.IsUniversal ∧
        ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T' := by
  rw [models_of_embedding_iff_universalConsequences]
  refine ⟨fun hU ↦ ⟨T.universalConsequences, inferInstance, fun M _ _ ↦
      ⟨fun _ ↦ model_universalConsequences_of_model, hU M⟩⟩,
    fun ⟨T', hT'U, hiff⟩ M _ _ hMU ↦ ?_⟩
  obtain ⟨N, _, _, hNT, ⟨f⟩⟩ :=
    (model_universalConsequences_iff_exists_embedding (T := T) (M := M)).mp hMU
  have hNT' : N ⊨ T' := (hiff N).mp hNT
  have hMT' : M ⊨ T' := Theory.IsUniversal.models_of_embedding f
  exact (hiff M).mpr hMT'

/-- Łoś–Tarski substructure preservation theorem for theories (`List.TFAE`): equivalence of
embedding preservation, nonempty substructure preservation, sufficiency of $T_{\forall}$, and
axiomatizability by a universal theory. -/
theorem Theory.los_tarski_tfae (T : L.Theory) :
    List.TFAE
      [∀ (M N : Type (max u v w)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
         [N ⊨ T], (M ↪[L] N) → M ⊨ T,
       ∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N] [N ⊨ T]
         (S : L.Substructure N), Nonempty S → S ⊨ T,
       ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M],
         M ⊨ T.universalConsequences → M ⊨ T,
       ∃ T' : L.Theory, T'.IsUniversal ∧
         ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T'] := by
  tfae_have 1 ↔ 2 := models_of_embedding_iff_forall_substructure
  tfae_have 1 ↔ 3 := models_of_embedding_iff_universalConsequences
  tfae_have 1 ↔ 4 := models_of_embedding_iff_exists_isUniversal
  tfae_finish

/-- Universe-unrestricted transfer for universal axiomatizability: if every nonempty model of
$T_{\forall}$ in `Type (max u v)` models $T$, then $T$ and $T_{\forall}$ have the exact same
nonempty models in every universe `Type w`. -/
theorem Theory.models_of_universalConsequences_any_universe {T : L.Theory}
    (hU : ∀ (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀],
      M₀ ⊨ T.universalConsequences → M₀ ⊨ T)
    (M : Type w) [L.Structure M] [Nonempty M] :
    M ⊨ T ↔ M ⊨ T.universalConsequences := by
  refine ⟨fun _ ↦ model_universalConsequences_of_model, fun hMU ↦ ⟨fun φ hφT ↦ ?_⟩⟩
  by_contra hnotφ
  have hM : M ⊨ T.universalConsequences ∪ {φ.not} :=
    hMU.union (model_singleton_iff.mpr ((Sentence.realize_not M).mpr hnotφ))
  obtain ⟨M₀⟩ := Model.isSatisfiable (T := T.universalConsequences ∪ {φ.not}) M
  have hM₀U : (M₀ : Type (max u v)) ⊨ T.universalConsequences :=
    M₀.is_model.mono Set.subset_union_left
  have hM₀T : (M₀ : Type (max u v)) ⊨ T := hU M₀ hM₀U
  have hM₀φ : (M₀ : Type (max u v)) ⊨ φ := realize_sentence_of_mem T hφT
  have hM₀nφ : (M₀ : Type (max u v)) ⊨ φ.not :=
    realize_sentence_of_mem (T.universalConsequences ∪ {φ.not}) (Set.mem_union_right _ rfl)
  exact ((Sentence.realize_not M₀).mp hM₀nφ) hM₀φ

/-- Universe-unrestricted downward preservation: if $T$ is preserved under embeddings in
`Type (max u v)`, then $T$ is preserved downward along every $\mathcal{L}$-embedding between
nonempty structures across arbitrary universes `Type w₁` and `Type w₂`. -/
theorem Theory.models_of_embedding_any_universe {T : L.Theory}
    (hemb : ∀ (M₀ N₀ : Type (max u v)) [L.Structure M₀] [L.Structure N₀]
      [Nonempty M₀] [Nonempty N₀] [N₀ ⊨ T], (M₀ ↪[L] N₀) → M₀ ⊨ T)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [N ⊨ T] (f : M ↪[L] N) :
    M ⊨ T :=
  (models_of_universalConsequences_any_universe
    (models_of_embedding_iff_universalConsequences.mp hemb) M).mpr
    f.model_universalConsequences

end LosTarski

end FirstOrder.Language
