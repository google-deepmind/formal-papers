module

public import TauCeti.ModelTheory.Complexity

public import PaperLib.ModelTheory.Classification.Basic
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import PaperLib.ModelTheory.Saturation.TupleEquivalence

import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import PaperLib.ModelTheory.Semantics.Diagram.Basic
import PaperLib.ModelTheory.Semantics.Diagram.Examples
import PaperLib.ModelTheory.Semantics.Diagram.LosTarski

/-!
# Substructure Completeness, Stone-Space Type Separation, and Robinson's Model-Completeness Test

Single-sorted semantic criteria for quantifier elimination and model completeness over an
arbitrary first-order language `L`: substructure completeness and elementary-extension
amalgamation, Stone-space complete-type separation and Shoenfield's criterion
(`QE ↔ IsSubstructureComplete`), existential/universal negation dualities and positive Boolean
closure, existential-diagram amalgamation, Robinson's four-way model-completeness test,
universe-polymorphic elementary-embedding lifting, and `[Nontrivial]` witnesses.

## Main declarations

- `Theory.IsSubstructureComplete`, `isPartialElementaryMap_of_elementaryEmbedding_equiv`,
  `Theory.onTheory_models_iff_typesWith_eq`, `Theory.exists_mem_iff_of_completeType_sep`,
  `BoundedFormula.IsQF.equivSentence`, `BoundedFormula.IsQF.equivSentence_symm`,
  `BoundedFormula.unshiftFormula`, `BoundedFormula.unshiftFormula_def`,
  `BoundedFormula.realize_unshiftFormula`, `BoundedFormula.IsQF.unshiftFormula`,
  `Theory.CompleteType.qfEquivalentOnTuples_of_isQF_imp`,
  `Theory.HasQuantifierElimination.isPartialElementaryMap`,
  `Theory.hasQuantifierElimination_iff_isSubstructureComplete`,
  `Theory.IsSubstructureComplete.isPartialElementaryMap`,
  `Theory.IsSubstructureComplete.isModelComplete`.
- `BoundedFormula.IsExistential.exists_isUniversal_not`,
  `BoundedFormula.IsUniversal.exists_isExistential_not`,
  `BoundedFormula.IsExistential.exists_inf`, `BoundedFormula.IsExistential.exists_sup`,
  `BoundedFormula.IsUniversal.exists_sup`,
  `exists_embedding_into_elementary_extension_of_existential_imp`.
- `Theory.isModelComplete_tfae`, `Theory.isModelComplete_iff_reflect_isExistential`,
  `Theory.isModelComplete_iff_reflect_exs_isQF`, `Theory.IsModelComplete.exists_isExistential`,
  `Theory.IsModelComplete.exists_isUniversal`,
  `Theory.IsModelComplete.elementaryEmbeddingOfEmbedding`,
  `exists_nontrivial_isSubstructureComplete`, `exists_nontrivial_not_isSubstructureComplete`.
-/

@[expose] public section

universe u v w w₁ w₂ u₁ u₂

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula Set

section SubstructureCompleteness

variable {L : Language.{u, v}}

/-- A first-order theory `T : L.Theory` is *substructure-complete* if for every pair of nonempty
bundled models `M, N : T.ModelType`, every `L`-substructure `S : L.Substructure M`, and every
`L`-embedding `f : S ↪[L] N`, `(f : ↥(S : Set M) → N)` is partial elementary from `M` into `N`. -/
def Theory.IsSubstructureComplete (T : L.Theory) : Prop :=
  ∀ (M N : T.ModelType.{u, v, max u v}) (S : L.Substructure M) (f : S ↪[L] N),
    L.IsPartialElementaryMap (f : ↥(S : Set M) → N)

/-- Explicit definition of `Theory.IsSubstructureComplete`. -/
theorem Theory.isSubstructureComplete_def (T : L.Theory) :
    T.IsSubstructureComplete =
      ∀ (M N : T.ModelType.{u, v, max u v}) (S : L.Substructure M) (f : S ↪[L] N),
        L.IsPartialElementaryMap (f : ↥(S : Set M) → N) := rfl

/-- Characterization of `Theory.IsSubstructureComplete` via partial elementarity of substructure
embeddings between bundled models. -/
@[simp, grind =] theorem Theory.isSubstructureComplete_iff {T : L.Theory} :
    T.IsSubstructureComplete ↔
      ∀ (M N : T.ModelType.{u, v, max u v}) (S : L.Substructure M) (f : S ↪[L] N),
        L.IsPartialElementaryMap (f : ↥(S : Set M) → N) := Iff.rfl

/-- Elementary-extension and isomorphism amalgamation criterion for partial elementarity: if
`ι₁ : E₁ ↪ₑ[L] M` and `ι₂ : E₂ ↪ₑ[L] N` are elementary embeddings, `e : E₁ ≃[L] E₂` is an
`L`-isomorphism, and `f : S ↪[L] N` factors on every `x : S` through `e` via `ι₁` and `ι₂`, then
`(f : ↥(S : Set M) → N)` is partial elementary from `M` into `N`. -/
theorem isPartialElementaryMap_of_elementaryEmbedding_equiv
    {M : Type w₁} {N : Type w₂} {E₁ : Type u₁} {E₂ : Type u₂}
    [L.Structure M] [L.Structure N] [L.Structure E₁] [L.Structure E₂]
    (ι₁ : E₁ ↪ₑ[L] M) (ι₂ : E₂ ↪ₑ[L] N) (e : E₁ ≃[L] E₂)
    {S : L.Substructure M} (f : S ↪[L] N)
    (hcomm : ∀ x : S, ∃ y : E₁, ι₁ y = x.val ∧ ι₂ (e y) = f x) :
    L.IsPartialElementaryMap (f : ↥(S : Set M) → N) := by
  rw [isPartialElementaryMap_iff]; intro n φ x
  choose y hy₁ hy₂ using fun i : Fin n ↦ hcomm (x i)
  rw [(funext fun i ↦ (hy₁ i).symm : Subtype.val ∘ x = ι₁ ∘ y),
    (funext fun i ↦ (hy₂ i).symm : (f : ↥(S : Set M) → N) ∘ x = ι₂ ∘ e ∘ y),
    ι₁.map_formula, ι₂.map_formula, StrongHomClass.realize_formula]

/-- Semantic monotonicity of substructure completeness: if every nonempty model of `T₂` models
`T₁` and `T₁` is substructure-complete, then `T₂` is substructure-complete. -/
theorem Theory.IsSubstructureComplete.of_models {T₁ T₂ : L.Theory}
    (h : T₁.IsSubstructureComplete)
    (hmod : ∀ M : T₂.ModelType.{u, v, max u v}, (M : Type _) ⊨ T₁) :
    T₂.IsSubstructureComplete :=
  fun M N S f ↦ h (@Theory.ModelType.of L T₁ M _ (hmod M) inferInstance)
    (@Theory.ModelType.of L T₁ N _ (hmod N) inferInstance) S f

/-- Syntactic monotonicity of substructure completeness under theory inclusion `T₁ ⊆ T₂`. -/
theorem Theory.IsSubstructureComplete.mono {T₁ T₂ : L.Theory}
    (h : T₁.IsSubstructureComplete) (hsub : T₁ ⊆ T₂) : T₂.IsSubstructureComplete :=
  h.of_models fun M ↦ M.is_model.mono hsub

end SubstructureCompleteness

section StoneSpaceAndQE

/-- Two `L[[α]]`-sentences `σ` and `δ` are equivalent over the constant-expanded theory
`(L.lhomWithConstants α).onTheory T` if and only if they determine the same clopen set of
complete `α`-types `T.typesWith σ = T.typesWith δ`. -/
theorem Theory.onTheory_models_iff_typesWith_eq {L : Language.{u, v}} {T : L.Theory}
    {α : Type w} (σ δ : L[[α]].Sentence) :
    ((L.lhomWithConstants α).onTheory T ⊨ᵇ σ.iff δ) ↔ T.typesWith σ = T.typesWith δ := by
  have hiff : ((L.lhomWithConstants α).onTheory T ⊨ᵇ σ.iff δ) ↔
      ((L.lhomWithConstants α).onTheory T ⊨ᵇ σ.imp δ) ∧
      ((L.lhomWithConstants α).onTheory T ⊨ᵇ δ.imp σ) := by
    simp only [Theory.models_sentence_iff, Sentence.realize_iff, Sentence.realize_imp,
      iff_iff_implies_and_implies, forall_and]
  rw [hiff, ← Theory.CompleteType.setOfPred_mem_eq_univ_iff,
    ← Theory.CompleteType.setOfPred_mem_eq_univ_iff]
  simp only [mem_ofPred_eq, Theory.CompleteType.mem_imp_iff, Set.ext_iff, mem_univ, iff_true,
    Theory.CompleteType.mem_typesWith_iff]
  exact ⟨fun ⟨h₁, h₂⟩ p ↦ ⟨h₁ p, h₂ p⟩, fun h ↦ ⟨fun p ↦ (h p).mp, fun p ↦ (h p).mpr⟩⟩

/-- **Stone-Space Complete-Type Separation Criterion**: for any sentence set
`Δ : Set L[[α]].Sentence` containing `⊤` and `⊥` and closed under `⊓` and `⊔`, and any sentence
`σ : L[[α]].Sentence`, there exists `δ ∈ Δ` with `(L.lhomWithConstants α).onTheory T ⊨ᵇ σ.iff δ`
if and only if for all complete types `p, q : T.CompleteType α`, `(∀ δ ∈ Δ, δ ∈ p → δ ∈ q)` and
`σ ∈ p` imply `σ ∈ q`. -/
theorem Theory.exists_mem_iff_of_completeType_sep {L : Language.{u, v}} {T : L.Theory}
    {α : Type w} {Δ : Set L[[α]].Sentence}
    (htop : (⊤ : L[[α]].Sentence) ∈ Δ) (hbot : (⊥ : L[[α]].Sentence) ∈ Δ)
    (hinf : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊓ b ∈ Δ) (hsup : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊔ b ∈ Δ)
    (σ : L[[α]].Sentence) :
    (∃ δ ∈ Δ, (L.lhomWithConstants α).onTheory T ⊨ᵇ σ.iff δ) ↔
      ∀ p q : T.CompleteType α, (∀ δ ∈ Δ, δ ∈ p → δ ∈ q) → σ ∈ p → σ ∈ q := by
  refine ⟨fun ⟨δ, hδΔ, hmod⟩ p q hpq hσp ↦ ?_, fun hsep ↦ ?_⟩
  · have heq := (Theory.onTheory_models_iff_typesWith_eq σ δ).mp hmod
    exact Set.ext_iff.mp heq q |>.mpr (hpq δ hδΔ (Set.ext_iff.mp heq p |>.mp hσp))
  · classical
    have hlistInf_mem (l : List L[[α]].Sentence) (hl : ∀ ξ ∈ l, ξ ∈ Δ) : listInf l ∈ Δ := by
      induction l with
      | nil => exact htop
      | cons a _ ih => exact hinf a (hl a List.mem_cons_self) _ (ih fun x hx ↦ hl x (.tail _ hx))
    have hlistSup_mem (l : List L[[α]].Sentence) (hl : ∀ ξ ∈ l, ξ ∈ Δ) : listSup l ∈ Δ := by
      induction l with
      | nil => exact hbot
      | cons a _ ih => exact hsup a (hl a List.mem_cons_self) _ (ih fun x hx ↦ hl x (.tail _ hx))
    have htypesWith_listInf (l : List L[[α]].Sentence) :
        T.typesWith (listInf l) = ⋂ ξ ∈ l, T.typesWith ξ := by
      induction l with
      | nil => simp [Theory.CompleteType.typesWith_top]
      | cons _ _ ih => simp [Theory.CompleteType.typesWith_inf, ih]
    have htypesWith_listSup (l : List L[[α]].Sentence) :
        T.typesWith (listSup l) = ⋃ ξ ∈ l, T.typesWith ξ := by
      rw [listSup_def]; exact Theory.CompleteType.typesWith_foldr_sup l
    let U : Set (T.CompleteType α) := T.typesWith σ
    let V : Set (T.CompleteType α) := T.typesWith (∼σ)
    have hV_cpt : IsCompact V := (_root_.CompleteType.isClosed_typesWith (∼σ)).isCompact
    have hU_cpt : IsCompact U := (_root_.CompleteType.isClosed_typesWith σ).isCompact
    have hp_eta : ∀ p ∈ U, ∃ η ∈ Δ, p ∈ T.typesWith η ∧ T.typesWith η ⊆ U := by
      intro p hp
      have hq_ex : ∀ q : V, ∃ δ ∈ Δ, δ ∈ p ∧ δ ∉ q.val := fun q ↦ by
        by_contra! hall; exact (q.val.not_mem_iff σ).mp q.property (hsep p q.val hall hp)
      choose δq hδq_Δ hδq_p hδq_notq using hq_ex
      have hcovV : V ⊆ ⋃ q : V, T.typesWith (∼(δq q)) := fun q hq ↦
        mem_iUnion.mpr ⟨⟨q, hq⟩, (q.not_mem_iff (δq ⟨q, hq⟩)).mpr (hδq_notq ⟨q, hq⟩)⟩
      obtain ⟨sV, hsV⟩ := hV_cpt.elim_finite_subcover (fun q : V ↦ T.typesWith (∼(δq q)))
        (fun q ↦ _root_.CompleteType.isOpen_typesWith (∼(δq q))) hcovV
      refine ⟨listInf (sV.toList.map δq), hlistInf_mem _ ?_, ?_, ?_⟩
      · intro ξ hξ; rcases List.mem_map.mp hξ with ⟨q, _, rfl⟩; exact hδq_Δ q
      · rw [htypesWith_listInf]; refine mem_iInter₂.mpr fun ξ hξ ↦ ?_
        rcases List.mem_map.mp hξ with ⟨q, _, rfl⟩; exact hδq_p q
      · intro r hr; by_contra hrU
        rcases mem_iUnion₂.mp (hsV ((r.not_mem_iff σ).mpr hrU)) with ⟨q, hqsV, hr_not⟩
        rw [htypesWith_listInf] at hr
        exact (r.not_mem_iff (δq q)).mp hr_not
          (mem_iInter₂.mp hr (δq q) (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqsV, rfl⟩))
    choose ηp hηp_Δ hηp_mem hηp_sub using fun p : U ↦ hp_eta p.val p.property
    obtain ⟨sU, hsU⟩ := hU_cpt.elim_finite_subcover (fun p : U ↦ T.typesWith (ηp p))
      (fun p ↦ _root_.CompleteType.isOpen_typesWith (ηp p))
      (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hηp_mem ⟨p, hp⟩⟩)
    refine ⟨listSup (sU.toList.map ηp), hlistSup_mem _ ?_,
      (Theory.onTheory_models_iff_typesWith_eq σ _).mpr (Subset.antisymm ?_ ?_)⟩
    · intro ξ hξ; rcases List.mem_map.mp hξ with ⟨p, _, rfl⟩; exact hηp_Δ p
    · refine hsU.trans fun r hr ↦ ?_
      rw [htypesWith_listSup]; rcases mem_iUnion₂.mp hr with ⟨p, hpsU, hrp⟩
      exact mem_iUnion₂.mpr ⟨ηp p, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpsU, rfl⟩, hrp⟩
    · rw [htypesWith_listSup]; intro r hr
      rcases mem_iUnion₂.mp hr with ⟨_, hξ, hrξ⟩
      rcases List.mem_map.mp hξ with ⟨p, _, rfl⟩; exact hηp_sub p hrξ

/-- Converting a quantifier-free `L`-formula `φ : L.Formula α` to an `L[[α]]`-sentence via
`Formula.equivSentence` preserves quantifier-freeness (`BoundedFormula.IsQF`). -/
theorem BoundedFormula.IsQF.equivSentence {L : Language.{u, v}} {α : Type*} {φ : L.Formula α}
    (hφ : φ.IsQF) : (Formula.equivSentence φ).IsQF :=
  hφ.mapTermRel.mapTermRel

/-- Converting a quantifier-free `L[[α]]`-sentence `σ` back to an `L`-formula via
`Formula.equivSentence.symm` preserves quantifier-freeness (`BoundedFormula.IsQF`). -/
theorem BoundedFormula.IsQF.equivSentence_symm {L : Language.{u, v}} {α : Type*}
    {σ : L[[α]].Sentence} (hσ : σ.IsQF) : (Formula.equivSentence.symm σ).IsQF :=
  hσ.mapTermRel.mapTermRel

/-- Converts an `L`-formula `ψ : L.Formula (α ⊕ Fin n)` into a bounded formula
`L.BoundedFormula α n` by turning the `Fin n` free variables into bound variables. -/
def BoundedFormula.unshiftFormula {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (ψ : L.Formula (α ⊕ Fin n)) : L.BoundedFormula α n :=
  (BoundedFormula.relabel id ψ).castLE (Nat.add_zero n).le

/-- Explicit definition of `BoundedFormula.unshiftFormula`. -/
theorem BoundedFormula.unshiftFormula_def {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (ψ : L.Formula (α ⊕ Fin n)) :
    BoundedFormula.unshiftFormula ψ = (BoundedFormula.relabel id ψ).castLE (Nat.add_zero n).le :=
  rfl

/-- Realization of `BoundedFormula.unshiftFormula ψ` evaluates `ψ` on `Sum.elim v xs`. -/
@[simp, grind =]
theorem BoundedFormula.realize_unshiftFormula {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} {n : ℕ} (ψ : L.Formula (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.unshiftFormula ψ).Realize v xs ↔ ψ.Realize (Sum.elim v xs) := by
  rw [BoundedFormula.unshiftFormula_def, BoundedFormula.realize_castLE_of_eq (Nat.add_zero n),
    BoundedFormula.realize_relabel, Formula.Realize]
  have hv : (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ id) =
      Sum.elim v xs := by ext (a | i) <;> simp [Fin.castAdd]
  rw [hv, Subsingleton.elim ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) default]

/-- Converting a quantifier-free `L`-formula `ψ : L.Formula (α ⊕ Fin n)` to a bounded formula via
`BoundedFormula.unshiftFormula` preserves quantifier-freeness (`BoundedFormula.IsQF`). -/
theorem BoundedFormula.IsQF.unshiftFormula {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {ψ : L.Formula (α ⊕ Fin n)} (hψ : ψ.IsQF) : (BoundedFormula.unshiftFormula ψ).IsQF := by
  rw [BoundedFormula.unshiftFormula_def]
  exact (hψ.relabel id).castLE

/-- If every quantifier-free `L[[α]]`-sentence in `T.typeOf a₁` also belongs to `T.typeOf a₂`,
then the tuples `a₁` and `a₂` are quantifier-free equivalent (`L.QFEquivalentOnTuples a₁ a₂`). -/
theorem Theory.CompleteType.qfEquivalentOnTuples_of_isQF_imp {L : Language.{u, v}}
    {T : L.Theory} {α : Type w} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂] [M₁ ⊨ T] [M₂ ⊨ T]
    {a₁ : α → M₁} {a₂ : α → M₂}
    (hpq : ∀ δ : L[[α]].Sentence, δ.IsQF → δ ∈ T.typeOf a₁ → δ ∈ T.typeOf a₂) :
    L.QFEquivalentOnTuples a₁ a₂ := by
  rw [qfEquivalentOnTuples_iff]; intro θ hθ
  let δθ : L[[α]].Sentence := Formula.equivSentence θ
  have hδθ_qf : δθ.IsQF := hθ.equivSentence
  have h₁ : δθ ∈ T.typeOf a₁ ↔ θ.Realize a₁ := Theory.CompleteType.formula_mem_typeOf
  have h₂ : δθ ∈ T.typeOf a₂ ↔ θ.Realize a₂ := Theory.CompleteType.formula_mem_typeOf
  refine ⟨fun ha₁ ↦ h₂.mp (hpq δθ hδθ_qf (h₁.mpr ha₁)), fun ha₂ ↦ ?_⟩
  by_contra hna₁
  exact ((T.typeOf a₂).not_mem_iff δθ).mp
    (hpq (∼δθ) hδθ_qf.not (((T.typeOf a₁).not_mem_iff δθ).mpr (mt h₁.mp hna₁)))
    (h₂.mpr ha₂)

private lemma iff_unshiftFormula_of_onTheory_models {L : Language.{u, v}} {T : L.Theory}
    {k n : ℕ} {φ : L.BoundedFormula (Fin k) n} {δ : L[[Fin (k + n)]].Sentence}
    (hmod : (L.lhomWithConstants (Fin (k + n))).onTheory T ⊨ᵇ
      (Formula.equivSentence (φ.toFormula.relabel finSumFinEquiv)).iff δ) :
    φ ⇔[T] BoundedFormula.unshiftFormula
      ((Formula.equivSentence.symm δ).relabel finSumFinEquiv.symm) := by
  have hiff₀ : φ.toFormula.relabel finSumFinEquiv ⇔[T] Formula.equivSentence.symm δ := by
    rw [Theory.iff_iff_typesWith_eq, _root_.Equiv.apply_symm_apply]
    exact (Theory.onTheory_models_iff_typesWith_eq _ δ).mp hmod
  intro M v xs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_unshiftFormula, Formula.realize_relabel,
    ← hiff₀.realize_iff (M := M) (v := Sum.elim v xs ∘ finSumFinEquiv.symm),
    Formula.realize_relabel]
  have hcomp : (Sum.elim v xs ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = Sum.elim v xs := by
    ext x; simp
  rw [hcomp, BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Under `T.HasQuantifierElimination`, every `L`-embedding `f : S ↪[L] N` from a substructure
`S : L.Substructure M` of a nonempty model `M ⊨ T` into a nonempty model `N ⊨ T` (in arbitrary
universes `w₁, w₂`) is partial elementary from `M` into `N`. -/
theorem Theory.HasQuantifierElimination.isPartialElementaryMap {L : Language.{u, v}}
    {T : L.Theory} (hQE : T.HasQuantifierElimination)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    {S : L.Substructure M} (f : S ↪[L] N) :
    L.IsPartialElementaryMap (f : ↥(S : Set M) → N) := by
  rw [isPartialElementaryMap_iff]
  intro n φ (x : Fin n → S)
  obtain ⟨ψ, hQF, hIff⟩ := hQE (Fin n) 0 φ
  have hM : φ.Realize (S.subtype ∘ x) ↔ ψ.Realize (S.subtype ∘ x) default := hIff.realize_bd_iff
  have hN : φ.Realize (f ∘ x) ↔ ψ.Realize (f ∘ x) default := hIff.realize_bd_iff
  have hS_M := hQF.realize_embedding S.subtype (v := x) (xs := default)
  have hS_N := hQF.realize_embedding f (v := x) (xs := default)
  rw [Subsingleton.elim (S.subtype ∘ (default : Fin 0 → S)) default] at hS_M
  rw [Subsingleton.elim (f ∘ (default : Fin 0 → S)) default] at hS_N
  exact hM.trans (hS_M.trans (hS_N.symm.trans hN.symm))

/-- **Shoenfield's Substructure-Completeness Criterion**: a first-order theory `T : L.Theory`
admits quantifier elimination if and only if `T` is substructure-complete. -/
theorem Theory.hasQuantifierElimination_iff_isSubstructureComplete {L : Language.{u, v}}
    {T : L.Theory} : T.HasQuantifierElimination ↔ T.IsSubstructureComplete := by
  refine ⟨fun hQE M N _ f ↦ hQE.isPartialElementaryMap f, fun hSC ↦ ?_⟩
  rw [Theory.hasQuantifierElimination_iff_fin]
  intro k n φ
  let φ₀ : L.Formula (Fin (k + n)) := φ.toFormula.relabel finSumFinEquiv
  let σ : L[[Fin (k + n)]].Sentence := Formula.equivSentence φ₀
  let Δ_QF : Set L[[Fin (k + n)]].Sentence := {δ | δ.IsQF}
  have hex : ∃ δ ∈ Δ_QF, (L.lhomWithConstants (Fin (k + n))).onTheory T ⊨ᵇ σ.iff δ := by
    rw [Theory.exists_mem_iff_of_completeType_sep (Δ := Δ_QF) IsQF.top isQF_bot
      (fun _ ha _ hb ↦ ha.inf hb) (fun _ ha _ hb ↦ ha.sup hb)]
    intro p q hpq hσp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) q
    have hqf_eq : L.QFEquivalentOnTuples a₁ a₂ :=
      Theory.CompleteType.qfEquivalentOnTuples_of_isQF_imp hpq
    let S₁ : L.Substructure M₁ := Substructure.closure L (range a₁)
    let f₁ : S₁ ↪[L] M₂ := (Substructure.subtype _).comp hqf_eq.closureRangeEquiv.toEmbedding
    have hpe := isPartialElementaryMap_iff.mp (hSC M₁ M₂ S₁ f₁) (k + n) φ₀
      (fun i ↦ ⟨a₁ i, Substructure.subset_closure (mem_range_self i)⟩)
    have hx₁_f : (f₁ : ↥(S₁ : Set M₁) → M₂) ∘
        (fun i ↦ ⟨a₁ i, Substructure.subset_closure (mem_range_self i)⟩) = a₂ :=
      funext fun i ↦ congrArg Subtype.val (hqf_eq.closureRangeEquiv_apply_range i)
    rw [show Subtype.val ∘ (fun i ↦ (⟨a₁ i, Substructure.subset_closure (mem_range_self i)⟩ :
      ↥(S₁ : Set M₁))) = a₁ from rfl, hx₁_f] at hpe
    exact Theory.CompleteType.formula_mem_typeOf.mpr
      (hpe.mp (Theory.CompleteType.formula_mem_typeOf.mp hσp))
  obtain ⟨δ, hδ_qf, hmod⟩ := hex
  exact ⟨_, (hδ_qf.equivSentence_symm.relabel _).unshiftFormula,
    iff_unshiftFormula_of_onTheory_models hmod⟩

/-- Cross-universe partial elementarity for substructure-complete theories: if
`T.IsSubstructureComplete`, then every `L`-embedding `f : S ↪[L] N` from a substructure
`S : L.Substructure M` of a nonempty model `M ⊨ T` into a nonempty model `N ⊨ T` (in arbitrary
universes `w₁, w₂`) is partial elementary from `M` into `N`. -/
theorem Theory.IsSubstructureComplete.isPartialElementaryMap {L : Language.{u, v}}
    {T : L.Theory} (hSC : T.IsSubstructureComplete)
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    {S : L.Substructure M} (f : S ↪[L] N) :
    L.IsPartialElementaryMap (f : ↥(S : Set M) → N) :=
  (Theory.hasQuantifierElimination_iff_isSubstructureComplete.mpr hSC).isPartialElementaryMap f

/-- Every substructure-complete theory is model-complete. -/
theorem Theory.IsSubstructureComplete.isModelComplete {L : Language.{u, v}} {T : L.Theory}
    (hSC : T.IsSubstructureComplete) : T.IsModelComplete :=
  (Theory.hasQuantifierElimination_iff_isSubstructureComplete.mpr hSC).isModelComplete

end StoneSpaceAndQE

section RobinsonTest

variable {L : Language.{u, v}}

/-- Bound-arity weakening `castLE` preserves existential bounded formulas. -/
theorem BoundedFormula.IsExistential.castLE {α : Type*} {l n : ℕ} {φ : L.BoundedFormula α l}
    (hφ : φ.IsExistential) {h : l ≤ n} : (φ.castLE h).IsExistential := by
  induction hφ generalizing n with
  | of_isQF hq => exact hq.castLE.isExistential
  | ex _ ih => exact ih.ex

/-- Bound-variable lifting `liftAt` preserves existential bounded formulas. -/
theorem BoundedFormula.IsExistential.liftAt {α : Type*} {n k m : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) : (φ.liftAt k m).IsExistential := by
  induction hφ with | of_isQF hq => exact hq.liftAt.isExistential | ex _ ih => exact ih.castLE.ex

/-- Variable relabeling preserves existential bounded formulas. -/
theorem BoundedFormula.IsExistential.relabel {α β : Type*} {m k : ℕ}
    {φ : L.BoundedFormula α k} (hφ : φ.IsExistential) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsExistential := by
  induction hφ with
  | of_isQF hq => exact (hq.relabel g).isExistential
  | ex _ ih => rw [BoundedFormula.relabel_ex]; exact ih.ex

/-- Variable relabeling preserves universal bounded formulas. -/
theorem BoundedFormula.IsUniversal.relabel {α β : Type*} {m k : ℕ}
    {φ : L.BoundedFormula α k} (hφ : φ.IsUniversal) (g : α → β ⊕ Fin m) :
    (φ.relabel g).IsUniversal := by
  induction hφ with
  | of_isQF hq => exact (hq.relabel g).isUniversal
  | all _ ih => rw [BoundedFormula.relabel_all]; exact ih.all

/-- Existentially quantifying all bound-variable slots preserves `BoundedFormula.IsExistential`. -/
theorem BoundedFormula.IsExistential.exs {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsExistential) : φ.exs.IsExistential := by
  induction n with | zero => exact hφ | succ _ ih => exact ih hφ.ex

/-- Pushing negation through an existential bounded formula yields a universal bounded formula. -/
theorem BoundedFormula.IsExistential.isUniversal_pushNeg {α : Type*} {k : ℕ}
    {φ : L.BoundedFormula α k} (hφ : φ.IsExistential) : (pushNeg φ).IsUniversal := by
  induction hφ with
  | of_isQF hq => rw [hq.pushNeg]; exact hq.not.isUniversal
  | ex _ ih => rw [pushNeg_ex]; exact ih.all

/-- Pushing negation through a universal bounded formula yields an existential bounded formula. -/
theorem BoundedFormula.IsUniversal.isExistential_pushNeg {α : Type*} {k : ℕ}
    {φ : L.BoundedFormula α k} (hφ : φ.IsUniversal) : (pushNeg φ).IsExistential := by
  induction hφ with
  | of_isQF hq => rw [hq.pushNeg]; exact hq.not.isExistential
  | all _ ih => rw [pushNeg_all]; exact ih.ex

/-- Negation duality: the negation `∼φ` of an existential bounded formula `φ` is semantically
equivalent over `∅` to a universal bounded formula. -/
theorem BoundedFormula.IsExistential.exists_isUniversal_not {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsExistential) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsUniversal ∧ (∼φ ⇔[∅] ψ) :=
  ⟨pushNeg φ, hφ.isUniversal_pushNeg,
    fun _ v xs ↦ BoundedFormula.realize_iff.mpr (realize_pushNeg φ v xs).symm⟩

/-- Negation duality: the negation `∼φ` of a universal bounded formula `φ` is semantically
equivalent over `∅` to an existential bounded formula. -/
theorem BoundedFormula.IsUniversal.exists_isExistential_not {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsUniversal) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsExistential ∧ (∼φ ⇔[∅] ψ) :=
  ⟨pushNeg φ, hφ.isExistential_pushNeg,
    fun _ v xs ↦ BoundedFormula.realize_iff.mpr (realize_pushNeg φ v xs).symm⟩

private lemma exists_isExistential_inf_of_isQF {α : Type*} {n : ℕ}
    {θ₂ : L.BoundedFormula α n} (h₂ : θ₂.IsExistential) :
    ∀ {θ₁ : L.BoundedFormula α n}, θ₁.IsQF →
      ∃ η : L.BoundedFormula α n, η.IsExistential ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  induction h₂ with
  | @of_isQF _ φ₂ hq₂ => exact fun h₁ ↦ ⟨_, (h₁.inf hq₂).isExistential, Theory.Iff.refl _⟩
  | @ex m ψ _ ih =>
    intro θ₁ h₁; obtain ⟨η, hηE, hηEq⟩ := ih h₁.liftAt
    refine ⟨η.ex, hηE.ex, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_ex]
    have hstep : ∀ a : M,
        ((θ₁.liftAt 1 m ⊓ ψ).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc, exists_and_left]

/-- The binary conjunction `θ₁ ⊓ θ₂` of two existential bounded formulas is semantically
equivalent over `∅` to an existential bounded formula. -/
theorem BoundedFormula.IsExistential.exists_inf {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n} (h₁ : θ₁.IsExistential) (h₂ : θ₂.IsExistential) :
    ∃ η : L.BoundedFormula α n, η.IsExistential ∧ ((θ₁ ⊓ θ₂) ⇔[∅] η) := by
  revert θ₂ h₂
  induction h₁ with
  | of_isQF hq₁ => exact fun h₂ ↦ exists_isExistential_inf_of_isQF h₂ hq₁
  | @ex m ψ _ ih =>
    intro θ₂ h₂; obtain ⟨η, hηE, hηEq⟩ := ih h₂.liftAt
    refine ⟨η.ex, hηE.ex, fun M v xs ↦ ?_⟩
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      BoundedFormula.realize_ex]
    have hstep : ∀ a : M,
        ((ψ ⊓ θ₂.liftAt 1 m).Realize v (Fin.snoc xs a) ↔ η.Realize v (Fin.snoc xs a)) :=
      fun a ↦ hηEq.realize_bd_iff
    simp_rw [← hstep, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      Fin.snoc_comp_castSucc, exists_and_right]

/-- The binary disjunction `θ₁ ⊔ θ₂` of two existential bounded formulas is semantically
equivalent over `∅` to an existential bounded formula. -/
theorem BoundedFormula.IsExistential.exists_sup {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n} (h₁ : θ₁.IsExistential) (h₂ : θ₂.IsExistential) :
    ∃ η : L.BoundedFormula α n, η.IsExistential ∧ ((θ₁ ⊔ θ₂) ⇔[∅] η) := by
  obtain ⟨u₁, hu₁, hiff₁⟩ := h₁.exists_isUniversal_not
  obtain ⟨u₂, hu₂, hiff₂⟩ := h₂.exists_isUniversal_not
  obtain ⟨u, hu, hiff_inf⟩ := hu₁.exists_inf hu₂
  obtain ⟨η, hη, hiff_not⟩ := hu.exists_isExistential_not
  exact ⟨η, hη, (BoundedFormula.sup_iff_not_inf_not θ₁ θ₂).trans
    (((hiff₁.inf hiff₂).trans hiff_inf).not.trans hiff_not)⟩

/-- The binary disjunction `θ₁ ⊔ θ₂` of two universal bounded formulas is semantically equivalent
over `∅` to a universal bounded formula. -/
theorem BoundedFormula.IsUniversal.exists_sup {α : Type*} {n : ℕ}
    {θ₁ θ₂ : L.BoundedFormula α n} (h₁ : θ₁.IsUniversal) (h₂ : θ₂.IsUniversal) :
    ∃ η : L.BoundedFormula α n, η.IsUniversal ∧ ((θ₁ ⊔ θ₂) ⇔[∅] η) := by
  obtain ⟨e₁, he₁, hiff₁⟩ := h₁.exists_isExistential_not
  obtain ⟨e₂, he₂, hiff₂⟩ := h₂.exists_isExistential_not
  obtain ⟨e, he, hiff_inf⟩ := he₁.exists_inf he₂
  obtain ⟨η, hη, hiff_not⟩ := he.exists_isUniversal_not
  exact ⟨η, hη, (BoundedFormula.sup_iff_not_inf_not θ₁ θ₂).trans
    (((hiff₁.inf hiff₂).trans hiff_inf).not.trans hiff_not)⟩

private lemma isExistential_iExs_of_isQF {α γ : Type*} [Finite γ]
    {φ : L.Formula (α ⊕ γ)} (hφ : φ.IsQF) : (φ.iExs γ).IsExistential :=
  (hφ.relabel _).isExistential.exs

private lemma lhomWithConstantsMap_isExpansionOn {α β M : Type*}
    [L.Structure M] {f : α → β} {vα : α → M} {vβ : β → M} (h : vβ ∘ f = vα) :
    @LHom.IsExpansionOn L[[α]] L[[β]] (L.lhomWithConstantsMap f) M
      (@withConstantsStructure L M _ α (constantsOn.structure vα))
      (@withConstantsStructure L M _ β (constantsOn.structure vβ)) := by
  let _ : (constantsOn α).Structure M := constantsOn.structure vα
  let _ : (constantsOn β).Structure M := constantsOn.structure vβ
  refine ⟨fun {n} fn _ ↦ ?_, fun {_} R _ ↦ by cases R with | inl _ => rfl | inr r => exact r.elim⟩
  cases fn with
  | inl _ => rfl
  | inr c => cases n with | zero => exact congrFun h c | succ _ => exact isEmptyElim c

private lemma lhomWithConstantsMap_isExpansionOn_reduct {α β N : Type*}
    [instβ : L[[β]].Structure N] (f : α → β) :
    @LHom.IsExpansionOn L[[α]] L[[β]] (L.lhomWithConstantsMap f) N
      (@withConstantsStructure L N ((L.lhomWithConstants β).reduct N) α
        (constantsOn.structure fun a ↦ (L.con (f a) : N))) instβ := by
  let _ : L.Structure N := (L.lhomWithConstants β).reduct N
  let _ : (constantsOn α).Structure N := constantsOn.structure fun a ↦ (L.con (f a) : N)
  refine ⟨fun {n} fn xs ↦ ?_, fun {_} R _ ↦ by cases R with | inl _ => rfl | inr r => exact r.elim⟩
  cases fn with
  | inl _ => rfl
  | inr c => cases n with | zero => rw [Unique.eq_default xs]; rfl | succ _ => exact isEmptyElim c

/-- **Existential-Diagram Amalgamation into an Elementary Extension**: if `M₂` is nonempty and
tuples `a₁ : β → M₁`, `a₂ : β → M₂` transfer existential `L`-formulas forward
(`ψ.Realize a₁ → ψ.Realize a₂`), then there exist a nonempty `N : Type (max u v w₁ w₂)`,
`j : M₂ ↪ₑ[L] N`, and `g : M₁ ↪[L] N` with `∀ i, g (a₁ i) = j (a₂ i)`. -/
theorem exists_embedding_into_elementary_extension_of_existential_imp
    {β : Type w} {M₁ : Type w₁} {M₂ : Type w₂} [L.Structure M₁] [L.Structure M₂]
    [Nonempty M₂] (a₁ : β → M₁) (a₂ : β → M₂)
    (hex : ∀ (ψ : L.Formula β), ψ.IsExistential → ψ.Realize a₁ → ψ.Realize a₂) :
    ∃ (N : Type (max u v w₁ w₂)) (_ : L.Structure N) (_ : Nonempty N)
      (j : M₂ ↪ₑ[L] N) (g : M₁ ↪[L] N), ∀ i : β, g (a₁ i) = j (a₂ i) := by
  classical
  let γ : Type (max w₁ w₂) := M₁ ⊕ M₂
  let inlM : L[[M₁]] →ᴸ L[[γ]] := L.lhomWithConstantsMap Sum.inl
  let inrM : L[[M₂]] →ᴸ L[[γ]] := L.lhomWithConstantsMap Sum.inr
  let eqSet : Set L[[γ]].Sentence :=
    {ξ | ∃ i : β, ξ = Term.equal (L.con (Sum.inl (a₁ i) : γ)).term
      (L.con (Sum.inr (a₂ i) : γ)).term}
  let Γ : L[[γ]].Theory :=
    inrM.onTheory (L.elementaryDiagram M₂) ∪ inlM.onTheory (L.diagram M₁) ∪ eqSet
  have hsat : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro F hF
    let F_D : Finset L[[γ]].Sentence := F.filter (· ∈ inlM.onTheory (L.diagram M₁))
    let F_eq : Finset L[[γ]].Sentence := F.filter (· ∈ eqSet)
    choose δf hδf_mem hδf_eq using fun ξ : ↥F_D ↦ (Finset.mem_filter.mp ξ.property).2
    choose idx hidx_eq using fun ξ : ↥F_eq ↦ (Finset.mem_filter.mp ξ.property).2
    let δ_conj : L[[M₁]].Sentence := listInf (F_D.attach.toList.map δf)
    have hδ_qf : δ_conj.IsQF := IsQF.listInf fun _ hs ↦ by
      rcases List.mem_map.mp hs with ⟨ξ, _, rfl⟩; exact (mem_diagram.mp (hδf_mem ξ)).1
    have hδ_M₁ : M₁ ⊨ δ_conj := by
      rw [Sentence.Realize, Formula.Realize, realize_listInf]
      intro _ hs; rcases List.mem_map.mp hs with ⟨ξ, _, rfl⟩; exact (mem_diagram.mp (hδf_mem ξ)).2
    let ψ_D : L.Formula M₁ := Formula.equivSentence.symm δ_conj
    have hψ_D_M₁ : ψ_D.Realize (id : M₁ → M₁) :=
      (Formula.realize_equivSentence_symm_con M₁ δ_conj).mpr hδ_M₁
    let S : Finset M₁ := ψ_D.freeVarFinset ∪ F_eq.attach.image (fun ξ ↦ a₁ (idx ξ))
    let eS : ↥S ≃ Fin S.card := S.equivFin
    let ψ_S : L.Formula (Fin S.card) :=
      ψ_D.restrictFreeVar (fun x ↦ eS ⟨x.val, Finset.mem_union_left _ x.property⟩)
    let eq_list : List (L.Formula (β ⊕ Fin S.card)) :=
      F_eq.attach.toList.map fun ξ ↦
        Term.equal (Term.var (Sum.inr (eS ⟨a₁ (idx ξ),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ξ))⟩)))
          (Term.var (Sum.inl (idx ξ)))
    have heq_qf : (listInf eq_list).IsQF := IsQF.listInf fun _ hs ↦ by
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact (IsAtomic.equal _ _).isQF
    let matrix : L.Formula (β ⊕ Fin S.card) := ψ_S.relabel Sum.inr ⊓ listInf eq_list
    have hmatrix_qf : matrix.IsQF :=
      ((hδ_qf.equivSentence_symm.restrictFreeVar _).relabel _).inf heq_qf
    have hθ_M₁ : (matrix.iExs (Fin S.card)).Realize a₁ := by
      rw [Formula.realize_iExs]
      refine ⟨fun k ↦ (eS.symm k).val, Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
      · dsimp only [ψ_S]; rw [Formula.realize_relabel, Sum.elim_comp_inr]
        exact (BoundedFormula.realize_restrictFreeVar (id : M₁ → M₁) (fun _ ↦ by simp)).mpr hψ_D_M₁
      · rw [Formula.Realize, realize_listInf]; intro χ hχ
        rcases List.mem_map.mp hχ with ⟨_, _, rfl⟩; rw [← Formula.Realize, Formula.realize_equal]
        simp
    obtain ⟨ys, hys⟩ := Formula.realize_iExs.mp
      (hex _ (isExistential_iExs_of_isQF hmatrix_qf) hθ_M₁)
    rcases Formula.realize_inf.mp hys with ⟨hys_D, hys_eq⟩
    let valM₁ : M₁ → M₂ := fun m ↦
      if hm : m ∈ S then ys (eS ⟨m, hm⟩) else Classical.choice inferInstance
    have hval_S : ∀ m (hm : m ∈ S), valM₁ m = ys (eS ⟨m, hm⟩) :=
      fun _ hm ↦ dite_eq_left_of_eq_true (eq_true hm)
    have hψ_D_M₂ : ψ_D.Realize valM₁ := by
      dsimp only [ψ_S] at hys_D; rw [Formula.realize_relabel, Sum.elim_comp_inr] at hys_D
      exact (BoundedFormula.realize_restrictFreeVar valM₁
        (fun x ↦ (hval_S x.val (Finset.mem_union_left _ x.property)).symm)).mp hys_D
    let valγ : γ → M₂ := Sum.elim valM₁ id
    let _ : (constantsOn γ).Structure M₂ := constantsOn.structure valγ
    have hinl_exp := lhomWithConstantsMap_isExpansionOn (L := L)
      (f := (Sum.inl : M₁ → γ)) (vα := valM₁) (vβ := valγ) rfl
    have hinr_exp := lhomWithConstantsMap_isExpansionOn (L := L)
      (f := (Sum.inr : M₂ → γ)) (vα := id) (vβ := valγ) rfl
    have hM₂_F : M₂ ⊨ (F : L[[γ]].Theory) := ⟨fun χ hχ ↦ by
      rcases hF hχ with (⟨ξ, hξ, rfl⟩ | hFD) | hFeq
      · exact (@LHom.realize_onSentence L[[M₂]] L[[γ]] M₂ inferInstance inferInstance
          inrM hinr_exp ξ).mpr hξ
      · have hχD : χ ∈ F_D := Finset.mem_filter.mpr ⟨hχ, hFD⟩
        have heq_χ : inlM.onSentence (δf ⟨χ, hχD⟩) = χ := hδf_eq ⟨χ, hχD⟩
        rw [← heq_χ]
        let _ : (constantsOn M₁).Structure M₂ := constantsOn.structure valM₁
        have hδ_M₂ : M₂ ⊨ δ_conj :=
          (Formula.realize_equivSentence_symm M₂ δ_conj valM₁).mp hψ_D_M₂
        refine (@LHom.realize_onSentence L[[M₁]] L[[γ]] M₂ inferInstance inferInstance
          inlM hinl_exp (δf ⟨χ, hχD⟩)).mpr ?_
        rw [Sentence.Realize, Formula.Realize, realize_listInf] at hδ_M₂
        exact hδ_M₂ _ (List.mem_map.mpr
          ⟨⟨χ, hχD⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
      · have hχeq : χ ∈ F_eq := Finset.mem_filter.mpr ⟨hχ, hFeq⟩
        have heq_χ : χ = _ := hidx_eq ⟨χ, hχeq⟩
        rw [heq_χ, Sentence.Realize, Formula.realize_equal]
        simp only [Term.realize_constants]
        change valM₁ (a₁ (idx ⟨χ, hχeq⟩)) = a₂ (idx ⟨χ, hχeq⟩)
        rw [hval_S _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨χ, hχeq⟩)))]
        rw [Formula.Realize, realize_listInf] at hys_eq
        have hmem_eq := hys_eq _ (List.mem_map.mpr
          ⟨⟨χ, hχeq⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
        rw [← Formula.Realize, Formula.realize_equal] at hmem_eq; simpa using hmem_eq⟩
    exact Theory.Model.isSatisfiable M₂
  obtain ⟨N₀⟩ := hsat
  let _ : L.Structure N₀ := (L.lhomWithConstants γ).reduct N₀
  have _ : (L.lhomWithConstants γ).IsExpansionOn N₀ :=
    (L.lhomWithConstants γ).isExpansionOn_reduct N₀
  let jFun : M₂ → N₀ := fun y ↦ (L.con (Sum.inr y : γ) : N₀)
  let gFun : M₁ → N₀ := fun x ↦ (L.con (Sum.inl x : γ) : N₀)
  have hj_mod : @Theory.Model L[[M₂]] N₀
      (@withConstantsStructure L N₀ _ M₂ (constantsOn.structure jFun))
      (L.elementaryDiagram M₂) := by
    let _ : (constantsOn M₂).Structure N₀ := constantsOn.structure jFun
    have hinr_N₀ := lhomWithConstantsMap_isExpansionOn_reduct (L := L) (N := N₀) (Sum.inr : M₂ → γ)
    exact ⟨fun ξ hξ ↦ (@LHom.realize_onSentence L[[M₂]] L[[γ]] N₀ inferInstance N₀.struc
      inrM hinr_N₀ ξ).mp (Theory.realize_sentence_of_mem Γ (Or.inl (Or.inl ⟨ξ, hξ, rfl⟩)))⟩
  have hg_mod : @Theory.Model L[[M₁]] N₀
      (@withConstantsStructure L N₀ _ M₁ (constantsOn.structure gFun)) (L.diagram M₁) := by
    let _ : (constantsOn M₁).Structure N₀ := constantsOn.structure gFun
    have hinl_N₀ := lhomWithConstantsMap_isExpansionOn_reduct (L := L) (N := N₀) (Sum.inl : M₁ → γ)
    exact ⟨fun ξ hξ ↦ (@LHom.realize_onSentence L[[M₁]] L[[γ]] N₀ inferInstance N₀.struc
      inlM hinl_N₀ ξ).mp (Theory.realize_sentence_of_mem Γ (Or.inl (Or.inr ⟨ξ, hξ, rfl⟩)))⟩
  let j : M₂ ↪ₑ[L] N₀ :=
    (ElementaryEmbedding.equivModelsElementaryDiagram L M₂ N₀).symm ⟨jFun, hj_mod⟩
  let g : M₁ ↪[L] N₀ := (Embedding.equivModelsDiagram L M₁ N₀).symm ⟨gFun, hg_mod⟩
  refine ⟨N₀, inferInstance, inferInstance, j, g, fun i ↦ ?_⟩
  have heq_N₀ : N₀ ⊨ Term.equal (L.con (Sum.inl (a₁ i) : γ)).term
      (L.con (Sum.inr (a₂ i) : γ)).term := Theory.realize_sentence_of_mem Γ (Or.inr ⟨i, rfl⟩)
  rw [Sentence.Realize, Formula.realize_equal] at heq_N₀
  simpa only [Term.realize_constants, Embedding.equivModelsDiagram_symm_apply,
    ElementaryEmbedding.equivModelsElementaryDiagram_symm_apply, g, j, gFun, jFun] using heq_N₀

private lemma isUniversal_toFormula {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsUniversal) : φ.toFormula.IsUniversal := by
  induction hφ with
  | of_isQF hq => exact hq.toFormula.isUniversal
  | all _ ih => exact (ih.relabel _).all

private lemma isExistential_mapTermRel {L' : Language} {α β : Type*} {n : ℕ}
    {ft : ∀ k, L.Term (α ⊕ Fin k) → L'.Term (β ⊕ Fin k)} {fr : ∀ k, L.Relations k → L'.Relations k}
    {φ : L.BoundedFormula α n} (hφ : φ.IsExistential) :
    (φ.mapTermRel ft fr fun _ ↦ id).IsExistential := by
  induction hφ with
  | of_isQF hq => exact hq.mapTermRel.isExistential
  | ex _ ih => exact ih.ex

private lemma isExistential_equivSentence {α : Type*} {φ : L.Formula α}
    (hφ : φ.IsExistential) : (Formula.equivSentence φ).IsExistential :=
  isExistential_mapTermRel (isExistential_mapTermRel hφ)

private lemma isExistential_equivSentence_symm {α : Type*} {σ : L[[α]].Sentence}
    (hσ : σ.IsExistential) : (Formula.equivSentence.symm σ).IsExistential :=
  isExistential_mapTermRel (isExistential_mapTermRel hσ)

private lemma isExistential_mapFreeVar {α β : Type*} (g : α → β) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsExistential) : (φ.mapFreeVar g).IsExistential := by
  induction hφ with | of_isQF hq => exact (hq.mapFreeVar g).isExistential | ex _ ih => exact ih.ex

private lemma exists_isExistential_of_fin {T : L.Theory}
    (hFin : ∀ (k n : ℕ) (θ : L.BoundedFormula (Fin k) n),
      ∃ ψ : L.BoundedFormula (Fin k) n, ψ.IsExistential ∧ (θ ⇔[T] ψ))
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsExistential ∧ (φ ⇔[T] ψ) := by
  classical
  let s : Finset α := φ.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  obtain ⟨ψ₀, hψ₀, hIff⟩ := hFin s.card n (φ.restrictFreeVar e)
  let g : Fin s.card → α := fun k ↦ (e.symm k).val
  refine ⟨ψ₀.mapFreeVar g, isExistential_mapFreeVar g hψ₀, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_mapFreeVar]
  exact (BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [g])).symm.trans
    (hIff.realize_bd_iff (M := M) (v := v ∘ g) (xs := xs))

private lemma exists_isExistential_iff_of_isUniversal_of_reflect {T : L.Theory}
    (hrefl : ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N) (k : ℕ)
      (ψ : L.Formula (Fin k)), ψ.IsExistential → ∀ a : Fin k → M,
        ψ.Realize (f ∘ a) → ψ.Realize a)
    {k n : ℕ} {φ : L.BoundedFormula (Fin k) n} (hφ : φ.IsUniversal) :
    ∃ ψ : L.BoundedFormula (Fin k) n, ψ.IsExistential ∧ (φ ⇔[T] ψ) := by
  let φ₀ : L.Formula (Fin (k + n)) := φ.toFormula.relabel finSumFinEquiv
  have hφ₀_U : φ₀.IsUniversal := (isUniversal_toFormula hφ).relabel _
  let σ : L[[Fin (k + n)]].Sentence := Formula.equivSentence φ₀
  let Δ_E : Set L[[Fin (k + n)]].Sentence :=
    {δ | ∃ η : L[[Fin (k + n)]].Sentence, η.IsExistential ∧ (δ ⇔[∅] η)}
  have hinf_E : ∀ a ∈ Δ_E, ∀ b ∈ Δ_E, a ⊓ b ∈ Δ_E := fun _ ⟨η₁, h₁, hiff₁⟩ _ ⟨η₂, h₂, hiff₂⟩ ↦
    let ⟨η, hη, hiff⟩ := h₁.exists_inf h₂; ⟨η, hη, (hiff₁.inf hiff₂).trans hiff⟩
  have hsup_E : ∀ a ∈ Δ_E, ∀ b ∈ Δ_E, a ⊔ b ∈ Δ_E := fun _ ⟨η₁, h₁, hiff₁⟩ _ ⟨η₂, h₂, hiff₂⟩ ↦
    let ⟨η, hη, hiff⟩ := h₁.exists_sup h₂; ⟨η, hη, (hiff₁.sup hiff₂).trans hiff⟩
  have hex_Δ : ∃ δ ∈ Δ_E, (L.lhomWithConstants (Fin (k + n))).onTheory T ⊨ᵇ σ.iff δ := by
    rw [Theory.exists_mem_iff_of_completeType_sep (Δ := Δ_E)
      ⟨⊤, IsQF.top.isExistential, Theory.Iff.refl _⟩
      ⟨⊥, isQF_bot.isExistential, Theory.Iff.refl _⟩ hinf_E hsup_E]
    intro p q hpq hσp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T) q
    obtain ⟨N, _, _, j, g, hcomm⟩ :=
      exists_embedding_into_elementary_extension_of_existential_imp a₁ a₂ fun ψ hψ ha₁ ↦
        Theory.CompleteType.formula_mem_typeOf.mp
          (hpq (Formula.equivSentence ψ) ⟨_, isExistential_equivSentence hψ, Theory.Iff.refl _⟩
            (Theory.CompleteType.formula_mem_typeOf.mpr ha₁))
    let N_mod : T.ModelType.{u, v, max u v} :=
      @Theory.ModelType.of L T N _ ((j.theory_model_iff T).mp M₂.is_model) inferInstance
    obtain ⟨θ_not, hθ_not_E, hθ_not_iff⟩ := hφ₀_U.exists_isExistential_not
    have hφ₀_N : φ₀.Realize (g ∘ a₁) := by
      by_contra hnN
      have hθ_M₁ : Formula.Realize θ_not a₁ := hrefl M₁ N_mod g (k + n) θ_not hθ_not_E a₁
        ((hθ_not_iff.realize_iff (M := N) (v := g ∘ a₁)).mp hnN)
      exact ((hθ_not_iff.realize_iff (M := M₁) (v := a₁)).mpr hθ_M₁)
        (Theory.CompleteType.formula_mem_typeOf.mp hσp)
    rw [(funext hcomm : (g : M₁ → N) ∘ a₁ = j ∘ a₂)] at hφ₀_N
    exact Theory.CompleteType.formula_mem_typeOf.mpr ((j.map_formula φ₀ a₂).mp hφ₀_N)
  obtain ⟨δ, ⟨η, hη_E, hδη_iff⟩, hmod⟩ := hex_Δ
  exact ⟨_, (((isExistential_equivSentence_symm hη_E).relabel _).relabel id).castLE,
    iff_unshiftFormula_of_onTheory_models (Theory.Iff.trans hmod (hδη_iff.mono (empty_subset _)))⟩

private lemma exists_exs_isQF_of_isExistential {α : Type*}
    {n : ℕ} {ψ : L.BoundedFormula α n} (hψ : ψ.IsExistential) :
    ∃ (m : ℕ) (θ : L.BoundedFormula (α ⊕ Fin n) m),
      θ.IsQF ∧ ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ θ.exs.Realize (Sum.elim v xs) := by
  induction hψ with
  | @of_isQF n φ hq =>
    refine ⟨0, φ.toFormula, hq.toFormula, fun v xs ↦ ?_⟩
    change φ.Realize v xs ↔ φ.toFormula.Realize (Sum.elim v xs)
    rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  | @ex n χ _ ih =>
    obtain ⟨m, θ, hθ_qf, hθ_iff⟩ := ih
    have hθ_step : ∀ {k : ℕ} (η : L.BoundedFormula (α ⊕ Fin (n + 1)) k), η.IsQF →
        ∃ η' : L.BoundedFormula (α ⊕ Fin n) (k + 1), η'.IsQF ∧
          ∀ {M : Type w} [L.Structure M] (v : α → M) (xs : Fin n → M) (a : M) (ys : Fin k → M),
            η.Realize (Sum.elim v (Fin.snoc xs a)) ys ↔
              η'.Realize (Sum.elim v xs) (Fin.snoc ys a) := by
      intro k η hη
      let gk : (α ⊕ Fin (n + 1)) ⊕ Fin k → (α ⊕ Fin n) ⊕ Fin (k + 1) :=
        Sum.elim (Sum.elim (fun a ↦ Sum.inl (Sum.inl a))
          (Fin.lastCases (Sum.inr (Fin.last k)) (fun i ↦ Sum.inl (Sum.inr i))))
          (fun j ↦ Sum.inr j.castSucc)
      have hval : ∀ {M : Type w} (v : α → M) (xs : Fin n → M) (a : M) (ys : Fin k → M),
          Sum.elim (Sum.elim v xs) (Fin.snoc ys a) ∘ gk =
            Sum.elim (Sum.elim v (Fin.snoc xs a)) ys := fun v xs a ys ↦ by
        ext ((_ | i) | j)
        · rfl
        · exact Fin.lastCases (by simp [gk]) (fun _ ↦ by simp [gk]) i
        · simp [gk]
      induction hη with
      | falsum => exact ⟨⊥, isQF_bot, fun _ _ _ _ ↦ Iff.rfl⟩
      | of_isAtomic hA =>
        cases hA with
        | equal t₁ t₂ =>
          refine ⟨(t₁.relabel gk).bdEqual (t₂.relabel gk), (IsAtomic.equal _ _).isQF,
            fun v xs a ys ↦ ?_⟩
          simp only [BoundedFormula.realize_bdEqual, Term.realize_relabel, hval]
        | rel R ts =>
          exact ⟨R.boundedFormula (fun i ↦ (ts i).relabel gk), (IsAtomic.rel _ _).isQF,
            fun v xs a ys ↦ by simp only [BoundedFormula.realize_rel, Term.realize_relabel, hval]⟩
      | imp _ _ ih₁ ih₂ =>
        obtain ⟨η₁, hη₁, hr₁⟩ := ih₁; obtain ⟨η₂, hη₂, hr₂⟩ := ih₂
        exact ⟨η₁.imp η₂, hη₁.imp hη₂, fun v xs a ys ↦ by
          simp only [BoundedFormula.realize_imp, hr₁ v xs a ys, hr₂ v xs a ys]⟩
    obtain ⟨θ', hθ'_qf, hθ'_real⟩ := hθ_step θ hθ_qf
    refine ⟨m + 1, θ', hθ'_qf, fun v xs ↦ ?_⟩
    rw [BoundedFormula.realize_ex, BoundedFormula.realize_exs]
    exact ⟨fun ⟨a, ha⟩ ↦
        let ⟨ys, hys⟩ := BoundedFormula.realize_exs.mp ((hθ_iff v (Fin.snoc xs a)).mp ha)
        ⟨Fin.snoc ys a, (hθ'_real v xs a ys).mp hys⟩,
      fun ⟨ys, hys⟩ ↦ ⟨ys (Fin.last m), (hθ_iff v (Fin.snoc xs (ys (Fin.last m)))).mpr
        (BoundedFormula.realize_exs.mpr ⟨Fin.init ys,
          (hθ'_real v xs (ys (Fin.last m)) (Fin.init ys)).mpr (by rwa [Fin.snoc_init_self])⟩)⟩⟩

private lemma map_formula_of_exists_isExistential {T : L.Theory}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) {m : ℕ}
    (φ : L.Formula (Fin m))
    (hpos : ∃ ψ : L.BoundedFormula (Fin m) 0, ψ.IsExistential ∧ (φ ⇔[T] ψ))
    (hneg : ∃ ψ : L.BoundedFormula (Fin m) 0, ψ.IsExistential ∧ (∼φ ⇔[T] ψ))
    (x : Fin m → M) : φ.Realize (f ∘ x) ↔ φ.Realize x := by
  refine ⟨fun hN ↦ ?_, fun hM ↦ ?_⟩
  · obtain ⟨ψ, hψ_E, hiff_not⟩ := hneg; by_contra hnM
    have hN_ψ := hψ_E.realize_embedding f
      ((hiff_not.realize_bd_iff (M := M) (v := x) (xs := default)).mp hnM)
    rw [Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] at hN_ψ
    exact ((hiff_not.realize_bd_iff (M := N) (v := f ∘ x) (xs := default)).mpr hN_ψ) hN
  · obtain ⟨ψ, hψ_E, hiff⟩ := hpos
    have hN_ψ := hψ_E.realize_embedding f
      ((hiff.realize_bd_iff (M := M) (v := x) (xs := default)).mp hM)
    rw [Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] at hN_ψ
    exact (hiff.realize_bd_iff (M := N) (v := f ∘ x) (xs := default)).mpr hN_ψ

/-- **Robinson's Test for Model Completeness**: for `T : L.Theory`, the following are equivalent:
(1) `T.IsModelComplete`; (2) every `L`-embedding `f : M ↪[L] N` between `M, N : T.ModelType`
reflects existential formulas; (3) every `φ : L.BoundedFormula α n` (`α : Type`) is `T`-equivalent
to an existential bounded formula; (4) every `φ : L.BoundedFormula α n` (`α : Type`) is
`T`-equivalent to a universal bounded formula. -/
theorem Theory.isModelComplete_tfae (T : L.Theory) :
    List.TFAE
      [T.IsModelComplete,
       ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N) (k : ℕ) (ψ : L.Formula (Fin k)),
         ψ.IsExistential → ∀ a : Fin k → M, ψ.Realize (f ∘ a) → ψ.Realize a,
       ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
         ∃ ψ : L.BoundedFormula α n, ψ.IsExistential ∧ (φ ⇔[T] ψ),
       ∀ (α : Type) (n : ℕ) (φ : L.BoundedFormula α n),
         ∃ ψ : L.BoundedFormula α n, ψ.IsUniversal ∧ (φ ⇔[T] ψ)] := by
  tfae_have 1 → 2 := by
    intro hMC M N f k ψ _ a hN; obtain ⟨g, hg⟩ := hMC M N f
    have hg_comp : (g : M → N) ∘ a = f ∘ a := by rw [hg]
    exact (g.map_formula ψ a).mp (hg_comp.symm ▸ hN)
  tfae_have 2 → 3 := by
    intro hrefl α n φ
    have hFinU : ∀ (k m : ℕ) (θ : L.BoundedFormula (Fin k) m),
        ∃ ψ : L.BoundedFormula (Fin k) m, ψ.IsUniversal ∧ (θ ⇔[T] ψ) := by
      intro k m θ; induction θ with
      | falsum => exact ⟨⊥, isQF_bot.isUniversal, Theory.Iff.refl _⟩
      | equal t₁ t₂ => exact ⟨_, (IsAtomic.equal t₁ t₂).isUniversal, Theory.Iff.refl _⟩
      | rel R ts => exact ⟨_, (IsAtomic.rel R ts).isUniversal, Theory.Iff.refl _⟩
      | imp θ₁ θ₂ ih₁ ih₂ =>
        obtain ⟨u₁, hu₁, hiff₁⟩ := ih₁; obtain ⟨u₂, hu₂, hiff₂⟩ := ih₂
        obtain ⟨e₁, he₁, hiff_e₁⟩ := exists_isExistential_iff_of_isUniversal_of_reflect hrefl hu₁
        obtain ⟨nu₁, hnu₁, hnot_e₁⟩ := he₁.exists_isUniversal_not
        obtain ⟨ψ, hψ, hsup⟩ := hnu₁.exists_sup hu₂
        have he₁_not : ∼θ₁ ⇔[T] nu₁ :=
          (hiff₁.trans hiff_e₁).not.trans (hnot_e₁.mono (empty_subset T))
        exact ⟨ψ, hψ, (BoundedFormula.imp_iff_not_sup θ₁ θ₂).trans
          ((he₁_not.sup hiff₂).trans (hsup.mono (empty_subset T)))⟩
      | all _ ih => obtain ⟨u, hu, hiff⟩ := ih; exact ⟨u.all, hu.all, hiff.all⟩
    refine exists_isExistential_of_fin (fun k m θ ↦ ?_) φ
    obtain ⟨u, hu, h₁⟩ := hFinU k m (∼θ); obtain ⟨ψ, hψ, h₂⟩ := hu.exists_isExistential_not
    exact ⟨ψ, hψ, (BoundedFormula.iff_not_not θ).trans (h₁.not.trans (h₂.mono (empty_subset T)))⟩
  tfae_have 3 → 4 := by
    intro hE α n φ; obtain ⟨e, he, h₁⟩ := hE α n (∼φ)
    obtain ⟨ψ, hψ, h₂⟩ := he.exists_isUniversal_not
    exact ⟨ψ, hψ, (BoundedFormula.iff_not_not φ).trans (h₁.not.trans (h₂.mono (empty_subset T)))⟩
  tfae_have 4 → 3 := by
    intro hU α n φ; obtain ⟨u, hu, h₁⟩ := hU α n (∼φ)
    obtain ⟨ψ, hψ, h₂⟩ := hu.exists_isExistential_not
    exact ⟨ψ, hψ, (BoundedFormula.iff_not_not φ).trans (h₁.not.trans (h₂.mono (empty_subset T)))⟩
  tfae_have 3 → 1 := fun hE M N f ↦
    ⟨{ toFun := f
       map_formula' := fun m φ x ↦
         map_formula_of_exists_isExistential f φ (hE (Fin m) 0 φ) (hE (Fin m) 0 (∼φ)) x }, rfl⟩
  tfae_finish

/-- Existential-reflection criterion for model completeness: `T.IsModelComplete` holds if and only
if every `L`-embedding between bundled models of `T` reflects existential formulas. -/
theorem Theory.isModelComplete_iff_reflect_isExistential {T : L.Theory} :
    T.IsModelComplete ↔
      ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N) (k : ℕ) (ψ : L.Formula (Fin k)),
        ψ.IsExistential → ∀ a : Fin k → M, ψ.Realize (f ∘ a) → ψ.Realize a :=
  (Theory.isModelComplete_tfae T).out 1 2

/-- Primitive existential-reflection criterion for model completeness: `T.IsModelComplete` holds
if and only if every `L`-embedding between bundled models of `T` reflects primitive existential
formulas `θ.exs` with `θ : L.BoundedFormula (Fin k) m` quantifier-free. -/
theorem Theory.isModelComplete_iff_reflect_exs_isQF {T : L.Theory} :
    T.IsModelComplete ↔
      ∀ (M N : T.ModelType.{u, v, max u v}) (f : M ↪[L] N) (k m : ℕ)
        (θ : L.BoundedFormula (Fin k) m), θ.IsQF →
        ∀ a : Fin k → M, θ.exs.Realize (f ∘ a) → θ.exs.Realize a := by
  rw [Theory.isModelComplete_iff_reflect_isExistential]
  refine ⟨fun hrefl M N f k m θ hθ a hN ↦
    hrefl M N f k θ.exs hθ.isExistential.exs a hN, fun hprim M N f k ψ hψ a hN ↦ ?_⟩
  obtain ⟨m, θ, hθ_qf, hθ_iff⟩ := exists_exs_isQF_of_isExistential.{u, v, max u v} hψ
  let proj : Fin k ⊕ Fin 0 → Fin k := Sum.elim id Fin.elim0
  let θ₀ : L.BoundedFormula (Fin k) m := θ.mapFreeVar proj
  have hθ₀_qf : θ₀.IsQF := hθ_qf.mapFreeVar proj
  have hreal_exs : ∀ {P : Type (max u v)} [L.Structure P] (x : Fin k → P),
      ψ.Realize x ↔ θ₀.exs.Realize x := fun {P} _ x ↦ by
    rw [Formula.Realize, hθ_iff x default, BoundedFormula.realize_exs, BoundedFormula.realize_exs]
    refine exists_congr fun ys ↦ ?_
    dsimp only [θ₀]; rw [BoundedFormula.realize_mapFreeVar]
    rw [(funext fun | .inl _ => rfl | .inr j => j.elim0 :
      x ∘ proj = Sum.elim x (default : Fin 0 → P))]
  exact (hreal_exs a).mpr (hprim M N f k m θ₀ hθ₀_qf a ((hreal_exs (f ∘ a)).mp hN))

/-- **Universe-Polymorphic Existential Reduction for Model-Complete Theories**: if
`T.IsModelComplete`, then every bounded formula `φ : L.BoundedFormula α n` with `α : Type w` in
any universe `w` is `T`-equivalent to an existential bounded formula. -/
theorem Theory.IsModelComplete.exists_isExistential {T : L.Theory} (hMC : T.IsModelComplete)
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsExistential ∧ (φ ⇔[T] ψ) := by
  have h3 : ∀ (β : Type) (m : ℕ) (θ : L.BoundedFormula β m),
      ∃ ψ : L.BoundedFormula β m, ψ.IsExistential ∧ (θ ⇔[T] ψ) :=
    ((Theory.isModelComplete_tfae T).out 1 3).mp hMC
  exact exists_isExistential_of_fin (fun k m θ ↦ h3 (Fin k) m θ) φ

/-- **Universe-Polymorphic Universal Reduction for Model-Complete Theories**: if
`T.IsModelComplete`, then every bounded formula `φ : L.BoundedFormula α n` with `α : Type w` in
any universe `w` is `T`-equivalent to a universal bounded formula. -/
theorem Theory.IsModelComplete.exists_isUniversal {T : L.Theory} (hMC : T.IsModelComplete)
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsUniversal ∧ (φ ⇔[T] ψ) := by
  obtain ⟨e, he_E, hiff_not⟩ := hMC.exists_isExistential (∼φ)
  obtain ⟨ψ, hψ_U, hnot_e⟩ := he_E.exists_isUniversal_not
  exact ⟨ψ, hψ_U, (BoundedFormula.iff_not_not φ).trans
    (hiff_not.not.trans (hnot_e.mono (empty_subset T)))⟩

/-- **Universe-Polymorphic Lifting of Embeddings under Model Completeness**: if
`T.IsModelComplete`, then any `L`-embedding `f : M ↪[L] N` between nonempty models `M : Type w₁`
and `N : Type w₂` of `T` in arbitrary universes upgrades to an elementary embedding `M ↪ₑ[L] N`
with the same underlying map. -/
noncomputable def Theory.IsModelComplete.elementaryEmbeddingOfEmbedding {T : L.Theory}
    (hMC : T.IsModelComplete) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T]
    (f : M ↪[L] N) : M ↪ₑ[L] N where
  toFun := f
  map_formula' := by
    intro m φ x
    exact map_formula_of_exists_isExistential f φ
      (hMC.exists_isExistential φ) (hMC.exists_isExistential (∼φ)) x

/-- Underlying map of `Theory.IsModelComplete.elementaryEmbeddingOfEmbedding`. -/
theorem Theory.IsModelComplete.elementaryEmbeddingOfEmbedding_def {T : L.Theory}
    (hMC : T.IsModelComplete) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) :
    (hMC.elementaryEmbeddingOfEmbedding f).toFun = f := rfl

/-- Coercion of `hMC.elementaryEmbeddingOfEmbedding f` to a function agrees with `f`. -/
@[simp, grind =] theorem Theory.IsModelComplete.coe_elementaryEmbeddingOfEmbedding {T : L.Theory}
    (hMC : T.IsModelComplete) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) :
    ((hMC.elementaryEmbeddingOfEmbedding f : M ↪ₑ[L] N) : M → N) = f := rfl

/-- Evaluation of `hMC.elementaryEmbeddingOfEmbedding f` at `x` equals `f x`. -/
@[simp, grind =] theorem Theory.IsModelComplete.elementaryEmbeddingOfEmbedding_apply {T : L.Theory}
    (hMC : T.IsModelComplete) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] (f : M ↪[L] N) (x : M) :
    hMC.elementaryEmbeddingOfEmbedding f x = f x := rfl

end RobinsonTest

section NontrivialWitnesses

/-- Non-vacuity witness for `Theory.IsSubstructureComplete` on a satisfiable theory with a
`[Nontrivial]` model. -/
theorem exists_nontrivial_isSubstructureComplete :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ T.IsSubstructureComplete := by
  obtain ⟨L, T, M, hStr, hNT, hMod, hQE⟩ := exists_nontrivial_hasQuantifierElimination
  exact ⟨L, T, M, hStr, hNT, hMod,
    Theory.hasQuantifierElimination_iff_isSubstructureComplete.mp hQE⟩

/-- Non-tautology witness for `Theory.IsSubstructureComplete` on `UnaryPredLang` (`T = ∅`,
`[Nontrivial]` model `Fin 2`). -/
theorem exists_nontrivial_not_isSubstructureComplete :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ ¬ T.IsSubstructureComplete := by
  let _ : UnaryPredLang.Structure (Fin 2) := UnaryPredLang.finTwoEmptyStructure
  exact ⟨UnaryPredLang, ∅, Fin 2, UnaryPredLang.finTwoEmptyStructure, inferInstance, inferInstance,
    fun hSC ↦ UnaryPredLang.not_isModelComplete_empty hSC.isModelComplete⟩

end NontrivialWitnesses

end FirstOrder.Language
