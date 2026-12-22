module

public import PaperLib.ModelTheory.MultiSorted.CompleteType
public import PaperLib.ModelTheory.MultiSorted.FlatFormula

import PaperLib.ModelTheory.MultiSorted.Compactness

/-!
# Multi-Sorted Stone-Space Compactness and Flat Separation

This module establishes compactness of the multi-sorted Stone space `MSTheory.CompleteType` and
proves flat separation of theories and disjoint closed subsets on `MSTheory.CompleteType` via
`S₀`-flat sentences along a language morphism `ϕ : L₀ →ᴸ L`.

## Main declarations

- `FirstOrder.MSLanguage.MSTheory.CompleteType.instCompactSpace`: compactness of the Stone space
  `T.CompleteType α` of complete multi-sorted `α`-types.
- `FirstOrder.MSLanguage.MSTheory.SeparatedByOnCompleteTypes`,
  `FirstOrder.MSLanguage.MSTheory.SeparatedByFlatOnCompleteTypes`: separation of sentence sets on
  `T.CompleteType α` by a sentence fragment `Δ` and by `S₀`-flat `L₀[[α]]`-sentences.
- `FirstOrder.MSLanguage.MSTheory.exists_subset_models_iff_separatedByOnCompleteTypes`,
  `FirstOrder.MSLanguage.MSTheory.exists_flat_interpolant_iff_separatedByFlatOnCompleteTypes`,
  `FirstOrder.MSLanguage.MSTheory.exists_flat_interpolant_iff_forall_completeType`,
  `FirstOrder.MSLanguage.MSTheory.exists_clopen_flat_interpolant_of_disjoint_isClosed`:
  Stone-space flat separation criteria for theories and disjoint closed subsets.
-/

@[expose] public section

section TypeSpaceSeparation

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w z₁

namespace FirstOrder.MSLanguage

open Filter Set TopologicalSpace
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Any subtheory of a satisfiable multi-sorted theory is satisfiable. -/
lemma MSTheory.IsSatisfiable.mono {T₁ T₂ : L.MSTheory} (h : T₂.IsSatisfiable) (hsub : T₁ ⊆ T₂) :
    T₁.IsSatisfiable := by
  obtain ⟨M₀, inst₀, hM₀⟩ := h
  exact ⟨M₀, inst₀, fun φ hφ ↦ hM₀ φ (hsub hφ)⟩

/-- A multi-sorted theory `T` semantically entails a sentence `φ` if and only if `T ∪ {∼φ}` is
unsatisfiable. -/
lemma MSTheory.modelsBoundedFormula_sentence_iff_not_isSatisfiable {T : L.MSTheory}
    {φ : L.MSSentence} :
    (T ⊨ᵇ φ) ↔ ¬ MSTheory.IsSatisfiable (T ∪ {∼φ}) := by
  refine ⟨fun hmod ⟨M₀, inst₀, hM₀⟩ ↦ ?_, fun hunsat M₀ inst₀ hM₀ v xs ↦ ?_⟩
  · let _ := inst₀
    have hnot : M₀ ⊨ ∼φ := hM₀ (∼φ) (Or.inr rfl)
    have hT : M₀ ⊨ T := fun ψ hψ ↦ hM₀ ψ (Or.inl hψ)
    exact hnot (hmod M₀ hT (fun _ ↦ Empty.elim) BVar.elimNil)
  · by_contra hnv
    let _ := inst₀
    rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs] at hnv
    refine hunsat ⟨M₀, inst₀, fun ψ hψ ↦ ?_⟩
    rcases hψ with hT | rfl
    · exact hM₀ ψ hT
    · exact hnv

/-- A complete type `p : T.CompleteType α` containing `Φ` contains every sentence semantically
entailed by `T` (translated to `L[[α]]`) together with `Φ`. -/
lemma MSTheory.CompleteType.mem_of_models_union {T : L.MSTheory} {α : S → Type z₁}
    {p : T.CompleteType α} {Φ : Set L[[α]].MSSentence} (hΦ : Φ ⊆ (p : L[[α]].MSTheory))
    {σ : L[[α]].MSSentence} (hmod : ((L.lhomWithConstants α).onTheory T ∪ Φ) ⊨ᵇ σ) :
    σ ∈ p := by
  refine (p.mem_or_not_mem σ).resolve_right fun hnot ↦ ?_
  have hunsat := MSTheory.modelsBoundedFormula_sentence_iff_not_isSatisfiable.mp hmod
  refine hunsat (p.isSatisfiable.mono ?_)
  rw [union_subset_iff, union_subset_iff, singleton_subset_iff]
  exact ⟨⟨p.subset', hΦ⟩, hnot⟩

/-- The set of complete `α`-types over `T` containing a sentence set `Φ` is nonempty if and only
if the translated theory of `T` together with `Φ` is satisfiable. -/
lemma MSTheory.CompleteType.setOf_subset_nonempty_iff {T : L.MSTheory} {α : S → Type z₁}
    (Φ : L[[α]].MSTheory) :
    ({p : T.CompleteType α | Φ ⊆ ↑p}).Nonempty ↔
      ((L.lhomWithConstants α).onTheory T ∪ Φ).IsSatisfiable := by
  refine ⟨fun ⟨p, hp⟩ ↦ p.isSatisfiable.mono (union_subset p.subset' hp),
    fun ⟨M₀, inst₀, hM₀⟩ ↦ ?_⟩
  let _ := inst₀
  have _ : ∀ s, Small.{max (max u z₁) v w} (M₀ s) := fun _ ↦ small_self _
  refine ⟨⟨L[[α]].completeTheory M₀, fun ψ hψ ↦ hM₀ ψ (Or.inl hψ),
    isMaximal_completeTheory M₀⟩, fun ψ hψ ↦ hM₀ ψ (Or.inr hψ)⟩

namespace MSTheory.CompleteType

/-- Compactness of the Stone space `T.CompleteType α` of complete multi-sorted `α`-types. -/
instance instCompactSpace {T : L.MSTheory} {α : S → Type z₁} :
    CompactSpace (T.CompleteType α) where
  isCompact_univ := by
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro F _
    refine ⟨⟨{φ : L[[α]].MSSentence | {p : T.CompleteType α | φ ∈ p} ∈ F}, ?_, ?_⟩,
      mem_univ _, ?_⟩
    · intro φ hφ
      exact F.mem_of_superset Filter.univ_mem fun p _ ↦ p.subset' hφ
    · rw [MSTheory.isMaximal_iff, MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
      refine ⟨fun x hx ↦ ?_, fun φ ↦ ?_⟩
      · have hmem :
            (⋂ φ ∈ x, {p : T.CompleteType α | φ ∈ p}) ∈ (F : Filter (T.CompleteType α)) :=
          (Filter.biInter_finset_mem x).mpr fun φ hφ ↦ hx hφ
        obtain ⟨p, hp⟩ := F.neBot.nonempty_of_mem hmem
        exact p.isSatisfiable.mono fun φ hφ ↦ mem_iInter₂.mp hp φ hφ
      · simp only [mem_ofPred_eq, ← MSTheory.CompleteType.compl_setOf_mem]
        exact Ultrafilter.mem_or_compl_mem F _
    · rw [nhds_generateFrom]
      refine le_iInf₂ fun u ⟨hmem, φ, hu⟩ ↦ ?_
      subst hu
      rwa [Filter.le_principal_iff]

end MSTheory.CompleteType

/-- The basic formula cylinders `{p | φ ∈ p}` form a topological basis for the Stone space
`T.CompleteType α`. -/
lemma MSTheory.CompleteType.isTopologicalBasis_cylinders {T : L.MSTheory} {α : S → Type z₁} :
    IsTopologicalBasis
      (Set.range fun φ : L[[α]].MSSentence ↦ {p : T.CompleteType α | φ ∈ p}) where
  exists_subset_inter := by
    rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩ p ⟨hφ, hψ⟩
    refine ⟨{q | φ ⊓ ψ ∈ q}, ⟨φ ⊓ ψ, rfl⟩, ?_, ?_⟩
    · refine MSTheory.CompleteType.mem_of_models_union (Φ := {φ, ψ}) ?_ ?_
      · rintro _ (rfl | rfl) <;> assumption
      · intro M₀ inst₀ hM₀ v xs
        let _ := inst₀
        rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs,
          MSBoundedFormula.realize_inf]
        exact ⟨hM₀ φ (Or.inr (Or.inl rfl)), hM₀ ψ (Or.inr (Or.inr rfl))⟩
    · intro q hq
      refine ⟨MSTheory.CompleteType.mem_of_models_union (singleton_subset_iff.mpr hq) ?_,
        MSTheory.CompleteType.mem_of_models_union (singleton_subset_iff.mpr hq) ?_⟩ <;>
      · intro M₀ inst₀ hM₀ v xs
        let _ := inst₀
        rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs]
        have hinf : MSBoundedFormula.Realize (φ ⊓ ψ) (fun _ ↦ Empty.elim) BVar.elimNil :=
          hM₀ (φ ⊓ ψ) (Or.inr rfl)
        rw [MSBoundedFormula.realize_inf] at hinf
        first | exact hinf.1 | exact hinf.2
  sUnion_eq := by
    rw [← univ_subset_iff]
    intro p _
    refine mem_sUnion.mpr ⟨{q | (⊤ : L[[α]].MSSentence) ∈ q}, ⟨⊤, rfl⟩, ?_⟩
    exact MSTheory.CompleteType.mem_of_models_union (empty_subset _)
      fun _ _ _ _ _ ↦ False.elim
  eq_generateFrom := rfl

/-- If a finite disjunction `MSBoundedFormula.listSup l` belongs to a complete type `p`, then some
disjunct in `l` belongs to `p`. -/
lemma MSTheory.CompleteType.exists_mem_of_listSup_mem {T : L.MSTheory} {α : S → Type z₁}
    {p : T.CompleteType α} :
    ∀ {l : List L[[α]].MSSentence}, MSBoundedFormula.listSup l ∈ p → ∃ δ ∈ l, δ ∈ p
  | [], h => by
      obtain ⟨M₀, inst₀, hM₀⟩ := p.isSatisfiable
      exact False.elim (hM₀ ⊥ h)
  | δ :: tail, h => by
      by_cases hδ : δ ∈ p
      · exact ⟨δ, .head _, hδ⟩
      · have hnotδ : ∼δ ∈ p := (p.mem_not_iff δ).mpr hδ
        have htail : MSBoundedFormula.listSup tail ∈ p := by
          refine MSTheory.CompleteType.mem_of_models_union
            (Φ := {δ ⊔ MSBoundedFormula.listSup tail, ∼δ}) ?_ ?_
          · rintro _ (rfl | rfl) <;> assumption
          · intro M₀ inst₀ hM₀ v xs
            let _ := inst₀
            rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs]
            have hor : MSBoundedFormula.Realize (δ ⊔ MSBoundedFormula.listSup tail)
                (fun _ ↦ Empty.elim) BVar.elimNil := hM₀ _ (Or.inr (Or.inl rfl))
            have hnδ : ¬ MSBoundedFormula.Realize δ (fun _ ↦ Empty.elim) BVar.elimNil :=
              hM₀ (∼δ) (Or.inr (Or.inr rfl))
            rw [MSBoundedFormula.realize_sup] at hor
            exact hor.resolve_left hnδ
        obtain ⟨δ', hmem, hp⟩ := exists_mem_of_listSup_mem htail
        exact ⟨δ', .tail _ hmem, hp⟩

/-- Separation of two sentence sets `Φ, Ψ : Set L[[α]].MSSentence` on complete types over `T` by
a sentence fragment `Δ`: whenever `p` and `q` satisfy `p ∩ Δ ⊆ q` and `Φ ⊆ p`, one has `Ψ ⊆ q`. -/
def MSTheory.SeparatedByOnCompleteTypes (T : L.MSTheory) {α : S → Type z₁}
    (Δ Φ Ψ : Set L[[α]].MSSentence) : Prop :=
  ∀ p q : T.CompleteType α, (∀ δ ∈ Δ, δ ∈ p → δ ∈ q) → Φ ⊆ ↑p → Ψ ⊆ ↑q

/-- Definitional unfolding of `MSTheory.SeparatedByOnCompleteTypes`. -/
lemma MSTheory.separatedByOnCompleteTypes_def (T : L.MSTheory) {α : S → Type z₁}
    (Δ Φ Ψ : Set L[[α]].MSSentence) :
    T.SeparatedByOnCompleteTypes Δ Φ Ψ =
      (∀ p q : T.CompleteType α, (∀ δ ∈ Δ, δ ∈ p → δ ∈ q) → Φ ⊆ ↑p → Ψ ⊆ ↑q) := rfl

/-- Characterization of `MSTheory.SeparatedByOnCompleteTypes` by universal quantification over
pairs of complete types. -/
@[grind =] lemma MSTheory.separatedByOnCompleteTypes_iff {T : L.MSTheory}
    {α : S → Type z₁} {Δ Φ Ψ : Set L[[α]].MSSentence} :
    T.SeparatedByOnCompleteTypes Δ Φ Ψ ↔
      ∀ p q : T.CompleteType α, (∀ δ ∈ Δ, δ ∈ p → δ ∈ q) → Φ ⊆ ↑p → Ψ ⊆ ↑q := Iff.rfl

/-- Separation of `Φ` and a singleton `{ψ}` on `T.CompleteType α` by `Δ` holds if and only if
every `p` containing `Φ` and `q` containing `∼ψ` are separated by some `δ ∈ Δ` with `δ ∈ p` and
`δ ∉ q`. -/
theorem MSTheory.separatedByOnCompleteTypes_singleton_iff {T : L.MSTheory}
    {α : S → Type z₁} {Δ Φ : Set L[[α]].MSSentence} {ψ : L[[α]].MSSentence} :
    T.SeparatedByOnCompleteTypes Δ Φ {ψ} ↔
      ∀ p q : T.CompleteType α, Φ ⊆ ↑p → ∼ψ ∈ q → ∃ δ ∈ Δ, δ ∈ p ∧ δ ∉ q := by
  refine ⟨fun hsep p q hΦ hnψ ↦ ?_, fun hsep p q hpq hΦ x hx ↦ ?_⟩
  · by_contra hno
    have hpq : ∀ δ ∈ Δ, δ ∈ p → δ ∈ q := fun δ hδ hδp ↦
      Classical.not_not.mp fun hδq ↦ hno ⟨δ, hδ, hδp, hδq⟩
    exact (q.mem_not_iff ψ).mp hnψ (hsep p q hpq hΦ (mem_singleton ψ))
  · rw [mem_singleton_iff.mp hx]
    by_contra hψq
    obtain ⟨δ, hδ, hδp, hδq⟩ := hsep p q hΦ ((q.mem_not_iff ψ).mpr hψq)
    exact hδq (hpq δ hδ hδp)

/-- Separation on `T.CompleteType α` specifically by `S₀`-flat `L₀`-sentences (for a language
morphism `ϕ : L₀ →ᴸ L` and sort subset `S₀ : Set S`). -/
def MSTheory.SeparatedByFlatOnCompleteTypes {L₀ : MSLanguage.{u, v, w} S} (ϕ : L₀ →ᴸ L)
    (S₀ : Set S) (T : L.MSTheory) {α : S → Type z₁} (Φ Ψ : Set L[[α]].MSSentence) : Prop :=
  T.SeparatedByOnCompleteTypes
    { δ : L[[α]].MSSentence | ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
        (ϕ.addConstants α).onSentence θ = δ } Φ Ψ

/-- Definitional unfolding of `MSTheory.SeparatedByFlatOnCompleteTypes`. -/
lemma MSTheory.separatedByFlatOnCompleteTypes_def {L₀ : MSLanguage.{u, v, w} S} (ϕ : L₀ →ᴸ L)
    (S₀ : Set S) (T : L.MSTheory) {α : S → Type z₁} (Φ Ψ : Set L[[α]].MSSentence) :
    T.SeparatedByFlatOnCompleteTypes ϕ S₀ Φ Ψ =
      T.SeparatedByOnCompleteTypes
        { δ : L[[α]].MSSentence | ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
            (ϕ.addConstants α).onSentence θ = δ } Φ Ψ := rfl

/-- Characterization of `MSTheory.SeparatedByFlatOnCompleteTypes` via separation by translated
`S₀`-flat `L₀[[α]]`-sentences. -/
@[grind =] lemma MSTheory.separatedByFlatOnCompleteTypes_iff
    {L₀ : MSLanguage.{u, v, w} S} {ϕ : L₀ →ᴸ L} {S₀ : Set S} {T : L.MSTheory}
    {α : S → Type z₁} {Φ Ψ : Set L[[α]].MSSentence} :
    T.SeparatedByFlatOnCompleteTypes ϕ S₀ Φ Ψ ↔
      T.SeparatedByOnCompleteTypes
        { δ : L[[α]].MSSentence | ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
            (ϕ.addConstants α).onSentence θ = δ } Φ Ψ := Iff.rfl

/-- For any sentence fragment `Δ : Set L[[α]].MSSentence` containing `⊥` and closed under binary
disjunction `⊔`, there exists an intermediate subset `Θ ⊆ Δ` entailed by `T_α ∪ Φ` and entailing
every sentence in `Ψ` over `T_α` if and only if `Φ` and `Ψ` satisfy
`T.SeparatedByOnCompleteTypes Δ Φ Ψ` on the Stone space `T.CompleteType α`. -/
theorem MSTheory.exists_subset_models_iff_separatedByOnCompleteTypes {T : L.MSTheory}
    {α : S → Type z₁} {Δ Φ Ψ : Set L[[α]].MSSentence}
    (hbot : (⊥ : L[[α]].MSSentence) ∈ Δ) (hsup : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊔ b ∈ Δ) :
    (∃ Θ : Set L[[α]].MSSentence, Θ ⊆ Δ ∧
      (∀ σ ∈ Θ, ((L.lhomWithConstants α).onTheory T ∪ Φ) ⊨ᵇ σ) ∧
      (∀ ψ ∈ Ψ, ((L.lhomWithConstants α).onTheory T ∪ Θ) ⊨ᵇ ψ)) ↔
    T.SeparatedByOnCompleteTypes Δ Φ Ψ := by
  classical
  have hlistSup : ∀ l : List L[[α]].MSSentence, (∀ δ ∈ l, δ ∈ Δ) →
      MSBoundedFormula.listSup l ∈ Δ := by
    intro l hl
    induction l with
    | nil => exact hbot
    | cons a tail ih =>
      exact hsup a (hl a (.head _)) _ (ih fun x hx ↦ hl x (.tail _ hx))
  refine ⟨fun ⟨Θ, hΘΔ, hΦΘ, hΘΨ⟩ p q hpq hΦp ψ hψ ↦ ?_, fun H ↦ ?_⟩
  · have hΘq : Θ ⊆ (q : L[[α]].MSTheory) := fun σ hσ ↦
      hpq σ (hΘΔ hσ) (MSTheory.CompleteType.mem_of_models_union hΦp (hΦΘ σ hσ))
    exact MSTheory.CompleteType.mem_of_models_union hΘq (hΘΨ ψ hψ)
  · let Θ : Set L[[α]].MSSentence :=
      {σ : L[[α]].MSSentence | σ ∈ Δ ∧ ((L.lhomWithConstants α).onTheory T ∪ Φ) ⊨ᵇ σ}
    refine ⟨Θ, fun _ h ↦ h.1, fun _ h ↦ h.2, fun ψ hψ ↦ ?_⟩
    by_contra hnot_mod
    rw [MSTheory.modelsBoundedFormula_sentence_iff_not_isSatisfiable, Classical.not_not,
      union_assoc, ← MSTheory.CompleteType.setOf_subset_nonempty_iff] at hnot_mod
    obtain ⟨q, hq⟩ := hnot_mod
    rw [mem_ofPred_eq, union_subset_iff, singleton_subset_iff] at hq
    rcases hq with ⟨hΘq, hnotψq⟩
    have hψ_not_q : ψ ∉ q := (q.mem_not_iff ψ).mp hnotψq
    let Nq : Set L[[α]].MSSentence := {ξ | ∃ δ ∈ Δ, δ ∉ q ∧ ∼δ = ξ}
    have hp_ne : ({p : T.CompleteType α | (Φ ∪ Nq) ⊆ ↑p}).Nonempty := by
      rw [MSTheory.CompleteType.setOf_subset_nonempty_iff,
        MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
      intro T₀ hT₀
      by_contra hT₀_unsat
      let D₀ : Finset L[[α]].MSSentence :=
        (T₀.filter fun ξ ↦ ξ ∈ Nq).image fun ξ ↦
          if h : ξ ∈ Nq then Classical.choose h else ⊥
      have hD₀ : ∀ δ ∈ D₀, δ ∈ Δ ∧ δ ∉ q := by
        intro δ hδ
        rcases Finset.mem_image.mp hδ with ⟨ξ, hξf, rfl⟩
        have hξ : ξ ∈ Nq := (Finset.mem_filter.mp hξf).2
        rw [dite_eq_left_of_eq_true (eq_true hξ)]
        exact ⟨(Classical.choose_spec hξ).1, (Classical.choose_spec hξ).2.1⟩
      let σ : L[[α]].MSSentence := MSBoundedFormula.listSup D₀.toList
      have hσΔ : σ ∈ Δ := hlistSup D₀.toList fun δ hδ ↦ (hD₀ δ (Finset.mem_toList.mp hδ)).1
      have hσmod : ((L.lhomWithConstants α).onTheory T ∪ Φ) ⊨ᵇ σ := by
        rw [MSTheory.modelsBoundedFormula_sentence_iff_not_isSatisfiable]
        rintro ⟨M₀, inst₀, hM₀⟩
        refine hT₀_unsat ⟨M₀, inst₀, fun ξ hξ ↦ ?_⟩
        rcases hT₀ hξ with hT | (hΦ | hNq)
        · exact hM₀ ξ (Or.inl (Or.inl hT))
        · exact hM₀ ξ (Or.inl (Or.inr hΦ))
        · let _ := inst₀
          have hξf : ξ ∈ T₀.filter fun x ↦ x ∈ Nq := Finset.mem_filter.mpr ⟨hξ, hNq⟩
          let δ := if h : ξ ∈ Nq then Classical.choose h else ⊥
          have hδD₀ : δ ∈ D₀ := Finset.mem_image.mpr ⟨ξ, hξf, rfl⟩
          have hδeq : ∼δ = ξ := by
            dsimp only [δ]; rw [dite_eq_left_of_eq_true (eq_true hNq)]
            exact (Classical.choose_spec hNq).2.2
          have hnσ : M₀ ⊨ ∼σ := hM₀ (∼σ) (Or.inr rfl)
          rw [← hδeq]
          intro hMδ
          apply hnσ
          change MSBoundedFormula.Realize (MSBoundedFormula.listSup D₀.toList)
            (fun _ ↦ Empty.elim) BVar.elimNil
          rw [MSBoundedFormula.realize_listSup]
          exact ⟨δ, Finset.mem_toList.mpr hδD₀, hMδ⟩
      obtain ⟨δ, hδl, hδq⟩ :=
        MSTheory.CompleteType.exists_mem_of_listSup_mem (hΘq ⟨hσΔ, hσmod⟩)
      exact (hD₀ δ (Finset.mem_toList.mp hδl)).2 hδq
    obtain ⟨p, hp⟩ := hp_ne
    rw [mem_ofPred_eq, union_subset_iff] at hp
    rcases hp with ⟨hΦp, hNqp⟩
    refine hψ_not_q (H p q (fun δ hδ hδp ↦ ?_) hΦp hψ)
    by_contra hδq
    exact (p.mem_not_iff δ).mp (hNqp ⟨δ, hδ, hδq, rfl⟩) hδp

/-- **Flat Type-Space Interpolant Criterion**: for `ϕ : L₀ →ᴸ L`, `S₀ : Set S`, a theory
`T : L.MSTheory`, and sentence sets `Φ, Ψ : Set L[[α]].MSSentence` where `Ψ = {ψ}` is a singleton,
`Φ` and `{ψ}` are separated on `T.CompleteType α` by `S₀`-flat `L₀`-sentences if and only if there
exists a single `S₀`-flat `L₀[[α]]`-sentence `θ` such that `T_α ∪ Φ ⊨ᵇ ϕ(θ)` and
`T_α ∪ {ϕ(θ)} ⊨ᵇ ψ`. -/
theorem MSTheory.exists_flat_interpolant_iff_separatedByFlatOnCompleteTypes
    {L₀ : MSLanguage.{u, v, w} S} (ϕ : L₀ →ᴸ L) (S₀ : Set S) (T : L.MSTheory)
    {α : S → Type z₁} (Φ : Set L[[α]].MSSentence) (ψ : L[[α]].MSSentence) :
    (∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
      (((L.lhomWithConstants α).onTheory T ∪ Φ) ⊨ᵇ (ϕ.addConstants α).onSentence θ) ∧
      (((L.lhomWithConstants α).onTheory T ∪ {(ϕ.addConstants α).onSentence θ}) ⊨ᵇ ψ)) ↔
    T.SeparatedByFlatOnCompleteTypes ϕ S₀ Φ {ψ} := by
  classical
  let Δ : Set L[[α]].MSSentence :=
    { δ | ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧ (ϕ.addConstants α).onSentence θ = δ }
  have htop : (⊤ : L[[α]].MSSentence) ∈ Δ := ⟨⊤, MSBoundedFormula.isFlatFormula_top S₀, rfl⟩
  have hbot : (⊥ : L[[α]].MSSentence) ∈ Δ := ⟨⊥, .falsum, rfl⟩
  have hsup : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊔ b ∈ Δ := by
    rintro _ ⟨θ₁, h₁, rfl⟩ _ ⟨θ₂, h₂, rfl⟩
    exact ⟨θ₁ ⊔ θ₂, h₁.sup h₂, rfl⟩
  rw [MSTheory.separatedByFlatOnCompleteTypes_iff,
    ← MSTheory.exists_subset_models_iff_separatedByOnCompleteTypes hbot hsup]
  refine ⟨fun ⟨θ, hθ, h₁, h₂⟩ ↦
      ⟨{(ϕ.addConstants α).onSentence θ}, singleton_subset_iff.mpr ⟨θ, hθ, rfl⟩,
        fun _ h ↦ h ▸ h₁, fun _ h ↦ h ▸ h₂⟩,
    fun ⟨Θ, hΘΔ, hΦΘ, hΘψ⟩ ↦ ?_⟩
  obtain ⟨F, hFsub, hFmod⟩ :=
    MSTheory.modelsBoundedFormula_iff_exists_finset.mp (hΘψ ψ (mem_singleton ψ))
  let FΘ : Finset L[[α]].MSSentence := F.filter fun ξ ↦ ξ ∈ Θ
  have hlist : ∀ l : List L[[α]].MSSentence, (∀ ξ ∈ l, ξ ∈ Θ) →
      ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
        (ϕ.addConstants α).onSentence θ = MSBoundedFormula.listInf l := by
    intro l hl
    induction l with
    | nil => exact htop
    | cons a tail ih =>
      obtain ⟨θ₁, h₁, heq₁⟩ := hΘΔ (hl a (.head _))
      obtain ⟨θ₂, h₂, heq₂⟩ := ih fun x hx ↦ hl x (.tail _ hx)
      refine ⟨θ₁ ⊓ θ₂, h₁.inf h₂, ?_⟩
      change (ϕ.addConstants α).onBoundedFormula (θ₁ ⊓ θ₂) = a ⊓ MSBoundedFormula.listInf tail
      rw [← heq₁, ← heq₂]; rfl
  obtain ⟨θ, hθflat, hθeq⟩ :=
    hlist FΘ.toList fun ξ hξ ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hξ)).2
  refine ⟨θ, hθflat, ?_, ?_⟩
  · rw [hθeq]
    intro M₀ inst₀ hM₀ v xs
    let _ := inst₀
    rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs,
      MSBoundedFormula.realize_listInf]
    intro ξ hξ
    have hξΘ : ξ ∈ Θ := (Finset.mem_filter.mp (Finset.mem_toList.mp hξ)).2
    exact hΦΘ ξ hξΘ M₀ hM₀ (fun _ ↦ Empty.elim) BVar.elimNil
  · rw [hθeq]
    intro M₀ inst₀ hM₀ v xs
    let _ := inst₀
    refine hFmod M₀ (fun ξ hξ ↦ ?_) v xs
    rcases hFsub hξ with hT | hΘ'
    · exact hM₀ ξ (Or.inl hT)
    · have hinfM : MSBoundedFormula.Realize (MSBoundedFormula.listInf FΘ.toList)
          (fun _ ↦ Empty.elim) BVar.elimNil := hM₀ _ (Or.inr rfl)
      rw [MSBoundedFormula.realize_listInf] at hinfM
      exact hinfM ξ (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hξ, hΘ'⟩))

/-- Explicit Stone-space separation form of the flat interpolant criterion: an `S₀`-flat
`L₀[[α]]`-sentence `θ` satisfies `T_α ∪ Φ ⊨ᵇ ϕ(θ)` and `T_α ∪ {ϕ(θ)} ⊨ᵇ ψ` if and only if
every `p, q : T.CompleteType α` with `Φ ⊆ p` and `∼ψ ∈ q` are separated by some `S₀`-flat
`L₀[[α]]`-sentence `θ` with `ϕ(θ) ∈ p` and `ϕ(θ) ∉ q`. -/
theorem MSTheory.exists_flat_interpolant_iff_forall_completeType
    {L₀ : MSLanguage.{u, v, w} S} (ϕ : L₀ →ᴸ L) (S₀ : Set S) (T : L.MSTheory)
    {α : S → Type z₁} (Φ : Set L[[α]].MSSentence) (ψ : L[[α]].MSSentence) :
    (∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
      (((L.lhomWithConstants α).onTheory T ∪ Φ) ⊨ᵇ (ϕ.addConstants α).onSentence θ) ∧
      (((L.lhomWithConstants α).onTheory T ∪ {(ϕ.addConstants α).onSentence θ}) ⊨ᵇ ψ)) ↔
    ∀ p q : T.CompleteType α, Φ ⊆ ↑p → ∼ψ ∈ q →
      ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
        (ϕ.addConstants α).onSentence θ ∈ p ∧ (ϕ.addConstants α).onSentence θ ∉ q := by
  rw [MSTheory.exists_flat_interpolant_iff_separatedByFlatOnCompleteTypes,
    MSTheory.separatedByFlatOnCompleteTypes_iff,
    MSTheory.separatedByOnCompleteTypes_singleton_iff]
  refine ⟨fun h p q hΦ hnψ ↦ ?_, fun h p q hΦ hnψ ↦ ?_⟩
  · obtain ⟨_, ⟨θ, hθ, rfl⟩, hp, hq⟩ := h p q hΦ hnψ
    exact ⟨θ, hθ, hp, hq⟩
  · obtain ⟨θ, hθ, hp, hq⟩ := h p q hΦ hnψ
    exact ⟨(ϕ.addConstants α).onSentence θ, ⟨θ, hθ, rfl⟩, hp, hq⟩

/-- **Clopen Flat Separation of Disjoint Closed Subsets in `T.CompleteType α`**: if `C₁, C₂` are
closed subsets of `T.CompleteType α` such that no pair `(p, q) ∈ C₁ × C₂` satisfies
`p ∩ Δ_flat = q ∩ Δ_flat` (where `Δ_flat` consists of `S₀`-flat `L₀[[α]]`-sentences along
`ϕ : L₀ →ᴸ L`), then there exists an `S₀`-flat sentence `θ : L₀[[α]].MSSentence` whose clopen
cylinder `{p | ϕ(θ) ∈ p}` contains `C₁` and is disjoint from `C₂`. -/
theorem MSTheory.exists_clopen_flat_interpolant_of_disjoint_isClosed
    {L₀ : MSLanguage.{u, v, w} S} (ϕ : L₀ →ᴸ L) (S₀ : Set S) (T : L.MSTheory)
    {α : S → Type z₁} {C₁ C₂ : Set (T.CompleteType α)}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hsep : ∀ p ∈ C₁, ∀ q ∈ C₂,
      ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
        ((ϕ.addConstants α).onSentence θ ∈ p ↔ (ϕ.addConstants α).onSentence θ ∉ q)) :
    ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
      C₁ ⊆ {p : T.CompleteType α | (ϕ.addConstants α).onSentence θ ∈ p} ∧
      Disjoint C₂ {p : T.CompleteType α | (ϕ.addConstants α).onSentence θ ∈ p} := by
  classical
  have hfor_q : ∀ q ∈ C₂, ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
      C₁ ⊆ {p | (ϕ.addConstants α).onSentence θ ∈ p} ∧
      (ϕ.addConstants α).onSentence θ ∉ q := by
    intro q hq
    have hpt : ∀ p : ↥C₁, ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
        (ϕ.addConstants α).onSentence θ ∈ p.val ∧ (ϕ.addConstants α).onSentence θ ∉ q := by
      rintro ⟨p, hp⟩
      obtain ⟨θ₀, hflat, hiff⟩ := hsep p hp q hq
      by_cases hmem : (ϕ.addConstants α).onSentence θ₀ ∈ p
      · exact ⟨θ₀, hflat, hmem, hiff.mp hmem⟩
      · refine ⟨∼θ₀, hflat.not, (p.mem_not_iff _).mpr hmem, ?_⟩
        intro hnq
        exact hmem (hiff.mpr fun hq₀ ↦ (q.mem_not_iff _).mp hnq hq₀)
    choose θp hθp_flat hθp_in hθp_out using hpt
    obtain ⟨F, hFcov⟩ := hC₁.isCompact.elim_finite_subcover
      (fun p : ↥C₁ ↦ {r : T.CompleteType α | (ϕ.addConstants α).onSentence (θp p) ∈ r})
      (fun p ↦ MSTheory.CompleteType.isOpen_setOf_mem _)
      (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hθp_in ⟨p, hp⟩⟩)
    let θq : L₀[[α]].MSSentence := MSBoundedFormula.listSup (F.toList.map θp)
    have hθq_flat : θq.IsFlatFormula S₀ :=
      MSBoundedFormula.IsFlatFormula.listSup fun χ hχ ↦ by
        rcases List.mem_map.mp hχ with ⟨p, _, rfl⟩
        exact hθp_flat p
    have hon_listSup : ∀ l : List L₀[[α]].MSSentence,
        (ϕ.addConstants α).onSentence (MSBoundedFormula.listSup l) =
          MSBoundedFormula.listSup (l.map (ϕ.addConstants α).onSentence) := by
      intro l
      induction l with
      | nil => rfl
      | cons a tail ih =>
        change (ϕ.addConstants α).onBoundedFormula (a ⊔ MSBoundedFormula.listSup tail) =
          (ϕ.addConstants α).onSentence a ⊔ _
        rw [← ih]; rfl
    refine ⟨θq, hθq_flat, fun r hr ↦ ?_, fun hq_in ↦ ?_⟩
    · obtain ⟨p, hpF, hrp⟩ := mem_iUnion₂.mp (hFcov hr)
      rw [hon_listSup]
      refine MSTheory.CompleteType.mem_of_models_union (singleton_subset_iff.mpr hrp) ?_
      intro M₀ inst₀ hM₀ v xs
      let _ := inst₀
      rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs,
        MSBoundedFormula.realize_listSup]
      refine ⟨(ϕ.addConstants α).onSentence (θp p), ?_, hM₀ _ (Or.inr rfl)⟩
      exact List.mem_map.mpr ⟨θp p, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpF, rfl⟩, rfl⟩
    · rw [hon_listSup] at hq_in
      obtain ⟨δ, hδmem, hδq⟩ := MSTheory.CompleteType.exists_mem_of_listSup_mem hq_in
      rcases List.mem_map.mp hδmem with ⟨_, hmem', rfl⟩
      rcases List.mem_map.mp hmem' with ⟨p, _, rfl⟩
      exact hθp_out p hδq
  have hfor_q' : ∀ q : ↥C₂, ∃ θ : L₀[[α]].MSSentence, θ.IsFlatFormula S₀ ∧
      C₁ ⊆ {p | (ϕ.addConstants α).onSentence θ ∈ p} ∧
      (ϕ.addConstants α).onSentence θ ∉ q.val := fun q ↦ hfor_q q.val q.property
  choose θq hθq_flat hθq_C₁ hθq_out using hfor_q'
  obtain ⟨G, hGcov⟩ := hC₂.isCompact.elim_finite_subcover
    (fun q : ↥C₂ ↦ {r : T.CompleteType α | ∼((ϕ.addConstants α).onSentence (θq q)) ∈ r})
    (fun q ↦ MSTheory.CompleteType.isOpen_setOf_mem _)
    (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, (q.mem_not_iff _).mpr (hθq_out ⟨q, hq⟩)⟩)
  let θ : L₀[[α]].MSSentence := MSBoundedFormula.listInf (G.toList.map θq)
  have hθ_flat : θ.IsFlatFormula S₀ :=
    MSBoundedFormula.IsFlatFormula.listInf fun χ hχ ↦ by
      rcases List.mem_map.mp hχ with ⟨q, _, rfl⟩
      exact hθq_flat q
  have hon_listInf : ∀ l : List L₀[[α]].MSSentence,
      (ϕ.addConstants α).onSentence (MSBoundedFormula.listInf l) =
        MSBoundedFormula.listInf (l.map (ϕ.addConstants α).onSentence) := by
    intro l
    induction l with
    | nil => rfl
    | cons a tail ih =>
      change (ϕ.addConstants α).onBoundedFormula (a ⊓ MSBoundedFormula.listInf tail) =
        (ϕ.addConstants α).onSentence a ⊓ _
      rw [← ih]; rfl
  refine ⟨θ, hθ_flat, fun p hp ↦ ?_, Set.disjoint_left.mpr fun r hrC₂ hrθ ↦ ?_⟩
  · rw [hon_listInf]
    refine MSTheory.CompleteType.mem_of_models_union
      (Φ := {ξ | ξ ∈ (G.toList.map θq).map (ϕ.addConstants α).onSentence}) ?_ ?_
    · intro ξ hξ
      rcases List.mem_map.mp hξ with ⟨_, hmem', rfl⟩
      rcases List.mem_map.mp hmem' with ⟨q, _, rfl⟩
      exact hθq_C₁ q hp
    · intro M₀ inst₀ hM₀ v xs
      let _ := inst₀
      rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs,
        MSBoundedFormula.realize_listInf]
      intro ξ hξ
      exact hM₀ ξ (Or.inr hξ)
  · obtain ⟨q, hqG, hrq⟩ := mem_iUnion₂.mp (hGcov hrC₂)
    rw [hon_listInf] at hrθ
    have hmem_q : (ϕ.addConstants α).onSentence (θq q) ∈ r := by
      refine MSTheory.CompleteType.mem_of_models_union (singleton_subset_iff.mpr hrθ) ?_
      intro M₀ inst₀ hM₀ v xs
      let _ := inst₀
      rw [Subsingleton.elim v (fun _ ↦ Empty.elim), BVar.eq_elimNil xs]
      have hinfM : MSBoundedFormula.Realize
          (MSBoundedFormula.listInf ((G.toList.map θq).map (ϕ.addConstants α).onSentence))
          (fun _ ↦ Empty.elim) BVar.elimNil := hM₀ _ (Or.inr rfl)
      rw [MSBoundedFormula.realize_listInf] at hinfM
      exact hinfM _ (List.mem_map.mpr
        ⟨θq q, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqG, rfl⟩, rfl⟩)
    exact (r.mem_not_iff _).mp hrq hmem_q

/-- Positive witness for `MSTheory.SeparatedByFlatOnCompleteTypes` (and hence
`MSTheory.SeparatedByOnCompleteTypes`) over nontrivial sort and model carriers. -/
theorem MSTheory.exists_separatedByFlatOnCompleteTypes :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M) (_ : @MSTheory.Models S L M inst T)
      (α : S → Type z₁) (S₀ : Set S) (Φ Ψ : Set L[[α]].MSSentence)
      (_ : ({p : T.CompleteType α | Φ ⊆ ↑p}).Nonempty),
      MSTheory.SeparatedByFlatOnCompleteTypes (LHom.id L) S₀ T Φ Ψ := by
  let S_t := ULift.{w} ℕ
  let L₀ := MSLanguage.empty.{u, v, w} S_t
  let α₀ : S_t → Type z₁ := fun _ ↦ PEmpty
  let M₀ : S_t → Type (max (max u z₁) v w) := fun _ ↦ ULift ℕ
  let inst₀ : L₀[[α₀]].MSStructure M₀ :=
    ⟨fun {n _ _} f _ ↦ by
        cases f with | inl g => exact g.elim | inr c => cases n <;> exact c.elim,
     fun {_ _} r ↦ by cases r with | inl g => exact g.elim | inr c => exact c.elim⟩
  let M_L : S_t → Type (max u v w) := fun _ ↦ ULift ℕ
  let inst_L : L₀.MSStructure M_L := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩
  let σ : L₀[[α₀]].MSSentence := MSBoundedFormula.all (ULift.up 0)
    (.equal (.var (Sum.inr BVar.zero)) (.var (Sum.inr BVar.zero)))
  have hσ_flat : σ.IsFlatFormula {ULift.up 0} :=
    .all (Set.mem_singleton _)
      (.equal (.var (Set.mem_singleton _) _) (.var (Set.mem_singleton _) _))
  have hp : ({p : (∅ : L₀.MSTheory).CompleteType α₀ | ({σ} : Set _) ⊆ ↑p}).Nonempty := by
    rw [MSTheory.CompleteType.setOf_subset_nonempty_iff]
    refine ⟨M₀, inst₀, fun ψ hψ ↦ ?_⟩
    rcases hψ with ⟨_, h, _⟩ | rfl
    · cases h
    · intro _; rfl
  refine ⟨S_t, nontrivial_ulift_nat, L₀, ∅, M_L, fun _ ↦ nontrivial_ulift_nat, inst_L,
    fun _ h ↦ h.elim, α₀, {ULift.up 0}, {σ}, {σ}, hp, fun p q hpq hΦ _ hψ ↦ ?_⟩
  rcases Set.mem_singleton_iff.mp hψ with rfl
  have hid_σ : ((LHom.id L₀).addConstants α₀).onSentence σ = σ := rfl
  exact hpq σ ⟨σ, hσ_flat, hid_σ⟩ (hΦ rfl)

/-- Positive witness for `MSTheory.SeparatedByOnCompleteTypes` over nontrivial carriers. -/
theorem MSTheory.exists_separatedByOnCompleteTypes :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M) (_ : @MSTheory.Models S L M inst T)
      (α : S → Type z₁) (Δ Φ Ψ : Set L[[α]].MSSentence)
      (_ : ({p : T.CompleteType α | Φ ⊆ ↑p}).Nonempty),
      T.SeparatedByOnCompleteTypes Δ Φ Ψ := by
  obtain ⟨S_t, hS, L₀, T, M_L, hM, inst_L, hmod, α₀, _, Φ, Ψ, hp, hsep⟩ :=
    MSTheory.exists_separatedByFlatOnCompleteTypes.{u, v, w, z₁}
  exact ⟨S_t, hS, L₀, T, M_L, hM, inst_L, hmod, α₀, _, Φ, Ψ, hp, hsep⟩

/-- Negative witness for `MSTheory.SeparatedByFlatOnCompleteTypes`: two complete types agreeing on
`{0}`-flat sentences can disagree on a sentence quantifying over sort `1`. -/
theorem MSTheory.exists_not_separatedByFlatOnCompleteTypes :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M) (_ : @MSTheory.Models S L M inst T)
      (α : S → Type z₁) (S₀ : Set S) (Φ Ψ : Set L[[α]].MSSentence),
      ¬ MSTheory.SeparatedByFlatOnCompleteTypes (LHom.id L) S₀ T Φ Ψ := by
  let S₀ := ULift.{w} ℕ
  let L₀ := MSLanguage.empty.{u, v, w} S₀
  let α₀ : S₀ → Type z₁ := fun _ ↦ PEmpty
  let M₁ : S₀ → Type (max (max u z₁) v w) := fun _ ↦ ULift ℕ
  let M₂ : S₀ → Type (max (max u z₁) v w) := fun s ↦ if s = ULift.up 0 then ULift ℕ else PEmpty
  let inst₁ : L₀[[α₀]].MSStructure M₁ :=
    ⟨fun {n _ _} f _ ↦ by
        cases f with | inl g => exact g.elim | inr c => cases n <;> exact c.elim,
     fun {_ _} r ↦ by cases r with | inl g => exact g.elim | inr c => exact c.elim⟩
  let inst₂ : L₀[[α₀]].MSStructure M₂ :=
    ⟨fun {n _ _} f _ ↦ by
        cases f with | inl g => exact g.elim | inr c => cases n <;> exact c.elim,
     fun {_ _} r ↦ by cases r with | inl g => exact g.elim | inr c => exact c.elim⟩
  let M_L : S₀ → Type (max u v w) := fun _ ↦ ULift ℕ
  let inst_L : L₀.MSStructure M_L := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩
  let p : (∅ : L₀.MSTheory).CompleteType α₀ :=
    ⟨@completeTheory _ L₀[[α₀]] M₁ inst₁, by rintro _ ⟨_, h, _⟩; exact h.elim,
      @isMaximal_completeTheory _ L₀[[α₀]] M₁ inst₁ fun _ ↦ small_self _⟩
  let q : (∅ : L₀.MSTheory).CompleteType α₀ :=
    ⟨@completeTheory _ L₀[[α₀]] M₂ inst₂, by rintro _ ⟨_, h, _⟩; exact h.elim,
      @isMaximal_completeTheory _ L₀[[α₀]] M₂ inst₂ fun _ ↦ small_self _⟩
  let σ : L₀[[α₀]].MSSentence := MSBoundedFormula.all (ULift.up 1) .falsum
  have hσ_q : σ ∈ q := fun x ↦ by
    have hx : ULift.up 1 ≠ ULift.up 0 := fun h ↦ Nat.one_ne_zero (ULift.up.inj h)
    exact (cast (ite_eq_right_iff.mpr fun h ↦ absurd h hx) x : PEmpty).elim
  have hnσ_p : ∼σ ∈ p := fun h ↦ h (ULift.up 0)
  refine ⟨S₀, nontrivial_ulift_nat, L₀, ∅, M_L, fun _ ↦ nontrivial_ulift_nat, inst_L,
    fun _ h ↦ h.elim, α₀, {ULift.up 0}, {∼σ}, {∼σ}, fun hsep ↦ ?_⟩
  have hnσ_q : ∼σ ∈ q := hsep p q (fun δ ⟨θ, hθ, hδ⟩ hδp ↦ ?_)
    (singleton_subset_iff.mpr hnσ_p) (mem_singleton _)
  · exact (q.mem_not_iff σ).mp hnσ_q hσ_q
  · have hδ_flat : δ.IsFlatFormula {ULift.up 0} :=
      hδ ▸ (((LHom.id L₀).addConstants α₀).isFlatFormula_onBoundedFormula_iff θ).mpr hθ
    let e : ∀ s, s ∈ ({ULift.up 0} : Set S₀) → M₁ s ≃ M₂ s := fun s hs ↦ by
      rcases mem_singleton_iff.mp hs with rfl
      exact _root_.Equiv.cast (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm
    let _ := inst₁; let _ := inst₂
    exact (hδ_flat.realize_restrictSorts e
      (fun {n _ _} f _ _ _ ↦ by
        cases f with | inl g => exact g.elim | inr c => cases n <;> exact c.elim)
      (fun r _ _ ↦ by cases r with | inl g => exact g.elim | inr c => exact c.elim)
      (fun _ _ x ↦ x.elim) (fun _ _ u ↦ by cases u)).mp hδp

/-- Negative witness for `MSTheory.SeparatedByOnCompleteTypes` over nontrivial carriers. -/
theorem MSTheory.exists_not_separatedByOnCompleteTypes :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M) (_ : @MSTheory.Models S L M inst T)
      (α : S → Type z₁) (Δ Φ Ψ : Set L[[α]].MSSentence),
      ¬ T.SeparatedByOnCompleteTypes Δ Φ Ψ := by
  obtain ⟨S₀, hS, L₀, T, M_L, hM, inst_L, hmod, α₀, _, Φ, Ψ, hnot⟩ :=
    MSTheory.exists_not_separatedByFlatOnCompleteTypes.{u, v, w, z₁}
  exact ⟨S₀, hS, L₀, T, M_L, hM, inst_L, hmod, α₀, _, Φ, Ψ, hnot⟩

end FirstOrder.MSLanguage

end TypeSpaceSeparation
