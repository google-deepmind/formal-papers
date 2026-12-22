module

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Finite.List

/-!
# Multimodal Canonical Models, Completeness, Filtrations, and Finite Model Property

Canonical Kripke models, Lindenbaum's extension lemma, the Existence Lemma, the Truth Lemma,
canonical frame completeness, canonicity of axioms $(\mathrm{T}_i)$, $(\mathrm{D}_i)$, and
$(\mathrm{mix})$, multimodal filtrations, cardinality bounds, $\mathrm{mix}$-augmented
filtrations, and the finite model property for $\mathbf{T}$, $\mathbf{D}$,
$\mathbf{K}_{\{0,1,2\}} + (\mathrm{mix})$,
$(\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}) + (\mathrm{mix})$, and
$(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) + (\mathrm{mix})$.

## Main declarations

- `MultiModal.Consistent`, `MultiModal.Derives`, `MultiModal.IsMaxConsistent`,
  `MultiModal.MaxConsistent`, `MultiModal.boxPreimage`, `MultiModal.canonicalRel`,
  `MultiModal.canonicalVal`, `MultiModal.canonicalKripkeFrame`: canonical model primitives.
- `MultiModal.MaxConsistent.*`, `MultiModal.lindenbaum`, `MultiModal.existence_lemma`,
  `MultiModal.truth_lemma`, `MultiModal.canonical_completeness`,
  `MultiModal.kripkeClassLogic_eq_of_canonicalFrame_mem`,
  `MultiModal.kripkeFrameLogic_canonical_eq`: Lindenbaum, Truth Lemma, canonical completeness.
- `MultiModal.canonicalRel_refl_of_forall_axiomT`, `MultiModal.canonicalRel_refl_of_axiomT`,
  `MultiModal.canonicalRel_serial_of_forall_axiomD`, `MultiModal.canonicalRel_serial_of_axiomD`,
  `MultiModal.canonicalRel_mix_of_forall_axiomMix`, `MultiModal.canonicalRel_mix_of_axiomMix`:
  canonicity of $(\mathrm{T}_i)$, $(\mathrm{D}_i)$, and $(\mathrm{mix})$.
- `MultiModal.filtrationEquiv`, `MultiModal.FiltrationQuotient`, `MultiModal.filtrationProj`,
  `MultiModal.IsFiltration`, `MultiModal.minFiltrationRel`, `MultiModal.filtrationVal`,
  `MultiModal.isFiltration_minFiltration`, `MultiModal.IsFiltration.satisfies_iff`,
  `MultiModal.finite_filtrationQuotient`, `MultiModal.card_filtrationQuotient_le`,
  `MultiModal.IsFiltration.refl`, `MultiModal.IsFiltration.serial`, `MultiModal.mixAugmentRel`,
  `MultiModal.mixAugmentRelFamily`, `MultiModal.IsMixClosed`,
  `MultiModal.isFiltration_mixAugmentRelFamily`, `MultiModal.mixAugmentRelFamily_comp_subset`,
  `MultiModal.exists_finite_subformulaClosed_mixClosed`: filtrations & $\mathrm{mix}$-augmentation.
- `MultiModal.exists_finite_countermodel_logicUniT`, `MultiModal.mem_logicUniT_iff_*`,
  `MultiModal.exists_finite_countermodel_logicUniD`, `MultiModal.mem_logicUniD_iff_*`,
  `MultiModal.exists_finite_countermodel_trimodalK_mix`, `MultiModal.mem_trimodalK_mix_iff_*`,
  `MultiModal.exists_finite_countermodel_trimodalD_mix`, `MultiModal.mem_trimodalD_mix_iff_*`,
  `MultiModal.exists_finite_countermodel_trimodalT_mix`, `MultiModal.mem_trimodalT_mix_iff_*`:
  finite model property.

## References

* Rajab Aghamov, Andrey Kudinov, Maik Thanh Nguyen, Jakob Piribauer (2026), On Modal Logics of
  Full Products of Neighborhood Frames, arXiv:2606.31852 (CC-BY-4.0) — originating paper
  introducing the (mix) interaction axiom, (sub)/(mix) equivalence over S4^3, mix-augmented
  filtrations, and FMP for trimodal K/D/T + (mix)
-/

@[expose] public section

universe u v w

namespace MultiModal

section CanonicalModelDefs

variable {I : Type u} {P : Type v}

/-- A formula set $\Gamma$ is $\Lambda$-consistent if no finite list $l$ in $\Gamma$ satisfies
$\neg \bigwedge l \in \Lambda$. -/
def Consistent (Λ Γ : Set (Formula I P)) : Prop :=
  ¬ ∃ l : List (Formula I P), (∀ φ ∈ l, φ ∈ Γ) ∧ (Formula.conjList l).neg ∈ Λ
lemma consistent_def (Λ Γ : Set (Formula I P)) :
    Consistent Λ Γ =
      ¬ ∃ l : List (Formula I P), (∀ φ ∈ l, φ ∈ Γ) ∧ (Formula.conjList l).neg ∈ Λ := rfl
@[simp, grind =] theorem consistent_iff {Λ Γ : Set (Formula I P)} :
    Consistent Λ Γ ↔
      ¬ ∃ l : List (Formula I P), (∀ φ ∈ l, φ ∈ Γ) ∧ (Formula.conjList l).neg ∈ Λ := Iff.rfl

/-- Subsets of $\Lambda$-consistent sets are $\Lambda$-consistent. -/
theorem Consistent.mono {Λ Γ₁ Γ₂ : Set (Formula I P)}
    (hsub : Γ₁ ⊆ Γ₂) (hcon : Consistent Λ Γ₂) : Consistent Λ Γ₁ :=
  fun ⟨l, hl, hmem⟩ ↦ hcon ⟨l, fun φ hφ ↦ hsub (hl φ hφ), hmem⟩

/-- $\Gamma \vdash_\Lambda \varphi$: some finite list $l$ in $\Gamma$ has $\bigwedge l \to \varphi
\in \Lambda$. -/
def Derives (Λ Γ : Set (Formula I P)) (φ : Formula I P) : Prop :=
  ∃ l : List (Formula I P), (∀ ψ ∈ l, ψ ∈ Γ) ∧ (Formula.conjList l).imp φ ∈ Λ
lemma derives_def (Λ Γ : Set (Formula I P)) (φ : Formula I P) :
    Derives Λ Γ φ =
      ∃ l : List (Formula I P), (∀ ψ ∈ l, ψ ∈ Γ) ∧ (Formula.conjList l).imp φ ∈ Λ := rfl
@[simp, grind =] theorem derives_iff {Λ Γ : Set (Formula I P)} {φ : Formula I P} :
    Derives Λ Γ φ ↔
      ∃ l : List (Formula I P), (∀ ψ ∈ l, ψ ∈ Γ) ∧ (Formula.conjList l).imp φ ∈ Λ := Iff.rfl

/-- Derivability is monotone in the premise set. -/
theorem Derives.mono {Λ Γ₁ Γ₂ : Set (Formula I P)} {φ : Formula I P}
    (hsub : Γ₁ ⊆ Γ₂) (hd : Derives Λ Γ₁ φ) : Derives Λ Γ₂ φ :=
  let ⟨l, hl, hmem⟩ := hd; ⟨l, fun ψ hψ ↦ hsub (hl ψ hψ), hmem⟩

private lemma isPropositionalTautology_conjList_append (l₁ l₂ : List (Formula I P)) :
    ((Formula.conjList (l₁ ++ l₂)).iff
      ((Formula.conjList l₁).and (Formula.conjList l₂))).IsPropositionalTautology := by
  intro v; induction l₁ with
  | nil =>
    simp only [List.nil_append, Formula.conjList_nil, Formula.propEval_iff,
      Formula.propEval_and, Formula.propEval_top]
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons a tl ih =>
    simp only [List.cons_append, Formula.conjList_cons, Formula.propEval_iff,
      Formula.propEval_and] at ih ⊢
    exact ⟨fun ⟨ha, htl⟩ ↦ let ⟨h1, h2⟩ := ih.mp htl; ⟨⟨ha, h1⟩, h2⟩,
      fun ⟨⟨ha, h1⟩, h2⟩ ↦ ⟨ha, ih.mpr ⟨h1, h2⟩⟩⟩

private lemma isPropositionalTautology_conjList_filter [DecidableEq (Formula I P)]
    (l : List (Formula I P)) (χ : Formula I P) :
    ((χ.and (Formula.conjList (l.filter (fun ψ ↦ decide (ψ ≠ χ))))).imp
      (Formula.conjList l)).IsPropositionalTautology := by
  intro v; induction l with
  | nil =>
    simp only [List.filter_nil, Formula.conjList_nil, Formula.propEval_imp, Formula.propEval_top]
    exact fun _ ↦ trivial
  | cons a tl ih =>
    simp only [List.filter_cons, Formula.conjList_cons, Formula.propEval_imp,
      Formula.propEval_and] at ih ⊢
    by_cases ha : a = χ
    · subst ha
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact fun ⟨hχ, htl⟩ ↦ ⟨hχ, ih ⟨hχ, htl⟩⟩
    · simp only [ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, Formula.conjList_cons,
        Formula.propEval_and]
      exact fun ⟨hχ, ha', htl⟩ ↦ ⟨ha', ih ⟨hχ, htl⟩⟩

private lemma isPropositionalTautology_imp_conjList_of_forall_eq (χ : Formula I P)
    (l : List (Formula I P)) (hl : ∀ ψ ∈ l, ψ = χ) :
    (χ.imp (Formula.conjList l)).IsPropositionalTautology := by
  intro v; induction l with
  | nil =>
    simp only [Formula.conjList_nil, Formula.propEval_imp, Formula.propEval_top]
    exact fun _ ↦ trivial
  | cons a tl ih =>
    have ha : a = χ := hl a List.mem_cons_self
    have htl : ∀ ψ ∈ tl, ψ = χ := fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ)
    simp only [Formula.conjList_cons, Formula.propEval_imp, Formula.propEval_and]
    exact fun hχ ↦ ⟨ha ▸ hχ, (Formula.propEval_imp v χ (Formula.conjList tl)).mp (ih htl) hχ⟩

private lemma mem_and_imp_left {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (φ ψ : Formula I P) : (φ.and ψ).imp φ ∈ Λ :=
  hΛ.taut _ fun v ↦ by simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.left
private lemma mem_and_imp_right {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (φ ψ : Formula I P) : (φ.and ψ).imp ψ ∈ Λ :=
  hΛ.taut _ fun v ↦ by simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.right
private lemma mem_imp_neg_imp_bot {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (φ : Formula I P) : (φ.imp (φ.neg.imp .bot)) ∈ Λ :=
  hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
    exact fun h hn ↦ hn h

private lemma mem_box_conjList_iff {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ) (i : I)
    (l : List (Formula I P)) :
    ((Formula.box i (Formula.conjList l)).iff
      (Formula.conjList (l.map (Formula.box i)))) ∈ Λ := by
  induction l with
  | nil =>
    simp only [Formula.conjList_nil, List.map_nil]
    have hbox := hΛ.nec i (hΛ.taut _ fun v ↦ (Formula.propEval_top v).mpr trivial)
    refine hΛ.mem_iff_intro
      (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_top]; exact fun _ ↦ trivial)
      (hΛ.mp hbox (hΛ.taut _ fun v ↦ by simp only [Formula.propEval_imp]; exact fun hb _ ↦ hb))
  | cons a tl ih =>
    simp only [Formula.conjList_cons, List.map_cons]
    have hdist := hΛ.mem_box_and_iff i a (Formula.conjList tl)
    have h1 := hΛ.mem_imp_and (mem_and_imp_left hΛ (Formula.box i a) _)
      (hΛ.mem_imp_trans (mem_and_imp_right hΛ (Formula.box i a) _) (hΛ.mem_iff_left ih))
    have h2 := hΛ.mem_imp_and (mem_and_imp_left hΛ (Formula.box i a) _)
      (hΛ.mem_imp_trans (mem_and_imp_right hΛ (Formula.box i a) _) (hΛ.mem_iff_right ih))
    exact hΛ.mem_iff_intro
      (hΛ.mem_imp_trans (hΛ.mem_iff_left hdist) h1) (hΛ.mem_imp_trans h2 (hΛ.mem_iff_right hdist))

namespace IsNormalLogic

variable {Λ : Set (Formula I P)}

/-- $\Gamma$ is $\Lambda$-consistent iff no finite conjunction in $\Gamma$ implies $\bot$. -/
theorem consistent_iff_imp_bot (hΛ : IsNormalLogic Λ) (Γ : Set (Formula I P)) :
    Consistent Λ Γ ↔
      ¬ ∃ l : List (Formula I P), (∀ φ ∈ l, φ ∈ Γ) ∧ (Formula.conjList l).imp .bot ∈ Λ := by
  refine not_congr ⟨fun ⟨l, hl, hneg⟩ ↦ ⟨l, hl, hΛ.mp hneg (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
      exact fun hn ha ↦ hn ha)⟩,
    fun ⟨l, hl, himp⟩ ↦ ⟨l, hl, hΛ.mp himp (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
      exact fun hab ha ↦ hab ha)⟩⟩

/-- $\Gamma$ is $\Lambda$-consistent iff $\Gamma \not\vdash_\Lambda \bot$. -/
theorem consistent_iff_not_derives_bot (hΛ : IsNormalLogic Λ) (Γ : Set (Formula I P)) :
    Consistent Λ Γ ↔ ¬ Derives Λ Γ .bot := hΛ.consistent_iff_imp_bot Γ

/-- The empty set is $\Lambda$-consistent iff $\bot \notin \Lambda$. -/
theorem consistent_empty_iff_bot_notMem (hΛ : IsNormalLogic Λ) :
    Consistent Λ (∅ : Set (Formula I P)) ↔ Formula.bot ∉ Λ := by
  rw [hΛ.consistent_iff_imp_bot]
  refine ⟨fun h hbot ↦ ?_, fun hbot ⟨l, hl, himp⟩ ↦ ?_⟩
  · refine h ⟨[], by simp, hΛ.mp hbot (hΛ.taut _ fun v ↦ ?_)⟩
    simp only [Formula.conjList_nil, Formula.propEval_imp, Formula.propEval_bot]; exact False.elim
  · cases l with
    | nil => exact hbot (hΛ.mp (hΛ.taut _ fun v ↦ (Formula.propEval_top v).mpr trivial) himp)
    | cons φ _ => exact hl φ List.mem_cons_self

/-- Any normal logic omitting some formula has consistent empty premise set. -/
theorem consistent_empty_of_notMem (hΛ : IsNormalLogic Λ) {φ : Formula I P} (hφ : φ ∉ Λ) :
    Consistent Λ (∅ : Set (Formula I P)) :=
  (hΛ.consistent_empty_iff_bot_notMem).mpr fun hbot ↦ hφ (hΛ.mp hbot (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_bot]; exact False.elim))

/-- If $\varphi \notin \Lambda$, then $\{\neg \varphi\}$ is $\Lambda$-consistent. -/
theorem consistent_singleton_neg_of_notMem (hΛ : IsNormalLogic Λ) {φ : Formula I P}
    (hφ : φ ∉ Λ) : Consistent Λ ({φ.neg} : Set (Formula I P)) := by
  intro ⟨l, hl, hneg⟩
  have htau := isPropositionalTautology_imp_conjList_of_forall_eq φ.neg l
    fun ψ hψ ↦ Set.mem_singleton_iff.mp (hl ψ hψ)
  have hdn : Formula.IsPropositionalTautology
      ((Formula.conjList l).neg.imp ((φ.neg.imp (Formula.conjList l)).imp φ)) := fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg]
    exact fun hnl hfc ↦ Classical.byContradiction fun hnφ ↦ hnl (hfc hnφ)
  exact hφ (hΛ.mp (hΛ.taut _ htau) (hΛ.mp hneg (hΛ.taut _ hdn)))

/-- Every member of $\Gamma$ is derivable from $\Gamma$ over $\Lambda$. -/
theorem derives_of_mem (hΛ : IsNormalLogic Λ) {Γ : Set (Formula I P)} {φ : Formula I P}
    (hφ : φ ∈ Γ) : Derives Λ Γ φ :=
  ⟨[φ], fun ψ hψ ↦ (List.mem_singleton.mp hψ) ▸ hφ, hΛ.taut _ fun v ↦ by
    simp only [Formula.conjList_cons, Formula.conjList_nil, Formula.propEval_imp,
      Formula.propEval_and]; exact And.left⟩

/-- Every theorem of $\Lambda$ is derivable from any premise set $\Gamma$. -/
theorem derives_of_mem_logic (hΛ : IsNormalLogic Λ) (Γ : Set (Formula I P)) {φ : Formula I P}
    (hφ : φ ∈ Λ) : Derives Λ Γ φ :=
  ⟨[], by simp, hΛ.mp hφ (hΛ.taut _ fun v ↦ by
    simp only [Formula.conjList_nil, Formula.propEval_imp, Formula.propEval_top]
    exact fun ha _ ↦ ha)⟩

/-- Derivability from $\Gamma$ is closed under modus ponens. -/
theorem derives_mp (hΛ : IsNormalLogic Λ) {Γ : Set (Formula I P)} {φ ψ : Formula I P}
    (hφ : Derives Λ Γ φ) (himp : Derives Λ Γ (φ.imp ψ)) : Derives Λ Γ ψ := by
  rcases hφ with ⟨l₁, hl₁, h1⟩; rcases himp with ⟨l₂, hl₂, h2⟩
  refine ⟨l₁ ++ l₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁ χ) (hl₂ χ), ?_⟩
  have hcomb : ((Formula.conjList l₁).imp φ).imp (((Formula.conjList l₂).imp (φ.imp ψ)).imp
      (((Formula.conjList (l₁ ++ l₂)).iff ((Formula.conjList l₁).and (Formula.conjList l₂))).imp
      ((Formula.conjList (l₁ ++ l₂)).imp ψ))) ∈ Λ := hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_and]
    exact fun ha hb hc hd ↦ let ⟨h1v, h2v⟩ := hc.mp hd; hb h2v (ha h1v)
  exact hΛ.mp (hΛ.taut _ (isPropositionalTautology_conjList_append l₁ l₂))
    (hΛ.mp h2 (hΛ.mp h1 hcomb))

/-- $\Gamma \cup \{\varphi\}$ is $\Lambda$-inconsistent iff $\Gamma \vdash_\Lambda \neg \varphi$. -/
theorem not_consistent_insert_iff_derives_neg (hΛ : IsNormalLogic Λ) {Γ : Set (Formula I P)}
    {φ : Formula I P} : ¬ Consistent Λ (insert φ Γ) ↔ Derives Λ Γ φ.neg := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hmem⟩ hcon ↦ ?_⟩
  · rw [consistent_iff, not_not] at h; rcases h with ⟨l, hl, hneg⟩
    refine ⟨l.filter (fun ψ ↦ decide (ψ ≠ φ)), fun ψ hψ ↦ ?_, ?_⟩
    · have hm := List.mem_filter.mp hψ
      exact (Set.mem_insert_iff.mp (hl ψ hm.1)).resolve_left (of_decide_eq_true hm.2)
    · have hcomb : ((φ.and (Formula.conjList (l.filter (fun ψ ↦ decide (ψ ≠ φ))))).imp
          (Formula.conjList l)).imp ((Formula.conjList l).neg.imp
            ((Formula.conjList (l.filter (fun ψ ↦ decide (ψ ≠ φ)))).imp φ.neg)) ∈ Λ :=
        hΛ.taut _ fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_neg]
          exact fun h1 h2 hl' hφ ↦ h2 (h1 ⟨hφ, hl'⟩)
      exact hΛ.mp hneg (hΛ.mp (hΛ.taut _ (isPropositionalTautology_conjList_filter l φ)) hcomb)
  · refine hcon ⟨φ :: l, fun ψ hψ ↦ (List.mem_cons.mp hψ).elim
      (fun e ↦ e ▸ Set.mem_insert φ Γ) (fun ht ↦ Set.mem_insert_of_mem φ (hl ψ ht)), ?_⟩
    exact hΛ.mp hmem (hΛ.taut _ fun v ↦ by
      simp only [Formula.conjList_cons, Formula.propEval_imp, Formula.propEval_neg,
        Formula.propEval_and]; exact fun hl' ⟨hφ, hcl⟩ ↦ hl' hcl hφ)

/-- If $\Gamma$ is $\Lambda$-consistent and $\Gamma \vdash_\Lambda \varphi$, then
$\Gamma \cup \{\varphi\}$ is $\Lambda$-consistent. -/
theorem consistent_insert_of_derives (hΛ : IsNormalLogic Λ) {Γ : Set (Formula I P)}
    {φ : Formula I P} (hcon : Consistent Λ Γ) (hd : Derives Λ Γ φ) :
    Consistent Λ (insert φ Γ) := Classical.byContradiction fun hinc ↦
  (hΛ.consistent_iff_not_derives_bot Γ).mp hcon (hΛ.derives_mp
    (hΛ.not_consistent_insert_iff_derives_neg.mp hinc)
    (hΛ.derives_mp hd (hΛ.derives_of_mem_logic Γ (mem_imp_neg_imp_bot hΛ φ))))

end IsNormalLogic

/-- A formula set $\Gamma$ is a *maximal $\Lambda$-consistent set* (MCS) if it is
$\Lambda$-consistent and equals every $\Lambda$-consistent superset $\Delta \supseteq \Gamma$. -/
def IsMaxConsistent (Λ Γ : Set (Formula I P)) : Prop :=
  Consistent Λ Γ ∧ ∀ Δ : Set (Formula I P), Consistent Λ Δ → Γ ⊆ Δ → Δ = Γ
lemma isMaxConsistent_def (Λ Γ : Set (Formula I P)) :
    IsMaxConsistent Λ Γ =
      (Consistent Λ Γ ∧ ∀ Δ : Set (Formula I P), Consistent Λ Δ → Γ ⊆ Δ → Δ = Γ) := rfl
@[simp, grind =] theorem isMaxConsistent_iff {Λ Γ : Set (Formula I P)} :
    IsMaxConsistent Λ Γ ↔
      Consistent Λ Γ ∧ ∀ Δ : Set (Formula I P), Consistent Λ Δ → Γ ⊆ Δ → Δ = Γ := Iff.rfl

/-- The type $W^\Lambda$ of all maximal $\Lambda$-consistent sets of formulas. -/
def MaxConsistent (Λ : Set (Formula I P)) : Type (max u v) :=
  {Γ : Set (Formula I P) // IsMaxConsistent Λ Γ}
lemma maxConsistent_def (Λ : Set (Formula I P)) :
    MaxConsistent Λ = {Γ : Set (Formula I P) // IsMaxConsistent Λ Γ} := rfl

namespace MaxConsistent

variable {Λ : Set (Formula I P)}
/-- Extensionality for maximal $\Lambda$-consistent sets by underlying formula set. -/
@[ext] theorem ext {Γ Δ : MaxConsistent Λ} (h : Γ.val = Δ.val) : Γ = Δ := Subtype.ext h
/-- A bundled `MaxConsistent Λ` element satisfies `IsMaxConsistent Λ`. -/
theorem isMaxConsistent (Γ : MaxConsistent Λ) : IsMaxConsistent Λ Γ.val := Γ.property
/-- Every maximal $\Lambda$-consistent set is $\Lambda$-consistent. -/
theorem consistent (Γ : MaxConsistent Λ) : Consistent Λ Γ.val := Γ.property.1
/-- Every $\Lambda$-consistent superset of a maximal $\Lambda$-consistent set equals it. -/
theorem maximal (Γ : MaxConsistent Λ) {Δ : Set (Formula I P)} (hcon : Consistent Λ Δ)
    (hsub : Γ.val ⊆ Δ) : Δ = Γ.val := Γ.property.2 Δ hcon hsub

/-- If inserting $\varphi$ preserves $\Lambda$-consistency, then $\varphi \in \Gamma$. -/
theorem mem_of_consistent_insert (Γ : MaxConsistent Λ) {φ : Formula I P}
    (hcon : Consistent Λ (insert φ Γ.val)) : φ ∈ Γ.val := by
  have heq : insert φ Γ.val = Γ.val := Γ.maximal hcon (Set.subset_insert φ Γ.val)
  rw [← heq]; exact Set.mem_insert φ Γ.val

/-- Every maximal $\Lambda$-consistent set is closed under $\Lambda$-derivability. -/
theorem mem_of_derives (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) {φ : Formula I P}
    (hd : Derives Λ Γ.val φ) : φ ∈ Γ.val :=
  Γ.mem_of_consistent_insert (hΛ.consistent_insert_of_derives Γ.consistent hd)

/-- Every theorem of a normal logic $\Lambda$ belongs to every maximal $\Lambda$-consistent set. -/
theorem subset_of_isNormalLogic (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) : Λ ⊆ Γ.val :=
  fun _ hφ ↦ Γ.mem_of_derives hΛ (hΛ.derives_of_mem_logic Γ.val hφ)

/-- $\bot$ never belongs to any maximal $\Lambda$-consistent set. -/
theorem bot_notMem (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) : Formula.bot ∉ Γ.val := fun h ↦
  (hΛ.consistent_iff_not_derives_bot Γ.val).mp Γ.consistent (hΛ.derives_of_mem h)

/-- Every maximal $\Lambda$-consistent set is closed under modus ponens. -/
theorem mp (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) {φ ψ : Formula I P}
    (hφ : φ ∈ Γ.val) (himp : φ.imp ψ ∈ Γ.val) : ψ ∈ Γ.val :=
  Γ.mem_of_derives hΛ (hΛ.derives_mp (hΛ.derives_of_mem hφ) (hΛ.derives_of_mem himp))

/-- Negation completeness: $\neg \varphi \in \Gamma \iff \varphi \notin \Gamma$. -/
theorem neg_mem_iff (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) (φ : Formula I P) :
    φ.neg ∈ Γ.val ↔ φ ∉ Γ.val := by
  refine ⟨fun hn hφ ↦ ?_, fun hφ ↦ ?_⟩
  · have hbot := hΛ.derives_mp (hΛ.derives_of_mem hn) (hΛ.derives_mp (hΛ.derives_of_mem hφ)
      (hΛ.derives_of_mem_logic Γ.val (mem_imp_neg_imp_bot hΛ φ)))
    exact (hΛ.consistent_iff_not_derives_bot Γ.val).mp Γ.consistent hbot
  · have hinc : ¬ Consistent Λ (insert φ Γ.val) := fun hcon ↦ hφ (Γ.mem_of_consistent_insert hcon)
    exact Γ.mem_of_derives hΛ (hΛ.not_consistent_insert_iff_derives_neg.mp hinc)

/-- Implication clause: $(\varphi \to \psi) \in \Gamma \iff (\varphi \in \Gamma \implies \psi \in
\Gamma)$. -/
theorem imp_mem_iff (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) (φ ψ : Formula I P) :
    φ.imp ψ ∈ Γ.val ↔ (φ ∈ Γ.val → ψ ∈ Γ.val) := by
  refine ⟨fun himp hφ ↦ Γ.mp hΛ hφ himp, fun h ↦ ?_⟩
  by_cases hφ : φ ∈ Γ.val
  · exact Γ.mp hΛ (h hφ) (Γ.subset_of_isNormalLogic hΛ (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp]; exact fun b _ ↦ b))
  · exact Γ.mp hΛ ((Γ.neg_mem_iff hΛ φ).mpr hφ) (Γ.subset_of_isNormalLogic hΛ (hΛ.taut _ fun v ↦
      by simp only [Formula.propEval_imp, Formula.propEval_neg]; exact fun hn ha ↦ absurd ha hn))

/-- Conjunction clause: $(\varphi \land \psi) \in \Gamma \iff (\varphi \in \Gamma \land \psi \in
\Gamma)$. -/
theorem and_mem_iff (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) (φ ψ : Formula I P) :
    φ.and ψ ∈ Γ.val ↔ φ ∈ Γ.val ∧ ψ ∈ Γ.val := by
  refine ⟨fun h ↦ ⟨Γ.mp hΛ h (Γ.subset_of_isNormalLogic hΛ (mem_and_imp_left hΛ φ ψ)),
    Γ.mp hΛ h (Γ.subset_of_isNormalLogic hΛ (mem_and_imp_right hΛ φ ψ))⟩,
    fun ⟨hφ, hψ⟩ ↦ Γ.mp hΛ hψ (Γ.mp hΛ hφ (Γ.subset_of_isNormalLogic hΛ (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]; exact fun a b ↦ ⟨a, b⟩)))⟩

/-- List conjunction membership in a maximal consistent set. -/
theorem conjList_mem_iff (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) (l : List (Formula I P)) :
    Formula.conjList l ∈ Γ.val ↔ ∀ φ ∈ l, φ ∈ Γ.val := by
  induction l with
  | nil =>
    simp only [Formula.conjList_nil, List.not_mem_nil, false_implies, implies_true, iff_true]
    exact Γ.subset_of_isNormalLogic hΛ (hΛ.taut _ fun v ↦ (Formula.propEval_top v).mpr trivial)
  | cons a tl ih =>
    simp only [Formula.conjList_cons, Γ.and_mem_iff hΛ, ih, List.mem_cons, forall_eq_or_imp]

end MaxConsistent

end CanonicalModelDefs

section LindenbaumAndCanonicalModel

variable {I : Type u} {P : Type v}

private lemma chain_list_subset_mem {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ l : List α, (∀ x ∈ l, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ l, x ∈ s
  | [], _ => let ⟨s, hs⟩ := hne; ⟨s, hs, by simp⟩
  | a :: tl, hl => by
    obtain ⟨s₁, hs₁, ha⟩ := hl a List.mem_cons_self
    obtain ⟨s₂, hs₂, htl⟩ := chain_list_subset_mem hc hne tl
      fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    rcases hc.total hs₁ hs₂ with h12 | h21
    · exact ⟨s₂, hs₂, fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ h12 ha) (htl x)⟩
    · exact ⟨s₁, hs₁,
        fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ ha) (fun h ↦ h21 (htl x h))⟩

/-- Lindenbaum's extension lemma: every $\Lambda$-consistent set $\Gamma_0$ is contained in a
maximal $\Lambda$-consistent set $\Gamma \in W^\Lambda$. -/
theorem lindenbaum {Λ Γ₀ : Set (Formula I P)} (hcon : Consistent Λ Γ₀) :
    ∃ Γ : MaxConsistent Λ, Γ₀ ⊆ Γ.val := by
  let S : Set (Set (Formula I P)) := {Δ | Γ₀ ⊆ Δ ∧ Consistent Λ Δ}
  obtain ⟨Γ, hΓ₀, hmax⟩ := zorn_subset_nonempty S (fun c hcS hchain hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne; exact (hcS hs).1.trans (Set.subset_sUnion_of_mem hs)
    · intro ⟨l, hl, hneg⟩
      obtain ⟨s, hs, hls⟩ := chain_list_subset_mem hchain hne l hl
      exact (hcS hs).2 ⟨l, hls, hneg⟩) Γ₀ ⟨Set.Subset.rfl, hcon⟩
  refine ⟨⟨Γ, hmax.prop.2, fun Δ hΔ hΓΔ ↦ ?_⟩, hΓ₀⟩
  exact (hmax.eq_of_subset ⟨hΓ₀.trans hΓΔ, hΔ⟩ hΓΔ).symm

/-- The $\Box_i$-preimage $\Gamma^{\Box_i} := \{\varphi \mid \Box_i \varphi \in \Gamma\}$. -/
def boxPreimage (i : I) (Γ : Set (Formula I P)) : Set (Formula I P) :=
  {φ : Formula I P | Formula.box i φ ∈ Γ}
lemma boxPreimage_def (i : I) (Γ : Set (Formula I P)) :
    boxPreimage i Γ = {φ : Formula I P | Formula.box i φ ∈ Γ} := rfl
@[simp, grind =] theorem mem_boxPreimage_iff {i : I} {Γ : Set (Formula I P)} {φ : Formula I P} :
    φ ∈ boxPreimage i Γ ↔ Formula.box i φ ∈ Γ := Iff.rfl

/-- Canonical Kripke accessibility relation $R_i^\Lambda$ on $W^\Lambda$. -/
def canonicalRel (Λ : Set (Formula I P)) : I → SetRel (MaxConsistent Λ) (MaxConsistent Λ) :=
  fun i ↦ {p : MaxConsistent Λ × MaxConsistent Λ |
    ∀ φ : Formula I P, Formula.box i φ ∈ p.1.val → φ ∈ p.2.val}
lemma canonicalRel_def (Λ : Set (Formula I P)) :
    canonicalRel Λ = fun i ↦ {p : MaxConsistent Λ × MaxConsistent Λ |
      ∀ φ : Formula I P, Formula.box i φ ∈ p.1.val → φ ∈ p.2.val} := rfl
@[simp, grind =] theorem mem_canonicalRel_iff {Λ : Set (Formula I P)} {i : I}
    {Γ Δ : MaxConsistent Λ} :
    (Γ, Δ) ∈ canonicalRel Λ i ↔ ∀ φ : Formula I P, Formula.box i φ ∈ Γ.val → φ ∈ Δ.val := Iff.rfl
/-- Canonical accessibility `(Γ, Δ) ∈ canonicalRel Λ i` holds iff `boxPreimage i Γ.1 ⊆ Δ.1`. -/
theorem mem_canonicalRel_iff_boxPreimage_subset {Λ : Set (Formula I P)} {i : I}
    {Γ Δ : MaxConsistent Λ} : (Γ, Δ) ∈ canonicalRel Λ i ↔ boxPreimage i Γ.val ⊆ Δ.val := Iff.rfl

/-- Canonical atomic valuation $V^\Lambda(p) := \{\Gamma \in W^\Lambda \mid p \in \Gamma\}$. -/
def canonicalVal (Λ : Set (Formula I P)) : P → Set (MaxConsistent Λ) :=
  fun p ↦ {Γ : MaxConsistent Λ | Formula.var p ∈ Γ.val}
lemma canonicalVal_def (Λ : Set (Formula I P)) :
    canonicalVal Λ = fun p ↦ {Γ : MaxConsistent Λ | Formula.var p ∈ Γ.val} := rfl
lemma canonicalVal_apply (Λ : Set (Formula I P)) (p : P) :
    canonicalVal Λ p = {Γ : MaxConsistent Λ | Formula.var p ∈ Γ.val} := rfl
@[simp, grind =] theorem mem_canonicalVal_iff {Λ : Set (Formula I P)} {p : P}
    {Γ : MaxConsistent Λ} : Γ ∈ canonicalVal Λ p ↔ Formula.var p ∈ Γ.val := Iff.rfl

/-- The canonical Kripke frame $F^\Lambda = (W^\Lambda, (R_i^\Lambda)_{i \in I})$ for a
$\Lambda$-consistent theory. -/
noncomputable def canonicalKripkeFrame (Λ : Set (Formula I P)) (hcon : Consistent Λ ∅) :
    KripkeFrame.{u, max u v} I where
  World := MaxConsistent Λ
  nonempty := let ⟨Γ, _⟩ := lindenbaum hcon; ⟨Γ⟩
  rel := canonicalRel Λ
lemma canonicalKripkeFrame_world (Λ : Set (Formula I P)) (hcon : Consistent Λ ∅) :
    (canonicalKripkeFrame Λ hcon).World = MaxConsistent Λ := rfl
@[simp] theorem canonicalKripkeFrame_rel (Λ : Set (Formula I P)) (hcon : Consistent Λ ∅) :
    (canonicalKripkeFrame Λ hcon).rel = canonicalRel Λ := rfl

/-- Existence Lemma: $\Box_i \varphi \in \Gamma \iff \forall \Delta,\, (\Gamma, \Delta) \in
R_i^\Lambda \implies \varphi \in \Delta$. -/
theorem existence_lemma {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ)
    (i : I) (φ : Formula I P) :
    Formula.box i φ ∈ Γ.val ↔ ∀ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ i → φ ∈ Δ.val := by
  refine ⟨fun hbox Δ hrel ↦ hrel φ hbox, fun hall ↦ ?_⟩
  by_contra hnot
  have hcon : Consistent Λ (insert φ.neg (boxPreimage i Γ.val)) := by
    by_contra hinc
    obtain ⟨l, hl, himp⟩ := hΛ.not_consistent_insert_iff_derives_neg.mp hinc
    have himp' : (Formula.conjList l).imp φ ∈ Λ := hΛ.mp himp (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg]
      exact fun h1 h2 ↦ Classical.byContradiction fun hnφ ↦ h1 h2 hnφ)
    have hdist := hΛ.mem_imp_trans (hΛ.mem_iff_right (mem_box_conjList_iff hΛ i l))
      (hΛ.mem_box_mono i himp')
    exact hnot (Γ.mem_of_derives hΛ ⟨l.map (Formula.box i), fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩; exact hl χ hχ, hdist⟩)
  obtain ⟨Δ, hsub⟩ := lindenbaum hcon
  exact ((Δ.neg_mem_iff hΛ φ).mp (hsub (Set.mem_insert _ _)))
    (hall Δ ((Set.subset_insert _ _).trans hsub))

/-- Diamond form of the Existence Lemma: $\Diamond_i \varphi \in \Gamma \iff \exists \Delta,\,
(\Gamma, \Delta) ∈ R_i^\Lambda \land \varphi \in \Delta$. -/
theorem dia_mem_iff_exists_canonicalRel_mem {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (Γ : MaxConsistent Λ) (i : I) (φ : Formula I P) :
    Formula.dia i φ ∈ Γ.val ↔ ∃ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ i ∧ φ ∈ Δ.val := by
  rw [Formula.dia_def, Γ.neg_mem_iff hΛ, existence_lemma hΛ]; push Not
  exact ⟨fun ⟨Δ, hrel, hn⟩ ↦ ⟨Δ, hrel, Classical.byContradiction fun h ↦
      hn ((Δ.neg_mem_iff hΛ φ).mpr h)⟩,
    fun ⟨Δ, hrel, hφ⟩ ↦ ⟨Δ, hrel, fun hn ↦ (Δ.neg_mem_iff hΛ φ).mp hn hφ⟩⟩

/-- Truth Lemma: $\mathcal{M}^\Lambda, \Gamma \models \varphi \iff \varphi \in \Gamma$. -/
theorem truth_lemma {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ) (φ : Formula I P)
    (Γ : MaxConsistent Λ) : φ.KripkeSatisfies (canonicalRel Λ) (canonicalVal Λ) Γ ↔ φ ∈ Γ.val := by
  induction φ generalizing Γ with
  | bot => simp only [Formula.kripkeSatisfies_bot, false_iff]; exact Γ.bot_notMem hΛ
  | var p => simp only [Formula.kripkeSatisfies_var, mem_canonicalVal_iff]
  | neg ψ ih => simp only [Formula.kripkeSatisfies_neg, ih, Γ.neg_mem_iff hΛ]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp only [Formula.kripkeSatisfies_and, ih₁, ih₂, Γ.and_mem_iff hΛ]
  | box i ψ ih =>
    simp only [Formula.kripkeSatisfies_box, existence_lemma hΛ Γ i ψ]
    exact ⟨fun h Δ hrel ↦ (ih Δ).mp (h Δ hrel), fun h Δ hrel ↦ (ih Δ).mpr (h Δ hrel)⟩

/-- Canonical completeness: $\varphi \in \Lambda$ iff $\varphi$ holds at every world of
$\mathcal{M}^\Lambda$. -/
theorem canonical_completeness {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ) (φ : Formula I P) :
    φ ∈ Λ ↔ ∀ Γ : MaxConsistent Λ, φ.KripkeSatisfies (canonicalRel Λ) (canonicalVal Λ) Γ := by
  refine ⟨fun hφ Γ ↦ (truth_lemma hΛ φ Γ).mpr (Γ.subset_of_isNormalLogic hΛ hφ), fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨Γ, hsub⟩ := lindenbaum (hΛ.consistent_singleton_neg_of_notMem hnot)
  exact ((Γ.neg_mem_iff hΛ φ).mp (hsub (Set.mem_singleton φ.neg)))
    ((truth_lemma hΛ φ Γ).mp (hall Γ))

/-- The Kripke frame logic of `canonicalKripkeFrame Λ hcon` is contained in $\Lambda$. -/
theorem canonicalKripkeFrame_logic_subset {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hcon : Consistent Λ ∅) : ((canonicalKripkeFrame Λ hcon).logic : Set (Formula I P)) ⊆ Λ :=
  fun φ hφ ↦ (canonical_completeness hΛ φ).mpr fun Γ ↦ hφ (canonicalVal Λ) Γ

/-- If $F^\Lambda \in \mathcal{C}$ and $\Lambda \subseteq \mathrm{Log}(\mathcal{C})$, then
$\mathrm{Log}(\mathcal{C}) = \Lambda$. -/
theorem kripkeClassLogic_eq_of_canonicalFrame_mem {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hcon : Consistent Λ ∅) {C : Set (KripkeFrame.{u, max u v} I)}
    (hmem : canonicalKripkeFrame Λ hcon ∈ C) (hsound : Λ ⊆ kripkeClassLogic C) :
    (kripkeClassLogic C : Set (Formula I P)) = Λ :=
  Set.Subset.antisymm (fun _ hφ ↦ canonicalKripkeFrame_logic_subset hΛ hcon (hφ _ hmem)) hsound

/-- If $F^\Lambda \in \mathcal{C}$ and $\Lambda \subseteq \mathrm{Log}(\mathcal{C})$, then
$\mathrm{Log}(F^\Lambda) = \Lambda$. -/
theorem kripkeFrameLogic_canonical_eq {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (hcon : Consistent Λ ∅) {C : Set (KripkeFrame.{u, max u v} I)}
    (hmem : canonicalKripkeFrame Λ hcon ∈ C) (hsound : Λ ⊆ kripkeClassLogic C) :
    ((canonicalKripkeFrame Λ hcon).logic : Set (Formula I P)) = Λ :=
  Set.Subset.antisymm (canonicalKripkeFrame_logic_subset hΛ hcon) (fun _ hφ ↦ hsound hφ _ hmem)

/-- Canonicity of $(\mathrm{T}_i)$ (schema form): $R_i^\Lambda$ is reflexive when all
$\mathrm{T}_i(\psi) \in \Lambda$. -/
theorem canonicalRel_refl_of_forall_axiomT {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} (hT : ∀ ψ : Formula I P, Formula.axiomT i ψ ∈ Λ) (Γ : MaxConsistent Λ) :
    (Γ, Γ) ∈ canonicalRel Λ i := fun ψ hbox ↦ Γ.mp hΛ hbox (Γ.subset_of_isNormalLogic hΛ (hT ψ))

/-- Canonicity of $(\mathrm{T}_i)$ (variable-instance form). -/
theorem canonicalRel_refl_of_axiomT {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} {p : P} (hT : Formula.axiomT i (.var p) ∈ Λ) (Γ : MaxConsistent Λ) :
    (Γ, Γ) ∈ canonicalRel Λ i :=
  canonicalRel_refl_of_forall_axiomT hΛ (fun ψ ↦ by simpa using hΛ.subst_closed hT (fun _ ↦ ψ)) Γ

/-- Canonicity of $(\mathrm{D}_i)$ from $\Box_i \top \to \Diamond_i \top \in \Lambda$. -/
theorem canonicalRel_serial_of_axiomD_top {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} (hD : Formula.axiomD i .top ∈ Λ) (Γ : MaxConsistent Λ) :
    ∃ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ i := by
  have htop := hΛ.nec i (hΛ.taut _ fun v ↦ (Formula.propEval_top v).mpr trivial)
  obtain ⟨Δ, hrel, _⟩ := (dia_mem_iff_exists_canonicalRel_mem hΛ Γ i .top).mp
    (Γ.subset_of_isNormalLogic hΛ (hΛ.mp htop hD))
  exact ⟨Δ, hrel⟩

/-- Canonicity of $(\mathrm{D}_i)$ (schema form): $R_i^\Lambda$ is serial when all
$\mathrm{D}_i(\psi) \in \Lambda$. -/
theorem canonicalRel_serial_of_forall_axiomD {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} (hD : ∀ ψ : Formula I P, Formula.axiomD i ψ ∈ Λ) (Γ : MaxConsistent Λ) :
    ∃ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ i :=
  canonicalRel_serial_of_axiomD_top hΛ (hD .top) Γ

/-- Canonicity of $(\mathrm{D}_i)$ (variable-instance form). -/
theorem canonicalRel_serial_of_axiomD {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i : I} {p : P} (hD : Formula.axiomD i (.var p) ∈ Λ) (Γ : MaxConsistent Λ) :
    ∃ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ i :=
  canonicalRel_serial_of_axiomD_top hΛ (by simpa using hΛ.subst_closed hD (fun _ ↦ .top)) Γ

/-- Canonicity of $(\mathrm{mix})$ (schema form): $(R_{i_1}^\Lambda \circ R_{i_2}^\Lambda) \cup
(R_{i_2}^\Lambda \circ R_{i_1}^\Lambda) \subseteq R_{i_0}^\Lambda$. -/
theorem canonicalRel_mix_of_forall_axiomMix {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i₀ i₁ i₂ : I} (hmix : ∀ ψ : Formula I P, Formula.axiomMix i₀ i₁ i₂ ψ ∈ Λ) :
    (canonicalRel Λ i₁).comp (canonicalRel Λ i₂) ⊆ canonicalRel Λ i₀ ∧
      (canonicalRel Λ i₂).comp (canonicalRel Λ i₁) ⊆ canonicalRel Λ i₀ :=
  ⟨fun ⟨Γ, _⟩ ⟨_, h1, h2⟩ φ hb ↦ h2 φ (h1 _
      ((Γ.and_mem_iff hΛ _ _).mp (Γ.mp hΛ hb (Γ.subset_of_isNormalLogic hΛ (hmix φ)))).1),
    fun ⟨Γ, _⟩ ⟨_, h2, h1⟩ φ hb ↦ h1 φ (h2 _
      ((Γ.and_mem_iff hΛ _ _).mp (Γ.mp hΛ hb (Γ.subset_of_isNormalLogic hΛ (hmix φ)))).2)⟩

/-- Canonicity of $(\mathrm{mix})$ (variable-instance form). -/
theorem canonicalRel_mix_of_axiomMix {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    {i₀ i₁ i₂ : I} {p : P} (hmix : Formula.axiomMix i₀ i₁ i₂ (.var p) ∈ Λ) :
    (canonicalRel Λ i₁).comp (canonicalRel Λ i₂) ⊆ canonicalRel Λ i₀ ∧
      (canonicalRel Λ i₂).comp (canonicalRel Λ i₁) ⊆ canonicalRel Λ i₀ :=
  canonicalRel_mix_of_forall_axiomMix hΛ fun ψ ↦ by simpa using hΛ.subst_closed hmix (fun _ ↦ ψ)

end LindenbaumAndCanonicalModel

section Filtrations

variable {I : Type u} {P : Type v} {W : Type w}

/-- The $\Gamma$-equivalence setoid $\sim_\Gamma$ on $W$. -/
def filtrationEquiv (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) : Setoid W where
  r w v := ∀ φ ∈ Γ, φ.KripkeSatisfies R V w ↔ φ.KripkeSatisfies R V v
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)⟩
lemma filtrationEquiv_r_iff {R : I → SetRel W W} {V : P → Set W} {Γ : Set (Formula I P)}
    {w v : W} :
    (filtrationEquiv R V Γ).r w v ↔
      ∀ φ ∈ Γ, φ.KripkeSatisfies R V w ↔ φ.KripkeSatisfies R V v := Iff.rfl

/-- Quotient world set $W_\Gamma := W / {\sim_\Gamma}$ for filtration through $\Gamma$. -/
def FiltrationQuotient (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) : Type w :=
  Quotient (filtrationEquiv R V Γ)
lemma filtrationQuotient_def (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) :
    FiltrationQuotient R V Γ = Quotient (filtrationEquiv R V Γ) := rfl
/-- `FiltrationQuotient R V Γ` is nonempty whenever the underlying world type `W` is nonempty. -/
instance instNonemptyFiltrationQuotient [Nonempty W] (R : I → SetRel W W) (V : P → Set W)
    (Γ : Set (Formula I P)) : Nonempty (FiltrationQuotient R V Γ) :=
  Nonempty.map (Quotient.mk (filtrationEquiv R V Γ)) inferInstance

/-- Canonical quotient projection $[w]_\Gamma : W \to W_\Gamma$. -/
def filtrationProj (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) (w : W) :
    FiltrationQuotient R V Γ := Quotient.mk (filtrationEquiv R V Γ) w
lemma filtrationProj_def (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) (w : W) :
    filtrationProj R V Γ w = Quotient.mk (filtrationEquiv R V Γ) w := rfl
@[simp, grind =] theorem filtrationProj_eq_iff {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} {w v : W} :
    filtrationProj R V Γ w = filtrationProj R V Γ v ↔
      ∀ φ ∈ Γ, φ.KripkeSatisfies R V w ↔ φ.KripkeSatisfies R V v := Quotient.eq
/-- The canonical filtration quotient map `filtrationProj` is surjective. -/
theorem filtrationProj_surjective (R : I → SetRel W W) (V : P → Set W)
    (Γ : Set (Formula I P)) : Function.Surjective (filtrationProj R V Γ) := Quotient.mk_surjective

/-- A pair `(Rf, Vf)` on `FiltrationQuotient R V Γ` is a *filtration* of `(R, V)` through
$\Gamma$ if it satisfies the valuation, forth, and $\Gamma$-back conditions. -/
structure IsFiltration (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P))
    (Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ))
    (Vf : P → Set (FiltrationQuotient R V Γ)) : Prop where
  /-- Valuation condition for variables in $\Gamma$. -/
  val : ∀ (p : P) (w : W), Formula.var p ∈ Γ → (filtrationProj R V Γ w ∈ Vf p ↔ w ∈ V p)
  /-- Forth condition: $(w, v) \in R_i \implies ([w]_\Gamma, [v]_\Gamma) \in R_i^f$. -/
  forth : ∀ (i : I) (w v : W), (w, v) ∈ R i →
    (filtrationProj R V Γ w, filtrationProj R V Γ v) ∈ Rf i
  /-- $\Gamma$-back condition for boxed formulas in $\Gamma$. -/
  back : ∀ (i : I) (w v : W) (φ : Formula I P), Formula.box i φ ∈ Γ →
    (filtrationProj R V Γ w, filtrationProj R V Γ v) ∈ Rf i →
    (Formula.box i φ).KripkeSatisfies R V w → φ.KripkeSatisfies R V v

lemma isFiltration_def (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P))
    (Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ))
    (Vf : P → Set (FiltrationQuotient R V Γ)) :
    IsFiltration R V Γ Rf Vf ↔
      (∀ p w, Formula.var p ∈ Γ → (filtrationProj R V Γ w ∈ Vf p ↔ w ∈ V p)) ∧
        (∀ i w v, (w, v) ∈ R i → (filtrationProj R V Γ w, filtrationProj R V Γ v) ∈ Rf i) ∧
        (∀ i w v φ, Formula.box i φ ∈ Γ → (filtrationProj R V Γ w, filtrationProj R V Γ v) ∈ Rf i →
          (Formula.box i φ).KripkeSatisfies R V w → φ.KripkeSatisfies R V v) :=
  ⟨fun h ↦ ⟨h.val, h.forth, h.back⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
@[simp, grind =] theorem isFiltration_iff {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)}
    {Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ)}
    {Vf : P → Set (FiltrationQuotient R V Γ)} :
    IsFiltration R V Γ Rf Vf ↔
      (∀ p w, Formula.var p ∈ Γ → (filtrationProj R V Γ w ∈ Vf p ↔ w ∈ V p)) ∧
        (∀ i w v, (w, v) ∈ R i → (filtrationProj R V Γ w, filtrationProj R V Γ v) ∈ Rf i) ∧
        (∀ i w v φ, Formula.box i φ ∈ Γ → (filtrationProj R V Γ w, filtrationProj R V Γ v) ∈ Rf i →
          (Formula.box i φ).KripkeSatisfies R V w → φ.KripkeSatisfies R V v) :=
  isFiltration_def R V Γ Rf Vf

/-- Minimal filtration relation $R_i^{\min}$ on $W_\Gamma$. -/
def minFiltrationRel (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) :
    I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ) :=
  fun i ↦ {p | ∃ w v : W, (w, v) ∈ R i ∧
    filtrationProj R V Γ w = p.1 ∧ filtrationProj R V Γ v = p.2}
lemma minFiltrationRel_def (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) :
    minFiltrationRel R V Γ = fun i ↦ {p | ∃ w v : W, (w, v) ∈ R i ∧
      filtrationProj R V Γ w = p.1 ∧ filtrationProj R V Γ v = p.2} := rfl
@[simp, grind =] theorem mem_minFiltrationRel_iff {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} {i : I} {q₁ q₂ : FiltrationQuotient R V Γ} :
    (q₁, q₂) ∈ minFiltrationRel R V Γ i ↔
      ∃ w v : W, (w, v) ∈ R i ∧
        filtrationProj R V Γ w = q₁ ∧ filtrationProj R V Γ v = q₂ := Iff.rfl

/-- Canonical quotient valuation $V_\Gamma(p) := \{[w]_\Gamma \mid p \in \Gamma \text{ and }
w \in V(p)\}$. -/
def filtrationVal (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) :
    P → Set (FiltrationQuotient R V Γ) :=
  fun p ↦ {q | Formula.var p ∈ Γ ∧ ∃ w ∈ V p, filtrationProj R V Γ w = q}
lemma filtrationVal_def (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) :
    filtrationVal R V Γ =
      fun p ↦ {q | Formula.var p ∈ Γ ∧ ∃ w ∈ V p, filtrationProj R V Γ w = q} := rfl
lemma filtrationVal_apply (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) (p : P) :
    filtrationVal R V Γ p =
      {q | Formula.var p ∈ Γ ∧ ∃ w ∈ V p, filtrationProj R V Γ w = q} := rfl
@[simp, grind =] theorem mem_filtrationVal_iff {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} {p : P} {q : FiltrationQuotient R V Γ} :
    q ∈ filtrationVal R V Γ p ↔
      Formula.var p ∈ Γ ∧ ∃ w ∈ V p, filtrationProj R V Γ w = q := Iff.rfl
/-- A projected world `[w]_Γ` satisfies `filtrationVal` at `p ∈ Γ` iff `w ∈ V p`. -/
theorem filtrationProj_mem_filtrationVal_iff {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} {p : P} (hp : Formula.var p ∈ Γ) (w : W) :
    filtrationProj R V Γ w ∈ filtrationVal R V Γ p ↔ w ∈ V p :=
  ⟨fun ⟨_, _, hw', heq⟩ ↦ ((filtrationProj_eq_iff.mp heq) (.var p) hp).mp hw',
    fun hw ↦ ⟨hp, w, hw, rfl⟩⟩

/-- When $\Gamma$ is subformula-closed, `(minFiltrationRel, filtrationVal)` is a filtration. -/
theorem isFiltration_minFiltration {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} (hΓ : Formula.IsSubformulaClosed Γ) :
    IsFiltration R V Γ (minFiltrationRel R V Γ) (filtrationVal R V Γ) where
  val p w hp := filtrationProj_mem_filtrationVal_iff hp w
  forth i w v hwv := ⟨w, v, hwv, rfl, rfl⟩
  back i w v φ hbox hmem hsatw := by
    rcases hmem with ⟨w', v', hw'v', hww', hvv'⟩
    have hbox' := ((filtrationProj_eq_iff.mp hww') (.box i φ) hbox).mpr hsatw
    exact ((filtrationProj_eq_iff.mp hvv') φ (hΓ.of_box hbox)).mp
      ((Formula.kripkeSatisfies_box.mp hbox') v' hw'v')

/-- The minimal filtration relation is contained in every filtration relation through $\Gamma$. -/
theorem minFiltrationRel_subset {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} {Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ)}
    {Vf : P → Set (FiltrationQuotient R V Γ)} (hRf : IsFiltration R V Γ Rf Vf) (i : I) :
    minFiltrationRel R V Γ i ⊆ Rf i := by
  rintro ⟨_, _⟩ ⟨w, v, hwv, rfl, rfl⟩; exact hRf.forth i w v hwv

/-- Filtration Fundamental Theorem: for subformula-closed $\Gamma$, any filtration `(Rf, Vf)`
through $\Gamma$, $\varphi \in \Gamma$, and $w \in W$,
`(Rf, Vf), [w]_\Gamma ⊨ \varphi ↔ (R, V), w ⊨ \varphi`. -/
theorem IsFiltration.satisfies_iff {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} {Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ)}
    {Vf : P → Set (FiltrationQuotient R V Γ)}
    (hΓ : Formula.IsSubformulaClosed Γ) (hRf : IsFiltration R V Γ Rf Vf)
    {φ : Formula I P} (hφ : φ ∈ Γ) (w : W) :
    φ.KripkeSatisfies Rf Vf (filtrationProj R V Γ w) ↔ φ.KripkeSatisfies R V w := by
  induction φ generalizing w with
  | bot => simp only [Formula.kripkeSatisfies_bot]
  | var p => exact hRf.val p w hφ
  | neg ψ ih => simp only [Formula.kripkeSatisfies_neg]; exact not_congr (ih (hΓ.of_neg hφ) w)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [Formula.kripkeSatisfies_and]
    exact and_congr (ih₁ (hΓ.and_left hφ) w) (ih₂ (hΓ.and_right hφ) w)
  | box i ψ ih =>
    simp only [Formula.kripkeSatisfies_box]
    refine ⟨fun h v hwv ↦ (ih (hΓ.of_box hφ) v).mp (h _ (hRf.forth i w v hwv)), fun h q hq ↦ ?_⟩
    obtain ⟨v, rfl⟩ := filtrationProj_surjective R V Γ q
    exact (ih (hΓ.of_box hφ) v).mpr (hRf.back i w v ψ hφ hq h)

/-- Truth-assignment map $W_\Gamma \to \mathcal{P}(\Gamma)$ for the finite cardinality bound. -/
def filtrationTruthAssignment (R : I → SetRel W W) (V : P → Set W) (Γ : Set (Formula I P)) :
    FiltrationQuotient R V Γ → Set Γ :=
  Quotient.lift (fun w ↦ {φ : Γ | φ.val.KripkeSatisfies R V w}) fun _ _ h ↦ by
    ext φ; exact h φ.val φ.property
@[simp, grind =] theorem filtrationTruthAssignment_proj (R : I → SetRel W W) (V : P → Set W)
    (Γ : Set (Formula I P)) (w : W) :
    filtrationTruthAssignment R V Γ (filtrationProj R V Γ w) =
      {φ : Γ | φ.val.KripkeSatisfies R V w} := rfl

/-- `filtrationTruthAssignment` is injective on $W_\Gamma$. -/
theorem filtrationTruthAssignment_injective (R : I → SetRel W W) (V : P → Set W)
    (Γ : Set (Formula I P)) : Function.Injective (filtrationTruthAssignment R V Γ) := by
  intro q₁ q₂ heq
  obtain ⟨w₁, rfl⟩ := filtrationProj_surjective R V Γ q₁
  obtain ⟨w₂, rfl⟩ := filtrationProj_surjective R V Γ q₂
  refine filtrationProj_eq_iff.mpr fun φ hφ ↦ ?_
  simpa only [filtrationTruthAssignment_proj, Set.mem_ofPred_eq] using Set.ext_iff.mp heq ⟨φ, hφ⟩

/-- Whenever $\Gamma$ is finite, `FiltrationQuotient R V Γ` is finite. -/
theorem finite_filtrationQuotient (R : I → SetRel W W) (V : P → Set W)
    {Γ : Set (Formula I P)} (hΓ : Γ.Finite) : Finite (FiltrationQuotient R V Γ) :=
  let _ : Finite Γ := hΓ.to_subtype
  Finite.of_injective _ (filtrationTruthAssignment_injective R V Γ)

/-- Cardinality bound for finite filtrations: $|W_\Gamma| \le 2^{|\Gamma|}$ when $\Gamma$ is
finite. -/
theorem card_filtrationQuotient_le (R : I → SetRel W W) (V : P → Set W)
    {Γ : Set (Formula I P)} (hΓ : Γ.Finite) :
    Nat.card (FiltrationQuotient R V Γ) ≤ 2 ^ Γ.ncard := by
  classical let _ : Fintype Γ := hΓ.fintype
  have hle := Nat.card_le_card_of_injective _ (filtrationTruthAssignment_injective R V Γ)
  have hset : Nat.card (Set Γ) = 2 ^ Γ.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Set.fintypeCard_eq_ncard]
  exact hle.trans_eq hset

/-- Any filtration preserves reflexivity of $R_i$. -/
theorem IsFiltration.refl {R : I → SetRel W W} {V : P → Set W} {Γ : Set (Formula I P)}
    {Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ)}
    {Vf : P → Set (FiltrationQuotient R V Γ)} (hRf : IsFiltration R V Γ Rf Vf) {i : I}
    (hrefl : ∀ w : W, (w, w) ∈ R i) (q : FiltrationQuotient R V Γ) : (q, q) ∈ Rf i := by
  obtain ⟨w, rfl⟩ := filtrationProj_surjective R V Γ q; exact hRf.forth i w w (hrefl w)

/-- Any filtration preserves seriality of $R_i$. -/
theorem IsFiltration.serial {R : I → SetRel W W} {V : P → Set W} {Γ : Set (Formula I P)}
    {Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ)}
    {Vf : P → Set (FiltrationQuotient R V Γ)} (hRf : IsFiltration R V Γ Rf Vf) {i : I}
    (hser : ∀ w : W, ∃ v : W, (w, v) ∈ R i) (q : FiltrationQuotient R V Γ) :
    ∃ q' : FiltrationQuotient R V Γ, (q, q') ∈ Rf i := by
  obtain ⟨w, rfl⟩ := filtrationProj_surjective R V Γ q
  obtain ⟨v, hwv⟩ := hser w; exact ⟨filtrationProj R V Γ v, hRf.forth i w v hwv⟩

/-- The $\mathrm{mix}$-augmented relation $R_0 \cup (R_1 \circ R_2) \cup (R_2 \circ R_1)$. -/
def mixAugmentRel {W' : Type*} (R₀ R₁ R₂ : SetRel W' W') : SetRel W' W' :=
  R₀ ∪ R₁.comp R₂ ∪ R₂.comp R₁
lemma mixAugmentRel_def {W' : Type*} (R₀ R₁ R₂ : SetRel W' W') :
    mixAugmentRel R₀ R₁ R₂ = R₀ ∪ R₁.comp R₂ ∪ R₂.comp R₁ := rfl
@[simp, grind =] theorem mem_mixAugmentRel_iff {W' : Type*} {R₀ R₁ R₂ : SetRel W' W'}
    {p : W' × W'} : p ∈ mixAugmentRel R₀ R₁ R₂ ↔ p ∈ R₀ ∨ p ∈ R₁.comp R₂ ∨ p ∈ R₂.comp R₁ := by
  simp only [mixAugmentRel_def, Set.mem_union, or_assoc]

/-- Updating component $i_0$ of `Rf` by `mixAugmentRel (Rf i₀) (Rf i₁) (Rf i₂)` while keeping all
other modality relations unchanged. -/
noncomputable def mixAugmentRelFamily {W' : Type*} (Rf : I → SetRel W' W') (i₀ i₁ i₂ : I) :
    I → SetRel W' W' := by
  classical exact fun i ↦ if i = i₀ then mixAugmentRel (Rf i₀) (Rf i₁) (Rf i₂) else Rf i
lemma mixAugmentRelFamily_def {W' : Type*} (Rf : I → SetRel W' W') (i₀ i₁ i₂ : I) :
    mixAugmentRelFamily Rf i₀ i₁ i₂ = by
      classical exact fun i ↦ if i = i₀ then mixAugmentRel (Rf i₀) (Rf i₁) (Rf i₂) else Rf i :=
  rfl
@[simp, grind =] theorem mixAugmentRelFamily_self {W' : Type*} (Rf : I → SetRel W' W')
    (i₀ i₁ i₂ : I) :
    mixAugmentRelFamily Rf i₀ i₁ i₂ i₀ = mixAugmentRel (Rf i₀) (Rf i₁) (Rf i₂) := by
  classical simp [mixAugmentRelFamily_def]
@[simp] theorem mixAugmentRelFamily_ne {W' : Type*} (Rf : I → SetRel W' W')
    {i₀ i₁ i₂ i : I} (h : i ≠ i₀) : mixAugmentRelFamily Rf i₀ i₁ i₂ i = Rf i := by
  classical simp [mixAugmentRelFamily_def, h]
/-- `mixAugmentRelFamily` updates coordinate `i₀` of `Rf` to the `mix`-augmented relation. -/
theorem mixAugmentRelFamily_eq_update [DecidableEq I] {W' : Type*} (Rf : I → SetRel W' W')
    (i₀ i₁ i₂ : I) :
    mixAugmentRelFamily Rf i₀ i₁ i₂ =
      Function.update Rf i₀ (mixAugmentRel (Rf i₀) (Rf i₁) (Rf i₂)) := by
  ext i p; by_cases hi : i = i₀ <;> simp [hi]

/-- A formula set $\Gamma$ is $\mathrm{mix}$-closed wrt `(i₀, i₁, i₂)` if $\Box_{i_0} \varphi
\in \Gamma$ implies $\Box_{i_1} \Box_{i_2} \varphi \in \Gamma$ and $\Box_{i_2} \Box_{i_1} \varphi
\in \Gamma$. -/
def IsMixClosed (i₀ i₁ i₂ : I) (Γ : Set (Formula I P)) : Prop :=
  ∀ φ : Formula I P, Formula.box i₀ φ ∈ Γ →
    Formula.box i₁ (Formula.box i₂ φ) ∈ Γ ∧ Formula.box i₂ (Formula.box i₁ φ) ∈ Γ
lemma isMixClosed_def (i₀ i₁ i₂ : I) (Γ : Set (Formula I P)) :
    IsMixClosed i₀ i₁ i₂ Γ =
      (∀ φ : Formula I P, Formula.box i₀ φ ∈ Γ →
        Formula.box i₁ (Formula.box i₂ φ) ∈ Γ ∧ Formula.box i₂ (Formula.box i₁ φ) ∈ Γ) := rfl
@[simp, grind =] theorem isMixClosed_iff {i₀ i₁ i₂ : I} {Γ : Set (Formula I P)} :
    IsMixClosed i₀ i₁ i₂ Γ ↔
      ∀ φ : Formula I P, Formula.box i₀ φ ∈ Γ →
        Formula.box i₁ (Formula.box i₂ φ) ∈ Γ ∧ Formula.box i₂ (Formula.box i₁ φ) ∈ Γ := Iff.rfl

/-- Augmenting $R^s_{i_0}$ to `mixAugmentRel (Rf i₀) (Rf i₁) (Rf i₂)` preserves the filtration
property when $\Gamma$ is subformula-closed and $\mathrm{mix}$-closed and $(R, V)$ satisfies
$(\mathrm{mix})$. -/
theorem isFiltration_mixAugmentRelFamily {R : I → SetRel W W} {V : P → Set W}
    {Γ : Set (Formula I P)} {Rf : I → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ)}
    {Vf : P → Set (FiltrationQuotient R V Γ)} {i₀ i₁ i₂ : I}
    (hΓ : Formula.IsSubformulaClosed Γ) (hmixΓ : IsMixClosed i₀ i₁ i₂ Γ)
    (h12 : (R i₁).comp (R i₂) ⊆ R i₀) (h21 : (R i₂).comp (R i₁) ⊆ R i₀)
    (hRf : IsFiltration R V Γ Rf Vf) : IsFiltration R V Γ (mixAugmentRelFamily Rf i₀ i₁ i₂) Vf := by
  classical
  refine ⟨hRf.val, fun i w v hwv ↦ ?_, fun i w u φ hbox hrel hsatw ↦ ?_⟩
  · by_cases hi : i = i₀
    · subst hi; rw [mixAugmentRelFamily_self, mem_mixAugmentRel_iff]
      exact Or.inl (hRf.forth i w v hwv)
    · rw [mixAugmentRelFamily_ne _ hi]; exact hRf.forth i w v hwv
  · by_cases hi : i = i₀
    · subst hi; rw [mixAugmentRelFamily_self, mem_mixAugmentRel_iff] at hrel
      rcases hrel with h0 | ⟨q, hq1, hq2⟩ | ⟨q, hq1, hq2⟩
      · exact hRf.back i w u φ hbox h0 hsatw
      · obtain ⟨v, rfl⟩ := filtrationProj_surjective R V Γ q
        have hbox12 := (hmixΓ φ hbox).1
        have hsat12 : (Formula.box i₁ (Formula.box i₂ φ)).KripkeSatisfies R V w := by
          simp only [Formula.kripkeSatisfies_box] at hsatw ⊢
          exact fun v' hwv' u' hv'u' ↦ hsatw u' (h12 ⟨v', hwv', hv'u'⟩)
        exact hRf.back i₂ v u φ (hΓ.of_box hbox12) hq2 (hRf.back i₁ w v _ hbox12 hq1 hsat12)
      · obtain ⟨v, rfl⟩ := filtrationProj_surjective R V Γ q
        have hbox21 := (hmixΓ φ hbox).2
        have hsat21 : (Formula.box i₂ (Formula.box i₁ φ)).KripkeSatisfies R V w := by
          simp only [Formula.kripkeSatisfies_box] at hsatw ⊢
          exact fun v' hwv' u' hv'u' ↦ hsatw u' (h21 ⟨v', hwv', hv'u'⟩)
        exact hRf.back i₁ v u φ (hΓ.of_box hbox21) hq2 (hRf.back i₂ w v _ hbox21 hq1 hsat21)
    · rw [mixAugmentRelFamily_ne _ hi] at hrel; exact hRf.back i w u φ hbox hrel hsatw

/-- When $i_0 \ne i_1$ and $i_0 \ne i_2$, `mixAugmentRelFamily Rf i₀ i₁ i₂` satisfies the
$\mathrm{mix}$ frame inclusion condition. -/
theorem mixAugmentRelFamily_comp_subset {W' : Type*} (Rf : I → SetRel W' W')
    {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂) :
    (mixAugmentRelFamily Rf i₀ i₁ i₂ i₁).comp (mixAugmentRelFamily Rf i₀ i₁ i₂ i₂) ⊆
        mixAugmentRelFamily Rf i₀ i₁ i₂ i₀ ∧
      (mixAugmentRelFamily Rf i₀ i₁ i₂ i₂).comp (mixAugmentRelFamily Rf i₀ i₁ i₂ i₁) ⊆
        mixAugmentRelFamily Rf i₀ i₁ i₂ i₀ := by
  rw [mixAugmentRelFamily_ne _ hi₀₁.symm, mixAugmentRelFamily_ne _ hi₀₂.symm,
    mixAugmentRelFamily_self]
  exact ⟨fun ⟨_, _⟩ h ↦ mem_mixAugmentRel_iff.mpr (Or.inr (Or.inl h)),
    fun ⟨_, _⟩ h ↦ mem_mixAugmentRel_iff.mpr (Or.inr (Or.inr h))⟩

/-- Every finite formula set $\Gamma_0$ extends to a finite subformula-closed,
$\mathrm{mix}$-closed set $\Gamma \supseteq \Gamma_0$ whenever $i_0 \ne i_1$ and $i_0 \ne i_2$. -/
theorem exists_finite_subformulaClosed_mixClosed {i₀ i₁ i₂ : I}
    (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂) {Γ₀ : Set (Formula I P)} (hΓ₀ : Γ₀.Finite) :
    ∃ Γ : Set (Formula I P),
      Γ₀ ⊆ Γ ∧ Γ.Finite ∧ Formula.IsSubformulaClosed Γ ∧ IsMixClosed i₀ i₁ i₂ Γ := by
  let S : Set (Formula I P) := ⋃ ψ ∈ Γ₀, {χ : Formula I P | χ ∈ ψ.subformulaList}
  have hS_sub : Γ₀ ⊆ S := fun ψ hψ ↦ Set.mem_biUnion hψ ψ.self_mem_subformulaList
  have hS_fin : S.Finite := hΓ₀.biUnion fun ψ _ ↦ Formula.finite_setOf_mem_subformulaList ψ
  have hS_closed : Formula.IsSubformulaClosed S := by
    refine ⟨fun φ h ↦ ?_, fun φ ψ h ↦ ?_, fun j φ h ↦ ?_⟩ <;>
      rcases Set.mem_iUnion₂.mp h with ⟨θ, hθ, hm⟩
    · exact Set.mem_biUnion hθ ((Formula.isSubformulaClosed_setOf_mem_subformulaList θ).of_neg hm)
    · exact ⟨Set.mem_biUnion hθ
        ((Formula.isSubformulaClosed_setOf_mem_subformulaList θ).and_left hm),
        Set.mem_biUnion hθ
          ((Formula.isSubformulaClosed_setOf_mem_subformulaList θ).and_right hm)⟩
    · exact Set.mem_biUnion hθ ((Formula.isSubformulaClosed_setOf_mem_subformulaList θ).of_box hm)
  let B : Set (Formula I P) := {φ : Formula I P | Formula.box i₀ φ ∈ S}
  have hB_sub : B ⊆ S := fun _ hφ ↦ hS_closed.of_box hφ
  have hB_fin : B.Finite := hS_fin.subset hB_sub
  let Γ : Set (Formula I P) := S ∪ (Formula.box i₁ ∘ Formula.box i₂) '' B ∪ (Formula.box i₂) '' B ∪
      (Formula.box i₂ ∘ Formula.box i₁) '' B ∪ (Formula.box i₁) '' B
  refine ⟨Γ, hS_sub.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))),
    (((hS_fin.union (hB_fin.image _)).union (hB_fin.image _)).union
      (hB_fin.image _)).union (hB_fin.image _), ⟨fun φ h ↦ ?_, fun φ ψ h ↦ ?_, fun j φ h ↦ ?_⟩,
    fun φ hbox ↦ ?_⟩
  · rcases h with (((h1 | ⟨_, _, h2⟩) | ⟨_, _, h2⟩) | ⟨_, _, h2⟩) | ⟨_, _, h2⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hS_closed.of_neg h1))))
    all_goals cases h2
  · rcases h with (((h1 | ⟨_, _, h2⟩) | ⟨_, _, h2⟩) | ⟨_, _, h2⟩) | ⟨_, _, h2⟩
    · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (hS_closed.and_left h1)))),
        Or.inl (Or.inl (Or.inl (Or.inl (hS_closed.and_right h1))))⟩
    all_goals cases h2
  · rcases h with (((h1 | ⟨χ, hχ, h2⟩) | ⟨χ, hχ, h2⟩) | ⟨χ, hχ, h2⟩) | ⟨χ, hχ, h2⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hS_closed.of_box h1))))
    · cases h2; exact Or.inl (Or.inl (Or.inr ⟨χ, hχ, rfl⟩))
    · cases h2; exact Or.inl (Or.inl (Or.inl (Or.inl (hB_sub hχ))))
    · cases h2; exact Or.inr ⟨χ, hχ, rfl⟩
    · cases h2; exact Or.inl (Or.inl (Or.inl (Or.inl (hB_sub hχ))))
  · have hboxS : Formula.box i₀ φ ∈ S := by
      rcases hbox with (((h1 | ⟨_, _, h2⟩) | ⟨_, _, h2⟩) | ⟨_, _, h2⟩) | ⟨_, _, h2⟩
      · exact h1
      all_goals cases h2; exact absurd rfl (by first | exact hi₀₁ | exact hi₀₂)
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨φ, hboxS, rfl⟩))), Or.inl (Or.inr ⟨φ, hboxS, rfl⟩)⟩

end Filtrations

section FiniteModelProperty

variable {I : Type u} {P : Type v}

private def mapEquivKripkeFrame {W' : Type*} (F : KripkeFrame.{u, w} I)
    (e : F.World ≃ W') : KripkeFrame.{u, _} I where
  World := W'; nonempty := Nonempty.map e F.nonempty
  rel i := {p : W' × W' | (e.symm p.1, e.symm p.2) ∈ F.rel i}

private lemma logic_mapEquivKripkeFrame {W' : Type*} (F : KripkeFrame.{u, w} I)
    (e : F.World ≃ W') : (mapEquivKripkeFrame F e).logic = (F.logic : Set (Formula I P)) :=
  Set.Subset.antisymm
    (IsKripkeBoundedMorphism.logic_subset_of_surjective (R₁ := (mapEquivKripkeFrame F e).rel)
      ⟨fun _ _ _ h ↦ h, fun _ u w hw ↦ ⟨e w,
        show (e.symm u, e.symm (e w)) ∈ F.rel _ by simpa using hw, e.symm_apply_apply w⟩⟩
      e.symm.surjective) (IsKripkeBoundedMorphism.logic_subset_of_surjective (R₁ := F.rel)
      ⟨fun _ w v hwv ↦ show (e.symm (e w), e.symm (e v)) ∈ F.rel _ by simpa using hwv,
        fun _ w u hu ↦ ⟨e.symm u, by
          change (e.symm (e w), e.symm u) ∈ F.rel _ at hu; simpa using hu,
          e.apply_symm_apply u⟩⟩
      e.surjective)

private lemma mapEquivKripkeFrame_refl {W' : Type*} {F : KripkeFrame.{u, w} I}
    (e : F.World ≃ W') {i : I} (h : ∀ w : F.World, (w, w) ∈ F.rel i) (x : W') :
    (x, x) ∈ (mapEquivKripkeFrame F e).rel i := h (e.symm x)

private lemma mapEquivKripkeFrame_serial {W' : Type*} {F : KripkeFrame.{u, w} I}
    (e : F.World ≃ W') {i : I} (h : ∀ w : F.World, ∃ v : F.World, (w, v) ∈ F.rel i)
    (x : W') : ∃ y : W', (x, y) ∈ (mapEquivKripkeFrame F e).rel i :=
  let ⟨v, hv⟩ := h (e.symm x)
  ⟨e v, show (e.symm x, e.symm (e v)) ∈ F.rel i by simpa using hv⟩

private lemma mapEquivKripkeFrame_mix {W' : Type*} {F : KripkeFrame.{u, w} I}
    (e : F.World ≃ W') {i₀ i₁ i₂ : I}
    (h12 : (F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀)
    (h21 : (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀) :
    ((mapEquivKripkeFrame F e).rel i₁).comp ((mapEquivKripkeFrame F e).rel i₂) ⊆
        (mapEquivKripkeFrame F e).rel i₀ ∧
      ((mapEquivKripkeFrame F e).rel i₂).comp ((mapEquivKripkeFrame F e).rel i₁) ⊆
        (mapEquivKripkeFrame F e).rel i₀ :=
  ⟨fun ⟨_, _⟩ ⟨y, hy1, hy2⟩ ↦ h12 ⟨e.symm y, hy1, hy2⟩,
    fun ⟨_, _⟩ ⟨y, hy1, hy2⟩ ↦ h21 ⟨e.symm y, hy1, hy2⟩⟩

private noncomputable def equivFinWorld (F : KripkeFrame.{u, w} I) (hfin : Finite F.World) :
    F.World ≃ Fin (Nat.card F.World) := by
  classical let _ : Fintype F.World := Fintype.ofFinite F.World
  exact Fintype.equivFinOfCardEq Fintype.card_eq_nat_card

private lemma mem_iff_validOnFiniteFrames_of_countermodel {Λ : Set (Formula I P)}
    (hcounter : ∀ {φ : Formula I P}, φ ∉ Λ →
      ∃ F : KripkeFrame.{u, 0} I, Finite F.World ∧ Λ ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel)
    (φ : Formula I P) :
    φ ∈ Λ ↔ ∀ F : KripkeFrame.{u, w} I, Finite F.World → Λ ⊆ F.logic →
      φ.KripkeValidOnFrame F.rel := by
  refine ⟨fun hφ F _ hF ↦ hF hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨F₀, _, hlog₀, hnot₀⟩ := hcounter hnot
  let Fw : KripkeFrame.{u, w} I := mapEquivKripkeFrame F₀ Equiv.ulift.symm
  have hlogw : Λ ⊆ Fw.logic := by rwa [logic_mapEquivKripkeFrame]
  have hval : φ ∈ (Fw.logic : Set (Formula I P)) :=
    hall Fw (Finite.of_equiv F₀.World Equiv.ulift.symm) hlogw
  rw [logic_mapEquivKripkeFrame] at hval; exact hnot₀ hval

private lemma exists_finite_countermodel_minFiltration {Λ : Set (Formula I P)}
    (hΛ : IsNormalLogic Λ) {φ : Formula I P} (hφ : φ ∉ Λ) :
    ∃ F : KripkeFrame.{u, 0} I, Finite F.World ∧
      (∀ i : I, (∀ Γ : MaxConsistent Λ, (Γ, Γ) ∈ canonicalRel Λ i) →
        ∀ x : F.World, (x, x) ∈ F.rel i) ∧
      (∀ i : I, (∀ Γ : MaxConsistent Λ, ∃ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ i) →
        ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel i) ∧ ¬ φ.KripkeValidOnFrame F.rel := by
  obtain ⟨w₀, hw₀⟩ := lindenbaum (hΛ.consistent_singleton_neg_of_notMem hφ)
  have hnot_sat : ¬ φ.KripkeSatisfies (canonicalRel Λ) (canonicalVal Λ) w₀ := by
    rw [truth_lemma hΛ]; exact (w₀.neg_mem_iff hΛ φ).mp (hw₀ (Set.mem_singleton φ.neg))
  let Γ : Set (Formula I P) := {ψ | ψ ∈ φ.subformulaList}
  have hΓc := Formula.isSubformulaClosed_setOf_mem_subformulaList φ
  let Fq : KripkeFrame.{u, max u v} I :=
    { World := FiltrationQuotient (canonicalRel Λ) (canonicalVal Λ) Γ
      nonempty := ⟨filtrationProj (canonicalRel Λ) (canonicalVal Λ) Γ w₀⟩
      rel := minFiltrationRel (canonicalRel Λ) (canonicalVal Λ) Γ }
  have hfil := isFiltration_minFiltration (R := canonicalRel Λ) (V := canonicalVal Λ) hΓc
  have hnot_q : ¬ φ.KripkeValidOnFrame Fq.rel := fun hval ↦
    hnot_sat ((hfil.satisfies_iff hΓc φ.self_mem_subformulaList w₀).mp (hval _ _))
  let e := equivFinWorld Fq
    (finite_filtrationQuotient _ _ (Formula.finite_setOf_mem_subformulaList φ))
  refine ⟨mapEquivKripkeFrame Fq e, inferInstanceAs (Finite (Fin _)),
    fun i hr ↦ mapEquivKripkeFrame_refl e (hfil.refl hr),
    fun i hs ↦ mapEquivKripkeFrame_serial e (hfil.serial hs), fun hval ↦ hnot_q ?_⟩
  change φ ∈ (Fq.logic : Set (Formula I P))
  rw [← logic_mapEquivKripkeFrame (P := P) Fq e]; exact hval

private lemma exists_finite_countermodel_mixFiltration {Λ : Set (Formula I P)}
    (hΛ : IsNormalLogic Λ) {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁) (hi₀₂ : i₀ ≠ i₂)
    (hmix : (canonicalRel Λ i₁).comp (canonicalRel Λ i₂) ⊆ canonicalRel Λ i₀ ∧
      (canonicalRel Λ i₂).comp (canonicalRel Λ i₁) ⊆ canonicalRel Λ i₀)
    {φ : Formula I P} (hφ : φ ∉ Λ) :
    ∃ F : KripkeFrame.{u, 0} I, Finite F.World ∧
      ((F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ ∧ (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀) ∧
      (∀ i : I, (∀ Γ : MaxConsistent Λ, (Γ, Γ) ∈ canonicalRel Λ i) →
        ∀ x : F.World, (x, x) ∈ F.rel i) ∧
      (∀ i : I, (∀ Γ : MaxConsistent Λ, ∃ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ i) →
        ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel i) ∧ ¬ φ.KripkeValidOnFrame F.rel := by
  obtain ⟨w₀, hw₀⟩ := lindenbaum (hΛ.consistent_singleton_neg_of_notMem hφ)
  have hnot_sat : ¬ φ.KripkeSatisfies (canonicalRel Λ) (canonicalVal Λ) w₀ := by
    rw [truth_lemma hΛ]; exact (w₀.neg_mem_iff hΛ φ).mp (hw₀ (Set.mem_singleton φ.neg))
  obtain ⟨Γ, hφΓ, hΓf, hΓc, hmixΓ⟩ :=
    exists_finite_subformulaClosed_mixClosed hi₀₁ hi₀₂ (Set.finite_singleton φ)
  let Rf := mixAugmentRelFamily (minFiltrationRel (canonicalRel Λ) (canonicalVal Λ) Γ) i₀ i₁ i₂
  let Fq : KripkeFrame.{u, max u v} I :=
    { World := FiltrationQuotient (canonicalRel Λ) (canonicalVal Λ) Γ
      nonempty := ⟨filtrationProj (canonicalRel Λ) (canonicalVal Λ) Γ w₀⟩, rel := Rf }
  have hfil := isFiltration_mixAugmentRelFamily hΓc hmixΓ hmix.1 hmix.2
    (isFiltration_minFiltration (V := canonicalVal Λ) hΓc)
  have hmix_q := mixAugmentRelFamily_comp_subset
    (minFiltrationRel (canonicalRel Λ) (canonicalVal Λ) Γ) hi₀₁ hi₀₂
  have hnot_q : ¬ φ.KripkeValidOnFrame Fq.rel := fun hval ↦
    hnot_sat ((hfil.satisfies_iff hΓc (hφΓ (Set.mem_singleton φ)) w₀).mp (hval _ _))
  let e := equivFinWorld Fq (finite_filtrationQuotient _ _ hΓf)
  refine ⟨mapEquivKripkeFrame Fq e, inferInstanceAs (Finite (Fin _)),
    mapEquivKripkeFrame_mix e hmix_q.1 hmix_q.2,
    fun i hr ↦ mapEquivKripkeFrame_refl e (hfil.refl hr),
    fun i hs ↦ mapEquivKripkeFrame_serial e (hfil.serial hs), fun hval ↦ hnot_q ?_⟩
  change φ ∈ (Fq.logic : Set (Formula I P))
  rw [← logic_mapEquivKripkeFrame (P := P) Fq e]; exact hval

private lemma logicUniT_subset_frameLogic_of_refl {F : KripkeFrame.{0, w} Unit}
    (hrefl : ∀ x : F.World, (x, x) ∈ F.rel ()) : (logicUniT : Set (Formula Unit P)) ⊆ F.logic := by
  rw [logicUniT_def]; refine normalLogicClosure_minimal ?_ F.isNormalLogic_logic
  rintro _ ⟨ψ, rfl⟩; exact Formula.kripkeValidOnFrame_axiomT_of_refl hrefl ψ

private lemma logicUniD_subset_frameLogic_of_serial {F : KripkeFrame.{0, w} Unit}
    (hser : ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel ()) :
    (logicUniD : Set (Formula Unit P)) ⊆ F.logic := by
  rw [logicUniD_def]; refine normalLogicClosure_minimal ?_ F.isNormalLogic_logic
  rintro _ ⟨ψ, rfl⟩; exact Formula.kripkeValidOnFrame_axiomD_of_serial hser ψ

/-- Finite countermodel property for unimodal $\mathbf{T}$. -/
theorem exists_finite_countermodel_logicUniT {φ : Formula Unit P}
    (hφ : φ ∉ (logicUniT : Set (Formula Unit P))) :
    ∃ F : KripkeFrame.{0, 0} Unit, Finite F.World ∧
      (∀ x : F.World, (x, x) ∈ F.rel ()) ∧ (logicUniT : Set (Formula Unit P)) ⊆ F.logic ∧
      ¬ φ.KripkeValidOnFrame F.rel := by
  obtain ⟨F, hfin, hrefl, _, hnot⟩ :=
    exists_finite_countermodel_minFiltration isNormalLogic_logicUniT hφ
  have hr := hrefl () (canonicalRel_refl_of_forall_axiomT isNormalLogic_logicUniT
    fun ψ ↦ subset_normalLogicClosure _ ⟨ψ, rfl⟩)
  exact ⟨F, hfin, hr, logicUniT_subset_frameLogic_of_refl hr, hnot⟩

/-- Finite model property for unimodal $\mathbf{T}$ wrt finite frames validating $\mathbf{T}$. -/
theorem mem_logicUniT_iff_validOnFiniteFrames (φ : Formula Unit P) :
    φ ∈ (logicUniT : Set (Formula Unit P)) ↔
      ∀ F : KripkeFrame.{0, w} Unit, Finite F.World →
        (logicUniT : Set (Formula Unit P)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel :=
  mem_iff_validOnFiniteFrames_of_countermodel (fun h ↦
    let ⟨F, hfin, _, hl, hn⟩ := exists_finite_countermodel_logicUniT h
    ⟨F, hfin, hl, hn⟩) φ

/-- Finite reflexive frame completeness for unimodal $\mathbf{T}$. -/
theorem mem_logicUniT_iff_validOnFiniteReflFrames (φ : Formula Unit P) :
    φ ∈ (logicUniT : Set (Formula Unit P)) ↔
      ∀ F : KripkeFrame.{0, w} Unit, Finite F.World →
        (∀ x : F.World, (x, x) ∈ F.rel ()) → φ.KripkeValidOnFrame F.rel := by
  refine ⟨fun hφ F _ hr ↦ logicUniT_subset_frameLogic_of_refl hr hφ, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨F₀, _, hr₀, _, hn₀⟩ := exists_finite_countermodel_logicUniT hnot
  let Fw : KripkeFrame.{0, w} Unit := mapEquivKripkeFrame F₀ Equiv.ulift.symm
  have hv : φ ∈ (Fw.logic : Set (Formula Unit P)) :=
    hall Fw (Finite.of_equiv F₀.World Equiv.ulift.symm) (mapEquivKripkeFrame_refl _ hr₀)
  rw [logic_mapEquivKripkeFrame] at hv; exact hn₀ hv

/-- Finite countermodel property for unimodal $\mathbf{D}$. -/
theorem exists_finite_countermodel_logicUniD {φ : Formula Unit P}
    (hφ : φ ∉ (logicUniD : Set (Formula Unit P))) :
    ∃ F : KripkeFrame.{0, 0} Unit, Finite F.World ∧
      (∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel ()) ∧
      (logicUniD : Set (Formula Unit P)) ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel := by
  obtain ⟨F, hfin, _, hser, hnot⟩ :=
    exists_finite_countermodel_minFiltration isNormalLogic_logicUniD hφ
  have hs := hser () (canonicalRel_serial_of_forall_axiomD isNormalLogic_logicUniD
    fun ψ ↦ subset_normalLogicClosure _ ⟨ψ, rfl⟩)
  exact ⟨F, hfin, hs, logicUniD_subset_frameLogic_of_serial hs, hnot⟩

/-- Finite model property for unimodal $\mathbf{D}$ wrt finite frames validating $\mathbf{D}$. -/
theorem mem_logicUniD_iff_validOnFiniteFrames (φ : Formula Unit P) :
    φ ∈ (logicUniD : Set (Formula Unit P)) ↔
      ∀ F : KripkeFrame.{0, w} Unit, Finite F.World →
        (logicUniD : Set (Formula Unit P)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel :=
  mem_iff_validOnFiniteFrames_of_countermodel (fun h ↦
    let ⟨F, hfin, _, hl, hn⟩ := exists_finite_countermodel_logicUniD h
    ⟨F, hfin, hl, hn⟩) φ

/-- Finite serial frame completeness for unimodal $\mathbf{D}$. -/
theorem mem_logicUniD_iff_validOnFiniteSerialFrames (φ : Formula Unit P) :
    φ ∈ (logicUniD : Set (Formula Unit P)) ↔
      ∀ F : KripkeFrame.{0, w} Unit, Finite F.World →
        (∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel ()) → φ.KripkeValidOnFrame F.rel := by
  refine ⟨fun hφ F _ hs ↦ logicUniD_subset_frameLogic_of_serial hs hφ, fun hall ↦ ?_⟩
  rw [mem_logicUniD_iff_validOnFiniteFrames.{v, w}]
  exact fun F hfin hl ↦ hall F hfin (logicUniD_subset_kripkeFrameLogic_iff.mp hl)

private lemma logicAdd_mix_subset_iff {i₀ i₁ i₂ : I} (p : P) {F : KripkeFrame.{u, w} I} :
    logicAdd logicK (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic ↔
      (F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ ∧ (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀ :=
  ⟨fun h ↦ (Formula.kripkeValidOnFrame_axiomMix_iff p).mp
      (h (subset_normalLogicClosure _ (Set.mem_insert _ _))),
    fun ⟨h12, h21⟩ ↦ normalLogicClosure_minimal (Set.insert_subset
      (Formula.kripkeValidOnFrame_axiomMix_of_comp_subset h12 h21 (.var p))
      (logicK_subset F.isNormalLogic_logic)) F.isNormalLogic_logic⟩

private lemma logicFusion_add_mix_subset_iff {L : I → Set (Formula Unit P)} {i₀ i₁ i₂ : I} (p : P)
    {F : KripkeFrame.{u, w} I} (hcond : ∀ j, L j ⊆ kripkeFrameLogic (fun _ : Unit ↦ F.rel j)) :
    (F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ → (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀ →
    logicAdd (logicFusion L) (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic := fun h12 h21 ↦
  normalLogicClosure_minimal (Set.insert_subset
    (Formula.kripkeValidOnFrame_axiomMix_of_comp_subset h12 h21 (.var p))
    (normalLogicClosure_minimal (fun _ hχ ↦ by
      rcases Set.mem_iUnion.mp hχ with ⟨j, ψ, hψ, rfl⟩
      exact Formula.kripkeValidOnFrame_mapModality_iff.mpr (hcond j hψ)) F.isNormalLogic_logic))
    F.isNormalLogic_logic

private lemma logicFusion_D_add_mix_subset_iff {i₀ i₁ i₂ : I} (p : P) {F : KripkeFrame.{u, w} I} :
    logicAdd (logicFusion (fun _ : I ↦ (logicUniD : Set (Formula Unit P))))
        (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic ↔
      (∀ j : I, ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel j) ∧
        (F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ ∧ (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀ :=
  ⟨fun h ↦ ⟨fun _ ↦ logicUniD_subset_kripkeFrameLogic_iff.mp fun _ hψ ↦
      Formula.kripkeValidOnFrame_mapModality_iff.mp (h (subset_normalLogicClosure _
        (Set.mem_insert_of_mem _ (mapModality_mem_logicFusion _ hψ)))),
      (Formula.kripkeValidOnFrame_axiomMix_iff p).mp
        (h (subset_normalLogicClosure _ (Set.mem_insert _ _)))⟩,
    fun ⟨hs, h12, h21⟩ ↦ logicFusion_add_mix_subset_iff p
      (fun j ↦ logicUniD_subset_kripkeFrameLogic_iff.mpr (hs j)) h12 h21⟩

private lemma logicFusion_T_add_mix_subset_iff {i₀ i₁ i₂ : I} (p : P) {F : KripkeFrame.{u, w} I} :
    logicAdd (logicFusion (fun _ : I ↦ (logicUniT : Set (Formula Unit P))))
        (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic ↔
      (∀ j : I, ∀ x : F.World, (x, x) ∈ F.rel j) ∧
        (F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ ∧ (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀ :=
  ⟨fun h ↦ ⟨fun _ ↦ (@logicUniT_subset_kripkeFrameLogic_iff P _ ⟨p⟩ _).mp fun _ hψ ↦
      Formula.kripkeValidOnFrame_mapModality_iff.mp (h (subset_normalLogicClosure _
        (Set.mem_insert_of_mem _ (mapModality_mem_logicFusion _ hψ)))),
      (Formula.kripkeValidOnFrame_axiomMix_iff p).mp
        (h (subset_normalLogicClosure _ (Set.mem_insert _ _)))⟩,
    fun ⟨hr, h12, h21⟩ ↦ logicFusion_add_mix_subset_iff p
      (fun j ↦ (@logicUniT_subset_kripkeFrameLogic_iff P _ ⟨p⟩ _).mpr (hr j)) h12 h21⟩

/-- Finite countermodel property for $\mathbf{K}_I + (\mathrm{mix}_{i_0,i_1,i_2})$ ($i_0 \ne i_1,
i_0 \ne i_2$). -/
theorem exists_finite_countermodel_logicK_add_axiomMix {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁)
    (hi₀₂ : i₀ ≠ i₂) (p : P) {φ : Formula I P}
    (hφ : φ ∉ logicAdd logicK (Formula.axiomMix i₀ i₁ i₂ (.var p))) :
    ∃ F : KripkeFrame.{u, 0} I, Finite F.World ∧
      ((F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ ∧ (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀) ∧
      logicAdd logicK (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic ∧
      ¬ φ.KripkeValidOnFrame F.rel := by
  set Λ := logicAdd (logicK : Set (Formula I P)) (Formula.axiomMix i₀ i₁ i₂ (.var p))
  have hΛ : IsNormalLogic Λ := isNormalLogic_logicAdd _ _
  have hmix := canonicalRel_mix_of_axiomMix hΛ (subset_normalLogicClosure _ (Set.mem_insert _ _))
  obtain ⟨F, hfin, hmixF, _, _, hnot⟩ :=
    exists_finite_countermodel_mixFiltration hΛ hi₀₁ hi₀₂ hmix hφ
  exact ⟨F, hfin, hmixF, (logicAdd_mix_subset_iff p).mpr hmixF, hnot⟩

/-- Finite model property for $\mathbf{K}_I + (\mathrm{mix}_{i_0,i_1,i_2})$. -/
theorem mem_logicK_add_axiomMix_iff_validOnFiniteFrames {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁)
    (hi₀₂ : i₀ ≠ i₂) (p : P) (φ : Formula I P) :
    φ ∈ logicAdd logicK (Formula.axiomMix i₀ i₁ i₂ (.var p)) ↔
      ∀ F : KripkeFrame.{u, w} I, Finite F.World →
        logicAdd logicK (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic →
        φ.KripkeValidOnFrame F.rel :=
  mem_iff_validOnFiniteFrames_of_countermodel (fun h ↦ by
    obtain ⟨F, hfin, _, hl, hn⟩ := exists_finite_countermodel_logicK_add_axiomMix hi₀₁ hi₀₂ p h
    exact ⟨F, hfin, hl, hn⟩) φ

/-- Finite countermodel property for $(\bigotimes \mathbf{D}) + (\mathrm{mix}_{i_0,i_1,i_2})$
($i_0 \ne i_1, i_0 \ne i_2$). -/
theorem exists_finite_countermodel_fusion_D_add_axiomMix {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁)
    (hi₀₂ : i₀ ≠ i₂) (p : P) {φ : Formula I P}
    (hφ : φ ∉ logicAdd (logicFusion (fun _ : I ↦ (logicUniD : Set (Formula Unit P))))
      (Formula.axiomMix i₀ i₁ i₂ (.var p))) :
    ∃ F : KripkeFrame.{u, 0} I, Finite F.World ∧
      (∀ j : I, ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel j) ∧
      ((F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ ∧ (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀) ∧
      logicAdd (logicFusion (fun _ : I ↦ (logicUniD : Set (Formula Unit P))))
        (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel := by
  set L : I → Set (Formula Unit P) := fun _ ↦ logicUniD
  set Λ := logicAdd (logicFusion L) (Formula.axiomMix i₀ i₁ i₂ (.var p))
  have hΛ : IsNormalLogic Λ := isNormalLogic_logicAdd _ _
  have hmix := canonicalRel_mix_of_axiomMix hΛ (subset_normalLogicClosure _ (Set.mem_insert _ _))
  have hser_can : ∀ j : I, ∀ Γ : MaxConsistent Λ,
      ∃ Δ : MaxConsistent Λ, (Γ, Δ) ∈ canonicalRel Λ j := fun j Γ ↦
    canonicalRel_serial_of_axiomD_top hΛ (by
      simpa [Formula.mapModality_axiomD, Formula.mapModality_top] using
        (show _ ∈ Λ from subset_normalLogicClosure _ (Set.mem_insert_of_mem _
          (mapModality_mem_logicFusion (j := j) L (subset_normalLogicClosure _ ⟨.top, rfl⟩ :
            Formula.axiomD () (.top : Formula Unit P) ∈ L j))))) Γ
  obtain ⟨F, hfin, hmixF, _, hser, hnot⟩ :=
    exists_finite_countermodel_mixFiltration hΛ hi₀₁ hi₀₂ hmix hφ
  have hs := fun j ↦ hser j (hser_can j)
  exact ⟨F, hfin, hs, hmixF, (logicFusion_D_add_mix_subset_iff p).mpr ⟨hs, hmixF⟩, hnot⟩

/-- Finite model property for $(\bigotimes \mathbf{D}) + (\mathrm{mix}_{i_0,i_1,i_2})$. -/
theorem mem_fusion_D_add_axiomMix_iff_validOnFiniteFrames {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁)
    (hi₀₂ : i₀ ≠ i₂) (p : P) (φ : Formula I P) :
    φ ∈ logicAdd (logicFusion (fun _ : I ↦ (logicUniD : Set (Formula Unit P))))
        (Formula.axiomMix i₀ i₁ i₂ (.var p)) ↔
      ∀ F : KripkeFrame.{u, w} I, Finite F.World →
        logicAdd (logicFusion (fun _ : I ↦ (logicUniD : Set (Formula Unit P))))
          (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel :=
  mem_iff_validOnFiniteFrames_of_countermodel (fun h ↦ by
    obtain ⟨F, hfin, _, _, hl, hn⟩ :=
      exists_finite_countermodel_fusion_D_add_axiomMix hi₀₁ hi₀₂ p h
    exact ⟨F, hfin, hl, hn⟩) φ

/-- Finite countermodel property for $(\bigotimes \mathbf{T}) + (\mathrm{mix}_{i_0,i_1,i_2})$
($i_0 \ne i_1, i_0 \ne i_2$). -/
theorem exists_finite_countermodel_fusion_T_add_axiomMix {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁)
    (hi₀₂ : i₀ ≠ i₂) (p : P) {φ : Formula I P}
    (hφ : φ ∉ logicAdd (logicFusion (fun _ : I ↦ (logicUniT : Set (Formula Unit P))))
      (Formula.axiomMix i₀ i₁ i₂ (.var p))) :
    ∃ F : KripkeFrame.{u, 0} I, Finite F.World ∧
      (∀ j : I, ∀ x : F.World, (x, x) ∈ F.rel j) ∧
      ((F.rel i₁).comp (F.rel i₂) ⊆ F.rel i₀ ∧ (F.rel i₂).comp (F.rel i₁) ⊆ F.rel i₀) ∧
      logicAdd (logicFusion (fun _ : I ↦ (logicUniT : Set (Formula Unit P))))
        (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel := by
  set L : I → Set (Formula Unit P) := fun _ ↦ logicUniT
  set Λ := logicAdd (logicFusion L) (Formula.axiomMix i₀ i₁ i₂ (.var p))
  have hΛ : IsNormalLogic Λ := isNormalLogic_logicAdd _ _
  have hmix := canonicalRel_mix_of_axiomMix hΛ (subset_normalLogicClosure _ (Set.mem_insert _ _))
  have hrefl_can : ∀ j : I, ∀ Γ : MaxConsistent Λ, (Γ, Γ) ∈ canonicalRel Λ j := fun j Γ ↦
    canonicalRel_refl_of_axiomT hΛ (by
      simpa [Formula.mapModality_axiomT, Formula.mapModality_var] using
        (show _ ∈ Λ from subset_normalLogicClosure _ (Set.mem_insert_of_mem _
          (mapModality_mem_logicFusion (j := j) L (subset_normalLogicClosure _ ⟨.var p, rfl⟩ :
            Formula.axiomT () (.var p) ∈ L j))))) Γ
  obtain ⟨F, hfin, hmixF, hrefl, _, hnot⟩ :=
    exists_finite_countermodel_mixFiltration hΛ hi₀₁ hi₀₂ hmix hφ
  have hr := fun j ↦ hrefl j (hrefl_can j)
  exact ⟨F, hfin, hr, hmixF, (logicFusion_T_add_mix_subset_iff p).mpr ⟨hr, hmixF⟩, hnot⟩

/-- Finite model property for $(\bigotimes \mathbf{T}) + (\mathrm{mix}_{i_0,i_1,i_2})$. -/
theorem mem_fusion_T_add_axiomMix_iff_validOnFiniteFrames {i₀ i₁ i₂ : I} (hi₀₁ : i₀ ≠ i₁)
    (hi₀₂ : i₀ ≠ i₂) (p : P) (φ : Formula I P) :
    φ ∈ logicAdd (logicFusion (fun _ : I ↦ (logicUniT : Set (Formula Unit P))))
        (Formula.axiomMix i₀ i₁ i₂ (.var p)) ↔
      ∀ F : KripkeFrame.{u, w} I, Finite F.World →
        logicAdd (logicFusion (fun _ : I ↦ (logicUniT : Set (Formula Unit P))))
          (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel :=
  mem_iff_validOnFiniteFrames_of_countermodel (fun h ↦ by
    obtain ⟨F, hfin, _, _, hl, hn⟩ :=
      exists_finite_countermodel_fusion_T_add_axiomMix hi₀₁ hi₀₂ p h
    exact ⟨F, hfin, hl, hn⟩) φ

/-- Finite countermodel property for trimodal $\mathbf{K}_{\{0,1,2\}} + (\mathrm{mix})$. -/
theorem exists_finite_countermodel_trimodalK_mix (p : P) {φ : Formula (Fin 3) P}
    (hφ : φ ∉ logicAdd logicK (Formula.axiomMix (0 : Fin 3) 1 2 (.var p))) :
    ∃ F : KripkeFrame.{0, 0} (Fin 3), Finite F.World ∧
      ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) ∧
      logicAdd logicK (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ⊆ F.logic ∧
      ¬ φ.KripkeValidOnFrame F.rel :=
  exists_finite_countermodel_logicK_add_axiomMix (by decide) (by decide) p hφ

/-- Finite model property for trimodal $\mathbf{K}_{\{0,1,2\}} + (\mathrm{mix})$. -/
theorem mem_trimodalK_mix_iff_validOnFiniteFrames (p : P) (φ : Formula (Fin 3) P) :
    φ ∈ logicAdd logicK (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        logicAdd logicK (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ⊆ F.logic →
        φ.KripkeValidOnFrame F.rel :=
  mem_logicK_add_axiomMix_iff_validOnFiniteFrames (by decide) (by decide) p φ

/-- Finite $\mathrm{mix}$-frame completeness for $\mathbf{K}_{\{0,1,2\}} + (\mathrm{mix})$. -/
theorem mem_trimodalK_mix_iff_validOnFiniteMixFrames (p : P) (φ : Formula (Fin 3) P) :
    φ ∈ logicAdd logicK (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) →
        φ.KripkeValidOnFrame F.rel := by
  rw [mem_trimodalK_mix_iff_validOnFiniteFrames.{v, w}]
  exact ⟨fun h F hfin hm ↦ h F hfin ((logicAdd_mix_subset_iff p).mpr hm),
    fun h F hfin hl ↦ h F hfin ((logicAdd_mix_subset_iff p).mp hl)⟩

/-- Finite countermodel property for $(\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}) +
(\mathrm{mix})$. -/
theorem exists_finite_countermodel_trimodalD_mix (p : P) {φ : Formula (Fin 3) P}
    (hφ : φ ∉ logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
      (Formula.axiomMix (0 : Fin 3) 1 2 (.var p))) :
    ∃ F : KripkeFrame.{0, 0} (Fin 3), Finite F.World ∧
      (∀ j : Fin 3, ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel j) ∧
      ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) ∧
      logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
        (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel :=
  exists_finite_countermodel_fusion_D_add_axiomMix (by decide) (by decide) p hφ

/-- Finite model property for $(\mathbf{D} \otimes \mathbf{D} \otimes \mathbf{D}) +
(\mathrm{mix})$. -/
theorem mem_trimodalD_mix_iff_validOnFiniteFrames (p : P) (φ : Formula (Fin 3) P) :
    φ ∈ logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
        (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
          (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel :=
  mem_fusion_D_add_axiomMix_iff_validOnFiniteFrames (by decide) (by decide) p φ

/-- Finite serial $\mathrm{mix}$-frame completeness for $(\mathbf{D} \otimes \mathbf{D} \otimes
\mathbf{D}) + (\mathrm{mix})$. -/
theorem mem_trimodalD_mix_iff_validOnFiniteSerialMixFrames (p : P) (φ : Formula (Fin 3) P) :
    φ ∈ logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniD : Set (Formula Unit P))))
        (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        (∀ j : Fin 3, ∀ x : F.World, ∃ y : F.World, (x, y) ∈ F.rel j) →
        ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) →
        φ.KripkeValidOnFrame F.rel := by
  rw [mem_trimodalD_mix_iff_validOnFiniteFrames.{v, w}]
  exact ⟨fun h F hfin hs hm ↦ h F hfin ((logicFusion_D_add_mix_subset_iff p).mpr ⟨hs, hm⟩),
    fun h F hfin hl ↦ let hc := (logicFusion_D_add_mix_subset_iff p).mp hl; h F hfin hc.1 hc.2⟩

/-- Finite countermodel property for $(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) +
(\mathrm{mix})$. -/
theorem exists_finite_countermodel_trimodalT_mix (p : P) {φ : Formula (Fin 3) P}
    (hφ : φ ∉ logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
      (Formula.axiomMix (0 : Fin 3) 1 2 (.var p))) :
    ∃ F : KripkeFrame.{0, 0} (Fin 3), Finite F.World ∧
      (∀ j : Fin 3, ∀ x : F.World, (x, x) ∈ F.rel j) ∧
      ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) ∧
      logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
        (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ⊆ F.logic ∧ ¬ φ.KripkeValidOnFrame F.rel :=
  exists_finite_countermodel_fusion_T_add_axiomMix (by decide) (by decide) p hφ

/-- Finite model property for $(\mathbf{T} \otimes \mathbf{T} \otimes \mathbf{T}) +
(\mathrm{mix})$. -/
theorem mem_trimodalT_mix_iff_validOnFiniteFrames (p : P) (φ : Formula (Fin 3) P) :
    φ ∈ logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
        (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
          (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ⊆ F.logic → φ.KripkeValidOnFrame F.rel :=
  mem_fusion_T_add_axiomMix_iff_validOnFiniteFrames (by decide) (by decide) p φ

/-- Finite reflexive $\mathrm{mix}$-frame completeness for $(\mathbf{T} \otimes \mathbf{T}
\otimes \mathbf{T}) + (\mathrm{mix})$. -/
theorem mem_trimodalT_mix_iff_validOnFiniteReflMixFrames (p : P) (φ : Formula (Fin 3) P) :
    φ ∈ logicAdd (logicFusion (fun _ : Fin 3 ↦ (logicUniT : Set (Formula Unit P))))
        (Formula.axiomMix (0 : Fin 3) 1 2 (.var p)) ↔
      ∀ F : KripkeFrame.{0, w} (Fin 3), Finite F.World →
        (∀ j : Fin 3, ∀ x : F.World, (x, x) ∈ F.rel j) →
        ((F.rel 1).comp (F.rel 2) ⊆ F.rel 0 ∧ (F.rel 2).comp (F.rel 1) ⊆ F.rel 0) →
        φ.KripkeValidOnFrame F.rel := by
  rw [mem_trimodalT_mix_iff_validOnFiniteFrames.{v, w}]
  exact ⟨fun h F hfin hr hm ↦ h F hfin ((logicFusion_T_add_mix_subset_iff p).mpr ⟨hr, hm⟩),
    fun h F hfin hl ↦ let hc := (logicFusion_T_add_mix_subset_iff p).mp hl; h F hfin hc.1 hc.2⟩

end FiniteModelProperty

section NonVacuity

private lemma consistent_of_kripkeSatisfies {I : Type u} {P : Type v} {W : Type w}
    {Λ : Set (Formula I P)} {R : I → SetRel W W} {V : P → Set W} (w : W)
    (hΛ : Λ ⊆ kripkeFrameLogic R) {Γ : Set (Formula I P)}
    (hΓ : ∀ φ ∈ Γ, φ.KripkeSatisfies R V w) : Consistent Λ Γ := by
  intro ⟨l, hl, hneg⟩
  have hval : (Formula.conjList l).neg.KripkeSatisfies R V w := hΛ hneg V w
  rw [Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_conjList] at hval
  exact hval fun φ hφ ↦ hΓ φ (hl φ hφ)

/-- Non-vacuity witness for canonical Kripke frames: the canonical frame of unimodal $\mathbf{D}$
over $\mathbb{N}$ has a nontrivial world carrier. -/
theorem exists_nontrivial_maxConsistent_canonicalFrame :
    ∃ (hcon : Consistent (logicUniD : Set (Formula Unit ℕ)) ∅),
      Nontrivial (canonicalKripkeFrame (logicUniD : Set (Formula Unit ℕ)) hcon).World := by
  let R : Unit → SetRel Unit Unit := fun _ ↦ Set.univ
  have hsound : (logicUniD : Set (Formula Unit ℕ)) ⊆ kripkeFrameLogic R :=
    logicUniD_subset_kripkeFrameLogic_iff.mpr fun _ ↦ ⟨(), Set.mem_univ _⟩
  have hcon0 : Consistent (logicUniD : Set (Formula Unit ℕ)) ∅ :=
    consistent_of_kripkeSatisfies (V := fun _ ↦ Set.univ) () hsound fun _ hm ↦ nomatch hm
  obtain ⟨Γ₁, h1⟩ := lindenbaum (consistent_of_kripkeSatisfies (V := fun _ ↦ Set.univ) () hsound
    fun φ hφ ↦ by
      rw [Set.mem_singleton_iff.mp hφ, Formula.kripkeSatisfies_var]; exact Set.mem_univ () :
    Consistent (logicUniD : Set (Formula Unit ℕ)) {Formula.var 0})
  obtain ⟨Γ₂, h2⟩ := lindenbaum (consistent_of_kripkeSatisfies (V := fun _ ↦ ∅) () hsound
    fun φ hφ ↦ by rw [Set.mem_singleton_iff.mp hφ, Formula.kripkeSatisfies_neg,
      Formula.kripkeSatisfies_var]; exact Set.notMem_empty () :
    Consistent (logicUniD : Set (Formula Unit ℕ)) {(Formula.var 0).neg})
  refine ⟨hcon0, ⟨⟨Γ₁, Γ₂, fun heq ↦ ?_⟩⟩⟩
  have hmem2 : (Formula.var 0).neg ∈ Γ₂.val := h2 (Set.mem_singleton _)
  rw [← heq] at hmem2
  exact (Γ₁.neg_mem_iff isNormalLogic_logicUniD (.var 0)).mp hmem2 (h1 (Set.mem_singleton _))

/-- Negative benchmark witness for `Consistent`: $\{p_0, \neg p_0\}$ is inconsistent in
`logicUniK`. -/
theorem exists_inconsistent_set :
    ¬ Consistent (logicUniK : Set (Formula Unit ℕ)) {Formula.var 0, (Formula.var 0).neg} := fun h ↦
  h ⟨[Formula.var 0, (Formula.var 0).neg], fun φ hφ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl <;> simp,
    isNormalLogic_logicUniK.taut _ fun v ↦ by
      simp only [Formula.conjList_cons, Formula.conjList_nil, Formula.propEval_neg,
        Formula.propEval_and, Formula.propEval_top]
      exact fun ⟨h1, h2, _⟩ ↦ h2 h1⟩

/-- Non-vacuity witness for multimodal filtrations on the shift frame over $\mathbb{Z}$. -/
theorem exists_nontrivial_multimodal_isFiltration :
    ∃ (W : Type) (R : Unit → SetRel W W) (V : ℕ → Set W) (Γ : Set (Formula Unit ℕ))
      (Rf : Unit → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ))
      (Vf : ℕ → Set (FiltrationQuotient R V Γ)),
      Nontrivial (FiltrationQuotient R V Γ) ∧ IsFiltration R V Γ Rf Vf := by
  let R : Unit → SetRel ℤ ℤ := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1}
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | z % 2 = 0}
  let Γ : Set (Formula Unit ℕ) := {ψ | ψ ∈ (Formula.box () (.var 0)).subformulaList}
  refine ⟨ℤ, R, V, Γ, minFiltrationRel R V Γ, filtrationVal R V Γ, ⟨⟨filtrationProj R V Γ 0,
    filtrationProj R V Γ 1, fun heq ↦ ?_⟩⟩,
    isFiltration_minFiltration (Formula.isSubformulaClosed_setOf_mem_subformulaList _)⟩
  have h01 := (filtrationProj_eq_iff.mp heq) (.var 0) (by simp [Γ])
  simp only [Formula.kripkeSatisfies_var, V, Set.mem_ofPred_eq] at h01; omega

/-- Negative benchmark witness for `IsFiltration`: the empty relation on the filtration quotient
of $\mathbb{Z}$ fails the forth condition. -/
theorem exists_nontrivial_not_isFiltration :
    ∃ (W : Type) (R : Unit → SetRel W W) (V : ℕ → Set W) (Γ : Set (Formula Unit ℕ))
      (Rf : Unit → SetRel (FiltrationQuotient R V Γ) (FiltrationQuotient R V Γ))
      (Vf : ℕ → Set (FiltrationQuotient R V Γ)),
      Nontrivial (FiltrationQuotient R V Γ) ∧ ¬ IsFiltration R V Γ Rf Vf := by
  let R : Unit → SetRel ℤ ℤ := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1}
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | z % 2 = 0}
  let Γ : Set (Formula Unit ℕ) := {Formula.var 0}
  refine ⟨ℤ, R, V, Γ, (fun _ ↦ ∅), filtrationVal R V Γ, ⟨⟨filtrationProj R V Γ 0,
    filtrationProj R V Γ 1, fun heq ↦ ?_⟩⟩, fun hfil ↦ hfil.forth () 0 1 rfl⟩
  have h01 := (filtrationProj_eq_iff.mp heq) (.var 0) rfl
  simp only [Formula.kripkeSatisfies_var, V, Set.mem_ofPred_eq] at h01; omega

/-- Negative benchmark witness showing that `minFiltrationRel` alone need not preserve the
$\mathrm{mix}$ frame condition $(R_1 \circ R_2) \cup (R_2 \circ R_1) \subseteq R_0$. -/
theorem exists_nontrivial_minFiltration_not_mix :
    ∃ (W : Type) (R : Fin 3 → SetRel W W) (V : ℕ → Set W) (Γ : Set (Formula (Fin 3) ℕ)),
      Formula.IsSubformulaClosed Γ ∧ ((R 1).comp (R 2) ⊆ R 0 ∧ (R 2).comp (R 1) ⊆ R 0) ∧
      Nontrivial (FiltrationQuotient R V Γ) ∧ ¬ ((minFiltrationRel R V Γ 1).comp
        (minFiltrationRel R V Γ 2) ⊆ minFiltrationRel R V Γ 0) := by
  let R : Fin 3 → SetRel (Fin 4) (Fin 4)
    | 0 => ∅ | 1 => {(0, 1)} | 2 => {(2, 3)}
  let V : ℕ → Set (Fin 4) := fun _ ↦ {0}
  let Γ : Set (Formula (Fin 3) ℕ) := {Formula.var 0}
  have hΓc : Formula.IsSubformulaClosed Γ := by
    refine ⟨fun φ h ↦ ?_, fun φ ψ h ↦ ?_, fun i φ h ↦ ?_⟩ <;> cases Set.mem_singleton_iff.mp h
  have hmix : (R 1).comp (R 2) ⊆ R 0 ∧ (R 2).comp (R 1) ⊆ R 0 := by
    refine ⟨fun ⟨_, _⟩ ⟨v, hv1, hv2⟩ ↦ ?_, fun ⟨_, _⟩ ⟨v, hv2, hv1⟩ ↦ ?_⟩
    · rcases Prod.mk.inj (Set.mem_singleton_iff.mp hv1) with ⟨_, rfl⟩
      exact absurd (Prod.mk.inj (Set.mem_singleton_iff.mp hv2)).1 (by decide)
    · rcases Prod.mk.inj (Set.mem_singleton_iff.mp hv2) with ⟨_, rfl⟩
      exact absurd (Prod.mk.inj (Set.mem_singleton_iff.mp hv1)).1 (by decide)
  refine ⟨Fin 4, R, V, Γ, hΓc, hmix, ⟨⟨filtrationProj R V Γ 0, filtrationProj R V Γ 1,
    fun heq ↦ ?_⟩⟩, fun hsub ↦ ?_⟩
  · have h01 := (filtrationProj_eq_iff.mp heq) (.var 0) rfl
    simp only [Formula.kripkeSatisfies_var, V, Set.mem_singleton_iff] at h01
    exact absurd (h01.mp trivial) (by decide)
  · have h12eq : filtrationProj R V Γ 1 = filtrationProj R V Γ 2 := by
      rw [filtrationProj_eq_iff]; intro φ hφ; rw [Set.mem_singleton_iff.mp hφ]
      simp only [Formula.kripkeSatisfies_var, V, Set.mem_singleton_iff]; decide
    have hcomp : (filtrationProj R V Γ 0, filtrationProj R V Γ 3) ∈
        (minFiltrationRel R V Γ 1).comp (minFiltrationRel R V Γ 2) :=
      ⟨filtrationProj R V Γ 1, ⟨0, 1, rfl, rfl, rfl⟩, ⟨2, 3, rfl, h12eq.symm, rfl⟩⟩
    rcases hsub hcomp with ⟨w, v, hwv, _⟩
    exact Set.notMem_empty (w, v) hwv

end NonVacuity

end MultiModal
