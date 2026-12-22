module

public import PaperLib.Probability.Combinatorics.RandomPermutation.OrderStatisticSort
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Tie-Broken Selection, Discrete Measurability, and Online Bipartite Matching

Deterministic tie-broken selection (`PaperLib.Optimization.Online.chooseBest`), discrete-state
measurability (`PaperLib.Optimization.Online.IsDiscreteMeasurable`), `SimpleGraph` bipartite
matching bridges, and adversarial expected competitive-ratio interfaces
(`PaperLib.Optimization.Online.obmCompetitiveRatio`) under standard Lean axioms.

## References

* Vijay V. Vazirani, *Towards a Practical, Budget-Oblivious Algorithm for the Adwords Problem
  under Small Bids*, arXiv:2107.10777 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Optimization.Online

open MeasureTheory ProbabilityTheory Set Finset

section TieAndChooseBest

/-- Canonical numeric tie-breaking index `(Fintype.equivFin A a).val` on a finite type `A`. -/
def canonicalTie (A : Type*) [Fintype A] (a : A) : ℕ := (Fintype.equivFin A a).val

/-- Definitional unfolding of `PaperLib.Optimization.Online.canonicalTie`. -/
theorem canonicalTie_def (A : Type*) [Fintype A] (a : A) :
    canonicalTie A a = (Fintype.equivFin A a).val := by rfl

/-- The canonical tie-breaking index `canonicalTie A` is injective. -/
theorem injective_canonicalTie (A : Type*) [Fintype A] : Function.Injective (canonicalTie A) :=
  fun _ _ h ↦ (Fintype.equivFin A).injective (Fin.ext h)

variable {A : Type*} [Fintype A]

/-- Selects the candidate in `avail` maximizing `score`, breaking ties by minimal `tie` then
`canonicalTie A`, or returns `none` when `avail` is empty. -/
def chooseBest (tie : A → ℕ) (avail : Set A) (score : A → ℝ) : Option A :=
  let P : A → Prop := fun j ↦ j ∈ avail ∧ ∀ k ∈ avail, score k ≤ score j ∧
    (score k = score j → tie j ≤ tie k ∧ (tie k = tie j → canonicalTie A j ≤ canonicalTie A k))
  @dite (Option A) (∃ j : A, P j) (Classical.propDecidable _)
    (fun h ↦ some (Classical.choose h)) (fun _ ↦ none)

/-- Definitional unfolding of `PaperLib.Optimization.Online.chooseBest`. -/
theorem chooseBest_def (tie : A → ℕ) (avail : Set A) (score : A → ℝ) :
    chooseBest tie avail score =
      let P : A → Prop := fun j ↦ j ∈ avail ∧ ∀ k ∈ avail, score k ≤ score j ∧
        (score k = score j → tie j ≤ tie k ∧ (tie k = tie j → canonicalTie A j ≤ canonicalTie A k))
      @dite (Option A) (∃ j : A, P j) (Classical.propDecidable _)
        (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := by rfl

private def isBestCandidate (tie : A → ℕ) (avail : Set A) (score : A → ℝ) (j : A) : Prop :=
  j ∈ avail ∧ ∀ k ∈ avail, score k ≤ score j ∧
    (score k = score j → tie j ≤ tie k ∧ (tie k = tie j → canonicalTie A j ≤ canonicalTie A k))

private lemma eq_of_isBestCandidate {tie : A → ℕ} {avail : Set A} {score : A → ℝ} {j₁ j₂ : A}
    (h₁ : isBestCandidate tie avail score j₁) (h₂ : isBestCandidate tie avail score j₂) :
    j₁ = j₂ := by
  have hs : score j₁ = score j₂ := le_antisymm (h₂.2 j₁ h₁.1).1 (h₁.2 j₂ h₂.1).1
  have ht : tie j₁ = tie j₂ := le_antisymm ((h₁.2 j₂ h₂.1).2 hs.symm).1 ((h₂.2 j₁ h₁.1).2 hs).1
  exact injective_canonicalTie A
    (le_antisymm (((h₁.2 j₂ h₂.1).2 hs.symm).2 ht.symm) (((h₂.2 j₁ h₁.1).2 hs).2 ht))

private lemma exists_isBestCandidate_of_nonempty (tie : A → ℕ) {avail : Set A} (score : A → ℝ)
    (hne : ∃ a : A, a ∈ avail) : ∃ j : A, isBestCandidate tie avail score j := by
  classical
  let S : Finset A := Finset.univ.filter (· ∈ avail)
  have hS : S.Nonempty := let ⟨a, ha⟩ := hne; ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let S₁ : Finset A := S.filter fun a ↦ score a = S.sup' hS score
  have hS₁ : S₁.Nonempty :=
    let ⟨a, ha, he⟩ := S.exists_mem_eq_sup' hS score; ⟨a, Finset.mem_filter.mpr ⟨ha, he.symm⟩⟩
  let S₂ : Finset A := S₁.filter fun a ↦ tie a = S₁.inf' hS₁ tie
  have hS₂ : S₂.Nonempty :=
    let ⟨a, ha, he⟩ := S₁.exists_mem_eq_inf' hS₁ tie; ⟨a, Finset.mem_filter.mpr ⟨ha, he.symm⟩⟩
  obtain ⟨j, hjS₂, hjCan⟩ := S₂.exists_mem_eq_inf' hS₂ (canonicalTie A)
  obtain ⟨hjS₁, hjTie⟩ := Finset.mem_filter.mp hjS₂; obtain ⟨hjS, hjScore⟩ :=
    Finset.mem_filter.mp hjS₁
  refine ⟨j, (Finset.mem_filter.mp hjS).2, fun k hkAvail ↦ ?_⟩
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkAvail⟩
  have hkS₁ : score k = score j → k ∈ S₁ :=
    fun h ↦ Finset.mem_filter.mpr ⟨hkS, h.trans hjScore⟩
  exact ⟨hjScore.symm ▸ S.le_sup' score hkS, fun h ↦ ⟨hjTie ▸ S₁.inf'_le tie (hkS₁ h),
    fun ht ↦ hjCan.symm ▸ S₂.inf'_le (canonicalTie A)
      (Finset.mem_filter.mpr ⟨hkS₁ h, ht.trans hjTie⟩)⟩⟩

private lemma chooseBest_eq_some_iff_isBestCandidate {tie : A → ℕ} {avail : Set A}
    {score : A → ℝ} {j : A} :
    chooseBest tie avail score = some j ↔ isBestCandidate tie avail score j := by
  rw [chooseBest_def]
  change (@dite (Option A) (∃ j' : A, isBestCandidate tie avail score j')
    (Classical.propDecidable _) (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) = some j) ↔ _
  split_ifs with hex
  · exact ⟨fun h ↦ Option.some.inj h ▸ Classical.choose_spec hex,
      fun hj ↦ congrArg some (eq_of_isBestCandidate (Classical.choose_spec hex) hj)⟩
  · exact ⟨False.elim, fun hj ↦ hex ⟨j, hj⟩⟩

/-- `chooseBest tie avail score` returns `none` iff no candidate belongs to `avail`. -/
theorem chooseBest_eq_none_iff {tie : A → ℕ} {avail : Set A} {score : A → ℝ} :
    chooseBest tie avail score = none ↔ ∀ a : A, a ∉ avail := by
  rw [Option.eq_none_iff_forall_ne_some]; simp only [ne_eq, chooseBest_eq_some_iff_isBestCandidate]
  exact ⟨fun hall a ha ↦ let ⟨j, hj⟩ := exists_isBestCandidate_of_nonempty tie score ⟨a, ha⟩
    hall j hj, fun hempty j hj ↦ hempty j hj.1⟩

/-- Selecting from the empty available set returns `none`. -/
@[simp, grind =]
theorem chooseBest_empty (tie : A → ℕ) (score : A → ℝ) :
    chooseBest tie (∅ : Set A) score = none := chooseBest_eq_none_iff.mpr fun _ h ↦ h

/-- `(chooseBest tie avail score).isSome` holds iff `avail` is nonempty. -/
theorem isSome_chooseBest_iff {tie : A → ℕ} {avail : Set A} {score : A → ℝ} :
    (chooseBest tie avail score).isSome ↔ ∃ a : A, a ∈ avail := by
  rw [Option.isSome_iff_ne_none, ne_eq, chooseBest_eq_none_iff]; push Not; rfl

/-- Characterization of `chooseBest tie avail score = some j` under an injective `tie`. -/
theorem chooseBest_eq_some_iff {tie : A → ℕ} (htie : Function.Injective tie) {avail : Set A}
    {score : A → ℝ} {j : A} :
    chooseBest tie avail score = some j ↔
      j ∈ avail ∧ ∀ k ∈ avail, score k < score j ∨ (score k = score j ∧ tie j ≤ tie k) := by
  rw [chooseBest_eq_some_iff_isBestCandidate]
  refine ⟨fun ⟨hj, hall⟩ ↦ ⟨hj, fun k hk ↦ ?_⟩, fun ⟨hj, hall⟩ ↦ ⟨hj, fun k hk ↦ ?_⟩⟩
  · obtain ⟨hle, heq⟩ := hall k hk; exact (lt_or_eq_of_le hle).imp id fun hEq ↦ ⟨hEq, (heq hEq).1⟩
  · rcases hall k hk with hlt | ⟨hEq, htieLe⟩
    · exact ⟨hlt.le, fun hEq ↦ absurd hEq hlt.ne⟩
    · exact ⟨hEq.le, fun _ ↦ ⟨htieLe, fun htieEq ↦ by rw [htie htieEq]⟩⟩

/-- Any candidate returned by `chooseBest` belongs to `avail`. -/
theorem mem_of_chooseBest_eq_some {tie : A → ℕ} {avail : Set A} {score : A → ℝ} {j : A}
    (h : chooseBest tie avail score = some j) : j ∈ avail :=
  (chooseBest_eq_some_iff_isBestCandidate.mp h).1

/-- Any candidate returned by `chooseBest` achieves at least the score of every `k ∈ avail`. -/
theorem score_le_of_chooseBest_eq_some {tie : A → ℕ} {avail : Set A} {score : A → ℝ} {j k : A}
    (h : chooseBest tie avail score = some j) (hk : k ∈ avail) : score k ≤ score j :=
  ((chooseBest_eq_some_iff_isBestCandidate.mp h).2 k hk).1

/-- If `j ∈ avail` strictly beats every `k ∈ avail` with `k ≠ j`, `chooseBest` returns `some j`. -/
theorem chooseBest_eq_some_of_forall_lt (tie : A → ℕ) {avail : Set A} {score : A → ℝ} {j : A}
    (hj : j ∈ avail) (hlt : ∀ k ∈ avail, k ≠ j → score k < score j) :
    chooseBest tie avail score = some j := by
  rw [chooseBest_eq_some_iff_isBestCandidate]
  refine ⟨hj, fun k hk ↦ ?_⟩
  by_cases hkj : k = j
  · subst hkj; exact ⟨le_rfl, fun _ ↦ ⟨le_rfl, fun _ ↦ le_rfl⟩⟩
  · exact ⟨(hlt k hk hkj).le, fun heq ↦ absurd heq (hlt k hk hkj).ne⟩

/-- `chooseBest` depends only on membership in `avail` and the values of `score` on `avail`. -/
theorem chooseBest_congr (tie : A → ℕ) {avail₁ avail₂ : Set A} {score₁ score₂ : A → ℝ}
    (havail : ∀ a : A, a ∈ avail₁ ↔ a ∈ avail₂) (hscore : ∀ a ∈ avail₁, score₁ a = score₂ a) :
    chooseBest tie avail₁ score₁ = chooseBest tie avail₂ score₂ := by
  have hequiv : ∀ j : A,
      isBestCandidate tie avail₁ score₁ j ↔ isBestCandidate tie avail₂ score₂ j := fun j ↦ by
    refine ⟨fun ⟨hj, hall⟩ ↦ ⟨(havail j).mp hj, fun k hk₂ ↦ ?_⟩,
      fun ⟨hj, hall⟩ ↦ ⟨(havail j).mpr hj, fun k hk₁ ↦ ?_⟩⟩
    · have hk₁ := (havail k).mpr hk₂; rw [← hscore k hk₁, ← hscore j hj]; exact hall k hk₁
    · have hj₁ := (havail j).mpr hj; rw [hscore k hk₁,
      hscore j hj₁]; exact hall k ((havail k).mp hk₁)
  rcases hopt : chooseBest tie avail₂ score₂ with _ | j
  · rw [chooseBest_eq_none_iff] at hopt ⊢; exact fun a ha ↦ hopt a ((havail a).mp ha)
  · rw [chooseBest_eq_some_iff_isBestCandidate] at hopt ⊢; exact (hequiv j).mpr hopt

/-- Subset stability of `chooseBest` under an injective tie-breaker `tie`. -/
theorem chooseBest_subset_eq_some {tie : A → ℕ} (htie : Function.Injective tie)
    {avail₁ avail₂ : Set A} {score : A → ℝ} {j : A}
    (hsub : avail₁ ⊆ avail₂) (hbest : chooseBest tie avail₂ score = some j) (hj : j ∈ avail₁) :
    chooseBest tie avail₁ score = some j := by
  rw [chooseBest_eq_some_iff htie] at hbest ⊢; exact ⟨hj, fun k hk ↦ hbest.2 k (hsub hk)⟩

end TieAndChooseBest

section DiscreteMeasurable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A map `g : Ω → α` is discrete-measurable if every fiber `{ω | g ω = a}` is measurable. -/
def IsDiscreteMeasurable {α : Type*} (g : Ω → α) : Prop :=
  ∀ a : α, MeasurableSet {ω | g ω = a}

/-- Equivalence unfolding `PaperLib.Optimization.Online.IsDiscreteMeasurable`. -/
@[grind =]
theorem isDiscreteMeasurable_iff {α : Type*} {g : Ω → α} :
    IsDiscreteMeasurable g ↔ ∀ a : α, MeasurableSet {ω | g ω = a} := by rfl

/-- Any constant map is discrete-measurable. -/
theorem IsDiscreteMeasurable.const {α : Type*} (c : α) :
    IsDiscreteMeasurable (fun _ : Ω ↦ c) := fun a ↦ by by_cases h : c = a <;> simp [h]

/-- Post-composing a discrete-measurable map into a finite type `α` preserves measurability. -/
theorem IsDiscreteMeasurable.comp {α β : Type*} [Finite α] (f : α → β) {g : Ω → α}
    (hg : IsDiscreteMeasurable g) : IsDiscreteMeasurable (f ∘ g) := fun b ↦ by
  rw [show {ω : Ω | (f ∘ g) ω = b} = ⋃ a : {a : α // f a = b}, {ω : Ω | g ω = a.val} by
    ext ω; simp only [Function.comp_apply, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun h ↦ ⟨g ω, h, rfl⟩, fun ⟨_, hfa, hga⟩ ↦ hga ▸ hfa⟩]
  exact MeasurableSet.iUnion fun a ↦ hg a.val

/-- Pairing two discrete-measurable maps into a product produces a discrete-measurable map. -/
theorem IsDiscreteMeasurable.prodMk {α β : Type*} {g₁ : Ω → α} {g₂ : Ω → β}
    (hg₁ : IsDiscreteMeasurable g₁) (hg₂ : IsDiscreteMeasurable g₂) :
    IsDiscreteMeasurable (fun ω ↦ (g₁ ω, g₂ ω)) := fun ⟨a, b⟩ ↦ by
  rw [show {ω : Ω | (g₁ ω, g₂ ω) = (a, b)} = {ω : Ω | g₁ ω = a} ∩ {ω : Ω | g₂ ω = b} by
    ext ω; simp [Prod.mk.injEq]]
  exact (hg₁ a).inter (hg₂ b)

/-- Dependent composition of discrete-measurable transitions on a finite type `α`. -/
theorem IsDiscreteMeasurable.bind {α β : Type*} [Finite α] {g : Ω → α} {H : α → Ω → β}
    (hg : IsDiscreteMeasurable g) (hH : ∀ a : α, IsDiscreteMeasurable (H a)) :
    IsDiscreteMeasurable (fun ω ↦ H (g ω) ω) := fun b ↦ by
  rw [show {ω : Ω | H (g ω) ω = b} = ⋃ a : α, ({ω : Ω | g ω = a} ∩ {ω : Ω | H a ω = b}) by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨g ω, rfl, h⟩, fun ⟨a, hga, hHa⟩ ↦ hga.symm ▸ hHa⟩]
  exact MeasurableSet.iUnion fun a ↦ (hg a).inter (hH a b)

/-- Iterating discrete-measurable transitions across `Fin n` via `Fin.foldl`. -/
theorem IsDiscreteMeasurable.finFoldl {α : Type*} [Finite α] (n : ℕ)
    (step : Ω → Fin n → α → α) (s₀ : α)
    (hstep : ∀ (t : Fin n) (s : α), IsDiscreteMeasurable (fun ω ↦ step ω t s)) :
    IsDiscreteMeasurable (fun ω ↦ Fin.foldl n (fun s t ↦ step ω t s) s₀) := by
  induction n with
  | zero => simp only [Fin.foldl_zero]; exact IsDiscreteMeasurable.const s₀
  | succ m ih =>
      rw [show (fun ω ↦ Fin.foldl (m + 1) (fun s t ↦ step ω t s) s₀) =
          fun ω ↦ step ω (Fin.last m) (Fin.foldl m (fun s t ↦ step ω t.castSucc s) s₀) from
        funext fun ω ↦ Fin.foldl_succ_last (fun s t ↦ step ω t s) s₀]
      exact (ih (fun ω t s ↦ step ω t.castSucc s) (fun t s ↦ hstep t.castSucc s)).bind
        fun s ↦ hstep (Fin.last m) s

/-- Selecting via `chooseBest` from a discrete-measurable state `g : Ω → α` and measurable
scores yields a discrete-measurable `Option A` outcome. -/
theorem IsDiscreteMeasurable.chooseBest {A α : Type*} [Fintype A] [Finite α]
    (tie : A → ℕ) {g : Ω → α} (hg : IsDiscreteMeasurable g)
    (avail : α → Set A) (score : α → Ω → A → ℝ)
    (hscore : ∀ (s : α) (a : A), Measurable (fun ω ↦ score s ω a)) :
    IsDiscreteMeasurable
      (fun ω ↦ PaperLib.Optimization.Online.chooseBest tie (avail (g ω)) (score (g ω) ω)) := by
  classical
  refine hg.bind (H := fun s ω ↦
      PaperLib.Optimization.Online.chooseBest tie (avail s) (score s ω))
    fun s o ↦ ?_
  rcases o with _ | j
  · rw [show {ω : Ω |
        PaperLib.Optimization.Online.chooseBest tie (avail s) (score s ω) = none} =
        {_ω : Ω | ∀ a : A, a ∉ avail s} from Set.ext fun _ ↦ chooseBest_eq_none_iff]
    exact MeasurableSet.const _
  · let S : Finset A := Finset.univ.filter (· ∈ avail s)
    let allowEq : A → Prop := fun k ↦
      tie j ≤ tie k ∧ (tie k = tie j → canonicalTie A j ≤ canonicalTie A k)
    have hsome :
        {ω : Ω |
          PaperLib.Optimization.Online.chooseBest tie (avail s) (score s ω) = some j} =
        {_ω : Ω | j ∈ avail s} ∩ ⋂ k ∈ S,
          if allowEq k then {ω : Ω | score s ω k ≤ score s ω j}
          else {ω : Ω | score s ω k < score s ω j} := by
      ext ω; simp only [Set.mem_ofPred_eq, chooseBest_eq_some_iff_isBestCandidate, isBestCandidate,
        Set.mem_inter_iff, Set.mem_iInter]
      refine and_congr_right fun _ ↦ ⟨fun hall k hkS ↦ ?_, fun hall k hkAvail ↦ ?_⟩
      · obtain ⟨hle, himp⟩ := hall k (Finset.mem_filter.mp hkS).2
        split_ifs with hallow <;> [exact hle; exact lt_of_le_of_ne hle fun heq ↦ hallow (himp heq)]
      · have hk := hall k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkAvail⟩)
        split_ifs at hk with hallow <;>
          [exact ⟨hk, fun _ ↦ hallow⟩; exact ⟨hk.le, fun heq ↦ absurd heq hk.ne⟩]
    rw [hsome]; refine (MeasurableSet.const _).inter (S.measurableSet_biInter fun k _ ↦ ?_)
    split_ifs <;>
      [exact measurableSet_le (hscore s k) (hscore s j);
       exact measurableSet_lt (hscore s k) (hscore s j)]

/-- Evaluating a finite family of measurable real functions along `g` is measurable. -/
theorem IsDiscreteMeasurable.measurable_real {α : Type*} [Finite α] {g : Ω → α}
    (hg : IsDiscreteMeasurable g) {F : α → Ω → ℝ} (hF : ∀ a : α, Measurable (F a)) :
    Measurable (fun ω ↦ F (g ω) ω) := fun t ht ↦ by
  rw [show (fun ω ↦ F (g ω) ω) ⁻¹' t = ⋃ a : α, ({ω : Ω | g ω = a} ∩ F a ⁻¹' t) by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨g ω, rfl, h⟩, fun ⟨a, hga, hFa⟩ ↦ hga.symm ▸ hFa⟩]
  exact MeasurableSet.iUnion fun a ↦ (hg a).inter (hF a ht)

end DiscreteMeasurable

/-- Selecting from measurable real functions `F : α → (A → ℝ) → ℝ` via a discrete-measurable `g`
is integrable against `ProbabilityTheory.uniformPiMeasure A` when bounded on `(0, 1]^A`. -/
theorem IsDiscreteMeasurable.integrable_uniformPi {A α : Type*} [Fintype A] [Finite α]
    {g : (A → ℝ) → α} (hg : IsDiscreteMeasurable g) {F : α → (A → ℝ) → ℝ}
    (hF : ∀ a : α, Measurable (F a))
    (hbound : ∃ C : ℝ, ∀ (a : α) (w : A → ℝ),
      (∀ j : A, w j ∈ Set.Ioc (0 : ℝ) 1) → ‖F a w‖ ≤ C) :
    Integrable (fun w ↦ F (g w) w) (ProbabilityTheory.uniformPiMeasure A) := by
  obtain ⟨C, hC⟩ := hbound
  refine ProbabilityTheory.integrable_uniformPi_of_ae_bound (hg.measurable_real hF) C ?_
  filter_upwards [ProbabilityTheory.ae_uniformPi_mem_Ioc] with w hw; exact hC (g w) w hw

section BipartiteMatchingBridges

variable {B S : Type*}

/-- Predicate stating that `M : Finset (B × S)` is a bipartite matching in `E : Set (B × S)`. -/
def IsBipartiteMatching (E : Set (B × S)) (M : Finset (B × S)) : Prop :=
  (∀ e ∈ M, e ∈ E) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Equivalence unfolding `PaperLib.Optimization.Online.IsBipartiteMatching`. -/
@[grind =]
theorem isBipartiteMatching_iff {E : Set (B × S)} {M : Finset (B × S)} :
    IsBipartiteMatching E M ↔ (∀ e ∈ M, e ∈ E) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) := by rfl

/-- The empty edge set is a bipartite matching in any graph `E`. -/
theorem isBipartiteMatching_empty (E : Set (B × S)) : IsBipartiteMatching E ∅ := by
  simp [isBipartiteMatching_iff]

/-- Monotonicity of `IsBipartiteMatching` in the ambient edge set `E`. -/
theorem IsBipartiteMatching.mono {E₁ E₂ : Set (B × S)} {M : Finset (B × S)}
    (hsub : E₁ ⊆ E₂) (hM : IsBipartiteMatching E₁ M) : IsBipartiteMatching E₂ M :=
  ⟨fun e he ↦ hsub (hM.1 e he), hM.2⟩

/-- The cardinality of a bipartite matching `M` is at most `Fintype.card B`. -/
theorem IsBipartiteMatching.card_le_card_left [Fintype B] {E : Set (B × S)} {M : Finset (B × S)}
    (hM : IsBipartiteMatching E M) : M.card ≤ Fintype.card B := by
  classical
  rw [← Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ hM.2.1 e₁ he₁ e₂ he₂ h, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- The cardinality of a bipartite matching `M` is at most `Fintype.card S`. -/
theorem IsBipartiteMatching.card_le_card_right [Fintype S] {E : Set (B × S)} {M : Finset (B × S)}
    (hM : IsBipartiteMatching E M) : M.card ≤ Fintype.card S := by
  classical
  rw [← Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ hM.2.2 e₁ he₁ e₂ he₂ h, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- Predicate stating that `E : Set (B × S)` admits a perfect matching `m : B ≃ S`. -/
def HasPerfectMatching (E : Set (B × S)) : Prop := ∃ m : B ≃ S, ∀ i : B, (i, m i) ∈ E

/-- Equivalence unfolding `PaperLib.Optimization.Online.HasPerfectMatching`. -/
@[grind =]
theorem hasPerfectMatching_iff {E : Set (B × S)} :
    HasPerfectMatching E ↔ ∃ m : B ≃ S, ∀ i : B, (i, m i) ∈ E := by rfl

/-- Canonical `SimpleGraph (B ⊕ S)` associated with a bipartite edge relation `E : Set (B × S)`. -/
def bipartiteSimpleGraph (E : Set (B × S)) : SimpleGraph (B ⊕ S) where
  Adj u v := match u, v with
    | .inl i, .inr j => (i, j) ∈ E | .inr j, .inl i => (i, j) ∈ E | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Adjacency between `Sum.inl i` and `Sum.inr j` in `bipartiteSimpleGraph E`. -/
@[simp, grind =]
theorem bipartiteSimpleGraph_adj_inl_inr {E : Set (B × S)} {i : B} {j : S} :
    (bipartiteSimpleGraph E).Adj (.inl i) (.inr j) ↔ (i, j) ∈ E := by rfl

/-- Adjacency between `Sum.inr j` and `Sum.inl i` in `bipartiteSimpleGraph E`. -/
@[simp, grind =]
theorem bipartiteSimpleGraph_adj_inr_inl {E : Set (B × S)} {i : B} {j : S} :
    (bipartiteSimpleGraph E).Adj (.inr j) (.inl i) ↔ (i, j) ∈ E := by rfl

/-- No two left vertices are adjacent in `bipartiteSimpleGraph E`. -/
@[simp]
theorem bipartiteSimpleGraph_not_adj_inl_inl {E : Set (B × S)} (i₁ i₂ : B) :
    ¬ (bipartiteSimpleGraph E).Adj (.inl i₁) (.inl i₂) := fun h ↦ h

/-- No two right vertices are adjacent in `bipartiteSimpleGraph E`. -/
@[simp]
theorem bipartiteSimpleGraph_not_adj_inr_inr {E : Set (B × S)} (j₁ j₂ : S) :
    ¬ (bipartiteSimpleGraph E).Adj (.inr j₁) (.inr j₂) := fun h ↦ h

/-- `bipartiteSimpleGraph E` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem bipartiteSimpleGraph_isBipartiteWith (E : Set (B × S)) :
    (bipartiteSimpleGraph E).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm)
  mem_of_adj u v hadj := by
    cases u <;> cases v <;>
      first | exact False.elim hadj
            | exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Subgraph of `bipartiteSimpleGraph E` spanned by `M : Finset (B × S)` with `M ⊆ E`. -/
def bipartiteMatchingSubgraph (E : Set (B × S)) (M : Finset (B × S)) (hE : ∀ e ∈ M, e ∈ E) :
    (bipartiteSimpleGraph E).Subgraph where
  verts := {v | (∃ e ∈ M, v = .inl e.1) ∨ (∃ e ∈ M, v = .inr e.2)}
  Adj u v := match u, v with
    | .inl i, .inr j => (i, j) ∈ M | .inr j, .inl i => (i, j) ∈ M | _, _ => False
  adj_sub {u v} h := by cases u <;> cases v <;> first | exact False.elim h | exact hE _ h
  edge_vert {u v} h := by
    cases u <;> cases v <;>
      first | exact False.elim h | exact Or.inl ⟨(_, _), h, rfl⟩ | exact Or.inr ⟨(_, _), h, rfl⟩
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩

/-- Equivalence between `IsBipartiteMatching E M` and `SimpleGraph.Subgraph.IsMatching` on
`bipartiteMatchingSubgraph E M hE`. -/
theorem isBipartiteMatching_iff_subgraph_isMatching {E : Set (B × S)} {M : Finset (B × S)}
    (hE : ∀ e ∈ M, e ∈ E) :
    IsBipartiteMatching E M ↔ (bipartiteMatchingSubgraph E M hE).IsMatching := by
  rw [isBipartiteMatching_iff, SimpleGraph.Subgraph.IsMatching]
  refine ⟨fun ⟨_, hl, hr⟩ v hv ↦ ?_, fun hM ↦ ⟨hE, fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hi ↦ ?_,
    fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hj ↦ ?_⟩⟩
  · rcases hv with ⟨⟨i, j⟩, hij, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · refine ⟨.inr j, hij, fun w hw ↦ ?_⟩
      rcases w with _ | j' <;>
        [exact False.elim hw; exact congrArg Sum.inr (Prod.mk.inj (hl (i, j') hw (i, j) hij rfl)).2]
    · refine ⟨.inl i, hij, fun w hw ↦ ?_⟩
      rcases w with i' | _ <;>
        [exact congrArg Sum.inl (Prod.mk.inj (hr (i', j) hw (i, j) hij rfl)).1; exact False.elim hw]
  · dsimp only at hi; subst hi; obtain ⟨_, _, hu⟩ := hM (Or.inl ⟨(i₁, j₁), h₁, rfl⟩)
    exact Prod.ext rfl (Sum.inr.inj ((hu (.inr j₁) h₁).trans (hu (.inr j₂) h₂).symm))
  · dsimp only at hj; subst hj; obtain ⟨_, _, hu⟩ := hM (Or.inr ⟨(i₁, j₁), h₁, rfl⟩)
    exact Prod.ext (Sum.inl.inj ((hu (.inl i₁) h₁).trans (hu (.inl i₂) h₂).symm)) rfl

/-- Equivalence between `HasPerfectMatching E` and `SimpleGraph.Subgraph.IsPerfectMatching` on
`bipartiteSimpleGraph E`. -/
theorem hasPerfectMatching_iff_exists_isPerfectMatching {E : Set (B × S)} :
    HasPerfectMatching E ↔
      ∃ M : (bipartiteSimpleGraph E).Subgraph, M.IsPerfectMatching := by
  rw [hasPerfectMatching_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨{ verts := Set.univ, Adj := fun u v ↦ match u, v with
                | .inl i, .inr j => m i = j | .inr j, .inl i => m i = j | _, _ => False
              adj_sub := by
                intro u v h; cases u <;> cases v <;> first | exact False.elim h | exact h ▸ hm _
              edge_vert := fun _ ↦ Set.mem_univ _
              symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩ },
      SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
    rcases v with i | j
    · refine ⟨.inr (m i), rfl, fun w hw ↦ ?_⟩; rcases w with _ | _ <;> simp_all [eq_comm]
    · refine ⟨.inl (m.symm j), m.apply_symm_apply j, fun w hw ↦ ?_⟩
      rcases w with _ | _ <;> simp_all [m.eq_symm_apply]
  · rintro ⟨M, hM⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    have hexR : ∀ i : B, ∃ j : S, M.Adj (.inl i) (.inr j) := fun i ↦ by
      obtain ⟨_ | j, hw, _⟩ := hM (.inl i) <;>
        [exact False.elim (bipartiteSimpleGraph_not_adj_inl_inl _ _ (M.adj_sub hw)); exact ⟨j, hw⟩]
    have hexL : ∀ j : S, ∃ i : B, M.Adj (.inr j) (.inl i) := fun j ↦ by
      obtain ⟨i | _, hw, _⟩ := hM (.inr j) <;>
        [exact ⟨i, hw⟩; exact False.elim (bipartiteSimpleGraph_not_adj_inr_inr _ _ (M.adj_sub hw))]
    refine ⟨{ toFun := fun i ↦ Classical.choose (hexR i), invFun :=
      fun j ↦ Classical.choose (hexL j)
              left_inv := fun i ↦ Sum.inl.inj ((hM (.inr _)).unique
                (Classical.choose_spec (hexL _)) (Classical.choose_spec (hexR i)).symm)
              right_inv := fun j ↦ Sum.inr.inj ((hM (.inl _)).unique
                (Classical.choose_spec (hexR _)) (Classical.choose_spec (hexL j)).symm) },
      fun i ↦ M.adj_sub (Classical.choose_spec (hexR i))⟩

/-- Characterization of `HasPerfectMatching E` on finite types `B, S` via matching cardinality. -/
theorem hasPerfectMatching_iff_exists_isBipartiteMatching_card_eq [Fintype B] [Fintype S]
    {E : Set (B × S)} :
    HasPerfectMatching E ↔
      Fintype.card B = Fintype.card S ∧
        ∃ M : Finset (B × S), IsBipartiteMatching E M ∧ M.card = Fintype.card B := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    let emb : B ↪ B × S := ⟨fun i ↦ (i, m i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    refine ⟨Fintype.card_congr m, Finset.univ.map emb, isBipartiteMatching_iff.mpr
      ⟨fun e he ↦ by rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩; exact hm i, ?_, ?_⟩,
      by simp⟩ <;>
      · intro e₁ he₁ e₂ he₂ h
        rcases Finset.mem_map.mp he₁ with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp he₂ with ⟨_, _, rfl⟩
        first | exact congrArg emb h | exact congrArg emb (m.injective h)
  · rintro ⟨hcard, M, hM, hMcard⟩
    rw [isBipartiteMatching_iff] at hM
    have himg : M.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _
      ((Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ hM.2.1 e₁ he₁ e₂ he₂ h).trans hMcard)
    have hex : ∀ i : B, ∃ j : S, (i, j) ∈ M := fun i ↦ by
      obtain ⟨⟨_, j⟩, heM, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i); exact ⟨j, heM⟩
    refine ⟨Equiv.ofBijective (fun i ↦ Classical.choose (hex i))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ hfeq ↦ (Prod.mk.inj
        (hM.2.2 (i₁, _) (Classical.choose_spec (hex i₁)) (i₂, _)
          (Classical.choose_spec (hex i₂)) hfeq)).1, hcard⟩),
      fun i ↦ hM.1 (i, _) (Classical.choose_spec (hex i))⟩

/-- `Set.univ : Set (B × S)` has a perfect matching whenever `Fintype.card B = Fintype.card S`. -/
theorem hasPerfectMatching_univ_of_card_eq [Fintype B] [Fintype S]
    (hcard : Fintype.card B = Fintype.card S) : HasPerfectMatching (Set.univ : Set (B × S)) :=
  ⟨Fintype.equivOfCardEq hcard, fun _ ↦ Set.mem_univ _⟩

end BipartiteMatchingBridges

section OBMCompetitiveRatio

variable {B S Ω : Type*} [Fintype B] [MeasurableSpace Ω]

local notation "OBMAlg" => Ω → Set (B × S) → (Fin (Fintype.card B) ≃ B) → Finset (B × S)

/-- Causal randomized online bipartite matching algorithm interface. -/
def IsOnlineOBMAlg (alg : OBMAlg) : Prop :=
  (∀ ω E ρ, IsBipartiteMatching E (alg ω E ρ)) ∧
    (∀ ω E₁ E₂ ρ₁ ρ₂ (k : ℕ),
      (∀ t : Fin (Fintype.card B), t.val < k →
        ρ₁ t = ρ₂ t ∧ ∀ j : S, ((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂)) →
      ∀ t : Fin (Fintype.card B), t.val < k →
        ∀ j : S, ((ρ₁ t, j) ∈ alg ω E₁ ρ₁ ↔ (ρ₂ t, j) ∈ alg ω E₂ ρ₂)) ∧
    (∀ E ρ, Measurable (fun ω ↦ ((alg ω E ρ).card : ℝ)))

/-- Equivalence unfolding `PaperLib.Optimization.Online.IsOnlineOBMAlg`. -/
@[grind =]
theorem isOnlineOBMAlg_iff {alg : OBMAlg} :
    IsOnlineOBMAlg alg ↔ (∀ ω E ρ, IsBipartiteMatching E (alg ω E ρ)) ∧
      (∀ ω E₁ E₂ ρ₁ ρ₂ (k : ℕ),
        (∀ t : Fin (Fintype.card B), t.val < k →
          ρ₁ t = ρ₂ t ∧ ∀ j : S, ((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂)) →
        ∀ t : Fin (Fintype.card B), t.val < k →
          ∀ j : S, ((ρ₁ t, j) ∈ alg ω E₁ ρ₁ ↔ (ρ₂ t, j) ∈ alg ω E₂ ρ₂)) ∧
      (∀ E ρ, Measurable (fun ω ↦ ((alg ω E ρ).card : ℝ))) := by rfl

/-- Under any finite measure `μ`, the matching size of an `IsOnlineOBMAlg` is integrable. -/
theorem IsOnlineOBMAlg.integrable_card (μ : Measure Ω) [IsFiniteMeasure μ]
    {alg : OBMAlg} (halg : IsOnlineOBMAlg alg) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    Integrable (fun ω ↦ ((alg ω E ρ).card : ℝ)) μ := by
  rw [isOnlineOBMAlg_iff] at halg
  refine Integrable.of_bound (halg.2.2 E ρ).aestronglyMeasurable (Fintype.card B : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (halg.1 ω E ρ).card_le_card_left

/-- Expected matching-size ratios over graphs `E` with a perfect matching and arrival orders `ρ`. -/
def obmRatioSet (μ : Measure Ω) (alg : OBMAlg) : Set ℝ :=
  { r : ℝ | ∃ (E : Set (B × S)) (_ : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B),
    r = (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) }

/-- Definitional unfolding of `PaperLib.Optimization.Online.obmRatioSet`. -/
theorem obmRatioSet_def (μ : Measure Ω) (alg : OBMAlg) :
    obmRatioSet μ alg =
      { r : ℝ | ∃ (E : Set (B × S)) (_ : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B),
        r = (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) } := by rfl

/-- Membership characterization for `PaperLib.Optimization.Online.obmRatioSet`. -/
@[grind =]
theorem mem_obmRatioSet_iff {μ : Measure Ω} {alg : OBMAlg} {r : ℝ} :
    r ∈ obmRatioSet μ alg ↔
      ∃ (E : Set (B × S)) (_ : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B),
        r = (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) := by rfl

/-- Adversarial expected competitive ratio `sInf (obmRatioSet μ alg)` of `alg` under `μ`. -/
def obmCompetitiveRatio (μ : Measure Ω) (alg : OBMAlg) : ℝ := sInf (obmRatioSet μ alg)

/-- Definitional unfolding of `PaperLib.Optimization.Online.obmCompetitiveRatio`. -/
theorem obmCompetitiveRatio_def (μ : Measure Ω) (alg : OBMAlg) :
    obmCompetitiveRatio μ alg = sInf (obmRatioSet μ alg) := by rfl

private lemma bddBelow_obmRatioSet (μ : Measure Ω) (alg : OBMAlg) :
    BddBelow (obmRatioSet μ alg) :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-- The competitive ratio `obmCompetitiveRatio μ alg` is always nonnegative. -/
theorem obmCompetitiveRatio_nonneg (μ : Measure Ω) (alg : OBMAlg) :
    0 ≤ obmCompetitiveRatio μ alg :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound on `obmCompetitiveRatio μ alg` for any `(E, ρ)` with `HasPerfectMatching E`. -/
theorem obmCompetitiveRatio_le (μ : Measure Ω) (alg : OBMAlg)
    {E : Set (B × S)} (hE : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B) :
    obmCompetitiveRatio μ alg ≤ (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) :=
  csInf_le (bddBelow_obmRatioSet μ alg) ⟨E, hE, ρ, rfl⟩

private lemma obmRatioSet_nonempty [Fintype S] (μ : Measure Ω) (alg : OBMAlg)
    (hcard : Fintype.card B = Fintype.card S) : (obmRatioSet μ alg).Nonempty :=
  ⟨_, Set.univ, hasPerfectMatching_univ_of_card_eq hcard, (Fintype.equivFin B).symm, rfl⟩

/-- Lower-bound characterization of `obmCompetitiveRatio μ alg` when `card B = card S`. -/
theorem le_obmCompetitiveRatio_iff [Fintype S] (μ : Measure Ω) (alg : OBMAlg)
    (hcard : Fintype.card B = Fintype.card S) {c : ℝ} :
    c ≤ obmCompetitiveRatio μ alg ↔
      ∀ (E : Set (B × S)), HasPerfectMatching E →
        ∀ (ρ : Fin (Fintype.card B) ≃ B),
          c ≤ (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) :=
  ⟨fun hc _ hE ρ ↦ hc.trans (obmCompetitiveRatio_le μ alg hE ρ),
    fun h ↦ le_csInf (obmRatioSet_nonempty μ alg hcard) fun _ ⟨E, hE, ρ, hr⟩ ↦ hr ▸ h E hE ρ⟩

/-- Attainment of `obmCompetitiveRatio μ alg` at a worst-case `(E, ρ)` when `card B = card S`. -/
theorem exists_eq_obmCompetitiveRatio [Fintype S] (μ : Measure Ω) (alg : OBMAlg)
    (hcard : Fintype.card B = Fintype.card S) :
    ∃ (E : Set (B × S)) (_ : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B),
      obmCompetitiveRatio μ alg =
        (∫ ω, ((alg ω E ρ).card : ℝ) ∂μ) / (Fintype.card B : ℝ) := by
  classical
  have hfin : (obmRatioSet μ alg).Finite :=
    (Set.finite_range fun p : Set (B × S) × (Fin (Fintype.card B) ≃ B) ↦
      (∫ ω, ((alg ω p.1 p.2).card : ℝ) ∂μ) / (Fintype.card B : ℝ)).subset
      fun _ ⟨E, _, ρ, hr⟩ ↦ ⟨(E, ρ), hr.symm⟩
  have hne : (obmRatioSet μ alg).Nonempty := obmRatioSet_nonempty μ alg hcard
  rcases hfin.mem_toFinset.mp (hfin.toFinset.min'_mem (hfin.toFinset_nonempty.mpr hne)) with
    ⟨E, hE, ρ, heq⟩
  refine ⟨E, hE, ρ, (le_antisymm (csInf_le (bddBelow_obmRatioSet μ alg) ⟨E, hE, ρ, heq⟩)
    (le_csInf hne fun r hr ↦ hfin.toFinset.min'_le r (hfin.mem_toFinset.mpr hr))).trans heq⟩

end OBMCompetitiveRatio

end PaperLib.Optimization.Online
