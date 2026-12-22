/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ComparativeStatics.IncreasingDifferences
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Topkis's Monotone Comparative Statics for Finite Choice Sets

This module develops Topkis's theory of monotone comparative statics on finite linearly ordered
choice sets (Topkis 1978, 1998) together with parameter-limit semicontinuity and threshold
characterizations:

* **Smallest and largest finite maximizers**:
  `Optimization.ComparativeStatics.smallestArgmax` and
  `Optimization.ComparativeStatics.largestArgmax` on nonempty finite subsets of a linear order,
  with extremality, strict-dominance, characterization (`_eq_iff`, `_le_iff`, `_lt_iff`),
  shift-invariance, and congruence APIs.
* **Topkis's monotone comparative statics theorem**: monotonicity of `smallestArgmax` and
  `largestArgmax` under increasing differences and antitonicity under decreasing differences, both
  globally and on restricted parameter/action domains.
* **Continuity and right-continuity along parameter limits**: upper semicontinuity bounds for
  `smallestArgmax` along convergent parameter sequences (`smallestArgmax_le_of_tendsto`,
  `smallestArgmax_lt_of_tendsto`, and their `ContinuousWithinAt` versions), and breakpoint
  threshold characterization via `sInf` for continuous antitone families on `[0, ∞)`
  (`smallestArgmax_lt_sInf_of_antitoneOn`, `le_smallestArgmax_iff_lt_sInf_of_antitoneOn`).
* **Concrete positive, sharpness, and threshold witnesses**: bilinear supermodular and submodular
  objectives on `Finset.Icc (0 : ℕ) 3`.

## Main declarations

* `Optimization.ComparativeStatics.smallestArgmax`,
  `Optimization.ComparativeStatics.largestArgmax`,
  `Optimization.ComparativeStatics.smallestArgmax_eq_iff`,
  `Optimization.ComparativeStatics.smallestArgmax_le_iff`,
  `Optimization.ComparativeStatics.largestArgmax_eq_iff`,
  `Optimization.ComparativeStatics.smallestArgmax_le_largestArgmax`.
* `Optimization.ComparativeStatics.monotoneOn_smallestArgmax_of_hasIncreasingDifferencesOn`,
  `Optimization.ComparativeStatics.monotone_smallestArgmax_of_hasIncreasingDifferences`,
  `Optimization.ComparativeStatics.antitoneOn_smallestArgmax_of_hasDecreasingDifferencesOn`,
  `Optimization.ComparativeStatics.antitone_smallestArgmax_of_hasDecreasingDifferences`,
  `Optimization.ComparativeStatics.monotoneOn_largestArgmax_of_hasIncreasingDifferencesOn`,
  `Optimization.ComparativeStatics.monotone_largestArgmax_of_hasIncreasingDifferences`,
  `Optimization.ComparativeStatics.antitoneOn_largestArgmax_of_hasDecreasingDifferencesOn`,
  `Optimization.ComparativeStatics.antitone_largestArgmax_of_hasDecreasingDifferences`.
* `Optimization.ComparativeStatics.smallestArgmax_le_of_tendsto_within`,
  `Optimization.ComparativeStatics.smallestArgmax_le_of_tendsto`,
  `Optimization.ComparativeStatics.smallestArgmax_lt_of_tendsto_within`,
  `Optimization.ComparativeStatics.smallestArgmax_lt_of_tendsto`,
  `Optimization.ComparativeStatics.smallestArgmax_lt_sInf_of_antitoneOn`,
  `Optimization.ComparativeStatics.le_smallestArgmax_iff_lt_sInf_of_antitoneOn`.
* `Optimization.ComparativeStatics.nonempty_Icc_zero_three`,
  `Optimization.ComparativeStatics.monotone_smallestArgmax_mul_Icc_witness`,
  `Optimization.ComparativeStatics.not_monotone_smallestArgmax_sub_mul_Icc_witness`,
  `Optimization.ComparativeStatics.sInf_threshold_sub_mul_Icc_witness`.

## References

* Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, Matteo
  Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
  Observed Markov Decision Process*, arXiv:2607.06816 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization.ComparativeStatics

open PaperLib.Optimization.ComparativeStatics

/-! ### Smallest and largest finite maximizers -/

section Argmax

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The smallest maximizer of `f : α → β` on a nonempty finite set `s : Finset α`, defined as the
minimum element of `{a ∈ s | f a = s.sup' hne f}`. -/
def smallestArgmax (s : Finset α) (hne : s.Nonempty) (f : α → β) : α :=
  (s.filter (fun a ↦ f a = s.sup' hne f)).min' <| by
    obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hne f
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa.symm⟩⟩

/-- Definitional formula for `smallestArgmax` as the minimum of the argmax filter. -/
theorem smallestArgmax_def (s : Finset α) (hne : s.Nonempty) (f : α → β) :
    smallestArgmax s hne f =
      (s.filter (fun a ↦ f a = s.sup' hne f)).min' (by
        obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hne f
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa.symm⟩⟩) :=
  rfl

/-- The smallest maximizer of `f` on `s` belongs to `s`. -/
@[simp, grind .]
theorem smallestArgmax_mem (s : Finset α) (hne : s.Nonempty) (f : α → β) :
    smallestArgmax s hne f ∈ s :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- The objective value at `smallestArgmax s hne f` equals `s.sup' hne f`. -/
theorem apply_smallestArgmax_eq_sup' (s : Finset α) (hne : s.Nonempty) (f : α → β) :
    f (smallestArgmax s hne f) = s.sup' hne f :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (s.filter (fun a ↦ f a = s.sup' hne f)) _)).2

/-- Every element of `s` has objective value at most `f (smallestArgmax s hne f)`. -/
theorem le_apply_smallestArgmax (s : Finset α) (hne : s.Nonempty) (f : α → β)
    {a : α} (ha : a ∈ s) : f a ≤ f (smallestArgmax s hne f) := by
  rw [apply_smallestArgmax_eq_sup' s hne f]
  exact Finset.le_sup' f ha

/-- Any maximizer `a ∈ s` achieving `s.sup' hne f` lies at or above `smallestArgmax s hne f`. -/
theorem smallestArgmax_le_of_eq_sup' {s : Finset α} {hne : s.Nonempty} {f : α → β}
    {a : α} (ha : a ∈ s) (hfa : f a = s.sup' hne f) :
    smallestArgmax s hne f ≤ a :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ha, hfa⟩)

/-- Every element of `s` strictly smaller than `smallestArgmax s hne f` achieves a strictly smaller
objective value. -/
theorem lt_apply_smallestArgmax_of_lt {s : Finset α} {hne : s.Nonempty} {f : α → β}
    {a : α} (ha : a ∈ s) (hlt : a < smallestArgmax s hne f) :
    f a < f (smallestArgmax s hne f) := by
  refine lt_of_le_of_ne (le_apply_smallestArgmax s hne f ha) fun heq ↦ ?_
  rw [apply_smallestArgmax_eq_sup' s hne f] at heq
  exact not_le_of_gt hlt (smallestArgmax_le_of_eq_sup' ha heq)

/-- Characterization of `smallestArgmax s hne f = a`: `a ∈ s` maximizes `f` on `s` and strictly
beats every smaller element of `s`. -/
theorem smallestArgmax_eq_iff (s : Finset α) (hne : s.Nonempty) (f : α → β) {a : α} :
    smallestArgmax s hne f = a ↔
      a ∈ s ∧ (∀ b ∈ s, f b ≤ f a) ∧ (∀ b ∈ s, b < a → f b < f a) := by
  constructor
  · rintro rfl
    exact ⟨smallestArgmax_mem s hne f, fun _ hb ↦ le_apply_smallestArgmax s hne f hb,
      fun _ hb hlt ↦ lt_apply_smallestArgmax_of_lt hb hlt⟩
  · rintro ⟨ha, hmax, hstrict⟩
    have hsup : f a = s.sup' hne f :=
      le_antisymm (Finset.le_sup' f ha) (Finset.sup'_le hne f hmax)
    refine le_antisymm (smallestArgmax_le_of_eq_sup' ha hsup) ?_
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (le_apply_smallestArgmax s hne f ha)
      (hstrict _ (smallestArgmax_mem s hne f) hlt)

/-- Characterization of `smallestArgmax s hne f ≤ k`: there exists a maximizer `a ∈ s` with
`a ≤ k`. -/
theorem smallestArgmax_le_iff (s : Finset α) (hne : s.Nonempty) (f : α → β) {k : α} :
    smallestArgmax s hne f ≤ k ↔ ∃ a ∈ s, a ≤ k ∧ ∀ b ∈ s, f b ≤ f a := by
  constructor
  · intro hle
    exact ⟨smallestArgmax s hne f, smallestArgmax_mem s hne f, hle,
      fun _ hb ↦ le_apply_smallestArgmax s hne f hb⟩
  · rintro ⟨a, ha, hak, hmax⟩
    have hsup : f a = s.sup' hne f :=
      le_antisymm (Finset.le_sup' f ha) (Finset.sup'_le hne f hmax)
    exact (smallestArgmax_le_of_eq_sup' ha hsup).trans hak

/-- Characterization of `smallestArgmax s hne f < k`: there exists a maximizer `a ∈ s` with
`a < k`. -/
theorem smallestArgmax_lt_iff (s : Finset α) (hne : s.Nonempty) (f : α → β) {k : α} :
    smallestArgmax s hne f < k ↔ ∃ a ∈ s, a < k ∧ ∀ b ∈ s, f b ≤ f a := by
  constructor
  · intro hlt
    exact ⟨smallestArgmax s hne f, smallestArgmax_mem s hne f, hlt,
      fun _ hb ↦ le_apply_smallestArgmax s hne f hb⟩
  · rintro ⟨a, ha, hak, hmax⟩
    have hsup : f a = s.sup' hne f :=
      le_antisymm (Finset.le_sup' f ha) (Finset.sup'_le hne f hmax)
    exact (smallestArgmax_le_of_eq_sup' ha hsup).trans_lt hak

/-- Adding a right constant to the objective leaves `smallestArgmax` unchanged. -/
@[simp]
theorem smallestArgmax_add_const [Add β] [AddRightStrictMono β]
    (s : Finset α) (hne : s.Nonempty) (f : α → β) (c : β) :
    smallestArgmax s hne (fun a ↦ f a + c) = smallestArgmax s hne f := by
  rw [smallestArgmax_eq_iff]
  refine ⟨smallestArgmax_mem s hne f, fun b hb ↦ ?_,
    fun b hb hlt ↦ add_lt_add_left (lt_apply_smallestArgmax_of_lt hb hlt) c⟩
  rcases lt_or_eq_of_le (le_apply_smallestArgmax s hne f hb) with hlt | heq
  · exact (add_lt_add_left hlt c).le
  · rw [heq]

/-- Adding a left constant to the objective leaves `smallestArgmax` unchanged. -/
@[simp]
theorem smallestArgmax_const_add [Add β] [AddLeftStrictMono β]
    (s : Finset α) (hne : s.Nonempty) (f : α → β) (c : β) :
    smallestArgmax s hne (fun a ↦ c + f a) = smallestArgmax s hne f := by
  rw [smallestArgmax_eq_iff]
  refine ⟨smallestArgmax_mem s hne f, fun b hb ↦ ?_,
    fun b hb hlt ↦ add_lt_add_right (lt_apply_smallestArgmax_of_lt hb hlt) c⟩
  rcases lt_or_eq_of_le (le_apply_smallestArgmax s hne f hb) with hlt | heq
  · exact (add_lt_add_right hlt c).le
  · rw [heq]

/-- Congruence for `smallestArgmax` under equal choice sets and pointwise equal objectives on the
choice set. -/
theorem smallestArgmax_congr {s₁ s₂ : Finset α} {h₁ : s₁.Nonempty} {h₂ : s₂.Nonempty}
    (hs : s₁ = s₂) {f g : α → β} (hfg : ∀ a ∈ s₁, f a = g a) :
    smallestArgmax s₁ h₁ f = smallestArgmax s₂ h₂ g := by
  subst hs
  rw [smallestArgmax_eq_iff]
  have hmem := smallestArgmax_mem s₁ h₁ g
  refine ⟨hmem, fun b hb ↦ ?_, fun b hb hlt ↦ ?_⟩
  · rw [hfg b hb, hfg _ hmem]
    exact le_apply_smallestArgmax s₁ h₂ g hb
  · rw [hfg b hb, hfg _ hmem]
    exact lt_apply_smallestArgmax_of_lt hb hlt

/-- On a singleton `{a}`, `smallestArgmax` equals `a`. -/
@[simp, grind =]
theorem smallestArgmax_singleton (a : α) (hne : ({a} : Finset α).Nonempty) (f : α → β) :
    smallestArgmax {a} hne f = a :=
  Finset.mem_singleton.mp (smallestArgmax_mem {a} hne f)

/-- The largest maximizer of `f : α → β` on a nonempty finite set `s : Finset α`, defined as the
maximum element of `{a ∈ s | f a = s.sup' hne f}`. -/
def largestArgmax (s : Finset α) (hne : s.Nonempty) (f : α → β) : α :=
  (s.filter (fun a ↦ f a = s.sup' hne f)).max' <| by
    obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hne f
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa.symm⟩⟩

/-- Definitional formula for `largestArgmax` as the maximum of the argmax filter. -/
theorem largestArgmax_def (s : Finset α) (hne : s.Nonempty) (f : α → β) :
    largestArgmax s hne f =
      (s.filter (fun a ↦ f a = s.sup' hne f)).max' (by
        obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_sup' hne f
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa.symm⟩⟩) :=
  rfl

/-- The largest maximizer of `f` on `s` belongs to `s`. -/
@[simp, grind .]
theorem largestArgmax_mem (s : Finset α) (hne : s.Nonempty) (f : α → β) :
    largestArgmax s hne f ∈ s :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- The objective value at `largestArgmax s hne f` equals `s.sup' hne f`. -/
theorem apply_largestArgmax_eq_sup' (s : Finset α) (hne : s.Nonempty) (f : α → β) :
    f (largestArgmax s hne f) = s.sup' hne f :=
  (Finset.mem_filter.mp
    (Finset.max'_mem (s.filter (fun a ↦ f a = s.sup' hne f)) _)).2

/-- Every element of `s` has objective value at most `f (largestArgmax s hne f)`. -/
theorem le_apply_largestArgmax (s : Finset α) (hne : s.Nonempty) (f : α → β)
    {a : α} (ha : a ∈ s) : f a ≤ f (largestArgmax s hne f) := by
  rw [apply_largestArgmax_eq_sup' s hne f]
  exact Finset.le_sup' f ha

/-- Any maximizer `a ∈ s` achieving `s.sup' hne f` lies at or below `largestArgmax s hne f`. -/
theorem le_largestArgmax_of_eq_sup' {s : Finset α} {hne : s.Nonempty} {f : α → β}
    {a : α} (ha : a ∈ s) (hfa : f a = s.sup' hne f) :
    a ≤ largestArgmax s hne f :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha, hfa⟩)

/-- Every element of `s` strictly larger than `largestArgmax s hne f` achieves a strictly smaller
objective value. -/
theorem lt_apply_largestArgmax_of_gt {s : Finset α} {hne : s.Nonempty} {f : α → β}
    {a : α} (ha : a ∈ s) (hgt : largestArgmax s hne f < a) :
    f a < f (largestArgmax s hne f) := by
  refine lt_of_le_of_ne (le_apply_largestArgmax s hne f ha) fun heq ↦ ?_
  rw [apply_largestArgmax_eq_sup' s hne f] at heq
  exact not_le_of_gt hgt (le_largestArgmax_of_eq_sup' ha heq)

/-- Characterization of `largestArgmax s hne f = a`: `a ∈ s` maximizes `f` on `s` and strictly
beats every larger element of `s`. -/
theorem largestArgmax_eq_iff (s : Finset α) (hne : s.Nonempty) (f : α → β) {a : α} :
    largestArgmax s hne f = a ↔
      a ∈ s ∧ (∀ b ∈ s, f b ≤ f a) ∧ (∀ b ∈ s, a < b → f b < f a) := by
  constructor
  · rintro rfl
    exact ⟨largestArgmax_mem s hne f, fun _ hb ↦ le_apply_largestArgmax s hne f hb,
      fun _ hb hgt ↦ lt_apply_largestArgmax_of_gt hb hgt⟩
  · rintro ⟨ha, hmax, hstrict⟩
    have hsup : f a = s.sup' hne f :=
      le_antisymm (Finset.le_sup' f ha) (Finset.sup'_le hne f hmax)
    refine le_antisymm ?_ (le_largestArgmax_of_eq_sup' ha hsup)
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge (le_apply_largestArgmax s hne f ha)
      (hstrict _ (largestArgmax_mem s hne f) hgt)

/-- Adding a right constant to the objective leaves `largestArgmax` unchanged. -/
@[simp]
theorem largestArgmax_add_const [Add β] [AddRightStrictMono β]
    (s : Finset α) (hne : s.Nonempty) (f : α → β) (c : β) :
    largestArgmax s hne (fun a ↦ f a + c) = largestArgmax s hne f := by
  rw [largestArgmax_eq_iff]
  refine ⟨largestArgmax_mem s hne f, fun b hb ↦ ?_,
    fun b hb hgt ↦ add_lt_add_left (lt_apply_largestArgmax_of_gt hb hgt) c⟩
  rcases lt_or_eq_of_le (le_apply_largestArgmax s hne f hb) with hlt | heq
  · exact (add_lt_add_left hlt c).le
  · rw [heq]

/-- Congruence for `largestArgmax` under equal choice sets and pointwise equal objectives on the
choice set. -/
theorem largestArgmax_congr {s₁ s₂ : Finset α} {h₁ : s₁.Nonempty} {h₂ : s₂.Nonempty}
    (hs : s₁ = s₂) {f g : α → β} (hfg : ∀ a ∈ s₁, f a = g a) :
    largestArgmax s₁ h₁ f = largestArgmax s₂ h₂ g := by
  subst hs
  rw [largestArgmax_eq_iff]
  have hmem := largestArgmax_mem s₁ h₁ g
  refine ⟨hmem, fun b hb ↦ ?_, fun b hb hgt ↦ ?_⟩
  · rw [hfg b hb, hfg _ hmem]
    exact le_apply_largestArgmax s₁ h₂ g hb
  · rw [hfg b hb, hfg _ hmem]
    exact lt_apply_largestArgmax_of_gt hb hgt

/-- On a singleton `{a}`, `largestArgmax` equals `a`. -/
@[simp, grind =]
theorem largestArgmax_singleton (a : α) (hne : ({a} : Finset α).Nonempty) (f : α → β) :
    largestArgmax {a} hne f = a :=
  Finset.mem_singleton.mp (largestArgmax_mem {a} hne f)

/-- The smallest maximizer is always less than or equal to the largest maximizer. -/
theorem smallestArgmax_le_largestArgmax (s : Finset α) (hne : s.Nonempty) (f : α → β) :
    smallestArgmax s hne f ≤ largestArgmax s hne f :=
  le_largestArgmax_of_eq_sup' (smallestArgmax_mem s hne f) (apply_smallestArgmax_eq_sup' s hne f)

end Argmax

/-! ### Topkis's monotone comparative statics theorem -/

section Topkis

variable {α β γ : Type*} [Preorder α] [LinearOrder β]
  [AddCommMonoid γ] [LinearOrder γ] [IsOrderedCancelAddMonoid γ]

/-- **Topkis's Monotone Comparative Statics Theorem (smallest maximizer, restricted domain)**:
if `f : α → β → γ` has increasing differences on `S × T` and `(s : Set β) ⊆ T`, then
`x ↦ smallestArgmax s hne (f x)` is monotone on `S`. -/
theorem monotoneOn_smallestArgmax_of_hasIncreasingDifferencesOn
    {f : α → β → γ} {S : Set α} {T : Set β} (s : Finset β) (hne : s.Nonempty)
    (hs : (s : Set β) ⊆ T) (hf : HasIncreasingDifferencesOn f S T) :
    MonotoneOn (fun x ↦ smallestArgmax s hne (f x)) S := by
  intro x₁ hx₁ x₂ hx₂ hx
  by_contra hlt
  push Not at hlt
  have h1 : f x₁ (smallestArgmax s hne (f x₂)) < f x₁ (smallestArgmax s hne (f x₁)) :=
    lt_apply_smallestArgmax_of_lt (smallestArgmax_mem s hne (f x₂)) hlt
  have h2 : f x₂ (smallestArgmax s hne (f x₁)) ≤ f x₂ (smallestArgmax s hne (f x₂)) :=
    le_apply_smallestArgmax s hne (f x₂) (smallestArgmax_mem s hne (f x₁))
  have hdiff := hf hx₁ hx₂ (hs (smallestArgmax_mem s hne (f x₂)))
    (hs (smallestArgmax_mem s hne (f x₁))) hx hlt.le
  exact not_lt_of_ge hdiff (add_lt_add_of_lt_of_le h1 h2)

/-- **Topkis's Monotone Comparative Statics Theorem (smallest maximizer, global)**:
if `f : α → β → γ` has increasing differences, then `x ↦ smallestArgmax s hne (f x)` is monotone.
-/
theorem monotone_smallestArgmax_of_hasIncreasingDifferences
    {f : α → β → γ} (s : Finset β) (hne : s.Nonempty) (hf : HasIncreasingDifferences f) :
    Monotone (fun x ↦ smallestArgmax s hne (f x)) :=
  monotoneOn_univ.mp <|
    monotoneOn_smallestArgmax_of_hasIncreasingDifferencesOn s hne (Set.subset_univ _)
      (hf.on Set.univ Set.univ)

/-- **Topkis's Monotone Comparative Statics Theorem (smallest maximizer, decreasing differences,
restricted domain)**: if `f : α → β → γ` has decreasing differences on `S × T` and
`(s : Set β) ⊆ T`, then `x ↦ smallestArgmax s hne (f x)` is antitone on `S`. -/
theorem antitoneOn_smallestArgmax_of_hasDecreasingDifferencesOn
    {f : α → β → γ} {S : Set α} {T : Set β} (s : Finset β) (hne : s.Nonempty)
    (hs : (s : Set β) ⊆ T) (hf : HasDecreasingDifferencesOn f S T) :
    AntitoneOn (fun x ↦ smallestArgmax s hne (f x)) S := by
  intro x₁ hx₁ x₂ hx₂ hx
  by_contra hlt
  push Not at hlt
  have h1 : f x₁ (smallestArgmax s hne (f x₂)) ≤ f x₁ (smallestArgmax s hne (f x₁)) :=
    le_apply_smallestArgmax s hne (f x₁) (smallestArgmax_mem s hne (f x₂))
  have h2 : f x₂ (smallestArgmax s hne (f x₁)) < f x₂ (smallestArgmax s hne (f x₂)) :=
    lt_apply_smallestArgmax_of_lt (smallestArgmax_mem s hne (f x₁)) hlt
  have hdiff := hf hx₁ hx₂ (hs (smallestArgmax_mem s hne (f x₁)))
    (hs (smallestArgmax_mem s hne (f x₂))) hx hlt.le
  exact not_lt_of_ge hdiff (add_lt_add_of_le_of_lt h1 h2)

/-- **Topkis's Monotone Comparative Statics Theorem (smallest maximizer, decreasing differences,
global)**: if `f : α → β → γ` has decreasing differences, then `x ↦ smallestArgmax s hne (f x)` is
antitone. -/
theorem antitone_smallestArgmax_of_hasDecreasingDifferences
    {f : α → β → γ} (s : Finset β) (hne : s.Nonempty) (hf : HasDecreasingDifferences f) :
    Antitone (fun x ↦ smallestArgmax s hne (f x)) :=
  antitoneOn_univ.mp <|
    antitoneOn_smallestArgmax_of_hasDecreasingDifferencesOn s hne (Set.subset_univ _)
      (hf.on Set.univ Set.univ)

/-- **Topkis's Monotone Comparative Statics Theorem (largest maximizer, restricted domain)**:
if `f : α → β → γ` has increasing differences on `S × T` and `(s : Set β) ⊆ T`, then
`x ↦ largestArgmax s hne (f x)` is monotone on `S`. -/
theorem monotoneOn_largestArgmax_of_hasIncreasingDifferencesOn
    {f : α → β → γ} {S : Set α} {T : Set β} (s : Finset β) (hne : s.Nonempty)
    (hs : (s : Set β) ⊆ T) (hf : HasIncreasingDifferencesOn f S T) :
    MonotoneOn (fun x ↦ largestArgmax s hne (f x)) S := by
  intro x₁ hx₁ x₂ hx₂ hx
  by_contra hlt
  push Not at hlt
  have h1 : f x₁ (largestArgmax s hne (f x₂)) ≤ f x₁ (largestArgmax s hne (f x₁)) :=
    le_apply_largestArgmax s hne (f x₁) (largestArgmax_mem s hne (f x₂))
  have h2 : f x₂ (largestArgmax s hne (f x₁)) < f x₂ (largestArgmax s hne (f x₂)) :=
    lt_apply_largestArgmax_of_gt (largestArgmax_mem s hne (f x₁)) hlt
  have hdiff := hf hx₁ hx₂ (hs (largestArgmax_mem s hne (f x₂)))
    (hs (largestArgmax_mem s hne (f x₁))) hx hlt.le
  exact not_lt_of_ge hdiff (add_lt_add_of_le_of_lt h1 h2)

/-- **Topkis's Monotone Comparative Statics Theorem (largest maximizer, global)**:
if `f : α → β → γ` has increasing differences, then `x ↦ largestArgmax s hne (f x)` is monotone.
-/
theorem monotone_largestArgmax_of_hasIncreasingDifferences
    {f : α → β → γ} (s : Finset β) (hne : s.Nonempty) (hf : HasIncreasingDifferences f) :
    Monotone (fun x ↦ largestArgmax s hne (f x)) :=
  monotoneOn_univ.mp <|
    monotoneOn_largestArgmax_of_hasIncreasingDifferencesOn s hne (Set.subset_univ _)
      (hf.on Set.univ Set.univ)

/-- **Topkis's Monotone Comparative Statics Theorem (largest maximizer, decreasing differences,
restricted domain)**: if `f : α → β → γ` has decreasing differences on `S × T` and
`(s : Set β) ⊆ T`, then `x ↦ largestArgmax s hne (f x)` is antitone on `S`. -/
theorem antitoneOn_largestArgmax_of_hasDecreasingDifferencesOn
    {f : α → β → γ} {S : Set α} {T : Set β} (s : Finset β) (hne : s.Nonempty)
    (hs : (s : Set β) ⊆ T) (hf : HasDecreasingDifferencesOn f S T) :
    AntitoneOn (fun x ↦ largestArgmax s hne (f x)) S := by
  intro x₁ hx₁ x₂ hx₂ hx
  by_contra hlt
  push Not at hlt
  have h1 : f x₁ (largestArgmax s hne (f x₂)) < f x₁ (largestArgmax s hne (f x₁)) :=
    lt_apply_largestArgmax_of_gt (largestArgmax_mem s hne (f x₂)) hlt
  have h2 : f x₂ (largestArgmax s hne (f x₁)) ≤ f x₂ (largestArgmax s hne (f x₂)) :=
    le_apply_largestArgmax s hne (f x₂) (largestArgmax_mem s hne (f x₁))
  have hdiff := hf hx₁ hx₂ (hs (largestArgmax_mem s hne (f x₁)))
    (hs (largestArgmax_mem s hne (f x₂))) hx hlt.le
  exact not_lt_of_ge hdiff (add_lt_add_of_lt_of_le h1 h2)

/-- **Topkis's Monotone Comparative Statics Theorem (largest maximizer, decreasing differences,
global)**: if `f : α → β → γ` has decreasing differences, then `x ↦ largestArgmax s hne (f x)` is
antitone. -/
theorem antitone_largestArgmax_of_hasDecreasingDifferences
    {f : α → β → γ} (s : Finset β) (hne : s.Nonempty) (hf : HasDecreasingDifferences f) :
    Antitone (fun x ↦ largestArgmax s hne (f x)) :=
  antitoneOn_univ.mp <|
    antitoneOn_largestArgmax_of_hasDecreasingDifferencesOn s hne (Set.subset_univ _)
      (hf.on Set.univ Set.univ)

end Topkis

/-! ### Continuity and right-continuity of `smallestArgmax` along parameter limits -/

section Continuity

private lemma exists_frequently_eq_of_mem_finset {α : Type*} {s : Finset α} {g : ℕ → α}
    (hg : ∀ n, g n ∈ s) : ∃ a ∈ s, ∃ᶠ n in Filter.atTop, g n = a := by
  by_contra h
  push Not at h
  have hall : ∀ᶠ n in Filter.atTop, ∀ a ∈ s, g n ≠ a := Filter.eventually_all_finset s |>.mpr h
  obtain ⟨n, hn⟩ := hall.exists
  exact hn (g n) (hg n) rfl

private lemma exists_limit_maximizer_of_tendsto_eval {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ}
    (htend : ∀ a ∈ s, Filter.Tendsto (fun n ↦ f a (u n)) Filter.atTop (nhds (f a x₀))) :
    ∃ a ∈ s, (∃ n, smallestArgmax s hne (fun b ↦ f b (u n)) = a) ∧
      ∀ b ∈ s, f b x₀ ≤ f a x₀ := by
  obtain ⟨a, ha, hfreq⟩ := exists_frequently_eq_of_mem_finset
    (fun n ↦ smallestArgmax_mem s hne (fun b ↦ f b (u n)))
  refine ⟨a, ha, hfreq.exists, fun b hb ↦ ?_⟩
  refine le_of_tendsto_of_tendsto_of_frequently (htend b hb) (htend a ha) ?_
  exact hfreq.mono fun n hn ↦ by
    simpa only [hn] using le_apply_smallestArgmax s hne (fun c ↦ f c (u n)) hb

/-- Upper bound preservation for `smallestArgmax` along convergent sequences within a parameter
set `D`: if each `f a` (`a ∈ s`) is continuous within `D` at `x₀`, `u n ∈ D`, `u → x₀`, and
`smallestArgmax s hne (fun a ↦ f a (u n)) ≤ k` for all `n`, then
`smallestArgmax s hne (fun a ↦ f a x₀) ≤ k`. -/
theorem smallestArgmax_le_of_tendsto_within {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {D : Set ℝ} {x₀ : ℝ} {u : ℕ → ℝ} {k : α}
    (hcont : ∀ a ∈ s, ContinuousWithinAt (f a) D x₀)
    (huD : ∀ n, u n ∈ D)
    (hu : Filter.Tendsto u Filter.atTop (nhds x₀))
    (hle : ∀ n, smallestArgmax s hne (fun a ↦ f a (u n)) ≤ k) :
    smallestArgmax s hne (fun a ↦ f a x₀) ≤ k := by
  have huWithin : Filter.Tendsto u Filter.atTop (nhdsWithin x₀ D) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu (Filter.Eventually.of_forall huD)
  obtain ⟨a, ha, ⟨n, hn⟩, hmax⟩ := exists_limit_maximizer_of_tendsto_eval
    (fun a ha ↦ (hcont a ha).tendsto.comp huWithin)
  exact (smallestArgmax_le_iff s hne (fun a ↦ f a x₀)).mpr ⟨a, ha, hn ▸ hle n, hmax⟩

/-- Upper bound preservation for `smallestArgmax` along convergent parameter sequences:
if each `f a` (`a ∈ s`) is continuous at `x₀`, `u → x₀`, and
`smallestArgmax s hne (fun a ↦ f a (u n)) ≤ k` for all `n`, then
`smallestArgmax s hne (fun a ↦ f a x₀) ≤ k`. -/
theorem smallestArgmax_le_of_tendsto {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ} {k : α}
    (hcont : ∀ a ∈ s, ContinuousAt (f a) x₀)
    (hu : Filter.Tendsto u Filter.atTop (nhds x₀))
    (hle : ∀ n, smallestArgmax s hne (fun a ↦ f a (u n)) ≤ k) :
    smallestArgmax s hne (fun a ↦ f a x₀) ≤ k :=
  smallestArgmax_le_of_tendsto_within (D := Set.univ)
    (fun a ha ↦ (hcont a ha).continuousWithinAt) (fun _ ↦ Set.mem_univ _) hu hle

/-- Strict upper bound preservation for `smallestArgmax` along convergent sequences within a
parameter set `D`: if each `f a` (`a ∈ s`) is continuous within `D` at `x₀`, `u n ∈ D`, `u → x₀`,
and `smallestArgmax s hne (fun a ↦ f a (u n)) < j` for all `n`, then
`smallestArgmax s hne (fun a ↦ f a x₀) < j`. -/
theorem smallestArgmax_lt_of_tendsto_within {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {D : Set ℝ} {x₀ : ℝ} {u : ℕ → ℝ} {j : α}
    (hcont : ∀ a ∈ s, ContinuousWithinAt (f a) D x₀)
    (huD : ∀ n, u n ∈ D)
    (hu : Filter.Tendsto u Filter.atTop (nhds x₀))
    (hlt : ∀ n, smallestArgmax s hne (fun a ↦ f a (u n)) < j) :
    smallestArgmax s hne (fun a ↦ f a x₀) < j := by
  have huWithin : Filter.Tendsto u Filter.atTop (nhdsWithin x₀ D) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu (Filter.Eventually.of_forall huD)
  obtain ⟨a, ha, ⟨n, hn⟩, hmax⟩ := exists_limit_maximizer_of_tendsto_eval
    (fun a ha ↦ (hcont a ha).tendsto.comp huWithin)
  exact (smallestArgmax_lt_iff s hne (fun a ↦ f a x₀)).mpr ⟨a, ha, hn ▸ hlt n, hmax⟩

/-- Strict upper bound preservation for `smallestArgmax` along convergent parameter sequences:
if each `f a` (`a ∈ s`) is continuous at `x₀`, `u → x₀`, and
`smallestArgmax s hne (fun a ↦ f a (u n)) < j` for all `n`, then
`smallestArgmax s hne (fun a ↦ f a x₀) < j`. -/
theorem smallestArgmax_lt_of_tendsto {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ} {j : α}
    (hcont : ∀ a ∈ s, ContinuousAt (f a) x₀)
    (hu : Filter.Tendsto u Filter.atTop (nhds x₀))
    (hlt : ∀ n, smallestArgmax s hne (fun a ↦ f a (u n)) < j) :
    smallestArgmax s hne (fun a ↦ f a x₀) < j :=
  smallestArgmax_lt_of_tendsto_within (D := Set.univ)
    (fun a ha ↦ (hcont a ha).continuousWithinAt) (fun _ ↦ Set.mem_univ _) hu hlt

/-- If `{lam : ℝ | 0 ≤ lam ∧ smallestArgmax s hne (fun a ↦ f a lam) < j}` is nonempty, its
infimum is nonnegative. -/
theorem zero_le_sInf_setOf_smallestArgmax_lt {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {j : α}
    (hS : {lam : ℝ | 0 ≤ lam ∧ smallestArgmax s hne (fun a ↦ f a lam) < j}.Nonempty) :
    0 ≤ sInf {lam : ℝ | 0 ≤ lam ∧ smallestArgmax s hne (fun a ↦ f a lam) < j} :=
  le_csInf hS fun _ hlam ↦ hlam.1

/-- **Right-continuity of antitone `smallestArgmax` at its threshold**: if each `f a` (`a ∈ s`)
is continuous on `[0, ∞)`, `lam ↦ smallestArgmax s hne (fun a ↦ f a lam)` is antitone on `[0, ∞)`,
and `S = {lam : ℝ | 0 ≤ lam ∧ smallestArgmax s hne (fun a ↦ f a lam) < j}` is nonempty, then the
strict bound `< j` already holds at the threshold `Λ = sInf S`. -/
theorem smallestArgmax_lt_sInf_of_antitoneOn {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {j : α}
    (hcont : ∀ a ∈ s, ContinuousOn (f a) (Set.Ici 0))
    (hanti : AntitoneOn (fun lam ↦ smallestArgmax s hne (fun a ↦ f a lam)) (Set.Ici 0))
    (hS : {lam : ℝ | 0 ≤ lam ∧ smallestArgmax s hne (fun a ↦ f a lam) < j}.Nonempty) :
    smallestArgmax s hne (fun a ↦
      f a (sInf {lam : ℝ | 0 ≤ lam ∧ smallestArgmax s hne (fun a ↦ f a lam) < j})) < j := by
  let S : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ smallestArgmax s hne (fun a ↦ f a lam) < j}
  have h0 : 0 ≤ sInf S := zero_le_sInf_setOf_smallestArgmax_lt hS
  let u : ℕ → ℝ := fun n ↦ sInf S + 1 / ((n : ℝ) + 1)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ici (0 : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact Set.mem_Ici.mpr (by linarith)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds (sInf S)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hu_lt : ∀ n : ℕ, smallestArgmax s hne (fun a ↦ f a (u n)) < j := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨lam, hlamS, hlam_lt⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right (sInf S) hpos)
    exact (hanti hlamS.1 (hu_mem n) hlam_lt.le).trans_lt hlamS.2
  exact smallestArgmax_lt_of_tendsto_within (fun a ha ↦ hcont a ha (sInf S) h0)
    hu_mem hu_tendsto hu_lt

/-- **Threshold characterization for continuous antitone `smallestArgmax`**: under continuity on
`[0, ∞)` and antitonicity of `lam ↦ smallestArgmax s hne (fun a ↦ f a lam)` on `[0, ∞)`, for any
`lam ≥ 0` we have `j ≤ smallestArgmax s hne (fun a ↦ f a lam)` if and only if
`lam < sInf {μ : ℝ | 0 ≤ μ ∧ smallestArgmax s hne (fun a ↦ f a μ) < j}` whenever that set is
nonempty. -/
theorem le_smallestArgmax_iff_lt_sInf_of_antitoneOn {α : Type*} [LinearOrder α]
    {s : Finset α} {hne : s.Nonempty} {f : α → ℝ → ℝ} {j : α}
    (hcont : ∀ a ∈ s, ContinuousOn (f a) (Set.Ici 0))
    (hanti : AntitoneOn (fun lam ↦ smallestArgmax s hne (fun a ↦ f a lam)) (Set.Ici 0))
    (hS : {μ : ℝ | 0 ≤ μ ∧ smallestArgmax s hne (fun a ↦ f a μ) < j}.Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    j ≤ smallestArgmax s hne (fun a ↦ f a lam) ↔
      lam < sInf {μ : ℝ | 0 ≤ μ ∧ smallestArgmax s hne (fun a ↦ f a μ) < j} := by
  let S : Set ℝ := {μ : ℝ | 0 ≤ μ ∧ smallestArgmax s hne (fun a ↦ f a μ) < j}
  have h0 : 0 ≤ sInf S := zero_le_sInf_setOf_smallestArgmax_lt hS
  have hbdd : BddBelow S := ⟨0, fun _ hμ ↦ hμ.1⟩
  have hInf_lt : smallestArgmax s hne (fun a ↦ f a (sInf S)) < j :=
    smallestArgmax_lt_sInf_of_antitoneOn hcont hanti hS
  constructor
  · intro hj
    by_contra hle
    push Not at hle
    exact not_le_of_gt ((hanti h0 hlam hle).trans_lt hInf_lt) hj
  · intro hlt
    by_contra hj
    push Not at hj
    exact not_le_of_gt hlt (csInf_le hbdd ⟨hlam, hj⟩)

end Continuity

/-! ### Concrete positive, sharpness, and threshold witnesses -/

section Witnesses

/-- Nonemptiness witness for the concrete finite action set `Finset.Icc (0 : ℕ) 3`. -/
theorem nonempty_Icc_zero_three : (Finset.Icc (0 : ℕ) 3).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-- Positive witness: on `Finset.Icc (0 : ℕ) 3`, the smallest maximizer of `a ↦ (s * a : ℝ)` is
monotone in `s` and jumps from `0` at `s = 0` to `3` at `s = 1`. -/
theorem monotone_smallestArgmax_mul_Icc_witness :
    Monotone (fun s : ℕ ↦ smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ (s * a : ℝ))) ∧
    smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ ((0 : ℕ) * a : ℝ)) = 0 ∧
    smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ ((1 : ℕ) * a : ℝ)) = 3 := by
  refine ⟨monotone_smallestArgmax_of_hasIncreasingDifferences _ _
    (hasIncreasingDifferences_of_unit_step_nat fun s a ↦ by push_cast; linarith), ?_, ?_⟩
  · rw [smallestArgmax_eq_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun b _ ↦ by simp, fun b _ hlt ↦ by omega⟩
  · rw [smallestArgmax_eq_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun b hb ↦ ?_, fun b _ hlt ↦ ?_⟩
    · have hb3 : b ≤ 3 := (Finset.mem_Icc.mp hb).2
      simpa only [Nat.cast_one, one_mul] using (Nat.cast_le (α := ℝ)).mpr hb3
    · simpa only [Nat.cast_one, one_mul] using (Nat.cast_lt (α := ℝ)).mpr hlt

/-- Sharpness witness: on `Finset.Icc (0 : ℕ) 3`, the smallest maximizer of
`a ↦ (a : ℝ) - (s * a : ℝ)` drops from `3` at `s = 0` to `0` at `s = 2`, hence is not monotone. -/
theorem not_monotone_smallestArgmax_sub_mul_Icc_witness :
    smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ (a : ℝ) - ((0 : ℕ) * a : ℝ)) = 3 ∧
    smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ (a : ℝ) - ((2 : ℕ) * a : ℝ)) = 0 ∧
    ¬ Monotone (fun s : ℕ ↦ smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ (a : ℝ) - (s * a : ℝ))) := by
  have h0 : smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ (a : ℝ) - ((0 : ℕ) * a : ℝ)) = 3 := by
    rw [smallestArgmax_eq_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun b hb ↦ ?_, fun b _ hlt ↦ ?_⟩
    · have hb3 : (b : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.mp hb).2
      simpa only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] using hb3
    · have hlt' : (b : ℝ) < 3 := by exact_mod_cast hlt
      simpa only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] using hlt'
  have h2 : smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three
      (fun a ↦ (a : ℝ) - ((2 : ℕ) * a : ℝ)) = 0 := by
    rw [smallestArgmax_eq_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun b _ ↦ ?_, fun b _ hlt ↦ by omega⟩
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) b]
  refine ⟨h0, h2, fun hmono ↦ ?_⟩
  have hle := hmono (show (0 : ℕ) ≤ 2 by omega)
  dsimp only at hle
  rw [h0, h2] at hle
  omega

/-- Threshold witness: for `f a lam = (a : ℝ) - lam * (a : ℝ)` on `Finset.Icc (0 : ℕ) 3` with
cutoff `j = 1`, the threshold `sInf {lam : ℝ | 0 ≤ lam ∧ smallestArgmax ... < 1}` equals `1`,
and `1 ≤ smallestArgmax ... lam ↔ lam < 1` for all `0 ≤ lam`. -/
theorem sInf_threshold_sub_mul_Icc_witness :
    let f : ℕ → ℝ → ℝ := fun a lam ↦ (a : ℝ) - lam * (a : ℝ)
    let S : Set ℝ := {lam : ℝ | 0 ≤ lam ∧
      smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three (fun a ↦ f a lam) < 1}
    sInf S = 1 ∧
    ∀ lam : ℝ, 0 ≤ lam →
      (1 ≤ smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three (fun a ↦ f a lam) ↔
        lam < 1) := by
  intro f S
  have hlt1 : ∀ lam : ℝ, lam < 1 →
      smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three (fun a ↦ f a lam) = 3 := by
    intro lam hlam
    rw [smallestArgmax_eq_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun b hb ↦ ?_, fun b _ hlt ↦ ?_⟩
    · have hb3 : (b : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.mp hb).2
      dsimp only [f]
      push_cast
      nlinarith
    · have hlt' : (b : ℝ) < 3 := by exact_mod_cast hlt
      dsimp only [f]
      push_cast
      nlinarith
  have hge1 : ∀ lam : ℝ, 1 ≤ lam →
      smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three (fun a ↦ f a lam) = 0 := by
    intro lam hlam
    rw [smallestArgmax_eq_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun b _ ↦ ?_, fun b _ hlt ↦ by omega⟩
    dsimp only [f]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have hS_eq : S = Set.Ici (1 : ℝ) := by
    ext lam
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨_, hlt⟩
      by_contra h
      push Not at h
      rw [hlt1 lam h] at hlt
      omega
    · intro h
      refine ⟨by linarith, ?_⟩
      rw [hge1 lam h]
      omega
  have hsInf : sInf S = 1 := by
    rw [hS_eq, csInf_Ici]
  have hcont : ∀ a ∈ Finset.Icc (0 : ℕ) 3, ContinuousOn (f a) (Set.Ici 0) := fun a _ ↦
    (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
  have hdec : HasDecreasingDifferencesOn (fun lam a ↦ f a lam) (Set.Ici (0 : ℝ)) Set.univ := by
    refine hasDecreasingDifferencesOn_of_unit_step_nat_right fun x₁ _ x₂ _ hx a ↦ ?_
    dsimp only [f]
    push_cast
    linarith
  have hanti : AntitoneOn
      (fun lam ↦ smallestArgmax (Finset.Icc (0 : ℕ) 3) nonempty_Icc_zero_three (fun a ↦ f a lam))
      (Set.Ici 0) :=
    antitoneOn_smallestArgmax_of_hasDecreasingDifferencesOn _ _ (Set.subset_univ _) hdec
  have hSne : S.Nonempty := ⟨1, by rw [hS_eq]; exact Set.mem_Ici.mpr le_rfl⟩
  refine ⟨hsInf, fun lam hlam ↦ ?_⟩
  have hiff := le_smallestArgmax_iff_lt_sInf_of_antitoneOn hcont hanti hSne hlam
  simpa only [S, hsInf] using hiff

end Witnesses

end Optimization.ComparativeStatics
