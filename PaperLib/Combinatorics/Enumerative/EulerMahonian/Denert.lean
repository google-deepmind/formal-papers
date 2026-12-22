module

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.Basic

/-!
# Denert Statistics, Generalized Level-Gap Denert Statistics, and Dumont Identities

This module develops Denert's permutation statistic, Han's $r$-Denert statistic, the $r$-level
excedance and $r$-level Denert statistics, and the two-parameter $(g, \ell)$-gap level excedance
and $(g, h)$-gap level Denert statistics on `Equiv.Perm (Fin n)` ($0$-indexed), together with
cross-inversion partition infrastructure in `Finset` and Dumont's position-value dualities under
standard Lean axioms.

## Main declarations

* `Finset.crossInversions`, `Finset.inversions_union`, `Finset.card_inversions_union_of_disjoint`,
  `Finset.card_inversions_union_union_of_pairwiseDisjoint`, `Finset.inversions_congr_lt`,
  `Finset.crossInversions_congr_lt`: cross-inversions, block decompositions, and order congruences.
* `Equiv.Perm.denert`, `Equiv.Perm.rDenert`: classical Denert statistic and Han's $r$-Denert.
* `Equiv.Perm.IsRLevelExcedanceAt`, `Equiv.Perm.rLevelExcedanceSet`,
  `Equiv.Perm.rLevelExcedanceCount`, `Equiv.Perm.IsRLevelExcedanceLetterAt`,
  `Equiv.Perm.rLevelExcedanceLetterPos`, `Equiv.Perm.rLevelDenert`: $r$-level statistics.
* `Equiv.Perm.IsGGapLevelExcedanceAt`, `Equiv.Perm.gGapLevelExcedanceSet`,
  `Equiv.Perm.gGapLevelExcedanceCount`, `Equiv.Perm.IsGGapLevelExcedanceLetterAt`,
  `Equiv.Perm.gGapLevelExcedanceLetterPos`, `Equiv.Perm.gGapLevelDenert`: $(g, \ell)$-gap and
  $(g, h)$-gap level statistics.
* `Equiv.Perm.not_mem_inversionsSet_of_compl_gGapLevelExcedanceLetterPos`,
  `Equiv.Perm.filter_inversionsSet_compl_gGapLevelExcedanceLetterPos_eq_empty`,
  `Equiv.Perm.filter_inversionsSet_gGapLevelExcedanceLetterPos_compl_card_eq`,
  `Equiv.Perm.card_inversionsSet_eq_card_inversions_gGapLevelExcedanceLetterPos_add`,
  `Equiv.Perm.rLevelExcedanceSet_subset_rLevelExcedanceLetterPos`: backward cross-inversion
  vanishing and level inclusions.
* `Equiv.Perm.card_filter_le_lt_add`, `Equiv.Perm.card_filter_gGap_dumont`,
  `Equiv.Perm.card_filter_dumont`: generalized and classical Dumont position-value identities.

## References

* Shao-Hua Liu, *New $r$-Euler--Mahonian statistics involving Denert's statistic*,
  arXiv:2508.12717 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Cross-inversions and block inversion decompositions -/

namespace Finset

section CrossInversions

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The cross-inversions of `f : α → β` between finite sets `s` and `t`: all pairs `(a, b)` with
one entry in `s` and the other in `t` satisfying `a < b` and `f b < f a`. -/
def crossInversions (f : α → β) (s t : Finset α) : Finset (α × α) :=
  {p ∈ s ×ˢ t ∪ t ×ˢ s | p.1 < p.2 ∧ f p.2 < f p.1}

/-- Definitional expansion of `crossInversions`. -/
lemma crossInversions_def (f : α → β) (s t : Finset α) :
    s.crossInversions f t = {p ∈ s ×ˢ t ∪ t ×ˢ s | p.1 < p.2 ∧ f p.2 < f p.1} := rfl

/-- Membership characterization of `crossInversions`. -/
@[simp, grind =]
theorem mem_crossInversions_iff {f : α → β} {s t : Finset α} {p : α × α} :
    p ∈ s.crossInversions f t ↔
      ((p.1 ∈ s ∧ p.2 ∈ t) ∨ (p.1 ∈ t ∧ p.2 ∈ s)) ∧ p.1 < p.2 ∧ f p.2 < f p.1 := by
  simp [crossInversions_def]

/-- Symmetry of `crossInversions` in its two set arguments. -/
theorem crossInversions_symm (f : α → β) (s t : Finset α) :
    s.crossInversions f t = t.crossInversions f s := by
  ext p; simp only [mem_crossInversions_iff, or_comm]

/-- Cross-inversions with an empty left set vanish. -/
@[simp, grind =]
theorem crossInversions_empty_left (f : α → β) (t : Finset α) :
    (∅ : Finset α).crossInversions f t = ∅ := by ext p; simp

/-- Cross-inversions with an empty right set vanish. -/
@[simp, grind =]
theorem crossInversions_empty_right (f : α → β) (s : Finset α) :
    s.crossInversions f (∅ : Finset α) = ∅ := by ext p; simp

/-- Self cross-inversions coincide with `Finset.inversions`. -/
@[simp, grind =]
theorem crossInversions_self (f : α → β) (s : Finset α) :
    s.crossInversions f s = s.inversions f := by
  ext p; simp only [mem_crossInversions_iff, mem_inversions, or_self, and_assoc]

/-- Filter characterization of `Finset.inversions`. -/
theorem inversions_eq_filter (f : α → β) (s : Finset α) :
    s.inversions f = (s ×ˢ s).filter fun p ↦ p.1 < p.2 ∧ f p.2 < f p.1 := by
  ext p; simp only [mem_inversions, mem_filter, mem_product]; tauto

/-- A singleton set has no inversions. -/
theorem inversions_singleton (f : α → β) (a : α) : ({a} : Finset α).inversions f = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_inversions, mem_singleton, notMem_empty, iff_false, not_and]
  rintro rfl rfl h _
  exact lt_irrefl _ h

/-- Left union distributivity for `crossInversions`. -/
theorem crossInversions_union_left (f : α → β) (s t u : Finset α) :
    (s ∪ t).crossInversions f u = s.crossInversions f u ∪ t.crossInversions f u := by
  ext p; simp only [mem_crossInversions_iff, mem_union]; tauto

/-- Right union distributivity for `crossInversions`. -/
theorem crossInversions_union_right (f : α → β) (s t u : Finset α) :
    s.crossInversions f (t ∪ u) = s.crossInversions f t ∪ s.crossInversions f u := by
  rw [crossInversions_symm, crossInversions_union_left,
    crossInversions_symm f t s, crossInversions_symm f u s]

/-- When `s` and `t` are disjoint, `s.inversions f` is disjoint from `s.crossInversions f t`. -/
theorem disjoint_inversions_left_crossInversions (f : α → β) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.inversions f) (s.crossInversions f t) := by
  rw [disjoint_left]; rintro ⟨a, b⟩ hab hcross
  rw [mem_inversions] at hab; rw [mem_crossInversions_iff] at hcross
  rcases hcross.1 with ⟨_, hb⟩ | ⟨ha, _⟩
  · exact disjoint_left.mp h hab.2.1 hb
  · exact disjoint_left.mp h hab.1 ha

/-- When `s` and `t` are disjoint, `t.inversions f` is disjoint from `s.crossInversions f t`. -/
theorem disjoint_inversions_right_crossInversions (f : α → β) {s t : Finset α}
    (h : Disjoint s t) : Disjoint (t.inversions f) (s.crossInversions f t) := by
  rw [crossInversions_symm]; exact disjoint_inversions_left_crossInversions f h.symm

/-- When `s` and `t` are disjoint, `s.inversions f` and `t.inversions f` are disjoint. -/
theorem disjoint_inversions_self_of_disjoint (f : α → β) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.inversions f) (t.inversions f) := by
  rw [disjoint_left]; rintro ⟨a, b⟩ hs ht; rw [mem_inversions] at hs ht
  exact disjoint_left.mp h hs.1 ht.1

/-- When `s` is disjoint from both `t` and `u`, `s.crossInversions f u` and
`t.crossInversions f u` are disjoint. -/
theorem disjoint_crossInversions_left (f : α → β) {s t u : Finset α}
    (hst : Disjoint s t) (hsu : Disjoint s u) :
    Disjoint (s.crossInversions f u) (t.crossInversions f u) := by
  rw [disjoint_left]; rintro ⟨a, b⟩ h₁ h₂; rw [mem_crossInversions_iff] at h₁ h₂
  rcases h₁.1 with ⟨ha_s, hb_u⟩ | ⟨ha_u, hb_s⟩ <;> rcases h₂.1 with ⟨ha_t, hb_u'⟩ | ⟨ha_u', hb_t⟩
  · exact disjoint_left.mp hst ha_s ha_t
  · exact disjoint_left.mp hsu ha_s ha_u'
  · exact disjoint_left.mp hsu hb_s hb_u'
  · exact disjoint_left.mp hst hb_s hb_t

/-- Decomposition of inversions on a union into self-inversions and cross-inversions
(holds unconditionally without disjointness). -/
theorem inversions_union (f : α → β) (s t : Finset α) :
    (s ∪ t).inversions f = s.inversions f ∪ t.inversions f ∪ s.crossInversions f t := by
  ext p; simp only [mem_inversions, mem_union, mem_crossInversions_iff]; tauto

/-- Decomposition of `(insert a s).inversions f` into `s.inversions f` and cross-inversions with
`{a}`. -/
theorem inversions_insert (f : α → β) (a : α) (s : Finset α) :
    (insert a s).inversions f = s.inversions f ∪ s.crossInversions f {a} := by
  rw [← singleton_union, inversions_union, inversions_singleton, empty_union, crossInversions_symm]

/-- Explicit image characterization of cross-inversions with a singleton `{a}`. -/
theorem crossInversions_singleton_right (f : α → β) (s : Finset α) (a : α) :
    s.crossInversions f {a} =
      (s.filter fun b ↦ b < a ∧ f a < f b).image (·, a) ∪
        (s.filter fun b ↦ a < b ∧ f b < f a).image (a, ·) := by
  ext ⟨x, y⟩
  simp only [mem_crossInversions_iff, mem_singleton, mem_union, mem_image, mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, rfl⟩ | ⟨rfl, hy⟩, hxy, hf⟩
    · exact Or.inl ⟨x, ⟨hx, hxy, hf⟩, rfl, rfl⟩
    · exact Or.inr ⟨y, ⟨hy, hxy, hf⟩, rfl, rfl⟩
  · rintro (⟨b, ⟨hb, hba, hfb⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hab, hfb⟩, rfl, rfl⟩)
    · exact ⟨Or.inl ⟨hb, rfl⟩, hba, hfb⟩
    · exact ⟨Or.inr ⟨rfl, hb⟩, hab, hfb⟩

/-- When `a ∉ s` and `f b < f a` for all `b ∈ s`, adjoining `a` adds `#{b ∈ s | a < b}`
inversions. -/
theorem card_inversions_insert_of_lt (f : α → β) {s : Finset α} {a : α} (ha : a ∉ s)
    (hlt : ∀ b ∈ s, f b < f a) :
    ((insert a s).inversions f).card = (s.inversions f).card + (s.filter fun b ↦ a < b).card := by
  rw [card_inversions_insert f ha]
  have hzero : (s.filter fun b ↦ b < a ∧ f a < f b).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun b hb h ↦ lt_asymm (hlt b hb) h.2
  have hfilt : (s.filter fun b ↦ a < b ∧ f b < f a) = s.filter fun b ↦ a < b :=
    filter_congr fun b hb ↦ and_iff_left (hlt b hb)
  rw [hzero, add_zero, hfilt]

/-- Cardinality of inversions on a disjoint union `s ∪ t`. -/
theorem card_inversions_union_of_disjoint (f : α → β) {s t : Finset α} (h : Disjoint s t) :
    ((s ∪ t).inversions f).card =
      (s.inversions f).card + (t.inversions f).card + (s.crossInversions f t).card := by
  rw [inversions_union,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨disjoint_inversions_left_crossInversions f h,
        disjoint_inversions_right_crossInversions f h⟩),
    card_union_of_disjoint (disjoint_inversions_self_of_disjoint f h)]

/-- Six-term inversion count identity for three pairwise disjoint finite sets `A`, `B`, `C`. -/
theorem card_inversions_union_union_of_pairwiseDisjoint (f : α → β) {A B C : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ((A ∪ B ∪ C).inversions f).card =
      (A.inversions f).card + (B.inversions f).card + (C.inversions f).card +
        (A.crossInversions f B).card + (A.crossInversions f C).card +
        (B.crossInversions f C).card := by
  have hABC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [card_inversions_union_of_disjoint f hABC, card_inversions_union_of_disjoint f hAB,
    crossInversions_union_left,
    card_union_of_disjoint (disjoint_crossInversions_left f hAB hAC)]
  omega

/-- Pointwise agreement on `s` and `t` preserves `crossInversions`. -/
theorem crossInversions_congr {f g : α → β} {s t : Finset α}
    (hs : ∀ a ∈ s, f a = g a) (ht : ∀ b ∈ t, f b = g b) :
    s.crossInversions f t = s.crossInversions g t := by
  ext ⟨a, b⟩
  simp only [mem_crossInversions_iff]
  constructor <;> rintro ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, hab, hf⟩
  · exact ⟨Or.inl ⟨ha, hb⟩, hab, by simpa [hs a ha, ht b hb] using hf⟩
  · exact ⟨Or.inr ⟨ha, hb⟩, hab, by simpa [ht a ha, hs b hb] using hf⟩
  · exact ⟨Or.inl ⟨ha, hb⟩, hab, by simpa [hs a ha, ht b hb] using hf⟩
  · exact ⟨Or.inr ⟨ha, hb⟩, hab, by simpa [ht a ha, hs b hb] using hf⟩

end CrossInversions

section InversionsCongrLt

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Order-preserving agreement on `s` preserves `Finset.inversions`. -/
theorem inversions_congr_lt {f : α → β} {g : α → γ} {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a < b → (f b < f a ↔ g b < g a)) :
    s.inversions f = s.inversions g := by
  ext ⟨a, b⟩
  simp only [mem_inversions]
  constructor <;> rintro ⟨ha, hb, hab, hfg⟩
  · exact ⟨ha, hb, hab, (h a ha b hb hab).mp hfg⟩
  · exact ⟨ha, hb, hab, (h a ha b hb hab).mpr hfg⟩

/-- Order-preserving agreement on `s` preserves the cardinality of `Finset.inversions`. -/
theorem card_inversions_congr_lt {f : α → β} {g : α → γ} {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a < b → (f b < f a ↔ g b < g a)) :
    (s.inversions f).card = (s.inversions g).card :=
  congrArg Finset.card (inversions_congr_lt h)

/-- Order-preserving agreement across `s` and `t` preserves `Finset.crossInversions`. -/
theorem crossInversions_congr_lt {f : α → β} {g : α → γ} {s t : Finset α}
    (hst : ∀ a ∈ s, ∀ b ∈ t, a < b → (f b < f a ↔ g b < g a))
    (hts : ∀ b ∈ t, ∀ a ∈ s, b < a → (f a < f b ↔ g a < g b)) :
    s.crossInversions f t = s.crossInversions g t := by
  ext ⟨a, b⟩
  simp only [mem_crossInversions_iff]
  constructor <;> rintro ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, hab, hfg⟩
  · exact ⟨Or.inl ⟨ha, hb⟩, hab, (hst a ha b hb hab).mp hfg⟩
  · exact ⟨Or.inr ⟨ha, hb⟩, hab, (hts a ha b hb hab).mp hfg⟩
  · exact ⟨Or.inl ⟨ha, hb⟩, hab, (hst a ha b hb hab).mpr hfg⟩
  · exact ⟨Or.inr ⟨ha, hb⟩, hab, (hts a ha b hb hab).mpr hfg⟩

/-- Order-preserving agreement across `s` and `t` preserves the cardinality of
`Finset.crossInversions`. -/
theorem card_crossInversions_congr_lt {f : α → β} {g : α → γ} {s t : Finset α}
    (hst : ∀ a ∈ s, ∀ b ∈ t, a < b → (f b < f a ↔ g b < g a))
    (hts : ∀ b ∈ t, ∀ a ∈ s, b < a → (f a < f b ↔ g a < g b)) :
    (s.crossInversions f t).card = (s.crossInversions g t).card :=
  congrArg Finset.card (crossInversions_congr_lt hst hts)

end InversionsCongrLt

end Finset

namespace Equiv.Perm

/-! ### Denert's statistic and Han's $r$-Denert statistic -/

section Denert

variable {n : ℕ}

/-- Denert's statistic (in Foata--Zeilberger form) on `Perm (Fin n)`:
$\mathrm{den}(\sigma) = \sum_{i \in \mathrm{Exc}(\sigma)} (i + 1) +
\mathrm{inv}(\mathrm{EXCL}(\sigma)) + \mathrm{inv}(\mathrm{NEXCL}(\sigma))$. -/
def denert (σ : Perm (Fin n)) : ℕ :=
  (∑ i ∈ σ.excedanceSet, ((i : ℕ) + 1)) +
    (σ.excedanceSet.inversions σ).card +
    (σ.excedanceSetᶜ.inversions σ).card

/-- Definitional expansion of `denert`. -/
lemma denert_def (σ : Perm (Fin n)) :
    σ.denert =
      (∑ i ∈ σ.excedanceSet, ((i : ℕ) + 1)) +
        (σ.excedanceSet.inversions σ).card +
        (σ.excedanceSetᶜ.inversions σ).card := rfl

private lemma denertSum_eq_card_inversionsSet_of_empty {n : ℕ} (σ : Perm (Fin n))
    (s : Finset (Fin n)) (hs : s = ∅) (g : ℕ) :
    (∑ i ∈ s, ((i : ℕ) + g)) + (s.inversions σ).card + (sᶜ.inversions σ).card =
      σ.inversionsSet.card := by
  subst hs
  rw [Finset.sum_empty, Finset.inversions_empty, Finset.card_empty, zero_add, zero_add,
    Finset.compl_empty, ← inversionsSet_def]

/-- Every permutation on `Fin 0` has Denert statistic `0`. -/
@[grind =]
theorem denert_zero (σ : Perm (Fin 0)) : σ.denert = 0 := by simp [denert_def]

/-- Every permutation on `Fin 1` has Denert statistic `0`. -/
@[grind =]
theorem denert_one (σ : Perm (Fin 1)) : σ.denert = 0 := by
  have hex : σ.excedanceSet = ∅ := by ext i; simp [Subsingleton.elim (σ i) i]
  have hcompl : σ.excedanceSetᶜ = {0} := by ext i; simp [hex, Subsingleton.elim i 0]
  rw [denert_def, hcompl, hex]; simp [Finset.inversions_singleton]

variable (n) in
/-- The identity permutation on `Fin n` has Denert statistic `0`. -/
@[simp, grind =]
theorem denert_perm_one : (1 : Perm (Fin n)).denert = 0 := by
  rw [denert_def, denertSum_eq_card_inversionsSet_of_empty _ _ (excedanceSet_one n) 1,
    card_inversionsSet_perm_one]

/-- Han's $r$-Denert statistic on `Perm (Fin n)`:
$r\mathrm{den}(\sigma) = \sum_{i \in r\mathrm{Exc}(\sigma)} (i + r) +
\mathrm{inv}(r\mathrm{EXCL}(\sigma)) + \mathrm{inv}(r\mathrm{NEXCL}(\sigma))$
in `0`-indexed coordinates. -/
def rDenert (σ : Perm (Fin n)) (r : ℕ) : ℕ :=
  (∑ i ∈ σ.rExcedanceSet r, ((i : ℕ) + r)) +
    ((σ.rExcedanceSet r).inversions σ).card +
    ((σ.rExcedanceSet r)ᶜ.inversions σ).card

/-- Definitional expansion of `rDenert`. -/
lemma rDenert_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rDenert r =
      (∑ i ∈ σ.rExcedanceSet r, ((i : ℕ) + r)) +
        ((σ.rExcedanceSet r).inversions σ).card +
        ((σ.rExcedanceSet r)ᶜ.inversions σ).card := rfl

/-- At `r = 1`, Han's $r$-Denert statistic reduces to Denert's statistic `σ.denert`. -/
@[simp, grind =] theorem rDenert_one (σ : Perm (Fin n)) : σ.rDenert 1 = σ.denert := by
  rw [rDenert_def, rExcedanceSet_one, denert_def]

/-- When `n ≤ r`, Han's $r$-Denert statistic reduces to `σ.inversionsSet.card`. -/
@[simp, grind =]
theorem rDenert_eq_card_inversionsSet_of_le (σ : Perm (Fin n)) {r : ℕ} (hnr : n ≤ r) :
    σ.rDenert r = σ.inversionsSet.card := by
  rw [rDenert_def,
    denertSum_eq_card_inversionsSet_of_empty _ _ (rExcedanceSet_eq_empty_of_le σ hnr) r]

/-- Every permutation on `Fin 0` has $r$-Denert statistic `0`. -/
@[grind =] theorem rDenert_zero (σ : Perm (Fin 0)) (r : ℕ) : σ.rDenert r = 0 := by simp

variable (n) in
/-- For `1 ≤ r`, the identity permutation on `Fin n` has $r$-Denert statistic `0`. -/
@[simp, grind =] theorem rDenert_perm_one {r : ℕ} (hr : 1 ≤ r) :
    (1 : Perm (Fin n)).rDenert r = 0 := by
  have hex : (1 : Perm (Fin n)).rExcedanceSet r = ∅ := by
    ext i; simp only [mem_rExcedanceSet_iff, Perm.one_apply, Finset.notMem_empty, iff_false,
      not_le]; omega
  rw [rDenert_def, denertSum_eq_card_inversionsSet_of_empty _ _ hex r, card_inversionsSet_perm_one]

end Denert

/-! ### $r$-level excedances and $r$-level Denert statistic -/

section RLevelExcedanceAndDenert

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has an $r$-level excedance at position
$i \in \mathrm{Fin}\ n$ if $i < \sigma(i)$ and $r \le (i : \mathbb{N}) + 1$. At `r = 1`, this
coincides with `σ.IsExcedanceAt i`. -/
def IsRLevelExcedanceAt (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  i < σ i ∧ r ≤ (i : ℕ) + 1

/-- Definitional characterization of `IsRLevelExcedanceAt`. -/
@[simp, grind =] theorem isRLevelExcedanceAt_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    σ.IsRLevelExcedanceAt r i ↔ i < σ i ∧ r ≤ (i : ℕ) + 1 := Iff.rfl

/-- At `r = 1`, `IsRLevelExcedanceAt` reduces to `IsExcedanceAt`. -/
@[grind =] theorem isRLevelExcedanceAt_one (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRLevelExcedanceAt 1 i ↔ σ.IsExcedanceAt i := by
  rw [isRLevelExcedanceAt_iff, isExcedanceAt_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- Decidability of `IsRLevelExcedanceAt` on `Fin n`. -/
@[instance_reducible] def instDecidablePredIsRLevelExcedanceAt (σ : Perm (Fin n)) (r : ℕ) :
    DecidablePred (σ.IsRLevelExcedanceAt r) :=
  fun i ↦ inferInstanceAs (Decidable (i < σ i ∧ r ≤ (i : ℕ) + 1))

attribute [local instance] instDecidablePredIsRLevelExcedanceAt

/-- The $r$-level excedance finset
$\mathrm{Exc}_r(\sigma) = \{i \in \mathrm{Fin}\ n \mid i < \sigma(i) \text{ and } r \le i + 1\}$. -/
def rLevelExcedanceSet (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred (σ.IsRLevelExcedanceAt r) := instDecidablePredIsRLevelExcedanceAt σ r
  Finset.univ.filter (σ.IsRLevelExcedanceAt r)

/-- Filter characterization of `rLevelExcedanceSet`. -/
lemma rLevelExcedanceSet_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelExcedanceSet r = Finset.univ.filter (σ.IsRLevelExcedanceAt r) := rfl

/-- Membership characterization of `rLevelExcedanceSet`. -/
@[simp, grind =] theorem mem_rLevelExcedanceSet_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ σ.rLevelExcedanceSet r ↔ i < σ i ∧ r ≤ (i : ℕ) + 1 := by simp [rLevelExcedanceSet_def]

/-- At `r = 1`, `σ.rLevelExcedanceSet 1` reduces to `σ.excedanceSet`. -/
@[simp, grind =] theorem rLevelExcedanceSet_one (σ : Perm (Fin n)) :
    σ.rLevelExcedanceSet 1 = σ.excedanceSet := by
  ext i; rw [mem_rLevelExcedanceSet_iff, mem_excedanceSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- When `n ≤ r`, `σ.rLevelExcedanceSet r` is empty. -/
@[simp, grind =] theorem rLevelExcedanceSet_eq_empty_of_le (σ : Perm (Fin n)) {r : ℕ}
    (hnr : n ≤ r) : σ.rLevelExcedanceSet r = ∅ := by
  ext i; simp only [mem_rLevelExcedanceSet_iff, Finset.notMem_empty, iff_false, not_and, not_le]
  intro hi; have hlt : (i : ℕ) + 1 < (σ i : ℕ) + 1 := Nat.succ_lt_succ (Fin.lt_def.mp hi)
  have hsig : (σ i : ℕ) < n := (σ i).isLt; omega

/-- Every permutation on `Fin 0` has empty $r$-level excedance finset. -/
@[grind =] theorem rLevelExcedanceSet_zero (σ : Perm (Fin 0)) (r : ℕ) :
    σ.rLevelExcedanceSet r = ∅ := Finset.eq_empty_of_isEmpty _

variable (n) in
/-- The identity permutation on `Fin n` has empty $r$-level excedance finset. -/
@[simp, grind =] theorem rLevelExcedanceSet_perm_one (r : ℕ) :
    (1 : Perm (Fin n)).rLevelExcedanceSet r = ∅ := by ext i; simp

/-- The $r$-level excedance count $\mathrm{exc}_r(\sigma) = \lvert\mathrm{Exc}_r(\sigma)\rvert$. -/
def rLevelExcedanceCount (σ : Perm (Fin n)) (r : ℕ) : ℕ := (σ.rLevelExcedanceSet r).card

/-- Definitional expansion of `rLevelExcedanceCount`. -/
lemma rLevelExcedanceCount_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelExcedanceCount r = (σ.rLevelExcedanceSet r).card := rfl

/-- At `r = 1`, `σ.rLevelExcedanceCount 1` reduces to `σ.excedanceCount`. -/
@[simp, grind =] theorem rLevelExcedanceCount_one (σ : Perm (Fin n)) :
    σ.rLevelExcedanceCount 1 = σ.excedanceCount := by
  rw [rLevelExcedanceCount_def, rLevelExcedanceSet_one, excedanceCount_def]

/-- When `n ≤ r`, `σ.rLevelExcedanceCount r = 0`. -/
@[simp, grind =] theorem rLevelExcedanceCount_eq_zero_of_le (σ : Perm (Fin n)) {r : ℕ}
    (hnr : n ≤ r) : σ.rLevelExcedanceCount r = 0 := by
  rw [rLevelExcedanceCount_def, rLevelExcedanceSet_eq_empty_of_le σ hnr, Finset.card_empty]

variable (n) in
/-- The identity permutation on `Fin n` has $r$-level excedance count `0`. -/
@[simp, grind =] theorem rLevelExcedanceCount_perm_one (r : ℕ) :
    (1 : Perm (Fin n)).rLevelExcedanceCount r = 0 := by
  rw [rLevelExcedanceCount_def, rLevelExcedanceSet_perm_one, Finset.card_empty]

/-- Every permutation on `Fin n` has at most `n - 1` $r$-level excedances. -/
theorem rLevelExcedanceCount_le_pred (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelExcedanceCount r ≤ n - 1 := by
  have hsub : σ.rLevelExcedanceSet r ⊆ σ.excedanceSet := fun i hi ↦
    (mem_excedanceSet_iff σ i).mpr ((mem_rLevelExcedanceSet_iff σ r i).mp hi).1
  exact (Finset.card_le_card hsub).trans σ.excedanceCount_le_pred

/-- A permutation $\sigma \in \mathfrak{S}_n$ has an $r$-level excedance-letter at position
$i \in \mathrm{Fin}\ n$ if $i < \sigma(i)$ and $r \le (\sigma(i) : \mathbb{N}) + 1$. -/
def IsRLevelExcedanceLetterAt (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) : Prop :=
  i < σ i ∧ r ≤ (σ i : ℕ) + 1

/-- Definitional characterization of `IsRLevelExcedanceLetterAt`. -/
@[simp, grind =] theorem isRLevelExcedanceLetterAt_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    σ.IsRLevelExcedanceLetterAt r i ↔ i < σ i ∧ r ≤ (σ i : ℕ) + 1 := Iff.rfl

/-- At `r = 1`, `IsRLevelExcedanceLetterAt` reduces to `IsExcedanceAt`. -/
@[grind =] theorem isRLevelExcedanceLetterAt_one (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRLevelExcedanceLetterAt 1 i ↔ σ.IsExcedanceAt i := by
  rw [isRLevelExcedanceLetterAt_iff, isExcedanceAt_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- Decidability of `IsRLevelExcedanceLetterAt` on `Fin n`. -/
@[instance_reducible] def instDecidablePredIsRLevelExcedanceLetterAt (σ : Perm (Fin n)) (r : ℕ) :
    DecidablePred (σ.IsRLevelExcedanceLetterAt r) :=
  fun i ↦ inferInstanceAs (Decidable (i < σ i ∧ r ≤ (σ i : ℕ) + 1))

attribute [local instance] instDecidablePredIsRLevelExcedanceLetterAt

/-- The $r$-level excedance-letter position finset
$\mathrm{Exclp}_r(\sigma) = \{i \in \mathrm{Fin}\ n \mid i < \sigma(i) \text{ and }
r \le \sigma(i) + 1\}$. -/
def rLevelExcedanceLetterPos (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred (σ.IsRLevelExcedanceLetterAt r) :=
    instDecidablePredIsRLevelExcedanceLetterAt σ r
  Finset.univ.filter (σ.IsRLevelExcedanceLetterAt r)

/-- Filter characterization of `rLevelExcedanceLetterPos`. -/
lemma rLevelExcedanceLetterPos_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelExcedanceLetterPos r = Finset.univ.filter (σ.IsRLevelExcedanceLetterAt r) := rfl

/-- Membership characterization of `rLevelExcedanceLetterPos`. -/
@[simp, grind =] theorem mem_rLevelExcedanceLetterPos_iff (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ σ.rLevelExcedanceLetterPos r ↔ i < σ i ∧ r ≤ (σ i : ℕ) + 1 := by
  simp [rLevelExcedanceLetterPos_def]

/-- At `r = 1`, `σ.rLevelExcedanceLetterPos 1` reduces to `σ.excedanceSet`. -/
@[simp, grind =] theorem rLevelExcedanceLetterPos_one (σ : Perm (Fin n)) :
    σ.rLevelExcedanceLetterPos 1 = σ.excedanceSet := by
  ext i; rw [mem_rLevelExcedanceLetterPos_iff, mem_excedanceSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- When `n < r`, `σ.rLevelExcedanceLetterPos r` is empty. -/
@[simp, grind =] theorem rLevelExcedanceLetterPos_eq_empty_of_lt (σ : Perm (Fin n)) {r : ℕ}
    (hnr : n < r) : σ.rLevelExcedanceLetterPos r = ∅ := by
  ext i; simp only [mem_rLevelExcedanceLetterPos_iff, Finset.notMem_empty, iff_false, not_and,
    not_le]
  exact fun _ ↦ lt_of_le_of_lt (Nat.succ_le_of_lt (σ i).isLt) hnr

/-- Every permutation on `Fin 0` has empty $r$-level excedance-letter position finset. -/
@[grind =] theorem rLevelExcedanceLetterPos_zero (σ : Perm (Fin 0)) (r : ℕ) :
    σ.rLevelExcedanceLetterPos r = ∅ := Finset.eq_empty_of_isEmpty _

variable (n) in
/-- The identity permutation on `Fin n` has empty $r$-level excedance-letter position finset. -/
@[simp, grind =] theorem rLevelExcedanceLetterPos_perm_one (r : ℕ) :
    (1 : Perm (Fin n)).rLevelExcedanceLetterPos r = ∅ := by ext i; simp

/-- The $r$-level Denert statistic on `Perm (Fin n)`:
$\mathrm{den}_r(\sigma) = \sum_{i \in \mathrm{Exclp}_r(\sigma)} (i + 1) +
\mathrm{inv}(\mathrm{EXCL}_r(\sigma)) + \mathrm{inv}(\mathrm{NEXCL}_r(\sigma))$. -/
def rLevelDenert (σ : Perm (Fin n)) (r : ℕ) : ℕ :=
  (∑ i ∈ σ.rLevelExcedanceLetterPos r, ((i : ℕ) + 1)) +
    ((σ.rLevelExcedanceLetterPos r).inversions σ).card +
    ((σ.rLevelExcedanceLetterPos r)ᶜ.inversions σ).card

/-- Definitional expansion of `rLevelDenert`. -/
lemma rLevelDenert_def (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelDenert r =
      (∑ i ∈ σ.rLevelExcedanceLetterPos r, ((i : ℕ) + 1)) +
        ((σ.rLevelExcedanceLetterPos r).inversions σ).card +
        ((σ.rLevelExcedanceLetterPos r)ᶜ.inversions σ).card := rfl

/-- At `r = 1`, `σ.rLevelDenert 1` reduces to `σ.denert`. -/
@[simp, grind =] theorem rLevelDenert_one (σ : Perm (Fin n)) : σ.rLevelDenert 1 = σ.denert := by
  rw [rLevelDenert_def, rLevelExcedanceLetterPos_one, denert_def]

/-- When `n < r`, `σ.rLevelDenert r` reduces to `σ.inversionsSet.card`. -/
@[simp, grind =]
theorem rLevelDenert_eq_card_inversionsSet_of_lt (σ : Perm (Fin n)) {r : ℕ} (hnr : n < r) :
    σ.rLevelDenert r = σ.inversionsSet.card := by
  rw [rLevelDenert_def,
    denertSum_eq_card_inversionsSet_of_empty _ _ (rLevelExcedanceLetterPos_eq_empty_of_lt σ hnr) 1]

/-- Every permutation on `Fin 0` has $r$-level Denert statistic `0`. -/
@[grind =] theorem rLevelDenert_zero (σ : Perm (Fin 0)) (r : ℕ) : σ.rLevelDenert r = 0 := by
  rw [rLevelDenert_def,
    denertSum_eq_card_inversionsSet_of_empty _ _ (rLevelExcedanceLetterPos_zero σ r) 1,
    card_inversionsSet_zero]

variable (n) in
/-- The identity permutation on `Fin n` has $r$-level Denert statistic `0`. -/
@[simp, grind =] theorem rLevelDenert_perm_one (r : ℕ) :
    (1 : Perm (Fin n)).rLevelDenert r = 0 := by
  rw [rLevelDenert_def,
    denertSum_eq_card_inversionsSet_of_empty _ _ (rLevelExcedanceLetterPos_perm_one n r) 1,
    card_inversionsSet_perm_one]

end RLevelExcedanceAndDenert

/-! ### $(g, \ell)$-gap level excedances and $(g, h)$-gap level Denert statistic -/

section GGapLevelExcedanceAndDenert

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a $g$-gap $\ell$-level excedance at position
$i \in \mathrm{Fin}\ n$ if $(i : \mathbb{N}) + g \le (\sigma(i) : \mathbb{N})$ and
$\ell \le (i : \mathbb{N}) + 1$. -/
def IsGGapLevelExcedanceAt (σ : Perm (Fin n)) (g l : ℕ) (i : Fin n) : Prop :=
  (i : ℕ) + g ≤ (σ i : ℕ) ∧ l ≤ (i : ℕ) + 1

/-- Definitional characterization of `IsGGapLevelExcedanceAt`. -/
@[simp, grind =] theorem isGGapLevelExcedanceAt_iff (σ : Perm (Fin n)) (g l : ℕ) (i : Fin n) :
    σ.IsGGapLevelExcedanceAt g l i ↔ (i : ℕ) + g ≤ (σ i : ℕ) ∧ l ≤ (i : ℕ) + 1 := Iff.rfl

/-- At `g = 1`, `IsGGapLevelExcedanceAt` reduces to `IsRLevelExcedanceAt`. -/
@[grind =] theorem isGGapLevelExcedanceAt_one_left (σ : Perm (Fin n)) (l : ℕ) (i : Fin n) :
    σ.IsGGapLevelExcedanceAt 1 l i ↔ σ.IsRLevelExcedanceAt l i := by
  rw [isGGapLevelExcedanceAt_iff, isRLevelExcedanceAt_iff, ← Fin.val_fin_lt, Nat.succ_le_iff]

/-- At `l = 1`, `IsGGapLevelExcedanceAt` reduces to `IsRExcedanceAt`. -/
@[grind =] theorem isGGapLevelExcedanceAt_one_right (σ : Perm (Fin n)) (g : ℕ) (i : Fin n) :
    σ.IsGGapLevelExcedanceAt g 1 i ↔ σ.IsRExcedanceAt g i := by
  rw [isGGapLevelExcedanceAt_iff, isRExcedanceAt_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- Decidability of `IsGGapLevelExcedanceAt` on `Fin n`. -/
@[instance_reducible] def instDecidablePredIsGGapLevelExcedanceAt (σ : Perm (Fin n)) (g l : ℕ) :
    DecidablePred (σ.IsGGapLevelExcedanceAt g l) :=
  fun i ↦ inferInstanceAs (Decidable ((i : ℕ) + g ≤ (σ i : ℕ) ∧ l ≤ (i : ℕ) + 1))

attribute [local instance] instDecidablePredIsGGapLevelExcedanceAt

/-- The $g$-gap $\ell$-level excedance finset
$g\mathrm{Exc}_\ell(\sigma) = \{i \in \mathrm{Fin}\ n \mid i + g \le \sigma(i) \text{ and }
\ell \le i + 1\}$. -/
def gGapLevelExcedanceSet (σ : Perm (Fin n)) (g l : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred (σ.IsGGapLevelExcedanceAt g l) :=
    instDecidablePredIsGGapLevelExcedanceAt σ g l
  Finset.univ.filter (σ.IsGGapLevelExcedanceAt g l)

/-- Filter characterization of `gGapLevelExcedanceSet`. -/
lemma gGapLevelExcedanceSet_def (σ : Perm (Fin n)) (g l : ℕ) :
    σ.gGapLevelExcedanceSet g l = Finset.univ.filter (σ.IsGGapLevelExcedanceAt g l) := rfl

/-- Membership characterization of `gGapLevelExcedanceSet`. -/
@[simp, grind =] theorem mem_gGapLevelExcedanceSet_iff (σ : Perm (Fin n)) (g l : ℕ) (i : Fin n) :
    i ∈ σ.gGapLevelExcedanceSet g l ↔ (i : ℕ) + g ≤ (σ i : ℕ) ∧ l ≤ (i : ℕ) + 1 := by
  simp [gGapLevelExcedanceSet_def]

/-- At `g = 1`, `σ.gGapLevelExcedanceSet 1 l` reduces to `σ.rLevelExcedanceSet l`. -/
@[simp, grind =] theorem gGapLevelExcedanceSet_one_left (σ : Perm (Fin n)) (l : ℕ) :
    σ.gGapLevelExcedanceSet 1 l = σ.rLevelExcedanceSet l := by
  ext i; rw [mem_gGapLevelExcedanceSet_iff, mem_rLevelExcedanceSet_iff, ← Fin.val_fin_lt,
    Nat.succ_le_iff]

/-- At `l = 1`, `σ.gGapLevelExcedanceSet g 1` reduces to `σ.rExcedanceSet g`. -/
@[simp, grind =] theorem gGapLevelExcedanceSet_one_right (σ : Perm (Fin n)) (g : ℕ) :
    σ.gGapLevelExcedanceSet g 1 = σ.rExcedanceSet g := by
  ext i; rw [mem_gGapLevelExcedanceSet_iff, mem_rExcedanceSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- When `n < g + l`, `σ.gGapLevelExcedanceSet g l` is empty. -/
@[simp, grind =] theorem gGapLevelExcedanceSet_eq_empty_of_lt (σ : Perm (Fin n)) {g l : ℕ}
    (hgl : n < g + l) : σ.gGapLevelExcedanceSet g l = ∅ := by
  ext i; simp only [mem_gGapLevelExcedanceSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro hig hl; have hsig : (σ i : ℕ) < n := (σ i).isLt; omega

/-- Every permutation on `Fin 0` has empty $g$-gap $\ell$-level excedance finset. -/
@[grind =] theorem gGapLevelExcedanceSet_zero (σ : Perm (Fin 0)) (g l : ℕ) :
    σ.gGapLevelExcedanceSet g l = ∅ := Finset.eq_empty_of_isEmpty _

variable (n) in
/-- For `1 ≤ g`, the identity permutation on `Fin n` has empty $g$-gap $\ell$-level excedance
finset. -/
@[simp, grind =] theorem gGapLevelExcedanceSet_perm_one {g : ℕ} (hg : 1 ≤ g) (l : ℕ) :
    (1 : Perm (Fin n)).gGapLevelExcedanceSet g l = ∅ := by
  ext i; simp only [mem_gGapLevelExcedanceSet_iff, Perm.one_apply, Finset.notMem_empty, iff_false,
    not_and]
  intro h _; omega

/-- The $g$-gap $\ell$-level excedance count
$g\mathrm{exc}_\ell(\sigma) = \lvert g\mathrm{Exc}_\ell(\sigma)\rvert$. -/
def gGapLevelExcedanceCount (σ : Perm (Fin n)) (g l : ℕ) : ℕ :=
  (σ.gGapLevelExcedanceSet g l).card

/-- Definitional expansion of `gGapLevelExcedanceCount`. -/
lemma gGapLevelExcedanceCount_def (σ : Perm (Fin n)) (g l : ℕ) :
    σ.gGapLevelExcedanceCount g l = (σ.gGapLevelExcedanceSet g l).card := rfl

/-- At `g = 1`, `σ.gGapLevelExcedanceCount 1 l` reduces to `σ.rLevelExcedanceCount l`. -/
@[simp, grind =] theorem gGapLevelExcedanceCount_one_left (σ : Perm (Fin n)) (l : ℕ) :
    σ.gGapLevelExcedanceCount 1 l = σ.rLevelExcedanceCount l := by
  rw [gGapLevelExcedanceCount_def, gGapLevelExcedanceSet_one_left, rLevelExcedanceCount_def]

/-- At `l = 1`, `σ.gGapLevelExcedanceCount g 1` reduces to `σ.rExcedanceCount g`. -/
@[simp, grind =] theorem gGapLevelExcedanceCount_one_right (σ : Perm (Fin n)) (g : ℕ) :
    σ.gGapLevelExcedanceCount g 1 = σ.rExcedanceCount g := by
  rw [gGapLevelExcedanceCount_def, gGapLevelExcedanceSet_one_right, rExcedanceCount_def]

/-- When `n < g + l`, `σ.gGapLevelExcedanceCount g l = 0`. -/
@[simp, grind =] theorem gGapLevelExcedanceCount_eq_zero_of_lt (σ : Perm (Fin n)) {g l : ℕ}
    (hgl : n < g + l) : σ.gGapLevelExcedanceCount g l = 0 := by
  rw [gGapLevelExcedanceCount_def, gGapLevelExcedanceSet_eq_empty_of_lt σ hgl, Finset.card_empty]

/-- Every permutation on `Fin 0` has $g$-gap $\ell$-level excedance count `0`. -/
@[grind =] theorem gGapLevelExcedanceCount_zero (σ : Perm (Fin 0)) (g l : ℕ) :
    σ.gGapLevelExcedanceCount g l = 0 := by
  rw [gGapLevelExcedanceCount_def, gGapLevelExcedanceSet_zero, Finset.card_empty]

variable (n) in
/-- For `1 ≤ g`, the identity permutation on `Fin n` has $g$-gap $\ell$-level excedance count `0`.
-/
@[simp, grind =] theorem gGapLevelExcedanceCount_perm_one {g : ℕ} (hg : 1 ≤ g) (l : ℕ) :
    (1 : Perm (Fin n)).gGapLevelExcedanceCount g l = 0 := by
  rw [gGapLevelExcedanceCount_def, gGapLevelExcedanceSet_perm_one n hg l, Finset.card_empty]

/-- For `1 ≤ g`, every permutation on `Fin n` has at most `n - 1` $g$-gap $\ell$-level
excedances. -/
theorem gGapLevelExcedanceCount_le_pred (σ : Perm (Fin n)) {g : ℕ} (hg : 1 ≤ g) (l : ℕ) :
    σ.gGapLevelExcedanceCount g l ≤ n - 1 := by
  have hsub : σ.gGapLevelExcedanceSet g l ⊆ σ.excedanceSet := fun i hi ↦ by
    have := (mem_gGapLevelExcedanceSet_iff σ g l i).mp hi
    rw [mem_excedanceSet_iff, Fin.lt_def]; omega
  exact (Finset.card_le_card hsub).trans σ.excedanceCount_le_pred

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a $g$-gap $h$-level excedance-letter at position
$i \in \mathrm{Fin}\ n$ if $(i : \mathbb{N}) + g \le (\sigma(i) : \mathbb{N})$ and
$h \le (\sigma(i) : \mathbb{N}) + 1$. -/
def IsGGapLevelExcedanceLetterAt (σ : Perm (Fin n)) (g h : ℕ) (i : Fin n) : Prop :=
  (i : ℕ) + g ≤ (σ i : ℕ) ∧ h ≤ (σ i : ℕ) + 1

/-- Definitional characterization of `IsGGapLevelExcedanceLetterAt`. -/
@[simp, grind =] theorem isGGapLevelExcedanceLetterAt_iff (σ : Perm (Fin n)) (g h : ℕ) (i : Fin n) :
    σ.IsGGapLevelExcedanceLetterAt g h i ↔
      (i : ℕ) + g ≤ (σ i : ℕ) ∧ h ≤ (σ i : ℕ) + 1 := Iff.rfl

/-- At `g = 1`, `IsGGapLevelExcedanceLetterAt` reduces to `IsRLevelExcedanceLetterAt`. -/
@[grind =] theorem isGGapLevelExcedanceLetterAt_one_left (σ : Perm (Fin n)) (h : ℕ) (i : Fin n) :
    σ.IsGGapLevelExcedanceLetterAt 1 h i ↔ σ.IsRLevelExcedanceLetterAt h i := by
  rw [isGGapLevelExcedanceLetterAt_iff, isRLevelExcedanceLetterAt_iff, ← Fin.val_fin_lt,
    Nat.succ_le_iff]

/-- At `h = 1`, `IsGGapLevelExcedanceLetterAt` reduces to `IsRExcedanceAt`. -/
@[grind =] theorem isGGapLevelExcedanceLetterAt_one_right (σ : Perm (Fin n)) (g : ℕ) (i : Fin n) :
    σ.IsGGapLevelExcedanceLetterAt g 1 i ↔ σ.IsRExcedanceAt g i := by
  rw [isGGapLevelExcedanceLetterAt_iff, isRExcedanceAt_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- Decidability of `IsGGapLevelExcedanceLetterAt` on `Fin n`. -/
@[instance_reducible] def instDecidablePredIsGGapLevelExcedanceLetterAt (σ : Perm (Fin n))
    (g h : ℕ) : DecidablePred (σ.IsGGapLevelExcedanceLetterAt g h) :=
  fun i ↦ inferInstanceAs (Decidable ((i : ℕ) + g ≤ (σ i : ℕ) ∧ h ≤ (σ i : ℕ) + 1))

attribute [local instance] instDecidablePredIsGGapLevelExcedanceLetterAt

/-- The $g$-gap $h$-level excedance-letter position finset
$g\mathrm{Exclp}_h(\sigma) = \{i \in \mathrm{Fin}\ n \mid i + g \le \sigma(i) \text{ and }
h \le \sigma(i) + 1\}$. -/
def gGapLevelExcedanceLetterPos (σ : Perm (Fin n)) (g h : ℕ) : Finset (Fin n) :=
  let _ : DecidablePred (σ.IsGGapLevelExcedanceLetterAt g h) :=
    instDecidablePredIsGGapLevelExcedanceLetterAt σ g h
  Finset.univ.filter (σ.IsGGapLevelExcedanceLetterAt g h)

/-- Filter characterization of `gGapLevelExcedanceLetterPos`. -/
lemma gGapLevelExcedanceLetterPos_def (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelExcedanceLetterPos g h =
      Finset.univ.filter (σ.IsGGapLevelExcedanceLetterAt g h) := rfl

/-- Membership characterization of `gGapLevelExcedanceLetterPos`. -/
@[simp, grind =] theorem mem_gGapLevelExcedanceLetterPos_iff (σ : Perm (Fin n)) (g h : ℕ)
    (i : Fin n) : i ∈ σ.gGapLevelExcedanceLetterPos g h ↔
      (i : ℕ) + g ≤ (σ i : ℕ) ∧ h ≤ (σ i : ℕ) + 1 := by simp [gGapLevelExcedanceLetterPos_def]

/-- At `g = 1`, `σ.gGapLevelExcedanceLetterPos 1 h` reduces to `σ.rLevelExcedanceLetterPos h`. -/
@[simp, grind =] theorem gGapLevelExcedanceLetterPos_one_left (σ : Perm (Fin n)) (h : ℕ) :
    σ.gGapLevelExcedanceLetterPos 1 h = σ.rLevelExcedanceLetterPos h := by
  ext i; rw [mem_gGapLevelExcedanceLetterPos_iff, mem_rLevelExcedanceLetterPos_iff,
    ← Fin.val_fin_lt, Nat.succ_le_iff]

/-- At `h = 1`, `σ.gGapLevelExcedanceLetterPos g 1` reduces to `σ.rExcedanceSet g`. -/
@[simp, grind =] theorem gGapLevelExcedanceLetterPos_one_right (σ : Perm (Fin n)) (g : ℕ) :
    σ.gGapLevelExcedanceLetterPos g 1 = σ.rExcedanceSet g := by
  ext i; rw [mem_gGapLevelExcedanceLetterPos_iff, mem_rExcedanceSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.succ_le_succ (Nat.zero_le _)⟩⟩

/-- When `n < h`, `σ.gGapLevelExcedanceLetterPos g h` is empty. -/
@[simp, grind =] theorem gGapLevelExcedanceLetterPos_eq_empty_of_lt (σ : Perm (Fin n)) (g : ℕ)
    {h : ℕ} (hnh : n < h) : σ.gGapLevelExcedanceLetterPos g h = ∅ := by
  ext i; simp only [mem_gGapLevelExcedanceLetterPos_iff, Finset.notMem_empty, iff_false, not_and,
    not_le]
  exact fun _ ↦ lt_of_le_of_lt (Nat.succ_le_of_lt (σ i).isLt) hnh

/-- When `n ≤ g`, `σ.gGapLevelExcedanceLetterPos g h` is empty. -/
@[simp, grind =] theorem gGapLevelExcedanceLetterPos_eq_empty_of_le (σ : Perm (Fin n)) {g : ℕ}
    (hng : n ≤ g) (h : ℕ) : σ.gGapLevelExcedanceLetterPos g h = ∅ := by
  ext i; simp only [mem_gGapLevelExcedanceLetterPos_iff, Finset.notMem_empty, iff_false, not_and]
  intro hig _; have hsig : (σ i : ℕ) < n := (σ i).isLt; omega

/-- Every permutation on `Fin 0` has empty $g$-gap $h$-level excedance-letter position finset. -/
@[grind =] theorem gGapLevelExcedanceLetterPos_zero (σ : Perm (Fin 0)) (g h : ℕ) :
    σ.gGapLevelExcedanceLetterPos g h = ∅ := Finset.eq_empty_of_isEmpty _

variable (n) in
/-- For `1 ≤ g`, the identity permutation on `Fin n` has empty $g$-gap $h$-level excedance-letter
position finset. -/
@[simp, grind =] theorem gGapLevelExcedanceLetterPos_perm_one {g : ℕ} (hg : 1 ≤ g) (h : ℕ) :
    (1 : Perm (Fin n)).gGapLevelExcedanceLetterPos g h = ∅ := by
  ext i; simp only [mem_gGapLevelExcedanceLetterPos_iff, Perm.one_apply, Finset.notMem_empty,
    iff_false, not_and]
  intro hig _; omega

/-- The $g$-gap $h$-level Denert statistic on `Perm (Fin n)`:
$g\mathrm{den}_h(\sigma) = \sum_{i \in g\mathrm{Exclp}_h(\sigma)} (i + g) +
\mathrm{inv}(g\mathrm{EXCL}_h(\sigma)) + \mathrm{inv}(g\mathrm{NEXCL}_h(\sigma))$
in `0`-indexed coordinates. -/
def gGapLevelDenert (σ : Perm (Fin n)) (g h : ℕ) : ℕ :=
  (∑ i ∈ σ.gGapLevelExcedanceLetterPos g h, ((i : ℕ) + g)) +
    ((σ.gGapLevelExcedanceLetterPos g h).inversions σ).card +
    ((σ.gGapLevelExcedanceLetterPos g h)ᶜ.inversions σ).card

/-- Definitional expansion of `gGapLevelDenert`. -/
lemma gGapLevelDenert_def (σ : Perm (Fin n)) (g h : ℕ) :
    σ.gGapLevelDenert g h =
      (∑ i ∈ σ.gGapLevelExcedanceLetterPos g h, ((i : ℕ) + g)) +
        ((σ.gGapLevelExcedanceLetterPos g h).inversions σ).card +
        ((σ.gGapLevelExcedanceLetterPos g h)ᶜ.inversions σ).card := rfl

/-- At `g = 1`, `σ.gGapLevelDenert 1 h` reduces to `σ.rLevelDenert h`. -/
@[simp, grind =] theorem gGapLevelDenert_one_left (σ : Perm (Fin n)) (h : ℕ) :
    σ.gGapLevelDenert 1 h = σ.rLevelDenert h := by
  rw [gGapLevelDenert_def, gGapLevelExcedanceLetterPos_one_left, rLevelDenert_def]

/-- At `h = 1`, `σ.gGapLevelDenert g 1` reduces to `σ.rDenert g`. -/
@[simp, grind =] theorem gGapLevelDenert_one_right (σ : Perm (Fin n)) (g : ℕ) :
    σ.gGapLevelDenert g 1 = σ.rDenert g := by
  rw [gGapLevelDenert_def, gGapLevelExcedanceLetterPos_one_right, rDenert_def]

/-- When `n < h`, `σ.gGapLevelDenert g h` reduces to `σ.inversionsSet.card`. -/
@[simp, grind =]
theorem gGapLevelDenert_eq_card_inversionsSet_of_lt (σ : Perm (Fin n)) (g : ℕ) {h : ℕ}
    (hnh : n < h) : σ.gGapLevelDenert g h = σ.inversionsSet.card := by
  rw [gGapLevelDenert_def,
    denertSum_eq_card_inversionsSet_of_empty _ _
      (gGapLevelExcedanceLetterPos_eq_empty_of_lt σ g hnh) g]

/-- When `n ≤ g`, `σ.gGapLevelDenert g h` reduces to `σ.inversionsSet.card`. -/
@[simp, grind =]
theorem gGapLevelDenert_eq_card_inversionsSet_of_le (σ : Perm (Fin n)) {g : ℕ}
    (hng : n ≤ g) (h : ℕ) : σ.gGapLevelDenert g h = σ.inversionsSet.card := by
  rw [gGapLevelDenert_def,
    denertSum_eq_card_inversionsSet_of_empty _ _
      (gGapLevelExcedanceLetterPos_eq_empty_of_le σ hng h) g]

/-- Every permutation on `Fin 0` has $g$-gap $h$-level Denert statistic `0`. -/
@[grind =] theorem gGapLevelDenert_zero (σ : Perm (Fin 0)) (g h : ℕ) :
    σ.gGapLevelDenert g h = 0 := by simp

variable (n) in
/-- For `1 ≤ g`, the identity permutation on `Fin n` has $g$-gap $h$-level Denert statistic `0`.
-/
@[simp, grind =] theorem gGapLevelDenert_perm_one {g : ℕ} (hg : 1 ≤ g) (h : ℕ) :
    (1 : Perm (Fin n)).gGapLevelDenert g h = 0 := by
  rw [gGapLevelDenert_def,
    denertSum_eq_card_inversionsSet_of_empty _ _ (gGapLevelExcedanceLetterPos_perm_one n hg h) g,
    card_inversionsSet_perm_one]

end GGapLevelExcedanceAndDenert

/-! ### Backward cross-inversion vanishing and level-set inclusions -/

section LevelInclusions

variable {n : ℕ}

/-- If `j ∉ σ.gGapLevelExcedanceLetterPos g h`, `i ∈ σ.gGapLevelExcedanceLetterPos g h`, and
`j < i`, then `σ j < σ i` (unconditionally for all `g, h : ℕ`). -/
theorem apply_lt_of_compl_gGapLevelExcedanceLetterPos (σ : Perm (Fin n)) {g h : ℕ}
    {j i : Fin n} (hj : j ∉ σ.gGapLevelExcedanceLetterPos g h)
    (hi : i ∈ σ.gGapLevelExcedanceLetterPos g h) (hji : j < i) :
    σ j < σ i := by
  rw [mem_gGapLevelExcedanceLetterPos_iff] at hj hi
  rw [Fin.lt_def] at hji ⊢
  omega

/-- Backward cross-inversions from `(σ.gGapLevelExcedanceLetterPos g h)ᶜ` to
`σ.gGapLevelExcedanceLetterPos g h` cannot occur: if `j ∉ σ.gGapLevelExcedanceLetterPos g h`,
`i ∈ σ.gGapLevelExcedanceLetterPos g h`, and `j < i`, then `(j, i) ∉ σ.inversionsSet`. -/
theorem not_mem_inversionsSet_of_compl_gGapLevelExcedanceLetterPos (σ : Perm (Fin n)) {g h : ℕ}
    {j i : Fin n} (hj : j ∉ σ.gGapLevelExcedanceLetterPos g h)
    (hi : i ∈ σ.gGapLevelExcedanceLetterPos g h) (hji : j < i) :
    (j, i) ∉ σ.inversionsSet := by
  rw [mem_inversionsSet_iff]
  exact fun ⟨_, hσ⟩ ↦
    lt_asymm (apply_lt_of_compl_gGapLevelExcedanceLetterPos σ hj hi hji) hσ

/-- The backward cross-inversion filter from `(σ.gGapLevelExcedanceLetterPos g h)ᶜ` to
`σ.gGapLevelExcedanceLetterPos g h` is empty. -/
theorem filter_inversionsSet_compl_gGapLevelExcedanceLetterPos_eq_empty (σ : Perm (Fin n))
    (g h : ℕ) :
    (σ.inversionsSet.filter fun p ↦
        p.1 ∈ (σ.gGapLevelExcedanceLetterPos g h)ᶜ ∧
          p.2 ∈ σ.gGapLevelExcedanceLetterPos g h) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro ⟨j, i⟩ hp ⟨hj, hi⟩
  rw [Finset.mem_compl] at hj
  exact not_mem_inversionsSet_of_compl_gGapLevelExcedanceLetterPos σ hj hi
    ((mem_inversionsSet_iff σ (j, i)).mp hp).1 hp

/-- Because backward cross-inversions from `(σ.gGapLevelExcedanceLetterPos g h)ᶜ` to
`σ.gGapLevelExcedanceLetterPos g h` vanish, the forward cross-inversion filter in `σ.inversionsSet`
equals `(σ.gGapLevelExcedanceLetterPos g h).crossInversions σ (σ.gGapLevelExcedanceLetterPos g h)ᶜ`.
-/
theorem filter_inversionsSet_gGapLevelExcedanceLetterPos_compl_eq (σ : Perm (Fin n)) (g h : ℕ) :
    (σ.inversionsSet.filter fun p ↦
        p.1 ∈ σ.gGapLevelExcedanceLetterPos g h ∧
          p.2 ∈ (σ.gGapLevelExcedanceLetterPos g h)ᶜ) =
      (σ.gGapLevelExcedanceLetterPos g h).crossInversions σ
        (σ.gGapLevelExcedanceLetterPos g h)ᶜ := by
  ext ⟨j, i⟩
  simp only [Finset.mem_filter, mem_inversionsSet_iff, Finset.mem_crossInversions_iff,
    Finset.mem_compl]
  constructor
  · rintro ⟨⟨hji, hσ⟩, hj, hi⟩
    exact ⟨Or.inl ⟨hj, hi⟩, hji, hσ⟩
  · rintro ⟨⟨hj, hi⟩ | ⟨hj, hi⟩, hji, hσ⟩
    · exact ⟨⟨hji, hσ⟩, hj, hi⟩
    · exact absurd ((mem_inversionsSet_iff σ (j, i)).mpr ⟨hji, hσ⟩)
        (not_mem_inversionsSet_of_compl_gGapLevelExcedanceLetterPos σ hj hi hji)

/-- The forward cross-inversion filter
`{p ∈ σ.inversionsSet | p.1 ∈ S ∧ p.2 ∈ Sᶜ}` for `S := σ.gGapLevelExcedanceLetterPos g h` has
the same cardinality as `S.crossInversions σ Sᶜ`. -/
theorem filter_inversionsSet_gGapLevelExcedanceLetterPos_compl_card_eq (σ : Perm (Fin n))
    (g h : ℕ) :
    (σ.inversionsSet.filter fun p ↦
        p.1 ∈ σ.gGapLevelExcedanceLetterPos g h ∧
          p.2 ∈ (σ.gGapLevelExcedanceLetterPos g h)ᶜ).card =
      ((σ.gGapLevelExcedanceLetterPos g h).crossInversions σ
        (σ.gGapLevelExcedanceLetterPos g h)ᶜ).card :=
  congrArg Finset.card (filter_inversionsSet_gGapLevelExcedanceLetterPos_compl_eq σ g h)

/-- Partition of `σ.inversionsSet.card` relative to `S := σ.gGapLevelExcedanceLetterPos g h` into
intra-`S`, intra-`Sᶜ`, and forward `S`-to-`Sᶜ` cross-inversions. -/
theorem card_inversionsSet_eq_card_inversions_gGapLevelExcedanceLetterPos_add (σ : Perm (Fin n))
    (g h : ℕ) :
    σ.inversionsSet.card =
      ((σ.gGapLevelExcedanceLetterPos g h).inversions σ).card +
        ((σ.gGapLevelExcedanceLetterPos g h)ᶜ.inversions σ).card +
        ((σ.gGapLevelExcedanceLetterPos g h).crossInversions σ
          (σ.gGapLevelExcedanceLetterPos g h)ᶜ).card := by
  have huniv : σ.gGapLevelExcedanceLetterPos g h ∪ (σ.gGapLevelExcedanceLetterPos g h)ᶜ =
      Finset.univ :=
    Finset.union_compl _
  rw [inversionsSet_def, ← huniv,
    Finset.card_inversions_union_of_disjoint σ disjoint_compl_right]

/-- Every $r$-level excedance position is an $r$-level excedance-letter position. -/
theorem rLevelExcedanceSet_subset_rLevelExcedanceLetterPos (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelExcedanceSet r ⊆ σ.rLevelExcedanceLetterPos r := by
  intro i hi; rw [mem_rLevelExcedanceSet_iff] at hi; rw [mem_rLevelExcedanceLetterPos_iff]
  exact ⟨hi.1, hi.2.trans (Nat.succ_le_succ (Fin.lt_def.mp hi.1).le)⟩

/-- Consequently, `σ.rLevelExcedanceCount r ≤ (σ.rLevelExcedanceLetterPos r).card`. -/
theorem rLevelExcedanceCount_le_card_rLevelExcedanceLetterPos (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelExcedanceCount r ≤ (σ.rLevelExcedanceLetterPos r).card := by
  rw [rLevelExcedanceCount_def]
  exact Finset.card_le_card (rLevelExcedanceSet_subset_rLevelExcedanceLetterPos σ r)

end LevelInclusions

/-! ### Dumont position-value dualities -/

section Dumont

variable {n : ℕ}

/-- General position-value balance identity for `p, v ≤ n`:
`#{i | p ≤ i ∧ σ i < v} + p = #{i | i < p ∧ v ≤ σ i} + v`. -/
theorem card_filter_le_lt_add (σ : Perm (Fin n)) {p v : ℕ} (hp : p ≤ n) (hv : v ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ p ≤ (i : ℕ) ∧ (σ i : ℕ) < v).card + p =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < p ∧ v ≤ (σ i : ℕ)).card + v := by
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < p
  let V : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (σ i : ℕ) < v
  have hI : (I.filter fun i : Fin n ↦ (σ i : ℕ) < v).card +
      (I.filter fun i : Fin n ↦ ¬ (σ i : ℕ) < v).card = I.card :=
    Finset.card_filter_add_card_filter_not _
  have hV : (V.filter fun i : Fin n ↦ (i : ℕ) < p).card +
      (V.filter fun i : Fin n ↦ ¬ (i : ℕ) < p).card = V.card :=
    Finset.card_filter_add_card_filter_not _
  have hI_card : I.card = p := by
    simp only [I, Fin.card_filter_val_lt, Nat.min_eq_right hp]
  have hV_card : V.card = v := by
    have hbij : V.card = (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < v).card :=
      Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
    rw [hbij, Fin.card_filter_val_lt, Nat.min_eq_right hv]
  have heq : (I.filter fun i : Fin n ↦ (σ i : ℕ) < v) = V.filter fun i : Fin n ↦ (i : ℕ) < p := by
    ext i; simp [I, V, and_comm]
  have hleft : (V.filter fun i : Fin n ↦ ¬ (i : ℕ) < p) =
      Finset.univ.filter fun i : Fin n ↦ p ≤ (i : ℕ) ∧ (σ i : ℕ) < v := by
    ext i; simp [V, not_lt, and_comm]
  have hright : (I.filter fun i : Fin n ↦ ¬ (σ i : ℕ) < v) =
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < p ∧ v ≤ (σ i : ℕ) := by
    ext i; simp [I, not_lt]
  rw [hleft] at hV; rw [hright, heq, hI_card] at hI; rw [hV_card] at hV; omega

/-- Generalized $g$-gap Dumont identity: for `1 ≤ g`, `p + g = v + 1`, and `v ≤ n`,
`#{i | p ≤ i ∧ σ i < v} = #{i | i < p ∧ v ≤ σ i} + (g - 1)`. -/
theorem card_filter_gGap_dumont (σ : Perm (Fin n)) {g p v : ℕ} (hg : 1 ≤ g)
    (hp : p + g = v + 1) (hv : v ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ p ≤ (i : ℕ) ∧ (σ i : ℕ) < v).card =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < p ∧ v ≤ (σ i : ℕ)).card + (g - 1) := by
  have hle : p ≤ n := by omega
  have hbal := card_filter_le_lt_add σ hle hv
  omega

/-- Classical Dumont identity: for every `v : ℕ`,
`#{i | v ≤ i ∧ σ i < v} = #{i | i < v ∧ v ≤ σ i}`. -/
theorem card_filter_dumont (σ : Perm (Fin n)) (v : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ v ≤ (i : ℕ) ∧ (σ i : ℕ) < v).card =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < v ∧ v ≤ (σ i : ℕ)).card := by
  by_cases hv : v ≤ n
  · simpa using card_filter_gGap_dumont σ (g := 1) (p := v) (v := v) le_rfl rfl hv
  · have h1 : (Finset.univ.filter fun i : Fin n ↦ v ≤ (i : ℕ) ∧ (σ i : ℕ) < v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ ⟨hvi, _⟩; have hi : (i : ℕ) < n := i.isLt; omega
    have h2 : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < v ∧ v ≤ (σ i : ℕ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ ⟨_, hvσ⟩; have hσi : (σ i : ℕ) < n := (σ i).isLt; omega
    rw [h1, h2]

end Dumont

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 5` for `denert`, `rLevelExcedanceCount`, `rLevelDenert`, and
strict inclusion `rLevelExcedanceSet 2 ⊂ rLevelExcedanceLetterPos 2`. -/
theorem rLevelDenert_witness_fin5 :
    let σ₀ : Perm (Fin 5) := ofWord [1, 4, 0, 3, 2] (by decide)
    σ₀.excedanceCount = 2 ∧ σ₀.denert = 4 ∧
      σ₀.rLevelExcedanceCount 1 = 2 ∧ σ₀.rLevelExcedanceCount 2 = 1 ∧
      σ₀.rLevelExcedanceCount 3 = 0 ∧ σ₀.rLevelDenert 2 = 4 ∧ σ₀.rLevelDenert 4 = 4 ∧
      σ₀.rLevelExcedanceSet 2 ⊂ σ₀.rLevelExcedanceLetterPos 2 := by
  simp only [denert_def, rLevelDenert_def, Finset.inversions_eq_filter]
  decide

/-- Non-vacuity witness on `Fin 4` for `rDenert`, `gGapLevelExcedanceCount`, and
`gGapLevelDenert` showing distinct values from `inversionsSet.card` and `denert`. -/
theorem gGapLevelDenert_witness_fin4 :
    let σ : Perm (Fin 4) := ofWord [2, 3, 0, 1] (by decide)
    σ.rDenert 2 = 5 ∧ σ.gGapLevelExcedanceCount 2 1 = 2 ∧
      σ.gGapLevelExcedanceCount 2 2 = 1 ∧ σ.gGapLevelExcedanceCount 2 3 = 0 ∧
      σ.gGapLevelDenert 2 4 = 5 ∧ σ.denert = 3 ∧ σ.inversionsSet.card = 4 := by
  simp only [rDenert_def, gGapLevelDenert_def, denert_def, card_inversionsSet_eq_card_filter,
    Finset.inversions_eq_filter]
  decide

end Witnesses

end Equiv.Perm
