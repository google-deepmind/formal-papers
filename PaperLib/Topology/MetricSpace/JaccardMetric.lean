module

public import Mathlib.Topology.MetricSpace.Basic

import TauCeti.Data.Finset.Basic

/-!
# Jaccard Similarity and the Jaccard Metric on Finite Sets

For finite subsets `A, B : Finset α`, the Jaccard similarity index `Finset.jaccardSimilarity A B`
is defined as `1` if `A ∪ B = ∅` (so `A = B = ∅`), and `(A ∩ B).card / (A ∪ B).card` otherwise.
The complementary Jaccard distance `Finset.jaccardDist A B = 1 - Finset.jaccardSimilarity A B`
equals `(symmDiff A B).card / (A ∪ B).card` when `A ∪ B ≠ ∅` (and `0` when `A = B = ∅`), and
endows `Finset α` with a metric space structure taking values in `[0, 1]`.

## Main declarations

- `Finset.jaccardSimilarity`, `Finset.jaccardSimilarity_def`,
  `Finset.jaccardSimilarity_empty_empty`, `Finset.jaccardSimilarity_eq_div_union`,
  `Finset.jaccardSimilarity_eq_div_card_add_sub`: Jaccard similarity index $J_s(A, B)$ and its
  union and inclusion-exclusion denominators.
- `Finset.jaccardDist`, `Finset.jaccardDist_def`, `Finset.jaccardDist_eq_one_sub`,
  `Finset.jaccardDist_eq_symmDiff_div`: Jaccard distance $J_d(A, B) = 1 - J_s(A, B)$ and its
  symmetric-difference numerator formula.
- `Finset.jaccardSimilarity_nonneg`, `Finset.jaccardSimilarity_le_one`,
  `Finset.jaccardDist_nonneg`, `Finset.jaccardDist_le_one`, `Finset.jaccardSimilarity_comm`,
  `Finset.jaccardDist_comm`, `Finset.jaccardSimilarity_self`, `Finset.jaccardDist_self`,
  `Finset.jaccardDist_eq_zero_iff`, `Finset.jaccardSimilarity_eq_one_iff`,
  `Finset.jaccardSimilarity_eq_zero_iff`, `Finset.jaccardSimilarity_of_subset`,
  `Finset.jaccardDist_of_subset`:
  range bounds, symmetry, separation, disjointness, and subset formulas.
- `Finset.jaccardDist_triangle`: triangle inequality for `Finset.jaccardDist`.
- `Finset.jaccardMetricSpace`, `Finset.jaccardMetricSpace_dist_eq`, `Finset.JaccardSpace`,
  `Finset.toJaccardSpace`, `Finset.ofJaccardSpace`, `Finset.JaccardSpace.instMetricSpace`,
  `Finset.jaccardPseudoMetricSpaceComap`, `Finset.jaccardMetricSpaceComap`:
  bundled metric space on `Finset α`, type synonym `Finset.JaccardSpace α`, and pullback metrics
  along feature maps `φ : Y → Finset α`.
- `Finset.jaccardSimilarity_anti_of_subset`, `Finset.jaccardDist_mono_of_subset`,
  `Finset.one_div_card_union_le_jaccardDist_of_ne`,
  `Finset.jaccardDist_zero_one_pair`, `Finset.jaccardDist_singleton_zero_one`,
  `Finset.jaccardSpace_nontrivial`: monotonicity along nested chains, positive gap separation, and
  concrete nontrivial witnesses on `Finset ℕ`.

## References

* Paul Tarau, *A Gaze into the Internal Logic of Graph Neural Networks, with Logic*,
  arXiv:2208.03093 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section Definitions

variable {α : Type*} [DecidableEq α]

/-- Jaccard similarity index $J_s(A, B)$ of two finite subsets `A, B : Finset α`, taking the value
`1` when `A ∪ B = ∅` and `(A ∩ B).card / (A ∪ B).card` otherwise. -/
noncomputable def jaccardSimilarity (A B : Finset α) : ℝ :=
  if A ∪ B = ∅ then 1 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)

/-- Definitional unfolding of `Finset.jaccardSimilarity`. -/
theorem jaccardSimilarity_def (A B : Finset α) :
    jaccardSimilarity A B =
      if A ∪ B = ∅ then 1 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) :=
  rfl

/-- Jaccard similarity on two empty finite sets equals `1`. -/
theorem jaccardSimilarity_empty_empty : jaccardSimilarity (∅ : Finset α) ∅ = 1 := by
  simp [jaccardSimilarity_def]

/-- When `A ∪ B` is nonempty, `Finset.jaccardSimilarity A B` equals
`(A ∩ B).card / (A ∪ B).card`. -/
@[simp, grind =]
theorem jaccardSimilarity_eq_div_union {A B : Finset α} (h : (A ∪ B).Nonempty) :
    jaccardSimilarity A B = ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := by
  simp [jaccardSimilarity_def, h.ne_empty]

/-- Inclusion-exclusion denominator formula: when `A ∪ B` is nonempty,
`jaccardSimilarity A B = |A ∩ B| / (|A| + |B| - |A ∩ B|)`. -/
theorem jaccardSimilarity_eq_div_card_add_sub {A B : Finset α} (h : (A ∪ B).Nonempty) :
    jaccardSimilarity A B =
      ((A ∩ B).card : ℝ) / ((A.card : ℝ) + (B.card : ℝ) - ((A ∩ B).card : ℝ)) := by
  rw [jaccardSimilarity_eq_div_union h]
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := card_union_add_card_inter A B
  have hreal : ((A ∪ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) - ((A ∩ B).card : ℝ) := by
    have hnat : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [hreal]

/-- Jaccard distance $J_d(A, B) := 1 - J_s(A, B)$ between two finite subsets of `α`. -/
noncomputable def jaccardDist (A B : Finset α) : ℝ :=
  1 - jaccardSimilarity A B

/-- Definitional unfolding of `Finset.jaccardDist`. -/
theorem jaccardDist_def (A B : Finset α) :
    jaccardDist A B = 1 - jaccardSimilarity A B :=
  rfl

/-- Alternative form `jaccardDist A B = 1 - jaccardSimilarity A B`. -/
theorem jaccardDist_eq_one_sub (A B : Finset α) :
    jaccardDist A B = 1 - jaccardSimilarity A B :=
  rfl

/-- Symmetric-difference formula for `Finset.jaccardDist` on nonempty unions:
`jaccardDist A B = (symmDiff A B).card / (A ∪ B).card`. -/
theorem jaccardDist_eq_symmDiff_div {A B : Finset α} (h : (A ∪ B).Nonempty) :
    jaccardDist A B = ((symmDiff A B).card : ℝ) / ((A ∪ B).card : ℝ) := by
  rw [jaccardDist_def, jaccardSimilarity_eq_div_union h]
  have hpos : ((A ∪ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
  have hsum := card_symmDiff_add_two_mul_card_inter A B
  have hunion := card_union_add_card_inter A B
  have hnat : (symmDiff A B).card + (A ∩ B).card = (A ∪ B).card := by omega
  have hreal : ((symmDiff A B).card : ℝ) + ((A ∩ B).card : ℝ) = ((A ∪ B).card : ℝ) := by
    exact_mod_cast hnat
  field_simp [hpos]
  linarith

end Definitions

section BasicProperties

variable {α : Type*} [DecidableEq α]

/-- `Finset.jaccardSimilarity` is always nonnegative. -/
theorem jaccardSimilarity_nonneg (A B : Finset α) : 0 ≤ jaccardSimilarity A B := by
  rw [jaccardSimilarity_def]
  split_ifs
  · exact zero_le_one
  · positivity

/-- `Finset.jaccardSimilarity` is always at most `1`. -/
theorem jaccardSimilarity_le_one (A B : Finset α) : jaccardSimilarity A B ≤ 1 := by
  rw [jaccardSimilarity_def]
  split_ifs with h
  · exact le_rfl
  · have hne : (A ∪ B).Nonempty := ne_empty_iff_nonempty.mp h
    have hpos : (0 : ℝ) < (A ∪ B).card := Nat.cast_pos.mpr hne.card_pos
    have hle : ((A ∩ B).card : ℝ) ≤ (A ∪ B).card := by
      exact_mod_cast card_le_card inter_subset_union
    exact (div_le_one hpos).mpr hle

/-- `Finset.jaccardDist` is always nonnegative. -/
theorem jaccardDist_nonneg (A B : Finset α) : 0 ≤ jaccardDist A B :=
  sub_nonneg.mpr (jaccardSimilarity_le_one A B)

/-- `Finset.jaccardDist` is always at most `1`. -/
theorem jaccardDist_le_one (A B : Finset α) : jaccardDist A B ≤ 1 :=
  sub_le_self 1 (jaccardSimilarity_nonneg A B)

/-- Symmetry of `Finset.jaccardSimilarity`. -/
theorem jaccardSimilarity_comm (A B : Finset α) :
    jaccardSimilarity A B = jaccardSimilarity B A := by
  rw [jaccardSimilarity_def, jaccardSimilarity_def, union_comm A B, inter_comm A B]

/-- Symmetry of `Finset.jaccardDist`. -/
theorem jaccardDist_comm (A B : Finset α) : jaccardDist A B = jaccardDist B A := by
  rw [jaccardDist_def, jaccardDist_def, jaccardSimilarity_comm]

/-- Reflexivity of `Finset.jaccardSimilarity`: `jaccardSimilarity A A = 1`. -/
@[simp, grind =]
theorem jaccardSimilarity_self (A : Finset α) : jaccardSimilarity A A = 1 := by
  rw [jaccardSimilarity_def]
  split_ifs with h
  · rfl
  · simp only [inter_self, union_self]
    have hpos : ((A.card : ℝ)) ≠ 0 := by
      have hne : A.Nonempty := ne_empty_iff_nonempty.mp (by simpa using h)
      exact Nat.cast_ne_zero.mpr hne.card_pos.ne'
    exact div_self hpos

/-- Reflexivity of `Finset.jaccardDist`: `jaccardDist A A = 0`. -/
@[simp, grind =]
theorem jaccardDist_self (A : Finset α) : jaccardDist A A = 0 := by
  rw [jaccardDist_def, jaccardSimilarity_self, sub_self]

/-- Separation of points: `jaccardDist A B = 0 ↔ A = B`. -/
@[simp, grind =]
theorem jaccardDist_eq_zero_iff {A B : Finset α} : jaccardDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ jaccardDist_self A⟩
  by_cases hem : A ∪ B = ∅
  · have hA : A = ∅ := subset_empty.mp (hem ▸ subset_union_left)
    have hB : B = ∅ := subset_empty.mp (hem ▸ subset_union_right)
    exact hA.trans hB.symm
  · have hne : (A ∪ B).Nonempty := ne_empty_iff_nonempty.mp hem
    rw [jaccardDist_eq_symmDiff_div hne] at h
    have hpos : ((A ∪ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hcard0 : (symmDiff A B).card = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp h).resolve_right hpos
    exact symmDiff_eq_bot.mp (card_eq_zero.mp hcard0)

/-- Equality characterization for Jaccard similarity: `jaccardSimilarity A B = 1 ↔ A = B`. -/
@[simp, grind =]
theorem jaccardSimilarity_eq_one_iff {A B : Finset α} : jaccardSimilarity A B = 1 ↔ A = B := by
  rw [← jaccardDist_eq_zero_iff, jaccardDist_def, sub_eq_zero, eq_comm]

/-- Disjointness characterization on nonempty unions: `jaccardSimilarity A B = 0 ↔ Disjoint A B`. -/
theorem jaccardSimilarity_eq_zero_iff {A B : Finset α} (h : (A ∪ B).Nonempty) :
    jaccardSimilarity A B = 0 ↔ Disjoint A B := by
  rw [jaccardSimilarity_eq_div_union h]
  have hpos : ((A ∪ B).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
  rw [div_eq_zero_iff, or_iff_left hpos, Nat.cast_eq_zero, card_eq_zero,
    disjoint_iff_inter_eq_empty]

/-- Disjointness gives Jaccard similarity `0` when at least one set is nonempty. -/
theorem jaccardSimilarity_eq_zero_of_disjoint {A B : Finset α} (h : (A ∪ B).Nonempty)
    (hd : Disjoint A B) : jaccardSimilarity A B = 0 :=
  (jaccardSimilarity_eq_zero_iff h).mpr hd

/-- Disjointness gives Jaccard distance `1` when at least one set is nonempty. -/
theorem jaccardDist_eq_one_of_disjoint {A B : Finset α} (h : (A ∪ B).Nonempty)
    (hd : Disjoint A B) : jaccardDist A B = 1 := by
  rw [jaccardDist_def, jaccardSimilarity_eq_zero_of_disjoint h hd, sub_zero]

/-- If `A ⊆ B` and `B` is nonempty, `jaccardSimilarity A B = A.card / B.card`. -/
theorem jaccardSimilarity_of_subset {A B : Finset α} (hsub : A ⊆ B) (hB : B.Nonempty) :
    jaccardSimilarity A B = (A.card : ℝ) / (B.card : ℝ) := by
  have hunion : A ∪ B = B := union_eq_right.mpr hsub
  have hinter : A ∩ B = A := inter_eq_left.mpr hsub
  have hne : (A ∪ B).Nonempty := by simpa [hunion] using hB
  rw [jaccardSimilarity_eq_div_union hne, hinter, hunion]

/-- If `A ⊆ B` and `B` is nonempty, `jaccardDist A B = (B \ A).card / B.card`. -/
theorem jaccardDist_of_subset {A B : Finset α} (hsub : A ⊆ B) (hB : B.Nonempty) :
    jaccardDist A B = ((B \ A).card : ℝ) / (B.card : ℝ) := by
  rw [jaccardDist_def, jaccardSimilarity_of_subset hsub hB]
  have hpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hcard : (B \ A).card + A.card = B.card := card_sdiff_add_card_eq_card hsub
  have hreal : ((B \ A).card : ℝ) + (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hcard
  field_simp [hpos]
  linarith

end BasicProperties

section TriangleInequality

variable {α : Type*} [DecidableEq α]

private lemma card_sdiff_union_decomp (A B C : Finset α) :
    ((A ∪ B).card : ℝ) =
      ((A \ (B ∪ C)).card : ℝ) + ((B \ (A ∪ C)).card : ℝ) + (((A ∩ B) \ C).card : ℝ) +
      (((B ∩ C) \ A).card : ℝ) + (((A ∩ C) \ B).card : ℝ) + ((A ∩ B ∩ C).card : ℝ) ∧
    ((B ∪ C).card : ℝ) =
      ((B \ (A ∪ C)).card : ℝ) + ((C \ (A ∪ B)).card : ℝ) + (((A ∩ B) \ C).card : ℝ) +
      (((B ∩ C) \ A).card : ℝ) + (((A ∩ C) \ B).card : ℝ) + ((A ∩ B ∩ C).card : ℝ) ∧
    ((A ∪ C).card : ℝ) =
      ((A \ (B ∪ C)).card : ℝ) + ((C \ (A ∪ B)).card : ℝ) + (((A ∩ B) \ C).card : ℝ) +
      (((B ∩ C) \ A).card : ℝ) + (((A ∩ C) \ B).card : ℝ) + ((A ∩ B ∩ C).card : ℝ) ∧
    ((symmDiff A B).card : ℝ) =
      ((A \ (B ∪ C)).card : ℝ) + ((B \ (A ∪ C)).card : ℝ) +
      (((B ∩ C) \ A).card : ℝ) + (((A ∩ C) \ B).card : ℝ) ∧
    ((symmDiff B C).card : ℝ) =
      ((B \ (A ∪ C)).card : ℝ) + ((C \ (A ∪ B)).card : ℝ) +
      (((A ∩ B) \ C).card : ℝ) + (((A ∩ C) \ B).card : ℝ) ∧
    ((symmDiff A C).card : ℝ) =
      ((A \ (B ∪ C)).card : ℝ) + ((C \ (A ∪ B)).card : ℝ) +
      (((A ∩ B) \ C).card : ℝ) + (((B ∩ C) \ A).card : ℝ) := by
  have hpartUnion : ∀ X Y Z : Finset α,
      (X ∪ Y).card = ((X \ (Y ∪ Z)).card + (Y \ (X ∪ Z)).card) +
        (((X ∩ Y) \ Z).card + ((Y ∩ Z) \ X).card) +
        (((X ∩ Z) \ Y).card + (X ∩ Y ∩ Z).card) := by
    intro X Y Z
    have hdisj : ∀ (S T : Finset α), (∀ x, ¬ (x ∈ S ∧ x ∈ T)) → Disjoint S T := fun S T h ↦
      disjoint_left.mpr fun x hxS hxT ↦ h x ⟨hxS, hxT⟩
    have huniv : X ∪ Y =
        (((X \ (Y ∪ Z)) ∪ (Y \ (X ∪ Z))) ∪ (((X ∩ Y) \ Z) ∪ ((Y ∩ Z) \ X))) ∪
        (((X ∩ Z) \ Y) ∪ (X ∩ Y ∩ Z)) := by
      ext x
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    rw [huniv, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
      card_union_of_disjoint, card_union_of_disjoint]
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_sdiff, mem_inter] at hx; tauto
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_sdiff, mem_inter] at hx; tauto
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_sdiff, mem_union] at hx; tauto
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_union, mem_sdiff, mem_inter] at hx; tauto
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_union, mem_sdiff, mem_inter] at hx; tauto
  have hpartSymm : ∀ X Y Z : Finset α,
      (symmDiff X Y).card =
        ((X \ (Y ∪ Z)).card + (Y \ (X ∪ Z)).card) +
        (((Y ∩ Z) \ X).card + ((X ∩ Z) \ Y).card) := by
    intro X Y Z
    have hdisj : ∀ (S T : Finset α), (∀ x, ¬ (x ∈ S ∧ x ∈ T)) → Disjoint S T := fun S T h ↦
      disjoint_left.mpr fun x hxS hxT ↦ h x ⟨hxS, hxT⟩
    have huniv : symmDiff X Y =
        ((X \ (Y ∪ Z)) ∪ (Y \ (X ∪ Z))) ∪ (((Y ∩ Z) \ X) ∪ ((X ∩ Z) \ Y)) := by
      ext x
      simp only [mem_symmDiff, mem_union, mem_sdiff, mem_inter]
      tauto
    rw [huniv, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_sdiff, mem_inter] at hx; tauto
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_sdiff, mem_union] at hx; tauto
    · refine hdisj _ _ fun x hx ↦ ?_
      simp only [mem_union, mem_sdiff, mem_inter] at hx; tauto
  have h1 := hpartUnion A B C
  have h2 := hpartUnion B C A
  have h3 := hpartUnion A C B
  have h4 := hpartSymm A B C
  have h5 := hpartSymm B C A
  have h6 := hpartSymm A C B
  have hAB : (A ∩ B) \ C = (B ∩ A) \ C := by rw [inter_comm A B]
  have hBC : (B ∩ C) \ A = (C ∩ B) \ A := by rw [inter_comm B C]
  have hAC : (A ∩ C) \ B = (C ∩ A) \ B := by rw [inter_comm A C]
  have hABC1 : B ∩ C ∩ A = A ∩ B ∩ C := by ext x; simp only [mem_inter]; tauto
  have hABC2 : A ∩ C ∩ B = A ∩ B ∩ C := by ext x; simp only [mem_inter]; tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (A ∪ B).card = (A \ (B ∪ C)).card + (B \ (A ∪ C)).card + ((A ∩ B) \ C).card +
        ((B ∩ C) \ A).card + ((A ∩ C) \ B).card + (A ∩ B ∩ C).card := by omega
    exact_mod_cast this
  · have : (B ∪ C).card = (B \ (A ∪ C)).card + (C \ (A ∪ B)).card + ((A ∩ B) \ C).card +
        ((B ∩ C) \ A).card + ((A ∩ C) \ B).card + (A ∩ B ∩ C).card := by
      rw [h2, union_comm C A, union_comm B A, hBC, hAC, hAB, hABC1]; omega
    exact_mod_cast this
  · have : (A ∪ C).card = (A \ (B ∪ C)).card + (C \ (A ∪ B)).card + ((A ∩ B) \ C).card +
        ((B ∩ C) \ A).card + ((A ∩ C) \ B).card + (A ∩ B ∩ C).card := by
      rw [h3, union_comm C B, union_comm A B, hAC, hBC, hAB, hABC2]; omega
    exact_mod_cast this
  · have : (symmDiff A B).card = (A \ (B ∪ C)).card + (B \ (A ∪ C)).card +
        ((B ∩ C) \ A).card + ((A ∩ C) \ B).card := by omega
    exact_mod_cast this
  · have : (symmDiff B C).card = (B \ (A ∪ C)).card + (C \ (A ∪ B)).card +
        ((A ∩ B) \ C).card + ((A ∩ C) \ B).card := by
      rw [h5, union_comm C A, union_comm B A, hAB, hAC]; omega
    exact_mod_cast this
  · have : (symmDiff A C).card = (A \ (B ∪ C)).card + (C \ (A ∪ B)).card +
        ((A ∩ B) \ C).card + ((B ∩ C) \ A).card := by
      rw [h6, union_comm C B, union_comm A B, hBC, hAB]; omega
    exact_mod_cast this

/-- Triangle inequality for the Jaccard distance on `Finset α`:
`jaccardDist A C ≤ jaccardDist A B + jaccardDist B C`. -/
theorem jaccardDist_triangle (A B C : Finset α) :
    jaccardDist A C ≤ jaccardDist A B + jaccardDist B C := by
  by_cases hAC : (A ∪ C).Nonempty
  · by_cases hAB : (A ∪ B).Nonempty
    · by_cases hBC : (B ∪ C).Nonempty
      · rw [jaccardDist_eq_symmDiff_div hAC, jaccardDist_eq_symmDiff_div hAB,
          jaccardDist_eq_symmDiff_div hBC]
        have hposAB : (0 : ℝ) < (A ∪ B).card := Nat.cast_pos.mpr hAB.card_pos
        have hposBC : (0 : ℝ) < (B ∪ C).card := Nat.cast_pos.mpr hBC.card_pos
        have hposAC : (0 : ℝ) < (A ∪ C).card := Nat.cast_pos.mpr hAC.card_pos
        rw [← sub_nonneg]
        have hfrac :
            ((symmDiff A B).card : ℝ) / ((A ∪ B).card : ℝ) +
              ((symmDiff B C).card : ℝ) / ((B ∪ C).card : ℝ) -
              ((symmDiff A C).card : ℝ) / ((A ∪ C).card : ℝ) =
            (((symmDiff A B).card : ℝ) * ((B ∪ C).card : ℝ) * ((A ∪ C).card : ℝ) +
              ((symmDiff B C).card : ℝ) * ((A ∪ B).card : ℝ) * ((A ∪ C).card : ℝ) -
              ((symmDiff A C).card : ℝ) * ((A ∪ B).card : ℝ) * ((B ∪ C).card : ℝ)) /
              (((A ∪ B).card : ℝ) * ((B ∪ C).card : ℝ) * ((A ∪ C).card : ℝ)) := by
          field_simp [hposAB.ne', hposBC.ne', hposAC.ne']
        rw [hfrac]
        refine div_nonneg ?_ (by positivity)
        have ⟨hABu, hBCu, hACu, hdAB, hdBC, hdAC⟩ := card_sdiff_union_decomp A B C
        set a : ℝ := ((A \ (B ∪ C)).card : ℝ)
        set b : ℝ := ((B \ (A ∪ C)).card : ℝ)
        set c : ℝ := ((C \ (A ∪ B)).card : ℝ)
        set ab : ℝ := (((A ∩ B) \ C).card : ℝ)
        set bc : ℝ := (((B ∩ C) \ A).card : ℝ)
        set ac : ℝ := (((A ∩ C) \ B).card : ℝ)
        set u : ℝ := ((A ∩ B ∩ C).card : ℝ)
        have ha : 0 ≤ a := Nat.cast_nonneg _
        have hb : 0 ≤ b := Nat.cast_nonneg _
        have hc : 0 ≤ c := Nat.cast_nonneg _
        have hab : 0 ≤ ab := Nat.cast_nonneg _
        have hbc : 0 ≤ bc := Nat.cast_nonneg _
        have hac : 0 ≤ ac := Nat.cast_nonneg _
        have hu : 0 ≤ u := Nat.cast_nonneg _
        set s : ℝ := ab + bc + ac + u
        have hpoly :
            ((symmDiff A B).card : ℝ) * ((B ∪ C).card : ℝ) * ((A ∪ C).card : ℝ) +
              ((symmDiff B C).card : ℝ) * ((A ∪ B).card : ℝ) * ((A ∪ C).card : ℝ) -
              ((symmDiff A C).card : ℝ) * ((A ∪ B).card : ℝ) * ((B ∪ C).card : ℝ) =
            b * ((A ∪ C).card : ℝ) ^ 2 +
              ac * ((A ∪ C).card : ℝ) * (((A ∪ B).card : ℝ) + ((B ∪ C).card : ℝ)) +
              c * bc * (c + s) + a * ab * (a + s) + a * c * (((A ∪ C).card : ℝ) + s) +
              b * (u + ac) * (u + ac + ab + bc) + b ^ 2 * (((A ∪ C).card : ℝ) + u + ac) := by
          rw [hABu, hBCu, hACu, hdAB, hdBC, hdAC]
          ring
        rw [hpoly]
        have hACnn : (0 : ℝ) ≤ ((A ∪ C).card : ℝ) := Nat.cast_nonneg _
        have hABnn : (0 : ℝ) ≤ ((A ∪ B).card : ℝ) := Nat.cast_nonneg _
        have hBCnn : (0 : ℝ) ≤ ((B ∪ C).card : ℝ) := Nat.cast_nonneg _
        positivity
      · rw [not_nonempty_iff_eq_empty] at hBC
        have hB : B = ∅ := subset_empty.mp (hBC ▸ subset_union_left)
        have hC : C = ∅ := subset_empty.mp (hBC ▸ subset_union_right)
        subst hB hC
        simp
    · rw [not_nonempty_iff_eq_empty] at hAB
      have hA : A = ∅ := subset_empty.mp (hAB ▸ subset_union_left)
      have hB : B = ∅ := subset_empty.mp (hAB ▸ subset_union_right)
      subst hA hB
      simp
  · rw [not_nonempty_iff_eq_empty] at hAC
    have hA : A = ∅ := subset_empty.mp (hAC ▸ subset_union_left)
    have hC : C = ∅ := subset_empty.mp (hAC ▸ subset_union_right)
    subst hA hC
    rw [jaccardDist_self]
    exact add_nonneg (jaccardDist_nonneg _ _) (jaccardDist_nonneg _ _)

end TriangleInequality

section MetricSpaceStructure

/-- Bundled `MetricSpace` structure on `Finset α` induced by `Finset.jaccardDist`. -/
@[instance_reducible]
noncomputable def jaccardMetricSpace (α : Type*) [DecidableEq α] : MetricSpace (Finset α) where
  dist := jaccardDist
  dist_self := jaccardDist_self
  dist_comm := jaccardDist_comm
  dist_triangle := jaccardDist_triangle
  eq_of_dist_eq_zero h := jaccardDist_eq_zero_iff.mp h

/-- Definitional evaluation of `dist` in `Finset.jaccardMetricSpace`. -/
theorem jaccardMetricSpace_dist_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    @dist (Finset α) (jaccardMetricSpace α).toDist A B = jaccardDist A B :=
  rfl

/-- Type synonym for `Finset α` carrying `Finset.jaccardDist` as its canonical `MetricSpace`
instance. -/
def JaccardSpace (α : Type*) : Type _ := Finset α

/-- Canonical equivalence from `Finset α` to `JaccardSpace α`. -/
def toJaccardSpace (α : Type*) : Finset α ≃ JaccardSpace α := Equiv.refl _

/-- Canonical equivalence from `JaccardSpace α` to `Finset α`. -/
def ofJaccardSpace (α : Type*) : JaccardSpace α ≃ Finset α := Equiv.refl _

@[simp]
theorem toJaccardSpace_symm_eq (α : Type*) : (toJaccardSpace α).symm = ofJaccardSpace α := rfl

@[simp]
theorem ofJaccardSpace_symm_eq (α : Type*) : (ofJaccardSpace α).symm = toJaccardSpace α := rfl

@[simp, grind =]
theorem toJaccardSpace_ofJaccardSpace (α : Type*) (A : JaccardSpace α) :
    toJaccardSpace α (ofJaccardSpace α A) = A := rfl

@[simp, grind =]
theorem ofJaccardSpace_toJaccardSpace (α : Type*) (A : Finset α) :
    ofJaccardSpace α (toJaccardSpace α A) = A := rfl

/-- `Finset.toJaccardSpace α` is injective. -/
theorem toJaccardSpace_inj (α : Type*) {A B : Finset α} :
    toJaccardSpace α A = toJaccardSpace α B ↔ A = B := Iff.rfl

/-- `Finset.ofJaccardSpace α` is injective. -/
theorem ofJaccardSpace_inj (α : Type*) {A B : JaccardSpace α} :
    ofJaccardSpace α A = ofJaccardSpace α B ↔ A = B := Iff.rfl

namespace JaccardSpace

/-- Canonical `MetricSpace` instance on `Finset.JaccardSpace α` given by `Finset.jaccardDist`. -/
noncomputable instance instMetricSpace (α : Type*) [DecidableEq α] :
    MetricSpace (JaccardSpace α) where
  dist A B := jaccardDist (ofJaccardSpace α A) (ofJaccardSpace α B)
  dist_self A := jaccardDist_self (ofJaccardSpace α A)
  dist_comm A B := jaccardDist_comm (ofJaccardSpace α A) (ofJaccardSpace α B)
  dist_triangle A B C :=
    jaccardDist_triangle (ofJaccardSpace α A) (ofJaccardSpace α B) (ofJaccardSpace α C)
  eq_of_dist_eq_zero h := (ofJaccardSpace_inj α).mp (jaccardDist_eq_zero_iff.mp h)

/-- Distance on `Finset.JaccardSpace α` unfolds to `Finset.jaccardDist`. -/
@[simp, grind =]
theorem dist_eq {α : Type*} [DecidableEq α] (A B : JaccardSpace α) :
    dist A B = jaccardDist (ofJaccardSpace α A) (ofJaccardSpace α B) :=
  rfl

end JaccardSpace

/-- Pullback `PseudoMetricSpace` on any type `Y` along a feature-set map `φ : Y → Finset α`. -/
@[instance_reducible]
noncomputable def jaccardPseudoMetricSpaceComap {Y α : Type*} [DecidableEq α]
    (φ : Y → Finset α) : PseudoMetricSpace Y :=
  PseudoMetricSpace.induced φ (jaccardMetricSpace α).toPseudoMetricSpace

/-- Definitional evaluation of `dist` in `Finset.jaccardPseudoMetricSpaceComap`. -/
theorem jaccardPseudoMetricSpaceComap_dist_eq {Y α : Type*} [DecidableEq α]
    (φ : Y → Finset α) (x y : Y) :
    @dist Y (jaccardPseudoMetricSpaceComap φ).toDist x y = jaccardDist (φ x) (φ y) :=
  rfl

/-- Pullback `MetricSpace` on `Y` along an injective feature-set map `φ : Y → Finset α`. -/
@[instance_reducible]
noncomputable def jaccardMetricSpaceComap {Y α : Type*} [DecidableEq α]
    {φ : Y → Finset α} (hφ : Function.Injective φ) : MetricSpace Y :=
  MetricSpace.induced φ hφ (jaccardMetricSpace α)

/-- Definitional evaluation of `dist` in `Finset.jaccardMetricSpaceComap`. -/
theorem jaccardMetricSpaceComap_dist_eq {Y α : Type*} [DecidableEq α]
    {φ : Y → Finset α} (hφ : Function.Injective φ) (x y : Y) :
    @dist Y (jaccardMetricSpaceComap hφ).toDist x y = jaccardDist (φ x) (φ y) :=
  rfl

end MetricSpaceStructure

section MonotonicityAndWitnesses

variable {α : Type*} [DecidableEq α]

/-- Chain antitonicity of Jaccard similarity: if `A ⊆ B ⊆ C` and `A.Nonempty`, then
`jaccardSimilarity A C ≤ jaccardSimilarity A B`. -/
theorem jaccardSimilarity_anti_of_subset {A B C : Finset α} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hA : A.Nonempty) : jaccardSimilarity A C ≤ jaccardSimilarity A B := by
  have hB : B.Nonempty := hA.mono hAB
  have hC : C.Nonempty := hB.mono hBC
  rw [jaccardSimilarity_of_subset hAB hB, jaccardSimilarity_of_subset (hAB.trans hBC) hC]
  have hle : (B.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast card_le_card hBC
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hBpos hle

/-- Chain monotonicity of Jaccard distance: if `A ⊆ B ⊆ C` and `A.Nonempty`, then
`jaccardDist A B ≤ jaccardDist A C`. -/
theorem jaccardDist_mono_of_subset {A B C : Finset α} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hA : A.Nonempty) : jaccardDist A B ≤ jaccardDist A C := by
  rw [jaccardDist_def, jaccardDist_def]
  linarith [jaccardSimilarity_anti_of_subset hAB hBC hA]

/-- Separation lower bound: distinct sets `A ≠ B` have `jaccardDist A B ≥ 1 / (A ∪ B).card`. -/
theorem one_div_card_union_le_jaccardDist_of_ne {A B : Finset α} (hne : A ≠ B) :
    (1 : ℝ) / ((A ∪ B).card : ℝ) ≤ jaccardDist A B := by
  have hsymm : (symmDiff A B).Nonempty := ne_empty_iff_nonempty.mp (by
    intro h0
    exact hne (symmDiff_eq_bot.mp h0))
  have hunion : (A ∪ B).Nonempty := by
    rcases hsymm with ⟨x, hx⟩
    rcases mem_symmDiff.mp hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
    · exact ⟨x, mem_union_left B hxA⟩
    · exact ⟨x, mem_union_right A hxB⟩
  rw [jaccardDist_eq_symmDiff_div hunion]
  have hpos : (0 : ℝ) < (A ∪ B).card := Nat.cast_pos.mpr hunion.card_pos
  have hcard1 : (1 : ℝ) ≤ (symmDiff A B).card := by exact_mod_cast hsymm.card_pos
  exact div_le_div_of_nonneg_right hcard1 hpos.le

/-- Concrete evaluation on `Finset ℕ`: `jaccardDist {0} {0, 1} = 1 / 2`. -/
theorem jaccardDist_zero_one_pair :
    jaccardDist ({0} : Finset ℕ) {0, 1} = 1 / 2 := by
  have hsub : ({0} : Finset ℕ) ⊆ {0, 1} := by simp
  have hne : ({0, 1} : Finset ℕ).Nonempty := ⟨0, by simp⟩
  rw [jaccardDist_of_subset hsub hne]
  have hdiff : ({0, 1} : Finset ℕ) \ {0} = {1} := by decide
  have hcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  rw [hdiff, hcard, card_singleton]
  norm_num

/-- Concrete evaluation on disjoint singletons in `Finset ℕ`: `jaccardDist {0} {1} = 1`. -/
theorem jaccardDist_singleton_zero_one :
    jaccardDist ({0} : Finset ℕ) {1} = 1 := by
  apply jaccardDist_eq_one_of_disjoint
  · exact ⟨0, by simp⟩
  · decide

omit [DecidableEq α] in
/-- On any nontrivial type `α`, `Finset.JaccardSpace α` is a nontrivial metric space. -/
theorem jaccardSpace_nontrivial [Nontrivial α] : Nontrivial (JaccardSpace α) := by
  classical
  refine ⟨⟨toJaccardSpace α ∅, toJaccardSpace α {Classical.arbitrary α}, fun h ↦ ?_⟩⟩
  have heq := (toJaccardSpace_inj α).mp h
  exact (singleton_nonempty (Classical.arbitrary α)).ne_empty.symm heq

end MonotonicityAndWitnesses

end Finset
