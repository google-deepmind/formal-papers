module

public import PaperLib.Combinatorics.PermutationPattern.SkewSum
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Derangements.Finite

/-!
# Separable Derangements

Theory of fixed-point-free separable permutations (`PatternPerm.IsDerangement` and
`PatternPerm.separableDerangementsOfSize`), bridging `PatternPerm` with Mathlib's `derangements`
and `numDerangements`, establishing closure under inversion, reverse-complement, and direct sums,
computing exact small counts (`0, 1, 2, 7` for `n = 1, 2, 3, 4`) with `perm2413` as a
non-separable derangement witness, and formulating the two open asymptotic conjectures posed by
Dougherty-Bliss, Galván, Polley, and Shuster (2026) and Vatter (2026).

## Main declarations

- **Derangement predicate on `PatternPerm`**: `PatternPerm.IsDerangement`,
  `PatternPerm.isDerangement_def`, `PatternPerm.isDerangement_iff`,
  `PatternPerm.instDecidablePredIsDerangement`, `PatternPerm.isDerangement_inv_iff`,
  `PatternPerm.isDerangement_revComplement_iff`, `PatternPerm.not_isDerangement_perm1`,
  `PatternPerm.two_le_size_of_isDerangement`, `PatternPerm.isDerangement_directSum_iff`.
- **Finite sets of separable derangements**: `PatternPerm.separableDerangementsOfSize`,
  `PatternPerm.separableDerangementsOfSize_def`, `PatternPerm.mem_separableDerangementsOfSize`,
  `PatternPerm.separableDerangementsOfSize_subset`,
  `PatternPerm.separableDerangementsOfSize_zero`, `PatternPerm.separableDerangementsOfSize_one`,
  `PatternPerm.mem_inv_separableDerangementsOfSize_iff`,
  `PatternPerm.mem_revComplement_separableDerangementsOfSize_iff`,
  `PatternPerm.card_separableDerangementsOfSize_le`,
  `PatternPerm.isSeparablePerm_increasingPerm`, `PatternPerm.not_isDerangement_increasingPerm`,
  `PatternPerm.card_separableDerangementsOfSize_lt`,
  `PatternPerm.card_separableDerangementsOfSize_eq_card_perm`,
  `PatternPerm.card_separableDerangementsOfSize_le_numDerangements`.
- **Exact small counts and sharpness witnesses**:
  `PatternPerm.card_separableDerangementsOfSize_one`,
  `PatternPerm.card_separableDerangementsOfSize_two`,
  `PatternPerm.card_separableDerangementsOfSize_three`,
  `PatternPerm.card_separableDerangementsOfSize_four`,
  `PatternPerm.perm2413_isDerangement_and_not_isSeparablePerm`.
- **Open asymptotic conjectures**: `PatternPerm.SeparableDerangementAsympConjecture`,
  `PatternPerm.separableDerangementAsympConjecture_def`,
  `PatternPerm.SeparableDerangementRatioZeroConjecture`,
  `PatternPerm.separableDerangementRatioZeroConjecture_def`,
  `PatternPerm.separableDerangement_ratio_nonneg`,
  `PatternPerm.separableDerangement_ratio_lt_one`,
  `PatternPerm.separableDerangement_ratio_le_one`.

## References

* Robert Dougherty-Bliss, Alejandro B. Galván, Michaela A. Polley, David Shuster, *Enumerating
  separable derangements*, arXiv:2608.27583 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Asymptotics

namespace PatternPerm

/-! ### Derangement predicate on `PatternPerm` -/

section Derangement

/-- A permutation `π : PatternPerm` is a *derangement* when `π.perm` has no fixed points, i.e.,
`π.perm ∈ derangements (Fin π.size)`. -/
@[expose] def IsDerangement (π : PatternPerm) : Prop :=
  π.perm ∈ derangements (Fin π.size)

/-- Definitional unfolding of `PatternPerm.IsDerangement`. -/
theorem isDerangement_def (π : PatternPerm) :
    π.IsDerangement ↔ π.perm ∈ derangements (Fin π.size) := Iff.rfl

/-- A permutation `π` is a derangement iff `π.perm i ≠ i` for every `i : Fin π.size`. -/
theorem isDerangement_iff (π : PatternPerm) :
    π.IsDerangement ↔ ∀ i : Fin π.size, π.perm i ≠ i := Iff.rfl

/-- Computable decidability of `PatternPerm.IsDerangement`. -/
instance instDecidablePredIsDerangement : DecidablePred IsDerangement :=
  fun π ↦ inferInstanceAs (Decidable (∀ i : Fin π.size, π.perm i ≠ i))

/-- Inversion preserves the derangement property: `π⁻¹` is a derangement iff `π` is. -/
@[simp, grind =] theorem isDerangement_inv_iff (π : PatternPerm) :
    π.inv.IsDerangement ↔ π.IsDerangement := by
  rw [isDerangement_iff, isDerangement_iff]
  refine ⟨fun h i heq ↦ h (π.perm i) ?_, fun h i heq ↦ h (π.inv.perm i) ?_⟩
  · exact (perm_inv_apply_perm π i).trans heq.symm
  · exact (perm_apply_perm_inv π i).trans heq.symm

/-- Reverse-complement preserves the derangement property: `πʳᶜ` is a derangement iff `π` is. -/
@[simp, grind =] theorem isDerangement_revComplement_iff (π : PatternPerm) :
    π.revComplement.IsDerangement ↔ π.IsDerangement := by
  rw [isDerangement_iff, isDerangement_iff]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · have hj := h j.rev
    rw [show π.revComplement.perm j.rev = (π.perm j.rev.rev).rev from
      perm_revComplement_apply π j.rev, Fin.rev_rev] at hj
    exact fun heq ↦ hj (congrArg Fin.rev heq)
  · let i' : Fin π.size := i.cast (size_revComplement π)
    rw [show π.revComplement.perm i = (π.perm i'.rev).rev from perm_revComplement_apply π i']
    exact fun heq ↦ h i'.rev (Fin.rev_inj.mp (heq.trans (Fin.rev_rev i').symm))

/-- The unique permutation `1` of size `1` is not a derangement. -/
@[simp] theorem not_isDerangement_perm1 : ¬ perm1.IsDerangement := by decide

/-- Every derangement has size at least `2`. -/
theorem two_le_size_of_isDerangement {π : PatternPerm} (h : π.IsDerangement) : 2 ≤ π.size := by
  by_contra hlt
  have h1 : π.size = 1 := by have := π.size_pos; omega
  exact not_isDerangement_perm1 (eq_perm1_of_size_eq_one h1 ▸ h)

/-- A direct sum `σ ⊕ τ` is a derangement iff both `σ` and `τ` are derangements. -/
@[simp, grind =] theorem isDerangement_directSum_iff (σ τ : PatternPerm) :
    (σ.directSum τ).IsDerangement ↔ σ.IsDerangement ∧ τ.IsDerangement := by
  rw [isDerangement_iff, isDerangement_iff, isDerangement_iff]
  refine ⟨fun h ↦ ⟨fun i heq ↦ ?_, fun j heq ↦ ?_⟩, fun ⟨hσ, hτ⟩ x heq ↦ ?_⟩
  · exact h (Fin.castAdd τ.size i) ((perm_directSum_castAdd σ τ i).trans (congrArg _ heq))
  · exact h (Fin.natAdd σ.size j) ((perm_directSum_natAdd σ τ j).trans (congrArg _ heq))
  · have hval := congrArg Fin.val heq
    rw [val_perm_directSum] at hval
    by_cases hx : x.val < σ.size
    · rw [dite_eq_left hx] at hval
      exact hσ ⟨x.val, hx⟩ (Fin.ext hval)
    · rw [dite_eq_right hx] at hval
      have := x.isLt
      exact hτ ⟨x.val - σ.size, by simp only [size_directSum] at this; omega⟩
        (Fin.ext (by dsimp only; omega))

end Derangement

/-! ### Finite sets of separable derangements -/

section SeparableDerangementsFinset

/-- The finset of separable derangements of size `n` (empty for `n ≤ 1`). -/
@[expose] def separableDerangementsOfSize (n : ℕ) : Finset PatternPerm :=
  (separablePermsOfSize n).filter IsDerangement

/-- Definitional unfolding of `PatternPerm.separableDerangementsOfSize`. -/
theorem separableDerangementsOfSize_def (n : ℕ) :
    separableDerangementsOfSize n = (separablePermsOfSize n).filter IsDerangement := rfl

/-- Membership characterization for `separableDerangementsOfSize n`. -/
@[simp, grind =] theorem mem_separableDerangementsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ separableDerangementsOfSize n ↔ π.size = n ∧ π.IsSeparablePerm ∧ π.IsDerangement := by
  rw [separableDerangementsOfSize_def, Finset.mem_filter, mem_separablePermsOfSize, and_assoc]

/-- Every separable derangement of size `n` is a separable permutation of size `n`. -/
theorem separableDerangementsOfSize_subset (n : ℕ) :
    separableDerangementsOfSize n ⊆ separablePermsOfSize n :=
  Finset.filter_subset _ _

/-- There are no separable derangements of size `0`. -/
@[simp, grind =] theorem separableDerangementsOfSize_zero :
    separableDerangementsOfSize 0 = ∅ := by
  simp [separableDerangementsOfSize_def]

/-- There are no separable derangements of size `1`. -/
@[simp, grind =] theorem separableDerangementsOfSize_one :
    separableDerangementsOfSize 1 = ∅ := by
  ext π
  simp only [mem_separableDerangementsOfSize, Finset.notMem_empty, iff_false]
  rintro ⟨hsz, _, hder⟩
  exact not_isDerangement_perm1 (eq_perm1_of_size_eq_one hsz ▸ hder)

/-- Inversion preserves membership in `separableDerangementsOfSize n`. -/
theorem mem_inv_separableDerangementsOfSize_iff {n : ℕ} {π : PatternPerm} :
    π.inv ∈ separableDerangementsOfSize n ↔ π ∈ separableDerangementsOfSize n := by
  simp only [mem_separableDerangementsOfSize, size_inv, isSeparablePerm_inv_iff,
    isDerangement_inv_iff]

/-- Reverse-complement preserves membership in `separableDerangementsOfSize n`. -/
theorem mem_revComplement_separableDerangementsOfSize_iff {n : ℕ} {π : PatternPerm} :
    π.revComplement ∈ separableDerangementsOfSize n ↔ π ∈ separableDerangementsOfSize n := by
  simp only [mem_separableDerangementsOfSize, size_revComplement,
    isSeparablePerm_revComplement_iff, isDerangement_revComplement_iff]

/-- The number of separable derangements of size `n` is at most the number of separable
permutations of size `n`. -/
theorem card_separableDerangementsOfSize_le (n : ℕ) :
    (separableDerangementsOfSize n).card ≤ (separablePermsOfSize n).card :=
  Finset.card_le_card (separableDerangementsOfSize_subset n)

/-- Every increasing permutation `increasingPerm n hn` is separable. -/
theorem isSeparablePerm_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).IsSeparablePerm := by
  rw [isSeparablePerm_iff, avoids_perm2413_iff, avoids_perm3142_iff]
  refine ⟨fun i j k _ hij hjk _ h ↦ ?_, fun i j _ _ hij _ _ h ↦ ?_⟩
  · have hlt := h.1
    rw [perm_increasingPerm] at hlt
    exact lt_asymm (lt_trans hij hjk) hlt
  · have hlt := lt_trans h.1 h.2.1
    rw [perm_increasingPerm] at hlt
    exact lt_asymm hij hlt

/-- No increasing permutation `increasingPerm n hn` is a derangement. -/
theorem not_isDerangement_increasingPerm (n : ℕ) (hn : 0 < n) :
    ¬ (increasingPerm n hn).IsDerangement := by
  rw [isDerangement_iff]
  intro h
  exact h ⟨0, hn⟩ (by rw [perm_increasingPerm]; rfl)

/-- For every `n > 0`, there are strictly fewer separable derangements than separable
permutations of size `n`. -/
theorem card_separableDerangementsOfSize_lt {n : ℕ} (hn : 0 < n) :
    (separableDerangementsOfSize n).card < (separablePermsOfSize n).card := by
  refine Finset.card_lt_card ⟨separableDerangementsOfSize_subset n, fun hsub ↦ ?_⟩
  have hmem : increasingPerm n hn ∈ separablePermsOfSize n :=
    mem_separablePermsOfSize.mpr ⟨rfl, isSeparablePerm_increasingPerm n hn⟩
  exact not_isDerangement_increasingPerm n hn
    (mem_separableDerangementsOfSize.mp (hsub hmem)).2.2

/-- For `0 < n`, `separableDerangementsOfSize n` has the same cardinality as the finset of
separable derangements in `Equiv.Perm (Fin n)`. -/
theorem card_separableDerangementsOfSize_eq_card_perm {n : ℕ} (hn : 0 < n) :
    (separableDerangementsOfSize n).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ.IsSeparablePerm ∧ σ ∈ derangements (Fin n)).card := by
  refine Finset.card_bij
    (fun π hπ ↦ sizeEquiv n hn ⟨π, (mem_separableDerangementsOfSize.mp hπ).1⟩)
    (fun π hπ ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun σ hσ ↦ ?_)
  · obtain ⟨hsz, hsep, hder⟩ := mem_separableDerangementsOfSize.mp hπ
    cases π with
    | mk m hm p =>
      dsimp only at hsz; subst m
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isSeparablePerm_iff_perm ⟨n, hm, p⟩).mp hsep, hder⟩
  · exact congrArg Subtype.val ((sizeEquiv n hn).injective heq)
  · obtain ⟨hsep, hder⟩ := (Finset.mem_filter.mp hσ).2
    exact ⟨ofPerm hn σ, mem_separableDerangementsOfSize.mpr
      ⟨rfl, (isSeparablePerm_iff_perm _).mpr hsep, hder⟩, rfl⟩

/-- The number of separable derangements of size `n` is at most `numDerangements n`. -/
theorem card_separableDerangementsOfSize_le_numDerangements (n : ℕ) :
    (separableDerangementsOfSize n).card ≤ numDerangements n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [card_separableDerangementsOfSize_eq_card_perm hn,
      ← card_derangements_fin_eq_numDerangements, ← Set.toFinset_card]
    refine Finset.card_le_card fun σ hσ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset] at hσ ⊢
    exact hσ.2

end SeparableDerangementsFinset

/-! ### Exact small evaluations and sharpness witnesses -/

section SmallCountsAndWitnesses

/-- There are `0` separable derangements of size `1`. -/
theorem card_separableDerangementsOfSize_one : (separableDerangementsOfSize 1).card = 0 := by
  simp

/-- There is `1` separable derangement of size `2` (namely `21`). -/
theorem card_separableDerangementsOfSize_two : (separableDerangementsOfSize 2).card = 1 := by
  decide

/-- There are `2` separable derangements of size `3` (namely `231` and `312`). -/
theorem card_separableDerangementsOfSize_three : (separableDerangementsOfSize 3).card = 2 := by
  decide

/-- There are `7` separable derangements of size `4` (all `9` derangements in `S_4` except `2413`
and `3142`). -/
theorem card_separableDerangementsOfSize_four : (separableDerangementsOfSize 4).card = 7 := by
  decide

/-- Sharpness witness: `perm2413` is a derangement that is not separable. -/
theorem perm2413_isDerangement_and_not_isSeparablePerm :
    perm2413.IsDerangement ∧ ¬ perm2413.IsSeparablePerm := by
  decide

end SmallCountsAndWitnesses

/-! ### Open asymptotic conjectures on separable derangements -/

section Conjectures

/-- Open asymptotic conjecture (Dougherty-Bliss, Galván, Polley, and Shuster, 2026; Vatter, 2026):
the number of separable derangements of length `n` is asymptotically equivalent to
`C' * (3 + 2 * √2)^n / n^α` for some constant `C' > 0` and exponent `3/2 < α ≤ 3`. -/
@[expose] def SeparableDerangementAsympConjecture : Prop :=
  ∃ C' : ℝ, 0 < C' ∧ ∃ α : ℝ, (3 / 2 : ℝ) < α ∧ α ≤ 3 ∧
    (fun n : ℕ ↦ ((separableDerangementsOfSize n).card : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ C' * (3 + 2 * Real.sqrt 2) ^ n / (n : ℝ) ^ α)

/-- Definitional unfolding of `PatternPerm.SeparableDerangementAsympConjecture`. -/
theorem separableDerangementAsympConjecture_def :
    SeparableDerangementAsympConjecture ↔
      ∃ C' : ℝ, 0 < C' ∧ ∃ α : ℝ, (3 / 2 : ℝ) < α ∧ α ≤ 3 ∧
        (fun n : ℕ ↦ ((separableDerangementsOfSize n).card : ℝ)) ~[Filter.atTop]
          (fun n : ℕ ↦ C' * (3 + 2 * Real.sqrt 2) ^ n / (n : ℝ) ^ α) :=
  Iff.rfl

/-- Open ratio-zero conjecture (Dougherty-Bliss, Galván, Polley, and Shuster, 2026; Vatter, 2026):
the fraction of separable permutations of length `n` that are derangements tends to `0` as
`n → ∞`. -/
@[expose] def SeparableDerangementRatioZeroConjecture : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦
      ((separableDerangementsOfSize n).card : ℝ) / ((separablePermsOfSize n).card : ℝ))
    Filter.atTop (nhds 0)

/-- Definitional unfolding of `PatternPerm.SeparableDerangementRatioZeroConjecture`. -/
theorem separableDerangementRatioZeroConjecture_def :
    SeparableDerangementRatioZeroConjecture ↔
      Filter.Tendsto
        (fun n : ℕ ↦
          ((separableDerangementsOfSize n).card : ℝ) / ((separablePermsOfSize n).card : ℝ))
        Filter.atTop (nhds 0) :=
  Iff.rfl

/-- For every `n > 0`, the separable derangement ratio is nonnegative. -/
theorem separableDerangement_ratio_nonneg {n : ℕ} (hn : 0 < n) :
    0 ≤ ((separableDerangementsOfSize n).card : ℝ) / ((separablePermsOfSize n).card : ℝ) := by
  have hpos : (0 : ℝ) < ((separablePermsOfSize n).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨increasingPerm n hn,
      mem_separablePermsOfSize.mpr ⟨rfl, isSeparablePerm_increasingPerm n hn⟩⟩)
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)

/-- For every `n > 0`, the separable derangement ratio is strictly less than `1`. -/
theorem separableDerangement_ratio_lt_one {n : ℕ} (hn : 0 < n) :
    ((separableDerangementsOfSize n).card : ℝ) / ((separablePermsOfSize n).card : ℝ) < 1 := by
  have hpos : (0 : ℝ) < ((separablePermsOfSize n).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨increasingPerm n hn,
      mem_separablePermsOfSize.mpr ⟨rfl, isSeparablePerm_increasingPerm n hn⟩⟩)
  rw [div_lt_one hpos]
  exact Nat.cast_lt.mpr (card_separableDerangementsOfSize_lt hn)

/-- For every `n > 0`, the separable derangement ratio is at most `1`. -/
theorem separableDerangement_ratio_le_one {n : ℕ} (hn : 0 < n) :
    ((separableDerangementsOfSize n).card : ℝ) / ((separablePermsOfSize n).card : ℝ) ≤ 1 :=
  le_of_lt (separableDerangement_ratio_lt_one hn)

end Conjectures

end PatternPerm
