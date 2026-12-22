module

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Consecutive Permutation Patterns

Combinatorial and probabilistic theory of consecutive permutation patterns on `Equiv.Perm (Fin n)`:
contiguous window extraction, standardization of windows to `PatternPerm`, local consecutive pattern
occurrence and containment, occurrence counts and distinct consecutive pattern counts, window
uniformity via window-supported permutation symmetries, independence of a window occurrence from
window-invariant statistics (in particular, sums over disjoint windows), and expectations under
`Equiv.Perm.uniformMeasure (Fin n)`.

## Main declarations

- `Equiv.Perm.consecutiveWindow`, `Equiv.Perm.consecutivePatternAt`,
  `Equiv.Perm.HasConsecutivePatternAt`, `Equiv.Perm.ContainsConsecutive`: contiguous window
  extraction, standardization, local occurrence, and consecutive pattern containment with
  computable `Decidable` instances.
- `Equiv.Perm.consecutiveOccurrences`, `Equiv.Perm.consecutiveCount`,
  `Equiv.Perm.distinctConsecutivePatternsOfLength`, `Equiv.Perm.distinctConsecutiveCountOfLength`,
  `Equiv.Perm.distinctConsecutiveCount`: occurrence sets, multiplicity counts, distinct consecutive
  pattern sets and counts, indicator decompositions, and the window-sum and cardinality bounds
  `Equiv.Perm.sum_consecutiveCount_eq_windows`,
  `Equiv.Perm.distinctConsecutiveCountOfLength_le_windows`, and
  `Equiv.Perm.distinctConsecutiveCountOfLength_le_factorial`.
- `Equiv.Perm.embedWindow`, `Equiv.Perm.card_filter_hasConsecutivePatternAt`,
  `Equiv.Perm.uniformMeasure_real_hasConsecutivePatternAt`: window-supported permutation symmetries
  and exact $1 / k!$ marginal window probabilities under `Equiv.Perm.uniformMeasure (Fin n)`.
- `Equiv.Perm.indepFun_hasConsecutivePatternAt_of_invariant`,
  `Equiv.Perm.indepFun_hasConsecutivePatternAt_sum_disjoint`: independence of a local occurrence
  indicator from any window-invariant statistic and from sums over disjoint windows.
- `Equiv.Perm.integral_consecutiveCount_uniformMeasure`,
  `Equiv.Perm.integral_distinctConsecutiveCountOfLength_uniformMeasure`,
  `Equiv.Perm.integral_distinctConsecutiveCount_uniformMeasure`: expected occurrence count and
  expected distinct consecutive pattern counts under `Equiv.Perm.uniformMeasure (Fin n)`.

## References

* Anant Godbole, Hannah Swickheimer, *An Alternative Proof for the Expected Number of Distinct
  Consecutive Patterns in a Random Permutation*, arXiv:2310.14071 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Equiv.Perm

section ConsecutiveWindows

/-- Extract the contiguous window of length `k` starting at position `m` from a permutation
`π : Equiv.Perm (Fin n)`, assuming `m + k ≤ n`. -/
def consecutiveWindow {n k : ℕ} (π : Perm (Fin n)) (m : ℕ) (hm : m + k ≤ n) : Fin k → Fin n :=
  fun i ↦ π ⟨m + i.val, by omega⟩

theorem consecutiveWindow_def {n k : ℕ} (π : Perm (Fin n)) (m : ℕ) (hm : m + k ≤ n) :
    π.consecutiveWindow m hm = fun i ↦ π ⟨m + i.val, by omega⟩ := rfl

@[simp, grind =]
theorem consecutiveWindow_apply {n k : ℕ} (π : Perm (Fin n)) (m : ℕ) (hm : m + k ≤ n)
    (i : Fin k) : π.consecutiveWindow m hm i = π ⟨m + i.val, by omega⟩ := rfl

/-- Every contiguous window extracted from a permutation is injective. -/
theorem consecutiveWindow_injective {n k : ℕ} (π : Perm (Fin n)) (m : ℕ) (hm : m + k ≤ n) :
    Function.Injective (π.consecutiveWindow m hm) := fun i j h ↦ by
  have hval : m + i.val = m + j.val := congrArg Fin.val (π.injective h)
  exact Fin.ext (by omega)

/-- Standardize the length-`k` contiguous window of `π` starting at `m` (with `0 < k` and
`m + k ≤ n`) into a `PatternPerm` of size `k`. -/
def consecutivePatternAt {n k : ℕ} (hk : 0 < k) (π : Perm (Fin n)) (m : ℕ) (hm : m + k ≤ n) :
    PatternPerm :=
  PatternPerm.ofTuple hk (π.consecutiveWindow m hm) (π.consecutiveWindow_injective m hm)

theorem consecutivePatternAt_def {n k : ℕ} (hk : 0 < k) (π : Perm (Fin n)) (m : ℕ)
    (hm : m + k ≤ n) :
    π.consecutivePatternAt hk m hm =
      PatternPerm.ofTuple hk (π.consecutiveWindow m hm) (π.consecutiveWindow_injective m hm) := rfl

@[simp, grind =]
theorem size_consecutivePatternAt {n k : ℕ} (hk : 0 < k) (π : Perm (Fin n)) (m : ℕ)
    (hm : m + k ≤ n) : (π.consecutivePatternAt hk m hm).size = k := rfl

/-- The standardized consecutive pattern `π.consecutivePatternAt hk m hm` is order-isomorphic to
the window `π.consecutiveWindow m hm`. -/
theorem isOrderIsomorphic_consecutivePatternAt {n k : ℕ} (hk : 0 < k) (π : Perm (Fin n))
    (m : ℕ) (hm : m + k ≤ n) :
    IsOrderIsomorphic (π.consecutivePatternAt hk m hm).perm (π.consecutiveWindow m hm) :=
  PatternPerm.isOrderIsomorphic_ofTuple hk (π.consecutiveWindow m hm)
    (π.consecutiveWindow_injective m hm)

/-- `π` has a consecutive occurrence of the pattern `μ : Equiv.Perm (Fin k)` starting at index `m`
when `m + k ≤ n` and the contiguous window `π.consecutiveWindow m hm` is order-isomorphic to `μ`. -/
def HasConsecutivePatternAt {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) (m : ℕ) : Prop :=
  ∃ hm : m + k ≤ n, IsOrderIsomorphic (π.consecutiveWindow m hm) μ

theorem hasConsecutivePatternAt_def {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) (m : ℕ) :
    π.HasConsecutivePatternAt μ m ↔
      ∃ hm : m + k ≤ n, IsOrderIsomorphic (π.consecutiveWindow m hm) μ := Iff.rfl

theorem hasConsecutivePatternAt_iff {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) {m : ℕ}
    (hm : m + k ≤ n) :
    π.HasConsecutivePatternAt μ m ↔ IsOrderIsomorphic (π.consecutiveWindow m hm) μ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hm, h⟩⟩

/-- Computable decidability of `Equiv.Perm.HasConsecutivePatternAt`. -/
instance instDecidableHasConsecutivePatternAt {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k))
    (m : ℕ) : Decidable (π.HasConsecutivePatternAt μ m) :=
  if hm : m + k ≤ n then
    decidable_of_iff (∀ i j : Fin k, π.consecutiveWindow m hm i < π.consecutiveWindow m hm j ↔
      μ i < μ j) (hasConsecutivePatternAt_iff π μ hm).symm
  else
    isFalse fun ⟨h, _⟩ ↦ hm h

/-- For `0 < k` and `m + k ≤ n`, `π` has consecutive pattern `μ` at `m` iff the standardized window
`π.consecutivePatternAt hk m hm` equals `PatternPerm.ofPerm hk μ`. -/
theorem hasConsecutivePatternAt_iff_consecutivePatternAt_eq {n k : ℕ} (hk : 0 < k)
    (π : Perm (Fin n)) (μ : Perm (Fin k)) {m : ℕ} (hm : m + k ≤ n) :
    π.HasConsecutivePatternAt μ m ↔ π.consecutivePatternAt hk m hm = PatternPerm.ofPerm hk μ := by
  rw [hasConsecutivePatternAt_iff π μ hm]
  constructor
  · intro h
    exact (PatternPerm.ofTuple_eq_of_isOrderIsomorphic hk (π.consecutiveWindow_injective m hm)
      rfl h.symm).symm
  · intro h
    have hiso := isOrderIsomorphic_consecutivePatternAt hk π m hm
    intro i j
    have hperm := (PatternPerm.ext_iff.mp h).2
    have hlt : (π.consecutivePatternAt hk m hm).perm i <
        (π.consecutivePatternAt hk m hm).perm j ↔ μ i < μ j := by
      simp only [Fin.lt_def, hperm i, hperm j]
      rfl
    exact (hiso i j).symm.trans hlt

/-- If `n < m + k`, no length-`k` consecutive pattern can occur in `π : Equiv.Perm (Fin n)`
starting at position `m`. -/
theorem not_hasConsecutivePatternAt_of_lt {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k))
    {m : ℕ} (h : n < m + k) : ¬ π.HasConsecutivePatternAt μ m :=
  fun ⟨hm, _⟩ ↦ by omega

/-- A permutation `π` has at most one consecutive pattern of length `k` at a given starting
position `m`. -/
theorem eq_of_hasConsecutivePatternAt {n k : ℕ} {π : Perm (Fin n)} {μ₁ μ₂ : Perm (Fin k)} {m : ℕ}
    (h₁ : π.HasConsecutivePatternAt μ₁ m) (h₂ : π.HasConsecutivePatternAt μ₂ m) : μ₁ = μ₂ := by
  rcases h₁ with ⟨hm, hiso₁⟩
  rcases h₂ with ⟨_, hiso₂⟩
  exact IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm (hiso₁.symm.trans hiso₂)

/-- Whenever `m + k ≤ n`, there is a unique permutation `μ : Equiv.Perm (Fin k)` occurring
consecutively in `π` starting at position `m`. -/
theorem existsUnique_hasConsecutivePatternAt {n k : ℕ} (π : Perm (Fin n)) {m : ℕ}
    (hm : m + k ≤ n) : ∃! μ : Perm (Fin k), π.HasConsecutivePatternAt μ m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, ⟨hm, fun i ↦ Fin.elim0 i⟩, fun μ _ ↦ Subsingleton.elim μ 1⟩
  · refine ⟨(π.consecutivePatternAt hk m hm).perm, ?_, fun μ hμ ↦
      eq_of_hasConsecutivePatternAt hμ ?_⟩
    · exact (hasConsecutivePatternAt_iff π _ hm).mpr
        (isOrderIsomorphic_consecutivePatternAt hk π m hm).symm
    · exact (hasConsecutivePatternAt_iff π _ hm).mpr
        (isOrderIsomorphic_consecutivePatternAt hk π m hm).symm

/-- `π` contains `μ` as a consecutive pattern if `μ` occurs at some starting position `m`. -/
def ContainsConsecutive {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) : Prop :=
  ∃ m : ℕ, π.HasConsecutivePatternAt μ m

theorem containsConsecutive_def {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) :
    π.ContainsConsecutive μ ↔ ∃ m : ℕ, π.HasConsecutivePatternAt μ m := Iff.rfl

/-- Consecutive pattern containment is equivalent to occurrence at some starting index in
`Fin (n + 1 - k)`. -/
theorem containsConsecutive_iff_exists_fin {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) :
    π.ContainsConsecutive μ ↔ ∃ m : Fin (n + 1 - k), π.HasConsecutivePatternAt μ m.val := by
  constructor
  · rintro ⟨m, hm, hiso⟩
    exact ⟨⟨m, by omega⟩, hm, hiso⟩
  · rintro ⟨m, h⟩
    exact ⟨m.val, h⟩

/-- Computable decidability of `Equiv.Perm.ContainsConsecutive`. -/
instance instDecidableContainsConsecutive {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) :
    Decidable (π.ContainsConsecutive μ) :=
  decidable_of_iff (∃ m : Fin (n + 1 - k), π.HasConsecutivePatternAt μ m.val)
    (containsConsecutive_iff_exists_fin π μ).symm

/-- Any local consecutive occurrence of `μ` in `π` witnesses `π.ContainsConsecutive μ`. -/
theorem containsConsecutive_of_hasConsecutivePatternAt {n k : ℕ} {π : Perm (Fin n)}
    {μ : Perm (Fin k)} {m : ℕ} (h : π.HasConsecutivePatternAt μ m) : π.ContainsConsecutive μ :=
  ⟨m, h⟩

end ConsecutiveWindows

section ConsecutiveCounts

/-- The finset of starting positions `m : Fin (n + 1 - k)` where `μ` occurs consecutively in `π`. -/
def consecutiveOccurrences {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) :
    Finset (Fin (n + 1 - k)) :=
  Finset.univ.filter fun m ↦ π.HasConsecutivePatternAt μ m.val

theorem consecutiveOccurrences_def {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) :
    π.consecutiveOccurrences μ =
      Finset.univ.filter fun m ↦ π.HasConsecutivePatternAt μ m.val := rfl

@[simp, grind =]
theorem mem_consecutiveOccurrences {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k))
    (m : Fin (n + 1 - k)) :
    m ∈ π.consecutiveOccurrences μ ↔ π.HasConsecutivePatternAt μ m.val := by
  simp [consecutiveOccurrences_def]

/-- The number of consecutive occurrences of `μ` in `π`. -/
def consecutiveCount {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) : ℕ :=
  (π.consecutiveOccurrences μ).card

theorem consecutiveCount_def {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) :
    π.consecutiveCount μ = (π.consecutiveOccurrences μ).card := rfl

/-- `π` has a positive number of consecutive occurrences of `μ` iff `π.ContainsConsecutive μ`. -/
theorem consecutiveCount_pos_iff_containsConsecutive {n k : ℕ} (π : Perm (Fin n))
    (μ : Perm (Fin k)) : 0 < π.consecutiveCount μ ↔ π.ContainsConsecutive μ := by
  rw [consecutiveCount_def, Finset.card_pos, containsConsecutive_iff_exists_fin]
  simp [Finset.Nonempty]

/-- `1 ≤ π.consecutiveCount μ` iff `π.ContainsConsecutive μ`. -/
theorem one_le_consecutiveCount_iff_containsConsecutive {n k : ℕ} (π : Perm (Fin n))
    (μ : Perm (Fin k)) : 1 ≤ π.consecutiveCount μ ↔ π.ContainsConsecutive μ :=
  consecutiveCount_pos_iff_containsConsecutive π μ

/-- Indicator-sum representation of `π.consecutiveCount μ`. -/
theorem consecutiveCount_eq_sum_indicator {n k : ℕ} (π : Perm (Fin n)) (μ : Perm (Fin k)) :
    π.consecutiveCount μ =
      ∑ m : Fin (n + 1 - k),
        ({σ : Perm (Fin n) | σ.HasConsecutivePatternAt μ m.val}).indicator (fun _ ↦ (1 : ℕ)) π := by
  rw [consecutiveCount_def, consecutiveOccurrences_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : π.HasConsecutivePatternAt μ m.val <;> simp [h]

/-- The finset of distinct consecutive patterns of length `k` occurring in `π`. -/
def distinctConsecutivePatternsOfLength {n : ℕ} (k : ℕ) (π : Perm (Fin n)) :
    Finset (Perm (Fin k)) :=
  Finset.univ.filter fun μ ↦ π.ContainsConsecutive μ

theorem distinctConsecutivePatternsOfLength_def {n : ℕ} (k : ℕ) (π : Perm (Fin n)) :
    π.distinctConsecutivePatternsOfLength k =
      Finset.univ.filter fun μ ↦ π.ContainsConsecutive μ := rfl

@[simp, grind =]
theorem mem_distinctConsecutivePatternsOfLength {n : ℕ} (k : ℕ) (π : Perm (Fin n))
    (μ : Perm (Fin k)) :
    μ ∈ π.distinctConsecutivePatternsOfLength k ↔ π.ContainsConsecutive μ := by
  simp [distinctConsecutivePatternsOfLength_def]

/-- The number of distinct consecutive patterns of length `k` occurring in `π`. -/
def distinctConsecutiveCountOfLength {n : ℕ} (k : ℕ) (π : Perm (Fin n)) : ℕ :=
  (π.distinctConsecutivePatternsOfLength k).card

theorem distinctConsecutiveCountOfLength_def {n : ℕ} (k : ℕ) (π : Perm (Fin n)) :
    π.distinctConsecutiveCountOfLength k = (π.distinctConsecutivePatternsOfLength k).card := rfl

/-- Indicator-sum representation of `π.distinctConsecutiveCountOfLength k`. -/
theorem distinctConsecutiveCountOfLength_eq_sum_indicator {n : ℕ} (k : ℕ) (π : Perm (Fin n)) :
    π.distinctConsecutiveCountOfLength k =
      ∑ μ : Perm (Fin k),
        ({σ : Perm (Fin n) | σ.ContainsConsecutive μ}).indicator (fun _ ↦ (1 : ℕ)) π := by
  rw [distinctConsecutiveCountOfLength_def, distinctConsecutivePatternsOfLength_def,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases h : π.ContainsConsecutive μ <;> simp [h]

/-- Summing `π.consecutiveCount μ` over all length-`k` patterns `μ` equals the number of
length-`k` windows `n + 1 - k`. -/
theorem sum_consecutiveCount_eq_windows {n : ℕ} (k : ℕ) (π : Perm (Fin n)) :
    ∑ μ : Perm (Fin k), π.consecutiveCount μ = n + 1 - k := by
  simp_rw [consecutiveCount_def, consecutiveOccurrences_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin (n + 1 - k),
      (∑ μ : Perm (Fin k), if π.HasConsecutivePatternAt μ m.val then 1 else 0) = 1 := by
    intro m
    have hm : m.val + k ≤ n := by omega
    obtain ⟨μ₀, hμ₀, huniq⟩ := existsUnique_hasConsecutivePatternAt π hm
    rw [Finset.sum_eq_single μ₀]
    · simp [hμ₀]
    · intro μ _ hne
      simp [show ¬ π.HasConsecutivePatternAt μ m.val from fun h ↦ hne (huniq μ h)]
    · intro h
      exact absurd (Finset.mem_univ μ₀) h
  simp [hinner]

/-- A permutation of length `n` contains at most `n + 1 - k` distinct consecutive patterns of
length `k`. -/
theorem distinctConsecutiveCountOfLength_le_windows {n : ℕ} (k : ℕ) (π : Perm (Fin n)) :
    π.distinctConsecutiveCountOfLength k ≤ n + 1 - k := by
  rw [← sum_consecutiveCount_eq_windows k π, distinctConsecutiveCountOfLength_def]
  calc
    (π.distinctConsecutivePatternsOfLength k).card
      = ∑ _μ ∈ π.distinctConsecutivePatternsOfLength k, 1 := by simp
    _ ≤ ∑ μ ∈ π.distinctConsecutivePatternsOfLength k, π.consecutiveCount μ :=
      Finset.sum_le_sum fun μ hμ ↦
        (one_le_consecutiveCount_iff_containsConsecutive π μ).mpr
          ((mem_distinctConsecutivePatternsOfLength k π μ).mp hμ)
    _ ≤ ∑ μ : Perm (Fin k), π.consecutiveCount μ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- A permutation of length `n` contains at most `k!` distinct consecutive patterns of length
`k`. -/
theorem distinctConsecutiveCountOfLength_le_factorial {n : ℕ} (k : ℕ) (π : Perm (Fin n)) :
    π.distinctConsecutiveCountOfLength k ≤ k.factorial := by
  rw [distinctConsecutiveCountOfLength_def, distinctConsecutivePatternsOfLength_def]
  exact (Finset.card_filter_le _ _).trans_eq (by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin])

/-- The total number of distinct nonempty consecutive patterns occurring in `π : Perm (Fin n)`,
summed over lengths `k ∈ {1, ..., n}`. -/
def distinctConsecutiveCount {n : ℕ} (π : Perm (Fin n)) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, π.distinctConsecutiveCountOfLength k

theorem distinctConsecutiveCount_def {n : ℕ} (π : Perm (Fin n)) :
    π.distinctConsecutiveCount =
      ∑ k ∈ Finset.Icc 1 n, π.distinctConsecutiveCountOfLength k := rfl

end ConsecutiveCounts

section WindowSymmetryAndProbability

/-- Embed a permutation `τ : Equiv.Perm (Fin k)` into `Equiv.Perm (Fin n)` supported on the
contiguous window `[m, m + k)`, fixing all indices outside `[m, m + k)`. -/
def embedWindow {n k : ℕ} (m : ℕ) (hm : m + k ≤ n) (τ : Perm (Fin k)) : Perm (Fin n) where
  toFun x :=
    if h : m ≤ x.val ∧ x.val < m + k then
      ⟨m + (τ ⟨x.val - m, by omega⟩).val, by omega⟩
    else x
  invFun x :=
    if h : m ≤ x.val ∧ x.val < m + k then
      ⟨m + (τ.symm ⟨x.val - m, by omega⟩).val, by omega⟩
    else x
  left_inv x := by
    dsimp only
    by_cases h : m ≤ x.val ∧ x.val < m + k
    · have h' : m ≤ m + (τ ⟨x.val - m, by omega⟩).val ∧
          m + (τ ⟨x.val - m, by omega⟩).val < m + k := by omega
      rw [dite_eq_left h, dite_eq_left h']
      refine Fin.ext ?_
      dsimp only
      have hidx : (⟨m + (τ ⟨x.val - m, by omega⟩).val - m, by omega⟩ : Fin k) =
          τ ⟨x.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, Equiv.symm_apply_apply]
      dsimp
      omega
    · rw [dite_eq_right h, dite_eq_right h]
  right_inv x := by
    dsimp only
    by_cases h : m ≤ x.val ∧ x.val < m + k
    · have h' : m ≤ m + (τ.symm ⟨x.val - m, by omega⟩).val ∧
          m + (τ.symm ⟨x.val - m, by omega⟩).val < m + k := by omega
      rw [dite_eq_left h, dite_eq_left h']
      refine Fin.ext ?_
      dsimp only
      have hidx : (⟨m + (τ.symm ⟨x.val - m, by omega⟩).val - m, by omega⟩ : Fin k) =
          τ.symm ⟨x.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, Equiv.apply_symm_apply]
      dsimp
      omega
    · rw [dite_eq_right h, dite_eq_right h]

@[simp, grind =]
theorem embedWindow_apply_add {n k : ℕ} (m : ℕ) (hm : m + k ≤ n) (τ : Perm (Fin k)) (i : Fin k) :
    embedWindow m hm τ ⟨m + i.val, by omega⟩ = ⟨m + (τ i).val, by omega⟩ := by
  have h : m ≤ m + i.val ∧ m + i.val < m + k := by omega
  change (if h' : m ≤ m + i.val ∧ m + i.val < m + k then
      (⟨m + (τ ⟨m + i.val - m, by omega⟩).val, by omega⟩ : Fin n)
    else ⟨m + i.val, by omega⟩) = ⟨m + (τ i).val, by omega⟩
  rw [dite_eq_left h]
  refine Fin.ext ?_
  dsimp only
  have hidx : (⟨m + i.val - m, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- `embedWindow m hm τ` fixes every position strictly before `m` or at least `m + k`. -/
theorem embedWindow_apply_of_not_mem {n k : ℕ} (m : ℕ) (hm : m + k ≤ n) (τ : Perm (Fin k))
    {x : Fin n} (hx : x.val < m ∨ m + k ≤ x.val) : embedWindow m hm τ x = x := by
  have h : ¬ (m ≤ x.val ∧ x.val < m + k) := by omega
  simp [embedWindow, h]

@[simp, grind =]
theorem embedWindow_one {n k : ℕ} (m : ℕ) (hm : m + k ≤ n) :
    embedWindow m hm (1 : Perm (Fin k)) = 1 := by
  ext x
  by_cases h : m ≤ x.val ∧ x.val < m + k
  · change (if h' : m ≤ x.val ∧ x.val < m + k then
        (⟨m + ((1 : Perm (Fin k)) ⟨x.val - m, by omega⟩).val, by omega⟩ : Fin n)
      else x).val = x.val
    rw [dite_eq_left h]
    dsimp only [Perm.coe_one, id_eq]
    omega
  · simp [embedWindow, h]

/-- `embedWindow m hm` is multiplicative: `embedWindow m hm (τ₁ * τ₂) = embedWindow m hm τ₁ *
embedWindow m hm τ₂`. -/
theorem embedWindow_mul {n k : ℕ} (m : ℕ) (hm : m + k ≤ n) (τ₁ τ₂ : Perm (Fin k)) :
    embedWindow m hm (τ₁ * τ₂) = embedWindow m hm τ₁ * embedWindow m hm τ₂ := by
  ext x
  by_cases h : m ≤ x.val ∧ x.val < m + k
  · let i : Fin k := ⟨x.val - m, by omega⟩
    have hx : x = ⟨m + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hx, Perm.mul_apply, embedWindow_apply_add, embedWindow_apply_add, embedWindow_apply_add]
    rfl
  · have hx : x.val < m ∨ m + k ≤ x.val := by omega
    rw [Perm.mul_apply, embedWindow_apply_of_not_mem m hm τ₂ hx,
      embedWindow_apply_of_not_mem m hm τ₁ hx, embedWindow_apply_of_not_mem m hm (τ₁ * τ₂) hx]

/-- Right-multiplying `π` by `embedWindow m hm τ` permutes its `m`-th window by `τ`. -/
theorem consecutiveWindow_mul_embedWindow {n k : ℕ} (π : Perm (Fin n)) (m : ℕ) (hm : m + k ≤ n)
    (τ : Perm (Fin k)) :
    (π * embedWindow m hm τ).consecutiveWindow m hm = π.consecutiveWindow m hm ∘ τ := by
  ext i
  simp [consecutiveWindow_apply, Perm.mul_apply, embedWindow_apply_add]

/-- Right-multiplying `π` by `embedWindow m hm τ` transports the consecutive pattern at `m` by
right-multiplication by `τ`. -/
theorem hasConsecutivePatternAt_mul_embedWindow_iff {n k : ℕ} (π : Perm (Fin n))
    (μ τ : Perm (Fin k)) (m : ℕ) (hm : m + k ≤ n) :
    (π * embedWindow m hm τ).HasConsecutivePatternAt (μ * τ) m ↔
      π.HasConsecutivePatternAt μ m := by
  rw [hasConsecutivePatternAt_iff _ _ hm, hasConsecutivePatternAt_iff _ _ hm,
    consecutiveWindow_mul_embedWindow]
  constructor
  · intro h i j
    simpa [Perm.mul_apply] using h (τ.symm i) (τ.symm j)
  · intro h i j
    simpa [Perm.mul_apply] using h (τ i) (τ j)

/-- Any finset `S` of permutations invariant under right-multiplication by `embedWindow m hm τ` is
partitioned into `k!` equinumerous fibers according to the consecutive pattern at `m`. -/
theorem card_filter_hasConsecutivePatternAt_of_invariant {n k m : ℕ} (hm : m + k ≤ n)
    (μ : Perm (Fin k)) (S : Finset (Perm (Fin n)))
    (hS : ∀ π ∈ S, ∀ τ : Perm (Fin k), π * embedWindow m hm τ ∈ S) :
    (S.filter fun π ↦ π.HasConsecutivePatternAt μ m).card * k.factorial = S.card := by
  have hfib_eq : ∀ ν : Perm (Fin k),
      (S.filter fun π ↦ π.HasConsecutivePatternAt ν m).card =
        (S.filter fun π ↦ π.HasConsecutivePatternAt μ m).card := by
    intro ν
    refine Finset.card_bij (fun π _ ↦ π * embedWindow m hm (ν⁻¹ * μ)) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨hS π hπ.1 _, ?_⟩
      simpa [mul_assoc] using
        (hasConsecutivePatternAt_mul_embedWindow_iff π ν (ν⁻¹ * μ) m hm).mpr hπ.2
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨σ * embedWindow m hm (μ⁻¹ * ν), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hS σ hσ.1 _, ?_⟩
        simpa [mul_assoc] using
          (hasConsecutivePatternAt_mul_embedWindow_iff σ μ (μ⁻¹ * ν) m hm).mpr hσ.2
      · rw [mul_assoc, ← embedWindow_mul]
        have hmul : (μ⁻¹ * ν) * (ν⁻¹ * μ) = 1 := by group
        rw [hmul, embedWindow_one, mul_one]
  have hpart :
      S = Finset.univ.biUnion (fun ν : Perm (Fin k) ↦
        S.filter fun π ↦ π.HasConsecutivePatternAt ν m) := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hπ
      obtain ⟨ν, hν, _⟩ := existsUnique_hasConsecutivePatternAt π hm
      exact ⟨ν, hπ, hν⟩
    · rintro ⟨_, hπ, _⟩
      exact hπ
  have hdisj : (_root_.Set.univ : _root_.Set (Perm (Fin k))).PairwiseDisjoint
      (fun ν ↦ S.filter fun π ↦ π.HasConsecutivePatternAt ν m) := by
    intro ν₁ _ ν₂ _ hne
    refine Finset.disjoint_left.mpr fun π h₁ h₂ ↦ hne ?_
    exact eq_of_hasConsecutivePatternAt (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  calc
    (S.filter fun π ↦ π.HasConsecutivePatternAt μ m).card * k.factorial
      = k.factorial * (S.filter fun π ↦ π.HasConsecutivePatternAt μ m).card := mul_comm _ _
    _ = ∑ _ν : Perm (Fin k), (S.filter fun π ↦ π.HasConsecutivePatternAt μ m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    _ = ∑ ν : Perm (Fin k), (S.filter fun π ↦ π.HasConsecutivePatternAt ν m).card :=
      Finset.sum_congr rfl fun ν _ ↦ (hfib_eq ν).symm
    _ = (Finset.univ.biUnion fun ν : Perm (Fin k) ↦
          S.filter fun π ↦ π.HasConsecutivePatternAt ν m).card :=
      (Finset.card_biUnion (by simpa using hdisj)).symm
    _ = S.card := congrArg Finset.card hpart.symm

/-- Exactly `n! / k!` permutations in `Equiv.Perm (Fin n)` exhibit a given consecutive pattern `μ`
of length `k` at position `m` (assuming `m + k ≤ n`). -/
theorem card_filter_hasConsecutivePatternAt (n k m : ℕ) (hm : m + k ≤ n) (μ : Perm (Fin k)) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ π.HasConsecutivePatternAt μ m).card *
      k.factorial = n.factorial := by
  have h := card_filter_hasConsecutivePatternAt_of_invariant hm μ Finset.univ
    (fun _ _ _ ↦ Finset.mem_univ _)
  simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h

/-- Window uniformity: under `Equiv.Perm.uniformMeasure (Fin n)`, any length-`k` pattern `μ` occurs
consecutively at any valid starting position `m` (`m + k ≤ n`) with probability `1 / k!`. -/
theorem uniformMeasure_real_hasConsecutivePatternAt (n k m : ℕ) (hm : m + k ≤ n)
    (μ : Perm (Fin k)) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure (Fin n)).real {π | π.HasConsecutivePatternAt μ m} = 1 / (k.factorial : ℝ) := by
  rw [uniformMeasure_real_setOf, Fintype.card_fin]
  have hcard :
      ((Finset.univ.filter fun π : Perm (Fin n) ↦ π.HasConsecutivePatternAt μ m).card : ℝ) *
        (k.factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast card_filter_hasConsecutivePatternAt n k m hm μ
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_div_iff hn hk, one_mul, hcard]

private lemma uniformMeasure_finset_eq {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (S : Finset (Perm (Fin n))) :
    uniformMeasure (Fin n) (S : _root_.Set (Perm (Fin n))) =
      (S.card : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
  have hcoe : (S : _root_.Set (Perm (Fin n))) =
      ⋃ x ∈ S, ({x} : _root_.Set (Perm (Fin n))) := by
    ext x
    simp
  rw [hcoe, measure_biUnion_finset]
  · simp [uniformMeasure_singleton, div_eq_mul_inv]
  · intro x _ y _ hxy
    exact _root_.Set.disjoint_singleton.mpr hxy
  · intro x _
    exact measurableSet_singleton x

/-- Independence from window-invariant statistics: if `g : Equiv.Perm (Fin n) → β` is invariant
under right-multiplication by `embedWindow m hm τ` for all `τ : Equiv.Perm (Fin k)`, then the
occurrence indicator of `μ` at window `m` is independent of `g` under
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem indepFun_hasConsecutivePatternAt_of_invariant {n k m : ℕ} (hm : m + k ≤ n)
    (μ : Perm (Fin k)) {β : Type*} [MeasurableSpace β] [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (g : Perm (Fin n) → β)
    (hg : ∀ π : Perm (Fin n), ∀ τ : Perm (Fin k), g (π * embedWindow m hm τ) = g π) :
    IndepFun
      (({π : Perm (Fin n) | π.HasConsecutivePatternAt μ m}).indicator (fun _ ↦ (1 : ℕ)))
      g (uniformMeasure (Fin n)) := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  let E : _root_.Set (Perm (Fin n)) := {π | π.HasConsecutivePatternAt μ m}
  let I : Perm (Fin n) → ℕ := E.indicator (fun _ ↦ (1 : ℕ))
  let T : Finset (Perm (Fin n)) := Finset.univ.filter fun π ↦ g π ∈ t
  have hT_coe : g ⁻¹' t = (T : _root_.Set (Perm (Fin n))) := by
    ext π
    simp [T]
  have hT_inv : ∀ π ∈ T, ∀ τ : Perm (Fin k), π * embedWindow m hm τ ∈ T := by
    intro π hπ τ
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rwa [hg π τ]
  have hE_eq : uniformMeasure (Fin n) E = (1 : ℝ≥0∞) / (k.factorial : ℝ≥0∞) := by
    have hE_coe : E = ((Finset.univ.filter fun π : Perm (Fin n) ↦
        π.HasConsecutivePatternAt μ m : Finset (Perm (Fin n))) : _root_.Set (Perm (Fin n))) := by
      ext π
      simp [E]
    rw [hE_coe, uniformMeasure_finset_eq]
    have hk0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkt : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hn0 : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnt : (n.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcard :
        ((Finset.univ.filter fun π : Perm (Fin n) ↦ π.HasConsecutivePatternAt μ m).card : ℝ≥0∞) *
          (k.factorial : ℝ≥0∞) = (n.factorial : ℝ≥0∞) := by
      exact_mod_cast card_filter_hasConsecutivePatternAt n k m hm μ
    rw [ENNReal.div_eq_div_iff hk0 hkt hn0 hnt, mul_one, mul_comm, hcard]
  have hET : uniformMeasure (Fin n) (E ∩ g ⁻¹' t) =
      uniformMeasure (Fin n) E * uniformMeasure (Fin n) (g ⁻¹' t) := by
    have hcoe : E ∩ g ⁻¹' t =
        ((T.filter fun π ↦ π.HasConsecutivePatternAt μ m : Finset (Perm (Fin n))) :
          _root_.Set (Perm (Fin n))) := by
      ext π
      simp [E, T, and_comm]
    rw [hcoe, hT_coe, uniformMeasure_finset_eq, uniformMeasure_finset_eq, hE_eq]
    have hk0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkt : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcard :
        ((T.filter fun π ↦ π.HasConsecutivePatternAt μ m).card : ℝ≥0∞) *
          (k.factorial : ℝ≥0∞) = (T.card : ℝ≥0∞) := by
      exact_mod_cast card_filter_hasConsecutivePatternAt_of_invariant hm μ T hT_inv
    rw [← ENNReal.mul_left_inj hk0 hkt]
    calc
      ((T.filter fun π ↦ π.HasConsecutivePatternAt μ m).card : ℝ≥0∞) / (n.factorial : ℝ≥0∞) *
          (k.factorial : ℝ≥0∞)
        = (((T.filter fun π ↦ π.HasConsecutivePatternAt μ m).card : ℝ≥0∞) *
            (k.factorial : ℝ≥0∞)) / (n.factorial : ℝ≥0∞) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
      _ = (T.card : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by rw [hcard]
      _ = (1 : ℝ≥0∞) / (k.factorial : ℝ≥0∞) * ((T.card : ℝ≥0∞) / (n.factorial : ℝ≥0∞)) *
            (k.factorial : ℝ≥0∞) := by
          rw [mul_right_comm, one_div, ENNReal.inv_mul_cancel hk0 hkt, one_mul]
  by_cases h1 : (1 : ℕ) ∈ s <;> by_cases h0 : (0 : ℕ) ∈ s
  · have hpre : I ⁻¹' s = _root_.Set.univ := by
      ext π
      by_cases hπ : π ∈ E <;> simp [I, hπ, h1, h0]
    rw [hpre, _root_.Set.univ_inter, measure_univ, one_mul]
  · have hpre : I ⁻¹' s = E := by
      ext π
      by_cases hπ : π ∈ E <;> simp [I, hπ, h1, h0]
    rw [hpre, hET]
  · have hpre : I ⁻¹' s = Eᶜ := by
      ext π
      by_cases hπ : π ∈ E <;> simp [I, hπ, h1, h0]
    rw [hpre]
    have hE_meas : MeasurableSet E := (_root_.Set.toFinite E).measurableSet
    have hT_meas : MeasurableSet (g ⁻¹' t) := (_root_.Set.toFinite (g ⁻¹' t)).measurableSet
    have hfinE : uniformMeasure (Fin n) E ≠ ⊤ := measure_ne_top _ _
    have hfinET : uniformMeasure (Fin n) (E ∩ g ⁻¹' t) ≠ ⊤ := measure_ne_top _ _
    have hdisj : _root_.Disjoint (Eᶜ ∩ g ⁻¹' t) (E ∩ g ⁻¹' t) :=
      _root_.Set.disjoint_left.mpr fun _ ⟨hEc, _⟩ ⟨hE, _⟩ ↦ hEc hE
    have hsum1 : uniformMeasure (Fin n) (Eᶜ ∩ g ⁻¹' t) + uniformMeasure (Fin n) (E ∩ g ⁻¹' t) =
        uniformMeasure (Fin n) (g ⁻¹' t) := by
      rw [← measure_union hdisj (hE_meas.inter hT_meas), ← _root_.Set.union_inter_distrib_right,
        _root_.Set.compl_union_self, _root_.Set.univ_inter]
    have hsum2 : uniformMeasure (Fin n) Eᶜ * uniformMeasure (Fin n) (g ⁻¹' t) +
        uniformMeasure (Fin n) (E ∩ g ⁻¹' t) = uniformMeasure (Fin n) (g ⁻¹' t) := by
      rw [hET, ← add_mul, measure_compl hE_meas hfinE, measure_univ,
        tsub_add_cancel_of_le (prob_le_one (μ := uniformMeasure (Fin n))), one_mul]
    have hsum := hsum1.trans hsum2.symm
    rw [add_comm (uniformMeasure (Fin n) (Eᶜ ∩ g ⁻¹' t)),
      add_comm (uniformMeasure (Fin n) Eᶜ * uniformMeasure (Fin n) (g ⁻¹' t))] at hsum
    exact (ENNReal.add_right_inj hfinET).mp hsum
  · have hpre : I ⁻¹' s = ∅ := by
      ext π
      by_cases hπ : π ∈ E <;> simp [I, hπ, h1, h0]
    rw [hpre, _root_.Set.empty_inter, measure_empty, zero_mul]

/-- Disjoint window independence: the occurrence indicator of `μ` at window `m` (`m + k ≤ n`) is
independent of the sum of occurrence indicators of `μ` over any set `S` of starting positions whose
windows `[j, j + k)` are disjoint from `[m, m + k)`. -/
theorem indepFun_hasConsecutivePatternAt_sum_disjoint {n k m : ℕ} (hm : m + k ≤ n)
    (μ : Perm (Fin k)) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (S : Finset (Fin (n + 1 - k))) (hS : ∀ j ∈ S, j.val + k ≤ m ∨ m + k ≤ j.val) :
    IndepFun
      (({π : Perm (Fin n) | π.HasConsecutivePatternAt μ m}).indicator (fun _ ↦ (1 : ℕ)))
      (fun π ↦ ∑ j ∈ S,
        ({σ : Perm (Fin n) | σ.HasConsecutivePatternAt μ j.val}).indicator (fun _ ↦ (1 : ℕ)) π)
      (uniformMeasure (Fin n)) := by
  refine indepFun_hasConsecutivePatternAt_of_invariant hm μ _ fun π τ ↦ ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j.val + k ≤ n := by omega
  have hwin : (π * embedWindow m hm τ).consecutiveWindow j.val hj_lt =
      π.consecutiveWindow j.val hj_lt := by
    ext i
    have hdisj := hS j hj
    have hx : (⟨j.val + i.val, by omega⟩ : Fin n).val < m ∨
        m + k ≤ (⟨j.val + i.val, by omega⟩ : Fin n).val := by dsimp; omega
    simp [consecutiveWindow_apply, Perm.mul_apply, embedWindow_apply_of_not_mem m hm τ hx]
  have hiff : (π * embedWindow m hm τ).HasConsecutivePatternAt μ j.val ↔
      π.HasConsecutivePatternAt μ j.val := by
    rw [hasConsecutivePatternAt_iff _ _ hj_lt, hasConsecutivePatternAt_iff _ _ hj_lt, hwin]
  by_cases h : π.HasConsecutivePatternAt μ j.val <;> simp [hiff, h]

/-- Expected number of consecutive occurrences of a length-`k` pattern `μ` in a uniform random
permutation of `Fin n`: `𝔼[consecutiveCount μ] = (n + 1 - k) / k!`. -/
theorem integral_consecutiveCount_uniformMeasure (n k : ℕ) (μ : Perm (Fin k))
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    ∫ π, (π.consecutiveCount μ : ℝ) ∂(uniformMeasure (Fin n)) =
      ((n + 1 - k : ℕ) : ℝ) / (k.factorial : ℝ) := by
  have hfun : (fun π : Perm (Fin n) ↦ (π.consecutiveCount μ : ℝ)) =
      fun π ↦ ∑ m : Fin (n + 1 - k),
        ({σ : Perm (Fin n) | σ.HasConsecutivePatternAt μ m.val}).indicator (fun _ ↦ (1 : ℝ)) π := by
    ext π
    rw [consecutiveCount_eq_sum_indicator, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : π.HasConsecutivePatternAt μ m.val <;> simp [h]
  rw [hfun, integral_finsetSum _ fun m _ ↦ integrable_uniformMeasure _]
  have hterm : ∀ m : Fin (n + 1 - k),
      (∫ π, ({σ : Perm (Fin n) | σ.HasConsecutivePatternAt μ m.val}).indicator (fun _ ↦ (1 : ℝ)) π
        ∂(uniformMeasure (Fin n))) = 1 / (k.factorial : ℝ) := by
    intro m
    have hmeas : MeasurableSet {σ : Perm (Fin n) | σ.HasConsecutivePatternAt μ m.val} :=
      (_root_.Set.toFinite _).measurableSet
    rw [show ({σ : Perm (Fin n) | σ.HasConsecutivePatternAt μ m.val}.indicator
        (fun _ ↦ (1 : ℝ))) =
        {σ : Perm (Fin n) | σ.HasConsecutivePatternAt μ m.val}.indicator (1 : Perm (Fin n) → ℝ)
      from rfl, integral_indicator_one hmeas]
    exact uniformMeasure_real_hasConsecutivePatternAt n k m.val (by omega) μ
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- Expected number of distinct consecutive patterns of length `k` in a uniform random permutation
of `Fin n`, expressed as the sum of occurrence probabilities over `Equiv.Perm (Fin k)`. -/
theorem integral_distinctConsecutiveCountOfLength_uniformMeasure (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    ∫ π, (π.distinctConsecutiveCountOfLength k : ℝ) ∂(uniformMeasure (Fin n)) =
      ∑ μ : Perm (Fin k), (uniformMeasure (Fin n)).real {π | 1 ≤ π.consecutiveCount μ} := by
  have hfun : (fun π : Perm (Fin n) ↦ (π.distinctConsecutiveCountOfLength k : ℝ)) =
      fun π ↦ ∑ μ : Perm (Fin k),
        ({σ : Perm (Fin n) | 1 ≤ σ.consecutiveCount μ}).indicator (fun _ ↦ (1 : ℝ)) π := by
    ext π
    rw [distinctConsecutiveCountOfLength_eq_sum_indicator, Nat.cast_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    by_cases h : π.ContainsConsecutive μ <;>
      simp [one_le_consecutiveCount_iff_containsConsecutive, h]
  rw [hfun, integral_finsetSum _ fun μ _ ↦ integrable_uniformMeasure _]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  exact integral_indicator_one (_root_.Set.toFinite _).measurableSet

/-- Expected total number of distinct nonempty consecutive patterns in a uniform random permutation
of `Fin n`, decomposing by pattern length `k ∈ {1, ..., n}`. -/
theorem integral_distinctConsecutiveCount_uniformMeasure (n : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    ∫ π, (π.distinctConsecutiveCount : ℝ) ∂(uniformMeasure (Fin n)) =
      ∑ k ∈ Finset.Icc 1 n,
        ∫ π, (π.distinctConsecutiveCountOfLength k : ℝ) ∂(uniformMeasure (Fin n)) := by
  have hfun : (fun π : Perm (Fin n) ↦ (π.distinctConsecutiveCount : ℝ)) =
      fun π ↦ ∑ k ∈ Finset.Icc 1 n, (π.distinctConsecutiveCountOfLength k : ℝ) := by
    ext π
    rw [distinctConsecutiveCount_def, Nat.cast_sum]
  rw [hfun, integral_finsetSum _ fun k _ ↦ integrable_uniformMeasure _]

end WindowSymmetryAndProbability

section ConcreteWitnesses

/-- The transposition `swap 0 1` in `Perm (Fin 3)` (one-line `213`) has consecutive pattern `21`
at position `0`. -/
theorem hasConsecutivePatternAt_swap01_fin3_zero :
    (Equiv.swap (0 : Fin 3) 1).HasConsecutivePatternAt (Equiv.swap (0 : Fin 2) 1) 0 := by
  decide

/-- The transposition `swap 0 1` in `Perm (Fin 3)` (one-line `213`) does not have consecutive
pattern `12` at position `0`. -/
theorem not_hasConsecutivePatternAt_swap01_fin3_one_zero :
    ¬ (Equiv.swap (0 : Fin 3) 1).HasConsecutivePatternAt (1 : Perm (Fin 2)) 0 := by
  decide

/-- The transposition `swap 0 1` in `Perm (Fin 3)` (one-line `213`) has consecutive pattern `12`
at position `1`. -/
theorem hasConsecutivePatternAt_swap01_fin3_one :
    (Equiv.swap (0 : Fin 3) 1).HasConsecutivePatternAt (1 : Perm (Fin 2)) 1 := by
  decide

/-- The identity permutation in `Perm (Fin 3)` contains `12` consecutively and avoids `21`
consecutively. -/
theorem containsConsecutive_one_fin3_and_not_swap :
    (1 : Perm (Fin 3)).ContainsConsecutive (1 : Perm (Fin 2)) ∧
      ¬ (1 : Perm (Fin 3)).ContainsConsecutive (Equiv.swap (0 : Fin 2) 1) := by
  decide

/-- In `Perm (Fin 3)`, the identity permutation has `2` consecutive occurrences of `12`, `1`
distinct consecutive pattern of length `2`, and `3` distinct nonempty consecutive patterns in
total. -/
theorem consecutiveCount_one_fin3_witness :
    (1 : Perm (Fin 3)).consecutiveCount (1 : Perm (Fin 2)) = 2 ∧
      (1 : Perm (Fin 3)).distinctConsecutiveCountOfLength 2 = 1 ∧
      (1 : Perm (Fin 3)).distinctConsecutiveCount = 3 := by
  decide

/-- In `Perm (Fin 4)`, `swap 0 1 * swap 2 3` (one-line `2143`) has `2` consecutive occurrences of
`21`, `1` consecutive occurrence of `12`, avoids `123` consecutively, and has `6` distinct nonempty
consecutive patterns in total. -/
theorem consecutiveCount_swap01_swap23_fin4_witness :
    let π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    π.consecutiveCount (Equiv.swap (0 : Fin 2) 1) = 2 ∧
      π.consecutiveCount (1 : Perm (Fin 2)) = 1 ∧
      ¬ π.ContainsConsecutive (1 : Perm (Fin 3)) ∧
      π.distinctConsecutiveCountOfLength 3 = 2 ∧
      π.distinctConsecutiveCount = 6 := by
  decide

end ConcreteWitnesses

end Equiv.Perm
