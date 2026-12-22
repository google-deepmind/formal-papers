module

public import PaperLib.Combinatorics.Enumerative.RestrictedGrowth
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Block-Section Decomposition of Restricted Growth Sequences and Stirling Ordinary Series

This module extends `Combinatorics.RestrictedGrowthSeq` (from
`PaperLib.Combinatorics.Enumerative.RestrictedGrowth`) with first-occurrence positions,
block-section intervals, the canonical block-section bijection `blockSectionsEquiv`, section
coordinates `sectionPosEquiv`, and the boundary vs. intra-section adjacency classification,
together with the rational ordinary generating series `PowerSeries.stirlingSecondOrdSeries` for
columns of Stirling numbers of the second kind.

## Main declarations

- `Combinatorics.RestrictedGrowthSeq.firstPos`, `Combinatorics.RestrictedGrowthSeq.sectionEnd`,
  `Combinatorics.RestrictedGrowthSeq.sectionLen`, `Combinatorics.RestrictedGrowthSeq.BlockSections`:
  first-occurrence positions, section right endpoints and tail lengths, and block-section tuples.
- `Combinatorics.RestrictedGrowthSeq.blockSectionsEquiv`,
  `Combinatorics.RestrictedGrowthSeq.sectionPosEquiv`,
  `Combinatorics.RestrictedGrowthSeq.isFirstPos_succ_iff`,
  `Combinatorics.RestrictedGrowthSeq.sectionPosEquiv_symm_succ_of_not_isFirstPos`,
  `Combinatorics.RestrictedGrowthSeq.eq_firstPos_succ_of_isFirstPos`: canonical block-section
  decomposition and adjacency classification.
- `PowerSeries.stirlingSecondOrdSeries`, `PowerSeries.one_sub_mul_stirlingSecondOrdSeries`,
  `PowerSeries.prod_one_sub_mul_stirlingSecondOrdSeries`: ordinary generating series of Stirling
  numbers of the second kind and its rational product identity.
- `Combinatorics.RestrictedGrowthSeq.witness_sections_seven_three`: non-vacuity witness on
  `n = 7, k = 3`.

## References

* Sela Fried, Toufik Mansour, Mark Shattuck, *Counting k-ary words by number of adjacency
  differences of a prescribed size*, arXiv:2504.03013 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Combinatorics
namespace RestrictedGrowthSeq

/-! ### Auxiliary block-count identities -/

/-- Every label `k < π.numBlocks` appears in `π`. -/
theorem exists_apply_eq_of_lt_numBlocks {n : ℕ} (π : RestrictedGrowthSeq n) {k : ℕ}
    (hk : k < π.numBlocks) : ∃ i : Fin n, π i = k := by
  have hmem : k ∈ Finset.univ.image π := by
    rw [π.image_eq_range_numBlocks, Finset.mem_range]
    exact hk
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  exact ⟨i, hi⟩

/-- A restricted growth sequence has `0` blocks if and only if its length is `0`. -/
theorem numBlocks_eq_zero_iff {n : ℕ} (π : RestrictedGrowthSeq n) : π.numBlocks = 0 ↔ n = 0 := by
  have h := π.numBlocks_pos_iff
  omega

/-- For `0 < n`, `π.numBlocks` equals `Finset.univ.sup π + 1`. -/
theorem numBlocks_eq_sup_add_one {n : ℕ} (hn : 0 < n) (π : RestrictedGrowthSeq n) :
    π.numBlocks = Finset.univ.sup (fun i : Fin n ↦ π i) + 1 := by
  have hpos : 0 < π.numBlocks := π.numBlocks_pos_iff.2 hn
  obtain ⟨i₀, hi₀⟩ := π.exists_apply_eq_of_lt_numBlocks (Nat.sub_lt hpos Nat.one_pos)
  have hle : Finset.univ.sup (fun i : Fin n ↦ π i) ≤ π.numBlocks - 1 :=
    Finset.sup_le fun i _ ↦ Nat.le_sub_one_of_lt (π.apply_lt_numBlocks i)
  have hge : π.numBlocks - 1 ≤ Finset.univ.sup (fun i : Fin n ↦ π i) := by
    rw [← hi₀]
    exact Finset.le_sup (f := fun i : Fin n ↦ π i) (Finset.mem_univ i₀)
  omega

/-! ### First-occurrence positions and canonical block-section decomposition -/

/-- The first position in `Fin n` where label `j : Fin π.numBlocks` appears in `π`. -/
def firstPos {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) : Fin n :=
  (Finset.univ.filter fun i : Fin n ↦ π i = j.val).min'
    (by
      obtain ⟨i, hi⟩ := π.exists_apply_eq_of_lt_numBlocks j.isLt
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)

/-- Definitional unfolding of `RestrictedGrowthSeq.firstPos`. -/
theorem firstPos_def {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π.firstPos j = (Finset.univ.filter fun i : Fin n ↦ π i = j.val).min'
      (by
        obtain ⟨i, hi⟩ := π.exists_apply_eq_of_lt_numBlocks j.isLt
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩) := by
  rfl

/-- At `π.firstPos j`, the entry of `π` is `j.1`. -/
@[simp]
theorem apply_firstPos {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π (π.firstPos j) = j.val := by
  rw [firstPos_def]
  exact (Finset.mem_filter.1 (Finset.min'_mem
    (Finset.univ.filter fun i : Fin n ↦ π i = j.val) _)).2

/-- `π.firstPos j` precedes every index `i` with `π i = j.1`. -/
theorem firstPos_le_of_eq {n : ℕ} (π : RestrictedGrowthSeq n) {j : Fin π.numBlocks} {i : Fin n}
    (hi : π i = j.val) : π.firstPos j ≤ i := by
  rw [firstPos_def]
  exact Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

/-- Every position strictly before `π.firstPos j` carries a label strictly less than `j.1`. -/
theorem lt_of_lt_firstPos {n : ℕ} (π : RestrictedGrowthSeq n) {j : Fin π.numBlocks} {i : Fin n}
    (hi : i < π.firstPos j) : π i < j.val := by
  by_contra hle
  rcases eq_or_lt_of_le (Nat.not_lt.1 hle) with heq | hlt
  · exact absurd (π.firstPos_le_of_eq heq.symm) (not_le_of_gt hi)
  · obtain ⟨i', hi'i, hi'eq⟩ := π.exists_lt_apply_eq_of_lt i hlt
    exact absurd (π.firstPos_le_of_eq hi'eq) (not_le_of_gt (hi'i.trans hi))

/-- `π.firstPos j₁ < π.firstPos j₂` if and only if `j₁ < j₂`. -/
@[simp]
theorem firstPos_lt_firstPos_iff {n : ℕ} (π : RestrictedGrowthSeq n) {j₁ j₂ : Fin π.numBlocks} :
    π.firstPos j₁ < π.firstPos j₂ ↔ j₁ < j₂ := by
  refine ⟨fun h ↦ Fin.lt_def.2 ?_, fun h ↦ ?_⟩
  · simpa only [apply_firstPos] using π.lt_of_lt_firstPos h
  · have hlt : j₁.val < π (π.firstPos j₂) := by simpa only [apply_firstPos] using Fin.lt_def.1 h
    obtain ⟨i, hij, hieq⟩ := π.exists_lt_apply_eq_of_lt (π.firstPos j₂) hlt
    exact lt_of_le_of_lt (π.firstPos_le_of_eq hieq) hij

/-- First-occurrence positions are strictly increasing in the block label. -/
theorem strictMono_firstPos {n : ℕ} (π : RestrictedGrowthSeq n) : StrictMono π.firstPos :=
  fun _ _ h ↦ π.firstPos_lt_firstPos_iff.2 h

/-- When `0 < π.numBlocks`, block `0` first appears at index `0`. -/
@[simp]
theorem firstPos_zero {n : ℕ} (π : RestrictedGrowthSeq n) (h0 : 0 < π.numBlocks) :
    π.firstPos ⟨0, h0⟩ = ⟨0, π.numBlocks_pos_iff.1 h0⟩ :=
  le_antisymm (π.firstPos_le_of_eq (π.apply_zero (π.numBlocks_pos_iff.1 h0)))
    (Fin.mk_le_of_le_val (Nat.zero_le _))

/-- Characterization of `π.firstPos j = i`. -/
theorem firstPos_eq_iff {n : ℕ} (π : RestrictedGrowthSeq n) {j : Fin π.numBlocks} {i : Fin n} :
    π.firstPos j = i ↔ π i = j.val ∧ ∀ i' < i, π i' ≠ j.val := by
  refine ⟨?_, fun ⟨hi, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨π.apply_firstPos j, fun i' hi' ↦ (π.lt_of_lt_firstPos hi').ne⟩
  · refine le_antisymm (π.firstPos_le_of_eq hi) ?_
    by_contra hlt
    exact hmin (π.firstPos j) (Nat.lt_of_not_ge hlt) (π.apply_firstPos j)

/-- An index `i` is a first-occurrence position iff `π` hits a strict prefix record at `i`. -/
theorem exists_firstPos_eq_iff {n : ℕ} (π : RestrictedGrowthSeq n) (i : Fin n) :
    (∃ j : Fin π.numBlocks, π.firstPos j = i) ↔ ∀ i' < i, π i' < π i := by
  refine ⟨fun ⟨j, hj⟩ i' hi' ↦ ?_, fun hrec ↦ ?_⟩
  · rw [← hj, π.apply_firstPos]
    exact π.lt_of_lt_firstPos (hj ▸ hi')
  · exact ⟨⟨π i, π.apply_lt_numBlocks i⟩,
      π.firstPos_eq_iff.2 ⟨rfl, fun i' hi' ↦ (hrec i' hi').ne⟩⟩

/-- For `0 < i.1`, `i` is a first-occurrence position iff `π i` attains the RG upper bound
`1 + max_{i' < i} π i'`. -/
theorem exists_firstPos_eq_iff_sup {n : ℕ} (π : RestrictedGrowthSeq n) {i : Fin n}
    (hi : 0 < i.val) :
    (∃ j : Fin π.numBlocks, π.firstPos j = i) ↔
      π i = (Finset.univ.filter (· < i)).sup (fun t : Fin n ↦ π t) + 1 := by
  set P := Finset.univ.filter (· < i)
  have hne : P.Nonempty :=
    ⟨⟨0, lt_trans hi i.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hi⟩⟩
  have hsup_succ : P.sup (fun t ↦ π t + 1) = P.sup (fun t ↦ π t) + 1 := by
    obtain ⟨t₀, ht₀m, ht₀eq⟩ := Finset.exists_mem_eq_sup P hne (fun t ↦ π t + 1)
    obtain ⟨t₁, ht₁m, ht₁eq⟩ := Finset.exists_mem_eq_sup P hne (fun t ↦ π t)
    refine le_antisymm ?_ ?_
    · rw [ht₀eq]; exact Nat.succ_le_succ (Finset.le_sup (f := fun t ↦ π t) ht₀m)
    · rw [ht₁eq]; exact Finset.le_sup (f := fun t ↦ π t + 1) ht₁m
  rw [π.exists_firstPos_eq_iff]
  refine ⟨fun hrec ↦ ?_, fun hmax i' hi' ↦ ?_⟩
  · have hbound : π i ≤ P.sup (fun t ↦ π t) + 1 := hsup_succ ▸ π.isRestrictedGrowth i
    obtain ⟨t, htm, hteq⟩ := Finset.exists_mem_eq_sup P hne (fun t ↦ π t)
    have hlt := hrec t (Finset.mem_filter.1 htm).2
    rw [← hteq] at hlt
    omega
  · have hle : π i' ≤ P.sup (fun t ↦ π t) :=
      Finset.le_sup (f := fun t ↦ π t) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
    omega

/-- Right endpoint (in `ℕ`, `≤ n`) of the `j`-th section `[firstPos j, sectionEnd j)` of `π`. -/
def sectionEnd {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) : ℕ :=
  if h : j.val + 1 < π.numBlocks then (π.firstPos ⟨j.val + 1, h⟩).val else n

/-- Definitional unfolding of `RestrictedGrowthSeq.sectionEnd`. -/
theorem sectionEnd_def {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π.sectionEnd j =
        if h : j.val + 1 < π.numBlocks then (π.firstPos ⟨j.val + 1, h⟩).val else n := by
  rfl

/-- Number of tail entries in the `j`-th section of `π` strictly after `π.firstPos j`. -/
def sectionLen {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) : ℕ :=
  π.sectionEnd j - (π.firstPos j).val - 1

/-- Definitional unfolding of `RestrictedGrowthSeq.sectionLen`. -/
theorem sectionLen_def {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π.sectionLen j = π.sectionEnd j - (π.firstPos j).val - 1 := by
  rfl

/-- Every section endpoint strictly exceeds the section start `(π.firstPos j).1`. -/
theorem firstPos_lt_sectionEnd {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    (π.firstPos j).val < π.sectionEnd j := by
  rw [sectionEnd_def]
  split_ifs with h
  · exact Fin.lt_def.1 (π.strictMono_firstPos (Fin.lt_def.2 (Nat.lt_succ_self j.val)))
  · exact (π.firstPos j).isLt

/-- Every section endpoint is at most `n`. -/
theorem sectionEnd_le {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π.sectionEnd j ≤ n := by
  rw [sectionEnd_def]
  split_ifs with h
  · exact (π.firstPos ⟨j.val + 1, h⟩).isLt.le
  · exact le_rfl

/-- Adding `1` (for the head at `firstPos j`) to `sectionLen j` yields
`sectionEnd j - (π.firstPos j).1`. -/
theorem sectionLen_add_one {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π.sectionLen j + 1 = π.sectionEnd j - (π.firstPos j).val := by
  have hlt := π.firstPos_lt_sectionEnd j
  rw [sectionLen_def]
  omega

/-- Every position strictly before `π.sectionEnd j` has label at most `j.1`. -/
theorem apply_le_of_lt_sectionEnd {n : ℕ} (π : RestrictedGrowthSeq n) {j : Fin π.numBlocks}
    {i : Fin n} (hi : i.val < π.sectionEnd j) : π i ≤ j.val := by
  rw [sectionEnd_def] at hi
  split_ifs at hi with h
  · exact Nat.lt_succ_iff.1 (π.lt_of_lt_firstPos (Fin.lt_def.2 hi))
  · have hlt := π.apply_lt_numBlocks i
    omega

private theorem sum_sectionLen_prefix {n : ℕ} (π : RestrictedGrowthSeq n) :
    ∀ m, m ≤ π.numBlocks →
      (∑ j : Fin π.numBlocks with j.val < m, (π.sectionLen j + 1)) =
        if h : m < π.numBlocks then (π.firstPos ⟨m, h⟩).val else n := by
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
    split_ifs with h0
    · simp
    · exact (π.numBlocks_eq_zero_iff.1 (by omega)).symm
  | succ m ih =>
    have hm_lt : m < π.numBlocks := Nat.lt_of_succ_le hm
    have hset : (Finset.univ.filter fun j : Fin π.numBlocks ↦ j.val < m + 1) =
        insert ⟨m, hm_lt⟩ (Finset.univ.filter fun j : Fin π.numBlocks ↦ j.val < m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm_lt⟩ : Fin π.numBlocks) ∉
        Finset.univ.filter fun j : Fin π.numBlocks ↦ j.val < m := by
      simp
    have hih := ih hm_lt.le
    simp only [hm_lt, ↓reduceDIte] at hih
    rw [hset, Finset.sum_insert hnot, hih, π.sectionLen_add_one, sectionEnd_def]
    have hlt := π.firstPos_lt_sectionEnd ⟨m, hm_lt⟩
    rw [sectionEnd_def] at hlt
    dsimp only at hlt ⊢
    by_cases h1 : m + 1 < π.numBlocks
    · simp only [h1, ↓reduceDIte] at hlt ⊢; omega
    · simp only [h1, ↓reduceDIte] at hlt ⊢; omega

/-- The section lengths `(π.sectionLen j + 1)` sum to `n`. -/
theorem sum_sectionLen_add_one {n : ℕ} (π : RestrictedGrowthSeq n) :
    ∑ j : Fin π.numBlocks, (π.sectionLen j + 1) = n := by
  have h := sum_sectionLen_prefix π π.numBlocks le_rfl
  rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt)] at h
  simp only [lt_irrefl, ↓reduceDIte] at h
  exact h

/-- Prefix sum formula for `(π.firstPos j).1`: the sum of earlier section lengths. -/
theorem firstPos_val_eq_sum {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    (π.firstPos j).val =
      ∑ i : Fin j.val, (π.sectionLen (Fin.castLE j.isLt.le i) + 1) := by
  have h := sum_sectionLen_prefix π j.val j.isLt.le
  simp only [j.isLt, ↓reduceDIte] at h
  rw [← h]
  refine Finset.sum_bij (fun (i : Fin π.numBlocks) hi ↦
      ⟨i.val, (Finset.mem_filter.1 hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun i _ ↦ ⟨Fin.castLE j.isLt.le i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Block-section tuple `(len, tail)` of total length `n` and `k` blocks: `len j` is the tail
length following the first occurrence of label `j`, satisfying `∑ j, (len j + 1) = n`, and
`tail j` records the `len j` intra-section entries in `{0, ..., j}`. -/
abbrev BlockSections (n k : ℕ) :=
  Σ len : {len : Fin k → ℕ // ∑ j : Fin k, (len j + 1) = n},
    ∀ j : Fin k, Fin (len.val j) → Fin (j.val + 1)

private theorem finSigmaFinEquiv_lt_of_fst_lt {k : ℕ} {len : Fin k → ℕ}
    {j₁ j₂ : Fin k} (hj : j₁ < j₂) (t₁ : Fin (len j₁ + 1)) (t₂ : Fin (len j₂ + 1)) :
    (@finSigmaFinEquiv k (fun j ↦ len j + 1) ⟨j₁, t₁⟩ : ℕ) <
      (@finSigmaFinEquiv k (fun j ↦ len j + 1) ⟨j₂, t₂⟩ : ℕ) := by
  simp only [finSigmaFinEquiv_apply]
  have hjv : j₁.val < j₂.val := Fin.lt_def.1 hj
  let S : Finset (Fin j₂.val) := Finset.univ.filter fun i : Fin j₂.val ↦ i.val < j₁.val
  have hnot : (⟨j₁.val, hjv⟩ : Fin j₂.val) ∉ S := by simp [S]
  have hle := Finset.sum_le_sum_of_subset
    (f := fun i : Fin j₂.val ↦ len (Fin.castLE j₂.isLt.le i) + 1)
    (Finset.subset_univ (insert ⟨j₁.val, hjv⟩ S))
  have hS : ∑ i ∈ S, (len (Fin.castLE j₂.isLt.le i) + 1) =
      ∑ i : Fin j₁.val, (len (Fin.castLE j₁.isLt.le i) + 1) :=
    Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.1 hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
      (fun i _ ↦ ⟨Fin.castLE hjv.le i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_insert hnot, hS] at hle
  have hj₁_eq : Fin.castLE j₂.isLt.le ⟨j₁.val, hjv⟩ = j₁ := rfl
  rw [hj₁_eq] at hle
  omega

private theorem finSigmaFinEquiv_lt_iff {k : ℕ} {len : Fin k → ℕ}
    (p₁ p₂ : (j : Fin k) × Fin (len j + 1)) :
    (@finSigmaFinEquiv k (fun j ↦ len j + 1) p₁ : ℕ) <
        (@finSigmaFinEquiv k (fun j ↦ len j + 1) p₂ : ℕ) ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) := by
  rcases p₁ with ⟨j₁, t₁⟩; rcases p₂ with ⟨j₂, t₂⟩
  rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
  · exact ⟨fun _ ↦ Or.inl hj, fun _ ↦ finSigmaFinEquiv_lt_of_fst_lt hj t₁ t₂⟩
  · simp only [finSigmaFinEquiv_apply, Nat.add_lt_add_iff_left, lt_irrefl, true_and, false_or]
  · have hgt := finSigmaFinEquiv_lt_of_fst_lt hj t₂ t₁
    refine ⟨fun h ↦ absurd (h.trans hgt) (lt_irrefl _), ?_⟩
    rintro (h | ⟨rfl, _⟩)
    · exact absurd (hj.trans h) (lt_irrefl _)
    · exact absurd hj (lt_irrefl _)

private theorem fin_fun_heq {α : Type*} {a b : ℕ} (h : a = b) (f : Fin a → α) (g : Fin b → α)
    (hfg : ∀ (i : Fin a) (j : Fin b), i.val = j.val → f i = g j) : HEq f g := by
  subst h
  exact heq_of_eq (funext fun i ↦ hfg i i rfl)

private def blockSectionsRaw {n k : ℕ} (s : BlockSections n k)
    (p : (j : Fin k) × Fin (s.1.val j + 1)) : ℕ :=
  Fin.cases p.1.val (fun m ↦ (s.2 p.1 m).val) p.2

private def ofBlockSections {n k : ℕ} (s : BlockSections n k) :
    {π : RestrictedGrowthSeq n // π.numBlocks = k} :=
  let e : (j : Fin k) × Fin (s.1.val j + 1) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr s.1.property)
  let raw := blockSectionsRaw s
  have hraw_le : ∀ p : (j : Fin k) × Fin (s.1.val j + 1), raw p ≤ p.1.val := by
    rintro ⟨j, t⟩
    cases t using Fin.cases with
    | zero => exact le_rfl
    | succ m => exact Nat.lt_succ_iff.1 (s.2 j m).isLt
  have hbound : IsRestrictedGrowth (fun i : Fin n ↦ raw (e.symm i)) := by
    intro i
    obtain ⟨⟨j, t⟩, rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    cases t using Fin.cases with
    | zero =>
      cases hj0 : j.val with
      | zero => simp [raw, blockSectionsRaw, hj0]
      | succ j' =>
        let p' : (j : Fin k) × Fin (s.1.val j + 1) := ⟨⟨j', by omega⟩, 0⟩
        have hp'lt : e p' < e ⟨j, 0⟩ := by
          change (@finSigmaFinEquiv k (fun j ↦ s.1.val j + 1) p' : ℕ) <
            (@finSigmaFinEquiv k (fun j ↦ s.1.val j + 1) ⟨j, 0⟩ : ℕ)
          rw [finSigmaFinEquiv_lt_iff]
          exact Or.inl (Fin.lt_def.2 (by simp [p', hj0]))
        have hle := Finset.le_sup (s := Finset.univ.filter (· < e ⟨j, 0⟩))
          (f := fun q ↦ raw (e.symm q) + 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'lt⟩)
        rw [e.symm_apply_apply] at hle
        have hp'eq : raw p' = j' := by simp [raw, blockSectionsRaw, p']
        have hpeq : raw ⟨j, 0⟩ = j' + 1 := by simp [raw, blockSectionsRaw, hj0]
        omega
    | succ m =>
      let p' : (j : Fin k) × Fin (s.1.val j + 1) := ⟨j, 0⟩
      have hp'lt : e p' < e ⟨j, m.succ⟩ := by
        change (@finSigmaFinEquiv k (fun j ↦ s.1.val j + 1) p' : ℕ) <
          (@finSigmaFinEquiv k (fun j ↦ s.1.val j + 1) ⟨j, m.succ⟩ : ℕ)
        rw [finSigmaFinEquiv_lt_iff]
        exact Or.inr ⟨rfl, Nat.succ_pos _⟩
      have hle := Finset.le_sup (s := Finset.univ.filter (· < e ⟨j, m.succ⟩))
        (f := fun q ↦ raw (e.symm q) + 1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'lt⟩)
      rw [e.symm_apply_apply] at hle
      have hmle : raw ⟨j, m.succ⟩ ≤ j.val := hraw_le ⟨j, m.succ⟩
      have hp'eq : raw p' = j.val := by simp [raw, blockSectionsRaw, p']
      change raw ⟨j, m.succ⟩ ≤ _
      omega
  let π : RestrictedGrowthSeq n := ⟨fun i ↦ raw (e.symm i), hbound⟩
  have hnum : π.numBlocks = k := by
    cases k with
    | zero =>
      have hn0 : n = 0 := by simpa using s.1.property.symm
      rw [π.numBlocks_eq_zero_iff.2 hn0]
    | succ k' =>
      have hn : 0 < n := by
        have h := s.1.property
        rw [Fin.sum_univ_succ] at h
        omega
      rw [π.numBlocks_eq_sup_add_one hn]
      have hsup_le : Finset.univ.sup (fun i : Fin n ↦ π i) ≤ k' := Finset.sup_le fun i _ ↦ by
        obtain ⟨⟨j, t⟩, rfl⟩ := e.surjective i
        change raw (e.symm (e ⟨j, t⟩)) ≤ k'
        rw [e.symm_apply_apply]
        exact (hraw_le ⟨j, t⟩).trans (Nat.lt_succ_iff.1 j.isLt)
      have hge_sup : k' ≤ Finset.univ.sup (fun i : Fin n ↦ π i) := by
        let i₀ := e ⟨Fin.last k', 0⟩
        have hle := Finset.le_sup (f := fun i : Fin n ↦ π i) (Finset.mem_univ i₀)
        have hi₀ : π i₀ = k' := by
          change raw (e.symm (e ⟨Fin.last k', 0⟩)) = k'
          rw [e.symm_apply_apply]
          simp [raw, blockSectionsRaw]
        omega
      omega
  ⟨π, hnum⟩

private lemma ofBlockSections_apply {n k : ℕ} (s : BlockSections n k)
    (p : (j : Fin k) × Fin (s.1.val j + 1)) :
    (ofBlockSections s).val ((finSigmaFinEquiv.trans (finCongr s.1.property)) p) =
      Fin.cases p.1.val (fun m ↦ (s.2 p.1 m).val) p.2 := by
  have h : (ofBlockSections s).val ((finSigmaFinEquiv.trans (finCongr s.1.property)) p) =
      blockSectionsRaw s ((finSigmaFinEquiv.trans (finCongr s.1.property)).symm
        ((finSigmaFinEquiv.trans (finCongr s.1.property)) p)) := rfl
  rw [h, Equiv.symm_apply_apply]
  rfl

private def toBlockSections {n k : ℕ} (π : {π : RestrictedGrowthSeq n // π.numBlocks = k}) :
    BlockSections n k :=
  ⟨⟨fun j ↦ π.val.sectionLen (Fin.cast π.property.symm j),
      (Equiv.sum_comp (finCongr π.property.symm) (fun j ↦ π.val.sectionLen j + 1)).trans
        π.val.sum_sectionLen_add_one⟩,
    fun j t ↦
      let j' := Fin.cast π.property.symm j
      ⟨π.val ⟨(π.val.firstPos j').val + 1 + t.val, by
        have ht : t.val < π.val.sectionLen j' := t.isLt
        have hend := π.val.sectionEnd_le j'
        have hlt := π.val.firstPos_lt_sectionEnd j'
        have hlen := π.val.sectionLen_add_one j'
        omega⟩,
      by
        have hlt_end : (⟨(π.val.firstPos (Fin.cast π.property.symm j)).val + 1 + t.val, by
            have ht : t.val < π.val.sectionLen (Fin.cast π.property.symm j) := t.isLt
            have hend := π.val.sectionEnd_le (Fin.cast π.property.symm j)
            have hlt := π.val.firstPos_lt_sectionEnd (Fin.cast π.property.symm j)
            have hlen := π.val.sectionLen_add_one (Fin.cast π.property.symm j)
            omega⟩ : Fin n).val < π.val.sectionEnd (Fin.cast π.property.symm j) := by
          dsimp only
          have ht : t.val < π.val.sectionLen (Fin.cast π.property.symm j) := t.isLt
          have hlen := π.val.sectionLen_add_one (Fin.cast π.property.symm j)
          omega
        exact Nat.lt_succ_of_le (π.val.apply_le_of_lt_sectionEnd hlt_end)⟩⟩

/-- Canonical block-section equivalence: restricted growth sequences of length `n` with `k`
blocks correspond bijectively to `k`-tuples of section lengths `len j` (summing with heads to `n`)
and intra-section words `Fin (len j) → Fin (j + 1)`. -/
def blockSectionsEquiv (n k : ℕ) :
    {π : RestrictedGrowthSeq n // π.numBlocks = k} ≃ BlockSections n k where
  toFun := toBlockSections
  invFun := ofBlockSections
  left_inv π := by
    refine Subtype.ext (DFunLike.ext _ _ fun i ↦ ?_)
    let s := toBlockSections π
    let e : (j : Fin k) × Fin (s.1.val j + 1) ≃ Fin n :=
      finSigmaFinEquiv.trans (finCongr s.1.property)
    obtain ⟨⟨j, t⟩, rfl⟩ := e.surjective i
    change (ofBlockSections s).val (e ⟨j, t⟩) = π.val (e ⟨j, t⟩)
    rw [ofBlockSections_apply s ⟨j, t⟩]
    let j' : Fin π.val.numBlocks := Fin.cast π.property.symm j
    have he_val : (e ⟨j, t⟩ : ℕ) = (π.val.firstPos j').val + t.val := by
      rw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
        π.val.firstPos_val_eq_sum j']
      rfl
    cases t using Fin.cases with
    | zero =>
      have he_eq : e ⟨j, 0⟩ = π.val.firstPos j' := Fin.ext (by simpa using he_val)
      rw [he_eq, π.val.apply_firstPos]
      simp [j']
    | succ m =>
      have hm_val : (m.succ : ℕ) = 1 + m.val := by simp [Nat.add_comm]
      have hlt : (π.val.firstPos j').val + 1 + m.val < n := by
        have := (e ⟨j, m.succ⟩).isLt
        omega
      have he_eq : e ⟨j, m.succ⟩ = ⟨(π.val.firstPos j').val + 1 + m.val, hlt⟩ :=
        Fin.ext (by dsimp only; rw [he_val, hm_val, Nat.add_assoc])
      rw [he_eq, Fin.cases_succ]
      rfl
  right_inv s := by
    let π := ofBlockSections s
    let e : (j : Fin k) × Fin (s.1.val j + 1) ≃ Fin n :=
      finSigmaFinEquiv.trans (finCongr s.1.property)
    have hπ_apply : ∀ p, π.val (e p) = Fin.cases p.1.val (fun m ↦ (s.2 p.1 m).val) p.2 :=
      ofBlockSections_apply s
    have hfp : ∀ j : Fin k, π.val.firstPos (Fin.cast π.property.symm j) = e ⟨j, 0⟩ := by
      intro j
      rw [π.val.firstPos_eq_iff]
      refine ⟨?_, fun i' hi' ↦ ?_⟩
      · simpa using hπ_apply ⟨j, 0⟩
      · obtain ⟨⟨j', t'⟩, rfl⟩ := e.surjective i'
        have hlt : (@finSigmaFinEquiv k (fun j ↦ s.1.val j + 1) ⟨j', t'⟩ : ℕ) <
            (@finSigmaFinEquiv k (fun j ↦ s.1.val j + 1) ⟨j, 0⟩ : ℕ) := by
          simpa [e, Fin.lt_def] using hi'
        rw [finSigmaFinEquiv_lt_iff] at hlt
        have hj'lt : j' < j := hlt.elim id fun ⟨_, h⟩ ↦ absurd h (Nat.not_lt_zero _)
        cases t' using Fin.cases with
        | zero =>
          rw [hπ_apply ⟨j', 0⟩]
          exact (Fin.lt_def.1 hj'lt).ne
        | succ m' =>
          rw [hπ_apply ⟨j', m'.succ⟩]
          dsimp only
          simp only [Fin.cases_succ]
          have hm' : (s.2 j' m').val ≤ j'.val := Nat.lt_succ_iff.1 (s.2 j' m').isLt
          have hj'val : j'.val < j.val := Fin.lt_def.1 hj'lt
          have hjcast : (Fin.cast π.property.symm j).val = j.val := rfl
          omega
    have hlen : ∀ j : Fin k, π.val.sectionLen (Fin.cast π.property.symm j) = s.1.val j := by
      intro j
      have hπ2 : π.val.numBlocks = k := π.property
      rw [π.val.sectionLen_def, π.val.sectionEnd_def]
      split_ifs with hj
      · have hjval : (Fin.cast π.property.symm j).val = j.val := rfl
        have hj' : j.val + 1 < k := by omega
        have hcast : (⟨(Fin.cast π.property.symm j).val + 1, hj⟩ : Fin π.val.numBlocks) =
            Fin.cast π.property.symm ⟨j.val + 1, hj'⟩ := by ext; simp
        rw [hcast, hfp j, hfp ⟨j.val + 1, hj'⟩]
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
          Fin.val_zero, add_zero]
        have hsum_succ :
            ∑ i : Fin (j.val + 1), (s.1.val (Fin.castLE hj'.le i) + 1) =
              (∑ i : Fin j.val, (s.1.val (Fin.castLE j.isLt.le i) + 1)) + (s.1.val j + 1) := by
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hsum_succ]
        omega
      · rw [hfp j]
        simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
          Fin.val_zero, add_zero]
        have hjval : (Fin.cast π.property.symm j).val = j.val := rfl
        have hj_last : j.val + 1 = k := by have := j.isLt; omega
        have hs_sum : ∑ i : Fin k, (s.1.val i + 1) = n := s.1.property
        suffices h1 : ∑ i : Fin (j.val + 1), (s.1.val (Fin.castLE hj_last.le i) + 1) =
            ∑ i : Fin k, (s.1.val i + 1) by
          rw [Fin.sum_univ_castSucc] at h1
          have htail : s.1.val (Fin.castLE hj_last.le (Fin.last j.val)) = s.1.val j :=
            congrArg s.1.val (Fin.ext rfl)
          have hhead : ∑ i : Fin j.val, (s.1.val (Fin.castLE hj_last.le i.castSucc) + 1) =
              ∑ i : Fin j.val, (s.1.val (Fin.castLE j.isLt.le i) + 1) := rfl
          rw [htail, hhead, hs_sum] at h1
          omega
        refine Finset.sum_bij (fun i _ ↦ Fin.castLE hj_last.le i)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
          (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
    refine Sigma.ext (Subtype.ext (funext hlen)) ?_
    refine Function.hfunext rfl fun j _ hj ↦ ?_
    subst hj
    refine fin_fun_heq (hlen j) _ _ fun t₁ t₂ ht ↦ ?_
    refine Fin.ext ?_
    have hlt_n : (π.val.firstPos (Fin.cast π.property.symm j)).val + 1 + t₁.val < n := by
      have hlt := π.val.firstPos_lt_sectionEnd (Fin.cast π.property.symm j)
      have hend := π.val.sectionEnd_le (Fin.cast π.property.symm j)
      have hlen1 := π.val.sectionLen_add_one (Fin.cast π.property.symm j)
      have ht₁ := t₁.isLt
      omega
    have he_eq : (⟨(π.val.firstPos (Fin.cast π.property.symm j)).val + 1 + t₁.val, hlt_n⟩ : Fin n) =
        e ⟨j, t₂.succ⟩ := by
      apply Fin.ext
      dsimp only
      rw [hfp j]
      simp [e, ht, Nat.add_assoc, Nat.add_comm]
    change π.val ⟨(π.val.firstPos (Fin.cast π.property.symm j)).val + 1 + t₁.val, _⟩ =
        (s.2 j t₂).val
    rw [he_eq, hπ_apply ⟨j, t₂.succ⟩]
    simp

/-- Section lengths extracted via `blockSectionsEquiv`. -/
@[simp]
theorem blockSectionsEquiv_apply_len (n k : ℕ)
    (π : {π : RestrictedGrowthSeq n // π.numBlocks = k}) (j : Fin k) :
    (blockSectionsEquiv n k π).1.val j = π.val.sectionLen (Fin.cast π.property.symm j) := by
  rfl

/-- Inverse of `blockSectionsEquiv` evaluates to the section heads and intra-section tails. -/
theorem blockSectionsEquiv_symm_apply (n k : ℕ) (s : BlockSections n k)
    (j : Fin k) (t : Fin (s.1.val j + 1)) :
    ((blockSectionsEquiv n k).symm s).val ((finSigmaFinEquiv.trans
        (finCongr s.1.property)) ⟨j, t⟩) =
      Fin.cases j.val (fun m ↦ (s.2 j m).val) t :=
  ofBlockSections_apply s ⟨j, t⟩

/-- Canonical position equivalence `(j : Fin π.numBlocks) × Fin (π.sectionLen j + 1) ≃ Fin n`
for a restricted growth sequence `π`. -/
def sectionPosEquiv {n : ℕ} (π : RestrictedGrowthSeq n) :
    (j : Fin π.numBlocks) × Fin (π.sectionLen j + 1) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr π.sum_sectionLen_add_one)

/-- Value of `π.sectionPosEquiv p` in `ℕ`. -/
@[simp]
theorem sectionPosEquiv_apply_val {n : ℕ} (π : RestrictedGrowthSeq n)
    (p : (j : Fin π.numBlocks) × Fin (π.sectionLen j + 1)) :
    (π.sectionPosEquiv p : ℕ) = (π.firstPos p.1).val + p.2.val := by
  simp [sectionPosEquiv, firstPos_val_eq_sum]

/-- Section heads `⟨j, 0⟩` map to `π.firstPos j`. -/
@[simp]
theorem sectionPosEquiv_zero {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π.sectionPosEquiv ⟨j, 0⟩ = π.firstPos j :=
  Fin.ext (by simp)

/-- At section head `⟨j, 0⟩`, `π` evaluates to `j.1`. -/
theorem apply_sectionPosEquiv_zero {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks) :
    π (π.sectionPosEquiv ⟨j, 0⟩) = j.val := by
  rw [sectionPosEquiv_zero, apply_firstPos]

/-- Tail entries extracted via `blockSectionsEquiv` evaluate to `π` at the shifted section
position. -/
theorem blockSectionsEquiv_apply_tail {n k : ℕ}
    (π : {π : RestrictedGrowthSeq n // π.numBlocks = k}) (j : Fin k)
    (t : Fin ((blockSectionsEquiv n k π).1.val j)) :
    ((blockSectionsEquiv n k π).2 j t).val =
      π.val (π.val.sectionPosEquiv
        ⟨Fin.cast π.property.symm j, (Fin.cast
            (blockSectionsEquiv_apply_len n k π j) t).succ⟩) := by
  refine congrArg π.val (Fin.ext ?_)
  rw [sectionPosEquiv_apply_val]
  dsimp only
  change (π.val.firstPos (Fin.cast π.property.symm j)).val + 1 + t.val =
    (π.val.firstPos (Fin.cast π.property.symm j)).val + (t.val + 1)
  omega

/-- Order characterization of `π.sectionPosEquiv`. -/
theorem sectionPosEquiv_lt_iff {n : ℕ} (π : RestrictedGrowthSeq n)
    (p₁ p₂ : (j : Fin π.numBlocks) × Fin (π.sectionLen j + 1)) :
    π.sectionPosEquiv p₁ < π.sectionPosEquiv p₂ ↔
      p₁.1 < p₂.1 ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) := by
  change (@finSigmaFinEquiv π.numBlocks (fun j ↦ π.sectionLen j + 1) p₁ : ℕ) <
      (@finSigmaFinEquiv π.numBlocks (fun j ↦ π.sectionLen j + 1) p₂ : ℕ) ↔ _
  exact finSigmaFinEquiv_lt_iff p₁ p₂

/-- Entries inside section `j` are bounded above by `j.1`. -/
theorem apply_sectionPosEquiv_le {n : ℕ} (π : RestrictedGrowthSeq n) (j : Fin π.numBlocks)
    (t : Fin (π.sectionLen j + 1)) : π (π.sectionPosEquiv ⟨j, t⟩) ≤ j.val := by
  refine π.apply_le_of_lt_sectionEnd ?_
  rw [sectionPosEquiv_apply_val]
  dsimp only
  have hlen := π.sectionLen_add_one j
  have hlt := π.firstPos_lt_sectionEnd j
  have ht := t.isLt
  omega

/-- Adjacency classification: for `i : Fin n` with `i.1 + 1 < n`, the successor `⟨i.1 + 1, hi⟩`
is a new section boundary (`∃ j, π.firstPos j = ⟨i.1 + 1, hi⟩`) if and only if `i` sits at the
last position of its section (`(π.sectionPosEquiv.symm i).2.1 = π.sectionLen ...`). -/
theorem isFirstPos_succ_iff {n : ℕ} (π : RestrictedGrowthSeq n) {i : Fin n} (hi : i.val + 1 < n) :
    (∃ j : Fin π.numBlocks, π.firstPos j = ⟨i.val + 1, hi⟩) ↔
      (π.sectionPosEquiv.symm i).2.val = π.sectionLen (π.sectionPosEquiv.symm i).1 := by
  obtain ⟨⟨j, t⟩, rfl⟩ := π.sectionPosEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  refine ⟨fun ⟨j', hj'⟩ ↦ ?_, fun ht_eq ↦ ?_⟩
  · by_contra hne
    have htlt : t.val < π.sectionLen j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 t.isLt) hne
    let t' : Fin (π.sectionLen j + 1) := ⟨t.val + 1, Nat.succ_lt_succ htlt⟩
    have hi'_eq : (⟨(π.sectionPosEquiv ⟨j, t⟩).val + 1, hi⟩ : Fin n) = π.sectionPosEquiv ⟨j, t'⟩ :=
      Fin.ext (by simp [t', Nat.add_assoc])
    have hj_lt : j < j' := π.firstPos_lt_firstPos_iff.1 <| by
      rw [← π.sectionPosEquiv_zero j, hj', hi'_eq, π.sectionPosEquiv_lt_iff]
      exact Or.inr ⟨rfl, Nat.succ_pos _⟩
    have hj_val : j.val < j'.val := Fin.lt_def.1 hj_lt
    have hnext : j.val + 1 < π.numBlocks := lt_of_le_of_lt hj_val j'.isLt
    have hlt_fp : (π.firstPos j).val < (π.firstPos ⟨j.val + 1, hnext⟩).val :=
      Fin.lt_def.1 (π.strictMono_firstPos (Fin.lt_def.2 (Nat.lt_succ_self j.val)))
    have hle_next : (π.firstPos ⟨j.val + 1, hnext⟩).val ≤ (π.firstPos j').val := by
      by_cases heq : j.val + 1 = j'.val
      · have : (⟨j.val + 1, hnext⟩ : Fin π.numBlocks) = j' := Fin.ext heq; rw [this]
      · have hgt : j.val + 1 < j'.val := by omega
        exact (Fin.lt_def.1 (π.strictMono_firstPos (Fin.lt_def.2 hgt))).le
    have hval1 : (π.firstPos j').val = (π.sectionPosEquiv ⟨j, t⟩).val + 1 := by
      simpa using congrArg Fin.val hj'
    have hpos : (π.sectionPosEquiv ⟨j, t⟩).val = (π.firstPos j).val + t.val :=
      π.sectionPosEquiv_apply_val ⟨j, t⟩
    have hlen_eq : π.sectionLen j =
        (π.firstPos ⟨j.val + 1, hnext⟩).val - (π.firstPos j).val - 1 := by
      simp only [π.sectionLen_def, π.sectionEnd_def, hnext, ↓reduceDIte]
    omega
  · have hlen := π.sectionLen_add_one j
    have hlt_end := π.firstPos_lt_sectionEnd j
    have ht_eq' : t.val = π.sectionLen j := ht_eq
    have hend : (π.firstPos j).val + t.val + 1 = π.sectionEnd j := by omega
    have hpos : (π.sectionPosEquiv ⟨j, t⟩).val = (π.firstPos j).val + t.val :=
      π.sectionPosEquiv_apply_val ⟨j, t⟩
    have hne : π.sectionEnd j ≠ n := by omega
    rw [π.sectionEnd_def] at hend hne
    by_cases hj : j.val + 1 < π.numBlocks
    · simp only [hj, ↓reduceDIte] at hend
      exact ⟨⟨j.val + 1, hj⟩, Fin.ext (by simp [hend])⟩
    · simp only [hj, ↓reduceDIte] at hne
      exact absurd rfl hne

/-- Any boundary adjacency step `(i, i + 1)` strictly increases `π`. -/
theorem apply_lt_apply_of_isFirstPos_succ {n : ℕ} (π : RestrictedGrowthSeq n) {i : Fin n}
    (hi : i.val + 1 < n) (hj : ∃ j : Fin π.numBlocks, π.firstPos j = ⟨i.val + 1, hi⟩) :
    π i < π ⟨i.val + 1, hi⟩ :=
  (π.exists_firstPos_eq_iff ⟨i.val + 1, hi⟩).1 hj i (Fin.lt_def.2 (Nat.lt_succ_self i.val))

/-- Intra-section adjacency: if `⟨i.1 + 1, hi⟩` is not a first-occurrence position, then
`⟨i.1 + 1, hi⟩` remains in the same section `(π.sectionPosEquiv.symm i).1` with offset incremented
by `1`, and `π ⟨i.1 + 1, hi⟩ ≤ (π.sectionPosEquiv.symm i).1.1`. -/
theorem sectionPosEquiv_symm_succ_of_not_isFirstPos {n : ℕ} (π : RestrictedGrowthSeq n) {i : Fin n}
    (hi : i.val + 1 < n) (hnot : ¬ ∃ j : Fin π.numBlocks, π.firstPos j = ⟨i.val + 1, hi⟩) :
    let p := π.sectionPosEquiv.symm i
    have hlt : p.2.val + 1 < π.sectionLen p.1 + 1 := by
      have hne : p.2.val ≠ π.sectionLen p.1 := (π.isFirstPos_succ_iff hi).not.1 hnot
      exact Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 p.2.isLt) hne)
    π.sectionPosEquiv.symm ⟨i.val + 1, hi⟩ = ⟨p.1, ⟨p.2.val + 1, hlt⟩⟩ ∧
      π ⟨i.val + 1, hi⟩ ≤ p.1.val := by
  intro p hlt
  have hi_eq : (⟨i.val + 1, hi⟩ : Fin n) = π.sectionPosEquiv ⟨p.1, ⟨p.2.val + 1, hlt⟩⟩ := by
    apply Fin.ext
    have hp : π.sectionPosEquiv p = i := π.sectionPosEquiv.apply_symm_apply i
    have hp_val := congrArg Fin.val hp
    rw [sectionPosEquiv_apply_val] at hp_val ⊢
    dsimp only at hp_val ⊢
    omega
  refine ⟨?_, ?_⟩
  · rw [hi_eq, Equiv.symm_apply_apply]
  · rw [hi_eq]
    exact π.apply_sectionPosEquiv_le p.1 ⟨p.2.val + 1, hlt⟩

/-- Boundary adjacency: if `⟨i.1 + 1, hi⟩` is a first-occurrence position, then
`⟨i.1 + 1, hi⟩ = π.firstPos ⟨p.1.1 + 1, hj⟩` where `p = π.sectionPosEquiv.symm i`, and
`π ⟨i.1 + 1, hi⟩ = p.1.1 + 1`. -/
theorem eq_firstPos_succ_of_isFirstPos {n : ℕ} (π : RestrictedGrowthSeq n) {i : Fin n}
    (hi : i.val + 1 < n) (hfirst : ∃ j : Fin π.numBlocks, π.firstPos j = ⟨i.val + 1, hi⟩) :
    let p := π.sectionPosEquiv.symm i
    ∃ hj : p.1.val + 1 < π.numBlocks,
      ⟨i.val + 1, hi⟩ = π.firstPos ⟨p.1.val + 1, hj⟩ ∧
      π.sectionPosEquiv.symm ⟨i.val + 1, hi⟩ = ⟨⟨p.1.val + 1, hj⟩, 0⟩ ∧
      π ⟨i.val + 1, hi⟩ = p.1.val + 1 := by
  intro p
  have hp : π.sectionPosEquiv p = i := π.sectionPosEquiv.apply_symm_apply i
  have ht : p.2.val = π.sectionLen p.1 := (π.isFirstPos_succ_iff hi).1 hfirst
  have hp_val : (π.firstPos p.1).val + p.2.val = i.val := by
    have := congrArg Fin.val hp
    rwa [sectionPosEquiv_apply_val] at this
  have hlen := π.sectionLen_add_one p.1
  have hlt := π.firstPos_lt_sectionEnd p.1
  have hend : (π.firstPos p.1).val + p.2.val + 1 = π.sectionEnd p.1 := by omega
  have hne : π.sectionEnd p.1 ≠ n := by omega
  by_cases hj : p.1.val + 1 < π.numBlocks
  · have hend' : (π.firstPos p.1).val + p.2.val + 1 = (π.firstPos ⟨p.1.val + 1, hj⟩).val := by
      simpa [π.sectionEnd_def, hj] using hend
    have hfp : (⟨i.val + 1, hi⟩ : Fin n) = π.firstPos ⟨p.1.val + 1, hj⟩ :=
      Fin.ext (by dsimp only; rw [← hend', hp_val])
    refine ⟨hj, hfp, ?_, ?_⟩
    · rw [hfp, ← π.sectionPosEquiv_zero ⟨p.1.val + 1, hj⟩, Equiv.symm_apply_apply]
    · rw [hfp, π.apply_firstPos]
  · simp [π.sectionEnd_def, hj] at hne

end RestrictedGrowthSeq
end Combinatorics

/-! ### Ordinary generating series of Stirling numbers of the second kind -/

namespace PowerSeries

section StirlingOrdSeries

/-- The ordinary column generating series
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k} X^n \in R\llbracket X \rrbracket$
of Stirling numbers of the second kind over any semiring `R`. -/
def stirlingSecondOrdSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.stirlingSecond k : R)

/-- Definitional unfolding of `PowerSeries.stirlingSecondOrdSeries`. -/
theorem stirlingSecondOrdSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    stirlingSecondOrdSeries R k = PowerSeries.mk fun n ↦ (n.stirlingSecond k : R) := by
  rfl

/-- Coefficient extraction for `PowerSeries.stirlingSecondOrdSeries`. -/
@[simp, grind =]
theorem coeff_stirlingSecondOrdSeries (R : Type*) [Semiring R] (k n : ℕ) :
    coeff n (stirlingSecondOrdSeries R k) = (n.stirlingSecond k : R) :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.stirlingSecondOrdSeries R k`. -/
@[simp]
theorem constantCoeff_stirlingSecondOrdSeries (R : Type*) [Semiring R] (k : ℕ) :
    constantCoeff (stirlingSecondOrdSeries R k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondOrdSeries]
  cases k <;> simp

/-- Base identity `stirlingSecondOrdSeries R 0 = 1`. -/
@[simp]
theorem stirlingSecondOrdSeries_zero (R : Type*) [Semiring R] :
    stirlingSecondOrdSeries R 0 = 1 := by
  ext n
  cases n <;> simp

/-- Column recurrence for `PowerSeries.stirlingSecondOrdSeries`:
`(1 - ((k + 1 : ℕ) : R) • PowerSeries.X) * stirlingSecondOrdSeries R (k + 1) =
PowerSeries.X * stirlingSecondOrdSeries R k`. -/
theorem one_sub_mul_stirlingSecondOrdSeries (R : Type*) [CommRing R] (k : ℕ) :
    (1 - ((k + 1 : ℕ) : R) • PowerSeries.X) * stirlingSecondOrdSeries R (k + 1) =
      PowerSeries.X * stirlingSecondOrdSeries R k := by
  ext n
  rw [sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul]
  cases n with
  | zero => simp
  | succ m =>
    simp only [coeff_succ_X_mul, coeff_stirlingSecondOrdSeries, smul_eq_mul,
      Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]
    ring

/-- Rational ordinary generating function identity for Stirling numbers of the second kind:
$\bigl(\prod_{j=1}^{k} (1 - j X)\bigr) \sum_{n=0}^{\infty}
\genfrac{\{}{\}}{0pt}{}{n}{k} X^n = X^k$ in `R⟦X⟧`. -/
theorem prod_one_sub_mul_stirlingSecondOrdSeries (R : Type*) [CommRing R] (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (1 - (j : R) • PowerSeries.X)) * stirlingSecondOrdSeries R k =
      PowerSeries.X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm (1 - ((k + 1 : ℕ) : R) • PowerSeries.X),
      mul_assoc, one_sub_mul_stirlingSecondOrdSeries, mul_left_comm, ih, pow_succ']

end StirlingOrdSeries

end PowerSeries

/-! ### Non-vacuity witness on n = 7, k = 3 -/

namespace Combinatorics.RestrictedGrowthSeq

private def witnessRGS7 : RestrictedGrowthSeq 7 :=
  ⟨![0, 1, 0, 1, 2, 2, 0], by decide⟩

/-- Non-vacuity witness on `n = 7, k = 3`: exhibits the restricted growth sequence
`[0, 1, 0, 1, 2, 2, 0]` with `numBlocks = 3`, its first-occurrence positions and section lengths,
a non-restricted-growth sequence failing `IsRestrictedGrowth`, and the rational generating identity
for `PowerSeries.stirlingSecondOrdSeries ℤ 3`. -/
theorem witness_sections_seven_three :
    ∃ π : RestrictedGrowthSeq 7,
      (π : Fin 7 → ℕ) = ![0, 1, 0, 1, 2, 2, 0] ∧
      π.numBlocks = 3 ∧
      (∀ (h0 : 0 < π.numBlocks) (h1 : 1 < π.numBlocks) (h2 : 2 < π.numBlocks),
        π.firstPos ⟨0, h0⟩ = 0 ∧ π.firstPos ⟨1, h1⟩ = 1 ∧ π.firstPos ⟨2, h2⟩ = 4 ∧
        π.sectionLen ⟨0, h0⟩ = 0 ∧ π.sectionLen ⟨1, h1⟩ = 2 ∧ π.sectionLen ⟨2, h2⟩ = 2) ∧
      ¬ IsRestrictedGrowth (![0, 2, 0, 1, 2, 2, 0] : Fin 7 → ℕ) ∧
      PowerSeries.coeff 7 (PowerSeries.stirlingSecondOrdSeries ℤ 3) = 301 ∧
      (∏ j ∈ Finset.Icc (1 : ℕ) 3, (1 - (j : ℤ) • PowerSeries.X)) *
          PowerSeries.stirlingSecondOrdSeries ℤ 3 = (PowerSeries.X : PowerSeries ℤ) ^ 3 := by
  have hfn : (witnessRGS7 : Fin 7 → ℕ) = ![0, 1, 0, 1, 2, 2, 0] := rfl
  have hnb : witnessRGS7.numBlocks = 3 := by
    rw [witnessRGS7.numBlocks_eq_sup_add_one (by omega)]
    change Finset.univ.sup (![0, 1, 0, 1, 2, 2, 0] : Fin 7 → ℕ) + 1 = 3
    decide
  refine ⟨witnessRGS7, hfn, hnb, ?_, by decide, ?_, ?_⟩
  · intro h0 h1 h2
    have hfp0 : witnessRGS7.firstPos ⟨0, h0⟩ = 0 := by
      rw [firstPos_eq_iff]; change (![0, 1, 0, 1, 2, 2, 0] : Fin 7 → ℕ) 0 = 0 ∧
        ∀ i' < (0 : Fin 7), (![0, 1, 0, 1, 2, 2, 0] : Fin 7 → ℕ) i' ≠ 0; decide
    have hfp1 : witnessRGS7.firstPos ⟨1, h1⟩ = 1 := by
      rw [firstPos_eq_iff]; change (![0, 1, 0, 1, 2, 2, 0] : Fin 7 → ℕ) 1 = 1 ∧
        ∀ i' < (1 : Fin 7), (![0, 1, 0, 1, 2, 2, 0] : Fin 7 → ℕ) i' ≠ 1; decide
    have hfp2 : witnessRGS7.firstPos ⟨2, h2⟩ = 4 := by
      rw [firstPos_eq_iff]; change (![0, 1, 0, 1, 2, 2, 0] : Fin 7 → ℕ) 4 = 2 ∧
        ∀ i' < (4 : Fin 7), (![0, 1, 0, 1, 2, 2, 0] : Fin 7 → ℕ) i' ≠ 2; decide
    have hfp0_v : (witnessRGS7.firstPos ⟨0, h0⟩).val = 0 := congrArg Fin.val hfp0
    have hfp1_v : (witnessRGS7.firstPos ⟨1, h1⟩).val = 1 := congrArg Fin.val hfp1
    have hfp2_v : (witnessRGS7.firstPos ⟨2, h2⟩).val = 4 := congrArg Fin.val hfp2
    refine ⟨hfp0, hfp1, hfp2, ?_, ?_, ?_⟩
    · rw [sectionLen_def, sectionEnd_def]; dsimp only
      by_cases hs : 1 < witnessRGS7.numBlocks
      · simp only [hs, ↓reduceDIte]
        have heq : (⟨1, hs⟩ : Fin witnessRGS7.numBlocks) = ⟨1, h1⟩ := rfl
        rw [heq]; omega
      · omega
    · rw [sectionLen_def, sectionEnd_def]; dsimp only
      by_cases hs : 2 < witnessRGS7.numBlocks
      · simp only [hs, ↓reduceDIte]
        have heq : (⟨2, hs⟩ : Fin witnessRGS7.numBlocks) = ⟨2, h2⟩ := rfl
        rw [heq]; omega
      · omega
    · rw [sectionLen_def, sectionEnd_def]; dsimp only
      by_cases hs : 3 < witnessRGS7.numBlocks
      · omega
      · simp only [hs, ↓reduceDIte]; omega
  · simp only [PowerSeries.coeff_stirlingSecondOrdSeries]; decide
  · exact PowerSeries.prod_one_sub_mul_stirlingSecondOrdSeries ℤ 3

end Combinatorics.RestrictedGrowthSeq
