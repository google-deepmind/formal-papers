module

public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Overlapping Block Codes and Blackburn's Construction

This module develops the general theory of finite non-overlapping block codes (also called
cross-bifix-free codes or mutually uncorrelated codes) over arbitrary alphabets, finite-set word
concatenation and powers, Blackburn's prefix-avoiding code construction, the exact two-letter
extremal formula $S(q, 2) = \lfloor q / 2 \rfloor \lceil q / 2 \rceil$, and Blackburn's asymptotic
optimality conjecture (S. R. Blackburn, *IEEE Trans. Inform. Theory* 61(9) (2015), 4890–4894).

## Main declarations

- `List.NonOverlappingWords`: two words share no nonempty proper prefix of one as a suffix of the
  other.
- `List.nonOverlappingWords_self_iff_isBifixFree`: self-non-overlapping coincides with
  `List.IsBifixFree`.
- `List.IsNonOverlappingCode`, `List.IsMaximalNonOverlappingCode`,
  `List.IsMaximumNonOverlappingCode`: non-overlapping, maximal, and maximum block codes of length
  `n`.
- `List.nonOverlappingCodes`, `List.maxNonOverlappingSize`,
  `List.numMaximumNonOverlappingCodes`, `List.mapCodeEquiv`: finite space of `q`-ary
  non-overlapping codes, maximum cardinality $S(q, n)$, optimal-code count $N(q, n)$, and alphabet
  transport.
- `List.wordConcat`, `List.wordSetPow`: concatenation and iterated powers of finite sets of words.
- `List.blackburnCode`, `List.isNonOverlappingCode_blackburnCode`, `List.card_blackburnCode_top`:
  Blackburn's construction $C_{S, J}(n)$, non-overlappingness, and cardinality $|J| |I|^{n-1}$ at
  $k = n - 1$.
- `List.maxNonOverlappingSize_two`, `List.exists_isMaximum_blackburnCode_two`: exact formula
  $S(q, 2) = (q / 2) ((q + 1) / 2)$ and attainment by Blackburn's construction for $q \ge 2$.
- `List.BlackburnNonOverlappingConjectureAt`, `List.BlackburnNonOverlappingConjecture`:
  Blackburn's conjecture (Blackburn 2015) as canonical `Prop` predicates.

## References

* Lidija Stanovnik, Miha Moškon, Miha Mraz, *In search of maximum non-overlapping codes*,
  arXiv:2307.12593 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section WordOverlap

variable {α : Type*}

/-- Two words `c₁, c₂ : List α` are *non-overlapping* if for every `k` with `1 ≤ k < c₁.length`,
the length-`k` suffix of `c₁` differs from the length-`k` prefix of `c₂`, and vice versa. -/
def NonOverlappingWords (c₁ c₂ : List α) : Prop :=
  ∀ k ∈ Finset.Ico 1 c₁.length,
    c₁.drop (c₁.length - k) ≠ c₂.take k ∧ c₂.drop (c₂.length - k) ≠ c₁.take k

lemma nonOverlappingWords_def (c₁ c₂ : List α) :
    NonOverlappingWords c₁ c₂ =
      (∀ k ∈ Finset.Ico 1 c₁.length,
        c₁.drop (c₁.length - k) ≠ c₂.take k ∧ c₂.drop (c₂.length - k) ≠ c₁.take k) := rfl

@[simp, grind =] lemma nonOverlappingWords_iff {c₁ c₂ : List α} :
    NonOverlappingWords c₁ c₂ ↔
      ∀ k ∈ Finset.Ico 1 c₁.length,
        c₁.drop (c₁.length - k) ≠ c₂.take k ∧ c₂.drop (c₂.length - k) ≠ c₁.take k := Iff.rfl

/-- Decidability of `NonOverlappingWords` over an alphabet with decidable equality. -/
instance instDecidableNonOverlappingWords [DecidableEq α] (c₁ c₂ : List α) :
    Decidable (NonOverlappingWords c₁ c₂) :=
  inferInstanceAs (Decidable (∀ k ∈ Finset.Ico 1 c₁.length,
    c₁.drop (c₁.length - k) ≠ c₂.take k ∧ c₂.drop (c₂.length - k) ≠ c₁.take k))

/-- Symmetry of `NonOverlappingWords` for equal-length words. -/
lemma NonOverlappingWords.symm {c₁ c₂ : List α} (hlen : c₁.length = c₂.length)
    (h : NonOverlappingWords c₁ c₂) : NonOverlappingWords c₂ c₁ := by
  intro k hk
  have hk' : k ∈ Finset.Ico 1 c₁.length := hlen ▸ hk
  exact ⟨(h k hk').2, (h k hk').1⟩

/-- Prefix/suffix characterization of `NonOverlappingWords` for words of equal length `n`: no
nonempty proper prefix of one word occurs as a suffix of the other. -/
theorem nonOverlappingWords_iff_no_proper_prefix_suffix {c₁ c₂ : List α} {n : ℕ}
    (h₁ : c₁.length = n) (h₂ : c₂.length = n) :
    NonOverlappingWords c₁ c₂ ↔
      ∀ u : List α, u ≠ [] → u.length < n →
        ¬ (u <+: c₂ ∧ u <:+ c₁) ∧ ¬ (u <+: c₁ ∧ u <:+ c₂) := by
  constructor
  · intro h u hu hlt
    have hpos : 0 < u.length := length_pos_of_ne_nil hu
    have hk : u.length ∈ Finset.Ico 1 c₁.length := Finset.mem_Ico.mpr ⟨hpos, by omega⟩
    rcases h u.length hk with ⟨h12, h21⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r, hr⟩, ⟨l, hl⟩⟩
      apply h12
      have htake : c₂.take u.length = u := by rw [← hr, take_left]
      have hdrop : c₁.drop (c₁.length - u.length) = u := by
        rw [← hl, length_append, Nat.add_sub_cancel, drop_left]
      rw [htake, hdrop]
    · rintro ⟨⟨r, hr⟩, ⟨l, hl⟩⟩
      apply h21
      have htake : c₁.take u.length = u := by rw [← hr, take_left]
      have hdrop : c₂.drop (c₂.length - u.length) = u := by
        rw [← hl, length_append, Nat.add_sub_cancel, drop_left]
      rw [htake, hdrop]
  · intro h k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hlen_take : (c₂.take k).length = k := length_take_of_le (by omega)
      have hne : c₂.take k ≠ [] := ne_nil_of_length_pos (by omega)
      exact (h (c₂.take k) hne (by omega)).1
        ⟨take_prefix k c₂, heq ▸ drop_suffix (c₁.length - k) c₁⟩
    · have hlen_take : (c₁.take k).length = k := length_take_of_le (by omega)
      have hne : c₁.take k ≠ [] := ne_nil_of_length_pos (by omega)
      exact (h (c₁.take k) hne (by omega)).2
        ⟨take_prefix k c₁, heq ▸ drop_suffix (c₂.length - k) c₂⟩

/-- Self-non-overlapping of a word `c` is equivalent to `List.IsBifixFree c`. -/
theorem nonOverlappingWords_self_iff_isBifixFree (c : List α) :
    NonOverlappingWords c c ↔ c.IsBifixFree := by
  rw [nonOverlappingWords_iff, isBifixFree_iff_forall_len]
  constructor
  · intro h k hk heq
    exact (h k hk).1 heq.symm
  · intro h k hk
    exact ⟨fun heq ↦ h k hk heq.symm, fun heq ↦ h k hk heq.symm⟩

end WordOverlap

section CodeDefinitions

variable {α : Type*}

/-- A finite set `X : Finset (List α)` is a *non-overlapping code* of length `n` if every codeword
in `X` has length `n` and all (not necessarily distinct) codewords in `X` are non-overlapping. -/
def IsNonOverlappingCode (n : ℕ) (X : Finset (List α)) : Prop :=
  (∀ c ∈ X, c.length = n) ∧ ∀ c₁ ∈ X, ∀ c₂ ∈ X, NonOverlappingWords c₁ c₂

lemma isNonOverlappingCode_def (n : ℕ) (X : Finset (List α)) :
    IsNonOverlappingCode n X =
      ((∀ c ∈ X, c.length = n) ∧ ∀ c₁ ∈ X, ∀ c₂ ∈ X, NonOverlappingWords c₁ c₂) := rfl

@[simp, grind =] lemma isNonOverlappingCode_iff {n : ℕ} {X : Finset (List α)} :
    IsNonOverlappingCode n X ↔
      (∀ c ∈ X, c.length = n) ∧ ∀ c₁ ∈ X, ∀ c₂ ∈ X, NonOverlappingWords c₁ c₂ := Iff.rfl

/-- Decidability of `IsNonOverlappingCode` over an alphabet with decidable equality. -/
instance instDecidableIsNonOverlappingCode [DecidableEq α] (n : ℕ) (X : Finset (List α)) :
    Decidable (IsNonOverlappingCode n X) :=
  inferInstanceAs (Decidable
    ((∀ c ∈ X, c.length = n) ∧ ∀ c₁ ∈ X, ∀ c₂ ∈ X, NonOverlappingWords c₁ c₂))

/-- The empty code is a non-overlapping code of any length `n`. -/
theorem isNonOverlappingCode_empty (n : ℕ) : IsNonOverlappingCode n (∅ : Finset (List α)) :=
  ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- Any subset of a non-overlapping code is a non-overlapping code. -/
theorem IsNonOverlappingCode.subset {n : ℕ} {X Y : Finset (List α)}
    (hY : IsNonOverlappingCode n Y) (hXY : X ⊆ Y) : IsNonOverlappingCode n X :=
  ⟨fun c hc ↦ hY.1 c (hXY hc), fun c₁ h₁ c₂ h₂ ↦ hY.2 c₁ (hXY h₁) c₂ (hXY h₂)⟩

/-- A non-overlapping code `X` of length `n` is *maximal* if no non-overlapping code of length `n`
strictly contains `X`. -/
def IsMaximalNonOverlappingCode (n : ℕ) (X : Finset (List α)) : Prop :=
  IsNonOverlappingCode n X ∧ ∀ Y : Finset (List α), IsNonOverlappingCode n Y → X ⊆ Y → Y = X

lemma isMaximalNonOverlappingCode_def (n : ℕ) (X : Finset (List α)) :
    IsMaximalNonOverlappingCode n X =
      (IsNonOverlappingCode n X ∧
        ∀ Y : Finset (List α), IsNonOverlappingCode n Y → X ⊆ Y → Y = X) := rfl

@[simp, grind =] lemma isMaximalNonOverlappingCode_iff {n : ℕ} {X : Finset (List α)} :
    IsMaximalNonOverlappingCode n X ↔
      IsNonOverlappingCode n X ∧
        ∀ Y : Finset (List α), IsNonOverlappingCode n Y → X ⊆ Y → Y = X := Iff.rfl

/-- Elementwise characterization of maximality: `X` is a maximal non-overlapping code of length `n`
iff `X` is non-overlapping and no word `w` of length `n` outside `X` can be inserted into `X`
while preserving the non-overlapping property. -/
theorem isMaximalNonOverlappingCode_iff_forall_insert {n : ℕ} {X : Finset (List α)} :
    IsMaximalNonOverlappingCode n X ↔
      IsNonOverlappingCode n X ∧
        ∀ w : List α, w.length = n → w ∉ X →
          ¬ (NonOverlappingWords w w ∧ ∀ c ∈ X, NonOverlappingWords w c) := by
  classical
  constructor
  · rintro ⟨hX, hmax⟩
    refine ⟨hX, fun w hw hnotmem ⟨hww, hwc⟩ ↦ ?_⟩
    have hins : IsNonOverlappingCode n (insert w X) := by
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hw
        · exact hX.1 c hc
      · intro c₁ h₁ c₂ h₂
        rcases Finset.mem_insert.mp h₁ with h1eq | h1mem <;>
          rcases Finset.mem_insert.mp h₂ with h2eq | h2mem
        · rw [h1eq, h2eq]; exact hww
        · rw [h1eq]; exact hwc c₂ h2mem
        · rw [h2eq]; exact (hwc c₁ h1mem).symm (hw.trans (hX.1 c₁ h1mem).symm)
        · exact hX.2 c₁ h1mem c₂ h2mem
    have heq := hmax (insert w X) hins (Finset.subset_insert w X)
    exact hnotmem (heq ▸ Finset.mem_insert_self w X)
  · rintro ⟨hX, hno⟩
    refine ⟨hX, fun Y hY hXY ↦ ?_⟩
    apply Finset.Subset.antisymm _ hXY
    intro w hwY
    by_contra hwX
    exact hno w (hY.1 w hwY) hwX ⟨hY.2 w hwY w hwY, fun c hcX ↦ hY.2 w hwY c (hXY hcX)⟩

/-- A non-overlapping code `X` of length `n` is *maximum* if `Y.card ≤ X.card` for every
non-overlapping code `Y` of length `n`. -/
def IsMaximumNonOverlappingCode (n : ℕ) (X : Finset (List α)) : Prop :=
  IsNonOverlappingCode n X ∧ ∀ Y : Finset (List α), IsNonOverlappingCode n Y → Y.card ≤ X.card

lemma isMaximumNonOverlappingCode_def (n : ℕ) (X : Finset (List α)) :
    IsMaximumNonOverlappingCode n X =
      (IsNonOverlappingCode n X ∧
        ∀ Y : Finset (List α), IsNonOverlappingCode n Y → Y.card ≤ X.card) := rfl

@[simp, grind =] lemma isMaximumNonOverlappingCode_iff {n : ℕ} {X : Finset (List α)} :
    IsMaximumNonOverlappingCode n X ↔
      IsNonOverlappingCode n X ∧
        ∀ Y : Finset (List α), IsNonOverlappingCode n Y → Y.card ≤ X.card := Iff.rfl

/-- Every maximum non-overlapping code is maximal. -/
theorem IsMaximumNonOverlappingCode.isMaximal {n : ℕ} {X : Finset (List α)}
    (hX : IsMaximumNonOverlappingCode n X) : IsMaximalNonOverlappingCode n X := by
  refine ⟨hX.1, fun Y hY hXY ↦ ?_⟩
  exact (Finset.eq_of_subset_of_card_le hXY (hX.2 Y hY)).symm

/-- The finite set of all non-overlapping codes of length `n` over `Fin q`. -/
def nonOverlappingCodes (q n : ℕ) : Finset (Finset (List (Fin q))) :=
  (wordsOfLength (Fin q) n).powerset.filter (IsNonOverlappingCode n)

lemma nonOverlappingCodes_def (q n : ℕ) :
    nonOverlappingCodes q n =
      (wordsOfLength (Fin q) n).powerset.filter (IsNonOverlappingCode n) := rfl

@[simp, grind =] lemma mem_nonOverlappingCodes_iff {q n : ℕ} {X : Finset (List (Fin q))} :
    X ∈ nonOverlappingCodes q n ↔ IsNonOverlappingCode n X := by
  simp only [nonOverlappingCodes, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun c hc ↦ mem_wordsOfLength.mpr (h.1 c hc), h⟩⟩

/-- `S(q, n)`: the maximum cardinality of a `q`-ary non-overlapping code of length `n`. -/
def maxNonOverlappingSize (q n : ℕ) : ℕ :=
  (nonOverlappingCodes q n).sup Finset.card

lemma maxNonOverlappingSize_def (q n : ℕ) :
    maxNonOverlappingSize q n = (nonOverlappingCodes q n).sup Finset.card := rfl

/-- Every `q`-ary non-overlapping code `Y` of length `n` has
`Y.card ≤ maxNonOverlappingSize q n`. -/
theorem card_le_maxNonOverlappingSize {q n : ℕ} {Y : Finset (List (Fin q))}
    (hY : IsNonOverlappingCode n Y) : Y.card ≤ maxNonOverlappingSize q n :=
  Finset.le_sup (mem_nonOverlappingCodes_iff.mpr hY)

/-- There exists a `q`-ary non-overlapping code of length `n` achieving
`maxNonOverlappingSize q n`. -/
theorem exists_isMaximumNonOverlappingCode (q n : ℕ) :
    ∃ X : Finset (List (Fin q)), IsMaximumNonOverlappingCode n X := by
  have hne : (nonOverlappingCodes q n).Nonempty :=
    ⟨∅, mem_nonOverlappingCodes_iff.mpr (isNonOverlappingCode_empty n)⟩
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image (nonOverlappingCodes q n) Finset.card hne
  refine ⟨X, mem_nonOverlappingCodes_iff.mp hXmem, fun Y hY ↦ ?_⟩
  exact hXmax Y (mem_nonOverlappingCodes_iff.mpr hY)

/-- A `q`-ary non-overlapping code `X` of length `n` is maximum iff
`X.card = maxNonOverlappingSize q n`. -/
theorem isMaximumNonOverlappingCode_iff_card_eq {q n : ℕ} {X : Finset (List (Fin q))}
    (hX : IsNonOverlappingCode n X) :
    IsMaximumNonOverlappingCode n X ↔ X.card = maxNonOverlappingSize q n := by
  constructor
  · intro hmax
    have hle : maxNonOverlappingSize q n ≤ X.card :=
      Finset.sup_le fun Y hY ↦ hmax.2 Y (mem_nonOverlappingCodes_iff.mp hY)
    exact le_antisymm (card_le_maxNonOverlappingSize hX) hle
  · intro hcard
    exact ⟨hX, fun Y hY ↦ hcard ▸ card_le_maxNonOverlappingSize hY⟩

/-- Decidability of `IsMaximumNonOverlappingCode` over `Fin q`. -/
instance instDecidableIsMaximumNonOverlappingCode (q n : ℕ) (X : Finset (List (Fin q))) :
    Decidable (IsMaximumNonOverlappingCode n X) :=
  if hX : IsNonOverlappingCode n X then
    decidable_of_iff (X.card = maxNonOverlappingSize q n)
      (isMaximumNonOverlappingCode_iff_card_eq hX).symm
  else
    isFalse (fun h ↦ hX h.1)

/-- `N(q, n)`: the number of distinct maximum `q`-ary non-overlapping codes of length `n`. -/
def numMaximumNonOverlappingCodes (q n : ℕ) : ℕ :=
  ((nonOverlappingCodes q n).filter (IsMaximumNonOverlappingCode n)).card

lemma numMaximumNonOverlappingCodes_def (q n : ℕ) :
    numMaximumNonOverlappingCodes q n =
      ((nonOverlappingCodes q n).filter (IsMaximumNonOverlappingCode n)).card := rfl

/-- Transporting a block code across an alphabet equivalence `e : α ≃ β`. -/
def mapCodeEquiv {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (X : Finset (List α)) : Finset (List β) :=
  X.image (map e)

lemma mapCodeEquiv_def {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (X : Finset (List α)) : mapCodeEquiv e X = X.image (map e) := rfl

/-- Alphabet equivalences preserve code cardinality. -/
@[simp] theorem card_mapCodeEquiv {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (X : Finset (List α)) : (mapCodeEquiv e X).card = X.card :=
  Finset.card_image_of_injective X (map_injective_iff.mpr e.injective)

/-- Alphabet equivalences preserve the non-overlapping code property. -/
theorem isNonOverlappingCode_mapCodeEquiv_iff {α β : Type*}
    [DecidableEq β] (e : α ≃ β) {n : ℕ} {X : Finset (List α)} :
    IsNonOverlappingCode n (mapCodeEquiv e X) ↔ IsNonOverlappingCode n X := by
  constructor
  · intro h
    refine ⟨fun c hc ↦ ?_, fun c₁ h₁ c₂ h₂ k hk ↦ ?_⟩
    · simpa using h.1 (c.map e) (Finset.mem_image_of_mem _ hc)
    · have hpair := h.2 (c₁.map e) (Finset.mem_image_of_mem _ h₁)
        (c₂.map e) (Finset.mem_image_of_mem _ h₂) k (by simpa using hk)
      refine ⟨fun heq ↦ hpair.1 ?_, fun heq ↦ hpair.2 ?_⟩
      · simpa only [length_map, map_drop, map_take] using congrArg (map e) heq
      · simpa only [length_map, map_drop, map_take] using congrArg (map e) heq
  · intro h
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
      simpa using h.1 c₀ hc₀
    · intro c₁ h₁ c₂ h₂ k hk
      rcases Finset.mem_image.mp h₁ with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨w₂, hw₂, rfl⟩
      rw [length_map] at hk
      have hpair := h.2 w₁ hw₁ w₂ hw₂ k hk
      refine ⟨fun heq ↦ hpair.1 ?_, fun heq ↦ hpair.2 ?_⟩
      · rw [length_map, ← map_drop, ← map_take] at heq
        exact map_injective_iff.mpr e.injective heq
      · rw [length_map, ← map_drop, ← map_take] at heq
        exact map_injective_iff.mpr e.injective heq

/-- For any finite alphabet `α` of cardinality `q`, every non-overlapping code `Y` of length `n`
satisfies `Y.card ≤ maxNonOverlappingSize q n`. -/
theorem card_le_maxNonOverlappingSize_of_fintype [Fintype α] {n : ℕ}
    {Y : Finset (List α)} (hY : IsNonOverlappingCode n Y) :
    Y.card ≤ maxNonOverlappingSize (Fintype.card α) n := by
  classical
  let e := Fintype.equivFin α
  have hmap : IsNonOverlappingCode n (mapCodeEquiv e Y) :=
    (isNonOverlappingCode_mapCodeEquiv_iff e).mpr hY
  rw [← card_mapCodeEquiv e Y]
  exact card_le_maxNonOverlappingSize hmap

/-- Over any finite alphabet `α` of cardinality `q`, a code `X` is maximum iff it is
non-overlapping and `X.card = maxNonOverlappingSize q n`. -/
theorem isMaximumNonOverlappingCode_iff_card_eq_of_fintype [Fintype α] {n : ℕ}
    {X : Finset (List α)} (hX : IsNonOverlappingCode n X) :
    IsMaximumNonOverlappingCode n X ↔ X.card = maxNonOverlappingSize (Fintype.card α) n := by
  classical
  let e := Fintype.equivFin α
  constructor
  · intro hmax
    obtain ⟨M, hM⟩ := exists_isMaximumNonOverlappingCode (Fintype.card α) n
    have hM' : IsNonOverlappingCode n (mapCodeEquiv e.symm M) :=
      (isNonOverlappingCode_mapCodeEquiv_iff e.symm).mpr hM.1
    have hle1 : X.card ≤ maxNonOverlappingSize (Fintype.card α) n :=
      card_le_maxNonOverlappingSize_of_fintype hX
    have hle2 : maxNonOverlappingSize (Fintype.card α) n ≤ X.card := by
      rw [← (isMaximumNonOverlappingCode_iff_card_eq hM.1).mp hM, ← card_mapCodeEquiv e.symm M]
      exact hmax.2 _ hM'
    exact le_antisymm hle1 hle2
  · intro hcard
    exact ⟨hX, fun Y hY ↦ hcard ▸ card_le_maxNonOverlappingSize_of_fintype hY⟩

end CodeDefinitions

section WordOperations

variable {α : Type*} [DecidableEq α]

/-- Concatenation `L R` of two finite sets of words `L, R : Finset (List α)`. -/
def wordConcat (L R : Finset (List α)) : Finset (List α) :=
  (L ×ˢ R).image (fun p ↦ p.1 ++ p.2)

lemma wordConcat_def (L R : Finset (List α)) :
    wordConcat L R = (L ×ˢ R).image (fun p ↦ p.1 ++ p.2) := rfl

@[simp, grind =] lemma mem_wordConcat_iff {L R : Finset (List α)} {w : List α} :
    w ∈ wordConcat L R ↔ ∃ l ∈ L, ∃ r ∈ R, l ++ r = w := by
  simp only [wordConcat, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩

@[simp, grind =] lemma wordConcat_empty_left (R : Finset (List α)) :
    wordConcat ∅ R = ∅ := by
  ext w; simp [wordConcat_def]

@[simp, grind =] lemma wordConcat_empty_right (L : Finset (List α)) :
    wordConcat L ∅ = ∅ := by
  ext w; simp [wordConcat_def]

/-- When all words in `L` have the same length `a`, concatenation `L ×ˢ R → List α` is injective,
so `(wordConcat L R).card = L.card * R.card`. -/
theorem card_wordConcat_of_length_eq {L R : Finset (List α)} {a : ℕ}
    (hL : ∀ l ∈ L, l.length = a) :
    (wordConcat L R).card = L.card * R.card := by
  rw [wordConcat_def, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨l₁, r₁⟩ h₁ ⟨l₂, r₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  have hlen : l₁.length = l₂.length := (hL l₁ h₁.1).trans (hL l₂ h₂.1).symm
  rcases append_inj heq hlen with ⟨rfl, rfl⟩
  rfl

/-- Iterated concatenation power `L^i` of a finite set of words `L`. -/
def wordSetPow (L : Finset (List α)) : ℕ → Finset (List α)
  | 0 => {[]}
  | i + 1 => wordConcat L (wordSetPow L i)

@[simp, grind =] lemma wordSetPow_zero (L : Finset (List α)) : wordSetPow L 0 = {[]} := rfl

@[simp, grind =] lemma wordSetPow_succ (L : Finset (List α)) (i : ℕ) :
    wordSetPow L (i + 1) = wordConcat L (wordSetPow L i) := rfl

/-- Cardinality `(wordSetPow L i).card = L.card ^ i` for a uniform-length word set `L`. -/
theorem card_wordSetPow_of_length_eq {L : Finset (List α)} {a : ℕ}
    (hL : ∀ l ∈ L, l.length = a) (i : ℕ) :
    (wordSetPow L i).card = L.card ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [wordSetPow_succ, card_wordConcat_of_length_eq hL, ih, pow_succ']

end WordOperations

section BlackburnConstruction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Blackburn's non-overlapping code `C_{S, J}(n)` (S. R. Blackburn, *IEEE Trans. Inform. Theory*
61(9) (2015), 4890–4894): words `c` of length `n` over `α` whose length-`k` prefix lies in `S`,
with `c[k], c[n - 1] ∈ J`, and no contiguous factor of `(c.drop (k + 1)).take (n - k - 2)` lying
in `S`. -/
def blackburnCode (n k : ℕ) (J : Finset α) (S : Finset (List α)) : Finset (List α) :=
  (wordsOfLength α n).filter fun c ↦
    c.take k ∈ S ∧ c[k]? ∈ J.image some ∧ c[n - 1]? ∈ J.image some ∧
    ∀ u ∈ S, ¬ (u <:+: (c.drop (k + 1)).take (n - k - 2))

lemma blackburnCode_def (n k : ℕ) (J : Finset α) (S : Finset (List α)) :
    blackburnCode n k J S =
      (wordsOfLength α n).filter fun c ↦
        c.take k ∈ S ∧ c[k]? ∈ J.image some ∧ c[n - 1]? ∈ J.image some ∧
        ∀ u ∈ S, ¬ (u <:+: (c.drop (k + 1)).take (n - k - 2)) := rfl

@[simp, grind =] lemma mem_blackburnCode_iff {n k : ℕ} {J : Finset α} {S : Finset (List α)}
    {c : List α} :
    c ∈ blackburnCode n k J S ↔
      c.length = n ∧ c.take k ∈ S ∧ c[k]? ∈ J.image some ∧ c[n - 1]? ∈ J.image some ∧
      ∀ u ∈ S, ¬ (u <:+: (c.drop (k + 1)).take (n - k - 2)) := by
  simp only [blackburnCode, Finset.mem_filter, mem_wordsOfLength]

private lemma blackburnCode_drop_ne_take {n k m : ℕ} {I J : Finset α} {S : Finset (List α)}
    (hk1 : 1 ≤ k) (hIJ : _root_.Disjoint I J)
    (hS : ∀ s ∈ S, s.length = k ∧ ∀ a ∈ s, a ∈ I)
    (hm1 : 1 ≤ m) (hmn : m < n) {c₁ c₂ : List α}
    (hc₁ : c₁ ∈ blackburnCode n k J S) (hc₂ : c₂ ∈ blackburnCode n k J S) :
    c₁.drop (n - m) ≠ c₂.take m := by
  intro heq
  rcases mem_blackburnCode_iff.mp hc₁ with
    ⟨hlen₁, _, hc₁_k, hc₁_last, hc₁_noinfix⟩
  rcases mem_blackburnCode_iff.mp hc₂ with
    ⟨hlen₂, hc₂_pref, _, _, _⟩
  have hmem_I : ∀ j < k, ∀ x, c₂[j]? = some x → x ∈ I := by
    intro j hj x hx
    have htake : (c₂.take k)[j]? = some x := by
      rw [getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      exact hx
    exact (hS _ hc₂_pref).2 x (mem_of_getElem? htake)
  have hc₁_k_J : ∀ x, c₁[k]? = some x → x ∈ J := by
    intro x hx; rw [hx, Finset.mem_image] at hc₁_k
    rcases hc₁_k with ⟨y, hy, hyx⟩; exact Option.some.inj hyx ▸ hy
  have hc₁_last_J : ∀ x, c₁[n - 1]? = some x → x ∈ J := by
    intro x hx; rw [hx, Finset.mem_image] at hc₁_last
    rcases hc₁_last with ⟨y, hy, hyx⟩; exact Option.some.inj hyx ▸ hy
  by_cases hmk : m ≤ k
  · have hlt : m - 1 < c₂.length := by omega
    have htake_idx : (c₂.take m)[m - 1]? = some c₂[m - 1] := by
      rw [getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        getElem?_eq_getElem hlt]
    have hdrop_idx : (c₁.drop (n - m))[m - 1]? = c₁[n - 1]? := by
      rw [getElem?_drop]; congr 1; omega
    rw [← heq, hdrop_idx] at htake_idx
    have hI := hmem_I (m - 1) (by omega) c₂[m - 1] (getElem?_eq_getElem hlt)
    have hJ := hc₁_last_J c₂[m - 1] htake_idx
    exact Finset.disjoint_left.mp hIJ hI hJ
  · by_cases hmnk : n - k ≤ m
    · set idx := k - (n - m)
      have hlt : idx < c₂.length := by omega
      have htake_idx : (c₂.take m)[idx]? = some c₂[idx] := by
        rw [getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
          getElem?_eq_getElem hlt]
      have hdrop_idx : (c₁.drop (n - m))[idx]? = c₁[k]? := by
        rw [getElem?_drop]; congr 1; omega
      rw [← heq, hdrop_idx] at htake_idx
      have hI := hmem_I idx (by omega) c₂[idx] (getElem?_eq_getElem hlt)
      have hJ := hc₁_k_J c₂[idx] htake_idx
      exact Finset.disjoint_left.mp hIJ hI hJ
    · apply hc₁_noinfix (c₂.take k) hc₂_pref
      have htake_eq : (c₁.drop (n - m)).take k = c₂.take k := by
        rw [heq, take_take, Nat.min_eq_left (by omega)]
      rw [← htake_eq]
      let a := n - m - (k + 1)
      let b := n - 1 - (n - m + k)
      let pref := (c₁.drop (k + 1)).take a
      let mid := (c₁.drop (n - m)).take k
      let suf := (c₁.drop (n - m + k)).take b
      have hpref_len : pref.length = a := length_take_of_le (by simp [hlen₁]; omega)
      have hmid_len : mid.length = k := length_take_of_le (by simp [hlen₁]; omega)
      have hsuf_len : suf.length = b := length_take_of_le (by simp [hlen₁]; omega)
      have hdrop1 : c₁.drop (k + 1) = pref ++ c₁.drop (n - m) := by
        rw [← take_append_drop a (c₁.drop (k + 1)), drop_drop]
        congr 2; omega
      have hdrop2 : c₁.drop (n - m) = mid ++ c₁.drop (n - m + k) := by
        rw [← take_append_drop k (c₁.drop (n - m)), drop_drop]
      have hdrop3 : c₁.drop (n - m + k) = suf ++ c₁.drop (n - 1) := by
        rw [← take_append_drop b (c₁.drop (n - m + k)), drop_drop]
        congr 2; omega
      have hdecomp : c₁.drop (k + 1) = (pref ++ mid ++ suf) ++ c₁.drop (n - 1) := by
        rw [hdrop1, hdrop2, hdrop3, ← append_assoc, ← append_assoc]
      have htot : (pref ++ mid ++ suf).length = n - k - 2 := by
        simp only [length_append, hpref_len, hmid_len, hsuf_len]; omega
      have htake_box : (c₁.drop (k + 1)).take (n - k - 2) = pref ++ mid ++ suf := by
        rw [hdecomp, ← htot, take_left]
      rw [htake_box]
      exact ⟨pref, suf, rfl⟩

/-- For `1 ≤ k`, disjoint subsets `I, J ⊆ α`, and `S ⊆ I^k`, `blackburnCode n k J S` is a
non-overlapping code of length `n` (Blackburn 2015, Construction 1). -/
theorem isNonOverlappingCode_blackburnCode {n k : ℕ} {I J : Finset α} {S : Finset (List α)}
    (hk1 : 1 ≤ k) (hIJ : _root_.Disjoint I J)
    (hS : ∀ s ∈ S, s.length = k ∧ ∀ a ∈ s, a ∈ I) :
    IsNonOverlappingCode n (blackburnCode n k J S) := by
  refine ⟨fun c hc ↦ (mem_blackburnCode_iff.mp hc).1, fun c₁ hc₁ c₂ hc₂ m hm ↦ ?_⟩
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
  have hlen₁ : c₁.length = n := (mem_blackburnCode_iff.mp hc₁).1
  have hlen₂ : c₂.length = n := (mem_blackburnCode_iff.mp hc₂).1
  rw [hlen₁] at hmn ⊢
  rw [hlen₂]
  exact ⟨blackburnCode_drop_ne_take hk1 hIJ hS hm1 hmn hc₁ hc₂,
    blackburnCode_drop_ne_take hk1 hIJ hS hm1 hmn hc₂ hc₁⟩

omit [Fintype α] in
private lemma mem_wordSetPow_singleton_image_iff {I : Finset α} :
    ∀ (m : ℕ) (u : List α), u ∈ wordSetPow (I.image fun a ↦ [a]) m ↔
      u.length = m ∧ ∀ a ∈ u, a ∈ I
  | 0, u => by
    simp only [wordSetPow_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ by subst h; simp, fun ⟨hl, _⟩ ↦ length_eq_zero_iff.mp hl⟩
  | m + 1, u => by
    simp only [wordSetPow_succ, mem_wordConcat_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, v, hv, rfl⟩
      rcases (mem_wordSetPow_singleton_image_iff m v).mp hv with ⟨hvlen, hvI⟩
      refine ⟨by simp [hvlen], fun x hx ↦ ?_⟩
      rcases mem_cons.mp hx with rfl | hxv
      · exact ha
      · exact hvI x hxv
    · rintro ⟨hlen, huI⟩
      cases u with
      | nil => simp at hlen
      | cons a v =>
        simp only [length_cons] at hlen
        exact ⟨[a], ⟨a, huI a mem_cons_self, rfl⟩, v,
          (mem_wordSetPow_singleton_image_iff m v).mpr
            ⟨by omega, fun x hx ↦ huI x (mem_cons_of_mem _ hx)⟩, rfl⟩

/-- Cardinality of `blackburnCode n (n - 1) J (I^{n-1})` equals `J.card * I.card ^ (n - 1)` when
`2 ≤ n`. -/
theorem card_blackburnCode_top {n : ℕ} (hn : 2 ≤ n) (I J : Finset α) :
    (blackburnCode n (n - 1) J (wordSetPow (I.image fun a ↦ [a]) (n - 1))).card =
      J.card * I.card ^ (n - 1) := by
  set S := wordSetPow (I.image fun a ↦ [a]) (n - 1)
  have hbij : blackburnCode n (n - 1) J S = wordConcat S (J.image fun b ↦ [b]) := by
    ext c
    rw [mem_blackburnCode_iff, mem_wordConcat_iff]
    constructor
    · rintro ⟨hlen, htake, _, hclast, _⟩
      simp only [Finset.mem_image] at hclast
      rcases hclast with ⟨b, hbJ, hcb⟩
      have hsplit := take_append_drop (n - 1) c
      have hdrop : c.drop (n - 1) = [b] := by
        have hget : c[n - 1]'(by omega) = b :=
          Option.some.inj ((getElem?_eq_getElem (by omega)).symm.trans hcb.symm)
        rw [drop_eq_getElem_cons (by omega), hget, drop_eq_nil_of_le (by omega)]
      exact ⟨c.take (n - 1), htake, [b], Finset.mem_image.mpr ⟨b, hbJ, rfl⟩,
        by rwa [hdrop] at hsplit⟩
    · rintro ⟨u, huS, v, hvJ, rfl⟩
      rcases Finset.mem_image.mp hvJ with ⟨b, hbJ, rfl⟩
      have hulen : u.length = n - 1 := ((mem_wordSetPow_singleton_image_iff (n - 1) u).mp huS).1
      have hlen : (u ++ [b]).length = n := by simp [hulen]; omega
      have htake : (u ++ [b]).take (n - 1) ∈ S := by rw [← hulen, take_left]; exact huS
      have hlast : (u ++ [b])[n - 1]? ∈ J.image some := by
        rw [getElem?_append_right (by omega), hulen, Nat.sub_self]
        exact Finset.mem_image_of_mem some hbJ
      refine ⟨hlen, htake, hlast, hlast, fun w hwS hinf ↦ ?_⟩
      have hwlen : w.length = n - 1 := ((mem_wordSetPow_singleton_image_iff (n - 1) w).mp hwS).1
      have hsub0 : n - (n - 1) - 2 = 0 := by omega
      rw [hsub0, take_zero] at hinf
      have := hinf.length_le
      simp only [length_nil, hwlen] at this
      omega
  have hSlen : ∀ s ∈ S, s.length = n - 1 :=
    fun s hs ↦ ((mem_wordSetPow_singleton_image_iff (n - 1) s).mp hs).1
  have hS_card : S.card = I.card ^ (n - 1) := by
    rw [card_wordSetPow_of_length_eq (a := 1) (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; rfl),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (cons.inj h).1)]
  have hJ_card : (J.image fun b ↦ [b]).card = J.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ (cons.inj h).1)
  rw [hbij, card_wordConcat_of_length_eq hSlen, hS_card, hJ_card, Nat.mul_comm]

end BlackburnConstruction

section TwoLetterExactAndConjecture

/-- Exact maximum cardinality of two-letter `q`-ary non-overlapping codes (Blackburn, *IEEE Trans.
Inform. Theory* 61(9) (2015), Theorem 3): `S(q, 2) = (q / 2) * ((q + 1) / 2)`. -/
theorem maxNonOverlappingSize_two (q : ℕ) :
    maxNonOverlappingSize q 2 = (q / 2) * ((q + 1) / 2) := by
  by_cases hq2 : q < 2
  · have hemp : nonOverlappingCodes q 2 = {∅} := by
      ext X
      simp only [mem_nonOverlappingCodes_iff, Finset.mem_singleton]
      constructor
      · intro hX
        ext w
        simp only [Finset.notMem_empty, iff_false]
        intro hw
        have hlen := hX.1 w hw
        have hno := (hX.2 w hw w hw 1 (by rw [hlen]; decide)).1
        cases w with
        | nil => simp at hlen
        | cons a w1 =>
          cases w1 with
          | nil => simp at hlen
          | cons b w2 =>
            cases w2 with
            | cons _ _ => simp at hlen
            | nil =>
              have hab : a = b := Fin.ext (by omega)
              subst hab
              exact hno rfl
      · rintro rfl; exact isNonOverlappingCode_empty 2
    have hq0 : q / 2 = 0 := by omega
    simp [maxNonOverlappingSize_def, hemp, hq0]
  · push Not at hq2
    apply le_antisymm
    · refine Finset.sup_le fun X hX ↦ ?_
      replace hX := mem_nonOverlappingCodes_iff.mp hX
      let A : Finset (Fin q) := Finset.univ.filter fun a ↦ ∃ b, [a, b] ∈ X
      let B : Finset (Fin q) := Finset.univ.filter fun b ↦ ∃ a, [a, b] ∈ X
      have hdisj : _root_.Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        rcases hxA with ⟨b, hxb⟩
        rcases hxB with ⟨a, hax⟩
        exact (hX.2 [a, x] hax [x, b] hxb 1 (by simp)).1 rfl
      have hsum : A.card + B.card ≤ q := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by simp)
      have hsub : X ⊆ (A ×ˢ B).image (fun p ↦ [p.1, p.2]) := by
        intro w hw
        have hlen := hX.1 w hw
        cases w with
        | nil => simp at hlen
        | cons a w1 =>
          cases w1 with
          | nil => simp at hlen
          | cons b w2 =>
            cases w2 with
            | cons _ _ => simp at hlen
            | nil =>
              exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hw⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, hw⟩⟩, rfl⟩
      have hcard_le : X.card ≤ A.card * B.card :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hquad : A.card * B.card ≤ (q / 2) * ((q + 1) / 2) := by
        have hmod := Nat.div_add_mod q 2
        have hrem : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hrem with heven | hodd
        · have h1 : (q + 1) / 2 = q / 2 := by omega
          rw [h1]
          have hsq : 0 ≤ ((A.card : ℤ) - (q / 2 : ℤ)) ^ 2 := sq_nonneg _
          have hsum_z : (A.card : ℤ) + (B.card : ℤ) ≤ 2 * (q / 2 : ℤ) := by omega
          have hmul_z : (A.card : ℤ) * (B.card : ℤ) ≤ (q / 2 : ℤ) * (q / 2 : ℤ) := by nlinarith
          exact_mod_cast hmul_z
        · have h1 : (q + 1) / 2 = q / 2 + 1 := by omega
          rw [h1]
          have hsq : 0 ≤ (2 * (A.card : ℤ) - (2 * (q / 2 : ℤ) + 1)) ^ 2 - 1 := by
            have hneq : 2 * (A.card : ℤ) - (2 * (q / 2 : ℤ) + 1) ≠ 0 := by omega
            have hpos : 0 < (2 * (A.card : ℤ) - (2 * (q / 2 : ℤ) + 1)) ^ 2 := sq_pos_of_ne_zero hneq
            omega
          have hsum_z : (A.card : ℤ) + (B.card : ℤ) ≤ 2 * (q / 2 : ℤ) + 1 := by omega
          have hmul_z : (A.card : ℤ) * (B.card : ℤ) ≤ (q / 2 : ℤ) * ((q / 2 : ℤ) + 1) := by
            nlinarith
          exact_mod_cast hmul_z
      exact hcard_le.trans hquad
    · obtain ⟨I, hIsub, hIcard⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
          (show q / 2 ≤ (Finset.univ : Finset (Fin q)).card by simp; omega)
      set J := (Finset.univ : Finset (Fin q)) \ I
      have hJcard : J.card = (q + 1) / 2 := by
        rw [Finset.card_sdiff_of_subset hIsub, Finset.card_univ, Fintype.card_fin, hIcard]
        omega
      set S := wordSetPow (I.image fun a ↦ [a]) 1
      have hS : ∀ s ∈ S, s.length = 1 ∧ ∀ a ∈ s, a ∈ I := by
        intro s hs
        rcases (mem_wordSetPow_singleton_image_iff (I := I) 1 s).mp hs with ⟨hl, hmem⟩
        exact ⟨hl, hmem⟩
      have hno := isNonOverlappingCode_blackburnCode (n := 2) (k := 1) (I := I) (J := J) le_rfl
        disjoint_sdiff_self_right hS
      have hcard := card_blackburnCode_top (n := 2) le_rfl I J
      rw [show 2 - 1 = 1 by rfl, pow_one, hIcard, hJcard, Nat.mul_comm] at hcard
      exact hcard ▸ card_le_maxNonOverlappingSize hno

/-- Blackburn's conjecture at fixed `(q, n)` (S. R. Blackburn, *IEEE Trans. Inform. Theory* 61(9)
(2015), p. 4893): there exists a partition `(I, J)` of `Fin q` into two disjoint nonempty parts
such that Blackburn's construction `blackburnCode n (n - 1) J (I^{n-1})` with `k = n - 1` is a
maximum `q`-ary non-overlapping code of length `n`. -/
def BlackburnNonOverlappingConjectureAt (q n : ℕ) : Prop :=
  ∃ I J : Finset (Fin q),
    I ∪ J = Finset.univ ∧ _root_.Disjoint I J ∧ I.Nonempty ∧ J.Nonempty ∧
    IsMaximumNonOverlappingCode n
      (blackburnCode n (n - 1) J (wordSetPow (I.image fun a ↦ [a]) (n - 1)))

lemma blackburnNonOverlappingConjectureAt_def (q n : ℕ) :
    BlackburnNonOverlappingConjectureAt q n =
      (∃ I J : Finset (Fin q),
        I ∪ J = Finset.univ ∧ _root_.Disjoint I J ∧ I.Nonempty ∧ J.Nonempty ∧
        IsMaximumNonOverlappingCode n
          (blackburnCode n (n - 1) J (wordSetPow (I.image fun a ↦ [a]) (n - 1)))) := rfl

@[simp, grind =] lemma blackburnNonOverlappingConjectureAt_iff {q n : ℕ} :
    BlackburnNonOverlappingConjectureAt q n ↔
      ∃ I J : Finset (Fin q),
        I ∪ J = Finset.univ ∧ _root_.Disjoint I J ∧ I.Nonempty ∧ J.Nonempty ∧
        IsMaximumNonOverlappingCode n
          (blackburnCode n (n - 1) J (wordSetPow (I.image fun a ↦ [a]) (n - 1))) := Iff.rfl

/-- Blackburn's non-overlapping code conjecture (S. R. Blackburn, *IEEE Trans. Inform. Theory*
61(9) (2015), p. 4893): for every codeword length `n ≥ 3`, there exists a threshold `q₀` such that
for all alphabet sizes `q ≥ q₀`, a maximum `q`-ary non-overlapping code of length `n` is given by
Blackburn's construction with `k = n - 1`. -/
def BlackburnNonOverlappingConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → BlackburnNonOverlappingConjectureAt q n

lemma blackburnNonOverlappingConjecture_def :
    BlackburnNonOverlappingConjecture =
      (∀ n : ℕ, 3 ≤ n → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → BlackburnNonOverlappingConjectureAt q n) := rfl

@[simp, grind =] lemma blackburnNonOverlappingConjecture_iff :
    BlackburnNonOverlappingConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → BlackburnNonOverlappingConjectureAt q n :=
  Iff.rfl

/-- Unconditionally proved `n = 2` base case (Blackburn 2015, Theorem 3): for every `q ≥ 2`,
Blackburn's construction with `k = 1` and `|I| = q / 2` yields a maximum two-letter `q`-ary
non-overlapping code. -/
theorem exists_isMaximum_blackburnCode_two {q : ℕ} (hq : 2 ≤ q) :
    BlackburnNonOverlappingConjectureAt q 2 := by
  obtain ⟨I, hIsub, hIcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
      (show q / 2 ≤ (Finset.univ : Finset (Fin q)).card by simp; omega)
  set J := (Finset.univ : Finset (Fin q)) \ I
  have hJcard : J.card = (q + 1) / 2 := by
    rw [Finset.card_sdiff_of_subset hIsub, Finset.card_univ, Fintype.card_fin, hIcard]
    omega
  set S := wordSetPow (I.image fun a ↦ [a]) 1
  have hS : ∀ s ∈ S, s.length = 1 ∧ ∀ a ∈ s, a ∈ I := by
    intro s hs
    exact (mem_wordSetPow_singleton_image_iff (I := I) 1 s).mp hs
  have hno := isNonOverlappingCode_blackburnCode (n := 2) (k := 1) (I := I) (J := J) le_rfl
    disjoint_sdiff_self_right hS
  have hcard := card_blackburnCode_top (n := 2) le_rfl I J
  rw [show 2 - 1 = 1 by rfl, pow_one, hIcard, hJcard, Nat.mul_comm] at hcard
  refine ⟨I, J, Finset.union_sdiff_of_subset hIsub, disjoint_sdiff_self_right,
    Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), ?_⟩
  exact (isMaximumNonOverlappingCode_iff_card_eq hno).mpr
    (hcard.trans (maxNonOverlappingSize_two q).symm)

end TwoLetterExactAndConjecture

end List
