module

public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Palindromic Factors and Scattered Palindromic Subwords

This module develops the finite-word combinatorics of contiguous palindromic factors and
scattered palindromic subwords over an alphabet `α`:

1. **Index-reversal characterization**: `List.palindrome_iff_getElem_rev` characterizes
   `List.Palindrome` by mirror-index equality `w[i] = w[w.length - 1 - i]`.
2. **Contiguous palindromic factors (`P(w)`)**: `List.infixes` enumerates all contiguous factors
   `u <:+: w`, `List.palSubwords` collects all nonempty palindromic contiguous factors, and
   `List.palSubwordCount` gives their cardinality `P(w)`.
3. **Scattered palindromic subwords (`SP(w)`)**: `List.scatteredPalSubwords` collects all nonempty
   palindromic sublists `u <+ w`, and `List.scatteredPalSubwordCount` gives their cardinality
   `SP(w)`.
4. **Palindromic complexity bounds**:
   - Inclusion `P(w) ≤ SP(w)` (`List.palSubwords_subset_scatteredPalSubwords`,
     `List.palSubwordCount_le_scatteredPalSubwordCount`).
   - **Droubay–Justin–Pirillo theorem**: `List.palSubwordCount_le_length` (`P(w) ≤ |w|`), via the
     single-new-palindrome step bound `List.palSubwordCount_append_sub_le_one`.
   - **Mahalingam–Pandoh lower bound**: `List.length_le_scatteredPalSubwordCount` (`|w| ≤ SP(w)`),
     combined into `List.palSubwordCount_le_length_le_scatteredPalSubwordCount`.
   - **Mahalingam–Pandoh Fibonacci increment bound**: `List.scatteredPalSubwordCount_le_fib_sub_one`
     (`SP(w) ≤ F_{|w| + 2} - 1`), `List.scatteredPalSubwordCount_append_sub_le_fib`
     (`SP(w ++ [a]) - SP(w) ≤ F_{|w| + 1}`), and
     `List.scatteredPalSubwordCount_append_sub_le_fib_of_length_eq`.
5. **Benchmark witnesses**: exact values on `[0, 1, 0, 0]`, `[0, 1, 0, 1]` (strict separation
   `P < SP`), and sharpness of the Fibonacci increment bound on `[0, 1, 2, 1]` + `0`.

## Main declarations

- `List.palindrome_iff_getElem_rev`: mirror-index characterization of `List.Palindrome`.
- `List.infixes`, `List.infixes_def`, `List.mem_infixes_iff`: finite set of contiguous factors.
- `List.palSubwords`, `List.palSubwords_def`, `List.mem_palSubwords_iff`, `List.palSubwordCount`,
  `List.palSubwordCount_def`, `List.palSubwordCount_nil`, `List.palSubwordCount_singleton`,
  `List.palSubwordCount_eq_zero_iff`, `List.palSubwordCount_pos_iff`:
  contiguous nonempty palindromic factors and their count `P(w)`.
- `List.scatteredPalSubwords`, `List.scatteredPalSubwords_def`,
  `List.mem_scatteredPalSubwords_iff`, `List.scatteredPalSubwordCount`,
  `List.scatteredPalSubwordCount_def`, `List.scatteredPalSubwordCount_nil`,
  `List.scatteredPalSubwordCount_singleton`, `List.scatteredPalSubwordCount_eq_zero_iff`,
  `List.scatteredPalSubwordCount_pos_iff`: scattered nonempty palindromic subwords and `SP(w)`.
- `List.palSubwords_subset_scatteredPalSubwords`,
  `List.palSubwordCount_le_scatteredPalSubwordCount`,
  `List.palSubwordCount_append_sub_le_one`, `List.palSubwordCount_le_length`,
  `List.length_le_scatteredPalSubwordCount`,
  `List.palSubwordCount_le_length_le_scatteredPalSubwordCount`: Droubay–Justin–Pirillo and
  Mahalingam–Pandoh complexity inequalities.
- `List.scatteredPalSubwordCount_le_fib_sub_one`,
  `List.scatteredPalSubwordCount_append_sub_le_fib`,
  `List.scatteredPalSubwordCount_append_sub_le_fib_of_length_eq`: Mahalingam–Pandoh Fibonacci
  bounds.
- `List.palindrome_zero_one_zero`, `List.not_palindrome_zero_one`,
  `List.palSubwordCount_zero_one_zero_zero`, `List.scatteredPalSubwordCount_zero_one_zero_zero`,
  `List.palSubwordCount_zero_one_zero_one`, `List.scatteredPalSubwordCount_zero_one_zero_one`,
  `List.palSubwordCount_zero_one_zero_one_lt_scatteredPalSubwordCount`,
  `List.palSubwordCount_zero_one_two_zero_lt_length`,
  `List.scatteredPalSubwordCount_zero_one_two_eq_length`,
  `List.scatteredPalSubwordCount_zero_one_two_one_zero_sub`: concrete benchmark witnesses.

## References

* Duaa Abdullah, Jasem Hamoud, *Dynamic and Programmatic Analysis of Fibonacci Word Density*,
  arXiv:2504.04087 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section PalindromeCharacterization

variable {α : Type*}

/-- A finite word `w : List α` is a palindrome if and only if `w[i] = w[w.length - 1 - i]` for
every valid index `i < w.length`. -/
theorem palindrome_iff_getElem_rev (w : List α) :
    w.Palindrome ↔ ∀ (i : ℕ) (hi : i < w.length), w[i] = w[w.length - 1 - i] := by
  rw [Palindrome.iff_reverse_eq]
  constructor
  · intro h i hi
    have hi_rev : i < w.reverse.length := by simpa only [length_reverse] using hi
    have hget : w.reverse[i]? = w[i]? := congrArg (fun l : List α ↦ l[i]?) h
    rw [getElem?_eq_getElem hi_rev, getElem?_eq_getElem hi, getElem_reverse] at hget
    exact (Option.some.inj hget).symm
  · intro h
    refine ext_getElem length_reverse fun i hi₁ hi₂ ↦ ?_
    rw [getElem_reverse]
    exact (h i hi₂).symm

end PalindromeCharacterization

section ContiguousPalindromes

variable {α : Type*} [DecidableEq α]

/-- The finite set of all contiguous factors (infixes) `(w.drop i).take j` of `w : List α`. -/
def infixes (w : List α) : Finset (List α) :=
  (Finset.range (w.length + 1)).biUnion fun i ↦
    (Finset.range (w.length + 1 - i)).image fun j ↦ (w.drop i).take j

/-- Definitional unfolding of `List.infixes`. -/
lemma infixes_def (w : List α) :
    w.infixes = (Finset.range (w.length + 1)).biUnion fun i ↦
      (Finset.range (w.length + 1 - i)).image fun j ↦ (w.drop i).take j :=
  rfl

/-- A list `u` belongs to `w.infixes` if and only if `u` is a contiguous infix of `w`. -/
@[simp, grind =]
theorem mem_infixes_iff {u w : List α} : u ∈ w.infixes ↔ u <:+: w := by
  rw [infixes_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hj⟩
    rw [Finset.mem_image] at hj
    rcases hj with ⟨j, _, rfl⟩
    exact (take_prefix j (w.drop i)).isInfix.trans (drop_suffix i w).isInfix
  · rintro ⟨s, t, hst⟩
    have hlen : s.length + u.length + t.length = w.length := by
      have := congrArg length hst
      simpa only [length_append] using this
    refine ⟨s.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨u.length,
      Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [← hst, append_assoc, drop_left, take_left]

/-- The finite set of all contiguous factors of `[]` is `{[]}`. -/
@[simp]
lemma infixes_nil : ([] : List α).infixes = {[]} := by
  ext u
  simp

/-- Monotonicity of `List.infixes` under contiguous infix inclusion. -/
lemma infixes_subset_of_infix {u v : List α} (h : u <:+: v) : u.infixes ⊆ v.infixes := by
  intro x hx
  rw [mem_infixes_iff] at hx ⊢
  exact hx.trans h

/-- The finite set of all nonempty contiguous palindromic factors of `w : List α`. -/
def palSubwords (w : List α) : Finset (List α) :=
  w.infixes.filter fun u ↦ u ≠ [] ∧ u.Palindrome

/-- Definitional unfolding of `List.palSubwords`. -/
lemma palSubwords_def (w : List α) :
    w.palSubwords = w.infixes.filter fun u ↦ u ≠ [] ∧ u.Palindrome :=
  rfl

/-- A word `u` belongs to `w.palSubwords` if and only if `u` is a nonempty palindromic infix of
`w`. -/
@[simp, grind =]
theorem mem_palSubwords_iff {u w : List α} :
    u ∈ w.palSubwords ↔ u <:+: w ∧ u ≠ [] ∧ u.Palindrome := by
  rw [palSubwords_def, Finset.mem_filter, mem_infixes_iff]

/-- The empty word has no nonempty contiguous palindromic factors. -/
@[simp]
lemma palSubwords_nil : ([] : List α).palSubwords = ∅ := by
  ext u
  simp only [mem_palSubwords_iff, infix_nil, Finset.notMem_empty, iff_false, not_and]
  rintro rfl h
  exact (h rfl).elim

/-- A single-letter word `[a]` has `[a]` as its unique nonempty contiguous palindromic factor. -/
@[simp]
lemma palSubwords_singleton (a : α) : ([a] : List α).palSubwords = {[a]} := by
  ext u
  rw [mem_palSubwords_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨s, t, hst⟩, hne, _⟩
    have hlen : s.length + u.length + t.length = 1 := by
      have := congrArg length hst
      simpa only [length_append, length_cons, length_nil] using this
    have hpos : 0 < u.length := length_pos_of_ne_nil hne
    have hs : s = [] := length_eq_zero_iff.mp (by omega)
    have ht : t = [] := length_eq_zero_iff.mp (by omega)
    simpa only [hs, ht, nil_append, append_nil] using hst
  · rintro rfl
    exact ⟨infix_refl [a], cons_ne_nil a [], Palindrome.singleton a⟩

/-- Monotonicity of `List.palSubwords` under contiguous infix inclusion. -/
lemma palSubwords_subset_of_infix {u v : List α} (h : u <:+: v) :
    u.palSubwords ⊆ v.palSubwords := by
  intro x hx
  rw [mem_palSubwords_iff] at hx ⊢
  exact ⟨hx.1.trans h, hx.2⟩

/-- Reversing a word preserves its set of nonempty contiguous palindromic factors. -/
@[simp]
lemma palSubwords_reverse (w : List α) : w.reverse.palSubwords = w.palSubwords := by
  ext u
  simp only [mem_palSubwords_iff]
  constructor <;> rintro ⟨hinf, hne, hpal⟩ <;> refine ⟨?_, hne, hpal⟩
  · have h := hinf.reverse
    simpa only [reverse_reverse, hpal.reverse_eq] using h
  · have h := hinf.reverse
    simpa only [hpal.reverse_eq] using h

/-- The number `P(w)` of distinct nonempty contiguous palindromic factors of `w : List α`. -/
def palSubwordCount (w : List α) : ℕ :=
  w.palSubwords.card

/-- Definitional unfolding of `List.palSubwordCount`. -/
lemma palSubwordCount_def (w : List α) : w.palSubwordCount = w.palSubwords.card :=
  rfl

/-- The empty word has `0` nonempty contiguous palindromic factors. -/
@[simp]
lemma palSubwordCount_nil : palSubwordCount ([] : List α) = 0 := by
  simp [palSubwordCount_def]

/-- A single-letter word `[a]` has exactly `1` nonempty contiguous palindromic factor. -/
@[simp]
lemma palSubwordCount_singleton (a : α) : palSubwordCount [a] = 1 := by
  simp [palSubwordCount_def]

/-- Monotonicity of `List.palSubwordCount` under contiguous infix inclusion. -/
lemma palSubwordCount_le_of_infix {u v : List α} (h : u <:+: v) :
    u.palSubwordCount ≤ v.palSubwordCount :=
  Finset.card_le_card (palSubwords_subset_of_infix h)

/-- Reversing a word preserves its contiguous palindromic factor count `P(w)`. -/
@[simp]
lemma palSubwordCount_reverse (w : List α) : w.reverse.palSubwordCount = w.palSubwordCount := by
  simp [palSubwordCount_def]

/-- A finite word has `palSubwordCount w = 0` if and only if `w = []`. -/
@[simp]
lemma palSubwordCount_eq_zero_iff (w : List α) : w.palSubwordCount = 0 ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons a t =>
      have hmem : [a] ∈ (a :: t).palSubwords := by
        rw [mem_palSubwords_iff]
        exact ⟨⟨[], t, rfl⟩, cons_ne_nil a [], palindrome_of_length_le_one (by simp)⟩
      have hpos : 0 < (a :: t).palSubwordCount := Finset.card_pos.mpr ⟨[a], hmem⟩
      omega
  · rintro rfl
    exact palSubwordCount_nil

/-- A finite word has positive contiguous palindromic factor count if and only if it is nonempty. -/
lemma palSubwordCount_pos_iff (w : List α) : 0 < w.palSubwordCount ↔ w ≠ [] := by
  rw [Nat.pos_iff_ne_zero, ne_eq, palSubwordCount_eq_zero_iff]

end ContiguousPalindromes

section ScatteredPalindromes

variable {α : Type*} [DecidableEq α]

/-- The finite set of all nonempty scattered palindromic subwords (sublists) of `w : List α`. -/
def scatteredPalSubwords (w : List α) : Finset (List α) :=
  w.sublists.toFinset.filter fun u ↦ u ≠ [] ∧ u.Palindrome

/-- Definitional unfolding of `List.scatteredPalSubwords`. -/
lemma scatteredPalSubwords_def (w : List α) :
    w.scatteredPalSubwords = w.sublists.toFinset.filter fun u ↦ u ≠ [] ∧ u.Palindrome :=
  rfl

/-- A word `u` belongs to `w.scatteredPalSubwords` if and only if `u` is a nonempty palindromic
sublist of `w`. -/
@[simp, grind =]
theorem mem_scatteredPalSubwords_iff {u w : List α} :
    u ∈ w.scatteredPalSubwords ↔ u <+ w ∧ u ≠ [] ∧ u.Palindrome := by
  rw [scatteredPalSubwords_def, Finset.mem_filter, mem_toFinset, mem_sublists]

/-- The empty word has no nonempty scattered palindromic subwords. -/
@[simp]
lemma scatteredPalSubwords_nil : ([] : List α).scatteredPalSubwords = ∅ := by
  ext u
  simp only [mem_scatteredPalSubwords_iff, sublist_nil, Finset.notMem_empty, iff_false, not_and]
  rintro rfl h
  exact (h rfl).elim

/-- A single-letter word `[a]` has `[a]` as its unique nonempty scattered palindromic subword. -/
@[simp]
lemma scatteredPalSubwords_singleton (a : α) : ([a] : List α).scatteredPalSubwords = {[a]} := by
  ext u
  rw [mem_scatteredPalSubwords_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hne, _⟩
    have h1 : u.length ≤ 1 := by simpa using hsub.length_le
    have h2 : 1 ≤ u.length := length_pos_of_ne_nil hne
    have ha1 : ([a] : List α).length = 1 := rfl
    exact hsub.eq_of_length (by omega)
  · rintro rfl
    exact ⟨Sublist.refl [a], cons_ne_nil a [], Palindrome.singleton a⟩

/-- Monotonicity of `List.scatteredPalSubwords` under sublist inclusion. -/
lemma scatteredPalSubwords_subset_of_sublist {u v : List α} (h : u <+ v) :
    u.scatteredPalSubwords ⊆ v.scatteredPalSubwords := by
  intro x hx
  rw [mem_scatteredPalSubwords_iff] at hx ⊢
  exact ⟨hx.1.trans h, hx.2⟩

/-- Reversing a word preserves its set of nonempty scattered palindromic subwords. -/
@[simp]
lemma scatteredPalSubwords_reverse (w : List α) :
    w.reverse.scatteredPalSubwords = w.scatteredPalSubwords := by
  ext u
  simp only [mem_scatteredPalSubwords_iff]
  constructor <;> rintro ⟨hsub, hne, hpal⟩ <;> refine ⟨?_, hne, hpal⟩
  · have h := hsub.reverse
    simpa only [reverse_reverse, hpal.reverse_eq] using h
  · have h := hsub.reverse
    simpa only [hpal.reverse_eq] using h

/-- The number `SP(w)` of distinct nonempty scattered palindromic subwords of `w : List α`. -/
def scatteredPalSubwordCount (w : List α) : ℕ :=
  w.scatteredPalSubwords.card

/-- Definitional unfolding of `List.scatteredPalSubwordCount`. -/
lemma scatteredPalSubwordCount_def (w : List α) :
    w.scatteredPalSubwordCount = w.scatteredPalSubwords.card :=
  rfl

/-- The empty word has `0` nonempty scattered palindromic subwords. -/
@[simp]
lemma scatteredPalSubwordCount_nil : scatteredPalSubwordCount ([] : List α) = 0 := by
  simp [scatteredPalSubwordCount_def]

/-- A single-letter word `[a]` has exactly `1` nonempty scattered palindromic subword. -/
@[simp]
lemma scatteredPalSubwordCount_singleton (a : α) : scatteredPalSubwordCount [a] = 1 := by
  simp [scatteredPalSubwordCount_def]

/-- Monotonicity of `List.scatteredPalSubwordCount` under sublist inclusion. -/
lemma scatteredPalSubwordCount_le_of_sublist {u v : List α} (h : u <+ v) :
    u.scatteredPalSubwordCount ≤ v.scatteredPalSubwordCount :=
  Finset.card_le_card (scatteredPalSubwords_subset_of_sublist h)

/-- Reversing a word preserves its scattered palindromic subword count `SP(w)`. -/
@[simp]
lemma scatteredPalSubwordCount_reverse (w : List α) :
    w.reverse.scatteredPalSubwordCount = w.scatteredPalSubwordCount := by
  simp [scatteredPalSubwordCount_def]

/-- A finite word has `scatteredPalSubwordCount w = 0` if and only if `w = []`. -/
@[simp]
lemma scatteredPalSubwordCount_eq_zero_iff (w : List α) :
    w.scatteredPalSubwordCount = 0 ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons a t =>
      have hmem : [a] ∈ (a :: t).scatteredPalSubwords := by
        rw [mem_scatteredPalSubwords_iff]
        exact ⟨singleton_sublist.mpr mem_cons_self, cons_ne_nil a [],
          palindrome_of_length_le_one (by simp)⟩
      have hpos : 0 < (a :: t).scatteredPalSubwordCount := Finset.card_pos.mpr ⟨[a], hmem⟩
      omega
  · rintro rfl
    exact scatteredPalSubwordCount_nil

/-- A finite word has positive scattered palindromic subword count if and only if it is nonempty. -/
lemma scatteredPalSubwordCount_pos_iff (w : List α) :
    0 < w.scatteredPalSubwordCount ↔ w ≠ [] := by
  rw [Nat.pos_iff_ne_zero, ne_eq, scatteredPalSubwordCount_eq_zero_iff]

end ScatteredPalindromes

section CoreTheorems

variable {α : Type*} [DecidableEq α]

/-- Every nonempty contiguous palindromic factor of `w` is a nonempty scattered palindromic
subword of `w`. -/
theorem palSubwords_subset_scatteredPalSubwords (w : List α) :
    w.palSubwords ⊆ w.scatteredPalSubwords := by
  intro u hu
  rw [mem_palSubwords_iff] at hu
  rw [mem_scatteredPalSubwords_iff]
  exact ⟨hu.1.sublist, hu.2⟩

/-- For every finite word `w`, `w.palSubwordCount ≤ w.scatteredPalSubwordCount` (`P(w) ≤ SP(w)`).
-/
theorem palSubwordCount_le_scatteredPalSubwordCount (w : List α) :
    w.palSubwordCount ≤ w.scatteredPalSubwordCount :=
  Finset.card_le_card (palSubwords_subset_scatteredPalSubwords w)

omit [DecidableEq α] in
private lemma isSuffix_of_isInfix_append_singleton_of_not_isInfix
    {u w : List α} {a : α} (h : u <:+: w ++ [a]) (hn : ¬ u <:+: w) : u <:+ w ++ [a] := by
  rcases h with ⟨s, t, hst⟩
  induction t using reverseRecOn with
  | nil => exact ⟨s, by simpa only [append_nil] using hst⟩
  | append_singleton t' b _ =>
    exfalso
    apply hn
    refine ⟨s, t', ?_⟩
    have h' : (s ++ u ++ t') ++ [b] = w ++ [a] := by simpa only [append_assoc] using hst
    exact append_inj_left' h' (by simp)

omit [DecidableEq α] in
private lemma isInfix_of_suffix_append_singleton_of_palindrome
    {u v w : List α} {a : α} (hu_suf : u <:+ w ++ [a]) (hv_suf : v <:+ w ++ [a])
    (hlt : u.length < v.length) (hu_pal : u.Palindrome) (hv_pal : v.Palindrome) :
    u <:+: w := by
  rcases hu_suf with ⟨l₁, hl₁⟩
  rcases hv_suf with ⟨l₂, hl₂⟩
  have hl₁_len : l₁.length + u.length = (w ++ [a]).length := by
    simpa only [length_append] using congrArg length hl₁
  have hl₂_len : l₂.length + v.length = (w ++ [a]).length := by
    simpa only [length_append] using congrArg length hl₂
  have hu_suf_v : u <:+ v := by
    have hv_eq : l₁.drop l₂.length ++ u = v := by
      have h1 : (l₂ ++ v).drop l₂.length = v := drop_left
      have hle : l₂.length ≤ l₁.length := by omega
      have h2 : (l₁ ++ u).drop l₂.length = l₁.drop l₂.length ++ u := by
        rw [drop_append, Nat.sub_eq_zero_of_le hle, drop_zero]
      rw [← h1, hl₂, ← hl₁, h2]
    exact ⟨l₁.drop l₂.length, hv_eq⟩
  rcases hu_suf_v with ⟨x, hxv⟩
  have hx_ne : x ≠ [] := by
    intro hx
    rw [hx, nil_append] at hxv
    rw [hxv] at hlt
    exact lt_irrefl _ hlt
  have hv_pref : u ++ x.reverse = v := by
    calc
      u ++ x.reverse = u.reverse ++ x.reverse := by rw [hu_pal.reverse_eq]
      _ = (x ++ u).reverse := by rw [reverse_append]
      _ = v.reverse := by rw [hxv]
      _ = v := hv_pal.reverse_eq
  obtain ⟨y, b, hyb⟩ : ∃ y b, x.reverse = y ++ [b] := by
    induction hrev : x.reverse using reverseRecOn with
    | nil => exact absurd (reverse_eq_nil_iff.mp hrev) hx_ne
    | append_singleton y b _ => exact ⟨y, b, rfl⟩
  refine ⟨l₂, y, ?_⟩
  have hwa : (l₂ ++ u ++ y) ++ [b] = w ++ [a] := by
    rw [append_assoc, append_assoc, ← hyb, hv_pref, hl₂]
  exact append_inj_left' hwa (by simp)

/-- Appending one letter creates at most one new nonempty contiguous palindromic factor:
`(w ++ [a]).palSubwordCount - w.palSubwordCount ≤ 1`. -/
theorem palSubwordCount_append_sub_le_one (w : List α) (a : α) :
    (w ++ [a]).palSubwordCount - w.palSubwordCount ≤ 1 := by
  have hsub : w.palSubwords ⊆ (w ++ [a]).palSubwords :=
    palSubwords_subset_of_infix (prefix_append w [a]).isInfix
  rw [palSubwordCount_def, palSubwordCount_def, ← Finset.card_sdiff_of_subset hsub]
  refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
  rw [Finset.mem_sdiff, mem_palSubwords_iff, mem_palSubwords_iff] at hu hv
  rcases hu with ⟨⟨hu_inf, _, hu_pal⟩, hu_not⟩
  rcases hv with ⟨⟨hv_inf, _, hv_pal⟩, hv_not⟩
  have hu_ninf : ¬ u <:+: w := fun h ↦ hu_not ⟨h, ‹_›, hu_pal⟩
  have hv_ninf : ¬ v <:+: w := fun h ↦ hv_not ⟨h, ‹_›, hv_pal⟩
  have hu_suf : u <:+ w ++ [a] := isSuffix_of_isInfix_append_singleton_of_not_isInfix hu_inf hu_ninf
  have hv_suf : v <:+ w ++ [a] := isSuffix_of_isInfix_append_singleton_of_not_isInfix hv_inf hv_ninf
  rcases lt_trichotomy u.length v.length with hlt | heq | hgt
  · exact absurd (isInfix_of_suffix_append_singleton_of_palindrome hu_suf hv_suf hlt hu_pal hv_pal)
      hu_ninf
  · rcases hu_suf with ⟨l₁, hl₁⟩
    rcases hv_suf with ⟨l₂, hl₂⟩
    have hl₁_len : l₁.length + u.length = (w ++ [a]).length := by
      simpa only [length_append] using congrArg length hl₁
    have hl₂_len : l₂.length + v.length = (w ++ [a]).length := by
      simpa only [length_append] using congrArg length hl₂
    exact append_inj_right' (hl₁.trans hl₂.symm) (by omega)
  · exact absurd (isInfix_of_suffix_append_singleton_of_palindrome hv_suf hu_suf hgt hv_pal hu_pal)
      hv_ninf

/-- **Droubay–Justin–Pirillo theorem**: every finite word `w : List α` contains at most `w.length`
distinct nonempty contiguous palindromic factors (`P(w) ≤ |w|`). -/
theorem palSubwordCount_le_length (w : List α) : w.palSubwordCount ≤ w.length := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    have hstep := palSubwordCount_append_sub_le_one w a
    simp only [length_append, length_cons, length_nil]
    omega

private lemma card_range_filter_getElem?_eq_count (w : List α) (a : α) :
    ((Finset.range w.length).filter fun j ↦ w[j]? = some a).card = w.count a := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [length_append, length_cons, length_nil, Nat.add_zero, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : w.length ∉ (Finset.range w.length).filter fun j ↦ (w ++ [b])[j]? = some a := by
      simp
    have hfilt : ((Finset.range w.length).filter fun j ↦ (w ++ [b])[j]? = some a) =
        (Finset.range w.length).filter fun j ↦ w[j]? = some a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hget⟩ <;> refine ⟨hj, ?_⟩
      · rwa [getElem?_append_left hj] at hget
      · rwa [getElem?_append_left hj]
    have hlast : (w ++ [b])[w.length]? = some b := by simp
    rw [hlast]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      rw [Finset.card_insert_of_notMem hnot, hfilt, ih, count_append, count_singleton]
      simp
    · have hne : ¬ (some b = some a) := fun h ↦ hba (Option.some.inj h)
      simp only [hne, ↓reduceIte]
      rw [hfilt, ih, count_append, count_singleton]
      simp [hba]

/-- **Mahalingam–Pandoh lower bound**: every finite word `w : List α` contains at least `w.length`
distinct nonempty scattered palindromic subwords (`|w| ≤ SP(w)`). -/
theorem length_le_scatteredPalSubwordCount (w : List α) :
    w.length ≤ w.scatteredPalSubwordCount := by
  let c : Fin w.length → ℕ := fun i ↦
    ((Finset.range i.val).filter fun j ↦ w[j]? = some w[i]).card
  let f : Fin w.length → List α := fun i ↦ List.replicate (1 + c i) w[i]
  have hf_mem : ∀ i ∈ (Finset.univ : Finset (Fin w.length)), f i ∈ w.scatteredPalSubwords := by
    intro i _
    rw [mem_scatteredPalSubwords_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [replicate_sublist_iff]
      rw [← card_range_filter_getElem?_eq_count]
      let S₁ := (Finset.range i.val).filter fun j ↦ w[j]? = some w[i]
      let S₂ := (Finset.range w.length).filter fun j ↦ w[j]? = some w[i]
      have hnot : i.val ∉ S₁ := by simp [S₁]
      have hsub : insert i.val S₁ ⊆ S₂ := by
        intro j hj
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | ⟨hji, hget⟩
        · exact ⟨i.isLt, by simp⟩
        · exact ⟨lt_trans hji i.isLt, hget⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      have hc : c i = S₁.card := rfl
      have hS₂ : S₂.card = ((Finset.range w.length).filter fun j ↦ w[j]? = some w[i]).card := rfl
      omega
    · simp only [f, ne_eq, replicate_eq_nil_iff]; omega
    · exact Palindrome.of_reverse_eq (by rw [reverse_replicate])
  have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin w.length)) := by
    intro i₁ _ i₂ _ heq
    have hhead := congrArg head? heq
    have hw_eq : w[i₁] = w[i₂] := by
      simp only [f, Nat.add_comm 1, replicate_succ, head?_cons, Option.some.injEq] at hhead
      exact hhead
    have hlen := congrArg length heq
    simp only [f, length_replicate] at hlen
    have hc_eq : c i₁ = c i₂ := by omega
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq_val | hgt
    · let S₁ := (Finset.range i₁.val).filter fun j ↦ w[j]? = some w[i₁]
      let S₂ := (Finset.range i₂.val).filter fun j ↦ w[j]? = some w[i₂]
      have hnot : i₁.val ∉ S₁ := by simp [S₁]
      have hsub : insert i₁.val S₁ ⊆ S₂ := by
        intro j hj
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | ⟨hji, hget⟩
        · refine ⟨hlt, ?_⟩
          rw [getElem?_eq_getElem i₁.isLt]
          exact congrArg some hw_eq
        · exact ⟨lt_trans hji hlt, by rw [hget, hw_eq]⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      change c i₁ + 1 ≤ c i₂ at hcard
      omega
    · exact Fin.ext heq_val
    · let S₁ := (Finset.range i₂.val).filter fun j ↦ w[j]? = some w[i₂]
      let S₂ := (Finset.range i₁.val).filter fun j ↦ w[j]? = some w[i₁]
      have hnot : i₂.val ∉ S₁ := by simp [S₁]
      have hsub : insert i₂.val S₁ ⊆ S₂ := by
        intro j hj
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hj ⊢
        rcases hj with rfl | ⟨hji, hget⟩
        · refine ⟨hgt, ?_⟩
          rw [getElem?_eq_getElem i₂.isLt]
          exact congrArg some hw_eq.symm
        · exact ⟨lt_trans hji hgt, by rw [hget, hw_eq]⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      change c i₂ + 1 ≤ c i₁ at hcard
      omega
  calc
    w.length = (Finset.univ : Finset (Fin w.length)).card := by simp
    _ = ((Finset.univ : Finset (Fin w.length)).image f).card :=
      (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ w.scatteredPalSubwordCount :=
      Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)

/-- Combined **Droubay–Justin–Pirillo** and **Mahalingam–Pandoh** chain: for every finite word
`w : List α`, `w.palSubwordCount ≤ w.length ∧ w.length ≤ w.scatteredPalSubwordCount`. -/
theorem palSubwordCount_le_length_le_scatteredPalSubwordCount (w : List α) :
    w.palSubwordCount ≤ w.length ∧ w.length ≤ w.scatteredPalSubwordCount :=
  ⟨w.palSubwordCount_le_length, w.length_le_scatteredPalSubwordCount⟩

omit [DecidableEq α] in
private lemma exists_append_cons_of_mem {a : α} {w : List α} (h : a ∈ w) :
    ∃ p q : List α, a ∉ p ∧ w = p ++ a :: q := by
  induction w with
  | nil => simp at h
  | cons b t ih =>
    by_cases hba : b = a
    · subst hba
      exact ⟨[], t, by simp, rfl⟩
    · have hat : a ∈ t := by
        simpa [Ne.symm hba] using h
      obtain ⟨p, q, hap, ht⟩ := ih hat
      exact ⟨b :: p, q, by simp [Ne.symm hba, hap], by simp [ht]⟩

omit [DecidableEq α] in
private lemma sublist_of_cons_sublist_append_cons_of_notMem
    {a : α} {m p q : List α} (hap : a ∉ p) (hsub : a :: m <+ p ++ a :: q) : m <+ q := by
  induction p with
  | nil =>
    rw [nil_append] at hsub
    rcases hsub with _ | ⟨_, h⟩ | ⟨_, h⟩
    · exact (sublist_cons_self a m).trans h
    · exact h
  | cons b p' ih =>
    have hba : b ≠ a := fun h ↦ hap (by simp [h])
    have hap' : a ∉ p' := fun h ↦ hap (mem_cons_of_mem b h)
    rw [cons_append] at hsub
    rcases hsub with _ | ⟨_, h⟩
    · exact ih hap' h
    · exact absurd rfl hba

omit [DecidableEq α] in
private lemma new_scatteredPalSubword_cases
    {u w : List α} {a : α} (hsub : u <+ w ++ [a]) (hnot : ¬ u <+ w) (hne : u ≠ [])
    (hpal : u.Palindrome) :
    u = [a] ∨ ∃ m : List α, m.Palindrome ∧ ([a] ++ m) <+ w ∧ u = [a] ++ m ++ [a] := by
  induction u using reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton u' b _ =>
    rw [sublist_append_iff] at hsub
    rcases hsub with ⟨l₁, l₂, heq, hl₁, hl₂⟩
    have hl₂_ne : l₂ ≠ [] := by
      intro hl₂_nil
      rw [hl₂_nil, append_nil] at heq
      exact hnot (heq ▸ hl₁)
    have hl₂_eq : l₂ = [a] := by
      have h1 : l₂.length ≤ 1 := by simpa using hl₂.length_le
      have h2 : 1 ≤ l₂.length := length_pos_of_ne_nil hl₂_ne
      have ha1 : ([a] : List α).length = 1 := rfl
      exact hl₂.eq_of_length (by omega)
    rw [hl₂_eq] at heq
    have hba : b = a := by
      have := congrArg getLast? heq
      simpa using this
    subst b
    have hu'_eq : u' = l₁ := append_inj_left' heq (by simp)
    have hu'_sub : u' <+ w := hu'_eq ▸ hl₁
    rcases u' with _ | ⟨c, m⟩
    · exact Or.inl rfl
    · have hrev := hpal.reverse_eq
      simp only [cons_append, reverse_cons, reverse_append, reverse_nil, nil_append] at hrev
      have hca : c = a := by
        have hhead : a = c := by simpa using congrArg head? hrev
        exact hhead.symm
      subst c
      have hm_rev : m.reverse = m := by
        have htail : m.reverse ++ [a] = m ++ [a] := tail_eq_of_cons_eq hrev
        exact append_inj_left' htail (by simp)
      exact Or.inr ⟨m, Palindrome.of_reverse_eq hm_rev, hu'_sub, by simp⟩

private lemma scatteredPalSubwordCount_append_sub_le_fib_of_ih
    (w : List α) (a : α)
    (ih : ∀ q : List α, q.length < w.length →
      q.scatteredPalSubwordCount ≤ Nat.fib (q.length + 2) - 1) :
    (w ++ [a]).scatteredPalSubwordCount - w.scatteredPalSubwordCount ≤ Nat.fib (w.length + 1) := by
  have hsub : w.scatteredPalSubwords ⊆ (w ++ [a]).scatteredPalSubwords :=
    scatteredPalSubwords_subset_of_sublist (sublist_append_left w [a])
  rw [scatteredPalSubwordCount_def, scatteredPalSubwordCount_def,
    ← Finset.card_sdiff_of_subset hsub]
  by_cases ha : a ∈ w
  · obtain ⟨p, q, hap, hw⟩ := exists_append_cons_of_mem ha
    have hq_lt : q.length < w.length := by
      have hlen := congrArg length hw
      simp only [length_append, length_cons] at hlen
      omega
    have ha_mem : [a] ∈ w.scatteredPalSubwords := by
      rw [mem_scatteredPalSubwords_iff]
      exact ⟨singleton_sublist.mpr ha, cons_ne_nil a [], Palindrome.singleton a⟩
    have hdiff_sub :
        (w ++ [a]).scatteredPalSubwords \ w.scatteredPalSubwords ⊆
          (insert [] q.scatteredPalSubwords).image fun m ↦ [a] ++ m ++ [a] := by
      intro u hu
      rw [Finset.mem_sdiff, mem_scatteredPalSubwords_iff] at hu
      rcases hu with ⟨⟨hu_sub, hu_ne, hu_pal⟩, hu_not⟩
      have hu_nsub : ¬ u <+ w :=
        fun h ↦ hu_not (mem_scatteredPalSubwords_iff.mpr ⟨h, hu_ne, hu_pal⟩)
      rcases new_scatteredPalSubword_cases hu_sub hu_nsub hu_ne hu_pal with
        rfl | ⟨m, hm_pal, hm_sub, rfl⟩
      · exact absurd ha_mem hu_not
      · refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
        have hm_q : m <+ q := by
          rw [hw] at hm_sub
          exact sublist_of_cons_sublist_append_cons_of_notMem hap hm_sub
        rw [Finset.mem_insert]
        by_cases hm_nil : m = []
        · exact Or.inl hm_nil
        · exact Or.inr (mem_scatteredPalSubwords_iff.mpr ⟨hm_q, hm_nil, hm_pal⟩)
    have hcard_le :
        ((w ++ [a]).scatteredPalSubwords \ w.scatteredPalSubwords).card ≤
          q.scatteredPalSubwordCount + 1 := by
      calc
        ((w ++ [a]).scatteredPalSubwords \ w.scatteredPalSubwords).card
          ≤ ((insert [] q.scatteredPalSubwords).image fun m ↦ [a] ++ m ++ [a]).card :=
            Finset.card_le_card hdiff_sub
        _ ≤ (insert [] q.scatteredPalSubwords).card := Finset.card_image_le
        _ ≤ q.scatteredPalSubwordCount + 1 := Finset.card_insert_le _ _
    have hq_ih := ih q hq_lt
    have hfib_pos : 1 ≤ Nat.fib (q.length + 2) := Nat.fib_pos.mpr (by omega)
    have hfib_mono : Nat.fib (q.length + 2) ≤ Nat.fib (w.length + 1) :=
      Nat.fib_mono (by omega)
    omega
  · have hdiff_sub : (w ++ [a]).scatteredPalSubwords \ w.scatteredPalSubwords ⊆ {[a]} := by
      intro u hu
      rw [Finset.mem_sdiff, mem_scatteredPalSubwords_iff] at hu
      rcases hu with ⟨⟨hu_sub, hu_ne, hu_pal⟩, hu_not⟩
      have hu_nsub : ¬ u <+ w :=
        fun h ↦ hu_not (mem_scatteredPalSubwords_iff.mpr ⟨h, hu_ne, hu_pal⟩)
      rcases new_scatteredPalSubword_cases hu_sub hu_nsub hu_ne hu_pal with
        rfl | ⟨m, _, hm_sub, _⟩
      · exact Finset.mem_singleton_self [a]
      · exfalso
        apply ha
        exact hm_sub.subset (by simp)
    have hcard_le : ((w ++ [a]).scatteredPalSubwords \ w.scatteredPalSubwords).card ≤ 1 := by
      simpa only [Finset.card_singleton] using Finset.card_le_card hdiff_sub
    have hfib_mono : 1 ≤ Nat.fib (w.length + 1) := by
      simpa only [Nat.fib_one] using Nat.fib_mono (by omega : 1 ≤ w.length + 1)
    omega

/-- **Mahalingam–Pandoh Fibonacci upper bound**: every finite word `w : List α` satisfies
`w.scatteredPalSubwordCount ≤ Nat.fib (w.length + 2) - 1`. -/
theorem scatteredPalSubwordCount_le_fib_sub_one (w : List α) :
    w.scatteredPalSubwordCount ≤ Nat.fib (w.length + 2) - 1 := by
  suffices h : ∀ n : ℕ, ∀ v : List α, v.length = n →
      v.scatteredPalSubwordCount ≤ Nat.fib (n + 2) - 1 from
    h w.length w rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv
    induction v using reverseRecOn with
    | nil => simp
    | append_singleton v' a _ =>
      have hv'_len : v'.length < n := by
        simp only [length_append, length_cons, length_nil] at hv
        omega
      have hv'_eq : v'.length + 1 = n := by
        simp only [length_append, length_cons, length_nil] at hv
        exact hv
      have hprev := ih v'.length hv'_len v' rfl
      have hinc := scatteredPalSubwordCount_append_sub_le_fib_of_ih v' a fun q hq ↦
        ih q.length (lt_trans hq hv'_len) q rfl
      have hfib_pos : 1 ≤ Nat.fib (v'.length + 2) := Nat.fib_pos.mpr (by omega)
      have hfib_rec : Nat.fib (v'.length + 3) =
          Nat.fib (v'.length + 1) + Nat.fib (v'.length + 2) :=
        Nat.fib_add_two
      rw [← hv'_eq]
      change (v' ++ [a]).scatteredPalSubwordCount ≤ Nat.fib (v'.length + 3) - 1
      omega

/-- **Mahalingam–Pandoh Fibonacci increment bound**: appending a single letter `a` to `w : List α`
creates at most `Nat.fib (w.length + 1)` new nonempty scattered palindromic subwords. -/
theorem scatteredPalSubwordCount_append_sub_le_fib (w : List α) (a : α) :
    (w ++ [a]).scatteredPalSubwordCount - w.scatteredPalSubwordCount ≤ Nat.fib (w.length + 1) :=
  scatteredPalSubwordCount_append_sub_le_fib_of_ih w a
    fun q _ ↦ scatteredPalSubwordCount_le_fib_sub_one q

/-- Length-indexed form of the Mahalingam–Pandoh Fibonacci increment bound: for `1 ≤ n` and
`w.length = n - 1`, appending a single letter `a` creates at most `Nat.fib n` new nonempty scattered
palindromic subwords. -/
theorem scatteredPalSubwordCount_append_sub_le_fib_of_length_eq (w : List α) (a : α) {n : ℕ}
    (hw : w.length = n - 1) (hn : 1 ≤ n) :
    (w ++ [a]).scatteredPalSubwordCount - w.scatteredPalSubwordCount ≤ Nat.fib n := by
  have hlen : n = w.length + 1 := by omega
  rw [hlen]
  exact scatteredPalSubwordCount_append_sub_le_fib w a

end CoreTheorems

section BenchmarkWitnesses

/-- Positive palindrome witness: `[0, 1, 0]` over `Fin 2` is a palindrome. -/
theorem palindrome_zero_one_zero : ([0, 1, 0] : List (Fin 2)).Palindrome := by
  rw [palindrome_iff_getElem_rev]
  decide

/-- Negative palindrome witness: `[0, 1]` over `Fin 2` is not a palindrome. -/
theorem not_palindrome_zero_one : ¬ ([0, 1] : List (Fin 2)).Palindrome := by
  rw [palindrome_iff_getElem_rev]
  decide

/-- The binary word `[0, 1, 0, 0]` has exactly `4` distinct nonempty contiguous palindromic factors
(`[0]`, `[1]`, `[0, 0]`, `[0, 1, 0]`). -/
theorem palSubwordCount_zero_one_zero_zero :
    palSubwordCount ([0, 1, 0, 0] : List (Fin 2)) = 4 := by
  decide

/-- The binary word `[0, 1, 0, 0]` has `5` distinct nonempty scattered palindromic subwords
(`[0]`, `[1]`, `[0, 0]`, `[0, 1, 0]`, `[0, 0, 0]`). -/
theorem scatteredPalSubwordCount_zero_one_zero_zero :
    scatteredPalSubwordCount ([0, 1, 0, 0] : List (Fin 2)) = 5 := by
  decide

/-- The binary word `[0, 1, 0, 1]` has `4` distinct nonempty contiguous palindromic factors
(`[0]`, `[1]`, `[0, 1, 0]`, `[1, 0, 1]`). -/
theorem palSubwordCount_zero_one_zero_one :
    palSubwordCount ([0, 1, 0, 1] : List (Fin 2)) = 4 := by
  decide

/-- The binary word `[0, 1, 0, 1]` has `6` distinct nonempty scattered palindromic subwords
(`[0]`, `[1]`, `[0, 0]`, `[1, 1]`, `[0, 1, 0]`, `[1, 0, 1]`), strictly separating `P < SP`. -/
theorem scatteredPalSubwordCount_zero_one_zero_one :
    scatteredPalSubwordCount ([0, 1, 0, 1] : List (Fin 2)) = 6 := by
  decide

/-- Strict separation witness for `P(w) < SP(w)` on `[0, 1, 0, 1]` over `Fin 2`. -/
theorem palSubwordCount_zero_one_zero_one_lt_scatteredPalSubwordCount :
    palSubwordCount ([0, 1, 0, 1] : List (Fin 2)) <
      scatteredPalSubwordCount ([0, 1, 0, 1] : List (Fin 2)) := by
  rw [palSubwordCount_zero_one_zero_one, scatteredPalSubwordCount_zero_one_zero_one]
  omega

/-- Strict separation witness for `P(w) < |w|` on `[0, 1, 2, 0]` over `Fin 3` (`3 < 4`). -/
theorem palSubwordCount_zero_one_two_zero_lt_length :
    palSubwordCount ([0, 1, 2, 0] : List (Fin 3)) < ([0, 1, 2, 0] : List (Fin 3)).length := by
  decide

/-- Equality witness for `SP(w) = |w|` on `[0, 1, 2]` over `Fin 3`. -/
theorem scatteredPalSubwordCount_zero_one_two_eq_length :
    scatteredPalSubwordCount ([0, 1, 2] : List (Fin 3)) =
      ([0, 1, 2] : List (Fin 3)).length := by
  decide

/-- Sharpness witness for the Mahalingam–Pandoh Fibonacci increment bound: appending `0` to
`[0, 1, 2, 1]` over `Fin 3` creates exactly `Nat.fib 5 = 5` new scattered palindromic subwords. -/
theorem scatteredPalSubwordCount_zero_one_two_one_zero_sub :
    scatteredPalSubwordCount ([0, 1, 2, 1, 0] : List (Fin 3)) -
      scatteredPalSubwordCount ([0, 1, 2, 1] : List (Fin 3)) = Nat.fib 5 := by
  decide

end BenchmarkWitnesses

end List
