module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Palindrome
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.BigOperators

/-!
# Infinite Words, Finite Factors, Reversals, and Bifix-Free Enumeration

This module develops finite prefixes, contiguous slices, and finite factors of right-infinite words
`ℕ → α`, palindromes and reversible factors in finite and right-infinite words, proper bifixes
(nonempty proper borders) and shortest bifix-free border decompositions of finite words `List α`,
and Nielsen's central-letter insertion recurrence enumerating bifix-free words of length `ℓ` over a
finite alphabet.

## Main declarations

- `List.infPrefix`, `List.infSlice`, `List.IsFactorOfInf`:
  length-`n` prefixes, contiguous slices, and finite factors of right-infinite words `w : ℕ → α`.
- `List.IsReversibleFactor`, `List.IsReversibleFactorOfInf`:
  predicates asserting that both `u` and `u.reverse` occur as factors of a finite or infinite word.
- `List.IsProperBifix`, `List.IsBifixFree`:
  proper bifixes (`u ≠ []`, `u.length < w.length`, `u <+: w`, `u <:+ w`) and bifix-free words,
  with unique shortest proper bifix and unique bifix-free border decomposition `w = u ++ m ++ u`.
- `List.wordsOfLength`, `List.bifixFreeWords`, `List.bifixFreeCount`:
  finite sets of words and bifix-free words of length `ℓ`, recurrence sequence `a_ℓ^(q)`, central
  insertion `List.isBifixFree_insert_middle_iff`, and exact cardinality recurrences.
-/

@[expose] public section

namespace List

section InfiniteWordBasic

variable {α : Type*}

/-- The prefix `[w 0, w 1, ..., w (n - 1)]` of length `n` of a right-infinite word `w : ℕ → α`. -/
def infPrefix (w : ℕ → α) (n : ℕ) : List α := (range n).map w

lemma infPrefix_def (w : ℕ → α) (n : ℕ) : infPrefix w n = (range n).map w := rfl

/-- The contiguous slice `[w i, ..., w (i + n - 1)]` of `w : ℕ → α` of length `n` at `i`. -/
def infSlice (w : ℕ → α) (i n : ℕ) : List α := (range n).map (fun j ↦ w (i + j))

lemma infSlice_def (w : ℕ → α) (i n : ℕ) :
    infSlice w i n = (range n).map (fun j ↦ w (i + j)) := rfl

@[simp, grind =] lemma infPrefix_zero (w : ℕ → α) : infPrefix w 0 = [] := rfl

@[simp, grind =] lemma infPrefix_one (w : ℕ → α) : infPrefix w 1 = [w 0] := rfl

/-- The prefix of length `n + 1` of `w` equals `infPrefix w n ++ [w n]`. -/
lemma infPrefix_succ (w : ℕ → α) (n : ℕ) : infPrefix w (n + 1) = infPrefix w n ++ [w n] := by
  simp only [infPrefix, range_succ, map_append, map_cons, map_nil]

/-- The length of `infPrefix w n` is `n`. -/
@[simp, grind =] lemma length_infPrefix (w : ℕ → α) (n : ℕ) : (infPrefix w n).length = n := by
  simp only [infPrefix, length_map, length_range]

/-- A slice of `w` starting at index `0` equals the corresponding prefix `infPrefix w n`. -/
@[simp, grind =] lemma infSlice_zero_left (w : ℕ → α) (n : ℕ) :
    infSlice w 0 n = infPrefix w n := by simp only [infSlice, Nat.zero_add, infPrefix]

@[simp, grind =] lemma infSlice_zero_right (w : ℕ → α) (i : ℕ) : infSlice w i 0 = [] := rfl

@[simp, grind =] lemma infSlice_one (w : ℕ → α) (i : ℕ) : infSlice w i 1 = [w i] := rfl

/-- A slice of length `n + 1` starting at `i` is `infSlice w i n ++ [w (i + n)]`. -/
lemma infSlice_succ (w : ℕ → α) (i n : ℕ) :
    infSlice w i (n + 1) = infSlice w i n ++ [w (i + n)] := by
  simp only [infSlice, range_succ, map_append, map_cons, map_nil]

/-- A slice of length `m + n` at `i` equals `infSlice w i m ++ infSlice w (i + m) n`. -/
lemma infSlice_add (w : ℕ → α) (i m n : ℕ) :
    infSlice w i (m + n) = infSlice w i m ++ infSlice w (i + m) n := by
  simp only [infSlice, range_add, map_append, map_map]
  congr 2; ext j; exact congrArg w (Nat.add_assoc i m j).symm

/-- The length of `infSlice w i n` is `n`. -/
@[simp, grind =] lemma length_infSlice (w : ℕ → α) (i n : ℕ) : (infSlice w i n).length = n := by
  simp only [infSlice, length_map, length_range]

/-- The `j`-th element of `infPrefix w n` is `w j`. -/
@[simp, grind =] lemma getElem_infPrefix (w : ℕ → α) (n j : ℕ) (hj : j < (infPrefix w n).length) :
    (infPrefix w n)[j] = w j := by simp only [infPrefix, getElem_map, getElem_range]

/-- The `j`-th element of `infSlice w i n` is `w (i + j)`. -/
@[simp, grind =] lemma getElem_infSlice (w : ℕ → α) (i n j : ℕ)
    (hj : j < (infSlice w i n).length) : (infSlice w i n)[j] = w (i + j) := by
  simp only [infSlice, getElem_map, getElem_range]

@[simp, grind =] lemma getElem?_infPrefix (w : ℕ → α) (n j : ℕ) :
    (infPrefix w n)[j]? = if j < n then some (w j) else none := by
  by_cases hj : j < n
  · have hj' : j < (infPrefix w n).length := by rwa [length_infPrefix]
    simp only [hj, ↓reduceIte, getElem?_eq_getElem hj', getElem_infPrefix]
  · simp only [hj, ↓reduceIte]; exact getElem?_eq_none (by rw [length_infPrefix]; omega)

@[simp, grind =] lemma getElem?_infSlice (w : ℕ → α) (i n j : ℕ) :
    (infSlice w i n)[j]? = if j < n then some (w (i + j)) else none := by
  by_cases hj : j < n
  · have hj' : j < (infSlice w i n).length := by rwa [length_infSlice]
    simp only [hj, ↓reduceIte, getElem?_eq_getElem hj', getElem_infSlice]
  · simp only [hj, ↓reduceIte]; exact getElem?_eq_none (by rw [length_infSlice]; omega)

@[simp, grind =] lemma infPrefix_eq_nil {w : ℕ → α} {n : ℕ} : infPrefix w n = [] ↔ n = 0 := by
  simp only [infPrefix, map_eq_nil_iff, range_eq_nil]

@[simp, grind =] lemma infSlice_eq_nil {w : ℕ → α} {i n : ℕ} : infSlice w i n = [] ↔ n = 0 := by
  simp only [infSlice, map_eq_nil_iff, range_eq_nil]

@[simp, grind =] lemma mem_infPrefix {w : ℕ → α} {n : ℕ} {a : α} :
    a ∈ infPrefix w n ↔ ∃ j < n, w j = a := by simp only [infPrefix, mem_map, mem_range]

@[simp, grind =] lemma mem_infSlice {w : ℕ → α} {i n : ℕ} {a : α} :
    a ∈ infSlice w i n ↔ ∃ j < n, w (i + j) = a := by simp only [infSlice, mem_map, mem_range]

/-- Representation of `infPrefix w n` via `List.ofFn`. -/
lemma infPrefix_eq_ofFn (w : ℕ → α) (n : ℕ) : infPrefix w n = ofFn (fun j : Fin n ↦ w j.val) :=
  ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Representation of `infSlice w i n` via `List.ofFn`. -/
lemma infSlice_eq_ofFn (w : ℕ → α) (i n : ℕ) :
    infSlice w i n = ofFn (fun j : Fin n ↦ w (i + j.val)) :=
      ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Taking the first `m` letters of `infSlice w i n` yields `infSlice w i (min m n)`. -/
@[simp, grind =] lemma infSlice_take (w : ℕ → α) (i n m : ℕ) :
    (infSlice w i n).take m = infSlice w i (min m n) := by
  simp only [infSlice, ← map_take, take_range]

/-- Dropping the first `m` letters of `infSlice w i n` yields `infSlice w (i + m) (n - m)`. -/
@[simp, grind =] lemma infSlice_drop (w : ℕ → α) (i n m : ℕ) :
    (infSlice w i n).drop m = infSlice w (i + m) (n - m) := by
  by_cases h : m ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [infSlice_add, Nat.add_sub_cancel_left]
    exact drop_left' (length_infSlice w i m)
  · rw [drop_eq_nil_of_le (by rw [length_infSlice]; omega),
      Nat.sub_eq_zero_of_le (by omega), infSlice_zero_right]

@[simp, grind =] lemma infPrefix_take (w : ℕ → α) (n m : ℕ) :
    (infPrefix w n).take m = infPrefix w (min m n) := by
  rw [← infSlice_zero_left, infSlice_take, infSlice_zero_left]

@[simp, grind =] lemma infPrefix_drop (w : ℕ → α) (n m : ℕ) :
    (infPrefix w n).drop m = infSlice w m (n - m) := by
  simp only [← infSlice_zero_left, infSlice_drop, Nat.zero_add]

/-- The prefix of length `m + n` of `w` equals `infPrefix w m ++ infSlice w m n`. -/
lemma infPrefix_add (w : ℕ → α) (m n : ℕ) :
    infPrefix w (m + n) = infPrefix w m ++ infSlice w m n := by
  rw [← infSlice_zero_left, infSlice_add, infSlice_zero_left, Nat.zero_add]

/-- If `m ≤ n`, then `infPrefix w m` is a prefix of `infPrefix w n`. -/
lemma infPrefix_prefix_of_le {w : ℕ → α} {m n : ℕ} (h : m ≤ n) :
    infPrefix w m <+: infPrefix w n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [infPrefix_add]; exact prefix_append _ _

/-- Every slice `infSlice w i n` is an infix of `infPrefix w (i + n)`. -/
lemma infSlice_infix_infPrefix (w : ℕ → α) (i n : ℕ) :
    infSlice w i n <:+: infPrefix w (i + n) := by
  rw [infPrefix_add]; exact ⟨infPrefix w i, [], by simp only [append_nil]⟩

/-- A finite word `u : List α` is a factor of a right-infinite word `w : ℕ → α` if `u` occurs as a
contiguous slice of `w` at some starting index `i`. -/
def IsFactorOfInf (u : List α) (w : ℕ → α) : Prop := ∃ i, infSlice w i u.length = u

@[simp, grind =] lemma isFactorOfInf_iff {u : List α} {w : ℕ → α} :
    IsFactorOfInf u w ↔ ∃ i, infSlice w i u.length = u := Iff.rfl

/-- The empty word is a factor of every right-infinite word. -/
lemma isFactorOfInf_nil (w : ℕ → α) : IsFactorOfInf [] w := ⟨0, rfl⟩

/-- Every contiguous slice `infSlice w i n` of `w` is a factor of `w`. -/
lemma isFactorOfInf_infSlice (w : ℕ → α) (i n : ℕ) : IsFactorOfInf (infSlice w i n) w :=
  ⟨i, by rw [length_infSlice]⟩

/-- Every finite prefix `infPrefix w n` of `w` is a factor of `w`. -/
lemma isFactorOfInf_infPrefix (w : ℕ → α) (n : ℕ) : IsFactorOfInf (infPrefix w n) w :=
  ⟨0, by rw [length_infPrefix, infSlice_zero_left]⟩

/-- If `v` is an infix of `infSlice w i n`, then `v` is a factor of `w`. -/
lemma isFactorOfInf_of_infix_infSlice {v : List α} {w : ℕ → α} {i n : ℕ}
    (h : v <:+: infSlice w i n) : IsFactorOfInf v w := by
  rcases h with ⟨s, t, hst⟩
  have hlen : v.length ≤ n - s.length := by
    have := congrArg length hst; simp only [length_append, length_infSlice] at this; omega
  refine ⟨i + s.length, ?_⟩
  have := congrArg (fun l ↦ (l.drop s.length).take v.length) hst.symm
  simpa only [infSlice_drop, infSlice_take, Nat.min_eq_left hlen, append_assoc,
    drop_left, take_left] using this

/-- If `v` is an infix of `u` and `u` is a factor of `w`, then `v` is a factor of `w`. -/
lemma IsFactorOfInf.of_infix {u v : List α} {w : ℕ → α}
    (hvu : v <:+: u) (hu : IsFactorOfInf u w) : IsFactorOfInf v w := by
  rcases hu with ⟨i, hi⟩
  exact isFactorOfInf_of_infix_infSlice (hi.symm ▸ hvu)

/-- A finite word `u` is a factor of `w` iff `u` is an infix of `infPrefix w n` for some `n`. -/
lemma isFactorOfInf_iff_exists_infix_infPrefix {u : List α} {w : ℕ → α} :
    IsFactorOfInf u w ↔ ∃ n, u <:+: infPrefix w n := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i + u.length, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  · simpa only [hi] using infSlice_infix_infPrefix w i u.length
  · rw [← infSlice_zero_left] at hn; exact isFactorOfInf_of_infix_infSlice hn

end InfiniteWordBasic

section InfiniteWordFunctoriality

variable {α β : Type*}

/-- Prefixes commute with letterwise composition `f ∘ w`. -/
@[simp, grind =] lemma infPrefix_comp (f : α → β) (w : ℕ → α) (n : ℕ) :
    infPrefix (f ∘ w) n = (infPrefix w n).map f := by
  simp only [infPrefix, map_map, Function.comp_def]

/-- Contiguous slices commute with letterwise composition `f ∘ w`. -/
@[simp, grind =] lemma infSlice_comp (f : α → β) (w : ℕ → α) (i n : ℕ) :
    infSlice (f ∘ w) i n = (infSlice w i n).map f := by
  simp only [infSlice, map_map, Function.comp_def]

/-- If `u` is a factor of `w`, then `u.map f` is a factor of `f ∘ w`. -/
lemma IsFactorOfInf.map_comp (f : α → β) {u : List α} {w : ℕ → α}
    (hu : IsFactorOfInf u w) : IsFactorOfInf (u.map f) (f ∘ w) := by
  rcases hu with ⟨i, hi⟩; exact ⟨i, by rw [length_map, infSlice_comp, hi]⟩

/-- A word `u` is a factor of `f ∘ w` if and only if `u = v.map f` for some factor `v` of `w`. -/
lemma isFactorOfInf_comp_iff {f : α → β} {u : List β} {w : ℕ → α} :
    IsFactorOfInf u (f ∘ w) ↔ ∃ v : List α, IsFactorOfInf v w ∧ v.map f = u := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨infSlice w i u.length, isFactorOfInf_infSlice w i u.length, ?_⟩,
    fun ⟨v, hv, h⟩ ↦ h ▸ hv.map_comp f⟩
  rwa [← infSlice_comp]

/-- Under an injective map `f : α → β`, `u.map f` is a factor of `f ∘ w` iff `u` is a factor of
`w`. -/
lemma isFactorOfInf_map_comp_iff {f : α → β} (hf : Function.Injective f)
    {u : List α} {w : ℕ → α} :
    IsFactorOfInf (u.map f) (f ∘ w) ↔ IsFactorOfInf u w := by
  rw [isFactorOfInf_comp_iff]
  exact ⟨fun ⟨v, hv, hmap⟩ ↦ map_injective_iff.mpr hf hmap ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

end InfiniteWordFunctoriality

section InfiniteWordWitnesses

/-- `[0, 1]` is a factor of the alternating infinite word `fun n ↦ n % 2` over `ℕ`. -/
lemma isFactorOfInf_zero_one_mod_two : IsFactorOfInf ([0, 1] : List ℕ) (fun n ↦ n % 2) := ⟨0, rfl⟩

/-- `[0, 0]` is not a factor of the alternating infinite word `fun n ↦ n % 2` over `ℕ`. -/
lemma not_isFactorOfInf_zero_zero_mod_two :
    ¬ IsFactorOfInf ([0, 0] : List ℕ) (fun n ↦ n % 2) := by
  rintro ⟨i, hi⟩
  have hlen : ([0, 0] : List ℕ).length = 2 := rfl
  rw [hlen, infSlice_succ, infSlice_one] at hi
  simp only [singleton_append, cons.injEq, and_true] at hi; omega

end InfiniteWordWitnesses

section ReversibleFactors

variable {α : Type*}

/-- Every finite word of length at most `1` equals its reversal. -/
lemma reverse_eq_self_of_length_le_one {x : List α} (h : x.length ≤ 1) : x.reverse = x := by
  rcases x with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · rfl
  · simp only [length_cons] at h; omega

/-- Every finite word of length at most `1` is a palindrome (`List.Palindrome`). -/
lemma palindrome_of_length_le_one {x : List α} (h : x.length ≤ 1) : x.Palindrome :=
  Palindrome.iff_reverse_eq.mpr (reverse_eq_self_of_length_le_one h)

/-- A finite word `u` is a reversible factor of `w` if both `u` and `u.reverse` are infixes of
`w`. -/
def IsReversibleFactor (u w : List α) : Prop := u <:+: w ∧ u.reverse <:+: w

@[simp, grind =] lemma isReversibleFactor_iff {u w : List α} :
    IsReversibleFactor u w ↔ u <:+: w ∧ u.reverse <:+: w := Iff.rfl

/-- A reversible factor of `w` is an infix of `w`. -/
lemma IsReversibleFactor.infix {u w : List α} (h : IsReversibleFactor u w) : u <:+: w := h.1

/-- The reversal of a reversible factor of `w` is an infix of `w`. -/
lemma IsReversibleFactor.reverse_infix {u w : List α} (h : IsReversibleFactor u w) :
    u.reverse <:+: w := h.2

/-- The reversal of a reversible factor of `w` is again a reversible factor of `w`. -/
lemma IsReversibleFactor.reverse {u w : List α} (h : IsReversibleFactor u w) :
    IsReversibleFactor u.reverse w :=
  ⟨h.2, by simpa only [reverse_reverse] using h.1⟩

/-- Every palindromic infix of `w` is a reversible factor of `w`. -/
lemma Palindrome.isReversibleFactor_of_infix {u w : List α}
    (hp : u.Palindrome) (hu : u <:+: w) : IsReversibleFactor u w :=
  ⟨hu, (Palindrome.iff_reverse_eq.mp hp).symm ▸ hu⟩

/-- If `u` is a reversible factor of `v` and `v` is an infix of `w`, then `u` is a reversible
factor of `w`. -/
lemma IsReversibleFactor.of_infix {u v w : List α}
    (huv : IsReversibleFactor u v) (hvw : v <:+: w) : IsReversibleFactor u w :=
  ⟨huv.1.trans hvw, huv.2.trans hvw⟩

/-- A finite word `u` is a reversible factor of `w : ℕ → α` if both `u` and `u.reverse` are factors
of `w`. -/
def IsReversibleFactorOfInf (u : List α) (w : ℕ → α) : Prop :=
  IsFactorOfInf u w ∧ IsFactorOfInf u.reverse w

@[simp, grind =] lemma isReversibleFactorOfInf_iff {u : List α} {w : ℕ → α} :
    IsReversibleFactorOfInf u w ↔ IsFactorOfInf u w ∧ IsFactorOfInf u.reverse w := Iff.rfl

/-- A reversible factor of `w : ℕ → α` is a factor of `w`. -/
lemma IsReversibleFactorOfInf.isFactorOfInf {u : List α} {w : ℕ → α}
    (h : IsReversibleFactorOfInf u w) : IsFactorOfInf u w := h.1

/-- The reversal of a reversible factor of `w : ℕ → α` is a factor of `w`. -/
lemma IsReversibleFactorOfInf.reverse_isFactorOfInf {u : List α} {w : ℕ → α}
    (h : IsReversibleFactorOfInf u w) : IsFactorOfInf u.reverse w := h.2

/-- The reversal of a reversible factor of `w` is again a reversible factor of `w`. -/
lemma IsReversibleFactorOfInf.reverse {u : List α} {w : ℕ → α}
    (h : IsReversibleFactorOfInf u w) : IsReversibleFactorOfInf u.reverse w :=
  ⟨h.2, by simpa only [reverse_reverse] using h.1⟩

/-- The empty word is a reversible factor of every right-infinite word. -/
lemma isReversibleFactorOfInf_nil (w : ℕ → α) : IsReversibleFactorOfInf [] w :=
  ⟨isFactorOfInf_nil w, isFactorOfInf_nil w⟩

/-- `u.reverse` is a reversible factor of `w` if and only if `u` is. -/
lemma isReversibleFactorOfInf_reverse_iff {u : List α} {w : ℕ → α} :
    IsReversibleFactorOfInf u.reverse w ↔ IsReversibleFactorOfInf u w :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsReversibleFactorOfInf.reverse⟩

/-- A finite word `u` is a reversible factor of `w` iff `u` is a reversible factor of some finite
prefix `infPrefix w n`. -/
lemma isReversibleFactorOfInf_iff_exists_isReversibleFactor_infPrefix
    {u : List α} {w : ℕ → α} :
    IsReversibleFactorOfInf u w ↔ ∃ n, IsReversibleFactor u (infPrefix w n) := by
  simp only [isReversibleFactorOfInf_iff, isFactorOfInf_iff_exists_infix_infPrefix,
    isReversibleFactor_iff]
  exact ⟨fun ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩ ↦ ⟨max n₁ n₂,
    hn₁.trans (infPrefix_prefix_of_le (Nat.le_max_left n₁ n₂)).isInfix,
    hn₂.trans (infPrefix_prefix_of_le (Nat.le_max_right n₁ n₂)).isInfix⟩,
    fun ⟨n, hn₁, hn₂⟩ ↦ ⟨⟨n, hn₁⟩, ⟨n, hn₂⟩⟩⟩

end ReversibleFactors

section ReversibleFactorWitnesses

/-- `[0, 1]` is a reversible factor of `[0, 1, 0]` over `Fin 2`. -/
lemma isReversibleFactor_zero_one : IsReversibleFactor ([0, 1] : List (Fin 2)) [0, 1, 0] :=
  ⟨⟨[], [0], rfl⟩, ⟨[0], [], rfl⟩⟩

/-- `[0, 1]` is not a reversible factor of `[0, 1, 2]` over `Fin 3`. -/
lemma not_isReversibleFactor_zero_one_two :
    ¬ IsReversibleFactor ([0, 1] : List (Fin 3)) [0, 1, 2] := by
  rw [isReversibleFactor_iff]; decide

/-- `[0, 1]` is a reversible factor of `fun n ↦ n % 2` over `ℕ`. -/
lemma isReversibleFactorOfInf_zero_one_mod_two :
    IsReversibleFactorOfInf ([0, 1] : List ℕ) (fun n ↦ n % 2) := ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-- `[0, 1]` is not a reversible factor of `fun n ↦ n % 3` over `ℕ`. -/
lemma not_isReversibleFactorOfInf_zero_one_mod_three :
    ¬ IsReversibleFactorOfInf ([0, 1] : List ℕ) (fun n ↦ n % 3) := by
  rintro ⟨_, i, hi⟩
  have hlen : ([0, 1] : List ℕ).reverse.length = 2 := rfl
  have hrev : ([0, 1] : List ℕ).reverse = [1, 0] := rfl
  rw [hlen, hrev, infSlice_succ, infSlice_one] at hi
  simp only [singleton_append, cons.injEq, and_true] at hi; omega

end ReversibleFactorWitnesses

section ProperBifix

variable {α : Type*}

/-- A finite word `u : List α` is a proper bifix (nonempty proper border) of `w : List α` if `u`
is nonempty, strictly shorter than `w`, and simultaneously a prefix and a suffix of `w`. -/
def IsProperBifix (u w : List α) : Prop :=
  u ≠ [] ∧ u.length < w.length ∧ u <+: w ∧ u <:+ w

@[simp, grind =] lemma isProperBifix_iff {u w : List α} :
    IsProperBifix u w ↔ u ≠ [] ∧ u.length < w.length ∧ u <+: w ∧ u <:+ w := Iff.rfl

/-- Every proper bifix of a finite word is nonempty. -/
lemma IsProperBifix.ne_nil {u w : List α} (h : IsProperBifix u w) : u ≠ [] := h.1

/-- Every proper bifix of a finite word has strictly positive length. -/
lemma IsProperBifix.length_pos {u w : List α} (h : IsProperBifix u w) : 0 < u.length :=
  length_pos_of_ne_nil h.1

/-- Every proper bifix of `w` is strictly shorter than `w`. -/
lemma IsProperBifix.length_lt {u w : List α} (h : IsProperBifix u w) : u.length < w.length :=
  h.2.1

/-- Every proper bifix of `w` is a prefix of `w`. -/
lemma IsProperBifix.isPrefix {u w : List α} (h : IsProperBifix u w) : u <+: w := h.2.2.1

/-- Every proper bifix of `w` is a suffix of `w`. -/
lemma IsProperBifix.isSuffix {u w : List α} (h : IsProperBifix u w) : u <:+ w := h.2.2.2

/-- Every proper bifix of `w` occurs as a contiguous factor (infix) of `w`. -/
lemma IsProperBifix.isInfix {u w : List α} (h : IsProperBifix u w) : u <:+: w :=
  h.isPrefix.isInfix

/-- Prefix-suffix characterization of `IsProperBifix`: `0 < u.length < w.length` and both
`w.take u.length` and `w.drop (w.length - u.length)` equal `u`. -/
lemma isProperBifix_iff_take_eq_drop {u w : List α} :
    IsProperBifix u w ↔
      0 < u.length ∧ u.length < w.length ∧
        w.take u.length = u ∧ w.drop (w.length - u.length) = u := by
  constructor
  · rintro ⟨hne, hlt, ⟨r, rfl⟩, ⟨l, hl⟩⟩
    refine ⟨length_pos_of_ne_nil hne, hlt, take_left, ?_⟩
    rw [← hl, length_append, Nat.add_sub_cancel, drop_left]
  · rintro ⟨hpos, hlt, htake, hdrop⟩
    exact ⟨ne_nil_of_length_pos hpos, hlt, htake ▸ take_prefix _ _, hdrop ▸ drop_suffix _ _⟩

/-- Transitivity of `IsProperBifix`. -/
lemma IsProperBifix.trans {u v w : List α} (huv : IsProperBifix u v)
    (hvw : IsProperBifix v w) : IsProperBifix u w :=
  ⟨huv.ne_nil, huv.length_lt.trans hvw.length_lt,
    huv.isPrefix.trans hvw.isPrefix, huv.isSuffix.trans hvw.isSuffix⟩

/-- Decidability of `IsProperBifix u w` when `α` has decidable equality. -/
instance instDecidableIsProperBifix [DecidableEq α] (u w : List α) :
    Decidable (IsProperBifix u w) :=
  decidable_of_iff _ isProperBifix_iff_take_eq_drop.symm

/-- A finite word `w : List α` is bifix-free (unbordered) if it admits no proper bifix. -/
def IsBifixFree (w : List α) : Prop := ∀ u : List α, ¬ IsProperBifix u w

@[simp, grind =] lemma isBifixFree_iff {w : List α} :
    IsBifixFree w ↔ ∀ u : List α, ¬ IsProperBifix u w := Iff.rfl

/-- The empty word `[]` is bifix-free. -/
lemma isBifixFree_nil : IsBifixFree ([] : List α) := fun _ hu ↦ Nat.not_lt_zero _ hu.length_lt

/-- Every single-letter word `[a]` is bifix-free. -/
lemma isBifixFree_singleton (a : α) : IsBifixFree [a] := by
  intro u hu
  have h1 := hu.length_pos
  have h2 : u.length < 1 := by simpa using hu.length_lt
  omega

/-- Bounded-length characterization of `IsBifixFree` over `k ∈ Finset.Ico 1 w.length`. -/
lemma isBifixFree_iff_forall_len {w : List α} :
    IsBifixFree w ↔ ∀ k ∈ Finset.Ico 1 w.length, w.take k ≠ w.drop (w.length - k) := by
  constructor
  · intro hw k hk heq
    rw [Finset.mem_Ico] at hk
    have hlen : (w.take k).length = k := length_take_of_le hk.2.le
    exact hw (w.take k) (isProperBifix_iff_take_eq_drop.mpr
      ⟨by omega, by omega, by rw [hlen], by rw [hlen, ← heq]⟩)
  · intro h u hu
    rcases isProperBifix_iff_take_eq_drop.mp hu with ⟨hpos, hlt, htake, hdrop⟩
    exact h u.length (Finset.mem_Ico.mpr ⟨hpos, hlt⟩) (htake.trans hdrop.symm)

/-- Decidability of `IsBifixFree w` when `α` has decidable equality. -/
instance instDecidableIsBifixFree [DecidableEq α] (w : List α) : Decidable (IsBifixFree w) :=
  decidable_of_iff _ isBifixFree_iff_forall_len.symm

end ProperBifix

section ShortestProperBifix

variable {α : Type*}

/-- Non-vacuity witness: `[0]` is a proper bifix of `[0, 1, 0]` over `Fin 2`. -/
lemma isProperBifix_zero_zero_one_zero : IsProperBifix ([0] : List (Fin 2)) [0, 1, 0] :=
  ⟨by decide, by decide, ⟨[1, 0], rfl⟩, ⟨[0, 1], rfl⟩⟩

/-- Non-tautology witness: `[0]` is not a proper bifix of `[0, 1]` over `Fin 2`. -/
lemma not_isProperBifix_zero_zero_one : ¬ IsProperBifix ([0] : List (Fin 2)) [0, 1] := by
  rw [isProperBifix_iff_take_eq_drop]; decide

/-- Non-vacuity witness: `[0, 1]` over `Fin 2` is bifix-free. -/
lemma isBifixFree_zero_one : IsBifixFree ([0, 1] : List (Fin 2)) := by decide

/-- Non-tautology witness: `[0, 1, 0]` over `Fin 2` is not bifix-free. -/
lemma not_isBifixFree_zero_one_zero : ¬ IsBifixFree ([0, 1, 0] : List (Fin 2)) :=
  fun h ↦ h [0] isProperBifix_zero_zero_one_zero

/-- Overlap reduction: if `u` is a proper bifix of `w` with `w.length < 2 * u.length`, then
dropping the first `w.length - u.length` letters of `u` yields a proper bifix of `u` and `w` of
length `2 * u.length - w.length`. -/
lemma exists_shorter_isProperBifix_of_lt_two_mul {u w : List α}
    (hu : IsProperBifix u w) (hover : w.length < 2 * u.length) :
    ∃ v : List α, IsProperBifix v u ∧ IsProperBifix v w ∧
      v.length = 2 * u.length - w.length := by
  rcases hu.isPrefix with ⟨r, hw_pref⟩
  rcases hu.isSuffix with ⟨l, hw_suff⟩
  have hlt_uw : u.length < w.length := hu.length_lt
  have hl_len : l.length = w.length - u.length := by
    have := congrArg length hw_suff; simp only [length_append] at this; omega
  let v := u.drop l.length
  have hv_len : v.length = 2 * u.length - w.length := by simp only [v, length_drop]; omega
  have hu_split1 : l ++ v = u := by
    have htake : l = u.take l.length := by
      have h1 : w.take l.length = l := by rw [← hw_suff, take_left]
      have h2 : w.take l.length = u.take l.length := by
        rw [← hw_pref, take_append_of_le_length (by omega)]
      exact h1.symm.trans h2
    conv_lhs => rw [htake]
    exact take_append_drop l.length u
  have hv_pref_u : v <+: u := ⟨r, append_cancel_left (as := l)
    (by rw [← append_assoc, hu_split1, hw_pref, hw_suff])⟩
  have hv_bifix_u : IsProperBifix v u :=
    ⟨ne_nil_of_length_pos (by omega), by omega, hv_pref_u, ⟨l, hu_split1⟩⟩
  exact ⟨v, hv_bifix_u, hv_bifix_u.trans hu, hv_len⟩

/-- Every finite word `w : List α` that is not bifix-free admits a unique shortest proper bifix
`u`, which is bifix-free and satisfies `2 * u.length ≤ w.length`. -/
theorem exists_shortest_isProperBifix {w : List α} (hw : ¬ IsBifixFree w) :
    ∃ u : List α, IsProperBifix u w ∧ IsBifixFree u ∧ 2 * u.length ≤ w.length ∧
      (∀ v : List α, IsProperBifix v w → u.length ≤ v.length) ∧
      ∀ v : List α, IsProperBifix v w → v.length = u.length → v = u := by
  classical
  rw [isBifixFree_iff] at hw; push Not at hw
  have hex : ∃ n : ℕ, ∃ u : List α, u.length = n ∧ IsProperBifix u w := by
    rcases hw with ⟨u, hu⟩; exact ⟨u.length, u, rfl, hu⟩
  obtain ⟨u, hlen, hu⟩ := Nat.find_spec hex
  have hmin : ∀ v : List α, IsProperBifix v w → u.length ≤ v.length := by
    intro v hv; rw [hlen]; by_contra hlt
    exact Nat.find_min hex (Nat.lt_of_not_ge hlt) ⟨v, rfl, hv⟩
  have hbf : IsBifixFree u := fun v hvu ↦
    absurd hvu.length_lt (not_lt_of_ge (hmin v (hvu.trans hu)))
  have htwo : 2 * u.length ≤ w.length := by
    by_contra hover
    obtain ⟨v, hvu, hvw, _⟩ := exists_shorter_isProperBifix_of_lt_two_mul hu (by omega)
    exact absurd hvu.length_lt (not_lt_of_ge (hmin v hvw))
  refine ⟨u, hu, hbf, htwo, hmin, fun v hv hvlen ↦ ?_⟩
  rw [isProperBifix_iff_take_eq_drop] at hu hv
  rw [← hv.2.2.1, hvlen, hu.2.2.1]

/-- If `w` is not bifix-free, then `w` has a bifix-free proper bifix of length `≤ w.length / 2`. -/
theorem exists_isProperBifix_length_le_half {w : List α} (hw : ¬ IsBifixFree w) :
    ∃ u : List α, IsProperBifix u w ∧ IsBifixFree u ∧ u.length ≤ w.length / 2 := by
  obtain ⟨u, hu, hbf, htwo, _, _⟩ := exists_shortest_isProperBifix hw
  exact ⟨u, hu, hbf, by omega⟩

/-- Uniqueness of the bifix-free border decomposition `w = u ++ mid ++ u` for nonempty bifix-free
borders `u₁, u₂`. -/
theorem eq_of_bifixFree_border_eq {u₁ mid₁ u₂ mid₂ : List α}
    (hu₁ : u₁ ≠ []) (hbf₁ : IsBifixFree u₁)
    (hu₂ : u₂ ≠ []) (hbf₂ : IsBifixFree u₂)
    (heq : u₁ ++ mid₁ ++ u₁ = u₂ ++ mid₂ ++ u₂) :
    u₁ = u₂ ∧ mid₁ = mid₂ := by
  have hsym : ∀ {a ma b mb : List α}, a ≠ [] → IsBifixFree b →
      a ++ ma ++ a = b ++ mb ++ b → ¬ a.length < b.length := by
    intro a ma b mb ha hbfb hab hlt
    have hpref : a <+: b := by
      have h1 : (a ++ ma ++ a).take a.length = a := by rw [append_assoc, take_left]
      have h2 : (b ++ mb ++ b).take a.length = b.take a.length := by
        rw [append_assoc, take_append_of_le_length hlt.le]
      exact (h1.symm.trans ((congrArg (take a.length) hab).trans h2)) ▸ take_prefix a.length b
    have hsuff : a <:+ b := by
      have h1 : (a ++ ma ++ a).drop (a ++ ma).length = a := drop_left
      have hlen_eq := congrArg length hab; simp only [length_append] at hlen_eq
      have hdrop_eq : (a ++ ma).length = (b ++ mb).length + (b.length - a.length) := by
        simp only [length_append]; omega
      have h2 : (b ++ mb ++ b).drop (a ++ ma).length = b.drop (b.length - a.length) := by
        rw [hdrop_eq, ← drop_drop, drop_left]
      exact (h1.symm.trans ((congrArg (drop (a ++ ma).length) hab).trans h2)) ▸
        drop_suffix (b.length - a.length) b
    exact hbfb a ⟨ha, hlt, hpref, hsuff⟩
  have h12 := hsym hu₁ hbf₂ heq; have h21 := hsym hu₂ hbf₁ heq.symm
  have hlen : u₁.length = u₂.length := by omega
  have hu_eq : u₁ = u₂ := by
    have h1 : (u₁ ++ mid₁ ++ u₁).take u₁.length = u₁ := by rw [append_assoc, take_left]
    have h2 : (u₂ ++ mid₂ ++ u₂).take u₁.length = u₂ := by rw [hlen, append_assoc, take_left]
    exact h1.symm.trans ((congrArg (take u₁.length) heq).trans h2)
  subst hu_eq
  rw [append_assoc, append_assoc] at heq
  exact ⟨rfl, append_cancel_right (append_cancel_left heq)⟩

/-- A word `w` fails to be bifix-free iff `w = u ++ mid ++ u` for some nonempty bifix-free `u`. -/
theorem not_isBifixFree_iff_exists_bifixFree_border {w : List α} :
    ¬ IsBifixFree w ↔ ∃ u mid : List α, u ≠ [] ∧ IsBifixFree u ∧ w = u ++ mid ++ u := by
  constructor
  · intro hw
    obtain ⟨u, hu, hbf, htwo, _, _⟩ := exists_shortest_isProperBifix hw
    rcases hu.isPrefix with ⟨r, hw_pref⟩
    have hr_len : u.length ≤ r.length := by
      have := congrArg length hw_pref; simp only [length_append] at this; omega
    have hu_suff_r : u <:+ r := by
      rcases hu.isSuffix with ⟨l, hw_suff⟩
      have hdrop : r.drop (r.length - u.length) = u := by
        have h1 : w.drop (w.length - u.length) = u := by
          rw [← hw_suff, length_append, Nat.add_sub_cancel, drop_left]
        have h2 : w.drop (w.length - u.length) = r.drop (r.length - u.length) := by
          rw [← hw_pref, length_append]
          have hsub : u.length + r.length - u.length = u.length + (r.length - u.length) := by omega
          rw [hsub, ← drop_drop, drop_left]
        exact h2.symm.trans h1
      exact hdrop ▸ drop_suffix (r.length - u.length) r
    rcases hu_suff_r with ⟨mid, rfl⟩
    exact ⟨u, mid, hu.ne_nil, hbf, by rw [← hw_pref, append_assoc]⟩
  · rintro ⟨u, mid, hne, _, rfl⟩ hw
    have hpos : 0 < u.length := length_pos_of_ne_nil hne
    exact hw u ⟨hne, by simp only [length_append]; omega,
      ⟨mid ++ u, by rw [append_assoc]⟩, ⟨u ++ mid, rfl⟩⟩

end ShortestProperBifix

section BifixFreeInsertion

/-- The finite set of all words of exact length `ℓ` over a finite alphabet `α`. -/
def wordsOfLength (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin ℓ → α)).image ofFn

lemma wordsOfLength_def (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    wordsOfLength α ℓ = (Finset.univ : Finset (Fin ℓ → α)).image ofFn := rfl

@[simp, grind =] lemma mem_wordsOfLength {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ : ℕ} {w : List α} : w ∈ wordsOfLength α ℓ ↔ w.length = ℓ := by
  rw [wordsOfLength_def, Finset.mem_image]
  exact ⟨fun ⟨_, _, hw⟩ ↦ hw ▸ length_ofFn,
    fun hw ↦ ⟨fun i ↦ w[i.val]'(by omega), Finset.mem_univ _, ext_getElem (by simp [hw]) (by simp)⟩⟩

@[simp] lemma card_wordsOfLength (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    (wordsOfLength α ℓ).card = Fintype.card α ^ ℓ := by
  rw [wordsOfLength_def, Finset.card_image_of_injective _ ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- The finite set `ℬ_ℓ(α)` of bifix-free words of exact length `ℓ` over a finite alphabet `α`. -/
def bifixFreeWords (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) : Finset (List α) :=
  (wordsOfLength α ℓ).filter IsBifixFree

lemma bifixFreeWords_def (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    bifixFreeWords α ℓ = (wordsOfLength α ℓ).filter IsBifixFree := rfl

@[simp, grind =] lemma mem_bifixFreeWords_iff {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ : ℕ} {w : List α} : w ∈ bifixFreeWords α ℓ ↔ w.length = ℓ ∧ IsBifixFree w := by
  rw [bifixFreeWords_def, Finset.mem_filter, mem_wordsOfLength]

/-- The recurrence sequence `a_ℓ^(q)` enumerating nonempty bifix-free words of length `ℓ ≥ 1` over
a `q`-letter alphabet (`a_0^(q) = 0`, `a_1^(q) = q`, `a_{2k}^(q) = q * a_{2k-1}^(q) - a_k^(q)`,
`a_{2k+1}^(q) = q * a_{2k}^(q)` for `k ≥ 1`). -/
def bifixFreeCount (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q
  | n + 2 =>
    if (n + 2) % 2 = 0 then q * bifixFreeCount q (n + 1) - bifixFreeCount q ((n + 2) / 2)
    else q * bifixFreeCount q (n + 1)
  termination_by n => n
  decreasing_by all_goals omega

lemma bifixFreeCount_def (q n : ℕ) :
    bifixFreeCount q n = match n with
      | 0 => 0
      | 1 => q
      | m + 2 =>
        if (m + 2) % 2 = 0 then q * bifixFreeCount q (m + 1) - bifixFreeCount q ((m + 2) / 2)
        else q * bifixFreeCount q (m + 1) := by
  rcases n with _ | _ | m <;> rw [bifixFreeCount]

@[simp, grind =] lemma bifixFreeCount_zero (q : ℕ) : bifixFreeCount q 0 = 0 := by
  rw [bifixFreeCount]

@[simp, grind =] lemma bifixFreeCount_one (q : ℕ) : bifixFreeCount q 1 = q := by
  rw [bifixFreeCount]

/-- Even-index recurrence `bifixFreeCount q (2 * k) = q * bifixFreeCount q (2 * k - 1) -
bifixFreeCount q k` for `0 < k`. -/
lemma bifixFreeCount_two_mul_pos (q : ℕ) {k : ℕ} (hk : 0 < k) :
    bifixFreeCount q (2 * k) = q * bifixFreeCount q (2 * k - 1) - bifixFreeCount q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h1 : 2 * (m + 1) = (2 * m) + 2 := by omega
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  rw [h1, hsub]; conv_lhs => rw [bifixFreeCount]
  simp only [hmod, ↓reduceIte, hdiv]

/-- Odd-index recurrence `bifixFreeCount q (2 * k + 1) = q * bifixFreeCount q (2 * k)` for
`0 < k`. -/
lemma bifixFreeCount_two_mul_add_one_pos (q : ℕ) {k : ℕ} (hk : 0 < k) :
    bifixFreeCount q (2 * k + 1) = q * bifixFreeCount q (2 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  have hmod : (2 * m + 1 + 2) % 2 = 1 := by omega
  have hprev : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
  rw [h1]; conv_lhs => rw [bifixFreeCount]
  simp only [hmod, Nat.one_ne_zero, ↓reduceIte, hprev]

private lemma isProperBifix_append_iff_of_le {α : Type*} {U M V z : List α}
    (hzU : z.length ≤ U.length) (hzV : z.length ≤ V.length) :
    IsProperBifix z (U ++ M ++ V) ↔
      0 < z.length ∧ U.take z.length = z ∧ V.drop (V.length - z.length) = z := by
  rw [isProperBifix_iff_take_eq_drop]
  have htake : (U ++ M ++ V).take z.length = U.take z.length := by
    rw [append_assoc, take_append_of_le_length hzU]
  have hdrop : (U ++ M ++ V).drop ((U ++ M ++ V).length - z.length) =
      V.drop (V.length - z.length) := by
    have hsub : (U ++ M ++ V).length - z.length = (U ++ M).length + (V.length - z.length) := by
      simp only [length_append]; omega
    rw [hsub, ← drop_drop, drop_left]
  rw [htake, hdrop]
  exact ⟨fun ⟨hpos, _, ht, hd⟩ ↦ ⟨hpos, ht, hd⟩,
    fun ⟨hpos, ht, hd⟩ ↦ ⟨hpos, by simp only [length_append]; omega, ht, hd⟩⟩

/-- Central-letter insertion criterion: if `IsBifixFree (U ++ V)` and `U.length = V.length ∨
U.length = V.length + 1`, then `U ++ a :: V` is bifix-free iff `U ≠ a :: V`. -/
theorem isBifixFree_insert_middle_iff {α : Type*} {U V : List α} (a : α)
    (hbf : IsBifixFree (U ++ V))
    (hUV : U.length = V.length ∨ U.length = V.length + 1) :
    IsBifixFree (U ++ a :: V) ↔ U ≠ a :: V := by
  constructor
  · rintro h rfl
    exact h (a :: V) ⟨cons_ne_nil a V,
      by simp only [length_append, length_cons]; omega, ⟨a :: V, rfl⟩, ⟨a :: V, rfl⟩⟩
  · intro hne
    by_contra hnot
    obtain ⟨z, hz, _, htwo⟩ := exists_isProperBifix_length_le_half hnot
    have hlen_UaV : (U ++ a :: V).length = U.length + V.length + 1 := by
      simp only [length_append, length_cons]; omega
    have hsplit : U ++ a :: V = U ++ [a] ++ V := by simp only [append_assoc, singleton_append]
    rcases hUV with heven | hodd
    · have hz' : IsProperBifix z (U ++ [] ++ V) :=
        (isProperBifix_append_iff_of_le (by omega) (by omega)).mpr
          ((isProperBifix_append_iff_of_le (by omega) (by omega)).mp (hsplit ▸ hz))
      exact hbf z (by simpa only [append_nil] using hz')
    · rcases lt_or_eq_of_le (show z.length ≤ V.length + 1 by omega) with hlt | heq_len
      · have hz' : IsProperBifix z (U ++ [] ++ V) :=
          (isProperBifix_append_iff_of_le (by omega) (by omega)).mpr
            ((isProperBifix_append_iff_of_le (by omega) (by omega)).mp (hsplit ▸ hz))
        exact hbf z (by simpa only [append_nil] using hz')
      · rcases isProperBifix_iff_take_eq_drop.mp hz with ⟨_, _, htake, hdrop⟩
        have hU_eq : z = U := by rw [← htake, heq_len, ← hodd, take_left]
        have haV_eq : z = a :: V := by
          have hsub : (U ++ a :: V).length - z.length = U.length := by omega
          rw [← hdrop, hsub, drop_left]
        exact hne (hU_eq.symm.trans haV_eq)

/-- Deleting a central letter `a` from a bifix-free word `U ++ a :: V` with `V.length ≤ U.length`
and `U.length ≤ V.length + 1` preserves bifix-freeness. -/
lemma IsBifixFree.of_insert_middle {α : Type*} {U V : List α} {a : α}
    (hbf : IsBifixFree (U ++ a :: V))
    (hVU : V.length ≤ U.length) (hUV : U.length ≤ V.length + 1) :
    IsBifixFree (U ++ V) := by
  by_contra hnot
  obtain ⟨u, hu, _, htwo⟩ := exists_isProperBifix_length_le_half hnot
  have huV : u.length ≤ V.length := by simp only [length_append] at htwo; omega
  have hu0 : IsProperBifix u (U ++ [] ++ V) := by simpa only [append_nil] using hu
  have hu1 : IsProperBifix u (U ++ [a] ++ V) :=
    (isProperBifix_append_iff_of_le (huV.trans hVU) huV).mpr
      ((isProperBifix_append_iff_of_le (huV.trans hVU) huV).mp hu0)
  exact hbf u (by simpa only [append_assoc, singleton_append] using hu1)

/-- On an even-length bifix-free word `W` (`W.length = 2 * k`), inserting any letter `a : α` at
the center `k` produces a bifix-free word of length `2 * k + 1`. -/
lemma isBifixFree_take_cons_drop_even {α : Type*} {W : List α} {k : ℕ} (a : α)
    (hlen : W.length = 2 * k) (hbf : IsBifixFree W) :
    IsBifixFree (W.take k ++ a :: W.drop k) := by
  have hU : (W.take k).length = k := length_take_of_le (by omega)
  have hV : (W.drop k).length = k := by simp only [length_drop, hlen]; omega
  have hbf' : IsBifixFree (W.take k ++ W.drop k) := by simpa only [take_append_drop] using hbf
  rw [isBifixFree_insert_middle_iff a hbf' (Or.inl (hU.trans hV.symm))]
  intro heq; have := congrArg length heq; simp only [hU, length_cons, hV] at this; omega

end BifixFreeInsertion

section BifixFreeEnumeration

private lemma take_append_cons_drop_inj {α : Type*} {k : ℕ} {a₁ a₂ : α} {W₁ W₂ : List α}
    (h₁ : k ≤ W₁.length) (h₂ : k ≤ W₂.length)
    (heq : W₁.take k ++ a₁ :: W₁.drop k = W₂.take k ++ a₂ :: W₂.drop k) :
    (a₁, W₁) = (a₂, W₂) := by
  have hU₁ : (W₁.take k).length = k := length_take_of_le h₁
  have hU₂ : (W₂.take k).length = k := length_take_of_le h₂
  have htake : W₁.take k = W₂.take k :=
    (take_left' hU₁).symm.trans ((congrArg (take k) heq).trans (take_left' hU₂))
  rw [htake] at heq
  injection append_cancel_left heq with ha hdrop
  exact Prod.ext ha (by rw [← take_append_drop k W₁, ← take_append_drop k W₂, htake, hdrop])

private lemma exists_insert_middle_eq_of_mem_bifixFreeWords {α : Type*} [Fintype α] [DecidableEq α]
    {k m : ℕ} {Z : List α} (hk : 0 < k) (hm1 : 2 * k - 1 ≤ m) (hm2 : m ≤ 2 * k)
    (hZ : Z ∈ bifixFreeWords α (m + 1)) :
    ∃ (a : α) (W : List α), W ∈ bifixFreeWords α m ∧ W.take k ++ a :: W.drop k = Z := by
  obtain ⟨hlenZ, hbfZ⟩ := mem_bifixFreeWords_iff.mp hZ
  let U := Z.take k; let a := Z[k]'(by omega); let V := Z.drop (k + 1)
  have hZ_eq : U ++ a :: V = Z := by
    simp only [U, a, V]; conv_rhs => rw [← take_append_drop k Z, drop_eq_getElem_cons (by omega)]
  have hU_len : U.length = k := length_take_of_le (by omega)
  have hV_len : V.length = m - k := by simp only [V, length_drop, hlenZ]; omega
  have hlen_UV : (U ++ V).length = m := by simp only [length_append, hU_len, hV_len]; omega
  refine ⟨a, U ++ V, mem_bifixFreeWords_iff.mpr ⟨hlen_UV,
    (hZ_eq.symm ▸ hbfZ).of_insert_middle (by omega) (by omega)⟩, ?_⟩
  rw [← hU_len, take_left, drop_left, hZ_eq]

/-- There is a unique bifix-free word of length `0` (namely `[]`). -/
theorem card_bifixFreeWords_zero (α : Type*) [Fintype α] [DecidableEq α] :
    (bifixFreeWords α 0).card = 1 := by
  have heq : bifixFreeWords α 0 = {[]} := by
    ext w; rw [mem_bifixFreeWords_iff, Finset.mem_singleton, length_eq_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isBifixFree_nil⟩⟩
  rw [heq, Finset.card_singleton]

/-- Odd-length recurrence: `(bifixFreeWords α (2 * k + 1)).card =
Fintype.card α * (bifixFreeWords α (2 * k)).card` for every `k ≥ 1`. -/
theorem card_bifixFreeWords_odd (α : Type*) [Fintype α] [DecidableEq α] {k : ℕ} (hk : 0 < k) :
    (bifixFreeWords α (2 * k + 1)).card = Fintype.card α * (bifixFreeWords α (2 * k)).card := by
  rw [← Finset.card_univ (α := α), ← Finset.card_product]; symm
  refine Finset.card_bij (fun (p : α × List α) _ ↦ p.2.take k ++ p.1 :: p.2.drop k) ?_ ?_ ?_
  · intro ⟨a, W⟩ hp
    obtain ⟨_, hW⟩ := Finset.mem_product.mp hp; dsimp only at hW ⊢
    rw [mem_bifixFreeWords_iff] at hW ⊢
    refine ⟨?_, isBifixFree_take_cons_drop_even a hW.1 hW.2⟩
    have hU : (W.take k).length = k := length_take_of_le (by omega)
    have hV : (W.drop k).length = k := by simp only [length_drop, hW.1]; omega
    simp only [length_append, length_cons, hU, hV]; omega
  · intro ⟨a₁, W₁⟩ hp₁ ⟨a₂, W₂⟩ hp₂ heq
    have hlen₁ : W₁.length = 2 * k := (mem_bifixFreeWords_iff.mp (Finset.mem_product.mp hp₁).2).1
    have hlen₂ : W₂.length = 2 * k := (mem_bifixFreeWords_iff.mp (Finset.mem_product.mp hp₂).2).1
    exact take_append_cons_drop_inj (by omega) (by omega) heq
  · intro Z hZ
    obtain ⟨a, W, hW, hWZ⟩ := exists_insert_middle_eq_of_mem_bifixFreeWords hk (by omega) le_rfl hZ
    exact ⟨(a, W), Finset.mem_product.mpr ⟨Finset.mem_univ a, hW⟩, hWZ⟩

/-- Even-length recurrence: `(bifixFreeWords α (2 * k)).card + (bifixFreeWords α k).card =
Fintype.card α * (bifixFreeWords α (2 * k - 1)).card` for every `k ≥ 1`. -/
theorem card_bifixFreeWords_even (α : Type*) [Fintype α] [DecidableEq α] {k : ℕ} (hk : 0 < k) :
    (bifixFreeWords α (2 * k)).card + (bifixFreeWords α k).card =
      Fintype.card α * (bifixFreeWords α (2 * k - 1)).card := by
  let P : Finset (α × List α) := Finset.univ ×ˢ bifixFreeWords α (2 * k - 1)
  have hcard_P : P.card = Fintype.card α * (bifixFreeWords α (2 * k - 1)).card := by
    simp only [P, Finset.card_product, Finset.card_univ]
  let ins : α × List α → List α := fun p ↦ p.2.take k ++ p.1 :: p.2.drop k
  have hins_inj : Set.InjOn ins P := by
    intro ⟨a₁, W₁⟩ hp₁ ⟨a₂, W₂⟩ hp₂ heq
    simp only [P, Finset.mem_coe, Finset.mem_product, mem_bifixFreeWords_iff] at hp₁ hp₂
    exact take_append_cons_drop_inj (by omega) (by omega) heq
  let S_sq : Finset (List α) := (bifixFreeWords α k).image (fun u ↦ u ++ u)
  have hcard_sq : S_sq.card = (bifixFreeWords α k).card := by
    refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
    rw [Finset.mem_coe, mem_bifixFreeWords_iff] at hu₁ hu₂
    have h1 : (u₁ ++ u₁).take k = u₁ := by rw [← hu₁.1, take_left]
    have h2 : (u₂ ++ u₂).take k = u₂ := by rw [← hu₂.1, take_left]
    exact h1.symm.trans ((congrArg (take k) heq).trans h2)
  have hdisj : _root_.Disjoint (bifixFreeWords α (2 * k)) S_sq := by
    rw [Finset.disjoint_left]; intro Z hZ₁ hZ₂
    rw [mem_bifixFreeWords_iff] at hZ₁
    rcases Finset.mem_image.mp hZ₂ with ⟨u, hu, rfl⟩
    rw [mem_bifixFreeWords_iff] at hu
    exact hZ₁.2 u ⟨ne_nil_of_length_pos (by omega),
      by simp only [length_append, hu.1]; omega, ⟨u, rfl⟩, ⟨u, rfl⟩⟩
  have himg_eq : P.image ins = bifixFreeWords α (2 * k) ∪ S_sq := by
    ext Z
    simp only [Finset.mem_image, Finset.mem_union, P, Finset.mem_product, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a, W⟩, hW, rfl⟩
      dsimp only at hW; rw [mem_bifixFreeWords_iff] at hW
      have hW1 : W.length = 2 * k - 1 := hW.1
      have hU_len : (W.take k).length = k := length_take_of_le (by omega)
      have hV_len : (W.drop k).length = k - 1 := by simp only [length_drop, hW1]; omega
      have hbf_split : IsBifixFree (W.take k ++ W.drop k) := by
        simpa only [take_append_drop] using hW.2
      have hlen_ins : (ins (a, W)).length = 2 * k := by
        simp only [ins, length_append, length_cons, hU_len, hV_len]; omega
      by_cases heq_mid : W.take k = a :: W.drop k
      · right
        refine Finset.mem_image.mpr ⟨W.take k, mem_bifixFreeWords_iff.mpr ⟨hU_len, ?_⟩, ?_⟩
        · intro z hz
          have hz_W : IsProperBifix z W := by
            rw [← take_append_drop k W]
            have hdrop_eq : W.drop k = (W.take k).drop 1 := by
              rw [heq_mid, drop_succ_cons, drop_zero]
            rw [isProperBifix_iff_take_eq_drop] at hz ⊢
            rcases hz with ⟨hpos, hlt, htake, hdrop⟩
            have hsum_len : (W.take k ++ W.drop k).length = 2 * k - 1 := by
              rw [take_append_drop, hW1]
            refine ⟨hpos, by omega, by rw [take_append_of_le_length (by omega), htake], ?_⟩
            have hsub : (W.take k ++ W.drop k).length - z.length =
                k + ((k - 1) - z.length) := by omega
            have hdrop1 : (W.take k ++ W.drop k).drop (k + (k - 1 - z.length)) =
                (W.drop k).drop (k - 1 - z.length) := by rw [← drop_drop, drop_left' hU_len]
            rw [hsub, hdrop1, hdrop_eq, drop_drop]
            have hadd : 1 + (k - 1 - z.length) = (W.take k).length - z.length := by omega
            rw [hadd, hdrop]
          exact hW.2 z hz_W
        · simp only [ins, ← heq_mid]
      · exact Or.inl (mem_bifixFreeWords_iff.mpr ⟨hlen_ins,
          (isBifixFree_insert_middle_iff a hbf_split (Or.inr (by omega))).mpr heq_mid⟩)
    · rintro (hZ | hZ)
      · obtain ⟨a, W, hW, hWZ⟩ := exists_insert_middle_eq_of_mem_bifixFreeWords hk le_rfl
          (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
        exact ⟨(a, W), hW, hWZ⟩
      · rcases Finset.mem_image.mp hZ with ⟨u, hu, rfl⟩
        rcases mem_bifixFreeWords_iff.mp hu with ⟨hlen_u, hbf_u⟩
        rcases u with _ | ⟨a, V⟩
        · simp only [length_nil] at hlen_u; omega
        · simp only [length_cons] at hlen_u
          let W := (a :: V) ++ V
          have hW_len : W.length = 2 * k - 1 := by simp only [W, length_append, length_cons]; omega
          have hW_bf : IsBifixFree W := by
            by_contra hnot
            obtain ⟨z, hz, _, htwo⟩ := exists_isProperBifix_length_le_half hnot
            have hz_le : z.length ≤ V.length := by omega
            have hz_u : IsProperBifix z (a :: V) := by
              rw [isProperBifix_iff_take_eq_drop] at hz ⊢
              rcases hz with ⟨hpos, _, htake, hdrop⟩
              refine ⟨hpos, by simp only [length_cons]; omega, (take_append_of_le_length
                (by simp only [length_cons]; omega)).symm.trans htake, ?_⟩
              have hsubW : W.length - z.length = (a :: V).length + (V.length - z.length) := by
                simp only [W, length_append, length_cons]; omega
              have h1 : W.drop (W.length - z.length) = V.drop (V.length - z.length) := by
                rw [hsubW, ← drop_drop, drop_left]
              have h2 : (a :: V).drop ((a :: V).length - z.length) =
                  V.drop (V.length - z.length) := by
                have hsub_u : (a :: V).length - z.length = (V.length - z.length) + 1 := by
                  simp only [length_cons]; omega
                rw [hsub_u, drop_succ_cons]
              exact h2.trans (h1.symm.trans hdrop)
            exact hbf_u z hz_u
          refine ⟨(a, W), mem_bifixFreeWords_iff.mpr ⟨hW_len, hW_bf⟩, ?_⟩
          have hU_len : (a :: V).length = k := by simp only [length_cons]; omega
          simp only [ins, W, ← hU_len, take_left, drop_left]
  rw [← hcard_P, ← Finset.card_image_of_injOn hins_inj, himg_eq,
    Finset.card_union_of_disjoint hdisj, hcard_sq]

/-- Exact enumeration theorem: for every finite alphabet `α` and every positive word length
`ℓ ≥ 1`, `(bifixFreeWords α ℓ).card = bifixFreeCount (Fintype.card α) ℓ`. -/
theorem card_bifixFreeWords_eq_bifixFreeCount (α : Type*) [Fintype α] [DecidableEq α]
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (bifixFreeWords α ℓ).card = bifixFreeCount (Fintype.card α) ℓ := by
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hℓ) with rfl | hgt1
    · rw [bifixFreeCount_one]
      have heq : bifixFreeWords α 1 = wordsOfLength α 1 := by
        ext w; rw [mem_bifixFreeWords_iff, mem_wordsOfLength]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        obtain ⟨a, rfl⟩ := length_eq_one_iff.mp h
        exact isBifixFree_singleton a
      rw [heq, card_wordsOfLength, pow_one]
    · rcases Nat.mod_two_eq_zero_or_one ℓ with heven | hodd
      · have hk_pos : 0 < ℓ / 2 := by omega
        have h2k : ℓ = 2 * (ℓ / 2) := by omega
        rw [h2k, bifixFreeCount_two_mul_pos _ hk_pos]
        have hrel := card_bifixFreeWords_even α hk_pos
        have ih1 := ih (2 * (ℓ / 2) - 1) (by omega) (by omega)
        have ih2 := ih (ℓ / 2) (by omega) hk_pos
        rw [← ih1, ← ih2, ← hrel]; omega
      · have hk_pos : 0 < ℓ / 2 := by omega
        have h2k1 : ℓ = 2 * (ℓ / 2) + 1 := by omega
        rw [h2k1, bifixFreeCount_two_mul_add_one_pos _ hk_pos, card_bifixFreeWords_odd α hk_pos,
          ih (2 * (ℓ / 2)) (by omega) (by omega)]

end BifixFreeEnumeration

end List
