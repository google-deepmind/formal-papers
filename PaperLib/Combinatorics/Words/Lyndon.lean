module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.Christoffel

/-!
# Lyndon Words, Rotation Characterizations, and Prefix Enumeration

This module develops the combinatorics of Lyndon words over ordered alphabets (`List α`),
covering:

1. **Definition and decidability** (`List.IsLyndon`, `List.instDecidablePredIsLyndon`):
   a finite word `w : List α` over a strict-ordered alphabet `[LT α]` is a Lyndon word if it is
   nonempty and strictly lexicographically smaller than every nontrivial left cyclic rotation
   `w.rotate k` for `0 < k < w.length`.
2. **Order-theoretic characterizations and structural properties** (over `[Preorder α]` and
   `[LinearOrder α]`):
   - equivalence with strict lexicographic comparison against rotations
     (`List.isLyndon_iff_lt_rotate`, `List.isLyndon_iff_lt_cyclicShift`) and with nontrivial
     split rotations `w < v ++ u` (`List.isLyndon_iff_lt_suffix_append`);
   - unique-minimum rotation characterizations (`List.isLyndon_iff_unique_min_rotation`,
     `List.isLyndon_iff_isPrimitive_and_lt_rotation`,
     `List.isLyndon_iff_le_rotation_and_count_eq_one`), requiring multiplicity `1` (equivalently
     primitivity) in the list of cyclic shifts `(List.range w.length).map w.rotate` because
     set-membership `u ∈ (List.range w.length).map w.rotate` collapses periodic repetitions;
   - primitivity (`List.IsLyndon.isPrimitive`), bifix-freeness (`List.IsLyndon.isBifixFree`),
     singletons (`List.isLyndon_singleton`), head-minimality (`List.not_isLyndon_of_mem_lt_head`,
     `List.IsLyndon.head_le_of_mem`), and the Lyndon property for coprime positive lower
     Christoffel words (`List.isLyndon_lowerChristoffel`).
3. **Finite enumeration and prefix counts** (over `[Fintype α] [LinearOrder α]`):
   `List.lyndonWords`, `List.lyndonCountWithPrefix`, and vanishing of
   `List.lyndonCountWithPrefix α p n` whenever `p` starts with a letter larger than some later
   letter of `p` (`List.lyndonCountWithPrefix_eq_zero_of_lt_head`).
4. **Concrete binary witnesses on `List Bool`**:
   `List.isLyndon_witness_00101`, `List.not_isLyndon_witness_011011`,
   `List.not_isLyndon_witness_011011_min_rotation`, `List.lyndonCountWithPrefix_true_false_eq_zero`,
   `List.lyndonWords_bool_three`, and `List.lyndonCountWithPrefix_bool_zero_three`.

## Main declarations

- `List.IsLyndon`, `List.isLyndon_def`, `List.isLyndon_iff`, `List.IsLyndon.ne_nil`,
  `List.instDecidablePredIsLyndon`: Lyndon word predicate and decidability instance.
- `List.isLyndon_iff_lt_rotate`, `List.isLyndon_iff_unique_min_rotation`,
  `List.isLyndon_iff_lt_suffix_append`: lexicographic rotation and conjugate-split
  characterizations of Lyndon words over `[LinearOrder α]`.
- `List.IsLyndon.isPrimitive`, `List.IsLyndon.isBifixFree`, `List.isLyndon_singleton`,
  `List.not_isLyndon_of_mem_lt_head`, `List.isLyndon_lowerChristoffel`: primitivity,
  unborderedness, singletons, head-minimality, and Christoffel Lyndon words.
- `List.lyndonWords`, `List.mem_lyndonWords_iff`, `List.lyndonCountWithPrefix`,
  `List.lyndonCountWithPrefix_eq_zero_of_lt_head`: fixed-length Lyndon finsets and prefix-filtered
  enumeration.
- `List.isLyndon_witness_00101`, `List.not_isLyndon_witness_011011`,
  `List.lyndonCountWithPrefix_true_false_eq_zero`: concrete binary witnesses over `Bool`.

## References

* Peter Kagey, *Ranking and Unranking Restricted Permutations*, arXiv:2210.17021 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### Lyndon word predicate and decidability -/

section LyndonPredicate

/-- A finite word `w : List α` over a strict-ordered alphabet is a Lyndon word if it is nonempty
and strictly lexicographically smaller than every nontrivial left cyclic rotation `w.rotate k`
with `0 < k < w.length`. -/
def IsLyndon {α : Type*} [LT α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ k, 0 < k → k < w.length → List.Lex (· < ·) w (w.rotate k)

lemma isLyndon_def {α : Type*} [LT α] (w : List α) :
    IsLyndon w = (w ≠ [] ∧ ∀ k, 0 < k → k < w.length → List.Lex (· < ·) w (w.rotate k)) := rfl

@[simp, grind =] lemma isLyndon_iff {α : Type*} [LT α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ k, 0 < k → k < w.length → List.Lex (· < ·) w (w.rotate k) := Iff.rfl

/-- Every Lyndon word is nonempty. -/
lemma IsLyndon.ne_nil {α : Type*} [LT α] {w : List α} (hw : IsLyndon w) : w ≠ [] := hw.1

/-- A Lyndon word is strictly lexicographically smaller than each nontrivial rotation
`w.rotate k` (`0 < k < w.length`). -/
lemma IsLyndon.lex_rotate {α : Type*} [LT α] {w : List α} (hw : IsLyndon w) {k : ℕ}
    (hk0 : 0 < k) (hk : k < w.length) : List.Lex (· < ·) w (w.rotate k) :=
  hw.2 k hk0 hk

/-- The empty word is not a Lyndon word. -/
lemma not_isLyndon_nil {α : Type*} [LT α] : ¬ IsLyndon ([] : List α) :=
  fun h ↦ h.ne_nil rfl

/-- Equivalent formulation of `List.IsLyndon` in terms of `List.cyclicShift`. -/
lemma isLyndon_iff_lex_cyclicShift {α : Type*} [LT α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ k, 0 < k → k < w.length → List.Lex (· < ·) w (cyclicShift w k) := by
  simp only [isLyndon_iff, cyclicShift_def]

/-- Bounded-index characterization of `List.IsLyndon` over `k < w.length`. -/
lemma isLyndon_iff_forall_lt {α : Type*} [LT α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ k < w.length, 0 < k → List.Lex (· < ·) w (w.rotate k) := by
  simp only [isLyndon_iff]
  exact and_congr_right fun _ ↦ ⟨fun h k hk h0 ↦ h k h0 hk, fun h k h0 hk ↦ h k hk h0⟩

/-- Decidability of `List.IsLyndon` when `α` has decidable equality and a decidable strict
order. -/
instance instDecidablePredIsLyndon {α : Type*} [DecidableEq α] [LT α] [DecidableLT α] :
    DecidablePred (IsLyndon (α := α)) :=
  fun _ ↦ decidable_of_iff _ isLyndon_iff_forall_lt.symm

/-- Every single-letter word `[a]` is a Lyndon word. -/
lemma isLyndon_singleton {α : Type*} [LT α] (a : α) : IsLyndon [a] :=
  ⟨cons_ne_nil a [], fun k hk0 hk ↦ by simp only [length_singleton] at hk; omega⟩

end LyndonPredicate

/-! ### Structural properties over preorders -/

section LyndonPreorder

/-- Every Lyndon word over a preorder is primitive (`List.IsPrimitive`). -/
theorem IsLyndon.isPrimitive {α : Type*} [Preorder α] {w : List α} (hw : IsLyndon w) :
    IsPrimitive w := by
  rw [isPrimitive_iff]
  refine ⟨hw.ne_nil, fun d hd0 hd hrot ↦ ?_⟩
  have hlex : List.Lex (· < ·) w w := by
    have h := hw.lex_rotate hd0 hd
    rwa [hrot] at h
  exact asymm hlex hlex

/-- If a word `w = a :: t` contains a letter `b ∈ t` strictly smaller than its initial letter `a`,
then `w` cannot be a Lyndon word. -/
theorem not_isLyndon_of_mem_lt_head {α : Type*} [Preorder α] {w : List α} {a : α} {t : List α}
    (hw : w = a :: t) (hbt : ∃ b ∈ t, b < a) : ¬ IsLyndon w := by
  intro hly
  rcases hbt with ⟨b, hb, hba⟩
  rcases append_of_mem hb with ⟨u, v, rfl⟩
  subst hw
  set k := (a :: u).length
  have hk0 : 0 < k := by simp [k]
  have hk_lt : k < (a :: (u ++ b :: v)).length := by simp [k]
  have hrot : (a :: (u ++ b :: v)).rotate k = b :: (v ++ a :: u) := by
    rw [← cons_append]
    exact rotate_append_length_eq (a :: u) (b :: v)
  have hlex := hly.lex_rotate hk0 hk_lt
  rw [hrot] at hlex
  cases hlex with
  | rel hab => exact lt_asymm hba hab
  | cons _ => exact lt_irrefl a hba

end LyndonPreorder

/-! ### Characterizations and structure over linear orders -/

section LyndonLinearOrder

private lemma list_lt_iff_lex_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α} :
    l₁ < l₂ ↔ List.Lex (· < ·) l₁ l₂ :=
  lt_iff_lex_lt l₁ l₂

/-- Over a linear order, `w` is Lyndon iff it is nonempty and strictly less than every nontrivial
left rotation `w.rotate k` (`0 < k < w.length`) in the lexicographic `LinearOrder (List α)`. -/
theorem isLyndon_iff_lt_rotate {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ k, 0 < k → k < w.length → w < w.rotate k := by
  simp only [isLyndon_iff, list_lt_iff_lex_lt]

/-- A Lyndon word over a linear order is strictly smaller than every nontrivial cyclic rotation
`w.rotate k` (`0 < k < w.length`). -/
lemma IsLyndon.lt_rotate {α : Type*} [LinearOrder α] {w : List α} (hw : IsLyndon w) {k : ℕ}
    (hk0 : 0 < k) (hk : k < w.length) : w < w.rotate k :=
  (isLyndon_iff_lt_rotate.mp hw).2 k hk0 hk

/-- Equivalent formulation of `List.isLyndon_iff_lt_rotate` using `List.cyclicShift`. -/
lemma isLyndon_iff_lt_cyclicShift {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ k, 0 < k → k < w.length → w < cyclicShift w k := by
  simp only [isLyndon_iff_lt_rotate, cyclicShift_def]

private lemma count_map_rotate_eq_one_iff {α : Type*} [DecidableEq α] {w : List α}
    (hw : w ≠ []) :
    ((List.range w.length).map w.rotate).count w = 1 ↔
      ∀ k, 0 < k → k < w.length → w.rotate k ≠ w := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (length_pos_of_ne_nil hw).ne'
  rw [hm, range_succ_eq_map, map_cons, rotate_zero, count_cons_self, Nat.succ_inj,
    count_eq_zero, mem_map]
  constructor
  · intro h k hk0 hk
    refine fun heq ↦ h ⟨k, mem_map.mpr ⟨k - 1, mem_range.mpr (by omega), ?_⟩, heq⟩
    exact Nat.sub_add_cancel hk0
  · rintro h ⟨k, hk, heq⟩
    rcases mem_map.mp hk with ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    exact h (j + 1) (Nat.succ_pos j) (by omega) heq

/-- Unique-minimum rotation characterization of Lyndon words: over a linear order, `w` is a Lyndon
word iff it is nonempty, strictly smaller than every rotation distinct from `w`, and appears with
multiplicity `1` in the rotation list `(List.range w.length).map w.rotate`. -/
theorem isLyndon_iff_unique_min_rotation {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔
      w ≠ [] ∧ (∀ u ∈ (List.range w.length).map w.rotate, u ≠ w → w < u) ∧
        ((List.range w.length).map w.rotate).count w = 1 := by
  constructor
  · intro hw
    refine ⟨hw.ne_nil, ?_, (count_map_rotate_eq_one_iff hw.ne_nil).mpr hw.isPrimitive.2⟩
    intro u hu hne
    rcases mem_map.mp hu with ⟨k, hk, rfl⟩
    rw [mem_range] at hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
    exact hw.lt_rotate hk0 hk
  · rintro ⟨hne, hlt, hcnt⟩
    have hprim := (count_map_rotate_eq_one_iff hne).mp hcnt
    refine isLyndon_iff_lt_rotate.mpr ⟨hne, fun k hk0 hk ↦ ?_⟩
    exact hlt (w.rotate k) (mem_map.mpr ⟨k, mem_range.mpr hk, rfl⟩) (hprim k hk0 hk)

/-- Equivalent unique-minimum characterization coupling primitivity with strict minimality among
all rotations distinct from `w`. -/
theorem isLyndon_iff_isPrimitive_and_lt_rotation {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔
      IsPrimitive w ∧ ∀ u ∈ (List.range w.length).map w.rotate, u ≠ w → w < u := by
  rw [isLyndon_iff_unique_min_rotation, isPrimitive_iff]
  constructor
  · rintro ⟨hne, hlt, hcnt⟩
    exact ⟨⟨hne, (count_map_rotate_eq_one_iff hne).mp hcnt⟩, hlt⟩
  · rintro ⟨⟨hne, hprim⟩, hlt⟩
    exact ⟨hne, hlt, (count_map_rotate_eq_one_iff hne).mpr hprim⟩

/-- Equivalent unique-minimum characterization using weak inequality `w ≤ u` across all rotations
together with multiplicity `1` in `(List.range w.length).map w.rotate`. -/
theorem isLyndon_iff_le_rotation_and_count_eq_one {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔
      w ≠ [] ∧ (∀ u ∈ (List.range w.length).map w.rotate, w ≤ u) ∧
        ((List.range w.length).map w.rotate).count w = 1 := by
  rw [isLyndon_iff_unique_min_rotation]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h u hu ↦ ?_, fun h u hu hne ↦ ?_⟩
  · by_cases heq : u = w
    · exact heq ▸ le_rfl
    · exact (h u hu heq).le
  · exact lt_of_le_of_ne (h u hu) hne.symm

/-- Conjugate-split characterization of Lyndon words: over a linear order, `w` is a Lyndon word
iff it is nonempty and `w < v ++ u` for every factorization `w = u ++ v` into nonempty words
`u` and `v`. -/
theorem isLyndon_iff_lt_suffix_append {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → w < v ++ u := by
  rw [isLyndon_iff_lt_rotate]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h u v hu hv rfl
    have hk0 : 0 < u.length := length_pos_of_ne_nil hu
    have hk : u.length < (u ++ v).length := by
      simp only [length_append]; exact Nat.lt_add_of_pos_right (length_pos_of_ne_nil hv)
    simpa [rotate_append_length_eq u v] using h u.length hk0 hk
  · intro h k hk0 hk
    have htake_ne : w.take k ≠ [] := fun h0 ↦ by
      have hlen := congrArg length h0
      simp only [length_take, length_nil] at hlen
      omega
    have hdrop_ne : w.drop k ≠ [] := fun h0 ↦ by
      have hlen := congrArg length h0
      simp only [length_drop, length_nil] at hlen
      omega
    have hrot := rotate_eq_drop_append_take (l := w) hk.le
    rw [hrot]
    exact h (w.take k) (w.drop k) htake_ne hdrop_ne (take_append_drop k w).symm

/-- Every letter in the tail of a Lyndon word `a :: t` is at least the initial letter `a`. -/
lemma IsLyndon.head_le_of_mem {α : Type*} [LinearOrder α] {a : α} {t : List α}
    (hw : IsLyndon (a :: t)) {b : α} (hb : b ∈ t) : a ≤ b := by
  by_contra hlt
  exact not_isLyndon_of_mem_lt_head rfl ⟨b, hb, not_le.mp hlt⟩ hw

private lemma append_lt_append_left_of_lt {α : Type*} [LinearOrder α] (u : List α)
    {r l : List α} (h : r < l) : u ++ r < u ++ l :=
  list_lt_iff_lex_lt.mpr (Lex.append_left (· < ·) (list_lt_iff_lex_lt.mp h) u)

private lemma lt_of_append_lt_append_left {α : Type*} [LinearOrder α] (u : List α)
    {r l : List α} (h : u ++ r < u ++ l) : r < l := by
  rcases lt_trichotomy r l with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd (append_lt_append_left_of_lt u hgt) (lt_asymm h)

private lemma append_lt_append_right_of_length_eq {α : Type*} [LinearOrder α]
    {r l : List α} (hlen : r.length = l.length) (u : List α) (h : r < l) :
    r ++ u < l ++ u := by
  induction r generalizing l with
  | nil =>
    have hl : l = [] := length_eq_zero_iff.mp hlen.symm
    subst hl
    exact absurd h (lt_irrefl _)
  | cons a r' ih =>
    rcases l with _ | ⟨b, l'⟩
    · simp at hlen
    · simp only [length_cons, Nat.succ.injEq] at hlen
      rw [list_lt_iff_lex_lt] at h ⊢
      cases h with
      | rel hab => exact Lex.rel hab
      | cons hr => exact Lex.cons (list_lt_iff_lex_lt.mp (ih hlen (list_lt_iff_lex_lt.mpr hr)))

private lemma lt_of_append_lt_append_right {α : Type*} [LinearOrder α]
    {l r : List α} (hlen : l.length = r.length) (u : List α) (h : l ++ u < r ++ u) :
    l < r := by
  rcases lt_trichotomy l r with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd (append_lt_append_right_of_length_eq hlen.symm u hgt) (lt_asymm h)

/-- Every Lyndon word over a linear order is bifix-free (`List.IsBifixFree`). -/
theorem IsLyndon.isBifixFree {α : Type*} [LinearOrder α] {w : List α} (hw : IsLyndon w) :
    IsBifixFree w := by
  rw [isBifixFree_iff]
  intro u hu
  rcases hu.isPrefix with ⟨r, hr⟩
  rcases hu.isSuffix with ⟨l, hl⟩
  have hr_ne : r ≠ [] := fun h0 ↦ by
    rw [h0, append_nil] at hr
    have hlt := hu.length_lt
    rw [hr] at hlt
    exact Nat.lt_irrefl _ hlt
  have hl_ne : l ≠ [] := fun h0 ↦ by
    rw [h0, nil_append] at hl
    have hlt := hu.length_lt
    rw [hl] at hlt
    exact Nat.lt_irrefl _ hlt
  have hlen : l.length = r.length := by
    have h1 := congrArg length hr
    have h2 := congrArg length hl
    simp only [length_append] at h1 h2
    omega
  have h1 : u ++ r < u ++ l := by
    calc u ++ r = w := hr
      _ < u ++ l := (isLyndon_iff_lt_suffix_append.mp hw).2 l u hl_ne hu.ne_nil hl.symm
  have hrl : r < l := lt_of_append_lt_append_left u h1
  have h2 : l ++ u < r ++ u := by
    calc l ++ u = w := hl
      _ < r ++ u := (isLyndon_iff_lt_suffix_append.mp hw).2 u r hu.ne_nil hr_ne hr.symm
  have hlr : l < r := lt_of_append_lt_append_right hlen u h2
  exact lt_asymm hrl hlr

private lemma countTrue_take_lowerChristoffel {a b m : ℕ} (hm : m ≤ a + b) :
    countTrue ((lowerChristoffel a b).take m) = (m * b) / (a + b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < a + b := by omega
    have hlen : m < (lowerChristoffel a b).length := by
      simpa [length_lowerChristoffel] using hm'
    rw [take_succ_eq_append_getElem hlen, countTrue_append, ih hm'.le, countTrue_cons,
      countTrue_nil, Nat.zero_add, getElem_lowerChristoffel a b hm']
    have hpos : 0 < a + b := by omega
    have hmono : (m * b) / (a + b) ≤ ((m + 1) * b) / (a + b) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right b (Nat.le_succ m))
    have hstep : ((m + 1) * b) / (a + b) ≤ (m * b) / (a + b) + 1 := by
      have hmul : (m + 1) * b ≤ m * b + (a + b) := by
        have : b ≤ a + b := Nat.le_add_left b a
        nlinarith
      exact (Nat.div_le_div_right hmul).trans_eq (Nat.add_div_right (m * b) hpos)
    by_cases hgt : ((m + 1) * b) / (a + b) > (m * b) / (a + b)
    · simp only [decide_eq_true_eq, hgt, ↓reduceIte]; omega
    · simp only [decide_eq_true_eq, hgt, ↓reduceIte]; omega

private lemma countTrue_take_rotate_lowerChristoffel {a b k m : ℕ}
    (hk : k ≤ a + b) (hm : k + m ≤ a + b) :
    countTrue (((lowerChristoffel a b).rotate k).take m) =
      ((k + m) * b) / (a + b) - (k * b) / (a + b) := by
  have hrot : (lowerChristoffel a b).rotate k =
      (lowerChristoffel a b).drop k ++ (lowerChristoffel a b).take k :=
    rotate_eq_drop_append_take (by simpa [length_lowerChristoffel] using hk)
  have hdrop_len : m ≤ ((lowerChristoffel a b).drop k).length := by
    simp only [length_drop, length_lowerChristoffel]; omega
  rw [hrot, take_append_of_le_length hdrop_len]
  have hsum : (lowerChristoffel a b).take (k + m) =
      (lowerChristoffel a b).take k ++ ((lowerChristoffel a b).drop k).take m := by
    rw [take_add]
  have hcnt := congrArg countTrue hsum
  rw [countTrue_append, countTrue_take_lowerChristoffel hm,
    countTrue_take_lowerChristoffel hk] at hcnt
  omega

private lemma bool_list_lt_of_countTrue_take {l₁ l₂ : List Bool} {m : ℕ}
    (hlen : l₁.length = l₂.length) (hm : m ≤ l₁.length)
    (hle : ∀ j ≤ m, countTrue (l₁.take j) ≤ countTrue (l₂.take j))
    (hlt : countTrue (l₁.take m) < countTrue (l₂.take m)) : l₁ < l₂ := by
  induction l₁ generalizing l₂ m with
  | nil =>
    have hl2 : l₂ = [] := length_eq_zero_iff.mp hlen.symm
    subst hl2
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp at hlt
  | cons x xs ih =>
    rcases l₂ with _ | ⟨y, ys⟩
    · simp at hlen
    · cases m with
      | zero => simp at hlt
      | succ m' =>
        simp only [length_cons, Nat.succ.injEq] at hlen hm
        have hj1 : countTrue ((x :: xs).take 1) ≤ countTrue ((y :: ys).take 1) :=
          hle 1 (Nat.succ_le_succ (Nat.zero_le m'))
        simp only [take_succ_cons, take_zero, countTrue_cons, countTrue_nil, Nat.zero_add] at hj1
        have hm' : m' ≤ xs.length := Nat.le_of_succ_le_succ hm
        cases x <;> cases y
        · have hle' : ∀ j ≤ m', countTrue (xs.take j) ≤ countTrue (ys.take j) := fun j hj ↦ by
            have h := hle (j + 1) (Nat.succ_le_succ hj)
            simpa only [take_succ_cons, countTrue_cons, Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero] using h
          have hlt' : countTrue (xs.take m') < countTrue (ys.take m') := by
            simpa only [take_succ_cons, countTrue_cons, Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero] using hlt
          exact list_lt_iff_lex_lt.mpr (Lex.cons (list_lt_iff_lex_lt.mp (ih hlen hm' hle' hlt')))
        · exact list_lt_iff_lex_lt.mpr (Lex.rel Bool.false_lt_true)
        · simp at hj1
        · have hle' : ∀ j ≤ m', countTrue (xs.take j) ≤ countTrue (ys.take j) := fun j hj ↦ by
            have h := hle (j + 1) (Nat.succ_le_succ hj)
            simp only [take_succ_cons, countTrue_cons, ↓reduceIte] at h
            exact Nat.le_of_succ_le_succ h
          have hlt' : countTrue (xs.take m') < countTrue (ys.take m') := by
            simp only [take_succ_cons, countTrue_cons, ↓reduceIte] at hlt
            exact Nat.lt_of_succ_lt_succ hlt
          exact list_lt_iff_lex_lt.mpr (Lex.cons (list_lt_iff_lex_lt.mp (ih hlen hm' hle' hlt')))

/-- Every lower Christoffel word `lowerChristoffel a b` with coprime positive slopes `1 ≤ a`,
`1 ≤ b` is a binary Lyndon word. -/
theorem isLyndon_lowerChristoffel {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) : IsLyndon (lowerChristoffel a b) := by
  refine isLyndon_iff_lt_rotate.mpr ⟨fun h0 ↦ ?_, fun k hk0 hk ↦ ?_⟩
  · have hlen := congrArg length h0
    simp only [length_lowerChristoffel, length_nil] at hlen
    omega
  · rw [length_lowerChristoffel] at hk
    set n := a + b
    have hn_pos : 0 < n := by omega
    have hcop' : Nat.Coprime n b := by simpa [n, Nat.coprime_add_self_left] using hcop
    have hndvd : ¬ n ∣ k * b := fun hdvd ↦
      Nat.not_lt_of_ge (Nat.le_of_dvd hk0 (hcop'.dvd_of_dvd_mul_right hdvd)) hk
    have hmod_pos : 0 < (k * b) % n := Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
    have hmod_lt : (k * b) % n < n := Nat.mod_lt _ hn_pos
    have hdiv : n * ((k * b) / n) + (k * b) % n = k * b := Nat.div_add_mod _ _
    have hle : ∀ j ≤ n - k,
        countTrue ((lowerChristoffel a b).take j) ≤
          countTrue (((lowerChristoffel a b).rotate k).take j) := by
      intro j hj
      rw [countTrue_take_lowerChristoffel (by omega),
        countTrue_take_rotate_lowerChristoffel hk.le (by omega)]
      have hmul : n * ((k * b) / n) + j * b ≤ (k + j) * b := by nlinarith
      have hdiv_le : (k * b) / n + (j * b) / n ≤ ((k + j) * b) / n := by
        rw [← Nat.mul_add_div hn_pos]
        exact Nat.div_le_div_right hmul
      dsimp only [n] at hdiv_le
      omega
    have hlt : countTrue ((lowerChristoffel a b).take (n - k)) <
        countTrue (((lowerChristoffel a b).rotate k).take (n - k)) := by
      rw [countTrue_take_lowerChristoffel (by omega),
        countTrue_take_rotate_lowerChristoffel hk.le (by omega),
        show k + (n - k) = n by omega, Nat.mul_div_cancel_left b hn_pos]
      set q := (k * b) / n
      set r := (k * b) % n
      have hq_lt : q < b := by
        rw [Nat.div_lt_iff_lt_mul hn_pos, Nat.mul_comm b n]
        exact Nat.mul_lt_mul_of_pos_right hk (by omega)
      have hsum : (n - k) * b + k * b = n * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk.le]
      have hdecomp : (n - k) * b = n * (b - 1 - q) + (n - r) := by
        have hsub_q : ((b - 1 - q : ℕ) : ℤ) = (b : ℤ) - 1 - (q : ℤ) := by omega
        zify [hk.le, hmod_lt.le] at hsum hdiv ⊢
        rw [hsub_q]
        linarith
      rw [hdecomp, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt (by omega : n - r < n), Nat.add_zero]
      omega
    refine bool_list_lt_of_countTrue_take (by simp [length_rotate]) ?_ hle hlt
    simp only [length_lowerChristoffel]
    omega

end LyndonLinearOrder

/-! ### Finite enumeration and prefix counting -/

section LyndonEnumeration

/-- The finite set of all Lyndon words of length `n` over a finite linearly ordered alphabet
`α`. -/
def lyndonWords (α : Type*) [Fintype α] [LinearOrder α] (n : ℕ) : Finset (List α) :=
  (wordsOfLength α n).filter IsLyndon

lemma lyndonWords_def (α : Type*) [Fintype α] [LinearOrder α] (n : ℕ) :
    lyndonWords α n = (wordsOfLength α n).filter IsLyndon := rfl

@[simp, grind =] lemma mem_lyndonWords_iff {α : Type*} [Fintype α] [LinearOrder α]
    {n : ℕ} {w : List α} : w ∈ lyndonWords α n ↔ w.length = n ∧ IsLyndon w := by
  rw [lyndonWords_def, Finset.mem_filter, mem_wordsOfLength]

/-- There are no Lyndon words of length `0`. -/
@[simp, grind =] lemma lyndonWords_zero (α : Type*) [Fintype α] [LinearOrder α] :
    lyndonWords α 0 = ∅ := by
  ext w
  simp only [mem_lyndonWords_iff, length_eq_zero_iff, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact not_isLyndon_nil

/-- The Lyndon words of length `1` over `α` are precisely the single-letter words `[a]`. -/
lemma lyndonWords_one (α : Type*) [Fintype α] [LinearOrder α] :
    lyndonWords α 1 = Finset.univ.map ⟨fun a ↦ [a], fun _ _ h ↦ (cons.inj h).1⟩ := by
  ext w
  simp only [mem_lyndonWords_iff, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlen, _⟩
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp hlen
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨rfl, isLyndon_singleton a⟩

/-- The number of Lyndon words of length `1` over `α` equals `Fintype.card α`. -/
lemma card_lyndonWords_one (α : Type*) [Fintype α] [LinearOrder α] :
    (lyndonWords α 1).card = Fintype.card α := by
  rw [lyndonWords_one, Finset.card_map, Finset.card_univ]

/-- Every word in `lyndonWords α n` is bifix-free (`bifixFreeWords α n`). -/
lemma lyndonWords_subset_bifixFreeWords (α : Type*) [Fintype α] [LinearOrder α] (n : ℕ) :
    lyndonWords α n ⊆ bifixFreeWords α n := by
  intro w hw
  rw [mem_lyndonWords_iff] at hw
  exact mem_bifixFreeWords_iff.mpr ⟨hw.1, hw.2.isBifixFree⟩

/-- Number of Lyndon words of length `n` over a finite linearly ordered alphabet `α` beginning
with prefix `p`. -/
def lyndonCountWithPrefix (α : Type*) [Fintype α] [LinearOrder α] (p : List α) (n : ℕ) : ℕ :=
  ((lyndonWords α n).filter (p <+: ·)).card

lemma lyndonCountWithPrefix_def (α : Type*) [Fintype α] [LinearOrder α] (p : List α) (n : ℕ) :
    lyndonCountWithPrefix α p n = ((lyndonWords α n).filter (p <+: ·)).card := rfl

/-- Counting Lyndon words with the empty prefix `[]` counts all Lyndon words of length `n`. -/
lemma lyndonCountWithPrefix_nil (α : Type*) [Fintype α] [LinearOrder α] (n : ℕ) :
    lyndonCountWithPrefix α [] n = (lyndonWords α n).card := by
  simp [lyndonCountWithPrefix_def]

/-- There are no Lyndon words of length `0` with any prefix `p`. -/
@[simp, grind =] lemma lyndonCountWithPrefix_zero (α : Type*) [Fintype α] [LinearOrder α]
    (p : List α) : lyndonCountWithPrefix α p 0 = 0 := by
  simp [lyndonCountWithPrefix_def]

/-- No Lyndon word of length `n` can have prefix `p` when `n < p.length`. -/
lemma lyndonCountWithPrefix_eq_zero_of_lt (α : Type*) [Fintype α] [LinearOrder α]
    {p : List α} {n : ℕ} (hn : n < p.length) : lyndonCountWithPrefix α p n = 0 := by
  rw [lyndonCountWithPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpref
  rw [mem_lyndonWords_iff] at hw
  have hle := hpref.length_le
  omega

/-- If a prefix `p = a :: t` contains an entry `b ∈ t` strictly smaller than its initial letter
`a`, then no Lyndon word of any length `n` begins with `p`, so `lyndonCountWithPrefix α p n = 0`. -/
theorem lyndonCountWithPrefix_eq_zero_of_lt_head (α : Type*) [Fintype α] [LinearOrder α]
    {p : List α} {a : α} {t : List α} (hp : p = a :: t) (hbt : ∃ b ∈ t, b < a) (n : ℕ) :
    lyndonCountWithPrefix α p n = 0 := by
  rw [lyndonCountWithPrefix_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpref
  rw [mem_lyndonWords_iff] at hw
  rcases hpref with ⟨s, rfl⟩
  rcases hbt with ⟨b, hb, hba⟩
  subst hp
  exact not_isLyndon_of_mem_lt_head (a := a) (t := t ++ s) rfl
    ⟨b, mem_append_left s hb, hba⟩ hw.2

end LyndonEnumeration

/-! ### Concrete binary witnesses over `Bool` -/

section LyndonWitnesses

/-- Positive binary witness: `00101` (`[false, false, true, false, true]`) is a Lyndon word. -/
theorem isLyndon_witness_00101 : IsLyndon [false, false, true, false, true] := by decide

/-- Negative binary witness: `011011` (`[false, true, true, false, true, true]`) is not a
Lyndon word because rotating by `3` positions returns it to itself. -/
theorem not_isLyndon_witness_011011 : ¬ IsLyndon [false, true, true, false, true, true] := by
  decide

/-- Multiplicity separation witness on `011011`: `[false, true, true, false, true, true]` is
strictly smaller than every *distinct* element of its rotation list, yet occurs twice (`count = 2`)
and therefore fails to be a Lyndon word. -/
theorem not_isLyndon_witness_011011_min_rotation :
    let w := [false, true, true, false, true, true]
    w ≠ [] ∧ (∀ u ∈ (List.range w.length).map w.rotate, u ≠ w → w < u) ∧
      ((List.range w.length).map w.rotate).count w = 2 ∧ ¬ IsLyndon w := by
  decide

/-- Every prefix starting with `10` (`true :: false :: t`) yields `0` binary Lyndon words of any
length `n`. -/
@[simp] theorem lyndonCountWithPrefix_true_false_eq_zero (t : List Bool) (n : ℕ) :
    lyndonCountWithPrefix Bool (true :: false :: t) n = 0 :=
  lyndonCountWithPrefix_eq_zero_of_lt_head Bool rfl ⟨false, mem_cons_self, Bool.false_lt_true⟩ n

/-- Exhaustive enumeration witness: the binary Lyndon words of length `3` are `001` and `011`. -/
theorem lyndonWords_bool_three :
    lyndonWords Bool 3 = {[false, false, true], [false, true, true]} := by
  decide

/-- Prefix count witness: there are `2` binary Lyndon words of length `3` starting with `0`. -/
theorem lyndonCountWithPrefix_bool_zero_three :
    lyndonCountWithPrefix Bool [false] 3 = 2 := by
  decide

end LyndonWitnesses

end List
