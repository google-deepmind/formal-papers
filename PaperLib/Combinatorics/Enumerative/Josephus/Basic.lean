module

public import Mathlib.Data.List.Intervals
public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.List.Rotate

/-!
# Circular Josephus Elimination, Modular Recurrence, and Binary Closed Forms

This module develops the circular Josephus elimination process on lists and derives the classical
modular recurrence and binary closed forms on `ℕ`:

1. **Circular list elimination**: `PaperLib.List.josephusRound` models a single circular counting
   round (rotating left by `k - 1` positions to bring the `k`-th counted element to the head and
   removing it via `List.tail`), while `PaperLib.List.josephusElim` and
   `PaperLib.List.josephusElim?` iterate this round by well-founded recursion on length until a
   unique survivor remains.
2. **Functoriality, membership, and universal indexing**: `PaperLib.List.josephusRound_map`,
   `PaperLib.List.josephusRound_iterate_map`, `PaperLib.List.josephusElim_map`, and
   `PaperLib.List.josephusElim?_map` establish equivariance of circular elimination under arbitrary
   maps `f : α → β`, `PaperLib.List.josephusElim_mem` shows the survivor belongs to the initial
   list, and `PaperLib.List.josephusElim_eq_getElem_josephusZero` identifies the survivor of any
   non-empty list `l` with `l[PaperLib.Nat.josephusZero l.length k]`.
3. **Zero-indexed and one-indexed Josephus numbers**: `PaperLib.Nat.josephusZero` evaluates the
   modular recurrence without constructing a list, and `PaperLib.Nat.josephus` shifts the index
   for nonempty circles. The equations `josephusZero_def` and `josephus_def` prove agreement with
   circular elimination on `List.range n` and `List.Ico 1 (n + 1)`, including the totalized
   cases `n = 0` and `k = 0`.
4. **Modular recurrence and closed forms**: `PaperLib.Nat.josephusZero_succ` and
   `PaperLib.Nat.josephus_succ` derive the modular one-step recurrence directly from circular
   rotation on `List.range (n + 1)`, yielding closed forms for `k = 1`, parity doubling laws for
   `k = 2`, Knuth's binary shift formulas `PaperLib.Nat.josephusZero_two_pow_add` and
   `PaperLib.Nat.josephus_two_pow_add`, and concrete benchmarks.

## Main definitions

- `PaperLib.List.josephusRound`, `PaperLib.List.josephusElim`, `PaperLib.List.josephusElim?`:
  single circular elimination round and iterated survivor selection on lists.
- `PaperLib.Nat.josephusZero`, `PaperLib.Nat.josephus`: 0-indexed and 1-indexed Josephus numbers
  on `[0, 1, ..., n - 1]` and `[1, 2, ..., n]`.

## Main results

- `PaperLib.List.josephusRound_map`, `PaperLib.List.josephusRound_iterate_map`,
  `PaperLib.List.josephusElim_map`, `PaperLib.List.josephusElim?_map`,
  `PaperLib.List.josephusElim_mem`, `PaperLib.List.josephusElim_eq_getElem_josephusZero`:
  functoriality under `List.map`, survivor membership, and universal list indexing.
- `PaperLib.Nat.josephus_eq_josephusZero_add_one`, `PaperLib.Nat.josephusZero_lt`,
  `PaperLib.Nat.one_le_josephus`, `PaperLib.Nat.josephus_le`: shift bridge and range bounds for
  0-indexed and 1-indexed Josephus numbers.
- `PaperLib.List.josephusRound_range_succ`, `PaperLib.Nat.josephusZero_succ`,
  `PaperLib.Nat.josephus_succ`: modular one-step recurrences proved from circular elimination.
- `PaperLib.Nat.josephusZero_step_one`, `PaperLib.Nat.josephus_step_one`,
  `PaperLib.Nat.josephusZero_mul_two`, `PaperLib.Nat.josephusZero_mul_two_add_one`,
  `PaperLib.Nat.josephus_mul_two`, `PaperLib.Nat.josephus_mul_two_add_one`,
  `PaperLib.Nat.josephusZero_two_pow_add`, `PaperLib.Nat.josephus_two_pow_add`,
  `PaperLib.Nat.josephus_five_three`, `PaperLib.Nat.josephus_ten_three`,
  `PaperLib.Nat.josephus_forty_one_three`: closed forms for `k = 1` and `k = 2` together with
  concrete evaluations.

## References

- A. M. Odlyzko and H. S. Wilf, *Functional iteration and the Josephus problem*, Glasgow Math. J.
  **33** (1991), 235–240, `doi:10.1017/s0017089500008272`.
- L. Halbeisen and N. Hungerbühler, *The Josephus problem*, J. Théor. Nombres Bordeaux **9** (1997),
  303–318, `doi:10.5802/jtnb.204`.
- R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison–Wesley,
  1994.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and Josephus Problem algorithm*,
  arXiv:2404.06112 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.List

open _root_.List

section Elimination

variable {α : Type*}

/-- Perform one circular elimination round with step size `k` on a list `l`: rotate `l` left by
`k - 1` positions so the `k`-th counted element moves to the head, then drop that head so the
remaining circle begins at the element immediately following the eliminated position. -/
@[expose] def josephusRound (k : ℕ) (l : List α) : List α :=
  (l.rotate (k - 1)).tail

/-- Definitional equation for `PaperLib.List.josephusRound` in terms of `List.rotate` and
`List.tail`. -/
theorem josephusRound_def (k : ℕ) (l : List α) :
    josephusRound k l = (l.rotate (k - 1)).tail :=
  rfl

/-- One circular elimination round reduces the length of `l` by `1` (with `0 - 1 = 0`). -/
@[simp, grind =]
theorem length_josephusRound (k : ℕ) (l : List α) :
    (josephusRound k l).length = l.length - 1 := by
  rw [josephusRound_def, length_tail, length_rotate]

/-- Performing one circular elimination round on a list of length at least `2` yields a non-empty
list. -/
theorem josephusRound_ne_nil {k : ℕ} {l : List α} (hl : 2 ≤ l.length) :
    josephusRound k l ≠ [] := by
  intro h
  have hlen := congrArg length h
  rw [length_josephusRound, length_nil] at hlen
  omega

/-- Circular elimination on the empty list returns the empty list. -/
@[simp, grind =]
theorem josephusRound_nil (k : ℕ) : josephusRound k ([] : List α) = [] := by
  simp [josephusRound_def]

/-- Circular elimination on a singleton list removes its sole element. -/
@[simp, grind =]
theorem josephusRound_singleton (k : ℕ) (a : α) : josephusRound k [a] = [] := by
  simp [josephusRound_def]

/-- One circular elimination round commutes with `List.map`. -/
@[simp, grind =]
theorem josephusRound_map {β : Type*} (f : α → β) (k : ℕ) (l : List α) :
    josephusRound k (l.map f) = (josephusRound k l).map f := by
  rw [josephusRound_def, josephusRound_def, ← map_rotate, map_tail]

/-- Iterating `PaperLib.List.josephusRound k` any number of rounds `r` commutes with
`List.map`. -/
@[simp, grind =]
theorem josephusRound_iterate_map {β : Type*} (f : α → β) (k r : ℕ) (l : List α) :
    (josephusRound k)^[r] (l.map f) = ((josephusRound k)^[r] l).map f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, josephusRound_map, Function.iterate_succ_apply']

/-- Every element remaining after a circular elimination round belonged to the original list. -/
theorem mem_josephusRound {k : ℕ} {l : List α} {a : α} (ha : a ∈ josephusRound k l) : a ∈ l := by
  rw [josephusRound_def] at ha
  exact mem_rotate.mp (mem_of_mem_tail ha)

/-- Iterated circular elimination on a non-empty list `l` with step size `k`: if `l` has length
`1`, its head survives; otherwise one elimination round is performed and elimination continues on
the remaining circle. -/
@[expose] def josephusElim (k : ℕ) (l : List α) (hl : l ≠ []) : α :=
  if hlen : l.length = 1 then
    l.head hl
  else
    have htwo : 2 ≤ l.length := by
      have hpos : 0 < l.length := length_pos_iff.mpr hl
      omega
    josephusElim k (josephusRound k l) (josephusRound_ne_nil htwo)
termination_by l.length
decreasing_by
  rw [length_josephusRound]
  omega

/-- On a list of length `1`, circular elimination returns its head. -/
theorem josephusElim_of_length_eq_one {k : ℕ} {l : List α} (hl : l ≠ []) (hlen : l.length = 1) :
    josephusElim k l hl = l.head hl := by
  rw [josephusElim]
  simp only [hlen, ↓reduceDIte]

/-- On a singleton list `[a]`, circular elimination returns `a`. -/
@[simp, grind =]
theorem josephusElim_singleton (k : ℕ) (a : α) (hl : [a] ≠ [] := _root_.List.cons_ne_nil a []) :
    josephusElim k [a] hl = a := by
  rw [josephusElim_of_length_eq_one hl rfl, head_cons]

/-- On a list of length at least `2`, circular elimination performs one
`PaperLib.List.josephusRound` step and recurses on the remaining list. -/
theorem josephusElim_of_two_le_length {k : ℕ} {l : List α} (hl : l ≠ []) (hlen : 2 ≤ l.length) :
    josephusElim k l hl = josephusElim k (josephusRound k l) (josephusRound_ne_nil hlen) := by
  have hne : l.length ≠ 1 := by omega
  rw [josephusElim]
  simp only [hne, ↓reduceDIte]

/-- Circular elimination is equivariant with respect to `List.map`. -/
@[simp, grind =]
theorem josephusElim_map {β : Type*} (f : α → β) (k : ℕ) (l : List α) (hl : l ≠ [])
    (hlf : l.map f ≠ [] := mt _root_.List.map_eq_nil_iff.mp hl) :
    josephusElim k (l.map f) hlf = f (josephusElim k l hl) := by
  if hlen : l.length = 1 then
    have hlenf : (l.map f).length = 1 := by rw [length_map, hlen]
    rw [josephusElim_of_length_eq_one hlf hlenf, josephusElim_of_length_eq_one hl hlen, head_map]
  else
    have htwo : 2 ≤ l.length := by
      have hpos : 0 < l.length := length_pos_iff.mpr hl
      omega
    have htwof : 2 ≤ (l.map f).length := by rw [length_map]; exact htwo
    rw [josephusElim_of_two_le_length hlf htwof, josephusElim_of_two_le_length hl htwo]
    simp only [josephusRound_map]
    exact josephusElim_map f k (josephusRound k l) (josephusRound_ne_nil htwo) _
termination_by l.length
decreasing_by
  rw [length_josephusRound]
  omega

/-- The survivor of circular elimination belongs to the initial list. -/
theorem josephusElim_mem (k : ℕ) (l : List α) (hl : l ≠ []) : josephusElim k l hl ∈ l := by
  if hlen : l.length = 1 then
    rw [josephusElim_of_length_eq_one hl hlen]
    exact head_mem hl
  else
    have htwo : 2 ≤ l.length := by
      have hpos : 0 < l.length := length_pos_iff.mpr hl
      omega
    rw [josephusElim_of_two_le_length hl htwo]
    exact mem_josephusRound (josephusElim_mem k (josephusRound k l) (josephusRound_ne_nil htwo))
termination_by l.length
decreasing_by
  rw [length_josephusRound]
  omega

/-- Total `Option`-valued circular elimination on a list `l`, returning `none` on `[]` and
`some (PaperLib.List.josephusElim k l hl)` when `l` is non-empty. -/
@[expose] def josephusElim? (k : ℕ) (l : List α) : Option α :=
  if hl : l = [] then none else some (josephusElim k l hl)

/-- Definitional equation for `PaperLib.List.josephusElim?`. -/
theorem josephusElim?_def (k : ℕ) (l : List α) :
    josephusElim? k l = if hl : l = [] then none else some (josephusElim k l hl) :=
  rfl

/-- `Option`-valued circular elimination on the empty list returns `none`. -/
@[simp, grind =]
theorem josephusElim?_nil (k : ℕ) : josephusElim? k ([] : List α) = none :=
  rfl

/-- On a non-empty list, `PaperLib.List.josephusElim?` returns `some` of
`PaperLib.List.josephusElim`. -/
@[simp, grind =]
theorem josephusElim?_of_ne_nil {k : ℕ} {l : List α} (hl : l ≠ []) :
    josephusElim? k l = some (josephusElim k l hl) := by
  simp [josephusElim?_def, hl]

/-- On a singleton list `[a]`, `PaperLib.List.josephusElim?` returns `some a`. -/
@[grind =]
theorem josephusElim?_singleton (k : ℕ) (a : α) : josephusElim? k [a] = some a := by
  rw [josephusElim?_of_ne_nil (cons_ne_nil a []), josephusElim_singleton]

/-- `Option`-valued circular elimination commutes with `List.map` and `Option.map`. -/
@[simp, grind =]
theorem josephusElim?_map {β : Type*} (f : α → β) (k : ℕ) (l : List α) :
    josephusElim? k (l.map f) = (josephusElim? k l).map f := by
  rcases eq_or_ne l [] with rfl | hl
  · simp
  · rw [josephusElim?_of_ne_nil (mt map_eq_nil_iff.mp hl), josephusElim?_of_ne_nil hl,
      Option.map_some, josephusElim_map]

end Elimination

/-- One circular elimination round with positive step size `k` on `List.range (n + 1)` leaves the
elements `(j + k) % (n + 1)` for `j ∈ List.range n` in circular order. -/
theorem josephusRound_range_succ {k : ℕ} (n : ℕ) (hk : 1 ≤ k) :
    josephusRound k (_root_.List.range (n + 1)) =
      (_root_.List.range n).map (fun j ↦ (j + k) % (n + 1)) := by
  apply ext_getElem
  · rw [length_josephusRound, length_range, length_map, length_range, _root_.Nat.add_sub_cancel]
  · intro j h₁ h₂
    rw [length_map, length_range] at h₂
    simp only [josephusRound_def, getElem_tail, getElem_rotate, length_range, getElem_range,
      getElem_map]
    have hjk : j + 1 + (k - 1) = j + k := by omega
    rw [hjk]

end PaperLib.List

namespace PaperLib.Nat

open _root_.Nat

/-- The 0-indexed Josephus survivor on `[0, 1, ..., n - 1]` with step size `k`.
The modular recurrence uses `Nat.fold` (which is tail-recursive at runtime), performs
`n` updates, and constructs no circle list. For `k = 0`, the
effective step is `1`, as for the original rotation by `k - 1` in natural arithmetic.
The value at `n = 0` is `0`. -/
@[expose] def josephusZero (n k : ℕ) : ℕ :=
  _root_.Nat.fold n (fun m _ r ↦ (r + (k - 1 + 1)) % (m + 1)) 0

private theorem josephusZero_succ_total (n k : ℕ) :
    josephusZero (n + 1) k = (josephusZero n k + (k - 1 + 1)) % (n + 1) := by
  simp only [josephusZero, _root_.Nat.fold_succ]

/-- The 1-indexed Josephus survivor on `[1, 2, ..., n]`, obtained by shifting the 0-indexed
survivor for a nonempty circle. The value at `n = 0` is `0`. -/
@[expose] def josephus (n k : ℕ) : ℕ :=
  if n = 0 then 0 else josephusZero n k + 1

/-- The modular-recurrence implementation of `PaperLib.Nat.josephusZero` agrees with
iterated circular elimination on the list of indices. -/
theorem josephusZero_def (n k : ℕ) :
    josephusZero n k =
      if hn : n = 0 then 0
      else PaperLib.List.josephusElim k (_root_.List.range n)
        (_root_.List.range_ne_nil.mpr hn) := by
  induction n with
  | zero => simp [josephusZero]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hne
    · simp [josephusZero, _root_.Nat.mod_one]
    · have hne_succ : n + 1 ≠ 0 := _root_.Nat.succ_ne_zero n
      have htwo : 2 ≤ (_root_.List.range (n + 1)).length := by
        rw [_root_.List.length_range]
        omega
      rw [josephusZero_succ_total, ih]
      simp only [hne, hne_succ, ↓reduceDIte]
      rw [PaperLib.List.josephusElim_of_two_le_length
        (_root_.List.range_ne_nil.mpr hne_succ) htwo]
      have hround :
          PaperLib.List.josephusRound k (_root_.List.range (n + 1)) =
            (_root_.List.range n).map (fun j ↦ (j + (k - 1 + 1)) % (n + 1)) := by
        calc
          _ = PaperLib.List.josephusRound (k - 1 + 1) (_root_.List.range (n + 1)) := by
            simp only [PaperLib.List.josephusRound_def, _root_.Nat.add_sub_cancel]
          _ = _ := PaperLib.List.josephusRound_range_succ n (by omega)
      simp only [hround]
      rw [PaperLib.List.josephusElim_map (fun j ↦ (j + (k - 1 + 1)) % (n + 1)) k
        (_root_.List.range n) (_root_.List.range_ne_nil.mpr hne) _]

private theorem ico_one_succ_eq_map_range (n : ℕ) :
    _root_.List.Ico 1 (n + 1) = (_root_.List.range n).map (· + 1) := by
  apply _root_.List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [_root_.List.Ico, _root_.Nat.add_comm]

/-- The numeric implementation of `PaperLib.Nat.josephus` agrees with circular elimination on
the list of one-indexed positions. -/
theorem josephus_def (n k : ℕ) :
    josephus n k =
      if hn : n = 0 then 0
      else PaperLib.List.josephusElim k (_root_.List.Ico 1 (n + 1))
        (by rw [ne_eq, _root_.List.Ico.eq_empty_iff]; omega) := by
  rcases eq_or_ne n 0 with rfl | hne
  · rfl
  · rw [josephus, josephusZero_def]
    simp only [hne, ↓reduceIte, ↓reduceDIte, ico_one_succ_eq_map_range]
    symm
    exact PaperLib.List.josephusElim_map (· + 1) k (_root_.List.range n)
      (_root_.List.range_ne_nil.mpr hne) _

/-- At `n = 0`, `PaperLib.Nat.josephusZero 0 k` evaluates to `0`. -/
@[simp, grind =]
theorem josephusZero_zero (k : ℕ) : josephusZero 0 k = 0 := by
  simp only [josephusZero, _root_.Nat.fold_zero]

/-- At `n = 0`, `PaperLib.Nat.josephus 0 k` evaluates to `0`. -/
@[simp, grind =]
theorem josephus_zero (k : ℕ) : josephus 0 k = 0 :=
  rfl

/-- For a circle of `1` element `[0]`, the 0-indexed survivor is `0` for every step size `k`. -/
@[simp, grind =]
theorem josephusZero_one (k : ℕ) : josephusZero 1 k = 0 := by
  simp [josephusZero_def]

/-- For a circle of `1` person `[1]`, the 1-indexed survivor is `1` for every step size `k`. -/
@[simp, grind =]
theorem josephus_one (k : ℕ) : josephus 1 k = 1 := by
  simp [josephus_def]

/-- For `1 ≤ n`, the 1-indexed Josephus survivor equals the 0-indexed survivor plus `1`. -/
theorem josephus_eq_josephusZero_add_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    josephus n k = josephusZero n k + 1 := by
  have hne : n ≠ 0 := by omega
  rw [josephus_def, josephusZero_def]
  simp only [hne, ↓reduceDIte, ico_one_succ_eq_map_range]
  exact PaperLib.List.josephusElim_map (· + 1) k (_root_.List.range n)
    (_root_.List.range_ne_nil.mpr hne) _

/-- For every `n` and `k`, `PaperLib.Nat.josephusZero n k = PaperLib.Nat.josephus n k - 1`. -/
theorem josephusZero_eq_josephus_sub_one (n k : ℕ) :
    josephusZero n k = josephus n k - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [josephus_eq_josephusZero_add_one (_root_.Nat.pos_of_ne_zero hn) k,
      _root_.Nat.add_sub_cancel]

/-- For `0 < n`, the 0-indexed Josephus survivor lies strictly below `n`. -/
theorem josephusZero_lt {n : ℕ} (hn : 0 < n) (k : ℕ) : josephusZero n k < n := by
  have hne : n ≠ 0 := _root_.Nat.ne_of_gt hn
  rw [josephusZero_def]
  simp only [hne, ↓reduceDIte, ← _root_.List.mem_range]
  exact PaperLib.List.josephusElim_mem k (_root_.List.range n) (_root_.List.range_ne_nil.mpr hne)

/-- For `1 ≤ n`, the 1-indexed Josephus survivor is at least `1`. -/
theorem one_le_josephus {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ josephus n k := by
  rw [josephus_eq_josephusZero_add_one hn k]
  omega

/-- For every `n` and `k`, the 1-indexed Josephus survivor is at most `n`. -/
theorem josephus_le (n k : ℕ) : josephus n k ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < n := _root_.Nat.pos_of_ne_zero hn
    have hlt := josephusZero_lt hpos k
    rw [josephus_eq_josephusZero_add_one hpos k]
    omega

end PaperLib.Nat

namespace PaperLib.List

open _root_.List

/-- Universal indexing for circular Josephus elimination: on any non-empty list `l`, the survivor
`PaperLib.List.josephusElim k l hl` is the entry of `l` at the 0-indexed survivor position
`PaperLib.Nat.josephusZero l.length k`. -/
theorem josephusElim_eq_getElem_josephusZero {α : Type*} (k : ℕ) (l : List α) (hl : l ≠ []) :
    josephusElim k l hl =
      l[PaperLib.Nat.josephusZero l.length k]'(PaperLib.Nat.josephusZero_lt
        (_root_.List.length_pos_iff.mpr hl) k) := by
  have hlen_pos : 0 < l.length := _root_.List.length_pos_iff.mpr hl
  have hlen_ne : l.length ≠ 0 := _root_.Nat.ne_of_gt hlen_pos
  let g : ℕ → α := fun i ↦ if hi : i < l.length then l[i] else l.head hl
  have hmap : (_root_.List.range l.length).map g = l := by
    apply _root_.List.ext_getElem
    · rw [_root_.List.length_map, _root_.List.length_range]
    · intro i _ h₂
      simp only [_root_.List.getElem_map, _root_.List.getElem_range, g, h₂, ↓reduceDIte]
  have helim_eq : ∀ (m : List α), m = l → ∀ (hmn : m ≠ []),
      josephusElim k m hmn = josephusElim k l hl := by
    rintro _ rfl _
    rfl
  rw [← helim_eq _ hmap (mt _root_.List.map_eq_nil_iff.mp (_root_.List.range_ne_nil.mpr hlen_ne)),
    josephusElim_map g k (_root_.List.range l.length) (_root_.List.range_ne_nil.mpr hlen_ne) _]
  have hj_lt : PaperLib.Nat.josephusZero l.length k < l.length :=
    PaperLib.Nat.josephusZero_lt hlen_pos k
  have hj_eq : josephusElim k (_root_.List.range l.length)
      (_root_.List.range_ne_nil.mpr hlen_ne) =
      PaperLib.Nat.josephusZero l.length k := by
    simp [PaperLib.Nat.josephusZero_def, hlen_ne]
  simp only [hj_eq, g, hj_lt, ↓reduceDIte]

end PaperLib.List

namespace PaperLib.Nat

open _root_.Nat

/-- Modular one-step recurrence for the 0-indexed Josephus survivor: for `1 ≤ n` and `1 ≤ k`,
`PaperLib.Nat.josephusZero (n + 1) k = (PaperLib.Nat.josephusZero n k + k) % (n + 1)`. -/
theorem josephusZero_succ {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    josephusZero (n + 1) k = (josephusZero n k + k) % (n + 1) := by
  have hne_succ : n + 1 ≠ 0 := _root_.Nat.succ_ne_zero n
  have hne : n ≠ 0 := by omega
  have htwo : 2 ≤ (_root_.List.range (n + 1)).length := by
    rw [_root_.List.length_range]
    omega
  rw [josephusZero_def]
  simp only [hne_succ, ↓reduceDIte]
  rw [PaperLib.List.josephusElim_of_two_le_length (_root_.List.range_ne_nil.mpr hne_succ) htwo]
  simp only [PaperLib.List.josephusRound_range_succ n hk]
  rw [PaperLib.List.josephusElim_map (fun j ↦ (j + k) % (n + 1)) k (_root_.List.range n)
      (_root_.List.range_ne_nil.mpr hne) _,
    josephusZero_def]
  simp only [hne, ↓reduceDIte]

/-- Modular one-step recurrence for the 1-indexed Josephus survivor: for `1 ≤ n` and `1 ≤ k`,
`PaperLib.Nat.josephus (n + 1) k = (PaperLib.Nat.josephus n k + k - 1) % (n + 1) + 1`. -/
theorem josephus_succ {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    josephus (n + 1) k = (josephus n k + k - 1) % (n + 1) + 1 := by
  rw [josephus_eq_josephusZero_add_one (by omega) k, josephusZero_succ hn hk,
    josephus_eq_josephusZero_add_one hn k]
  have hsum : josephusZero n k + 1 + k - 1 = josephusZero n k + k := by omega
  rw [hsum]

/-- With step size `k = 1`, elements are eliminated in increasing order so the 0-indexed survivor
is `n - 1`. -/
@[simp, grind =]
theorem josephusZero_step_one (n : ℕ) : josephusZero n 1 = n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm_pos : 1 ≤ m := _root_.Nat.pos_of_ne_zero hm
      rw [josephusZero_succ hm_pos (le_refl 1), ih, _root_.Nat.sub_add_cancel hm_pos,
        _root_.Nat.mod_eq_of_lt (_root_.Nat.lt_succ_self m), _root_.Nat.add_sub_cancel]

/-- With step size `k = 1`, people are eliminated in order `1, 2, ..., n - 1` so person `n`
survives. -/
@[simp, grind =]
theorem josephus_step_one (n : ℕ) : josephus n 1 = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 1 ≤ n := _root_.Nat.pos_of_ne_zero hn
    rw [josephus_eq_josephusZero_add_one hpos 1, josephusZero_step_one,
      _root_.Nat.sub_add_cancel hpos]

/-- Even-circle doubling identity for the 0-indexed `k = 2` Josephus survivor:
`PaperLib.Nat.josephusZero (2 * n) 2 = 2 * PaperLib.Nat.josephusZero n 2`. -/
theorem josephusZero_mul_two (n : ℕ) :
    josephusZero (2 * n) 2 = 2 * josephusZero n 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rw [_root_.Nat.mul_one, josephusZero_succ (le_refl 1) (by decide), josephusZero_one]
    · have hm_pos : 1 ≤ m := _root_.Nat.pos_of_ne_zero hm
      have hlt : josephusZero m 2 < m := josephusZero_lt hm_pos 2
      have hodd : josephusZero (2 * m + 1) 2 = 2 * josephusZero m 2 + 2 := by
        rw [josephusZero_succ (by omega) (by decide), ih, _root_.Nat.mod_eq_of_lt (by omega)]
      have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hstep, josephusZero_succ (by omega) (by decide), hodd]
      have htwo_mul : 2 * josephusZero m 2 + 2 + 2 = 2 * (josephusZero m 2 + 2) := by omega
      have hmod_mul : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [htwo_mul, hmod_mul, _root_.Nat.mul_mod_mul_left, josephusZero_succ hm_pos (by decide)]

/-- Odd-circle doubling identity for the 0-indexed `k = 2` Josephus survivor: for `1 ≤ n`,
`PaperLib.Nat.josephusZero (2 * n + 1) 2 = 2 * PaperLib.Nat.josephusZero n 2 + 2`. -/
theorem josephusZero_mul_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    josephusZero (2 * n + 1) 2 = 2 * josephusZero n 2 + 2 := by
  have hlt : josephusZero n 2 < n := josephusZero_lt hn 2
  rw [josephusZero_succ (by omega) (by decide), josephusZero_mul_two,
    _root_.Nat.mod_eq_of_lt (by omega)]

/-- Even-circle doubling identity for the 1-indexed `k = 2` Josephus survivor: for `1 ≤ n`,
`PaperLib.Nat.josephus (2 * n) 2 = 2 * PaperLib.Nat.josephus n 2 - 1`. -/
theorem josephus_mul_two {n : ℕ} (hn : 1 ≤ n) :
    josephus (2 * n) 2 = 2 * josephus n 2 - 1 := by
  rw [josephus_eq_josephusZero_add_one (by omega) 2, josephus_eq_josephusZero_add_one hn 2,
    josephusZero_mul_two]
  omega

/-- Odd-circle doubling identity for the 1-indexed `k = 2` Josephus survivor: for `1 ≤ n`,
`PaperLib.Nat.josephus (2 * n + 1) 2 = 2 * PaperLib.Nat.josephus n 2 + 1`. -/
theorem josephus_mul_two_add_one {n : ℕ} (hn : 1 ≤ n) :
    josephus (2 * n + 1) 2 = 2 * josephus n 2 + 1 := by
  rw [josephus_eq_josephusZero_add_one (by omega) 2, josephus_eq_josephusZero_add_one hn 2,
    josephusZero_mul_two_add_one hn]
  omega

/-- Closed form for the 0-indexed `k = 2` Josephus survivor: writing `n = 2 ^ m + l` with
`l < 2 ^ m`, the survivor is `2 * l`. -/
theorem josephusZero_two_pow_add {m l : ℕ} (hl : l < 2 ^ m) :
    josephusZero (2 ^ m + l) 2 = 2 * l := by
  induction m generalizing l with
  | zero =>
    have hl0 : l = 0 := by omega
    subst hl0
    simp
  | succ m ih =>
    have hpow_pos : 0 < 2 ^ m := _root_.Nat.two_pow_pos m
    have hdiv : l / 2 < 2 ^ m := by
      rw [_root_.Nat.pow_succ] at hl
      omega
    rcases _root_.Nat.mod_two_eq_zero_or_one l with hmod | hmod
    · have heq : 2 ^ (m + 1) + l = 2 * (2 ^ m + l / 2) := by
        rw [_root_.Nat.pow_succ]
        omega
      rw [heq, josephusZero_mul_two, ih hdiv]
      omega
    · have heq : 2 ^ (m + 1) + l = 2 * (2 ^ m + l / 2) + 1 := by
        rw [_root_.Nat.pow_succ]
        omega
      rw [heq, josephusZero_mul_two_add_one (by omega), ih hdiv]
      omega

/-- When the circle size is a power of two `2 ^ m` and `k = 2`, the 0-indexed survivor is `0`. -/
@[simp, grind =]
theorem josephusZero_two_pow (m : ℕ) : josephusZero (2 ^ m) 2 = 0 := by
  simpa using josephusZero_two_pow_add (_root_.Nat.two_pow_pos m)

/-- Knuth's binary cyclic-shift closed form for the 1-indexed `k = 2` Josephus survivor: writing
`n = 2 ^ m + l` with `l < 2 ^ m`, the survivor is `2 * l + 1`. -/
theorem josephus_two_pow_add {m l : ℕ} (hl : l < 2 ^ m) :
    josephus (2 ^ m + l) 2 = 2 * l + 1 := by
  have hpos : 1 ≤ 2 ^ m + l := by
    have := _root_.Nat.two_pow_pos m
    omega
  rw [josephus_eq_josephusZero_add_one hpos 2, josephusZero_two_pow_add hl]

/-- When the circle size is a power of two `2 ^ m` and `k = 2`, the initial starter `1` survives. -/
@[simp, grind =]
theorem josephus_two_pow (m : ℕ) : josephus (2 ^ m) 2 = 1 := by
  simpa using josephus_two_pow_add (_root_.Nat.two_pow_pos m)

private theorem josephus_succ_succ (n k : ℕ) :
    josephus (n + 2) (k + 1) = (josephus (n + 1) (k + 1) + k) % (n + 2) + 1 := by
  simpa using josephus_succ (_root_.Nat.succ_pos n) (_root_.Nat.succ_pos k)

/-- Concrete benchmark: for `n = 5` people with step size `k = 3`, person `4` survives. -/
theorem josephus_five_three : josephus 5 3 = 4 := by
  simp only [josephus_succ_succ, _root_.Nat.zero_add, josephus_one]

/-- Concrete benchmark: for `n = 10` people with step size `k = 3`, person `4` survives. -/
theorem josephus_ten_three : josephus 10 3 = 4 := by
  simp only [josephus_succ_succ, _root_.Nat.zero_add, josephus_one]

/-- Historical Josephus benchmark: for `n = 41` people with step size `k = 3`, person `31`
survives. -/
theorem josephus_forty_one_three : josephus 41 3 = 31 := by
  simp only [josephus_succ_succ, _root_.Nat.zero_add, josephus_one]

end PaperLib.Nat
