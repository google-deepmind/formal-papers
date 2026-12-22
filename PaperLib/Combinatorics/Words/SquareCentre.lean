module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.OverlapSuffix
public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.UniformMorphism

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.FinCases

/-!
# Centres of Squares, Unbordered Square Frames, and Thue–Morse Square Counts

This module develops the combinatorics of square occurrences indexed by their central split
positions in finite words `List α`, unbordered (bifix-free) minimal square frames, and the exact
classification and count of square centres and unbordered squares in Thue–Morse words:

1. **Squares at a position and centres of squares**: `List.IsSquareAt`, `List.IsSquareCentre`,
   `List.squareCentres`, and `List.squareCentreCount`, together with slice/take-drop and indexed
   characterizations, decidability over `[DecidableEq α]`, invariance under word reversal,
   injective letterwise maps, and bitwise complementation, exact unary counts for
   `List.replicate n a`, prefix/suffix concatenation monotonicity, and the telescoping
   consecutive-centre inequality `List.two_mul_squareCentreCount_le_add_consec`.
2. **Unbordered (bifix-free) square frames**: at every square centre `p` of `w`, minimal-length
   squares at `p` coincide with unbordered (`List.IsBifixFree`) squares at `p`, yielding
   existence, uniqueness (`List.existsUnique_isBifixFree_isSquareAt`), and exact equidistribution
   `List.card_unborderedSquareFrames_eq_squareCentreCount` with `List.squareCentreCount w`.
3. **Thue–Morse square centres and short unbordered squares**:
   - for any `v : List Bool`, every even interior position `2 * j` (`1 ≤ j < v.length`) is a
     square centre in `TauCeti.thueMorseMorphism.expandWord v` witnessed by a word of length `1` or
     `2`, while no odd-length square occurs at an odd position;
   - when `IsOverlapFree v`, every square centre in `TauCeti.thueMorseMorphism.expandWord v` is
     even and `List.squareCentreCount (TauCeti.thueMorseMorphism.expandWord v) = v.length - 1`;
   - any even-length slice `List.infSlice TauCeti.thueMorse (2 * i) n` starting at an even index
     has only even square centres and `List.squareCentreCount w = n / 2 - 1`;
   - every odd-length square factor `u ++ u` of `TauCeti.thueMorse` has `u.length = 1 ∨
     u.length = 3` (sharp at `u = [false, true, false]` at index `15`), while every unbordered
     (`List.IsBifixFree`) square factor `u ++ u` of `TauCeti.thueMorse` satisfies
     `u ∈ {[false], [true], [false, true], [true, false]}`.

## Main declarations

- `List.IsSquareAt`, `List.IsSquareCentre`, `List.squareCentres`, `List.squareCentreCount`:
  square occurrences at a split position, sets of square centres, and centre counts.
- `List.isSquareAt_reverse_iff`, `List.squareCentreCount_reverse`,
  `List.squareCentreCount_map_of_injective`, `List.squareCentreCount_bitCompl`,
  `List.squareCentreCount_replicate`, `List.two_mul_squareCentreCount_le_add_consec`:
  symmetries, unary counts, concatenation shifts, and consecutive-centre telescoping bound.
- `List.isBifixFree_isSquareAt_iff_minimal`,
  `List.exists_isBifixFree_isSquareAt_of_isSquareCentre`,
  `List.existsUnique_isBifixFree_isSquareAt`, `List.unborderedSquareFrames`,
  `List.card_unborderedSquareFrames_eq_squareCentreCount`:
  existence, uniqueness, and counting of minimal unbordered square frames.
- `List.isSquareCentre_two_mul_expandWord_thueMorseMorphism`,
  `List.not_isSquareAt_odd_length_odd_pos_expandWord_thueMorseMorphism`,
  `List.squareCentres_expandWord_thueMorseMorphism_of_isOverlapFree`,
  `List.squareCentreCount_expandWord_thueMorseMorphism_of_isOverlapFree`,
  `List.isSquareCentre_infSlice_thueMorse_even`,
  `List.squareCentreCount_infSlice_thueMorse_even`,
  `List.eq_one_or_three_of_isSquare_odd_isFactorOfInf_thueMorse`,
  `List.isBifixFree_isSquare_isFactorOfInf_thueMorse_iff`:
  Thue–Morse square-centre counts and classification of odd-length and unbordered squares.

## References

* Tero Harju, *A Note on Squares in Binary Words*, arXiv:2108.04572 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace List

/-! ### Squares at a position, centres of squares, and finite centre counts -/

section SquareCentreBasic

variable {α : Type*}

private lemma getElem_idx_eq {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

/-- A nonempty word `u : List α` is a *square at position `p`* in `w : List α` if `w` splits as
`w = x ++ u ++ u ++ y` with `(x ++ u).length = p`. -/
def IsSquareAt (u : List α) (p : ℕ) (w : List α) : Prop :=
  u ≠ [] ∧ ∃ x y : List α, (x ++ u).length = p ∧ w = x ++ u ++ u ++ y

lemma isSquareAt_def (u : List α) (p : ℕ) (w : List α) :
    IsSquareAt u p w = (u ≠ [] ∧ ∃ x y : List α, (x ++ u).length = p ∧ w = x ++ u ++ u ++ y) := by
  rw [IsSquareAt]

@[simp, grind =] lemma isSquareAt_iff {u w : List α} {p : ℕ} :
    IsSquareAt u p w ↔ u ≠ [] ∧ ∃ x y : List α, (x ++ u).length = p ∧ w = x ++ u ++ u ++ y := by
  rw [isSquareAt_def]

/-- Any word witnessing a square at a position is nonempty. -/
lemma IsSquareAt.ne_nil {u w : List α} {p : ℕ} (h : IsSquareAt u p w) : u ≠ [] := h.1

/-- Any square at a position has strictly positive length. -/
lemma IsSquareAt.length_pos {u w : List α} {p : ℕ} (h : IsSquareAt u p w) : 0 < u.length :=
  length_pos_of_ne_nil h.1

/-- If `u` is a square at position `p` in `w`, then `u.length ≤ p`. -/
lemma IsSquareAt.length_le_pos {u w : List α} {p : ℕ} (h : IsSquareAt u p w) : u.length ≤ p := by
  rcases h with ⟨_, x, _, hlen, _⟩; simp only [length_append] at hlen; omega

/-- If `u` is a square at position `p` in `w`, then `p + u.length ≤ w.length`. -/
lemma IsSquareAt.pos_add_length_le {u w : List α} {p : ℕ} (h : IsSquareAt u p w) :
    p + u.length ≤ w.length := by
  rcases h with ⟨_, x, y, hlen, rfl⟩
  simp only [length_append] at hlen ⊢; omega

/-- If `u` is a square at position `p` in `w`, then `1 ≤ p`. -/
lemma IsSquareAt.one_le_pos {u w : List α} {p : ℕ} (h : IsSquareAt u p w) : 1 ≤ p :=
  h.length_pos.trans_le h.length_le_pos

/-- If `u` is a square at position `p` in `w`, then `p < w.length`. -/
lemma IsSquareAt.pos_lt_length {u w : List α} {p : ℕ} (h : IsSquareAt u p w) : p < w.length := by
  have := h.length_pos; have := h.pos_add_length_le; omega

/-- If `u` is a square at position `p` in `w`, then `p ≤ w.length`. -/
lemma IsSquareAt.pos_le_length {u w : List α} {p : ℕ} (h : IsSquareAt u p w) : p ≤ w.length :=
  h.pos_lt_length.le

/-- If `u` is a square at position `p` in `w`, then `u` is a suffix of `w.take p`. -/
lemma IsSquareAt.isSuffix_take {u w : List α} {p : ℕ} (h : IsSquareAt u p w) :
    u <:+ w.take p := by
  rcases h with ⟨_, x, y, hlen, rfl⟩
  have htake : (x ++ u ++ u ++ y).take p = x ++ u := by
    rw [append_assoc (x ++ u) u y, ← hlen, take_left]
  exact ⟨x, htake.symm⟩

/-- If `u` is a square at position `p` in `w`, then `u` is a prefix of `w.drop p`. -/
lemma IsSquareAt.isPrefix_drop {u w : List α} {p : ℕ} (h : IsSquareAt u p w) :
    u <+: w.drop p := by
  rcases h with ⟨_, x, y, hlen, rfl⟩
  have hdrop : (x ++ u ++ u ++ y).drop p = u ++ y := by
    rw [append_assoc (x ++ u) u y, ← hlen, drop_left]
  exact ⟨y, hdrop.symm⟩

/-- Suffix-of-take / prefix-of-drop characterization of `List.IsSquareAt`. -/
theorem isSquareAt_iff_isSuffix_take_isPrefix_drop {u w : List α} {p : ℕ} :
    IsSquareAt u p w ↔ u ≠ [] ∧ u <:+ w.take p ∧ u <+: w.drop p := by
  refine ⟨fun h ↦ ⟨h.ne_nil, h.isSuffix_take, h.isPrefix_drop⟩, ?_⟩
  rintro ⟨hu, ⟨x, hx⟩, ⟨y, hy⟩⟩
  refine ⟨hu, x, y, ?_, ?_⟩
  · have hdrop_pos : 0 < (w.drop p).length := by
      rw [← hy, length_append]; exact Nat.add_pos_left (length_pos_of_ne_nil hu) _
    rw [length_drop] at hdrop_pos
    have hp_le : p ≤ w.length := by omega
    rw [hx, length_take, min_eq_left hp_le]
  · calc w = w.take p ++ w.drop p := (take_append_drop p w).symm
      _ = (x ++ u) ++ (u ++ y) := by rw [hx, hy]
      _ = x ++ u ++ u ++ y := by simp only [append_assoc]

/-- Slice take-drop characterization of `List.IsSquareAt`. -/
theorem isSquareAt_iff_take_drop {u w : List α} {p : ℕ} :
    IsSquareAt u p w ↔
      u ≠ [] ∧ u.length ≤ p ∧ p + u.length ≤ w.length ∧
        (w.take p).drop (p - u.length) = u ∧ (w.drop p).take u.length = u := by
  constructor
  · intro h
    refine ⟨h.ne_nil, h.length_le_pos, h.pos_add_length_le, ?_, ?_⟩
    · rcases h.isSuffix_take with ⟨x, hx⟩
      have hlen_take : (w.take p).length = p := length_take_of_le h.pos_le_length
      have hx_len : x.length = p - u.length := by
        have := congrArg length hx
        rw [length_append, hlen_take] at this; omega
      rw [← hx, ← hx_len, drop_left]
    · rcases h.isPrefix_drop with ⟨y, hy⟩
      rw [← hy, take_left]
  · rintro ⟨hu, hle, hadd, hL, hR⟩
    exact isSquareAt_iff_isSuffix_take_isPrefix_drop.mpr
      ⟨hu, hL ▸ drop_suffix (p - u.length) (w.take p), hR ▸ take_prefix u.length (w.drop p)⟩

/-- Indexed element-matching characterization of `List.IsSquareAt`. -/
theorem isSquareAt_iff_forall_getElem {u w : List α} {p : ℕ} :
    IsSquareAt u p w ↔
      u ≠ [] ∧ u.length ≤ p ∧ p + u.length ≤ w.length ∧
        ∀ j (hj : j < u.length) (_ : p - u.length + j < w.length) (_ : p + j < w.length),
          w[p - u.length + j] = u[j] ∧ w[p + j] = u[j] := by
  rw [isSquareAt_iff_take_drop]
  constructor
  · rintro ⟨hu, hle, hadd, hL, hR⟩
    have htake_len : (w.take p).length = p := length_take_of_le (by omega)
    refine ⟨hu, hle, hadd, fun j hj h1 h2 ↦ ⟨?_, ?_⟩⟩
    · have hcongr := congrArg (fun l ↦ l[j]?) hL
      have hjL : j < ((w.take p).drop (p - u.length)).length := by
        rw [length_drop, htake_len]; omega
      rwa [getElem?_eq_getElem hjL, getElem?_eq_getElem hj, Option.some.injEq,
        getElem_drop, getElem_take] at hcongr
    · have hcongr := congrArg (fun l ↦ l[j]?) hR
      have hjR : j < ((w.drop p).take u.length).length := by rw [length_take, length_drop]; omega
      rwa [getElem?_eq_getElem hjR, getElem?_eq_getElem hj, Option.some.injEq,
        getElem_take, getElem_drop] at hcongr
  · rintro ⟨hu, hle, hadd, hall⟩
    have htake_len : (w.take p).length = p := length_take_of_le (by omega)
    refine ⟨hu, hle, hadd, ?_, ?_⟩
    · refine ext_getElem (by rw [length_drop, htake_len]; omega) fun j hj1 hj2 ↦ ?_
      rw [getElem_drop, getElem_take]
      exact (hall j hj2 (by omega) (by omega)).1
    · refine ext_getElem (by rw [length_take, length_drop]; omega) fun j hj1 hj2 ↦ ?_
      rw [getElem_take, getElem_drop]
      exact (hall j hj2 (by omega) (by omega)).2

/-- Decidability of `List.IsSquareAt` over an alphabet with decidable equality. -/
instance instDecidableIsSquareAt [DecidableEq α] (u : List α) (p : ℕ) (w : List α) :
    Decidable (IsSquareAt u p w) :=
  decidable_of_iff _ isSquareAt_iff_take_drop.symm

/-- Position `p : ℕ` is a *centre of a square* in `w : List α` if some nonempty word `u` is a
square at position `p` in `w`. -/
def IsSquareCentre (p : ℕ) (w : List α) : Prop :=
  ∃ u : List α, IsSquareAt u p w

lemma isSquareCentre_def (p : ℕ) (w : List α) :
    IsSquareCentre p w = ∃ u : List α, IsSquareAt u p w := by
  rw [IsSquareCentre]

@[simp, grind =] lemma isSquareCentre_iff {p : ℕ} {w : List α} :
    IsSquareCentre p w ↔ ∃ u : List α, IsSquareAt u p w := by
  rw [isSquareCentre_def]

/-- Every square centre in `w` is at least `1`. -/
lemma IsSquareCentre.one_le {p : ℕ} {w : List α} (h : IsSquareCentre p w) : 1 ≤ p :=
  let ⟨_, hu⟩ := h; hu.one_le_pos

/-- Every square centre in `w` is strictly less than `w.length`. -/
lemma IsSquareCentre.lt_length {p : ℕ} {w : List α} (h : IsSquareCentre p w) : p < w.length :=
  let ⟨_, hu⟩ := h; hu.pos_lt_length

/-- Bounded-length slice characterization of `List.IsSquareCentre`. -/
theorem isSquareCentre_iff_exists_len {p : ℕ} {w : List α} :
    IsSquareCentre p w ↔
      ∃ k ∈ Finset.Icc 1 (min p (w.length - p)),
        (w.take p).drop (p - k) = (w.drop p).take k := by
  constructor
  · rintro ⟨u, hu⟩
    have htd := isSquareAt_iff_take_drop.mp hu
    refine ⟨u.length, Finset.mem_Icc.mpr ⟨hu.length_pos, le_min htd.2.1 (by omega)⟩, ?_⟩
    exact htd.2.2.2.1.trans htd.2.2.2.2.symm
  · rintro ⟨k, hk, heq⟩
    rw [Finset.mem_Icc] at hk
    have hk_le_p : k ≤ p := le_trans hk.2 (min_le_left _ _)
    have hk_le_sub : k ≤ w.length - p := le_trans hk.2 (min_le_right _ _)
    have hp_add : p + k ≤ w.length := by omega
    let u := (w.drop p).take k
    have hu_len : u.length = k := by simp only [u, length_take, length_drop]; omega
    have hu_ne : u ≠ [] := ne_nil_of_length_pos (by omega)
    refine ⟨u, isSquareAt_iff_take_drop.mpr ⟨hu_ne, by omega, by omega, ?_, ?_⟩⟩
    · rw [hu_len]; exact heq
    · rw [hu_len]

/-- Bounded indexed-matching characterization of `List.IsSquareCentre`. -/
theorem isSquareCentre_iff_exists_offset {p : ℕ} {w : List α} :
    IsSquareCentre p w ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ∧ p + k ≤ w.length ∧
        ∀ j (_ : j < k) (_ : p - k + j < w.length) (_ : p + j < w.length),
          w[p - k + j] = w[p + j] := by
  rw [isSquareCentre_iff_exists_len]
  constructor
  · rintro ⟨k, hk, heq⟩
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hkp : k ≤ p := le_trans hk.2 (min_le_left _ _)
    have hksub : k ≤ w.length - p := le_trans hk.2 (min_le_right _ _)
    have htake_len : (w.take p).length = p := length_take_of_le (by omega)
    refine ⟨k, hk1, hkp, by omega, fun j hj h1 h2 ↦ ?_⟩
    have hjL : j < ((w.take p).drop (p - k)).length := by rw [length_drop, htake_len]; omega
    have hcongr := congrArg (fun l ↦ l[j]?) heq
    have hjR : j < ((w.drop p).take k).length := by rw [length_take, length_drop]; omega
    rwa [getElem?_eq_getElem hjL, getElem?_eq_getElem hjR, Option.some.injEq,
      getElem_drop, getElem_take, getElem_take, getElem_drop] at hcongr
  · rintro ⟨k, hk1, hkp, hpadd, hall⟩
    have htake_len : (w.take p).length = p := length_take_of_le (by omega)
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, le_min hkp (by omega)⟩, ?_⟩
    refine ext_getElem (by rw [length_drop, htake_len, length_take, length_drop]; omega)
      fun j hj1 hj2 ↦ ?_
    have hj : j < k := by rw [length_take, length_drop] at hj2; omega
    rw [getElem_drop, getElem_take, getElem_take, getElem_drop]
    exact hall j hj (by omega) (by omega)

/-- Decidability of `List.IsSquareCentre` over an alphabet with decidable equality. -/
instance instDecidableIsSquareCentre [DecidableEq α] (p : ℕ) (w : List α) :
    Decidable (IsSquareCentre p w) :=
  decidable_of_iff _ isSquareCentre_iff_exists_len.symm

/-- The finite set of all square centres of `w : List α`. -/
def squareCentres [DecidableEq α] (w : List α) : Finset ℕ :=
  (Finset.Ico 1 w.length).filter (fun p ↦ IsSquareCentre p w)

lemma squareCentres_def [DecidableEq α] (w : List α) :
    squareCentres w = (Finset.Ico 1 w.length).filter (fun p ↦ IsSquareCentre p w) := by
  rw [squareCentres]

@[simp, grind =] lemma mem_squareCentres [DecidableEq α] {w : List α} {p : ℕ} :
    p ∈ squareCentres w ↔ IsSquareCentre p w := by
  rw [squareCentres_def, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.one_le, h.lt_length⟩, h⟩⟩

/-- Every square centre of `w` lies in `Finset.Ico 1 w.length`. -/
lemma squareCentres_subset_Ico [DecidableEq α] (w : List α) :
    squareCentres w ⊆ Finset.Ico 1 w.length := by
  intro p hp; rw [mem_squareCentres] at hp; exact Finset.mem_Ico.mpr ⟨hp.one_le, hp.lt_length⟩

@[simp, grind =] lemma squareCentres_nil [DecidableEq α] :
    squareCentres ([] : List α) = ∅ := by
  ext p; simp [squareCentres_def]

@[simp, grind =] lemma squareCentres_singleton [DecidableEq α] (a : α) :
    squareCentres [a] = ∅ := by
  ext p; simp [squareCentres_def]

/-- For any letter `a`, the square `[a, a]` has unique square centre `1`. -/
lemma squareCentres_pair_self [DecidableEq α] (a : α) : squareCentres [a, a] = {1} := by
  ext p; rw [mem_squareCentres, Finset.mem_singleton]
  constructor
  · intro hp
    have := hp.one_le; have := hp.lt_length
    simp only [length_cons, length_nil] at *; omega
  · rintro rfl; exact ⟨[a], isSquareAt_iff.mpr ⟨cons_ne_nil a [], [], [], rfl, rfl⟩⟩

/-- Distinct letters `[a, b]` (`a ≠ b`) have no square centres. -/
lemma squareCentres_pair_ne [DecidableEq α] {a b : α} (hab : a ≠ b) :
    squareCentres [a, b] = ∅ := by
  ext p; simp only [mem_squareCentres, Finset.notMem_empty, iff_false]
  intro hp
  obtain ⟨k, hk1, hkp, hpadd, hall⟩ := isSquareCentre_iff_exists_offset.mp hp
  simp only [length_cons, length_nil] at hpadd
  have hp1 : p = 1 := by omega
  have hkeq : k = 1 := by omega
  subst hp1; subst hkeq
  have h0 := hall 0 zero_lt_one (by simp) (by simp)
  simp only [Nat.sub_self, Nat.add_zero, getElem_cons_zero, getElem_cons_succ] at h0
  exact hab h0

/-- The number `M(w)` of square centres in a finite word `w : List α`. -/
def squareCentreCount [DecidableEq α] (w : List α) : ℕ := (squareCentres w).card

lemma squareCentreCount_def [DecidableEq α] (w : List α) :
    squareCentreCount w = (squareCentres w).card := by
  rw [squareCentreCount]

@[simp, grind =] lemma squareCentreCount_nil [DecidableEq α] :
    squareCentreCount ([] : List α) = 0 := by
  rw [squareCentreCount_def, squareCentres_nil, Finset.card_empty]

@[simp, grind =] lemma squareCentreCount_singleton [DecidableEq α] (a : α) :
    squareCentreCount [a] = 0 := by
  rw [squareCentreCount_def, squareCentres_singleton, Finset.card_empty]

/-- Every word `w` has at most `w.length - 1` square centres. -/
lemma squareCentreCount_le_length_sub_one [DecidableEq α] (w : List α) :
    squareCentreCount w ≤ w.length - 1 := by
  rw [squareCentreCount_def]
  calc (squareCentres w).card ≤ (Finset.Ico 1 w.length).card :=
        Finset.card_le_card (squareCentres_subset_Ico w)
    _ = w.length - 1 := Nat.card_Ico 1 w.length

/-- Computable `Finset.filter` formula for `squareCentres w`. -/
theorem squareCentres_eq_filter_exists_len [DecidableEq α] (w : List α) :
    squareCentres w = (Finset.Ico 1 w.length).filter fun p ↦
      ∃ k ∈ Finset.Icc (1 : ℕ) (min p (w.length - p)),
        (w.take p).drop (p - k) = (w.drop p).take k := by
  ext p
  rw [squareCentres_def, Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ ↦ isSquareCentre_iff_exists_len

/-- Computable cardinality formula for `squareCentreCount w`. -/
theorem squareCentreCount_eq_card_filter_exists_len [DecidableEq α] (w : List α) :
    squareCentreCount w = ((Finset.Ico 1 w.length).filter fun p ↦
      ∃ k ∈ Finset.Icc (1 : ℕ) (min p (w.length - p)),
        (w.take p).drop (p - k) = (w.drop p).take k).card := by
  rw [squareCentreCount_def, squareCentres_eq_filter_exists_len]

end SquareCentreBasic

/-! ### Reversal, map, unary counts, concatenation shifts, and telescoping bound -/

section SquareCentreProperties

variable {α : Type*}

private lemma isSquareAt_reverse {u w : List α} {p : ℕ} (h : IsSquareAt u p w) :
    IsSquareAt u.reverse (w.length - p) w.reverse := by
  rcases h with ⟨hu, x, y, hlen, rfl⟩
  refine ⟨reverse_ne_nil_iff.mpr hu, y.reverse, x.reverse, ?_, ?_⟩
  · simp only [length_append, length_reverse] at hlen ⊢; omega
  · simp only [reverse_append, append_assoc]

/-- Reversal invariance for squares at a position: `u.reverse` is a square at `w.length - p` in
`w.reverse` if and only if `u` is a square at `p` in `w`. -/
theorem isSquareAt_reverse_iff {u w : List α} {p : ℕ} :
    IsSquareAt u.reverse (w.length - p) w.reverse ↔ IsSquareAt u p w := by
  refine ⟨fun h ↦ ?_, isSquareAt_reverse⟩
  have h1 : 1 ≤ w.length - p := h.one_le_pos
  have hp : p ≤ w.length := by omega
  have hrev := isSquareAt_reverse h
  simpa only [reverse_reverse, length_reverse, Nat.sub_sub_self hp] using hrev

/-- Reversal invariance at the complementary position `w.length - p`. -/
theorem isSquareCentre_sub_reverse_iff {p : ℕ} {w : List α} :
    IsSquareCentre (w.length - p) w.reverse ↔ IsSquareCentre p w := by
  constructor
  · rintro ⟨v, hv⟩
    rw [← reverse_reverse v] at hv
    exact ⟨v.reverse, isSquareAt_reverse_iff.mp hv⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.reverse, isSquareAt_reverse_iff.mpr hu⟩

/-- Reversal characterization of square centres in `w.reverse`. -/
theorem isSquareCentre_reverse_iff {p : ℕ} {w : List α} :
    IsSquareCentre p w.reverse ↔ ∃ q, q ≤ w.length ∧ w.length - q = p ∧ IsSquareCentre q w := by
  constructor
  · intro hp
    have hlt : p < w.reverse.length := hp.lt_length
    rw [length_reverse] at hlt
    refine ⟨w.length - p, Nat.sub_le _ _, Nat.sub_sub_self hlt.le, ?_⟩
    rwa [← isSquareCentre_sub_reverse_iff, Nat.sub_sub_self hlt.le]
  · rintro ⟨q, _, rfl, hq⟩
    exact isSquareCentre_sub_reverse_iff.mpr hq

/-- `squareCentres w.reverse` is the image of `squareCentres w` under `p ↦ w.length - p`. -/
theorem squareCentres_reverse [DecidableEq α] (w : List α) :
    squareCentres w.reverse = (squareCentres w).image (fun p ↦ w.length - p) := by
  ext p
  rw [mem_squareCentres, isSquareCentre_reverse_iff, Finset.mem_image]
  constructor
  · rintro ⟨q, _, rfl, hq⟩; exact ⟨q, mem_squareCentres.mpr hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rw [mem_squareCentres] at hq
    exact ⟨q, hq.lt_length.le, rfl, hq⟩

/-- Reversal preserves the number of square centres. -/
theorem squareCentreCount_reverse [DecidableEq α] (w : List α) :
    squareCentreCount w.reverse = squareCentreCount w := by
  rw [squareCentreCount_def, squareCentres_reverse, Finset.card_image_of_injOn,
    ← squareCentreCount_def]
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_squareCentres] at hp hq
  have := hp.lt_length; have := hq.lt_length
  dsimp only at hpq; omega

/-- An injective letterwise map preserves and reflects `List.IsSquareAt`. -/
theorem isSquareAt_map_iff_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    {u w : List α} {p : ℕ} :
    IsSquareAt (u.map f) p (w.map f) ↔ IsSquareAt u p w := by
  simp only [isSquareAt_iff_forall_getElem, ne_eq, map_eq_nil_iff, length_map, getElem_map,
    hf.eq_iff]

/-- An injective letterwise map preserves and reflects `List.IsSquareCentre`. -/
theorem isSquareCentre_map_iff_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    {w : List α} {p : ℕ} :
    IsSquareCentre p (w.map f) ↔ IsSquareCentre p w := by
  simp only [isSquareCentre_iff_exists_offset, length_map, getElem_map, hf.eq_iff]

/-- An injective letterwise map preserves `List.squareCentres`. -/
theorem squareCentres_map_of_injective {β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    squareCentres (w.map f) = squareCentres w := by
  ext p; simp only [mem_squareCentres, isSquareCentre_map_iff_of_injective hf]

/-- An injective letterwise map preserves `List.squareCentreCount`. -/
theorem squareCentreCount_map_of_injective {β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) :
    squareCentreCount (w.map f) = squareCentreCount w := by
  rw [squareCentreCount_def, squareCentres_map_of_injective hf, squareCentreCount_def]

/-- Bitwise complementation preserves and reflects `List.IsSquareCentre`. -/
theorem isSquareCentre_bitCompl_iff {w : List Bool} {p : ℕ} :
    IsSquareCentre p (bitCompl w) ↔ IsSquareCentre p w := by
  rw [bitCompl_def]
  exact isSquareCentre_map_iff_of_injective (Function.Involutive.injective Bool.not_not)

/-- Bitwise complementation preserves `List.squareCentres`. -/
@[simp, grind =] theorem squareCentres_bitCompl (w : List Bool) :
    squareCentres (bitCompl w) = squareCentres w := by
  rw [bitCompl_def]
  exact squareCentres_map_of_injective (Function.Involutive.injective Bool.not_not) w

/-- Bitwise complementation preserves `List.squareCentreCount`. -/
@[simp, grind =] theorem squareCentreCount_bitCompl (w : List Bool) :
    squareCentreCount (bitCompl w) = squareCentreCount w := by
  rw [squareCentreCount_def, squareCentres_bitCompl, squareCentreCount_def]

/-- Every interior split position `1 ≤ p < n` is a square centre of the unary word
`replicate n a`. -/
theorem isSquareCentre_replicate_iff {a : α} {n p : ℕ} :
    IsSquareCentre p (replicate n a) ↔ 1 ≤ p ∧ p < n := by
  constructor
  · intro hp
    have h1 := hp.one_le; have h2 := hp.lt_length; rw [length_replicate] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨[a], isSquareAt_iff_forall_getElem.mpr
      ⟨cons_ne_nil a [], by simp [h1], by simp [h2], fun j hj _ _ ↦ ?_⟩⟩
    obtain rfl : j = 0 := by simp only [length_singleton] at hj; omega
    simp [getElem_replicate]

/-- The square centres of `replicate n a` are precisely `Finset.Ico 1 n`. -/
theorem squareCentres_replicate [DecidableEq α] (a : α) (n : ℕ) :
    squareCentres (replicate n a) = Finset.Ico 1 n := by
  ext p; rw [mem_squareCentres, isSquareCentre_replicate_iff, Finset.mem_Ico]

/-- The unary word `replicate n a` has `n - 1` square centres (`0` for `n = 0`). -/
theorem squareCentreCount_replicate [DecidableEq α] (a : α) (n : ℕ) :
    squareCentreCount (replicate n a) = n - 1 := by
  rw [squareCentreCount_def, squareCentres_replicate, Nat.card_Ico]

/-- Appending a suffix preserves squares at position `p`. -/
lemma IsSquareAt.append_right {u w : List α} {p : ℕ} (h : IsSquareAt u p w) (z : List α) :
    IsSquareAt u p (w ++ z) := by
  rcases h with ⟨hu, x, y, hlen, rfl⟩
  exact ⟨hu, x, y ++ z, hlen, by simp only [append_assoc]⟩

/-- Prepending a prefix `z` shifts squares at position `p` to position `z.length + p`. -/
lemma IsSquareAt.append_left {u w : List α} {p : ℕ} (h : IsSquareAt u p w) (z : List α) :
    IsSquareAt u (z.length + p) (z ++ w) := by
  rcases h with ⟨hu, x, y, hlen, rfl⟩
  refine ⟨hu, z ++ x, y, ?_, ?_⟩
  · simp only [length_append] at hlen ⊢; omega
  · simp only [append_assoc]

/-- Appending a suffix preserves square centres. -/
lemma IsSquareCentre.append_right {w : List α} {p : ℕ} (h : IsSquareCentre p w) (z : List α) :
    IsSquareCentre p (w ++ z) :=
  let ⟨u, hu⟩ := h; ⟨u, hu.append_right z⟩

/-- Prepending a prefix `z` shifts square centres by `z.length`. -/
lemma IsSquareCentre.append_left {w : List α} {p : ℕ} (h : IsSquareCentre p w) (z : List α) :
    IsSquareCentre (z.length + p) (z ++ w) :=
  let ⟨u, hu⟩ := h; ⟨u, hu.append_left z⟩

/-- Appending a suffix does not decrease `squareCentreCount`. -/
lemma squareCentreCount_le_append_right [DecidableEq α] (w z : List α) :
    squareCentreCount w ≤ squareCentreCount (w ++ z) := by
  rw [squareCentreCount_def, squareCentreCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_squareCentres] at hp ⊢
  exact hp.append_right z

/-- Prepending a prefix does not decrease `squareCentreCount`. -/
lemma squareCentreCount_le_append_left [DecidableEq α] (z w : List α) :
    squareCentreCount w ≤ squareCentreCount (z ++ w) := by
  rw [squareCentreCount_def, squareCentreCount_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ z.length + p) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, mem_squareCentres] at hp ⊢
    exact hp.append_left z
  · intro p _ q _ hpq; dsimp only at hpq; omega

/-- **Telescoping consecutive-centre bound**: for any word `w` of length `≥ 2`, twice the number
of square centres is at most `w.length` plus the number of consecutive pairs `(p, p + 1)` of
square centres in `w`. -/
theorem two_mul_squareCentreCount_le_add_consec [DecidableEq α] {w : List α}
    (hw : 2 ≤ w.length) :
    2 * squareCentreCount w ≤
      w.length +
        ((Finset.Ico 1 (w.length - 1)).filter
          fun p ↦ IsSquareCentre p w ∧ IsSquareCentre (p + 1) w).card := by
  let N := w.length
  let A := (Finset.Ico 1 (N - 1)).filter
    fun p ↦ IsSquareCentre p w ∧ IsSquareCentre (p + 1) w
  change 2 * squareCentreCount w ≤ N + A.card
  by_cases hN2 : N = 2
  · have hle : squareCentreCount w ≤ 1 := by
      have := squareCentreCount_le_length_sub_one w
      change squareCentreCount w ≤ N - 1 at this
      omega
    omega
  · have hN3 : 3 ≤ N := by omega
    let f : ℕ → ℕ := fun p ↦ if IsSquareCentre p w then 1 else 0
    let g : ℕ → ℕ := fun p ↦ if IsSquareCentre p w ∧ IsSquareCentre (p + 1) w then 1 else 0
    have hcard_C : squareCentreCount w = ∑ p ∈ Finset.Ico 1 N, f p := by
      rw [squareCentreCount_def, squareCentres_def, Finset.card_filter]
    have hcard_A : A.card = ∑ p ∈ Finset.Ico 1 (N - 1), g p := by
      rw [Finset.card_filter]
    have hpoint : ∀ p ∈ Finset.Ico 1 (N - 1), f p + f (p + 1) ≤ 1 + g p := by
      intro p _
      dsimp only [f, g]
      by_cases h1 : IsSquareCentre p w
      · by_cases h2 : IsSquareCentre (p + 1) w
        · simp only [h1, h2, and_self, ↓reduceIte]; omega
        · simp only [h1, h2, and_false, ↓reduceIte]; omega
      · by_cases h2 : IsSquareCentre (p + 1) w
        · simp only [h1, h2, false_and, ↓reduceIte]; omega
        · simp only [h1, h2, false_and, ↓reduceIte]; omega
    have hsum_le : ∑ p ∈ Finset.Ico 1 (N - 1), (f p + f (p + 1)) ≤
        ∑ p ∈ Finset.Ico 1 (N - 1), (1 + g p) := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      smul_eq_mul, mul_one, ← hcard_A] at hsum_le
    have htop : ∑ p ∈ Finset.Ico 1 N, f p =
        (∑ p ∈ Finset.Ico 1 (N - 1), f p) + f (N - 1) := by
      have hsub : (N - 1) + 1 = N := by omega
      have h := Finset.sum_Ico_add_eq_sum_Ico_add_one (a := 1) (b := N - 1) (by omega) f
      simpa only [hsub] using h.symm
    have hshift : ∑ p ∈ Finset.Ico 1 (N - 1), f (p + 1) = ∑ p ∈ Finset.Ico 2 N, f p := by
      refine Finset.sum_bij (fun p _ ↦ p + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro p hp; rw [Finset.mem_Ico] at hp ⊢; omega
      · intro p₁ _ p₂ _ hpq; omega
      · intro q hq; rw [Finset.mem_Ico] at hq
        exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have hbot : ∑ p ∈ Finset.Ico 1 N, f p = f 1 + ∑ p ∈ Finset.Ico 2 N, f p :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N) f
    have hf1 : f 1 ≤ 1 := by simp only [f]; split_ifs <;> omega
    have hfN : f (N - 1) ≤ 1 := by simp only [f]; split_ifs <;> omega
    have h2 : 2 * squareCentreCount w =
        (∑ p ∈ Finset.Ico 1 (N - 1), f p + ∑ p ∈ Finset.Ico 1 (N - 1), f (p + 1)) +
          f (N - 1) + f 1 := by
      rw [hcard_C, two_mul]
      conv_lhs => arg 1; rw [htop]
      conv_lhs => arg 2; rw [hbot, ← hshift]
      omega
    have hsum_le' :
        ∑ p ∈ Finset.Ico 1 (N - 1), f p + ∑ p ∈ Finset.Ico 1 (N - 1), f (p + 1) ≤
          N - 1 - 1 + A.card := hsum_le
    omega

end SquareCentreProperties

/-! ### Unbordered (bifix-free) square frames -/

section UnborderedSquareFrames

variable {α : Type*}

/-- A square `u` at position `p` in `w` is unbordered (`IsBifixFree u`) if and only if `u` has
minimal length among all squares at position `p` in `w`. -/
theorem isBifixFree_isSquareAt_iff_minimal {u w : List α} {p : ℕ} (hu : IsSquareAt u p w) :
    IsBifixFree u ↔ ∀ u' : List α, IsSquareAt u' p w → u.length ≤ u'.length := by
  constructor
  · intro hbf u' hu'
    by_contra hlt
    have hlt' : u'.length < u.length := Nat.lt_of_not_ge hlt
    have hpref : u' <+: u := by
      rcases hu.isPrefix_drop with ⟨r, hr⟩
      rcases hu'.isPrefix_drop with ⟨r', hr'⟩
      have htake : u.take u'.length = u' := by
        have h1 : (w.drop p).take u'.length = u.take u'.length := by
          rw [← hr, take_append_of_le_length hlt'.le]
        have h2 : (w.drop p).take u'.length = u' := by rw [← hr', take_left]
        exact h1.symm.trans h2
      exact htake ▸ take_prefix u'.length u
    have hsuff : u' <:+ u := by
      rcases hu.isSuffix_take with ⟨l, hl⟩
      rcases hu'.isSuffix_take with ⟨l', hl'⟩
      have h1 : (w.take p).drop ((w.take p).length - u'.length) = u' := by
        rw [← hl', length_append, Nat.add_sub_cancel, drop_left]
      have h2 : (w.take p).drop ((w.take p).length - u'.length) =
          u.drop (u.length - u'.length) := by
        rw [← hl, length_append]
        have hsub : l.length + u.length - u'.length = l.length + (u.length - u'.length) := by
          omega
        rw [hsub, ← drop_drop, drop_left]
      exact (h2.symm.trans h1) ▸ drop_suffix (u.length - u'.length) u
    exact hbf u' ⟨hu'.ne_nil, hlt', hpref, hsuff⟩
  · intro hmin z hz
    have hz_suff : z <:+ w.take p := hz.isSuffix.trans hu.isSuffix_take
    have hz_pref : z <+: w.drop p := hz.isPrefix.trans hu.isPrefix_drop
    have hz_sq : IsSquareAt z p w :=
      isSquareAt_iff_isSuffix_take_isPrefix_drop.mpr ⟨hz.ne_nil, hz_suff, hz_pref⟩
    exact absurd (hmin z hz_sq) (not_le_of_gt hz.length_lt)

/-- Every square centre `p` in `w` admits at least one unbordered (bifix-free) square at `p`. -/
theorem exists_isBifixFree_isSquareAt_of_isSquareCentre {p : ℕ} {w : List α}
    (hp : IsSquareCentre p w) :
    ∃ v : List α, IsBifixFree v ∧ IsSquareAt v p w := by
  classical
  have hex : ∃ n : ℕ, ∃ v : List α, v.length = n ∧ IsSquareAt v p w := by
    rcases hp with ⟨u, hu⟩; exact ⟨u.length, u, rfl, hu⟩
  obtain ⟨v, hlen, hv⟩ := Nat.find_spec hex
  have hmin : ∀ u' : List α, IsSquareAt u' p w → v.length ≤ u'.length := by
    intro u' hu'; rw [hlen]; by_contra hlt
    exact Nat.find_min hex (Nat.lt_of_not_ge hlt) ⟨u', rfl, hu'⟩
  exact ⟨v, (isBifixFree_isSquareAt_iff_minimal hv).mpr hmin, hv⟩

/-- Every square centre `p` in `w` admits a unique unbordered (bifix-free) square frame at `p`. -/
theorem existsUnique_isBifixFree_isSquareAt {p : ℕ} {w : List α} (hp : IsSquareCentre p w) :
    ∃! v : List α, IsBifixFree v ∧ IsSquareAt v p w := by
  obtain ⟨v, hbf, hv⟩ := exists_isBifixFree_isSquareAt_of_isSquareCentre hp
  refine ⟨v, ⟨hbf, hv⟩, ?_⟩
  rintro v' ⟨hbf', hv'⟩
  have hle1 : v.length ≤ v'.length := (isBifixFree_isSquareAt_iff_minimal hv).mp hbf v' hv'
  have hle2 : v'.length ≤ v.length := (isBifixFree_isSquareAt_iff_minimal hv').mp hbf' v hv
  have hlen : v'.length = v.length := Nat.le_antisymm hle2 hle1
  have h1 := (isSquareAt_iff_take_drop.mp hv').2.2.2.2
  have h2 := (isSquareAt_iff_take_drop.mp hv).2.2.2.2
  rw [← h1, hlen, h2]

/-- The finite set of all unbordered square frames `(p, v)` in `w`, where `v` is bifix-free and
`IsSquareAt v p w`. -/
def unborderedSquareFrames [DecidableEq α] (w : List α) : Finset (ℕ × List α) :=
  ((Finset.Ico 1 w.length).biUnion fun p ↦
    (Finset.Icc 1 (w.length - p)).image fun k ↦ (p, (w.drop p).take k)).filter
    fun pv ↦ IsBifixFree pv.2 ∧ IsSquareAt pv.2 pv.1 w

lemma unborderedSquareFrames_def [DecidableEq α] (w : List α) :
    unborderedSquareFrames w =
      ((Finset.Ico 1 w.length).biUnion fun p ↦
        (Finset.Icc 1 (w.length - p)).image fun k ↦ (p, (w.drop p).take k)).filter
        fun pv ↦ IsBifixFree pv.2 ∧ IsSquareAt pv.2 pv.1 w := by
  rw [unborderedSquareFrames]

@[simp, grind =] lemma mem_unborderedSquareFrames [DecidableEq α] {w : List α}
    {pv : ℕ × List α} :
    pv ∈ unborderedSquareFrames w ↔ IsBifixFree pv.2 ∧ IsSquareAt pv.2 pv.1 w := by
  rw [unborderedSquareFrames_def, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · intro h; exact h.2
  · rintro ⟨hbf, hsq⟩
    refine ⟨⟨pv.1, Finset.mem_Ico.mpr ⟨hsq.one_le_pos, hsq.pos_lt_length⟩, ?_⟩, hbf, hsq⟩
    rw [Finset.mem_image]
    have htd := isSquareAt_iff_take_drop.mp hsq
    refine ⟨pv.2.length, Finset.mem_Icc.mpr ⟨hsq.length_pos, by omega⟩, ?_⟩
    ext <;> simp [htd.2.2.2.2]

/-- The number of unbordered square frames `(p, v)` in `w` equals `squareCentreCount w`. -/
theorem card_unborderedSquareFrames_eq_squareCentreCount [DecidableEq α] (w : List α) :
    (unborderedSquareFrames w).card = squareCentreCount w := by
  rw [squareCentreCount_def]
  refine Finset.card_bij (fun pv _ ↦ pv.1) ?_ ?_ ?_
  · intro pv hpv
    rw [mem_unborderedSquareFrames] at hpv
    exact mem_squareCentres.mpr ⟨pv.2, hpv.2⟩
  · intro pv₁ hpv₁ pv₂ hpv₂ heq
    rw [mem_unborderedSquareFrames] at hpv₁ hpv₂
    have huniq := existsUnique_isBifixFree_isSquareAt ⟨pv₁.2, hpv₁.2⟩
    have hv₁ := huniq.unique hpv₁ ⟨hpv₂.1, heq ▸ hpv₂.2⟩
    ext <;> simp [heq, hv₁]
  · intro p hp
    rw [mem_squareCentres] at hp
    obtain ⟨v, hv⟩ := exists_isBifixFree_isSquareAt_of_isSquareCentre hp
    exact ⟨(p, v), mem_unborderedSquareFrames.mpr hv, rfl⟩

/-- `Set.ncard` form of `card_unborderedSquareFrames_eq_squareCentreCount`. -/
theorem ncard_unborderedSquareFrames_eq_squareCentreCount [DecidableEq α] (w : List α) :
    {pv : ℕ × List α | IsBifixFree pv.2 ∧ IsSquareAt pv.2 pv.1 w}.ncard =
      squareCentreCount w := by
  have hset : {pv : ℕ × List α | IsBifixFree pv.2 ∧ IsSquareAt pv.2 pv.1 w} =
      (unborderedSquareFrames w : Set (ℕ × List α)) := by
    ext pv; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_unborderedSquareFrames]
  rw [hset, Set.ncard_coe_finset, card_unborderedSquareFrames_eq_squareCentreCount]

section Witnesses

/-- Non-vacuity witness: `[false, true]` is a square at position `2` in
`[false, true, false, true]`. -/
lemma isSquareAt_witness :
    IsSquareAt [false, true] 2 [false, true, false, true] :=
  ⟨cons_ne_nil _ _, [], [], rfl, rfl⟩

/-- Non-tautology witness: `[false, true]` is not a square at position `1` in
`[false, true, false, true]`. -/
lemma not_isSquareAt_witness :
    ¬ IsSquareAt [false, true] 1 [false, true, false, true] := by
  intro h; have := h.length_le_pos; simp at this

/-- Non-vacuity witness: `2` is a square centre in `[false, true, false, true]`. -/
lemma isSquareCentre_witness : IsSquareCentre 2 [false, true, false, true] :=
  ⟨[false, true], isSquareAt_witness⟩

/-- Non-tautology witness: `1` is not a square centre in `[false, true, false, true]`. -/
lemma not_isSquareCentre_witness : ¬ IsSquareCentre 1 [false, true, false, true] := by
  rw [isSquareCentre_iff_exists_len]; decide

end Witnesses

end UnborderedSquareFrames

/-! ### Thue–Morse substitution, even slices, and unbordered squares in `TauCeti.thueMorse` -/

section ThueMorseSquares

private lemma wordBlock_thueMorseMorphism (b : Bool) :
    TauCeti.thueMorseMorphism.wordBlock b = [b, !b] := by
  rw [TauCeti.UniformMorphism.wordBlock_def, finRange_succ, finRange_succ, finRange_zero]
  simp [TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]

private lemma expandWord_thueMorseMorphism_cons (b : Bool) (w : List Bool) :
    TauCeti.thueMorseMorphism.expandWord (b :: w) =
      b :: (!b) :: TauCeti.thueMorseMorphism.expandWord w := by
  rw [TauCeti.UniformMorphism.expandWord_cons, wordBlock_thueMorseMorphism]; rfl

private lemma getElem_expandWord_thueMorseMorphism_two_mul (w : List Bool) (k : ℕ)
    (hk : 2 * k < (TauCeti.thueMorseMorphism.expandWord w).length) :
    (TauCeti.thueMorseMorphism.expandWord w)[2 * k] =
      w[k]'(by rw [TauCeti.UniformMorphism.length_expandWord] at hk; omega) := by
  rw [TauCeti.UniformMorphism.getElem_expandWord]
  have hd : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
  have hm : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  have hidx : (⟨(2 * k) % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hk⟩ :
      Fin 2) = 0 := Fin.ext hm
  simp only [hd, hidx, TauCeti.thueMorseMorphism_block_zero]

private lemma getElem_expandWord_thueMorseMorphism_two_mul_add_one (w : List Bool) (k : ℕ)
    (hk : 2 * k + 1 < (TauCeti.thueMorseMorphism.expandWord w).length) :
    (TauCeti.thueMorseMorphism.expandWord w)[2 * k + 1] =
      !(w[k]'(by rw [TauCeti.UniformMorphism.length_expandWord] at hk; omega)) := by
  rw [TauCeti.UniformMorphism.getElem_expandWord]
  have hd : (2 * k + 1) / 2 = k := by omega
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hidx : (⟨(2 * k + 1) % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hk⟩ :
      Fin 2) = 1 := Fin.ext hm
  simp only [hd, hidx, TauCeti.thueMorseMorphism_block_one]

private lemma bitSum_expandWord_thueMorseMorphism (w : List Bool) :
    (TauCeti.thueMorseMorphism.expandWord w).bitSum = w.length := by
  induction w with
  | nil => simp [bitSum_nil]
  | cons b w ih =>
    cases b <;>
      simp only [expandWord_thueMorseMorphism_cons, Bool.not_false, Bool.not_true,
        bitSum_cons_false, bitSum_cons_true, length_cons, ih]

/-- At every even interior position `2 * j` (`1 ≤ j < v.length`),
`TauCeti.thueMorseMorphism.expandWord v` has a square of length `1` or `2`. -/
lemma isSquareAt_singleton_or_pair_two_mul_expandWord_thueMorseMorphism {v : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < v.length) :
    (v[j - 1] = v[j] →
      IsSquareAt [v[j], !v[j]] (2 * j) (TauCeti.thueMorseMorphism.expandWord v)) ∧
      (v[j - 1] ≠ v[j] →
        IsSquareAt [v[j]] (2 * j) (TauCeti.thueMorseMorphism.expandWord v)) := by
  have hlen : (TauCeti.thueMorseMorphism.expandWord v).length = 2 * v.length :=
    TauCeti.UniformMorphism.length_expandWord _ v
  refine ⟨fun heq ↦ ?_, fun hne ↦ ?_⟩
  · rw [isSquareAt_iff_forall_getElem]
    refine ⟨cons_ne_nil _ _, by simp; omega, by simp [hlen]; omega, fun r hr _ _ ↦ ?_⟩
    simp only [length_cons, length_nil] at hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · refine ⟨?_, ?_⟩
      · have hidx := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := 2 * j - [v[j], !v[j]].length + 0) (b := 2 * (j - 1))
          (by simp [hlen]; omega) (by simp [hlen]; omega)
          (by simp only [length_cons, length_nil]; omega)
        rw [hidx, getElem_expandWord_thueMorseMorphism_two_mul, heq]; rfl
      · have hidx := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := 2 * j + 0) (b := 2 * j) (by simp [hlen]; omega) (by simp [hlen]; omega) (by omega)
        rw [hidx, getElem_expandWord_thueMorseMorphism_two_mul]; rfl
    · refine ⟨?_, ?_⟩
      · have hidx := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := 2 * j - [v[j], !v[j]].length + 1) (b := 2 * (j - 1) + 1)
          (by simp [hlen]; omega) (by simp [hlen]; omega)
          (by simp only [length_cons, length_nil]; omega)
        rw [hidx, getElem_expandWord_thueMorseMorphism_two_mul_add_one, heq]; rfl
      · rw [getElem_expandWord_thueMorseMorphism_two_mul_add_one]; rfl
  · rw [isSquareAt_iff_forall_getElem]
    refine ⟨cons_ne_nil _ _, by simp; omega, by simp [hlen]; omega, fun r hr _ _ ↦ ?_⟩
    simp only [length_singleton] at hr
    obtain rfl : r = 0 := by omega
    refine ⟨?_, ?_⟩
    · have hidx := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
        (a := 2 * j - [v[j]].length + 0) (b := 2 * (j - 1) + 1)
        (by simp [hlen]; omega) (by simp [hlen]; omega) (by simp only [length_singleton]; omega)
      rw [hidx, getElem_expandWord_thueMorseMorphism_two_mul_add_one]
      simp only [getElem_cons_zero]
      cases h1 : v[j - 1] <;> cases h2 : v[j] <;> simp_all
    · have hidx := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
        (a := 2 * j + 0) (b := 2 * j) (by simp [hlen]; omega) (by simp [hlen]; omega) (by omega)
      rw [hidx, getElem_expandWord_thueMorseMorphism_two_mul]; rfl

/-- Every even interior position `2 * j` (`1 ≤ j < v.length`) is a square centre in
`TauCeti.thueMorseMorphism.expandWord v`. -/
theorem isSquareCentre_two_mul_expandWord_thueMorseMorphism {v : List Bool} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < v.length) :
    IsSquareCentre (2 * j) (TauCeti.thueMorseMorphism.expandWord v) := by
  have h := isSquareAt_singleton_or_pair_two_mul_expandWord_thueMorseMorphism hj1 hj2
  by_cases heq : v[j - 1] = v[j]
  · exact ⟨[v[j], !v[j]], h.1 heq⟩
  · exact ⟨[v[j]], h.2 heq⟩

/-- `TauCeti.thueMorseMorphism.expandWord v` admits no odd-length square at any odd position. -/
theorem not_isSquareAt_odd_length_odd_pos_expandWord_thueMorseMorphism {u : List Bool} {p : ℕ}
    {v : List Bool} (hu : Odd u.length) (hp : Odd p) :
    ¬ IsSquareAt u p (TauCeti.thueMorseMorphism.expandWord v) := by
  intro hsq
  obtain ⟨hu_ne, hle, hadd, hall⟩ := isSquareAt_iff_forall_getElem.mp hsq
  have hlen_v : (TauCeti.thueMorseMorphism.expandWord v).length = 2 * v.length :=
    TauCeti.UniformMorphism.length_expandWord _ v
  have hev_sub : Even (p - u.length) := by
    rcases hp with ⟨a, rfl⟩; rcases hu with ⟨b, hb⟩
    refine ⟨a - b, by omega⟩
  rcases hev_sub with ⟨q, hq⟩
  have hq_add : q + u.length ≤ v.length := by omega
  let s := (v.drop q).take u.length
  have hs_len : s.length = u.length := by simp only [s, length_take, length_drop]; omega
  have huu_eq : u ++ u = TauCeti.thueMorseMorphism.expandWord s := by
    refine ext_getElem
      (by simp only [length_append, TauCeti.UniformMorphism.length_expandWord, hs_len]; omega)
      fun k hk1 hk2 ↦ ?_
    have hk : k < 2 * u.length := by simp only [length_append] at hk1; omega
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hr : r < s.length := by omega
      have hidxR := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord s)
        (a := r + r) (b := 2 * r)
        hk2 (by rw [TauCeti.UniformMorphism.length_expandWord]; omega) (by omega)
      rw [hidxR, getElem_expandWord_thueMorseMorphism_two_mul]
      have hs_r : s[r]'hr = v[q + r]'(by omega) := by
        simp only [s, getElem_take, getElem_drop]
      rw [hs_r]
      by_cases hlt : r + r < u.length
      · rw [getElem_append_left hlt, ← (hall (r + r) hlt (by omega) (by omega)).1]
        have hidxL := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := p - u.length + (r + r)) (b := 2 * (q + r))
          (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
        rw [hidxL, getElem_expandWord_thueMorseMorphism_two_mul]
      · rw [getElem_append_right (by omega),
          ← (hall (r + r - u.length) (by omega) (by omega) (by omega)).2]
        have hidxL := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := p + (r + r - u.length)) (b := 2 * (q + r))
          (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
        rw [hidxL, getElem_expandWord_thueMorseMorphism_two_mul]
    · have hr : r < s.length := by omega
      rw [getElem_expandWord_thueMorseMorphism_two_mul_add_one]
      have hs_r : s[r]'hr = v[q + r]'(by omega) := by
        simp only [s, getElem_take, getElem_drop]
      rw [hs_r]
      by_cases hlt : 2 * r + 1 < u.length
      · rw [getElem_append_left hlt, ← (hall (2 * r + 1) hlt (by omega) (by omega)).1]
        have hidxL := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := p - u.length + (2 * r + 1)) (b := 2 * (q + r) + 1)
          (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
        rw [hidxL, getElem_expandWord_thueMorseMorphism_two_mul_add_one]
      · rw [getElem_append_right (by omega),
          ← (hall (2 * r + 1 - u.length) (by omega) (by omega) (by omega)).2]
        have hidxL := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := p + (2 * r + 1 - u.length)) (b := 2 * (q + r) + 1)
          (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
        rw [hidxL, getElem_expandWord_thueMorseMorphism_two_mul_add_one]
  have hsum := congrArg bitSum huu_eq
  rw [bitSum_append, bitSum_expandWord_thueMorseMorphism, hs_len] at hsum
  rcases hu with ⟨b, hb⟩
  omega

/-- If `v` is overlap-free, then every square centre in
`TauCeti.thueMorseMorphism.expandWord v` is even. -/
theorem even_of_isSquareCentre_expandWord_thueMorseMorphism {v : List Bool}
    (hv : IsOverlapFree v) {p : ℕ}
    (hp : IsSquareCentre p (TauCeti.thueMorseMorphism.expandWord v)) : Even p := by
  by_contra hp_odd
  rw [Nat.not_even_iff_odd] at hp_odd
  rcases hp with ⟨u, hu⟩
  have hu_even : Even u.length := by
    by_contra hu_odd
    exact not_isSquareAt_odd_length_odd_pos_expandWord_thueMorseMorphism
      (Nat.not_even_iff_odd.mp hu_odd) hp_odd hu
  rcases hu_even with ⟨m, hm_len⟩
  obtain ⟨hu_ne, hle, hadd, hall⟩ := isSquareAt_iff_forall_getElem.mp hu
  have hm_pos : 0 < m := by
    have := length_pos_of_ne_nil hu_ne; omega
  have hlen_v : (TauCeti.thueMorseMorphism.expandWord v).length = 2 * v.length :=
    TauCeti.UniformMorphism.length_expandWord _ v
  have hodd_sub : Odd (p - u.length) := by
    rcases hp_odd with ⟨a, rfl⟩
    refine ⟨a - m, by omega⟩
  rcases hodd_sub with ⟨q, hq⟩
  have hq_bound : q + 2 * m < v.length := by omega
  refine isOverlapFree_iff_forall_offset.mp hv q m hm_pos hq_bound fun k hk ↦ ?_
  by_cases hkm : k < m
  · have hstep := (hall (2 * k) (by omega) (by omega) (by omega)).1.trans
      (hall (2 * k) (by omega) (by omega) (by omega)).2.symm
    have hidxL := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
      (a := p - u.length + 2 * k) (b := 2 * (q + k) + 1)
      (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
    have hidxR := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
      (a := p + 2 * k) (b := 2 * (q + m + k) + 1)
      (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
    rw [hidxL, hidxR, getElem_expandWord_thueMorseMorphism_two_mul_add_one,
      getElem_expandWord_thueMorseMorphism_two_mul_add_one] at hstep
    exact Bool.not_inj hstep
  · obtain rfl : k = m := by omega
    have hstep := (hall (2 * k - 1) (by omega) (by omega) (by omega)).1.trans
      (hall (2 * k - 1) (by omega) (by omega) (by omega)).2.symm
    have hidxL := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
      (a := p - u.length + (2 * k - 1)) (b := 2 * (q + k))
      (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
    have hidxR := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
      (a := p + (2 * k - 1)) (b := 2 * (q + k + k))
      (by rw [hlen_v]; omega) (by rw [hlen_v]; omega) (by omega)
    rw [hidxL, hidxR, getElem_expandWord_thueMorseMorphism_two_mul,
      getElem_expandWord_thueMorseMorphism_two_mul] at hstep
    exact hstep

/-- Exact characterization of square centres in `TauCeti.thueMorseMorphism.expandWord v`
when `v` is overlap-free. -/
theorem isSquareCentre_expandWord_thueMorseMorphism_iff_of_isOverlapFree {v : List Bool}
    (hv : IsOverlapFree v) {p : ℕ} :
    IsSquareCentre p (TauCeti.thueMorseMorphism.expandWord v) ↔
      ∃ j, 1 ≤ j ∧ j < v.length ∧ p = 2 * j := by
  constructor
  · intro hp
    obtain ⟨j, rfl⟩ := even_of_isSquareCentre_expandWord_thueMorseMorphism hv hp
    have h1 := hp.one_le
    have h2 := hp.lt_length
    rw [TauCeti.UniformMorphism.length_expandWord] at h2
    exact ⟨j, by omega, by omega, by omega⟩
  · rintro ⟨j, hj1, hj2, rfl⟩
    exact isSquareCentre_two_mul_expandWord_thueMorseMorphism hj1 hj2

/-- Membership characterization of `squareCentres (TauCeti.thueMorseMorphism.expandWord v)`
for overlap-free `v`. -/
theorem squareCentres_expandWord_thueMorseMorphism_of_isOverlapFree {v : List Bool}
    (hv : IsOverlapFree v) (p : ℕ) :
    p ∈ squareCentres (TauCeti.thueMorseMorphism.expandWord v) ↔
      ∃ j, 1 ≤ j ∧ j < v.length ∧ p = 2 * j := by
  rw [mem_squareCentres, isSquareCentre_expandWord_thueMorseMorphism_iff_of_isOverlapFree hv]

/-- Exact `Finset.image` formula for `squareCentres (TauCeti.thueMorseMorphism.expandWord v)`
when `v` is overlap-free. -/
theorem squareCentres_expandWord_thueMorseMorphism_eq_image {v : List Bool}
    (hv : IsOverlapFree v) :
    squareCentres (TauCeti.thueMorseMorphism.expandWord v) =
      (Finset.Ico 1 v.length).image (fun j ↦ 2 * j) := by
  ext p
  rw [squareCentres_expandWord_thueMorseMorphism_of_isOverlapFree hv, Finset.mem_image]
  simp only [Finset.mem_Ico]
  exact ⟨fun ⟨j, h1, h2, h3⟩ ↦ ⟨j, ⟨h1, h2⟩, h3.symm⟩,
    fun ⟨j, ⟨h1, h2⟩, h3⟩ ↦ ⟨j, h1, h2, h3.symm⟩⟩

/-- If `v` is overlap-free, then
`squareCentreCount (TauCeti.thueMorseMorphism.expandWord v) = v.length - 1`. -/
theorem squareCentreCount_expandWord_thueMorseMorphism_of_isOverlapFree {v : List Bool}
    (hv : IsOverlapFree v) :
    squareCentreCount (TauCeti.thueMorseMorphism.expandWord v) = v.length - 1 := by
  rw [squareCentreCount_def, squareCentres_expandWord_thueMorseMorphism_eq_image hv,
    Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Nat.card_Ico]

/-- Every square centre in an even-length slice `infSlice TauCeti.thueMorse (2 * i) n` starting
at an even index is even. -/
theorem even_of_isSquareCentre_infSlice_thueMorse_even {i n p : ℕ} (hn : Even n)
    (hp : IsSquareCentre p (infSlice TauCeti.thueMorse (2 * i) n)) : Even p := by
  rcases hn with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega, ← expandWord_thueMorseMorphism_infSlice_thueMorse] at hp
  exact even_of_isSquareCentre_expandWord_thueMorseMorphism
    (isOverlapFree_infSlice_thueMorse i k) hp

/-- Exact characterization of square centres in `infSlice TauCeti.thueMorse (2 * i) n` for even
`n`. -/
theorem isSquareCentre_infSlice_thueMorse_even {i n p : ℕ} (hn : Even n) :
    IsSquareCentre p (infSlice TauCeti.thueMorse (2 * i) n) ↔
      Even p ∧ 1 ≤ p ∧ p < n := by
  rcases hn with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega, ← expandWord_thueMorseMorphism_infSlice_thueMorse,
    isSquareCentre_expandWord_thueMorseMorphism_iff_of_isOverlapFree
      (isOverlapFree_infSlice_thueMorse i k),
    length_infSlice]
  constructor
  · rintro ⟨j, hj1, hj2, rfl⟩; exact ⟨⟨j, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨j, rfl⟩, h1, h2⟩; exact ⟨j, by omega, by omega, by omega⟩

/-- Even-multiplier form of `isSquareCentre_infSlice_thueMorse_even`: `p = 2 * j` with
`1 ≤ j < n / 2`. -/
theorem isSquareCentre_infSlice_thueMorse_even_iff_two_mul {i n p : ℕ} (hn : Even n) :
    IsSquareCentre p (infSlice TauCeti.thueMorse (2 * i) n) ↔
      ∃ j, 1 ≤ j ∧ j < n / 2 ∧ p = 2 * j := by
  rw [isSquareCentre_infSlice_thueMorse_even hn]
  rcases hn with ⟨m, rfl⟩
  constructor
  · rintro ⟨⟨j, rfl⟩, h1, h2⟩; exact ⟨j, by omega, by omega, by omega⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨⟨j, by omega⟩, by omega, by omega⟩

/-- Exact membership characterization of `squareCentres (infSlice TauCeti.thueMorse (2 * i) n)`
for even `n`. -/
theorem squareCentres_infSlice_thueMorse_even {i n p : ℕ} (hn : Even n) :
    p ∈ squareCentres (infSlice TauCeti.thueMorse (2 * i) n) ↔
      Even p ∧ 1 ≤ p ∧ p < n := by
  rw [mem_squareCentres, isSquareCentre_infSlice_thueMorse_even hn]

/-- For every even `n`, the slice `infSlice TauCeti.thueMorse (2 * i) n` has `n / 2 - 1` square
centres. -/
theorem squareCentreCount_infSlice_thueMorse_even (i : ℕ) {n : ℕ} (hn : Even n) :
    squareCentreCount (infSlice TauCeti.thueMorse (2 * i) n) = n / 2 - 1 := by
  rcases hn with ⟨k, rfl⟩
  rw [show k + k = 2 * k by omega, ← expandWord_thueMorseMorphism_infSlice_thueMorse,
    squareCentreCount_expandWord_thueMorseMorphism_of_isOverlapFree
      (isOverlapFree_infSlice_thueMorse i k),
    length_infSlice]
  simp only [Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma thueMorse_succ_eq_not_of_odd_square {i d : ℕ} (hd : Odd d)
    (h : ∀ j < d, TauCeti.thueMorse (i + j) = TauCeti.thueMorse (i + d + j)) :
    ∀ j < d - 1, TauCeti.thueMorse (i + j + 1) = !TauCeti.thueMorse (i + j) := by
  intro j hj
  have hne : TauCeti.thueMorse (i + j) ≠ TauCeti.thueMorse (i + j + 1) := by
    rcases Nat.even_or_odd (i + j) with hev | hodd
    · exact PaperLib.ThueMorse.thueMorse_ne_succ_of_even hev
    · have hev' : Even (i + d + j) :=
        (show i + d + j = (i + j) + d by omega) ▸ hodd.add_odd hd
      have h0 := h j (by omega)
      have h1 := h (j + 1) (by omega)
      rw [h0, show i + j + 1 = i + (j + 1) by omega, h1,
        show i + d + (j + 1) = i + d + j + 1 by omega]
      exact PaperLib.ThueMorse.thueMorse_ne_succ_of_even hev'
  cases hA : TauCeti.thueMorse (i + j) <;>
    cases hB : TauCeti.thueMorse (i + j + 1) <;> simp_all

private lemma thueMorse_eq_of_isFactorOfInf_square {u : List Bool} {i : ℕ}
    (h : infSlice TauCeti.thueMorse i (u ++ u).length = u ++ u) :
    ∀ j (hj : j < u.length),
      TauCeti.thueMorse (i + j) = u[j] ∧ TauCeti.thueMorse (i + u.length + j) = u[j] := by
  intro j hj
  have hlen : (u ++ u).length = 2 * u.length := by rw [length_append]; omega
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun l ↦ l[j]?) h
    have hj1 : j < (infSlice TauCeti.thueMorse i (u ++ u).length).length := by
      rw [length_infSlice, hlen]; omega
    have hj2 : j < (u ++ u).length := by rw [hlen]; omega
    rwa [getElem?_eq_getElem hj1, getElem?_eq_getElem hj2, Option.some.injEq,
      getElem_infSlice, getElem_append_left hj] at h1
  · have h1 := congrArg (fun l ↦ l[u.length + j]?) h
    have hj1 : u.length + j < (infSlice TauCeti.thueMorse i (u ++ u).length).length := by
      rw [length_infSlice, hlen]; omega
    have hj2 : u.length + j < (u ++ u).length := by rw [hlen]; omega
    rw [getElem?_eq_getElem hj1, getElem?_eq_getElem hj2, Option.some.injEq,
      getElem_infSlice, getElem_append_right (Nat.le_add_right u.length j)] at h1
    have hidx : u[u.length + j - u.length]'(by omega) = u[j] :=
      getElem_idx_eq (l := u) (by omega) hj (by omega)
    rw [hidx] at h1
    rwa [Nat.add_assoc]

/-- Every odd-length square factor `u ++ u` (`u ≠ []`) of `TauCeti.thueMorse` has `u.length = 1`
or `u.length = 3`. -/
theorem eq_one_or_three_of_isSquare_odd_isFactorOfInf_thueMorse {u : List Bool} (hu : u ≠ [])
    (hodd : Odd u.length) (hfac : IsFactorOfInf (u ++ u) TauCeti.thueMorse) :
    u.length = 1 ∨ u.length = 3 := by
  by_contra hnot
  have hpos : 0 < u.length := length_pos_of_ne_nil hu
  have hge5 : 5 ≤ u.length := by
    rcases hodd with ⟨m, hm⟩; omega
  rcases hfac with ⟨i, hi⟩
  have hmatch := thueMorse_eq_of_isFactorOfInf_square hi
  have heq : ∀ j < u.length,
      TauCeti.thueMorse (i + j) = TauCeti.thueMorse (i + u.length + j) :=
    fun j hj ↦ (hmatch j hj).1.trans (hmatch j hj).2.symm
  have halt := thueMorse_succ_eq_not_of_odd_square hodd heq
  have h01 := halt 0 (by omega)
  have h12 := halt 1 (by omega)
  have h23 := halt 2 (by omega)
  have h34 := halt 3 (by omega)
  simp only [Nat.add_zero] at h01
  refine PaperLib.ThueMorse.not_thueMorse_alt_five i ⟨?_, ?_, ?_⟩
  · cases h : TauCeti.thueMorse i <;> simp_all
  · cases h : TauCeti.thueMorse (i + 1) <;> simp_all
  · cases h : TauCeti.thueMorse (i + 2) <;> simp_all

/-- Sharpness witness for `eq_one_or_three_of_isSquare_odd_isFactorOfInf_thueMorse`: the
length-`3` square `[false, true, false] ++ [false, true, false]` occurs in `TauCeti.thueMorse`
(starting at index `15`). -/
theorem isFactorOfInf_zero_one_zero_square_thueMorse :
    IsFactorOfInf ([false, true, false] ++ [false, true, false]) TauCeti.thueMorse := by
  refine ⟨15, ext_getElem (by simp) fun j hj _ ↦ ?_⟩
  simp only [length_infSlice, length_append, length_cons, length_nil] at hj
  have ht15 : TauCeti.thueMorse 15 = false := by
    rw [show (15 : ℕ) = 2 * (2 * (2 * 1 + 1) + 1) + 1 by decide]
    simp only [TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_one]
    decide
  have ht16 : TauCeti.thueMorse 16 = true := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, TauCeti.thueMorse_two_pow]
  have ht17 : TauCeti.thueMorse 17 = false := by
    rw [show (17 : ℕ) = 2 ^ 4 + 1 by decide, TauCeti.thueMorse_two_pow_add (by decide),
      TauCeti.thueMorse_one]
    rfl
  have ht18 : TauCeti.thueMorse 18 = false := by
    rw [show (18 : ℕ) = 2 ^ 4 + 2 by decide, TauCeti.thueMorse_two_pow_add (by decide),
      show (2 : ℕ) = 2 ^ 1 by decide, TauCeti.thueMorse_two_pow]
    rfl
  have ht19 : TauCeti.thueMorse 19 = true := by
    rw [show (19 : ℕ) = 2 ^ 4 + 3 by decide, TauCeti.thueMorse_two_pow_add (by decide),
      show (3 : ℕ) = 2 * 1 + 1 by decide, TauCeti.thueMorse_two_mul_add_one,
      TauCeti.thueMorse_one]
    rfl
  have ht20 : TauCeti.thueMorse 20 = false := by
    rw [show (20 : ℕ) = 2 ^ 4 + 4 by decide, TauCeti.thueMorse_two_pow_add (by decide),
      show (4 : ℕ) = 2 ^ 2 by decide, TauCeti.thueMorse_two_pow]
    rfl
  have hj6 : j < 6 := by simpa only [length_append, length_cons, length_nil] using hj
  have hcheck : ∀ k : Fin 6,
      TauCeti.thueMorse (15 + k.val) =
        ([false, true, false] ++ [false, true, false])[k.val]'(by simp) := by
    intro k
    fin_cases k
    · exact ht15
    · exact ht16
    · exact ht17
    · exact ht18
    · exact ht19
    · exact ht20
  simpa only [getElem_infSlice] using hcheck ⟨j, hj6⟩

/-- No even-length nonempty square `u ++ u` can occur at an odd index in `TauCeti.thueMorse`. -/
theorem not_even_isSquare_odd_pos_thueMorse {u : List Bool} (hu : u ≠ []) (heven : Even u.length)
    {i : ℕ} (hi : Odd i) :
    infSlice TauCeti.thueMorse i (u ++ u).length ≠ u ++ u := by
  intro heq
  rcases heven with ⟨m, hm_len⟩
  rcases hi with ⟨q, rfl⟩
  have hm_pos : 0 < m := by have := length_pos_of_ne_nil hu; omega
  have hmatch := thueMorse_eq_of_isFactorOfInf_square heq
  refine PaperLib.ThueMorse.not_thueMorse_overlap hm_pos q fun k hk ↦ ?_
  rcases lt_or_eq_of_le hk with hkm | rfl
  · have h0 := (hmatch (2 * k) (by omega)).1.trans (hmatch (2 * k) (by omega)).2.symm
    have hL : 2 * q + 1 + 2 * k = 2 * (q + k) + 1 := by omega
    have hR : 2 * q + 1 + u.length + 2 * k = 2 * (q + m + k) + 1 := by omega
    rw [hL, hR, TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul_add_one] at h0
    exact Bool.not_inj h0
  · have h0 := (hmatch (2 * k - 1) (by omega)).1.trans (hmatch (2 * k - 1) (by omega)).2.symm
    have hL : 2 * q + 1 + (2 * k - 1) = 2 * (q + k) := by omega
    have hR : 2 * q + 1 + u.length + (2 * k - 1) = 2 * (q + k + k) := by omega
    rw [hL, hR, TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at h0
    exact h0

/-- Every unbordered (`IsBifixFree`) square factor `u ++ u` (`u ≠ []`) of `TauCeti.thueMorse`
has length `1` or `2`. -/
theorem length_isBifixFree_isSquare_isFactorOfInf_thueMorse {u : List Bool} (hu : u ≠ [])
    (hbf : IsBifixFree u) (hfac : IsFactorOfInf (u ++ u) TauCeti.thueMorse) :
    u.length = 1 ∨ u.length = 2 := by
  rcases Nat.even_or_odd u.length with heven | hodd
  · rcases hfac with ⟨i, hi⟩
    have hi_even : Even i := by
      by_contra hi_odd
      exact not_even_isSquare_odd_pos_thueMorse hu heven (Nat.not_even_iff_odd.mp hi_odd) hi
    rcases hi_even with ⟨q, rfl⟩
    rcases heven with ⟨m, hm⟩
    have hm_pos : 0 < m := by have := length_pos_of_ne_nil hu; omega
    have hlen_u : u.length = 2 * m := by omega
    by_cases hm1 : m = 1
    · right; omega
    · exfalso
      have hm2 : 2 ≤ m := by omega
      have htake_u : u = infSlice TauCeti.thueMorse (2 * q) (2 * m) := by
        have hdrop := congrArg (take (2 * m)) hi
        rw [infSlice_take, length_append, hlen_u, Nat.min_eq_left (by omega),
          show q + q = 2 * q by omega, ← hlen_u, take_left] at hdrop
        rw [hlen_u] at hdrop
        exact hdrop.symm
      let v := infSlice TauCeti.thueMorse q m
      have hv_len : v.length = m := length_infSlice _ _ _
      have hu_sub : u = TauCeti.thueMorseMorphism.expandWord v := by
        rw [htake_u, expandWord_thueMorseMorphism_infSlice_thueMorse]
      have hu0 : u[0]'(by omega) = v[0]'(by omega) := by
        have := getElem_expandWord_thueMorseMorphism_two_mul v 0
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega)
        simpa only [← hu_sub, Nat.mul_zero] using this
      have hu1 : u[1]'(by omega) = !(v[0]'(by omega)) := by
        have := getElem_expandWord_thueMorseMorphism_two_mul_add_one v 0
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega)
        simpa only [← hu_sub, Nat.mul_zero, Nat.zero_add] using this
      have hu_pen : u[2 * m - 2]'(by omega) = v[m - 1]'(by omega) := by
        have hidx := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := 2 * m - 2) (b := 2 * (m - 1))
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega)
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega) (by omega)
        have hget := getElem_expandWord_thueMorseMorphism_two_mul v (m - 1)
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega)
        simpa only [← hu_sub] using hidx.trans hget
      have hu_last : u[2 * m - 1]'(by omega) = !(v[m - 1]'(by omega)) := by
        have hidx := getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord v)
          (a := 2 * m - 1) (b := 2 * (m - 1) + 1)
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega)
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega) (by omega)
        have hget := getElem_expandWord_thueMorseMorphism_two_mul_add_one v (m - 1)
          (by rw [TauCeti.UniformMorphism.length_expandWord, hv_len]; omega)
        simpa only [← hu_sub] using hidx.trans hget
      by_cases hv_end : v[0]'(by omega) = v[m - 1]'(by omega)
      · refine hbf [v[0]'(by omega), !(v[0]'(by omega))] ?_
        rw [isProperBifix_iff_take_eq_drop]
        refine ⟨by simp, by simp [hlen_u]; omega, ?_, ?_⟩
        · refine ext_getElem (by simp [hlen_u]; omega) fun j hj1 hj2 ↦ ?_
          simp only [length_cons, length_nil] at hj2
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · simp [getElem_take, hu0]
          · simp [getElem_take, hu1]
        · refine ext_getElem (by simp [hlen_u]; omega) fun j hj1 hj2 ↦ ?_
          simp only [length_cons, length_nil] at hj2
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · simp only [getElem_drop, hlen_u, Nat.add_zero, getElem_cons_zero]
            exact hu_pen.trans hv_end.symm
          · simp only [getElem_drop, hlen_u, getElem_cons_succ, getElem_cons_zero]
            have hidx := getElem_idx_eq (l := u) (a := 2 * m - 2 + 1) (b := 2 * m - 1)
              (by omega) (by omega) (by omega)
            exact hidx.trans (hu_last.trans (congrArg (!·) hv_end.symm))
      · refine hbf [v[0]'(by omega)] ?_
        rw [isProperBifix_iff_take_eq_drop]
        refine ⟨by simp, by simp [hlen_u]; omega, ?_, ?_⟩
        · refine ext_getElem (by simp [hlen_u]; omega) fun j hj1 hj2 ↦ ?_
          simp only [length_singleton] at hj2
          obtain rfl : j = 0 := by omega
          simp [getElem_take, hu0]
        · refine ext_getElem (by simp [hlen_u]; omega) fun j hj1 hj2 ↦ ?_
          simp only [length_singleton] at hj2
          obtain rfl : j = 0 := by omega
          simp only [getElem_drop, hlen_u, Nat.add_zero, getElem_cons_zero, length_singleton]
          have hidx := getElem_idx_eq (l := u) (a := 2 * m - 1) (b := 2 * m - 1)
            (by omega) (by omega) rfl
          rw [hidx, hu_last]
          cases h1 : v[0]'(by omega) <;> cases h2 : v[m - 1]'(by omega) <;> simp_all
  · rcases eq_one_or_three_of_isSquare_odd_isFactorOfInf_thueMorse hu hodd hfac with h1 | h3
    · exact Or.inl h1
    · exfalso
      rcases hfac with ⟨i, hi⟩
      have hmatch := thueMorse_eq_of_isFactorOfInf_square hi
      have heq : ∀ j < u.length,
          TauCeti.thueMorse (i + j) = TauCeti.thueMorse (i + u.length + j) :=
        fun j hj ↦ (hmatch j hj).1.trans (hmatch j hj).2.symm
      have halt := thueMorse_succ_eq_not_of_odd_square hodd heq
      have h01 := halt 0 (by omega)
      have h12 := halt 1 (by omega)
      simp only [Nat.add_zero] at h01
      have hu02 : u[0]'(by omega) = u[2]'(by omega) := by
        rw [← (hmatch 0 (by omega)).1, ← (hmatch 2 (by omega)).1, Nat.add_zero, h12, h01,
          Bool.not_not]
      refine hbf [u[0]'(by omega)] ?_
      rw [isProperBifix_iff_take_eq_drop]
      refine ⟨by simp, by simp [h3], ?_, ?_⟩
      · refine ext_getElem (by simp [h3]) fun j hj1 hj2 ↦ ?_
        simp only [length_singleton] at hj2; obtain rfl : j = 0 := by omega
        simp [getElem_take]
      · refine ext_getElem (by simp [h3]) fun j hj1 hj2 ↦ ?_
        simp only [length_singleton] at hj2; obtain rfl : j = 0 := by omega
        simp only [getElem_drop, h3, Nat.add_zero, getElem_cons_zero, length_singleton]
        exact (getElem_idx_eq (l := u) (a := 3 - 1) (b := 2) (by omega) (by omega) rfl).trans
          hu02.symm

/-- Concrete factor witness: `[true, false, true, false]` occurs in `TauCeti.thueMorse`
(starting at index `2`). -/
theorem isFactorOfInf_one_zero_one_zero_thueMorse :
    IsFactorOfInf [true, false, true, false] TauCeti.thueMorse := by
  refine isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨16, ?_⟩
  rw [PaperLib.ThueMorse.infPrefix_thueMorse_sixteen]
  exact ⟨[false, true], [false, true, true, false, false, true, false, true, true, false], rfl⟩

/-- Exact classification of unbordered (`IsBifixFree`) squares in `TauCeti.thueMorse`:
a nonempty unbordered binary word `u` has `IsFactorOfInf (u ++ u) TauCeti.thueMorse` if and
only if `u ∈ {[false], [true], [false, true], [true, false]}`. -/
theorem isBifixFree_isSquare_isFactorOfInf_thueMorse_iff {u : List Bool} :
    (u ≠ [] ∧ IsBifixFree u ∧ IsFactorOfInf (u ++ u) TauCeti.thueMorse) ↔
      u = [false] ∨ u = [true] ∨ u = [false, true] ∨ u = [true, false] := by
  constructor
  · rintro ⟨hu, hbf, hfac⟩
    rcases length_isBifixFree_isSquare_isFactorOfInf_thueMorse hu hbf hfac with h1 | h2
    · rcases u with _ | ⟨a, _ | ⟨b, l⟩⟩
      · contradiction
      · cases a <;> simp
      · simp only [length_cons] at h1; omega
    · rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      · contradiction
      · simp only [length_cons, length_nil] at h2; omega
      · cases a <;> cases b
        · exact absurd (by decide : ¬ IsBifixFree [false, false]) (by exact not_not.mpr hbf)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd (by decide : ¬ IsBifixFree [true, true]) (by exact not_not.mpr hbf)
      · simp only [length_cons] at h2; omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, isBifixFree_singleton false,
        PaperLib.ThueMorse.isFactorOfInf_zero_zero_thueMorse⟩
    · exact ⟨by decide, isBifixFree_singleton true,
        PaperLib.ThueMorse.isFactorOfInf_one_one_thueMorse⟩
    · exact ⟨by decide, by decide,
        PaperLib.ThueMorse.isFactorOfInf_zero_one_zero_one_thueMorse⟩
    · exact ⟨by decide, by decide, isFactorOfInf_one_zero_one_zero_thueMorse⟩

/-- Every square occurring in a contiguous slice `infSlice w i n` yields a square factor of `w`.
-/
lemma isFactorOfInf_double_of_isSquareAt_infSlice {α : Type*} {w : ℕ → α} {u : List α}
    {p i n : ℕ} (h : IsSquareAt u p (infSlice w i n)) :
    IsFactorOfInf (u ++ u) w := by
  rcases h with ⟨_, x, y, _, hxy⟩
  have hinf : u ++ u <:+: infSlice w i n := ⟨x, y, by simpa only [append_assoc] using hxy.symm⟩
  exact isFactorOfInf_of_infix_infSlice hinf

/-- Every unbordered square at any position in any slice `infSlice TauCeti.thueMorse i n`
belongs to `{[false], [true], [false, true], [true, false]}`. -/
theorem mem_unbordered_thueMorse_of_isSquareAt_infSlice {u : List Bool} {p i n : ℕ}
    (hbf : IsBifixFree u) (h : IsSquareAt u p (infSlice TauCeti.thueMorse i n)) :
    u = [false] ∨ u = [true] ∨ u = [false, true] ∨ u = [true, false] :=
  isBifixFree_isSquare_isFactorOfInf_thueMorse_iff.mp
    ⟨h.ne_nil, hbf, isFactorOfInf_double_of_isSquareAt_infSlice h⟩

end ThueMorseSquares

end List
