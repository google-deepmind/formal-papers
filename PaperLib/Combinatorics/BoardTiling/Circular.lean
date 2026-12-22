module

public import PaperLib.Combinatorics.BoardTiling.Counting
public import PaperLib.Data.Nat.Zeckendorf

/-!
# Typed Linear Metatile Words and Circular Board Tilings (Bracelets)

Combinatorial theory of typed linear metatile tilings of straight and circular $n$-boards.
Given a finite index type `ι` of metatile types with positive lengths `len : ι → ℕ`, a typed
linear $n$-board tiling is a word `w : List ι` whose mapped length sum `(w.map len).sum` equals
`n`, while a nonempty circular $n$-board tiling (or bracelet) is a pair `(w, p) : List ι × ℕ`
consisting of a nonempty word `w = i :: rest` of total length `n` together with a phase
`p < len i` specifying the placement of the first metatile relative to the join (`p = 0` being
in-phase and `0 < p` out-of-phase).

Extending the linear count by zero to negative integers and the circular count by
`maxMetatileLen len = Finset.univ.sup len` at `0` (and `0` on negative integers) yields exact
first-metatile, in-phase/out-of-phase, and final-metatile linear recurrences valid for all
integers `n : ℤ`, specializes for $\{1, 2\}$-tiles to `Nat.fib` and `Nat.lucas`, and extends to
circular tilings enumerated by total tile count `tiles : ι → ℕ`.

## Main declarations

- `Finpartition.typedBoardWords`, `Finpartition.typedBoardCount`,
  `Finpartition.typedBoardCount_recurrence`,
  `Finpartition.card_typedBoardWords_eq_card_boardTilings`,
  `Finpartition.typedBoardCount_eq_boardTilingCount`, `Finpartition.typedBoardCount_bool_one_two`:
  typed linear metatile words, their integer-indexed count, linear recurrence, and bridge to
  untyped `Finpartition.boardTilings` when `len` is injective.
- `Finpartition.IsInPhase`, `Finpartition.maxMetatileLen`, `Finpartition.circularTilings`,
  `Finpartition.circularTilingCount`: circular metatile tilings, phase predicate, maximum metatile
  length, and integer-indexed circular tiling count.
- `Finpartition.card_circularTilings_eq_sum_first`,
  `Finpartition.card_circularTilings_eq_inPhase_add`,
  `Finpartition.circularTilingCount_eq_sum_first`,
  `Finpartition.circularTilingCount_eq_inPhase_add`,
  `Finpartition.circularTilingCount_recurrence`: first-metatile, phase-split, and general circular
  metatile recurrences over `ℤ`.
- `Finpartition.circularTilingCount_bool_one_two`,
  `Finpartition.exists_mem_circularTilings_isInPhase`,
  `Finpartition.exists_mem_circularTilings_not_isInPhase`: Lucas specialization and non-vacuity
  witnesses for `IsInPhase`.
- `Finpartition.circularTilingsByCount`, `Finpartition.circularTilingByCount`,
  `Finpartition.circularTilingByCount_eq_sum_first`,
  `Finpartition.circularTilingByCount_recurrence`: tile-count-indexed circular metatile tilings
  and their linear recurrence over `ℤ`.

## References

* Michael A. Allen, Kenneth Edwards, *Tiling circular $n$-boards with squares and (1,1)-fences*,
  arXiv:2610.39599 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finpartition

private lemma length_le_sum_map {ι : Type*} {len : ι → ℕ} (hlen : ∀ i, 0 < len i) :
    ∀ w : List ι, w.length ≤ (w.map len).sum
  | [] => le_rfl
  | i :: t => by
    have := hlen i
    have := length_le_sum_map hlen t
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-! ### Typed Linear Board Words and Counts -/

section TypedBoardWords

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of typed words `w : List ι` of length at most `n` whose mapped length sum
`(w.map len).sum` equals `n`. When `∀ i, 0 < len i`, the length bound holds automatically, so
`typedBoardWords len n` contains every word with `(w.map len).sum = n`. -/
def typedBoardWords (len : ι → ℕ) (n : ℕ) : Finset (List ι) :=
  ((Finset.range (n + 1)).biUnion fun k ↦
    (Finset.univ : Finset (Fin k → ι)).image List.ofFn).filter fun w ↦ (w.map len).sum = n

/-- Definitional unfolding of `Finpartition.typedBoardWords`. -/
theorem typedBoardWords_def (len : ι → ℕ) (n : ℕ) :
    typedBoardWords len n =
      ((Finset.range (n + 1)).biUnion fun k ↦
        (Finset.univ : Finset (Fin k → ι)).image List.ofFn).filter fun w ↦ (w.map len).sum = n :=
  by rfl

/-- Unconditional membership characterization for `Finpartition.typedBoardWords`. -/
theorem mem_typedBoardWords_iff_length_le {len : ι → ℕ} {n : ℕ} {w : List ι} :
    w ∈ typedBoardWords len n ↔ w.length ≤ n ∧ (w.map len).sum = n := by
  simp only [typedBoardWords, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨k, hk, f, hf⟩, hsum⟩ ↦ ⟨?_, hsum⟩, fun ⟨hlen, hsum⟩ ↦ ⟨?_, hsum⟩⟩
  · subst hf; simp only [List.length_ofFn]; omega
  · exact ⟨w.length, Nat.lt_succ_of_le hlen, fun j ↦ w[j], List.ofFn_getElem⟩

/-- Under positive metatile lengths `∀ i, 0 < len i`, a word belongs to `typedBoardWords len n`
if and only if `(w.map len).sum = n`. -/
@[simp, grind =]
theorem mem_typedBoardWords {len : ι → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ} {w : List ι} :
    w ∈ typedBoardWords len n ↔ (w.map len).sum = n := by
  rw [mem_typedBoardWords_iff_length_le]
  exact ⟨fun h ↦ h.2, fun hsum ↦ ⟨hsum ▸ length_le_sum_map hlen w, hsum⟩⟩

/-- The empty board has only the empty typed word `[]`. -/
@[simp]
theorem typedBoardWords_zero (len : ι → ℕ) : typedBoardWords len 0 = {[]} := by
  ext w
  simp only [mem_typedBoardWords_iff_length_le, Finset.mem_singleton, Nat.le_zero,
    List.length_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- There is a unique typed word for the empty board. -/
theorem card_typedBoardWords_zero (len : ι → ℕ) : #(typedBoardWords len 0) = 1 := by
  rw [typedBoardWords_zero, Finset.card_singleton]

/-- Prepending a metatile `i` to `w` lies in `typedBoardWords len n` iff `len i ≤ n` and
`w ∈ typedBoardWords len (n - len i)`. -/
theorem cons_mem_typedBoardWords_iff {len : ι → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ}
    {i : ι} {w : List ι} :
    i :: w ∈ typedBoardWords len n ↔ len i ≤ n ∧ w ∈ typedBoardWords len (n - len i) := by
  simp only [mem_typedBoardWords hlen, List.map_cons, List.sum_cons]; omega

/-- First-metatile decomposition of `#(typedBoardWords len n)` for `1 ≤ n`. -/
theorem card_typedBoardWords_eq_sum {len : ι → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ} (hn : 1 ≤ n) :
    #(typedBoardWords len n) =
      ∑ i ∈ Finset.univ.filter fun i : ι ↦ len i ≤ n, #(typedBoardWords len (n - len i)) := by
  have hbiUnion :
      typedBoardWords len n =
        (Finset.univ.filter fun i : ι ↦ len i ≤ n).biUnion fun i ↦
          (typedBoardWords len (n - len i)).image (List.cons i) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hw ↦ ?_, fun ⟨i, hle, t, ht, hw⟩ ↦
      hw ▸ (cons_mem_typedBoardWords_iff hlen).mpr ⟨hle, ht⟩⟩
    cases w with
    | nil => have := (mem_typedBoardWords hlen).mp hw; simp at this; omega
    | cons i t =>
      rcases (cons_mem_typedBoardWords_iff hlen).mp hw with ⟨hle, ht⟩
      exact ⟨i, hle, t, ht, rfl⟩
  rw [hbiUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
  · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨_, _, hEq⟩
    exact hne (List.cons.inj hEq).1.symm

/-- Integer-indexed typed linear board tiling count: `#(typedBoardWords len m.toNat)` for `0 ≤ m`
and `0` for `m < 0`. -/
def typedBoardCount (len : ι → ℕ) (m : ℤ) : ℕ :=
  if 0 ≤ m then #(typedBoardWords len m.toNat) else 0

/-- Definitional unfolding of `Finpartition.typedBoardCount`. -/
theorem typedBoardCount_def (len : ι → ℕ) (m : ℤ) :
    typedBoardCount len m = if 0 ≤ m then #(typedBoardWords len m.toNat) else 0 := by rfl

@[simp, grind =]
theorem typedBoardCount_ofNat (len : ι → ℕ) (n : ℕ) :
    typedBoardCount len n = #(typedBoardWords len n) := by simp [typedBoardCount]

/-- `typedBoardCount len m` vanishes for every negative integer `m`. -/
theorem typedBoardCount_of_neg (len : ι → ℕ) {m : ℤ} (hm : m < 0) :
    typedBoardCount len m = 0 := by simp [typedBoardCount, not_le.mpr hm]

/-- The empty board has exactly one typed linear tiling. -/
@[simp, grind =]
theorem typedBoardCount_zero (len : ι → ℕ) : typedBoardCount len 0 = 1 := by simp [typedBoardCount]

/-- Linear recurrence for `typedBoardCount` valid for every integer `m : ℤ`. -/
theorem typedBoardCount_recurrence {len : ι → ℕ} (hlen : ∀ i, 0 < len i) (m : ℤ) :
    typedBoardCount len m =
      (if m = 0 then 1 else 0) + ∑ i : ι, typedBoardCount len (m - len i) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hsum : ∑ i : ι, typedBoardCount len (m - len i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ typedBoardCount_of_neg len (by omega)
    rw [typedBoardCount_of_neg len hm, hsum]; simp [ne_of_lt hm]
  · have hsum : ∑ i : ι, typedBoardCount len (0 - len i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ typedBoardCount_of_neg len (by have := hlen i; omega)
    rw [typedBoardCount_zero, hsum]; simp
  · set n : ℕ := m.toNat with hn_def
    have hmn : (n : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm)
    have hn1 : 1 ≤ n := by omega
    have hne : (n : ℤ) ≠ 0 := by omega
    rw [← hmn, typedBoardCount_ofNat, card_typedBoardWords_eq_sum hlen hn1,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ len i ≤ n)]
    have hneg :
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ len i ≤ n), typedBoardCount len (n - len i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        typedBoardCount_of_neg len (by have := not_le.mp (Finset.mem_filter.mp hi).2; omega)
    rw [hneg, add_zero]; simp only [hne, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : len i ≤ n := (Finset.mem_filter.mp hi).2
    rw [show (n : ℤ) - (len i : ℤ) = ((n - len i : ℕ) : ℤ) by omega, typedBoardCount_ofNat]

/-- When `len : ι → ℕ` is positive and injective, mapping by `len` bijects `typedBoardWords len n`
onto `boardWords (Set.range len) n`. -/
theorem card_typedBoardWords_eq_card_boardWords {len : ι → ℕ} (hlen : ∀ i, 0 < len i)
    (hinj : Function.Injective len) (n : ℕ) :
    #(typedBoardWords len n) = #(boardWords (Set.range len) n) := by
  refine Finset.card_bij (fun w _ ↦ w.map len) ?_
    (fun _ _ _ _ h ↦ List.map_injective_iff.mpr hinj h) ?_
  · intro w hw
    refine mem_boardWords.mpr ⟨(mem_typedBoardWords hlen).mp hw, fun l hl ↦ ?_⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    exact ⟨hlen i, ⟨i, rfl⟩⟩
  · intro u hu
    rcases mem_boardWords.mp hu with ⟨hsum, hmem⟩
    have hex : ∀ l : List ℕ, (∀ x ∈ l, x ∈ Set.range len) → ∃ w : List ι, w.map len = l := by
      intro l; induction l with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons a t ih =>
        intro ht
        rcases ht a List.mem_cons_self with ⟨i, hi⟩
        rcases ih (fun x hx ↦ ht x (List.mem_cons_of_mem a hx)) with ⟨w, hw⟩
        exact ⟨i :: w, by simp [hi, hw]⟩
    rcases hex u (fun x hx ↦ (hmem x hx).2) with ⟨w, hw⟩
    exact ⟨w, (mem_typedBoardWords hlen).mpr (hw ▸ hsum), hw⟩

/-- When `len : ι → ℕ` is positive and injective, `#(typedBoardWords len n)` equals the number of
untyped `(Set.range len)`-board tilings `#(boardTilings (Set.range len) n)`. -/
theorem card_typedBoardWords_eq_card_boardTilings {len : ι → ℕ} (hlen : ∀ i, 0 < len i)
    (hinj : Function.Injective len) (n : ℕ) :
    #(typedBoardWords len n) = #(boardTilings (Set.range len) n) := by
  rw [card_typedBoardWords_eq_card_boardWords hlen hinj, card_boardTilings_eq_card_boardWords]

/-- When `len : ι → ℕ` is positive and injective, `typedBoardCount len` coincides with
`boardTilingCount (Set.range len)` on all integers `m : ℤ`. -/
theorem typedBoardCount_eq_boardTilingCount {len : ι → ℕ} (hlen : ∀ i, 0 < len i)
    (hinj : Function.Injective len) (m : ℤ) :
    typedBoardCount len m = boardTilingCount (Set.range len) m := by
  rw [typedBoardCount_def, boardTilingCount_def]
  split_ifs
  · exact card_typedBoardWords_eq_card_boardTilings hlen hinj m.toNat
  · rfl

/-- For the two-type metatile system of lengths `1` and `2`, the typed linear board tiling count
equals `Nat.fib (n + 1)`. -/
theorem typedBoardCount_bool_one_two (n : ℕ) :
    typedBoardCount (fun b : Bool ↦ if b then 2 else 1) n = Nat.fib (n + 1) := by
  have hlen : ∀ b : Bool, 0 < (if b then 2 else 1) := by decide
  have hinj : Function.Injective (fun b : Bool ↦ if b then 2 else 1) := by decide
  have hrange : Set.range (fun b : Bool ↦ if b then 2 else 1) = ({1, 2} : Set ℕ) := by
    ext k
    simp only [Set.mem_range, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  rw [typedBoardCount_eq_boardTilingCount hlen hinj, hrange, boardTilingCount_one_two]

end TypedBoardWords

private lemma mem_biUnion_cons_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (phase : ι → ℕ) {weight : ι → ℕ} (hweight : ∀ i, 0 < weight i) {n : ℕ} {w : List ι} {p : ℕ} :
    (w, p) ∈ ((Finset.univ.filter fun i : ι ↦ weight i ≤ n).biUnion fun i ↦
        (typedBoardWords weight (n - weight i)).biUnion fun rest ↦
          (Finset.range (phase i)).image fun q ↦ (i :: rest, q)) ↔
      ∃ i rest, w = i :: rest ∧ (w.map weight).sum = n ∧ p < phase i := by
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hle, rest, hrest, p', hp', hw, hp⟩
    rw [mem_typedBoardWords hweight] at hrest
    exact ⟨i, rest, hw.symm, by rw [← hw, List.map_cons, List.sum_cons, hrest]; omega, hp ▸ hp'⟩
  · rintro ⟨i, rest, rfl, hsum, hp⟩
    simp only [List.map_cons, List.sum_cons] at hsum
    exact ⟨i, by omega, rest, (mem_typedBoardWords hweight).mpr (by omega), p, hp, rfl, rfl⟩

private lemma card_biUnion_cons_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (phase weight : ι → ℕ) (n : ℕ) :
    #((Finset.univ.filter fun i : ι ↦ weight i ≤ n).biUnion fun i ↦
        (typedBoardWords weight (n - weight i)).biUnion fun rest ↦
          (Finset.range (phase i)).image fun p ↦ (i :: rest, p)) =
      ∑ i : ι, phase i * typedBoardCount weight (n - weight i) := by
  rw [Finset.card_biUnion]
  · trans ∑ i ∈ Finset.univ.filter fun i : ι ↦ weight i ≤ n,
        phase i * #(typedBoardWords weight (n - weight i))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion]
      · have hcard :
            ∑ rest ∈ typedBoardWords weight (n - weight i),
                #((Finset.range (phase i)).image fun p ↦ (i :: rest, p)) =
              ∑ _rest ∈ typedBoardWords weight (n - weight i), phase i :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_range]
        rw [hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨_, _, hEq⟩
        exact hne (List.cons.inj (Prod.mk.inj hEq).1).2.symm
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ weight i ≤ n)]
      have hneg :
          ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ weight i ≤ n),
            phase i * typedBoardCount weight (n - weight i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have := not_le.mp (Finset.mem_filter.mp hi).2
          rw [typedBoardCount_of_neg weight (by omega), mul_zero]
      rw [hneg, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := (Finset.mem_filter.mp hi).2
      rw [show (n : ℤ) - (weight i : ℤ) = ((n - weight i : ℕ) : ℤ) by omega, typedBoardCount_ofNat]
  · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_biUnion.mp ht₁ with ⟨_, _, ht₁'⟩
    rcases Finset.mem_image.mp ht₁' with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp ht₂ with ⟨_, _, ht₂'⟩
    rcases Finset.mem_image.mp ht₂' with ⟨_, _, hEq⟩
    exact hne (List.cons.inj (Prod.mk.inj hEq).1).1.symm

/-! ### Circular Metatile Tilings (Bracelets) -/

section CircularPhaseAndMax

/-- A circular metatile tiling `(w, p)` is *in phase* if its phase offset `p` is `0`, meaning the
join of the circular board lies on the boundary between the final and first metatiles. -/
def IsInPhase {ι : Type*} (t : List ι × ℕ) : Prop :=
  t.2 = 0

/-- Definitional unfolding of `Finpartition.IsInPhase`. -/
theorem isInPhase_def {ι : Type*} (t : List ι × ℕ) : IsInPhase t = (t.2 = 0) := by rfl

@[simp, grind =]
theorem isInPhase_iff {ι : Type*} {t : List ι × ℕ} : IsInPhase t ↔ t.2 = 0 := Iff.rfl

/-- Decidability of `Finpartition.IsInPhase`. -/
instance instDecidablePredIsInPhase {ι : Type*} : DecidablePred (@IsInPhase ι) := fun t ↦
  inferInstanceAs (Decidable (t.2 = 0))

/-- The maximum length among all metatile types in a finite index type `ι`. -/
def maxMetatileLen {ι : Type*} [Fintype ι] (len : ι → ℕ) : ℕ :=
  Finset.univ.sup len

/-- Definitional unfolding of `Finpartition.maxMetatileLen`. -/
theorem maxMetatileLen_def {ι : Type*} [Fintype ι] (len : ι → ℕ) :
    maxMetatileLen len = Finset.univ.sup len := by rfl

/-- Every metatile length is bounded above by `maxMetatileLen len`. -/
theorem le_maxMetatileLen {ι : Type*} [Fintype ι] (len : ι → ℕ) (i : ι) :
    len i ≤ maxMetatileLen len :=
  Finset.le_sup (f := len) (Finset.mem_univ i)

/-- If `ι` is nonempty and every metatile has positive length, then `1 ≤ maxMetatileLen len`. -/
theorem one_le_maxMetatileLen {ι : Type*} [Fintype ι] [Nonempty ι] {len : ι → ℕ}
    (hlen : ∀ i, 0 < len i) : 1 ≤ maxMetatileLen len := by
  rcases ‹Nonempty ι› with ⟨i⟩
  exact le_trans (hlen i) (le_maxMetatileLen len i)

end CircularPhaseAndMax

section CircularTilings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of nonempty circular `n`-board tilings (bracelets) by metatile types `ι` with
lengths `len : ι → ℕ`. An element `(i :: rest, p)` represents a circular board whose first
metatile (covering cell `1`) has type `i` placed at phase offset `p < len i`, followed clockwise
by the linear metatile word `rest` covering the remaining `n - len i` cells. -/
def circularTilings (len : ι → ℕ) (n : ℕ) : Finset (List ι × ℕ) :=
  (Finset.univ.filter fun i : ι ↦ len i ≤ n).biUnion fun i ↦
    (typedBoardWords len (n - len i)).biUnion fun rest ↦
      (Finset.range (len i)).image fun p ↦ (i :: rest, p)

/-- Definitional unfolding of `Finpartition.circularTilings`. -/
theorem circularTilings_def (len : ι → ℕ) (n : ℕ) :
    circularTilings len n =
      (Finset.univ.filter fun i : ι ↦ len i ≤ n).biUnion fun i ↦
        (typedBoardWords len (n - len i)).biUnion fun rest ↦
          (Finset.range (len i)).image fun p ↦ (i :: rest, p) := by rfl

/-- Under positive metatile lengths, `(w, p)` belongs to `circularTilings len n` iff
`w = i :: rest` for some `i : ι` and `rest : List ι` with `(w.map len).sum = n` and `p < len i`. -/
@[simp, grind =]
theorem mem_circularTilings {len : ι → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ} {w : List ι} {p : ℕ} :
    (w, p) ∈ circularTilings len n ↔
      ∃ i rest, w = i :: rest ∧ (w.map len).sum = n ∧ p < len i :=
  mem_biUnion_cons_range len hlen

/-- Cons-form membership characterization for `Finpartition.circularTilings`. -/
theorem cons_mem_circularTilings_iff {len : ι → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ}
    {i : ι} {rest : List ι} {p : ℕ} :
    (i :: rest, p) ∈ circularTilings len n ↔
      len i + (rest.map len).sum = n ∧ p < len i := by
  rw [mem_circularTilings hlen]
  refine ⟨?_, fun ⟨hsum, hp⟩ ↦ ⟨i, rest, rfl, by simpa using hsum, hp⟩⟩
  rintro ⟨_, _, hEq, hsum, hp⟩
  rcases List.cons.inj hEq with ⟨rfl, rfl⟩
  exact ⟨by simpa using hsum, hp⟩

/-- There are no nonempty circular `0`-board tilings. -/
@[simp]
theorem circularTilings_zero (len : ι → ℕ) : circularTilings len 0 = ∅ := by
  ext ⟨w, p⟩
  simp only [circularTilings, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range, Finset.notMem_empty, iff_false]
  rintro ⟨i, hle, _, _, p', hp', _⟩; omega

/-- First-metatile decomposition of `#(circularTilings len n)`: conditioning on the first metatile
`i` and its `len i` phase offsets yields `∑ i : ι, len i * typedBoardCount len (n - len i)`. -/
theorem card_circularTilings_eq_sum_first (len : ι → ℕ) (n : ℕ) :
    #(circularTilings len n) = ∑ i : ι, len i * typedBoardCount len (n - len i) :=
  card_biUnion_cons_range len len n

/-- For `1 ≤ n`, the in-phase circular `n`-board tilings are in bijection with
`typedBoardWords len n`. -/
theorem card_filter_isInPhase_circularTilings {len : ι → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ}
    (hn : 1 ≤ n) :
    #((circularTilings len n).filter IsInPhase) = #(typedBoardWords len n) := by
  refine Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_
  · rintro ⟨w, p⟩ ht
    rcases (mem_circularTilings hlen).mp (Finset.mem_filter.mp ht).1 with ⟨_, _, _, hsum, _⟩
    exact (mem_typedBoardWords hlen).mpr hsum
  · rintro ⟨w₁, p₁⟩ ht₁ ⟨w₂, p₂⟩ ht₂ hw
    exact Prod.ext hw ((isInPhase_iff.mp (Finset.mem_filter.mp ht₁).2).trans
      (isInPhase_iff.mp (Finset.mem_filter.mp ht₂).2).symm)
  · intro w hw
    cases w with
    | nil => have := (mem_typedBoardWords hlen).mp hw; simp at this; omega
    | cons i rest =>
      exact ⟨(i :: rest, 0), Finset.mem_filter.mpr
        ⟨(mem_circularTilings hlen).mpr ⟨i, rest, rfl, (mem_typedBoardWords hlen).mp hw, hlen i⟩,
          rfl⟩, rfl⟩

/-- For `1 ≤ n`, conditioning on whether a circular `n`-board tiling is in phase or out of phase
splits `#(circularTilings len n)` as
`typedBoardCount len n + ∑ i, (len i - 1) * typedBoardCount len (n - len i)`. -/
theorem card_circularTilings_eq_inPhase_add {len : ι → ℕ} (hlen : ∀ i, 0 < len i) {n : ℕ}
    (hn : 1 ≤ n) :
    #(circularTilings len n) =
      typedBoardCount len n + ∑ i : ι, (len i - 1) * typedBoardCount len (n - len i) := by
  rw [card_circularTilings_eq_sum_first]
  have hsplit :
      ∑ i : ι, len i * typedBoardCount len (n - len i) =
        ∑ i : ι, typedBoardCount len (n - len i) +
          ∑ i : ι, (len i - 1) * typedBoardCount len (n - len i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi : len i = 1 + (len i - 1) := by have := hlen i; omega
      (conv_lhs => enter [1]; rw [hi]); rw [add_mul, one_mul]
  rw [hsplit]
  have hrec := typedBoardCount_recurrence hlen (n : ℤ)
  have hne : (n : ℤ) ≠ 0 := by omega
  simp only [hne, ↓reduceIte, zero_add] at hrec; rw [← hrec]

/-- The out-of-phase circular `n`-board tilings have cardinality
`∑ i : ι, (len i - 1) * typedBoardCount len (n - len i)`. -/
theorem card_filter_not_isInPhase_circularTilings {len : ι → ℕ} (hlen : ∀ i, 0 < len i) (n : ℕ) :
    #((circularTilings len n).filter fun t ↦ ¬ IsInPhase t) =
      ∑ i : ι, (len i - 1) * typedBoardCount len (n - len i) := by
  by_cases hn : n = 0
  · subst hn
    have hsum : ∑ i : ι, (len i - 1) * typedBoardCount len ((0 : ℕ) - len i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Nat.cast_zero, typedBoardCount_of_neg len (by have := hlen i; omega), mul_zero]
    rw [circularTilings_zero, Finset.filter_empty, Finset.card_empty, hsum]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hpart :
        #((circularTilings len n).filter IsInPhase) +
          #((circularTilings len n).filter fun t ↦ ¬ IsInPhase t) = #(circularTilings len n) := by
      simpa only [Finset.card_eq_sum_ones] using
        Finset.sum_filter_add_sum_filter_not (circularTilings len n) IsInPhase (fun _ ↦ 1)
    rw [card_filter_isInPhase_circularTilings hlen hn1, ← typedBoardCount_ofNat,
      card_circularTilings_eq_inPhase_add hlen hn1] at hpart
    omega

/-- Integer-indexed circular metatile board tiling count: `maxMetatileLen len` at `0`,
`#(circularTilings len m.toNat)` for `0 < m`, and `0` for `m < 0`. -/
def circularTilingCount (len : ι → ℕ) (m : ℤ) : ℕ :=
  if m = 0 then maxMetatileLen len else if 0 < m then #(circularTilings len m.toNat) else 0

/-- Definitional unfolding of `Finpartition.circularTilingCount`. -/
theorem circularTilingCount_def (len : ι → ℕ) (m : ℤ) :
    circularTilingCount len m =
      if m = 0 then maxMetatileLen len
      else if 0 < m then #(circularTilings len m.toNat)
      else 0 := by rfl

/-- At `m = 0`, the circular tiling count equals the maximum number of phases
`maxMetatileLen len`. -/
@[simp, grind =]
theorem circularTilingCount_zero (len : ι → ℕ) :
    circularTilingCount len 0 = maxMetatileLen len := by simp [circularTilingCount]

/-- For every positive integer `m`, `circularTilingCount len m = #(circularTilings len m.toNat)`. -/
theorem circularTilingCount_of_pos (len : ι → ℕ) {m : ℤ} (hm : 0 < m) :
    circularTilingCount len m = #(circularTilings len m.toNat) := by
  simp [circularTilingCount, ne_of_gt hm, hm]

/-- For every positive natural number `n`,
`circularTilingCount len n = #(circularTilings len n)`. -/
theorem circularTilingCount_ofNat_pos (len : ι → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    circularTilingCount len n = #(circularTilings len n) := by
  rw [circularTilingCount_of_pos len (by omega), Int.toNat_natCast]

/-- `circularTilingCount len m` vanishes for every negative integer `m`. -/
theorem circularTilingCount_of_neg (len : ι → ℕ) {m : ℤ} (hm : m < 0) :
    circularTilingCount len m = 0 := by
  simp [circularTilingCount, ne_of_lt hm, not_lt.mpr (le_of_lt hm)]

/-- First-metatile decomposition of `circularTilingCount len n` valid for every integer `n : ℤ`. -/
theorem circularTilingCount_eq_sum_first {len : ι → ℕ} (hlen : ∀ i, 0 < len i) (n : ℤ) :
    circularTilingCount len n =
      (if n = 0 then maxMetatileLen len else 0) +
        ∑ i : ι, len i * typedBoardCount len (n - len i) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hsum : ∑ i : ι, len i * typedBoardCount len (n - len i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [typedBoardCount_of_neg len (by omega), mul_zero]
    rw [circularTilingCount_of_neg len hn, hsum]; simp [ne_of_lt hn]
  · have hsum : ∑ i : ι, len i * typedBoardCount len (0 - len i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [typedBoardCount_of_neg len (by have := hlen i; omega), mul_zero]
    rw [circularTilingCount_zero, hsum]; simp
  · set k : ℕ := n.toNat with hk_def
    have hkn : (k : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn)
    rw [circularTilingCount_of_pos len hn, ← hk_def, card_circularTilings_eq_sum_first, hkn]
    simp [ne_of_gt hn]

/-- In-phase / out-of-phase decomposition of `circularTilingCount len n` valid for every integer
`n : ℤ` when `ι` is nonempty. -/
theorem circularTilingCount_eq_inPhase_add [Nonempty ι] {len : ι → ℕ} (hlen : ∀ i, 0 < len i)
    (n : ℤ) :
    circularTilingCount len n =
      (if n = 0 then maxMetatileLen len - 1 else 0) + typedBoardCount len n +
        ∑ i : ι, (len i - 1) * typedBoardCount len (n - len i) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hsum : ∑ i : ι, (len i - 1) * typedBoardCount len (n - len i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [typedBoardCount_of_neg len (by omega), mul_zero]
    rw [circularTilingCount_of_neg len hn, typedBoardCount_of_neg len hn, hsum]; simp [ne_of_lt hn]
  · have hsum : ∑ i : ι, (len i - 1) * typedBoardCount len (0 - len i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [typedBoardCount_of_neg len (by have := hlen i; omega), mul_zero]
    rw [circularTilingCount_zero, typedBoardCount_zero, hsum]
    simp [Nat.sub_add_cancel (one_le_maxMetatileLen hlen)]
  · set k : ℕ := n.toNat with hk_def
    have hkn : (k : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn)
    rw [circularTilingCount_of_pos len hn, ← hk_def,
      card_circularTilings_eq_inPhase_add hlen (by omega), hkn]
    simp [ne_of_gt hn]

/-- **General circular metatile recurrence.** For any finite metatile system with positive lengths
`len : ι → ℕ` and any integer `n : ℤ`, `circularTilingCount len n` satisfies the linear recurrence
with boundary impulses at `0` and at each metatile length `len i`. -/
theorem circularTilingCount_recurrence {len : ι → ℕ} (hlen : ∀ i, 0 < len i) (n : ℤ) :
    (circularTilingCount len n : ℤ) =
      (if n = 0 then (maxMetatileLen len : ℤ) else 0) +
        ∑ i : ι, (if n = (len i : ℤ) then (len i : ℤ) - (maxMetatileLen len : ℤ) else 0) +
        ∑ i : ι, (circularTilingCount len (n - len i) : ℤ) := by
  have hsum_rec :
      ∑ i : ι, (circularTilingCount len (n - len i) : ℤ) =
        ∑ i : ι, (if n = (len i : ℤ) then (maxMetatileLen len : ℤ) else 0) +
          ∑ j : ι, (len j : ℤ) *
            ((typedBoardCount len (n - len j) : ℤ) - (if n = (len j : ℤ) then 1 else 0)) := by
    calc
      ∑ i : ι, (circularTilingCount len (n - len i) : ℤ)
          = ∑ i : ι, ((if n - (len i : ℤ) = 0 then (maxMetatileLen len : ℤ) else 0) +
              ∑ j : ι, (len j : ℤ) * (typedBoardCount len (n - len i - len j) : ℤ)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              have hi := congrArg (Nat.cast (R := ℤ))
                (circularTilingCount_eq_sum_first hlen (n - len i))
              push_cast at hi; exact hi
      _ = ∑ i : ι, (if n = (len i : ℤ) then (maxMetatileLen len : ℤ) else 0) +
            ∑ i : ι, ∑ j : ι, (len j : ℤ) * (typedBoardCount len (n - len i - len j) : ℤ) := by
          rw [Finset.sum_add_distrib]
          exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by simp only [sub_eq_zero])
      _ = ∑ i : ι, (if n = (len i : ℤ) then (maxMetatileLen len : ℤ) else 0) +
            ∑ j : ι, (len j : ℤ) *
              ∑ i : ι, (typedBoardCount len ((n - len j) - len i) : ℤ) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [show n - (len i : ℤ) - (len j : ℤ) = (n - (len j : ℤ)) - (len i : ℤ) by ring]
      _ = ∑ i : ι, (if n = (len i : ℤ) then (maxMetatileLen len : ℤ) else 0) +
            ∑ j : ι, (len j : ℤ) *
              ((typedBoardCount len (n - len j) : ℤ) - (if n = (len j : ℤ) then 1 else 0)) := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := congrArg (Nat.cast (R := ℤ)) (typedBoardCount_recurrence hlen (n - len j))
          push_cast at hj; simp only [sub_eq_zero] at hj
          rw [show ∑ i : ι, (typedBoardCount len ((n - len j) - len i) : ℤ) =
            (typedBoardCount len (n - len j) : ℤ) - (if n = (len j : ℤ) then 1 else 0) by omega]
  have hfirst := congrArg (Nat.cast (R := ℤ)) (circularTilingCount_eq_sum_first hlen n)
  push_cast at hfirst
  have hcomb :
      ∑ i : ι, (if n = (len i : ℤ) then (len i : ℤ) - (maxMetatileLen len : ℤ) else 0) +
        (∑ i : ι, (if n = (len i : ℤ) then (maxMetatileLen len : ℤ) else 0) +
          ∑ j : ι, (len j : ℤ) *
            ((typedBoardCount len (n - len j) : ℤ) - (if n = (len j : ℤ) then 1 else 0))) =
        ∑ i : ι, (len i : ℤ) * (typedBoardCount len (n - len i) : ℤ) := by
    rw [← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hfirst, hsum_rec, add_assoc, hcomb]

end CircularTilings

/-! ### Lucas Specialization and Non-Vacuity / Sharpness Witnesses -/

section LucasAndWitnesses

/-- For the square-and-domino metatile system (`len false = 1`, `len true = 2`), the circular
`n`-board tiling count equals the `n`-th Lucas number `Nat.lucas n`. -/
theorem circularTilingCount_bool_one_two (n : ℕ) :
    circularTilingCount (fun b : Bool ↦ if b then 2 else 1) n = Nat.lucas n := by
  let len : Bool → ℕ := fun b ↦ if b then 2 else 1
  have hlen : ∀ b : Bool, 0 < len b := by decide
  have hmax : maxMetatileLen len = 2 := by decide
  change circularTilingCount len n = Nat.lucas n
  induction n using Nat.twoStepInduction with
  | zero => simp [len, hmax]
  | one =>
    have h1 := circularTilingCount_eq_sum_first hlen (1 : ℤ)
    rw [Fintype.sum_bool] at h1
    rw [typedBoardCount_of_neg len (show (1 : ℤ) - (len true : ℤ) < 0 by decide),
      show (1 : ℤ) - (len false : ℤ) = 0 by decide, typedBoardCount_zero] at h1
    simpa [len] using h1
  | more k ih₀ ih₁ =>
    have hrec := circularTilingCount_recurrence hlen ((k + 2 : ℕ) : ℤ)
    rw [hmax, Fintype.sum_bool, Fintype.sum_bool] at hrec
    have hlt : (len true : ℤ) = 2 := rfl
    have hlf : (len false : ℤ) = 1 := rfl
    have hne0 : ((k + 2 : ℕ) : ℤ) ≠ 0 := by omega
    have hne1 : ((k + 2 : ℕ) : ℤ) ≠ 1 := by omega
    have hsub1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    have hsub2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [hlt, hlf, hsub1, hsub2] at hrec
    simp only [hne0, hne1, ↓reduceIte, Nat.cast_ofNat, sub_self, ite_self, zero_add] at hrec
    have hnat :
        circularTilingCount len ((k + 2 : ℕ) : ℤ) =
          circularTilingCount len (k : ℤ) + circularTilingCount len ((k + 1 : ℕ) : ℤ) := by
      omega
    rw [hnat, ih₀, ih₁, Nat.lucas_add_two]

/-- Positive non-vacuity witness for `Finpartition.IsInPhase` on a nontrivial metatile type:
the in-phase single-domino circular `2`-board tiling. -/
theorem exists_mem_circularTilings_isInPhase :
    ∃ t ∈ circularTilings (fun b : Bool ↦ if b then 2 else 1) 2, IsInPhase t := by
  have hlen : ∀ b : Bool, 0 < (if b then 2 else 1) := by decide
  exact ⟨([true], 0), (mem_circularTilings hlen).mpr ⟨true, [], rfl, rfl, by decide⟩, rfl⟩

/-- Negative non-tautology witness for `Finpartition.IsInPhase` on a nontrivial metatile type:
the out-of-phase single-domino circular `2`-board tiling. -/
theorem exists_mem_circularTilings_not_isInPhase :
    ∃ t ∈ circularTilings (fun b : Bool ↦ if b then 2 else 1) 2, ¬ IsInPhase t := by
  have hlen : ∀ b : Bool, 0 < (if b then 2 else 1) := by decide
  exact ⟨([true], 1), (mem_circularTilings hlen).mpr ⟨true, [], rfl, rfl, by decide⟩, by simp⟩

/-- Sharpness witness for `[Nonempty ι]` in `circularTilingCount_eq_inPhase_add`: on `ι = Empty`
at `n = 0`, the left-hand side is `0` while the right-hand side is `1`. -/
theorem not_circularTilingCount_eq_inPhase_add_empty :
    circularTilingCount (Empty.elim : Empty → ℕ) 0 ≠
      (if (0 : ℤ) = 0 then maxMetatileLen (Empty.elim : Empty → ℕ) - 1 else 0) +
        typedBoardCount (Empty.elim : Empty → ℕ) 0 +
        ∑ i : Empty,
          (Empty.elim i - 1) * typedBoardCount (Empty.elim : Empty → ℕ) (0 - Empty.elim i) := by
  simp [maxMetatileLen]

end LucasAndWitnesses

/-! ### Tile-Count-Indexed Circular Metatile Tilings -/

section CircularTilingsByCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of nonempty circular metatile tilings containing exactly `k` underlying tiles,
where metatile type `i : ι` has board length `len i` (hence `len i` placement phases) and
comprises `tiles i` underlying tiles. -/
def circularTilingsByCount (len tiles : ι → ℕ) (k : ℕ) : Finset (List ι × ℕ) :=
  (Finset.univ.filter fun i : ι ↦ tiles i ≤ k).biUnion fun i ↦
    (typedBoardWords tiles (k - tiles i)).biUnion fun rest ↦
      (Finset.range (len i)).image fun p ↦ (i :: rest, p)

/-- Definitional unfolding of `Finpartition.circularTilingsByCount`. -/
theorem circularTilingsByCount_def (len tiles : ι → ℕ) (k : ℕ) :
    circularTilingsByCount len tiles k =
      (Finset.univ.filter fun i : ι ↦ tiles i ≤ k).biUnion fun i ↦
        (typedBoardWords tiles (k - tiles i)).biUnion fun rest ↦
          (Finset.range (len i)).image fun p ↦ (i :: rest, p) := by rfl

/-- Under positive tile counts `∀ i, 0 < tiles i`, `(w, p)` belongs to
`circularTilingsByCount len tiles k` iff `w = i :: rest` with `(w.map tiles).sum = k` and
`p < len i`. -/
@[simp, grind =]
theorem mem_circularTilingsByCount {len tiles : ι → ℕ} (htiles : ∀ i, 0 < tiles i) {k : ℕ}
    {w : List ι} {p : ℕ} :
    (w, p) ∈ circularTilingsByCount len tiles k ↔
      ∃ i rest, w = i :: rest ∧ (w.map tiles).sum = k ∧ p < len i :=
  mem_biUnion_cons_range len htiles

/-- When every metatile contains at least one tile, no circular tiling has `0` tiles. -/
@[simp]
theorem circularTilingsByCount_zero {len tiles : ι → ℕ} (htiles : ∀ i, 0 < tiles i) :
    circularTilingsByCount len tiles 0 = ∅ := by
  ext ⟨w, p⟩
  simp only [mem_circularTilingsByCount htiles, Finset.notMem_empty, iff_false]
  rintro ⟨i, _, rfl, hsum, _⟩
  have := htiles i
  simp only [List.map_cons, List.sum_cons] at hsum; omega

/-- First-metatile decomposition of `#(circularTilingsByCount len tiles k)`. -/
theorem card_circularTilingsByCount_eq_sum_first (len tiles : ι → ℕ) (k : ℕ) :
    #(circularTilingsByCount len tiles k) =
      ∑ i : ι, len i * typedBoardCount tiles (k - tiles i) :=
  card_biUnion_cons_range len tiles k

/-- Integer-indexed tile-count circular board tiling count:
`#(circularTilingsByCount len tiles m.toNat)` for `0 < m` and `0` for `m ≤ 0`. -/
def circularTilingByCount (len tiles : ι → ℕ) (m : ℤ) : ℕ :=
  if 0 < m then #(circularTilingsByCount len tiles m.toNat) else 0

/-- Definitional unfolding of `Finpartition.circularTilingByCount`. -/
theorem circularTilingByCount_def (len tiles : ι → ℕ) (m : ℤ) :
    circularTilingByCount len tiles m =
      if 0 < m then #(circularTilingsByCount len tiles m.toNat) else 0 := by rfl

/-- `circularTilingByCount len tiles m` vanishes for every nonpositive integer `m`. -/
theorem circularTilingByCount_of_nonpos (len tiles : ι → ℕ) {m : ℤ} (hm : m ≤ 0) :
    circularTilingByCount len tiles m = 0 := by simp [circularTilingByCount, not_lt.mpr hm]

/-- For every positive integer `m`,
`circularTilingByCount len tiles m = #(circularTilingsByCount len tiles m.toNat)`. -/
theorem circularTilingByCount_of_pos (len tiles : ι → ℕ) {m : ℤ} (hm : 0 < m) :
    circularTilingByCount len tiles m = #(circularTilingsByCount len tiles m.toNat) := by
  simp [circularTilingByCount, hm]

/-- First-metatile formula for `circularTilingByCount len tiles n` valid for every integer
`n : ℤ`. -/
theorem circularTilingByCount_eq_sum_first (len : ι → ℕ) {tiles : ι → ℕ}
    (htiles : ∀ i, 0 < tiles i) (n : ℤ) :
    circularTilingByCount len tiles n =
      ∑ i : ι, len i * typedBoardCount tiles (n - tiles i) := by
  by_cases hn : 0 < n
  · set k : ℕ := n.toNat with hk_def
    have hkn : (k : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn)
    rw [circularTilingByCount_of_pos len tiles hn, ← hk_def,
      card_circularTilingsByCount_eq_sum_first, hkn]
  · have hsum : ∑ i : ι, len i * typedBoardCount tiles (n - tiles i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [typedBoardCount_of_neg tiles (by have := htiles i; omega), mul_zero]
    rw [circularTilingByCount_of_nonpos len tiles (not_lt.mp hn), hsum]

/-- **Tile-count circular metatile recurrence.** For any finite metatile system with lengths
`len : ι → ℕ` and positive tile counts `tiles : ι → ℕ`, and for every integer `n : ℤ`,
`circularTilingByCount len tiles n` equals
`∑ i, ((if n = tiles i then len i else 0) + circularTilingByCount len tiles (n - tiles i))`. -/
theorem circularTilingByCount_recurrence (len : ι → ℕ) {tiles : ι → ℕ}
    (htiles : ∀ i, 0 < tiles i) (n : ℤ) :
    circularTilingByCount len tiles n =
      ∑ i : ι,
        ((if n = (tiles i : ℤ) then len i else 0) +
          circularTilingByCount len tiles (n - tiles i)) := by
  rw [Finset.sum_add_distrib, circularTilingByCount_eq_sum_first len htiles n]
  calc
    ∑ j : ι, len j * typedBoardCount tiles (n - tiles j)
        = ∑ j : ι, len j *
            ((if n - (tiles j : ℤ) = 0 then 1 else 0) +
              ∑ i : ι, typedBoardCount tiles ((n - tiles j) - tiles i)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← typedBoardCount_recurrence htiles (n - tiles j)]
    _ = ∑ j : ι, (if n = (tiles j : ℤ) then len j else 0) +
          ∑ j : ι, ∑ i : ι, len j * typedBoardCount tiles ((n - tiles j) - tiles i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_add, Finset.mul_sum]; congr 1
        by_cases hj : n = (tiles j : ℤ)
        · simp [hj]
        · simp [hj, sub_ne_zero.mpr hj]
    _ = ∑ i : ι, (if n = (tiles i : ℤ) then len i else 0) +
          ∑ i : ι, circularTilingByCount len tiles (n - tiles i) := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [circularTilingByCount_eq_sum_first len htiles (n - tiles i)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [sub_right_comm n (tiles j : ℤ) (tiles i : ℤ)]

/-- When `tiles = len`, `circularTilingByCount` agrees with `circularTilingCount` on all positive
integers. -/
theorem circularTilingByCount_eq_circularTilingCount_of_pos (len : ι → ℕ) {m : ℤ} (hm : 0 < m) :
    circularTilingByCount len len m = circularTilingCount len m := by
  rw [circularTilingByCount_of_pos len len hm, circularTilingCount_of_pos len hm]; rfl

end CircularTilingsByCount

end Finpartition
