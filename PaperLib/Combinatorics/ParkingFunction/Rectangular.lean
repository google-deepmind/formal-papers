module

public import PaperLib.Combinatorics.ParkingFunction.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Rectangular Parking Functions and Circular Pollak Enumeration

This module develops the combinatorial theory of rectangular `(m, n)`-parking functions on
`Fin m → Fin n` using zero-indexed slot preferences (`x i : Fin n` represents preferred slot
`x i + 1 ∈ {1, …, n}` for car `i ∈ {1, …, m}`).

A preference vector `x : Fin m → Fin n` allows all `m` cars to park linearly in `n` spots without
overflow if and only if `m ≤ n` and every suffix `{j + 1, …, n - 1}` receives at most `n - 1 - j`
cars, equivalently `m + j + 1 ≤ n + #{i | x i ≤ j}` for every `j : Fin n`. This formulation avoids
truncated natural-number subtraction while agreeing verbatim with classical parking functions when
`m = n`.

We establish the integer-inequality and suffix-count characterizations, the exact bridge to
`Combinatorics.IsParkingFunction` and `Combinatorics.parkingFunctions` when `m = n`, permutation
invariance, pointwise monotonicity, injective car-restriction (`Fin.castLE`) and slot-widening
stability, the nondecreasing rearrangement characterization via `Tuple.sort`, and the
Konheim–Weiss / Kenyon–Yin enumeration `(n - m + 1) * (n + 1) ^ (m - 1)` via Pollak's circular
parking process on `ZMod (n + 1)` by double-counting shifted preference pairs `(z, c)`.

## Main declarations

* `Combinatorics.IsRectParkingFunction`, `Combinatorics.isRectParkingFunction_def`,
  `Combinatorics.isRectParkingFunction_iff`, `Combinatorics.instDecidableIsRectParkingFunction`,
  `Combinatorics.isRectParkingFunction_iff_int_le`,
  `Combinatorics.isRectParkingFunction_iff_card_gt_le`,
  `Combinatorics.isRectParkingFunction_same_iff`:
  rectangular `(m, n)`-parking function predicate, integer and suffix-count reformulations, and
  specialization to `Combinatorics.IsParkingFunction` at `m = n`.
* `Combinatorics.isRectParkingFunction_zero`, `Combinatorics.le_of_isRectParkingFunction`,
  `Combinatorics.not_isRectParkingFunction_of_lt`, `Combinatorics.isRectParkingFunction_comp_equiv`,
  `Combinatorics.isRectParkingFunction_of_le`,
  `Combinatorics.isRectParkingFunction_comp_injective`,
  `Combinatorics.isRectParkingFunction_castLE`,
  `Combinatorics.isRectParkingFunction_postcomp_castLE`,
  `Combinatorics.isRectParkingFunction_iff_comp_sort_le`,
  `Combinatorics.isRectParkingFunction_iff_exists_perm_le`:
  structural properties, car-subset and slot-extension stability, and rearrangement
  characterizations.
* `Combinatorics.rectParkingFunctions`, `Combinatorics.rectParkingFunctions_def`,
  `Combinatorics.mem_rectParkingFunctions`, `Combinatorics.rectParkingFunctions_same`,
  `Combinatorics.rectParkingFunctions_eq_empty_of_lt`,
  `Combinatorics.isRectParkingFunction_fin2_fin3`,
  `Combinatorics.not_isRectParkingFunction_fin2_fin3`,
  `Combinatorics.mem_rectParkingFunctions_fin2_fin3`,
  `Combinatorics.notMem_rectParkingFunctions_fin2_fin3`:
  the finset of `(m, n)`-parking functions and concrete examples on `Fin 2 → Fin 3`.
* `Combinatorics.card_rectParkingFunctions_zero`,
  `Combinatorics.card_rectParkingFunctions_of_pos`,
  `Combinatorics.card_rectParkingFunctions`:
  exact enumeration `(rectParkingFunctions m n).card = (n - m + 1) * (n + 1) ^ (m - 1)` for
  `1 ≤ m ≤ n` and uniform formula for all `m ≤ n`.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton, *Metered Parking Functions*,
  arXiv:2406.12941 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Predicate, equivalent formulations, and square specialization -/

/-- A preference vector `x : Fin m → Fin n` is a *rectangular `(m, n)`-parking function* if `m ≤ n`
and for every slot threshold `j : Fin n`, `m + j.1 + 1 ≤ n + #{i : Fin m | x i ≤ j}`. -/
def IsRectParkingFunction {m n : ℕ} (x : Fin m → Fin n) : Prop :=
  m ≤ n ∧ ∀ j : Fin n, m + j.val + 1 ≤ n + (Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card

/-- Definitional unfolding of `Combinatorics.IsRectParkingFunction`. -/
theorem isRectParkingFunction_def {m n : ℕ} (x : Fin m → Fin n) :
    IsRectParkingFunction x =
      (m ≤ n ∧
        ∀ j : Fin n, m + j.val + 1 ≤ n + (Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card) := by
  rfl

/-- Characterization of `Combinatorics.IsRectParkingFunction` by prefix counts. -/
theorem isRectParkingFunction_iff {m n : ℕ} {x : Fin m → Fin n} :
    IsRectParkingFunction x ↔
      m ≤ n ∧
        ∀ j : Fin n, m + j.val + 1 ≤ n + (Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card := by
  rfl

/-- Decidability instance for `Combinatorics.IsRectParkingFunction`. -/
instance instDecidableIsRectParkingFunction {m n : ℕ} (x : Fin m → Fin n) :
    Decidable (IsRectParkingFunction x) :=
  decidable_of_iff
    (m ≤ n ∧ ∀ j : Fin n, m + j.val + 1 ≤ n + (Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card)
    isRectParkingFunction_iff.symm

/-- Integer-inequality reformulation of `Combinatorics.IsRectParkingFunction`: at least
`m - n + (j + 1)` cars prefer a slot `≤ j` for every `j : Fin n`. -/
theorem isRectParkingFunction_iff_int_le {m n : ℕ} {x : Fin m → Fin n} :
    IsRectParkingFunction x ↔
      m ≤ n ∧ ∀ j : Fin n,
        (m : ℤ) - n + (j.val + 1) ≤ ((Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card : ℤ) := by
  rw [isRectParkingFunction_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  omega

/-- Suffix-count characterization of `Combinatorics.IsRectParkingFunction`: `m ≤ n` and for every
slot `j : Fin n`, at most `n - (j.1 + 1)` cars strictly exceed `j`. -/
theorem isRectParkingFunction_iff_card_gt_le {m n : ℕ} {x : Fin m → Fin n} :
    IsRectParkingFunction x ↔
      m ≤ n ∧ ∀ j : Fin n,
        j.val + 1 + (Finset.univ.filter fun i : Fin m ↦ j < x i).card ≤ n := by
  rw [isRectParkingFunction_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  have hpart :
      (Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card +
        (Finset.univ.filter fun i : Fin m ↦ j < x i).card = m := by
    have hnot : (Finset.univ.filter fun i : Fin m ↦ j < x i) =
        Finset.univ.filter fun i : Fin m ↦ ¬ x i ≤ j :=
      Finset.filter_congr fun _ _ ↦ not_le.symm
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- When `m = n`, `Combinatorics.IsRectParkingFunction` coincides with
`Combinatorics.IsParkingFunction`. -/
@[simp, grind =]
theorem isRectParkingFunction_same_iff {n : ℕ} (x : Fin n → Fin n) :
    IsRectParkingFunction x ↔ IsParkingFunction x := by
  rw [isRectParkingFunction_iff, isParkingFunction_iff]
  refine ⟨fun h j ↦ ?_, fun h ↦ ⟨le_rfl, fun j ↦ ?_⟩⟩
  · have hj := h.2 j
    omega
  · have hj := h j
    omega

/-! ### Structural properties and rearrangement characterizations -/

/-- The empty preference vector `Fin 0 → Fin n` is always a `(0, n)`-parking function. -/
theorem isRectParkingFunction_zero {n : ℕ} (x : Fin 0 → Fin n) : IsRectParkingFunction x := by
  rw [isRectParkingFunction_iff]
  exact ⟨Nat.zero_le n, fun j ↦ by omega⟩

/-- Every `(m, n)`-parking function satisfies `m ≤ n`. -/
theorem le_of_isRectParkingFunction {m n : ℕ} {x : Fin m → Fin n}
    (hx : IsRectParkingFunction x) : m ≤ n :=
  hx.1

/-- No `(m, n)`-parking function exists when `n < m`. -/
theorem not_isRectParkingFunction_of_lt {m n : ℕ} (h : n < m) (x : Fin m → Fin n) :
    ¬ IsRectParkingFunction x :=
  fun hx ↦ not_le_of_gt h hx.1

/-- Rectangular parking functions are invariant under permuting the car indices. -/
@[simp, grind =]
theorem isRectParkingFunction_comp_equiv {m n : ℕ} (x : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    IsRectParkingFunction (x ∘ σ) ↔ IsRectParkingFunction x := by
  have hcard : ∀ j : Fin n,
      (Finset.univ.filter fun i : Fin m ↦ x (σ i) ≤ j).card =
        (Finset.univ.filter fun i : Fin m ↦ x i ≤ j).card := fun j ↦
    Finset.card_bij (fun i _ ↦ σ i)
      (fun _ hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)
  simp only [isRectParkingFunction_iff, Function.comp_apply, hcard]

/-- Decreasing preferred slots pointwise preserves the rectangular parking function property. -/
theorem isRectParkingFunction_of_le {m n : ℕ} {x y : Fin m → Fin n}
    (hx : IsRectParkingFunction x) (hxy : ∀ i, y i ≤ x i) : IsRectParkingFunction y := by
  rw [isRectParkingFunction_iff] at hx ⊢
  refine ⟨hx.1, fun j ↦ (hx.2 j).trans (Nat.add_le_add_left (Finset.card_le_card fun i hi ↦ ?_) n)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

/-- Restricting an `(m, n)`-parking function along any injection `Fin m' → Fin m` of cars yields an
`(m', n)`-parking function. -/
theorem isRectParkingFunction_comp_injective {m' m n : ℕ} {f : Fin m' → Fin m}
    (hf : Function.Injective f) {x : Fin m → Fin n} (hx : IsRectParkingFunction x) :
    IsRectParkingFunction (x ∘ f) := by
  rw [isRectParkingFunction_iff_card_gt_le] at hx ⊢
  have hm : m' ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  refine ⟨hm.trans hx.1, fun j ↦ ?_⟩
  have hle :
      (Finset.univ.filter fun i : Fin m' ↦ j < x (f i)).card ≤
        (Finset.univ.filter fun k : Fin m ↦ j < x k).card := by
    refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hf h)
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hj := hx.2 j
  simp only [Function.comp_apply]
  omega

/-- Restricting an `(m, n)`-parking function to the first `m'` cars via `Fin.castLE` yields an
`(m', n)`-parking function. -/
theorem isRectParkingFunction_castLE {m' m n : ℕ} (hm : m' ≤ m) {x : Fin m → Fin n}
    (hx : IsRectParkingFunction x) :
    IsRectParkingFunction (fun i : Fin m' ↦ x (Fin.castLE hm i)) :=
  isRectParkingFunction_comp_injective (Fin.castLE_injective hm) hx

/-- Appending trailing parking spots (`n ≤ n'`) preserves the rectangular parking function
property. -/
theorem isRectParkingFunction_postcomp_castLE {m n n' : ℕ} (hn : n ≤ n') {x : Fin m → Fin n}
    (hx : IsRectParkingFunction x) :
    IsRectParkingFunction (fun i : Fin m ↦ Fin.castLE hn (x i)) := by
  rw [isRectParkingFunction_iff] at hx ⊢
  refine ⟨hx.1.trans hn, fun j ↦ ?_⟩
  by_cases hj : j.val < n
  · have hfilt :
        (Finset.univ.filter fun i : Fin m ↦ Fin.castLE hn (x i) ≤ j) =
          Finset.univ.filter fun i : Fin m ↦ x i ≤ ⟨j.val, hj⟩ := by
      ext i
      simp [Fin.le_def]
    rw [hfilt]
    have h0 := hx.2 ⟨j.val, hj⟩
    dsimp only at h0
    omega
  · have hfull :
        (Finset.univ.filter fun i : Fin m ↦ Fin.castLE hn (x i) ≤ j) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castLE,
        iff_true]
      have hxi := (x i).isLt
      omega
    rw [hfull, Finset.card_univ, Fintype.card_fin]
    omega

private theorem card_filter_le_fin {m : ℕ} (k : Fin m) :
    (Finset.univ.filter fun i : Fin m ↦ i ≤ k).card = k.val + 1 := by
  rw [← Finset.card_range (k.val + 1)]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) k.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩, rfl⟩)

private theorem card_filter_lt_fin {m : ℕ} (k : Fin m) :
    (Finset.univ.filter fun i : Fin m ↦ i < k).card = k.val := by
  rw [← Finset.card_range k.val]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans k.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)

private theorem isRectParkingFunction_of_perm_le {m n : ℕ} {x : Fin m → Fin n} (hmn : m ≤ n)
    (σ : Equiv.Perm (Fin m)) (hσ : ∀ i : Fin m, (x (σ i)).val ≤ n - m + i.val) :
    IsRectParkingFunction x := by
  rw [← isRectParkingFunction_comp_equiv x σ, isRectParkingFunction_iff]
  refine ⟨hmn, fun j ↦ ?_⟩
  by_cases hj : m + j.val + 1 ≤ n
  · omega
  · let k : Fin m := ⟨j.val - (n - m), by omega⟩
    have hsub :
        (Finset.univ.filter fun i : Fin m ↦ i ≤ k) ⊆
          Finset.univ.filter fun i : Fin m ↦ (x ∘ σ) i ≤ j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Fin.le_def] at hi ⊢
      have hxi := hσ i
      have hik : i.val ≤ j.val - (n - m) := hi
      omega
    have hcard := Finset.card_le_card hsub
    rw [card_filter_le_fin] at hcard
    dsimp only [k] at hcard
    omega

/-- A preference vector `x : Fin m → Fin n` is a rectangular `(m, n)`-parking function if and only
if `m ≤ n` and its nondecreasing rearrangement `x ∘ Tuple.sort x` satisfies
`(x (Tuple.sort x i)).1 ≤ n - m + i.1` for every `i : Fin m`. -/
theorem isRectParkingFunction_iff_comp_sort_le {m n : ℕ} (x : Fin m → Fin n) :
    IsRectParkingFunction x ↔
      m ≤ n ∧ ∀ i : Fin m, (x (Tuple.sort x i)).val ≤ n - m + i.val := by
  constructor
  · intro hx
    have hmn : m ≤ n := hx.1
    have hys : IsRectParkingFunction (x ∘ Tuple.sort x) :=
      (isRectParkingFunction_comp_equiv x (Tuple.sort x)).mpr hx
    have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
    refine ⟨hmn, fun i ↦ ?_⟩
    by_contra hnot
    have hlt_val : n - m + i.val < (x (Tuple.sort x i)).val := lt_of_not_ge hnot
    let j : Fin n := ⟨n - m + i.val, hlt_val.trans (x (Tuple.sort x i)).isLt⟩
    have hsub :
        (Finset.univ.filter fun k : Fin m ↦ (x ∘ Tuple.sort x) k ≤ j) ⊆
          Finset.univ.filter fun k : Fin m ↦ k < i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkge
      have hle : (x ∘ Tuple.sort x) i ≤ j := (hmono (le_of_not_gt hkge)).trans hk
      have hle_val : (x (Tuple.sort x i)).val ≤ n - m + i.val := hle
      omega
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_fin] at hcard
    have hj := hys.2 j
    dsimp only [j] at hj hcard
    omega
  · rintro ⟨hmn, hsort⟩
    exact isRectParkingFunction_of_perm_le hmn (Tuple.sort x) hsort

/-- A preference vector `x : Fin m → Fin n` is a rectangular `(m, n)`-parking function if and only
if `m ≤ n` and some permutation of its coordinates satisfies `(x (σ i)).1 ≤ n - m + i.1` for every
`i : Fin m`. -/
theorem isRectParkingFunction_iff_exists_perm_le {m n : ℕ} (x : Fin m → Fin n) :
    IsRectParkingFunction x ↔
      m ≤ n ∧ ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, (x (σ i)).val ≤ n - m + i.val := by
  constructor
  · intro hx
    have h := (isRectParkingFunction_iff_comp_sort_le x).mp hx
    exact ⟨h.1, Tuple.sort x, h.2⟩
  · rintro ⟨hmn, σ, hσ⟩
    exact isRectParkingFunction_of_perm_le hmn σ hσ

/-! ### Finset of rectangular parking functions and concrete examples -/

/-- The finset of all rectangular `(m, n)`-parking functions `Fin m → Fin n`. -/
def rectParkingFunctions (m n : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter IsRectParkingFunction

/-- Definitional unfolding of `Combinatorics.rectParkingFunctions`. -/
theorem rectParkingFunctions_def (m n : ℕ) :
    rectParkingFunctions m n = Finset.univ.filter IsRectParkingFunction := by
  rfl

/-- Membership characterization for `Combinatorics.rectParkingFunctions`. -/
@[simp, grind =]
theorem mem_rectParkingFunctions {m n : ℕ} {x : Fin m → Fin n} :
    x ∈ rectParkingFunctions m n ↔ IsRectParkingFunction x := by
  simp [rectParkingFunctions_def]

/-- When `m = n`, `Combinatorics.rectParkingFunctions n n` equals
`Combinatorics.parkingFunctions n`. -/
@[simp, grind =]
theorem rectParkingFunctions_same (n : ℕ) :
    rectParkingFunctions n n = parkingFunctions n := by
  ext x
  simp

/-- When `n < m`, `Combinatorics.rectParkingFunctions m n` is empty. -/
theorem rectParkingFunctions_eq_empty_of_lt {m n : ℕ} (h : n < m) :
    rectParkingFunctions m n = ∅ := by
  ext x
  simp [not_isRectParkingFunction_of_lt h x]

/-- Positive example on `Fin 2 → Fin 3`: `![2, 1]` is a `(2, 3)`-parking function. -/
theorem isRectParkingFunction_fin2_fin3 :
    IsRectParkingFunction (![2, 1] : Fin 2 → Fin 3) := by
  decide

/-- Negative example on `Fin 2 → Fin 3`: `![2, 2]` is not a `(2, 3)`-parking function. -/
theorem not_isRectParkingFunction_fin2_fin3 :
    ¬ IsRectParkingFunction (![2, 2] : Fin 2 → Fin 3) := by
  decide

/-- Positive finset example on `Fin 2 → Fin 3`: `![2, 1] ∈ rectParkingFunctions 2 3`. -/
theorem mem_rectParkingFunctions_fin2_fin3 :
    (![2, 1] : Fin 2 → Fin 3) ∈ rectParkingFunctions 2 3 := by
  decide

/-- Negative finset example on `Fin 2 → Fin 3`: `![2, 2] ∉ rectParkingFunctions 2 3`. -/
theorem notMem_rectParkingFunctions_fin2_fin3 :
    (![2, 2] : Fin 2 → Fin 3) ∉ rectParkingFunctions 2 3 := by
  decide

/-- There is a unique `(0, n)`-parking function for every `n : ℕ`. -/
@[simp, grind =]
theorem card_rectParkingFunctions_zero (n : ℕ) :
    (rectParkingFunctions 0 n).card = 1 := by
  have heq : rectParkingFunctions 0 n = Finset.univ := by
    ext x
    simp only [mem_rectParkingFunctions, Finset.mem_univ, iff_true]
    exact isRectParkingFunction_zero x
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]

/-! ### Circular Pollak parking on `ZMod (n + 1)` and rectangular Konheim–Weiss enumeration -/

private def freeOffsets {n : ℕ} (O : Finset (ZMod (n + 1))) (a : ZMod (n + 1)) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun d ↦ a + (d : ZMod (n + 1)) ∉ O

private theorem freeOffsets_nonempty {n : ℕ} {O : Finset (ZMod (n + 1))}
    (hO : O.card < n + 1) (a : ZMod (n + 1)) : (freeOffsets O a).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hsub : (Finset.range (n + 1)).image (fun d : ℕ ↦ a + (d : ZMod (n + 1))) ⊆ O := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    by_contra hnot
    have hmem : d ∈ freeOffsets O a := Finset.mem_filter.mpr ⟨hd, hnot⟩
    rw [hne] at hmem
    exact Finset.notMem_empty d hmem
  have hinj : Set.InjOn (fun d : ℕ ↦ a + (d : ZMod (n + 1))) (Finset.range (n + 1)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hcast : (d₁ : ZMod (n + 1)) = (d₂ : ZMod (n + 1)) := add_left_cancel heq
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hd₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hd₂)] at hv
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  omega

private def firstFreeOffset {n : ℕ} (O : Finset (ZMod (n + 1))) (a : ZMod (n + 1)) : ℕ :=
  if h : (freeOffsets O a).Nonempty then (freeOffsets O a).min' h else 0

private def firstFree {n : ℕ} (O : Finset (ZMod (n + 1))) (a : ZMod (n + 1)) : ZMod (n + 1) :=
  a + (firstFreeOffset O a : ZMod (n + 1))

private theorem firstFree_notMem {n : ℕ} {O : Finset (ZMod (n + 1))}
    (hO : O.card < n + 1) (a : ZMod (n + 1)) : firstFree O a ∉ O := by
  have hne := freeOffsets_nonempty hO a
  have hmem : firstFreeOffset O a ∈ freeOffsets O a := by
    simp [firstFreeOffset, hne, Finset.min'_mem]
  exact (Finset.mem_filter.mp hmem).2

private theorem firstFreeOffset_le {n : ℕ} {O : Finset (ZMod (n + 1))}
    (hO : O.card < n + 1) {a : ZMod (n + 1)} {d : ℕ} (hd : d < n + 1)
    (hnot : a + (d : ZMod (n + 1)) ∉ O) : firstFreeOffset O a ≤ d := by
  have hne := freeOffsets_nonempty hO a
  simp only [firstFreeOffset, hne, dite_true]
  exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hnot⟩)

private theorem freeOffsets_image_add {n : ℕ} (O : Finset (ZMod (n + 1))) (a c : ZMod (n + 1)) :
    freeOffsets (O.image (· + c)) (a + c) = freeOffsets O a := by
  ext d
  simp only [freeOffsets, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · rintro ⟨x, hxO, hxc⟩
    have heq : x = a + (d : ZMod (n + 1)) := by
      apply add_right_cancel (b := c)
      calc x + c = a + c + (d : ZMod (n + 1)) := hxc
        _ = a + (d : ZMod (n + 1)) + c := by ring
    exact heq ▸ hxO
  · intro ha
    exact ⟨a + (d : ZMod (n + 1)), ha, by ring⟩

private theorem firstFree_image_add {n : ℕ} (O : Finset (ZMod (n + 1))) (a c : ZMod (n + 1)) :
    firstFree (O.image (· + c)) (a + c) = firstFree O a + c := by
  simp only [firstFree, firstFreeOffset, freeOffsets_image_add]
  ring

private def parkCircle : {m n : ℕ} → (Fin m → ZMod (n + 1)) → Finset (ZMod (n + 1))
  | 0, _, _ => ∅
  | m + 1, _, w =>
    let O := parkCircle (w ∘ Fin.castSucc)
    insert (firstFree O (w (Fin.last m))) O

private def parkSpot : {m n : ℕ} → (Fin m → ZMod (n + 1)) → Fin m → ZMod (n + 1)
  | 0, _, _, i => Fin.elim0 i
  | m + 1, _, w, i =>
    if hi : i = Fin.last m then
      firstFree (parkCircle (w ∘ Fin.castSucc)) (w (Fin.last m))
    else
      parkSpot (w ∘ Fin.castSucc) (i.castPred hi)

private theorem parkCircle_add_const {m n : ℕ} (w : Fin m → ZMod (n + 1)) (c : ZMod (n + 1)) :
    parkCircle (fun i ↦ w i + c) = (parkCircle w).image (· + c) := by
  induction m with
  | zero => simp [parkCircle]
  | succ m ih =>
    simp only [parkCircle]
    have hcomp : ((fun i ↦ w i + c) ∘ Fin.castSucc) = fun r : Fin m ↦ (w ∘ Fin.castSucc) r + c :=
      rfl
    rw [hcomp, ih, firstFree_image_add, Finset.image_insert]

private theorem card_parkCircle {m n : ℕ} (hm : m ≤ n + 1) (w : Fin m → ZMod (n + 1)) :
    (parkCircle w).card = m := by
  induction m with
  | zero => simp [parkCircle]
  | succ m ih =>
    simp only [parkCircle]
    have hcard : (parkCircle (w ∘ Fin.castSucc)).card = m := ih (by omega) (w ∘ Fin.castSucc)
    rw [Finset.card_insert_of_notMem (firstFree_notMem (by omega) _), hcard]

private theorem parkCircle_eq_image_parkSpot {m n : ℕ} (w : Fin m → ZMod (n + 1)) :
    parkCircle w = Finset.univ.image (parkSpot w) := by
  induction m with
  | zero =>
    ext s
    simp [parkCircle]
  | succ m ih =>
    ext s
    simp only [parkCircle, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | hs)
      · refine ⟨Fin.last m, ?_⟩
        simp [parkSpot]
      · rw [ih (w ∘ Fin.castSucc)] at hs
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
        refine ⟨r.castSucc, ?_⟩
        have hne : r.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last r)
        simp only [parkSpot, hne, dite_false]
        have hcp : r.castSucc.castPred hne = r := Fin.ext rfl
        rw [hcp]
    · rintro ⟨i, rfl⟩
      by_cases hi : i = Fin.last m
      · subst hi
        left
        simp [parkSpot]
      · right
        rw [ih (w ∘ Fin.castSucc)]
        exact Finset.mem_image.mpr ⟨i.castPred hi, Finset.mem_univ _, by simp [parkSpot, hi]⟩

private theorem parkSpot_injective {m n : ℕ} (hm : m ≤ n + 1) (w : Fin m → ZMod (n + 1)) :
    Function.Injective (parkSpot w) := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    intro i₁ i₂ heq
    have hOcard : (parkCircle (w ∘ Fin.castSucc)).card < n + 1 := by
      rw [card_parkCircle (by omega)]; omega
    have hnot : firstFree (parkCircle (w ∘ Fin.castSucc)) (w (Fin.last m)) ∉
        parkCircle (w ∘ Fin.castSucc) := firstFree_notMem hOcard _
    by_cases h₁ : i₁ = Fin.last m <;> by_cases h₂ : i₂ = Fin.last m
    · exact h₁.trans h₂.symm
    · exfalso
      subst h₁
      simp only [parkSpot, dite_true, h₂, dite_false] at heq
      apply hnot
      rw [heq, parkCircle_eq_image_parkSpot]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exfalso
      subst h₂
      simp only [parkSpot, h₁, dite_false, dite_true] at heq
      apply hnot
      rw [← heq, parkCircle_eq_image_parkSpot]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · simp only [parkSpot, h₁, h₂, dite_false] at heq
      have hcp := ih (by omega) (w ∘ Fin.castSucc) heq
      have hv : (i₁.castPred h₁).val = (i₂.castPred h₂).val := congrArg Fin.val hcp
      exact Fin.ext hv

private theorem exists_subset_parkCircle_parkSpot {m n : ℕ} (hm : m ≤ n + 1)
    (w : Fin m → ZMod (n + 1)) (i : Fin m) :
    ∃ O ⊆ parkCircle w, O.card < n + 1 ∧ parkSpot w i = firstFree O (w i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    by_cases hi : i = Fin.last m
    · subst hi
      refine ⟨parkCircle (w ∘ Fin.castSucc), Finset.subset_insert _ _, ?_, by simp [parkSpot]⟩
      rw [card_parkCircle (by omega)]
      omega
    · obtain ⟨O, hOsub, hOcard, hspot⟩ := ih (by omega) (w ∘ Fin.castSucc) (i.castPred hi)
      refine ⟨O, hOsub.trans (Finset.subset_insert _ _), hOcard, ?_⟩
      simp only [parkSpot, hi, dite_false]
      rw [hspot]
      have hcs : Fin.castSucc (i.castPred hi) = i := Fin.ext rfl
      simp [Function.comp_apply, hcs]

private theorem val_parkSpot_bounds_of_notMem {m n : ℕ} (hm : m ≤ n + 1)
    (w : Fin m → ZMod (n + 1)) {b : ℕ} (hb : b < n + 1)
    (hnot : (b : ZMod (n + 1)) ∉ parkCircle w)
    {i : Fin m} (hi : (w i).val ≤ b) :
    (w i).val ≤ (parkSpot w i).val ∧ (parkSpot w i).val ≤ b := by
  obtain ⟨O, hOsub, hOcard, hspot⟩ := exists_subset_parkCircle_parkSpot hm w i
  have hbO : (b : ZMod (n + 1)) ∉ O := fun h ↦ hnot (hOsub h)
  have hw : w i = ((w i).val : ZMod (n + 1)) := (ZMod.natCast_zmod_val (w i)).symm
  have hcast : w i + ((b - (w i).val : ℕ) : ZMod (n + 1)) = (b : ZMod (n + 1)) := by
    calc w i + ((b - (w i).val : ℕ) : ZMod (n + 1))
        = ((w i).val : ZMod (n + 1)) + ((b - (w i).val : ℕ) : ZMod (n + 1)) :=
            congrArg (· + ((b - (w i).val : ℕ) : ZMod (n + 1))) hw
      _ = (((w i).val + (b - (w i).val) : ℕ) : ZMod (n + 1)) := (Nat.cast_add _ _).symm
      _ = (b : ZMod (n + 1)) := by rw [Nat.add_sub_of_le hi]
  have hd_le : firstFreeOffset O (w i) ≤ b - (w i).val :=
    firstFreeOffset_le hOcard (by omega) (hcast.symm ▸ hbO)
  have hff : firstFree O (w i) = (((w i).val + firstFreeOffset O (w i) : ℕ) : ZMod (n + 1)) := by
    calc firstFree O (w i) = w i + (firstFreeOffset O (w i) : ZMod (n + 1)) := rfl
      _ = ((w i).val : ZMod (n + 1)) + (firstFreeOffset O (w i) : ZMod (n + 1)) :=
            congrArg (· + (firstFreeOffset O (w i) : ZMod (n + 1))) hw
      _ = (((w i).val + firstFreeOffset O (w i) : ℕ) : ZMod (n + 1)) := (Nat.cast_add _ _).symm
  rw [hspot, hff, ZMod.val_natCast_of_lt (by omega)]
  omega

private def embedZMod {m n : ℕ} (x : Fin m → Fin n) : Fin m → ZMod (n + 1) :=
  fun i ↦ ((x i).val : ZMod (n + 1))

private theorem val_embedZMod {m n : ℕ} (x : Fin m → Fin n) (i : Fin m) :
    (embedZMod x i).val = (x i).val :=
  ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x i).isLt)

private theorem embedZMod_injective {m n : ℕ} : Function.Injective (@embedZMod m n) := by
  intro x y hxy
  funext i
  have hi := congrArg ZMod.val (congrFun hxy i)
  rw [val_embedZMod, val_embedZMod] at hi
  exact Fin.ext hi

private theorem exists_embedZMod_of_notMem_parkCircle {m n : ℕ} (hmn : m ≤ n)
    {w : Fin m → ZMod (n + 1)} (hnot : (n : ZMod (n + 1)) ∉ parkCircle w) :
    ∃ x : Fin m → Fin n, IsRectParkingFunction x ∧ embedZMod x = w := by
  have hbounds : ∀ i : Fin m, (w i).val ≤ (parkSpot w i).val ∧ (parkSpot w i).val < n := fun i ↦ by
    have hb := val_parkSpot_bounds_of_notMem (by omega) w (Nat.lt_succ_self n) hnot
      (Nat.le_of_lt_succ (ZMod.val_lt (w i)))
    have hmem : parkSpot w i ∈ parkCircle w := by
      rw [parkCircle_eq_image_parkSpot]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hne : (parkSpot w i).val ≠ n := fun hv ↦ hnot (by
      have hc : parkSpot w i = (n : ZMod (n + 1)) := by
        rw [← ZMod.natCast_zmod_val (parkSpot w i), hv]
      exact hc ▸ hmem)
    exact ⟨hb.1, lt_of_le_of_ne hb.2 hne⟩
  let x : Fin m → Fin n := fun i ↦ ⟨(w i).val, lt_of_le_of_lt (hbounds i).1 (hbounds i).2⟩
  have hembed : embedZMod x = w := funext fun i ↦ by
    simp [embedZMod, x]
  refine ⟨x, isRectParkingFunction_iff_card_gt_le.mpr ⟨hmn, fun j ↦ ?_⟩, hembed⟩
  have hinj : Function.Injective (fun i : Fin m ↦ (parkSpot w i).val) :=
    fun i₁ i₂ h ↦ parkSpot_injective (by omega) w (ZMod.val_injective (n + 1) h)
  have hle :
      (Finset.univ.filter fun i : Fin m ↦ j < x i).card ≤ (Finset.Ico (j.val + 1) n).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin m ↦ (parkSpot w i).val)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ hinj h)
    have hgt : j.val < (w i).val := (Finset.mem_filter.mp hi).2
    exact Finset.mem_coe.mpr
      (Finset.mem_Ico.mpr ⟨lt_of_lt_of_le hgt (hbounds i).1, (hbounds i).2⟩)
  rw [Nat.card_Ico] at hle
  have hj := j.isLt
  omega

private theorem notMem_parkCircle_embedZMod {m n : ℕ} {x : Fin m → Fin n}
    (hx : IsRectParkingFunction x) : (n : ZMod (n + 1)) ∉ parkCircle (embedZMod x) := by
  intro hmem
  have hmn : m ≤ n := hx.1
  let w := embedZMod x
  let E : Finset (ZMod (n + 1)) := Finset.univ \ parkCircle w
  have hEcard : 0 < E.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      card_parkCircle (by omega)]
    omega
  have hEne : E.Nonempty := Finset.card_pos.mp hEcard
  let V : Finset ℕ := E.image ZMod.val
  obtain ⟨j₀, hj₀_def⟩ : ∃ j₀, V.max' (hEne.image ZMod.val) = j₀ := ⟨_, rfl⟩
  obtain ⟨e, heE, heval⟩ := Finset.mem_image.mp
    (hj₀_def ▸ Finset.max'_mem V (hEne.image ZMod.val))
  have hj₀_notMem : (j₀ : ZMod (n + 1)) ∉ parkCircle w := by
    rw [← heval, ZMod.natCast_zmod_val]
    exact (Finset.mem_sdiff.mp heE).2
  have hj₀_lt : j₀ < n := by
    have hlt_succ : j₀ < n + 1 := heval ▸ ZMod.val_lt e
    have hne : j₀ ≠ n := fun h ↦ hj₀_notMem (by rw [h]; exact hmem)
    omega
  let j : Fin n := ⟨j₀, hj₀_lt⟩
  have hIco_mem : ∀ s ∈ Finset.Ico (j₀ + 1) (n + 1), (s : ZMod (n + 1)) ∈ parkCircle w := by
    intro s hs
    by_contra hs_not
    have hsE : (s : ZMod (n + 1)) ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs_not⟩
    have hsV : ((s : ZMod (n + 1)).val) ∈ V := Finset.mem_image_of_mem ZMod.val hsE
    rw [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hs).2] at hsV
    have hle : s ≤ j₀ := hj₀_def ▸ Finset.le_max' V s hsV
    have hge := (Finset.mem_Ico.mp hs).1
    omega
  let T : Finset (ZMod (n + 1)) := (Finset.Ico (j₀ + 1) (n + 1)).image Nat.cast
  have hTcard : T.card = n - j₀ := by
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod (n + 1)) (Finset.Ico (j₀ + 1) (n + 1)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hs₁).2,
        ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hs₂).2] at hv
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have hTsub : T ⊆ (Finset.univ.filter fun i : Fin m ↦ j < x i).image (parkSpot w) := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    have hsp := hIco_mem s hs
    rw [parkCircle_eq_image_parkSpot] at hsp
    obtain ⟨i, _, hspot⟩ := Finset.mem_image.mp hsp
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hspot⟩
    by_contra hnot_gt
    have hle : (w i).val ≤ j₀ := by
      rw [val_embedZMod]
      exact le_of_not_gt hnot_gt
    have hb := val_parkSpot_bounds_of_notMem (by omega) w (Nat.lt_succ_of_lt hj₀_lt) hj₀_notMem hle
    rw [hspot, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hs).2] at hb
    have hge := (Finset.mem_Ico.mp hs).1
    omega
  have hcard_le : n - j₀ ≤ (Finset.univ.filter fun i : Fin m ↦ j < x i).card := by
    rw [← hTcard]
    exact (Finset.card_le_card hTsub).trans Finset.card_image_le
  have hj_bound := (isRectParkingFunction_iff_card_gt_le.mp hx).2 j
  dsimp only [j] at hj_bound hcard_le
  omega

/-- **Konheim–Weiss / Kenyon–Yin rectangular enumeration**: for `1 ≤ m ≤ n`, the number of
rectangular `(m, n)`-parking functions is `(n - m + 1) * (n + 1) ^ (m - 1)`. -/
theorem card_rectParkingFunctions_of_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (rectParkingFunctions m n).card = (n - m + 1) * (n + 1) ^ (m - 1) := by
  classical
  let G : Finset (Fin m → ZMod (n + 1)) :=
    Finset.univ.filter fun w ↦ (n : ZMod (n + 1)) ∉ parkCircle w
  let P : Finset ((Fin m → ZMod (n + 1)) × ZMod (n + 1)) :=
    Finset.univ.filter fun p ↦ (n : ZMod (n + 1)) ∉ parkCircle (fun i ↦ p.1 i + p.2)
  have hGcard : (rectParkingFunctions m n).card = G.card := by
    refine Finset.card_bij (fun x _ ↦ embedZMod x)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, notMem_parkCircle_embedZMod (mem_rectParkingFunctions.mp hx)⟩)
      (fun _ _ _ _ h ↦ embedZMod_injective h)
      (fun w hw ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := exists_embedZMod_of_notMem_parkCircle hmn (Finset.mem_filter.mp hw).2
    exact ⟨x, mem_rectParkingFunctions.mpr hx, rfl⟩
  have hP₁ : P.card = G.card * (n + 1) := by
    have hprod : P.card = (G ×ˢ (Finset.univ : Finset (ZMod (n + 1)))).card := by
      refine Finset.card_bij (fun p _ ↦ (fun i ↦ p.1 i + p.2, p.2))
        (fun p hp ↦ Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
            Finset.mem_univ _⟩)
        (fun p₁ _ p₂ _ h ↦ ?_)
        (fun q hq ↦ ?_)
      · obtain ⟨hfst, hc⟩ := Prod.mk.inj h
        have hz : p₁.1 = p₂.1 := funext fun i ↦ by
          have hi := congrFun hfst i
          rw [hc] at hi
          exact add_right_cancel hi
        exact Prod.ext hz hc
      · refine ⟨(fun i ↦ q.1 i - q.2, q.2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hsub : (fun i ↦ q.1 i - q.2 + q.2) = q.1 := funext fun i ↦ sub_add_cancel _ _
          rw [hsub]
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        · ext i
          · exact sub_add_cancel _ _
          · rfl
    rw [hprod, Finset.card_product, Finset.card_univ, ZMod.card]
  have hP₂ : P.card = (n + 1) ^ m * (n - m + 1) := by
    have hmaps : ∀ p ∈ P, p.1 ∈ (Finset.univ : Finset (Fin m → ZMod (n + 1))) :=
      fun _ _ ↦ Finset.mem_univ _
    have hfiber : ∀ z ∈ (Finset.univ : Finset (Fin m → ZMod (n + 1))),
        (P.filter fun p ↦ p.1 = z).card = n - m + 1 := by
      intro z _
      have hbij : (P.filter fun p ↦ p.1 = z).card = (Finset.univ \ parkCircle z).card := by
        refine Finset.card_bij (fun p _ ↦ (n : ZMod (n + 1)) - p.2)
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun s hs ↦ ?_)
        · obtain ⟨hpP, hpz⟩ := Finset.mem_filter.mp hp
          have hnot := (Finset.mem_filter.mp hpP).2
          rw [hpz, parkCircle_add_const] at hnot
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ hnot ?_⟩
          exact Finset.mem_image.mpr ⟨(n : ZMod (n + 1)) - p.2, hmem, sub_add_cancel _ _⟩
        · have hz₁ : p₁.1 = z := (Finset.mem_filter.mp hp₁).2
          have hz₂ : p₂.1 = z := (Finset.mem_filter.mp hp₂).2
          have hc : p₁.2 = p₂.2 := sub_right_inj.mp h
          exact Prod.ext (hz₁.trans hz₂.symm) hc
        · refine ⟨(z, (n : ZMod (n + 1)) - s), ?_, sub_sub_cancel _ _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [parkCircle_add_const]
          intro himg
          obtain ⟨r, hr, hrs⟩ := Finset.mem_image.mp himg
          have hrs' : r = s := by
            apply add_right_cancel (b := (n : ZMod (n + 1)) - s)
            calc r + ((n : ZMod (n + 1)) - s) = (n : ZMod (n + 1)) := hrs
              _ = s + ((n : ZMod (n + 1)) - s) := (add_sub_cancel _ _).symm
          exact (Finset.mem_sdiff.mp hs).2 (hrs' ▸ hr)
      rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        card_parkCircle (by omega)]
      omega
    have hsum := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P)
      (t := (Finset.univ : Finset (Fin m → ZMod (n + 1)))) hmaps
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
      smul_eq_mul]
  have heq : (rectParkingFunctions m n).card * (n + 1) =
      (n - m + 1) * (n + 1) ^ (m - 1) * (n + 1) := by
    calc (rectParkingFunctions m n).card * (n + 1)
        = G.card * (n + 1) := by rw [hGcard]
      _ = P.card := hP₁.symm
      _ = (n + 1) ^ m * (n - m + 1) := hP₂
      _ = (n + 1) ^ (m - 1) * (n + 1) * (n - m + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
      _ = (n - m + 1) * (n + 1) ^ (m - 1) * (n + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) heq

/-- Uniform cardinality formula for `Combinatorics.rectParkingFunctions m n` when `m ≤ n`. -/
theorem card_rectParkingFunctions {m n : ℕ} (hmn : m ≤ n) :
    (rectParkingFunctions m n).card =
      if m = 0 then 1 else (n - m + 1) * (n + 1) ^ (m - 1) := by
  split_ifs with hm
  · subst hm
    exact card_rectParkingFunctions_zero n
  · exact card_rectParkingFunctions_of_pos (Nat.pos_of_ne_zero hm) hmn

end Combinatorics
