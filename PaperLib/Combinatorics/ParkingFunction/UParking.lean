module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic

/-!
# Generalized u-Parking Functions, Pitman–Stanley Enumeration, and Catalan's Triangle

This module develops the combinatorial enumeration theory of `1`-indexed generalized `u`-parking
functions on `Fin n → ℕ`, where `x` is a `u`-parking function if `1 ≤ x i` for all `i : Fin n`
and its nondecreasing rearrangement `x ∘ Tuple.sort x` satisfies `(x ∘ Tuple.sort x) i ≤ u i` for
all `i : Fin n`.

We establish permutation invariance, pointwise monotonicity, the characterization of nondecreasing
`u`-parking functions, the affine-shift equivalence with classical `0`-indexed `parkingFunctions n`
at the standard staircase `u i = i.1 + 1`, the successive difference vector `uParkingDiff`, the
arithmetic-progression enumeration `|(uParkingFunctions (fun i ↦ a + i.1 * b))| =
a * (a + n * b) ^ (n - 1)` via a generalized Raney circular-shift argument on `ZMod (a + n * b)`,
the Pitman–Stanley plateau enumeration formula and its truncated-staircase specialization, and
Bailey's Catalan-triangle recurrence and closed-form enumeration of nondecreasing truncated
staircase parking functions.

## Main declarations

* `Combinatorics.IsUParkingFunction`, `Combinatorics.isUParkingFunction_def`,
  `Combinatorics.isUParkingFunction_iff`, `Combinatorics.instDecidableIsUParkingFunction`,
  `Combinatorics.isUParkingFunction_comp_equiv`, `Combinatorics.isUParkingFunction_of_le`,
  `Combinatorics.isUParkingFunction_of_monotone_iff`:
  generalized `u`-parking function predicate, permutation invariance, monotonicity, and
  characterization on nondecreasing tuples.
* `Combinatorics.uParkingFunctions`, `Combinatorics.uParkingFunctions_def`,
  `Combinatorics.mem_uParkingFunctions`, `Combinatorics.nondecUParkingFunctions`,
  `Combinatorics.nondecUParkingFunctions_def`, `Combinatorics.mem_nondecUParkingFunctions`,
  `Combinatorics.isUParkingFunction_witness_fin2`,
  `Combinatorics.not_isUParkingFunction_witness_fin2`:
  the finsets of all and nondecreasing `u`-parking functions, together with nontrivial witnesses
  on `Fin 2`.
* `Combinatorics.uParkingStaircaseEquiv`, `Combinatorics.uParkingStaircaseEquiv_apply`,
  `Combinatorics.uParkingStaircaseEquiv_symm_apply`,
  `Combinatorics.card_uParkingFunctions_staircase`:
  canonical equivalence with classical `parkingFunctions n` at `u i = i.1 + 1`.
* `Combinatorics.uParkingDiff`, `Combinatorics.uParkingDiff_def`,
  `Combinatorics.uParkingDiff_zero`, `Combinatorics.uParkingDiff_succ`,
  `Combinatorics.sum_uParkingDiff_filter_le`:
  successive difference vector and telescoping reconstruction for monotone thresholds.
* `Combinatorics.card_uParkingFunctions_arithProg`:
  arithmetic-progression `u`-parking enumeration `a * (a + n * b) ^ (n - 1)`.
* `Combinatorics.card_uParkingFunctions_pitmanStanley`:
  Pitman–Stanley plateau enumeration for `Δ(u) = (a, b^{n-k-1}, c, 0^{k-1})`.
* `Combinatorics.truncatedStaircase`, `Combinatorics.truncatedStaircase_def`,
  `Combinatorics.truncatedStaircase_apply`, `Combinatorics.monotone_truncatedStaircase`,
  `Combinatorics.one_le_truncatedStaircase`,
  `Combinatorics.card_uParkingFunctions_truncatedStaircase`,
  `Combinatorics.card_nondecUParkingFunctions_truncatedStaircase_zero`,
  `Combinatorics.card_nondecUParkingFunctions_truncatedStaircase_one`,
  `Combinatorics.card_nondecUParkingFunctions_truncatedStaircase_self_succ`,
  `Combinatorics.card_nondecUParkingFunctions_truncatedStaircase_succ`,
  `Combinatorics.mul_card_nondecUParkingFunctions_truncatedStaircase`,
  `Combinatorics.card_nondecUParkingFunctions_truncatedStaircase`,
  `Combinatorics.card_nondecUParkingFunctions_staircase`:
  truncated staircases, Pitman–Stanley specialization, Bailey's Catalan-triangle recurrence and
  closed form, and specialization to `catalan n`.

## References

* Douglas M. Chen, *On the Structure of Permutation Invariant Parking*, arXiv:2311.15699 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Generalized `u`-parking functions and basic API -/

/-- A `1`-indexed preference tuple `x : Fin n → ℕ` is a *generalized `u`-parking function* for a
threshold tuple `u : Fin n → ℕ` if `1 ≤ x i` for all `i : Fin n` and its nondecreasing
rearrangement `x ∘ Tuple.sort x` satisfies `(x ∘ Tuple.sort x) i ≤ u i` for all `i : Fin n`. -/
def IsUParkingFunction {n : ℕ} (u x : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, 1 ≤ x i) ∧ ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ u i

/-- Definitional unfolding of `Combinatorics.IsUParkingFunction`. -/
theorem isUParkingFunction_def {n : ℕ} (u x : Fin n → ℕ) :
    IsUParkingFunction u x =
      ((∀ i : Fin n, 1 ≤ x i) ∧ ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ u i) := by
  rfl

/-- Order-statistic characterization of `Combinatorics.IsUParkingFunction`. -/
theorem isUParkingFunction_iff {n : ℕ} {u x : Fin n → ℕ} :
    IsUParkingFunction u x ↔
      (∀ i : Fin n, 1 ≤ x i) ∧ ∀ i : Fin n, (x ∘ Tuple.sort x) i ≤ u i := by
  rfl

/-- Decidability instance for `Combinatorics.IsUParkingFunction`. -/
instance instDecidableIsUParkingFunction {n : ℕ} (u x : Fin n → ℕ) :
    Decidable (IsUParkingFunction u x) :=
  decidable_of_iff _ isUParkingFunction_iff.symm

/-- Generalized `u`-parking functions are invariant under permuting the coordinates of `x`. -/
@[simp, grind =]
theorem isUParkingFunction_comp_equiv {n : ℕ} (u x : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    IsUParkingFunction u (x ∘ σ) ↔ IsUParkingFunction u x := by
  have hsort : (x ∘ σ) ∘ Tuple.sort (x ∘ σ) = x ∘ Tuple.sort x :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  have hpos : (∀ i : Fin n, 1 ≤ (x ∘ σ) i) ↔ ∀ i : Fin n, 1 ≤ x i :=
    ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  simp only [isUParkingFunction_iff, hsort, hpos]

private lemma card_filter_comp_perm_le {n : ℕ} (z : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (b : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ (z ∘ σ) k ≤ b).card =
      (Finset.univ.filter fun k : Fin n ↦ z k ≤ b).card :=
  Finset.card_bij (fun k _ ↦ σ k) (fun k hk ↦ by simpa using hk)
    (fun _ _ _ _ h ↦ σ.injective h) (fun k hk ↦ ⟨σ.symm k, by simpa using hk, by simp⟩)

/-- Pointwise monotonicity of `Combinatorics.IsUParkingFunction`: decreasing `x` within positive
entries and increasing `u` preserves the `u`-parking property. -/
theorem isUParkingFunction_of_le {n : ℕ} {u v x y : Fin n → ℕ}
    (hx : IsUParkingFunction u x) (hy_pos : ∀ i : Fin n, 1 ≤ y i)
    (hyx : ∀ i : Fin n, y i ≤ x i) (huv : ∀ i : Fin n, u i ≤ v i) :
    IsUParkingFunction v y := by
  refine ⟨hy_pos, fun i ↦ ?_⟩
  let b := (x ∘ Tuple.sort x) i
  have hxb : (i : ℕ) < (Finset.univ.filter fun k : Fin n ↦ (x ∘ Tuple.sort x) k ≤ b).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).mpr le_rfl
  rw [card_filter_comp_perm_le] at hxb
  have hle_card :
      (Finset.univ.filter fun k : Fin n ↦ x k ≤ b).card ≤
        (Finset.univ.filter fun k : Fin n ↦ y k ≤ b).card :=
    Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact (hyx k).trans hk
  have hyb : (i : ℕ) < (Finset.univ.filter fun k : Fin n ↦ (y ∘ Tuple.sort y) k ≤ b).card := by
    rw [card_filter_comp_perm_le]; exact lt_of_lt_of_le hxb hle_card
  exact ((Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort y)).mp hyb).trans
    ((hx.2 i).trans (huv i))

/-- A nondecreasing tuple `x : Fin n → ℕ` is a `u`-parking function if and only if
`1 ≤ x i ≤ u i` for every `i : Fin n`. -/
theorem isUParkingFunction_of_monotone_iff {n : ℕ} {u x : Fin n → ℕ} (hx : Monotone x) :
    IsUParkingFunction u x ↔ (∀ i : Fin n, 1 ≤ x i) ∧ ∀ i : Fin n, x i ≤ u i := by
  simp [isUParkingFunction_iff, Tuple.sort_eq_refl_iff_monotone.mpr hx]

/-- The finset of all generalized `u`-parking functions of length `n`. -/
def uParkingFunctions {n : ℕ} (u : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (Finset.univ.sup u)).filter (IsUParkingFunction u)

/-- Definitional unfolding of `Combinatorics.uParkingFunctions`. -/
theorem uParkingFunctions_def {n : ℕ} (u : Fin n → ℕ) :
    uParkingFunctions u =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (Finset.univ.sup u)).filter
        (IsUParkingFunction u) := by
  rfl

@[simp, grind =]
theorem mem_uParkingFunctions {n : ℕ} {u x : Fin n → ℕ} :
    x ∈ uParkingFunctions u ↔ IsUParkingFunction u x := by
  rw [uParkingFunctions_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hx ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hx⟩⟩
  let j := (Tuple.sort x).symm i
  have hxj : x i = (x ∘ Tuple.sort x) j := by simp [j]
  exact Finset.mem_Icc.mpr ⟨hx.1 i, hxj ▸ (hx.2 j).trans (Finset.le_sup (Finset.mem_univ j))⟩

/-- The finset of nondecreasing generalized `u`-parking functions of length `n`. -/
def nondecUParkingFunctions {n : ℕ} (u : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (uParkingFunctions u).filter Monotone

/-- Definitional unfolding of `Combinatorics.nondecUParkingFunctions`. -/
theorem nondecUParkingFunctions_def {n : ℕ} (u : Fin n → ℕ) :
    nondecUParkingFunctions u = (uParkingFunctions u).filter Monotone := by
  rfl

@[simp, grind =]
theorem mem_nondecUParkingFunctions {n : ℕ} {u x : Fin n → ℕ} :
    x ∈ nondecUParkingFunctions u ↔ IsUParkingFunction u x ∧ Monotone x := by
  simp [nondecUParkingFunctions_def]

/-- Positive witness on `Fin 2`: `![1, 2]` is a generalized `(1, 2)`-parking function. -/
theorem isUParkingFunction_witness_fin2 :
    IsUParkingFunction (fun i : Fin 2 ↦ i.val + 1) ![1, 2] := by
  have hmono : Monotone (![1, 2] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [isUParkingFunction_of_monotone_iff hmono]
  exact ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp⟩

/-- Negative witness on `Fin 2`: `![2, 2]` is not a generalized `(1, 2)`-parking function. -/
theorem not_isUParkingFunction_witness_fin2 :
    ¬ IsUParkingFunction (fun i : Fin 2 ↦ i.val + 1) ![2, 2] := by
  have hmono : Monotone (![2, 2] : Fin 2 → ℕ) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp
  rw [isUParkingFunction_of_monotone_iff hmono]
  rintro ⟨_, hle⟩
  have h0 := hle 0
  simp at h0

/-! ### Classical staircase equivalence -/

private lemma staircase_sub_one_lt {n : ℕ} {x : Fin n → ℕ}
    (hx : IsUParkingFunction (fun i : Fin n ↦ i.val + 1) x) (i : Fin n) :
    x i - 1 < n := by
  let j := (Tuple.sort x).symm i
  have hxj : x i = (x ∘ Tuple.sort x) j := by simp [j]
  have hle : x i ≤ j.val + 1 := hxj ▸ hx.2 j
  have hpos : 1 ≤ x i := hx.1 i
  omega

/-- The affine-shift equivalence between `1`-indexed `(1, 2, …, n)`-parking functions and
classical `0`-indexed `parkingFunctions n`, sending `x` to `i ↦ x i - 1`. -/
def uParkingStaircaseEquiv (n : ℕ) :
    uParkingFunctions (fun i : Fin n ↦ i.val + 1) ≃ parkingFunctions n where
  toFun x :=
    ⟨fun i ↦ ⟨x.val i - 1, staircase_sub_one_lt (mem_uParkingFunctions.mp x.property) i⟩, by
      have hx := mem_uParkingFunctions.mp x.property
      let y : Fin n → Fin n := fun i ↦ ⟨x.val i - 1, staircase_sub_one_lt hx i⟩
      rw [mem_parkingFunctions, isParkingFunction_iff_comp_sort_le]
      have hx_eq : ∀ k : Fin n, x.val k = (y k).val + 1 := fun k ↦ by
        have := hx.1 k; dsimp only [y]; omega
      have hmono : Monotone (x.val ∘ Tuple.sort y) := fun a b hab ↦ by
        simp only [Function.comp_apply, hx_eq]
        exact Nat.add_le_add_right (Fin.le_def.mp (Tuple.monotone_sort y hab)) 1
      intro i
      have hi : (x.val ∘ Tuple.sort y) i ≤ i.val + 1 :=
        (Tuple.unique_monotone hmono (Tuple.monotone_sort x.val)).symm ▸ hx.2 i
      simp only [Function.comp_apply, hx_eq] at hi
      exact Fin.le_def.mpr (Nat.le_of_add_le_add_right hi)⟩
  invFun y :=
    ⟨fun i ↦ (y.val i).val + 1, by
      have hy := (isParkingFunction_iff_comp_sort_le y.val).mp (mem_parkingFunctions.mp y.property)
      let x : Fin n → ℕ := fun i ↦ (y.val i).val + 1
      rw [mem_uParkingFunctions, isUParkingFunction_iff]
      refine ⟨fun _ ↦ Nat.le_add_left 1 _, fun i ↦ ?_⟩
      have hmono : Monotone (x ∘ Tuple.sort y.val) := fun a b hab ↦
        Nat.add_le_add_right (Fin.le_def.mp (Tuple.monotone_sort y.val hab)) 1
      rw [Tuple.unique_monotone (Tuple.monotone_sort x) hmono]
      exact Nat.add_le_add_right (Fin.le_def.mp (hy i)) 1⟩
  left_inv x := by ext i; have := (mem_uParkingFunctions.mp x.property).1 i; dsimp only; omega
  right_inv y := by ext i; dsimp only; omega

@[simp, grind =]
theorem uParkingStaircaseEquiv_apply {n : ℕ}
    (x : uParkingFunctions (fun i : Fin n ↦ i.val + 1)) (i : Fin n) :
    ((uParkingStaircaseEquiv n x : Fin n → Fin n) i : ℕ) = (x : Fin n → ℕ) i - 1 := by
  rfl

@[simp, grind =]
theorem uParkingStaircaseEquiv_symm_apply {n : ℕ}
    (y : parkingFunctions n) (i : Fin n) :
    ((uParkingStaircaseEquiv n).symm y : Fin n → ℕ) i = ((y : Fin n → Fin n) i : ℕ) + 1 := by
  rfl

/-- The number of generalized `(1, 2, …, n)`-parking functions equals `(n + 1) ^ (n - 1)`. -/
theorem card_uParkingFunctions_staircase (n : ℕ) :
    (uParkingFunctions (fun i : Fin n ↦ i.val + 1)).card = (n + 1) ^ (n - 1) := by
  have hcard := Fintype.card_congr (uParkingStaircaseEquiv n)
  simp only [Fintype.card_coe] at hcard
  rw [hcard, card_parkingFunctions]

/-! ### Successive difference vector -/

/-- The successive difference vector `Δ(u) : Fin n → ℕ` of a threshold vector `u : Fin n → ℕ`,
with `Δ(u)_0 = u_0` and `Δ(u)_i = u_i - u_{i - 1}` for `i.1 > 0`. -/
def uParkingDiff {n : ℕ} (u : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦
    if h : i.val = 0 then u i
    else u i - u ⟨i.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans i.isLt⟩

/-- Definitional unfolding of `Combinatorics.uParkingDiff`. -/
theorem uParkingDiff_def {n : ℕ} (u : Fin n → ℕ) :
    uParkingDiff u = fun i ↦
      if h : i.val = 0 then u i
      else u i - u ⟨i.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans i.isLt⟩ := by
  rfl

@[simp, grind =]
theorem uParkingDiff_zero {n : ℕ} (u : Fin n → ℕ) (hn : 0 < n) :
    uParkingDiff u ⟨0, hn⟩ = u ⟨0, hn⟩ := by
  simp [uParkingDiff_def]

@[simp, grind =]
theorem uParkingDiff_succ {n : ℕ} (u : Fin n → ℕ) (m : ℕ) (hm : m + 1 < n) :
    uParkingDiff u ⟨m + 1, hm⟩ = u ⟨m + 1, hm⟩ - u ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  simp [uParkingDiff_def]

/-- Telescoping reconstruction of a nondecreasing threshold tuple `u` from its successive
difference vector `Combinatorics.uParkingDiff u`. -/
theorem sum_uParkingDiff_filter_le {n : ℕ} {u : Fin n → ℕ} (hu : Monotone u) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), uParkingDiff u j = u i := by
  suffices ∀ (m : ℕ) (hm : m < n),
      ∑ j ∈ Finset.univ.filter (· ≤ (⟨m, hm⟩ : Fin n)), uParkingDiff u j = u ⟨m, hm⟩ from
    this i.val i.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    have hset : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin n)) = {⟨0, hm⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton, uParkingDiff_zero]
  | succ m ih =>
    intro hm
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hset :
        Finset.univ.filter (· ≤ (⟨m + 1, hm⟩ : Fin n)) =
          insert (⟨m + 1, hm⟩ : Fin n) (Finset.univ.filter (· ≤ (⟨m, hm'⟩ : Fin n))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]
      omega
    have hnotmem : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (· ≤ (⟨m, hm'⟩ : Fin n)) := by
      simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnotmem, ih hm', uParkingDiff_succ]
    have hle : u ⟨m, hm'⟩ ≤ u ⟨m + 1, hm⟩ := hu (Fin.le_def.mpr (Nat.le_succ m))
    omega

/-! ### Arithmetic-progression `u`-parking enumeration -/

private lemma card_filter_lt_fin_upf {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.val := by
  rw [← Finset.card_range i.val]
  refine Finset.card_bij (fun k _ ↦ k.val)
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

private lemma isUParkingFunction_arithProg_iff_prefix {n a b : ℕ}
    (hn : 0 < n) (hb : 1 ≤ b) {x : Fin n → ℕ} (hx_pos : ∀ i : Fin n, 1 ≤ x i) :
    IsUParkingFunction (fun i : Fin n ↦ a + i.val * b) x ↔
      ∀ t < a + n * b, t < a + b * (Finset.univ.filter fun i : Fin n ↦ x i - 1 < t).card := by
  let z : Fin n → ℕ := fun i ↦ x i - 1
  have hxz : ∀ i : Fin n, x i = z i + 1 := fun i ↦ by have := hx_pos i; dsimp only [z]; omega
  have hmono : Monotone (x ∘ Tuple.sort z) := fun i j hij ↦ by
    simp only [Function.comp_apply, hxz]; exact Nat.add_le_add_right (Tuple.monotone_sort z hij) 1
  have hsort_eq : x ∘ Tuple.sort x = x ∘ Tuple.sort z :=
    Tuple.unique_monotone (Tuple.monotone_sort x) hmono
  have hcard_sort : ∀ t : ℕ,
      (Finset.univ.filter fun i : Fin n ↦ z i < t).card =
        (Finset.univ.filter fun i : Fin n ↦ (z ∘ Tuple.sort z) i < t).card := fun t ↦
    Finset.card_bij (fun i _ ↦ (Tuple.sort z).symm i) (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ (Tuple.sort z).symm.injective h)
      (fun i hi ↦ ⟨Tuple.sort z i, by simpa using hi, by simp⟩)
  rw [isUParkingFunction_iff, and_iff_right hx_pos, hsort_eq]
  change (∀ i : Fin n, x (Tuple.sort z i) ≤ a + i.val * b) ↔
    ∀ t < a + n * b, t < a + b * (Finset.univ.filter fun i : Fin n ↦ z i < t).card
  simp only [hxz]
  constructor
  · intro hord t ht
    rw [hcard_sort]
    let m := (Finset.univ.filter fun i : Fin n ↦ (z ∘ Tuple.sort z) i < t).card
    change t < a + b * m
    rcases lt_or_ge m n with hmn | hmn
    · have hge : t ≤ z (Tuple.sort z ⟨m, hmn⟩) := by
        by_contra hlt; push Not at hlt
        exact lt_irrefl m ((Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort z)
          (j := ⟨m, hmn⟩)).mpr hlt)
      have hord_m : z (Tuple.sort z ⟨m, hmn⟩) + 1 ≤ a + m * b := hord ⟨m, hmn⟩
      have hbm : m * b = b * m := Nat.mul_comm m b
      omega
    · have hnb : n * b ≤ b * m := by rw [Nat.mul_comm n b]; exact Nat.mul_le_mul_left b hmn
      omega
  · intro hpref i
    have htop_lt : a + (n - 1) * b < a + n * b := by
      have : (n - 1) * b + b = n * b := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
      omega
    have htop := hpref (a + (n - 1) * b) htop_lt
    have hfull_card :
        n ≤ (Finset.univ.filter fun k : Fin n ↦ z k < a + (n - 1) * b).card := by
      by_contra hlt; push Not at hlt
      let C := (Finset.univ.filter fun k : Fin n ↦ z k < a + (n - 1) * b).card
      have hC_lt : C < n := hlt
      have hmul : b * C ≤ (n - 1) * b :=
        (Nat.mul_le_mul_left b (by omega)).trans (Nat.mul_comm b (n - 1)).le
      change a + (n - 1) * b < a + b * C at htop
      omega
    have hfull : (Finset.univ.filter fun k : Fin n ↦ z k < a + (n - 1) * b) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hle_n : (Finset.univ.filter fun k : Fin n ↦ z k < a + (n - 1) * b).card ≤ n := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
      simp only [Fintype.card_fin]; omega
    have hz_lt_L : z (Tuple.sort z i) < a + n * b := by
      have hmem : Tuple.sort z i ∈ Finset.univ.filter fun k : Fin n ↦ z k < a + (n - 1) * b := by
        rw [hfull]; exact Finset.mem_univ _
      have := (Finset.mem_filter.mp hmem).2; omega
    have hpi := hpref (z (Tuple.sort z i)) hz_lt_L
    rw [hcard_sort] at hpi
    have hcard_le :
        (Finset.univ.filter fun k : Fin n ↦ (z ∘ Tuple.sort z) k < z (Tuple.sort z i)).card ≤
          i.val := by
      rw [← card_filter_lt_fin_upf i]
      refine Finset.card_le_card fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
      by_contra hkge; push Not at hkge; exact not_lt_of_ge (Tuple.monotone_sort z hkge) hk
    have hmul :
        b * (Finset.univ.filter fun k : Fin n ↦ (z ∘ Tuple.sort z) k < z (Tuple.sort z i)).card ≤
          i.val * b := by rw [Nat.mul_comm i.val b]; exact Nat.mul_le_mul_left b hcard_le
    omega

private lemma mod_inj_on_Ico_upf {t d m : ℕ} (hd : d ≤ m) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Ico t (t + d)) (hr₂ : r₂ ∈ Finset.Ico t (t + d))
    (hmod : r₁ % m = r₂ % m) : r₁ = r₂ := by
  have h1 := Finset.mem_Ico.mp hr₁
  have h2 := Finset.mem_Ico.mp hr₂
  have h1' : r₁ = m * (r₁ / m) + r₁ % m := (Nat.div_add_mod r₁ m).symm
  have h2' : r₂ = m * (r₂ / m) + r₂ % m := (Nat.div_add_mod r₂ m).symm
  have hq : r₁ / m = r₂ / m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_left m hlt; rw [Nat.mul_succ] at this; omega
    · have := Nat.mul_le_mul_left m hgt; rw [Nat.mul_succ] at this; omega
  rw [h1', h2', hq, hmod]

private lemma exists_mem_Ico_mod_eq (t : ℕ) {L s : ℕ} (hs : s < L) :
    ∃ r ∈ Finset.Ico t (t + L), r % L = s := by
  have hL : 0 < L := by omega
  have htm : t % L < L := Nat.mod_lt t hL
  refine ⟨t + (s + L - t % L) % L,
    Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hL) t⟩, ?_⟩
  calc (t + (s + L - t % L) % L) % L
      = (t % L + (s + L - t % L) % L % L) % L := Nat.add_mod _ _ _
    _ = (t % L + (s + L - t % L) % L) % L := by rw [Nat.mod_mod]
    _ = (t % L + (s + L - t % L)) % L := Nat.add_mod_mod _ _ _
    _ = (s + L) % L := by rw [show t % L + (s + L - t % L) = s + L by omega]
    _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs]

private lemma discrete_ivt_first_hit {g : ℕ → ℤ} {t₀ : ℕ} {target : ℤ}
    (h0 : target ≤ g t₀) (hstep : ∀ r : ℕ, g r - 1 ≤ g (r + 1)) (k : ℕ) :
    (∀ s ∈ Finset.Ico t₀ (t₀ + k), target < g s) ∨
      ∃ t ∈ Finset.Ico t₀ (t₀ + k), g t = target := by
  induction k with
  | zero => exact Or.inl fun s hs ↦ by simp at hs
  | succ k ih =>
    rcases ih with hgt | ⟨t, ht, hgt⟩
    · have hge_end : target ≤ g (t₀ + k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simpa using h0
        · have hprev := hgt (t₀ + (k - 1)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have hst := hstep (t₀ + (k - 1))
          rw [show t₀ + (k - 1) + 1 = t₀ + k by omega] at hst; omega
      rcases lt_or_eq_of_le hge_end with hlt | heq
      · refine Or.inl fun s hs ↦ ?_
        rw [Finset.mem_Ico] at hs
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs.2) with hslt | rfl
        · exact hgt s (Finset.mem_Ico.mpr ⟨hs.1, hslt⟩)
        · exact hlt
      · exact Or.inr ⟨t₀ + k, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, heq.symm⟩
    · rw [Finset.mem_Ico] at ht
      exact Or.inr ⟨t, Finset.mem_Ico.mpr ⟨ht.1, by omega⟩, hgt⟩

private def IsGoodArithZMod {n L : ℕ} (a b : ℕ) (w : Fin n → ZMod L) : Prop :=
  ∀ d < L, d < a + b * (Finset.univ.filter fun i : Fin n ↦ (w i).val < d).card

private instance instDecidableIsGoodArithZMod {n L : ℕ} (a b : ℕ) (w : Fin n → ZMod L) :
    Decidable (IsGoodArithZMod a b w) := by
  unfold IsGoodArithZMod; infer_instance

private def arithWalk {n L : ℕ} (b : ℕ) (y : Fin n → ZMod L) (t : ℕ) : ℤ :=
  ∑ r ∈ Finset.range t,
    ((b : ℤ) * ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % L).card : ℤ) - 1)

private lemma arithProg_walk_props {n a b L : ℕ} [NeZero L] (hL : L = a + n * b)
    (y : Fin n → ZMod L) :
    (∀ r : ℕ, arithWalk b y r - 1 ≤ arithWalk b y (r + 1)) ∧
    (∀ t : ℕ, arithWalk b y (t + L) = arithWalk b y t - (a : ℤ)) ∧
    (∀ t : ℕ, IsGoodArithZMod a b (fun i ↦ y i + -(t : ZMod L)) ↔
      ∀ u ∈ Finset.Ico t (t + L), arithWalk b y (t + L) < arithWalk b y u) := by
  have hL_pos : 0 < L := NeZero.pos L
  let cnt : ℕ → ℤ := fun r ↦
    (b : ℤ) * ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % L).card : ℤ) - 1
  have hstep : ∀ r : ℕ, arithWalk b y r - 1 ≤ arithWalk b y (r + 1) := fun r ↦ by
    have hcnt : -1 ≤ cnt r := by
      dsimp only [cnt]
      have : (0 : ℤ) ≤ (b : ℤ) *
          ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % L).card : ℤ) := by positivity
      linarith
    simp only [arithWalk, Finset.sum_range_succ]; linarith
  have hperiod : ∀ t : ℕ, arithWalk b y (t + L) = arithWalk b y t - (a : ℤ) := fun t ↦ by
    have hsplit : arithWalk b y (t + L) = arithWalk b y t + ∑ r ∈ Finset.Ico t (t + L), cnt r := by
      simp only [arithWalk, cnt, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right t L)]
    have hmod_bij :
        ∑ r ∈ Finset.Ico t (t + L),
            ((Finset.univ.filter fun i : Fin n ↦ (y i).val = r % L).card : ℤ) =
          ∑ s ∈ Finset.range L,
            ((Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card : ℤ) :=
      Finset.sum_bij (fun r _ ↦ r % L)
        (fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt r hL_pos))
        (fun r₁ hr₁ r₂ hr₂ hmod ↦ mod_inj_on_Ico_upf le_rfl hr₁ hr₂ hmod)
        (fun s hs ↦ by
          obtain ⟨r, hr, hrm⟩ := exists_mem_Ico_mod_eq t (Finset.mem_range.mp hs)
          exact ⟨r, hr, hrm⟩) (fun _ _ ↦ rfl)
    have htot : ∑ s ∈ Finset.range L,
        (Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card = n := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range L).biUnion
            (fun s ↦ Finset.univ.filter fun i : Fin n ↦ (y i).val = s) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          exact ⟨(y i).val, ZMod.val_lt (y i), rfl⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · exact fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hsum_cnt : ∑ r ∈ Finset.Ico t (t + L), cnt r = -(a : ℤ) := by
      simp only [cnt, Finset.sum_sub_distrib, ← Finset.mul_sum, hmod_bij, Finset.sum_const,
        Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
      have htotZ : (∑ s ∈ Finset.range L,
          ((Finset.univ.filter fun i : Fin n ↦ (y i).val = s).card : ℤ)) = n :=
        mod_cast htot
      rw [htotZ]
      have hLZ : (L : ℤ) = (a : ℤ) + (n : ℤ) * (b : ℤ) := by rw [hL]; push_cast; ring
      linarith
    linarith
  have hdiff : ∀ t d : ℕ, d ≤ L →
      arithWalk b y (t + d) - arithWalk b y t =
        (b : ℤ) * ((Finset.univ.filter fun i : Fin n ↦
          (y i + -(t : ZMod L)).val < d).card : ℤ) - (d : ℤ) := fun t d hd ↦ by
    have hsplit : arithWalk b y (t + d) - arithWalk b y t = ∑ r ∈ Finset.Ico t (t + d), cnt r := by
      have h := Finset.sum_range_add_sum_Ico cnt (Nat.le_add_right t d)
      simp only [arithWalk]; linarith
    rw [hsplit]
    simp only [cnt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    congr 2; norm_cast; rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, ⟨htr, hrtd⟩, hir⟩
        have hcast : y i = (r : ZMod L) := by
          rw [← ZMod.natCast_zmod_val (y i), hir, ZMod.natCast_mod]
        have hsub : y i + -(t : ZMod L) = ((r - t : ℕ) : ZMod L) := by
          rw [hcast, ← sub_eq_add_neg, Nat.cast_sub htr]
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]; omega
      · intro hlt
        let s := (y i + -(t : ZMod L)).val
        refine ⟨t + s, ⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
        have hcast : ((t + s : ℕ) : ZMod L) = y i := by push_cast; simp [s]
        rw [← hcast, ZMod.val_natCast]
    · exact fun r₁ hr₁ r₂ hr₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne (mod_inj_on_Ico_upf hd hr₁ hr₂
          ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))
  refine ⟨hstep, hperiod, fun t ↦ ?_⟩
  rw [IsGoodArithZMod, hperiod t]
  constructor
  · intro h u hu
    rw [Finset.mem_Ico] at hu
    have hdL : u - t < L := by omega
    have hd_ineq := h (u - t) hdL
    have hd_diff := hdiff t (u - t) hdL.le
    rw [show t + (u - t) = u by omega] at hd_diff; omega
  · intro h d hdL
    have hu_gt := h (t + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
    have hd_diff := hdiff t d hdL.le; omega

private lemma card_good_shifts_arithProg {n a b L : ℕ} [NeZero L] (hL : L = a + n * b)
    (ha : 1 ≤ a) (y : Fin n → ZMod L) :
    (Finset.univ.filter fun c : ZMod L ↦ IsGoodArithZMod a b (fun i ↦ y i + c)).card = a := by
  have hL_pos : 0 < L := NeZero.pos L
  obtain ⟨hstep, hperiod, hgood_iff⟩ := arithProg_walk_props hL y
  have hne_range : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hL_pos⟩
  let m₀ : ℤ := ((Finset.range L).image (arithWalk b y)).min' (hne_range.image _)
  have hm₀_mem : m₀ ∈ (Finset.range L).image (arithWalk b y) := Finset.min'_mem _ _
  have hm₀_le : ∀ u < L, m₀ ≤ arithWalk b y u := fun u hu ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu))
  let mins := (Finset.range L).filter fun u ↦ arithWalk b y u = m₀
  have hmins_ne : mins.Nonempty := by
    obtain ⟨u, hu, hgu⟩ := Finset.mem_image.mp hm₀_mem
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hgu⟩⟩
  let t₀ : ℕ := mins.min' hmins_ne
  have ht₀_mem : t₀ ∈ mins := Finset.min'_mem mins hmins_ne
  have ht₀_lt : t₀ < L := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
  have ht₀_val : arithWalk b y t₀ = m₀ := (Finset.mem_filter.mp ht₀_mem).2
  have ht₀_strict : ∀ u < t₀, m₀ < arithWalk b y u := fun u hu ↦
    lt_of_le_of_ne (hm₀_le u (hu.trans ht₀_lt)) fun heq ↦
      not_lt_of_ge (Finset.min'_le mins u
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans ht₀_lt), heq.symm⟩)) hu
  have hgt_base : ∀ u ∈ Finset.Ico t₀ (t₀ + L), m₀ - (a : ℤ) < arithWalk b y u := fun u hu ↦ by
    rw [Finset.mem_Ico] at hu
    rcases lt_or_ge u L with huL | huL
    · have := hm₀_le u huL; omega
    · have hstr := ht₀_strict (u - L) (by omega)
      have hper := hperiod (u - L)
      rw [show u - L + L = u by omega] at hper; omega
  have hhitting : ∀ v < a,
      ((Finset.Ico t₀ (t₀ + L)).filter fun t ↦ arithWalk b y t = m₀ - (v : ℤ)).Nonempty :=
    fun v hv ↦ by
      have h0_le : m₀ - (v : ℤ) ≤ arithWalk b y t₀ := by rw [ht₀_val]; omega
      rcases discrete_ivt_first_hit h0_le hstep L with hall | ⟨t, ht, hgt⟩
      · exfalso
        have hlast := hall (t₀ + (L - 1)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have hst := hstep (t₀ + (L - 1))
        rw [show t₀ + (L - 1) + 1 = t₀ + L by omega, hperiod t₀, ht₀_val] at hst; omega
      · exact ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
  let goodIdx := (Finset.Ico t₀ (t₀ + L)).filter fun t ↦
    ∀ u ∈ Finset.Ico t (t + L), arithWalk b y (t + L) < arithWalk b y u
  have hbij_mod :
      (Finset.univ.filter fun c : ZMod L ↦ IsGoodArithZMod a b (fun i ↦ y i + c)).card =
        goodIdx.card := by
    symm
    refine Finset.card_bij (fun t _ ↦ -(t : ZMod L))
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hgood_iff t).mpr (Finset.mem_filter.mp ht).2⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun c hc ↦ ?_)
    · have hval := congrArg ZMod.val (neg_injective heq)
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact mod_inj_on_Ico_upf le_rfl (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 hval
    · obtain ⟨t, ht_ico, ht_mod⟩ := exists_mem_Ico_mod_eq t₀ (ZMod.val_lt (-c))
      have ht_cast : -(t : ZMod L) = c := by
        have h1 : (t : ZMod L) = -c := by
          rw [← ZMod.natCast_mod t L, ht_mod, ZMod.natCast_zmod_val]
        rw [h1, neg_neg]
      refine ⟨t, Finset.mem_filter.mpr ⟨ht_ico, (hgood_iff t).mp ?_⟩, ht_cast⟩
      rw [ht_cast]; exact (Finset.mem_filter.mp hc).2
  rw [hbij_mod, ← Finset.card_range a]
  symm
  refine Finset.card_bij
    (fun v hv ↦ ((Finset.Ico t₀ (t₀ + L)).filter fun t ↦ arithWalk b y t = m₀ - (v : ℤ)).min'
      (hhitting v (Finset.mem_range.mp hv)))
    (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · have hv_lt : v < a := Finset.mem_range.mp hv
    let S := (Finset.Ico t₀ (t₀ + L)).filter fun t ↦ arithWalk b y t = m₀ - (v : ℤ)
    let τ := S.min' (hhitting v hv_lt)
    have hτ_mem : τ ∈ S := Finset.min'_mem S (hhitting v hv_lt)
    have hτ_ico : τ ∈ Finset.Ico t₀ (t₀ + L) := (Finset.mem_filter.mp hτ_mem).1
    have hτ_val : arithWalk b y τ = m₀ - (v : ℤ) := (Finset.mem_filter.mp hτ_mem).2
    have hτ_before : ∀ s ∈ Finset.Ico t₀ τ, m₀ - (v : ℤ) < arithWalk b y s := by
      have hτ_ge : t₀ ≤ τ := (Finset.mem_Ico.mp hτ_ico).1
      have h0_le : m₀ - (v : ℤ) ≤ arithWalk b y t₀ := by rw [ht₀_val]; omega
      rcases discrete_ivt_first_hit h0_le hstep (τ - t₀) with hall | ⟨s, hs, hgs⟩
      · rwa [Nat.add_sub_of_le hτ_ge] at hall
      · exfalso
        rw [Nat.add_sub_of_le hτ_ge, Finset.mem_Ico] at hs
        exact not_lt_of_ge (Finset.min'_le S s (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hs.1, hs.2.trans (Finset.mem_Ico.mp hτ_ico).2⟩, hgs⟩)) hs.2
    refine Finset.mem_filter.mpr ⟨hτ_ico, fun u hu ↦ ?_⟩
    change arithWalk b y (τ + L) < arithWalk b y u
    have hu' : u ∈ Finset.Ico τ (τ + L) := hu
    rw [hperiod τ, hτ_val]
    rw [Finset.mem_Ico] at hu' hτ_ico
    rcases lt_or_ge u (t₀ + L) with hu_lt | hu_ge
    · have := hgt_base u (Finset.mem_Ico.mpr ⟨hτ_ico.1.trans hu'.1, hu_lt⟩); omega
    · have hs_gt := hτ_before (u - L) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hper := hperiod (u - L)
      rw [show u - L + L = u by omega] at hper; omega
  · have hm₁ := (Finset.mem_filter.mp (Finset.min'_mem _ (hhitting v₁ (Finset.mem_range.mp hv₁)))).2
    have hm₂ := (Finset.mem_filter.mp (Finset.min'_mem _ (hhitting v₂ (Finset.mem_range.mp hv₂)))).2
    rw [heq] at hm₁; omega
  · obtain ⟨ht_ico, ht_good⟩ := Finset.mem_filter.mp ht
    have ht_gt : m₀ - (a : ℤ) < arithWalk b y t := hgt_base t ht_ico
    have ht_le : arithWalk b y t ≤ m₀ := by
      rw [Finset.mem_Ico] at ht_ico
      rcases eq_or_lt_of_le ht_ico.1 with rfl | hlt
      · exact ht₀_val.le
      · have hu_gt := ht_good (t₀ + L) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rw [hperiod t₀, hperiod t, ht₀_val] at hu_gt; omega
    let v : ℕ := (m₀ - arithWalk b y t).toNat
    have hv_val : arithWalk b y t = m₀ - (v : ℤ) := by omega
    have hv_lt : v < a := by omega
    refine ⟨v, Finset.mem_range.mpr hv_lt, ?_⟩
    let S := (Finset.Ico t₀ (t₀ + L)).filter fun s ↦ arithWalk b y s = m₀ - (v : ℤ)
    refine le_antisymm (Finset.min'_le S t (Finset.mem_filter.mpr ⟨ht_ico, hv_val⟩)) ?_
    refine Finset.le_min' S (hhitting v hv_lt) _ fun s hs ↦ ?_
    by_contra hst; push Not at hst
    obtain ⟨hs_ico, hs_val⟩ := Finset.mem_filter.mp hs
    rw [Finset.mem_Ico] at hs_ico ht_ico
    have hu_gt := ht_good (s + L) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hperiod s, hperiod t, hs_val, hv_val] at hu_gt; omega

private lemma arithProg_entry_sub_one_lt {n a b : ℕ} (hb : 1 ≤ b) {x : Fin n → ℕ}
    (hx : IsUParkingFunction (fun i : Fin n ↦ a + i.val * b) x) (i : Fin n) :
    x i - 1 < a + n * b := by
  let j := (Tuple.sort x).symm i
  have hxj : x i = (x ∘ Tuple.sort x) j := by simp [j]
  have hj : (x ∘ Tuple.sort x) j ≤ a + j.val * b := hx.2 j
  have hpos := hx.1 i
  have hjb : j.val * b < n * b := Nat.mul_lt_mul_of_pos_right j.isLt hb
  omega

/-- **Arithmetic-progression `u`-parking enumeration**: for `n ≥ 1`, `a ≥ 1`, and
`u i = a + i.1 * b`, the number of `u`-parking functions of length `n` is
`a * (a + n * b) ^ (n - 1)`. -/
theorem card_uParkingFunctions_arithProg {n a b : ℕ} (hn : 0 < n) (ha : 1 ≤ a) :
    (uParkingFunctions (fun i : Fin n ↦ a + i.val * b)).card = a * (a + n * b) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hu_eq : (fun i : Fin n ↦ a + i.val * 0) = fun _ : Fin n ↦ a := by funext i; simp
    rw [hu_eq]
    have hset : uParkingFunctions (fun _ : Fin n ↦ a) =
        Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 a := by
      ext x
      simp only [mem_uParkingFunctions, isUParkingFunction_iff, Fintype.mem_piFinset,
        Finset.mem_Icc]
      refine ⟨fun hx i ↦ ?_, fun hx ↦ ⟨fun i ↦ (hx i).1, fun i ↦ (hx (Tuple.sort x i)).2⟩⟩
      let j := (Tuple.sort x).symm i
      have hxj : x i = (x ∘ Tuple.sort x) j := by simp [j]
      exact ⟨hx.1 i, hxj ▸ hx.2 j⟩
    rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.card_Icc, show a + 1 - 1 = a by omega]
    have hpow : a ^ n = a * a ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ, mul_comm]
    simpa using hpow
  · classical
    let L := a + n * b
    have hL_pos : 0 < L := by omega
    have hL_ne : NeZero L := ⟨by omega⟩
    let G := Finset.univ.filter fun w : Fin n → ZMod L ↦ IsGoodArithZMod a b w
    have hcard_upf : (uParkingFunctions (fun i : Fin n ↦ a + i.val * b)).card = G.card := by
      refine Finset.card_bij (fun x _ i ↦ ((x i - 1 : ℕ) : ZMod L))
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun w hw ↦ ?_)
      · have hx' := mem_uParkingFunctions.mp hx
        have hval : ∀ i : Fin n, (((x i - 1 : ℕ) : ZMod L)).val = x i - 1 := fun i ↦
          ZMod.val_natCast_of_lt (arithProg_entry_sub_one_lt hb hx' i)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [IsGoodArithZMod]; simp only [hval]
        exact (isUParkingFunction_arithProg_iff_prefix hn hb hx'.1).mp hx'
      · have hx₁' := mem_uParkingFunctions.mp hx₁
        have hx₂' := mem_uParkingFunctions.mp hx₂
        funext i
        have hi := congrArg ZMod.val (congrFun heq i)
        rw [ZMod.val_natCast_of_lt (arithProg_entry_sub_one_lt hb hx₁' i),
          ZMod.val_natCast_of_lt (arithProg_entry_sub_one_lt hb hx₂' i)] at hi
        have := hx₁'.1 i; have := hx₂'.1 i; omega
      · let x : Fin n → ℕ := fun i ↦ (w i).val + 1
        have hx_pos : ∀ i : Fin n, 1 ≤ x i := fun _ ↦ Nat.le_add_left 1 _
        have hx_sub : ∀ i : Fin n, x i - 1 = (w i).val := fun _ ↦ Nat.add_sub_cancel _ _
        have hw_good := (Finset.mem_filter.mp hw).2
        rw [IsGoodArithZMod] at hw_good
        have hx_upf : IsUParkingFunction (fun i : Fin n ↦ a + i.val * b) x := by
          rw [isUParkingFunction_arithProg_iff_prefix hn hb hx_pos]
          simpa only [hx_sub] using hw_good
        refine ⟨x, mem_uParkingFunctions.mpr hx_upf, funext fun i ↦ ?_⟩
        rw [hx_sub, ZMod.natCast_zmod_val]
    rw [hcard_upf]
    let P := (Finset.univ : Finset ((Fin n → ZMod L) × ZMod L)).filter fun yc ↦
      IsGoodArithZMod a b (fun i ↦ yc.1 i + yc.2)
    have hP_shear : P.card = G.card * L := by
      have hprod_card : (G ×ˢ (Finset.univ : Finset (ZMod L))).card = G.card * L := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]
      rw [← hprod_card]
      refine Finset.card_bij (fun yc _ ↦ (fun i ↦ yc.1 i + yc.2, yc.2))
        (fun yc hyc ↦ by
          simp only [P, G, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            and_true] at hyc ⊢
          exact hyc)
        (fun yc₁ _ yc₂ _ heq ↦ ?_) (fun wc hwc ↦ ?_)
      · have h2 : yc₁.2 = yc₂.2 := by simpa using congrArg Prod.snd heq
        have h1 : yc₁.1 = yc₂.1 := funext fun i ↦ by
          have hi : yc₁.1 i + yc₁.2 = yc₂.1 i + yc₂.2 := congrFun (congrArg Prod.fst heq) i
          rw [h2] at hi; exact add_right_cancel hi
        exact Prod.ext h1 h2
      · simp only [G, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hwc
        refine ⟨(fun i ↦ wc.1 i - wc.2, wc.2), ?_, by ext i <;> simp⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel]; exact hwc
    have hP_fiber : P.card = L ^ n * a := by
      let U : Finset (Fin n → ZMod L) := Finset.univ
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ y ∈ U, (P.filter fun yc ↦ yc.1 = y).card = a := fun y _ ↦ by
        rw [← @card_good_shifts_arithProg n a b L hL_ne rfl ha y]
        refine Finset.card_bij (fun yc _ ↦ yc.2)
          (fun yc hyc ↦ by
            obtain ⟨hyc1, hyc2⟩ := Finset.mem_filter.mp hyc
            have hg := (Finset.mem_filter.mp hyc1).2
            rw [hyc2] at hg
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
          (fun yc₁ hyc₁ yc₂ hyc₂ h2 ↦
            Prod.ext ((Finset.mem_filter.mp hyc₁).2.trans (Finset.mem_filter.mp hyc₂).2.symm) h2)
          (fun c hc ↦ ⟨(y, c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩, rfl⟩)
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, smul_eq_mul]
    have hL_pow : L ^ n = L ^ (n - 1) * L := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ]
    refine Nat.eq_of_mul_eq_mul_right hL_pos ?_
    calc G.card * L = P.card := hP_shear.symm
      _ = L ^ n * a := hP_fiber
      _ = (a * L ^ (n - 1)) * L := by rw [hL_pow]; ring

/-! ### Pitman–Stanley plateau enumeration -/

private def plateauVec (m r a b c : ℕ) : Fin m → ℕ :=
  fun i ↦ if i.val < m - r then a + i.val * b else a + (m - r - 1) * b + c

private lemma eq_plateauVec_of_uParkingDiff {n k a b c : ℕ} {u : Fin n → ℕ}
    (hu_mono : Monotone u) (hk_pos : 1 ≤ k) (hk_le : k ≤ n - 1)
    (h0 : uParkingDiff u ⟨0, by omega⟩ = a)
    (hmid : ∀ i : Fin n, 1 ≤ i.val → i.val < n - k → uParkingDiff u i = b)
    (hc : uParkingDiff u ⟨n - k, by omega⟩ = c)
    (htail : ∀ i : Fin n, n - k < i.val → uParkingDiff u i = 0) :
    u = plateauVec n k a b c := by
  suffices ∀ (m : ℕ) (hm : m < n), u ⟨m, hm⟩ = plateauVec n k a b c ⟨m, hm⟩ from
    funext fun i ↦ this i.val i.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    have hnk : 0 < n - k := by omega
    have hu0 : u ⟨0, hm⟩ = a := by rw [← uParkingDiff_zero u hm]; exact h0
    simp [plateauVec, hnk, hu0]
  | succ m ih =>
    intro hm
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hle : u ⟨m, hm'⟩ ≤ u ⟨m + 1, hm⟩ := hu_mono (Fin.le_def.mpr (Nat.le_succ m))
    have hstep : u ⟨m + 1, hm⟩ = u ⟨m, hm'⟩ + uParkingDiff u ⟨m + 1, hm⟩ := by
      rw [uParkingDiff_succ]; omega
    rw [hstep, ih hm']
    dsimp only [plateauVec]
    rcases lt_trichotomy (m + 1) (n - k) with hlt | heq | hgt
    · have hm_lt : m < n - k := by omega
      have hd := hmid ⟨m + 1, hm⟩ (Nat.le_add_left 1 m) hlt
      simp only [hm_lt, hlt, ↓reduceIte, hd]; ring
    · have hm_lt : m < n - k := by omega
      have hidx : (⟨m + 1, hm⟩ : Fin n) = ⟨n - k, by omega⟩ := Fin.ext heq
      have hval : uParkingDiff u ⟨m + 1, hm⟩ = c := hidx ▸ hc
      rw [hval]
      simp only [hm_lt, heq, lt_irrefl, ↓reduceIte]
      rw [show m = n - k - 1 by omega]
    · have hnot : ¬ m + 1 < n - k := by omega
      have hm_not : ¬ m < n - k := by omega
      have hd := htail ⟨m + 1, hm⟩ hgt
      simp [hm_not, hnot, hd]

private lemma plateauVec_self_eq {m r : ℕ} (hr_pos : 1 ≤ r) (hr_le : r ≤ m - 1) (a b : ℕ) :
    plateauVec m r a b b = plateauVec m (r - 1) a b 0 := by
  funext i
  dsimp only [plateauVec]
  have hm_r : 1 ≤ m - r := by omega
  have hmul : (m - r - 1) * b + b = (m - r) * b := by
    calc (m - r - 1) * b + b = (m - r - 1 + 1) * b := by ring
      _ = (m - r) * b := by rw [Nat.sub_add_cancel hm_r]
  rw [show m - (r - 1) = m - r + 1 by omega]
  rcases lt_trichotomy i.val (m - r) with hlt | heq | hgt
  · have hlt2 : i.val < m - r + 1 := by omega
    simp [hlt, hlt2]
  · have hlt2 : m - r < m - r + 1 := by omega
    simp only [heq, lt_irrefl, hlt2, ↓reduceIte]
    rw [add_assoc, hmul]
  · have h1 : ¬ i.val < m - r := by omega
    have h2 : ¬ i.val < m - r + 1 := by omega
    simp only [h1, h2, ↓reduceIte, add_zero]
    rw [add_assoc, hmul, Nat.add_sub_cancel]

private lemma sort_split_partition {m s M : ℕ} (hs_le : s ≤ m) {S : Finset (Fin m)}
    (eC : Fin (m - s) ≃ {i : Fin m // i ∈ Sᶜ}) (eS : Fin s ≃ {i : Fin m // i ∈ S})
    (x : Fin m → ℕ) (hC : ∀ l : Fin (m - s), x (eC l).val ≤ M)
    (hS : ∀ q : Fin s, M < x (eS q).val) :
    let y : Fin (m - s) → ℕ := fun l ↦ x (eC l).val
    let z : Fin s → ℕ := fun q ↦ x (eS q).val
    (∀ l : Fin (m - s), (y ∘ Tuple.sort y) l =
      (x ∘ Tuple.sort x) ⟨l.val, lt_of_lt_of_le l.isLt (Nat.sub_le m s)⟩) ∧
    (∀ q : Fin s, (z ∘ Tuple.sort z) q = (x ∘ Tuple.sort x) ⟨m - s + q.val, by omega⟩) := by
  classical
  let y : Fin (m - s) → ℕ := fun l ↦ x (eC l).val
  let z : Fin s → ℕ := fun q ↦ x (eS q).val
  let splitIdx : Fin m ≃ Fin (m - s) ⊕ Fin s :=
    { toFun := fun k ↦
        if hk : k.val < m - s then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨k.val - (m - s), by omega⟩
      invFun := Sum.elim (fun l ↦ ⟨l.val, by omega⟩) (fun q ↦ ⟨m - s + q.val, by omega⟩)
      left_inv := fun k ↦ by by_cases hk : k.val < m - s <;> simp [hk, Fin.ext_iff]; omega
      right_inv := by
        rintro (l | q)
        · simp [l.isLt]
        · have hnot : ¬ m - s + q.val < m - s := by omega
          simp [hnot] }
  let joinSet : {i : Fin m // i ∈ Sᶜ} ⊕ {i : Fin m // i ∈ S} ≃ Fin m :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ∈ S then Sum.inr ⟨i, hi⟩ else Sum.inl ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := by rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp [hi, Finset.mem_compl.mp]
      right_inv := fun i ↦ by by_cases hi : i ∈ S <;> simp [hi] }
  let σ : Equiv.Perm (Fin m) :=
    splitIdx.trans ((Equiv.sumCongr (Tuple.sort y) (Tuple.sort z)).trans
      ((Equiv.sumCongr eC eS).trans joinSet))
  have hσ_left : ∀ (k : Fin m) (hk : k.val < m - s),
      x (σ k) = (y ∘ Tuple.sort y) ⟨k.val, hk⟩ := fun k hk ↦ by simp [σ, splitIdx, joinSet, hk, y]
  have hσ_right : ∀ (k : Fin m) (hk : m - s ≤ k.val),
      x (σ k) = (z ∘ Tuple.sort z) ⟨k.val - (m - s), by omega⟩ := fun k hk ↦ by
    have hnot : ¬ k.val < m - s := by omega
    simp [σ, splitIdx, joinSet, hnot, z]
  have hmono_σ : Monotone (x ∘ σ) := fun k₁ k₂ hk₁₂ ↦ by
    have hk₁₂' : k₁.val ≤ k₂.val := Fin.le_def.mp hk₁₂
    simp only [Function.comp_apply]
    rcases lt_or_ge k₁.val (m - s) with hk₁ | hk₁
    · rw [hσ_left k₁ hk₁]
      rcases lt_or_ge k₂.val (m - s) with hk₂ | hk₂
      · rw [hσ_left k₂ hk₂]; exact Tuple.monotone_sort y (Fin.mk_le_mk.mpr hk₁₂')
      · rw [hσ_right k₂ hk₂]; exact (hC _).trans (hS _).le
    · rw [hσ_right k₁ hk₁, hσ_right k₂ (hk₁.trans hk₁₂')]
      exact Tuple.monotone_sort z (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hk₁₂' _))
  have hsort_eq : x ∘ Tuple.sort x = x ∘ σ :=
    Tuple.unique_monotone (Tuple.monotone_sort x) hmono_σ
  refine ⟨fun l ↦ ?_, fun q ↦ ?_⟩
  · have h := congrFun hsort_eq ⟨l.val, lt_of_lt_of_le l.isLt (Nat.sub_le m s)⟩
    exact (hσ_left ⟨l.val, lt_of_lt_of_le l.isLt (Nat.sub_le m s)⟩ l.isLt).symm.trans h.symm
  · have h : (x ∘ Tuple.sort x) ⟨m - s + q.val, by omega⟩ = x (σ ⟨m - s + q.val, by omega⟩) :=
      congrFun hsort_eq ⟨m - s + q.val, by omega⟩
    have hr := hσ_right ⟨m - s + q.val, by omega⟩ (Nat.le_add_right _ _)
    refine Eq.trans ?_ (h.trans hr).symm
    congr 1; ext; dsimp only; omega

private lemma card_plateauVec_fiber {m r s a b c : ℕ} (ha : 1 ≤ a) (hr_le : r ≤ m - 1)
    (hs_le_r : s ≤ r) {S : Finset (Fin m)} (hS_card : S.card = s) :
    let M := a + (m - r - 1) * b
    ((uParkingFunctions (plateauVec m r a b c)).filter
      fun x ↦ (Finset.univ.filter fun i ↦ M < x i) = S).card =
      c ^ s * (uParkingFunctions (plateauVec (m - s) (r - s) a b 0)).card := by
  classical
  intro M
  have hs_le_m : s ≤ m := by omega
  have hSc_card : Fintype.card {i : Fin m // i ∈ Sᶜ} = m - s := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS_card]
  have hSs_card : Fintype.card {i : Fin m // i ∈ S} = s := by rw [Fintype.card_coe, hS_card]
  let eC : Fin (m - s) ≃ {i : Fin m // i ∈ Sᶜ} := (Fintype.equivFinOfCardEq hSc_card).symm
  let eS : Fin s ≃ {i : Fin m // i ∈ S} := (Fintype.equivFinOfCardEq hSs_card).symm
  let boxS : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ Finset.Ioc M (M + c)
  have hbox_card : boxS.card = c ^ s := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioc]
    simp
  rw [← hbox_card, ← Finset.card_product]
  refine Finset.card_bij
    (fun x _ ↦ (fun q : Fin s ↦ x (eS q).val, fun l : Fin (m - s) ↦ x (eC l).val))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun zy hzy ↦ ?_)
  · obtain ⟨hx_upf, hx_S⟩ := Finset.mem_filter.mp hx
    replace hx_upf := mem_uParkingFunctions.mp hx_upf
    have hC_le : ∀ l : Fin (m - s), x (eC l).val ≤ M := fun l ↦ by
      have hnot : (eC l).val ∉ Finset.univ.filter (fun i ↦ M < x i) := by
        rw [hx_S]; exact Finset.mem_compl.mp (eC l).property
      simpa using hnot
    have hS_gt : ∀ q : Fin s, M < x (eS q).val := fun q ↦ by
      have hmem : (eS q).val ∈ Finset.univ.filter (fun i ↦ M < x i) := by
        rw [hx_S]; exact (eS q).property
      simpa using hmem
    obtain ⟨hsort_y, _⟩ := sort_split_partition hs_le_m eC eS x hC_le hS_gt
    rw [Finset.mem_product]
    refine ⟨Fintype.mem_piFinset.mpr fun q ↦ Finset.mem_Ioc.mpr ⟨hS_gt q, ?_⟩, ?_⟩
    · dsimp only
      let idx := (Tuple.sort x).symm (eS q).val
      have hxi : x (eS q).val = (x ∘ Tuple.sort x) idx := by simp [idx]
      rw [hxi]; refine (hx_upf.2 idx).trans ?_
      dsimp only [plateauVec]
      split_ifs with hlt
      · have : idx.val * b ≤ (m - r - 1) * b := Nat.mul_le_mul_right b (by omega)
        dsimp only [M]; omega
      · exact le_rfl
    · rw [mem_uParkingFunctions, isUParkingFunction_iff]
      refine ⟨fun l ↦ hx_upf.1 (eC l).val, fun l ↦ ?_⟩
      dsimp only; rw [hsort_y l]
      have hbound := hx_upf.2 ⟨l.val, lt_of_lt_of_le l.isLt (Nat.sub_le m s)⟩
      dsimp only [plateauVec] at hbound ⊢
      rw [show m - s - (r - s) = m - r by omega]
      split_ifs at hbound ⊢ with hlt
      · exact hbound
      · rw [← hsort_y l]; simpa [M] using hC_le (Tuple.sort (fun l' ↦ x (eC l').val) l)
  · funext i
    by_cases hi : i ∈ S
    · simpa using congrFun (congrArg Prod.fst heq) (eS.symm ⟨i, hi⟩)
    · simpa using congrFun (congrArg Prod.snd heq) (eC.symm ⟨i, Finset.mem_compl.mpr hi⟩)
  · obtain ⟨hz_mem, hy_mem⟩ := Finset.mem_product.mp hzy
    have hy_upf := mem_uParkingFunctions.mp hy_mem
    let x : Fin m → ℕ := fun i ↦
      if hi : i ∈ S then zy.1 (eS.symm ⟨i, hi⟩)
      else zy.2 (eC.symm ⟨i, Finset.mem_compl.mpr hi⟩)
    have hx_eS : ∀ q : Fin s, x (eS q).val = zy.1 q := fun q ↦ by simp [x, (eS q).property]
    have hx_eC : ∀ l : Fin (m - s), x (eC l).val = zy.2 l := fun l ↦ by
      simp [x, Finset.mem_compl.mp (eC l).property]
    have hC_le : ∀ l : Fin (m - s), x (eC l).val ≤ M := fun l ↦ by
      rw [hx_eC l]
      let idx := (Tuple.sort zy.2).symm l
      have hyl : zy.2 l = (zy.2 ∘ Tuple.sort zy.2) idx := by simp [idx]
      rw [hyl]; refine (hy_upf.2 idx).trans ?_
      dsimp only [plateauVec, M]; rw [show m - s - (r - s) = m - r by omega]
      split_ifs with hlt
      · have : idx.val * b ≤ (m - r - 1) * b := Nat.mul_le_mul_right b (by omega)
        omega
      · omega
    have hS_gt : ∀ q : Fin s, M < x (eS q).val := fun q ↦ by
      rw [hx_eS q]; exact (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hz_mem q)).1
    have hS_le : ∀ q : Fin s, x (eS q).val ≤ M + c := fun q ↦ by
      rw [hx_eS q]; exact (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hz_mem q)).2
    obtain ⟨hsort_y, hsort_z⟩ := sort_split_partition hs_le_m eC eS x hC_le hS_gt
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_uParkingFunctions.mpr ⟨?_, ?_⟩, ?_⟩,
      Prod.ext (funext hx_eS) (funext hx_eC)⟩
    · intro i
      by_cases hi : i ∈ S
      · have hgt := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hz_mem (eS.symm ⟨i, hi⟩))).1
        simp only [x, hi, ↓reduceDIte]; dsimp only [M] at hgt; omega
      · simp only [x, hi, ↓reduceDIte]; exact hy_upf.1 _
    · intro k
      rcases lt_or_ge k.val (m - s) with hk_lt | hk_ge
      · have hk_eq : k = ⟨k.val, lt_of_lt_of_le hk_lt (Nat.sub_le m s)⟩ := rfl
        have h1 := (hsort_y ⟨k.val, hk_lt⟩).symm
        have hx_eC_eq : (fun l ↦ x (eC l).val) = zy.2 := funext hx_eC
        rw [hx_eC_eq] at h1
        rw [hk_eq, h1]
        have h2 := hy_upf.2 ⟨k.val, hk_lt⟩
        dsimp only [plateauVec] at h2 ⊢
        rw [show m - s - (r - s) = m - r by omega] at h2
        split_ifs at h2 ⊢ with hkr
        · exact h2
        · omega
      · let q : Fin s := ⟨k.val - (m - s), by omega⟩
        have hk_eq : k = ⟨m - s + q.val, by omega⟩ := by ext; dsimp only [q]; omega
        have h1 := (hsort_z q).symm
        simp only [hx_eS] at h1; rw [hk_eq, h1]
        let q' := Tuple.sort zy.1 q
        have hzq : (zy.1 ∘ Tuple.sort zy.1) q = x (eS q').val := by simp [q', hx_eS]
        rw [hzq]
        have hnot_lt : ¬ m - s + q.val < m - r := by omega
        simp only [plateauVec, hnot_lt, ↓reduceIte]; exact hS_le q'
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S
      · simp only [hi, iff_true]; simpa using hS_gt (eS.symm ⟨i, hi⟩)
      · simp only [hi, iff_false, not_lt]
        simpa using hC_le (eC.symm ⟨i, Finset.mem_compl.mpr hi⟩)

private lemma card_uParkingFunctions_plateauVec_rec {m r : ℕ} (a b c : ℕ)
    (ha : 1 ≤ a) (hr_pos : 1 ≤ r) (hr_le : r ≤ m - 1) :
    (uParkingFunctions (plateauVec m r a b c)).card =
      ∑ s ∈ Finset.range (r + 1),
        m.choose s * c ^ s * (uParkingFunctions (plateauVec (m - s) (r - s) a b 0)).card := by
  classical
  let M := a + (m - r - 1) * b
  let upperSet (x : Fin m → ℕ) : Finset (Fin m) := Finset.univ.filter fun i ↦ M < x i
  have hupper_le : ∀ x ∈ uParkingFunctions (plateauVec m r a b c), (upperSet x).card ≤ r := by
    intro x hx
    have hx_upf := mem_uParkingFunctions.mp hx
    by_contra hgt; push Not at hgt
    have hm_sub : m - (upperSet x).card < m - r := by omega
    have hcompl : (Finset.univ.filter fun i : Fin m ↦ x i ≤ M) = (upperSet x)ᶜ := by
      ext i; simp [upperSet]
    have hle_count :
        (Finset.univ.filter fun i : Fin m ↦ (x ∘ Tuple.sort x) i ≤ M).card =
          m - (upperSet x).card := by
      rw [card_filter_comp_perm_le, hcompl, Finset.card_compl, Fintype.card_fin]
    let idx : Fin m := ⟨m - (upperSet x).card, by omega⟩
    have hnot_le : ¬ (x ∘ Tuple.sort x) idx ≤ M := fun hle ↦ by
      have hlt_card : idx.val < (Finset.univ.filter fun i : Fin m ↦ (x ∘ Tuple.sort x) i ≤
          M).card :=
        (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)).mpr hle
      rw [hle_count] at hlt_card; exact lt_irrefl _ hlt_card
    have hval_bound : (x ∘ Tuple.sort x) idx ≤ plateauVec m r a b c idx := hx_upf.2 idx
    simp only [plateauVec, idx, hm_sub, ↓reduceIte] at hval_bound
    dsimp only [idx, M] at hnot_le
    have hmul : (m - (upperSet x).card) * b ≤ (m - r - 1) * b :=
      Nat.mul_le_mul_right b (by omega)
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ (upperSet x).card)
    (t := Finset.range (r + 1))
    (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hupper_le x hx)))]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le_r : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hpart_S :
      ((uParkingFunctions (plateauVec m r a b c)).filter fun x ↦ (upperSet x).card = s).card =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ((uParkingFunctions (plateauVec m r a b c)).filter fun x ↦ upperSet x = S).card := by
    have hsub :
        ((uParkingFunctions (plateauVec m r a b c)).filter fun x ↦ (upperSet x).card = s) =
          ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion fun S ↦
            (uParkingFunctions (plateauVec m r a b c)).filter fun x ↦ upperSet x = S := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨hx, hc⟩ ↦ ⟨upperSet x, hc, hx, rfl⟩, fun ⟨S, hc, hx, hS⟩ ↦ ⟨hx, hS ▸ hc⟩⟩
    rw [hsub, Finset.card_biUnion]
    exact fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hpart_S]
  have hfib_S : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      ((uParkingFunctions (plateauVec m r a b c)).filter fun x ↦ upperSet x = S).card =
        c ^ s * (uParkingFunctions (plateauVec (m - s) (r - s) a b 0)).card := fun S hS ↦
    card_plateauVec_fiber ha hr_le hs_le_r (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl hfib_S, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]

private lemma sum_triangle_reindex (F : ℕ → ℕ → ℤ) (r : ℕ) :
    ∑ s ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r - s + 1), F s (s + l) =
      ∑ j ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (j + 1), F s j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ (n := r + 1), Nat.sub_self, Finset.sum_range_one, add_zero]
    have hsplit :
        ∑ s ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - s + 1), F s (s + l) =
          (∑ s ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r - s + 1), F s (s + l)) +
            ∑ s ∈ Finset.range (r + 1), F s (r + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show r + 1 - s + 1 = (r - s + 1) + 1 by omega, Finset.sum_range_succ,
        show s + (r - s + 1) = r + 1 by omega]
    rw [hsplit, ih, add_assoc, ← Finset.sum_range_succ (fun s ↦ F s (r + 1)) (r + 1),
      ← Finset.sum_range_succ _ (r + 1)]

private def pitmanStanleySum (a b m r : ℕ) (z : ℤ) : ℤ :=
  (a : ℤ) *
    ∑ j ∈ Finset.range (r + 1),
      (m.choose j : ℤ) * (z - ((r + 1 - j : ℕ) : ℤ) * (b : ℤ)) ^ j *
        ((a + (m - j) * b : ℕ) : ℤ) ^ (m - j - 1)

private lemma pitmanStanleySum_binomial_shift (a b m r : ℕ) (z : ℤ) :
    ∑ s ∈ Finset.range (r + 1),
        (m.choose s : ℤ) * z ^ s * pitmanStanleySum a b (m - s) (r - s) 0 =
      pitmanStanleySum a b m r z := by
  dsimp only [pitmanStanleySum]
  have hpull :
      ∑ s ∈ Finset.range (r + 1),
          (m.choose s : ℤ) * z ^ s *
            ((a : ℤ) * ∑ l ∈ Finset.range (r - s + 1),
              ((m - s).choose l : ℤ) * (0 - ((r - s + 1 - l : ℕ) : ℤ) * (b : ℤ)) ^ l *
                ((a + (m - s - l) * b : ℕ) : ℤ) ^ (m - s - l - 1)) =
        (a : ℤ) * ∑ s ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r - s + 1),
          (m.choose (s + l) : ℤ) * ((s + l).choose s : ℤ) * z ^ s *
            (-(((r + 1 - (s + l) : ℕ) : ℤ) * (b : ℤ))) ^ (s + l - s) *
            ((a + (m - (s + l)) * b : ℕ) : ℤ) ^ (m - (s + l) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [← mul_assoc, mul_comm ((m.choose s : ℤ) * z ^ s) (a : ℤ), mul_assoc,
      Finset.mul_sum (s := Finset.range (r - s + 1)),
      Finset.mul_sum (s := Finset.range (r - s + 1)),
      Finset.mul_sum (s := Finset.range (r - s + 1))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcZ : (m.choose (s + l) : ℤ) * ((s + l).choose s : ℤ) =
        (m.choose s : ℤ) * ((m - s).choose l : ℤ) := by
      have hc := Nat.choose_mul (n := m) (Nat.le_add_right s l)
      rw [Nat.add_sub_cancel_left] at hc
      exact_mod_cast hc
    rw [Nat.add_sub_cancel_left, show r + 1 - (s + l) = r - s + 1 - l by omega,
      show m - (s + l) = m - s - l by omega, hcZ]
    ring
  rw [hpull]
  congr 1
  rw [sum_triangle_reindex (fun s j ↦
    (m.choose j : ℤ) * (j.choose s : ℤ) * z ^ s *
      (-(((r + 1 - j : ℕ) : ℤ) * (b : ℤ))) ^ (j - s) *
      ((a + (m - j) * b : ℕ) : ℤ) ^ (m - j - 1)) r]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (z - ((r + 1 - j : ℕ) : ℤ) * (b : ℤ)) ^ j =
      ∑ s ∈ Finset.range (j + 1),
        z ^ s * (-(((r + 1 - j : ℕ) : ℤ) * (b : ℤ))) ^ (j - s) * (j.choose s : ℤ) := by
    rw [sub_eq_add_neg]; exact add_pow z _ j
  rw [hpow, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pitmanStanleySum_at_b (a b m : ℕ) {r : ℕ} (hr_pos : 1 ≤ r) :
    pitmanStanleySum a b m r (b : ℤ) = pitmanStanleySum a b m (r - 1) 0 := by
  dsimp only [pitmanStanleySum]
  congr 1
  rw [show r - 1 + 1 = r by omega, Finset.sum_range_succ]
  have hlast :
      (m.choose r : ℤ) * ((b : ℤ) - ((r + 1 - r : ℕ) : ℤ) * (b : ℤ)) ^ r *
          ((a + (m - r) * b : ℕ) : ℤ) ^ (m - r - 1) = 0 := by
    rw [show r + 1 - r = 1 by omega]; simp [zero_pow (Nat.ne_zero_of_lt hr_pos)]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < r := Finset.mem_range.mp hj
  have hbase : (b : ℤ) - ((r + 1 - j : ℕ) : ℤ) * (b : ℤ) = 0 - ((r - j : ℕ) : ℤ) * (b : ℤ) := by
    rw [show r + 1 - j = (r - j) + 1 by omega]; push_cast; ring
  rw [hbase]

private lemma card_uParkingFunctions_plateauVec_zero_c {a b : ℕ} (ha : 1 ≤ a) :
    ∀ (r m : ℕ), 1 ≤ m → r ≤ m - 1 →
      ((uParkingFunctions (plateauVec m r a b 0)).card : ℤ) = pitmanStanleySum a b m r 0 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro m hm hr_le
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hvec : plateauVec m 0 a b 0 = fun i : Fin m ↦ a + i.val * b := by
        funext i; simp [plateauVec, i.isLt]
      rw [hvec, card_uParkingFunctions_arithProg hm ha]; simp [pitmanStanleySum]
    · have hrec := card_uParkingFunctions_plateauVec_rec a b b ha hr_pos hr_le
      rw [plateauVec_self_eq hr_pos hr_le] at hrec
      have hrecZ :
          ((uParkingFunctions (plateauVec m (r - 1) a b 0)).card : ℤ) =
            ∑ s ∈ Finset.range (r + 1),
              (m.choose s : ℤ) * (b : ℤ) ^ s *
                ((uParkingFunctions (plateauVec (m - s) (r - s) a b 0)).card : ℤ) := mod_cast hrec
      have hlhs : ((uParkingFunctions (plateauVec m (r - 1) a b 0)).card : ℤ) =
          pitmanStanleySum a b m r (b : ℤ) := by
        rw [ih (r - 1) (by omega) m hm (by omega), pitmanStanleySum_at_b a b m hr_pos]
      have hshift := pitmanStanleySum_binomial_shift a b m r (b : ℤ)
      rw [Finset.sum_range_succ'] at hrecZ hshift
      have htail :
          ∑ k ∈ Finset.range r,
              (m.choose (k + 1) : ℤ) * (b : ℤ) ^ (k + 1) *
                ((uParkingFunctions (plateauVec (m - (k + 1)) (r - (k + 1)) a b 0)).card : ℤ) =
            ∑ k ∈ Finset.range r,
              (m.choose (k + 1) : ℤ) * (b : ℤ) ^ (k + 1) *
                pitmanStanleySum a b (m - (k + 1)) (r - (k + 1)) 0 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_range.mp hk
          rw [ih (r - (k + 1)) (by omega) (m - (k + 1)) (by omega) (by omega)]
      rw [hlhs, htail] at hrecZ
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero] at hrecZ hshift
      linarith

/-- **Pitman–Stanley plateau enumeration**: for a positive nondecreasing threshold vector
`u : Fin n → ℕ` with `1 ≤ k ≤ n - 1` and successive differences
`Δ(u) = (a, b^{n - k - 1}, c, 0^{k - 1})`, the number of `u`-parking functions is
`a * ∑_{j = 0}^k n.choose j * (c - (k + 1 - j) * b) ^ j * (a + (n - j) * b) ^ (n - j - 1)`. -/
theorem card_uParkingFunctions_pitmanStanley {n k a b c : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i : Fin n, 1 ≤ u i) (hu_mono : Monotone u)
    (hk_pos : 1 ≤ k) (hk_le : k ≤ n - 1)
    (h0 : uParkingDiff u ⟨0, by omega⟩ = a)
    (hmid : ∀ i : Fin n, 1 ≤ i.val → i.val < n - k → uParkingDiff u i = b)
    (hc : uParkingDiff u ⟨n - k, by omega⟩ = c)
    (htail : ∀ i : Fin n, n - k < i.val → uParkingDiff u i = 0) :
    ((uParkingFunctions u).card : ℤ) =
      (a : ℤ) *
        ∑ j ∈ Finset.range (k + 1),
          (n.choose j : ℤ) * ((c : ℤ) - ((k + 1 - j : ℕ) : ℤ) * (b : ℤ)) ^ j *
            ((a + (n - j) * b : ℕ) : ℤ) ^ (n - j - 1) := by
  have ha : 1 ≤ a := by
    have hpos0 := hu_pos ⟨0, by omega⟩; rwa [← uParkingDiff_zero u (by omega), h0] at hpos0
  rw [eq_plateauVec_of_uParkingDiff hu_mono hk_pos hk_le h0 hmid hc htail]
  have hrecZ :
      ((uParkingFunctions (plateauVec n k a b c)).card : ℤ) =
        ∑ s ∈ Finset.range (k + 1),
          (n.choose s : ℤ) * (c : ℤ) ^ s *
            ((uParkingFunctions (plateauVec (n - s) (k - s) a b 0)).card : ℤ) :=
    mod_cast card_uParkingFunctions_plateauVec_rec a b c ha hk_pos hk_le
  rw [hrecZ]
  have hsub :
      ∑ s ∈ Finset.range (k + 1),
          (n.choose s : ℤ) * (c : ℤ) ^ s *
            ((uParkingFunctions (plateauVec (n - s) (k - s) a b 0)).card : ℤ) =
        ∑ s ∈ Finset.range (k + 1),
          (n.choose s : ℤ) * (c : ℤ) ^ s * pitmanStanleySum a b (n - s) (k - s) 0 :=
    Finset.sum_congr rfl fun s hs ↦ by
      have := Finset.mem_range.mp hs
      rw [card_uParkingFunctions_plateauVec_zero_c ha (k - s) (n - s) (by omega) (by omega)]
  rw [hsub, pitmanStanleySum_binomial_shift]; rfl

/-! ### Truncated staircases and Bailey's Catalan triangle -/

/-- The truncated staircase threshold vector `u_i = min (i.1 + 1) (k + 1)` on `Fin n`. -/
def truncatedStaircase (n k : ℕ) : Fin n → ℕ :=
  fun i ↦ min (i.val + 1) (k + 1)

/-- Definitional unfolding of `Combinatorics.truncatedStaircase`. -/
theorem truncatedStaircase_def (n k : ℕ) :
    truncatedStaircase n k = fun i ↦ min (i.val + 1) (k + 1) := by
  rfl

@[simp, grind =]
theorem truncatedStaircase_apply (n k : ℕ) (i : Fin n) :
    truncatedStaircase n k i = min (i.val + 1) (k + 1) := by
  rfl

/-- `Combinatorics.truncatedStaircase n k` is monotone. -/
theorem monotone_truncatedStaircase (n k : ℕ) :
    Monotone (truncatedStaircase n k) := fun _ _ hij ↦
  min_le_min_right (k + 1) (Nat.add_le_add_right (Fin.le_def.mp hij) 1)

/-- Every coordinate of `Combinatorics.truncatedStaircase n k` is at least `1`. -/
theorem one_le_truncatedStaircase (n k : ℕ) (i : Fin n) :
    1 ≤ truncatedStaircase n k i := by
  simp only [truncatedStaircase_apply]; omega

/-- Truncated-staircase specialization of Pitman–Stanley enumeration: for `q + 1 < n`,
`|(uParkingFunctions (truncatedStaircase n q))| =
∑_{j = 0}^{n - q - 1} (-1)^j * n.choose j * (n - q - j)^j * (n - j + 1)^{n - j - 1}`. -/
theorem card_uParkingFunctions_truncatedStaircase {n q : ℕ} (hq : q + 1 < n) :
    ((uParkingFunctions (truncatedStaircase n q)).card : ℤ) =
      ∑ j ∈ Finset.range (n - q),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - q - j : ℕ) : ℤ) ^ j *
          ((n - j + 1 : ℕ) : ℤ) ^ (n - j - 1) := by
  let k := n - q - 1
  have hps := card_uParkingFunctions_pitmanStanley
    (u := truncatedStaircase n q) (k := k) (a := 1) (b := 1) (c := 0)
    (one_le_truncatedStaircase n q) (monotone_truncatedStaircase n q) (by omega) (by omega)
    (by simp)
    (fun i hi1 hlt ↦ by
      have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, uParkingDiff_succ]; simp only [truncatedStaircase_apply]; omega)
    (by
      have hidx : (⟨n - k, by omega⟩ : Fin n) = ⟨q + 1, hq⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [hidx, uParkingDiff_succ]; simp only [truncatedStaircase_apply]; omega)
    (fun i hgt ↦ by
      have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq, uParkingDiff_succ]; simp only [truncatedStaircase_apply]; omega)
  rw [hps, show k + 1 = n - q by omega]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_sub, mul_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (-(((n - q - j : ℕ) : ℤ))) ^ j = (-1 : ℤ) ^ j * ((n - q - j : ℕ) : ℤ) ^ j := by
    rw [← mul_pow]; congr 1; ring
  rw [hpow, Nat.add_comm 1 (n - j)]; ring

/-- Boundary value `f(n, 0) = 1` in Bailey's Catalan triangle. -/
theorem card_nondecUParkingFunctions_truncatedStaircase_zero (n : ℕ) :
    (nondecUParkingFunctions (truncatedStaircase n 0)).card = 1 := by
  have hset : nondecUParkingFunctions (truncatedStaircase n 0) = {fun _ : Fin n ↦ 1} := by
    ext x
    simp only [mem_nondecUParkingFunctions, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hmono⟩ ↦ ?_, ?_⟩
    · obtain ⟨hpos, hle⟩ := (isUParkingFunction_of_monotone_iff hmono).mp hx
      funext i
      have := hpos i; have hi2 := hle i; simp only [truncatedStaircase_apply] at hi2; omega
    · rintro rfl
      exact ⟨(isUParkingFunction_of_monotone_iff monotone_const).mpr
        ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩, monotone_const⟩
  rw [hset, Finset.card_singleton]

private lemma card_nondec_truncatedStaircase_rec_of_one_le {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n + 1) :
    (nondecUParkingFunctions (truncatedStaircase (n + 1) k)).card =
      (nondecUParkingFunctions (truncatedStaircase (n + 1) (k - 1))).card +
        (nondecUParkingFunctions (truncatedStaircase n k)).card := by
  classical
  let A := nondecUParkingFunctions (truncatedStaircase (n + 1) k)
  rw [← Finset.card_filter_add_card_filter_not (s := A)
    (p := fun x : Fin (n + 1) → ℕ ↦ x (Fin.last n) ≤ k)]
  congr 1
  · congr 1; ext x
    simp only [A, Finset.mem_filter, mem_nondecUParkingFunctions]
    constructor
    · rintro ⟨⟨hx_upf, hmono⟩, hlast⟩
      obtain ⟨hpos, hle⟩ := (isUParkingFunction_of_monotone_iff hmono).mp hx_upf
      refine ⟨(isUParkingFunction_of_monotone_iff hmono).mpr ⟨hpos, fun i ↦ ?_⟩, hmono⟩
      have hi_last : x i ≤ k := (hmono (Fin.le_last i)).trans hlast
      have hi_b := hle i; simp only [truncatedStaircase_apply] at hi_b ⊢; omega
    · rintro ⟨hx_upf, hmono⟩
      obtain ⟨hpos, hle⟩ := (isUParkingFunction_of_monotone_iff hmono).mp hx_upf
      refine ⟨⟨(isUParkingFunction_of_monotone_iff hmono).mpr ⟨hpos, fun i ↦ ?_⟩, hmono⟩, ?_⟩
      · have hi_b := hle i; simp only [truncatedStaircase_apply] at hi_b ⊢; omega
      · have hlast := hle (Fin.last n)
        simp only [truncatedStaircase_apply, Fin.val_last] at hlast; omega
  · refine Finset.card_bij (fun x _ ↦ Fin.init x)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · simp only [A, Finset.mem_filter, mem_nondecUParkingFunctions] at hx ⊢
      obtain ⟨⟨hx_upf, hmono⟩, _⟩ := hx
      obtain ⟨hpos, hle⟩ := (isUParkingFunction_of_monotone_iff hmono).mp hx_upf
      have hmono_init : Monotone (Fin.init x) := fun a b hab ↦
        hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
      refine ⟨(isUParkingFunction_of_monotone_iff hmono_init).mpr ⟨fun i ↦ hpos i.castSucc,
        fun i ↦ ?_⟩, hmono_init⟩
      simpa [Fin.init] using hle i.castSucc
    · simp only [A, Finset.mem_filter, mem_nondecUParkingFunctions, not_le] at hx₁ hx₂
      have hlast₁ : x₁ (Fin.last n) = k + 1 := by
        have hb := ((isUParkingFunction_of_monotone_iff hx₁.1.2).mp hx₁.1.1).2 (Fin.last n)
        simp only [truncatedStaircase_apply, Fin.val_last] at hb; omega
      have hlast₂ : x₂ (Fin.last n) = k + 1 := by
        have hb := ((isUParkingFunction_of_monotone_iff hx₂.1.2).mp hx₂.1.1).2 (Fin.last n)
        simp only [truncatedStaircase_apply, Fin.val_last] at hb; omega
      exact funext fun i ↦ Fin.lastCases (by rw [hlast₁, hlast₂]) (fun j ↦ congrFun heq j) i
    · obtain ⟨hy_upf, hmono_y⟩ := mem_nondecUParkingFunctions.mp hy
      obtain ⟨hy_pos, hy_le⟩ := (isUParkingFunction_of_monotone_iff hmono_y).mp hy_upf
      let x : Fin (n + 1) → ℕ := Fin.snoc y (k + 1)
      have hy_le_k1 : ∀ j : Fin n, y j ≤ k + 1 := fun j ↦ by
        have hb := hy_le j; simp only [truncatedStaircase_apply] at hb; omega
      have hmono_x : Monotone x := fun i j ↦
        Fin.lastCases (fun hij ↦ by rw [le_antisymm (Fin.le_last j) hij])
          (fun i' ↦ Fin.lastCases
            (fun _ ↦ by simp only [x, Fin.snoc_castSucc, Fin.snoc_last]; exact hy_le_k1 i')
            (fun j' hij ↦ by
              simp only [x, Fin.snoc_castSucc]
              exact hmono_y (Fin.castSucc_le_castSucc_iff.mp hij)) j) i
      refine ⟨x, ?_, by simp [x, Fin.init_snoc]⟩
      simp only [A, Finset.mem_filter, mem_nondecUParkingFunctions, not_le]
      refine ⟨⟨(isUParkingFunction_of_monotone_iff hmono_x).mpr ⟨?_, ?_⟩, hmono_x⟩, by simp [x]⟩
      · exact fun i ↦ Fin.lastCases (by simp [x]) (fun j ↦ by simpa [x] using hy_pos j) i
      · exact fun i ↦ Fin.lastCases
          (by simp only [x, Fin.snoc_last, truncatedStaircase_apply, Fin.val_last]; omega)
          (fun j ↦ by simpa [x] using hy_le j) i

/-- Diagonal stabilization `f(n + 1, n + 1) = f(n + 1, n)` in Bailey's Catalan triangle. -/
theorem card_nondecUParkingFunctions_truncatedStaircase_self_succ (n : ℕ) :
    (nondecUParkingFunctions (truncatedStaircase (n + 1) (n + 1))).card =
      (nondecUParkingFunctions (truncatedStaircase (n + 1) n)).card := by
  have heq : truncatedStaircase (n + 1) (n + 1) = truncatedStaircase (n + 1) n := by
    funext i; simp only [truncatedStaircase_apply]; omega
  rw [heq]

/-- Boundary value `f(n, 1) = n` (for `1 ≤ n`) in Bailey's Catalan triangle. -/
theorem card_nondecUParkingFunctions_truncatedStaircase_one {n : ℕ} (hn : 1 ≤ n) :
    (nondecUParkingFunctions (truncatedStaircase n 1)).card = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [card_nondecUParkingFunctions_truncatedStaircase_self_succ 0,
      card_nondecUParkingFunctions_truncatedStaircase_zero]
  | succ m ih =>
    rw [card_nondec_truncatedStaircase_rec_of_one_le le_rfl (by omega),
      card_nondecUParkingFunctions_truncatedStaircase_zero, ih (by omega)]
    omega

/-- Pascal-type Catalan-triangle recurrence `f(n + 1, k) = f(n + 1, k - 1) + f(n, k)` for
`1 < k < n + 1`. -/
theorem card_nondecUParkingFunctions_truncatedStaircase_succ {n k : ℕ}
    (hk1 : 1 < k) (hkn : k < n + 1) :
    (nondecUParkingFunctions (truncatedStaircase (n + 1) k)).card =
      (nondecUParkingFunctions (truncatedStaircase (n + 1) (k - 1))).card +
        (nondecUParkingFunctions (truncatedStaircase n k)).card :=
  card_nondec_truncatedStaircase_rec_of_one_le hk1.le hkn

/-- **Bailey's Catalan-triangle multiplication identity**: for `k ≤ n`,
`(n + 1) * |(nondecUParkingFunctions (truncatedStaircase n k))| =
(n - k + 1) * (n + k).choose k`. -/
theorem mul_card_nondecUParkingFunctions_truncatedStaircase {n k : ℕ} (hk : k ≤ n) :
    (n + 1) * (nondecUParkingFunctions (truncatedStaircase n k)).card =
      (n - k + 1) * (n + k).choose k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [card_nondecUParkingFunctions_truncatedStaircase_zero]
  | succ n ih =>
    induction k with
    | zero => simp [card_nondecUParkingFunctions_truncatedStaircase_zero]
    | succ m ihm =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hmn : m = n := by omega
        subst hmn
        rw [card_nondecUParkingFunctions_truncatedStaircase_self_succ m, ihm (Nat.le_succ m),
          show m + 1 - m + 1 = 2 by omega, show m + 1 - (m + 1) + 1 = 1 by omega, one_mul]
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m)
        have h1 : 2 * (m + 1 + m).choose m * (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
          rw [show m + 1 + m = 2 * m + 1 by omega]; ring
        have h2 : (m + 1 + (m + 1)).choose (m + 1) * (m + 1) =
            (2 * m + 2) * (2 * m + 1).choose m := by
          rw [show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega]
          exact (Nat.add_one_mul_choose_eq (2 * m + 1) m).symm
        rw [h1, h2]
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · rw [card_nondecUParkingFunctions_truncatedStaircase_one (by omega)]
          simp [Nat.choose_one_right, mul_comm]
        · rw [card_nondecUParkingFunctions_truncatedStaircase_succ (by omega) hlt,
            Nat.add_sub_cancel, mul_add]
          apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
          apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m)
          have h_ihm := ihm (by omega)
          have h_ih := ih (k := m + 1) (by omega)
          have hc1 : (n + m + 1).choose (m + 1) * (m + 1) = (n + m + 1).choose m * (n + 1) := by
            have := Nat.choose_succ_right_eq (n + m + 1) m
            rwa [show n + m + 1 - m = n + 1 by omega] at this
          have hc2 : (n + m + 2).choose (m + 1) * (m + 1) = (n + m + 2) * (n + m + 1).choose m :=
            (Nat.add_one_mul_choose_eq (n + m + 1) m).symm
          rw [show n + 1 + m = n + m + 1 by omega, show n + 1 - m + 1 = n + 2 - m by omega] at h_ihm
          rw [show n - (m + 1) + 1 = n - m by omega, show n + (m + 1) = n + m + 1 by omega] at h_ih
          simp only [Nat.succ_eq_add_one]
          rw [show n + 1 + (m + 1) = n + m + 2 by omega,
            show n + 1 - (m + 1) + 1 = n - m + 1 by omega]
          calc (n + 1) * ((n + 1 + 1) *
                    (nondecUParkingFunctions (truncatedStaircase (n + 1) m)).card +
                  (n + 1 + 1) *
                    (nondecUParkingFunctions (truncatedStaircase n (m + 1))).card) * (m + 1)
              = (n + 1) * ((n + 1 + 1) *
                  (nondecUParkingFunctions (truncatedStaircase (n + 1) m)).card) * (m + 1) +
                (n + 2) * ((n + 1) *
                  (nondecUParkingFunctions (truncatedStaircase n (m + 1))).card) * (m + 1) := by
                ring
            _ = (n + 1) * ((n + 2 - m) * (n + m + 1).choose m) * (m + 1) +
                (n + 2) * (n - m) * ((n + m + 1).choose (m + 1) * (m + 1)) := by
                rw [h_ihm, h_ih]; ring
            _ = (n + 1) * ((n + 2 - m) * (n + m + 1).choose m) * (m + 1) +
                (n + 2) * (n - m) * ((n + m + 1).choose m * (n + 1)) := by rw [hc1]
            _ = (n + 1) * (n - m + 1) * ((n + m + 2) * (n + m + 1).choose m) := by
                zify [show m ≤ n + 2 by omega, show m ≤ n by omega, show m ≤ n + 1 by omega]
                ring
            _ = (n + 1) * ((n - m + 1) * (n + m + 2).choose (m + 1)) * (m + 1) := by
                rw [← hc2]; ring

/-- **Bailey's Catalan-triangle closed form**: for `k ≤ n`,
`|(nondecUParkingFunctions (truncatedStaircase n k))| =
(n - k + 1) * (n + k).choose k / (n + 1)`. -/
theorem card_nondecUParkingFunctions_truncatedStaircase {n k : ℕ} (hk : k ≤ n) :
    (nondecUParkingFunctions (truncatedStaircase n k)).card =
      (n - k + 1) * (n + k).choose k / (n + 1) := by
  rw [← mul_card_nondecUParkingFunctions_truncatedStaircase hk,
    Nat.mul_div_right _ (Nat.succ_pos n)]

/-- The number of nondecreasing `(1, 2, …, n)`-parking functions equals the `n`th Catalan number
`catalan n`. -/
theorem card_nondecUParkingFunctions_staircase (n : ℕ) :
    (nondecUParkingFunctions (fun i : Fin n ↦ i.val + 1)).card = catalan n := by
  have hst : (fun i : Fin n ↦ i.val + 1) = truncatedStaircase n n := by
    funext i; simp only [truncatedStaircase_apply]; omega
  rw [hst]
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [mul_card_nondecUParkingFunctions_truncatedStaircase le_rfl, succ_mul_catalan_eq_centralBinom]
  simp [Nat.centralBinom, two_mul]

end Combinatorics
