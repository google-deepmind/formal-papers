module

public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Combinatorics.Enumerative.CompositionWithoutOne

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Sensitivity of Symmetric Boolean Functions

This module develops the structural and enumerative sensitivity theory of symmetric Boolean
functions `f : BoolFun n` (`BooleanFunction.IsSymmetric`):

1. **Compact truth tables**: Every `n`-variable symmetric Boolean function is uniquely determined
   by its `n + 1` values on weights `0, 1, ..., n`, establishing the bijection
   `PaperLib.BooleanFunction.symmetricEquivCompactTruthTable n` between
   `{f : BoolFun n // f.IsSymmetric}` and `Fin (n + 1) → Bool`, and hence
   `Nat.card {f : BoolFun n | f.IsSymmetric} = 2 ^ (n + 1)`.
2. **Pointwise sensitivity by weight and Turán's lower bound**: At an input `x : BitString n` of
   Hamming weight `w = weight x`, flipping a `true` coordinate decreases the weight to `w - 1`
   and flipping a `false` coordinate increases the weight to `w + 1`. From the resulting exact
   formula `PaperLib.BooleanFunction.sensitivityAt_of_isSymmetric`, we prove **Turán's lower bound**
   `(n + 2) / 2 ≤ sensitivity f` (`⌈(n + 1) / 2⌉ ≤ s(f)`) for every nonconstant symmetric Boolean
   function under standard Lean axioms.
3. **Run-length composition and maximum sensitivity**: Associating to `f` the run-length
   composition `PaperLib.BooleanFunction.symmComposition f : Composition (n + 1)` of its compact
   truth table, we prove that `sensitivity f = n` iff the smallest summand of
   `symmComposition f` equals `1`, and deduce that exactly `2 ^ (n + 1) - 2 * Nat.fib n` symmetric
   `n`-variable Boolean functions attain maximum sensitivity `n`.

## Main definitions

* `PaperLib.BooleanFunction.canonicalOfWeight`: canonical `BitString n` with first `k` coordinates
  `true` (`k ≤ n`).
* `PaperLib.BooleanFunction.compactTruthTable`: weight-value vector `Fin (n + 1) → Bool` of a
  Boolean function `f : BoolFun n`.
* `PaperLib.BooleanFunction.ofCompactTruthTable`: symmetric Boolean function induced by a table
  `Fin (n + 1) → Bool`.
* `PaperLib.BooleanFunction.symmetricEquivCompactTruthTable`: bijection between symmetric
  `n`-variable Boolean functions and `Fin (n + 1) → Bool`.
* `PaperLib.BooleanFunction.symmComposition`: run-length `Composition (n + 1)` of
  `compactTruthTable f`.

## Main results

* `PaperLib.BooleanFunction.isSymmetric_iff_perm_invariant`: `f.IsSymmetric` iff `f` is invariant
  under every coordinate permutation `π : Equiv.Perm (Fin n)`.
* `PaperLib.BooleanFunction.card_isSymmetric`: there are `2 ^ (n + 1)` symmetric `n`-variable
  Boolean functions.
* `PaperLib.BooleanFunction.sensitivityAt_of_isSymmetric`: exact formula for `sensitivityAt f x`
  of a symmetric Boolean function in terms of adjacent entries of `compactTruthTable f`.
* `PaperLib.BooleanFunction.turan_sensitivity_ge_of_isSymmetric`: Turán's bound
  `(n + 2) / 2 ≤ sensitivity f` for nonconstant symmetric Boolean functions.
* `PaperLib.BooleanFunction.sensitivity_eq_iff_minPart_symmComposition_eq_one`: `sensitivity f = n`
  iff `minPart (symmComposition f) = 1`.
* `PaperLib.BooleanFunction.card_isSymmetric_and_sensitivity_eq`: exact count
  `2 ^ (n + 1) - 2 * Nat.fib n` of symmetric Boolean functions of sensitivity `n`.

## References

* G. Turán, "The critical complexity of graph properties", *Information Processing Letters*,
  Vol. 18 (1984), pp. 151–153, doi:10.1016/0020-0190(84)90020-6.
* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012,
  ISBN 978-3-642-24507-7, Chapter 14.
-/

public section

namespace PaperLib

namespace BooleanFunction.SymmetricSensitivity

open Finset

variable {n : ℕ}

/-- A string of `n` bits indexed by `Fin n`. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- An `n`-variable Boolean function `BitString n → Bool`. -/
abbrev BoolFun (n : ℕ) : Type := BitString n → Bool

/-- Hamming weight (number of `true` coordinates) of a bit string. -/
@[expose]
def weight (x : BitString n) : ℕ :=
  #(univ.filter fun i : Fin n ↦ x i = true)

/-- The Hamming weight of an `n`-bit string is at most `n`. -/
theorem weight_le_length (x : BitString n) : weight x ≤ n := by
  simpa [weight] using card_filter_le (univ : Finset (Fin n)) (fun i ↦ x i = true)

private theorem weight_comp_equiv (x : BitString n) (π : Equiv.Perm (Fin n)) :
    weight (x ∘ π) = weight x := by
  simp only [weight]
  refine Finset.card_bij (fun i _ ↦ π i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply] at hj ⊢
    exact hj

private theorem card_filter_eq_false_eq_card_sub_weight (x : BitString n) :
    #(univ.filter fun i : Fin n ↦ x i = false) = n - weight x := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ x i = true)
  simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at h
  change weight x + #(univ.filter fun i : Fin n ↦ x i = false) = n at h
  omega

private theorem weight_update_true {x : BitString n} {i : Fin n} (hxi : x i = false) :
    weight (Function.update x i true) = weight x + 1 := by
  have hset : (univ.filter fun j : Fin n ↦ Function.update x i true j = true) =
      insert i (univ.filter fun j : Fin n ↦ x j = true) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hnot : i ∉ univ.filter (fun j : Fin n ↦ x j = true) := by simp [hxi]
  rw [weight, hset, card_insert_of_notMem hnot, weight]

private theorem weight_update_false {x : BitString n} {i : Fin n} (hxi : x i = true) :
    weight (Function.update x i false) = weight x - 1 := by
  have hset : (univ.filter fun j : Fin n ↦ Function.update x i false j = true) =
      (univ.filter fun j : Fin n ↦ x j = true).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hmem : i ∈ univ.filter (fun j : Fin n ↦ x j = true) := by simp [hxi]
  rw [weight, hset, card_erase_of_mem hmem, weight]

/-- A Boolean function is symmetric if its value depends only on the Hamming weight of its input. -/
@[expose]
def BoolFun.IsSymmetric (f : BoolFun n) : Prop :=
  ∀ x y : BitString n, weight x = weight y → f x = f y

/-- Coordinate `i` is sensitive for `f` at input `x` if flipping `x i` changes `f x`. -/
@[expose]
def IsSensitiveCoord (f : BoolFun n) (x : BitString n) (i : Fin n) : Prop :=
  f (Function.update x i (!x i)) ≠ f x

/-- The finset of coordinates sensitive for `f` at input `x`. -/
@[expose]
def sensitiveCoords (f : BoolFun n) (x : BitString n) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ f (Function.update x i (!x i)) ≠ f x

private theorem mem_sensitiveCoords {f : BoolFun n} {x : BitString n} {i : Fin n} :
    i ∈ sensitiveCoords f x ↔ IsSensitiveCoord f x i := by
  simp [sensitiveCoords, IsSensitiveCoord]

/-- Local sensitivity of `f` at input `x`. -/
@[expose]
def sensitivityAt (f : BoolFun n) (x : BitString n) : ℕ :=
  #(sensitiveCoords f x)

/-- Global sensitivity `s(f) = max_x sensitivityAt f x`. -/
@[expose]
def sensitivity (f : BoolFun n) : ℕ :=
  univ.sup (sensitivityAt f)

private theorem sensitivityAt_le_sensitivity (f : BoolFun n) (x : BitString n) :
    sensitivityAt f x ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (mem_univ x)

private theorem sensitivityAt_le_card (f : BoolFun n) (x : BitString n) :
    sensitivityAt f x ≤ n := by
  simpa [sensitivityAt, sensitiveCoords] using
    card_filter_le (univ : Finset (Fin n)) (fun i ↦ f (Function.update x i (!x i)) ≠ f x)

private theorem sensitivity_le_card (f : BoolFun n) : sensitivity f ≤ n :=
  Finset.sup_le fun x _ ↦ sensitivityAt_le_card f x

/-! ### 1. Permutation Invariance and Compact Truth Tables -/

/-- A Boolean function `f : BoolFun n` is symmetric (depends only on Hamming weight) if and
only if it is invariant under all permutations of the `n` input variables. -/
theorem isSymmetric_iff_perm_invariant {f : BoolFun n} :
    f.IsSymmetric ↔ ∀ (π : Equiv.Perm (Fin n)) (x : BitString n), f (x ∘ π) = f x := by
  constructor
  · intro hf π x
    exact hf (x ∘ π) x (weight_comp_equiv x π)
  · intro hperm x y hxy
    let Tx : Finset (Fin n) := univ.filter fun i ↦ x i = true
    let Ty : Finset (Fin n) := univ.filter fun i ↦ y i = true
    have hcardT : #Tx = #Ty := hxy
    have hcardC : #(univ.filter fun i ↦ i ∉ Tx) = #(univ.filter fun i ↦ i ∉ Ty) := by
      have hx := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ i ∈ Tx)
      have hy := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ i ∈ Ty)
      have hx' : #(univ.filter fun i ↦ i ∈ Tx) = #Tx := by simp
      have hy' : #(univ.filter fun i ↦ i ∈ Ty) = #Ty := by simp
      omega
    obtain ⟨e₁⟩ : Nonempty ({i : Fin n // i ∈ Tx} ≃ {i : Fin n // i ∈ Ty}) :=
      Fintype.card_eq.mp (by simpa [Fintype.card_coe] using hcardT)
    obtain ⟨e₂⟩ : Nonempty ({i : Fin n // i ∉ Tx} ≃ {i : Fin n // i ∉ Ty}) :=
      Fintype.card_eq.mp (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact hcardC)
    let π : Equiv.Perm (Fin n) := e₁.subtypeCongr e₂
    have hyx : y ∘ π = x := by
      funext i
      by_cases hi : i ∈ Tx
      · have hπi : π i = (e₁ ⟨i, hi⟩).val := by
          simp [π, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hi]
        rw [Function.comp_apply, hπi]
        have hx_true : x i = true := (mem_filter.mp hi).2
        have hy_true : y (e₁ ⟨i, hi⟩).val = true := (mem_filter.mp (e₁ ⟨i, hi⟩).property).2
        rw [hx_true, hy_true]
      · have hπi : π i = (e₂ ⟨i, hi⟩).val := by
          simp [π, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hi]
        rw [Function.comp_apply, hπi]
        have hx_false : x i = false := by
          cases hxi : x i
          · rfl
          · exact False.elim (hi (mem_filter.mpr ⟨mem_univ i, hxi⟩))
        have hy_false : y (e₂ ⟨i, hi⟩).val = false := by
          cases hyi : y (e₂ ⟨i, hi⟩).val
          · rfl
          · exact False.elim ((e₂ ⟨i, hi⟩).property (mem_filter.mpr ⟨mem_univ _, hyi⟩))
        rw [hx_false, hy_false]
    rw [← hyx, hperm π y]

/-- Canonical `n`-bit vector of Hamming weight `k` (for `k ≤ n`), setting the first `k` coordinates
to `true` and the remaining coordinates to `false`. -/
@[expose]
def canonicalOfWeight (n : ℕ) (k : Fin (n + 1)) : BitString n :=
  fun i ↦ decide ((i : ℕ) < (k : ℕ))

/-- The Hamming weight of `canonicalOfWeight n k` is `(k : ℕ)`. -/
@[simp]
theorem weight_canonicalOfWeight (n : ℕ) (k : Fin (n + 1)) :
    weight (canonicalOfWeight n k) = (k : ℕ) := by
  have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  have hfilter : (univ.filter fun i : Fin n ↦ canonicalOfWeight n k i = true) =
      (Finset.range (k : ℕ)).attach.map
        ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le (Finset.mem_range.mp j.property) hk⟩, by
          intro a b hab
          ext
          exact congrArg Fin.val hab⟩ := by
    ext i
    simp only [canonicalOfWeight, decide_eq_true_eq, mem_filter, mem_univ, true_and, mem_map,
      mem_attach, Subtype.exists, mem_range]
    exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨_, ha, heq⟩ ↦ heq ▸ ha⟩
  rw [weight, hfilter, card_map, card_attach, card_range]

/-- The **compact truth table** of `f : BoolFun n`, recording `f` at each weight
`0, 1, ..., n` via `canonicalOfWeight n`. -/
@[expose]
def compactTruthTable (f : BoolFun n) : Fin (n + 1) → Bool :=
  fun k ↦ f (canonicalOfWeight n k)

/-- Evaluating a symmetric Boolean function `f` at any input `x` agrees with `compactTruthTable f`
at `weight x`. -/
theorem compactTruthTable_weight {f : BoolFun n} (hf : f.IsSymmetric)
    (x : BitString n) :
    compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ = f x :=
  hf _ x (weight_canonicalOfWeight n _)

/-- The symmetric Boolean function induced by a compact truth table `w : Fin (n + 1) → Bool`. -/
@[expose]
def ofCompactTruthTable (w : Fin (n + 1) → Bool) : BoolFun n :=
  fun x ↦ w ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩

/-- Every function constructed via `ofCompactTruthTable w` is symmetric. -/
theorem isSymmetric_ofCompactTruthTable (w : Fin (n + 1) → Bool) :
    (ofCompactTruthTable w).IsSymmetric := by
  intro x y hxy
  simp only [ofCompactTruthTable]
  congr 1
  exact Fin.ext hxy

/-- `compactTruthTable (ofCompactTruthTable w) = w`. -/
@[simp]
theorem compactTruthTable_ofCompactTruthTable (w : Fin (n + 1) → Bool) :
    compactTruthTable (ofCompactTruthTable w) = w := by
  funext k
  simp [compactTruthTable, ofCompactTruthTable]

/-- Bijection between symmetric `n`-variable Boolean functions and compact truth tables
`Fin (n + 1) → Bool`. -/
def symmetricEquivCompactTruthTable (n : ℕ) :
    {f : BoolFun n // f.IsSymmetric} ≃ (Fin (n + 1) → Bool) where
  toFun f := compactTruthTable f.val
  invFun w := ⟨ofCompactTruthTable w, isSymmetric_ofCompactTruthTable w⟩
  left_inv f := by
    ext x
    exact compactTruthTable_weight f.property x
  right_inv w := compactTruthTable_ofCompactTruthTable w

/-- There are `2 ^ (n + 1)` symmetric `n`-variable Boolean functions. -/
theorem card_isSymmetric (n : ℕ) :
    Nat.card {f : BoolFun n | f.IsSymmetric} = 2 ^ (n + 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (symmetricEquivCompactTruthTable n)).trans (by simp)

/-! ### 2. Pointwise Sensitivity Formula and Turán's Bound -/

/-- Characterization of sensitive coordinates for a symmetric Boolean function in terms of its
compact truth table. -/
theorem isSensitiveCoord_iff_of_isSymmetric {f : BoolFun n} (hf : f.IsSymmetric)
    (x : BitString n) (i : Fin n) :
    IsSensitiveCoord f x i ↔
      (x i = true ∧ ∃ h0 : 0 < weight x,
        compactTruthTable f ⟨weight x - 1, by have := weight_le_length x; omega⟩ ≠
          compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩) ∨
      (x i = false ∧ ∃ hlt : weight x < n,
        compactTruthTable f ⟨weight x + 1, Nat.succ_lt_succ hlt⟩ ≠
          compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩) := by
  change f (Function.update x i (!x i)) ≠ f x ↔ _
  rw [← compactTruthTable_weight hf (Function.update x i (!x i)), ← compactTruthTable_weight hf x]
  cases hxi : x i
  · have hlt : weight x < n := by
      have hfalse : #(univ.filter fun j : Fin n ↦ x j = false) = n - weight x := by
        simpa using card_filter_eq_false_eq_card_sub_weight x
      have hpos : 0 < #(univ.filter fun j : Fin n ↦ x j = false) :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hxi⟩⟩
      omega
    have hw : weight (Function.update x i true) = weight x + 1 := weight_update_true hxi
    have hfin : (⟨weight (Function.update x i true),
        Nat.lt_succ_of_le (weight_le_length _)⟩ : Fin (n + 1)) =
        ⟨weight x + 1, Nat.succ_lt_succ hlt⟩ := Fin.ext hw
    simp [hfin, hlt]
  · have hpos : 0 < weight x :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hxi⟩⟩
    have hw := weight_update_false hxi
    have hfin : (⟨weight (Function.update x i false),
        Nat.lt_succ_of_le (weight_le_length _)⟩ : Fin (n + 1)) =
        ⟨weight x - 1, by have := weight_le_length x; omega⟩ := by
      ext; simp; omega
    simp [hfin, hpos]

/-- **Pointwise sensitivity of a symmetric Boolean function**: at an input `x` of weight `w`,
`sensitivityAt f x` is the sum of `w` (if `w > 0` and `compactTruthTable f (w - 1) ≠
compactTruthTable f w`) and `n - w` (if `w < n` and `compactTruthTable f (w + 1) ≠
compactTruthTable f w`). -/
theorem sensitivityAt_of_isSymmetric {f : BoolFun n} (hf : f.IsSymmetric)
    (x : BitString n) :
    sensitivityAt f x =
      (if h0 : 0 < weight x then
        if compactTruthTable f ⟨weight x - 1, by have := weight_le_length x; omega⟩ ≠
            compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ then
          weight x
        else 0
      else 0) +
      (if hn : weight x < n then
        if compactTruthTable f ⟨weight x + 1, Nat.succ_lt_succ hn⟩ ≠
            compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ then
          n - weight x
        else 0
      else 0) := by
  let Ttrue : Finset (Fin n) := univ.filter fun i ↦ x i = true
  let Tfalse : Finset (Fin n) := univ.filter fun i ↦ x i = false
  have hdisj : Disjoint Ttrue Tfalse := by
    rw [Finset.disjoint_left]
    intro i ht hf'
    have h1 := (mem_filter.mp ht).2
    have h2 := (mem_filter.mp hf').2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hcard_true : #Ttrue = weight x := rfl
  have hcard_false : #Tfalse = n - weight x := by
    simpa [Tfalse] using card_filter_eq_false_eq_card_sub_weight x
  have hsplit : sensitiveCoords f x =
      (sensitiveCoords f x ∩ Ttrue) ∪ (sensitiveCoords f x ∩ Tfalse) := by
    ext i
    simp only [mem_union, mem_inter, Ttrue, Tfalse, mem_filter, mem_univ, true_and]
    cases x i <;> simp
  have hdisj' : Disjoint (sensitiveCoords f x ∩ Ttrue) (sensitiveCoords f x ∩ Tfalse) :=
    Disjoint.mono inter_subset_right inter_subset_right hdisj
  have hsens_card : sensitivityAt f x = #(sensitiveCoords f x) := rfl
  rw [hsens_card, hsplit, card_union_of_disjoint hdisj']
  congr 1
  · split_ifs with h0 hne
    · rw [← hcard_true]
      congr 1
      ext i
      simp only [mem_inter, mem_sensitiveCoords, Ttrue, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hxi ↦ ⟨(isSensitiveCoord_iff_of_isSymmetric hf x i).mpr
        (Or.inl ⟨hxi, h0, hne⟩), hxi⟩⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hsens, hxi⟩ := mem_inter.mp hi
      have hxi' : x i = true := (mem_filter.mp hxi).2
      rcases (isSensitiveCoord_iff_of_isSymmetric hf x i).mp (mem_sensitiveCoords.mp hsens) with
        ⟨_, _, hne'⟩ | ⟨hf', _⟩
      · exact hne hne'
      · rw [hxi'] at hf'; exact Bool.noConfusion hf'
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi
      exact h0 (hcard_true ▸ card_pos.mpr ⟨i, (mem_inter.mp hi).2⟩)
  · split_ifs with hn hne
    · rw [← hcard_false]
      congr 1
      ext i
      simp only [mem_inter, mem_sensitiveCoords, Tfalse, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hxi ↦ ⟨(isSensitiveCoord_iff_of_isSymmetric hf x i).mpr
        (Or.inr ⟨hxi, hn, hne⟩), hxi⟩⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨hsens, hxi⟩ := mem_inter.mp hi
      have hxi' : x i = false := (mem_filter.mp hxi).2
      rcases (isSensitiveCoord_iff_of_isSymmetric hf x i).mp (mem_sensitiveCoords.mp hsens) with
        ⟨ht', _⟩ | ⟨_, _, hne'⟩
      · rw [hxi'] at ht'; exact Bool.noConfusion ht'
      · exact hne hne'
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi
      have hpos : 0 < n - weight x := hcard_false ▸ card_pos.mpr ⟨i, (mem_inter.mp hi).2⟩
      exact hn (by omega)

/-- **Turán's sensitivity lower bound (1984)**: every nonconstant `n`-variable symmetric Boolean
function has sensitivity at least `(n + 2) / 2` (`= ⌈(n + 1) / 2⌉`). -/
theorem turan_sensitivity_ge_of_isSymmetric {f : BoolFun n} (hf : f.IsSymmetric)
    (hnonconst : ∃ x y : BitString n, f x ≠ f y) :
    (n + 2) / 2 ≤ sensitivity f := by
  obtain ⟨x, y, hxy⟩ := hnonconst
  have hw_ne : compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ ≠
      compactTruthTable f ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩ := by
    rwa [compactTruthTable_weight hf, compactTruthTable_weight hf]
  have hex_adj : ∃ j : Fin n, compactTruthTable f j.castSucc ≠ compactTruthTable f j.succ := by
    by_contra hall
    push Not at hall
    have hconst : ∀ k : Fin (n + 1), compactTruthTable f k = compactTruthTable f 0 := by
      intro k
      induction k using Fin.induction with
      | zero => rfl
      | succ j ih => rw [← hall j, ih]
    exact hw_ne ((hconst _).trans (hconst _).symm)
  obtain ⟨j, hj⟩ := hex_adj
  let x₀ := canonicalOfWeight n j.castSucc
  let x₁ := canonicalOfWeight n j.succ
  have hx₀ : n - (j : ℕ) ≤ sensitivityAt f x₀ := by
    rw [sensitivityAt_of_isSymmetric hf x₀]
    have hw0 : weight x₀ = (j : ℕ) := weight_canonicalOfWeight n j.castSucc
    have hlt : weight x₀ < n := hw0 ▸ j.isLt
    have hne : compactTruthTable f ⟨weight x₀ + 1, Nat.succ_lt_succ hlt⟩ ≠
        compactTruthTable f ⟨weight x₀, Nat.lt_succ_of_le (weight_le_length x₀)⟩ := by
      have hf1 : (⟨weight x₀ + 1, Nat.succ_lt_succ hlt⟩ : Fin (n + 1)) = j.succ :=
        Fin.ext (by simp [hw0])
      have hf0 : (⟨weight x₀, Nat.lt_succ_of_le (weight_le_length x₀)⟩ : Fin (n + 1)) =
          j.castSucc := Fin.ext hw0
      rw [hf1, hf0]
      exact hj.symm
    refine le_trans ?_ (Nat.le_add_left _ _)
    split_ifs
    omega
  have hx₁ : (j : ℕ) + 1 ≤ sensitivityAt f x₁ := by
    rw [sensitivityAt_of_isSymmetric hf x₁]
    have hw1 : weight x₁ = (j : ℕ) + 1 := weight_canonicalOfWeight n j.succ
    have hpos : 0 < weight x₁ := by omega
    have hne : compactTruthTable f ⟨weight x₁ - 1, by have := weight_le_length x₁; omega⟩ ≠
        compactTruthTable f ⟨weight x₁, Nat.lt_succ_of_le (weight_le_length x₁)⟩ := by
      have hf0 : (⟨weight x₁ - 1, by have := weight_le_length x₁; omega⟩ : Fin (n + 1)) =
          j.castSucc := Fin.ext (by simp [hw1])
      have hf1 : (⟨weight x₁, Nat.lt_succ_of_le (weight_le_length x₁)⟩ : Fin (n + 1)) = j.succ :=
        Fin.ext hw1
      rw [hf0, hf1]
      exact hj
    refine le_trans ?_ (Nat.le_add_right _ _)
    split_ifs
    omega
  have hs0 : n - (j : ℕ) ≤ sensitivity f := hx₀.trans (sensitivityAt_le_sensitivity f x₀)
  have hs1 : (j : ℕ) + 1 ≤ sensitivity f := hx₁.trans (sensitivityAt_le_sensitivity f x₁)
  omega

/-! ### 3. Run-Length Composition and Maximum Sensitivity -/

/-- The run-length composition `Composition (n + 1)` associated to `f : BoolFun n` via its
compact truth table. -/
@[expose]
def symmComposition (f : BoolFun n) : _root_.Composition (n + 1) :=
  Enumerative.runComposition (compactTruthTable f)

/-- For a symmetric Boolean function `f` and an input `x : BitString n`, `sensitivityAt f x = n`
holds iff `weight x` is an isolated entry of `compactTruthTable f`. -/
theorem sensitivityAt_eq_card_iff_isolated {f : BoolFun n} (hf : f.IsSymmetric)
    (x : BitString n) :
    sensitivityAt f x = n ↔
      (∀ h : 0 < weight x,
        compactTruthTable f ⟨weight x - 1, by have := weight_le_length x; omega⟩ ≠
          compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩) ∧
      (∀ h : weight x < n,
        compactTruthTable f ⟨weight x + 1, Nat.succ_lt_succ h⟩ ≠
          compactTruthTable f ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩) := by
  rw [sensitivityAt_of_isSymmetric hf x]
  have hle : weight x ≤ n := weight_le_length x
  split_ifs with h0 h1 hn h2 hn' h2' hn'' h2''
  · exact ⟨fun _ ↦ ⟨fun _ ↦ h1, fun _ ↦ h2⟩, fun _ ↦ by omega⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (h.2 hn) h2⟩
    omega
  · refine ⟨fun _ ↦ ⟨fun _ ↦ h1, fun h ↦ absurd h hn⟩, fun _ ↦ ?_⟩
    omega
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (h.1 h0) h1⟩
    omega
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (h.1 h0) h1⟩
    omega
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (h.1 h0) h1⟩
    omega
  · refine ⟨fun _ ↦ ⟨fun h ↦ absurd h h0, fun _ ↦ h2''⟩, fun _ ↦ ?_⟩
    omega
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd (h.2 hn'') h2''⟩
    omega
  · refine ⟨fun _ ↦ ⟨fun h ↦ absurd h h0, fun h ↦ absurd h hn''⟩, fun _ ↦ ?_⟩
    omega

/-- **Maximum sensitivity iff `1` appears in the run-length composition**: an `n`-variable
symmetric Boolean function `f` satisfies `sensitivity f = n` iff
`1 ∈ (symmComposition f).blocks`. -/
theorem sensitivity_eq_iff_mem_one_symmComposition {f : BoolFun n}
    (hf : f.IsSymmetric) :
    sensitivity f = n ↔ 1 ∈ (symmComposition f).blocks := by
  rw [symmComposition, Enumerative.mem_one_runComposition_iff_exists_isolated]
  constructor
  · intro hsens
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, fun h ↦ absurd h (Nat.not_lt_zero 0), fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    · have hex : ∃ x : BitString n, sensitivityAt f x = n := by
        by_contra hall
        push Not at hall
        have hlt : sensitivity f < n := by
          have hsup : sensitivity f = Finset.univ.sup (sensitivityAt f) := rfl
          rw [hsup, Finset.sup_lt_iff (Nat.pos_of_ne_zero hn0)]
          intro x _
          exact lt_of_le_of_ne (sensitivityAt_le_card f x) (hall x)
        omega
      obtain ⟨x, hx⟩ := hex
      obtain ⟨hleft, hright⟩ := (sensitivityAt_eq_card_iff_isolated hf x).mp hx
      exact ⟨⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩, hleft, hright⟩
  · rintro ⟨k, hleft, hright⟩
    apply le_antisymm (sensitivity_le_card f)
    let x := canonicalOfWeight n k
    have hx_eq : sensitivityAt f x = n := by
      rw [sensitivityAt_eq_card_iff_isolated hf x]
      have hwx : weight x = (k : ℕ) := weight_canonicalOfWeight n k
      constructor
      · intro hpos
        have hkpos : 0 < (k : ℕ) := hwx ▸ hpos
        have hf0 : (⟨weight x - 1, by have := weight_le_length x; omega⟩ : Fin (n + 1)) =
            ⟨(k : ℕ) - 1, by omega⟩ := Fin.ext (by simp [hwx])
        have hf1 : (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ : Fin (n + 1)) = k :=
          Fin.ext hwx
        rw [hf0, hf1]
        exact hleft hkpos
      · intro hlt
        have hklt : (k : ℕ) < n := hwx ▸ hlt
        have hf0 : (⟨weight x + 1, Nat.succ_lt_succ hlt⟩ : Fin (n + 1)) =
            ⟨(k : ℕ) + 1, by omega⟩ := Fin.ext (by simp [hwx])
        have hf1 : (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ : Fin (n + 1)) = k :=
          Fin.ext hwx
        rw [hf0, hf1]
        exact hright hklt
    exact hx_eq.symm.trans_le (sensitivityAt_le_sensitivity f x)

/-- **Maximum sensitivity iff smallest summand is `1`**: for a symmetric Boolean function `f`,
`sensitivity f = n` holds iff `minPart (symmComposition f) = 1`. -/
theorem sensitivity_eq_iff_minPart_symmComposition_eq_one {f : BoolFun n}
    (hf : f.IsSymmetric) :
    sensitivity f = n ↔ Enumerative.Composition.minPart (symmComposition f) = 1 := by
  rw [sensitivity_eq_iff_mem_one_symmComposition hf, Enumerative.Composition.minPart_eq_one_iff]

/-- **Exact count of symmetric Boolean functions avoiding sensitivity `n`**: there are
`2 * Nat.fib n` symmetric `n`-variable Boolean functions with `sensitivity f < n`. -/
theorem card_isSymmetric_and_sensitivity_lt (n : ℕ) :
    Nat.card {f : BoolFun n | f.IsSymmetric ∧ sensitivity f < n} =
      2 * Nat.fib n := by
  classical
  rw [Nat.card_eq_fintype_card, ← Enumerative.card_filter_avoidsOne_runComposition n,
    ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨compactTruthTable f.val,
        Enumerative.Composition.avoidsOne_iff.mpr fun hmem ↦
          ne_of_lt f.property.2
            ((sensitivity_eq_iff_mem_one_symmComposition f.property.1).mpr hmem)⟩
      invFun := fun w ↦ ⟨ofCompactTruthTable w.val, isSymmetric_ofCompactTruthTable w.val, by
        have hle := sensitivity_le_card (ofCompactTruthTable w.val)
        have hne : sensitivity (ofCompactTruthTable w.val) ≠ n := by
          intro hsens
          have hmem := (sensitivity_eq_iff_mem_one_symmComposition
            (isSymmetric_ofCompactTruthTable w.val)).mp hsens
          rw [symmComposition, compactTruthTable_ofCompactTruthTable] at hmem
          exact Enumerative.Composition.avoidsOne_iff.mp w.property hmem
        omega⟩
      left_inv := fun f ↦ by
        ext x
        exact compactTruthTable_weight f.property.1 x
      right_inv := fun w ↦ by
        ext k
        exact congrFun (compactTruthTable_ofCompactTruthTable w.val) k }

/-- **Exact count of maximum-sensitivity symmetric Boolean functions**: for every `n : ℕ`,
there are `2 ^ (n + 1) - 2 * Nat.fib n` symmetric `n`-variable Boolean functions with
`sensitivity f = n`. -/
theorem card_isSymmetric_and_sensitivity_eq (n : ℕ) :
    Nat.card {f : BoolFun n | f.IsSymmetric ∧ sensitivity f = n} =
      2 ^ (n + 1) - 2 * Nat.fib n := by
  classical
  rw [Nat.card_eq_fintype_card, ← Enumerative.card_filter_minPart_runComposition_eq_one n,
    ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨compactTruthTable f.val,
        (sensitivity_eq_iff_minPart_symmComposition_eq_one f.property.1).mp f.property.2⟩
      invFun := fun w ↦ ⟨ofCompactTruthTable w.val, isSymmetric_ofCompactTruthTable w.val, by
        rw [sensitivity_eq_iff_minPart_symmComposition_eq_one
          (isSymmetric_ofCompactTruthTable w.val), symmComposition,
          compactTruthTable_ofCompactTruthTable]
        exact w.property⟩
      left_inv := fun f ↦ by
        ext x
        exact compactTruthTable_weight f.property.1 x
      right_inv := fun w ↦ by
        ext k
        exact congrFun (compactTruthTable_ofCompactTruthTable w.val) k }

-- Private witness check at `n = 3`: 12 of the 16 symmetric 3-variable Boolean functions have
-- sensitivity `3`.
example : Nat.card {f : BoolFun 3 | f.IsSymmetric ∧ sensitivity f = 3} = 12 := by
  rw [card_isSymmetric_and_sensitivity_eq 3]
  decide

end BooleanFunction.SymmetricSensitivity

end PaperLib
