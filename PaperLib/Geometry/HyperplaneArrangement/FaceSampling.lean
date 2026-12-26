/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.OrderedGaussian

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Positivity

/-!
# Constructive Hyperplane Arrangement Face Sampling with a Polynomial Arithmetic Budget

Computable, verified arrangement face sampling over any linearly ordered field `K`, with
polynomial bounds on the list length and the defined arithmetic/comparison budget, built on top of
`PaperLib.Geometry.HyperplaneArrangement.OrderedGaussian`:

1. **Algorithmic list helpers**:
   - `sublistsLenCost`: `r`-element sublists via `List.sublistsLen`, with exact length
     `L.length.choose r ≤ (L.length + 1) ^ r`.
   - `dedupSorted`: linear deduplication of adjacent equal elements, converting `Pairwise (· ≤ ·)`
     into strict monotonicity `Pairwise (· < ·)` while preserving exact membership.
   - `interleaveMidpoints`: inserts `t₀ - 1`, adjacent midpoints `(a + b) / 2`, and `t_last + 1`
     into a sorted list (defaulting to `[0]` when empty), of exact length `2 * xs.length + 1`.
2. **Dimension-recursive sampling (`sampleArrangementCost`, `sampleArrangement`,
   `sampleArrangementOps`)**:
   - At dimension `D = 0`, returns `([fun i ↦ Fin.elim0 i], 0)`.
   - At dimension `D = d + 1`, enumerates `(d + 1)`-element sublists, solves each
     `(d + 1) × (d + 1)` system with `solveLinearSystemCost`, collects the last coordinates of
     unique solutions, sorts with `mergeSortCost`, deduplicates with `dedupSorted`, interleaves
     midpoints with `interleaveMidpoints`, restricts all hyperplanes to each slice `x_{d} = t`
     via `restrictHyp`, recurses to dimension `d`, and lifts via `Fin.snoc`, accumulating the
     prescribed arithmetic and comparison charges.
   - `sampleArrangementCost` prepends all `D` coordinate hyperplanes `x_j = 0` so that every open
     face is pointed in each orthant.
3. **Completeness (`exists_mem_sampleArrangement_of_point`)**: for any `L` and any `x : Fin D → K`,
   there exists `y ∈ sampleArrangement D L` realizing the exact same sign vector `signOf h y =
   signOf h x` for all `h ∈ L`.
4. **Polynomial bounds (`length_sampleArrangement_le`, `sampleArrangementOps_le`)**: explicit
   dimension-only coefficients and exponents `arrSampleCoeff`, `arrSampleExp`, `arrOpsCoeff`,
   `arrOpsExp` bounding sample-list length and the prescribed operation budget polynomially in
   `L.length + 1`.
5. **Concrete `ℚ` witnesses**: 2D arrangement of 3 lines forming a triangle hitting all 7 regions,
   lower-dimensional boundary faces, the impossible sign pattern `(-1, -1, 1)`, and a 1D witness.

## Cost model

The second component is a budget in an abstract arithmetic schedule. It sums the Gaussian
elimination charges and merge-sort comparisons, charges `sorted.1.length` for deduplication
(even a singleton costs one unit, although `dedupSorted` makes no comparison on a singleton),
`2 * ts'.length` for interleaving, and `2 * L.length` per slice restriction plus recursive costs.
The polynomial bound is on this specified budget, not a bound on Lean reduction, execution time,
bit complexity, or list-processing overhead.

## Main declarations

- `HyperplaneArrangement.sublistsLenCost`, `HyperplaneArrangement.dedupSorted`,
  `HyperplaneArrangement.interleaveMidpoints`, `HyperplaneArrangement.restrictHyp`,
  `HyperplaneArrangement.coordHyps`.
- `HyperplaneArrangement.sampleArrangementAux`, `HyperplaneArrangement.sampleArrangementCost`,
  `HyperplaneArrangement.sampleArrangement`, `HyperplaneArrangement.sampleArrangementOps`.
- `HyperplaneArrangement.exists_mem_sampleArrangement_of_point`.
- `HyperplaneArrangement.arrSampleCoeff`, `HyperplaneArrangement.arrSampleExp`,
  `HyperplaneArrangement.arrOpsCoeff`, `HyperplaneArrangement.arrOpsExp`,
  `HyperplaneArrangement.length_sampleArrangement_le`,
  `HyperplaneArrangement.sampleArrangementOps_le`.
- `HyperplaneArrangement.sampleArrangement_triangle_regions_rat_witness`,
  `HyperplaneArrangement.sampleArrangement_triangle_faces_rat_witness`,
  `HyperplaneArrangement.sampleArrangement_one_dim_rat_witness`.

## References

* Aida Abiad, Stan van Hoesel, Valentin Michaux, *Optimization and complexity of inertia-type
  bounds on the independence and chromatic numbers of graph powers*, arXiv:2605.00524 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped Matrix

/-! ### 1. Sublists, sorted deduplication, and midpoint interleaving -/

section ListHelpers

/-- Enumerate all `r`-element sublists of `L` via `List.sublistsLen`. -/
@[expose] def sublistsLenCost {α : Type*} (r : ℕ) (L : List α) : List (List α) :=
  List.sublistsLen r L

lemma sublistsLenCost_def {α : Type*} (r : ℕ) (L : List α) :
    sublistsLenCost r L = List.sublistsLen r L := rfl

@[simp, grind =]
lemma mem_sublistsLenCost {α : Type*} {r : ℕ} {L sub : List α} :
    sub ∈ sublistsLenCost r L ↔ List.Sublist sub L ∧ sub.length = r := by
  rw [sublistsLenCost_def, List.mem_sublistsLen]

@[simp]
lemma length_sublistsLenCost {α : Type*} (r : ℕ) (L : List α) :
    (sublistsLenCost r L).length = L.length.choose r := by
  rw [sublistsLenCost_def, List.length_sublistsLen]

/-- Polynomial length bound `(sublistsLenCost r L).length ≤ (L.length + 1) ^ r`. -/
lemma length_sublistsLenCost_le {α : Type*} (r : ℕ) (L : List α) :
    (sublistsLenCost r L).length ≤ (L.length + 1) ^ r := by
  rw [length_sublistsLenCost]
  exact (Nat.choose_le_pow L.length r).trans (Nat.pow_le_pow_left (Nat.le_succ _) r)

/-- Deduplicate adjacent equal elements in a list. On a `(· ≤ ·)`-sorted list, produces a
strictly increasing list (`Pairwise (· < ·)`) with identical element membership. -/
@[expose] def dedupSorted {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: xs => if a = b then dedupSorted (b :: xs) else a :: dedupSorted (b :: xs)

@[simp]
lemma dedupSorted_nil {α : Type*} [DecidableEq α] : dedupSorted ([] : List α) = [] := rfl

@[simp]
lemma dedupSorted_singleton {α : Type*} [DecidableEq α] (a : α) :
    dedupSorted [a] = [a] := rfl

@[simp, grind =]
lemma mem_dedupSorted {α : Type*} [DecidableEq α] {a : α} :
    ∀ {xs : List α}, a ∈ dedupSorted xs ↔ a ∈ xs
  | [] => by simp
  | [b] => by simp
  | b :: c :: xs => by
    by_cases hbc : b = c
    · simp [dedupSorted, hbc, mem_dedupSorted]
    · simp only [dedupSorted, hbc, ↓reduceIte, List.mem_cons, mem_dedupSorted]

/-- Adjacent deduplication never increases list length. -/
lemma length_dedupSorted_le {α : Type*} [DecidableEq α] :
    ∀ (xs : List α), (dedupSorted xs).length ≤ xs.length
  | [] => by simp
  | [a] => by simp
  | a :: b :: xs => by
    by_cases hab : a = b
    · simp only [dedupSorted, hab, ↓reduceIte]
      exact (length_dedupSorted_le (b :: xs)).trans (Nat.le_succ _)
    · simp only [dedupSorted, hab, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ (length_dedupSorted_le (b :: xs))

/-- `dedupSorted xs` is empty if and only if `xs` is empty. -/
lemma dedupSorted_eq_nil_iff {α : Type*} [DecidableEq α] {xs : List α} :
    dedupSorted xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons a rest =>
    refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
    have ha : a ∈ dedupSorted (a :: rest) := mem_dedupSorted.mpr List.mem_cons_self
    rw [h] at ha
    simp at ha

/-- `dedupSorted` turns a `(· ≤ ·)`-sorted list into a strictly increasing `Pairwise (· < ·)`
list. -/
lemma dedupSorted_pairwise_lt {α : Type*} [PartialOrder α] [DecidableEq α] :
    ∀ {xs : List α}, xs.Pairwise (· ≤ ·) → (dedupSorted xs).Pairwise (· < ·)
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: xs, h => by
    by_cases hab : a = b
    · simp only [dedupSorted, hab, ↓reduceIte]
      exact dedupSorted_pairwise_lt h.tail
    · simp only [dedupSorted, hab, ↓reduceIte]
      refine List.Pairwise.cons (fun z hz ↦ ?_) (dedupSorted_pairwise_lt h.tail)
      rw [mem_dedupSorted] at hz
      have hab_lt : a < b := lt_of_le_of_ne (List.rel_of_pairwise_cons h List.mem_cons_self) hab
      rcases List.mem_cons.mp hz with rfl | hzx
      · exact hab_lt
      · exact lt_of_lt_of_le hab_lt (List.rel_of_pairwise_cons h.tail hzx)

private def interleaveMidpointsAux {K : Type*} [Field K] : List K → List K
  | [] => []
  | [t] => [t, t + 1]
  | a :: b :: xs => a :: (a + b) / 2 :: interleaveMidpointsAux (b :: xs)

private lemma length_interleaveMidpointsAux {K : Type*} [Field K] :
    ∀ xs : List K, (interleaveMidpointsAux xs).length = 2 * xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: xs => by
    simp only [interleaveMidpointsAux, List.length_cons,
      length_interleaveMidpointsAux (b :: xs)]
    ring

private lemma mem_interleaveMidpointsAux_of_mem {K : Type*} [Field K] :
    ∀ {xs : List K} {a : K}, a ∈ xs → a ∈ interleaveMidpointsAux xs
  | [], _, h => by simp at h
  | [t], a, h => by simp only [List.mem_singleton] at h; subst h; simp [interleaveMidpointsAux]
  | b :: c :: xs, a, h => by
    simp only [interleaveMidpointsAux, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | hbc
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_interleaveMidpointsAux_of_mem hbc))

private lemma getLast_add_one_mem_interleaveMidpointsAux {K : Type*} [Field K] :
    ∀ {xs : List K} (hne : xs ≠ []), xs.getLast hne + 1 ∈ interleaveMidpointsAux xs
  | [], h => absurd rfl h
  | [t], _ => by simp [interleaveMidpointsAux]
  | _ :: b :: xs, _ => by
    simp only [interleaveMidpointsAux, List.mem_cons]
    refine Or.inr (Or.inr ?_)
    have hlast := getLast_add_one_mem_interleaveMidpointsAux (List.cons_ne_nil b xs)
    simpa [List.getLast_cons] using hlast

private lemma midpoint_mem_interleaveMidpointsAux {K : Type*} [Field K] :
    ∀ {xs l₁ l₂ : List K} {a b : K}, xs = l₁ ++ a :: b :: l₂ →
      (a + b) / 2 ∈ interleaveMidpointsAux xs
  | [], _, _, _, _, h => by simp at h
  | [_], _, _, _, _, h => by
    have hlen := congrArg List.length h
    simp at hlen
    omega
  | c :: d :: xs, [], l₂, a, b, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [interleaveMidpointsAux]
  | c :: d :: xs, _ :: l₁, l₂, a, b, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [interleaveMidpointsAux, List.mem_cons]
    exact Or.inr (Or.inr (midpoint_mem_interleaveMidpointsAux h.2))

/-- Given a sorted list `xs`, insert `t₀ - 1` before the head, `(a + b) / 2` between every
adjacent pair, and `t_last + 1` after the tail (returning `[0]` on `[]`). Always has length
`2 * xs.length + 1`. -/
def interleaveMidpoints {K : Type*} [Field K] : List K → List K
  | [] => [0]
  | t :: xs => (t - 1) :: interleaveMidpointsAux (t :: xs)

@[simp]
lemma interleaveMidpoints_nil {K : Type*} [Field K] :
    interleaveMidpoints ([] : List K) = [0] := by rfl

@[simp]
lemma length_interleaveMidpoints {K : Type*} [Field K] (xs : List K) :
    (interleaveMidpoints xs).length = 2 * xs.length + 1 := by
  cases xs with
  | nil => rfl
  | cons t rest =>
    simp only [interleaveMidpoints, List.length_cons, length_interleaveMidpointsAux]

/-- Every element of `xs` belongs to `interleaveMidpoints xs`. -/
lemma mem_interleaveMidpoints_of_mem {K : Type*} [Field K] {xs : List K} {a : K}
    (ha : a ∈ xs) : a ∈ interleaveMidpoints xs := by
  cases xs with
  | nil => simp at ha
  | cons t rest =>
    exact List.mem_cons_of_mem _ (mem_interleaveMidpointsAux_of_mem ha)

/-- For a nonempty list `t₀ :: xs`, `t₀ - 1` belongs to `interleaveMidpoints (t₀ :: xs)`. -/
lemma head_sub_one_mem_interleaveMidpoints {K : Type*} [Field K] (t₀ : K) (xs : List K) :
    t₀ - 1 ∈ interleaveMidpoints (t₀ :: xs) :=
  List.mem_cons_self

/-- For a nonempty list `xs`, `xs.getLast hne + 1` belongs to `interleaveMidpoints xs`. -/
lemma getLast_add_one_mem_interleaveMidpoints {K : Type*} [Field K] {xs : List K} (hne : xs ≠ []) :
    xs.getLast hne + 1 ∈ interleaveMidpoints xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons t rest =>
    exact List.mem_cons_of_mem _ (getLast_add_one_mem_interleaveMidpointsAux hne)

/-- The midpoint `(a + b) / 2` of any adjacent pair `a, b` in `xs` belongs to
`interleaveMidpoints xs`. -/
lemma midpoint_mem_interleaveMidpoints {K : Type*} [Field K] {xs l₁ l₂ : List K} {a b : K}
    (h : xs = l₁ ++ a :: b :: l₂) : (a + b) / 2 ∈ interleaveMidpoints xs := by
  cases xs with
  | nil => simp at h
  | cons t rest =>
    exact List.mem_cons_of_mem _ (midpoint_mem_interleaveMidpointsAux h)

private lemma interleaveMidpointsAux_subset_cons {K : Type*} [Field K] (t₀ t₁ : K) (rest : List K) :
    ∀ x ∈ interleaveMidpointsAux (t₁ :: rest),
      x ∈ interleaveMidpointsAux (t₀ :: t₁ :: rest) := by
  intro x hx
  simp only [interleaveMidpointsAux, List.mem_cons]
  exact Or.inr (Or.inr hx)

private lemma interleaveMidpoints_placement {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ {xs : List K}, xs ≠ [] → xs.Pairwise (· < ·) → ∀ c : K,
      c ∈ xs ∨
      (∃ m ∈ interleaveMidpoints xs, ∃ t₀ ∈ xs, m = t₀ - 1 ∧ m < t₀ ∧
        (∀ t ∈ xs, c < t) ∧ (∀ t ∈ xs, t₀ ≤ t)) ∨
      (∃ m ∈ interleaveMidpoints xs, ∃ t₁ ∈ xs, m = t₁ + 1 ∧ t₁ < m ∧
        (∀ t ∈ xs, t < c) ∧ (∀ t ∈ xs, t ≤ t₁)) ∨
      (∃ m ∈ interleaveMidpoints xs, ∃ a ∈ xs, ∃ b ∈ xs,
        a < m ∧ m < b ∧ a < c ∧ c < b ∧ (∀ t ∈ xs, t ≤ a ∨ b ≤ t))
  | [], hne, _, _ => absurd rfl hne
  | [t₀], _, _, c => by
    rcases lt_trichotomy c t₀ with hlt | rfl | hgt
    · refine Or.inr (Or.inl ⟨t₀ - 1, head_sub_one_mem_interleaveMidpoints t₀ [], t₀,
        List.mem_singleton.mpr rfl, rfl, by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_⟩)
      · rw [List.mem_singleton.mp ht]; exact hlt
      · rw [List.mem_singleton.mp ht]
    · exact Or.inl List.mem_cons_self
    · refine Or.inr (Or.inr (Or.inl ⟨t₀ + 1, ?_, t₀, List.mem_singleton.mpr rfl, rfl,
        by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_⟩))
      · simp [interleaveMidpoints, interleaveMidpointsAux]
      · rw [List.mem_singleton.mp ht]; exact hgt
      · rw [List.mem_singleton.mp ht]
  | t₀ :: t₁ :: rest, _, hinc, c => by
    have ht₀t₁ : t₀ < t₁ := List.rel_of_pairwise_cons hinc List.mem_cons_self
    rcases lt_trichotomy c t₀ with hct₀ | rfl | ht₀c
    · refine Or.inr (Or.inl ⟨t₀ - 1, head_sub_one_mem_interleaveMidpoints t₀ _, t₀,
        List.mem_cons_self, rfl, by linarith, fun t ht ↦ ?_, fun t ht ↦ ?_⟩)
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact hct₀
        · exact lt_trans hct₀ (List.rel_of_pairwise_cons hinc ht')
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons hinc ht').le
    · exact Or.inl List.mem_cons_self
    · by_cases hct₁ : c < t₁
      · refine Or.inr (Or.inr (Or.inr ⟨(t₀ + t₁) / 2, ?_, t₀, List.mem_cons_self, t₁,
          List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ht₀c, hct₁, fun t ht ↦ ?_⟩))
        · exact midpoint_mem_interleaveMidpoints (l₁ := []) (l₂ := rest) rfl
        · linarith
        · linarith
        · rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inl le_rfl
          · rcases List.mem_cons.mp ht' with rfl | ht''
            · exact Or.inr le_rfl
            · exact Or.inr (List.rel_of_pairwise_cons hinc.tail ht'').le
      · have ht₁c : t₁ ≤ c := not_lt.mp hct₁
        rcases interleaveMidpoints_placement (List.cons_ne_nil t₁ rest) hinc.tail c with
          hc_mem | ⟨m, hm, u, hu, rfl, -, hlt_u, _⟩ |
          ⟨m, hm, u, hu, hm_eq, hum, hlt_c, hle_u⟩ |
          ⟨m, hm, a, ha, b, hb, ham, hmb, hac, hcb, hpart⟩
        · exact Or.inl (List.mem_cons_of_mem _ hc_mem)
        · exact absurd (hlt_u t₁ List.mem_cons_self) (not_lt.mpr ht₁c)
        · have hm_aux : m ∈ interleaveMidpointsAux (t₁ :: rest) := by
            simp only [interleaveMidpoints, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exfalso
              have ht₁u : t₁ ≤ u := by
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact le_rfl
                · exact (List.rel_of_pairwise_cons hinc.tail hu').le
              linarith
            · exact hm'
          refine Or.inr (Or.inr (Or.inl ⟨m,
            List.mem_cons_of_mem _ (interleaveMidpointsAux_subset_cons t₀ t₁ rest m hm_aux),
            u, List.mem_cons_of_mem _ hu, hm_eq, hum, fun t ht ↦ ?_, fun t ht ↦ ?_⟩))
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact lt_of_lt_of_le ht₀t₁ ht₁c
            · exact hlt_c t ht'
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact le_trans ht₀t₁.le (hle_u t₁ List.mem_cons_self)
            · exact hle_u t ht'
        · have hm_aux : m ∈ interleaveMidpointsAux (t₁ :: rest) := by
            simp only [interleaveMidpoints, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exfalso
              have ht₁a : t₁ ≤ a := by
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact le_rfl
                · exact (List.rel_of_pairwise_cons hinc.tail ha').le
              linarith
            · exact hm'
          refine Or.inr (Or.inr (Or.inr ⟨m,
            List.mem_cons_of_mem _ (interleaveMidpointsAux_subset_cons t₀ t₁ rest m hm_aux),
            a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb,
            ham, hmb, hac, hcb, fun t ht ↦ ?_⟩))
          rcases List.mem_cons.mp ht with rfl | ht'
          · have ht₁a : t₁ ≤ a := by
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact le_rfl
              · exact (List.rel_of_pairwise_cons hinc.tail ha').le
            exact Or.inl (le_trans ht₀t₁.le ht₁a)
          · exact hpart t ht'

end ListHelpers

/-! ### 2. Dimension-recursive hyperplane arrangement sampler -/

section Sampler

/-- Restrict a hyperplane `(a, c)` in `Fin (d + 1) → K` to the hyperplane slice where the last
coordinate is fixed to `t : K`. -/
@[expose] def restrictHyp {K : Type*} [Ring K] {d : ℕ} (t : K) (h : (Fin (d + 1) → K) × K) :
    (Fin d → K) × K :=
  (fun j ↦ h.1 j.castSucc, h.2 - h.1 (Fin.last d) * t)

lemma restrictHyp_def {K : Type*} [Ring K] {d : ℕ} (t : K) (h : (Fin (d + 1) → K) × K) :
    restrictHyp t h = (fun j ↦ h.1 j.castSucc, h.2 - h.1 (Fin.last d) * t) := rfl

@[simp, grind =]
lemma restrictHyp_mk {K : Type*} [Ring K] {d : ℕ} (t : K) (a : Fin (d + 1) → K) (c : K) :
    restrictHyp t (a, c) = (fun j ↦ a j.castSucc, c - a (Fin.last d) * t) := rfl

/-- Evaluating `signOf h` on a lifted vector `Fin.snoc y t` agrees with evaluating the slice
restriction `restrictHyp t h` at `y`. -/
lemma signOf_snoc_eq_signOf_restrictHyp {K : Type*} [CommRing K] [LinearOrder K]
    {d : ℕ} (t : K) (h : (Fin (d + 1) → K) × K) (y : Fin d → K) :
    signOf h (Fin.snoc y t) = signOf (restrictHyp t h) y := by
  rw [signOf_def, signOf_def, restrictHyp_def]
  congr 1
  have hdot : h.1 ⬝ᵥ Fin.snoc y t =
      (∑ j : Fin d, h.1 j.castSucc * y j) + h.1 (Fin.last d) * t := by
    simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hdot]
  change (∑ j : Fin d, h.1 j.castSucc * y j) + h.1 (Fin.last d) * t - h.2 =
    (∑ j : Fin d, h.1 j.castSucc * y j) - (h.2 - h.1 (Fin.last d) * t)
  ring

/-- The `D` coordinate hyperplanes `x_j = 0` in `Fin D → K`. -/
@[expose] def coordHyps {K : Type*} [Zero K] [One K] (D : ℕ) : List ((Fin D → K) × K) :=
  List.ofFn fun j : Fin D ↦ (Pi.single j (1 : K), (0 : K))

lemma coordHyps_def {K : Type*} [Zero K] [One K] (D : ℕ) :
    coordHyps D = List.ofFn fun j : Fin D ↦ (Pi.single j (1 : K), (0 : K)) := rfl

@[simp]
lemma length_coordHyps {K : Type*} [Zero K] [One K] (D : ℕ) :
    (coordHyps (K := K) D).length = D := by
  rw [coordHyps_def, List.length_ofFn]

/-- Every coordinate hyperplane `x_j = 0` belongs to `coordHyps D`. -/
lemma mem_coordHyps {K : Type*} [Zero K] [One K] (D : ℕ) (j : Fin D) :
    (Pi.single j (1 : K), (0 : K)) ∈ coordHyps D := by
  rw [coordHyps_def]
  exact List.mem_ofFn.mpr ⟨j, rfl⟩

/-- Restricting a coordinate hyperplane `x_j = 0` (`j < d`) to the slice `x_d = t` yields the
coordinate hyperplane `x_j = 0` in dimension `d`. -/
lemma coordHyp_restrictHyp {K : Type*} [Ring K] {d : ℕ} (t : K) (j : Fin d) :
    restrictHyp t (Pi.single j.castSucc (1 : K), (0 : K)) = (Pi.single j (1 : K), (0 : K)) := by
  rw [restrictHyp_mk]
  ext k
  · simp only [Pi.single_apply, Fin.castSucc_inj]
  · simp [Fin.castSucc_ne_last]

private def listToSystem {K : Type*} [Zero K] (D : ℕ) (sub : List ((Fin D → K) × K)) :
    Matrix (Fin D) (Fin D) K × (Fin D → K) :=
  (Matrix.of fun i ↦ (sub[i.val]?.getD (0, 0)).1, fun i ↦ (sub[i.val]?.getD (0, 0)).2)

private def collectVerticesLast {K : Type*} [Field K] [DecidableEq K] (d : ℕ) :
    List (List ((Fin (d + 1) → K) × K)) → List K × ℕ
  | [] => ([], 0)
  | sub :: subs =>
    let sys := listToSystem (d + 1) sub
    let res := solveLinearSystemCost (d + 1) sys.1 sys.2
    let rest := collectVerticesLast d subs
    match res.1 with
    | none => (rest.1, res.2 + rest.2)
    | some v => (v (Fin.last d) :: rest.1, res.2 + rest.2)

private lemma length_collectVerticesLast_le {K : Type*} [Field K] [DecidableEq K] (d : ℕ) :
    ∀ subs : List (List ((Fin (d + 1) → K) × K)),
      (collectVerticesLast d subs).1.length ≤ subs.length
  | [] => by simp [collectVerticesLast]
  | sub :: subs => by
    simp only [collectVerticesLast]
    rcases (solveLinearSystemCost (d + 1) (listToSystem (d + 1) sub).1
      (listToSystem (d + 1) sub).2).1 with _ | v
    · exact (length_collectVerticesLast_le d subs).trans (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (length_collectVerticesLast_le d subs)

private lemma ops_collectVerticesLast_le {K : Type*} [Field K] [DecidableEq K] (d : ℕ) :
    ∀ subs : List (List ((Fin (d + 1) → K) × K)),
      (collectVerticesLast d subs).2 ≤ subs.length * solveLinearSystemOps (d + 1)
  | [] => by simp [collectVerticesLast]
  | sub :: subs => by
    simp only [collectVerticesLast]
    have hsys := solveLinearSystemCost_ops_le (d + 1) (listToSystem (d + 1) sub).1
      (listToSystem (d + 1) sub).2
    have hrest := ops_collectVerticesLast_le d subs
    rcases (solveLinearSystemCost (d + 1) (listToSystem (d + 1) sub).1
      (listToSystem (d + 1) sub).2).1 with _ | v
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · simp only [List.length_cons, Nat.succ_mul]
      omega

private lemma mem_collectVerticesLast {K : Type*} [Field K] [DecidableEq K] (d : ℕ) :
    ∀ {subs : List (List ((Fin (d + 1) → K) × K))} {x : K},
      x ∈ (collectVerticesLast d subs).1 ↔
        ∃ sub ∈ subs, ∃ v, solveLinearSystem (d + 1) (listToSystem (d + 1) sub).1
          (listToSystem (d + 1) sub).2 = some v ∧ v (Fin.last d) = x
  | [], x => by simp [collectVerticesLast]
  | sub :: subs, x => by
    simp only [collectVerticesLast, List.mem_cons]
    have hdef : (solveLinearSystemCost (d + 1) (listToSystem (d + 1) sub).1
        (listToSystem (d + 1) sub).2).1 =
        solveLinearSystem (d + 1) (listToSystem (d + 1) sub).1
          (listToSystem (d + 1) sub).2 := (solveLinearSystem_def _ _ _).symm
    rcases hres : (solveLinearSystemCost (d + 1) (listToSystem (d + 1) sub).1
        (listToSystem (d + 1) sub).2).1 with _ | v
    · rw [hres] at hdef
      simp only [mem_collectVerticesLast, exists_eq_or_imp, ← hdef]
      constructor
      · rintro ⟨sub', hsub', w, hw, rfl⟩
        exact Or.inr ⟨sub', hsub', w, hw, rfl⟩
      · rintro (⟨w, hw, _⟩ | hrest)
        · simp at hw
        · exact hrest
    · rw [hres] at hdef
      simp only [List.mem_cons, mem_collectVerticesLast, exists_eq_or_imp, ← hdef]
      constructor
      · rintro (rfl | ⟨sub', hsub', w, hw, rfl⟩)
        · exact Or.inl ⟨v, rfl, rfl⟩
        · exact Or.inr ⟨sub', hsub', w, hw, rfl⟩
      · rintro (⟨w, hw, rfl⟩ | hrest)
        · simp only [Option.some.injEq] at hw
          exact Or.inl (by rw [hw])
        · exact Or.inr hrest

private def sampleOverCoords {K : Type*} [Ring K]
    (d : ℕ) (L : List ((Fin (d + 1) → K) × K))
    (recFn : List ((Fin d → K) × K) → List (Fin d → K) × ℕ) :
    List K → List (Fin (d + 1) → K) × ℕ
  | [] => ([], 0)
  | t :: ts =>
    let restricted := L.map (restrictHyp t)
    let subRes := recFn restricted
    let rest := sampleOverCoords d L recFn ts
    (subRes.1.map (fun y ↦ Fin.snoc y t) ++ rest.1, 2 * L.length + subRes.2 + rest.2)

private lemma mem_sampleOverCoords {K : Type*} [Ring K]
    (d : ℕ) (L : List ((Fin (d + 1) → K) × K))
    (recFn : List ((Fin d → K) × K) → List (Fin d → K) × ℕ) :
    ∀ {coords : List K} {t : K} {y : Fin d → K},
      t ∈ coords → y ∈ (recFn (L.map (restrictHyp t))).1 →
        Fin.snoc y t ∈ (sampleOverCoords d L recFn coords).1
  | [], _, _, ht, _ => by simp at ht
  | c :: cs, t, y, ht, hy => by
    simp only [sampleOverCoords, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ht with rfl | hcs
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr (mem_sampleOverCoords d L recFn hcs hy)

private lemma length_sampleOverCoords_le {K : Type*} [Ring K]
    (d : ℕ) (L : List ((Fin (d + 1) → K) × K))
    (recFn : List ((Fin d → K) × K) → List (Fin d → K) × ℕ)
    {M : ℕ}
    (hbound : ∀ L' : List ((Fin d → K) × K), L'.length = L.length → (recFn L').1.length ≤ M) :
    ∀ coords : List K, (sampleOverCoords d L recFn coords).1.length ≤ coords.length * M
  | [] => by simp [sampleOverCoords]
  | t :: ts => by
    simp only [sampleOverCoords, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul]
    have h1 := hbound (L.map (restrictHyp t)) (List.length_map _)
    have h2 := length_sampleOverCoords_le d L recFn hbound ts
    omega

private lemma ops_sampleOverCoords_le {K : Type*} [Ring K]
    (d : ℕ) (L : List ((Fin (d + 1) → K) × K))
    (recFn : List ((Fin d → K) × K) → List (Fin d → K) × ℕ)
    {M : ℕ} (hbound : ∀ L' : List ((Fin d → K) × K), L'.length = L.length → (recFn L').2 ≤ M) :
    ∀ coords : List K,
      (sampleOverCoords d L recFn coords).2 ≤ coords.length * (2 * L.length + M)
  | [] => by simp [sampleOverCoords]
  | t :: ts => by
    simp only [sampleOverCoords, List.length_cons, Nat.succ_mul]
    have h1 := hbound (L.map (restrictHyp t)) (List.length_map _)
    have h2 := ops_sampleOverCoords_le d L recFn hbound ts
    linarith

/-- Dimension-recursive face sampler on an arrangement `L` assumed to contain the coordinate
hyperplanes, returning the sample points in `Fin D → K` and the modeled arithmetic/comparison
budget specified above. -/
def sampleArrangementAux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (D : ℕ) → List ((Fin D → K) × K) → List (Fin D → K) × ℕ
  | 0, _ => ([fun i ↦ Fin.elim0 i], 0)
  | d + 1, L =>
    let subs := sublistsLenCost (d + 1) L
    let raw := collectVerticesLast d subs
    let sorted := mergeSortCost (fun a b ↦ decide (a ≤ b)) raw.1
    let ts := dedupSorted sorted.1
    let ts' := if ts.isEmpty then [0] else ts
    let coords := interleaveMidpoints ts'
    let recAll := sampleOverCoords d L (sampleArrangementAux d) coords
    (recAll.1, raw.2 + sorted.2 + sorted.1.length + 2 * ts'.length + recAll.2)

@[simp]
lemma sampleArrangementAux_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : List ((Fin 0 → K) × K)) :
    sampleArrangementAux 0 L = ([fun i ↦ Fin.elim0 i], 0) := by rfl

/-- Constructive arrangement face sampler with an abstract arithmetic budget: prepends the `D`
coordinate hyperplanes `x_j = 0` to `L` and calls `sampleArrangementAux`. -/
def sampleArrangementCost {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : ℕ) (L : List ((Fin D → K) × K)) : List (Fin D → K) × ℕ :=
  sampleArrangementAux D (coordHyps D ++ L)

lemma sampleArrangementCost_def {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : ℕ) (L : List ((Fin D → K) × K)) :
    sampleArrangementCost D L = sampleArrangementAux D (coordHyps D ++ L) := by rfl

/-- Sample point list computed by `sampleArrangementCost D L`. -/
def sampleArrangement {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : ℕ) (L : List ((Fin D → K) × K)) : List (Fin D → K) :=
  (sampleArrangementCost D L).1

lemma sampleArrangement_def {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : ℕ) (L : List ((Fin D → K) × K)) :
    sampleArrangement D L = (sampleArrangementCost D L).1 := by rfl

/-- Prescribed arithmetic/comparison budget of `sampleArrangementCost D L`, not a measured
operation count. -/
def sampleArrangementOps {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : ℕ) (L : List ((Fin D → K) × K)) : ℕ :=
  (sampleArrangementCost D L).2

lemma sampleArrangementOps_def {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D : ℕ) (L : List ((Fin D → K) × K)) :
    sampleArrangementOps D L = (sampleArrangementCost D L).2 := by rfl

end Sampler

/-! ### 3. Completeness theorem -/

section Completeness

private lemma vertex_rows_injective {K : Type*} [Field K] {D : ℕ}
    {S : Fin D → (Fin D → K) × K}
    (hker : ∀ w : Fin D → K, (∀ i : Fin D, (S i).1 ⬝ᵥ w = 0) → w = 0) :
    Function.Injective S := by
  let M : Matrix (Fin D) (Fin D) K := Matrix.of fun i ↦ (S i).1
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    exact hker w fun i ↦ congrFun hw i
  have hsurj : Function.Surjective M.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  intro i j hij
  by_contra hne
  obtain ⟨w, hw⟩ := hsurj (Pi.single i (1 : K))
  have hwi : (S i).1 ⬝ᵥ w = 1 := by
    simpa [M, Matrix.mulVec] using congrFun hw i
  have hwj : (S j).1 ⬝ᵥ w = 0 := by
    simpa [M, Matrix.mulVec, Ne.symm hne] using congrFun hw j
  rw [hij] at hwi
  exact one_ne_zero (hwi.symm.trans hwj)

private lemma exists_sublist_perm_ofFn {α : Type*} {D : ℕ} (L : List α)
    {S : Fin D → α} (hmem : ∀ i, S i ∈ L) (hinj : Function.Injective S) :
    ∃ sub ∈ sublistsLenCost D L, sub.Perm (List.ofFn S) := by
  classical
  let idx : Fin D → Fin L.length := fun i ↦
    ⟨(List.mem_iff_getElem.mp (hmem i)).choose,
      (List.mem_iff_getElem.mp (hmem i)).choose_spec.1⟩
  have hidx_eq : ∀ i, L[(idx i).val] = S i := fun i ↦
    (List.mem_iff_getElem.mp (hmem i)).choose_spec.2
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    apply hinj
    rw [← hidx_eq i, ← hidx_eq j, hij]
  let P : Fin L.length → Bool := fun k ↦ decide (∃ i : Fin D, idx i = k)
  let idxs : List (Fin L.length) := (List.finRange L.length).filter P
  let sub : List α := idxs.map (fun k ↦ L[k.val])
  have hL_eq : (List.finRange L.length).map (fun k ↦ L[k.val]) = L := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have hsub_sub : List.Sublist sub L := by
    rw [← hL_eq]
    exact (List.filter_sublist).map _
  have hidxs_nodup : idxs.Nodup := (List.nodup_finRange _).filter _
  have hrange_nodup : ((List.finRange D).map idx).Nodup :=
    (List.nodup_finRange _).map hidx_inj
  have hidxs_perm : idxs.Perm ((List.finRange D).map idx) := by
    rw [List.perm_ext_iff_of_nodup hidxs_nodup hrange_nodup]
    intro k
    simp only [idxs, List.mem_filter, List.mem_finRange, true_and, P, decide_eq_true_eq,
      List.mem_map]
  have hsub_perm : sub.Perm (List.ofFn S) := by
    have hmap := hidxs_perm.map (fun k : Fin L.length ↦ L[k.val])
    have hrhs :
        ((List.finRange D).map idx).map (fun k : Fin L.length ↦ L[k.val]) = List.ofFn S := by
      rw [List.map_map, List.ofFn_eq_map]
      refine List.map_congr_left fun i _ ↦ ?_
      exact hidx_eq i
    rwa [hrhs] at hmap
  refine ⟨sub, mem_sublistsLenCost.mpr ⟨hsub_sub, ?_⟩, hsub_perm⟩
  rw [hsub_perm.length_eq, List.length_ofFn]

private lemma vertex_last_mem_collectVerticesLast {K : Type*} [Field K] [DecidableEq K]
    {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    {S : Fin (d + 1) → (Fin (d + 1) → K) × K} {v : Fin (d + 1) → K}
    (hmem : ∀ i, S i ∈ L) (hker : ∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0)
    (hsol : ∀ i, (S i).1 ⬝ᵥ v = (S i).2) :
    v (Fin.last d) ∈ (collectVerticesLast d (sublistsLenCost (d + 1) L)).1 := by
  obtain ⟨sub, hsub_mem, hsub_perm⟩ :=
    exists_sublist_perm_ofFn L hmem (vertex_rows_injective hker)
  have hsub_len : sub.length = d + 1 := (mem_sublistsLenCost.mp hsub_mem).2
  set sys := listToSystem (d + 1) sub
  have hrow_mem : ∀ i : Fin (d + 1), sub[i.val]?.getD (0, 0) ∈ List.ofFn S := fun i ↦ by
    have hi : i.val < sub.length := hsub_len.symm ▸ i.isLt
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact hsub_perm.mem_iff.mp (List.getElem_mem (l := sub) hi)
  have hS_mem_rows : ∀ j : Fin (d + 1), ∃ i : Fin (d + 1),
      sub[i.val]?.getD (0, 0) = S j := fun j ↦ by
    have hj : S j ∈ sub := hsub_perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hj
    refine ⟨⟨idx, hsub_len ▸ hidx_lt⟩, ?_⟩
    rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
  have hsys_sol : sys.1 *ᵥ v = sys.2 := by
    ext i
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hrow_mem i)
    simp only [sys, listToSystem, Matrix.mulVec, Matrix.of_apply]
    rw [← hj]
    exact hsol j
  have hsys_inj : ∀ w : Fin (d + 1) → K, sys.1 *ᵥ w = 0 → w = 0 := fun w hw ↦ by
    refine hker w fun j ↦ ?_
    obtain ⟨i, hi⟩ := hS_mem_rows j
    have hwi := congrFun hw i
    simp only [sys, listToSystem, Matrix.mulVec, Matrix.of_apply, Pi.zero_apply] at hwi
    rwa [hi] at hwi
  have hsolve := solveLinearSystem_eq_some_of_inj hsys_sol hsys_inj
  exact (mem_collectVerticesLast d).mpr ⟨sub, hsub_mem, v, hsolve, rfl⟩

private lemma inClosure_of_signOf_eq {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {D : ℕ} (L : List ((Fin D → K) × K)) {x y : Fin D → K}
    (hy : ∀ h ∈ L, signOf h y = signOf h x) : InClosure L x y := by
  rw [inClosure_iff]
  intro h hhL
  have hs := hy h hhL
  rw [signOf_def, signOf_def] at hs
  refine ⟨fun hz ↦ ?_, fun hp ↦ ?_, fun hn ↦ ?_⟩
  · rw [signOf_def] at hz; rw [hz] at hs; exact sub_eq_zero.mp (sign_eq_zero_iff.mp hs)
  · rw [signOf_def] at hp; rw [hp] at hs; exact sub_nonneg.mp (sign_eq_one_iff.mp hs).le
  · rw [signOf_def] at hn; rw [hn] at hs; exact sub_nonpos.mp (sign_eq_neg_one_iff.mp hs).le

private lemma signOf_convex_combo_closure {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {D : ℕ} (L : List ((Fin D → K) × K))
    {x y₁ y₂ : Fin D → K}
    (hy₁ : ∀ h ∈ L, signOf h y₁ = signOf h x) (hy₂ : InClosure L x y₂)
    {μ : K} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ h ∈ L, signOf h ((1 - μ) • y₁ + μ • y₂) = signOf h x := by
  intro h hhL
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have hdot : h.1 ⬝ᵥ ((1 - μ) • y₁ + μ • y₂) - h.2 =
      (1 - μ) * (h.1 ⬝ᵥ y₁ - h.2) + μ * (h.1 ⬝ᵥ y₂ - h.2) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [signOf_def, hdot]
  have hs1 := hy₁ h hhL
  rw [signOf_def] at hs1
  have hcl := (inClosure_iff L x y₂).mp hy₂ h hhL
  rcases hsg : SignType.sign (h.1 ⬝ᵥ x - h.2) with _ | _ | _
  · have h01 : h.1 ⬝ᵥ y₁ - h.2 = 0 := sign_eq_zero_iff.mp (hs1.trans hsg)
    have h02 : h.1 ⬝ᵥ y₂ - h.2 = 0 := sub_eq_zero.mpr (hcl.1 (by simpa [signOf_def] using hsg))
    rw [h01, h02, mul_zero, mul_zero, add_zero, sign_zero, signOf_def, hsg]
    rfl
  · have hneg1 : h.1 ⬝ᵥ y₁ - h.2 < 0 := sign_eq_neg_one_iff.mp (hs1.trans hsg)
    have hle2 : h.1 ⬝ᵥ y₂ - h.2 ≤ 0 :=
      sub_nonpos.mpr (hcl.2.2 (by simpa [signOf_def] using hsg))
    have hcomb : (1 - μ) * (h.1 ⬝ᵥ y₁ - h.2) + μ * (h.1 ⬝ᵥ y₂ - h.2) < 0 :=
      add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h1μ hneg1)
        (mul_nonpos_of_nonneg_of_nonpos hμ0 hle2)
    rw [sign_neg hcomb, signOf_def, hsg]
    rfl
  · have hpos1 : 0 < h.1 ⬝ᵥ y₁ - h.2 := sign_eq_one_iff.mp (hs1.trans hsg)
    have hge2 : 0 ≤ h.1 ⬝ᵥ y₂ - h.2 :=
      sub_nonneg.mpr (hcl.2.1 (by simpa [signOf_def] using hsg))
    have hcomb : 0 < (1 - μ) * (h.1 ⬝ᵥ y₁ - h.2) + μ * (h.1 ⬝ᵥ y₂ - h.2) :=
      add_pos_of_pos_of_nonneg (mul_pos h1μ hpos1) (mul_nonneg hμ0 hge2)
    rw [sign_pos hcomb, signOf_def, hsg]
    rfl

private lemma signOf_convex_combo_open {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {D : ℕ} (L : List ((Fin D → K) × K))
    {x y₁ y₂ : Fin D → K}
    (hy₁ : ∀ h ∈ L, signOf h y₁ = signOf h x) (hy₂ : ∀ h ∈ L, signOf h y₂ = signOf h x)
    {μ : K} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∀ h ∈ L, signOf h ((1 - μ) • y₁ + μ • y₂) = signOf h x := by
  rcases eq_or_lt_of_le hμ1 with rfl | hμ_lt
  · simpa using hy₂
  · exact signOf_convex_combo_closure L hy₁ (inClosure_of_signOf_eq L hy₂) hμ0 hμ_lt

private lemma interp_between_open {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    {x y₁ y₂ : Fin (d + 1) → K}
    (hy₁ : ∀ h ∈ L, signOf h y₁ = signOf h x) (hy₂ : ∀ h ∈ L, signOf h y₂ = signOf h x)
    {t : K} (ht1 : y₁ (Fin.last d) ≤ t) (ht2 : t ≤ y₂ (Fin.last d)) :
    ∃ y : Fin (d + 1) → K, (∀ h ∈ L, signOf h y = signOf h x) ∧ y (Fin.last d) = t := by
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
  · exact ⟨y₁, hy₁, rfl⟩
  · have hdiff : 0 < y₂ (Fin.last d) - y₁ (Fin.last d) := sub_pos.mpr (lt_of_lt_of_le ht1_lt ht2)
    let μ : K := (t - y₁ (Fin.last d)) / (y₂ (Fin.last d) - y₁ (Fin.last d))
    have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.mpr ht1) hdiff.le
    have hμ1 : μ ≤ 1 := (div_le_one hdiff).mpr (sub_le_sub_right ht2 _)
    refine ⟨(1 - μ) • y₁ + μ • y₂, signOf_convex_combo_open L hy₁ hy₂ hμ0 hμ1, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, μ]
    field_simp [hdiff.ne']
    ring

private lemma interp_between_open_closure {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    {x y₁ y₂ : Fin (d + 1) → K}
    (hy₁ : ∀ h ∈ L, signOf h y₁ = signOf h x) (hy₂ : InClosure L x y₂)
    {t : K} (ht1 : y₁ (Fin.last d) ≤ t) (ht2 : t < y₂ (Fin.last d)) :
    ∃ y : Fin (d + 1) → K, (∀ h ∈ L, signOf h y = signOf h x) ∧ y (Fin.last d) = t := by
  have hdiff : 0 < y₂ (Fin.last d) - y₁ (Fin.last d) := sub_pos.mpr (lt_of_le_of_lt ht1 ht2)
  let μ : K := (t - y₁ (Fin.last d)) / (y₂ (Fin.last d) - y₁ (Fin.last d))
  have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.mpr ht1) hdiff.le
  have hμ1 : μ < 1 := (div_lt_one hdiff).mpr (sub_lt_sub_right ht2 _)
  refine ⟨(1 - μ) • y₁ + μ • y₂, signOf_convex_combo_closure L hy₁ hy₂ hμ0 hμ1, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, μ]
  field_simp [hdiff.ne']
  ring

private lemma interp_between_closure_open {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    {x y₁ y₂ : Fin (d + 1) → K}
    (hy₁ : InClosure L x y₁) (hy₂ : ∀ h ∈ L, signOf h y₂ = signOf h x)
    {t : K} (ht1 : y₁ (Fin.last d) < t) (ht2 : t ≤ y₂ (Fin.last d)) :
    ∃ y : Fin (d + 1) → K, (∀ h ∈ L, signOf h y = signOf h x) ∧ y (Fin.last d) = t := by
  have hdiff : 0 < y₂ (Fin.last d) - y₁ (Fin.last d) := sub_pos.mpr (lt_of_lt_of_le ht1 ht2)
  let μ : K := (y₂ (Fin.last d) - t) / (y₂ (Fin.last d) - y₁ (Fin.last d))
  have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.mpr ht2) hdiff.le
  have hμ1 : μ < 1 := (div_lt_one hdiff).mpr (sub_lt_sub_left ht1 _)
  refine ⟨(1 - μ) • y₂ + μ • y₁, signOf_convex_combo_closure L hy₂ hy₁ hμ0 hμ1, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, μ]
  field_simp [hdiff.ne']
  ring

private lemma hit_last_coord_ge {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (hcoord : ∀ j : Fin (d + 1), (Pi.single j (1 : K), (0 : K)) ∈ L)
    (x : Fin (d + 1) → K) {m : K} (hxm : x (Fin.last d) ≤ m)
    (hvert : ∀ (S : Fin (d + 1) → (Fin (d + 1) → K) × K) (v : Fin (d + 1) → K),
      (∀ i, S i ∈ L) → (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) →
      (∀ i, (S i).1 ⬝ᵥ v = (S i).2) → x (Fin.last d) ≤ v (Fin.last d) → m < v (Fin.last d)) :
    ∃ x' : Fin (d + 1) → K, (∀ h ∈ L, signOf h x' = signOf h x) ∧ x' (Fin.last d) = m := by
  rcases exists_unbounded_ge_or_vertex_ge L hcoord x with
    hray | ⟨S, v, hSL, hSker, hSv, hvcl, hxv⟩
  · obtain ⟨w, hw_sgn, hmw⟩ := hray m
    exact interp_between_open L (fun _ _ ↦ rfl) hw_sgn hxm hmw
  · exact interp_between_open_closure L (fun _ _ ↦ rfl) hvcl hxm
      (hvert S v hSL hSker hSv hxv)

private lemma hit_last_coord_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (hcoord : ∀ j : Fin (d + 1), (Pi.single j (1 : K), (0 : K)) ∈ L)
    (x : Fin (d + 1) → K) {m : K} (hmx : m ≤ x (Fin.last d))
    (hvert : ∀ (S : Fin (d + 1) → (Fin (d + 1) → K) × K) (v : Fin (d + 1) → K),
      (∀ i, S i ∈ L) → (∀ w, (∀ i, (S i).1 ⬝ᵥ w = 0) → w = 0) →
      (∀ i, (S i).1 ⬝ᵥ v = (S i).2) → v (Fin.last d) ≤ x (Fin.last d) → v (Fin.last d) < m) :
    ∃ x' : Fin (d + 1) → K, (∀ h ∈ L, signOf h x' = signOf h x) ∧ x' (Fin.last d) = m := by
  rcases exists_unbounded_le_or_vertex_le L hcoord x with
    hray | ⟨S, v, hSL, hSker, hSv, hvcl, hvx⟩
  · obtain ⟨z, hz_sgn, hzm⟩ := hray m
    exact interp_between_open L hz_sgn (fun _ _ ↦ rfl) hzm hmx
  · exact interp_between_closure_open L hvcl (fun _ _ ↦ rfl)
      (hvert S v hSL hSker hSv hvx) hmx

private lemma exists_openFace_with_last_coord {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (L : List ((Fin (d + 1) → K) × K))
    (hcoord : ∀ j : Fin (d + 1), (Pi.single j (1 : K), (0 : K)) ∈ L)
    (x : Fin (d + 1) → K) :
    let raw := collectVerticesLast d (sublistsLenCost (d + 1) L)
    let ts := dedupSorted (mergeSortCost (fun a b ↦ decide (a ≤ b)) raw.1).1
    let ts' := if ts.isEmpty then [0] else ts
    ∃ t ∈ interleaveMidpoints ts', ∃ x' : Fin (d + 1) → K,
      (∀ h ∈ L, signOf h x' = signOf h x) ∧ x' (Fin.last d) = t := by
  intro raw ts ts'
  have hzero_raw : (0 : K) ∈ raw.1 := by
    let S₀ : Fin (d + 1) → (Fin (d + 1) → K) × K := fun j ↦ (Pi.single j (1 : K), (0 : K))
    have h0 := vertex_last_mem_collectVerticesLast L (S := S₀) (v := (0 : Fin (d + 1) → K))
      hcoord (fun w hw ↦ funext fun j ↦ by simpa [S₀] using hw j) (fun i ↦ by simp [S₀])
    simpa using h0
  have hperm_raw : (mergeSortCost (fun a b : K ↦ decide (a ≤ b)) raw.1).1.Perm raw.1 :=
    mergeSortCost_perm _ raw.1
  have hsort_raw : (mergeSortCost (fun a b : K ↦ decide (a ≤ b)) raw.1).1.Pairwise (· ≤ ·) :=
    mergeSortCost_sorted (fun a b : K ↦ by simp) raw.1
  have hts_inc : ts.Pairwise (· < ·) := dedupSorted_pairwise_lt hsort_raw
  have hts_mem : ∀ a : K, a ∈ ts ↔ a ∈ raw.1 := fun a ↦ by
    rw [mem_dedupSorted, hperm_raw.mem_iff]
  have hzero_ts : (0 : K) ∈ ts := (hts_mem 0).mpr hzero_raw
  have hts_ne : ts ≠ [] := fun h ↦ by rw [h] at hzero_ts; simp at hzero_ts
  have hts'_eq : ts' = ts := by
    have hnot : ts.isEmpty = false := List.isEmpty_eq_false_iff.mpr hts_ne
    simp [ts', hnot]
  rw [hts'_eq]
  rcases interleaveMidpoints_placement hts_ne hts_inc (x (Fin.last d)) with
    hx_mem |
    ⟨m, hm_coords, t₀, _, _, hmt₀, hlt_all, ht₀_min⟩ |
    ⟨m, hm_coords, t₁, _, _, ht₁m, hgt_all, ht₁_max⟩ |
    ⟨m, hm_coords, a, _, b, _, ham, hmb, hax, hxb, hpart⟩
  · exact ⟨x (Fin.last d), mem_interleaveMidpoints_of_mem hx_mem, x, fun _ _ ↦ rfl, rfl⟩
  · refine ⟨m, hm_coords, ?_⟩
    by_cases hmx : m ≤ x (Fin.last d)
    · exact hit_last_coord_le L hcoord x hmx fun S v hSL hSker hSv hvx ↦
        absurd (hlt_all _ ((hts_mem _).mpr (vertex_last_mem_collectVerticesLast L hSL hSker hSv)))
          (not_lt.mpr hvx)
    · exact hit_last_coord_ge L hcoord x (not_le.mp hmx).le fun S v hSL hSker hSv _ ↦
        lt_of_lt_of_le hmt₀ (ht₀_min _ ((hts_mem _).mpr
          (vertex_last_mem_collectVerticesLast L hSL hSker hSv)))
  · refine ⟨m, hm_coords, ?_⟩
    by_cases hxm : x (Fin.last d) ≤ m
    · exact hit_last_coord_ge L hcoord x hxm fun S v hSL hSker hSv hxv ↦
        absurd (hgt_all _ ((hts_mem _).mpr (vertex_last_mem_collectVerticesLast L hSL hSker hSv)))
          (not_lt.mpr hxv)
    · exact hit_last_coord_le L hcoord x (not_le.mp hxm).le fun S v hSL hSker hSv _ ↦
        lt_of_le_of_lt (ht₁_max _ ((hts_mem _).mpr
          (vertex_last_mem_collectVerticesLast L hSL hSker hSv))) ht₁m
  · refine ⟨m, hm_coords, ?_⟩
    by_cases hxm : x (Fin.last d) ≤ m
    · exact hit_last_coord_ge L hcoord x hxm fun S v hSL hSker hSv hxv ↦
        lt_of_lt_of_le hmb ((hpart _ ((hts_mem _).mpr
          (vertex_last_mem_collectVerticesLast L hSL hSker hSv))).resolve_left
            (not_le.mpr (lt_of_lt_of_le hax hxv)))
    · exact hit_last_coord_le L hcoord x (not_le.mp hxm).le fun S v hSL hSker hSv hvx ↦
        lt_of_le_of_lt ((hpart _ ((hts_mem _).mpr
          (vertex_last_mem_collectVerticesLast L hSL hSker hSv))).resolve_right
            (not_le.mpr (lt_of_le_of_lt hvx hxb))) ham

private theorem exists_mem_sampleArrangementAux {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ {D : ℕ} (L : List ((Fin D → K) × K)),
      (∀ j : Fin D, (Pi.single j (1 : K), (0 : K)) ∈ L) →
      ∀ x : Fin D → K, ∃ y ∈ (sampleArrangementAux D L).1, ∀ h ∈ L, signOf h y = signOf h x
  | 0, _, _, x => by
    refine ⟨fun i ↦ Fin.elim0 i, by simp, fun h _ ↦ ?_⟩
    congr 1
    ext i
    exact Fin.elim0 i
  | d + 1, L, hcoord, x => by
    obtain ⟨t, ht_coords, x', hx'_sgn, hx'_last⟩ :=
      exists_openFace_with_last_coord L hcoord x
    let L' : List ((Fin d → K) × K) := L.map (restrictHyp t)
    have hcoord' : ∀ j : Fin d, (Pi.single j (1 : K), (0 : K)) ∈ L' := fun j ↦
      List.mem_map.mpr ⟨(Pi.single j.castSucc (1 : K), (0 : K)), hcoord j.castSucc,
        coordHyp_restrictHyp t j⟩
    let x'init : Fin d → K := fun j ↦ x' j.castSucc
    obtain ⟨y, hy_mem, hy_sgn⟩ := exists_mem_sampleArrangementAux L' hcoord' x'init
    have hsnoc_x' : Fin.snoc x'init t = x' := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [hx'_last]
      | cast j => simp [x'init]
    refine ⟨Fin.snoc y t, ?_, fun h hhL ↦ ?_⟩
    · simp only [sampleArrangementAux]
      exact mem_sampleOverCoords d L (sampleArrangementAux d) ht_coords hy_mem
    · rw [signOf_snoc_eq_signOf_restrictHyp,
        hy_sgn (restrictHyp t h) (List.mem_map.mpr ⟨h, hhL, rfl⟩),
        ← signOf_snoc_eq_signOf_restrictHyp, hsnoc_x', hx'_sgn h hhL]

/-- **Completeness of `sampleArrangement`**: for any finite affine hyperplane arrangement `L` in
`Fin D → K` over a linearly ordered field `K`, every point `x : Fin D → K` shares its exact sign
vector on `L` with some sampled point `y ∈ sampleArrangement D L`. -/
theorem exists_mem_sampleArrangement_of_point {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {D : ℕ} (L : List ((Fin D → K) × K)) (x : Fin D → K) :
    ∃ y ∈ sampleArrangement D L, ∀ h ∈ L, signOf h y = signOf h x := by
  have hcoord : ∀ j : Fin D, (Pi.single j (1 : K), (0 : K)) ∈ coordHyps D ++ L := fun j ↦
    List.mem_append_left _ (mem_coordHyps D j)
  obtain ⟨y, hy_mem, hy_sgn⟩ := exists_mem_sampleArrangementAux (coordHyps D ++ L) hcoord x
  exact ⟨y, by simpa [sampleArrangement_def, sampleArrangementCost_def] using hy_mem,
    fun h hhL ↦ hy_sgn h (List.mem_append_right _ hhL)⟩

end Completeness

/-! ### 4. Polynomial size and operation-count bounds -/

section ComplexityBounds

/-- Exponent in the polynomial sample-point bound for dimension `D`. -/
@[expose] def arrSampleExp : ℕ → ℕ
  | 0 => 0
  | d + 1 => arrSampleExp d + (d + 1)

@[simp]
lemma arrSampleExp_zero : arrSampleExp 0 = 0 := rfl

@[simp]
lemma arrSampleExp_succ (d : ℕ) : arrSampleExp (d + 1) = arrSampleExp d + (d + 1) := rfl

/-- Dimension-dependent prefactor in the polynomial sample-point bound for dimension `D`. -/
@[expose] def arrSampleCoeff (D : ℕ) : ℕ :=
  3 ^ D * (D + 1) ^ arrSampleExp D

lemma arrSampleCoeff_def (D : ℕ) :
    arrSampleCoeff D = 3 ^ D * (D + 1) ^ arrSampleExp D := rfl

/-- Exponent in the polynomial operation-count bound for dimension `D`. -/
@[expose] def arrOpsExp : ℕ → ℕ
  | 0 => 0
  | d + 1 => arrOpsExp d + (d + 2)

@[simp]
lemma arrOpsExp_zero : arrOpsExp 0 = 0 := rfl

@[simp]
lemma arrOpsExp_succ (d : ℕ) : arrOpsExp (d + 1) = arrOpsExp d + (d + 2) := rfl

/-- Recursive operation-count prefactor for `sampleArrangementAux` in dimension `D`. -/
@[expose] def arrOpsAuxCoeff : ℕ → ℕ
  | 0 => 0
  | d + 1 => 10 * (d + 2) ^ 3 + 41 + 3 * arrOpsAuxCoeff d

@[simp]
lemma arrOpsAuxCoeff_zero : arrOpsAuxCoeff 0 = 0 := rfl

@[simp]
lemma arrOpsAuxCoeff_succ (d : ℕ) :
    arrOpsAuxCoeff (d + 1) = 10 * (d + 2) ^ 3 + 41 + 3 * arrOpsAuxCoeff d := rfl

/-- Dimension-dependent prefactor in the polynomial operation-count bound for dimension `D`. -/
@[expose] def arrOpsCoeff (D : ℕ) : ℕ :=
  arrOpsAuxCoeff D * (D + 1) ^ arrOpsExp D

lemma arrOpsCoeff_def (D : ℕ) :
    arrOpsCoeff D = arrOpsAuxCoeff D * (D + 1) ^ arrOpsExp D := rfl

private lemma clog_two_le_self (k : ℕ) : Nat.clog 2 k ≤ k :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le

private lemma two_mul_le_arrOpsExp : ∀ D : ℕ, 2 * D ≤ arrOpsExp D
  | 0 => by simp [arrOpsExp]
  | d + 1 => by
    have ih := two_mul_le_arrOpsExp d
    simp only [arrOpsExp]
    omega

private lemma length_sampleArrangementAux_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ {D : ℕ} (L : List ((Fin D → K) × K)),
      (sampleArrangementAux D L).1.length ≤ 3 ^ D * (L.length + 1) ^ arrSampleExp D
  | 0, L => by simp [arrSampleExp]
  | d + 1, L => by
    simp only [sampleArrangementAux]
    set subs := sublistsLenCost (d + 1) L
    set raw := collectVerticesLast d subs
    set sorted := mergeSortCost (fun a b : K ↦ decide (a ≤ b)) raw.1
    set ts := dedupSorted sorted.1
    set ts' := if ts.isEmpty then ([0] : List K) else ts
    set coords := interleaveMidpoints ts'
    have hsubs : subs.length ≤ (L.length + 1) ^ (d + 1) := length_sublistsLenCost_le (d + 1) L
    have hraw : raw.1.length ≤ (L.length + 1) ^ (d + 1) :=
      (length_collectVerticesLast_le d subs).trans hsubs
    have hsorted : sorted.1.length ≤ (L.length + 1) ^ (d + 1) := by
      dsimp only [sorted]
      rw [(mergeSortCost_perm _ raw.1).length_eq]
      exact hraw
    have hts : ts.length ≤ (L.length + 1) ^ (d + 1) :=
      (length_dedupSorted_le sorted.1).trans hsorted
    have hts' : ts'.length ≤ (L.length + 1) ^ (d + 1) := by
      dsimp only [ts']
      split
      · exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      · exact hts
    have hcoords : coords.length ≤ 3 * (L.length + 1) ^ (d + 1) := by
      rw [length_interleaveMidpoints]
      have hpos : 1 ≤ (L.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      omega
    have hrec_bound : ∀ L' : List ((Fin d → K) × K), L'.length = L.length →
        (sampleArrangementAux d L').1.length ≤ 3 ^ d * (L.length + 1) ^ arrSampleExp d :=
      fun L' hL' ↦ by
        rw [← hL']
        exact length_sampleArrangementAux_le L'
    have hover := length_sampleOverCoords_le d L (sampleArrangementAux d) hrec_bound coords
    calc
      (sampleOverCoords d L (sampleArrangementAux d) coords).1.length
        ≤ coords.length * (3 ^ d * (L.length + 1) ^ arrSampleExp d) := hover
      _ ≤ 3 * (L.length + 1) ^ (d + 1) * (3 ^ d * (L.length + 1) ^ arrSampleExp d) :=
          Nat.mul_le_mul_right _ hcoords
      _ = 3 ^ (d + 1) * (L.length + 1) ^ arrSampleExp (d + 1) := by
          rw [arrSampleExp_succ, pow_succ', pow_add]
          ring

private lemma ops_sampleArrangementAux_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ∀ {D : ℕ} (L : List ((Fin D → K) × K)),
      (sampleArrangementAux D L).2 ≤ arrOpsAuxCoeff D * (L.length + 1) ^ arrOpsExp D
  | 0, L => by simp [sampleArrangementAux, arrOpsAuxCoeff]
  | d + 1, L => by
    simp only [sampleArrangementAux]
    set m := L.length
    set subs := sublistsLenCost (d + 1) L
    set raw := collectVerticesLast d subs
    set sorted := mergeSortCost (fun a b : K ↦ decide (a ≤ b)) raw.1
    set ts := dedupSorted sorted.1
    set ts' := if ts.isEmpty then ([0] : List K) else ts
    set coords := interleaveMidpoints ts'
    have hpos_m : 1 ≤ m + 1 := Nat.succ_pos m
    have hpow_ge1 : 1 ≤ (m + 1) ^ (d + 1) := Nat.one_le_pow _ _ hpos_m
    have hsubs : subs.length ≤ (m + 1) ^ (d + 1) := length_sublistsLenCost_le (d + 1) L
    have hraw_len : raw.1.length ≤ (m + 1) ^ (d + 1) :=
      (length_collectVerticesLast_le d subs).trans hsubs
    have hsorted_len : sorted.1.length ≤ (m + 1) ^ (d + 1) := by
      dsimp only [sorted]
      rw [(mergeSortCost_perm _ raw.1).length_eq]
      exact hraw_len
    have hts' : ts'.length ≤ (m + 1) ^ (d + 1) := by
      dsimp only [ts']
      split
      · exact hpow_ge1
      · exact (length_dedupSorted_le sorted.1).trans hsorted_len
    have hcoords : coords.length ≤ 3 * (m + 1) ^ (d + 1) := by
      rw [length_interleaveMidpoints]
      omega
    have hraw_ops : raw.2 ≤ 10 * (d + 2) ^ 3 * (m + 1) ^ (d + 1) := by
      have h1 := ops_collectVerticesLast_le d subs
      have h2 := solveLinearSystemOps_le (d + 1)
      calc
        raw.2 ≤ subs.length * solveLinearSystemOps (d + 1) := h1
        _ ≤ (m + 1) ^ (d + 1) * (10 * (d + 2) ^ 3) := Nat.mul_le_mul hsubs h2
        _ = 10 * (d + 2) ^ 3 * (m + 1) ^ (d + 1) := by ring
    have hsorted_ops : sorted.2 ≤ 32 * (m + 1) ^ (2 * (d + 1)) := by
      have h1 := mergeSortCost_ops_le (fun a b : K ↦ decide (a ≤ b)) raw.1
      have hlog : Nat.clog 2 (raw.1.length + 1) + 1 ≤ 3 * (m + 1) ^ (d + 1) := by
        have hc := clog_two_le_self (raw.1.length + 1)
        omega
      have hlen1 : raw.1.length + 1 ≤ 2 * (m + 1) ^ (d + 1) := by omega
      calc
        sorted.2 ≤ 4 * (raw.1.length + 1) * (Nat.clog 2 (raw.1.length + 1) + 1) := h1
        _ ≤ 4 * (2 * (m + 1) ^ (d + 1)) * (3 * (m + 1) ^ (d + 1)) := by gcongr
        _ = 24 * ((m + 1) ^ (d + 1)) ^ 2 := by ring
        _ ≤ 32 * (m + 1) ^ (2 * (d + 1)) := by
          rw [← pow_mul, mul_comm (d + 1) 2]
          exact Nat.mul_le_mul_right _ (by decide)
    have hrec_bound : ∀ L' : List ((Fin d → K) × K), L'.length = m →
        (sampleArrangementAux d L').2 ≤ arrOpsAuxCoeff d * (m + 1) ^ arrOpsExp d :=
      fun L' hL' ↦ by
        rw [← hL']
        exact ops_sampleArrangementAux_le L'
    have hover : (sampleOverCoords d L (sampleArrangementAux d) coords).2 ≤
        3 * (2 + arrOpsAuxCoeff d) * (m + 1) ^ arrOpsExp (d + 1) := by
      have h1 := ops_sampleOverCoords_le d L (sampleArrangementAux d) hrec_bound coords
      have hm_le : 2 * m ≤ 2 * (m + 1) ^ (arrOpsExp d + 1) := by
        have hpow1 : 1 ≤ (m + 1) ^ arrOpsExp d := Nat.one_le_pow _ _ hpos_m
        calc
          2 * m ≤ 2 * (m + 1) := by omega
          _ = 2 * ((m + 1) * 1) := by ring
          _ ≤ 2 * ((m + 1) * (m + 1) ^ arrOpsExp d) := by gcongr
          _ = 2 * (m + 1) ^ (arrOpsExp d + 1) := by rw [pow_succ']
      have hrec_le : arrOpsAuxCoeff d * (m + 1) ^ arrOpsExp d ≤
          arrOpsAuxCoeff d * (m + 1) ^ (arrOpsExp d + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos_m (Nat.le_succ _))
      calc
        (sampleOverCoords d L (sampleArrangementAux d) coords).2
          ≤ coords.length * (2 * m + arrOpsAuxCoeff d * (m + 1) ^ arrOpsExp d) := h1
        _ ≤ (3 * (m + 1) ^ (d + 1)) *
              (2 * (m + 1) ^ (arrOpsExp d + 1) + arrOpsAuxCoeff d * (m + 1) ^ (arrOpsExp d + 1)) :=
            Nat.mul_le_mul hcoords (Nat.add_le_add hm_le hrec_le)
        _ = 3 * (2 + arrOpsAuxCoeff d) * ((m + 1) ^ (d + 1) * (m + 1) ^ (arrOpsExp d + 1)) := by
            ring
        _ = 3 * (2 + arrOpsAuxCoeff d) * (m + 1) ^ arrOpsExp (d + 1) := by
            rw [← pow_add, arrOpsExp_succ]
            ring_nf
    have hexp_d1 : d + 1 ≤ arrOpsExp (d + 1) := by
      simp only [arrOpsExp]
      omega
    have hexp_2d : 2 * (d + 1) ≤ arrOpsExp (d + 1) := by
      have h2 := two_mul_le_arrOpsExp d
      simp only [arrOpsExp]
      omega
    have hpow_d1 : (m + 1) ^ (d + 1) ≤ (m + 1) ^ arrOpsExp (d + 1) :=
      Nat.pow_le_pow_right hpos_m hexp_d1
    have hpow_2d : (m + 1) ^ (2 * (d + 1)) ≤ (m + 1) ^ arrOpsExp (d + 1) :=
      Nat.pow_le_pow_right hpos_m hexp_2d
    calc
      raw.2 + sorted.2 + sorted.1.length + 2 * ts'.length +
          (sampleOverCoords d L (sampleArrangementAux d) coords).2
        ≤ 10 * (d + 2) ^ 3 * (m + 1) ^ (d + 1) + 32 * (m + 1) ^ (2 * (d + 1)) +
            (m + 1) ^ (d + 1) + 2 * (m + 1) ^ (d + 1) +
            3 * (2 + arrOpsAuxCoeff d) * (m + 1) ^ arrOpsExp (d + 1) := by omega
      _ ≤ 10 * (d + 2) ^ 3 * (m + 1) ^ arrOpsExp (d + 1) +
            32 * (m + 1) ^ arrOpsExp (d + 1) +
            (m + 1) ^ arrOpsExp (d + 1) +
            2 * (m + 1) ^ arrOpsExp (d + 1) +
            3 * (2 + arrOpsAuxCoeff d) * (m + 1) ^ arrOpsExp (d + 1) := by
          gcongr
      _ = arrOpsAuxCoeff (d + 1) * (m + 1) ^ arrOpsExp (d + 1) := by
          rw [arrOpsAuxCoeff_succ]
          ring

private lemma add_add_one_le_mul_succ (D m : ℕ) : D + m + 1 ≤ (D + 1) * (m + 1) := by
  have h : (D + 1) * (m + 1) = D * m + (D + m + 1) := by ring
  omega

/-- Polynomial upper bound on the number of points produced by `sampleArrangement D L`. -/
theorem length_sampleArrangement_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : ℕ) (L : List ((Fin D → K) × K)) :
    (sampleArrangement D L).length ≤ arrSampleCoeff D * (L.length + 1) ^ arrSampleExp D := by
  rw [sampleArrangement_def, sampleArrangementCost_def]
  have haux := length_sampleArrangementAux_le (coordHyps D ++ L)
  have hlen : (coordHyps (K := K) D ++ L).length + 1 ≤ (D + 1) * (L.length + 1) := by
    rw [List.length_append, length_coordHyps]
    exact add_add_one_le_mul_succ D L.length
  calc
    (sampleArrangementAux D (coordHyps D ++ L)).1.length
      ≤ 3 ^ D * ((coordHyps (K := K) D ++ L).length + 1) ^ arrSampleExp D := haux
    _ ≤ 3 ^ D * ((D + 1) * (L.length + 1)) ^ arrSampleExp D := by gcongr
    _ = arrSampleCoeff D * (L.length + 1) ^ arrSampleExp D := by
      rw [arrSampleCoeff_def, mul_pow]
      ring

/-- Polynomial upper bound on the abstract arithmetic/comparison budget of
`sampleArrangementCost D L`. -/
theorem sampleArrangementOps_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : ℕ) (L : List ((Fin D → K) × K)) :
    sampleArrangementOps D L ≤ arrOpsCoeff D * (L.length + 1) ^ arrOpsExp D := by
  rw [sampleArrangementOps_def, sampleArrangementCost_def]
  have haux := ops_sampleArrangementAux_le (coordHyps D ++ L)
  have hlen : (coordHyps (K := K) D ++ L).length + 1 ≤ (D + 1) * (L.length + 1) := by
    rw [List.length_append, length_coordHyps]
    exact add_add_one_le_mul_succ D L.length
  calc
    (sampleArrangementAux D (coordHyps D ++ L)).2
      ≤ arrOpsAuxCoeff D * ((coordHyps (K := K) D ++ L).length + 1) ^ arrOpsExp D := haux
    _ ≤ arrOpsAuxCoeff D * ((D + 1) * (L.length + 1)) ^ arrOpsExp D := by gcongr
    _ = arrOpsCoeff D * (L.length + 1) ^ arrOpsExp D := by
      rw [arrOpsCoeff_def, mul_pow]
      ring

end ComplexityBounds

/-! ### 5. Concrete `[Nontrivial]` `ℚ` witnesses -/

section Witnesses

private lemma dotProduct_fin2 {a b : Fin 2 → ℚ} : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma sample_region_of_witness {L : List ((Fin 2 → ℚ) × ℚ)} (x : Fin 2 → ℚ)
    {s₀ s₁ s₂ : SignType} (hL : L = [(![1, 0], 1), (![0, 1], 1), (![1, 1], 3)])
    (h0 : signOf (![1, 0], (1 : ℚ)) x = s₀)
    (h1 : signOf (![0, 1], (1 : ℚ)) x = s₁)
    (h2 : signOf (![1, 1], (3 : ℚ)) x = s₂) :
    ∃ y ∈ sampleArrangement 2 L,
      signOf (![1, 0], (1 : ℚ)) y = s₀ ∧
      signOf (![0, 1], (1 : ℚ)) y = s₁ ∧
      signOf (![1, 1], (3 : ℚ)) y = s₂ := by
  obtain ⟨y, hy_mem, hy_sgn⟩ := exists_mem_sampleArrangement_of_point L x
  refine ⟨y, hy_mem, ?_, ?_, ?_⟩
  · rw [hy_sgn (![1, 0], 1) (by simp [hL]), h0]
  · rw [hy_sgn (![0, 1], 1) (by simp [hL]), h1]
  · rw [hy_sgn (![1, 1], 3) (by simp [hL]), h2]

/-- Concrete `ℚ` witness: for the 2D arrangement of 3 lines `x₀ = 1`, `x₁ = 1`, `x₀ + x₁ = 3`
forming a triangle, `sampleArrangement 2 L` hits all 7 realizable full-dimensional regions, has
cardinality at least 7, obeys the polynomial size and operation bounds, and no point in `ℚ²` can
realize the impossible 8th strict sign pattern `(-1, -1, 1)`. -/
theorem sampleArrangement_triangle_regions_rat_witness :
    let h₀ : (Fin 2 → ℚ) × ℚ := (![1, 0], 1)
    let h₁ : (Fin 2 → ℚ) × ℚ := (![0, 1], 1)
    let h₂ : (Fin 2 → ℚ) × ℚ := (![1, 1], 3)
    let L : List ((Fin 2 → ℚ) × ℚ) := [h₀, h₁, h₂]
    (∀ s : SignType × SignType × SignType,
      s ∈ [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
           (-1, 1, 1), (-1, 1, -1), (-1, -1, -1)] →
        ∃ y ∈ sampleArrangement 2 L,
          signOf h₀ y = s.1 ∧ signOf h₁ y = s.2.1 ∧ signOf h₂ y = s.2.2) ∧
    (¬ ∃ y : Fin 2 → ℚ, signOf h₀ y = -1 ∧ signOf h₁ y = -1 ∧ signOf h₂ y = 1) ∧
    7 ≤ (sampleArrangement 2 L).length ∧
    (sampleArrangement 2 L).length ≤ arrSampleCoeff 2 * (L.length + 1) ^ arrSampleExp 2 ∧
    sampleArrangementOps 2 L ≤ arrOpsCoeff 2 * (L.length + 1) ^ arrOpsExp 2 := by
  intro h₀ h₁ h₂ L
  have hr1 : ∃ y ∈ sampleArrangement 2 L,
      signOf h₀ y = 1 ∧ signOf h₁ y = 1 ∧ signOf h₂ y = 1 :=
    sample_region_of_witness ![2, 2] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk]; norm_num)
  have hr2 : ∃ y ∈ sampleArrangement 2 L,
      signOf h₀ y = 1 ∧ signOf h₁ y = 1 ∧ signOf h₂ y = -1 :=
    sample_region_of_witness ![5 / 4, 5 / 4] rfl
      (by simp [signOf_mk]; norm_num)
      (by simp [signOf_mk]; norm_num)
      (by simp [signOf_mk]; norm_num)
  have hr3 : ∃ y ∈ sampleArrangement 2 L,
      signOf h₀ y = 1 ∧ signOf h₁ y = -1 ∧ signOf h₂ y = 1 :=
    sample_region_of_witness ![4, 0] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk]; norm_num)
  have hr4 : ∃ y ∈ sampleArrangement 2 L,
      signOf h₀ y = 1 ∧ signOf h₁ y = -1 ∧ signOf h₂ y = -1 :=
    sample_region_of_witness ![2, 0] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk]; norm_num)
  have hr5 : ∃ y ∈ sampleArrangement 2 L,
      signOf h₀ y = -1 ∧ signOf h₁ y = 1 ∧ signOf h₂ y = 1 :=
    sample_region_of_witness ![0, 4] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk]; norm_num)
  have hr6 : ∃ y ∈ sampleArrangement 2 L,
      signOf h₀ y = -1 ∧ signOf h₁ y = 1 ∧ signOf h₂ y = -1 :=
    sample_region_of_witness ![0, 2] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk]; norm_num)
  have hr7 : ∃ y ∈ sampleArrangement 2 L,
      signOf h₀ y = -1 ∧ signOf h₁ y = -1 ∧ signOf h₂ y = -1 :=
    sample_region_of_witness ![0, 0] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk])
  refine ⟨fun s hs ↦ ?_, ?_, ?_, length_sampleArrangement_le 2 L, sampleArrangementOps_le 2 L⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
    · exact hr5
    · exact hr6
    · exact hr7
  · rintro ⟨y, hs0, hs1, hs2⟩
    simp only [signOf_mk, dotProduct_fin2, one_mul, zero_mul, add_zero, zero_add, h₀, h₁, h₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs0 hs1 hs2
    have hy0 : y 0 - 1 < 0 := sign_eq_neg_one_iff.mp hs0
    have hy1 : y 1 - 1 < 0 := sign_eq_neg_one_iff.mp hs1
    have hy2 : 0 < y 0 + y 1 - 3 := sign_eq_one_iff.mp hs2
    linarith
  · obtain ⟨y₁, hm₁, hy₁⟩ := hr1
    obtain ⟨y₂, hm₂, hy₂⟩ := hr2
    obtain ⟨y₃, hm₃, hy₃⟩ := hr3
    obtain ⟨y₄, hm₄, hy₄⟩ := hr4
    obtain ⟨y₅, hm₅, hy₅⟩ := hr5
    obtain ⟨y₆, hm₆, hy₆⟩ := hr6
    obtain ⟨y₇, hm₇, hy₇⟩ := hr7
    let f : Fin 7 → Fin 2 → ℚ := ![y₁, y₂, y₃, y₄, y₅, y₆, y₇]
    let sig : (Fin 2 → ℚ) → SignType × SignType × SignType := fun y ↦
      (signOf h₀ y, signOf h₁ y, signOf h₂ y)
    have hsig_inj : Function.Injective (sig ∘ f) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, sig]
    have hf_inj : Function.Injective f := fun i j hij ↦
      hsig_inj (congrArg sig hij)
    have hcard : Fintype.card (Fin 7) ≤ (sampleArrangement 2 L).toFinset.card := by
      refine Finset.card_le_card_of_injOn f (fun i _ ↦ ?_) (fun i _ j _ hij ↦ hf_inj hij)
      fin_cases i <;> simp [f, hm₁, hm₂, hm₃, hm₄, hm₅, hm₆, hm₇]
    simp only [Fintype.card_fin] at hcard
    exact hcard.trans (List.toFinset_card_le _)

/-- Concrete `ℚ` witness: in the same 2D triangle arrangement, `sampleArrangement 2 L` also hits
lower-dimensional faces (a 0D vertex and a 1D edge). -/
theorem sampleArrangement_triangle_faces_rat_witness :
    let h₀ : (Fin 2 → ℚ) × ℚ := (![1, 0], 1)
    let h₁ : (Fin 2 → ℚ) × ℚ := (![0, 1], 1)
    let h₂ : (Fin 2 → ℚ) × ℚ := (![1, 1], 3)
    let L : List ((Fin 2 → ℚ) × ℚ) := [h₀, h₁, h₂]
    (∃ y ∈ sampleArrangement 2 L, signOf h₀ y = 0 ∧ signOf h₁ y = 0 ∧ signOf h₂ y = -1) ∧
    (∃ y ∈ sampleArrangement 2 L, signOf h₀ y = 1 ∧ signOf h₁ y = 0 ∧ signOf h₂ y = 0) := by
  intro h₀ h₁ h₂ L
  refine ⟨sample_region_of_witness ![1, 1] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk]; norm_num),
    sample_region_of_witness ![2, 1] rfl
      (by simp [signOf_mk])
      (by simp [signOf_mk])
      (by simp [signOf_mk]; norm_num)⟩

/-- Concrete `ℚ` 1D witness: for the single hyperplane `x₀ = 2` in `Fin 1 → ℚ`,
`sampleArrangement 1 [(![1], 2)]` realizes all three sign values `-1`, `0`, and `1` within the
polynomial size and operation bounds. -/
theorem sampleArrangement_one_dim_rat_witness :
    let h : (Fin 1 → ℚ) × ℚ := (![1], 2)
    let L : List ((Fin 1 → ℚ) × ℚ) := [h]
    (∀ s : SignType, ∃ y ∈ sampleArrangement 1 L, signOf h y = s) ∧
    (sampleArrangement 1 L).length ≤ arrSampleCoeff 1 * (L.length + 1) ^ arrSampleExp 1 ∧
    sampleArrangementOps 1 L ≤ arrOpsCoeff 1 * (L.length + 1) ^ arrOpsExp 1 := by
  intro h L
  refine ⟨fun s ↦ ?_, length_sampleArrangement_le 1 L, sampleArrangementOps_le 1 L⟩
  cases s with
  | zero =>
    obtain ⟨y, hy, hys⟩ := exists_mem_sampleArrangement_of_point L ![2]
    refine ⟨y, hy, ?_⟩
    rw [hys h (by simp [L])]
    simp [h, signOf_mk, dotProduct]
  | pos =>
    obtain ⟨y, hy, hys⟩ := exists_mem_sampleArrangement_of_point L ![3]
    refine ⟨y, hy, ?_⟩
    rw [hys h (by simp [L])]
    simp [h, signOf_mk, dotProduct]
    norm_num
  | neg =>
    obtain ⟨y, hy, hys⟩ := exists_mem_sampleArrangement_of_point L ![1]
    refine ⟨y, hy, ?_⟩
    rw [hys h (by simp [L])]
    simp [h, signOf_mk, dotProduct]

end Witnesses

end HyperplaneArrangement
