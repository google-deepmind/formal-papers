module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Shapley–Folkman Sumset Convexity and Iterated Minkowski Sumsets

This module develops two foundational convexity results for Minkowski sumsets in vector spaces over
arbitrary linearly ordered fields `𝕜`:

1. **Iterated Minkowski sumsets (`Set.sumsetNsmul`)**: recursive `h`-fold pointwise addition
   `sumsetNsmul h S` (distinct from Mathlib's dilation `h • S = {h • x | x ∈ S}`), together with
   additivity `sumsetNsmul (h₁ + h₂) S = sumsetNsmul h₁ S + sumsetNsmul h₂ S`, monotonicity,
   indexed-sum characterization, commutation with convex hulls
   `sumsetNsmul h (convexHull 𝕜 S) = convexHull 𝕜 (sumsetNsmul h S)` for all `h : ℕ`, and
   identification `sumsetNsmul h K = (h : 𝕜) • K` for convex sets `K` whenever `1 ≤ h` or
   `K.Nonempty`.
2. **Finite-dimensional Shapley–Folkman theorem (`Convex.shapley_folkman`)**: over any linearly
   ordered field `𝕜` and finite-dimensional `𝕜`-vector space `E`, if
   `x ∈ ∑ i ∈ s, convexHull 𝕜 (A i)`, then there exist points `y i ∈ convexHull 𝕜 (A i)` summing
   to `x` such that `y i ∈ A i` for all but at most `Module.finrank 𝕜 E` indices `i ∈ s`.
3. **Sharp `(k - 1)`-fold and Nathanson `k`-fold sumset convexity identities**: over any linearly
   ordered field `𝕜` and `𝕜`-vector space `E`, for any finite subset `A ⊆ E` with `k = #A`:
   - whenever `A.Nonempty` and `k - 1 ≤ h`,
     `sumsetNsmul h (convexHull 𝕜 A) =`
     `sumsetNsmul (k - 1) (convexHull 𝕜 A) + sumsetNsmul (h - (k - 1)) A`
     (sharp `(k - 1)`-fold identity);
   - whenever `k ≤ h`,
     `sumsetNsmul h (convexHull 𝕜 A) = sumsetNsmul k (convexHull 𝕜 A) + sumsetNsmul (h - k) A`
     (Nathanson).
   Explicit witnesses on `{0, 1} ⊆ ℝ` show strict separation between `sumsetNsmul 2 A` and
   `sumsetNsmul 2 (convexHull ℝ A)` and sharpness of the `k - 1` convex summands.

## Main declarations

* `Set.sumsetNsmul`, `Set.sumsetNsmul_zero`, `Set.sumsetNsmul_succ`, `Set.sumsetNsmul_one`,
  `Set.sumsetNsmul_add`, `Set.sumsetNsmul_mono`, `Set.mem_sumsetNsmul_iff_exists_fin_sum`,
  `Set.sumsetNsmul_convexHull`, `Convex.sumsetNsmul_eq_smul`: iterated Minkowski sumsets,
  commutation with convex hulls, and convex dilation.
* `Convex.shapley_folkman`: general finite-dimensional Shapley–Folkman theorem over any linearly
  ordered field.
* `Finset.sumsetNsmul_convexHull_eq_add_pred`, `Finset.sumsetNsmul_convexHull_eq_add`: sharp
  `(k - 1)`-fold and Nathanson `k`-fold sumset convexity identities over any linearly ordered field.
* `Set.exists_mem_sumsetNsmul_convexHull_notMem_sumsetNsmul_real`: concrete `{0, 1} ⊆ ℝ` witness
  separating `sumsetNsmul 2 {0, 1}` from `sumsetNsmul 2 (convexHull ℝ {0, 1})`.

## Source correspondence

* `thm:add_shapley_folkman`: `Convex.shapley_folkman`
* `thm:add_nathanson_sumset_conv`: `Set.sumsetNsmul`, `Set.sumsetNsmul_zero`,
  `Set.sumsetNsmul_succ`, `Set.sumsetNsmul_one`, `Set.sumsetNsmul_add`, `Set.sumsetNsmul_mono`,
  `Set.mem_sumsetNsmul_iff_exists_fin_sum`, `Set.sumsetNsmul_convexHull`,
  `Convex.sumsetNsmul_eq_smul`, `Finset.sumsetNsmul_convexHull_eq_add_pred`,
  `Finset.sumsetNsmul_convexHull_eq_add`,
  `Set.exists_mem_sumsetNsmul_convexHull_notMem_sumsetNsmul_real`
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Set

section IteratedSumset

variable {E : Type*} [AddCommMonoid E]

/-- The `h`-fold Minkowski sumset `S + S + ... + S` (`h` summands), with `sumsetNsmul 0 S = {0}`.
Unlike Mathlib's `h • S = {h • x | x ∈ S}`, distinct summands may be chosen independently from
`S`. -/
def sumsetNsmul : ℕ → Set E → Set E
  | 0, _ => {0}
  | h + 1, S => sumsetNsmul h S + S

/-- The `0`-fold Minkowski sumset is `{0}`. -/
@[simp, grind =]
theorem sumsetNsmul_zero (S : Set E) : sumsetNsmul 0 S = {0} := rfl

/-- Recursive unfolding of the `(h + 1)`-fold Minkowski sumset. -/
@[simp, grind =]
theorem sumsetNsmul_succ (h : ℕ) (S : Set E) :
    sumsetNsmul (h + 1) S = sumsetNsmul h S + S := rfl

/-- The `1`-fold Minkowski sumset equals `S`. -/
@[grind =]
theorem sumsetNsmul_one (S : Set E) : sumsetNsmul 1 S = S := by
  simp [sumsetNsmul]

/-- Additivity of iterated Minkowski sumsets:
`sumsetNsmul (h₁ + h₂) S = sumsetNsmul h₁ S + sumsetNsmul h₂ S`. -/
theorem sumsetNsmul_add (h₁ h₂ : ℕ) (S : Set E) :
    sumsetNsmul (h₁ + h₂) S = sumsetNsmul h₁ S + sumsetNsmul h₂ S := by
  induction h₂ with
  | zero => simp [sumsetNsmul]
  | succ k ih =>
    rw [← Nat.add_assoc, sumsetNsmul_succ, ih, sumsetNsmul_succ, add_assoc]

/-- Monotonicity of iterated Minkowski sumsets in the base set `S`. -/
theorem sumsetNsmul_mono (h : ℕ) {S T : Set E} (hST : S ⊆ T) :
    sumsetNsmul h S ⊆ sumsetNsmul h T := by
  induction h with
  | zero => exact Subset.rfl
  | succ k ih => exact Set.add_subset_add ih hST

/-- Every `h`-fold scalar multiple `h • a` of an element `a ∈ S` lies in `sumsetNsmul h S`. -/
theorem nsmul_mem_sumsetNsmul {S : Set E} {a : E} (ha : a ∈ S) (h : ℕ) :
    h • a ∈ sumsetNsmul h S := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, sumsetNsmul_succ]
    exact Set.add_mem_add ih ha

/-- A weighted natural-number sum `∑ a ∈ A, m a • a` with `A ⊆ S` lies in
`sumsetNsmul (∑ a ∈ A, m a) S`. -/
theorem sum_nsmul_mem_sumsetNsmul {S : Set E} {A : Finset E} (hAS : (A : Set E) ⊆ S)
    (m : E → ℕ) :
    ∑ a ∈ A, m a • a ∈ sumsetNsmul (∑ a ∈ A, m a) S := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sumsetNsmul_add, add_comm (m a • a)]
    have hBS : (B : Set E) ⊆ S := Subset.trans (by simp) hAS
    have haS : a ∈ S := hAS (by simp)
    rw [add_comm]
    exact Set.add_mem_add (ih hBS) (nsmul_mem_sumsetNsmul haS (m a))

/-- Elementwise characterization of `Set.sumsetNsmul h S` as sums of `h`-tuples in `S`. -/
theorem mem_sumsetNsmul_iff_exists_fin_sum {h : ℕ} {S : Set E} {x : E} :
    x ∈ sumsetNsmul h S ↔ ∃ f : Fin h → E, (∀ i, f i ∈ S) ∧ ∑ i, f i = x := by
  induction h generalizing x with
  | zero =>
    simp only [sumsetNsmul_zero, mem_singleton_iff, Fin.sum_univ_zero]
    exact ⟨fun hx ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hx.symm⟩, fun ⟨_, _, h0⟩ ↦ h0.symm⟩
  | succ k ih =>
    rw [sumsetNsmul_succ, Set.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨f, hfS, hfy⟩ := ih.mp hy
      refine ⟨Fin.snoc f z, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa using hz
        · intro j; simpa using hfS j
      · rw [Fin.sum_univ_castSucc]
        simp [hfy]
    · rintro ⟨f, hfS, rfl⟩
      refine ⟨∑ j : Fin k, f j.castSucc, ih.mpr ⟨fun j ↦ f j.castSucc, fun j ↦ hfS _, rfl⟩,
        f (Fin.last k), hfS _, ?_⟩
      rw [Fin.sum_univ_castSucc]

end IteratedSumset

/-- Iterated Minkowski sumsets commute with taking the convex hull:
`Set.sumsetNsmul h (convexHull 𝕜 S) = convexHull 𝕜 (Set.sumsetNsmul h S)` for every `h : ℕ`. -/
theorem sumsetNsmul_convexHull {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (h : ℕ) (S : Set E) :
    sumsetNsmul h (convexHull 𝕜 S) = convexHull 𝕜 (sumsetNsmul h S) := by
  induction h with
  | zero => simp [convexHull_singleton]
  | succ k ih => rw [sumsetNsmul_succ, ih, ← convexHull_add, sumsetNsmul_succ]

end Set

namespace Convex

section ConvexIteratedSumset

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- For a convex set `K` and any `h : ℕ` with `1 ≤ h` or `K.Nonempty`, the `h`-fold Minkowski
sumset `Set.sumsetNsmul h K` coincides with the dilation `(h : 𝕜) • K`. -/
theorem sumsetNsmul_eq_smul {K : Set E} (hK : Convex 𝕜 K) {h : ℕ} (hh : 1 ≤ h ∨ K.Nonempty) :
    Set.sumsetNsmul h K = (h : 𝕜) • K := by
  induction h with
  | zero =>
    rcases hh with h1 | hne
    · omega
    · rw [Set.sumsetNsmul_zero, Nat.cast_zero, Set.zero_smul_set hne]
      rfl
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ m =>
      rw [Set.sumsetNsmul_succ, ih (Or.inl (by omega))]
      have h1 : (0 : 𝕜) ≤ ((m + 1 : ℕ) : 𝕜) := Nat.cast_nonneg _
      have h2 : (0 : 𝕜) ≤ (1 : 𝕜) := zero_le_one
      have hadd := hK.add_smul h1 h2
      simpa [Nat.cast_add, Nat.cast_one] using hadd.symm

end ConvexIteratedSumset

section ShapleyFolkman

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- Every element of `convexHull 𝕜 S` is a convex combination supported on a finite subset of `S`
with strictly positive weights. -/
private theorem exists_pos_convex_comb_of_mem_convexHull {S : Set E} {x : E}
    (hx : x ∈ convexHull 𝕜 S) :
    ∃ (T : Finset E) (w : E → 𝕜),
      (T : Set E) ⊆ S ∧ (∀ a ∈ T, 0 < w a) ∧ ∑ a ∈ T, w a = 1 ∧ ∑ a ∈ T, w a • a = x := by
  classical
  rw [_root_.convexHull_eq] at hx
  obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hx
  let f : E → 𝕜 := fun a ↦ ∑ i ∈ t.filter (fun i ↦ z i = a), w i
  let T₀ : Finset E := t.image z
  have hf_nonneg : ∀ a, 0 ≤ f a := fun a ↦
    Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
  have hf_sum : ∑ a ∈ T₀, f a = 1 := by
    calc
      ∑ a ∈ T₀, f a = ∑ i ∈ t, w i :=
        Finset.sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem z hi) w
      _ = 1 := hw1
  have hf_vec : ∑ a ∈ T₀, f a • a = t.centerMass w z := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    calc
      ∑ a ∈ T₀, f a • a = ∑ a ∈ T₀, ∑ i ∈ t.filter (fun i ↦ z i = a), w i • a := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_smul]
      _ = ∑ a ∈ T₀, ∑ i ∈ t.filter (fun i ↦ z i = a), w i • z i := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ t, w i • z i :=
        Finset.sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem z hi) (fun i ↦ w i • z i)
  let T : Finset E := T₀.filter fun a ↦ 0 < f a
  refine ⟨T, f, ?_, fun a ha ↦ (mem_filter.mp ha).2, ?_, ?_⟩
  · intro a ha
    have haT₀ : a ∈ T₀ := (mem_filter.mp ha).1
    rcases mem_image.mp haT₀ with ⟨i, hi, rfl⟩
    exact hzS i hi
  · rw [← hf_sum]
    refine Finset.sum_subset (filter_subset _ _) fun a ha haT ↦ ?_
    have hle : f a ≤ 0 := not_lt.mp fun hpos ↦ haT (mem_filter.mpr ⟨ha, hpos⟩)
    exact le_antisymm hle (hf_nonneg a)
  · rw [← hf_vec]
    refine Finset.sum_subset (filter_subset _ _) fun a ha haT ↦ ?_
    have hle : f a ≤ 0 := not_lt.mp fun hpos ↦ haT (mem_filter.mpr ⟨ha, hpos⟩)
    rw [le_antisymm hle (hf_nonneg a), zero_smul]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Pairwise weight perturbation identity for Shapley–Folkman: perturbing weights on distinct
pairs `(a i, b i)` inside `T i` (`i ∈ B ⊆ s`) along a linear dependence `∑ i : B, c i • (b i - a i)
= 0` preserves each summand's weight sum and the total vector sum. -/
private theorem shapley_folkman_delta_sums {ι : Type*} [DecidableEq E] [DecidableEq ι]
    {s B : Finset ι} (hBs : B ⊆ s) {T : ι → Finset E} {a b : B → E}
    (ha : ∀ j, a j ∈ T j.val) (hb : ∀ j, b j ∈ T j.val) (hab : ∀ j, a j ≠ b j)
    {c : B → 𝕜} (hc_sum : ∑ j : B, c j • (b j - a j) = 0) (t : 𝕜) :
    let δ : ι → E → 𝕜 := fun i u ↦
      if hi : i ∈ B then
        if u = b ⟨i, hi⟩ then -(t * c ⟨i, hi⟩)
        else if u = a ⟨i, hi⟩ then t * c ⟨i, hi⟩
        else 0
      else 0
    (∀ i ∈ s, ∑ u ∈ T i, δ i u = 0) ∧ (∑ i ∈ s, ∑ u ∈ T i, δ i u • u = 0) := by
  intro δ
  have hδ_a : ∀ (i : ι) (hiB : i ∈ B), δ i (a ⟨i, hiB⟩) = t * c ⟨i, hiB⟩ := fun i hiB ↦ by
    simp only [δ, hiB, hab ⟨i, hiB⟩, ↓reduceDIte, ↓reduceIte]
  have hδ_b : ∀ (i : ι) (hiB : i ∈ B), δ i (b ⟨i, hiB⟩) = -(t * c ⟨i, hiB⟩) := fun i hiB ↦ by
    simp only [δ, hiB, ↓reduceDIte, ↓reduceIte]
  have hpair_sub : ∀ (i : ι) (hiB : i ∈ B), ({a ⟨i, hiB⟩, b ⟨i, hiB⟩} : Finset E) ⊆ T i := by
    intro i hiB u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ha ⟨i, hiB⟩
    · exact hb ⟨i, hiB⟩
  have hδ_sum : ∀ i ∈ s, ∑ u ∈ T i, δ i u = 0 := by
    intro i _
    by_cases hiB : i ∈ B
    · have hsum_pair : ∑ u ∈ T i, δ i u = ∑ u ∈ ({a ⟨i, hiB⟩, b ⟨i, hiB⟩} : Finset E), δ i u := by
        symm
        refine Finset.sum_subset (hpair_sub i hiB) fun u _ hu ↦ ?_
        simp only [mem_insert, mem_singleton, not_or] at hu
        simp only [δ, hiB, ↓reduceDIte, hu.1, hu.2, ↓reduceIte]
      rw [hsum_pair, Finset.sum_pair (hab ⟨i, hiB⟩), hδ_a i hiB, hδ_b i hiB, add_neg_cancel]
    · simp [δ, hiB]
  have hδ_vec : ∀ i ∈ s, ∑ u ∈ T i, δ i u • u =
      if hi : i ∈ B then -(t * c ⟨i, hi⟩) • (b ⟨i, hi⟩ - a ⟨i, hi⟩) else 0 := by
    intro i _
    by_cases hiB : i ∈ B
    · have hsum_pair :
          ∑ u ∈ T i, δ i u • u = ∑ u ∈ ({a ⟨i, hiB⟩, b ⟨i, hiB⟩} : Finset E), δ i u • u := by
        symm
        refine Finset.sum_subset (hpair_sub i hiB) fun u _ hu ↦ ?_
        simp only [mem_insert, mem_singleton, not_or] at hu
        simp only [δ, hiB, ↓reduceDIte, hu.1, hu.2, ↓reduceIte, zero_smul]
      rw [hsum_pair, Finset.sum_pair (hab ⟨i, hiB⟩), hδ_a i hiB, hδ_b i hiB]
      simp only [hiB, ↓reduceDIte]
      rw [smul_sub, neg_smul, neg_smul]
      abel
    · simp [δ, hiB]
  refine ⟨hδ_sum, ?_⟩
  calc
    ∑ i ∈ s, ∑ u ∈ T i, δ i u • u
      = ∑ i ∈ s, if hi : i ∈ B then -(t * c ⟨i, hi⟩) • (b ⟨i, hi⟩ - a ⟨i, hi⟩) else 0 :=
        sum_congr rfl fun i hi ↦ hδ_vec i hi
    _ = ∑ j : B, -(t * c j) • (b j - a j) := by
        rw [← Finset.sum_filter_of_ne (p := fun i ↦ i ∈ B)]
        · rw [show s.filter (fun i ↦ i ∈ B) = B by ext i; exact ⟨fun h ↦ (mem_filter.mp h).2,
            fun h ↦ mem_filter.mpr ⟨hBs h, h⟩⟩]
          rw [← Finset.sum_coe_sort B]
          refine sum_congr rfl fun j _ ↦ ?_
          simp [j.property]
        · intro i _ hne
          by_contra hiB
          exact hne (by simp [hiB])
    _ = (-t) • ∑ j : B, c j • (b j - a j) := by
        rw [Finset.smul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [neg_smul, neg_smul, mul_smul]
    _ = 0 := by rw [hc_sum, smul_zero]

/-- Support-reduction step for Shapley–Folkman: if more than `Module.finrank 𝕜 E` summands in a
positive convex representation have support size at least `2`, then a strictly smaller total support
realizes the same vector sum. -/
private theorem shapley_folkman_reduce_support [Module.Finite 𝕜 E] {ι : Type*}
    {s : Finset ι} {T : ι → Finset E} {w : ι → E → 𝕜}
    (hw_pos : ∀ i ∈ s, ∀ a ∈ T i, 0 < w i a)
    (hw_sum : ∀ i ∈ s, ∑ a ∈ T i, w i a = 1)
    (hB_gt : Module.finrank 𝕜 E < #(s.filter fun i ↦ 2 ≤ #(T i))) :
    ∃ (T' : ι → Finset E) (w' : ι → E → 𝕜),
      (∀ i, T' i ⊆ T i) ∧
      ∑ i ∈ s, #(T' i) < ∑ i ∈ s, #(T i) ∧
      (∀ i ∈ s, ∀ u ∈ T' i, 0 < w' i u) ∧
      (∀ i ∈ s, ∑ u ∈ T' i, w' i u = 1) ∧
      ∑ i ∈ s, ∑ u ∈ T' i, w' i u • u = ∑ i ∈ s, ∑ u ∈ T i, w i u • u := by
  classical
  let B : Finset ι := s.filter fun i ↦ 2 ≤ #(T i)
  have hpair : ∀ i : B, ∃ p : E × E, p.1 ∈ T i.val ∧ p.2 ∈ T i.val ∧ p.1 ≠ p.2 := by
    intro i
    have h2 : 1 < #(T i.val) := by have := (mem_filter.mp i.property).2; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    exact ⟨⟨a, b⟩, ha, hb, hab⟩
  choose p hp using hpair
  let a : B → E := fun i ↦ (p i).1
  let b : B → E := fun i ↦ (p i).2
  have hnot_indep : ¬ LinearIndependent 𝕜 (fun i : B ↦ b i - a i) := by
    intro hind
    have hle : Fintype.card B ≤ Module.finrank 𝕜 E := hind.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    exact not_le_of_gt hB_gt hle
  rw [Fintype.not_linearIndependent_iff] at hnot_indep
  obtain ⟨c, hc_sum, i_nz, hi_nz⟩ := hnot_indep
  let nzB : Finset B := Finset.univ.filter fun i ↦ c i ≠ 0
  have hnz_ne : nzB.Nonempty := ⟨i_nz, mem_filter.mpr ⟨mem_univ _, hi_nz⟩⟩
  let ratio : B → 𝕜 := fun i ↦
    if 0 < c i then w i.val (b i) / c i else w i.val (a i) / (-c i)
  have hratio_pos : ∀ i ∈ nzB, 0 < ratio i := by
    intro i hi
    have hci : c i ≠ 0 := (mem_filter.mp hi).2
    have his : i.val ∈ s := (mem_filter.mp i.property).1
    by_cases hpos : 0 < c i
    · simp only [ratio, hpos, ↓reduceIte]
      exact div_pos (hw_pos i.val his (b i) (hp i).2.1) hpos
    · simp only [ratio, hpos, ↓reduceIte]
      exact div_pos (hw_pos i.val his (a i) (hp i).1)
        (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hci))
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image nzB ratio hnz_ne
  let t : 𝕜 := ratio i₀
  have ht_pos : 0 < t := hratio_pos i₀ hi₀_mem
  let δ : ι → E → 𝕜 := fun i u ↦
    if hi : i ∈ B then
      if u = b ⟨i, hi⟩ then -(t * c ⟨i, hi⟩)
      else if u = a ⟨i, hi⟩ then t * c ⟨i, hi⟩
      else 0
    else 0
  let w' : ι → E → 𝕜 := fun i u ↦ w i u + δ i u
  have hw'_nonneg : ∀ i ∈ s, ∀ u ∈ T i, 0 ≤ w' i u := by
    intro i hi u hu
    by_cases hiB : i ∈ B
    · let j : B := ⟨i, hiB⟩
      by_cases hcj : c j = 0
      · simp [w', δ, j, hiB, hcj, (hw_pos i hi u hu).le]
      · have ht_le : t ≤ ratio j := hi₀_min j (mem_filter.mpr ⟨mem_univ _, hcj⟩)
        by_cases hub : u = b j
        · subst hub
          simp only [w', δ, j, hiB, ↓reduceDIte, ↓reduceIte]
          by_cases hpos : 0 < c j
          · simp only [ratio, hpos, ↓reduceIte] at ht_le
            linarith [(le_div_iff₀ hpos).mp ht_le]
          · have : t * c j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hpos)
            linarith [hw_pos i hi (b j) (hp j).2.1]
        · by_cases hua : u = a j
          · subst hua
            have hne_ab : a ⟨i, hiB⟩ ≠ b ⟨i, hiB⟩ := (hp j).2.2
            simp only [w', δ, j, hiB, hne_ab, ↓reduceDIte, ↓reduceIte]
            by_cases hpos : 0 < c j
            · linarith [mul_nonneg ht_pos.le hpos.le, hw_pos i hi (a j) (hp j).1]
            · simp only [ratio, hpos, ↓reduceIte] at ht_le
              have hneg : 0 < -c j := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hcj)
              linarith [(le_div_iff₀ hneg).mp ht_le]
          · simp only [w', δ, j, hiB, ↓reduceDIte, hub, hua, ↓reduceIte, add_zero]
            exact (hw_pos i hi u hu).le
    · simp [w', δ, hiB, (hw_pos i hi u hu).le]
  obtain ⟨hδ_sum, htot_δ_vec⟩ :=
    shapley_folkman_delta_sums (filter_subset _ s) (fun j ↦ (hp j).1) (fun j ↦ (hp j).2.1)
      (fun j ↦ (hp j).2.2) hc_sum t
  let T' : ι → Finset E := fun i ↦ (T i).filter fun u ↦ 0 < w' i u
  have hT'_sub_T : ∀ i, T' i ⊆ T i := fun i ↦ filter_subset _ _
  have hT'_strict : #(T' i₀.val) < #(T i₀.val) := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT'_sub_T i₀.val, fun heq ↦ ?_⟩)
    have hci₀ : c i₀ ≠ 0 := (mem_filter.mp hi₀_mem).2
    by_cases hpos : 0 < c i₀
    · have hmem : b i₀ ∈ T' i₀.val := heq.symm ▸ (hp i₀).2.1
      have hgt : 0 < w' i₀.val (b i₀) := (mem_filter.mp hmem).2
      have hzero : w' i₀.val (b i₀) = 0 := by
        simp only [w', δ, i₀.property, ↓reduceDIte, ↓reduceIte, t, ratio, hpos]
        rw [div_mul_cancel₀ _ hci₀, add_neg_cancel]
      linarith
    · have hmem : a i₀ ∈ T' i₀.val := heq.symm ▸ (hp i₀).1
      have hgt : 0 < w' i₀.val (a i₀) := (mem_filter.mp hmem).2
      have hzero : w' i₀.val (a i₀) = 0 := by
        have hneg_ne : -c i₀ ≠ 0 := neg_ne_zero.mpr hci₀
        have hne_i₀ : a i₀ ≠ b i₀ := (hp i₀).2.2
        simp only [w', δ, i₀.property, Subtype.coe_eta, hne_i₀, ↓reduceDIte, ↓reduceIte, t, ratio,
          hpos]
        have hmul : w i₀.val (a i₀) / (-c i₀) * c i₀ = -w i₀.val (a i₀) := by field_simp [hneg_ne]
        linarith
      linarith
  refine ⟨T', w', hT'_sub_T,
    Finset.sum_lt_sum (fun i _ ↦ card_le_card (hT'_sub_T i))
      ⟨i₀.val, (mem_filter.mp i₀.property).1, hT'_strict⟩,
    fun i _ u hu ↦ (mem_filter.mp hu).2, ?_, ?_⟩
  · intro i hi
    have hsub_eq : ∑ u ∈ T' i, w' i u = ∑ u ∈ T i, w' i u :=
      Finset.sum_subset (hT'_sub_T i) fun u hu hu' ↦
        le_antisymm (not_lt.mp fun hpos ↦ hu' (mem_filter.mpr ⟨hu, hpos⟩)) (hw'_nonneg i hi u hu)
    rw [hsub_eq, Finset.sum_add_distrib, hw_sum i hi, hδ_sum i hi, add_zero]
  · calc
      ∑ i ∈ s, ∑ u ∈ T' i, w' i u • u = ∑ i ∈ s, ∑ u ∈ T i, w' i u • u :=
        sum_congr rfl fun i hi ↦ Finset.sum_subset (hT'_sub_T i) fun u hu hu' ↦ by
          rw [le_antisymm (not_lt.mp fun hpos ↦ hu' (mem_filter.mpr ⟨hu, hpos⟩))
            (hw'_nonneg i hi u hu), zero_smul]
      _ = (∑ i ∈ s, ∑ u ∈ T i, w i u • u) + ∑ i ∈ s, ∑ u ∈ T i, δ i u • u := by
        rw [← Finset.sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by simp_rw [w', add_smul, Finset.sum_add_distrib]
      _ = ∑ i ∈ s, ∑ u ∈ T i, w i u • u := by rw [htot_δ_vec, add_zero]

/-- **Shapley–Folkman theorem**: in a finite-dimensional vector space `E` over a linearly ordered
field `𝕜`, if `x = ∑ i ∈ s, y₀ i` with `y₀ i ∈ convexHull 𝕜 (A i)` for every `i ∈ s`, then there
exist points `y i ∈ convexHull 𝕜 (A i)` summing to `x` such that `y i ∉ A i` for at most
`Module.finrank 𝕜 E` indices `i ∈ s`. -/
theorem shapley_folkman [Module.Finite 𝕜 E] {ι : Type*} (s : Finset ι) (A : ι → Set E)
    {y₀ : ι → E} (hy₀ : ∀ i ∈ s, y₀ i ∈ convexHull 𝕜 (A i)) :
    ∃ y : ι → E,
      (∀ i ∈ s, y i ∈ convexHull 𝕜 (A i)) ∧
      ∑ i ∈ s, y i = ∑ i ∈ s, y₀ i ∧
      ∃ t ⊆ s, #t ≤ Module.finrank 𝕜 E ∧ ∀ i ∈ s, i ∉ t → y i ∈ A i := by
  classical
  let x : E := ∑ i ∈ s, y₀ i
  let P : ℕ → Prop := fun n ↦
    ∃ (T : ι → Finset E) (w : ι → E → 𝕜),
      ∑ i ∈ s, #(T i) = n ∧
      (∀ i ∈ s, (T i : Set E) ⊆ A i) ∧
      (∀ i ∈ s, ∀ a ∈ T i, 0 < w i a) ∧
      (∀ i ∈ s, ∑ a ∈ T i, w i a = 1) ∧
      ∑ i ∈ s, ∑ a ∈ T i, w i a • a = x
  have hP : ∃ n, P n := by
    have hchoice : ∀ i : ι, ∃ p : Finset E × (E → 𝕜),
        i ∈ s → (p.1 : Set E) ⊆ A i ∧ (∀ a ∈ p.1, 0 < p.2 a) ∧
          ∑ a ∈ p.1, p.2 a = 1 ∧ ∑ a ∈ p.1, p.2 a • a = y₀ i := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨T, w, h1, h2, h3, h4⟩ := exists_pos_convex_comb_of_mem_convexHull (hy₀ i hi)
        exact ⟨⟨T, w⟩, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨⟨∅, 0⟩, fun h ↦ (hi h).elim⟩
    choose f hf using hchoice
    refine ⟨∑ i ∈ s, #(f i).1, fun i ↦ (f i).1, fun i ↦ (f i).2, rfl,
      fun i hi ↦ (hf i hi).1, fun i hi ↦ (hf i hi).2.1, fun i hi ↦ (hf i hi).2.2.1, ?_⟩
    exact sum_congr rfl fun i hi ↦ (hf i hi).2.2.2
  obtain ⟨T, w, hcard_min, hT_sub, hw_pos, hw_sum, hvec_sum⟩ := Nat.find_spec hP
  let y : ι → E := fun i ↦ ∑ a ∈ T i, w i a • a
  have hy_hull : ∀ i ∈ s, y i ∈ convexHull 𝕜 (A i) := by
    intro i hi
    have hcm : y i = (T i).centerMass (w i) id := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ (hw_sum i hi)]
      rfl
    rw [hcm]
    exact Finset.centerMass_mem_convexHull (T i) (fun a ha ↦ (hw_pos i hi a ha).le)
      (by rw [hw_sum i hi]; exact zero_lt_one) (fun a ha ↦ hT_sub i hi ha)
  let B : Finset ι := s.filter fun i ↦ 2 ≤ #(T i)
  have hmem_of_notMem_B : ∀ i ∈ s, i ∉ B → y i ∈ A i := by
    intro i his hiB
    have hne : (T i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := hw_sum i his
      rw [hempty, Finset.sum_empty] at h0
      exact zero_ne_one h0
    have hlt : #(T i) < 2 := by
      by_contra hge
      exact hiB (mem_filter.mpr ⟨his, not_lt.mp hge⟩)
    have hcard1 : #(T i) = 1 := by
      have h1 : 1 ≤ #(T i) := hne.card_pos
      omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
    have hwa : w i a = 1 := by
      have h1 := hw_sum i his
      rwa [ha_eq, Finset.sum_singleton] at h1
    have hyi : y i = a := by
      simp [y, ha_eq, hwa]
    have haA : a ∈ A i := hT_sub i his (by simp [ha_eq])
    exact hyi ▸ haA
  refine ⟨y, hy_hull, hvec_sum, B, filter_subset _ _, ?_, hmem_of_notMem_B⟩
  by_contra hB_gt
  push Not at hB_gt
  obtain ⟨T', w', hT'_sub, hsum_lt, hw'_pos, hw'_sum, hvec_eq⟩ :=
    shapley_folkman_reduce_support hw_pos hw_sum hB_gt
  have hP' : P (∑ i ∈ s, #(T' i)) :=
    ⟨T', w', rfl, fun i hi ↦ (coe_subset.mpr (hT'_sub i)).trans (hT_sub i hi),
      hw'_pos, hw'_sum, hvec_eq.trans hvec_sum⟩
  have hge : Nat.find hP ≤ ∑ i ∈ s, #(T' i) := Nat.find_min' hP hP'
  omega

end ShapleyFolkman

end Convex

namespace Finset

section NathansonSumsetConvexity

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- Bounded integer floor in any linearly ordered field `𝕜`: if `0 ≤ x ≤ h` for `h : ℕ`, then
there exists `n ≤ h` with `(n : 𝕜) ≤ x < (n : 𝕜) + 1`. -/
private theorem exists_nat_le_lt_add_one {h : ℕ} {x : 𝕜} (hx0 : 0 ≤ x) (hxh : x ≤ (h : 𝕜)) :
    ∃ n : ℕ, n ≤ h ∧ (n : 𝕜) ≤ x ∧ x < (n : 𝕜) + 1 := by
  classical
  let S : Finset ℕ := (Finset.range (h + 1)).filter fun m ↦ (m : 𝕜) ≤ x
  have h0 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos h), by simpa using hx0⟩
  let n : ℕ := S.max' ⟨0, h0⟩
  have hnS : n ∈ S := Finset.max'_mem S ⟨0, h0⟩
  have hn_le_h : n ≤ h := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hnS).1)
  have hn_le_x : (n : 𝕜) ≤ x := (mem_filter.mp hnS).2
  refine ⟨n, hn_le_h, hn_le_x, ?_⟩
  by_contra hnot
  push Not at hnot
  have hn1_le_h : n + 1 ≤ h := by
    have hcast : ((n + 1 : ℕ) : 𝕜) ≤ (h : 𝕜) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact hnot.trans hxh
    exact Nat.cast_le.mp hcast
  have hn1_mem : n + 1 ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hn1_le_h), by simpa [Nat.cast_add, Nat.cast_one] using hnot⟩
  have hmax : n + 1 ≤ n := Finset.le_max' S (n + 1) hn1_mem
  omega

/-- Greedy reduction of natural-number weights: if `t ≤ ∑ a ∈ A, n a`, then there exist weights
`m a ≤ n a` summing to `t`. -/
private theorem exists_le_sum_eq {α : Type*} (A : Finset α) (n : α → ℕ) {t : ℕ}
    (ht : t ≤ ∑ a ∈ A, n a) :
    ∃ m : α → ℕ, (∀ a ∈ A, m a ≤ n a) ∧ ∑ a ∈ A, m a = t := by
  classical
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at ht
    exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [ht]⟩
  | insert a B ha ih =>
    rw [Finset.sum_insert ha] at ht
    let t₁ : ℕ := min t (n a)
    have ht₂ : t - t₁ ≤ ∑ b ∈ B, n b := by omega
    obtain ⟨m, hm_le, hm_sum⟩ := ih ht₂
    refine ⟨Function.update m a t₁, ?_, ?_⟩
    · intro b hb
      simp only [mem_insert] at hb
      rcases hb with rfl | hbB
      · simp [t₁]
      · rw [Function.update_of_ne (by rintro rfl; exact ha hbB)]
        exact hm_le b hbB
    · rw [Finset.sum_insert ha, Function.update_self]
      have hB : ∑ b ∈ B, Function.update m a t₁ b = ∑ b ∈ B, m b :=
        sum_congr rfl fun b hb ↦ Function.update_of_ne (by rintro rfl; exact ha hb) _ _
      rw [hB, hm_sum]
      omega

/-- **Sharp `(k - 1)`-fold sumset convexity identity**: for any finite nonempty subset `A` of a
vector space `E` over a linearly ordered field `𝕜` with `k = #A` and any `h ≥ k - 1`,
`sumsetNsmul h (convexHull 𝕜 A)` equals
`sumsetNsmul (k - 1) (convexHull 𝕜 A) + sumsetNsmul (h - (k - 1)) A`. -/
theorem sumsetNsmul_convexHull_eq_add_pred {A : Finset E} (hA : A.Nonempty) {h : ℕ}
    (hh : #A - 1 ≤ h) :
    Set.sumsetNsmul h (convexHull 𝕜 (A : Set E)) =
      Set.sumsetNsmul (#A - 1) (convexHull 𝕜 (A : Set E)) +
        Set.sumsetNsmul (h - (#A - 1)) (A : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · have hk1 : #A - 1 = 0 := by omega
      rw [hk1]
      simpa [Set.sumsetNsmul_zero] using hx
    · rw [(convex_convexHull 𝕜 (A : Set E)).sumsetNsmul_eq_smul (Or.inl hh_pos)] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [Finset.convexHull_eq] at hy
      rcases hy with ⟨w, hw0, hw1, rfl⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      have hex_n : ∀ a : E, ∃ m : ℕ, a ∈ A → (m : 𝕜) ≤ (h : 𝕜) * w a ∧
          (h : 𝕜) * w a < (m : 𝕜) + 1 := by
        intro a
        by_cases ha : a ∈ A
        · have hwa_le : w a ≤ 1 := hw1 ▸ Finset.single_le_sum hw0 ha
          have hxh : (h : 𝕜) * w a ≤ (h : 𝕜) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hwa_le (Nat.cast_nonneg h)
          obtain ⟨m, _, hm1, hm2⟩ :=
            exists_nat_le_lt_add_one (mul_nonneg (Nat.cast_nonneg h) (hw0 a ha)) hxh
          exact ⟨m, fun _ ↦ ⟨hm1, hm2⟩⟩
        · exact ⟨0, fun h' ↦ (ha h').elim⟩
      choose n hn using hex_n
      have hn_le : ∀ a ∈ A, (n a : 𝕜) ≤ (h : 𝕜) * w a := fun a ha ↦ (hn a ha).1
      have hn_lt : ∀ a ∈ A, (h : 𝕜) * w a < (n a : 𝕜) + 1 := fun a ha ↦ (hn a ha).2
      have hsum_hw : ∑ a ∈ A, (h : 𝕜) * w a = (h : 𝕜) := by
        rw [← Finset.mul_sum, hw1, mul_one]
      have hsum_n_lt : (h : 𝕜) < (∑ a ∈ A, (n a : 𝕜)) + (#A : 𝕜) := by
        calc
          (h : 𝕜) = ∑ a ∈ A, (h : 𝕜) * w a := hsum_hw.symm
          _ < ∑ a ∈ A, ((n a : 𝕜) + 1) := Finset.sum_lt_sum_of_nonempty hA hn_lt
          _ = (∑ a ∈ A, (n a : 𝕜)) + (#A : 𝕜) := by rw [Finset.sum_add_distrib]; simp
      have hsum_n_ge : h - (#A - 1) ≤ ∑ a ∈ A, n a := by
        have hnat_lt : h < (∑ a ∈ A, n a) + #A := by exact_mod_cast hsum_n_lt
        have hk_pos : 1 ≤ #A := hA.card_pos
        omega
      obtain ⟨m, hm_le, hm_sum⟩ := exists_le_sum_eq A n hsum_n_ge
      let u : E → 𝕜 := fun a ↦ (h : 𝕜) * w a - (m a : 𝕜)
      have hu_nonneg : ∀ a ∈ A, 0 ≤ u a := by
        intro a ha
        have h1 : (m a : 𝕜) ≤ (n a : 𝕜) := Nat.cast_le.mpr (hm_le a ha)
        have h2 := hn_le a ha
        linarith
      have hu_sum : ∑ a ∈ A, u a = ((#A - 1 : ℕ) : 𝕜) := by
        calc
          ∑ a ∈ A, u a = (∑ a ∈ A, (h : 𝕜) * w a) - ∑ a ∈ A, (m a : 𝕜) := by
            simp [u, Finset.sum_sub_distrib]
          _ = (h : 𝕜) - ((∑ a ∈ A, m a : ℕ) : 𝕜) := by rw [hsum_hw, Nat.cast_sum]
          _ = (h : 𝕜) - ((h - (#A - 1) : ℕ) : 𝕜) := by rw [hm_sum]
          _ = ((#A - 1 : ℕ) : 𝕜) := by
            rw [Nat.cast_sub hh]
            ring
      let z₁ : E := ∑ a ∈ A, u a • a
      let z₂ : E := ∑ a ∈ A, m a • a
      have hsplit : z₁ + z₂ = (h : 𝕜) • ∑ a ∈ A, w a • a := by
        rw [Finset.smul_sum]
        calc
          z₁ + z₂ = ∑ a ∈ A, (u a • a + m a • a) := Finset.sum_add_distrib.symm
          _ = ∑ a ∈ A, ((h : 𝕜) • (w a • a)) := by
            refine sum_congr rfl fun a _ ↦ ?_
            rw [← Nat.cast_smul_eq_nsmul 𝕜 (m a) a, ← add_smul]
            simp [u, mul_smul]
      dsimp only [id]
      rw [← hsplit]
      refine Set.add_mem_add ?_ ?_
      · rcases Nat.eq_zero_or_pos (#A - 1) with hk0 | hk_pos
        · rw [hk0, Set.sumsetNsmul_zero, Set.mem_singleton_iff]
          have hu_zero : ∀ a ∈ A, u a = 0 := by
            rw [hk0, Nat.cast_zero] at hu_sum
            exact (Finset.sum_eq_zero_iff_of_nonneg hu_nonneg).mp hu_sum
          exact Finset.sum_eq_zero fun a ha ↦ by rw [hu_zero a ha, zero_smul]
        · rw [(convex_convexHull 𝕜 (A : Set E)).sumsetNsmul_eq_smul (Or.inl hk_pos)]
          let c : 𝕜 := ((#A - 1 : ℕ) : 𝕜)
          have hc_pos : 0 < c := Nat.cast_pos.mpr hk_pos
          have hdiv_sum : ∑ a ∈ A, u a / c = 1 := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, hu_sum, mul_inv_cancel₀ hc_pos.ne']
          refine ⟨∑ a ∈ A, (u a / c) • a, ?_, ?_⟩
          · rw [Finset.convexHull_eq]
            refine ⟨fun a ↦ u a / c, fun a ha ↦ div_nonneg (hu_nonneg a ha) hc_pos.le,
              hdiv_sum, ?_⟩
            rw [Finset.centerMass_eq_of_sum_1 _ _ hdiv_sum]
            rfl
          · dsimp only
            rw [Finset.smul_sum]
            refine sum_congr rfl fun a _ ↦ ?_
            rw [smul_smul, mul_div_cancel₀ _ hc_pos.ne']
      · rw [← hm_sum]
        exact Set.sum_nsmul_mem_sumsetNsmul Set.Subset.rfl m
  · have hsub := Set.add_subset_add (Set.Subset.refl (Set.sumsetNsmul (#A - 1)
        (convexHull 𝕜 (A : Set E))))
      (Set.sumsetNsmul_mono (h - (#A - 1)) (subset_convexHull 𝕜 (A : Set E)))
    rwa [← Set.sumsetNsmul_add, Nat.add_sub_of_le hh] at hsub

/-- **Nathanson's `k`-fold sumset convexity identity**: for any finite subset `A` of a vector space
`E` over a linearly ordered field `𝕜` with `k = #A` and any `h ≥ k`,
`sumsetNsmul h (convexHull 𝕜 A) = sumsetNsmul k (convexHull 𝕜 A) + sumsetNsmul (h - k) A`. -/
theorem sumsetNsmul_convexHull_eq_add {A : Finset E} {h : ℕ} (hh : #A ≤ h) :
    Set.sumsetNsmul h (convexHull 𝕜 (A : Set E)) =
      Set.sumsetNsmul #A (convexHull 𝕜 (A : Set E)) + Set.sumsetNsmul (h - #A) (A : Set E) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · simp
    · have hzero : Set.sumsetNsmul h (∅ : Set E) = ∅ := by
        cases h with
        | zero => omega
        | succ m => simp [Set.sumsetNsmul_succ]
      simp [convexHull_empty, hzero]
  · apply Set.Subset.antisymm
    · have hpred := sumsetNsmul_convexHull_eq_add_pred (𝕜 := 𝕜) hA (by omega : #A - 1 ≤ h)
      rw [hpred]
      have hsplit : h - (#A - 1) = 1 + (h - #A) := by
        have h1 : 1 ≤ #A := hA.card_pos
        omega
      rw [hsplit, Set.sumsetNsmul_add, Set.sumsetNsmul_one, ← add_assoc]
      have h1 : Set.sumsetNsmul (#A - 1) (convexHull 𝕜 (A : Set E)) + (A : Set E) ⊆
          Set.sumsetNsmul #A (convexHull 𝕜 (A : Set E)) := by
        have hinc := Set.add_subset_add (Set.Subset.refl
            (Set.sumsetNsmul (#A - 1) (convexHull 𝕜 (A : Set E))))
          (subset_convexHull 𝕜 (A : Set E))
        rwa [← Set.sumsetNsmul_succ, Nat.sub_add_cancel hA.card_pos] at hinc
      exact Set.add_subset_add h1 Set.Subset.rfl
    · have hsub := Set.add_subset_add (Set.Subset.refl (Set.sumsetNsmul #A
          (convexHull 𝕜 (A : Set E))))
        (Set.sumsetNsmul_mono (h - #A) (subset_convexHull 𝕜 (A : Set E)))
      rwa [← Set.sumsetNsmul_add, Nat.add_sub_of_le hh] at hsub

end NathansonSumsetConvexity

end Finset

namespace Set

/-- Concrete separation witness on `{0, 1} ⊆ ℝ`: `1 / 2` belongs to
`sumsetNsmul 2 (convexHull ℝ {0, 1})` (and is realized by `1 / 2 + 0 ∈ conv {0, 1} + {0, 1}`),
whereas `1 / 2 ∉ sumsetNsmul 2 {0, 1}`. -/
theorem exists_mem_sumsetNsmul_convexHull_notMem_sumsetNsmul_real :
    let A : Set ℝ := {0, 1}
    (1 / 2 : ℝ) ∈ sumsetNsmul 2 (convexHull ℝ A) ∧ (1 / 2 : ℝ) ∉ sumsetNsmul 2 A := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hhalf : (1 / 2 : ℝ) ∈ convexHull ℝ ({0, 1} : Set ℝ) := by
      have h0 : (0 : ℝ) ∈ convexHull ℝ ({0, 1} : Set ℝ) := subset_convexHull ℝ _ (by simp)
      have h1 : (1 : ℝ) ∈ convexHull ℝ ({0, 1} : Set ℝ) := subset_convexHull ℝ _ (by simp)
      have := (convex_convexHull ℝ ({0, 1} : Set ℝ)) h0 h1
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa using this
    have h0 : (0 : ℝ) ∈ convexHull ℝ ({0, 1} : Set ℝ) := subset_convexHull ℝ _ (by simp)
    rw [sumsetNsmul_succ, sumsetNsmul_one]
    exact ⟨1 / 2, hhalf, 0, h0, by norm_num⟩
  · rw [sumsetNsmul_succ, sumsetNsmul_one]
    rintro ⟨a, ha, b, hb, hab⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at hab

end Set
