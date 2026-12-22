module

public import PaperLib.Combinatorics.Enumerative.Bisnomial.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Variance Concentration and Central Slice Lower Bounds for Bisnomial Coefficients

This module develops exact centered second moments for capacity-bounded coordinate sums, a
Chebyshev central-window concentration estimate, Anderson's central bisnomial lower bound, and an
application to the shifted central antichain slice in the discrete hypergrid `{1, ..., l}^n`:

1. **One-dimensional centered moments**: exact integer and real identities on `{0, ..., s}` for
   `∑ j, (2 * j - s) = 0` and `3 * ∑ j, (2 * j - s)^2 = s * (s + 1) * (s + 2) ≤ (s + 1)^3`.
2. **Independent-coordinate product variance**: exact variance identities over `Fintype.piFinset`
   for arbitrary capacities `s : ι → ℕ`, fiber-grouped formulas over `boundedCompCount s k`, and
   the homogeneous specialization
   `3 * ∑ k, bisnomial n k s * (2 * k - n * s)^2 = (s + 1)^n * n * s * (s + 2)`.
3. **Chebyshev concentration and Anderson's central lower bound**: an integer window cardinality
   bound (`F.card ≤ 3 * R` for `1 ≤ R`), a `11 / 12` Chebyshev weight concentration lower bound
   inside radius `R = √n * (s + 1)`, and Anderson's central lower bound
   `(11 / 36) * ((s + 1) ^ (n - 1) / √n) ≤ bisnomial n (n * s / 2) s` (along with its
   inhomogeneous counterpart for `boundedCompCount`).
4. **Shifted central grid slice `centralGridSlice`**: the finite set of points in `{1, ..., l}^n`
   summing to `⌊n * (l + 1) / 2⌋`, proved to be an antichain (`isAntichain_centralGridSlice`),
   bijected onto `boundedWeakCompositions` (`centralGridSliceEquivBoundedWeakCompositions`), and
   lower-bounded by `(11 / 36) * (l ^ (n - 1) / √n) ≤ #(centralGridSlice l n)`.

## Main declarations

- `PaperLib.Combinatorics.sum_two_mul_sub_eq_zero_int`,
  `PaperLib.Combinatorics.three_mul_sum_two_mul_sub_sq_eq_int`,
  `PaperLib.Combinatorics.sum_two_mul_sub_eq_zero`,
  `PaperLib.Combinatorics.three_mul_sum_two_mul_sub_sq_eq`,
  `PaperLib.Combinatorics.sum_two_mul_sub_sq_le`.
- `PaperLib.Combinatorics.three_mul_sum_piFinset_sq_eq_int`,
  `PaperLib.Combinatorics.three_mul_sum_piFinset_sq_eq`,
  `PaperLib.Combinatorics.three_mul_sum_boundedCompCount_sq_eq_int`,
  `PaperLib.Combinatorics.three_mul_sum_boundedCompCount_sq_eq`,
  `PaperLib.Combinatorics.three_mul_sum_bisnomial_sq_eq`.
- `PaperLib.Combinatorics.card_le_two_mul_add_one_of_abs_sub_lt`,
  `PaperLib.Combinatorics.card_le_three_mul_of_abs_sub_lt`,
  `PaperLib.Combinatorics.sum_boundedCompCount_centralWindow_ge`,
  `PaperLib.Combinatorics.sum_bisnomial_centralWindow_ge`,
  `PaperLib.Combinatorics.boundedCompCount_central_lower_bound`,
  `PaperLib.Combinatorics.bisnomial_central_lower_bound`.
- `PaperLib.Combinatorics.centralGridSlice`, `PaperLib.Combinatorics.centralGridSlice_def`,
  `PaperLib.Combinatorics.mem_centralGridSlice_iff`,
  `PaperLib.Combinatorics.centralGridSlice_zero_left`,
  `PaperLib.Combinatorics.card_centralGridSlice_zero_left`,
  `PaperLib.Combinatorics.centralGridSlice_zero_right`,
  `PaperLib.Combinatorics.card_centralGridSlice_zero_right`,
  `PaperLib.Combinatorics.centralGridSlice_one`,
  `PaperLib.Combinatorics.card_centralGridSlice_one`,
  `PaperLib.Combinatorics.centralGridSlice_nonempty_iff`,
  `PaperLib.Combinatorics.exists_lt_of_ne_of_sum_eq`,
  `PaperLib.Combinatorics.centralGridSlice_antichain`,
  `PaperLib.Combinatorics.isAntichain_centralGridSlice`,
  `PaperLib.Combinatorics.centralGridSliceEquivBoundedWeakCompositions`,
  `PaperLib.Combinatorics.centralGridSliceEquivBoundedWeakCompositions_apply`,
  `PaperLib.Combinatorics.centralGridSliceEquivBoundedWeakCompositions_symm_apply`,
  `PaperLib.Combinatorics.card_centralGridSlice_of_pos`,
  `PaperLib.Combinatorics.card_centralGridSlice_ge`.

## References

- J. E. Freund, *Restricted Occupancy Theory—A Generalization of Pascal's Triangle*, Amer. Math.
  Monthly **63** (1956), no. 1, 20–27, doi:10.1080/00029890.1956.11988751.
- R. P. Stanley, *Log-Concave and Unimodal Sequences in Algebra, Combinatorics, and Geometry*,
  Ann. New York Acad. Sci. **576** (1989), 500–535, doi:10.1111/j.1749-6632.1989.tb16434.x.
- B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*, Cambridge Univ. Press, 1986, ISBN 0-521-33059-9.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Univ. Press, 1997,
  doi:10.1017/cbo9780511805967.
* António Girão, Freddie Illingworth, Lukas Michel, Michael Savery, Alex Scott, *Flashes and
  rainbows in tournaments*, arXiv:2305.13422 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset
open Combinatorics

namespace PaperLib.Combinatorics

/-! ### 1. One-Dimensional Centered Moments -/

section CenteredMoments

/-- First centered integer moment over `{0, ..., s}`: `∑ j ∈ range (s + 1), (2 * j - s) = 0`. -/
theorem sum_two_mul_sub_eq_zero_int (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (2 * (j : ℤ) - (s : ℤ)) = 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ j ∈ Finset.range (s + 1), (2 * (j : ℤ) - ((s + 1 : ℕ) : ℤ)) =
          ∑ j ∈ Finset.range (s + 1), ((2 * (j : ℤ) - (s : ℤ)) - 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hsplit, Finset.sum_sub_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

/-- Second centered integer moment over `{0, ..., s}`:
`3 * ∑ j ∈ range (s + 1), (2 * j - s)^2 = s * (s + 1) * (s + 2)`. -/
theorem three_mul_sum_two_mul_sub_sq_eq_int (s : ℕ) :
    3 * ∑ j ∈ Finset.range (s + 1), (2 * (j : ℤ) - (s : ℤ)) ^ 2 =
      (s : ℤ) * ((s : ℤ) + 1) * ((s : ℤ) + 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsplit :
        ∑ j ∈ Finset.range (s + 1), (2 * (j : ℤ) - ((s + 1 : ℕ) : ℤ)) ^ 2 =
          ∑ j ∈ Finset.range (s + 1),
            ((2 * (j : ℤ) - (s : ℤ)) ^ 2 - 2 * (2 * (j : ℤ) - (s : ℤ)) + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_two_mul_sub_eq_zero_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [ih]

/-- First centered real moment over `{0, ..., s}`: `∑ j ∈ range (s + 1), (2 * j - s) = 0`. -/
theorem sum_two_mul_sub_eq_zero (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (2 * (j : ℝ) - (s : ℝ)) = 0 := by
  exact_mod_cast sum_two_mul_sub_eq_zero_int s

/-- Second centered real moment over `{0, ..., s}`:
`3 * ∑ j ∈ range (s + 1), (2 * j - s)^2 = s * (s + 1) * (s + 2)`. -/
theorem three_mul_sum_two_mul_sub_sq_eq (s : ℕ) :
    3 * ∑ j ∈ Finset.range (s + 1), (2 * (j : ℝ) - (s : ℝ)) ^ 2 =
      (s : ℝ) * ((s : ℝ) + 1) * ((s : ℝ) + 2) := by
  exact_mod_cast three_mul_sum_two_mul_sub_sq_eq_int s

/-- One-dimensional centered variance upper bound over `{0, ..., s}`:
`∑ j ∈ range (s + 1), (2 * j - s)^2 ≤ (s + 1)^3 / 3`. -/
theorem sum_two_mul_sub_sq_le (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (2 * (j : ℝ) - (s : ℝ)) ^ 2 ≤ ((s : ℝ) + 1) ^ 3 / 3 := by
  have h := three_mul_sum_two_mul_sub_sq_eq s
  have hle : (s : ℝ) * ((s : ℝ) + 1) * ((s : ℝ) + 2) ≤ ((s : ℝ) + 1) ^ 3 := by
    have hnonneg : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
    nlinarith [hnonneg]
  linarith [h, hle]

end CenteredMoments

/-! ### 2. Independent-Coordinate Product Variance and Fiber Grouping -/

section ProductVariance

/-- Exact integer independent-coordinate product variance over
`Fintype.piFinset fun i ↦ Finset.range (s i + 1)`. -/
theorem three_mul_sum_piFinset_sq_eq_int {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) :
    3 * ∑ x ∈ Fintype.piFinset (fun i ↦ Finset.range (s i + 1)),
        (2 * ∑ i, (x i : ℤ) - ∑ i, (s i : ℤ)) ^ 2 =
      (∏ i, ((s i : ℤ) + 1)) * ∑ i, (s i : ℤ) * ((s i : ℤ) + 2) := by
  have hsum_sq :
      ∑ x ∈ Fintype.piFinset (fun i ↦ Finset.range (s i + 1)),
          (2 * ∑ i, (x i : ℤ) - ∑ i, (s i : ℤ)) ^ 2 =
        ∑ i, ∑ j, ∑ x ∈ Fintype.piFinset (fun k ↦ Finset.range (s k + 1)),
          (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x j : ℤ) - (s j : ℤ)) := by
    trans ∑ x ∈ Fintype.piFinset (fun i ↦ Finset.range (s i + 1)),
        ∑ i, ∑ j, (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x j : ℤ) - (s j : ℤ))
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hlin :
          2 * ∑ i, (x i : ℤ) - ∑ i, (s i : ℤ) = ∑ i, (2 * (x i : ℤ) - (s i : ℤ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hlin, sq, Finset.sum_mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hcross :
      ∀ i j : ι, i ≠ j →
        ∑ x ∈ Fintype.piFinset (fun k ↦ Finset.range (s k + 1)),
            (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x j : ℤ) - (s j : ℤ)) = 0 := by
    intro i j hij
    let f : ι → ℕ → ℤ := fun k v ↦
      if k = i then (2 * (v : ℤ) - (s i : ℤ))
      else if k = j then (2 * (v : ℤ) - (s j : ℤ))
      else 1
    have hprod_eq :
        ∀ x : ι → ℕ,
          (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x j : ℤ) - (s j : ℤ)) = ∏ k, f k (x k) := by
      intro x
      have hi_prod : ∏ k, f k (x k) =
          f i (x i) * ∏ k ∈ Finset.univ.erase i, f k (x k) :=
        (Finset.mul_prod_erase Finset.univ (fun k ↦ f k (x k)) (Finset.mem_univ i)).symm
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hj_prod : ∏ k ∈ Finset.univ.erase i, f k (x k) =
          f j (x j) * ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) :=
        (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ f k (x k)) hj_mem).symm
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [f, hki, hkj]
      rw [hi_prod, hj_prod, hrest, mul_one]
      simp [f, hij.symm]
    simp_rw [hprod_eq]
    rw [← Finset.prod_univ_sum]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [f, ↓reduceIte, sum_two_mul_sub_eq_zero_int]
  have hdiag :
      ∀ i : ι,
        3 * ∑ x ∈ Fintype.piFinset (fun k ↦ Finset.range (s k + 1)),
            (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x i : ℤ) - (s i : ℤ)) =
          (∏ k, ((s k : ℤ) + 1)) * ((s i : ℤ) * ((s i : ℤ) + 2)) := by
    intro i
    let g : ι → ℕ → ℤ := fun k v ↦
      if k = i then (2 * (v : ℤ) - (s i : ℤ)) ^ 2 else 1
    have hprod_eq :
        ∀ x : ι → ℕ,
          (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x i : ℤ) - (s i : ℤ)) = ∏ k, g k (x k) := by
      intro x
      have hi_prod : ∏ k, g k (x k) =
          g i (x i) * ∏ k ∈ Finset.univ.erase i, g k (x k) :=
        (Finset.mul_prod_erase Finset.univ (fun k ↦ g k (x k)) (Finset.mem_univ i)).symm
      have hrest : ∏ k ∈ Finset.univ.erase i, g k (x k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [g, (Finset.mem_erase.mp hk).1]
      rw [hi_prod, hrest, mul_one]
      simp [g, sq]
    simp_rw [hprod_eq]
    rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hfactor : ∑ v ∈ Finset.range (s i + 1), g i v =
        ∑ v ∈ Finset.range (s i + 1), (2 * (v : ℤ) - (s i : ℤ)) ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ by simp [g]
    have hother : ∏ k ∈ Finset.univ.erase i, ∑ v ∈ Finset.range (s k + 1), g k v =
        ∏ k ∈ Finset.univ.erase i, ((s k : ℤ) + 1) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [g, hki]
    rw [hfactor, hother, ← mul_assoc, three_mul_sum_two_mul_sub_sq_eq_int]
    have hfull : ((s i : ℤ) + 1) * ∏ k ∈ Finset.univ.erase i, ((s k : ℤ) + 1) =
        ∏ k, ((s k : ℤ) + 1) :=
      Finset.mul_prod_erase Finset.univ (fun k ↦ (s k : ℤ) + 1) (Finset.mem_univ i)
    rw [← hfull]
    ring
  rw [hsum_sq, Finset.mul_sum]
  calc
    ∑ i, 3 * ∑ j, ∑ x ∈ Fintype.piFinset (fun k ↦ Finset.range (s k + 1)),
        (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x j : ℤ) - (s j : ℤ))
      = ∑ i, 3 * ∑ x ∈ Fintype.piFinset (fun k ↦ Finset.range (s k + 1)),
          (2 * (x i : ℤ) - (s i : ℤ)) * (2 * (x i : ℤ) - (s i : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        exact Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)
    _ = ∑ i, (∏ k, ((s k : ℤ) + 1)) * ((s i : ℤ) * ((s i : ℤ) + 2)) :=
        Finset.sum_congr rfl fun i _ ↦ hdiag i
    _ = (∏ i, ((s i : ℤ) + 1)) * ∑ i, (s i : ℤ) * ((s i : ℤ) + 2) :=
        (Finset.mul_sum _ _ _).symm

/-- Exact real independent-coordinate product variance over
`Fintype.piFinset fun i ↦ Finset.range (s i + 1)`. -/
theorem three_mul_sum_piFinset_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) :
    3 * ∑ x ∈ Fintype.piFinset (fun i ↦ Finset.range (s i + 1)),
        (2 * ∑ i, (x i : ℝ) - ∑ i, (s i : ℝ)) ^ 2 =
      (∏ i, ((s i : ℝ) + 1)) * ∑ i, (s i : ℝ) * ((s i : ℝ) + 2) := by
  exact_mod_cast three_mul_sum_piFinset_sq_eq_int s

/-- Exact integer centered variance grouped by rank layer `boundedCompCount s k`. -/
theorem three_mul_sum_boundedCompCount_sq_eq_int {ι : Type*} [Fintype ι] (s : ι → ℕ) :
    3 * ∑ k ∈ Finset.range ((∑ i, s i) + 1),
        (boundedCompCount s k : ℤ) * (2 * (k : ℤ) - ∑ i, (s i : ℤ)) ^ 2 =
      (∏ i, ((s i : ℤ) + 1)) * ∑ i, (s i : ℤ) * ((s i : ℤ) + 2) := by
  classical
  let B := Fintype.piFinset fun i : ι ↦ Finset.range (s i + 1)
  have hmaps : ∀ x ∈ B, ∑ i, x i ∈ Finset.range ((∑ i, s i) + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hx i))
  have hfiber :
      ∑ k ∈ Finset.range ((∑ i, s i) + 1),
          (boundedCompCount s k : ℤ) * (2 * (k : ℤ) - ∑ i, (s i : ℤ)) ^ 2 =
        ∑ x ∈ B, (2 * ∑ i, (x i : ℤ) - ∑ i, (s i : ℤ)) ^ 2 := by
    have hsum := Finset.sum_fiberwise_of_maps_to' hmaps
      (fun k : ℕ ↦ (2 * (k : ℤ) - ∑ i, (s i : ℤ)) ^ 2)
    have hcongr :
        ∑ k ∈ Finset.range ((∑ i, s i) + 1),
            ∑ _x ∈ B with ∑ i, _x i = k, (2 * (k : ℤ) - ∑ i, (s i : ℤ)) ^ 2 =
          ∑ k ∈ Finset.range ((∑ i, s i) + 1),
            (boundedCompCount s k : ℤ) * (2 * (k : ℤ) - ∑ i, (s i : ℤ)) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hfilt : (B.filter fun x ↦ ∑ i, x i = k) = boundedWeakCompositions s k := by
        ext x
        simp only [B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Nat.lt_succ_iff, mem_boundedWeakCompositions_iff]
      rw [hfilt, boundedCompCount_def]
    rw [← hcongr]
    exact_mod_cast hsum
  rw [hfiber]
  exact three_mul_sum_piFinset_sq_eq_int s

/-- Exact real centered variance grouped by rank layer `boundedCompCount s k`. -/
theorem three_mul_sum_boundedCompCount_sq_eq {ι : Type*} [Fintype ι] (s : ι → ℕ) :
    3 * ∑ k ∈ Finset.range ((∑ i, s i) + 1),
        (boundedCompCount s k : ℝ) * (2 * (k : ℝ) - ∑ i, (s i : ℝ)) ^ 2 =
      (∏ i, ((s i : ℝ) + 1)) * ∑ i, (s i : ℝ) * ((s i : ℝ) + 2) := by
  exact_mod_cast three_mul_sum_boundedCompCount_sq_eq_int s

/-- Exact real centered variance for homogeneous bisnomial weights `bisnomial n k s`:
`3 * ∑ k ∈ range (n * s + 1), bisnomial n k s * (2 * k - n * s)^2 = (s + 1)^n * n * s * (s + 2)`. -/
theorem three_mul_sum_bisnomial_sq_eq (n s : ℕ) :
    3 * ∑ k ∈ Finset.range (n * s + 1),
        (bisnomial n k s : ℝ) * (2 * (k : ℝ) - (n : ℝ) * (s : ℝ)) ^ 2 =
      ((s : ℝ) + 1) ^ n * (n : ℝ) * (s : ℝ) * ((s : ℝ) + 2) := by
  have h := three_mul_sum_boundedCompCount_sq_eq (fun _ : Fin n ↦ s)
  have hcard : ∑ _i : Fin n, s = n * s := by simp [Finset.sum_const]
  have hsum_r : ∑ _i : Fin n, (s : ℝ) = (n : ℝ) * (s : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hprod_r : ∏ _i : Fin n, ((s : ℝ) + 1) = ((s : ℝ) + 1) ^ n := by
    simp [Finset.prod_const]
  have hsum2_r : ∑ _i : Fin n, (s : ℝ) * ((s : ℝ) + 2) =
      (n : ℝ) * ((s : ℝ) * ((s : ℝ) + 2)) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [← bisnomial_def] at h
  rw [hcard, hsum_r, hprod_r, hsum2_r] at h
  linarith

end ProductVariance

/-! ### 3. Chebyshev Concentration, Window Cardinality, and Anderson's Lower Bound -/

section CentralLowerBound

/-- Any finite set `F ⊆ ℕ` lying inside `(c - R, c + R)` with `0 ≤ R` has cardinality strictly
less than `2 * R + 1`. -/
theorem card_le_two_mul_add_one_of_abs_sub_lt (F : Finset ℕ) {c R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ k ∈ F, |(k : ℝ) - c| < R) : (F.card : ℝ) < 2 * R + 1 := by
  by_cases hne : F.Nonempty
  · let k₀ := F.min' hne
    have hk₀_mem : k₀ ∈ F := F.min'_mem hne
    have hk₀_abs : |(k₀ : ℝ) - c| < R := hF k₀ hk₀_mem
    have hsub : ∀ k ∈ F, k - k₀ < ⌈2 * R⌉₊ := by
      intro k hk
      have hk_le : k₀ ≤ k := F.min'_le k hk
      have hk_abs : |(k : ℝ) - c| < R := hF k hk
      have hdiff : ((k - k₀ : ℕ) : ℝ) < 2 * R := by
        rw [Nat.cast_sub hk_le]
        have hk1 := (abs_lt.mp hk_abs).2
        have hk0 := (abs_lt.mp hk₀_abs).1
        linarith
      exact Nat.lt_ceil.mpr hdiff
    have hinj : F.card ≤ ⌈2 * R⌉₊ := by
      calc
        F.card ≤ (Finset.range ⌈2 * R⌉₊).card := by
          refine Finset.card_le_card_of_injOn (fun k ↦ k - k₀) ?_ ?_
          · intro k hk
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hsub k hk))
          · intro k₁ hk₁ k₂ hk₂ hdiff
            dsimp at hdiff
            have h1 := F.min'_le k₁ hk₁
            have h2 := F.min'_le k₂ hk₂
            omega
        _ = ⌈2 * R⌉₊ := Finset.card_range _
    have hceil : (⌈2 * R⌉₊ : ℝ) < 2 * R + 1 := Nat.ceil_lt_add_one (by linarith)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hinj) hceil
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Integer window cardinality bound: any `F : Finset ℕ` contained in `(c - R, c + R)` with
`1 ≤ R` satisfies `(F.card : ℝ) ≤ 3 * R`. -/
theorem card_le_three_mul_of_abs_sub_lt (F : Finset ℕ) {c R : ℝ} (hR : 1 ≤ R)
    (hF : ∀ k ∈ F, |(k : ℝ) - c| < R) : (F.card : ℝ) ≤ 3 * R := by
  have h := card_le_two_mul_add_one_of_abs_sub_lt F (le_trans zero_le_one hR) hF
  linarith

private lemma sum_sq_succ_ge_one {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℕ) :
    (1 : ℝ) ≤ ∑ i, ((s i : ℝ) + 1) ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  calc
    (1 : ℝ) ≤ ((s i₀ : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (s i₀)]
    _ ≤ ∑ i, ((s i : ℝ) + 1) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg ((s i : ℝ) + 1)) (Finset.mem_univ i₀)

/-- Chebyshev central-window concentration for capacity-bounded weak compositions: for any
nonempty finite type `ι` and capacities `s : ι → ℕ`, the central window of radius
`R = √(∑ i, (s i + 1)^2)` around `(∑ i, s i) / 2` carries at least `(11 / 12) * ∏ i, (s i + 1)`
weight. -/
theorem sum_boundedCompCount_centralWindow_ge {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℕ) :
    (11 : ℝ) / 12 * ∏ i, ((s i : ℝ) + 1) ≤
      ∑ k ∈ (Finset.range ((∑ i, s i) + 1)).filter
          (fun k : ℕ ↦ |(k : ℝ) - (∑ i, (s i : ℝ)) / 2| <
            Real.sqrt (∑ i, ((s i : ℝ) + 1) ^ 2)),
        (boundedCompCount s k : ℝ) := by
  let S : ℝ := ∑ i, (s i : ℝ)
  let M : ℝ := ∑ i, ((s i : ℝ) + 1) ^ 2
  let P : ℝ := ∏ i, ((s i : ℝ) + 1)
  let W := (Finset.range ((∑ i, s i) + 1)).filter fun k : ℕ ↦ |(k : ℝ) - S / 2| < Real.sqrt M
  let Wc := (Finset.range ((∑ i, s i) + 1)).filter
    fun k : ℕ ↦ ¬ (|(k : ℝ) - S / 2| < Real.sqrt M)
  have hM_ge : 1 ≤ M := sum_sq_succ_ge_one s
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hsqrt_nonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have htotal :
      ∑ k ∈ Finset.range ((∑ i, s i) + 1), (boundedCompCount s k : ℝ) = P := by
    rw [← Nat.cast_sum, sum_boundedCompCount s]
    push_cast
    rfl
  have hsplit :
      ∑ k ∈ W, (boundedCompCount s k : ℝ) + ∑ k ∈ Wc, (boundedCompCount s k : ℝ) = P := by
    rw [← htotal]
    exact Finset.sum_filter_add_sum_filter_not (Finset.range ((∑ i, s i) + 1))
      (fun k : ℕ ↦ |(k : ℝ) - S / 2| < Real.sqrt M) (fun k ↦ (boundedCompCount s k : ℝ))
  have htail_sq :
      4 * M * ∑ k ∈ Wc, (boundedCompCount s k : ℝ) ≤
        ∑ k ∈ Wc, (boundedCompCount s k : ℝ) * (2 * (k : ℝ) - S) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : Real.sqrt M ≤ |(k : ℝ) - S / 2| :=
      not_lt.mp (Finset.mem_filter.mp hk).2
    have h2 : 2 * Real.sqrt M ≤ |2 * (k : ℝ) - S| := by
      have habs : |2 * (k : ℝ) - S| = 2 * |(k : ℝ) - S / 2| := by
        rw [show 2 * (k : ℝ) - S = 2 * ((k : ℝ) - S / 2) by ring, abs_mul,
          abs_of_nonneg (by norm_num)]
      linarith
    have hsq : 4 * M ≤ (2 * (k : ℝ) - S) ^ 2 := by
      have hsq' : (2 * Real.sqrt M) ^ 2 ≤ |2 * (k : ℝ) - S| ^ 2 :=
        pow_le_pow_left₀ (by linarith) h2 2
      rw [mul_pow, Real.sq_sqrt hM_pos.le, sq_abs] at hsq'
      linarith
    have hc_nonneg : (0 : ℝ) ≤ (boundedCompCount s k : ℝ) := Nat.cast_nonneg _
    calc
      4 * M * (boundedCompCount s k : ℝ)
        = (boundedCompCount s k : ℝ) * (4 * M) := by ring
      _ ≤ (boundedCompCount s k : ℝ) * (2 * (k : ℝ) - S) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hc_nonneg
  have htail_full :
      ∑ k ∈ Wc, (boundedCompCount s k : ℝ) * (2 * (k : ℝ) - S) ^ 2 ≤
        ∑ k ∈ Finset.range ((∑ i, s i) + 1),
          (boundedCompCount s k : ℝ) * (2 * (k : ℝ) - S) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hvar :
      3 * ∑ k ∈ Finset.range ((∑ i, s i) + 1),
          (boundedCompCount s k : ℝ) * (2 * (k : ℝ) - S) ^ 2 ≤ P * M := by
    rw [three_mul_sum_boundedCompCount_sq_eq]
    have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ by positivity
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hP_nonneg
    nlinarith [Nat.cast_nonneg (α := ℝ) (s i)]
  have h12M : 12 * M * ∑ k ∈ Wc, (boundedCompCount s k : ℝ) ≤ P * M := by
    linarith
  have htail_bound : ∑ k ∈ Wc, (boundedCompCount s k : ℝ) ≤ P / 12 := by
    nlinarith [h12M]
  linarith

/-- Chebyshev central-window concentration for homogeneous bisnomial weights: for `1 ≤ n`, the
subset of `k ∈ range (n * s + 1)` with `|2 * k - n * s| < 2 * √n * (s + 1)` carries total weight
at least `(11 / 12) * (s + 1) ^ n`. -/
theorem sum_bisnomial_centralWindow_ge {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (11 : ℝ) / 12 * ((s : ℝ) + 1) ^ n ≤
      ∑ k ∈ (Finset.range (n * s + 1)).filter
          (fun k : ℕ ↦ |2 * (k : ℝ) - (n : ℝ) * (s : ℝ)| < 2 * Real.sqrt n * ((s : ℝ) + 1)),
        (bisnomial n k s : ℝ) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := @sum_boundedCompCount_centralWindow_ge (Fin n) _ hne (fun _ ↦ s)
  have hcard : ∑ _i : Fin n, s = n * s := by simp [Finset.sum_const]
  have hsum_r : ∑ _i : Fin n, (s : ℝ) = (n : ℝ) * (s : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hprod_r : ∏ _i : Fin n, ((s : ℝ) + 1) = ((s : ℝ) + 1) ^ n := by
    simp [Finset.prod_const]
  have hM : ∑ _i : Fin n, ((s : ℝ) + 1) ^ 2 = (n : ℝ) * ((s : ℝ) + 1) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt : Real.sqrt ((n : ℝ) * ((s : ℝ) + 1) ^ 2) = Real.sqrt n * ((s : ℝ) + 1) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
  rw [hcard, hsum_r, hprod_r, hM, hsqrt] at h
  have hfilt :
      (Finset.range (n * s + 1)).filter
          (fun k : ℕ ↦ |(k : ℝ) - (n : ℝ) * (s : ℝ) / 2| < Real.sqrt n * ((s : ℝ) + 1)) =
        (Finset.range (n * s + 1)).filter
          (fun k : ℕ ↦ |2 * (k : ℝ) - (n : ℝ) * (s : ℝ)| < 2 * Real.sqrt n * ((s : ℝ) + 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    have habs : |2 * (k : ℝ) - (n : ℝ) * (s : ℝ)| =
        2 * |(k : ℝ) - (n : ℝ) * (s : ℝ) / 2| := by
      rw [show 2 * (k : ℝ) - (n : ℝ) * (s : ℝ) = 2 * ((k : ℝ) - (n : ℝ) * (s : ℝ) / 2) by ring,
        abs_mul, abs_of_nonneg (by norm_num)]
    rw [habs]
    constructor <;> intro hk <;> linarith
  simp_rw [← bisnomial_def, hfilt] at h
  exact h

/-- Inhomogeneous central lower bound for `boundedCompCount`: for any nonempty finite type `ι`
and capacity profile `s : ι → ℕ`,
`(11 / 36) * (∏ i, (s i + 1) / √(∑ i, (s i + 1)^2)) ≤ boundedCompCount s ((∑ i, s i) / 2)`. -/
theorem boundedCompCount_central_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℕ) :
    (11 : ℝ) / 36 * ((∏ i, ((s i : ℝ) + 1)) / Real.sqrt (∑ i, ((s i : ℝ) + 1) ^ 2)) ≤
      (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := by
  let S : ℝ := ∑ i, (s i : ℝ)
  let M : ℝ := ∑ i, ((s i : ℝ) + 1) ^ 2
  let P : ℝ := ∏ i, ((s i : ℝ) + 1)
  let R : ℝ := Real.sqrt M
  let W := (Finset.range ((∑ i, s i) + 1)).filter fun k : ℕ ↦ |(k : ℝ) - S / 2| < R
  have hM_ge : 1 ≤ M := sum_sq_succ_ge_one s
  have hR_ge : 1 ≤ R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hM_ge
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  have hW_card : (W.card : ℝ) ≤ 3 * R :=
    card_le_three_mul_of_abs_sub_lt W hR_ge fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hweight := sum_boundedCompCount_centralWindow_ge s
  have hmax : ∀ k ∈ W, (boundedCompCount s k : ℝ) ≤ (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := by
    intro k _
    exact Nat.cast_le.mpr (boundedCompCount_le_mid s k)
  have hsum_le :
      ∑ k ∈ W, (boundedCompCount s k : ℝ) ≤
        (W.card : ℝ) * (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := by
    calc
      ∑ k ∈ W, (boundedCompCount s k : ℝ)
        ≤ ∑ _k ∈ W, (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := Finset.sum_le_sum hmax
      _ = (W.card : ℝ) * (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmid_nonneg : (0 : ℝ) ≤ (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := Nat.cast_nonneg _
  have hprod_le :
      (11 : ℝ) / 12 * P ≤ 3 * R * (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := by
    calc
      (11 : ℝ) / 12 * P
        ≤ ∑ k ∈ W, (boundedCompCount s k : ℝ) := hweight
      _ ≤ (W.card : ℝ) * (boundedCompCount s ((∑ i, s i) / 2) : ℝ) := hsum_le
      _ ≤ (3 * R) * (boundedCompCount s ((∑ i, s i) / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hW_card hmid_nonneg
  rw [mul_div_assoc', div_le_iff₀ hR_pos]
  linarith

/-- **Anderson's central bisnomial lower bound**: for all `n, s : ℕ` with `1 ≤ n`,
`(11 / 36) * ((s + 1) ^ (n - 1) / √n) ≤ bisnomial n (n * s / 2) s`. -/
theorem bisnomial_central_lower_bound {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (11 : ℝ) / 36 * (((s : ℝ) + 1) ^ (n - 1) / Real.sqrt n) ≤
      (bisnomial n (n * s / 2) s : ℝ) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := @boundedCompCount_central_lower_bound (Fin n) _ hne (fun _ ↦ s)
  have hcard : ∑ _i : Fin n, s = n * s := by simp [Finset.sum_const]
  have hprod_r : ∏ _i : Fin n, ((s : ℝ) + 1) = ((s : ℝ) + 1) ^ n := by
    simp [Finset.prod_const]
  have hM : ∑ _i : Fin n, ((s : ℝ) + 1) ^ 2 = (n : ℝ) * ((s : ℝ) + 1) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt : Real.sqrt ((n : ℝ) * ((s : ℝ) + 1) ^ 2) = Real.sqrt n * ((s : ℝ) + 1) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
  have hpow : ((s : ℝ) + 1) ^ n = ((s : ℝ) + 1) ^ (n - 1) * ((s : ℝ) + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hs1 : ((s : ℝ) + 1) ≠ 0 := by positivity
  simp_rw [← bisnomial_def] at h
  rw [hcard, hprod_r, hM, hsqrt, hpow, mul_div_mul_right _ _ hs1] at h
  exact h

end CentralLowerBound

/-! ### 4. Shifted Central Grid Slice `{1, ..., l}^n` -/

section CentralGridSlice

/-- The shifted central grid slice of all tuples `x : Fin n → ℕ` with coordinates in
`{1, ..., l}` summing to `⌊n * (l + 1) / 2⌋`. -/
def centralGridSlice (l n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 l).filter fun x ↦
    ∑ i, x i = (n * (l + 1)) / 2

/-- Definitional unfolding of `PaperLib.Combinatorics.centralGridSlice`. -/
theorem centralGridSlice_def (l n : ℕ) :
    centralGridSlice l n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 l).filter fun x ↦
        ∑ i, x i = (n * (l + 1)) / 2 := by
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.centralGridSlice`: coordinatewise bounds
`1 ≤ x i ≤ l` together with total sum `∑ i, x i = (n * (l + 1)) / 2`. -/
@[grind =]
theorem mem_centralGridSlice_iff {l n : ℕ} {x : Fin n → ℕ} :
    x ∈ centralGridSlice l n ↔ (∀ i, 1 ≤ x i ∧ x i ≤ l) ∧ ∑ i, x i = (n * (l + 1)) / 2 := by
  simp [centralGridSlice]

/-- At dimension `n = 0`, `centralGridSlice l 0` is the singleton `{0}` for every `l`. -/
@[simp]
theorem centralGridSlice_zero_left (l : ℕ) : centralGridSlice l 0 = {0} := by
  ext x
  simp [mem_centralGridSlice_iff, funext_iff]

/-- At dimension `n = 0`, `#(centralGridSlice l 0) = 1` for every `l`. -/
theorem card_centralGridSlice_zero_left (l : ℕ) : #(centralGridSlice l 0) = 1 := by
  simp

/-- At `l = 0` and `1 ≤ n`, `centralGridSlice 0 n` is empty. -/
theorem centralGridSlice_zero_right {n : ℕ} (hn : 1 ≤ n) : centralGridSlice 0 n = ∅ := by
  ext x
  simp only [mem_centralGridSlice_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hb, _⟩
  have h := hb ⟨0, hn⟩
  omega

/-- At `l = 0` and `1 ≤ n`, `#(centralGridSlice 0 n) = 0`. -/
theorem card_centralGridSlice_zero_right {n : ℕ} (hn : 1 ≤ n) : #(centralGridSlice 0 n) = 0 := by
  rw [centralGridSlice_zero_right hn, Finset.card_empty]

/-- At `l = 1`, `centralGridSlice 1 n` is the singleton `{fun _ ↦ 1}`. -/
@[simp]
theorem centralGridSlice_one (n : ℕ) : centralGridSlice 1 n = {fun _ ↦ 1} := by
  ext x
  simp only [mem_centralGridSlice_iff, Finset.mem_singleton, funext_iff]
  constructor
  · rintro ⟨hb, _⟩ i
    have h := hb i
    omega
  · intro hx
    refine ⟨fun i ↦ by rw [hx i]; exact ⟨le_rfl, le_rfl⟩, ?_⟩
    simp [hx, Finset.sum_const]

/-- At `l = 1`, `#(centralGridSlice 1 n) = 1`. -/
theorem card_centralGridSlice_one (n : ℕ) : #(centralGridSlice 1 n) = 1 := by
  simp

/-- Any two distinct `ℕ`-valued functions on a finite type with equal sums must differ strictly
in some coordinate. -/
theorem exists_lt_of_ne_of_sum_eq {ι : Type*} [Fintype ι] {x y : ι → ℕ}
    (hsum : ∑ i, x i = ∑ i, y i) (hne : x ≠ y) : ∃ i, x i < y i := by
  by_contra hnot
  push Not at hnot
  have hex : ∃ i, y i ≠ x i := by
    by_contra heq
    push Not at heq
    exact hne (funext fun i ↦ (heq i).symm)
  rcases hex with ⟨i₀, hi₀⟩
  have hlt := Finset.sum_lt_sum (fun i _ ↦ hnot i)
    ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hnot i₀) hi₀⟩
  omega

/-- Distinct elements of `centralGridSlice l n` are incomparable: there exists `i` with
`x i < y i`. -/
theorem centralGridSlice_antichain {l n : ℕ} {x y : Fin n → ℕ} (hx : x ∈ centralGridSlice l n)
    (hy : y ∈ centralGridSlice l n) (hne : x ≠ y) : ∃ i, x i < y i := by
  have hsum : ∑ i, x i = ∑ i, y i :=
    (mem_centralGridSlice_iff.mp hx).2.trans (mem_centralGridSlice_iff.mp hy).2.symm
  exact exists_lt_of_ne_of_sum_eq hsum hne

/-- `centralGridSlice l n` is an antichain under the coordinatewise partial order on
`Fin n → ℕ`. -/
theorem isAntichain_centralGridSlice (l n : ℕ) :
    IsAntichain (· ≤ ·) (centralGridSlice l n : Set (Fin n → ℕ)) := by
  intro x hx y hy hne hle
  rcases centralGridSlice_antichain (Finset.mem_coe.mp hy) (Finset.mem_coe.mp hx) hne.symm with
    ⟨i, hi⟩
  exact absurd (hle i) (not_le_of_gt hi)

/-- Explicit shift bijection between `centralGridSlice l n` (for `1 ≤ l`) and
`boundedWeakCompositions (fun _ : Fin n ↦ l - 1) (n * (l - 1) / 2)` via `x i ↦ x i - 1`. -/
noncomputable def centralGridSliceEquivBoundedWeakCompositions {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    centralGridSlice l n ≃
      boundedWeakCompositions (fun _ : Fin n ↦ l - 1) (n * (l - 1) / 2) where
  toFun x := by
    refine ⟨fun i ↦ x.val i - 1, mem_boundedWeakCompositions_iff.mpr ⟨?_, ?_⟩⟩
    · intro i
      exact Nat.sub_le_sub_right ((mem_centralGridSlice_iff.mp x.property).1 i).2 1
    · have hsum_x := (mem_centralGridSlice_iff.mp x.property).2
      have hge := fun i ↦ ((mem_centralGridSlice_iff.mp x.property).1 i).1
      have hadd : ∑ i : Fin n, (x.val i - 1) + n = ∑ i : Fin n, x.val i := by
        have hones : (∑ _i : Fin n, 1) = n := by simp [Finset.sum_const]
        calc
          ∑ i : Fin n, (x.val i - 1) + n
            = ∑ i : Fin n, (x.val i - 1) + ∑ _i : Fin n, 1 := by rw [hones]
          _ = ∑ i : Fin n, ((x.val i - 1) + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin n, x.val i :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hge i)
      have hdiv : (n * (l + 1)) / 2 = n * (l - 1) / 2 + n := by
        have hl1 : l + 1 = (l - 1) + 2 := by omega
        rw [hl1, mul_add, show n * 2 = 2 * n by omega, Nat.add_mul_div_left _ _ (by omega)]
      omega
  invFun y := by
    refine ⟨fun i ↦ y.val i + 1, mem_centralGridSlice_iff.mpr ⟨?_, ?_⟩⟩
    · intro i
      have hy := (mem_boundedWeakCompositions_iff.mp y.property).1 i
      omega
    · have hsum_y := (mem_boundedWeakCompositions_iff.mp y.property).2
      have hones : (∑ _i : Fin n, 1) = n := by simp [Finset.sum_const]
      have hdiv : (n * (l + 1)) / 2 = n * (l - 1) / 2 + n := by
        have hl1 : l + 1 = (l - 1) + 2 := by omega
        rw [hl1, mul_add, show n * 2 = 2 * n by omega, Nat.add_mul_div_left _ _ (by omega)]
      rw [Finset.sum_add_distrib, hones, hsum_y, hdiv]
  left_inv x := by
    ext i
    exact Nat.sub_add_cancel ((mem_centralGridSlice_iff.mp x.property).1 i).1
  right_inv y := by
    ext i
    exact Nat.add_sub_cancel (y.val i) 1

/-- Forward coordinate formula for
`PaperLib.Combinatorics.centralGridSliceEquivBoundedWeakCompositions`. -/
@[simp]
theorem centralGridSliceEquivBoundedWeakCompositions_apply {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    (x : centralGridSlice l n) (i : Fin n) :
    (centralGridSliceEquivBoundedWeakCompositions hl n x).val i = x.val i - 1 := by
  rfl

/-- Inverse coordinate formula for
`PaperLib.Combinatorics.centralGridSliceEquivBoundedWeakCompositions`. -/
@[simp]
theorem centralGridSliceEquivBoundedWeakCompositions_symm_apply {l : ℕ} (hl : 1 ≤ l) (n : ℕ)
    (y : boundedWeakCompositions (fun _ : Fin n ↦ l - 1) (n * (l - 1) / 2)) (i : Fin n) :
    ((centralGridSliceEquivBoundedWeakCompositions hl n).symm y).val i = y.val i + 1 := by
  rfl

/-- Exact cardinality of `centralGridSlice l n` for `1 ≤ l`:
`#(centralGridSlice l n) = bisnomial n (n * (l - 1) / 2) (l - 1)`. -/
theorem card_centralGridSlice_of_pos {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    #(centralGridSlice l n) = bisnomial n (n * (l - 1) / 2) (l - 1) := by
  have h := Fintype.card_congr (centralGridSliceEquivBoundedWeakCompositions hl n)
  simpa only [Fintype.card_coe, ← boundedCompCount_def, ← bisnomial_def] using h

/-- `centralGridSlice l n` is nonempty if and only if `1 ≤ l` or `n = 0`. -/
theorem centralGridSlice_nonempty_iff (l n : ℕ) :
    (centralGridSlice l n).Nonempty ↔ 1 ≤ l ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [centralGridSlice_zero_right hn, Nat.ne_of_gt hn]
  · refine ⟨fun _ ↦ Or.inl hl, fun _ ↦ ?_⟩
    rw [← Finset.card_pos, card_centralGridSlice_of_pos hl n, bisnomial_pos_iff]
    exact Nat.div_le_self (n * (l - 1)) 2

/-- **Anderson's central grid slice lower bound**: for all `1 ≤ l` and `1 ≤ n`,
`(11 / 36) * (l ^ (n - 1) / √n) ≤ #(centralGridSlice l n)`. -/
theorem card_centralGridSlice_ge {l n : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n) :
    (11 : ℝ) / 36 * ((l : ℝ) ^ (n - 1) / Real.sqrt n) ≤ (#(centralGridSlice l n) : ℝ) := by
  have h := bisnomial_central_lower_bound hn (l - 1)
  have hl_cast : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by
    rw [Nat.cast_sub hl]
    ring
  rw [hl_cast, ← card_centralGridSlice_of_pos hl n] at h
  exact h

end CentralGridSlice

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete positive and negative witnesses on the nontrivial types `Fin 2` and `Fin 3`:
- `(l = 2, n = 3)`: `#(centralGridSlice 2 3) = bisnomial 3 1 1 = 3`, strictly exceeding the
  lower bound `(11 / 36) * (2 ^ 2 / √3)`.
- Incomparable slice elements `![2, 1, 1]` and `![1, 2, 1]` in `centralGridSlice 2 3` exhibit
  strict coordinate inequalities in both directions, while `![1, 1, 1] ∉ centralGridSlice 2 3`.
- Empty negative witness at `l = 0, n = 2`: `centralGridSlice 0 2 = ∅`. -/
private theorem exists_centralSlice_witness :
    Nontrivial (Fin 2) ∧
      Nontrivial (Fin 3) ∧
      (#(centralGridSlice 2 3) = bisnomial 3 1 1 ∧
        #(centralGridSlice 2 3) = 3 ∧
        (11 : ℝ) / 36 * ((2 : ℝ) ^ (3 - 1) / Real.sqrt 3) < (#(centralGridSlice 2 3) : ℝ)) ∧
      (∃ x y : Fin 3 → ℕ,
        x ∈ centralGridSlice 2 3 ∧ y ∈ centralGridSlice 2 3 ∧ x ≠ y ∧
        (∃ i, x i < y i) ∧ (∃ j, y j < x j)) ∧
      (![1, 1, 1] : Fin 3 → ℕ) ∉ centralGridSlice 2 3 ∧
      centralGridSlice 0 2 = ∅ := by
  have hcard : #(centralGridSlice 2 3) = bisnomial 3 1 1 := by
    simpa using card_centralGridSlice_of_pos (l := 2) (by decide) 3
  have hbis : bisnomial 3 1 1 = 3 := by
    rw [bisnomial_one_right]
    decide
  have hstrict :
      (11 : ℝ) / 36 * ((2 : ℝ) ^ (3 - 1) / Real.sqrt 3) < (#(centralGridSlice 2 3) : ℝ) := by
    rw [hcard, hbis]
    have hsqrt : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiv : (2 : ℝ) ^ (3 - 1) / Real.sqrt 3 < 4 := by
      rw [div_lt_iff₀ (by positivity)]
      norm_num
      linarith
    norm_num
    linarith
  have hx : (![2, 1, 1] : Fin 3 → ℕ) ∈ centralGridSlice 2 3 := by
    rw [mem_centralGridSlice_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
    decide
  have hy : (![1, 2, 1] : Fin 3 → ℕ) ∈ centralGridSlice 2 3 := by
    rw [mem_centralGridSlice_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_⟩
    decide
  have hne : (![2, 1, 1] : Fin 3 → ℕ) ≠ ![1, 2, 1] := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hnot : (![1, 1, 1] : Fin 3 → ℕ) ∉ centralGridSlice 2 3 := by
    rw [mem_centralGridSlice_iff]
    rintro ⟨_, hsum⟩
    have h3 : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) i = 3 := by decide
    omega
  refine ⟨inferInstance, inferInstance, ⟨hcard, hcard.trans hbis, hstrict⟩,
    ⟨![2, 1, 1], ![1, 2, 1], hx, hy, hne,
      centralGridSlice_antichain hx hy hne,
      centralGridSlice_antichain hy hx hne.symm⟩,
    hnot, centralGridSlice_zero_right (by decide)⟩

end ConcreteWitnesses

end PaperLib.Combinatorics
