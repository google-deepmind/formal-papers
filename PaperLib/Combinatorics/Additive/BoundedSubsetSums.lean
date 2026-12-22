module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Log
import Mathlib.NumberTheory.SiegelsLemma

/-!
# Dyadic Scale Bounds for Bounded-Coefficient Subset Sums via Siegel's Lemma

This module proves under standard Lean axioms that the set of nonzero real magnitudes
realizable as integer linear combinations `|∑ i, d i * w i|` of `m` real generators with
bounded integer coefficients `|d i| ≤ c` occupies at most `O_c(m log m)` distinct dyadic
scales `⌊log₂ y⌋`.

The proof combines two ingredients:
1. **Dyadic gap linear independence**: if nonzero reals `y₀, …, y_{N-1}` satisfy
   `⌊log₂ |y_{j+1}|⌋ ≥ ⌊log₂ |y_j|⌋ + (⌊log₂ c'⌋ + 3)`, then every integer relation
   `∑ j, x_j y_j = 0` with `|x_j| ≤ c'` is trivial (`x = 0`).
2. **Siegel's lemma at dimension `N = m (⌊log₂ m⌋ + 2)`**: for any `m × N` integer matrix
   `M` with `‖M‖_∞ ≤ c`, `m / (N - m) = 1 / (⌊log₂ m⌋ + 1)` and `N ≤ 4^(⌊log₂ m⌋ + 1)`,
   yielding a nonzero integer kernel vector `x` with `‖x‖_∞ ≤ 4 c`.

## Main definitions

* `PaperLib.AdditiveCombinatorics.IsBoundedIntLinearIndependent`: bounded-coefficient `ℤ`-linear
  independence of a finite family of reals.
* `PaperLib.AdditiveCombinatorics.dyadicScaleGap`: explicit gap `⌊log₂ c⌋ + 3` guaranteeing
  `c`-linear independence.
* `PaperLib.AdditiveCombinatorics.boundedCoeffSums`: magnitudes `|∑ i, d_i w_i|` with
  `|d_i| ≤ c` for an indexed family `w : ι → ℝ`.
* `PaperLib.AdditiveCombinatorics.boundedCoeffFinsetSums`: magnitudes `|∑ w ∈ W, d_w w|`
  with `|d_w| ≤ c` for a finite set `W : Finset ℝ`.
* `PaperLib.AdditiveCombinatorics.dyadicScales` and
  `PaperLib.AdditiveCombinatorics.dyadicDegree`: the set and cardinality of distinct binary
  scales `⌊log₂ y⌋` of positive elements in a set `Y ⊆ ℝ`.

## Main results

* `PaperLib.AdditiveCombinatorics.isBoundedIntLinearIndependent_of_dyadic_gap`: reals with
  dyadic scales separated by `dyadicScaleGap c` are `c`-linearly independent.
* `PaperLib.AdditiveCombinatorics.dyadicDegree_boundedCoeffSums_le`: explicit universal bound
  `dyadicDegree (boundedCoeffSums c w) ≤ dyadicScaleGap (4 * c) * (m * (Nat.log 2 m + 2))`
  for `m = Fintype.card ι` and `1 ≤ c`.
* `PaperLib.AdditiveCombinatorics.exists_const_dyadicDegree_boundedCoeffFinsetSums_le`: explicit
  `C * (#W * Real.log #W)` upper bound on the number of distinct dyadic scales of
  `boundedCoeffFinsetSums c W`.

## References

* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics 201, Springer, 2000, ISBN 978-0-387-98981-5.
* C. L. Siegel, *Über einige Anwendungen diophantischer Approximationen*, Abhandlungen der
  Preußischen Akademie der Wissenschaften, Physikalisch-mathematische Klasse 1, 1–70, 1929.
* Ali Asadi, Krishnendu Chatterjee, Alipasha Montaseri, Ali Shafiee, *On the Complexity of
  Discounted Robust MDPs with $L_p$ Uncertainty Sets*, arXiv:2605.07459 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.AdditiveCombinatorics

open Finset Matrix

/-- A finite family `y : ι → ℝ` is `c`-linearly independent over `ℤ` if no nonzero integer
tuple `x : ι → ℤ` with `|x i| ≤ c` satisfies `∑ i, x i * y i = 0`. -/
@[expose]
def IsBoundedIntLinearIndependent {ι : Type u} [Fintype ι] (c : ℕ) (y : ι → ℝ) : Prop :=
  ∀ x : ι → ℤ, (∀ i, |x i| ≤ (c : ℤ)) → ∑ i, (x i : ℝ) * y i = 0 → x = 0

/-- Explicit dyadic-scale gap `⌊log₂ c⌋ + 3` ensuring `(2 * c : ℝ) < 2 ^ (D - 1)`. -/
@[expose]
def dyadicScaleGap (c : ℕ) : ℕ :=
  Nat.log 2 c + 3

/-- Positivity of `dyadicScaleGap c`. -/
theorem dyadicScaleGap_pos (c : ℕ) : 0 < dyadicScaleGap c := by
  unfold dyadicScaleGap; omega

private theorem two_mul_lt_two_pow_dyadicScaleGap_pred (c : ℕ) :
    (2 * c : ℝ) < (2 : ℝ) ^ (dyadicScaleGap c - 1 : ℕ) := by
  have hlt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
  have hlt2 : 2 * c < 2 ^ (Nat.log 2 c + 2) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hlt (by decide)
  have hsub : dyadicScaleGap c - 1 = Nat.log 2 c + 2 := by
    unfold dyadicScaleGap; omega
  rw [hsub]
  exact_mod_cast hlt2

/-- **Dyadic gap linear independence**: if nonzero reals `y : Fin N → ℝ` have consecutive
binary scales `⌊log₂ |y_i|⌋` separated by at least `dyadicScaleGap c`, then `y` is
`c`-linearly independent over `ℤ`. -/
theorem isBoundedIntLinearIndependent_of_dyadic_gap {N c : ℕ} (hc : 1 ≤ c) {y : Fin N → ℝ}
    (hne : ∀ i, y i ≠ 0)
    (hgap : ∀ i j : Fin N, i.val + 1 = j.val →
      ⌊Real.logb 2 |y i|⌋ + (dyadicScaleGap c : ℤ) ≤ ⌊Real.logb 2 |y j|⌋) :
    IsBoundedIntLinearIndependent c y := by
  -- Step 1: Consecutive elements grow by strictly more than `2 * c`.
  have hstep : ∀ i j : Fin N, i.val + 1 = j.val → (2 * c : ℝ) * |y i| < |y j| := by
    intro i j hij
    have hyi_pos : 0 < |y i| := abs_pos.mpr (hne i)
    have hyj_pos : 0 < |y j| := abs_pos.mpr (hne j)
    have hfl_i : ⌊Real.logb 2 |y i|⌋ = Int.log 2 |y i| :=
      Real.floor_logb_natCast hyi_pos.le
    have hfl_j : ⌊Real.logb 2 |y j|⌋ = Int.log 2 |y j| :=
      Real.floor_logb_natCast hyj_pos.le
    have hmi := hgap i j hij
    rw [hfl_i, hfl_j] at hmi
    have hub_i : |y i| < (2 : ℝ) ^ (Int.log 2 |y i| + 1) :=
      by simpa using Int.lt_zpow_succ_log_self (by decide : 1 < 2) |y i|
    have hlb_j : (2 : ℝ) ^ Int.log 2 |y j| ≤ |y j| :=
      by simpa using Int.zpow_log_le_self (by decide : 1 < 2) hyj_pos
    have hzpow_mono : (2 : ℝ) ^ (Int.log 2 |y i| + (dyadicScaleGap c : ℤ)) ≤
        (2 : ℝ) ^ Int.log 2 |y j| :=
      zpow_le_zpow_right₀ (by norm_num) hmi
    have hexp : Int.log 2 |y i| + (dyadicScaleGap c : ℤ) =
        (Int.log 2 |y i| + 1) + ((dyadicScaleGap c - 1 : ℕ) : ℤ) := by
      unfold dyadicScaleGap; omega
    have hsplit : (2 : ℝ) ^ (Int.log 2 |y i| + (dyadicScaleGap c : ℤ)) =
        (2 : ℝ) ^ (Int.log 2 |y i| + 1) * (2 : ℝ) ^ (dyadicScaleGap c - 1 : ℕ) := by
      rw [hexp, zpow_add₀ (by norm_num), zpow_natCast]
    have hc_gap := two_mul_lt_two_pow_dyadicScaleGap_pred c
    calc
      (2 * c : ℝ) * |y i| < (2 : ℝ) ^ (dyadicScaleGap c - 1 : ℕ) * |y i| :=
        mul_lt_mul_of_pos_right hc_gap hyi_pos
      _ < (2 : ℝ) ^ (dyadicScaleGap c - 1 : ℕ) * (2 : ℝ) ^ (Int.log 2 |y i| + 1) :=
        mul_lt_mul_of_pos_left hub_i (by positivity)
      _ = (2 : ℝ) ^ (Int.log 2 |y i| + (dyadicScaleGap c : ℤ)) := by rw [hsplit, mul_comm]
      _ ≤ |y j| := hzpow_mono.trans hlb_j
  -- Step 2: Every entry dominates `c` times the sum of all preceding magnitudes.
  have hdom : ∀ (k : ℕ) (hk : k < N),
      (c : ℝ) * ∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < k), |y i| < |y ⟨k, hk⟩| := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hemp : univ.filter (fun i : Fin N ↦ i.val < 0) = ∅ := by ext i; simp
      rw [hemp, sum_empty, mul_zero]
      exact abs_pos.mpr (hne ⟨0, hk⟩)
    | succ k ih =>
      intro hk1
      have hk : k < N := Nat.lt_of_succ_lt hk1
      have hfilt : univ.filter (fun i : Fin N ↦ i.val < k + 1) =
          insert ⟨k, hk⟩ (univ.filter (fun i : Fin N ↦ i.val < k)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk⟩ : Fin N) ∉ univ.filter (fun i : Fin N ↦ i.val < k) := by simp
      rw [hfilt, sum_insert hnotmem, mul_add]
      have hih := ih hk
      have hgrow := hstep ⟨k, hk⟩ ⟨k + 1, hk1⟩ rfl
      have hc1 : (c : ℝ) + 1 ≤ 2 * (c : ℝ) := by
        have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith
      calc
        (c : ℝ) * |y ⟨k, hk⟩| + (c : ℝ) * ∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < k), |y i|
          < (c : ℝ) * |y ⟨k, hk⟩| + |y ⟨k, hk⟩| := by linarith
        _ = ((c : ℝ) + 1) * |y ⟨k, hk⟩| := by ring
        _ ≤ (2 * (c : ℝ)) * |y ⟨k, hk⟩| :=
          mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        _ < |y ⟨k + 1, hk1⟩| := hgrow
  -- Step 3: Any nonzero bounded-coefficient relation fails at its top nonzero index.
  intro x hx hsum
  by_contra hxne
  have hS : (univ.filter (fun i : Fin N ↦ x i ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let m := (univ.filter (fun i : Fin N ↦ x i ≠ 0)).max' hS
  have hm_mem : m ∈ univ.filter (fun i : Fin N ↦ x i ≠ 0) := max'_mem _ hS
  have hxm_ne : x m ≠ 0 := (mem_filter.mp hm_mem).2
  have hxm_above : ∀ i : Fin N, m < i → x i = 0 := by
    intro i hmi
    by_contra hxi
    exact not_le_of_gt hmi (le_max' _ i (mem_filter.mpr ⟨mem_univ i, hxi⟩))
  have hsplit_sum : ∑ i : Fin N, (x i : ℝ) * y i =
      (x m : ℝ) * y m + ∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < m.val), (x i : ℝ) * y i := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin N ↦ i.val < m.val), add_comm]
    congr 1
    have hrest : ∑ i ∈ univ.filter (fun i : Fin N ↦ ¬i.val < m.val), (x i : ℝ) * y i =
        ∑ i ∈ ({m} : Finset (Fin N)), (x i : ℝ) * y i := by
      refine (sum_subset (s₁ := {m}) (by simp) (fun i hi hnot ↦ ?_)).symm
      have hge : m ≤ i := not_lt.mp (mem_filter.mp hi).2
      have hne_im : i ≠ m := Finset.notMem_singleton.mp hnot
      have hgt : m < i := lt_of_le_of_ne hge hne_im.symm
      simp [hxm_above i hgt]
    simpa using hrest
  have heq_top : (x m : ℝ) * y m =
      -∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < m.val), (x i : ℝ) * y i := by
    linarith [hsum, hsplit_sum]
  have hxm_ge_one : (1 : ℝ) ≤ |(x m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hxm_ne
  have hlower : |y m| ≤ |(x m : ℝ) * y m| := by
    rw [abs_mul]
    calc
      |y m| = 1 * |y m| := (one_mul _).symm
      _ ≤ |(x m : ℝ)| * |y m| := mul_le_mul_of_nonneg_right hxm_ge_one (abs_nonneg _)
  have hupper : |(x m : ℝ) * y m| ≤
      (c : ℝ) * ∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < m.val), |y i| := by
    rw [heq_top, abs_neg]
    calc
      |∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < m.val), (x i : ℝ) * y i|
        ≤ ∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < m.val), |(x i : ℝ) * y i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < m.val), (c : ℝ) * |y i| := by
        gcongr with i
        rw [abs_mul, ← Int.cast_abs]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx i) (abs_nonneg _)
      _ = (c : ℝ) * ∑ i ∈ univ.filter (fun i : Fin N ↦ i.val < m.val), |y i| :=
        (mul_sum _ _ _).symm
  linarith [hlower, hupper, hdom m.val m.isLt]

/-- Set of all bounded-coefficient subset-sum magnitudes `|∑ i, d_i w_i|` with `|d_i| ≤ c`
generated by an indexed family `w : ι → ℝ`. -/
@[expose]
def boundedCoeffSums {ι : Type u} [Fintype ι] (c : ℕ) (w : ι → ℝ) : Set ℝ :=
  {y : ℝ | ∃ d : ι → ℤ, (∀ i, |d i| ≤ (c : ℤ)) ∧ y = |∑ i, (d i : ℝ) * w i|}

/-- Zero belongs to `boundedCoeffSums c w` for every `c` and `w`. -/
@[simp]
theorem zero_mem_boundedCoeffSums {ι : Type u} [Fintype ι] (c : ℕ) (w : ι → ℝ) :
    (0 : ℝ) ∈ boundedCoeffSums c w :=
  ⟨0, fun _ ↦ by simp, by simp⟩

/-- Set of all bounded-coefficient subset-sum magnitudes `|∑ w ∈ W, d_w w|` with `|d_w| ≤ c`
generated by a finite set `W : Finset ℝ`. -/
@[expose]
def boundedCoeffFinsetSums (c : ℕ) (W : Finset ℝ) : Set ℝ :=
  {y : ℝ | ∃ d : ℝ → ℤ, (∀ w ∈ W, |d w| ≤ (c : ℤ)) ∧ y = |∑ w ∈ W, (d w : ℝ) * w|}

/-- Bounded-coefficient subset sums over the empty finset equal `{0}`. -/
@[simp]
theorem boundedCoeffFinsetSums_empty (c : ℕ) :
    boundedCoeffFinsetSums c ∅ = {0} := by
  ext y
  simp [boundedCoeffFinsetSums]

/-- Bridge between `boundedCoeffFinsetSums c W` and `boundedCoeffSums c` over the subtype `W`. -/
theorem boundedCoeffFinsetSums_eq_boundedCoeffSums (c : ℕ) (W : Finset ℝ) :
    boundedCoeffFinsetSums c W = boundedCoeffSums c (fun x : W ↦ (x : ℝ)) := by
  classical
  ext y
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun x : W ↦ d x.val, fun x ↦ hd x.val x.property, ?_⟩
    rw [Finset.sum_coe_sort W (fun w ↦ (d w : ℝ) * w)]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun w ↦ if hw : w ∈ W then d ⟨w, hw⟩ else 0, fun w hw ↦ by simp [hw, hd ⟨w, hw⟩], ?_⟩
    congr 1
    rw [← Finset.sum_attach W]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [x.property]

/-- Set of distinct binary scales `⌊log₂ y⌋` attained by positive elements `y ∈ Y`. -/
@[expose]
def dyadicScales (Y : Set ℝ) : Set ℤ :=
  {k : ℤ | ∃ y ∈ Y, 0 < y ∧ ⌊Real.logb 2 y⌋ = k}

/-- The empty set has no dyadic scales. -/
@[simp]
theorem dyadicScales_empty : dyadicScales ∅ = ∅ := by
  ext k
  simp [dyadicScales]

/-- Number of distinct binary scales `⌊log₂ y⌋` attained by positive elements `y ∈ Y`. -/
@[expose]
noncomputable def dyadicDegree (Y : Set ℝ) : ℕ :=
  (dyadicScales Y).ncard

/-- The empty set has dyadic degree `0`. -/
@[simp]
theorem dyadicDegree_empty : dyadicDegree ∅ = 0 := by
  simp [dyadicDegree]

/-- Monotonicity of `dyadicScales` with respect to set inclusion. -/
@[gcongr]
theorem dyadicScales_mono {Y₁ Y₂ : Set ℝ} (h : Y₁ ⊆ Y₂) :
    dyadicScales Y₁ ⊆ dyadicScales Y₂ :=
  fun _ ⟨y, hy, hpos, hk⟩ ↦ ⟨y, h hy, hpos, hk⟩

/-- Finiteness of `boundedCoeffSums c w` on any finite index type `ι`. -/
theorem finite_boundedCoeffSums {ι : Type u} [Fintype ι] (c : ℕ) (w : ι → ℝ) :
    (boundedCoeffSums c w).Finite := by
  let Box := ι → Finset.Icc (-(c : ℤ)) (c : ℤ)
  have hsub : boundedCoeffSums c w ⊆
      Set.range (fun b : Box ↦ |∑ i : ι, ((b i : ℤ) : ℝ) * w i|) := by
    rintro y ⟨d, hd, rfl⟩
    refine ⟨fun i ↦ ⟨d i, Finset.mem_Icc.mpr (abs_le.mp (hd i))⟩, rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Finiteness of `dyadicScales (boundedCoeffSums c w)`. -/
theorem finite_dyadicScales_boundedCoeffSums {ι : Type u} [Fintype ι] (c : ℕ) (w : ι → ℝ) :
    (dyadicScales (boundedCoeffSums c w)).Finite := by
  have hsub : dyadicScales (boundedCoeffSums c w) ⊆
      (fun y : ℝ ↦ ⌊Real.logb 2 y⌋) '' boundedCoeffSums c w := by
    rintro k ⟨y, hy, -, rfl⟩
    exact ⟨y, hy, rfl⟩
  exact ((finite_boundedCoeffSums c w).image _).subset hsub

/-- Monotonicity of `dyadicDegree` for subsets of `boundedCoeffSums c w`. -/
theorem dyadicDegree_mono_of_subset_boundedCoeffSums {ι : Type u} [Fintype ι] {c : ℕ}
    {w : ι → ℝ} {Y : Set ℝ} (hY : Y ⊆ boundedCoeffSums c w) :
    dyadicDegree Y ≤ dyadicDegree (boundedCoeffSums c w) :=
  Set.ncard_le_ncard (dyadicScales_mono hY) (finite_dyadicScales_boundedCoeffSums c w)

private lemma add_two_le_two_pow_succ (L : ℕ) : L + 2 ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [pow_succ']
    omega

open scoped Matrix.Norms.Elementwise in
/-- Siegel-lemma specialization at `N = m (⌊log₂ m⌋ + 2)`: any `ι × Fin N` integer matrix `M`
with `‖M‖_∞ ≤ c` (`c ≥ 1`, `m = card ι ≥ 1`) admits a nonzero integer kernel vector `x` with
`|x j| ≤ 4 * c`. -/
private theorem exists_kernel_vec_le_four_mul {ι : Type u} [Fintype ι] {c N : ℕ} (hc : 1 ≤ c)
    (hm : 0 < Fintype.card ι) (hN : N = Fintype.card ι * (Nat.log 2 (Fintype.card ι) + 2))
    (M : Matrix ι (Fin N) ℤ) (hM : ∀ i j, |M i j| ≤ (c : ℤ)) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ M *ᵥ x = 0 ∧ ∀ j, |x j| ≤ (4 * c : ℤ) := by
  classical
  have hmN : Fintype.card ι < N := by
    rw [hN]
    exact lt_mul_of_one_lt_right hm (by omega)
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  obtain ⟨x, hx_ne, hMx, hx_norm⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le M (by rw [hcard]; exact hmN) hm
  rw [hcard] at hx_norm
  have hM_norm : max 1 ‖M‖ ≤ (c : ℝ) := by
    refine max_le (by exact_mod_cast hc) ?_
    rw [Matrix.norm_le_iff (Nat.cast_nonneg c)]
    intro i j
    rw [Int.norm_eq_abs]
    exact_mod_cast hM i j
  set m := Fintype.card ι
  set L := Nat.log 2 m
  have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hL_le : L + 2 ≤ 2 ^ (L + 1) := add_two_le_two_pow_succ L
  have hN_le : (N : ℝ) ≤ (4 : ℝ) ^ (L + 1) := by
    have hN_nat : N ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := by
      rw [hN]
      exact Nat.mul_le_mul hm_lt.le hL_le
    have h4 : (2 ^ (L + 1) * 2 ^ (L + 1) : ℕ) = 4 ^ (L + 1) := by
      rw [← mul_pow]
      norm_num
    exact_mod_cast hN_nat.trans_eq h4
  have hc_pow : (c : ℝ) ≤ (c : ℝ) ^ (L + 1) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact le_self_pow₀ hc1 (Nat.succ_ne_zero L)
  have hprod_le : (N : ℝ) * max 1 ‖M‖ ≤ (4 * (c : ℝ)) ^ (L + 1) := by
    calc
      (N : ℝ) * max 1 ‖M‖ ≤ (4 : ℝ) ^ (L + 1) * (c : ℝ) :=
        mul_le_mul hN_le hM_norm (by positivity) (by positivity)
      _ ≤ (4 : ℝ) ^ (L + 1) * (c : ℝ) ^ (L + 1) :=
        mul_le_mul_of_nonneg_left hc_pow (by positivity)
      _ = (4 * (c : ℝ)) ^ (L + 1) := (mul_pow 4 (c : ℝ) (L + 1)).symm
  have hexp_eq : (m : ℝ) / ((N : ℝ) - m) = 1 / ((L : ℝ) + 1) := by
    have hsub : (N : ℝ) - m = (m : ℝ) * ((L : ℝ) + 1) := by
      rw [hN]
      push_cast
      ring
    rw [hsub]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm0]
  have hrpow_le : ((N : ℝ) * max 1 ‖M‖) ^ ((m : ℝ) / ((N : ℝ) - m)) ≤ 4 * (c : ℝ) := by
    rw [hexp_eq]
    calc
      ((N : ℝ) * max 1 ‖M‖) ^ (1 / ((L : ℝ) + 1))
        ≤ ((4 * (c : ℝ)) ^ (L + 1)) ^ (1 / ((L : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hprod_le (by positivity)
      _ = 4 * (c : ℝ) := by
        rw [← Real.rpow_natCast (4 * (c : ℝ)) (L + 1), ← Real.rpow_mul (by positivity)]
        have hL0 : ((L : ℝ) + 1) ≠ 0 := by positivity
        have hmul : ((L + 1 : ℕ) : ℝ) * (1 / ((L : ℝ) + 1)) = 1 := by
          push_cast; exact mul_one_div_cancel hL0
        rw [hmul, Real.rpow_one]
  refine ⟨x, hx_ne, hMx, fun j ↦ ?_⟩
  have hxj : ‖x j‖ ≤ 4 * (c : ℝ) :=
    (norm_le_pi_norm x j).trans (hx_norm.trans hrpow_le)
  rw [Int.norm_eq_abs] at hxj
  exact_mod_cast hxj

/-- **Explicit dyadic-degree bound for indexed bounded-coefficient subset sums**: for any finite
index type `ι` of cardinality `m = Fintype.card ι` and integer bound `1 ≤ c`, the number of
distinct dyadic scales in `boundedCoeffSums c w` is at most
`dyadicScaleGap (4 * c) * (m * (Nat.log 2 m + 2))`. -/
theorem dyadicDegree_boundedCoeffSums_le {ι : Type u} [Fintype ι] {c : ℕ} (hc : 1 ≤ c)
    (w : ι → ℝ) :
    dyadicDegree (boundedCoeffSums c w) ≤
      dyadicScaleGap (4 * c) * (Fintype.card ι * (Nat.log 2 (Fintype.card ι) + 2)) := by
  classical
  set m := Fintype.card ι
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm0
    have hemp : dyadicScales (boundedCoeffSums c w) = ∅ := by
      ext k
      simp only [dyadicScales, boundedCoeffSums, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨y, ⟨d, -, rfl⟩, hy_pos, -⟩
      simp at hy_pos
    simp [dyadicDegree, hemp]
  · set D := dyadicScaleGap (4 * c)
    set N := m * (Nat.log 2 m + 2)
    have hfin := finite_dyadicScales_boundedCoeffSums c w
    set S := hfin.toFinset
    have hdeg : dyadicDegree (boundedCoeffSums c w) = S.card := by
      unfold dyadicDegree
      exact Set.ncard_eq_toFinset_card _ hfin
    rw [hdeg]
    by_contra hgt
    push Not at hgt
    -- `S.card ≥ D * N + 1`, so picking indices `D * j` for `j : Fin N` stays in `Fin S.card`.
    have hD_pos : 0 < D := dyadicScaleGap_pos (4 * c)
    let emb := S.orderEmbOfFin rfl
    have hin_bounds : ∀ j : Fin N, D * j.val < S.card := by
      intro j
      have hj : j.val + 1 ≤ N := j.isLt
      have hmul : D * (j.val + 1) ≤ D * N := Nat.mul_le_mul_left D hj
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hmem_S : ∀ j : Fin N, emb ⟨D * j.val,
      hin_bounds j⟩ ∈ dyadicScales (boundedCoeffSums c w) :=
      fun j ↦ hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem S rfl _)
    choose y hy_mem hy_pos hy_scale using hmem_S
    have hex_signed : ∀ j : Fin N, ∃ d : ι → ℤ,
        (∀ i, |d i| ≤ (c : ℤ)) ∧ y j = ∑ i, (d i : ℝ) * w i := by
      intro j
      obtain ⟨d, hd, hyeq⟩ := hy_mem j
      rcases le_or_gt 0 (∑ i, (d i : ℝ) * w i) with hnonneg | hneg
      · exact ⟨d, hd, hyeq.trans (abs_of_nonneg hnonneg)⟩
      · refine ⟨fun i ↦ -d i, fun i ↦ by simpa using hd i, ?_⟩
        rw [hyeq, abs_of_neg hneg]
        simp [neg_mul, sum_neg_distrib]
    choose d hd_bound hy_eq using hex_signed
    -- Check `dyadicScaleGap (4 * c)` separation of consecutive `y j`.
    have hstep_strict : ∀ (k : ℕ) (a b : Fin S.card), a.val + k = b.val →
        emb a + (k : ℤ) ≤ emb b := by
      intro k
      induction k with
      | zero =>
        intro a b hab
        have heq : a = b := Fin.ext (by omega)
        subst heq
        simp
      | succ k ihk =>
        intro a b hab
        have hmid_lt : a.val + k < S.card := by omega
        let mid : Fin S.card := ⟨a.val + k, hmid_lt⟩
        have h1 : emb a + (k : ℤ) ≤ emb mid := ihk a mid rfl
        have h2 : emb mid < emb b := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        omega
    have hgap_y : ∀ j₁ j₂ : Fin N, j₁.val + 1 = j₂.val →
        ⌊Real.logb 2 |y j₁|⌋ + (D : ℤ) ≤ ⌊Real.logb 2 |y j₂|⌋ := by
      intro j₁ j₂ hj
      rw [abs_of_pos (hy_pos j₁), abs_of_pos (hy_pos j₂), hy_scale j₁, hy_scale j₂]
      refine hstep_strict D ⟨D * j₁.val, hin_bounds j₁⟩ ⟨D * j₂.val, hin_bounds j₂⟩ ?_
      change D * j₁.val + D = D * j₂.val
      rw [← hj, Nat.mul_add, Nat.mul_one]
    have hindep : IsBoundedIntLinearIndependent (4 * c) y :=
      isBoundedIntLinearIndependent_of_dyadic_gap (by omega) (fun j ↦ (hy_pos j).ne') hgap_y
    -- Apply Siegel's lemma to `M i j = d j i`.
    let M : Matrix ι (Fin N) ℤ := Matrix.of fun i j ↦ d j i
    obtain ⟨x, hx_ne, hMx, hx_bound⟩ :=
      exists_kernel_vec_le_four_mul hc hm_pos rfl M (fun i j ↦ hd_bound j i)
    have hrel : ∑ j : Fin N, (x j : ℝ) * y j = 0 := by
      calc
        ∑ j : Fin N, (x j : ℝ) * y j
          = ∑ j : Fin N, (x j : ℝ) * ∑ i : ι, (d j i : ℝ) * w i := by
            refine sum_congr rfl fun j _ ↦ by rw [hy_eq j]
        _ = ∑ i : ι, w i * ∑ j : Fin N, (d j i : ℝ) * (x j : ℝ) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by
          refine sum_eq_zero fun i _ ↦ ?_
          have hrow : (M *ᵥ x) i = 0 := congr_fun hMx i
          have hrow_real : ∑ j : Fin N, (d j i : ℝ) * (x j : ℝ) = 0 := by
            simpa only [M, mulVec, dotProduct, of_apply, Int.cast_sum, Int.cast_mul,
              Int.cast_zero] using congr_arg (Int.cast : ℤ → ℝ) hrow
          rw [hrow_real, mul_zero]
    exact hx_ne (hindep x hx_bound hrel)

/-- **Combinatorial dyadic-degree bound for finite sets `W ⊆ ℝ`** (`O(|W| log |W|)`): for any
positive integer bound `c`, there exists a constant `C > 0` depending only on `c` such that
for every finite set `W : Finset ℝ` with `2 ≤ W.card`,
`dyadicDegree (boundedCoeffFinsetSums c W) ≤ C * (W.card * Real.log W.card)`. -/
theorem exists_const_dyadicDegree_boundedCoeffFinsetSums_le {c : ℕ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Finset ℝ, 2 ≤ W.card →
      (dyadicDegree (boundedCoeffFinsetSums c W) : ℝ) ≤
        C * ((W.card : ℝ) * Real.log (W.card : ℝ)) := by
  let D := dyadicScaleGap (4 * c)
  refine ⟨(3 * (D : ℝ)) / Real.log 2 + 1, by positivity, fun W hW ↦ ?_⟩
  rw [boundedCoeffFinsetSums_eq_boundedCoeffSums]
  have hcard : Fintype.card W = W.card := Fintype.card_coe W
  have hbase := dyadicDegree_boundedCoeffSums_le hc (fun x : W ↦ (x : ℝ))
  rw [hcard] at hbase
  set m := W.card
  have hm_log_pos : 1 ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hW)
  have hL2 : Nat.log 2 m + 2 ≤ 3 * Nat.log 2 m := by omega
  have hnat : dyadicDegree (boundedCoeffSums c (fun x : W ↦ (x : ℝ))) ≤
      3 * D * m * Nat.log 2 m := by
    calc
      dyadicDegree (boundedCoeffSums c (fun x : W ↦ (x : ℝ)))
        ≤ D * (m * (Nat.log 2 m + 2)) := hbase
      _ ≤ D * (m * (3 * Nat.log 2 m)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left m hL2)
      _ = 3 * D * m * Nat.log 2 m := by ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_le : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hlog_nat : (Nat.log 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hW)
  calc
    (dyadicDegree (boundedCoeffSums c (fun x : W ↦ (x : ℝ))) : ℝ)
      ≤ ((3 * D * m * Nat.log 2 m : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 3 * (D : ℝ) * (m : ℝ) * (Nat.log 2 m : ℝ) := by push_cast; ring
    _ ≤ 3 * (D : ℝ) * (m : ℝ) * (Real.log (m : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog_nat (by positivity)
    _ = ((3 * (D : ℝ)) / Real.log 2) * ((m : ℝ) * Real.log (m : ℝ)) := by ring
    _ ≤ ((3 * (D : ℝ)) / Real.log 2 + 1) * ((m : ℝ) * Real.log (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private example :
    IsBoundedIntLinearIndependent 1 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 16) := by
  refine isBoundedIntLinearIndependent_of_dyadic_gap le_rfl (fun i ↦ by fin_cases i <;> norm_num) ?_
  intro i j hij
  fin_cases i <;> fin_cases j
  · simp at hij
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, abs_one, Real.logb_one, Int.floor_zero,
      zero_add, Fin.mk_one, one_ne_zero]
    have h16 : Real.logb 2 |(16 : ℝ)| = 4 := by
      rw [abs_of_pos (by norm_num)]
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h16]
    norm_num [dyadicScaleGap]
  · simp at hij
  · simp at hij

end PaperLib.AdditiveCombinatorics
