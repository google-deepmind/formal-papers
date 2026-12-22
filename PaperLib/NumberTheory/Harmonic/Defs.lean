module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# Generalized Harmonic Numbers, Power-Sum Partitions, and Faulhaber Polynomials

This module establishes finite power-sum partition decompositions over finite index types and
develops generalized harmonic numbers $H_{p,s} = \sum_{k=1}^p k^{-s}$ and odd generalized harmonic
numbers $h_{p,s} = \sum_{k=1}^p (2k - 1)^{-s}$ for real exponents $s \in \mathbb{R}$, following:
* diagonal, off-diagonal, ordered-triangular, linear-quadratic, and cubic partition decompositions
  of finite sums;
* generalized harmonic numbers $H_{p,s}$ (`Harmonic.genHarmonic`), classical specialization
  $H_{p,1} = H_p$, closed-form Faulhaber polynomial evaluations at $s = -q$ for
  $q \in \{0, 1, 2, 3, 4\}$, and square decompositions of $H_{p,s}^2$;
* odd generalized harmonic numbers $h_{p,s}$ (`Harmonic.oddHarmonic`), positivity, monotonicity,
  and dyadic parity relations connecting $H_{2p,s}$, $H_{2p+1,s}$, and $H_{2p-1,s}$ to $h_{p,s}$
  and $H_{p,s}$;
* logarithmic upper bounds $H_{p,1} \le 1 + \log p$ and $h_{p,1} \le 1 + \frac{1}{2}\log(2p - 1)$
  for $p \ge 1$, the fractional-power majorant $H_{p,s} \le \frac{p^{1-s}}{1 - s}$ for
  $0 < s < 1$, and summability of harmonic and odd-harmonic Dirichlet series under $m \ge 2$ and
  $m + s > 2$.

## Main declarations

- `Finset.sq_sum_eq_sum_sq_add_sum_ne`, `Finset.sum_filter_ne_eq_two_mul_sum_filter_lt`,
  `Finset.sq_sum_eq_sum_sq_add_two_mul_sum_lt`, `Finset.sum_mul_sum_sq_eq`, `Finset.cube_sum_eq`:
  finite power-sum partition decompositions
- `Harmonic.genHarmonic`, `Harmonic.genHarmonic_one`, `Harmonic.genHarmonic_neg_nat`,
  `Harmonic.genHarmonic_neg_one`, `Harmonic.genHarmonic_neg_two`, `Harmonic.genHarmonic_neg_three`,
  `Harmonic.genHarmonic_neg_four_factored`, `Harmonic.genHarmonic_neg_four`: generalized harmonic
  numbers $H_{p,s}$, classical specialization $H_{p,1} = H_p$, and Faulhaber evaluations
- `Harmonic.genHarmonic_sq_eq`, `Harmonic.genHarmonic_sq_eq_add_two_mul_sum_lt`: off-diagonal and
  ordered-triangular square decompositions of $H_{p,s}^2$
- `Harmonic.oddHarmonic`, `Harmonic.genHarmonic_two_mul`, `Harmonic.genHarmonic_two_mul_add_one`,
  `Harmonic.genHarmonic_two_mul_sub_one`: odd generalized harmonic numbers $h_{p,s}$ and dyadic
  parity decompositions
- `Harmonic.genHarmonic_one_le_one_add_log`, `Harmonic.oddHarmonic_one_le_one_add_half_log`,
  `Harmonic.summable_genHarmonic_div_pow_of_lt`, `Harmonic.summable_oddHarmonic_div_pow_of_lt`,
  `Harmonic.summable_genHarmonic_div_odd_pow_of_lt`,
  `Harmonic.summable_oddHarmonic_div_odd_pow_of_lt`: logarithmic bounds and Dirichlet summability
-/

@[expose] public section

/-! ### Finite Power-Sum Partition Identities -/

namespace Finset

section AddCommMonoid

variable {ι R : Type*} [Fintype ι] [AddCommMonoid R]

/-- For a finite index type `ι`, an additive commutative monoid `R`, an index `i : ι`, and a family
`g : ι → R`, the total sum `∑ j, g j` splits into `g i` plus the sum over indices `j ≠ i`. -/
lemma sum_univ_eq_add_sum_filter_ne [DecidableEq ι] (i : ι) (g : ι → R) :
    (∑ j : ι, g j) = g i + ∑ j ∈ univ.filter (· ≠ i), g j := by
  rw [filter_ne', ← add_sum_erase _ _ (mem_univ i)]

private lemma sum_univ_eq_add_add_sum_filter_ne [DecidableEq ι] {i j : ι} (hij : j ≠ i)
    (g : ι → R) :
    (∑ k : ι, g k) = g i + g j + ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), g k := by
  rw [sum_univ_eq_add_sum_filter_ne i g,
    ← add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ j, hij⟩), ← add_assoc]
  exact congrArg (g i + g j + ·) (sum_congr (by ext k; simp [and_comm]) fun _ _ ↦ rfl)

private lemma sum_filter_ne_comm [DecidableEq ι] (f : ι → ι → R) :
    (∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), f i j) =
      ∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), f j i := by
  simp_rw [sum_filter]; rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ if_congr ne_comm rfl rfl

/-- For a linearly ordered finite index type `ι`, an additive commutative monoid `R`, and an
off-diagonally symmetric binary family `f : ι → ι → R`, the off-diagonal double sum
`∑ i, ∑ j ≠ i, f i j` equals `2 • ∑ i, ∑ j < i, f i j`. -/
theorem sum_filter_ne_eq_two_mul_sum_filter_lt [LinearOrder ι] {f : ι → ι → R}
    (hf : ∀ i j, j ≠ i → f i j = f j i) :
    (∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), f i j) =
      2 • ∑ i : ι, ∑ j ∈ univ.filter (· < i), f i j := by
  have h_split (i : ι) :
      (∑ j ∈ univ.filter (· ≠ i), f i j) =
        (∑ j ∈ univ.filter (· < i), f i j) + ∑ j ∈ univ.filter (i < ·), f i j := by
    have h_union : univ.filter (· ≠ i) = univ.filter (· < i) ∪ univ.filter (i < ·) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union, ne_iff_lt_or_gt]
    rw [h_union, sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
  simp_rw [h_split]; rw [sum_add_distrib, two_nsmul]; congr 1
  simp_rw [sum_filter]; rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · exact hf j i hji.ne'
  · rfl

end AddCommMonoid

section Semiring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- For a finite index type `ι`, a semiring `R`, and a family `v : ι → R`, the square of the finite
sum decomposes into diagonal squares and off-diagonal products:
`(∑ i, v i) ^ 2 = ∑ i, (v i) ^ 2 + ∑ i, ∑ j ≠ i, v i * v j`. -/
theorem sq_sum_eq_sum_sq_add_sum_ne (v : ι → R) :
    (∑ i : ι, v i) ^ 2 =
      (∑ i : ι, (v i) ^ 2) + ∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), v i * v j := by
  rw [sq, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [sum_univ_eq_add_sum_filter_ne i v, mul_add, ← sq, mul_sum]

/-- For a finite index type `ι`, a semiring `R`, and a family `v : ι → R`, the product of the
linear and quadratic sums decomposes into diagonal cubes and off-diagonal linear-quadratic products:
`(∑ i, v i) * (∑ k, (v k) ^ 2) = ∑ k, (v k) ^ 3 + ∑ i, ∑ j ≠ i, v i * (v j) ^ 2`. -/
theorem sum_mul_sum_sq_eq (v : ι → R) :
    (∑ i : ι, v i) * (∑ k : ι, (v k) ^ 2) =
      (∑ k : ι, (v k) ^ 3) + ∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), v i * (v j) ^ 2 := by
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by
    rw [sum_univ_eq_add_sum_filter_ne i (fun k ↦ (v k) ^ 2), mul_add, ← pow_succ', mul_sum]

end Semiring

section CommSemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- For a linearly ordered finite index type `ι`, a commutative semiring `R`, and a family
`v : ι → R`, the square of the finite sum decomposes into diagonal squares and twice the strictly
lower-triangular sum: `(∑ i, v i) ^ 2 = ∑ i, (v i) ^ 2 + 2 * ∑ i, ∑ j < i, v i * v j`. -/
theorem sq_sum_eq_sum_sq_add_two_mul_sum_lt [LinearOrder ι] (v : ι → R) :
    (∑ i : ι, v i) ^ 2 =
      (∑ i : ι, (v i) ^ 2) + 2 * ∑ i : ι, ∑ j ∈ univ.filter (· < i), v i * v j := by
  rw [sq_sum_eq_sum_sq_add_sum_ne,
    sum_filter_ne_eq_two_mul_sum_filter_lt (fun i j _ ↦ mul_comm (v i) (v j)), nsmul_eq_mul,
    Nat.cast_ofNat]

/-- For a finite index type `ι`, a commutative semiring `R`, and a family `v : ι → R`, the cube of
the finite sum decomposes into diagonal cubes, three times the off-diagonal quadratic-linear sum,
and the sum of pairwise-distinct triple products. -/
theorem cube_sum_eq [DecidableEq ι] (v : ι → R) :
    (∑ i : ι, v i) ^ 3 =
      (∑ i : ι, (v i) ^ 3) +
        3 * (∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), (v i) ^ 2 * v j) +
        ∑ i : ι, ∑ j ∈ univ.filter (· ≠ i),
          ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), v i * v j * v k := by
  have h_pow3 : (∑ i : ι, v i) ^ 3 = (∑ k : ι, v k) * (∑ i : ι, v i) ^ 2 := by ring
  have h_swap :
      (∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), v i * (v j) ^ 2) =
        ∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), (v i) ^ 2 * v j := by
    rw [sum_filter_ne_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h_pow3, sq_sum_eq_sum_sq_add_sum_ne, mul_add, sum_mul_sum_sq_eq, h_swap]
  have h_inner (i : ι) :
      (∑ j ∈ univ.filter (· ≠ i), v i * v j) * (∑ k : ι, v k) =
        (∑ j ∈ univ.filter (· ≠ i), (v i) ^ 2 * v j) +
        (∑ j ∈ univ.filter (· ≠ i), v i * (v j) ^ 2) +
        ∑ j ∈ univ.filter (· ≠ i),
          ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), v i * v j * v k := by
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [sum_univ_eq_add_add_sum_filter_ne (mem_filter.mp hj).2 v, mul_add, mul_add, mul_sum]; ring
  have h_triple :
      (∑ k : ι, v k) * (∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), v i * v j) =
        2 * (∑ i : ι, ∑ j ∈ univ.filter (· ≠ i), (v i) ^ 2 * v j) +
          ∑ i : ι, ∑ j ∈ univ.filter (· ≠ i),
            ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), v i * v j * v k := by
    rw [mul_comm, sum_mul]; simp_rw [h_inner]
    rw [sum_add_distrib, sum_add_distrib, h_swap, ← two_mul]
  rw [h_triple]; ring

end CommSemiring

end Finset

/-! ### Generalized and Odd Generalized Harmonic Numbers -/

namespace Harmonic

open Finset

/-- For $p \in \mathbb{N}$ and $s \in \mathbb{R}$, the generalized harmonic number $H_{p,s}$ is the
finite sum $\sum_{k=1}^p k^{-s}$. -/
noncomputable def genHarmonic (p : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Icc 1 p, (k : ℝ) ^ (-s)

/-- Unfolding equation for `genHarmonic`. -/
lemma genHarmonic_def (p : ℕ) (s : ℝ) : genHarmonic p s = ∑ k ∈ Icc 1 p, (k : ℝ) ^ (-s) := rfl

/-- At $p = 0$, $H_{0,s} = 0$ for every $s \in \mathbb{R}$. -/
@[simp, grind =]
lemma genHarmonic_zero_left (s : ℝ) : genHarmonic 0 s = 0 := by simp [genHarmonic_def]

/-- Step recursion $H_{p+1,s} = H_{p,s} + (p + 1)^{-s}$ for $p \in \mathbb{N}$ and
$s \in \mathbb{R}$. -/
lemma genHarmonic_succ (p : ℕ) (s : ℝ) :
    genHarmonic (p + 1) s = genHarmonic p s + ((p + 1 : ℕ) : ℝ) ^ (-s) :=
  sum_Icc_succ_top (Nat.succ_pos p) (fun k ↦ (k : ℝ) ^ (-s))

/-- Reindexed `Finset.range` form $H_{p,s} = \sum_{k=0}^{p-1} (k + 1)^{-s}$. -/
lemma genHarmonic_eq_sum_range (p : ℕ) (s : ℝ) :
    genHarmonic p s = ∑ k ∈ range p, ((k : ℝ) + 1) ^ (-s) := by
  induction p with
  | zero => simp
  | succ p ih => simp [genHarmonic_succ, sum_range_succ, add_comm, ih]

/-- At $s = 1$, $H_{p,1}$ coincides with the classical harmonic number $\sum_{k=1}^p k^{-1}$. -/
@[simp, grind =]
theorem genHarmonic_one (p : ℕ) : genHarmonic p 1 = (harmonic p : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [genHarmonic_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]

/-- At $p = 1$, $H_{1,s} = 1$ for every $s \in \mathbb{R}$. -/
@[simp, grind =]
lemma genHarmonic_one_left (s : ℝ) : genHarmonic 1 s = 1 := by
  rw [genHarmonic_succ 0 s, genHarmonic_zero_left]; norm_num

/-! ### Faulhaber Polynomial Evaluations -/

/-- For all $p, q \in \mathbb{N}$, $H_{p,-q} = \sum_{k=1}^p k^q$. -/
theorem genHarmonic_neg_nat (p q : ℕ) :
    genHarmonic p (-(q : ℝ)) = ∑ k ∈ Icc 1 p, (k : ℝ) ^ q := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [genHarmonic_succ, ih, sum_Icc_succ_top (Nat.succ_pos p), neg_neg, Real.rpow_natCast]

/-- At $s = 0$, $H_{p,0} = p$ for every $p \in \mathbb{N}$. -/
@[simp, grind =]
theorem genHarmonic_zero (p : ℕ) : genHarmonic p 0 = (p : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih => simp [genHarmonic_succ, ih]

/-- For every $p \in \mathbb{N}$, $H_{p,-1} = \frac{p(p + 1)}{2}$. -/
theorem genHarmonic_neg_one (p : ℕ) :
    genHarmonic p (-1 : ℝ) = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih => rw [genHarmonic_succ, ih, neg_neg, Real.rpow_one]; push_cast; ring

/-- For every $p \in \mathbb{N}$, $H_{p,-2} = \frac{p(p + 1)(2p + 1)}{6}$. -/
theorem genHarmonic_neg_two (p : ℕ) :
    genHarmonic p (-2 : ℝ) = (p : ℝ) * ((p : ℝ) + 1) * (2 * (p : ℝ) + 1) / 6 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h2 : (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    rw [genHarmonic_succ, ih, h2, Real.rpow_natCast]; push_cast; ring

/-- For every $p \in \mathbb{N}$, $H_{p,-3} = \frac{p^2(p + 1)^2}{4}$. -/
theorem genHarmonic_neg_three (p : ℕ) :
    genHarmonic p (-3 : ℝ) = (p : ℝ) ^ 2 * ((p : ℝ) + 1) ^ 2 / 4 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h3 : (-(-3 : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
    rw [genHarmonic_succ, ih, h3, Real.rpow_natCast]; push_cast; ring

/-- For every $p \in \mathbb{N}$, $H_{p,-4} = \frac{p(p + 1)(2p + 1)(3p^2 + 3p - 1)}{30}$. -/
theorem genHarmonic_neg_four_factored (p : ℕ) :
    genHarmonic p (-4 : ℝ) =
      (p : ℝ) * ((p : ℝ) + 1) * (2 * (p : ℝ) + 1) *
        (3 * (p : ℝ) ^ 2 + 3 * (p : ℝ) - 1) / 30 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h4 : (-(-4 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
    rw [genHarmonic_succ, ih, h4, Real.rpow_natCast]; push_cast; ring

/-- For every $p \in \mathbb{N}$, $H_{p,-4} = \frac{p(p + 1)(6p^3 + 9p^2 + p - 1)}{30}$. -/
theorem genHarmonic_neg_four (p : ℕ) :
    genHarmonic p (-4 : ℝ) =
      (p : ℝ) * ((p : ℝ) + 1) * (6 * (p : ℝ) ^ 3 + 9 * (p : ℝ) ^ 2 + (p : ℝ) - 1) / 30 := by
  rw [genHarmonic_neg_four_factored]; ring

/-! ### Square Decompositions of Generalized Harmonic Numbers -/

private lemma sq_sum_Icc_diag_eq_genHarmonic (p : ℕ) (s : ℝ) :
    (∑ k : Icc 1 p, (((k : ℕ) : ℝ) ^ (-s)) ^ 2) = genHarmonic p (2 * s) := by
  rw [genHarmonic_def, ← sum_coe_sort (Icc 1 p)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sq, ← Real.rpow_add (Nat.cast_pos.mpr (mem_Icc.mp k.property).1)]; ring_nf

/-- Off-diagonal square decomposition
$H_{p,s}^2 = H_{p,2s} + \sum_{k=1}^p \sum_{j \in \{1, \dots, p\} \setminus \{k\}} (k j)^{-s}$. -/
theorem genHarmonic_sq_eq (p : ℕ) (s : ℝ) :
    (genHarmonic p s) ^ 2 =
      genHarmonic p (2 * s) +
        ∑ k ∈ Icc 1 p, ∑ j ∈ (Icc 1 p).filter (· ≠ k), ((k * j : ℕ) : ℝ) ^ (-s) := by
  rw [genHarmonic_def, ← sum_coe_sort (Icc 1 p), sq_sum_eq_sum_sq_add_sum_ne,
    sq_sum_Icc_diag_eq_genHarmonic]; congr 1
  rw [← sum_coe_sort (Icc 1 p)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hmap : (univ.filter (· ≠ k)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (Icc 1 p).filter (· ≠ (k : ℕ)) := by
    ext j; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨⟨a, ha⟩, hne, rfl⟩; exact ⟨ha, Subtype.coe_ne_coe.mpr hne⟩,
      fun ⟨hj, hne⟩ ↦ ⟨⟨j, hj⟩, Subtype.coe_ne_coe.mp hne, rfl⟩⟩
  rw [← hmap, sum_map]
  exact sum_congr rfl fun j _ ↦ by
    simp only [Function.Embedding.coeFn_mk, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- Strictly lower-triangular square decomposition
$H_{p,s}^2 = H_{p,2s} + 2 \sum_{k=1}^p \sum_{1 \le j < k} (k j)^{-s}$. -/
theorem genHarmonic_sq_eq_add_two_mul_sum_lt (p : ℕ) (s : ℝ) :
    (genHarmonic p s) ^ 2 =
      genHarmonic p (2 * s) +
        2 * ∑ k ∈ Icc 1 p, ∑ j ∈ (Icc 1 p).filter (· < k), ((k * j : ℕ) : ℝ) ^ (-s) := by
  rw [genHarmonic_def, ← sum_coe_sort (Icc 1 p), sq_sum_eq_sum_sq_add_two_mul_sum_lt,
    sq_sum_Icc_diag_eq_genHarmonic]; congr 2
  rw [← sum_coe_sort (Icc 1 p)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hmap : (univ.filter (· < k)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (Icc 1 p).filter (· < (k : ℕ)) := by
    ext j; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨⟨a, ha⟩, hlt, rfl⟩; exact ⟨ha, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨⟨j, hj⟩, hlt, rfl⟩⟩
  rw [← hmap, sum_map]
  exact sum_congr rfl fun j _ ↦ by
    simp only [Function.Embedding.coeFn_mk, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-! ### Odd Generalized Harmonic Numbers -/

/-- For $p \in \mathbb{N}$ and $s \in \mathbb{R}$, the odd generalized harmonic number $h_{p,s}$ is
the finite sum $\sum_{k=1}^p (2k - 1)^{-s}$. -/
noncomputable def oddHarmonic (p : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Icc 1 p, (2 * (k : ℝ) - 1) ^ (-s)

/-- Unfolding equation for `oddHarmonic`. -/
lemma oddHarmonic_def (p : ℕ) (s : ℝ) :
    oddHarmonic p s = ∑ k ∈ Icc 1 p, (2 * (k : ℝ) - 1) ^ (-s) := rfl

/-- At $p = 0$, $h_{0,s} = 0$ for every $s \in \mathbb{R}$. -/
@[simp, grind =]
lemma oddHarmonic_zero_left (s : ℝ) : oddHarmonic 0 s = 0 := by simp [oddHarmonic_def]

/-- Step recursion $h_{p+1,s} = h_{p,s} + (2p + 1)^{-s}$ for $p \in \mathbb{N}$ and
$s \in \mathbb{R}$. -/
lemma oddHarmonic_succ (p : ℕ) (s : ℝ) :
    oddHarmonic (p + 1) s = oddHarmonic p s + (2 * (p : ℝ) + 1) ^ (-s) := by
  rw [oddHarmonic_def, sum_Icc_succ_top (Nat.succ_pos p), ← oddHarmonic_def]
  congr 2; push_cast; ring

/-- Reindexed `Finset.range` form $h_{p,s} = \sum_{k=0}^{p-1} (2k + 1)^{-s}$. -/
lemma oddHarmonic_eq_sum_range (p : ℕ) (s : ℝ) :
    oddHarmonic p s = ∑ k ∈ range p, (2 * (k : ℝ) + 1) ^ (-s) := by
  induction p with
  | zero => simp
  | succ p ih => simp [oddHarmonic_succ, sum_range_succ, ih]

/-- At $p = 1$, $h_{1,s} = 1$ for every $s \in \mathbb{R}$. -/
@[simp, grind =]
lemma oddHarmonic_one_left (s : ℝ) : oddHarmonic 1 s = 1 := by
  rw [oddHarmonic_succ 0 s, oddHarmonic_zero_left]; norm_num

/-- At $s = 0$, $h_{p,0} = p$ for every $p \in \mathbb{N}$. -/
@[simp, grind =]
lemma oddHarmonic_zero_right (p : ℕ) : oddHarmonic p 0 = (p : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih => simp [oddHarmonic_succ, ih]

/-- For all $p, n \in \mathbb{N}$, $h_{p,n} = \sum_{k=1}^p \frac{1}{(2k - 1)^n}$. -/
theorem oddHarmonic_natCast (p n : ℕ) :
    oddHarmonic p (n : ℝ) = ∑ k ∈ Icc 1 p, 1 / (2 * (k : ℝ) - 1) ^ n := by
  rw [oddHarmonic_def]
  exact sum_congr rfl fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (mem_Icc.mp hk).1
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, one_div]

/-- Reindexed `Finset.range` form $h_{p,n} = \sum_{k=0}^{p-1} \frac{1}{(2k + 1)^n}$. -/
lemma oddHarmonic_natCast_eq_sum_range (p n : ℕ) :
    oddHarmonic p (n : ℝ) = ∑ k ∈ range p, 1 / (2 * (k : ℝ) + 1) ^ n := by
  rw [oddHarmonic_eq_sum_range]
  exact sum_congr rfl fun k _ ↦ by rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]

/-- For all $p, n \in \mathbb{N}$, $H_{p,n} = \sum_{k=1}^p \frac{1}{k^n}$. -/
theorem genHarmonic_natCast (p n : ℕ) :
    genHarmonic p (n : ℝ) = ∑ k ∈ Icc 1 p, 1 / (k : ℝ) ^ n := by
  rw [genHarmonic_def]
  exact sum_congr rfl fun k _ ↦ by
    rw [Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_natCast, one_div]

/-- Reindexed `Finset.range` form $H_{p,n} = \sum_{k=0}^{p-1} \frac{1}{(k + 1)^n}$. -/
lemma genHarmonic_natCast_eq_sum_range (p n : ℕ) :
    genHarmonic p (n : ℝ) = ∑ k ∈ range p, 1 / ((k : ℝ) + 1) ^ n := by
  rw [genHarmonic_eq_sum_range]
  exact sum_congr rfl fun k _ ↦ by rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]

/-! ### Positivity, Monotonicity, and Dyadic Parity -/

/-- For every $p \in \mathbb{N}$ and $s \in \mathbb{R}$, $0 \le H_{p,s}$. -/
theorem genHarmonic_nonneg (p : ℕ) (s : ℝ) : 0 ≤ genHarmonic p s := by
  rw [genHarmonic_eq_sum_range]; exact sum_nonneg fun k _ ↦ by positivity

/-- For every $p \in \mathbb{N}$ and $s \in \mathbb{R}$, $0 \le h_{p,s}$. -/
theorem oddHarmonic_nonneg (p : ℕ) (s : ℝ) : 0 ≤ oddHarmonic p s := by
  rw [oddHarmonic_eq_sum_range]; exact sum_nonneg fun k _ ↦ by positivity

/-- For every natural number $p \ge 1$ and every $s \in \mathbb{R}$, $0 < H_{p,s}$. -/
theorem genHarmonic_pos {p : ℕ} (hp : 1 ≤ p) (s : ℝ) : 0 < genHarmonic p s := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp; rw [genHarmonic_succ]
  exact add_pos_of_nonneg_of_pos (genHarmonic_nonneg q s) (by positivity)

/-- For every natural number $p \ge 1$ and every $s \in \mathbb{R}$, $0 < h_{p,s}$. -/
theorem oddHarmonic_pos {p : ℕ} (hp : 1 ≤ p) (s : ℝ) : 0 < oddHarmonic p s := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp; rw [oddHarmonic_succ]
  exact add_pos_of_nonneg_of_pos (oddHarmonic_nonneg q s) (by positivity)

/-- For all $p, q \in \mathbb{N}$ with $p \le q$ and every $s \in \mathbb{R}$,
$H_{p,s} \le H_{q,s}$. -/
theorem genHarmonic_mono_left {p q : ℕ} (hpq : p ≤ q) (s : ℝ) :
    genHarmonic p s ≤ genHarmonic q s := by
  rw [genHarmonic_eq_sum_range, genHarmonic_eq_sum_range]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hpq) fun _ _ _ ↦ by positivity

/-- For all $p, q \in \mathbb{N}$ with $p \le q$ and every $s \in \mathbb{R}$,
$h_{p,s} \le h_{q,s}$. -/
theorem oddHarmonic_mono_left {p q : ℕ} (hpq : p ≤ q) (s : ℝ) :
    oddHarmonic p s ≤ oddHarmonic q s := by
  rw [oddHarmonic_eq_sum_range, oddHarmonic_eq_sum_range]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hpq) fun _ _ _ ↦ by positivity

/-- For every $p \in \mathbb{N}$ and all $s, t \in \mathbb{R}$ with $s \le t$,
$H_{p,t} \le H_{p,s}$. -/
theorem genHarmonic_anti_right (p : ℕ) {s t : ℝ} (hst : s ≤ t) :
    genHarmonic p t ≤ genHarmonic p s := by
  rw [genHarmonic_eq_sum_range, genHarmonic_eq_sum_range]
  exact sum_le_sum fun k _ ↦ Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (neg_le_neg hst)

/-- For every $p \in \mathbb{N}$ and all $s, t \in \mathbb{R}$ with $s \le t$,
$h_{p,t} \le h_{p,s}$. -/
theorem oddHarmonic_anti_right (p : ℕ) {s t : ℝ} (hst : s ≤ t) :
    oddHarmonic p t ≤ oddHarmonic p s := by
  rw [oddHarmonic_eq_sum_range, oddHarmonic_eq_sum_range]
  exact sum_le_sum fun k _ ↦ Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (neg_le_neg hst)

/-- For every $p \in \mathbb{N}$ and real number $s \ge 0$, $h_{p,s} \le H_{p,s}$. -/
theorem oddHarmonic_le_genHarmonic (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    oddHarmonic p s ≤ genHarmonic p s := by
  rw [oddHarmonic_eq_sum_range, genHarmonic_eq_sum_range]
  exact sum_le_sum fun k _ ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (neg_nonpos.mpr hs)

/-- Even-index dyadic parity relation $H_{2p,s} = h_{p,s} + 2^{-s} H_{p,s}$. -/
theorem genHarmonic_two_mul (p : ℕ) (s : ℝ) :
    genHarmonic (2 * p) s = oddHarmonic p s + (2 : ℝ) ^ (-s) * genHarmonic p s := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    have hev : ((2 * p + 1 + 1 : ℕ) : ℝ) = (2 : ℝ) * ((p + 1 : ℕ) : ℝ) := by push_cast; ring
    have hod : ((2 * p + 1 : ℕ) : ℝ) = 2 * (p : ℝ) + 1 := by push_cast; ring
    rw [h2, genHarmonic_succ, genHarmonic_succ, ih, oddHarmonic_succ, genHarmonic_succ, hev,
      Real.mul_rpow zero_le_two (Nat.cast_nonneg _), hod]; ring

/-- Odd-index dyadic parity relation $H_{2p+1,s} = h_{p+1,s} + 2^{-s} H_{p,s}$. -/
theorem genHarmonic_two_mul_add_one (p : ℕ) (s : ℝ) :
    genHarmonic (2 * p + 1) s = oddHarmonic (p + 1) s + (2 : ℝ) ^ (-s) * genHarmonic p s := by
  have hodd : ((2 * p + 1 : ℕ) : ℝ) = 2 * (p : ℝ) + 1 := by push_cast; ring
  rw [genHarmonic_succ, genHarmonic_two_mul, oddHarmonic_succ, hodd]; ring

/-- For every natural number $p \ge 1$ and every $s \in \mathbb{R}$,
$H_{2p-1,s} = h_{p,s} + 2^{-s} H_{p-1,s}$. -/
theorem genHarmonic_two_mul_sub_one {p : ℕ} (hp : 1 ≤ p) (s : ℝ) :
    genHarmonic (2 * p - 1) s = oddHarmonic p s + (2 : ℝ) ^ (-s) * genHarmonic (p - 1) s := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  simp only [h, Nat.add_sub_cancel, genHarmonic_two_mul_add_one]

/-! ### Logarithmic Bounds and Summability of Harmonic Dirichlet Series -/

/-- For every natural number $p \ge 1$, $H_{p,1} \le 1 + \log p$. -/
theorem genHarmonic_one_le_one_add_log {p : ℕ} (hp : 1 ≤ p) :
    genHarmonic p 1 ≤ 1 + Real.log (p : ℝ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction q with
  | zero => rw [genHarmonic_succ, genHarmonic_zero_left]; simp
  | succ q ih =>
    have hprev := ih (Nat.succ_pos q)
    have hpos1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((q + 1 + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos1 hpos2)
      (by rw [ne_eq, div_eq_one_iff_eq hpos2.ne']; push_cast; linarith)
    have hfrac : ((q + 1 : ℕ) : ℝ) / ((q + 1 + 1 : ℕ) : ℝ) - 1 =
        -(((q + 1 + 1 : ℕ) : ℝ))⁻¹ := by push_cast; field_simp; ring
    rw [Real.log_div hpos1.ne' hpos2.ne', hfrac] at hlog
    rw [genHarmonic_succ (q + 1) 1, Real.rpow_neg_one]; linarith

/-- For every natural number $p \ge 1$, $h_{p,1} \le 1 + \frac{1}{2} \log(2p - 1)$. -/
theorem oddHarmonic_one_le_one_add_half_log {p : ℕ} (hp : 1 ≤ p) :
    oddHarmonic p 1 ≤ 1 + Real.log (2 * (p : ℝ) - 1) / 2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction q with
  | zero => norm_num
  | succ q ih =>
    have hprev := ih (Nat.succ_pos q)
    have harg : 2 * ((q + 1 : ℕ) : ℝ) - 1 = 2 * (q : ℝ) + 1 := by push_cast; ring
    have hpos1 : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
    have hpos3 : (0 : ℝ) < 2 * (q : ℝ) + 3 := by positivity
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos1 hpos3)
      (by rw [ne_eq, div_eq_one_iff_eq hpos3.ne']; linarith)
    have hfrac : (2 * (q : ℝ) + 1) / (2 * (q : ℝ) + 3) - 1 = -(2 * (1 / (2 * (q : ℝ) + 3))) := by
      field_simp; ring
    have hstep : oddHarmonic (q + 1 + 1) 1 = oddHarmonic (q + 1) 1 + 1 / (2 * (q : ℝ) + 3) := by
      rw [oddHarmonic_succ (q + 1) 1, Real.rpow_neg_one, one_div]; congr 2; push_cast; ring
    have hgoal : 2 * ((q + 1 + 1 : ℕ) : ℝ) - 1 = 2 * (q : ℝ) + 3 := by push_cast; ring
    rw [harg] at hprev; rw [Real.log_div hpos1.ne' hpos3.ne', hfrac] at hlog
    rw [hstep, hgoal]; linarith

/-- For every $p \in \mathbb{N}$ and real exponent $0 < s < 1$,
$H_{p,s} \le \frac{p^{1-s}}{1 - s}$. -/
lemma genHarmonic_le_rpow_div_one_sub (p : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    genHarmonic p s ≤ (p : ℝ) ^ (1 - s) / (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  induction p with
  | zero => rw [genHarmonic_zero_left, Nat.cast_zero, Real.zero_rpow h1s.ne', zero_div]
  | succ p ih =>
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have ht_nonneg : (0 : ℝ) ≤ (p : ℝ) / ((p + 1 : ℕ) : ℝ) := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted h1s.le hs0.le ht_nonneg zero_le_one
      (by ring : (1 - s) + s = 1)
    rw [Real.one_rpow, mul_one, mul_one] at hgm
    have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg hp1_pos.le (1 - s))
    have hlhs : ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ (1 - s) * ((p + 1 : ℕ) : ℝ) ^ (1 - s) =
        (p : ℝ) ^ (1 - s) := by
      rw [← Real.mul_rpow ht_nonneg hp1_pos.le, div_mul_cancel₀ _ hp1_pos.ne']
    have hrhs : ((1 - s) * ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) + s) * ((p + 1 : ℕ) : ℝ) ^ (1 - s) =
        ((p + 1 : ℕ) : ℝ) ^ (1 - s) - (1 - s) * ((p + 1 : ℕ) : ℝ) ^ (-s) := by
      have hp_eq : (p : ℝ) = ((p + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      have hpow : ((p + 1 : ℕ) : ℝ) ^ (1 - s) / ((p + 1 : ℕ) : ℝ) =
          ((p + 1 : ℕ) : ℝ) ^ (-s) := by rw [← Real.rpow_sub_one hp1_pos.ne']; congr 1; ring
      calc
        ((1 - s) * ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) + s) * ((p + 1 : ℕ) : ℝ) ^ (1 - s) =
            (1 - (1 - s) / ((p + 1 : ℕ) : ℝ)) * ((p + 1 : ℕ) : ℝ) ^ (1 - s) := by
            congr 1; rw [hp_eq]; field_simp; ring
        _ = ((p + 1 : ℕ) : ℝ) ^ (1 - s) -
            (1 - s) * (((p + 1 : ℕ) : ℝ) ^ (1 - s) / ((p + 1 : ℕ) : ℝ)) := by ring
        _ = ((p + 1 : ℕ) : ℝ) ^ (1 - s) - (1 - s) * ((p + 1 : ℕ) : ℝ) ^ (-s) := by rw [hpow]
    rw [hlhs, hrhs] at hmul
    have hstep : ((p + 1 : ℕ) : ℝ) ^ (-s) ≤
        (((p + 1 : ℕ) : ℝ) ^ (1 - s) - (p : ℝ) ^ (1 - s)) / (1 - s) := by
      rw [le_div_iff₀ h1s]; linarith
    rw [genHarmonic_succ]
    linarith [div_sub_div_same (((p + 1 : ℕ) : ℝ) ^ (1 - s)) ((p : ℝ) ^ (1 - s)) (1 - s)]

/-- For every $p \in \mathbb{N}$ and $s \in \mathbb{R}$,
$h_{p,s} \le \max(1, 2^{-s}) H_{p,s}$. -/
lemma oddHarmonic_le_max_mul_genHarmonic (p : ℕ) (s : ℝ) :
    oddHarmonic p s ≤ max 1 ((2 : ℝ) ^ (-s)) * genHarmonic p s := by
  by_cases hs : 0 ≤ s
  · exact (oddHarmonic_le_genHarmonic p hs).trans <| by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (-s)))
        (genHarmonic_nonneg p s)
  · push Not at hs
    have hle : oddHarmonic p s ≤ (2 : ℝ) ^ (-s) * genHarmonic p s := by
      rw [oddHarmonic_def, genHarmonic_def, mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (mem_Icc.mp hk).1
      rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg k)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (genHarmonic_nonneg p s))

/-- For any natural number $m \ge 2$ and real number $s$ with $m + s > 2$, the generalized harmonic
Dirichlet series $\sum_{k=0}^\infty \frac{H_{k+1,s}}{(k + 1)^m}$ is summable. -/
theorem summable_genHarmonic_div_pow_of_lt {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hms : 2 < (m : ℝ) + s) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ m) := by
  by_cases hs0 : s ≤ 0
  · have hbound : ∀ k : ℕ, ‖genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ m‖ ≤
        (((k + 1 : ℕ) : ℝ) ^ ((m : ℝ) + s - 1))⁻¹ := by
      intro k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [Real.norm_of_nonneg (div_nonneg (genHarmonic_nonneg _ _) (by positivity)), ← hk_eq]
      have hgh : genHarmonic (k + 1) s ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
        rw [genHarmonic_def]
        calc
          ∑ j ∈ Icc 1 (k + 1), (j : ℝ) ^ (-s)
            ≤ ∑ _j ∈ Icc 1 (k + 1), ((k + 1 : ℕ) : ℝ) ^ (-s) :=
              sum_le_sum fun j hj ↦ Real.rpow_le_rpow (Nat.cast_nonneg j)
                (Nat.cast_le.mpr (mem_Icc.mp hj).2) (neg_nonneg.mpr hs0)
          _ = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by simp
      calc
        genHarmonic (k + 1) s / ((k + 1 : ℕ) : ℝ) ^ m ≤
            (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s)) / ((k + 1 : ℕ) : ℝ) ^ m :=
            div_le_div_of_nonneg_right hgh (by positivity)
        _ = (((k + 1 : ℕ) : ℝ) ^ ((m : ℝ) + s - 1))⁻¹ := by
            rw [← Real.rpow_natCast _ m, ← Real.rpow_one_add' hk1.le (by linarith),
              div_eq_mul_inv, ← Real.rpow_neg hk1.le, ← Real.rpow_add hk1, ← Real.rpow_neg hk1.le]
            congr 1; ring
    exact Summable.of_norm_bounded
      ((Real.summable_nat_rpow_inv.mpr (by linarith)).comp_injective (add_left_injective 1)) hbound
  · push Not at hs0
    set ε : ℝ := min s (1 / 2)
    have hε0 : 0 < ε := lt_min hs0 (by norm_num)
    have hε1 : ε < 1 := (min_le_right s (1 / 2)).trans_lt (by norm_num)
    have hεs : ε ≤ s := min_le_left s (1 / 2)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hbound : ∀ k : ℕ, ‖genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ m‖ ≤
        (1 / (1 - ε)) * (((k + 1 : ℕ) : ℝ) ^ ((m : ℝ) + ε - 1))⁻¹ := by
      intro k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [Real.norm_of_nonneg (div_nonneg (genHarmonic_nonneg _ _) (by positivity)), ← hk_eq]
      have hgh : genHarmonic (k + 1) s ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - ε) / (1 - ε) :=
        (genHarmonic_anti_right (k + 1) hεs).trans
          (genHarmonic_le_rpow_div_one_sub (k + 1) hε0 hε1)
      calc
        genHarmonic (k + 1) s / ((k + 1 : ℕ) : ℝ) ^ m ≤
            (((k + 1 : ℕ) : ℝ) ^ (1 - ε) / (1 - ε)) / ((k + 1 : ℕ) : ℝ) ^ m :=
            div_le_div_of_nonneg_right hgh (by positivity)
        _ = (1 / (1 - ε)) * (((k + 1 : ℕ) : ℝ) ^ (1 - ε) / ((k + 1 : ℕ) : ℝ) ^ m) := by ring
        _ = (1 / (1 - ε)) * (((k + 1 : ℕ) : ℝ) ^ ((m : ℝ) + ε - 1))⁻¹ := by
            congr 1
            rw [← Real.rpow_natCast _ m, div_eq_mul_inv, ← Real.rpow_neg hk1.le,
              ← Real.rpow_add hk1, ← Real.rpow_neg hk1.le]
            congr 1; ring
    exact Summable.of_norm_bounded
      (((Real.summable_nat_rpow_inv.mpr (by linarith)).comp_injective
        (add_left_injective 1)).mul_left _) hbound

/-- For any natural number $m \ge 2$ and real number $s$ with $m + s > 2$, the series
$\sum_{k=0}^\infty \frac{h_{k+1,s}}{(k + 1)^m}$ is summable. -/
theorem summable_oddHarmonic_div_pow_of_lt {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hms : 2 < (m : ℝ) + s) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) s / ((k : ℝ) + 1) ^ m) := by
  refine Summable.of_norm_bounded
    ((summable_genHarmonic_div_pow_of_lt hm hms).mul_left (max 1 ((2 : ℝ) ^ (-s)))) fun k ↦ ?_
  rw [Real.norm_of_nonneg (div_nonneg (oddHarmonic_nonneg _ _) (by positivity)), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (oddHarmonic_le_max_mul_genHarmonic (k + 1) s) (by positivity)

/-- For any natural number $m \ge 2$ and real number $s$ with $m + s > 2$, the series
$\sum_{k=0}^\infty \frac{H_{k+1,s}}{(2k + 1)^m}$ is summable. -/
theorem summable_genHarmonic_div_odd_pow_of_lt {m : ℕ} {s : ℝ} (hm : 2 ≤ m)
    (hms : 2 < (m : ℝ) + s) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) s / (2 * (k : ℝ) + 1) ^ m) := by
  refine Summable.of_norm_bounded
    ((summable_genHarmonic_div_pow_of_lt hm hms).mul_left ((2 : ℝ) ^ m)) fun k ↦ ?_
  rw [Real.norm_of_nonneg (div_nonneg (genHarmonic_nonneg _ _) (by positivity))]
  have hle : ((k : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * (2 * (k : ℝ) + 1) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) m
  have hpos1 : (0 : ℝ) < ((k : ℝ) + 1) ^ m := by positivity
  have hpos2 : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ m := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hpos2 hpos1]
  nlinarith [genHarmonic_nonneg (k + 1) s]

/-- For any natural number $m \ge 2$ and real number $s$ with $m + s > 2$, the series
$\sum_{k=0}^\infty \frac{h_{k+1,s}}{(2k + 1)^m}$ is summable. -/
theorem summable_oddHarmonic_div_odd_pow_of_lt {m : ℕ} {s : ℝ} (hm : 2 ≤ m)
    (hms : 2 < (m : ℝ) + s) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) s / (2 * (k : ℝ) + 1) ^ m) := by
  refine Summable.of_norm_bounded
    ((summable_genHarmonic_div_odd_pow_of_lt hm hms).mul_left (max 1 ((2 : ℝ) ^ (-s)))) fun k ↦ ?_
  rw [Real.norm_of_nonneg (div_nonneg (oddHarmonic_nonneg _ _) (by positivity)), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (oddHarmonic_le_max_mul_genHarmonic (k + 1) s) (by positivity)

/-- For every natural number $m \ge 2$ and real number $s > 0$, the series
$\sum_{k=0}^\infty \frac{H_{k+1,s}}{(k + 1)^m}$ is summable. -/
theorem summable_genHarmonic_div_pow {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : 0 < s) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) s / ((k : ℝ) + 1) ^ m) :=
  summable_genHarmonic_div_pow_of_lt hm (by have : (2 : ℝ) ≤ m := mod_cast hm; linarith)

/-- For every natural number $m \ge 2$ and real number $s > 0$, the series
$\sum_{k=0}^\infty \frac{h_{k+1,s}}{(k + 1)^m}$ is summable. -/
theorem summable_oddHarmonic_div_pow {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : 0 < s) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) s / ((k : ℝ) + 1) ^ m) :=
  summable_oddHarmonic_div_pow_of_lt hm (by have : (2 : ℝ) ≤ m := mod_cast hm; linarith)

/-- For every natural number $m \ge 2$ and real number $s > 0$, the series
$\sum_{k=0}^\infty \frac{H_{k+1,s}}{(2k + 1)^m}$ is summable. -/
theorem summable_genHarmonic_div_odd_pow {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : 0 < s) :
    Summable (fun k : ℕ ↦ genHarmonic (k + 1) s / (2 * (k : ℝ) + 1) ^ m) :=
  summable_genHarmonic_div_odd_pow_of_lt hm (by have : (2 : ℝ) ≤ m := mod_cast hm; linarith)

/-- For every natural number $m \ge 2$ and real number $s > 0$, the series
$\sum_{k=0}^\infty \frac{h_{k+1,s}}{(2k + 1)^m}$ is summable. -/
theorem summable_oddHarmonic_div_odd_pow {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : 0 < s) :
    Summable (fun k : ℕ ↦ oddHarmonic (k + 1) s / (2 * (k : ℝ) + 1) ^ m) :=
  summable_oddHarmonic_div_odd_pow_of_lt hm (by have : (2 : ℝ) ≤ m := mod_cast hm; linarith)

end Harmonic
