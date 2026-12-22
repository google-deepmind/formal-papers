module

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.Basic

/-!
# Roots of Fibonacci Polynomials

This module determines the complex roots of the Fibonacci polynomials `Polynomial.fibonacciPoly ℂ n`
via their relation to the Chebyshev polynomials of the second kind `Polynomial.Chebyshev.U`, proves
vanishing at $0$ for even indices over any semiring, establishes localization of all roots on the
purely imaginary segment $2i[-1, 1]$, and proves that the set of all Fibonacci polynomial roots is
countable while both the root set and its complement are dense in $2i[-1, 1]$.

## Main declarations

* `Polynomial.fibonacciPoly_succ_comp_two_mul_I_mul_X`,
  `Polynomial.eval_fibonacciPoly_succ_two_mul_I_mul`,
  `Polynomial.isRoot_fibonacciPoly_succ_two_mul_I_mul_iff`: algebraic bridge between
  `Polynomial.fibonacciPoly ℂ (n + 1)` and `Polynomial.Chebyshev.U ℂ n`.
* `Polynomial.roots_chebyshev_U_complex`, `Polynomial.roots_fibonacciPoly_complex`,
  `Polynomial.eval_fibonacciPoly_eq_zero_iff`, `Polynomial.isRoot_fibonacciPoly_iff`,
  `Polynomial.isRoot_fibonacciPoly_iff_Ico`: exact root multiset and trigonometric root
  characterization for `Polynomial.fibonacciPoly ℂ n` (`n ≥ 1`).
* `Polynomial.fibonacciPoly_eval_zero_of_even`, `Polynomial.fibonacciPoly_even_isRoot_zero`:
  vanishing of `Polynomial.fibonacciPoly R (2 * n)` at `0` over any semiring `R`.
* `Polynomial.fibonacciPoly_root_mem_Icc`,
  `Polynomial.exists_mem_Icc_eq_two_mul_I_mul_of_isRoot_fibonacciPoly`: every root of
  `Polynomial.fibonacciPoly ℂ n` (`n ≥ 1`) lies on the imaginary segment `2 * I * [-1, 1]`.
* `Polynomial.countable_fibonacciPoly_roots`,
  `Polynomial.countable_fibonacciPoly_real_root_params`: countability of all Fibonacci polynomial
  roots and of their real cosine parameters.
* `Polynomial.Icc_subset_closure_cos_rational_pi`,
  `Polynomial.Icc_subset_closure_fibonacciPoly_real_root_params`,
  `Polynomial.closure_fibonacciPoly_real_root_params`,
  `Polynomial.image_Icc_subset_closure_fibonacciPoly_roots`,
  `Polynomial.closure_fibonacciPoly_roots`, `Polynomial.dense_fibonacciPoly_real_root_params`,
  `Polynomial.Icc_subset_closure_compl_fibonacciPoly_real_root_params`,
  `Polynomial.image_Icc_subset_closure_compl_fibonacciPoly_roots`,
  `Polynomial.dense_compl_fibonacciPoly_real_root_params`: density of the root set and its
  complement in `[-1, 1]` and `2 * I * [-1, 1]`.

## References

* B. Q. Song, J. D. H. Smith, L. Luo, J. Wang, *Geometric pumping and dephasing at topological
  phase transition*, arXiv:2107.05560 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### Relation to Chebyshev polynomials of the second kind -/

/-- The Fibonacci polynomial `F_{n+1}(2 * I * X)` equals `I ^ n * U_n(X)` in `ℂ[X]`. -/
theorem fibonacciPoly_succ_comp_two_mul_I_mul_X (n : ℕ) :
    (fibonacciPoly ℂ (n + 1)).comp (2 * C Complex.I * X) =
      C (Complex.I ^ n) * Chebyshev.U ℂ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, fibonacciPoly_two, X_comp]
    push_cast
    rw [Chebyshev.U_one, pow_one]
    ring
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, fibonacciPoly_add_two, add_comp, mul_comp, X_comp,
      ih1, ih0]
    push_cast
    rw [Chebyshev.U_add_two]
    have hpow : C (Complex.I ^ (n + 2)) = -(C (Complex.I ^ n)) := by
      rw [pow_add, Complex.I_sq, mul_neg_one, C_neg]
    have hpow1 : C (Complex.I ^ (n + 1)) = C Complex.I * C (Complex.I ^ n) := by
      rw [pow_succ', C_mul]
    have hI2 : C Complex.I * C Complex.I = -1 := by
      rw [← C_mul, Complex.I_mul_I, map_neg, map_one]
    rw [hpow, hpow1]
    calc
      2 * C Complex.I * X * (C Complex.I * C (Complex.I ^ n) * Chebyshev.U ℂ (n + 1)) +
          C (Complex.I ^ n) * Chebyshev.U ℂ n
          = 2 * (C Complex.I * C Complex.I) * X * C (Complex.I ^ n) * Chebyshev.U ℂ (n + 1) +
              C (Complex.I ^ n) * Chebyshev.U ℂ n := by ring
      _ = 2 * (-1) * X * C (Complex.I ^ n) * Chebyshev.U ℂ (n + 1) +
            C (Complex.I ^ n) * Chebyshev.U ℂ n := by rw [hI2]
      _ = -(C (Complex.I ^ n)) * (2 * X * Chebyshev.U ℂ (n + 1) - Chebyshev.U ℂ n) := by ring

/-- Evaluating `F_{n+1}` at `2 * I * y` over `ℂ` yields `I ^ n * (U_n).eval y`. -/
theorem eval_fibonacciPoly_succ_two_mul_I_mul (n : ℕ) (y : ℂ) :
    (fibonacciPoly ℂ (n + 1)).eval (2 * Complex.I * y) =
      Complex.I ^ n * (Chebyshev.U ℂ n).eval y := by
  have h := congr_arg (fun p : ℂ[X] ↦ p.eval y)
    (fibonacciPoly_succ_comp_two_mul_I_mul_X n)
  simpa [eval_comp] using h

/-- `2 * I * y` is a root of `F_{n+1}` over `ℂ` if and only if `y` is a root of `U_n`. -/
theorem isRoot_fibonacciPoly_succ_two_mul_I_mul_iff (n : ℕ) (y : ℂ) :
    (fibonacciPoly ℂ (n + 1)).IsRoot (2 * Complex.I * y) ↔ (Chebyshev.U ℂ n).IsRoot y := by
  rw [IsRoot.def, IsRoot.def, eval_fibonacciPoly_succ_two_mul_I_mul,
    mul_eq_zero_iff_left (pow_ne_zero n Complex.I_ne_zero)]

/-! ### Exact root characterization and localization -/

private lemma injOn_cos_chebyshev_U_complex (n : ℕ) :
    Set.InjOn (fun k : ℕ ↦ (Real.cos ((k + 1) * Real.pi / (n + 1)) : ℂ))
      (Finset.range n) := by
  have hnodup :
      (Multiset.map (fun k : ℕ ↦ (Real.cos ((k + 1) * Real.pi / (n + 1)) : ℂ))
        (Finset.range n).val).Nodup := by
    change (Multiset.map (Complex.ofReal ∘ fun k : ℕ ↦ Real.cos ((k + 1) * Real.pi / (n + 1)))
      (Finset.range n).val).Nodup
    rw [← Multiset.map_map]
    exact (Chebyshev.roots_U_real_nodup n).map Complex.ofReal_injective
  exact (Finset.range n).nodup_map_iff_injOn.mp hnodup

/-- The multiset of complex roots of `Chebyshev.U ℂ n` consists of the `n` distinct real
cosine values `cos ((k + 1) * π / (n + 1))` for `k ∈ Finset.range n`. -/
theorem roots_chebyshev_U_complex (n : ℕ) :
    (Chebyshev.U ℂ n).roots =
      ((Finset.range n).image (fun k : ℕ ↦
        (Real.cos ((k + 1) * Real.pi / (n + 1)) : ℂ))).val := by
  refine roots_eq_of_degree_eq_card (fun z hz ↦ ?_) ?_
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hreal : (Chebyshev.U ℝ n).IsRoot (Real.cos ((k + 1) * Real.pi / (n + 1))) := by
      rw [← mem_roots (Chebyshev.U_ne_zero ℝ n (by omega)), Chebyshev.roots_U_real,
        Finset.mem_val]
      exact Finset.mem_image_of_mem _ hk
    rw [← Chebyshev.map_U (R := ℝ) (R' := ℂ) Complex.ofRealHom]
    change (Polynomial.map Complex.ofRealHom (Chebyshev.U ℝ ↑n)).eval
      (Complex.ofRealHom (Real.cos ((k + 1) * Real.pi / (n + 1)))) = 0
    rw [eval_map, eval₂_at_apply, hreal.eq_zero, map_zero]
  · rw [Finset.card_image_of_injOn (injOn_cos_chebyshev_U_complex n), Finset.card_range,
      Chebyshev.degree_U_natCast]

/-- The multiset of complex roots of `fibonacciPoly ℂ n` (`n ≥ 1`) consists of the `n - 1` distinct
purely imaginary values `2 * I * cos ((k + 1) * π / n)` for `k ∈ Finset.range (n - 1)`. -/
private theorem roots_fibonacciPoly_complex {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciPoly ℂ n).roots =
      ((Finset.range (n - 1)).image (fun k : ℕ ↦
        2 * Complex.I * (Real.cos ((k + 1) * Real.pi / n) : ℂ))).val := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel]
    simp only [Nat.cast_add, Nat.cast_one]
    have htwoI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hinj :
        Set.InjOn (fun k : ℕ ↦ 2 * Complex.I * (Real.cos ((k + 1) * Real.pi / (m + 1)) : ℂ))
          (Finset.range m) := by
      intro a ha b hb hab
      exact injOn_cos_chebyshev_U_complex m ha hb (mul_left_cancel₀ htwoI hab)
    refine roots_eq_of_degree_eq_card (fun z hz ↦ ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hy : (Chebyshev.U ℂ m).IsRoot (Real.cos ((k + 1) * Real.pi / (m + 1)) : ℂ) := by
        rw [← mem_roots (Chebyshev.U_ne_zero ℂ m (by omega)), roots_chebyshev_U_complex,
          Finset.mem_val]
        exact Finset.mem_image_of_mem _ hk
      exact ((isRoot_fibonacciPoly_succ_two_mul_I_mul_iff m _).mpr hy).eq_zero
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range,
        degree_eq_natDegree (fibonacciPoly_ne_zero ℂ (Nat.succ_pos m)),
        natDegree_fibonacciPoly]

/-- Exact complex root characterization for `fibonacciPoly ℂ n` (`n ≥ 1`):
`(fibonacciPoly ℂ n).eval z = 0` iff `z = 2 * I * Real.cos ((k + 1) * π / n)` for some
`k ∈ Finset.range (n - 1)`. -/
theorem eval_fibonacciPoly_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (fibonacciPoly ℂ n).eval z = 0 ↔
      ∃ k ∈ Finset.range (n - 1),
        z = 2 * Complex.I * (Real.cos ((k + 1) * Real.pi / n) : ℂ) := by
  rw [← IsRoot.def, ← mem_roots (fibonacciPoly_ne_zero ℂ hn), roots_fibonacciPoly_complex hn,
    Finset.mem_val, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- Exact complex root characterization for `(fibonacciPoly ℂ n).IsRoot z` (`n ≥ 1`). -/
theorem isRoot_fibonacciPoly_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (fibonacciPoly ℂ n).IsRoot z ↔
      ∃ k ∈ Finset.range (n - 1),
        z = 2 * Complex.I * (Real.cos ((k + 1) * Real.pi / n) : ℂ) :=
  eval_fibonacciPoly_eq_zero_iff hn z

/-- Exact complex root characterization for `fibonacciPoly ℂ n` (`n ≥ 1`) indexed by
`k ∈ Finset.Ico 1 n`. -/
theorem isRoot_fibonacciPoly_iff_Ico {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (fibonacciPoly ℂ n).IsRoot z ↔
      ∃ k ∈ Finset.Ico 1 n, z = 2 * Complex.I * (Real.cos (k * Real.pi / n) : ℂ) := by
  rw [isRoot_fibonacciPoly_iff hn z]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    push_cast
    rfl
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Ico] at hk
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hksub : ((k - 1 : ℕ) : ℝ) + 1 = k := by
      norm_cast
      omega
    rw [hksub]

/-- Every even-indexed Fibonacci polynomial over any semiring `R` evaluates to `0` at `0`. -/
@[simp]
theorem fibonacciPoly_eval_zero_of_even (R : Type*) [Semiring R] (n : ℕ) :
    (fibonacciPoly R (2 * n)).eval 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 from rfl, fibonacciPoly_add_two, eval_add,
      (commute_X _).eq, eval_mul_X, ih, mul_zero, zero_add]

/-- `0` is a root of every even-indexed Fibonacci polynomial over any semiring `R`. -/
theorem fibonacciPoly_even_isRoot_zero (R : Type*) [Semiring R] (n : ℕ) :
    (fibonacciPoly R (2 * n)).IsRoot 0 :=
  fibonacciPoly_eval_zero_of_even R n

/-- Every complex root of `fibonacciPoly ℂ n` (`n ≥ 1`) can be written as `2 * I * y` for some
real `y ∈ [-1, 1]`. -/
theorem exists_mem_Icc_eq_two_mul_I_mul_of_isRoot_fibonacciPoly {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (fibonacciPoly ℂ n).IsRoot z) :
    ∃ y ∈ Set.Icc (-1 : ℝ) 1, z = 2 * Complex.I * (y : ℂ) := by
  obtain ⟨k, _, rfl⟩ := (isRoot_fibonacciPoly_iff hn z).mp hz
  exact ⟨Real.cos ((k + 1) * Real.pi / n), Real.cos_mem_Icc _, rfl⟩

/-- Every complex root `z` of `fibonacciPoly ℂ n` (`n ≥ 1`) is purely imaginary with imaginary
part in `[-2, 2]`. -/
theorem fibonacciPoly_root_mem_Icc {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (fibonacciPoly ℂ n).IsRoot z) :
    z.re = 0 ∧ z.im ∈ Set.Icc (-2) 2 := by
  obtain ⟨y, hy, rfl⟩ := exists_mem_Icc_eq_two_mul_I_mul_of_isRoot_fibonacciPoly hn hz
  rw [Set.mem_Icc] at hy
  simp only [mul_assoc, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.mul_im, zero_mul,
    add_zero, one_mul, Set.mem_Icc, true_and]
  constructor <;> linarith

/-! ### Countability and density of the roots -/

/-- The set of all complex roots of all nonzero Fibonacci polynomials `F_n` (`n ≥ 1`) is
countable. -/
theorem countable_fibonacciPoly_roots :
    ({z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z}).Countable := by
  have heq :
      {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z} =
        ⋃ n : ℕ, ((fibonacciPoly ℂ (n + 1)).roots.toFinset : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots (fibonacciPoly_ne_zero ℂ (Nat.succ_pos _)), IsRoot.def]
    constructor
    · rintro ⟨n, hn, hz⟩
      cases n with
      | zero => omega
      | succ m => exact ⟨m, hz⟩
    · rintro ⟨m, hz⟩
      exact ⟨m + 1, Nat.succ_pos m, hz⟩
  rw [heq]
  exact Set.countable_iUnion fun n ↦
    (fibonacciPoly ℂ (n + 1)).roots.toFinset.finite_toSet.countable

/-- The set of real parameters `y` such that `2 * I * y` is a root of some `F_n` (`n ≥ 1`) is
countable. -/
theorem countable_fibonacciPoly_real_root_params :
    ({y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))}).Countable := by
  refine countable_fibonacciPoly_roots.preimage_of_injOn ?_
  intro a _ b _ hab
  have htwoI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact Complex.ofReal_injective (mul_left_cancel₀ htwoI hab)

private lemma exists_nat_div_lt_of_mem_Icc {t δ : ℝ} (ht : t ∈ Set.Icc 0 1) (hδ : 0 < δ) :
    ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ |(p : ℝ) / q - t| < δ := by
  obtain ⟨q, hq_real⟩ := exists_nat_gt (max (2 : ℝ) (1 / δ))
  have hq2 : (2 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq_real
  have hq1d : 1 / δ < q := lt_of_le_of_lt (le_max_right _ _) hq_real
  have hq_ge3 : 3 ≤ q := by
    have : (2 : ℕ) < q := by exact_mod_cast hq2
    omega
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_inv : (1 : ℝ) / q < δ := (div_lt_iff₀ hq_pos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hq1d)
  rw [Set.mem_Icc] at ht
  set m : ℕ := Nat.floor (t * q) with hm_def
  have hm_nonneg : 0 ≤ t * q := mul_nonneg ht.1 (le_of_lt hq_pos)
  have hm_le : m ≤ q := by
    have hm1 : (m : ℝ) ≤ t * q := Nat.floor_le hm_nonneg
    have hq1 : t * q ≤ 1 * q := mul_le_mul_of_nonneg_right ht.2 (le_of_lt hq_pos)
    rw [one_mul] at hq1
    exact_mod_cast hm1.trans hq1
  by_cases hm0 : m = 0
  · refine ⟨1, q, le_refl 1, by omega, ?_⟩
    have hlt1 : t * q < 1 := by
      have hfl := Nat.lt_floor_add_one (t * q)
      rw [← hm_def, hm0] at hfl
      simpa using hfl
    have ht_lt : t < 1 / q := (lt_div_iff₀ hq_pos).mpr hlt1
    have hsub_nonneg : 0 ≤ (1 : ℝ) / q - t := sub_nonneg.mpr (le_of_lt ht_lt)
    rw [Nat.cast_one, abs_of_nonneg hsub_nonneg]
    linarith
  · by_cases hmq : m = q
    · refine ⟨q - 1, q, by omega, by omega, ?_⟩
      have hq_le : (q : ℝ) ≤ t * q := by
        have hfl := Nat.floor_le hm_nonneg
        rwa [← hm_def, hmq] at hfl
      have h1_le_t : 1 ≤ t := by
        rw [← div_self (ne_of_gt hq_pos)]
        exact (div_le_iff₀ hq_pos).mpr hq_le
      have ht_eq : t = 1 := le_antisymm ht.2 h1_le_t
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [ht_eq, hcast, sub_div, div_self (ne_of_gt hq_pos), sub_sub_cancel_left, abs_neg,
        abs_of_pos (one_div_pos.mpr hq_pos)]
      exact hq_inv
    · refine ⟨m, q, Nat.pos_of_ne_zero hm0, by omega, ?_⟩
      have hm_le_tq : (m : ℝ) ≤ t * q := Nat.floor_le hm_nonneg
      have htq_lt : t * q < (m : ℝ) + 1 := Nat.lt_floor_add_one (t * q)
      have hm_div_le : (m : ℝ) / q ≤ t := (div_le_iff₀ hq_pos).mpr hm_le_tq
      have ht_lt_div : t < ((m : ℝ) + 1) / q := (lt_div_iff₀ hq_pos).mpr htq_lt
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm_div_le)]
      have hdiff : ((m : ℝ) + 1) / q - (m : ℝ) / q = 1 / q := by ring
      linarith

/-- The values `Real.cos (p * π / q)` for integers `1 ≤ p < q` are dense in `[-1, 1]`. -/
theorem Icc_subset_closure_cos_rational_pi :
    Set.Icc (-1 : ℝ) 1 ⊆
      closure {y : ℝ | ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ y = Real.cos (p * Real.pi / q)} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpi : 0 < Real.pi := Real.pi_pos
  have harccos_mem : Real.arccos x / Real.pi ∈ Set.Icc 0 1 := by
    refine Set.mem_Icc.mpr ⟨div_nonneg (Real.arccos_nonneg x) (le_of_lt hpi), ?_⟩
    exact (div_le_one hpi).mpr (Real.arccos_le_pi x)
  obtain ⟨p, q, hp, hpq, happrox⟩ :=
    exists_nat_div_lt_of_mem_Icc harccos_mem (div_pos hε hpi)
  refine ⟨Real.cos (p * Real.pi / q), ⟨p, q, hp, hpq, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hx_eq : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  calc
    |Real.cos (p * Real.pi / q) - x|
        = |Real.cos (p * Real.pi / q) - Real.cos (Real.arccos x)| := by rw [hx_eq]
    _ ≤ |p * Real.pi / q - Real.arccos x| := Real.abs_cos_sub_cos_le _ _
    _ = Real.pi * |(p : ℝ) / q - Real.arccos x / Real.pi| := by
      have hrew : (p : ℝ) * Real.pi / q - Real.arccos x =
          Real.pi * ((p : ℝ) / q - Real.arccos x / Real.pi) := by
        field_simp
      rw [hrew, abs_mul, abs_of_pos hpi]
    _ < Real.pi * (ε / Real.pi) := mul_lt_mul_of_pos_left happrox hpi
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hpi)

/-- The real cosine parameters `y` such that `2 * I * y` is a root of some `F_n` (`n ≥ 1`) are
dense in `[-1, 1]`. -/
theorem Icc_subset_closure_fibonacciPoly_real_root_params :
    Set.Icc (-1 : ℝ) 1 ⊆
      closure {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))} := by
  refine Icc_subset_closure_cos_rational_pi.trans (closure_mono ?_)
  rintro y ⟨p, q, hp, hpq, rfl⟩
  refine ⟨q, by omega, ?_⟩
  rw [isRoot_fibonacciPoly_iff_Ico (by omega)]
  exact ⟨p, Finset.mem_Ico.mpr ⟨hp, hpq⟩, rfl⟩

/-- The closure of the real cosine parameters `y` such that `2 * I * y` is a root of some `F_n`
(`n ≥ 1`) is exactly `[-1, 1]`. -/
theorem closure_fibonacciPoly_real_root_params :
    closure {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))} =
      Set.Icc (-1 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ Icc_subset_closure_fibonacciPoly_real_root_params
  refine isClosed_Icc.closure_subset_iff.mpr ?_
  rintro y ⟨n, hn, hy⟩
  obtain ⟨y', hy', heq⟩ := exists_mem_Icc_eq_two_mul_I_mul_of_isRoot_fibonacciPoly hn hy
  have htwoI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hy_eq : y = y' := Complex.ofReal_injective (mul_left_cancel₀ htwoI heq)
  rwa [hy_eq]

/-- The real parameters `y ∈ [-1, 1]` such that `2 * I * y` is a root of some `F_n` (`n ≥ 1`)
form a dense subset of `Set.Icc (-1 : ℝ) 1`. -/
theorem dense_fibonacciPoly_real_root_params :
    Dense {y : Set.Icc (-1 : ℝ) 1 |
      ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * ((y : ℝ) : ℂ))} := by
  rw [Metric.dense_iff]
  intro y ε hε
  have hy_mem : (y : ℝ) ∈
      closure {r : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (r : ℂ))} :=
    Icc_subset_closure_fibonacciPoly_real_root_params y.property
  obtain ⟨r, hr_root, hr_dist⟩ := Metric.mem_closure_iff.mp hy_mem ε hε
  have hr_Icc : r ∈ Set.Icc (-1 : ℝ) 1 :=
    closure_fibonacciPoly_real_root_params ▸ subset_closure hr_root
  refine ⟨⟨r, hr_Icc⟩, ?_, hr_root⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]
  exact hr_dist

/-- The purely imaginary segment `2 * I * [-1, 1]` is contained in the closure of the roots of
`fibonacciPoly ℂ n` (`n ≥ 1`). -/
theorem image_Icc_subset_closure_fibonacciPoly_roots :
    (fun y : ℝ ↦ 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1 ⊆
      closure {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z} := by
  let f : ℝ → ℂ := fun y ↦ 2 * Complex.I * (y : ℂ)
  have hf_cont : Continuous f :=
    continuous_const.mul Complex.continuous_ofReal
  have hf_img :
      f '' {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))} ⊆
        {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z} := by
    rintro _ ⟨y, ⟨n, hn, hy⟩, rfl⟩
    exact ⟨n, hn, hy⟩
  calc
    f '' Set.Icc (-1) 1
        ⊆ f '' closure {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))} :=
          Set.image_mono Icc_subset_closure_fibonacciPoly_real_root_params
    _ ⊆ closure (f '' {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))}) :=
        hf_cont.continuousOn.image_closure
    _ ⊆ closure {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z} := closure_mono hf_img

/-- The closure of the set of all complex roots of `fibonacciPoly ℂ n` (`n ≥ 1`) is the imaginary
segment `2 * I * [-1, 1]`. -/
theorem closure_fibonacciPoly_roots :
    closure {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z} =
      (fun y : ℝ ↦ 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1 := by
  refine Set.Subset.antisymm ?_ image_Icc_subset_closure_fibonacciPoly_roots
  have hcomp : IsCompact ((fun y : ℝ ↦ 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1) :=
    isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)
  refine hcomp.isClosed.closure_subset_iff.mpr ?_
  rintro z ⟨n, hn, hz⟩
  obtain ⟨y, hy, rfl⟩ := exists_mem_Icc_eq_two_mul_I_mul_of_isRoot_fibonacciPoly hn hz
  exact ⟨y, hy, rfl⟩

private lemma Icc_subset_closure_sdiff_of_countable {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hS : S.Countable) : Set.Icc a b ⊆ closure (Set.Icc a b \ S) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let l : ℝ := max a (x - ε)
  let u : ℝ := min b (x + ε)
  have hlu : l < u := by
    simp only [l, u, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hnot_cnt : ¬ (Set.Ioo l u).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    exact not_le_of_gt hlu
  have hnonempty : (Set.Ioo l u \ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hnot_cnt (hS.mono hemp)
  obtain ⟨y, hy_Ioo, hy_not_S⟩ := hnonempty
  refine ⟨y, ⟨⟨?_, ?_⟩, hy_not_S⟩, ?_⟩
  · exact (le_max_left a (x - ε)).trans (le_of_lt hy_Ioo.1)
  · exact (le_of_lt hy_Ioo.2).trans (min_le_left b (x + ε))
  · rw [Real.dist_eq, abs_sub_comm, abs_lt]
    have hxl : x - ε < y := (le_max_right a (x - ε)).trans_lt hy_Ioo.1
    have hxu : y < x + ε := hy_Ioo.2.trans_le (min_le_right b (x + ε))
    constructor <;> linarith

/-- The complement in `[-1, 1]` of the real cosine parameters of Fibonacci polynomial roots is
dense in `[-1, 1]`. -/
theorem Icc_subset_closure_compl_fibonacciPoly_real_root_params :
    Set.Icc (-1 : ℝ) 1 ⊆
      closure (Set.Icc (-1 : ℝ) 1 \
        {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))}) :=
  Icc_subset_closure_sdiff_of_countable (by norm_num) countable_fibonacciPoly_real_root_params

/-- The complement in `Set.Icc (-1 : ℝ) 1` of the real Fibonacci polynomial root parameters is
dense in `Set.Icc (-1 : ℝ) 1`. -/
theorem dense_compl_fibonacciPoly_real_root_params :
    Dense {y : Set.Icc (-1 : ℝ) 1 |
      ¬ ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * ((y : ℝ) : ℂ))} := by
  rw [Metric.dense_iff]
  intro y ε hε
  have hy_mem := Icc_subset_closure_compl_fibonacciPoly_real_root_params y.property
  obtain ⟨r, ⟨hr_Icc, hr_not⟩, hr_dist⟩ := Metric.mem_closure_iff.mp hy_mem ε hε
  refine ⟨⟨r, hr_Icc⟩, ?_, hr_not⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]
  exact hr_dist

/-- The complement in `2 * I * [-1, 1]` of all Fibonacci polynomial roots is dense in
`2 * I * [-1, 1]`. -/
theorem image_Icc_subset_closure_compl_fibonacciPoly_roots :
    (fun y : ℝ ↦ 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1 ⊆
      closure (((fun y : ℝ ↦ 2 * Complex.I * (y : ℂ)) '' Set.Icc (-1) 1) \
        {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z}) := by
  let f : ℝ → ℂ := fun y ↦ 2 * Complex.I * (y : ℂ)
  have hf_cont : Continuous f :=
    continuous_const.mul Complex.continuous_ofReal
  have hf_img :
      f '' (Set.Icc (-1 : ℝ) 1 \
        {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))}) ⊆
        (f '' Set.Icc (-1) 1) \ {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z} := by
    rintro _ ⟨y, ⟨hy_Icc, hy_not⟩, rfl⟩
    exact ⟨⟨y, hy_Icc, rfl⟩, hy_not⟩
  calc
    f '' Set.Icc (-1) 1
        ⊆ f '' closure (Set.Icc (-1 : ℝ) 1 \
            {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))}) :=
          Set.image_mono Icc_subset_closure_compl_fibonacciPoly_real_root_params
    _ ⊆ closure (f '' (Set.Icc (-1 : ℝ) 1 \
            {y : ℝ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot (2 * Complex.I * (y : ℂ))})) :=
        hf_cont.continuousOn.image_closure
    _ ⊆ closure ((f '' Set.Icc (-1) 1) \ {z : ℂ | ∃ n ≥ 1, (fibonacciPoly ℂ n).IsRoot z}) :=
        closure_mono hf_img

end Polynomial
