module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Defs
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform Sathe–Selberg Asymptotics in the Triple-Logarithmic Range

Elementary proof under standard Lean axioms of the uniform Sathe–Selberg asymptotics for the
counting functions of
integers and squarefree integers up to `y` with exactly `k` distinct prime factors, uniformly for
`1 ≤ k ≤ C * log (log (log y))`:
$$
  \#\{1 \le m \le y : \omega(m) = k\}
  = (1 + o(1))\, \frac{y}{\log y} \frac{(\log\log y)^{k - 1}}{(k - 1)!},
$$
$$
  \#\{1 \le m \le y : \mu^2(m) = 1,\ \omega(m) = k\}
  = (1 + o(1))\, \frac{y}{\log y} \frac{(\log\log y)^{k - 1}}{(k - 1)!}.
$$

The proof combines the rational-prime Chebyshev/Mertens bounds and inductive reciprocal-sum
estimates of `PaperLib.NumberTheory.SelbergDelange.PrimePowerSums` with a uniform triple-log
asymptotic assembly.

## Main declarations

- `ArithmeticFunction.cardDistinctFactorsCount`: count of integers `1 ≤ m ≤ y` with `ω(m) = k`.
- `ArithmeticFunction.squarefreeCardDistinctFactorsCount`: count of squarefree integers
  `1 ≤ m ≤ y` with `ω(m) = k`.
- `ArithmeticFunction.cardDistinctFactorsCount_def`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_def`,
  `ArithmeticFunction.cardDistinctFactorsCount_of_lt_one`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_of_lt_one`,
  `ArithmeticFunction.cardDistinctFactorsCount_zero`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_zero`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_le_cardDistinctFactorsCount`,
  `ArithmeticFunction.cardDistinctFactorsCount_mono`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_mono`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_one_eq_primeCounting`: basic API.
- `ArithmeticFunction.cardDistinctFactorsCount_one_ten`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_one_ten`,
  `ArithmeticFunction.squarefreeCardDistinctFactorsCount_two_ten`: concrete non-vacuity witnesses.
- `ArithmeticFunction.uniform_satheSelberg_cardDistinctFactors`: uniform Sathe–Selberg asymptotic
  for `cardDistinctFactorsCount k y` in the range `1 ≤ k ≤ C * log (log (log y))`.
- `ArithmeticFunction.uniform_satheSelberg_squarefree_cardDistinctFactors`: uniform Sathe–Selberg
  asymptotic for `squarefreeCardDistinctFactorsCount k y` in the range
  `1 ≤ k ≤ C * log (log (log y))`.

## References

* Krzysztof Frączek, Adam Kanigowski, Mariusz Lemańczyk, *Prime number theorem for regular
  Toeplitz subshifts*, arXiv:2004.10418 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics Nat

namespace ArithmeticFunction

/-! ### Counting functions for integers with `k` distinct prime factors -/

/-- The number of integers `m` with `1 ≤ m ≤ y` having exactly `k` distinct prime factors. -/
noncomputable def cardDistinctFactorsCount (k : ℕ) (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = k)).card

/-- The number of squarefree integers `m` with `1 ≤ m ≤ y` having exactly `k` distinct prime
factors. -/
noncomputable def squarefreeCardDistinctFactorsCount (k : ℕ) (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter
    (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = k)).card

/-- Unfolded definition of `cardDistinctFactorsCount`. -/
theorem cardDistinctFactorsCount_def (k : ℕ) (y : ℝ) :
    cardDistinctFactorsCount k y =
      ((Finset.Icc 1 ⌊y⌋₊).filter
        (fun m ↦ ArithmeticFunction.cardDistinctFactors m = k)).card :=
  rfl

/-- Unfolded definition of `squarefreeCardDistinctFactorsCount`. -/
theorem squarefreeCardDistinctFactorsCount_def (k : ℕ) (y : ℝ) :
    squarefreeCardDistinctFactorsCount k y =
      ((Finset.Icc 1 ⌊y⌋₊).filter
        (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = k)).card :=
  rfl

@[simp]
theorem cardDistinctFactorsCount_of_lt_one (k : ℕ) {y : ℝ} (hy : y < 1) :
    cardDistinctFactorsCount k y = 0 := by
  rw [cardDistinctFactorsCount, Nat.floor_eq_zero.mpr hy]
  simp

@[simp]
theorem squarefreeCardDistinctFactorsCount_of_lt_one (k : ℕ) {y : ℝ} (hy : y < 1) :
    squarefreeCardDistinctFactorsCount k y = 0 := by
  rw [squarefreeCardDistinctFactorsCount, Nat.floor_eq_zero.mpr hy]
  simp

@[simp]
theorem cardDistinctFactorsCount_zero {y : ℝ} (hy : 1 ≤ y) :
    cardDistinctFactorsCount 0 y = 1 := by
  have hfl : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy
  have hset :
      (Finset.Icc 1 ⌊y⌋₊).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = 0) = {1} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, cardDistinctFactors_eq_zero]
    omega
  rw [cardDistinctFactorsCount, hset, Finset.card_singleton]

@[simp]
theorem squarefreeCardDistinctFactorsCount_zero {y : ℝ} (hy : 1 ≤ y) :
    squarefreeCardDistinctFactorsCount 0 y = 1 := by
  have hfl : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy
  have hset :
      (Finset.Icc 1 ⌊y⌋₊).filter
        (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = 0) = {1} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, cardDistinctFactors_eq_zero]
    constructor
    · rintro ⟨⟨hm1, _⟩, _, hm2⟩; omega
    · rintro rfl; exact ⟨⟨le_rfl, hfl⟩, squarefree_one, le_rfl⟩
  rw [squarefreeCardDistinctFactorsCount, hset, Finset.card_singleton]

/-- Every squarefree integer with `k` distinct prime factors is counted in
`cardDistinctFactorsCount k y`. -/
theorem squarefreeCardDistinctFactorsCount_le_cardDistinctFactorsCount (k : ℕ) (y : ℝ) :
    squarefreeCardDistinctFactorsCount k y ≤ cardDistinctFactorsCount k y :=
  Finset.card_le_card fun _ hm ↦ by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.2⟩

/-- `cardDistinctFactorsCount k` is monotone in its real upper bound. -/
theorem cardDistinctFactorsCount_mono (k : ℕ) : Monotone (cardDistinctFactorsCount k) :=
  fun _ _ hy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Icc_subset_Icc_right (Nat.floor_mono hy)

/-- `squarefreeCardDistinctFactorsCount k` is monotone in its real upper bound. -/
theorem squarefreeCardDistinctFactorsCount_mono (k : ℕ) :
    Monotone (squarefreeCardDistinctFactorsCount k) :=
  fun _ _ hy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Icc_subset_Icc_right (Nat.floor_mono hy)

/-- Squarefree positive integers up to `y` with `1` distinct prime factor are precisely the primes
up to `⌊y⌋₊`. -/
@[simp]
theorem squarefreeCardDistinctFactorsCount_one_eq_primeCounting (y : ℝ) :
    squarefreeCardDistinctFactorsCount 1 y = Nat.primeCounting ⌊y⌋₊ := by
  have hset :
      (Finset.Icc 1 ⌊y⌋₊).filter
        (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = 1) =
        Nat.primesLE ⌊y⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE,
      cardDistinctFactors_eq_one_iff, Nat.squarefree_and_prime_pow_iff_prime]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩
  rw [squarefreeCardDistinctFactorsCount, hset, Nat.primesLE, Nat.primeCounting,
    Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.primesBelow_eq_filter_range]

private lemma cardDistinctFactors_small_vals :
    ArithmeticFunction.cardDistinctFactors 2 = 1 ∧
    ArithmeticFunction.cardDistinctFactors 3 = 1 ∧
    ArithmeticFunction.cardDistinctFactors 4 = 1 ∧
    ArithmeticFunction.cardDistinctFactors 5 = 1 ∧
    ArithmeticFunction.cardDistinctFactors 6 = 2 ∧
    ArithmeticFunction.cardDistinctFactors 7 = 1 ∧
    ArithmeticFunction.cardDistinctFactors 8 = 1 ∧
    ArithmeticFunction.cardDistinctFactors 9 = 1 ∧
    ArithmeticFunction.cardDistinctFactors 10 = 2 := by
  have h2 := cardDistinctFactors_apply_prime (p := 2) (by decide)
  have h3 := cardDistinctFactors_apply_prime (p := 3) (by decide)
  have h5 := cardDistinctFactors_apply_prime (p := 5) (by decide)
  have h7 := cardDistinctFactors_apply_prime (p := 7) (by decide)
  have h4 := cardDistinctFactors_apply_prime_pow (p := 2) (k := 2) (by decide) (by decide)
  have h8 := cardDistinctFactors_apply_prime_pow (p := 2) (k := 3) (by decide) (by decide)
  have h9 := cardDistinctFactors_apply_prime_pow (p := 3) (k := 2) (by decide) (by decide)
  have h6 := cardDistinctFactors_mul (m := 2) (n := 3) (by decide)
  have h10 := cardDistinctFactors_mul (m := 2) (n := 5) (by decide)
  norm_num [h2, h3, h5] at h4 h6 h8 h9 h10
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Concrete non-vacuity witness: there are `7` integers `1 ≤ m ≤ 10` with `ω(m) = 1`
(namely `2, 3, 4, 5, 7, 8, 9`). -/
theorem cardDistinctFactorsCount_one_ten : cardDistinctFactorsCount 1 10 = 7 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := cardDistinctFactors_small_vals
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  have hset : (Finset.Icc 1 10).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = 1) =
      {2, 3, 4, 5, 7, 8, 9} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hm1, hm10⟩, hm⟩
      interval_cases m <;> simp_all
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp_all
  rw [cardDistinctFactorsCount, hfl, hset]
  decide

/-- Concrete non-vacuity witness: there are `4` squarefree integers `1 ≤ m ≤ 10` with `ω(m) = 1`
(the primes `2, 3, 5, 7`). -/
theorem squarefreeCardDistinctFactorsCount_one_ten :
    squarefreeCardDistinctFactorsCount 1 10 = 4 := by
  rw [squarefreeCardDistinctFactorsCount_one_eq_primeCounting, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num,
    Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  decide

/-- Concrete non-vacuity witness: there are `2` squarefree integers `1 ≤ m ≤ 10` with `ω(m) = 2`
(namely `6` and `10`). -/
theorem squarefreeCardDistinctFactorsCount_two_ten :
    squarefreeCardDistinctFactorsCount 2 10 = 2 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := cardDistinctFactors_small_vals
  have hsq6 : Squarefree 6 := (Nat.squarefree_mul (m := 2) (n := 3) (by decide)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hsq10 : Squarefree 10 := (Nat.squarefree_mul (m := 2) (n := 5) (by decide)).mpr
    ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  have hset : (Finset.Icc 1 10).filter
      (fun m ↦ Squarefree m ∧ ArithmeticFunction.cardDistinctFactors m = 2) = {6, 10} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hm1, hm10⟩, _, hm⟩
      interval_cases m <;> simp_all
    · rintro (rfl | rfl) <;> simp_all
  rw [squarefreeCardDistinctFactorsCount, hfl, hset]
  decide

/-! ### Case `k = 1` and elementary exponential/logarithmic inequalities -/

private lemma cardDistinctFactorsCount_one_sub_primeCounting_le {y : ℝ} (hy : 2 ≤ y) :
    ((cardDistinctFactorsCount 1 y - Nat.primeCounting ⌊y⌋₊ : ℕ) : ℝ) ≤
      2 / Real.log 2 * Real.sqrt y * Real.log y := by
  have hy1 : 1 ≤ y := by linarith
  have hsub :
      Nat.primesLE ⌊y⌋₊ ⊆
        (Finset.Icc 1 ⌊y⌋₊).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = 1) := by
    intro p hp
    obtain ⟨hp1, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hp1⟩,
      cardDistinctFactors_apply_prime hpr⟩
  have hcard_p : (Nat.primesLE ⌊y⌋₊).card = Nat.primeCounting ⌊y⌋₊ := by
    rw [Nat.primesLE, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.primesBelow_eq_filter_range]
  have hsdiff :
      cardDistinctFactorsCount 1 y - Nat.primeCounting ⌊y⌋₊ =
        (((Finset.Icc 1 ⌊y⌋₊).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = 1)) \
          Nat.primesLE ⌊y⌋₊).card := by
    rw [cardDistinctFactorsCount, ← hcard_p, ← Finset.card_sdiff_of_subset hsub]
  set S :=
    ((Finset.Icc 1 ⌊y⌋₊).filter (fun m ↦ ArithmeticFunction.cardDistinctFactors m = 1)) \
      Nat.primesLE ⌊y⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_le : (S.card : ℝ) * Real.log 2 ≤ Chebyshev.psi y - Chebyshev.theta y := by
    have h1 : (S.card : ℝ) * Real.log 2 = ∑ _ ∈ S, Real.log 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, Chebyshev.psi_sub_theta_eq_sum_not_prime]
    have hS_sub : S ⊆ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ ¬n.Prime) := by
      intro m hm
      simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE,
        Finset.mem_Ioc] at hm ⊢
      exact ⟨⟨by omega, hm.1.1.2⟩, fun hp ↦ hm.2 ⟨hm.1.1.2, hp⟩⟩
    calc ∑ _ ∈ S, Real.log 2
        ≤ ∑ m ∈ S, ArithmeticFunction.vonMangoldt m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          simp only [S, Finset.mem_sdiff, Finset.mem_filter, cardDistinctFactors_eq_one_iff] at hm
          obtain ⟨p, k, hp, hk, rfl⟩ := hm.1.2
          rw [← Nat.prime_iff] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
            ArithmeticFunction.vonMangoldt_apply_prime hp]
          exact Real.log_le_log zero_lt_two (by exact_mod_cast hp.two_le)
      _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ ¬n.Prime),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_theta := Chebyshev.psi_sub_theta_le hy1
  rw [hsdiff, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

private lemma tendsto_sqrt_atTop' : Tendsto Real.sqrt atTop atTop := by
  rw [Tendsto, Filter.map_le_iff_le_comap]
  intro s hs
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
  rw [Filter.mem_atTop_sets] at ht ⊢
  obtain ⟨b, hb⟩ := ht
  refine ⟨(max b 0) ^ 2, fun y hy ↦ hts (hb (Real.sqrt y) ?_)⟩
  exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm ▸ Real.sqrt_le_sqrt hy)

private lemma eventually_abs_cardDistinctFactorsCount_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop,
      |(cardDistinctFactorsCount 1 y : ℝ) / (y / Real.log y) - 1| ≤ ε ∧
      |(squarefreeCardDistinctFactorsCount 1 y : ℝ) / (y / Real.log y) - 1| ≤ ε := by
  have hden_ne : ∀ᶠ y : ℝ in atTop, y / Real.log y ≠ 0 := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with y hy
    have : 0 < Real.log y := Real.log_pos (by linarith)
    positivity
  have hpi : Tendsto (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) / (y / Real.log y))
      atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp primeCounting_floor_isEquivalent_div_log
  have herr : Tendsto (fun y : ℝ ↦ (2 / Real.log 2 * Real.sqrt y * Real.log y) / (y / Real.log y))
      atTop (nhds 0) := by
    have h2 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_sqrt_atTop').const_mul (8 / Real.log 2)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with y hy
    dsimp only [Function.comp_apply]
    have hy0 : 0 < y := by linarith
    rw [Real.log_sqrt hy0.le, one_mul, add_zero]
    have hsq_sy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hlog_ne : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hsy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy0).ne'
    field_simp
    nlinarith [hsq_sy]
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp hpi (ε / 2) (half_pos hε)
  obtain ⟨Y₂, hY₂⟩ := Metric.tendsto_atTop.mp herr (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop (max 3 (max Y₁ Y₂))] with y hy
  have hy3 : 3 ≤ y := (le_max_left 3 _).trans hy
  have h1 : |(Nat.primeCounting ⌊y⌋₊ : ℝ) / (y / Real.log y) - 1| ≤ ε / 2 :=
    (hY₁ y ((le_max_left Y₁ Y₂).trans ((le_max_right 3 _).trans hy))).le
  have h2 : |(2 / Real.log 2 * Real.sqrt y * Real.log y) / (y / Real.log y)| ≤ ε / 2 := by
    have hd := (hY₂ y ((le_max_right Y₁ Y₂).trans ((le_max_right 3 _).trans hy))).le
    rwa [Real.dist_eq, sub_zero] at hd
  have hsq_eq : (squarefreeCardDistinctFactorsCount 1 y : ℝ) = Nat.primeCounting ⌊y⌋₊ := by
    exact_mod_cast squarefreeCardDistinctFactorsCount_one_eq_primeCounting y
  refine ⟨?_, by rw [hsq_eq]; linarith⟩
  have hle_all := squarefreeCardDistinctFactorsCount_le_cardDistinctFactorsCount 1 y
  rw [squarefreeCardDistinctFactorsCount_one_eq_primeCounting] at hle_all
  have hdiff_nat : (cardDistinctFactorsCount 1 y : ℝ) - Nat.primeCounting ⌊y⌋₊ =
      ((cardDistinctFactorsCount 1 y - Nat.primeCounting ⌊y⌋₊ : ℕ) : ℝ) :=
    (Nat.cast_sub hle_all).symm
  have hdiff_le := cardDistinctFactorsCount_one_sub_primeCounting_le (by linarith : 2 ≤ y)
  have hden_pos : 0 < y / Real.log y := div_pos (by linarith) (Real.log_pos (by linarith))
  have h0 : 0 ≤ (2 / Real.log 2 * Real.sqrt y * Real.log y) / (y / Real.log y) := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 < Real.log y := Real.log_pos (by linarith)
    positivity
  have hquot_le : ((cardDistinctFactorsCount 1 y : ℝ) - Nat.primeCounting ⌊y⌋₊) /
      (y / Real.log y) ≤ ε / 2 := by
    rw [hdiff_nat]
    exact (div_le_div_of_nonneg_right hdiff_le hden_pos.le).trans (abs_of_nonneg h0 ▸ h2)
  have hquot_nn : 0 ≤ ((cardDistinctFactorsCount 1 y : ℝ) - Nat.primeCounting ⌊y⌋₊) /
      (y / Real.log y) := by rw [hdiff_nat]; positivity
  have hsplit : (cardDistinctFactorsCount 1 y : ℝ) / (y / Real.log y) - 1 =
      ((Nat.primeCounting ⌊y⌋₊ : ℝ) / (y / Real.log y) - 1) +
      ((cardDistinctFactorsCount 1 y : ℝ) - Nat.primeCounting ⌊y⌋₊) / (y / Real.log y) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hquot_nn]; linarith)

private lemma one_sub_pow_ge_one_sub_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * u ≤ (1 - u) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_ge_one_sub_mul hu0 hu1 n
    have h1 : 0 ≤ 1 - u := by linarith
    calc 1 - ((n + 1 : ℕ) : ℝ) * u = (1 - (n : ℝ) * u) * (1 - u) - (n : ℝ) * u ^ 2 := by
          push_cast; ring
      _ ≤ (1 - (n : ℝ) * u) * (1 - u) := by
          linarith [show (0 : ℝ) ≤ (n : ℝ) * u ^ 2 by positivity]
      _ ≤ (1 - u) ^ n * (1 - u) := mul_le_mul_of_nonneg_right ih h1
      _ = (1 - u) ^ (n + 1) := (pow_succ _ _).symm

private lemma factorial_le_pow_self : ∀ j : ℕ, j.factorial ≤ j ^ j
  | 0 => by simp
  | j + 1 => by
    have ih : j.factorial ≤ (j + 1) ^ j :=
      (factorial_le_pow_self j).trans (Nat.pow_le_pow_left (Nat.le_succ j) j)
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (j + 1) ih

private lemma pow_div_factorial_ge_sqrt {L : ℝ} (hL1 : 1 ≤ L) {j : ℕ} (hj1 : 1 ≤ j)
    (hjL : (j : ℝ) ≤ Real.sqrt L) :
    Real.sqrt L ≤ L ^ j / (j.factorial : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hsL : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL1
  have hfac_pos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hfac_le : (j.factorial : ℝ) ≤ (Real.sqrt L) ^ j := by
    calc (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast factorial_le_pow_self j
      _ ≤ (Real.sqrt L) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg j) hjL j
  have hL_eq : L ^ j = (Real.sqrt L) ^ j * (Real.sqrt L) ^ j := by
    rw [← mul_pow, Real.mul_self_sqrt hL0.le]
  rw [le_div_iff₀ hfac_pos, hL_eq]
  have hs_pow_ge : Real.sqrt L ≤ (Real.sqrt L) ^ j := by
    simpa only [pow_one] using pow_le_pow_right₀ hsL hj1
  exact mul_le_mul hs_pow_ge hfac_le hfac_pos.le (pow_nonneg (by linarith) j)

private lemma tendsto_log_log_atTop :
    Tendsto (fun y : ℝ ↦ Real.log (Real.log y)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log y))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

/-! ### Uniform upper bound for `cardDistinctFactorsCount k y` when `2 ≤ k ≤ C * log₃ y` -/

private lemma eventually_upper_bound_ge_two (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ C * Real.log (Real.log (Real.log y)) →
        (cardDistinctFactorsCount k y : ℝ) /
          (y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ)) ≤
          1 + ε := by
  set δ := min (ε / 8) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ ε / 8 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨X₁, hX₁, htheta_hi, htheta_lo⟩ := exists_thetaTilde_upper_bound hδ
  obtain ⟨B', hB'0, hB'⟩ := exists_sum_primesLE_inv_pred_sub_log_log_le
  set K_θ := thetaTilde X₁ / 2
  have hK_θ_nn : 0 ≤ K_θ := div_nonneg (thetaTilde_nonneg X₁) zero_le_two
  -- Auxiliary limits as `y → ∞`
  have hL_atTop : Tendsto (fun y : ℝ ↦ Real.log (Real.log y)) atTop atTop := tendsto_log_log_atTop
  have hlogL_div_L : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log y)) / Real.log (Real.log y))
      atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL_atTop
    refine h1.congr fun y ↦ ?_; simp
  have hL_div_log : Tendsto (fun y : ℝ ↦ Real.log (Real.log y) / Real.log y) atTop (nhds 0) := by
    have h1 :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop
    refine h1.congr fun y ↦ ?_; simp
  have hsqrtL_atTop : Tendsto (fun y : ℝ ↦ Real.sqrt (Real.log (Real.log y))) atTop atTop :=
    tendsto_sqrt_atTop'.comp hL_atTop
  have hlog3_div_sqrtL :
      Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log y)) / Real.sqrt (Real.log (Real.log y)))
        atTop (nhds 0) := by
    have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_sqrt_atTop').comp hL_atTop
    have h2 := h1.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hL_atTop.eventually_ge_atTop 2] with y hy
    dsimp only [Function.comp_apply]
    rw [Real.log_sqrt (by linarith : 0 ≤ Real.log (Real.log y)), pow_one, one_mul, add_zero]
    ring
  -- Eventual conditions on `y`
  have hcond_exp : ∀ᶠ y : ℝ in atTop,
      Real.exp (C * B' * (Real.log (Real.log (Real.log y)) / Real.log (Real.log y))) ≤
        1 + δ := by
    have hlim : Tendsto
        (fun y : ℝ ↦ Real.exp (C * B' * (Real.log (Real.log (Real.log y)) / Real.log (Real.log y))))
        atTop (nhds 1) := by
      have h0 : Tendsto
          (fun y : ℝ ↦ C * B' * (Real.log (Real.log (Real.log y)) / Real.log (Real.log y)))
          atTop (nhds 0) := by
        simpa [mul_zero] using hlogL_div_L.const_mul (C * B')
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    filter_upwards [hlim.eventually (Iic_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))] with y hy
    exact hy
  have hcond_den : ∀ᶠ y : ℝ in atTop,
      3 * Real.log (Real.log y) / Real.log y ≤ δ / (1 + δ) := by
    have hlim := hL_div_log.const_mul 3
    rw [mul_zero] at hlim
    have hpos : 0 < δ / (1 + δ) := div_pos hδ (by linarith)
    filter_upwards [hlim.eventually (Iic_mem_nhds hpos)] with y hy
    simpa [mul_div_assoc] using hy
  have hcond_k : ∀ᶠ y : ℝ in atTop,
      C * Real.log (Real.log (Real.log y)) ≤ Real.sqrt (Real.log (Real.log y)) := by
    have hlim := hlog3_div_sqrtL.const_mul C
    rw [mul_zero] at hlim
    filter_upwards [hL_atTop.eventually_ge_atTop 2,
      hlim.eventually (Iic_mem_nhds zero_lt_one)] with y hL hy
    have hs_pos : 0 < Real.sqrt (Real.log (Real.log y)) := Real.sqrt_pos.mpr (by linarith)
    rw [← mul_div_assoc] at hy
    exact (div_le_one hs_pos).mp hy
  have hcond_rem1 : ∀ᶠ y : ℝ in atTop,
      K_θ / ((1 - δ / (1 + δ)) * Real.sqrt (Real.log (Real.log y))) ≤ δ := by
    have hc_pos : 0 < 1 - δ / (1 + δ) := by
      have : δ / (1 + δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    filter_upwards [hsqrtL_atTop.eventually_ge_atTop ((K_θ + 1) / ((1 - δ / (1 + δ)) * δ))]
      with y hy
    have hden_pos : 0 < (1 - δ / (1 + δ)) * Real.sqrt (Real.log (Real.log y)) :=
      mul_pos hc_pos (lt_of_lt_of_le (by positivity) hy)
    rw [div_le_iff₀ hden_pos]
    have h1 := (div_le_iff₀ (mul_pos hc_pos hδ)).mp hy
    nlinarith
  have hcond_rem2 : ∀ᶠ y : ℝ in atTop, 1 / (Real.log y) ^ 2 ≤ δ := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (1 / Real.sqrt δ))] with y hy
    have hlog_pos : 0 < Real.log y := by linarith [le_max_left 2 (1 / Real.sqrt δ)]
    have hsq : 1 / δ ≤ (Real.log y) ^ 2 := by
      have h1 : 1 / Real.sqrt δ ≤ Real.log y := (le_max_right _ _).trans hy
      have hd_eq : 1 / δ = (1 / Real.sqrt δ) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hδ.le]
      exact hd_eq.trans_le (pow_le_pow_left₀ (by positivity) h1 2)
    rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
    have := (div_le_iff₀ hδ).mp hsq
    linarith
  filter_upwards [eventually_ge_atTop (max 16 (2 * X₁)), hL_atTop.eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop 4, hcond_exp, hcond_den, hcond_k,
    hcond_rem1, hcond_rem2] with y hy hyL hylog hexp hden hk_sqrt hrem1 hrem2
  have hy3 : 3 ≤ y := by linarith [le_max_left 16 (2 * X₁)]
  have hy2 : 2 ≤ y := by linarith
  have hlog_pos : 0 < Real.log y := by linarith
  have hL_pos : 0 < Real.log (Real.log y) := by linarith
  intro k hk2 hkC
  set j := k - 1
  have hj1 : 1 ≤ j := by omega
  have hjC : (j : ℝ) ≤ C * Real.log (Real.log (Real.log y)) :=
    (by exact_mod_cast Nat.sub_le k 1 : (j : ℝ) ≤ k).trans hkC
  have hj_sqrt : (j : ℝ) ≤ Real.sqrt (Real.log (Real.log y)) := hjC.trans hk_sqrt
  set M := y / Real.log y * (Real.log (Real.log y)) ^ j / (j.factorial : ℝ)
  have hfac_pos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hM_pos : 0 < M := by positivity
  have hL_pow_ge : Real.sqrt (Real.log (Real.log y)) ≤
      (Real.log (Real.log y)) ^ j / (j.factorial : ℝ) :=
    pow_div_factorial_ge_sqrt (by linarith) hj1 hj_sqrt
  -- Split `omegaSet k ⌊y⌋₊` at `y / (log y)^3`
  set cut := y / (Real.log y) ^ 3
  have hcut_pos : 0 < cut := div_pos (by linarith) (pow_pos hlog_pos 3)
  have hlog_cut_eq : Real.log cut = Real.log y - 3 * Real.log (Real.log y) := by
    rw [Real.log_div (by linarith) (pow_pos hlog_pos 3).ne', Real.log_pow]; ring
  have hden_ge : (1 - δ / (1 + δ)) * Real.log y ≤ Real.log cut := by
    rw [hlog_cut_eq]
    have h1 := (div_le_iff₀ hlog_pos).mp hden
    linarith
  have hlog_cut_pos : 0 < Real.log cut := by
    have h1 : 0 < 1 - δ / (1 + δ) := by
      have : δ / (1 + δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    exact lt_of_lt_of_le (mul_pos h1 hlog_pos) hden_ge
  have hcount_split :
      (cardDistinctFactorsCount k y : ℝ) ≤
        cut + (∑ m ∈ omegaSet k ⌊y⌋₊, Real.log (m : ℝ)) / Real.log cut := by
    set A : Finset ℕ := (omegaSet k ⌊y⌋₊).filter (fun m : ℕ ↦ (m : ℝ) ≤ cut)
    set B : Finset ℕ := (omegaSet k ⌊y⌋₊).filter (fun m : ℕ ↦ ¬(m : ℝ) ≤ cut)
    have hom_eq : cardDistinctFactorsCount k y = (omegaSet k ⌊y⌋₊).card := by
      rw [cardDistinctFactorsCount_def]
      refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_omegaSet, and_assoc]
    have hcard_eq : (cardDistinctFactorsCount k y : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      have hnat : cardDistinctFactorsCount k y = A.card + B.card := by
        rw [hom_eq, ← Finset.card_filter_add_card_filter_not (fun m : ℕ ↦ (m : ℝ) ≤ cut)]
      exact_mod_cast hnat
    have hA_le : (A.card : ℝ) ≤ cut := by
      have hsub : A ⊆ Finset.Icc 1 ⌊cut⌋₊ := fun m hm ↦ by
        obtain ⟨hm_om, hm_le⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_Icc.mpr ⟨(mem_omegaSet.mp hm_om).1,
          (Nat.le_floor_iff hcut_pos.le).mpr hm_le⟩
      calc (A.card : ℝ) ≤ ((Finset.Icc 1 ⌊cut⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (⌊cut⌋₊ : ℝ) := by simp
        _ ≤ cut := Nat.floor_le hcut_pos.le
    have hB_le : (B.card : ℝ) * Real.log cut ≤ ∑ m ∈ omegaSet k ⌊y⌋₊, Real.log (m : ℝ) := by
      calc (B.card : ℝ) * Real.log cut = ∑ _ ∈ B, Real.log cut := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ B, Real.log (m : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hlt : cut < (m : ℝ) := by linarith [(Finset.mem_filter.mp hm).2]
            exact Real.log_le_log hcut_pos hlt.le
        _ ≤ ∑ m ∈ omegaSet k ⌊y⌋₊, Real.log (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ ↦
              Real.log_nonneg (by exact_mod_cast (mem_omegaSet.mp hm).1)
    rw [hcard_eq]
    linarith [(le_div_iff₀ hlog_cut_pos).mpr hB_le]
  -- Bound `∑ m ∈ omegaSet k ⌊y⌋₊, log m` via `sum_omegaSet_log_le_sum_thetaTilde`
  have hsum_log_le :
      ∑ m ∈ omegaSet k ⌊y⌋₊, Real.log (m : ℝ) ≤
        (1 + δ) * y * (∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹) + K_θ * y := by
    have h1 := sum_omegaSet_log_le_sum_thetaTilde k hk2 hy2
    set S_hi : Finset ℕ := (omegaSet j ⌊y / 2⌋₊).filter (fun b : ℕ ↦ X₁ ≤ y / (b : ℝ))
    set S_lo : Finset ℕ := (omegaSet j ⌊y / 2⌋₊).filter (fun b : ℕ ↦ ¬X₁ ≤ y / (b : ℝ))
    have hsplit :
        ∑ b ∈ omegaSet j ⌊y / 2⌋₊, thetaTilde (y / (b : ℝ)) =
          ∑ b ∈ S_hi, thetaTilde (y / (b : ℝ)) + ∑ b ∈ S_lo, thetaTilde (y / (b : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not (omegaSet j ⌊y / 2⌋₊)
        (fun b : ℕ ↦ X₁ ≤ y / (b : ℝ)) (fun b : ℕ ↦ thetaTilde (y / (b : ℝ)))).symm
    have hhi_le :
        ∑ b ∈ S_hi, thetaTilde (y / (b : ℝ)) ≤
          (1 + δ) * y * ∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹ := by
      have hsub : S_hi ⊆ omegaSet j ⌊y⌋₊ := fun b hb ↦ by
        obtain ⟨hb1, hb2, hbom⟩ := mem_omegaSet.mp (Finset.mem_filter.mp hb).1
        exact mem_omegaSet.mpr ⟨hb1, hb2.trans (Nat.floor_mono (by linarith)), hbom⟩
      calc ∑ b ∈ S_hi, thetaTilde (y / (b : ℝ))
          ≤ ∑ b ∈ S_hi, (1 + δ) * (y / (b : ℝ)) :=
            Finset.sum_le_sum fun b hb ↦ htheta_hi (y / (b : ℝ)) (Finset.mem_filter.mp hb).2
        _ = (1 + δ) * y * ∑ b ∈ S_hi, (b : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (1 + δ) * y * ∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
              (by positivity)
    have hlo_le : ∑ b ∈ S_lo, thetaTilde (y / (b : ℝ)) ≤ K_θ * y := by
      have hsub : S_lo ⊆ Finset.Icc 1 ⌊y / 2⌋₊ := fun b hb ↦ by
        obtain ⟨hb1, hb2, _⟩ := mem_omegaSet.mp (Finset.mem_filter.mp hb).1
        exact Finset.mem_Icc.mpr ⟨hb1, hb2⟩
      have hcard : (S_lo.card : ℝ) ≤ y / 2 := by
        calc (S_lo.card : ℝ) ≤ ((Finset.Icc 1 ⌊y / 2⌋₊).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ = (⌊y / 2⌋₊ : ℝ) := by simp
          _ ≤ y / 2 := Nat.floor_le (by linarith)
      calc ∑ b ∈ S_lo, thetaTilde (y / (b : ℝ))
          ≤ ∑ _ ∈ S_lo, thetaTilde X₁ :=
            Finset.sum_le_sum fun b hb ↦ htheta_lo (y / (b : ℝ))
              (le_of_not_ge (Finset.mem_filter.mp hb).2)
        _ = (S_lo.card : ℝ) * thetaTilde X₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (y / 2) * thetaTilde X₁ :=
            mul_le_mul_of_nonneg_right hcard (thetaTilde_nonneg X₁)
        _ = K_θ * y := by simp only [K_θ]; ring
    linarith
  -- Bound `∑ b ∈ omegaSet j ⌊y⌋₊, 1 / b` via `factorial_mul_sum_omegaSet_inv_le`
  have hrecip_le :
      ∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹ ≤
        (1 + δ) * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)) := by
    have hfac := factorial_mul_sum_omegaSet_inv_le j ⌊y⌋₊
    have hP_le : ∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ) - 1)⁻¹ ≤ Real.log (Real.log y) + B' :=
      hB' y hy3
    have hP_nn : 0 ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p : ℝ) - 1)⁻¹ := by
      refine Finset.sum_nonneg fun p hp ↦ ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      positivity
    have hpow_le : (Real.log (Real.log y) + B') ^ j ≤ (1 + δ) * (Real.log (Real.log y)) ^ j := by
      have hfactor : Real.log (Real.log y) + B' =
          Real.log (Real.log y) * (1 + B' / Real.log (Real.log y)) := by
        field_simp
      rw [hfactor, mul_pow, mul_comm ((Real.log (Real.log y)) ^ j)]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL_pos.le j)
      calc (1 + B' / Real.log (Real.log y)) ^ j
          ≤ (Real.exp (B' / Real.log (Real.log y))) ^ j :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (B' / Real.log (Real.log y))]) j
        _ = Real.exp ((j : ℝ) * (B' / Real.log (Real.log y))) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (C * B' * (Real.log (Real.log (Real.log y)) / Real.log (Real.log y))) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_right hjC (div_nonneg hB'0.le hL_pos.le)
            linarith [show C * Real.log (Real.log (Real.log y)) * (B' / Real.log (Real.log y)) =
              C * B' * (Real.log (Real.log (Real.log y)) / Real.log (Real.log y)) by ring]
        _ ≤ 1 + δ := hexp
    have hcomb : (j.factorial : ℝ) * ∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹ ≤
        (1 + δ) * (Real.log (Real.log y)) ^ j :=
      hfac.trans ((pow_le_pow_left₀ hP_nn hP_le j).trans hpow_le)
    rw [← mul_div_assoc, le_div_iff₀ hfac_pos, mul_comm]
    exact hcomb
  -- Assemble all pieces divided by `M`
  have hcut_div : cut / M ≤ δ := by
    have h1 : 1 ≤ (Real.log (Real.log y)) ^ j / (j.factorial : ℝ) :=
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith) :
        1 ≤ Real.sqrt (Real.log (Real.log y))).trans hL_pow_ge
    have hM_ge : y / Real.log y ≤ M := by
      have : M = y / Real.log y * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)) := by
        simp only [M]; ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) h1
    calc cut / M ≤ cut / (y / Real.log y) :=
          div_le_div_of_nonneg_left hcut_pos.le (by positivity) hM_ge
      _ = 1 / (Real.log y) ^ 2 := by
          simp only [cut]; field_simp
      _ ≤ δ := hrem2
  have hmain_div :
      ((1 + δ) * y * (∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹)) / (Real.log cut * M) ≤
        (1 + δ) ^ 3 := by
    have hnum_le :
        (1 + δ) * y * (∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹) ≤
          (1 + δ) ^ 2 * (Real.log y * M) := by
      have h1 := mul_le_mul_of_nonneg_left hrecip_le (by positivity : 0 ≤ (1 + δ) * y)
      have heq : (1 + δ) * y * ((1 + δ) * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ))) =
          (1 + δ) ^ 2 * (Real.log y * M) := by
        simp only [M]; field_simp
      linarith
    have hden_ge' : (1 / (1 + δ)) * (Real.log y * M) ≤ Real.log cut * M := by
      have h1 : 1 / (1 + δ) = 1 - δ / (1 + δ) := by field_simp; ring
      rw [h1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hden_ge hM_pos.le
    rw [div_le_iff₀ (mul_pos hlog_cut_pos hM_pos)]
    calc (1 + δ) * y * (∑ b ∈ omegaSet j ⌊y⌋₊, (b : ℝ)⁻¹)
        ≤ (1 + δ) ^ 2 * (Real.log y * M) := hnum_le
      _ = (1 + δ) ^ 3 * ((1 / (1 + δ)) * (Real.log y * M)) := by field_simp
      _ ≤ (1 + δ) ^ 3 * (Real.log cut * M) :=
          mul_le_mul_of_nonneg_left hden_ge' (by positivity)
  have hrem_div : (K_θ * y) / (Real.log cut * M) ≤ δ := by
    have hM_ge : (y / Real.log y) * Real.sqrt (Real.log (Real.log y)) ≤ M := by
      have : M = y / Real.log y * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)) := by
        simp only [M]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hL_pow_ge (by positivity)
    have hden_ge' :
        (1 - δ / (1 + δ)) * Real.sqrt (Real.log (Real.log y)) * y ≤ Real.log cut * M := by
      calc (1 - δ / (1 + δ)) * Real.sqrt (Real.log (Real.log y)) * y
          = ((1 - δ / (1 + δ)) * Real.log y) *
              ((y / Real.log y) * Real.sqrt (Real.log (Real.log y))) := by
            field_simp
        _ ≤ Real.log cut * M := mul_le_mul hden_ge hM_ge (by positivity) hlog_cut_pos.le
    calc (K_θ * y) / (Real.log cut * M)
        ≤ (K_θ * y) / ((1 - δ / (1 + δ)) * Real.sqrt (Real.log (Real.log y)) * y) := by
          refine div_le_div_of_nonneg_left (by positivity) ?_ hden_ge'
          have h1 : 0 < 1 - δ / (1 + δ) := by
            have : δ / (1 + δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            linarith
          have hs : 0 < Real.sqrt (Real.log (Real.log y)) := Real.sqrt_pos.mpr hL_pos
          positivity
      _ = K_θ / ((1 - δ / (1 + δ)) * Real.sqrt (Real.log (Real.log y))) := by
          have hy_ne : y ≠ 0 := by linarith
          field_simp
      _ ≤ δ := hrem1
  have hpoly : (1 + δ) ^ 3 + 2 * δ ≤ 1 + ε := by
    have hexpand : (1 + δ) ^ 3 = 1 + 3 * δ + 3 * δ ^ 2 + δ ^ 3 := by ring
    have hd2 : δ ^ 2 ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_left hδ_half hδ.le; linarith [sq δ]
    have hd3 : δ ^ 3 ≤ δ / 4 := by
      have : δ ^ 3 = δ * δ ^ 2 := by ring
      have h1 := mul_le_mul_of_nonneg_right hδ_half (sq_nonneg δ)
      linarith
    linarith [hδ_le]
  have hlogM_pos : 0 < Real.log cut * M := mul_pos hlog_cut_pos hM_pos
  have hs1 : (cardDistinctFactorsCount k y : ℝ) / M ≤
      cut / M + (∑ m ∈ omegaSet k ⌊y⌋₊, Real.log (m : ℝ)) / (Real.log cut * M) :=
    (div_le_div_of_nonneg_right hcount_split hM_pos.le).trans_eq (by
      rw [add_div, div_div (_ : ℝ) (Real.log cut) M])
  have hs2 := div_le_div_of_nonneg_right hsum_log_le hlogM_pos.le
  rw [add_div] at hs2
  linarith [hs1, hs2, hcut_div, hmain_div, hrem_div, hpoly]

/-! ### Uniform lower bound for `squarefreeCardDistinctFactorsCount k y` when `2 ≤ k` -/

private lemma eventually_lower_bound_ge_two {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ C * Real.log (Real.log (Real.log y)) →
        1 - ε ≤ (squarefreeCardDistinctFactorsCount k y : ℝ) /
          (y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
  set δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  have hδ_q : δ ≤ 1 / 4 := min_le_right _ _
  -- Choose `X₀ ≥ 2` with `∀ x ≥ X₀, (1 - δ) * x ≤ Chebyshev.theta x`
  have htheta_ev : ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ Chebyshev.theta x := by
    have hlim : Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (nhds 1) := by
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp theta_isEquivalent_id
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx using by linarith
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    filter_upwards [eventually_ge_atTop (max M₀ 2)] with x hx
    have hx_pos : 0 < x := by linarith [le_max_right M₀ 2]
    have hdist := (hM₀ x ((le_max_left M₀ 2).trans hx)).le
    rw [Real.dist_eq] at hdist
    exact (le_div_iff₀ hx_pos).mp (by linarith [(abs_le.mp hdist).1])
  obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp htheta_ev
  set X₀ := max 2 A₀
  have hX₀ : 2 ≤ X₀ := le_max_left _ _
  have htheta : ∀ x : ℝ, X₀ ≤ x → (1 - δ) * x ≤ Chebyshev.theta x :=
    fun x hx ↦ hA₀ x ((le_max_right 2 A₀).trans hx)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_sum_primesLE_log_div_sq_le
  obtain ⟨B, hB0, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
  have hL_atTop : Tendsto (fun y : ℝ ↦ Real.log (Real.log y)) atTop atTop := tendsto_log_log_atTop
  have hsqrtL_atTop : Tendsto (fun y : ℝ ↦ Real.sqrt (Real.log (Real.log y))) atTop atTop :=
    tendsto_sqrt_atTop'.comp hL_atTop
  have hlog3_sq_div_L :
      Tendsto (fun y : ℝ ↦ (Real.log (Real.log (Real.log y))) ^ 2 / Real.log (Real.log y))
        atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hL_atTop
    refine h1.congr fun y ↦ ?_; simp
  have hlog3_div_sqrtL :
      Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log y)) / Real.sqrt (Real.log (Real.log y)))
        atTop (nhds 0) := by
    have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_sqrt_atTop').comp hL_atTop
    have h2 := h1.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hL_atTop.eventually_ge_atTop 2] with y hy
    dsimp only [Function.comp_apply]
    rw [Real.log_sqrt (by linarith : 0 ≤ Real.log (Real.log y)), pow_one, one_mul, add_zero]
    ring
  have hlog_div_log3 :
      Tendsto (fun y : ℝ ↦ Real.log y / Real.log (Real.log (Real.log y))) atTop atTop := by
    have h1 :
        Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log y)) / Real.log y) atTop (nhds 0) := by
      have hsub := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        Real.tendsto_log_atTop)
      refine squeeze_zero' ?_ ?_ (by simpa using hsub)
      · filter_upwards [tendsto_log_log_log_atTop.eventually_ge_atTop 0,
          Real.tendsto_log_atTop.eventually_ge_atTop 1] with y h1 h2
        exact div_nonneg h1 (by linarith)
      · filter_upwards [hL_atTop.eventually_ge_atTop 1,
          Real.tendsto_log_atTop.eventually_ge_atTop 1] with y h1 h2
        have hle : Real.log (Real.log (Real.log y)) ≤ Real.log (Real.log y) :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have h3 := div_le_div_of_nonneg_right hle (by linarith : 0 ≤ Real.log y)
        simpa [pow_one, one_mul, add_zero] using h3
    rw [Filter.tendsto_atTop]
    intro b
    have hpos : 0 < (max b 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right b 1))
    filter_upwards [h1.eventually (Iio_mem_nhds hpos),
      tendsto_log_log_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with y hy h3 hlog
    have hinv : max b 1 ≤ Real.log y / Real.log (Real.log (Real.log y)) := by
      rw [le_div_iff₀ (by linarith)]
      have hlt := (div_lt_iff₀ (by linarith : 0 < Real.log y)).mp hy
      have hmul := mul_le_mul_of_nonneg_left hlt.le
        (le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_right b 1)))
      rw [← mul_assoc, mul_inv_cancel₀ (by linarith [le_max_right b 1]), one_mul] at hmul
      linarith
    exact (le_max_left b 1).trans hinv
  -- Eventual conditions on `y`
  have hcond_w3 : ∀ᶠ y : ℝ in atTop,
      2 * C * Real.log 3 ≤ Real.log y / Real.log (Real.log (Real.log y)) :=
    hlog_div_log3.eventually_ge_atTop (2 * C * Real.log 3)
  have hcond_u : ∀ᶠ y : ℝ in atTop,
      (C * (C + B + 3)) * ((Real.log (Real.log (Real.log y))) ^ 2 / Real.log (Real.log y)) ≤ δ := by
    have hlim := hlog3_sq_div_L.const_mul (C * (C + B + 3))
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (Iic_mem_nhds hδ)] with y hy
    exact hy
  have hcond_diag : ∀ᶠ y : ℝ in atTop,
      8 * C ^ 2 * ((Real.log (Real.log (Real.log y))) ^ 2 / Real.log (Real.log y)) ≤ δ := by
    have hlim := hlog3_sq_div_L.const_mul (8 * C ^ 2)
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (Iic_mem_nhds hδ)] with y hy
    exact hy
  have hcond_k : ∀ᶠ y : ℝ in atTop,
      C * Real.log (Real.log (Real.log y)) ≤ Real.sqrt (Real.log (Real.log y)) := by
    have hlim := hlog3_div_sqrtL.const_mul C
    rw [mul_zero] at hlim
    filter_upwards [hL_atTop.eventually_ge_atTop 2,
      hlim.eventually (Iic_mem_nhds zero_lt_one)] with y hL hy
    have hs_pos : 0 < Real.sqrt (Real.log (Real.log y)) := Real.sqrt_pos.mpr (by linarith)
    rw [← mul_div_assoc] at hy
    exact (div_le_one hs_pos).mp hy
  have hcond_rem : ∀ᶠ y : ℝ in atTop,
      C₂ / Real.sqrt (Real.log (Real.log y)) ≤ δ := by
    filter_upwards [hsqrtL_atTop.eventually_ge_atTop (C₂ / δ)] with y hy
    have hs_pos : 0 < Real.sqrt (Real.log (Real.log y)) := lt_of_lt_of_le (by positivity) hy
    rw [div_le_iff₀ hs_pos]
    have h1 := (div_le_iff₀ hδ).mp hy
    linarith
  have hcond_P_half : ∀ᶠ y : ℝ in atTop,
      (C + B + 3) * Real.log (Real.log (Real.log y)) ≤ Real.log (Real.log y) / 2 := by
    have hlim := hlog3_sq_div_L.const_mul (C + B + 3)
    rw [mul_zero] at hlim
    filter_upwards [tendsto_log_log_log_atTop.eventually_ge_atTop 1,
      hL_atTop.eventually_ge_atTop 2,
      hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with y h3 hL hy
    have h1 : Real.log (Real.log (Real.log y)) ≤ (Real.log (Real.log (Real.log y))) ^ 2 := by
      nlinarith
    have h2 : (C + B + 3) * (Real.log (Real.log (Real.log y)) / Real.log (Real.log y)) ≤ 1 / 2 := by
      have hle := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ Real.log (Real.log y)))
        (by positivity : 0 ≤ C + B + 3)
      exact hle.trans hy
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < Real.log (Real.log y))] at h2
    linarith
  filter_upwards [eventually_ge_atTop (max 16 (2 * X₀)),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 4 (2 * Real.log X₀)),
    hL_atTop.eventually_ge_atTop 4, tendsto_log_log_log_atTop.eventually_ge_atTop 2,
    hcond_w3, hcond_u, hcond_diag, hcond_k, hcond_rem, hcond_P_half]
    with y hy hylog hyL hy3 hw3 hu hdiag hk_sqrt hrem hPhalf
  have hy_X₀ : 2 * X₀ ≤ y := (le_max_right 16 _).trans hy
  have hy_pos : 0 < y := by linarith [le_max_left 16 (2 * X₀)]
  have hlog_pos : 0 < Real.log y := by linarith [le_max_left 4 (2 * Real.log X₀)]
  have hlog_X₀ : 2 * Real.log X₀ ≤ Real.log y := (le_max_right 4 _).trans hylog
  have hL_pos : 0 < Real.log (Real.log y) := by linarith
  intro k hk2 hkC
  set j := k - 1
  have hj1 : 1 ≤ j := by omega
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjC : (j : ℝ) ≤ C * Real.log (Real.log (Real.log y)) :=
    (by exact_mod_cast Nat.sub_le k 1 : (j : ℝ) ≤ k).trans hkC
  have hj_sqrt : (j : ℝ) ≤ Real.sqrt (Real.log (Real.log y)) := hjC.trans hk_sqrt
  set M := y / Real.log y * (Real.log (Real.log y)) ^ j / (j.factorial : ℝ)
  have hfac_pos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hM_pos : 0 < M := by positivity
  have hL_pow_ge : Real.sqrt (Real.log (Real.log y)) ≤
      (Real.log (Real.log y)) ^ j / (j.factorial : ℝ) :=
    pow_div_factorial_ge_sqrt (by linarith) hj1 hj_sqrt
  -- Set `z = y / X₀` and `w = z ^ (1 / j)`
  set z := y / X₀
  have hz2 : 2 ≤ z := by rw [le_div_iff₀ (by linarith)]; linarith
  set w := z ^ ((j : ℝ)⁻¹)
  have hlog_z : Real.log y / 2 ≤ Real.log z := by
    rw [Real.log_div (by linarith) (by linarith)]; linarith
  have hlog_w : Real.log y / (2 * (j : ℝ)) ≤ Real.log w := by
    rw [Real.log_rpow (by linarith : 0 < z)]
    calc Real.log y / (2 * (j : ℝ)) = (j : ℝ)⁻¹ * (Real.log y / 2) := by ring
      _ ≤ (j : ℝ)⁻¹ * Real.log z := mul_le_mul_of_nonneg_left hlog_z (by positivity)
  have hw_ge3 : 3 ≤ w := by
    have hlog3_le : Real.log 3 ≤ Real.log w := by
      have h1 : Real.log 3 ≤ Real.log y / (2 * C * Real.log (Real.log (Real.log y))) := by
        rw [le_div_iff₀ (by positivity)]
        have h2 := (le_div_iff₀ (by linarith : 0 < Real.log (Real.log (Real.log y)))).mp hw3
        linarith
      calc Real.log 3 ≤ Real.log y / (2 * C * Real.log (Real.log (Real.log y))) := h1
        _ ≤ Real.log y / (2 * (j : ℝ)) :=
            div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by nlinarith)
        _ ≤ Real.log w := hlog_w
    have hw_pos : 0 < w := Real.rpow_pos_of_pos (by linarith) _
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_log hw_pos]
    exact Real.exp_le_exp.mpr hlog3_le
  -- Bound `P := ∑_{p ≤ w} 1 / p` from below
  set P := ∑ p ∈ Nat.primesLE ⌊w⌋₊, (p : ℝ)⁻¹
  have hlog_j_le : Real.log (j : ℝ) ≤ (C + 1) * Real.log (Real.log (Real.log y)) := by
    have h1 : Real.log (j : ℝ) ≤ (j : ℝ) :=
      (Real.log_le_sub_one_of_pos hj_pos).trans (by linarith)
    nlinarith
  have hlog2_w_ge :
      Real.log (Real.log y) - (C + 2) * Real.log (Real.log (Real.log y)) ≤
        Real.log (Real.log w) := by
    have hlog_2j :
        Real.log (2 * (j : ℝ)) ≤ Real.log (Real.log (Real.log y)) + Real.log (j : ℝ) := by
      rw [Real.log_mul two_ne_zero hj_pos.ne']
      have hlog2_lt : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      linarith
    have hll : Real.log (Real.log y / (2 * (j : ℝ))) ≤ Real.log (Real.log w) :=
      Real.log_le_log (div_pos hlog_pos (by positivity)) hlog_w
    rw [Real.log_div hlog_pos.ne' (by positivity)] at hll
    linarith
  have hP_ge :
      Real.log (Real.log y) - (C + B + 3) * Real.log (Real.log (Real.log y)) ≤ P := by
    have hMert : -B ≤ P - Real.log (Real.log w) := (abs_le.mp (hB w hw_ge3)).1
    have hB_le : B ≤ B * Real.log (Real.log (Real.log y)) := by
      have := mul_le_mul_of_nonneg_left
        (by linarith : (1 : ℝ) ≤ Real.log (Real.log (Real.log y))) hB0
      linarith
    have hexpand : (C + B + 3) * Real.log (Real.log (Real.log y)) =
        (C + 2) * Real.log (Real.log (Real.log y)) + B * Real.log (Real.log (Real.log y)) +
          Real.log (Real.log (Real.log y)) := by ring
    linarith
  have hP_half : Real.log (Real.log y) / 2 ≤ P := by linarith
  have hP_pos : 0 < P := by linarith
  -- Bound `P ^ j - 2 * j * (j - 1) * P ^ (j - 2) ≥ (1 - δ) * P ^ j`
  have hdiag_step :
      (1 - δ) * P ^ j ≤ P ^ j - 2 * ((j * (j - 1) : ℕ) : ℝ) * P ^ (j - 2) := by
    rcases eq_or_lt_of_le hj1 with hj_eq1 | hj2
    · rw [← hj_eq1]
      simp only [Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, sub_zero, pow_one]
      have := mul_nonneg hδ.le hP_pos.le
      linarith
    · have hP_pow : P ^ j = P ^ (j - 2) * P ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hj2]
      have hcoeff : 2 * ((j * (j - 1) : ℕ) : ℝ) ≤ δ * P ^ 2 := by
        have hjj : ((j * (j - 1) : ℕ) : ℝ) ≤ (j : ℝ) ^ 2 := by
          have : j * (j - 1) ≤ j * j := Nat.mul_le_mul_left j (Nat.sub_le j 1)
          exact (by exact_mod_cast this :
            ((j * (j - 1) : ℕ) : ℝ) ≤ (j : ℝ) * j).trans_eq (sq _).symm
        have hj_sq : (j : ℝ) ^ 2 ≤ C ^ 2 * (Real.log (Real.log (Real.log y))) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hj_pos.le hjC 2
        have hP_sq : (Real.log (Real.log y)) ^ 2 / 4 ≤ P ^ 2 := by
          have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (Real.log y) / 2) hP_half 2
          linarith [show (Real.log (Real.log y) / 2) ^ 2 = (Real.log (Real.log y)) ^ 2 / 4 by ring]
        have hL_ge1 : Real.log (Real.log y) ≤ (Real.log (Real.log y)) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ Real.log (Real.log y))
            hL_pos.le
          linarith [sq (Real.log (Real.log y))]
        have hdiag' : 8 * C ^ 2 * (Real.log (Real.log (Real.log y))) ^ 2 ≤
            δ * Real.log (Real.log y) := by
          rw [← mul_div_assoc, div_le_iff₀ hL_pos] at hdiag; linarith
        have hd_le : δ * Real.log (Real.log y) ≤ δ * (Real.log (Real.log y)) ^ 2 :=
          mul_le_mul_of_nonneg_left hL_ge1 hδ.le
        have hdP : δ * ((Real.log (Real.log y)) ^ 2 / 4) ≤ δ * P ^ 2 :=
          mul_le_mul_of_nonneg_left hP_sq hδ.le
        have hring : δ * ((Real.log (Real.log y)) ^ 2 / 4) =
            (δ * (Real.log (Real.log y)) ^ 2) / 4 := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hP_pos.le (j - 2))
      rw [hP_pow]
      linarith [show P ^ (j - 2) * (δ * P ^ 2) = δ * (P ^ (j - 2) * P ^ 2) by ring]
  -- Bound `P ^ j ≥ (1 - δ) * (log₂ y) ^ j`
  have hP_pow_ge : (1 - δ) * (Real.log (Real.log y)) ^ j ≤ P ^ j := by
    set u := (C + B + 3) * Real.log (Real.log (Real.log y)) / Real.log (Real.log y)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by
      rw [div_le_one hL_pos]; linarith
    have hP_fac : Real.log (Real.log y) * (1 - u) ≤ P := by
      have : Real.log (Real.log y) * (1 - u) =
          Real.log (Real.log y) - (C + B + 3) * Real.log (Real.log (Real.log y)) := by
        simp only [u]; field_simp
      linarith
    have hju : (j : ℝ) * u ≤ δ := by
      calc (j : ℝ) * u
          ≤ (C * Real.log (Real.log (Real.log y))) * u :=
            mul_le_mul_of_nonneg_right hjC hu0
        _ = (C * (C + B + 3)) *
              ((Real.log (Real.log (Real.log y))) ^ 2 / Real.log (Real.log y)) := by
            simp only [u]; ring
        _ ≤ δ := hu
    calc (1 - δ) * (Real.log (Real.log y)) ^ j
        ≤ (1 - (j : ℝ) * u) * (Real.log (Real.log y)) ^ j :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL_pos.le j)
      _ ≤ (1 - u) ^ j * (Real.log (Real.log y)) ^ j :=
          mul_le_mul_of_nonneg_right (one_sub_pow_ge_one_sub_mul hu0 hu1 j)
            (pow_nonneg hL_pos.le j)
      _ = (Real.log (Real.log y) * (1 - u)) ^ j := by rw [mul_pow, mul_comm]
      _ ≤ P ^ j := pow_le_pow_left₀ (mul_nonneg hL_pos.le (by linarith)) hP_fac j
  -- Combine with `factorial_mul_sum_sqfreeOmegaSet_inv_ge` and `sum_sqfreeOmegaSet_log_ge`
  have hrecip_ge :
      (1 - δ) ^ 2 * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)) ≤
        ∑ b ∈ sqfreeOmegaSet j ⌊z⌋₊, (b : ℝ)⁻¹ := by
    have h1 := factorial_mul_sum_sqfreeOmegaSet_inv_ge hj1 (by linarith : 1 ≤ z)
    have h2 : (1 - δ) ^ 2 * (Real.log (Real.log y)) ^ j ≤
        (j.factorial : ℝ) * ∑ b ∈ sqfreeOmegaSet j ⌊z⌋₊, (b : ℝ)⁻¹ := by
      have hprod := mul_le_mul_of_nonneg_left hP_pow_ge (by linarith : 0 ≤ 1 - δ)
      have heq : (1 - δ) * ((1 - δ) * (Real.log (Real.log y)) ^ j) =
          (1 - δ) ^ 2 * (Real.log (Real.log y)) ^ j := by ring
      linarith
    rw [← mul_div_assoc, div_le_iff₀ hfac_pos]
    linarith
  have hlog_ge := sum_sqfreeOmegaSet_log_ge_of_theta_ge hX₀ htheta hC₂ hk2 hy_X₀
  have hcard_eq : (sqfreeOmegaSet k ⌊y⌋₊).card = squarefreeCardDistinctFactorsCount k y := by
    rw [squarefreeCardDistinctFactorsCount_def]
    refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_sqfreeOmegaSet, and_assoc]
  rw [hcard_eq] at hlog_ge
  have hrem_div : (C₂ * y) / (Real.log y * M) ≤ δ := by
    have hden_eq : Real.log y * M = y * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)) := by
      simp only [M]; field_simp
    rw [hden_eq]
    calc (C₂ * y) / (y * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)))
        = C₂ / ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ)) := by
          have hy_ne : y ≠ 0 := hy_pos.ne'
          field_simp
      _ ≤ C₂ / Real.sqrt (Real.log (Real.log y)) :=
          div_le_div_of_nonneg_left hC₂_pos.le (Real.sqrt_pos.mpr hL_pos) hL_pow_ge
      _ ≤ δ := hrem
  have hmain_ge :
      (1 - δ) ^ 3 * (Real.log y * M) ≤
        (1 - δ) * y * ∑ b ∈ sqfreeOmegaSet j ⌊z⌋₊, (b : ℝ)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hrecip_ge
      (mul_nonneg (by linarith) hy_pos.le : 0 ≤ (1 - δ) * y)
    have heq : (1 - δ) * y * ((1 - δ) ^ 2 * ((Real.log (Real.log y)) ^ j / (j.factorial : ℝ))) =
        (1 - δ) ^ 3 * (Real.log y * M) := by
      simp only [M]; field_simp
    linarith
  have hdiv_ge : (1 - δ) ^ 3 - δ ≤ (squarefreeCardDistinctFactorsCount k y : ℝ) / M := by
    have hlogM_pos : 0 < Real.log y * M := mul_pos hlog_pos hM_pos
    have h1 : (1 - δ) ^ 3 * (Real.log y * M) - C₂ * y ≤
        (squarefreeCardDistinctFactorsCount k y : ℝ) * Real.log y := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hlogM_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ hlogM_pos.ne'] at h2
    have h3 : ((squarefreeCardDistinctFactorsCount k y : ℝ) * Real.log y) / (Real.log y * M) =
        (squarefreeCardDistinctFactorsCount k y : ℝ) / M := by
      field_simp
    linarith
  have hpoly : 1 - ε ≤ (1 - δ) ^ 3 - δ := by
    have h1 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
      have : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
      have : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
      linarith
    linarith [hδ_le]
  linarith

/-! ### Main uniform Sathe–Selberg theorems -/

/-- Uniform Sathe–Selberg asymptotic for integers with exactly `k` distinct prime factors
in the range `1 ≤ k ≤ C * log (log (log y))`. -/
theorem uniform_satheSelberg_cardDistinctFactors {C : ℝ} (hC : 0 < C) :
    ∀ ε > 0, ∀ᶠ y : ℝ in Filter.atTop,
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ C * Real.log (Real.log (Real.log y)) →
        |(cardDistinctFactorsCount k y : ℝ) /
          (y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ)) - 1| ≤
          ε := by
  intro ε hε
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (16 : ℝ),
    eventually_abs_cardDistinctFactorsCount_one hε,
    eventually_upper_bound_ge_two C hε,
    eventually_lower_bound_ge_two hC hε] with y hylog hy hk1 hup hlo
  intro k hk_ge1 hkC
  rcases eq_or_lt_of_le hk_ge1 with hk_eq1 | hk_gt1
  · rw [← hk_eq1]; simpa using hk1.1
  · have hM_pos :
        0 < y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
      have hlog : 0 < Real.log y := by linarith
      have hll : 0 < Real.log (Real.log y) := Real.log_pos (by linarith)
      have hfac : (0 : ℝ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos (k - 1)
      positivity
    have hhi := hup k hk_gt1 hkC
    have hlo' : 1 - ε ≤ (cardDistinctFactorsCount k y : ℝ) /
        (y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
      refine (hlo k hk_gt1 hkC).trans (div_le_div_of_nonneg_right ?_ hM_pos.le)
      exact_mod_cast squarefreeCardDistinctFactorsCount_le_cardDistinctFactorsCount k y
    rw [abs_le]
    constructor <;> linarith

/-- Uniform Sathe–Selberg asymptotic for squarefree integers with exactly `k` distinct prime
factors in the range `1 ≤ k ≤ C * log (log (log y))`. -/
theorem uniform_satheSelberg_squarefree_cardDistinctFactors {C : ℝ} (hC : 0 < C) :
    ∀ ε > 0, ∀ᶠ y : ℝ in Filter.atTop,
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ C * Real.log (Real.log (Real.log y)) →
        |(squarefreeCardDistinctFactorsCount k y : ℝ) /
          (y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ)) - 1| ≤
          ε := by
  intro ε hε
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (16 : ℝ),
    eventually_abs_cardDistinctFactorsCount_one hε,
    eventually_upper_bound_ge_two C hε,
    eventually_lower_bound_ge_two hC hε] with y hylog hy hk1 hup hlo
  intro k hk_ge1 hkC
  rcases eq_or_lt_of_le hk_ge1 with hk_eq1 | hk_gt1
  · rw [← hk_eq1]; simpa using hk1.2
  · have hM_pos :
        0 < y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
      have hlog : 0 < Real.log y := by linarith
      have hll : 0 < Real.log (Real.log y) := Real.log_pos (by linarith)
      have hfac : (0 : ℝ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos (k - 1)
      positivity
    have hlo' := hlo k hk_gt1 hkC
    have hhi : (squarefreeCardDistinctFactorsCount k y : ℝ) /
        (y / Real.log y * (Real.log (Real.log y)) ^ (k - 1) / ((k - 1).factorial : ℝ)) ≤ 1 + ε := by
      refine (div_le_div_of_nonneg_right ?_ hM_pos.le).trans (hup k hk_gt1 hkC)
      exact_mod_cast squarefreeCardDistinctFactorsCount_le_cardDistinctFactorsCount k y
    rw [abs_le]
    constructor <;> linarith

end ArithmeticFunction
