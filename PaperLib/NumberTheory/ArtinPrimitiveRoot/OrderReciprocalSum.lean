/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Order-Reciprocal Sum for Artin's Primitive Root Conjecture

Defines the Murty--Srinivasan order-reciprocal summatory function
$$S_a(x) := \sum_{\substack{p < x \\ p \nmid a}} \frac{1}{\mathrm{ord}_p(a)}$$
for `a : ℤ` and `x : ℝ`, together with its elementary monotonicity, Chebyshev prime-counting upper
bounds, quantitative Mertens divergence lower bound for nonzero `a`, and unconditional failure of
$O(x^{1/4})$ growth at the trivial unit bases $a = \pm 1$.

Every declaration in this module is proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Int.artinOrderRecipSum`, `Int.artinOrderRecipSum_def`, `Int.artinOrderRecipSum_of_le_two`,
  `Int.artinOrderRecipSum_zero_left`, `Int.artinOrderRecipSum_nonneg`,
  `Int.artinOrderRecipSum_mono`, `Int.artinOrderRecipSum_le_primeCounting`,
  `Int.artinOrderRecipSum_isBigO_div_log`.
- `Int.mertensSecondSum_sub_primeFactors_le_artinOrderRecipSum`,
  `Int.tendsto_artinOrderRecipSum_atTop`.
- `Int.artinOrderRecipSum_one_eq_primeCounting`,
  `Int.half_primeCounting_le_artinOrderRecipSum_neg_one`,
  `Int.not_artinOrderRecipSum_isBigO_quarter_one`,
  `Int.not_artinOrderRecipSum_isBigO_quarter_neg_one`.

## References

* Sankar Sitaraman, *Note on Artin's Conjecture on Primitive Roots*, arXiv:2105.14012 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Int

open Asymptotics Filter Finset

/-! ### 1. Definition and Basic Order/Cut-Off Properties -/

private lemma orderOf_zmod_pos_and_le_pred {p : ℕ} (hp : p.Prime) {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    0 < orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ≤ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : IsUnit (a : ZMod p) :=
    isUnit_iff_ne_zero.mpr (by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd])
  have hpos : 0 < orderOf (a : ZMod p) := orderOf_pos_iff.mpr hu.isOfFinOrder
  have hdvd : orderOf (a : ZMod p) ∣ p - 1 := by
    rw [← hu.unit_spec, orderOf_units, ← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  exact ⟨hpos, Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd⟩

private lemma primesBelow_ceil_subset_primesLE_ceil_sub_one (x : ℝ) :
    Nat.primesBelow ⌈x⌉₊ = Nat.primesLE (⌈x⌉₊ - 1) :=
  Nat.primesBelow_eq_primesLE_sub_one ⌈x⌉₊

/-- Order-reciprocal sum $S_a(x) = \sum_{p < x,\, p \nmid a} 1 / \mathrm{ord}_p(a)$ over primes
`p < x` not dividing `a`. -/
@[expose] noncomputable def artinOrderRecipSum (a : ℤ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
    1 / (orderOf (a : ZMod p) : ℝ)

/-- Definitional unfolding of `Int.artinOrderRecipSum`. -/
theorem artinOrderRecipSum_def (a : ℤ) (x : ℝ) :
    artinOrderRecipSum a x =
      ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
        1 / (orderOf (a : ZMod p) : ℝ) :=
  rfl

/-- For `x ≤ 2`, no prime lies strictly below `x`, so `artinOrderRecipSum a x = 0`. -/
@[simp, grind =]
theorem artinOrderRecipSum_of_le_two (a : ℤ) {x : ℝ} (hx : x ≤ 2) :
    artinOrderRecipSum a x = 0 := by
  have hempty : Nat.primesBelow ⌈x⌉₊ = ∅ :=
    Finset.subset_empty.mp
      ((Nat.primesBelow_mono (Nat.ceil_le.mpr (by exact_mod_cast hx))).trans (by simp))
  simp [artinOrderRecipSum_def, hempty]

/-- Every prime divides `0`, so `artinOrderRecipSum 0 x = 0` for all `x : ℝ`. -/
@[simp, grind =]
theorem artinOrderRecipSum_zero_left (x : ℝ) : artinOrderRecipSum 0 x = 0 := by
  rw [artinOrderRecipSum_def]
  simp

/-- Nonnegativity of `Int.artinOrderRecipSum`. -/
theorem artinOrderRecipSum_nonneg (a : ℤ) (x : ℝ) : 0 ≤ artinOrderRecipSum a x := by
  rw [artinOrderRecipSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Monotonicity of `Int.artinOrderRecipSum a` in the cutoff `x : ℝ`. -/
theorem artinOrderRecipSum_mono (a : ℤ) : Monotone (artinOrderRecipSum a) := by
  intro x y hxy
  rw [artinOrderRecipSum_def, artinOrderRecipSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  exact Finset.filter_subset_filter _ (Nat.primesBelow_mono (Nat.ceil_mono hxy))

/-! ### 2. Chebyshev Upper Bound and Mertens Divergence Lower Bound -/

/-- Prime-counting upper bound: `artinOrderRecipSum a x ≤ Nat.primeCounting (⌈x⌉₊ - 1)`. -/
theorem artinOrderRecipSum_le_primeCounting (a : ℤ) (x : ℝ) :
    artinOrderRecipSum a x ≤ (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) := by
  rw [artinOrderRecipSum_def]
  calc
    ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
        1 / (orderOf (a : ZMod p) : ℝ)
        ≤ ∑ _p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hp_below, hpa⟩
          have hpos : (1 : ℝ) ≤ (orderOf (a : ZMod p) : ℝ) := by
            exact_mod_cast
              (orderOf_zmod_pos_and_le_pred (Nat.prime_of_mem_primesBelow hp_below) hpa).1
          exact (one_div_le_one_div_of_le zero_lt_one hpos).trans_eq one_div_one
    _ = (((Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).card : ℝ) := by simp
    _ ≤ ((Nat.primesBelow ⌈x⌉₊).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ = (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) := by
          rw [primesBelow_ceil_subset_primesLE_ceil_sub_one, Nat.primesLE_card_eq_primeCounting]

/-- Chebyshev upper bound `artinOrderRecipSum a x = O(x / log x)` as `x → ∞` for every
`a : ℤ`. -/
theorem artinOrderRecipSum_isBigO_div_log (a : ℤ) :
    (fun x : ℝ ↦ artinOrderRecipSum a x) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
  refine Asymptotics.isBigO_iff.mpr ⟨Real.log 4 + 1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one] with x hx2 hcheb
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hle_fl : ⌈x⌉₊ - 1 ≤ ⌊x⌋₊ := by
    by_cases h0 : ⌈x⌉₊ = 0
    · simp [h0]
    · refine Nat.le_floor ?_
      refine le_of_not_gt fun hlt ↦ ?_
      have hle : ⌈x⌉₊ ≤ ⌈x⌉₊ - 1 := Nat.ceil_le.mpr hlt.le
      omega
  rw [Real.norm_of_nonneg (artinOrderRecipSum_nonneg a x),
    Real.norm_of_nonneg (div_nonneg hx_pos.le hlog_pos.le)]
  calc
    artinOrderRecipSum a x ≤ (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) :=
      artinOrderRecipSum_le_primeCounting a x
    _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.monotone_primeCounting hle_fl)
    _ ≤ (Real.log 4 + 1) * x / Real.log x := hcheb
    _ = (Real.log 4 + 1) * (x / Real.log x) := by ring

/-- Elementary Mertens lower bound for any nonzero `a : ℤ`:
`EulerProduct.mertensSecondSum (⌈x⌉₊ - 1) - ∑_{p ∈ a.natAbs.primeFactors} 1 / p ≤
artinOrderRecipSum a x`. -/
theorem mertensSecondSum_sub_primeFactors_le_artinOrderRecipSum {a : ℤ} (ha : a ≠ 0) (x : ℝ) :
    EulerProduct.mertensSecondSum (⌈x⌉₊ - 1 : ℕ) -
        ∑ p ∈ a.natAbs.primeFactors, (1 / (p : ℝ)) ≤
      artinOrderRecipSum a x := by
  rw [EulerProduct.mertensSecondSum_eq, Nat.floor_natCast,
    ← primesBelow_ceil_subset_primesLE_ceil_sub_one, artinOrderRecipSum_def]
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesBelow ⌈x⌉₊)
    (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a) (f := fun p : ℕ ↦ 1 / (p : ℝ))]
  have hbad_le : ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ ¬ (p : ℤ) ∣ a),
      (1 / (p : ℝ)) ≤ ∑ p ∈ a.natAbs.primeFactors, (1 / (p : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_below, hdvd⟩
    rw [not_not] at hdvd
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primesBelow hp_below, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr ha⟩
  have hgood_le : ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
      (1 / (p : ℝ)) ≤
      ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
        1 / (orderOf (a : ZMod p) : ℝ) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_below, hpa⟩
    have hp_prime := Nat.prime_of_mem_primesBelow hp_below
    obtain ⟨hpos, hle⟩ := orderOf_zmod_pos_and_le_pred hp_prime hpa
    have hlt_p : (orderOf (a : ZMod p) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast hle.trans (Nat.sub_le p 1)
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) hlt_p
  linarith

/-- For every nonzero integer `a`, `artinOrderRecipSum a x → ∞` as `x → ∞`. -/
theorem tendsto_artinOrderRecipSum_atTop {a : ℤ} (ha : a ≠ 0) :
    Tendsto (artinOrderRecipSum a) Filter.atTop Filter.atTop := by
  set C : ℝ := ∑ p ∈ a.natAbs.primeFactors, (1 / (p : ℝ))
  have hmert_tend :
      Tendsto (fun x : ℝ ↦ EulerProduct.mertensSecondSum (⌈x⌉₊ - 1 : ℕ))
        Filter.atTop Filter.atTop := by
    have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hmert_log : Tendsto (fun x : ℝ ↦ EulerProduct.mertensSecondSum x)
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop] at hloglog ⊢
      intro B
      filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1)),
        hloglog (B + |EulerProduct.meisselMertensConstant| + 16)] with x hx hxlog
      have hx2 : 2 ≤ x := by
        have h1 : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        exact (h1.le.trans (Real.exp_le_exp.mpr
          (Real.one_lt_exp_iff.mpr zero_lt_one).le)).trans hx
      have hlog1 : 1 ≤ Real.log x := by
        calc
          1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp (Real.exp 1)) := Real.log_le_log (Real.exp_pos 1)
              (Real.exp_le_exp.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).le)
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
      have hbound := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2
      rw [abs_le] at hbound
      have h15 : 15 / Real.log x ≤ 15 := div_le_self (by norm_num) hlog1
      have hmin : -|EulerProduct.meisselMertensConstant| ≤ EulerProduct.meisselMertensConstant :=
        neg_abs_le _
      linarith [hbound.1]
    have hsub1 : Tendsto (fun x : ℝ ↦ ((⌈x⌉₊ - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [Filter.eventually_ge_atTop (max B 0 + 1)] with x hx
      have hxpos : 0 < x := by
        have : 0 ≤ max B 0 := le_max_right B 0
        linarith
      have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have hpos_ceil : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hxpos
      have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hpos_ceil, Nat.cast_one]
      have hB : B ≤ max B 0 := le_max_left B 0
      linarith
    exact hmert_log.comp hsub1
  rw [Filter.tendsto_atTop] at hmert_tend ⊢
  intro B
  filter_upwards [hmert_tend (B + C)] with x hx
  have hle := mertensSecondSum_sub_primeFactors_le_artinOrderRecipSum ha x
  dsimp only [C] at hx ⊢
  linarith

/-! ### 3. Exact Formulae and Non-`O(x^{1/4})` Growth at `a = ±1` -/

private lemma not_prime_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := fun hd ↦ by
  have h1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  have hp2 := hp.two_le
  omega

/-- Exact identity at `a = 1`: `artinOrderRecipSum 1 x = Nat.primeCounting (⌈x⌉₊ - 1)`. -/
theorem artinOrderRecipSum_one_eq_primeCounting (x : ℝ) :
    artinOrderRecipSum 1 x = (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) := by
  rw [artinOrderRecipSum_def]
  have hfilt : (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ (1 : ℤ)) =
      Nat.primesBelow ⌈x⌉₊ :=
    Finset.filter_true_of_mem fun p hp ↦ not_prime_dvd_one (Nat.prime_of_mem_primesBelow hp)
  have hterm : ∀ p ∈ Nat.primesBelow ⌈x⌉₊, 1 / (orderOf ((1 : ℤ) : ZMod p) : ℝ) = 1 := by
    intro p _
    simp
  rw [hfilt, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    primesBelow_ceil_subset_primesLE_ceil_sub_one, Nat.primesLE_card_eq_primeCounting]

/-- Chebyshev prime-counting lower bound at `a = -1`:
`(Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) / 2 ≤ artinOrderRecipSum (-1) x`. -/
theorem half_primeCounting_le_artinOrderRecipSum_neg_one (x : ℝ) :
    (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) / 2 ≤ artinOrderRecipSum (-1) x := by
  rw [artinOrderRecipSum_def]
  have hfilt : (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ (-1 : ℤ)) =
      Nat.primesBelow ⌈x⌉₊ :=
    Finset.filter_true_of_mem fun p hp ↦ fun hd ↦
      not_prime_dvd_one (Nat.prime_of_mem_primesBelow hp) (dvd_neg.mp hd)
  rw [hfilt]
  calc
    (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) / 2
        = ((Nat.primesBelow ⌈x⌉₊).card : ℝ) * (1 / 2) := by
          rw [primesBelow_ceil_subset_primesLE_ceil_sub_one, Nat.primesLE_card_eq_primeCounting]
          ring
    _ = ∑ _p ∈ Nat.primesBelow ⌈x⌉₊, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ Nat.primesBelow ⌈x⌉₊, 1 / (orderOf ((-1 : ℤ) : ZMod p) : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_prime := Nat.prime_of_mem_primesBelow hp
          have hdvd : orderOf ((-1 : ℤ) : ZMod p) ∣ 2 := by
            refine orderOf_dvd_of_pow_eq_one ?_
            simp
          have hpos : 0 < orderOf ((-1 : ℤ) : ZMod p) :=
            orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩)
          have hle2 : (orderOf ((-1 : ℤ) : ZMod p) : ℝ) ≤ 2 := by
            exact_mod_cast Nat.le_of_dvd (by decide) hdvd
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) hle2

private theorem not_primeCounting_ceil_sub_one_isBigO_quarter :
    ¬ ((fun x : ℝ ↦ (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ)) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  set C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog_littleO := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  have hev := (hlog_littleO.bound (show (0 : ℝ) < Real.log 2 / (2 * C₀) by positivity))
  have hex_x : ∃ x : ℝ, 6 ≤ x ∧
      ‖(Nat.primeCounting (⌈x⌉₊ - 1) : ℝ)‖ ≤ C * ‖x ^ ((1 : ℝ) / 4)‖ ∧
      ‖Real.log x‖ ≤ (Real.log 2 / (2 * C₀)) * ‖x ^ ((1 : ℝ) / 4)‖ := by
    have hfilt := (Filter.eventually_ge_atTop (6 : ℝ)).and (hC.and hev)
    exact hfilt.exists
  obtain ⟨x, hx6, hxC, hxlog⟩ := hex_x
  have hx_pos : 0 < x := by linarith
  have hceil_ge6 : 6 ≤ ⌈x⌉₊ := by
    have h6 : ((6 : ℕ) : ℝ) ≤ (⌈x⌉₊ : ℝ) := (by norm_num1; linarith : ((6 : ℕ) : ℝ) ≤ x).trans
      (Nat.le_ceil x)
    exact Nat.cast_le.mp h6
  have hN4 : 4 ≤ ⌈x⌉₊ - 1 := by omega
  have hN_ge_sub : x - 1 ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ ⌈x⌉₊ := by omega
    have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    rw [Nat.cast_sub h1, Nat.cast_one]
    linarith
  have hN_le_x : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
    refine le_of_not_gt fun hgt ↦ ?_
    have hle : ⌈x⌉₊ ≤ ⌈x⌉₊ - 1 := Nat.ceil_le.mpr hgt.le
    omega
  have hN_pos : (0 : ℝ) < ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
    refine Real.log_pos ?_
    have : ((4 : ℕ) : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hN4
    linarith
  have hlogN_le : Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ Real.log x :=
    Real.log_le_log hN_pos hN_le_x
  have hpi_lo : (x / 2) * Real.log 2 / Real.log x ≤ (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le hN4
    calc
      (x / 2) * Real.log 2 / Real.log x
          ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) * Real.log 2 / Real.log x :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le)
              (Real.log_nonneg (by linarith))
      _ ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) * Real.log 2 / Real.log ((⌈x⌉₊ - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg hN_pos.le (Real.log_pos one_lt_two).le)
              hlogN_pos hlogN_le
      _ ≤ (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) := hcheb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hxC
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hxlog
  have hpi_hi : (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) ≤ C₀ * x ^ ((1 : ℝ) / 4) :=
    hxC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hx_pos.le _))
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx14_pos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
  have hx_le_half : (x / 2) * Real.log 2 ≤
      C₀ * x ^ ((1 : ℝ) / 4) * ((Real.log 2 / (2 * C₀)) * x ^ ((1 : ℝ) / 4)) := by
    calc
      (x / 2) * Real.log 2 ≤ (Nat.primeCounting (⌈x⌉₊ - 1) : ℝ) * Real.log x :=
        (div_le_iff₀ hlog_pos).mp hpi_lo
      _ ≤ (C₀ * x ^ ((1 : ℝ) / 4)) * ((Real.log 2 / (2 * C₀)) * x ^ ((1 : ℝ) / 4)) :=
        mul_le_mul hpi_hi hxlog hlog_pos.le (by positivity)
  have hrhs_eq :
      C₀ * x ^ ((1 : ℝ) / 4) * ((Real.log 2 / (2 * C₀)) * x ^ ((1 : ℝ) / 4)) =
        (Real.log 2 / 2) * Real.sqrt x := by
    have hsqrt : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
      rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
      norm_num
    calc
      C₀ * x ^ ((1 : ℝ) / 4) * ((Real.log 2 / (2 * C₀)) * x ^ ((1 : ℝ) / 4))
          = (C₀ * (Real.log 2 / (2 * C₀))) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) := by ring
      _ = (Real.log 2 / 2) * Real.sqrt x := by
            rw [hsqrt]
            field_simp [hC₀_pos.ne']
  rw [hrhs_eq] at hx_le_half
  have hsqrt_ge : Real.sqrt x < x := by
    have h2 : 1 < Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    nlinarith [Real.mul_self_sqrt hx_pos.le]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- At `a = 1`, `artinOrderRecipSum 1 x` fails `O(x ^ (1 / 4))`. -/
theorem not_artinOrderRecipSum_isBigO_quarter_one :
    ¬ ((fun x : ℝ ↦ artinOrderRecipSum 1 x) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) := by
  intro hO
  apply not_primeCounting_ceil_sub_one_isBigO_quarter
  refine hO.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact artinOrderRecipSum_one_eq_primeCounting x

/-- At `a = -1`, `artinOrderRecipSum (-1) x` fails `O(x ^ (1 / 4))`. -/
theorem not_artinOrderRecipSum_isBigO_quarter_neg_one :
    ¬ ((fun x : ℝ ↦ artinOrderRecipSum (-1) x) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) := by
  intro hO
  apply not_primeCounting_ceil_sub_one_isBigO_quarter
  refine Asymptotics.IsBigO.trans ?_ (hO.const_mul_left 2)
  refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (artinOrderRecipSum_nonneg (-1) x)), one_mul]
  linarith [half_primeCounting_le_artinOrderRecipSum_neg_one x]

end Int
