module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Primorial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.Chebyshev

/-!
# Maximal Order of the Divisor Function and Highly Composite Numbers

This module formalizes Ramanujan's highly composite numbers (`Nat.IsHighlyComposite`) together with
the Wigert–Ramanujan maximal-order theorem for the divisor-counting function
`n ↦ n.divisors.card`:
\[
  \tau(n) \le 2^{(1 + o(1)) \frac{\log n}{\log \log n}} \qquad (n \to \infty),
\]
including the asymptotic little-$o$ exponent form $\tau(n) = n^{o(1)}$, and proves sharpness up to
the $1 + o(1)$ factor along primorials `primorial k` and along highly composite numbers via
Chebyshev's elementary bounds for $\theta(x)$ (requiring neither the Prime Number Theorem nor
external axioms).

## Main declarations

- **Highly composite numbers (`Nat.IsHighlyComposite`)**:
  `Nat.IsHighlyComposite`, `Nat.isHighlyComposite_def`, `Nat.isHighlyComposite_iff`,
  `Nat.instDecidablePredIsHighlyComposite`, `Nat.IsHighlyComposite.pos`,
  `Nat.IsHighlyComposite.ne_zero`, `Nat.IsHighlyComposite.card_divisors_lt`,
  `Nat.exists_isHighlyComposite_le_and_card_divisors_ge`, `Nat.exists_isHighlyComposite_ge`, plus
  positive and negative witnesses (`1, 2, 4, 6, 12` versus `0, 3, 8, 30`).
- **Wigert–Ramanujan upper bound**:
  `Nat.eventually_card_divisors_le_two_rpow_log_div_log_log`,
  `Nat.exists_tendsto_zero_card_divisors_le_two_rpow`,
  `Nat.tendsto_log_card_divisors_div_log`,
  `Nat.isLittleO_log_card_divisors_log`,
  `Nat.eventually_card_divisors_le_rpow`,
  `Nat.exists_tendsto_zero_card_divisors_le_rpow`.
- **Sharpness along primorials and highly composite numbers**:
  `Nat.card_divisors_primorial`,
  `Nat.eventually_primorial_two_rpow_le_card_divisors`,
  `Nat.frequently_primorial_two_rpow_le_card_divisors`,
  `Nat.frequently_isHighlyComposite_two_rpow_le_card_divisors`,
  `Nat.not_eventually_card_divisors_le_two_rpow_of_lt_one`,
  `Nat.exists_gt_card_divisors_odd`.

## References

* Stijn Cambie, *Solution of Erdős problem $\# 443$*, arXiv:2607.25928 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Real
open scoped Topology

/-! ### Elementary Analytic Helpers -/

section AnalyticHelpers

private lemma exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < 16 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    ring
  have hexp_lt : Real.exp 1 < Real.log 16 := by linarith
  calc
    Real.exp (Real.exp 1) < Real.exp (Real.log 16) := Real.exp_strictMono hexp_lt
    _ = 16 := Real.exp_log (by norm_num)

private lemma two_lt_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 2 < Real.log x := by
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  calc
    (2 : ℝ) < 4 * Real.log 2 := by linarith
    _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; ring
    _ ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)

private lemma div_log_mono_of_exp_one_le {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlog_u_ge : 1 ≤ Real.log u := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) hu
  have hlog_u_pos : 0 < Real.log u := zero_lt_one.trans_le hlog_u_ge
  have hlog_v_pos : 0 < Real.log v := hlog_u_pos.trans_le (Real.log_le_log hu_pos huv)
  have hsub : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (_root_.div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hsub
  have hu_mul : u * (Real.log v - Real.log u) ≤ v - u := by
    calc
      u * (Real.log v - Real.log u) ≤ u * (v / u - 1) :=
        mul_le_mul_of_nonneg_left hsub hu_pos.le
      _ = v - u := by field_simp [hu_pos.ne']
  have hv_sub_nonneg : 0 ≤ v - u := sub_nonneg.mpr huv
  have hbound : u * Real.log v - u * Real.log u ≤ (v - u) * Real.log u := by
    calc
      u * Real.log v - u * Real.log u = u * (Real.log v - Real.log u) := by ring
      _ ≤ v - u := hu_mul
      _ ≤ (v - u) * Real.log u := le_mul_of_one_le_right hv_sub_nonneg hlog_u_ge
  have hcross : u * Real.log v ≤ v * Real.log u := by linarith
  exact (div_le_div_iff₀ hlog_u_pos hlog_v_pos).mpr hcross

private lemma log_div_log_log_mono_of_sixteen_le {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hx_pos : 0 < x := by linarith
  have hlog_x_ge : Real.exp 1 ≤ Real.log x := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) (exp_exp_one_lt_sixteen.le.trans hx)
  exact div_log_mono_of_exp_one_le hlog_x_ge (Real.log_le_log hx_pos hxy)

private lemma log_mul_log_div_rpow_tendsto_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun y : ℝ ↦ Real.log (3 * y) * Real.log y / y ^ η) atTop (𝓝 0) := by
  have hr : 0 < η / 2 := half_pos hη
  have h1 : Tendsto (fun y : ℝ ↦ Real.log y / y ^ (η / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h3 : Tendsto (fun y : ℝ ↦ Real.log 3 / y ^ (η / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr)
  have h2 : Tendsto (fun y : ℝ ↦ Real.log (3 * y) / y ^ (η / 2)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun y : ℝ ↦ Real.log 3 / y ^ (η / 2) + Real.log y / y ^ (η / 2))
        atTop (𝓝 (0 + 0)) := h3.add h1
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.log_mul (by norm_num) hy.ne', add_div]
  have hmul : Tendsto (fun y : ℝ ↦
      (Real.log (3 * y) / y ^ (η / 2)) * (Real.log y / y ^ (η / 2))) atTop (𝓝 (0 * 0)) :=
    h2.mul h1
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy_pos : 0 < y ^ (η / 2) := Real.rpow_pos_of_pos hy _
  calc
    Real.log (3 * y) / y ^ (η / 2) * (Real.log y / y ^ (η / 2))
        = Real.log (3 * y) * Real.log y / (y ^ (η / 2) * y ^ (η / 2)) := by ring
    _ = Real.log (3 * y) * Real.log y / y ^ η := by
      rw [← Real.rpow_add hy, add_halves]

end AnalyticHelpers

namespace Nat

/-! ### Highly Composite Numbers and Minimal Domination -/

section HighlyComposite

/-- A natural number `n` is *highly composite* if `0 < n` and every positive integer `m < n` has
strictly fewer positive divisors than `n`. -/
def IsHighlyComposite (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card

/-- Definitional equality for `Nat.IsHighlyComposite`. -/
theorem isHighlyComposite_def (n : ℕ) :
    IsHighlyComposite n =
      (0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card) := rfl

@[simp, grind =]
theorem isHighlyComposite_iff {n : ℕ} :
    IsHighlyComposite n ↔
      0 < n ∧ ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card := Iff.rfl

/-- Computable decidability of `Nat.IsHighlyComposite`. -/
instance instDecidablePredIsHighlyComposite : DecidablePred IsHighlyComposite := fun n ↦
  decidable_of_iff (0 < n ∧ ∀ m < n, 0 < m → m.divisors.card < n.divisors.card) (by
    simp only [isHighlyComposite_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm hlt ↦ h2 m hlt hm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hlt hm ↦ h2 m hm hlt⟩⟩)

/-- Every highly composite number is positive. -/
theorem IsHighlyComposite.pos {n : ℕ} (h : IsHighlyComposite n) : 0 < n := h.1

/-- Every highly composite number is nonzero. -/
theorem IsHighlyComposite.ne_zero {n : ℕ} (h : IsHighlyComposite n) : n ≠ 0 := h.pos.ne'

/-- Any positive integer strictly below a highly composite number `n` has strictly fewer divisors
than `n`. -/
theorem IsHighlyComposite.card_divisors_lt {m n : ℕ} (hn : IsHighlyComposite n)
    (hm_pos : 0 < m) (hm_lt : m < n) : m.divisors.card < n.divisors.card :=
  hn.2 m hm_pos hm_lt

/-- Every positive integer `n` is dominated by a highly composite number `h ≤ n` having at least as
many divisors as `n` (namely the least positive `m` with `n.divisors.card ≤ m.divisors.card`). -/
theorem exists_isHighlyComposite_le_and_card_divisors_ge {n : ℕ} (hn : 0 < n) :
    ∃ h : ℕ, h ≤ n ∧ IsHighlyComposite h ∧ n.divisors.card ≤ h.divisors.card := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ n.divisors.card ≤ m.divisors.card := ⟨n, hn, le_rfl⟩
  let h := Nat.find hex
  have hh : 0 < h ∧ n.divisors.card ≤ h.divisors.card := Nat.find_spec hex
  have hh_le : h ≤ n := Nat.find_min' hex ⟨hn, le_rfl⟩
  refine ⟨h, hh_le, ⟨hh.1, fun m hm_pos hm_lt ↦ ?_⟩, hh.2⟩
  by_contra! hge
  exact Nat.find_min hex hm_lt ⟨hm_pos, hh.2.trans hge⟩

section Witnesses

/-- `1` is highly composite. -/
theorem isHighlyComposite_one : IsHighlyComposite 1 := by decide

/-- `2` is highly composite. -/
theorem isHighlyComposite_two : IsHighlyComposite 2 := by decide

/-- `4` is highly composite. -/
theorem isHighlyComposite_four : IsHighlyComposite 4 := by decide

/-- `6` is highly composite. -/
theorem isHighlyComposite_six : IsHighlyComposite 6 := by decide

/-- `12` is highly composite. -/
theorem isHighlyComposite_twelve : IsHighlyComposite 12 := by decide

/-- `0` is not highly composite. -/
theorem not_isHighlyComposite_zero : ¬ IsHighlyComposite 0 := by decide

/-- `3` is not highly composite (`τ(3) = 2 = τ(2)`). -/
theorem not_isHighlyComposite_three : ¬ IsHighlyComposite 3 := by decide

/-- `8` is not highly composite (`τ(8) = 4 = τ(6)`). -/
theorem not_isHighlyComposite_eight : ¬ IsHighlyComposite 8 := by decide

/-- `30` is not highly composite (`τ(30) = 8 = τ(24)`). -/
theorem not_isHighlyComposite_thirty : ¬ IsHighlyComposite 30 := by decide

end Witnesses

end HighlyComposite

/-! ### Wigert–Ramanujan Upper Bound -/

section UpperBound

private lemma card_divisors_div_rpow_le {n : ℕ} (hn : 16 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    let t := (1 + δ) * Real.log 2 / Real.log (Real.log (n : ℝ))
    let Z := Real.log (n : ℝ) ^ (1 / (1 + δ))
    (n.divisors.card : ℝ) / (n : ℝ) ^ t ≤
      Real.exp (Z * Real.log (3 * Real.log (n : ℝ))) := by
  intro t Z
  have h16_le : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_gt_two : 2 < Real.log (n : ℝ) := two_lt_log_of_sixteen_le h16_le
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogn_gt_one : 1 < Real.log (n : ℝ) := by linarith
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt_one
  have ht_pos : 0 < t := by positivity
  have hZ_pos : 0 < Z := Real.rpow_pos_of_pos hlogn_pos _
  have hZt : Z ^ t = 2 := by
    have hpow_eq : (1 / (1 + δ)) * t = Real.log 2 / Real.log (Real.log (n : ℝ)) := by
      dsimp [t]
      field_simp [(by linarith : 1 + δ ≠ 0)]
    calc
      Z ^ t = Real.log (n : ℝ) ^ ((1 / (1 + δ)) * t) := (Real.rpow_mul hlogn_pos.le _ _).symm
      _ = Real.exp (Real.log (Real.log (n : ℝ)) * (Real.log 2 / Real.log (Real.log (n : ℝ)))) := by
        rw [hpow_eq, Real.rpow_def_of_pos hlogn_pos]
      _ = Real.exp (Real.log 2) := by
        congr 1
        field_simp [hloglogn_pos.ne']
      _ = 2 := Real.exp_log zero_lt_two
  have hfactor : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ t) ^ n.factorization p) = (n : ℝ) ^ t := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm t,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    have hcast : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p)) = (n : ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm
    rw [hcast]
  have hratio : (n.divisors.card : ℝ) / (n : ℝ) ^ t =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p := by
    rw [Nat.card_divisors (by omega), Nat.cast_prod, ← hfactor, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp
  rw [hratio, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ ↦ (p : ℝ) < Z)]
  have hsmall : ∀ p ∈ n.primeFactors, (p : ℝ) < Z →
      (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p ≤ 3 * Real.log (n : ℝ) := by
    intro p hp _
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_two : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_one : (1 : ℝ) ≤ (p : ℝ) ^ t := Real.one_le_rpow (by linarith) ht_pos.le
    have hdenom : 1 ≤ ((p : ℝ) ^ t) ^ n.factorization p := one_le_pow₀ hp_one
    have hpow_le_n : (2 : ℝ) ^ n.factorization p ≤ (n : ℝ) := by
      have hp_pow_le : p ^ n.factorization p ≤ n := Nat.ordProj_le p (by omega)
      calc
        (2 : ℝ) ^ n.factorization p ≤ (p : ℝ) ^ n.factorization p :=
          pow_le_pow_left₀ zero_le_two hp_two _
        _ ≤ (n : ℝ) := by exact_mod_cast hp_pow_le
    have ha_mul : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow_le_n
      rwa [Real.log_pow] at h
    have ha_le : (n.factorization p : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hnum : (n.factorization p + 1 : ℝ) ≤ 3 * Real.log (n : ℝ) := by linarith
    exact (_root_.div_le_self (by positivity) hdenom).trans hnum
  have hlarge : ∀ p ∈ n.primeFactors, ¬ ((p : ℝ) < Z) →
      (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p ≤ 1 := by
    intro p hp hge
    have hpZ : Z ≤ (p : ℝ) := le_of_not_gt hge
    have htwo_le : (2 : ℝ) ≤ (p : ℝ) ^ t := by
      rw [← hZt]
      exact Real.rpow_le_rpow hZ_pos.le hpZ ht_pos.le
    have hnum_le : (n.factorization p + 1 : ℝ) ≤ ((p : ℝ) ^ t) ^ n.factorization p := by
      have he : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
      exact (by exact_mod_cast he : (n.factorization p + 1 : ℝ) ≤
        (2 : ℝ) ^ n.factorization p).trans (pow_le_pow_left₀ zero_le_two htwo_le _)
    have hdenom_pos : 0 < ((p : ℝ) ^ t) ^ n.factorization p := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    exact (div_le_one hdenom_pos).mpr hnum_le
  have hprod1 : (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z),
      (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p) ≤
      (3 * Real.log (n : ℝ)) ^ (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z)).card := by
    calc
      (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z),
          (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p)
          ≤ ∏ _p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z), (3 * Real.log (n : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact hsmall p hp.1 hp.2
      _ = (3 * Real.log (n : ℝ)) ^
            (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z)).card := by
        simp
  have hprod2 : (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ ((p : ℝ) < Z)),
      (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact hlarge p hp.1 hp.2
  have hcard_le : ((n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z)).card : ℝ) ≤ Z := by
    have hsub : n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z) ⊆ Finset.Icc 1 ⌊Z⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, Nat.le_floor hp.2.le⟩
    have hnat : (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z)).card ≤ ⌊Z⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hZ_pos.le)
  have h3log_ge_one : 1 ≤ 3 * Real.log (n : ℝ) := by linarith
  have h3log_pos : 0 < 3 * Real.log (n : ℝ) := by linarith
  calc
    (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z),
        (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p) *
      (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ ((p : ℝ) < Z)),
        (n.factorization p + 1 : ℝ) / ((p : ℝ) ^ t) ^ n.factorization p)
        ≤ (3 * Real.log (n : ℝ)) ^
            (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z)).card * 1 :=
      mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
    _ = (3 * Real.log (n : ℝ)) ^
          ((n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < Z)).card : ℝ) := by
      rw [mul_one, Real.rpow_natCast]
    _ ≤ (3 * Real.log (n : ℝ)) ^ Z := Real.rpow_le_rpow_of_exponent_le h3log_ge_one hcard_le
    _ = Real.exp (Real.log (3 * Real.log (n : ℝ)) * Z) := Real.rpow_def_of_pos h3log_pos Z
    _ = Real.exp (Z * Real.log (3 * Real.log (n : ℝ))) := by ring_nf

/-- Wigert–Ramanujan maximal-order upper bound for the divisor function: for every
$\varepsilon > 0$, eventually as $n \to \infty$,
\[
  \tau(n) \le 2^{(1 + \varepsilon)\,\frac{\log n}{\log \log n}}.
\] -/
theorem eventually_card_divisors_le_two_rpow_log_div_log_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) ≤
        (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let α := 1 / (1 + δ)
  have hη : 0 < 1 - α := by
    have : α < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_err : ∀ᶠ n : ℕ in atTop,
      Real.log (3 * Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) /
        Real.log (n : ℝ) ^ (1 - α) ≤ δ * Real.log 2 :=
    (log_mul_log_div_rpow_tendsto_zero hη).comp htend_log |>.eventually
      (eventually_le_nhds (by positivity [Real.log_pos one_lt_two]))
  filter_upwards [eventually_ge_atTop (16 : ℕ), hev_err] with n hn herr
  have h16_le : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_gt_one : 1 < Real.log (n : ℝ) := by
    have := two_lt_log_of_sixteen_le h16_le
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt_one
  let t := (1 + δ) * Real.log 2 / Real.log (Real.log (n : ℝ))
  let Z := Real.log (n : ℝ) ^ α
  have hratio := card_divisors_div_rpow_le hn hδ
  dsimp only at hratio
  have hZ_eq : Real.log (n : ℝ) ^ (1 / (1 + δ)) = Z := rfl
  rw [hZ_eq] at hratio
  have hrpow_pos : 0 < (n : ℝ) ^ t := by positivity
  have hexp_bound : Z * Real.log (3 * Real.log (n : ℝ)) ≤
      δ * Real.log 2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    have hrpow_eq : Real.log (n : ℝ) ^ (1 : ℝ) =
        Real.log (n : ℝ) ^ α * Real.log (n : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hlogn_pos, add_sub_cancel]
    rw [Real.rpow_one] at hrpow_eq
    have hrpow_rem_pos : 0 < Real.log (n : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hlogn_pos _
    have h1 : Real.log (3 * Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ)) ≤
        (δ * Real.log 2) * Real.log (n : ℝ) ^ (1 - α) :=
      (div_le_iff₀ hrpow_rem_pos).mp herr
    have h2 : Z * (Real.log (3 * Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ))) ≤
        Z * ((δ * Real.log 2) * Real.log (n : ℝ) ^ (1 - α)) :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hlogn_pos.le _)
    have h3 : (Z * Real.log (3 * Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) ≤
        δ * Real.log 2 * Real.log (n : ℝ) := by
      calc
        (Z * Real.log (3 * Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ))
            = Z * (Real.log (3 * Real.log (n : ℝ)) * Real.log (Real.log (n : ℝ))) := by ring
        _ ≤ Z * ((δ * Real.log 2) * Real.log (n : ℝ) ^ (1 - α)) := h2
        _ = δ * Real.log 2 * (Z * Real.log (n : ℝ) ^ (1 - α)) := by ring
        _ = δ * Real.log 2 * Real.log (n : ℝ) := by rw [← hrpow_eq]
    exact (le_div_iff₀ hloglogn_pos).mpr h3
  have hnt_eq : (n : ℝ) ^ t =
      (2 : ℝ) ^ ((1 + δ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n),
      Real.rpow_def_of_pos zero_lt_two]
    congr 1
    dsimp [t]
    ring
  have hexp_pow : Real.exp (Z * Real.log (3 * Real.log (n : ℝ))) ≤
      (2 : ℝ) ^ (δ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    calc
      Real.exp (Z * Real.log (3 * Real.log (n : ℝ)))
          ≤ Real.exp (δ * Real.log 2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr hexp_bound
      _ = (2 : ℝ) ^ (δ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
        rw [Real.rpow_def_of_pos zero_lt_two]
        congr 1
        ring
  calc
    (n.divisors.card : ℝ) = ((n.divisors.card : ℝ) / (n : ℝ) ^ t) * (n : ℝ) ^ t := by
      field_simp [hrpow_pos.ne']
    _ ≤ (2 : ℝ) ^ (δ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          (2 : ℝ) ^ ((1 + δ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      refine mul_le_mul (hratio.trans hexp_pow) hnt_eq.le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1
      dsimp [δ]
      ring

/-- Function form of the Wigert–Ramanujan upper bound: there exists a nonnegative function
`o : ℕ → ℝ` tending to `0` at `atTop` such that for all `n ≥ 16`,
`n.divisors.card ≤ 2 ^ ((1 + o n) * log n / log (log n))`. -/
theorem exists_tendsto_zero_card_divisors_le_two_rpow :
    ∃ o : ℕ → ℝ, (∀ n : ℕ, 0 ≤ o n) ∧ Tendsto o atTop (𝓝 0) ∧
      ∀ n : ℕ, 16 ≤ n →
        (n.divisors.card : ℝ) ≤
          (2 : ℝ) ^ ((1 + o n) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  let o : ℕ → ℝ := fun n ↦
    max 0 (Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) /
      (Real.log 2 * Real.log (n : ℝ)) - 1)
  refine ⟨o, fun n ↦ le_max_left _ _, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (eventually_card_divisors_le_two_rpow_log_div_log_log (half_pos hε)).and
      (eventually_ge_atTop (16 : ℕ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hle, h16⟩ := hN n hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogn_gt_one : 1 < Real.log (n : ℝ) := by
      have := two_lt_log_of_sixteen_le (by exact_mod_cast h16 : (16 : ℝ) ≤ (n : ℝ))
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt_one
    have hcard_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hlog_le : Real.log (n.divisors.card : ℝ) ≤
        ((1 + ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * Real.log 2 := by
      have h := Real.log_le_log hcard_pos hle
      rwa [Real.log_rpow zero_lt_two] at h
    have hval_le : Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) /
        (Real.log 2 * Real.log (n : ℝ)) - 1 ≤ ε / 2 := by
      have hden_pos : 0 < Real.log 2 * Real.log (n : ℝ) := mul_pos hlog2_pos hlogn_pos
      have hmul : Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          (1 + ε / 2) * (Real.log 2 * Real.log (n : ℝ)) := by
        calc
          Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ))
              ≤ ((1 + ε / 2) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) * Real.log 2) *
                  Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog_le hloglogn_pos.le
          _ = (1 + ε / 2) * (Real.log 2 * Real.log (n : ℝ)) := by
            field_simp [hloglogn_pos.ne']
      have hdiv : Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) /
          (Real.log 2 * Real.log (n : ℝ)) ≤ 1 + ε / 2 :=
        (div_le_iff₀ hden_pos).mpr hmul
      linarith
    have ho_nonneg : 0 ≤ o n := le_max_left _ _
    have ho_le : o n ≤ ε / 2 := max_le (by linarith) hval_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ho_nonneg]
    linarith
  · intro n hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogn_gt_one : 1 < Real.log (n : ℝ) := by
      have := two_lt_log_of_sixteen_le (by exact_mod_cast hn : (16 : ℝ) ≤ (n : ℝ))
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt_one
    have hcard_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hsub : Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) /
        (Real.log 2 * Real.log (n : ℝ)) - 1 ≤ o n := le_max_right _ _
    have hexp_le : Real.log (n.divisors.card : ℝ) / Real.log 2 ≤
        (1 + o n) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) /
          (Real.log 2 * Real.log (n : ℝ)) ≤ 1 + o n := by linarith
      have h2 : Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          (1 + o n) * (Real.log 2 * Real.log (n : ℝ)) :=
        (div_le_iff₀ (mul_pos hlog2_pos hlogn_pos)).mp h1
      have h3 : (Real.log (n.divisors.card : ℝ) / Real.log 2) * Real.log (Real.log (n : ℝ)) ≤
          (1 + o n) * Real.log (n : ℝ) := by
        calc
          (Real.log (n.divisors.card : ℝ) / Real.log 2) * Real.log (Real.log (n : ℝ))
              = (Real.log (n.divisors.card : ℝ) * Real.log (Real.log (n : ℝ))) / Real.log 2 := by
            ring
          _ ≤ ((1 + o n) * (Real.log 2 * Real.log (n : ℝ))) / Real.log 2 :=
            div_le_div_of_nonneg_right h2 hlog2_pos.le
          _ = (1 + o n) * Real.log (n : ℝ) := by field_simp [hlog2_pos.ne']
      exact (le_div_iff₀ hloglogn_pos).mpr h3
    calc
      (n.divisors.card : ℝ) = Real.exp (Real.log (n.divisors.card : ℝ)) :=
        (Real.exp_log hcard_pos).symm
      _ = (2 : ℝ) ^ (Real.log (n.divisors.card : ℝ) / Real.log 2) := by
        rw [Real.rpow_def_of_pos zero_lt_two]
        congr 1
        field_simp [hlog2_pos.ne']
      _ ≤ (2 : ℝ) ^ ((1 + o n) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le

/-- The ratio `log (τ(n)) / log n` tends to `0` as `n → ∞`. -/
theorem tendsto_log_card_divisors_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog_inv : Tendsto (fun n : ℕ ↦ 2 * Real.log 2 / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have htend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop htend
  have hev := (eventually_card_divisors_le_two_rpow_log_div_log_log zero_lt_one).and
    ((hlog_inv.eventually (eventually_lt_nhds hε)).and (eventually_ge_atTop (16 : ℕ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hle, htail, h16⟩ := hN n hn
  have hlogn_gt_two : 2 < Real.log (n : ℝ) :=
    two_lt_log_of_sixteen_le (by exact_mod_cast h16 : (16 : ℝ) ≤ (n : ℝ))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hcard_one_le : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hlog_card_nonneg : 0 ≤ Real.log (n.divisors.card : ℝ) := Real.log_nonneg hcard_one_le
  have hlog_card_le : Real.log (n.divisors.card : ℝ) ≤
      2 * Real.log 2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    have h := Real.log_le_log (by linarith) hle
    rw [Real.log_rpow zero_lt_two] at h
    calc
      Real.log (n.divisors.card : ℝ)
          ≤ ((1 + (1 : ℝ)) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * Real.log 2 := h
      _ = 2 * Real.log 2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by ring
  have hdiv_le : Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ) ≤
      2 * Real.log 2 / Real.log (Real.log (n : ℝ)) := by
    have hmul : Real.log (n.divisors.card : ℝ) ≤
        (2 * Real.log 2 / Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by
      calc
        Real.log (n.divisors.card : ℝ)
            ≤ 2 * Real.log 2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := hlog_card_le
        _ = (2 * Real.log 2 / Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) := by ring
    exact (div_le_iff₀ hlogn_pos).mpr hmul
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_card_nonneg hlogn_pos.le)]
  exact hdiv_le.trans_lt htail

/-- Little-$o$ logarithmic form of the maximal divisor-order bound:
$\log \tau(n) = o(\log n)$ as $n \to \infty$. -/
theorem isLittleO_log_card_divisors_log :
    (fun n : ℕ ↦ Real.log (n.divisors.card : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr tendsto_log_card_divisors_div_log
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn h0
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact absurd h0 hpos.ne'

/-- Classical subpolynomial divisor bound: for every $\varepsilon > 0$, eventually as
$n \to \infty$, $\tau(n) \le n^\varepsilon$. -/
theorem eventually_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.divisors.card : ℝ) ≤ (n : ℝ) ^ ε := by
  have hev := (tendsto_log_card_divisors_div_log.eventually (eventually_le_nhds hε)).and
    (eventually_ge_atTop (2 : ℕ))
  filter_upwards [hev] with n ⟨hratio, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcard_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hlog_le : Real.log (n.divisors.card : ℝ) ≤ ε * Real.log (n : ℝ) :=
    (div_le_iff₀ hlog_pos).mp hratio
  calc
    (n.divisors.card : ℝ) = Real.exp (Real.log (n.divisors.card : ℝ)) :=
      (Real.exp_log hcard_pos).symm
    _ ≤ Real.exp (ε * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog_le
    _ = (n : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

/-- Function form $\tau(n) = n^{o(1)}$: there exists a nonnegative function `o : ℕ → ℝ` tending to
`0` such that `n.divisors.card ≤ (n : ℝ) ^ o n` for all `n ≥ 2`. -/
theorem exists_tendsto_zero_card_divisors_le_rpow :
    ∃ o : ℕ → ℝ, (∀ n : ℕ, 0 ≤ o n) ∧ Tendsto o atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 ≤ n → (n.divisors.card : ℝ) ≤ (n : ℝ) ^ o n := by
  let o : ℕ → ℝ := fun n ↦ Real.log (n.divisors.card : ℝ) / Real.log (n : ℝ)
  refine ⟨o, fun n ↦ ?_, tendsto_log_card_divisors_div_log, fun n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [o]
    · have hcard : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (Real.log_nonneg hcard) (Real.log_nonneg hn1)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hcard_pos : (0 : ℝ) < (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have heq : (n : ℝ) ^ o n = (n.divisors.card : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]
      dsimp [o]
      rw [mul_div_cancel₀ _ hlog_pos.ne', Real.exp_log hcard_pos]
    exact heq.ge

end UpperBound

/-! ### Sharpness Along Primorials and Highly Composite Numbers -/

section Sharpness

/-- Exact divisor count of a primorial: `(primorial k).divisors.card = 2 ^ k.primeCounting`. -/
theorem card_divisors_primorial (k : ℕ) : (primorial k).divisors.card = 2 ^ k.primeCounting := by
  have hsf : Squarefree (primorial k) := squarefree_primorial k
  rw [Nat.card_divisors (primorial_ne_zero k)]
  have hprod : ∏ p ∈ (primorial k).primeFactors, ((primorial k).factorization p + 1) =
      ∏ _p ∈ (primorial k).primeFactors, 2 := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hle : (primorial k).factorization p ≤ 1 := hsf.natFactorization_le_one p
    have hpos : 0 < (primorial k).factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
        (primorial_ne_zero k) (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [hprod, Finset.prod_const, primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]

private lemma eventually_primorial_log_ge :
    ∀ᶠ k : ℕ in atTop, (Real.log 2 / 2) * (k : ℝ) ≤ Real.log (primorial k : ℝ) := by
  have h1 : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 0) := by
    have hk1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp
    have hmain : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      refine ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp hk1).congr ?_
      intro k
      simp [Real.rpow_one]
    have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      field_simp [hk_pos.ne']
    have hmul := hmain.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    field_simp [hk_pos.ne', hk1_pos.ne']
  have h2 : Tendsto (fun k : ℕ ↦ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (k : ℝ))
      atTop (𝓝 0) := by
    have hhalf : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero)
    rw [mul_zero] at hhalf
    refine (hhalf.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [Function.comp_apply, Real.sqrt_eq_rpow]
    have hpow : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos, add_halves, Real.rpow_one]
    have hmul : 2 * (Real.log (k : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ)) =
        2 * (k : ℝ) ^ (1 / 2 : ℝ) * Real.log (k : ℝ) /
          ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
    rw [hmul, hpow]
  have hsum : Tendsto (fun k : ℕ ↦
      (Real.log ((k : ℝ) + 1) + 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) / (k : ℝ))
      atTop (𝓝 (0 + 0)) := by
    refine (h1.add h2).congr' ?_
    filter_upwards with k
    ring
  rw [zero_add] at hsum
  have hhalf_pos : (0 : ℝ) < Real.log 2 / 2 := by positivity [Real.log_pos one_lt_two]
  have hev_err := hsum.eventually (eventually_le_nhds hhalf_pos)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hev_err] with k hk herr
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have herr_mul : Real.log ((k : ℝ) + 1) + 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) ≤
      (Real.log 2 / 2) * (k : ℝ) :=
    (div_le_iff₀ hk_pos).mp herr
  have htheta : (k : ℝ) * Real.log 2 - Real.log ((k : ℝ) + 1) -
      2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) ≤ Chebyshev.theta (k : ℝ) :=
    Chebyshev.theta_ge k
  have hlog_eq : Chebyshev.theta (k : ℝ) = Real.log (primorial k : ℝ) := by
    simpa only [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (k : ℝ)
  linarith

/-- Asymptotic lower sharpness along primorials: for every $\varepsilon > 0$, eventually as
$k \to \infty$,
\[
  2^{(1 - \varepsilon)\,\frac{\log(k\#)}{\log\log(k\#)}} \le \tau(k\#).
\] -/
theorem eventually_primorial_two_rpow_le_card_divisors {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (2 : ℝ) ^ ((1 - ε) * Real.log (primorial k : ℝ) /
          Real.log (Real.log (primorial k : ℝ))) ≤
        ((primorial k).divisors.card : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [eventually_ge_atTop (16 : ℕ)] with k hk
    have h16_le_prim : (16 : ℝ) ≤ (primorial k : ℝ) := by
      exact_mod_cast hk.trans le_primorial_self
    have hlog_gt_two : 2 < Real.log (primorial k : ℝ) :=
      two_lt_log_of_sixteen_le h16_le_prim
    have hloglog_pos : 0 < Real.log (Real.log (primorial k : ℝ)) :=
      Real.log_pos (by linarith)
    have hexp_nonpos : (1 - ε) * Real.log (primorial k : ℝ) /
        Real.log (Real.log (primorial k : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hloglog_pos.le
    have hrpow_le_one : (2 : ℝ) ^ ((1 - ε) * Real.log (primorial k : ℝ) /
        Real.log (Real.log (primorial k : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two hexp_nonpos
    have hcard_one : (1 : ℝ) ≤ ((primorial k).divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (primorial_ne_zero k)⟩
    exact hrpow_le_one.trans hcard_one
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    have h1sub_pos : 0 < 1 - ε := by linarith
    have hC_tend : Tendsto (fun k : ℕ ↦ Real.log (primorial k : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop eventually_primorial_log_ge ?_
      exact Tendsto.const_mul_atTop (by positivity [Real.log_pos one_lt_two])
        tendsto_natCast_atTop_atTop
    have hloglog_tend :
        Tendsto (fun k : ℕ ↦ Real.log (Real.log (primorial k : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hC_tend
    let C : ℝ := -Real.log (Real.log 2 / 2)
    have hev_ratio : ∀ᶠ k : ℕ in atTop,
        1 + C / Real.log (Real.log (primorial k : ℝ)) ≤ 1 / (1 - ε) := by
      have htend :
          Tendsto (fun k : ℕ ↦ 1 + C / Real.log (Real.log (primorial k : ℝ)))
            atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hloglog_tend)
      rw [add_zero] at htend
      have hlt : (1 : ℝ) < 1 / (1 - ε) := (one_lt_div h1sub_pos).mpr (by linarith)
      exact (htend.eventually (eventually_lt_nhds hlt)).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop (16 : ℕ), eventually_primorial_log_ge, hev_ratio] with
        k hk hlog_ge hratio
    have h16_le_prim : (16 : ℝ) ≤ (primorial k : ℝ) := by
      exact_mod_cast hk.trans le_primorial_self
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogM_gt_two : 2 < Real.log (primorial k : ℝ) :=
      two_lt_log_of_sixteen_le h16_le_prim
    have hloglogM_pos : 0 < Real.log (Real.log (primorial k : ℝ)) :=
      Real.log_pos (by linarith)
    have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (Real.log (primorial k : ℝ)) + C := by
      have h := Real.log_le_log (mul_pos (half_pos hlog2_pos) hk_pos) hlog_ge
      rw [Real.log_mul (half_pos hlog2_pos).ne' hk_pos.ne'] at h
      dsimp [C]
      linarith
    have hlog_k_le_ratio : Real.log (k : ℝ) ≤
        Real.log (Real.log (primorial k : ℝ)) / (1 - ε) := by
      have h1 : Real.log (k : ℝ) ≤
          (1 + C / Real.log (Real.log (primorial k : ℝ))) *
            Real.log (Real.log (primorial k : ℝ)) := by
        calc
          Real.log (k : ℝ) ≤ Real.log (Real.log (primorial k : ℝ)) + C := hlog_k_le
          _ = (1 + C / Real.log (Real.log (primorial k : ℝ))) *
                Real.log (Real.log (primorial k : ℝ)) := by
            field_simp [hloglogM_pos.ne']
      calc
        Real.log (k : ℝ) ≤
            (1 + C / Real.log (Real.log (primorial k : ℝ))) *
              Real.log (Real.log (primorial k : ℝ)) := h1
        _ ≤ (1 / (1 - ε)) * Real.log (Real.log (primorial k : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio hloglogM_pos.le
        _ = Real.log (Real.log (primorial k : ℝ)) / (1 - ε) := by ring
    have htheta_le : Real.log (primorial k : ℝ) ≤ (k.primeCounting : ℝ) * Real.log (k : ℝ) := by
      have hlog_eq : Chebyshev.theta (k : ℝ) = Real.log (primorial k : ℝ) := by
        simpa only [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (k : ℝ)
      rw [← hlog_eq]
      exact Chebyshev.theta_le_pi_mul_log k
    have hpi_ge : (1 - ε) * Real.log (primorial k : ℝ) /
          Real.log (Real.log (primorial k : ℝ)) ≤
        (k.primeCounting : ℝ) := by
      have h1 : (1 - ε) * Real.log (primorial k : ℝ) ≤
          (k.primeCounting : ℝ) * Real.log (Real.log (primorial k : ℝ)) := by
        have hmul : (1 - ε) * ((k.primeCounting : ℝ) * Real.log (k : ℝ)) ≤
            (k.primeCounting : ℝ) * Real.log (Real.log (primorial k : ℝ)) := by
          calc
            (1 - ε) * ((k.primeCounting : ℝ) * Real.log (k : ℝ))
                ≤ (1 - ε) * ((k.primeCounting : ℝ) *
                    (Real.log (Real.log (primorial k : ℝ)) / (1 - ε))) := by
              gcongr
            _ = (k.primeCounting : ℝ) * Real.log (Real.log (primorial k : ℝ)) := by
              field_simp [h1sub_pos.ne']
        exact (mul_le_mul_of_nonneg_left htheta_le h1sub_pos.le).trans hmul
      exact (div_le_iff₀ hloglogM_pos).mpr h1
    rw [card_divisors_primorial, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hpi_ge

/-- Frequently along primorials `primorial k`,
`2 ^ ((1 - ε) * log (primorial k) / log (log (primorial k))) ≤ (primorial k).divisors.card`. -/
theorem frequently_primorial_two_rpow_le_card_divisors {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop,
      (2 : ℝ) ^ ((1 - ε) * Real.log (primorial k : ℝ) /
          Real.log (Real.log (primorial k : ℝ))) ≤
        ((primorial k).divisors.card : ℝ) :=
  (eventually_primorial_two_rpow_le_card_divisors hε).frequently

/-- Arbitrarily large highly composite numbers realize the Wigert–Ramanujan lower bound:
for every `ε > 0` and every `N : ℕ`, there exists `h ≥ N` such that `IsHighlyComposite h` and
`2 ^ ((1 - ε) * log h / log (log h)) ≤ h.divisors.card`. -/
theorem frequently_isHighlyComposite_two_rpow_le_card_divisors {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ h : ℕ in atTop, IsHighlyComposite h ∧
      (2 : ℝ) ^ ((1 - ε) * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ))) ≤
        (h.divisors.card : ℝ) := by
  rw [Filter.frequently_atTop]
  intro N
  have hpi_large : ∀ᶠ k : ℕ in atTop, max N 16 < 2 ^ k.primeCounting :=
    (Nat.tendsto_primeCounting.eventually (eventually_gt_atTop (max N 16))).mono fun k hk ↦
      hk.trans Nat.lt_two_pow_self
  obtain ⟨k, hprim_lb, hk_large⟩ :=
    ((eventually_primorial_two_rpow_le_card_divisors hε).and hpi_large).exists
  obtain ⟨h, hh_le, hh_hc, hh_card⟩ :=
    exists_isHighlyComposite_le_and_card_divisors_ge (primorial_pos k)
  have hh_gt_max : max N 16 < h := by
    calc
      max N 16 < 2 ^ k.primeCounting := hk_large
      _ = (primorial k).divisors.card := (card_divisors_primorial k).symm
      _ ≤ h.divisors.card := hh_card
      _ ≤ h := Nat.card_divisors_le_self h
  refine ⟨h, (le_max_left N 16).trans hh_gt_max.le, hh_hc, ?_⟩
  have h16_le_h : (16 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (le_max_right N 16).trans hh_gt_max.le
  have hh_le_real : (h : ℝ) ≤ (primorial k : ℝ) := by exact_mod_cast hh_le
  have hlogh_gt_two : 2 < Real.log (h : ℝ) := two_lt_log_of_sixteen_le h16_le_h
  have hloglogh_pos : 0 < Real.log (Real.log (h : ℝ)) := Real.log_pos (by linarith)
  by_cases hε1 : 1 ≤ ε
  · have hexp_nonpos : (1 - ε) * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hloglogh_pos.le
    have hrpow_le_one : (2 : ℝ) ^ ((1 - ε) * Real.log (h : ℝ) /
        Real.log (Real.log (h : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two hexp_nonpos
    have hcard_one : (1 : ℝ) ≤ (h.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hh_hc.ne_zero⟩
    exact hrpow_le_one.trans hcard_one
  · have h1sub_nonneg : 0 ≤ 1 - ε := by linarith
    have hmono : Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)) ≤
        Real.log (primorial k : ℝ) / Real.log (Real.log (primorial k : ℝ)) :=
      log_div_log_log_mono_of_sixteen_le h16_le_h hh_le_real
    have hexp_le : (1 - ε) * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)) ≤
        (1 - ε) * Real.log (primorial k : ℝ) /
          Real.log (Real.log (primorial k : ℝ)) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hmono h1sub_nonneg
    calc
      (2 : ℝ) ^ ((1 - ε) * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)))
          ≤ (2 : ℝ) ^ ((1 - ε) * Real.log (primorial k : ℝ) /
              Real.log (Real.log (primorial k : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ ≤ ((primorial k).divisors.card : ℝ) := hprim_lb
      _ ≤ (h.divisors.card : ℝ) := by exact_mod_cast hh_card

/-- There are arbitrarily large highly composite numbers. -/
theorem exists_isHighlyComposite_ge (N : ℕ) : ∃ h : ℕ, N ≤ h ∧ IsHighlyComposite h := by
  obtain ⟨h, hNh, hh, -⟩ :=
    Filter.frequently_atTop.mp
      (frequently_isHighlyComposite_two_rpow_le_card_divisors zero_lt_one) N
  exact ⟨h, hNh, hh⟩

/-- No constant `c < 1` can replace `1 + o(1)` in the Wigert–Ramanujan exponent: if `c < 1`,
then `τ(n) ≤ 2 ^ (c * log n / log (log n))` fails for arbitrarily large highly composite `n`. -/
theorem not_eventually_card_divisors_le_two_rpow_of_lt_one {c : ℝ} (hc : c < 1) :
    ¬ ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) ≤ (2 : ℝ) ^ (c * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let ε := (1 - c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨h, hh_ge, -, hlb⟩ :=
    Filter.frequently_atTop.mp
      (frequently_isHighlyComposite_two_rpow_le_card_divisors hε) (max N 16)
  have hub := hN h ((le_max_left N 16).trans hh_ge)
  have h16 : (16 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (le_max_right N 16).trans hh_ge
  have hlog_gt_two : 2 < Real.log (h : ℝ) := two_lt_log_of_sixteen_le h16
  have hloglog_pos : 0 < Real.log (Real.log (h : ℝ)) := Real.log_pos (by linarith)
  have hpos_ratio : 0 < Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)) :=
    _root_.div_pos (by linarith) hloglog_pos
  have hrpow : (2 : ℝ) ^ ((1 - ε) * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ))) ≤
      (2 : ℝ) ^ (c * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ))) := hlb.trans hub
  have hexp_le : (1 - ε) * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)) ≤
      c * Real.log (h : ℝ) / Real.log (Real.log (h : ℝ)) :=
    (Real.rpow_le_rpow_left_iff one_lt_two).mp hrpow
  have hc_ge : 1 - ε ≤ c := by
    have hmul : (1 - ε) * (Real.log (h : ℝ) / Real.log (Real.log (h : ℝ))) ≤
        c * (Real.log (h : ℝ) / Real.log (Real.log (h : ℝ))) := by
      simpa only [mul_div_assoc] using hexp_le
    exact le_of_mul_le_mul_right hmul hpos_ratio
  dsimp [ε] at hc_ge
  linarith

/-- Odd integers have arbitrarily many divisors (`τ(3 ^ B) = B + 1 > B`). -/
theorem exists_gt_card_divisors_odd (B : ℕ) : ∃ m : ℕ, Odd m ∧ B < m.divisors.card := by
  refine ⟨3 ^ B, (by decide : Odd 3).pow, ?_⟩
  rw [Nat.divisors_prime_pow Nat.prime_three]
  simp

end Sharpness

end Nat
