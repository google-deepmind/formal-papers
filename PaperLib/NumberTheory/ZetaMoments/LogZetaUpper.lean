module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ZetaMoments.HadamardShift
import PaperLib.NumberTheory.ZetaMoments.PrimeSquareTail
import TauCeti.NumberTheory.SumPrimePow

/-!
# Conditional Soundararajan–Harper Log-Zeta Upper Bound

Establishes the conditional (under `RiemannHypothesis`) Soundararajan–Harper upper bound for
`Real.log ‖riemannZeta (1 / 2 + t * I)‖` and `‖riemannZeta (1 / 2 + t * I)‖` on `t ∈ [T, 2T]`
for `2 ≤ x ≤ T^2` and `λ ∈ [0.492, 2]`, splitting the smoothed von Mangoldt prime-power sum
from `PaperLib.NumberTheory.ZetaMoments.HadamardShift` into primes `p ≤ x`, prime squares
`p ≤ min(√x, log T)` (with tail `min(√x, log T) < p ≤ √x` controlled via
`PaperLib.NumberTheory.ZetaMoments.PrimeSquareTail`), and higher prime powers `p^m` (`m ≥ 3`).

## Main declarations

- `RiemannZeta.exists_log_norm_riemannZeta_half_add_le_of_rh`: conditional Soundararajan–Harper
  upper bound on `Real.log ‖riemannZeta (1 / 2 + t * I)‖` away from zeros.
- `RiemannZeta.exists_norm_riemannZeta_half_add_le_of_rh`: conditional Soundararajan–Harper
  exponential upper bound on `‖riemannZeta (1 / 2 + t * I)‖`.
- `RiemannZeta.exists_norm_riemannZeta_half_add_le_of_rh_nonvacuous`: intended-domain non-vacuity
  witness on `(λ = 1, T, x = T, t = T)`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace RiemannZeta

/-! ### Prime-Power Decomposition and Prime-Square Tail Splitting -/

section PrimePowerSplit

private lemma exp_four_thirds_lt_four : Real.exp (4 / 3 : ℝ) < 4 := by
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hcube : Real.exp (4 / 3 : ℝ) ^ 3 < (4 : ℝ) ^ 3 := by
    rw [show Real.exp (4 / 3 : ℝ) ^ 3 = Real.exp 4 by rw [← Real.exp_natCast_mul]; norm_num,
      show Real.exp (4 : ℝ) = Real.exp 1 ^ 4 by rw [← Real.exp_natCast_mul]; norm_num]
    linarith [pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 4 ≠ 0),
      show (2.72 : ℝ) ^ 4 < 4 ^ 3 by norm_num]
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hcube

private lemma div_log_nonneg_and_le_one {x u : ℝ} (hx : 1 < x) (hu1 : 1 ≤ u) (hux : u ≤ x) :
    0 ≤ Real.log (x / u) / Real.log x ∧ Real.log (x / u) / Real.log x ≤ 1 := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hu0).mpr hux)) hlogx.le, ?_⟩
  rw [div_le_one hlogx, Real.log_div (by linarith) hu0.ne']
  linarith [Real.log_nonneg hu1]

private lemma primesBelow_succ_floor_eq_primesLE (y : ℝ) :
    Nat.primesBelow (⌊y⌋₊ + 1) = Nat.primesLE ⌊y⌋₊ := by
  ext p; simp only [Nat.mem_primesBelow, Nat.mem_primesLE, Nat.lt_succ_iff]

private lemma cpow_natCast_mul_cpow {p m : ℕ} (hp : 0 < p) (s : ℂ) :
    ((p ^ m : ℕ) : ℂ) ^ s = (p : ℂ) ^ ((m : ℂ) * s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpm_ne : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne')
  rw [Complex.cpow_def_of_ne_zero hpm_ne, Complex.cpow_def_of_ne_zero hp_ne]
  congr 1
  have hlog1 : Complex.log ((p ^ m : ℕ) : ℂ) = ((m : ℝ) * Real.log (p : ℝ) : ℂ) := by
    have hcast1 : ((p ^ m : ℕ) : ℂ) = (((p ^ m : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hcast1, ← Complex.ofReal_log (Nat.cast_nonneg _), Nat.cast_pow, Real.log_pow,
      Complex.ofReal_mul]
  have hlog2 : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hp_pos.le]
  rw [hlog1, hlog2]; push_cast; ring

private lemma sum_vonMangoldt_split_eq {x σ₀ t : ℝ} (hx2 : 2 ≤ x) :
    let s : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) /
          ((n : ℂ) ^ s * (Real.log (n : ℝ) : ℂ)) *
          (Real.log (x / (n : ℝ)) : ℂ) / (Real.log x : ℂ) =
      (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          (1 : ℂ) / (p : ℂ) ^ s * ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
        (∑ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((2 : ℂ) * s) *
            ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ)) +
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ m ∈ Finset.Icc 3 (p.log ⌊x⌋₊),
          ((1 / (m : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((m : ℂ) * s) *
            ((Real.log (x / (p : ℝ) ^ m) / Real.log x : ℝ) : ℂ) := by
  intro s
  let term : ℕ → ℂ := fun n ↦
    (ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log (n : ℝ) : ℂ)) *
      (Real.log (x / (n : ℝ)) : ℂ) / (Real.log x : ℂ)
  have hfl_ne : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
  have hstart : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, term n = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, term n := by
    have h1_le : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
    rw [← Finset.insert_Icc_succ_left_eq_Icc h1_le, Finset.sum_insert (by simp)]
    simp [term]
  have hsupp : ∀ n : ℕ, ¬ IsPrimePow n → term n = 0 := fun n hn ↦ by
    simp [term, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  rw [hstart, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log hsupp ⌊x⌋₊]
  let f : ℕ → ℕ → ℂ := fun p m ↦
    ((1 / (m : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((m : ℂ) * s) *
      ((Real.log (x / (p : ℝ) ^ m) / Real.log x : ℝ) : ℂ)
  have hterm_pow : ∀ p ∈ Nat.primesLE ⌊x⌋₊, ∀ m ∈ Finset.Icc 1 (p.log ⌊x⌋₊),
      term (p ^ m) = f p m := fun p hp m hm ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hlogp_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne'
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [term, f]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : m ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp_prime, cpow_natCast_mul_cpow hp_prime.pos s,
      show (Real.log ((p ^ m : ℕ) : ℝ) : ℂ) = (m : ℂ) * (Real.log (p : ℝ) : ℂ) by
        rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast],
      show ((Real.log (x / (p : ℝ) ^ m) / Real.log x : ℝ) : ℂ) =
        (Real.log (x / ((p ^ m : ℕ) : ℝ)) : ℂ) / (Real.log x : ℂ) by
        rw [Complex.ofReal_div, Nat.cast_pow]]
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [hlogp_ne, hm_ne]
  have hinner : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      ∑ m ∈ Finset.Icc 1 (p.log ⌊x⌋₊), term (p ^ m) =
        f p 1 + (if 2 ≤ p.log ⌊x⌋₊ then f p 2 else 0) +
          ∑ m ∈ Finset.Icc 3 (p.log ⌊x⌋₊), f p m := fun p hp ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hlog_pos : 1 ≤ p.log ⌊x⌋₊ := Nat.log_pos hp_prime.one_lt (Nat.le_of_mem_primesLE hp)
    rw [Finset.sum_congr rfl (hterm_pow p hp), ← Finset.insert_Icc_succ_left_eq_Icc hlog_pos,
      Finset.sum_insert (by simp), show Order.succ 1 = 2 from rfl]
    split_ifs with hk2
    · rw [← Finset.insert_Icc_succ_left_eq_Icc hk2, Finset.sum_insert (by simp),
        show Order.succ 2 = 3 from rfl]
      ring
    · have hmt1 : Finset.Icc 2 (p.log ⌊x⌋₊) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have hmt2 : Finset.Icc 3 (p.log ⌊x⌋₊) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hmt1, hmt2, Finset.sum_empty]
      dsimp [f]; ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib]
  have h1_eq : ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p 1 =
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ s * ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ) := by
    rw [primesBelow_succ_floor_eq_primesLE x]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [f]
  have h2_eq : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (if 2 ≤ p.log ⌊x⌋₊ then f p 2 else 0) =
      ∑ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((2 : ℂ) * s) *
          ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ) := by
    rw [← Finset.sum_filter]
    have hfilt : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ≤ p.log ⌊x⌋₊) =
        Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1) := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]
      constructor
      · rintro ⟨⟨_, hp⟩, hlog⟩
        have hpx : (p : ℝ) ^ 2 ≤ x :=
          (by exact_mod_cast Nat.pow_le_of_le_log hfl_ne hlog :
            (p : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
        exact ⟨Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).mpr hpx), hp⟩
      · rintro ⟨hsq, hp⟩
        have hp2x : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).mp
          ((Nat.le_floor_iff (Real.sqrt_nonneg x)).mp hsq)
        have hpow_nat : p ^ 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hp2x)
        refine ⟨⟨?_, hp⟩, Nat.le_log_of_pow_le hp.one_lt hpow_nat⟩
        calc p ≤ p * p := Nat.le_mul_self p
          _ = p ^ 2 := (sq p).symm
          _ ≤ ⌊x⌋₊ := hpow_nat
    rw [hfilt]; exact Finset.sum_congr rfl fun p _ ↦ by simp [f]
  rw [h1_eq, h2_eq]

private lemma norm_sum_primePow_ge_three_le {x σ₀ t : ℝ} (hx2 : 2 ≤ x) (hσ₀ : 1 / 2 ≤ σ₀) :
    ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ m ∈ Finset.Icc 3 (p.log ⌊x⌋₊),
        ((1 / (m : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((m : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
          ((Real.log (x / (p : ℝ) ^ m) / Real.log x : ℝ) : ℂ)‖ ≤
      4 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hfl_ne : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
  have hinner : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      ‖∑ m ∈ Finset.Icc 3 (p.log ⌊x⌋₊),
          ((1 / (m : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((m : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
            ((Real.log (x / (p : ℝ) ^ m) / Real.log x : ℝ) : ℂ)‖ ≤
        4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := fun p hp ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    let r : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
    have hr_lt : r < 3 / 4 := by
      have hsq : r ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [show r ^ 2 = (p : ℝ) ^ (-1 : ℝ) by
            dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]; norm_num,
          Real.rpow_neg_one, ← one_div]
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
      nlinarith
    have hterm_bd : ∀ m ∈ Finset.Icc 3 (p.log ⌊x⌋₊),
        ‖((1 / (m : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((m : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
            ((Real.log (x / (p : ℝ) ^ m) / Real.log x : ℝ) : ℂ)‖ ≤
          r ^ m := fun m hm ↦ by
      have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpm_le : (p : ℝ) ^ m ≤ x :=
        (by exact_mod_cast Nat.pow_le_of_le_log hfl_ne (Finset.mem_Icc.mp hm).2 :
          (p : ℝ) ^ m ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      obtain ⟨hlog_nn, hlog_le1⟩ := div_log_nonneg_and_le_one (by linarith)
        (one_le_pow₀ (by linarith : (1 : ℝ) ≤ p) : (1 : ℝ) ≤ (p : ℝ) ^ m) hpm_le
      have hm_inv_le1 : (1 / (m : ℝ)) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m)) (Nat.cast_nonneg m)
      have hre : ((m : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re = (m : ℝ) * σ₀ := by simp [mul_re]
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hlog_nn,
        Complex.norm_natCast_cpow_of_pos hp_prime.pos, hre]
      have hpow_le : (1 : ℝ) / (p : ℝ) ^ ((m : ℝ) * σ₀) ≤ r ^ m := by
        rw [one_div, ← Real.rpow_neg hp_pos.le,
          show r ^ m = (p : ℝ) ^ (-((m : ℝ) * (1 / 2))) by
            dsimp [r]; rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hp_pos.le]; congr 1; ring]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
      calc (1 / (m : ℝ)) / (p : ℝ) ^ ((m : ℝ) * σ₀) * (Real.log (x / (p : ℝ) ^ m) / Real.log x)
          ≤ 1 / (p : ℝ) ^ ((m : ℝ) * σ₀) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right hm_inv_le1 (by positivity)) hlog_le1 hlog_nn
              (by positivity)
        _ ≤ r ^ m := by simpa using hpow_le
    let k := p.log ⌊x⌋₊
    have hsub : Finset.Icc 3 k ⊆ (Finset.range (k + 1)).image (fun j ↦ j + 3) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_image.mpr ⟨m - 3, Finset.mem_range.mpr (by omega), by omega⟩
    have hsum_img : ∑ m ∈ (Finset.range (k + 1)).image (fun j ↦ j + 3), r ^ m =
        r ^ 3 * ∑ j ∈ Finset.range (k + 1), r ^ j := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
    have hgeom : ∑ j ∈ Finset.range (k + 1), r ^ j ≤ 4 := by
      rw [geom_sum_eq (by linarith : r ≠ 1),
        show (r ^ (k + 1) - 1) / (r - 1) = (1 - r ^ (k + 1)) / (1 - r) by
          have : 1 - r ≠ 0 := by linarith
          have : r - 1 ≠ 0 := by linarith
          field_simp; ring]
      calc (1 - r ^ (k + 1)) / (1 - r) ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (k + 1)]) (by linarith)
        _ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hr3 : r ^ 3 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      dsimp [r]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hp_pos.le]; congr 1; norm_num
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_bd).trans ?_)
    calc ∑ m ∈ Finset.Icc 3 k, r ^ m
        ≤ ∑ m ∈ (Finset.range (k + 1)).image (fun j ↦ j + 3), r ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr_pos.le _
      _ = r ^ 3 * ∑ j ∈ Finset.range (k + 1), r ^ j := hsum_img
      _ ≤ r ^ 3 * 4 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr_pos.le 3)
      _ = 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hr3]; ring
  have hsumm_32 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      4 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsumm_32.sum_le_tsum _ fun _ _ ↦ by positivity) (by norm_num)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hinner).trans hsum_le)

private lemma norm_sum_primeSq_diff_le {x lam t : ℝ} (hx2 : 2 ≤ x) (hlam0 : 0 ≤ lam)
    (hlam2 : lam ≤ 2) :
    ‖(∑ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((2 : ℂ) * (((1 / 2 + lam / Real.log x : ℝ) : ℂ) +
          (t : ℂ) * Complex.I)) * ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ)) -
      ∑ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤
      3 / 2 + 21 / Real.log 2 := by
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
      ‖((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((2 : ℂ) * (((1 / 2 + lam / Real.log x : ℝ) : ℂ) +
          (t : ℂ) * Complex.I)) * ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ) -
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤
        (3 / Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp ↦ by
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hp2_le_x : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).mp
      ((Nat.le_floor_iff (Real.sqrt_nonneg x)).mp
        (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1))
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    let u : ℝ := 2 * Real.log (p : ℝ) / Real.log x
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg zero_le_two (Real.log_natCast_nonneg p))
      hlogx_pos.le
    have hu_le1 : u ≤ 1 := by
      dsimp [u]
      rw [div_le_one hlogx_pos, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (pow_pos hp_pos 2) hp2_le_x
    have hlog_div : Real.log (x / (p : ℝ) ^ 2) / Real.log x = 1 - u := by
      rw [Real.log_div (by linarith) (pow_pos hp_pos 2).ne', Real.log_pow, Nat.cast_ofNat]
      dsimp [u]; field_simp [hlogx_pos.ne']
    have hcpow_split :
        (p : ℂ) ^ ((2 : ℂ) * (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) * ((Real.exp (lam * u) : ℝ) : ℂ) := by
      rw [show ((2 : ℂ) * (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) + ((2 * lam / Real.log x : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_add _ _ hp_ne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hp_ne, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      congr 2; dsimp [u]; ring
    have hfactor :
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((2 : ℂ) * (((1 / 2 + lam / Real.log x : ℝ) : ℂ) +
            (t : ℂ) * Complex.I)) * ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ) -
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) =
        (((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)) *
          (((Real.exp (-lam * u) * (1 - u) - 1 : ℝ) : ℂ)) := by
      rw [hcpow_split, hlog_div]
      have hexp_ne : ((Real.exp (lam * u) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
      rw [show ((Real.exp (-lam * u) * (1 - u) - 1 : ℝ) : ℂ) =
          (((Real.exp (lam * u) : ℝ) : ℂ))⁻¹ * ((1 - u : ℝ) : ℂ) - 1 by
        rw [show -lam * u = -(lam * u) by ring, Real.exp_neg]; push_cast; ring]
      field_simp [hexp_ne]
    have hreal_bd : |Real.exp (-lam * u) * (1 - u) - 1| ≤ 3 * u := by
      have he1 : 1 - lam * u ≤ Real.exp (-lam * u) := by
        simpa [add_comm] using Real.add_one_le_exp (-lam * u)
      have he2 : Real.exp (-lam * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [show Real.exp (-lam * u) * (1 - u) - 1 = (Real.exp (-lam * u) - 1) * (1 - u) - u by ring]
      calc |(Real.exp (-lam * u) - 1) * (1 - u) - u|
          ≤ |(Real.exp (-lam * u) - 1) * (1 - u)| + |u| := abs_sub _ _
        _ = (1 - Real.exp (-lam * u)) * (1 - u) + u := by
            rw [abs_mul, abs_of_nonpos (by linarith), neg_sub, abs_of_nonneg (by linarith),
              abs_of_nonneg hu_nn]
        _ ≤ (lam * u) * 1 + u := by gcongr <;> linarith
        _ ≤ 3 * u := by nlinarith
    have hnorm_g :
        ‖((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖ =
          1 / (2 * (p : ℝ)) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
        Complex.norm_natCast_cpow_of_pos hp_prime.pos,
        show ((1 : ℂ) + 2 * (t : ℂ) * Complex.I).re = 1 by simp, Real.rpow_one]; ring
    rw [hfactor, norm_mul, hnorm_g, Complex.norm_real, Real.norm_eq_abs]
    calc (1 / (2 * (p : ℝ))) * |Real.exp (-lam * u) * (1 - u) - 1|
        ≤ (1 / (2 * (p : ℝ))) * (3 * u) := mul_le_mul_of_nonneg_left hreal_bd (by positivity)
      _ = (3 / Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := by
          dsimp [u]; field_simp [hp_pos.ne', hlogx_pos.ne']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, primesBelow_succ_floor_eq_primesLE (Real.sqrt x)]
  by_cases hsq2 : 2 ≤ Real.sqrt x
  · have hmert := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hsq2)).2
    have hlog_sq : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
      rw [Real.log_sqrt (by linarith)]; ring
    have hsum_le : ∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊, Real.log (p : ℝ) / (p : ℝ) ≤
        (1 / 2 : ℝ) * Real.log x + 7 := by linarith
    calc (3 / Real.log x) * ∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊, Real.log (p : ℝ) / (p : ℝ)
        ≤ (3 / Real.log x) * ((1 / 2 : ℝ) * Real.log x + 7) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 3 / 2 + 21 / Real.log x := by field_simp [hlogx_pos.ne']; ring
      _ ≤ 3 / 2 + 21 / Real.log 2 := by gcongr
  · push Not at hsq2
    have hfl_lt : ⌊Real.sqrt x⌋₊ < 2 :=
      (Nat.floor_lt (Real.sqrt_nonneg x)).mpr (by exact_mod_cast hsq2)
    have hmt : Nat.primesLE ⌊Real.sqrt x⌋₊ = ∅ := by
      ext p; simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false]
      rintro ⟨hp_le, hp⟩; have := hp.two_le; omega
    rw [hmt, Finset.sum_empty, mul_zero]; positivity

private lemma sum_primeSq_split {x T : ℝ} (hT : 10 ≤ T) (t : ℝ) :
    (∑ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)) =
      (∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)) +
      ((1 / 2 : ℝ) : ℂ) * ∑ p ∈ (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
          (fun p : ℕ ↦ min (Real.sqrt x) (Real.log T) < (p : ℝ)),
        (1 : ℂ) / (p : ℂ) ^ ((1 : ℂ) + (2 * (t : ℂ)) * Complex.I) := by
  have hmin_nn : 0 ≤ min (Real.sqrt x) (Real.log T) :=
    le_min (Real.sqrt_nonneg x) (Real.log_nonneg (by linarith [hT]))
  have hsub : Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1) ⊆
      Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1) := by
    intro p hp; simp only [Nat.mem_primesBelow, Nat.lt_succ_iff] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (min_le_left _ _)), hp.2⟩
  have hsdiff : Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1) \
      Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1) =
      (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
        (fun p : ℕ ↦ min (Real.sqrt x) (Real.log T) < (p : ℝ)) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hp_le, hp⟩, hnot⟩
      have hgt : ⌊min (Real.sqrt x) (Real.log T)⌋₊ < p := by
        by_contra hle; push Not at hle; exact hnot ⟨hle, hp⟩
      exact ⟨⟨hp_le, hp⟩, (Nat.floor_lt hmin_nn).mp hgt⟩
    · rintro ⟨⟨hp_le, hp⟩, hgt⟩
      refine ⟨⟨hp_le, hp⟩, fun ⟨hle, _⟩ ↦ ?_⟩
      linarith [(Nat.le_floor_iff hmin_nn).mp hle]
  rw [← Finset.sum_sdiff hsub, hsdiff, Finset.mul_sum, add_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end PrimePowerSplit

/-! ### Large-`σ₀` Trivial Case and Conditional Log-Zeta Theorem -/

section MainTheorems

private lemma log_norm_riemannZeta_half_add_le_of_large_sigma
    {lam T x t : ℝ} (hlam : lam ∈ Set.Icc (492 / 1000 : ℝ) 2) (hT : 10 ≤ T)
    (hx : x ∈ Set.Icc (2 : ℝ) (T ^ 2)) (ht : t ∈ Set.Icc T (2 * T))
    (hσ₀_gt : 2 < 1 / 2 + lam / Real.log x)
    (hζ_half : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
        ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
        ((1 + lam) / 2) * (Real.log T / Real.log x) + (Real.log 9 + 3) := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
  have hlogx_lt : Real.log x < 4 / 3 := by
    have h2 : (3 / 2 : ℝ) * Real.log x < lam := (lt_div_iff₀ hlogx_pos).mp (by linarith)
    linarith [hlam.2]
  have hx_lt4 : x < 4 :=
    ((Real.log_lt_iff_lt_exp (by linarith [hx.1])).mp hlogx_lt).trans exp_four_thirds_lt_four
  have hfl_x : ⌊x⌋₊ ≤ 3 := by
    have h1 : ⌊x⌋₊ < 4 := (Nat.floor_lt (by linarith [hx.1])).mpr hx_lt4; omega
  have hprime_sub : Nat.primesBelow (⌊x⌋₊ + 1) ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
    simp only [Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
    have := hp.2.two_le; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsum1_bd :
      ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        ‖(1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)‖ ≤ 1 := fun p hp ↦ by
      have hp_prime := (Nat.mem_primesBelow.mp hp).2
      have hp_le_x : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith [hx.1])).mp
        (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1)
      obtain ⟨hlog_nn, hlog_le1⟩ := div_log_nonneg_and_le_one (by linarith [hx.1])
        (by exact_mod_cast hp_prime.one_lt.le) hp_le_x
      have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 2 + lam / Real.log x) :=
        Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le)
          (by positivity [hlam.1, hlogx_pos])
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hp_prime.pos,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
        show (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I).re =
          1 / 2 + lam / Real.log x by simp]
      calc (1 / (p : ℝ) ^ (1 / 2 + lam / Real.log x)) * (Real.log (x / (p : ℝ)) / Real.log x)
          ≤ 1 * 1 := mul_le_mul (div_le_one_of_le₀ hpow_ge1 (by positivity)) hlog_le1 hlog_nn
            zero_le_one
        _ = 1 := one_mul 1
    calc ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), _
        ≤ ∑ _p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ _p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hprime_sub fun _ _ _ ↦ zero_le_one
      _ = 2 := by simp
  have hsq_mt : Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1) = ∅ := by
    ext p; simp only [Nat.mem_primesBelow, Nat.lt_succ_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hp_le, hp_prime⟩
    have hsq_lt : Real.sqrt x < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hfl_lt : ⌊min (Real.sqrt x) (Real.log T)⌋₊ < 2 :=
      (Nat.floor_lt (le_min (Real.sqrt_nonneg x) (Real.log_nonneg (by linarith)))).mpr
        (lt_of_le_of_lt (min_le_left _ _) hsq_lt)
    have := hp_prime.two_le; omega
  have hre_ge : -2 ≤ ((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
      ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re := by
    rw [hsq_mt, Finset.sum_empty, add_zero]
    linarith [neg_abs_le (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)).re,
      Complex.abs_re_le_norm (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ))]
  have hcoeff_ge1 : 1 ≤ ((1 + lam) / 2) / Real.log x := by
    have h1 : 3 / 2 < lam / Real.log x := by linarith
    have h2 : 3 / 4 < 1 / Real.log x := calc
      (3 / 4 : ℝ) = (1 / 2) * (3 / 2) := by norm_num
      _ < (1 / 2) * (lam / Real.log x) := by gcongr
      _ ≤ (1 / 2) * (2 / Real.log x) := by gcongr; exact hlam.2
      _ = 1 / Real.log x := by ring
    rw [le_div_iff₀ hlogx_pos]
    have h3 := (lt_div_iff₀ hlogx_pos).mp h2
    have h4 := (lt_div_iff₀ hlogx_pos).mp h1
    linarith
  have hlogT_le : Real.log T ≤ ((1 + lam) / 2) * (Real.log T / Real.log x) := by
    rw [show ((1 + lam) / 2) * (Real.log T / Real.log x) =
        (((1 + lam) / 2) / Real.log x) * Real.log T by ring]
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hcoeff_ge1
  have hzeta_bd := norm_riemannZeta_le_of_half_le_re (s := (1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    (by simp) (by
      rw [show ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im = t by simp,
        abs_of_nonneg (by linarith [ht.1, hT])]
      linarith [ht.1, hT])
  have hzeta_9T : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 9 * T := by
    rw [show ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 by simp,
      show |((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im| = t by
        simp [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]] at hzeta_bd
    linarith [ht.2]
  have hlog_zeta : Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.log 9 + Real.log T := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (norm_pos_iff.mpr hζ_half) hzeta_9T
  linarith

/-- **Soundararajan–Harper conditional log-zeta upper bound**: assuming `RiemannHypothesis`,
there exist absolute constants `N > 0` and `T₀ ≥ 10` such that for all `lam ∈ [0.492, 2]`,
`T ≥ T₀`, `x ∈ [2, T ^ 2]`, and `t ∈ [T, 2 * T]` with `riemannZeta (1 / 2 + t * I) ≠ 0`,
`Real.log ‖riemannZeta (1 / 2 + t * I)‖ ≤ Re(∑_{p ≤ x} p^{-(σ₀ + it)} log(x/p)/log x +
  ∑_{p ≤ min(√x, log T)} (1/2) p^{-(1 + 2it)}) + (1 + lam)/2 * log T / log x + N`. -/
theorem exists_log_norm_riemannZeta_half_add_le_of_rh (hRH : RiemannHypothesis) :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ lam ∈ Set.Icc (492 / 1000 : ℝ) 2, ∀ T : ℝ, T₀ ≤ T →
        ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
          riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
            Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              ((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
                (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) +
                  (t : ℂ) * Complex.I) *
                ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
              ((1 + lam) / 2) * (Real.log T / Real.log x) + N := by
  obtain ⟨C₂, hC₂, hmain⟩ := log_norm_riemannZeta_le_vonMangoldt_sum_of_rh hRH
  obtain ⟨C_sq, hC_sq, T_sq, hT_sq, htail⟩ := exists_norm_sum_prime_inv_sq_tail_le_of_rh hRH
  let C_ge3 : ℝ := 4 * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hC_ge3_nn : 0 ≤ C_ge3 := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
  let N_tot : ℝ := max (Real.log 9 + 3)
    (C₂ + (3 / 2 + 21 / Real.log 2) + C_ge3 + (1 / 2 : ℝ) * C_sq)
  have hN_pos : 0 < N_tot :=
    lt_of_lt_of_le (by have : 0 < Real.log 9 := Real.log_pos (by norm_num); positivity)
      (le_max_left _ _)
  refine ⟨N_tot, hN_pos, T_sq, hT_sq, fun lam hlam T hT x hx t ht hζ_half ↦ ?_⟩
  have hT10 : 10 ≤ T := hT_sq.trans hT
  by_cases hσ₀_le : 1 / 2 + lam / Real.log x ≤ 2
  · have hstep1 := hmain T x lam t hT10 hx hlam.1 hσ₀_le ht hζ_half
    dsimp only at hstep1
    let σ₀ : ℝ := 1 / 2 + lam / Real.log x
    have hσ₀_ge : 1 / 2 ≤ σ₀ := by
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      dsimp [σ₀]; linarith [div_nonneg (by linarith [hlam.1] : 0 ≤ lam) hlogx_pos.le]
    have hsplit := sum_vonMangoldt_split_eq (σ₀ := σ₀) (t := t) hx.1
    dsimp only at hsplit
    have hge3 := norm_sum_primePow_ge_three_le (σ₀ := σ₀) (t := t) hx.1 hσ₀_ge
    have hsq_diff := norm_sum_primeSq_diff_le hx.1
      (by linarith [hlam.1] : 0 ≤ lam) hlam.2 (t := t)
    have hsq_split := sum_primeSq_split (x := x) hT10 t
    have htail_T := htail T hT x hx t ht
    let P_sum : ℂ := ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      (1 : ℂ) / (p : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)
    let Q_main : ℂ := ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
      ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)
    let Q_all : ℂ := ∑ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
      ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)
    let Q_m2 : ℂ := ∑ p ∈ Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1),
      ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((2 : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
        ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ)
    let R_ge3 : ℂ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ m ∈ Finset.Icc 3 (p.log ⌊x⌋₊),
      ((1 / (m : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ ((m : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) *
        ((Real.log (x / (p : ℝ) ^ m) / Real.log x : ℝ) : ℂ)
    have htail_re : (Q_all - Q_main).re ≤ (1 / 2 : ℝ) * C_sq := by
      refine (Complex.re_le_norm _).trans ?_
      have hsub : Q_all - Q_main =
          ((1 / 2 : ℝ) : ℂ) * ∑ p ∈ (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
              (fun p : ℕ ↦ min (Real.sqrt x) (Real.log T) < (p : ℝ)),
            (1 : ℂ) / (p : ℂ) ^ ((1 : ℂ) + (2 * (t : ℂ)) * Complex.I) := by
        dsimp [Q_all, Q_main]; rw [hsq_split]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left htail_T (by norm_num)
    have hm2_re : (Q_m2 - Q_all).re ≤ 3 / 2 + 21 / Real.log 2 :=
      (Complex.re_le_norm _).trans hsq_diff
    have hge3_re : R_ge3.re ≤ C_ge3 := (Complex.re_le_norm _).trans hge3
    have hre_tot : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I) * (Real.log (n : ℝ) : ℂ)) *
            (Real.log (x / (n : ℝ)) : ℂ) / (Real.log x : ℂ)).re ≤
        (P_sum + Q_main).re + (3 / 2 + 21 / Real.log 2) + C_ge3 + (1 / 2 : ℝ) * C_sq := by
      rw [hsplit]
      change (P_sum + Q_m2 + R_ge3).re ≤ _
      rw [show P_sum + Q_m2 + R_ge3 =
          (P_sum + Q_main) + (Q_m2 - Q_all) + R_ge3 + (Q_all - Q_main) by ring]
      simp only [Complex.add_re]; linarith
    have hN_ge : C₂ + (3 / 2 + 21 / Real.log 2) + C_ge3 + (1 / 2 : ℝ) * C_sq ≤ N_tot :=
      le_max_right _ _
    linarith
  · push Not at hσ₀_le
    have hbig := log_norm_riemannZeta_half_add_le_of_large_sigma hlam hT10 hx ht hσ₀_le hζ_half
    have hN_ge : Real.log 9 + 3 ≤ N_tot := le_max_left _ _
    linarith

/-- **Soundararajan–Harper conditional zeta upper bound**: assuming `RiemannHypothesis`,
there exist absolute constants `N > 0` and `T₀ ≥ 10` such that for all `lam ∈ [0.492, 2]`,
`T ≥ T₀`, `x ∈ [2, T ^ 2]`, and `t ∈ [T, 2 * T]`,
`‖riemannZeta (1 / 2 + t * I)‖ ≤ exp(Re(∑_{p ≤ x} p^{-(σ₀ + it)} log(x/p)/log x +
  ∑_{p ≤ min(√x, log T)} (1/2) p^{-(1 + 2it)}) + (1 + lam)/2 * log T / log x + N)`. -/
theorem exists_norm_riemannZeta_half_add_le_of_rh (hRH : RiemannHypothesis) :
    ∃ N : ℝ, 0 < N ∧ ∃ T₀ : ℝ, 10 ≤ T₀ ∧
      ∀ lam ∈ Set.Icc (492 / 1000 : ℝ) 2, ∀ T : ℝ, T₀ ≤ T →
        ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            Real.exp (((∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
                (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + lam / Real.log x : ℝ) : ℂ) +
                  (t : ℂ) * Complex.I) *
                ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)) +
              ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
                ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
              ((1 + lam) / 2) * (Real.log T / Real.log x) + N) := by
  obtain ⟨N, hN, T₀, hT₀, hlog⟩ := exists_log_norm_riemannZeta_half_add_le_of_rh hRH
  refine ⟨N, hN, T₀, hT₀, fun lam hlam T hT x hx t ht ↦ ?_⟩
  by_cases hζ : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0
  · rw [hζ, norm_zero]; exact (Real.exp_pos _).le
  · rw [← Real.exp_log (norm_pos_iff.mpr hζ)]
    exact Real.exp_le_exp.mpr (hlog lam hlam T hT x hx t ht hζ)

/-- Intended-domain non-vacuity check for `exists_norm_riemannZeta_half_add_le_of_rh`
at `(lam = 1, T = T₀, x = T₀, t = T₀)`. -/
theorem exists_norm_riemannZeta_half_add_le_of_rh_nonvacuous (hRH : RiemannHypothesis) :
    ∃ N T₀ : ℝ, 0 < N ∧ 10 ≤ T₀ ∧ (1 : ℝ) ∈ Set.Icc (492 / 1000 : ℝ) 2 ∧
      T₀ ∈ Set.Icc (2 : ℝ) (T₀ ^ 2) ∧ T₀ ∈ Set.Icc T₀ (2 * T₀) ∧
      ‖riemannZeta ((1 / 2 : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤
        Real.exp (((∑ p ∈ Nat.primesBelow (⌊T₀⌋₊ + 1),
            (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + 1 / Real.log T₀ : ℝ) : ℂ) +
              (T₀ : ℂ) * Complex.I) *
            ((Real.log (T₀ / (p : ℝ)) / Real.log T₀ : ℝ) : ℂ)) +
          ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt T₀) (Real.log T₀)⌋₊ + 1),
            ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (T₀ : ℂ) * Complex.I)).re +
          ((1 + 1) / 2) * (Real.log T₀ / Real.log T₀) + N) := by
  obtain ⟨N, hN, T₀, hT₀, hbd⟩ := exists_norm_riemannZeta_half_add_le_of_rh hRH
  have hlam : (1 : ℝ) ∈ Set.Icc (492 / 1000 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hx : T₀ ∈ Set.Icc (2 : ℝ) (T₀ ^ 2) := ⟨by linarith, by nlinarith⟩
  have ht : T₀ ∈ Set.Icc T₀ (2 * T₀) := ⟨le_rfl, by linarith⟩
  exact ⟨N, T₀, hN, hT₀, hlam, hx, ht, hbd 1 hlam T₀ le_rfl T₀ hx T₀ ht⟩

end MainTheorems

end RiemannZeta
