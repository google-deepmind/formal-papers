module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeld

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCertEngine
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCertLow
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCertHigh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev

/-!
# Proof of the Rosser–Schoenfeld Prime-Counting Lower Bound (under standard Lean axioms)

This module proves `Nat.RosserSchoenfeldPrimeCountingBound`: for every real number `x ≥ 59`,
`x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ)`.

The proof splits into two ranges at `x = 750000`:
1. For `x ≥ 750000`, Abel summation (`Chebyshev.primeCounting_eq_theta_div_log_add_integral`),
   our explicit Chebyshev lower bound `theta_ge_rosser_schoenfeld`, and the fundamental theorem of
   calculus for `t ↦ t / (Real.log t) ^ 2` reduce the goal to verifying the nonnegativity of the
   base constant `π(750000) - θ(750000) / log 750000 - 750000 / (log 750000) ^ 2 ≥ 0`, which is
   discharged by a 20-bucket finite-sum lower bound using certified prime counts at `k * 37500`.
2. For `59 ≤ x ≤ 750000`, monotonicity of `x ↦ x / log x * (1 + 1 / (2 * log x))` on
   `[59, ∞)` reduces the range to 126 certified integer milestone steps verified in pure `ℕ`
   arithmetic via `smallPrimesCount_le_primeCounting`, `lowBounds_le_primeCounting`, and
   `highBounds_le_primeCounting`.
-/

@[expose] public section

open Real Set MeasureTheory

namespace ExplicitPrimeAbundancy

/-! ### 1. Certified pure-`Nat` exponential upper bound for logarithm lower bounds -/

private def divCeil (a b : ℕ) : ℕ :=
  (a + b - 1) / b

private def expUbStep (a : ℕ) : ℕ :=
  let S : ℕ := 10 ^ 12
  let Q : ℕ := 640000
  S + divCeil (a * S) Q + divCeil (a ^ 2 * S) (2 * Q ^ 2) +
    divCeil (a ^ 3 * S) (6 * Q ^ 3) + divCeil (a ^ 4 * S) (24 * Q ^ 4) +
    divCeil (a ^ 5 * S) (100 * Q ^ 5)

private def sqCeil (z : ℕ) : ℕ :=
  divCeil (z * z) (10 ^ 12)

private def expUbNat (a : ℕ) : ℕ :=
  let z0 := expUbStep a
  let z1 := sqCeil z0
  let z2 := sqCeil z1
  let z3 := sqCeil z2
  let z4 := sqCeil z3
  let z5 := sqCeil z4
  sqCeil z5

private theorem divCeil_ge (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hnat : a ≤ divCeil a b * b := by
    unfold divCeil
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h1
    omega
  exact_mod_cast hnat

private theorem exp_div64_le_expUbStep {a : ℕ} (ha : a ≤ 160000) :
    Real.exp ((a : ℝ) / 640000) ≤ (expUbStep a : ℝ) / (10 ^ 12 : ℝ) := by
  set t : ℝ := (a : ℝ) / 640000
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    have haR : (a : ℝ) ≤ 160000 := by exact_mod_cast ha
    simp only [t]; linarith
  have hb := Real.exp_bound' ht0 ht1 (n := 5) (by decide)
  have hpoly :
      (∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ)) +
        t ^ 5 * ((5 : ℕ) + 1) / ((Nat.factorial 5 : ℝ) * (5 : ℕ)) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 100 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [hpoly] at hb
  have hSpos : (0 : ℝ) < (10 ^ 12 : ℝ) := by positivity
  have hc1 : t ≤ (divCeil (a * 10 ^ 12) 640000 : ℝ) / (10 ^ 12 : ℝ) := by
    have heq : t = ((a * 10 ^ 12 : ℕ) : ℝ) / ((640000 : ℕ) : ℝ) / (10 ^ 12 : ℝ) := by
      simp only [t]; push_cast; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (by norm_num)) hSpos.le
  have hc2 :
      t ^ 2 / 2 ≤ (divCeil (a ^ 2 * 10 ^ 12) (2 * 640000 ^ 2) : ℝ) / (10 ^ 12 : ℝ) := by
    have heq : t ^ 2 / 2 =
        ((a ^ 2 * 10 ^ 12 : ℕ) : ℝ) / ((2 * 640000 ^ 2 : ℕ) : ℝ) / (10 ^ 12 : ℝ) := by
      simp only [t]; push_cast; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (by norm_num)) hSpos.le
  have hc3 :
      t ^ 3 / 6 ≤ (divCeil (a ^ 3 * 10 ^ 12) (6 * 640000 ^ 3) : ℝ) / (10 ^ 12 : ℝ) := by
    have heq : t ^ 3 / 6 =
        ((a ^ 3 * 10 ^ 12 : ℕ) : ℝ) / ((6 * 640000 ^ 3 : ℕ) : ℝ) / (10 ^ 12 : ℝ) := by
      simp only [t]; push_cast; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (by norm_num)) hSpos.le
  have hc4 :
      t ^ 4 / 24 ≤ (divCeil (a ^ 4 * 10 ^ 12) (24 * 640000 ^ 4) : ℝ) / (10 ^ 12 : ℝ) := by
    have heq : t ^ 4 / 24 =
        ((a ^ 4 * 10 ^ 12 : ℕ) : ℝ) / ((24 * 640000 ^ 4 : ℕ) : ℝ) / (10 ^ 12 : ℝ) := by
      simp only [t]; push_cast; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (by norm_num)) hSpos.le
  have hc5 :
      t ^ 5 / 100 ≤ (divCeil (a ^ 5 * 10 ^ 12) (100 * 640000 ^ 5) : ℝ) / (10 ^ 12 : ℝ) := by
    have heq : t ^ 5 / 100 =
        ((a ^ 5 * 10 ^ 12 : ℕ) : ℝ) / ((100 * 640000 ^ 5 : ℕ) : ℝ) / (10 ^ 12 : ℝ) := by
      simp only [t]; push_cast; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (divCeil_ge _ (by norm_num)) hSpos.le
  have hrhs :
      1 + (divCeil (a * 10 ^ 12) 640000 : ℝ) / (10 ^ 12 : ℝ) +
        (divCeil (a ^ 2 * 10 ^ 12) (2 * 640000 ^ 2) : ℝ) / (10 ^ 12 : ℝ) +
        (divCeil (a ^ 3 * 10 ^ 12) (6 * 640000 ^ 3) : ℝ) / (10 ^ 12 : ℝ) +
        (divCeil (a ^ 4 * 10 ^ 12) (24 * 640000 ^ 4) : ℝ) / (10 ^ 12 : ℝ) +
        (divCeil (a ^ 5 * 10 ^ 12) (100 * 640000 ^ 5) : ℝ) / (10 ^ 12 : ℝ) =
      (expUbStep a : ℝ) / (10 ^ 12 : ℝ) := by
    simp only [expUbStep, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    ring
  linarith

private theorem sqCeil_sound {x : ℝ} {z : ℕ} (hx0 : 0 ≤ x)
    (hx : x ≤ (z : ℝ) / (10 ^ 12 : ℝ)) :
    x ^ 2 ≤ (sqCeil z : ℝ) / (10 ^ 12 : ℝ) := by
  calc x ^ 2 ≤ ((z : ℝ) / (10 ^ 12 : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    _ = ((z * z : ℕ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) / (10 ^ 12 : ℝ) := by push_cast; ring
    _ ≤ (sqCeil z : ℝ) / (10 ^ 12 : ℝ) :=
        div_le_div_of_nonneg_right (divCeil_ge (z * z) (by positivity)) (by positivity)

private theorem expUbNat_sound {a : ℕ} (ha : a ≤ 160000) :
    Real.exp ((a : ℝ) / 10000) ≤ (expUbNat a : ℝ) / (10 ^ 12 : ℝ) := by
  have h0 := exp_div64_le_expUbStep ha
  have h1 := sqCeil_sound (Real.exp_pos _).le h0
  have h2 := sqCeil_sound (by positivity) h1
  have h3 := sqCeil_sound (by positivity) h2
  have h4 := sqCeil_sound (by positivity) h3
  have h5 := sqCeil_sound (by positivity) h4
  have h6 := sqCeil_sound (by positivity) h5
  have hexp :
      Real.exp ((a : ℝ) / 10000) =
        ((((((Real.exp ((a : ℝ) / 640000)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul,
        ← exp_natCast_mul, ← exp_natCast_mul, ← exp_natCast_mul]
    congr 1; ring
  rw [hexp]
  exact h6

private theorem log_ge_of_expUbNat {m a : ℕ} (ha : a ≤ 160000)
    (hle : expUbNat a ≤ m * 10 ^ 12) :
    (a : ℝ) / 10000 ≤ Real.log (m : ℝ) := by
  have hleR : (expUbNat a : ℝ) ≤ (m : ℝ) * (10 ^ 12 : ℝ) := by exact_mod_cast hle
  have hexp : Real.exp ((a : ℝ) / 10000) ≤ (m : ℝ) := by
    calc Real.exp ((a : ℝ) / 10000) ≤ (expUbNat a : ℝ) / (10 ^ 12 : ℝ) := expUbNat_sound ha
      _ ≤ ((m : ℝ) * (10 ^ 12 : ℝ)) / (10 ^ 12 : ℝ) := by linarith
      _ = (m : ℝ) := by ring
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private theorem log_750000_ge : (13527 / 1000 : ℝ) ≤ Real.log 750000 := by
  have hnat : expUbNat 135270 ≤ 750000 * 10 ^ 12 := by decide
  have h := log_ge_of_expUbNat (m := 750000) (a := 135270) (by omega) hnat
  norm_num at h ⊢
  exact h

/-! ### 2. Base constant `C_750000 ≥ 0` via 20 uniform buckets (`W = 37500`) -/

private theorem two_div_two_mul_add_one_le_log_div (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) / (2 * (k : ℝ) + 1) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set u : ℝ := 1 / (2 * (k : ℝ) + 1)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by
    simp only [u]
    rw [div_lt_one (by linarith)]
    linarith
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt g (1 / (1 + t) - (-1) / (1 - t) - 2) t := by
    intro t ht
    have h1p : (1 + t) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t) ≠ 0 := by linarith [ht.2, hu1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa [one_div] using hlin.log h1p
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa [div_eq_mul_inv] using hlin.log h1m
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact (hd1.sub hd2).sub hd3
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc 0 u := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have h1p : 0 < 1 + t := by linarith [hmem.1]
      have h1m : 0 < 1 - t := by linarith [hmem.2, hu1]
      have heq : 1 / (1 + t) - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
        field_simp [h1p.ne', h1m.ne']; ring
      rw [heq]
      positivity
  have hge : g 0 ≤ g u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
  have hg0 : g 0 = 0 := by simp [g]
  have hratio : (1 + u) / (1 - u) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    simp only [u, Nat.cast_add, Nat.cast_one]
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
    have h1mu : 1 - 1 / (2 * (k : ℝ) + 1) ≠ 0 := by
      have : 1 / (2 * (k : ℝ) + 1) < 1 := hu1
      linarith
    field_simp [h2k, hkpos.ne']
    ring
  have hlog_eq :
      Real.log (1 + u) - Real.log (1 - u) = Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    rw [← Real.log_div (by linarith) (by linarith), hratio]
  have h2u : 2 * u = (2 : ℝ) / (2 * (k : ℝ) + 1) := by simp only [u]; ring
  simp only [g] at hge
  linarith

private theorem sum_Ico_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']
      have hb0 : ((b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Real.log_div hb1 hb0]
      ring

private theorem primeCounting_eq_sum_Ioc (m : ℕ) :
    (m.primeCounting : ℝ) = ∑ _p ∈ (Finset.Ioc 0 m).filter Nat.Prime, (1 : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hp_lt, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hp_le⟩, hp⟩
    exact ⟨by omega, hp⟩

private theorem bucket_sum_le_primeCounting_mul_log_sub_theta :
    ∑ k ∈ Finset.Icc 1 19,
        ((k * 37500).primeCounting : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤
      ((750000 : ℕ).primeCounting : ℝ) * Real.log 750000 - Chebyshev.theta 750000 := by
  set P := (Finset.Ioc 0 750000).filter Nat.Prime
  have hpiN : ((750000 : ℕ).primeCounting : ℝ) = ∑ _p ∈ P, (1 : ℝ) :=
    primeCounting_eq_sum_Ioc 750000
  have hthN : Chebyshev.theta 750000 = ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [Chebyshev.theta]
    have hfl : Nat.floor (750000 : ℝ) = 750000 := by norm_num
    rw [hfl]
  have hrhs :
      ((750000 : ℕ).primeCounting : ℝ) * Real.log 750000 - Chebyshev.theta 750000 =
        ∑ p ∈ P, (Real.log 750000 - Real.log (p : ℝ)) := by
    rw [hpiN, hthN, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs_k : ∀ k ∈ Finset.Icc 1 19,
      ((k * 37500).primeCounting : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        ∑ p ∈ P,
          (if p ≤ k * 37500 then Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) else 0) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [primeCounting_eq_sum_Ioc (k * 37500), Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : P.filter (· ≤ k * 37500) = (Finset.Ioc 0 (k * 37500)).filter Nat.Prime := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h0, _⟩, hp⟩, hle⟩; exact ⟨⟨h0, hle⟩, hp⟩
      · rintro ⟨⟨h0, hle⟩, hp⟩; exact ⟨⟨⟨h0, by omega⟩, hp⟩, hle⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hlhs_k, Finset.sum_comm, hrhs]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hp0, hpN⟩, _⟩ := hp
  set k0 : ℕ := (p + 37499) / 37500
  have hk0_lo : 1 ≤ k0 := by omega
  have hk0_hi : k0 ≤ 20 := by omega
  have hp_le_k0 : p ≤ k0 * 37500 := by omega
  have hfilt_k : (Finset.Icc 1 19).filter (fun k ↦ p ≤ k * 37500) = Finset.Ico k0 20 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hfilt_k, sum_Ico_log_div hk0_lo hk0_hi]
  have hlog20 : Real.log (750000 : ℝ) = Real.log (20 : ℝ) + Real.log (37500 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlogk0 :
      Real.log ((k0 * 37500 : ℕ) : ℝ) = Real.log (k0 : ℝ) + Real.log (37500 : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (by norm_num)]
    norm_num
  have hlog_mono : Real.log (p : ℝ) ≤ Real.log ((k0 * 37500 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hp0) (by exact_mod_cast hp_le_k0)
  simp only [Nat.cast_ofNat]
  linarith

private theorem bucket_weighted_sum_ge :
    (750000 : ℝ) ≤
      (13527 / 1000 : ℝ) *
        ∑ k ∈ Finset.Icc (1 : ℕ) 19,
          ((k * 37500).primeCounting : ℝ) * ((2 : ℝ) / (2 * (k : ℝ) + 1)) := by
  have h1 : (3968 : ℝ) ≤ ((1 * 37500).primeCounting : ℝ) := by
    exact_mod_cast lowBounds_le_primeCounting (37500, 3968) (by decide)
  have h2 : (7393 : ℝ) ≤ ((2 * 37500).primeCounting : ℝ) := by
    exact_mod_cast lowBounds_le_primeCounting (75000, 7393) (by decide)
  have h3 : (10662 : ℝ) ≤ ((3 * 37500).primeCounting : ℝ) := by
    exact_mod_cast lowBounds_le_primeCounting (112500, 10662) (by decide)
  have h4 : (13848 : ℝ) ≤ ((4 * 37500).primeCounting : ℝ) := by
    exact_mod_cast lowBounds_le_primeCounting (150000, 13848) (by decide)
  have h5 : (16964 : ℝ) ≤ ((5 * 37500).primeCounting : ℝ) := by
    exact_mod_cast lowBounds_le_primeCounting (187500, 16964) (by decide)
  have h6 : (20020 : ℝ) ≤ ((6 * 37500).primeCounting : ℝ) := by
    exact_mod_cast lowBounds_le_primeCounting (225000, 20020) (by decide)
  have h7 : (23027 : ℝ) ≤ ((7 * 37500).primeCounting : ℝ) := by
    exact_mod_cast lowBounds_le_primeCounting (262500, 23027) (by decide)
  have h8 : (25997 : ℝ) ≤ ((8 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (300000, 25997) (by decide)
  have h9 : (28995 : ℝ) ≤ ((9 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (337500, 28995) (by decide)
  have h10 : (31904 : ℝ) ≤ ((10 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (375000, 31904) (by decide)
  have h11 : (34811 : ℝ) ≤ ((11 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (412500, 34811) (by decide)
  have h12 : (37706 : ℝ) ≤ ((12 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (450000, 37706) (by decide)
  have h13 : (40568 : ℝ) ≤ ((13 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (487500, 40568) (by decide)
  have h14 : (43442 : ℝ) ≤ ((14 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (525000, 43442) (by decide)
  have h15 : (46257 : ℝ) ≤ ((15 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (562500, 46257) (by decide)
  have h16 : (49098 : ℝ) ≤ ((16 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (600000, 49098) (by decide)
  have h17 : (51907 : ℝ) ≤ ((17 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (637500, 51907) (by decide)
  have h18 : (54686 : ℝ) ≤ ((18 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (675000, 54686) (by decide)
  have h19 : (57495 : ℝ) ≤ ((19 * 37500).primeCounting : ℝ) := by
    exact_mod_cast highBounds_le_primeCounting (712500, 57495) (by decide)
  have hsum : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.Icc (1 : ℕ) 19, f k =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
      f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
    intro f
    have hIcc : Finset.Icc (1 : ℕ) 19 = (Finset.range 19).image (· + 1) := by decide
    rw [hIcc, Finset.sum_image (by intro a _ b _ h; exact Nat.succ_injective h)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hsum]
  simp only [Nat.cast_ofNat]
  linarith

private theorem const_750000_nonneg :
    (750000 : ℝ) / Real.log 750000 ^ 2 ≤
      ((750000 : ℕ).primeCounting : ℝ) - Chebyshev.theta 750000 / Real.log 750000 := by
  have hlog : (13527 / 1000 : ℝ) ≤ Real.log 750000 := log_750000_ge
  have hlog_pos : 0 < Real.log 750000 := by linarith
  have hsum_le :
      ∑ k ∈ Finset.Icc (1 : ℕ) 19,
          ((k * 37500).primeCounting : ℝ) * ((2 : ℝ) / (2 * (k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) 19,
          ((k * 37500).primeCounting : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (two_div_two_mul_add_one_le_log_div k (Finset.mem_Icc.mp hk).1) (Nat.cast_nonneg _)
  have hsum_nn :
      0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 19,
        ((k * 37500).primeCounting : ℝ) * ((2 : ℝ) / (2 * (k : ℝ) + 1)) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hprod :
      (750000 : ℝ) ≤
        Real.log 750000 *
          (((750000 : ℕ).primeCounting : ℝ) * Real.log 750000 - Chebyshev.theta 750000) := by
    calc (750000 : ℝ)
        ≤ (13527 / 1000 : ℝ) *
            ∑ k ∈ Finset.Icc (1 : ℕ) 19,
              ((k * 37500).primeCounting : ℝ) * ((2 : ℝ) / (2 * (k : ℝ) + 1)) :=
          bucket_weighted_sum_ge
      _ ≤ Real.log 750000 *
            ∑ k ∈ Finset.Icc (1 : ℕ) 19,
              ((k * 37500).primeCounting : ℝ) * ((2 : ℝ) / (2 * (k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hlog hsum_nn
      _ ≤ Real.log 750000 *
            ∑ k ∈ Finset.Icc (1 : ℕ) 19,
              ((k * 37500).primeCounting : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le hlog_pos.le
      _ ≤ Real.log 750000 *
            (((750000 : ℕ).primeCounting : ℝ) * Real.log 750000 - Chebyshev.theta 750000) :=
          mul_le_mul_of_nonneg_left bucket_sum_le_primeCounting_mul_log_sub_theta hlog_pos.le
  rw [div_le_iff₀ (pow_pos hlog_pos 2)]
  have hdiv :
      Chebyshev.theta 750000 / Real.log 750000 * Real.log 750000 ^ 2 =
        Real.log 750000 * Chebyshev.theta 750000 := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hlog_pos.ne', mul_comm]
  have heq :
      (((750000 : ℕ).primeCounting : ℝ) - Chebyshev.theta 750000 / Real.log 750000) *
        Real.log 750000 ^ 2 =
      Real.log 750000 *
        (((750000 : ℕ).primeCounting : ℝ) * Real.log 750000 - Chebyshev.theta 750000) := by
    rw [sub_mul, hdiv]
    ring
  linarith

/-! ### 3. Analytic range `x ≥ 750000` via Abel summation and FTC -/

private theorem rosserSchoenfeld_ge_750000 {x : ℝ} (hx : 750000 ≤ x) :
    x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) := by
  have h2x : (2 : ℝ) ≤ x := by linarith
  have h2N : (2 : ℝ) ≤ 750000 := by norm_num
  have hpi_x := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2x
  have hpi_N := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2N
  have hflN : Nat.floor (750000 : ℝ) = 750000 := by norm_num
  rw [hflN] at hpi_N
  have hint_2N : IntervalIntegrable
      (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 750000 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h2N]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 750000
  have hint_Nx : IntervalIntegrable
      (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume 750000 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
      (Set.Icc_subset_Icc_left h2N)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2N hint_Nx
  let F : ℝ → ℝ := fun t ↦ t / Real.log t ^ 2
  let F' : ℝ → ℝ := fun t ↦ 1 / Real.log t ^ 2 - 2 / Real.log t ^ 3
  have hderiv : ∀ t ∈ Set.uIcc 750000 x, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hd_sq : HasDerivAt (fun s : ℝ ↦ Real.log s ^ 2) (2 * Real.log t * t⁻¹) t := by
      simpa [mul_assoc] using (Real.hasDerivAt_log ht0).fun_pow 2
    have hd : HasDerivAt F
        ((1 * Real.log t ^ 2 - t * (2 * Real.log t * t⁻¹)) / (Real.log t ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div hd_sq (pow_ne_zero 2 hlt_pos.ne')
    refine hd.congr_deriv ?_
    simp only [F']
    field_simp [ht0, hlt_pos.ne']
  have hcont_F' : ContinuousOn F' (Set.uIcc 750000 x) := by
    rw [Set.uIcc_of_le hx]
    intro t ht
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_c : ContinuousAt Real.log t := Real.continuousAt_log ht0
    have h1 : ContinuousAt (fun s : ℝ ↦ 1 / Real.log s ^ 2) t :=
      continuousAt_const.div (hlog_c.pow 2) (pow_ne_zero 2 hlt_pos.ne')
    have h2 : ContinuousAt (fun s : ℝ ↦ 2 / Real.log s ^ 3) t :=
      continuousAt_const.div (hlog_c.pow 3) (pow_ne_zero 3 hlt_pos.ne')
    exact (h1.sub h2).continuousWithinAt
  have hint_F' : IntervalIntegrable F' volume 750000 x := hcont_F'.intervalIntegrable
  have hftc : ∫ t in (750000 : ℝ)..x, F' t = F x - F 750000 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_F'
  have hmono_int :
      ∫ t in (750000 : ℝ)..x, F' t ≤
        ∫ t in (750000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    refine intervalIntegral.integral_mono_on hx hint_F' hint_Nx fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hth := theta_ge_rosser_schoenfeld ht.1
    have hdiv := div_le_div_of_nonneg_right hth (by positivity : 0 ≤ t * Real.log t ^ 2)
    have hsimp :
        t * (1 - 1 / (2 * Real.log t)) / (t * Real.log t ^ 2) =
          1 / Real.log t ^ 2 - 1 / (2 * Real.log t ^ 3) := by
      field_simp [ht_pos.ne', hlt_pos.ne']
    have hgap :
        1 / Real.log t ^ 2 - 2 / Real.log t ^ 3 ≤
          1 / Real.log t ^ 2 - 1 / (2 * Real.log t ^ 3) := by
      have hpos : 0 < 1 / Real.log t ^ 3 := by positivity
      linarith [show 1 / (2 * Real.log t ^ 3) = (1 / 2) * (1 / Real.log t ^ 3) by ring,
                show 2 / Real.log t ^ 3 = 2 * (1 / Real.log t ^ 3) by ring]
    simp only [F']
    linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hth_x : x / Real.log x - x / (2 * Real.log x ^ 2) ≤ Chebyshev.theta x / Real.log x := by
    have h1 := div_le_div_of_nonneg_right (theta_ge_rosser_schoenfeld hx) hlogx_pos.le
    have h2 : x * (1 - 1 / (2 * Real.log x)) / Real.log x =
        x / Real.log x - x / (2 * Real.log x ^ 2) := by
      field_simp [hlogx_pos.ne']
    linarith
  have htarget_eq :
      x / Real.log x * (1 + 1 / (2 * Real.log x)) =
        (x / Real.log x - x / (2 * Real.log x ^ 2)) + x / Real.log x ^ 2 := by
    field_simp [hlogx_pos.ne']
    ring
  have hcN := const_750000_nonneg
  simp only [F] at hftc
  linarith

/-! ### 4. Certified finite range `59 ≤ x ≤ 750000` -/

private theorem log_59_ge_four : (4 : ℝ) ≤ Real.log 59 := by
  have he4 : Real.exp 4 ≤ 59 := by
    have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
      _ ≤ 59 := by norm_num
  have hlog := Real.log_le_log (Real.exp_pos 4) he4
  rwa [Real.log_exp] at hlog

private theorem rsLower_mono :
    MonotoneOn (fun x : ℝ ↦ x / Real.log x * (1 + 1 / (2 * Real.log x))) (Set.Ici 59) := by
  let f : ℝ → ℝ := fun x ↦ x / Real.log x * (1 + 1 / (2 * Real.log x))
  have hderiv : ∀ x ∈ Set.Ici (59 : ℝ),
      HasDerivAt f ((2 * Real.log x ^ 2 - Real.log x - 2) / (2 * Real.log x ^ 3)) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hlog4 : (4 : ℝ) ≤ Real.log x :=
      le_trans log_59_ge_four (Real.log_le_log (by norm_num) hx)
    have hlog0 : Real.log x ≠ 0 := by linarith
    have hd_log := Real.hasDerivAt_log hxpos.ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ t / Real.log t)
        ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x :=
      (hasDerivAt_id x).div hd_log hlog0
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + 1 / (2 * Real.log t))
        (-(2 * x⁻¹) / (2 * Real.log x) ^ 2) x := by
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) (2 * x⁻¹) x := hd_log.const_mul 2
      have hinv := (hasDerivAt_const x (1 : ℝ)).div hden (mul_ne_zero two_ne_zero hlog0)
      simpa using hinv.const_add 1
    have hmul := hd1.mul hd2
    convert hmul using 1
    field_simp [hxpos.ne', hlog0]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 59) ?_ ?_ ?_
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hmem : x ∈ Set.Ici (59 : ℝ) := interior_subset hx
    rw [(hderiv x hmem).deriv]
    have hlog4 : (4 : ℝ) ≤ Real.log x :=
      le_trans log_59_ge_four (Real.log_le_log (by norm_num) hmem)
    have hnum : 0 ≤ 2 * Real.log x ^ 2 - Real.log x - 2 := by nlinarith
    have hden : 0 < 2 * Real.log x ^ 3 := by positivity
    exact div_nonneg hnum hden.le

private def checkStepNat (m mNext c aNext : ℕ) : Bool :=
  decide (m < mNext) && decide (0 < aNext) && decide (aNext ≤ 160000) &&
  decide (expUbNat aNext ≤ mNext * 10 ^ 12) &&
  decide (mNext * 10000 * (2 * aNext + 10000) ≤ c * 2 * aNext * aNext)

private theorem checkStepNat_sound {m mNext c aNext : ℕ} {x : ℝ}
    (hm59 : 59 ≤ m) (hc : c ≤ m.primeCounting)
    (hchk : checkStepNat m mNext c aNext = true)
    (hx1 : (m : ℝ) ≤ x) (hx2 : x ≤ (mNext : ℝ)) :
    x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) := by
  simp only [checkStepNat, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨_, ha0⟩, ha16⟩, hexp⟩, hmain⟩ := hchk
  have hlog : (aNext : ℝ) / 10000 ≤ Real.log (mNext : ℝ) := log_ge_of_expUbNat ha16 hexp
  have haR : (0 : ℝ) < (aNext : ℝ) / 10000 := by positivity
  have hlog_pos : 0 < Real.log (mNext : ℝ) := lt_of_lt_of_le haR hlog
  have hmono :
      x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤
        (mNext : ℝ) / Real.log (mNext : ℝ) * (1 + 1 / (2 * Real.log (mNext : ℝ))) := by
    have hm59R : (59 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm59
    exact rsLower_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hx2
  have hdiv1 : (mNext : ℝ) / Real.log (mNext : ℝ) ≤ (mNext : ℝ) / ((aNext : ℝ) / 10000) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) haR hlog
  have hdiv2 :
      1 + 1 / (2 * Real.log (mNext : ℝ)) ≤ 1 + 1 / (2 * ((aNext : ℝ) / 10000)) := by
    have h2 : 2 * ((aNext : ℝ) / 10000) ≤ 2 * Real.log (mNext : ℝ) := by linarith
    have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) h2
    linarith
  have hstepR :
      (mNext : ℝ) / ((aNext : ℝ) / 10000) *
        (1 + 1 / (2 * ((aNext : ℝ) / 10000))) ≤ (c : ℝ) := by
    have hmainR :
        (mNext : ℝ) * 10000 * (2 * (aNext : ℝ) + 10000) ≤
          (c : ℝ) * 2 * (aNext : ℝ) * (aNext : ℝ) := by exact_mod_cast hmain
    have ha_pos : (0 : ℝ) < (aNext : ℝ) := Nat.cast_pos.mpr ha0
    have heq :
        (mNext : ℝ) / ((aNext : ℝ) / 10000) * (1 + 1 / (2 * ((aNext : ℝ) / 10000))) =
          ((mNext : ℝ) * 10000 * (2 * (aNext : ℝ) + 10000)) /
            (2 * (aNext : ℝ) * (aNext : ℝ)) := by
      field_simp [ha_pos.ne']
    rw [heq, div_le_iff₀ (by positivity)]
    linarith
  have hmul :
      (mNext : ℝ) / Real.log (mNext : ℝ) *
        (1 + 1 / (2 * Real.log (mNext : ℝ))) ≤ (c : ℝ) := by
    calc (mNext : ℝ) / Real.log (mNext : ℝ) * (1 + 1 / (2 * Real.log (mNext : ℝ)))
        ≤ (mNext : ℝ) / ((aNext : ℝ) / 10000) * (1 + 1 / (2 * ((aNext : ℝ) / 10000))) :=
          mul_le_mul hdiv1 hdiv2 (by positivity) (by positivity)
      _ ≤ (c : ℝ) := hstepR
  have hpi : (c : ℝ) ≤ ((Nat.floor x).primeCounting : ℝ) := by
    have hfl : m ≤ Nat.floor x := Nat.le_floor hx1
    have hle : c ≤ (Nat.floor x).primeCounting :=
      le_trans hc (Nat.monotone_primeCounting hfl)
    exact_mod_cast hle
  linarith

private def checkChain (lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => lo == hi
  | (m, mNext, c, aNext) :: rest =>
      (m == lo) && checkStepNat m mNext c aNext && checkChain mNext hi rest

private theorem checkChain_sound :
    ∀ {lo hi : ℕ} {xs : List (ℕ × ℕ × ℕ × ℕ)} {x : ℝ},
      xs ≠ [] →
      59 ≤ lo →
      (∀ e ∈ xs, e.2.2.1 ≤ e.1.primeCounting) →
      checkChain lo hi xs = true →
      (lo : ℝ) ≤ x → x ≤ (hi : ℝ) →
      x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ)
  | _, _, [], _, hne, _, _, _, _, _ => absurd rfl hne
  | lo, hi, (m, mNext, c, aNext) :: rest, x, _, hlo, hpi, hchk, hx1, hx2 => by
      simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨hmlo, hstep⟩, hrest⟩ := hchk
      subst hmlo
      rcases le_or_gt x (mNext : ℝ) with hle | hgt
      · exact checkStepNat_sound hlo (hpi (m, mNext, c, aNext) (List.mem_cons_self ..))
          hstep hx1 hle
      · have hm_lt : m < mNext := by
          simp only [checkStepNat, Bool.and_eq_true, decide_eq_true_eq] at hstep
          exact hstep.1.1.1.1
        cases rest with
        | nil =>
          simp only [checkChain, beq_iff_eq] at hrest
          subst hrest
          linarith
        | cons e' rest' =>
          exact checkChain_sound (List.cons_ne_nil e' rest') (by omega)
            (fun e he ↦ hpi e (List.mem_cons_of_mem _ he)) hrest hgt.le hx2

private def msSmall : List (ℕ × ℕ × ℕ × ℕ) :=
  [(59, 62, 17, 41271), (62, 67, 18, 42046), (67, 73, 19, 42904), (73, 83, 21, 44188),
   (83, 94, 23, 45432), (94, 99, 24, 45951), (99, 105, 25, 46539), (105, 116, 27, 47535),
   (116, 133, 30, 48903), (133, 144, 32, 49698), (144, 156, 34, 50498), (156, 168, 36, 51239),
   (168, 186, 39, 52257), (186, 204, 42, 53181), (204, 228, 46, 54293), (228, 247, 49, 55093),
   (247, 272, 53, 56058), (272, 305, 58, 57203), (305, 331, 62, 58021), (331, 364, 67, 58971),
   (364, 397, 72, 59839), (397, 438, 78, 60822), (438, 479, 84, 61716), (479, 535, 92, 62822),
   (535, 584, 99, 63699), (584, 634, 106, 64520), (634, 699, 115, 65496), (699, 773, 125, 66502),
   (773, 862, 137, 67592), (862, 952, 149, 68585)]

private def msLow1 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(952, 1043, 161, 69498), (1043, 1151, 175, 70483), (1151, 1268, 190, 71451),
   (1268, 1387, 205, 72348), (1387, 1514, 221, 73225), (1514, 1668, 240, 74193),
   (1668, 1847, 262, 75213), (1847, 2021, 283, 76113), (2021, 2213, 306, 77021),
   (2213, 2415, 330, 77894), (2415, 2654, 358, 78838), (2654, 2869, 383, 79617),
   (2869, 3155, 416, 80567), (3155, 3419, 446, 81371), (3419, 3720, 480, 82214),
   (3720, 4068, 519, 83109), (4068, 4438, 560, 83979), (4438, 4821, 602, 84807),
   (4821, 5253, 649, 85665), (5253, 5698, 697, 86478), (5698, 6193, 750, 87311),
   (6193, 6703, 804, 88103), (6703, 7283, 865, 88932), (7283, 7897, 929, 89742),
   (7897, 8554, 997, 90541), (8554, 9227, 1066, 91298), (9227, 9993, 1144, 92096),
   (9993, 10834, 1229, 92904), (10834, 11702, 1316, 93675), (11702, 12597, 1405, 94412),
   (12597, 13600, 1504, 95178), (13600, 14661, 1608, 95929), (14661, 15781, 1717, 96665),
   (15781, 17054, 1840, 97441), (17054, 18388, 1968, 98194), (18388, 19836, 2106, 98952),
   (19836, 21285, 2243, 99657), (21285, 22859, 2391, 100370), (22859, 24584, 2552, 101098)]

private def msLow2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(24584, 26449, 2725, 101829), (26449, 28414, 2906, 102546), (28414, 30445, 3092, 103236),
   (30445, 32589, 3287, 103917), (32589, 34922, 3498, 104608), (34922, 37471, 3727, 105313),
   (37471, 40135, 3965, 105999), (40135, 42962, 4216, 106680), (42962, 46078, 4491, 107380),
   (46078, 49225, 4767, 108041), (49225, 52595, 5061, 108703), (52595, 56169, 5371, 109361),
   (56169, 59960, 5698, 110014), (59960, 64111, 6054, 110683), (64111, 68437, 6423, 111336),
   (68437, 72917, 6803, 111970), (72917, 77728, 7209, 112609), (77728, 82863, 7640, 113249),
   (82863, 88336, 8097, 113888), (88336, 93971, 8565, 114507), (93971, 100046, 9067, 115133),
   (100046, 106468, 9595, 115755), (106468, 113252, 10150, 116373),
   (113252, 120414, 10733, 116986), (120414, 127858, 11336, 117586),
   (127858, 135796, 11976, 118188), (135796, 144209, 12651, 118790),
   (144209, 153052, 13357, 119385), (153052, 162551, 14112, 119987),
   (162551, 172373, 14889, 120573), (172373, 182672, 15700, 121154),
   (182672, 193579, 16555, 121734), (193579, 205201, 17462, 122317),
   (205201, 217261, 18399, 122888), (217261, 229994, 19384, 123457),
   (229994, 243667, 20437, 124035), (243667, 257804, 21521, 124599),
   (257804, 272708, 22659, 125161), (272708, 288542, 23863, 125725),
   (288542, 304919, 25103, 126277)]

private def msHigh : List (ℕ × ℕ × ℕ × ℕ) :=
  [(304919, 322148, 26402, 126827), (322148, 340526, 27782, 127382),
   (340526, 359793, 29223, 127932), (359793, 380282, 30749, 128486),
   (380282, 401445, 32319, 129028), (401445, 423697, 33963, 129567),
   (423697, 446945, 35674, 130101), (446945, 471582, 37480, 130638),
   (471582, 497214, 39352, 131167), (497214, 524267, 41320, 131697),
   (524267, 552802, 43388, 132227), (552802, 582510, 45533, 132750),
   (582510, 613691, 47776, 133272), (613691, 646655, 50138, 133795),
   (646655, 680715, 52570, 134308), (680715, 716545, 55119, 134821),
   (716545, 750000, 57788, 135277)]

private theorem msSmall_chain_ok : checkChain 59 952 msSmall = true := rfl

private theorem msLow1_chain_ok : checkChain 952 24584 msLow1 = true := rfl

private theorem msLow2_chain_ok : checkChain 24584 304919 msLow2 = true := rfl

private theorem msHigh_chain_ok : checkChain 304919 750000 msHigh = true := rfl

private theorem msSmall_pi_ok :
    msSmall.all (fun e ↦ decide (e.2.2.1 ≤ smallPrimesCount e.1)) = true := rfl

private theorem msLow1_pi_ok :
    msLow1.all (fun e ↦ lowBounds.elem (e.1, e.2.2.1)) = true := rfl

private theorem msLow2_pi_ok :
    msLow2.all (fun e ↦ lowBounds.elem (e.1, e.2.2.1)) = true := rfl

private theorem msHigh_pi_ok :
    msHigh.all (fun e ↦ highBounds.elem (e.1, e.2.2.1)) = true := rfl

private theorem rosserSchoenfeld_le_750000 {x : ℝ} (hx1 : 59 ≤ x) (hx2 : x ≤ 750000) :
    x / Real.log x * (1 + 1 / (2 * Real.log x)) ≤ ((Nat.floor x).primeCounting : ℝ) := by
  have hpi_small : ∀ e ∈ msSmall, e.2.2.1 ≤ e.1.primeCounting := by
    intro e he
    have h := List.all_eq_true.mp msSmall_pi_ok e he
    simp only [decide_eq_true_eq] at h
    exact le_trans h (smallPrimesCount_le_primeCounting e.1)
  have hpi_low1 : ∀ e ∈ msLow1, e.2.2.1 ≤ e.1.primeCounting := by
    intro e he
    have h := List.mem_of_elem_eq_true (List.all_eq_true.mp msLow1_pi_ok e he)
    exact lowBounds_le_primeCounting (e.1, e.2.2.1) h
  have hpi_low2 : ∀ e ∈ msLow2, e.2.2.1 ≤ e.1.primeCounting := by
    intro e he
    have h := List.mem_of_elem_eq_true (List.all_eq_true.mp msLow2_pi_ok e he)
    exact lowBounds_le_primeCounting (e.1, e.2.2.1) h
  have hpi_high : ∀ e ∈ msHigh, e.2.2.1 ≤ e.1.primeCounting := by
    intro e he
    have h := List.mem_of_elem_eq_true (List.all_eq_true.mp msHigh_pi_ok e he)
    exact highBounds_le_primeCounting (e.1, e.2.2.1) h
  rcases le_or_gt x (952 : ℝ) with h1 | h1
  · exact checkChain_sound (by decide) (by omega) hpi_small msSmall_chain_ok
      (by exact_mod_cast hx1) h1
  · rcases le_or_gt x (24584 : ℝ) with h2 | h2
    · exact checkChain_sound (by decide) (by omega) hpi_low1 msLow1_chain_ok h1.le h2
    · rcases le_or_gt x (304919 : ℝ) with h3 | h3
      · exact checkChain_sound (by decide) (by omega) hpi_low2 msLow2_chain_ok h2.le h3
      · exact checkChain_sound (by decide) (by omega) hpi_high msHigh_chain_ok h3.le
          (by exact_mod_cast hx2)

/-! ### 5. Main theorem -/

/-- Pure-proof under standard Lean axioms of the canonical Rosser–Schoenfeld prime-counting lower
bound:
for all real `x ≥ 59`, `x / log x * (1 + 1 / (2 * log x)) ≤ π(⌊x⌋₊)`. -/
theorem rosserSchoenfeldPrimeCountingBound_proved : Nat.RosserSchoenfeldPrimeCountingBound := by
  intro x hx
  rcases le_or_gt x 750000 with hle | hgt
  · exact rosserSchoenfeld_le_750000 hx hle
  · exact rosserSchoenfeld_ge_750000 hgt.le

end ExplicitPrimeAbundancy
