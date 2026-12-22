module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Quasiperiodic Non-Periodicity, Bohr–Fourier Means, and Memoryless Survival

Analytic infrastructure for quasiperiodic spectral oscillations and exponential spacing laws:
1. **Prime log irrationality**: `Real.irrational_log_div_log_of_prime` and
   `Real.not_exists_pos_nat_mul_log_eq_mul_log` for distinct primes $p \neq q$.
2. **Bohr–Fourier means & non-periodicity**: `Function.IsPosPeriodic`, `Real.HasBohrFourierCoeff`,
   exact Bohr–Fourier spectrum of continuous $P$-periodic functions, and
   `Real.not_isPosPeriodic_of_incommensurable_bohrCoeffs`, applied to `Real.logCircleOsc`
   $g_{r,\omega}(t) = \mathrm{Im}\log(1 + r e^{i\omega t})$ ($|r| < 1$) and multi-prime sums.
3. **Memoryless survival**: `Real.eq_exp_neg_mul_of_memoryless`, unit-mean normalization
   `Real.eq_exp_neg_of_memoryless_of_integral_eq_one`, and positive/negative witnesses.

## Main declarations

* `Real.not_exists_pos_nat_mul_log_eq_mul_log`, `Real.irrational_log_div_log_of_prime`
* `Function.IsPosPeriodic`, `Function.isPosPeriodic_def`, `Function.isPosPeriodic_iff`,
  `Function.isPosPeriodic_const`, `Function.isPosPeriodic_sin`, `Function.not_isPosPeriodic_id`
* `Real.HasBohrFourierCoeff`, `Real.hasBohrFourierCoeff_def`,
  `Real.hasBohrFourierCoeff_zero_of_periodic`,
  `Real.hasBohrFourierCoeff_of_periodic_of_eq_two_pi_mul_int`,
  `Real.exists_mul_eq_two_pi_mul_int_of_periodic_of_hasBohrFourierCoeff`,
  `Real.not_isPosPeriodic_of_incommensurable_bohrCoeffs`
* `Real.logCircleOsc`, `Real.logCircleOsc_def`, `Real.logCircleOsc_zero_left`,
  `Real.continuous_logCircleOsc`, `Real.periodic_logCircleOsc`, `Real.logCircleOsc_eq_arctan`,
  `Real.logCircleOsc_eq_half_sub_arctan_tan`, `Real.hasBohrFourierCoeff_logCircleOsc_self`,
  `Real.hasBohrFourierCoeff_logCircleOsc_zero_of_forall_ne`,
  `Real.hasBohrFourierCoeff_logCircleOsc_zero_of_irrational`,
  `Real.periodic_primeFactorLogCircleSum_of_prime`,
  `Real.isPosPeriodic_primeFactorLogCircleSum_of_prime`,
  `Real.not_isPosPeriodic_primeFactorLogCircleSum`
* `Real.eq_exp_neg_mul_of_memoryless`, `Real.eq_exp_neg_of_memoryless_of_integral_eq_one`,
  `Real.exp_neg_satisfies_memoryless_unit_mean`, `Real.not_memoryless_wigner_surmise`
-/

open scoped Topology
open Filter MeasureTheory Set

/-! ### Section 1: Irrationality of prime logarithm ratios -/

namespace Real
public section

/-- For distinct primes `p` and `q`, no positive naturals satisfy `m * log p = n * log q`. -/
theorem not_exists_pos_nat_mul_log_eq_mul_log {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) * Real.log p = (n : ℝ) * Real.log q := by
  rintro ⟨m, n, hm, -, hEq⟩
  have hpowR : (p : ℝ) ^ m = (q : ℝ) ^ n := Real.log_injOn_pos
    (pow_pos (by exact_mod_cast hp.pos) m) (pow_pos (by exact_mod_cast hq.pos) n)
    (by simpa [Real.log_pow] using hEq)
  have hpow : p ^ m = q ^ n := by exact_mod_cast hpowR
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
    (hp.dvd_of_dvd_pow (hpow ▸ dvd_pow_self p hm.ne')))

/-- For distinct primes `p` and `q`, the ratio `log p / log q` is irrational. -/
theorem irrational_log_div_log_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Real.log p / Real.log q) := by
  rw [irrational_iff_ne_rational]; intro a b hb hEq
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hmul : (b : ℝ) * Real.log p = (a : ℝ) * Real.log q := by
    have h1 := congrArg (fun x : ℝ ↦ (b : ℝ) * x * Real.log q) hEq
    field_simp [hbR, hlq.ne'] at h1; linarith
  have ha0 : a ≠ 0 := fun ha ↦ by
    subst ha; simp only [Int.cast_zero, zero_mul] at hmul; exact (mul_ne_zero hbR hlp.ne') hmul
  have habs : |(b : ℝ)| * Real.log p = |(a : ℝ)| * Real.log q := by
    simpa [abs_mul, abs_of_pos hlp, abs_of_pos hlq] using congrArg abs hmul
  have hcast : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z ↦ by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  exact not_exists_pos_nat_mul_log_eq_mul_log hp hq hpq
    ⟨b.natAbs, a.natAbs, Int.natAbs_pos.mpr hb, Int.natAbs_pos.mpr ha0, by simpa [hcast] using habs⟩

end
end Real

/-! ### Section 2: Positive periodicity and Bohr–Fourier ergodic means -/

namespace Function
public section

/-- A real function `f : ℝ → ℝ` is positively periodic if it has a strictly positive period `P`. -/
def IsPosPeriodic (f : ℝ → ℝ) : Prop := ∃ P : ℝ, 0 < P ∧ Function.Periodic f P

lemma isPosPeriodic_def (f : ℝ → ℝ) :
    IsPosPeriodic f = ∃ P : ℝ, 0 < P ∧ Function.Periodic f P := by unfold IsPosPeriodic; rfl

@[grind =] lemma isPosPeriodic_iff (f : ℝ → ℝ) :
    IsPosPeriodic f ↔ ∃ P : ℝ, 0 < P ∧ Function.Periodic f P := Iff.rfl

/-- Any strictly positive period witnesses `Function.IsPosPeriodic`. -/
lemma Periodic.isPosPeriodic {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hf : Periodic f P) :
    IsPosPeriodic f := ⟨P, hP, hf⟩

/-- Congruence for `Function.IsPosPeriodic` under pointwise equality. -/
lemma IsPosPeriodic.congr {f g : ℝ → ℝ} (hfg : ∀ x, f x = g x) :
    IsPosPeriodic f ↔ IsPosPeriodic g := by have heq := funext hfg; subst heq; rfl

@[simp] theorem isPosPeriodic_const (c : ℝ) : IsPosPeriodic (fun _ : ℝ ↦ c) :=
  ⟨1, zero_lt_one, fun _ ↦ rfl⟩

/-- Positive witness: `Real.sin` is positively periodic (with period `2 * π`). -/
theorem isPosPeriodic_sin : IsPosPeriodic Real.sin :=
  ⟨2 * Real.pi, Real.two_pi_pos, Real.sin_periodic⟩

/-- Negative witness: the identity function on `ℝ` is not positively periodic. -/
theorem not_isPosPeriodic_id : ¬ IsPosPeriodic (id : ℝ → ℝ) := by
  rintro ⟨P, hP, hper⟩; have h0 : (0 : ℝ) + P = 0 := hper 0; linarith

end
end Function

namespace Real
public section

/-- `HasBohrFourierCoeff f ω c` states that the one-sided Bohr–Fourier ergodic mean
`X⁻¹ * ∫ t in 0..X, f(t) * exp(-i ω t)` converges to `c` as `X → +∞`. -/
def HasBohrFourierCoeff (f : ℝ → ℝ) (ω : ℝ) (c : ℂ) : Prop :=
  Tendsto (fun X : ℝ ↦ (X : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..X, (f t : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))) atTop (𝓝 c)

lemma hasBohrFourierCoeff_def (f : ℝ → ℝ) (ω : ℝ) (c : ℂ) :
    HasBohrFourierCoeff f ω c ↔ Tendsto (fun X : ℝ ↦ (X : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..X, (f t : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))))
      atTop (𝓝 c) := Iff.rfl

/-- Uniqueness of the Bohr–Fourier coefficient at frequency `ω`. -/
theorem HasBohrFourierCoeff.unique {f : ℝ → ℝ} {ω : ℝ} {c₁ c₂ : ℂ}
    (h₁ : HasBohrFourierCoeff f ω c₁) (h₂ : HasBohrFourierCoeff f ω c₂) : c₁ = c₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Pointwise equal functions share the same Bohr–Fourier coefficients. -/
theorem HasBohrFourierCoeff.congr {f g : ℝ → ℝ} {ω : ℝ} {c : ℂ}
    (hfg : ∀ t, f t = g t) (hf : HasBohrFourierCoeff f ω c) : HasBohrFourierCoeff g ω c := by
  have heq := funext hfg; subst heq; exact hf

/-- Scaling `f` by `a : ℝ` scales its Bohr–Fourier coefficient by `(a : ℂ)`. -/
theorem HasBohrFourierCoeff.const_mul {f : ℝ → ℝ} {ω : ℝ} {c : ℂ} (a : ℝ)
    (hf : HasBohrFourierCoeff f ω c) : HasBohrFourierCoeff (fun t ↦ a * f t) ω ((a : ℂ) * c) := by
  refine (Tendsto.const_mul (a : ℂ) hf).congr fun X ↦ ?_
  simp_rw [Complex.ofReal_mul, mul_assoc, intervalIntegral.integral_const_mul]; ring

/-- Additivity of Bohr–Fourier coefficients for continuous real functions. -/
theorem HasBohrFourierCoeff.add {f g : ℝ → ℝ} {ω : ℝ} {c₁ c₂ : ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : HasBohrFourierCoeff f ω c₁) (hg : HasBohrFourierCoeff g ω c₂) :
    HasBohrFourierCoeff (fun t ↦ f t + g t) ω (c₁ + c₂) := by
  refine (Tendsto.add hf hg).congr fun X ↦ ?_
  simp_rw [Complex.ofReal_add, add_mul]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 X)
    ((by fun_prop : Continuous _).intervalIntegrable 0 X), mul_add]

@[simp] theorem hasBohrFourierCoeff_zero (ω : ℝ) : HasBohrFourierCoeff (fun _ ↦ (0 : ℝ)) ω 0 := by
  rw [hasBohrFourierCoeff_def]
  simp only [Complex.ofReal_zero, zero_mul, intervalIntegral.integral_zero, mul_zero]
  exact tendsto_const_nhds

/-- Positive witness: the constant function `1` has Bohr–Fourier coefficient `1` at `ω = 0`. -/
theorem hasBohrFourierCoeff_const_one : HasBohrFourierCoeff (fun _ ↦ (1 : ℝ)) 0 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  simp [Complex.ofReal_ne_zero.mpr hX.ne']

/-- Finite-sum additivity of Bohr–Fourier coefficients for continuous real functions. -/
theorem HasBohrFourierCoeff.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (ω : ℝ)
    (c : ι → ℂ) (hcont : ∀ i ∈ s, Continuous (f i))
    (hc : ∀ i ∈ s, HasBohrFourierCoeff (f i) ω (c i)) :
    HasBohrFourierCoeff (fun t ↦ ∑ i ∈ s, f i t) ω (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)
    have hcont_s : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by fun_prop
    simpa [Finset.sum_insert ha] using
      (hc a (Finset.mem_insert_self a s)).add (hcont a (Finset.mem_insert_self a s)) hcont_s
        (ih h1 fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

private lemma continuous_periodic_bounded {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f)
    (hP : 0 < P) (hfP : Function.Periodic f P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖(f t : ℂ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hf).continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / P⌋; let u : ℝ := t - (k : ℝ) * P
  rw [← (by simpa [u] using (hfP.int_mul k u).symm : f u = f t)]
  exact (hM u ⟨by linarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))],
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]⟩).trans (le_max_left M 0)

private lemma norm_exp_neg_I_mul (ω t : ℝ) :
    ‖Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp, show (-(Complex.I * (ω : ℂ) * (t : ℂ))).re = 0 by simp [mul_assoc],
    Real.exp_zero]

private lemma exp_neg_I_mul_eq_one_iff (ω P : ℝ) :
    Complex.exp (-(Complex.I * (ω : ℂ) * (P : ℂ))) = 1 ↔ ∃ k : ℤ, ω * P = 2 * Real.pi * k := by
  rw [Complex.exp_eq_one_iff]; constructor
  · rintro ⟨m, hm⟩
    have him := congrArg Complex.im hm; simp [Complex.mul_im, Complex.mul_re] at him
    exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    have hkC : (ω : ℂ) * (P : ℂ) = 2 * (Real.pi : ℂ) * (k : ℂ) := by exact_mod_cast hk
    exact ⟨-k, by push_cast; linear_combination -Complex.I * hkC⟩

private lemma periodic_integral_decomp {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f)
    (hP : 0 < P) (hfP : Function.Periodic f P) (ω : ℝ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖(f t : ℂ)‖ ≤ M) {X : ℝ} (hX : 0 < X) :
    let n : ℕ := ⌊X / P⌋₊
    let h : ℝ → ℂ := fun t ↦ (f t : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
    (n : ℝ) * P ≤ X ∧ X < ((n : ℝ) + 1) * P ∧
    ∫ t in (0 : ℝ)..X, h t =
      (∑ j ∈ Finset.range n, (Complex.exp (-(Complex.I * (ω : ℂ) * (P : ℂ)))) ^ j) *
        (∫ t in (0 : ℝ)..P, h t) + ∫ t in ((n : ℝ) * P)..X, h t ∧
    ‖∫ t in ((n : ℝ) * P)..X, h t‖ ≤ M * P := by
  intro n h; let q : ℂ := Complex.exp (-(Complex.I * (ω : ℂ) * (P : ℂ)))
  have hh : Continuous h := by fun_prop
  have hnat : ∀ m : ℕ, ∫ t in (0 : ℝ)..((m : ℝ) * P), h t =
      (∑ j ∈ Finset.range m, q ^ j) * ∫ t in (0 : ℝ)..P, h t := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hshift : ∫ t in ((m : ℝ) * P)..(((m + 1 : ℕ) : ℝ) * P), h t =
          q ^ m * ∫ t in (0 : ℝ)..P, h t := by
        rw [← zero_add ((m : ℝ) * P), ← (show P + (m : ℝ) * P = ((m + 1 : ℕ) : ℝ) * P by
          push_cast; ring), ← intervalIntegral.integral_comp_add_right]
        have hterm : ∀ t : ℝ, h (t + (m : ℝ) * P) = q ^ m * h t := fun t ↦ by
          simp only [h, hfP.nat_mul m t, show Complex.exp (-(Complex.I * (ω : ℂ) *
            ((t + (m : ℝ) * P : ℝ) : ℂ))) = q ^ m * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
            by rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring]; ring
        simp_rw [hterm, intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _), ih, hshift,
        Finset.sum_range_succ, add_mul]
  have hn_le : (n : ℝ) * P ≤ X := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg hX.le hP.le))
  have hn_lt : X < ((n : ℝ) + 1) * P := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (X / P))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨hn_le, hn_lt, by rw [← hnat n, intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)], ?_⟩
  calc ‖∫ t in ((n : ℝ) * P)..X, h t‖ ≤ M * |X - (n : ℝ) * P| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
          simpa [h, norm_mul, norm_exp_neg_I_mul] using hM t
    _ = M * (X - (n : ℝ) * P) := by rw [abs_of_nonneg (sub_nonneg.mpr hn_le)]
    _ ≤ M * P := by nlinarith

/-- For any continuous `P`-periodic `f` (`0 < P`) and `ω` with `ω * P ∉ 2π ℤ`, the Bohr–Fourier
coefficient of `f` at `ω` is `0`. -/
theorem hasBohrFourierCoeff_zero_of_periodic {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f)
    (hP : 0 < P) (hfP : Function.Periodic f P) {ω : ℝ}
    (hω : ∀ k : ℤ, ω * P ≠ 2 * Real.pi * k) : HasBohrFourierCoeff f ω 0 := by
  rw [hasBohrFourierCoeff_def, tendsto_zero_iff_norm_tendsto_zero]
  let h : ℝ → ℂ := fun t ↦ (f t : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
  let q : ℂ := Complex.exp (-(Complex.I * (ω : ℂ) * (P : ℂ)))
  let I₀ : ℂ := ∫ t in (0 : ℝ)..P, h t
  have hq : q ≠ 1 := fun hq1 ↦ by
    obtain ⟨k, hk⟩ := (exp_neg_I_mul_eq_one_iff ω P).mp hq1; exact hω k hk
  obtain ⟨M, -, hM⟩ := continuous_periodic_bounded hf hP hfP
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id (a := 2 / ‖q - 1‖ * ‖I₀‖ + M * P))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  obtain ⟨-, -, hsplit, htail⟩ := periodic_integral_decomp hf hP hfP ω hM hX
  have hgeom : ‖(∑ j ∈ Finset.range ⌊X / P⌋₊, q ^ j) * I₀‖ ≤ 2 / ‖q - 1‖ * ‖I₀‖ := by
    rw [geom_sum_eq hq, norm_mul, norm_div]; gcongr
    calc ‖q ^ ⌊X / P⌋₊ - 1‖ ≤ ‖q ^ ⌊X / P⌋₊‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_exp_neg_I_mul, one_pow, norm_one]; norm_num
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX.le, inv_mul_eq_div, hsplit]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hgeom htail)) hX.le

/-- For any continuous `P`-periodic `f` (`0 < P`) and `ω` with `ω * P ∈ 2π ℤ`, the Bohr–Fourier
coefficient of `f` at `ω` equals its single-period Fourier average. -/
theorem hasBohrFourierCoeff_of_periodic_of_eq_two_pi_mul_int {f : ℝ → ℝ} {P : ℝ}
    (hf : Continuous f) (hP : 0 < P) (hfP : Function.Periodic f P) {ω : ℝ}
    (hω : ∃ k : ℤ, ω * P = 2 * Real.pi * k) :
    HasBohrFourierCoeff f ω ((P : ℂ)⁻¹ * ∫ t in (0 : ℝ)..P,
      (f t : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))) := by
  rw [hasBohrFourierCoeff_def, tendsto_iff_norm_sub_tendsto_zero]
  let h : ℝ → ℂ := fun t ↦ (f t : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))
  let I₀ : ℂ := ∫ t in (0 : ℝ)..P, h t
  have hq := (exp_neg_I_mul_eq_one_iff ω P).mpr hω
  obtain ⟨M, -, hM⟩ := continuous_periodic_bounded hf hP hfP
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id (a := ‖I₀‖ + M * P))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  obtain ⟨hn_le, hn_lt, hsplit, htail⟩ := periodic_integral_decomp hf hP hfP ω hM hX
  let n : ℕ := ⌊X / P⌋₊
  have hrew : (X : ℂ)⁻¹ * (∫ t in (0 : ℝ)..X, h t) - (P : ℂ)⁻¹ * I₀ =
      (X : ℂ)⁻¹ * (((((n : ℝ) * P - X) / P : ℝ) : ℂ) * I₀ + ∫ t in ((n : ℝ) * P)..X, h t) := by
    rw [show ∫ t in (0 : ℝ)..X, h t = (n : ℂ) * I₀ + ∫ t in ((n : ℝ) * P)..X, h t by
      simpa [hq, n, I₀] using hsplit]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hX.ne', Complex.ofReal_ne_zero.mpr hP.ne']
    ring
  have hcoeff : ‖((((n : ℝ) * P - X) / P : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hP, div_le_one hP, abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX.le, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hX.le
  calc _ ≤ ‖((((n : ℝ) * P - X) / P : ℝ) : ℂ)‖ * ‖I₀‖ + ‖∫ t in ((n : ℝ) * P)..X, h t‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 1 * ‖I₀‖ + M * P := add_le_add (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) htail
    _ = ‖I₀‖ + M * P := by rw [one_mul]

/-- If a continuous `P`-periodic `f` (`0 < P`) has a nonzero Bohr–Fourier coefficient at `ω`,
then `ω * P ∈ 2π ℤ`. -/
theorem exists_mul_eq_two_pi_mul_int_of_periodic_of_hasBohrFourierCoeff
    {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f) (hP : 0 < P) (hfP : Function.Periodic f P)
    {ω : ℝ} {c : ℂ} (hc : HasBohrFourierCoeff f ω c) (hc0 : c ≠ 0) :
    ∃ k : ℤ, ω * P = 2 * Real.pi * k := by
  by_contra h; push Not at h
  exact hc0 (hc.unique (hasBohrFourierCoeff_zero_of_periodic hf hP hfP h))

/-- **Quasiperiodic non-periodicity theorem**: a continuous real function with nonzero
Bohr–Fourier coefficients at incommensurable frequencies (`Irrational (ω₁ / ω₂)`) cannot be
positively periodic. -/
theorem not_isPosPeriodic_of_incommensurable_bohrCoeffs {f : ℝ → ℝ} (hf : Continuous f)
    {ω₁ ω₂ : ℝ} (hirr : Irrational (ω₁ / ω₂))
    {c₁ c₂ : ℂ} (hc₁ : HasBohrFourierCoeff f ω₁ c₁) (hc₂ : HasBohrFourierCoeff f ω₂ c₂)
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) : ¬ Function.IsPosPeriodic f := by
  rintro ⟨P, hP, hfP⟩
  obtain ⟨k₁, hk₁⟩ :=
    exists_mul_eq_two_pi_mul_int_of_periodic_of_hasBohrFourierCoeff hf hP hfP hc₁ hc₁0
  obtain ⟨k₂, hk₂⟩ :=
    exists_mul_eq_two_pi_mul_int_of_periodic_of_hasBohrFourierCoeff hf hP hfP hc₂ hc₂0
  have hω₂ : ω₂ ≠ 0 := fun h0 ↦ by
    subst h0; simp only [div_zero] at hirr; exact not_irrational_zero hirr
  have hk₂0 : k₂ ≠ 0 := fun h0 ↦ by
    subst h0; simp only [Int.cast_zero, mul_zero] at hk₂; exact (mul_ne_zero hω₂ hP.ne') hk₂
  exact hirr.ne_rational k₁ k₂ <| by
    calc ω₁ / ω₂ = (ω₁ * P) / (ω₂ * P) := by rw [mul_div_mul_right _ _ hP.ne']
      _ = (2 * Real.pi * (k₁ : ℝ)) / (2 * Real.pi * (k₂ : ℝ)) := by rw [hk₁, hk₂]
      _ = (k₁ : ℝ) / (k₂ : ℝ) := by rw [mul_div_mul_left _ _ Real.two_pi_pos.ne']

/-! ### Section 3: Canonical log-circle oscillations and multi-prime sums -/

/-- The canonical log-circle oscillation `g_{r, ω}(t) = Im(log(1 + r * exp(i * ω * t)))`. -/
noncomputable def logCircleOsc (r ω t : ℝ) : ℝ :=
  (Complex.log (1 + (r : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))).im

lemma logCircleOsc_def (r ω t : ℝ) : logCircleOsc r ω t =
    (Complex.log (1 + (r : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))).im := by
  unfold logCircleOsc; rfl

@[simp]
lemma logCircleOsc_zero_left (ω t : ℝ) : logCircleOsc 0 ω t = 0 := by simp [logCircleOsc_def]

private lemma one_add_mul_cos_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 0 < 1 + r * Real.cos θ := by
  have h2 : |r * Real.cos θ| ≤ |r| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)
  linarith [neg_le_abs (r * Real.cos θ)]

/-- Exact trigonometric identity for `logCircleOsc`: for `|r| < 1`,
`logCircleOsc r ω t = arctan (r * sin (ω * t) / (1 + r * cos (ω * t)))`. -/
theorem logCircleOsc_eq_arctan {r : ℝ} (hr : |r| < 1) (ω t : ℝ) :
    logCircleOsc r ω t = Real.arctan (r * Real.sin (ω * t) / (1 + r * Real.cos (ω * t))) := by
  rw [logCircleOsc_def, Complex.log_im]
  let w : ℂ := 1 + (r : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hexp : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hw_re : w.re = 1 + r * Real.cos (ω * t) := by
    simp only [w, hexp, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hw_im : w.im = r * Real.sin (ω * t) := by
    simp only [w, hexp, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.exp_ofReal_mul_I_im]
  have hw_re_pos : 0 < w.re := hw_re ▸ one_add_mul_cos_pos hr (ω * t)
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re_pos
  have hcos_pos : 0 < Real.cos w.arg := by
    rw [Complex.cos_arg hw_ne]; exact div_pos hw_re_pos (norm_pos_iff.mpr hw_ne)
  have harg_lt : w.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((Complex.arg_le_pi w).trans (by linarith [Real.pi_pos]))]
  have hneg_lt : -(Real.pi / 2) < w.arg := by
    by_contra hle; push Not at hle
    have hcos_le := Real.cos_nonpos_of_pi_div_two_le_of_le (show Real.pi / 2 ≤ -w.arg by linarith)
      (by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos])
    rw [Real.cos_neg] at hcos_le; linarith
  rw [← hw_im, ← hw_re, ← Complex.tan_arg w, Real.arctan_tan hneg_lt harg_lt]

/-- Half-angle tangent identity on `(-π, π)`: for `0 < r < 1` and `θ ∈ (-π, π)`,
`logCircleOsc r 1 θ = θ / 2 - arctan (((1 - r) / (1 + r)) * tan (θ / 2))`. -/
theorem logCircleOsc_eq_half_sub_arctan_tan {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    logCircleOsc r 1 θ = θ / 2 - Real.arctan (((1 - r) / (1 + r)) * Real.tan (θ / 2)) := by
  have hrabs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [logCircleOsc_eq_arctan hrabs 1 θ, one_mul]
  let u : ℝ := θ / 2; let lam : ℝ := (1 - r) / (1 + r); let α : ℝ := Real.arctan (lam * Real.tan u)
  have hu1 : -(Real.pi / 2) < u := show -(Real.pi / 2) < θ / 2 by linarith
  have hu2 : u < Real.pi / 2 := show θ / 2 < Real.pi / 2 by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hcos_u : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨hu1, hu2⟩
  have hcos_α : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htan_α : Real.tan α = lam * Real.tan u := Real.tan_arctan _
  have hdiff : -(Real.pi / 2) < u - α ∧ u - α < Real.pi / 2 := by
    by_cases hu0 : 0 ≤ u
    · have ht0 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hu0 hu2.le
      have hα0 : 0 ≤ α := Real.arctan_nonneg.mpr (mul_nonneg hlam0.le ht0)
      have hαu : α ≤ u :=
        Real.arctan_tan hu1 hu2 ▸ Real.arctan_mono (mul_le_of_le_one_left ht0 hlam1.le)
      exact ⟨by linarith, by linarith⟩
    · push Not at hu0
      have ht0 : Real.tan u ≤ 0 := by
        have h := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (show 0 ≤ -u by linarith)
          (show -u ≤ Real.pi / 2 by linarith); rw [Real.tan_neg] at h; linarith
      have hα0 : α ≤ 0 := by
        simpa [α] using Real.arctan_mono (mul_nonpos_of_nonneg_of_nonpos hlam0.le ht0)
      have huα : u ≤ α := Real.arctan_tan hu1 hu2 ▸ Real.arctan_mono (by nlinarith)
      exact ⟨by linarith, by linarith⟩
  have htan_diff : Real.tan (u - α) = r * Real.sin θ / (1 + r * Real.cos θ) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, show θ = 2 * u by ring,
      Real.sin_two_mul, Real.cos_two_mul']
    have hsin_α : Real.sin α = Real.tan α * Real.cos α := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_α.ne']
    have hsin_u : Real.sin u = Real.tan u * Real.cos u := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_u.ne']
    have hdenom1 : 1 + r * (Real.cos u ^ 2 - Real.sin u ^ 2) ≠ 0 := by
      have := one_add_mul_cos_pos hrabs (2 * u); rw [Real.cos_two_mul'] at this; linarith
    have hdenom2 : Real.cos u * Real.cos α + Real.sin u * Real.sin α ≠ 0 := by
      have hpos : 0 < Real.cos u * Real.cos α * (1 + lam * Real.tan u ^ 2) := by positivity
      linarith [show Real.cos u * Real.cos α + Real.sin u * Real.sin α =
        Real.cos u * Real.cos α * (1 + lam * Real.tan u ^ 2) by rw [hsin_α, htan_α, hsin_u]; ring]
    rw [div_eq_div_iff hdenom2 hdenom1, hsin_α, htan_α, Real.tan_eq_sin_div_cos u]
    dsimp only [lam]; field_simp [hcos_u.ne', (show 1 + r ≠ 0 by linarith)]
    linear_combination -(2 * r * Real.sin u) * Real.cos_sq_add_sin_sq u
  rw [← htan_diff, Real.arctan_tan hdiff.1 hdiff.2]

/-- For `|r| < 1`, `logCircleOsc r ω` is continuous on `ℝ`. -/
theorem continuous_logCircleOsc {r : ℝ} (hr : |r| < 1) (ω : ℝ) : Continuous (logCircleOsc r ω) := by
  rw [show logCircleOsc r ω =
      fun t ↦ Real.arctan (r * Real.sin (ω * t) / (1 + r * Real.cos (ω * t))) from
    funext (logCircleOsc_eq_arctan hr ω)]
  exact Real.continuous_arctan.comp
    (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ (one_add_mul_cos_pos hr (ω * t)).ne')

/-- For `ω ≠ 0`, `logCircleOsc r ω` is periodic with period `2 * π / ω`. -/
theorem periodic_logCircleOsc (r : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (logCircleOsc r ω) (2 * Real.pi / ω) := fun t ↦ by
  simp only [logCircleOsc_def]; congr 3
  rw [show Complex.I * (ω : ℂ) * ((t + 2 * Real.pi / ω : ℝ) : ℂ) =
      Complex.I * (ω : ℂ) * (t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hω],
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma integral_exp_int_mul_I_two_pi (m : ℤ) (hm : m ≠ 0) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Complex.exp (((m : ℂ) * Complex.I) * (u : ℂ)) = 0 := by
  rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 from
      Complex.exp_eq_one_iff.mpr ⟨m, by push_cast; ring⟩, sub_self, zero_div]

private lemma integral_log_one_add_exp_mul {r : ℝ} (hr : |r| < 1) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    ∫ u in (0 : ℝ)..(2 * Real.pi),
      Complex.log (1 + (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (u : ℂ))) *
        Complex.exp (-(Complex.I * (u : ℂ))) =
    if k = 1 then 2 * (Real.pi : ℂ) * (r : ℂ) else 0 := by
  let F : ℕ → ℝ → ℂ := fun n u ↦ (-1 : ℂ) ^ (n + 1) * (r : ℂ) ^ n / (n : ℂ) *
    Complex.exp (((k * (n : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (u : ℂ))
  have hnorm_e : ∀ (m : ℤ) (u : ℝ), ‖Complex.exp ((m : ℂ) * Complex.I * (u : ℂ))‖ = 1 :=
    fun m u ↦ by rw [show (m : ℂ) * Complex.I * (u : ℂ) = (((m : ℝ) * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hhasSum : HasSum (fun n ↦ ∫ u in (0 : ℝ)..(2 * Real.pi), F n u)
      (∫ u in (0 : ℝ)..(2 * Real.pi),
        Complex.log (1 + (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (u : ℂ))) *
          Complex.exp (-(Complex.I * (u : ℂ)))) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun n (_ : ℝ) ↦ |r| ^ n)
      (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable)
      (fun n ↦ Eventually.of_forall fun u _ ↦ by
        by_cases hn : n = 0
        · subst hn; simp [F]
        · simp only [F, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, hnorm_e, mul_one]
          exact div_le_self (pow_nonneg (abs_nonneg r) n)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
      (Eventually.of_forall fun _ _ ↦ summable_geometric_of_lt_one (abs_nonneg r) hr)
      intervalIntegrable_const (Eventually.of_forall fun u _ ↦ by
        have hz : ‖(r : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (u : ℂ))‖ < 1 := by
          simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e k u] using hr
        refine ((Complex.hasSum_taylorSeries_log hz).mul_right
          (Complex.exp (-(Complex.I * (u : ℂ))))).congr_fun fun n ↦ ?_
        rw [mul_pow, ← Complex.exp_natCast_mul]; simp only [F]
        have hexp : Complex.exp ((n : ℂ) * ((k : ℂ) * Complex.I * (u : ℂ))) *
            Complex.exp (-(Complex.I * (u : ℂ))) =
            Complex.exp (((k * (n : ℤ) - 1 : ℤ) : ℂ) * Complex.I * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring)
  rcases hk with rfl | rfl
  · have hterm : ∀ n : ℕ, ∫ u in (0 : ℝ)..(2 * Real.pi), F n u =
        if n = 1 then 2 * (Real.pi : ℂ) * (r : ℂ) else 0 := fun n ↦ by
      by_cases hn : n = 1
      · subst hn; simp [F, intervalIntegral.integral_const, Complex.real_smul]
      · simp only [F, hn, ↓reduceIte, intervalIntegral.integral_const_mul, one_mul]
        rw [integral_exp_int_mul_I_two_pi ((n : ℤ) - 1) (by omega), mul_zero]
    simpa using hhasSum.unique (by simp_rw [hterm]; exact hasSum_ite_eq 1 _)
  · have hterm : ∀ n : ℕ, ∫ u in (0 : ℝ)..(2 * Real.pi), F n u = 0 := fun n ↦ by
      simp only [F, intervalIntegral.integral_const_mul]
      rw [integral_exp_int_mul_I_two_pi (-1 * (n : ℤ) - 1) (by omega), mul_zero]
    simpa using hhasSum.unique (by simp_rw [hterm]; exact hasSum_zero)

private lemma integral_logCircleOsc_unit_fourier {r : ℝ} (hr : |r| < 1) :
    ∫ u in (0 : ℝ)..(2 * Real.pi),
      (logCircleOsc r 1 u : ℂ) * Complex.exp (-(Complex.I * (u : ℂ))) =
    (Real.pi : ℂ) * (r : ℂ) / Complex.I := by
  have hre_pos : ∀ (k : ℤ) (u : ℝ),
      0 < (1 + (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (u : ℂ))).re := fun k u ↦ by
    rw [show (k : ℂ) * Complex.I * (u : ℂ) = (((k : ℝ) * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    exact one_add_mul_cos_pos hr _
  have hconj : ∀ u : ℝ,
      (starRingEnd ℂ) (Complex.log (1 + (r : ℂ) * Complex.exp (Complex.I * (u : ℂ)))) =
      Complex.log (1 + (r : ℂ) * Complex.exp ((-1 : ℤ) * Complex.I * (u : ℂ))) := fun u ↦ by
    have harg : (1 + (r : ℂ) * Complex.exp (Complex.I * (u : ℂ))).arg ≠ Real.pi := by
      intro hpi; obtain ⟨hlt, -⟩ := Complex.arg_eq_pi_iff.mp hpi
      have hpos : 0 < (1 + (r : ℂ) * Complex.exp (Complex.I * (u : ℂ))).re := by
        simpa using hre_pos 1 u
      linarith
    rw [← Complex.log_conj _ harg, map_add, map_one, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      show -Complex.I * (u : ℂ) = ((-1 : ℤ) : ℂ) * Complex.I * (u : ℂ) by push_cast; ring]
  have hrew : ∀ u : ℝ, (logCircleOsc r 1 u : ℂ) * Complex.exp (-(Complex.I * (u : ℂ))) =
      (2 * Complex.I)⁻¹ *
        (Complex.log (1 + (r : ℂ) * Complex.exp ((1 : ℤ) * Complex.I * (u : ℂ))) *
          Complex.exp (-(Complex.I * (u : ℂ))) -
         Complex.log (1 + (r : ℂ) * Complex.exp ((-1 : ℤ) * Complex.I * (u : ℂ))) *
          Complex.exp (-(Complex.I * (u : ℂ)))) := fun u ↦ by
    simp only [Int.cast_one, one_mul]; rw [← hconj u, ← sub_mul, Complex.sub_conj]
    simp only [logCircleOsc_def, Complex.ofReal_one]; push_cast
    field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]
  have hcont : ∀ k : ℤ, Continuous fun u : ℝ ↦
      Complex.log (1 + (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (u : ℂ))) *
        Complex.exp (-(Complex.I * (u : ℂ))) := fun k ↦
    Continuous.mul (Continuous.clog (by fun_prop) fun u ↦ Or.inl (hre_pos k u)) (by fun_prop)
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((hcont 1).intervalIntegrable _ _) ((hcont (-1)).intervalIntegrable _ _),
    integral_log_one_add_exp_mul hr 1 (Or.inl rfl),
    integral_log_one_add_exp_mul hr (-1) (Or.inr rfl)]
  simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, sub_zero]; field_simp [Complex.I_ne_zero]

/-- Exact fundamental Bohr–Fourier coefficient of `logCircleOsc r ω`: for `|r| < 1` and `ω > 0`,
`logCircleOsc r ω` has Bohr–Fourier coefficient `r / (2 * I)` at frequency `ω`. -/
theorem hasBohrFourierCoeff_logCircleOsc_self {r : ℝ} (hr : |r| < 1) {ω : ℝ} (hω : 0 < ω) :
    HasBohrFourierCoeff (logCircleOsc r ω) ω ((r : ℂ) / (2 * Complex.I)) := by
  have hbohr := hasBohrFourierCoeff_of_periodic_of_eq_two_pi_mul_int (ω := ω)
    (continuous_logCircleOsc hr ω) (div_pos Real.two_pi_pos hω)
    (periodic_logCircleOsc r hω.ne') ⟨1, by push_cast; field_simp [hω.ne']⟩
  suffices hval : ((2 * Real.pi / ω : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
      (logCircleOsc r ω t : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) =
      (r : ℂ) / (2 * Complex.I) by rwa [hval] at hbohr
  simp_rw [show ∀ t : ℝ, (logCircleOsc r ω t : ℂ) *
      Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) =
      (logCircleOsc r 1 (ω * t) : ℂ) * Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))) from
    fun t ↦ by
      simp only [logCircleOsc_def, Complex.ofReal_one, one_mul, Complex.ofReal_mul, mul_assoc]]
  rw [intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ ↦ (logCircleOsc r 1 u : ℂ) * Complex.exp (-(Complex.I * (u : ℂ)))) hω.ne',
    mul_zero, mul_div_cancel₀ _ hω.ne', integral_logCircleOsc_unit_fourier hr, Complex.real_smul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr hω.ne', Complex.I_ne_zero]

/-- Off-resonance vanishing: for `|r| < 1`, `ω > 0`, and `μ ∉ ω • ℤ`, the Bohr–Fourier coefficient
of `logCircleOsc r ω` at `μ` is `0`. -/
theorem hasBohrFourierCoeff_logCircleOsc_zero_of_forall_ne {r : ℝ} (hr : |r| < 1)
    {ω : ℝ} (hω : 0 < ω) {μ : ℝ} (hμ : ∀ k : ℤ, μ ≠ k * ω) :
    HasBohrFourierCoeff (logCircleOsc r ω) μ 0 := by
  refine hasBohrFourierCoeff_zero_of_periodic (continuous_logCircleOsc hr ω)
    (div_pos Real.two_pi_pos hω) (periodic_logCircleOsc r hω.ne') fun k hk ↦ hμ k ?_
  have h2 := congrArg (· * ω) hk; field_simp [hω.ne'] at h2; linarith

/-- Incommensurable frequency vanishing: if `|r| < 1`, `ω > 0`, and `Irrational (μ / ω)`, then
the Bohr–Fourier coefficient of `logCircleOsc r ω` at `μ` is `0`. -/
theorem hasBohrFourierCoeff_logCircleOsc_zero_of_irrational {r : ℝ} (hr : |r| < 1)
    {ω : ℝ} (hω : 0 < ω) {μ : ℝ} (hirr : Irrational (μ / ω)) :
    HasBohrFourierCoeff (logCircleOsc r ω) μ 0 :=
  hasBohrFourierCoeff_logCircleOsc_zero_of_forall_ne hr hω fun k hk ↦
    hirr.ne_int k (by rw [hk, mul_div_cancel_right₀ _ hω.ne'])

/-- For a single prime `N = p`, the prime-factor log-circle sum is `(2 * π / log p)`-periodic. -/
theorem periodic_primeFactorLogCircleSum_of_prime {p : ℕ} (hp : p.Prime) (c : ℕ → ℝ) :
    Function.Periodic (fun T : ℝ ↦ ∑ q ∈ p.primeFactors,
      c q * (Complex.log (1 + (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.log q : ℂ) * (T : ℂ)))).im)
      (2 * Real.pi / Real.log p) := fun T ↦ by
  simp only [hp.primeFactors, Finset.sum_singleton]
  exact congrArg (c p * ·) (periodic_logCircleOsc _
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne' T)

/-- For a single prime `N = p`, the prime-factor log-circle sum is positively periodic. -/
theorem isPosPeriodic_primeFactorLogCircleSum_of_prime {p : ℕ} (hp : p.Prime) (c : ℕ → ℝ) :
    Function.IsPosPeriodic (fun T : ℝ ↦ ∑ q ∈ p.primeFactors,
      c q * (Complex.log (1 + (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.log q : ℂ) * (T : ℂ)))).im) :=
  ⟨2 * Real.pi / Real.log p, div_pos Real.two_pi_pos (Real.log_pos (by exact_mod_cast hp.one_lt)),
    periodic_primeFactorLogCircleSum_of_prime hp c⟩

private lemma prime_rpow_neg_half_bounds {p : ℕ} (hp : p.Prime) :
    0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)⟩

/-- **Multi-prime oscillatory non-periodicity theorem**: if `N` has at least two distinct prime
factors and `∀ p ∈ N.primeFactors, c p ≠ 0`, then the prime-factor log-circle oscillatory sum is
not positively periodic. -/
theorem not_isPosPeriodic_primeFactorLogCircleSum {N : ℕ} (hN : 2 ≤ N.primeFactors.card)
    {c : ℕ → ℝ} (hc : ∀ p ∈ N.primeFactors, c p ≠ 0) :
    ¬ Function.IsPosPeriodic (fun T : ℝ ↦ ∑ p ∈ N.primeFactors,
      c p * (Complex.log (1 + (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.log p : ℂ) * (T : ℂ)))).im) := by
  classical
  let f : ℕ → ℝ → ℝ := fun p T ↦ c p * logCircleOsc ((p : ℝ) ^ (-(1 / 2 : ℝ))) (Real.log p) T
  have hterm_cont : ∀ p ∈ N.primeFactors, Continuous (f p) := fun p hp ↦ by
    obtain ⟨hr0, hr1⟩ := prime_rpow_neg_half_bounds (Nat.prime_of_mem_primeFactors hp)
    exact continuous_const.mul (continuous_logCircleOsc (abs_lt.mpr ⟨by linarith, hr1⟩) _)
  have hf_cont : Continuous (fun T : ℝ ↦ ∑ p ∈ N.primeFactors, f p T) := by fun_prop
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < N.primeFactors.card)
  have hbohr_at : ∀ q ∈ N.primeFactors,
      HasBohrFourierCoeff (fun T : ℝ ↦ ∑ p ∈ N.primeFactors, f p T) (Real.log q)
        ((c q : ℂ) * ((((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (2 * Complex.I))) := fun q hq ↦ by
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    simpa [Finset.sum_ite_eq', hq] using HasBohrFourierCoeff.finset_sum N.primeFactors f
      (Real.log q) (fun p ↦ if p = q then
        (c q : ℂ) * ((((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (2 * Complex.I)) else 0)
      hterm_cont fun p hp ↦ by
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        obtain ⟨hr0, hr1⟩ := prime_rpow_neg_half_bounds hp_prime
        have hrabs : |(p : ℝ) ^ (-(1 / 2 : ℝ))| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
        have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
        by_cases hpq : p = q
        · subst hpq; simpa [f] using (hasBohrFourierCoeff_logCircleOsc_self hrabs hlp).const_mul _
        · simpa [f, hpq] using (hasBohrFourierCoeff_logCircleOsc_zero_of_irrational hrabs hlp
            (irrational_log_div_log_of_prime hq_prime hp_prime (Ne.symm hpq))).const_mul (c p)
  have hcoeff_ne : ∀ q ∈ N.primeFactors,
      (c q : ℂ) * ((((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (2 * Complex.I)) ≠ 0 := fun q hq ↦ by
    obtain ⟨hr0, -⟩ := prime_rpow_neg_half_bounds (Nat.prime_of_mem_primeFactors hq)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hc q hq))
      (div_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  exact not_isPosPeriodic_of_incommensurable_bohrCoeffs hf_cont
    (irrational_log_div_log_of_prime (Nat.prime_of_mem_primeFactors hp₁)
      (Nat.prime_of_mem_primeFactors hp₂) hp₁₂)
    (hbohr_at p₁ hp₁) (hbohr_at p₂ hp₂) (hcoeff_ne p₁ hp₁) (hcoeff_ne p₂ hp₂)

/-! ### Section 4: Deterministic exponential survival and memoryless functional equation -/

private lemma additive_on_nonneg_rat {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hadd : ∀ x ≥ 0, ∀ y ≥ 0, g (x + y) = g x + g y) :
    ∀ m n : ℕ, 0 < n → g ((m : ℝ) / (n : ℝ)) = ((m : ℝ) / (n : ℝ)) * g 1 := by
  have hnat : ∀ (k : ℕ) {x : ℝ}, 0 ≤ x → g ((k : ℝ) * x) = (k : ℝ) * g x := fun k x hx ↦ by
    induction k with
    | zero => simpa using hg0
    | succ k ih =>
      calc g (((k + 1 : ℕ) : ℝ) * x) = g ((k : ℝ) * x + x) := by push_cast; ring_nf
        _ = g ((k : ℝ) * x) + g x := hadd _ (mul_nonneg (Nat.cast_nonneg k) hx) _ hx
        _ = ((k + 1 : ℕ) : ℝ) * g x := by rw [ih]; push_cast; ring
  intro m n hn; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (n : ℝ) * g ((m : ℝ) / (n : ℝ)) = (m : ℝ) * g 1 := by
    rw [← hnat n (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)), mul_div_cancel₀ _ hn0]
    simpa using hnat m zero_le_one
  field_simp [hn0]; linarith

private lemma tendsto_floor_mul_div (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ ↦ ((⌊((k + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hk, sub_mul]
    have hinv : ((k : ℝ) + 1)⁻¹ * ((k + 1 : ℕ) : ℝ) = 1 := by
      push_cast; exact inv_mul_cancel₀ (by positivity)
    linarith [Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * t)]
  · have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hk]; linarith [Nat.floor_le (mul_nonneg hk.le ht)]

/-- **Deterministic exponential survival characterization**: if `S : ℝ → ℝ` is continuous on
`[0, ∞)`, satisfies `S 0 = 1`, `0 < S t` for `t ≥ 0`, and obeys `S (x + y) = S x * S y` for
`x, y ≥ 0`, then `S t = exp (-c * t)` on `[0, ∞)` for some `c : ℝ`. -/
theorem eq_exp_neg_mul_of_memoryless {S : ℝ → ℝ} (hcont : ContinuousOn S (Set.Ici 0))
    (h0 : S 0 = 1) (hpos : ∀ t ≥ 0, 0 < S t)
    (hmem : ∀ x ≥ 0, ∀ y ≥ 0, S (x + y) = S x * S y) :
    ∃ c : ℝ, ∀ t ≥ 0, S t = Real.exp (-c * t) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (S t)
  have hrat := additive_on_nonneg_rat (g := g) (by simp [g, h0]) fun x hx y hy ↦ by
    simp only [g, hmem x hx y hy, Real.log_mul (hpos x hx).ne' (hpos y hy).ne']
  have hg_cont := Real.continuousOn_log.comp hcont fun t ht ↦ (hpos t ht).ne'
  refine ⟨-g 1, fun t ht ↦ ?_⟩
  have hq := tendsto_floor_mul_div t ht
  have hgt : Real.log (S t) = t * g 1 := tendsto_nhds_unique
    ((hg_cont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq
      (Eventually.of_forall fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    ((hq.mul_const (g 1)).congr fun k ↦ (hrat _ (k + 1) (Nat.succ_pos k)).symm)
  rw [← Real.exp_log (hpos t ht), hgt, neg_neg, mul_comm]

/-- **Unit-mean normalization of memoryless survival**: if a continuous positive memoryless
function `S` on `[0, ∞)` with `S 0 = 1` has `∫ t in Ioi 0, S t = 1`, then `S t = exp (-t)` on
`[0, ∞)`. -/
theorem eq_exp_neg_of_memoryless_of_integral_eq_one {S : ℝ → ℝ}
    (hcont : ContinuousOn S (Set.Ici 0)) (h0 : S 0 = 1) (hpos : ∀ t ≥ 0, 0 < S t)
    (hmem : ∀ x ≥ 0, ∀ y ≥ 0, S (x + y) = S x * S y)
    (hint : ∫ t in Set.Ioi (0 : ℝ), S t = 1) : ∀ t ≥ 0, S t = Real.exp (-t) := by
  obtain ⟨c, hc⟩ := eq_exp_neg_mul_of_memoryless hcont h0 hpos hmem
  have hint_exp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hc t (le_of_lt ht)).symm).trans hint
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hnot_int : ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) volume := by
      intro hint_on
      have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) volume :=
        hint_on.mono' aestronglyMeasurable_const <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simpa using Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hle) (le_of_lt ht))
      rw [integrableOn_const_iff] at hconst; simp at hconst
    rw [MeasureTheory.integral_undef hnot_int] at hint_exp; norm_num at hint_exp
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
    rw [integral_exp_mul_Ioi (a := -c) (neg_lt_zero.mpr hc_pos) 0]; simp [div_eq_mul_inv]
  intro t ht; simpa [inv_eq_one.mp (hval.symm.trans hint_exp)] using hc t ht

/-- Positive witness: `t ↦ exp (-t)` satisfies all hypotheses of the unit-mean memoryless law. -/
theorem exp_neg_satisfies_memoryless_unit_mean :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici 0) ∧
    Real.exp (-(0 : ℝ)) = 1 ∧ (∀ t ≥ 0, 0 < Real.exp (-t)) ∧
    (∀ x ≥ 0, ∀ y ≥ 0, Real.exp (-(x + y)) = Real.exp (-x) * Real.exp (-y)) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 :=
  ⟨by fun_prop, by simp, fun t _ ↦ Real.exp_pos (-t),
    fun x _ y _ ↦ by rw [neg_add, Real.exp_add], integral_exp_neg_Ioi_zero⟩

/-- Negative witness: `t ↦ exp (-π * t ^ 2 / 4)` fails memorylessness on `[0, ∞)`. -/
theorem not_memoryless_wigner_surmise :
    ¬ ∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ),
      Real.exp (-Real.pi * (x + y) ^ 2 / 4) =
        Real.exp (-Real.pi * x ^ 2 / 4) * Real.exp (-Real.pi * y ^ 2 / 4) := by
  intro h; have h11 := h 1 zero_le_one 1 zero_le_one
  rw [← Real.exp_add] at h11; linarith [Real.exp_injective h11, Real.pi_pos]

end
end Real
