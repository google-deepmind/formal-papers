module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import Mathlib.Analysis.Analytic.Binomial

/-!
# Humbert and Lauricella Multivariate Confluent Hypergeometric Functions

This module develops the real-variable and algebraic theory of Humbert's bivariate confluent
hypergeometric functions $\Psi_2$ and $\Phi_3$ and Lauricella's multivariate confluent
hypergeometric functions $\Phi_2^{(n)}$ and $\Phi_3^{(n+1)}$:

1. **Humbert's confluent hypergeometric series $\Psi_2$ and $\Phi_3$**: rising-Pochhammer
   coefficients `Hypergeometric.humbertPsi2Coeff` and `Hypergeometric.humbertPhi3Coeff` over any
   field `K`, real bivariate series `Hypergeometric.humbertPsi2` and `Hypergeometric.humbertPhi3`,
   identifications with specialized Kampé de Fériet coefficients, and origin and coordinate-axis
   reductions to Kummer's confluent hypergeometric function `Real.kummerM` and `Real.exp`.
2. **Humbert–Kummer transformation and modified-Bessel reduction**: series expansion of
   `humbertPsi2 a d a z w` in terms of shifted Kummer functions `Real.kummerM (a + n) d z`, the
   exponential transformation
   `humbertPsi2 a d a z w = exp (z + w) * humbertPhi3 (d - a) d (-z) (z * w)`,
   and the finite modified-Bessel reduction of `humbertPhi3 (1 - k) 1 (-u) v` for positive integers
   `k` and `v > 0`.
3. **Lauricella's multivariate confluent hypergeometric series $\Phi_2^{(n)}$ and
   $\Phi_3^{(n+1)}$**: multivariate coefficients `Hypergeometric.lauricellaPhi2Coeff` and
   `Hypergeometric.lauricellaPhi3Coeff`, real series `Hypergeometric.lauricellaPhi2` and
   `Hypergeometric.lauricellaPhi3`, origin evaluations, bivariate specialization to `humbertPhi3`,
   coefficient confluence limit from $\Phi_2^{(n+1)}$ to $\Phi_3^{(n+1)}$, exponentially weighted
   antiderivative of `humbertPhi3` in terms of `lauricellaPhi3`, and termwise and summed Laplace
   transforms on $(0, \infty)$.

## Main declarations

* `Hypergeometric.humbertPsi2Coeff`, `Hypergeometric.humbertPsi2`,
  `Hypergeometric.humbertPhi3Coeff`, `Hypergeometric.humbertPhi3`.
* `Hypergeometric.humbertPsi2Coeff_eq_kampeDeFerietCoeff`,
  `Hypergeometric.humbertPhi3Coeff_eq_kampeDeFerietCoeff`,
  `Hypergeometric.humbertPsi2_zero_zero`, `Hypergeometric.humbertPhi3_zero_zero`,
  `Hypergeometric.humbertPsi2_zero_right`, `Hypergeometric.humbertPsi2_zero_left`,
  `Hypergeometric.humbertPhi3_zero_right`, `Hypergeometric.humbertPhi3_zero_left`,
  `Hypergeometric.humbertPsi2_zero_left_self`.
* `Hypergeometric.humbertPsi2_self_right_eq_tsum_kummerM`,
  `Hypergeometric.humbertPsi2_eq_exp_mul_humbertPhi3`,
  `Hypergeometric.humbertPhi3_eq_exp_mul_humbertPsi2`,
  `Hypergeometric.humbertPhi3_one_sub_natCast_eq_sum_besselI`.
* `Hypergeometric.lauricellaPhi2Coeff`, `Hypergeometric.lauricellaPhi2`,
  `Hypergeometric.lauricellaPhi3Coeff`, `Hypergeometric.lauricellaPhi3`.
* `Hypergeometric.lauricellaPhi2_zero`, `Hypergeometric.lauricellaPhi3_zero`,
  `Hypergeometric.lauricellaPhi3_finOne_eq_humbertPhi3`,
  `Hypergeometric.tendsto_lauricellaPhi2Coeff_div_atTop`,
  `Hypergeometric.integral_exp_mul_humbertPhi3_eq_lauricellaPhi3`,
  `Hypergeometric.laplace_lauricellaPhi3_term`,
  `Hypergeometric.tsum_laplace_lauricellaPhi3`.

## References

* Thanh Luan Nguyen, Georges Kaddoum, *Fluctuating Line-of-Sight Fading Distribution:
  Statistical Characterization and Applications*, arXiv:2408.00575 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat Topology

/-! ### 1. Humbert's Bivariate Confluent Hypergeometric Functions $\Psi_2$ and $\Phi_3$ -/

section HumbertDefs

/-- Coefficient `(a)_{m+n} / ((c₁)_m (c₂)_n m! n!)` of Humbert's bivariate confluent hypergeometric
series `Ψ₂` over a field `K`. -/
def humbertPsi2Coeff {K : Type*} [Field K] (a c₁ c₂ : K) (m n : ℕ) : K :=
  (ascPochhammer K (m + n)).eval a /
    ((ascPochhammer K m).eval c₁ * (ascPochhammer K n).eval c₂ * ((m ! : K) * (n ! : K)))

/-- Definitional expansion of `Hypergeometric.humbertPsi2Coeff`. -/
theorem humbertPsi2Coeff_def {K : Type*} [Field K] (a c₁ c₂ : K) (m n : ℕ) :
    humbertPsi2Coeff a c₁ c₂ m n =
      (ascPochhammer K (m + n)).eval a /
        ((ascPochhammer K m).eval c₁ * (ascPochhammer K n).eval c₂ * ((m ! : K) * (n ! : K))) :=
  rfl

/-- Constant-term normalization `humbertPsi2Coeff a c₁ c₂ 0 0 = 1`. -/
@[simp, grind =]
theorem humbertPsi2Coeff_zero_zero {K : Type*} [Field K] (a c₁ c₂ : K) :
    humbertPsi2Coeff a c₁ c₂ 0 0 = 1 := by
  simp [humbertPsi2Coeff_def]

/-- Humbert's bivariate confluent hypergeometric function
`Ψ₂(a; c₁, c₂; x, y) = ∑' m : ℕ, ∑' n : ℕ, humbertPsi2Coeff a c₁ c₂ m n * x ^ m * y ^ n`. -/
def humbertPsi2 (a c₁ c₂ x y : ℝ) : ℝ :=
  ∑' m : ℕ, ∑' n : ℕ, humbertPsi2Coeff a c₁ c₂ m n * x ^ m * y ^ n

/-- Definitional expansion of `Hypergeometric.humbertPsi2`. -/
theorem humbertPsi2_def (a c₁ c₂ x y : ℝ) :
    humbertPsi2 a c₁ c₂ x y =
      ∑' m : ℕ, ∑' n : ℕ, humbertPsi2Coeff a c₁ c₂ m n * x ^ m * y ^ n :=
  rfl

/-- Coefficient `(b)_m / ((c)_{m+n} m! n!)` of Humbert's bivariate confluent hypergeometric series
`Φ₃` over a field `K`. -/
def humbertPhi3Coeff {K : Type*} [Field K] (b c : K) (m n : ℕ) : K :=
  (ascPochhammer K m).eval b /
    ((ascPochhammer K (m + n)).eval c * ((m ! : K) * (n ! : K)))

/-- Definitional expansion of `Hypergeometric.humbertPhi3Coeff`. -/
theorem humbertPhi3Coeff_def {K : Type*} [Field K] (b c : K) (m n : ℕ) :
    humbertPhi3Coeff b c m n =
      (ascPochhammer K m).eval b /
        ((ascPochhammer K (m + n)).eval c * ((m ! : K) * (n ! : K))) :=
  rfl

/-- Constant-term normalization `humbertPhi3Coeff b c 0 0 = 1`. -/
@[simp, grind =]
theorem humbertPhi3Coeff_zero_zero {K : Type*} [Field K] (b c : K) :
    humbertPhi3Coeff b c 0 0 = 1 := by
  simp [humbertPhi3Coeff_def]

/-- Humbert's bivariate confluent hypergeometric function
`Φ₃(b; c; x, y) = ∑' m : ℕ, ∑' n : ℕ, humbertPhi3Coeff b c m n * x ^ m * y ^ n`. -/
def humbertPhi3 (b c x y : ℝ) : ℝ :=
  ∑' m : ℕ, ∑' n : ℕ, humbertPhi3Coeff b c m n * x ^ m * y ^ n

/-- Definitional expansion of `Hypergeometric.humbertPhi3`. -/
theorem humbertPhi3_def (b c x y : ℝ) :
    humbertPhi3 b c x y =
      ∑' m : ℕ, ∑' n : ℕ, humbertPhi3Coeff b c m n * x ^ m * y ^ n :=
  rfl

end HumbertDefs

/-! ### 2. Kampé de Fériet Identifications and Coordinate-Axis Reductions -/

section HumbertReductions

private lemma real_kummerM_eq_tsum (a b x : ℝ) :
    Real.kummerM a b x =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n := by
  have hcast (c : ℝ) (n : ℕ) :
      (((ascPochhammer ℝ n).eval c : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (c : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  have hterm :
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (x : ℂ) ^ n) =
      fun n : ℕ ↦ ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n : ℝ)) : ℂ) := by
    ext n; simp [hcast]
  rw [Real.kummerM_def, Complex.kummerM_def, hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Identification of `humbertPsi2Coeff` with the specialized Kampé de Fériet coefficient
`kampeDeFerietCoeff ![a] ![] ![] ![] ![c₁] ![c₂]`. -/
theorem humbertPsi2Coeff_eq_kampeDeFerietCoeff {K : Type*} [Field K] (a c₁ c₂ : K) (m n : ℕ) :
    humbertPsi2Coeff a c₁ c₂ m n =
      kampeDeFerietCoeff ![a] ![] ![] ![] ![c₁] ![c₂] m n := by
  simp [humbertPsi2Coeff_def, kampeDeFerietCoeff_def]

/-- Identification of `humbertPhi3Coeff` with the specialized Kampé de Fériet coefficient
`kampeDeFerietCoeff ![] ![b] ![] ![c] ![] ![]`. -/
theorem humbertPhi3Coeff_eq_kampeDeFerietCoeff {K : Type*} [Field K] (b c : K) (m n : ℕ) :
    humbertPhi3Coeff b c m n =
      kampeDeFerietCoeff ![] ![b] ![] ![c] ![] ![] m n := by
  simp [humbertPhi3Coeff_def, kampeDeFerietCoeff_def]

/-- Origin evaluation `humbertPsi2 a c₁ c₂ 0 0 = 1`. -/
@[simp, grind =]
theorem humbertPsi2_zero_zero (a c₁ c₂ : ℝ) : humbertPsi2 a c₁ c₂ 0 0 = 1 := by
  rw [humbertPsi2_def, tsum_eq_single 0]
  · rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  · intro m hm
    have hzero : ∀ n : ℕ, humbertPsi2Coeff a c₁ c₂ m n * (0 : ℝ) ^ m * (0 : ℝ) ^ n = 0 :=
      fun n ↦ by simp [zero_pow hm]
    simp [hzero]

/-- Origin evaluation `humbertPhi3 b c 0 0 = 1`. -/
@[simp, grind =]
theorem humbertPhi3_zero_zero (b c : ℝ) : humbertPhi3 b c 0 0 = 1 := by
  rw [humbertPhi3_def, tsum_eq_single 0]
  · rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  · intro m hm
    have hzero : ∀ n : ℕ, humbertPhi3Coeff b c m n * (0 : ℝ) ^ m * (0 : ℝ) ^ n = 0 :=
      fun n ↦ by simp [zero_pow hm]
    simp [hzero]

/-- Reduction of `humbertPsi2` along `y = 0` to Kummer's confluent hypergeometric function
`Real.kummerM a c₁ x`. -/
theorem humbertPsi2_zero_right (a c₁ c₂ x : ℝ) :
    humbertPsi2 a c₁ c₂ x 0 = Real.kummerM a c₁ x := by
  rw [humbertPsi2_def, real_kummerM_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_eq_single 0]
  · simp [humbertPsi2Coeff_def]
  · intro n hn; simp [zero_pow hn]

/-- Reduction of `humbertPsi2` along `x = 0` to Kummer's confluent hypergeometric function
`Real.kummerM a c₂ y`. -/
theorem humbertPsi2_zero_left (a c₁ c₂ y : ℝ) :
    humbertPsi2 a c₁ c₂ 0 y = Real.kummerM a c₂ y := by
  rw [humbertPsi2_def, real_kummerM_eq_tsum, tsum_eq_single 0]
  · refine tsum_congr fun n ↦ ?_
    simp [humbertPsi2Coeff_def]
  · intro m hm
    have hzero : ∀ n : ℕ, humbertPsi2Coeff a c₁ c₂ m n * (0 : ℝ) ^ m * y ^ n = 0 :=
      fun n ↦ by simp [zero_pow hm]
    simp [hzero]

/-- Reduction of `humbertPhi3` along `y = 0` to Kummer's confluent hypergeometric function
`Real.kummerM b c x`. -/
theorem humbertPhi3_zero_right (b c x : ℝ) :
    humbertPhi3 b c x 0 = Real.kummerM b c x := by
  rw [humbertPhi3_def, real_kummerM_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_eq_single 0]
  · simp [humbertPhi3Coeff_def]
  · intro n hn; simp [zero_pow hn]

/-- Reduction of `humbertPhi3` along `x = 0` to the confluent limit series
`∑' n : ℕ, y ^ n / ((c)_n * n!)`. -/
theorem humbertPhi3_zero_left (b c y : ℝ) :
    humbertPhi3 b c 0 y = ∑' n : ℕ, y ^ n / ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) := by
  rw [humbertPhi3_def, tsum_eq_single 0]
  · refine tsum_congr fun n ↦ ?_
    simp [humbertPhi3Coeff_def, div_eq_inv_mul]
  · intro m hm
    have hzero : ∀ n : ℕ, humbertPhi3Coeff b c m n * (0 : ℝ) ^ m * y ^ n = 0 :=
      fun n ↦ by simp [zero_pow hm]
    simp [hzero]

/-- When `c₂ = a` with `a + n ≠ 0` for all `n : ℕ`, `humbertPsi2 a c₁ a 0 y = Real.exp y`. -/
theorem humbertPsi2_zero_left_self {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0) (c₁ y : ℝ) :
    humbertPsi2 a c₁ a 0 y = Real.exp y := by
  rw [humbertPsi2_zero_left, Real.kummerM_self ha]

end HumbertReductions

/-! ### 3. Humbert–Kummer Transformation and Modified-Bessel Reduction -/

section HumbertKummerBessel

private lemma ascPochhammer_eval_add_nat {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K}
    (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma abs_ascPochhammer_eval_le (u : ℝ) {v : ℝ} (huv : |u| ≤ v) (m : ℕ) :
    |(ascPochhammer ℝ m).eval u| ≤ (ascPochhammer ℝ m).eval v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hvm : 0 ≤ (ascPochhammer ℝ m).eval v :=
      (abs_nonneg _).trans ih
    refine mul_le_mul ih ((abs_add_le u m).trans ?_) (abs_nonneg _) hvm
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    linarith

private lemma factorial_mul_ascPochhammer_natCast_add_one (N m : ℕ) :
    (N ! : ℝ) * (ascPochhammer ℝ m).eval ((N : ℝ) + 1) = ((N + m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

private lemma abs_ascPochhammer_div_factorial_le (a : ℝ) (m n : ℕ) :
    |(ascPochhammer ℝ m).eval (a + n)| / (m ! : ℝ) ≤
      (2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ n * (2 : ℝ) ^ m := by
  let N : ℕ := ⌈|a|⌉₊ + n
  have hle : |a + (n : ℝ)| ≤ (N : ℝ) + 1 := by
    calc |a + (n : ℝ)| ≤ |a| + |(n : ℝ)| := abs_add_le _ _
      _ = |a| + (n : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      _ ≤ (⌈|a|⌉₊ : ℝ) + (n : ℝ) + 1 := by linarith [Nat.le_ceil |a|]
      _ = (N : ℝ) + 1 := by dsimp [N]; push_cast; ring
  have h1 : |(ascPochhammer ℝ m).eval (a + n)| ≤ (ascPochhammer ℝ m).eval ((N : ℝ) + 1) :=
    abs_ascPochhammer_eval_le (a + n) hle m
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hN_ne : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hchoose : (ascPochhammer ℝ m).eval ((N : ℝ) + 1) / (m ! : ℝ) = ((N + m).choose m : ℝ) := by
    have hnat : ((N + m).choose m * m ! * N ! : ℕ) = (N + m)! := by
      simpa only [Nat.add_sub_cancel_right] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m N)
    have hcast : (((N + m).choose m : ℝ) * (m ! : ℝ)) * (N ! : ℝ) = ((N + m)! : ℝ) := by
      exact_mod_cast hnat
    rw [div_eq_iff hm_ne]
    apply mul_right_cancel₀ hN_ne
    rw [hcast, mul_comm _ (N ! : ℝ), factorial_mul_ascPochhammer_natCast_add_one]
  have h2pow : ((N + m).choose m : ℝ) ≤ (2 : ℝ) ^ (N + m) := by
    exact_mod_cast Nat.choose_le_two_pow (N + m) m
  calc |(ascPochhammer ℝ m).eval (a + n)| / (m ! : ℝ)
      ≤ (ascPochhammer ℝ m).eval ((N : ℝ) + 1) / (m ! : ℝ) :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ = ((N + m).choose m : ℝ) := hchoose
    _ ≤ (2 : ℝ) ^ (N + m) := h2pow
    _ = (2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ n * (2 : ℝ) ^ m := by
        dsimp [N]; rw [pow_add, pow_add]

private lemma summable_of_half_step {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (K : ℕ)
    (hstep : ∀ m ≥ K, f (m + 1) ≤ (1 / 2 : ℝ) * f m) : Summable f := by
  rw [← summable_nat_add_iff K]
  have hle : ∀ j : ℕ, f (j + K) ≤ f K * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc f (j + 1 + K) = f ((j + K) + 1) := by rw [Nat.add_right_comm]
        _ ≤ (1 / 2 : ℝ) * f (j + K) := hstep (j + K) (Nat.le_add_left K j)
        _ ≤ (1 / 2 : ℝ) * (f K * (1 / 2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = f K * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  exact (summable_geometric_two.mul_left (f K)).of_nonneg_of_le (fun j ↦ hf (j + K)) hle

private lemma summable_pow_div_abs_ascPochhammer (d : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ R ^ m / |(ascPochhammer ℝ m).eval d|) := by
  by_cases hd : ∃ k : ℕ, d + k = 0
  · obtain ⟨k, hk⟩ := hd
    refine summable_of_ne_finset_zero (s := range (k + 1)) fun m hm ↦ ?_
    rw [mem_range, not_lt] at hm
    have h0 : (ascPochhammer ℝ m).eval d = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨k, hm, by linarith⟩
    simp [h0]
  · push Not at hd
    let K : ℕ := ⌈|d| + 2 * R⌉₊ + 1
    refine summable_of_half_step (fun m ↦ div_nonneg (pow_nonneg hR m) (abs_nonneg _)) K
      fun m hm ↦ ?_
    have hpoch_ne : |(ascPochhammer ℝ m).eval d| ≠ 0 :=
      abs_ne_zero.mpr (ascPochhammer_eval_ne_zero hd m)
    have hdm_ne : |d + (m : ℝ)| ≠ 0 := abs_ne_zero.mpr (hd m)
    have hKm : (⌈|d| + 2 * R⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hdm_ge : 2 * R + 1 ≤ |d + (m : ℝ)| := by
      have h1 : |d| + 2 * R ≤ (⌈|d| + 2 * R⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (m : ℝ) ≤ |d + (m : ℝ)| + |d| := by
        calc (m : ℝ) = |(m : ℝ)| := (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)).symm
          _ = |(d + (m : ℝ)) + (-d)| := by ring_nf
          _ ≤ |d + (m : ℝ)| + |-d| := abs_add_le _ _
          _ = |d + (m : ℝ)| + |d| := by rw [abs_neg]
      linarith
    have hdm_pos : 0 < |d + (m : ℝ)| := by linarith
    have hrat : R / |d + (m : ℝ)| ≤ 1 / 2 := by
      rw [div_le_iff₀ hdm_pos]; linarith
    calc R ^ (m + 1) / |(ascPochhammer ℝ (m + 1)).eval d|
        = (R / |d + (m : ℝ)|) * (R ^ m / |(ascPochhammer ℝ m).eval d|) := by
          rw [pow_succ, ascPochhammer_succ_eval, abs_mul]
          field_simp [hpoch_ne, hdm_ne]
      _ ≤ (1 / 2 : ℝ) * (R ^ m / |(ascPochhammer ℝ m).eval d|) :=
          mul_le_mul_of_nonneg_right hrat (div_nonneg (pow_nonneg hR m) (abs_nonneg _))

/-- **Kummer series expansion of Humbert's `Ψ₂(a; d, a; z, w)`**: when `a + n ≠ 0` for all
`n : ℕ`,
`humbertPsi2 a d a z w = ∑' n : ℕ, w ^ n / n! * Real.kummerM (a + n) d z`. -/
theorem humbertPsi2_self_right_eq_tsum_kummerM {a : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0) (d z w : ℝ) :
    humbertPsi2 a d a z w =
      ∑' n : ℕ, w ^ n / (n ! : ℝ) * Real.kummerM (a + n) d z := by
  have hterm (m n : ℕ) :
      humbertPsi2Coeff a d a m n * z ^ m * w ^ n =
        w ^ n / (n ! : ℝ) *
          ((ascPochhammer ℝ m).eval (a + n) /
            ((ascPochhammer ℝ m).eval d * (m ! : ℝ)) * z ^ m) := by
    have han_ne : (ascPochhammer ℝ n).eval a ≠ 0 := ascPochhammer_eval_ne_zero ha n
    have hpoch : (ascPochhammer ℝ (m + n)).eval a =
        (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ m).eval (a + n) := by
      rw [add_comm m n, ascPochhammer_eval_add_nat]
    rw [humbertPsi2Coeff_def, hpoch]
    calc (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ m).eval (a + n) /
          ((ascPochhammer ℝ m).eval d * (ascPochhammer ℝ n).eval a *
            ((m ! : ℝ) * (n ! : ℝ))) * z ^ m * w ^ n
        = ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval a) *
            (w ^ n / (n ! : ℝ) *
              ((ascPochhammer ℝ m).eval (a + n) /
                ((ascPochhammer ℝ m).eval d * (m ! : ℝ)) * z ^ m)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [div_self han_ne, one_mul]
  have hsum :
      Summable (Function.uncurry fun m n : ℕ ↦
        humbertPsi2Coeff a d a m n * z ^ m * w ^ n) := by
    have hm_sum : Summable (fun m : ℕ ↦
        (2 : ℝ) ^ ⌈|a|⌉₊ * ((2 * |z|) ^ m / |(ascPochhammer ℝ m).eval d|)) :=
      (summable_pow_div_abs_ascPochhammer d (by positivity)).mul_left _
    have hn_sum : Summable (fun n : ℕ ↦ (2 * |w|) ^ n / (n ! : ℝ)) :=
      Real.summable_pow_div_factorial (2 * |w|)
    have hprod : Summable (fun p : ℕ × ℕ ↦
        ((2 : ℝ) ^ ⌈|a|⌉₊ * ((2 * |z|) ^ p.1 / |(ascPochhammer ℝ p.1).eval d|)) *
          ((2 * |w|) ^ p.2 / (p.2 ! : ℝ))) :=
      hm_sum.mul_of_nonneg hn_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm (hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    rw [hterm m n, Real.norm_eq_abs]
    have hm_fac : 0 < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    have hn_fac : 0 < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have habs :
        |w ^ n / (n ! : ℝ) *
          ((ascPochhammer ℝ m).eval (a + n) /
            ((ascPochhammer ℝ m).eval d * (m ! : ℝ)) * z ^ m)| =
        (|(ascPochhammer ℝ m).eval (a + n)| / (m ! : ℝ)) *
          (|z| ^ m / |(ascPochhammer ℝ m).eval d|) * (|w| ^ n / (n ! : ℝ)) := by
      simp only [abs_mul, abs_div, abs_pow, abs_of_pos hm_fac, abs_of_pos hn_fac]
      ring
    rw [habs]
    calc (|(ascPochhammer ℝ m).eval (a + n)| / (m ! : ℝ)) *
          (|z| ^ m / |(ascPochhammer ℝ m).eval d|) * (|w| ^ n / (n ! : ℝ))
        ≤ ((2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ n * (2 : ℝ) ^ m) *
            (|z| ^ m / |(ascPochhammer ℝ m).eval d|) * (|w| ^ n / (n ! : ℝ)) := by
          gcongr; exact abs_ascPochhammer_div_factorial_le a m n
      _ = ((2 : ℝ) ^ ⌈|a|⌉₊ * ((2 * |z|) ^ m / |(ascPochhammer ℝ m).eval d|)) *
            ((2 * |w|) ^ n / (n ! : ℝ)) := by
          simp only [mul_pow]; ring
  have hcomm :
      (∑' m : ℕ, ∑' n : ℕ, humbertPsi2Coeff a d a m n * z ^ m * w ^ n) =
        ∑' n : ℕ, ∑' m : ℕ, humbertPsi2Coeff a d a m n * z ^ m * w ^ n :=
    hsum.tsum_comm.symm
  rw [humbertPsi2_def, hcomm]
  refine tsum_congr fun n ↦ ?_
  simp_rw [hterm, tsum_mul_left, real_kummerM_eq_tsum]

private lemma summable_norm_humbertPhi3_right (b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0)
    (x y : ℝ) (m : ℕ) :
    Summable (fun r : ℕ ↦ ‖humbertPhi3Coeff b c m r * x ^ m * y ^ r‖) := by
  have hcm : ∀ k : ℕ, (c + m) + k ≠ 0 := fun k ↦ by
    simpa [add_assoc, ← Nat.cast_add] using hc (m + k)
  have hsum : Summable (fun r : ℕ ↦
      (|(ascPochhammer ℝ m).eval b| * |x| ^ m / (|(ascPochhammer ℝ m).eval c| * (m ! : ℝ))) *
        (|y| ^ r / |(ascPochhammer ℝ r).eval (c + m)|)) :=
    (summable_pow_div_abs_ascPochhammer (c + m) (abs_nonneg y)).mul_left _
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
  have hm_fac : 0 < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hr_fac : (1 : ℝ) ≤ (r ! : ℝ) := by exact_mod_cast r.factorial_pos
  have hr_pos : 0 < (r ! : ℝ) := by linarith
  have hcm_pos : 0 < |(ascPochhammer ℝ r).eval (c + m)| :=
    abs_pos.mpr (ascPochhammer_eval_ne_zero hcm r)
  rw [Real.norm_eq_abs, humbertPhi3Coeff_def, ascPochhammer_eval_add_nat m r c]
  simp only [abs_mul, abs_div, abs_pow, abs_of_pos hm_fac, abs_of_pos hr_pos]
  calc |(ascPochhammer ℝ m).eval b| /
        (|(ascPochhammer ℝ m).eval c| * |(ascPochhammer ℝ r).eval (c + m)| *
          ((m ! : ℝ) * (r ! : ℝ))) * |x| ^ m * |y| ^ r
      = (|(ascPochhammer ℝ m).eval b| * |x| ^ m / (|(ascPochhammer ℝ m).eval c| * (m ! : ℝ))) *
          (|y| ^ r / (|(ascPochhammer ℝ r).eval (c + m)| * (r ! : ℝ))) := by ring
    _ ≤ (|(ascPochhammer ℝ m).eval b| * |x| ^ m / (|(ascPochhammer ℝ m).eval c| * (m ! : ℝ))) *
          (|y| ^ r / (|(ascPochhammer ℝ r).eval (c + m)| * 1)) := by
        gcongr
    _ = (|(ascPochhammer ℝ m).eval b| * |x| ^ m / (|(ascPochhammer ℝ m).eval c| * (m ! : ℝ))) *
          (|y| ^ r / |(ascPochhammer ℝ r).eval (c + m)|) := by rw [mul_one]

private lemma exists_factorial_div_abs_ascPochhammer_le {d : ℝ} (hd : ∀ n : ℕ, d + n ≠ 0) :
    ∃ C > 0, ∀ N : ℕ, (N ! : ℝ) / |(ascPochhammer ℝ N).eval d| ≤ C * (2 : ℝ) ^ N := by
  let s : ℕ → ℝ := fun N ↦ (N ! : ℝ) / |(ascPochhammer ℝ N).eval d|
  let K : ℕ := 2 * ⌈|d|⌉₊ + 1
  let C : ℝ := 1 + ∑ k ∈ range (K + 1), s k
  have hs_nn (k : ℕ) : 0 ≤ s k := by dsimp [s]; positivity
  have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1), s k := sum_nonneg fun k _ ↦ hs_nn k
  refine ⟨C, by dsimp [C]; linarith, fun N ↦ ?_⟩
  change s N ≤ C * (2 : ℝ) ^ N
  induction N with
  | zero =>
    have hle : s 0 ≤ ∑ k ∈ range (K + 1), s k :=
      single_le_sum (fun k _ ↦ hs_nn k) (mem_range.mpr (Nat.zero_lt_succ K))
    rw [pow_zero, mul_one]; dsimp only [C]; linarith
  | succ N ih =>
    by_cases hNK : N + 1 ≤ K
    · have hle : s (N + 1) ≤ ∑ k ∈ range (K + 1), s k :=
        single_le_sum (fun k _ ↦ hs_nn k) (mem_range.mpr (Nat.lt_succ_of_le hNK))
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := one_le_pow₀ (by norm_num)
      dsimp only [C]; nlinarith
    · have hKN : K ≤ N := by omega
      have hpoch_ne : |(ascPochhammer ℝ N).eval d| ≠ 0 :=
        abs_ne_zero.mpr (ascPochhammer_eval_ne_zero hd N)
      have hdn_pos : 0 < |d + (N : ℝ)| := abs_pos.mpr (hd N)
      have hrec : s (N + 1) = s N * (((N : ℝ) + 1) / |d + (N : ℝ)|) := by
        dsimp only [s]
        rw [ascPochhammer_succ_eval, abs_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        field_simp [hpoch_ne, hdn_pos.ne']
      have hstep : ((N : ℝ) + 1) / |d + (N : ℝ)| ≤ 2 := by
        rw [div_le_iff₀ hdn_pos]
        have h1 : |d| ≤ (⌈|d|⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (2 * ⌈|d|⌉₊ + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
        have h3 : (N : ℝ) ≤ |d + (N : ℝ)| + |d| := by
          calc (N : ℝ) = |(N : ℝ)| := (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)).symm
            _ = |(d + (N : ℝ)) + (-d)| := by ring_nf
            _ ≤ |d + (N : ℝ)| + |-d| := abs_add_le _ _
            _ = |d + (N : ℝ)| + |d| := by rw [abs_neg]
        linarith
      calc s (N + 1) = (((N : ℝ) + 1) / |d + (N : ℝ)|) * s N := by rw [hrec, mul_comm]
        _ ≤ 2 * (C * (2 : ℝ) ^ N) := mul_le_mul hstep ih (hs_nn N) (by norm_num)
        _ = C * (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring

/-- **Humbert–Kummer transformation**: when `a + n ≠ 0` and `d + n ≠ 0` for all `n : ℕ`,
`humbertPsi2 a d a z w = Real.exp (z + w) * humbertPhi3 (d - a) d (-z) (z * w)`. -/
theorem humbertPsi2_eq_exp_mul_humbertPhi3 {a d : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (z w : ℝ) :
    humbertPsi2 a d a z w = Real.exp (z + w) * humbertPhi3 (d - a) d (-z) (z * w) := by
  rw [humbertPsi2_self_right_eq_tsum_kummerM ha d z w]
  have hkummer (n : ℕ) :
      w ^ n / (n ! : ℝ) * Real.kummerM (a + n) d z =
        Real.exp z * (w ^ n / (n ! : ℝ) * Real.kummerM (d - a - n) d (-z)) := by
    rw [Real.kummerM_kummer_transform (a + n) hd z, show d - (a + (n : ℝ)) = d - a - n by ring]
    ring
  simp_rw [hkummer, tsum_mul_left, Real.exp_add, mul_assoc]
  congr 1
  let B : ℕ → ℕ → ℕ → ℝ := fun m n r ↦
    (w ^ n / (n ! : ℝ)) *
      (((m + r).choose r : ℝ) * (ascPochhammer ℝ m).eval (d - a) *
        (ascPochhammer ℝ r).eval (-(n : ℝ)) /
        ((ascPochhammer ℝ (m + r)).eval d * ((m + r)! : ℝ)) * (-z) ^ (m + r))
  have hB_gt {m n r : ℕ} (hrn : n < r) : B m n r = 0 := by
    have h0 : (ascPochhammer ℝ r).eval (-(n : ℝ)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt hrn
    simp [B, h0]
  have hB_le (m n : ℕ) {r : ℕ} (hrn : r ≤ n) :
      (w ^ (n - r) / ((n - r)! : ℝ)) *
        (humbertPhi3Coeff (d - a) d m r * (-z) ^ m * (z * w) ^ r) = B m n r := by
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hmr_ne : ((m + r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + r).factorial_ne_zero
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnr_ne : ((n - r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero
    have hchoose_mr : (((m + r).choose r : ℝ) / ((m + r)! : ℝ)) =
        1 / ((m ! : ℝ) * (r ! : ℝ)) := by
      have hnat : ((m + r).choose r * r ! * m ! : ℕ) = (m + r)! := by
        simpa only [Nat.add_sub_cancel_right] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r m)
      have hcast : ((m + r).choose r : ℝ) * (r ! : ℝ) * (m ! : ℝ) = ((m + r)! : ℝ) := by
        exact_mod_cast hnat
      rw [div_eq_div_iff hmr_ne (mul_ne_zero hm_ne hr_ne), ← hcast]; ring
    have hneg_n : (ascPochhammer ℝ r).eval (-(n : ℝ)) / (n ! : ℝ) =
        (-1 : ℝ) ^ r / ((n - r)! : ℝ) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (n : ℝ) r,
        descPochhammer_eval_eq_descFactorial]
      have hdesc : (n.descFactorial r * (n - r)! : ℕ) = n ! := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (r !),
          Nat.choose_mul_factorial_mul_factorial hrn]
      have hcast : (n.descFactorial r : ℝ) * ((n - r)! : ℝ) = (n ! : ℝ) := by
        exact_mod_cast hdesc
      rw [div_eq_div_iff hn_ne hnr_ne, ← hcast]; ring
    have hw_pow : w ^ (n - r) * w ^ r = w ^ n := by rw [← pow_add, Nat.sub_add_cancel hrn]
    have hz_pow : (-z) ^ m * (z * w) ^ r = (-1 : ℝ) ^ r * (-z) ^ (m + r) * w ^ r := by
      have h1 : z ^ r = (-1 : ℝ) ^ r * (-z) ^ r := by
        rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, ← mul_pow,
          neg_one_mul, neg_neg, one_pow, one_mul]
      rw [pow_add, mul_pow, h1]
      ring
    dsimp only [B, humbertPhi3Coeff]
    rw [mul_assoc _ ((-z) ^ m), hz_pow]
    calc w ^ (n - r) / ((n - r)! : ℝ) *
          ((ascPochhammer ℝ m).eval (d - a) /
            ((ascPochhammer ℝ (m + r)).eval d * ((m ! : ℝ) * (r ! : ℝ))) *
            ((-1 : ℝ) ^ r * (-z) ^ (m + r) * w ^ r))
        = (w ^ (n - r) * w ^ r) * ((-1 : ℝ) ^ r / ((n - r)! : ℝ)) *
            (1 / ((m ! : ℝ) * (r ! : ℝ))) *
            ((ascPochhammer ℝ m).eval (d - a) / (ascPochhammer ℝ (m + r)).eval d *
              (-z) ^ (m + r)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = w ^ n * ((ascPochhammer ℝ r).eval (-(n : ℝ)) / (n ! : ℝ)) *
            (((m + r).choose r : ℝ) / ((m + r)! : ℝ)) *
            ((ascPochhammer ℝ m).eval (d - a) / (ascPochhammer ℝ (m + r)).eval d *
              (-z) ^ (m + r)) := by rw [hw_pow, ← hneg_n, ← hchoose_mr]
      _ = _ := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have hphi_cauchy (m : ℕ) :
      Real.exp w * (∑' r : ℕ, humbertPhi3Coeff (d - a) d m r * (-z) ^ m * (z * w) ^ r) =
        ∑' n : ℕ, ∑ r ∈ range (n + 1), B m n r := by
    let f : ℕ → ℝ := fun j ↦ w ^ j / (j ! : ℝ)
    let g : ℕ → ℝ := fun r ↦ humbertPhi3Coeff (d - a) d m r * (-z) ^ m * (z * w) ^ r
    have hf_norm : Summable (fun j ↦ ‖f j‖) :=
      (Real.summable_pow_div_factorial |w|).congr fun j ↦ by
        have hj : 0 < (j ! : ℝ) := Nat.cast_pos.mpr j.factorial_pos
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hj]
    have hg_norm : Summable (fun r ↦ ‖g r‖) :=
      summable_norm_humbertPhi3_right (d - a) hd (-z) (z * w) m
    have hexp : Real.exp w = ∑' j, f j := by
      rw [Real.exp_eq_exp_ℝ]
      simpa only [f, div_eq_inv_mul, smul_eq_mul] using
        (NormedSpace.expSeries_div_hasSum_exp w).tsum_eq.symm
    rw [hexp, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
    refine tsum_congr fun n ↦ ?_
    have href : ∑ j ∈ range (n + 1), f j * g (n - j) =
        ∑ r ∈ range (n + 1), f (n - r) * g r := by
      rw [← sum_range_reflect (fun r ↦ f (n - r) * g r) (n + 1)]
      simp only [Nat.add_succ_sub_one, add_zero]
      exact sum_congr rfl fun j hj ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    rw [href]
    exact sum_congr rfl fun r hr ↦ hB_le m n (Nat.lt_succ_iff.mp (mem_range.mp hr))
  obtain ⟨C, _, hC⟩ := exists_factorial_div_abs_ascPochhammer_le hd
  have hB_single_le (m n r : ℕ) :
      |B m n r| ≤
        (C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ m / (m ! : ℝ)) *
          ((4 * (1 + |z|) * |w|) ^ n / (n ! : ℝ)) := by
    by_cases hrn : r ≤ n
    · rw [← hB_le m n hrn]
      have hm_pos : 0 < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
      have hn_pos : 0 < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
      have hr_pos : 0 < (r ! : ℝ) := Nat.cast_pos.mpr r.factorial_pos
      have hnr_pos : 0 < ((n - r)! : ℝ) := Nat.cast_pos.mpr (n - r).factorial_pos
      have hmr_pos : 0 < ((m + r)! : ℝ) := Nat.cast_pos.mpr (m + r).factorial_pos
      have hchoose_n : (1 : ℝ) / (((n - r)! : ℝ) * (r ! : ℝ)) ≤ (2 : ℝ) ^ n / (n ! : ℝ) := by
        have hnat : (n.choose r * r ! * (n - r)! : ℕ) = n ! :=
          Nat.choose_mul_factorial_mul_factorial hrn
        have hcast : (n.choose r : ℝ) * (r ! : ℝ) * ((n - r)! : ℝ) = (n ! : ℝ) := by
          exact_mod_cast hnat
        have h1 : (1 : ℝ) / (((n - r)! : ℝ) * (r ! : ℝ)) = (n.choose r : ℝ) / (n ! : ℝ) := by
          rw [div_eq_div_iff (mul_ne_zero hnr_pos.ne' hr_pos.ne') hn_pos.ne', ← hcast]; ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n r)
          hn_pos.le
      have hpoch_da : |(ascPochhammer ℝ m).eval (d - a)| / (m ! : ℝ) ≤
          (2 : ℝ) ^ ⌈|d - a|⌉₊ * (2 : ℝ) ^ m := by
        simpa using abs_ascPochhammer_div_factorial_le (d - a) m 0
      have hpoch_d : (1 : ℝ) / |(ascPochhammer ℝ (m + r)).eval d| ≤
          C * (2 : ℝ) ^ m * (2 : ℝ) ^ n / (m ! : ℝ) := by
        have h1 : (1 : ℝ) / |(ascPochhammer ℝ (m + r)).eval d| ≤
            C * (2 : ℝ) ^ (m + r) / ((m + r)! : ℝ) := by
          have h0 := div_le_div_of_nonneg_right (hC (m + r)) hmr_pos.le
          have hcancel :
              ((m + r)! : ℝ) / |(ascPochhammer ℝ (m + r)).eval d| / ((m + r)! : ℝ) =
                (1 : ℝ) / |(ascPochhammer ℝ (m + r)).eval d| := by
            field_simp [hmr_pos.ne']
          rwa [hcancel] at h0
        have hm_le_mr : (m ! : ℝ) ≤ ((m + r)! : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_add_right m r)
        have hr_pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) hrn
        calc (1 : ℝ) / |(ascPochhammer ℝ (m + r)).eval d|
            ≤ C * (2 : ℝ) ^ (m + r) / ((m + r)! : ℝ) := h1
          _ = C * (2 : ℝ) ^ m * (2 : ℝ) ^ r / ((m + r)! : ℝ) := by rw [pow_add]; ring
          _ ≤ C * (2 : ℝ) ^ m * (2 : ℝ) ^ n / (m ! : ℝ) := by
              gcongr
      have hzw_pow : |w| ^ (n - r) * (|z| * |w|) ^ r ≤ (1 + |z|) ^ n * |w| ^ n := by
        rw [mul_pow, ← mul_assoc, mul_right_comm (|w| ^ (n - r)),
          ← pow_add, Nat.sub_add_cancel hrn, mul_comm (|w| ^ n)]
        have hz_le : |z| ^ r ≤ (1 + |z|) ^ n :=
          (pow_le_pow_left₀ (abs_nonneg z) (by linarith) r).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg z]) hrn)
        exact mul_le_mul_of_nonneg_right hz_le (pow_nonneg (abs_nonneg w) n)
      simp only [humbertPhi3Coeff_def, abs_mul, abs_div, abs_pow, abs_neg,
        abs_of_pos hm_pos, abs_of_pos hr_pos, abs_of_pos hnr_pos]
      have hrewrite :
          |w| ^ (n - r) / ((n - r)! : ℝ) *
            (|(ascPochhammer ℝ m).eval (d - a)| /
              (|(ascPochhammer ℝ (m + r)).eval d| * ((m ! : ℝ) * (r ! : ℝ))) *
              |z| ^ m * (|z| * |w|) ^ r) =
          (|(ascPochhammer ℝ m).eval (d - a)| / (m ! : ℝ)) *
            ((1 : ℝ) / |(ascPochhammer ℝ (m + r)).eval d|) *
            ((1 : ℝ) / (((n - r)! : ℝ) * (r ! : ℝ))) *
            |z| ^ m * (|w| ^ (n - r) * (|z| * |w|) ^ r) := by ring
      rw [hrewrite]
      calc (|(ascPochhammer ℝ m).eval (d - a)| / (m ! : ℝ)) *
            ((1 : ℝ) / |(ascPochhammer ℝ (m + r)).eval d|) *
            ((1 : ℝ) / (((n - r)! : ℝ) * (r ! : ℝ))) *
            |z| ^ m * (|w| ^ (n - r) * (|z| * |w|) ^ r)
          ≤ ((2 : ℝ) ^ ⌈|d - a|⌉₊ * (2 : ℝ) ^ m) *
              (C * (2 : ℝ) ^ m * (2 : ℝ) ^ n / (m ! : ℝ)) *
              ((2 : ℝ) ^ n / (n ! : ℝ)) *
              |z| ^ m * ((1 + |z|) ^ n * |w| ^ n) := by
            gcongr
        _ = (C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ m / (m ! : ℝ)) *
              ((4 * (1 + |z|) * |w|) ^ n / (n ! : ℝ)) := by
            simp only [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num]; ring
    · rw [hB_gt (by omega), abs_zero]
      positivity
  have hB_sum_m (n r : ℕ) : Summable (fun m : ℕ ↦ B m n r) := by
    have hmaj : Summable (fun m : ℕ ↦
        ((C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * (1 + |z|) * |w|) ^ n / (n ! : ℝ))) *
          ((4 * |z|) ^ m / (m ! : ℝ))) :=
      (Real.summable_pow_div_factorial (4 * |z|)).mul_left _
    refine Summable.of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hB_single_le m n r).trans_eq (by ring)
  have hdouble_sum :
      Summable (Function.uncurry fun m n : ℕ ↦ ∑ r ∈ range (n + 1), B m n r) := by
    have hm_sum : Summable (fun m : ℕ ↦
        (C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ m / (m ! : ℝ))) :=
      (Real.summable_pow_div_factorial (4 * |z|)).mul_left _
    have hn_sum : Summable (fun n : ℕ ↦ (8 * (1 + |z|) * |w|) ^ n / (n ! : ℝ)) :=
      Real.summable_pow_div_factorial (8 * (1 + |z|) * |w|)
    have hprod : Summable (fun p : ℕ × ℕ ↦
        ((C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ p.1 / (p.1 ! : ℝ))) *
          ((8 * (1 + |z|) * |w|) ^ p.2 / (p.2 ! : ℝ))) :=
      hm_sum.mul_of_nonneg hn_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm (hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_)
    dsimp [Function.uncurry]
    have hn1_le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self
    calc ‖∑ r ∈ range (n + 1), B m n r‖
        ≤ ∑ r ∈ range (n + 1), ‖B m n r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ range (n + 1),
            (C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ m / (m ! : ℝ)) *
              ((4 * (1 + |z|) * |w|) ^ n / (n ! : ℝ)) :=
          sum_le_sum fun r _ ↦ by rw [Real.norm_eq_abs]; exact hB_single_le m n r
      _ = ((n : ℝ) + 1) *
            ((C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ m / (m ! : ℝ)) *
              ((4 * (1 + |z|) * |w|) ^ n / (n ! : ℝ))) := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n *
            ((C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ m / (m ! : ℝ)) *
              ((4 * (1 + |z|) * |w|) ^ n / (n ! : ℝ))) :=
          mul_le_mul_of_nonneg_right hn1_le (by positivity)
      _ = ((C * (2 : ℝ) ^ ⌈|d - a|⌉₊) * ((4 * |z|) ^ m / (m ! : ℝ))) *
            ((8 * (1 + |z|) * |w|) ^ n / (n ! : ℝ)) := by
          simp only [mul_pow, show (8 : ℝ) = 2 * 4 by norm_num]; ring
  rw [humbertPhi3_def, ← tsum_mul_left]
  simp_rw [hphi_cauchy]
  have hcomm_double :
      (∑' m : ℕ, ∑' n : ℕ, ∑ r ∈ range (n + 1), B m n r) =
        ∑' n : ℕ, ∑' m : ℕ, ∑ r ∈ range (n + 1), B m n r :=
    hdouble_sum.tsum_comm.symm
  rw [hcomm_double]
  refine tsum_congr fun n ↦ ?_
  rw [Summable.tsum_finsetSum (fun r _ ↦ hB_sum_m n r)]
  let G : ℕ → ℕ → ℝ := fun r p ↦ if r ≤ p then B (p - r) n r else 0
  have hG_hasSum (r : ℕ) : HasSum (G r) (∑' m : ℕ, B m n r) := by
    rw [← hasSum_nat_add_iff' r]
    have hzero : ∑ i ∈ range r, G r i = 0 :=
      sum_eq_zero fun i hi ↦ by
        have hlt := mem_range.mp hi
        dsimp only [G]; split_ifs <;> first | rfl | omega
    rw [hzero, sub_zero]
    refine (hB_sum_m n r).hasSum.congr_fun fun m ↦ ?_
    dsimp only [G]; split_ifs <;> first | rw [Nat.add_sub_cancel] | omega
  have hG_eq : ∑ r ∈ range (n + 1), ∑' m : ℕ, B m n r =
      ∑' p : ℕ, ∑ r ∈ range (n + 1), G r p := by
    rw [Summable.tsum_finsetSum (fun r _ ↦ (hG_hasSum r).summable)]
    exact sum_congr rfl fun r _ ↦ (hG_hasSum r).tsum_eq.symm
  rw [hG_eq, real_kummerM_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hsum_eq : ∑ r ∈ range (n + 1), G r p = ∑ r ∈ range (p + 1), B (p - r) n r := by
    have h1 : ∑ r ∈ range (n + 1), G r p = ∑ r ∈ range (n + p + 1), G r p := by
      refine sum_subset (range_mono (by omega)) fun r _ hr ↦ ?_
      rw [mem_range, not_lt] at hr
      dsimp only [G]; split_ifs <;> first | exact hB_gt (by omega) | rfl
    have h2 : ∑ r ∈ range (p + 1), G r p = ∑ r ∈ range (n + p + 1), G r p := by
      refine sum_subset (range_mono (by omega)) fun r _ hr ↦ ?_
      rw [mem_range, not_lt] at hr
      dsimp only [G]; split_ifs <;> first | rfl | omega
    rw [h1, ← h2]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrp := mem_range.mp hr
    dsimp only [G]; split_ifs <;> first | rfl | omega
  rw [hsum_eq]
  have hchu :
      ∑ r ∈ range (p + 1), B (p - r) n r =
        w ^ n / (n ! : ℝ) *
          ((∑ r ∈ range (p + 1),
              (p.choose r : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
                (ascPochhammer ℝ (p - r)).eval (d - a)) /
            ((ascPochhammer ℝ p).eval d * (p ! : ℝ)) * (-z) ^ p) := by
    rw [sum_div, sum_mul, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrp : r ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hr)
    dsimp only [B]
    rw [Nat.sub_add_cancel hrp]
    ring
  rw [hchu, ← ascPochhammer_eval_add_eq_sum (-(n : ℝ)) (d - a) p,
    show -(n : ℝ) + (d - a) = d - a - n by ring]

/-- Inverse **Humbert–Kummer transformation**: when `a + n ≠ 0` and `d + n ≠ 0` for all `n : ℕ`,
`humbertPhi3 (d - a) d (-z) (z * w) = Real.exp (-z - w) * humbertPsi2 a d a z w`. -/
theorem humbertPhi3_eq_exp_mul_humbertPsi2 {a d : ℝ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (hd : ∀ n : ℕ, d + n ≠ 0) (z w : ℝ) :
    humbertPhi3 (d - a) d (-z) (z * w) = Real.exp (-z - w) * humbertPsi2 a d a z w := by
  rw [humbertPsi2_eq_exp_mul_humbertPhi3 ha hd z w, ← mul_assoc, ← Real.exp_add,
    show (-z - w) + (z + w) = 0 by ring, Real.exp_zero, one_mul]

/-- **Finite modified-Bessel reduction of `Φ₃(1 - k; 1; -u, v)`**: for every positive integer
`k : ℕ` (`0 < k`), real `u : ℝ`, and `0 < v`,
`humbertPhi3 (1 - k) 1 (-u) v =`
`∑ j ∈ range k, (-1) ^ j / j! * (1 - k)_j * (u / √v) ^ j * I_j(2 √v)`. -/
theorem humbertPhi3_one_sub_natCast_eq_sum_besselI {k : ℕ} (hk : 0 < k) (u : ℝ) {v : ℝ}
    (hv : 0 < v) :
    humbertPhi3 (1 - (k : ℝ)) 1 (-u) v =
      ∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ j / (j ! : ℝ) * (ascPochhammer ℝ j).eval (1 - (k : ℝ)) *
          (u / Real.sqrt v) ^ j * Real.besselI j (2 * Real.sqrt v) := by
  rw [humbertPhi3_def, tsum_eq_sum (s := Finset.range k)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hbessel := (Real.hasSum_besselI_natCast j (2 * Real.sqrt v)).tsum_eq.symm
    have hbessel_eq :
        Real.besselI j (2 * Real.sqrt v) =
          Real.sqrt v ^ j * ∑' n : ℕ, v ^ n / ((n ! : ℝ) * ((n + j)! : ℝ)) := by
      rw [hbessel, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [mul_div_cancel_left₀ (Real.sqrt v) two_ne_zero, pow_add, pow_mul,
        Real.sq_sqrt hv.le]
      ring
    rw [hbessel_eq, div_pow, ← mul_assoc,
      show (-1 : ℝ) ^ j / (j ! : ℝ) * (ascPochhammer ℝ j).eval (1 - (k : ℝ)) *
        (u ^ j / Real.sqrt v ^ j) * Real.sqrt v ^ j =
        (-1 : ℝ) ^ j / (j ! : ℝ) * (ascPochhammer ℝ j).eval (1 - (k : ℝ)) * u ^ j *
          (Real.sqrt v ^ j / Real.sqrt v ^ j) by ring,
      div_self (pow_ne_zero j hsqrt_pos.ne'), mul_one, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [humbertPhi3Coeff_def, ascPochhammer_eval_one, Nat.add_comm j n,
      neg_eq_neg_one_mul u, mul_pow]
    ring
  · intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have h1k : (1 : ℝ) - (k : ℝ) = -(((k - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hk, Nat.cast_one]; ring
    have hpoch0 : (ascPochhammer ℝ m).eval (1 - (k : ℝ)) = 0 := by
      rw [h1k]
      exact ascPochhammer_eval_neg_natCast_of_lt (by omega)
    have hzero : ∀ n : ℕ, humbertPhi3Coeff (1 - (k : ℝ)) 1 m n * (-u) ^ m * v ^ n = 0 :=
      fun n ↦ by simp [humbertPhi3Coeff_def, hpoch0]
    simp [hzero]

end HumbertKummerBessel

/-! ### 4. Lauricella's Confluent Functions $\Phi_2^{(n)}$ and $\Phi_3^{(n+1)}$ -/

section LauricellaDefs

/-- Multi-index coefficient `(∏ i, (b i)_{m i}) / ((c)_{∑ i, m i} * ∏ i, (m i)!)` of Lauricella's
`n`-variable confluent hypergeometric series `Φ₂^(n)` over a field `K`. -/
def lauricellaPhi2Coeff {K : Type*} [Field K] {n : ℕ} (b : Fin n → K) (c : K)
    (m : Fin n → ℕ) : K :=
  (∏ i, (ascPochhammer K (m i)).eval (b i)) /
    ((ascPochhammer K (∑ i, m i)).eval c * ∏ i, ((m i)! : K))

/-- Definitional expansion of `Hypergeometric.lauricellaPhi2Coeff`. -/
theorem lauricellaPhi2Coeff_def {K : Type*} [Field K] {n : ℕ} (b : Fin n → K) (c : K)
    (m : Fin n → ℕ) :
    lauricellaPhi2Coeff b c m =
      (∏ i, (ascPochhammer K (m i)).eval (b i)) /
        ((ascPochhammer K (∑ i, m i)).eval c * ∏ i, ((m i)! : K)) :=
  rfl

/-- Constant-term normalization `lauricellaPhi2Coeff b c 0 = 1`. -/
@[simp, grind =]
theorem lauricellaPhi2Coeff_zero {K : Type*} [Field K] {n : ℕ} (b : Fin n → K) (c : K) :
    lauricellaPhi2Coeff b c 0 = 1 := by
  simp [lauricellaPhi2Coeff_def]

/-- Lauricella's `n`-variable confluent hypergeometric function
`Φ₂^(n)(b₁, …, bₙ; c; z₁, …, zₙ) = ∑' m : Fin n → ℕ, lauricellaPhi2Coeff b c m * ∏ i, z i ^ m i`.
-/
def lauricellaPhi2 {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑' m : Fin n → ℕ, lauricellaPhi2Coeff b c m * ∏ i, z i ^ m i

/-- Definitional expansion of `Hypergeometric.lauricellaPhi2`. -/
theorem lauricellaPhi2_def {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) :
    lauricellaPhi2 b c z =
      ∑' m : Fin n → ℕ, lauricellaPhi2Coeff b c m * ∏ i, z i ^ m i :=
  rfl

/-- Multi-index coefficient `(∏ i, (b i)_{m i}) / ((c)_{(∑ i, m i) + r} * (∏ i, (m i)!) * r!)` of
Lauricella's `(n + 1)`-variable confluent hypergeometric series `Φ₃^(n+1)` over a field `K`. -/
def lauricellaPhi3Coeff {K : Type*} [Field K] {n : ℕ} (b : Fin n → K) (c : K)
    (m : Fin n → ℕ) (r : ℕ) : K :=
  (∏ i, (ascPochhammer K (m i)).eval (b i)) /
    ((ascPochhammer K ((∑ i, m i) + r)).eval c * (∏ i, ((m i)! : K)) * (r ! : K))

/-- Definitional expansion of `Hypergeometric.lauricellaPhi3Coeff`. -/
theorem lauricellaPhi3Coeff_def {K : Type*} [Field K] {n : ℕ} (b : Fin n → K) (c : K)
    (m : Fin n → ℕ) (r : ℕ) :
    lauricellaPhi3Coeff b c m r =
      (∏ i, (ascPochhammer K (m i)).eval (b i)) /
        ((ascPochhammer K ((∑ i, m i) + r)).eval c * (∏ i, ((m i)! : K)) * (r ! : K)) :=
  rfl

/-- Constant-term normalization `lauricellaPhi3Coeff b c 0 0 = 1`. -/
@[simp, grind =]
theorem lauricellaPhi3Coeff_zero {K : Type*} [Field K] {n : ℕ} (b : Fin n → K) (c : K) :
    lauricellaPhi3Coeff b c 0 0 = 1 := by
  simp [lauricellaPhi3Coeff_def]

/-- Lauricella's `(n + 1)`-variable confluent hypergeometric function
`Φ₃^(n+1)(b₁, …, bₙ; c; z₁, …, zₙ, w) =`
`∑' m : Fin n → ℕ, ∑' r : ℕ, lauricellaPhi3Coeff b c m r * (∏ i, z i ^ m i) * w ^ r`. -/
def lauricellaPhi3 {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑' m : Fin n → ℕ, ∑' r : ℕ, lauricellaPhi3Coeff b c m r * (∏ i, z i ^ m i) * w ^ r

/-- Definitional expansion of `Hypergeometric.lauricellaPhi3`. -/
theorem lauricellaPhi3_def {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) (w : ℝ) :
    lauricellaPhi3 b c z w =
      ∑' m : Fin n → ℕ, ∑' r : ℕ, lauricellaPhi3Coeff b c m r * (∏ i, z i ^ m i) * w ^ r :=
  rfl

end LauricellaDefs

/-! ### 5. Confluence Limit, Antiderivative Identity, and Laplace Transform of $\Phi_3^{(n+1)}$ -/

section LauricellaCalculus

/-- Origin evaluation `lauricellaPhi2 b c 0 = 1`. -/
@[simp, grind =]
theorem lauricellaPhi2_zero {n : ℕ} (b : Fin n → ℝ) (c : ℝ) :
    lauricellaPhi2 b c 0 = 1 := by
  rw [lauricellaPhi2_def, tsum_eq_single 0]
  · simp
  · intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have h0 : ∏ j : Fin n, (0 : ℝ) ^ m j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [h0]

/-- Origin evaluation `lauricellaPhi3 b c 0 0 = 1`. -/
@[simp, grind =]
theorem lauricellaPhi3_zero {n : ℕ} (b : Fin n → ℝ) (c : ℝ) :
    lauricellaPhi3 b c 0 0 = 1 := by
  rw [lauricellaPhi3_def, tsum_eq_single 0]
  · rw [tsum_eq_single 0]
    · simp
    · intro r hr; simp [zero_pow hr]
  · intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have h0 : ∏ j : Fin n, (0 : ℝ) ^ m j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [h0]

/-- Specialization of `lauricellaPhi3` at `n = 1` to Humbert's bivariate function `humbertPhi3`. -/
theorem lauricellaPhi3_finOne_eq_humbertPhi3 (b c x y : ℝ) :
    lauricellaPhi3 ![b] c ![x] y = humbertPhi3 b c x y := by
  rw [lauricellaPhi3_def, humbertPhi3_def, ← (Equiv.funUnique (Fin 1) ℕ).tsum_eq]
  refine tsum_congr fun m ↦ tsum_congr fun r ↦ ?_
  simp [lauricellaPhi3Coeff_def, humbertPhi3Coeff_def, Equiv.funUnique_apply, mul_assoc]

private lemma tendsto_ascPochhammer_div_pow_atTop (r : ℕ) :
    Filter.Tendsto (fun B : ℝ ↦ (ascPochhammer ℝ r).eval B / B ^ r) Filter.atTop (nhds 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdiv : Filter.Tendsto (fun B : ℝ ↦ (r : ℝ) / B) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (r : ℝ))).div_atTop
        (Filter.tendsto_id (x := (Filter.atTop : Filter ℝ)))
    have hstep : Filter.Tendsto (fun B : ℝ ↦ 1 + (r : ℝ) / B) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hprod := ih.mul hstep
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    have hB_ne : B ≠ 0 := hB.ne'
    rw [ascPochhammer_succ_eval, pow_succ]
    field_simp [hB_ne]

/-- **Termwise confluence limit from `Φ₂^(n+1)` to `Φ₃^(n+1)`**: as `B → ∞`,
`lauricellaPhi2Coeff (Fin.snoc b B) c (Fin.snoc m r) * (w / B) ^ r →`
`lauricellaPhi3Coeff b c m r * w ^ r`. -/
theorem tendsto_lauricellaPhi2Coeff_div_atTop {n : ℕ} (b : Fin n → ℝ) (c : ℝ)
    (m : Fin n → ℕ) (r : ℕ) (w : ℝ) :
    Filter.Tendsto
      (fun B : ℝ ↦ lauricellaPhi2Coeff (Fin.snoc b B) c (Fin.snoc m r) * (w / B) ^ r)
      Filter.atTop (nhds (lauricellaPhi3Coeff b c m r * w ^ r)) := by
  have hlim := tendsto_const_nhds (x := lauricellaPhi3Coeff b c m r * w ^ r).mul
    (tendsto_ascPochhammer_div_pow_atTop r)
  rw [mul_one] at hlim
  refine hlim.congr fun B ↦ ?_
  simp only [lauricellaPhi2Coeff_def, lauricellaPhi3Coeff_def, Fin.prod_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, div_pow]
  ring

private lemma integral_sub_pow_mul_pow (x : ℝ) (m₁ N : ℕ) :
    ∫ t in (0 : ℝ)..x, (x - t) ^ m₁ * t ^ N =
      (m₁ ! : ℝ) * (N ! : ℝ) / ((m₁ + N + 1)! : ℝ) * x ^ (m₁ + N + 1) := by
  induction m₁ generalizing N with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add_one]
    have hN : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    field_simp [hN]
  | succ m₁ ih =>
    let P : ℝ → ℝ := fun t ↦ (x - t) ^ (m₁ + 1) * t ^ (N + 1)
    have hP_deriv (t : ℝ) :
        HasDerivAt P
          (-((m₁ : ℝ) + 1) * ((x - t) ^ m₁ * t ^ (N + 1)) +
            ((N : ℝ) + 1) * ((x - t) ^ (m₁ + 1) * t ^ N)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (x - u) ^ (m₁ + 1))
          (-((m₁ : ℝ) + 1) * (x - t) ^ m₁) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        refine (hsub.pow (m₁ + 1)).congr_deriv ?_
        push_cast; ring
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (N + 1)) (((N : ℝ) + 1) * t ^ N) t := by
        simpa using hasDerivAt_pow (N + 1) t
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ m₁ * t ^ (N + 1)) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ m₁ * t ^ (N + 1)).intervalIntegrable 0 x
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (m₁ + 1) * t ^ N) volume 0 x :=
      (by fun_prop : Continuous fun t : ℝ ↦ (x - t) ^ (m₁ + 1) * t ^ N).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hP_deriv t)
      ((hint1.const_mul (-((m₁ : ℝ) + 1))).add (hint2.const_mul ((N : ℝ) + 1)))
    have hPx : P x - P 0 = 0 := by
      dsimp [P]
      rw [sub_self, zero_pow (Nat.succ_ne_zero m₁), zero_pow (Nat.succ_ne_zero N)]
      ring
    rw [hPx, intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih (N + 1)] at hftc
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have hrel :
        ((N : ℝ) + 1) * ∫ t in (0 : ℝ)..x, (x - t) ^ (m₁ + 1) * t ^ N =
          ((m₁ : ℝ) + 1) *
            ((m₁ ! : ℝ) * ((N + 1)! : ℝ) / ((m₁ + (N + 1) + 1)! : ℝ) *
              x ^ (m₁ + (N + 1) + 1)) := by
      linarith
    apply mul_left_cancel₀ hN1_ne
    rw [hrel, show m₁ + (N + 1) + 1 = m₁ + 1 + N + 1 by omega,
      Nat.factorial_succ m₁, Nat.factorial_succ N]
    push_cast
    ring

private lemma ascPochhammer_eval_two (N : ℕ) :
    (ascPochhammer ℝ N).eval 2 = ((N + 1)! : ℝ) := by
  have h := factorial_mul_ascPochhammer_natCast_add_one 1 N
  rw [Nat.factorial_one, Nat.cast_one, one_mul, one_add_one_eq_two, Nat.add_comm 1 N] at h
  exact h

private lemma abs_le_and_abs_sub_le_of_mem_uIoc {x t : ℝ} (ht : t ∈ Ι (0 : ℝ) x) :
    |t| ≤ |x| ∧ |x - t| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [Set.uIoc_of_le hx] at ht
    rw [abs_of_nonneg hx, abs_of_pos ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact ⟨ht.2, by linarith [ht.1]⟩
  · rw [Set.uIoc_of_ge hx] at ht
    rw [abs_of_nonpos hx, abs_of_nonpos ht.2, abs_of_nonpos (by linarith [ht.1])]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma tsum_intervalIntegral_eq_of_le_const {ι : Type*} [Countable ι]
    (F : ι → ℝ → ℝ) (B : ι → ℝ) (x : ℝ)
    (hcont : ∀ i, Continuous (F i))
    (hbound : ∀ i t, t ∈ Ι (0 : ℝ) x → ‖F i t‖ ≤ B i)
    (hB : Summable B) :
    (∑' i : ι, ∫ t in (0 : ℝ)..x, F i t) = ∫ t in (0 : ℝ)..x, ∑' i : ι, F i t := by
  have hsum_F (t : ℝ) (ht : t ∈ Ι (0 : ℝ) x) : Summable (fun i ↦ F i t) :=
    Summable.of_norm (hB.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ hbound i t ht)
  exact (intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ ↦ B i)
    (fun i ↦ (hcont i).aestronglyMeasurable)
    (fun i ↦ ae_of_all _ (hbound i))
    (ae_of_all _ fun _ _ ↦ hB)
    intervalIntegrable_const
    (ae_of_all _ fun t ht ↦ (hsum_F t ht).hasSum)).tsum_eq

private lemma lauricellaPhi3Coeff_one_two_eq (b : ℝ) (m₁ m₂ r : ℕ) :
    lauricellaPhi3Coeff ![1, b] 2 ![m₁, m₂] r =
      (ascPochhammer ℝ m₂).eval b /
        (((m₁ + m₂ + r + 1)! : ℝ) * (m₂ ! : ℝ) * (r ! : ℝ)) := by
  have hm1_ne : (m₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.factorial_ne_zero
  simp only [lauricellaPhi3Coeff_def, Fin.prod_univ_two, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one, ascPochhammer_eval_two]
  calc (m₁ ! : ℝ) * (ascPochhammer ℝ m₂).eval b /
        (((m₁ + m₂ + r + 1)! : ℝ) * ((m₁ ! : ℝ) * (m₂ ! : ℝ)) * (r ! : ℝ))
      = ((m₁ ! : ℝ) / (m₁ ! : ℝ)) *
          ((ascPochhammer ℝ m₂).eval b /
            (((m₁ + m₂ + r + 1)! : ℝ) * (m₂ ! : ℝ) * (r ! : ℝ))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [div_self hm1_ne, one_mul]

private lemma integral_sub_pow_mul_humbertPhi3_term (a b d₂ d₃ x : ℝ) (m₁ m₂ r : ℕ) :
    ∫ t in (0 : ℝ)..x,
      ((a * (x - t)) ^ m₁ / (m₁ ! : ℝ)) *
        (humbertPhi3Coeff b 1 m₂ r * (d₂ * t) ^ m₂ * (d₃ * t) ^ r) =
      x * (lauricellaPhi3Coeff ![1, b] 2 ![m₁, m₂] r *
        ((a * x) ^ m₁ * (d₂ * x) ^ m₂) * (d₃ * x) ^ r) := by
  have hfun :
      (fun t : ℝ ↦
        ((a * (x - t)) ^ m₁ / (m₁ ! : ℝ)) *
          (humbertPhi3Coeff b 1 m₂ r * (d₂ * t) ^ m₂ * (d₃ * t) ^ r)) =
      fun t : ℝ ↦
        (a ^ m₁ / (m₁ ! : ℝ) * humbertPhi3Coeff b 1 m₂ r * d₂ ^ m₂ * d₃ ^ r) *
          ((x - t) ^ m₁ * t ^ (m₂ + r)) := by
    ext t
    rw [mul_pow a (x - t), mul_pow d₂ t, mul_pow d₃ t, pow_add t m₂ r]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sub_pow_mul_pow x m₁ (m₂ + r),
    lauricellaPhi3Coeff_one_two_eq, humbertPhi3Coeff_def, ascPochhammer_eval_one,
    ← Nat.add_assoc m₁ m₂ r]
  have hm1_ne : (m₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.factorial_ne_zero
  have hmr_ne : ((m₂ + r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m₂ + r).factorial_ne_zero
  rw [mul_pow a x, mul_pow d₂ x, mul_pow d₃ x, pow_add x (m₁ + m₂ + r) 1,
    pow_add x (m₁ + m₂) r, pow_add x m₁ m₂, pow_one]
  calc a ^ m₁ / (m₁ ! : ℝ) *
        ((ascPochhammer ℝ m₂).eval b / (((m₂ + r)! : ℝ) * ((m₂ ! : ℝ) * (r ! : ℝ)))) *
        d₂ ^ m₂ * d₃ ^ r *
        ((m₁ ! : ℝ) * ((m₂ + r)! : ℝ) / ((m₁ + m₂ + r + 1)! : ℝ) *
          (x ^ m₁ * x ^ m₂ * x ^ r * x))
      = ((m₁ ! : ℝ) / (m₁ ! : ℝ)) * (((m₂ + r)! : ℝ) / ((m₂ + r)! : ℝ)) *
          (x * ((ascPochhammer ℝ m₂).eval b /
            (((m₁ + m₂ + r + 1)! : ℝ) * (m₂ ! : ℝ) * (r ! : ℝ)) *
            (a ^ m₁ * x ^ m₁ * (d₂ ^ m₂ * x ^ m₂)) * (d₃ ^ r * x ^ r))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [div_self hm1_ne, div_self hmr_ne, one_mul, one_mul]

private lemma norm_pow_sub_div_factorial_le (a x : ℝ) (m₁ : ℕ) {t : ℝ} (ht : t ∈ Ι (0 : ℝ) x) :
    ‖(a * (x - t)) ^ m₁ / (m₁ ! : ℝ)‖ ≤ (|a| * |x|) ^ m₁ / (m₁ ! : ℝ) := by
  have hxt_le : |x - t| ≤ |x| := (abs_le_and_abs_sub_le_of_mem_uIoc ht).2
  have hm1_pos : 0 < (m₁ ! : ℝ) := Nat.cast_pos.mpr m₁.factorial_pos
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos hm1_pos]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hxt_le (abs_nonneg a)) m₁)
    hm1_pos.le

private lemma norm_humbertPhi3_term_le (b d₂ d₃ x : ℝ) (m₂ r : ℕ) {t : ℝ}
    (ht : t ∈ Ι (0 : ℝ) x) :
    ‖humbertPhi3Coeff b 1 m₂ r * (d₂ * t) ^ m₂ * (d₃ * t) ^ r‖ ≤
      ((2 : ℝ) ^ ⌈|b|⌉₊ * ((2 * |d₂| * |x|) ^ m₂ / (m₂ ! : ℝ))) *
        ((|d₃| * |x|) ^ r / (r ! : ℝ)) := by
  have ht_le : |t| ≤ |x| := (abs_le_and_abs_sub_le_of_mem_uIoc ht).1
  have hm_pos : 0 < (m₂ ! : ℝ) := Nat.cast_pos.mpr m₂.factorial_pos
  have hr_pos : 0 < (r ! : ℝ) := Nat.cast_pos.mpr r.factorial_pos
  have hmr_ge : (m₂ ! : ℝ) ≤ ((m₂ + r)! : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right m₂ r)
  have hmr_pos : 0 < ((m₂ + r)! : ℝ) := by linarith
  have hpoch_b : |(ascPochhammer ℝ m₂).eval b| / (m₂ ! : ℝ) ≤
      (2 : ℝ) ^ ⌈|b|⌉₊ * (2 : ℝ) ^ m₂ := by
    simpa using abs_ascPochhammer_div_factorial_le b m₂ 0
  have hd₂_pow : (|d₂| * |t|) ^ m₂ ≤ (|d₂| * |x|) ^ m₂ :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht_le (abs_nonneg d₂)) m₂
  have hd₃_pow : (|d₃| * |t|) ^ r ≤ (|d₃| * |x|) ^ r :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht_le (abs_nonneg d₃)) r
  rw [Real.norm_eq_abs, humbertPhi3Coeff_def, ascPochhammer_eval_one]
  simp only [abs_mul, abs_div, abs_pow, abs_of_pos hm_pos, abs_of_pos hr_pos, abs_of_pos hmr_pos]
  calc |(ascPochhammer ℝ m₂).eval b| / (((m₂ + r)! : ℝ) * ((m₂ ! : ℝ) * (r ! : ℝ))) *
        (|d₂| * |t|) ^ m₂ * (|d₃| * |t|) ^ r
      ≤ |(ascPochhammer ℝ m₂).eval b| / ((m₂ ! : ℝ) * ((m₂ ! : ℝ) * (r ! : ℝ))) *
          (|d₂| * |x|) ^ m₂ * (|d₃| * |x|) ^ r := by
        gcongr
    _ = (|(ascPochhammer ℝ m₂).eval b| / (m₂ ! : ℝ)) *
          ((|d₂| * |x|) ^ m₂ / (m₂ ! : ℝ)) * ((|d₃| * |x|) ^ r / (r ! : ℝ)) := by ring
    _ ≤ ((2 : ℝ) ^ ⌈|b|⌉₊ * (2 : ℝ) ^ m₂) *
          ((|d₂| * |x|) ^ m₂ / (m₂ ! : ℝ)) * ((|d₃| * |x|) ^ r / (r ! : ℝ)) := by
        gcongr
    _ = ((2 : ℝ) ^ ⌈|b|⌉₊ * ((2 * |d₂| * |x|) ^ m₂ / (m₂ ! : ℝ))) *
          ((|d₃| * |x|) ^ r / (r ! : ℝ)) := by
        simp only [mul_pow]; ring

/-- **Exponentially weighted antiderivative of `Φ₃` in terms of `Φ₃^(3)`**: for all
`a, b, d₂, d₃, x : ℝ`,
`∫ t in 0..x, exp (-a * t) * humbertPhi3 b 1 (d₂ * t) (d₃ * t) =`
`x * exp (-a * x) * lauricellaPhi3 ![1, b] 2 ![a * x, d₂ * x] (d₃ * x)`. -/
theorem integral_exp_mul_humbertPhi3_eq_lauricellaPhi3 (a b d₂ d₃ x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.exp (-(a * t)) * humbertPhi3 b 1 (d₂ * t) (d₃ * t) =
      x * Real.exp (-(a * x)) * lauricellaPhi3 ![1, b] 2 ![a * x, d₂ * x] (d₃ * x) := by
  have hexp_split (t : ℝ) :
      Real.exp (-(a * t)) * humbertPhi3 b 1 (d₂ * t) (d₃ * t) =
        Real.exp (-(a * x)) * (Real.exp (a * (x - t)) * humbertPhi3 b 1 (d₂ * t) (d₃ * t)) := by
    rw [← mul_assoc, ← Real.exp_add, show -(a * x) + a * (x - t) = -(a * t) by ring]
  simp_rw [hexp_split]
  rw [intervalIntegral.integral_const_mul,
    show x * Real.exp (-(a * x)) * lauricellaPhi3 ![1, b] 2 ![a * x, d₂ * x] (d₃ * x) =
      Real.exp (-(a * x)) * (x * lauricellaPhi3 ![1, b] 2 ![a * x, d₂ * x] (d₃ * x)) by ring]
  congr 1
  let F1 : ℕ → ℝ → ℝ := fun m₁ t ↦ (a * (x - t)) ^ m₁ / (m₁ ! : ℝ)
  let B1 : ℕ → ℝ := fun m₁ ↦ (|a| * |x|) ^ m₁ / (m₁ ! : ℝ)
  let F2 : ℕ → ℕ → ℝ → ℝ := fun m₂ r t ↦
    humbertPhi3Coeff b 1 m₂ r * (d₂ * t) ^ m₂ * (d₃ * t) ^ r
  let B2 : ℕ → ℕ → ℝ := fun m₂ r ↦
    ((2 : ℝ) ^ ⌈|b|⌉₊ * ((2 * |d₂| * |x|) ^ m₂ / (m₂ ! : ℝ))) *
      ((|d₃| * |x|) ^ r / (r ! : ℝ))
  have hF1_bound (m₁ : ℕ) (t : ℝ) (ht : t ∈ Ι (0 : ℝ) x) : ‖F1 m₁ t‖ ≤ B1 m₁ :=
    norm_pow_sub_div_factorial_le a x m₁ ht
  have hF2_bound (m₂ r : ℕ) (t : ℝ) (ht : t ∈ Ι (0 : ℝ) x) : ‖F2 m₂ r t‖ ≤ B2 m₂ r :=
    norm_humbertPhi3_term_le b d₂ d₃ x m₂ r ht
  have hB1_sum : Summable B1 := Real.summable_pow_div_factorial (|a| * |x|)
  have hB2_m_sum : Summable (fun m₂ : ℕ ↦
      (2 : ℝ) ^ ⌈|b|⌉₊ * ((2 * |d₂| * |x|) ^ m₂ / (m₂ ! : ℝ))) :=
    (Real.summable_pow_div_factorial (2 * |d₂| * |x|)).mul_left _
  have hB2_r_sum : Summable (fun r : ℕ ↦ (|d₃| * |x|) ^ r / (r ! : ℝ)) :=
    Real.summable_pow_div_factorial (|d₃| * |x|)
  have hB2_sum : Summable (fun p : ℕ × ℕ ↦ B2 p.1 p.2) :=
    hB2_m_sum.mul_of_nonneg hB2_r_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hB_triple : Summable (fun i : ℕ × ℕ × ℕ ↦ B1 i.1 * B2 i.2.1 i.2.2) :=
    hB1_sum.mul_of_nonneg hB2_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let F : ℕ × ℕ × ℕ → ℝ → ℝ := fun i t ↦ F1 i.1 t * F2 i.2.1 i.2.2 t
  let B : ℕ × ℕ × ℕ → ℝ := fun i ↦ B1 i.1 * B2 i.2.1 i.2.2
  have hF_cont (i : ℕ × ℕ × ℕ) : Continuous (F i) := by
    dsimp [F, F1, F2]; fun_prop
  have hF_bound (i : ℕ × ℕ × ℕ) (t : ℝ) (ht : t ∈ Ι (0 : ℝ) x) : ‖F i t‖ ≤ B i := by
    change ‖F1 i.1 t * F2 i.2.1 i.2.2 t‖ ≤ B1 i.1 * B2 i.2.1 i.2.2
    rw [norm_mul]
    exact mul_le_mul (hF1_bound i.1 t ht) (hF2_bound i.2.1 i.2.2 t ht)
      (norm_nonneg _) (by dsimp [B1]; positivity)
  have htsum_int := tsum_intervalIntegral_eq_of_le_const F B x hF_cont hF_bound hB_triple
  have hint_congr :
      ∫ t in (0 : ℝ)..x, Real.exp (a * (x - t)) * humbertPhi3 b 1 (d₂ * t) (d₃ * t) =
        ∫ t in (0 : ℝ)..x, ∑' i : ℕ × ℕ × ℕ, F i t := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    have hexp_t : Real.exp (a * (x - t)) = ∑' m₁ : ℕ, F1 m₁ t := by
      rw [Real.exp_eq_exp_ℝ]
      simpa only [F1, div_eq_inv_mul, smul_eq_mul] using
        (NormedSpace.expSeries_div_hasSum_exp (a * (x - t))).tsum_eq.symm
    have hF_sum : Summable (fun i : ℕ × ℕ × ℕ ↦ F i t) :=
      Summable.of_norm (hB_triple.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ hF_bound i t ht)
    have hF2_sum : Summable (fun p : ℕ × ℕ ↦ F2 p.1 p.2 t) :=
      Summable.of_norm (hB2_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun p ↦ hF2_bound p.1 p.2 t ht)
    rw [hF_sum.tsum_prod' (fun m₁ ↦ hF_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    have hinner (m₁ : ℕ) :
        ∑' p : ℕ × ℕ, F (m₁, p) t = F1 m₁ t * humbertPhi3 b 1 (d₂ * t) (d₃ * t) := by
      dsimp only [F]
      rw [tsum_mul_left,
        hF2_sum.tsum_prod' (fun m₂ ↦ hF2_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)),
        humbertPhi3_def]
    simp_rw [hinner, tsum_mul_right, ← hexp_t]
  rw [hint_congr, ← htsum_int]
  have hterm_int (m₁ m₂ r : ℕ) :
      ∫ t in (0 : ℝ)..x, F (m₁, m₂, r) t =
        x * (lauricellaPhi3Coeff ![1, b] 2 ![m₁, m₂] r *
          ((a * x) ^ m₁ * (d₂ * x) ^ m₂) * (d₃ * x) ^ r) :=
    integral_sub_pow_mul_humbertPhi3_term a b d₂ d₃ x m₁ m₂ r
  have hsum_int : Summable (fun i : ℕ × ℕ × ℕ ↦ ∫ t in (0 : ℝ)..x, F i t) :=
    (intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ ↦ B i)
      (fun i ↦ (hF_cont i).aestronglyMeasurable)
      (fun i ↦ ae_of_all _ (hF_bound i))
      (ae_of_all _ fun _ _ ↦ hB_triple)
      intervalIntegrable_const
      (ae_of_all _ fun t ht ↦
        (Summable.of_norm (hB_triple.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          fun i ↦ hF_bound i t ht)).hasSum)).summable
  rw [hsum_int.tsum_prod' (fun m₁ ↦ hsum_int.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  have hsum_int2 (m₁ : ℕ) :
      Summable (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..x, F (m₁, p) t) :=
    hsum_int.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [lauricellaPhi3_def, ← tsum_mul_left, ← (finTwoArrowEquiv ℕ).symm.tsum_eq]
  have hpair_sum :
      Summable (fun m : ℕ × ℕ ↦
        x * ∑' r : ℕ, lauricellaPhi3Coeff ![1, b] 2 ((finTwoArrowEquiv ℕ).symm m) r *
          (∏ i : Fin 2, (![a * x, d₂ * x] i) ^ ((finTwoArrowEquiv ℕ).symm m i)) *
            (d₃ * x) ^ r) := by
    have hcongr :
        (fun m : ℕ × ℕ ↦
          x * ∑' r : ℕ, lauricellaPhi3Coeff ![1, b] 2 ((finTwoArrowEquiv ℕ).symm m) r *
            (∏ i : Fin 2, (![a * x, d₂ * x] i) ^ ((finTwoArrowEquiv ℕ).symm m i)) *
              (d₃ * x) ^ r) =
        fun m : ℕ × ℕ ↦ ∑' r : ℕ, ∫ t in (0 : ℝ)..x, F (m.1, m.2, r) t := by
      ext ⟨m₁, m₂⟩
      rw [finTwoArrowEquiv_symm_apply, ← tsum_mul_left]
      exact tsum_congr fun r ↦ by
        rw [hterm_int m₁ m₂ r, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
    rw [hcongr]
    exact ((Equiv.prodAssoc ℕ ℕ ℕ).summable_iff.mpr hsum_int).prod
  rw [hpair_sum.tsum_prod' (fun m₁ ↦ hpair_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  refine tsum_congr fun m₁ ↦ ?_
  rw [(hsum_int2 m₁).tsum_prod'
    (fun m₂ ↦ (hsum_int2 m₁).comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  refine tsum_congr fun m₂ ↦ ?_
  rw [finTwoArrowEquiv_symm_apply, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  rw [hterm_int m₁ m₂ r, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl

private lemma gamma_add_nat_eq_ascPochhammer_mul {c : ℝ} (hc : 0 < c) (M : ℕ) :
    Real.Gamma (c + (M : ℝ)) = (ascPochhammer ℝ M).eval c * Real.Gamma c := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hpos : c + (M : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos, ih, ascPochhammer_succ_eval]
    ring

/-- **Termwise Laplace transform of `Φ₃^(n+1)`**: for `0 < c`, `b, d : Fin n → ℝ`, `w : ℝ`,
`0 < s`, and multi-index `(m, r) : (Fin n → ℕ) × ℕ`,
`∫ t in Ioi 0, exp (-s * t) * (t ^ (c - 1) / Γ(c) * lauricellaPhi3Coeff b c m r *`
`(∏ i, (d i * t) ^ m i) * (w * t) ^ r) =`
`s ^ (-c) * ((w / s) ^ r / r!) * ∏ i, ((b i)_{m i} / (m i)! * (d i / s) ^ m i)`. -/
theorem laplace_lauricellaPhi3_term {n : ℕ} (b d : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (w : ℝ)
    {s : ℝ} (hs : 0 < s) (m : Fin n → ℕ) (r : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(s * t)) *
        (t ^ (c - 1) / Real.Gamma c * lauricellaPhi3Coeff b c m r *
          (∏ i, (d i * t) ^ m i) * (w * t) ^ r) =
      s ^ (-c) * ((w / s) ^ r / (r ! : ℝ)) *
        ∏ i, ((ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i) := by
  let M : ℕ := (∑ i, m i) + r
  have hcM : 0 < c + (M : ℝ) := by positivity
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(s * t)) *
          (t ^ (c - 1) / Real.Gamma c * lauricellaPhi3Coeff b c m r *
            (∏ i, (d i * t) ^ m i) * (w * t) ^ r) =
      ∫ t in Set.Ioi (0 : ℝ),
        (lauricellaPhi3Coeff b c m r / Real.Gamma c * (∏ i, d i ^ m i) * w ^ r) *
          (t ^ (c + (M : ℝ) - 1) * Real.exp (-(s * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hprod_t : (∏ i, (d i * t) ^ m i) * (w * t) ^ r =
        (∏ i, d i ^ m i) * w ^ r * t ^ M := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      calc (∏ x, d x ^ m x) * (t ^ (∑ i, m i)) * (w ^ r * t ^ r)
          = (∏ x, d x ^ m x) * w ^ r * ((t ^ (∑ i, m i)) * t ^ r) := by ring
        _ = (∏ x, d x ^ m x) * w ^ r * t ^ M := by rw [← pow_add]
    have hrpow_t : t ^ (c - 1) * t ^ M = t ^ (c + (M : ℝ) - 1) := by
      rw [← Real.rpow_natCast t M, ← Real.rpow_add ht_pos,
        show c - 1 + (M : ℝ) = c + (M : ℝ) - 1 by ring]
    calc Real.exp (-(s * t)) *
          (t ^ (c - 1) / Real.Gamma c * lauricellaPhi3Coeff b c m r *
            (∏ i, (d i * t) ^ m i) * (w * t) ^ r)
        = (lauricellaPhi3Coeff b c m r / Real.Gamma c) *
            ((∏ i, (d i * t) ^ m i) * (w * t) ^ r) *
            (t ^ (c - 1) * Real.exp (-(s * t))) := by ring
      _ = (lauricellaPhi3Coeff b c m r / Real.Gamma c * (∏ i, d i ^ m i) * w ^ r) *
            ((t ^ (c - 1) * t ^ M) * Real.exp (-(s * t))) := by rw [hprod_t]; ring
      _ = _ := by rw [hrpow_t]
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hcM hs,
    gamma_add_nat_eq_ascPochhammer_mul hc M]
  have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hpoch_c_ne : (ascPochhammer ℝ M).eval c ≠ 0 := (ascPochhammer_pos M c hc).ne'
  have hs_rpow : (1 / s) ^ (c + (M : ℝ)) =
      s ^ (-c) * (∏ i, (s⁻¹) ^ m i) * (s⁻¹) ^ r := by
    have hsinv_pos : 0 < 1 / s := one_div_pos.mpr hs
    rw [Real.rpow_add hsinv_pos, one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
      Real.rpow_natCast, pow_add, Finset.prod_pow_eq_pow_sum]
    ring
  rw [hs_rpow]
  have hprod_rhs :
      ∏ i, ((ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i) =
        (∏ i, (ascPochhammer ℝ (m i)).eval (b i)) / (∏ i, ((m i)! : ℝ)) *
          (∏ i, d i ^ m i) * (∏ i, (s⁻¹) ^ m i) := by
    simp_rw [div_eq_mul_inv, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    ring
  rw [hprod_rhs, lauricellaPhi3Coeff_def, show (∑ i, m i) + r = M from rfl,
    div_eq_mul_inv w s, mul_pow]
  field_simp [hGc_ne, hpoch_c_ne]

private lemma neg_one_pow_mul_ringChoose_neg (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma summable_norm_one_sub_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n‖) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (binomialSeries ℝ (-b)).summable_norm_apply
    (Metric.eball_subset_eball
      (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).r_le hy_ball)
  refine h.congr fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  congr 1
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma tsum_prod_pi_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k ↦ ‖f i k‖)) :
    Summable (fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, f i (m i)‖) ∧
      (∑' m : Fin n → ℕ, ∏ i : Fin n, f i (m i)) = ∏ i : Fin n, ∑' k : ℕ, f i k := by
  induction n with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_, ?_⟩
    · exact False.elim (hm (Finset.mem_singleton.mpr (Subsingleton.elim m 0)))
    · rw [tsum_eq_single 0 (fun m hm ↦ False.elim (hm (Subsingleton.elim m 0)))]
      simp
  | succ n ih =>
    have ih' := ih (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    have hprod_eq (p : ℕ × (Fin n → ℕ)) :
        (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      dsimp [e]
      rw [Fin.prod_univ_succ]
      rfl
    have hnorm_sum :
        Summable (fun p : ℕ × (Fin n → ℕ) ↦ ‖f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)‖) := by
      refine ((hf 0).mul_of_nonneg ih'.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
        fun p ↦ ?_
      rw [norm_mul]
    have hsum_e : Summable (fun m : Fin (n + 1) → ℕ ↦ ‖∏ i : Fin (n + 1), f i (m i)‖) := by
      rw [← e.summable_iff]
      exact hnorm_sum.congr fun p ↦ by dsimp; rw [hprod_eq p]
    refine ⟨hsum_e, ?_⟩
    rw [← e.tsum_eq]
    have hcongr :
        (∑' p : ℕ × (Fin n → ℕ), ∏ i : Fin (n + 1), f i (e p i)) =
          ∑' p : ℕ × (Fin n → ℕ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      tsum_congr hprod_eq
    have hval_sum : Summable (fun p : ℕ × (Fin n → ℕ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
      hnorm_sum.of_norm
    rw [hcongr,
      hval_sum.tsum_prod' (fun k ↦ hval_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    simp_rw [tsum_mul_left, tsum_mul_right, ih'.2]
    rw [Fin.prod_univ_succ]

/-- **Summed Laplace transform of `Φ₃^(n+1)`**: for `0 < c`, `b, d : Fin n → ℝ`, `w : ℝ`, and
`0 < s` with `|d i| < s` for all `i : Fin n`, summing the termwise Laplace integrals over
`(m, r) : (Fin n → ℕ) × ℕ` yields `s ^ (-c) * exp (w / s) * ∏ i, (1 - d i / s) ^ (-b i)`. -/
theorem tsum_laplace_lauricellaPhi3 {n : ℕ} (b d : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (w : ℝ)
    {s : ℝ} (hs : 0 < s) (hd : ∀ i, |d i| < s) :
    (∑' m : Fin n → ℕ, ∑' r : ℕ,
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(s * t)) *
          (t ^ (c - 1) / Real.Gamma c * lauricellaPhi3Coeff b c m r *
            (∏ i, (d i * t) ^ m i) * (w * t) ^ r)) =
      s ^ (-c) * Real.exp (w / s) * ∏ i, (1 - d i / s) ^ (-b i) := by
  simp_rw [laplace_lauricellaPhi3_term b d hc w hs]
  have hexp_ws : ∑' r : ℕ, (w / s) ^ r / (r ! : ℝ) = Real.exp (w / s) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      (NormedSpace.expSeries_div_hasSum_exp (w / s)).tsum_eq
  have hinner (m : Fin n → ℕ) :
      (∑' r : ℕ, s ^ (-c) * ((w / s) ^ r / (r ! : ℝ)) *
        ∏ i, ((ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i)) =
      (s ^ (-c) * Real.exp (w / s)) *
        ∏ i, ((ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i) := by
    have hfactor :
        (fun r : ℕ ↦ s ^ (-c) * ((w / s) ^ r / (r ! : ℝ)) *
          ∏ i, ((ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i)) =
        fun r : ℕ ↦ (s ^ (-c) *
          ∏ i, ((ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i)) *
            ((w / s) ^ r / (r ! : ℝ)) := by
      ext r; ring
    rw [hfactor, tsum_mul_left, hexp_ws]; ring
  simp_rw [hinner, tsum_mul_left]
  congr 1
  have hds (i : Fin n) : |d i / s| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
    exact hd i
  rw [(tsum_prod_pi_fin
    (fun i k ↦ (ascPochhammer ℝ k).eval (b i) / (k ! : ℝ) * (d i / s) ^ k)
    (fun i ↦ summable_norm_one_sub_rpow_neg (b i) (hds i))).2]
  exact Finset.prod_congr rfl fun i _ ↦ (hasSum_one_sub_rpow_neg (b i) (hds i)).tsum_eq

end LauricellaCalculus

end Hypergeometric



