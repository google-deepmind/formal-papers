module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.VaughanIdentity
public import PaperLib.NumberTheory.MoebiusAsymptotics.Basic

import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import Mathlib.Data.Finset.NatDivisors

/-!
# Vaughan's Identity for the Möbius Function and Minor-Arc Exponential Sums

This module develops Vaughan's algebraic decomposition for the Möbius function $\mu$ and applies
it to obtain unconditional rational-approximation and minor-arc cancellation estimates for the
Möbius exponential sum $M(N; \alpha) = \sum_{1 \le n \le N} \mu(n)\,e(n\alpha)$:

1. **Vaughan's algebraic and summatory decomposition for $\mu$**: defines the Type I Vaughan
   convolution weight `ArithmeticFunction.moebiusVaughanA`, proves pointwise divisor-count and
   support bounds (`ArithmeticFunction.abs_moebiusVaughanA_le_card_divisors`,
   `ArithmeticFunction.moebiusVaughanA_eq_zero_of_gt`), establishes the algebraic ring identity
   `ArithmeticFunction.moebius_eq_vaughan_decomp_two` ($\mu = M_U + M_V - a^{\mu}_{U,V} * \mathbf{1}
   + b_V * R_U$), and derives the four-piece complex summatory decomposition
   `ArithmeticFunction.sum_Icc_moebius_mul_eq_vaughan`.
2. **Möbius exponential sum and basic API**: defines `CircleMethod.moebiusExpSum` together with
   unfolding, vanishing for $N < 1$, evaluation at $\alpha = 0$, $1$-periodicity, and continuity.
3. **Vaughan's rational-approximation estimate**: proves
   `CircleMethod.norm_moebiusExpSum_le_of_rat_approx` at $U = V = N^{1/3}$ via dyadic
   Cauchy--Schwarz dispersion for both Type I (using divisor mean-square bounds) and Type II
   (using $|\mu(r)| \le 1$) sums, giving the saving
   $O\bigl((1 + \log N)^4 (N q^{-1/2} + N^{5/6} + N^{1/2} q^{1/2})\bigr)$.
4. **Minor-arc cancellation and non-vacuity**: proves
   `CircleMethod.norm_moebiusExpSum_le_of_mem_minorArcs` on `CircleMethod.minorArcs Q K` and
   exhibits a concrete non-vacuity witness `CircleMethod.exists_mem_minorArcs_norm_moebiusExpSum_le`
   at $(N, Q, K, \alpha) = (2, 1, 3, 1/2)$.

## Main declarations

- `ArithmeticFunction.moebiusVaughanA`, `ArithmeticFunction.moebiusVaughanA_def`,
  `ArithmeticFunction.moebiusVaughanA_apply`,
  `ArithmeticFunction.abs_moebiusVaughanA_le_card_divisors`,
  `ArithmeticFunction.moebiusVaughanA_eq_zero_of_gt`: Type I Vaughan weight $M_U * M_V$ for $\mu$.
- `ArithmeticFunction.moebius_eq_vaughan_decomp_two`: two-parameter Vaughan algebraic identity for
  `moebius` in `ArithmeticFunction ℝ`.
- `ArithmeticFunction.moebiusSumZero`, `ArithmeticFunction.moebiusSumTruncTwo`,
  `ArithmeticFunction.moebiusSumTypeI`, `ArithmeticFunction.moebiusSumTypeII`,
  `ArithmeticFunction.sum_Icc_moebius_mul_eq_vaughan`: four-piece complex summatory Vaughan
  identity for $\mu$.
- `CircleMethod.moebiusExpSum`, `CircleMethod.moebiusExpSum_def`,
  `CircleMethod.moebiusExpSum_of_lt_one`, `CircleMethod.moebiusExpSum_zero_freq`,
  `CircleMethod.moebiusExpSum_periodic`, `CircleMethod.continuous_moebiusExpSum`: Möbius
  exponential sum and basic analytical properties.
- `CircleMethod.norm_moebiusExpSum_le_of_rat_approx`: rational-approximation estimate for
  `CircleMethod.moebiusExpSum`.
- `CircleMethod.norm_moebiusExpSum_le_of_mem_minorArcs`,
  `CircleMethod.exists_mem_minorArcs_norm_moebiusExpSum_le`: unconditional minor-arc cancellation
  and non-vacuity witness.

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

/-! ### Section 1: Vaughan's Identity for the Möbius Function -/

/-- Type I Vaughan convolution weight $a^{\mu}_{U,V} = M_U * M_V$ for the Möbius function. -/
noncomputable def moebiusVaughanA (U V : ℝ) : ArithmeticFunction ℝ :=
  moebiusTrunc U * moebiusTrunc V

/-- Definitional equality for `ArithmeticFunction.moebiusVaughanA`. -/
lemma moebiusVaughanA_def (U V : ℝ) :
    moebiusVaughanA U V = moebiusTrunc U * moebiusTrunc V := by
  rfl

/-- Antidiagonal divisor-sum formula for `ArithmeticFunction.moebiusVaughanA`. -/
@[simp, grind =]
lemma moebiusVaughanA_apply (U V : ℝ) (d : ℕ) :
    moebiusVaughanA U V d =
      ∑ x ∈ d.divisorsAntidiagonal, moebiusTrunc U x.1 * moebiusTrunc V x.2 := by
  rfl

private lemma abs_moebiusTrunc_le_one (V : ℝ) (n : ℕ) : |moebiusTrunc V n| ≤ 1 := by
  rw [moebiusTrunc_apply]
  split_ifs
  · exact_mod_cast abs_moebius_le_one
  · simp

/-- For all parameters $U, V \in \mathbb{R}$ and every $d \in \mathbb{N}$, the Type I Möbius
Vaughan weight satisfies $|a^{\mu}_{U,V}(d)| \le \tau(d)$. -/
theorem abs_moebiusVaughanA_le_card_divisors (U V : ℝ) (d : ℕ) :
    |moebiusVaughanA U V d| ≤ (d.divisors.card : ℝ) := by
  rw [moebiusVaughanA_apply]
  calc |∑ x ∈ d.divisorsAntidiagonal, moebiusTrunc U x.1 * moebiusTrunc V x.2|
      ≤ ∑ x ∈ d.divisorsAntidiagonal, |moebiusTrunc U x.1 * moebiusTrunc V x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ d.divisorsAntidiagonal, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [abs_mul]
        exact (mul_le_mul (abs_moebiusTrunc_le_one U x.1) (abs_moebiusTrunc_le_one V x.2)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = (d.divisorsAntidiagonal.card : ℝ) := by simp
    _ = (d.divisors.card : ℝ) := by rw [← Nat.map_div_left_divisors, Finset.card_map]

/-- When $U \ge 1$ and $V \ge 1$, the Type I Möbius Vaughan weight $a^{\mu}_{U,V}(d)$ vanishes for
every integer $d > U V$. -/
theorem moebiusVaughanA_eq_zero_of_gt {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) {d : ℕ}
    (hd : U * V < (d : ℝ)) : moebiusVaughanA U V d = 0 := by
  rw [moebiusVaughanA_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [moebiusTrunc_apply, moebiusTrunc_apply]
  split_ifs with hx1 hx2
  · exfalso
    have hm : x.1 ≤ ⌊U⌋₊ := Nat.le_floor hx1
    have hr : x.2 ≤ ⌊V⌋₊ := Nat.le_floor hx2
    have hmul_nat : d ≤ ⌊U⌋₊ * ⌊V⌋₊ := by
      rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1]
      exact Nat.mul_le_mul hm hr
    have hmul_real : (d : ℝ) ≤ U * V := calc
      (d : ℝ) ≤ ((⌊U⌋₊ * ⌊V⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hmul_nat
      _ = (⌊U⌋₊ : ℝ) * (⌊V⌋₊ : ℝ) := Nat.cast_mul _ _
      _ ≤ U * V := mul_le_mul (Nat.floor_le (zero_le_one.trans hU))
          (Nat.floor_le (zero_le_one.trans hV)) (Nat.cast_nonneg _) (zero_le_one.trans hU)
    linarith
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

/-- Vaughan's algebraic identity for the Möbius function in `ArithmeticFunction ℝ`:
$\mu = M_U + M_V - a^{\mu}_{U,V} * \mathbf{1} + b_V * R_U$ for all $U, V \in \mathbb{R}$. -/
theorem moebius_eq_vaughan_decomp_two (U V : ℝ) :
    (moebius : ArithmeticFunction ℝ) =
      moebiusTrunc U + moebiusTrunc V -
        moebiusVaughanA U V * (zeta : ArithmeticFunction ℝ) +
        vaughanWeightB V * moebiusRem U := by
  have hzm : (zeta : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ) = 1 :=
    coe_zeta_mul_coe_moebius
  simp only [moebiusVaughanA_def, vaughanWeightB_def, moebiusRem_def]
  linear_combination -((moebius : ArithmeticFunction ℝ) - moebiusTrunc U - moebiusTrunc V) * hzm

/-- Initial short-range piece $\sum_{1 \le n \le \min(N, U)} \mu(n) f(n)$ in Vaughan's
decomposition for $\mu$. -/
noncomputable def moebiusSumZero (U N : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, (moebius n : ℂ) * f n

/-- Definitional equality for `ArithmeticFunction.moebiusSumZero`. -/
lemma moebiusSumZero_def (U N : ℝ) (f : ℕ → ℂ) :
    moebiusSumZero U N f = ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, (moebius n : ℂ) * f n := by
  rfl

/-- `moebiusSumZero` vanishes on the zero sequence. -/
@[simp, grind =]
lemma moebiusSumZero_zero (U N : ℝ) : moebiusSumZero U N 0 = 0 := by
  simp [moebiusSumZero_def]

/-- Second short-range piece $\sum_{1 \le n \le \min(N, V)} \mu(n) f(n)$ in Vaughan's
decomposition for $\mu$. -/
noncomputable def moebiusSumTruncTwo (V N : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊min N V⌋₊, (moebius n : ℂ) * f n

/-- Definitional equality for `ArithmeticFunction.moebiusSumTruncTwo`. -/
lemma moebiusSumTruncTwo_def (V N : ℝ) (f : ℕ → ℂ) :
    moebiusSumTruncTwo V N f = ∑ n ∈ Finset.Icc 1 ⌊min N V⌋₊, (moebius n : ℂ) * f n := by
  rfl

/-- `moebiusSumTruncTwo` vanishes on the zero sequence. -/
@[simp, grind =]
lemma moebiusSumTruncTwo_zero (V N : ℝ) : moebiusSumTruncTwo V N 0 = 0 := by
  simp [moebiusSumTruncTwo_def]

/-- Type I progression piece
$\sum_{1 \le d \le U V} a^{\mu}_{U,V}(d) \sum_{1 \le k \le N / d} f(d k)$ in Vaughan's
decomposition for $\mu$. -/
noncomputable def moebiusSumTypeI (U V N : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 ⌊U * V⌋₊,
    (moebiusVaughanA U V d : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k)

/-- Definitional equality for `ArithmeticFunction.moebiusSumTypeI`. -/
lemma moebiusSumTypeI_def (U V N : ℝ) (f : ℕ → ℂ) :
    moebiusSumTypeI U V N f =
      ∑ d ∈ Finset.Icc 1 ⌊U * V⌋₊,
        (moebiusVaughanA U V d : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := by
  rfl

/-- `moebiusSumTypeI` vanishes on the zero sequence. -/
@[simp, grind =]
lemma moebiusSumTypeI_zero (U V N : ℝ) : moebiusSumTypeI U V N 0 = 0 := by
  simp [moebiusSumTypeI_def]

/-- Type II bilinear convolution piece
$\sum_{V < m \le N / U} b_V(m) \sum_{U < r \le N / m} \mu(r) f(m r)$ in Vaughan's
decomposition for $\mu$. -/
noncomputable def moebiusSumTypeII (U V N : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊,
    (vaughanWeightB V m : ℂ) * ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (moebius r : ℂ) * f (m * r)

/-- Definitional equality for `ArithmeticFunction.moebiusSumTypeII`. -/
lemma moebiusSumTypeII_def (U V N : ℝ) (f : ℕ → ℂ) :
    moebiusSumTypeII U V N f =
      ∑ m ∈ Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊,
        (vaughanWeightB V m : ℂ) *
          ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (moebius r : ℂ) * f (m * r) := by
  rfl

/-- `moebiusSumTypeII` vanishes on the zero sequence. -/
@[simp, grind =]
lemma moebiusSumTypeII_zero (U V N : ℝ) : moebiusSumTypeII U V N 0 = 0 := by
  simp [moebiusSumTypeII_def]

private lemma sum_Icc_sum_divisorsAntidiagonal {M : Type*} [AddCommMonoid M]
    {X : ℝ} (hX : 0 ≤ X) (g : ℕ → ℕ → M) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal, g x.1 x.2 =
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ k ∈ Finset.Icc 1 ⌊X / d⌋₊, g d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨⟨_, hnX⟩, hdk, hn0⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdk.symm ▸ hn0))
    have hdX : d ≤ ⌊X⌋₊ := (hdk ▸ Nat.le_mul_of_pos_right d hk0).trans hnX
    have hkX : k ≤ ⌊X / d⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀' (Nat.cast_pos.mpr hd0)).mpr ?_)
      calc (d : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast hdk
        _ ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr hnX
        _ ≤ X := Nat.floor_le hX
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdX⟩, Finset.mem_Icc.mpr ⟨hk0, hkX⟩⟩
  · rintro ⟨d, k⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, hk1, hkX⟩
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdkX : d * k ≤ ⌊X⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_mul]
      refine (le_div_iff₀' (Nat.cast_pos.mpr hd1)).mp ?_
      exact (Nat.cast_le.mpr hkX).trans (Nat.floor_le (div_nonneg hX (Nat.cast_nonneg d)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdkX⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hdk_pos⟩⟩
  · rintro ⟨n, d, k⟩ hp
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1]
  · rintro ⟨d, k⟩ _
    rfl
  · rintro ⟨n, d, k⟩ _
    rfl

private lemma sum_Icc_conv_mul_eq {N : ℝ} (hN : 0 ≤ N)
    (a b : ArithmeticFunction ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (((a * b) n : ℝ) : ℂ) * f n =
      ∑ d ∈ Finset.Icc 1 ⌊N⌋₊, (a d : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (b k : ℂ) * f (d * k) := by
  calc ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (((a * b) n : ℝ) : ℂ) * f n
      = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          ∑ x ∈ n.divisorsAntidiagonal, (a x.1 : ℂ) * ((b x.2 : ℂ) * f (x.1 * x.2)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Complex.ofReal_mul, mul_assoc, (Nat.mem_divisorsAntidiagonal.mp hx).1]
    _ = ∑ d ∈ Finset.Icc 1 ⌊N⌋₊,
          ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (a d : ℂ) * ((b k : ℂ) * f (d * k)) :=
        sum_Icc_sum_divisorsAntidiagonal hN (fun d k ↦ (a d : ℂ) * ((b k : ℂ) * f (d * k)))
    _ = ∑ d ∈ Finset.Icc 1 ⌊N⌋₊,
          (a d : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, (b k : ℂ) * f (d * k) := by
        refine Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm

private lemma Icc_one_floor_div_eq_empty_of_gt {N : ℝ} {d : ℕ} (hd : ⌊N⌋₊ < d) :
    Finset.Icc 1 ⌊N / d⌋₊ = ∅ := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hNd : N < (d : ℝ) := (Nat.lt_floor_add_one N).trans_le (by exact_mod_cast hd)
  have hdiv : N / (d : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hd0)).mpr hNd
  simp [Nat.floor_eq_zero.mpr hdiv]

private lemma sum_Icc_moebiusTrunc_mul_eq {U N : ℝ} (hU : 0 ≤ U) (hN : 0 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebiusTrunc U n : ℂ) * f n =
      ∑ n ∈ Finset.Icc 1 ⌊min N U⌋₊, (moebius n : ℂ) * f n := by
  have hsub : Finset.Icc 1 ⌊min N U⌋₊ ⊆ Finset.Icc 1 ⌊N⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (min_le_left N U))
  refine (Finset.sum_subset hsub fun n hn hnot ↦ ?_).symm.trans ?_
  · rw [Finset.mem_Icc] at hn hnot
    have hnN : (n : ℝ) ≤ N := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hN)
    have hnU : ¬ (n : ℝ) ≤ U := fun hle ↦ hnot ⟨hn.1, Nat.le_floor (le_min hnN hle)⟩
    rw [moebiusTrunc_apply, ite_eq_right hnU, Complex.ofReal_zero, zero_mul]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hnU : (n : ℝ) ≤ U :=
      (Nat.cast_le.mpr hn.2).trans ((Nat.floor_le (le_min hN hU)).trans (min_le_right N U))
    rw [moebiusTrunc_apply, ite_eq_left hnU, Complex.ofReal_intCast]

private lemma sum_Icc_moebiusVaughanA_zeta_mul_eq {U V N : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 0 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((moebiusVaughanA U V * (zeta : ArithmeticFunction ℝ)) n : ℂ) * f n =
      moebiusSumTypeI U V N f := by
  rw [sum_Icc_conv_mul_eq hN, moebiusSumTypeI_def]
  have hinner : ∀ d : ℕ,
      (∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, ((zeta : ArithmeticFunction ℝ) k : ℂ) * f (d * k)) =
        ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, f (d * k) := fun d ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rw [natCoe_apply, zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1),
        Nat.cast_one, Complex.ofReal_one, one_mul]
  simp_rw [hinner]
  rcases le_total ⌊N⌋₊ ⌊U * V⌋₊ with hle | hle
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_
    rw [Finset.mem_Icc] at hd hnot
    have hgt : ⌊N⌋₊ < d := lt_of_not_ge (fun h ↦ hnot ⟨hd.1, h⟩)
    rw [Icc_one_floor_div_eq_empty_of_gt hgt, Finset.sum_empty, mul_zero]
  · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun d hd hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hd hnot
    have hgt : ⌊U * V⌋₊ < d := lt_of_not_ge (fun h ↦ hnot ⟨hd.1, h⟩)
    have hUV : U * V < (d : ℝ) := (Nat.lt_floor_add_one (U * V)).trans_le (by exact_mod_cast hgt)
    rw [moebiusVaughanA_eq_zero_of_gt hU hV hUV, Complex.ofReal_zero, zero_mul]

private lemma sum_Icc_vaughanWeightB_moebiusRem_mul_eq {U V N : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 0 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((vaughanWeightB V * moebiusRem U) n : ℂ) * f n =
      moebiusSumTypeII U V N f := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hUfl : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hU)
  have hVfl : 1 ≤ ⌊V⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hV)
  rw [sum_Icc_conv_mul_eq hN, moebiusSumTypeII_def]
  have hinner : ∀ m : ℕ,
      (∑ r ∈ Finset.Icc 1 ⌊N / m⌋₊, (moebiusRem U r : ℂ) * f (m * r)) =
        ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (moebius r : ℂ) * f (m * r) := fun m ↦ by
    have hsub : Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊ ⊆ Finset.Icc 1 ⌊N / m⌋₊ := fun r hr ↦ by
      rw [Finset.mem_Ioc] at hr
      exact Finset.mem_Icc.mpr ⟨hUfl.trans hr.1.le, hr.2⟩
    refine (Finset.sum_subset hsub fun r hr hnot ↦ ?_).symm.trans ?_
    · rw [Finset.mem_Icc] at hr
      rw [Finset.mem_Ioc] at hnot
      have hrU : r ≤ ⌊U⌋₊ := le_of_not_gt (fun h ↦ hnot ⟨h, hr.2⟩)
      have hle : ¬ U < (r : ℝ) := not_lt.mpr ((Nat.cast_le.mpr hrU).trans (Nat.floor_le hU0))
      rw [moebiusRem_apply, ite_eq_right hle, Complex.ofReal_zero, zero_mul]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ioc] at hr
      have hgt : U < (r : ℝ) := (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast hr.1)
      rw [moebiusRem_apply, ite_eq_left hgt, Complex.ofReal_intCast]
  simp_rw [hinner]
  have houter : Finset.Ioc ⌊V⌋₊ ⌊N / U⌋₊ ⊆ Finset.Icc 1 ⌊N⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨hVfl.trans hm.1.le,
      hm.2.trans (Nat.floor_mono (div_le_self hN hU))⟩
  refine (Finset.sum_subset houter fun m hm hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hm
  rw [Finset.mem_Ioc] at hnot
  rcases le_or_gt m ⌊V⌋₊ with hmV | hmV
  · have hle : (m : ℝ) ≤ V := (Nat.cast_le.mpr hmV).trans (Nat.floor_le hV0)
    rw [vaughanWeightB_eq_zero_of_le hle, Complex.ofReal_zero, zero_mul]
  · have hmNU : ⌊N / U⌋₊ < m := lt_of_not_ge (fun h ↦ hnot ⟨hmV, h⟩)
    have hgt : N / U < (m : ℝ) :=
      (Nat.lt_floor_add_one (N / U)).trans_le (by exact_mod_cast hmNU)
    have hN_lt : N < (m : ℝ) * U := (div_lt_iff₀ (zero_lt_one.trans_le hU)).mp hgt
    have hNm_lt : N / (m : ℝ) < U := (div_lt_iff₀' (Nat.cast_pos.mpr hm.1)).mpr hN_lt
    have hfl_le : ⌊N / m⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono hNm_lt.le
    rw [Finset.Ioc_eq_empty_of_le hfl_le, Finset.sum_empty, mul_zero]

/-- Summatory Vaughan identity for the Möbius function: for $U \ge 1$, $V \ge 1$, $N \ge 1$, and
any complex sequence $f : \mathbb{N} \to \mathbb{C}$,
$\sum_{1 \le n \le N} \mu(n) f(n) =
S^{\mu}_0(U, N; f) + S^{\mu}_{0'}(V, N; f) - S^{\mu}_{\mathrm{I}}(U, V, N; f) +
S^{\mu}_{\mathrm{II}}(U, V, N; f)$. -/
theorem sum_Icc_moebius_mul_eq_vaughan {U V N : ℝ}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 1 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebius n : ℂ) * f n =
      moebiusSumZero U N f + moebiusSumTruncTwo V N f -
        moebiusSumTypeI U V N f + moebiusSumTypeII U V N f := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hdecomp := moebius_eq_vaughan_decomp_two U V
  calc ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebius n : ℂ) * f n
      = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          ((moebiusTrunc U n : ℂ) * f n + (moebiusTrunc V n : ℂ) * f n -
            ((moebiusVaughanA U V * (zeta : ArithmeticFunction ℝ)) n : ℂ) * f n +
            ((vaughanWeightB V * moebiusRem U) n : ℂ) * f n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hn := congr_arg (fun r : ℝ ↦ (r : ℂ)) (DFunLike.congr_fun hdecomp n)
        rw [intCoe_apply, Complex.ofReal_intCast] at hn
        rw [hn, add_apply, sub_apply, add_apply]
        push_cast
        ring
    _ = (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebiusTrunc U n : ℂ) * f n) +
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (moebiusTrunc V n : ℂ) * f n) -
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((moebiusVaughanA U V * (zeta : ArithmeticFunction ℝ)) n : ℂ) * f n) +
          (∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
            ((vaughanWeightB V * moebiusRem U) n : ℂ) * f n) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = moebiusSumZero U N f + moebiusSumTruncTwo V N f -
          moebiusSumTypeI U V N f + moebiusSumTypeII U V N f := by
        rw [sum_Icc_moebiusTrunc_mul_eq hU0 hN0, moebiusSumZero_def,
          sum_Icc_moebiusTrunc_mul_eq hV0 hN0, moebiusSumTruncTwo_def,
          sum_Icc_moebiusVaughanA_zeta_mul_eq hU hV hN0,
          sum_Icc_vaughanWeightB_moebiusRem_mul_eq hU hV hN0]

end ArithmeticFunction

namespace CircleMethod

/-! ### Section 2: Möbius Exponential Sum and Basic Properties -/

/-- Möbius exponential sum $M(N; \alpha) = \sum_{1 \le n \le N} \mu(n)\,e(n\alpha)$ weighted by
`ArithmeticFunction.moebius` against the standard $1$-periodic additive character
`CircleMethod.stdExp`. -/
noncomputable def moebiusExpSum (N α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)

/-- Definitional equality for `CircleMethod.moebiusExpSum`. -/
theorem moebiusExpSum_def (N α : ℝ) :
    moebiusExpSum N α =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.moebius n : ℂ) * stdExp (n * α) := by
  rfl

/-- When $N < 1$, the summation range of `CircleMethod.moebiusExpSum N α` is empty and the sum
vanishes. -/
@[simp, grind =]
theorem moebiusExpSum_of_lt_one {N : ℝ} (hN : N < 1) (α : ℝ) : moebiusExpSum N α = 0 := by
  rw [moebiusExpSum_def, Nat.floor_eq_zero.mpr hN]
  simp

/-- At frequency $\alpha = 0$, `CircleMethod.moebiusExpSum N 0` reduces to the Mertens sum
$\sum_{1 \le n \le N} \mu(n)$ in $\mathbb{C}$. -/
@[simp, grind =]
theorem moebiusExpSum_zero_freq (N : ℝ) :
    moebiusExpSum N 0 = (PaperLib.ArithmeticFunction.mertens N : ℂ) := by
  simp [moebiusExpSum_def, PaperLib.ArithmeticFunction.mertens_def]

/-- The Möbius exponential sum `CircleMethod.moebiusExpSum N` is $1$-periodic in $\alpha$. -/
theorem moebiusExpSum_periodic (N : ℝ) : Function.Periodic (moebiusExpSum N) 1 := by
  intro α
  simp only [moebiusExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + 1) = n * α + (n : ℤ) by push_cast; ring, stdExp_add_intCast]

/-- Continuity of `CircleMethod.moebiusExpSum N` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_moebiusExpSum (N : ℝ) : Continuous (moebiusExpSum N) := by
  rw [show moebiusExpSum N =
      fun α ↦ ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)
    from funext (moebiusExpSum_def N)]
  fun_prop

/-! ### Section 3: Elementary Power, Logarithmic, and Exponential-Sum Helpers -/

private noncomputable def moebiusMainTerm (N : ℝ) (q : ℕ) : ℝ :=
  N * (q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (5 / 6 : ℝ) + N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)

private lemma moebiusMainTerm_nonneg {N : ℝ} (hN : 0 ≤ N) (q : ℕ) :
    0 ≤ moebiusMainTerm N q := by
  dsimp only [moebiusMainTerm]
  positivity

private lemma half_lt_log_two_and_lt_one : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp1
  have hexp_neg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  rw [Real.exp_neg] at hexp_neg
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hexp_neg (mul_pos (two_pos : (0 : ℝ) < 2) hpos)
    have hcan : (Real.exp (1 / 2 : ℝ))⁻¹ * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
      field_simp [hpos.ne']
    linarith
  exact ⟨(Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_half, hlt1⟩

private lemma rpow_half_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [← Real.rpow_add hpos]
    norm_num

private lemma rpow_one_third_mul_self {N : ℝ} (hN : 0 < N) :
    N ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = N ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_add hN]
  norm_num

private lemma div_rpow_one_third {N : ℝ} (hN : 0 < N) :
    N / N ^ (1 / 3 : ℝ) = N ^ (2 / 3 : ℝ) := by
  refine (div_eq_iff (by positivity)).mpr ?_
  rw [← Real.rpow_add hN]
  norm_num

private lemma sq_div_rpow_one_third {N : ℝ} (hN : 0 < N) :
    N ^ 2 / N ^ (1 / 3 : ℝ) = N ^ (5 / 3 : ℝ) := by
  refine (div_eq_iff (by positivity)).mpr ?_
  rw [← Real.rpow_add hN, ← Real.rpow_natCast]
  norm_num

private lemma mul_rpow_two_thirds {N : ℝ} (hN : 0 < N) :
    N * N ^ (2 / 3 : ℝ) = N ^ (5 / 3 : ℝ) := by
  nth_rw 1 [← Real.rpow_one N]
  rw [← Real.rpow_add hN]
  norm_num

private lemma sq_sum_le_moebiusMainTerm_sq {N : ℝ} {q : ℕ} (hN : 0 < N) :
    N ^ 2 / (q : ℝ) + N ^ (5 / 3 : ℝ) + N * (q : ℝ) ≤ (moebiusMainTerm N q) ^ 2 := by
  dsimp only [moebiusMainTerm]
  set X₁ : ℝ := N * (q : ℝ) ^ (-(1 / 2 : ℝ))
  set X₂ : ℝ := N ^ (5 / 6 : ℝ)
  set X₃ : ℝ := N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
  have hX₁_nn : 0 ≤ X₁ := by positivity
  have hX₂_nn : 0 ≤ X₂ := by positivity
  have hX₃_nn : 0 ≤ X₃ := by positivity
  have hX₁_sq : X₁ ^ 2 = N ^ 2 / q := by
    dsimp [X₁]
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hX₂_sq : X₂ ^ 2 = N ^ (5 / 3 : ℝ) := by
    dsimp [X₂]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hX₃_sq : X₃ ^ 2 = N * q := by
    dsimp [X₃]
    rw [mul_pow, sq (N ^ (1 / 2 : ℝ)), sq ((q : ℝ) ^ (1 / 2 : ℝ)),
      rpow_half_mul_self hN.le, rpow_half_mul_self (Nat.cast_nonneg q)]
  rw [← hX₁_sq, ← hX₂_sq, ← hX₃_sq]
  nlinarith

private lemma norm_sum_Ioc_nat_stdExp_le_expSumCap (a b : ℕ) {Y : ℝ}
    (hY : 0 ≤ Y) (hab : (b : ℝ) - (a : ℝ) ≤ Y) (β : ℝ) :
    ‖∑ k ∈ Finset.Ioc a b, stdExp ((k : ℝ) * β)‖ ≤ Real.expSumCap Y β := by
  by_cases hle : a ≤ b
  · have hbij : ∑ k ∈ Finset.Ioc a b, stdExp ((k : ℝ) * β) =
        ∑ z ∈ Finset.Ioc (a : ℤ) (b : ℤ), stdExp ((z : ℝ) * β) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ioc] at hk ⊢; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro z hz
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · intro k _; simp
    rw [hbij]
    refine (norm_sum_Ioc_stdExp_le_expSumCap (Int.ofNat_le.mpr hle) β).trans ?_
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact Real.expSumCap_mono_left hab β
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
    exact Real.expSumCap_nonneg hY β

private lemma norm_sum_Icc_moebius_stdExp_le {X : ℝ} (hX : 0 ≤ X) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)‖ ≤ X := by
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ‖(ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, norm_stdExp, mul_one, Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ = (⌊X⌋₊ : ℝ) := by simp
    _ ≤ X := Nat.floor_le hX

/-! ### Section 4: Short-Range and Type I Estimates -/

private lemma norm_moebiusSumZero_stdExp_le {N α : ℝ} (hN : 2 ≤ N) :
    ‖ArithmeticFunction.moebiusSumZero (N ^ (1 / 3 : ℝ)) N (fun n ↦ stdExp (n * α))‖ ≤
      (1 + Real.log N) ^ 4 * N ^ (5 / 6 : ℝ) := by
  set U : ℝ := N ^ (1 / 3 : ℝ)
  have hN1 : 1 ≤ N := by linarith
  have hU0 : 0 ≤ U := by positivity
  have hUN : U ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hU_le56 : U ≤ N ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3 : ℝ) ≤ 5 / 6)
  have hL1 : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  have hL4 : 1 ≤ (1 + Real.log N) ^ 4 := one_le_pow₀ hL1
  rw [ArithmeticFunction.moebiusSumZero_def, min_eq_right hUN]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (ArithmeticFunction.moebius n : ℂ) * stdExp (n * α)‖
      ≤ U := norm_sum_Icc_moebius_stdExp_le hU0 α
    _ ≤ N ^ (5 / 6 : ℝ) := hU_le56
    _ ≤ (1 + Real.log N) ^ 4 * N ^ (5 / 6 : ℝ) := le_mul_of_one_le_left (by positivity) hL4

private lemma norm_moebiusSumTruncTwo_stdExp_le {N α : ℝ} (hN : 2 ≤ N) :
    ‖ArithmeticFunction.moebiusSumTruncTwo (N ^ (1 / 3 : ℝ)) N (fun n ↦ stdExp (n * α))‖ ≤
      (1 + Real.log N) ^ 4 * N ^ (5 / 6 : ℝ) := by
  simpa only [ArithmeticFunction.moebiusSumTruncTwo_def, ← ArithmeticFunction.moebiusSumZero_def]
    using norm_moebiusSumZero_stdExp_le (N := N) (α := α) hN

private lemma norm_dyadic_block_typeI_le {N α : ℝ} {q M : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hM_le : (M : ℝ) ≤ N ^ (2 / 3 : ℝ))
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (j : ℕ) :
    ∑ d ∈ Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1)),
        (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) ≤
      20 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q := by
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  set L : ℝ := 1 + Real.log N
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1]
  have hT_nn := moebiusMainTerm_nonneg hN_pos.le q
  by_cases hMj_lt : min M (2 ^ (j + 1) - 1) < 2 ^ j
  · rw [Finset.Icc_eq_empty_of_lt hMj_lt, Finset.sum_empty]
    positivity
  · push Not at hMj_lt
    set M_j : ℕ := min M (2 ^ (j + 1) - 1)
    set I_j : Finset ℕ := Finset.Icc (2 ^ j) M_j
    set D : ℝ := (2 : ℝ) ^ j
    have hD1 : 1 ≤ D := one_le_pow₀ one_le_two
    have hD_pos : 0 < D := by positivity
    have hMj_ge : 1 ≤ M_j := (Nat.one_le_two_pow).trans hMj_lt
    have hMj_le_M : M_j ≤ M := min_le_left _ _
    have hMj_le_2D : (M_j : ℝ) ≤ 2 * D := by
      have h1 : M_j ≤ 2 ^ (j + 1) - 1 := min_le_right _ _
      have h2 : (M_j : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h1.trans (Nat.sub_le _ 1)
      simpa [D, pow_succ', two_mul] using h2
    have hD_le_Mj : D ≤ (M_j : ℝ) := by dsimp [D]; exact_mod_cast hMj_lt
    have hMj_le_23 : (M_j : ℝ) ≤ N ^ (2 / 3 : ℝ) := (Nat.cast_le.mpr hMj_le_M).trans hM_le
    have hMj_le_N : (M_j : ℝ) ≤ N :=
      hMj_le_23.trans (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1))
    have hD_le_N : D ≤ N := hD_le_Mj.trans hMj_le_N
    set B : ℝ := ∑ d ∈ I_j, (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α)
    have hB_cs : B ^ 2 ≤
        (∑ d ∈ I_j, (d.divisors.card : ℝ) ^ 2) *
          ∑ d ∈ I_j, (Real.expSumCap (N / d) ((d : ℝ) * α)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq I_j
        (fun d ↦ (d.divisors.card : ℝ)) (fun d ↦ Real.expSumCap (N / d) ((d : ℝ) * α))
    have hfac1 : ∑ d ∈ I_j, (d.divisors.card : ℝ) ^ 2 ≤ 16 * D * L ^ 3 := by
      have hsub : I_j ⊆ Finset.Icc 1 ⌊2 * D⌋₊ := fun d hd ↦ by
        rw [Finset.mem_Icc] at hd
        refine Finset.mem_Icc.mpr ⟨(Nat.one_le_two_pow).trans hd.1, ?_⟩
        exact Nat.le_floor ((Nat.cast_le.mpr hd.2).trans hMj_le_2D)
      have h2D1 : 1 ≤ 2 * D := by linarith
      have hlog2D : 1 + Real.log (2 * D) ≤ 2 * L := by
        have h1 : Real.log (2 * D) ≤ Real.log 2 + Real.log N :=
          (Real.log_le_log (by positivity) (by linarith)).trans_eq
            (Real.log_mul two_ne_zero hN_pos.ne')
        dsimp [L]
        linarith [half_lt_log_two_and_lt_one.2, Real.log_nonneg hN1]
      have hlog2D_nn : 0 ≤ 1 + Real.log (2 * D) := add_nonneg zero_le_one (Real.log_nonneg h2D1)
      calc ∑ d ∈ I_j, (d.divisors.card : ℝ) ^ 2
          ≤ ∑ d ∈ Finset.Icc 1 ⌊2 * D⌋₊, (d.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
        _ ≤ (2 * D) * (1 + Real.log (2 * D)) ^ 3 :=
            ArithmeticFunction.sum_Icc_card_divisors_sq_le h2D1
        _ ≤ (2 * D) * (2 * L) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2D_nn hlog2D 3) (by positivity)
        _ = 16 * D * L ^ 3 := by ring
    have hfac2 : ∑ d ∈ I_j, (Real.expSumCap (N / d) ((d : ℝ) * α)) ^ 2 ≤
        (N / D) * (24 * L ^ 2 * (N / q + N ^ (2 / 3 : ℝ) + q)) := by
      have hsq_le : ∑ d ∈ I_j, (Real.expSumCap (N / d) ((d : ℝ) * α)) ^ 2 ≤
          (N / D) * ∑ d ∈ I_j, Real.expSumCap (N / d) ((d : ℝ) * α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd
        have hd_ge_D : D ≤ (d : ℝ) := by dsimp [D]; exact_mod_cast hd.1
        have hcap_nn : 0 ≤ Real.expSumCap (N / d) ((d : ℝ) * α) :=
          Real.expSumCap_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg d)) _
        have hcap_le : Real.expSumCap (N / d) ((d : ℝ) * α) ≤ N / D :=
          (Real.expSumCap_le_left _ _).trans
            (div_le_div_of_nonneg_left hN_pos.le hD_pos hd_ge_D)
        rw [sq, mul_comm (N / D)]
        exact mul_le_mul_of_nonneg_left hcap_le hcap_nn
      have hsub_Mj : I_j ⊆ Finset.Icc 1 M_j := fun d hd ↦ by
        rw [Finset.mem_Icc] at hd
        exact Finset.mem_Icc.mpr ⟨(Nat.one_le_two_pow).trans hd.1, hd.2⟩
      have hsum_sub : ∑ d ∈ I_j, Real.expSumCap (N / d) ((d : ℝ) * α) ≤
          ∑ d ∈ Finset.Icc 1 M_j, Real.expSumCap (N / d) ((d : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Mj
          fun d _ _ ↦ Real.expSumCap_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg d)) _
      have hdiv := sum_Icc_expSumCap_div_le hq hMj_ge hN1 hcop hα
      have hlogMj : 1 + Real.log M_j ≤ L := by
        dsimp [L]; linarith [Real.log_le_log (Nat.cast_pos.mpr hMj_ge) hMj_le_N]
      have hlogq : 1 + Real.log q ≤ L := by
        dsimp [L]; linarith [Real.log_le_log (Nat.cast_pos.mpr hq) hqN]
      have hlogMj_nn : 0 ≤ 1 + Real.log M_j :=
        add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hMj_ge))
      have hlogq_nn : 0 ≤ 1 + Real.log q :=
        add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hq))
      have hsum_bd : ∑ d ∈ Finset.Icc 1 M_j, Real.expSumCap (N / d) ((d : ℝ) * α) ≤
          24 * L ^ 2 * (N / q + N ^ (2 / 3 : ℝ) + q) := by
        have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        have hNq_nn : 0 ≤ N / (q : ℝ) := div_nonneg hN_pos.le hq_nn
        have h20 : 20 * N / (q : ℝ) ≤ 24 * (N / (q : ℝ)) := by
          rw [mul_div_assoc]; linarith
        have hlin : 20 * N / (q : ℝ) + 24 * (M_j : ℝ) + 14 * (q : ℝ) ≤
            24 * (N / q + N ^ (2 / 3 : ℝ) + q) := by
          linarith
        refine hdiv.trans ?_
        calc (20 * N / (q : ℝ) + 24 * (M_j : ℝ) + 14 * (q : ℝ)) *
              (1 + Real.log M_j) * (1 + Real.log q)
            ≤ (24 * (N / q + N ^ (2 / 3 : ℝ) + q)) * L * L := by gcongr
          _ = 24 * L ^ 2 * (N / q + N ^ (2 / 3 : ℝ) + q) := by ring
      exact hsq_le.trans (mul_le_mul_of_nonneg_left (hsum_sub.trans hsum_bd) (by positivity))
    have hB_sq_le : B ^ 2 ≤ (20 * L ^ 3 * moebiusMainTerm N q) ^ 2 := by
      have hprod : B ^ 2 ≤
          (16 * D * L ^ 3) * ((N / D) * (24 * L ^ 2 * (N / q + N ^ (2 / 3 : ℝ) + q))) :=
        hB_cs.trans (mul_le_mul hfac1 hfac2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      have hcancel : (16 * D * L ^ 3) *
            ((N / D) * (24 * L ^ 2 * (N / q + N ^ (2 / 3 : ℝ) + q))) =
          384 * L ^ 5 * (N ^ 2 / q + N ^ (5 / 3 : ℝ) + N * q) := by
        have hD_ne : D ≠ 0 := hD_pos.ne'
        have hmul_23 : N * N ^ (2 / 3 : ℝ) = N ^ (5 / 3 : ℝ) := mul_rpow_two_thirds hN_pos
        field_simp
        nlinarith
      rw [hcancel] at hprod
      have hL56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
      have hT_sq := sq_sum_le_moebiusMainTerm_sq (q := q) hN_pos
      have hsum_nn : 0 ≤ N ^ 2 / (q : ℝ) + N ^ (5 / 3 : ℝ) + N * (q : ℝ) := by positivity
      calc B ^ 2
          ≤ 384 * L ^ 5 * (N ^ 2 / q + N ^ (5 / 3 : ℝ) + N * q) := hprod
        _ ≤ 384 * L ^ 6 * (N ^ 2 / q + N ^ (5 / 3 : ℝ) + N * q) := by gcongr
        _ ≤ 384 * L ^ 6 * (moebiusMainTerm N q) ^ 2 := by gcongr
        _ ≤ 400 * L ^ 6 * (moebiusMainTerm N q) ^ 2 := by
            nlinarith [show 0 ≤ L ^ 6 * (moebiusMainTerm N q) ^ 2 by positivity]
        _ = (20 * L ^ 3 * moebiusMainTerm N q) ^ 2 := by ring
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Real.expSumCap_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg d)) _)
    have hRHS_nn : 0 ≤ 20 * L ^ 3 * moebiusMainTerm N q := by positivity
    nlinarith

private lemma norm_moebiusSumTypeI_stdExp_le {N α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖ArithmeticFunction.moebiusSumTypeI (N ^ (1 / 3 : ℝ)) (N ^ (1 / 3 : ℝ)) N
        (fun n ↦ stdExp (n * α))‖ ≤
      40 * (1 + Real.log N) ^ 4 * moebiusMainTerm N q := by
  set U : ℝ := N ^ (1 / 3 : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hN_gt1 : 1 < N := by linarith
  set M : ℕ := ⌊N ^ (2 / 3 : ℝ)⌋₊
  have hM_le : (M : ℝ) ≤ N ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hM_le_N : (M : ℝ) ≤ N := hM_le.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1))
  rw [ArithmeticFunction.moebiusSumTypeI_def, rpow_one_third_mul_self hN_pos]
  have htri :
      ‖∑ d ∈ Finset.Icc 1 M,
          (ArithmeticFunction.moebiusVaughanA U U d : ℂ) *
            ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, stdExp (((d * k : ℕ) : ℝ) * α)‖ ≤
        ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hIcc : Finset.Icc 1 ⌊N / d⌋₊ = Finset.Ioc 0 ⌊N / d⌋₊ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hrew : ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, stdExp (((d * k : ℕ) : ℝ) * α) =
        ∑ k ∈ Finset.Ioc 0 ⌊N / d⌋₊, stdExp ((k : ℝ) * ((d : ℝ) * α)) := by
      rw [hIcc]; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring_nf
    have hinner : ‖∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, stdExp (((d * k : ℕ) : ℝ) * α)‖ ≤
        Real.expSumCap (N / d) ((d : ℝ) * α) := by
      rw [hrew]
      refine norm_sum_Ioc_nat_stdExp_le_expSumCap 0 ⌊N / d⌋₊ (by positivity) ?_ _
      simpa using Nat.floor_le (div_nonneg hN_pos.le (Nat.cast_nonneg d))
    exact mul_le_mul (ArithmeticFunction.abs_moebiusVaughanA_le_card_divisors U U d) hinner
      (norm_nonneg _) (Nat.cast_nonneg _)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one.1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_gt1
  set J : ℕ := ⌊Real.log N / Real.log 2⌋₊ + 1
  have hN_lt_pow : N < (2 : ℝ) ^ J := by
    have hlt_J : Real.log N / Real.log 2 < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log N < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hmul := mul_lt_mul_of_pos_right hlt_J hlog2_pos
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp hlog_lt |>.trans_le' (by
      rw [Real.exp_log hN_pos])
  have hcov : Finset.Icc 1 M ⊆
      (Finset.range J).biUnion (fun j ↦ Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1))) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_biUnion]
    set j : ℕ := Nat.log 2 d
    have hj_lt : j < J := by
      have hpow_le : (2 : ℝ) ^ j ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hd_lt : (d : ℝ) < (2 : ℝ) ^ J :=
        ((Nat.cast_le.mpr hd.2).trans hM_le_N).trans_lt hN_lt_pow
      by_contra! hge
      have hpow_le' : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hge
      linarith
    refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Icc.mpr ⟨?_, le_min hd.2 ?_⟩⟩
    · exact Nat.pow_log_le_self 2 (by omega)
    · have hlt : d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
      omega
  have hJ_le : (J : ℝ) ≤ 2 * (1 + Real.log N) := by
    have hfl := Nat.floor_le (div_nonneg hlogN_pos.le hlog2_pos.le)
    have hdiv_le : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    dsimp [J]; push_cast; linarith
  have hT_nn := moebiusMainTerm_nonneg hN_pos.le q
  have hL1 : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  have hsum_biUnion :
      ∑ d ∈ (Finset.range J).biUnion (fun j ↦ Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1))),
          (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) ≤
        ∑ j ∈ Finset.range J,
          ∑ d ∈ Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1)),
            (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) := by
    classical
    induction Finset.range J using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      have hunion := Finset.sum_union_inter
        (s₁ := Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1)))
        (s₂ := s.biUnion fun k ↦ Finset.Icc (2 ^ k) (min M (2 ^ (k + 1) - 1)))
        (f := fun d ↦ (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α))
      have hinter : 0 ≤ ∑ d ∈ Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1)) ∩
            s.biUnion fun k ↦ Finset.Icc (2 ^ k) (min M (2 ^ (k + 1) - 1)),
          (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) :=
        Finset.sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Real.expSumCap_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg d)) _)
      linarith
  calc ‖∑ d ∈ Finset.Icc 1 M,
          (ArithmeticFunction.moebiusVaughanA U U d : ℂ) *
            ∑ k ∈ Finset.Icc 1 ⌊N / d⌋₊, stdExp (((d * k : ℕ) : ℝ) * α)‖
      ≤ ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) := htri
    _ ≤ ∑ d ∈ (Finset.range J).biUnion
            (fun j ↦ Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1))),
          (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun d _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Real.expSumCap_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg d)) _)
    _ ≤ ∑ j ∈ Finset.range J,
          ∑ d ∈ Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1)),
            (d.divisors.card : ℝ) * Real.expSumCap (N / d) ((d : ℝ) * α) := hsum_biUnion
    _ ≤ ∑ _j ∈ Finset.range J, (20 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q) :=
        Finset.sum_le_sum fun j _ ↦
          norm_dyadic_block_typeI_le hN hq hqN hM_le hcop hα j
    _ = (J : ℝ) * (20 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (1 + Real.log N)) * (20 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = 40 * (1 + Real.log N) ^ 4 * moebiusMainTerm N q := by ring

/-! ### Section 5: Type II Dyadic Cauchy--Schwarz Dispersion Estimates -/

private lemma sum_Icc_sum_Icc_mul_expSumCap_sub_le (R : ℕ) (f : ℕ → ℝ) {Y : ℝ}
    (hY : 0 ≤ Y) (α : ℝ) :
    ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc 1 R,
        f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
      (∑ r ∈ Finset.Icc 1 R, f r ^ 2) *
        (Y + 2 * ∑ h ∈ Finset.Icc 1 R, Real.expSumCap Y ((h : ℝ) * α)) := by
  set S : Finset ℕ := Finset.Icc 1 R
  have hrow : ∀ r₁ ∈ S,
      ∑ r₂ ∈ S, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α) := by
    intro r₁ hr₁
    rw [Finset.mem_Icc] at hr₁
    have hpart : S = Finset.Ico 1 r₁ ∪ ({r₁} ∪ Finset.Ioc r₁ R) := by
      ext r₂
      simp only [S, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Ioc]
      omega
    have hdisj₁ : Disjoint (Finset.Ico 1 r₁) ({r₁} ∪ Finset.Ioc r₁ R) := by
      rw [Finset.disjoint_left]
      intro r₂ ha hb
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at ha hb
      omega
    have hdisj₂ : Disjoint ({r₁} : Finset ℕ) (Finset.Ioc r₁ R) := by simp
    conv_lhs =>
      rw [hpart, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, Finset.sum_singleton]
    have hdiag : Real.expSumCap Y (((r₁ : ℝ) - (r₁ : ℝ)) * α) = Y := by simp
    have hleft : ∑ r₂ ∈ Finset.Ico 1 r₁, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α) := by
      have hbij : ∑ r₂ ∈ Finset.Ico 1 r₁, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) =
          ∑ h ∈ Finset.Icc 1 (r₁ - 1), Real.expSumCap Y ((h : ℝ) * α) := by
        refine Finset.sum_nbij (fun r₂ ↦ r₁ - r₂) ?_ ?_ ?_ ?_
        · intro r₂ hr₂; rw [Finset.mem_Ico] at hr₂; rw [Finset.mem_Icc]; omega
        · intro a ha b hb heq; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at heq; omega
        · intro h hh
          rw [Set.mem_image]
          rw [Finset.mem_coe, Finset.mem_Icc] at hh
          exact ⟨r₁ - h, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by omega⟩
        · intro r₂ hr₂; rw [Finset.mem_Ico] at hr₂; rw [Nat.cast_sub hr₂.2.le]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun h _ _ ↦ Real.expSumCap_nonneg hY _)
    have hright : ∑ r₂ ∈ Finset.Ioc r₁ R, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α) := by
      have hbij : ∑ r₂ ∈ Finset.Ioc r₁ R, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) =
          ∑ h ∈ Finset.Icc 1 (R - r₁), Real.expSumCap Y ((h : ℝ) * α) := by
        refine Finset.sum_nbij (fun r₂ ↦ r₂ - r₁) ?_ ?_ ?_ ?_
        · intro r₂ hr₂; rw [Finset.mem_Ioc] at hr₂; rw [Finset.mem_Icc]; omega
        · intro a ha b hb heq; rw [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp at heq; omega
        · intro h hh
          rw [Set.mem_image]
          rw [Finset.mem_coe, Finset.mem_Icc] at hh
          exact ⟨r₁ + h, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), by omega⟩
        · intro r₂ hr₂
          rw [Finset.mem_Ioc] at hr₂
          rw [show ((r₁ : ℝ) - (r₂ : ℝ)) * α = -((((r₂ - r₁ : ℕ) : ℝ)) * α) by
            rw [Nat.cast_sub hr₂.1.le]; ring, Real.expSumCap_neg_right]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun h _ _ ↦ Real.expSumCap_nonneg hY _)
    linarith
  have hamgm : ∑ r₁ ∈ S, ∑ r₂ ∈ S,
        f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
      ∑ r₁ ∈ S, f r₁ ^ 2 * ∑ r₂ ∈ S, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
    have hstep : ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) ≤
        ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          ((1 / 2 : ℝ) * f r₁ ^ 2 + (1 / 2 : ℝ) * f r₂ ^ 2) *
            Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
      refine Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum fun r₂ _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.expSumCap_nonneg hY _)
      nlinarith [sq_nonneg (f r₁ - f r₂)]
    have hsymm : ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          (1 / 2 : ℝ) * f r₂ ^ 2 * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) =
        ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          (1 / 2 : ℝ) * f r₁ ^ 2 * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [show ((r₁ : ℝ) - (r₂ : ℝ)) * α = -(((r₂ : ℝ) - (r₁ : ℝ)) * α) by ring,
        Real.expSumCap_neg_right]
    refine hstep.trans_eq ?_
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsymm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  calc ∑ r₁ ∈ S, ∑ r₂ ∈ S, f r₁ * f r₂ * Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α)
      ≤ ∑ r₁ ∈ S, f r₁ ^ 2 * ∑ r₂ ∈ S, Real.expSumCap Y (((r₁ : ℝ) - (r₂ : ℝ)) * α) := hamgm
    _ ≤ ∑ r₁ ∈ S, f r₁ ^ 2 * (Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α)) :=
        Finset.sum_le_sum fun r₁ hr₁ ↦ mul_le_mul_of_nonneg_left (hrow r₁ hr₁) (sq_nonneg _)
    _ = (∑ r ∈ S, f r ^ 2) * (Y + 2 * ∑ h ∈ S, Real.expSumCap Y ((h : ℝ) * α)) :=
        (Finset.sum_mul _ _ _).symm

private lemma sum_Ioc_norm_sq_inner_moebius_stdExp_le {U M M' N α : ℝ}
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN : 0 ≤ N) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
          (ArithmeticFunction.moebius r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 ≤
      (N / M) *
        (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊N / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) := by
  let μR : ℕ → ℝ := fun r ↦ (ArithmeticFunction.moebius r : ℝ)
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set J_r : Finset ℕ := Finset.Ioc ⌊U⌋₊ ⌊N / M⌋₊
  have hU_fl : 1 ≤ ⌊U⌋₊ := Nat.floor_pos.mpr hU
  have hfilt_eq : ∀ m ∈ I_m,
      Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊ = J_r.filter (fun r : ℕ ↦ m ≤ ⌊N / (r : ℝ)⌋₊) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm_gt : M < (m : ℝ) := (Nat.lt_floor_add_one M).trans_le (by exact_mod_cast hm.1)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    have hm_pos : (0 : ℝ) < m := hM_pos.trans hm_gt
    ext r
    simp only [J_r, Finset.mem_Ioc, Finset.mem_filter]
    constructor
    · rintro ⟨hrU, hrm⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (r : ℝ) * (m : ℝ) ≤ N :=
        (le_div_iff₀ hm_pos).mp
          ((Nat.cast_le.mpr hrm).trans (Nat.floor_le (div_nonneg hN hm_pos.le)))
      exact ⟨⟨hrU, hrm.trans (Nat.floor_mono (div_le_div_of_nonneg_left hN hM_pos hm_gt.le))⟩,
        Nat.le_floor ((le_div_iff₀ hr_pos).mpr (by linarith))⟩
    · rintro ⟨⟨hrU, _⟩, hm_le⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (hU_fl.trans hrU.le)
      have hmul : (m : ℝ) * (r : ℝ) ≤ N :=
        (le_div_iff₀ hr_pos).mp
          ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le (div_nonneg hN hr_pos.le)))
      exact ⟨hrU, Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by linarith))⟩
  have hsq_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrewrite :
      ∑ m ∈ I_m, ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (μR r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 =
        ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, μR r₁ * μR r₂ *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)),
            stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re := by
    have hterm : ∀ m ∈ I_m,
        ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (μR r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 =
          ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r,
            if m ≤ ⌊N / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊N / (r₂ : ℝ)⌋₊ then
              μR r₁ * μR r₂ * (stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re
            else 0 := by
      intro m hm
      rw [hfilt_eq m hm, hsq_re, Finset.sum_filter, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      by_cases h1 : m ≤ ⌊N / (r₁ : ℝ)⌋₊ <;> by_cases h2 : m ≤ ⌊N / (r₂ : ℝ)⌋₊
      · have hstar_real : star (μR r₂ : ℂ) = (μR r₂ : ℂ) := Complex.conj_ofReal _
        simp only [h1, h2, and_self, ↓reduceIte, star_mul', hstar_real, star_stdExp]
        have hexp :
            ((μR r₁ : ℂ) * stdExp (((m * r₁ : ℕ) : ℝ) * α)) *
              ((μR r₂ : ℂ) * stdExp (-(((m * r₂ : ℕ) : ℝ) * α))) =
            ((μR r₁ * μR r₂ : ℝ) : ℂ) * stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α)) := by
          calc ((μR r₁ : ℂ) * stdExp (((m * r₁ : ℕ) : ℝ) * α)) *
                ((μR r₂ : ℂ) * stdExp (-(((m * r₂ : ℕ) : ℝ) * α)))
              = ((μR r₁ * μR r₂ : ℝ) : ℂ) *
                  (stdExp (((m * r₁ : ℕ) : ℝ) * α) * stdExp (-(((m * r₂ : ℕ) : ℝ) * α))) := by
                push_cast; ring
            _ = ((μR r₁ * μR r₂ : ℝ) : ℂ) * stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α)) := by
                rw [← stdExp_add]; congr 2; push_cast; ring
        rw [hexp, Complex.re_ofReal_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt_m : I_m.filter (fun m : ℕ ↦ m ≤ ⌊N / (r₁ : ℝ)⌋₊ ∧ m ≤ ⌊N / (r₂ : ℝ)⌋₊) =
        Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)) := by
      ext m; simp only [I_m, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]; tauto
    rw [hfilt_m, ← Finset.mul_sum, ← Complex.re_sum]
  change ∑ m ∈ I_m,
    ‖∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊, (μR r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ^ 2 ≤ _
  rw [hrewrite]
  have h2M_nn : 0 ≤ 2 * M := by positivity
  have hinner_cap : ∀ r₁ ∈ J_r, ∀ r₂ ∈ J_r,
      |(∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)),
          stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re| ≤
        Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
    intro r₁ _ r₂ _
    set B : ℕ := min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)
    have hB_le : (B : ℝ) - (⌊M⌋₊ : ℝ) ≤ 2 * M := by
      have h1 : (B : ℝ) ≤ 2 * M :=
        (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.floor_mono hM'))).trans
          (Nat.floor_le h2M_nn)
      linarith [Nat.lt_floor_add_one M]
    exact (Complex.abs_re_le_norm _).trans
      (norm_sum_Ioc_nat_stdExp_le_expSumCap ⌊M⌋₊ B h2M_nn hB_le _)
  have hsub_J : J_r ⊆ Finset.Icc 1 ⌊N / M⌋₊ := fun r hr ↦
    Finset.mem_Icc.mpr ⟨hU_fl.trans (Finset.mem_Ioc.mp hr).1.le, (Finset.mem_Ioc.mp hr).2⟩
  have hμ_sq : ∑ r ∈ Finset.Icc 1 ⌊N / M⌋₊, |μR r| ^ 2 ≤ N / M := by
    calc ∑ r ∈ Finset.Icc 1 ⌊N / M⌋₊, |μR r| ^ 2
        ≤ ∑ _r ∈ Finset.Icc 1 ⌊N / M⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h1 : |μR r| ≤ 1 := by
            dsimp [μR]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          nlinarith [abs_nonneg (μR r)]
      _ = (⌊N / M⌋₊ : ℝ) := by simp
      _ ≤ N / M := Nat.floor_le (div_nonneg hN (zero_le_one.trans hM))
  have hRHS_nn :
      0 ≤ 2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊N / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α) :=
    add_nonneg h2M_nn
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Real.expSumCap_nonneg h2M_nn _))
  calc ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, μR r₁ * μR r₂ *
          (∑ m ∈ Finset.Ioc ⌊M⌋₊ (min ⌊M'⌋₊ (min ⌊N / (r₁ : ℝ)⌋₊ ⌊N / (r₂ : ℝ)⌋₊)),
            stdExp ((m : ℝ) * (((r₁ : ℝ) - (r₂ : ℝ)) * α))).re
      ≤ ∑ r₁ ∈ J_r, ∑ r₂ ∈ J_r, |μR r₁| * |μR r₂| *
          Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
        refine Finset.sum_le_sum fun r₁ hr₁ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦ ?_
        calc μR r₁ * μR r₂ * _
            ≤ |μR r₁ * μR r₂ * _| := le_abs_self _
          _ = |μR r₁| * |μR r₂| * |_| := by rw [abs_mul, abs_mul]
          _ ≤ |μR r₁| * |μR r₂| * Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) :=
              mul_le_mul_of_nonneg_left (hinner_cap r₁ hr₁ r₂ hr₂)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ ∑ r₁ ∈ Finset.Icc 1 ⌊N / M⌋₊, ∑ r₂ ∈ Finset.Icc 1 ⌊N / M⌋₊,
          |μR r₁| * |μR r₂| * Real.expSumCap (2 * M) (((r₁ : ℝ) - (r₂ : ℝ)) * α) := by
        refine (Finset.sum_le_sum fun r₁ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub_J
          fun r₂ _ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.expSumCap_nonneg h2M_nn _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun r₁ _ _ ↦
          Finset.sum_nonneg fun r₂ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Real.expSumCap_nonneg h2M_nn _)
    _ ≤ (∑ r ∈ Finset.Icc 1 ⌊N / M⌋₊, |μR r| ^ 2) *
          (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊N / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) :=
        sum_Icc_sum_Icc_mul_expSumCap_sub_le ⌊N / M⌋₊ (fun r ↦ |μR r|) h2M_nn α
    _ ≤ (N / M) *
          (2 * M + 2 * ∑ h ∈ Finset.Icc 1 ⌊N / M⌋₊, Real.expSumCap (2 * M) ((h : ℝ) * α)) :=
        mul_le_mul_of_nonneg_right hμ_sq hRHS_nn

private lemma sum_Ioc_vaughanWeightB_sq_le {V M M' N : ℝ}
    (hN : 2 ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N) (hM' : M' ≤ 2 * M) :
    ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2 ≤
      16 * M * (1 + Real.log N) ^ 3 := by
  have hM_fl : 1 ≤ ⌊M⌋₊ := Nat.floor_pos.mpr hM1
  have hsub : Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨hM_fl.trans hm.1.le, hm.2.trans (Nat.floor_mono hM')⟩
  have h2M_ge1 : 1 ≤ 2 * M := by linarith
  have hlog2M : 1 + Real.log (2 * M) ≤ 2 * (1 + Real.log N) := by
    have h1 : Real.log (2 * M) ≤ Real.log 2 + Real.log N :=
      (Real.log_le_log (by positivity) (by linarith)).trans_eq
        (Real.log_mul two_ne_zero (by positivity))
    linarith [half_lt_log_two_and_lt_one.2, Real.log_nonneg (by linarith : 1 ≤ N)]
  have hlog2M_nn : 0 ≤ 1 + Real.log (2 * M) :=
    add_nonneg zero_le_one (Real.log_nonneg h2M_ge1)
  calc ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (ArithmeticFunction.vaughanWeightB V m) ^ 2
      ≤ ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, ((m.divisors.card : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (ArithmeticFunction.abs_vaughanWeightB_le_card_divisors V m) 2
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ sq_nonneg _
    _ ≤ (2 * M) * (1 + Real.log (2 * M)) ^ 3 :=
        ArithmeticFunction.sum_Icc_card_divisors_sq_le h2M_ge1
    _ ≤ (2 * M) * (2 * (1 + Real.log N)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2M_nn hlog2M 3) (by positivity)
    _ = 16 * M * (1 + Real.log N) ^ 3 := by ring

private lemma norm_dyadic_block_typeII_le {N M α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hM_lo : N ^ (1 / 3 : ℝ) ≤ M) (hM_hi : M < N / N ^ (1 / 3 : ℝ)) :
    ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊min (2 * M) (N / N ^ (1 / 3 : ℝ))⌋₊,
        (ArithmeticFunction.vaughanWeightB (N ^ (1 / 3 : ℝ)) m : ℂ) *
          ∑ r ∈ Finset.Ioc ⌊N ^ (1 / 3 : ℝ)⌋₊ ⌊N / m⌋₊,
            (ArithmeticFunction.moebius r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)‖ ≤
      24 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q := by
  set U : ℝ := N ^ (1 / 3 : ℝ)
  set M' : ℝ := min (2 * M) (N / U)
  set L : ℝ := 1 + Real.log N
  set I_m : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊
  set S_m : ℕ → ℂ := fun m ↦ ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
    (ArithmeticFunction.moebius r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
  have hM1 : 1 ≤ M := hU1.trans hM_lo
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hM_23 : M ≤ N ^ (2 / 3 : ℝ) := (div_rpow_one_third hN_pos ▸ hM_hi).le
  have hMN : M ≤ N := hM_23.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1))
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set B : ℝ := ‖∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m : ℂ) * S_m m‖
  have hB_cs : B ^ 2 ≤
      (∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m) ^ 2) * ∑ m ∈ I_m, ‖S_m m‖ ^ 2 := by
    have htri : B ≤ ∑ m ∈ I_m, |ArithmeticFunction.vaughanWeightB U m| * ‖S_m m‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq I_m
      (fun m ↦ |ArithmeticFunction.vaughanWeightB U m|) (fun m ↦ ‖S_m m‖)
  have hfac1 : ∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m) ^ 2 ≤ 16 * M * L ^ 3 :=
    sum_Ioc_vaughanWeightB_sq_le hN hM1 hMN (min_le_left _ _)
  have hNM_gtU : U < N / M := by
    have hmul : M * U < N := (lt_div_iff₀ (zero_lt_one.trans_le hU1)).mp hM_hi
    exact (lt_div_iff₀ hM_pos).mpr (by linarith)
  have hNM_ge1 : 1 ≤ N / M := hU1.trans hNM_gtU.le
  set R : ℕ := ⌊N / M⌋₊
  have hR_pos : 1 ≤ R := Nat.floor_pos.mpr hNM_ge1
  have hR_le : (R : ℝ) ≤ N / M := Nat.floor_le (by positivity)
  have hcap_sum : 2 * M + 2 * ∑ h ∈ Finset.Icc 1 R, Real.expSumCap (2 * M) ((h : ℝ) * α) ≤
      24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L := by
    have hconst := sum_Icc_expSumCap_const_le hq hR_pos (by positivity : 0 ≤ 2 * M) hcop hα
    have hlogq : 1 + Real.log q ≤ L := by
      dsimp [L]; linarith [Real.log_le_log (Nat.cast_pos.mpr hq) hqN]
    have hstep : ∑ h ∈ Finset.Icc 1 R, Real.expSumCap (2 * M) ((h : ℝ) * α) ≤
        (3 * (N / M) / q + 1) * (4 * M + 4 * q * L) := by
      refine hconst.trans (mul_le_mul (by gcongr) ?_ (by positivity) (by positivity))
      nlinarith [hq_pos]
    have hexpand : 2 * M + 2 * ((3 * (N / M) / q + 1) * (4 * M + 4 * q * L)) =
        24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp; ring
    linarith
  have hfac2 : ∑ m ∈ I_m, ‖S_m m‖ ^ 2 ≤
      (N / M) * (24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L) :=
    (sum_Ioc_norm_sq_inner_moebius_stdExp_le hU1 hM1 (min_le_left _ _) hN_pos.le).trans
      (mul_le_mul_of_nonneg_left hcap_sum (by positivity))
  have hB_sq_544 : B ^ 2 ≤ 544 * L ^ 6 * (N ^ 2 / q + N ^ (5 / 3 : ℝ) + N * q) := by
    have hprod : B ^ 2 ≤
        (16 * M * L ^ 3) * ((N / M) * (24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L)) :=
      hB_cs.trans (mul_le_mul hfac1 hfac2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    have hsimp : (16 * M * L ^ 3) *
          ((N / M) * (24 * N / q + 24 * N * L / M + 10 * M + 8 * q * L)) =
        384 * L ^ 3 * (N ^ 2 / q) + 384 * L ^ 4 * (N ^ 2 / M) +
          160 * L ^ 3 * (N * M) + 128 * L ^ 4 * (N * q) := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp; ring
    rw [hsimp] at hprod
    have hL36 : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have hL46 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have hN2M : N ^ 2 / M ≤ N ^ (5 / 3 : ℝ) :=
      (div_le_div_of_nonneg_left (sq_nonneg N) (zero_lt_one.trans_le hU1) hM_lo).trans_eq
        (sq_div_rpow_one_third hN_pos)
    have hNM_53 : N * M ≤ N ^ (5 / 3 : ℝ) :=
      (mul_le_mul_of_nonneg_left hM_23 hN_pos.le).trans_eq (mul_rpow_two_thirds hN_pos)
    have h1 : 384 * L ^ 3 * (N ^ 2 / q) ≤ 384 * L ^ 6 * (N ^ 2 / q) := by gcongr
    have h2 : 384 * L ^ 4 * (N ^ 2 / M) ≤ 384 * L ^ 6 * N ^ (5 / 3 : ℝ) :=
      ((by gcongr : 384 * L ^ 4 * (N ^ 2 / M) ≤ 384 * L ^ 6 * (N ^ 2 / M))).trans (by gcongr)
    have h3 : 160 * L ^ 3 * (N * M) ≤ 160 * L ^ 6 * N ^ (5 / 3 : ℝ) :=
      ((by gcongr : 160 * L ^ 3 * (N * M) ≤ 160 * L ^ 6 * (N * M))).trans (by gcongr)
    have h4 : 128 * L ^ 4 * (N * q) ≤ 128 * L ^ 6 * (N * q) := by gcongr
    have hsplit : 384 * L ^ 6 * (N ^ 2 / (q : ℝ)) + 384 * L ^ 6 * N ^ (5 / 3 : ℝ) +
          160 * L ^ 6 * N ^ (5 / 3 : ℝ) + 128 * L ^ 6 * (N * (q : ℝ)) ≤
        544 * L ^ 6 * (N ^ 2 / (q : ℝ) + N ^ (5 / 3 : ℝ) + N * (q : ℝ)) := by
      have hnn1 : 0 ≤ L ^ 6 * (N ^ 2 / (q : ℝ)) := by positivity
      have hnn2 : 0 ≤ L ^ 6 * (N * (q : ℝ)) := by positivity
      linarith
    linarith
  have hT_nn := moebiusMainTerm_nonneg hN_pos.le q
  have hRHS_nn : 0 ≤ 24 * L ^ 3 * moebiusMainTerm N q := by positivity
  have hB_sq_le : B ^ 2 ≤ (24 * L ^ 3 * moebiusMainTerm N q) ^ 2 := by
    have hT_sq := sq_sum_le_moebiusMainTerm_sq (q := q) hN_pos
    calc B ^ 2
        ≤ 544 * L ^ 6 * (N ^ 2 / q + N ^ (5 / 3 : ℝ) + N * q) := hB_sq_544
      _ ≤ 544 * L ^ 6 * (moebiusMainTerm N q) ^ 2 := by gcongr
      _ ≤ 576 * L ^ 6 * (moebiusMainTerm N q) ^ 2 := by
          nlinarith [show 0 ≤ L ^ 6 * (moebiusMainTerm N q) ^ 2 by positivity]
      _ = (24 * L ^ 3 * moebiusMainTerm N q) ^ 2 := by ring
  nlinarith [norm_nonneg (∑ m ∈ I_m, (ArithmeticFunction.vaughanWeightB U m : ℂ) * S_m m)]

private lemma sum_Ioc_eq_sum_range_Ioc {E : Type*} [AddCommMonoid E]
    (a : ℕ → ℕ) (J : ℕ) (hmono : ∀ j < J, a j ≤ a (j + 1)) (g : ℕ → E) :
    ∑ m ∈ Finset.Ioc (a 0) (a J), g m =
      ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (a j) (a (j + 1)), g m := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h0J : a 0 ≤ a J := by
      clear ih
      induction J with
      | zero => exact le_rfl
      | succ k ihk => exact (ihk fun j hj ↦ hmono j (by omega)).trans (hmono k (by omega))
    rw [Finset.sum_range_succ, ← ih (fun j hj ↦ hmono j (by omega)),
      ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc h0J (hmono J (by omega))]

private lemma norm_moebiusSumTypeII_stdExp_le {N α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ N)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖ArithmeticFunction.moebiusSumTypeII (N ^ (1 / 3 : ℝ)) (N ^ (1 / 3 : ℝ)) N
        (fun n ↦ stdExp (n * α))‖ ≤
      24 * (1 + Real.log N) ^ 4 * moebiusMainTerm N q := by
  set U : ℝ := N ^ (1 / 3 : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN_gt1 : 1 < N := by linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two_and_lt_one.1
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_gt1
  set J : ℕ := ⌊Real.log N / (3 * Real.log 2)⌋₊ + 1
  set bnd : ℕ → ℕ := fun j ↦ ⌊min ((2 : ℝ) ^ j * U) (N / U)⌋₊
  have hmono : ∀ j < J, bnd j ≤ bnd (j + 1) := fun j _ ↦
    Nat.floor_mono (min_le_min_right _
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity)))
  have hbnd0 : bnd 0 = ⌊U⌋₊ := by
    have hU_lt_NU : U < N / U := by
      rw [div_rpow_one_third hN_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by norm_num)
    simp only [bnd, pow_zero, one_mul, min_eq_left hU_lt_NU.le]
  have hbndJ : bnd J = ⌊N / U⌋₊ := by
    have hlt_J : Real.log N / (3 * Real.log 2) < (J : ℝ) := by
      dsimp [J]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : (1 / 3 : ℝ) * Real.log N < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hmul := mul_lt_mul_of_pos_right hlt_J (mul_pos (by norm_num : (0 : ℝ) < 3) hlog2_pos)
      rw [div_mul_cancel₀ _ (mul_pos (by norm_num : (0 : ℝ) < 3) hlog2_pos).ne'] at hmul
      linarith
    have hrpow_lt : N ^ (1 / 3 : ℝ) < (2 : ℝ) ^ J := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      exact (Real.lt_log_iff_exp_lt (by positivity)).mp hlog_lt |>.trans_le' (by
        rw [mul_comm])
    have hNU_le : N / U ≤ (2 : ℝ) ^ J * U := by
      have hNU_eq : N / U = N ^ (1 / 3 : ℝ) * U := by
        rw [div_rpow_one_third hN_pos]; dsimp [U]; rw [← Real.rpow_add hN_pos]; norm_num
      rw [hNU_eq]
      exact mul_le_mul_of_nonneg_right hrpow_lt.le (by positivity)
    simp only [bnd, min_eq_right hNU_le]
  have hJ_le : (J : ℝ) ≤ 1 + Real.log N := by
    have hfl := Nat.floor_le (div_nonneg hlogN_pos.le (by positivity : 0 ≤ 3 * Real.log 2))
    have hdiv_le : Real.log N / (3 * Real.log 2) ≤ Real.log N :=
      div_le_self hlogN_pos.le (by linarith)
    dsimp [J]; push_cast; linarith
  have hT_nn := moebiusMainTerm_nonneg hN_pos.le q
  set F : ℕ → ℂ := fun m ↦ (ArithmeticFunction.vaughanWeightB U m : ℂ) *
    ∑ r ∈ Finset.Ioc ⌊U⌋₊ ⌊N / m⌋₊,
      (ArithmeticFunction.moebius r : ℂ) * stdExp (((m * r : ℕ) : ℝ) * α)
  have hsplit := sum_Ioc_eq_sum_range_Ioc bnd J hmono F
  rw [hbnd0, hbndJ] at hsplit
  rw [ArithmeticFunction.moebiusSumTypeII_def]
  change ‖∑ m ∈ Finset.Ioc ⌊U⌋₊ ⌊N / U⌋₊, F m‖ ≤ _
  rw [hsplit]
  have hblock : ∀ j ∈ Finset.range J,
      ‖∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖ ≤
        24 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q := by
    intro j _
    set M : ℝ := (2 : ℝ) ^ j * U
    by_cases hM_lt : M < N / U
    · have hbnd_j : bnd j = ⌊M⌋₊ := by simp only [bnd, M, min_eq_left hM_lt.le]
      have hbnd_succ : bnd (j + 1) = ⌊min (2 * M) (N / U)⌋₊ := by
        simp only [bnd, M, pow_succ', mul_assoc]
      have hM_lo : U ≤ M := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
      rw [hbnd_j, hbnd_succ]
      exact norm_dyadic_block_typeII_le hN hq hqN hcop hα hM_lo hM_lt
    · push Not at hM_lt
      have hM_succ : N / U ≤ (2 : ℝ) ^ (j + 1) * U :=
        hM_lt.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.le_succ j)) (by positivity))
      have heq : bnd j = bnd (j + 1) := by
        simp only [bnd, M] at hM_lt ⊢
        rw [min_eq_right hM_lt, min_eq_right hM_succ]
      rw [heq, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      positivity
  calc ‖∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖
      ≤ ∑ j ∈ Finset.range J, ‖∑ m ∈ Finset.Ioc (bnd j) (bnd (j + 1)), F m‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range J, (24 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q) :=
        Finset.sum_le_sum hblock
    _ = (J : ℝ) * (24 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + Real.log N) * (24 * (1 + Real.log N) ^ 3 * moebiusMainTerm N q) :=
        mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = 24 * (1 + Real.log N) ^ 4 * moebiusMainTerm N q := by ring

/-! ### Section 6: Rational Approximation, Minor-Arc Cancellation, and Non-Vacuity -/

/-- **Vaughan's Möbius Exponential Sum Estimate**: for $N \ge 2$, any integer $q \ge 1$ and
coprime integer $a \in \mathbb{Z}$, and any $\alpha \in \mathbb{R}$ satisfying
$|\alpha - a/q| \le q^{-2}$, the Möbius exponential sum satisfies
$\bigl|\sum_{1 \le n \le N} \mu(n)\,e(n\alpha)\bigr| \le
128\,(1 + \log N)^4\,(N q^{-1/2} + N^{5/6} + N^{1/2} q^{1/2})$. -/
theorem norm_moebiusExpSum_le_of_rat_approx {N α : ℝ} {q : ℕ} {a : ℤ}
    (hN : 2 ≤ N) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖moebiusExpSum N α‖ ≤
      128 * (1 + Real.log N) ^ 4 *
        (N * (q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (5 / 6 : ℝ) +
          N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
  have hN_pos : 0 < N := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hL1 : 1 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  have hL4 : 1 ≤ (1 + Real.log N) ^ 4 := one_le_pow₀ hL1
  have hpos1 : 0 ≤ (1 + Real.log N) ^ 4 * (N * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by positivity
  have hpos2 : 0 ≤ (1 + Real.log N) ^ 4 * N ^ (5 / 6 : ℝ) := by positivity
  have hpos3 : 0 ≤ (1 + Real.log N) ^ 4 * (N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
    positivity
  rcases lt_or_ge N (q : ℝ) with hNq | hqN
  · rw [moebiusExpSum_def]
    have htriv := norm_sum_Icc_moebius_stdExp_le hN_pos.le α
    have hN_le : N ≤ N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      calc N = N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) := (rpow_half_mul_self hN_pos.le).symm
        _ ≤ N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hNq.le (by norm_num))
              (by positivity)
    have hprod : N ≤ (N ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (1 + Real.log N) ^ 4 :=
      hN_le.trans (le_mul_of_one_le_right (by positivity) hL4)
    linarith
  · set U : ℝ := N ^ (1 / 3 : ℝ)
    have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
    set f : ℕ → ℂ := fun n ↦ stdExp (n * α)
    have hv := ArithmeticFunction.sum_Icc_moebius_mul_eq_vaughan hU1 hU1 hN1 f
    rw [moebiusExpSum_def]
    change ‖∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.moebius n : ℂ) * f n‖ ≤ _
    rw [hv]
    set z₀ : ℂ := ArithmeticFunction.moebiusSumZero U N f
    set z₁ : ℂ := ArithmeticFunction.moebiusSumTruncTwo U N f
    set z₂ : ℂ := ArithmeticFunction.moebiusSumTypeI U U N f
    set z₃ : ℂ := ArithmeticFunction.moebiusSumTypeII U U N f
    have htri : ‖z₀ + z₁ - z₂ + z₃‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ + ‖z₃‖ := by
      linarith [norm_add_le (z₀ + z₁ - z₂) z₃, norm_sub_le (z₀ + z₁) z₂, norm_add_le z₀ z₁]
    have h0 := norm_moebiusSumZero_stdExp_le (α := α) hN
    have h1 := norm_moebiusSumTruncTwo_stdExp_le (α := α) hN
    have hI := norm_moebiusSumTypeI_stdExp_le hN hq hqN hcop hα
    have hII := norm_moebiusSumTypeII_stdExp_le hN hq hqN hcop hα
    dsimp only [moebiusMainTerm] at hI hII
    linarith

/-- **Unconditional Minor-Arc Cancellation for the Möbius Exponential Sum**: for $N \ge 2$,
$Q \ge 1$, $K > 2Q$, and any frequency $\alpha \in \mathfrak{m}(Q, K)$ in
`CircleMethod.minorArcs Q K`,
$\bigl|\sum_{1 \le n \le N} \mu(n)\,e(n\alpha)\bigr| \le
128\,(1 + \log N)^4\,(N Q^{-1/2} + N^{5/6} + N^{1/2} K^{1/2})$. -/
theorem norm_moebiusExpSum_le_of_mem_minorArcs {N K α : ℝ} {Q : ℕ}
    (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hK : 2 * (Q : ℝ) < K) (hα : α ∈ minorArcs Q K) :
    ‖moebiusExpSum N α‖ ≤
      128 * (1 + Real.log N) ^ 4 *
        (N * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (5 / 6 : ℝ) +
          N ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) := by
  obtain ⟨q, a, hcop, hQq, hqK, happrox⟩ := exists_rat_approx_of_mem_minorArcs hQ hK hα
  have hq : 1 ≤ q := hQ.trans hQq.le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα_q : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hqK hq_pos.le
  have hrat := norm_moebiusExpSum_le_of_rat_approx hN hq hcop hα_q
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hqQ_rpow : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hQ_pos (Nat.cast_le.mpr hQq.le) (by norm_num)
  have hqK_rpow : (q : ℝ) ^ (1 / 2 : ℝ) ≤ K ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg q) hqK (by norm_num)
  have hN_nn : 0 ≤ N := by positivity
  have hL_nn : 0 ≤ 128 * (1 + Real.log N) ^ 4 := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    positivity
  refine hrat.trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
  gcongr

/-- Non-vacuity witness: the parameters $(N, Q, K, \alpha) = (2, 1, 3, 1/2)$ satisfy
$2 \le N$, $1 \le Q$, $2Q < K$, and $\alpha \in \mathfrak{m}(Q, K)$ with strictly positive Möbius
exponential sum modulus `0 < ‖moebiusExpSum N α‖`, realizing the minor-arc cancellation bound of
`CircleMethod.norm_moebiusExpSum_le_of_mem_minorArcs`. -/
theorem exists_mem_minorArcs_norm_moebiusExpSum_le :
    ∃ (N : ℝ) (Q : ℕ) (K α : ℝ),
      2 ≤ N ∧ 1 ≤ Q ∧ 2 * (Q : ℝ) < K ∧ α ∈ minorArcs Q K ∧
        0 < ‖moebiusExpSum N α‖ ∧
        ‖moebiusExpSum N α‖ ≤
          128 * (1 + Real.log N) ^ 4 *
            (N * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + N ^ (5 / 6 : ℝ) +
              N ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) := by
  have hmem : (1 / 2 : ℝ) ∈ minorArcs 1 3 := half_mem_minorArcs_one (by norm_num)
  have hhalf : stdExp (1 / 2 : ℝ) = -1 := by
    rw [stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I
      by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hval : moebiusExpSum 2 (1 / 2) = -2 := by
    rw [moebiusExpSum_def]
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    have hset : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hfl, hset, Finset.sum_pair (by decide), ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      show ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, stdExp_one]
    norm_num
  have hpos : 0 < ‖moebiusExpSum 2 (1 / 2)‖ := by
    rw [hval]
    norm_num
  exact ⟨2, 1, 3, 1 / 2, le_rfl, le_rfl, by norm_num, hmem, hpos,
    norm_moebiusExpSum_le_of_mem_minorArcs le_rfl le_rfl (by norm_num) hmem⟩

end CircleMethod
