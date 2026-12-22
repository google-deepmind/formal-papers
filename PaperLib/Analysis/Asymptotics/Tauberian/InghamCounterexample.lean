module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Real-Axis Sharpness Counterexample for Ingham's Tauberian Theorem

This module constructs a nonnegative strictly increasing sequence
`inghamCounterexample` ($R(n) = \mathrm{e}^{2\lfloor\sqrt{n}\rfloor} + 1 - 2^{-n}$) whose
real-axis Laplace series satisfies
$\sum_{n=0}^{\infty} R(n) \mathrm{e}^{-n y} \sim (1 - \mathrm{e}^{-2})\sqrt{\pi}\,
y^{-3/2} \mathrm{e}^{1/y}$ as $y \to 0^+$ along $(0, \infty)$, yet $R(n)$ does not satisfy
Ingham's asymptotic conclusion $R(n) \sim \frac{1 - \mathrm{e}^{-2}}{2} \mathrm{e}^{2\sqrt{n}}$
as $n \to \infty$. Thus the Stolz-sector hypothesis in Ingham's Tauberian theorem cannot be
weakened to real-axis convergence.

## Main declarations

- `Asymptotics.inghamCounterexample`, `Asymptotics.inghamCounterexample_def`: the staircase-plus-
  geometric counterexample $R(n) = \mathrm{e}^{2\lfloor\sqrt{n}\rfloor} + 1 - 2^{-n}$.
- `Asymptotics.inghamCounterexample_nonneg`, `Asymptotics.strictMono_inghamCounterexample`,
  `Asymptotics.monotone_inghamCounterexample`: nonnegativity and strict monotonicity.
- `Asymptotics.summable_inghamCounterexample_mul_pow`,
  `Asymptotics.not_summable_inghamCounterexample_mul_pow`: exact radius of convergence $1$.
- `Asymptotics.isEquivalent_tsum_inghamCounterexample_exp_neg`: real-axis Laplace asymptotic
  equivalence as $y \to 0^+$.
- `Asymptotics.not_isEquivalent_inghamCounterexample`: failure of Ingham's coefficient asymptotic.

## References

* Suverchla Arora, Meenakshi Rana, Shruti Sharma, Nilanjan Bag, *Colored Partitions and Minimal
  Excludants*, arXiv:2610.34155 (2026) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-- Real-axis sharpness counterexample for Ingham's Tauberian theorem:
$R(n) = \mathrm{e}^{2\lfloor\sqrt{n}\rfloor} + (1 - 2^{-n})$. -/
@[expose] public noncomputable def inghamCounterexample (n : ℕ) : ℝ :=
  Real.exp (2 * (Nat.sqrt n : ℝ)) + (1 - (1 / 2 : ℝ) ^ n)

/-- Definitional unfolding of `inghamCounterexample`. -/
public lemma inghamCounterexample_def (n : ℕ) :
    inghamCounterexample n = Real.exp (2 * (Nat.sqrt n : ℝ)) + (1 - (1 / 2 : ℝ) ^ n) :=
  rfl

private lemma one_le_inghamCounterexample (n : ℕ) : 1 ≤ inghamCounterexample n := by
  rw [inghamCounterexample_def]
  have hexp : 1 ≤ Real.exp (2 * (Nat.sqrt n : ℝ)) := Real.one_le_exp (by positivity)
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Nonnegativity of `inghamCounterexample`. -/
public lemma inghamCounterexample_nonneg (n : ℕ) : 0 ≤ inghamCounterexample n :=
  le_trans zero_le_one (one_le_inghamCounterexample n)

/-- Strict monotonicity of `inghamCounterexample`. -/
public lemma strictMono_inghamCounterexample : StrictMono inghamCounterexample := by
  intro m n hmn
  rw [inghamCounterexample_def, inghamCounterexample_def]
  have hsq : Real.exp (2 * (Nat.sqrt m : ℝ)) ≤ Real.exp (2 * (Nat.sqrt n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.sqrt_le_sqrt hmn.le)) (by norm_num))
  have hpow : (1 / 2 : ℝ) ^ n < (1 / 2 : ℝ) ^ m :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn
  linarith

/-- Monotonicity of `inghamCounterexample`. -/
public lemma monotone_inghamCounterexample : Monotone inghamCounterexample :=
  strictMono_inghamCounterexample.monotone

/-- Summability of $\sum_{n=0}^{\infty} R(n) r^n$ for every $r \in \mathbb{R}$ with $|r| < 1$. -/
public lemma summable_inghamCounterexample_mul_pow {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ ↦ inghamCounterexample n * r ^ n := by
  by_cases hr0 : r = 0
  · subst hr0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [hn]
  have hr_abs_pos : 0 < |r| := abs_pos.mpr hr0
  let c : ℝ := (1 + |r|) / 2
  have hc_gt : |r| < c := by dsimp only [c]; linarith
  have hc_lt : c < 1 := by dsimp only [c]; linarith
  have hc_pos : 0 < c := lt_trans hr_abs_pos hc_gt
  let a : ℝ := -Real.log (|r| / c)
  have ha_pos : 0 < a := by
    dsimp only [a]
    rw [neg_pos]
    exact Real.log_neg (div_pos hr_abs_pos hc_pos) ((div_lt_one hc_pos).mpr hc_gt)
  have h_norm_le : ∀ n : ℕ, ‖inghamCounterexample n * r ^ n‖ ≤
      (Real.exp (1 / a) + 1) * c ^ n := fun n ↦ by
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      have h1 : ((Nat.sqrt n : ℝ) ^ 2) ≤ n := by exact_mod_cast Nat.sqrt_le' n
      exact Real.le_sqrt_of_sq_le h1
    have h_quad : 2 * (Nat.sqrt n : ℝ) - a * n ≤ 1 / a := by
      have hsq : 0 ≤ a * (Real.sqrt n - 1 / a) ^ 2 := mul_nonneg ha_pos.le (sq_nonneg _)
      have h_id : 2 * Real.sqrt n - a * n = 1 / a - a * (Real.sqrt n - 1 / a) ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
        field_simp [ha_pos.ne']; ring
      nlinarith [hsqrt_le]
    have h_rc : |r| ^ n = Real.exp (-a * n) * c ^ n := by
      have hrc : |r| = Real.exp (-a) * c := by
        dsimp only [a]
        rw [neg_neg, Real.exp_log (div_pos hr_abs_pos hc_pos), div_mul_cancel₀ _ hc_pos.ne']
      rw [hrc, mul_pow, ← Real.exp_natCast_mul]
      congr 2; ring
    have h_exp_bd : Real.exp (2 * (Nat.sqrt n : ℝ)) * |r| ^ n ≤ Real.exp (1 / a) * c ^ n := by
      rw [h_rc, ← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hc_pos.le n)
      linarith
    have h_geom_bd : (1 - (1 / 2 : ℝ) ^ n) * |r| ^ n ≤ 1 * c ^ n := by
      have h1 : 1 - (1 / 2 : ℝ) ^ n ≤ 1 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg r) hc_gt.le n)
        (pow_nonneg (abs_nonneg r) n) zero_le_one
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inghamCounterexample_nonneg n), abs_pow,
      inghamCounterexample_def, add_mul]
    linarith
  exact ((summable_geometric_of_lt_one hc_pos.le hc_lt).mul_left
    (Real.exp (1 / a) + 1)).of_norm_bounded h_norm_le

/-- Divergence of $\sum_{n=0}^{\infty} R(n) r^n$ whenever $|r| \ge 1$. -/
public lemma not_summable_inghamCounterexample_mul_pow {r : ℝ} (hr : 1 ≤ |r|) :
    ¬ Summable fun n : ℕ ↦ inghamCounterexample n * r ^ n := by
  intro hsum
  have hlim := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hbd := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (inghamCounterexample_nonneg N),
    abs_pow] at hbd
  have h1 : 1 ≤ inghamCounterexample N := one_le_inghamCounterexample N
  have h2 : 1 ≤ |r| ^ N := one_le_pow₀ hr
  nlinarith

private lemma sum_Ico_exp_neg_telescope {y : ℝ} (A d : ℕ) :
    ∑ n ∈ Finset.Ico A (A + d), (Real.exp (-(n : ℝ) * y) - Real.exp (-((n + 1 : ℕ) : ℝ) * y)) =
      Real.exp (-(A : ℝ) * y) - Real.exp (-((A + d : ℕ) : ℝ) * y) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : A ≤ A + k), ih]
    ring

private lemma block_sum_fin_part (y : ℝ) (K : ℕ) :
    (1 - Real.exp (-y)) * ∑ n ∈ Finset.range (K ^ 2),
        Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y) =
      ∑ k ∈ Finset.range K, Real.exp (2 * (k : ℝ)) *
        (Real.exp (-((k : ℝ) ^ 2) * y) - Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) * y)) := by
  induction K with
  | zero => simp
  | succ m ih =>
    have h_eq : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    rw [Finset.sum_range_succ, ← ih, h_eq, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (m ^ 2))
        (by omega : m ^ 2 ≤ m ^ 2 + (2 * m + 1)), mul_add]
    congr 1
    have h_sqrt_congr : ∑ n ∈ Finset.Ico (m ^ 2) (m ^ 2 + (2 * m + 1)),
          Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y) =
        Real.exp (2 * (m : ℝ)) * ∑ n ∈ Finset.Ico (m ^ 2) (m ^ 2 + (2 * m + 1)),
          Real.exp (-(n : ℝ) * y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hs_ge : m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith [hn.1])
      have hs_lt : Nat.sqrt n < m + 1 := Nat.sqrt_lt'.mpr (by nlinarith [hn.2])
      rw [show Nat.sqrt n = m by omega]
    rw [h_sqrt_congr, mul_left_comm, Finset.mul_sum]
    have h_tel : ∑ n ∈ Finset.Ico (m ^ 2) (m ^ 2 + (2 * m + 1)),
          (1 - Real.exp (-y)) * Real.exp (-(n : ℝ) * y) =
        Real.exp (-((m : ℝ) ^ 2) * y) - Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * y) := by
      have h_term_eq : ∀ n : ℕ, (1 - Real.exp (-y)) * Real.exp (-(n : ℝ) * y) =
          Real.exp (-(n : ℝ) * y) - Real.exp (-((n + 1 : ℕ) : ℝ) * y) := fun n ↦ by
        rw [sub_mul, one_mul, ← Real.exp_add]
        congr 2; push_cast; ring
      simp_rw [h_term_eq]
      rw [sum_Ico_exp_neg_telescope (m ^ 2) (2 * m + 1)]
      push_cast; congr 2; ring_nf
    rw [h_tel]

private lemma block_sum_alg_identity (y : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), Real.exp (2 * (k : ℝ)) *
        (Real.exp (-((k : ℝ) ^ 2) * y) - Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2) * y)) =
      Real.exp (-2) + (1 - Real.exp (-2)) *
        ∑ k ∈ Finset.range (K + 1), Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) -
        Real.exp (2 * (K : ℝ) - (((K + 1 : ℕ) : ℝ) ^ 2) * y) := by
  induction K with
  | zero => simp
  | succ m ih =>
    have h_rhs : ∑ k ∈ Finset.range (m + 1 + 1), Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) =
        ∑ k ∈ Finset.range (m + 1), Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) +
          Real.exp (2 * ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) ^ 2 * y) :=
      Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, ih, h_rhs]
    have h_e1 : Real.exp (2 * ((m + 1 : ℕ) : ℝ)) * Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * y) =
        Real.exp (2 * ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) ^ 2 * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_e2 : Real.exp (2 * (m : ℝ) - (((m + 1 : ℕ) : ℝ) ^ 2) * y) =
        Real.exp (-2) * Real.exp (2 * ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) ^ 2 * y) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h_e3 : Real.exp (2 * ((m + 1 : ℕ) : ℝ)) *
          Real.exp (-(((m + 1 + 1 : ℕ) : ℝ) ^ 2) * y) =
        Real.exp (2 * ((m + 1 : ℕ) : ℝ) - (((m + 1 + 1 : ℕ) : ℝ) ^ 2) * y) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [mul_sub, h_e1, h_e3, h_e2]; ring

private lemma block_sum_identity {y : ℝ} (hy : 0 < y) :
    (Summable fun n : ℕ ↦ Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y)) ∧
      (Summable fun k : ℕ ↦ Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y)) ∧
      (1 - Real.exp (-y)) *
          (∑' n : ℕ, Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y)) =
        Real.exp (-2) + (1 - Real.exp (-2)) *
          ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) := by
  have hsum_n : Summable fun n : ℕ ↦
      Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y) := by
    have hmem : |Real.exp (-y)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have hs := summable_inghamCounterexample_mul_pow hmem
    refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [← Real.exp_natCast_mul, show (n : ℝ) * -y = -(n : ℝ) * y by ring, inghamCounterexample_def]
    have hpow : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n :=
      sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    nlinarith [Real.exp_pos (-(n : ℝ) * y)]
  have hsum_k : Summable fun k : ℕ ↦ Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) := by
    have h_inj : Function.Injective (fun k : ℕ ↦ k * k) := fun a b h ↦ by
      nlinarith
    have hc := hsum_n.comp_injective h_inj
    refine hc.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.sqrt_eq, ← Real.exp_add]
    congr 1; push_cast; ring
  have h_lhs_lim : Tendsto (fun K : ℕ ↦ (1 - Real.exp (-y)) * ∑ n ∈ Finset.range ((K + 1) ^ 2),
      Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y)) atTop
      (𝓝 ((1 - Real.exp (-y)) *
        ∑' n : ℕ, Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y))) := by
    have h_subseq : Tendsto (fun K : ℕ ↦ (K + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_add_atTop_nat 1)
    exact (hsum_n.hasSum.tendsto_sum_nat.comp h_subseq).const_mul (1 - Real.exp (-y))
  have h_rhs_lim : Tendsto (fun K : ℕ ↦
      Real.exp (-2) + (1 - Real.exp (-2)) *
        ∑ k ∈ Finset.range (K + 1), Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) -
        Real.exp (2 * (K : ℝ) - (((K + 1 : ℕ) : ℝ) ^ 2) * y)) atTop
      (𝓝 (Real.exp (-2) + (1 - Real.exp (-2)) *
        ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y))) := by
    have h1 := ((hsum_k.hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).const_mul
      (1 - Real.exp (-2))).const_add (Real.exp (-2))
    have h2 : Tendsto (fun K : ℕ ↦ Real.exp (2 * (K : ℝ) - (((K + 1 : ℕ) : ℝ) ^ 2) * y))
        atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun K : ℕ ↦ -(K : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
        (Real.tendsto_exp_atBot.comp hexp_lim)
      rcases exists_nat_gt (3 / y) with ⟨K₀, hK₀⟩
      refine eventually_atTop.mpr ⟨K₀, fun K hK ↦ Real.exp_le_exp.mpr ?_⟩
      have hKy : 3 ≤ (K : ℝ) * y := by
        have : 3 / y < (K : ℝ) := lt_of_lt_of_le hK₀ (Nat.cast_le.mpr hK)
        linarith [(div_lt_iff₀ hy).mp this]
      have hK_sq : (K : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg K) (by exact_mod_cast Nat.le_succ K) 2
      have h3K : 3 * (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * y := by
        nlinarith [mul_le_mul_of_nonneg_right hK_sq hy.le]
      linarith
    simpa only [sub_zero, Function.comp_apply] using h1.sub h2
  have h_congr : (fun K : ℕ ↦ (1 - Real.exp (-y)) * ∑ n ∈ Finset.range ((K + 1) ^ 2),
      Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y)) =
      fun K : ℕ ↦ Real.exp (-2) + (1 - Real.exp (-2)) *
        ∑ k ∈ Finset.range (K + 1), Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) -
        Real.exp (2 * (K : ℝ) - (((K + 1 : ℕ) : ℝ) ^ 2) * y) := funext fun K ↦ by
    rw [block_sum_fin_part y (K + 1), block_sum_alg_identity y K]
  rw [h_congr] at h_lhs_lim
  exact ⟨hsum_n, hsum_k, tendsto_nhds_unique h_lhs_lim h_rhs_lim⟩

private lemma shifted_gaussian_Ioi_bounds {y : ℝ} (hy : 0 < y) :
    Real.sqrt (Real.pi / y) * (1 - Real.exp (-1 / y)) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-y * (t - 1 / y) ^ 2) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-y * (t - 1 / y) ^ 2) ≤ Real.sqrt (Real.pi / y) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-y * (t - 1 / y) ^ 2)
  have hg_pos : ∀ t, 0 < g t := fun _ ↦ Real.exp_pos _
  have hg_int : Integrable g := (integrable_exp_neg_mul_sq hy).comp_sub_right (1 / y)
  have hg_integral : ∫ t : ℝ, g t = Real.sqrt (Real.pi / y) := by
    have h1 : ∫ t : ℝ, g t = ∫ u : ℝ, Real.exp (-y * u ^ 2) :=
      integral_sub_right_eq_self (fun u ↦ Real.exp (-y * u ^ 2)) (1 / y)
    rw [h1, integral_gaussian y]
  have hg_left : ∫ t in Iic (0 : ℝ), g t ≤ Real.exp (-1 / y) * Real.sqrt (Real.pi / y) := by
    have hdom : IntegrableOn (fun t ↦ Real.exp (-1 / y) * Real.exp (-y * t ^ 2)) (Iic 0) :=
      ((integrable_exp_neg_mul_sq hy).const_mul (Real.exp (-1 / y))).integrableOn
    have h_le : ∫ t in Iic (0 : ℝ), g t ≤
        ∫ t in Iic (0 : ℝ), Real.exp (-1 / y) * Real.exp (-y * t ^ 2) := by
      refine setIntegral_mono_on hg_int.integrableOn hdom measurableSet_Iic fun t ht ↦ ?_
      rw [mem_Iic] at ht
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h_id : -y * (t - 1 / y) ^ 2 = -1 / y + -y * t ^ 2 + 2 * t := by
        field_simp [hy.ne']; ring
      linarith
    calc ∫ t in Iic (0 : ℝ), g t
        ≤ ∫ t in Iic (0 : ℝ), Real.exp (-1 / y) * Real.exp (-y * t ^ 2) := h_le
      _ ≤ ∫ t : ℝ, Real.exp (-1 / y) * Real.exp (-y * t ^ 2) :=
          setIntegral_le_integral ((integrable_exp_neg_mul_sq hy).const_mul _)
            (ae_of_all _ fun _ ↦ by positivity)
      _ = Real.exp (-1 / y) * Real.sqrt (Real.pi / y) := by
          rw [integral_const_mul, integral_gaussian y]
  have hg_Ioi : Real.sqrt (Real.pi / y) * (1 - Real.exp (-1 / y)) ≤ ∫ t in Ioi (0 : ℝ), g t := by
    have h_split : (∫ t in Iic (0 : ℝ), g t) + (∫ t in Ioi (0 : ℝ), g t) = ∫ t : ℝ, g t := by
      have h_un := setIntegral_union (Iic_disjoint_Ioi (show (0 : ℝ) ≤ 0 from le_rfl))
        measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn (f := g)
      simpa only [Iic_union_Ioi, setIntegral_univ] using h_un.symm
    linarith [hg_integral, hg_left]
  have hg_Ioi_le : ∫ t in Ioi (0 : ℝ), g t ≤ Real.sqrt (Real.pi / y) := by
    calc ∫ t in Ioi (0 : ℝ), g t ≤ ∫ t : ℝ, g t :=
          setIntegral_le_integral hg_int (ae_of_all _ fun t ↦ (hg_pos t).le)
      _ = Real.sqrt (Real.pi / y) := hg_integral
  exact ⟨hg_Ioi, hg_Ioi_le⟩

private lemma monotone_range_sum_integral_bounds {g : ℝ → ℝ} (m : ℕ)
    (hg_int : ∀ k : ℕ, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    (hg_mono : ∀ s t : ℝ, s ≤ t → t ≤ (m : ℝ) → g s ≤ g t) :
    ∑ k ∈ Finset.range m, g k ≤ ∫ t in (0 : ℝ)..(m : ℝ), g t ∧
      ∫ t in (0 : ℝ)..(m : ℝ), g t ≤ ∑ k ∈ Finset.range m, g (k + 1) := by
  have h_step : ∀ k ∈ Finset.range m,
      g k ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t ∧
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t ≤ g (k + 1) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
    constructor
    · calc g k = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), g k := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const (hg_int k)
              fun t ht ↦ hg_mono _ _ ht.1 (ht.2.trans hk1)
    · calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t
            ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (k + 1) :=
              intervalIntegral.integral_mono_on hle (hg_int k) intervalIntegrable_const
                fun t ht ↦ hg_mono _ _ (by push_cast at ht ⊢; exact ht.2)
                  (by push_cast at hk1 ⊢; exact hk1)
        _ = g (k + 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  have h_adj := intervalIntegral.sum_integral_adjacent_intervals (f := g)
    (a := fun k : ℕ ↦ (k : ℝ)) (n := m) fun k _ ↦ hg_int k
  simp only [Nat.cast_zero] at h_adj
  rw [← h_adj]
  exact ⟨Finset.sum_le_sum fun k hk ↦ (h_step k hk).1,
    Finset.sum_le_sum fun k hk ↦ (h_step k hk).2⟩

private lemma antitone_Ico_sum_integral_bounds {g : ℝ → ℝ} {m K : ℕ} (hK : m + 1 ≤ K)
    (hg_int : Integrable g)
    (hg_anti : ∀ s t : ℝ, ((m + 1 : ℕ) : ℝ) ≤ s → s ≤ t → g t ≤ g s) :
    ∑ k ∈ Finset.Ico (m + 1) K, g (k + 1) ≤ ∫ t in ((m + 1 : ℕ) : ℝ)..(K : ℝ), g t ∧
      ∫ t in ((m + 1 : ℕ) : ℝ)..(K : ℝ), g t ≤ ∑ k ∈ Finset.Ico (m + 1) K, g k := by
  have h_int_step : ∀ k : ℕ, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun _ ↦
    hg_int.intervalIntegrable
  have h_step : ∀ k ∈ Finset.Ico (m + 1) K,
      g (k + 1) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t ∧
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t ≤ g k := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    have hmk : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    constructor
    · calc g (k + 1) = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (k + 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
        _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const (h_int_step k)
              fun t ht ↦ hg_anti _ _ (hmk.trans ht.1) (by push_cast at ht ⊢; exact ht.2)
    · calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t
            ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), g k :=
              intervalIntegral.integral_mono_on hle (h_int_step k) intervalIntegrable_const
                fun t ht ↦ hg_anti _ _ hmk ht.1
        _ = g k := by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  have h_adj : ∑ k ∈ Finset.Ico (m + 1) K, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t =
      ∫ t in ((m + 1 : ℕ) : ℝ)..(K : ℝ), g t := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := g)
      (a := fun k : ℕ ↦ (k : ℝ)) (n := m + 1) fun k _ ↦ h_int_step k
    have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := g)
      (a := fun k : ℕ ↦ (k : ℝ)) (n := K) fun k _ ↦ h_int_step k
    simp only [Nat.cast_zero] at h1 h2
    have h_sum_split := Finset.sum_Ico_consecutive
      (fun k ↦ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t) (Nat.zero_le (m + 1)) hK
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, h1, h2] at h_sum_split
    have h_int_split := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := (0 : ℝ)) (b := ((m + 1 : ℕ) : ℝ)))
      (hg_int.intervalIntegrable (a := ((m + 1 : ℕ) : ℝ)) (b := (K : ℝ)))
    linarith
  rw [← h_adj]
  exact ⟨Finset.sum_le_sum fun k hk ↦ (h_step k hk).1,
    Finset.sum_le_sum fun k hk ↦ (h_step k hk).2⟩

private lemma unimodal_fin_sum_integral_bounds {g : ℝ → ℝ} {m K : ℕ} (hK : m + 1 ≤ K)
    (hg_pos : ∀ t, 0 < g t) (hg_le_one : ∀ t, g t ≤ 1) (hg_int : Integrable g)
    (hg_mono : ∀ s t : ℝ, s ≤ t → t ≤ (m : ℝ) → g s ≤ g t)
    (hg_anti : ∀ s t : ℝ, ((m + 1 : ℕ) : ℝ) ≤ s → s ≤ t → g t ≤ g s) :
    (∫ t in (0 : ℝ)..(K : ℝ), g t) - 1 ≤ ∑ k ∈ Finset.range K, g k ∧
      ∑ k ∈ Finset.range K, g k ≤ (∫ t in (0 : ℝ)..(K : ℝ), g t) + 2 := by
  have h_int_step : ∀ k : ℕ, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun _ ↦
    hg_int.intervalIntegrable
  have h_left_sum := monotone_range_sum_integral_bounds m h_int_step hg_mono
  have h_right_sum := antitone_Ico_sum_integral_bounds hK hg_int hg_anti
  have h_mid_int : 0 ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ∧
      ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ≤ 1 := by
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlen : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    refine ⟨intervalIntegral.integral_nonneg hle fun t _ ↦ (hg_pos t).le, ?_⟩
    calc ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t
        ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on hle (h_int_step m) intervalIntegrable_const
            fun t _ ↦ hg_le_one t
      _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  have h_int_split : ∫ t in (0 : ℝ)..(K : ℝ), g t =
      (∫ t in (0 : ℝ)..(m : ℝ), g t) + (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t) +
        (∫ t in ((m + 1 : ℕ) : ℝ)..(K : ℝ), g t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := (0 : ℝ)) (b := (m : ℝ)))
      (hg_int.intervalIntegrable (a := (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := (0 : ℝ)) (b := ((m + 1 : ℕ) : ℝ)))
      (hg_int.intervalIntegrable (a := ((m + 1 : ℕ) : ℝ)) (b := (K : ℝ)))
    rw [← h2, ← h1]
  have h_sum_split : ∑ k ∈ Finset.range K, g k =
      ∑ k ∈ Finset.range m, g k + g m + ∑ k ∈ Finset.Ico (m + 1) K, g k := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (fun k : ℕ ↦ g k) (Nat.zero_le (m + 1)) hK,
      ← Finset.sum_Ico_consecutive (fun k : ℕ ↦ g k) (Nat.zero_le m) (by omega : m ≤ m + 1)]
    have h1 : Finset.Ico m (m + 1) = {m} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [h1, Finset.sum_singleton]
  have h_shift_le : ∑ k ∈ Finset.range m, g (k + 1) + ∑ k ∈ Finset.Ico (m + 1) K, g k ≤
      ∑ k ∈ Finset.range K, g k := by
    have h_inj : ∑ k ∈ Finset.range m, g (k + 1) = ∑ j ∈ Finset.Ico 1 (m + 1), g j := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm 1 k]; push_cast; rfl
    rw [h_inj, Finset.sum_Ico_consecutive (fun k : ℕ ↦ g k) (by omega : 1 ≤ m + 1) hK,
      ← Nat.Ico_zero_eq_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le 1) le_rfl)
      fun _ _ _ ↦ (hg_pos _).le
  have h_right_shift : ∑ k ∈ Finset.Ico (m + 1) K, g k ≤
      g (m + 1) + ∑ k ∈ Finset.Ico (m + 1) K, g (k + 1) := by
    rcases eq_or_lt_of_le hK with rfl | hlt
    · simp [(hg_pos _).le]
    · have h1 := Finset.sum_Ico_consecutive (fun k : ℕ ↦ g k) (by omega : m + 1 ≤ m + 2) hlt
      have h2 : Finset.Ico (m + 1) (m + 2) = {m + 1} := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [h2, Finset.sum_singleton] at h1
      have h3 : ∑ k ∈ Finset.Ico (m + 2) K, g k ≤
          ∑ k ∈ Finset.Ico (m + 1) K, g (k + 1) := by
        have h_bij : ∑ k ∈ Finset.Ico (m + 2) K, g k =
            ∑ k ∈ Finset.Ico (m + 1) (K - 1), g (k + 1) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk
            refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Ico] at hk
            have hk1 : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
              have hnat : k = k - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
              exact_mod_cast hnat
            rw [hk1]
        rw [h_bij]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (Nat.sub_le K 1)) fun _ _ _ ↦ (hg_pos _).le
      push_cast at h1 ⊢; linarith
  constructor
  · linarith [h_left_sum.2, h_right_sum.2, h_mid_int.2, h_int_split, h_shift_le]
  · linarith [h_left_sum.1, h_right_sum.1, h_mid_int.1, h_int_split, h_sum_split,
      h_right_shift, hg_le_one (m : ℝ), hg_le_one ((m : ℝ) + 1)]

private lemma theta_sum_bounds {y : ℝ} (hy : 0 < y) :
    Real.sqrt (Real.pi / y) * (1 - Real.exp (-1 / y)) - 1 ≤
      Real.exp (-1 / y) * ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) ∧
      Real.exp (-1 / y) * ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) ≤
        Real.sqrt (Real.pi / y) + 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-y * (t - 1 / y) ^ 2)
  have hg_pos : ∀ t, 0 < g t := fun _ ↦ Real.exp_pos _
  have hg_le_one : ∀ t, g t ≤ 1 := fun t ↦
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - 1 / y)])
  have hg_int : Integrable g := (integrable_exp_neg_mul_sq hy).comp_sub_right (1 / y)
  have hg_Ioi := (shifted_gaussian_Ioi_bounds hy).1
  have hg_Ioi_le := (shifted_gaussian_Ioi_bounds hy).2
  have hg_sum_eq : Real.exp (-1 / y) * ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y) =
      ∑' k : ℕ, g k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    rw [← Real.exp_add]
    congr 1; field_simp [hy.ne']; ring
  have hg_summable : Summable fun k : ℕ ↦ g k := by
    have hk := (block_sum_identity hy).2.1.mul_left (Real.exp (-1 / y))
    refine hk.congr fun k ↦ ?_
    dsimp only [g]; rw [← Real.exp_add]; congr 1; field_simp [hy.ne']; ring
  have hg_mono : ∀ {s t : ℝ}, s ≤ t → t ≤ 1 / y → g s ≤ g t := fun {s t} hst hty ↦ by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (t - 1 / y) ^ 2 ≤ (s - 1 / y) ^ 2 := by nlinarith
    nlinarith
  have hg_anti : ∀ {s t : ℝ}, 1 / y ≤ s → s ≤ t → g t ≤ g s := fun {s t} hys hst ↦ by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (s - 1 / y) ^ 2 ≤ (t - 1 / y) ^ 2 := by nlinarith
    nlinarith
  let m : ℕ := ⌊1 / y⌋₊
  have hm_le : (m : ℝ) ≤ 1 / y := Nat.floor_le (by positivity)
  have hm_lt : 1 / y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h_fin_bounds : ∀ K : ℕ, m + 1 ≤ K →
      (∫ t in (0 : ℝ)..(K : ℝ), g t) - 1 ≤ ∑ k ∈ Finset.range K, g k ∧
        ∑ k ∈ Finset.range K, g k ≤ (∫ t in (0 : ℝ)..(K : ℝ), g t) + 2 := fun K hK ↦
    unimodal_fin_sum_integral_bounds hK hg_pos hg_le_one hg_int
      (fun _ _ hst htm ↦ hg_mono hst (htm.trans hm_le))
      (fun _ _ hms hst ↦ hg_anti (hm_lt.le.trans (by push_cast at hms; exact hms)) hst)
  have h_sum_lim : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, g k) atTop (𝓝 (∑' k : ℕ, g k)) :=
    hg_summable.hasSum.tendsto_sum_nat
  have h_int_lim : Tendsto (fun K : ℕ ↦ ∫ t in (0 : ℝ)..(K : ℝ), g t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), g t)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hg_int.integrableOn tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have h_lo_lim : (∫ t in Ioi (0 : ℝ), g t) - 1 ≤ ∑' k : ℕ, g k :=
    le_of_tendsto_of_tendsto (h_int_lim.sub_const 1) h_sum_lim
      (eventually_ge_atTop (m + 1) |>.mono fun K hK ↦ (h_fin_bounds K hK).1)
  have h_hi_lim : ∑' k : ℕ, g k ≤ (∫ t in Ioi (0 : ℝ), g t) + 2 :=
    le_of_tendsto_of_tendsto h_sum_lim (h_int_lim.add_const 2)
      (eventually_ge_atTop (m + 1) |>.mono fun K hK ↦ (h_fin_bounds K hK).2)
  rw [hg_sum_eq]
  exact ⟨by linarith [hg_Ioi, h_lo_lim], by linarith [hg_Ioi_le, h_hi_lim]⟩

private lemma ingham_laplace_split_eq {y : ℝ} (hy : 0 < y) :
    (∑' n : ℕ, inghamCounterexample n * Real.exp (-(n : ℝ) * y)) /
        ((1 - Real.exp (-2)) * Real.sqrt Real.pi * y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y)) =
      (y / (1 - Real.exp (-y))) *
        ((Real.exp (-2) / (1 - Real.exp (-2)) * Real.exp (-1 / y) / Real.sqrt (Real.pi / y)) +
          (Real.exp (-1 / y) * ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y)) /
            Real.sqrt (Real.pi / y)) +
        (∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y)) /
          ((1 - Real.exp (-2)) * Real.sqrt Real.pi * y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y)) := by
  obtain ⟨hsum_n, _, h_id⟩ := block_sum_identity hy
  have hsum_err : Summable fun n : ℕ ↦ (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y) := by
    have h_geom : Summable fun n : ℕ ↦ Real.exp (-(n : ℝ) * y) := by
      have h1 : (fun n : ℕ ↦ Real.exp (-(n : ℝ) * y)) = fun n : ℕ ↦ (Real.exp (-y)) ^ n :=
        funext fun n ↦ by rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [h1]
      exact summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))
    refine h_geom.of_nonneg_of_le
      (fun n ↦ mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
        (Real.exp_pos _).le)
      fun n ↦ mul_le_of_le_one_left (Real.exp_pos _).le
        (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
  have h_tsum_split : ∑' n : ℕ, inghamCounterexample n * Real.exp (-(n : ℝ) * y) =
      (∑' n : ℕ, Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y)) +
        (∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y)) := by
    rw [← hsum_n.tsum_add hsum_err]
    refine tsum_congr fun n ↦ ?_
    rw [inghamCounterexample_def, add_mul]
  have h_rpow : y * (Real.sqrt Real.pi * (y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y))) =
      Real.exp (1 / y) * Real.sqrt (Real.pi / y) := by
    have hy_sqrt : Real.sqrt (Real.pi / y) = Real.sqrt Real.pi * y ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow y,
        Real.rpow_neg hy.le]
    have hy_pow : y * y ^ (-(3 / 2 : ℝ)) = y ^ (-(1 / 2 : ℝ)) := by
      calc y * y ^ (-(3 / 2 : ℝ)) = y ^ (1 : ℝ) * y ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = y ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hy]; norm_num
    rw [hy_sqrt]
    calc y * (Real.sqrt Real.pi * (y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y)))
        = Real.exp (1 / y) * (Real.sqrt Real.pi * (y * y ^ (-(3 / 2 : ℝ)))) := by ring
      _ = Real.exp (1 / y) * (Real.sqrt Real.pi * y ^ (-(1 / 2 : ℝ))) := by rw [hy_pow]
  have h1y : 1 - Real.exp (-y) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
  have h12 : 1 - Real.exp (-2) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num)))
  have h_rt : Real.sqrt (Real.pi / y) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hy)).ne'
  have h_ey : Real.exp (1 / y) ≠ 0 := (Real.exp_pos _).ne'
  have h_ey_neg : Real.exp (-1 / y) = (Real.exp (1 / y))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [h_tsum_split, add_div]
  congr 1
  have h_S_eq : ∑' n : ℕ, Real.exp (2 * (Nat.sqrt n : ℝ)) * Real.exp (-(n : ℝ) * y) =
      (Real.exp (-2) + (1 - Real.exp (-2)) *
        ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y)) / (1 - Real.exp (-y)) := by
    rw [← h_id, mul_div_cancel_left₀ _ h1y]
  rw [h_S_eq, h_ey_neg]
  let S : ℝ := ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y)
  calc (Real.exp (-2) + (1 - Real.exp (-2)) * S) / (1 - Real.exp (-y)) /
        ((1 - Real.exp (-2)) * Real.sqrt Real.pi * y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y))
      = (y / (1 - Real.exp (-y))) *
          ((Real.exp (-2) + (1 - Real.exp (-2)) * S) /
            ((1 - Real.exp (-2)) *
              (y * (Real.sqrt Real.pi * (y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y)))))) := by
        field_simp [h1y, h12, hy.ne', (Real.rpow_pos_of_pos hy _).ne', h_ey,
          Real.sqrt_pos.mpr Real.pi_pos |>.ne']
    _ = (y / (1 - Real.exp (-y))) *
          ((Real.exp (-2) / (1 - Real.exp (-2)) * (Real.exp (1 / y))⁻¹ /
              Real.sqrt (Real.pi / y)) +
            ((Real.exp (1 / y))⁻¹ * S) / Real.sqrt (Real.pi / y)) := by
        rw [h_rpow]; field_simp [h12, h_ey, h_rt]

private lemma tendsto_sqrt_div_pi :
    Tendsto (fun y : ℝ ↦ Real.sqrt (y / Real.pi)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ ↦ Real.sqrt (y / Real.pi)) (𝓝 0) (𝓝 (Real.sqrt (0 / Real.pi))) :=
    (continuous_id.div_const Real.pi).sqrt.continuousAt.tendsto
  rw [zero_div, Real.sqrt_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_exp_neg_one_div :
    Tendsto (fun y : ℝ ↦ Real.exp (-1 / y)) (𝓝[>] 0) (𝓝 0) := by
  have hbot : Tendsto (fun y : ℝ ↦ -1 / y) (𝓝[>] 0) atBot := by
    have h1 := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)
    exact h1.congr fun y ↦ by ring
  exact Real.tendsto_exp_atBot.comp hbot

private lemma tendsto_theta_sum_ratio :
    Tendsto (fun y : ℝ ↦
      (Real.exp (-1 / y) * ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y)) /
        Real.sqrt (Real.pi / y)) (𝓝[>] 0) (𝓝 1) := by
  have h_lo : Tendsto (fun y : ℝ ↦ 1 - Real.exp (-1 / y) - Real.sqrt (y / Real.pi))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub tendsto_exp_neg_one_div).sub tendsto_sqrt_div_pi
  have h_hi : Tendsto (fun y : ℝ ↦ 1 + 2 * Real.sqrt (y / Real.pi)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_sqrt_div_pi.const_mul 2)
  have h_sqrt_mul : ∀ {y : ℝ}, 0 < y → Real.sqrt (y / Real.pi) * Real.sqrt (Real.pi / y) = 1 :=
    fun {y} hy ↦ by
      have h_mul : (y / Real.pi) * (Real.pi / y) = 1 := by field_simp [hy.ne', Real.pi_pos.ne']
      rw [← Real.sqrt_mul (div_nonneg hy.le Real.pi_pos.le), h_mul, Real.sqrt_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo h_hi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have h_bd := (theta_sum_bounds hy).1
    have h_rt_pos : 0 < Real.sqrt (Real.pi / y) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hy)
    rw [le_div_iff₀ h_rt_pos]
    calc (1 - Real.exp (-1 / y) - Real.sqrt (y / Real.pi)) * Real.sqrt (Real.pi / y)
        = Real.sqrt (Real.pi / y) * (1 - Real.exp (-1 / y)) -
            Real.sqrt (y / Real.pi) * Real.sqrt (Real.pi / y) := by ring
      _ = Real.sqrt (Real.pi / y) * (1 - Real.exp (-1 / y)) - 1 := by rw [h_sqrt_mul hy]
      _ ≤ _ := h_bd
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have h_bd := (theta_sum_bounds hy).2
    have h_rt_pos : 0 < Real.sqrt (Real.pi / y) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hy)
    rw [div_le_iff₀ h_rt_pos]
    calc Real.exp (-1 / y) * ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y)
        ≤ Real.sqrt (Real.pi / y) + 2 := h_bd
      _ = Real.sqrt (Real.pi / y) + 2 * (Real.sqrt (y / Real.pi) * Real.sqrt (Real.pi / y)) := by
          rw [h_sqrt_mul hy]; ring
      _ = (1 + 2 * Real.sqrt (y / Real.pi)) * Real.sqrt (Real.pi / y) := by ring

private lemma tendsto_ingham_geom_err_div :
    Tendsto (fun y : ℝ ↦
      (∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y)) /
        ((1 - Real.exp (-2)) * Real.sqrt Real.pi * y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y)))
      (𝓝[>] 0) (𝓝 0) := by
  let M : ℝ → ℝ := fun y ↦ (1 - Real.exp (-2)) * Real.sqrt Real.pi *
    y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y)
  have h_dom : Tendsto (fun y : ℝ ↦
      (1 + y⁻¹) * y ^ (3 / 2 : ℝ) / ((1 - Real.exp (-2)) * Real.sqrt Real.pi))
      (𝓝[>] 0) (𝓝 0) := by
    have h_num : Tendsto (fun y : ℝ ↦ (y ^ (3 / 2 : ℝ) + y ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hp1 : Tendsto (fun y : ℝ ↦ y ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
        (Real.continuous_rpow_const
          (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans (by rw [Real.zero_rpow (by norm_num)])
      have hp2 : Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
        (Real.continuous_rpow_const
          (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans (by rw [Real.zero_rpow (by norm_num)])
      simpa only [add_zero] using hp1.add hp2
    have h_eq : Tendsto (fun y : ℝ ↦
        (y ^ (3 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) / ((1 - Real.exp (-2)) * Real.sqrt Real.pi))
        (𝓝[>] 0) (𝓝 0) := by simpa using h_num.div_const _
    refine h_eq.congr' (eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) ↦ ?_)
    have h_mul : y⁻¹ * y ^ (3 / 2 : ℝ) = y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_add hy]; norm_num
    dsimp only
    rw [← h_mul]; ring
  refine squeeze_zero' ?_ ?_ h_dom
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have h_nonneg : 0 ≤ ∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y) :=
      tsum_nonneg fun n ↦ mul_nonneg
        (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (Real.exp_pos _).le
    have hM_pos : 0 < M y := by
      dsimp only [M]
      have h12 : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      positivity
    exact div_nonneg h_nonneg hM_pos.le
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have h_geom : Summable fun n : ℕ ↦ (Real.exp (-y)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))
    have h_tsum_le : ∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y) ≤ 1 + y⁻¹ := by
      have h_term : ∀ n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y) ≤
          (Real.exp (-y)) ^ n := fun n ↦ by
        rw [← Real.exp_natCast_mul, show (n : ℝ) * -y = -(n : ℝ) * y by ring]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
      have h_sum1 : ∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y) ≤
          (1 - Real.exp (-y))⁻¹ := by
        rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy))]
        exact Summable.tsum_le_tsum h_term
          (h_geom.of_nonneg_of_le (fun _ ↦ mul_nonneg (sub_nonneg.mpr
            (pow_le_one₀ (by norm_num) (by norm_num))) (Real.exp_pos _).le) h_term)
          h_geom
      have h_den : y / (1 + y) ≤ 1 - Real.exp (-y) := by
        rw [Real.exp_neg]
        have hinv : (Real.exp y)⁻¹ ≤ (1 + y)⁻¹ := inv_anti₀ (by linarith)
          (by linarith [Real.add_one_le_exp y])
        have heq : y / (1 + y) = 1 - (1 + y)⁻¹ := by
          field_simp [show 1 + y ≠ 0 by linarith]; ring
        linarith
      have h_inv := inv_anti₀ (div_pos hy (by linarith)) h_den
      rw [inv_div] at h_inv
      have h_eq : (1 + y) / y = 1 + y⁻¹ := by field_simp [hy.ne']; ring
      linarith
    have h_e1y : 1 ≤ Real.exp (1 / y) := Real.one_le_exp (by positivity)
    have h_rpow_inv : (y ^ (-(3 / 2 : ℝ)))⁻¹ = y ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_neg hy.le, neg_neg]
    have h12 : 0 < (1 - Real.exp (-2)) * Real.sqrt Real.pi := by
      have : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      positivity
    have hM_ge : (1 - Real.exp (-2)) * Real.sqrt Real.pi * y ^ (-(3 / 2 : ℝ)) ≤ M y := by
      dsimp only [M]
      exact le_mul_of_one_le_right (by positivity) h_e1y
    calc (∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y)) / M y
        ≤ (1 + y⁻¹) / ((1 - Real.exp (-2)) * Real.sqrt Real.pi * y ^ (-(3 / 2 : ℝ))) :=
          div_le_div₀ (by positivity) h_tsum_le (by positivity) hM_ge
      _ = (1 + y⁻¹) * y ^ (3 / 2 : ℝ) / ((1 - Real.exp (-2)) * Real.sqrt Real.pi) := by
          rw [div_eq_mul_inv, mul_inv, h_rpow_inv]; ring

/-- Real-axis Laplace asymptotic equivalence for `inghamCounterexample` as $y \to 0^+$ along
$(0, \infty)$:
$$\sum_{n=0}^{\infty} R(n)\,\mathrm{e}^{-n y} \sim (1 - \mathrm{e}^{-2})\sqrt{\pi}\,
y^{-3/2}\,\mathrm{e}^{1/y} \qquad (y \to 0^+).$$ -/
public theorem isEquivalent_tsum_inghamCounterexample_exp_neg :
    (fun y : ℝ ↦ ∑' n : ℕ, inghamCounterexample n * Real.exp (-(n : ℝ) * y)) ~[𝓝[>] 0]
      fun y : ℝ ↦ (1 - Real.exp (-2)) * Real.sqrt Real.pi * y ^ (-(3 / 2 : ℝ)) *
        Real.exp (1 / y) := by
  let M : ℝ → ℝ := fun y ↦ (1 - Real.exp (-2)) * Real.sqrt Real.pi *
    y ^ (-(3 / 2 : ℝ)) * Real.exp (1 / y)
  have hM_ne : ∀ᶠ y in 𝓝[>] (0 : ℝ), M y ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have h2 : (1 - Real.exp (-2) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num)))
    have hp : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hrp : y ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hexp : Real.exp (1 / y) ≠ 0 := (Real.exp_pos _).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hp.ne') hrp) hexp
  rw [isEquivalent_iff_tendsto_one hM_ne]
  have h_split_eq : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      (∑' n : ℕ, inghamCounterexample n * Real.exp (-(n : ℝ) * y)) / M y =
        (y / (1 - Real.exp (-y))) *
          ((Real.exp (-2) / (1 - Real.exp (-2)) * Real.exp (-1 / y) / Real.sqrt (Real.pi / y)) +
            (Real.exp (-1 / y) * ∑' k : ℕ, Real.exp (2 * (k : ℝ) - (k : ℝ) ^ 2 * y)) /
              Real.sqrt (Real.pi / y)) +
          (∑' n : ℕ, (1 - (1 / 2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * y)) / M y := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact ingham_laplace_split_eq hy
  have h_y_lim : Tendsto (fun y : ℝ ↦ y / (1 - Real.exp (-y))) (𝓝[>] 0) (𝓝 1) := by
    have h_deriv : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) 1 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id' (0 : ℝ)).fun_neg.exp)
      simpa using hd
    have h_slope : Tendsto (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) (𝓝[>] 0) (𝓝 1) := by
      have hs := h_deriv.tendsto_slope_zero.mono_left
        (nhdsWithin_mono _ fun _ (hy : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hy)
      refine hs.congr fun y ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hinv := h_slope.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun y ↦ by rw [inv_div]
  have h_t1_lim : Tendsto (fun y : ℝ ↦
      Real.exp (-2) / (1 - Real.exp (-2)) * Real.exp (-1 / y) / Real.sqrt (Real.pi / y))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦
        Real.exp (-2) / (1 - Real.exp (-2)) * Real.exp (-1 / y) * Real.sqrt (y / Real.pi))
        (𝓝[>] 0) (𝓝 (Real.exp (-2) / (1 - Real.exp (-2)) * 0 * 0)) :=
      ((tendsto_const_nhds.mul tendsto_exp_neg_one_div).mul tendsto_sqrt_div_pi)
    rw [mul_zero] at h0
    refine h0.congr' (eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) ↦ ?_)
    dsimp only
    rw [Real.sqrt_div hy.le, Real.sqrt_div Real.pi_pos.le]
    field_simp [Real.sqrt_pos.mpr hy |>.ne', Real.sqrt_pos.mpr Real.pi_pos |>.ne']
  have h_tot := (h_y_lim.mul (h_t1_lim.add tendsto_theta_sum_ratio)).add tendsto_ingham_geom_err_div
  rw [zero_add, mul_one, add_zero] at h_tot
  exact h_tot.congr' (h_split_eq.mono fun y h ↦ h.symm)

/-- Failure of Ingham's conclusion without Stolz-sector asymptotics:
for $\rho = (1 - \mathrm{e}^{-2})\sqrt{\pi}$, $\tau = -3/2$, $\xi = 1$,
`inghamCounterexample` is not asymptotically equivalent to
$\frac{\rho\,\xi^{(2\tau + 1)/4}}{2\sqrt{\pi}\,n^{(2\tau + 3)/4}} \mathrm{e}^{2\sqrt{\xi n}}$. -/
public theorem not_isEquivalent_inghamCounterexample :
    ¬ (inghamCounterexample ~[atTop] fun n : ℕ ↦
      ((1 - Real.exp (-2)) * Real.sqrt Real.pi) * (1 : ℝ) ^ ((2 * (-(3 / 2 : ℝ)) + 1) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * (-(3 / 2 : ℝ)) + 3) / 4)) *
        Real.exp (2 * Real.sqrt (1 * n))) := by
  intro heq
  let M : ℕ → ℝ := fun n ↦
    ((1 - Real.exp (-2)) * Real.sqrt Real.pi) * (1 : ℝ) ^ ((2 * (-(3 / 2 : ℝ)) + 1) / 4) /
      (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * (-(3 / 2 : ℝ)) + 3) / 4)) *
      Real.exp (2 * Real.sqrt (1 * n))
  have hM_eq : ∀ n : ℕ, M n = (1 - Real.exp (-2)) / 2 * Real.exp (2 * Real.sqrt n) := fun n ↦ by
    dsimp only [M]
    have hpow : (2 * (-(3 / 2 : ℝ)) + 3) / 4 = 0 := by norm_num
    rw [hpow, Real.rpow_zero, Real.one_rpow, mul_one, one_mul]
    field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne']
  have hM_ne : ∀ᶠ n in atTop, M n ≠ 0 := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [hM_eq]
    have h12 : 1 - Real.exp (-2) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num)))
    positivity
  have hlim := ((isEquivalent_iff_tendsto_one hM_ne).mp heq).comp
    (tendsto_pow_atTop two_ne_zero : Tendsto (fun k : ℕ ↦ k ^ 2) atTop atTop)
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim (1 / 2) (by norm_num) with ⟨K, hK⟩
  have hbd := hK (max 1 K) (le_max_right 1 K)
  set k : ℕ := max 1 K
  have h_ratio : 2 < inghamCounterexample (k ^ 2) / M (k ^ 2) := by
    rw [hM_eq, inghamCounterexample_def]
    have hsqrt_nat : Nat.sqrt (k ^ 2) = k := by rw [sq, Nat.sqrt_eq]
    have hsqrt_real : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = k := by
      push_cast; exact Real.sqrt_sq (Nat.cast_nonneg k)
    rw [hsqrt_nat, hsqrt_real]
    have h12_pos : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have h12_lt1 : 1 - Real.exp (-2) < 1 := by linarith [Real.exp_pos (-2)]
    have h_pow_lt : (1 / 2 : ℝ) ^ (k ^ 2) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    have h_num_gt : Real.exp (2 * (k : ℝ)) <
        Real.exp (2 * (k : ℝ)) + (1 - (1 / 2 : ℝ) ^ (k ^ 2)) := by linarith
    have h_den_pos : 0 < (1 - Real.exp (-2)) / 2 * Real.exp (2 * (k : ℝ)) := by positivity
    calc 2 = Real.exp (2 * (k : ℝ)) / (1 / 2 * Real.exp (2 * (k : ℝ))) := by
            field_simp [(Real.exp_pos _).ne']
      _ < (Real.exp (2 * (k : ℝ)) + (1 - (1 / 2 : ℝ) ^ (k ^ 2))) /
            (1 / 2 * Real.exp (2 * (k : ℝ))) := by gcongr
      _ ≤ (Real.exp (2 * (k : ℝ)) + (1 - (1 / 2 : ℝ) ^ (k ^ 2))) /
            ((1 - Real.exp (-2)) / 2 * Real.exp (2 * (k : ℝ))) := by
          have : (1 - Real.exp (-2)) / 2 ≤ 1 / 2 := by linarith
          gcongr
  dsimp only [Function.comp_apply, Pi.div_apply] at hbd
  rw [Real.dist_eq, abs_lt] at hbd
  linarith

end Asymptotics
