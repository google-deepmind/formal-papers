module

public import PaperLib.Analysis.WalshSeries.Martingale

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Rademacher–Khintchine $L^p$ Equivalence on the Cantor Dyadic Group

Two-sided $L^p(G, \mu)$ Rademacher–Khintchine equivalence ($0 < p < \infty$) for finite
Rademacher sums $\sum_{n=0}^N a_n r_n$ on $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ and
Tonelli-integrated finite-horizon bounds for conjugate dyadic martingale transforms:

1. Exact second-moment identity (`integral_sum_walshRademacher_sq`) and even-moment upper bounds
   (`integral_sum_walshRademacher_pow_four_le`, `integral_sum_walshRademacher_even_pow_le`)
   derived by binary sign symmetrization.
2. Explicit Khintchine constants (`walshKhintchineLowerConst`, `walshKhintchineUpperConst`) and
   two-sided $L^p$ equivalences (`eLpNorm_sum_walshRademacher_ge`,
   `eLpNorm_sum_walshRademacher_le`, `integral_abs_sum_walshRademacher_rpow_bounds`,
   `exists_walshRademacher_khintchine`) via Hölder interpolation between $L^p$ and $L^4$ for
   $0 < p < 2$ and even-moment domination for $p \ge 2$.
3. Finite-horizon Tonelli averaging bounds (`DyadicMartingale.lintegral_eLpNorm_conjTransform_ge`,
   `DyadicMartingale.lintegral_eLpNorm_conjTransform_le`) comparing
   $\int_G \|\widetilde{F^{(t)}}_N\|_p^p \, d\mu(t)$ with $\|S_N(F)\|_p^p$.

## Main declarations

* `MeasureTheory.walshKhintchineLowerConst`, `MeasureTheory.walshKhintchineUpperConst`,
  `MeasureTheory.integral_sum_walshRademacher_sq`,
  `MeasureTheory.integral_sum_walshRademacher_even_pow_le`,
  `MeasureTheory.eLpNorm_sum_walshRademacher_ge`, `MeasureTheory.eLpNorm_sum_walshRademacher_le`,
  `MeasureTheory.integral_abs_sum_walshRademacher_rpow_bounds`,
  `MeasureTheory.exists_walshRademacher_khintchine`.
* `MeasureTheory.DyadicMartingale.lintegral_eLpNorm_conjTransform_ge`,
  `MeasureTheory.DyadicMartingale.lintegral_eLpNorm_conjTransform_le`.

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Rademacher–Khintchine Inequality on `CantorGroup` ($0 < p < \infty$) -/

private lemma le_of_rpow_le_rpow {a b : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (h : a ^ p ≤ b ^ p) :
    a ≤ b := by
  have h1 := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at h1

private lemma eLpNorm_rpow_eq_lintegral {g : CantorGroup → ℝ} (hg : Measurable g)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p =
      ∫⁻ x, ‖g x‖ₑ ^ p ∂cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma eLpNorm_rpow_eq_lintegral_ofReal {g : CantorGroup → ℝ} (hg : Measurable g)
    (hnn : ∀ x, 0 ≤ g x) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p =
      ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂cantorMeasure := by
  rw [eLpNorm_rpow_eq_lintegral hg hp]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal (hnn x), ENNReal.ofReal_rpow_of_nonneg (hnn x) hp.le]

private lemma eLpNorm_ennreal_rpow_eq_lintegral {G : CantorGroup → ℝ≥0∞} (hG : Measurable G)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm G (ENNReal.ofReal p) cantorMeasure ^ p =
      ∫⁻ x, G x ^ p ∂cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hG.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rfl

private lemma continuous_sum_walshRademacher (N : ℕ) (a : ℕ → ℝ) :
    Continuous (fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) :=
  continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_walshRademacher n)

private lemma measurable_sum_walshRademacher (N : ℕ) (a : ℕ → ℝ) :
    Measurable (fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) :=
  (continuous_sum_walshRademacher N a).measurable

private lemma integrable_pow_sum_walshRademacher (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    Integrable (fun t ↦ (∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) ^ k)
      cantorMeasure :=
  ((continuous_sum_walshRademacher N a).pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma sum_walshRademacher_succ_add_bitVec (N : ℕ) (a : ℕ → ℝ) (t : CantorGroup) :
    (∑ n ∈ Finset.range (N + 2), a n * walshRademacher n (t + cantorBitVec (N + 1))) =
      (∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) -
        a (N + 1) * walshRademacher (N + 1) t := by
  rw [Finset.sum_range_succ, walshRademacher_add, walshRademacher_cantorBitVec_self,
    mul_neg_one, sub_eq_add_neg, neg_mul_eq_mul_neg]
  refine congrArg (· + _) (Finset.sum_congr rfl fun n hn ↦ ?_)
  have hne : n ≠ N + 1 := (Finset.mem_range.mp hn).ne
  rw [walshRademacher_add, walshRademacher_cantorBitVec_of_ne hne, mul_one]

private lemma integral_pow_sum_walshRademacher_succ (N : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    ∫ t, (∑ n ∈ Finset.range (N + 2), a n * walshRademacher n t) ^ (2 * m) ∂cantorMeasure =
      (1 / 2 : ℝ) * ∫ t,
        (((∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) + a (N + 1)) ^ (2 * m) +
          ((∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) - a (N + 1)) ^ (2 * m))
        ∂cantorMeasure := by
  let H : CantorGroup → ℝ :=
    fun t ↦ (∑ n ∈ Finset.range (N + 2), a n * walshRademacher n t) ^ (2 * m)
  have hH_cont : Continuous H := (continuous_sum_walshRademacher (N + 1) a).pow (2 * m)
  have hint : Integrable H cantorMeasure :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_shift : Integrable (fun t ↦ H (t + cantorBitVec (N + 1))) cantorMeasure :=
    (hH_cont.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hshift := integral_add_right_cantorMeasure (cantorBitVec (N + 1)) H
  have hsum : ∫ t, H t ∂cantorMeasure =
      (1 / 2 : ℝ) * ∫ t, (H t + H (t + cantorBitVec (N + 1))) ∂cantorMeasure := by
    rw [integral_add hint hint_shift, hshift]; ring
  rw [hsum]
  refine congrArg ((1 / 2 : ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
  dsimp only [H]
  rw [sum_walshRademacher_succ_add_bitVec N a t, Finset.sum_range_succ]
  rcases sq_eq_one_iff.mp (walshRademacher_sq (N + 1) t) with hr | hr
  · rw [hr, mul_one]
  · rw [hr, mul_neg_one, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

/-- Exact $L^2(G, \mu)$ Parseval identity for Rademacher linear combinations. -/
theorem integral_sum_walshRademacher_sq (N : ℕ) (a : ℕ → ℝ) :
    ∫ t, (∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) ^ 2 ∂cantorMeasure =
      ∑ n ∈ Finset.range (N + 1), (a n) ^ 2 := by
  induction N with
  | zero =>
    have hpt : (fun t ↦ (∑ n ∈ Finset.range (0 + 1), a n * walshRademacher n t) ^ 2) =
        fun _ ↦ (a 0) ^ 2 := by
      ext t; rw [zero_add, Finset.range_one, Finset.sum_singleton, mul_pow, walshRademacher_sq,
        mul_one]
    rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul, zero_add, Finset.range_one,
      Finset.sum_singleton]
  | succ N ih =>
    rw [integral_pow_sum_walshRademacher_succ N a 1]
    have hpt : (fun t ↦
        (((∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) + a (N + 1)) ^ (2 * 1) +
          ((∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) - a (N + 1)) ^ (2 * 1))) =
        fun t ↦ 2 * ((∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) ^ 2 +
          (a (N + 1)) ^ 2) := by ext t; ring
    rw [hpt, integral_const_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul,
      integral_add (integrable_pow_sum_walshRademacher N a 2) (integrable_const _), ih,
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      Finset.sum_range_succ (n := N + 1)]

/-- Fourth-moment Rademacher bound $\int_G (\sum_{n=0}^N a_n r_n)^4 \, d\mu \le
3 (\sum_{n=0}^N a_n^2)^2$. -/
theorem integral_sum_walshRademacher_pow_four_le (N : ℕ) (a : ℕ → ℝ) :
    ∫ t, (∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) ^ 4 ∂cantorMeasure ≤
      3 * (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ 2 := by
  induction N with
  | zero =>
    have hpt : (fun t ↦ (∑ n ∈ Finset.range 1, a n * walshRademacher n t) ^ 4) =
        fun _ ↦ (a 0) ^ 4 := by
      ext t; rw [Finset.range_one, Finset.sum_singleton, mul_pow,
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul (walshRademacher 0 t), walshRademacher_sq]; ring
    rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul, Finset.range_one,
      Finset.sum_singleton]
    nlinarith [sq_nonneg ((a 0) ^ 2)]
  | succ N ih =>
    rw [show (4 : ℕ) = 2 * 2 from rfl, integral_pow_sum_walshRademacher_succ N a 2]
    let g : CantorGroup → ℝ := fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t
    have hpt : (fun t ↦ ((g t + a (N + 1)) ^ (2 * 2) + (g t - a (N + 1)) ^ (2 * 2))) =
        fun t ↦ 2 * ((g t) ^ 4 + 6 * (a (N + 1)) ^ 2 * (g t) ^ 2 + (a (N + 1)) ^ 4) := by
      ext t; ring
    have hint4 : Integrable (fun t ↦ (g t) ^ 4) cantorMeasure :=
      integrable_pow_sum_walshRademacher N a 4
    have hint2 : Integrable (fun t ↦ 6 * (a (N + 1)) ^ 2 * (g t) ^ 2) cantorMeasure :=
      (integrable_pow_sum_walshRademacher N a 2).const_mul (6 * (a (N + 1)) ^ 2)
    have hint_sum : Integrable (fun t ↦ (g t) ^ 4 + 6 * (a (N + 1)) ^ 2 * (g t) ^ 2)
        cantorMeasure := hint4.add hint2
    rw [hpt, integral_const_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul,
      integral_add hint_sum (integrable_const _), integral_add hint4 hint2,
      integral_const_mul, integral_sum_walshRademacher_sq N a, integral_const, smul_eq_mul,
      probReal_univ, one_mul, Finset.sum_range_succ (n := N + 1)]
    have hS_nn : 0 ≤ ∑ n ∈ Finset.range (N + 1), (a n) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h_ih : ∫ t, (g t) ^ 4 ∂cantorMeasure ≤ 3 * (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ 2 :=
      ih
    nlinarith [sq_nonneg ((a (N + 1)) ^ 2), mul_nonneg hS_nn (sq_nonneg (a (N + 1)))]

private lemma sum_range_even_of_odd_eq_zero (m : ℕ) {f : ℕ → ℝ}
    (hodd : ∀ k, f (2 * k + 1) = 0) :
    ∑ j ∈ Finset.range (2 * m + 1), f j = ∑ k ∈ Finset.range (m + 1), f (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ (n := (2 * m + 1) + 1), Finset.sum_range_succ (n := 2 * m + 1),
      ih, hodd m, add_zero, Finset.sum_range_succ (n := m + 1),
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma add_even_pow_add_sub_even_pow (m : ℕ) (u v : ℝ) :
    (u + v) ^ (2 * m) + (u - v) ^ (2 * m) =
      2 * ∑ k ∈ Finset.range (m + 1),
        ((2 * m).choose (2 * k) : ℝ) * (v ^ 2) ^ k * u ^ (2 * (m - k)) := by
  rw [add_comm u v, sub_eq_add_neg, add_comm u (-v), add_pow, add_pow, ← Finset.sum_add_distrib]
  have hodd : ∀ k,
      (v ^ (2 * k + 1) * u ^ (2 * m - (2 * k + 1)) * ((2 * m).choose (2 * k + 1) : ℝ) +
        (-v) ^ (2 * k + 1) * u ^ (2 * m - (2 * k + 1)) * ((2 * m).choose (2 * k + 1) : ℝ)) =
      0 := by
    intro k
    rw [Odd.neg_pow ⟨k, rfl⟩]; ring
  rw [sum_range_even_of_odd_eq_zero m hodd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_mul (-v) 2 k, neg_sq, pow_mul v 2 k, Nat.mul_sub_left_distrib 2 m k]; ring

private lemma choose_two_mul_mul_factorial_le (m k : ℕ) (hk : k ≤ m) :
    (2 * m).choose (2 * k) * (2 * (m - k)).factorial ≤ (2 * m).factorial * m.choose k := by
  have hfact : (2 * m).choose (2 * k) * (2 * k).factorial * (2 * (m - k)).factorial =
      (2 * m).factorial := by
    rw [Nat.mul_sub_left_distrib 2 m k]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h1 : (2 * m).choose (2 * k) * (2 * (m - k)).factorial ≤
      (2 * m).choose (2 * k) * (2 * k).factorial * (2 * (m - k)).factorial := by
    rw [mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos (2 * k))
  exact h1.trans (hfact.trans_le (Nat.le_mul_of_pos_right _ (Nat.choose_pos hk)))

/-- Even-moment Rademacher bound $\int_G (\sum_{n=0}^N a_n r_n)^{2m} \, d\mu \le
(2m)! \, (\sum_{n=0}^N a_n^2)^m$. -/
theorem integral_sum_walshRademacher_even_pow_le (N m : ℕ) (a : ℕ → ℝ) :
    ∫ t, (∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t) ^ (2 * m) ∂cantorMeasure ≤
      ((2 * m).factorial : ℝ) * (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ m := by
  induction N generalizing m with
  | zero =>
    have hpt : (fun t ↦ (∑ n ∈ Finset.range 1, a n * walshRademacher n t) ^ (2 * m)) =
        fun _ ↦ ((a 0) ^ 2) ^ m := by
      ext t
      rw [Finset.range_one, Finset.sum_singleton, mul_pow, pow_mul (walshRademacher 0 t),
        walshRademacher_sq, one_pow, mul_one, pow_mul]
    rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul, Finset.range_one,
      Finset.sum_singleton]
    have h1 : (1 : ℝ) ≤ ((2 * m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * m)
    exact le_mul_of_one_le_left (pow_nonneg (sq_nonneg _) m) h1
  | succ N ih =>
    rw [integral_pow_sum_walshRademacher_succ N a m]
    let g : CantorGroup → ℝ := fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t
    have hpt : (fun t ↦ ((g t + a (N + 1)) ^ (2 * m) + (g t - a (N + 1)) ^ (2 * m))) =
        fun t ↦ 2 * ∑ k ∈ Finset.range (m + 1),
          ((2 * m).choose (2 * k) : ℝ) * ((a (N + 1)) ^ 2) ^ k * (g t) ^ (2 * (m - k)) := by
      ext t; exact add_even_pow_add_sub_even_pow m (g t) (a (N + 1))
    rw [hpt, integral_const_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul,
      integral_finsetSum _ (fun k _ ↦
        (integrable_pow_sum_walshRademacher N a (2 * (m - k))).const_mul _)]
    let S : ℝ := ∑ n ∈ Finset.range (N + 1), (a n) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ k ∈ Finset.range (m + 1),
          ∫ t, ((2 * m).choose (2 * k) : ℝ) * ((a (N + 1)) ^ 2) ^ k * (g t) ^ (2 * (m - k))
            ∂cantorMeasure
        = ∑ k ∈ Finset.range (m + 1),
            ((2 * m).choose (2 * k) : ℝ) * ((a (N + 1)) ^ 2) ^ k *
              ∫ t, (g t) ^ (2 * (m - k)) ∂cantorMeasure :=
          Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            ((2 * m).choose (2 * k) : ℝ) * ((a (N + 1)) ^ 2) ^ k *
              (((2 * (m - k)).factorial : ℝ) * S ^ (m - k)) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih (m - k)) ?_
          positivity
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            ((2 * m).factorial : ℝ) *
              (((a (N + 1)) ^ 2) ^ k * S ^ (m - k) * (m.choose k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hnat : (((2 * m).choose (2 * k) : ℝ) * ((2 * (m - k)).factorial : ℝ)) ≤
              ((2 * m).factorial : ℝ) * (m.choose k : ℝ) := by
            exact_mod_cast choose_two_mul_mul_factorial_le m k hkm
          have hnonneg : 0 ≤ ((a (N + 1)) ^ 2) ^ k * S ^ (m - k) :=
            mul_nonneg (pow_nonneg (sq_nonneg _) k) (pow_nonneg hS_nn _)
          calc ((2 * m).choose (2 * k) : ℝ) * ((a (N + 1)) ^ 2) ^ k *
                (((2 * (m - k)).factorial : ℝ) * S ^ (m - k))
              = (((2 * m).choose (2 * k) : ℝ) * ((2 * (m - k)).factorial : ℝ)) *
                  (((a (N + 1)) ^ 2) ^ k * S ^ (m - k)) := by ring
            _ ≤ (((2 * m).factorial : ℝ) * (m.choose k : ℝ)) *
                  (((a (N + 1)) ^ 2) ^ k * S ^ (m - k)) :=
                mul_le_mul_of_nonneg_right hnat hnonneg
            _ = ((2 * m).factorial : ℝ) *
                  (((a (N + 1)) ^ 2) ^ k * S ^ (m - k) * (m.choose k : ℝ)) := by ring
      _ = ((2 * m).factorial : ℝ) * (∑ n ∈ Finset.range (N + 2), (a n) ^ 2) ^ m := by
          rw [← Finset.mul_sum, ← add_pow ((a (N + 1)) ^ 2) S m, add_comm ((a (N + 1)) ^ 2) S,
            Finset.sum_range_succ (n := N + 1)]

/-- Lower Rademacher–Khintchine constant $A_p = 3^{-(2 - p)/(2 p)}$ ($p < 2$) and $1$
($p \ge 2$). -/
noncomputable def walshKhintchineLowerConst (p : ℝ) : ℝ :=
  if p < 2 then (3 : ℝ) ^ (-(2 - p) / (2 * p)) else 1

/-- Definitional formula for `walshKhintchineLowerConst`. -/
theorem walshKhintchineLowerConst_def (p : ℝ) :
    walshKhintchineLowerConst p = if p < 2 then (3 : ℝ) ^ (-(2 - p) / (2 * p)) else 1 := by rfl

/-- Strict positivity of `walshKhintchineLowerConst p` for all $p \in \mathbb{R}$. -/
theorem walshKhintchineLowerConst_pos (p : ℝ) : 0 < walshKhintchineLowerConst p := by
  rw [walshKhintchineLowerConst_def]; split_ifs <;> positivity

/-- `walshKhintchineLowerConst p ≤ 1` for all $0 < p$. -/
theorem walshKhintchineLowerConst_le_one {p : ℝ} (hp : 0 < p) :
    walshKhintchineLowerConst p ≤ 1 := by
  rw [walshKhintchineLowerConst_def]
  split_ifs with hlt
  · refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · exact le_rfl

/-- Upper Rademacher–Khintchine constant $B_p = ((2 m)!)^{1/(2 m)}$ with
$m = \max(1, \lceil p / 2 \rceil_+)$. -/
noncomputable def walshKhintchineUpperConst (p : ℝ) : ℝ :=
  (((2 * max 1 ⌈p / 2⌉₊).factorial : ℝ)) ^ (1 / ((2 * max 1 ⌈p / 2⌉₊ : ℕ) : ℝ))

/-- Definitional formula for `walshKhintchineUpperConst`. -/
theorem walshKhintchineUpperConst_def (p : ℝ) :
    walshKhintchineUpperConst p =
      (((2 * max 1 ⌈p / 2⌉₊).factorial : ℝ)) ^ (1 / ((2 * max 1 ⌈p / 2⌉₊ : ℕ) : ℝ)) := by rfl

/-- Lower bound `1 ≤ walshKhintchineUpperConst p` for all $p \in \mathbb{R}$. -/
theorem one_le_walshKhintchineUpperConst (p : ℝ) : 1 ≤ walshKhintchineUpperConst p := by
  rw [walshKhintchineUpperConst_def]
  refine Real.one_le_rpow ?_ (by positivity)
  exact_mod_cast Nat.factorial_pos _

/-- Strict positivity of `walshKhintchineUpperConst p` for all $p \in \mathbb{R}$. -/
theorem walshKhintchineUpperConst_pos (p : ℝ) : 0 < walshKhintchineUpperConst p :=
  lt_of_lt_of_le zero_lt_one (one_le_walshKhintchineUpperConst p)

/-- Ordering `walshKhintchineLowerConst p ≤ walshKhintchineUpperConst p` for $0 < p$. -/
theorem walshKhintchineLowerConst_le_upperConst {p : ℝ} (hp : 0 < p) :
    walshKhintchineLowerConst p ≤ walshKhintchineUpperConst p :=
  (walshKhintchineLowerConst_le_one hp).trans (one_le_walshKhintchineUpperConst p)

/-- Upper Rademacher–Khintchine inequality in $L^p(G, \mu)$ for all $p < \infty$. -/
theorem eLpNorm_sum_walshRademacher_le (p : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    eLpNorm (fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t)
        (ENNReal.ofReal p) cantorMeasure ≤
      ENNReal.ofReal (walshKhintchineUpperConst p) *
        ENNReal.ofReal (Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2)) := by
  let m : ℕ := max 1 ⌈p / 2⌉₊
  let q : ℝ := ((2 * m : ℕ) : ℝ)
  have hm_pos : 1 ≤ m := le_max_left 1 _
  have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < 2 * m)
  have hpq : p ≤ q := by
    have hceil : p / 2 ≤ (m : ℝ) :=
      (Nat.le_ceil (p / 2)).trans (by exact_mod_cast le_max_right 1 ⌈p / 2⌉₊)
    have hq_eq : q = 2 * (m : ℝ) := by dsimp [q]; push_cast; rfl
    linarith
  let g : CantorGroup → ℝ := fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t
  let s : ℝ := Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = ∑ n ∈ Finset.range (N + 1), (a n) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hle_exp : eLpNorm g (ENNReal.ofReal p) cantorMeasure ≤
      eLpNorm g (ENNReal.ofReal q) cantorMeasure :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)
  refine hle_exp.trans (le_of_rpow_le_rpow hq_pos ?_)
  rw [eLpNorm_rpow_eq_lintegral (measurable_sum_walshRademacher N a) hq_pos]
  have hlint : ∫⁻ t, ‖g t‖ₑ ^ q ∂cantorMeasure =
      ENNReal.ofReal (∫ t, (g t) ^ (2 * m) ∂cantorMeasure) := by
    have hint_g : Integrable (fun t ↦ (g t) ^ (2 * m)) cantorMeasure :=
      integrable_pow_sum_walshRademacher N a (2 * m)
    have hnn_g : ∀ t, 0 ≤ (g t) ^ (2 * m) := fun t ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    rw [ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall hnn_g)]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    congr 1
    rw [show |g t| ^ q = |g t| ^ (2 * m) from Real.rpow_natCast |g t| (2 * m),
      pow_mul, pow_mul, sq_abs]
  have hrhs : (ENNReal.ofReal (walshKhintchineUpperConst p) * ENNReal.ofReal s) ^ q =
      ENNReal.ofReal (((2 * m).factorial : ℝ) * (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ m) := by
    have hmul_nn : 0 ≤ ((2 * m).factorial : ℝ) * (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ m :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) m)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
      ENNReal.ofReal_rpow_of_pos (walshKhintchineUpperConst_pos p),
      ENNReal.ofReal_rpow_of_nonneg hs_nn hq_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (walshKhintchineUpperConst_pos p).le q)]
    congr 1
    have hupper : walshKhintchineUpperConst p ^ q = ((2 * m).factorial : ℝ) := by
      rw [walshKhintchineUpperConst_def, show 2 * max 1 ⌈p / 2⌉₊ = 2 * m from rfl,
        ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hspow : s ^ q = (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ m := by
      rw [show s ^ q = s ^ (2 * m) from Real.rpow_natCast s (2 * m), pow_mul, hs_sq]
    rw [hupper, hspow]
  rw [hlint, hrhs]
  exact ENNReal.ofReal_le_ofReal (integral_sum_walshRademacher_even_pow_le N m a)

/-- Lower Rademacher–Khintchine inequality in $L^p(G, \mu)$ for all $0 < p < \infty$. -/
theorem eLpNorm_sum_walshRademacher_ge {p : ℝ} (hp : 0 < p) (N : ℕ) (a : ℕ → ℝ) :
    ENNReal.ofReal (walshKhintchineLowerConst p) *
        ENNReal.ofReal (Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2)) ≤
      eLpNorm (fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t)
        (ENNReal.ofReal p) cantorMeasure := by
  let g : CantorGroup → ℝ := fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t
  let s : ℝ := Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = ∑ n ∈ Finset.range (N + 1), (a n) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg_meas : Measurable g := measurable_sum_walshRademacher N a
  have hL2 : ∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂cantorMeasure = (ENNReal.ofReal s) ^ (2 : ℝ) := by
    have hint2 : Integrable (fun t ↦ (g t) ^ 2) cantorMeasure :=
      integrable_pow_sum_walshRademacher N a 2
    rw [ENNReal.ofReal_rpow_of_nonneg hs_nn zero_le_two, Real.rpow_two, hs_sq,
      ← integral_sum_walshRademacher_sq N a,
      ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun t ↦ sq_nonneg (g t))]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]
  by_cases hp2 : p < 2
  · rw [walshKhintchineLowerConst_def, ite_eq_left hp2]
    rcases hs_nn.eq_or_lt with hsz | hs_pos
    · change ENNReal.ofReal ((3 : ℝ) ^ (-(2 - p) / (2 * p))) * ENNReal.ofReal s ≤
        eLpNorm g (ENNReal.ofReal p) cantorMeasure
      rw [← hsz, ENNReal.ofReal_zero, mul_zero]; exact zero_le
    · let α : ℝ := 2 / (4 - p)
      let β : ℝ := (2 - p) / (4 - p)
      have h4p : 0 < 4 - p := by linarith
      have hα_pos : 0 < α := div_pos zero_lt_two h4p
      have hβ_pos : 0 < β := div_pos (by linarith) h4p
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [h4p.ne']; ring
      have hexp : p * α + 4 * β = 2 := by dsimp [α, β]; field_simp [h4p.ne']; ring
      have hL4 : ∫⁻ t, ‖g t‖ₑ ^ (4 : ℝ) ∂cantorMeasure ≤
          ENNReal.ofReal 3 * (ENNReal.ofReal s) ^ (4 : ℝ) := by
        have hint4 : Integrable (fun t ↦ (g t) ^ 4) cantorMeasure :=
          integrable_pow_sum_walshRademacher N a 4
        have hnn4 : ∀ t, 0 ≤ (g t) ^ 4 := fun t ↦ by positivity
        have hlint4 : ∫⁻ t, ‖g t‖ₑ ^ (4 : ℝ) ∂cantorMeasure =
            ENNReal.ofReal (∫ t, (g t) ^ 4 ∂cantorMeasure) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall hnn4)]
          refine lintegral_congr fun t ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
          congr 1
          rw [show |g t| ^ (4 : ℝ) = |g t| ^ (4 : ℕ) from Real.rpow_natCast |g t| 4,
            show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        have hs4 : s ^ (4 : ℝ) = (s ^ 2) ^ 2 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        rw [hlint4, ENNReal.ofReal_rpow_of_nonneg hs_nn (by positivity), hs4, hs_sq,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (integral_sum_walshRademacher_pow_four_le N a)
      have hholder : ∫⁻ t, (‖g t‖ₑ ^ p) ^ α * (‖g t‖ₑ ^ (4 : ℝ)) ^ β ∂cantorMeasure ≤
          (∫⁻ t, ‖g t‖ₑ ^ p ∂cantorMeasure) ^ α *
            (∫⁻ t, ‖g t‖ₑ ^ (4 : ℝ) ∂cantorMeasure) ^ β :=
        ENNReal.lintegral_mul_norm_pow_le (hg_meas.eNorm.pow_const p).aemeasurable
          (hg_meas.eNorm.pow_const 4).aemeasurable hα_pos.le hβ_pos.le hαβ
      have hpt_eq : (fun t ↦ (‖g t‖ₑ ^ p) ^ α * (‖g t‖ₑ ^ (4 : ℝ)) ^ β) =
          fun t ↦ ‖g t‖ₑ ^ (2 : ℝ) := by
        ext t
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        rcases eq_or_ne ‖g t‖ₑ 0 with hz | hnz
        · rw [hz, ENNReal.zero_rpow_of_pos (mul_pos hp hα_pos),
            ENNReal.zero_rpow_of_pos (mul_pos (by positivity) hβ_pos),
            ENNReal.zero_rpow_of_pos zero_lt_two, zero_mul]
        · rw [← ENNReal.rpow_add _ _ hnz (eNorm_ne_top (x := g t)), hexp]
      rw [hpt_eq, hL2, ← eLpNorm_rpow_eq_lintegral hg_meas hp, ← ENNReal.rpow_mul] at hholder
      have h4_rpow : (∫⁻ t, ‖g t‖ₑ ^ (4 : ℝ) ∂cantorMeasure) ^ β ≤
          ENNReal.ofReal (3 ^ β) * (ENNReal.ofReal s) ^ (4 * β) := by
        calc (∫⁻ t, ‖g t‖ₑ ^ (4 : ℝ) ∂cantorMeasure) ^ β
            ≤ (ENNReal.ofReal 3 * (ENNReal.ofReal s) ^ (4 : ℝ)) ^ β :=
              ENNReal.rpow_le_rpow hL4 hβ_pos.le
          _ = ENNReal.ofReal (3 ^ β) * (ENNReal.ofReal s) ^ (4 * β) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le,
                ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.rpow_mul]
      have hS_pos : 0 < ENNReal.ofReal s := ENNReal.ofReal_pos.mpr hs_pos
      have hcomb : (ENNReal.ofReal s) ^ (p * α) * (ENNReal.ofReal s) ^ (4 * β) ≤
          (eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ (p * α) * ENNReal.ofReal (3 ^ β)) *
            (ENNReal.ofReal s) ^ (4 * β) := by
        calc (ENNReal.ofReal s) ^ (p * α) * (ENNReal.ofReal s) ^ (4 * β)
            = (ENNReal.ofReal s) ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_add _ _ hS_pos.ne' ENNReal.ofReal_ne_top, hexp]
          _ ≤ eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ (p * α) *
                (ENNReal.ofReal (3 ^ β) * (ENNReal.ofReal s) ^ (4 * β)) :=
              hholder.trans (mul_le_mul_of_nonneg_left h4_rpow zero_le)
          _ = (eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ (p * α) * ENNReal.ofReal (3 ^ β)) *
                (ENNReal.ofReal s) ^ (4 * β) := (mul_assoc _ _ _).symm
      have hS4_ne_zero : (ENNReal.ofReal s) ^ (4 * β) ≠ 0 :=
        (ENNReal.rpow_pos hS_pos ENNReal.ofReal_ne_top).ne'
      have hS4_ne_top : (ENNReal.ofReal s) ^ (4 * β) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
      have hcancel := (ENNReal.mul_le_mul_iff_left hS4_ne_zero hS4_ne_top).mp hcomb
      refine le_of_rpow_le_rpow (mul_pos hp hα_pos) ?_
      have h3 : (ENNReal.ofReal ((3 : ℝ) ^ (-(2 - p) / (2 * p)))) ^ (p * α) =
          ENNReal.ofReal ((3 : ℝ) ^ (-β)) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num)]
        congr 1; dsimp [α, β]; field_simp [hp.ne', h4p.ne']
      rw [ENNReal.mul_rpow_of_nonneg _ _ (mul_pos hp hα_pos).le, h3]
      calc ENNReal.ofReal ((3 : ℝ) ^ (-β)) * (ENNReal.ofReal s) ^ (p * α)
          ≤ ENNReal.ofReal ((3 : ℝ) ^ (-β)) *
              (eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ (p * α) * ENNReal.ofReal (3 ^ β)) :=
            mul_le_mul_of_nonneg_left hcancel zero_le
        _ = eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ (p * α) *
              ENNReal.ofReal ((3 : ℝ) ^ (-β) * (3 : ℝ) ^ β) := by
            rw [← mul_assoc, mul_comm (ENNReal.ofReal ((3 : ℝ) ^ (-β))), mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
        _ = eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ (p * α) := by
            rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
              ENNReal.ofReal_one, mul_one]
  · rw [walshKhintchineLowerConst_def, ite_eq_right hp2, ENNReal.ofReal_one, one_mul]
    have h2 : eLpNorm g (ENNReal.ofReal 2) cantorMeasure = ENNReal.ofReal s := by
      refine le_antisymm
        (le_of_rpow_le_rpow zero_lt_two
          (by rw [eLpNorm_rpow_eq_lintegral hg_meas zero_lt_two, hL2]))
        (le_of_rpow_le_rpow zero_lt_two
          (by rw [eLpNorm_rpow_eq_lintegral hg_meas zero_lt_two, hL2]))
    exact h2 ▸ eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (not_lt.mp hp2))

/-- Real-valued two-sided Rademacher–Khintchine $L^p$ bounds on `CantorGroup` ($0 < p < \infty$). -/
theorem integral_abs_sum_walshRademacher_rpow_bounds {p : ℝ} (hp : 0 < p) (N : ℕ) (a : ℕ → ℝ) :
    walshKhintchineLowerConst p ^ p *
        Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ p ≤
      ∫ t, |∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t| ^ p ∂cantorMeasure ∧
    ∫ t, |∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t| ^ p ∂cantorMeasure ≤
      walshKhintchineUpperConst p ^ p *
        Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2) ^ p := by
  let g : CantorGroup → ℝ := fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t
  let s : ℝ := Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hA_nn : 0 ≤ walshKhintchineLowerConst p ^ p :=
    Real.rpow_nonneg (walshKhintchineLowerConst_pos p).le p
  have hB_nn : 0 ≤ walshKhintchineUpperConst p ^ p :=
    Real.rpow_nonneg (walshKhintchineUpperConst_pos p).le p
  have hs_p_nn : 0 ≤ s ^ p := Real.rpow_nonneg hs_nn p
  have hg_cont : Continuous (fun t ↦ |g t| ^ p) :=
    (continuous_sum_walshRademacher N a).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hint : Integrable (fun t ↦ |g t| ^ p) cantorMeasure :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlint : eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p =
      ENNReal.ofReal (∫ t, |g t| ^ p ∂cantorMeasure) := by
    rw [eLpNorm_rpow_eq_lintegral (measurable_sum_walshRademacher N a) hp,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hlo := ENNReal.rpow_le_rpow (eLpNorm_sum_walshRademacher_ge hp N a) hp.le
  have hhi := ENNReal.rpow_le_rpow (eLpNorm_sum_walshRademacher_le p N a) hp.le
  change _ ≤ eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p at hlo
  change eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p ≤ _ at hhi
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (walshKhintchineLowerConst_pos p),
    ENNReal.ofReal_rpow_of_nonneg hs_nn hp.le, ← ENNReal.ofReal_mul hA_nn,
    hlint] at hlo
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (walshKhintchineUpperConst_pos p),
    ENNReal.ofReal_rpow_of_nonneg hs_nn hp.le, ← ENNReal.ofReal_mul hB_nn,
    hlint] at hhi
  have hint_nn : 0 ≤ ∫ t, |g t| ^ p ∂cantorMeasure :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) p
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hint_nn).mp hlo,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB_nn hs_p_nn)).mp hhi⟩

/-- Existential Rademacher–Khintchine equivalence on `CantorGroup` for all $0 < p < \infty$. -/
theorem exists_walshRademacher_khintchine {p : ℝ} (hp : 0 < p) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ (N : ℕ) (a : ℕ → ℝ),
      ENNReal.ofReal A * ENNReal.ofReal (Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2)) ≤
        eLpNorm (fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t)
          (ENNReal.ofReal p) cantorMeasure ∧
      eLpNorm (fun t ↦ ∑ n ∈ Finset.range (N + 1), a n * walshRademacher n t)
          (ENNReal.ofReal p) cantorMeasure ≤
        ENNReal.ofReal B * ENNReal.ofReal (Real.sqrt (∑ n ∈ Finset.range (N + 1), (a n) ^ 2)) :=
  ⟨walshKhintchineLowerConst p, walshKhintchineUpperConst p, walshKhintchineLowerConst_pos p,
    walshKhintchineLowerConst_le_upperConst hp,
    fun N a ↦ ⟨eLpNorm_sum_walshRademacher_ge hp N a, eLpNorm_sum_walshRademacher_le p N a⟩⟩

namespace DyadicMartingale

private lemma measurable_uncurry_conjTransform (N : ℕ) (F : DyadicMartingale) :
    Measurable (uncurry fun t x ↦ F.conjTransform t N x) := by
  change Measurable fun p : CantorGroup × CantorGroup ↦ F.conjTransform p.1 N p.2
  simp_rw [conjTransform_apply]
  exact Finset.measurable_sum _ fun n _ ↦
    ((measurable_walshRademacher n).comp measurable_fst).mul
      ((F.measurable_diff n).comp measurable_snd)

/-- Finite-horizon lower Khintchine–Tonelli bound for `DyadicMartingale.conjTransform`. -/
theorem lintegral_eLpNorm_conjTransform_ge {p : ℝ} (hp : 0 < p) (N : ℕ) (F : DyadicMartingale) :
    ENNReal.ofReal (walshKhintchineLowerConst p ^ p) *
        eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p ≤
      ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p ∂cantorMeasure := by
  have hswap : ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p
      ∂cantorMeasure =
      ∫⁻ x, ∫⁻ t, ‖F.conjTransform t N x‖ₑ ^ p ∂cantorMeasure ∂cantorMeasure :=
    (lintegral_congr fun t ↦ eLpNorm_rpow_eq_lintegral ((F.conjTransform t).measurable N) hp).trans
      (lintegral_lintegral_swap
        ((measurable_uncurry_conjTransform N F).eNorm.pow_const p).aemeasurable)
  rw [hswap, eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp,
    ← lintegral_const_mul _ ((F.measurable_quadVarN N).pow_const p).ennreal_ofReal]
  refine lintegral_mono fun x ↦ ?_
  have hpt := ENNReal.rpow_le_rpow (eLpNorm_sum_walshRademacher_ge hp N (fun n ↦ F.diff n x)) hp.le
  change _ ≤ eLpNorm (fun t ↦ ∑ n ∈ Finset.range (N + 1), F.diff n x * walshRademacher n t)
    (ENNReal.ofReal p) cantorMeasure ^ p at hpt
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (walshKhintchineLowerConst_pos p),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp.le,
    ← quadVarN_def N F x,
    eLpNorm_rpow_eq_lintegral (measurable_sum_walshRademacher N (fun n ↦ F.diff n x)) hp] at hpt
  refine hpt.trans_eq (lintegral_congr fun t ↦ ?_)
  simp_rw [conjTransform_apply, mul_comm (walshRademacher _ t)]

/-- Finite-horizon upper Khintchine–Tonelli bound for `DyadicMartingale.conjTransform`. -/
theorem lintegral_eLpNorm_conjTransform_le {p : ℝ} (hp : 0 < p) (N : ℕ) (F : DyadicMartingale) :
    ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p ∂cantorMeasure ≤
      ENNReal.ofReal (walshKhintchineUpperConst p ^ p) *
        eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
  have hswap : ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p
      ∂cantorMeasure =
      ∫⁻ x, ∫⁻ t, ‖F.conjTransform t N x‖ₑ ^ p ∂cantorMeasure ∂cantorMeasure :=
    (lintegral_congr fun t ↦ eLpNorm_rpow_eq_lintegral ((F.conjTransform t).measurable N) hp).trans
      (lintegral_lintegral_swap
        ((measurable_uncurry_conjTransform N F).eNorm.pow_const p).aemeasurable)
  rw [hswap, eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp,
    ← lintegral_const_mul _ ((F.measurable_quadVarN N).pow_const p).ennreal_ofReal]
  refine lintegral_mono fun x ↦ ?_
  have hpt := ENNReal.rpow_le_rpow (eLpNorm_sum_walshRademacher_le p N (fun n ↦ F.diff n x)) hp.le
  change eLpNorm (fun t ↦ ∑ n ∈ Finset.range (N + 1), F.diff n x * walshRademacher n t)
    (ENNReal.ofReal p) cantorMeasure ^ p ≤ _ at hpt
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (walshKhintchineUpperConst_pos p),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp.le,
    ← quadVarN_def N F x,
    eLpNorm_rpow_eq_lintegral (measurable_sum_walshRademacher N (fun n ↦ F.diff n x)) hp] at hpt
  refine (lintegral_congr fun t ↦ ?_).trans_le hpt
  simp_rw [conjTransform_apply, mul_comm (walshRademacher _ t)]


end DyadicMartingale

end MeasureTheory
