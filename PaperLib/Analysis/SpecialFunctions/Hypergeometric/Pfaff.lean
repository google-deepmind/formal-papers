module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Pfaff Transformations and Half-Line Continuation of Gauss's Hypergeometric Function

This module establishes Pfaff's linear transformations for Gauss's ordinary hypergeometric
function `ordinaryHypergeometric` (`₂F₁`) and constructs its canonical real analytic continuation
`Real.gaussHypergeometric` on the half-line `(-∞, 1)`, proved entirely in Lean with standard
axioms:

1. **Möbius argument identities**: for `x < 1 / 2`, `|x / (x - 1)| < 1`
   (`Real.abs_div_sub_one_lt_one_of_lt_half`), together with the involution
   `(x / (x - 1)) / (x / (x - 1) - 1) = x` and `1 - x / (x - 1) = (1 - x)⁻¹` for `x ≠ 1`.
2. **Pfaff's linear transformations on `(-1, 1 / 2)`**:
   `Real.ordinaryHypergeometric_pfaff_left` and `Real.ordinaryHypergeometric_pfaff_right`, proved
   by expanding `(1 - x) ^ (-a)` and `(1 - x) ^ (-(a + k))` in binomial power series on
   `(-1 / 3, 1 / 3)`, regrouping the absolutely summable double series via Chu–Vandermonde
   (`ordinaryHypergeometric_neg_natCast_one`), and extending across `(-1, 1 / 2)` by uniqueness
   of real-analytic functions.
3. **Canonical half-line continuation (`Real.gaussHypergeometric`)**: piecewise glued via Pfaff's
   transformation on `(-∞, 0]` and the hypergeometric series on `(0, ∞)`, satisfying agreement
   with `ordinaryHypergeometric` on `(-1, 1)`, upper-parameter symmetry on `(-∞, 1)` (via Euler's
   transformation), global Pfaff transformations on `(-∞, 1)`, Euler's left and right Beta
   integral representations on `(-∞, 1)`, real analyticity and `C^∞` smoothness on `(-∞, 1)`,
   the zero-parameter normalization `Real.gaussHypergeometric_zero_left`, and the divergence witness
   at `x = -2` (`Real.gaussHypergeometric_witness_neg_two`).

## Main declarations

* `Real.abs_div_sub_one_lt_one_of_lt_half`, `Real.div_sub_one_involutive`,
  `Real.one_sub_div_sub_one`.
* `Real.ordinaryHypergeometric_pfaff_left`, `Real.ordinaryHypergeometric_pfaff_right`.
* `Real.gaussHypergeometric`, `Real.gaussHypergeometric_def`, `Real.gaussHypergeometric_zero`,
  `Real.gaussHypergeometric_of_nonpos`, `Real.gaussHypergeometric_of_pos`.
* `Real.gaussHypergeometric_eq_ordinaryHypergeometric`, `Real.gaussHypergeometric_symm`,
  `Real.gaussHypergeometric_eq_pfaff_ordinary_left`,
  `Real.gaussHypergeometric_eq_pfaff_ordinary_right`, `Real.gaussHypergeometric_pfaff_left`,
  `Real.gaussHypergeometric_pfaff_right`.
* `Real.gaussHypergeometric_eq_euler_integral_left`,
  `Real.gaussHypergeometric_eq_euler_integral_right`.
* `Real.analyticOnNhd_gaussHypergeometric`, `Real.contDiffOn_gaussHypergeometric`.
* `Real.gaussHypergeometric_zero_left`, `Real.gaussHypergeometric_self_right`,
  `Real.gaussHypergeometric_witness_neg_two`.

## References

* Konstantin A. Rybakov, *On Approximate Representation of Fractional Brownian Motion*,
  arXiv:2503.04575 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Topology
open scoped Nat

namespace Real

/-! ### 1. Möbius Argument Identities -/
section PfaffArg

/-- If `x < 1 / 2`, then the Pfaff-transformed argument `x / (x - 1)` lies in `(-1, 1)`. -/
theorem abs_div_sub_one_lt_one_of_lt_half {x : ℝ} (hx : x < 1 / 2) :
    |x / (x - 1)| < 1 := by
  have hx1 : x - 1 < 0 := by linarith
  rw [abs_div, abs_of_neg hx1, div_lt_one (neg_pos.mpr hx1), abs_lt]
  constructor <;> linarith

/-- The Möbius map `x ↦ x / (x - 1)` is an involution on `ℝ \ {1}`. -/
theorem div_sub_one_involutive {x : ℝ} (hx : x ≠ 1) :
    (x / (x - 1)) / (x / (x - 1) - 1) = x := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hden : x / (x - 1) - 1 ≠ 0 := by
    rw [div_sub_one hx1, show x - (x - 1) = 1 by ring]
    exact div_ne_zero one_ne_zero hx1
  field_simp [hx1, hden]
  ring

/-- For `x ≠ 1`, `1 - x / (x - 1) = (1 - x)⁻¹`. -/
theorem one_sub_div_sub_one {x : ℝ} (hx : x ≠ 1) :
    1 - x / (x - 1) = (1 - x)⁻¹ := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [hx1, h1x]
  ring

private lemma div_sub_one_lt_one {x : ℝ} (hx : x < 1) : x / (x - 1) < 1 := by
  have hx1 : x - 1 < 0 := sub_neg.mpr hx
  rw [← sub_neg, div_sub_one hx1.ne, show x - (x - 1) = 1 by ring]
  exact div_neg_of_pos_of_neg one_pos hx1

end PfaffArg

/-! ### 2. Pfaff's Linear Transformations on `(-1, 1 / 2)` -/
section PfaffLocal

private lemma analyticAt_rpow_const_of_pos {x r : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun y : ℝ ↦ y ^ r) x := by
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ exp (log y * r)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp'
  refine h1.congr ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact (rpow_def_of_pos hy r).symm

private lemma analyticOnNhd_pfaff_rhs (a b c : ℝ) :
    AnalyticOnNhd ℝ
      (fun t : ℝ ↦ (1 - t) ^ (-a) * ordinaryHypergeometric a (c - b) c (t / (t - 1)))
      (Set.Iio (1 / 2 : ℝ)) := by
  intro t ht
  have ht1 : 0 < 1 - t := by linarith [Set.mem_Iio.mp ht]
  have hpow : AnalyticAt ℝ (fun y : ℝ ↦ (1 - y) ^ (-a)) t :=
    (analyticAt_rpow_const_of_pos ht1).comp (analyticAt_const.sub analyticAt_id)
  have hmob : AnalyticAt ℝ (fun y : ℝ ↦ y / (y - 1)) t :=
    analyticAt_id.div (analyticAt_id.sub analyticAt_const) (by linarith [Set.mem_Iio.mp ht])
  have hmem : t / (t - 1) ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact abs_div_sub_one_lt_one_of_lt_half ht
  have hhg : AnalyticAt ℝ (fun y : ℝ ↦ ordinaryHypergeometric a (c - b) c (y / (y - 1))) t :=
    AnalyticAt.comp (f := fun y : ℝ ↦ y / (y - 1))
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a (c - b) c) _ hmem) hmob
  exact hpow.mul hhg

private lemma ascPochhammer_eval_add_nat (m n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + n)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ n).eval (a + m) := by
  have h1 : (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma choose_eq_factorial_mul_inv {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) = (n ! : ℝ) * ((k ! : ℝ)⁻¹ * ((n - k)! : ℝ)⁻¹) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  rw [← hcast]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]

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
  have h := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma summable_norm_ordinaryHypergeometric (a b c : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ |ordinaryHypergeometricCoefficient a b c n| * r ^ n) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ a b c
  have hmem : r ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hr0]

private lemma coeff_growth_bound {f : ℕ → ℝ} {r : ℝ} (hr0 : 0 < r)
    (hf : Summable (fun k : ℕ ↦ |f k| * r ^ k)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |f k| ≤ M * (r⁻¹) ^ k := by
  refine ⟨∑' j : ℕ, |f j| * r ^ j, tsum_nonneg fun _ ↦ by positivity, fun k ↦ ?_⟩
  have hle : |f k| * r ^ k ≤ ∑' j : ℕ, |f j| * r ^ j :=
    hf.le_tsum k fun _ _ ↦ by positivity
  have hrk : 0 < r ^ k := pow_pos hr0 k
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hrk]
  exact hle

private lemma chuVandermonde_sum_div (b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k *
      (ascPochhammer ℝ k).eval (c - b) * ((ascPochhammer ℝ k).eval c)⁻¹ =
      (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c := by
  have hcv := ordinaryHypergeometric_neg_natCast_one (𝕂 := ℝ) n (c - b) (fun j _ ↦ hc j)
  rw [sub_sub_cancel] at hcv
  rw [← hcv, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  rw [tsum_eq_sum (s := range (n + 1))]
  · refine sum_congr rfl fun k _ ↦ ?_
    have hneg_n : (k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(n : ℝ)) =
        (n.choose k : ℝ) * (-1 : ℝ) ^ k := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (n : ℝ) k,
        descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      push_cast
      field_simp [hk_ne]
    simp only [smul_eq_mul, one_pow, mul_one]
    rw [← hneg_n]
  · intro m hm
    have h0 : (ascPochhammer ℝ m).eval (-(n : ℝ)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt (by rw [mem_range, not_lt] at hm; omega)
    simp [h0]

private lemma pfaff_antidiag_term (a b c x : ℝ) {n k : ℕ} (hkn : k ≤ n) :
    ordinaryHypergeometricCoefficient a (c - b) c k * (-x) ^ k *
        ((ascPochhammer ℝ (n - k)).eval (a + k) / ((n - k)! : ℝ) * x ^ (n - k)) =
      ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * x ^ n) *
        ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (c - b) *
          ((ascPochhammer ℝ k).eval c)⁻¹) := by
  have hpoch : (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ (n - k)).eval (a + k) =
      (ascPochhammer ℝ n).eval a := by
    rw [← ascPochhammer_eval_add_nat k (n - k) a, Nat.add_sub_of_le hkn]
  have hxpow : (-x) ^ k * x ^ (n - k) = (-1 : ℝ) ^ k * x ^ n := by
    rw [neg_eq_neg_one_mul x, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
  have hchoose := choose_eq_factorial_mul_inv hkn
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv]
  calc (k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (c - b) *
        ((ascPochhammer ℝ k).eval c)⁻¹ * (-x) ^ k *
        ((ascPochhammer ℝ (n - k)).eval (a + k) * ((n - k)! : ℝ)⁻¹ * x ^ (n - k))
      = ((k ! : ℝ)⁻¹ * ((n - k)! : ℝ)⁻¹) * ((ascPochhammer ℝ k).eval a *
          (ascPochhammer ℝ (n - k)).eval (a + k)) * ((-x) ^ k * x ^ (n - k)) *
          ((ascPochhammer ℝ k).eval (c - b) * ((ascPochhammer ℝ k).eval c)⁻¹) := by ring
    _ = _ := by rw [hpoch, hxpow, hchoose]; field_simp [hn_ne]

private lemma pochhammer_ratio_growth (u c : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, |(ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval c| ≤ M * (r⁻¹) ^ k := by
  refine coeff_growth_bound hr0
    ((summable_norm_ordinaryHypergeometric u 1 c hr0.le hr1).congr fun k ↦ ?_)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, div_eq_mul_inv]
  congr 2; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma pfaff_double_series_summable (a b c x : ℝ) (hx : |x| < 1 / 3) :
    let F : ℕ × ℕ → ℝ := fun km ↦
      ordinaryHypergeometricCoefficient a (c - b) c km.1 * (-x) ^ km.1 *
        ((ascPochhammer ℝ km.2).eval (a + km.1) / (km.2 ! : ℝ) * x ^ km.2)
    Summable F := by
  intro F
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := pochhammer_ratio_growth (c - b) c (r := (2 / 3 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := pochhammer_ratio_growth a 1 (r := (5 / 6 : ℝ))
    (by norm_num) (by norm_num)
  have hgeom : Summable (fun n : ℕ ↦ M₁ * M₂ * (3 * |x|) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith [abs_lt.mp hx])).mul_left (M₁ * M₂)
  have hdiag_sum : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), |F (k, n - k)|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (fun n ↦ ?_) hgeom
    calc ∑ k ∈ range (n + 1), |F (k, n - k)|
        ≤ ∑ k ∈ range (n + 1), (M₁ * M₂ * (6 / 5 : ℝ) ^ n * |x| ^ n) *
              ((n.choose k : ℝ) * (3 / 2 : ℝ) ^ k * (1 : ℝ) ^ (n - k)) := by
          refine sum_le_sum fun k hk ↦ ?_
          dsimp only [F]
          rw [pfaff_antidiag_term a b c x (Nat.lt_succ_iff.mp (mem_range.mp hk)), abs_mul]
          have h1 : |(n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * x ^ n| ≤
              M₂ * (6 / 5 : ℝ) ^ n * |x| ^ n := by
            rw [abs_mul, abs_mul, abs_pow, mul_comm |(n ! : ℝ)⁻¹|, ← abs_mul, ← div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg x) n)
            simpa only [ascPochhammer_eval_one,
              show ((5 / 6 : ℝ)⁻¹) = 6 / 5 by norm_num] using hM₂ n
          have h2 : |(n.choose k : ℝ) * (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (c - b) *
                ((ascPochhammer ℝ k).eval c)⁻¹| ≤
              (n.choose k : ℝ) * (M₁ * (3 / 2 : ℝ) ^ k) := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
              abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, ← abs_mul, ← div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            simpa only [show ((2 / 3 : ℝ)⁻¹) = 3 / 2 by norm_num] using hM₁ k
          refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
          simp only [one_pow, mul_one]; ring
      _ = M₁ * M₂ * (6 / 5 : ℝ) ^ n * |x| ^ n * (3 / 2 + 1 : ℝ) ^ n := by
          rw [← mul_sum, add_pow (3 / 2 : ℝ) 1 n]
          exact congrArg _ (sum_congr rfl fun k _ ↦ by ring)
      _ = M₁ * M₂ * (3 * |x|) ^ n := by
          rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num, mul_assoc (M₁ * M₂),
            mul_assoc (M₁ * M₂), ← mul_pow, ← mul_pow]; ring_nf
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hF_abs : Summable (fun km : ℕ × ℕ ↦ |F km|) := by
    rw [← e.summable_iff]
    change Summable (fun p : (Σ n : ℕ, antidiagonal n) ↦ |F (e p)|)
    rw [summable_sigma_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, hdiag_sum.congr fun n ↦ ?_⟩
    rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ |F (k, m)|),
      ← Finset.sum_coe_sort (antidiagonal n), ← tsum_fintype (L := .unconditional _)]
    rfl
  exact hF_abs.of_norm.congr fun _ ↦ rfl

private lemma ordinaryHypergeometric_pfaff_left_small (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1 / 3) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  have hx1 : |x| < 1 := lt_trans hx (by norm_num)
  have hy1 : |x / (x - 1)| < 1 := abs_div_sub_one_lt_one_of_lt_half (by linarith [(abs_lt.mp hx).2])
  have hx_sub_pos : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hx_ne : x - 1 ≠ 0 := by linarith
  let F : ℕ × ℕ → ℝ := fun km ↦
    ordinaryHypergeometricCoefficient a (c - b) c km.1 * (-x) ^ km.1 *
      ((ascPochhammer ℝ km.2).eval (a + km.1) / (km.2 ! : ℝ) * x ^ km.2)
  have hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ F (k, m)) ((1 - x) ^ (-a) *
      (ordinaryHypergeometricCoefficient a (c - b) c k * (x / (x - 1)) ^ k)) := fun k ↦ by
    have hpow : (1 - x) ^ (-a) * (x / (x - 1)) ^ k = (-x) ^ k * (1 - x) ^ (-(a + k)) := by
      rw [show x / (x - 1) = (-x) * (1 - x)⁻¹ by field_simp [hx_ne, hx_sub_pos.ne']; ring,
        mul_pow, inv_pow, ← Real.rpow_natCast (1 - x) k, ← Real.rpow_neg hx_sub_pos.le,
        ← mul_assoc, mul_comm ((1 - x) ^ (-a)), mul_assoc, ← Real.rpow_add hx_sub_pos,
        show -a + -(k : ℝ) = -(a + k) by ring]
    have htarget : ordinaryHypergeometricCoefficient a (c - b) c k * (-x) ^ k *
          (1 - x) ^ (-(a + k)) = (1 - x) ^ (-a) *
          (ordinaryHypergeometricCoefficient a (c - b) c k * (x / (x - 1)) ^ k) := by
      rw [mul_assoc, ← hpow]; ring
    exact htarget ▸ (hasSum_one_sub_rpow_neg (a + k) hx1).mul_left
      (ordinaryHypergeometricCoefficient a (c - b) c k * (-x) ^ k)
  have hrow_sum : HasSum (fun k : ℕ ↦ ∑' m : ℕ, F (k, m))
      ((1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))) :=
    ((hasSum_ordinaryHypergeometric a (c - b) c
      (by rw [Real.norm_eq_abs]; exact hy1)).mul_left ((1 - x) ^ (-a))).congr_fun
      fun k ↦ (hrow k).tsum_eq
  have hF_summable : Summable F := pfaff_double_series_summable a b c x hx
  have htsum_row : ∑' km : ℕ × ℕ, F km =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
    rw [hF_summable.tsum_prod' (fun k ↦ (hrow k).summable), hrow_sum.tsum_eq]
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have htsum_diag : ∑' km : ℕ × ℕ, F km = ordinaryHypergeometric a b c x := by
    have hsigma : ∑' p : (Σ n : ℕ, antidiagonal n), F (e p) =
        ∑' (n : ℕ) (q : antidiagonal n), F (e ⟨n, q⟩) :=
      (e.summable_iff.mpr hF_summable).tsum_sigma' (fun n ↦ (hasSum_fintype _).summable)
    rw [← e.tsum_eq F, hsigma]
    have hdiag_eq : ∀ n : ℕ, ∑' q : antidiagonal n, F (e ⟨n, q⟩) =
        ordinaryHypergeometricCoefficient a b c n * x ^ n := fun n ↦ by
      have hcoe : (∑ q : antidiagonal n, F (e ⟨n, q⟩)) = ∑ km ∈ antidiagonal n, F km :=
        Finset.sum_coe_sort (antidiagonal n) F
      rw [tsum_fintype, hcoe, Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ F (k, m))]
      calc ∑ k ∈ range (n + 1), F (k, n - k)
          = ∑ k ∈ range (n + 1), ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * x ^ n) *
              ((n.choose k : ℝ) * (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (c - b) *
                ((ascPochhammer ℝ k).eval c)⁻¹) :=
            sum_congr rfl fun k hk ↦
              pfaff_antidiag_term a b c x (Nat.lt_succ_iff.mp (mem_range.mp hk))
        _ = ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * x ^ n) *
              ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c) := by
            rw [← mul_sum, chuVandermonde_sum_div b hc n]
        _ = ordinaryHypergeometricCoefficient a b c n * x ^ n := by
            simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv]; ring
    simp_rw [hdiag_eq]
    exact (hasSum_ordinaryHypergeometric a b c (by rw [Real.norm_eq_abs]; exact hx1)).tsum_eq
  exact htsum_diag.symm.trans htsum_row

/-- **Pfaff's first linear transformation** on `(-1, 1 / 2)`: for `c + n ≠ 0` (`∀ n : ℕ`) and
`-1 < x < 1 / 2`,
`ordinaryHypergeometric a b c x =`
`(1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))`. -/
theorem ordinaryHypergeometric_pfaff_left (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx_lo : -1 < x) (hx_hi : x < 1 / 2) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  have hlhs_an : AnalyticOnNhd ℝ (ordinaryHypergeometric a b c : ℝ → ℝ)
      (Set.Ioo (-1 : ℝ) (1 / 2)) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).mono fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨ht.1, by linarith [ht.2]⟩
  have hrhs_an : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ (1 - t) ^ (-a) * ordinaryHypergeometric a (c - b) c (t / (t - 1)))
      (Set.Ioo (-1 : ℝ) (1 / 2)) :=
    (analyticOnNhd_pfaff_rhs a b c).mono fun t ht ↦ ht.2
  have hev : (ordinaryHypergeometric a b c : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (1 - t) ^ (-a) * ordinaryHypergeometric a (c - b) c (t / (t - 1)) := by
    have hball : Metric.ball (0 : ℝ) (1 / 3) ∈ 𝓝 (0 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
    filter_upwards [hball] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact ordinaryHypergeometric_pfaff_left_small a b hc ht
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hlhs_an hrhs_an isPreconnected_Ioo
    ⟨by norm_num, by norm_num⟩ hev ⟨hx_lo, hx_hi⟩

/-- **Pfaff's second linear transformation** on `(-1, 1 / 2)`: for `c + n ≠ 0` (`∀ n : ℕ`) and
`-1 < x < 1 / 2`,
`ordinaryHypergeometric a b c x =`
`(1 - x) ^ (-b) * ordinaryHypergeometric (c - a) b c (x / (x - 1))`. -/
theorem ordinaryHypergeometric_pfaff_right (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx_lo : -1 < x) (hx_hi : x < 1 / 2) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (-b) * ordinaryHypergeometric (c - a) b c (x / (x - 1)) := by
  rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_pfaff_left b a hc hx_lo hx_hi,
    ordinaryHypergeometric_symm (c := c)]

end PfaffLocal

/-! ### 3. Canonical Real Analytic Continuation on `(-∞, 1)` -/
section Continuation

/-- Canonical real analytic continuation of Gauss's ordinary hypergeometric function
`₂F₁(a, b; c; x)` to `(-∞, 1)`, glued via Pfaff's transformation on `(-∞, 0]` and the power
series `ordinaryHypergeometric` on `(0, ∞)`. -/
def gaussHypergeometric (a b c x : ℝ) : ℝ :=
  if x ≤ 0 then (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))
  else ordinaryHypergeometric a b c x

/-- Defining piecewise formula for `Real.gaussHypergeometric`. -/
theorem gaussHypergeometric_def (a b c x : ℝ) :
    gaussHypergeometric a b c x =
      if x ≤ 0 then (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))
      else ordinaryHypergeometric a b c x := by
  rw [gaussHypergeometric]

/-- Origin evaluation `Real.gaussHypergeometric a b c 0 = 1`. -/
@[simp, grind =]
theorem gaussHypergeometric_zero (a b c : ℝ) : gaussHypergeometric a b c 0 = 1 := by
  simp [gaussHypergeometric_def]

/-- Evaluation of `Real.gaussHypergeometric` on `(-∞, 0]` via Pfaff's formula.
Tagged `@[grind =]` rather than `@[simp]` so `gaussHypergeometric_zero` stays in `simpNF`. -/
@[grind =]
theorem gaussHypergeometric_of_nonpos (a b c : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gaussHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  simp [gaussHypergeometric_def, hx]

/-- Evaluation of `Real.gaussHypergeometric` on `(0, ∞)` by the hypergeometric power series. -/
@[simp, grind =]
theorem gaussHypergeometric_of_pos (a b c : ℝ) {x : ℝ} (hx : 0 < x) :
    gaussHypergeometric a b c x = ordinaryHypergeometric a b c x := by
  simp [gaussHypergeometric_def, hx.not_ge]

/-- On the open unit interval `(-1, 1)`, `Real.gaussHypergeometric` agrees with
`ordinaryHypergeometric` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem gaussHypergeometric_eq_ordinaryHypergeometric (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) :
    gaussHypergeometric a b c x = ordinaryHypergeometric a b c x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [gaussHypergeometric_of_nonpos _ _ _ hx0]
    exact (ordinaryHypergeometric_pfaff_left a b hc (abs_lt.mp hx).1 (by linarith)).symm
  · exact gaussHypergeometric_of_pos _ _ _ hx0

/-- **Upper-parameter symmetry** of `Real.gaussHypergeometric` on `(-∞, 1)` whenever
`c + n ≠ 0` for all `n : ℕ`. -/
theorem gaussHypergeometric_symm (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : x < 1) :
    gaussHypergeometric a b c x = gaussHypergeometric b a c x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · have hy : |x / (x - 1)| < 1 := abs_div_sub_one_lt_one_of_lt_half (by linarith)
    have h1x_pos : 0 < 1 - x := by linarith
    have heul := ordinaryHypergeometric_euler_transform a (c - b) hc hy
    rw [show c - a - (c - b) = b - a by ring, show c - (c - b) = b by ring,
      one_sub_div_sub_one (by linarith), ordinaryHypergeometric_symm (c - a) b c] at heul
    rw [gaussHypergeometric_of_nonpos _ _ _ hx0, gaussHypergeometric_of_nonpos _ _ _ hx0, heul,
      ← mul_assoc, inv_rpow h1x_pos.le, ← rpow_neg h1x_pos.le, ← rpow_add h1x_pos,
      show -a + -(b - a) = -b by ring]
  · rw [gaussHypergeometric_of_pos _ _ _ hx0, gaussHypergeometric_of_pos _ _ _ hx0,
      ordinaryHypergeometric_symm]

/-- On `(-∞, 1 / 2)`, `Real.gaussHypergeometric` satisfies Pfaff's first transformation into
`ordinaryHypergeometric` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem gaussHypergeometric_eq_pfaff_ordinary_left (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : x < 1 / 2) :
    gaussHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · exact gaussHypergeometric_of_nonpos _ _ _ hx0
  · rw [gaussHypergeometric_of_pos _ _ _ hx0]
    exact ordinaryHypergeometric_pfaff_left a b hc (by linarith) hx

/-- On `(-∞, 1 / 2)`, `Real.gaussHypergeometric` satisfies Pfaff's second transformation into
`ordinaryHypergeometric` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem gaussHypergeometric_eq_pfaff_ordinary_right (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : x < 1 / 2) :
    gaussHypergeometric a b c x =
      (1 - x) ^ (-b) * ordinaryHypergeometric (c - a) b c (x / (x - 1)) := by
  rw [gaussHypergeometric_symm a b hc (by linarith),
    gaussHypergeometric_eq_pfaff_ordinary_left b a hc hx, ordinaryHypergeometric_symm]

/-- **Pfaff's first linear transformation on `(-∞, 1)`**: for all `a, b, c : ℝ` and `x < 1`,
`gaussHypergeometric a b c x = (1 - x) ^ (-a) * gaussHypergeometric a (c - b) c (x / (x - 1))`. -/
theorem gaussHypergeometric_pfaff_left (a b c : ℝ) {x : ℝ} (hx : x < 1) :
    gaussHypergeometric a b c x =
      (1 - x) ^ (-a) * gaussHypergeometric a (c - b) c (x / (x - 1)) := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hy_pos : 0 < x / (x - 1) := div_pos_of_neg_of_neg hx_neg (sub_neg.mpr hx)
    rw [gaussHypergeometric_of_nonpos _ _ _ hx_neg.le,
      gaussHypergeometric_of_pos _ _ _ hy_pos]
  · simp
  · have hy_neg : x / (x - 1) < 0 := div_neg_of_pos_of_neg hx_pos (sub_neg.mpr hx)
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx
    rw [gaussHypergeometric_of_pos _ _ _ hx_pos,
      gaussHypergeometric_of_nonpos _ _ _ hy_neg.le,
      one_sub_div_sub_one hx.ne, div_sub_one_involutive hx.ne, sub_sub_cancel,
      ← mul_assoc, inv_rpow h1x_pos.le, ← rpow_neg h1x_pos.le, ← rpow_add h1x_pos,
      add_neg_cancel, rpow_zero, one_mul]

/-- **Pfaff's second linear transformation on `(-∞, 1)`**: for `c + n ≠ 0` (`∀ n : ℕ`) and
`x < 1`, `gaussHypergeometric a b c x =`
`(1 - x) ^ (-b) * gaussHypergeometric (c - a) b c (x / (x - 1))`. -/
theorem gaussHypergeometric_pfaff_right (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : x < 1) :
    gaussHypergeometric a b c x =
      (1 - x) ^ (-b) * gaussHypergeometric (c - a) b c (x / (x - 1)) := by
  rw [gaussHypergeometric_symm a b hc hx, gaussHypergeometric_pfaff_left b a c hx,
    gaussHypergeometric_symm b (c - a) hc (div_sub_one_lt_one hx)]

end Continuation

/-! ### 4. Euler's Beta Integral Representations and Smoothness on `(-∞, 1)` -/
section IntegralAndRegularity

/-- **Euler's left Beta integral representation on `(-∞, 1)`**: for `0 < a < c` and `x < 1`,
`gaussHypergeometric a b c x = (Γ(c) / (Γ(a) * Γ(c - a))) *`
`∫ t in Set.Ioo 0 1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)`. -/
theorem gaussHypergeometric_eq_euler_integral_left {a : ℝ} (b : ℝ) {c x : ℝ}
    (ha : 0 < a) (hac : a < c) (hx : x < 1) :
    gaussHypergeometric a b c x =
      (Gamma c / (Gamma a * Gamma (c - a))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b) := by
  have hc_pos : 0 < c := ha.trans hac
  have hc_nat : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  rcases le_or_gt x 0 with hx0 | hx0
  · have hy : |x / (x - 1)| < 1 := abs_div_sub_one_lt_one_of_lt_half (by linarith)
    have hca : 0 < c - a := sub_pos.mpr hac
    have heul := ordinaryHypergeometric_eq_euler_integral b hca (sub_lt_self c ha) hy
    rw [show c - (c - a) = a by ring, mul_comm (Gamma (c - a)) (Gamma a)] at heul
    rw [gaussHypergeometric_eq_pfaff_ordinary_right a b hc_nat (by linarith), heul,
      ← mul_assoc, mul_comm ((1 - x) ^ (-b)), mul_assoc, ← intervalIntegral.integral_const_mul]
    have hcongr : Set.EqOn
        (fun s : ℝ ↦ (1 - x) ^ (-b) *
          (s ^ (c - a - 1) * (1 - s) ^ (a - 1) * (1 - (x / (x - 1)) * s) ^ (-b)))
        (fun s : ℝ ↦ (1 - s) ^ (a - 1) * (1 - (1 - s)) ^ (c - a - 1) *
          (1 - x * (1 - s)) ^ (-b)) (Set.uIcc 0 1) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hys_pos : 0 < 1 - x / (x - 1) * s := by
        have : x / (x - 1) * s ≤ x / (x - 1) :=
          mul_le_of_le_one_right (div_nonneg_of_nonpos hx0 (by linarith)) hs.2
        linarith [div_sub_one_lt_one hx]
      have hmul : (1 - x) ^ (-b) * (1 - x / (x - 1) * s) ^ (-b) =
          (1 - x * (1 - s)) ^ (-b) := by
        rw [← mul_rpow (by linarith : (0 : ℝ) ≤ 1 - x) hys_pos.le]
        congr 1; field_simp [(by linarith : x - 1 ≠ 0)]; ring
      dsimp only; rw [sub_sub_cancel]
      linear_combination s ^ (c - a - 1) * (1 - s) ^ (a - 1) * hmul
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)) 1,
      sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  · have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx⟩
    rw [gaussHypergeometric_of_pos _ _ _ hx0,
      ordinaryHypergeometric_eq_euler_integral b ha hac hx_abs,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **Euler's right Beta integral representation on `(-∞, 1)`**: for `0 < b < c` and `x < 1`,
`gaussHypergeometric a b c x = (Γ(c) / (Γ(b) * Γ(c - b))) *`
`∫ t in Set.Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)`. -/
theorem gaussHypergeometric_eq_euler_integral_right (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : x < 1) :
    gaussHypergeometric a b c x =
      (Gamma c / (Gamma b * Gamma (c - b))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  have hc_pos : 0 < c := hb.trans hbc
  rw [gaussHypergeometric_symm a b (fun n ↦ by positivity) hx,
    gaussHypergeometric_eq_euler_integral_left a hb hbc hx]

/-- `Real.gaussHypergeometric a b c` is real-analytic on `(-∞, 1)` whenever `c + m ≠ 0`
for all `m : ℕ`. -/
theorem analyticOnNhd_gaussHypergeometric (a b : ℝ) {c : ℝ} (hc : ∀ m : ℕ, c + m ≠ 0) :
    AnalyticOnNhd ℝ (gaussHypergeometric a b c) (Set.Iio 1) := by
  intro x hx
  rcases lt_or_ge x (1 / 2) with hx_half | hx_half
  · have h_ev : gaussHypergeometric a b c =ᶠ[𝓝 x]
        fun t : ℝ ↦ (1 - t) ^ (-a) * ordinaryHypergeometric a (c - b) c (t / (t - 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx_half] with t ht
      exact gaussHypergeometric_eq_pfaff_ordinary_left a b hc ht
    exact (analyticOnNhd_pfaff_rhs a b c x hx_half).congr h_ev.symm
  · have hx_pos : 0 < x := by linarith
    have hx_ball : x ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact hx
    have h_ev : gaussHypergeometric a b c =ᶠ[𝓝 x] ordinaryHypergeometric a b c := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t ht
      exact gaussHypergeometric_of_pos _ _ _ ht
    exact ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c) x hx_ball).congr h_ev.symm

/-- `Real.gaussHypergeometric a b c` is `C^n`-smooth (in particular `C^∞`-smooth) on `(-∞, 1)`
whenever `c + m ≠ 0` for all `m : ℕ`. -/
theorem contDiffOn_gaussHypergeometric (a b : ℝ) {c : ℝ} (hc : ∀ m : ℕ, c + m ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (gaussHypergeometric a b c) (Set.Iio 1) :=
  ((analyticOnNhd_gaussHypergeometric a b hc).contDiffOn isOpen_Iio.uniqueDiffOn).of_le le_top

end IntegralAndRegularity

/-! ### 5. Specializations and Sharpness Witnesses -/
section Specializations

private lemma ordinaryHypergeometric_zero_left (b c x : ℝ) :
    ordinaryHypergeometric 0 b c x = 1 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_single 0]
  · simp
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
      have h0 : (ascPochhammer ℝ (m + 1)).eval 0 = 0 := by
        rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
        simp
      simp [h0]

/-- Zero first-parameter evaluation `Real.gaussHypergeometric 0 b c x = 1`. -/
@[simp, grind =]
theorem gaussHypergeometric_zero_left (b c x : ℝ) : gaussHypergeometric 0 b c x = 1 := by
  by_cases hx : x ≤ 0
  · simp [gaussHypergeometric_of_nonpos _ _ _ hx, ordinaryHypergeometric_zero_left]
  · rw [gaussHypergeometric_of_pos _ _ _ (lt_of_not_ge hx), ordinaryHypergeometric_zero_left]

/-- Diagonal lower-parameter identity `Real.gaussHypergeometric a b b x = (1 - x) ^ (-a)` on
`(-∞, 1)` whenever `b + n ≠ 0` for all `n : ℕ`. -/
theorem gaussHypergeometric_self_right (a b : ℝ) {x : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (hx : x < 1) :
    gaussHypergeometric a b b x = (1 - x) ^ (-a) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [gaussHypergeometric_of_nonpos _ _ _ hx0, sub_self, ordinaryHypergeometric_symm,
      ordinaryHypergeometric_zero_left, mul_one]
  · have hx_abs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx
    rw [gaussHypergeometric_of_pos _ _ _ hx0]
    refine (hasSum_ordinaryHypergeometric a b b
      (by simpa [Real.norm_eq_abs] using hx_abs)).unique ?_
    refine (hasSum_one_sub_rpow_neg a hx_abs).congr_fun fun n ↦ ?_
    have hbn_ne : (ascPochhammer ℝ n).eval b ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hbk⟩
      exact hb k (by linear_combination hbk)
    simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv]
    field_simp [hbn_ne]

/-- **Sharpness witness outside the unit disk**: at `(a, b, c, x) = (1, 1, 1, -2)`, the
analytic continuation evaluates to `gaussHypergeometric 1 1 1 (-2) = 1 / 3`, whereas the raw
hypergeometric power series diverges and takes the totalized value
`ordinaryHypergeometric 1 1 1 (-2) = 0`. -/
theorem gaussHypergeometric_witness_neg_two :
    gaussHypergeometric 1 1 1 (-2) = 1 / 3 ∧
      ordinaryHypergeometric (1 : ℝ) 1 1 (-2 : ℝ) = 0 := by
  constructor
  · rw [gaussHypergeometric_self_right 1 1 (fun n ↦ by positivity) (by norm_num)]
    norm_num
  · rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    have hgeom : (fun n : ℕ ↦ ((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval 1 *
        (ascPochhammer ℝ n).eval 1 * ((ascPochhammer ℝ n).eval 1)⁻¹) • (-2 : ℝ) ^ n) =
        fun n : ℕ ↦ (-2 : ℝ) ^ n := by
      ext n
      have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      simp only [smul_eq_mul, ascPochhammer_eval_one]
      field_simp [hfac_ne]
    rw [hgeom, tsum_eq_zero_of_not_summable]
    rw [summable_geometric_iff_norm_lt_one]
    norm_num

end Specializations

end Real

end
