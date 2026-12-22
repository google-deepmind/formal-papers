module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Complex Euler and Pfaff Transformations, Generalized Convergence, and Power-Weighted Derivatives

This module develops reusable complex and real hypergeometric transformations, convergence criteria,
and power-weighted analytic differentiation formulas:

1. **Complex Euler and Pfaff transformations**:
   - complex negative binomial series `Complex.hasSum_one_sub_cpow_neg` on `‖w‖ < 1`;
   - complex Pfaff transformation `Complex.ordinaryHypergeometric_pfaff_transform` and
     `Complex.ordinaryHypergeometric_pfaff_transform_right` on `‖z‖ < 1` with `‖z / (z - 1)‖ < 1`,
     the terminating polynomial Pfaff identity
     `Complex.ordinaryHypergeometric_neg_natCast_pfaff_transform` on `ℂ \ {1}`, and the real
     counterpart `Real.ordinaryHypergeometric_pfaff_transform`;
   - complex Euler transformation `Complex.ordinaryHypergeometric_euler_transform` on `‖z‖ < 1`.
2. **Generalized hypergeometric bridges, convergence, and cancellation**
   (`Hypergeometric.generalized`):
   - Kummer bridge `Hypergeometric.generalized_one_one_eq_kummerM` and permutation symmetries
     `Hypergeometric.generalized_comp_perm_upper`, `Hypergeometric.generalized_comp_perm_lower`;
   - entireness for `p < q + 1` (`Hypergeometric.analyticOnNhd_generalized_of_lt`) and for
     terminating series (`Hypergeometric.analyticOnNhd_generalized_of_neg_natCast`);
   - non-terminating divergence for `p > q + 1` and `z ≠ 0`
     (`Hypergeometric.not_summable_generalizedCoeff_of_gt`);
   - boundary convergence for `p = q + 1` at `z = 1`
     (`Hypergeometric.summable_norm_generalizedCoeff_one`) and `z = -1`
     (`Hypergeometric.tendsto_sum_range_generalizedCoeff_neg_one`);
   - upper-lower parameter cancellation `Hypergeometric.generalized_cancel_head` and
     `Hypergeometric.generalized_cancel_head_of_neg_natCast`.
3. **Iterated differentiation of power-weighted analytic power series**:
   - `Complex.hasSum_eulerThetaOp_ball`, `Complex.hasSum_iteratedDeriv_cpow_mul_powerSeries`,
     `Complex.iteratedDeriv_cpow_mul_powerSeries`,
     `Complex.hasSum_iteratedDeriv_zpow_mul_powerSeries`,
     `Complex.iteratedDeriv_zpow_mul_powerSeries`, `Complex.hasSum_iteratedDeriv_powerSeries`,
     `Complex.iteratedDeriv_powerSeries`, and `Complex.iteratedDeriv_pow_mul_powerSeries`.

## Main declarations

* `Complex.hasSum_one_sub_cpow_neg`, `Complex.slitPlane_one_sub_of_norm_lt_one`,
  `Complex.re_one_sub_pos_of_norm_lt_one`, `Complex.norm_div_sub_one_lt_one_iff`,
  `Complex.ordinaryHypergeometric_pfaff_transform`,
  `Complex.ordinaryHypergeometric_pfaff_transform_right`,
  `Complex.ordinaryHypergeometric_neg_natCast_pfaff_transform`,
  `Complex.ordinaryHypergeometric_euler_transform`, `Real.ordinaryHypergeometric_pfaff_transform`.
* `Hypergeometric.generalized_one_one_eq_kummerM`, `Hypergeometric.generalized_comp_perm_upper`,
  `Hypergeometric.generalized_comp_perm_lower`, `Hypergeometric.summable_generalizedCoeff_of_lt`,
  `Hypergeometric.hasSum_generalized_of_lt`, `Hypergeometric.analyticOnNhd_generalized_of_lt`,
  `Hypergeometric.analyticOnNhd_generalized_of_neg_natCast`,
  `Hypergeometric.not_summable_generalizedCoeff_of_gt`,
  `Hypergeometric.summable_norm_generalizedCoeff_one`,
  `Hypergeometric.tendsto_sum_range_generalizedCoeff_neg_one`,
  `Hypergeometric.generalized_cancel_head`,
  `Hypergeometric.generalized_cancel_head_of_neg_natCast`.
* `Complex.hasSum_eulerThetaOp_ball`, `Complex.hasSum_iteratedDeriv_cpow_mul_powerSeries`,
  `Complex.iteratedDeriv_cpow_mul_powerSeries`,
  `Complex.hasSum_iteratedDeriv_zpow_mul_powerSeries`,
  `Complex.iteratedDeriv_zpow_mul_powerSeries`, `Complex.hasSum_iteratedDeriv_powerSeries`,
  `Complex.iteratedDeriv_powerSeries`, `Complex.iteratedDeriv_pow_mul_powerSeries`.
* `Hypergeometric.ordinaryHypergeometric_pfaff_transform_witness`,
  `Hypergeometric.not_summable_two_zero_witness`.

## References

* Hayato Motohashi, *Differentiation identities for hypergeometric functions*, arXiv:2212.04271
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

/-! ### 1. Complex Euler and Pfaff Transformations -/

namespace Complex

private lemma ascPochhammer_div_factorial_eq_multichoose {K : Type*} [Field K] [CharZero K]
    (a : K) (n : ℕ) :
    (ascPochhammer K n).eval a / (n ! : K) = Ring.multichoose a n := by
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
  have hn : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [div_eq_iff hn, ← hmc, mul_comm]

/-- **Complex negative binomial series on `‖w‖ < 1`**:
`∑' n, (a)_n / n! * w ^ n = (1 - w) ^ (-a)`. -/
theorem hasSum_one_sub_cpow_neg (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) ((1 - w) ^ (-a)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) hw
  rw [one_div, ← cpow_neg] at h
  exact h.congr_fun fun n ↦ by rw [ascPochhammer_div_factorial_eq_multichoose]

/-- If `‖z‖ < 1`, then `(1 - z).re > 0`. -/
theorem re_one_sub_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  have hzr : z.re < 1 := lt_of_le_of_lt (re_le_norm z) hz
  simp only [sub_re, one_re]
  linarith

/-- If `‖z‖ < 1`, then `1 - z ∈ Complex.slitPlane`. -/
theorem slitPlane_one_sub_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ slitPlane :=
  Or.inl (re_one_sub_pos_of_norm_lt_one hz)

/-- For `z ≠ 1`, `‖z / (z - 1)‖ < 1` if and only if `z.re < 1 / 2`. -/
theorem norm_div_sub_one_lt_one_iff {z : ℂ} (hz : z ≠ 1) :
    ‖z / (z - 1)‖ < 1 ↔ z.re < 1 / 2 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hz1), ← sq_lt_sq₀ (norm_nonneg z) (norm_nonneg _),
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, sub_zero]
  constructor <;> intro h <;> linarith

private lemma ascPochhammer_eval_add_nat_complex (m n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  have h1 : (X + (m : ℂ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma norm_ascPochhammer_le_real_add_one (a : ℂ) (j : ℕ) :
    ‖(ascPochhammer ℂ j).eval a‖ ≤ (ascPochhammer ℝ j).eval (‖a‖ + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hle : ‖a + (j : ℂ)‖ ≤ (‖a‖ + 1) + (j : ℝ) := by
      have h1 := norm_add_le a (j : ℂ)
      rw [norm_natCast] at h1
      linarith
    exact mul_le_mul ih hle (norm_nonneg _) (ascPochhammer_pos j (‖a‖ + 1) (by positivity)).le

private lemma real_hasSum_one_sub_rpow_neg (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / (n ! : ℝ) * r ^ n) ((1 - r) ^ (-a)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := a) hr
  rw [one_div, ← Real.rpow_neg (by linarith [(abs_lt.mp hr).2])] at h
  exact h.congr_fun fun n ↦ by rw [ascPochhammer_div_factorial_eq_multichoose]

private def pfaffDoubleTerm (a b c z : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((-1 : ℂ) ^ p.1 * ordinaryHypergeometricCoefficient a (c - b) c p.1) *
    ((ascPochhammer ℂ p.2).eval (a + p.1) / (p.2 ! : ℂ)) * z ^ (p.1 + p.2)

private lemma summable_pfaffDoubleTerm_norm (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable (fun p : ℕ × ℕ ↦ ‖pfaffDoubleTerm a b c z p‖) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have h1z_norm : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
  have hz_sub_pos : 0 < 1 - ‖z‖ := by linarith
  have hq : ‖z‖ / (1 - ‖z‖) < 1 := (div_lt_one hz_sub_pos).mpr (by linarith)
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  have hpoch_le : ∀ k j : ℕ, ‖(ascPochhammer ℂ j).eval (a + k)‖ ≤
      (ascPochhammer ℝ j).eval (‖a‖ + 1 + k) := fun k j ↦ by
    refine (norm_ascPochhammer_le_real_add_one (a + k) j).trans ?_
    have hle : ‖a + (k : ℂ)‖ + 1 ≤ ‖a‖ + 1 + (k : ℝ) := by
      have h1 := norm_add_le a (k : ℂ); rw [norm_natCast] at h1; linarith
    clear h1z_norm hz_sub_pos hq
    induction j with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hpos_m : 0 ≤ (ascPochhammer ℝ m).eval (‖a‖ + 1 + (k : ℝ)) :=
        (ascPochhammer_pos m (‖a‖ + 1 + (k : ℝ)) (by positivity)).le
      exact mul_le_mul ih (by linarith) (by positivity) hpos_m
  have hinner : ∀ k : ℕ, Summable (fun j : ℕ ↦ ‖pfaffDoubleTerm a b c z (k, j)‖) := fun k ↦ by
    have hreal := (real_hasSum_one_sub_rpow_neg (‖a‖ + 1 + k)
      (by rwa [abs_of_nonneg (norm_nonneg z)])).summable
    refine (hreal.mul_left ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k *
      z ^ k‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    have h1 : ‖pfaffDoubleTerm a b c z (k, j)‖ =
        ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k‖ *
          (‖(ascPochhammer ℂ j).eval (a + k)‖ / (j ! : ℝ) * ‖z‖ ^ j) := by
      simp only [pfaffDoubleTerm, pow_add, norm_mul, norm_div, norm_pow, Complex.norm_natCast]; ring
    rw [h1]; have := hpoch_le k j; gcongr
  refine ⟨hinner, ?_⟩
  have houter : Summable (fun k : ℕ ↦ ‖ordinaryHypergeometricCoefficient a (c - b) c k‖ *
      (‖z‖ / (1 - ‖z‖)) ^ k) := by
    have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a (c - b) c
    have hmem : ((‖z‖ / (1 - ‖z‖) : ℝ) : ℂ) ∈
        Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a (c - b) c).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg z) hz_sub_pos.le)]
        exact ENNReal.ofReal_lt_one.mpr hq)
    refine ((ordinaryHypergeometricSeries ℂ a (c - b) c).summable_norm_apply hmem).congr
      fun k ↦ ?_
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg z) hz_sub_pos.le)]
  refine (houter.mul_left ((1 - ‖z‖) ^ (-(‖a‖ + 1)))).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hmaj : ∑' j : ℕ, ‖pfaffDoubleTerm a b c z (k, j)‖ ≤
      ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k‖ *
        (1 - ‖z‖) ^ (-(‖a‖ + 1 + k)) := by
    have hreal := real_hasSum_one_sub_rpow_neg (‖a‖ + 1 + k)
      (by rwa [abs_of_nonneg (norm_nonneg z)])
    rw [← hreal.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (hinner k) (hreal.summable.mul_left _)
    have h1 : ‖pfaffDoubleTerm a b c z (k, j)‖ =
        ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k‖ *
          (‖(ascPochhammer ℂ j).eval (a + k)‖ / (j ! : ℝ) * ‖z‖ ^ j) := by
      simp only [pfaffDoubleTerm, pow_add, norm_mul, norm_div, norm_pow, Complex.norm_natCast]; ring
    rw [h1]; have := hpoch_le k j; gcongr
  refine hmaj.trans_eq ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    show -(‖a‖ + 1 + (k : ℝ)) = -(‖a‖ + 1) + -(k : ℝ) by ring,
    Real.rpow_add hz_sub_pos, Real.rpow_neg hz_sub_pos.le, Real.rpow_neg hz_sub_pos.le,
    Real.rpow_natCast, div_pow]
  ring

private lemma tsum_pfaffDoubleTerm_eq_rhs (a b c : ℂ) {z : ℂ} (hz1 : ‖z‖ < 1)
    (hz_div : ‖z / (z - 1)‖ < 1) :
    (∑' k : ℕ, ∑' j : ℕ, pfaffDoubleTerm a b c z (k, j)) =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  have h1z_ne : 1 - z ≠ 0 := slitPlane_ne_zero (slitPlane_one_sub_of_norm_lt_one hz1)
  have hterm : ∀ k : ℕ, (∑' j : ℕ, pfaffDoubleTerm a b c z (k, j)) =
      (1 - z) ^ (-a) *
        (ordinaryHypergeometricCoefficient a (c - b) c k * (z / (z - 1)) ^ k) := by
    intro k
    have hbin := ((hasSum_one_sub_cpow_neg (a + k) hz1).mul_left
      ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k)).tsum_eq
    have hpow : (1 - z) ^ (-(a + k)) = (1 - z) ^ (-a) * (1 - z) ^ (-(k : ℤ)) := by
      rw [← cpow_intCast, ← cpow_add _ _ h1z_ne]; congr 1; push_cast; ring
    have hzdiv : (-1 : ℂ) ^ k * z ^ k * (1 - z) ^ (-(k : ℤ)) = (z / (z - 1)) ^ k := by
      have h1k : (1 - z) ^ k ≠ 0 := pow_ne_zero k h1z_ne
      have hnegk : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      rw [zpow_neg, zpow_natCast, div_pow, show z - 1 = (-1 : ℂ) * (1 - z) by ring, mul_pow]
      field_simp [h1k, hnegk]; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    calc ∑' j : ℕ, pfaffDoubleTerm a b c z (k, j)
        = ∑' j : ℕ, ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k) *
            ((ascPochhammer ℂ j).eval (a + k) / (j ! : ℂ) * z ^ j) := by
          congr 1; ext j; dsimp only [pfaffDoubleTerm]; rw [pow_add]; ring
      _ = ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k) *
            (1 - z) ^ (-(a + k)) := hbin
      _ = (1 - z) ^ (-a) *
            (ordinaryHypergeometricCoefficient a (c - b) c k * (z / (z - 1)) ^ k) := by
          rw [hpow]; linear_combination
            ((1 - z) ^ (-a) * ordinaryHypergeometricCoefficient a (c - b) c k) * hzdiv
  simp_rw [hterm, tsum_mul_left]
  rw [(hasSum_ordinaryHypergeometric a (c - b) c hz_div).tsum_eq]

private lemma tsum_pfaffDoubleTerm_eq_lhs (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz1 : ‖z‖ < 1) (hF_sum : Summable (pfaffDoubleTerm a b c z)) :
    (∑' p : ℕ × ℕ, pfaffDoubleTerm a b c z p) = ordinaryHypergeometric a b c z := by
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.val, s.1 - s.2.val)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
        have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
        refine Sigma.ext hn ?_; exact (Fin.heq_ext_iff (congrArg Nat.succ hn)).mpr rfl
      right_inv := fun ⟨k, j⟩ ↦ by simp }
  have hsum_sig : HasSum (fun s : Σ n : ℕ, Fin (n + 1) ↦ pfaffDoubleTerm a b c z (e s))
      (∑' p : ℕ × ℕ, pfaffDoubleTerm a b c z p) :=
    (Equiv.hasSum_iff e).mpr hF_sum.hasSum
  have hsig_eq : (∑' p : ℕ × ℕ, pfaffDoubleTerm a b c z p) =
      ∑' n : ℕ, ∑ k : Fin (n + 1), pfaffDoubleTerm a b c z (k.val, n - k.val) := by
    rw [← hsum_sig.tsum_eq, hsum_sig.summable.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    congr 1; ext n; exact tsum_fintype _
  rw [hsig_eq, ← (hasSum_ordinaryHypergeometric a b c hz1).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcv := ordinaryHypergeometric_neg_natCast_one (𝕂 := ℂ) n (c - b) fun j _ ↦ hc j
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_sum (s := range (n + 1)) (fun k hk ↦ by
      have hlt : n < k := by rw [mem_range, not_lt] at hk; omega
      rw [ascPochhammer_eval_neg_natCast_of_lt hlt]; simp)] at hcv
  have hcv' : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
      (ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c =
      (ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c := by
    rw [show c - (c - b) = b by ring] at hcv
    rw [← hcv]; refine sum_congr rfl fun k _ ↦ ?_
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k
    rw [div_eq_iff hk_ne] at hneg
    simp only [smul_eq_mul, one_pow, mul_one]; rw [hneg]; field_simp [hk_ne]
  have hfin : ∑ k : Fin (n + 1), pfaffDoubleTerm a b c z (k.val, n - k.val) =
      ∑ k ∈ range (n + 1), pfaffDoubleTerm a b c z (k, n - k) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ pfaffDoubleTerm a b c z (k, n - k)) n.succ
  rw [hfin]
  have hterm_n : ∀ k ∈ range (n + 1), pfaffDoubleTerm a b c z (k, n - k) =
      ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n) *
        ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (c - b) /
          (ascPochhammer ℂ k).eval c) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have ha_split : (ascPochhammer ℂ n).eval a =
        (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ (n - k)).eval (a + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_eval_add_nat_complex]
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hch : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hfac_eq : (n ! : ℂ) * ((k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹) = (n.choose k : ℂ) := by
      rw [← hch]; field_simp [hk_ne, hnk_ne]
    dsimp only [pfaffDoubleTerm]
    rw [Nat.add_sub_cancel' hkn, ordinaryHypergeometricCoefficient, ha_split, ← hfac_eq]
    field_simp [hn_ne, hk_ne, hnk_ne]
  calc ∑ k ∈ range (n + 1), pfaffDoubleTerm a b c z (k, n - k)
      = ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n) *
          ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c := by
        rw [mul_sum]; exact sum_congr rfl hterm_n
    _ = ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n) *
          ((ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c) := by rw [hcv']
    _ = ordinaryHypergeometricCoefficient a b c n * z ^ n := by
        simp only [ordinaryHypergeometricCoefficient]; ring

private lemma ordinaryHypergeometric_pfaff_transform_half (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have h1z_norm : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
  have hz_sub_pos : 0 < 1 - ‖z‖ := by linarith
  have hz_div : ‖z / (z - 1)‖ < 1 := by
    rw [norm_div, norm_sub_rev]
    calc ‖z‖ / ‖1 - z‖ ≤ ‖z‖ / (1 - ‖z‖) :=
          div_le_div_of_nonneg_left (norm_nonneg z) hz_sub_pos h1z_norm
      _ < 1 := (div_lt_one hz_sub_pos).mpr (by linarith)
  have hF_sum : Summable (pfaffDoubleTerm a b c z) :=
    (summable_pfaffDoubleTerm_norm a b c hz).of_norm
  have hF_col : ∀ k : ℕ, Summable (fun j : ℕ ↦ pfaffDoubleTerm a b c z (k, j)) := fun k ↦
    hF_sum.comp_injective (Prod.mk_right_injective k)
  rw [← tsum_pfaffDoubleTerm_eq_lhs a b hc hz1 hF_sum, hF_sum.tsum_prod' hF_col]
  exact tsum_pfaffDoubleTerm_eq_rhs a b c hz1 hz_div

/-- **Complex Pfaff transformation**: for `a, b, c : ℂ` with `c + n ≠ 0` (`∀ n : ℕ`), if
`‖z‖ < 1` and `‖z / (z - 1)‖ < 1`, then
`₂F₁(a, b; c; z) = (1 - z) ^ (-a) * ₂F₁(a, c - b; c; z / (z - 1))`. -/
theorem ordinaryHypergeometric_pfaff_transform (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  let U : Set ℂ := Metric.ball 0 1 ∩ {w : ℂ | w.re < 1 / 2}
  have hU_pre : IsPreconnected U :=
    ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt (1 / 2))).isPreconnected
  have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have hzU : z ∈ U := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz,
    (norm_div_sub_one_lt_one_iff hz_ne1).mp hz'⟩
  have h0U : (0 : ℂ) ∈ U := ⟨Metric.mem_ball_self zero_lt_one, by norm_num⟩
  have hf_ana : AnalyticOnNhd ℂ (ordinaryHypergeometric a b c) U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c).mono Set.inter_subset_left
  have hg_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1))) U := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw1; exact lt_irrefl 1 hw1
    have hw_div : ‖w / (w - 1)‖ < 1 := (norm_div_sub_one_lt_one_iff hw_ne1).mpr hw.2
    have hpow : AnalyticAt ℂ (fun u : ℂ ↦ (1 - u) ^ (-a)) w :=
      (analyticAt_const.sub analyticAt_id).cpow analyticAt_const
        (slitPlane_one_sub_of_norm_lt_one hw1)
    have hdiv : AnalyticAt ℂ (fun u : ℂ ↦ u / (u - 1)) w :=
      analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw_ne1)
    have h2F1 : AnalyticAt ℂ (ordinaryHypergeometric a (c - b) c) (w / (w - 1)) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (c - b) c _
        (by simpa [Metric.mem_ball, dist_zero_right] using hw_div)
    have hcomp : AnalyticAt ℂ
        (fun u : ℂ ↦ ordinaryHypergeometric a (c - b) c (u / (u - 1))) w :=
      AnalyticAt.comp h2F1 hdiv
    exact hpow.mul hcomp
  have hev : (ordinaryHypergeometric a b c) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ordinaryHypergeometric_pfaff_transform_half a b hc hw
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hU_pre h0U hev hzU

/-- **Symmetric complex Pfaff transformation**: for `a, b, c : ℂ` with `c + n ≠ 0` (`∀ n : ℕ`),
`‖z‖ < 1`, and `‖z / (z - 1)‖ < 1`,
`₂F₁(a, b; c; z) = (1 - z) ^ (-b) * ₂F₁(c - a, b; c; z / (z - 1))`. -/
theorem ordinaryHypergeometric_pfaff_transform_right (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-b) * ordinaryHypergeometric (c - a) b c (z / (z - 1)) := by
  rw [ordinaryHypergeometric_symm a b c, ordinaryHypergeometric_pfaff_transform b a hc hz hz',
    ordinaryHypergeometric_symm b (c - a) c]

/-- **Terminating polynomial Pfaff transformation** over `ℂ \ {1}`: for `m : ℕ` and
`c + k ≠ 0` (`∀ k < m`), `₂F₁(-m, b; c; z) = (1 - z) ^ m * ₂F₁(-m, c - b; c; z / (z - 1))`
for every `z ≠ 1`. -/
theorem ordinaryHypergeometric_neg_natCast_pfaff_transform (m : ℕ) (b : ℂ) {c : ℂ}
    (hc : ∀ k < m, c + k ≠ 0) {z : ℂ} (hz : z ≠ 1) :
    ordinaryHypergeometric (-(m : ℂ)) b c z =
      (1 - z) ^ (m : ℂ) * ordinaryHypergeometric (-(m : ℂ)) (c - b) c (z / (z - 1)) := by
  have htrunc : ∀ (u w : ℂ), ordinaryHypergeometric (-(m : ℂ)) u c w =
      ∑ k ∈ range (m + 1), (-1 : ℂ) ^ k * (m.choose k : ℂ) *
        ((ascPochhammer ℂ k).eval u / (ascPochhammer ℂ k).eval c) * w ^ k := by
    intro u w
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_sum (s := range (m + 1))]
    · refine sum_congr rfl fun k _ ↦ ?_
      have hneg := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) m k
      simp only [smul_eq_mul]; rw [← hneg]; ring
    · intro k hk
      have hlt : m < k := Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [ascPochhammer_eval_neg_natCast_of_lt hlt]
      simp
  rw [cpow_natCast, htrunc b z, htrunc (c - b) (z / (z - 1)), mul_sum]
  have hz1_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hbin : ∀ k ∈ range (m + 1), (1 - z) ^ m * ((-1 : ℂ) ^ k * (m.choose k : ℂ) *
      ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) * (z / (z - 1)) ^ k) =
      ∑ j ∈ range (m - k + 1), (m.choose k : ℂ) * ((m - k).choose j : ℂ) *
        ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
        (-1 : ℂ) ^ j * z ^ (k + j) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1zm : (1 - z) ^ m * (-1 : ℂ) ^ k * (z / (z - 1)) ^ k =
        (1 - z) ^ (m - k) * z ^ k := by
      have hmk : (1 - z) ^ m = (1 - z) ^ (m - k) * (1 - z) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      rw [hmk, div_pow, show z - 1 = (-1 : ℂ) * (1 - z) by ring, mul_pow]
      field_simp [pow_ne_zero k hz1_ne, pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)]
    have hpow : (1 - z) ^ (m - k) = ∑ j ∈ range (m - k + 1),
        ((m - k).choose j : ℂ) * (-1 : ℂ) ^ j * z ^ j := by
      rw [show 1 - z = (-z) + 1 by ring, add_pow]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    calc (1 - z) ^ m * ((-1 : ℂ) ^ k * (m.choose k : ℂ) *
            ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) * (z / (z - 1)) ^ k)
        = ((1 - z) ^ m * (-1 : ℂ) ^ k * (z / (z - 1)) ^ k) *
            ((m.choose k : ℂ) * ((ascPochhammer ℂ k).eval (c - b) /
              (ascPochhammer ℂ k).eval c)) := by ring
      _ = ((1 - z) ^ (m - k) * z ^ k) *
            ((m.choose k : ℂ) * ((ascPochhammer ℂ k).eval (c - b) /
              (ascPochhammer ℂ k).eval c)) := by rw [h1zm]
      _ = (m.choose k : ℂ) * ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
            z ^ k * ∑ j ∈ range (m - k + 1), ((m - k).choose j : ℂ) * (-1 : ℂ) ^ j * z ^ j := by
          rw [hpow]; ring
      _ = _ := by rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [sum_congr rfl hbin]
  have hreidx : ∑ k ∈ range (m + 1), ∑ j ∈ range (m - k + 1), (m.choose k : ℂ) *
      ((m - k).choose j : ℂ) * ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
      (-1 : ℂ) ^ j * z ^ (k + j) =
      ∑ n ∈ range (m + 1), ∑ k ∈ range (n + 1), (m.choose n : ℂ) * (n.choose k : ℂ) *
        ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
        (-1 : ℂ) ^ (n - k) * z ^ n := by
    have hL1 : ∀ k ∈ range (m + 1), ∑ j ∈ range (m - k + 1), (m.choose k : ℂ) *
        ((m - k).choose j : ℂ) * ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
        (-1 : ℂ) ^ j * z ^ (k + j) =
        ∑ n ∈ Ico k (m + 1), (m.choose n : ℂ) * (n.choose k : ℂ) *
          ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
          (-1 : ℂ) ^ (n - k) * z ^ n := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [sum_Ico_eq_sum_range, show m + 1 - k = m - k + 1 by omega]
      refine sum_congr rfl fun j hj ↦ ?_
      have hcomb : (m.choose k : ℂ) * ((m - k).choose j : ℂ) =
          (m.choose (k + j) : ℂ) * ((k + j).choose k : ℂ) := by
        have h1 := Nat.choose_mul (n := m) (k := k + j) (s := k) (Nat.le_add_right k j)
        rw [Nat.add_sub_cancel_left] at h1
        simpa only [Nat.cast_mul, mul_comm] using congrArg (Nat.cast : ℕ → ℂ) h1.symm
      rw [Nat.add_sub_cancel_left]
      linear_combination ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c *
        (-1 : ℂ) ^ j * z ^ (k + j)) * hcomb
    rw [sum_congr rfl hL1]; simp_rw [range_eq_Ico]; rw [sum_Ico_Ico_comm]
  rw [hreidx]
  refine sum_congr rfl fun n hn ↦ ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have hcv := ordinaryHypergeometric_neg_natCast_one (𝕂 := ℂ) n (c - b) fun k hk ↦
    hc k (lt_of_lt_of_le hk hnm)
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_sum (s := range (n + 1)) (fun k hk ↦ by
      have hlt : n < k := by rw [mem_range, not_lt] at hk; omega
      rw [ascPochhammer_eval_neg_natCast_of_lt hlt]
      simp)] at hcv
  rw [show c - (c - b) = b by ring] at hcv
  have hcv' : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
      ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) =
      (ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c := by
    rw [← hcv]; refine sum_congr rfl fun k _ ↦ ?_
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k
    rw [div_eq_iff hk_ne] at hneg
    simp only [smul_eq_mul, one_pow, mul_one]
    rw [hneg]; field_simp [hk_ne]
  have hsign : ∑ k ∈ range (n + 1), (m.choose n : ℂ) * (n.choose k : ℂ) *
      ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) *
      (-1 : ℂ) ^ (n - k) * z ^ n =
      (-1 : ℂ) ^ n * (m.choose n : ℂ) * z ^ n *
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
          ((ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) := by
    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hp : (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
      rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
    rw [← hp]; ring
  rw [hsign, hcv']; ring

/-- **Complex Euler transformation**: for `a, b, c : ℂ` with `c + n ≠ 0` (`∀ n : ℕ`) and
`‖z‖ < 1`, `₂F₁(a, b; c; z) = (1 - z) ^ (c - a - b) * ₂F₁(c - a, c - b; c; z)`. -/
theorem ordinaryHypergeometric_euler_transform (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c z := by
  have hf_ana : AnalyticOnNhd ℂ (ordinaryHypergeometric (𝔸 := ℂ) a b c) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c
  have hg_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (1 - w) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c w)
      (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hpow : AnalyticAt ℂ (fun u : ℂ ↦ (1 - u) ^ (c - a - b)) w :=
      (analyticAt_const.sub analyticAt_id).cpow analyticAt_const
        (slitPlane_one_sub_of_norm_lt_one hw1)
    exact hpow.mul (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (c - a) (c - b) c w hw)
  have hev : (ordinaryHypergeometric (𝔸 := ℂ) a b c) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (1 - w) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 3))] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1 : ‖w‖ < 1 := lt_trans hw (by norm_num)
    have hw_half : w.re < 1 / 2 := lt_of_le_of_lt (re_le_norm w) (lt_trans hw (by norm_num))
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw1; exact lt_irrefl 1 hw1
    have hw_div1 : ‖w / (w - 1)‖ < 1 := (norm_div_sub_one_lt_one_iff hw_ne1).mpr hw_half
    have hw_1sub : 1 - w ≠ 0 := slitPlane_ne_zero (slitPlane_one_sub_of_norm_lt_one hw1)
    have hww : (w / (w - 1)) / ((w / (w - 1)) - 1) = w := by
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
      field_simp [hw1']; ring
    have h1w_eq : 1 - w / (w - 1) = (1 - w)⁻¹ := by
      have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
      field_simp [hw1', hw_1sub]; ring
    have hw_div2 : ‖(w / (w - 1)) / ((w / (w - 1)) - 1)‖ < 1 := by rwa [hww]
    have harg : (1 - w).arg ≠ Real.pi := fun h ↦ by
      linarith [(arg_eq_pi_iff.mp h).1, re_one_sub_pos_of_norm_lt_one hw1]
    rw [ordinaryHypergeometric_pfaff_transform a b hc hw1 hw_div1,
      ordinaryHypergeometric_pfaff_transform_right a (c - b) hc hw_div1 hw_div2,
      hww, h1w_eq, inv_cpow (1 - w) (-(c - b)) harg,
      cpow_neg (1 - w) (c - b), inv_inv, ← mul_assoc, ← cpow_add _ _ hw_1sub,
      show -a + (c - b) = c - a - b by ring]
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana (convex_ball (0 : ℂ) 1).isPreconnected
    (Metric.mem_ball_self zero_lt_one) hev (by simpa [Metric.mem_ball, dist_zero_right] using hz)

end Complex

namespace Real

/-- **Real Pfaff transformation**: for `a, b, c : ℝ` with `c + n ≠ 0` (`∀ n : ℕ`), `-1 < x`, and
`x < 1 / 2`, `₂F₁(a, b; c; x) = (1 - x) ^ (-a) * ₂F₁(a, c - b; c; x / (x - 1))`. -/
theorem ordinaryHypergeometric_pfaff_transform (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1 / 2) :
    ordinaryHypergeometric a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx₁, by linarith⟩
  have hx_div : ‖(x : ℂ) / ((x : ℂ) - 1)‖ < 1 :=
    (Complex.norm_div_sub_one_lt_one_iff (by exact_mod_cast (by linarith : x ≠ 1))).mpr
      (by simpa using hx₂)
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hC := Complex.ordinaryHypergeometric_pfaff_transform (a : ℂ) (b : ℂ) hcC hx_norm hx_div
  have hcast_coe : ∀ (u v w y : ℝ),
      ordinaryHypergeometric (u : ℂ) (v : ℂ) (w : ℂ) (y : ℂ) =
        ((ordinaryHypergeometric u v w y : ℝ) : ℂ) := by
    intro u v w y
    rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [smul_eq_mul]
    push_cast
    have hpoch : ∀ r : ℝ, Complex.ofReal ((ascPochhammer ℝ n).eval r) =
        (ascPochhammer ℂ n).eval (r : ℂ) := fun r ↦ by
      change Complex.ofRealHom ((ascPochhammer ℝ n).eval r) = _
      rw [← Polynomial.eval_map_apply, ascPochhammer_map]
      rfl
    rw [hpoch u, hpoch v, hpoch w]
  have h1x : 0 ≤ 1 - x := by linarith
  have hpow : ((1 : ℂ) - (x : ℂ)) ^ (-(a : ℂ)) = (((1 - x) ^ (-a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg, Complex.ofReal_cpow h1x]
  rw [hcast_coe a b c x, hpow, ← Complex.ofReal_sub,
    show (x : ℂ) / ((x : ℂ) - 1) = ((x / (x - 1) : ℝ) : ℂ) by push_cast; rfl,
    hcast_coe a (c - b) c (x / (x - 1)), ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

end Real

/-! ### 2. Generalized Hypergeometric Bridges, Convergence, and Cancellation -/

namespace Hypergeometric

/-- Identification of `Hypergeometric.generalized ![a] ![c] z` with `Complex.kummerM a c z`. -/
theorem generalized_one_one_eq_kummerM (a c z : ℂ) :
    generalized ![a] ![c] z = Complex.kummerM a c z := by
  rw [generalized_def, Complex.kummerM_def]
  refine tsum_congr fun k ↦ ?_
  simp only [generalizedCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero]
  ring

/-- `Hypergeometric.generalized` is invariant under permuting the upper parameters. -/
theorem generalized_comp_perm_upper {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (σ : Equiv.Perm (Fin p)) :
    generalized (a ∘ σ) b z = generalized a b z := by
  simp_rw [generalized_def, generalizedCoeff_comp_perm_upper]

/-- `Hypergeometric.generalized` is invariant under permuting the lower parameters. -/
theorem generalized_comp_perm_lower {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (τ : Equiv.Perm (Fin q)) :
    generalized a (b ∘ τ) z = generalized a b z := by
  simp_rw [generalized_def, generalizedCoeff_comp_perm_lower]

/-- When `p < q + 1` and `NonResonantLower b`, `generalizedCoeff a b z` is summable for every
`z : ℂ`. -/
theorem summable_generalizedCoeff_of_lt {p q : ℕ} (hpq : p < q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) (z : ℂ) :
    Summable (generalizedCoeff a b z) := by
  have hcard : (Multiset.ofList (List.ofFn a)).card ≤ (Multiset.ofList (List.ofFn b)).card := by
    simp; omega
  have hs := ((Complex.regularizedHGFunSeries
    (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).summable (x := z) (by
      rw [Complex.radius_regularizedHGFunSeries_eq_top hcard]; exact ENNReal.coe_lt_top)).mul_left
    (∏ j : Fin q, Complex.Gamma (b j))
  refine hs.congr fun k ↦ ?_
  rw [← gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z k hb]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  ring

/-- `HasSum` representation of `generalized a b z` on all of `ℂ` when `p < q + 1` under
`NonResonantLower b`. -/
theorem hasSum_generalized_of_lt {p q : ℕ} (hpq : p < q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) (z : ℂ) :
    HasSum (fun k : ℕ ↦ generalizedCoeff a b 1 k * z ^ k) (generalized a b z) := by
  rw [generalized_def]
  exact (summable_generalizedCoeff_of_lt hpq a hb z).hasSum.congr_fun fun k ↦
    (generalizedCoeff_eq_mul_pow a b z k).symm

/-- When `p < q + 1` and `NonResonantLower b`, `generalized a b` is entire on `ℂ`. -/
theorem analyticOnNhd_generalized_of_lt {p q : ℕ} (hpq : p < q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) :
    AnalyticOnNhd ℂ (generalized a b) Set.univ := by
  have hfun : generalized a b = fun z ↦
      (∏ j : Fin q, Complex.Gamma (b j)) *
        Complex.regularizedHGFun
          (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b)) z :=
    funext fun z ↦ generalized_eq_gamma_prod_mul_regularizedHGFun a hb z
  have hcard : (Multiset.ofList (List.ofFn a)).card ≤ (Multiset.ofList (List.ofFn b)).card := by
    simp; omega
  rw [hfun]
  exact analyticOnNhd_const.mul (Complex.analyticOnNhd_regularizedHGFun_of_card_le hcard)

/-- When an upper parameter `a i₀` is a nonpositive integer `-(M : ℂ)`, `generalized a b` equals a
finite polynomial and is entire on `ℂ` for all `p, q : ℕ`. -/
theorem analyticOnNhd_generalized_of_neg_natCast {p q M : ℕ} {a : Fin p → ℂ} (b : Fin q → ℂ)
    {i₀ : Fin p} (ha : a i₀ = -(M : ℂ)) :
    AnalyticOnNhd ℂ (generalized a b) Set.univ := by
  have hfun : generalized a b = fun z ↦
      ∑ k ∈ range (M + 1), generalizedCoeff a b 1 k * z ^ k := by
    ext z
    rw [← terminatingGeneralized_eq_generalized b z ha, terminatingGeneralized_def]
    exact sum_congr rfl fun k _ ↦ generalizedCoeff_eq_mul_pow a b z k
  rw [hfun]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ ↦ analyticOnNhd_const.mul (analyticOnNhd_id.pow k)

private lemma isEquivalent_add_const_natCast (c : ℂ) :
    (fun k : ℕ ↦ c + (k : ℂ)) ~[atTop] fun k : ℕ ↦ (k : ℂ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hq : Tendsto (fun k : ℕ ↦ c / (k : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact ((tendsto_const_nhds (x := ‖c‖)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun k ↦ by simp
  have hadd := (tendsto_const_nhds (x := (1 : ℂ))).add hq
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [Pi.div_apply]; field_simp [hk']; ring

/-- When `p > q + 1`, none of `a i` is a nonpositive integer, `NonResonantLower b`, and `z ≠ 0`, the
generalized hypergeometric series diverges (`¬ Summable (generalizedCoeff a b z)`). -/
theorem not_summable_generalizedCoeff_of_gt {p q : ℕ} (hpq : q + 1 < p) {a : Fin p → ℂ}
    (ha : ∀ i : Fin p, ∀ m : ℕ, a i ≠ -(m : ℂ)) {b : Fin q → ℂ} (hb : NonResonantLower b)
    {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable (generalizedCoeff a b z) := by
  intro hs
  have htend0 : Tendsto (fun k : ℕ ↦ ‖generalizedCoeff a b z k‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero.norm
  have hne : ∀ k : ℕ, generalizedCoeff a b z k ≠ 0 := fun k ↦ by
    rw [generalizedCoeff_def]
    refine div_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ ?_) (pow_ne_zero k hz))
      (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
        (prod_ne_zero_iff.mpr fun j _ ↦ ?_))
    · rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact ha i m (by linear_combination hm)
    · rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
      exact hb j m (by linear_combination hm)
  have hratio_eq : (fun k : ℕ ↦ generalizedCoeff a b z (k + 1) / generalizedCoeff a b z k) ~[atTop]
      fun k : ℕ ↦ z * (k : ℂ) ^ (p - (q + 1)) := by
    have hnum : (fun k : ℕ ↦ ∏ i : Fin p, (a i + k)) ~[atTop] fun k : ℕ ↦ (k : ℂ) ^ p := by
      simpa [prod_const, card_fin] using
        Asymptotics.IsEquivalent.finsetProd (s := (univ : Finset (Fin p)))
          fun i _ ↦ isEquivalent_add_const_natCast (a i)
    have hden : (fun k : ℕ ↦ ((k : ℂ) + 1) * ∏ j : Fin q, (b j + k)) ~[atTop]
        fun k : ℕ ↦ (k : ℂ) ^ (q + 1) := by
      have h1 : (fun k : ℕ ↦ (k : ℂ) + 1) ~[atTop] fun k : ℕ ↦ (k : ℂ) := by
        simpa [add_comm] using isEquivalent_add_const_natCast 1
      have h2 : (fun k : ℕ ↦ ∏ j : Fin q, (b j + k)) ~[atTop] fun k : ℕ ↦ (k : ℂ) ^ q := by
        simpa [prod_const, card_fin] using
          Asymptotics.IsEquivalent.finsetProd (s := (univ : Finset (Fin q)))
            fun j _ ↦ isEquivalent_add_const_natCast (b j)
      exact ((h1.mul h2).congr_left (Eventually.of_forall fun k ↦ by rfl)).congr_right
        (Eventually.of_forall fun k ↦ by simp only [Pi.mul_apply, pow_succ'])
    refine ((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ z)).mul
      (hnum.div hden)).congr_left ?_ |>.congr_right ?_
    · refine Eventually.of_forall fun k ↦ ?_
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simp only [Pi.mul_apply, Pi.div_apply]
      rw [generalizedCoeff_succ_div_self a b z k (hne k) hk1 fun j ↦ hb j k]
      ring
    · filter_upwards [eventually_ne_atTop 0] with k hk
      have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hpow_split : (k : ℂ) ^ p = (k : ℂ) ^ (p - (q + 1)) * (k : ℂ) ^ (q + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      simp only [Pi.mul_apply, Pi.div_apply]
      rw [hpow_split]; field_simp [pow_ne_zero (q + 1) hk']
  have hnorm_atTop : Tendsto (fun k : ℕ ↦ ‖z * (k : ℂ) ^ (p - (q + 1))‖) atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (p - (q + 1))) atTop atTop :=
      (tendsto_pow_atTop (by omega : p - (q + 1) ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using
      hpow.const_mul_atTop (norm_pos_iff.mpr hz)
  have hratio_atTop : Tendsto (fun k : ℕ ↦ ‖generalizedCoeff a b z (k + 1)‖ /
      ‖generalizedCoeff a b z k‖) atTop atTop := by
    have hne_rhs : ∀ᶠ k : ℕ in atTop, z * (k : ℂ) ^ (p - (q + 1)) ≠ 0 := by
      filter_upwards [eventually_ne_atTop 0] with k hk
      exact mul_ne_zero hz (pow_ne_zero _ (Nat.cast_ne_zero.mpr hk))
    have hq_lim : Tendsto (fun k : ℕ ↦ ‖generalizedCoeff a b z (k + 1)‖ /
          ‖generalizedCoeff a b z k‖ / ‖z * (k : ℂ) ^ (p - (q + 1))‖) atTop (𝓝 1) := by
      simpa [Pi.div_apply, norm_div, norm_one] using
        ((Asymptotics.isEquivalent_iff_tendsto_one hne_rhs).mp hratio_eq).norm
    exact (Asymptotics.isEquivalent_of_tendsto_one hq_lim).symm.tendsto_atTop hnorm_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hratio_atTop.eventually_ge_atTop 1)
  have hmono : ∀ n : ℕ, ‖generalizedCoeff a b z K‖ ≤ ‖generalizedCoeff a b z (K + n)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk := hK (K + n) (by omega)
      have hpos : 0 < ‖generalizedCoeff a b z (K + n)‖ := norm_pos_iff.mpr (hne (K + n))
      rw [one_le_div hpos] at hk
      exact ih.trans (by simpa [Nat.add_assoc] using hk)
  have hposK : 0 < ‖generalizedCoeff a b z K‖ := norm_pos_iff.mpr (hne K)
  have hlim : Tendsto (fun n : ℕ ↦ ‖generalizedCoeff a b z (K + n)‖) atTop (𝓝 0) :=
    htend0.comp (by simpa only [add_comm] using tendsto_add_atTop_nat K)
  have hge := ge_of_tendsto hlim (Eventually.of_forall hmono)
  linarith

private lemma prod_cpow_eq_cpow_sum {n : ℕ} {k : ℂ} (hk : k ≠ 0) (f : Fin n → ℂ) :
    (∏ i : Fin n, k ^ f i) = k ^ (∑ i : Fin n, f i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i ↦ f i.succ), ← Complex.cpow_add _ _ hk]

private lemma generalizedCoeff_one_isEquivalent {p q : ℕ} (hpq : p = q + 1) {a : Fin p → ℂ}
    (ha : ∀ i : Fin p, ∀ m : ℕ, a i ≠ -(m : ℂ)) {b : Fin q → ℂ} (hb : NonResonantLower b) :
    (fun k : ℕ ↦ generalizedCoeff a b 1 k) ~[atTop] fun k : ℕ ↦
      ((∏ j : Fin q, Complex.Gamma (b j)) / ∏ i : Fin p, Complex.Gamma (a i)) *
        (k : ℂ) ^ ((∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1) := by
  have hb' : ∀ j : Fin q, ∀ m : ℕ, b j ≠ -(m : ℂ) := fun j m h ↦ hb j m (by linear_combination h)
  have hGa : ∀ i : Fin p, Complex.Gamma (a i) ≠ 0 := fun i ↦ Complex.Gamma_ne_zero (ha i)
  have hGb : ∀ j : Fin q, Complex.Gamma (b j) ≠ 0 := fun j ↦ Complex.Gamma_ne_zero (hb' j)
  have hnum_eq : (fun k : ℕ ↦ ∏ i : Fin p, Complex.Gamma ((k : ℂ) + 1 + (a i - 1))) ~[atTop]
      fun k : ℕ ↦ ∏ i : Fin p, ((k : ℂ) ^ (a i - 1) * (k ! : ℂ)) :=
    Asymptotics.IsEquivalent.finsetProd fun i _ ↦
      Complex.isEquivalent_Gamma_natCast_add_one_add (a i - 1)
  have hden_eq : (fun k : ℕ ↦
        (k ! : ℂ) * ∏ j : Fin q, Complex.Gamma ((k : ℂ) + 1 + (b j - 1))) ~[atTop]
      fun k : ℕ ↦ (k ! : ℂ) * ∏ j : Fin q, ((k : ℂ) ^ (b j - 1) * (k ! : ℂ)) :=
    Asymptotics.IsEquivalent.refl.mul
      (Asymptotics.IsEquivalent.finsetProd fun j _ ↦
        Complex.isEquivalent_Gamma_natCast_add_one_add (b j - 1))
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      (∏ j : Fin q, Complex.Gamma (b j)) / ∏ i : Fin p, Complex.Gamma (a i))).mul
    (hnum_eq.div hden_eq)
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hGak : ∀ i : Fin p, Complex.Gamma (a i + k) =
        (ascPochhammer ℂ k).eval (a i) * Complex.Gamma (a i) := fun i ↦
      (div_eq_iff (hGa i)).mp (Complex.Gamma_add_nat_div_Gamma_eq (a i) (ha i))
    have hGbk : ∀ j : Fin q, Complex.Gamma (b j + k) =
        (ascPochhammer ℂ k).eval (b j) * Complex.Gamma (b j) := fun j ↦
      (div_eq_iff (hGb j)).mp (Complex.Gamma_add_nat_div_Gamma_eq (b j) (hb' j))
    have hGa_prod : (∏ i : Fin p, Complex.Gamma (a i)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ ↦ hGa i
    have hGb_prod : (∏ j : Fin q, Complex.Gamma (b j)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ ↦ hGb j
    have hpoch_b : (∏ j : Fin q, (ascPochhammer ℂ k).eval (b j)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩
        exact hb j m (by linear_combination hm)
    have hk_fac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply, generalizedCoeff_def, one_pow, mul_one]
    have harg_a : ∀ i : Fin p, (k : ℂ) + 1 + (a i - 1) = a i + k := fun i ↦ by ring
    have harg_b : ∀ j : Fin q, (k : ℂ) + 1 + (b j - 1) = b j + k := fun j ↦ by ring
    simp_rw [harg_a, harg_b, hGak, hGbk, prod_mul_distrib]
    field_simp [hGa_prod, hGb_prod, hpoch_b, hk_fac]
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hk_fac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply, prod_mul_distrib, prod_const, card_fin]
    have hpow_fac : (k ! : ℂ) ^ p / ((k ! : ℂ) * (k ! : ℂ) ^ q) = 1 := by
      rw [hpq, pow_succ', div_self (mul_ne_zero hk_fac (pow_ne_zero q hk_fac))]
    have hpa := prod_cpow_eq_cpow_sum hk_ne fun i : Fin p ↦ a i - 1
    have hpb := prod_cpow_eq_cpow_sum hk_ne fun j : Fin q ↦ b j - 1
    have hexp : (∑ i : Fin p, (a i - 1)) - ∑ j : Fin q, (b j - 1) =
        (∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1 := by
      simp only [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one, hpq]
      push_cast; ring
    have hdiv_pow : (∏ i : Fin p, (k : ℂ) ^ (a i - 1)) * (k ! : ℂ) ^ p /
        ((k ! : ℂ) * ((∏ j : Fin q, (k : ℂ) ^ (b j - 1)) * (k ! : ℂ) ^ q)) =
        (k : ℂ) ^ ((∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1) := by
      calc (∏ i : Fin p, (k : ℂ) ^ (a i - 1)) * (k ! : ℂ) ^ p /
            ((k ! : ℂ) * ((∏ j : Fin q, (k : ℂ) ^ (b j - 1)) * (k ! : ℂ) ^ q))
          = ((k : ℂ) ^ (∑ i : Fin p, (a i - 1)) / (k : ℂ) ^ (∑ j : Fin q, (b j - 1))) *
              ((k ! : ℂ) ^ p / ((k ! : ℂ) * (k ! : ℂ) ^ q)) := by
            rw [hpa, hpb]; ring
        _ = (k : ℂ) ^ ((∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1) := by
            rw [hpow_fac, mul_one, ← Complex.cpow_sub _ _ hk_ne, hexp]
    rw [← hdiv_pow]

private lemma generalizedCoeff_one_isBigO {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      ‖generalizedCoeff a b 1 k‖ ≤
        C * (k : ℝ) ^ (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 1) := by
  by_cases ha : ∀ i : Fin p, ∀ m : ℕ, a i ≠ -(m : ℂ)
  · have hbig := (generalizedCoeff_one_isEquivalent hpq ha hb).isBigO.norm_left
    obtain ⟨C, _, hC⟩ := hbig.exists_pos
    refine ⟨‖(∏ j : Fin q, Complex.Gamma (b j)) / ∏ i : Fin p, Complex.Gamma (a i)‖ * C,
      by positivity, ?_⟩
    filter_upwards [hC.bound, eventually_ne_atTop 0] with k hk hk0
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hnorm : ‖((∏ j : Fin q, Complex.Gamma (b j)) / ∏ i : Fin p, Complex.Gamma (a i)) *
        (k : ℂ) ^ ((∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1)‖ =
        ‖(∏ j : Fin q, Complex.Gamma (b j)) / ∏ i : Fin p, Complex.Gamma (a i)‖ *
          (k : ℝ) ^ (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 1) := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
      simp only [Complex.sub_re, Complex.one_re]
    rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hk
    calc ‖generalizedCoeff a b 1 k‖ ≤ C * _ := hk
      _ = _ := by ring
  · push Not at ha
    rcases ha with ⟨i₀, m, hm⟩
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    rw [generalizedCoeff_neg_natCast_eq_zero_of_lt b 1 hm hk, norm_zero, zero_mul]

/-- When `p = q + 1`, `NonResonantLower b`, and `0 < (∑ j, b j - ∑ i, a i).re`, the unit-argument
generalized hypergeometric series converges absolutely. -/
theorem summable_norm_generalizedCoeff_one {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b)
    (hre : 0 < ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re) :
    Summable (fun k : ℕ ↦ ‖generalizedCoeff a b 1 k‖) := by
  obtain ⟨C, hC0, hC⟩ := generalizedCoeff_one_isBigO hpq a hb
  have hexp : (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 1) < -1 := by
    simp only [Complex.sub_re] at hre ⊢; linarith
  have hsum := (Real.summable_nat_rpow.mpr hexp).mul_left C
  refine summable_of_isBigO_nat hsum ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hC] with k hk
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg k) _))]
  exact hk

private lemma generalizedCoeff_one_poly_bound {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    (b : Fin q → ℂ) :
    let P : ℂ[X] := ∏ i : Fin p, (X + Polynomial.C (a i))
    let Q : ℂ[X] := (X + 1) * ∏ j : Fin q, (X + Polynomial.C (b j))
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ k : ℕ, 1 ≤ k → ‖P.eval (k : ℂ) - Q.eval (k : ℂ)‖ ≤ D * (k : ℝ) ^ q) ∧
      (∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) * (k : ℝ) ^ (q + 1) ≤ ‖Q.eval (k : ℂ)‖) := by
  intro P Q
  have hP_mon : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _
  have hQ_mon : Q.Monic := (monic_X_add_C 1).mul (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)
  have hP_deg : P.natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _)]; simp
  have hQ_deg : Q.natDegree = q + 1 := by
    have hq_mon : (∏ j : Fin q, (X + C (b j))).Monic :=
      monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _
    have h1_mon : (X + 1 : ℂ[X]).Monic := by simpa using monic_X_add_C (1 : ℂ)
    have h1_deg : (X + 1 : ℂ[X]).natDegree = 1 := by simp
    dsimp only [Q]
    rw [natDegree_mul h1_mon.ne_zero hq_mon.ne_zero, h1_deg,
      natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _)]
    simp [add_comm]
  have hPQ_deg : (P - Q).natDegree ≤ q := by
    have hdeg_le : (P - Q).natDegree ≤ q + 1 :=
      (natDegree_sub_le P Q).trans (max_le (by omega) (by omega))
    have hcoeff : (P - Q).coeff (q + 1) = 0 := by
      rw [coeff_sub, ← hpq]
      have h1 : P.coeff P.natDegree = 1 := hP_mon.leadingCoeff
      have h2 : Q.coeff Q.natDegree = 1 := hQ_mon.leadingCoeff
      rw [hP_deg] at h1; rw [hQ_deg] at h2
      rw [h1, hpq] at *; rw [h2, sub_self]
    rcases eq_or_lt_of_le hdeg_le with heq | hlt
    · by_cases hzero : P - Q = 0
      · simp [hzero]
      · exfalso; exact leadingCoeff_ne_zero.mpr hzero (by rwa [leadingCoeff, heq])
    · omega
  let D : ℝ := ∑ m ∈ range (q + 1), ‖(P - Q).coeff m‖
  have hPQ_bound : ∀ k : ℕ, 1 ≤ k → ‖P.eval (k : ℂ) - Q.eval (k : ℂ)‖ ≤ D * (k : ℝ) ^ q := by
    intro k hk1
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [← eval_sub, eval_eq_sum_range' (Nat.lt_succ_of_le hPQ_deg)]
    calc ‖∑ m ∈ range (q + 1), (P - Q).coeff m * (k : ℂ) ^ m‖
        ≤ ∑ m ∈ range (q + 1), ‖(P - Q).coeff m * (k : ℂ) ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ range (q + 1), ‖(P - Q).coeff m‖ * (k : ℝ) ^ q := by
          refine sum_le_sum fun m hm ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          gcongr; exact Nat.lt_succ_iff.mp (mem_range.mp hm)
      _ = D * (k : ℝ) ^ q := by rw [← sum_mul]
  have hQ_equiv : (fun k : ℕ ↦ Q.eval (k : ℂ)) ~[atTop] fun k : ℕ ↦ (k : ℂ) ^ (q + 1) := by
    have h1 : (fun k : ℕ ↦ (k : ℂ) + 1) ~[atTop] fun k : ℕ ↦ (k : ℂ) := by
      simpa [add_comm] using isEquivalent_add_const_natCast 1
    have h2 : (fun k : ℕ ↦ ∏ j : Fin q, (b j + k)) ~[atTop] fun k : ℕ ↦ (k : ℂ) ^ q := by
      simpa [prod_const, card_fin] using
        Asymptotics.IsEquivalent.finsetProd (s := (univ : Finset (Fin q)))
          fun j _ ↦ isEquivalent_add_const_natCast (b j)
    refine ((h1.mul h2).congr_left ?_).congr_right ?_
    · refine Eventually.of_forall fun k ↦ ?_
      simp only [Q, eval_mul, eval_add, eval_X, eval_one, eval_prod, eval_C, Pi.mul_apply]
      congr 1; refine prod_congr rfl fun _ _ ↦ by ring
    · refine Eventually.of_forall fun k ↦ ?_; simp only [Pi.mul_apply, pow_succ']
  have hnormQ : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) * (k : ℝ) ^ (q + 1) ≤ ‖Q.eval (k : ℂ)‖ := by
    have hne_rhs : ∀ᶠ k : ℕ in atTop, (k : ℂ) ^ (q + 1) ≠ 0 := by
      filter_upwards [eventually_ne_atTop 0] with k hk
      exact pow_ne_zero (q + 1) (Nat.cast_ne_zero.mpr hk)
    have hlim : Tendsto (fun k : ℕ ↦ ‖Q.eval (k : ℂ)‖ / ‖(k : ℂ) ^ (q + 1)‖) atTop (𝓝 1) := by
      simpa [Pi.div_apply, norm_div, norm_one] using
        ((Asymptotics.isEquivalent_iff_tendsto_one hne_rhs).mp hQ_equiv).norm
    have h1 : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) < ‖Q.eval (k : ℂ)‖ / ‖(k : ℂ) ^ (q + 1)‖ :=
      hlim (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, eventually_ne_atTop 0] with k hk hk0
    have hpos : (0 : ℝ) < ‖(k : ℂ) ^ (q + 1)‖ :=
      norm_pos_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hk0))
    rw [lt_div_iff₀ hpos, norm_pow, Complex.norm_natCast] at hk
    exact hk.le
  exact ⟨D, sum_nonneg fun _ _ ↦ norm_nonneg _, hPQ_bound, hnormQ⟩

private lemma summable_diff_generalizedCoeff_one {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b)
    (hre : 0 < ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re + 1) :
    Summable (fun k : ℕ ↦ generalizedCoeff a b 1 k - generalizedCoeff a b 1 (k + 1)) := by
  refine Summable.of_norm ?_
  obtain ⟨C₀, hC0, hC⟩ := generalizedCoeff_one_isBigO hpq a hb
  let P : ℂ[X] := ∏ i : Fin p, (X + Polynomial.C (a i))
  let Q : ℂ[X] := (X + 1) * ∏ j : Fin q, (X + Polynomial.C (b j))
  obtain ⟨D, hD_nn, hPQ_bound, hnormQ⟩ := generalizedCoeff_one_poly_bound hpq a b
  have hexp2 : (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 2) < -1 := by
    simp only [Complex.sub_re] at hre ⊢; linarith
  have hsum_maj := (Real.summable_nat_rpow.mpr hexp2).mul_left (2 * D * C₀)
  refine summable_of_isBigO_nat hsum_maj (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [hC, hnormQ, eventually_ge_atTop 1] with k hk_d hk_Q hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hQ_ne : Q.eval (k : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hk_Q
    have : (0 : ℝ) < (1 / 2 : ℝ) * (k : ℝ) ^ (q + 1) := by positivity
    linarith
  have hd_step : generalizedCoeff a b 1 (k + 1) =
      (P.eval (k : ℂ) / Q.eval (k : ℂ)) * generalizedCoeff a b 1 k := by
    have hk1' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hfac1 : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpoch_b : ∀ j : Fin q, (ascPochhammer ℂ (k + 1)).eval (b j) ≠ 0 := fun j h0 ↦ by
      rw [ascPochhammer_eval_eq_zero_iff] at h0; rcases h0 with ⟨m, _, hm⟩
      exact hb j m (by linear_combination hm)
    have hm := mul_generalizedCoeff_succ a b 1 k hfac1 hpoch_b
    have hP_val : P.eval (k : ℂ) = ∏ i : Fin p, (a i + k) := by
      simp only [P, eval_prod, eval_add, eval_X, eval_C]
      exact prod_congr rfl fun _ _ ↦ by ring
    have hQ_val : Q.eval (k : ℂ) = (k + 1 : ℂ) * ∏ j : Fin q, (b j + k) := by
      simp only [Q, eval_mul, eval_add, eval_X, eval_one, eval_prod, eval_C]
      congr 1; exact prod_congr rfl fun _ _ ↦ by ring
    rw [mul_one] at hm
    rw [hP_val, hQ_val, div_mul_eq_mul_div, eq_div_iff (by rwa [← hQ_val]), mul_comm, hm]
  have hdiff_eq : generalizedCoeff a b 1 k - generalizedCoeff a b 1 (k + 1) =
      ((Q.eval (k : ℂ) - P.eval (k : ℂ)) / Q.eval (k : ℂ)) * generalizedCoeff a b 1 k := by
    rw [hd_step]; field_simp [hQ_ne]
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * D * C₀)
      (Real.rpow_nonneg hk_pos.le _)), hdiff_eq, norm_mul, norm_div, norm_sub_rev]
  have h2 : ‖P.eval (k : ℂ) - Q.eval (k : ℂ)‖ / ‖Q.eval (k : ℂ)‖ ≤
      (D * (k : ℝ) ^ q) / ((1 / 2 : ℝ) * (k : ℝ) ^ (q + 1)) :=
    div_le_div₀ (mul_nonneg hD_nn (by positivity)) (hPQ_bound k hk1) (by positivity) hk_Q
  have h3 : (D * (k : ℝ) ^ q) / ((1 / 2 : ℝ) * (k : ℝ) ^ (q + 1)) = 2 * D * (k : ℝ)⁻¹ := by
    rw [pow_succ]; field_simp [hk_pos.ne']
  calc (‖P.eval (k : ℂ) - Q.eval (k : ℂ)‖ / ‖Q.eval (k : ℂ)‖) * ‖generalizedCoeff a b 1 k‖
      ≤ (2 * D * (k : ℝ)⁻¹) *
          (C₀ * (k : ℝ) ^ (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 1)) := by
        rw [← h3]; exact mul_le_mul h2 hk_d (norm_nonneg _) (by positivity)
    _ = 2 * D * C₀ * (k : ℝ) ^ (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 2) := by
        rw [show (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 2) =
          (-1 : ℝ) + (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 1) by ring,
          Real.rpow_add hk_pos, Real.rpow_neg_one]
        ring

/-- When `p = q + 1`, `NonResonantLower b`, and `0 < (∑ j, b j - ∑ i, a i).re + 1`, the partial
sums of `generalizedCoeff a b (-1)` converge in `ℂ`. -/
theorem tendsto_sum_range_generalizedCoeff_neg_one {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : NonResonantLower b)
    (hre : 0 < ((∑ j : Fin q, b j) - ∑ i : Fin p, a i).re + 1) :
    ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, generalizedCoeff a b (-1) k) atTop (𝓝 L) := by
  let d : ℕ → ℂ := generalizedCoeff a b 1
  have hd_eq : ∀ k : ℕ, generalizedCoeff a b (-1) k = (-1 : ℂ) ^ k * d k := fun k ↦ by
    dsimp only [d]; rw [generalizedCoeff_eq_mul_pow, mul_comm]
  obtain ⟨C₀, _, hC⟩ := generalizedCoeff_one_isBigO hpq a hb
  have hexp0 : (((∑ i : Fin p, a i) - ∑ j : Fin q, b j).re - 1) < 0 := by
    simp only [Complex.sub_re] at hre ⊢; linarith
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr := ((tendsto_rpow_neg_atTop (by linarith : 0 < -(((∑ i : Fin p, a i) -
      ∑ j : Fin q, b j).re - 1))).comp tendsto_natCast_atTop_atTop).const_mul C₀
    rw [mul_zero] at hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hC] with k hk
    simpa [Real.rpow_neg (Nat.cast_nonneg k)] using hk
  have hpair_sum : Summable (fun j : ℕ ↦ d (2 * j) - d (2 * j + 1)) :=
    (summable_diff_generalizedCoeff_one hpq a hb hre).comp_injective fun j₁ j₂ h ↦ by omega
  refine ⟨∑' j : ℕ, (d (2 * j) - d (2 * j + 1)), ?_⟩
  have heven : Tendsto (fun M : ℕ ↦ ∑ k ∈ range (2 * M), generalizedCoeff a b (-1) k)
      atTop (𝓝 (∑' j : ℕ, (d (2 * j) - d (2 * j + 1)))) := by
    have hsum_eq : ∀ M : ℕ, ∑ k ∈ range (2 * M), generalizedCoeff a b (-1) k =
        ∑ j ∈ range M, (d (2 * j) - d (2 * j + 1)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, sum_range_succ, sum_range_succ,
          sum_range_succ, ih, hd_eq (2 * M), hd_eq (2 * M + 1), pow_mul, neg_one_sq, one_pow,
          pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
    simp_rw [hsum_eq]
    exact hpair_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at heven hd_zero ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hd_zero (ε / 2) (half_pos hε)
  refine ⟨max (2 * M₁) (K₂ + 1), fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hm : M₁ ≤ m := by omega
    calc dist (∑ k ∈ range (2 * m), generalizedCoeff a b (-1) k)
          (∑' j : ℕ, (d (2 * j) - d (2 * j + 1))) < ε / 2 := hM₁ m hm
      _ < ε := half_lt_self hε
  · have hm : M₁ ≤ m := by omega
    have h2m : K₂ ≤ 2 * m := by omega
    rw [sum_range_succ, hd_eq (2 * m), pow_mul, neg_one_sq, one_pow, one_mul]
    have hdist1 := hM₁ m hm
    have hdist2 := hK₂ (2 * m) h2m
    rw [dist_zero_right] at hdist2
    have hrew : (∑ k ∈ range (2 * m), generalizedCoeff a b (-1) k) + d (2 * m) -
          ∑' j : ℕ, (d (2 * j) - d (2 * j + 1)) =
        (∑ k ∈ range (2 * m), generalizedCoeff a b (-1) k -
          ∑' j : ℕ, (d (2 * j) - d (2 * j + 1))) + d (2 * m) := by ring
    calc dist ((∑ k ∈ range (2 * m), generalizedCoeff a b (-1) k) + d (2 * m))
          (∑' j : ℕ, (d (2 * j) - d (2 * j + 1)))
        ≤ dist (∑ k ∈ range (2 * m), generalizedCoeff a b (-1) k)
            (∑' j : ℕ, (d (2 * j) - d (2 * j + 1))) + ‖d (2 * m)‖ := by
          rw [dist_eq_norm, dist_eq_norm, hrew]; exact norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist1 hdist2
      _ = ε := add_halves ε

/-- **Parameter cancellation** for `Hypergeometric.generalized`: if `(c)_k ≠ 0` for all `k : ℕ`,
then `generalized (Fin.cons c a) (Fin.cons c b) z = generalized a b z`. -/
theorem generalized_cancel_head {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ} (c : K)
    (a : Fin p → K) (b : Fin q → K) (z : K) (hc : ∀ k : ℕ, (ascPochhammer K k).eval c ≠ 0) :
    generalized (Fin.cons c a) (Fin.cons c b) z = generalized a b z := by
  rw [generalized_def, generalized_def]
  refine tsum_congr fun k ↦ ?_
  simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  field_simp [hc k]

/-- **Terminating parameter cancellation**: if `a i₀ = -(M : K)` and `(c)_k ≠ 0` for `k ≤ M`,
then `generalized (Fin.cons c a) (Fin.cons c b) z = generalized a b z`. -/
theorem generalized_cancel_head_of_neg_natCast {K : Type*} [Field K] [TopologicalSpace K]
    {p q M : ℕ} (c : K) {a : Fin p → K} (b : Fin q → K) (z : K) {i₀ : Fin p}
    (ha : a i₀ = -(M : K)) (hc : ∀ k ≤ M, (ascPochhammer K k).eval c ≠ 0) :
    generalized (Fin.cons c a) (Fin.cons c b) z = generalized a b z := by
  have ha' : (Fin.cons c a : Fin (p + 1) → K) i₀.succ = -(M : K) := by simpa using ha
  rw [← terminatingGeneralized_eq_generalized (Fin.cons c b) z ha',
    ← terminatingGeneralized_eq_generalized b z ha, terminatingGeneralized_def,
    terminatingGeneralized_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  field_simp [hc k hkm]

end Hypergeometric

/-! ### 3. Iterated Differentiation of Power-Weighted Analytic Power Series -/

namespace Complex

private lemma exists_bound_mul_pow_of_hasSum {R : ℝ} {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {R'' : ℝ} (hR''0 : 0 < R'') (hR'' : R'' < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖c m‖ * R'' ^ m ≤ C := by
  have hsum := (hg (R'' : ℂ) (by rw [norm_real, Real.norm_of_nonneg hR''0.le]; exact hR'')).summable
  have htend0 : Tendsto (fun m : ℕ ↦ ‖c m * (R'' : ℂ) ^ m‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero.norm
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ htend0).subset_closedBall 0
  refine ⟨max B 1, by positivity, fun m ↦ ?_⟩
  have hm : ‖c m * (R'' : ℂ) ^ m‖ ≤ B := by
    have := hB (Set.mem_range_self m)
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at this
  calc ‖c m‖ * R'' ^ m = ‖c m * (R'' : ℂ) ^ m‖ := by
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hR''0.le]
    _ ≤ max B 1 := hm.trans (le_max_left _ _)

private lemma hasDerivAt_and_hasSum_deriv_ball {R : ℝ} (hR : 0 < R) {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt g (∑' k : ℕ, ((k : ℂ) + 1) * c (k + 1) * z ^ k) z ∧
      HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * c (k + 1) * z ^ k) (deriv g z) := by
  set R' : ℝ := (‖z‖ + R) / 2 with hR'_def
  set R'' : ℝ := (R' + R) / 2 with hR''_def
  have hR'0 : 0 < R' := by rw [hR'_def]; positivity
  have hzR' : ‖z‖ < R' := by rw [hR'_def]; linarith
  have hR'R'' : R' < R'' := by rw [hR''_def, hR'_def]; linarith
  have hR''0 : 0 < R'' := hR'0.trans hR'R''
  have hR''R : R'' < R := by rw [hR''_def, hR'_def]; linarith
  obtain ⟨C, _, hC⟩ := exists_bound_mul_pow_of_hasSum hg hR''0 hR''R
  let q : ℝ := R' / R''
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hR''0).mpr hR'R''
  let f : ℕ → ℂ → ℂ := fun m w ↦ c m * w ^ m
  let f' : ℕ → ℂ → ℂ := fun m w ↦ (m : ℂ) * c m * w ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => (C / R'') * ((k + 1 : ℝ) * q ^ k)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
      simpa only [pow_one] using
        summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0])
    exact ((hgeom.add (summable_geometric_of_lt_one hq0 hq1)).congr (fun k ↦ by ring)).mul_left
      (C / R'')
  have hf_deriv : ∀ m w, w ∈ Metric.ball (0 : ℂ) R' → HasDerivAt (f m) (f' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul (c m)).congr_deriv (by dsimp [f']; ring)
  have hf_bound : ∀ m w, w ∈ Metric.ball (0 : ℂ) R' → ‖f' m w‖ ≤ u m := by
    intro m w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    cases m with
    | zero => simp [f', u]
    | succ k =>
      dsimp only [f', u]
      rw [Nat.add_sub_cancel, norm_mul, norm_mul, norm_pow, norm_natCast]
      have h1 : ‖c (k + 1)‖ ≤ C / R'' ^ (k + 1) := by
        rw [le_div_iff₀ (pow_pos hR''0 _)]; exact hC (k + 1)
      have h2 : ‖w‖ ^ k ≤ R' ^ k := pow_le_pow_left₀ (norm_nonneg w) hw.le k
      calc ((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ * ‖w‖ ^ k
          ≤ ((k + 1 : ℕ) : ℝ) * (C / R'' ^ (k + 1)) * R' ^ k := by gcongr
        _ = (C / R'') * (((k : ℝ) + 1) * q ^ k) := by
            simp only [q, div_pow, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hR''0.ne']
  have hzR'_mem : z ∈ Metric.ball (0 : ℂ) R' := by rwa [Metric.mem_ball, dist_zero_right]
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R') (y₀ := 0) hu
    Metric.isOpen_ball (convex_ball (0 : ℂ) R').isPreconnected hf_deriv hf_bound
    (Metric.mem_ball_self hR'0) (hg 0 (by simpa using hR)).summable hzR'_mem
  have hcongr : (fun w : ℂ ↦ ∑' m, f m w) =ᶠ[𝓝 z] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) R by
      simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw; exact (hg w hw).tsum_eq
  have hd_g := hd.congr_of_eventuallyEq hcongr.symm
  have hs_f' : Summable (fun m ↦ f' m z) :=
    Summable.of_norm_bounded hu fun m ↦ hf_bound m z hzR'_mem
  have hs_shift : HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * c (k + 1) * z ^ k) (∑' m, f' m z) := by
    have hs := hs_f'.hasSum
    rw [← hasSum_nat_add_iff' 1] at hs
    have h0 : ∑ i ∈ range 1, f' i z = 0 := by simp [f']
    rw [h0, sub_zero] at hs
    refine hs.congr_fun fun k ↦ ?_
    dsimp only [f']; rw [Nat.add_sub_cancel, Nat.cast_succ]
  have heq_tsum : (∑' m, f' m z) = ∑' k : ℕ, ((k : ℂ) + 1) * c (k + 1) * z ^ k :=
    hs_shift.tsum_eq.symm
  rw [heq_tsum] at hd_g hs_shift
  refine ⟨hd_g, ?_⟩
  rw [hd_g.deriv]
  exact hs_shift

private theorem analyticOnNhd_of_hasSum_ball {R : ℝ} (hR : 0 < R) {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w)) :
    AnalyticOnNhd ℂ g (Metric.ball 0 R) := by
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 R) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_and_hasSum_deriv_ball hR hg hw).1.differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd Metric.isOpen_ball

/-- **Rescaled Euler operator on a disk `Metric.ball 0 R` (`0 < R`)**: if
`g w = ∑' k, c k * w ^ k` on `‖w‖ < R`, then `∑' k, k * c k * z ^ k = z * deriv g z` on
`‖z‖ < R`. -/
theorem hasSum_eulerThetaOp_ball {R : ℝ} (hR : 0 < R) {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ ↦ (k : ℂ) * c k * z ^ k) (z * deriv g z) := by
  have hderiv := (hasDerivAt_and_hasSum_deriv_ball hR hg hz).2
  rw [← hasSum_nat_add_iff' 1, sum_range_one, Nat.cast_zero, zero_mul, zero_mul, sub_zero]
  refine (hderiv.mul_left z).congr_fun fun k ↦ ?_
  rw [Nat.cast_succ, pow_succ]; ring

private lemma descPochhammer_succ_left_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer R (n + 1)).eval x = x * (descPochhammer R n).eval (x - 1) := by
  rw [descPochhammer_succ_left, eval_mul, eval_X, Polynomial.eval_comp, eval_sub, eval_X,
    eval_one]

/-- **`HasSum` formula for `iteratedDeriv n (fun w ↦ w ^ r * g w) z`** on
`Complex.slitPlane ∩ Metric.ball 0 R`: if `g w = ∑' k, c k * w ^ k` on `‖w‖ < R`, then
`∑' k, (descPochhammer ℂ n).eval (r + k) * c k * z ^ k =`
`z ^ (-(r - n)) * iteratedDeriv n (fun w ↦ w ^ r * g w) z`. -/
theorem hasSum_iteratedDeriv_cpow_mul_powerSeries {R : ℝ} (hR : 0 < R) (r : ℂ) (n : ℕ)
    {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℂ n).eval (r + k) * c k * z ^ k)
      (z ^ (-(r - n)) * iteratedDeriv n (fun w : ℂ ↦ w ^ r * g w) z) := by
  suffices h : ∀ (n : ℕ) (r : ℂ) (c : ℕ → ℂ) (g : ℂ → ℂ),
      (∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w)) →
      ∀ {z : ℂ}, z ∈ slitPlane → ‖z‖ < R →
        HasSum (fun k : ℕ ↦ (descPochhammer ℂ n).eval (r + k) * c k * z ^ k)
          (z ^ (-(r - n)) * iteratedDeriv n (fun w : ℂ ↦ w ^ r * g w) z) from
    h n r c g hg hz_slit hz
  intro n
  induction n with
  | zero =>
    intro r c g hg z hz_slit hz
    have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
    simp only [descPochhammer_zero, eval_one, one_mul, Nat.cast_zero, sub_zero, iteratedDeriv_zero]
    have hpow : z ^ (-r) * (z ^ r * g z) = g z := by
      rw [← mul_assoc, ← cpow_add _ _ hz0, neg_add_cancel, cpow_zero, one_mul]
    rw [hpow]
    exact hg z hz
  | succ n ih =>
    intro r c g hg z hz_slit hz
    let g₁ : ℂ → ℂ := fun w ↦ r * g w + w * deriv g w
    let c₁ : ℕ → ℂ := fun k ↦ (r + k) * c k
    have hg₁ : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c₁ k * w ^ k) (g₁ w) := fun w hw ↦ by
      refine (((hg w hw).mul_left r).add (hasSum_eulerThetaOp_ball hR hg hw)).congr_fun fun k ↦ ?_
      dsimp only [c₁]; ring
    have hev : deriv (fun w : ℂ ↦ w ^ r * g w) =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ (r - 1) * g₁ w := by
      have hopen : IsOpen (slitPlane ∩ Metric.ball (0 : ℂ) R) :=
        isOpen_slitPlane.inter Metric.isOpen_ball
      have hz_mem : z ∈ slitPlane ∩ Metric.ball (0 : ℂ) R :=
        ⟨hz_slit, by simpa [Metric.mem_ball, dist_zero_right] using hz⟩
      filter_upwards [hopen.mem_nhds hz_mem] with w ⟨hw_slit, hw_ball⟩
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      have hw0 : w ≠ 0 := slitPlane_ne_zero hw_slit
      have hdw : HasDerivAt (fun u : ℂ ↦ u ^ r) (r * w ^ (r - 1)) w :=
        (hasStrictDerivAt_cpow_const hw_slit).hasDerivAt
      have hgw := (analyticOnNhd_of_hasSum_ball hR hg w
        (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)).differentiableAt.hasDerivAt
      have hpow : w * w ^ (r - 1) = w ^ r := by
        calc w * w ^ (r - 1) = w ^ (1 : ℂ) * w ^ (r - 1) := by rw [cpow_one]
          _ = w ^ (1 + (r - 1)) := (cpow_add 1 (r - 1) hw0).symm
          _ = w ^ r := by ring_nf
      have hderiv : deriv (fun u : ℂ ↦ u ^ r * g u) w =
          r * w ^ (r - 1) * g w + w ^ r * deriv g w := (hdw.mul hgw).deriv
      rw [hderiv]
      dsimp only [g₁]
      linear_combination -(deriv g w * hpow)
    have hstep := ih (r - 1) c₁ g₁ hg₁ hz_slit hz
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n]
    have htarget : z ^ (-(r - ((n + 1 : ℕ) : ℂ))) *
          iteratedDeriv n (fun w : ℂ ↦ w ^ (r - 1) * g₁ w) z =
        z ^ (-(r - 1 - (n : ℂ))) *
          iteratedDeriv n (fun w : ℂ ↦ w ^ (r - 1) * g₁ w) z := by
      congr 2; push_cast; ring
    rw [htarget]
    refine hstep.congr_fun fun k ↦ ?_
    dsimp only [c₁]
    rw [show r - 1 + (k : ℂ) = (r + k) - 1 by ring, descPochhammer_succ_left_eval n (r + k)]
    ring

/-- **Iterated derivative of `w ↦ w ^ r * g w`** on `Complex.slitPlane ∩ Metric.ball 0 R` for
any `r : ℂ` and `n : ℕ`, when `g w = ∑' k, c k * w ^ k` on `‖w‖ < R`. -/
theorem iteratedDeriv_cpow_mul_powerSeries {R : ℝ} (hR : 0 < R) (r : ℂ) (n : ℕ)
    {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz_slit : z ∈ slitPlane) (hz : ‖z‖ < R) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ r * g w) z =
      z ^ (r - n) * ∑' k : ℕ, (descPochhammer ℂ n).eval (r + k) * c k * z ^ k := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz_slit
  have hs := (hasSum_iteratedDeriv_cpow_mul_powerSeries hR r n hg hz_slit hz).tsum_eq
  rw [hs, ← mul_assoc, ← cpow_add _ _ hz0, add_neg_cancel, cpow_zero, one_mul]

/-- **`HasSum` formula for `iteratedDeriv n (fun w ↦ w ^ r * g w) z`** for integer exponents
`r : ℤ` on the punctured disk `{0 < ‖z‖ < R}` (no slit-plane restriction). -/
theorem hasSum_iteratedDeriv_zpow_mul_powerSeries {R : ℝ} (hR : 0 < R) (r : ℤ) (n : ℕ)
    {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℂ n).eval ((r : ℂ) + k) * c k * z ^ k)
      (z ^ (-(r - n : ℤ)) * iteratedDeriv n (fun w : ℂ ↦ w ^ r * g w) z) := by
  suffices h : ∀ (n : ℕ) (r : ℤ) (c : ℕ → ℂ) (g : ℂ → ℂ),
      (∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w)) →
      ∀ {z : ℂ}, z ≠ 0 → ‖z‖ < R →
        HasSum (fun k : ℕ ↦ (descPochhammer ℂ n).eval ((r : ℂ) + k) * c k * z ^ k)
          (z ^ (-(r - n : ℤ)) * iteratedDeriv n (fun w : ℂ ↦ w ^ r * g w) z) from
    h n r c g hg hz0 hz
  intro n
  induction n with
  | zero =>
    intro r c g hg z hz0 hz
    simp only [descPochhammer_zero, eval_one, one_mul, Nat.cast_zero, sub_zero, iteratedDeriv_zero]
    rw [← mul_assoc, ← zpow_add₀ hz0, neg_add_cancel, zpow_zero, one_mul]
    exact hg z hz
  | succ n ih =>
    intro r c g hg z hz0 hz
    let g₁ : ℂ → ℂ := fun w ↦ (r : ℂ) * g w + w * deriv g w
    let c₁ : ℕ → ℂ := fun k ↦ ((r : ℂ) + k) * c k
    have hg₁ : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c₁ k * w ^ k) (g₁ w) := fun w hw ↦ by
      refine (((hg w hw).mul_left (r : ℂ)).add (hasSum_eulerThetaOp_ball hR hg hw)).congr_fun
        fun k ↦ by dsimp only [c₁]; ring
    have hev : deriv (fun w : ℂ ↦ w ^ r * g w) =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ (r - 1) * g₁ w := by
      have hopen : IsOpen ({w : ℂ | w ≠ 0} ∩ Metric.ball (0 : ℂ) R) :=
        isOpen_ne.inter Metric.isOpen_ball
      have hz_mem : z ∈ {w : ℂ | w ≠ 0} ∩ Metric.ball (0 : ℂ) R :=
        ⟨hz0, by simpa [Metric.mem_ball, dist_zero_right] using hz⟩
      filter_upwards [hopen.mem_nhds hz_mem] with w ⟨hw0, hw_ball⟩
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      have hdw : HasDerivAt (fun u : ℂ ↦ u ^ r) ((r : ℂ) * w ^ (r - 1)) w :=
        hasDerivAt_zpow r w (Or.inl hw0)
      have hgw := (analyticOnNhd_of_hasSum_ball hR hg w
        (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)).differentiableAt.hasDerivAt
      have hpow : w * w ^ (r - 1) = w ^ r := by
        calc w * w ^ (r - 1) = w ^ (1 : ℤ) * w ^ (r - 1) := by rw [zpow_one]
          _ = w ^ (1 + (r - 1)) := (zpow_add₀ hw0 1 (r - 1)).symm
          _ = w ^ r := by ring_nf
      have hderiv : deriv (fun u : ℂ ↦ u ^ r * g u) w =
          (r : ℂ) * w ^ (r - 1) * g w + w ^ r * deriv g w := (hdw.mul hgw).deriv
      rw [hderiv]
      dsimp only [g₁]
      linear_combination -(deriv g w * hpow)
    have hstep := ih (r - 1) c₁ g₁ hg₁ hz0 hz
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n]
    have htarget : z ^ (-(r - ((n + 1 : ℕ) : ℤ))) *
          iteratedDeriv n (fun w : ℂ ↦ w ^ (r - 1) * g₁ w) z =
        z ^ (-(r - 1 - (n : ℤ))) *
          iteratedDeriv n (fun w : ℂ ↦ w ^ (r - 1) * g₁ w) z := by
      congr 2; omega
    rw [htarget]
    refine hstep.congr_fun fun k ↦ ?_
    dsimp only [c₁]
    rw [Int.cast_sub, Int.cast_one, show (r : ℂ) - 1 + (k : ℂ) = ((r : ℂ) + k) - 1 by ring,
      descPochhammer_succ_left_eval n ((r : ℂ) + k)]
    ring

/-- **Iterated derivative of `w ↦ w ^ r * g w`** for integer exponents `r : ℤ` on `{0 < ‖z‖ < R}`
(no slit-plane restriction). -/
theorem iteratedDeriv_zpow_mul_powerSeries {R : ℝ} (hR : 0 < R) (r : ℤ) (n : ℕ)
    {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < R) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ r * g w) z =
      z ^ (r - n) * ∑' k : ℕ, (descPochhammer ℂ n).eval ((r : ℂ) + k) * c k * z ^ k := by
  have hs := (hasSum_iteratedDeriv_zpow_mul_powerSeries hR r n hg hz0 hz).tsum_eq
  rw [hs, ← mul_assoc, ← zpow_add₀ hz0, add_neg_cancel, zpow_zero, one_mul]

/-- **Termwise `n`-th derivative of an analytic power series on `Metric.ball 0 R`** (`0 < R`),
valid at every `z` with `‖z‖ < R` including `z = 0`. -/
theorem hasSum_iteratedDeriv_powerSeries {R : ℝ} (hR : 0 < R) (n : ℕ) {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ ↦ ((k + n).descFactorial n : ℂ) * c (k + n) * z ^ k)
      (iteratedDeriv n g z) := by
  suffices h : ∀ (n : ℕ) (c : ℕ → ℂ) (g : ℂ → ℂ),
      (∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w)) →
      ∀ {z : ℂ}, ‖z‖ < R →
        HasSum (fun k : ℕ ↦ ((k + n).descFactorial n : ℂ) * c (k + n) * z ^ k)
          (iteratedDeriv n g z) from
    h n c g hg hz
  intro n
  induction n with
  | zero =>
    intro c g hg z hz
    simpa using hg z hz
  | succ n ih =>
    intro c g hg z hz
    let c₁ : ℕ → ℂ := fun k ↦ ((k : ℂ) + 1) * c (k + 1)
    have hg₁ : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c₁ k * w ^ k) (deriv g w) :=
      fun w hw ↦ (hasDerivAt_and_hasSum_deriv_ball hR hg hw).2
    rw [iteratedDeriv_succ']
    refine (ih c₁ (deriv g) hg₁ hz).congr_fun fun k ↦ ?_
    dsimp only [c₁]
    have hdesc : ((k + (n + 1)).descFactorial (n + 1) : ℂ) =
        ((k + n).descFactorial n : ℂ) * (((k + n : ℕ) : ℂ) + 1) := by
      have h' : (k + (n + 1)).descFactorial (n + 1) =
          (k + n).descFactorial n * (k + n + 1) := by
        rw [show k + (n + 1) = (k + n) + 1 by omega, Nat.succ_descFactorial_succ]; ring
      exact_mod_cast h'
    rw [show k + n + 1 = k + (n + 1) by omega, hdesc]
    push_cast; ring

/-- **`tsum` form of `Complex.hasSum_iteratedDeriv_powerSeries`** on `‖z‖ < R`. -/
theorem iteratedDeriv_powerSeries {R : ℝ} (hR : 0 < R) (n : ℕ) {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz : ‖z‖ < R) :
    iteratedDeriv n g z = ∑' k : ℕ, ((k + n).descFactorial n : ℂ) * c (k + n) * z ^ k :=
  (hasSum_iteratedDeriv_powerSeries hR n hg hz).tsum_eq.symm

/-- **Iterated derivative of `w ↦ w ^ r * g w`** for nonnegative integer exponent `r : ℕ` with
`r ≤ n` on the full disk `‖z‖ < R` (including `z = 0`). -/
theorem iteratedDeriv_pow_mul_powerSeries {R : ℝ} (hR : 0 < R) {r n : ℕ} (hr : r ≤ n)
    {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun k : ℕ ↦ c k * w ^ k) (g w))
    {z : ℂ} (hz : ‖z‖ < R) :
    iteratedDeriv n (fun w : ℂ ↦ w ^ r * g w) z =
      ∑' k : ℕ, ((k + n).descFactorial n : ℂ) * c (k + (n - r)) * z ^ k := by
  let c' : ℕ → ℂ := fun m ↦ if m < r then 0 else c (m - r)
  have hg' : ∀ w : ℂ, ‖w‖ < R → HasSum (fun m : ℕ ↦ c' m * w ^ m) (w ^ r * g w) := fun w hw ↦ by
    rw [← hasSum_nat_add_iff' r]
    have h0 : ∑ i ∈ range r, c' i * w ^ i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [c', mem_range.mp hi]
    rw [h0, sub_zero]
    refine ((hg w hw).mul_left (w ^ r)).congr_fun fun m ↦ ?_
    have hcm : c' (m + r) = c m := by simp [c']
    rw [hcm, pow_add]; ring
  rw [iteratedDeriv_powerSeries hR n hg' hz]
  refine tsum_congr fun k ↦ ?_
  have hck : c' (k + n) = c (k + (n - r)) := by
    simp [c', show ¬ (k + n < r) by omega, show k + n - r = k + (n - r) by omega]
  rw [hck]

end Complex

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace Hypergeometric

/-- Positive non-vacuity witness for `Real.ordinaryHypergeometric_pfaff_transform`:
at `a = 1`, `b = 1`, `c = 2`, `x = 1/3`, both sides match. -/
theorem ordinaryHypergeometric_pfaff_transform_witness :
    ordinaryHypergeometric (1 : ℝ) 1 2 (1 / 3) =
      (1 - (1 / 3 : ℝ)) ^ (-(1 : ℝ)) *
        ordinaryHypergeometric (1 : ℝ) (2 - 1) 2 ((1 / 3 : ℝ) / ((1 / 3 : ℝ) - 1)) :=
  Real.ordinaryHypergeometric_pfaff_transform 1 1 (fun n ↦ by positivity) (by norm_num)
    (by norm_num)

/-- Divergence sharpness witness for `Hypergeometric.not_summable_generalizedCoeff_of_gt`:
the non-terminating `₂F₀(1, 1; ; 1)` series (`p = 2 > 1 = q + 1`) diverges. -/
theorem not_summable_two_zero_witness :
    ¬ Summable (generalizedCoeff ![1, 1] (![] : Fin 0 → ℂ) (1 : ℂ)) := by
  refine not_summable_generalizedCoeff_of_gt (by decide) ?_ ?_ one_ne_zero
  · intro i m h
    have hre := congrArg Complex.re h
    fin_cases i <;> simp at hre <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  · intro j; exact Fin.elim0 j

end Hypergeometric

end
