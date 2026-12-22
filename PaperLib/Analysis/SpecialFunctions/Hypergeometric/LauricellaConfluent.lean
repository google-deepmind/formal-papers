module
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HumbertConfluent
public import PaperLib.Probability.Distributions.GammaConvolution
public import Mathlib.Probability.CDF
import PaperLib.Probability.Distributions.GeneralizedGammaConv
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Lauricella Multivariate Confluent Hypergeometric Function $\Phi_2^{(n)}$ and Gamma Convolutions

This module develops Lauricella's multivariate confluent hypergeometric series $\Phi_2^{(n)}$:
global absolute summability and continuity on `Fin n → ℝ`, the Laplace transform of
`lauricellaPhi2` with half-line Laplace uniqueness (`Hypergeometric.eq_of_eq_laplaceTransform_Ioi`),
and the exact Lebesgue density and CDF of `ProbabilityTheory.finiteGammaConv`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, Su Pan, *Inverse Moment Matching Based
  Analysis of Cooperative HARQ-IR over Time-Correlated Nakagami Fading Channels*,
  arXiv:2209.10946 (2022) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
namespace Hypergeometric
open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology ENNReal NNReal

private lemma abs_ascPochhammer_eval_le (u : ℝ) {v : ℝ} (huv : |u| ≤ v) (m : ℕ) :
    |(ascPochhammer ℝ m).eval u| ≤ (ascPochhammer ℝ m).eval v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    refine mul_le_mul ih ((abs_add_le u m).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans ih)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]; linarith

private lemma factorial_mul_ascPochhammer_natCast_add_one (N m : ℕ) :
    (N ! : ℝ) * (ascPochhammer ℝ m).eval ((N : ℝ) + 1) = ((N + m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast; ring

private lemma abs_ascPochhammer_div_factorial_le (a : ℝ) (m : ℕ) :
    |(ascPochhammer ℝ m).eval a| / (m ! : ℝ) ≤ (2 : ℝ) ^ ⌈|a|⌉₊ * (2 : ℝ) ^ m := by
  let N : ℕ := ⌈|a|⌉₊
  have h1 := abs_ascPochhammer_eval_le a (show |a| ≤ (N : ℝ) + 1 by linarith [Nat.le_ceil |a|]) m
  have hnat : ((N + m).choose m * m ! * N ! : ℕ) = (N + m)! := by
    simpa only [Nat.add_sub_cancel_right] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m N)
  have hcast : (((N + m).choose m : ℝ) * (m ! : ℝ)) * (N ! : ℝ) = ((N + m)! : ℝ) := by
    exact_mod_cast hnat
  have hchoose : (ascPochhammer ℝ m).eval ((N : ℝ) + 1) / (m ! : ℝ) = ((N + m).choose m : ℝ) := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
    refine mul_right_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero) ?_
    rw [hcast, mul_comm _ (N ! : ℝ), factorial_mul_ascPochhammer_natCast_add_one]
  have h2pow : ((N + m).choose m : ℝ) ≤ (2 : ℝ) ^ (N + m) := by
    exact_mod_cast Nat.choose_le_two_pow (N + m) m
  exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans
    (by rw [hchoose]; exact h2pow.trans_eq (pow_add 2 N m))

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K}
    (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, h⟩; exact hc k (by linear_combination h)

private lemma exists_factorial_div_abs_ascPochhammer_le (d : ℝ) :
    ∃ C > 0, ∀ N : ℕ, (N ! : ℝ) / |(ascPochhammer ℝ N).eval d| ≤ C * (2 : ℝ) ^ N := by
  let s : ℕ → ℝ := fun N ↦ (N ! : ℝ) / |(ascPochhammer ℝ N).eval d|
  have hs_nn (k : ℕ) : 0 ≤ s k := by dsimp [s]; positivity
  have hCpos (M : ℕ) : 0 < 1 + ∑ j ∈ range M, s j :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ ↦ hs_nn j)
  have hlow (M N : ℕ) (hN : N ≤ M) : s N ≤ (1 + ∑ k ∈ range (M + 1), s k) * (2 : ℝ) ^ N := by
    have hle := single_le_sum (fun j _ ↦ hs_nn j) (mem_range.mpr (Nat.lt_succ_of_le hN))
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    nlinarith [hCpos (M + 1)]
  by_cases hd : ∃ k : ℕ, d + k = 0
  · obtain ⟨k, hk⟩ := hd; refine ⟨1 + ∑ j ∈ range (k + 1), s j, hCpos (k + 1), fun N ↦ ?_⟩
    by_cases hNk : N ≤ k
    · exact hlow k N hNk
    · have h0 : (ascPochhammer ℝ N).eval d = 0 := by
        rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨k, by omega, by linarith⟩
      change s N ≤ _; simp only [s, h0, abs_zero, div_zero]
      exact mul_nonneg (hCpos (k + 1)).le (by positivity)
  · push Not at hd; let K : ℕ := 2 * ⌈|d|⌉₊ + 1; let C : ℝ := 1 + ∑ k ∈ range (K + 1), s k
    refine ⟨C, hCpos (K + 1), fun N ↦ ?_⟩; change s N ≤ C * (2 : ℝ) ^ N; induction N with
    | zero => exact hlow K 0 (Nat.zero_le K)
    | succ N ih =>
      by_cases hNK : N + 1 ≤ K
      · exact hlow K (N + 1) hNK
      · have hKN : K ≤ N := by omega
        have hpoch_ne := abs_ne_zero.mpr (ascPochhammer_eval_ne_zero hd N)
        have hdn_pos : 0 < |d + (N : ℝ)| := abs_pos.mpr (hd N)
        have hrec : s (N + 1) = (((N : ℝ) + 1) / |d + (N : ℝ)|) * s N := by
          dsimp only [s]; rw [ascPochhammer_succ_eval, abs_mul, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add_one]; field_simp [hpoch_ne, hdn_pos.ne']
        have hstep : ((N : ℝ) + 1) / |d + (N : ℝ)| ≤ 2 := by
          rw [div_le_iff₀ hdn_pos]
          have h1 : |d| ≤ (⌈|d|⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (2 * ⌈|d|⌉₊ + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
          have hN : (N : ℝ) = |(d + (N : ℝ)) + (-d)| := by
            rw [show (d + (N : ℝ)) + (-d) = (N : ℝ) by ring]
            exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)).symm
          linarith [hN.trans_le (by simpa only [abs_neg] using abs_add_le (d + (N : ℝ)) (-d))]
        exact (hrec ▸ mul_le_mul hstep ih (hs_nn N) (by norm_num)).trans_eq (by rw [pow_succ]; ring)

private lemma prod_factorial_le_factorial_sum {n : ℕ} (m : Fin n → ℕ) :
    ∏ i, ((m i)! : ℝ) ≤ ((∑ i, m i)! : ℝ) := by
  have hnat : ∀ (k : ℕ) (g : Fin k → ℕ), ∏ i, (g i)! ≤ (∑ i, g i)! := fun k g ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]; set S : ℕ := ∑ i : Fin k, g i.succ
      have h1 := Nat.mul_le_mul_left (g 0)! (ih fun i ↦ g i.succ)
      have h2 : (g 0)! * S ! ≤ (g 0 + S).choose (g 0) * (g 0)! * S ! := by
        simpa [one_mul, Nat.mul_assoc] using
          Nat.mul_le_mul_right ((g 0)! * S !) (Nat.choose_pos (Nat.le_add_right (g 0) S))
      exact h1.trans (h2.trans_eq (by simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (g 0) S)))
  exact_mod_cast hnat n m

private lemma tsum_prod_pi_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k ↦ ‖f i k‖)) :
    Summable (fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, f i (m i)‖) ∧
      (∑' m : Fin n → ℕ, ∏ i : Fin n, f i (m i)) = ∏ i : Fin n, ∑' k : ℕ, f i k := by
  induction n with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦
      False.elim (hm (Finset.mem_singleton.mpr (Subsingleton.elim m 0))), ?_⟩
    rw [tsum_eq_single 0 fun m hm ↦ False.elim (hm (Subsingleton.elim m 0))]; simp
  | succ n ih =>
    have ih' := ih (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    have hprod_eq (p : ℕ × (Fin n → ℕ)) :
        (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      dsimp [e]; rw [Fin.prod_univ_succ]; rfl
    have hnorm_sum := ((hf 0).mul_of_nonneg ih'.1 (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm
    refine ⟨e.summable_iff.mp (hnorm_sum.congr fun p ↦ by dsimp; rw [hprod_eq p]), ?_⟩
    rw [← e.tsum_eq]; have hval_sum := hnorm_sum.of_norm
    rw [tsum_congr hprod_eq,
      hval_sum.tsum_prod' (fun _ ↦ hval_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    simp_rw [tsum_mul_left, tsum_mul_right, ih'.2, Fin.prod_univ_succ]

private lemma gamma_add_nat_eq_ascPochhammer_mul {c : ℝ} (hc : 0 < c) (M : ℕ) :
    Real.Gamma (c + (M : ℝ)) = (ascPochhammer ℝ M).eval c * Real.Gamma c := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]; ring

private lemma neg_one_pow_mul_ringChoose_neg (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma binomialSeries_neg_term (b y : ℝ) (n : ℕ) :
    ((binomialSeries ℝ (-b) n) (fun _ ↦ -y)) = (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n := by
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma neg_mem_eball_one {y : ℝ} (hy : |y| < 1) : -y ∈ Metric.eball (0 : ℝ) 1 := by
  rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
  exact ENNReal.ofReal_lt_one.mpr hy

private lemma hasSum_one_sub_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum (neg_mem_eball_one hy)
  rw [zero_add, ← sub_eq_add_neg] at h
  exact h.congr_fun fun n ↦ (binomialSeries_neg_term b y n).symm

private lemma summable_norm_one_sub_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n‖) :=
  ((binomialSeries ℝ (-b)).summable_norm_apply (Metric.eball_subset_eball
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).r_le (neg_mem_eball_one hy))).congr
    fun n ↦ congrArg norm (binomialSeries_neg_term b y n)

private lemma continuous_fin_prod {n : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin n → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∏ i, f i x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)

private lemma summable_majorant {n : ℕ} (M : ℝ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Summable fun m : Fin n → ℕ ↦ M * ∏ i : Fin n, (r i ^ m i / ((m i)! : ℝ)) := by
  have hpi := (tsum_prod_pi_fin (fun i k ↦ r i ^ k / (k ! : ℝ)) fun i ↦
    (Real.summable_pow_div_factorial (r i)).congr fun k ↦ by
      have := hr i; rw [Real.norm_of_nonneg (by positivity)]).1
  exact (hpi.mul_left M).congr fun m ↦ by
    congr 1; exact Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ by have := hr i; positivity)

private lemma continuous_multivariate_power_series {n : ℕ} (coeff : (Fin n → ℕ) → ℝ)
    (hbound : ∃ M > 0, ∃ K ≥ 0, ∀ (z : Fin n → ℝ) (m : Fin n → ℕ),
      ‖coeff m * ∏ i, z i ^ m i‖ ≤ M * ∏ i : Fin n, ((K * |z i|) ^ m i / ((m i)! : ℝ))) :
    Continuous (fun z : Fin n → ℝ ↦ ∑' m : Fin n → ℕ, coeff m * ∏ i, z i ^ m i) := by
  obtain ⟨M, hM_pos, K, hK_nn, hM⟩ := hbound; rw [continuous_iff_continuousAt]; intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hz₀_mem : z₀ ∈ Metric.ball (0 : Fin n → ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg z₀]
  have hcont_sub : Continuous
      ((Metric.ball (0 : Fin n → ℝ) R).domRestrict fun z ↦ ∑' m, coeff m * ∏ i, z i ^ m i) := by
    change Continuous fun z : Metric.ball (0 : Fin n → ℝ) R ↦ ∑' m, coeff m * ∏ i, z.val i ^ m i
    refine continuous_tsum (fun m ↦ continuous_const.mul (continuous_fin_prod _ fun i ↦
      ((continuous_apply i).comp continuous_subtypeVal).pow _))
      (summable_majorant M (fun _ ↦ K * R) fun _ ↦ mul_nonneg hK_nn (by positivity)) fun m z ↦ ?_
    have hz_le : ∀ i, |z.val i| ≤ R := fun i ↦ (norm_le_pi_norm z.val i).trans
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp z.property).le)
    exact (hM z.val m).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ ↦ by positivity) fun i _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀
        (by positivity) (mul_le_mul_of_nonneg_left (hz_le i) hK_nn) _) (Nat.cast_nonneg _))
      hM_pos.le)
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt
    (Metric.isOpen_ball.mem_nhds hz₀_mem)

private lemma exists_phi2_bound_factor {n : ℕ} (b : Fin n → ℝ) (c : ℝ) :
    ∃ M > 0, ∀ (z : Fin n → ℝ) (m : Fin n → ℕ),
      ‖lauricellaPhi2Coeff b c m * ∏ i, z i ^ m i‖ ≤
        M * ∏ i : Fin n, ((4 * |z i|) ^ m i / ((m i)! : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_factorial_div_abs_ascPochhammer_le c
  refine ⟨C * ∏ i, (2 : ℝ) ^ ⌈|b i|⌉₊,
    mul_pos hC_pos (Finset.prod_pos fun i _ ↦ pow_pos (by norm_num) _), fun z m ↦ ?_⟩
  rw [Real.norm_eq_abs, lauricellaPhi2Coeff_def, abs_mul, abs_div, abs_mul]
  by_cases hzero : |(ascPochhammer ℝ (∑ i, m i)).eval c| = 0
  · rw [hzero, zero_mul, div_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC_pos.le (Finset.prod_nonneg fun i _ ↦ by positivity))
      (Finset.prod_nonneg fun i _ ↦ by positivity)
  · have hfac_pos : 0 < ∏ i : Fin n, ((m i)! : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (m i).factorial_pos
    have hS_pos : 0 < ((∑ i, m i)! : ℝ) := Nat.cast_pos.mpr (∑ i, m i).factorial_pos
    have hrewrite : |∏ i, (ascPochhammer ℝ (m i)).eval (b i)| /
          (|(ascPochhammer ℝ (∑ i, m i)).eval c| * |∏ i, ((m i)! : ℝ)|) * |∏ i, z i ^ m i| =
        (∏ i, (|(ascPochhammer ℝ (m i)).eval (b i)| / ((m i)! : ℝ))) *
          (((∑ i, m i)! : ℝ) / |(ascPochhammer ℝ (∑ i, m i)).eval c|) *
          ((∏ i, ((m i)! : ℝ)) / ((∑ i, m i)! : ℝ)) * (∏ i, (|z i| ^ m i / ((m i)! : ℝ))) := by
      rw [abs_of_pos hfac_pos, abs_prod, abs_prod, Finset.prod_div_distrib, Finset.prod_div_distrib]
      simp_rw [abs_pow]; field_simp [hS_pos.ne', hfac_pos.ne', hzero]
    have h1 : ∏ i, (|(ascPochhammer ℝ (m i)).eval (b i)| / ((m i)! : ℝ)) ≤
        (∏ i, (2 : ℝ) ^ ⌈|b i|⌉₊) * (2 : ℝ) ^ (∑ i, m i) := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
        abs_ascPochhammer_div_factorial_le (b i) (m i)).trans_eq ?_
      rw [Finset.prod_mul_distrib]; congr 1; rw [Finset.prod_pow_eq_pow_sum]
    have h2 := hC (∑ i, m i)
    have h3 := div_le_one_of_le₀ (prod_factorial_le_factorial_sum m) hS_pos.le
    rw [hrewrite]
    calc (∏ i, (|(ascPochhammer ℝ (m i)).eval (b i)| / ((m i)! : ℝ))) *
          (((∑ i, m i)! : ℝ) / |(ascPochhammer ℝ (∑ i, m i)).eval c|) *
          ((∏ i, ((m i)! : ℝ)) / ((∑ i, m i)! : ℝ)) * (∏ i, (|z i| ^ m i / ((m i)! : ℝ)))
        ≤ ((∏ i, (2 : ℝ) ^ ⌈|b i|⌉₊) * (2 : ℝ) ^ (∑ i, m i)) *
            (C * (2 : ℝ) ^ (∑ i, m i)) * 1 * (∏ i, (|z i| ^ m i / ((m i)! : ℝ))) := by gcongr
      _ = (C * ∏ i, (2 : ℝ) ^ ⌈|b i|⌉₊) *
            ((∏ i, (4 : ℝ) ^ m i) * ∏ i, (|z i| ^ m i / ((m i)! : ℝ))) := by
          rw [Finset.prod_pow_eq_pow_sum (s := Finset.univ) (f := fun i ↦ m i),
            show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      _ = (C * ∏ i, (2 : ℝ) ^ ⌈|b i|⌉₊) * ∏ i, ((4 * |z i|) ^ m i / ((m i)! : ℝ)) := by
          rw [← Finset.prod_mul_distrib]; congr 1
          exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow]; ring

/-- Global absolute summability of `Hypergeometric.lauricellaPhi2 b c z` for all `b`, `c`, `z`. -/
theorem summable_norm_lauricellaPhi2 {n : ℕ} (b : Fin n → ℝ) (c : ℝ) (z : Fin n → ℝ) :
    Summable (fun m : Fin n → ℕ ↦ ‖lauricellaPhi2Coeff b c m * ∏ i, z i ^ m i‖) := by
  obtain ⟨M, _, hM⟩ := exists_phi2_bound_factor b c
  exact (summable_majorant M (fun i ↦ 4 * |z i|) fun i ↦ by positivity).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (hM z)

/-- Continuity of `z ↦ Hypergeometric.lauricellaPhi2 b c z` on all of `Fin n → ℝ`. -/
theorem continuous_lauricellaPhi2 {n : ℕ} (b : Fin n → ℝ) (c : ℝ) :
    Continuous (fun z : Fin n → ℝ ↦ lauricellaPhi2 b c z) := by
  simp_rw [lauricellaPhi2_def]; obtain ⟨M, hM_pos, hM⟩ := exists_phi2_bound_factor b c
  exact continuous_multivariate_power_series (lauricellaPhi2Coeff b c)
    ⟨M, hM_pos, 4, by norm_num, hM⟩

/-- Origin limit `lauricellaPhi2 b c z → 1` as `z → 0`. -/
theorem tendsto_lauricellaPhi2_zero {n : ℕ} (b : Fin n → ℝ) (c : ℝ) :
    Tendsto (fun z : Fin n → ℝ ↦ lauricellaPhi2 b c z) (𝓝 0) (𝓝 1) := by
  simpa only [lauricellaPhi2_zero] using (continuous_lauricellaPhi2 b c).tendsto 0

private lemma prod_mul_pow_eq {n : ℕ} (d : Fin n → ℝ) (t : ℝ) (m : Fin n → ℕ) :
    ∏ i : Fin n, (d i * t) ^ m i = (∏ i, d i ^ m i) * t ^ (∑ i, m i) := by
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma rpow_sub_one_mul_pow {t : ℝ} (ht : 0 < t) (a : ℝ) (M : ℕ) :
    t ^ (a - 1) * t ^ M = t ^ (a + (M : ℝ) - 1) := by
  rw [← Real.rpow_natCast t M, ← Real.rpow_add ht]; congr 1; ring

private lemma integrable_of_summable_integral_norm {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} {F : ι → α → ℝ} {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ)
    (hle : ∀ᵐ a ∂μ, ‖f a‖ₑ ≤ ∑' i, ‖F i a‖ₑ) : Integrable f μ := by
  refine ⟨hf_meas, lt_of_le_of_lt ((lintegral_mono_ae hle).trans_eq
    (lintegral_tsum fun i ↦ (hF_int i).1.eNorm)) ?_⟩
  have h_eq (i : ι) : ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
    simp_rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact (ofReal_integral_eq_lintegral_ofReal (hF_int i).norm
      (.of_forall fun _ ↦ norm_nonneg _)).symm
  simp_rw [h_eq]; rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]; exact ENNReal.ofReal_lt_top

private lemma integral_rpow_exp_mul_const {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (M : ℕ) (K : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), K * (t ^ (a + (M : ℝ) - 1) * Real.exp (-(s * t))) =
      K * ((ascPochhammer ℝ M).eval a * Real.Gamma a * (1 / s) ^ (a + (M : ℝ))) := by
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hs,
    gamma_add_nat_eq_ascPochhammer_mul ha M]; ring

private lemma integral_norm_rpow_exp_mul_const {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (M : ℕ)
    (K : ℝ) {F : ℝ → ℝ} (hF : ∀ {t : ℝ}, 0 < t → F t = K * (t ^ (a + (M : ℝ) - 1) *
      Real.exp (-(s * t)))) : ∫ t in Set.Ioi (0 : ℝ), ‖F t‖ =
      |K| * ((ascPochhammer ℝ M).eval a * Real.Gamma a * (1 / s) ^ (a + (M : ℝ))) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [hF ht, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)],
    integral_rpow_exp_mul_const ha hs M |K|]

private lemma continuous_exp_neg_mul (a : ℝ) : Continuous (fun t : ℝ ↦ Real.exp (-(a * t))) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id').neg

private lemma continuousOn_rpow_lauricellaPhi2 {n : ℕ} (A c : ℝ) (b d : Fin n → ℝ) :
    ContinuousOn (fun t : ℝ ↦ A * t ^ (c - 1) / Real.Gamma c *
      lauricellaPhi2 b c (fun i ↦ d i * t)) (Set.Ioi 0) :=
  ((continuousOn_const.mul ((continuousOn_id (s := Set.Ioi (0 : ℝ))).rpow_const
    fun _ (ht : 0 < _) ↦ Or.inl ht.ne')).div_const _).mul
    ((continuous_lauricellaPhi2 b c).comp
      (continuous_pi fun _ ↦ continuous_const.mul continuous_id')).continuousOn

private lemma laplace_lauricellaPhi2_setup {n : ℕ} (b d : Fin n → ℝ) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hd : ∀ i, |d i| < s) :
    let G : (Fin n → ℕ) → ℝ → ℝ := fun m t ↦ Real.exp (-(s * t)) *
      (t ^ (c - 1) / Real.Gamma c * (lauricellaPhi2Coeff b c m * ∏ i, (d i * t) ^ m i))
    (∀ m, IntegrableOn (G m) (Set.Ioi 0)) ∧
      Summable (fun m ↦ ∫ t in Set.Ioi (0 : ℝ), ‖G m t‖) ∧
      (∑' m : Fin n → ℕ, ∫ t in Set.Ioi (0 : ℝ), G m t) =
        s ^ (-c) * ∏ i, (1 - d i / s) ^ (-b i) := by
  intro G
  have hG_eq (m : Fin n → ℕ) {t : ℝ} (ht : 0 < t) :
      G m t = (lauricellaPhi2Coeff b c m / Real.Gamma c * ∏ i, d i ^ m i) *
        (t ^ (c + (∑ i, m i : ℕ) - 1) * Real.exp (-(s * t))) := by
    dsimp only [G]; rw [prod_mul_pow_eq, ← rpow_sub_one_mul_pow ht]; ring
  have hG_int (m : Fin n → ℕ) : IntegrableOn (G m) (Set.Ioi 0) := IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < c + (∑ i, m i : ℕ))
      hs).const_mul (lauricellaPhi2Coeff b c m / Real.Gamma c * ∏ i, d i ^ m i))
    (fun t ht ↦ (hG_eq m ht).symm) measurableSet_Ioi
  have hGc_pos : 0 < Real.Gamma c := Real.Gamma_pos_of_pos hc
  have hpoch_pos (m : Fin n → ℕ) := ascPochhammer_pos (∑ i, m i) c hc
  have hs_rpow (m : Fin n → ℕ) :
      (1 / s) ^ (c + (∑ i, m i : ℕ)) = s ^ (-c) * ∏ i, (s⁻¹) ^ m i := by
    rw [Real.rpow_add (one_div_pos.mpr hs), one_div, Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le, Real.rpow_natCast, Finset.prod_pow_eq_pow_sum]
  have hG_val (m : Fin n → ℕ) : ∫ t in Set.Ioi (0 : ℝ), G m t = s ^ (-c) *
      ∏ i, ((ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hG_eq m ht),
      integral_rpow_exp_mul_const hc hs, hs_rpow, lauricellaPhi2Coeff_def]
    simp_rw [div_eq_mul_inv, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]; field_simp [hGc_pos.ne', (hpoch_pos m).ne']
  have hG_norm_val (m : Fin n → ℕ) : ∫ t in Set.Ioi (0 : ℝ), ‖G m t‖ = s ^ (-c) *
      ∏ i, ‖(ascPochhammer ℝ (m i)).eval (b i) / ((m i)! : ℝ) * (d i / s) ^ m i‖ := by
    have hfac_pos : 0 < ∏ i : Fin n, ((m i)! : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (m i).factorial_pos
    rw [integral_norm_rpow_exp_mul_const hc hs (∑ i, m i) _ (hG_eq m), hs_rpow,
      lauricellaPhi2Coeff_def, abs_mul, abs_div, abs_div, abs_mul, abs_of_pos hfac_pos,
      abs_prod, abs_prod, abs_of_pos hGc_pos, abs_of_pos (hpoch_pos m)]
    have hmf (i : Fin n) : |((m i)! : ℝ)| = ((m i)! : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (m i).factorial_pos)
    simp_rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, hmf, abs_of_pos hs, div_eq_mul_inv,
      mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]; field_simp [hGc_pos.ne', (hpoch_pos m).ne']
  have hds (i : Fin n) : |d i / s| < 1 := by rw [abs_div, abs_of_pos hs, div_lt_one hs]; exact hd i
  have hpi := tsum_prod_pi_fin
    (fun i k ↦ (ascPochhammer ℝ k).eval (b i) / (k ! : ℝ) * (d i / s) ^ k)
    (fun i ↦ summable_norm_one_sub_rpow_neg (b i) (hds i))
  refine ⟨hG_int, ?_, ?_⟩
  · simp_rw [hG_norm_val]
    exact (hpi.1.mul_left (s ^ (-c))).congr fun m ↦ by congr 1; rw [Real.norm_eq_abs, abs_prod]; rfl
  · simp_rw [hG_val, tsum_mul_left, hpi.2]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (hasSum_one_sub_rpow_neg (b i) (hds i)).tsum_eq

/-- Exponentially weighted integrability on `(0, ∞)` of
`t ^ (c - 1) / Γ(c) * Φ₂^(n)(b; c; d₁ t, …, dₙ t)` when `0 < c`, `0 < s`, and `|d i| < s`. -/
theorem lauricellaPhi2_integrableOn_exp {n : ℕ} (b d : Fin n → ℝ) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hd : ∀ i, |d i| < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) *
      (t ^ (c - 1) / Real.Gamma c * lauricellaPhi2 b c (fun i ↦ d i * t))) (Set.Ioi 0) := by
  let G : (Fin n → ℕ) → ℝ → ℝ := fun m t ↦ Real.exp (-(s * t)) *
    (t ^ (c - 1) / Real.Gamma c * (lauricellaPhi2Coeff b c m * ∏ i, (d i * t) ^ m i))
  obtain ⟨hG_int, hG_sum, _⟩ := laplace_lauricellaPhi2_setup b d hc hs hd
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(s * t)) *
      (t ^ (c - 1) / Real.Gamma c * lauricellaPhi2 b c (fun i ↦ d i * t))) (Set.Ioi 0) :=
    ((continuous_exp_neg_mul s).continuousOn.mul (continuousOn_rpow_lauricellaPhi2 1 c b d)).congr
      fun t _ ↦ by simp only [Pi.mul_apply, one_mul]
  refine integrable_of_summable_integral_norm (hcont.aestronglyMeasurable measurableSet_Ioi)
    hG_int hG_sum (ae_of_all _ fun t ↦ ?_)
  have ht_sum : Summable (fun m : Fin n → ℕ ↦ ‖G m t‖) :=
    ((summable_norm_lauricellaPhi2 b c (fun i ↦ d i * t)).mul_left
      |Real.exp (-(s * t)) * (t ^ (c - 1) / Real.Gamma c)|).congr fun m ↦ by
      dsimp only [G]; rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]; congr 1; ring
  have hnorm : ‖Real.exp (-(s * t)) *
      (t ^ (c - 1) / Real.Gamma c * lauricellaPhi2 b c (fun i ↦ d i * t))‖ ≤
      ∑' m : Fin n → ℕ, ‖G m t‖ := by
    rw [lauricellaPhi2_def, ← tsum_mul_left, ← tsum_mul_left]; exact norm_tsum_le_tsum_norm ht_sum
  rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq
    ((ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ht_sum).trans
      (tsum_congr fun m ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]))

/-- **Laplace transform of `Hypergeometric.lauricellaPhi2`**: for `0 < c`, `0 < s`, and
`∀ i, |d i| < s`, the Laplace transform of `t ^ (c - 1) / Γ(c) * Φ₂^(n)(b; c; d · t)` on `(0, ∞)`
equals `s ^ (-c) * ∏ i, (1 - d i / s) ^ (-b i)`. -/
theorem laplace_lauricellaPhi2 {n : ℕ} (b d : Fin n → ℝ) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hd : ∀ i, |d i| < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) *
        (t ^ (c - 1) / Real.Gamma c * lauricellaPhi2 b c (fun i ↦ d i * t)) =
      s ^ (-c) * ∏ i, (1 - d i / s) ^ (-b i) := by
  let G : (Fin n → ℕ) → ℝ → ℝ := fun m t ↦ Real.exp (-(s * t)) *
    (t ^ (c - 1) / Real.Gamma c * (lauricellaPhi2Coeff b c m * ∏ i, (d i * t) ^ m i))
  obtain ⟨hG_int, hG_sum, hG_tsum⟩ := laplace_lauricellaPhi2_setup b d hc hs hd
  rw [show (fun t : ℝ ↦ Real.exp (-(s * t)) *
      (t ^ (c - 1) / Real.Gamma c * lauricellaPhi2 b c (fun i ↦ d i * t))) =
      fun t : ℝ ↦ ∑' m : Fin n → ℕ, G m t by
      ext t; rw [lauricellaPhi2_def, ← tsum_mul_left, ← tsum_mul_left],
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum, hG_tsum]

private lemma integrableOn_exp_neg_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * w t) (Set.Ioi 0) := by
  refine Integrable.bdd_mul (c := 1) hw (continuous_exp_neg_mul a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ha ht.le)

private lemma withDensity_Ioi_props {u : ℝ → ℝ} (hu : IntegrableOn u (Set.Ioi 0))
    (hu_nn : ∀ t, 0 ≤ u t) :
    let μ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (u t))
    ((μ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = μ) ∧
      ∀ n : ℕ, TauCeti.laplaceTransform (μ.map Real.toNNReal) n =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((n : ℝ) * t)) * u t := by
  intro μ
  have hae_pos : ∀ᵐ t ∂μ, 0 < t := by
    rw [ae_iff]; change μ (Set.Ioi (0 : ℝ))ᶜ = 0
    rw [withDensity_apply _ measurableSet_Ioi.compl, setLIntegral_measure_zero _ _ (by
      rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])]
  refine ⟨by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    exact (Measure.map_congr (hae_pos.mono fun t ht ↦ Real.coe_toNNReal t ht.le)).trans
      Measure.map_id, fun n ↦ ?_⟩
  have haes : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (x : ℝ))))
      (μ.map Real.toNNReal) :=
    ((continuous_exp_neg_mul n).comp NNReal.continuous_coe).aestronglyMeasurable
  rw [TauCeti.laplaceTransform_apply, integral_map measurable_real_toNNReal.aemeasurable haes,
    integral_withDensity_eq_integral_toReal_smul₀ hu.1.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [ENNReal.toReal_ofReal (hu_nn t), Real.coe_toNNReal t ht.le, smul_eq_mul, mul_comm]

/-- **Half-line Laplace transform uniqueness (`L¹` / a.e. form)**: if `f, g : ℝ → ℝ` satisfy
`IntegrableOn (fun t ↦ exp (-s₀ * t) * · t) (Ioi 0)` and have equal Laplace transforms on
`[s₀, ∞)`, then `f =ᵐ[volume.restrict (Ioi 0)] g`. -/
theorem eq_of_eq_laplaceTransform_Ioi {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * f t) (Set.Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * g t) (Set.Ioi 0))
    (heq : ∀ s ≥ s₀, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * f t =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * g t) :
    f =ᵐ[volume.restrict (Set.Ioi 0)] g := by
  let u : ℝ → ℝ := fun t ↦ max (Real.exp (-(s₀ * t)) * f t - Real.exp (-(s₀ * t)) * g t) 0
  let v : ℝ → ℝ := fun t ↦ max (Real.exp (-(s₀ * t)) * g t - Real.exp (-(s₀ * t)) * f t) 0
  have hu : IntegrableOn u (Set.Ioi 0) := (hf.sub hg).pos_part
  have hv : IntegrableOn v (Set.Ioi 0) := (hg.sub hf).pos_part
  let μ₁ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (u t))
  let μ₂ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (v t))
  have := isFiniteMeasure_withDensity_ofReal hu.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal hv.hasFiniteIntegral
  let ν₁ := μ₁.map Real.toNNReal; let ν₂ := μ₂.map Real.toNNReal
  have := Measure.isFiniteMeasure_map μ₁ Real.toNNReal
  have := Measure.isFiniteMeasure_map μ₂ Real.toNNReal
  obtain ⟨hback₁, hL₁⟩ := withDensity_Ioi_props hu (fun _ ↦ le_max_right _ _)
  obtain ⟨hback₂, hL₂⟩ := withDensity_Ioi_props hv (fun _ ↦ le_max_right _ _)
  have hmax (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with hx | hx <;> simp [hx]
  have hlap_eq (n : ℕ) : TauCeti.laplaceTransform ν₁ n = TauCeti.laplaceTransform ν₂ n := by
    have hdiff : (fun t : ℝ ↦ Real.exp (-((n : ℝ) * t)) * u t - Real.exp (-((n : ℝ) * t)) * v t) =
        fun t : ℝ ↦ Real.exp (-((s₀ + n) * t)) * f t - Real.exp (-((s₀ + n) * t)) * g t := by
      ext t
      have hexp : Real.exp (-((n : ℝ) * t)) * Real.exp (-(s₀ * t)) = Real.exp (-((s₀ + n) * t)) :=
        by rw [← Real.exp_add]; congr 1; ring
      dsimp only [u, v]
      rw [← mul_sub, ← neg_sub (Real.exp (-(s₀ * t)) * f t), hmax, mul_sub, ← mul_assoc,
        ← mul_assoc, hexp]
    have hshift {w : ℝ → ℝ} (hw : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * w t) (Set.Ioi 0)) :
        IntegrableOn (fun t : ℝ ↦ Real.exp (-((s₀ + n) * t)) * w t) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_of_nonneg (Nat.cast_nonneg n) hw).congr_fun (fun t _ ↦ by
        dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
    have hsub : TauCeti.laplaceTransform ν₁ n - TauCeti.laplaceTransform ν₂ n = 0 := by
      rw [hL₁ n, hL₂ n, ← integral_sub (integrableOn_exp_neg_mul_of_nonneg (Nat.cast_nonneg n) hu)
        (integrableOn_exp_neg_mul_of_nonneg (Nat.cast_nonneg n) hv), hdiff,
        integral_sub (hshift hf) (hshift hg),
        heq (s₀ + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]), sub_self]
    linarith
  have hν : ν₁ = ν₂ := TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq hlap_eq
  have hμ : μ₁ = μ₂ := hback₁.symm.trans ((congrArg (Measure.map ((↑) : ℝ≥0 → ℝ)) hν).trans hback₂)
  have htop : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (u t)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (f := u) (ae_of_all _ fun _ ↦ le_max_right _ _)).mp
      hu.hasFiniteIntegral).ne
  filter_upwards [(MeasureTheory.withDensity_eq_iff hu.1.aemeasurable.ennreal_ofReal
    hv.1.aemeasurable.ennreal_ofReal htop).mp hμ] with t ht
  have huv := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp ht
  have hzero : Real.exp (-(s₀ * t)) * f t - Real.exp (-(s₀ * t)) * g t = 0 := by
    rw [← hmax (Real.exp (-(s₀ * t)) * f t - Real.exp (-(s₀ * t)) * g t), neg_sub]; linarith
  exact mul_left_cancel₀ (Real.exp_pos _).ne' (sub_eq_zero.mp hzero)

/-- **Half-line Laplace transform uniqueness (continuous functions)**: continuous functions on
`(0, ∞)` with equal Laplace transforms on `[s₀, ∞)` agree everywhere on `(0, ∞)`. -/
theorem eqOn_of_eq_laplaceTransform_Ioi {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * f t) (Set.Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * g t) (Set.Ioi 0))
    (heq : ∀ s ≥ s₀, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * f t =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * g t) : Set.EqOn f g (Set.Ioi 0) :=
  MeasureTheory.Measure.eqOn_of_ae_eq (eq_of_eq_laplaceTransform_Ioi hf hg heq) hf_cont hg_cont
    (by rw [isOpen_Ioi.interior_eq]; exact subset_closure)

end Hypergeometric

namespace ProbabilityTheory
open Filter Finset MeasureTheory Hypergeometric
open scoped Topology ENNReal NNReal

private def posExt (N : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ := if k < N then f k else 1

private lemma posExt_pos {N : ℕ} {f : ℕ → ℝ} (hf : ∀ i < N, 0 < f i) (k : ℕ) :
    0 < posExt N f k := by dsimp only [posExt]; split_ifs with h <;> [exact hf k h; exact one_pos]

private lemma posExt_eq_of_lt {N : ℕ} {f : ℕ → ℝ} {i : ℕ} (hi : i < N) : posExt N f i = f i := by
  dsimp only [posExt]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma finiteGammaConv_posExt (N : ℕ) (b c : ℕ → ℝ) :
    finiteGammaConv N b c = finiteGammaConv N (posExt N b) (posExt N c) := by
  have hcongr : ∀ (M : ℕ), (∀ i < M, b i = posExt N b i) → (∀ i < M, c i = posExt N c i) →
      finiteGammaConv M b c = finiteGammaConv M (posExt N b) (posExt N c) := fun M hb hc ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [finiteGammaConv_succ, finiteGammaConv_succ, ih (fun i hi ↦ hb i (by omega))
        (fun i hi ↦ hc i (by omega)), hb M (Nat.lt_succ_self M), hc M (Nat.lt_succ_self M)]
  exact hcongr N (fun _ hi ↦ (posExt_eq_of_lt hi).symm) (fun _ hi ↦ (posExt_eq_of_lt hi).symm)

private lemma gammaScaleMeasure_eq_withDensity_Ioi {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    let rho : ℝ → ℝ := fun t ↦ if 0 < t then gammaPDFReal b c⁻¹ t else 0
    Measurable rho ∧ (∀ t, 0 ≤ rho t) ∧ (∀ t ≤ 0, rho t = 0) ∧
      (∫⁻ t, ENNReal.ofReal (rho t) < ⊤) ∧
      gammaScaleMeasure b c = volume.withDensity (fun t ↦ ENNReal.ofReal (rho t)) := by
  intro rho
  have hmeas : Measurable rho :=
    (measurable_gammaPDFReal b c⁻¹).ite measurableSet_Ioi measurable_const
  have hnn : ∀ t, 0 ≤ rho t := fun t ↦ by
    dsimp only [rho]; split_ifs <;> [exact gammaPDFReal_nonneg hb (inv_pos.mpr hc) t; exact le_rfl]
  have hzero : ∀ t ≤ 0, rho t = 0 := fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_ge
  have hae : (fun t ↦ ENNReal.ofReal (rho t)) =ᵐ[volume]
      fun t ↦ ENNReal.ofReal (gammaPDFReal b c⁻¹ t) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
    rcases lt_or_gt_of_ne ht with h | h <;> simp [rho, gammaPDFReal, h, h.not_gt, h.not_ge]
  have hdens : gammaScaleMeasure b c = volume.withDensity (fun t ↦ ENNReal.ofReal (rho t)) := by
    rw [gammaScaleMeasure_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      withDensity_congr_ae hae]
  have := isProbabilityMeasure_gammaScaleMeasure hb hc
  have hu := congrArg (fun m : Measure ℝ ↦ m Set.univ) hdens
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  exact ⟨hmeas, hnn, hzero, hu ▸ ENNReal.one_lt_top, hdens⟩

private lemma exists_density_finiteGammaConv {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    ∃ rho : ℝ → ℝ, Measurable rho ∧ (∀ t, 0 ≤ rho t) ∧ (∀ t ≤ 0, rho t = 0) ∧
      (∫⁻ t, ENNReal.ofReal (rho t) = 1) ∧
      finiteGammaConv N b c = volume.withDensity (fun t ↦ ENNReal.ofReal (rho t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction k with
  | zero =>
    obtain ⟨hmeas, hnn, hzero, _, hdens⟩ := gammaScaleMeasure_eq_withDensity_Ioi (hb 0) (hc 0)
    rw [← finiteGammaConv_one b c] at hdens
    have := isProbabilityMeasure_finiteGammaConv 1 hb hc
    have hu := congrArg (fun m : Measure ℝ ↦ m Set.univ) hdens
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact ⟨_, hmeas, hnn, hzero, hu.symm, hdens⟩
  | succ k ih =>
    obtain ⟨rho, hrho_meas, hrho_nn, hrho_zero, hrho_int, hrho_dens⟩ := ih (Nat.succ_pos k)
    obtain ⟨hf2_meas, hf2_nn, hf2_zero, hf2_int, hf2_dens⟩ :=
      gammaScaleMeasure_eq_withDensity_Ioi (hb (k + 1)) (hc (k + 1))
    set f2 : ℝ → ℝ := fun t ↦ if 0 < t then gammaPDFReal (b (k + 1)) (c (k + 1))⁻¹ t else 0
    have hconv := withDensity_conv_withDensity_Ioi hrho_meas hf2_meas hrho_nn hf2_nn hrho_zero
      hf2_zero (by rw [hrho_int]; exact ENNReal.one_lt_top) hf2_int
    let rho' : ℝ → ℝ := fun t ↦ if 0 < t then ∫ s in Set.Ioo 0 t, rho (t - s) * f2 s else 0
    have hmeas' : Measurable rho' := by
      have hker : StronglyMeasurable
          (Function.uncurry fun t s : ℝ ↦ if 0 < s ∧ s < t then rho (t - s) * f2 s else 0) :=
        (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_fst))
          ((hrho_meas.comp (measurable_fst.sub measurable_snd)).mul
            (hf2_meas.comp measurable_snd)) measurable_const).stronglyMeasurable
      have hcongr : (fun t : ℝ ↦ ∫ s in Set.Ioo 0 t, rho (t - s) * f2 s) =
          fun t : ℝ ↦ ∫ s : ℝ, if 0 < s ∧ s < t then rho (t - s) * f2 s else 0 := by
        ext t; rw [← integral_indicator measurableSet_Ioo]
        exact integral_congr_ae (.of_forall fun s ↦ by simp only [Set.indicator, Set.mem_Ioo])
      exact (hcongr ▸ hker.integral_prod_right.measurable).ite measurableSet_Ioi measurable_const
    have hnn' : ∀ t, 0 ≤ rho' t := fun t ↦ by
      dsimp only [rho']
      split_ifs <;> [exact integral_nonneg fun s ↦ mul_nonneg (hrho_nn _) (hf2_nn _); exact le_rfl]
    have hzero' : ∀ t ≤ 0, rho' t = 0 :=
      fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_ge
    have hdens' : finiteGammaConv (k + 2) b c =
        volume.withDensity (fun t ↦ ENNReal.ofReal (rho' t)) := by
      rw [finiteGammaConv_succ, hrho_dens, hf2_dens, hconv]
    have := isProbabilityMeasure_finiteGammaConv (k + 2) hb hc
    have hu := congrArg (fun m : Measure ℝ ↦ m Set.univ) hdens'
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact ⟨rho', hmeas', hnn', hzero', hu.symm, hdens'⟩

private lemma finiteGammaConv_density_spec {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i < N, 0 < b i) (hc : ∀ i < N, 0 < c i) :
    let B : ℝ := ∑ i : Fin N, b i
    let g : ℝ → ℝ := fun t ↦ (∏ i : Fin N, c i ^ (-b i)) * t ^ (B - 1) / Real.Gamma B *
      lauricellaPhi2 (fun i : Fin N ↦ b i) B (fun i : Fin N ↦ -(c i)⁻¹ * t)
    finiteGammaConv N b c =
        volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (if 0 < t then g t else 0)) ∧
      ContinuousOn g (Set.Ioi 0) ∧ (∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t) := by
  intro B g
  obtain ⟨rho, hrho_meas, hrho_nn, hrho_zero, hrho_int, hrho_dens⟩ :=
    exists_density_finiteGammaConv hN (posExt_pos hb) (posExt_pos hc)
  have hB_pos : 0 < B :=
    Finset.sum_pos' (fun i _ ↦ (hb i i.isLt).le) ⟨⟨0, hN⟩, Finset.mem_univ _, hb 0 hN⟩
  let P : ℝ := ∏ i : Fin N, c i ^ (-b i); let s₀ : ℝ := 1 + ∑ i : Fin N, (c i)⁻¹
  have hs₀_pos : 0 < s₀ := by
    linarith [show 0 ≤
        ∑ i : Fin N, (c i)⁻¹ from sum_nonneg fun i _ ↦ (inv_pos.mpr (hc i i.isLt)).le]
  have hd_lt (s : ℝ) (hs : s₀ ≤ s) (i : Fin N) : |-(c i)⁻¹| < s := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (hc i i.isLt))]
    linarith [Finset.single_le_sum (fun (j : Fin N) _ ↦ (inv_pos.mpr (hc j j.isLt)).le)
        (mem_univ i)]
  have hg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * g t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((lauricellaPhi2_integrableOn_exp (fun i : Fin N ↦ b i) (fun i : Fin N ↦ -(c i)⁻¹)
        hB_pos hs₀_pos (hd_lt s₀ le_rfl)).const_mul P)
      (fun t _ ↦ by dsimp only [g, P]; ring) measurableSet_Ioi
  have hrho_L1 : Integrable rho volume := ⟨hrho_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hrho_nn), hrho_int]; exact ENNReal.one_lt_top⟩
  have hrho_int_exp := Hypergeometric.integrableOn_exp_neg_mul_of_nonneg hs₀_pos.le
    hrho_L1.integrableOn
  have heq_lap : ∀ s ≥ s₀, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * rho t =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * g t := by
    intro s hs; have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs
    have hLHS : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * rho t =
        ∏ i ∈ Finset.range N, (1 + s * c i) ^ (-b i) := by
      have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * rho t =
          ∫ t, Real.exp (-(s * t)) ∂(finiteGammaConv N (posExt N b) (posExt N c)) := by
        rw [hrho_dens, integral_withDensity_eq_integral_toReal_smul hrho_meas.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
          show (fun t : ℝ ↦ (ENNReal.ofReal (rho t)).toReal • Real.exp (-(s * t))) =
            fun t : ℝ ↦ Real.exp (-(s * t)) * rho t by
            ext t; rw [ENNReal.toReal_ofReal (hrho_nn t), smul_eq_mul, mul_comm],
          ← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun t ht ↦ by rw [hrho_zero t (not_le.mp ht).le, mul_zero])]
      rw [h1, laplace_finiteGammaConv N (posExt_pos hb) (posExt_pos hc) (fun i _ ↦ by
        linarith [neg_neg_of_pos (inv_pos.mpr (posExt_pos hc i))])]
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [posExt_eq_of_lt (Finset.mem_range.mp hi), posExt_eq_of_lt (Finset.mem_range.mp hi)]
    have hRHS : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * g t =
        ∏ i ∈ Finset.range N, (1 + s * c i) ^ (-b i) := by
      rw [show (fun t : ℝ ↦ Real.exp (-(s * t)) * g t) = fun t : ℝ ↦ P * (Real.exp (-(s * t)) *
          (t ^ (B - 1) / Real.Gamma B * lauricellaPhi2 (fun i : Fin N ↦ b i) B
            (fun i : Fin N ↦ -(c i)⁻¹ * t))) by ext t; dsimp only [g, P]; ring,
        integral_const_mul, laplace_lauricellaPhi2 (fun i : Fin N ↦ b i)
          (fun i : Fin N ↦ -(c i)⁻¹) hB_pos hs_pos (hd_lt s hs),
        ← Fin.prod_univ_eq_prod_range (fun i ↦ (1 + s * c i) ^ (-b i)),
        show s ^ (-B) = ∏ i : Fin N, s ^ (-b i) by
          dsimp only [B]; rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hs_pos]]
      dsimp only [P]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hci : 0 < c i := hc i i.isLt; have h1sc : 0 < s * c i := mul_pos hs_pos hci
      have h1div : 0 < 1 - -(c i)⁻¹ / s := by rw [neg_div, sub_neg_eq_add]; positivity
      rw [← mul_assoc, ← Real.mul_rpow hci.le hs_pos.le, mul_comm (c i) s,
        ← Real.mul_rpow h1sc.le h1div.le]; congr 1; field_simp [hci.ne', hs_pos.ne']; ring
    rw [hLHS, hRHS]
  have hae_Ioi : rho =ᵐ[volume.restrict (Set.Ioi 0)] g :=
    eq_of_eq_laplaceTransform_Ioi hrho_int_exp hg_int heq_lap
  have hae_dens : (fun t : ℝ ↦ ENNReal.ofReal (rho t)) =ᵐ[volume]
      fun t : ℝ ↦ ENNReal.ofReal (if 0 < t then g t else 0) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0,
      (ae_restrict_iff' measurableSet_Ioi).mp hae_Ioi] with t ht0 htg
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt h.asymm, hrho_zero t hlt.le]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, htg hgt]
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    Hypergeometric.continuousOn_rpow_lauricellaPhi2 P B (fun i : Fin N ↦ b i)
      (fun i : Fin N ↦ -(c i)⁻¹)
  have hae_min : (fun t : ℝ ↦ min (g t) 0) =ᵐ[volume.restrict (Set.Ioi 0)] fun _ ↦ (0 : ℝ) :=
    hae_Ioi.mono fun s hs ↦ min_eq_right (hs ▸ hrho_nn s)
  have hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦ min_eq_right_iff.mp
    (MeasureTheory.Measure.eqOn_of_ae_eq hae_min (hg_cont.inf continuousOn_const)
      continuousOn_const (by rw [isOpen_Ioi.interior_eq]; exact subset_closure) ht)
  exact ⟨by rw [finiteGammaConv_posExt N b c, hrho_dens, withDensity_congr_ae hae_dens],
    hg_cont, hg_nn⟩

/-- **Exact Lebesgue density of `ProbabilityTheory.finiteGammaConv`** on `(0, ∞)` via
`Hypergeometric.lauricellaPhi2`. -/
theorem finiteGammaConv_eq_withDensity_lauricellaPhi2 {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i < N, 0 < b i) (hc : ∀ i < N, 0 < c i) :
    let B : ℝ := ∑ i : Fin N, b i
    finiteGammaConv N b c = volume.withDensity (fun t : ℝ ↦
      ENNReal.ofReal (if 0 < t then (∏ i : Fin N, c i ^ (-b i)) * t ^ (B - 1) / Real.Gamma B *
        lauricellaPhi2 (fun i : Fin N ↦ b i) B (fun i : Fin N ↦ -(c i)⁻¹ * t) else 0)) :=
  (finiteGammaConv_density_spec hN hb hc).1

/-- For nonpositive `y ≤ 0` and `0 < N`, `cdf (finiteGammaConv N b c) y = 0`. -/
theorem cdf_finiteGammaConv_of_nonpos {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i < N, 0 < b i) (hc : ∀ i < N, 0 < c i) {y : ℝ} (hy : y ≤ 0) :
    cdf (finiteGammaConv N b c) y = 0 := by
  rw [finiteGammaConv_posExt N b c]
  have := isProbabilityMeasure_finiteGammaConv N (posExt_pos hb) (posExt_pos hc)
  rw [cdf_eq_real, measureReal_def]
  have hle := measure_mono (μ := finiteGammaConv N (posExt N b) (posExt N c))
    (Set.Iic_subset_Iic.mpr hy)
  rw [finiteGammaConv_Iic_zero hN, nonpos_iff_eq_zero] at hle; rw [hle, ENNReal.toReal_zero]

private lemma mul_ascPochhammer_eval_add_one (B : ℝ) (M : ℕ) :
    B * (ascPochhammer ℝ M).eval (B + 1) = (ascPochhammer ℝ M).eval B * (B + (M : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← mul_assoc, ih]; push_cast; ring

/-- **Exact cumulative distribution function of `ProbabilityTheory.finiteGammaConv`** for `0 ≤ y`
in terms of `Hypergeometric.lauricellaPhi2`. -/
theorem cdf_finiteGammaConv_eq_lauricellaPhi2 {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i < N, 0 < b i) (hc : ∀ i < N, 0 < c i) {y : ℝ} (hy : 0 ≤ y) :
    let B : ℝ := ∑ i : Fin N, b i
    cdf (finiteGammaConv N b c) y =
      (∏ i : Fin N, c i ^ (-b i)) * y ^ B / Real.Gamma (B + 1) *
        lauricellaPhi2 (fun i : Fin N ↦ b i) (B + 1) (fun i : Fin N ↦ -(c i)⁻¹ * y) := by
  intro B
  have hB_pos : 0 < B :=
    Finset.sum_pos' (fun i _ ↦ (hb i i.isLt).le) ⟨⟨0, hN⟩, Finset.mem_univ _, hb 0 hN⟩
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [cdf_finiteGammaConv_of_nonpos hN hb hc le_rfl, Real.zero_rpow hB_pos.ne', mul_zero,
      zero_div, zero_mul]
  · have : IsProbabilityMeasure (finiteGammaConv N b c) := by
      rw [finiteGammaConv_posExt N b c]
      exact isProbabilityMeasure_finiteGammaConv N (posExt_pos hb) (posExt_pos hc)
    let P : ℝ := ∏ i : Fin N, c i ^ (-b i)
    let g : ℝ → ℝ := fun t ↦ P * t ^ (B - 1) / Real.Gamma B *
      lauricellaPhi2 (fun i : Fin N ↦ b i) B (fun i : Fin N ↦ -(c i)⁻¹ * t)
    obtain ⟨hdens, hg_cont, hg_nn⟩ := finiteGammaConv_density_spec hN hb hc
    have hcdf_Ioc : cdf (finiteGammaConv N b c) y = (finiteGammaConv N b c).real (Set.Ioc 0 y) := by
      have hsplit : Set.Iic y = Set.Iic 0 ∪ Set.Ioc 0 y := by
        ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt t 0).imp id fun h0 ↦ ⟨h0, h⟩,
          fun h ↦ h.elim (fun h0 ↦ h0.trans hy) And.right⟩
      rw [cdf_eq_real, hsplit, measureReal_union (Set.Iic_disjoint_Ioc (le_refl 0))
        measurableSet_Ioc, show (finiteGammaConv N b c).real (Set.Iic 0) = 0 by
          rw [measureReal_def, finiteGammaConv_Iic_zero hN, ENNReal.toReal_zero], zero_add]
    have hmeas_int : (finiteGammaConv N b c).real (Set.Ioc 0 y) = ∫ t in Set.Ioc 0 y, g t := by
      have hlint : (finiteGammaConv N b c) (Set.Ioc 0 y) =
          ∫⁻ t in Set.Ioc 0 y, ENNReal.ofReal (g t) := by
        rw [hdens, withDensity_apply _ measurableSet_Ioc]
        exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          dsimp only [g, P]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]
      have hg_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 y)), 0 ≤ g t :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hg_nn t ht.1
      have hg_int_Ioc : IntegrableOn g (Set.Ioc 0 y) :=
        ⟨(hg_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc,
          (hasFiniteIntegral_iff_ofReal hg_ae).mpr (hlint ▸ measure_lt_top _ _)⟩
      rw [measureReal_def, hlint, ← ofReal_integral_eq_lintegral_ofReal hg_int_Ioc hg_ae,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_ae)]
    let C : (Fin N → ℕ) → ℝ := fun m ↦ P * lauricellaPhi2Coeff (fun i : Fin N ↦ b i) B m /
      Real.Gamma B * ∏ i : Fin N, (-(c i)⁻¹) ^ m i
    let H : (Fin N → ℕ) → ℝ → ℝ := fun m t ↦ C m * t ^ (B + (∑ i, m i : ℕ) - 1)
    have hH_eq (m : Fin N → ℕ) {t : ℝ} (ht : 0 < t) : H m t = (P * t ^ (B - 1) / Real.Gamma B) *
        (lauricellaPhi2Coeff (fun i : Fin N ↦ b i) B m * ∏ i : Fin N, (-(c i)⁻¹ * t) ^ m i) := by
      dsimp only [H, C]; rw [Hypergeometric.prod_mul_pow_eq,
        ← Hypergeometric.rpow_sub_one_mul_pow ht]; ring
    have hrpow_int (m : Fin N → ℕ) : ∫ t in Set.Ioc 0 y, t ^ (B + (∑ i, m i : ℕ) - 1) =
        y ^ B * y ^ (∑ i, m i) / (B + (∑ i, m i : ℕ)) := by
      rw [← intervalIntegral.integral_of_le hy, integral_rpow (Or.inl (by linarith)),
        show B + (∑ i, m i : ℕ) - 1 + 1 = B + (∑ i, m i : ℕ) by ring,
        Real.zero_rpow (by positivity), sub_zero, Real.rpow_add hy_pos, Real.rpow_natCast]
    have hH_int (m : Fin N → ℕ) : IntegrableOn (H m) (Set.Ioc 0 y) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (C m)
    have hH_val (m : Fin N → ℕ) : ∫ t in Set.Ioc 0 y, H m t = (P * y ^ B / Real.Gamma (B + 1)) *
        (lauricellaPhi2Coeff (fun i : Fin N ↦ b i) (B + 1) m *
          ∏ i : Fin N, (-(c i)⁻¹ * y) ^ m i) := by
      dsimp only [H, C]; rw [integral_const_mul, hrpow_int, Hypergeometric.prod_mul_pow_eq,
        Real.Gamma_add_one hB_pos.ne', lauricellaPhi2Coeff_def, lauricellaPhi2Coeff_def]
      have hGB_ne := (Real.Gamma_pos_of_pos hB_pos).ne'
      have hBM_ne : B + (∑ i, m i : ℕ) ≠ 0 := by positivity
      have hpoch_B := (ascPochhammer_pos (∑ i, m i) B hB_pos).ne'
      have hpoch_B1 := (ascPochhammer_pos (∑ i, m i) (B + 1) (by positivity)).ne'
      have hshift := mul_ascPochhammer_eval_add_one B (∑ i, m i)
      field_simp [hGB_ne, hBM_ne, hB_pos.ne', hpoch_B, hpoch_B1]
      linear_combination ((P * ∏ i, (ascPochhammer ℝ (m i)).eval (b i)) *
        ∏ i : Fin N, (-(1 / c i)) ^ m i) * hshift
    have hH_norm (m : Fin N → ℕ) : ∫ t in Set.Ioc 0 y, ‖H m t‖ ≤
        (P * y ^ B / (B * Real.Gamma B)) * ‖lauricellaPhi2Coeff (fun i : Fin N ↦ b i) B m *
          ∏ i : Fin N, (-(c i)⁻¹ * y) ^ m i‖ := by
      have hcongr : ∀ t ∈ Set.Ioc 0 y, ‖H m t‖ = |C m| * t ^ (B + (∑ i, m i : ℕ) - 1) :=
        fun t ht ↦ by
          dsimp only [H]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      have hCy : |C m| * (y ^ B * y ^ ∑ i, m i) = (P * y ^ B / Real.Gamma B) *
          ‖lauricellaPhi2Coeff (fun i : Fin N ↦ b i) B m *
            ∏ i : Fin N, (-(c i)⁻¹ * y) ^ m i‖ := by
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hc i i.isLt) _).le
        have hGB_pos : 0 < Real.Gamma B := Real.Gamma_pos_of_pos hB_pos
        have hyB_nn := Real.rpow_nonneg hy_pos.le B
        have hyM_nn := pow_nonneg hy_pos.le (∑ i, m i)
        rw [Real.norm_eq_abs, ← abs_of_nonneg (div_nonneg (mul_nonneg hP_nn hyB_nn) hGB_pos.le),
          ← abs_mul, ← abs_of_nonneg (mul_nonneg hyB_nn hyM_nn), ← abs_mul]
        congr 1; dsimp only [C]; rw [Hypergeometric.prod_mul_pow_eq]; ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul, hrpow_int,
        ← mul_div_assoc, hCy, div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left
        (inv_anti₀ hB_pos (le_add_of_nonneg_right (Nat.cast_nonneg (∑ i, m i)))) ?_).trans_eq
        (by ring)
      exact mul_nonneg (div_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hc i i.isLt) _).le)
        (Real.rpow_nonneg hy_pos.le B)) (Real.Gamma_pos_of_pos hB_pos).le) (norm_nonneg _)
    have hsum_H_norm : Summable (fun m : Fin N → ℕ ↦ ∫ t in Set.Ioc 0 y, ‖H m t‖) :=
      ((summable_norm_lauricellaPhi2 (fun i : Fin N ↦ b i) B
        (fun i : Fin N ↦ -(c i)⁻¹ * y)).mul_left _).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hH_norm
    have hg_sum : ∫ t in Set.Ioc 0 y, g t = ∫ t in Set.Ioc 0 y, ∑' m : Fin N → ℕ, H m t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [show (fun m ↦ H m t) = fun m ↦ (P * t ^ (B - 1) / Real.Gamma B) *
          (lauricellaPhi2Coeff (fun i : Fin N ↦ b i) B m * ∏ i : Fin N, (-(c i)⁻¹ * t) ^ m i) from
          funext fun m ↦ hH_eq m ht.1, tsum_mul_left, ← lauricellaPhi2_def]
    rw [hcdf_Ioc, hmeas_int, hg_sum,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hsum_H_norm]
    simp_rw [hH_val, tsum_mul_left, ← lauricellaPhi2_def]; dsimp only [P]

/-- **Cumulative distribution function of an `n`-fold Gamma convolution indexed by `Fin n`**. -/
theorem cdf_finGammaConv_eq_lauricellaPhi2 {n : ℕ} (hn : 0 < n) (b θ : Fin n → ℝ)
    (hb : ∀ i, 0 < b i) (hθ : ∀ i, 0 < θ i) {y : ℝ} (hy : 0 ≤ y) :
    let B : ℝ := ∑ i : Fin n, b i
    let bExt : ℕ → ℝ := fun k ↦ if h : k < n then b ⟨k, h⟩ else 1
    let θExt : ℕ → ℝ := fun k ↦ if h : k < n then θ ⟨k, h⟩ else 1
    cdf (finiteGammaConv n bExt θExt) y =
      (∏ i : Fin n, θ i ^ (-b i)) * y ^ B / Real.Gamma (B + 1) *
        lauricellaPhi2 b (B + 1) (fun i : Fin n ↦ -(θ i)⁻¹ * y) := by
  intro B bExt θExt
  have hb' : ∀ i < n, 0 < bExt i := fun i hi ↦ by dsimp only [bExt]; split_ifs; exact hb ⟨i, hi⟩
  have hθ' : ∀ i < n, 0 < θExt i := fun i hi ↦ by dsimp only [θExt]; split_ifs; exact hθ ⟨i, hi⟩
  have hb_pt (i : Fin n) : bExt i = b i := by
    dsimp only [bExt]; split_ifs with h <;> [rfl; exact absurd i.isLt h]
  have hθ_pt (i : Fin n) : θExt i = θ i := by
    dsimp only [θExt]; split_ifs with h <;> [rfl; exact absurd i.isLt h]
  have h := cdf_finiteGammaConv_eq_lauricellaPhi2 hn hb' hθ' hy
  simp_rw [hb_pt, hθ_pt] at h; exact h

end ProbabilityTheory
end
