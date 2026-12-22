module

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower

import PaperLib.NumberTheory.SelbergDelange.ConvolutionTransfer
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.WienerIkehara.SharpCutoff

/-!
# Unconditional Selberg--Wirsing and Piltz Divisor-Power Asymptotics

Unconditional summatory formulas for $\tau_r(n) / n$ and $\tau_r(n)$ at all real orders $r > 0$,
and the quantitative Piltz error bound at all integer orders $k \ge 1$.

## Main declarations

- `ArithmeticFunction.exists_abs_sum_Icc_divisorPow_div_sub_le`,
  `ArithmeticFunction.exists_norm_sum_Icc_divisorPow_ofReal_div_sub_le`
- `ArithmeticFunction.tendsto_sum_Icc_divisorPow`,
  `ArithmeticFunction.exists_sum_Icc_divisorPow_le`,
  `ArithmeticFunction.tendsto_sum_Icc_divisorPow_div`,
  `ArithmeticFunction.tendsto_sum_Icc_divisorPow_ofReal`,
  `ArithmeticFunction.exists_norm_sum_Icc_divisorPow_ofReal_le`
- `ArithmeticFunction.exists_abs_sum_Icc_divisorPow_natCast_sub_le`,
  `ArithmeticFunction.exists_abs_sum_Icc_zeta_pow_sub_le`,
  `ArithmeticFunction.exists_norm_sum_Icc_divisorPow_natCast_complex_sub_le`

## References

* Bikram Misra, Biswajyoti Saha, *Triple convolution sums of the generalised divisor functions
  and related sums over primes*, arXiv:2509.04610 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ArithmeticFunction ArithmeticFunction.zeta Topology
open ArithmeticFunction hiding log
open Filter Finset MeasureTheory Real TauCeti
open Complex hiding exp log Gamma norm_natCast log_inv log_exp exp_zero exp_add deriv_log dist_eq
    differentiableAt_log Gamma_nat_eq_factorial I
/-! ### Internal Arithmetic and Analytic Helpers -/
private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ log x := by
  have hexp : exp 1 ≤ x := (by linarith [exp_one_lt_d9] : exp 1 ≤ 3).trans hx
  simpa using log_le_log (exp_pos 1) hexp

private lemma sum_Icc_zero_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] {c : ℕ → M} (hc0 : c 0 = 0)
    (N : ℕ) : ∑ k ∈ Icc 0 N, c k = ∑ k ∈ Icc 1 N, c k := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le N), sum_cons, hc0, zero_add]
  exact congrArg (Finset.sum · c) (Icc_add_one_left_eq_Ioc 0 N).symm

private lemma log_rpow_le_of_four_le (e : ℝ) {y x : ℝ} (hx : 4 ≤ x) (hy : 2 ≤ y) (hyx : y ≤ x) :
    log y ^ e ≤ (log 2 ^ (-|e|) + 1) * log x ^ |e| := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlo : log 2 ≤ log y := log_le_log zero_lt_two hy
  have hlogx1 : 1 ≤ log x := one_le_log_of_three_le (by linarith)
  rcases le_or_gt e 0 with he | he
  · calc log y ^ e ≤ log 2 ^ (-|e|) * 1 := by
          rw [abs_of_nonpos he, neg_neg, mul_one]; exact rpow_le_rpow_of_nonpos hlog2 hlo he
      _ ≤ (log 2 ^ (-|e|) + 1) * log x ^ |e| := mul_le_mul (by linarith)
          (one_le_rpow hlogx1 (abs_nonneg _)) zero_le_one (by positivity)
  · calc log y ^ e ≤ 1 * log x ^ |e| := by
          rw [one_mul, abs_of_pos he]
          exact rpow_le_rpow (hlog2.trans_le hlo).le (log_le_log (by linarith) hyx) he.le
      _ ≤ (log 2 ^ (-|e|) + 1) * log x ^ |e| := mul_le_mul_of_nonneg_right
          (by linarith [rpow_pos_of_pos hlog2 (-|e|)]) (by positivity)

private lemma abs_sum_Icc_vonMangoldt_div_sub_log_le {y : ℝ} (hy : 1 ≤ y) : |(∑ m ∈ Icc 1 ⌊y⌋₊, Λ m
    / (m : ℝ)) - log y| ≤ 7 := by
  rcases lt_or_ge y 2 with hy2 | hy2
  · rw [Nat.floor_eq_on_Ico 1 y ⟨by norm_num; exact hy, by norm_num; exact hy2⟩, Icc_self,
      sum_singleton, vonMangoldt_apply_one, zero_div, zero_sub, abs_neg,
      abs_of_nonneg (log_nonneg hy)]
    linarith [log_le_sub_one_of_pos (by linarith : 0 < y)]
  · let N : ℕ := ⌊y⌋₊; have hN2 : 2 ≤ N := Nat.le_floor hy2
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN0 : 0 < (N : ℝ) := by linarith
    have hcheb : (∑ n ∈ Ioc 0 N, log (n : ℝ)) = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
      simpa [ArithmeticFunction.vonMangoldt_mul_zeta] using
        ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N
    have hlower : (∑ n ∈ Ioc 0 N, log (n : ℝ)) ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) := by
      rw [hcheb, mul_sum]; refine sum_le_sum fun d hd ↦ ?_
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := (le_div_iff₀ hd0).mpr
        (by exact_mod_cast Nat.div_mul_le_self N d)
      exact (mul_le_mul_of_nonneg_left hdiv vonMangoldt_nonneg).trans_eq (by ring)
    have hupper : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) ≤ (∑ n ∈ Ioc 0 N, log (n : ℝ)) +
      Chebyshev.psi (N : ℝ) := by
      rw [hcheb, Chebyshev.psi, Nat.floor_natCast, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun d hd ↦ ?_; have hd_nat : 0 < d := (mem_Ioc.mp hd).1
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd_nat
      have hdiv : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 :=
        (by rw [div_le_iff₀ hd0, mul_comm]; exact_mod_cast (Nat.lt_mul_div_succ N hd_nat).le)
      exact (le_of_eq (by ring : (N : ℝ) * (Λ d / (d : ℝ)) = Λ d * ((N : ℝ) / d))).trans
        ((mul_le_mul_of_nonneg_left hdiv vonMangoldt_nonneg).trans_eq (by ring))
    have hlo : log (N : ℝ) - 1 ≤ ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) :=
      (by rw [← mul_le_mul_iff_right₀ hN0]; nlinarith [le_sum_log_nat N, hlower])
    have hhi : (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) ≤ log (N : ℝ) + log 4 + 4 := by
      have hsum_up : (∑ n ∈ Ioc 0 N, log (n : ℝ)) ≤ N * log (N : ℝ) :=
        (by simpa using Real.sum_log_le' hN1); rw [← mul_le_mul_iff_right₀ hN0]
      nlinarith [hsum_up, Chebyshev.psi_le_const_mul_self hN0.le, hupper]
    have hlogy_sub : log y - log (N : ℝ) ≤ 1 / 2 := by
      calc log y - log (N : ℝ) = log (y / N) := (log_div (by linarith) hN0.ne').symm
        _ ≤ y / N - 1 := log_le_sub_one_of_pos (div_pos (by linarith) hN0)
        _ ≤ 1 / N := by
            rw [div_sub_one hN0.ne', div_le_div_iff_of_pos_right hN0]
            linarith [Nat.lt_floor_add_one y]
        _ ≤ 1 / 2 := by gcongr; exact_mod_cast hN2
    have hI : Icc 1 N = Ioc 0 N := Icc_add_one_left_eq_Ioc 0 N; rw [hI, abs_le]
    have := log_le_log hN0 (Nat.floor_le (by linarith))
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    constructor <;> linarith

private lemma tendsto_inv_mul_psi_atTop : Tendsto (fun y : ℝ ↦ y⁻¹ * Chebyshev.psi y) atTop (𝓝 1)
    := by
  have hres : vonMangoldt.residueClass (0 : ZMod 1) = (Λ ·) :=
    (by ext n; simp [vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0])
  refine (TauCeti.LSeries.wienerIkehara (a := (Λ ·)) (F := LSeries (fun n ↦ (Λ n : ℂ))) (G :=
    vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1)) (κ := 1) (fun _ ↦ vonMangoldt_nonneg) (fun _
    hs ↦ (LSeriesSummable_vonMangoldt hs).LSeriesHasSum)
    (vonMangoldt.continuousOn_LFunctionResidueClassAux (0 : ZMod 1)) fun s hs ↦ ?_).congr' ?_
  · simpa [hres] using vonMangoldt.eqOn_LFunctionResidueClassAux
      (isUnit_of_subsingleton (0 : ZMod 1)) hs
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y _
  have hI : Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ := Icc_add_one_left_eq_Ioc 0 ⌊y⌋₊; rw [Chebyshev.psi, hI]

private lemma riemannZeta_re_one_add_bounds {η : ℝ} (hη : 0 < η) : 0 ≤ (riemannZeta ((1 + η : ℝ) :
    ℂ)).re ∧ (riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 + η⁻¹ := by
  have hs : 1 < 1 + η := by linarith
  have h1 := (hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).tsum_eq
  refine ⟨by rw [← h1]; exact tsum_nonneg fun _ ↦ by positivity, ?_⟩
  have h2 := ZetaAsymptotics.zeta_limit_aux1 hs
  have h3 : 0 ≤ ZetaAsymptotics.termTSum (1 + η) := tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg
    (n + 1) (1 + η)
  have hcongr : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + η))) = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η) :=
    (by congr 1 with n; rw [rpow_neg (by positivity), one_div])
  rw [← h1, hcongr]; rw [(show 1 + η - 1 = η by ring), one_div] at h2; nlinarith

private lemma mellinWeightIntegral_log_rpow {η b : ℝ} (hη : 0 < η) (hb : -1 < b) : IntegrableOn (fun
    t : ℝ ↦ t ^ (-1 - η) * log t ^ b) (Set.Ioi 1) ∧ mellinWeightIntegral η (fun t ↦ log t ^ b) = η ^
    (-b) * Gamma (b + 1) := by
  have hb1 : 0 < b + 1 := by linarith
  have hval : ∫ u : ℝ in Set.Ioi 0, u ^ b * exp (-(η * u)) = (1 / η) ^ (b + 1) * Gamma (b + 1) :=
    (by simpa [add_sub_cancel_right] using integral_rpow_mul_exp_neg_mul_Ioi hb1 hη)
  have hint0 : IntegrableOn (fun u : ℝ ↦ u ^ b * exp (-(η * u))) (Set.Ioi 0) := .of_integral_ne_zero
    (by rw [hval]; positivity)
  have heq : Set.EqOn (fun u : ℝ ↦ exp u • ((exp u) ^ (-1 - η) * (log (exp u)) ^ b)) (fun u : ℝ ↦ u
    ^ b * exp (-(η * u))) (Set.Ioi 0) := fun u _ ↦ by
    dsimp only; rw [log_exp, smul_eq_mul, rpow_def_of_pos (exp_pos u), log_exp, ← mul_assoc, ←
      exp_add, (show u + u * (-1 - η) = -(η * u) by ring), mul_comm]
  refine ⟨?_, ?_⟩
  · have hcomp := integrableOn_comp_exp_Ioi (fun t : ℝ ↦ t ^ (-1 - η) * log t ^ b) 0
    rw [exp_zero] at hcomp; exact hcomp.mp (hint0.congr_fun heq.symm measurableSet_Ioi)
  · have heq2 : Set.EqOn (fun u : ℝ ↦ exp (-(η * u)) • (log (exp u)) ^ b)
        (fun u : ℝ ↦ u ^ b * exp (-(η * u))) (Set.Ioi 0) := fun u _ ↦ by
      dsimp only; rw [log_exp, smul_eq_mul, mul_comm]
    rw [mellinWeightIntegral_eq_integral_exp, setIntegral_congr_fun measurableSet_Ioi heq2, hval,
      smul_eq_mul, one_div, inv_rpow hη.le, ← rpow_neg hη.le, ← mul_assoc]
    congr 1; conv_rhs => rw [(show -b = 1 + -(b + 1) by ring), rpow_add hη, rpow_one]

/-! ### Selberg--Wirsing Logarithmic Divisor-Power Theorem -/

private noncomputable def logDivisorSum (r x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n / (n : ℝ)

private noncomputable def logDivisorInt (r x : ℝ) : ℝ := ∫ t in Set.Ioc 1 x, t⁻¹ * logDivisorSum r t

private lemma logDivisorSum_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ logDivisorSum r x :=
    sum_nonneg fun n _ ↦ div_nonneg (divisorPow_nonneg hr n) n.cast_nonneg

private lemma monotone_logDivisorSum {r : ℝ} (hr : 0 ≤ r) : Monotone (logDivisorSum r) := fun _ _
    hxy ↦ sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy)) fun n _ _ ↦
    div_nonneg (divisorPow_nonneg hr n) n.cast_nonneg

private lemma logDivisorSum_rankin_le {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 2 ≤ x) : logDivisorSum r x
    ≤ (exp 1 * 3 ^ r) * log x ^ r := by
  have hlog2 : (1 / 2 : ℝ) ≤ log x := by linarith [Real.log_two_gt_d9, log_le_log zero_lt_two hx]
  have hlog_pos : 0 < log x := (by linarith); set η : ℝ := (log x)⁻¹
  have hη : 0 < η := inv_pos.mpr hlog_pos
  have hre : HasSum (fun n : ℕ ↦ (LSeries.term (divisorPow (r : ℂ) ·) ((1 + η : ℝ) : ℂ) n).re)
    ((riemannZeta ((1 + η : ℝ) : ℂ)).re ^ r) := by
    rw [← re_LSeries_divisorPow_ofReal r (by linarith : 1 < 1 + η)]
    exact Complex.reCLM.hasSum (LSeriesSummable_divisorPow (r : ℂ) (by simp [hη])).LSeriesHasSum
  have hterm_eq (n : ℕ) : (LSeries.term (divisorPow (r : ℂ) ·) ((1 + η : ℝ) : ℂ) n).re = if n = 0
    then 0 else divisorPow r n / (n : ℝ) ^ (1 + η) := by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, ← ofReal_divisorPow, ← ofReal_natCast, ←
      ofReal_cpow n.cast_nonneg, ← ofReal_div, ofReal_re]
  have hfin : ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n / (n : ℝ) ^ (1 + η) ≤ (riemannZeta ((1 + η : ℝ) :
    ℂ)).re ^ r := by
    refine le_trans (le_of_eq (sum_congr rfl fun n hn ↦ ?_)) (sum_le_hasSum (Icc 1 ⌊x⌋₊) (fun n _ ↦
      ?_) hre)
    · rw [hterm_eq, ite_eq_right (by linarith [(mem_Icc.mp hn).1])]
    · rw [hterm_eq]; split_ifs
      · exact le_rfl
      · exact div_nonneg (divisorPow_nonneg hr.le n) (rpow_nonneg n.cast_nonneg _)
  have hstep : (exp 1)⁻¹ * logDivisorSum r x ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n / (n : ℝ) ^ (1 + η)
    := by
    rw [logDivisorSum, mul_sum]; refine sum_le_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hn).2
    have hpow : (n : ℝ) ^ η ≤ exp 1 := by
      rw [rpow_def_of_pos hn_pos, exp_le_exp]
      exact (mul_le_mul_of_nonneg_right (log_le_log hn_pos hnx) hη.le).trans_eq (mul_inv_cancel₀
        hlog_pos.ne')
    rw [inv_mul_eq_div, div_div, Real.rpow_one_add' hn_pos.le (by positivity)]
    gcongr; exact divisorPow_nonneg hr.le n
  obtain ⟨hz0, hz_up⟩ := riemannZeta_re_one_add_bounds hη
  have hzeta : (riemannZeta ((1 + η : ℝ) : ℂ)).re ^ r ≤ 3 ^ r * log x ^ r := by
    rw [← mul_rpow (by norm_num) hlog_pos.le]
    exact rpow_le_rpow hz0 (hz_up.trans (by simp only [η, inv_inv]; linarith)) hr.le
  exact ((le_of_eq (by rw [← mul_assoc, mul_inv_cancel₀ (exp_pos 1).ne', one_mul])).trans
    (mul_le_mul_of_nonneg_left ((hstep.trans hfin).trans hzeta) (exp_pos 1).le)).trans_eq (by ring)

private lemma abs_logDivisorSum_mul_log_sub_le {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 1 ≤ x) :
    |logDivisorSum r x * log x - (1 + r) * logDivisorInt r x| ≤ 7 * r * logDivisorSum r x := by
  let c : ℕ → ℝ := fun n ↦ divisorPow r n / (n : ℝ); have hc0 : c 0 = 0 := (by simp [c])
  have hselberg : ∑ n ∈ Icc 1 ⌊x⌋₊, log (n : ℝ) * c n = r * ∑ d ∈ Icc 1 ⌊x⌋₊, c d * ∑ m ∈ Icc 1 ⌊x /
    d⌋₊, Λ m / (m : ℝ) := by
    rw [← ArithmeticFunction.sum_Icc_mul_div_eq_sum_sum (divisorPow r) Λ x, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    dsimp only [c]; rw [← mul_div_assoc, mul_comm (log _), divisorPow_real_mul_log]; ring
  have hmert : |(∑ n ∈ Icc 1 ⌊x⌋₊, log (n : ℝ) * c n) - r * ∑ d ∈ Icc 1 ⌊x⌋₊, c d * log (x / (d :
    ℝ))| ≤ 7 * r * logDivisorSum r x := by
    rw [hselberg, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos hr]
    have hsum : |∑ d ∈ Icc 1 ⌊x⌋₊, (c d * ∑ m ∈ Icc 1 ⌊x / d⌋₊, Λ m / (m : ℝ) - c d * log (x / (d :
      ℝ)))| ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, c d * 7 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ ?_)
    · exact (mul_le_mul_of_nonneg_left hsum hr.le).trans_eq
        (by rw [← sum_mul, logDivisorSum]; ring)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    have hdx : (d : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hd).2
    have hc_nn : 0 ≤ c d := div_nonneg (divisorPow_nonneg hr.le d) d.cast_nonneg
    rw [← mul_sub, abs_mul, abs_of_nonneg hc_nn]
    exact mul_le_mul_of_nonneg_left (abs_sum_Icc_vonMangoldt_div_sub_log_le ((one_le_div hd_pos).mpr
      hdx)) hc_nn
  have hlog_split : ∑ d ∈ Icc 1 ⌊x⌋₊, c d * log (x / (d : ℝ)) = log x * logDivisorSum r x - ∑ d ∈
    Icc 1 ⌊x⌋₊, log (d : ℝ) * c d := by
    rw [sum_congr rfl fun d hd ↦ show c d * log (x / (d : ℝ)) =
        c d * log x - log (d : ℝ) * c d by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      rw [log_div (by linarith) hd_pos.ne']; ring]
    rw [sum_sub_distrib, ← sum_mul, logDivisorSum, mul_comm (log x)]
  have habel : ∑ k ∈ Icc 1 ⌊x⌋₊, log (k : ℝ) * c k = log x * logDivisorSum r x - logDivisorInt r x
    := by
    have hint : IntegrableOn (deriv log) (Set.Icc 1 x) := IntegrableOn.congr_fun ((ContinuousOn.inv₀
      continuousOn_id fun u hu h0 ↦ by
        simp only [id_eq] at h0; linarith [hu.1]).integrableOn_Icc)
      (fun u _ ↦ (deriv_log u).symm) measurableSet_Icc
    have hab := sum_mul_eq_sub_integral_mul₀ c hc0 x (fun t ht ↦ differentiableAt_log
      (by linarith [ht.1])) hint
    have hint_eq : ∫ t in Set.Ioc 1 x, deriv log t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k = logDivisorInt r x :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [deriv_log, sum_Icc_zero_eq_sum_Icc_one hc0]; rfl
    rwa [sum_Icc_zero_eq_sum_Icc_one (c := fun k ↦ log (k : ℝ) * c k) (by simp [hc0]) ⌊x⌋₊,
      sum_Icc_zero_eq_sum_Icc_one hc0, hint_eq] at hab
  rwa [show (∑ n ∈ Icc 1 ⌊x⌋₊, log (n : ℝ) * c n) -
      r * ∑ d ∈ Icc 1 ⌊x⌋₊, c d * log (x / (d : ℝ)) =
      logDivisorSum r x * log x - (1 + r) * logDivisorInt r x by rw [hlog_split, habel]; ring]
    at hmert

private lemma integrableOn_inv_mul_logDivisorSum (r b : ℝ) : IntegrableOn (fun u ↦ u⁻¹ *
    logDivisorSum r u) (Set.Ioc 1 b) := by
  rcases lt_or_ge b 1 with hb | hb
  · simp [Set.Ioc_eq_empty_of_le hb.le]
  · exact (integrableOn_mul_sum_Icc (𝕜 := ℝ) (m := 1) (fun n ↦ divisorPow r n / (n : ℝ))
      zero_le_one ((ContinuousOn.inv₀ continuousOn_id fun u hu h0 ↦ by
        simp only [id_eq] at h0
        linarith [hu.1]).integrableOn_Icc)).mono_set Set.Ioc_subset_Icc_self

private lemma continuousOn_logDivisorInt (r : ℝ) {b : ℝ} (hb : 1 ≤ b) : ContinuousOn (logDivisorInt
    r) (Set.Icc 1 b) := by
  have hint : IntervalIntegrable (fun u ↦ u⁻¹ * logDivisorSum r u) volume 1 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (integrableOn_inv_mul_logDivisorSum r b)
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint (Set.left_mem_uIcc (a := 1))
  rw [Set.uIcc_of_le hb] at hprim
  exact hprim.congr fun t ht ↦ (intervalIntegral.integral_of_le ht.1).symm

private lemma hasDerivWithinAt_logDivisorInt (r : ℝ) {t : ℝ} (ht : 1 ≤ t) : HasDerivWithinAt
    (logDivisorInt r) (t⁻¹ * logDivisorSum r t) (Set.Ici t) t := by
  have ht0 : 0 < t := by linarith
  have hdiff_eq : ∀ u, t ≤ u → u < (⌊t⌋₊ : ℝ) + 1 → logDivisorInt r u - logDivisorInt r t =
    logDivisorSum r t * (log u - log t) := by
    intro u htu hu; have hu0 : 0 < u := by linarith
    dsimp only [logDivisorInt]
    rw [(Set.Ioc_union_Ioc_eq_Ioc ht htu).symm, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le
      le_rfl) measurableSet_Ioc (integrableOn_inv_mul_logDivisorSum r t)
      ((integrableOn_inv_mul_logDivisorSum r u).mono_set (Set.Ioc_subset_Ioc_left ht)),
      add_sub_cancel_left]
    have hcongr : Set.EqOn (fun v ↦ v⁻¹ * logDivisorSum r v) (fun v ↦ logDivisorSum r t * v⁻¹)
      (Set.Ioc t u) := fun v hv ↦ by
      simp [logDivisorSum, Nat.floor_eq_on_Ico _ _ ⟨(Nat.floor_le ht0.le).trans hv.1.le,
        hv.2.trans_lt hu⟩, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le htu,
      intervalIntegral.integral_const_mul, integral_inv_of_pos ht0 hu0, log_div hu0.ne' ht0.ne']
  have hlog : HasDerivWithinAt (fun u ↦ logDivisorInt r t + logDivisorSum r t * (log u - log t))
    (logDivisorSum r t * t⁻¹) (Set.Ici t) t := by
    simpa using (((hasDerivAt_log ht0.ne').hasDerivWithinAt (s := Set.Ici t)).sub_const (log t)
      |>.const_mul (logDivisorSum r t)).const_add (logDivisorInt r t)
  rw [mul_comm]; refine hlog.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (Nat.lt_floor_add_one t)), self_mem_nhdsWithin]
    with u hu1 hu2; linarith [hdiff_eq u hu2 hu1]

private lemma exists_abs_logDivisorSum_sub_const_mul_rpow_le {r : ℝ} (hr : 0 < r) : ∃ A_r : ℝ, ∃ K₀
    > 0, ∀ x : ℝ, 2 ≤ x → |logDivisorSum r x - A_r * log x ^ r| ≤ K₀ * log x ^ (r - 1) := by
  let M : ℝ := 7 * r * (exp 1 * 3 ^ r); have hM_pos : 0 < M := (by positivity)
  have hstep (t : ℝ) (ht : 2 ≤ t) : |logDivisorSum r t * log t - (1 + r) * logDivisorInt r t| ≤ M *
    log t ^ r := (abs_logDivisorSum_mul_log_sub_le hr (by linarith)).trans
    ((mul_le_mul_of_nonneg_left (logDivisorSum_rankin_le hr ht) (by positivity)).trans_eq
    (by dsimp only [M]; ring)); let Q : ℝ → ℝ := fun t ↦ logDivisorInt r t * log t ^ (-(r + 1))
  let Q' : ℝ → ℝ := fun t ↦ (logDivisorSum r t * log t - (1 + r) * logDivisorInt r t) * (t⁻¹ * log t
    ^ (-(r + 2)))
  have hQ_cont (b : ℝ) (hb : 2 ≤ b) : ContinuousOn Q (Set.Icc 2 b) := ((continuousOn_logDivisorInt r
    (by linarith : 1 ≤ b)).mono (Set.Icc_subset_Icc_left one_le_two)).mul (ContinuousOn.rpow_const
    (ContinuousOn.log continuousOn_id fun t ht ↦ by linarith [ht.1]) fun t ht ↦ Or.inl (log_pos
    (by linarith [ht.1])).ne')
  have hQ_deriv (t : ℝ) (ht : 2 ≤ t) : HasDerivWithinAt Q (Q' t) (Set.Ici t) t := by
    have ht0 : 0 < t := (by linarith); have hlog_pos : 0 < log t := log_pos (by linarith)
    refine ((hasDerivWithinAt_logDivisorInt r (by linarith : 1 ≤ t)).mul (((hasDerivAt_log
      ht0.ne').rpow_const (p := -(r + 1)) (Or.inl hlog_pos.ne')).hasDerivWithinAt (s := Set.Ici
      t))).congr_deriv ?_; have hrpow : log t ^ (-(r + 1)) = log t * log t ^ (-(r + 2)) :=
      (by rw [(show -(r + 1) = 1 + -(r + 2) by ring), rpow_add hlog_pos, rpow_one])
    simp only [Q', hrpow, (show -(r + 1) - 1 = -(r + 2) by ring)]; ring
  have hQ_fence (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) : |Q y - Q x| ≤ M * ((log x)⁻¹ - (log y)⁻¹)
    := by
    let B : ℝ → ℝ := fun t ↦ M * ((log x)⁻¹ - (log t)⁻¹)
    let B' : ℝ → ℝ := fun t ↦ M * (t⁻¹ * log t ^ (-2 : ℝ))
    have hB_deriv (t : ℝ) (ht : 2 ≤ t) : HasDerivAt B (B' t) t := by
      have ht0 : 0 < t := (by linarith); have hlog_pos : 0 < log t := log_pos (by linarith)
      refine ((((hasDerivAt_log ht0.ne').inv hlog_pos.ne').const_sub (log x)⁻¹).const_mul
        M).congr_deriv ?_; simp only [B', rpow_neg hlog_pos.le, rpow_two, div_eq_mul_inv]; ring
    have hbound : ∀ t ∈ Set.Ico x y, ‖Q' t‖ ≤ B' t := fun t ht ↦ by
      have ht0 : 0 < t := by linarith [hx.trans ht.1]
      have hlog_pos : 0 < log t := log_pos (by linarith [hx.trans ht.1])
      rw [norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr ht0) (rpow_pos_of_pos hlog_pos _))]
      exact (mul_le_mul_of_nonneg_right (hstep t (hx.trans ht.1)) (by positivity)).trans_eq (by
        rw [show M * log t ^ r * (t⁻¹ * log t ^ (-(r + 2))) =
          M * (t⁻¹ * (log t ^ r * log t ^ (-(r + 2)))) by ring, ← rpow_add hlog_pos]
        simp only [B']; congr 3; ring)
    simpa only [Pi.sub_apply, B, norm_eq_abs] using
      image_norm_le_of_norm_deriv_right_le_deriv_boundary' (((hQ_cont y (hx.trans hxy)).mono
      (Set.Icc_subset_Icc_left hx)).sub continuousOn_const) (fun t ht ↦ (hQ_deriv t (hx.trans
      ht.1)).sub_const (Q x)) (by rw [Pi.sub_apply, sub_self, norm_zero]; simp [B]) (fun t ht ↦
      (hB_deriv t (hx.trans ht.1)).continuousAt.continuousWithinAt) (fun t ht ↦ (hB_deriv t
      (hx.trans ht.1)).hasDerivWithinAt) hbound (Set.right_mem_Icc.mpr hxy)
  have hcauchy : Cauchy (map Q atTop) := by
    rw [Metric.cauchy_iff]; refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    let X : ℝ := max 2 (exp (2 * M / ε + 1))
    refine ⟨Q '' Set.Ici X, image_mem_map (Ici_mem_atTop X), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; have hX2 : 2 ≤ X := le_max_left _ _
    have hlogX : 2 * M / ε < log X := by
      have := log_le_log (exp_pos _) (le_max_right 2 (exp (2 * M / ε + 1)))
      rw [log_exp] at this; linarith
    have hlogX_pos : 0 < log X := lt_trans (by positivity) hlogX
    have hMX : M * (log X)⁻¹ < ε / 2 :=
      (by rw [← div_eq_mul_inv, div_lt_iff₀ hlogX_pos]; linarith [(div_lt_iff₀ hε).mp hlogX])
    have hbd (w : ℝ) (hw : X ≤ w) : |Q w - Q X| < ε / 2 := by
      have hlogw : 0 < log w := log_pos (by linarith)
      linarith [hQ_fence X w hX2 hw, mul_nonneg hM_pos.le (inv_nonneg.mpr hlogw.le)]
    rw [dist_eq, (show Q u - Q v = (Q u - Q X) - (Q v - Q X) by ring)]
    exact (abs_sub _ _).trans_lt (by linarith [hbd u hu, hbd v hv])
  obtain ⟨c_r, hc_r⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  refine ⟨(1 + r) * c_r, (2 + r) * M, by positivity, fun x hx ↦ ?_⟩
  have hlog_pos : 0 < log x := log_pos (by linarith)
  have hQ_lim : |c_r - Q x| ≤ M * (log x)⁻¹ := by
    have ht2 : Tendsto (fun y ↦ M * ((log x)⁻¹ - (log y)⁻¹)) atTop (𝓝 (M * ((log x)⁻¹ - 0))) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_log_atTop)).const_mul M
    rw [sub_zero] at ht2
    exact le_of_tendsto_of_tendsto (hc_r.sub tendsto_const_nhds).abs ht2 ((eventually_ge_atTop
      x).mono fun y hy ↦ hQ_fence x y hx hy)
  have hJ_approx : |logDivisorInt r x - c_r * log x ^ (r + 1)| ≤ M * log x ^ r := by
    have hJQ : logDivisorInt r x = Q x * log x ^ (r + 1) :=
      (by simp only [Q, mul_assoc, ← rpow_add hlog_pos, neg_add_cancel, rpow_zero, mul_one])
    rw [hJQ, ← sub_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hlog_pos _), abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right hQ_lim (rpow_pos_of_pos hlog_pos _).le).trans_eq
      (by rw [mul_assoc, ← rpow_neg_one, ← rpow_add hlog_pos,
        (show (-1 : ℝ) + (r + 1) = r by ring)])
  refine le_of_mul_le_mul_right ?_ hlog_pos
  have hl : |(logDivisorSum r x - (1 + r) * c_r * log x ^ r) * log x| = |logDivisorSum r x - (1 + r)
    * c_r * log x ^ r| * log x := (by rw [abs_mul, abs_of_pos hlog_pos])
  rw [← hl, sub_mul, mul_assoc ((1 + r) * c_r), ← rpow_add_one hlog_pos.ne',
    show logDivisorSum r x * log x - (1 + r) * c_r * log x ^ (r + 1) = (logDivisorSum r x * log x -
      (1 + r) * logDivisorInt r x) + (1 + r) * (logDivisorInt r x - c_r * log x ^ (r + 1)) by ring]
  refine ((abs_add_le _ _).trans ?_).trans_eq (by
    rw [mul_assoc ((2 + r) * M), ← rpow_add_one hlog_pos.ne', (show r - 1 + 1 = r by ring)])
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + r)]; nlinarith [hstep x hx, hJ_approx]

private lemma mellin_riemannZeta_re_sub_le {r A_r K₀ : ℝ} (hr : 0 < r) (hK₀ : 0 < K₀) (hS_approx : ∀
    x : ℝ, 2 ≤ x → |logDivisorSum r x - A_r * log x ^ r| ≤ K₀ * log x ^ (r - 1)) {η : ℝ} (hη : 0 <
    η) : |(η * (riemannZeta ((1 + η : ℝ) : ℂ)).re) ^ r - A_r * Gamma (r + 1)| ≤ (1 + |A_r|) * η ^ r
    + K₀ * Gamma r * η := by
  have hbigO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, divisorPow r k / (k : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (η / 2) := by
    refine Asymptotics.IsBigO.trans (.of_bound (exp 1 * 3 ^ r) ?_)
      (((isLittleO_log_rpow_rpow_atTop r (half_pos hη)).isBigO).comp_tendsto
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Function.comp_apply,
      show ∑ k ∈ Icc 1 n, divisorPow r k / (k : ℝ) = logDivisorSum r n by simp [logDivisorSum],
      Real.norm_of_nonneg (logDivisorSum_nonneg hr.le n),
      Real.norm_of_nonneg (rpow_nonneg (log_pos (by linarith : (1 : ℝ) < n)).le r)]
    exact logDivisorSum_rankin_le hr hn2
  have hL_int := LSeries_eq_mul_integral_of_nonneg (fun k : ℕ ↦ divisorPow r k / (k : ℝ)) (r := η /
    2) (by positivity) (s := (η : ℂ)) (by simp; linarith) hbigO (fun k ↦ div_nonneg
    (divisorPow_nonneg hr.le k) k.cast_nonneg)
  have hL_eq : LSeries (fun k : ℕ ↦ ((divisorPow r k / (k : ℝ) : ℝ) : ℂ)) (η : ℂ) = LSeries
    (divisorPow (r : ℂ) ·) ((1 + η : ℝ) : ℂ) := by
    rw [LSeries, LSeries]; congr 1 with k
    rcases eq_or_ne k 0 with rfl | hk; · simp
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [LSeries.term_of_ne_zero hk, LSeries.term_of_ne_zero hk, ofReal_div, ofReal_divisorPow,
      ofReal_natCast, div_div, ← ofReal_natCast, ← ofReal_cpow hk_pos.le, ← ofReal_cpow hk_pos.le, ←
      ofReal_mul, ← Real.rpow_one_add' hk_pos.le (by positivity)]
  rw [hL_eq] at hL_int
  have hre_int : (riemannZeta ((1 + η : ℝ) : ℂ)).re ^ r = mellinWeightIntegral η (logDivisorSum r)
    := by
    have hre := congrArg Complex.re hL_int
    rw [re_LSeries_divisorPow_ofReal r (by linarith : 1 < 1 + η)] at hre
    have hint_eq : Set.EqOn (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, ((divisorPow r k / (k : ℝ) : ℝ) : ℂ)) *
      (t : ℂ) ^ (-((η : ℂ) + 1))) (fun t : ℝ ↦ ((t ^ (-1 - η) * logDivisorSum r t : ℝ) : ℂ))
      (Set.Ioi 1) := fun t ht ↦ by
      dsimp only
      rw [(show -((η : ℂ) + 1) = ((-1 - η : ℝ) : ℂ) by push_cast; ring), ← ofReal_cpow
        (zero_lt_one.trans ht).le, ← ofReal_sum, ← ofReal_mul]
      exact congrArg Complex.ofReal (mul_comm _ _)
    rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_complex_ofReal, ← ofReal_mul,
      ofReal_re] at hre; simpa [mellinWeightIntegral_def] using hre
  have hint_r := mellinWeightIntegral_log_rpow hη (by linarith : -1 < r)
  have hint_rm1 := mellinWeightIntegral_log_rpow hη (by linarith : -1 < r - 1)
  let f_err : ℝ → ℝ := fun t ↦ logDivisorSum r t - A_r * log t ^ r
  let g_maj : ℝ → ℝ := fun t ↦ (1 + |A_r|) + K₀ * log t ^ (r - 1)
  have hpt : ∀ t ∈ Set.Ioi (1 : ℝ), |f_err t| ≤ g_maj t := fun t ht ↦ by
    rcases lt_or_ge t 2 with ht2 | ht2
    · have hlog_pos : 0 < log t := log_pos ht
      have hr1 : log t ^ r ≤ 1 := (rpow_le_rpow hlog_pos.le
        (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans ht)]) hr.le).trans_eq (one_rpow r)
      have hS1 : logDivisorSum r t = 1 := by
        simp [logDivisorSum, Nat.floor_eq_on_Ico 1 t
          ⟨by norm_num; exact (Set.mem_Ioi.mp ht).le, by norm_num; exact ht2⟩]
      have hnn : 0 ≤ K₀ * log t ^ (r - 1) := by positivity
      rw [show f_err t = 1 - A_r * log t ^ r by simp [f_err, hS1]]
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_pos (rpow_pos_of_pos hlog_pos _)]; dsimp only [g_maj]
      nlinarith [abs_nonneg A_r]
    · exact (hS_approx t ht2).trans (le_add_of_nonneg_left (by positivity))
  have hc_int := (integrableOn_rpow_neg_one_sub hη).mul_const (1 + |A_r|)
  have hk_int := IntegrableOn.congr_fun (hint_rm1.1.const_mul K₀) (fun _ _ ↦ mul_left_comm _ _ _)
    measurableSet_Ioi
  have hint_maj : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - η) * g_maj t) (Set.Ioi 1) :=
    IntegrableOn.congr_fun (hc_int.add hk_int) (fun _ _ ↦ by simp only [Pi.add_apply]; ring)
    measurableSet_Ioi
  have hint_Ar : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - η) * (A_r * log t ^ r)) (Set.Ioi 1) :=
    IntegrableOn.congr_fun (hint_r.1.const_mul A_r) (fun _ _ ↦ mul_left_comm _ _ _)
    measurableSet_Ioi
  have hint_err : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - η) * f_err t) (Set.Ioi 1) := by
    have hm1 : Measurable (fun t : ℝ ↦ t ^ (-1 - η)) := by fun_prop
    have hm2 : Measurable (fun t : ℝ ↦ A_r * log t ^ r) := by fun_prop
    refine hint_maj.mono' ((hm1.mul ((monotone_logDivisorSum hr.le).measurable.sub
      hm2)).aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦
      ?_)); have ht0 : 0 ≤ t ^ (-1 - η) := rpow_nonneg (zero_le_one.trans (Set.mem_Ioi.mp ht).le) _
    rw [norm_eq_abs, abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left (hpt t ht) ht0
  have hdiff_bound := norm_mellinWeightIntegral_le hη.le hint_maj (f := f_err)
    fun t ht ↦ by simpa [norm_eq_abs] using hpt t ht
  have hadd_S : mellinWeightIntegral η (logDivisorSum r) = mellinWeightIntegral η f_err + A_r * (η ^
    (-r) * Gamma (r + 1)) := by
    have hfn : logDivisorSum r = f_err + fun t ↦ A_r * log t ^ r := by ext t; simp [f_err]
    rw [hfn, mellinWeightIntegral_add hint_err hint_Ar]
    simpa [Pi.smul_def, hint_r.2] using mellinWeightIntegral_smul η A_r (fun t ↦ log t ^ r)
  have hmaj_eq : mellinWeightIntegral η g_maj = (1 + |A_r|) + K₀ * (η ^ (-(r - 1)) * Gamma r) := by
    have h2 : mellinWeightIntegral η (fun t ↦ K₀ * log t ^ (r - 1)) = K₀ * (η ^ (-(r - 1)) * Gamma
      (r - 1 + 1)) := by
      simpa [Pi.smul_def, hint_rm1.2] using mellinWeightIntegral_smul η K₀ (fun t ↦ log t ^ (r - 1))
    rw [sub_add_cancel] at h2
    simpa [g_maj, Pi.add_def, mellinWeightIntegral_const hη, h2] using mellinWeightIntegral_add
      hc_int hk_int
  rw [show mellinWeightIntegral η f_err =
      (riemannZeta ((1 + η : ℝ) : ℂ)).re ^ r - A_r * (η ^ (-r) * Gamma (r + 1)) by
    linarith [hre_int, hadd_S], hmaj_eq, norm_eq_abs] at hdiff_bound
  have hmul := mul_le_mul_of_nonneg_right hdiff_bound (rpow_pos_of_pos hη r).le
  have h1 : |((riemannZeta ((1 + η : ℝ) : ℂ)).re ^ r - A_r * (η ^ (-r) * Gamma (r + 1))) * η ^ r| =
      |(riemannZeta ((1 + η : ℝ) : ℂ)).re ^ r - A_r * (η ^ (-r) * Gamma (r + 1))| * η ^ r := by
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos hη r)]
  rw [← h1, sub_mul, ← mul_rpow (riemannZeta_re_one_add_bounds hη).1 hη.le, mul_comm (riemannZeta
    _).re η, mul_assoc A_r, mul_right_comm (η ^ (-r)), ← rpow_add hη, neg_add_cancel, rpow_zero,
    one_mul, add_mul, mul_assoc K₀, mul_right_comm (η ^ (-(r - 1))), ← rpow_add hη,
    (show -(r - 1) + r = 1 by ring), rpow_one] at hmul; exact hmul.trans_eq (by ring)

private lemma divisorPow_leading_const_eq_inv_Gamma {r A_r K₀ : ℝ} (hr : 0 < r) (hK₀ : 0 < K₀)
    (hS_approx : ∀ x : ℝ, 2 ≤ x → |logDivisorSum r x - A_r * log x ^ r| ≤ K₀ * log x ^ (r - 1)) :
    A_r = (Gamma (r + 1))⁻¹ := by
  have hzeta_lim : Tendsto (fun η : ℝ ↦ η * (riemannZeta ((1 + η : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 1) := by
    have hshift : Tendsto (fun η : ℝ ↦ 1 + η) (𝓝[>] (0 : ℝ)) (𝓝[>] 1) := by
      have hadd0 : Tendsto (fun η : ℝ ↦ (1 : ℝ) + η) (𝓝 (0 : ℝ)) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_id; rw [add_zero] at hadd0
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hadd0.mono_left
        nhdsWithin_le_nhds) (Filter.Eventually.mono self_mem_nhdsWithin fun η (hη : 0 < η) ↦ by
          simp [hη])
    have hmul := (tendsto_id.mono_left nhdsWithin_le_nhds).mul ((continuous_re.tendsto _).comp
      (ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right.comp hshift))
    rw [zero_mul] at hmul; have hadd := hmul.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun η (hη : 0 < η) ↦ ?_)
    simp only [Function.comp_apply, id_eq]
    rw [show (1 : ℂ) / (((1 + η : ℝ) : ℂ) - 1) = ((η⁻¹ : ℝ) : ℂ) by
      push_cast; rw [(show (1 : ℂ) + (η : ℂ) - 1 = (η : ℂ) by ring), one_div]]
    rw [sub_re, ofReal_re, mul_sub, mul_inv_cancel₀ hη.ne', sub_add_cancel]
  have hlhs_lim : Tendsto (fun η : ℝ ↦ |(η * (riemannZeta ((1 + η : ℝ) : ℂ)).re) ^ r - A_r * Gamma
      (r + 1)|) (𝓝[>] 0) (𝓝 |1 - A_r * Gamma (r + 1)|) := by
    simpa using (((continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto.comp hzeta_lim).sub
      tendsto_const_nhds).abs
  have hrhs_lim : Tendsto (fun η : ℝ ↦ (1 + |A_r|) * η ^ r + K₀ * Gamma r * η) (𝓝[>] 0) (𝓝 0) := by
    have hr0 : Tendsto (fun η : ℝ ↦ η ^ r) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow hr.ne'] using (continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using (hr0.const_mul (1 + |A_r|)).add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul
      (K₀ * Gamma r))
  exact eq_inv_of_mul_eq_one_left (by linarith [abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
    hlhs_lim hrhs_lim (Filter.Eventually.mono self_mem_nhdsWithin
      fun _ hη ↦ mellin_riemannZeta_re_sub_le hr hK₀ hS_approx hη))])

/-- **Selberg--Wirsing logarithmic divisor-power theorem**: for every real $r > 0$, there exists
$C > 0$ such that for all real $x \ge 2$,
$\big|\sum_{n = 1}^{\lfloor x \rfloor} \tau_r(n) / n - (\log x)^r / \Gamma(r + 1)\big|
\le C (\log x)^{r - 1}$. -/
theorem ArithmeticFunction.exists_abs_sum_Icc_divisorPow_div_sub_le {r : ℝ} (hr : 0 < r) : ∃ C > 0,
    ∀ x : ℝ, 2 ≤ x → |(∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n / (n : ℝ)) - Real.log x ^ r / Gamma (r + 1)|
    ≤ C * Real.log x ^ (r - 1) := by
  obtain ⟨A_r, K₀, hK₀, hS⟩ := exists_abs_logDivisorSum_sub_const_mul_rpow_le hr
  have hA := divisorPow_leading_const_eq_inv_Gamma hr hK₀ hS
  exact ⟨K₀, hK₀, fun x hx ↦ by simpa [logDivisorSum, hA, div_eq_inv_mul] using hS x hx⟩

/-- Complex-cast form of `exists_abs_sum_Icc_divisorPow_div_sub_le`. -/
theorem ArithmeticFunction.exists_norm_sum_Icc_divisorPow_ofReal_div_sub_le {r : ℝ} (hr : 0 < r) : ∃
    C > 0, ∀ x : ℝ, 2 ≤ x → ‖(∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow (r : ℂ) n / (n : ℂ)) - ((Gamma (r + 1))⁻¹
    : ℂ) * (Real.log x : ℂ) ^ (r : ℂ)‖ ≤ C * Real.log x ^ (r - 1) := by
  obtain ⟨C, hC, h⟩ := exists_abs_sum_Icc_divisorPow_div_sub_le hr
  refine ⟨C, hC, fun x hx ↦ (le_of_eq ?_).trans (h x hx)⟩; rw [← norm_eq_abs, ← norm_real]; congr 1
  rw [ofReal_sub, ofReal_sum, div_eq_inv_mul, ofReal_mul, ofReal_inv, ofReal_cpow (log_pos
    (by linarith)).le]
  congr 1; exact sum_congr rfl fun n _ ↦ by rw [ofReal_div, ofReal_divisorPow, ofReal_natCast]

/-! ### Unconditional Divisor-Power Summatory Asymptotic -/

private lemma exists_le_of_tendsto_inv_mul {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_mono : Monotone f)
    {β L : ℝ} (hlim : Tendsto (fun x : ℝ ↦ (x * log x ^ β)⁻¹ * f x) atTop (𝓝 L)) : ∃ B > 0, ∀ t : ℝ,
    2 ≤ t → f t ≤ B * t * log t ^ β := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) 1 zero_lt_one)
  let Y : ℝ := max 2 Y₀; let B₁ : ℝ := |L| + 1; let L_min : ℝ := min (log 2 ^ β) (log Y ^ β)
  have hL_pos : 0 < L_min := lt_min (rpow_pos_of_pos (log_pos one_lt_two) _) (rpow_pos_of_pos
    (log_pos (by linarith [le_max_left 2 Y₀])) _); let B₂ : ℝ := (f Y + 1) / (2 * L_min)
  have hB₂_pos : 0 < B₂ := div_pos (by linarith [hf_nn Y]) (by positivity)
  refine ⟨B₁ + B₂, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (by linarith); have hlogt : 0 < log t := log_pos (by linarith)
  rcases le_or_gt Y t with hYt | htY
  · have hy := hY₀ t ((le_max_right _ _).trans hYt); rw [dist_eq, abs_lt] at hy
    have hm := mul_le_mul_of_nonneg_left
      (by linarith [hy.2, le_abs_self L] : (t * log t ^ β)⁻¹ * f t ≤ B₁)
      (by positivity : 0 ≤ t * log t ^ β)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hm
    have : 0 ≤ B₂ * t * log t ^ β := (by positivity); linarith
  · have hrp_lo : L_min ≤ log t ^ β := by
      rcases le_or_gt β 0 with hβ | hβ
      · exact (min_le_right _ _).trans
          (rpow_le_rpow_of_nonpos hlogt (log_le_log ht_pos htY.le) hβ)
      · exact (min_le_left _ _).trans
          (rpow_le_rpow (log_pos one_lt_two).le (log_le_log zero_lt_two ht) hβ.le)
    have hY_eq : B₂ * (2 * L_min) = f Y + 1 := by simp only [B₂]; field_simp [hL_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul ht hrp_lo hL_pos.le ht_pos.le) hB₂_pos.le
    linarith [hf_mono htY.le, (by positivity : 0 ≤ B₁ * t * log t ^ β)]

private lemma tendsto_logDivisorSum_mul_rpow_neg {r : ℝ} (hr : 0 < r) : Tendsto (fun y : ℝ ↦ log y ^
    (-r) * logDivisorSum r y) atTop (𝓝 (Gamma (r + 1))⁻¹) := by
  obtain ⟨C_sw, _, hsw⟩ := exists_abs_sum_Icc_divisorPow_div_sub_le hr
  rw [← tendsto_sub_nhds_zero_iff]; refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul C_sw)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy2
  have hlog_pos : 0 < log y := log_pos (by linarith)
  have hm := mul_le_mul_of_nonneg_left (hsw y hy2) (rpow_pos_of_pos hlog_pos (-r)).le
  rw [norm_eq_abs, show log y ^ (-r) * logDivisorSum r y - (Gamma (r + 1))⁻¹ =
      log y ^ (-r) * (logDivisorSum r y - log y ^ r / Gamma (r + 1)) by
    rw [mul_sub, div_eq_mul_inv, ← mul_assoc, ← rpow_add hlog_pos, neg_add_cancel,
      rpow_zero, one_mul], abs_mul, abs_of_pos (rpow_pos_of_pos hlog_pos (-r))]
  exact hm.trans_eq (by rw [mul_left_comm, ← rpow_add hlog_pos,
    (show -r + (r - 1) = -1 by ring), rpow_neg_one])

private lemma tendsto_log_mul_sum_Icc_divisorPow {r : ℝ} (hr : 0 < r) : Tendsto (fun x : ℝ ↦ (x *
    log x ^ r)⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n * log (n : ℝ)) atTop (𝓝 (Gamma r)⁻¹) := by
  have hS_lim := tendsto_logDivisorSum_mul_rpow_neg hr
  have hmain_lim : Tendsto (fun x : ℝ ↦ (x * log x ^ r)⁻¹ * (r * x * logDivisorSum r x)) atTop (𝓝
    (Gamma r)⁻¹) := by
    have h1 := hS_lim.const_mul r
    rw [Gamma_add_one hr.ne', mul_inv, mul_inv_cancel_left₀ hr.ne'] at h1
    refine h1.congr' ((eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; symm; have hx0 : x ≠ 0 := by linarith
    rw [mul_inv, ← rpow_neg (log_pos (by linarith)).le]; field_simp [hx0]
  suffices hdiff_zero : Tendsto (fun x : ℝ ↦ (x * log x ^ r)⁻¹ *
      ((∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n * log (n : ℝ)) -
        r * x * logDivisorSum r x)) atTop (𝓝 0) by
    simpa using (hmain_lim.add hdiff_zero).congr fun x ↦ by ring
  rw [Metric.tendsto_nhds]; intro δ hδ; let C₁ : ℝ := exp 1 * 3 ^ r
  let η : ℝ := δ / (2 * r * C₁); have hη : 0 < η := (by positivity)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (Metric.tendsto_nhds.mp tendsto_inv_mul_psi_atTop)
      η hη] with y hy0 hy; rw [dist_eq] at hy; have h1 := mul_le_mul_of_nonneg_right hy.le hy0.le
    have h2 : |(y⁻¹ * Chebyshev.psi y - 1) * y| = |y⁻¹ * Chebyshev.psi y - 1| * y :=
      (by rw [abs_mul, abs_of_pos hy0])
    rwa [← h2, sub_mul, mul_right_comm y⁻¹, inv_mul_cancel₀ hy0.ne', one_mul, one_mul] at h1 :
      ∀ᶠ y : ℝ in atTop, |Chebyshev.psi y - y| ≤ η * y)
  let Y : ℝ := max 2 Y₀; have hY2 : 2 ≤ Y := le_max_left _ _; have hY_pos : 0 < Y := (by linarith)
  have htail_lim : Tendsto (fun x : ℝ ↦ log x ^ (-r) * (logDivisorSum r x - logDivisorSum r (x /
    Y))) atTop (𝓝 0) := by
    have hS_divY := hS_lim.comp (Filter.Tendsto.atTop_div_const hY_pos tendsto_id)
    have h0 : Tendsto (fun x : ℝ ↦ 1 - log Y / log x) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop tendsto_log_atTop); rw [sub_zero] at h0
    have hratio : Tendsto (fun x : ℝ ↦ (1 - log Y / log x) ^ r) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (continuousAt_rpow_const 1 r (Or.inl
        one_ne_zero)).tendsto.comp h0
    have hsub := hS_lim.sub (by simpa using hratio.mul hS_divY); rw [sub_self] at hsub
    refine hsub.congr' ((eventually_ge_atTop (2 * Y)).mono fun x hx ↦ ?_)
    have hx_pos : 0 < x := by linarith
    have hxY2 : 2 ≤ x / Y := (le_div_iff₀ hY_pos).mpr (by linarith)
    have hlogx : 0 < log x := log_pos (by linarith)
    have hlogxY : 0 < log (x / Y) := log_pos (by linarith); dsimp only [Function.comp_apply]
    rw [show 1 - log Y / log x = log (x / Y) / log x by
        rw [log_div hx_pos.ne' hY_pos.ne', sub_div, div_self hlogx.ne'],
      div_rpow hlogxY.le hlogx.le, div_eq_mul_inv, ← rpow_neg hlogx.le, mul_sub]
    congr 1; rw [show (log (x / Y)) ^ r * log x ^ (-r) * ((log (x / Y)) ^ (-r) *
        logDivisorSum r (x / Y)) = ((log (x / Y)) ^ r * (log (x / Y)) ^ (-r)) *
        (log x ^ (-r) * logDivisorSum r (x / Y)) by ring, ← rpow_add hlogxY, add_neg_cancel,
      rpow_zero, one_mul]
  have htail_ev := (Metric.tendsto_nhds.mp (htail_lim.const_mul (8 * r))) (δ / 2) (half_pos hδ)
  rw [mul_zero] at htail_ev
  filter_upwards [eventually_ge_atTop (2 * Y), htail_ev] with x hx2Y hx_tail
  rw [dist_eq, sub_zero] at hx_tail ⊢; have hx2 : 2 ≤ x := (by linarith)
  have hx_pos : 0 < x := (by linarith); have hlogx_pos : 0 < log x := log_pos (by linarith)
  have hL_eq : ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n * log (n : ℝ) = r * ∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow r d
    * Chebyshev.psi (x / (d : ℝ)) := by
    rw [sum_congr rfl fun n _ ↦ divisorPow_real_mul_log r n, ← mul_sum,
      ArithmeticFunction.sum_Icc_mul_eq_sum_sum]
    rfl
  have hpsi_all (y : ℝ) (hy : 0 ≤ y) : |Chebyshev.psi y - y| ≤ 8 * y := by
    rw [abs_le]; have := Chebyshev.psi_nonneg y
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    exact ⟨by linarith, by nlinarith [Chebyshev.psi_le_const_mul_self hy]⟩
  have hN_le : ⌊x / Y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self hx_pos.le (by linarith))
  have hI (N : ℕ) : Icc 1 N = Ioc 0 N := Icc_add_one_left_eq_Ioc 0 N
  have hS_diff : logDivisorSum r x - logDivisorSum r (x / Y) =
      ∑ d ∈ Ioc ⌊x / Y⌋₊ ⌊x⌋₊, divisorPow r d / (d : ℝ) := by
    simp only [logDivisorSum, hI]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hN_le, add_sub_cancel_left]
  have hp1 : ∑ d ∈ Icc 1 ⌊x / Y⌋₊, |divisorPow r d * (Chebyshev.psi (x / (d : ℝ)) - x / (d : ℝ))| ≤
      η * x * logDivisorSum r x := by
    refine ((sum_le_sum fun d hd ↦ ?_).trans_eq (show ∑ d ∈ Icc 1 ⌊x / Y⌋₊, divisorPow r d *
        (η * (x / (d : ℝ))) = η * x * logDivisorSum r (x / Y) by
      rw [logDivisorSum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring)).trans
      (mul_le_mul_of_nonneg_left (monotone_logDivisorSum hr.le (div_le_self hx_pos.le
        (by linarith))) (by positivity))
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    have hd_le : (d : ℝ) ≤ x / Y := (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hd).2
    rw [abs_mul, abs_of_nonneg (divisorPow_nonneg hr.le d)]
    exact mul_le_mul_of_nonneg_left (hY₀ _ ((le_max_right _ _).trans ((le_div_iff₀ hd_pos).mpr
      (by nlinarith [(le_div_iff₀ hY_pos).mp hd_le])))) (divisorPow_nonneg hr.le d)
  have hp2 : ∑ d ∈ Ioc ⌊x / Y⌋₊ ⌊x⌋₊, |divisorPow r d * (Chebyshev.psi (x / (d : ℝ)) - x / (d : ℝ))|
      ≤ 8 * x * (logDivisorSum r x - logDivisorSum r (x / Y)) := by
    calc ∑ d ∈ Ioc ⌊x / Y⌋₊ ⌊x⌋₊, _ ≤ ∑ d ∈ Ioc ⌊x / Y⌋₊ ⌊x⌋₊, divisorPow r d * (8 * (x / (d : ℝ)))
        := sum_le_sum fun d _ ↦ by
            rw [abs_mul, abs_of_nonneg (divisorPow_nonneg hr.le d)]
            exact mul_le_mul_of_nonneg_left (hpsi_all _ (by positivity)) (divisorPow_nonneg hr.le d)
      _ = _ := by rw [hS_diff, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hsum_diff : |(∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n * log (n : ℝ)) - r * x * logDivisorSum r x| ≤
    r * η * x * logDivisorSum r x + 8 * r * x * (logDivisorSum r x - logDivisorSum r (x / Y)) := by
    rw [show (∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n * log (n : ℝ)) - r * x * logDivisorSum r x =
        r * ∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow r d * (Chebyshev.psi (x / (d : ℝ)) - x / (d : ℝ)) by
      rw [hL_eq, logDivisorSum, mul_assoc r x, ← mul_sub, mul_sum, ← sum_sub_distrib]; congr 1
      exact sum_congr rfl fun _ _ ↦ by ring, abs_mul, abs_of_pos hr]
    have htot : |∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow r d * (Chebyshev.psi (x / (d : ℝ)) - x / (d : ℝ))| ≤ η
      * x * logDivisorSum r x + 8 * x * (logDivisorSum r x - logDivisorSum r (x / Y)) :=
      (abs_sum_le_sum_abs _ _).trans (by
        rw [hI, ← sum_Ioc_consecutive _ (Nat.zero_le _) hN_le, ← hI]
        exact add_le_add hp1 hp2)
    nlinarith [mul_le_mul_of_nonneg_left htot hr.le]
  have hinv_pos : 0 < (x * log x ^ r)⁻¹ := (by positivity); rw [abs_mul, abs_of_pos hinv_pos]
  have hpart1 : (x * log x ^ r)⁻¹ * (r * η * x * logDivisorSum r x) ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (logDivisorSum_rankin_le hr hx2)
      (by positivity)) hinv_pos.le).trans_eq ?_
    have hxr_ne : log x ^ r ≠ 0 := (rpow_pos_of_pos hlogx_pos r).ne'
    have hC₁_ne : C₁ ≠ 0 := by positivity
    dsimp only [η, C₁] at *; field_simp [hx_pos.ne', hxr_ne, hr.ne', hC₁_ne]
  have hpart2 : (x * log x ^ r)⁻¹ * (8 * r * x * (logDivisorSum r x - logDivisorSum r (x / Y))) < δ
    / 2 := by
    have hnn : 0 ≤ logDivisorSum r x - logDivisorSum r (x / Y) := sub_nonneg.mpr
      (monotone_logDivisorSum hr.le (div_le_self hx_pos.le (by linarith)))
    rwa [show (x * log x ^ r)⁻¹ * (8 * r * x * (logDivisorSum r x - logDivisorSum r (x / Y))) =
        |8 * r * (log x ^ (-r) * (logDivisorSum r x - logDivisorSum r (x / Y)))| by
      rw [abs_of_nonneg (by positivity), rpow_neg hlogx_pos.le, mul_inv]; field_simp [hx_pos.ne']]
  exact (mul_le_mul_of_nonneg_left hsum_diff hinv_pos.le).trans_lt
    (by rw [mul_add]; linarith [add_lt_add_of_le_of_lt hpart1 hpart2])

/-- **Unconditional divisor-power summatory asymptotic**: for every real $r > 0$,
$\lim_{x \to \infty} \big(x (\log x)^{r - 1}\big)^{-1} \sum_{n = 1}^{\lfloor x \rfloor} \tau_r(n)
= \frac{1}{\Gamma(r)}$. -/
theorem ArithmeticFunction.tendsto_sum_Icc_divisorPow {r : ℝ} (hr : 0 < r) : Tendsto (fun x : ℝ ↦ (x
    * Real.log x ^ (r - 1))⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n) atTop (𝓝 (Gamma r)⁻¹) := by
  let L : ℝ → ℝ := fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n * Real.log (n : ℝ)
  have hL_nn (x : ℝ) : 0 ≤ L x := sum_nonneg fun n _ ↦ mul_nonneg (divisorPow_nonneg hr.le n)
    (log_natCast_nonneg n)
  have hL_mono : Monotone L := fun _ _ hxy ↦ sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right
    (Nat.floor_mono hxy)) fun n _ _ ↦ mul_nonneg (divisorPow_nonneg hr.le n) (log_natCast_nonneg n)
  have hL_lim := tendsto_log_mul_sum_Icc_divisorPow hr
  obtain ⟨B, hB_pos, hB⟩ := exists_le_of_tendsto_inv_mul hL_nn hL_mono hL_lim
  have hinv_cont (a b : ℝ) (ha : 2 ≤ a) :
      ContinuousOn (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ (continuousOn_id.mul ((ContinuousOn.log continuousOn_id
      fun t ht h0 ↦ by simp only [id_eq] at h0; linarith [ha.trans ht.1]).pow 2))
      fun t ht ↦ mul_ne_zero (by linarith [ha.trans ht.1]) (pow_ne_zero 2 (log_pos
        (by linarith [ha.trans ht.1])).ne')
  have h1_lim : Tendsto (fun x : ℝ ↦ (x * Real.log x ^ (r - 1))⁻¹ * 1) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (1 - r) zero_lt_one).tendsto_div_nhds_zero.congr'
      ((eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ by
        dsimp only; rw [rpow_one, div_eq_inv_mul, mul_one, mul_inv,
          ← rpow_neg (log_pos (by linarith)).le, neg_sub])
  have hmain : Tendsto (fun x : ℝ ↦ (x * Real.log x ^ (r - 1))⁻¹ * ((Real.log x)⁻¹ * L x)) atTop (𝓝
    (Gamma r)⁻¹) := hL_lim.congr' ((eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [show Real.log x ^ r = Real.log x ^ (r - 1) * Real.log x by
        conv_lhs => rw [(show r = (r - 1) + 1 by ring)]
        rw [rpow_add (log_pos (by linarith)), rpow_one], ← mul_assoc x, mul_inv]
      ring)
  have hint_lim : Tendsto (fun x : ℝ ↦ (x * Real.log x ^ (r - 1))⁻¹ * ∫ t in Set.Ioc 2 x, (t *
    Real.log t ^ 2)⁻¹ * L t) atTop (𝓝 0) := by
    let g : ℝ → ℝ := fun t ↦ (t * Real.log t ^ 2)⁻¹ * L t
    let K₁ : ℝ := B * (Real.log 2 ^ (-|r - 2|) + 1)
    let K₂ : ℝ := B * 2 ^ |r - 2|
    have hg_int (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) : IntervalIntegrable g volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (integrableOn_mul_sum_Icc (𝕜 := ℝ) (m := 1) (fun k ↦ divisorPow r k * Real.log (k : ℝ))
        (by linarith) (hinv_cont a b ha).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hsum0 : Tendsto (fun x : ℝ ↦ K₁ * (Real.log x ^ (|r - 2| + 1 - r) / x ^ (1 / 2 : ℝ)) +
        K₂ * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using ((isLittleO_log_rpow_rpow_atTop (|r - 2| + 1 - r)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.const_mul K₁).add
        ((tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul K₂)
    refine squeeze_zero' ?_ ?_ hsum0
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have : 0 < Real.log x := log_pos (by linarith)
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_)
      have : 0 < t := (by linarith [ht.1]); exact mul_nonneg (by positivity) (hL_nn t)
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx; have hx_pos : 0 < x := (by linarith)
      have hlogx_pos : 0 < Real.log x := log_pos (by linarith)
      have hsqrt2 : 2 ≤ sqrt x := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      have hsqrtx : sqrt x ≤ x := sqrt_le_self_iff.mpr (.inr (by linarith))
      have hg_bound (t : ℝ) (ht : 2 ≤ t) : g t ≤ B * Real.log t ^ (r - 2) := by
        have ht_pos : 0 < t := (by linarith)
        have hlogt_pos : 0 < Real.log t := log_pos (by linarith)
        refine (mul_le_mul_of_nonneg_left (hB t ht) (by positivity)).trans_eq ?_
        rw [mul_inv, show Real.log t ^ r = Real.log t ^ (r - 2) * Real.log t ^ 2 by
          rw [← rpow_two, ← rpow_add hlogt_pos]; congr 1; ring]
        have hlt_ne : Real.log t ≠ 0 := hlogt_pos.ne'; field_simp [ht_pos.ne', hlt_ne]
      have hI1 : ∫ t in (2 : ℝ)..sqrt x, g t ≤ sqrt x * K₁ * Real.log x ^ |r - 2| := by
        have hint1 := intervalIntegral.integral_mono_on hsqrt2 (hg_int 2 (sqrt x) le_rfl hsqrt2)
          intervalIntegrable_const fun t ht ↦ (hg_bound t ht.1).trans ((mul_le_mul_of_nonneg_left
          (log_rpow_le_of_four_le (r - 2) hx ht.1 (ht.2.trans hsqrtx)) hB_pos.le).trans_eq
          (mul_assoc _ _ _).symm); rw [intervalIntegral.integral_const, smul_eq_mul] at hint1
        have : 0 ≤ K₁ * Real.log x ^ |r - 2| := (by positivity); nlinarith [hint1]
      have hI2 : ∫ t in sqrt x..x, g t ≤ x * K₂ * Real.log x ^ (r - 2) := by
        have hint2 := intervalIntegral.integral_mono_on hsqrtx (hg_int (sqrt x) x hsqrt2 hsqrtx)
          intervalIntegrable_const fun t ht ↦ (hg_bound t (hsqrt2.trans ht.1)).trans
          ((mul_le_mul_of_nonneg_left
            (Real.log_rpow_le_of_sqrt_le (r - 2) (by linarith) ht.1 ht.2)
            hB_pos.le).trans_eq (mul_assoc _ _ _).symm)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint2
        have : 0 ≤ K₂ * Real.log x ^ (r - 2) := (by positivity); nlinarith [hint2, sqrt_nonneg x]
      rw [← intervalIntegral.integral_of_le (by linarith : 2 ≤ x), ←
        intervalIntegral.integral_add_adjacent_intervals (hg_int 2 (sqrt x) le_rfl hsqrt2) (hg_int
        (sqrt x) x hsqrt2 hsqrtx), mul_add]
      refine add_le_add ((mul_le_mul_of_nonneg_left hI1 (by positivity)).trans_eq ?_)
        ((mul_le_mul_of_nonneg_left hI2 (by positivity)).trans_eq ?_)
      · rw [mul_inv, ← rpow_neg hlogx_pos.le, neg_sub, show x⁻¹ * Real.log x ^ (1 - r) *
          (sqrt x * K₁ * Real.log x ^ |r - 2|) = K₁ * ((Real.log x ^ |r - 2| *
          Real.log x ^ (1 - r)) * (sqrt x * x⁻¹)) by ring, ← rpow_add hlogx_pos,
          (show |r - 2| + (1 - r) = |r - 2| + 1 - r by ring), sqrt_eq_rpow, ← rpow_neg_one x,
          ← rpow_add hx_pos, (show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num), rpow_neg hx_pos.le,
          ← div_eq_mul_inv]
      · rw [mul_inv, ← rpow_neg hlogx_pos.le, show x⁻¹ * Real.log x ^ (-(r - 1)) *
          (x * K₂ * Real.log x ^ (r - 2)) = (x⁻¹ * x) * K₂ * (Real.log x ^ (-(r - 1)) *
          Real.log x ^ (r - 2)) by ring, inv_mul_cancel₀ hx_pos.ne', one_mul,
          ← rpow_add hlogx_pos, (show -(r - 1) + (r - 2) = -1 by ring), rpow_neg_one]
  have hsum_lim := (h1_lim.add hmain).add hint_lim; rw [zero_add, add_zero] at hsum_lim
  refine hsum_lim.congr' ((eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ ?_)
  let c : ℕ → ℝ := fun k ↦ divisorPow r k * Real.log (k : ℝ); have hc0 : c 0 = 0 := (by simp [c])
  have hc1 : c 1 = 0 := (by simp [c]); let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hf_deriv : Set.EqOn (deriv f) (fun t ↦ -(t * Real.log t ^ 2)⁻¹) (Set.Icc 2 x) :=
    fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := log_pos (by linarith [ht.1])
    have hd : HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := (hasDerivAt_log ht0.ne').inv hlog_pos.ne'
    rw [hd.deriv]; dsimp only; field_simp [ht0.ne', hlog_pos.ne']
  have hab := sum_mul_eq_sub_integral_mul₁ (f := f) c hc0 hc1 x (fun t ht ↦ (differentiableAt_log
    (by linarith [ht.1])).inv (log_pos (by linarith [ht.1])).ne') (IntegrableOn.congr_fun (hinv_cont
    2 x le_rfl).neg.integrableOn_Icc hf_deriv.symm measurableSet_Icc)
  have hT_split : ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n = 1 + ∑ k ∈ Icc 0 ⌊x⌋₊, f k * c k := by
    have h1_le : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [Icc_eq_cons_Ioc h1_le, sum_cons, divisorPow_one, sum_Icc_zero_eq_sum_Icc_one (c := fun k ↦ f
      k * c k) (by simp [hc0]), Icc_eq_cons_Ioc h1_le, sum_cons, hc1, mul_zero, zero_add]
    congr 1; refine sum_congr rfl fun k hk ↦ ?_; have hk2 : 2 ≤ k := (mem_Ioc.mp hk).1
    have hlogk : Real.log (k : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    simp only [f, c]; field_simp [hlogk]
  have hint_congr : ∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k = -∫ t in Set.Ioc 2 x, (t
    * Real.log t ^ 2)⁻¹ * L t := by
    rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hf_deriv (Set.Ioc_subset_Icc_self ht), sum_Icc_zero_eq_sum_Icc_one hc0]
    dsimp only [L]; ring
  dsimp only; rw [hT_split, hab, sum_Icc_zero_eq_sum_Icc_one hc0, hint_congr, sub_neg_eq_add]
  dsimp only [f, L]; ring

/-- Division-form spelling of `tendsto_sum_Icc_divisorPow`. -/
theorem ArithmeticFunction.tendsto_sum_Icc_divisorPow_div {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow r n) / (x * Real.log x ^ (r - 1))) atTop
      (𝓝 (Gamma r)⁻¹) := by simpa [div_eq_inv_mul] using tendsto_sum_Icc_divisorPow hr

/-- Complex-cast form of `tendsto_sum_Icc_divisorPow`. -/
theorem ArithmeticFunction.tendsto_sum_Icc_divisorPow_ofReal {r : ℝ} (hr : 0 < r) : Tendsto (fun x :
    ℝ ↦ ((x : ℂ) * (Real.log x : ℂ) ^ ((r : ℂ) - 1))⁻¹ * ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow (r : ℂ) n)
    atTop (𝓝 (((Gamma r)⁻¹ : ℝ) : ℂ)) := by
  refine ((continuous_ofReal.tendsto _).comp (tendsto_sum_Icc_divisorPow hr)).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simp only [Function.comp_apply, ofReal_mul, ofReal_inv, ofReal_sum, ofReal_divisorPow]
  rw [← ofReal_one, ← ofReal_sub, ofReal_cpow (log_pos (by linarith)).le]

/-- Uniform upper bound $\sum_{1 \le n \le y} \tau_r(n) \le K y (1 + \log y)^r$ for all $y \ge 1$
and $r > 0$. -/
theorem ArithmeticFunction.exists_sum_Icc_divisorPow_le {r : ℝ} (hr : 0 < r) : ∃ K > 0, ∀ y : ℝ, 1 ≤
    y → ∑ n ∈ Icc 1 ⌊y⌋₊, divisorPow r n ≤ K * y * (1 + Real.log y) ^ r := by
  let T : ℝ → ℝ := fun y ↦ ∑ n ∈ Icc 1 ⌊y⌋₊, divisorPow r n
  have hT_nn (y : ℝ) : 0 ≤ T y := sum_nonneg fun n _ ↦ divisorPow_nonneg hr.le n
  have hT_mono : Monotone T := fun _ _ hxy ↦ sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right
    (Nat.floor_mono hxy)) fun n _ _ ↦ divisorPow_nonneg hr.le n
  obtain ⟨B, _, hB⟩ := exists_le_of_tendsto_inv_mul hT_nn hT_mono (tendsto_sum_Icc_divisorPow hr)
  refine ⟨B + (T 3 + 1), by linarith [hT_nn 3], fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := (by linarith)
  have h1log : 1 ≤ 1 + Real.log y := (by linarith [log_nonneg hy])
  rcases le_or_gt 3 y with hy3 | hy3
  · have hrp : Real.log y ^ (r - 1) ≤ (1 + Real.log y) ^ r :=
      (rpow_le_rpow_of_exponent_le (one_le_log_of_three_le hy3) (by linarith)).trans (rpow_le_rpow
        (by linarith [one_le_log_of_three_le hy3]) (by linarith) hr.le)
    have hnn : 0 ≤ (T 3 + 1) * y * (1 + Real.log y) ^ r := by have := hT_nn 3; positivity
    exact (hB y (by linarith)).trans ((mul_le_mul_of_nonneg_left hrp (by positivity)).trans
      (by linarith))
  · have hlow : 1 ≤ y * (1 + Real.log y) ^ r := by
      simpa using mul_le_mul hy (one_le_rpow h1log hr.le) zero_le_one hy_pos.le
    have hnn : 0 ≤ B * y * (1 + Real.log y) ^ r := by positivity
    linarith [hT_mono hy3.le, mul_le_mul_of_nonneg_left hlow (by linarith [hT_nn 3] : 0 ≤ T 3 + 1)]

/-- Complex-norm form of `exists_sum_Icc_divisorPow_le`. -/
theorem ArithmeticFunction.exists_norm_sum_Icc_divisorPow_ofReal_le {r : ℝ} (hr : 0 < r) : ∃ K > 0,
    ∀ y : ℝ, 1 ≤ y → ‖∑ n ∈ Icc 1 ⌊y⌋₊, divisorPow (r : ℂ) n‖ ≤ K * y * (1 + Real.log y) ^ r := by
  obtain ⟨K, hK, h⟩ := exists_sum_Icc_divisorPow_le hr
  refine ⟨K, hK, fun y hy ↦ (le_of_eq ?_).trans (h y hy)⟩
  simp only [← ofReal_divisorPow, ← ofReal_sum, norm_real]
  exact Real.norm_of_nonneg (sum_nonneg fun n _ ↦ divisorPow_nonneg hr.le n)

/-! ### Quantitative Piltz Divisor-Power Theorem at Integer Orders -/

/-- **Quantitative Piltz divisor-power theorem at integer orders**: for every integer $k \ge 1$,
there exists $C > 0$ such that for all real $x \ge 2$,
$\left|\sum_{n = 1}^{\lfloor x \rfloor} \tau_k(n) - \frac{1}{(k - 1)!}\,x (\log x)^{k - 1}\right|
\le C\,x (\log x)^{k - 2}$. -/
theorem ArithmeticFunction.exists_abs_sum_Icc_divisorPow_natCast_sub_le {k : ℕ} (hk : 1 ≤ k) : ∃ C >
    0, ∀ x : ℝ, 2 ≤ x → |(∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow (k : ℝ) n) - ((k - 1).factorial : ℝ)⁻¹ * x *
    Real.log x ^ (k - 1)| ≤ C * x * Real.log x ^ ((k : ℝ) - 2) := by
  have hI (N : ℕ) : Icc 1 N = Ioc 0 N := Icc_add_one_left_eq_Ioc 0 N
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩; have hx_pos : 0 < x := (by linarith)
    have hlog_pos : 0 < Real.log x := log_pos (by linarith)
    rw [Nat.cast_one, divisorPow_one_left, hI]
    simp only [natCoe_apply, ← Nat.cast_sum, sum_Ioc_zeta, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, pow_zero, mul_one]
    have habs : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := abs_le.mpr
      ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx_pos.le]⟩
    refine habs.trans ?_
    rw [(show (1 : ℝ) - 2 = -1 by norm_num), rpow_neg_one, ← div_eq_mul_inv, one_le_div hlog_pos]
    exact (log_le_sub_one_of_pos hx_pos).trans (by linarith)
  | succ m hm ih =>
    obtain ⟨C_m, hC_m, h_ih⟩ := ih; have : 0 < Real.log 2 := log_pos one_lt_two
    obtain ⟨C_sw, hC_sw, h_sw⟩ := exists_abs_sum_Icc_divisorPow_div_sub_le (r := (m : ℝ))
      (by exact_mod_cast hm); let C'_m : ℝ := ((m - 1).factorial : ℝ)⁻¹ + C_m * (Real.log 2)⁻¹
    refine ⟨C'_m + C_sw, by positivity, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := (by linarith); have hlog_pos : 0 < Real.log x := log_pos (by linarith)
    have hsum_m_le : ∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow (m : ℝ) d ≤ C'_m * x * Real.log x ^ (m - 1) := by
      have hrp : Real.log x ^ ((m : ℝ) - 2) ≤ (Real.log 2)⁻¹ * Real.log x ^ (m - 1) := by
        rw [show (m : ℝ) - 2 = ((m - 1 : ℕ) : ℝ) + (-1 : ℝ) by
            rw [Nat.cast_sub hm]; push_cast; ring,
          rpow_add hlog_pos, rpow_natCast, rpow_neg_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (log_pos one_lt_two) (log_le_log zero_lt_two
          hx)) (pow_nonneg hlog_pos.le _)
      have h2 : C_m * x * Real.log x ^ ((m : ℝ) - 2) ≤ C_m * (Real.log 2)⁻¹ * x * Real.log x ^ (m -
        1) := (mul_le_mul_of_nonneg_left hrp (by positivity)).trans_eq (by ring)
      have h3 := (le_abs_self _).trans (h_ih x hx); dsimp only [C'_m]; linarith
    have hconv : ∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow ((m + 1 : ℕ) : ℝ) n = ∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow (m
      : ℝ) d * (⌊x / (d : ℝ)⌋₊ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, ← divisorPow_mul, divisorPow_one_left,
        ArithmeticFunction.sum_Icc_mul_eq_sum_sum]
      exact sum_congr rfl fun d _ ↦ by
        simp only [hI, natCoe_apply, ← Nat.cast_sum, sum_Ioc_zeta]
    have hfract : |(∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow ((m + 1 : ℕ) : ℝ) n) - x * ∑ d ∈ Icc 1 ⌊x⌋₊,
      divisorPow (m : ℝ) d / (d : ℝ)| ≤ C'_m * x * Real.log x ^ (m - 1) := by
      rw [hconv, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d hd ↦ ?_).trans hsum_m_le)
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      rw [show divisorPow (m : ℝ) d * (⌊x / (d : ℝ)⌋₊ : ℝ) - x * (divisorPow (m : ℝ) d / (d : ℝ)) =
        divisorPow (m : ℝ) d * ((⌊x / (d : ℝ)⌋₊ : ℝ) - x / d) by ring, abs_mul,
        abs_of_nonneg (divisorPow_nonneg (Nat.cast_nonneg m) d)]
      refine mul_le_of_le_one_right (divisorPow_nonneg (Nat.cast_nonneg m) d) (abs_le.mpr ?_)
      exact ⟨by linarith [Nat.lt_floor_add_one (x / (d : ℝ))],
        by linarith [Nat.floor_le (div_nonneg hx_pos.le hd_pos.le)]⟩
    have hmain_sw : |x * (∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow (m : ℝ) d / (d : ℝ)) - (m.factorial : ℝ)⁻¹ *
        x * Real.log x ^ m| ≤ C_sw * x * Real.log x ^ (m - 1) := by
      rw [show x * (∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow (m : ℝ) d / (d : ℝ)) -
          (m.factorial : ℝ)⁻¹ * x * Real.log x ^ m = x * ((∑ d ∈ Icc 1 ⌊x⌋₊,
          divisorPow (m : ℝ) d / (d : ℝ)) - Real.log x ^ (m : ℝ) / Gamma ((m : ℝ) + 1)) by
        rw [Gamma_nat_eq_factorial m, rpow_natCast]; ring, abs_mul, abs_of_pos hx_pos]
      exact (mul_le_mul_of_nonneg_left (h_sw x hx) hx_pos.le).trans_eq
        (by rw [← Nat.cast_one, ← Nat.cast_sub hm, rpow_natCast]; ring)
    rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℝ) - 2 = ((m - 1 : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm, Nat.cast_one]; ring, rpow_natCast,
      show (∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow ((m + 1 : ℕ) : ℝ) n) -
          (m.factorial : ℝ)⁻¹ * x * Real.log x ^ m =
        ((∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow ((m + 1 : ℕ) : ℝ) n) - x * ∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow (m :
          ℝ) d / (d : ℝ)) +
        (x * ∑ d ∈ Icc 1 ⌊x⌋₊, divisorPow (m : ℝ) d / (d : ℝ) -
          (m.factorial : ℝ)⁻¹ * x * Real.log x ^ m) by ring]
    exact ((abs_add_le _ _).trans (add_le_add hfract hmain_sw)).trans_eq (by ring)

/-- Specialization of `exists_abs_sum_Icc_divisorPow_natCast_sub_le` to the $k$-fold Piltz power
$\zeta^k$ in `ArithmeticFunction ℕ`. -/
theorem ArithmeticFunction.exists_abs_sum_Icc_zeta_pow_sub_le {k : ℕ} (hk : 1 ≤ k) : ∃ C > 0, ∀ x :
    ℝ, 2 ≤ x → |((∑ n ∈ Icc 1 ⌊x⌋₊, ((ζ : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ) - ((k -
    1).factorial : ℝ)⁻¹ * x * Real.log x ^ (k - 1)| ≤ C * x * Real.log x ^ ((k : ℝ) - 2) := by
  obtain ⟨C, hC, h⟩ := exists_abs_sum_Icc_divisorPow_natCast_sub_le hk
  have hpow (j : ℕ) : ∀ m : ℕ, (((ζ : ArithmeticFunction ℕ) ^ j) m : ℝ) = (((ζ : ArithmeticFunction
    ℝ) ^ j) m) := by
    induction j with
    | zero => intro m; rcases eq_or_ne m 1 with rfl | hm1 <;> simp [*]
    | succ j ihj =>
      intro m; rw [pow_succ, pow_succ, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
        Nat.cast_sum]; refine sum_congr rfl fun uv _ ↦ ?_
      rw [Nat.cast_mul, ihj]; rcases eq_or_ne uv.2 0 with h0 | h0 <;> simp [h0]
  refine ⟨C, hC, fun x hx ↦ (le_of_eq ?_).trans (h x hx)⟩
  congr 2; rw [Nat.cast_sum]; exact sum_congr rfl fun n _ ↦ by rw [hpow k n, ← divisorPow_natCast]

/-- Complex-cast form of `exists_abs_sum_Icc_divisorPow_natCast_sub_le`. -/
theorem ArithmeticFunction.exists_norm_sum_Icc_divisorPow_natCast_complex_sub_le {k : ℕ} (hk : 1 ≤
    k) : ∃ C > 0, ∀ x : ℝ, 2 ≤ x → ‖(∑ n ∈ Icc 1 ⌊x⌋₊, divisorPow (k : ℂ) n) - ((k - 1).factorial :
    ℂ)⁻¹ * (x : ℂ) * (Real.log x : ℂ) ^ ((k : ℂ) - 1)‖ ≤ C * x * Real.log x ^ ((k : ℝ) - 2) := by
  obtain ⟨C, hC, h⟩ := exists_abs_sum_Icc_divisorPow_natCast_sub_le hk
  refine ⟨C, hC, fun x hx ↦ (le_of_eq ?_).trans (h x hx)⟩; rw [← norm_eq_abs, ← norm_real]; congr 1
  rw [show (k : ℂ) - 1 = ((k - 1 : ℕ) : ℂ) by rw [Nat.cast_sub hk, Nat.cast_one],
    cpow_natCast, ofReal_sub, ofReal_sum]; push_cast; rfl

