module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# MacMahon Generating Series: Logarithmic Expansion, Circle Decay, and Cumulant Series

Establishes the analytic foundation for saddle-point asymptotics of MacMahon's plane-partition
generating function `PowerSeries.macMahonSeries ℝ` on the open unit disc $\rho = 1$: the
convergent logarithmic series $\mathrm{macMahonLog}(z) = \sum_{m \ge 1} \frac{\sigma_2(m)}{m} z^m$,
its exponential representation $M(z) = \exp(\mathrm{macMahonLog}(z))$ on $\|z\| < 1$, circle
continuity, positivity, and polar Cauchy integral formula, a closed-form circle decay inequality,
exact divisor-sum series representations and positivity for the mean `macMahonMean` and variance
`macMahonVar`, circle derivatives at $0$, and a uniform $O((1 - r)^{-5})$ third-derivative bound
along circles $|z| = r$.

All results are proved under standard Lean axioms only.

## Main declarations

- `PlanePartition.macMahonLog`, `PlanePartition.macMahonLog_def`,
  `PlanePartition.analyticOnNhd_macMahonLog`, `PlanePartition.im_macMahonLog_ofReal`: the
  convergent logarithmic series $\sum_{m \ge 1} \frac{\sigma_2(m)}{m} z^m$ on the open unit disc.
- `PlanePartition.macMahonSeries_onOpenDisc`, `PlanePartition.one_le_radius_macMahonSeries`,
  `PlanePartition.evalAt_macMahonSeries_eq_exp`, `PlanePartition.evalAt_macMahonSeries_pos`,
  `PlanePartition.continuous_evalAt_macMahonSeries_circle`,
  `PlanePartition.coeff_macMahonSeries_eq_polar_integral`: convergence on the open unit disc,
  exponential identity, positivity, circle continuity, and polar Cauchy integral formula.
- `PlanePartition.norm_evalAt_macMahonSeries_le`: closed-form circle decay bound on
  $\|M(r e^{i\theta})\|$.
- `PlanePartition.macMahonMean`, `PlanePartition.macMahonMean_def`,
  `PlanePartition.macMahonVar`, `PlanePartition.macMahonVar_def`,
  `PlanePartition.macMahonMean_eq`, `PlanePartition.macMahonVar_eq`,
  `PlanePartition.macMahonVar_pos`: tilted cumulants, exact series identities, and strict
  positivity.
- `PlanePartition.deriv_macMahonLog_circle_zero`,
  `PlanePartition.iteratedDeriv_two_macMahonLog_circle_zero`,
  `PlanePartition.norm_iteratedDeriv_three_macMahonLog_circle_le`: circle derivatives at `0` and
  uniform $O((1 - r)^{-5})$ third-derivative bound along circles $|z| = r$.

## References

* Ljuben Mutafchiev, *Large Parts of Random Plane Partitions: a Poisson Limit Theorem*,
  arXiv:2003.11577 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal PowerSeries Topology
open Asymptotics Filter

namespace PlanePartition

/-! ### Elementary zeta(3) and divisor-sum identities -/

private lemma summable_inv_nat_add_one_cube :
    Summable fun m : ℕ ↦ (((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
    Nat.succ_injective
  exact h.congr fun m ↦ by simp [one_div]

private lemma re_riemannZeta_three_eq_tsum :
    (riemannZeta 3).re = ∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹ := by
  have h1 : (1 : ℝ) < (3 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  have hterm : ∀ m : ℕ, 1 / ((m : ℂ) + 1) ^ (3 : ℂ) = ((((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    intro m
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, one_div]
    push_cast; rfl
  simp_rw [hterm]
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr summable_inv_nat_add_one_cube)]
  simp only [Complex.ofReal_re]

private lemma re_riemannZeta_three_pos : 0 < (riemannZeta 3).re := by
  rw [re_riemannZeta_three_eq_tsum]
  have h0 : (0 : ℝ) < (((0 : ℕ) + 1 : ℝ) ^ 3)⁻¹ := by norm_num
  exact h0.trans_le (summable_inv_nat_add_one_cube.le_tsum 0 fun m _ ↦ by positivity)

private lemma sigma2_le_cube (n : ℕ) : ∑ d ∈ n.divisors, d ^ 2 ≤ n ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd)⟩
    have hcard : n.divisors.card ≤ n := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    calc ∑ d ∈ n.divisors, d ^ 2
        ≤ ∑ _d ∈ n.divisors, n ^ 2 := Finset.sum_le_sum fun d hd ↦
          Nat.pow_le_pow_left (Finset.mem_Icc.mp (hsub hd)).2 2
      _ = n.divisors.card * n ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hcard
      _ = n ^ 3 := by ring

private lemma sq_le_sigma2 {n : ℕ} (hn : n ≠ 0) : n ^ 2 ≤ ∑ d ∈ n.divisors, d ^ 2 :=
  Finset.single_le_sum (f := fun d ↦ d ^ 2) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩)

/-! ### MacMahon logarithmic series and exponential identity -/

/-- The logarithmic generating function of MacMahon's plane-partition series on the open unit disc:
$\mathrm{macMahonLog}(z) = \sum_{m = 0}^\infty \frac{\sigma_2(m + 1)}{m + 1} z^{m + 1}$. -/
noncomputable def macMahonLog (z : ℂ) : ℂ :=
  ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)

/-- Definitional series expansion of `PlanePartition.macMahonLog`. -/
theorem macMahonLog_def (z : ℂ) :
    macMahonLog z =
      ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) := by
  rfl

/-- `PlanePartition.macMahonLog` vanishes at `0`. -/
@[simp]
theorem macMahonLog_zero : macMahonLog 0 = 0 := by
  simp [macMahonLog_def]

private noncomputable def macMahonLogCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else (((∑ d ∈ n.divisors, d ^ 2 : ℕ) : ℂ) / (n : ℂ))

private lemma norm_macMahonLogCoeff_le (n : ℕ) : ‖macMahonLogCoeff n‖ ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [macMahonLogCoeff]
  · simp only [macMahonLogCoeff, hn, ↓reduceIte, norm_div, Complex.norm_natCast]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_iff₀ hnpos]
    have hle : ((∑ d ∈ n.divisors, d ^ 2 : ℕ) : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sigma2_le_cube n)
    simpa [pow_succ] using hle

private lemma summable_macMahonLogCoeff_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖macMahonLogCoeff n‖ * r ^ n := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right (norm_macMahonLogCoeff_le n) (pow_nonneg hr0 n)) ?_
  exact summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hr0])

private lemma one_le_radius_of_forall_lt {a : ℝ≥0∞}
    (h : ∀ r : ℝ≥0, (r : ℝ) < 1 → (r : ℝ≥0∞) ≤ a) : (1 : ℝ≥0∞) ≤ a := by
  by_contra hlt
  push Not at hlt
  have hfin : a ≠ ⊤ := hlt.ne_top
  have htr : a.toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    simpa using this
  set r : ℝ≥0 := ⟨(a.toReal + 1) / 2, by positivity⟩
  have hr_eq : (r : ℝ) = (a.toReal + 1) / 2 := rfl
  have hr1 : (r : ℝ) < 1 := by linarith
  have har : a < (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr (by linarith)
  exact har.not_ge (h r hr1)

private lemma hasFPowerSeriesOnBall_macMahonLog :
    HasFPowerSeriesOnBall macMahonLog
      (FormalMultilinearSeries.ofScalars ℂ macMahonLogCoeff) 0 1 := by
  set p := FormalMultilinearSeries.ofScalars ℂ macMahonLogCoeff
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := one_le_radius_of_forall_lt fun r hr1 ↦
    p.le_radius_of_summable (by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using
        summable_macMahonLogCoeff_norm r.coe_nonneg hr1)
  have hball := (p.hasFPowerSeriesOnBall (one_pos.trans_le hrad)).mono one_pos hrad
  refine hball.congr fun z hz ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos] at hz
  change FormalMultilinearSeries.ofScalarsSum macMahonLogCoeff z = macMahonLog z
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  have hs : Summable fun n : ℕ ↦ macMahonLogCoeff n * z ^ n := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_pow] using summable_macMahonLogCoeff_norm (norm_nonneg z) hz
  rw [show (fun n : ℕ ↦ macMahonLogCoeff n • z ^ n) = fun n ↦ macMahonLogCoeff n * z ^ n from rfl,
    hs.tsum_eq_zero_add]
  simp [macMahonLog, macMahonLogCoeff]

/-- `PlanePartition.macMahonLog` is complex analytic on the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_macMahonLog : AnalyticOnNhd ℂ macMahonLog (Metric.ball (0 : ℂ) 1) := by
  have h := hasFPowerSeriesOnBall_macMahonLog.analyticOnNhd
  rwa [← ENNReal.ofReal_one, Metric.eball_ofReal] at h

private lemma iteratedDeriv_macMahonLog_zero (n : ℕ) :
    iteratedDeriv n macMahonLog 0 = (n.factorial : ℂ) * macMahonLogCoeff n := by
  have h := hasFPowerSeriesOnBall_macMahonLog.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := 0) (by simp) n
  rw [h, tsum_eq_single n fun k hk ↦ ?_]
  · simp [Nat.descFactorial_self]
  · rcases hk.lt_or_gt with hk | hk
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk)]

private lemma exp_macMahonLog_taylor_coeff (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (macMahonLog z)) 0 / (n.factorial : ℂ) =
      ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) := by
  set g : ℂ → ℂ := fun z ↦ Complex.exp (macMahonLog z)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (analyticOnNhd_macMahonLog z hz).cexp
  have hg_deriv : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ g z * deriv macMahonLog z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hd : HasDerivAt g (Complex.exp (macMahonLog z) * deriv macMahonLog z) z :=
      (Complex.hasDerivAt_exp (macMahonLog z)).comp z
        (analyticOnNhd_macMahonLog z hz).differentiableAt.hasDerivAt
    exact hd.deriv
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, g,
        PowerSeries.coeff_zero_macMahonSeries, Complex.ofReal_one]
      have hL0 : macMahonLog 0 = 0 := by simp [macMahonLog]
      rw [hL0, Complex.exp_zero]
    | succ m =>
      have hsucc : iteratedDeriv (m + 1) g 0 = iteratedDeriv m (deriv g) 0 :=
        congrFun (iteratedDeriv_succ' (f := g)) 0
      rw [hsucc, Filter.EventuallyEq.iteratedDeriv_eq m hg_deriv]
      have hleib : iteratedDeriv m (fun z ↦ g z * deriv macMahonLog z) 0 =
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * iteratedDeriv k g 0 *
            iteratedDeriv (m - k) (deriv macMahonLog) 0 :=
        iteratedDeriv_mul
          (hg_an 0 (Metric.mem_ball_self one_pos)).contDiffAt
          (analyticOnNhd_macMahonLog.deriv 0 (Metric.mem_ball_self one_pos)).contDiffAt
      rw [hleib]
      have hlogmul := congrArg (PowerSeries.coeff (R := ℝ) m)
        (PowerSeries.logDeriv_mul (PowerSeries.macMahonSeries ℝ)
          (PowerSeries.constantCoeff_macMahonSeries ℝ))
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hlogmul
      have hlogmulC := congrArg (algebraMap ℝ ℂ) hlogmul
      simp only [map_mul, map_sum, map_add, map_natCast, map_one,
        Complex.coe_algebraMap] at hlogmulC
      have hsum_eq :
          (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * iteratedDeriv k g 0 *
            iteratedDeriv (m - k) (deriv macMahonLog) 0) / ((m + 1).factorial : ℂ) =
          (∑ k ∈ Finset.range (m + 1),
            ((PowerSeries.coeff (R := ℝ) (m - k)
              (PowerSeries.logDeriv (PowerSeries.macMahonSeries ℝ)) : ℝ) : ℂ) *
              ((PowerSeries.coeff (R := ℝ) k (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)) /
            ((m + 1 : ℕ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hih := ih k (Nat.lt_succ_of_le hkm)
        have hgk : iteratedDeriv k g 0 =
            (k.factorial : ℂ) *
              ((PowerSeries.coeff (R := ℝ) k (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) := by
          have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          exact (div_eq_iff hk0).mp hih |> fun h ↦ by rw [h, mul_comm]
        have hdL : iteratedDeriv (m - k) (deriv macMahonLog) 0 =
            (((m - k + 1).factorial : ℂ)) * macMahonLogCoeff (m - k + 1) := by
          rw [← congrFun (iteratedDeriv_succ' (f := macMahonLog)) 0, iteratedDeriv_macMahonLog_zero]
        have hld : ((PowerSeries.coeff (R := ℝ) (m - k)
            (PowerSeries.logDeriv (PowerSeries.macMahonSeries ℝ)) : ℝ) : ℂ) =
            macMahonLogCoeff (m - k + 1) * ((m - k + 1 : ℕ) : ℂ) := by
          rw [PowerSeries.coeff_logDeriv,
            PowerSeries.coeff_logOf_macMahonSeries (Nat.succ_ne_zero (m - k))]
          simp only [macMahonLogCoeff, Nat.succ_ne_zero, ↓reduceIte, map_div₀, map_natCast,
            map_add, map_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
            Complex.ofReal_one, Complex.ofReal_natCast, Nat.succ_eq_add_one, Nat.cast_add,
            Nat.cast_one]
        have hchoose : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
            (m.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hmfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [hgk, hdL, hld, Nat.factorial_succ (m - k), Nat.factorial_succ m]
        push_cast
        have hnum : (m.choose k : ℂ) * ((k.factorial : ℂ) *
            ((PowerSeries.coeff (R := ℝ) k (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)) *
            ((((m - k : ℕ) : ℂ) + 1) * ((m - k).factorial : ℂ) * macMahonLogCoeff (m - k + 1)) =
            (m.factorial : ℂ) * ((macMahonLogCoeff (m - k + 1) * (((m - k : ℕ) : ℂ) + 1)) *
              ((PowerSeries.coeff (R := ℝ) k (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)) := by
          linear_combination
            (((PowerSeries.coeff (R := ℝ) k (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) *
            (((m - k : ℕ) : ℂ) + 1) * macMahonLogCoeff (m - k + 1)) * hchoose
        rw [hnum]
        field_simp [hm1, hmfac]
      rw [hsum_eq]
      have hreidx :
          ∑ k ∈ Finset.range (m + 1),
            ((PowerSeries.coeff (R := ℝ) (m - k)
              (PowerSeries.logDeriv (PowerSeries.macMahonSeries ℝ)) : ℝ) : ℂ) *
              ((PowerSeries.coeff (R := ℝ) k (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) =
          ∑ k ∈ Finset.range (m + 1),
            ((PowerSeries.coeff (R := ℝ) k
              (PowerSeries.logDeriv (PowerSeries.macMahonSeries ℝ)) : ℝ) : ℂ) *
              ((PowerSeries.coeff (R := ℝ) (m - k) (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [Nat.sub_sub_self hkm]
      rw [hreidx, hlogmulC]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      push_cast at hm1 ⊢
      field_simp [hm1]

private lemma hasFPowerSeriesOnBall_exp_macMahonLog_of_lt {R : ℝ≥0} (hR0 : (0 : ℝ) < R)
    (hR1 : (R : ℝ) < 1) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ Complex.exp (macMahonLog z))
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)) 0 (R : ℝ≥0∞) := by
  set g : ℂ → ℂ := fun z ↦ Complex.exp (macMahonLog z)
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦
    ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (analyticOnNhd_macMahonLog z hz).cexp
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hR1
  have hcauchy : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R) 0 (R : ℝ≥0∞) :=
    Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable Set.countable_empty
      (hg_an.differentiableOn.mono hsub).continuousOn
      (fun z hz ↦ (hg_an z (hsub (Metric.ball_subset_closedBall hz.1))).differentiableAt)
      hR0
  have hpeq : cauchyPowerSeries g 0 R = p := by
    funext n
    refine ContinuousMultilinearMap.ext fun v ↦ ?_
    have h1 : (n.factorial : ℂ) * cauchyPowerSeries g 0 R n (fun _ ↦ 1) = iteratedDeriv n g 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      simpa only [nsmul_eq_mul] using hcauchy.factorial_smul 1 n
    have h2 := exp_macMahonLog_taylor_coeff n
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcoeff : cauchyPowerSeries g 0 R n (fun _ ↦ 1) =
        ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) := by
      rw [← h2, ← h1, mul_div_cancel_left₀ _ hfac]
    have hv : cauchyPowerSeries g 0 R n v =
        (∏ i, v i) * cauchyPowerSeries g 0 R n (fun _ ↦ 1) := by
      have h := (cauchyPowerSeries g 0 R n).map_smul_univ v (fun _ ↦ 1)
      simp only [smul_eq_mul, mul_one] at h
      exact h
    rw [hv, hcoeff]
    simp [p, FormalMultilinearSeries.ofScalars, List.prod_ofFn, mul_comm]
  rwa [hpeq] at hcauchy

private lemma hasFPowerSeriesOnBall_exp_macMahonLog :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ Complex.exp (macMahonLog z))
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)) 0 1 := by
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦
    ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := one_le_radius_of_forall_lt fun R hR1 ↦ by
    rcases eq_or_ne R 0 with rfl | hR0
    · simp
    · exact (hasFPowerSeriesOnBall_exp_macMahonLog_of_lt
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR0)) hR1).r_le
  refine ⟨hrad, one_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos] at hy
  set R : ℝ≥0 := ⟨(‖y‖ + 1) / 2, by positivity⟩
  have hR_eq : (R : ℝ) = (‖y‖ + 1) / 2 := rfl
  have hR0 : (0 : ℝ) < R := by linarith [norm_nonneg y]
  have hR1 : (R : ℝ) < 1 := by linarith
  have hyR : y ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (by linarith)
  exact (hasFPowerSeriesOnBall_exp_macMahonLog_of_lt hR0 hR1).hasSum hyR

/-- MacMahon's generating series `PowerSeries.macMahonSeries ℝ` converges on the open unit disc. -/
theorem macMahonSeries_onOpenDisc : (PowerSeries.macMahonSeries ℝ).OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hr1
  set rNN : ℝ≥0 := ⟨r, hr0.le⟩
  have hr_lt : (rNN : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ)).radius := by
    have h1 : (rNN : ℝ≥0∞) < 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hr1
    exact h1.trans_le hasFPowerSeriesOnBall_exp_macMahonLog.r_le
  have hs := FormalMultilinearSeries.summable_norm_mul_pow _ hr_lt
  have hsum : Summable fun n : ℕ ↦
      ‖PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ)‖ * r ^ n := by
    refine hs.congr fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    rfl
  exact (PowerSeries.isRestricted_iff r _).mpr hsum.tendsto_cofinite_zero

/-- On the open unit disc `‖z‖ < 1`, MacMahon's generating series evaluates to
`Complex.exp (macMahonLog z)`. -/
theorem evalAt_macMahonSeries_eq_exp {z : ℂ} (hz : ‖z‖ < 1) :
    (PowerSeries.macMahonSeries ℝ).evalAt z = Complex.exp (macMahonLog z) := by
  have h1 := macMahonSeries_onOpenDisc.hasSum_evalAt hz
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hz
  have h2 := hasFPowerSeriesOnBall_exp_macMahonLog.hasSum hmem
  rw [zero_add] at h2
  have h2' : HasSum (fun n : ℕ ↦
      PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) • z ^ n)
      (Complex.exp (macMahonLog z)) := by
    refine h2.congr_fun fun n ↦ ?_
    simp [FormalMultilinearSeries.ofScalars, Algebra.smul_def, Complex.coe_algebraMap, mul_comm]
  exact h1.unique h2'

private lemma summable_macMahonLog_term {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦
      (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) := by
  have hs := (summable_macMahonLogCoeff_norm (norm_nonneg z) hz).comp_injective Nat.succ_injective
  refine Summable.of_norm (hs.congr fun m ↦ ?_)
  simp [macMahonLogCoeff, norm_pow]

/-- `PlanePartition.macMahonLog` takes real values on the real interval `(-1, 1)`. -/
theorem im_macMahonLog_ofReal {x : ℝ} (hx : |x| < 1) : (macMahonLog x).im = 0 := by
  have hz : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [macMahonLog_def, Complex.im_tsum (summable_macMahonLog_term hz)]
  have hzero : ∀ m : ℕ,
      ((((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
        (x : ℂ) ^ (m + 1)).im = 0 := fun m ↦ by
    have hcast :
        (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * (x : ℂ) ^ (m + 1) =
        ((((((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          x ^ (m + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  simp_rw [hzero]
  simp

private lemma evalAt_macMahonSeries_ofReal (x : ℝ) :
    (((PowerSeries.macMahonSeries ℝ).evalAt x : ℝ) : ℂ) =
      (PowerSeries.macMahonSeries ℝ).evalAt (x : ℂ) := by
  simp only [PowerSeries.evalAt_def, Algebra.smul_def, Complex.coe_algebraMap]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast; rfl

private lemma evalAt_macMahonSeries_ofReal_eq_real_exp {x : ℝ} (hx : |x| < 1) :
    (PowerSeries.macMahonSeries ℝ).evalAt x = Real.exp (macMahonLog x).re := by
  have hxC : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hre := congrArg Complex.re (evalAt_macMahonSeries_eq_exp hxC)
  rw [← evalAt_macMahonSeries_ofReal x, Complex.ofReal_re,
    Complex.exp_re, im_macMahonLog_ofReal hx, Real.cos_zero, mul_one] at hre
  exact hre

/-- Strict positivity of `(PowerSeries.macMahonSeries ℝ).evalAt r` for `0 ≤ r < 1`. -/
theorem evalAt_macMahonSeries_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (PowerSeries.macMahonSeries ℝ).evalAt r := by
  rw [evalAt_macMahonSeries_ofReal_eq_real_exp (by rwa [abs_of_nonneg hr0])]
  exact Real.exp_pos _

/-- Continuity of `θ ↦ (PowerSeries.macMahonSeries ℝ).evalAt (r * exp (I * θ))` on `ℝ` for
`0 ≤ r < 1`. -/
theorem continuous_evalAt_macMahonSeries_circle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ : ℝ ↦
      (PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have heq : (fun θ : ℝ ↦
      (PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))) =
      fun θ : ℝ ↦ Complex.exp (macMahonLog ((r : ℂ) * Complex.exp (Complex.I * θ))) := by
    ext θ
    refine evalAt_macMahonSeries_eq_exp ?_
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_I_mul_ofReal] using hr1
  rw [heq]
  refine Complex.continuous_exp.comp
    (analyticOnNhd_macMahonLog.continuousOn.comp_continuous (by fun_prop) fun θ ↦ ?_)
  simpa [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal] using hr1

private lemma intervalIntegral_cexp_sub_mul_I (k n : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * θ)) =
      if k = n then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hkn
  · subst hkn; simp [sub_eq_add_neg, two_mul]
  · rw [integral_exp_mul_complex
      (mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hkn)) Complex.I_ne_zero)]
    let d : ℤ := (k : ℤ) - (n : ℤ)
    rw [show (((k : ℂ) - (n : ℂ)) * Complex.I * (Real.pi : ℂ)) =
      (((k : ℂ) - (n : ℂ)) * Complex.I * ((-Real.pi : ℝ) : ℂ)) +
        (d : ℂ) * (2 * Real.pi * Complex.I) by
      rw [show (d : ℂ) = (k : ℂ) - (n : ℂ) by dsimp only [d]; push_cast; rfl]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I d, mul_one, sub_self, zero_div]

/-- **Polar Cauchy coefficient integral formula** for `PowerSeries.macMahonSeries ℝ`: for
`0 < r < 1` and `n : ℕ`,
`((coeff n (macMahonSeries ℝ) : ℝ) : ℂ) =
  ((r : ℂ) ^ n)⁻¹ / (2 * π) * ∫_{-π}^{π} M(r e^{iθ}) e^{-inθ} dθ`. -/
theorem coeff_macMahonSeries_eq_polar_integral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ((PowerSeries.coeff (R := ℝ) n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) =
      ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi,
          (PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
            Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  set f := PowerSeries.macMahonSeries ℝ
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    ((PowerSeries.coeff k f : ℝ) : ℂ) * (r : ℂ) ^ k *
      Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * θ)
  have hF_sum : HasSum (fun k ↦ ∫ θ in (-Real.pi)..Real.pi, F k θ)
      (∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ ‖PowerSeries.coeff k f‖ * r ^ k)
      (fun k ↦ (by fun_prop : Continuous fun θ : ℝ ↦ F k θ).aestronglyMeasurable)
      (fun k ↦ MeasureTheory.ae_of_all _ fun θ _ ↦ ?_)
      (MeasureTheory.ae_of_all _ fun _ _ ↦
        macMahonSeries_onOpenDisc.summable_norm_coeff_mul_pow (by rwa [abs_of_pos hr0]))
      intervalIntegrable_const (MeasureTheory.ae_of_all _ fun θ _ ↦ ?_)
    · dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, show ((k : ℂ) - (n : ℂ)) * Complex.I * (θ : ℂ) =
          Complex.I * (((k : ℝ) - (n : ℝ)) * θ : ℝ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    · have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ < 1 := by
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_I_mul_ofReal] using hr1
      refine ((macMahonSeries_onOpenDisc.hasSum_evalAt hnorm).mul_right
        (Complex.exp (-(n : ℂ) * Complex.I * θ))).congr_fun fun k ↦ ?_
      dsimp only [F]; rw [Algebra.smul_def, Complex.coe_algebraMap, mul_pow, ←
          Complex.exp_natCast_mul]
      rw [show Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * (θ : ℂ)) =
        Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]
      ring
  have hF_eval : ∀ k : ℕ, (if k = n then ((PowerSeries.coeff n f : ℝ) : ℂ) * (r : ℂ) ^ n *
      (2 * Real.pi : ℂ) else 0) = ∫ θ in (-Real.pi)..Real.pi, F k θ := fun k ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_sub_mul_I]
    split_ifs with hkn
    · subst hkn; rfl
    · simp
  rw [(hF_sum.congr_fun hF_eval).unique (hasSum_ite_eq n _)]
  dsimp only [f]
  field_simp [pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne'),
    mul_ne_zero (two_ne_zero (α := ℂ)) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-! ### Closed-form circle decay bound -/

private lemma summable_macMahonLog_real_term {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦
      (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) := by
  have h := (summable_macMahonLogCoeff_norm hr0 hr1).comp_injective Nat.succ_injective
  refine h.congr fun m ↦ ?_
  have hnorm : ‖macMahonLogCoeff (m + 1)‖ =
      ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [macMahonLogCoeff, Nat.succ_ne_zero, ↓reduceIte, norm_div, Complex.norm_natCast]
  simpa only [Function.comp_apply, Nat.succ_eq_add_one] using congrArg (· * r ^ (m + 1)) hnorm

private lemma re_macMahonLog_circle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (macMahonLog ((r : ℂ) * Complex.exp (Complex.I * θ))).re =
      ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_I_mul_ofReal] using hr1
  rw [macMahonLog_def, Complex.re_tsum (summable_macMahonLog_term hz)]
  refine tsum_congr fun m ↦ ?_
  have hzpow : z ^ (m + 1) =
      ((r ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
  have hcoef :
      (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) * ((r ^ (m + 1) : ℝ) : ℂ) =
      ((((((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        r ^ (m + 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hzpow, ← mul_assoc, hcoef, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma hasSum_succ_mul_pow_complex {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * w ^ (m + 1)) (w / (1 - w) ^ 2) := by
  have hmem : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hw
  have h := (Complex.hasFPowerSeriesOnBall_ofScalars_mul_add_zero 1 0).hasSum hmem
  rw [zero_add] at h
  have h1w : 1 - w ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ by rw [← heq, norm_one] at hw; exact lt_irrefl _ hw)
  have hrhs : (0 - 1 : ℂ) / (1 - w) + 1 / (1 - w) ^ 2 = w / (1 - w) ^ 2 := by
    field_simp [h1w]; ring
  rw [hrhs] at h
  have h0 : HasSum (fun n : ℕ ↦ (n : ℂ) * w ^ n) (w / (1 - w) ^ 2) :=
    h.congr_fun fun n ↦ by simp [FormalMultilinearSeries.ofScalars, mul_comm]
  rw [← hasSum_nat_add_iff' 1] at h0
  simpa using h0

private lemma norm_one_sub_mul_cexp_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)).re = 1 - r * Real.cos θ := by
    rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)).im = -(r * Real.sin θ) := by
    rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, zero_sub]
  rw [hre, him]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  linear_combination r ^ 2 * hsc - 2 * r * hhalf

private lemma tsum_succ_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) = r / (1 - r) ^ 2 := by
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  have hre := congrArg Complex.re (hasSum_succ_mul_pow_complex hrC).tsum_eq
  rw [Complex.re_tsum (hasSum_succ_mul_pow_complex hrC).summable] at hre
  have hlhs : (∑' m : ℕ, (((m + 1 : ℕ) : ℂ) * (r : ℂ) ^ (m + 1)).re) =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) := tsum_congr fun m ↦ by
    rw [show ((m + 1 : ℕ) : ℂ) * (r : ℂ) ^ (m + 1) =
      ((((m + 1 : ℕ) : ℝ) * r ^ (m + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hrhs : ((r : ℂ) / (1 - (r : ℂ)) ^ 2).re = r / (1 - r) ^ 2 := by
    rw [show (r : ℂ) / (1 - (r : ℂ)) ^ 2 = ((r / (1 - r) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  linarith

private lemma tsum_succ_mul_pow_cos_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
      (((r : ℂ) * Complex.exp (Complex.I * θ)) /
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ 2).re := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_I_mul_ofReal] using hr1
  have hre := congrArg Complex.re (hasSum_succ_mul_pow_complex hz).tsum_eq
  rw [Complex.re_tsum (hasSum_succ_mul_pow_complex hz).summable] at hre
  rw [← hre]
  refine tsum_congr fun m ↦ ?_
  have hzpow : z ^ (m + 1) =
      ((r ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
  rw [hzpow, ← mul_assoc,
    show ((m + 1 : ℕ) : ℂ) * ((r ^ (m + 1) : ℝ) : ℂ) =
      ((((m + 1 : ℕ) : ℝ) * r ^ (m + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Closed-form circle decay bound for MacMahon's generating series**: for $0 < r < 1$ and
$\theta \in \mathbb{R}$,
$\|M(r e^{i\theta})\| \le M(r) \exp\!\left(-\frac{4 r^2 \sin^2(\theta / 2)}
{(1 - r)^2 ((1 - r)^2 + 4 r \sin^2(\theta / 2))}\right)$. -/
theorem norm_evalAt_macMahonSeries_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖(PowerSeries.macMahonSeries ℝ).evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
      (PowerSeries.macMahonSeries ℝ).evalAt r *
        Real.exp (-(4 * r ^ 2 * Real.sin (θ / 2) ^ 2) /
          ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2))) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal] using hr1
  rw [evalAt_macMahonSeries_eq_exp hz, Complex.norm_exp,
    evalAt_macMahonSeries_ofReal_eq_real_exp (by rwa [abs_of_pos hr0]), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hr_re : (macMahonLog r).re =
      ∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        r ^ (m + 1) := by
    simpa [Real.cos_zero] using re_macMahonLog_circle hr0.le hr1 0
  have hz_re := re_macMahonLog_circle hr0.le hr1 θ
  have hs_r := summable_macMahonLog_real_term hr0.le hr1
  have hs_z : Summable fun m : ℕ ↦
      (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) :=
    Summable.of_norm_bounded hs_r fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hs_lin_r : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) := by
    have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm).comp_injective Nat.succ_injective
    exact h.congr fun m ↦ by simp only [Function.comp_apply, pow_one, Nat.succ_eq_add_one]
  have hs_lin_z : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) :=
    Summable.of_norm_bounded hs_lin_r fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hsub_ge :
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ)) ≤
        (macMahonLog r).re - (macMahonLog z).re := by
    rw [hr_re, hz_re, ← hs_r.tsum_sub hs_z]
    refine (hs_lin_r.sub hs_lin_z |>.congr fun m ↦ by ring).tsum_le_tsum (fun m ↦ ?_)
      (hs_r.sub hs_z)
    have hcos : 0 ≤ 1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ) := sub_nonneg.mpr (Real.cos_le_one _)
    have hsig : ((m + 1 : ℕ) : ℝ) ≤
        ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m)), ← sq]
      exact_mod_cast sq_le_sigma2 (Nat.succ_ne_zero m)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsig (pow_nonneg hr0.le (m + 1))) hcos
    linarith
  have hre_le : (z / (1 - z) ^ 2).re ≤ r / ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) := by
    calc (z / (1 - z) ^ 2).re ≤ ‖z / (1 - z) ^ 2‖ := Complex.re_le_norm _
      _ = ‖z‖ / ‖1 - z‖ ^ 2 := by rw [norm_div, norm_pow]
      _ = r / ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) := by
        rw [show ‖z‖ = r by simp [z, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_I_mul_ofReal], norm_one_sub_mul_cexp_sq]
  have hlin_sub :
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ)) =
        r / (1 - r) ^ 2 - (z / (1 - z) ^ 2).re := by
    rw [← tsum_succ_mul_pow_real hr0.le hr1, ← tsum_succ_mul_pow_cos_real hr0.le hr1 θ,
      ← hs_lin_r.tsum_sub hs_lin_z]
    exact tsum_congr fun m ↦ by ring
  have hd1 : (0 : ℝ) < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have hd2 : (0 : ℝ) < (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by positivity
  have halg : r / (1 - r) ^ 2 - r / ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) =
      (4 * r ^ 2 * Real.sin (θ / 2) ^ 2) /
        ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  rw [neg_div]
  linarith

/-! ### Geometric power sums and divisor double-sum representation -/

private lemma hasSum_pow_mul_of_sub {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q < 1) {f : ℕ → ℝ} {T : ℝ}
    (hf0 : f 0 = 0) (hs : Summable fun n ↦ f n * q ^ n)
    (hdiff : HasSum (fun n ↦ (f (n + 1) - f n) * q ^ (n + 1)) T) :
    HasSum (fun n ↦ f n * q ^ n) (T / (1 - q)) := by
  have h1 : HasSum (fun n ↦ f (n + 1) * q ^ (n + 1)) (∑' n, f n * q ^ n) := by
    have := hs.hasSum
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hf0, zero_mul, sub_zero] at this
    exact this
  have h2 : HasSum (fun n ↦ f n * q ^ (n + 1)) (q * ∑' n, f n * q ^ n) := by
    have := hs.hasSum.mul_left q
    exact this.congr_fun fun n ↦ by rw [pow_succ]; ring
  have hsub : HasSum (fun n ↦ (f (n + 1) - f n) * q ^ (n + 1))
      ((∑' n, f n * q ^ n) - q * ∑' n, f n * q ^ n) :=
    (h1.sub h2).congr_fun fun n ↦ by ring
  have hTeq : (1 - q) * ∑' n, f n * q ^ n = T := by
    linarith [hsub.unique hdiff]
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [show T / (1 - q) = ∑' n, f n * q ^ n by rw [← hTeq, mul_div_cancel_left₀ _ h1q]]
  exact hs.hasSum

private lemma summable_nat_pow_mul_geom (p : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ p * q ^ n :=
  summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_of_nonneg hq0])

private lemma hasSum_nat_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) := by
  have h0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have hd : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - (n : ℝ)) * q ^ (n + 1)) (q * (1 - q)⁻¹) :=
    h0.congr_fun fun n ↦ by push_cast; ring
  have h := hasSum_pow_mul_of_sub hq0 hq1 (f := fun n ↦ (n : ℝ)) (by simp)
    (by simpa [pow_one] using summable_nat_pow_mul_geom 1 hq0 hq1) hd
  simpa [div_eq_mul_inv, sq, mul_assoc] using h

private lemma hasSum_nat_sq_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * q ^ n) (q * (1 + q) / (1 - q) ^ 3) := by
  have h0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have h1 := (hasSum_nat_mul_geom hq0 hq1).mul_left (2 * q)
  have hd : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) * q ^ (n + 1))
      (2 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) :=
    (h1.add h0).congr_fun fun n ↦ by push_cast; ring
  have h := hasSum_pow_mul_of_sub hq0 hq1 (f := fun n ↦ (n : ℝ) ^ 2) (by simp)
    (summable_nat_pow_mul_geom 2 hq0 hq1) hd
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  convert h using 1; field_simp [h1q]; ring

private lemma hasSum_nat_cube_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 3 * q ^ n) (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) := by
  have h0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have h1 := (hasSum_nat_mul_geom hq0 hq1).mul_left (3 * q)
  have h2 := (hasSum_nat_sq_mul_geom hq0 hq1).mul_left (3 * q)
  have hd : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 3 - (n : ℝ) ^ 3) * q ^ (n + 1))
      (3 * q * (q * (1 + q) / (1 - q) ^ 3) + 3 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) :=
    ((h2.add h1).add h0).congr_fun fun n ↦ by push_cast; ring
  have h := hasSum_pow_mul_of_sub hq0 hq1 (f := fun n ↦ (n : ℝ) ^ 3) (by simp)
    (summable_nat_pow_mul_geom 3 hq0 hq1) hd
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  convert h using 1; field_simp [h1q]; ring

private lemma hasSum_nat_pow_four_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 4 * q ^ n)
      (q * (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5) := by
  have h0 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have h1 := (hasSum_nat_mul_geom hq0 hq1).mul_left (4 * q)
  have h2 := (hasSum_nat_sq_mul_geom hq0 hq1).mul_left (6 * q)
  have h3 := (hasSum_nat_cube_mul_geom hq0 hq1).mul_left (4 * q)
  have hd : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 4 - (n : ℝ) ^ 4) * q ^ (n + 1))
      (4 * q * (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) +
        6 * q * (q * (1 + q) / (1 - q) ^ 3) +
        4 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) :=
    (((h3.add h2).add h1).add h0).congr_fun fun n ↦ by push_cast; ring
  have h := hasSum_pow_mul_of_sub hq0 hq1 (f := fun n ↦ (n : ℝ) ^ 4) (by simp)
    (summable_nat_pow_mul_geom 4 hq0 hq1) hd
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  convert h using 1; field_simp [h1q]; ring

private lemma tsum_succ_pow_mul_geom {p : ℕ} (hp : 0 < p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' j : ℕ, ((j + 1 : ℝ) ^ p) * q ^ (j + 1) = ∑' n : ℕ, (n : ℝ) ^ p * q ^ n := by
  rw [(summable_nat_pow_mul_geom p hq0 hq1).tsum_eq_zero_add]
  simp [zero_pow hp.ne']

private def divisorSigmaEquiv : ℕ × ℕ ≃ Σ m : ℕ, {d : ℕ // d ∈ (m + 1).divisors} where
  toFun kj := ⟨(kj.1 + 1) * (kj.2 + 1) - 1, ⟨kj.2 + 1, by
    rw [Nat.mem_divisors]
    have hpos : 0 < (kj.1 + 1) * (kj.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [Nat.sub_add_cancel hpos]
    exact ⟨dvd_mul_left _ _, hpos.ne'⟩⟩⟩
  invFun md := ((md.1 + 1) / md.2.val - 1, md.2.val - 1)
  left_inv kj := by
    have hpos : 0 < (kj.1 + 1) * (kj.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ (Nat.succ_pos _),
      Nat.add_sub_cancel]
  right_inv md := by
    obtain ⟨m, ⟨d, hd⟩⟩ := md
    have hd_dvd : d ∣ m + 1 := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq_pos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd_dvd) hd_pos
    have hmul : ((m + 1) / d) * d = m + 1 := Nat.div_mul_cancel hd_dvd
    have hfst : ((m + 1) / d - 1 + 1) * (d - 1 + 1) - 1 = m := by
      rw [Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel hd_pos, hmul, Nat.add_sub_cancel]
    refine Sigma.ext hfst ?_
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hfst])).mpr
      (Nat.sub_add_cancel hd_pos)

private lemma tsum_sigma2_mul_pow (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) =
      ∑' k : ℕ, ((k + 1 : ℝ) ^ p) *
        ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 2)) * (r ^ (k + 1)) ^ (j + 1) := by
  let F : (Σ m : ℕ, {d : ℕ // d ∈ (m + 1).divisors}) → ℝ :=
    fun md ↦ ((md.1 + 1 : ℝ) ^ p * (md.2.val : ℝ) ^ 2) * r ^ (md.1 + 1)
  have hsum_m : ∀ m : ℕ,
      (∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩) =
        ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) := by
    intro m
    rw [tsum_fintype, Finset.sum_coe_sort (m + 1).divisors
      (fun d ↦ ((m + 1 : ℝ) ^ p * (d : ℝ) ^ 2) * r ^ (m + 1))]
    simp only [Nat.cast_sum, Nat.cast_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsumm_outer : Summable fun m : ℕ ↦ ∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩ := by
    simp_rw [hsum_m]
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_pow_mul_geom (p + 3) hr0 hr1).comp_injective Nat.succ_injective)
    have hle : ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) ≤ ((m + 1 : ℝ) ^ 3) := by
      exact_mod_cast sigma2_le_cube (m + 1)
    have h1 : ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) ≤
        ((m + 1 : ℝ) ^ p * (m + 1 : ℝ) ^ 3) * r ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (pow_nonneg hr0 _)
    simpa [pow_add] using h1
  have hsumm_sig : Summable F :=
    (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hsumm_outer⟩
  have hsumm_prod : Summable (F ∘ divisorSigmaEquiv) :=
    divisorSigmaEquiv.summable_iff.mpr hsumm_sig
  have hcomp : ∀ kj : ℕ × ℕ, F (divisorSigmaEquiv kj) =
      ((kj.1 + 1 : ℝ) ^ p) * (((kj.2 + 1 : ℝ) ^ (p + 2)) * (r ^ (kj.1 + 1)) ^ (kj.2 + 1)) := by
    intro ⟨k, j⟩
    dsimp [F, divisorSigmaEquiv]
    have hpos : 0 < (k + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos j)
    have hcast : (((k + 1) * (j + 1) - 1 : ℕ) : ℝ) + 1 = ((k + 1 : ℝ) * (j + 1 : ℝ)) := by
      exact_mod_cast Nat.sub_add_cancel hpos
    rw [Nat.sub_add_cancel hpos, ← pow_mul, hcast, mul_pow, pow_add]
    push_cast
    ring
  calc ∑' m : ℕ, ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1)
      = ∑' m : ℕ, ∑' d : {d : ℕ // d ∈ (m + 1).divisors}, F ⟨m, d⟩ :=
        tsum_congr (fun m ↦ (hsum_m m).symm)
    _ = ∑' md, F md := (hsumm_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)).symm
    _ = ∑' kj : ℕ × ℕ, F (divisorSigmaEquiv kj) := (divisorSigmaEquiv.tsum_eq F).symm
    _ = ∑' k : ℕ, ∑' j : ℕ, F (divisorSigmaEquiv (k, j)) :=
      hsumm_prod.tsum_prod' (fun k ↦ (hsumm_prod.comp_injective (Prod.mk_right_injective k)))
    _ = ∑' k : ℕ, ((k + 1 : ℝ) ^ p) *
          ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 2)) * (r ^ (k + 1)) ^ (j + 1) := by
      refine tsum_congr fun k ↦ ?_
      have hk : ∀ j : ℕ, F (divisorSigmaEquiv (k, j)) =
          ((k + 1 : ℝ) ^ p) * (((j + 1 : ℝ) ^ (p + 2)) * (r ^ (k + 1)) ^ (j + 1)) :=
        fun j ↦ hcomp (k, j)
      simp_rw [hk, tsum_mul_left]

/-! ### Derivatives of `macMahonLog` and tilted cumulant identities -/

private lemma summable_descFactorial_macMahonLogCoeff (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ (k.descFactorial n : ℝ) * ‖macMahonLogCoeff k‖ * r ^ (k - n) := by
  have hshift : Summable fun m : ℕ ↦ ((m + n : ℝ) ^ (n + 2)) * r ^ m := by
    have h := (summable_nat_pow_mul_geom (n + 2) hr0 hr1).comp_injective (add_left_injective n)
    have hpow : Summable fun m : ℕ ↦ ((m + n : ℝ) ^ (n + 2) * r ^ (m + n)) :=
      h.congr fun m ↦ by simp only [Function.comp_apply, Nat.cast_add]
    by_cases hr : r = 0
    · subst hr
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      simp [zero_pow (Finset.notMem_singleton.mp hm)]
    · have hmul := hpow.mul_right (r ^ n)⁻¹
      refine hmul.congr fun m ↦ ?_
      rw [pow_add r m n, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr), mul_one]
  rw [← summable_nat_add_iff n]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hshift
  rw [Nat.add_sub_cancel]
  have h1 : ((m + n).descFactorial n : ℝ) ≤ (m + n : ℝ) ^ n := by
    exact_mod_cast Nat.descFactorial_le_pow (m + n) n
  have h2 : ‖macMahonLogCoeff (m + n)‖ ≤ (m + n : ℝ) ^ 2 := by
    simpa [Nat.cast_add] using norm_macMahonLogCoeff_le (m + n)
  calc ((m + n).descFactorial n : ℝ) * ‖macMahonLogCoeff (m + n)‖ * r ^ m
      ≤ ((m + n : ℝ) ^ n * (m + n : ℝ) ^ 2) * r ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
          (pow_nonneg hr0 m)
    _ = (m + n : ℝ) ^ (n + 2) * r ^ m := by rw [pow_add]

private lemma deriv_macMahonLog_eq {z : ℂ} (hz : ‖z‖ < 1) :
    deriv macMahonLog z =
      ∑' m : ℕ, ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) * z ^ m := by
  have hzball : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hz
  have h1 := hasFPowerSeriesOnBall_macMahonLog.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := z) hzball 1
  rw [iteratedDeriv_one] at h1
  have hs : Summable fun k : ℕ ↦ (k.descFactorial 1 : ℂ) * macMahonLogCoeff k * z ^ (k - 1) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_descFactorial_macMahonLogCoeff 1 (norm_nonneg z) hz
  rw [← hs.sum_add_tsum_nat_add 1] at h1
  rw [h1, Finset.sum_range_one]
  simp only [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < 1), Nat.cast_zero, zero_mul,
    zero_add, Nat.descFactorial_one, Nat.add_sub_cancel]
  refine tsum_congr fun m ↦ ?_
  simp only [macMahonLogCoeff, Nat.succ_ne_zero, ↓reduceIte]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [mul_div_cancel₀ _ hm1]

private lemma deriv_deriv_macMahonLog_eq {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (deriv macMahonLog) z =
      ∑' m : ℕ, (((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d ^ 2 : ℕ) : ℂ)) * z ^ m := by
  have hzball : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hz
  have h2 := hasFPowerSeriesOnBall_macMahonLog.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := z) hzball 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hs : Summable fun k : ℕ ↦ (k.descFactorial 2 : ℂ) * macMahonLogCoeff k * z ^ (k - 2) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_descFactorial_macMahonLogCoeff 2 (norm_nonneg z) hz
  rw [← hs.sum_add_tsum_nat_add 2] at h2
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < 2),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 1 < 2), Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun m ↦ ?_
  simp only [Nat.add_sub_cancel, macMahonLogCoeff, Nat.succ_ne_zero, ↓reduceIte]
  rw [show (m + 2).descFactorial 2 = (m + 2) * (m + 1) by simp [Nat.descFactorial_succ, mul_comm]]
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
  push_cast at hm2 ⊢
  field_simp [hm2]

/-- The tilted mean $a(r) = r L'(r)$ of MacMahon's generating series at real `r`. -/
noncomputable def macMahonMean (r : ℝ) : ℝ :=
  r * (deriv macMahonLog r).re

/-- Definitional expansion of `PlanePartition.macMahonMean`. -/
theorem macMahonMean_def (r : ℝ) :
    macMahonMean r = r * (deriv macMahonLog r).re := by rfl

/-- `PlanePartition.macMahonMean` vanishes at `0`. -/
@[simp]
theorem macMahonMean_zero : macMahonMean 0 = 0 := by
  simp [macMahonMean_def]

/-- The tilted variance $b(r) = r L'(r) + r^2 L''(r)$ of MacMahon's generating series at real
`r`. -/
noncomputable def macMahonVar (r : ℝ) : ℝ :=
  r * (deriv macMahonLog r).re + r ^ 2 * (iteratedDeriv 2 macMahonLog r).re

/-- Definitional expansion of `PlanePartition.macMahonVar`. -/
theorem macMahonVar_def (r : ℝ) :
    macMahonVar r = r * (deriv macMahonLog r).re + r ^ 2 * (iteratedDeriv 2 macMahonLog r).re := by
  rfl

/-- `PlanePartition.macMahonVar` vanishes at `0`. -/
@[simp]
theorem macMahonVar_zero : macMahonVar 0 = 0 := by
  simp [macMahonVar_def]

/-- Closed-form series representation for `PlanePartition.macMahonMean`. -/
theorem macMahonMean_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    macMahonMean r =
      ∑' k : ℕ, r ^ (k + 1) * (1 + r ^ (k + 1)) / (1 - r ^ (k + 1)) ^ 3 := by
  have hrC : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  rw [macMahonMean_def, deriv_macMahonLog_eq hrC]
  have hsC : Summable fun m : ℕ ↦ ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) * (r : ℂ) ^ m := by
    refine Summable.of_norm ?_
    have h := summable_descFactorial_macMahonLogCoeff 1 hr0 hr1
    rw [← summable_nat_add_iff 1] at h
    refine h.congr fun m ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    simp only [Nat.descFactorial_one, Nat.add_sub_cancel, macMahonLogCoeff, Nat.succ_ne_zero,
      ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    rw [mul_div_cancel₀ _ hm1]
  rw [Complex.re_tsum hsC, ← tsum_mul_left]
  have hstep :
      (∑' m : ℕ, r * (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) * (r : ℂ) ^ m).re) =
        ∑' m : ℕ, ((m + 1 : ℝ) ^ 0 * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) :=
    tsum_congr fun m ↦ by
      rw [show ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) * (r : ℂ) ^ m =
        ((((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ m : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re, pow_zero, one_mul, pow_succ]
      ring
  rw [hstep, tsum_sigma2_mul_pow 0 hr0 hr1]
  refine tsum_congr fun k ↦ ?_
  have hq0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
  have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
  rw [pow_zero, one_mul, zero_add, tsum_succ_pow_mul_geom (by norm_num) hq0 hq1,
    (hasSum_nat_sq_mul_geom hq0 hq1).tsum_eq]

/-- Closed-form series representation for `PlanePartition.macMahonVar`. -/
theorem macMahonVar_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    macMahonVar r =
      ∑' k : ℕ, ((k + 1 : ℝ)) *
        (r ^ (k + 1) * (1 + 4 * r ^ (k + 1) + r ^ (2 * (k + 1))) / (1 - r ^ (k + 1)) ^ 4) := by
  have hrC : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  rw [macMahonVar_def, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_macMahonLog_eq hrC, deriv_deriv_macMahonLog_eq hrC]
  have hs1C : Summable fun m : ℕ ↦ ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) * (r : ℂ) ^ m := by
    refine Summable.of_norm ?_
    have h := summable_descFactorial_macMahonLogCoeff 1 hr0 hr1
    rw [← summable_nat_add_iff 1] at h
    refine h.congr fun m ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    simp only [Nat.descFactorial_one, Nat.add_sub_cancel, macMahonLogCoeff, Nat.succ_ne_zero,
      ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    rw [mul_div_cancel₀ _ hm1]
  have hs2C : Summable fun m : ℕ ↦
      (((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d ^ 2 : ℕ) : ℂ)) * (r : ℂ) ^ m := by
    refine Summable.of_norm ?_
    have h := summable_descFactorial_macMahonLogCoeff 2 hr0 hr1
    rw [← summable_nat_add_iff 2] at h
    refine h.congr fun m ↦ ?_
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    simp only [Nat.add_sub_cancel, macMahonLogCoeff, Nat.succ_ne_zero, ↓reduceIte, norm_mul,
      norm_div, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    rw [show (m + 2).descFactorial 2 = (m + 2) * (m + 1) by simp [Nat.descFactorial_succ, mul_comm]]
    push_cast at hm2 ⊢
    field_simp [hm2]
  rw [Complex.re_tsum hs1C, Complex.re_tsum hs2C, ← tsum_mul_left, ← tsum_mul_left]
  have hs1R : Summable fun m : ℕ ↦ ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ (m + 1) := by
    refine ((summable_nat_pow_mul_geom 3 hr0 hr1).comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun m ↦ ?_)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
    exact_mod_cast sigma2_le_cube (m + 1)
  have hs2R : Summable fun m : ℕ ↦
      (m : ℝ) * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ (m + 1) := by
    refine ((summable_nat_pow_mul_geom 4 hr0 hr1).comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun m ↦ ?_)
    have hsig : ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) ≤ (m + 1 : ℝ) ^ 3 := by
      exact_mod_cast sigma2_le_cube (m + 1)
    have hmle : (m : ℝ) ≤ (m + 1 : ℝ) := by linarith
    have hmul := mul_le_mul hmle hsig (by positivity) (by positivity)
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ']
      using mul_le_mul_of_nonneg_right hmul (pow_nonneg hr0 (m + 1))
  have h1eq : (∑' m : ℕ, r * (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) * (r : ℂ) ^ m).re) =
      ∑' m : ℕ, ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ (m + 1) :=
    tsum_congr fun m ↦ by
      rw [show ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℂ) * (r : ℂ) ^ m =
        ((((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ m : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re, pow_succ]; ring
  have h2eq :
      (∑' m : ℕ, r ^ 2 *
        ((((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d ^ 2 : ℕ) : ℂ)) * (r : ℂ) ^ m).re) =
        ∑' m : ℕ, (m : ℝ) * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ (m + 1) := by
    rw [hs2R.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [show (((m + 1 : ℕ) : ℂ) * ((∑ d ∈ (m + 2).divisors, d ^ 2 : ℕ) : ℂ)) * (r : ℂ) ^ m =
      ((((m + 1 : ℕ) : ℝ) * ((∑ d ∈ (m + 2).divisors, d ^ 2 : ℕ) : ℝ) * r ^ m : ℝ) : ℂ)
      by push_cast; rfl, Complex.ofReal_re]
    push_cast; rw [pow_succ, pow_succ]; ring
  rw [h1eq, h2eq, ← hs1R.tsum_add hs2R]
  have hcomb :
      (∑' m : ℕ, (((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ (m + 1) +
        (m : ℝ) * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) * r ^ (m + 1))) =
        ∑' m : ℕ, ((m + 1 : ℝ) ^ 1 * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) :=
    tsum_congr fun m ↦ by ring
  rw [hcomb, tsum_sigma2_mul_pow 1 hr0 hr1]
  refine tsum_congr fun k ↦ ?_
  have hq0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
  have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
  rw [pow_one, tsum_succ_pow_mul_geom (by norm_num) hq0 hq1,
    (hasSum_nat_cube_mul_geom hq0 hq1).tsum_eq, ← pow_mul, mul_comm (k + 1) 2]

/-- Strict positivity of `PlanePartition.macMahonVar` on `(0, 1)`. -/
theorem macMahonVar_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < macMahonVar r := by
  rw [macMahonVar_eq hr0.le hr1]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hs_dom : Summable fun k : ℕ ↦ ((k + 1 : ℝ) * (6 / (1 - r) ^ 4)) * r ^ (k + 1) := by
    have h := ((summable_nat_pow_mul_geom 1 hr0.le hr1).comp_injective Nat.succ_injective).mul_left
      (6 / (1 - r) ^ 4)
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, pow_one, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring
  have hs : Summable fun k : ℕ ↦ (k + 1 : ℝ) *
      (r ^ (k + 1) * (1 + 4 * r ^ (k + 1) + r ^ (2 * (k + 1))) / (1 - r ^ (k + 1)) ^ 4) := by
    refine hs_dom.of_nonneg_of_le (fun k ↦ by
      have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
      have hden : 0 < 1 - r ^ (k + 1) := sub_pos.mpr hq1
      positivity) (fun k ↦ ?_)
    have hq0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0.le _
    have hq1 : r ^ (k + 1) ≤ r := pow_le_of_le_one hr0.le hr1.le (Nat.succ_ne_zero k)
    have hq2 : r ^ (2 * (k + 1)) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hden : (1 - r) ^ 4 ≤ (1 - r ^ (k + 1)) ^ 4 := pow_le_pow_left₀ h1r.le (by linarith) 4
    have hnum : 1 + 4 * r ^ (k + 1) + r ^ (2 * (k + 1)) ≤ 6 := by linarith
    have hdiv : r ^ (k + 1) * (1 + 4 * r ^ (k + 1) + r ^ (2 * (k + 1))) /
        (1 - r ^ (k + 1)) ^ 4 ≤ (6 / (1 - r) ^ 4) * r ^ (k + 1) := by
      calc r ^ (k + 1) * (1 + 4 * r ^ (k + 1) + r ^ (2 * (k + 1))) / (1 - r ^ (k + 1)) ^ 4
          ≤ (r ^ (k + 1) * 6) / (1 - r) ^ 4 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hq0) (pow_pos h1r 4) hden
        _ = (6 / (1 - r) ^ 4) * r ^ (k + 1) := by ring
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)
  have h01 : 0 < 1 - r ^ (0 + 1) := by simpa using h1r
  have h0 : 0 < ((0 : ℕ) + 1 : ℝ) *
      (r ^ (0 + 1) * (1 + 4 * r ^ (0 + 1) + r ^ (2 * (0 + 1))) / (1 - r ^ (0 + 1)) ^ 4) := by
    positivity
  exact h0.trans_le (hs.le_tsum 0 fun k _ ↦ by
    have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
    have hden : 0 < 1 - r ^ (k + 1) := sub_pos.mpr hq1
    positivity)

private lemma im_iteratedDeriv_macMahonLog_ofReal (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    (iteratedDeriv k macMahonLog x).im = 0 := by
  induction k generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using im_macMahonLog_ofReal hx
  | succ k ih =>
    have hxball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv k macMahonLog) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (analyticOnNhd_macMahonLog.iterated_deriv k (x : ℂ) hxball).differentiableAt
    rw [iteratedDeriv_succ]
    have hd : HasDerivAt (fun t : ℝ ↦ (iteratedDeriv k macMahonLog t).im)
        (deriv (iteratedDeriv k macMahonLog) x).im x := by
      simpa only [Function.comp_def, Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt.comp_ofReal
    have hIoo : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
    exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hIoo.1 hIoo.2) fun _ ht ↦ ih (abs_lt.mpr ht)))

private lemma circle_derivs_macMahonLog {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let z : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (Complex.I * t)
    let ψ : ℝ → ℂ := fun t ↦ macMahonLog (z t)
    (∀ t, HasDerivAt ψ (Complex.I * z t * deriv macMahonLog (z t)) t) ∧
    (∀ t, HasDerivAt (deriv ψ)
      (-(z t * deriv macMahonLog (z t)) - z t ^ 2 * deriv (deriv macMahonLog) (z t)) t) ∧
    (∀ t, HasDerivAt (iteratedDeriv 2 ψ) (-Complex.I * (z t * deriv macMahonLog (z t) +
      3 * z t ^ 2 * deriv (deriv macMahonLog) (z t) +
      z t ^ 3 * iteratedDeriv 3 macMahonLog (z t))) t) := by
  intro z ψ
  have hzC : ∀ w : ℂ, HasDerivAt (fun s : ℂ ↦ (r : ℂ) * Complex.exp (Complex.I * s))
      (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * w))) w := fun w ↦ by
    simpa only [Function.comp_def, mul_one, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp (Complex.I * w)).comp w
        ((hasDerivAt_id' w).const_mul Complex.I)).const_mul (r : ℂ)
  have hmem : ∀ t : ℝ, z t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
    simpa [z, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal] using hr1
  have hcomp : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (z s)) (Complex.I * z t * deriv g (z t)) t :=
    fun {g} hg t ↦ (by simpa only [Function.comp_def, mul_comm] using
      (hg _ (hmem t)).differentiableAt.hasDerivAt.comp (t : ℂ) (hzC t) :
      HasDerivAt (fun w : ℂ ↦ g ((r : ℂ) * Complex.exp (Complex.I * w))) _ (t : ℂ)).comp_ofReal
  have h2 : ∀ t, HasDerivAt (deriv ψ)
      (-(z t * deriv macMahonLog (z t)) - z t ^ 2 * deriv (deriv macMahonLog) (z t)) t :=
    fun t ↦ by
      rw [show deriv ψ = fun s ↦ Complex.I * z s * deriv macMahonLog (z s) from
        funext fun s ↦ (hcomp analyticOnNhd_macMahonLog s).deriv]
      convert (((hzC t).comp_ofReal.const_mul Complex.I).mul
        (hcomp analyticOnNhd_macMahonLog.deriv t)) using 1
      linear_combination
        -(z t * deriv macMahonLog (z t) + z t ^ 2 * deriv (deriv macMahonLog) (z t)) *
          Complex.I_sq
  refine ⟨hcomp analyticOnNhd_macMahonLog, h2, fun t ↦ ?_⟩
  rw [show iteratedDeriv 2 ψ = fun s ↦
      -(z s * deriv macMahonLog (z s)) - z s ^ 2 * deriv (deriv macMahonLog) (z s) from
    funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h2 s).deriv]
  convert (((hzC t).comp_ofReal.mul (hcomp analyticOnNhd_macMahonLog.deriv t)).neg.sub
    (((hzC t).comp_ofReal.pow 2).mul (hcomp analyticOnNhd_macMahonLog.deriv.deriv t))) using 1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.pow_apply, Nat.cast_ofNat]; ring

/-- First circle derivative of `PlanePartition.macMahonLog` at `t = 0`. -/
theorem deriv_macMahonLog_circle_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    deriv (fun t : ℝ ↦ macMahonLog ((r : ℂ) * Complex.exp (Complex.I * t))) 0 =
      Complex.I * (macMahonMean r : ℂ) := by
  have hd1 := (circle_derivs_macMahonLog hr0 hr1).1 0
  have him1 : (deriv macMahonLog r).im = 0 := by
    rw [← iteratedDeriv_one]
    exact im_iteratedDeriv_macMahonLog_ofReal 1 (by rwa [abs_of_nonneg hr0])
  have hd1C : deriv macMahonLog r = (((deriv macMahonLog r).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [him1])
  rw [hd1.deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hd1C, macMahonMean_def]
  push_cast
  ring

/-- Second circle derivative of `PlanePartition.macMahonLog` at `t = 0`. -/
theorem iteratedDeriv_two_macMahonLog_circle_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    iteratedDeriv 2 (fun t : ℝ ↦ macMahonLog ((r : ℂ) * Complex.exp (Complex.I * t))) 0 =
      -(macMahonVar r : ℂ) := by
  have hd2 := (circle_derivs_macMahonLog hr0 hr1).2.1 0
  have hrabs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have him1 : (deriv macMahonLog r).im = 0 := by
    rw [← iteratedDeriv_one]
    exact im_iteratedDeriv_macMahonLog_ofReal 1 hrabs
  have him2 : (deriv (deriv macMahonLog) r).im = 0 := by
    rw [show deriv (deriv macMahonLog) r = iteratedDeriv 2 macMahonLog r by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact im_iteratedDeriv_macMahonLog_ofReal 2 hrabs
  have hd1C : deriv macMahonLog r = (((deriv macMahonLog r).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [him1])
  have hd2C : deriv (deriv macMahonLog) r = (((deriv (deriv macMahonLog) r).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [him2])
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hd1C, hd2C, macMahonVar_def, iteratedDeriv_succ, iteratedDeriv_one]
  push_cast
  ring

/-- The radius of convergence of `PowerSeries.macMahonSeries ℝ` is at least `1`. -/
theorem one_le_radius_macMahonSeries : (1 : ℝ≥0∞) ≤ (PowerSeries.macMahonSeries ℝ).radius := by
  refine one_le_radius_of_forall_lt fun r hr1 ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hpos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    have hres := (PowerSeries.onOpenDisc_iff.mp macMahonSeries_onOpenDisc) r hpos hr1
    simpa [Real.eNorm_eq_ofReal r.coe_nonneg] using PowerSeries.le_radius_of_isRestricted hres

private lemma exp_neg_div_one_sub_pow_le {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 0 < m) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ m ≤ (m : ℝ) ^ m / u ^ m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have h2 : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) * (1 - Real.exp (-u)) := by
    have ha : u / (m : ℝ) + 1 ≤ Real.exp (u / (m : ℝ)) := Real.add_one_le_exp (u / (m : ℝ))
    have hb : Real.exp (u / (m : ℝ) + (-u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [div_le_self hu.le hm1]
    rw [mul_sub, mul_one, ← Real.exp_add]
    linarith
  have hpow : (u / (m : ℝ)) ^ m ≤ (Real.exp (u / (m : ℝ)) * (1 - Real.exp (-u))) ^ m :=
    pow_le_pow_left₀ (by positivity) h2 m
  rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hmR.ne',
    div_le_iff₀ (pow_pos hmR m)] at hpow
  rw [div_le_div_iff₀ (pow_pos h1 m) (pow_pos hu m)]
  calc Real.exp (-u) * u ^ m
      ≤ Real.exp (-u) * (Real.exp u * (1 - Real.exp (-u)) ^ m * (m : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-u)).le
    _ = (m : ℝ) ^ m * (1 - Real.exp (-u)) ^ m := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        ring

private lemma tsum_sigma2_mul_pow_le {p : ℕ} (hp : p ≤ 2) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' m : ℕ, ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) ≤
      75000 * (riemannZeta 3).re / (1 - r) ^ (p + 3) := by
  set d : ℝ := -Real.log r
  have hd0 : 0 < d := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hdr : r = Real.exp (-d) := by simp [d, Real.exp_log hr0]
  have h1r_le : 1 - r ≤ d := by
    have := Real.add_one_le_exp (-d); rw [← hdr] at this; linarith
  have hterm : ∀ k : ℕ,
      ((k + 1 : ℝ) ^ p) *
        ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 2)) * (r ^ (k + 1)) ^ (j + 1) ≤
        (75000 / d ^ (p + 3)) * ((k + 1 : ℝ) ^ 3)⁻¹ := by
    intro k
    have hq0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0.le _
    have hq1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
    set u : ℝ := (k + 1 : ℝ) * d
    have hu0 : 0 < u := by positivity
    have hq_eq : r ^ (k + 1) = Real.exp (-u) := by
      rw [hdr, ← Real.exp_natCast_mul]; congr 1; simp only [u]; push_cast; ring
    rw [tsum_succ_pow_mul_geom (by omega) hq0 hq1]
    have hinner : ∑' n : ℕ, (n : ℝ) ^ (p + 2) * (r ^ (k + 1)) ^ n ≤
        75000 / u ^ (p + 3) := by
      interval_cases p
      · rw [(hasSum_nat_sq_mul_geom hq0 hq1).tsum_eq, hq_eq]
        have hbase := exp_neg_div_one_sub_pow_le hu0 (m := 3) (by norm_num)
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3
            = (1 + Real.exp (-u)) * (Real.exp (-u) / (1 - Real.exp (-u)) ^ 3) := by ring
          _ ≤ 2 * ((3 : ℝ) ^ 3 / u ^ 3) :=
              mul_le_mul (by linarith) hbase (by positivity) (by norm_num)
          _ ≤ 75000 / u ^ 3 := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · rw [(hasSum_nat_cube_mul_geom hq0 hq1).tsum_eq, hq_eq]
        have hbase := exp_neg_div_one_sub_pow_le hu0 (m := 4) (by norm_num)
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hsq : Real.exp (-u) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-u)]
        calc Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) /
              (1 - Real.exp (-u)) ^ 4
            = (1 + 4 * Real.exp (-u) + Real.exp (-u) ^ 2) *
                (Real.exp (-u) / (1 - Real.exp (-u)) ^ 4) := by ring
          _ ≤ 6 * ((4 : ℝ) ^ 4 / u ^ 4) :=
              mul_le_mul (by linarith) hbase (by positivity) (by norm_num)
          _ ≤ 75000 / u ^ 4 := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · rw [(hasSum_nat_pow_four_mul_geom hq0 hq1).tsum_eq, hq_eq]
        have hbase := exp_neg_div_one_sub_pow_le hu0 (m := 5) (by norm_num)
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hsq : Real.exp (-u) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-u)]
        have hcu : Real.exp (-u) ^ 3 ≤ 1 := by nlinarith [Real.exp_pos (-u)]
        calc Real.exp (-u) *
              (1 + 11 * Real.exp (-u) + 11 * Real.exp (-u) ^ 2 + Real.exp (-u) ^ 3) /
                (1 - Real.exp (-u)) ^ 5
            = (1 + 11 * Real.exp (-u) + 11 * Real.exp (-u) ^ 2 + Real.exp (-u) ^ 3) *
                (Real.exp (-u) / (1 - Real.exp (-u)) ^ 5) := by ring
          _ ≤ 24 * ((5 : ℝ) ^ 5 / u ^ 5) :=
              mul_le_mul (by linarith) hbase (by positivity) (by norm_num)
          _ = 75000 / u ^ 5 := by ring
    calc ((k + 1 : ℝ) ^ p) * ∑' n : ℕ, (n : ℝ) ^ (p + 2) * (r ^ (k + 1)) ^ n
        ≤ ((k + 1 : ℝ) ^ p) * (75000 / u ^ (p + 3)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (75000 / d ^ (p + 3)) * ((k + 1 : ℝ) ^ 3)⁻¹ := by
          simp only [u, mul_pow, pow_add]
          have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hk1, hd0.ne']
  have hs_rhs : Summable fun k : ℕ ↦ (75000 / d ^ (p + 3)) * ((k + 1 : ℝ) ^ 3)⁻¹ :=
    summable_inv_nat_add_one_cube.mul_left _
  have hs_lhs : Summable fun k : ℕ ↦
      ((k + 1 : ℝ) ^ p) * ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 2)) * (r ^ (k + 1)) ^ (j + 1) :=
    hs_rhs.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
      (tsum_nonneg fun j ↦ by positivity)) hterm
  rw [tsum_sigma2_mul_pow p hr0.le hr1]
  calc ∑' k : ℕ, ((k + 1 : ℝ) ^ p) *
          ∑' j : ℕ, ((j + 1 : ℝ) ^ (p + 2)) * (r ^ (k + 1)) ^ (j + 1)
      ≤ ∑' k : ℕ, (75000 / d ^ (p + 3)) * ((k + 1 : ℝ) ^ 3)⁻¹ :=
        hs_lhs.tsum_le_tsum hterm hs_rhs
    _ = 75000 * (riemannZeta 3).re / d ^ (p + 3) := by
        rw [tsum_mul_left, ← re_riemannZeta_three_eq_tsum]; ring
    _ ≤ 75000 * (riemannZeta 3).re / (1 - r) ^ (p + 3) :=
        div_le_div_of_nonneg_left (by positivity [re_riemannZeta_three_pos])
          (pow_pos (sub_pos.mpr hr1) _) (pow_le_pow_left₀ (sub_pos.mpr hr1).le h1r_le _)

private lemma mul_norm_iteratedDeriv_macMahonLog_le {p : ℕ} (hp : p ≤ 2) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hznorm : ‖z‖ = r) :
    r ^ (p + 1) * ‖iteratedDeriv (p + 1) macMahonLog z‖ ≤
      75000 * (riemannZeta 3).re / (1 - r) ^ (p + 3) := by
  have hz : ‖z‖ < 1 := hznorm ▸ hr1
  have hzball : ‖z‖ₑ < 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hz
  rw [hasFPowerSeriesOnBall_macMahonLog.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := z) hzball (p + 1)]
  have hs_norm : Summable fun k : ℕ ↦
      ‖(k.descFactorial (p + 1) : ℂ) * macMahonLogCoeff k * z ^ (k - (p + 1))‖ := by
    simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
      summable_descFactorial_macMahonLogCoeff (p + 1) (norm_nonneg z) hz
  have hle := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs_norm)
    (pow_nonneg hr0.le (p + 1))
  rw [← tsum_mul_left, (hs_norm.mul_left _).tsum_eq_zero_add] at hle
  have hzero : r ^ (p + 1) * ‖((0 : ℕ).descFactorial (p + 1) : ℂ) * macMahonLogCoeff 0 *
      z ^ (0 - (p + 1))‖ = 0 := by
    simp
  rw [hzero, zero_add] at hle
  have hsum_sig : Summable fun m : ℕ ↦
      ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) := by
    refine ((summable_nat_pow_mul_geom (p + 3) hr0.le hr1).comp_injective
      Nat.succ_injective).of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    have hle_sig : ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) ≤ (m + 1 : ℝ) ^ 3 := by
      exact_mod_cast sigma2_le_cube (m + 1)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle_sig (pow_nonneg (by positivity : (0 : ℝ) ≤ m + 1) p))
      (pow_nonneg hr0.le (m + 1))
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_add]
      using hmul
  have hs_shift : Summable fun m : ℕ ↦
      r ^ (p + 1) * ‖((m + 1).descFactorial (p + 1) : ℂ) * macMahonLogCoeff (m + 1) *
        z ^ ((m + 1) - (p + 1))‖ :=
    (hs_norm.comp_injective Nat.succ_injective).mul_left _
  have hterm : ∀ m : ℕ,
      r ^ (p + 1) * ‖((m + 1).descFactorial (p + 1) : ℂ) * macMahonLogCoeff (m + 1) *
        z ^ ((m + 1) - (p + 1))‖ ≤
      ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) := by
    intro m
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hznorm]
    by_cases hm : m < p
    · have h0 : (m + 1).descFactorial (p + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp only [h0, Nat.cast_zero, zero_mul, mul_zero]; positivity
    · have hpm : p + 1 ≤ m + 1 := by omega
      have hdesc : ((m + 1).descFactorial (p + 1) : ℝ) * ‖macMahonLogCoeff (m + 1)‖ =
          (m.descFactorial p : ℝ) * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ) := by
        simp only [macMahonLogCoeff, Nat.succ_ne_zero, ↓reduceIte, norm_div, Complex.norm_natCast]
        rw [Nat.succ_descFactorial_succ]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        push_cast; field_simp [hm1]
      have hpow : r ^ (p + 1) * r ^ (m + 1 - (p + 1)) = r ^ (m + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hpm]
      have hdesc_le : (m.descFactorial p : ℝ) ≤ (m + 1 : ℝ) ^ p := by
        exact_mod_cast (m.descFactorial_le_pow p).trans (Nat.pow_le_pow_left (Nat.le_succ m) p)
      calc r ^ (p + 1) * (((m + 1).descFactorial (p + 1) : ℝ) *
            ‖macMahonLogCoeff (m + 1)‖ * r ^ (m + 1 - (p + 1)))
          = (((m + 1).descFactorial (p + 1) : ℝ) * ‖macMahonLogCoeff (m + 1)‖) *
              (r ^ (p + 1) * r ^ (m + 1 - (p + 1))) := by ring
        _ = ((m.descFactorial p : ℝ) * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) *
              r ^ (m + 1) := by rw [hdesc, hpow]
        _ ≤ ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) := by
            gcongr
  have hts : (∑' m : ℕ, r ^ (p + 1) * ‖((m + 1).descFactorial (p + 1) : ℂ) *
      macMahonLogCoeff (m + 1) * z ^ ((m + 1) - (p + 1))‖) ≤
      ∑' m : ℕ, ((m + 1 : ℝ) ^ p * ((∑ d ∈ (m + 1).divisors, d ^ 2 : ℕ) : ℝ)) * r ^ (m + 1) :=
    hs_shift.tsum_le_tsum hterm hsum_sig
  exact (hle.trans hts).trans (tsum_sigma2_mul_pow_le hp hr0 hr1)

/-- **Uniform third-derivative bound along circles for `PlanePartition.macMahonLog`**: for
$0 < r < 1$ and $\theta \in \mathbb{R}$,
$\left\|\frac{d^3}{dt^3}\big|_{t = \theta} \mathrm{macMahonLog}(r e^{it})\right\| \le
375000 \, \zeta(3) / (1 - r)^5$. -/
theorem norm_iteratedDeriv_three_macMahonLog_circle_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (θ : ℝ) :
    ‖iteratedDeriv 3 (fun t : ℝ ↦ macMahonLog ((r : ℂ) * Complex.exp (Complex.I * t))) θ‖ ≤
      375000 * (riemannZeta 3).re / (1 - r) ^ 5 := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hznorm : ‖z‖ = r := by
    simp [z, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_I_mul_ofReal]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r1 : 1 - r ≤ 1 := by linarith
  have hd1 : r * ‖deriv macMahonLog z‖ ≤ 75000 * (riemannZeta 3).re / (1 - r) ^ 5 := by
    have h0 := mul_norm_iteratedDeriv_macMahonLog_le (p := 0) (by norm_num) hr0 hr1 hznorm
    rw [zero_add, pow_one, iteratedDeriv_one] at h0
    refine h0.trans (div_le_div_of_nonneg_left (by positivity [re_riemannZeta_three_pos])
      (pow_pos h1r 5) (pow_le_pow_of_le_one h1r.le h1r1 (by norm_num)))
  have hd2 : r ^ 2 * ‖deriv (deriv macMahonLog) z‖ ≤ 75000 * (riemannZeta 3).re / (1 - r) ^ 5 := by
    have h1 := mul_norm_iteratedDeriv_macMahonLog_le (p := 1) (by norm_num) hr0 hr1 hznorm
    rw [show 1 + 1 = 2 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h1
    refine h1.trans (div_le_div_of_nonneg_left (by positivity [re_riemannZeta_three_pos])
      (pow_pos h1r 5) (pow_le_pow_of_le_one h1r.le h1r1 (by norm_num)))
  have hd3 : r ^ 3 * ‖iteratedDeriv 3 macMahonLog z‖ ≤
      75000 * (riemannZeta 3).re / (1 - r) ^ 5 := by
    simpa using mul_norm_iteratedDeriv_macMahonLog_le (p := 2) le_rfl hr0 hr1 hznorm
  have hbase :
      ‖iteratedDeriv 3 (fun t : ℝ ↦ macMahonLog ((r : ℂ) * Complex.exp (Complex.I * t))) θ‖ ≤
        r * ‖deriv macMahonLog z‖ + 3 * r ^ 2 * ‖deriv (deriv macMahonLog) z‖ +
          r ^ 3 * ‖iteratedDeriv 3 macMahonLog z‖ := by
    rw [iteratedDeriv_succ, ((circle_derivs_macMahonLog hr0.le hr1).2.2 θ).deriv,
      norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq ?_
    simp only [z, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Complex.norm_exp_I_mul_ofReal, mul_one]
  calc ‖iteratedDeriv 3 (fun t : ℝ ↦ macMahonLog ((r : ℂ) * Complex.exp (Complex.I * t))) θ‖
      ≤ r * ‖deriv macMahonLog z‖ + 3 * r ^ 2 * ‖deriv (deriv macMahonLog) z‖ +
          r ^ 3 * ‖iteratedDeriv 3 macMahonLog z‖ := hbase
    _ ≤ 75000 * (riemannZeta 3).re / (1 - r) ^ 5 +
          3 * (75000 * (riemannZeta 3).re / (1 - r) ^ 5) +
          75000 * (riemannZeta 3).re / (1 - r) ^ 5 := by
        rw [mul_assoc 3]; linarith
    _ = 375000 * (riemannZeta 3).re / (1 - r) ^ 5 := by ring

end PlanePartition
