module

public import PaperLib.NumberTheory.ZetaValue.AperyNumbers.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Apéry Generating Series, Picard–Fuchs Equation, Modular Pullback, and the Chan–Zudilin Series

This module develops the analytic and modular theory of $F_A(z) = \sum_{n=0}^\infty A_n z^n$:

1. **Analyticity and Picard–Fuchs ODE**: convergence and real analyticity on $(-1/34, 1/34)$,
   termwise Euler differentiation, and
   $$(1 - 34 z + z^2) \theta^3 F_A
     = (51 z - 3 z^2) \theta^2 F_A + (27 z - 3 z^2) \theta F_A + (5 z - z^2) F_A.$$
2. **Modular pullback identity**: on $(-1/64, 1/16)$, $F_A(\mathrm{aperyModT}(u))$ and
   $\frac{(2 + u)(1 + u)^2}{2(1 + 2u)^2} \, {}_2F_1(\frac{1}{2}, \frac{1}{2}; 1;
   \frac{u(2+u)^3}{(1+2u)^3})^2$ satisfy the same third-order regular-singular Euler ODE with
   value $1$ at $0$, giving both the hypergeometric pullback and its complete elliptic integral
   form on $0 \le u < 1/16$.
3. **Chan–Zudilin Ramanujan–Sato $1/\pi$ series**: Landen's transformation and Legendre's relation
   at $k_2 = \sqrt{2} - 1$ combined with differentiation at
   $u_0 = \frac{(4 - 3\sqrt{2})(5 - 3\sqrt{3})}{2}$ prove
   $$\sum_{n=0}^\infty A_n (8n + 4 - \sqrt{6}) (5 - 2\sqrt{6})^{2n+1} = \frac{1}{\pi \sqrt{2}}.$$

## Main definitions

- `PaperLib.Real.aperyGeneratingSeries`: the Apéry generating power series
  $F_A(z) = \sum_{n=0}^\infty A_n z^n$.
- `PaperLib.Real.aperyModT`: the genus-$0$ modular rational substitution
  $z(u) = \frac{u(1 - u)^2}{(2 + u)(1 + u)^2 (1 + 2u)}$.

## Main results

- `PaperLib.Real.aperyGeneratingSeries_def`, `PaperLib.Real.aperyGeneratingSeries_zero`,
  `PaperLib.Real.summable_aperyNumber_mul_pow`, `PaperLib.Real.summable_mul_aperyNumber_mul_pow`,
  `PaperLib.Real.analyticOnNhd_aperyGeneratingSeries`,
  `PaperLib.Real.mul_deriv_aperyGeneratingSeries`, `PaperLib.Real.aperyGeneratingSeries_ode`.
- `PaperLib.Real.aperyModT_def`, `PaperLib.Real.aperyModT_zero`,
  `PaperLib.Real.aperyGeneratingSeries_aperyModT`,
  `PaperLib.Real.aperyGeneratingSeries_aperyModT_eq_legendreK`.
- `PaperLib.NumberTheory.summable_chanZudilin_apery_pi`,
  `PaperLib.NumberTheory.hasSum_chanZudilin_apery_pi`,
  `PaperLib.NumberTheory.tsum_chanZudilin_apery_pi`.

## References

- F. Beukers, *A Note on the Irrationality of $\zeta(2)$ and $\zeta(3)$*, Bull. Lond. Math. Soc.
  **11** (1979), no. 3, 268–272, doi:10.1112/blms/11.3.268.
- D. Zagier, *Integral solutions of Apéry-like recurrence equations*, Groups and Symmetries,
  CRM Proc. Lecture Notes **47**, Amer. Math. Soc., 2009, pp. 349–366, doi:10.1090/crmp/047/22.
- H. H. Chan, S. H. Chan, and Z. Liu, *Domb's numbers and Ramanujan–Sato type series for $1/\pi$*,
  Adv. Math. **186** (2004), 396–410 (online 2003), doi:10.1016/j.aim.2003.07.012.
- H. H. Chan and W. Zudilin, *New representations for Apéry-like numbers*, Mathematika **56**
  (2010), no. 1, 107–117.
- G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  doi:10.1017/cbo9781107325937.
- T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer, 1990,
  doi:10.1007/978-1-4612-0999-7.
* Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*,
  arXiv:2602.06679 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ENNReal

namespace PaperLib

namespace Real

/-! ### 1. Analyticity and Picard–Fuchs Differential Equation of `aperyGeneratingSeries` -/

/-- The Apéry generating power series $F_A(z) = \sum_{n=0}^\infty A_n z^n$. -/
noncomputable def aperyGeneratingSeries (z : ℝ) : ℝ :=
  ∑' n : ℕ, (Nat.aperyNumber n : ℝ) * z ^ n

/-- Unfolding identity for `PaperLib.Real.aperyGeneratingSeries`. -/
theorem aperyGeneratingSeries_def (z : ℝ) :
    aperyGeneratingSeries z = ∑' n : ℕ, (Nat.aperyNumber n : ℝ) * z ^ n := by
  rfl

@[simp, grind =]
theorem aperyGeneratingSeries_zero : aperyGeneratingSeries 0 = 1 := by
  rw [aperyGeneratingSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Absolute convergence of $\sum_{n=0}^\infty A_n z^n$ for $|z| < 1 / 34$. -/
theorem summable_aperyNumber_mul_pow {z : ℝ} (hz : |z| < 1 / 34) :
    Summable (fun n : ℕ ↦ (Nat.aperyNumber n : ℝ) * z ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (34 * |z|) ^ n)
    (summable_geometric_of_lt_one (by positivity) (by linarith)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.aperyNumber_le_pow_thirty_four n)
    (pow_nonneg (abs_nonneg z) n)

private lemma summable_pow_mul_aperyNumber_mul_pow (k : ℕ) {z : ℝ} (hz : |z| < 1 / 34) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ((Nat.aperyNumber n : ℝ) * z ^ n)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ k * (34 * |z|) ^ n)
    (summable_pow_mul_geometric_of_norm_lt_one k (r := 34 * |z|)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
  have hle : (Nat.aperyNumber n : ℝ) ≤ (34 : ℝ) ^ n := by
    exact_mod_cast Nat.aperyNumber_le_pow_thirty_four n
  gcongr

/-- Absolute convergence of $\sum_{n=0}^\infty n A_n z^n$ for $|z| < 1 / 34$. -/
theorem summable_mul_aperyNumber_mul_pow {z : ℝ} (hz : |z| < 1 / 34) :
    Summable (fun n : ℕ ↦ (n : ℝ) * ((Nat.aperyNumber n : ℝ) * z ^ n)) := by
  simpa only [pow_one] using summable_pow_mul_aperyNumber_mul_pow 1 hz

private lemma summable_pow_mul_aperyNumber_mul_pow_pred (k : ℕ) {z : ℝ} (hz : |z| < 1 / 34) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ (k + 1) * ((Nat.aperyNumber n : ℝ) * z ^ (n - 1))) := by
  rw [← summable_nat_add_iff 1]
  have hbase : Summable (fun m : ℕ ↦
      34 * ((2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) * (34 * |z|) ^ m + (34 * |z|) ^ m))) :=
    (((summable_pow_mul_geometric_of_norm_lt_one (k + 1) (r := 34 * |z|)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)).add
      (summable_geometric_of_lt_one (by positivity) (by linarith))).mul_left _).mul_left 34
  refine Summable.of_norm_bounded hbase fun m ↦ ?_
  simp only [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow]
  rw [abs_of_nonneg (Nat.cast_nonneg (m + 1)), abs_of_nonneg (Nat.cast_nonneg _)]
  have hle : (Nat.aperyNumber (m + 1) : ℝ) ≤ (34 : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.aperyNumber_le_pow_thirty_four (m + 1)
  have hm : ((m + 1 : ℕ) : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) + 1) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [zero_add, Nat.cast_one, one_pow, CharP.cast_eq_zero, ne_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_one]
      exact one_le_pow₀ (by norm_num)
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      calc
        ((m + 1 : ℕ) : ℝ) ^ (k + 1) ≤ (2 * (m : ℝ)) ^ (k + 1) := by gcongr; push_cast; linarith
        _ = (2 : ℝ) ^ (k + 1) * (m : ℝ) ^ (k + 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) + 1) := by gcongr; linarith
  calc
    ((m + 1 : ℕ) : ℝ) ^ (k + 1) * ((Nat.aperyNumber (m + 1) : ℝ) * |z| ^ m)
        ≤ (2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) + 1) * ((34 : ℝ) ^ (m + 1) * |z| ^ m) := by gcongr
    _ = 34 * ((2 : ℝ) ^ (k + 1) * ((m : ℝ) ^ (k + 1) * (34 * |z|) ^ m + (34 * |z|) ^ m)) := by
          rw [pow_succ', mul_pow]; ring

private lemma aperySeries_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall aperyGeneratingSeries
      (FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ (Nat.aperyNumber n : ℝ)))
      0 (ENNReal.ofReal (1 / 34)) := by
  set p := FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ (Nat.aperyNumber n : ℝ))
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_, by simp, fun {y} hy ↦ ?_⟩
  · refine p.le_radius_of_bound 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hr_lt : (r : ℝ) < 1 / 34 := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hr
    have hle : (Nat.aperyNumber n : ℝ) ≤ (34 : ℝ) ^ n := by
      exact_mod_cast Nat.aperyNumber_le_pow_thirty_four n
    calc
      (Nat.aperyNumber n : ℝ) * (r : ℝ) ^ n ≤ (34 : ℝ) ^ n * (r : ℝ) ^ n := by gcongr
      _ = (34 * (r : ℝ)) ^ n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  · rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hy
    rw [zero_add, hasSum_iff_tendsto_nat_of_summable_norm]
    · simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      exact (summable_aperyNumber_mul_pow hy).hasSum.tendsto_sum_nat
    · exact ((summable_aperyNumber_mul_pow hy).abs).congr fun n ↦ by
        simp [p, smul_eq_mul, Real.norm_eq_abs]; ring

/-- The Apéry generating function is real-analytic on $(-1/34, 1/34)$. -/
theorem analyticOnNhd_aperyGeneratingSeries :
    AnalyticOnNhd ℝ aperyGeneratingSeries (Set.Ioo (-1 / 34) (1 / 34)) := by
  intro z hz
  apply aperySeries_hasFPowerSeriesOnBall.analyticAt_of_mem
  rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩)

private lemma hasDerivAt_tsum_pow_mul_aperyNumber (k : ℕ) {z : ℝ} (hz : |z| < 1 / 34) :
    HasDerivAt (fun w : ℝ ↦ ∑' n : ℕ, (n : ℝ) ^ k * ((Nat.aperyNumber n : ℝ) * w ^ n))
      (∑' n : ℕ, (n : ℝ) ^ (k + 1) * ((Nat.aperyNumber n : ℝ) * z ^ (n - 1))) z := by
  set R : ℝ := (|z| + 1 / 34) / 2
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hR34 : R < 1 / 34 := by dsimp [R]; linarith
  have hzR : z ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp [R]; linarith
  let g : ℕ → ℝ → ℝ := fun n w ↦ (n : ℝ) ^ k * ((Nat.aperyNumber n : ℝ) * w ^ n)
  let g' : ℕ → ℝ → ℝ := fun n w ↦ (n : ℝ) ^ (k + 1) * ((Nat.aperyNumber n : ℝ) * w ^ (n - 1))
  have hu : Summable (fun n ↦ ‖g' n R‖) :=
    (summable_pow_mul_aperyNumber_mul_pow_pred k (z := R) (by rwa [abs_of_pos hR0])).norm
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := 0) (g := g)
    (g' := g') hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun n w _ ↦ ?_) (fun n w hw ↦ ?_) (Metric.mem_ball_self hR0)
    (summable_pow_mul_aperyNumber_mul_pow k (z := 0) (by norm_num)) hzR
  · cases n with
    | zero => simp [g, g', hasDerivAt_const]
    | succ m =>
      refine (((hasDerivAt_pow (m + 1) w).const_mul ((Nat.aperyNumber (m + 1) : ℝ))).const_mul
        (((m + 1 : ℕ) : ℝ) ^ k)).congr_deriv ?_
      dsimp only [g']; push_cast; rw [pow_succ]; ring
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
    dsimp only [g']; rw [Real.norm_eq_abs, Real.norm_eq_abs]; simp_rw [abs_mul, abs_pow]
    rw [abs_of_pos hR0]; gcongr

private lemma eulerIter_aperyGeneratingSeries (k : ℕ) {z : ℝ} (hz : |z| < 1 / 34) :
    (fun f w ↦ w * deriv f w)^[k] aperyGeneratingSeries z =
      ∑' n : ℕ, (n : ℝ) ^ k * ((Nat.aperyNumber n : ℝ) * z ^ n) := by
  induction k generalizing z with
  | zero => simp [aperyGeneratingSeries_def]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (fun f w ↦ w * deriv f w)^[k] aperyGeneratingSeries =ᶠ[𝓝 z]
        fun w ↦ ∑' n : ℕ, (n : ℝ) ^ k * ((Nat.aperyNumber n : ℝ) * w ^ n) := by
      have hopen : IsOpen {w : ℝ | |w| < 1 / 34} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hz] with w hw; exact ih hw
    rw [hfun.deriv_eq, (hasDerivAt_tsum_pow_mul_aperyNumber k hz).deriv]
    refine ((summable_pow_mul_aperyNumber_mul_pow_pred k hz).hasSum.mul_left z).tsum_eq.symm.trans
      (tsum_congr fun n ↦ ?_)
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Termwise Euler-derivative identity
$z F_A'(z) = \sum_{n=0}^\infty n A_n z^n$ for $|z| < 1 / 34$. -/
theorem mul_deriv_aperyGeneratingSeries {z : ℝ} (hz : |z| < 1 / 34) :
    z * deriv aperyGeneratingSeries z =
      ∑' n : ℕ, (n : ℝ) * ((Nat.aperyNumber n : ℝ) * z ^ n) := by
  simpa only [Function.iterate_one, pow_one] using eulerIter_aperyGeneratingSeries 1 hz

private lemma hasSum_apery_shift₁ (k : ℕ) {z : ℝ} (hz : |z| < 1 / 34) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
      ((n : ℝ) - 1) ^ k * ((Nat.aperyNumber (n - 1) : ℝ) * z ^ n))
      (z * ∑' n : ℕ, (n : ℝ) ^ k * ((Nat.aperyNumber n : ℝ) * z ^ n)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, Nat.add_one_ne_zero,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_zero]
  exact ((summable_pow_mul_aperyNumber_mul_pow k hz).hasSum.mul_left z).congr_fun fun m ↦ by
    rw [pow_succ]; ring

private lemma hasSum_apery_shift₂ (k : ℕ) {z : ℝ} (hz : |z| < 1 / 34) :
    HasSum (fun n : ℕ ↦ if n ≤ 1 then (0 : ℝ) else
      ((n : ℝ) - 2) ^ k * ((Nat.aperyNumber (n - 2) : ℝ) * z ^ n))
      (z ^ 2 * ∑' n : ℕ, (n : ℝ) ^ k * ((Nat.aperyNumber n : ℝ) * z ^ n)) := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ Finset.range 2, (if i ≤ 1 then (0 : ℝ) else
      ((i : ℝ) - 2) ^ k * ((Nat.aperyNumber (i - 2) : ℝ) * z ^ i)) = 0 := by
    simp [Finset.sum_range_succ]
  rw [h01, sub_zero]
  refine ((summable_pow_mul_aperyNumber_mul_pow k hz).hasSum.mul_left (z ^ 2)).congr_fun
    fun m ↦ ?_
  have hnot : ¬ (m + 2 ≤ 1) := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat,
    add_sub_cancel_right, pow_add]; ring

/-- Apéry's third-order Picard–Fuchs Euler differential equation on $|z| < 1 / 34$:
with $\theta f(z) = z f'(z)$,
$$(1 - 34 z + z^2) \theta^3 F_A(z)
  = (51 z - 3 z^2) \theta^2 F_A(z) + (27 z - 3 z^2) \theta F_A(z) + (5 z - z^2) F_A(z).$$ -/
theorem aperyGeneratingSeries_ode {z : ℝ} (hz : |z| < 1 / 34) :
    let θ : (ℝ → ℝ) → (ℝ → ℝ) := fun f w ↦ w * deriv f w
    (1 - 34 * z + z ^ 2) * θ (θ (θ aperyGeneratingSeries)) z =
      (51 * z - 3 * z ^ 2) * θ (θ aperyGeneratingSeries) z +
        (27 * z - 3 * z ^ 2) * θ aperyGeneratingSeries z +
        (5 * z - z ^ 2) * aperyGeneratingSeries z := by
  intro θ
  have hθ0 : aperyGeneratingSeries z =
      ∑' n : ℕ, (n : ℝ) ^ 0 * ((Nat.aperyNumber n : ℝ) * z ^ n) := by
    simp [aperyGeneratingSeries_def]
  have hθ1 : θ aperyGeneratingSeries z =
      ∑' n : ℕ, (n : ℝ) ^ 1 * ((Nat.aperyNumber n : ℝ) * z ^ n) :=
    eulerIter_aperyGeneratingSeries 1 hz
  have hθ2 : θ (θ aperyGeneratingSeries) z =
      ∑' n : ℕ, (n : ℝ) ^ 2 * ((Nat.aperyNumber n : ℝ) * z ^ n) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      eulerIter_aperyGeneratingSeries 2 hz
  have hθ3 : θ (θ (θ aperyGeneratingSeries)) z =
      ∑' n : ℕ, (n : ℝ) ^ 3 * ((Nat.aperyNumber n : ℝ) * z ^ n) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      eulerIter_aperyGeneratingSeries 3 hz
  have hs3 := (summable_pow_mul_aperyNumber_mul_pow 3 hz).hasSum
  have hl := (hs3.sub ((hasSum_apery_shift₁ 3 hz).mul_left 34)).add (hasSum_apery_shift₂ 3 hz)
  have hr := ((((hasSum_apery_shift₁ 2 hz).mul_left 51).sub
    ((hasSum_apery_shift₂ 2 hz).mul_left 3)).add
    (((hasSum_apery_shift₁ 1 hz).mul_left 27).sub
      ((hasSum_apery_shift₂ 1 hz).mul_left 3))).add
    (((hasSum_apery_shift₁ 0 hz).mul_left 5).sub (hasSum_apery_shift₂ 0 hz))
  have hcomb := (hl.sub hr).unique ((hasSum_zero (α := ℝ)).congr_fun fun n ↦ by
    rcases n with _ | _ | m
    · simp
    · simp [Nat.aperyNumber_one, Nat.aperyNumber_zero]
    · have hrec := congrArg (Int.cast : ℤ → ℝ) (Nat.aperyNumber_three_term_recurrence m)
      push_cast at hrec
      have h0 : m + 2 ≠ 0 := by omega
      have h1 : ¬ (m + 2 ≤ 1) := by omega
      have hm2 : m + 2 - 2 = m := by omega
      have hm1 : m + 2 - 1 = m + 1 := by omega
      simp only [h0, h1, ↓reduceIte, hm2, hm1, pow_one, pow_zero, one_mul]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linear_combination z ^ (m + 2) * hrec)
  rw [hθ3, hθ2, hθ1, hθ0]
  linear_combination hcomb

/-! ### 2. Modular Pullback Identity -/

/-- The genus-$0$ modular rational substitution
$z(u) = \frac{u (1 - u)^2}{(2 + u)(1 + u)^2 (1 + 2u)}$. -/
noncomputable def aperyModT (u : ℝ) : ℝ :=
  u * (1 - u) ^ 2 / ((2 + u) * (1 + u) ^ 2 * (1 + 2 * u))

/-- Unfolding identity for `PaperLib.Real.aperyModT`. -/
theorem aperyModT_def (u : ℝ) :
    aperyModT u = u * (1 - u) ^ 2 / ((2 + u) * (1 + u) ^ 2 * (1 + 2 * u)) := by
  rfl

@[simp, grind =]
theorem aperyModT_zero : aperyModT 0 = 0 := by simp [aperyModT_def]

private lemma aperyModT_pos_den {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    0 < 2 + u ∧ 0 < 1 + u ∧ 0 < 1 - u ∧ 0 < 1 + 2 * u :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma aperyModT_abs_lt {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    |aperyModT u| < 1 / 34 := by
  obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hden_pos : 0 < (2 + u) * (1 + u) ^ 2 * (1 + 2 * u) := by positivity
  rw [aperyModT_def, abs_div, abs_mul, abs_pow, abs_of_pos h1mu, abs_of_pos hden_pos,
    div_lt_iff₀ hden_pos]
  rcases le_total 0 u with hu0 | hu0
  · have h12 : (2 : ℝ) ≤ (2 + u) * (1 + u) ^ 2 := by
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + u by linarith) (n := 2)]
    have hden_ge2 : (2 : ℝ) ≤ (2 + u) * (1 + u) ^ 2 * (1 + 2 * u) := by nlinarith
    rw [abs_of_nonneg hu0]; nlinarith
  · have h1u_lb : (63 / 64 : ℝ) ^ 2 < (1 + u) ^ 2 := by gcongr; linarith
    have h12 : (127 : ℝ) / 64 * (63 / 64) ^ 2 < (2 + u) * (1 + u) ^ 2 := by gcongr; linarith
    have hden_lb : (127 : ℝ) / 64 * (63 / 64) ^ 2 * (31 / 32) <
        (2 + u) * (1 + u) ^ 2 * (1 + 2 * u) := by gcongr; linarith
    have h1mu_ub : (1 - u) ^ 2 < (65 / 64) ^ 2 := by gcongr; linarith
    have hu_abs' : |u| < 1 / 64 := by rw [abs_of_nonpos hu0]; linarith
    have hnum_neg : |u| * (1 - u) ^ 2 < 1 / 64 * (65 / 64) ^ 2 := by gcongr
    have hgap' : (1 / 64 : ℝ) * (65 / 64) ^ 2 <
        1 / 34 * (127 / 64 * (63 / 64) ^ 2 * (31 / 32)) := by norm_num
    linarith [hden_lb, hnum_neg, hgap']

private lemma aperyModW_abs_lt_one {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    |u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3| < 1 := by
  obtain ⟨h2u, _, _, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos h2u, abs_of_pos h12u,
    div_lt_one (pow_pos h12u 3)]
  have hu_abs : |u| < 1 / 16 := abs_lt.mpr ⟨by linarith, hu_hi⟩
  have h2u_ub : (2 + u) ^ 3 < (33 / 16) ^ 3 := by gcongr; linarith
  have h12u_lb : (31 / 32) ^ 3 < (1 + 2 * u) ^ 3 := by gcongr; linarith
  have hnum : |u| * (2 + u) ^ 3 < 1 / 16 * (33 / 16) ^ 3 := by gcongr
  linarith

private lemma aperyModQ4_pos {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    0 < 1 - 4 * u - 12 * u ^ 2 - 4 * u ^ 3 + u ^ 4 := by
  have hu_abs : |u| < 1 / 16 := abs_lt.mpr ⟨by linarith, hu_hi⟩
  have hu2 : u ^ 2 < 1 / 256 := by
    have : |u| ^ 2 < (1 / 16) ^ 2 := by gcongr
    rw [sq_abs] at this; linarith
  have hu3 : |u ^ 3| < 1 / 4096 := by
    rw [abs_pow]
    have : |u| ^ 3 < (1 / 16 : ℝ) ^ 3 := by gcongr
    linarith
  linarith [abs_lt.mp hu3, show 0 ≤ u ^ 4 by positivity]

private lemma aperyMod_discriminant_eq {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    1 - 34 * aperyModT u + aperyModT u ^ 2 =
      4 * (1 - 4 * u - 12 * u ^ 2 - 4 * u ^ 3 + u ^ 4) ^ 2 /
        ((2 + u) * (1 + u) ^ 2 * (1 + 2 * u)) ^ 2 := by
  obtain ⟨h2u, h1u, _, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  set D : ℝ := (2 + u) * (1 + u) ^ 2 * (1 + 2 * u)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  rw [aperyModT_def]; change 1 - 34 * (u * (1 - u) ^ 2 / D) + (u * (1 - u) ^ 2 / D) ^ 2 = _ / D ^ 2
  field_simp [hD]; dsimp [D]; ring

private noncomputable def eulerOp (f : ℝ → ℝ) (u : ℝ) : ℝ := u * deriv f u

private lemma eulerOp_mul_pow {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (n : ℕ) :
    eulerOp (fun u ↦ u ^ n * h u) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ u ^ n * ((n : ℝ) * h u + u * deriv h u) := by
  filter_upwards [hh.eventually_analyticAt] with u hu
  have hd := (hasDerivAt_pow n u).fun_mul hu.differentiableAt.hasDerivAt
  rw [eulerOp, hd.deriv]
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

private lemma eulerOp_eq_of_eventuallyEq {f g : ℝ → ℝ} {u : ℝ} (h : f =ᶠ[𝓝 u] g) :
    eulerOp f u = eulerOp g u := by
  rw [eulerOp, eulerOp, h.deriv_eq]

private lemma eqOn_zero_of_regular_singular_euler_ode_three {W a3 b2 b1 b0 : ℝ → ℝ}
    (hW_an : AnalyticOnNhd ℝ W (Set.Ioo (-1 / 64) (1 / 16)))
    (ha3_cont : ContinuousAt a3 0) (hb2_cont : ContinuousAt b2 0)
    (hb1_cont : ContinuousAt b1 0) (hb0_cont : ContinuousAt b0 0)
    (hW0 : W 0 = 0) (ha3_0 : a3 0 ≠ 0)
    (hode : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      a3 u * (eulerOp^[3] W u) =
        u * (b2 u * (eulerOp^[2] W u) + b1 u * eulerOp W u + b0 u * W u)) :
    ∀ u ∈ Set.Ioo (-1 / 64) (1 / 16), W u = 0 := by
  have hW_ev_zero : W =ᶠ[𝓝 (0 : ℝ)] 0 := by
    by_contra hne
    have hW_at0 : AnalyticAt ℝ W 0 := hW_an 0 (by constructor <;> norm_num)
    have hord_ne_top : analyticOrderAt W 0 ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top]; exact hne
    obtain ⟨g, hg_an, hg0, hWg⟩ := hW_at0.analyticOrderAt_ne_top.mp hord_ne_top
    set n : ℕ := analyticOrderNatAt W 0
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 := hWg.self_of_nhds
      simp only [show n = 0 by omega, sub_zero, pow_zero, one_smul] at h0
      exact hg0 (h0.symm.trans hW0)
    have hW_ev : W =ᶠ[𝓝 (0 : ℝ)] fun u ↦ u ^ n * g u := by
      filter_upwards [hWg] with u hu; simpa only [sub_zero, smul_eq_mul] using hu
    let g1 : ℝ → ℝ := fun u ↦ (n : ℝ) * g u + u * deriv g u
    let g2 : ℝ → ℝ := fun u ↦ (n : ℝ) * g1 u + u * deriv g1 u
    let g3 : ℝ → ℝ := fun u ↦ (n : ℝ) * g2 u + u * deriv g2 u
    have hg1_an : AnalyticAt ℝ g1 0 :=
      (analyticAt_const.mul hg_an).add (analyticAt_id.mul hg_an.deriv)
    have hg2_an : AnalyticAt ℝ g2 0 :=
      (analyticAt_const.mul hg1_an).add (analyticAt_id.mul hg1_an.deriv)
    have hg3_an : AnalyticAt ℝ g3 0 :=
      (analyticAt_const.mul hg2_an).add (analyticAt_id.mul hg2_an.deriv)
    have hg3_0 : g3 0 = (n : ℝ) ^ 3 * g 0 := by simp [g3, g2, g1]; ring
    have h1_ev : eulerOp W =ᶠ[𝓝 (0 : ℝ)] fun u ↦ u ^ n * g1 u := by
      filter_upwards [hW_ev.eventually_nhds, eulerOp_mul_pow hg_an n] with u hu hu1
      exact (eulerOp_eq_of_eventuallyEq hu).trans hu1
    have h2_ev : eulerOp^[2] W =ᶠ[𝓝 (0 : ℝ)] fun u ↦ u ^ n * g2 u := by
      filter_upwards [h1_ev.eventually_nhds, eulerOp_mul_pow hg1_an n] with u hu hu2
      exact (eulerOp_eq_of_eventuallyEq hu).trans hu2
    have h3_ev : eulerOp^[3] W =ᶠ[𝓝 (0 : ℝ)] fun u ↦ u ^ n * g3 u := by
      filter_upwards [h2_ev.eventually_nhds, eulerOp_mul_pow hg2_an n] with u hu hu3
      exact (eulerOp_eq_of_eventuallyEq hu).trans hu3
    let R : ℝ → ℝ := fun u ↦ b2 u * g2 u + b1 u * g1 u + b0 u * g u
    have hR_cont : ContinuousAt R 0 := ((hb2_cont.mul hg2_an.continuousAt).add
      (hb1_cont.mul hg1_an.continuousAt)).add (hb0_cont.mul hg_an.continuousAt)
    have hlead_ev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), a3 u * g3 u = u * R u := by
      filter_upwards [self_mem_nhdsWithin, hode,
        nhdsWithin_le_nhds (h3_ev.and (h2_ev.and (h1_ev.and hW_ev)))] with u hu0 hodeu hqs
      rcases hqs with ⟨h3u, h2u, h1u, hWu⟩
      rw [h3u, h2u, h1u, hWu] at hodeu
      apply mul_left_cancel₀ (pow_ne_zero n (Set.mem_compl_singleton_iff.mp hu0))
      dsimp [R]; linear_combination hodeu
    have hlim : a3 0 * g3 0 = 0 * R 0 := tendsto_nhds_unique_of_eventuallyEq
      ((ha3_cont.mul hg3_an.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      ((continuousAt_id.mul hR_cont).tendsto.mono_left nhdsWithin_le_nhds) hlead_ev
    rw [zero_mul, hg3_0] at hlim
    rcases mul_eq_zero.mp hlim with ha0 | hng0
    · exact ha3_0 ha0
    · rcases mul_eq_zero.mp hng0 with hn3 | hg0'
      · exact pow_ne_zero 3 (Nat.cast_ne_zero.mpr hn_pos.ne') hn3
      · exact hg0 hg0'
  exact hW_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioo _ _).isPreconnected
    (by constructor <;> norm_num) hW_ev_zero

private lemma hasDerivAt_aperyModT {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    HasDerivAt aperyModT
      (2 * (1 - u) * (1 - 4 * u - 12 * u ^ 2 - 4 * u ^ 3 + u ^ 4) /
        ((2 + u) ^ 2 * (1 + u) ^ 3 * (1 + 2 * u) ^ 2)) u := by
  obtain ⟨h2u, h1u, _, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hden : (2 + u) * (1 + u) ^ 2 * (1 + 2 * u) ≠ 0 := by positivity
  have hN : HasDerivAt (fun v : ℝ ↦ v * (1 - v) ^ 2)
      ((1 - u) ^ 2 + u * (2 * (1 - u) * (-1))) u := by
    simpa [Nat.add_sub_cancel, pow_one] using
      (hasDerivAt_id' u).fun_mul (((hasDerivAt_id' u).const_sub 1).fun_pow 2)
  have hD1 : HasDerivAt (fun v : ℝ ↦ (2 + v) * (1 + v) ^ 2)
      ((1 + u) ^ 2 + (2 + u) * (2 * (1 + u))) u := by
    simpa [Nat.add_sub_cancel, pow_one] using
      ((hasDerivAt_id' u).const_add 2).fun_mul (((hasDerivAt_id' u).const_add 1).fun_pow 2)
  have hD2 : HasDerivAt (fun v : ℝ ↦ 1 + 2 * v) 2 u := by
    simpa using ((hasDerivAt_id' u).const_mul 2).const_add 1
  rw [show aperyModT = fun v : ℝ ↦ v * (1 - v) ^ 2 / ((2 + v) * (1 + v) ^ 2 * (1 + 2 * v))
    from funext aperyModT_def]
  refine (hN.fun_div (hD1.fun_mul hD2) hden).congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 hden) (by positivity)]; ring

private noncomputable def aperyModR (u : ℝ) : ℝ :=
  2 * (1 - 4 * u - 12 * u ^ 2 - 4 * u ^ 3 + u ^ 4) /
    ((1 - u) * (1 + u) * (2 + u) * (1 + 2 * u))

private noncomputable def aperyModDR (u : ℝ) : ℝ :=
  -2 * u * (13 + 48 * u + 69 * u ^ 2 + 64 * u ^ 3 + 69 * u ^ 4 + 48 * u ^ 5 + 13 * u ^ 6) /
    ((1 - u) * (1 + u) * (2 + u) * (1 + 2 * u)) ^ 2

private noncomputable def aperyModDDR (u : ℝ) : ℝ :=
  u * (-52 - 254 * u - 828 * u ^ 2 - 2364 * u ^ 3 - 4944 * u ^ 4 - 6444 * u ^ 5 -
    4944 * u ^ 6 - 2364 * u ^ 7 - 828 * u ^ 8 - 254 * u ^ 9 - 52 * u ^ 10) /
    ((1 - u) * (1 + u) * (2 + u) * (1 + 2 * u)) ^ 3

private lemma hasDerivAt_aperyModP4 (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (1 - v) * (1 + v) * (2 + v) * (1 + 2 * v))
      (5 - 15 * u ^ 2 - 8 * u ^ 3) u := by
  have h12 : HasDerivAt (fun v : ℝ ↦ (1 - v) * (1 + v)) ((-1) * (1 + u) + (1 - u) * 1) u := by
    simpa using ((hasDerivAt_id' u).const_sub 1).fun_mul ((hasDerivAt_id' u).const_add 1)
  have h3 : HasDerivAt (fun v : ℝ ↦ 2 + v) 1 u := by simpa using (hasDerivAt_id' u).const_add 2
  have h4 : HasDerivAt (fun v : ℝ ↦ 1 + 2 * v) 2 u := by
    simpa using ((hasDerivAt_id' u).const_mul 2).const_add 1
  exact ((h12.fun_mul h3).fun_mul h4).congr_deriv (by ring)

private lemma eulerOp_aperyModR {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    eulerOp aperyModR u = aperyModDR u := by
  obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hp4 : (1 - u) * (1 + u) * (2 + u) * (1 + 2 * u) ≠ 0 := by positivity
  have hN : HasDerivAt (fun v : ℝ ↦ 2 * (1 - 4 * v - 12 * v ^ 2 - 4 * v ^ 3 + v ^ 4))
      (2 * (-4 - 24 * u - 12 * u ^ 2 + 4 * u ^ 3)) u := by
    have h1 := ((hasDerivAt_const u 1).sub ((hasDerivAt_id' u).const_mul 4)).sub
      ((hasDerivAt_pow 2 u).const_mul 12)
    exact (((h1.sub ((hasDerivAt_pow 3 u).const_mul 4)).add
      (hasDerivAt_pow 4 u)).const_mul 2).congr_deriv (by ring)
  have hdiv := hN.fun_div (hasDerivAt_aperyModP4 u) hp4
  rw [eulerOp, show aperyModR = fun y : ℝ ↦ 2 * (1 - 4 * y - 12 * y ^ 2 - 4 * y ^ 3 + y ^ 4) /
      ((1 - y) * (1 + y) * (2 + y) * (1 + 2 * y)) from rfl, hdiv.deriv, aperyModDR]
  rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 hp4) (pow_ne_zero 2 hp4)]; ring

private lemma eulerOp_aperyModDR {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    eulerOp aperyModDR u = aperyModDDR u := by
  obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hp4 : (1 - u) * (1 + u) * (2 + u) * (1 + 2 * u) ≠ 0 := by positivity
  have hp4_2 : ((1 - u) * (1 + u) * (2 + u) * (1 + 2 * u)) ^ 2 ≠ 0 := pow_ne_zero 2 hp4
  have hN : HasDerivAt
      (fun v : ℝ ↦ -2 * v * (13 + 48 * v + 69 * v ^ 2 + 64 * v ^ 3 + 69 * v ^ 4 + 48 * v ^ 5 +
        13 * v ^ 6))
      (-2 * (13 + 96 * u + 207 * u ^ 2 + 256 * u ^ 3 + 345 * u ^ 4 + 288 * u ^ 5 +
        91 * u ^ 6)) u := by
    have ha := (hasDerivAt_const u 13).add ((hasDerivAt_id' u).const_mul 48)
    have hb := ((ha.add ((hasDerivAt_pow 2 u).const_mul 69)).add
      ((hasDerivAt_pow 3 u).const_mul 64)).add ((hasDerivAt_pow 4 u).const_mul 69)
    have h2 : HasDerivAt (fun v : ℝ ↦ 13 + 48 * v + 69 * v ^ 2 + 64 * v ^ 3 + 69 * v ^ 4 +
        48 * v ^ 5 + 13 * v ^ 6)
        (48 + 138 * u + 192 * u ^ 2 + 276 * u ^ 3 + 240 * u ^ 4 + 78 * u ^ 5) u :=
      ((hb.add ((hasDerivAt_pow 5 u).const_mul 48)).add
        ((hasDerivAt_pow 6 u).const_mul 13)).congr_deriv (by ring)
    exact (((hasDerivAt_id' u).const_mul (-2)).fun_mul h2).congr_deriv (by ring)
  have hD : HasDerivAt (fun v : ℝ ↦ ((1 - v) * (1 + v) * (2 + v) * (1 + 2 * v)) ^ 2)
      (2 * ((1 - u) * (1 + u) * (2 + u) * (1 + 2 * u)) * (5 - 15 * u ^ 2 - 8 * u ^ 3)) u := by
    simpa [Nat.add_sub_cancel, pow_one] using (hasDerivAt_aperyModP4 u).fun_pow 2
  have hdiv := hN.fun_div hD hp4_2
  rw [eulerOp, show aperyModDR = fun y : ℝ ↦
      -2 * y * (13 + 48 * y + 69 * y ^ 2 + 64 * y ^ 3 + 69 * y ^ 4 + 48 * y ^ 5 + 13 * y ^ 6) /
        ((1 - y) * (1 + y) * (2 + y) * (1 + 2 * y)) ^ 2 from rfl, hdiv.deriv, aperyModDDR]
  rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 hp4_2) (pow_ne_zero 3 hp4)]; ring

private lemma eulerOp_comp_aperyModT {E : ℝ → ℝ}
    (hE : AnalyticOnNhd ℝ E (Set.Ioo (-1 / 34) (1 / 34)))
    {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    eulerOp (fun v ↦ E (aperyModT v)) u = aperyModR u * eulerOp E (aperyModT u) := by
  have hz := abs_lt.mp (aperyModT_abs_lt hu_lo hu_hi)
  have hcomp := (hE (aperyModT u) ⟨by linarith [hz.1], hz.2⟩).differentiableAt.hasDerivAt.comp u
    (hasDerivAt_aperyModT hu_lo hu_hi)
  rw [eulerOp, eulerOp, show (fun v ↦ E (aperyModT v)) = E ∘ aperyModT from rfl, hcomp.deriv]
  obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  rw [aperyModR, aperyModT_def]; field_simp [h2u.ne', h1u.ne', h1mu.ne', h12u.ne']

private noncomputable def aperyOdeA3 (u : ℝ) : ℝ :=
  (1 + u) ^ 3 * (1 - u) ^ 2 * (2 + u) ^ 3 * (1 + 2 * u) ^ 3

private noncomputable def aperyOdeB2 (u : ℝ) : ℝ :=
  6 * (1 + u) ^ 2 * (1 - u) * (2 + u) ^ 3 * (1 + 2 * u) ^ 3

private noncomputable def aperyOdeB1 (u : ℝ) : ℝ :=
  (1 + u) * (2 + u) * (1 + 2 * u) *
    (28 + 57 * u - 102 * u ^ 2 - 290 * u ^ 3 - 102 * u ^ 4 + 57 * u ^ 5 + 28 * u ^ 6)

private noncomputable def aperyOdeB0 (u : ℝ) : ℝ :=
  4 * (1 - u) * (5 + 2 * u - 112 * u ^ 2 - 406 * u ^ 3 - 598 * u ^ 4 - 406 * u ^ 5 -
    112 * u ^ 6 + 2 * u ^ 7 + 5 * u ^ 8)

private lemma aperyMod_f_satisfies_ode {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    let f := fun v ↦ aperyGeneratingSeries (aperyModT v)
    aperyOdeA3 u * (eulerOp^[3] f u) =
      u * (aperyOdeB2 u * (eulerOp^[2] f u) + aperyOdeB1 u * eulerOp f u + aperyOdeB0 u * f u) := by
  intro f
  set E0 := aperyGeneratingSeries
  set E1 := eulerOp E0
  set E2 := eulerOp E1
  set E3 := eulerOp E2
  have hE0_an : AnalyticOnNhd ℝ E0 (Set.Ioo (-1 / 34) (1 / 34)) :=
    analyticOnNhd_aperyGeneratingSeries
  have hE1_an : AnalyticOnNhd ℝ E1 (Set.Ioo (-1 / 34) (1 / 34)) :=
    fun w hw ↦ analyticAt_id.mul (hE0_an w hw).deriv
  have hE2_an : AnalyticOnNhd ℝ E2 (Set.Ioo (-1 / 34) (1 / 34)) :=
    fun w hw ↦ analyticAt_id.mul (hE1_an w hw).deriv
  have hIoo_mem : u ∈ Set.Ioo (-1 / 64) (1 / 16) := ⟨hu_lo, hu_hi⟩
  have hModT_an : ∀ v ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 16), AnalyticAt ℝ aperyModT v := by
    intro v hv
    obtain ⟨h2v, h1v, _, h12v⟩ := aperyModT_pos_den hv.1 hv.2
    rw [show aperyModT = _ from funext aperyModT_def]
    exact AnalyticAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hr_an : ∀ v ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 16), AnalyticAt ℝ aperyModR v := by
    intro v hv
    obtain ⟨h2v, h1v, h1mv, h12v⟩ := aperyModT_pos_den hv.1 hv.2
    unfold aperyModR; exact AnalyticAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hdr_an : AnalyticAt ℝ aperyModDR u := by
    obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
    unfold aperyModDR; exact AnalyticAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hf1_ev : eulerOp f =ᶠ[𝓝 u] fun v ↦ aperyModR v * E1 (aperyModT v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hIoo_mem] with v hv
    exact eulerOp_comp_aperyModT hE0_an hv.1 hv.2
  have hf2_ev : eulerOp^[2] f =ᶠ[𝓝 u]
      fun v ↦ aperyModDR v * E1 (aperyModT v) + aperyModR v ^ 2 * E2 (aperyModT v) := by
    filter_upwards [hf1_ev.eventually_nhds, isOpen_Ioo.mem_nhds hIoo_mem] with v hfv hv
    change eulerOp (eulerOp f) v = _
    rw [eulerOp_eq_of_eventuallyEq hfv]
    have hzv := abs_lt.mp (aperyModT_abs_lt hv.1 hv.2)
    have hE1z_v := ((hE1_an (aperyModT v) ⟨by linarith [hzv.1], hzv.2⟩).comp
      (hModT_an v hv)).differentiableAt
    have hmul := (hr_an v hv).differentiableAt.hasDerivAt.fun_mul hE1z_v.hasDerivAt
    have hE1_comp := eulerOp_comp_aperyModT hE1_an hv.1 hv.2
    have hdr_v := eulerOp_aperyModR hv.1 hv.2
    change v * deriv (fun w ↦ aperyModR w * (E1 ∘ aperyModT) w) v = _
    rw [hmul.deriv]; rw [eulerOp] at hE1_comp hdr_v
    change v * (deriv aperyModR v * E1 (aperyModT v) +
        aperyModR v * deriv (fun v ↦ E1 (aperyModT v)) v) =
      aperyModDR v * E1 (aperyModT v) + aperyModR v ^ 2 * E2 (aperyModT v)
    linear_combination E1 (aperyModT v) * hdr_v + aperyModR v * hE1_comp
  have hf3_at : eulerOp^[3] f u =
      aperyModDDR u * E1 (aperyModT u) + 3 * aperyModR u * aperyModDR u * E2 (aperyModT u) +
        aperyModR u ^ 3 * E3 (aperyModT u) := by
    change eulerOp (eulerOp^[2] f) u = _
    rw [eulerOp_eq_of_eventuallyEq hf2_ev]
    have hz_pair := abs_lt.mp (aperyModT_abs_lt hu_lo hu_hi)
    have hz_mem : aperyModT u ∈ Set.Ioo (-1 / 34) (1 / 34) := ⟨by linarith [hz_pair.1], hz_pair.2⟩
    have hE1z_at := ((hE1_an (aperyModT u) hz_mem).comp (hModT_an u hIoo_mem)).differentiableAt
    have hE2z_at := ((hE2_an (aperyModT u) hz_mem).comp (hModT_an u hIoo_mem)).differentiableAt
    have hsum := (hdr_an.differentiableAt.hasDerivAt.fun_mul hE1z_at.hasDerivAt).fun_add
      (((hr_an u hIoo_mem).fun_pow 2).differentiableAt.hasDerivAt.fun_mul hE2z_at.hasDerivAt)
    have hE1_comp := eulerOp_comp_aperyModT hE1_an hu_lo hu_hi
    have hE2_comp := eulerOp_comp_aperyModT hE2_an hu_lo hu_hi
    have hdr_u := eulerOp_aperyModR hu_lo hu_hi
    have hddr_u := eulerOp_aperyModDR hu_lo hu_hi
    have hr2_deriv : u * deriv (fun w ↦ aperyModR w ^ 2) u = 2 * aperyModR u * aperyModDR u := by
      rw [((hr_an u hIoo_mem).differentiableAt.hasDerivAt.fun_pow 2).deriv]
      rw [eulerOp] at hdr_u; linear_combination 2 * aperyModR u * hdr_u
    change u * deriv (fun v ↦ aperyModDR v * (E1 ∘ aperyModT) v +
        aperyModR v ^ 2 * (E2 ∘ aperyModT) v) u = _
    rw [hsum.deriv]; rw [eulerOp] at hE1_comp hE2_comp hddr_u
    change u * (deriv aperyModDR u * E1 (aperyModT u) +
        aperyModDR u * deriv (fun v ↦ E1 (aperyModT v)) u +
        (deriv (fun w ↦ aperyModR w ^ 2) u * E2 (aperyModT u) +
          aperyModR u ^ 2 * deriv (fun v ↦ E2 (aperyModT v)) u)) =
      aperyModDDR u * E1 (aperyModT u) + 3 * aperyModR u * aperyModDR u * E2 (aperyModT u) +
        aperyModR u ^ 3 * E3 (aperyModT u)
    linear_combination E1 (aperyModT u) * hddr_u + aperyModDR u * hE1_comp +
      E2 (aperyModT u) * hr2_deriv + aperyModR u ^ 2 * hE2_comp
  have hode_z := aperyGeneratingSeries_ode (aperyModT_abs_lt hu_lo hu_hi)
  change (1 - 34 * aperyModT u + aperyModT u ^ 2) * E3 (aperyModT u) =
    (51 * aperyModT u - 3 * aperyModT u ^ 2) * E2 (aperyModT u) +
      (27 * aperyModT u - 3 * aperyModT u ^ 2) * E1 (aperyModT u) +
      (5 * aperyModT u - aperyModT u ^ 2) * E0 (aperyModT u) at hode_z
  have hdisc := aperyMod_discriminant_eq hu_lo hu_hi
  obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hQ4_pos := aperyModQ4_pos hu_lo hu_hi
  have hdisc_pos : 0 < 1 - 34 * aperyModT u + aperyModT u ^ 2 := by rw [hdisc]; positivity
  set z₀ : ℝ := aperyModT u
  set D : ℝ := (2 + u) * (1 + u) ^ 2 * (1 + 2 * u)
  set P4 : ℝ := (1 - u) * (1 + u) * (2 + u) * (1 + 2 * u)
  set Q4 : ℝ := 1 - 4 * u - 12 * u ^ 2 - 4 * u ^ 3 + u ^ 4
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hP4 : P4 ≠ 0 := by dsimp [P4]; positivity
  have hQ4 : Q4 ≠ 0 := hQ4_pos.ne'
  have hE3_eq : E3 z₀ =
      ((51 * z₀ - 3 * z₀ ^ 2) * E2 z₀ + (27 * z₀ - 3 * z₀ ^ 2) * E1 z₀ +
        (5 * z₀ - z₀ ^ 2) * E0 z₀) / (4 * Q4 ^ 2 / D ^ 2) := by
    rw [← hdisc]; exact eq_div_of_mul_eq hdisc_pos.ne' (by rw [mul_comm]; exact hode_z)
  have hkill : ∀ a b : ℝ, (2 * Q4 / P4) ^ 3 *
      ((a * (u * (1 - u) ^ 2 / D) - b * (u * (1 - u) ^ 2 / D) ^ 2) / (4 * Q4 ^ 2 / D ^ 2)) =
      2 * Q4 * (a * u * (1 - u) ^ 2 * D - b * u ^ 2 * (1 - u) ^ 4) / P4 ^ 3 := by
    intro a b; field_simp [hD, hP4, hQ4]; ring
  have ha3_fac : aperyOdeA3 u = P4 ^ 2 * ((1 + u) * (2 + u) * (1 + 2 * u)) := by
    dsimp [aperyOdeA3, P4]; ring
  have h_e0 : aperyOdeA3 u * (aperyModR u ^ 3 * ((5 * z₀ - z₀ ^ 2) / (4 * Q4 ^ 2 / D ^ 2))) -
      u * aperyOdeB0 u = 0 := by
    rw [show z₀ = u * (1 - u) ^ 2 / D from aperyModT_def u, show aperyModR u = 2 * Q4 / P4 from rfl]
    have hk := hkill 5 1; simp only [one_mul] at hk
    rw [hk, ha3_fac]; field_simp [hP4]; dsimp [P4, D, Q4, aperyOdeB0]; ring
  have h_e2 : aperyOdeA3 u * (3 * aperyModR u * aperyModDR u +
      aperyModR u ^ 3 * ((51 * z₀ - 3 * z₀ ^ 2) / (4 * Q4 ^ 2 / D ^ 2))) -
      u * (aperyOdeB2 u * aperyModR u ^ 2) = 0 := by
    rw [show z₀ = u * (1 - u) ^ 2 / D from aperyModT_def u, show aperyModR u = 2 * Q4 / P4 from rfl,
      hkill 51 3, aperyModDR, ha3_fac]
    change P4 ^ 2 * ((1 + u) * (2 + u) * (1 + 2 * u)) * (3 * (2 * Q4 / P4) *
        (-2 * u * (13 + 48 * u + 69 * u ^ 2 + 64 * u ^ 3 + 69 * u ^ 4 + 48 * u ^ 5 + 13 * u ^ 6) /
          P4 ^ 2) +
        2 * Q4 * (51 * u * (1 - u) ^ 2 * D - 3 * u ^ 2 * (1 - u) ^ 4) / P4 ^ 3) -
      u * (aperyOdeB2 u * (2 * Q4 / P4) ^ 2) = 0
    field_simp [hP4]; dsimp [P4, D, Q4, aperyOdeB2]; ring
  have h_e1 : aperyOdeA3 u * (aperyModDDR u +
      aperyModR u ^ 3 * ((27 * z₀ - 3 * z₀ ^ 2) / (4 * Q4 ^ 2 / D ^ 2))) -
      u * (aperyOdeB2 u * aperyModDR u + aperyOdeB1 u * aperyModR u) = 0 := by
    rw [show z₀ = u * (1 - u) ^ 2 / D from aperyModT_def u, show aperyModR u = 2 * Q4 / P4 from rfl,
      hkill 27 3, aperyModDR, aperyModDDR, ha3_fac]
    change P4 ^ 2 * ((1 + u) * (2 + u) * (1 + 2 * u)) *
        (u * (-52 - 254 * u - 828 * u ^ 2 - 2364 * u ^ 3 - 4944 * u ^ 4 - 6444 * u ^ 5 -
            4944 * u ^ 6 - 2364 * u ^ 7 - 828 * u ^ 8 - 254 * u ^ 9 - 52 * u ^ 10) / P4 ^ 3 +
          2 * Q4 * (27 * u * (1 - u) ^ 2 * D - 3 * u ^ 2 * (1 - u) ^ 4) / P4 ^ 3) -
      u * (aperyOdeB2 u * (-2 * u * (13 + 48 * u + 69 * u ^ 2 + 64 * u ^ 3 + 69 * u ^ 4 +
        48 * u ^ 5 + 13 * u ^ 6) / P4 ^ 2) + aperyOdeB1 u * (2 * Q4 / P4)) = 0
    field_simp [hP4]; dsimp [P4, D, Q4, aperyOdeB2, aperyOdeB1]; ring
  rw [hf3_at, hf2_ev.self_of_nhds, hf1_ev.self_of_nhds, hE3_eq]
  change aperyOdeA3 u * (aperyModDDR u * E1 z₀ + 3 * aperyModR u * aperyModDR u * E2 z₀ +
      aperyModR u ^ 3 * (((51 * z₀ - 3 * z₀ ^ 2) * E2 z₀ + (27 * z₀ - 3 * z₀ ^ 2) * E1 z₀ +
        (5 * z₀ - z₀ ^ 2) * E0 z₀) / (4 * Q4 ^ 2 / D ^ 2))) =
    u * (aperyOdeB2 u * (aperyModDR u * E1 z₀ + aperyModR u ^ 2 * E2 z₀) +
      aperyOdeB1 u * (aperyModR u * E1 z₀) + aperyOdeB0 u * E0 z₀)
  linear_combination E0 z₀ * h_e0 + E1 z₀ * h_e1 + E2 z₀ * h_e2

private noncomputable def aperyModM (u : ℝ) : ℝ :=
  (2 + u) * (1 + u) ^ 2 / (2 * (1 + 2 * u) ^ 2)

private noncomputable def aperyModW (u : ℝ) : ℝ :=
  u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3

private noncomputable def aperyModUWP (u : ℝ) : ℝ :=
  2 * u * (1 - u) ^ 2 * (2 + u) ^ 2 / (1 + 2 * u) ^ 4

private noncomputable def aperyModS (u : ℝ) : ℝ :=
  2 * (1 + 2 * u) ^ 2 / ((2 + u) * (1 - u) * (1 + u))

private noncomputable def aperyPhi0 (u : ℝ) : ℝ :=
  ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (aperyModW u)

private noncomputable def aperyPhi1 (u : ℝ) : ℝ :=
  deriv (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1) (aperyModW u)

private lemma hasDerivAt_aperyModW {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    HasDerivAt aperyModW
      (2 * (1 - u) ^ 2 * (2 + u) ^ 2 / (1 + 2 * u) ^ 4) u := by
  obtain ⟨_, _, _, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have h12u3 : (1 + 2 * u) ^ 3 ≠ 0 := pow_ne_zero 3 h12u.ne'
  have hN : HasDerivAt (fun v : ℝ ↦ v * (2 + v) ^ 3) ((2 + u) ^ 3 + u * (3 * (2 + u) ^ 2)) u := by
    simpa [Nat.add_sub_cancel] using
      (hasDerivAt_id' u).fun_mul (((hasDerivAt_id' u).const_add 2).fun_pow 3)
  have hD : HasDerivAt (fun v : ℝ ↦ (1 + 2 * v) ^ 3) (3 * (1 + 2 * u) ^ 2 * 2) u := by
    simpa [Nat.add_sub_cancel] using (((hasDerivAt_id' u).const_mul 2).const_add 1).fun_pow 3
  have hdiv := hN.fun_div hD h12u3
  rw [show aperyModW = fun v : ℝ ↦ v * (2 + v) ^ 3 / (1 + 2 * v) ^ 3 from rfl]
  refine hdiv.congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 h12u3) (pow_ne_zero 4 h12u.ne')]; ring

private lemma eulerOp_aperyPhi0 {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    eulerOp aperyPhi0 u = aperyModUWP u * aperyPhi1 u := by
  have hw := aperyModW_abs_lt_one hu_lo hu_hi
  have hPhi_an : AnalyticAt ℝ (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1) (aperyModW u) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1 (aperyModW u)
      (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, aperyModW]; exact hw)
  have hcomp := hPhi_an.differentiableAt.hasDerivAt.comp u (hasDerivAt_aperyModW hu_lo hu_hi)
  rw [eulerOp, show aperyPhi0 = ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 ∘ aperyModW from rfl,
    hcomp.deriv, aperyPhi1, aperyModUWP]
  ring

private lemma eulerOp_aperyPhi1 {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) (hu0 : u ≠ 0) :
    eulerOp aperyPhi1 u =
      aperyModS u * ((2 * aperyModW u - 1) * aperyPhi1 u + (1 / 4 : ℝ) * aperyPhi0 u) := by
  have hw := aperyModW_abs_lt_one hu_lo hu_hi
  have hw' : |aperyModW u| < 1 := hw
  have hPhi_an := TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1
  have hPhi1_an := (hPhi_an (aperyModW u) (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hw')).deriv
  have hcomp := hPhi1_an.differentiableAt.hasDerivAt.comp u (hasDerivAt_aperyModW hu_lo hu_hi)
  have hode := TauCeti.ordinaryHypergeometric_gaussEquation (1 / 2 : ℝ) (1 / 2) 1
    (fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (x := aperyModW u) (by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_one.mpr hw').trans_le
        (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) (1 / 2) 1))
  obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have h1mw : 1 - aperyModW u = (1 - u) ^ 3 * (1 + u) / (1 + 2 * u) ^ 3 := by
    rw [aperyModW, one_sub_div (pow_ne_zero 3 h12u.ne')]
    rw [div_eq_div_iff (pow_ne_zero 3 h12u.ne') (pow_ne_zero 3 h12u.ne')]; ring
  have hw_ne : aperyModW u ≠ 0 := by
    rw [aperyModW]
    exact div_ne_zero (mul_ne_zero hu0 (pow_ne_zero 3 h2u.ne')) (pow_ne_zero 3 h12u.ne')
  have h1mw_ne : 1 - aperyModW u ≠ 0 := by
    rw [h1mw]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 h1mu.ne') h1u.ne') (pow_ne_zero 3 h12u.ne')
  have hd2 : deriv (deriv (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1)) (aperyModW u) =
      ((2 * aperyModW u - 1) * aperyPhi1 u + (1 / 4 : ℝ) * aperyPhi0 u) /
        (aperyModW u * (1 - aperyModW u)) := by
    refine eq_div_of_mul_eq (mul_ne_zero hw_ne h1mw_ne) ?_
    change aperyModW u * (1 - aperyModW u) * _ + (1 - (1 / 2 + 1 / 2 + 1) * aperyModW u) *
      aperyPhi1 u - (1 / 2 : ℝ) * (1 / 2) * aperyPhi0 u = 0 at hode
    linear_combination hode
  rw [eulerOp, show aperyPhi1 = deriv (ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1) ∘ aperyModW
    from rfl, hcomp.deriv, hd2]
  have hfac : u * (2 * (1 - u) ^ 2 * (2 + u) ^ 2 / (1 + 2 * u) ^ 4) /
      (aperyModW u * (1 - aperyModW u)) = aperyModS u := by
    rw [h1mw, aperyModW, aperyModS]; field_simp [hu0, h2u.ne', h1mu.ne', h1u.ne', h12u.ne']
  rw [← hfac]
  change u * (((2 * aperyModW u - 1) * aperyPhi1 u + (1 / 4 : ℝ) * aperyPhi0 u) / _ * _) =
    _ * ((2 * aperyModW u - 1) * aperyPhi1 u + (1 / 4 : ℝ) * aperyPhi0 u)
  ring

private lemma eulerOp_quad_form {A B C : ℝ → ℝ} {A' B' C' u : ℝ}
    (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) (hu0 : u ≠ 0)
    (hA : HasDerivAt A A' u) (hB : HasDerivAt B B' u) (hC : HasDerivAt C C' u) :
    eulerOp (fun v ↦ A v * aperyPhi0 v ^ 2 + B v * aperyPhi0 v * aperyPhi1 v +
        C v * aperyPhi1 v ^ 2) u =
      (u * A' + B u * (aperyModS u / 4)) * aperyPhi0 u ^ 2 +
        (2 * A u * aperyModUWP u + u * B' + B u * aperyModS u * (2 * aperyModW u - 1) +
          C u * (aperyModS u / 2)) * aperyPhi0 u * aperyPhi1 u +
        (B u * aperyModUWP u + u * C' + 2 * C u * aperyModS u * (2 * aperyModW u - 1)) *
          aperyPhi1 u ^ 2 := by
  have hw := aperyModW_abs_lt_one hu_lo hu_hi
  have hPhi0_an := TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1
    (aperyModW u) (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, aperyModW]; exact hw)
  have hW_d := hasDerivAt_aperyModW hu_lo hu_hi
  have h0_d : HasDerivAt aperyPhi0 (deriv aperyPhi0 u) u :=
    (hPhi0_an.differentiableAt.hasDerivAt.comp u hW_d).differentiableAt.hasDerivAt
  have h1_d : HasDerivAt aperyPhi1 (deriv aperyPhi1 u) u :=
    (hPhi0_an.deriv.differentiableAt.hasDerivAt.comp u hW_d).differentiableAt.hasDerivAt
  have htot := ((hA.fun_mul (h0_d.fun_pow 2)).fun_add ((hB.fun_mul h0_d).fun_mul h1_d)).fun_add
    (hC.fun_mul (h1_d.fun_pow 2))
  have he0 := eulerOp_aperyPhi0 hu_lo hu_hi
  have he1 := eulerOp_aperyPhi1 hu_lo hu_hi hu0
  rw [eulerOp] at he0 he1
  rw [eulerOp, htot.deriv]
  linear_combination
    (2 * A u * aperyPhi0 u + B u * aperyPhi1 u) * he0 +
      (B u * aperyPhi0 u + 2 * C u * aperyPhi1 u) * he1

private lemma hasDerivAt_div_one_add_two_mul_pow {N : ℝ → ℝ} {N' u : ℝ} (c : ℝ) (k : ℕ)
    (h12u : 1 + 2 * u ≠ 0) (hc : c ≠ 0) (hN : HasDerivAt N N' u) :
    HasDerivAt (fun v ↦ N v / (c * (1 + 2 * v) ^ k))
      ((N' * (1 + 2 * u) - 2 * (k : ℝ) * N u) / (c * (1 + 2 * u) ^ (k + 1))) u := by
  have hD : HasDerivAt (fun v : ℝ ↦ c * (1 + 2 * v) ^ k)
      (c * ((k : ℝ) * (1 + 2 * u) ^ (k - 1) * 2)) u := by
    simpa using ((((hasDerivAt_id' u).const_mul 2).const_add 1).fun_pow k).const_mul c
  have hden : c * (1 + 2 * u) ^ k ≠ 0 := mul_ne_zero hc (pow_ne_zero k h12u)
  refine (hN.fun_div hD hden).congr_deriv ?_
  rcases k with _ | m
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add, pow_one]
    field_simp [h12u, hc]; ring
  · rw [show m + 1 - 1 = m by omega,
      div_eq_div_iff (pow_ne_zero 2 hden) (mul_ne_zero hc (pow_ne_zero _ h12u))]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ (1 + 2 * u) m]; ring

private lemma hasDerivAt_aperyModM {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    HasDerivAt aperyModM ((1 + u) * (u - 1) * (2 * u + 3) / (2 * (1 + 2 * u) ^ 3)) u := by
  obtain ⟨_, _, _, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hN : HasDerivAt (fun w ↦ (2 + w) * (1 + w) ^ 2)
      ((1 + u) ^ 2 + (2 + u) * (2 * (1 + u))) u := by
    simpa [Nat.add_sub_cancel, pow_one] using
      ((hasDerivAt_id' u).const_add 2).fun_mul (((hasDerivAt_id' u).const_add 1).fun_pow 2)
  refine (hasDerivAt_div_one_add_two_mul_pow (2 : ℝ) 2 h12u.ne' (by norm_num) hN).congr_deriv ?_
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

private lemma aperyMod_g_satisfies_ode {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16)
    (hu0 : u ≠ 0) :
    let g := fun v ↦ aperyModM v * aperyPhi0 v ^ 2
    aperyOdeA3 u * (eulerOp^[3] g u) =
      u * (aperyOdeB2 u * (eulerOp^[2] g u) + aperyOdeB1 u * eulerOp g u + aperyOdeB0 u * g u) := by
  intro g
  set g10 : ℝ → ℝ := fun v ↦ v * (v - 1) * (v + 1) * (2 * v + 3) / (2 * (1 + 2 * v) ^ 3)
  set g11 : ℝ → ℝ := fun v ↦ 2 * v * (1 + v) ^ 2 * (1 - v) ^ 2 * (2 + v) ^ 3 / (1 + 2 * v) ^ 6
  set g20 : ℝ → ℝ := fun v ↦ (5 * v + 16 * v ^ 2 + 7 * v ^ 3 + 2 * v ^ 5) / (2 * (1 + 2 * v) ^ 4)
  set g21 : ℝ → ℝ := fun v ↦ v ^ 2 * (8 + 120 * v + 146 * v ^ 2 - 68 * v ^ 3 - 160 * v ^ 4 -
    56 * v ^ 5 + 6 * v ^ 6 + 4 * v ^ 7) / (1 + 2 * v) ^ 7
  set g22 : ℝ → ℝ := fun v ↦ 4 * v ^ 2 * (1 - v) ^ 4 * (1 + v) ^ 2 * (2 + v) ^ 5 / (1 + 2 * v) ^ 10
  have hg1_formula : ∀ v, -1 / 64 < v → v < 1 / 16 → v ≠ 0 →
      eulerOp g v = g10 v * aperyPhi0 v ^ 2 + g11 v * aperyPhi0 v * aperyPhi1 v := by
    intro v hv_lo hv_hi hv0
    have hqd := eulerOp_quad_form hv_lo hv_hi hv0 (hasDerivAt_aperyModM hv_lo hv_hi)
      (hasDerivAt_const v (0 : ℝ)) (hasDerivAt_const v (0 : ℝ))
    rw [show (fun w ↦ aperyModM w * aperyPhi0 w ^ 2 + 0 * aperyPhi0 w * aperyPhi1 w +
      0 * aperyPhi1 w ^ 2) = g by ext w; simp [g]] at hqd; rw [hqd]
    obtain ⟨_, _, _, h12v⟩ := aperyModT_pos_den hv_lo hv_hi
    simp only [aperyModM, aperyModUWP, g10, g11]
    have hc0 : v * ((1 + v) * (v - 1) * (2 * v + 3) / (2 * (1 + 2 * v) ^ 3)) +
        0 * (aperyModS v / 4) = v * (v - 1) * (v + 1) * (2 * v + 3) / (2 * (1 + 2 * v) ^ 3) := by
      field_simp [h12v.ne']; ring
    have hc1 : 2 * ((2 + v) * (1 + v) ^ 2 / (2 * (1 + 2 * v) ^ 2)) *
          (2 * v * (1 - v) ^ 2 * (2 + v) ^ 2 / (1 + 2 * v) ^ 4) +
        v * 0 + 0 * aperyModS v * (2 * aperyModW v - 1) + 0 * (aperyModS v / 2) =
        2 * v * (1 + v) ^ 2 * (1 - v) ^ 2 * (2 + v) ^ 3 / (1 + 2 * v) ^ 6 := by
      field_simp [h12v.ne']; ring
    rw [hc0, hc1]; ring
  have hg10_deriv : ∀ v, -1 / 64 < v → v < 1 / 16 →
      HasDerivAt g10 (((-3 - 4 * v + 9 * v ^ 2 + 8 * v ^ 3) * (1 + 2 * v) -
        2 * (3 : ℝ) * (v * (v - 1) * (v + 1) * (2 * v + 3))) / (2 * (1 + 2 * v) ^ 4)) v := by
    intro v hv_lo hv_hi; obtain ⟨_, _, _, h12v⟩ := aperyModT_pos_den hv_lo hv_hi
    have hN : HasDerivAt (fun w ↦ w * (w - 1) * (w + 1) * (2 * w + 3))
        (-3 - 4 * v + 9 * v ^ 2 + 8 * v ^ 3) v :=
      ((((hasDerivAt_id' v).fun_mul ((hasDerivAt_id' v).sub_const 1)).fun_mul
        ((hasDerivAt_id' v).add_const 1)).fun_mul
        (((hasDerivAt_id' v).const_mul 2).add_const 3)).congr_deriv (by ring)
    exact hasDerivAt_div_one_add_two_mul_pow (2 : ℝ) 3 h12v.ne' (by norm_num) hN
  have hg11_deriv : ∀ v, -1 / 64 < v → v < 1 / 16 →
      HasDerivAt g11 (((16 + 48 * v - 60 * v ^ 2 - 184 * v ^ 3 - 40 * v ^ 4 + 120 * v ^ 5 +
          84 * v ^ 6 + 16 * v ^ 7) * (1 + 2 * v) -
        2 * (6 : ℝ) * (2 * v * (1 + v) ^ 2 * (1 - v) ^ 2 * (2 + v) ^ 3)) / (1 + 2 * v) ^ 7) v := by
    intro v hv_lo hv_hi; obtain ⟨_, _, _, h12v⟩ := aperyModT_pos_den hv_lo hv_hi
    have hN : HasDerivAt (fun w ↦ 2 * w * (1 + w) ^ 2 * (1 - w) ^ 2 * (2 + w) ^ 3)
        (16 + 48 * v - 60 * v ^ 2 - 184 * v ^ 3 - 40 * v ^ 4 + 120 * v ^ 5 +
          84 * v ^ 6 + 16 * v ^ 7) v :=
      ((((((hasDerivAt_id' v).const_mul 2).fun_mul (((hasDerivAt_id' v).const_add 1).fun_pow 2)
        ).fun_mul (((hasDerivAt_id' v).const_sub 1).fun_pow 2)).fun_mul
        (((hasDerivAt_id' v).const_add 2).fun_pow 3))).congr_deriv (by ring)
    simpa [g11] using hasDerivAt_div_one_add_two_mul_pow (1 : ℝ) 6 h12v.ne' one_ne_zero hN
  have hg2_formula : ∀ v, -1 / 64 < v → v < 1 / 16 → v ≠ 0 →
      eulerOp^[2] g v =
        g20 v * aperyPhi0 v ^ 2 + g21 v * aperyPhi0 v * aperyPhi1 v + g22 v * aperyPhi1 v ^ 2 := by
    intro v hv_lo hv_hi hv0
    have hnhd : eulerOp g =ᶠ[𝓝 v]
        fun w ↦ g10 w * aperyPhi0 w ^ 2 + g11 w * aperyPhi0 w * aperyPhi1 w := by
      filter_upwards [(isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ⟨⟨hv_lo, hv_hi⟩, hv0⟩]
        with w hw; exact hg1_formula w hw.1.1 hw.1.2 hw.2
    change eulerOp (eulerOp g) v = _; rw [eulerOp_eq_of_eventuallyEq hnhd]
    have hqd := eulerOp_quad_form hv_lo hv_hi hv0 (hg10_deriv v hv_lo hv_hi)
      (hg11_deriv v hv_lo hv_hi) (hasDerivAt_const v (0 : ℝ))
    rw [show (fun w ↦ g10 w * aperyPhi0 w ^ 2 + g11 w * aperyPhi0 w * aperyPhi1 w +
      0 * aperyPhi1 w ^ 2) = fun w ↦ g10 w * aperyPhi0 w ^ 2 + g11 w * aperyPhi0 w * aperyPhi1 w
      by ext w; ring] at hqd; rw [hqd]
    obtain ⟨h2v, h1v, h1mv, h12v⟩ := aperyModT_pos_den hv_lo hv_hi
    have hc0 : v * (((-3 - 4 * v + 9 * v ^ 2 + 8 * v ^ 3) * (1 + 2 * v) -
          2 * 3 * (v * (v - 1) * (v + 1) * (2 * v + 3))) / (2 * (1 + 2 * v) ^ 4)) +
        g11 v * (aperyModS v / 4) = g20 v := by
      simp only [g11, g20, aperyModS]; field_simp [h2v.ne', h1v.ne', h1mv.ne', h12v.ne']; ring
    have hc1 : 2 * g10 v * aperyModUWP v +
        v * (((16 + 48 * v - 60 * v ^ 2 - 184 * v ^ 3 - 40 * v ^ 4 + 120 * v ^ 5 + 84 * v ^ 6 +
            16 * v ^ 7) * (1 + 2 * v) -
          2 * 6 * (2 * v * (1 + v) ^ 2 * (1 - v) ^ 2 * (2 + v) ^ 3)) / (1 + 2 * v) ^ 7) +
        g11 v * aperyModS v * (2 * aperyModW v - 1) + 0 * (aperyModS v / 2) = g21 v := by
      simp only [g10, g11, g21, aperyModUWP, aperyModS, aperyModW]
      field_simp [h2v.ne', h1v.ne', h1mv.ne', h12v.ne']; ring
    have hc2 : g11 v * aperyModUWP v + v * 0 + 2 * 0 * aperyModS v * (2 * aperyModW v - 1) =
        g22 v := by simp only [g11, g22, aperyModUWP]; field_simp [h12v.ne']; ring
    rw [hc0, hc1, hc2]
  obtain ⟨h2u, h1u, h1mu, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hg20_deriv : HasDerivAt g20
      (((5 + 32 * u + 21 * u ^ 2 + 10 * u ^ 4) * (1 + 2 * u) -
        2 * (4 : ℝ) * (5 * u + 16 * u ^ 2 + 7 * u ^ 3 + 2 * u ^ 5)) / (2 * (1 + 2 * u) ^ 5)) u := by
    have hN : HasDerivAt (fun v ↦ 5 * v + 16 * v ^ 2 + 7 * v ^ 3 + 2 * v ^ 5)
        (5 + 32 * u + 21 * u ^ 2 + 10 * u ^ 4) u :=
      (((((hasDerivAt_id' u).const_mul 5).add ((hasDerivAt_pow 2 u).const_mul 16)).add
        ((hasDerivAt_pow 3 u).const_mul 7)).add ((hasDerivAt_pow 5 u).const_mul 2)).congr_deriv
        (by ring)
    exact hasDerivAt_div_one_add_two_mul_pow (2 : ℝ) 4 h12u.ne' (by norm_num) hN
  have hg21_deriv : HasDerivAt g21
      (((16 * u + 360 * u ^ 2 + 584 * u ^ 3 - 340 * u ^ 4 - 960 * u ^ 5 - 392 * u ^ 6 +
          48 * u ^ 7 + 36 * u ^ 8) * (1 + 2 * u) -
        2 * (7 : ℝ) * (u ^ 2 * (8 + 120 * u + 146 * u ^ 2 - 68 * u ^ 3 - 160 * u ^ 4 -
          56 * u ^ 5 + 6 * u ^ 6 + 4 * u ^ 7))) / (1 + 2 * u) ^ 8) u := by
    have ha := (hasDerivAt_const u 8).fun_add ((hasDerivAt_id' u).const_mul 120)
    have hb := ((ha.fun_add ((hasDerivAt_pow 2 u).const_mul 146)).fun_sub
      ((hasDerivAt_pow 3 u).const_mul 68)).fun_sub ((hasDerivAt_pow 4 u).const_mul 160)
    have hc := ((hb.fun_sub ((hasDerivAt_pow 5 u).const_mul 56)).fun_add
      ((hasDerivAt_pow 6 u).const_mul 6)).fun_add ((hasDerivAt_pow 7 u).const_mul 4)
    have hN : HasDerivAt (fun v ↦ v ^ 2 * (8 + 120 * v + 146 * v ^ 2 - 68 * v ^ 3 -
          160 * v ^ 4 - 56 * v ^ 5 + 6 * v ^ 6 + 4 * v ^ 7))
        (16 * u + 360 * u ^ 2 + 584 * u ^ 3 - 340 * u ^ 4 - 960 * u ^ 5 - 392 * u ^ 6 +
          48 * u ^ 7 + 36 * u ^ 8) u := ((hasDerivAt_pow 2 u).fun_mul hc).congr_deriv (by ring)
    simpa [g21] using hasDerivAt_div_one_add_two_mul_pow (1 : ℝ) 7 h12u.ne' one_ne_zero hN
  have hg22_deriv : HasDerivAt g22
      ((4 * u * (1 - u) ^ 3 * (1 + u) * (2 + u) ^ 4 * (4 + 3 * u - 18 * u ^ 2 - 13 * u ^ 3) *
          (1 + 2 * u) -
        2 * (10 : ℝ) * (4 * u ^ 2 * (1 - u) ^ 4 * (1 + u) ^ 2 * (2 + u) ^ 5)) /
        (1 + 2 * u) ^ 11) u := by
    have hN : HasDerivAt (fun v ↦ 4 * v ^ 2 * (1 - v) ^ 4 * (1 + v) ^ 2 * (2 + v) ^ 5)
        (4 * u * (1 - u) ^ 3 * (1 + u) * (2 + u) ^ 4 * (4 + 3 * u - 18 * u ^ 2 - 13 * u ^ 3)) u :=
      ((((((hasDerivAt_pow 2 u).const_mul 4).fun_mul (((hasDerivAt_id' u).const_sub 1).fun_pow 4)
        ).fun_mul (((hasDerivAt_id' u).const_add 1).fun_pow 2)).fun_mul
        (((hasDerivAt_id' u).const_add 2).fun_pow 5))).congr_deriv (by ring)
    simpa [g22] using hasDerivAt_div_one_add_two_mul_pow (1 : ℝ) 10 h12u.ne' one_ne_zero hN
  have hg2_nhd : eulerOp^[2] g =ᶠ[𝓝 u]
      fun v ↦ g20 v * aperyPhi0 v ^ 2 + g21 v * aperyPhi0 v * aperyPhi1 v +
        g22 v * aperyPhi1 v ^ 2 := by
    filter_upwards [(isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ⟨⟨hu_lo, hu_hi⟩, hu0⟩] with v hv
    exact hg2_formula v hv.1.1 hv.1.2 hv.2
  have hg3_at := (eulerOp_eq_of_eventuallyEq hg2_nhd).trans
    (eulerOp_quad_form hu_lo hu_hi hu0 hg20_deriv hg21_deriv hg22_deriv)
  change eulerOp^[3] g u = _ at hg3_at
  rw [hg3_at, hg2_formula u hu_lo hu_hi hu0, hg1_formula u hu_lo hu_hi hu0]
  set q : ℝ := 1 + 2 * u
  have hq : q ≠ 0 := h12u.ne'
  have hc0 : aperyOdeA3 u * (u * (((5 + 32 * u + 21 * u ^ 2 + 10 * u ^ 4) * q -
          2 * 4 * (5 * u + 16 * u ^ 2 + 7 * u ^ 3 + 2 * u ^ 5)) / (2 * q ^ 5)) +
        g21 u * (aperyModS u / 4)) -
      u * (aperyOdeB2 u * g20 u + aperyOdeB1 u * g10 u + aperyOdeB0 u * aperyModM u) = 0 := by
    dsimp only [aperyOdeA3, aperyOdeB2, aperyOdeB1, aperyOdeB0, g21, g20, g10, aperyModS, aperyModM]
    rw [show 1 + 2 * u = q from rfl]
    field_simp [h2u.ne', h1u.ne', h1mu.ne', hq]; dsimp only [q]; ring
  have hc1 : aperyOdeA3 u * (2 * g20 u * aperyModUWP u +
        u * (((16 * u + 360 * u ^ 2 + 584 * u ^ 3 - 340 * u ^ 4 - 960 * u ^ 5 - 392 * u ^ 6 +
            48 * u ^ 7 + 36 * u ^ 8) * q -
          2 * 7 * (u ^ 2 * (8 + 120 * u + 146 * u ^ 2 - 68 * u ^ 3 - 160 * u ^ 4 - 56 * u ^ 5 +
            6 * u ^ 6 + 4 * u ^ 7))) / q ^ 8) +
        g21 u * aperyModS u * (2 * aperyModW u - 1) + g22 u * (aperyModS u / 2)) -
      u * (aperyOdeB2 u * g21 u + aperyOdeB1 u * g11 u) = 0 := by
    dsimp only [aperyOdeA3, aperyOdeB2, aperyOdeB1, g20, g21, g22, g11, aperyModUWP, aperyModS,
      aperyModW]
    rw [show 1 + 2 * u = q from rfl]
    field_simp [h2u.ne', h1u.ne', h1mu.ne', hq]; dsimp only [q]; ring
  have hc2 : aperyOdeA3 u * (g21 u * aperyModUWP u +
        u * ((4 * u * (1 - u) ^ 3 * (1 + u) * (2 + u) ^ 4 *
            (4 + 3 * u - 18 * u ^ 2 - 13 * u ^ 3) * q -
          2 * 10 * (4 * u ^ 2 * (1 - u) ^ 4 * (1 + u) ^ 2 * (2 + u) ^ 5)) / q ^ 11) +
        2 * g22 u * aperyModS u * (2 * aperyModW u - 1)) - u * (aperyOdeB2 u * g22 u) = 0 := by
    dsimp only [aperyOdeA3, aperyOdeB2, g21, g22, aperyModUWP, aperyModS, aperyModW]
    rw [show 1 + 2 * u = q from rfl]
    field_simp [h2u.ne', h1u.ne', h1mu.ne', hq]; dsimp only [q]; ring
  linear_combination aperyPhi0 u ^ 2 * hc0 + aperyPhi0 u * aperyPhi1 u * hc1 +
    aperyPhi1 u ^ 2 * hc2

/-- **Modular pullback identity for the Apéry generating series**: for $-1/64 < u < 1/16$,
$$F_A\!\left(\frac{u(1 - u)^2}{(2 + u)(1 + u)^2 (1 + 2u)}\right)
  = \frac{(2 + u)(1 + u)^2}{2 (1 + 2u)^2} \,
    {}_2F_1\!\left(\frac{1}{2}, \frac{1}{2}; 1; \frac{u (2 + u)^3}{(1 + 2u)^3}\right)^{\!2}.$$ -/
theorem aperyGeneratingSeries_aperyModT {u : ℝ} (hu_lo : -1 / 64 < u) (hu_hi : u < 1 / 16) :
    aperyGeneratingSeries (aperyModT u) =
      (2 + u) * (1 + u) ^ 2 / (2 * (1 + 2 * u) ^ 2) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
          (u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3) ^ 2 := by
  let f : ℝ → ℝ := fun v ↦ aperyGeneratingSeries (aperyModT v)
  let g : ℝ → ℝ := fun v ↦ aperyModM v * aperyPhi0 v ^ 2
  let W : ℝ → ℝ := fun v ↦ f v - g v
  have hf_an : AnalyticOnNhd ℝ f (Set.Ioo (-1 / 64) (1 / 16)) := fun v hv ↦ by
    have hv_t := abs_lt.mp (aperyModT_abs_lt hv.1 hv.2)
    obtain ⟨h2v, h1v, _, h12v⟩ := aperyModT_pos_den hv.1 hv.2
    exact (analyticOnNhd_aperyGeneratingSeries (aperyModT v) ⟨by linarith [hv_t.1], hv_t.2⟩).comp
      (by rw [show aperyModT = _ from funext aperyModT_def]
          exact AnalyticAt.div (by fun_prop) (by fun_prop) (by positivity))
  have hg_an : AnalyticOnNhd ℝ g (Set.Ioo (-1 / 64) (1 / 16)) := fun v hv ↦ by
    have hvw := aperyModW_abs_lt_one hv.1 hv.2
    have hPhi := TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 : ℝ) (1 / 2) 1 (aperyModW v)
      (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, aperyModW]; exact hvw)
    obtain ⟨h2v, h1v, _, h12v⟩ := aperyModT_pos_den hv.1 hv.2
    exact (by unfold aperyModM; exact AnalyticAt.div (by fun_prop) (by fun_prop) (by positivity) :
        AnalyticAt ℝ aperyModM v).mul
      ((hPhi.comp (by unfold aperyModW
                      exact AnalyticAt.div (by fun_prop) (by fun_prop) (by positivity))).fun_pow 2)
  have hW_an : AnalyticOnNhd ℝ W (Set.Ioo (-1 / 64) (1 / 16)) := hf_an.sub hg_an
  have hW0 : W 0 = 0 := by simp [W, f, g, aperyModM, aperyPhi0, aperyModW]
  have hode_W : ∀ᶠ v in 𝓝[≠] (0 : ℝ),
      aperyOdeA3 v * (eulerOp^[3] W v) =
        v * (aperyOdeB2 v * (eulerOp^[2] W v) + aperyOdeB1 v * eulerOp W v +
          aperyOdeB0 v * W v) := by
    have hopen : IsOpen (Set.Ioo (-1 / 64 : ℝ) (1 / 16)) := isOpen_Ioo
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hopen.mem_nhds (by constructor <;> norm_num))] with v hv0 hv
    have hnhd : Set.Ioo (-1 / 64 : ℝ) (1 / 16) ∈ 𝓝 v := hopen.mem_nhds hv
    have hW1_ev : eulerOp W =ᶠ[𝓝 v] fun w ↦ eulerOp f w - eulerOp g w := by
      filter_upwards [hnhd] with w hw
      rw [eulerOp, eulerOp, eulerOp, show W = fun x ↦ f x - g x from rfl,
        deriv_fun_sub (hf_an w hw).differentiableAt (hg_an w hw).differentiableAt]; ring
    have hW2_ev : eulerOp^[2] W =ᶠ[𝓝 v] fun w ↦ eulerOp^[2] f w - eulerOp^[2] g w := by
      filter_upwards [hW1_ev.eventually_nhds, hnhd] with w h1w hw
      change eulerOp (eulerOp W) w = eulerOp (eulerOp f) w - eulerOp (eulerOp g) w
      rw [eulerOp_eq_of_eventuallyEq h1w, eulerOp, eulerOp, eulerOp]
      have hfd : DifferentiableAt ℝ (eulerOp f) w :=
        (analyticAt_id.fun_mul (hf_an w hw).deriv).differentiableAt
      have hgd : DifferentiableAt ℝ (eulerOp g) w :=
        (analyticAt_id.fun_mul (hg_an w hw).deriv).differentiableAt
      rw [deriv_fun_sub hfd hgd]; ring
    have hW3_at : eulerOp^[3] W v = eulerOp^[3] f v - eulerOp^[3] g v := by
      change eulerOp (eulerOp^[2] W) v = eulerOp (eulerOp^[2] f) v - eulerOp (eulerOp^[2] g) v
      rw [eulerOp_eq_of_eventuallyEq hW2_ev, eulerOp, eulerOp, eulerOp]
      have hfd : DifferentiableAt ℝ (eulerOp^[2] f) v :=
        (analyticAt_id.fun_mul (analyticAt_id.fun_mul (hf_an v hv).deriv).deriv).differentiableAt
      have hgd : DifferentiableAt ℝ (eulerOp^[2] g) v :=
        (analyticAt_id.fun_mul (analyticAt_id.fun_mul (hg_an v hv).deriv).deriv).differentiableAt
      rw [deriv_fun_sub hfd hgd]; ring
    rw [hW3_at, hW2_ev.self_of_nhds, hW1_ev.self_of_nhds]
    linear_combination aperyMod_f_satisfies_ode hv.1 hv.2 -
      aperyMod_g_satisfies_ode hv.1 hv.2 (Set.mem_compl_singleton_iff.mp hv0)
  exact sub_eq_zero.mp (eqOn_zero_of_regular_singular_euler_ode_three hW_an
    (by unfold aperyOdeA3; fun_prop) (by unfold aperyOdeB2; fun_prop)
    (by unfold aperyOdeB1; fun_prop) (by unfold aperyOdeB0; fun_prop)
    hW0 (by unfold aperyOdeA3; norm_num) hode_W u ⟨hu_lo, hu_hi⟩)

/-- **Complete elliptic integral representation of the modular pullback** on $0 \le u < 1/16$:
$$F_A(\mathrm{aperyModT}(u))
  = \frac{(2 + u)(1 + u)^2}{2 (1 + 2u)^2}
    \left(\frac{2}{\pi} K\!\left(\sqrt{\frac{u (2 + u)^3}{(1 + 2u)^3}}\right)\right)^{\!2}.$$ -/
theorem aperyGeneratingSeries_aperyModT_eq_legendreK {u : ℝ} (hu0 : 0 ≤ u) (hu_hi : u < 1 / 16) :
    aperyGeneratingSeries (aperyModT u) =
      (2 + u) * (1 + u) ^ 2 / (2 * (1 + 2 * u) ^ 2) *
        (2 / Real.pi *
          TauCeti.Real.legendreK (Real.sqrt (u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3))) ^ 2 := by
  have hu_lo : -1 / 64 < u := by linarith
  have hw_lt : |u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3| < 1 := aperyModW_abs_lt_one hu_lo hu_hi
  obtain ⟨h2u, _, _, h12u⟩ := aperyModT_pos_den hu_lo hu_hi
  have hsq : Real.sqrt (u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3) ^ 2 =
      u * (2 + u) ^ 3 / (1 + 2 * u) ^ 3 := Real.sq_sqrt (by positivity)
  have hK := TauCeti.Real.legendreK_eq_ordinaryHypergeometric
    (by rw [hsq]; exact (abs_lt.mp hw_lt).2)
  rw [aperyGeneratingSeries_aperyModT hu_lo hu_hi, hK, hsq]
  field_simp [Real.pi_ne_zero]

end Real

namespace NumberTheory

/-! ### 3. Chan–Zudilin Ramanujan–Sato $1/\pi$ Series -/

private lemma sqrt_two_sub_one_bounds :
    0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma legendreK_mul_legendreEc_singular_two :
    let l₀ := Real.sqrt 2 - 1
    TauCeti.Real.legendreK l₀ * TauCeti.Real.legendreEc l₀ =
      Real.sqrt 2 / 2 * TauCeti.Real.legendreK l₀ ^ 2 + Real.pi / (4 * Real.sqrt 2) := by
  intro l₀
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ⟨hl0_pos, hl0_lt⟩ := sqrt_two_sub_one_bounds
  have hmod : 2 * Real.sqrt l₀ / (1 + l₀) = Real.sqrt (1 - l₀ ^ 2) := by
    have h1l : 0 < 1 + l₀ := by linarith
    have h1ml : 0 < 1 - l₀ ^ 2 := by nlinarith
    have hsq : (2 * Real.sqrt l₀ / (1 + l₀)) ^ 2 = Real.sqrt (1 - l₀ ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hl0_pos.le, Real.sq_sqrt h1ml.le,
        div_eq_iff (pow_ne_zero 2 h1l.ne')]
      have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2_sq]
      have hs4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2_sq]; norm_num
      dsimp [l₀]; ring_nf; rw [hs3, hs4]; ring
    have hnn1 : 0 ≤ 2 * Real.sqrt l₀ / (1 + l₀) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (1 - l₀ ^ 2) := Real.sqrt_nonneg _
    nlinarith
  have hK_landen := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hl0_pos.le hl0_lt
  have hE_landen := TauCeti.Real.legendreEc_two_mul_sqrt_div_one_add hl0_pos.le hl0_lt
  have hrel := TauCeti.Real.legendre_relation hl0_pos hl0_lt
  rw [hmod] at hK_landen hE_landen; rw [hK_landen, hE_landen] at hrel
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [show 1 + l₀ = Real.sqrt 2 by dsimp [l₀]; ring,
    show 1 - l₀ ^ 2 = 2 * Real.sqrt 2 - 2 by dsimp [l₀]; linear_combination -hs2_sq] at hrel
  have hrel_s := congrArg (· * Real.sqrt 2) hrel
  have hterm : (2 * TauCeti.Real.legendreEc l₀ - (2 * Real.sqrt 2 - 2) *
      TauCeti.Real.legendreK l₀) / Real.sqrt 2 * TauCeti.Real.legendreK l₀ * Real.sqrt 2 =
      (2 * TauCeti.Real.legendreEc l₀ - (2 * Real.sqrt 2 - 2) *
        TauCeti.Real.legendreK l₀) * TauCeti.Real.legendreK l₀ := by
    rw [mul_right_comm, div_mul_cancel₀ _ hs2_ne]
  rw [sub_mul, add_mul, hterm] at hrel_s
  have hrel' : 2 * Real.sqrt 2 * (TauCeti.Real.legendreK l₀ * TauCeti.Real.legendreEc l₀) -
      2 * TauCeti.Real.legendreK l₀ ^ 2 = Real.pi / 2 := by
    apply mul_right_cancel₀ hs2_ne
    linear_combination hrel_s +
      (TauCeti.Real.legendreK l₀ * TauCeti.Real.legendreEc l₀ +
        TauCeti.Real.legendreK l₀ ^ 2) * hs2_sq
  have hdiff : TauCeti.Real.legendreK l₀ * TauCeti.Real.legendreEc l₀ -
      (Real.sqrt 2 / 2 * TauCeti.Real.legendreK l₀ ^ 2 + Real.pi / (4 * Real.sqrt 2)) = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hs2_ne)
    rw [zero_mul]
    have hmul : (TauCeti.Real.legendreK l₀ * TauCeti.Real.legendreEc l₀ -
        (Real.sqrt 2 / 2 * TauCeti.Real.legendreK l₀ ^ 2 + Real.pi / (4 * Real.sqrt 2))) *
        (4 * Real.sqrt 2) =
        4 * Real.sqrt 2 * (TauCeti.Real.legendreK l₀ * TauCeti.Real.legendreEc l₀) -
          2 * Real.sqrt 2 ^ 2 * TauCeti.Real.legendreK l₀ ^ 2 - Real.pi := by
      field_simp [hs2_ne]; ring
    rw [hmul]
    linear_combination 2 * hrel' - 2 * TauCeti.Real.legendreK l₀ ^ 2 * hs2_sq
  linarith

private noncomputable def q23 (a b c d : ℚ) : ℝ :=
  (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * (Real.sqrt 2 * Real.sqrt 3)

private lemma q23_add (a1 b1 c1 d1 a2 b2 c2 d2 : ℚ) :
    q23 a1 b1 c1 d1 + q23 a2 b2 c2 d2 = q23 (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) := by
  simp only [q23, Rat.cast_add]; ring

private lemma q23_sub (a1 b1 c1 d1 a2 b2 c2 d2 : ℚ) :
    q23 a1 b1 c1 d1 - q23 a2 b2 c2 d2 = q23 (a1 - a2) (b1 - b2) (c1 - c2) (d1 - d2) := by
  simp only [q23, Rat.cast_sub]; ring

private lemma q23_mul (a1 b1 c1 d1 a2 b2 c2 d2 : ℚ) :
    q23 a1 b1 c1 d1 * q23 a2 b2 c2 d2 =
      q23 (a1 * a2 + 2 * b1 * b2 + 3 * c1 * c2 + 6 * d1 * d2)
          (a1 * b2 + b1 * a2 + 3 * c1 * d2 + 3 * d1 * c2)
          (a1 * c2 + 2 * b1 * d2 + c1 * a2 + 2 * d1 * b2)
          (a1 * d2 + b1 * c2 + c1 * b2 + d1 * a2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [q23, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  ring_nf; simp only [hs2, hs3]; ring

private lemma chanZudilin_u0_bounds :
    let u₀ : ℝ := (4 - 3 * Real.sqrt 2) * (5 - 3 * Real.sqrt 3) / 2
    0 < u₀ ∧ u₀ < 1 / 16 := by
  intro u₀
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : 4 < 3 * Real.sqrt 2 := by nlinarith [hs2, Real.sqrt_nonneg 2]
  have h5 : 5 < 3 * Real.sqrt 3 := by nlinarith [hs3, Real.sqrt_nonneg 3]
  have hprod : (4 + 3 * Real.sqrt 2) * (5 + 3 * Real.sqrt 3) > 8 * 10 := by nlinarith
  have hid : u₀ * ((4 + 3 * Real.sqrt 2) * (5 + 3 * Real.sqrt 3)) = 2 := by
    dsimp [u₀]; ring_nf; simp only [hs2, hs3]; norm_num
  exact ⟨by dsimp [u₀]; nlinarith, by nlinarith⟩

/-- Absolute convergence of the Chan–Zudilin Ramanujan–Sato $1/\pi$ series
$\sum_{n=0}^\infty A_n (8n + 4 - \sqrt{6})(5 - 2\sqrt{6})^{2n+1}$. -/
theorem summable_chanZudilin_apery_pi :
    Summable (fun n : ℕ ↦
      (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 - Real.sqrt 6) *
        (5 - 2 * Real.sqrt 6) ^ (2 * n + 1)) := by
  set r : ℝ := 5 - 2 * Real.sqrt 6
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := by
    have : (2 * Real.sqrt 6) ^ 2 < 5 ^ 2 := by linear_combination 4 * hs6_sq
    dsimp [r]; nlinarith [Real.sqrt_nonneg 6]
  have hz0_lt : |r ^ 2| < 1 / 34 := by
    have h1 : 4.8 < 2 * Real.sqrt 6 := by
      have : (4.8 : ℝ) ^ 2 < 24 := by norm_num
      nlinarith [hs6_sq, Real.sqrt_nonneg 6]
    have hr_ub : r < 1 / 5 := by dsimp [r]; linarith
    rw [abs_of_nonneg (sq_nonneg r)]; nlinarith
  refine (((Real.summable_mul_aperyNumber_mul_pow hz0_lt).mul_left (8 * r)).add
    ((Real.summable_aperyNumber_mul_pow hz0_lt).mul_left ((4 - Real.sqrt 6) * r))).congr fun n ↦ ?_
  rw [pow_succ r (2 * n), ← pow_mul, mul_comm 2 n]
  change 8 * r * _ + (4 - Real.sqrt 6) * r * _ = _; ring

private lemma chanZudilin_u0_q23_vals :
    let u₀ : ℝ := (4 - 3 * Real.sqrt 2) * (5 - 3 * Real.sqrt 3) / 2
    Real.aperyModT u₀ = (5 - 2 * Real.sqrt 6) ^ 2 ∧
      u₀ * (2 + u₀) ^ 3 / (1 + 2 * u₀) ^ 3 = (Real.sqrt 2 - 1) ^ 2 ∧
      (2 + u₀) * (1 + u₀) ^ 2 / (2 * (1 + 2 * u₀) ^ 2) = q23 (5 / 3) (-5 / 6) (-2 / 3) (2 / 3) ∧
      (1 + u₀) * (u₀ - 1) * (2 * u₀ + 3) / (2 * (1 + 2 * u₀) ^ 3) =
        q23 (-1 / 18) (-4 / 9) (-1 / 18) (-2 / 9) ∧
      2 * (1 - u₀) ^ 2 * (2 + u₀) ^ 2 / (1 + 2 * u₀) ^ 4 = q23 18 (-10) 10 (-6) ∧
      2 * (1 - u₀) * (1 - 4 * u₀ - 12 * u₀ ^ 2 - 4 * u₀ ^ 3 + u₀ ^ 4) /
          ((2 + u₀) ^ 2 * (1 + u₀) ^ 3 * (1 + 2 * u₀) ^ 2) =
        q23 (-88) (892 / 3) (-728 / 3) 36 := by
  intro u₀
  have ⟨hu0_pos, hu0_lt⟩ := chanZudilin_u0_bounds
  have hu0_lo : -1 / 64 < u₀ := by dsimp [u₀] at *; linarith
  obtain ⟨h2u0, h1u0, _, h12u0⟩ := Real.aperyModT_pos_den hu0_lo hu0_lt
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hu0_q : u₀ = q23 10 (-15 / 2) (-6) (9 / 2) := by dsimp [u₀, q23]; push_cast; ring
  have hr_q : 5 - 2 * Real.sqrt 6 = q23 5 0 0 (-2) := by rw [hs6_eq]; simp [q23]; ring
  have hz0_q : (5 - 2 * Real.sqrt 6) ^ 2 = q23 49 0 0 (-20) := by
    rw [hr_q, pow_two, q23_mul]; norm_num
  have hl0_q : Real.sqrt 2 - 1 = q23 (-1) 1 0 0 := by simp [q23]; ring
  have h1_q : (1 : ℝ) = q23 1 0 0 0 := by simp [q23]
  have h2_q : (2 : ℝ) = q23 2 0 0 0 := by simp [q23]
  have h3_q : (3 : ℝ) = q23 3 0 0 0 := by simp [q23]
  have h4_q : (4 : ℝ) = q23 4 0 0 0 := by simp [q23]
  have h12_q : (12 : ℝ) = q23 12 0 0 0 := by simp [q23]
  set a := 2 + u₀; set b := 1 + u₀; set q := 1 + 2 * u₀
  have ha_q : a = q23 12 (-15 / 2) (-6) (9 / 2) := by dsimp [a]; rw [hu0_q, h2_q, q23_add]; norm_num
  have hb_q : b = q23 11 (-15 / 2) (-6) (9 / 2) := by dsimp [b]; rw [hu0_q, h1_q, q23_add]; norm_num
  have hc_q : 1 - u₀ = q23 (-9) (15 / 2) 6 (-9 / 2) := by rw [hu0_q, h1_q, q23_sub]; norm_num
  have hq_q : q = q23 21 (-15) (-12) 9 := by
    dsimp [q]; rw [hu0_q, h1_q, h2_q, q23_mul, q23_add]; norm_num
  have ha2_q : a ^ 2 = q23 486 (-342) (-279) 198 := by rw [ha_q, pow_two, q23_mul]; norm_num
  have hb2_q : b ^ 2 = q23 463 (-327) (-267) 189 := by rw [hb_q, pow_two, q23_mul]; norm_num
  have hc2_q : (1 - u₀) ^ 2 = q23 423 (-297) (-243) 171 := by rw [hc_q, pow_two, q23_mul]; norm_num
  have hq2_q : q ^ 2 = q23 1809 (-1278) (-1044) 738 := by rw [hq_q, pow_two, q23_mul]; norm_num
  have hq3_q : q ^ 3 = q23 153765 (-108729) (-88776) 62775 := by
    rw [pow_succ, hq2_q, hq_q, q23_mul]; norm_num
  have hq4_q : q ^ 4 = q23 13076721 (-9246636) (-7549848) 5338548 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hq2_q, pow_two, q23_mul]; norm_num
  have hu02_q : u₀ ^ 2 = q23 442 (-312) (-255) 180 := by rw [hu0_q, pow_two, q23_mul]; norm_num
  have hu03_q : u₀ ^ 3 = q23 18550 (-26235 / 2) (-10710) (15147 / 2) := by
    rw [pow_succ, hu02_q, hu0_q, q23_mul]; norm_num
  have hu04_q : u₀ ^ 4 = q23 779527 (-551208) (-450060) 318240 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hu02_q, pow_two, q23_mul]; norm_num
  have hQ4_q : 1 - 4 * u₀ - 12 * u₀ ^ 2 - 4 * u₀ ^ 3 + u₀ ^ 4 =
      q23 699984 (-494964) (-404136) 285768 := by
    rw [hu04_q, hu03_q, hu02_q, hu0_q, h1_q, h4_q, h12_q]
    simp only [q23_add, q23_sub, q23_mul]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.aperyModT_def, div_eq_iff (by positivity)]
    change u₀ * (1 - u₀) ^ 2 = (5 - 2 * Real.sqrt 6) ^ 2 * (a * b ^ 2 * q)
    rw [hc2_q, hu0_q, hz0_q, ha_q, hb2_q, hq_q]; simp only [q23_mul]; norm_num
  · rw [div_eq_iff (pow_ne_zero 3 h12u0.ne')]
    change u₀ * (a ^ 2 * a) = (Real.sqrt 2 - 1) ^ 2 * q ^ 3
    rw [hu0_q, ha2_q, ha_q, hl0_q, hq3_q, pow_two]; simp only [q23_mul]; norm_num
  · rw [div_eq_iff (by positivity), ha_q, hb2_q, hq2_q, h2_q]; simp only [q23_mul]; norm_num
  · rw [div_eq_iff (by positivity), hb_q, hu0_q, hq3_q, h1_q, h2_q, h3_q]
    simp only [q23_add, q23_sub, q23_mul]; norm_num
  · rw [div_eq_iff (by positivity), hc2_q, ha2_q, hq4_q, h2_q]; simp only [q23_mul]; norm_num
  · change 2 * (1 - u₀) * (1 - 4 * u₀ - 12 * u₀ ^ 2 - 4 * u₀ ^ 3 + u₀ ^ 4) /
        (a ^ 2 * (b ^ 2 * b) * q ^ 2) = _
    rw [div_eq_iff (by positivity), hc_q, hQ4_q, ha2_q, hb2_q, hb_q, hq2_q, h2_q]
    simp only [q23_mul]; norm_num

private lemma chanZudilin_u0_coeffs :
    let u₀ : ℝ := (4 - 3 * Real.sqrt 2) * (5 - 3 * Real.sqrt 3) / 2
    let z₀ : ℝ := (5 - 2 * Real.sqrt 6) ^ 2
    let l₀ : ℝ := Real.sqrt 2 - 1
    let d : ℝ := l₀ ^ 2 * (1 - l₀ ^ 2)
    let M0 : ℝ := (2 + u₀) * (1 + u₀) ^ 2 / (2 * (1 + 2 * u₀) ^ 2)
    let Mp0 : ℝ := (1 + u₀) * (u₀ - 1) * (2 * u₀ + 3) / (2 * (1 + 2 * u₀) ^ 3)
    let wp0 : ℝ := 2 * (1 - u₀) ^ 2 * (2 + u₀) ^ 2 / (1 + 2 * u₀) ^ 4
    let zp0 : ℝ := 2 * (1 - u₀) * (1 - 4 * u₀ - 12 * u₀ ^ 2 - 4 * u₀ ^ 3 + u₀ ^ 4) /
      ((2 + u₀) ^ 2 * (1 + u₀) ^ 3 * (1 + 2 * u₀) ^ 2)
    8 * z₀ * (Mp0 + M0 * wp0 * (Real.sqrt 2 / 2 - (1 - l₀ ^ 2)) / d) +
        (4 - Real.sqrt 6) * zp0 * M0 = 0 ∧
      (5 - 2 * Real.sqrt 6) * (8 * z₀ * (M0 * wp0 / d)) = zp0 := by
  intro u₀ z₀ l₀ d M0 Mp0 wp0 zp0
  obtain ⟨_, _, hM0_q, hMp0_q, hwp0_q, hzp0_q⟩ := chanZudilin_u0_q23_vals
  change M0 = _ at hM0_q; change Mp0 = _ at hMp0_q
  change wp0 = _ at hwp0_q; change zp0 = _ at hzp0_q
  have ⟨hl0_pos, hl0_lt⟩ := sqrt_two_sub_one_bounds
  have hd_ne : d ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl0_pos.ne') (by dsimp [l₀]; nlinarith)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hr_q : 5 - 2 * Real.sqrt 6 = q23 5 0 0 (-2) := by rw [hs6_eq]; simp [q23]; ring
  have hz0_q : z₀ = q23 49 0 0 (-20) := by dsimp [z₀]; rw [hr_q, pow_two, q23_mul]; norm_num
  have hl0_q : l₀ = q23 (-1) 1 0 0 := by dsimp [l₀]; simp [q23]; ring
  have hs6_q : Real.sqrt 6 = q23 0 0 0 1 := by rw [hs6_eq]; simp [q23]
  have h1_q : (1 : ℝ) = q23 1 0 0 0 := by simp [q23]
  have h4_q : (4 : ℝ) = q23 4 0 0 0 := by simp [q23]
  have h8_q : (8 : ℝ) = q23 8 0 0 0 := by simp [q23]
  have hl2 : l₀ ^ 2 = q23 3 (-2) 0 0 := by rw [hl0_q, pow_two, q23_mul]; norm_num
  have hd_q : d = q23 (-14) 10 0 0 := by dsimp [d]; rw [hl2, h1_q, q23_sub, q23_mul]; norm_num
  constructor
  · apply mul_right_cancel₀ hd_ne; rw [zero_mul]
    have halg : (8 * z₀ * (Mp0 + M0 * wp0 * (Real.sqrt 2 / 2 - (1 - l₀ ^ 2)) / d) +
          (4 - Real.sqrt 6) * zp0 * M0) * d =
        8 * z₀ * (Mp0 * d + M0 * wp0 * (Real.sqrt 2 / 2 - (1 - l₀ ^ 2))) +
          (4 - Real.sqrt 6) * zp0 * M0 * d := by field_simp [hd_ne]
    have hterm_s2 : Real.sqrt 2 / 2 - (1 - l₀ ^ 2) = q23 2 (-3 / 2) 0 0 := by
      have hs2_half : Real.sqrt 2 / 2 = q23 0 (1 / 2) 0 0 := by simp [q23]; ring
      rw [hs2_half, hl2, h1_q, q23_sub, q23_sub]; norm_num
    rw [halg, hterm_s2, hM0_q, hMp0_q, hwp0_q, hzp0_q, hd_q, hz0_q, hs6_q, h4_q, h8_q]
    simp only [q23_add, q23_sub, q23_mul]; norm_num; simp [q23]
  · apply mul_right_cancel₀ hd_ne
    have halg_l : (5 - 2 * Real.sqrt 6) * (8 * z₀ * (M0 * wp0 / d)) * d =
        (5 - 2 * Real.sqrt 6) * (8 * z₀ * (M0 * wp0)) := by field_simp [hd_ne]
    rw [halg_l, hr_q, hz0_q, hM0_q, hwp0_q, hzp0_q, hd_q, h8_q]; simp only [q23_mul]; norm_num

/-- **Chan–Zudilin Ramanujan–Sato $1/\pi$ series** (Chan–Zudilin, *Mathematika* **56** (2010),
107–117, eq. (6.2)):
$$\sum_{n=0}^\infty A_n (8n + 4 - \sqrt{6})(5 - 2\sqrt{6})^{2n+1} = \frac{1}{\pi \sqrt{2}}.$$ -/
theorem hasSum_chanZudilin_apery_pi :
    HasSum (fun n : ℕ ↦
      (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 - Real.sqrt 6) *
        (5 - 2 * Real.sqrt 6) ^ (2 * n + 1)) (1 / (Real.pi * Real.sqrt 2)) := by
  let u₀ : ℝ := (4 - 3 * Real.sqrt 2) * (5 - 3 * Real.sqrt 3) / 2
  let l₀ : ℝ := Real.sqrt 2 - 1
  have ⟨hu0_pos, hu0_lt⟩ := chanZudilin_u0_bounds
  have hu0_lo : -1 / 64 < u₀ := by dsimp [u₀] at *; linarith
  obtain ⟨h2u0, h1u0, h1mu0, h12u0⟩ := Real.aperyModT_pos_den hu0_lo hu0_lt
  obtain ⟨hmodT_u0, hmodW_u0, -, -, -, -⟩ := chanZudilin_u0_q23_vals
  obtain ⟨hK0_coeff, hpi_coeff⟩ := chanZudilin_u0_coeffs
  have ⟨hl0_pos, hl0_lt⟩ := sqrt_two_sub_one_bounds
  have hsqrt_w0 : Real.sqrt (u₀ * (2 + u₀) ^ 3 / (1 + 2 * u₀) ^ 3) = l₀ := by
    rw [hmodW_u0, Real.sqrt_sq hl0_pos.le]
  have hl0_sq_lt : l₀ ^ 2 < 1 := by nlinarith
  set z₀ : ℝ := (5 - 2 * Real.sqrt 6) ^ 2; set d := l₀ ^ 2 * (1 - l₀ ^ 2)
  set K0 := TauCeti.Real.legendreK l₀; set E0 := TauCeti.Real.legendreEc l₀
  set zp0 : ℝ := 2 * (1 - u₀) * (1 - 4 * u₀ - 12 * u₀ ^ 2 - 4 * u₀ ^ 3 + u₀ ^ 4) /
    ((2 + u₀) ^ 2 * (1 + u₀) ^ 3 * (1 + 2 * u₀) ^ 2)
  set M0 : ℝ := (2 + u₀) * (1 + u₀) ^ 2 / (2 * (1 + 2 * u₀) ^ 2)
  set Mp0 : ℝ := (1 + u₀) * (u₀ - 1) * (2 * u₀ + 3) / (2 * (1 + 2 * u₀) ^ 3)
  set wp0 : ℝ := 2 * (1 - u₀) ^ 2 * (2 + u₀) ^ 2 / (1 + 2 * u₀) ^ 4
  have hLHS_d : HasDerivAt (fun v ↦ Real.aperyGeneratingSeries (Real.aperyModT v))
      (deriv Real.aperyGeneratingSeries (Real.aperyModT u₀) * zp0) u₀ := by
    have hz0_mem := abs_lt.mp (Real.aperyModT_abs_lt hu0_lo hu0_lt)
    exact ((Real.analyticOnNhd_aperyGeneratingSeries (Real.aperyModT u₀)
      ⟨by linarith [hz0_mem.1], hz0_mem.2⟩).differentiableAt.hasDerivAt).comp u₀
      (Real.hasDerivAt_aperyModT hu0_lo hu0_lt)
  have hM_d : HasDerivAt (fun v ↦ (2 + v) * (1 + v) ^ 2 / (2 * (1 + 2 * v) ^ 2)) Mp0 u₀ :=
    Real.hasDerivAt_aperyModM hu0_lo hu0_lt
  have hw_pos : 0 < u₀ * (2 + u₀) ^ 3 / (1 + 2 * u₀) ^ 3 := by positivity
  have hsqrt_w_d : HasDerivAt (fun v ↦ Real.sqrt (v * (2 + v) ^ 3 / (1 + 2 * v) ^ 3))
      (wp0 / (2 * l₀)) u₀ := by
    refine ((Real.hasDerivAt_sqrt hw_pos.ne').comp u₀
      (Real.hasDerivAt_aperyModW hu0_lo hu0_lt)).congr_deriv ?_
    change 1 / (2 * Real.sqrt (Real.aperyModW u₀)) * wp0 = wp0 / (2 * l₀)
    rw [show Real.aperyModW u₀ = l₀ ^ 2 from hmodW_u0, Real.sqrt_sq hl0_pos.le]; ring
  have hK_at : HasDerivAt TauCeti.Real.legendreK ((E0 - (1 - l₀ ^ 2) * K0) / (l₀ * (1 - l₀ ^ 2)))
      (Real.sqrt (u₀ * (2 + u₀) ^ 3 / (1 + 2 * u₀) ^ 3)) :=
    hsqrt_w0.symm ▸ TauCeti.Real.hasDerivAt_legendreK hl0_sq_lt
  have hK_sq_d : HasDerivAt
      (fun v ↦ (2 / Real.pi *
        TauCeti.Real.legendreK (Real.sqrt (v * (2 + v) ^ 3 / (1 + 2 * v) ^ 3))) ^ 2)
      (2 * (2 / Real.pi * K0) * (2 / Real.pi *
        ((E0 - (1 - l₀ ^ 2) * K0) / (l₀ * (1 - l₀ ^ 2)) * (wp0 / (2 * l₀))))) u₀ := by
    simpa [Function.comp_def, Nat.add_sub_cancel, pow_one, hsqrt_w0] using
      ((hK_at.comp u₀ hsqrt_w_d).const_mul (2 / Real.pi)).fun_pow 2
  have hev : (fun v ↦ Real.aperyGeneratingSeries (Real.aperyModT v)) =ᶠ[𝓝 u₀]
      (fun v ↦ (2 + v) * (1 + v) ^ 2 / (2 * (1 + 2 * v) ^ 2) *
        (2 / Real.pi *
          TauCeti.Real.legendreK (Real.sqrt (v * (2 + v) ^ 3 / (1 + 2 * v) ^ 3))) ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hu0_pos, hu0_lt⟩] with v hv
    exact Real.aperyGeneratingSeries_aperyModT_eq_legendreK hv.1.le hv.2
  have hderiv_eq := (hLHS_d.congr_of_eventuallyEq hev.symm).unique (hM_d.fun_mul hK_sq_d)
  have hKE := legendreK_mul_legendreEc_singular_two
  change K0 * E0 = Real.sqrt 2 / 2 * K0 ^ 2 + Real.pi / (4 * Real.sqrt 2) at hKE
  have hz0_lt : |z₀| < 1 / 34 := by rw [← hmodT_u0]; exact Real.aperyModT_abs_lt hu0_lo hu0_lt
  have hFA_0 := Real.aperyGeneratingSeries_aperyModT_eq_legendreK hu0_pos.le hu0_lt
  rw [hmodT_u0, hsqrt_w0] at hFA_0
  have hzp0_ne : zp0 ≠ 0 := by
    have hq4 := Real.aperyModQ4_pos hu0_lo hu0_lt; dsimp [zp0]; positivity
  have hl0_ne : l₀ ≠ 0 := hl0_pos.ne'
  have h1ml0_ne : 1 - l₀ ^ 2 ≠ 0 := by linarith [hl0_sq_lt]
  have hd_ne : d ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl0_ne) h1ml0_ne
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hcomb_1 : 8 * z₀ * (deriv Real.aperyGeneratingSeries z₀ * zp0) +
      (4 - Real.sqrt 6) * zp0 * Real.aperyGeneratingSeries z₀ =
      (4 / Real.pi ^ 2) * ((8 * z₀ * (Mp0 + M0 * wp0 * (Real.sqrt 2 / 2 - (1 - l₀ ^ 2)) / d) +
            (4 - Real.sqrt 6) * zp0 * M0) * K0 ^ 2 +
          8 * z₀ * (M0 * wp0 / d) * (Real.pi / (4 * Real.sqrt 2))) := by
    rw [hmodT_u0, hsqrt_w0] at hderiv_eq
    have hFA_0' : Real.aperyGeneratingSeries z₀ = M0 * (4 / Real.pi ^ 2) * K0 ^ 2 := by
      rw [hFA_0]; dsimp [M0, K0]; ring
    have hderiv_eq' : deriv Real.aperyGeneratingSeries z₀ * zp0 =
        (4 / Real.pi ^ 2) * (Mp0 * K0 ^ 2 + M0 * wp0 * (K0 * E0 - (1 - l₀ ^ 2) * K0 ^ 2) / d) := by
      have hsub : 2 * (2 / Real.pi * K0) *
          (2 / Real.pi * ((E0 - (1 - l₀ ^ 2) * K0) / (l₀ * (1 - l₀ ^ 2)) * (wp0 / (2 * l₀)))) =
          (4 / Real.pi ^ 2) * (wp0 * (K0 * E0 - (1 - l₀ ^ 2) * K0 ^ 2) / d) := by
        dsimp [d]; field_simp [hpi_ne, hl0_ne, h1ml0_ne]; ring
      change deriv Real.aperyGeneratingSeries z₀ * zp0 = Mp0 * (2 / Real.pi * K0) ^ 2 +
        M0 * (2 * (2 / Real.pi * K0) *
          (2 / Real.pi * ((E0 - (1 - l₀ ^ 2) * K0) / (l₀ * (1 - l₀ ^ 2)) * (wp0 / (2 * l₀)))))
        at hderiv_eq
      rw [hderiv_eq, hsub]; ring
    rw [hFA_0', hderiv_eq', hKE]; field_simp [hpi_ne, hd_ne]; ring
  change 8 * z₀ * (Mp0 + M0 * wp0 * (Real.sqrt 2 / 2 - (1 - l₀ ^ 2)) / d) +
      (4 - Real.sqrt 6) * zp0 * M0 = 0 at hK0_coeff
  change (5 - 2 * Real.sqrt 6) * (8 * z₀ * (M0 * wp0 / d)) = zp0 at hpi_coeff
  rw [hK0_coeff, zero_mul, zero_add] at hcomb_1
  have hval : (5 - 2 * Real.sqrt 6) * (8 * (z₀ * deriv Real.aperyGeneratingSeries z₀) +
      (4 - Real.sqrt 6) * Real.aperyGeneratingSeries z₀) = 1 / (Real.pi * Real.sqrt 2) := by
    apply mul_right_cancel₀ hzp0_ne
    calc
      (5 - 2 * Real.sqrt 6) * (8 * (z₀ * deriv Real.aperyGeneratingSeries z₀) +
          (4 - Real.sqrt 6) * Real.aperyGeneratingSeries z₀) * zp0
          = (5 - 2 * Real.sqrt 6) * (8 * z₀ * (deriv Real.aperyGeneratingSeries z₀ * zp0) +
              (4 - Real.sqrt 6) * zp0 * Real.aperyGeneratingSeries z₀) := by ring
      _ = (5 - 2 * Real.sqrt 6) * (8 * z₀ * (M0 * wp0 / d)) *
            ((4 / Real.pi ^ 2) * (Real.pi / (4 * Real.sqrt 2))) := by rw [hcomb_1]; ring
      _ = zp0 * ((4 / Real.pi ^ 2) * (Real.pi / (4 * Real.sqrt 2))) := by rw [hpi_coeff]
      _ = 1 / (Real.pi * Real.sqrt 2) * zp0 := by field_simp [hpi_ne, hs2_ne]
  have hs0 : HasSum (fun n : ℕ ↦ (Nat.aperyNumber n : ℝ) * z₀ ^ n)
      (Real.aperyGeneratingSeries z₀) := (Real.summable_aperyNumber_mul_pow hz0_lt).hasSum
  have hs1 : HasSum (fun n : ℕ ↦ (n : ℝ) * ((Nat.aperyNumber n : ℝ) * z₀ ^ n))
      (z₀ * deriv Real.aperyGeneratingSeries z₀) := by
    rw [Real.mul_deriv_aperyGeneratingSeries hz0_lt]
    exact (Real.summable_mul_aperyNumber_mul_pow hz0_lt).hasSum
  have hs_tot := ((hs1.mul_left 8).add (hs0.mul_left (4 - Real.sqrt 6))).mul_left
    (5 - 2 * Real.sqrt 6)
  rw [hval] at hs_tot
  exact hs_tot.congr_fun fun n ↦ by rw [pow_succ, ← pow_mul, mul_comm 2 n]; ring

/-- Infinite-sum form of Chan and Zudilin's Ramanujan–Sato $1/\pi$ series:
$$\sum_{n=0}^\infty A_n (8n + 4 - \sqrt{6})(5 - 2\sqrt{6})^{2n+1} = \frac{1}{\pi \sqrt{2}}.$$ -/
theorem tsum_chanZudilin_apery_pi :
    (∑' n : ℕ, (Nat.aperyNumber n : ℝ) * (8 * (n : ℝ) + 4 - Real.sqrt 6) *
      (5 - 2 * Real.sqrt 6) ^ (2 * n + 1)) = 1 / (Real.pi * Real.sqrt 2) :=
  hasSum_chanZudilin_apery_pi.tsum_eq

end NumberTheory

end PaperLib
