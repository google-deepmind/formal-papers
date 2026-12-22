module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Rio's $L^p$ ($p \ge 2$) Martingale-Difference and Nonlinear Marcinkiewicz–Zygmund Inequalities

This module develops Rio's (2009) $L^p$ ($p \ge 2$) inequality for martingale differences,
coordinate-expectation operators on product spaces, and nonlinear Marcinkiewicz–Zygmund
inequalities for functions of independent random variables:

1. **Martingale-difference Rio $L^p$ ($p \ge 2$) inequalities**: two-step smoothness bound
   $(\mathbb{E}[|X + Y|^p])^{2/p} \le (\mathbb{E}[|X|^p])^{2/p} + (p - 1)(\mathbb{E}[|Y|^p])^{2/p}$
   for $X$ strongly $m$-measurable and $P[Y \mid m] = 0$ a.e., finite martingale-difference sums,
   and constant-base specializations.
2. **Coordinate expectation `ProbabilityTheory.coordExp`**: single-coordinate integration
   $(\mathbb{E}_k f)(x) = \int f(\mathrm{update}(x, k, y))\,\mu_k(\mathrm{d}y)$ with algebraic and
   idempotence API, strong measurability, $L^p$ contraction ($p \ge 1$), and independent-copy
   dominance.
3. **Nonlinear Marcinkiewicz–Zygmund inequalities**: Doob prefix-martingale decomposition on
   `Measure.pi μ` yielding $(2/p)$-power, $(1/p)$-power, and centered bounds, the `iIndepFun`
   pullback corollary, and mean-zero sample-mean $L^p$ bounds.
4. **Non-vacuity and sharpness witnesses**: exact $p = 2$ Rademacher equality on `Fin 2 → Bool` and
   a counterexample without the conditional mean-zero assumption.

## References

* Nguyen Tien Dung, *Rates of Fisher information convergence in the central limit theorem for
  nonlinear statistics*, arXiv:2205.14446 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Martingale-difference Rio $L^p$ ($p \ge 2$) inequalities -/

section MartingaleDifferenceRio

private lemma integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω| ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma memLp_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hfm : AEStronglyMeasurable f P)
    (hf : Integrable (fun ω ↦ |f ω| ^ p) P) : MemLp f (ENNReal.ofReal p) P := by
  rw [← integrable_norm_rpow_iff hfm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using hf

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * |s| ^ (p - 2) * s) s := by
  have hp1 : 0 < p - 1 := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine (((hasDerivAt_neg s).rpow_const (p := p)
      (Or.inl (neg_pos.mpr hs).ne')).congr_of_eventuallyEq
      ((eventually_lt_nhds hs).mono fun _ hx ↦ by dsimp only; rw [abs_of_neg hx])).congr_deriv ?_
    rw [abs_of_neg hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add (neg_pos.mpr hs),
      Real.rpow_one]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow (by linarith : p ≠ 0), zero_add, sub_zero, mul_zero,
      smul_eq_mul]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (p - 1)) ?_ (by
      simpa [Real.zero_rpow hp1.ne'] using
        ((by fun_prop : Continuous fun t : ℝ ↦ |t| ^ (p - 1)).tendsto 0).mono_left
          nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg ht_pos.le p),
      show p = 1 + (p - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one,
      inv_mul_cancel_left₀ ht_pos.ne']; simp
  · refine ((by simpa using (hasDerivAt_id s).rpow_const (p := p) (Or.inl hs.ne') :
      HasDerivAt (fun x : ℝ ↦ x ^ p) (p * s ^ (p - 1)) s).congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono fun _ hx ↦ by dsimp only; rw [abs_of_pos hx])).congr_deriv ?_
    rw [abs_of_pos hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]; ring

private lemma hasDerivAt_abs_rpow_mul {p : ℝ} (hp : 2 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |s| ^ (p - 2)) s := by
  have hp2 : 0 < p - 2 := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ((((hasDerivAt_neg s).rpow_const (p := p - 1)
      (Or.inl (neg_pos.mpr hs).ne')).fun_neg).congr_of_eventuallyEq
      ((eventually_lt_nhds hs).mono fun _ hx ↦ by
        dsimp only; rw [abs_of_neg hx, show p - 1 = (p - 2) + 1 by ring,
          Real.rpow_add (neg_pos.mpr hx), Real.rpow_one]; ring)).congr_deriv ?_
    rw [abs_of_neg hs, show (p - 1) - 1 = p - 2 by ring]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, Real.zero_rpow hp2.ne', zero_add, mul_zero, sub_zero, smul_eq_mul]
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp2.ne'] using
        ((by fun_prop : Continuous fun t : ℝ ↦ |t| ^ (p - 2)).tendsto 0).mono_left
          nhdsWithin_le_nhds
    refine hlim.congr' <| eventually_nhdsWithin_of_forall fun t ht ↦ by
      dsimp only; rw [← mul_assoc, mul_comm t⁻¹, mul_assoc,
        inv_mul_cancel₀ (mem_compl_singleton_iff.mp ht), mul_one]
  · refine ((by simpa using (hasDerivAt_id s).rpow_const (p := p - 1) (Or.inl hs.ne') :
      HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1) * s ^ ((p - 1) - 1)) s).congr_of_eventuallyEq
      ((eventually_gt_nhds hs).mono fun _ hx ↦ by
        dsimp only; rw [abs_of_pos hx, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hx,
          Real.rpow_one])).congr_deriv ?_
    rw [abs_of_pos hs, show (p - 1) - 1 = p - 2 by ring]

private lemma hasDerivAt_integral_abs_add_mul_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {p : ℝ} (hp : 2 < p)
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ p * |X ω + t₀ * Y ω| ^ (p - 2) * (X ω + t₀ * Y ω) * Y ω) P ∧
    HasDerivAt (fun t : ℝ ↦ ∫ ω, |X ω + t * Y ω| ^ p ∂P)
      (∫ ω, p * |X ω + t₀ * Y ω| ^ (p - 2) * (X ω + t₀ * Y ω) * Y ω ∂P) t₀ ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ ω, p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω ∂P)
      (∫ ω, p * (p - 1) * |X ω + t₀ * Y ω| ^ (p - 2) * Y ω ^ 2 ∂P) t₀ := by
  have hp0 : 0 < p := by linarith
  have hdom : Integrable (fun ω ↦ (|X ω| + |Y ω|) ^ p) P := by
    have hsum : MemLp (fun ω ↦ ‖X ω‖ + ‖Y ω‖) (ENNReal.ofReal p) P := hX.norm.add hY.norm
    exact (integrable_abs_rpow_of_memLp hp0 (by simpa only [Real.norm_eq_abs] using hsum)).congr
      (ae_of_all P fun _ ↦ by
        dsimp only; rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))])
  have hlin : ∀ t : ℝ, MemLp (fun ω ↦ X ω + t * Y ω) (ENNReal.ofReal p) P :=
    fun t ↦ hX.add (hY.const_mul t)
  have hcont_rpow : Continuous (fun r : ℝ ↦ |r| ^ (p - 2)) := by fun_prop
  have hF1_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω ↦ p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω) P := fun t ↦
    ((aestronglyMeasurable_const.mul
      (hcont_rpow.comp_aestronglyMeasurable (hlin t).aestronglyMeasurable)).mul
      (hlin t).aestronglyMeasurable).mul hY.aestronglyMeasurable
  have hdom_pow : ∀ (ω : Ω) {t q : ℝ}, t ∈ Metric.ball t₀ 1 → 0 < q → q < p →
      |X ω + t * Y ω| ^ (p - q) * |Y ω| ^ q ≤ (2 : ℝ) ^ (p - q) * (|X ω| + |Y ω|) ^ p :=
    fun ω {t q} ht hq hqp ↦ by
      have hS : 0 ≤ |X ω| + |Y ω| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have ht_le : |t| ≤ 2 := by
        linarith [abs_sub_abs_le_abs_sub t t₀, abs_le.mpr ⟨by linarith [ht₀.1], ht₀.2⟩]
      have hlin_le : |X ω + t * Y ω| ≤ 2 * (|X ω| + |Y ω|) :=
        calc |X ω + t * Y ω| ≤ |X ω| + |t| * |Y ω| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |X ω| + 2 * |Y ω| := by gcongr
          _ ≤ 2 * (|X ω| + |Y ω|) := by linarith [abs_nonneg (X ω)]
      calc |X ω + t * Y ω| ^ (p - q) * |Y ω| ^ q
          ≤ (2 * (|X ω| + |Y ω|)) ^ (p - q) * (|X ω| + |Y ω|) ^ q := by
            gcongr; linarith [abs_nonneg (X ω)]
        _ = (2 : ℝ) ^ (p - q) * (|X ω| + |Y ω|) ^ p := by
            rw [Real.mul_rpow (by positivity) hS, mul_assoc,
              ← Real.rpow_add' hS (by linarith)]; congr 2; ring
  have hinner : ∀ (ω : Ω) (t : ℝ), HasDerivAt (fun s : ℝ ↦ X ω + s * Y ω) (Y ω) t :=
    fun ω t ↦ by simpa using ((hasDerivAt_id t).mul_const (Y ω)).const_add (X ω)
  have hstep1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t ω ↦ p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦ (integrable_abs_rpow_of_memLp hp0 (hlin t)).aestronglyMeasurable)
    (integrable_abs_rpow_of_memLp hp0 (hlin t₀)) (hF1_meas t₀)
    (ae_of_all P fun ω t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc p, mul_assoc p,
        show |X ω + t * Y ω| ^ (p - 2) * |X ω + t * Y ω| = |X ω + t * Y ω| ^ (p - 1) by
          conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
          rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]]
      simpa only [Real.rpow_one, mul_assoc] using
        mul_le_mul_of_nonneg_left (hdom_pow ω ht one_pos (by linarith)) hp0.le)
    (hdom.const_mul (p * (2 : ℝ) ^ (p - 1))) (ae_of_all P fun ω t _ ↦ by
      simpa [Function.comp_def] using (hasDerivAt_abs_rpow hp (X ω + t * Y ω)).comp t (hinner ω t))
  have hstep2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t ω ↦ p * (p - 1) * |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2)
    (Metric.ball_mem_nhds t₀ zero_lt_one) (Eventually.of_forall hF1_meas) hstep1.1
    ((aestronglyMeasurable_const.mul
      (hcont_rpow.comp_aestronglyMeasurable (hlin t₀).aestronglyMeasurable)).mul
      (show AEStronglyMeasurable (fun ω ↦ Y ω ^ 2) P from hY.aestronglyMeasurable.pow 2))
    (ae_of_all P fun ω t ht ↦ by
      have hp1 : 0 < p - 1 := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc (p * (p - 1)), ← sq_abs (Y ω),
        ← Real.rpow_two |Y ω|]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hdom_pow ω ht two_pos hp) (mul_nonneg hp0.le hp1.le))
    (hdom.const_mul (p * (p - 1) * (2 : ℝ) ^ (p - 2))) (ae_of_all P fun ω t _ ↦
      ((((hasDerivAt_abs_rpow_mul hp (X ω + t * Y ω)).comp t (hinner ω t)).const_mul
        p).mul_const (Y ω) |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          dsimp only [Function.comp_def]; ring)).congr_deriv (by ring))
  exact ⟨hstep1.1, hstep1.2, hstep2.2⟩

private lemma integral_abs_rpow_mul_sq_le_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {p : ℝ} (hp : 2 < p)
    (hU : MemLp U (ENNReal.ofReal p) P) (hV : MemLp V (ENNReal.ofReal p) P) :
    ∫ ω, |U ω| ^ (p - 2) * V ω ^ 2 ∂P ≤
      (∫ ω, |U ω| ^ p ∂P) ^ ((p - 2) / p) * (∫ ω, |V ω| ^ p ∂P) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set r : ℝ := p / (p - 2); set s : ℝ := p / 2
  have hconj : r.HolderConjugate s := Real.holderConjugate_iff.mpr
    ⟨by rw [lt_div_iff₀ hp2]; linarith, by simp only [r, s]; field_simp [hp0.ne', hp2.ne']; ring⟩
  have hUr_eq : ∀ ω, (|U ω| ^ (p - 2)) ^ r = |U ω| ^ p := fun ω ↦ by
    rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; simp only [r]; field_simp [hp2.ne']
  have hVs_eq : ∀ ω, (V ω ^ 2) ^ s = |V ω| ^ p := fun ω ↦ by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; simp only [s]; push_cast; field_simp
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all P fun _ ↦ Real.rpow_nonneg (abs_nonneg _) (p - 2)) (ae_of_all P fun _ ↦ sq_nonneg _)
    (memLp_of_integrable_abs_rpow hconj.pos
      ((by fun_prop : Continuous fun x : ℝ ↦ |x| ^ (p - 2)).comp_aestronglyMeasurable
        hU.aestronglyMeasurable)
      ((integrable_abs_rpow_of_memLp hp0 hU).congr (ae_of_all P fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hUr_eq])))
    (memLp_of_integrable_abs_rpow hconj.symm.pos
      (show AEStronglyMeasurable (fun ω ↦ V ω ^ 2) P from hV.aestronglyMeasurable.pow 2)
      ((integrable_abs_rpow_of_memLp hp0 hV).congr (ae_of_all P fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (sq_nonneg (V ω)), hVs_eq])))
  simp_rw [hUr_eq, hVs_eq] at hhold
  rwa [show 1 / r = (p - 2) / p by simp only [r]; field_simp [hp0.ne', hp2.ne'],
    show 1 / s = 2 / p by simp only [s]; field_simp [hp0.ne']] at hhold

private lemma integral_mul_eq_zero_of_condExp_zero {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0) {g Y : Ω → ℝ}
    (hg : StronglyMeasurable[m] g) (hY : Integrable Y P)
    (hgY : Integrable (fun ω ↦ g ω * Y ω) P) (hY0 : P[Y | m] =ᵐ[P] 0) :
    ∫ ω, g ω * Y ω ∂P = 0 := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hce : P[g * Y | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg hgY hY, hY0] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
  simpa only [Pi.mul_apply, Pi.zero_apply, integral_zero] using
    (integral_condExp hm (f := g * Y)).symm.trans (integral_congr_ae hce)

/-- **Two-step martingale-difference Rio $L^p$ ($p \ge 2$) inequality**: for a sub-$\sigma$-algebra
$m \le m_0$ on a probability space $(\Omega, m_0, P)$, real-valued random variables
$X, Y \in L^p(P)$ with $p \ge 2$, $X$ strongly $m$-measurable, and $P[Y \mid m] = 0$ a.e.,
$\bigl(\mathbb{E}[|X + Y|^p]\bigr)^{2/p} \le \bigl(\mathbb{E}[|X|^p]\bigr)^{2/p} +
(p - 1)\,\bigl(\mathbb{E}[|Y|^p]\bigr)^{2/p}$. -/
theorem rpow_integral_abs_add_rpow_le_of_condExp_zero {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m0) {X Y : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P)
    (hXm : StronglyMeasurable[m] X) (hY0 : P[Y | m] =ᵐ[P] 0) :
    (∫ ω, |X ω + Y ω| ^ p ∂P) ^ (2 / p) ≤
      (∫ ω, |X ω| ^ p ∂P) ^ (2 / p) + (p - 1) * (∫ ω, |Y ω| ^ p ∂P) ^ (2 / p) := by
  have hY_int : Integrable Y P :=
    hY.integrable (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith))
  rcases hp.eq_or_lt with rfl | hp2
  · norm_num only [Real.rpow_two, sq_abs, Real.rpow_one, one_mul]
    have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := by
      simpa only [Real.rpow_two, sq_abs] using integrable_abs_rpow_of_memLp two_pos hX
    have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := by
      simpa only [Real.rpow_two, sq_abs] using integrable_abs_rpow_of_memLp two_pos hY
    have hXY : Integrable (fun ω ↦ X ω * Y ω) P :=
      (by simpa using hX : MemLp X 2 P).integrable_mul (by simpa using hY : MemLp Y 2 P)
    have hX2XY : Integrable (fun ω ↦ X ω ^ 2 + 2 * (X ω * Y ω)) P := hX2.add (hXY.const_mul 2)
    rw [show (fun ω ↦ (X ω + Y ω) ^ 2) = fun ω ↦ (X ω ^ 2 + 2 * (X ω * Y ω)) + Y ω ^ 2 by
      ext ω; ring, integral_add hX2XY hY2, integral_add hX2 (hXY.const_mul 2),
      integral_const_mul, integral_mul_eq_zero_of_condExp_zero hm hXm hY_int hXY hY0]; linarith
  · have hp0 : 0 < p := by linarith
    have hpp1 : 0 ≤ p * (p - 1) := by nlinarith
    set h : ℝ → ℝ := fun t ↦ ∫ ω, |X ω + t * Y ω| ^ p ∂P
    set h1 : ℝ → ℝ := fun t ↦ ∫ ω, p * |X ω + t * Y ω| ^ (p - 2) * (X ω + t * Y ω) * Y ω ∂P
    set h2 : ℝ → ℝ := fun t ↦ ∫ ω, p * (p - 1) * |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2 ∂P
    set c : ℝ := (∫ ω, |Y ω| ^ p ∂P) ^ (2 / p)
    have hc_nn : 0 ≤ c :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    have hh_nn : ∀ t : ℝ, 0 ≤ h t :=
      fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hh1_zero : h1 0 = 0 := by
      have hgY : Integrable (fun ω ↦ (p * |X ω| ^ (p - 2) * X ω) * Y ω) P := by
        simpa only [zero_mul, add_zero] using
          (hasDerivAt_integral_abs_add_mul_rpow hp2 hX hY ⟨le_rfl, zero_le_one⟩).1
      simpa only [h1, zero_mul, add_zero] using integral_mul_eq_zero_of_condExp_zero hm
        ((by fun_prop : Continuous fun x : ℝ ↦ p * |x| ^ (p - 2) * x).comp_stronglyMeasurable hXm)
        hY_int hgY hY0
    have hstep_eps : ∀ ε : ℝ, 0 < ε →
        (h 1 + ε) ^ (2 / p) ≤ (h 0 + ε) ^ (2 / p) + (p - 1) * c := fun ε hε ↦ by
      set v : ℝ → ℝ := fun t ↦ (h t + ε) ^ (2 / p) - (p - 1) * c * t ^ 2
      set v1 : ℝ → ℝ := fun t ↦ (2 / p) * (h t + ε) ^ (2 / p - 1) * h1 t - 2 * (p - 1) * c * t
      set v2 : ℝ → ℝ := fun t ↦
        (2 / p) * ((2 / p - 1) * (h t + ε) ^ (2 / p - 2) * h1 t * h1 t +
          (h t + ε) ^ (2 / p - 1) * h2 t) - 2 * (p - 1) * c
      have hanti : ∀ f f' : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t ∧ f' t ≤ 0) →
          AntitoneOn f (Icc 0 1) := fun f f' hf ↦ antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hf t ht).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hf t (interior_subset ht)).1.deriv]
                       exact (hf t (interior_subset ht)).2)
      have hv1_anti : AntitoneOn v1 (Icc 0 1) := hanti v1 v2 fun t ht ↦ by
        have ⟨_, hd1, hd2⟩ := hasDerivAt_integral_abs_add_mul_rpow hp2 hX hY ht
        have hpos : 0 < h t + ε := by linarith [hh_nn t]
        have hrpow_d : HasDerivAt (fun s : ℝ ↦ (h s + ε) ^ (2 / p - 1))
            ((2 / p - 1) * (h t + ε) ^ (2 / p - 2) * h1 t) t :=
          (((hd1.add_const ε).rpow_const (p := 2 / p - 1) (Or.inl hpos.ne')).congr_deriv <| by
            change h1 t * (2 / p - 1) * (h t + ε) ^ (2 / p - 1 - 1) = _
            rw [show 2 / p - 1 - 1 = 2 / p - 2 by ring]; ring)
        have hu1_d : HasDerivAt (fun s : ℝ ↦ (2 / p) * (h s + ε) ^ (2 / p - 1) * h1 s)
            ((2 / p) * ((2 / p - 1) * (h t + ε) ^ (2 / p - 2) * h1 t * h1 t +
              (h t + ε) ^ (2 / p - 1) * h2 t)) t := by
          have hmul := (hrpow_d.fun_mul hd2).const_mul (2 / p)
          rw [show (fun s : ℝ ↦ (2 / p) * ((h s + ε) ^ (2 / p - 1) * h1 s)) =
            fun s ↦ (2 / p) * (h s + ε) ^ (2 / p - 1) * h1 s by ext s; ring] at hmul
          exact hmul.congr_deriv (by change (2 / p) * (_ * h1 t + _ * h2 t) = _; ring)
        refine ⟨hu1_d.sub (by simpa using (hasDerivAt_id t).const_mul (2 * (p - 1) * c)), ?_⟩
        have hterm1 : (2 / p) * ((2 / p - 1) * (h t + ε) ^ (2 / p - 2) * h1 t * h1 t) ≤ 0 := by
          have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one hp0).mpr hp2.le))
            (mul_nonneg (Real.rpow_nonneg hpos.le (2 / p - 2)) (mul_self_nonneg (h1 t)))
          nlinarith [div_pos two_pos hp0]
        have hh2_eps : h2 t ≤ p * (p - 1) * (h t + ε) ^ ((p - 2) / p) * c := by
          rw [show h2 t = p * (p - 1) * ∫ ω, |X ω + t * Y ω| ^ (p - 2) * Y ω ^ 2 ∂P by
            simp only [h2, ← integral_const_mul, mul_assoc]]
          exact (mul_le_mul_of_nonneg_left
            (integral_abs_rpow_mul_sq_le_holder hp2 (hX.add (hY.const_mul t)) hY) hpp1).trans <| by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hh_nn t) (by linarith : h t ≤ h t + ε) (by positivity)) hpp1)
              hc_nn
        have hterm2 : (2 / p) * ((h t + ε) ^ (2 / p - 1) * h2 t) ≤ 2 * (p - 1) * c :=
          calc (2 / p) * ((h t + ε) ^ (2 / p - 1) * h2 t)
              ≤ (2 / p) * ((h t + ε) ^ (2 / p - 1) *
                  (p * (p - 1) * (h t + ε) ^ ((p - 2) / p) * c)) := by gcongr
            _ = (2 / p) * (p * (p - 1) * c) *
                  ((h t + ε) ^ (2 / p - 1) * (h t + ε) ^ ((p - 2) / p)) := by ring
            _ = 2 * (p - 1) * c := by
                rw [← Real.rpow_add hpos, show 2 / p - 1 + (p - 2) / p = 0 by
                  field_simp [hp0.ne']; ring, Real.rpow_zero, mul_one]; field_simp [hp0.ne']
        dsimp only [v2]; linarith
      have hv_anti : AntitoneOn v (Icc 0 1) := hanti v v1 fun t ht ↦ by
        have hd := (hasDerivAt_integral_abs_add_mul_rpow hp2 hX hY ht).2.1
        refine ⟨(((hd.add_const ε).rpow_const (p := 2 / p)
          (Or.inl (by linarith [hh_nn t]))).congr_deriv (by ring)).sub
          (((hasDerivAt_pow 2 t).const_mul ((p - 1) * c)).congr_deriv (by ring)), ?_⟩
        have h0 : v1 0 = 0 := by simp [v1, hh1_zero]
        linarith [hv1_anti ⟨le_rfl, zero_le_one⟩ ht ht.1]
      have hv10 : v 1 ≤ v 0 := hv_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      simp only [v, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, sub_zero] at hv10; linarith
    have hlim : ∀ a : ℝ, Tendsto (fun ε : ℝ ↦ (a + ε) ^ (2 / p)) (𝓝[>] 0) (𝓝 (a ^ (2 / p))) :=
      fun a ↦ by simpa using ((continuous_const.add continuous_id).rpow_const
        fun _ ↦ Or.inr (by positivity : 0 ≤ 2 / p)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
    simpa [h, c] using le_of_tendsto_of_tendsto (hlim (h 1)) ((hlim (h 0)).add tendsto_const_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ hstep_eps ε hε)

/-- **Finite martingale-difference sum Rio $L^p$ ($p \ge 2$) inequality**: for an increasing finite
filtration $(m_k)_{k \in \mathrm{Fin}(n+1)}$ below $m_0$, an $m_0$-measurable base variable
$X_0 \in L^p(P)$, and adapted martingale differences $D_k \in L^p(P)$ with
$P[D_k \mid m_k] = 0$ a.e.,
$\bigl(\mathbb{E}[|X_0 + \sum_{k=0}^{n-1} D_k|^p]\bigr)^{2/p} \le
\bigl(\mathbb{E}[|X_0|^p]\bigr)^{2/p} +
(p - 1)\sum_{k=0}^{n-1} \bigl(\mathbb{E}[|D_k|^p]\bigr)^{2/p}$. -/
theorem rpow_integral_abs_sum_le_of_condExp_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {m : Fin (n + 1) → MeasurableSpace Ω}
    (hm_le : ∀ k, m k ≤ m0) (hm_mono : Monotone m) {X₀ : Ω → ℝ} {D : Fin n → Ω → ℝ} {p : ℝ}
    (hp : 2 ≤ p) (hX₀ : MemLp X₀ (ENNReal.ofReal p) P)
    (hD : ∀ k, MemLp (D k) (ENNReal.ofReal p) P) (hX₀m : StronglyMeasurable[m 0] X₀)
    (hDm : ∀ k, StronglyMeasurable[m k.succ] (D k))
    (hD0 : ∀ k, P[D k | m k.castSucc] =ᵐ[P] 0) :
    (∫ ω, |X₀ ω + ∑ k : Fin n, D k ω| ^ p ∂P) ^ (2 / p) ≤
      (∫ ω, |X₀ ω| ^ p ∂P) ^ (2 / p) + (p - 1) * ∑ k : Fin n, (∫ ω, |D k ω| ^ p ∂P) ^ (2 / p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S : Ω → ℝ := fun ω ↦ X₀ ω + ∑ k : Fin n, D k.castSucc ω
    have hsum_eq : (∑ k : Fin n, D k.castSucc) = fun ω ↦ ∑ k : Fin n, D k.castSucc ω := by
      ext ω; simp
    have hS_Lp : MemLp S (ENNReal.ofReal p) P :=
      hX₀.add (hsum_eq ▸ memLp_finsetSum' (univ : Finset (Fin n)) fun k _ ↦ hD k.castSucc)
    have hS_sm : StronglyMeasurable[m (Fin.last n).castSucc] S :=
      (hX₀m.mono (hm_mono (Fin.zero_le _))).add (hsum_eq ▸
        Finset.stronglyMeasurable_sum (univ : Finset (Fin n)) fun k _ ↦
          (hDm k.castSucc).mono (hm_mono (show k.val + 1 ≤ n from Nat.succ_le_of_lt k.isLt)))
    have htwo := rpow_integral_abs_add_rpow_le_of_condExp_zero (hm_le (Fin.last n).castSucc) hp
      hS_Lp (hD (Fin.last n)) hS_sm (hD0 (Fin.last n))
    have hih := ih (m := fun k ↦ m k.castSucc) (D := fun k ↦ D k.castSucc)
      (fun k ↦ hm_le k.castSucc) (fun _ _ hab ↦ hm_mono (Fin.castSucc_le_castSucc_iff.mpr hab))
      (fun k ↦ hD k.castSucc) hX₀m
      (fun k ↦ by simpa only [Fin.succ_castSucc] using hDm k.castSucc) (fun k ↦ hD0 k.castSucc)
    rw [show (fun ω ↦ |X₀ ω + ∑ k : Fin (n + 1), D k ω| ^ p) =
        fun ω ↦ |S ω + D (Fin.last n) ω| ^ p by
      ext ω; simp only [S, Fin.sum_univ_castSucc, add_assoc], Fin.sum_univ_castSucc, mul_add]
    linarith

/-- **Constant-base martingale-difference Rio $L^p$ ($p \ge 2$) inequality**: specialization of
`ProbabilityTheory.rpow_integral_abs_sum_le_of_condExp_zero` to a constant base $X_0 \equiv c$,
giving $\bigl(\mathbb{E}[|c + \sum_k D_k|^p]\bigr)^{2/p} \le
|c|^2 + (p - 1)\sum_k \bigl(\mathbb{E}[|D_k|^p]\bigr)^{2/p}$. -/
theorem rpow_integral_abs_const_add_sum_le_of_condExp_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {m : Fin (n + 1) → MeasurableSpace Ω}
    (hm_le : ∀ k, m k ≤ m0) (hm_mono : Monotone m) (c : ℝ) {D : Fin n → Ω → ℝ} {p : ℝ}
    (hp : 2 ≤ p) (hD : ∀ k, MemLp (D k) (ENNReal.ofReal p) P)
    (hDm : ∀ k, StronglyMeasurable[m k.succ] (D k))
    (hD0 : ∀ k, P[D k | m k.castSucc] =ᵐ[P] 0) :
    (∫ ω, |c + ∑ k : Fin n, D k ω| ^ p ∂P) ^ (2 / p) ≤
      |c| ^ 2 + (p - 1) * ∑ k : Fin n, (∫ ω, |D k ω| ^ p ∂P) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have h := rpow_integral_abs_sum_le_of_condExp_zero hm_le hm_mono hp (memLp_const c) hD
    stronglyMeasurable_const hDm hD0
  rwa [show (∫ _ω : Ω, |c| ^ p ∂P) ^ (2 / p) = |c| ^ 2 by
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (abs_nonneg c),
      mul_div_cancel₀ 2 hp0.ne', Real.rpow_two]] at h

end MartingaleDifferenceRio

/-! ### Coordinate expectation `coordExp` and product-measure $L^p$ properties -/

section CoordExp

private lemma integral_prod_comp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {η : Measure β} [SFinite ν] [SFinite η] {φ : α × β → α}
    (hmp : MeasurePreserving φ (ν.prod η) ν) {f : α → ℝ} (hf : Integrable f ν) :
    ∫ x, (∫ y, f (φ (x, y)) ∂η) ∂ν = ∫ x, f x ∂ν := by
  have hcomp : Integrable (fun q : α × β ↦ f (φ q)) (ν.prod η) :=
    hmp.integrable_comp_of_integrable hf
  rw [← integral_prod _ hcomp,
    ← integral_map (f := f) hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hf.aestronglyMeasurable), hmp.map_eq]

private lemma abs_integral_rpow_le_integral_abs_rpow {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {g : α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) ν) : |∫ y, g y ∂ν| ^ p ≤ ∫ y, |g y| ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hle : (eLpNorm g 1 ν).toReal ≤ (eLpNorm g (ENNReal.ofReal p) ν).toReal :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp))
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal one_ne_zero ENNReal.one_ne_top
      hg.aestronglyMeasurable, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hle
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, ← one_div, div_one] at hle
  have habs : |∫ y, g y ∂ν| ≤ (∫ y, |g y| ^ p ∂ν) ^ (1 / p) :=
    (show |∫ y, g y ∂ν| ≤ ∫ y, |g y| ∂ν by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g).trans hle
  exact (Real.rpow_le_rpow (abs_nonneg _) habs hp0.le).trans_eq <| by
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma integral_prod_memLp_and_abs_rpow_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} {η : Measure β} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] {φ : α × β → α} (hmp : MeasurePreserving φ (ν.prod η) ν)
    {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) ν) :
    MemLp (fun x ↦ ∫ y, f (φ (x, y)) ∂η) (ENNReal.ofReal p) ν ∧
    ∫ x, |∫ y, f (φ (x, y)) ∂η| ^ p ∂ν ≤ ∫ x, |f x| ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hcomp_p : Integrable (fun q : α × β ↦ |f (φ q)| ^ p) (ν.prod η) :=
    integrable_abs_rpow_of_memLp hp0 (hf.comp_measurePreserving hmp)
  have hsm_mk := hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable hmp.measurable
  have hslice_ae := Measure.ae_ae_of_ae_prod
    (hmp.quasiMeasurePreserving.ae hf.aestronglyMeasurable.ae_eq_mk)
  have hmeas_out : AEStronglyMeasurable (fun x ↦ ∫ y, f (φ (x, y)) ∂η) ν :=
    hsm_mk.integral_prod_right'.aestronglyMeasurable.congr
      (hslice_ae.mono fun _ hx ↦ (integral_congr_ae hx).symm)
  have hae_le : ∀ᵐ x ∂ν, |∫ y, f (φ (x, y)) ∂η| ^ p ≤ ∫ y, |f (φ (x, y))| ^ p ∂η := by
    filter_upwards [hslice_ae,
      ((integrable_prod_iff hcomp_p.aestronglyMeasurable).mp hcomp_p).1] with x hxeq hxp
    exact abs_integral_rpow_le_integral_abs_rpow hp <| memLp_of_integrable_abs_rpow hp0
      ((hsm_mk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (hxeq.mono fun _ h ↦ h.symm)) hxp
  have hlhs_int : Integrable (fun x ↦ |∫ y, f (φ (x, y)) ∂η| ^ p) ν :=
    hcomp_p.integral_prod_left.mono'
      ((by fun_prop : Continuous fun r : ℝ ↦ |r| ^ p).comp_aestronglyMeasurable hmeas_out)
      (hae_le.mono fun _ hx ↦ by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)])
  exact ⟨memLp_of_integrable_abs_rpow hp0 hmeas_out hlhs_int,
    (integral_mono_ae hlhs_int hcomp_p.integral_prod_left hae_le).trans_eq
      (integral_prod_comp_eq hmp (integrable_abs_rpow_of_memLp hp0 hf))⟩

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

/-- Single-coordinate expectation operator on a product space: integrates out coordinate `k` of `f`
against `μ k` while holding all other coordinates fixed. -/
noncomputable def coordExp (μ : ∀ i, Measure (E i)) (k : ι) (f : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : ℝ :=
  ∫ y, f (Function.update x k y) ∂(μ k)

/-- Definitional expansion of `ProbabilityTheory.coordExp`. -/
theorem coordExp_def (μ : ∀ i, Measure (E i)) (k : ι) (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) :
    coordExp μ k f x = ∫ y, f (Function.update x k y) ∂(μ k) := rfl

@[simp]
theorem coordExp_const (μ : ∀ i, Measure (E i)) (k : ι) [IsProbabilityMeasure (μ k)] (c : ℝ)
    (x : ∀ i, E i) : coordExp μ k (fun _ ↦ c) x = c := by simp [coordExp_def]

theorem coordExp_add (μ : ∀ i, Measure (E i)) (k : ι) {f g : (∀ i, E i) → ℝ} {x : ∀ i, E i}
    (hf : Integrable (fun y ↦ f (Function.update x k y)) (μ k))
    (hg : Integrable (fun y ↦ g (Function.update x k y)) (μ k)) :
    coordExp μ k (fun z ↦ f z + g z) x = coordExp μ k f x + coordExp μ k g x := integral_add hf hg

@[simp]
theorem coordExp_const_mul (μ : ∀ i, Measure (E i)) (k : ι) (c : ℝ) (f : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : coordExp μ k (fun z ↦ c * f z) x = c * coordExp μ k f x :=
  integral_const_mul c _

theorem coordExp_sub (μ : ∀ i, Measure (E i)) (k : ι) {f g : (∀ i, E i) → ℝ} {x : ∀ i, E i}
    (hf : Integrable (fun y ↦ f (Function.update x k y)) (μ k))
    (hg : Integrable (fun y ↦ g (Function.update x k y)) (μ k)) :
    coordExp μ k (fun z ↦ f z - g z) x = coordExp μ k f x - coordExp μ k g x := integral_sub hf hg

@[simp, grind =]
theorem coordExp_update (μ : ∀ i, Measure (E i)) (k : ι) (f : (∀ i, E i) → ℝ) (x : ∀ i, E i)
    (y : E k) : coordExp μ k f (Function.update x k y) = coordExp μ k f x := by simp [coordExp_def]

@[simp, grind =]
theorem coordExp_idem (μ : ∀ i, Measure (E i)) (k : ι) [IsProbabilityMeasure (μ k)]
    (f : (∀ i, E i) → ℝ) (x : ∀ i, E i) : coordExp μ k (coordExp μ k f) x = coordExp μ k f x := by
  simp [coordExp_def]

private lemma measurable_update_prod (k : ι) :
    Measurable (fun p : (∀ i, E i) × E k ↦ Function.update p.1 k p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i = k
  · subst h; simpa using measurable_snd
  · simpa [Function.update_of_ne h, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst

/-- If `f` is strongly measurable on a product space, then `ProbabilityTheory.coordExp μ k f` is
strongly measurable. -/
theorem stronglyMeasurable_coordExp (μ : ∀ i, Measure (E i)) (k : ι) [SFinite (μ k)]
    {f : (∀ i, E i) → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (coordExp μ k f) :=
  (hf.comp_measurable (measurable_update_prod k)).integral_prod_right'

variable [Fintype ι]

private lemma measurePreserving_update (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (k : ι) :
    MeasurePreserving (fun p : (∀ i, E i) × E k ↦ Function.update p.1 k p.2)
      ((Measure.pi μ).prod (μ k)) (Measure.pi μ) := by
  refine ⟨measurable_update_prod k, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_update_prod k) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, E i) × E k ↦ Function.update p.1 k p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ if i = k then Set.univ else s i) ×ˢ s k := by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa using h k⟩, fun ⟨hx, hy⟩ i ↦ ?_⟩
    · by_cases hi : i = k
      · simp [hi]
      · simpa [hi, Function.update_of_ne hi] using h i
    · by_cases hi : i = k
      · subst hi; simpa using hy
      · simpa [Function.update_of_ne hi, hi] using hx i
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← mul_prod_erase univ (fun i ↦ μ i (if i = k then Set.univ else s i)) (mem_univ k),
    ← mul_prod_erase univ (fun i ↦ μ i (s i)) (mem_univ k)]
  simp only [↓reduceIte, measure_univ, one_mul, mul_comm (μ k (s k))]
  congr 1; exact prod_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi]

private lemma coordExp_ae_eq_of_ae_eq (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (k : ι) {f g : (∀ i, E i) → ℝ} (hfg : f =ᵐ[Measure.pi μ] g) :
    coordExp μ k f =ᵐ[Measure.pi μ] coordExp μ k g :=
  (Measure.ae_ae_of_ae_prod
    ((measurePreserving_update μ k).quasiMeasurePreserving.ae hfg)).mono fun _ ↦ integral_congr_ae

/-- Integrating `ProbabilityTheory.coordExp μ k f` against the product measure `Measure.pi μ`
recovers the full expectation of `f`. -/
theorem integral_coordExp_eq_integral (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (k : ι) {f : (∀ i, E i) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    ∫ x, coordExp μ k f x ∂Measure.pi μ = ∫ x, f x ∂Measure.pi μ :=
  integral_prod_comp_eq (measurePreserving_update μ k) hf

/-- For $p \ge 1$, `ProbabilityTheory.coordExp μ k` preserves membership in
$L^p(\bigotimes_i \mu_i)$. -/
theorem memLp_coordExp (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] (k : ι) {p : ℝ}
    (hp : 1 ≤ p) {f : (∀ i, E i) → ℝ} (hf : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) :
    MemLp (coordExp μ k f) (ENNReal.ofReal p) (Measure.pi μ) :=
  (integral_prod_memLp_and_abs_rpow_le (measurePreserving_update μ k) hp hf).1

/-- **$L^p$ contraction of `ProbabilityTheory.coordExp`** ($p \ge 1$):
$\bigl(\mathbb{E}[|\mathbb{E}_k f|^p]\bigr)^{1/p} \le \bigl(\mathbb{E}[|f|^p]\bigr)^{1/p}$. -/
theorem rpow_integral_abs_coordExp_rpow_le (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ι) {p : ℝ} (hp : 1 ≤ p) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) :
    (∫ x, |coordExp μ k f x| ^ p ∂Measure.pi μ) ^ (1 / p) ≤
      (∫ x, |f x| ^ p ∂Measure.pi μ) ^ (1 / p) :=
  Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (integral_prod_memLp_and_abs_rpow_le (measurePreserving_update μ k) hp hf).2 (by positivity)

/-- **Independent-copy dominance lemma** ($p \ge 1$): replacing coordinate $k$ by an independent
copy $Y_k \sim \mu_k$ dominates the $L^p$ norm of $f - \mathbb{E}_k f$:
$\mathbb{E}[|f(X) - (\mathbb{E}_k f)(X)|^p] \le
\mathbb{E}[|f(X) - f(\mathrm{update}(X, k, Y_k))|^p]$. -/
theorem integral_abs_sub_coordExp_rpow_le_integral_update (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ι) {p : ℝ} (hp : 1 ≤ p) {f : (∀ i, E i) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) :
    ∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ ≤
      ∫ x, (∫ y, |f x - f (Function.update x k y)| ^ p ∂(μ k)) ∂Measure.pi μ := by
  have hp0 : 0 < p := by linarith
  have hmp := measurePreserving_update μ k
  have hdiff_Lp : MemLp (fun q : (∀ i, E i) × E k ↦ f q.1 - f (Function.update q.1 k q.2))
      (ENNReal.ofReal p) ((Measure.pi μ).prod (μ k)) :=
    (hf.comp_measurePreserving MeasureTheory.measurePreserving_fst).sub
      (hf.comp_measurePreserving hmp)
  have hdiff_p := integrable_abs_rpow_of_memLp hp0 hdiff_Lp
  have hcomp_int : Integrable (fun q : (∀ i, E i) × E k ↦ f (Function.update q.1 k q.2))
      ((Measure.pi μ).prod (μ k)) :=
    (hf.comp_measurePreserving hmp).integrable (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp)
  refine integral_mono_ae (integrable_abs_rpow_of_memLp hp0 (hf.sub (memLp_coordExp μ k hp hf)))
    hdiff_p.integral_prod_left ?_
  filter_upwards [((integrable_prod_iff hcomp_int.aestronglyMeasurable).mp hcomp_int).1,
    ((integrable_prod_iff hdiff_p.aestronglyMeasurable).mp hdiff_p).1] with x hxi hxdp
  rw [show f x - coordExp μ k f x = ∫ y, (f x - f (Function.update x k y)) ∂(μ k) by
    rw [integral_sub (integrable_const (f x)) hxi, integral_const, probReal_univ, one_smul,
      coordExp_def]]
  exact abs_integral_rpow_le_integral_abs_rpow hp <| memLp_of_integrable_abs_rpow hp0
    (show AEStronglyMeasurable (fun y ↦ f x - f (Function.update x k y)) (μ k) from
      aestronglyMeasurable_const.sub hxi.aestronglyMeasurable) hxdp

end CoordExp

/-! ### Nonlinear Marcinkiewicz–Zygmund inequalities on product spaces and `iIndepFun` families -/

section NonlinearMarcinkiewiczZygmund

section ProductSpace

variable {n : ℕ} {E : Fin n → Type*}

private def prefixSplice (k : ℕ) (x z : ∀ i : Fin n, E i) : ∀ i : Fin n, E i :=
  fun i ↦ if i.val < k then x i else z i

variable [∀ i, MeasurableSpace (E i)]

@[instance_reducible]
private def prefixMeasSpace (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (k : ℕ) :
    MeasurableSpace (∀ i : Fin n, E i) :=
  MeasurableSpace.comap (fun (x : ∀ i : Fin n, E i) (i : {i : Fin n // i.val < k}) ↦ x i.val)
    inferInstance

private noncomputable def prefixExp (μ : ∀ i : Fin n, Measure (E i)) (k : ℕ)
    (f : (∀ i : Fin n, E i) → ℝ) (x : ∀ i : Fin n, E i) : ℝ :=
  ∫ z, f (prefixSplice k x z) ∂Measure.pi μ

private lemma prefixMeasSpace_le (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (k : ℕ) :
    prefixMeasSpace E k ≤ MeasurableSpace.pi :=
  (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).comap_le

private lemma prefixMeasSpace_mono (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] :
    Monotone (prefixMeasSpace E) := fun a b hab ↦ by
  let r : (∀ i : {i : Fin n // i.val < b}, E i.val) → (∀ i : {i : Fin n // i.val < a}, E i.val) :=
    fun u i ↦ u ⟨i.val, lt_of_lt_of_le i.property hab⟩
  rw [prefixMeasSpace, show (fun (x : ∀ i : Fin n, E i) (i : {i : Fin n // i.val < a}) ↦ x i.val) =
      r ∘ fun (x : ∀ i : Fin n, E i) (i : {i : Fin n // i.val < b}) ↦ x i.val from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).comap_le

private lemma measurable_prefixSplice (k : ℕ) :
    Measurable (fun p : (∀ i : Fin n, E i) × (∀ i : Fin n, E i) ↦ prefixSplice k p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.val < k
  · simpa [prefixSplice, hi, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
  · simpa [prefixSplice, hi, Function.comp_def] using (measurable_pi_apply i).comp measurable_snd

private lemma measurePreserving_prefixSplice (μ : ∀ i : Fin n, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) :
    MeasurePreserving (fun p : (∀ i : Fin n, E i) × (∀ i : Fin n, E i) ↦ prefixSplice k p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_prefixSplice k, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_prefixSplice k) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, E i) × (∀ i, E i) ↦ prefixSplice k p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ if i.val < k then s i else Set.univ) ×ˢ
        Set.univ.pi (fun i ↦ if i.val < k then Set.univ else s i) := by
    ext ⟨x, z⟩; simp only [Set.mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hx, hz⟩ i ↦ ?_⟩
    · by_cases hi : i.val < k
      · simpa [prefixSplice, hi] using h i
      · simp [hi]
    · by_cases hi : i.val < k
      · simp [hi]
      · simpa [prefixSplice, hi] using h i
    · by_cases hi : i.val < k
      · simpa [prefixSplice, hi] using hx i
      · simpa [prefixSplice, hi] using hz i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by by_cases hi : i.val < k <;> simp [hi]

private lemma stronglyMeasurable_prefixExp (μ : ∀ i : Fin n, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) {f : (∀ i : Fin n, E i) → ℝ}
    (hf : StronglyMeasurable f) : StronglyMeasurable[prefixMeasSpace E k] (prefixExp μ k f) := by
  let sf : (∀ i : {i : Fin n // i.val < k}, E i.val) × (∀ i : Fin n, E i) → ∀ i : Fin n, E i :=
    fun p i ↦ if h : i.val < k then p.1 ⟨i, h⟩ else p.2 i
  have hsm_sf : Measurable sf := measurable_pi_iff.mpr fun i ↦ by
    by_cases h : i.val < k
    · simpa [sf, h, Function.comp_def] using
        (measurable_pi_apply (⟨i, h⟩ : {i : Fin n // i.val < k})).comp measurable_fst
    · simpa [sf, h, Function.comp_def] using (measurable_pi_apply i).comp measurable_snd
  exact ((hf.comp_measurable hsm_sf).integral_prod_right' (ν := Measure.pi μ)).comp_measurable
    (comap_measurable _)

private lemma prefixExp_ae_eq_condExp (μ : ∀ i : Fin n, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) {f : (∀ i : Fin n, E i) → ℝ}
    (hf_sm : StronglyMeasurable f) (hf_int : Integrable f (Measure.pi μ)) :
    prefixExp μ k f =ᵐ[Measure.pi μ] (Measure.pi μ)[f | prefixMeasSpace E k] := by
  have hm := prefixMeasSpace_le E k
  have : IsFiniteMeasure ((Measure.pi μ).trim hm) := isFiniteMeasure_trim hm
  have hmp := measurePreserving_prefixSplice μ k
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ (hmp.integrable_comp_of_integrable hf_int).integral_prod_left.integrableOn)
    (fun s hs _ ↦ ?_) (stronglyMeasurable_prefixExp μ k hf_sm).aestronglyMeasurable
  obtain ⟨A, hA, rfl⟩ := hs
  let s' : Set (∀ i : Fin n, E i) :=
    (fun (x : ∀ i : Fin n, E i) (i : {i : Fin n // i.val < k}) ↦ x i.val) ⁻¹' A
  have hs'_pi : MeasurableSet s' := hm s' ⟨A, hA, rfl⟩
  have hmem : ∀ x z : ∀ i : Fin n, E i, prefixSplice k x z ∈ s' ↔ x ∈ s' := fun x z ↦ by
    change (fun i : {i : Fin n // i.val < k} ↦ prefixSplice k x z i.val) ∈ A ↔ _
    rw [show (fun i : {i : Fin n // i.val < k} ↦ prefixSplice k x z i.val) =
        fun i : {i : Fin n // i.val < k} ↦ x i.val by ext i; simp [prefixSplice, i.property]]; rfl
  have hind : ∀ x, s'.indicator (prefixExp μ k f) x =
      ∫ z, s'.indicator f (prefixSplice k x z) ∂Measure.pi μ := fun x ↦ by
    by_cases hx : x ∈ s'
    · simp only [Set.indicator_of_mem hx, prefixExp]
      exact integral_congr_ae (ae_of_all _ fun z ↦
        (Set.indicator_of_mem ((hmem x z).mpr hx) f).symm)
    · simp only [Set.indicator_of_notMem hx]
      symm; rw [integral_congr_ae (ae_of_all _ fun z ↦
        Set.indicator_of_notMem (mt (hmem x z).mp hx) f), integral_zero]
  rw [← integral_indicator hs'_pi, ← integral_indicator hs'_pi]
  simp_rw [hind]
  exact integral_prod_comp_eq hmp (hf_int.indicator hs'_pi)

private lemma prefixExp_succ_sub_ae_eq_prefixExp_sub_coordExp (μ : ∀ i : Fin n, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (k : Fin n) {f : (∀ i : Fin n, E i) → ℝ}
    (hf_int : Integrable f (Measure.pi μ)) :
    (fun x ↦ prefixExp μ (k.val + 1) f x - prefixExp μ k.val f x) =ᵐ[Measure.pi μ]
      prefixExp μ (k.val + 1) (fun x ↦ f x - coordExp μ k f x) := by
  have hmp_u := measurePreserving_update μ k
  have hf_k := (measurePreserving_prefixSplice μ k.val).integrable_comp_of_integrable hf_int
  have hf_k1 := (measurePreserving_prefixSplice μ (k.val + 1)).integrable_comp_of_integrable hf_int
  have hce_k1 := (measurePreserving_prefixSplice μ (k.val + 1)).integrable_comp_of_integrable
    (hmp_u.integrable_comp_of_integrable hf_int).integral_prod_left
  have hupd : ∀ (x z : ∀ i : Fin n, E i) (y : E k),
      Function.update (prefixSplice (k.val + 1) x z) k y =
        prefixSplice k.val x (Function.update z k y) := fun x z y ↦ by
    ext i; by_cases hik : i = k
    · subst hik; simp [prefixSplice]
    · rw [Function.update_of_ne hik]; by_cases hi : i.val < k.val
      · simp [prefixSplice, hi, Nat.lt_succ_of_lt hi]
      · simp [prefixSplice, hi, show ¬ i.val < k.val + 1 from fun h ↦ hik (Fin.ext (by omega)),
          Function.update_of_ne hik]
  filter_upwards [((integrable_prod_iff hf_k.aestronglyMeasurable).mp hf_k).1,
    ((integrable_prod_iff hf_k1.aestronglyMeasurable).mp hf_k1).1,
    ((integrable_prod_iff hce_k1.aestronglyMeasurable).mp hce_k1).1] with x hxk hxk1 hxce
  rw [← show prefixExp μ (k.val + 1) (coordExp μ k f) x = prefixExp μ k.val f x by
    simpa only [prefixExp, coordExp_def, hupd] using
      integral_prod_comp_eq hmp_u (f := fun z ↦ f (prefixSplice k.val x z)) hxk]
  exact (integral_sub hxk1 hxce).symm

/-- **Nonlinear Marcinkiewicz–Zygmund inequality on product spaces** ($p \ge 2$, $(2/p)$-power form;
Rio 2009): for a product of probability spaces $\bigotimes_{i \in \mathrm{Fin}\,n} \mu_i$ and
$f \in L^p(\bigotimes_i \mu_i)$ with $p \ge 2$,
$\bigl(\mathbb{E}[|f|^p]\bigr)^{2/p} \le |\mathbb{E}[f]|^2 +
(p - 1)\sum_{k \in \mathrm{Fin}\,n} \bigl(\mathbb{E}[|f - \mathbb{E}_k f|^p]\bigr)^{2/p}$. -/
theorem rpow_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp (μ : ∀ i : Fin n, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {p : ℝ} (hp : 2 ≤ p) {f : (∀ i : Fin n, E i) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) :
    (∫ x, |f x| ^ p ∂Measure.pi μ) ^ (2 / p) ≤
      |∫ x, f x ∂Measure.pi μ| ^ 2 +
        (p - 1) * ∑ k : Fin n, (∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ) ^ (2 / p) := by
  have hp1 : 1 ≤ p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[Measure.pi μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg : MemLp g (ENNReal.ofReal p) (Measure.pi μ) := hf.ae_eq hfg
  have hg_int : Integrable g (Measure.pi μ) := hg.integrable h1p
  suffices hgoal : (∫ x, |g x| ^ p ∂Measure.pi μ) ^ (2 / p) ≤
      |∫ x, g x ∂Measure.pi μ| ^ 2 +
        (p - 1) * ∑ k : Fin n, (∫ x, |g x - coordExp μ k g x| ^ p ∂Measure.pi μ) ^ (2 / p) by
    have hL : ∫ x, |f x| ^ p ∂Measure.pi μ = ∫ x, |g x| ^ p ∂Measure.pi μ :=
      integral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])
    have hS : ∀ k : Fin n, ∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ =
        ∫ x, |g x - coordExp μ k g x| ^ p ∂Measure.pi μ := fun k ↦
      integral_congr_ae <| by
        filter_upwards [hfg, coordExp_ae_eq_of_ae_eq μ k hfg] with _ h1 h2; rw [h1, h2]
    simpa only [hL, integral_congr_ae hfg, hS] using hgoal
  let D : Fin n → (∀ i : Fin n, E i) → ℝ :=
    fun k x ↦ prefixExp μ (k.val + 1) g x - prefixExp μ k.val g x
  have hpe_Lp : ∀ j : ℕ, MemLp (prefixExp μ j g) (ENNReal.ofReal p) (Measure.pi μ) := fun j ↦
    (integral_prod_memLp_and_abs_rpow_le (measurePreserving_prefixSplice μ j) hp1 hg).1
  have hD_Lp : ∀ k : Fin n, MemLp (D k) (ENNReal.ofReal p) (Measure.pi μ) :=
    fun k ↦ (hpe_Lp (k.val + 1)).sub (hpe_Lp k.val)
  have hD_sm : ∀ k : Fin n, StronglyMeasurable[prefixMeasSpace E k.succ.val] (D k) := fun k ↦
    (stronglyMeasurable_prefixExp μ (k.val + 1) hg_sm).sub
      ((stronglyMeasurable_prefixExp μ k.val hg_sm).mono
        (prefixMeasSpace_mono E (Nat.le_succ k.val)))
  have hD_ce : ∀ k : Fin n,
      (Measure.pi μ)[D k | prefixMeasSpace E k.castSucc.val] =ᵐ[Measure.pi μ] 0 := fun k ↦ by
    have hce1 := (condExp_congr_ae (prefixExp_ae_eq_condExp μ (k.val + 1) hg_sm hg_int)).trans
      (condExp_condExp_of_le (prefixMeasSpace_mono E (Nat.le_succ k.val))
        (prefixMeasSpace_le E (k.val + 1)))
    have hce0 := (condExp_congr_ae (prefixExp_ae_eq_condExp μ k.val hg_sm hg_int)).trans
      (condExp_condExp_of_le le_rfl (prefixMeasSpace_le E k.val))
    filter_upwards [condExp_sub ((hpe_Lp (k.val + 1)).integrable h1p)
      ((hpe_Lp k.val).integrable h1p) (prefixMeasSpace E k.val), hce1, hce0] with x hs ha hb
    change (Measure.pi μ)[prefixExp μ (k.val + 1) g - prefixExp μ k.val g |
      prefixMeasSpace E k.val] x = 0
    rw [hs, Pi.sub_apply, ha, hb, sub_self]
  have hrio := rpow_integral_abs_const_add_sum_le_of_condExp_zero
    (m := fun k : Fin (n + 1) ↦ prefixMeasSpace E k.val)
    (fun k ↦ prefixMeasSpace_le E k.val) (fun _ _ hab ↦ prefixMeasSpace_mono E hab)
    (∫ z, g z ∂Measure.pi μ) hp hD_Lp hD_sm hD_ce
  rw [show (fun x ↦ |(∫ z, g z ∂Measure.pi μ) + ∑ k : Fin n, D k x| ^ p) =
      fun x ↦ |g x| ^ p by
    ext x
    have hsum : ∑ k : Fin n, D k x = prefixExp μ n g x - prefixExp μ 0 g x := by
      simp only [D]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ prefixExp μ (k + 1) g x - prefixExp μ k g x) n]
      exact Finset.sum_range_sub (fun k ↦ prefixExp μ k g x) n
    have h0 : prefixExp μ 0 g x = ∫ z, g z ∂Measure.pi μ := by
      simp [prefixExp, show ∀ z, prefixSplice 0 x z = z from fun _ ↦ by ext; simp [prefixSplice]]
    have hn : prefixExp μ n g x = g x := by
      simp [prefixExp, show ∀ z, prefixSplice n x z = x from
        fun _ ↦ by ext i; simp [prefixSplice, i.isLt]]
    rw [hsum, h0, hn, add_sub_cancel]] at hrio
  refine hrio.trans <| add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_
      (by positivity)) (by linarith))
  rw [show ∫ x, |D k x| ^ p ∂Measure.pi μ =
      ∫ x, |prefixExp μ (k.val + 1) (fun y ↦ g y - coordExp μ k g y) x| ^ p ∂Measure.pi μ from
    integral_congr_ae <| (prefixExp_succ_sub_ae_eq_prefixExp_sub_coordExp μ k hg_int).mono
      fun _ hx ↦ by dsimp only [D] at hx ⊢; rw [hx]]
  exact (integral_prod_memLp_and_abs_rpow_le
    (measurePreserving_prefixSplice μ (k.val + 1)) hp1 (hg.sub (memLp_coordExp μ k hp1 hg))).2

/-- **Nonlinear Marcinkiewicz–Zygmund inequality on product spaces** ($p \ge 2$, $(1/p)$-power):
$\bigl(\mathbb{E}[|f|^p]\bigr)^{1/p} \le \bigl(|\mathbb{E}[f]|^2 +
(p - 1)\sum_{k \in \mathrm{Fin}\,n} (\mathbb{E}[|f - \mathbb{E}_k f|^p])^{2/p}\bigr)^{1/2}$. -/
theorem rpow_one_div_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp
    (μ : ∀ i : Fin n, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] {p : ℝ} (hp : 2 ≤ p)
    {f : (∀ i : Fin n, E i) → ℝ} (hf : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) :
    (∫ x, |f x| ^ p ∂Measure.pi μ) ^ (1 / p) ≤
      (|∫ x, f x ∂Measure.pi μ| ^ 2 +
        (p - 1) * ∑ k : Fin n,
          (∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
  have hnonneg : 0 ≤ ∫ x, |f x| ^ p ∂Measure.pi μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  calc (∫ x, |f x| ^ p ∂Measure.pi μ) ^ (1 / p)
      = ((∫ x, |f x| ^ p ∂Measure.pi μ) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hnonneg]; congr 1; field_simp [(by linarith : (0 : ℝ) < p).ne']
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _)
        (rpow_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp μ hp hf) (by positivity)

/-- **Centered nonlinear Marcinkiewicz–Zygmund inequality on product spaces** ($p \ge 2$):
$\bigl(\mathbb{E}[|f - \mathbb{E}[f]|^p]\bigr)^{1/p} \le
\sqrt{p - 1}\,\bigl(\sum_{k \in \mathrm{Fin}\,n}
(\mathbb{E}[|f - \mathbb{E}_k f|^p])^{2/p}\bigr)^{1/2}$. -/
theorem rpow_one_div_integral_abs_sub_integral_rpow_le_sum_sub_coordExp
    (μ : ∀ i : Fin n, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)] {p : ℝ} (hp : 2 ≤ p)
    {f : (∀ i : Fin n, E i) → ℝ} (hf : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) :
    (∫ x, |f x - ∫ y, f y ∂Measure.pi μ| ^ p ∂Measure.pi μ) ^ (1 / p) ≤
      √(p - 1) *
        (∑ k : Fin n,
          (∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  set m : ℝ := ∫ y, f y ∂Measure.pi μ
  let g : (∀ i : Fin n, E i) → ℝ := fun x ↦ f x - m
  have hg : MemLp g (ENNReal.ofReal p) (Measure.pi μ) := hf.sub (memLp_const m)
  have hg_mean : ∫ x, g x ∂Measure.pi μ = 0 := by
    rw [integral_sub (hf.integrable h1p) (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self]
  have hsub_eq : ∀ k : Fin n, ∫ x, |g x - coordExp μ k g x| ^ p ∂Measure.pi μ =
      ∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ := fun k ↦ by
    have hcomp := (measurePreserving_update μ k).integrable_comp_of_integrable (hf.integrable h1p)
    refine integral_congr_ae <|
      (((integrable_prod_iff hcomp.aestronglyMeasurable).mp hcomp).1).mono fun x hx ↦ ?_
    dsimp only [g]; rw [coordExp_sub μ k hx (integrable_const m), coordExp_const]; ring_nf
  have hsum_nonneg : 0 ≤ ∑ k : Fin n,
      (∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ) ^ (2 / p) :=
    sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  simpa only [hg_mean, abs_zero, zero_pow two_ne_zero, zero_add, hsub_eq,
    Real.mul_rpow (by linarith : 0 ≤ p - 1) hsum_nonneg, ← Real.sqrt_eq_rpow] using
    rpow_one_div_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp μ hp hg

end ProductSpace

/-- **Nonlinear Marcinkiewicz–Zygmund inequality for mutually independent random variables**
($p \ge 2$): pullback of
`ProbabilityTheory.rpow_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp` along an
independent family `X : ∀ i : Fin n, Ω → E i`. -/
theorem rpow_integral_abs_comp_le_sq_integral_add_sum_sub_coordExp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasurableSpace (E i)] {X : ∀ i : Fin n, Ω → E i} (hindep : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) {p : ℝ} (hp : 2 ≤ p) {f : (∀ i : Fin n, E i) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (Measure.pi fun i ↦ P.map (X i))) :
    (∫ ω, |f (fun i ↦ X i ω)| ^ p ∂P) ^ (2 / p) ≤
      |∫ ω, f (fun i ↦ X i ω) ∂P| ^ 2 +
        (p - 1) * ∑ k : Fin n,
          (∫ ω, |f (fun i ↦ X i ω) -
            coordExp (fun i ↦ P.map (X i)) k f (fun i ↦ X i ω)| ^ p ∂P) ^ (2 / p) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hXm i) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  let μ : ∀ i : Fin n, Measure (E i) := fun i ↦ P.map (X i)
  let Φ : Ω → ∀ i : Fin n, E i := fun ω i ↦ X i ω
  have hmap : P.map Φ = Measure.pi μ := hindep.map_fun_eq_pi_map hXm
  have hpull : ∀ g : (∀ i : Fin n, E i) → ℝ, AEStronglyMeasurable g (Measure.pi μ) →
      ∫ ω, g (Φ ω) ∂P = ∫ x, g x ∂Measure.pi μ :=
    fun g hg ↦ by rw [← hmap, integral_map (AEMeasurable.of_eval hXm) (hmap ▸ hg)]
  have hcont : Continuous fun r : ℝ ↦ |r| ^ p := by fun_prop
  have h1 := hpull (fun x ↦ |f x| ^ p) (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  have h2 := hpull f hf.aestronglyMeasurable
  have h3 : ∀ k : Fin n, ∫ ω, |f (Φ ω) - coordExp μ k f (Φ ω)| ^ p ∂P =
      ∫ x, |f x - coordExp μ k f x| ^ p ∂Measure.pi μ := fun k ↦
    hpull _ (hcont.comp_aestronglyMeasurable
      (hf.sub (memLp_coordExp μ k (by linarith) hf)).aestronglyMeasurable)
  simpa only [Φ, μ, h1, h2, h3] using
    rpow_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp μ hp hf

/-- **Sample-mean $L^p$ ($p \ge 2$) moment bound** for mutually independent mean-zero random
variables with uniform $p$-th moment bound $M$: for $n \ge 1$ and $p \ge 2$,
$\mathbb{E}[|n^{-1}\sum_{i=0}^{n-1} X_i|^p] \le (p - 1)^{p/2}\,n^{-p/2}\,M$. -/
theorem integral_abs_sampleMean_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {p M : ℝ} (hp : 2 ≤ p)
    (hX : ∀ i : Fin n, MemLp (X i) (ENNReal.ofReal p) P) (hindep : iIndepFun X P)
    (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0)
    (hM : ∀ i : Fin n, ∫ ω, |X i ω| ^ p ∂P ≤ M) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω| ^ p ∂P ≤
      (p - 1) ^ (p / 2) * (n : ℝ) ^ (-(p / 2)) * M := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_nn : 0 ≤ M :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p).trans (hM ⟨0, hn⟩)
  have hXm : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦ (hX i).aestronglyMeasurable.aemeasurable
  have : ∀ i : Fin n, IsProbabilityMeasure (P.map (X i)) := fun i ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hXm i) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  let μ : Fin n → Measure ℝ := fun i ↦ P.map (X i)
  let f : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, x i
  have hf_Lp : MemLp f (ENNReal.ofReal p) (Measure.pi μ) :=
    (show (∑ i : Fin n, fun x : Fin n → ℝ ↦ x i) = f by ext x; simp [f]) ▸
      memLp_finsetSum' univ fun i _ ↦
        ((memLp_map_measure_iff aestronglyMeasurable_id (hXm i)).mpr
          (hX i)).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)
  have hce_sum : ∀ (k : Fin n) (x : Fin n → ℝ), f x - coordExp μ k f x = x k := fun k x ↦ by
    have hid_int : Integrable (fun y : ℝ ↦ y) (μ k) :=
      (integrable_map_measure aestronglyMeasurable_id (hXm k)).mpr ((hX k).integrable h1p)
    have hupd : ∀ y : ℝ, f (Function.update x k y) = y + ∑ i ∈ univ.erase k, x i := fun y ↦ by
      simp only [f, ← add_sum_erase _ _ (mem_univ k), Function.update_self]
      exact congrArg _ (sum_congr rfl fun i hi ↦ Function.update_of_ne (ne_of_mem_erase hi) y x)
    rw [coordExp_def, show ∫ y, f (Function.update x k y) ∂(μ k) = ∑ i ∈ univ.erase k, x i by
      simp_rw [hupd]
      rw [integral_add hid_int (integrable_const _),
        show ∫ y : ℝ, y ∂(μ k) = 0 by
          rw [integral_map (f := fun y : ℝ ↦ y) (hXm k) aestronglyMeasurable_id]; exact hmean k,
        zero_add, integral_const, probReal_univ, one_smul],
      show f x = x k + ∑ i ∈ univ.erase k, x i from (add_sum_erase _ _ (mem_univ k)).symm]; ring
  have hrio := rpow_integral_abs_comp_le_sq_integral_add_sum_sub_coordExp hindep hXm hp hf_Lp
  have hmean_f : ∫ ω, f (fun i ↦ X i ω) ∂P = 0 := by
    simp only [f]; rw [integral_finsetSum univ fun i _ ↦ (hX i).integrable h1p]
    exact sum_eq_zero fun i _ ↦ hmean i
  have hsum_nn : 0 ≤ ∫ ω, |∑ i : Fin n, X i ω| ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hsum_bd : (∫ ω, |∑ i : Fin n, X i ω| ^ p ∂P) ^ (2 / p) ≤
      (p - 1) * ((n : ℝ) * M ^ (2 / p)) := by
    simp only [hmean_f, abs_zero, zero_pow two_ne_zero, zero_add] at hrio
    simp_rw [show ∀ (k : Fin n) (ω : Ω),
        f (fun i ↦ X i ω) - coordExp (fun i ↦ P.map (X i)) k f (fun i ↦ X i ω) = X k ω from
      fun k ω ↦ hce_sum k (fun i ↦ X i ω)] at hrio
    refine hrio.trans <| mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact (sum_le_sum fun k _ ↦ Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (hM k) (by positivity)).trans_eq
      (by simp)
  have hsum_p : ∫ ω, |∑ i : Fin n, X i ω| ^ p ∂P ≤ (p - 1) ^ (p / 2) * (n : ℝ) ^ (p / 2) * M := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hsum_bd (by positivity : 0 ≤ p / 2)
    rw [← Real.rpow_mul hsum_nn, Real.mul_rpow (by linarith)
        (mul_nonneg hn_pos.le (Real.rpow_nonneg hM_nn _)),
      Real.mul_rpow hn_pos.le (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_nn,
      show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one, Real.rpow_one,
      ← mul_assoc] at hpow
    exact hpow
  rw [show ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω| ^ p ∂P =
      (n : ℝ) ^ (-p) * ∫ ω, |∑ i : Fin n, X i ω| ^ p ∂P by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (inv_pos.mpr hn_pos),
      Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]]
  exact (mul_le_mul_of_nonneg_left hsum_p (Real.rpow_nonneg hn_pos.le _)).trans_eq <| by
    rw [show (n : ℝ) ^ (-p) * ((p - 1) ^ (p / 2) * (n : ℝ) ^ (p / 2) * M) =
      (p - 1) ^ (p / 2) * ((n : ℝ) ^ (-p) * (n : ℝ) ^ (p / 2)) * M by ring,
      ← Real.rpow_add hn_pos, show -p + p / 2 = -(p / 2) by ring]

/-- **Sample-mean $L^p$ ($p \ge 2$) moment bound** in `Finset.sup'` form for mutually independent
mean-zero random variables:
$\mathbb{E}[|n^{-1}\sum_{i=0}^{n-1} X_i|^p] \le
(p - 1)^{p/2}\,n^{-p/2}\,\max_{i \in \mathrm{Fin}\,n} \mathbb{E}[|X_i|^p]$. -/
theorem integral_abs_sampleMean_rpow_le_sup' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX : ∀ i : Fin n, MemLp (X i) (ENNReal.ofReal p) P) (hindep : iIndepFun X P)
    (hmean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω| ^ p ∂P ≤
      (p - 1) ^ (p / 2) * (n : ℝ) ^ (-(p / 2)) *
        univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i ↦ ∫ ω, |X i ω| ^ p ∂P) :=
  integral_abs_sampleMean_rpow_le hn hp hX hindep hmean fun i ↦
    le_sup' (fun j ↦ ∫ ω, |X j ω| ^ p ∂P) (mem_univ i)

end NonlinearMarcinkiewiczZygmund

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure :=
  inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false _))

private def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> simp [rademacherSign]

private lemma rademacher_fin2_moments :
    let μ : Fin 2 → Measure Bool := fun _ ↦ fairBoolMeasure
    (∫ b, rademacherSign b ∂fairBoolMeasure = 0) ∧
    (∀ i : Fin 2, ∫ x, rademacherSign (x i) ∂Measure.pi μ = 0) ∧
    (∀ i : Fin 2, ∫ x, |rademacherSign (x i)| ^ (2 : ℝ) ∂Measure.pi μ = 1) ∧
    StronglyMeasurable[prefixMeasSpace (fun _ : Fin 2 ↦ Bool) 1]
      (fun x : Fin 2 → Bool ↦ rademacherSign (x 0)) ∧
    (Measure.pi μ)[fun x : Fin 2 → Bool ↦ rademacherSign (x 1) |
      prefixMeasSpace (fun _ : Fin 2 ↦ Bool) 1] =ᵐ[Measure.pi μ] 0 ∧
    ∫ x, |rademacherSign (x 0) + rademacherSign (x 1)| ^ (2 : ℝ) ∂Measure.pi μ = 2 := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBoolMeasure
  have hr_mean : ∫ b, rademacherSign b ∂fairBoolMeasure = 0 := by
    rw [fairBoolMeasure, integral_bernoulliMeasure]; simp [rademacherSign]; norm_num
  have hmean : ∀ i : Fin 2, ∫ x, rademacherSign (x i) ∂Measure.pi μ = 0 := fun i ↦ by
    rw [show ∫ x, rademacherSign (x i) ∂Measure.pi μ =
        ∫ b, rademacherSign b ∂(Measure.pi μ).map (fun x : Fin 2 → Bool ↦ x i) from
      (integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite rademacherSign).aestronglyMeasurable).symm,
      (measurePreserving_eval μ i).map_eq]; exact hr_mean
  have hsq : ∀ i : Fin 2, ∫ x, |rademacherSign (x i)| ^ (2 : ℝ) ∂Measure.pi μ = 1 :=
    fun _ ↦ by simp [abs_rademacherSign]
  have hX_sm : StronglyMeasurable[prefixMeasSpace (fun _ : Fin 2 ↦ Bool) 1]
      (fun x : Fin 2 → Bool ↦ rademacherSign (x 0)) := by
    rw [show (fun x : Fin 2 → Bool ↦ rademacherSign (x 0)) =
        (fun u : ∀ _ : {i : Fin 2 // i.val < 1}, Bool ↦ rademacherSign (u ⟨0, by omega⟩)) ∘
        (fun (x : Fin 2 → Bool) (i : {i : Fin 2 // i.val < 1}) ↦ x i.val) from rfl]
    exact ((measurable_of_finite rademacherSign).comp
      (measurable_pi_apply _)).stronglyMeasurable.comp_measurable (comap_measurable _)
  have hY_sm : StronglyMeasurable (fun x : Fin 2 → Bool ↦ rademacherSign (x 1)) :=
    ((measurable_of_finite rademacherSign).comp (measurable_pi_apply 1)).stronglyMeasurable
  have hY0 : (Measure.pi μ)[fun x : Fin 2 → Bool ↦ rademacherSign (x 1) |
      prefixMeasSpace (fun _ : Fin 2 ↦ Bool) 1] =ᵐ[Measure.pi μ] 0 := by
    have h := (prefixExp_ae_eq_condExp μ 1 hY_sm Integrable.of_finite).symm
    rwa [show prefixExp μ 1 (fun x : Fin 2 → Bool ↦ rademacherSign (x 1)) = 0 by
      ext; simp only [prefixExp, prefixSplice, show ¬ (1 : Fin 2).val < 1 by decide, ↓reduceIte,
        Pi.zero_apply]; exact hmean 1] at h
  have hsq_add : ∫ x, |rademacherSign (x 0) + rademacherSign (x 1)| ^ (2 : ℝ) ∂Measure.pi μ =
      2 := by
    rw [show (fun x : Fin 2 → Bool ↦ |rademacherSign (x 0) + rademacherSign (x 1)| ^ (2 : ℝ)) =
        fun x ↦ (|rademacherSign (x 0)| ^ (2 : ℝ) +
          2 * (rademacherSign (x 0) * rademacherSign (x 1))) + |rademacherSign (x 1)| ^ (2 : ℝ) by
      ext x; simp only [Real.rpow_two, sq_abs]; ring,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hsq 0, hsq 1,
      integral_mul_eq_zero_of_condExp_zero (prefixMeasSpace_le _ 1) hX_sm
        Integrable.of_finite Integrable.of_finite hY0]; norm_num
  exact ⟨hr_mean, hmean, hsq, hX_sm, hY0, hsq_add⟩

/-- Exact $p = 2$ sharpness and non-vacuity witness for
`ProbabilityTheory.rpow_integral_abs_rpow_le_sq_integral_add_sum_sub_coordExp` on `Fin 2 → Bool`
with fair Bernoulli coordinates and $f(x) = r(x_0) + r(x_1)$ ($2 = 0 + 1 \cdot (1 + 1)$). -/
theorem exists_sharp_rpow_integral_abs_rpow_coordExp_rademacher :
    ∃ (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i)) (f : (Fin 2 → Bool) → ℝ),
      MemLp f (ENNReal.ofReal 2) (Measure.pi μ) ∧
      (∫ x, |f x| ^ (2 : ℝ) ∂Measure.pi μ) ^ (2 / (2 : ℝ)) = 2 ∧
      (∫ x, |f x| ^ (2 : ℝ) ∂Measure.pi μ) ^ (2 / (2 : ℝ)) =
        |∫ x, f x ∂Measure.pi μ| ^ 2 +
          ((2 : ℝ) - 1) * ∑ k : Fin 2,
            (∫ x, |f x - coordExp μ k f x| ^ (2 : ℝ) ∂Measure.pi μ) ^ (2 / (2 : ℝ)) := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBoolMeasure
  obtain ⟨hr_mean, hmean, hsq, _, _, hsq_f⟩ := rademacher_fin2_moments
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ rademacherSign (x 0) + rademacherSign (x 1)
  have hce0 : ∀ x, coordExp μ 0 f x = rademacherSign (x 1) := fun x ↦ by
    simp only [coordExp_def, f, μ, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [integral_add Integrable.of_finite (integrable_const _), hr_mean, zero_add,
      integral_const, probReal_univ, one_smul]
  have hce1 : ∀ x, coordExp μ 1 f x = rademacherSign (x 0) := fun x ↦ by
    simp only [coordExp_def, f, μ, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rw [integral_add (integrable_const _) Integrable.of_finite, hr_mean, add_zero,
      integral_const, probReal_univ, one_smul]
  refine ⟨μ, inferInstance, f,
    MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable 2 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans_eq (by rw [abs_rademacherSign, abs_rademacherSign]; norm_num)),
    by rw [hsq_f]; norm_num, ?_⟩
  rw [hsq_f, show ∫ x, f x ∂Measure.pi μ = 0 by
      rw [show f = fun x ↦ rademacherSign (x 0) + rademacherSign (x 1) from rfl,
        integral_add Integrable.of_finite Integrable.of_finite, hmean 0, hmean 1, add_zero],
    Fin.sum_univ_two, show ∫ x, |f x - coordExp μ 0 f x| ^ (2 : ℝ) ∂Measure.pi μ = 1 by
      simpa only [f, hce0, add_sub_cancel_right] using hsq 0,
    show ∫ x, |f x - coordExp μ 1 f x| ^ (2 : ℝ) ∂Measure.pi μ = 1 by
      simpa only [f, hce1, add_sub_cancel_left] using hsq 1]; norm_num

/-- Non-vacuity and exact $p = 2$ equality witness for
`ProbabilityTheory.rpow_integral_abs_add_rpow_le_of_condExp_zero` on `Fin 2 → Bool`. -/
theorem exists_sharp_rpow_integral_abs_add_rpow_condExp_zero :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (m : MeasurableSpace (Fin 2 → Bool)) (_ : m ≤ MeasurableSpace.pi)
      (X Y : (Fin 2 → Bool) → ℝ),
      MemLp X (ENNReal.ofReal 2) P ∧ MemLp Y (ENNReal.ofReal 2) P ∧
      StronglyMeasurable[m] X ∧ P[Y | m] =ᵐ[P] 0 ∧
      (∫ ω, |X ω + Y ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) =
        (∫ ω, |X ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) +
          ((2 : ℝ) - 1) * (∫ ω, |Y ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBoolMeasure
  obtain ⟨_, _, hsq, hX_sm, hY0, hsqXY⟩ := rademacher_fin2_moments
  have hmem : ∀ i : Fin 2, MemLp (fun x : Fin 2 → Bool ↦ rademacherSign (x i))
      (ENNReal.ofReal 2) (Measure.pi μ) := fun _ ↦
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, abs_rademacherSign])
  refine ⟨Measure.pi μ, inferInstance, prefixMeasSpace (fun _ : Fin 2 ↦ Bool) 1,
    prefixMeasSpace_le _ 1, _, _, hmem 0, hmem 1, hX_sm, hY0, ?_⟩
  rw [hsqXY, hsq 0, hsq 1]; norm_num

/-- Sharpness of $P[Y \mid m] = 0$ in
`ProbabilityTheory.rpow_integral_abs_add_rpow_le_of_condExp_zero`: $X = Y \equiv 1$ gives $4 > 2$.
-/
theorem exists_counterexample_condExp_zero_dropped :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (m : MeasurableSpace Bool)
      (_ : m ≤ (inferInstance : MeasurableSpace Bool)) (X Y : Bool → ℝ),
      MemLp X (ENNReal.ofReal 2) P ∧ MemLp Y (ENNReal.ofReal 2) P ∧ StronglyMeasurable[m] X ∧
      (∫ ω, |X ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) +
        ((2 : ℝ) - 1) * (∫ ω, |Y ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) <
      (∫ ω, |X ω + Y ω| ^ (2 : ℝ) ∂P) ^ (2 / (2 : ℝ)) := by
  refine ⟨fairBoolMeasure, inferInstance, inferInstance, le_rfl, fun _ ↦ 1, fun _ ↦ 1,
    memLp_const 1, memLp_const 1, stronglyMeasurable_const, ?_⟩
  simp only [integral_const, probReal_univ, one_smul]; norm_num

end Witnesses

end ProbabilityTheory
