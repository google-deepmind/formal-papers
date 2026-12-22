module

public import PaperLib.NumberTheory.SiegelShidlovsky.ExponentialIntegral
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Bounds
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.PrincipalValue
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Rpow
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Squaring
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

/-!
# Exponential Integrals, the Logarithmic Integral, and Ramanujan's Series

This module develops the real analytic theory of the classical exponential integral $E_1(x)$,
the Cauchy principal-value exponential integral $\mathrm{Ei}(x)$, the Cauchy principal-value
logarithmic integral $\mathrm{li}(x)$, and Ramanujan's accelerated odd-harmonic power series:

- The exponential integral $E_1(x) = \int_x^\infty \frac{e^{-t}}{t}\,dt$ on $(0, \infty)$:
  integrability, positivity, derivative $E_1'(x) = -e^{-x}/x$, Sweeney's series identity
  $E_1(x) = -\gamma - \log x - S(-x) = -\gamma - \log x + \sum_{n=0}^\infty
  \frac{(-1)^n x^{n+1}}{(n + 1)(n + 1)!}$, and the tail bound $E_1(x) \le e^{-x}/x$ with
  asymptotic $E_1(x) = \mathcal{O}(e^{-x}/x)$.
- The Cauchy principal-value exponential integral $\mathrm{Ei}(x) = \gamma + \log|x| + S(x)$ for
  $x \ne 0$: derivative $\mathrm{Ei}'(x) = e^x / x$, reflection $\mathrm{Ei}(-x) = -E_1(x)$ for
  $x > 0$, and Cauchy principal-value limits around $t = 0$.
- The Cauchy principal-value logarithmic integral $\mathrm{li}(x) = \mathrm{Ei}(\log x)$ for
  $x > 0$, $x \ne 1$: series expansion, derivative $\mathrm{li}'(x) = (\log x)^{-1}$, strict
  monotonicity on $(0, 1)$ and $(1, \infty)$, improper integral representation on $(0, 1)$,
  Cauchy principal-value limit around $u = 1$ for $x > 1$, bridge
  $\mathrm{li}(x) - \mathrm{Li}(x) = \mathrm{li}(2)$ to `TauCeti.Real.logIntegral`, and
  asymptotic equivalence $\mathrm{li}(x) \sim x / \log x$.
- Ramanujan's accelerated odd-harmonic series identity
  $S(x) = e^{x/2} \sum_{n=0}^\infty \frac{(-1)^n x^{n+1}}{(n+1)!\,2^n}
  \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{1}{2k+1}$ for all $x \in \mathbb{R}$, yielding
  Ramanujan's accelerated expansion of $\mathrm{li}(x)$ for $x > 1$.

## Main declarations

- `Real.expIntegralE1`, `Real.integrableOn_exp_neg_div_Ioi`, `Real.expIntegralE1_pos`,
  `Real.hasDerivAt_expIntegralE1`, `Real.expIntegralE1_eq_series`, `Real.expIntegralE1_eq_tsum`,
  `Real.expIntegralE1_le_exp_neg_div`, `Real.isBigO_expIntegralE1`: exponential integral $E_1$,
  its derivative, Sweeney's series, and exponential tail bound.
- `Real.cauchyExpIntegral`, `Real.cauchyExpIntegral_of_ne_zero`,
  `Real.hasDerivAt_cauchyExpIntegral`, `Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1`,
  `Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg`, `Real.tendsto_cauchyPV_expIntegral`,
  `Real.tendsto_cauchyPV_expIntegral_Iio`: Cauchy principal-value exponential integral.
- `Real.pvLogIntegral`, `Real.pvLogIntegral_eq_series`, `Real.hasDerivAt_pvLogIntegral`,
  `Real.strictMonoOn_pvLogIntegral_Ioi_one`, `Real.strictAntiOn_pvLogIntegral_Ioo`,
  `Real.pvLogIntegral_eq_integral_of_mem_Ioo`, `Real.tendsto_cauchyPV_logIntegral`,
  `Real.pvLogIntegral_sub_logIntegral_eq`, `Real.pvLogIntegral_isEquivalent_div_log`:
  Cauchy principal-value logarithmic integral and bridge to `TauCeti.Real.logIntegral`.
- `Real.ramanujanOddHarmonic`, `Real.ramanujanExpIntegralSeries`,
  `Real.expIntegralSeries_eq_ramanujanExpIntegralSeries`,
  `Real.pvLogIntegral_eq_ramanujan_series`: Ramanujan's accelerated series for $S$ and
  $\mathrm{li}$.

## References

* Dimitrios S. Karas, Alexandros-Apostolos A. Boulogeorgos, George K. Karagiannidis, Arumugam
  Nallanathan, *Physical Layer Security in the Presence of Interference*, arXiv:1803.09090
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

section ExponentialIntegralE1

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-- The exponential integral $E_1(x) = \int_x^\infty \frac{e^{-t}}{t}\,dt$. -/
noncomputable def expIntegralE1 (x : ℝ) : ℝ :=
  ∫ t in Ioi x, exp (-t) / t

/-- Definitional unfolding lemma for `Real.expIntegralE1`. -/
lemma expIntegralE1_def : expIntegralE1 = fun x : ℝ ↦ ∫ t in Ioi x, exp (-t) / t := rfl

/-- Pointwise evaluation of `Real.expIntegralE1`. -/
@[simp, grind =]
lemma expIntegralE1_apply (x : ℝ) : expIntegralE1 x = ∫ t in Ioi x, exp (-t) / t := rfl

private lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi a) := by
  simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a

private lemma integral_exp_neg_Ioi (a : ℝ) :
    ∫ t in Ioi a, exp (-t) = exp (-a) := by
  simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) a

private lemma tendsto_intervalIntegral_left_nhdsGT_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hint : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ ↦ ∫ t in δ..b, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, f t)) := by
  have hIcc : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hsub : Ioo 0 b ⊆ uIcc 0 b := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self
  have h1 := (hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)
  exact h1.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hb))

/-- For every $x > 0$, the integrand $t \mapsto e^{-t} / t$ is Lebesgue integrable on
$(x, \infty)$. -/
theorem integrableOn_exp_neg_div_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ exp (-t) / t) (Ioi x) := by
  refine ((integrableOn_exp_neg_Ioi x).div_const x).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  rw [Real.norm_of_nonneg (div_nonneg (exp_nonneg _) (hx.trans ht).le)]
  exact div_le_div_of_nonneg_left (exp_nonneg _) hx ht.le

/-- Positivity $E_1(x) > 0$ for every $x > 0$. -/
theorem expIntegralE1_pos {x : ℝ} (hx : 0 < x) : 0 < expIntegralE1 x := by
  rw [expIntegralE1_apply]
  have hsub : Ioo x (x + 1) ⊆ Ioi x := fun _ ht ↦ ht.1
  have hle : ∫ t in Ioo x (x + 1), exp (-t) / t ≤ ∫ t in Ioi x, exp (-t) / t :=
    setIntegral_mono_set (integrableOn_exp_neg_div_Ioi hx)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        div_nonneg (exp_nonneg _) (hx.trans ht).le)
      (Eventually.of_forall hsub)
  have hconst : ∫ _ in Ioo x (x + 1), (exp (-(x + 1)) / (x + 1)) ≤
      ∫ t in Ioo x (x + 1), exp (-t) / t := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      ((integrableOn_exp_neg_div_Ioi hx).mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
    exact div_le_div₀ (exp_nonneg _) (exp_le_exp.mpr (by linarith [ht.2])) (hx.trans ht.1) ht.2.le
  have hval : ∫ _ in Ioo x (x + 1), (exp (-(x + 1)) / (x + 1)) = exp (-(x + 1)) / (x + 1) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    simp
  have hpos : 0 < exp (-(x + 1)) / (x + 1) := div_pos (exp_pos _) (by linarith)
  linarith

/-- Explicit exponential upper bound $E_1(x) \le e^{-x} / x$ for every $x > 0$. -/
theorem expIntegralE1_le_exp_neg_div {x : ℝ} (hx : 0 < x) :
    expIntegralE1 x ≤ exp (-x) / x := by
  rw [expIntegralE1_apply]
  calc ∫ t in Ioi x, exp (-t) / t
    _ ≤ ∫ t in Ioi x, exp (-t) / x :=
      setIntegral_mono_on (integrableOn_exp_neg_div_Ioi hx)
        ((integrableOn_exp_neg_Ioi x).div_const x) measurableSet_Ioi fun t ht ↦
        div_le_div_of_nonneg_left (exp_nonneg _) hx ht.le
    _ = (∫ t in Ioi x, exp (-t)) / x := integral_div x _
    _ = exp (-x) / x := by rw [integral_exp_neg_Ioi]

/-- Asymptotic tail bound $E_1(x) = \mathcal{O}(e^{-x} / x)$ as $x \to +\infty$. -/
theorem isBigO_expIntegralE1 :
    expIntegralE1 =O[atTop] fun x : ℝ ↦ exp (-x) / x := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [one_mul, Real.norm_of_nonneg (expIntegralE1_pos hx).le,
    Real.norm_of_nonneg (div_nonneg (exp_nonneg _) hx.le)]
  exact expIntegralE1_le_exp_neg_div hx

/-- Derivative of `Real.expIntegralE1` on $(0, \infty)$: $E_1'(x) = -e^{-x} / x$. -/
theorem hasDerivAt_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt expIntegralE1 (-exp (-x) / x) x := by
  let a : ℝ := x / 2
  have ha : 0 < a := half_pos hx
  have hax : a < x := half_lt_self hx
  have hint_a := integrableOn_exp_neg_div_Ioi ha
  have hev : (fun y : ℝ ↦ expIntegralE1 a - ∫ t in a..y, exp (-t) / t) =ᶠ[𝓝 x] expIntegralE1 := by
    filter_upwards [Ioi_mem_nhds hax] with y (hy : a < y)
    rw [expIntegralE1_apply, expIntegralE1_apply, intervalIntegral.integral_of_le hy.le]
    have hsum : ∫ t in Ioi a, exp (-t) / t =
        (∫ t in Ioc a y, exp (-t) / t) + ∫ t in Ioi y, exp (-t) / t := by
      rw [← Ioc_union_Ioi_eq_Ioi hy.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_a.mono_set Ioc_subset_Ioi_self) (hint_a.mono_set (Ioi_subset_Ioi hy.le))]
    linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ exp (-t) / t) x := by
    have hne : x ≠ 0 := hx.ne'
    fun_prop (disch := assumption)
  have hint_ax : IntervalIntegrable (fun t : ℝ ↦ exp (-t) / t) volume a x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mpr
      (hint_a.mono_set Ioc_subset_Ioi_self)
  have hsm : StronglyMeasurableAtFilter (fun t : ℝ ↦ exp (-t) / t) (𝓝 x) volume :=
    (by fun_prop : Measurable fun t : ℝ ↦ exp (-t) / t).stronglyMeasurable
      |>.stronglyMeasurableAtFilter
  have hd := intervalIntegral.integral_hasDerivAt_right hint_ax hsm hcont
  refine (((hasDerivAt_const x (expIntegralE1 a)).sub hd).congr_of_eventuallyEq
    hev.symm).congr_deriv (by ring)

private lemma hasDerivAt_expIntegralSeries_neg {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ expIntegralSeries (-u)) ((exp (-t) - 1) / t) t := by
  have h := (differentiable_expIntegralSeries (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  refine h.congr_deriv ?_
  have hd_eq : deriv expIntegralSeries (-t) = (exp (-t) - 1) / (-t) :=
    eq_div_of_mul_eq (neg_ne_zero.mpr ht) (by linarith [mul_deriv_expIntegralSeries (-t)])
  rw [hd_eq]; field_simp [ht]

private lemma integrableOn_one_sub_exp_neg_div_Ioc :
    IntegrableOn (fun t : ℝ ↦ (1 - exp (-t)) / t) (Ioc 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hle1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith [ht.1])
  have hge : 1 - t ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) ht.1.le), div_le_one ht.1]
  linarith

private lemma integral_one_sub_exp_neg_div_Ioc :
    ∫ t in Ioc (0 : ℝ) 1, (1 - exp (-t)) / t = -expIntegralSeries (-1) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (exp (-t) - 1) / t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrableOn_one_sub_exp_neg_div_Ioc.neg.congr_fun
      (fun t _ ↦ by dsimp; ring) measurableSet_Ioc
  have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero zero_lt_one hint
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..1, (exp (-t) - 1) / t) (𝓝[>] 0)
      (𝓝 (expIntegralSeries (-1))) := by
    have hcont : Tendsto (fun δ : ℝ ↦ expIntegralSeries (-1) - expIntegralSeries (-δ))
        (𝓝[>] 0) (𝓝 (expIntegralSeries (-1) - expIntegralSeries (-0))) :=
      (tendsto_const_nhds.sub
        (((differentiable_expIntegralSeries.continuous.comp
          continuous_neg).continuousAt.tendsto).congr fun _ ↦ rfl)).mono_left nhdsWithin_le_nhds
    rw [neg_zero, expIntegralSeries_zero, sub_zero] at hcont
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ expIntegralSeries (-u)) (fun t ht ↦ ?_)
      (hint.mono_set (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hδ.1.le))
    · exact hftc.symm
    · rw [uIcc_of_le hδ.2.le] at ht
      exact hasDerivAt_expIntegralSeries_neg (hδ.1.trans_le ht.1).ne'
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [intervalIntegral.integral_of_le zero_le_one] at heq
  have hneg : ∫ t in Ioc (0 : ℝ) 1, (1 - exp (-t)) / t =
      -∫ t in Ioc (0 : ℝ) 1, (exp (-t) - 1) / t := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  linarith

private lemma hasDerivAt_one_sub_exp_neg (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - exp (-u)) (exp (-t)) t := by
  simpa using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)

private lemma expIntegralE1_one_add_expIntegralSeries_neg_one :
    expIntegralE1 1 + expIntegralSeries (-1) = -eulerMascheroniConstant := by
  let K : ℝ → ℝ := fun t ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-t)
  have hK_Ioc : IntegrableOn K (Ioc 0 1) :=
    integrableOn_euler_kernel_Ioi.mono_set Ioc_subset_Ioi_self
  have hK_Ioi : IntegrableOn K (Ioi 1) :=
    integrableOn_euler_kernel_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hK_split : eulerMascheroniConstant =
      (∫ t in Ioc (0 : ℝ) 1, K t) + ∫ t in Ioi (1 : ℝ), K t := by
    rw [eulerMascheroniConstant_eq_integral, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hK_Ioc hK_Ioi]
  have hpart1 : ∫ t in Ioc (0 : ℝ) 1, (K t - (1 - exp (-t)) / t) = log (1 - exp (-1)) := by
    have hint : IntervalIntegrable (fun t : ℝ ↦ K t - (1 - exp (-t)) / t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hK_Ioc.sub integrableOn_one_sub_exp_neg_div_Ioc)
    have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero zero_lt_one hint
    have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ t in δ..1, (K t - (1 - exp (-t)) / t)) (𝓝[>] 0)
        (𝓝 (log (1 - exp (-1)))) := by
      have hratio : Tendsto (fun δ : ℝ ↦ (1 - exp (-δ)) / δ) (𝓝[>] 0) (𝓝 1) := by
        have hd : HasDerivAt (fun u : ℝ ↦ 1 - exp (-u)) 1 0 := by
          simpa using hasDerivAt_one_sub_exp_neg 0
        have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (1 - exp (-t))) (𝓝[>] 0) (𝓝 1) := by
          simpa [slope_def_field] using hd.tendsto_slope_zero_right
        exact hsl.congr fun t ↦ by ring
      have hlog0 : Tendsto (fun δ : ℝ ↦ log ((1 - exp (-δ)) / δ)) (𝓝[>] 0) (𝓝 0) := by
        have h := (continuousAt_log one_ne_zero).tendsto.comp hratio
        rw [log_one] at h
        exact h
      have hsub := (tendsto_const_nhds (x := log (1 - exp (-1)))).sub hlog0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hderiv : ∀ t ∈ uIcc δ 1,
          HasDerivAt (fun u : ℝ ↦ log ((1 - exp (-u)) / u)) (K t - (1 - exp (-t)) / t) t := by
        intro t ht
        rw [uIcc_of_le hδ.2.le] at ht
        have ht0 : 0 < t := hδ.1.trans_le ht.1
        have h1me : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
        have hd_div := (hasDerivAt_one_sub_exp_neg t).div (hasDerivAt_id t) ht0.ne'
        refine (hd_div.log (div_pos h1me ht0).ne').congr_deriv ?_
        dsimp [K]; field_simp [ht0.ne', h1me.ne']; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hint.mono_set (by
          rw [uIcc_of_le hδ.2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hδ.1.le))
      simpa using hftc.symm
    have heq := tendsto_nhds_unique hlim1 hlim2
    rwa [intervalIntegral.integral_of_le zero_le_one] at heq
  have hpart2 : ∫ t in Ioi (1 : ℝ), (K t + exp (-t) / t) = -log (1 - exp (-1)) := by
    have hint_Ioi : IntegrableOn (fun t : ℝ ↦ K t + exp (-t) / t) (Ioi 1) :=
      hK_Ioi.add (integrableOn_exp_neg_div_Ioi zero_lt_one)
    have hlim1 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint_Ioi tendsto_id
    have hlim2 : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, (K t + exp (-t) / t)) atTop
        (𝓝 (-log (1 - exp (-1)))) := by
      have hexp0 : Tendsto (fun R : ℝ ↦ 1 - exp (-R)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
      have hlogR : Tendsto (fun R : ℝ ↦ log (1 - exp (-R)) - log (1 - exp (-1))) atTop
          (𝓝 (-log (1 - exp (-1)))) := by
        have h := ((continuousAt_log one_ne_zero).tendsto.comp hexp0).sub
          (tendsto_const_nhds (x := log (1 - exp (-1))))
        rw [log_one, zero_sub] at h
        exact h
      refine hlogR.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hderiv : ∀ t ∈ uIcc (1 : ℝ) R,
          HasDerivAt (fun u : ℝ ↦ log (1 - exp (-u))) (K t + exp (-t) / t) t := by
        intro t ht
        rw [uIcc_of_le hR] at ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        have h1me : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
        refine ((hasDerivAt_one_sub_exp_neg t).log h1me.ne').congr_deriv ?_
        dsimp [K]; field_simp [ht0.ne', h1me.ne']; ring
      have hint_1R : IntervalIntegrable (fun t : ℝ ↦ K t + exp (-t) / t) volume 1 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
          (hint_Ioi.mono_set Ioc_subset_Ioi_self)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_1R).symm
    exact tendsto_nhds_unique hlim1 hlim2
  rw [integral_sub hK_Ioc integrableOn_one_sub_exp_neg_div_Ioc,
    integral_one_sub_exp_neg_div_Ioc] at hpart1
  rw [integral_add hK_Ioi (integrableOn_exp_neg_div_Ioi zero_lt_one), ← expIntegralE1_apply]
    at hpart2
  linarith

/-- **Sweeney's series identity** for the exponential integral $E_1(x)$ ($x > 0$):
$E_1(x) = -\gamma - \log x - S(-x)$. -/
theorem expIntegralE1_eq_series {x : ℝ} (hx : 0 < x) :
    expIntegralE1 x = -eulerMascheroniConstant - log x - expIntegralSeries (-x) := by
  let g : ℝ → ℝ := fun t ↦ expIntegralE1 t + log t + expIntegralSeries (-t)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g 0 t := by
    intro t (ht : 0 < t)
    refine (((hasDerivAt_expIntegralE1 ht).add (hasDerivAt_log ht.ne')).add
      (hasDerivAt_expIntegralSeries_neg ht.ne')).congr_deriv ?_
    field_simp [ht.ne']; ring
  have hg_const : g x = g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hg_deriv t ht).deriv) hx zero_lt_one
  have h1 : expIntegralE1 x + log x + expIntegralSeries (-x) =
      expIntegralE1 1 + expIntegralSeries (-1) := by
    simpa [g, log_one] using hg_const
  linarith [expIntegralE1_one_add_expIntegralSeries_neg_one]

/-- Explicit alternating factorial series expansion for $E_1(x)$ ($x > 0$):
$E_1(x) = -\gamma - \log x + \sum_{n=0}^\infty \frac{(-1)^n x^{n+1}}{(n + 1)(n + 1)!}$. -/
theorem expIntegralE1_eq_tsum {x : ℝ} (hx : 0 < x) :
    expIntegralE1 x = -eulerMascheroniConstant - log x +
      ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by
  rw [expIntegralE1_eq_series hx, expIntegralSeries_apply, sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [neg_pow, pow_succ (-1 : ℝ)]; ring

end ExponentialIntegralE1

section CauchyExpIntegral

open Filter MeasureTheory Set
open scoped Topology

/-- The Cauchy principal-value exponential integral $\mathrm{Ei}(x)$, equal to
$\gamma + \log|x| + S(x)$ for $x \ne 0$ and totalized to $0$ at $x = 0$. -/
noncomputable def cauchyExpIntegral (x : ℝ) : ℝ :=
  if x = 0 then 0 else eulerMascheroniConstant + log |x| + expIntegralSeries x

/-- Definitional unfolding lemma for `Real.cauchyExpIntegral`. -/
lemma cauchyExpIntegral_def :
    cauchyExpIntegral =
      fun x : ℝ ↦ if x = 0 then 0 else eulerMascheroniConstant + log |x| + expIntegralSeries x :=
  rfl

/-- Totalized value of `Real.cauchyExpIntegral` at the singularity $x = 0$. -/
@[simp, grind =]
lemma cauchyExpIntegral_zero : cauchyExpIntegral 0 = 0 := by
  simp [cauchyExpIntegral_def]

/-- Series evaluation of `Real.cauchyExpIntegral` for every $x \ne 0$:
$\mathrm{Ei}(x) = \gamma + \log|x| + S(x)$. -/
theorem cauchyExpIntegral_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    cauchyExpIntegral x = eulerMascheroniConstant + log |x| + expIntegralSeries x := by
  simp [cauchyExpIntegral_def, hx]

/-- Derivative of `Real.cauchyExpIntegral` at every $x \ne 0$:
$\mathrm{Ei}'(x) = e^x / x$. -/
theorem hasDerivAt_cauchyExpIntegral {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt cauchyExpIntegral (exp x / x) x := by
  have hev : (fun y : ℝ ↦ eulerMascheroniConstant + log y + expIntegralSeries y) =ᶠ[𝓝 x]
      cauchyExpIntegral := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y (hy : y ≠ 0)
    rw [cauchyExpIntegral_of_ne_zero hy, log_abs]
  have hd_S : HasDerivAt expIntegralSeries ((exp x - 1) / x) x :=
    (differentiable_expIntegralSeries x).hasDerivAt.congr_deriv
      (eq_div_of_mul_eq hx (by linarith [mul_deriv_expIntegralSeries x]))
  have hd := ((hasDerivAt_const x eulerMascheroniConstant).add (hasDerivAt_log hx)).add hd_S
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hx]; ring

/-- Reflection identity relating $\mathrm{Ei}$ and $E_1$ for $x > 0$:
$\mathrm{Ei}(-x) = -E_1(x)$. -/
theorem cauchyExpIntegral_neg_eq_neg_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    cauchyExpIntegral (-x) = -expIntegralE1 x := by
  rw [cauchyExpIntegral_of_ne_zero (neg_ne_zero.mpr hx.ne'), abs_neg, abs_of_pos hx,
    expIntegralE1_eq_series hx]
  ring

/-- Negative-argument identification of `Real.cauchyExpIntegral` with $-E_1(-x)$ for $x < 0$. -/
theorem cauchyExpIntegral_eq_neg_expIntegralE1_neg {x : ℝ} (hx : x < 0) :
    cauchyExpIntegral x = -expIntegralE1 (-x) := by
  simpa using cauchyExpIntegral_neg_eq_neg_expIntegralE1 (neg_pos.mpr hx)

/-- Cauchy principal-value integral representation of $\mathrm{Ei}(x)$ for $x > 0$:
$\lim_{\varepsilon \to 0^+} \left(\int_\varepsilon^\infty \frac{-e^{-t}}{t}\,dt +
\int_\varepsilon^x \frac{e^t}{t}\,dt\right) = \mathrm{Ei}(x)$. -/
theorem tendsto_cauchyPV_expIntegral {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun ε : ℝ ↦ (∫ t in Ioi ε, -exp (-t) / t) + ∫ t in ε..x, exp t / t)
      (𝓝[>] 0) (𝓝 (cauchyExpIntegral x)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ expIntegralSeries (-ε)) (𝓝[>] 0) (𝓝 (expIntegralSeries (-0))) :=
    (((differentiable_expIntegralSeries.continuous.comp continuous_neg).continuousAt.tendsto).congr
      fun _ ↦ rfl).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto expIntegralSeries (𝓝[>] 0) (𝓝 (expIntegralSeries 0)) :=
    (differentiable_expIntegralSeries.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun ε : ℝ ↦ cauchyExpIntegral x + expIntegralSeries (-ε) - expIntegralSeries ε)
      (𝓝[>] 0) (𝓝 (cauchyExpIntegral x)) := by
    simpa [expIntegralSeries_zero] using
      ((tendsto_const_nhds (x := cauchyExpIntegral x)).add h1).sub h2
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
  have hint1 : ∫ t in Ioi ε, -exp (-t) / t = -expIntegralE1 ε := by
    rw [expIntegralE1_apply, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hint2 : ∫ t in ε..x, exp t / t = cauchyExpIntegral x - cauchyExpIntegral ε := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · rw [uIcc_of_le hε.2.le] at ht
      exact hasDerivAt_cauchyExpIntegral (hε.1.trans_le ht.1).ne'
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hε.2.le]
      exact continuousOn_exp.div continuousOn_id fun t ht ↦ (hε.1.trans_le ht.1).ne'
  rw [hint1, hint2, expIntegralE1_eq_series hε.1, cauchyExpIntegral_of_ne_zero hε.1.ne',
    abs_of_pos hε.1]
  ring

/-- Cauchy principal-value integral representation of $\mathrm{Ei}(x)$ for $x > 0$ on
$(-\infty, -\varepsilon) \cup (\varepsilon, x)$:
$\lim_{\varepsilon \to 0^+} \left(\int_{-\infty}^{-\varepsilon} \frac{e^t}{t}\,dt +
\int_\varepsilon^x \frac{e^t}{t}\,dt\right) = \mathrm{Ei}(x)$. -/
theorem tendsto_cauchyPV_expIntegral_Iio {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun ε : ℝ ↦ (∫ t in Iio (-ε), exp t / t) + ∫ t in ε..x, exp t / t)
      (𝓝[>] 0) (𝓝 (cauchyExpIntegral x)) := by
  refine (tendsto_cauchyPV_expIntegral hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
  congr 1
  have hpre : (Neg.neg ⁻¹' Iio (-ε) : Set ℝ) = Ioi ε := by ext t; simp
  have hmap := MeasureTheory.setIntegral_map (μ := (volume : Measure ℝ)) (g := Neg.neg)
    (f := fun t : ℝ ↦ exp t / t) (s := Iio (-ε)) measurableSet_Iio
    (Measurable.aestronglyMeasurable (by fun_prop)) measurable_neg.aemeasurable
  rw [Measure.map_neg_eq_self, hpre] at hmap
  rw [hmap]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

end CauchyExpIntegral

section PvLogIntegral

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-- The Cauchy principal-value logarithmic integral $\mathrm{li}(x) = \mathrm{Ei}(\log x)$ for
$x > 0$, $x \ne 1$. -/
noncomputable def pvLogIntegral (x : ℝ) : ℝ :=
  cauchyExpIntegral (log x)

/-- Definitional unfolding lemma for `Real.pvLogIntegral`. -/
lemma pvLogIntegral_def : pvLogIntegral = fun x : ℝ ↦ cauchyExpIntegral (log x) := rfl

/-- Evaluation of `Real.pvLogIntegral` via `Real.cauchyExpIntegral`. -/
@[simp, grind =]
lemma pvLogIntegral_eq_cauchyExpIntegral_log (x : ℝ) :
    pvLogIntegral x = cauchyExpIntegral (log x) := rfl

/-- Power-series expansion of $\mathrm{li}(x)$ for $x > 1$:
$\mathrm{li}(x) = \gamma + \log(\log x) + S(\log x)$. -/
theorem pvLogIntegral_eq_series {x : ℝ} (hx : 1 < x) :
    pvLogIntegral x = eulerMascheroniConstant + log (log x) + expIntegralSeries (log x) := by
  have hlog : 0 < log x := log_pos hx
  rw [pvLogIntegral_eq_cauchyExpIntegral_log, cauchyExpIntegral_of_ne_zero hlog.ne',
    abs_of_pos hlog]

/-- Identification of $\mathrm{li}(x)$ with $-E_1(-\log x)$ on $(0, 1)$. -/
theorem pvLogIntegral_eq_neg_expIntegralE1 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    pvLogIntegral x = -expIntegralE1 (-log x) := by
  rw [pvLogIntegral_eq_cauchyExpIntegral_log]
  exact cauchyExpIntegral_eq_neg_expIntegralE1_neg (log_neg hx0 hx1)

/-- Derivative of `Real.pvLogIntegral` for $x > 0$, $x \ne 1$:
$\mathrm{li}'(x) = (\log x)^{-1}$. -/
theorem hasDerivAt_pvLogIntegral {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt pvLogIntegral (log x)⁻¹ x := by
  have hlog_ne : log x ≠ 0 := log_ne_zero_of_pos_of_ne_one hx0 hx1
  refine ((hasDerivAt_cauchyExpIntegral hlog_ne).comp x (hasDerivAt_log hx0.ne')).congr_deriv ?_
  rw [exp_log hx0]; field_simp [hx0.ne', hlog_ne]

/-- Strict monotonicity of `Real.pvLogIntegral` on $(1, \infty)$. -/
theorem strictMonoOn_pvLogIntegral_Ioi_one : StrictMonoOn pvLogIntegral (Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) (fun x hx ↦
    (hasDerivAt_pvLogIntegral (zero_lt_one.trans hx) (ne_of_gt hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_pvLogIntegral (zero_lt_one.trans hx) (ne_of_gt hx)).deriv]
  exact inv_pos.mpr (log_pos hx)

/-- Strict antitonicity of `Real.pvLogIntegral` on $(0, 1)$. -/
theorem strictAntiOn_pvLogIntegral_Ioo : StrictAntiOn pvLogIntegral (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) (fun x hx ↦
    (hasDerivAt_pvLogIntegral hx.1 (ne_of_lt hx.2)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_pvLogIntegral hx.1 (ne_of_lt hx.2)).deriv]
  exact inv_neg_iff.mpr (log_neg hx.1 hx.2)

/-- For every $0 \le x < 1$, the integrand $u \mapsto (\log u)^{-1}$ is interval integrable on
$[0, x]$. -/
theorem intervalIntegrable_inv_log_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    IntervalIntegrable (fun u : ℝ ↦ (log u)⁻¹) volume 0 x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact IntervalIntegrable.refl
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx_pos.le]
    have hlogx : log x < 0 := log_neg hx_pos hx1
    refine (integrableOn_const (C := -(log x)⁻¹) (hs := measure_Ioo_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hlogu : log u < 0 := log_neg hu.1 (hu.2.trans hx1)
    have hle : log u ≤ log x := log_le_log hu.1 hu.2.le
    rw [Real.norm_eq_abs, abs_of_neg (inv_neg_iff.mpr hlogu)]
    have hinv := inv_anti₀ (neg_pos.mpr hlogx) (show -log x ≤ -log u by linarith)
    rw [inv_neg, inv_neg] at hinv
    exact hinv

/-- Right-hand boundary limit $\lim_{x \to 0^+} \mathrm{li}(x) = 0$. -/
theorem tendsto_pvLogIntegral_nhdsGT_zero :
    Tendsto pvLogIntegral (𝓝[>] 0) (𝓝 0) := by
  have hmaj : Tendsto (fun x : ℝ ↦ x / (-log x)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ ↦ (-log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
    simpa [div_eq_mul_inv] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hinv
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hpos : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
  rw [pvLogIntegral_eq_neg_expIntegralE1 hx.1 hx.2, norm_neg,
    Real.norm_of_nonneg (expIntegralE1_pos hpos).le]
  calc expIntegralE1 (-log x)
    _ ≤ exp (-(-log x)) / (-log x) := expIntegralE1_le_exp_neg_div hpos
    _ = x / (-log x) := by rw [neg_neg, exp_log hx.1]

/-- Integral representation of $\mathrm{li}(x)$ on $(0, 1)$:
$\mathrm{li}(x) = \int_0^x \frac{du}{\log u}$. -/
theorem pvLogIntegral_eq_integral_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    pvLogIntegral x = ∫ u in (0 : ℝ)..x, (log u)⁻¹ := by
  have hint := intervalIntegrable_inv_log_zero hx0.le hx1
  have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero hx0 hint
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ u in δ..x, (log u)⁻¹) (𝓝[>] 0) (𝓝 (pvLogIntegral x)) := by
    have hsub := (tendsto_const_nhds (x := pvLogIntegral x)).sub tendsto_pvLogIntegral_nhdsGT_zero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx0] with δ hδ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := pvLogIntegral) (fun u hu ↦ ?_)
      (hint.mono_set (by
        rw [uIcc_of_le hδ.2.le, uIcc_of_le hx0.le]; exact Icc_subset_Icc_left hδ.1.le))
    · exact hftc.symm
    · rw [uIcc_of_le hδ.2.le] at hu
      exact hasDerivAt_pvLogIntegral (hδ.1.trans_le hu.1) (ne_of_lt (hu.2.trans_lt hx1))
  exact (tendsto_nhds_unique hlim1 hlim2).symm

/-- Cauchy principal-value integral representation of $\mathrm{li}(x)$ for every $x > 1$:
$\lim_{\varepsilon \to 0^+} \left(\int_0^{1 - \varepsilon} \frac{du}{\log u} +
\int_{1 + \varepsilon}^x \frac{du}{\log u}\right) = \mathrm{li}(x)$. -/
theorem tendsto_cauchyPV_logIntegral {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun ε : ℝ ↦ (∫ u in (0 : ℝ)..(1 - ε), (log u)⁻¹) + ∫ u in (1 + ε)..x, (log u)⁻¹)
      (𝓝[>] 0) (𝓝 (pvLogIntegral x)) := by
  have hmin : 0 < min (1 : ℝ) (x - 1) := lt_min zero_lt_one (sub_pos.mpr hx)
  have hlog_neg_slope : Tendsto (fun ε : ℝ ↦ -log (1 - ε) / ε) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun ε : ℝ ↦ -log (1 - ε)) 1 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ 1 - ε) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h2 := (h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)).neg
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    have hsl : Tendsto (fun t : ℝ ↦ -(t⁻¹ * log (1 - t))) (𝓝[>] 0) (𝓝 1) := by
      simpa [slope_def_field] using hd.tendsto_slope_zero_right
    exact hsl.congr fun t ↦ by ring
  have hlog_pos_slope : Tendsto (fun ε : ℝ ↦ log (1 + ε) / ε) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun ε : ℝ ↦ log (1 + ε)) 1 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * log (1 + t)) (𝓝[>] 0) (𝓝 1) := by
      simpa [slope_def_field] using hd.tendsto_slope_zero_right
    exact hsl.congr fun t ↦ by ring
  have hratio : Tendsto (fun ε : ℝ ↦ (-log (1 - ε)) / log (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
    have hq := hlog_neg_slope.div hlog_pos_slope one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Pi.div_apply]
    field_simp [hε.ne']
  have hlog_ratio : Tendsto (fun ε : ℝ ↦ log ((-log (1 - ε)) / log (1 + ε))) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [log_one] at h
    exact h
  have hS1 : Tendsto (fun ε : ℝ ↦ expIntegralSeries (log (1 - ε))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 1 - ε) 0 := by fun_prop
    have h1 : Tendsto (fun ε : ℝ ↦ log (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ ↦ log (1 - ε)) (𝓝[>] 0) (𝓝 (log (1 - 0))) :=
        ((continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).tendsto.comp
          hc.tendsto).mono_left nhdsWithin_le_nhds
      rw [show (1 : ℝ) - 0 = 1 by norm_num, log_one] at h
      exact h
    have h2 := differentiable_expIntegralSeries.continuous.continuousAt.tendsto.comp h1
    rw [expIntegralSeries_zero] at h2
    exact h2
  have hS2 : Tendsto (fun ε : ℝ ↦ expIntegralSeries (log (1 + ε))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 1 + ε) 0 := by fun_prop
    have h1 : Tendsto (fun ε : ℝ ↦ log (1 + ε)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ ↦ log (1 + ε)) (𝓝[>] 0) (𝓝 (log (1 + 0))) :=
        ((continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp
          hc.tendsto).mono_left nhdsWithin_le_nhds
      rw [show (1 : ℝ) + 0 = 1 by norm_num, log_one] at h
      exact h
    have h2 := differentiable_expIntegralSeries.continuous.continuousAt.tendsto.comp h1
    rw [expIntegralSeries_zero] at h2
    exact h2
  have hlim : Tendsto
      (fun ε : ℝ ↦ pvLogIntegral x + log ((-log (1 - ε)) / log (1 + ε)) +
        (expIntegralSeries (log (1 - ε)) - expIntegralSeries (log (1 + ε))))
      (𝓝[>] 0) (𝓝 (pvLogIntegral x)) := by
    simpa using ((tendsto_const_nhds (x := pvLogIntegral x)).add hlog_ratio).add (hS1.sub hS2)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hmin] with ε hε
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεx : 1 + ε < x := by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1m_lt : 1 - ε < 1 := by linarith [hε.1]
  have h1p_gt : 1 < 1 + ε := by linarith [hε.1]
  have hleft : ∫ u in (0 : ℝ)..(1 - ε), (log u)⁻¹ = pvLogIntegral (1 - ε) :=
    (pvLogIntegral_eq_integral_of_mem_Ioo h1m_pos h1m_lt).symm
  have hright : ∫ u in (1 + ε)..x, (log u)⁻¹ = pvLogIntegral x - pvLogIntegral (1 + ε) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) ?_
    · rw [uIcc_of_le hεx.le] at hu
      exact hasDerivAt_pvLogIntegral (zero_lt_one.trans (h1p_gt.trans_le hu.1))
        (ne_of_gt (h1p_gt.trans_le hu.1))
    · simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 h1p_gt hx
  have hln_neg : log (1 - ε) < 0 := log_neg h1m_pos h1m_lt
  have hln_pos : 0 < log (1 + ε) := log_pos h1p_gt
  rw [hleft, hright, pvLogIntegral_eq_cauchyExpIntegral_log (1 - ε),
    pvLogIntegral_eq_cauchyExpIntegral_log (1 + ε),
    cauchyExpIntegral_of_ne_zero hln_neg.ne, cauchyExpIntegral_of_ne_zero hln_pos.ne',
    abs_of_neg hln_neg, abs_of_pos hln_pos, log_div (neg_pos.mpr hln_neg).ne' hln_pos.ne']
  ring

/-- Bridge between the Cauchy principal-value logarithmic integral `Real.pvLogIntegral` and the
offset logarithmic integral `TauCeti.Real.logIntegral` for all $x > 1$:
$\mathrm{li}(x) - \mathrm{Li}(x) = \mathrm{li}(2)$. -/
theorem pvLogIntegral_sub_logIntegral_eq {x : ℝ} (hx : 1 < x) :
    pvLogIntegral x - TauCeti.Real.logIntegral x = pvLogIntegral 2 := by
  rw [TauCeti.Real.logIntegral_def]
  have hftc : ∫ u in (2 : ℝ)..x, (log u)⁻¹ = pvLogIntegral x - pvLogIntegral 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_)
      (by simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two hx)
    rw [mem_uIcc] at hu
    have hu1 : 1 < u := by rcases hu with h | h; exacts [one_lt_two.trans_le h.1, hx.trans_le h.1]
    exact hasDerivAt_pvLogIntegral (zero_lt_one.trans hu1) (ne_of_gt hu1)
  linarith

/-- Prime-number-theorem scale asymptotic for the Cauchy principal-value logarithmic integral:
$\mathrm{li}(x) \sim x / \log x$ as $x \to +\infty$. -/
theorem pvLogIntegral_isEquivalent_div_log :
    pvLogIntegral ~[atTop] fun x : ℝ ↦ x / log x := by
  have heq : pvLogIntegral =ᶠ[atTop] fun x : ℝ ↦ TauCeti.Real.logIntegral x + pvLogIntegral 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    linarith [pvLogIntegral_sub_logIntegral_eq hx]
  exact (TauCeti.Real.logIntegral_isEquivalent_div_log.add_isLittleO
    (TauCeti.Real.isLittleO_const_div_log (pvLogIntegral 2))).congr_left heq.symm

end PvLogIntegral

section RamanujanSeries

open Finset Filter
open scoped Topology

/-- Odd harmonic partial sum $\sum_{k=0}^{\lfloor n/2 \rfloor} \frac{1}{2k + 1}$ appearing in
Ramanujan's accelerated series for the exponential and logarithmic integrals. -/
noncomputable def ramanujanOddHarmonic (n : ℕ) : ℝ :=
  ∑ k ∈ range (n / 2 + 1), (1 : ℝ) / (2 * (k : ℝ) + 1)

/-- Definitional unfolding lemma for `Real.ramanujanOddHarmonic`. -/
lemma ramanujanOddHarmonic_def :
    ramanujanOddHarmonic = fun n : ℕ ↦ ∑ k ∈ range (n / 2 + 1), (1 : ℝ) / (2 * (k : ℝ) + 1) := rfl

/-- Pointwise evaluation of `Real.ramanujanOddHarmonic`. -/
@[simp, grind =]
lemma ramanujanOddHarmonic_apply (n : ℕ) :
    ramanujanOddHarmonic n = ∑ k ∈ range (n / 2 + 1), (1 : ℝ) / (2 * (k : ℝ) + 1) := rfl

/-- Initial value `Real.ramanujanOddHarmonic 0 = 1`. -/
lemma ramanujanOddHarmonic_zero : ramanujanOddHarmonic 0 = 1 := by simp

/-- Ramanujan's accelerated power series for the entire exponential-integral series $S(x)$:
$e^{x/2} \sum_{n=0}^\infty \frac{(-1)^n x^{n+1}}{(n + 1)!\, 2^n}
\sum_{k=0}^{\lfloor n/2 \rfloor} \frac{1}{2k + 1}$. -/
noncomputable def ramanujanExpIntegralSeries (x : ℝ) : ℝ :=
  exp (x / 2) * ∑' n : ℕ,
    (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n

/-- Definitional unfolding lemma for `Real.ramanujanExpIntegralSeries`. -/
lemma ramanujanExpIntegralSeries_def :
    ramanujanExpIntegralSeries = fun x : ℝ ↦ exp (x / 2) * ∑' n : ℕ,
      (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) *
        ramanujanOddHarmonic n :=
  rfl

/-- Pointwise evaluation of `Real.ramanujanExpIntegralSeries`. -/
@[simp, grind =]
lemma ramanujanExpIntegralSeries_apply (x : ℝ) :
    ramanujanExpIntegralSeries x = exp (x / 2) * ∑' n : ℕ,
      (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) *
        ramanujanOddHarmonic n :=
  rfl

private lemma ramanujanOddHarmonic_nonneg (n : ℕ) : 0 ≤ ramanujanOddHarmonic n := by
  rw [ramanujanOddHarmonic_apply]; exact sum_nonneg fun k _ ↦ by positivity

private lemma ramanujanOddHarmonic_le (n : ℕ) : ramanujanOddHarmonic n ≤ (n : ℝ) + 1 := by
  rw [ramanujanOddHarmonic_apply]
  calc ∑ k ∈ range (n / 2 + 1), (1 : ℝ) / (2 * (k : ℝ) + 1)
    _ ≤ ∑ _ ∈ range (n / 2 + 1), (1 : ℝ) := sum_le_sum fun k _ ↦
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    _ = ((n / 2 + 1 : ℕ) : ℝ) := by simp
    _ ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.div_le_self n 2)

private lemma ramanujanOddHarmonic_succ_sub (n : ℕ) :
    ramanujanOddHarmonic (n + 1) - ramanujanOddHarmonic n =
      if Even (n + 1) then (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) else 0 := by
  rw [ramanujanOddHarmonic_apply, ramanujanOddHarmonic_apply]
  rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hev : Even (n + 1) := ⟨k, hk⟩
    have hdiv1 : (n + 1) / 2 = k := by omega
    have hdiv0 : n / 2 = k - 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h), hdiv1, hdiv0, show k - 1 + 1 = k by omega,
      sum_range_succ, add_sub_cancel_left]
    congr 1
    have h2k : ((n + 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : n + 1 = 2 * k)
    linarith
  · have hnev : ¬Even (n + 1) := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
    have hdiv1 : (n + 1) / 2 = k := by omega
    have hdiv0 : n / 2 = k := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnev), hdiv1, hdiv0, sub_self]

private lemma summable_ramanujanDerivTerm (x : ℝ) :
    Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * x ^ n / ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n) := by
  refine Summable.of_norm ((summable_pow_div_factorial |x|).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ m ih =>
      push_cast [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (ramanujanOddHarmonic_nonneg n)]
  calc |x| ^ n / ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n
    _ ≤ |x| ^ n / ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (ramanujanOddHarmonic_le n) (by positivity)
    _ ≤ |x| ^ n / ((n.factorial : ℝ) * (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |x| ^ n / (n.factorial : ℝ) := by
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2ne]

/-- Summability of the terms in Ramanujan's accelerated series `Real.ramanujanExpIntegralSeries`
for every $x \in \mathbb{R}$. -/
theorem summable_ramanujanExpIntegralSeries_term (x : ℝ) :
    Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) *
        ramanujanOddHarmonic n) := by
  refine Summable.of_norm (((summable_ramanujanDerivTerm |x|).norm.mul_left |x|).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_abs, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (ramanujanOddHarmonic_nonneg n)]
  rw [pow_succ', mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (ramanujanOddHarmonic_nonneg n))
    (abs_nonneg x)
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) n) (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n)))
      (by positivity))

private lemma hasDerivAt_ramanujanInner (x : ℝ) :
    HasDerivAt
      (fun w : ℝ ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * w ^ (n + 1) /
        (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n)
      (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n /
        ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hbound : Summable (fun n : ℕ ↦
      R ^ n / ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n) := by
    refine (summable_ramanujanDerivTerm R).norm.congr fun n ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hR, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (ramanujanOddHarmonic_nonneg n)]
  refine hasDerivAt_tsum_of_isPreconnected hbound Metric.isOpen_ball
    (convex_ball 0 R).isPreconnected
    (g := fun (n : ℕ) (w : ℝ) ↦ (-1 : ℝ) ^ n * w ^ (n + 1) /
      (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n)
    (g' := fun (n : ℕ) (w : ℝ) ↦ (-1 : ℝ) ^ n * w ^ n /
      ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n)
    (y₀ := 0) ?_ ?_ (Metric.mem_ball_self hR) (summable_ramanujanExpIntegralSeries_term 0)
    (by simp [Metric.mem_ball, R])
  · intro n w _
    have hd := (((hasDerivAt_pow (n + 1) w).const_mul ((-1 : ℝ) ^ n)).div_const
      (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n)).mul_const (ramanujanOddHarmonic n)
    refine hd.congr_deriv ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn1, hfac, h2]
  · intro n w hw
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (ramanujanOddHarmonic_nonneg n)]
    refine mul_le_mul_of_nonneg_right ?_ (ramanujanOddHarmonic_nonneg n)
    have hlt : |w| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hw
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg w) hlt.le n) (by positivity)

private lemma mul_ramanujan_ode (x : ℝ) :
    x * ((∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n / ((n.factorial : ℝ) * (2 : ℝ) ^ n) *
        ramanujanOddHarmonic n) +
      (1 / 2 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (n + 1) /
        (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n)) =
      exp (x / 2) - exp (-x / 2) := by
  have hs1 := summable_ramanujanDerivTerm x
  have hs2 := (summable_ramanujanExpIntegralSeries_term x).mul_left (1 / 2 : ℝ)
  have hcomb : (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n / ((n.factorial : ℝ) * (2 : ℝ) ^ n) *
        ramanujanOddHarmonic n) +
      (1 / 2 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (n + 1) /
        (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n) =
      1 + ∑' n : ℕ, if Even (n + 1) then
        x ^ (n + 1) / (((n + 2).factorial : ℝ) * (2 : ℝ) ^ (n + 1)) else 0 := by
    rw [hs1.tsum_eq_zero_add, ← tsum_mul_left, add_assoc]
    congr 1
    · simp
    · rw [← ((summable_nat_add_iff 1).mpr hs1).tsum_add hs2]
      refine tsum_congr fun n ↦ ?_
      have halg : (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
            (((n + 1).factorial : ℝ) * (2 : ℝ) ^ (n + 1)) * ramanujanOddHarmonic (n + 1) +
          1 / 2 * ((-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) *
            ramanujanOddHarmonic n) =
          (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
            (((n + 1).factorial : ℝ) * (2 : ℝ) ^ (n + 1)) *
            (ramanujanOddHarmonic (n + 1) - ramanujanOddHarmonic n) := by
        rw [pow_succ (-1 : ℝ), pow_succ (2 : ℝ)]; ring
      rw [halg, ramanujanOddHarmonic_succ_sub]
      split_ifs with hev
      · rw [hev.neg_one_pow, one_mul, Nat.factorial_succ (n + 1), Nat.cast_mul]
        have hn2 : ((n + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hfac : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        push_cast; field_simp [hn2, hfac, h2]
      · simp
  rw [hcomb]
  have hexp_pos : HasSum (fun m : ℕ ↦ (x / 2) ^ m / (m.factorial : ℝ)) (exp (x / 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (x / 2)
  have hexp_neg : HasSum (fun m : ℕ ↦ (-x / 2) ^ m / (m.factorial : ℝ)) (exp (-x / 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x / 2)
  have hdiff_shift := (hasSum_nat_add_iff' 1).mpr (hexp_pos.sub hexp_neg)
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self,
    sub_zero] at hdiff_shift
  have hdiff_shift2 := (hasSum_nat_add_iff' 1).mpr hdiff_shift
  simp only [sum_range_one, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one] at hdiff_shift2
  rw [show x / 2 - -x / 2 = x by ring] at hdiff_shift2
  have htail : HasSum
      (fun n : ℕ ↦ x * (if Even (n + 1) then
        x ^ (n + 1) / (((n + 2).factorial : ℝ) * (2 : ℝ) ^ (n + 1)) else 0))
      (exp (x / 2) - exp (-x / 2) - x) := by
    refine hdiff_shift2.congr_fun fun n ↦ ?_
    rw [show (-x / 2 : ℝ) = -(x / 2) by ring, neg_pow, div_pow]
    rcases Nat.even_or_odd (n + 1) with hev | hodd
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
      have hodd2 : Odd (n + 2) := hev.add_one
      rw [hodd2.neg_one_pow, pow_succ' x (n + 1), pow_succ (2 : ℝ) (n + 1)]
      have hfac : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp [hfac, h2]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)), mul_zero]
      have hev2 : Even (n + 2) := hodd.add_one
      rw [hev2.neg_one_pow, one_mul, sub_self]
  rw [mul_add, mul_one, ← tsum_mul_left, htail.tsum_eq]
  ring

/-- **Ramanujan's accelerated series identity** for `Real.expIntegralSeries`, valid for all
$x \in \mathbb{R}$:
$\sum_{n=0}^\infty \frac{x^{n+1}}{(n + 1)(n + 1)!} =
e^{x/2} \sum_{n=0}^\infty \frac{(-1)^n x^{n+1}}{(n + 1)!\, 2^n}
\sum_{k=0}^{\lfloor n/2 \rfloor} \frac{1}{2k + 1}$. -/
theorem expIntegralSeries_eq_ramanujanExpIntegralSeries (x : ℝ) :
    expIntegralSeries x = ramanujanExpIntegralSeries x := by
  let F : ℝ → ℝ := fun t ↦ ramanujanExpIntegralSeries t - expIntegralSeries t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hd_exp : HasDerivAt (fun u : ℝ ↦ exp (u / 2)) (exp (t / 2) * (1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).exp
    refine ((hd_exp.mul (hasDerivAt_ramanujanInner t)).sub
      (differentiable_expIntegralSeries t).hasDerivAt).congr_deriv ?_
    rcases eq_or_ne t 0 with rfl | ht
    · have hS0 : deriv expIntegralSeries 0 = 1 := by
        rw [(hasDerivAt_expIntegralSeries_tsum 0).deriv, tsum_eq_single 0]
        · simp
        · intro n hn; simp [zero_pow hn]
      have hR0 : (∑' n : ℕ, (-1 : ℝ) ^ n * (0 : ℝ) ^ n /
          ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n) = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [zero_pow hn]
      rw [hS0, hR0]
      simp
    · apply mul_left_cancel₀ ht
      rw [mul_zero, mul_sub, mul_deriv_expIntegralSeries t]
      have h1 : t * (exp (t / 2) * (1 / 2) *
            (∑' n : ℕ, (-1 : ℝ) ^ n * t ^ (n + 1) /
              (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n) +
          exp (t / 2) *
            (∑' n : ℕ, (-1 : ℝ) ^ n * t ^ n /
              ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n)) =
          exp (t / 2) * (t * ((∑' n : ℕ, (-1 : ℝ) ^ n * t ^ n /
              ((n.factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n) +
            (1 / 2 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n * t ^ (n + 1) /
              (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n))) := by
        ring
      rw [h1, mul_ramanujan_ode t, mul_sub, ← exp_add, ← exp_add,
        show t / 2 + t / 2 = t by ring, show t / 2 + -t / 2 = 0 by ring, exp_zero, sub_self]
  have hconst : F x = F 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
      (fun t ↦ (hF_deriv t).deriv) x 0
  have hF0 : F 0 = 0 := by simp [F, ramanujanExpIntegralSeries_apply]
  linarith

/-- **Ramanujan's accelerated series for $\mathrm{li}(x)$** ($x > 1$):
$\mathrm{li}(x) = \gamma + \log(\log x) + \sqrt{x} \sum_{n=0}^\infty
\frac{(-1)^n (\log x)^{n+1}}{(n + 1)!\, 2^n} \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{1}{2k + 1}$. -/
theorem pvLogIntegral_eq_ramanujan_series {x : ℝ} (hx : 1 < x) :
    pvLogIntegral x = eulerMascheroniConstant + log (log x) +
      √x * ∑' n : ℕ, (-1 : ℝ) ^ n * (log x) ^ (n + 1) /
        (((n + 1).factorial : ℝ) * (2 : ℝ) ^ n) * ramanujanOddHarmonic n := by
  rw [pvLogIntegral_eq_series hx, expIntegralSeries_eq_ramanujanExpIntegralSeries (log x),
    ramanujanExpIntegralSeries_apply]
  have hsqrt : exp (log x / 2) = √x := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (zero_lt_one.trans hx)]; ring_nf
  rw [hsqrt]

end RamanujanSeries

end Real
