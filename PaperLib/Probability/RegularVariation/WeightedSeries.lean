module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.RegularVariation.Univariate

import PaperLib.Analysis.Asymptotics.Karamata
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Prokhorov Concentration and Weighted Heavy-Tailed Series Bounds

Prokhorov's power-tail concentration inequalities for finite sums and countable series of bounded
independent centered random variables, together with tail bounds for weighted $\mathbb{Z}$-series
of heavy-tailed innovations across $\alpha > 2$ and $1 < \alpha \le 2$.

## Main declarations

- `ProbabilityTheory.half_mul_log_lt_bennettRate`,
  `ProbabilityTheory.two_mul_exp_neg_bennettRate_le_rpow`,
  `ProbabilityTheory.rpow_div_eq_rpow_neg`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_gt_le_rpow`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_gt_le_rpow`,
  `ProbabilityTheory.iIndepFun.measureReal_tsum_gt_le_rpow`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_tsum_gt_le_rpow`.
- `ProbabilityTheory.summable_abs_rpow_bound`,
  `ProbabilityTheory.ae_summable_abs_mul_of_identDistrib`,
  `ProbabilityTheory.HasDominatedRegularlyVaryingTail`,
  `ProbabilityTheory.HasRegularlyVaryingTail`, and
  `ProbabilityTheory.IsRegularlyVaryingRV` weighted $\mathbb{Z}$-series concentration theorems
  (`1 < α ≤ 2` and `2 < α`).

## References

* Jiaqi Wang, Gennady Samorodnitsky, *Clustering of large deviations events in heavy-tailed
  moving average processes: The catastrophe principle in the short-memory case*,
  arXiv:2506.10256 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Prokhorov Concentration Inequalities -/

section ProkhorovConcentration

/-- Strict lower bound `(u / 2) * log u < bennettRate u` for all $u > 0$. -/
theorem half_mul_log_lt_bennettRate {u : ℝ} (hu : 0 < u) :
    (u / 2) * Real.log u < bennettRate u := by
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos hu.le hu1)).trans_lt (bennettRate_pos hu)
  · let G : ℝ → ℝ := fun x ↦ bennettRate x - (x / 2) * Real.log x
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (-(1 / 2) : ℝ) ≠ 0)
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.exp_neg] at h1
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      have hexp : Real.exp (1 / 2) < 2 := by nlinarith [mul_inv_cancel₀ hpos.ne', h1, hpos]
      simpa only [Real.log_exp] using Real.log_lt_log hpos hexp
    have hderiv : ∀ x ≥ (1 : ℝ),
        HasDerivAt G (Real.log (1 + x) - ((1 / 2) * Real.log x + 1 / 2)) x := fun x hx ↦ by
      have hx0 : 0 < x := zero_lt_one.trans_le hx; have h1x : 0 < 1 + x := by linarith
      have hben : HasDerivAt bennettRate (Real.log (1 + x)) x := by
        rw [funext bennettRate_def]
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
          simpa using (hasDerivAt_id' x).const_add 1
        have hsub := (h1.mul (h1.log h1x.ne')).sub (hasDerivAt_id' x)
        have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 = Real.log (1 + x) := by
          field_simp [h1x.ne']; ring
        rwa [hval] at hsub
      have hhalf : HasDerivAt (fun y : ℝ ↦ (y / 2) * Real.log y)
          ((1 / 2) * Real.log x + 1 / 2) x := by
        have hm := ((hasDerivAt_id' x).div_const 2).mul (Real.hasDerivAt_log hx0.ne')
        have hval : (1 : ℝ) / 2 * Real.log x + x / 2 * x⁻¹ = (1 / 2) * Real.log x + 1 / 2 := by
          field_simp [hx0.ne']
        rwa [hval] at hm
      exact hben.sub hhalf
    have hmono : MonotoneOn G (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (by rw [interior_Ici]; exact fun x hx ↦
          (hderiv x hx.le).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Ici]; intro x (hx : 1 < x); have hx0 : 0 < x := zero_lt_one.trans hx
      rw [(hderiv x hx.le).deriv]
      have hlog4x := Real.log_le_log (by positivity)
        (by nlinarith [sq_nonneg (x - 1)] : 4 * x ≤ (1 + x) ^ 2)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      rw [Real.log_mul (by norm_num) hx0.ne', h4, Real.log_pow, Nat.cast_ofNat] at hlog4x
      linarith
    have hG1 : 0 < G 1 := by
      dsimp only [G]; rw [Real.log_one, mul_zero, sub_zero]; exact bennettRate_pos zero_lt_one
    have hGu := hG1.trans_le (hmono (le_rfl : (1 : ℝ) ∈ Ici 1) hu1.le hu1.le)
    dsimp only [G] at hGu; linarith

/-- **Two-sided Bennett factor absorption**: if $0 < c$, $0 < t$, $0 < V \le V_0$, and
$\exp(2 + 2 c \log 2 / t) V \le c t$, then
$2 \exp(-(V / c^2) \mathrm{bennettRate}(c t / V)) \le (V_0 / (c t))^{t / (2 c)}$. -/
theorem two_mul_exp_neg_bennettRate_le_rpow {c t V V₀ : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hV : 0 < V) (hVV₀ : V ≤ V₀) (hexp : Real.exp (2 + 2 * c * Real.log 2 / t) * V ≤ c * t) :
    2 * Real.exp (-(V / c ^ 2) * bennettRate (c * t / V)) ≤
      (V₀ / (c * t)) ^ (t / (2 * c)) := by
  set u : ℝ := c * t / V; have hu : 0 < u := div_pos (mul_pos hc ht) hV
  have hlog_u : 2 + 2 * c * Real.log 2 / t ≤ Real.log u := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hV).mpr hexp)
  have hben_low : u * (Real.log u - 1) ≤ bennettRate u := by
    rw [bennettRate_def]; nlinarith [Real.log_le_log hu (by linarith : u ≤ 1 + u),
      Real.log_nonneg (by linarith : 1 ≤ 1 + u)]
  have hprod_low : 2 * ((t / (2 * c)) * Real.log u) - t / c ≤ (V / c ^ 2) * bennettRate u := by
    have hvu : (V / c ^ 2) * u = t / c := by dsimp only [u]; field_simp [hc.ne', hV.ne']
    have h1 := mul_le_mul_of_nonneg_left hben_low (by positivity : 0 ≤ V / c ^ 2)
    have h2 : (V / c ^ 2) * (u * (Real.log u - 1)) =
        2 * ((t / (2 * c)) * Real.log u) - t / c := by rw [← mul_assoc, hvu]; field_simp [hc.ne']
    rwa [h2] at h1
  have hexp_bound : Real.log 2 - (V / c ^ 2) * bennettRate u ≤
      (t / (2 * c)) * Real.log (V / (c * t)) := by
    rw [show V / (c * t) = u⁻¹ by dsimp only [u]; rw [inv_div], Real.log_inv]
    have hmul := mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ t / (2 * c))
    have hident : (t / (2 * c)) * (2 + 2 * c * Real.log 2 / t) = t / c + Real.log 2 := by
      field_simp [hc.ne', ht.ne']
    rw [hident] at hmul; linarith
  calc 2 * Real.exp (-(V / c ^ 2) * bennettRate u)
      = Real.exp (Real.log 2 - (V / c ^ 2) * bennettRate u) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos, neg_mul]
    _ ≤ Real.exp ((t / (2 * c)) * Real.log (V / (c * t))) := Real.exp_le_exp.mpr hexp_bound
    _ = (V / (c * t)) ^ (t / (2 * c)) := by
          rw [Real.rpow_def_of_pos (div_pos hV (mul_pos hc ht)), mul_comm]
    _ ≤ (V₀ / (c * t)) ^ (t / (2 * c)) := Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hVV₀ (mul_pos hc ht).le) (by positivity)

/-- Reciprocal exponent form of Prokhorov's right-hand side for $V > 0$. -/
theorem rpow_div_eq_rpow_neg {c t V : ℝ} (hc : 0 < c) (ht : 0 < t) (hV : 0 < V) :
    (V / (c * t)) ^ (t / (2 * c)) = (c * t / V) ^ (-(t / (2 * c))) := by
  have hpos : 0 < c * t / V := div_pos (mul_pos hc ht) hV
  rw [show V / (c * t) = (c * t / V)⁻¹ by rw [inv_div], Real.inv_rpow hpos.le,
    Real.rpow_neg hpos.le]

private lemma measureReal_tsum_mem_le_of_isOpen {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ι → Ω → ℝ} {U : Set ℝ} {B : ℝ}
    (hY : ∀ i, AEMeasurable (Y i) P) (hU : IsOpen U)
    (hsum : ∀ᵐ ω ∂P, Summable (fun i ↦ Y i ω))
    (hfin : ∀ s : Finset ι, P.real {ω | (∑ i ∈ s, Y i ω) ∈ U} ≤ B) :
    P.real {ω | (∑' i, Y i ω) ∈ U} ≤ B := by
  have hB : 0 ≤ B := measureReal_nonneg.trans (hfin ∅)
  obtain ⟨s, -, hs⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  let A : ℕ → Set Ω := fun n ↦ {ω | (∑ i ∈ s n, Y i ω) ∈ U}
  let A_lim : Set Ω := {ω | (∑' i, Y i ω) ∈ U}
  have hSn_meas : ∀ n, AEMeasurable (fun ω ↦ ∑ i ∈ s n, Y i ω) P := fun n ↦
    Finset.aemeasurable_fun_sum (s n) fun i _ ↦ hY i
  have hAn_null : ∀ n, NullMeasurableSet (A n) P := fun n ↦
    (hSn_meas n).nullMeasurable hU.measurableSet
  have hS_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ i ∈ s n, Y i ω) atTop (𝓝 (∑' i, Y i ω)) :=
    hsum.mono fun _ hω ↦ hω.hasSum.comp hs
  have hAlim_null : NullMeasurableSet A_lim P :=
    (aemeasurable_of_tendsto_metrizable_ae atTop hSn_meas hS_lim).nullMeasurable hU.measurableSet
  have hae_le : A_lim.indicator (1 : Ω → ℝ≥0∞) ≤ᵐ[P]
      fun ω ↦ Filter.liminf (fun n ↦ (A n).indicator (1 : Ω → ℝ≥0∞) ω) atTop := by
    filter_upwards [hS_lim] with ω hω
    by_cases hmem : ω ∈ A_lim
    · have hev : (fun n ↦ (A n).indicator (1 : Ω → ℝ≥0∞) ω) =ᶠ[atTop] fun _ ↦ 1 :=
        (hω.eventually (hU.mem_nhds hmem)).mono fun _ hn ↦ Set.indicator_of_mem hn 1
      rw [Set.indicator_of_mem hmem 1, Pi.one_apply, Filter.liminf_congr hev, Filter.liminf_const]
    · simp [Set.indicator_of_notMem hmem]
  have hP_le : P A_lim ≤ ENNReal.ofReal B := by
    calc P A_lim = ∫⁻ ω, A_lim.indicator 1 ω ∂P := (lintegral_indicator_one₀ hAlim_null).symm
      _ ≤ ∫⁻ ω, Filter.liminf (fun n ↦ (A n).indicator 1 ω) atTop ∂P := lintegral_mono_ae hae_le
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ ω, (A n).indicator 1 ω ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ aemeasurable_const.indicator₀ (hAn_null n)
      _ = Filter.liminf (fun n ↦ P (A n)) atTop := by
          simp_rw [lintegral_indicator_one₀ (hAn_null _)]
      _ ≤ Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal B) atTop :=
          Filter.liminf_le_liminf <| Eventually.of_forall fun n ↦ by
            rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n))]
            exact ENNReal.ofReal_le_ofReal (hfin (s n))
      _ = ENNReal.ofReal B := Filter.liminf_const _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq (ENNReal.toReal_ofReal hB)

namespace iIndepFun
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ι → Ω → ℝ}

/-- **Prokhorov's finite-sum concentration inequality**. -/
theorem measureReal_sum_gt_le_rpow [IsProbabilityMeasure P] (h_indep : iIndepFun Y P)
    {s : Finset ι} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hY : ∀ i ∈ s, AEMeasurable (Y i) P) (hmean : ∀ i ∈ s, P[Y i] = 0)
    (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, |Y i ω| ≤ c) :
    P.real {ω | t < ∑ i ∈ s, Y i ω} ≤
      ((∑ i ∈ s, variance (Y i) P) / (c * t)) ^ (t / (2 * c)) := by
  have hL2 : ∀ i ∈ s, MemLp (Y i) 2 P := fun i hi ↦ MemLp.of_bound
    (hY i hi).aestronglyMeasurable c ((hbdd i hi).mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
  have hvar_eq : ∑ i ∈ s, variance (Y i) P = ∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂P :=
    Finset.sum_congr rfl fun i hi ↦ variance_of_integral_eq_zero (hY i hi) (hmean i hi)
  let V : ℝ := ∑ i ∈ s, variance (Y i) P
  have hsub : P.real {ω | t < ∑ i ∈ s, Y i ω} ≤ P.real {ω | t ≤ ∑ i ∈ s, Y i ω} :=
    measureReal_mono fun _ (hω : t < _) ↦ hω.le
  rcases (Finset.sum_nonneg fun i _ ↦ variance_nonneg (Y i) P).eq_or_lt with hV0 | hV_pos
  · have hV_eq : V = 0 := hV0.symm
    change P.real {ω | t < ∑ i ∈ s, Y i ω} ≤ (V / (c * t)) ^ (t / (2 * c))
    rw [hV_eq, zero_div, Real.zero_rpow (by positivity)]
    exact hsub.trans_eq <| h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2
      (hvar_eq.symm.trans hV0.symm) ht
  · have hben := h_indep.measureReal_sum_ge_le_exp_bennettRate hL2 hmean
      (fun i hi ↦ (hbdd i hi).mono fun _ hω ↦ (le_abs_self _).trans hω) hc (hvar_eq ▸ hV_pos) ht.le
    rw [← hvar_eq] at hben; let u : ℝ := c * t / V; have hV_ne : V ≠ 0 := hV_pos.ne'
    have hrate := mul_lt_mul_of_pos_left (half_mul_log_lt_bennettRate (div_pos (mul_pos hc ht)
      hV_pos)) (by positivity : 0 < V / c ^ 2)
    have hdiv : (V / c ^ 2) * (u / 2) = t / (2 * c) := by
      dsimp only [u]; field_simp [hc.ne', hV_ne]
    have halg : -(V / c ^ 2) * ((u / 2) * Real.log u) =
        (t / (2 * c)) * Real.log (V / (c * t)) := by
      rw [show V / (c * t) = u⁻¹ by dsimp only [u]; rw [inv_div], Real.log_inv,
        neg_mul, ← mul_assoc, ← neg_mul, hdiv, neg_mul, mul_neg]
    have hneg_le : -(V / c ^ 2) * bennettRate u ≤ -(V / c ^ 2) * ((u / 2) * Real.log u) := by
      rw [neg_mul, neg_mul]; exact neg_le_neg hrate.le
    exact (hsub.trans hben).trans <| (Real.exp_le_exp.mpr hneg_le).trans_eq
      (by rw [halg, Real.rpow_def_of_pos (div_pos hV_pos (mul_pos hc ht)), mul_comm])

/-- **Two-sided finite-sum Bennett--Prokhorov inequality**. -/
theorem measureReal_abs_sum_gt_le_rpow [IsProbabilityMeasure P] (h_indep : iIndepFun Y P)
    {s : Finset ι} {c t V₀ : ℝ} (hc : 0 < c) (ht : 0 < t) (hV₀ : 0 ≤ V₀)
    (hY : ∀ i ∈ s, AEMeasurable (Y i) P) (hmean : ∀ i ∈ s, P[Y i] = 0)
    (hbdd : ∀ i ∈ s, ∀ᵐ ω ∂P, |Y i ω| ≤ c)
    (hV_le : ∑ i ∈ s, variance (Y i) P ≤ V₀)
    (hexp : Real.exp (2 + 2 * c * Real.log 2 / t) * (∑ i ∈ s, variance (Y i) P) ≤ c * t) :
    P.real {ω | t < |∑ i ∈ s, Y i ω|} ≤ (V₀ / (c * t)) ^ (t / (2 * c)) := by
  have hvar_eq : ∑ i ∈ s, variance (Y i) P = ∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂P :=
    Finset.sum_congr rfl fun i hi ↦ variance_of_integral_eq_zero (hY i hi) (hmean i hi)
  have hsub : P.real {ω | t < |∑ i ∈ s, Y i ω|} ≤ P.real {ω | t ≤ |∑ i ∈ s, Y i ω|} :=
    measureReal_mono fun _ (hω : t < _) ↦ hω.le
  rcases (Finset.sum_nonneg fun i _ ↦ variance_nonneg (Y i) P).eq_or_lt with hV0 | hV_pos
  · have hL2 : ∀ i ∈ s, MemLp (Y i) 2 P := fun i hi ↦ MemLp.of_bound
      (hY i hi).aestronglyMeasurable c ((hbdd i hi).mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
    have hsq0 : ∑ i ∈ s, ∫ ω, (Y i ω) ^ 2 ∂P = 0 := hvar_eq.symm.trans hV0.symm
    have h1 := h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hsq0 ht
    have h2 := (h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
      |>.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero (fun i hi ↦ (hL2 i hi).neg)
        (by simpa only [Function.comp_apply, neg_sq] using hsq0) ht
    have h0 : P.real {ω | t ≤ |∑ i ∈ s, Y i ω|} ≤ 0 := TauCeti.measureReal_le_abs_le_add.trans_eq
      (by simp only [Function.comp_apply, Finset.sum_neg_distrib] at h2; rw [h1, h2, add_zero])
    exact (hsub.trans h0).trans (Real.rpow_nonneg (div_nonneg hV₀ (mul_pos hc ht).le) _)
  · have hben := h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hY hmean hbdd hc
      (hvar_eq ▸ hV_pos) ht.le
    rw [← hvar_eq] at hben
    exact (hsub.trans hben).trans (two_mul_exp_neg_bennettRate_le_rpow hc ht hV_pos hV_le hexp)

/-- **Prokhorov's countable-series concentration inequality**. -/
theorem measureReal_tsum_gt_le_rpow [Countable ι] [IsProbabilityMeasure P]
    (h_indep : iIndepFun Y P) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hY : ∀ i, AEMeasurable (Y i) P) (hmean : ∀ i, P[Y i] = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ c)
    (hsum_var : Summable (fun i ↦ variance (Y i) P))
    (hsum_Y : ∀ᵐ ω ∂P, Summable (fun i ↦ Y i ω)) :
    P.real {ω | t < ∑' i, Y i ω} ≤
      ((∑' i, variance (Y i) P) / (c * t)) ^ (t / (2 * c)) := by
  refine measureReal_tsum_mem_le_of_isOpen (U := Ioi t) hY isOpen_Ioi hsum_Y fun s ↦ ?_
  refine (h_indep.measureReal_sum_gt_le_rpow hc ht (fun i _ ↦ hY i) (fun i _ ↦ hmean i)
    (fun i _ ↦ hbdd i)).trans ?_
  exact Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun i _ ↦ variance_nonneg (Y i) P)
    (mul_pos hc ht).le) (div_le_div_of_nonneg_right
      (hsum_var.sum_le_tsum s fun i _ ↦ variance_nonneg (Y i) P) (mul_pos hc ht).le) (by positivity)

/-- **Two-sided countable-series Bennett--Prokhorov inequality**. -/
theorem measureReal_abs_tsum_gt_le_rpow [Countable ι] [IsProbabilityMeasure P]
    (h_indep : iIndepFun Y P) {c t V₀ : ℝ} (hc : 0 < c) (ht : 0 < t) (hV₀ : 0 ≤ V₀)
    (hY : ∀ i, AEMeasurable (Y i) P) (hmean : ∀ i, P[Y i] = 0)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ c)
    (hsum_var : Summable (fun i ↦ variance (Y i) P))
    (hsum_Y : ∀ᵐ ω ∂P, Summable (fun i ↦ Y i ω))
    (hV_le : ∑' i, variance (Y i) P ≤ V₀)
    (hexp : Real.exp (2 + 2 * c * Real.log 2 / t) * (∑' i, variance (Y i) P) ≤ c * t) :
    P.real {ω | t < |∑' i, Y i ω|} ≤ (V₀ / (c * t)) ^ (t / (2 * c)) := by
  refine measureReal_tsum_mem_le_of_isOpen (U := {x : ℝ | t < |x|})
    hY (isOpen_lt continuous_const continuous_abs) hsum_Y fun s ↦ ?_
  have hs_le : ∑ i ∈ s, variance (Y i) P ≤ ∑' i, variance (Y i) P :=
    hsum_var.sum_le_tsum s fun i _ ↦ variance_nonneg (Y i) P
  exact h_indep.measureReal_abs_sum_gt_le_rpow hc ht hV₀ (fun i _ ↦ hY i) (fun i _ ↦ hmean i)
    (fun i _ ↦ hbdd i) (hs_le.trans hV_le)
    ((mul_le_mul_of_nonneg_left hs_le (Real.exp_pos _).le).trans hexp)

end iIndepFun

end ProkhorovConcentration

/-! ### 2. Weighted Heavy-Tailed $\mathbb{Z}$-Series Tail Bounds -/

section WeightedSeriesTail
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If $|f_i| \le B$, $\sum_i |f_i| < \infty$, and $p \ge 1$, then $\sum_i |f_i|^p < \infty$
and $\sum_i |f_i|^p \le B^{p - 1} \sum_i |f_i|$. -/
theorem summable_abs_rpow_bound {ι : Type*} {f : ι → ℝ} {B p : ℝ} (hp : 1 ≤ p)
    (hbdd : ∀ i, |f i| ≤ B) (hsum : Summable fun i ↦ |f i|) :
    Summable (fun i ↦ |f i| ^ p) ∧ (∑' i, |f i| ^ p) ≤ B ^ (p - 1) * ∑' i, |f i| := by
  have hpt : ∀ i, |f i| ^ p ≤ B ^ (p - 1) * |f i| := fun i ↦ by
    by_cases hfi : f i = 0
    · rw [hfi, abs_zero, Real.zero_rpow (by linarith), mul_zero]
    · have hpos : 0 < |f i| := abs_pos.mpr hfi
      calc |f i| ^ p = |f i| ^ (p - 1 + 1) := by ring_nf
        _ = |f i| ^ (p - 1) * |f i| := Real.rpow_add_one hpos.ne' (p - 1)
        _ ≤ B ^ (p - 1) * |f i| :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le (hbdd i) (by linarith)) hpos.le
  have hs := Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (abs_nonneg _) p) hpt
    (hsum.mul_left _)
  exact ⟨hs, (hs.tsum_le_tsum hpt (hsum.mul_left _)).trans_eq tsum_mul_left⟩

/-- Almost-sure absolute summability $\sum_i |w_i Z_i| < \infty$ for identically distributed
$L^1(P)$ variables $(Z_i)$ on a countable index set when $\sum_i |w_i| < \infty$. -/
theorem ae_summable_abs_mul_of_identDistrib {ι : Type*} [Countable ι]
    {Z : ι → Ω → ℝ} {Z₀ : Ω → ℝ} (h_ident : ∀ i, IdentDistrib (Z i) Z₀ P P)
    (hint : Integrable Z₀ P) {w : ι → ℝ} (hw : Summable fun i ↦ |w i|) :
    ∀ᵐ ω ∂P, Summable fun i ↦ |w i * Z i ω| := by
  let g : ι → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal |w i * Z i ω|
  have hg_meas : ∀ i, AEMeasurable (g i) P := fun i ↦ ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.measurable.comp_aemeasurable (((h_ident i).aemeasurable_fst).const_mul (w i)))
  have hint_Z : ∀ i, ∫⁻ ω, g i ω ∂P = ENNReal.ofReal (|w i| * ∫ ω, |Z₀ ω| ∂P) := fun i ↦ by
    have hZ_i : Integrable (fun ω ↦ |Z i ω|) P := ((h_ident i).symm.integrable_snd hint).abs
    have heq_int : ∫ ω, |Z i ω| ∂P = ∫ ω, |Z₀ ω| ∂P := by
      simpa only [Real.norm_eq_abs] using (h_ident i).norm.integral_eq
    calc ∫⁻ ω, ENNReal.ofReal |w i * Z i ω| ∂P
        = ∫⁻ ω, ENNReal.ofReal |w i| * ENNReal.ofReal |Z i ω| ∂P :=
          lintegral_congr fun ω ↦ by rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      _ = ENNReal.ofReal |w i| * ∫⁻ ω, ENNReal.ofReal |Z i ω| ∂P :=
          lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp_aemeasurable
            (continuous_abs.measurable.comp_aemeasurable (h_ident i).aemeasurable_fst))
      _ = ENNReal.ofReal (|w i| * ∫ ω, |Z₀ ω| ∂P) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hZ_i (Eventually.of_forall fun _ ↦
            abs_nonneg _), heq_int, ENNReal.ofReal_mul (abs_nonneg _)]
  have htsum_ne : ∫⁻ ω, (∑' i, g i ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum hg_meas, funext hint_Z]
    exact (hw.mul_right (∫ ω, |Z₀ ω| ∂P)).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas) htsum_ne] with ω hω
  have hs_nn : Summable fun i ↦ (|w i * Z i ω|).toNNReal :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne
  simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.summable_coe.mpr hs_nn

private lemma measureReal_iUnion_le_tsum {ι : Type*} [Countable ι]
    [IsFiniteMeasure P] {s : ι → Set Ω} (hs : Summable fun i ↦ P.real (s i)) :
    P.real (⋃ i, s i) ≤ ∑' i, P.real (s i) := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs]
  refine ENNReal.toReal_mono hs.tsum_ofReal_ne_top ((measure_iUnion_le s).trans_eq ?_)
  simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

private lemma measureReal_abs_tsum_mul_gt_le_trunc_add [IsFiniteMeasure P]
    (Z : ℤ → Ω → ℝ) (β : ℤ → ℕ → ℝ) (n : ℕ) (δ τ : ℝ) :
    P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
      P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
          (fun ω' ↦ β i n * Z i ω') ω|} +
        P.real {ω | (∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
          (fun ω' ↦ β i n * Z i ω') ω) ≠ ∑' i : ℤ, β i n * Z i ω} := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases heq : (∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
      (fun ω' ↦ β i n * Z i ω') ω) = ∑' i : ℤ, β i n * Z i ω
  · left; simpa only [mem_ofPred_eq, heq] using hω
  · exact Or.inr heq

private lemma rv_potter_div_le {f L_f : ℝ → ℝ} {ρ γ u_B u_i w B : ℝ}
    (hL_f_def : ∀ t > 0, L_f t = t ^ (-ρ) * f t) (huB : 0 < u_B) (hui : 0 < u_i)
    (hLf_pos : 0 < L_f u_B) (hw_pos : 0 < w) (hwB : w ≤ B) (hB : 0 < B) (hγ : 0 < γ)
    (hu_eq : u_i = u_B * (B / w))
    (hpot : L_f u_i / L_f u_B ≤ 2 * max ((u_i / u_B) ^ γ) ((u_i / u_B) ^ (-γ))) :
    f u_i ≤ 2 * B ^ (ρ + γ) * f u_B * w ^ (-ρ - γ) := by
  have hratio : u_i / u_B = B / w := by rw [hu_eq, mul_div_cancel_left₀ _ huB.ne']
  rw [hratio, Asymptotics.max_rpow_eq_of_one_le ((one_le_div hw_pos).mpr hwB) hγ] at hpot
  have hLf_le : L_f u_i ≤ 2 * (B / w) ^ γ * L_f u_B := by
    have := (div_le_iff₀ hLf_pos).mp hpot; linarith
  have hfu_eq : f u_i = u_i ^ ρ * L_f u_i := by
    rw [hL_f_def u_i hui, ← mul_assoc, ← Real.rpow_add hui, add_neg_cancel, Real.rpow_zero, one_mul]
  have h1 : u_i ^ ρ * u_B ^ (-ρ) = (B / w) ^ ρ := by
    rw [hu_eq, Real.mul_rpow huB.le (div_pos hB hw_pos).le, mul_comm (u_B ^ ρ), mul_assoc,
      ← Real.rpow_add huB, add_neg_cancel, Real.rpow_zero, mul_one]
  calc f u_i = u_i ^ ρ * L_f u_i := hfu_eq
    _ ≤ u_i ^ ρ * (2 * (B / w) ^ γ * (u_B ^ (-ρ) * f u_B)) := by
        rw [← hL_f_def u_B huB]; exact mul_le_mul_of_nonneg_left hLf_le (Real.rpow_nonneg hui.le _)
    _ = 2 * (u_i ^ ρ * u_B ^ (-ρ)) * (B / w) ^ γ * f u_B := by ring
    _ = 2 * (B / w) ^ ρ * (B / w) ^ γ * f u_B := by rw [h1]
    _ = 2 * B ^ (ρ + γ) * f u_B * w ^ (-ρ - γ) := by
        rw [Real.div_rpow hB.le hw_pos.le, Real.div_rpow hB.le hw_pos.le, Real.rpow_add hB,
          show -ρ - γ = -ρ + -γ by ring, Real.rpow_add hw_pos, Real.rpow_neg hw_pos.le,
          Real.rpow_neg hw_pos.le]; ring

private lemma abs_integral_indicator_abs_gt_le {Z₀ Zᵢ : Ω → ℝ}
    (h_ident : IdentDistrib Zᵢ Z₀ P P) (hmean0 : P[Z₀] = 0) (hint0 : Integrable Z₀ P)
    {b B u : ℝ} (hB : 0 < B) (hb_le : |b| ≤ B) :
    |∫ ω, Set.indicator {ω' | |b * Zᵢ ω'| ≤ u} (fun ω' ↦ b * Zᵢ ω') ω ∂P| ≤
      (∫ ω, {ω' | u / B < |Z₀ ω'|}.indicator (fun ω' ↦ |Z₀ ω'|) ω ∂P) * |b| := by
  have hZi_int : Integrable Zᵢ P := h_ident.symm.integrable_snd hint0
  have hZi_meas : AEMeasurable Zᵢ P := h_ident.aemeasurable_fst
  have hnull_le : NullMeasurableSet {ω' | |b * Zᵢ ω'| ≤ u} P :=
    (continuous_abs.measurable.comp_aemeasurable (hZi_meas.const_mul b)).nullMeasurable
      measurableSet_Iic
  have hnull_gt : NullMeasurableSet {ω' | u < |b * Zᵢ ω'|} P :=
    (continuous_abs.measurable.comp_aemeasurable (hZi_meas.const_mul b)).nullMeasurable
      measurableSet_Ioi
  have hadd : (fun ω ↦ Set.indicator {ω' | |b * Zᵢ ω'| ≤ u} (fun ω' ↦ b * Zᵢ ω') ω +
      Set.indicator {ω' | u < |b * Zᵢ ω'|} (fun ω' ↦ b * Zᵢ ω') ω) = fun ω ↦ b * Zᵢ ω := by
    ext ω; by_cases hle : |b * Zᵢ ω| ≤ u
    · rw [Set.indicator_of_mem hle, Set.indicator_of_notMem (not_lt.mpr hle), add_zero]
    · rw [Set.indicator_of_notMem hle, Set.indicator_of_mem (lt_of_not_ge hle), zero_add]
  have hsum_int : (∫ ω, Set.indicator {ω' | |b * Zᵢ ω'| ≤ u} (fun ω' ↦ b * Zᵢ ω') ω ∂P) +
      ∫ ω, Set.indicator {ω' | u < |b * Zᵢ ω'|} (fun ω' ↦ b * Zᵢ ω') ω ∂P = 0 := by
    rw [← integral_add ((hZi_int.const_mul b).indicator₀ hnull_le)
      ((hZi_int.const_mul b).indicator₀ hnull_gt), funext (fun ω ↦ congrFun hadd ω),
      integral_const_mul, h_ident.integral_eq.trans hmean0, mul_zero]
  have hnorm : |∫ ω, Set.indicator {ω' | |b * Zᵢ ω'| ≤ u} (fun ω' ↦ b * Zᵢ ω') ω ∂P| ≤
      |b| * ∫ ω, {ω' | u < |b * Zᵢ ω'|}.indicator (fun ω' ↦ |Zᵢ ω'|) ω ∂P := by
    rw [show ∫ ω, Set.indicator {ω' | |b * Zᵢ ω'| ≤ u} (fun ω' ↦ b * Zᵢ ω') ω ∂P =
        -∫ ω, Set.indicator {ω' | u < |b * Zᵢ ω'|} (fun ω' ↦ b * Zᵢ ω') ω ∂P by linarith,
      abs_neg]
    have hn : ‖∫ ω, {ω' | u < |b * Zᵢ ω'|}.indicator (fun ω' ↦ b * Zᵢ ω') ω ∂P‖ ≤
        ∫ ω, ‖{ω' | u < |b * Zᵢ ω'|}.indicator (fun ω' ↦ b * Zᵢ ω') ω‖ ∂P :=
      norm_integral_le_integral_norm _
    simp only [Real.norm_eq_abs] at hn
    refine hn.trans_eq ?_
    have heq_f : (fun ω ↦ |{ω' | u < |b * Zᵢ ω'|}.indicator (fun ω' ↦ b * Zᵢ ω') ω|) =
        fun ω ↦ |b| * {ω' | u < |b * Zᵢ ω'|}.indicator (fun ω' ↦ |Zᵢ ω'|) ω := by
      ext ω; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp [abs_mul]
    rw [heq_f, integral_const_mul]
  have h1 : ∀ ω, {ω' | u < |b * Zᵢ ω'|}.indicator (fun ω' ↦ |Zᵢ ω'|) ω ≤
      {ω' | u / B < |Zᵢ ω'|}.indicator (fun ω' ↦ |Zᵢ ω'|) ω := fun ω ↦ by
    by_cases hgt : u < |b * Zᵢ ω|
    · have hgt2 : u / B < |Zᵢ ω| := by
        have := mul_le_mul_of_nonneg_right hb_le (abs_nonneg (Zᵢ ω))
        rw [abs_mul] at hgt; exact (div_lt_iff₀ hB).mpr (by nlinarith)
      rw [Set.indicator_of_mem hgt, Set.indicator_of_mem hgt2]
    · rw [Set.indicator_of_notMem hgt]; exact Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _
  have hnull2 : NullMeasurableSet {ω' | u / B < |Zᵢ ω'|} P :=
    (continuous_abs.measurable.comp_aemeasurable hZi_meas).nullMeasurable measurableSet_Ioi
  have hu_meas : Measurable (fun z : ℝ ↦ Set.indicator {z' : ℝ | u / B < |z'|}
      (fun z' ↦ |z'|) z) := continuous_abs.measurable.indicator
    (measurableSet_lt measurable_const continuous_abs.measurable)
  have hm_eq := (integral_mono ((hZi_int.abs).indicator₀ hnull_gt)
    ((hZi_int.abs).indicator₀ hnull2) h1).trans_eq (h_ident.comp hu_meas).integral_eq
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hm_eq (abs_nonneg _)).trans_eq (mul_comm _ _))

private lemma eventually_truncated_series_le_variance_sum [IsProbabilityMeasure P]
    {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    (hmean0 : P[Z 0] = 0) (hint0 : Integrable (Z 0) P)
    {β : ℤ → ℕ → ℝ} {L B δ τ : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hβ_sum : ∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    (∀ n ≥ 1, Summable fun i : ℤ ↦
        (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P) ∧
      ∀ᶠ n : ℕ in atTop, ∀ {V₀ : ℝ}, 0 ≤ V₀ →
        (∑' i : ℤ, (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P) ≤ V₀ →
        Real.exp (2 + 8 * τ * Real.log 2 / δ) *
            (∑' i : ℤ, (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P) ≤
          (n : ℝ) ^ 2 * τ * δ →
        P.real {ω | (n : ℝ) * δ <
            |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
              (fun ω' ↦ β i n * Z i ω') ω|} ≤
          (V₀ / ((n : ℝ) ^ 2 * τ * δ)) ^ (δ / (8 * τ)) := by
  let g_tr : ℕ → ℤ → ℝ → ℝ := fun n i z ↦
    Set.indicator (Icc (-((n : ℝ) * τ)) ((n : ℝ) * τ)) id (β i n * z)
  have hg_tr_meas : ∀ n i, Measurable (g_tr n i) := fun n i ↦
    (measurable_id.indicator measurableSet_Icc).comp (measurable_const_mul (β i n))
  let X : ℕ → ℤ → Ω → ℝ := fun n i ω ↦ g_tr n i (Z i ω)
  have hX_ind : ∀ n i ω, X n i ω = Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
      (fun ω' ↦ β i n * Z i ω') ω := fun n i ω ↦ by
    dsimp only [X, g_tr]; rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, id_eq]
  have hvar_X : ∀ n ≥ 1, ∀ i, variance (X n i) P =
      (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P := fun n _ i ↦ by
    by_cases hbi : β i n = 0
    · have hz : X n i = 0 := by ext ω; rw [hX_ind]; simp [Set.indicator_apply, hbi]
      rw [hz, variance_zero, hbi, zero_pow two_ne_zero, zero_mul]
    · have htr : X n i = fun ω ↦ β i n * truncAbs (Z i) ((n : ℝ) * τ / |β i n|) ω := by
        ext ω; rw [hX_ind, truncAbs_apply]
        have hiff : |β i n * Z i ω| ≤ (n : ℝ) * τ ↔ |Z i ω| ≤ (n : ℝ) * τ / |β i n| := by
          rw [abs_mul, mul_comm |β i n|, ← le_div_iff₀ (abs_pos.mpr hbi)]
        by_cases hle : |Z i ω| ≤ (n : ℝ) * τ / |β i n|
        · rw [Set.indicator_of_mem (hiff.mpr hle), Set.indicator_of_mem hle]
        · rw [Set.indicator_of_notMem (mt hiff.mp hle), Set.indicator_of_notMem hle, mul_zero]
      rw [htr, variance_const_mul, ((h_ident i).truncAbs ((n : ℝ) * τ / |β i n|)).variance_eq]
  have hX_meas : ∀ n i, AEMeasurable (X n i) P :=
    fun n i ↦ (hg_tr_meas n i).comp_aemeasurable (h_ident i).aemeasurable_fst
  have hsum_var : ∀ n ≥ 1, Summable fun i : ℤ ↦
      (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ P))
      (fun i ↦ ?_) (((hβ_sum n hn).1).mul_left ((n : ℝ) * τ * ∫ ω, |Z 0 ω| ∂P))
    rw [← hvar_X n hn i]
    have hX_sq : ∀ ω, (X n i ω) ^ 2 ≤ ((n : ℝ) * τ) * |β i n * Z i ω| := fun ω ↦ by
      rw [hX_ind, Set.indicator_apply]; split_ifs with hle
      · rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      · rw [zero_pow two_ne_zero]; exact mul_nonneg (mul_pos hn_pos hτ).le (abs_nonneg _)
    have heq_Zi : ∫ ω, |Z i ω| ∂P = ∫ ω, |Z 0 ω| ∂P := by
      simpa only [Real.norm_eq_abs] using (h_ident i).norm.integral_eq
    have hvar_le := variance_le_expectation_sq (hX_meas n i).aestronglyMeasurable
    simp only [Pi.pow_apply] at hvar_le
    have hX_L2 : MemLp (X n i) 2 P :=
      MemLp.of_bound (hX_meas n i).aestronglyMeasurable ((n : ℝ) * τ)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, hX_ind, Set.indicator_apply]; split_ifs with hle
          · exact hle
          · rw [abs_zero]; exact (mul_pos hn_pos hτ).le)
    calc variance (X n i) P ≤ ∫ ω, (X n i ω) ^ 2 ∂P := hvar_le
      _ ≤ ∫ ω, ((n : ℝ) * τ * |β i n|) * |Z i ω| ∂P :=
          integral_mono hX_L2.integrable_sq
            (((h_ident i).symm.integrable_snd hint0).abs.const_mul _)
            fun ω ↦ (hX_sq ω).trans_eq (by rw [abs_mul]; ring)
      _ = ((n : ℝ) * τ * ∫ ω, |Z 0 ω| ∂P) * |β i n| := by rw [integral_const_mul, heq_Zi]; ring
  let m : ℝ → ℝ := fun u ↦ ∫ ω, {ω' | u < |Z 0 ω'|}.indicator (fun ω' ↦ |Z 0 ω'|) ω ∂P
  have hm_lim : Tendsto m atTop (𝓝 0) := by
    have hZ0_meas := (h_ident 0).aemeasurable_snd; rw [← integral_zero Ω ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |Z 0 ω|)
      (Eventually.of_forall fun _ ↦ (continuous_abs.measurable.comp_aemeasurable hZ0_meas)
        |>.aestronglyMeasurable.indicator₀
          ((continuous_abs.measurable.comp_aemeasurable hZ0_meas).nullMeasurable measurableSet_Ioi))
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> simp)
      hint0.abs (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
        (eventually_ge_atTop |Z 0 ω|).mono fun u hu ↦
          (Set.indicator_of_notMem (show ω ∉ {ω' | u < |Z 0 ω'|} from not_lt.mpr hu) _).symm)
  have hm_n := hm_lim.comp (((tendsto_natCast_atTop_atTop :
    Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ).atTop_div_const hB)
  refine ⟨hsum_var, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    hm_n.eventually (gt_mem_nhds (div_pos hδ (mul_pos two_pos hL)))] with n hn hmn V₀ hV₀ hV_le hexp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let c_mean : ℤ → ℝ := fun i ↦ P[X n i]; let Y : ℤ → Ω → ℝ := fun i ω ↦ X n i ω - c_mean i
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun i z ↦ g_tr n i z - c_mean i) fun i ↦ (hg_tr_meas n i).sub_const _
  have hX_int : ∀ i, Integrable (X n i) P := fun i ↦
    Integrable.of_bound (hX_meas n i).aestronglyMeasurable ((n : ℝ) * τ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, hX_ind, Set.indicator_apply]; split_ifs with hle
        · exact hle
        · rw [abs_zero]; exact (mul_pos hn_pos hτ).le)
  have hY_mean : ∀ i, P[Y i] = 0 := fun i ↦ by
    dsimp only [Y, c_mean]; rw [integral_sub (hX_int i) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hpt_mean : ∀ i : ℤ, |c_mean i| ≤ m ((n : ℝ) * τ / B) * |β i n| := fun i ↦ by
    dsimp only [c_mean]; simp_rw [hX_ind]
    exact abs_integral_indicator_abs_gt_le (h_ident i) hmean0 hint0 hB (hβ_bdd i n)
  have hsm_mean_abs : Summable fun i : ℤ ↦ |c_mean i| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt_mean ((hβ_sum n hn).1.mul_left _)
  have hmean_sum_le : (∑' i : ℤ, |c_mean i|) ≤ (n : ℝ) * δ / 2 :=
    calc ∑' i : ℤ, |c_mean i| ≤ ∑' i : ℤ, m ((n : ℝ) * τ / B) * |β i n| :=
          hsm_mean_abs.tsum_le_tsum hpt_mean ((hβ_sum n hn).1.mul_left _)
      _ = m ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| := tsum_mul_left
      _ ≤ (δ / (2 * L)) * ((n : ℝ) * L) :=
          mul_le_mul hmn.le (hβ_sum n hn).2 (tsum_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ = (n : ℝ) * δ / 2 := by field_simp [hL.ne']
  have hY_bdd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ 2 * (n : ℝ) * τ := fun i ↦
    Eventually.of_forall fun ω ↦ by
      have hX_bdd : ∀ ω', |X n i ω'| ≤ (n : ℝ) * τ := fun ω' ↦ by
        rw [hX_ind, Set.indicator_apply]; split_ifs with hle; · exact hle
        rw [abs_zero]; exact (mul_pos hn_pos hτ).le
      have hmean_bdd : |c_mean i| ≤ (n : ℝ) * τ := by
        have hnorm : ‖∫ ω, X n i ω ∂P‖ ≤ ∫ ω, ‖X n i ω‖ ∂P := norm_integral_le_integral_norm _
        simp only [Real.norm_eq_abs] at hnorm
        exact hnorm.trans ((integral_mono (hX_int i).abs (integrable_const _) hX_bdd).trans_eq
          (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
      dsimp only [Y]; linarith [abs_sub (X n i ω) (c_mean i), hX_bdd ω]
  have hY_var_eq : ∀ i, variance (Y i) P =
      (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P := fun i ↦ by
    dsimp only [Y]; rw [variance_sub_const (hX_meas n i).aestronglyMeasurable, hvar_X n hn i]
  have hsum_X : ∀ᵐ ω ∂P, Summable fun i : ℤ ↦ X n i ω := by
    filter_upwards [ae_summable_abs_mul_of_identDistrib h_ident hint0 (hβ_sum n hn).1] with ω hω
    refine Summable.of_norm_bounded hω fun i ↦ ?_
    rw [Real.norm_eq_abs, hX_ind, Set.indicator_apply]; split_ifs; · exact le_rfl
    rw [abs_zero]; exact abs_nonneg _
  have hsum_mean := Summable.of_abs hsm_mean_abs
  have hexp' : Real.exp (2 + 2 * (2 * (n : ℝ) * τ) * Real.log 2 / ((n : ℝ) * δ / 2)) *
      (∑' i, variance (Y i) P) ≤ (2 * (n : ℝ) * τ) * ((n : ℝ) * δ / 2) := by
    have heq_alg : 2 * (2 * (n : ℝ) * τ) * Real.log 2 / ((n : ℝ) * δ / 2) =
        8 * τ * Real.log 2 / δ := by field_simp [hn_pos.ne', hδ.ne']; norm_num
    have heq_ct : (2 * (n : ℝ) * τ) * ((n : ℝ) * δ / 2) = (n : ℝ) ^ 2 * τ * δ := by ring
    simp only [hY_var_eq, heq_alg, heq_ct]; exact hexp
  have hprok := hY_indep.measureReal_abs_tsum_gt_le_rpow (c := 2 * (n : ℝ) * τ)
    (t := (n : ℝ) * δ / 2) (by positivity) (by positivity) hV₀ (fun i ↦ (hX_meas n i).sub_const _)
    hY_mean hY_bdd (by simpa only [hY_var_eq] using hsum_var n hn)
    (hsum_X.mono fun _ hω ↦ hω.sub hsum_mean) (by simpa only [hY_var_eq] using hV_le) hexp'
  have h_ae_sub : {ω | (n : ℝ) * δ < |∑' i : ℤ, X n i ω|} ∩ {ω | Summable fun i : ℤ ↦ X n i ω} ⊆
      {ω | (n : ℝ) * δ / 2 < |∑' i : ℤ, Y i ω|} := by
    rintro ω ⟨(hω : (n : ℝ) * δ < _), hω_sum⟩
    have hsplit : ∑' i : ℤ, X n i ω = (∑' i : ℤ, Y i ω) + ∑' i : ℤ, c_mean i := by
      have h1 := hω_sum.tsum_sub hsum_mean; change ∑' i : ℤ, Y i ω = _ at h1; linarith
    have hsm_norm : Summable fun i : ℤ ↦ ‖c_mean i‖ := by
      simpa only [Real.norm_eq_abs] using hsm_mean_abs
    have htsum_norm : |∑' i : ℤ, c_mean i| ≤ ∑' i : ℤ, |c_mean i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsm_norm
    have hsum_abs_le : |∑' i : ℤ, c_mean i| ≤ (n : ℝ) * δ / 2 := htsum_norm.trans hmean_sum_le
    have htri := abs_add_le (∑' i : ℤ, Y i ω) (∑' i : ℤ, c_mean i)
    rw [← hsplit] at htri; change (n : ℝ) * δ / 2 < |∑' i : ℤ, Y i ω|; linarith
  have h_null_inter : P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, X n i ω|} ≤
      P.real {ω | (n : ℝ) * δ / 2 < |∑' i : ℤ, Y i ω|} := by
    have heq : P {ω | (n : ℝ) * δ < |∑' i : ℤ, X n i ω|} =
        P ({ω | (n : ℝ) * δ < |∑' i : ℤ, X n i ω|} ∩ {ω | Summable fun i : ℤ ↦ X n i ω}) :=
      measure_congr (by filter_upwards [hsum_X] with ω hω; simp [hω])
    rw [measureReal_def, heq, ← measureReal_def]; exact measureReal_mono h_ae_sub
  have heq_rhs : (V₀ / (2 * (n : ℝ) * τ * ((n : ℝ) * δ / 2))) ^
      ((n : ℝ) * δ / 2 / (2 * (2 * (n : ℝ) * τ))) =
      (V₀ / ((n : ℝ) ^ 2 * τ * δ)) ^ (δ / (8 * τ)) := by
    congr 1; exacts [by ring, by rw [div_div]; field_simp [hn_pos.ne']; norm_num]
  simpa only [← hX_ind] using (h_null_inter.trans hprok).trans_eq heq_rhs

private lemma eventually_full_series_tail_le [IsProbabilityMeasure P]
    {Z : ℤ → Ω → ℝ} (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail (Z 0) P h α)
    {β : ℤ → ℕ → ℝ} {B : ℝ} (hB : 0 < B) (hβ_bdd : ∀ i n, |β i n| ≤ B) (τ : ℝ) (hτ : 0 < τ)
    {ε : ℝ} (hε0 : 0 < ε) (hβ_ε : ∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
          (fun ω' ↦ β i n * Z i ω') ω) ≠ ∑' i : ℤ, β i n * Z i ω} ≤
        2 * B ^ (-α + ε) * h ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε) := by
  rw [hasDominatedRegularlyVaryingTail_iff] at hdom
  rcases hdom with ⟨hα0, hrv_h, hmeas_h, hdom_ev⟩
  let L_h : ℝ → ℝ := fun t ↦ t ^ α * h t
  have hL_h : Asymptotics.IsSlowlyVarying L_h := by
    simpa only [L_h, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv_h
  obtain ⟨T_pot, hT_pot_pos, hpos_Lh, hpot_Lh⟩ :=
    hL_h.exists_potter_bound ((measurable_id.pow_const α).mul hmeas_h) one_lt_two hε0
  obtain ⟨T_dom, hT_dom⟩ := eventually_atTop.mp hdom_ev
  let T₀ : ℝ := max T_pot T_dom; have hT₀_pos : 0 < T₀ := hT_pot_pos.trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop 1, (((tendsto_natCast_atTop_atTop :
    Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ).atTop_div_const hB).eventually
      (eventually_ge_atTop T₀)] with n hn h_arg
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_sub : {ω | (∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
      (fun ω' ↦ β i n * Z i ω') ω) ≠ ∑' i : ℤ, β i n * Z i ω} ⊆
      ⋃ i : ℤ, {ω | (n : ℝ) * τ < |β i n * Z i ω|} := by
    intro ω hω; by_contra h_none
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at h_none
    apply hω; congr 1; ext i; exact Set.indicator_of_mem (h_none i) _
  have h_term : ∀ i : ℤ, P.real {ω | (n : ℝ) * τ < |β i n * Z i ω|} ≤
      2 * B ^ (-α + ε) * h ((n : ℝ) * τ / B) * |β i n| ^ (α - ε) := fun i ↦ by
    by_cases hbi : β i n = 0
    · have hemp : {ω | (n : ℝ) * τ < |β i n * Z i ω|} = ∅ := by
        ext ω; simp [hbi, (mul_pos hn_pos hτ).le]
      rw [hemp, measureReal_empty]
      have hh : 0 < h ((n : ℝ) * τ / B) := pos_of_mul_pos_right
        (hpos_Lh _ ((le_max_left _ _).trans h_arg)) (Real.rpow_nonneg (hT₀_pos.trans_le h_arg).le α)
      exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg hB.le _)) hh.le)
        (Real.rpow_nonneg (abs_nonneg _) _)
    · have hbi_pos : 0 < |β i n| := abs_pos.mpr hbi
      have harg_T : T₀ ≤ (n : ℝ) * τ / |β i n| :=
        h_arg.trans (div_le_div_of_nonneg_left (mul_pos hn_pos hτ).le hbi_pos (hβ_bdd i n))
      have hident_tail : P.real {ω | (n : ℝ) * τ < |β i n * Z i ω|} =
          P.real {ω | (n : ℝ) * τ / |β i n| < |Z 0 ω|} := by
        have heq_set : {ω | (n : ℝ) * τ < |β i n * Z i ω|} =
            {ω | (n : ℝ) * τ / |β i n| < |Z i ω|} := by
          ext ω; simp only [mem_ofPred_eq, abs_mul, mul_comm |β i n|, ← div_lt_iff₀ hbi_pos]
        rw [heq_set, measureReal_def, measureReal_def]
        exact congrArg ENNReal.toReal
          (((h_ident i).comp continuous_abs.measurable).measure_mem_eq measurableSet_Ioi)
      have hh_pot := rv_potter_div_le (f := h) (L_f := L_h) (ρ := -α) (γ := ε)
        (fun t _ ↦ by simp only [L_h, neg_neg]) (hT₀_pos.trans_le h_arg)
        (hT₀_pos.trans_le harg_T) (hpos_Lh _ ((le_max_left _ _).trans h_arg)) hbi_pos
        (hβ_bdd i n) hB hε0 (by field_simp [hn_pos.ne', hτ.ne', hB.ne', hbi_pos.ne'])
        (hpot_Lh _ ((le_max_left _ _).trans h_arg) _ ((le_max_left _ _).trans harg_T))
      rw [hident_tail]; refine (hT_dom _ ((le_max_right _ _).trans harg_T)).trans ?_
      simpa only [neg_neg] using hh_pot
  have h_rhs_sum := (hβ_ε n hn).mul_left (2 * B ^ (-α + ε) * h ((n : ℝ) * τ / B))
  have h_lhs_sum := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) h_term h_rhs_sum
  exact (measureReal_mono h_sub).trans <| (measureReal_iUnion_le_tsum h_lhs_sum).trans <|
    (h_lhs_sum.tsum_le_tsum h_term h_rhs_sum).trans_eq tsum_mul_left

private lemma sum_sq_mul_variance_truncAbs_le {Z₀ : Ω → ℝ}
    {g L_g : ℝ → ℝ} {α γ T_var T_pot B τ : ℝ} {n : ℕ} {β : ℤ → ℝ}
    (hB : 0 < B) (hτ : 0 < τ) (hγ : 0 < γ) (hn : 1 ≤ n)
    (hL_g_def : ∀ t > 0, L_g t = t ^ (-(2 - α)) * g t)
    (hT_var : ∀ u ≥ T_var, variance (truncAbs Z₀ u) P ≤ g u / 2)
    (hpos_Lg : ∀ u ≥ T_pot, 0 < L_g u)
    (hpot_Lg : ∀ u ≥ T_pot, ∀ v ≥ T_pot, L_g v / L_g u ≤ 2 * max ((v / u) ^ γ) ((v / u) ^ (-γ)))
    (h_arg : max T_var T_pot ≤ (n : ℝ) * τ / B) (h_arg_pos : 0 < (n : ℝ) * τ / B)
    (hβ_bdd : ∀ i, |β i| ≤ B) (hβ_γ : Summable fun i : ℤ ↦ |β i| ^ (α - γ))
    (hsum_var : Summable fun i : ℤ ↦ (β i) ^ 2 * variance (truncAbs Z₀ ((n : ℝ) * τ / |β i|)) P) :
    (∑' i : ℤ, (β i) ^ 2 * variance (truncAbs Z₀ ((n : ℝ) * τ / |β i|)) P) ≤
      B ^ (2 - α + γ) * g ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i| ^ (α - γ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let u_B : ℝ := (n : ℝ) * τ / B
  have hLg_pos : 0 < L_g u_B := hpos_Lg u_B ((le_max_right _ _).trans h_arg)
  have hg_pos : 0 < g u_B := pos_of_mul_pos_right
    (by rwa [hL_g_def u_B h_arg_pos] at hLg_pos) (Real.rpow_nonneg h_arg_pos.le _)
  have hpt : ∀ i : ℤ, (β i) ^ 2 * variance (truncAbs Z₀ ((n : ℝ) * τ / |β i|)) P ≤
      (B ^ (2 - α + γ) * g u_B) * |β i| ^ (α - γ) := fun i ↦ by
    by_cases hbi : β i = 0
    · simp only [hbi, zero_pow two_ne_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hB.le _) hg_pos.le) (Real.rpow_nonneg le_rfl _)
    · have hbi_pos : 0 < |β i| := abs_pos.mpr hbi; let u_i : ℝ := (n : ℝ) * τ / |β i|
      have harg_T : max T_var T_pot ≤ u_i :=
        h_arg.trans (div_le_div_of_nonneg_left (mul_pos hn_pos hτ).le hbi_pos (hβ_bdd i))
      have hgu_le := rv_potter_div_le (f := g) (L_f := L_g) (ρ := 2 - α) (γ := γ) hL_g_def
        h_arg_pos (h_arg_pos.trans_le (div_le_div_of_nonneg_left (mul_pos hn_pos hτ).le hbi_pos
          (hβ_bdd i))) hLg_pos hbi_pos (hβ_bdd i) hB hγ
        (by field_simp [hn_pos.ne', hτ.ne', hB.ne', hbi_pos.ne'])
        (hpot_Lg u_B ((le_max_right _ _).trans h_arg) u_i ((le_max_right _ _).trans harg_T))
      calc (β i) ^ 2 * variance (truncAbs Z₀ u_i) P
          ≤ |β i| ^ (2 : ℝ) * (g u_i / 2) := by
              rw [Real.rpow_two, sq_abs]
              exact mul_le_mul_of_nonneg_left (hT_var u_i ((le_max_left _ _).trans harg_T))
                (sq_nonneg _)
        _ ≤ |β i| ^ (2 : ℝ) * (B ^ (2 - α + γ) * g u_B * |β i| ^ (-(2 - α) - γ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hbi_pos.le _)
        _ = (B ^ (2 - α + γ) * g u_B) * |β i| ^ (α - γ) := by
            rw [show |β i| ^ (2 : ℝ) * (B ^ (2 - α + γ) * g u_B * |β i| ^ (-(2 - α) - γ)) =
                (B ^ (2 - α + γ) * g u_B) * (|β i| ^ (2 : ℝ) * |β i| ^ (-(2 - α) - γ)) by ring,
              ← Real.rpow_add hbi_pos]
            congr 2; ring
  exact (hsum_var.tsum_le_tsum hpt (hβ_γ.mul_left _)).trans_eq tsum_mul_left

/-- **Weighted heavy-tailed $\mathbb{Z}$-series truncated concentration ($\alpha > 2$)**: under
i.i.d. centered innovations with `HasDominatedRegularlyVaryingTail (Z 0) P h α` ($\alpha > 2$) and
bounded $\ell^1$-controlled weights $(\beta_i(n))$, the truncated series satisfies the
finite-variance Prokhorov bound eventually in $n$. -/
theorem HasDominatedRegularlyVaryingTail.measureReal_tsum_trunc_gt_le_of_two_lt
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail (Z 0) P h α) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hβ_sum : ∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n : ℝ) * δ <
          |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
            (fun ω' ↦ β i n * Z i ω') ω|} ≤
        ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
          (δ / (8 * τ)) := by
  have hint0 := hdom.integrable (h_ident 0).aemeasurable_snd (by linarith)
  obtain ⟨_, hev⟩ := eventually_truncated_series_le_variance_sum h_indep h_ident hmean0 hint0
    hL hB hδ hτ hβ_sum hβ_bdd
  let σ2 : ℝ := ∫ ω, (Z 0 ω) ^ 2 ∂P; have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h_exp_ev : ∀ᶠ n : ℕ in atTop,
      Real.exp (2 + 8 * τ * Real.log 2 / δ) * (σ2 * B * L * (n : ℝ)) ≤ (n : ℝ) ^ 2 * τ * δ := by
    have h_ratio : Tendsto (fun n : ℕ ↦ (Real.exp (2 + 8 * τ * Real.log 2 / δ) * (σ2 * B * L)) /
        ((n : ℝ) * τ * δ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_natCast_atTop_atTop :
        Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ).atTop_mul_const hδ)
    filter_upwards [eventually_ge_atTop 1,
      h_ratio.eventually (gt_mem_nhds zero_lt_one)] with n hn hle
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := (div_le_one (mul_pos (mul_pos hn_pos hτ) hδ)).mp hle.le; nlinarith
  filter_upwards [eventually_ge_atTop 1, hev, h_exp_ev] with n hn hprok hexp_n
  obtain ⟨hsum_sq_abs, htsum_sq_le⟩ :=
    summable_abs_rpow_bound one_le_two (fun i ↦ hβ_bdd i n) (hβ_sum n hn).1
  have hsum_sq : Summable fun i : ℤ ↦ (β i n) ^ 2 :=
    hsum_sq_abs.congr fun i ↦ by rw [Real.rpow_two, sq_abs]
  have htsum_sq_eq : (∑' i : ℤ, (β i n) ^ 2) = ∑' i : ℤ, |β i n| ^ (2 : ℝ) :=
    tsum_congr fun i ↦ (sq_abs (β i n)).symm.trans (Real.rpow_two _).symm
  have hV_le_V0 : (∑' i : ℤ, (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P) ≤
      σ2 * ∑' i : ℤ, (β i n) ^ 2 := by
    have hpt : ∀ i : ℤ, (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P ≤
        σ2 * (β i n) ^ 2 := fun i ↦
      ((mul_le_mul_of_nonneg_left (hdom.variance_truncAbs_le (h_ident 0).aemeasurable_snd hα _)
        (sq_nonneg _)).trans_eq (mul_comm _ _))
    have hs1 := hsum_sq.mul_left σ2
    have hs0 := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ P))
      hpt hs1
    exact (hs0.tsum_le_tsum hpt hs1).trans_eq tsum_mul_left
  have hV0_le_lin : σ2 * (∑' i : ℤ, (β i n) ^ 2) ≤ σ2 * B * L * (n : ℝ) := by
    have h1 : (∑' i : ℤ, (β i n) ^ 2) ≤ B * ((n : ℝ) * L) := by
      rw [htsum_sq_eq]; refine htsum_sq_le.trans ?_
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (hβ_sum n hn).2 hB.le
    exact (mul_le_mul_of_nonneg_left h1 hσ2_nn).trans_eq (by ring)
  exact hprok (mul_nonneg hσ2_nn (tsum_nonneg fun _ ↦ sq_nonneg _)) hV_le_V0
    ((mul_le_mul_of_nonneg_left (hV_le_V0.trans hV0_le_lin) (Real.exp_pos _).le).trans hexp_n)

/-- **Weighted heavy-tailed $\mathbb{Z}$-series truncated concentration ($1 < \alpha \le 2$)**:
under i.i.d. centered innovations with `HasDominatedRegularlyVaryingTail (Z 0) P h α`
($1 < \alpha \le 2$), there exists Borel measurable $g$ regularly varying of index $2 - \alpha$
such that for all $\delta, \tau > 0$ and $\varepsilon \in (0, 1]$, assuming
$\sum_i |\beta_i(n)|^{\alpha - \varepsilon} < \infty$, the truncated series satisfies the
Potter-absorbed Prokhorov bound eventually in $n$. -/
theorem HasDominatedRegularlyVaryingTail.exists_measureReal_tsum_trunc_gt_le_of_le_two
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail (Z 0) P h α)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) →
        ∀ᶠ n : ℕ in atTop,
          P.real {ω | (n : ℝ) * δ <
              |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
                (fun ω' ↦ β i n * Z i ω') ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
              ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) := by
  have hint0 := hdom.integrable (h_ident 0).aemeasurable_snd hα1
  obtain ⟨g₀, hg₀_meas, hg₀_rv, hg₀_ev⟩ :=
    hdom.exists_variance_truncAbs_le (h_ident 0).aemeasurable_snd hα2
  refine ⟨g₀, hg₀_meas, hg₀_rv, ?_⟩
  intro β L B δ τ ε hL hB hδ hτ hε hβ_sum hβ_bdd hβ_ε
  obtain ⟨hsum_var, hev⟩ := eventually_truncated_series_le_variance_sum h_indep h_ident hmean0
    hint0 hL hB hδ hτ hβ_sum hβ_bdd
  let L_g : ℝ → ℝ := fun u ↦ u ^ (-(2 - α)) * g₀ u
  have hL_g := Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hg₀_rv
  have hL_g_meas : Measurable L_g := (measurable_id.pow_const (-(2 - α))).mul hg₀_meas
  let η : ℝ := (α - 1) / 2; have hη_pos : 0 < η := by positivity
  obtain ⟨T_pot1, hT1_pos, hpos_Lg1, hpot_Lg1⟩ :=
    hL_g.exists_potter_bound hL_g_meas one_lt_two hη_pos
  obtain ⟨T_pot2, _, hpos_Lg2, hpot_Lg2⟩ := hL_g.exists_potter_bound hL_g_meas one_lt_two hε.1
  obtain ⟨T_var, hT_var⟩ := eventually_atTop.mp hg₀_ev
  let T₀ : ℝ := max T_var (max T_pot1 T_pot2)
  have hT₀_pos : 0 < T₀ := (hT1_pos.trans_le (le_max_left _ _)).trans_le (le_max_right _ _)
  have hg₀_div_n : Tendsto (fun n : ℕ ↦ (Real.exp (2 + 8 * τ * Real.log 2 / δ) * B * L *
      g₀ ((n : ℝ) * τ / B)) / ((n : ℝ) * τ * δ)) atTop (𝓝 0) := by
    have h_u : Tendsto (fun u : ℝ ↦ u ^ (-1 : ℝ) * g₀ u) atTop (𝓝 0) := by
      refine (hL_g.tendsto_rpow_neg_mul_nhds_zero hL_g_meas (by linarith : 0 < α - 1)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
      dsimp only [L_g]; rw [← mul_assoc, ← Real.rpow_add hu, show -(α - 1) + -(2 - α) = -1 by ring]
    have h_comp := h_u.comp (((tendsto_natCast_atTop_atTop :
      Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ).atTop_div_const hB)
    simpa only [mul_zero] using
      (h_comp.const_mul (Real.exp (2 + 8 * τ * Real.log 2 / δ) * L / δ)).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          dsimp only [Function.comp_apply]
          rw [Real.rpow_neg (div_pos (mul_pos hn_pos hτ) hB).le, Real.rpow_one, inv_div]
          field_simp [hn_pos.ne', hτ.ne', hδ.ne', hB.ne'])
  filter_upwards [eventually_ge_atTop 1, hev, (((tendsto_natCast_atTop_atTop :
    Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_mul_const hτ).atTop_div_const hB).eventually
      (eventually_ge_atTop T₀), hg₀_div_n.eventually (gt_mem_nhds zero_lt_one)] with
    n hn hprok h_arg hexp_le
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_uB_pos : 0 < (n : ℝ) * τ / B := hT₀_pos.trans_le h_arg
  have hg₀_pos : 0 < g₀ ((n : ℝ) * τ / B) := pos_of_mul_pos_right
    (hpos_Lg1 _ ((le_max_left _ _).trans ((le_max_right _ _).trans h_arg)))
    (Real.rpow_nonneg h_uB_pos.le _)
  obtain ⟨hsum_pη, htsum_pη⟩ := summable_abs_rpow_bound (p := α - η) (by dsimp only [η]; linarith)
    (fun i ↦ hβ_bdd i n) (hβ_sum n hn).1
  have hV_lin_raw := sum_sq_mul_variance_truncAbs_le hB hτ hη_pos hn (fun _ _ ↦ rfl) hT_var
    hpos_Lg1 hpot_Lg1 ((max_le_max_left T_var (le_max_left T_pot1 T_pot2)).trans h_arg)
    h_uB_pos (fun i ↦ hβ_bdd i n) hsum_pη (hsum_var n hn)
  have hV_lin : (∑' i : ℤ, (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P) ≤
      B * L * (n : ℝ) * g₀ ((n : ℝ) * τ / B) := by
    have hB_exp : B ^ (2 - α + η) * B ^ (α - η - 1) = B := by
      rw [← Real.rpow_add hB, show 2 - α + η + (α - η - 1) = 1 by ring, Real.rpow_one]
    have h1 := hV_lin_raw.trans (mul_le_mul_of_nonneg_left (htsum_pη.trans
      (mul_le_mul_of_nonneg_left (hβ_sum n hn).2 (Real.rpow_nonneg hB.le _)))
      (mul_nonneg (Real.rpow_nonneg hB.le _) hg₀_pos.le))
    refine h1.trans_eq ?_
    calc B ^ (2 - α + η) * g₀ ((n : ℝ) * τ / B) * (B ^ (α - η - 1) * ((n : ℝ) * L))
        = (B ^ (2 - α + η) * B ^ (α - η - 1)) * L * (n : ℝ) * g₀ ((n : ℝ) * τ / B) := by ring
      _ = B * L * (n : ℝ) * g₀ ((n : ℝ) * τ / B) := by rw [hB_exp]
  have hexp_n : Real.exp (2 + 8 * τ * Real.log 2 / δ) *
      (∑' i : ℤ, (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P) ≤
      (n : ℝ) ^ 2 * τ * δ := by
    have h1 := mul_le_mul_of_nonneg_left hV_lin (Real.exp_pos (2 + 8 * τ * Real.log 2 / δ)).le
    have hdiv := (div_le_one (mul_pos (mul_pos hn_pos hτ) hδ)).mp hexp_le.le; nlinarith
  have hV_le_V0_raw := sum_sq_mul_variance_truncAbs_le hB hτ hε.1 hn (fun _ _ ↦ rfl) hT_var
    hpos_Lg2 hpot_Lg2 ((max_le_max_left T_var (le_max_right T_pot1 T_pot2)).trans h_arg)
    h_uB_pos (fun i ↦ hβ_bdd i n) (hβ_ε n hn) (hsum_var n hn)
  let V₀ : ℝ := g₀ ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) / B ^ (α - 2 - ε)
  have hV_le_V0 : (∑' i : ℤ, (β i n) ^ 2 * variance (truncAbs (Z 0) ((n : ℝ) * τ / |β i n|)) P) ≤
      V₀ := hV_le_V0_raw.trans_eq (by
    have hB_inv : B ^ (2 - α + ε) = (B ^ (α - 2 - ε))⁻¹ := by
      rw [← Real.rpow_neg hB.le]; congr 1; ring
    dsimp only [V₀]; rw [hB_inv]; ring)
  have hV₀_nn : 0 ≤ V₀ := div_nonneg (mul_nonneg hg₀_pos.le
    (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg hB.le _)
  exact (hprok hV₀_nn hV_le_V0 hexp_n).trans_eq
    (by dsimp only [V₀]; rw [div_div, mul_comm (B ^ (α - 2 - ε)), mul_assoc])

/-- **Weighted heavy-tailed $\mathbb{Z}$-series full concentration ($\alpha > 2$)**: under i.i.d.
centered innovations with `HasDominatedRegularlyVaryingTail (Z 0) P h α` ($\alpha > 2$), bounded
$\ell^1$-controlled weights, and $\varepsilon > 0$. -/
theorem HasDominatedRegularlyVaryingTail.measureReal_tsum_gt_le_of_two_lt
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail (Z 0) P h α) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hε0 : 0 < ε) (hε_le : ε ≤ α - 1)
    (hβ_sum : ∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
        ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
            (δ / (8 * τ)) +
          2 * B ^ (-α + ε) * h ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε) := by
  have hβ_ε : ∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε) := fun n hn ↦
    (summable_abs_rpow_bound (p := α - ε) (by linarith) (fun i ↦ hβ_bdd i n)
      (hβ_sum n hn).1).1
  filter_upwards [hdom.measureReal_tsum_trunc_gt_le_of_two_lt h_indep h_ident hmean0 hα hL hB
    hδ hτ hβ_sum hβ_bdd,
    eventually_full_series_tail_le h_ident hdom hB hβ_bdd τ hτ hε0 hβ_ε] with n htr hfull
  exact (measureReal_abs_tsum_mul_gt_le_trunc_add Z β n δ τ).trans (add_le_add htr hfull)

/-- **Weighted heavy-tailed $\mathbb{Z}$-series full concentration ($1 < \alpha \le 2$)**: under
i.i.d. centered innovations with `HasDominatedRegularlyVaryingTail (Z 0) P h α`
($1 < \alpha \le 2$), there exists Borel measurable $g$ regularly varying of index $2 - \alpha$
giving the combined Prokhorov-plus-Pareto-tail bound eventually in $n$. -/
theorem HasDominatedRegularlyVaryingTail.exists_measureReal_tsum_gt_le_of_le_two
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {h : ℝ → ℝ} {α : ℝ} (hdom : HasDominatedRegularlyVaryingTail (Z 0) P h α)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) →
        ∀ᶠ n : ℕ in atTop,
          P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
              ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) +
              2 * B ^ (-α + ε) * h ((n : ℝ) * τ / B) * ∑' i : ℤ, |β i n| ^ (α - ε) := by
  obtain ⟨g, hg_meas, hg_rv, h_trunc⟩ :=
    hdom.exists_measureReal_tsum_trunc_gt_le_of_le_two h_indep h_ident hmean0 hα1 hα2
  refine ⟨g, hg_meas, hg_rv, fun {β L B δ τ ε} hL hB hδ hτ hε hβ_sum hβ_bdd hβ_ε ↦ ?_⟩
  filter_upwards [h_trunc hL hB hδ hτ hε hβ_sum hβ_bdd hβ_ε,
    eventually_full_series_tail_le h_ident hdom hB hβ_bdd τ hτ hε.1 hβ_ε] with n htr hfull
  exact (measureReal_abs_tsum_mul_gt_le_trunc_add Z β n δ τ).trans (add_le_add htr hfull)

/-- Specialization of truncated weighted $\mathbb{Z}$-series concentration ($\alpha > 2$) to
`HasRegularlyVaryingTail (Z 0) P α pPos pNeg`. -/
theorem HasRegularlyVaryingTail.measureReal_tsum_trunc_gt_le_of_two_lt
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α pPos pNeg : ℝ} (hrv : HasRegularlyVaryingTail (Z 0) P α pPos pNeg) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hβ_sum : ∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n : ℝ) * δ <
          |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
            (fun ω' ↦ β i n * Z i ω') ω|} ≤
        ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
          (δ / (8 * τ)) :=
  hrv.hasDominatedRegularlyVaryingTail.measureReal_tsum_trunc_gt_le_of_two_lt
    h_indep h_ident hmean0 hα hL hB hδ hτ hβ_sum hβ_bdd

/-- Specialization of truncated weighted $\mathbb{Z}$-series concentration ($1 < \alpha \le 2$) to
`HasRegularlyVaryingTail (Z 0) P α pPos pNeg`. -/
theorem HasRegularlyVaryingTail.exists_measureReal_tsum_trunc_gt_le_of_le_two
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α pPos pNeg : ℝ} (hrv : HasRegularlyVaryingTail (Z 0) P α pPos pNeg)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) →
        ∀ᶠ n : ℕ in atTop,
          P.real {ω | (n : ℝ) * δ <
              |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
                (fun ω' ↦ β i n * Z i ω') ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
              ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) :=
  hrv.hasDominatedRegularlyVaryingTail.exists_measureReal_tsum_trunc_gt_le_of_le_two
    h_indep h_ident hmean0 hα1 hα2

/-- Specialization of full weighted $\mathbb{Z}$-series concentration ($\alpha > 2$) to
`HasRegularlyVaryingTail (Z 0) P α pPos pNeg`. -/
theorem HasRegularlyVaryingTail.measureReal_tsum_gt_le_of_two_lt
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α pPos pNeg : ℝ} (hrv : HasRegularlyVaryingTail (Z 0) P α pPos pNeg) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hε0 : 0 < ε) (hε_le : ε ≤ α - 1)
    (hβ_sum : ∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
        ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
            (δ / (8 * τ)) +
          2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
            ∑' i : ℤ, |β i n| ^ (α - ε) :=
  hrv.hasDominatedRegularlyVaryingTail.measureReal_tsum_gt_le_of_two_lt
    h_indep h_ident hmean0 hα hL hB hδ hτ hε0 hε_le hβ_sum hβ_bdd

/-- Specialization of full weighted $\mathbb{Z}$-series concentration ($1 < \alpha \le 2$) to
`HasRegularlyVaryingTail (Z 0) P α pPos pNeg`. -/
theorem HasRegularlyVaryingTail.exists_measureReal_tsum_gt_le_of_le_two
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α pPos pNeg : ℝ} (hrv : HasRegularlyVaryingTail (Z 0) P α pPos pNeg)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) →
        ∀ᶠ n : ℕ in atTop,
          P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
              ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) +
              2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                ∑' i : ℤ, |β i n| ^ (α - ε) :=
  hrv.hasDominatedRegularlyVaryingTail.exists_measureReal_tsum_gt_le_of_le_two
    h_indep h_ident hmean0 hα1 hα2

/-- Specialization of truncated weighted $\mathbb{Z}$-series concentration ($\alpha > 2$) to
`IsRegularlyVaryingRV (Z 0) P α`. -/
theorem IsRegularlyVaryingRV.measureReal_tsum_trunc_gt_le_of_two_lt
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hβ_sum : ∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n : ℝ) * δ <
          |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
            (fun ω' ↦ β i n * Z i ω') ω|} ≤
        ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
          (δ / (8 * τ)) := by
  obtain ⟨_, _, h⟩ :=
    (isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail (h_ident 0).aemeasurable_snd).mp hrv
  exact h.measureReal_tsum_trunc_gt_le_of_two_lt
    h_indep h_ident hmean0 hα hL hB hδ hτ hβ_sum hβ_bdd

/-- Specialization of truncated weighted $\mathbb{Z}$-series concentration ($1 < \alpha \le 2$) to
`IsRegularlyVaryingRV (Z 0) P α`. -/
theorem IsRegularlyVaryingRV.exists_measureReal_tsum_trunc_gt_le_of_le_two
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) →
        ∀ᶠ n : ℕ in atTop,
          P.real {ω | (n : ℝ) * δ <
              |∑' i : ℤ, Set.indicator {ω' | |β i n * Z i ω'| ≤ (n : ℝ) * τ}
                (fun ω' ↦ β i n * Z i ω') ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
              ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) := by
  obtain ⟨_, _, h⟩ :=
    (isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail (h_ident 0).aemeasurable_snd).mp hrv
  exact h.exists_measureReal_tsum_trunc_gt_le_of_le_two h_indep h_ident hmean0 hα1 hα2

/-- Specialization of full weighted $\mathbb{Z}$-series concentration ($\alpha > 2$) to
`IsRegularlyVaryingRV (Z 0) P α`. -/
theorem IsRegularlyVaryingRV.measureReal_tsum_gt_le_of_two_lt
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα : 2 < α)
    {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ} (hL : 0 < L) (hB : 0 < B) (hδ : 0 < δ) (hτ : 0 < τ)
    (hε0 : 0 < ε) (hε_le : ε ≤ α - 1)
    (hβ_sum : ∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L)
    (hβ_bdd : ∀ i n, |β i n| ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
        ((∫ ω, (Z 0 ω) ^ 2 ∂P) * (∑' i : ℤ, (β i n) ^ 2) / ((n : ℝ) ^ 2 * τ * δ)) ^
            (δ / (8 * τ)) +
          2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
            ∑' i : ℤ, |β i n| ^ (α - ε) := by
  obtain ⟨_, _, h⟩ :=
    (isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail (h_ident 0).aemeasurable_snd).mp hrv
  exact h.measureReal_tsum_gt_le_of_two_lt
    h_indep h_ident hmean0 hα hL hB hδ hτ hε0 hε_le hβ_sum hβ_bdd

/-- Specialization of full weighted $\mathbb{Z}$-series concentration ($1 < \alpha \le 2$) to
`IsRegularlyVaryingRV (Z 0) P α`. -/
theorem IsRegularlyVaryingRV.exists_measureReal_tsum_gt_le_of_le_two
    [IsProbabilityMeasure P] {Z : ℤ → Ω → ℝ} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : P[Z 0] = 0)
    {α : ℝ} (hrv : IsRegularlyVaryingRV (Z 0) P α) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Asymptotics.IsRegularlyVarying g (2 - α) ∧
      ∀ {β : ℤ → ℕ → ℝ} {L B δ τ ε : ℝ}, 0 < L → 0 < B → 0 < δ → 0 < τ → ε ∈ Set.Ioc 0 1 →
        (∀ n ≥ 1, Summable (fun i : ℤ ↦ |β i n|) ∧ (∑' i : ℤ, |β i n|) ≤ (n : ℝ) * L) →
        (∀ i n, |β i n| ≤ B) →
        (∀ n ≥ 1, Summable fun i : ℤ ↦ |β i n| ^ (α - ε)) →
        ∀ᶠ n : ℕ in atTop,
          P.real {ω | (n : ℝ) * δ < |∑' i : ℤ, β i n * Z i ω|} ≤
            (g ((n : ℝ) * τ / B) * (∑' i : ℤ, |β i n| ^ (α - ε)) /
              ((n : ℝ) ^ 2 * τ * δ * B ^ (α - 2 - ε))) ^ (δ / (8 * τ)) +
              2 * B ^ (-α + ε) * P.real {ω | (n : ℝ) * τ / B < |Z 0 ω|} *
                ∑' i : ℤ, |β i n| ^ (α - ε) := by
  obtain ⟨_, _, h⟩ :=
    (isRegularlyVaryingRV_iff_exists_hasRegularlyVaryingTail (h_ident 0).aemeasurable_snd).mp hrv
  exact h.exists_measureReal_tsum_gt_le_of_le_two h_indep h_ident hmean0 hα1 hα2

end WeightedSeriesTail

end ProbabilityTheory
