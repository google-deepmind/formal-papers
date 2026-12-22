module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Gamma.Quantile
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gamma.StochasticOrder
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

/-!
# Incomplete Gamma Quantile Ordering and Noncentral Chi-Squared Power Monotonicity

This module proves the Furman–Zitikis (2008) quantile monotonicity theorem for regularized
incomplete Gamma functions and its application to the detection probability of noncentral
chi-squared tests calibrated by central chi-squared quantiles.

For fixed level $u \in (0, 1)$, let $x_s = P^{-1}(s, u)$ denote the unique solution to
$P(s, x_s) = u$, where $P$ is `TauCeti.regularizedGamma`. For any shift $a > 0$, the composed
lower tail $s \mapsto P(s + a, P^{-1}(s, u))$ is strictly increasing on $(0, \infty)$, and
correspondingly the upper tail $s \mapsto Q(s + a, P^{-1}(s, u))$ is strictly decreasing on
$(0, \infty)$. Summing over Poisson weights yields monotonicity of the right-tail probability
$1 - F_{\chi^2_k(\lambda)}((\chi^2_k)^{-1}(1 - P_F))$: antitone in degrees of freedom $k > 0$
and monotone in noncentrality $\lambda \ge 0$.

## Main declarations

* `Real.strictMonoOn_inverseRegularizedGamma_left`: for fixed $u \in (0, 1)$,
  $s \mapsto P^{-1}(s, u)$ is strictly increasing on $(0, \infty)$.
* `Real.regularizedGamma_add_inverse_lt`, `Real.regularizedGamma_add_inverse_le`:
  Furman–Zitikis (2008) Theorem 2.1 for `TauCeti.regularizedGamma`.
* `Real.regularizedUpperGamma_add_inverse_lt`, `Real.regularizedUpperGamma_add_inverse_le`:
  complementary upper-tail form for `Real.regularizedUpperGamma`.
* `ProbabilityTheory.cdf_chiSquared_add_quantile_le`: shifted central chi-squared CDF ordering
  at quantile thresholds.
* `ProbabilityTheory.cdf_noncentralChiSquared_quantile_le`,
  `ProbabilityTheory.tail_noncentralChiSquared_quantile_antitone`,
  `ProbabilityTheory.tail_noncentralChiSquared_quantile_strictAnti`,
  `ProbabilityTheory.tail_noncentralChiSquared_quantile_mono_param`:
  Furman–Zitikis (2008) Corollary 3.1 on noncentral chi-squared tail probability ordering in
  degrees of freedom and noncentrality.
* `Real.regularizedGamma_add_zero_inverse`,
  `Real.regularizedGamma_inverse_exponential_witness`: zero-shift boundary and concrete witness.

## References

* E. Furman and R. Zitikis, *A monotonicity property of the composition of regularized and
  inverted-regularized gamma functions with applications*, J. Math. Anal. Appl. 348 (2008),
  no. 2, 971–976.
* Vaibhav Katewa, Rajasekhar Anguluri, Fabio Pasqualetti, *On a Security vs Privacy Trade-off in
  Interconnected Dynamical Systems*, arXiv:2006.13416 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped MeasureTheory NNReal Topology

namespace Real

/-! ### Strict monotonicity of the Gamma quantile in the shape parameter -/

private lemma regularizedGamma_lt_of_shape_lt {s₁ s₂ x : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hx : 0 < x) : regularizedGamma s₂ x < regularizedGamma s₁ x := by
  have hd : 0 < s₂ - s₁ := sub_pos.mpr hs
  let μ := gammaMeasure s₁ 1
  let ν := gammaMeasure (s₂ - s₁) 1
  let P := μ.prod ν
  let _ := isProbabilityMeasure_gammaMeasure hs₁ one_pos
  let _ := isProbabilityMeasure_gammaMeasure hd one_pos
  let _ := isProbabilityMeasure_gammaMeasure (hs₁.trans hs) one_pos
  have hconv : P.map (fun z : ℝ × ℝ ↦ z.1 + z.2) = gammaMeasure s₂ 1 := by
    rw [← Measure.conv, gammaMeasure_conv_gammaMeasure hs₁ hd one_pos, add_sub_cancel]
  let S₁ : Set (ℝ × ℝ) := {z | z.1 + z.2 ≤ x}
  let S₂ : Set (ℝ × ℝ) := {z | z.1 ≤ x}
  let A : Set (ℝ × ℝ) := Ioc (x / 2) x ×ˢ Ioi (x / 2)
  have hS₁ : regularizedGamma s₂ x = P.real S₁ := by
    have hcdf : cdf (gammaMeasure s₂ 1) x = regularizedGamma s₂ x := by
      rw [cdf_gammaMeasure_eq (hs₁.trans hs) one_pos, one_mul]
    rw [← hcdf, cdf_eq_real, ← hconv, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hS₂ : regularizedGamma s₁ x = P.real S₂ := by
    have hcdf : cdf (gammaMeasure s₁ 1) x = regularizedGamma s₁ x := by
      rw [cdf_gammaMeasure_eq hs₁ one_pos, one_mul]
    have hS₂_prod : S₂ = Iic x ×ˢ (univ : Set ℝ) := by ext z; simp [S₂]
    have hprod_S₂ : P.real (Iic x ×ˢ (univ : Set ℝ)) = μ.real (Iic x) := by
      rw [Measure.real_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
    rw [← hcdf, cdf_eq_real, hS₂_prod, hprod_S₂]
  have hA_meas : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioi
  have hA_pos : 0 < P.real A := by
    have h1 : 0 < μ.real (Ioc (x / 2) x) := by
      rw [measureReal_Ioc_gammaMeasure hs₁ one_pos (half_le_self hx.le), one_mul, one_mul,
        sub_pos]
      exact strictMonoOn_regularizedGamma hs₁ (half_pos hx).le hx.le (half_lt_self hx)
    have h2 : 0 < ν.real (Ioi (x / 2)) := by
      rw [measureReal_Ioi_gammaMeasure hd one_pos, one_mul, sub_pos]
      exact regularizedGamma_lt_one (s₂ - s₁) (x / 2)
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos h1 h2
  have hA_sub : A ⊆ S₂ := fun _ hz ↦ hz.1.2
  have hdisj : Disjoint S₁ A := by
    rw [Set.disjoint_left]
    intro z hzS hzA
    have h1 : z.1 + z.2 ≤ x := hzS
    have h2 : x / 2 < z.1 := hzA.1.1
    have h3 : x / 2 < z.2 := hzA.2
    linarith
  have hae_sub : P S₁ ≤ P (S₂ \ A) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := s₁) (r := 1) (b := s₂ - s₁) (s := 1)]
      with z hz hzS
    have hz2 : 0 < z.2 := hz.2
    have hzx : z.1 + z.2 ≤ x := hzS
    have hzx1 : z.1 ≤ x := by linarith
    exact ⟨hzx1, fun hzA ↦ hdisj.notMem_of_mem_left hzS hzA⟩
  have hS₁_le : P.real S₁ ≤ P.real (S₂ \ A) :=
    ENNReal.toReal_mono (measure_ne_top P _) hae_sub
  have hS₂_eq : P.real S₂ = P.real (S₂ \ A) + P.real A := by
    rw [← measureReal_union disjoint_sdiff_self_left hA_meas, sdiff_union_of_subset hA_sub]
  rw [hS₁, hS₂, hS₂_eq]
  linarith

/-- For every fixed level $u \in (0, 1)$, the inverse regularized lower incomplete Gamma function
$s \mapsto P^{-1}(s, u)$ is strictly increasing in the shape parameter $s$ on $(0, \infty)$. -/
theorem strictMonoOn_inverseRegularizedGamma_left {u : ℝ} (hu : u ∈ Ioo 0 1) :
    StrictMonoOn (fun s : ℝ ↦ inverseRegularizedGamma s u) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs
  have hx₁ : 0 < inverseRegularizedGamma s₁ u := inverseRegularizedGamma_pos hs₁ hu
  have hlt := regularizedGamma_lt_of_shape_lt hs₁ hs hx₁
  rw [regularizedGamma_inverseRegularizedGamma hs₁ hu] at hlt
  nth_rw 2 [← regularizedGamma_inverseRegularizedGamma hs₂ hu] at hlt
  by_contra hle
  push Not at hle
  exact (not_lt_of_ge (regularizedGamma_monotone s₂ hle)) hlt

/-! ### Furman–Zitikis monotonicity theorem -/

private lemma shifted_regularizedGamma_gt {s₁ s₂ u x : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hu : u ∈ Ioo 0 1) (hx0 : 0 ≤ x) (hx1 : x < inverseRegularizedGamma s₁ u) :
    regularizedGamma s₁ x < regularizedGamma s₂ (x + (inverseRegularizedGamma s₂ u -
      inverseRegularizedGamma s₁ u)) := by
  have hs₂ : 0 < s₂ := hs₁.trans hs
  let x₁ := inverseRegularizedGamma s₁ u
  let x₂ := inverseRegularizedGamma s₂ u
  let c := x₂ - x₁
  have hc : 0 < c := sub_pos.mpr (strictMonoOn_inverseRegularizedGamma_left hu hs₁ hs₂ hs)
  let g : ℝ → ℝ := fun t ↦ regularizedGamma s₂ (t + c) - regularizedGamma s₁ t
  rw [← sub_pos]
  change 0 < g x
  have hg0 : 0 < g 0 := by
    simp only [g, zero_add, regularizedGamma_eq_zero_of_nonpos_right s₁ le_rfl, sub_zero]
    exact regularizedGamma_pos hs₂ hc
  rcases eq_or_lt_of_le hx0 with rfl | hxp
  · exact hg0
  have hgx₁ : g x₁ = 0 := by
    simp only [g, x₁, x₂, c, add_sub_cancel,
      regularizedGamma_inverseRegularizedGamma hs₁ hu,
      regularizedGamma_inverseRegularizedGamma hs₂ hu, sub_self]
  let φ : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma s₁ / Real.Gamma s₂) - c +
    (s₂ - 1) * Real.log (t + c) - (s₁ - 1) * Real.log t
  have hGs₁ : 0 < Real.Gamma s₁ := Real.Gamma_pos_of_pos hs₁
  have hGs₂ : 0 < Real.Gamma s₂ := Real.Gamma_pos_of_pos hs₂
  have hg_cont : Continuous g :=
    ((continuous_regularizedGamma s₂).comp (continuous_id.add continuous_const)).sub
      (continuous_regularizedGamma s₁)
  let g' : ℝ → ℝ := fun t ↦
    (t + c) ^ (s₂ - 1) * Real.exp (-(t + c)) / Real.Gamma s₂ -
      t ^ (s₁ - 1) * Real.exp (-t) / Real.Gamma s₁
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := fun t ht ↦ by
    have h2 : HasDerivAt (fun y ↦ regularizedGamma s₂ (y + c))
        ((t + c) ^ (s₂ - 1) * Real.exp (-(t + c)) / Real.Gamma s₂) t := by
      have hcmp : HasDerivAt (fun y ↦ regularizedGamma s₂ (y + c))
          (((t + c) ^ (s₂ - 1) * Real.exp (-(t + c)) / Real.Gamma s₂) * 1) t :=
        (hasDerivAt_regularizedGamma hs₂ (by linarith : 0 < t + c)).comp t
          ((hasDerivAt_id t).add_const c)
      exact hcmp.congr_deriv (mul_one _)
    exact h2.sub (hasDerivAt_regularizedGamma hs₁ ht)
  have hderiv_eq : ∀ t : ℝ, 0 < t →
      g' t = (t ^ (s₁ - 1) * Real.exp (-t) / Real.Gamma s₁) * (Real.exp (φ t) - 1) :=
    fun t ht ↦ by
      have htc : 0 < t + c := by linarith
      have hφ : Real.exp (φ t) =
          (Real.Gamma s₁ / Real.Gamma s₂) * Real.exp (-c) *
            (t + c) ^ (s₂ - 1) / (t ^ (s₁ - 1)) := by
        have hsub1 : Real.log (Real.Gamma s₁ / Real.Gamma s₂) - c + (s₂ - 1) * Real.log (t + c) =
            Real.log (Real.Gamma s₁ / Real.Gamma s₂) + (-c) +
              (Real.log (t + c) * (s₂ - 1)) := by ring
        simp only [φ]
        rw [Real.exp_sub, hsub1, Real.exp_add, Real.exp_add, Real.exp_log (div_pos hGs₁ hGs₂),
          ← Real.rpow_def_of_pos htc, mul_comm (s₁ - 1) (Real.log t),
          ← Real.rpow_def_of_pos ht]
      rw [hφ]
      have htr : t ^ (s₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      have hexp : Real.exp (-(t + c)) = Real.exp (-t) * Real.exp (-c) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [g', hexp]
      field_simp [hGs₁.ne', hGs₂.ne', htr]
  have hφ_tendsto : Tendsto φ atTop atTop := by
    have hrew : ∀ t : ℝ, 0 < t → φ t = (Real.log (Real.Gamma s₁ / Real.Gamma s₂) - c) +
        (s₂ - 1) * Real.log ((t + c) / t) + (s₂ - s₁) * Real.log t := fun t ht ↦ by
      have htc : 0 < t + c := by linarith
      rw [Real.log_div htc.ne' ht.ne']
      simp only [φ]
      ring
    have hlog1 : Tendsto (fun t : ℝ ↦ Real.log ((t + c) / t)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦ (t + c) / t) atTop (𝓝 1) := by
        have h1 : Tendsto (fun t : ℝ ↦ 1 + c * t⁻¹) atTop (𝓝 (1 + c * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
        rw [mul_zero, add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      have hlog : Tendsto (fun t : ℝ ↦ Real.log ((t + c) / t)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rwa [Real.log_one] at hlog
    have hlin : Tendsto (fun t : ℝ ↦ (s₂ - s₁) * Real.log t) atTop atTop :=
      Tendsto.const_mul_atTop (sub_pos.mpr hs) Real.tendsto_log_atTop
    have hconst : Tendsto (fun t : ℝ ↦ (Real.log (Real.Gamma s₁ / Real.Gamma s₂) - c) +
        (s₂ - 1) * Real.log ((t + c) / t)) atTop
        (𝓝 (Real.log (Real.Gamma s₁ / Real.Gamma s₂) - c)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlog1)
    have hbase : Tendsto (fun t : ℝ ↦ (Real.log (Real.Gamma s₁ / Real.Gamma s₂) - c) +
        (s₂ - 1) * Real.log ((t + c) / t) + (s₂ - s₁) * Real.log t) atTop atTop :=
      hconst.add_atTop hlin
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hrew t ht).symm
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hφ_tendsto.eventually_gt_atTop 0)
  let M := max M₀ (x₁ + 1)
  have hM_gt : x₁ < M := by linarith [le_max_right M₀ (x₁ + 1)]
  have hφM : ∀ t : ℝ, M ≤ t → 0 < φ t := fun t ht ↦ hM₀ t ((le_max_left M₀ (x₁ + 1)).trans ht)
  have hg_mono_M : StrictMonoOn g (Ici M) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici M) hg_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans (inverseRegularizedGamma_pos hs₁ hu) (hM_gt.trans ht)
    rw [(hg_deriv t ht_pos).deriv, hderiv_eq t ht_pos]
    exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos ht_pos _) (Real.exp_pos _)) hGs₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hφM t ht.le)))
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ regularizedGamma s₂ (t + c)) atTop (𝓝 1) :=
      (tendsto_regularizedGamma_atTop hs₂).comp (tendsto_atTop_add_const_right _ c tendsto_id)
    simpa only [sub_self] using h2.sub (tendsto_regularizedGamma_atTop hs₁)
  have hgM_neg : g M < 0 := by
    by_contra hMge
    push Not at hMge
    have hM1 : g M < g (M + 1) :=
      hg_mono_M (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith)) (by linarith)
    have hge_M1 : ∀ t : ℝ, M + 1 ≤ t → g (M + 1) ≤ g t := fun t ht ↦
      hg_mono_M.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) ht
    have hlim_le : g (M + 1) ≤ 0 := ge_of_tendsto hg_tendsto <| by
      filter_upwards [eventually_ge_atTop (M + 1)] with t ht using hge_M1 t ht
    linarith
  by_contra hle
  push Not at hle
  obtain ⟨u₁, hu₁, hgu₁⟩ := exists_hasDerivAt_eq_slope g g' hxp hg_cont.continuousOn
    (fun t ht ↦ hg_deriv t ht.1)
  obtain ⟨u₂, hu₂, hgu₂⟩ := exists_hasDerivAt_eq_slope g g' hx1 hg_cont.continuousOn
    (fun t ht ↦ hg_deriv t (hxp.trans ht.1))
  obtain ⟨u₃, hu₃, hgu₃⟩ := exists_hasDerivAt_eq_slope g g' hM_gt hg_cont.continuousOn
    (fun t ht ↦ hg_deriv t ((inverseRegularizedGamma_pos hs₁ hu).trans ht.1))
  have hcoef_pos : ∀ t : ℝ, 0 < t → 0 < t ^ (s₁ - 1) * Real.exp (-t) / Real.Gamma s₁ :=
    fun t ht ↦ div_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)) hGs₁
  have hφu₁ : φ u₁ < 0 := by
    have hg'u₁ : g' u₁ < 0 := by
      rw [hgu₁]
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hxp)
    rw [hderiv_eq u₁ hu₁.1] at hg'u₁
    exact Real.exp_lt_one_iff.mp (sub_lt_zero.mp ((pos_iff_neg_of_mul_neg hg'u₁).1
      (hcoef_pos u₁ hu₁.1)))
  have hφu₂ : 0 ≤ φ u₂ := by
    have hg'u₂ : 0 ≤ g' u₂ := by
      rw [hgu₂]
      exact div_nonneg (by linarith) (sub_pos.mpr hx1).le
    rw [hderiv_eq u₂ (hxp.trans hu₂.1)] at hg'u₂
    exact Real.one_le_exp_iff.mp (sub_nonneg.mp (nonneg_of_mul_nonneg_right hg'u₂
      (hcoef_pos u₂ (hxp.trans hu₂.1))))
  have hφu₃ : φ u₃ < 0 := by
    have hg'u₃ : g' u₃ < 0 := by
      rw [hgu₃]
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hM_gt)
    rw [hderiv_eq u₃ ((inverseRegularizedGamma_pos hs₁ hu).trans hu₃.1)] at hg'u₃
    exact Real.exp_lt_one_iff.mp (sub_lt_zero.mp ((pos_iff_neg_of_mul_neg hg'u₃).1
      (hcoef_pos u₃ ((inverseRegularizedGamma_pos hs₁ hu).trans hu₃.1))))
  let φ' : ℝ → ℝ := fun t ↦ ((s₂ - s₁) * t - (s₁ - 1) * c) / (t * (t + c))
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have htc : 0 < t + c := by linarith
    have hd_log1 : HasDerivAt (fun y : ℝ ↦ Real.log (y + c)) (1 / (t + c)) t :=
      ((hasDerivAt_id t).add_const c).log htc.ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ (Real.log (Real.Gamma s₁ / Real.Gamma s₂) - c) +
        (s₂ - 1) * Real.log (y + c)) ((s₂ - 1) * (1 / (t + c))) t :=
      (hd_log1.const_mul (s₂ - 1)).const_add _
    have hd2 : HasDerivAt (fun y : ℝ ↦ (s₁ - 1) * Real.log y) ((s₁ - 1) * t⁻¹) t :=
      (Real.hasDerivAt_log ht.ne').const_mul (s₁ - 1)
    have hsub : HasDerivAt φ ((s₂ - 1) * (1 / (t + c)) - (s₁ - 1) * t⁻¹) t := hd1.sub hd2
    refine hsub.congr_deriv ?_
    simp only [φ']
    field_simp [ht.ne', htc.ne']
    ring
  have hφ_cont : ContinuousOn φ (Ioi 0) := fun t ht ↦
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hu₁₂ : u₁ < u₂ := hu₁.2.trans hu₂.1
  have hu₂₃ : u₂ < u₃ := hu₂.2.trans hu₃.1
  obtain ⟨v₁, hv₁, hφv₁⟩ := exists_hasDerivAt_eq_slope φ φ' hu₁₂
    (hφ_cont.mono fun t ht ↦ hu₁.1.trans_le ht.1)
    (fun t ht ↦ hφ_deriv t (hu₁.1.trans ht.1))
  obtain ⟨v₂, hv₂, hφv₂⟩ := exists_hasDerivAt_eq_slope φ φ' hu₂₃
    (hφ_cont.mono fun t ht ↦ (hu₁.1.trans_le hu₁₂.le).trans_le ht.1)
    (fun t ht ↦ hφ_deriv t ((hu₁.1.trans hu₁₂).trans ht.1))
  have hv₁_pos : 0 < v₁ := hu₁.1.trans hv₁.1
  have hv₂_pos : 0 < v₂ := hv₁_pos.trans (hv₁.2.trans hv₂.1)
  have h1 : 0 < φ' v₁ := by rw [hφv₁]; exact div_pos (by linarith) (sub_pos.mpr hu₁₂)
  have h2 : φ' v₂ < 0 := by rw [hφv₂]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hu₂₃)
  have hden1 : 0 < v₁ * (v₁ + c) := mul_pos hv₁_pos (by linarith)
  have hden2 : 0 < v₂ * (v₂ + c) := mul_pos hv₂_pos (by linarith)
  have hnum1 : 0 < (s₂ - s₁) * v₁ - (s₁ - 1) * c := (div_pos_iff_of_pos_right hden1).1 h1
  have hnum2 : (s₂ - s₁) * v₂ - (s₁ - 1) * c < 0 := by
    by_contra hge
    push Not at hge
    exact (div_nonneg hge hden2.le).not_gt h2
  nlinarith [hv₁.2.trans hv₂.1, hs]

private lemma regularizedGamma_add_eq_integral {s a x : ℝ} (hs : 0 < s) (ha : 0 < a) :
    regularizedGamma (s + a) x = ∫ y, regularizedGamma s (x - y) ∂gammaMeasure a 1 := by
  let μ := gammaMeasure s 1
  let ν := gammaMeasure a 1
  let _ := isProbabilityMeasure_gammaMeasure hs one_pos
  let _ := isProbabilityMeasure_gammaMeasure ha one_pos
  let _ := isProbabilityMeasure_gammaMeasure (add_pos hs ha) one_pos
  have hconv : (μ.prod ν).map (fun z : ℝ × ℝ ↦ z.1 + z.2) = gammaMeasure (s + a) 1 := by
    rw [← Measure.conv, gammaMeasure_conv_gammaMeasure hs ha one_pos]
  have hS : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ x} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hlhs : regularizedGamma (s + a) x =
      ((μ.prod ν) {z : ℝ × ℝ | z.1 + z.2 ≤ x}).toReal := by
    have hcdf : cdf (gammaMeasure (s + a) 1) x = regularizedGamma (s + a) x := by
      rw [cdf_gammaMeasure_eq (add_pos hs ha) one_pos, one_mul]
    rw [← hcdf, cdf_eq_real, ← hconv, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hprod : (μ.prod ν) {z : ℝ × ℝ | z.1 + z.2 ≤ x} =
      ∫⁻ y, ENNReal.ofReal (regularizedGamma s (x - y)) ∂ν := by
    rw [Measure.prod_apply_symm hS]
    refine lintegral_congr fun y ↦ ?_
    have hpre : (fun t ↦ (t, y)) ⁻¹' {z : ℝ × ℝ | z.1 + z.2 ≤ x} = Iic (x - y) := by
      ext t; simp [le_sub_iff_add_le]
    have hmeas : μ (Iic (x - y)) = ENNReal.ofReal (regularizedGamma s (x - y)) := by
      have hm := measureReal_Iic_gammaMeasure hs one_pos (x - y)
      rw [one_mul] at hm
      rw [← hm, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [hpre, hmeas]
  have hint : Integrable (fun y : ℝ ↦ regularizedGamma s (x - y)) ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (regularizedGamma_nonneg s (x - y))]
    exact regularizedGamma_le_one s (x - y)
  have hofReal : ∫⁻ y, ENNReal.ofReal (regularizedGamma s (x - y)) ∂ν =
      ENNReal.ofReal (∫ y, regularizedGamma s (x - y) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y ↦ regularizedGamma_nonneg s (x - y))).symm
  rw [hlhs, hprod, hofReal, ENNReal.toReal_ofReal
    (integral_nonneg fun y ↦ regularizedGamma_nonneg s (x - y))]

/-- **Furman–Zitikis Theorem (strict form)**: for fixed level $u \in (0, 1)$ and positive shift
$a > 0$, $s \mapsto P(s + a, P^{-1}(s, u))$ is strictly increasing on $(0, \infty)$. -/
theorem regularizedGamma_add_inverse_lt {s₁ s₂ a u : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (ha : 0 < a) (hu : u ∈ Ioo 0 1) :
    regularizedGamma (s₁ + a) (inverseRegularizedGamma s₁ u) <
      regularizedGamma (s₂ + a) (inverseRegularizedGamma s₂ u) := by
  have hs₂ : 0 < s₂ := hs₁.trans hs
  let x₁ := inverseRegularizedGamma s₁ u
  let x₂ := inverseRegularizedGamma s₂ u
  let ν := gammaMeasure a 1
  let _ := isProbabilityMeasure_gammaMeasure ha one_pos
  rw [regularizedGamma_add_eq_integral hs₁ ha, regularizedGamma_add_eq_integral hs₂ ha]
  let f₁ : ℝ → ℝ := fun y ↦ regularizedGamma s₁ (x₁ - y)
  let f₂ : ℝ → ℝ := fun y ↦ regularizedGamma s₂ (x₂ - y)
  have hint1 : Integrable f₁ ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (regularizedGamma_nonneg _ _)]
        exact regularizedGamma_le_one _ _)
  have hint2 : Integrable f₂ ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (regularizedGamma_nonneg _ _)]
        exact regularizedGamma_le_one _ _)
  have hae_le : ∀ᵐ y ∂ν, 0 ≤ f₂ y - f₁ y := by
    filter_upwards [ae_pos_gammaMeasure a 1] with y hy
    rcases le_or_gt x₁ y with hxy | hxy
    · simp only [f₁, regularizedGamma_eq_zero_of_nonpos_right s₁ (sub_nonpos.mpr hxy), sub_zero]
      exact regularizedGamma_nonneg _ _
    · have h0 : 0 ≤ x₁ - y := sub_nonneg.mpr hxy.le
      have hlt_x₁ : x₁ - y < x₁ := sub_lt_self x₁ hy
      have hlt := shifted_regularizedGamma_gt hs₁ hs hu h0 hlt_x₁
      have harg : x₁ - y + (x₂ - x₁) = x₂ - y := by ring
      rw [harg] at hlt
      exact sub_nonneg.mpr hlt.le
  have hsub_pos : 0 < ∫ y in Ioc 0 x₁, (f₂ y - f₁ y) ∂ν := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1).integrableOn).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have h0 : 0 ≤ x₁ - y := sub_nonneg.mpr hy.2
      have hlt_x₁ : x₁ - y < x₁ := sub_lt_self x₁ hy.1
      have hlt := shifted_regularizedGamma_gt hs₁ hs hu h0 hlt_x₁
      have harg : x₁ - y + (x₂ - x₁) = x₂ - y := by ring
      rw [harg] at hlt
      exact sub_nonneg.mpr hlt.le
    · have hmem : ∀ y ∈ Ioc 0 x₁, 0 < f₂ y - f₁ y := fun y hy ↦ by
        have hlt := shifted_regularizedGamma_gt hs₁ hs hu (sub_nonneg.mpr hy.2)
          (sub_lt_self x₁ hy.1)
        have harg : x₁ - y + (x₂ - x₁) = x₂ - y := by ring
        rw [harg] at hlt
        exact sub_pos.mpr hlt
      have hsup : Function.support (fun y ↦ f₂ y - f₁ y) ∩ Ioc 0 x₁ = Ioc 0 x₁ :=
        Set.ext fun y ↦ ⟨fun h ↦ h.2, fun hy ↦ ⟨(hmem y hy).ne', hy⟩⟩
      change 0 < ν (Function.support (fun y ↦ f₂ y - f₁ y) ∩ Ioc 0 x₁)
      rw [hsup]
      have hx₁_pos : 0 < x₁ := inverseRegularizedGamma_pos hs₁ hu
      have hreal : 0 < ν.real (Ioc 0 x₁) := by
        rw [measureReal_Ioc_gammaMeasure ha one_pos hx₁_pos.le, one_mul, mul_zero,
          regularizedGamma_eq_zero_of_nonpos_right a le_rfl, sub_zero]
        exact regularizedGamma_pos ha hx₁_pos
      exact (ENNReal.toReal_pos_iff.mp hreal).1
  have hle_tot : ∫ y in Ioc 0 x₁, (f₂ y - f₁ y) ∂ν ≤ ∫ y, (f₂ y - f₁ y) ∂ν :=
    setIntegral_le_integral (hint2.sub hint1) hae_le
  rw [integral_sub hint2 hint1] at hle_tot
  linarith

/-- **Furman–Zitikis Theorem (non-strict form)**: for $0 < s_1 \le s_2$, $a \ge 0$, and
$u \in (0, 1)$, $P(s_1 + a, P^{-1}(s_1, u)) \le P(s_2 + a, P^{-1}(s_2, u))$. -/
theorem regularizedGamma_add_inverse_le {s₁ s₂ a u : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (ha : 0 ≤ a) (hu : u ∈ Ioo 0 1) :
    regularizedGamma (s₁ + a) (inverseRegularizedGamma s₁ u) ≤
      regularizedGamma (s₂ + a) (inverseRegularizedGamma s₂ u) := by
  rcases eq_or_lt_of_le hs with rfl | hslt
  · exact le_rfl
  rcases eq_or_lt_of_le ha with rfl | halt
  · simp only [add_zero, regularizedGamma_inverseRegularizedGamma hs₁ hu,
      regularizedGamma_inverseRegularizedGamma (hs₁.trans hslt) hu, le_rfl]
  exact (regularizedGamma_add_inverse_lt hs₁ hslt halt hu).le

/-- Upper-tail Furman–Zitikis Theorem (strict form): for fixed $u \in (0, 1)$ and $a > 0$,
$s \mapsto Q(s + a, P^{-1}(s, u))$ is strictly decreasing on $(0, \infty)$. -/
theorem regularizedUpperGamma_add_inverse_lt {s₁ s₂ a u : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (ha : 0 < a) (hu : u ∈ Ioo 0 1) :
    regularizedUpperGamma (s₂ + a) (inverseRegularizedGamma s₂ u) <
      regularizedUpperGamma (s₁ + a) (inverseRegularizedGamma s₁ u) := by
  rw [regularizedUpperGamma_eq_one_sub (by linarith : 0 < s₂ + a),
    regularizedUpperGamma_eq_one_sub (add_pos hs₁ ha)]
  linarith [regularizedGamma_add_inverse_lt hs₁ hs ha hu]

/-- Upper-tail Furman–Zitikis Theorem (non-strict form): for $0 < s_1 \le s_2$, $a \ge 0$, and
$u \in (0, 1)$, $Q(s_2 + a, P^{-1}(s_2, u)) \le Q(s_1 + a, P^{-1}(s_1, u))$. -/
theorem regularizedUpperGamma_add_inverse_le {s₁ s₂ a u : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (ha : 0 ≤ a) (hu : u ∈ Ioo 0 1) :
    regularizedUpperGamma (s₂ + a) (inverseRegularizedGamma s₂ u) ≤
      regularizedUpperGamma (s₁ + a) (inverseRegularizedGamma s₁ u) := by
  rw [regularizedUpperGamma_eq_one_sub (by linarith : 0 < s₂ + a),
    regularizedUpperGamma_eq_one_sub (by linarith : 0 < s₁ + a)]
  linarith [regularizedGamma_add_inverse_le hs₁ hs ha hu]

/-! ### Boundary and explicit exponential witness -/

/-- At zero shift $a = 0$, $P(s + 0, P^{-1}(s, u)) = u$ is constant for $s > 0$ and
$u \in (0, 1)$. -/
theorem regularizedGamma_add_zero_inverse {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo 0 1) :
    regularizedGamma (s + 0) (inverseRegularizedGamma s u) = u := by
  rw [add_zero, regularizedGamma_inverseRegularizedGamma hs hu]

/-- Concrete witness at $s_1 = 1$, $s_2 = 2$, $a = 1$: $P^{-1}(1, u) = -\log(1 - u)$ and
$P(2, -\log(1 - u)) < P(3, P^{-1}(2, u))$. -/
theorem regularizedGamma_inverse_exponential_witness {u : ℝ} (hu : u ∈ Ioo 0 1) :
    inverseRegularizedGamma 1 u = -Real.log (1 - u) ∧
      regularizedGamma 2 (-Real.log (1 - u)) <
        regularizedGamma 3 (inverseRegularizedGamma 2 u) := by
  refine ⟨inverseRegularizedGamma_one hu, ?_⟩
  have h := regularizedGamma_add_inverse_lt (s₁ := 1) (s₂ := 2) (a := 1) one_pos one_lt_two
    one_pos hu
  rwa [inverseRegularizedGamma_one hu, show (1 : ℝ) + 1 = 2 by norm_num,
    show (2 : ℝ) + 1 = 3 by norm_num] at h

end Real

namespace ProbabilityTheory

/-! ### Noncentral chi-squared detection power ordering -/

/-- Shifted central chi-squared CDF ordering at central chi-squared quantile thresholds:
for $0 < k_1 \le k_2$, $a \ge 0$, and $u \in (0, 1)$,
$F_{\chi^2_{k_1 + a}}((\chi^2_{k_1})^{-1}(u)) \le F_{\chi^2_{k_2 + a}}((\chi^2_{k_2})^{-1}(u))$. -/
theorem cdf_chiSquared_add_quantile_le {k₁ k₂ a u : ℝ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (ha : 0 ≤ a) (hu : u ∈ Ioo 0 1) :
    cdf (chiSquaredMeasure (k₁ + a)) ((chiSquaredMeasure k₁).quantile u) ≤
      cdf (chiSquaredMeasure (k₂ + a)) ((chiSquaredMeasure k₂).quantile u) := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  rw [quantile_chiSquaredMeasure hk₁.le hu, quantile_chiSquaredMeasure hk₂.le hu,
    cdf_chiSquaredMeasure_eq (by linarith), cdf_chiSquaredMeasure_eq (by linarith),
    mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero,
    add_div, add_div]
  exact Real.regularizedGamma_add_inverse_le (half_pos hk₁) (by linarith) (by positivity) hu

private lemma hasSum_cdf_noncentral_quantile {k : ℝ} (hk : 0 < k) (l : ℝ≥0) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ n / n.factorial) *
        TauCeti.regularizedGamma (k / 2 + n) (TauCeti.inverseRegularizedGamma (k / 2) u))
      (cdf (noncentralChiSquaredMeasure k l) ((chiSquaredMeasure k).quantile u)) := by
  have hsum := hasSum_cdf_noncentralChiSquaredMeasure hk.le l ((chiSquaredMeasure k).quantile u)
  refine hsum.congr_fun fun n ↦ ?_
  rw [cdf_chiSquaredMeasure_eq (by positivity), quantile_chiSquaredMeasure hk.le hu,
    mul_div_cancel_left₀ _ two_ne_zero, show (k + 2 * (n : ℝ)) / 2 = k / 2 + n by ring]

/-- **Furman–Zitikis Corollary 3.1 (CDF form)**: at any interior central chi-squared quantile
threshold $u \in (0, 1)$, the noncentral chi-squared CDF
$k \mapsto F_{\chi^2_k(\lambda)}((\chi^2_k)^{-1}(u))$ is increasing in degrees of freedom
$k \in (0, \infty)$ for every $\lambda \ge 0$. -/
theorem cdf_noncentralChiSquared_quantile_le {k₁ k₂ u : ℝ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (l : ℝ≥0) (hu : u ∈ Ioo 0 1) :
    cdf (noncentralChiSquaredMeasure k₁ l) ((chiSquaredMeasure k₁).quantile u) ≤
      cdf (noncentralChiSquaredMeasure k₂ l) ((chiSquaredMeasure k₂).quantile u) := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  have h1 := hasSum_cdf_noncentral_quantile hk₁ l hu
  have h2 := hasSum_cdf_noncentral_quantile hk₂ l hu
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  refine h1.summable.tsum_le_tsum (fun n ↦ ?_) h2.summable
  have hw : 0 ≤ Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ n / (n.factorial : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hw
  exact Real.regularizedGamma_add_inverse_le (half_pos hk₁) (by linarith) (Nat.cast_nonneg n) hu

/-- **Furman–Zitikis Corollary 3.1 (power antitone form)**: for any fixed false alarm level
$P_F \in (0, 1)$ and noncentrality $\lambda \ge 0$, the right-tail detection probability
$1 - F_{\chi^2_k(\lambda)}((\chi^2_k)^{-1}(1 - P_F))$ is antitone in $k \in (0, \infty)$. -/
theorem tail_noncentralChiSquared_quantile_antitone {k₁ k₂ pf : ℝ} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (l : ℝ≥0) (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    1 - cdf (noncentralChiSquaredMeasure k₂ l) ((chiSquaredMeasure k₂).quantile (1 - pf)) ≤
      1 - cdf (noncentralChiSquaredMeasure k₁ l) ((chiSquaredMeasure k₁).quantile (1 - pf)) :=
  sub_le_sub_left (cdf_noncentralChiSquared_quantile_le hk₁ hk l ⟨sub_pos.mpr hpf1,
    sub_lt_self 1 hpf0⟩) 1

/-- Strict decrease of noncentral chi-squared detection power in degrees of freedom $k$ when
$0 < k_1 < k_2$, $\lambda > 0$, and $P_F \in (0, 1)$. -/
theorem tail_noncentralChiSquared_quantile_strictAnti {k₁ k₂ pf : ℝ} (hk₁ : 0 < k₁)
    (hk : k₁ < k₂) {l : ℝ≥0} (hl : 0 < l) (hpf0 : 0 < pf) (hpf1 : pf < 1) :
    1 - cdf (noncentralChiSquaredMeasure k₂ l) ((chiSquaredMeasure k₂).quantile (1 - pf)) <
      1 - cdf (noncentralChiSquaredMeasure k₁ l) ((chiSquaredMeasure k₁).quantile (1 - pf)) := by
  have hk₂ : 0 < k₂ := hk₁.trans hk
  have hu : 1 - pf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hpf1, sub_lt_self 1 hpf0⟩
  let f₁ : ℕ → ℝ := fun n ↦
    (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ n / n.factorial) *
      TauCeti.regularizedGamma (k₁ / 2 + n) (TauCeti.inverseRegularizedGamma (k₁ / 2) (1 - pf))
  let f₂ : ℕ → ℝ := fun n ↦
    (Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ n / n.factorial) *
      TauCeti.regularizedGamma (k₂ / 2 + n) (TauCeti.inverseRegularizedGamma (k₂ / 2) (1 - pf))
  have h1 := hasSum_cdf_noncentral_quantile hk₁ l hu
  have h2 := hasSum_cdf_noncentral_quantile hk₂ l hu
  have hle : ∀ n : ℕ, f₁ n ≤ f₂ n := fun n ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.regularizedGamma_add_inverse_le (half_pos hk₁) (by linarith)
      (Nat.cast_nonneg n) hu
  have hlt1 : f₁ 1 < f₂ 1 := by
    have h1pos : (0 : ℝ) < (1 : ℕ) := Nat.cast_pos.mpr Nat.one_pos
    refine mul_lt_mul_of_pos_left ?_ ?_
    · exact Real.regularizedGamma_add_inverse_lt (half_pos hk₁) (by linarith) h1pos hu
    · have hlpos : (0 : ℝ) < (l : ℝ) := hl
      positivity
  have hcdf_lt : cdf (noncentralChiSquaredMeasure k₁ l) ((chiSquaredMeasure k₁).quantile (1 - pf)) <
      cdf (noncentralChiSquaredMeasure k₂ l) ((chiSquaredMeasure k₂).quantile (1 - pf)) := by
    rw [← h1.tsum_eq, ← h2.tsum_eq]
    exact h1.summable.tsum_lt_tsum hle hlt1 h2.summable
  linarith

/-- Monotonicity of noncentral chi-squared detection power in noncentrality $\lambda \ge 0$
for any fixed degree $k \ge 0$ and threshold $P_F \in \mathbb{R}$. -/
theorem tail_noncentralChiSquared_quantile_mono_param {k : ℝ} (pf : ℝ) (hk : 0 ≤ k)
    {l₁ l₂ : ℝ≥0} (hl : l₁ ≤ l₂) :
    1 - cdf (noncentralChiSquaredMeasure k l₁) ((chiSquaredMeasure k).quantile (1 - pf)) ≤
      1 - cdf (noncentralChiSquaredMeasure k l₂) ((chiSquaredMeasure k).quantile (1 - pf)) :=
  sub_le_sub_left (cdf_noncentralChiSquaredMeasure_le hk le_rfl hl _) 1

end ProbabilityTheory
