module

public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Probability.Cdf.Density
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Log-Concave Cumulative Distribution Functions and Reverse Hazard Rates

This module develops the structural theory of real probability laws on $(0, \infty)$ whose
cumulative distribution functions $F(x) = \mathrm{cdf}\ \mu\ x$ are log-concave in the sense of
`TauCeti.LogConcave` (`fun x ↦ ENNReal.ofReal (cdf μ x)`), including support-threshold properties,
positivity of continuous densities on the active support, antitonicity and boundary divergence of
the reverse hazard rate $f(x) / F(x)$, and concrete log-concavity proofs for the exponential and
log-normal families.

## Main definitions

* `ProbabilityTheory.cdfPosThreshold`: the lower support endpoint
  $c = \inf \{x \in \mathbb{R} \mid 0 < \mathrm{cdf}\ \mu\ x\}$ of a real probability measure $\mu$.

## Main results

* **Support & reverse-hazard monotonicity**: `ProbabilityTheory.cdfPosThreshold_nonneg`,
  `ProbabilityTheory.cdfPosThreshold_lt`, `ProbabilityTheory.cdf_pos_of_gt_cdfPosThreshold`,
  `ProbabilityTheory.cdf_eq_zero_of_lt_cdfPosThreshold`,
  `ProbabilityTheory.cdf_cdfPosThreshold_eq_zero`, `ProbabilityTheory.concaveOn_log_cdf`,
  `ProbabilityTheory.antitoneOn_pdf_div_cdf_of_cdf_lt_one`,
  `ProbabilityTheory.antitoneOn_pdf_div_cdf`, `ProbabilityTheory.pdf_pos_of_gt_of_cdf_lt_one`,
  `ProbabilityTheory.tendsto_pdf_div_cdf_nhdsGT`.
* **Concrete log-concave CDF families**:
  `ProbabilityTheory.cdf_expMeasure_eq'`, `ProbabilityTheory.cdf_expMeasure_zero`,
  `ProbabilityTheory.cdfPosThreshold_expMeasure`,
  `ProbabilityTheory.continuousOn_exponentialPDFReal`,
  `ProbabilityTheory.expMeasure_eq_withDensity_ite`,
  `ProbabilityTheory.logConcave_cdf_expMeasure`, `ProbabilityTheory.cdf_logNormalMeasure_zero`,
  `ProbabilityTheory.cdfPosThreshold_logNormalMeasure`,
  `ProbabilityTheory.continuousOn_logNormalPDFReal`,
  `ProbabilityTheory.logConcave_cdf_logNormalMeasure`.

## References

* Yanlin Qu, Ravi Kant, Yan Chen, Brendan Kitts, San Gultekin, et al., *Double Distributionally
  Robust Bid Shading for First Price Auctions*, arXiv:2410.14864 (2024) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Support and reverse-hazard monotonicity of log-concave CDFs -/

/-- The lower support threshold $c = \inf \{x \in \mathbb{R} \mid 0 < \mathrm{cdf}\ \mu\ x\}$ of
a probability measure $\mu$ on $\mathbb{R}$. -/
@[expose] noncomputable def cdfPosThreshold (μ : Measure ℝ) : ℝ :=
  sInf {x : ℝ | 0 < cdf μ x}

/-- Defining formula for `ProbabilityTheory.cdfPosThreshold`. -/
theorem cdfPosThreshold_def (μ : Measure ℝ) :
    cdfPosThreshold μ = sInf {x : ℝ | 0 < cdf μ x} := rfl

private lemma nonempty_setOf_cdf_pos (μ : Measure ℝ) :
    {x : ℝ | 0 < cdf μ x}.Nonempty := by
  obtain ⟨x, hx⟩ := Measure.nonempty_setOf_le_cdf μ (t := 1 / 2) (by norm_num)
  rw [Set.mem_ofPred_eq] at hx
  exact ⟨x, lt_of_lt_of_le (by norm_num) hx⟩

private lemma zero_le_of_mem_setOf_cdf_pos {μ : Measure ℝ} (hF0 : cdf μ 0 = 0)
    {x : ℝ} (hx : x ∈ {y : ℝ | 0 < cdf μ y}) : 0 ≤ x := by
  by_contra! hx0
  have hle : cdf μ x ≤ cdf μ 0 := monotone_cdf μ hx0.le
  linarith [Set.mem_ofPred_eq.mp hx]

private lemma bddBelow_setOf_cdf_pos (μ : Measure ℝ) (hF0 : cdf μ 0 = 0) :
    BddBelow {x : ℝ | 0 < cdf μ x} :=
  ⟨0, fun _ hx ↦ zero_le_of_mem_setOf_cdf_pos hF0 hx⟩

private lemma continuous_cdf_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Continuous (cdf μ) := by
  have : NullSingletonClass μ := by rw [hμ]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms μ

/-- If $\mathrm{cdf}\ \mu\ 0 = 0$, the positivity threshold `cdfPosThreshold μ` is nonnegative. -/
theorem cdfPosThreshold_nonneg {μ : Measure ℝ} (hF0 : cdf μ 0 = 0) :
    0 ≤ cdfPosThreshold μ :=
  le_csInf (nonempty_setOf_cdf_pos μ) fun _ hx ↦ zero_le_of_mem_setOf_cdf_pos hF0 hx

/-- For an absolutely continuous law with $\mathrm{cdf}\ \mu\ 0 = 0$ and
$\mathrm{cdf}\ \mu\ x > 0$, `cdfPosThreshold μ` lies strictly below $x$. -/
theorem cdfPosThreshold_lt {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hF0 : cdf μ 0 = 0)
    {x : ℝ} (hF_pos : 0 < cdf μ x) :
    cdfPosThreshold μ < x := by
  have hcont : ContinuousAt (cdf μ) x := (continuous_cdf_of_eq_withDensity hμ).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (cdf μ x) hF_pos
  have hy_mem : x - δ / 2 ∈ {y : ℝ | 0 < cdf μ y} := by
    have hdist : dist (x - δ / 2) x < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have hlt := (abs_lt.mp (Real.dist_eq _ _ ▸ hball hdist)).1
    exact Set.mem_ofPred_eq.mpr (by linarith)
  exact (csInf_le (bddBelow_setOf_cdf_pos μ hF0) hy_mem).trans_lt (by linarith)

/-- Strictly above `cdfPosThreshold μ`, the cumulative distribution function is strictly
positive. -/
theorem cdf_pos_of_gt_cdfPosThreshold {μ : Measure ℝ}
    {x : ℝ} (hx : cdfPosThreshold μ < x) : 0 < cdf μ x := by
  obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt (nonempty_setOf_cdf_pos μ) hx
  exact (Set.mem_ofPred_eq.mp hy).trans_le (monotone_cdf μ hyx.le)

/-- Strictly below `cdfPosThreshold μ`, the cumulative distribution function vanishes. -/
theorem cdf_eq_zero_of_lt_cdfPosThreshold {μ : Measure ℝ}
    (hF0 : cdf μ 0 = 0) {x : ℝ} (hx : x < cdfPosThreshold μ) : cdf μ x = 0 := by
  have hnot : ¬ (0 < cdf μ x) := fun h ↦
    hx.not_ge (csInf_le (bddBelow_setOf_cdf_pos μ hF0) (Set.mem_ofPred_eq.mpr h))
  exact le_antisymm (not_lt.mp hnot) (cdf_nonneg μ x)

/-- At `cdfPosThreshold μ`, an absolutely continuous law with $\mathrm{cdf}\ \mu\ 0 = 0$ has
cumulative mass zero. -/
theorem cdf_cdfPosThreshold_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hF0 : cdf μ 0 = 0) :
    cdf μ (cdfPosThreshold μ) = 0 := by
  set c := cdfPosThreshold μ
  have hcont := continuous_cdf_of_eq_withDensity hμ
  have htend : Tendsto (fun n : ℕ ↦ c - (1 : ℝ) / (n + 1)) atTop (𝓝 c) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  have hzero : ∀ n : ℕ, cdf μ (c - (1 : ℝ) / (n + 1)) = 0 := fun n ↦
    cdf_eq_zero_of_lt_cdfPosThreshold hF0 (by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity])
  have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (cdf μ c)) :=
    (hcont.continuousAt.tendsto.comp htend).congr fun n ↦ hzero n
  exact (tendsto_const_nhds_iff.mp hlim).symm

/-- If $x \mapsto \mathrm{ENNReal.ofReal}(\mathrm{cdf}\ \mu\ x)$ is log-concave, then
$\log \circ \mathrm{cdf}\ \mu$ is concave on $(c, \infty)$. -/
theorem concaveOn_log_cdf {μ : Measure ℝ}
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) :
    ConcaveOn ℝ (Set.Ioi (cdfPosThreshold μ)) (Real.log ∘ cdf μ) := by
  rw [TauCeti.logConcave_def] at hF_lc
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx_pos : 0 < cdf μ x := cdf_pos_of_gt_cdfPosThreshold hx
  have hy_pos : 0 < cdf μ y := cdf_pos_of_gt_cdfPosThreshold hy
  have hxy_mem : a • x + b • y ∈ Set.Ioi (cdfPosThreshold μ) := convex_Ioi _ hx hy ha hb hab
  have hxy_pos : 0 < cdf μ (a • x + b • y) := cdf_pos_of_gt_cdfPosThreshold hxy_mem
  have hlc := @hF_lc x y a b ha hb hab
  have hpow :
      ENNReal.ofReal (cdf μ x) ^ a * ENNReal.ofReal (cdf μ y) ^ b =
        ENNReal.ofReal (Real.exp (a * Real.log (cdf μ x) + b * Real.log (cdf μ y))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hx_pos.le ha, ENNReal.ofReal_rpow_of_nonneg hy_pos.le hb,
      Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hy_pos,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm (Real.log _),
      mul_comm (Real.log _)]
  rw [hpow, ENNReal.ofReal_le_ofReal_iff hxy_pos.le] at hlc
  have hlog := Real.log_le_log (Real.exp_pos _) hlc
  simpa only [Real.log_exp, Function.comp_apply, smul_eq_mul] using hlog

private lemma hasDerivAt_cdf_posPart {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf μ) (max (f x) 0) x := by
  let f_pos : ℝ → ℝ := fun t ↦ max (f t) 0
  have hμ' : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f_pos t)) := by
    rw [hμ]
    congr 1
    funext t
    rcases le_total (f t) 0 with ht | ht
    · simp [f_pos, max_eq_right ht, ENNReal.ofReal_of_nonpos ht]
    · simp [f_pos, max_eq_left ht]
  have hf_pos_meas : AEMeasurable f_pos := hf_meas.sup aemeasurable_const
  have hf_pos_nn : 0 ≤ᵐ[volume] f_pos := ae_of_all _ fun t ↦ le_max_right _ _
  have hf_pos_cont : ContinuousAt f_pos x :=
    ((hf_cont.sup continuousOn_const).continuousAt (Ioi_mem_nhds hx))
  exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ' hf_pos_meas hf_pos_nn hf_pos_cont

private lemma hasDerivAt_log_cdf_posPart {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hF0 : cdf μ 0 = 0)
    {x : ℝ} (hx : cdfPosThreshold μ < x) :
    HasDerivAt (Real.log ∘ cdf μ) (max (f x) 0 / cdf μ x) x := by
  have hx0 : 0 < x := (cdfPosThreshold_nonneg hF0).trans_lt hx
  have hcdf_pos : 0 < cdf μ x := cdf_pos_of_gt_cdfPosThreshold hx
  exact (hasDerivAt_cdf_posPart hμ hf_meas hf_cont hx0).log hcdf_pos.ne'

/-- On the active support $\{x > c \mid \mathrm{cdf}\ \mu\ x < 1\}$, the density $f(x)$ is
strictly positive. -/
theorem pdf_pos_of_gt_of_cdf_lt_one {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {x : ℝ} (hx : cdfPosThreshold μ < x) (hx1 : cdf μ x < 1) : 0 < f x := by
  by_contra! hfx
  have hconc := concaveOn_log_cdf hF_lc
  have hdx := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 hx
  have hfx0 : max (f x) 0 = 0 := max_eq_right hfx
  have hflat : ∀ y ≥ x, cdf μ y = cdf μ x := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hxy
    · rfl
    have hyc : cdfPosThreshold μ < y := hx.trans hxy
    have hdy := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 hyc
    have hle : max (f y) 0 / cdf μ y ≤ max (f x) 0 / cdf μ x :=
      (hconc.le_slope_of_hasDerivAt hx hyc hxy hdy).trans
        (hconc.slope_le_of_hasDerivAt hx hyc hxy hdx)
    rw [hfx0, zero_div] at hle
    have hnn : 0 ≤ᵐ[volume] fun t ↦ max (f t) 0 := ae_of_all _ fun t ↦ le_max_right _ _
    have hμ' : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (max (f t) 0)) := by
      rw [hμ]
      congr 1
      funext t
      rcases le_total (f t) 0 with ht | ht
      · simp [max_eq_right ht, ENNReal.ofReal_of_nonpos ht]
      · simp [max_eq_left ht]
    have hinc := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ'
      (hf_meas.sup aemeasurable_const) hnn x y
    have hint0 : ∫ t in x..y, max (f t) 0 = 0 := by
      rw [intervalIntegral.integral_of_le hxy.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have htc : cdfPosThreshold μ < t := hx.trans ht.1
      have hdt := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 htc
      have hlet := (hconc.le_slope_of_hasDerivAt hx htc ht.1 hdt).trans
        (hconc.slope_le_of_hasDerivAt hx htc ht.1 hdx)
      rw [hfx0, zero_div] at hlet
      have hdiv0 : max (f t) 0 / cdf μ t = 0 := le_antisymm hlet
        (div_nonneg (le_max_right _ _) (cdf_pos_of_gt_cdfPosThreshold htc).le)
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (cdf_pos_of_gt_cdfPosThreshold htc).ne'
    linarith
  have hlim : Tendsto (cdf μ) atTop (𝓝 (cdf μ x)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨x, fun y hy ↦ (hflat y hy).symm⟩)
  have hone : cdf μ x = 1 := tendsto_nhds_unique hlim (tendsto_cdf_atTop μ)
  linarith

private lemma hasDerivAt_cdf_of_gt_of_cdf_lt_one {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0)
    {x : ℝ} (hx : cdfPosThreshold μ < x) (hx1 : cdf μ x < 1) :
    HasDerivAt (cdf μ) (f x) x := by
  have hx0 : 0 < x := (cdfPosThreshold_nonneg hF0).trans_lt hx
  have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx hx1
  simpa [max_eq_left hfx.le] using hasDerivAt_cdf_posPart hμ hf_meas hf_cont hx0

/-- Reverse-hazard antitonicity on the locus $\{x > c \mid \mathrm{cdf}\ \mu\ x < 1\}$ without
requiring global nonnegativity of $f$. -/
theorem antitoneOn_pdf_div_cdf_of_cdf_lt_one {μ : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0) :
    AntitoneOn (fun x ↦ f x / cdf μ x) {x : ℝ | cdfPosThreshold μ < x ∧ cdf μ x < 1} := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  have hconc := concaveOn_log_cdf hF_lc
  have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx.1 hx.2
  have hfy : 0 < f y := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hy.1 hy.2
  have hdx := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 hx.1
  have hdy := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 hy.1
  rw [max_eq_left hfx.le] at hdx
  rw [max_eq_left hfy.le] at hdy
  exact (hconc.le_slope_of_hasDerivAt hx.1 hy.1 hlt hdy).trans
    (hconc.slope_le_of_hasDerivAt hx.1 hy.1 hlt hdx)

/-- **Reverse-hazard antitonicity of log-concave CDFs**: for a nonnegative density $f$ on
$(0, \infty)$ whose CDF is log-concave, $x \mapsto f(x) / \mathrm{cdf}\ \mu\ x$ is antitone on
$(c, \infty)$. -/
theorem antitoneOn_pdf_div_cdf {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0) :
    AntitoneOn (fun x ↦ f x / cdf μ x) (Set.Ioi (cdfPosThreshold μ)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  have hconc := concaveOn_log_cdf hF_lc
  have hx0 : 0 < x := (cdfPosThreshold_nonneg hF0).trans_lt hx
  have hy0 : 0 < y := (cdfPosThreshold_nonneg hF0).trans_lt hy
  have hdx := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 hx
  have hdy := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 hy
  rw [max_eq_left (hf_nn x hx0)] at hdx
  rw [max_eq_left (hf_nn y hy0)] at hdy
  exact (hconc.le_slope_of_hasDerivAt hx hy hlt hdy).trans
    (hconc.slope_le_of_hasDerivAt hx hy hlt hdx)

/-- As $x \to c^+$ from the right of the lower support threshold $c$, the reverse hazard rate
$f(x) / \mathrm{cdf}\ \mu\ x$ diverges to $+\infty$. -/
theorem tendsto_pdf_div_cdf_nhdsGT {μ : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (hf_meas : AEMeasurable f)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf μ x))) (hF0 : cdf μ 0 = 0) :
    Filter.Tendsto (fun x ↦ f x / cdf μ x) (𝓝[>] (cdfPosThreshold μ)) Filter.atTop := by
  set c := cdfPosThreshold μ
  have hcont := continuous_cdf_of_eq_withDensity hμ
  have hcont_c : ContinuousAt (cdf μ) c := hcont.continuousAt
  have hfc0 : cdf μ c = 0 := cdf_cdfPosThreshold_eq_zero hμ hF0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_c (1 / 2) (by norm_num)
  set x₁ := c + δ / 2
  have hx₁_def : x₁ = c + δ / 2 := rfl
  have hcx₁ : c < x₁ := by linarith [hδ, hx₁_def]
  have hx₁_lt : cdf μ x₁ < 1 := by
    have hdist : dist x₁ c < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hδ, hx₁_def])]
      linarith [hδ, hx₁_def]
    have hlt := (abs_lt.mp (Real.dist_eq _ _ ▸ hball hdist)).2
    linarith
  have hconc := concaveOn_log_cdf hF_lc
  have hlog_bot : Tendsto (fun x ↦ Real.log (cdf μ x)) (𝓝[>] c) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ cdf_pos_of_gt_cdfPosThreshold hx⟩
    have h := hcont_c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi c))
    rwa [hfc0] at h
  have hslope_top :
      Tendsto (fun x ↦ (Real.log (cdf μ x₁) - Real.log (cdf μ x)) / (x₁ - x))
        (𝓝[>] c) atTop := by
    have hnum : Tendsto (fun x ↦ Real.log (cdf μ x₁) - Real.log (cdf μ x)) (𝓝[>] c) atTop := by
      have hneg : Tendsto (fun x ↦ -Real.log (cdf μ x)) (𝓝[>] c) atTop :=
        tendsto_neg_atBot_atTop.comp hlog_bot
      simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hneg
    have hden : Tendsto (fun x ↦ (x₁ - x)⁻¹) (𝓝[>] c) (𝓝 (x₁ - c)⁻¹) :=
      ((continuousAt_const.sub continuousAt_id).inv₀
        (sub_pos.mpr hcx₁).ne').tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun x ↦ (Real.log (cdf μ x₁) - Real.log (cdf μ x)) * (x₁ - x)⁻¹)
        (𝓝[>] c) atTop :=
      hnum.atTop_mul_pos (inv_pos.mpr (sub_pos.mpr hcx₁)) hden
    simpa only [div_eq_mul_inv] using hmul
  refine tendsto_atTop_mono' _ ?_ hslope_top
  filter_upwards [Ioo_mem_nhdsGT hcx₁] with x hx
  have hx_lt1 : cdf μ x < 1 := (monotone_cdf μ hx.2.le).trans_lt hx₁_lt
  have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hμ hf_meas hf_cont hF_lc hF0 hx.1 hx_lt1
  have hdx := hasDerivAt_log_cdf_posPart hμ hf_meas hf_cont hF0 hx.1
  rw [max_eq_left hfx.le] at hdx
  simpa [slope_def_field] using hconc.slope_le_of_hasDerivAt hx.1 hcx₁ hx.2 hdx

/-! ### Concrete non-degenerate log-concave CDF families -/

/-- Closed-form CDF of the positive-rate exponential law using the strict-positivity cutoff
`0 < x`. (Mathlib's `ProbabilityTheory.cdf_expMeasure_eq` uses `0 ≤ x`.) -/
theorem cdf_expMeasure_eq' {r x : ℝ} (hr : 0 < r) :
    cdf (expMeasure r) x = if 0 < x then 1 - Real.exp (-r * x) else 0 := by
  rw [cdf_expMeasure_eq hr x]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, ite_eq_left hx.le, neg_mul]
  · rw [ite_eq_right hx]
    rcases eq_or_lt_of_le (not_lt.mp hx) with rfl | hx0
    · simp
    · rw [ite_eq_right hx0.not_ge]

/-- For a positive rate $r > 0$, the exponential cumulative distribution function vanishes at $0$.
(At $r \le 0$, `expMeasure r = 0` and `cdf 0 0 = 1`.) -/
theorem cdf_expMeasure_zero {r : ℝ} (hr : 0 < r) : cdf (expMeasure r) 0 = 0 := by
  rw [cdf_expMeasure_eq' hr]
  simp

/-- For every positive rate $r > 0$, the positivity threshold of `expMeasure r` is $0$. -/
@[simp, grind =]
theorem cdfPosThreshold_expMeasure {r : ℝ} (hr : 0 < r) :
    cdfPosThreshold (expMeasure r) = 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine le_antisymm ?_ (cdfPosThreshold_nonneg (cdf_expMeasure_zero hr))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hpos : 0 < cdf (expMeasure r) ε := by
    rw [cdf_expMeasure_eq' hr, ite_eq_left hε, sub_pos, Real.exp_lt_one_iff]
    nlinarith
  exact csInf_le (bddBelow_setOf_cdf_pos _ (cdf_expMeasure_zero hr)) (Set.mem_ofPred_eq.mpr hpos)

/-- The positive-half-line exponential density $x \mapsto \mathbf{1}_{0 < x}\,r e^{-r x}$ is
continuous on $(0, \infty)$. -/
theorem continuousOn_exponentialPDFReal (r : ℝ) :
    ContinuousOn (fun x ↦ if 0 < x then r * Real.exp (-r * x) else 0) (Set.Ioi 0) :=
  (by fun_prop : Continuous fun x : ℝ ↦ r * Real.exp (-r * x)).continuousOn.congr
    fun _ (hx : 0 < _) ↦ ite_eq_left hx

/-- Density presentation of `expMeasure r` matching the strict-positivity cutoff `0 < x`. -/
theorem expMeasure_eq_withDensity_ite (r : ℝ) :
    expMeasure r =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then r * Real.exp (-r * x) else 0)) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hsing : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl, Real.volume_singleton]
  filter_upwards [hsing] with x (hx : x ≠ 0)
  rw [exponentialPDF_eq]
  rcases lt_or_gt_of_ne hx with hx0 | hx0
  · simp [hx0.not_ge, hx0.not_gt]
  · simp [hx0.le, hx0, neg_mul]

private lemma logConcave_of_concaveOn_Ioi {F : ℝ → ℝ} (hF_nn : ∀ x, 0 ≤ F x)
    (hF_zero : ∀ x ≤ 0, F x = 0) (hF_pos : ∀ x > 0, 0 < F x)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ Real.log (F x))) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (F x)) := by
  rw [TauCeti.logConcave_def]
  intro x y a b ha hb hab
  rcases le_or_gt x 0 with hx | hx
  · rw [hF_zero x hx, ENNReal.ofReal_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · rw [ENNReal.zero_rpow_of_pos ha_pos, zero_mul]
      exact bot_le
  rcases le_or_gt y 0 with hy | hy
  · rw [hF_zero y hy, ENNReal.ofReal_zero]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · rw [ENNReal.zero_rpow_of_pos hb_pos, mul_zero]
      exact bot_le
  have hxy : 0 < a * x + b * y := convex_Ioi (0 : ℝ) hx hy ha hb hab
  have hFx := hF_pos x hx
  have hFy := hF_pos y hy
  have hFxy := hF_pos (a * x + b * y) hxy
  have hineq := hconc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hineq
  have hexp := Real.exp_le_exp.mpr hineq
  rw [Real.exp_add, mul_comm a, mul_comm b, Real.exp_mul, Real.exp_mul, Real.exp_log hFx,
    Real.exp_log hFy, Real.exp_log hFxy] at hexp
  rw [ENNReal.ofReal_rpow_of_nonneg (hF_nn x) ha, ENNReal.ofReal_rpow_of_nonneg (hF_nn y) hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hF_nn x) a)]
  exact ENNReal.ofReal_le_ofReal hexp

/-- **Log-concavity of the exponential CDF**: for every positive rate $r > 0$,
$x \mapsto \mathrm{ENNReal.ofReal}(\mathrm{cdf}\ (\mathrm{expMeasure}\ r)\ x)$ is log-concave. -/
theorem logConcave_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf (expMeasure r) x)) := by
  refine logConcave_of_concaveOn_Ioi (cdf_nonneg _)
    (fun x hx ↦ by rw [cdf_expMeasure_eq' hr, ite_eq_right (not_lt.mpr hx)])
    (fun x hx ↦ by
      rw [cdf_expMeasure_eq' hr, ite_eq_left hx, sub_pos, Real.exp_lt_one_iff]
      nlinarith) ?_
  set g : ℝ → ℝ := fun x ↦ Real.log (1 - Real.exp (-r * x))
  have hEqOn : Set.EqOn (fun x ↦ Real.log (cdf (expMeasure r) x)) g (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [cdf_expMeasure_eq' hr, ite_eq_left hx]
  refine ConcaveOn.congr ?_ hEqOn.symm
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (r * Real.exp (-r * x) / (1 - Real.exp (-r * x))) x := by
    intro x (hx : 0 < x)
    have hpos : 0 < 1 - Real.exp (-r * x) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      nlinarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-r * t)) (r * Real.exp (-r * x)) x := by
      have harg : HasDerivAt (fun t : ℝ ↦ -r * t) (-r) x := by
        simpa using (hasDerivAt_id' x).const_mul (-r)
      exact (harg.exp.const_sub 1).congr_deriv (by ring)
    exact h1.log hpos.ne'
  have hcont : ContinuousOn g (Set.Ioi 0) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv g) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    have hsimp : ∀ t > 0,
        r * Real.exp (-r * t) / (1 - Real.exp (-r * t)) = r / (Real.exp (r * t) - 1) := by
      intro t ht
      have h1 : Real.exp (r * t) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr ht)).ne'
      have hexp : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      rw [div_eq_div_iff (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne') h1]
      calc r * Real.exp (-r * t) * (Real.exp (r * t) - 1)
          = r * (Real.exp (-r * t) * Real.exp (r * t)) - r * Real.exp (-r * t) := by ring
        _ = r * (1 - Real.exp (-r * t)) := by rw [hexp]; ring
    rw [hsimp x hx, hsimp y hy]
    refine div_le_div_of_nonneg_left hr.le
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hx))) ?_
    exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hr.le)) 1
  exact hanti.concaveOn_of_deriv (convex_Ioi 0) hcont hdiff

/-- For every log-mean $m \in \mathbb{R}$ and log-variance $v \ge 0$, the log-normal CDF
vanishes at $0$. -/
theorem cdf_logNormalMeasure_zero (m : ℝ) (v : ℝ≥0) :
    cdf (TauCeti.Probability.logNormalMeasure m v) 0 = 0 := by
  by_cases hv : v = 0
  · subst hv
    rw [TauCeti.Probability.cdf_logNormalMeasure_zero_var]
    simp [(Real.exp_pos m).not_ge]
  · rw [TauCeti.Probability.cdf_logNormalMeasure_eq m hv 0]
    simp

/-- For every log-mean $m \in \mathbb{R}$ and nonzero log-variance $v \ne 0$, the positivity
threshold of `TauCeti.Probability.logNormalMeasure m v` is $0$. -/
@[simp, grind =]
theorem cdfPosThreshold_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    cdfPosThreshold (TauCeti.Probability.logNormalMeasure m v) = 0 := by
  refine le_antisymm ?_ (cdfPosThreshold_nonneg (cdf_logNormalMeasure_zero m v))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hpos : 0 < cdf (TauCeti.Probability.logNormalMeasure m v) ε := by
    rw [TauCeti.Probability.cdf_logNormalMeasure_eq m hv ε, ite_eq_right (not_le.mpr hε),
      ← TauCeti.Probability.cdf_gaussianReal_eq m hv (Real.log ε)]
    exact TauCeti.Probability.cdf_gaussianReal_pos m hv (Real.log ε)
  exact csInf_le (bddBelow_setOf_cdf_pos _ (cdf_logNormalMeasure_zero m v))
    (Set.mem_ofPred_eq.mpr hpos)

/-- The log-normal probability density `TauCeti.Probability.logNormalPDFReal m v` is continuous
on $(0, \infty)$. -/
theorem continuousOn_logNormalPDFReal (m : ℝ) (v : ℝ≥0) :
    ContinuousOn (TauCeti.Probability.logNormalPDFReal m v) (Set.Ioi 0) := by
  by_cases hv : v = 0
  · subst hv
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x (hx : 0 < x) ↦ ?_
    simp [TauCeti.Probability.logNormalPDFReal_of_pos hx]
  · refine ContinuousOn.congr
      (f := fun x ↦ (x * √(2 * Real.pi * v))⁻¹ *
        Real.exp (-(Real.log x - m) ^ 2 / (2 * v)))
      ?_ fun x (hx : 0 < x) ↦ TauCeti.Probability.logNormalPDFReal_of_pos hx m v
    have hsqrt_pos : 0 < √(2 * Real.pi * v) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (NNReal.coe_pos.mpr
        (pos_iff_ne_zero.mpr hv)))
    refine ContinuousOn.mul (ContinuousOn.inv₀ ?_ fun x (hx : 0 < x) ↦
      mul_ne_zero hx.ne' hsqrt_pos.ne') ?_
    · fun_prop
    · refine ContinuousOn.rexp (ContinuousOn.div_const ?_ _)
      refine ContinuousOn.neg (ContinuousOn.pow ?_ 2)
      have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hx ↦ ne_of_gt hx
      exact (Real.continuousOn_log.mono hsub).sub continuousOn_const

private lemma stdNormal_mul_cdf_add_pdf_pos (z : ℝ) :
    0 < z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z := by
  rcases le_or_gt 0 z with hz | hz
  · have hcdf : 0 < cdf (gaussianReal 0 1) z :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
    have hpdf : 0 < gaussianPDFReal 0 1 z :=
      gaussianPDFReal_pos 0 1 z one_ne_zero
    linarith [mul_nonneg hz hcdf.le]
  · set φ : ℝ → ℝ := gaussianPDFReal 0 1
    have hcdf_eq : ∫ t in Set.Ioi (-z), φ t = cdf (gaussianReal 0 1) z := by
      have h := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero (-z)
      simpa [φ] using h
    have hderiv_neg : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -φ u) (t * φ t) t := by
      intro t
      have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).neg
      refine h.congr_deriv ?_
      simp only [φ, sub_zero, NNReal.coe_one, div_one]
      ring
    have htend : Tendsto (fun u : ℝ ↦ -φ u) atTop (𝓝 0) := by
      have hquad : Tendsto (fun u : ℝ ↦ -u ^ 2 / 2) atTop atBot := by
        rw [tendsto_atBot]
        intro b
        refine eventually_atTop.mpr ⟨√(2 * max (-b) 0) + 1, fun u hu ↦ ?_⟩
        have hnonneg : 0 ≤ 2 * max (-b) 0 := by positivity
        have hsq : 2 * max (-b) 0 ≤ u ^ 2 := by
          nlinarith [Real.sq_sqrt hnonneg, Real.sqrt_nonneg (2 * max (-b) 0)]
        linarith [le_max_left (-b) 0]
      have hexp : Tendsto (fun u : ℝ ↦ -(√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
          atTop (𝓝 (-(√(2 * Real.pi))⁻¹ * 0)) :=
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hquad)
      rw [mul_zero] at hexp
      refine hexp.congr fun u ↦ ?_
      simp only [φ, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      ring
    have hnonneg_mul : ∀ t ∈ Set.Ioi (-z), 0 ≤ t * φ t := fun t (ht : -z < t) ↦
      mul_nonneg (by linarith) (gaussianPDFReal_nonneg 0 1 t)
    have hint_tφ : IntegrableOn (fun t ↦ t * φ t) (Set.Ioi (-z)) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hderiv_neg t) hnonneg_mul htend
    have hint_eq : ∫ t in Set.Ioi (-z), t * φ t = φ z := by
      have heval := integral_Ioi_of_hasDerivAt_of_nonneg' (a := -z)
        (fun t _ ↦ hderiv_neg t) hnonneg_mul htend
      have hsymm : φ (-z) = φ z := by
        simp [φ, gaussianPDFReal_def]
      linarith
    have hint_φ : IntegrableOn φ (Set.Ioi (-z)) :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    have hcomb : z * cdf (gaussianReal 0 1) z + φ z = ∫ t in Set.Ioi (-z), (t + z) * φ t := by
      rw [← hcdf_eq, ← hint_eq, ← integral_const_mul, ← integral_add (hint_φ.const_mul z) hint_tφ]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hcomb]
    have hpos_on : ∀ t ∈ Set.Ioi (-z), 0 < (t + z) * φ t := fun t (ht : -z < t) ↦
      mul_pos (by linarith) (gaussianPDFReal_pos 0 1 t one_ne_zero)
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (-z))] fun t ↦ (t + z) * φ t :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hpos_on t ht).le
    have hint_comb : IntegrableOn (fun t ↦ (t + z) * φ t) (Set.Ioi (-z)) := by
      refine (hint_tφ.add (hint_φ.const_mul z)).congr_fun
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp
      ring
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint_comb]
    have hsub : Set.Ioi (-z) ⊆ Function.support (fun t ↦ (t + z) * φ t) ∩ Set.Ioi (-z) :=
      fun t ht ↦ ⟨Function.mem_support.mpr (hpos_on t ht).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- **Log-concavity of the log-normal CDF**: for every log-mean $m \in \mathbb{R}$ and nonzero
log-variance $v \ne 0$,
$x \mapsto \mathrm{ENNReal.ofReal}(\mathrm{cdf}\ (\mathrm{logNormalMeasure}\ m\ v)\ x)$ is
log-concave. -/
theorem logConcave_cdf_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    TauCeti.LogConcave
      (fun x ↦ ENNReal.ofReal (cdf (TauCeti.Probability.logNormalMeasure m v) x)) := by
  let F : ℝ → ℝ := fun x ↦ cdf (TauCeti.Probability.logNormalMeasure m v) x
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set σ : ℝ := √(v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  let Φ : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  have hF_eq : ∀ x > 0, F x = Φ ((Real.log x - m) / σ) := by
    intro x hx
    dsimp only [F, Φ]
    rw [TauCeti.Probability.cdf_logNormalMeasure_eq m hv x, ite_eq_right (not_le.mpr hx),
      ← TauCeti.Probability.cdf_gaussianReal_eq m hv (Real.log x),
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv (Real.log x)]
  refine logConcave_of_concaveOn_Ioi (cdf_nonneg _)
    (fun x hx ↦ by
      rw [TauCeti.Probability.cdf_logNormalMeasure_eq m hv x, ite_eq_left hx])
    (fun x hx ↦ by
      change 0 < F x
      rw [hF_eq x hx]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _) ?_
  let g : ℝ → ℝ := fun x ↦ Real.log (Φ ((Real.log x - m) / σ))
  have hEqOn : Set.EqOn (fun x ↦ Real.log (cdf (TauCeti.Probability.logNormalMeasure m v) x))
      g (Set.Ioi 0) :=
    fun x (hx : 0 < x) ↦ by
      change Real.log (F x) = g x
      rw [hF_eq x hx]
  refine ConcaveOn.congr ?_ hEqOn.symm
  let z : ℝ → ℝ := fun x ↦ (Real.log x - m) / σ
  let g' : ℝ → ℝ := fun x ↦ φ (z x) / (σ * x * Φ (z x))
  let g'' : ℝ → ℝ := fun x ↦
    -(φ (z x) * ((z x + σ) * Φ (z x) + φ (z x))) / (σ ^ 2 * x ^ 2 * Φ (z x) ^ 2)
  have hz_deriv : ∀ x > 0, HasDerivAt z (1 / (σ * x)) x := by
    intro x hx
    refine (((Real.hasDerivAt_log hx.ne').sub_const m).div_const σ).congr_deriv ?_
    ring
  have hΦ_deriv : ∀ x > 0, HasDerivAt (fun t ↦ Φ (z t)) (φ (z x) / (σ * x)) x := by
    intro x hx
    have h1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (z x)).comp x
      (hz_deriv x hx)
    refine h1.congr_deriv ?_
    ring
  have hg_deriv : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt g (g' x) (interior (Set.Ioi (0 : ℝ))) x := by
    rw [interior_Ioi]
    intro x (hx : 0 < x)
    have hΦ_pos : 0 < Φ (z x) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (z x)
    refine ((hΦ_deriv x hx).log hΦ_pos.ne').congr_deriv ?_ |>.hasDerivWithinAt
    dsimp [g']
    ring
  have hg'_deriv : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt g' (g'' x) (interior (Set.Ioi (0 : ℝ))) x := by
    rw [interior_Ioi]
    intro x (hx : 0 < x)
    have hΦ_pos : 0 < Φ (z x) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (z x)
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hx_ne : x ≠ 0 := hx.ne'
    have hΦ_ne : Φ (z x) ≠ 0 := hΦ_pos.ne'
    have hnum : HasDerivAt (fun t ↦ φ (z t)) (-z x * φ (z x) / (σ * x)) x := by
      have hφ := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (z x)).comp x (hz_deriv x hx)
      refine hφ.congr_deriv ?_
      simp only [sub_zero, NNReal.coe_one, div_one]
      ring
    have hden : HasDerivAt (fun t ↦ σ * t * Φ (z t)) (σ * Φ (z x) + φ (z x)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ σ * t) σ x := by
        simpa using (hasDerivAt_id' x).const_mul σ
      refine (hlin.fun_mul (hΦ_deriv x hx)).congr_deriv ?_
      field_simp
    have hden_ne : σ * x * Φ (z x) ≠ 0 := mul_ne_zero (mul_ne_zero hσ_ne hx_ne) hΦ_ne
    refine (hnum.fun_div hden hden_ne).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp [g'']
    field_simp
    ring
  have hg''_nonpos : ∀ x ∈ interior (Set.Ioi (0 : ℝ)), g'' x ≤ 0 := by
    rw [interior_Ioi]
    intro x (hx : 0 < x)
    have hΦ_pos : 0 < Φ (z x) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (z x)
    have hφ_pos : 0 < φ (z x) := gaussianPDFReal_pos 0 1 (z x) one_ne_zero
    have hbr : 0 < (z x + σ) * Φ (z x) + φ (z x) := by
      have h1 := stdNormal_mul_cdf_add_pdf_pos (z x)
      have h2 : 0 < σ * Φ (z x) := mul_pos hσ_pos hΦ_pos
      linarith
    have hnum_neg : -(φ (z x) * ((z x + σ) * Φ (z x) + φ (z x))) ≤ 0 := by
      nlinarith [mul_pos hφ_pos hbr]
    have hden_pos : 0 < σ ^ 2 * x ^ 2 * Φ (z x) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum_neg hden_pos.le
  have hcont : ContinuousOn g (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    have hΦ_pos : 0 < Φ (z x) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (z x)
    exact ((hΦ_deriv x hx).log hΦ_pos.ne').continuousAt.continuousWithinAt
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0) hcont hg_deriv hg'_deriv hg''_nonpos

end ProbabilityTheory

end
