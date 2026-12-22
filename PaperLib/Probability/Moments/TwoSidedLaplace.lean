module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Tilted

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Open-Interval Moment-Generating and Two-Sided Laplace Uniqueness

Uniqueness of probability laws from coincidence and finiteness of moment-generating functions (and
two-sided Laplace transforms) on an arbitrary nonempty open interval `(a, b) ⊆ ℝ` not necessarily
containing `0` (Mukherjea, Rao, and Suen, 2006).

## Main declarations

- `ProbabilityTheory.integrable_exp_mul_tilted_mul_iff`: exponential integrability under Esscher
  tilting shifts the parameter by `θ`.
- `ProbabilityTheory.mgf_tilted_mul`: moment-generating function under Esscher tilting equals
  `mgf X μ (θ + t) / mgf X μ θ`.
- `ProbabilityTheory.eqOn_complexMGF_of_mgf_eqOn_Ioo`: analytic continuation of MGF equality from an
  open interval `(a, b)` to the open vertical strip `{z : ℂ | z.re ∈ Set.Ioo a b}`.
- `MeasureTheory.Measure.ext_of_mgf_eqOn_Ioo`: coincidence of finite MGFs on any nonempty open
  interval `(a, b)` implies equality of pushforward laws `μ.map X = μ'.map Y`.
- `ProbabilityTheory.identDistrib_of_mgf_eqOn_Ioo`: open-interval MGF uniqueness in `IdentDistrib`
  form.
- `ProbabilityTheory.integrable_exp_mul_expMeasure_iff`: exponential integrability under
  `expMeasure r` holds iff `t < r`.

## References

* F. William Townes, *Exponential tilting of subweibull distributions*, arXiv:2407.11386 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section TiltedMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {θ t : ℝ}

/-- Under an Esscher tilt by `θ * X`, integrability of `exp (t * X)` is equivalent to
integrability of `exp ((θ + t) * X)` under the base measure when `exp (θ * X)` is integrable. -/
theorem integrable_exp_mul_tilted_mul_iff
    (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) (μ.tilted (fun ω ↦ θ * X ω)) ↔
      Integrable (fun ω ↦ Real.exp ((θ + t) * X ω)) μ := by
  rw [integrable_tilted_iff hθ]
  refine integrable_congr (ae_of_all _ fun ω ↦ ?_)
  simp only [smul_eq_mul, ← Real.exp_add, add_mul]

/-- The moment-generating function of `X` under the Esscher tilt by `θ * X` equals the shifted
ratio `mgf X μ (θ + t) / mgf X μ θ`. -/
theorem mgf_tilted_mul (X : Ω → ℝ) (μ : Measure Ω) (θ t : ℝ) :
    mgf X (μ.tilted (fun ω ↦ θ * X ω)) t = mgf X μ (θ + t) / mgf X μ θ := by
  simp_rw [mgf, integral_exp_tilted]
  congr 2 with ω
  simp [add_mul]

end TiltedMGF

section OpenIntervalUniqueness

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {a b : ℝ}

/-- If two random variables have finite and equal MGFs on an open interval `(a, b)`, their complex
MGFs agree on the open vertical strip `{z : ℂ | z.re ∈ Set.Ioo a b}`. -/
theorem eqOn_complexMGF_of_mgf_eqOn_Ioo
    (hX : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hY : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ')
    (hEq : Set.EqOn (mgf X μ) (mgf Y μ') (Set.Ioo a b)) :
    Set.EqOn (complexMGF X μ) (complexMGF Y μ') {z : ℂ | z.re ∈ Set.Ioo a b} := by
  rcases le_or_gt b a with hba | hab
  · simp [Set.Ioo_eq_empty_of_le hba]
  have hX_sub : Set.Ioo a b ⊆ interior (integrableExpSet X μ) :=
    interior_maximal hX isOpen_Ioo
  have hY_sub : Set.Ioo a b ⊆ interior (integrableExpSet Y μ') :=
    interior_maximal hY isOpen_Ioo
  have hX_an : AnalyticOnNhd ℂ (complexMGF X μ) {z : ℂ | z.re ∈ Set.Ioo a b} :=
    analyticOnNhd_complexMGF.mono fun z hz ↦ hX_sub hz
  have hY_an : AnalyticOnNhd ℂ (complexMGF Y μ') {z : ℂ | z.re ∈ Set.Ioo a b} :=
    analyticOnNhd_complexMGF.mono fun z hz ↦ hY_sub hz
  have h_conn : IsPreconnected {z : ℂ | z.re ∈ Set.Ioo a b} :=
    ((convex_Ioo a b).linear_preimage Complex.reLm).isPreconnected
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have h_real : ∃ᶠ x : ℝ in 𝓝[≠] t₀, complexMGF X μ x = complexMGF Y μ' x := by
    have hmem : ∀ᶠ x : ℝ in 𝓝[≠] t₀, x ∈ Set.Ioo a b :=
      nhdsWithin_le_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)
    exact hmem.frequently.mp (.of_forall fun x hx ↦ by
      rw [complexMGF_ofReal, complexMGF_ofReal, hEq hx])
  have h_tend : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun x (hx : x ≠ t₀) (h0 : (x : ℂ) = t₀) ↦ hx (Complex.ofReal_injective h0))
  exact hX_an.eqOn_of_preconnected_of_frequently_eq hY_an h_conn (by simpa using ht₀)
    (h_tend.frequently h_real)

private theorem ext_of_mgf_eqOn_Ioo_of_zero_mem [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hXa : AEMeasurable X μ) (hYa : AEMeasurable Y μ') (ha : a < 0) (hb : 0 < b)
    (hX : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hY : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ')
    (hEq : Set.EqOn (mgf X μ) (mgf Y μ') (Set.Ioo a b)) :
    μ.map X = μ'.map Y := by
  have h_strip := eqOn_complexMGF_of_mgf_eqOn_Ioo hX hY hEq
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [← complexMGF_mul_I hXa, ← complexMGF_mul_I hYa]
  exact h_strip (by simp [ha, hb])

private lemma map_apply_eq_lintegral_tilted {Ω₁ : Type*} [MeasurableSpace Ω₁]
    {μ₁ : Measure Ω₁} {W : Ω₁ → ℝ} (hWa : AEMeasurable W μ₁)
    {t₀ Z : ℝ} (hZ_pos : 0 < Z) (hZW : mgf W μ₁ t₀ = Z)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (μ₁.map W) E =
      ∫⁻ x in E, ENNReal.ofReal (Z * Real.exp (-t₀ * x))
        ∂((μ₁.tilted (fun ω ↦ t₀ * W ω)).map W) := by
  let W₀ : Ω₁ → ℝ := hWa.mk W
  have hW₀_meas : Measurable W₀ := hWa.measurable_mk
  have hW₀_ae : W =ᵐ[μ₁] W₀ := hWa.ae_eq_mk
  have hW₀_ae_tilt : W =ᵐ[μ₁.tilted (fun ω ↦ t₀ * W ω)] W₀ :=
    (tilted_absolutelyContinuous _ _).ae_eq hW₀_ae
  have hint_eq : ∫ ω, Real.exp (t₀ * W ω) ∂μ₁ = Z := by simpa [mgf] using hZW
  symm
  calc
    ∫⁻ x in E, ENNReal.ofReal (Z * Real.exp (-t₀ * x))
        ∂((μ₁.tilted (fun ω ↦ t₀ * W ω)).map W)
      = ∫⁻ x in E, ENNReal.ofReal (Z * Real.exp (-t₀ * x))
          ∂((μ₁.tilted (fun ω ↦ t₀ * W ω)).map W₀) := by rw [Measure.map_congr hW₀_ae_tilt]
    _ = ∫⁻ ω in W₀ ⁻¹' E, ENNReal.ofReal (Z * Real.exp (-t₀ * W₀ ω))
          ∂(μ₁.tilted (fun ω ↦ t₀ * W ω)) :=
          setLIntegral_map hE (by fun_prop) hW₀_meas
    _ = ∫⁻ ω in W₀ ⁻¹' E, ENNReal.ofReal (Real.exp (t₀ * W ω) / Z) *
          ENNReal.ofReal (Z * Real.exp (-t₀ * W₀ ω)) ∂μ₁ := by
          rw [setLIntegral_tilted' _ _ (hW₀_meas hE), hint_eq]
    _ = ∫⁻ ω in W₀ ⁻¹' E, ENNReal.ofReal (Real.exp (t₀ * (W ω - W₀ ω))) ∂μ₁ := by
          refine setLIntegral_congr_fun (hW₀_meas hE) (fun ω _ ↦ ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hZne : Z ≠ 0 := hZ_pos.ne'
          field_simp [hZne]
          rw [← Real.exp_add]
          congr 1
          ring
    _ = ∫⁻ _ in W₀ ⁻¹' E, (1 : ℝ≥0∞) ∂μ₁ := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hW₀_ae] with ω hω
          simp [hω]
    _ = (μ₁.map W) E := by
          rw [setLIntegral_const, one_mul, ← Measure.map_apply hW₀_meas hE,
            ← Measure.map_congr hW₀_ae]

private lemma map_eq_of_tilted_map_eq [IsProbabilityMeasure μ]
    (hXa : AEMeasurable X μ) (hYa : AEMeasurable Y μ') (t₀ : ℝ)
    (hX_int : Integrable (fun ω ↦ Real.exp (t₀ * X ω)) μ)
    (hZ : mgf X μ t₀ = mgf Y μ' t₀)
    (htilt : (μ.tilted (fun ω ↦ t₀ * X ω)).map X = (μ'.tilted (fun ω ↦ t₀ * Y ω)).map Y) :
    μ.map X = μ'.map Y := by
  let Z : ℝ := mgf X μ t₀
  have hZ_pos : 0 < Z := mgf_pos hX_int
  ext E hE
  calc
    (μ.map X) E = ∫⁻ x in E, ENNReal.ofReal (Z * Real.exp (-t₀ * x))
        ∂((μ.tilted (fun ω ↦ t₀ * X ω)).map X) :=
          map_apply_eq_lintegral_tilted hXa hZ_pos rfl hE
    _ = ∫⁻ x in E, ENNReal.ofReal (Z * Real.exp (-t₀ * x))
        ∂((μ'.tilted (fun ω ↦ t₀ * Y ω)).map Y) := by rw [htilt]
    _ = (μ'.map Y) E := (map_apply_eq_lintegral_tilted hYa hZ_pos hZ.symm hE).symm

/-- **Open-interval MGF uniqueness for probability laws**: if two real random variables have finite
and equal moment-generating functions on any nonempty open interval `(a, b) ⊆ ℝ` (not necessarily
containing `0`), then their pushforward distributions coincide. -/
theorem _root_.MeasureTheory.Measure.ext_of_mgf_eqOn_Ioo
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hXa : AEMeasurable X μ) (hYa : AEMeasurable Y μ') (hab : a < b)
    (hX : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hY : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ')
    (hEq : Set.EqOn (mgf X μ) (mgf Y μ') (Set.Ioo a b)) :
    μ.map X = μ'.map Y := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hX₀ : Integrable (fun ω ↦ Real.exp (t₀ * X ω)) μ := hX t₀ ht₀
  have hY₀ : Integrable (fun ω ↦ Real.exp (t₀ * Y ω)) μ' := hY t₀ ht₀
  have hν : IsProbabilityMeasure (μ.tilted (fun ω ↦ t₀ * X ω)) :=
    isProbabilityMeasure_tilted hX₀
  have hν' : IsProbabilityMeasure (μ'.tilted (fun ω ↦ t₀ * Y ω)) :=
    isProbabilityMeasure_tilted hY₀
  have ha' : a - t₀ < 0 := by dsimp [t₀]; linarith
  have hb' : 0 < b - t₀ := by dsimp [t₀]; linarith
  have htilt : (μ.tilted (fun ω ↦ t₀ * X ω)).map X = (μ'.tilted (fun ω ↦ t₀ * Y ω)).map Y := by
    refine ext_of_mgf_eqOn_Ioo_of_zero_mem
      (hXa.mono_ac (tilted_absolutelyContinuous _ _))
      (hYa.mono_ac (tilted_absolutelyContinuous _ _)) ha' hb' ?_ ?_ ?_
    · intro s hs
      rw [integrable_exp_mul_tilted_mul_iff hX₀]
      exact hX (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      rw [integrable_exp_mul_tilted_mul_iff hY₀]
      exact hY (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      have hts : t₀ + s ∈ Set.Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [mgf_tilted_mul, mgf_tilted_mul, hEq hts, hEq ht₀]
  exact map_eq_of_tilted_map_eq hXa hYa t₀ hX₀ (hEq ht₀) htilt

/-- **Open-interval MGF uniqueness (`IdentDistrib`)**: if two real random variables have finite and
equal MGFs on any nonempty open interval `(a, b) ⊆ ℝ` (not necessarily containing `0`), then they
are identically distributed. -/
theorem identDistrib_of_mgf_eqOn_Ioo [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hXa : AEMeasurable X μ) (hYa : AEMeasurable Y μ') (hab : a < b)
    (hX : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hY : ∀ t ∈ Set.Ioo a b, Integrable (fun ω ↦ Real.exp (t * Y ω)) μ')
    (hEq : Set.EqOn (mgf X μ) (mgf Y μ') (Set.Ioo a b)) :
    IdentDistrib X Y μ μ' :=
  ⟨hXa, hYa, Measure.ext_of_mgf_eqOn_Ioo hXa hYa hab hX hY hEq⟩

end OpenIntervalUniqueness

section ExponentialMeasure

private lemma integrable_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (htr : t < r) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure r) := by
  have hrt : 0 < r - t := sub_pos.mpr htr
  rw [expMeasure, gammaMeasure]
  change Integrable (fun x : ℝ ↦ Real.exp (t * x))
    (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x))
  rw [integrable_withDensity_iff (measurable_gammaPDFReal 1 r).ennreal_ofReal
    (ae_of_all _ fun _ ↦ by simp)]
  have hint_Ioi : IntegrableOn
      (fun x : ℝ ↦ Real.exp (t * x) * (ENNReal.ofReal (gammaPDFReal 1 r x)).toReal)
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hrt).const_mul r)
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have hpdf : gammaPDFReal 1 r x = r * Real.exp (-(r * x)) := by
      simp [gammaPDFReal, ite_eq_left hx.le]
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one hr x), hpdf,
      mul_comm (Real.exp (t * x)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi).congr ?_
  have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hae0] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · have h0 : gammaPDFReal 1 r x = 0 := by simp [gammaPDFReal, hx]
    simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hx.le), h0]
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]

private lemma not_integrable_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure r) := by
  rw [expMeasure, gammaMeasure]
  change ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x))
    (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x))
  rw [integrable_withDensity_iff (measurable_gammaPDFReal 1 r).ennreal_ofReal
    (ae_of_all _ fun _ ↦ by simp)]
  intro hint
  have hIoi : IntegrableOn (fun x : ℝ ↦
      Real.exp (t * x) * (ENNReal.ofReal (gammaPDFReal 1 r x)).toReal) (Set.Ioi 0) :=
    hint.integrableOn
  have hconst : IntegrableOn (fun _ : ℝ ↦ r) (Set.Ioi 0) := by
    refine hIoi.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hpdf : gammaPDFReal 1 r x = r * Real.exp (-(r * x)) := by
      simp [gammaPDFReal, ite_eq_left hx.le]
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one hr x), hpdf]
    have hexp : 1 ≤ Real.exp ((t - r) * x) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hrt) hx.le)
    rw [Real.norm_of_nonneg hr.le]
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * Real.exp ((t - r) * x) := mul_le_mul_of_nonneg_left hexp hr.le
      _ = Real.exp (t * x) * (r * Real.exp (-(r * x))) := by
        rw [mul_comm (Real.exp (t * x)), mul_assoc, ← Real.exp_add]
        congr 2
        ring
  rw [IntegrableOn, integrable_const_iff] at hconst
  rcases hconst with hr0 | hlt
  · exact hr.ne' hr0
  · exact hlt.measure_univ_lt_top.ne (by simp [Real.volume_Ioi])

/-- The exponential function `x ↦ exp (t * x)` is integrable with respect to `expMeasure r`
(for `r > 0`) if and only if `t < r`. -/
theorem integrable_exp_mul_expMeasure_iff {r t : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure r) ↔ t < r :=
  ⟨fun h ↦ not_le.mp fun hrt ↦ not_integrable_exp_mul_expMeasure hr hrt h,
    integrable_exp_mul_expMeasure hr⟩

/-- Without integrability on `(a, b)`, the totalized MGFs of distinct exponential laws `Exp(1)`
and `Exp(2)` both vanish on `(2, 3)` while their distributions differ. -/
theorem exists_not_identDistrib_of_mgf_undef_on_Ioo :
    Set.EqOn (mgf id (expMeasure 1)) (mgf id (expMeasure 2)) (Set.Ioo (2 : ℝ) 3) ∧
    ¬ IdentDistrib id id (expMeasure 1) (expMeasure 2) := by
  constructor
  · intro t ht
    have h1 : ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure 1) :=
      not_integrable_exp_mul_expMeasure zero_lt_one (by linarith [ht.1])
    have h2 : ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure 2) :=
      not_integrable_exp_mul_expMeasure zero_lt_two (by linarith [ht.1])
    have hm1 : mgf id (expMeasure 1) t = 0 := mgf_undef (by simpa using h1)
    have hm2 : mgf id (expMeasure 2) t = 0 := mgf_undef (by simpa using h2)
    rw [hm1, hm2]
  · intro hid
    have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    have h2 : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure zero_lt_two
    have hcdf : cdf (expMeasure 1) 1 = cdf (expMeasure 2) 1 := by
      simpa [cdf_eq_real] using congrArg (fun m : Measure ℝ ↦ m.real (Set.Iic 1)) hid.map_eq
    rw [cdf_expMeasure_eq zero_lt_one 1, cdf_expMeasure_eq zero_lt_two 1] at hcdf
    simp only [zero_le_one, ↓reduceIte, mul_one] at hcdf
    linarith [Real.exp_injective (by linarith : Real.exp (-1) = Real.exp (-2))]

end ExponentialMeasure

end ProbabilityTheory
