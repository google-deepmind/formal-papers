module

public import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Convex.MongeAmpere.Interpolation
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic

/-!
# Peyré Two-Sided $W_2$–$\dot{H}^{-1}$ Comparison and Connectedness Sharpness

Linear-interpolation Benamou–Brenier action estimate, Peyré's non-asymptotic upper and lower
comparisons between the quadratic Wasserstein distance and the unweighted homogeneous
$\dot{H}^{-1}(T)$ seminorm for bounded probability densities on convex domains, and a
compact disconnected domain counterexample proving sharpness of the connectedness/convexity
hypothesis.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace MeasureTheory

section PrivateHelpers

variable {α F : Type*} [MeasurableSpace α] {μ ρ : Measure α} {T : Set α}

private lemma rpow_half_two (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

private lemma rpow_two_half (x : ℝ≥0∞) : (x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_mul]; norm_num

private lemma eq_top_of_forall_real_mul_le {a X : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ∞)
    (h : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r * a ≤ X) : X = ∞ :=
  ENNReal.eq_top_of_forall_nnreal_le fun b ↦ by
    set t := a.toReal; have ht : 0 < t := ENNReal.toReal_pos ha0 hatop
    have hr : 0 ≤ (b : ℝ) / t := div_nonneg b.coe_nonneg ht.le
    have ha : a = ENNReal.ofReal t := (ENNReal.ofReal_toReal hatop).symm
    exact (show (b : ℝ≥0∞) = ENNReal.ofReal ((b : ℝ) / t) * a by
      rw [ha, ← ENNReal.ofReal_mul hr, div_mul_cancel₀ _ ht.ne', ENNReal.ofReal_coe_nnreal]
      ).trans_le (h _ hr)

private lemma eLpNorm_two_eq_rpow_lintegral [NormedAddCommGroup F] {f : α → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  simpa [ENNReal.toReal_ofNat] using
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf

private lemma lintegral_withDensity_ofReal_eq {w : α → ℝ} {g : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g (μ.withDensity fun x ↦ ENNReal.ofReal (w x))) :
    ∫⁻ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (w x)) =
      ∫⁻ x, ENNReal.ofReal (w x) * g x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul₀' (ENNReal.measurable_ofReal.comp_aemeasurable hw) hg

private lemma withDensity_ae_mem (hT : MeasurableSet T) (k : α → ℝ) :
    ∀ᵐ x ∂((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (k x)), x ∈ T :=
  mem_ae_iff.2 (by
    change ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (k x)) Tᶜ = 0
    rw [withDensity_apply _ hT.compl, Measure.restrict_restrict hT.compl, compl_inter_self]; simp)

private lemma integrableOn_of_probDensity {f : α → ℝ} (hfm : Measurable f)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))) :
    IntegrableOn f T ρ := ⟨hfm.aestronglyMeasurable, by
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_congr_ae (hf_nn.mono fun _ hx ↦ by rw [← ofReal_norm, Real.norm_of_nonneg hx])]
  simpa [withDensity_apply _ MeasurableSet.univ] using
    measure_lt_top ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) univ⟩

private lemma setIntegral_eq_one_of_probDensity {f : α → ℝ} (hfm : Measurable f)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x)
    (hprob : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))) :
    ∫ x in T, f x ∂ρ = 1 :=
  ENNReal.ofReal_eq_one.1 <| (by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      measure_univ (μ := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) :
    ∫⁻ x in T, ENNReal.ofReal (f x) ∂ρ = 1) ▸
    ofReal_integral_eq_lintegral_ofReal (integrableOn_of_probDensity hfm hf_nn hprob) hf_nn

private lemma integral_withDensity_ofReal_eq {f φ : α → ℝ} (hfm : Measurable f)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x) :
    ∫ x, φ x ∂((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ x in T, f x * φ x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hf_nn.mono fun _ hx ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hx])

private lemma setIntegral_mul_const_smul (h φ : α → ℝ) (c : ℝ) :
    ∫ x in T, h x * (c * φ x) ∂μ = c * ∫ x in T, h x * φ x ∂μ := by
  rw [← integral_const_mul]; congr 1; ext x; ring

private lemma sigmaFinite_of_ae_pos_integrable {g : α → ℝ} (hgm : Measurable g)
    (hg_pos : ∀ᵐ x ∂μ, 0 < g x) (hg_int : Integrable g μ) : SigmaFinite μ := ⟨⟨{
  set := fun n ↦ {x | (1 / (n + 1 : ℝ)) ≤ g x} ∪ {x | g x ≤ 0}
  set_mem := fun _ ↦ trivial
  finite := fun n ↦ (measure_union_le _ _).trans_lt <| ENNReal.add_lt_top.2 ⟨by
    have hne : ENNReal.ofReal (1 / (n + 1 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (hg_pos.mono fun _ h ↦ h.le)]
      exact ENNReal.ofReal_lt_top
    have hlt : ENNReal.ofReal (1 / (n + 1 : ℝ)) * μ {x | (1 / (n + 1 : ℝ)) ≤ g x} < ∞ :=
      ((mul_le_mul_right (measure_mono fun _ h ↦ ENNReal.ofReal_le_ofReal h) _).trans
        (mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hgm).aemeasurable _)).trans_lt
        hfin
    exact lt_top_iff_ne_top.2 fun htop ↦ by
      rw [htop, ENNReal.mul_top hne] at hlt; exact lt_irrefl _ hlt,
    by rw [show μ {x | g x ≤ 0} = 0 by simpa [not_lt] using ae_iff.1 hg_pos]; simp⟩
  spanning := by
    ext x; simp only [mem_iUnion, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact (le_or_gt (g x) 0).elim (fun h ↦ ⟨0, Or.inr h⟩) fun h ↦
      let ⟨n, hn⟩ := exists_nat_one_div_lt h; ⟨n, Or.inl hn.le⟩ }⟩⟩

private lemma weightedDirichletEnergy_of_mul_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (T : Set E) (w : E → ℝ) {φ : E → ℝ}
    (hφ : Differentiable ℝ φ) {c : ℝ} (hc : 0 ≤ c) :
    weightedDirichletEnergy μ T w (fun x ↦ c * φ x) =
      ENNReal.ofReal (c ^ 2) * weightedDirichletEnergy μ T w φ := by
  rw [weightedDirichletEnergy_const_smul μ T w hφ c, ← ofReal_norm, Real.norm_of_nonneg hc,
    ENNReal.rpow_two, ENNReal.ofReal_pow hc]

end PrivateHelpers

/-! ### Section 3: Peyré two-sided $W_2$–$\dot{H}^{-1}$ comparison and connectedness sharpness -/

section PeyreComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Linear-interpolation Benamou–Brenier action bound.** Given probability densities `f₀, f₁` on
a measurable set `T` and a measurable flux `F` solving `∫_T ⟪F, ∇ ψ⟫ dρ = ∫_T (f₁ - f₀) ψ dρ` for
all smooth bounded `ψ`, the linear density path `ρ_t = (1 - t) f₀ + t f₁` solves the continuity
equation with velocity `v_t = ρ_t⁻¹ • F`, yielding
`W_2(μ_{f₀}, μ_{f₁})² ≤ ∫₀¹ ∫_T ‖F‖ₑ² / ((1 - t) f₀ + t f₁) dρ dt`. -/
theorem wassersteinEDist_two_rpow_two_le_lintegral_linear_interpolation
    {ρ : Measure E} {T : Set E} (hT : MeasurableSet T) {f₀ f₁ : E → ℝ}
    (hf₀m : Measurable f₀) (hf₁m : Measurable f₁)
    (hf₀_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f₀ x) (hf₁_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f₁ x)
    (hprob₀ : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f₀ x)))
    (hprob₁ : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᵐ x ∂ρ.restrict T, 0 < (1 - t) * f₀ x + t * f₁ x)
    {F : E → E} (hFm : Measurable F)
    (hdiv : ∀ ψ, IsSmoothBoundedTest ψ →
      ∫ x in T, ⟪F x, ∇ ψ x⟫_ℝ ∂ρ = ∫ x in T, (f₁ x - f₀ x) * ψ x ∂ρ) :
    TauCeti.wassersteinEDist 2
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ^ (2 : ℝ) ≤
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ∫⁻ x in T, ‖F x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal ((1 - t) * f₀ x + t * f₁ x) ∂ρ := by
  set μ₀ : Measure E := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  set μ₁ : Measure E := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  set A : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) 1,
    ∫⁻ x in T, ‖F x‖ₑ ^ (2 : ℝ) / ENNReal.ofReal ((1 - t) * f₀ x + t * f₁ x) ∂ρ
  by_cases hAtop : A = ∞; · rw [hAtop]; exact le_top
  let c (t : ℝ) : ℝ := max 0 (min 1 t)
  let ν₀ : FiniteMeasure E := ⟨μ₀, inferInstance⟩
  let ν₁ : FiniteMeasure E := ⟨μ₁, inferInstance⟩
  let ν : ℝ → FiniteMeasure E := fun t ↦ Real.toNNReal (1 - c t) • ν₀ + Real.toNNReal (c t) • ν₁
  have hν_cont : Continuous ν := by fun_prop
  have hν_all (t : ℝ) :
      (ν t : Measure E) = ENNReal.ofReal (1 - c t) • μ₀ + ENNReal.ofReal (c t) • μ₁ := by
    simp only [ν, ν₀, ν₁, FiniteMeasure.toMeasure_add]; rfl
  have hν_lin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (ν t : Measure E) = ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁ := by
    rw [hν_all t]; simp [c, min_eq_right ht.2, max_eq_right ht.1]
  have hν_meas : Measurable fun t : ℝ ↦ (ν t : Measure E) :=
    Measure.measurable_of_measurable_coe _ fun s _ ↦ by
      simp_rw [hν_all, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      fun_prop
  have hν_coe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (ν t : Measure E) =
        (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal ((1 - t) * f₀ x + t * f₁ x) := by
    have hm0 : Measurable fun x ↦ ENNReal.ofReal (f₀ x) := ENNReal.measurable_ofReal.comp hf₀m
    have hm1 : Measurable fun x ↦ ENNReal.ofReal (f₁ x) := ENNReal.measurable_ofReal.comp hf₁m
    rw [hν_lin t ht, ← withDensity_smul _ hm0, ← withDensity_smul _ hm1,
      ← withDensity_add_left (hm0.const_smul _)]
    exact withDensity_congr_ae (hf₀_nn.mp (hf₁_nn.mono fun _ hx1 hx0 ↦ by
      simp [ENNReal.ofReal_mul (sub_nonneg.2 ht.2), ENNReal.ofReal_mul ht.1,
        ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 ht.2) hx0) (mul_nonneg ht.1 hx1)]))
  have hν_univ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (ν t : Measure E) univ = 1 := by
    rw [hν_lin t ht, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
      measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1,
      sub_add_cancel, ENNReal.ofReal_one]
  let v : ℝ → E → E := fun t x ↦ T.indicator (fun y ↦ ((1 - t) * f₀ y + t * f₁ y)⁻¹ • F y) x
  have hv_meas : Measurable (Function.uncurry v) := by
    have hpair : Measurable fun q : ℝ × E ↦ ((1 - q.1) * f₀ q.2 + q.1 * f₁ q.2)⁻¹ • F q.2 :=
      ((((measurable_const.sub measurable_fst).mul (hf₀m.comp measurable_snd)).add
        (measurable_fst.mul (hf₁m.comp measurable_snd))).inv).smul (hFm.comp measurable_snd)
    convert hpair.indicator (MeasurableSet.univ.prod hT) using 1
    ext ⟨t, x⟩; by_cases hx : x ∈ T <;> simp [Function.uncurry, v, hx]
  have hden_m (t : ℝ) : Measurable fun x ↦ (1 - t) * f₀ x + t * f₁ x :=
    (measurable_const.mul hf₀m).add (measurable_const.mul hf₁m)
  have hact_eq : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E) = A :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [hν_coe t (Ioo_subset_Icc_self ht), lintegral_withDensity_ofReal_eq (hden_m t).aemeasurable
        (show AEMeasurable (fun x ↦ ‖v t x‖ₑ ^ (2 : ℝ)) _ from
          (((hv_meas.comp measurable_prodMk_left).eNorm).pow_const _).aemeasurable)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hT, hpos t ht] with x hxT hpt
      simp only [v, indicator_of_mem hxT, ← ofReal_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hpt.le), ENNReal.rpow_two, sq,
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hpt.le) (norm_nonneg _)),
        ← ENNReal.ofReal_mul hpt.le, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_div_of_pos hpt]; congr 1; field_simp
  have hvel_enorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ x, ‖v t x‖ₑ ∂(ν t : Measure E) = ∫⁻ x in T, ‖F x‖ₑ ∂ρ := by
    rw [hν_coe t (Ioo_subset_Icc_self ht), lintegral_withDensity_ofReal_eq (hden_m t).aemeasurable
      (show AEMeasurable (fun x ↦ ‖v t x‖ₑ) _ from
        (hv_meas.comp measurable_prodMk_left).eNorm.aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hT, hpos t ht] with x hxT hpt
    simp only [v, indicator_of_mem hxT, ← ofReal_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpt.le), ← ENNReal.ofReal_mul hpt.le]; congr 1; field_simp
  have hvel_lt_top : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ∂(ν t : Measure E) < ∞ := by
    refine (setLIntegral_mono' (g := fun t ↦ (ν t : Measure E) univ +
        ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E)) measurableSet_Ioo fun t _ ↦ ?_).trans_lt ?_
    · rw [← lintegral_one, ← lintegral_add_left measurable_const]
      exact lintegral_mono fun x ↦ (le_or_gt ‖v t x‖ₑ 1).elim (·.trans le_self_add) fun h1 ↦
        (by simpa using ENNReal.rpow_le_rpow_of_exponent_le h1.le one_le_two :
          ‖v t x‖ₑ ≤ ‖v t x‖ₑ ^ (2 : ℝ)).trans le_add_self
    · rw [lintegral_add_left (show Measurable fun t : ℝ ↦ (ν t : Measure E) univ from
          (Measure.measurable_coe .univ).comp hν_meas), hact_eq,
        setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hν_univ t (Ioo_subset_Icc_self ht)]
      simp [lt_top_iff_ne_top, hAtop]
  have hF_int : IntegrableOn F T ρ := ⟨hFm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]
    rwa [← (by rw [setLIntegral_congr_fun measurableSet_Ioo hvel_enorm]; simp :
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ∂(ν t : Measure E) = ∫⁻ x in T, ‖F x‖ₑ ∂ρ)]⟩
  have hf0_int := integrableOn_of_probDensity hf₀m hf₀_nn hprob₀
  have hf1_int := integrableOn_of_probDensity hf₁m hf₁_nn hprob₁
  have hsigma : SigmaFinite (ρ.restrict T) :=
    sigmaFinite_of_ae_pos_integrable (hden_m (1 / 2)) (hpos (1 / 2) (by norm_num))
      ((hf0_int.const_mul _).fun_add (hf1_int.const_mul _))
  have hce : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 := by
    refine ⟨hν_meas, hv_meas,
      by rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hν_univ t (Ioo_subset_Icc_self ht)]
         simp, hvel_lt_top, fun φ hφ hφc hφs ↦ ?_⟩
    have hφd := hφ.differentiable (by simp)
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    obtain ⟨MDφ, hMDφ⟩ :=
      (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hφc.fderiv ℝ)
    have hdt_has (t : ℝ) (x : E) : HasDerivAt (fun s ↦ φ (s, x)) (fderiv ℝ φ (t, x) (1, 0)) t := by
      rw [hasDerivAt_iff_hasFDerivAt, show ContinuousLinearMap.toSpanSingleton ℝ
          (fderiv ℝ φ (t, x) (1, 0)) =
          (fderiv ℝ φ (t, x)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0) by ext; simp]
      exact (hφd (t, x)).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t))
    have hdt_eq (t : ℝ) (x : E) : deriv (fun s ↦ φ (s, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
      (hdt_has t x).deriv
    have hdt_le (t : ℝ) (x : E) : ‖deriv (fun s ↦ φ (s, x)) t‖ ≤ MDφ := by
      rw [hdt_eq t x]
      exact ((fderiv ℝ φ (t, x)).le_opNorm (1, 0)).trans (by
        rw [show ‖((1 : ℝ), (0 : E))‖ = 1 by simp [Prod.norm_def], mul_one]; exact hMDφ (t, x))
    have hdx_eq (t : ℝ) (x w : E) : ⟪∇ (fun y ↦ φ (t, y)) x, w⟫_ℝ = fderiv ℝ φ (t, x) (0, w) := by
      rw [inner_gradient_left, show fderiv ℝ (fun y ↦ φ (t, y)) x =
        (fderiv ℝ φ (t, x)).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) from
          ((hφd (t, x)).hasFDerivAt.comp x
            ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv]; rfl
    have hdx_le (t : ℝ) (x : E) : ‖∇ (fun y ↦ φ (t, y)) x‖ ≤ MDφ := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hMDφ (t, x))) fun w ↦ ?_
      rw [← inner_gradient_left, hdx_eq]
      exact ((fderiv ℝ φ (t, x)).le_opNorm (0, w)).trans (by
        rw [show ‖((0 : ℝ), w)‖ = ‖w‖ by simp [Prod.norm_def]]
        exact mul_le_mul_of_nonneg_right (hMDφ (t, x)) (norm_nonneg w))
    have hspace (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(ν t : Measure E) =
          (∫ x in T, deriv (fun s ↦ φ (s, x)) t * ((1 - t) * f₀ x + t * f₁ x) ∂ρ) +
            ∫ x in T, (f₁ x - f₀ x) * φ (t, x) ∂ρ := by
      have hψ : IsSmoothBoundedTest (fun y ↦ φ (t, y)) :=
        isSmoothBoundedTest_of_contDiff_hasCompactSupport
          ((hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))
          (HasCompactSupport.of_support_subset_isCompact (hφc.isCompact.image continuous_snd)
            fun y hy ↦ ⟨(t, y), subset_tsupport φ hy, rfl⟩)
      rw [hν_coe t (Ioo_subset_Icc_self ht),
        integral_withDensity_eq_integral_toReal_smul
          (show Measurable fun x ↦ ENNReal.ofReal ((1 - t) * f₀ x + t * f₁ x) from
            ENNReal.measurable_ofReal.comp (hden_m t)) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have ht_int : IntegrableOn
          (fun x ↦ deriv (fun s ↦ φ (s, x)) t * ((1 - t) * f₀ x + t * f₁ x)) T ρ :=
        ((hf0_int.const_mul (1 - t)).fun_add (hf1_int.const_mul t)).bdd_mul
          (by simp_rw [hdt_eq]; exact (((hφ.continuous_fderiv (by simp)).comp
            (continuous_const.prodMk continuous_id)).clm_apply continuous_const
            ).aestronglyMeasurable) (ae_of_all _ (hdt_le t))
      have hx_int : IntegrableOn (fun x ↦ ⟪F x, ∇ (fun y ↦ φ (t, y)) x⟫_ℝ) T ρ :=
        (hF_int.norm.const_mul MDφ).mono'
          (hFm.aestronglyMeasurable.inner
            (hψ.1.continuous_gradient (by norm_num)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hdx_le t x) (norm_nonneg _)))
      have hae : ∀ᵐ x ∂ρ.restrict T,
          (ENNReal.ofReal ((1 - t) * f₀ x + t * f₁ x)).toReal • fderiv ℝ φ (t, x) (1, v t x) =
            deriv (fun s ↦ φ (s, x)) t * ((1 - t) * f₀ x + t * f₁ x) +
              ⟪F x, ∇ (fun y ↦ φ (t, y)) x⟫_ℝ := by
        filter_upwards [ae_restrict_mem hT, hpos t ht] with x hxT hpt
        rw [smul_eq_mul, ENNReal.toReal_ofReal hpt.le,
          show fderiv ℝ φ (t, x) (1, v t x) =
            deriv (fun s ↦ φ (s, x)) t + ⟪∇ (fun y ↦ φ (t, y)) x, v t x⟫_ℝ by
              rw [hdt_eq, hdx_eq, ← map_add]; simp, mul_add]
        congr 1; · ring
        · simp only [v, indicator_of_mem hxT, inner_smul_right, real_inner_comm (F x)]
          have hne := hpt.ne'; field_simp
      rw [integral_congr_ae hae, integral_add ht_int hx_int, hdiv _ hψ]
    rw [setIntegral_congr_fun measurableSet_Ioo hspace]
    have hprod1 : Integrable (fun q : ℝ × E ↦
        deriv (fun s ↦ φ (s, q.2)) q.1 * ((1 - q.1) * f₀ q.2 + q.1 * f₁ q.2))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ.restrict T)) := by
      have hcd : Continuous fun q : ℝ × E ↦ deriv (fun s ↦ φ (s, q.2)) q.1 := by
        simp_rw [hdt_eq]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      refine (((hf0_int.abs.fun_add hf1_int.abs).const_mul MDφ).comp_snd _).mono'
        (hcd.aestronglyMeasurable.mul
          (((continuous_const.sub continuous_fst).aestronglyMeasurable.mul
              (hf₀m.comp measurable_snd).aestronglyMeasurable).add
            (continuous_fst.aestronglyMeasurable.mul
              (hf₁m.comp measurable_snd).aestronglyMeasurable))) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with ⟨t, x⟩ ht
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul (hdt_le t x) ?_ (abs_nonneg _) ((norm_nonneg _).trans (hMDφ (0, 0)))
      rw [Real.norm_eq_abs]
      have h1 := abs_add_le ((1 - t) * f₀ x) (t * f₁ x)
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2.le), abs_of_nonneg ht.1.le] at h1
      dsimp only at ht ⊢; nlinarith [ht.1, ht.2, abs_nonneg (f₀ x), abs_nonneg (f₁ x)]
    have hprod2 : Integrable (fun q : ℝ × E ↦ (f₁ q.2 - f₀ q.2) * φ (q.1, q.2))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (ρ.restrict T)) :=
      (((hf1_int.fun_sub hf0_int).abs.const_mul Mφ).comp_snd _).mono'
        (((hf1_int.fun_sub hf0_int).aestronglyMeasurable.comp_snd).mul
          hφ.continuous.aestronglyMeasurable) (ae_of_all _ fun ⟨t, x⟩ ↦ by
            rw [norm_mul, Real.norm_eq_abs, mul_comm Mφ]
            exact mul_le_mul_of_nonneg_left (hMφ (t, x)) (abs_nonneg _))
    rw [integral_add hprod1.integral_prod_left hprod2.integral_prod_left,
      integral_integral_swap (f := fun t x ↦ deriv (fun s ↦ φ (s, x)) t *
        ((1 - t) * f₀ x + t * f₁ x)) hprod1,
      integral_integral_swap (f := fun t x ↦ (f₁ x - f₀ x) * φ (t, x)) hprod2]
    have hibp (x : E) :
        ∫ t in Ioo (0 : ℝ) 1, deriv (fun s ↦ φ (s, x)) t * ((1 - t) * f₀ x + t * f₁ x) =
          -∫ t in Ioo (0 : ℝ) 1, (f₁ x - f₀ x) * φ (t, x) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one]
      have h0 : φ (0, x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
        have := (hφs h).1; simp at this
      have h1 : φ (1, x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
        have := (hφs h).1; simp at this
      have hcu : Continuous fun s : ℝ ↦ deriv (fun r ↦ φ (r, x)) s := by
        simp_rw [hdt_eq]; exact ((hφ.continuous_fderiv (by simp)).comp
          (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      have hv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s ↦ (1 - s) * f₀ x + s * f₁ x) (f₁ x - f₀ x) t := fun t _ ↦
        ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (f₀ x)).fun_add
          ((hasDerivAt_id t).mul_const (f₁ x))).congr_deriv (by ring)
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv
        (fun t _ ↦ by rw [hdt_eq t x]; exact hdt_has t x)
        intervalIntegrable_const (hcu.intervalIntegrable 0 1)
      simp only [h0, h1, mul_zero, sub_zero] at hparts
      rw [show (∫ t in (0 : ℝ)..1, deriv (fun s ↦ φ (s, x)) t * ((1 - t) * f₀ x + t * f₁ x)) =
          ∫ t in (0 : ℝ)..1, ((1 - t) * f₀ x + t * f₁ x) * deriv (fun s ↦ φ (s, x)) t by
            congr 1; ext t; ring, hparts, zero_sub]
    rw [show ∫ x in T, (∫ t in Ioo (0 : ℝ) 1,
        deriv (fun s ↦ φ (s, x)) t * ((1 - t) * f₀ x + t * f₁ x)) ∂ρ =
        -∫ x in T, (∫ t in Ioo (0 : ℝ) 1, (f₁ x - f₀ x) * φ (t, x)) ∂ρ by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ hibp)]; linarith
  have hν0 : (ν 0 : Measure E) = μ₀ := by rw [hν_lin 0 (left_mem_Icc.2 zero_le_one)]; simp
  have hν1 : (ν 1 : Measure E) = μ₁ := by rw [hν_lin 1 (right_mem_Icc.2 zero_le_one)]; simp
  have : IsProbabilityMeasure (ν 0 : Measure E) := hν0 ▸ hprob₀
  have hbb := hce.wassersteinEDist_rpow_le hν_cont.continuousOn zero_le_one (p := 2)
    one_le_two ENNReal.ofNat_ne_top
  rwa [hν0, hν1, ENNReal.toReal_ofNat, sub_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul,
    hact_eq] at hbb

/-- **Peyré upper bound (`W_2 ≤ a^{-1/2} ‖f - g‖_{\dot{H}^{-1}(T)}`).** -/
theorem wassersteinEDist_two_le_inv_sqrt_mul_homogeneousSobolevDualENorm
    {ρ : Measure E} {T : Set E} (hT : MeasurableSet T) {f g : E → ℝ} {a : ℝ} (ha : 0 < a)
    (hfm : Measurable f) (hgm : Measurable g)
    (hfa : ∀ᵐ x ∂ρ.restrict T, a ≤ f x) (hga : ∀ᵐ x ∂ρ.restrict T, a ≤ g x)
    (hprob_f : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hprob_g : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x))) :
    TauCeti.wassersteinEDist 2
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) ≤
      ENNReal.ofReal (Real.sqrt a)⁻¹ * homogeneousSobolevDualENorm ρ T (fun x ↦ f x - g x) := by
  by_cases htop : homogeneousSobolevDualENorm ρ T (fun x ↦ f x - g x) = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 (Real.sqrt_pos.2 ha))).ne']
    exact le_top
  have hfin_T : IsFiniteMeasure (ρ.restrict T) := ⟨by
    have h1 : ENNReal.ofReal a * ρ T ≤ 1 := by
      rw [← setLIntegral_const]
      exact (lintegral_mono_ae (hfa.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)).trans_eq (by
        simpa [withDensity_apply _ MeasurableSet.univ] using
          measure_univ (μ := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    rw [Measure.restrict_apply_univ]
    have hle : ρ T ≤ (ENNReal.ofReal a)⁻¹ :=
      ((mul_le_mul_right h1 (ENNReal.ofReal a)⁻¹).trans_eq (mul_one _)).trans_eq' (by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top,
          one_mul])
    exact hle.trans_lt (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 ha))⟩
  have hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x := hfa.mono fun _ h ↦ ha.le.trans h
  have hg_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ g x := hga.mono fun _ h ↦ ha.le.trans h
  have hfin_w1 : IsFiniteMeasure ((ρ.restrict T).withDensity fun _ ↦ ENNReal.ofReal (1 : ℝ)) := by
    simpa [ENNReal.ofReal_one, withDensity_one] using hfin_T
  rw [homogeneousSobolevDualENorm_def] at htop ⊢
  obtain ⟨G, hGm, hGmem, hGnorm, hGdiv⟩ :=
    exists_memLp_inner_gradient_eq_integral_of_weightedSobolevENorm_ne_top aemeasurable_const
      ((integrableOn_of_probDensity hgm hg_nn hprob_g).fun_sub
        (integrableOn_of_probDensity hfm hf_nn hprob_f)) hfin_w1
      (by rwa [weightedHomogeneousSobolevDualENorm_sub_comm])
  have hwith1 : (ρ.restrict T).withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) = ρ.restrict T := by
    simp
  rw [hwith1] at hGmem hGnorm hGdiv
  have hsq_le :
      TauCeti.wassersteinEDist 2
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) ^ (2 : ℝ) ≤
        ENNReal.ofReal a⁻¹ *
          weightedHomogeneousSobolevDualENorm ρ T (fun _ ↦ 1) (fun x ↦ f x - g x) ^ (2 : ℝ) :=
    (wassersteinEDist_two_rpow_two_le_lintegral_linear_interpolation hT hfm hgm hf_nn hg_nn hprob_f
      hprob_g (fun t ht ↦ hfa.mp (hga.mono fun _ hgx hfx ↦ by nlinarith [ht.1, ht.2])) hGm
      hGdiv).trans <|
    (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal a⁻¹ * ∫⁻ x in T, ‖G x‖ₑ ^ (2 : ℝ) ∂ρ)
      measurableSet_Ioo fun t ht ↦ by
      rw [← lintegral_const_mul' (ENNReal.ofReal a⁻¹) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hfa.mp (hga.mono fun x hgx hfx ↦ ?_))
      have hge : a ≤ (1 - t) * f x + t * g x := by nlinarith [ht.1, ht.2]
      rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_inv_of_pos ha]; gcongr).trans_eq (by
        simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
        rw [weightedHomogeneousSobolevDualENorm_sub_comm, ← hGnorm,
          eLpNorm_two_eq_rpow_lintegral hGmem.aestronglyMeasurable, rpow_half_two])
  have hsqrt := ENNReal.rpow_le_rpow hsq_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [rpow_two_half, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_two_half,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_inv] at hsqrt

/-- **Peyré lower bound (`‖f - g‖_{\dot{H}^{-1}(T)} ≤ √b * W_2(μ_f, μ_g)`).** -/
theorem homogeneousSobolevDualENorm_le_sqrt_mul_wassersteinEDist_two
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {T : Set E} (hT : MeasurableSet T) (hTc : Convex ℝ T)
    {f g : E → ℝ} {b : ℝ} (hb : 0 < b) (hfm : Measurable f) (hgm : Measurable g)
    (hf_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂ρ.restrict T, 0 ≤ g x)
    (hfb : ∀ᵐ x ∂ρ.restrict T, f x ≤ b) (hgb : ∀ᵐ x ∂ρ.restrict T, g x ≤ b)
    (hprob_f : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hprob_g : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x))) :
    homogeneousSobolevDualENorm ρ T (fun x ↦ f x - g x) ≤
      ENNReal.ofReal (Real.sqrt b) *
        TauCeti.wassersteinEDist 2
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  set μf : Measure E := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)
  set μg : Measure E := (ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)
  by_cases hWtop : TauCeti.wassersteinEDist 2 μf μg = ∞
  · rw [hWtop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hb)).ne']; exact le_top
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine weightedHomogeneousSobolevDualENorm_le fun φ _ _ ↦ ?_
    have h0 : ∫ x in T, (f x - g x) * φ x ∂ρ = 0 := by
      simp_rw [fun x ↦ show φ x = φ 0 from congrArg φ (Subsingleton.elim x 0), integral_mul_const]
      rw [integral_sub (integrableOn_of_probDensity hfm hf_nn hprob_f)
        (integrableOn_of_probDensity hgm hg_nn hprob_g),
        setIntegral_eq_one_of_probDensity hfm hf_nn hprob_f,
        setIntegral_eq_one_of_probDensity hgm hg_nn hprob_g, sub_self, zero_mul]
    simp [h0]
  have hμf_ac : μf ≪ ρ := (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hμg_ac : μg ≪ ρ := (withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hrn_le {k : E → ℝ} (hkm : Measurable k) (hkb : ∀ᵐ x ∂ρ.restrict T, k x ≤ b) :
      ∀ᵐ x ∂ρ, ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (k x)).rnDeriv ρ x ≤
        ENNReal.ofReal b := by
    have hwd : (ρ.restrict T).withDensity (fun x ↦ ENNReal.ofReal (k x)) =
        ρ.withDensity (T.indicator fun x ↦ ENNReal.ofReal (k x)) := by
      ext s hs; rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
        setLIntegral_indicator hT, inter_comm]
    filter_upwards [hwd ▸ Measure.rnDeriv_withDensity ρ
      ((ENNReal.measurable_ofReal.comp hkm).indicator hT), (ae_restrict_iff' hT).1 hkb]
      with x hrx hkx
    rw [hrx]; by_cases hxT : x ∈ T
    · rw [indicator_of_mem hxT]; exact ENNReal.ofReal_le_ofReal (hkx hxT)
    · rw [indicator_of_notMem hxT]; exact bot_le
  have hμf_rn_le := hrn_le hfm hfb; have hμg_rn_le := hrn_le hgm hgb
  have hcost_ne_top :
      TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μf μg ≠ ∞ := by
    have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top μf μg
    rw [ENNReal.toReal_ofNat, funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
      TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top] at h2
    intro htop; have := ENNReal.rpow_ne_top_of_nonneg zero_le_two hWtop
    rw [h2, htop, ENNReal.mul_top two_ne_zero] at this; exact this rfl
  obtain ⟨u, hconv, _, hbot, hTopt, H, hH, hJac⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient_and_rnDeriv_ae_eq hμf_ac hμg_ac
      hcost_ne_top
  set G : E → E := ∇ fun x ↦ (u x).toReal; set D : Set E := interior {x | u x ≠ ⊤}
  have hGm : Measurable G := TauCeti.measurable_gradient _
  have hμf_D : ∀ᵐ x ∂μf, x ∈ D := mem_ae_iff.2 <| by
    rw [← Measure.setLIntegral_rnDeriv hμf_ac]
    exact (setLIntegral_eq_zero_iff measurableSet_interior.compl
      (Measure.measurable_rnDeriv _ _)).2
      (hJac.mono fun _ hx hxc ↦ by rw [hx, indicator_of_notMem hxc])
  have hG_T : ∀ᵐ x ∂μf, G x ∈ T := mem_ae_iff.2 <| by
    change μf (G ⁻¹' Tᶜ) = 0; rw [← Measure.map_apply hGm hT.compl, hTopt.toHasLaw.map_eq]
    exact mem_ae_iff.1 (withDensity_ae_mem hT g)
  have hG_rn_le : ∀ᵐ x ∂ρ, μf.rnDeriv ρ x ≠ 0 → μg.rnDeriv ρ (G x) ≤ ENNReal.ofReal b := by
    set B : Set E := {y | ENNReal.ofReal b < μg.rnDeriv ρ y}
    have hBm : MeasurableSet B := measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
    have hμfB : μf (G ⁻¹' B) = 0 := by
      rw [← Measure.map_apply hGm hBm, hTopt.toHasLaw.map_eq]
      exact hμg_ac (by simpa [B, not_le] using ae_iff.1 hμg_rn_le)
    rw [← Measure.setLIntegral_rnDeriv hμf_ac,
      setLIntegral_eq_zero_iff (hGm hBm) (Measure.measurable_rnDeriv _ _)] at hμfB
    filter_upwards [hμfB] with x hx hne; by_contra hlt; push Not at hlt; exact hne (hx hlt)
  have hμt_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      μf.map (fun x ↦ (1 - t) • x + t • G x) ≤ ENNReal.ofReal b • ρ.restrict T := by
    set Tt : E → E := fun x ↦ (1 - t) • x + t • G x
    have hTtm : Measurable Tt := (measurable_id.const_smul _).add (hGm.const_smul _)
    have hH' : ∀ᵐ x ∂ρ, x ∈ D → ∃ y,
        (fun p : E × E ↦ p.2 - y - H x (p.1 - x)) =o[TauCeti.subdifferentialNhds (innerₗ E) u x]
          fun p ↦ p.1 - x :=
      hH.mono fun _ hx hxD ↦ ⟨_, (hx (interior_subset hxD)).2⟩
    have hμt_ac := TauCeti.map_smul_add_smul_gradient_absolutelyContinuous ρ hconv hbot hμf_ac
      hμf_D ht.1.le ht.2
    have hμt_rn_le : ∀ᵐ y ∂ρ, (μf.map Tt).rnDeriv ρ y ≤ ENNReal.ofReal b := by
      let Φ : ℝ≥0∞ → ℝ≥0∞ := fun a ↦ if ENNReal.ofReal b < a then 1 else 0
      have hzero : ∫⁻ y, Φ ((μf.map Tt).rnDeriv ρ y) ∂ρ = 0 := by
        rw [TauCeti.lintegral_comp_rnDeriv_map_smul_add_smul_gradient ρ hconv hbot hH' hμf_ac
          hμf_D ht.1.le ht.2 (by simp [Φ])]
        refine le_antisymm ((lintegral_mono_ae ((ae_restrict_iff' measurableSet_interior).2 ?_))
          |>.trans_eq lintegral_zero) bot_le
        filter_upwards [hH, hJac, hμf_rn_le, hG_rn_le] with x hHx hJx hfx hGx hxD
        have hposH : (H x).IsPositive := (hHx (interior_subset hxD)).1
        have hJpos := hposH.det_one_sub_smul_id_add_smul_pos ht.1.le ht.2
        suffices hle : μf.rnDeriv ρ x /
            ENNReal.ofReal ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det ≤
              ENNReal.ofReal b by simp [Φ, not_lt.2 hle]
        by_cases hr0 : μf.rnDeriv ρ x = 0; · simp [hr0]
        · set r := (μf.rnDeriv ρ x).toReal; set s := (μg.rnDeriv ρ (G x)).toReal
          have hr_ne_top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfx
          have hr_pos := ENNReal.toReal_pos hr0 hr_ne_top
          have hr_le : r ≤ b := by
            simpa [ENNReal.toReal_ofReal hb.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hfx
          have hs_le : s ≤ b := by
            simpa [ENNReal.toReal_ofReal hb.le] using
              ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGx hr0)
          have hdet_nn : 0 ≤ (H x).det :=
            ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hposH).det_nonneg
          have hreq : r = (H x).det * s := by
            rw [indicator_of_mem hxD] at hJx
            have h := congrArg ENNReal.toReal hJx
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdet_nn] at h
          have hrb_le_det : r / b ≤ (H x).det := by rw [div_le_iff₀ hb]; nlinarith
          have hconc := LinearMap.concaveOn_det_rpow.2
            ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 ContinuousLinearMap.isPositive_id)
            ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 hposH)
            (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
          simp only [smul_eq_mul] at hconc
          have hrb_nn : 0 ≤ r / b := div_nonneg hr_pos.le hb.le
          have hinv_nn : 0 ≤ (finrank ℝ E : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
          have h1 : (r / b) ^ (finrank ℝ E : ℝ)⁻¹ ≤ 1 := by
            simpa using Real.rpow_le_rpow hrb_nn ((div_le_one hb).2 hr_le) hinv_nn
          have h2 := Real.rpow_le_rpow hrb_nn hrb_le_det hinv_nn
          have hpow_le : (r / b) ^ (finrank ℝ E : ℝ)⁻¹ ≤
              ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det ^ (finrank ℝ E : ℝ)⁻¹ :=
            (show (r / b) ^ (finrank ℝ E : ℝ)⁻¹ ≤ (1 - t) * 1 + t * (H x).det ^ (finrank ℝ E : ℝ)⁻¹
              by nlinarith [ht.1, ht.2]).trans (by simpa [ContinuousLinearMap.det] using hconc)
          have hrb_le_J : r / b ≤ ((1 - t) • ContinuousLinearMap.id ℝ E + t • H x).det := by
            have := pow_le_pow_left₀ (Real.rpow_nonneg hrb_nn _) hpow_le (finrank ℝ E)
            rwa [Real.rpow_inv_natCast_pow hrb_nn finrank_pos.ne',
              Real.rpow_inv_natCast_pow hJpos.le finrank_pos.ne'] at this
          rw [← ENNReal.ofReal_toReal hr_ne_top, ← ENNReal.ofReal_div_of_pos hJpos]
          exact ENNReal.ofReal_le_ofReal
            ((div_le_iff₀ hJpos).2 (by have := (div_le_iff₀ hb).1 hrb_le_J; linarith))
      filter_upwards [(lintegral_eq_zero_iff (Measurable.ite (measurableSet_lt measurable_const
        (Measure.measurable_rnDeriv _ _)) measurable_const measurable_const)).1 hzero] with y hy
      by_contra hlt; push Not at hlt; simp [hlt] at hy
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have hμt_Tc : (μf.map Tt) Tᶜ = 0 := by
      rw [Measure.map_apply hTtm hT.compl]
      exact measure_mono_null (t := {x | x ∈ T ∧ G x ∈ T}ᶜ) (fun _ hx hmem ↦
        hx (hTc hmem.1 hmem.2 (sub_nonneg.2 ht.2.le) ht.1.le (by ring)))
        (mem_ae_iff.1 ((withDensity_ae_mem hT f).and hG_T))
    calc (μf.map Tt) s ≤ (μf.map Tt) (s ∩ T) + (μf.map Tt) Tᶜ :=
          (by rw [inter_union_sdiff s T] : (μf.map Tt) s = (μf.map Tt) (s ∩ T ∪ s \ T)).trans_le <|
            (measure_union_le _ _).trans (by gcongr; exact sdiff_subset_compl _ _)
      _ = ∫⁻ y in s ∩ T, (μf.map Tt).rnDeriv ρ y ∂ρ := by
          rw [hμt_Tc, add_zero, Measure.setLIntegral_rnDeriv hμt_ac]
      _ ≤ (ENNReal.ofReal b • ρ.restrict T) s :=
          (lintegral_mono_ae (ae_restrict_of_ae hμt_rn_le)).trans_eq (by
            rw [setLIntegral_const, smul_apply, smul_eq_mul, Measure.restrict_apply hs])
  have hG_W2 : ∫⁻ x, ‖G x - x‖ₑ ^ (2 : ℝ) ∂μf = TauCeti.wassersteinEDist 2 μf μg ^ (2 : ℝ) := by
    have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top μf μg
    rw [ENNReal.toReal_ofNat, funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
      TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top, ← hTopt.transportMapCost_eq,
      TauCeti.transportMapCost_def, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top] at h2
    rw [h2]; exact lintegral_congr fun x ↦ by
      have hsub := TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two (x, G x)
      rwa [eDist_eq_eNorm_sub, ← eNorm_neg (x - G x), neg_sub] at hsub
  refine weightedHomogeneousSobolevDualENorm_le_of_pairing fun φ hφ ↦ ?_
  obtain ⟨Mφ, hMφ⟩ := hφ.2.1
  have hdiff_eq : ∫ x in T, (g x - f x) * φ x ∂ρ = ∫ x, (φ (G x) - φ x) ∂μf := by
    have hφG : Integrable (fun x ↦ φ (G x)) μf :=
      Integrable.of_bound (hφ.1.continuous.measurable.comp hGm).aestronglyMeasurable Mφ
        (ae_of_all _ fun _ ↦ hMφ _)
    have hφf : Integrable φ μf :=
      Integrable.of_bound hφ.1.continuous.aestronglyMeasurable Mφ (ae_of_all _ hMφ)
    rw [integral_sub hφG hφf, ← integral_map hGm.aemeasurable hφ.1.continuous.aestronglyMeasurable,
      hTopt.toHasLaw.map_eq, integral_withDensity_ofReal_eq hgm hg_nn,
      integral_withDensity_ofReal_eq hfm hf_nn, ← integral_sub
        (IsSmoothBoundedTest.integrableOn_mul (integrableOn_of_probDensity hgm hg_nn hprob_g) hφ)
        (IsSmoothBoundedTest.integrableOn_mul (integrableOn_of_probDensity hfm hf_nn hprob_f) hφ)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [show ‖∫ x in T, (f x - g x) * φ x ∂ρ‖ₑ = ‖∫ x in T, (g x - f x) * φ x ∂ρ‖ₑ by
    rw [show ∫ x in T, (f x - g x) * φ x ∂ρ = -(∫ x in T, (g x - f x) * φ x ∂ρ) by
      rw [← integral_neg]; congr 1; ext x; ring, eNorm_neg], hdiff_eq]
  have hftc_enorm (x : E) : ‖φ (G x) - φ x‖ₑ ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ φ ((1 - t) • x + t • G x)‖ₑ * ‖G x - x‖ₑ := by
    let γ (t : ℝ) : E := (1 - t) • x + t • G x
    have hcont : Continuous fun t : ℝ ↦ fderiv ℝ φ (γ t) (G x - x) :=
      ((hφ.1.continuous_fderiv (by norm_num)).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ φ (γ s)) (fun t _ ↦
      (hφ.1.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t
        (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const x).fun_add
          ((hasDerivAt_id t).smul_const (G x))).congr_deriv (by simp [neg_add_eq_sub])))
      (hcont.intervalIntegrable 0 1)
    simp only [γ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at hftc
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun _ ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _))
  have hDφm : Measurable (fderiv ℝ φ) := (hφ.1.continuous_fderiv (by norm_num)).measurable
  have hjoint : Measurable fun q : E × ℝ ↦
      ‖fderiv ℝ φ ((1 - q.2) • q.1 + q.2 • G q.1)‖ₑ * ‖G q.1 - q.1‖ₑ :=
    ((hDφm.comp (((measurable_const.sub measurable_snd).smul measurable_fst).add
      (measurable_snd.smul (hGm.comp measurable_fst)))).eNorm).mul
      ((hGm.comp measurable_fst).sub measurable_fst).eNorm
  refine ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hftc_enorm)).trans <|
    (lintegral_lintegral_swap hjoint.aemeasurable).trans_le <|
    (setLIntegral_mono' (g := fun _ ↦ (ENNReal.ofReal (Real.sqrt b) *
      TauCeti.wassersteinEDist 2 μf μg) * weightedDirichletEnergy ρ T (fun _ ↦ 1) φ ^ (1 / 2 : ℝ))
      measurableSet_Ioo fun t ht ↦ ?_).trans_eq (by simp)
  have hTtm : Measurable fun x ↦ (1 - t) • x + t • G x :=
    (measurable_id.const_smul _).add (hGm.const_smul _)
  have h2 : ∫⁻ x, ‖fderiv ℝ φ ((1 - t) • x + t • G x)‖ₑ ^ (2 : ℝ) ∂μf ≤
      ENNReal.ofReal b * weightedDirichletEnergy ρ T (fun _ ↦ 1) φ := by
    rw [← lintegral_map (hDφm.eNorm.pow_const 2) hTtm]
    exact (lintegral_mono' (hμt_le t ht) le_rfl).trans_eq (by
      rw [lintegral_smul_measure, smul_eq_mul, weightedDirichletEnergy_def]; simp)
  have h3 : (∫⁻ x, ‖fderiv ℝ φ ((1 - t) • x + t • G x)‖ₑ ^ (2 : ℝ) ∂μf) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt b) * weightedDirichletEnergy ρ T (fun _ ↦ 1) φ ^ (1 / 2 : ℝ) :=
    (ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow,
        ENNReal.ofReal_rpow_of_nonneg hb.le (by norm_num)])
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq μf Real.HolderConjugate.two_two
    ((hDφm.comp hTtm).eNorm).aemeasurable ((hGm.sub measurable_id).eNorm).aemeasurable).trans <|
    (by
      dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
      rw [hG_W2, rpow_two_half]; gcongr : _ ≤ (ENNReal.ofReal (Real.sqrt b) *
      weightedDirichletEnergy ρ T (fun _ ↦ 1) φ ^ (1 / 2 : ℝ)) *
        TauCeti.wassersteinEDist 2 μf μg).trans_eq (by ring)

/-- **Peyré's two-sided $W_2$–$\dot{H}^{-1}$ equivalence.** -/
theorem wassersteinEDist_two_comparison_homogeneousSobolevDualENorm
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {T : Set E} (hT : MeasurableSet T) (hTc : Convex ℝ T)
    {f g : E → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hfm : Measurable f) (hgm : Measurable g)
    (hfa : ∀ᵐ x ∂ρ.restrict T, a ≤ f x) (hga : ∀ᵐ x ∂ρ.restrict T, a ≤ g x)
    (hfb : ∀ᵐ x ∂ρ.restrict T, f x ≤ b) (hgb : ∀ᵐ x ∂ρ.restrict T, g x ≤ b)
    (hprob_f : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hprob_g : IsProbabilityMeasure ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x))) :
    ENNReal.ofReal (Real.sqrt b)⁻¹ * homogeneousSobolevDualENorm ρ T (fun x ↦ f x - g x) ≤
        TauCeti.wassersteinEDist 2
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) ∧
      TauCeti.wassersteinEDist 2
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
          ((ρ.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) ≤
        ENNReal.ofReal (Real.sqrt a)⁻¹ * homogeneousSobolevDualENorm ρ T (fun x ↦ f x - g x) :=
  ⟨(mul_le_mul_right (homogeneousSobolevDualENorm_le_sqrt_mul_wassersteinEDist_two hT hTc hb hfm hgm
      (hfa.mono fun _ h ↦ ha.le.trans h) (hga.mono fun _ h ↦ ha.le.trans h) hfb hgb hprob_f hprob_g)
      _).trans_eq (by
    have hsb := Real.sqrt_pos.2 hb
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hsb.le), inv_mul_cancel₀ hsb.ne',
      ENNReal.ofReal_one, one_mul]),
   wassersteinEDist_two_le_inv_sqrt_mul_homogeneousSobolevDualENorm hT ha hfm hgm
     hfa hga hprob_f hprob_g⟩

/-- **Connectedness sharpness counterexample.** On `T = [0, 1] ∪ [2, 3] ⊂ ℝ`, smooth probability
densities `f, g` bounded between `1/4` and `3/4` satisfy `W_2 < ∞` and
`‖f - g‖_{\dot{H}^{-1}} = ∞`. -/
theorem exists_disconnected_compact_wasserstein_lt_top_sobolev_top :
    let T : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc (2 : ℝ) 3
    IsCompact T ∧ ¬ IsConnected T ∧ 0 < volume T ∧
      ∃ f g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x ∈ T, (1 / 4 : ℝ) ≤ f x ∧ f x ≤ 3 / 4) ∧
        (∀ x ∈ T, (1 / 4 : ℝ) ≤ g x ∧ g x ≤ 3 / 4) ∧
        IsProbabilityMeasure ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
        IsProbabilityMeasure ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) ∧
        TauCeti.wassersteinEDist 2
          ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x))
          ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) < ∞ ∧
        homogeneousSobolevDualENorm volume T (fun x ↦ f x - g x) = ∞ := by
  let T : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc (2 : ℝ) 3
  have hT_comp : IsCompact T := isCompact_Icc.union isCompact_Icc
  let χ : ContDiffBump (5 / 2 : ℝ) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  have hχ1 (x : ℝ) (hx : x ∈ Icc (2 : ℝ) 3) : χ x = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2])
  have hχ0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : χ x = 0 := χ.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
  have hχ_fd0 (x : ℝ) (hx : x ∈ T) : fderiv ℝ χ x = 0 := by
    rcases hx with hx1 | hx2
    · have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
        (isOpen_Iio.mem_nhds (by linarith [hx1.2] : x < 3 / 2)) fun y hy ↦ χ.zero_of_le_dist (by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [mem_Iio.1 hy])]; linarith [mem_Iio.1 hy])
      rw [hev.fderiv_eq]; simp
    · have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 x] 1 := Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds ⟨by linarith [hx2.1], by linarith [hx2.2]⟩)
        fun y (hy : y ∈ Ioo (7 / 4) (13 / 4)) ↦ χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hy.1, hy.2])
      rw [hev.fderiv_eq]; simp
  let f : ℝ → ℝ := fun _ ↦ 1 / 2; let g : ℝ → ℝ := fun x ↦ 1 / 4 + (1 / 2) * χ x
  have hdisj : Disjoint (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hvolT : volume T = 2 := by rw [measure_union hdisj measurableSet_Icc]; simp; norm_num
  have hprob_f :
      IsProbabilityMeasure ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (f x)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; simp only [f]
    rw [lintegral_const, Measure.restrict_apply_univ, hvolT, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num⟩
  have hprob_g :
      IsProbabilityMeasure ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (g x)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      Measure.restrict_union hdisj measurableSet_Icc, lintegral_add_measure,
      show ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (g x) = ENNReal.ofReal (1 / 4) by
        rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ ENNReal.ofReal (1 / 4))
          fun x hx ↦ by simp [g, hχ0 x hx]]; simp,
      show ∫⁻ x in Icc (2 : ℝ) 3, ENNReal.ofReal (g x) = ENNReal.ofReal (3 / 4) by
        rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ ENNReal.ofReal (3 / 4))
          fun x hx ↦ by simp only [g, hχ1 x hx, mul_one]; norm_num]
        simp [Real.volume_Icc]; norm_num,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hfm_mom (k : ℝ → ℝ)
      (_ : IsProbabilityMeasure ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (k x))) :
      TauCeti.HasFiniteMoment 2 ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal (k x)) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 hT_comp.isBounded
      (withDensity_ae_mem hT_comp.measurableSet k)
  refine ⟨hT_comp, fun hconn ↦ by
    rcases hconn.isPreconnected.Icc_subset (Or.inl ⟨le_rfl, zero_le_one⟩)
      (Or.inr ⟨by norm_num, le_rfl⟩) (show (3 / 2 : ℝ) ∈ Icc 0 3 by norm_num) with
      ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith,
    by rw [hvolT]; norm_num, f, g, contDiff_const,
    contDiff_const.add (contDiff_const.mul (χ.contDiff (n := (⊤ : ℕ∞)))),
    fun _ _ ↦ ⟨by norm_num [f], by norm_num [f]⟩, fun x hx ↦ by
      rcases hx with hx1 | hx2 <;> [simp [g, hχ0 x hx1]; simp [g, hχ1 x hx2]] <;> norm_num,
    hprob_f, hprob_g,
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hfm_mom f hprob_f)).1 (hfm_mom g hprob_g)).lt_top, ?_⟩
  have hEχ : weightedDirichletEnergy volume T (fun _ ↦ 1) (χ : ℝ → ℝ) = 0 :=
    le_antisymm ((setLIntegral_mono' hT_comp.measurableSet fun x hx ↦ by
      simp [hχ_fd0 x hx]).trans_eq lintegral_zero) bot_le
  have hint_ne : ∫ x in T, (f x - g x) * χ x ≠ 0 := by
    have hcont : Continuous fun x ↦ (f x - g x) * χ x :=
      ((continuous_const.sub (continuous_const.add (continuous_const.mul χ.continuous))).mul
        χ.continuous)
    rw [setIntegral_union hdisj measurableSet_Icc
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)
      (hcont.continuousOn.integrableOn_compact isCompact_Icc),
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hχ0 x hx],
      setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ -(1 / 4 : ℝ))
        fun x hx ↦ by simp only [f, g, hχ1 x hx, mul_one]; norm_num]; simp; norm_num
  refine eq_top_of_forall_real_mul_le (eNorm_ne_zero.2 hint_ne) eNorm_ne_top fun r hr ↦ ?_
  have hle := le_weightedHomogeneousSobolevDualENorm (μ := volume) (T := T) (w := fun _ ↦ 1)
    (h := fun x ↦ f x - g x) ((isSmoothBoundedTest_of_contDiff_hasCompactSupport
      (χ.contDiff (n := 2)) χ.hasCompactSupport).const_smul r) (by
      rw [weightedDirichletEnergy_of_mul_nonneg volume T _
        ((χ.contDiff (n := 1)).differentiable one_ne_zero) hr, hEχ, mul_zero]; exact zero_le_one)
  rwa [setIntegral_mul_const_smul, eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg hr] at hle

end PeyreComparison

end MeasureTheory

end

end
