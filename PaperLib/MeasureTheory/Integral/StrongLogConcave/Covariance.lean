/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.OneDimVariance
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Conditional Brascamp--Lieb Variance Bound for Strongly Log-Concave Measures

This file proves the multivariate conditional Brascamp--Lieb covariance bound for strongly
log-concave probability measures restricted to measurable convex sets, by projecting along unit
directions via Prékopa--Leindler marginal preservation and applying the one-dimensional bound
`MeasureTheory.variance_le_inv_of_logConcave_mul_exp`. It also provides an exact Gaussian
equality witness and a Laplace family counterexample showing that strict strong convexity
`0 < κ` is sharp.

## Main declarations

* `MeasureTheory.StrongConvexOn.condVariance_inner_le`: **Conditional Brascamp--Lieb inequality**.
  If `V : E → ℝ` is `κ`-strongly convex (`0 < κ`), `P : Set E` is measurable and convex with
  `0 < logConcaveMeasure V P`, and `b = (logConcaveMeasure V P).toReal⁻¹ • ∫ x in P, x ∂ρ`, then
  `(ρ P).toReal⁻¹ * ∫ x in P, ⟪x - b, v⟫ ^ 2 ∂ρ ≤ ‖v‖ ^ 2 / κ` for every `v : E`.
* `MeasureTheory.StrongConvexOn.variance_inner_logConcaveMeasure_le`: unconditional directional
  Brascamp--Lieb variance bound (`P = Set.univ`).
* `MeasureTheory.condVariance_inner_quadratic_eq`: concrete witness showing exact equality
  `‖v‖ ^ 2 / κ` for the quadratic potential `V(x) = (κ / 2) * x ^ 2` on `ℝ`.
* `MeasureTheory.exists_laplace_variance_gt`: sharpness counterexample showing that strict strong
  convexity `0 < κ` cannot be weakened to mere convexity (`κ = 0`), via `V_ε(x) = ε * |x|`.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Multivariate Conditional Brascamp--Lieb Variance Bound -/

section Multivariate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Conditional Brascamp--Lieb variance bound**: let `V : E → ℝ` satisfy
`StrongConvexOn Set.univ κ V` (`0 < κ`), and let `P : Set E` be a measurable convex set with
`0 < logConcaveMeasure V P`. Writing `ρ = logConcaveMeasure V` and
`b = (ρ P).toReal⁻¹ • ∫ x in P, x ∂ρ` for the conditional barycenter on `P`, every direction
`v : E` satisfies
`(ρ P).toReal⁻¹ * ∫ x in P, ⟪x - b, v⟫ ^ 2 ∂ρ ≤ ‖v‖ ^ 2 / κ`. -/
theorem StrongConvexOn.condVariance_inner_le {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {P : Set E}
    (hPm : MeasurableSet P) (hPc : Convex ℝ P) (hPpos : 0 < logConcaveMeasure V P) (v : E) :
    (logConcaveMeasure V P).toReal⁻¹ *
        ∫ x in P, ⟪x - (logConcaveMeasure V P).toReal⁻¹ • ∫ y in P, y ∂(logConcaveMeasure V), v⟫ ^ 2
          ∂(logConcaveMeasure V) ≤
      ‖v‖ ^ 2 / κ := by
  by_cases hv : v = 0
  · subst hv; simp
  set ρ := logConcaveMeasure V
  have hρ_prob : IsProbabilityMeasure ρ := hV.isProbabilityMeasure_logConcaveMeasure hκ
  have hP_ne_top : ρ P ≠ (∞ : ℝ≥0∞) := measure_ne_top ρ P
  have hP_toReal_pos : 0 < (ρ P).toReal := ENNReal.toReal_pos hPpos.ne' hP_ne_top
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  set ρP : Measure E := (ρ P)⁻¹ • ρ.restrict P
  have hρP_prob : IsProbabilityMeasure ρP := by
    refine ⟨?_⟩
    simp only [ρP, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hPpos.ne' hP_ne_top
  set f := logConcaveDensity V
  have hf_cont : Continuous f := hV.continuous_logConcaveDensity
  have hZ_pos : 0 < logConcavePartition V := hV.logConcavePartition_pos hκ
  -- Joint function `F(t, y) = P.indicator (exp (-(V x - (κ/2) ⟪x, e⟫^2))) (y + t • e)`.
  set F : ℝ × (ℝ ∙ e)ᗮ → ℝ≥0∞ := fun p ↦
    P.indicator (fun x : E ↦ ENNReal.ofReal (Real.exp (-(V x - (κ / 2) * ⟪x, e⟫ ^ 2))))
      ((p.2 : E) + p.1 • e)
  have hF_meas : Measurable F := by
    have hmap : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ (p.2 : E) + p.1 • e) :=
      ((continuous_subtypeVal.comp continuous_snd).add
        (continuous_fst.smul continuous_const)).measurable
    have hinner : Measurable (fun x : E ↦
        ENNReal.ofReal (Real.exp (-(V x - (κ / 2) * ⟪x, e⟫ ^ 2)))) :=
      (Real.continuous_exp.comp (hV.continuous_of_univ.sub (continuous_const.mul
        ((continuous_id.inner continuous_const).pow 2))).neg).measurable.ennreal_ofReal
    exact (hinner.indicator hPm).comp hmap
  have hy_orth_fn : ∀ y : (ℝ ∙ e)ᗮ, ⟪(y : E), e⟫ = 0 := fun y ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (ℝ ∙ e) (y : E)).mp y.property e
      (Submodule.subset_span (Set.mem_singleton e))
  have hy_inner_fn : ∀ (t : ℝ) (y : (ℝ ∙ e)ᗮ), ⟪(y : E) + t • e, e⟫ = t := fun t y ↦ by
    rw [inner_add_left, hy_orth_fn y, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, he]
    simp
  -- `F` is jointly `TauCeti.LogConcave` on `ℝ × (ℝ ∙ e)ᗮ`.
  have hF_lc : TauCeti.LogConcave F := by
    let mapLin : ℝ × (ℝ ∙ e)ᗮ →ₗ[ℝ] E :=
      { toFun := fun p ↦ (p.2 : E) + p.1 • e
        map_add' := fun p q ↦ by simp [add_smul]; abel
        map_smul' := fun c p ↦ by simp [smul_add, smul_smul] }
    have hconv_pot : ConvexOn ℝ Set.univ (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
        V (mapLin p) - (κ / 2) * ⟪mapLin p, e⟫ ^ 2) := by
      have hdecomp : (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ V (mapLin p) - (κ / 2) * ⟪mapLin p, e⟫ ^ 2) =
          fun p ↦ (V (mapLin p) - (κ / 2) * ‖mapLin p‖ ^ 2) + (κ / 2) * ‖(p.2 : E)‖ ^ 2 := by
        ext ⟨t, y⟩
        have hval : mapLin (t, y) = (y : E) + t • e := rfl
        have hnorm : ‖(y : E) + t • e‖ ^ 2 = ‖(y : E)‖ ^ 2 + t ^ 2 :=
          TauCeti.norm_add_smul_sq e he y t
        rw [hval, hy_inner_fn t y, hnorm]
        ring
      rw [hdecomp]
      have h1 : ConvexOn ℝ Set.univ (fun x : E ↦ V x - (κ / 2) * ‖x‖ ^ 2) :=
        strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hV
      have h1' : ConvexOn ℝ Set.univ (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
          V (mapLin p) - (κ / 2) * ‖mapLin p‖ ^ 2) :=
        h1.comp_linearMap mapLin
      have h2 : ConvexOn ℝ Set.univ (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ (κ / 2) * ‖(p.2 : E)‖ ^ 2) := by
        have hsq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) :=
          (convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2
        let lin2 : ℝ × (ℝ ∙ e)ᗮ →ₗ[ℝ] E := (ℝ ∙ e)ᗮ.subtype.comp (LinearMap.snd ℝ ℝ (ℝ ∙ e)ᗮ)
        have hcomp : ConvexOn ℝ Set.univ (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ ‖(p.2 : E)‖ ^ 2) :=
          hsq.comp_linearMap lin2
        exact hcomp.smul (half_pos hκ).le
      exact h1'.add h2
    have hlc_exp : TauCeti.LogConcave (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
        ENNReal.ofReal (Real.exp (-(V (mapLin p) - (κ / 2) * ⟪mapLin p, e⟫ ^ 2)))) :=
      TauCeti.logConcave_ofReal_exp_iff.mpr hconv_pot.neg
    have hP_pre : Convex ℝ (mapLin ⁻¹' P) := hPc.linear_preimage mapLin
    have hlc_ind : TauCeti.LogConcave ((mapLin ⁻¹' P).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
      (TauCeti.logConcave_indicator_iff one_ne_zero).mpr hP_pre
    have heq : F = fun p ↦ (mapLin ⁻¹' P).indicator (fun _ ↦ (1 : ℝ≥0∞)) p *
        ENNReal.ofReal (Real.exp (-(V (mapLin p) - (κ / 2) * ⟪mapLin p, e⟫ ^ 2))) := by
      ext p
      have hval : mapLin p = (p.2 : E) + p.1 • e := rfl
      by_cases hp : (p.2 : E) + p.1 • e ∈ P
      · simp [F, hval, hp]
      · simp [F, hval, hp]
    rw [heq]
    exact hlc_ind.mul hlc_exp
  -- Apply Prékopa--Leindler marginal preservation.
  set G : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y : (ℝ ∙ e)ᗮ, F (t, y) ∂volume
  have hG_lc : TauCeti.LogConcave G :=
    hF_lc.lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume (ℝ ∙ e)ᗮ h0 h1) hF_meas
  have hG_meas : Measurable G := hF_meas.lintegral_prod_right'
  have hG_lt_top : ∀ t : ℝ, G t < (∞ : ℝ≥0∞) := by
    intro t
    obtain ⟨x₀, hx₀, _⟩ := hV.existsUnique_isMinOn_univ hκ
    have hbound : ∀ y : (ℝ ∙ e)ᗮ, F (t, y) ≤
        ENNReal.ofReal (Real.exp (-V x₀ + (κ / 2) * t ^ 2) *
          Real.exp (-(κ / 2) * ‖(y : E) + t • e - x₀‖ ^ 2)) := by
      intro y
      have hquad := hV.le_of_isMinOn_univ hx₀ ((y : E) + t • e)
      have hle : F (t, y) ≤
          ENNReal.ofReal (Real.exp (-(V ((y : E) + t • e) - (κ / 2) * t ^ 2))) := by
        simp only [F]
        by_cases hmem : (y : E) + t • e ∈ P
        · simp [hmem, hy_inner_fn t y]
        · simp [hmem]
      refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine (lintegral_mono hbound).trans_lt ?_
    set y₀ : (ℝ ∙ e)ᗮ := Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ x₀
    have hnorm_ge : ∀ y : (ℝ ∙ e)ᗮ, ‖y - y₀‖ ^ 2 ≤ ‖(y : E) + t • e - x₀‖ ^ 2 := by
      intro y
      have hx₀_split : x₀ = (y₀ : E) + ⟪x₀, e⟫ • e := by
        have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := (ℝ ∙ e)) x₀
        have hspan : Submodule.starProjection (ℝ ∙ e) x₀ = ⟪x₀, e⟫ • e := by
          rw [Submodule.starProjection_unit_singleton ℝ he x₀, real_inner_comm]
        have horth_eq : (y₀ : E) = Submodule.starProjection (ℝ ∙ e)ᗮ x₀ := rfl
        rw [hspan, ← horth_eq] at h1
        simpa [add_comm] using h1.symm
      have hproj_eq : (y : E) + t • e - x₀ =
          ((y - y₀ : (ℝ ∙ e)ᗮ) : E) + (t - ⟪x₀, e⟫) • e := by
        conv_lhs => rw [hx₀_split]
        simp [sub_smul]; abel
      rw [hproj_eq, TauCeti.norm_add_smul_sq e he (y - y₀) (t - ⟪x₀, e⟫)]
      nlinarith
    have hquad_sc : StrongConvexOn Set.univ κ (fun y : (ℝ ∙ e)ᗮ ↦ (κ / 2) * ‖y - y₀‖ ^ 2) := by
      rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
      have hlin : (fun y : (ℝ ∙ e)ᗮ ↦ (κ / 2) * ‖y - y₀‖ ^ 2 - (κ / 2) * ‖y‖ ^ 2) =
          fun y ↦ -(κ * ⟪y, y₀⟫) + (κ / 2) * ‖y₀‖ ^ 2 := by
        ext y
        rw [norm_sub_sq_real]
        ring
      rw [hlin]
      refine ⟨convex_univ, fun a _ b _ α β _ _ hαβ ↦ ?_⟩
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      have hβ' : β = 1 - α := by linarith
      rw [hβ']; ring_nf; exact le_rfl
    have hint_y : Integrable (fun y : (ℝ ∙ e)ᗮ ↦
        Real.exp (-V x₀ + (κ / 2) * t ^ 2) * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2)) volume := by
      have h1 := (hquad_sc.integrable_exp_neg hκ).const_mul (Real.exp (-V x₀ + (κ / 2) * t ^ 2))
      simpa only [neg_mul] using h1
    refine (lintegral_mono fun (y : (ℝ ∙ e)ᗮ) ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hnorm_ge y] :
          -(κ / 2) * ‖(y : E) + t • e - x₀‖ ^ 2 ≤ -(κ / 2) * ‖y - y₀‖ ^ 2))
        (Real.exp_pos _).le)).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  -- 1D marginal density `p : ℝ → ℝ` of `x ↦ ⟪x, e⟫` under `ρP`.
  set c_norm : ℝ := ((ρ P).toReal * logConcavePartition V)⁻¹
  have hc_norm_pos : 0 < c_norm := inv_pos.mpr (mul_pos hP_toReal_pos hZ_pos)
  set p : ℝ → ℝ := fun t ↦ c_norm * Real.exp (-(κ / 2) * t ^ 2) * (G t).toReal
  have hp_meas : Measurable p :=
    (measurable_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))).measurable).mul hG_meas.ennreal_toReal
  have hp_nn : ∀ t, 0 ≤ p t := fun t ↦ by positivity
  have hinner_meas : Measurable (fun x : E ↦ ⟪x, e⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hmap_eq :
      ρP.map (fun x : E ↦ ⟪x, e⟫) = volume.withDensity (fun t ↦ ENNReal.ofReal (p t)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hinner_meas hs, withDensity_apply _ hs]
    simp only [ρP, smul_apply, smul_eq_mul, Measure.restrict_apply (hinner_meas hs)]
    rw [show ρ ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P) =
        ∫⁻ x : E, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
          (fun x ↦ ENNReal.ofReal (f x)) x ∂volume by
      rw [show ρ = logConcaveMeasure V from rfl, logConcaveMeasure_def,
        withDensity_apply _ ((hinner_meas hs).inter hPm),
        ← lintegral_indicator ((hinner_meas hs).inter hPm)]]
    have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
    have hprod_eq : ∫⁻ x : E, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
          (fun x ↦ ENNReal.ofReal (f x)) x ∂volume =
        ∫⁻ t : ℝ, ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
          (fun x ↦ ENNReal.ofReal (f x)) ((y : E) + t • e) ∂volume ∂volume := by
      have h1 := hmp.lintegral_comp_emb
        (TauCeti.orthogonalLineEquiv e he).toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator (fun x ↦ ENNReal.ofReal (f x)) x)
      rw [← h1, lintegral_prod_symm]
      · simp_rw [TauCeti.orthogonalLineEquiv_apply]
      · exact ((hf_cont.measurable.ennreal_ofReal.indicator
          ((hinner_meas hs).inter hPm)).comp
          (TauCeti.orthogonalLineEquiv e he).continuous.measurable).aemeasurable
    rw [hprod_eq, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hPpos.ne'),
      ← lintegral_indicator hs]
    refine lintegral_congr fun t ↦ ?_
    by_cases hts : t ∈ s
    · rw [Set.indicator_of_mem hts]
      have hslice : ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
            (fun x ↦ ENNReal.ofReal (f x)) ((y : E) + t • e) ∂volume =
          ENNReal.ofReal ((logConcavePartition V)⁻¹ * Real.exp (-(κ / 2) * t ^ 2)) * G t := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
        refine lintegral_congr fun y ↦ ?_
        by_cases hmem : (y : E) + t • e ∈ P
        · have hmem_inter : (y : E) + t • e ∈ (fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P :=
            ⟨by simpa only [mem_preimage, hy_inner_fn t y] using hts, hmem⟩
          simp only [Set.indicator_of_mem hmem_inter, F, Set.indicator_of_mem hmem,
            hy_inner_fn t y]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [f, logConcaveDensity_def, mul_assoc, ← Real.exp_add]
          congr 2; ring
        · have hnot_inter : (y : E) + t • e ∉ (fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P := fun h ↦ hmem h.2
          simp only [Set.indicator_of_notMem hnot_inter, F, Set.indicator_of_notMem hmem, mul_zero]
      rw [hslice]
      have hinvP : (ρ P)⁻¹ = ENNReal.ofReal (ρ P).toReal⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hP_toReal_pos, ENNReal.ofReal_toReal hP_ne_top]
      rw [hinvP, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hP_toReal_pos.le),
        ← ENNReal.ofReal_toReal (hG_lt_top t).ne, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [p, c_norm, mul_inv]; ring
    · rw [Set.indicator_of_notMem hts]
      have hzero : ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ⟪x, e⟫) ⁻¹' s ∩ P).indicator
            (fun x ↦ ENNReal.ofReal (f x)) ((y : E) + t • e) ∂volume = 0 := by
        refine (lintegral_eq_zero_iff' ?_).mpr (.of_forall fun y ↦ ?_)
        · exact ((hf_cont.measurable.ennreal_ofReal.indicator ((hinner_meas hs).inter hPm)).comp
            ((continuous_subtypeVal.add continuous_const).measurable)).aemeasurable
        · simp [Set.indicator, hy_inner_fn t y, hts]
      rw [hzero, mul_zero]
  have hp_int : ∫ t : ℝ, p t = 1 := by
    have hprob_map : IsProbabilityMeasure (volume.withDensity (fun t ↦ ENNReal.ofReal (p t))) := by
      rw [← hmap_eq]
      exact (Measure.isProbabilityMeasure_map_iff hinner_meas.aemeasurable).mpr hρP_prob
    have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (p t) = 1 := by
      have := hprob_map.measure_univ
      simpa [withDensity_apply _ MeasurableSet.univ] using this
    have hp_integrable : Integrable p volume := by
      refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun t ↦ ‖p t‖ₑ) = fun t ↦ ENNReal.ofReal (p t) := by
        ext t; exact Real.eNorm_eq_ofReal (hp_nn t)
      rw [heq, hlint]; exact ENNReal.one_lt_top
    have h1 := ofReal_integral_eq_lintegral_ofReal hp_integrable (.of_forall hp_nn)
    rw [hlint] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  have hp_lc : TauCeti.LogConcave
      (fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * p t)) := by
    have heq : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((κ / 2) * t ^ 2) * p t)) =
        (fun _ ↦ ENNReal.ofReal c_norm) * G := by
      ext t
      have hcancel : Real.exp ((κ / 2) * t ^ 2) * p t = c_norm * (G t).toReal := by
        simp only [p]
        have : Real.exp ((κ / 2) * t ^ 2) * Real.exp (-(κ / 2) * t ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp ((κ / 2) * t ^ 2) * (c_norm * Real.exp (-(κ / 2) * t ^ 2) * (G t).toReal)
            = c_norm * (Real.exp ((κ / 2) * t ^ 2) * Real.exp (-(κ / 2) * t ^ 2)) *
                (G t).toReal := by ring
          _ = c_norm * (G t).toReal := by rw [this, mul_one]
      simp only [Pi.mul_apply, hcancel, ENNReal.ofReal_mul hc_norm_pos.le,
        ENNReal.ofReal_toReal (hG_lt_top t).ne]
    rw [heq]
    exact (TauCeti.logConcave_const (ENNReal.ofReal c_norm)).mul hG_lc
  have h1d : variance (id : ℝ → ℝ) (ρP.map (fun x : E ↦ ⟪x, e⟫)) ≤ κ⁻¹ := by
    rw [hmap_eq]
    exact variance_le_inv_of_logConcave_mul_exp hκ hp_meas hp_nn hp_int hp_lc
  rw [variance_id_map hinner_meas.aemeasurable,
    variance_eq_integral hinner_meas.aemeasurable] at h1d
  set b : E := (ρ P).toReal⁻¹ • ∫ y in P, y ∂ρ
  have hmean_e : ∫ x : E, ⟪x, e⟫ ∂ρP = ⟪b, e⟫ := by
    have hint_id : Integrable (id : E → E) (ρ.restrict P) :=
      ((hV.memLp_id_two_logConcaveMeasure hκ).integrable one_le_two).restrict
    simp only [ρP, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have hcomm : ∫ x in P, ⟪x, e⟫ ∂ρ = ⟪∫ y in P, y ∂ρ, e⟫ := by
      have h := (innerSL ℝ e).integral_comp_comm hint_id
      simp only [innerSL_apply_apply, id_eq] at h
      simpa only [real_inner_comm] using h
    rw [hcomm]
    simp only [b, inner_smul_left, RCLike.conj_to_real]
  have hvar_e : (ρ P).toReal⁻¹ * ∫ x in P, ⟪x - b, e⟫ ^ 2 ∂ρ ≤ κ⁻¹ := by
    rw [hmean_e] at h1d
    simp only [ρP, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h1d
    simpa only [inner_sub_left] using h1d
  have hv_eq : v = ‖v‖ • e := by
    simp only [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hscale : ∀ x : E, ⟪x - b, v⟫ ^ 2 = ‖v‖ ^ 2 * ⟪x - b, e⟫ ^ 2 := fun x ↦ by
    conv_lhs => rw [hv_eq]
    rw [inner_smul_right, mul_pow]
  simp_rw [hscale, integral_const_mul]
  calc (ρ P).toReal⁻¹ * (‖v‖ ^ 2 * ∫ x in P, ⟪x - b, e⟫ ^ 2 ∂ρ)
      = ‖v‖ ^ 2 * ((ρ P).toReal⁻¹ * ∫ x in P, ⟪x - b, e⟫ ^ 2 ∂ρ) := by ring
    _ ≤ ‖v‖ ^ 2 * κ⁻¹ := mul_le_mul_of_nonneg_left hvar_e (sq_nonneg _)
    _ = ‖v‖ ^ 2 / κ := by rw [div_eq_mul_inv]

/-- **Unconditional Brascamp--Lieb directional variance bound**: for a `κ`-strongly convex
potential `V : E → ℝ` (`0 < κ`), the variance of `x ↦ ⟪x, v⟫` under `logConcaveMeasure V` is at
most `‖v‖ ^ 2 / κ`. -/
theorem StrongConvexOn.variance_inner_logConcaveMeasure_le {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (v : E) :
    variance (fun x : E ↦ ⟪x, v⟫) (logConcaveMeasure V) ≤ ‖v‖ ^ 2 / κ := by
  have : IsProbabilityMeasure (logConcaveMeasure V) :=
    hV.isProbabilityMeasure_logConcaveMeasure hκ
  have h := hV.condVariance_inner_le hκ MeasurableSet.univ convex_univ (by simp) v
  simp only [measure_univ, ENNReal.toReal_one, inv_one, one_mul, one_smul,
    Measure.restrict_univ] at h
  have hint_id : Integrable (id : E → E) (logConcaveMeasure V) :=
    (hV.memLp_id_two_logConcaveMeasure hκ).integrable one_le_two
  have hmeas : Measurable (fun x : E ↦ ⟪x, v⟫) :=
    (continuous_id'.inner continuous_const).measurable
  rw [variance_eq_integral hmeas.aemeasurable]
  have hmean : ∫ x : E, ⟪x, v⟫ ∂(logConcaveMeasure V) =
      ⟪∫ y : E, y ∂(logConcaveMeasure V), v⟫ := by
    have hcomm := (innerSL ℝ v).integral_comp_comm hint_id
    simp only [innerSL_apply_apply, id_eq] at hcomm
    simpa only [real_inner_comm] using hcomm
  rw [hmean]
  simpa only [inner_sub_left] using h

end Multivariate

/-! ### Concrete Witness and Sharpness Counterexample -/

section Witnesses

/-- **Concrete witness (Gaussian equality)**: for the `κ`-strongly convex quadratic potential
`V(x) = (κ / 2) * x ^ 2` on `ℝ` (`0 < κ`), `logConcaveMeasure V = gaussianReal 0 ⟨κ⁻¹, _⟩` and the
conditional Brascamp--Lieb inequality on `P = Set.univ` holds with exact equality `‖v‖ ^ 2 / κ`. -/
theorem condVariance_inner_quadratic_eq {κ : ℝ} (hκ : 0 < κ) (v : ℝ) :
    StrongConvexOn Set.univ κ (fun x : ℝ ↦ (κ / 2) * x ^ 2) ∧
      (logConcaveMeasure (fun x : ℝ ↦ (κ / 2) * x ^ 2) Set.univ).toReal⁻¹ *
          ∫ x in Set.univ,
            ⟪x - (logConcaveMeasure (fun x : ℝ ↦ (κ / 2) * x ^ 2) Set.univ).toReal⁻¹ •
              ∫ y in Set.univ, y ∂(logConcaveMeasure (fun x : ℝ ↦ (κ / 2) * x ^ 2)), v⟫ ^ 2
            ∂(logConcaveMeasure (fun x : ℝ ↦ (κ / 2) * x ^ 2)) =
        ‖v‖ ^ 2 / κ := by
  set V : ℝ → ℝ := fun x ↦ (κ / 2) * x ^ 2
  have hV : StrongConvexOn Set.univ κ V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have : (fun x : ℝ ↦ V x - κ / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp [V, Real.norm_eq_abs, sq_abs]
    rw [this]; exact convexOn_const 0 convex_univ
  refine ⟨hV, ?_⟩
  set v0 : ℝ≥0 := ⟨κ⁻¹, by positivity⟩
  have hv0_coe : (v0 : ℝ) = κ⁻¹ := rfl
  have hv0 : v0 ≠ 0 := by
    intro h
    have h0 : (v0 : ℝ) = 0 := by simp [h]
    rw [hv0_coe] at h0
    exact (inv_pos.mpr hκ).ne' h0
  have hZ : logConcavePartition V = Real.sqrt (2 * Real.pi * (v0 : ℝ)) := by
    rw [logConcavePartition_def]
    have h1 : (fun x : ℝ ↦ Real.exp (-V x)) = fun x ↦ Real.exp (-(κ / 2) * x ^ 2) := by
      ext x; simp [V, neg_mul]
    rw [h1, integral_gaussian, hv0_coe]
    congr 1; field_simp [hκ.ne']
  have hmeas_eq : logConcaveMeasure V = gaussianReal 0 v0 := by
    rw [logConcaveMeasure_def, gaussianReal_of_var_ne_zero 0 hv0, gaussianPDF_def]
    congr 1; ext x
    simp only [logConcaveDensity_def, gaussianPDFReal, hZ, V, sub_zero, hv0_coe]
    congr 2; field_simp [hκ.ne']
  rw [hmeas_eq]
  simp only [measure_univ, ENNReal.toReal_one, inv_one, one_mul, one_smul, Measure.restrict_univ,
    integral_id_gaussianReal, sub_zero, RCLike.inner_apply, conj_trivial]
  have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v0) = κ⁻¹ := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := v0)
    rw [variance_eq_integral measurable_id.aemeasurable] at h1
    simp only [id_eq, integral_id_gaussianReal, sub_zero, hv0_coe] at h1
    exact h1
  have hpull : (fun x : ℝ ↦ (v * x) ^ 2) = fun x ↦ v ^ 2 * x ^ 2 := by ext x; ring
  rw [hpull, integral_const_mul, hvar, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]

/-- **Sharpness counterexample (`κ = 0` fails)**: the Laplace family `V_ε(x) = ε * |x|` (`ε > 0`)
satisfies `StrongConvexOn Set.univ 0 V_ε` (convex, not strongly convex), defines a valid
probability measure `logConcaveMeasure V_ε`, and has variance `2 / ε ^ 2`, which is unbounded as
`ε → 0⁺`. Thus strict positivity `0 < κ` is essential for a uniform variance bound. -/
theorem exists_laplace_variance_gt (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ StrongConvexOn Set.univ 0 (fun x : ℝ ↦ ε * |x|) ∧
      IsProbabilityMeasure (logConcaveMeasure (fun x : ℝ ↦ ε * |x|)) ∧
      C < variance (id : ℝ → ℝ) (logConcaveMeasure (fun x : ℝ ↦ ε * |x|)) := by
  set ε : ℝ := (Real.sqrt (max C 0 + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  set V : ℝ → ℝ := fun x ↦ ε * |x|
  have hV0 : StrongConvexOn Set.univ 0 V := by
    rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
    have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ ε * |x|) := by
      simpa only [Real.norm_eq_abs, smul_eq_mul] using (convexOn_univ_norm (E := ℝ)).smul hε.le
    simpa only [V, zero_div, zero_mul, sub_zero] using h1
  -- Helper: even integrable-on-`Ioi 0` functions are integrable on `ℝ` with double integral.
  have heven_int : ∀ {g : ℝ → ℝ}, (∀ x, g (-x) = g x) → IntegrableOn g (Ioi (0 : ℝ)) →
      Integrable g volume ∧ ∫ x : ℝ, g x = 2 * ∫ x in Ioi (0 : ℝ), g x := by
    intro g hg_even hg_pos
    have hg_neg : IntegrableOn g (Iic (0 : ℝ)) := by
      have h1 : Integrable (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator g (-x)) volume :=
        ((integrable_indicator_iff measurableSet_Ioi).mpr hg_pos).comp_neg
      have hIio : IntegrableOn g (Iio (0 : ℝ)) := by
        rw [← integrable_indicator_iff measurableSet_Iio]
        refine h1.congr (.of_forall fun x ↦ ?_)
        simp only [Set.indicator, mem_Iio, mem_Ioi, Left.neg_pos_iff]
        split_ifs <;> simp [hg_even]
      simpa only [IntegrableOn, restrict_Iio_eq_restrict_Iic] using hIio
    have hg_all : Integrable g volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi]
      exact hg_neg.union hg_pos
    have hsplit : ∫ x : ℝ, g x = (∫ x in Iic (0 : ℝ), g x) + ∫ x in Ioi (0 : ℝ), g x := by
      rw [← setIntegral_univ, ← Iic_union_Ioi,
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_neg hg_pos]
    have hIic_eq : ∫ x in Iic (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g x := by
      rw [← restrict_Iio_eq_restrict_Iic, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (fun x ↦ (Ioi (0 : ℝ)).indicator g x) volume]
      congr 1; ext x
      simp only [Set.indicator, mem_Iio, mem_Ioi, Left.neg_pos_iff]
      split_ifs <;> simp [hg_even]
    exact ⟨hg_all, by linarith⟩
  have hint_pos0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-ε * x)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
  have hI0 : ∫ x in Ioi (0 : ℝ), Real.exp (-ε * x) = ε⁻¹ := by
    have h1 := integral_exp_mul_Ioi (a := -ε) (neg_lt_zero.mpr hε) 0
    simpa [neg_mul, mul_zero, Real.exp_zero] using h1
  have hpos_V : IntegrableOn (fun x : ℝ ↦ Real.exp (-V x)) (Ioi 0) :=
    hint_pos0.congr_fun (fun x (hx : 0 < x) ↦ by simp [V, abs_of_pos hx, neg_mul])
      measurableSet_Ioi
  have ⟨hint_exp, hZ_eq⟩ := heven_int (g := fun x : ℝ ↦ Real.exp (-V x)) (fun x ↦ by simp [V])
    hpos_V
  have hZ : logConcavePartition V = 2 * ε⁻¹ := by
    rw [logConcavePartition_def, hZ_eq, ← hI0]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [V, abs_of_pos hx, neg_mul]
  have hprob : IsProbabilityMeasure (logConcaveMeasure V) := by
    refine ⟨?_⟩
    rw [logConcaveMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hZpos : 0 < logConcavePartition V := by rw [hZ]; positivity
    have hdens_int : Integrable (logConcaveDensity V) volume := by
      rw [logConcaveDensity_def]; exact hint_exp.const_mul _
    have hnn : ∀ x, 0 ≤ logConcaveDensity V x := fun x ↦ by
      rw [logConcaveDensity_def]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hdens_int (.of_forall hnn)]
    simp only [logConcaveDensity_def, integral_const_mul]
    rw [← logConcavePartition_def, inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]
  have hint_sq_pos : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-ε * x)) (Ioi 0) := by
    have hhalf : IntegrableOn (fun x : ℝ ↦ Real.exp (-(ε / 2) * x)) (Ioi 0) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hε)) 0
    refine (hhalf.const_mul (8 / ε ^ 2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : ((ε / 2) * x) ^ 2 / (2 : ℕ).factorial ≤ Real.exp ((ε / 2) * x) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 2
    have hsq_le : x ^ 2 ≤ (8 / ε ^ 2) * Real.exp ((ε / 2) * x) := by
      simp only [Nat.factorial_two, Nat.cast_ofNat] at hfac
      have h1 : (ε ^ 2 / 8) * x ^ 2 ≤ Real.exp ((ε / 2) * x) := by
        calc (ε ^ 2 / 8) * x ^ 2 = ((ε / 2) * x) ^ 2 / 2 := by ring
          _ ≤ Real.exp ((ε / 2) * x) := hfac
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 / ε ^ 2)
      have hcancel : (8 / ε ^ 2) * ((ε ^ 2 / 8) * x ^ 2) = x ^ 2 := by
        field_simp [hε.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos (-ε * x)).le
    have hexp : Real.exp ((ε / 2) * x) * Real.exp (-ε * x) = Real.exp (-(ε / 2) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show (8 / ε ^ 2) * Real.exp ((ε / 2) * x) * Real.exp (-ε * x) =
      (8 / ε ^ 2) * Real.exp (-(ε / 2) * x) by rw [mul_assoc, hexp]]
  have hI2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-ε * x) = 2 * ε⁻¹ ^ 3 := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / ε + 2 * u / ε ^ 2 + 2 / ε ^ 3) * Real.exp (-ε * u))
          (x ^ 2 * Real.exp (-ε * x)) x := by
      intro x _
      have hpoly : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / ε + 2 * u / ε ^ 2 + 2 / ε ^ 3))
          (-(2 * x / ε + 2 / ε ^ 2)) x := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / ε) (2 * x / ε) x := by
          convert (hasDerivAt_pow 2 x).div_const ε using 1; ring
        have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u / ε ^ 2) (2 / ε ^ 2) x := by
          have h2' := ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const (ε ^ 2)
          convert h2' using 1
          · ext u; simp
          · ring
        have h3 := ((h1.add h2).add (hasDerivAt_const x (2 / ε ^ 3))).neg
        convert h3 using 1
        ring
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-ε * u)) (-ε * Real.exp (-ε * x)) x := by
        have h1 : HasDerivAt (fun u : ℝ ↦ -ε * u) (-ε) x := by
          simpa using (hasDerivAt_id x).const_mul (-ε)
        simpa [mul_comm] using h1.exp
      convert hpoly.mul hexp using 1
      field_simp [hε.ne']; ring
    have htend : Tendsto (fun u : ℝ ↦ -(u ^ 2 / ε + 2 * u / ε ^ 2 + 2 / ε ^ 3) * Real.exp (-ε * u))
        atTop (𝓝 0) := by
      have hpow (k : ℕ) : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-ε * u)) atTop (𝓝 0) := by
        have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have hcomp : Tendsto (fun u : ℝ ↦ (ε * u) ^ k * Real.exp (-(ε * u))) atTop (𝓝 0) :=
          h0.comp (tendsto_id.const_mul_atTop hε)
        have hdiv := hcomp.div_const (ε ^ k)
        simp only [zero_div] at hdiv
        refine hdiv.congr fun u ↦ ?_
        rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k hε.ne'), neg_mul]
      have hsum : Tendsto (fun u : ℝ ↦
          -(ε⁻¹ * (u ^ 2 * Real.exp (-ε * u)) +
            (2 / ε ^ 2) * (u ^ 1 * Real.exp (-ε * u)) +
            (2 / ε ^ 3) * (u ^ 0 * Real.exp (-ε * u)))) atTop (𝓝 0) := by
        have h1 := ((hpow 2).const_mul ε⁻¹).add ((hpow 1).const_mul (2 / ε ^ 2))
        have h2 := (h1.add ((hpow 0).const_mul (2 / ε ^ 3))).neg
        simpa using h2
      refine hsum.congr fun u ↦ ?_; ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_sq_pos htend]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, zero_add,
      Real.exp_zero, mul_one, sub_neg_eq_add]
    field_simp [hε.ne']
  have hpos_sq : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-V x)) (Ioi 0) :=
    hint_sq_pos.congr_fun (fun x (hx : 0 < x) ↦ by simp [V, abs_of_pos hx, neg_mul])
      measurableSet_Ioi
  have ⟨_, hM2_eq⟩ := heven_int (g := fun x : ℝ ↦ x ^ 2 * Real.exp (-V x))
    (fun x ↦ by simp [V]) hpos_sq
  have hM2 : ∫ x : ℝ, x ^ 2 * Real.exp (-V x) = 4 * ε⁻¹ ^ 3 := by
    rw [hM2_eq]
    have hIoi_eq : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-V x) = 2 * ε⁻¹ ^ 3 := by
      rw [← hI2]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [V, abs_of_pos hx, neg_mul]
    linarith
  have hdens_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (logConcaveDensity V x)) := by
    have : logConcaveDensity V = fun x ↦ (logConcavePartition V)⁻¹ * Real.exp (-V x) :=
      funext (logConcaveDensity_apply V)
    rw [this]; fun_prop
  have hmean0 : ∫ x : ℝ, x ∂(logConcaveMeasure V) = 0 := by
    have hZpos : 0 < logConcavePartition V := by rw [hZ]; positivity
    rw [logConcaveMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hdens_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hnn : ∀ x, 0 ≤ logConcaveDensity V x := fun x ↦ by
      rw [logConcaveDensity_def]; positivity
    simp_rw [ENNReal.toReal_ofReal (hnn _), logConcaveDensity_def, smul_eq_mul, mul_assoc,
      integral_const_mul]
    have hodd : ∫ x : ℝ, Real.exp (-V x) * x = 0 := by
      have h1 : ∫ x : ℝ, Real.exp (-V (-x)) * (-x) = ∫ x : ℝ, Real.exp (-V x) * x :=
        integral_neg_eq_self (fun x ↦ Real.exp (-V x) * x) volume
      have h2 : (fun x : ℝ ↦ Real.exp (-V (-x)) * (-x)) = fun x ↦ -(Real.exp (-V x) * x) := by
        ext x; simp [V]
      rw [h2, integral_neg] at h1
      linarith
    rw [hodd, mul_zero]
  have hvar_eq : variance (id : ℝ → ℝ) (logConcaveMeasure V) = 2 * ε⁻¹ ^ 2 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hmean0, sub_zero]
    have hZpos : 0 < logConcavePartition V := by rw [hZ]; positivity
    rw [logConcaveMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hdens_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hnn : ∀ x, 0 ≤ logConcaveDensity V x := fun x ↦ by
      rw [logConcaveDensity_def]; positivity
    simp_rw [ENNReal.toReal_ofReal (hnn _), logConcaveDensity_def, smul_eq_mul, mul_assoc,
      integral_const_mul]
    have hcomm : (fun x : ℝ ↦ Real.exp (-V x) * x ^ 2) = fun x ↦ x ^ 2 * Real.exp (-V x) := by
      ext x; ring
    rw [hcomm, hM2, hZ]
    field_simp [hε.ne']; ring
  refine ⟨ε, hε, hV0, hprob, ?_⟩
  rw [hvar_eq]
  have hinv_sq : ε⁻¹ ^ 2 = max C 0 + 1 := by
    simp only [ε, inv_inv, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ max C 0 + 1)]
  rw [hinv_sq]
  linarith [le_max_left C 0, le_max_right C 0]

end Witnesses

end MeasureTheory
