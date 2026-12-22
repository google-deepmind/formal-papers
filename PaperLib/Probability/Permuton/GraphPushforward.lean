module

public import PaperLib.Probability.Permuton.Empirical
public import PaperLib.Probability.Permuton.OrderFunction
public import PaperLib.Probability.Permuton.Wasserstein

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Graph Permuton Pushforward Convergence and Empirical Step Approximation

This module establishes the equivalence between `L^p(unitUniformMeasure)` convergence (`1 ≤ p < ∞`)
and weak convergence of graph measures `graphMeasure φ = unitUniformMeasure.map (fun x ↦ (x, φ x))`
for measurable `[0, 1]`-valued functions, defines the piecewise constant empirical step function
`empiricalStepFun σ` for `σ : Equiv.Perm (Fin n)` (`n ≥ 1`), and proves the explicit `1 / n`
`1`-Wasserstein bound between `graphMeasure (empiricalStepFun σ)` and
`(empiricalPermuton σ).toMeasure`.

## Main declarations

* `ProbabilityTheory.hasFiniteMoment_graphMeasure`,
  `ProbabilityTheory.wassersteinEDist_graphMeasure_le_eLpNorm`:
  finite moments of `[0, 1]`-valued graph measures and `W_p` bound by `L^p(unitUniformMeasure)`.
* `ProbabilityTheory.tfae_tendsto_graphMeasure_eLpNorm`,
  `ProbabilityTheory.tendsto_graphMeasure_iff_eLpNorm`:
  three-way equivalence between `L^p` convergence for some `1 ≤ p < ∞`, `L^p` convergence for all
  `1 ≤ p < ∞`, and weak convergence of graph measures in `ProbabilityMeasure (ℝ × ℝ)`.
* `ProbabilityTheory.empiricalStepFun`, `ProbabilityTheory.empiricalStepFun_eq_on_Ioc`,
  `ProbabilityTheory.empiricalStepFun_mem_Icc`, `ProbabilityTheory.measurable_empiricalStepFun`,
  `ProbabilityTheory.wassersteinEDist_graphMeasure_empiricalStepFun_le`,
  `ProbabilityTheory.tendsto_empiricalPermuton_of_tendsto_eLpNorm_empiricalStepFun`:
  empirical step function, its `[0, 1]` bounds and measurability, `1 / n` Wasserstein-1
  approximation of empirical permutons, and induced weak convergence corollary.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace ProbabilityTheory

/-- Any measurable function `φ : ℝ → ℝ` taking values in `[0, 1]` almost everywhere under
`unitUniformMeasure` defines a graph measure with finite `p`-th moment for all `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_graphMeasure {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_mem : ∀ᵐ x ∂unitUniformMeasure, φ x ∈ Set.Icc (0 : ℝ) 1) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (graphMeasure φ) := by
  have hprob : IsProbabilityMeasure (graphMeasure φ) := isProbabilityMeasure_graphMeasure hφ
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
    (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (0, 0)
    (isCompact_Icc.prod isCompact_Icc).isBounded ?_
  rw [graphMeasure_def]
  refine (ae_map_iff (measurable_id.prodMk hφ).aemeasurable
    (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
  filter_upwards [ae_mem_Icc_unitUniformMeasure, hφ_mem] with x hx1 hx2
  exact ⟨hx1, hx2⟩

/-- `W_p` distance between two graph measures is bounded above by the `L^p(unitUniformMeasure)`
seminorm of `f - g`. -/
theorem wassersteinEDist_graphMeasure_le_eLpNorm {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p (graphMeasure f) (graphMeasure g) ≤
      eLpNorm (fun x ↦ f x - g x) p unitUniformMeasure := by
  rw [graphMeasure_def, graphMeasure_def]
  have hle := TauCeti.wassersteinEDist_map_le_eLpNorm (p := p)
    unitUniformMeasure.isCoupling_diagonalCoupling
    (measurable_id.prodMk hf).aestronglyMeasurable
    (measurable_id.prodMk hg).aestronglyMeasurable
  dsimp only [id_eq] at hle
  refine hle.trans_eq ?_
  have hdiag : (fun z : ℝ × ℝ ↦ z.1) =ᵐ[unitUniformMeasure.diagonalCoupling] fun z ↦ z.2 := by
    rw [← unitUniformMeasure.measurePreserving_diagonal.map_eq]
    exact (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_snd)).mpr (.of_forall fun _ ↦ rfl)
  have hcongr : (fun z : ℝ × ℝ ↦ edist (z.1, f z.1) (z.2, g z.2)) =ᵐ[
      unitUniformMeasure.diagonalCoupling] fun z ↦ (‖f z.1 - g z.1‖ₑ : ℝ≥0∞) := by
    filter_upwards [hdiag] with z hz
    rw [← hz, edist_dist, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
    dsimp only
    exact (Real.eNorm_eq_ofReal_abs (f z.1 - g z.1)).symm
  rw [eLpNorm_congr_ae hcongr,
    eLpNorm_eNorm (fun z : ℝ × ℝ ↦ f z.1 - g z.1)
      ((hf.sub hg).comp measurable_fst).aestronglyMeasurable]
  exact eLpNorm_comp_measurePreserving (hf.sub hg).aestronglyMeasurable
    unitUniformMeasure.isCoupling_diagonalCoupling.measurePreserving_fst

/-- **Pushforward convergence equivalence**: for measurable `[0, 1]`-valued functions along a
filter `F`, convergence in `L^p(unitUniformMeasure)` for some `1 ≤ p < ∞`, convergence in `L^p`
for all `1 ≤ p < ∞`, and weak convergence of graph measures in `ProbabilityMeasure (ℝ × ℝ)` are
equivalent. -/
theorem tfae_tendsto_graphMeasure_eLpNorm {ι : Type*} {F : Filter ι}
    {fs : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hfs : ∀ i, Measurable (fs i))
    (hf_mem : ∀ᵐ x ∂unitUniformMeasure, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfs_mem : ∀ i, ∀ᵐ x ∂unitUniformMeasure, fs i x ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE [
      ∃ p : ℝ≥0∞, 1 ≤ p ∧ p ≠ ∞ ∧
        Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) p unitUniformMeasure) F (𝓝 0),
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) p unitUniformMeasure) F (𝓝 0),
      Tendsto (fun i ↦ @Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (fs i))
          (isProbabilityMeasure_graphMeasure (hfs i)))
        F (𝓝 (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
          (isProbabilityMeasure_graphMeasure hf)))] := by
  tfae_have 1 → 2 := by
    rintro ⟨p, hp1, hp_top, hp_lim⟩ r hr1 hr_top
    have hl1 : Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) 1 unitUniformMeasure) F (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp_lim (fun _ ↦ zero_le)
        fun i ↦ eLpNorm_le_eLpNorm_of_exponent_le hp1
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
    have hr_one : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr1
    have hpow : Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) r unitUniformMeasure ^ r.toReal)
        F (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1 (fun _ ↦ zero_le)
        fun i ↦ ?_
      have hmeas_diff : AEStronglyMeasurable (fun x ↦ fs i x - f x) unitUniformMeasure :=
        ((hfs i).sub hf).aestronglyMeasurable
      rw [eLpNorm_eq_eLpNorm' (zero_lt_one.trans_le hr1).ne' hr_top hmeas_diff,
        ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr_pos,
        eLpNorm_one_eq_lintegral_eNorm hmeas_diff]
      refine lintegral_mono_ae ?_
      filter_upwards [hfs_mem i, hf_mem] with x hfx hx
      have hle : ‖fs i x - f x‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one, abs_le]
        exact ⟨by linarith [hfx.1, hx.2], by linarith [hfx.2, hx.1]⟩
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge hle hr_one
    have hinv : Tendsto (fun t : ℝ≥0∞ ↦ t ^ (r.toReal⁻¹)) (𝓝 0) (𝓝 0) := by
      simpa [ENNReal.zero_rpow_of_pos (inv_pos.mpr hr_pos)] using
        (ENNReal.continuous_rpow_const (y := r.toReal⁻¹)).tendsto 0
    refine (hinv.comp hpow).congr fun i ↦ ?_
    simp only [Function.comp_apply, ← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne',
      ENNReal.rpow_one]
  tfae_have 2 → 3 := by
    intro hall
    have hl1 := hall 1 le_rfl ENNReal.one_ne_top
    let μW : TauCeti.WassersteinSpace 1 (ℝ × ℝ) :=
      TauCeti.WassersteinSpace.mk
        (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
          (isProbabilityMeasure_graphMeasure hf))
        (by
          rw [@Measure.coe_toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
            (isProbabilityMeasure_graphMeasure hf)]
          exact hasFiniteMoment_graphMeasure hf hf_mem 1)
    let μWs : ι → TauCeti.WassersteinSpace 1 (ℝ × ℝ) := fun i ↦
      TauCeti.WassersteinSpace.mk
        (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (fs i))
          (isProbabilityMeasure_graphMeasure (hfs i)))
        (by
          rw [@Measure.coe_toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (fs i))
            (isProbabilityMeasure_graphMeasure (hfs i))]
          exact hasFiniteMoment_graphMeasure (hfs i) (hfs_mem i) 1)
    have hW : Tendsto μWs F (𝓝 μW) := by
      rw [tendsto_iff_edist_tendsto_0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1 (fun _ ↦ zero_le)
        fun i ↦ ?_
      dsimp only [μW, μWs]
      rw [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk,
        TauCeti.WassersteinSpace.coe_mk,
        @Measure.coe_toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (fs i))
          (isProbabilityMeasure_graphMeasure (hfs i)),
        @Measure.coe_toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
          (isProbabilityMeasure_graphMeasure hf)]
      exact wassersteinEDist_graphMeasure_le_eLpNorm (hfs i) hf 1
    have hweak := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μW).comp hW
    simpa only [Function.comp_def, μW, μWs, TauCeti.WassersteinSpace.coe_mk] using hweak
  tfae_have 3 → 1 := by
    intro hweak
    refine ⟨2, one_le_two, ENNReal.ofNat_ne_top, ?_⟩
    have hf_int : Integrable f unitUniformMeasure := by
      refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
      filter_upwards [hf_mem] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
    have hsq_tendsto : Tendsto (fun i ↦ ∫ x, (fs i x - f x) ^ 2 ∂unitUniformMeasure) F (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε6 : 0 < ε / 6 := by linarith
      obtain ⟨g, hg_int, _⟩ := hf_int.exists_boundedContinuous_integral_sub_le hε6
      let φ₁ : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun p ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ) ^ 2) (by fun_prop) 1 fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (Set.projIcc 0 1 zero_le_one p.2).property.1
            (Set.projIcc 0 1 zero_le_one p.2).property.2
      let φ₂ : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun p ↦ g p.1 * (Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ))
        ((g.continuous.comp continuous_fst).mul
          (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd)))
        ‖g‖ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (g.norm_coe_le_norm p.1) ?_ (abs_nonneg _) (norm_nonneg g)).trans_eq
            (mul_one _)
          rw [abs_of_nonneg (Set.projIcc 0 1 zero_le_one p.2).property.1]
          exact (Set.projIcc 0 1 zero_le_one p.2).property.2
      have hlim1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) φ₁
      have hlim2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) φ₂
      simp only [Measure.coe_toProbabilityMeasure] at hlim1 hlim2
      have hint_sq (u : ℝ → ℝ) (hu : Measurable u)
          (hu_mem : ∀ᵐ x ∂unitUniformMeasure, u x ∈ Set.Icc (0 : ℝ) 1) :
          ∫ p : ℝ × ℝ, φ₁ p ∂graphMeasure u = ∫ x, u x ^ 2 ∂unitUniformMeasure := by
        rw [graphMeasure_def,
          integral_map (by fun_prop : Measurable (fun x : ℝ ↦ (x, u x))).aemeasurable
            φ₁.continuous.aestronglyMeasurable]
        refine integral_congr_ae (hu_mem.mono fun x hx ↦ ?_)
        change (Set.projIcc 0 1 zero_le_one (u x) : ℝ) ^ 2 = u x ^ 2
        rw [Set.projIcc_of_mem zero_le_one hx]
      have hint_mul (u : ℝ → ℝ) (hu : Measurable u)
          (hu_mem : ∀ᵐ x ∂unitUniformMeasure, u x ∈ Set.Icc (0 : ℝ) 1) :
          ∫ p : ℝ × ℝ, φ₂ p ∂graphMeasure u = ∫ x, g x * u x ∂unitUniformMeasure := by
        rw [graphMeasure_def,
          integral_map (by fun_prop : Measurable (fun x : ℝ ↦ (x, u x))).aemeasurable
            φ₂.continuous.aestronglyMeasurable]
        refine integral_congr_ae (hu_mem.mono fun x hx ↦ ?_)
        change g x * (Set.projIcc 0 1 zero_le_one (u x) : ℝ) = g x * u x
        rw [Set.projIcc_of_mem zero_le_one hx]
      filter_upwards [hlim1 (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 3)),
        hlim2 (Metric.ball_mem_nhds _ hε6)] with i hi1 hi2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hfs2_int : Integrable (fun x ↦ fs i x ^ 2) unitUniformMeasure :=
        Integrable.of_bound ((hfs i).pow_const 2).aestronglyMeasurable 1 <|
          (hfs_mem i).mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hx.1 hx.2
      have hf2_int : Integrable (fun x ↦ f x ^ 2) unitUniformMeasure :=
        Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1 <|
          hf_mem.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hx.1 hx.2
      have hff_int : Integrable (fun x ↦ f x * (fs i x - f x)) unitUniformMeasure :=
        Integrable.of_bound (hf.mul ((hfs i).sub hf)).aestronglyMeasurable 1 <|
          (hf_mem.and (hfs_mem i)).mono fun x ⟨hx, hfx⟩ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            refine (mul_le_mul (by rw [abs_of_nonneg hx.1]; exact hx.2)
              (abs_le.mpr ⟨by linarith [hfx.1, hx.2], by linarith [hfx.2, hx.1]⟩)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hfg_diff : Integrable (fun x ↦ (f x - g x) * (fs i x - f x)) unitUniformMeasure :=
        (hf_int.sub (g.integrable _)).mul_bdd (c := 1) ((hfs i).sub hf).aestronglyMeasurable <|
          (hf_mem.and (hfs_mem i)).mono fun x ⟨hx, hfx⟩ ↦ by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hfx.1, hx.2], by linarith [hfx.2, hx.1]⟩
      have hgf_int : Integrable (fun x ↦ g x * fs i x) unitUniformMeasure :=
        (g.integrable _).mul_bdd (c := 1) (hfs i).aestronglyMeasurable <|
          (hfs_mem i).mono fun x hfx ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hfx.1]; exact hfx.2
      have hgf_int' : Integrable (fun x ↦ g x * f x) unitUniformMeasure :=
        (g.integrable _).mul_bdd (c := 1) hf.aestronglyMeasurable <|
          hf_mem.mono fun x hx ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
      have hexp : ∫ x, (fs i x - f x) ^ 2 ∂unitUniformMeasure =
          (∫ x, fs i x ^ 2 ∂unitUniformMeasure - ∫ x, f x ^ 2 ∂unitUniformMeasure) -
            2 * (∫ x, (f x - g x) * (fs i x - f x) ∂unitUniformMeasure +
              (∫ x, g x * fs i x ∂unitUniformMeasure - ∫ x, g x * f x ∂unitUniformMeasure)) := by
        have h1 : (fun x ↦ (fs i x - f x) ^ 2) =
            fun x ↦ (fs i x ^ 2 - f x ^ 2) - 2 * (f x * (fs i x - f x)) := by ext x; ring
        have h2 : (fun x ↦ f x * (fs i x - f x)) =
            fun x ↦ (f x - g x) * (fs i x - f x) + (g x * fs i x - g x * f x) := by ext x; ring
        have hs1 : Integrable (fun x ↦ fs i x ^ 2 - f x ^ 2) unitUniformMeasure :=
          hfs2_int.sub hf2_int
        have hs2 : Integrable (fun x ↦ 2 * (f x * (fs i x - f x))) unitUniformMeasure :=
          hff_int.const_mul 2
        have hs3 : Integrable (fun x ↦ g x * fs i x - g x * f x) unitUniformMeasure :=
          hgf_int.sub hgf_int'
        rw [h1, integral_sub hs1 hs2, integral_sub hfs2_int hf2_int, integral_const_mul, h2,
          integral_add hfg_diff hs3, integral_sub hgf_int hgf_int']
      have herr1 : |∫ x, fs i x ^ 2 ∂unitUniformMeasure - ∫ x, f x ^ 2 ∂unitUniformMeasure| <
          ε / 3 := by
        rw [← hint_sq (fs i) (hfs i) (hfs_mem i), ← hint_sq f hf hf_mem]
        simpa [Real.dist_eq] using hi1
      have herr2 : |∫ x, g x * fs i x ∂unitUniformMeasure - ∫ x, g x * f x ∂unitUniformMeasure| <
          ε / 6 := by
        rw [← hint_mul (fs i) (hfs i) (hfs_mem i), ← hint_mul f hf hf_mem]
        simpa [Real.dist_eq] using hi2
      have herr3 : |∫ x, (f x - g x) * (fs i x - f x) ∂unitUniformMeasure| ≤ ε / 6 := by
        have hle_ae : (fun x ↦ |(f x - g x) * (fs i x - f x)|) ≤ᵐ[unitUniformMeasure]
            fun x ↦ |f x - g x| := by
          filter_upwards [hf_mem, hfs_mem i] with x hx hfx
          rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
          exact ⟨by linarith [hfx.1, hx.2], by linarith [hfx.2, hx.1]⟩
        exact abs_integral_le_integral_abs.trans
          ((integral_mono_ae hfg_diff.abs (hf_int.sub (g.integrable _)).abs hle_ae).trans hg_int)
      have herr_tot : ∫ x, (fs i x - f x) ^ 2 ∂unitUniformMeasure < ε := by
        have h1 : ∫ x, fs i x ^ 2 ∂unitUniformMeasure - ∫ x, f x ^ 2 ∂unitUniformMeasure <
            ε / 3 := (abs_lt.mp herr1).2
        have h2 : -(ε / 6) < ∫ x, g x * fs i x ∂unitUniformMeasure -
            ∫ x, g x * f x ∂unitUniformMeasure := (abs_lt.mp herr2).1
        have h3 : -(ε / 6) ≤ ∫ x, (f x - g x) * (fs i x - f x) ∂unitUniformMeasure :=
          (abs_le.mp herr3).1
        rw [hexp]
        linarith
      exact herr_tot
    have heLp : ∀ i, eLpNorm (fun x ↦ fs i x - f x) 2 unitUniformMeasure =
        ENNReal.ofReal (Real.sqrt (∫ x, (fs i x - f x) ^ 2 ∂unitUniformMeasure)) := fun i ↦ by
      have hmem : MemLp (fun x ↦ fs i x - f x) 2 unitUniformMeasure := by
        refine MemLp.of_bound ((hfs i).sub hf).aestronglyMeasurable 1 ?_
        filter_upwards [hf_mem, hfs_mem i] with x hx hfx
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hfx.1, hx.2], by linarith [hfx.2, hx.1]⟩
      have h2 := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h2
      rw [h2, Real.sqrt_eq_rpow, one_div]
    simp_rw [heLp]
    have hsqrt : Tendsto (fun i ↦ Real.sqrt (∫ x, (fs i x - f x) ^ 2 ∂unitUniformMeasure))
        F (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
  tfae_finish

/-- Equivalence between `L^p(unitUniformMeasure)` convergence (`1 ≤ p < ∞`) and weak convergence
of graph measures for measurable `[0, 1]`-valued functions. -/
theorem tendsto_graphMeasure_iff_eLpNorm {ι : Type*} {F : Filter ι}
    {fs : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hfs : ∀ i, Measurable (fs i))
    (hf_mem : ∀ᵐ x ∂unitUniformMeasure, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfs_mem : ∀ i, ∀ᵐ x ∂unitUniformMeasure, fs i x ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun i ↦ @Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure (fs i))
        (isProbabilityMeasure_graphMeasure (hfs i)))
      F (𝓝 (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
        (isProbabilityMeasure_graphMeasure hf))) ↔
    Tendsto (fun i ↦ eLpNorm (fun x ↦ fs i x - f x) p unitUniformMeasure) F (𝓝 0) := by
  have htfae := tfae_tendsto_graphMeasure_eLpNorm (F := F) hf hfs hf_mem hfs_mem
  have h32 := htfae.out 3 2
  have h13 := htfae.out 1 3
  exact ⟨fun hw ↦ h32.mp hw p hp1 hp_top, fun hp_lim ↦ h13.mp ⟨p, hp1, hp_top, hp_lim⟩⟩

/-- The **empirical step function** associated with a finite permutation `σ : Equiv.Perm (Fin n)`
(`n ≥ 1`), given by `((σ ⟨⌈n * x⌉₊ - 1, _⟩ : ℕ) + 1) / n` on `(0, 1]` and `0` elsewhere. -/
def empiricalStepFun {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (x : ℝ) : ℝ :=
  if h : 0 < x ∧ x ≤ 1 then
    let k : ℕ := ⌈(n : ℝ) * x⌉₊
    have hk : k - 1 < n := by
      have hkpos : 0 < k := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) h.1)
      have hkle : k ≤ n := Nat.ceil_le.mpr (by nlinarith [h.2])
      omega
    ((σ ⟨k - 1, hk⟩ : ℕ) + 1 : ℝ) / n
  else 0

/-- Definitional unfolding of `empiricalStepFun`. -/
theorem empiricalStepFun_def {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (x : ℝ) :
    empiricalStepFun σ x =
      if h : 0 < x ∧ x ≤ 1 then
        let k : ℕ := ⌈(n : ℝ) * x⌉₊
        have hk : k - 1 < n := by
          have hkpos : 0 < k := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) h.1)
          have hkle : k ≤ n := Nat.ceil_le.mpr (by nlinarith [h.2])
          omega
        ((σ ⟨k - 1, hk⟩ : ℕ) + 1 : ℝ) / n
      else 0 := by
  rfl

/-- `empiricalStepFun σ x = 0` for `x ≤ 0`. -/
theorem empiricalStepFun_of_nonpos {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) {x : ℝ}
    (hx : x ≤ 0) : empiricalStepFun σ x = 0 := by
  rw [empiricalStepFun_def]
  split_ifs with h
  · exact False.elim (hx.not_gt h.1)
  · rfl

/-- `empiricalStepFun σ x = 0` for `1 < x`. -/
theorem empiricalStepFun_of_one_lt {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) {x : ℝ}
    (hx : 1 < x) : empiricalStepFun σ x = 0 := by
  rw [empiricalStepFun_def]
  split_ifs with h
  · exact False.elim (hx.not_ge h.2)
  · rfl

/-- Evaluation of `empiricalStepFun σ` on each half-open grid interval `(i / n, (i + 1) / n]`. -/
theorem empiricalStepFun_eq_on_Ioc {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i : Fin n)
    {x : ℝ} (hx : x ∈ Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) :
    empiricalStepFun σ x = ((σ i : ℕ) + 1 : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hx0 : 0 < x := (div_nonneg (Nat.cast_nonneg i.val) hn_pos.le).trans_lt hx.1
  have hx1 : x ≤ 1 := by
    refine hx.2.trans ?_
    rw [div_le_one hn_pos]
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hceil : ⌈(n : ℝ) * x⌉₊ = i.val + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero i.val)]
    refine ⟨?_, ?_⟩
    · have hlt : (i : ℝ) < (n : ℝ) * x := (div_lt_iff₀' hn_pos).mp hx.1
      push_cast
      linarith
    · exact_mod_cast (le_div_iff₀' hn_pos).mp hx.2
  rw [empiricalStepFun_def]
  split_ifs with h
  · simp only [hceil, Nat.add_sub_cancel]
  · exact False.elim (h ⟨hx0, hx1⟩)

/-- Every value of `empiricalStepFun σ` lies in `[0, 1]`. -/
theorem empiricalStepFun_mem_Icc {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (x : ℝ) :
    empiricalStepFun σ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalStepFun_def]
  split_ifs with h
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn_pos]
    exact_mod_cast Nat.succ_le_of_lt (σ _).isLt
  · exact ⟨le_rfl, zero_le_one⟩

/-- Representation of `empiricalStepFun σ` as a finite sum of indicator functions of grid
half-open intervals. -/
theorem empiricalStepFun_eq_sum_indicator {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (x : ℝ) :
    empiricalStepFun σ x =
      ∑ i : Fin n,
        (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)).indicator
          (fun _ ↦ ((σ i : ℕ) + 1 : ℝ) / n) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  by_cases hx : 0 < x ∧ x ≤ 1
  · let k : ℕ := ⌈(n : ℝ) * x⌉₊
    have hkpos : 0 < k := Nat.ceil_pos.mpr (mul_pos hn_pos hx.1)
    have hkle : k ≤ n := Nat.ceil_le.mpr (by nlinarith [hx.2])
    let i₀ : Fin n := ⟨k - 1, by omega⟩
    have hi₀_val : i₀.val + 1 = k := by dsimp [i₀]; omega
    have hmem : x ∈ Set.Ioc ((i₀ : ℝ) / n) (((i₀ : ℝ) + 1) / n) := by
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀' hn_pos]
        exact Nat.lt_ceil.mp (show (i₀ : ℕ) < k by dsimp [i₀]; omega)
      · rw [le_div_iff₀' hn_pos]
        have hle := Nat.le_ceil ((n : ℝ) * x)
        have hcast : ((i₀ : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hi₀_val
        rwa [hcast]
    rw [empiricalStepFun_eq_on_Ioc σ i₀ hmem, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hmem]
    · intro j _ hji
      refine Set.indicator_of_notMem (fun hj ↦ hji ?_) _
      rcases lt_trichotomy j i₀ with hlt | heq | hgt
      · have hle : ((j : ℝ) + 1) / n ≤ (i₀ : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
        exact absurd (hj.2.trans hle) hmem.1.not_ge
      · exact heq
      · have hle : ((i₀ : ℝ) + 1) / n ≤ (j : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hn_pos.le
        exact absurd (hmem.2.trans hle) hj.1.not_ge
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · rw [empiricalStepFun_def]
    split_ifs
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hi ↦ hx ?_) _
    have hx0 : 0 < x := (div_nonneg (Nat.cast_nonneg i.val) hn_pos.le).trans_lt hi.1
    have hx1 : x ≤ 1 :=
      hi.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))
    exact ⟨hx0, hx1⟩

/-- `empiricalStepFun σ` is Borel measurable. -/
theorem measurable_empiricalStepFun {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    Measurable (empiricalStepFun σ) := by
  have hfun : empiricalStepFun σ = fun x ↦ ∑ i : Fin n,
      (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)).indicator
        (fun _ ↦ ((σ i : ℕ) + 1 : ℝ) / n) x :=
    funext (empiricalStepFun_eq_sum_indicator σ)
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator measurableSet_Ioc

private lemma unitUniformMeasure_eq_sum_Ioc (n : ℕ) [NeZero n] :
    unitUniformMeasure =
      ∑ i : Fin n, volume.restrict (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hunion : (⋃ i : Fin n, Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) = Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨(div_nonneg (Nat.cast_nonneg i.val) hn_pos.le).trans_lt h1,
        h2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))⟩
    · rintro ⟨hx0, hx1⟩
      let k : ℕ := ⌈(n : ℝ) * x⌉₊
      have hkpos : 0 < k := Nat.ceil_pos.mpr (mul_pos hn_pos hx0)
      have hkle : k ≤ n := Nat.ceil_le.mpr (by nlinarith)
      refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
      · rw [div_lt_iff₀' hn_pos]
        exact Nat.lt_ceil.mp (show ((⟨k - 1, by omega⟩ : Fin n) : ℕ) < k by dsimp; omega)
      · rw [le_div_iff₀' hn_pos]
        have hcast : ((⟨k - 1, by omega⟩ : Fin n) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast (by omega : k - 1 + 1 = k)
        rw [hcast]
        exact Nat.le_ceil ((n : ℝ) * x)
  have hdisj : Pairwise
      (Disjoint on fun i : Fin n ↦ Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hi hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have hle : ((i : ℝ) + 1) / n ≤ (j : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hn_pos.le
      exact hj.1.not_ge (hi.2.trans hle)
    · have hle : ((j : ℝ) + 1) / n ≤ (i : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) hn_pos.le
      exact hi.1.not_ge (hj.2.trans hle)
  rw [unitUniformMeasure_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hunion,
    Measure.restrict_iUnion hdisj (fun _ ↦ measurableSet_Ioc), Measure.sum_fintype]

private lemma map_empiricalStep_sub_eq_empiricalPermuton {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) :
    (unitUniformMeasure.prod unitUniformMeasure).map
        (fun p : ℝ × ℝ ↦ (p.1, empiricalStepFun σ p.1 - p.2 / n)) =
      (empiricalPermuton σ).toMeasure := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, empiricalStepFun σ p.1 - p.2 / n)
  have hT_meas : Measurable T :=
    measurable_fst.prodMk (((measurable_empiricalStepFun σ).comp measurable_fst).sub
      (measurable_snd.div_const (n : ℝ)))
  have hprod_sum : (unitUniformMeasure.prod unitUniformMeasure) =
      ∑ i : Fin n,
        (volume.restrict (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n))).prod unitUniformMeasure := by
    nth_rw 1 [unitUniformMeasure_eq_sum_Ioc n]
    clear hn_pos T hT_meas
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]
  have hmap_sum : ((∑ i : Fin n,
      (volume.restrict (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n))).prod
        unitUniformMeasure).map T) =
      ∑ i : Fin n,
        ((volume.restrict (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n))).prod
          unitUniformMeasure).map T := by
    ext A hA
    rw [Measure.map_apply hT_meas hA]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, add_apply,
        Measure.map_apply hT_meas hA, ih]
  rw [hprod_sum, hmap_sum, toMeasure_empiricalPermuton, empiricalPermutonMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let Ii : Set ℝ := Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)
  have hTi_meas : Measurable (fun u : ℝ ↦ ((σ i : ℕ) + 1 : ℝ) / n - u / n) := by fun_prop
  have hae : T =ᵐ[(volume.restrict Ii).prod unitUniformMeasure]
      Prod.map id (fun u : ℝ ↦ ((σ i : ℕ) + 1 : ℝ) / n - u / n) := by
    have hmem : ∀ᵐ p ∂((volume.restrict Ii).prod unitUniformMeasure), p.1 ∈ Ii := by
      rw [ae_iff]
      have hpre : {p : ℝ × ℝ | ¬ p.1 ∈ Ii} = Prod.fst ⁻¹' Iiᶜ := rfl
      rw [hpre, ← Measure.map_apply measurable_fst measurableSet_Ioc.compl,
        Measure.map_fst_prod, measure_univ, one_smul,
        Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]
    filter_upwards [hmem] with p hp
    ext <;> [rfl; (dsimp [T]; rw [empiricalStepFun_eq_on_Ioc σ i hp])]
  have hmap_u : unitUniformMeasure.map (fun u : ℝ ↦ ((σ i : ℕ) + 1 : ℝ) / n - u / n) =
      ENNReal.ofReal (n : ℝ) •
        volume.restrict (Set.Icc ((σ i : ℝ) / n) (((σ i : ℝ) + 1) / n)) := by
    have hcomp : (fun u : ℝ ↦ ((σ i : ℕ) + 1 : ℝ) / n - u / n) =
        (fun v : ℝ ↦ (n : ℝ)⁻¹ * v + (σ i : ℝ) / n) ∘ (fun u : ℝ ↦ 1 - u) := by
      ext u; simp only [Function.comp_apply]; field_simp [hn_pos.ne']; ring
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      Permuton.unitUniformMeasure_map_one_sub]
    have haff := smul_map_unitUniformMeasure_affine (inv_nonneg.mpr hn_pos.le) ((σ i : ℝ) / n)
    have hadd : (σ i : ℝ) / n + (n : ℝ)⁻¹ = ((σ i : ℝ) + 1) / n := by
      field_simp [hn_pos.ne']
    rw [hadd] at haff
    have hscale := congrArg (ENNReal.ofReal (n : ℝ) • ·) haff
    rw [smul_smul, ← ENNReal.ofReal_mul hn_pos.le, mul_inv_cancel₀ hn_pos.ne',
      ENNReal.ofReal_one, one_smul] at hscale
    exact hscale
  rw [Measure.map_congr hae, ← Measure.map_prod_map _ _ measurable_id hTi_meas, Measure.map_id,
    hmap_u, Measure.prod_smul_right, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.prod_restrict, ← Measure.volume_eq_prod, empiricalCell_def]

/-- **Empirical step-function Wasserstein-1 approximation**: for every permutation
`σ : Equiv.Perm (Fin n)` (`n ≥ 1`), the graph measure of `empiricalStepFun σ` lies at
`1`-Wasserstein distance at most `1 / n` from `(empiricalPermuton σ).toMeasure`. -/
theorem wassersteinEDist_graphMeasure_empiricalStepFun_le {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) :
    TauCeti.wassersteinEDist 1 (graphMeasure (empiricalStepFun σ))
      (empiricalPermuton σ).toMeasure ≤ ENNReal.ofReal (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let μ₂ := unitUniformMeasure.prod unitUniformMeasure
  let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, empiricalStepFun σ p.1)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, empiricalStepFun σ p.1 - p.2 / n)
  have hS : Measurable S :=
    measurable_fst.prodMk ((measurable_empiricalStepFun σ).comp measurable_fst)
  have hT : Measurable T :=
    measurable_fst.prodMk (((measurable_empiricalStepFun σ).comp measurable_fst).sub
      (measurable_snd.div_const (n : ℝ)))
  have hmapS : μ₂.map S = graphMeasure (empiricalStepFun σ) := by
    have hcomp : S = (fun x : ℝ ↦ (x, empiricalStepFun σ x)) ∘ Prod.fst := rfl
    have hgr : Measurable (fun x : ℝ ↦ (x, empiricalStepFun σ x)) :=
      measurable_id.prodMk (measurable_empiricalStepFun σ)
    rw [hcomp, ← Measure.map_map hgr measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      graphMeasure_def]
  have hmapT : μ₂.map T = (empiricalPermuton σ).toMeasure :=
    map_empiricalStep_sub_eq_empiricalPermuton σ
  rw [← hmapS, ← hmapT]
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm μ₂.isCoupling_diagonalCoupling
    hS.aestronglyMeasurable hT.aestronglyMeasurable).trans ?_
  have hdiag : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1) =ᵐ[μ₂.diagonalCoupling] fun z ↦ z.2 := by
    rw [← μ₂.measurePreserving_diagonal.map_eq]
    exact (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_snd)).mpr (.of_forall fun _ ↦ rfl)
  have hsnd : ∀ᵐ z ∂μ₂.diagonalCoupling, z.1.2 ∈ Set.Icc (0 : ℝ) 1 :=
    μ₂.isCoupling_diagonalCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_unitUniformMeasure)
  have hae : ∀ᵐ z ∂μ₂.diagonalCoupling,
      ‖edist (S z.1) (T z.2)‖ₑ ≤ ‖ENNReal.ofReal (n : ℝ)⁻¹‖ₑ := by
    filter_upwards [hdiag, hsnd] with z hz1 hz2
    simp only [eNorm_eq_self, edist_dist]
    rw [← hz1]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [S, T]
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel, abs_div, abs_of_pos hn_pos,
      abs_of_nonneg hz2.1, max_eq_right (div_nonneg hz2.1 hn_pos.le), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hn_pos.le) hz2.2
  calc eLpNorm (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist (S z.1) (T z.2)) 1 μ₂.diagonalCoupling
      ≤ eLpNorm (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (n : ℝ)⁻¹) 1
          μ₂.diagonalCoupling := by
        refine eLpNorm_mono_eNorm_ae ?_ hae
        exact (measurable_edist.comp
          ((hS.comp measurable_fst).prodMk (hT.comp measurable_snd))).aestronglyMeasurable
    _ = ENNReal.ofReal (n : ℝ)⁻¹ := by
        rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp

/-- If `n_k → ∞` and the empirical step functions `empiricalStepFun (σ_k)` converge in
`L^p(unitUniformMeasure)` (`1 ≤ p < ∞`) to a measurable `[0, 1]`-valued function `f`, then the
empirical permutons `(empiricalPermuton (σ_k)).toProbMeasure` converge weakly to
`graphMeasure f`. -/
theorem tendsto_empiricalPermuton_of_tendsto_eLpNorm_empiricalStepFun
    {ι : Type*} {F : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
    (σ : ∀ i, Equiv.Perm (Fin (n i))) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_mem : ∀ᵐ x ∂unitUniformMeasure, f x ∈ Set.Icc (0 : ℝ) 1)
    (hn : Tendsto n F atTop) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hconv : Tendsto (fun i ↦ eLpNorm (fun x ↦ empiricalStepFun (σ i) x - f x) p
      unitUniformMeasure) F (𝓝 0)) :
    Tendsto (fun i ↦ (empiricalPermuton (σ i)).toProbMeasure) F
      (𝓝 (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
        (isProbabilityMeasure_graphMeasure hf))) := by
  have h12 := (tfae_tendsto_graphMeasure_eLpNorm (F := F) hf
    (fun i ↦ measurable_empiricalStepFun (σ i)) hf_mem
    (fun i ↦ Eventually.of_forall (empiricalStepFun_mem_Icc (σ i)))).out 1 2
  have hl1 : Tendsto (fun i ↦ eLpNorm (fun x ↦ empiricalStepFun (σ i) x - f x) 1
      unitUniformMeasure) F (𝓝 0) :=
    h12.mp ⟨p, hp1, hp_top, hconv⟩ 1 le_rfl ENNReal.one_ne_top
  have hinv : Tendsto (fun i ↦ ENNReal.ofReal ((n i : ℝ)⁻¹)) F (𝓝 0) := by
    have hreal : Tendsto (fun i ↦ ((n i : ℝ)⁻¹)) F (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  let μW : TauCeti.WassersteinSpace 1 (ℝ × ℝ) :=
    TauCeti.WassersteinSpace.mk
      (@Measure.toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
        (isProbabilityMeasure_graphMeasure hf))
      (by
        rw [@Measure.coe_toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
          (isProbabilityMeasure_graphMeasure hf)]
        exact hasFiniteMoment_graphMeasure hf hf_mem 1)
  let empW : ι → TauCeti.WassersteinSpace 1 (ℝ × ℝ) :=
    fun i ↦ (empiricalPermuton (σ i)).toWassersteinSpace
  have hW : Tendsto empW F (𝓝 μW) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hinv.add hl1) (fun _ ↦ zero_le) fun i ↦ ?_
    have := isProbabilityMeasure_graphMeasure (measurable_empiricalStepFun (σ i))
    have := isProbabilityMeasure_graphMeasure hf
    dsimp only [empW, μW]
    rw [TauCeti.WassersteinSpace.edist_def, Permuton.coe_toWassersteinSpace,
      Permuton.toMeasure_toProbMeasure, TauCeti.WassersteinSpace.coe_mk,
      @Measure.coe_toProbabilityMeasure (ℝ × ℝ) _ (graphMeasure f)
        (isProbabilityMeasure_graphMeasure hf)]
    calc TauCeti.wassersteinEDist 1 (empiricalPermuton (σ i)).toMeasure (graphMeasure f)
        ≤ TauCeti.wassersteinEDist 1 (empiricalPermuton (σ i)).toMeasure
              (graphMeasure (empiricalStepFun (σ i))) +
            TauCeti.wassersteinEDist 1 (graphMeasure (empiricalStepFun (σ i))) (graphMeasure f) :=
          TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
      _ ≤ ENNReal.ofReal (n i : ℝ)⁻¹ +
            eLpNorm (fun x ↦ empiricalStepFun (σ i) x - f x) 1 unitUniformMeasure := by
          refine add_le_add ?_ (wassersteinEDist_graphMeasure_le_eLpNorm
            (measurable_empiricalStepFun (σ i)) hf 1)
          rw [TauCeti.wassersteinEDist_comm measurable_edist]
          exact wassersteinEDist_graphMeasure_empiricalStepFun_le (σ i)
  have hweak := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μW).comp hW
  simpa only [Function.comp_def, empW, Permuton.coe_toWassersteinSpace, μW,
    TauCeti.WassersteinSpace.coe_mk] using hweak

end ProbabilityTheory
