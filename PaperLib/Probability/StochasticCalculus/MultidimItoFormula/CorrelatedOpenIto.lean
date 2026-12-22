module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.CorrelatedIto

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Open-Domain Correlated 2D Itô Formulas, Space–Time Itô Formula, and Product Rule

Open-domain two-dimensional stochastic calculus for pairs of continuous Brownian semimartingales
`X, Y` driven by a **single** filtered pre-Brownian motion
`hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P` on a raw filtration `ℱ`:

1. **Open-domain `C²(V)` correlated two-dimensional Itô formulas**:
   `ito_formula_contDiffOn_correlated` and its strongly predictable specialization
   `ito_formula_contDiffOn_correlated_predictable` via monotone open exhaustion and smooth global
   `C²` extensions on `ℝ × ℝ`.
2. **Space–time open-domain `C²(V)` Itô formula**:
   `ito_formula_spacetime_contDiffOn_predictable`, obtained by specializing `Y s ω = (s : ℝ)`
   (`σY = 0`, `bY = 1`), where the mixed partial derivative term vanishes identically.
3. **Itô product rule and Brownian square sharpness checks**:
   `ito_product_rule_predictable` (for `F(x, y) = x * y`), the Brownian square identity
   `sq_sub_zero_eq_two_localItoIntegral_add_time`, and the cross-variation sharpness witness
   `not_ito_product_rule_without_cross_variation` showing that omitting `∫ σX σY ds` fails whenever
   `T > 0`.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`:
  `ito_formula_contDiffOn_correlated`, `ito_formula_contDiffOn_correlated_predictable`,
  `ito_formula_spacetime_contDiffOn_predictable`, `ito_product_rule_predictable`,
  `sq_sub_zero_eq_two_localItoIntegral_add_time`,
  `not_ito_product_rule_without_cross_variation`.

## References

* Dimitra C. Antonopoulou, Marina Bitsaki, Georgia Karali, *The multi-dimensional Stochastic
  Stefan Financial Model for a portfolio of assets*, arXiv:2012.13432 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Open-domain `C²(V)` correlated two-dimensional Itô formulas -/

section OpenDomainCorrelatedIto

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_ito_2d_corr_drift {gx gy gxx gxy gyy bX bY σX σY : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hgx : ContinuousOn gx (Icc 0 t)) (hgy : ContinuousOn gy (Icc 0 t))
    (hgxx : ContinuousOn gxx (Icc 0 t)) (hgxy : ContinuousOn gxy (Icc 0 t))
    (hgyy : ContinuousOn gyy (Icc 0 t))
    (hbX : IntegrableOn bX (Iic t) nnvolume) (hbY : IntegrableOn bY (Iic t) nnvolume)
    (hσX : IntegrableOn (fun s ↦ (σX s) ^ 2) (Ioc 0 t) nnvolume)
    (hσY : IntegrableOn (fun s ↦ (σY s) ^ 2) (Ioc 0 t) nnvolume)
    (hσXY : IntegrableOn (fun s ↦ σX s * σY s) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ gx s * bX s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ gy s * bY s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gxx s * (σX s) ^ 2) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * gyy s * (σY s) ^ 2) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ gxy s * (σX s * σY s)) (Iic t) nnvolume := by
  have hmul {g h : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc 0 t))
      (hh : IntegrableOn h (Iic t) nnvolume) :
      IntegrableOn (fun s ↦ g s * h s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (hh.norm.const_mul C).mono'
      (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hh.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  refine ⟨hmul hgx hbX, hmul hgy hbY, ?_, ?_, hmul hgxy ((integrableOn_Iic_iff_Ioc t).mpr hσXY)⟩
  · simpa only [IntegrableOn, mul_assoc] using
      ((hmul hgxx ((integrableOn_Iic_iff_Ioc t).mpr hσX)) : Integrable _ _).const_mul (1 / 2 : ℝ)
  · simpa only [IntegrableOn, mul_assoc] using
      ((hmul hgyy ((integrableOn_Iic_iff_Ioc t).mpr hσY)) : Integrable _ _).const_mul (1 / 2 : ℝ)

private lemma ae_continuousOn_ito_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma contDiffOn_partial_fst {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.1 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private lemma contDiffOn_partial_snd {F : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {n : ℕ}
    (hV : IsOpen V) (hF : ContDiffOn ℝ (n + 1) F V) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) V := by
  refine ((hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply
    (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hd := (hF.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hp)
  rw [fderivWithin_of_isOpen hV hp]
  exact (HasFDerivAt.comp_hasDerivAt p.2 hd.hasFDerivAt
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private lemma measurable_indicator_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : ContinuousOn g V) : Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_predictable_Iic_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma locallyBrownianIntegrable_bivariate_continuous_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ g (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) := by
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ g (predictableLeftSample X s ω, predictableLeftSample Y s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable (hpredX.measurable.prodMk hpredY.measurable)
  exact hσ.mul_continuous_predictable hg_pred (by
    filter_upwards [hX_cont, hY_cont] with ω hcX hcY
    exact (hg.comp (hcX.prodMk hcY)).congr fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s])

private lemma locallyBrownianIntegrable_bivariate_continuousOn_mul_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g V)
    {T : ℝ≥0} (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator g (predictableLeftSample X s ω, predictableLeftSample Y s ω) *
        σ s ω) s) := by
  classical
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  let H (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦ V.indicator g
      (predictableLeftSample X s ω, predictableLeftSample Y s ω)) s
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        V.indicator g (predictableLeftSample X p.1 p.2, predictableLeftSample Y p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn hV hg).comp
        (hpredX.measurable.prodMk hpredY.measurable)).stronglyMeasurable
    have hH_eq : Function.uncurry H = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ V.indicator g
          (predictableLeftSample X p.1 p.2, predictableLeftSample Y p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, H, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [hH_eq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
  have hprod_eq : (fun s ω ↦ (Iic T).indicator (fun _ ↦
      V.indicator g (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) s) =
      fun s ω ↦ H s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [H, hs]
  rw [hprod_eq]; refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hY_cont, hXY_mem, hσ.ae_memLp] with ω hcX hcY hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hg.comp (hcX.prodMk hcY).continuousOn fun s hs ↦ hmemω s hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] using
      hσlp S
  refine (hmem'.const_mul C).mono
    (((hH_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [H]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs),
      predictableLeftSample_eq_of_continuous hcX s,
      predictableLeftSample_eq_of_continuous hcY s, indicator_of_mem (hmemω s hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

private lemma locallyBrownianIntegrable_partial_fst_comp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv (fun u ↦ F (u, predictableLeftSample Y s ω))
        (predictableLeftSample X s ω) * σ s ω) :=
  locallyBrownianIntegrable_bivariate_continuous_mul
    (contDiff_partial1 (n := 1) hF).continuous hX_ad hX_cont hY_ad hY_cont hσ

private lemma locallyBrownianIntegrable_partial_snd_comp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv (fun v ↦ F (predictableLeftSample X s ω, v))
        (predictableLeftSample Y s ω) * σ s ω) :=
  locallyBrownianIntegrable_bivariate_continuous_mul
    (contDiff_partial2 (n := 1) hF).continuous hX_ad hX_cont hY_ad hY_cont hσ

private lemma locallyBrownianIntegrable_partial_fst_comp_mul_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
        (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) s) :=
  locallyBrownianIntegrable_bivariate_continuousOn_mul_on hV
    (contDiffOn_partial_fst (n := 1) hV hF).continuousOn hX_ad hX_cont hY_ad hY_cont hXY_mem hσ

private lemma locallyBrownianIntegrable_partial_snd_comp_mul_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y σ : ℝ≥0 → Ω → ℝ} {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
        (predictableLeftSample X s ω, predictableLeftSample Y s ω) * σ s ω) s) :=
  locallyBrownianIntegrable_bivariate_continuousOn_mul_on hV
    (contDiffOn_partial_snd (n := 1) hV hF).continuousOn hX_ad hX_cont hY_ad hY_cont hXY_mem hσ

private lemma locallyBrownianIntegrable_sum_indicator_on
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X Y σX σY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V)
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY) :
    LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
        (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
        (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s) := by
  have hsum :=
    (locallyBrownianIntegrable_partial_fst_comp_mul_on hV hF hX_ad hX_cont hY_ad hY_cont
      hXY_mem hσX).add
    (locallyBrownianIntegrable_partial_snd_comp_mul_on hV hF hX_ad hX_cont hY_ad hY_cont
      hXY_mem hσY)
  have heq : (fun s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
        (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω') s +
      (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
        (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s) =
    fun s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
        (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
        (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s := by
    ext s ω'; by_cases hs : s ∈ Iic T <;> simp [hs]
  rwa [heq] at hsum

private lemma partial_derivs_all_eq_of_eqOn_isOpen {W : Set (ℝ × ℝ)} {g F : ℝ × ℝ → ℝ}
    (hW : IsOpen W) (heq : ∀ p ∈ W, g p = F p) {x y : ℝ} (hxy : (x, y) ∈ W) :
    deriv (fun u ↦ g (u, y)) x = deriv (fun u ↦ F (u, y)) x ∧
      deriv (fun v ↦ g (x, v)) y = deriv (fun v ↦ F (x, v)) y ∧
      deriv (fun u ↦ deriv (fun u' ↦ g (u', y)) u) x =
        deriv (fun u ↦ deriv (fun u' ↦ F (u', y)) u) x ∧
      deriv (fun v ↦ deriv (fun v' ↦ g (x, v')) v) y =
        deriv (fun v ↦ deriv (fun v' ↦ F (x, v')) v) y ∧
      deriv (fun v ↦ deriv (fun u ↦ g (u, v)) x) y =
        deriv (fun v ↦ deriv (fun u ↦ F (u, v)) x) y := by
  have h1_ev : (fun u ↦ g (u, y)) =ᶠ[𝓝 x] (fun u ↦ F (u, y)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hxy)] with u hu
    exact heq (u, y) hu
  have h2_ev : (fun v ↦ g (x, v)) =ᶠ[𝓝 y] (fun v ↦ F (x, v)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hxy)] with v hv
    exact heq (x, v) hv
  have h12_ev : (fun v ↦ deriv (fun u ↦ g (u, v)) x) =ᶠ[𝓝 y]
      (fun v ↦ deriv (fun u ↦ F (u, v)) x) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hxy)] with v hv
    exact Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hW.mem_nhds hv)] with u hu
      exact heq (u, v) hu
  exact ⟨h1_ev.deriv_eq, h2_ev.deriv_eq, h1_ev.deriv.deriv_eq, h2_ev.deriv.deriv_eq,
    h12_ev.deriv_eq⟩

private lemma localItoIntegral_sum_indicator_eq_of_eqOn_open
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X Y σX σY : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {V U : Set (ℝ × ℝ)} (hU_sub : U ⊆ V)
    {dF₁ dF₂ dg₁ dg₂ : ℝ × ℝ → ℝ} {T t : ℝ≥0} (ht : t ≤ T)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω))
    (hHF : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator dF₁ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
      V.indicator dF₂ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s))
    (hHg : LocallyBrownianIntegrable ℱ P (fun s ω' ↦
      dg₁ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
      dg₂ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω'))
    (hd₁ : ∀ p ∈ U, dg₁ p = dF₁ p) (hd₂ : ∀ p ∈ U, dg₂ p = dF₂ p) :
    ∀ᵐ ω ∂P, (∀ s ≤ T, (X s ω, Y s ω) ∈ U) →
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator dF₁ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
        V.indicator dF₂ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s)
        t ω =
      hW.localItoIntegral (fun s ω' ↦
        dg₁ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
        dg₂ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') t ω := by
  filter_upwards [hX_cont, hY_cont, (hW.localItoIntegral_sub_indist hc hHF hHg).ae_eq_eval t,
    hW.localItoIntegral_eq_zero_on_event_ae hc (hHF.sub hHg) t] with ω hcX hcY hsub hzero hmemU
  have h0 : hW.localItoIntegral ((fun s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator dF₁ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
      V.indicator dF₂ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s) -
      fun s ω' ↦
        dg₁ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
        dg₂ (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') t ω = 0 :=
    hzero fun s hs ↦ by
      have hsT : s ∈ Iic T := hs.2.trans ht
      have hpU := hmemU s hsT
      simp only [Pi.sub_apply, predictableLeftSample_eq_of_continuous hcX s,
        predictableLeftSample_eq_of_continuous hcY s, indicator_of_mem hsT,
        indicator_of_mem (hU_sub hpU), hd₁ _ hpU, hd₂ _ hpU, sub_self]
  dsimp only [Pi.sub_apply] at hsub; linarith

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Open-domain correlated 2D `C²(V)` Itô formula (`ContDiffOn ℝ 2 F V`, `IsOpen V`)** for two
continuous Brownian semimartingales driven by a single filtered pre-Brownian motion `W` on a raw
filtration `ℱ`: simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_contDiffOn_correlated
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V)
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σX t ω + ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral σY t ω + ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
          (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
          (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s) t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2 +
         deriv (fun v ↦ deriv (fun u ↦ F (u, v)) (X s ω)) (Y s ω) * (σX s ω * σY s ω))
        ∂nnvolume := by
  have hHF := locallyBrownianIntegrable_sum_indicator_on hV hF hX_ad hX_cont hY_ad hY_cont
    hXY_mem hσX hσY
  have hext (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hV
    (isCompact_closure_openExhaustion V n) (closure_openExhaustion_subset hV n) hF
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using hext
  have hcont_F :
      ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω)) (Icc 0 T) := by
    filter_upwards [hX_cont, hY_cont, hXY_mem] with _ hcX hcY hmem
    exact (hF.continuousOn.comp (hcX.prodMk hcY).continuousOn
      fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub continuousOn_const
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
      deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
      (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
      (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2 +
      deriv (fun v ↦ deriv (fun u ↦ F (u, v)) (X s ω)) (Y s ω) * (σX s ω * σY s ω))
      (Iic T) nnvolume := by
    have hFx1 := contDiffOn_partial_fst (n := 1) hV hF
    have hFy1 := contDiffOn_partial_snd (n := 1) hV hF
    have hFxx0 := (contDiffOn_partial_fst hV hFx1).continuousOn
    have hFxy0 := (contDiffOn_partial_snd hV hFx1).continuousOn
    have hFyy0 := (contDiffOn_partial_snd hV hFy1).continuousOn
    filter_upwards [hX_cont, hY_cont, hXY_mem, hbX, hbY,
      hσX.ae_integrableOn_sq, hσY.ae_integrableOn_sq, hσX.ae_integrableOn_mul hσY]
      with ω hcX hcY hmem hbXω hbYω hσXsq hσYsq hσXY
    have hmap : MapsTo (fun s ↦ (X s ω, Y s ω)) (Icc 0 T) V := fun s hs ↦ hmem s hs.2
    obtain ⟨h1, h2, h3, h4, h5⟩ := integrableOn_ito_2d_corr_drift
      (hFx1.continuousOn.comp (hcX.prodMk hcY).continuousOn hmap)
      (hFy1.continuousOn.comp (hcX.prodMk hcY).continuousOn hmap)
      (hFxx0.comp (hcX.prodMk hcY).continuousOn hmap)
      (hFxy0.comp (hcX.prodMk hcY).continuousOn hmap)
      (hFyy0.comp (hcX.prodMk hcY).continuousOn hmap) hbXω hbYω (hσXsq T) (hσYsq T) (hσXY T)
    exact (((h1.add h2).add h3).add h4).add h5
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω)) =ᵐ[P] fun ω ↦
        hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
            (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σX s ω' +
          V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
            (predictableLeftSample X s ω', predictableLeftSample Y s ω') * σY s ω') s) t ω +
        ∫ s in Iic t,
          (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
           deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
           (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
           (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2 +
           deriv (fun v ↦ deriv (fun u ↦ F (u, v)) (X s ω)) (Y s ω) * (σX s ω * σY s ω))
          ∂nnvolume := by
    filter_upwards [hX_cont, hY_cont, hXY_mem, ae_all_iff.mpr fun n ↦
        hW.ito_formula_contDiff_correlated hc (hgn_c2 n) hX_ad hX_cont hY_ad hY_cont
          hσX hσY hbX hbY hX hY,
      ae_all_iff.mpr fun n ↦ localItoIntegral_sum_indicator_eq_of_eqOn_open hW hc (hWn_sub n)
        ht hX_cont hY_cont hHF
        ((locallyBrownianIntegrable_partial_fst_comp_mul (hgn_c2 n) hX_ad hX_cont hY_ad hY_cont
            hσX).add
          (locallyBrownianIntegrable_partial_snd_comp_mul (hgn_c2 n) hX_ad hX_cont hY_ad hY_cont
            hσY))
        (fun p hp ↦ (partial_derivs_all_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hp).1)
        (fun p hp ↦ (partial_derivs_all_eq_of_eqOn_isOpen (hWn_open n) (hgn_eq n) hp).2.1)]
      with ω hcX hcY hmem hgn_ito hloc
    have hK_cpct : IsCompact ((fun s ↦ (X s ω, Y s ω)) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (hcX.prodMk hcY).continuousOn
    obtain ⟨S_fin, hS_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion V)
      (isOpen_openExhaustion V) fun p ⟨s, hs, hps⟩ ↦
        Set.mem_iUnion.mpr (hps ▸ mem_openExhaustion_eventually hV (hmem s hs.2))
    let n := S_fin.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : (X s ω, Y s ω) ∈ W_n n := by
      obtain ⟨k, hkS, hpk⟩ := Set.mem_iUnion₂.mp (hS_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion V (Finset.le_sup (f := id) hkS) hpk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le), ← hloc n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    obtain ⟨hd1, hd2, hd11, hd22, hd12⟩ := partial_derivs_all_eq_of_eqOn_isOpen (hWn_open n)
      (hgn_eq n) (hmemW s (hs.trans ht))
    rw [hd1, hd2, hd11, hd22, hd12]
  exact ae_forall_Iic_of_rat_and_T hcont_F
    (ae_continuousOn_ito_rhs (hW.ae_continuous_localItoIntegral hc hHF) hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le)
    fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiffOn_correlated` where `(X, Y)`
appears directly inside `(Iic T).indicator` in `hW.localItoIntegral`. -/
theorem ito_formula_contDiffOn_correlated_predictable
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, Y t ω) ∈ V)
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σX t ω + ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral σY t ω + ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, Y t ω) - F (X 0 ω, Y 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) (X s ω', Y s ω') * σX s ω' +
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) (X s ω', Y s ω') * σY s ω')
        s) t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, Y s ω)) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (Y s ω) * bY s ω +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', Y s ω)) u) (X s ω) * (σX s ω) ^ 2 +
         (1 / 2) * deriv (fun v ↦ deriv (fun v' ↦ F (X s ω, v')) v) (Y s ω) * (σY s ω) ^ 2 +
         deriv (fun v ↦ deriv (fun u ↦ F (u, v)) (X s ω)) (Y s ω) * (σX s ω * σY s ω))
        ∂nnvolume := by
  classical
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hY_ad : Adapted ℱ Y := fun t ↦ (hY_pred.stronglyAdapted t).measurable
  have hHF := locallyBrownianIntegrable_sum_indicator_on hV hF hX_ad hX_cont hY_ad hY_cont
    hXY_mem hσX hσY
  have hp : IsStronglyPredictable ℱ (fun s ω' ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) (X s ω', Y s ω') * σX s ω' +
      V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) (X s ω', Y s ω') * σY s ω')
      s) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm₁ : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        V.indicator (fun q : ℝ × ℝ ↦ deriv (fun u ↦ F (u, q.2)) q.1) (X p.1 p.2, Y p.1 p.2) *
          σX p.1 p.2) :=
      (((measurable_indicator_of_isOpen_continuousOn hV
          (contDiffOn_partial_fst (n := 1) hV hF).continuousOn).comp
        (hX_pred.measurable.prodMk hY_pred.measurable)).stronglyMeasurable).mul
        hσX.isStronglyPredictable
    have hsm₂ : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        V.indicator (fun q : ℝ × ℝ ↦ deriv (fun v ↦ F (q.1, v)) q.2) (X p.1 p.2, Y p.1 p.2) *
          σY p.1 p.2) :=
      (((measurable_indicator_of_isOpen_continuousOn hV
          (contDiffOn_partial_snd (n := 1) hV hF).continuousOn).comp
        (hX_pred.measurable.prodMk hY_pred.measurable)).stronglyMeasurable).mul
        hσY.isStronglyPredictable
    have heq : Function.uncurry (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) (X s ω', Y s ω') * σX s ω' +
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2) (X s ω', Y s ω') * σY s ω')
        s) = (Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦
        V.indicator (fun q : ℝ × ℝ ↦ deriv (fun u ↦ F (u, q.2)) q.1) (X p.1 p.2, Y p.1 p.2) *
          σX p.1 p.2 +
        V.indicator (fun q : ℝ × ℝ ↦ deriv (fun v ↦ F (q.1, v)) q.2) (X p.1 p.2, Y p.1 p.2) *
          σY p.1 p.2) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
    rw [heq]; exact (hsm₁.add hsm₂).indicator (measurableSet_predictable_Iic_prod ℱ T)
  have hcongr := hW.localItoIntegral_congr_indist hc hHF hp fun _ ↦ by
    filter_upwards [hX_cont, hY_cont] with _ hcX hcY
    refine .of_forall fun s ↦ ?_
    rw [predictableLeftSample_eq_of_continuous hcX s,
      predictableLeftSample_eq_of_continuous hcY s]
  filter_upwards [hW.ito_formula_contDiffOn_correlated hc hV hF hX_ad hX_cont hY_ad hY_cont
    hXY_mem hσX hσY hbX hbY hX hY, hcongr] with ω hito heq t ht
  rw [← heq t]; exact hito t ht

/-! ### Section 2: Space–time open-domain `C²(V)` Itô formula, product rule, and sharpness -/

/-- **Space–time open-domain `C²(V)` Itô formula** for a strongly predictable continuous Brownian
semimartingale `X` driven by `W` on a raw filtration `ℱ`, obtained by specializing
`ito_formula_contDiffOn_correlated_predictable` to `Y s ω = (s : ℝ)` (`σY = 0`, `bY = 1`), where
the mixed `(X, t)` cross-variation term vanishes identically. -/
theorem ito_formula_spacetime_contDiffOn_predictable
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X σX bX : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω, (t : ℝ)) ∈ V)
    (hσX : LocallyBrownianIntegrable ℱ P σX)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σX t ω + ∫ s in Iic t, bX s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω, (t : ℝ)) - F (X 0 ω, 0) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) (X s ω', (s : ℝ)) *
          σX s ω') s) t ω +
      ∫ s in Iic t,
        (deriv (fun u ↦ F (u, (s : ℝ))) (X s ω) * bX s ω +
         deriv (fun v ↦ F (X s ω, v)) (s : ℝ) +
         (1 / 2) * deriv (fun u ↦ deriv (fun u' ↦ F (u', (s : ℝ))) u) (X s ω) * (σX s ω) ^ 2)
        ∂nnvolume := by
  have hY_pred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
    (show StronglyAdapted ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) from
      fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦
        NNReal.continuous_coe
  have hσ0 : LocallyBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hb1 : ∀ᵐ ω ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Iic T) nnvolume :=
    .of_forall fun _ ↦ integrableOn_const (by simp [nnvolume_Iic])
  have hY_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : ℝ) = (0 : ℝ) + hW.localItoIntegral 0 t ω +
      ∫ _ in Iic t, (1 : ℝ) ∂nnvolume := by
    filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t _
    rw [h0 t]; simp [Measure.real, nnvolume_Iic]
  filter_upwards [hW.ito_formula_contDiffOn_correlated_predictable hc hV hF hX_pred hX_cont
    hY_pred (.of_forall fun _ ↦ NNReal.continuous_coe) hX_mem hσX hσ0 hbX hb1 hX hY_eq]
    with ω hito t ht
  simpa only [Pi.zero_apply, NNReal.coe_zero, mul_zero, add_zero, mul_one,
    zero_pow two_ne_zero] using hito t ht

/-- **Itô product rule** for two strongly predictable continuous Brownian semimartingales `X, Y`
driven by a single filtered pre-Brownian motion `W` on a raw filtration `ℱ`, obtained by
specializing `ito_formula_contDiffOn_correlated_predictable` to `F (x, y) = x * y`. -/
theorem ito_product_rule_predictable
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {X Y σX σY bX bY : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hσX : LocallyBrownianIntegrable ℱ P σX) (hσY : LocallyBrownianIntegrable ℱ P σY)
    (hbX : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bX s ω) (Iic T) nnvolume)
    (hbY : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bY s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σX t ω + ∫ s in Iic t, bX s ω ∂nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + hW.localItoIntegral σY t ω + ∫ s in Iic t, bY s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω * Y t ω - X 0 ω * Y 0 ω =
      hW.localItoIntegral (fun s ω' ↦ X s ω' * σY s ω' + Y s ω' * σX s ω') t ω +
      ∫ s in Iic t, (X s ω * bY s ω + Y s ω * bX s ω + σX s ω * σY s ω) ∂nnvolume := by
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  have hF : ContDiffOn ℝ 2 F univ := (contDiff_fst.mul contDiff_snd).contDiffOn
  have hd1 (x y : ℝ) : deriv (fun u ↦ F (u, y)) x = y := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const y).deriv
  have hd2 (x y : ℝ) : deriv (fun v ↦ F (x, v)) y = x := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul x).deriv
  have hd11 (x y : ℝ) : deriv (fun u ↦ deriv (fun u' ↦ F (u', y)) u) x = 0 := by
    simp_rw [hd1]; exact deriv_const x y
  have hd22 (x y : ℝ) : deriv (fun v ↦ deriv (fun v' ↦ F (x, v')) v) y = 0 := by
    simp_rw [hd2]; exact deriv_const y x
  have hd12 (x y : ℝ) : deriv (fun v ↦ deriv (fun u ↦ F (u, v)) x) y = 1 := by
    simp_rw [hd1]; exact (hasDerivAt_id' y).deriv
  have hH_loc : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ X s ω' * σY s ω' + Y s ω' * σX s ω') :=
    (hσY.mul_continuous_predictable hX_pred hX_cont).add
      (hσX.mul_continuous_predictable hY_pred hY_cont)
  have hH_ind_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ (Iic T).indicator (fun _ ↦ Y s ω' * σX s ω' + X s ω' * σY s ω') s) := by
    have heq : (fun s ω' ↦ (Iic T).indicator (fun _ ↦ Y s ω' * σX s ω' + X s ω' * σY s ω') s) =
        fun s ω' ↦ if s ≤ T then X s ω' * σY s ω' + Y s ω' * σX s ω' else 0 := by
      ext s ω'; by_cases hs : s ≤ T <;> simp [hs, add_comm]
    rw [heq]; exact hH_loc.ite_le_const T
  have hstop_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      hW.localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦ Y s ω' * σX s ω' + X s ω' * σY s ω') s) t ω =
      hW.localItoIntegral (fun s ω' ↦ X s ω' * σY s ω' + Y s ω' * σX s ω') t ω := by
    have hpt (t : ℝ≥0) (ht : t ≤ T) :
        hW.localItoIntegral
          (fun s ω' ↦ (Iic T).indicator (fun _ ↦ Y s ω' * σX s ω' + X s ω' * σY s ω') s) t =ᵐ[P]
        hW.localItoIntegral (fun s ω' ↦ X s ω' * σY s ω' + Y s ω' * σX s ω') t := by
      filter_upwards [(hW.localItoIntegral_sub_indist hc hH_ind_loc hH_loc).ae_eq_eval t,
        hW.localItoIntegral_eq_zero_on_event_ae hc (hH_ind_loc.sub hH_loc) t] with ω hsub hzero
      have h0 : hW.localItoIntegral ((fun s ω' ↦
          (Iic T).indicator (fun _ ↦ Y s ω' * σX s ω' + X s ω' * σY s ω') s) -
          fun s ω' ↦ X s ω' * σY s ω' + Y s ω' * σX s ω') t ω = 0 :=
        hzero fun s hs ↦ by
          simp only [Pi.sub_apply, indicator_of_mem (show s ∈ Iic T from hs.2.trans ht)]
          ring
      dsimp only [Pi.sub_apply] at hsub; linarith
    exact ae_forall_Iic_of_rat_and_T
      ((hW.ae_continuous_localItoIntegral hc hH_ind_loc).mono fun _ h ↦ h.continuousOn)
      ((hW.ae_continuous_localItoIntegral hc hH_loc).mono fun _ h ↦ h.continuousOn)
      (hpt T le_rfl) (hpt 0 zero_le) fun q hq ↦ hpt ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
  filter_upwards [hW.ito_formula_contDiffOn_correlated_predictable hc isOpen_univ hF
      hX_pred hX_cont hY_pred hY_cont (.of_forall fun _ _ _ ↦ trivial) hσX hσY hbX hbY hX hY,
    hstop_eq] with ω hito hst t ht
  have h1 := hito t ht
  have hind : (fun s ω' ↦ (Iic T).indicator (fun _ ↦
      (univ : Set (ℝ × ℝ)).indicator (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1)
        (X s ω', Y s ω') * σX s ω' +
      (univ : Set (ℝ × ℝ)).indicator (fun p : ℝ × ℝ ↦ deriv (fun v ↦ F (p.1, v)) p.2)
        (X s ω', Y s ω') * σY s ω') s) =
      fun s ω' ↦ (Iic T).indicator (fun _ ↦ Y s ω' * σX s ω' + X s ω' * σY s ω') s := by
    ext s ω'; simp only [indicator_univ, hd1, hd2]
  rw [hind, hst t ht] at h1
  refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ ?_))
  rw [hd1, hd2, hd11, hd22, hd12]; ring

/-- **Brownian square identity** derived from `ito_product_rule_predictable` for `X = Y = W`:
`(W t ω - W 0 ω) ^ 2 = 2 * hW.localItoIntegral W t ω + t` (which is `(W t ω) ^ 2 = 2 ∫ W dW + t`
since `W 0 = 0` a.s.), witnessing the nonvanishing cross-variation drift `∫ 1 ds = t`. -/
theorem sq_sub_zero_eq_two_localItoIntegral_add_time
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      (W t ω - W 0 ω) ^ 2 = 2 * hW.localItoIntegral W t ω + (t : ℝ) := by
  have hσ1 : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hb0 : ∀ᵐ ω ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Iic T) nnvolume :=
    .of_forall fun _ ↦ integrableOn_zero
  have hW_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
      W t ω = W 0 ω + hW.localItoIntegral 1 t ω + ∫ _ in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hW.localItoIntegral_one_indist hc, hW.eval_zero_ae_eq_zero] with ω h1 h0 t _
    have hW0 : W 0 ω = 0 := h0
    rw [h1 t, hW0]; simp
  have hW_loc : LocallyBrownianIntegrable ℱ P W := by
    simpa only [Pi.one_apply, mul_one] using hσ1.mul_continuous_predictable hWp hc
  have h2W := hW.localItoIntegral_const_mul_indist hc 2 hW_loc
  have hWW : hW.localItoIntegral (fun s ω' ↦ W s ω' * (1 : ℝ) + W s ω' * (1 : ℝ)) ≡ᵐ[P]
      hW.localItoIntegral (fun s ω' ↦ (2 : ℝ) * W s ω') := by
    have heq : (fun s ω' ↦ W s ω' * (1 : ℝ) + W s ω' * (1 : ℝ)) =
        fun s ω' ↦ (2 : ℝ) * W s ω' := by ext s ω'; ring
    rw [heq]
  filter_upwards [hW.ito_product_rule_predictable hc hWp hc hWp hc hσ1 hσ1 hb0 hb0 hW_eq hW_eq,
    hW.eval_zero_ae_eq_zero, hWW, h2W] with ω hprod h0 hlin1 hlin2 t ht
  have hp := hprod t ht
  simp only [Pi.one_apply, mul_zero, add_zero, zero_add, one_mul, setIntegral_const, smul_eq_mul,
    Measure.real, nnvolume_Iic, ENNReal.coe_toReal] at hp
  have hW0 : W 0 ω = 0 := h0
  rw [hW0] at hp ⊢
  rw [hlin1 t, hlin2 t] at hp
  linarith [sq (W t ω)]

/-- **Sharpness witness for the cross-variation term**: for any `T > 0`, the naïve product rule
without the `∫ σX σY ds` cross-variation drift fails for `X = Y = W` (since `T ≠ 0` and `P` is a
probability measure). -/
theorem not_ito_product_rule_without_cross_variation
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {T : ℝ≥0} (hT : 0 < T) :
    ¬ (∀ᵐ ω ∂P, ∀ t ≤ T, W t ω * W t ω - W 0 ω * W 0 ω =
        hW.localItoIntegral (fun s ω' ↦ W s ω' * (1 : ℝ) + W s ω' * (1 : ℝ)) t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro hnaive
  have hσ1 : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    locallyBrownianIntegrable_const_iff.mpr stronglyMeasurable_const
  have hW_loc : LocallyBrownianIntegrable ℱ P W := by
    simpa only [Pi.one_apply, mul_one] using hσ1.mul_continuous_predictable hWp hc
  have h2W := hW.localItoIntegral_const_mul_indist hc 2 hW_loc
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hW.sq_sub_zero_eq_two_localItoIntegral_add_time hc hWp T, hnaive,
      hW.eval_zero_ae_eq_zero, h2W] with ω htrue hna h0 hlin
    have ht1 := htrue T le_rfl
    have ht2 := hna T le_rfl
    have heq : (fun s ω' ↦ W s ω' * (1 : ℝ) + W s ω' * (1 : ℝ)) =
        fun s ω' ↦ (2 : ℝ) * W s ω' := by ext s ω'; ring
    have hW0 : W 0 ω = 0 := h0
    rw [heq, hlin T, hW0] at ht2
    rw [hW0, sub_zero, sq] at ht1
    have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    linarith
  have h0P : P {ω | ¬ False} = 0 := ae_iff.mp hfalse
  have huniv : ({ω : Ω | ¬ False} : Set Ω) = univ := Set.ext fun _ ↦ by simp
  rw [huniv, measure_univ] at h0P
  exact one_ne_zero h0P

end

end TauCeti.Probability.IsFilteredPreBrownianReal

end OpenDomainCorrelatedIto

end
end
