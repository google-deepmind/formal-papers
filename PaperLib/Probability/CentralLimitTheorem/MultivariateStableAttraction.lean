module

public import PaperLib.Probability.CentralLimitTheorem.StablePolarBridge

import PaperLib.Probability.CentralLimitTheorem.ShiftedStableMoments
import PaperLib.Probability.CentralLimitTheorem.StableAttractionMoments
import PaperLib.Probability.CentralLimitTheorem.TriangularArrayCLT
import PaperLib.Probability.Distributions.StableDensity
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Multivariate Stable Domain of Attraction and Strict Stability

Establishes the complete multivariate $\alpha$-stable domain of attraction ($\alpha \in (0, 2)$) and
strict stability characterization on a finite-dimensional real inner product space $E$:

1. **Symmetry of spectral measures**
   (`ProbabilityTheory.isSymmetricAmbientSpectralMeasure_of_hasMultivariateStableTail`): every
   symmetric law satisfying `HasMultivariateStableTail μ α Γ` forces
   `IsSymmetricAmbientSpectralMeasure Γ`.
2. **General centered domain-of-attraction equivalence**
   (`ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_sub_shift_multivariateStable`,
   `ProbabilityTheory.hasMultivariateStableTail_of_tendstoInDistribution_sum_inv_rpow_sub_shift`,
   `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_sub_shift_iff_hasMultivariateStableTail`):
   convergence in distribution of `n ^ (-(1 / α)) • ∑ j, ξ n j - stableAttractionCentering μ α Γ n`
   to `multivariateStableMeasure α Γ` if and only if `HasMultivariateStableTail μ α Γ` holds.
3. **Uncentered domain-of-attraction theorems**
   (`ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_multivariateStable_of_lt_one`,
   `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_multivariateStable_of_symmetric`,
   `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_multivariateStable_of_one_lt`):
   convergence in distribution of `n ^ (-(1 / α)) • ∑ j, ξ n j` to
   `multivariateStableMeasure α Γ` from `HasMultivariateStableTail μ α Γ` when $\alpha \in (0, 1)$,
   when $\mu$ is symmetric, or when $\alpha \in (1, 2)$ with mean zero.
4. **Strict stability equivalence**
   (`ProbabilityTheory.convolutionPower_multivariateStableMeasure_eq_map_iff`,
   `ProbabilityTheory.isStrictlyStable_multivariateStableMeasure_iff`): characterization of strict
   stability by `α ≠ 1 ∨ ∫ s, s ∂Γ = 0`.
5. **Non-vacuity and sharpness witnesses**
   (`ProbabilityTheory.exists_twoDim_discrete_multivariateStable_attraction`,
   `ProbabilityTheory.not_tendstoInDistribution_uncentered_cauchy_dirac`).

## Main declarations

* `ProbabilityTheory.isSymmetricAmbientSpectralMeasure_of_hasMultivariateStableTail`.
* `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_sub_shift_multivariateStable`,
  `ProbabilityTheory.hasMultivariateStableTail_of_tendstoInDistribution_sum_inv_rpow_sub_shift`,
  `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_sub_shift_iff_hasMultivariateStableTail`.
* `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_multivariateStable_of_lt_one`,
  `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_multivariateStable_of_symmetric`,
  `ProbabilityTheory.tendstoInDistribution_sum_inv_rpow_multivariateStable_of_one_lt`.
* `ProbabilityTheory.convolutionPower_multivariateStableMeasure_eq_map_iff`,
  `ProbabilityTheory.isStrictlyStable_multivariateStableMeasure_iff`.
* `ProbabilityTheory.exists_twoDim_discrete_multivariateStable_attraction`,
  `ProbabilityTheory.not_tendstoInDistribution_uncentered_cauchy_dirac`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : ℝ) (n : ℕ) : E → Euc (Module.finrank ℝ E) :=
  (stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·)

private lemma measurable_scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α : ℝ) (n : ℕ) :
    Measurable (scaledIsoMap (E := E) α n) :=
  (stdOrthonormalBasis ℝ E).repr.continuous.measurable.comp
    (continuous_const.smul continuous_id).measurable

private abbrev scaledIsoMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E) (α : ℝ) (n : ℕ) :
    Measure (Euc (Module.finrank ℝ E)) :=
  μ.map (scaledIsoMap (E := E) α n)

private lemma isProbabilityMeasure_scaledIsoMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (α : ℝ) (n : ℕ) :
    IsProbabilityMeasure (scaledIsoMeasure μ α n) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr inferInstance

private lemma exists_sphere_null {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [SFinite μ] (d : E) {a b : ℝ} (hab : a < b) :
    ∃ ρ ∈ Set.Ioo a b, μ (Metric.sphere d ρ) = 0 := by
  have hcnt : {ρ : ℝ | 0 < μ ((fun x : E ↦ dist x d) ⁻¹' {ρ})}.Countable :=
    Measure.countable_meas_level_set_pos (μ := μ) (continuous_id.dist continuous_const).measurable
  have hpos : 0 < ENNReal.ofReal (b - a) := by simp [hab]
  rw [← Real.volume_Ioo, ← measure_sdiff_null (hcnt.measure_zero volume)] at hpos
  obtain ⟨ρ, hρ1, hρ2⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨ρ, hρ1, ?_⟩
  rw [show Metric.sphere d ρ = (fun x : E ↦ dist x d) ⁻¹' {ρ} from by ext x; simp [dist_eq_norm]]
  by_contra hne; exact hρ2 (pos_iff_ne_zero.mpr hne)

/-! ### Symmetry of spectral measures -/

section SpectralSymmetry

/-- If a symmetric probability measure `μ` satisfies `HasMultivariateStableTail μ α Γ` for
`α ∈ (0, 2)` and a spectral measure `Γ`, then `Γ` is a symmetric spectral measure. -/
theorem isSymmetricAmbientSpectralMeasure_of_hasMultivariateStableTail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    {μ : Measure E} (hμ_symm : μ.map Neg.neg = μ)
    (htail : HasMultivariateStableTail μ α Γ) :
    IsSymmetricAmbientSpectralMeasure Γ := by
  have := hΓ.isFiniteMeasure
  let Γn : Measure E := Γ.map Neg.neg
  have : IsFiniteMeasure Γn := Measure.isFiniteMeasure_map Γ Neg.neg
  let Γ₀ : Measure E := Γ + Γn
  let ι : Metric.sphere (0 : E) 1 → E := Subtype.val
  let C : Set (Set E) := {U : Set E | IsOpen U ∧ Γ (ι '' frontier (ι ⁻¹' U)) = 0 ∧
    Γn (ι '' frontier (ι ⁻¹' U)) = 0}
  have hC_pi : IsPiSystem C := by
    rintro U₁ hU₁ U₂ hU₂ _
    have hsub : ι '' frontier (ι ⁻¹' (U₁ ∩ U₂)) ⊆
        (ι '' frontier (ι ⁻¹' U₁)) ∪ (ι '' frontier (ι ⁻¹' U₂)) := by
      rintro _ ⟨s, hs, rfl⟩
      rcases frontier_inter_subset (ι ⁻¹' U₁) (ι ⁻¹' U₂) hs with h | h
      · exact Or.inl ⟨s, h.1, rfl⟩
      · exact Or.inr ⟨s, h.2, rfl⟩
    exact ⟨hU₁.1.inter hU₂.1, measure_mono_null hsub (measure_union_null hU₁.2.1 hU₂.2.1),
      measure_mono_null hsub (measure_union_null hU₁.2.2 hU₂.2.2)⟩
  have hC_gen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ hU ↦ hU.1.measurableSet)
    rw [BorelSpace.measurable_eq (α := E)]
    refine MeasurableSpace.generateFrom_le fun W hW ↦ ?_
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
    have hrad : ∀ d : E, ∀ q : ℚ, 0 < q →
        ∃ ρ ∈ Set.Ioo ((q : ℝ) / 2) q, Γ₀ (Metric.sphere d ρ) = 0 := fun d q hq ↦
      exists_sphere_null Γ₀ d (by
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq
        linarith)
    have : Countable D := hD_count.to_subtype
    let idx := fun p : D × {q : ℚ // 0 < q} ↦
      Metric.ball p.1.val (hrad p.1.val p.2.val p.2.property).choose
    have hB_sub : Set.range idx ⊆ C := by
      rintro _ ⟨p, rfl⟩
      obtain ⟨_, hρ_null⟩ := (hrad p.1.val p.2.val p.2.property).choose_spec
      have hfront : ι '' frontier (ι ⁻¹' Metric.ball p.1.val
          (hrad p.1.val p.2.val p.2.property).choose) ⊆
          Metric.sphere p.1.val (hrad p.1.val p.2.val p.2.property).choose := by
        rintro _ ⟨s, hs, rfl⟩
        exact Metric.frontier_ball_subset_sphere
          ⟨continuous_subtypeVal.closure_preimage_subset _ hs.1, fun hint ↦ hs.2
            (preimage_interior_subset_interior_preimage continuous_subtypeVal hint)⟩
      exact ⟨Metric.isOpen_ball,
        nonpos_iff_eq_zero.mp ((measure_mono hfront).trans (le_self_add.trans hρ_null.le)),
        nonpos_iff_eq_zero.mp ((measure_mono hfront).trans (le_add_self.trans hρ_null.le))⟩
    have hW_eq : W = ⋃ B ∈ {B ∈ Set.range idx | B ⊆ W}, B := by
      ext x; refine ⟨fun hxW ↦ ?_, fun hxU ↦ ?_⟩
      · obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW x hxW
        obtain ⟨q, hq0, _⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < ε / 2)
        have hq : (0 : ℚ) < q := by exact_mod_cast hq0
        obtain ⟨d, hdD, hxd⟩ := Metric.mem_closure_iff.mp (hD_dense x) ((q : ℝ) / 2)
          (by positivity)
        obtain ⟨hρ_mem, _⟩ := (hrad d q hq).choose_spec
        refine Set.mem_biUnion ⟨⟨⟨⟨d, hdD⟩, ⟨q, hq⟩⟩, rfl⟩, fun y hy ↦ hεW ?_⟩
          (by simpa [idx, Metric.mem_ball] using hxd.trans hρ_mem.1)
        have hy' : dist y d < (hrad d q hq).choose := by simpa [idx, Metric.mem_ball] using hy
        have hdx : dist d x < (q : ℝ) / 2 := by simpa [dist_comm] using hxd
        simpa [Metric.mem_ball] using (dist_triangle y d x).trans_lt (by linarith [hρ_mem.2])
      · rw [Set.mem_iUnion₂] at hxU; rcases hxU with ⟨B, ⟨_, hBW⟩, hxB⟩; exact hBW hxB
    rw [hW_eq]
    exact MeasurableSet.biUnion ((Set.countable_range idx).mono fun _ h ↦ h.1) fun B hB ↦
      MeasurableSpace.measurableSet_generateFrom (hB_sub hB.1)
  open scoped Pointwise in
  have hC_eq : ∀ U ∈ C, Γn U = Γ U := by
    intro U hU
    let σ : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 :=
      { toFun := fun s ↦ ⟨-s.val, by simp⟩, invFun := fun s ↦ ⟨-s.val, by simp⟩,
        left_inv := fun s ↦ Subtype.ext (neg_neg s.val),
        right_inv := fun s ↦ Subtype.ext (neg_neg s.val),
        continuous_toFun := continuous_subtypeVal.neg.subtype_mk (fun s ↦ by simp),
        continuous_invFun := continuous_subtypeVal.neg.subtype_mk (fun s ↦ by simp) }
    have hfront_neg : ι '' frontier (ι ⁻¹' (-U)) = Neg.neg ⁻¹' (ι '' frontier (ι ⁻¹' U)) := by
      rw [show ι ⁻¹' (-U) = σ ⁻¹' (ι ⁻¹' U) from by ext s; simp [ι, σ], ← σ.preimage_frontier]
      ext x; refine ⟨?_, ?_⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨σ s, hs, by simp [ι, σ]⟩
      · rintro ⟨s, hs, hxs⟩; refine ⟨σ.symm s, by simpa using hs, ?_⟩
        rw [show ι (σ.symm s) = -s.val from rfl, ← neg_neg x, ← hxs]
    have hUneg_front : Γ (ι '' frontier (ι ⁻¹' (-U))) = 0 := by
      have hmF : MeasurableSet (ι '' frontier (ι ⁻¹' U)) :=
        (Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap _
          isClosed_frontier).measurableSet
      rw [hfront_neg, ← Measure.map_apply measurable_neg hmF]; exact hU.2.2
    have hUneg_open : IsOpen (-U) := (Homeomorph.neg E).isOpen_preimage.mpr hU.1
    have ht1 := ((hasMultivariateStableTail_iff μ α Γ).mp htail) zero_lt_one
      hU.1.measurableSet hU.2.1
    have ht2 := ((hasMultivariateStableTail_iff μ α Γ).mp htail) zero_lt_one
      hUneg_open.measurableSet hUneg_front
    have hseq : (fun n : ℕ ↦ (n : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) * 1 < ‖y‖ ∧
          (‖y‖⁻¹ • y) ∈ -U}) =
        fun n : ℕ ↦ (n : ℝ) * μ.real {y : E | (n : ℝ) ^ (1 / α) * 1 < ‖y‖ ∧
          (‖y‖⁻¹ • y) ∈ U} := by
      funext n; congr 1
      have hset : Neg.neg ⁻¹' {y : E | (n : ℝ) ^ (1 / α) * 1 < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ U} =
          {y : E | (n : ℝ) ^ (1 / α) * 1 < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ -U} := by
        ext y; simp [smul_neg]
      have hm : MeasurableSet {y : E | (n : ℝ) ^ (1 / α) * 1 < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ U} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (hU.1.measurableSet.preimage (continuous_norm.measurable.inv.smul measurable_id))
      rw [measureReal_def, measureReal_def, ← hset]
      conv_rhs => rw [← hμ_symm]
      rw [Measure.map_apply measurable_neg hm]
    rw [hseq] at ht2
    have hpos : 0 < twoSidedStableTailConst α * (1 : ℝ) ^ (-α) := by
      have := twoSidedStableTailConst_pos hα; positivity
    have hreal_eq : Γ.real U = Γ.real (-U) :=
      mul_left_cancel₀ hpos.ne' (tendsto_nhds_unique ht1 ht2)
    have hΓnU : Γn.real U = Γ.real (-U) := by
      rw [measureReal_def, Measure.map_apply measurable_neg hU.1.measurableSet, ← measureReal_def]
      rfl
    rw [← hΓnU] at hreal_eq
    rw [← ENNReal.ofReal_toReal (measure_ne_top Γn U),
      ← ENNReal.ofReal_toReal (measure_ne_top Γ U), ← measureReal_def, ← measureReal_def, hreal_eq]
  exact isSymmetricAmbientSpectralMeasure_iff.mpr ⟨hΓ, ext_of_generate_finite C hC_gen hC_pi hC_eq
    (by simp [Measure.map_apply measurable_neg MeasurableSet.univ])⟩

end SpectralSymmetry

/-! ### General centered and uncentered domain-of-attraction theorems -/

section DomainOfAttraction

private lemma tendstoInDistribution_iso_iff {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₜ F) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : ∀ n, Ω n → E} {Z : Ω₀ → E} :
    TendstoInDistribution X atTop Z P P₀ ↔
      TendstoInDistribution (fun n ω ↦ e (X n ω)) atTop (e ∘ Z) P P₀ := by
  refine ⟨fun h ↦ h.continuous_comp e.continuous, fun h ↦ ?_⟩
  exact (h.continuous_comp e.symm.continuous).congr
    (fun n ↦ ae_of_all _ fun ω ↦ e.symm_apply_apply (X n ω))
    (ae_of_all _ fun ω ↦ e.symm_apply_apply (Z ω))

private lemma tendstoInDistribution_iff_of_eventuallyEq {F : Type*}
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X Y : ∀ n, Ω n → F} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hY : ∀ n, AEMeasurable (Y n) (P n)) (hXY : ∀ᶠ n in atTop, X n = Y n)
    {Z : Ω₀ → F} (hZ : AEMeasurable Z P₀) :
    TendstoInDistribution X atTop Z P P₀ ↔ TendstoInDistribution Y atTop Z P P₀ := by
  have hev : (fun n ↦ (⟨(P n).map (X n),
        (Measure.isProbabilityMeasure_map_iff (hX n)).mpr inferInstance⟩ :
          ProbabilityMeasure F)) =ᶠ[atTop]
      fun n ↦ ⟨(P n).map (Y n),
        (Measure.isProbabilityMeasure_map_iff (hY n)).mpr inferInstance⟩ :=
    hXY.mono fun n hn ↦ ProbabilityMeasure.toMeasure_injective (by
      change (P n).map (X n) = (P n).map (Y n)
      rw [hn])
  exact ⟨fun h ↦ ⟨hY, hZ, h.tendsto.congr' hev⟩,
    fun h ↦ ⟨hX, hZ, h.tendsto.congr' hev.symm⟩⟩

private lemma tendstoInDistribution_sum_inv_rpow_sub_shift_iff_charConditions
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    let iso := (stdOrthonormalBasis ℝ E).repr
    let μs := scaledIsoMeasure μ α
    let b : ℕ → Euc (Module.finrank ℝ E) := fun n ↦
      (n : ℝ)⁻¹ • iso (stableAttractionCentering μ α Γ n)
    let νs : ℕ → Measure (Euc (Module.finrank ℝ E)) := fun n ↦ (μs n).map (· - b n)
    let c := stableInfDivChar α Γ hΓ
    TendstoInDistribution
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω) -
          stableAttractionCentering μ α Γ n)
        atTop Z P P₀ ↔
      TendstoVagueAwayFromZero (fun n : ℕ ↦ (n : ℝ≥0∞) • νs n) c.levyMeasure ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) • Matrix.of fun i j ↦
          ∫ x in {x : Euc (Module.finrank ℝ E) | ‖x‖ < 1}, x i * x j ∂(νs n))
        atTop (𝓝 (modifiedCov c 1)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) • ∫ x in {x : Euc (Module.finrank ℝ E) | ‖x‖ < 1}, x ∂(νs n))
        atTop (𝓝 (modifiedDrift c 1)) := by
  intro iso μs b νs c
  let X : ∀ n, Ω n → E := fun n ω ↦
    (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω) - stableAttractionCentering μ α Γ n
  let g : ℕ → E → Euc (Module.finrank ℝ E) := fun n y ↦ scaledIsoMap (E := E) α n y - b n
  let η : ∀ n, Fin n → Ω n → Euc (Module.finrank ℝ E) := fun n j ω ↦ g n (ξ n j ω)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    (measurable_scaledIsoMap (E := E) α n).sub measurable_const
  have hX_meas : ∀ n, AEMeasurable (X n) (P n) := fun n ↦
    ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (hξ_law n j).aemeasurable).const_smul _).sub aemeasurable_const
  have hη_meas : ∀ n j, AEMeasurable (η n j) (P n) := fun n j ↦
    (hg_meas n).comp_aemeasurable (hξ_law n j).aemeasurable
  have hη_indep : ∀ n, iIndepFun (η n) (P n) := fun n ↦
    (hξ_indep n).comp (fun _ ↦ g n) (fun _ ↦ hg_meas n)
  have h_iso_sum_meas : ∀ n, AEMeasurable (fun ω ↦ iso (X n ω)) (P n) := fun n ↦
    iso.continuous.measurable.comp_aemeasurable (hX_meas n)
  have hη_sum_meas : ∀ n, AEMeasurable (fun ω ↦ ∑ j : Fin n, η n j ω) (P n) := fun n ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hη_meas n j
  have h_iso_eq : ∀ᶠ n in atTop,
      (fun ω ↦ iso (X n ω)) = fun ω ↦ ∑ j : Fin n, η n j ω := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [X, η, g, scaledIsoMap, Function.comp_apply]
    rw [map_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (n : ℝ) ^ (-(1 / α)) • iso (ξ n j ω) = iso ((n : ℝ) ^ (-(1 / α)) • ξ n j ω)
      rw [map_smul]
    · simp only [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, b, smul_smul,
        mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hνs_prob : ∀ n, IsProbabilityMeasure (νs n) := fun n ↦ by
    have _ := isProbabilityMeasure_scaledIsoMeasure μ α n
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hη_law : ∀ n j, (P n).map (η n j) = νs n := fun n j ↦ by
    let sub_b : Euc (Module.finrank ℝ E) → Euc (Module.finrank ℝ E) := fun x ↦ x - b n
    have hsub_m : Measurable sub_b := (continuous_id.sub continuous_const).measurable
    have hcomp : η n j = sub_b ∘ (scaledIsoMap (E := E) α n ∘ ξ n j) := rfl
    rw [hcomp, ← hsub_m.aemeasurable.map_map_of_aemeasurable
        ((measurable_scaledIsoMap (E := E) α n).comp_aemeasurable (hξ_law n j).aemeasurable),
      ← (measurable_scaledIsoMap (E := E) α n).aemeasurable.map_map_of_aemeasurable
        (hξ_law n j).aemeasurable,
      (hξ_law n j).map_eq]
  have hZ_law : P₀.map (iso ∘ Z) = infDivMeasure c := by
    rw [← iso.continuous.measurable.aemeasurable.map_map_of_aemeasurable hZ.aemeasurable,
      hZ.map_eq, infDivMeasure_stableInfDivChar hα hΓ]
  have hc_cont : c.levyMeasure {x | ‖x‖ = 1} = 0 := by
    rw [stableInfDivChar_levyMeasure]
    exact radialLevyMeasure_sphere_eq_zero hΓ 1
  rw [tendstoInDistribution_iso_iff iso.toHomeomorph]
  change TendstoInDistribution (fun n ω ↦ iso (X n ω)) atTop (iso ∘ Z) P P₀ ↔ _
  rw [tendstoInDistribution_iff_of_eventuallyEq h_iso_sum_meas hη_sum_meas h_iso_eq
      (iso.continuous.measurable.comp_aemeasurable hZ.aemeasurable)]
  exact tendstoInDistribution_sum_iid_array_self_iff
    (iso.continuous.measurable.comp_aemeasurable hZ.aemeasurable) hZ_law tendsto_id
    hη_meas hη_indep νs hη_law zero_lt_one hc_cont

/-- **General multivariate $\alpha$-stable domain of attraction (sufficient condition)**:
if `μ` satisfies `HasMultivariateStableTail μ α Γ` for `α ∈ (0, 2)`, then row sums of i.i.d.
variables with law `μ`, scaled by `n ^ (-(1 / α))` and centered by
`stableAttractionCentering μ α Γ n`, converge in distribution to `multivariateStableMeasure α Γ`. -/
theorem tendstoInDistribution_sum_inv_rpow_sub_shift_multivariateStable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (htail : HasMultivariateStableTail μ α Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω) -
        stableAttractionCentering μ α Γ n)
      atTop Z P P₀ := by
  have hiff := tendstoInDistribution_sum_inv_rpow_sub_shift_iff_charConditions
    hξ_indep hξ_law hα hΓ hZ
  dsimp only at hiff
  rw [hiff]
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  let b : ℕ → Euc (Module.finrank ℝ E) := fun n ↦
    (n : ℝ)⁻¹ • iso (stableAttractionCentering μ α Γ n)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h0 := (iso.continuous.tendsto 0).comp
      (tendsto_inv_smul_stableAttractionCentering μ hα.1 Γ)
    simpa [b, Function.comp_def, map_smul, map_zero] using h0
  have hb2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖b n‖ ^ 2) atTop (𝓝 0) :=
    tendsto_nat_mul_norm_sq_centering hα hΓ htail
  have hν_levy : IsLevyMeasure (radialLevyMeasure α Γ) := radialLevyMeasure_isLevyMeasure hΓ
  have _ : ∀ n, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hvague :
      TendstoVagueAwayFromZero (fun n : ℕ ↦ (n : ℝ≥0∞) • μs n) (radialLevyMeasure α Γ) :=
    tendstoVagueAwayFromZero_of_hasMultivariateStableTail hα hΓ htail
  have hvague_shift :
      TendstoVagueAwayFromZero (fun n : ℕ ↦ (n : ℝ≥0∞) • (μs n).map (· - b n))
        (stableInfDivChar α Γ hΓ).levyMeasure := by
    rw [stableInfDivChar_levyMeasure]
    have hmap : (fun n : ℕ ↦ ((n : ℝ≥0∞) • μs n).map (· + -b n)) =
        fun n : ℕ ↦ (n : ℝ≥0∞) • (μs n).map (· - b n) := by
      funext n
      rw [Measure.map_smul]
      · rfl
      · exact (continuous_id.add continuous_const).measurable.aemeasurable
    rw [← hmap]
    exact hvague.map_add hν_levy (by simpa using hb0.neg)
  exact ⟨hvague_shift,
    tendsto_truncatedCov_shifted hα hΓ htail hb0 hb2,
    tendsto_truncatedDrift_shifted hα hΓ htail⟩

/-- **General multivariate $\alpha$-stable domain of attraction (necessary condition)**:
if the normalized and shifted row sums converge in distribution to `multivariateStableMeasure α Γ`
for `α ∈ (0, 2)`, then `μ` satisfies `HasMultivariateStableTail μ α Γ`. -/
theorem hasMultivariateStableTail_of_tendstoInDistribution_sum_inv_rpow_sub_shift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀)
    (htend : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω) -
        stableAttractionCentering μ α Γ n)
      atTop Z P P₀) :
    HasMultivariateStableTail μ α Γ := by
  have hiff := tendstoInDistribution_sum_inv_rpow_sub_shift_iff_charConditions
    hξ_indep hξ_law hα hΓ hZ
  dsimp only at hiff
  rw [hiff] at htend
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  let b : ℕ → Euc (Module.finrank ℝ E) := fun n ↦
    (n : ℝ)⁻¹ • iso (stableAttractionCentering μ α Γ n)
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h0 := (iso.continuous.tendsto 0).comp
      (tendsto_inv_smul_stableAttractionCentering μ hα.1 Γ)
    simpa [b, Function.comp_def, map_smul, map_zero] using h0
  have hν_levy : IsLevyMeasure (radialLevyMeasure α Γ) := radialLevyMeasure_isLevyMeasure hΓ
  have _ : ∀ n, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hvague_shift := htend.1
  rw [stableInfDivChar_levyMeasure] at hvague_shift
  have hmap : (fun n : ℕ ↦ ((n : ℝ≥0∞) • μs n).map (· + -b n)) =
      fun n : ℕ ↦ (n : ℝ≥0∞) • (μs n).map (· - b n) := by
    funext n
    rw [Measure.map_smul]
    · rfl
    · exact (continuous_id.add continuous_const).measurable.aemeasurable
  rw [← hmap, tendstoVagueAwayFromZero_map_add_iff hν_levy (by simpa using hb0.neg)]
    at hvague_shift
  exact hasMultivariateStableTail_of_tendstoVagueAwayFromZero hα hΓ hvague_shift

/-- **General multivariate $\alpha$-stable domain-of-attraction characterization**: for
`α ∈ (0, 2)` and a spectral measure `Γ`, the normalized shifted row sums converge in distribution
to `multivariateStableMeasure α Γ` if and only if `HasMultivariateStableTail μ α Γ` holds. -/
theorem tendstoInDistribution_sum_inv_rpow_sub_shift_iff_hasMultivariateStableTail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    TendstoInDistribution
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω) -
          stableAttractionCentering μ α Γ n)
        atTop Z P P₀ ↔
      HasMultivariateStableTail μ α Γ :=
  ⟨hasMultivariateStableTail_of_tendstoInDistribution_sum_inv_rpow_sub_shift
      hξ_indep hξ_law hα hΓ hZ,
    fun htail ↦ tendstoInDistribution_sum_inv_rpow_sub_shift_multivariateStable
      hξ_indep hξ_law hα hΓ htail hZ⟩

private lemma tendstoInDistribution_sum_inv_rpow_of_drift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (htail : HasMultivariateStableTail μ α Γ)
    (hdrift : Tendsto
      (fun n : ℕ ↦ (n : ℝ) • ∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z
        ∂(scaledIsoMeasure μ α n))
      atTop (𝓝 (modifiedDrift (stableInfDivChar α Γ hΓ) 1)))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω))
      atTop Z P P₀ := by
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  let c := stableInfDivChar α Γ hΓ
  let η : ∀ n, Fin n → Ω n → Euc (Module.finrank ℝ E) :=
    fun n j ω ↦ scaledIsoMap (E := E) α n (ξ n j ω)
  have hη_meas : ∀ n j, AEMeasurable (η n j) (P n) := fun n j ↦
    (measurable_scaledIsoMap (E := E) α n).comp_aemeasurable (hξ_law n j).aemeasurable
  have hη_indep : ∀ n, iIndepFun (η n) (P n) := fun n ↦
    (hξ_indep n).comp (fun _ ↦ scaledIsoMap (E := E) α n)
      (fun _ ↦ measurable_scaledIsoMap (E := E) α n)
  have hη_law : ∀ n j, (P n).map (η n j) = μs n := fun n j ↦ by
    change (P n).map ((scaledIsoMap (E := E) α n) ∘ (ξ n j)) = μs n
    rw [← (measurable_scaledIsoMap (E := E) α n).aemeasurable.map_map_of_aemeasurable
      (hξ_law n j).aemeasurable, (hξ_law n j).map_eq]
  have hZ_law : P₀.map (iso ∘ Z) = infDivMeasure c := by
    rw [← iso.continuous.measurable.aemeasurable.map_map_of_aemeasurable hZ.aemeasurable,
      hZ.map_eq, infDivMeasure_stableInfDivChar hα hΓ]
  have _ : ∀ n, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hvague : TendstoVagueAwayFromZero (fun n : ℕ ↦ (n : ℝ≥0∞) • μs n) c.levyMeasure := by
    rw [stableInfDivChar_levyMeasure]
    exact tendstoVagueAwayFromZero_of_hasMultivariateStableTail hα hΓ htail
  have hcov : Tendsto
      (fun n : ℕ ↦ (n : ℝ) • Matrix.of fun i j ↦
        ∫ x in {x : Euc (Module.finrank ℝ E) | ‖x‖ < 1}, x i * x j ∂(μs n))
      atTop (𝓝 (modifiedCov c 1)) := by
    have h0 := tendsto_truncatedCov_shifted hα hΓ htail
      (b := fun _ ↦ (0 : Euc (Module.finrank ℝ E))) tendsto_const_nhds (by simp)
    have hsub0 : (fun x : Euc (Module.finrank ℝ E) ↦ x - 0) = id := funext fun x ↦ sub_zero x
    simp_rw [hsub0, Measure.map_id] at h0
    exact h0
  have hc_cont : c.levyMeasure {x | ‖x‖ = 1} = 0 := by
    rw [stableInfDivChar_levyMeasure]; exact radialLevyMeasure_sphere_eq_zero hΓ 1
  have harr := (tendstoInDistribution_sum_iid_array_self_iff
    (iso.continuous.measurable.comp_aemeasurable hZ.aemeasurable) hZ_law tendsto_id
    hη_meas hη_indep μs hη_law zero_lt_one hc_cont).mpr ⟨hvague, hcov, hdrift⟩
  have heq : (fun (n : ℕ) ω ↦ iso ((n : ℝ) ^ (-(1 / α)) • ∑ j : Fin n, ξ n j ω)) =
      fun n ω ↦ ∑ j : Fin n, η n j ω := by
    funext n ω
    dsimp only [η, scaledIsoMap, Function.comp_apply]
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (n : ℝ) ^ (-(1 / α)) • iso (ξ n j ω) = iso ((n : ℝ) ^ (-(1 / α)) • ξ n j ω)
    rw [map_smul]
  rw [tendstoInDistribution_iso_iff iso.toHomeomorph]
  change TendstoInDistribution (fun (n : ℕ) ω ↦ iso ((n : ℝ) ^ (-(1 / α)) • ∑ j : Fin n, ξ n j ω))
    atTop (iso ∘ Z) P P₀
  rw [heq]
  exact harr

/-- **Uncentered multivariate $\alpha$-stable attraction ($\alpha \in (0, 1)$)**:
for `α ∈ (0, 1)`, no centering is required under `HasMultivariateStableTail μ α Γ`. -/
theorem tendstoInDistribution_sum_inv_rpow_multivariateStable_of_lt_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (htail : HasMultivariateStableTail μ α Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω))
      atTop Z P P₀ :=
  tendstoInDistribution_sum_inv_rpow_of_drift hξ_indep hξ_law
    ⟨hα.1, hα.2.trans one_lt_two⟩ hΓ htail
    (tendsto_truncatedDrift_unshifted_lt_one hα hΓ htail) hZ

/-- **Uncentered multivariate $\alpha$-stable attraction (symmetric laws)**:
for `α ∈ (0, 2)`, if `μ` is symmetric (`μ.map Neg.neg = μ`) and satisfies
`HasMultivariateStableTail μ α Γ`, then no centering is required. -/
theorem tendstoInDistribution_sum_inv_rpow_multivariateStable_of_symmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ_symm : μ.map Neg.neg = μ)
    (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (htail : HasMultivariateStableTail μ α Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω))
      atTop Z P P₀ := by
  have hΓ_symm : IsSymmetricAmbientSpectralMeasure Γ :=
    isSymmetricAmbientSpectralMeasure_of_hasMultivariateStableTail hα hΓ hμ_symm htail
  let μs := scaledIsoMeasure μ α
  have hμs_symm : ∀ n : ℕ, (μs n).map Neg.neg = μs n := fun n ↦ by
    have h1 : (Neg.neg : Euc (Module.finrank ℝ E) → Euc (Module.finrank ℝ E)) ∘
        scaledIsoMap (E := E) α n = scaledIsoMap (E := E) α n ∘ Neg.neg := by
      ext y; simp [scaledIsoMap, map_neg, smul_neg]
    dsimp only [μs, scaledIsoMeasure]
    rw [Measure.map_map measurable_neg (measurable_scaledIsoMap (E := E) α n), h1,
      ← Measure.map_map (measurable_scaledIsoMap (E := E) α n) measurable_neg, hμ_symm]
  have hdrift0 : ∀ n : ℕ,
      (n : ℝ) • ∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z ∂(μs n) = 0 := fun n ↦ by
    let B : Set (Euc (Module.finrank ℝ E)) := {z | ‖z‖ < 1}
    have hmB : MeasurableSet B := (isOpen_lt continuous_norm continuous_const).measurableSet
    have hpre : Neg.neg ⁻¹' B = B := by ext z; simp [B]
    have hneg_int : ∫ z in B, z ∂(μs n) = -∫ z in B, z ∂(μs n) := by
      calc ∫ z in B, z ∂(μs n)
            = ∫ z in B, z ∂((μs n).map Neg.neg) := by rw [hμs_symm n]
        _ = ∫ z, B.indicator id z ∂((μs n).map Neg.neg) := (integral_indicator hmB).symm
        _ = ∫ z, B.indicator id (-z) ∂(μs n) :=
              integral_map measurable_neg.aemeasurable
                (measurable_id.indicator hmB).aestronglyMeasurable
        _ = -∫ z, B.indicator id z ∂(μs n) := by
              rw [← integral_neg]
              refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
              by_cases hz : z ∈ B
              · have hnz : -z ∈ B := by rwa [← hpre] at hz
                simp [Set.indicator_of_mem hz, Set.indicator_of_mem hnz]
              · have hnz : -z ∉ B := by rwa [← hpre] at hz
                simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hnz]
        _ = -∫ z in B, z ∂(μs n) := by rw [integral_indicator hmB]; rfl
    have hself : ∫ z in B, z ∂(μs n) = 0 := by
      have h2 : (2 : ℝ) • ∫ z in B, z ∂(μs n) = 0 := by
        rw [two_smul]
        nth_rw 2 [hneg_int]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    change (n : ℝ) • ∫ z in B, z ∂(μs n) = 0
    rw [hself, smul_zero]
  have hmod0 : modifiedDrift (stableInfDivChar α Γ hΓ) 1 = 0 := by
    rw [modifiedDrift_eq_self_of_one _
        (by rw [stableInfDivChar_levyMeasure]; exact radialLevyMeasure_sphere_eq_zero hΓ 1),
      stableInfDivChar_drift, hΓ_symm.integral_id_eq_zero, smul_zero, map_zero]
  refine tendstoInDistribution_sum_inv_rpow_of_drift hξ_indep hξ_law hα hΓ htail ?_ hZ
  rw [hmod0]
  exact tendsto_const_nhds.congr fun n ↦ (hdrift0 n).symm

/-- **Uncentered multivariate $\alpha$-stable attraction ($\alpha \in (1, 2)$ with mean zero)**:
for `α ∈ (1, 2)`, if `μ` is integrable with mean `∫ y, y ∂μ = 0` and satisfies
`HasMultivariateStableTail μ α Γ`, then no centering is required. -/
theorem tendstoInDistribution_sum_inv_rpow_multivariateStable_of_one_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Fin n → Ω n → E} (hξ_indep : ∀ n, iIndepFun (ξ n) (P n))
    {μ : Measure E} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hmean : ∫ y : E, y ∂μ = 0) (hξ_law : ∀ n j, HasLaw (ξ n j) μ (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo 1 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (htail : HasMultivariateStableTail μ α Γ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Z : Ω₀ → E} (hZ : HasLaw Z (multivariateStableMeasure α Γ) P₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / α)) • (∑ j : Fin n, ξ n j ω))
      atTop Z P P₀ :=
  tendstoInDistribution_sum_inv_rpow_of_drift hξ_indep hξ_law
    ⟨zero_lt_one.trans hα.1, hα.2⟩ hΓ htail
    (tendsto_truncatedDrift_unshifted_one_lt hint hmean hα hΓ htail) hZ

end DomainOfAttraction

/-! ### Strict stability characterization -/

section StrictStability

private lemma multivariateStableExponent_one_integrand_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w s : E) :
    ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) * (1 + Complex.I * (2 / Real.pi : ℂ) *
        (Real.sign ⟪w, s⟫_ℝ : ℂ) * (Real.log |⟪w, s⟫_ℝ| : ℂ)) =
      ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) +
        Complex.I * (2 / Real.pi : ℂ) * ((⟪w, s⟫_ℝ * Real.log ⟪w, s⟫_ℝ : ℝ) : ℂ) := by
  have hsign : |⟪w, s⟫_ℝ| * Real.sign ⟪w, s⟫_ℝ = ⟪w, s⟫_ℝ := by
    rcases lt_trichotomy ⟪w, s⟫_ℝ 0 with h | h | h
    · rw [abs_of_neg h, Real.sign_of_neg h]; ring
    · rw [h, abs_zero, zero_mul]
    · rw [abs_of_pos h, Real.sign_of_pos h, mul_one]
  rw [Real.log_abs]
  have hcast : ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) * (Real.sign ⟪w, s⟫_ℝ : ℂ) = (⟪w, s⟫_ℝ : ℂ) := by
    rw [← Complex.ofReal_mul, hsign]
  calc ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) * (1 + Complex.I * (2 / Real.pi : ℂ) *
          (Real.sign ⟪w, s⟫_ℝ : ℂ) * (Real.log ⟪w, s⟫_ℝ : ℂ))
      = ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) + Complex.I * (2 / Real.pi : ℂ) *
          (((|⟪w, s⟫_ℝ| : ℝ) : ℂ) * (Real.sign ⟪w, s⟫_ℝ : ℂ)) * (Real.log ⟪w, s⟫_ℝ : ℂ) := by
          ring
    _ = ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) +
          Complex.I * (2 / Real.pi : ℂ) * ((⟪w, s⟫_ℝ * Real.log ⟪w, s⟫_ℝ : ℝ) : ℂ) := by
          rw [hcast, Complex.ofReal_mul]; ring

private lemma integrable_multivariateStableExponent_one_integrand {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (w : E) :
    Integrable (fun s : E ↦ ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) * (1 + Complex.I * (2 / Real.pi : ℂ) *
        (Real.sign ⟪w, s⟫_ℝ : ℂ) * (Real.log |⟪w, s⟫_ℝ| : ℂ))) Γ := by
  have _ := hΓ.isFiniteMeasure
  have hcont : Continuous (fun s : E ↦ ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) +
      Complex.I * (2 / Real.pi : ℂ) * ((⟪w, s⟫_ℝ * Real.log ⟪w, s⟫_ℝ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id).abs).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_mul_log.comp (continuous_const.inner continuous_id))))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcont.continuousOn
  have hint : Integrable (fun s : E ↦ ((|⟪w, s⟫_ℝ| : ℝ) : ℂ) +
      Complex.I * (2 / Real.pi : ℂ) * ((⟪w, s⟫_ℝ * Real.log ⟪w, s⟫_ℝ : ℝ) : ℂ)) Γ := by
    refine (integrable_const C).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hΓ.ae_norm_eq_one] with s hs
    exact hC s (by simp [Metric.mem_closedBall, dist_zero_right, hs])
  exact hint.congr (ae_of_all _ fun s ↦ (multivariateStableExponent_one_integrand_eq w s).symm)

private lemma multivariateStableExponent_one_two_smul_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    multivariateStableExponent 1 Γ ((2 : ℝ) • u) - 2 * multivariateStableExponent 1 Γ u =
      -Complex.I * ((4 * Real.log 2 / Real.pi : ℝ) : ℂ) * (⟪u, ∫ s, s ∂Γ⟫_ℝ : ℂ) := by
  have _ := hΓ.isFiniteMeasure
  have hint_id : Integrable (id : E → E) Γ := by
    refine (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id ?_
    filter_upwards [hΓ.ae_norm_eq_one] with s hs
    simp [hs]
  rw [multivariateStableExponent_one, multivariateStableExponent_one]
  have h1 := integrable_multivariateStableExponent_one_integrand hΓ u
  have h2 := integrable_multivariateStableExponent_one_integrand hΓ ((2 : ℝ) • u)
  have hring : ∀ x y : ℂ, -x - 2 * -y = -(x - 2 * y) := fun x y ↦ by ring
  rw [hring, ← integral_const_mul, ← integral_sub h2 (h1.const_mul 2)]
  have hpt : ∀ s : E,
      ((|⟪(2 : ℝ) • u, s⟫_ℝ| : ℝ) : ℂ) * (1 + Complex.I * (2 / Real.pi : ℂ) *
          (Real.sign ⟪(2 : ℝ) • u, s⟫_ℝ : ℂ) * (Real.log |⟪(2 : ℝ) • u, s⟫_ℝ| : ℂ)) -
        2 * (((|⟪u, s⟫_ℝ| : ℝ) : ℂ) * (1 + Complex.I * (2 / Real.pi : ℂ) *
          (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.log |⟪u, s⟫_ℝ| : ℂ))) =
        Complex.I * ((4 * Real.log 2 / Real.pi : ℝ) : ℂ) * (⟪u, s⟫_ℝ : ℂ) := fun s ↦ by
    rw [multivariateStableExponent_one_integrand_eq, multivariateStableExponent_one_integrand_eq,
      real_inner_smul_left]
    have hlog : 2 * ⟪u, s⟫_ℝ * Real.log (2 * ⟪u, s⟫_ℝ) - 2 * (⟪u, s⟫_ℝ * Real.log ⟪u, s⟫_ℝ) =
        2 * Real.log 2 * ⟪u, s⟫_ℝ := by
      by_cases hr : ⟪u, s⟫_ℝ = 0
      · simp [hr]
      · rw [Real.log_mul two_ne_zero hr]; ring
    rw [abs_mul, abs_of_pos zero_lt_two]
    calc ((2 * |⟪u, s⟫_ℝ| : ℝ) : ℂ) + Complex.I * (2 / (Real.pi : ℂ)) *
            ((2 * ⟪u, s⟫_ℝ * Real.log (2 * ⟪u, s⟫_ℝ) : ℝ) : ℂ) -
          2 * (((|⟪u, s⟫_ℝ| : ℝ) : ℂ) + Complex.I * (2 / (Real.pi : ℂ)) *
            ((⟪u, s⟫_ℝ * Real.log ⟪u, s⟫_ℝ : ℝ) : ℂ))
        = Complex.I * (2 / (Real.pi : ℂ)) *
            ((2 * ⟪u, s⟫_ℝ * Real.log (2 * ⟪u, s⟫_ℝ) -
              2 * (⟪u, s⟫_ℝ * Real.log ⟪u, s⟫_ℝ) : ℝ) : ℂ) := by
          push_cast; ring
      _ = Complex.I * (2 / (Real.pi : ℂ)) * ((2 * Real.log 2 * ⟪u, s⟫_ℝ : ℝ) : ℂ) := by
          rw [hlog]
      _ = Complex.I * ((4 * Real.log 2 / (Real.pi : ℝ) : ℝ) : ℂ) * (⟪u, s⟫_ℝ : ℂ) := by
          push_cast; ring
  simp_rw [hpt]
  have hinner : ∫ s : E, ⟪u, s⟫_ℝ ∂Γ = ⟪u, ∫ s : E, s ∂Γ⟫_ℝ := by
    simpa [innerSL_apply_apply] using (innerSL ℝ (E := E) u).integral_comp_comm hint_id
  have hco : ∫ s : E, (⟪u, s⟫_ℝ : ℂ) ∂Γ = (⟪u, ∫ s : E, s ∂Γ⟫_ℝ : ℂ) := by
    have h1 := Complex.ofRealCLM.integral_comp_comm ((innerSL ℝ (E := E) u).integrable_comp hint_id)
    simp only [Complex.ofRealCLM_apply, innerSL_apply_apply, id_eq] at h1
    rw [h1, hinner]
  rw [integral_const_mul, hco]
  ring

private lemma convolutionPower_two_ne_map_two_of_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (hv0 : ∫ s, s ∂Γ ≠ 0) :
    (multivariateStableMeasure 1 Γ).convolutionPower 2 ≠
      (multivariateStableMeasure 1 Γ).map (((2 : ℝ) ^ (1 / (1 : ℝ))) • ·) := by
  intro h2
  have hα : (1 : ℝ) ∈ Set.Ioo 0 2 := by norm_num
  have hvnorm : 0 < ‖∫ s : E, s ∂Γ‖ := norm_pos_iff.mpr hv0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let μ := multivariateStableMeasure 1 Γ
  let u : E := (Real.pi ^ 2 / (4 * Real.log 2 * ‖∫ s : E, s ∂Γ‖ ^ 2)) • ∫ s : E, s ∂Γ
  have hcf := congrFun (congrArg charFun h2) u
  rw [Measure.charFun_convolutionPower, charFun_multivariateStableMeasure hα hΓ u] at hcf
  have hmap_cf : charFun (μ.map (((2 : ℝ) ^ (1 / (1 : ℝ))) • ·)) u =
      Complex.exp (multivariateStableExponent 1 Γ ((2 : ℝ) • u)) := by
    have hm : Measurable (fun x : E ↦ ((2 : ℝ) ^ (1 / (1 : ℝ))) • x) :=
      (continuous_const.smul continuous_id).measurable
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    have harg : (fun x : E ↦ Complex.exp (↑⟪((2 : ℝ) ^ (1 / (1 : ℝ))) • x, u⟫_ℝ * Complex.I)) =
        fun x : E ↦ Complex.exp (↑⟪x, (2 : ℝ) • u⟫_ℝ * Complex.I) := by
      ext x
      rw [div_one, Real.rpow_one, real_inner_smul_left]
      exact congrArg (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
        (real_inner_smul_right x u 2).symm
    rw [harg, ← charFun_apply]
    exact charFun_multivariateStableMeasure hα hΓ ((2 : ℝ) • u)
  rw [hmap_cf, ← Complex.exp_natCast_mul] at hcf
  have hexp : Complex.exp (multivariateStableExponent 1 Γ ((2 : ℝ) • u) -
      2 * multivariateStableExponent 1 Γ u) = 1 := by
    rw [Complex.exp_sub, ← hcf, Nat.cast_ofNat, div_self (Complex.exp_ne_zero _)]
  have huv : ⟪u, ∫ s, s ∂Γ⟫_ℝ = Real.pi ^ 2 / (4 * Real.log 2) := by
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hlog2.ne', hvnorm.ne']
  have hdiff : multivariateStableExponent 1 Γ ((2 : ℝ) • u) -
      2 * multivariateStableExponent 1 Γ u = -Complex.I * Real.pi := by
    rw [multivariateStableExponent_one_two_smul_sub hΓ u, huv]
    have hcalc : (4 * Real.log 2 / Real.pi) * (Real.pi ^ 2 / (4 * Real.log 2)) = Real.pi := by
      field_simp [Real.pi_pos.ne', hlog2.ne']
    rw [mul_assoc, ← Complex.ofReal_mul, hcalc]
  rw [hdiff] at hexp
  have hneg1 : Complex.exp (-Complex.I * Real.pi) = -1 := by
    rw [show (-Complex.I * Real.pi : ℂ) = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  rw [hneg1] at hexp
  norm_num at hexp

/-- **Strict stability characterization (convolution powers)**: for `α ∈ (0, 2)` and a spectral
measure `Γ`, `(multivariateStableMeasure α Γ).convolutionPower n` equals the dilation
`(n ^ (1 / α) • ·)_* (multivariateStableMeasure α Γ)` for all `n ≥ 1` if and only if
`α ≠ 1 ∨ ∫ s, s ∂Γ = 0`. -/
theorem convolutionPower_multivariateStableMeasure_eq_map_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    (∀ n : ℕ, 1 ≤ n →
        (multivariateStableMeasure α Γ).convolutionPower n =
          (multivariateStableMeasure α Γ).map (((n : ℝ) ^ (1 / α)) • ·)) ↔
      α ≠ 1 ∨ ∫ s, s ∂Γ = 0 := by
  let μ := multivariateStableMeasure α Γ
  constructor
  · intro hpow
    by_cases hα1 : α = 1
    · right
      by_contra hv0
      subst hα1
      exact convolutionPower_two_ne_map_two_of_one hΓ hv0 (hpow 2 (by norm_num))
    · exact Or.inl hα1
  · intro hstrict n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hc_nn : 0 ≤ (n : ℝ) ^ (1 / α) := by positivity
    have _ : IsProbabilityMeasure (μ.convolutionPower n) := inferInstance
    have _ : IsProbabilityMeasure (μ.map (((n : ℝ) ^ (1 / α)) • ·)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_const.smul continuous_id).measurable.aemeasurable).mpr inferInstance
    refine (eq_multivariateStableMeasure_of_charFun hα (hΓ.smul n) fun u ↦ ?_).trans
      (eq_multivariateStableMeasure_of_charFun hα (hΓ.smul n) fun u ↦ ?_).symm
    · rw [Measure.charFun_convolutionPower, charFun_multivariateStableMeasure hα hΓ u,
        ← Complex.exp_natCast_mul, multivariateStableExponent_smul_spectral]
      simp
    · have hm : Measurable (fun x : E ↦ ((n : ℝ) ^ (1 / α)) • x) :=
        (continuous_const.smul continuous_id).measurable
      rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
      have harg : (fun x : E ↦ Complex.exp (↑⟪((n : ℝ) ^ (1 / α)) • x, u⟫_ℝ * Complex.I)) =
          fun x : E ↦ Complex.exp (↑⟪x, ((n : ℝ) ^ (1 / α)) • u⟫_ℝ * Complex.I) := by
        ext x; rw [real_inner_smul_left, real_inner_smul_right]
      rw [harg, ← charFun_apply, charFun_multivariateStableMeasure hα hΓ _,
        multivariateStableExponent_smul_arg hα.1 hΓ hstrict hc_nn u,
        multivariateStableExponent_smul_spectral]
      have hrpow : ((n : ℝ) ^ (1 / α)) ^ α = n := by
        rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
      rw [hrpow, NNReal.coe_natCast]

/-- **Strict stability equivalence (general two-term scaling)**: for `α ∈ (0, 2)` and a spectral
measure `Γ`, `((a • ·)_* μ) ∗ ((b • ·)_* μ) = (((a ^ α + b ^ α) ^ (1 / α) • ·)_* μ)` holds
for all `a, b > 0` if and only if `α ≠ 1 ∨ ∫ s, s ∂Γ = 0`. -/
theorem isStrictlyStable_multivariateStableMeasure_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    (∀ {a b : ℝ}, 0 < a → 0 < b →
        (multivariateStableMeasure α Γ).map (a • ·) ∗
          (multivariateStableMeasure α Γ).map (b • ·) =
          (multivariateStableMeasure α Γ).map (((a ^ α + b ^ α) ^ (1 / α)) • ·)) ↔
      α ≠ 1 ∨ ∫ s, s ∂Γ = 0 := by
  let μ := multivariateStableMeasure α Γ
  constructor
  · intro hstrict
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨rfl, hv0⟩
    have h2 : μ.convolutionPower 2 = μ.map (((2 : ℝ) ^ (1 / (1 : ℝ))) • ·) := by
      have h11 := hstrict zero_lt_one zero_lt_one
      have hid : (fun x : E ↦ (1 : ℝ) • x) = id := by ext x; simp
      rw [hid, Measure.map_id] at h11
      change μ ∗ μ = μ.map (((1 ^ 1 + 1 ^ 1 : ℝ) ^ (1 / (1 : ℝ))) • ·) at h11
      rw [← Measure.convolutionPower_one μ, ← Measure.convolutionPower_add,
        one_add_one_eq_two, Real.one_rpow, one_add_one_eq_two, Measure.convolutionPower_one] at h11
      exact h11
    exact convolutionPower_two_ne_map_two_of_one hΓ hv0 h2
  · intro hstrict a b ha hb
    let c₁ : ℝ≥0 := ⟨a ^ α, by positivity⟩
    let c₂ : ℝ≥0 := ⟨b ^ α, by positivity⟩
    have hmap_char : ∀ r : ℝ, 0 ≤ r → ∀ u : E,
        charFun (μ.map (r • ·)) u =
          Complex.exp (((r ^ α : ℝ) : ℂ) * multivariateStableExponent α Γ u) := fun r hr u ↦ by
      have hm : Measurable (fun x : E ↦ r • x) := (continuous_const.smul continuous_id).measurable
      rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
      have harg : (fun x : E ↦ Complex.exp (↑⟪r • x, u⟫_ℝ * Complex.I)) =
          fun x : E ↦ Complex.exp (↑⟪x, r • u⟫_ℝ * Complex.I) := by
        ext x; rw [real_inner_smul_left, real_inner_smul_right]
      rw [harg, ← charFun_apply, charFun_multivariateStableMeasure hα hΓ _,
        multivariateStableExponent_smul_arg hα.1 hΓ hstrict hr u]
    have _ : IsProbabilityMeasure (μ.map (a • ·)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_const.smul continuous_id).measurable.aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure (μ.map (b • ·)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_const.smul continuous_id).measurable.aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure (μ.map (((a ^ α + b ^ α) ^ (1 / α)) • ·)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_const.smul continuous_id).measurable.aemeasurable).mpr inferInstance
    refine (eq_multivariateStableMeasure_of_charFun hα (hΓ.smul (c₁ + c₂)) fun u ↦ ?_).trans
      (eq_multivariateStableMeasure_of_charFun hα (hΓ.smul (c₁ + c₂)) fun u ↦ ?_).symm
    · rw [MeasureTheory.charFun_conv, hmap_char a ha.le u, hmap_char b hb.le u, ← Complex.exp_add,
        multivariateStableExponent_smul_spectral]
      congr 1
      have hcoe : ((c₁ + c₂ : ℝ≥0) : ℂ) = ((a ^ α : ℝ) : ℂ) + ((b ^ α : ℝ) : ℂ) := by
        rw [NNReal.coe_add, Complex.ofReal_add]; rfl
      rw [hcoe, add_mul]
    · have hs_pos : 0 < a ^ α + b ^ α :=
        add_pos (Real.rpow_pos_of_pos ha α) (Real.rpow_pos_of_pos hb α)
      rw [hmap_char ((a ^ α + b ^ α) ^ (1 / α)) (by positivity) u,
        multivariateStableExponent_smul_spectral]
      have hrpow : (((a ^ α + b ^ α) ^ (1 / α)) ^ α) = a ^ α + b ^ α := by
        rw [← Real.rpow_mul hs_pos.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
      rw [hrpow]
      rw [show ((a ^ α + b ^ α : ℝ) : ℂ) = ((c₁ + c₂ : ℝ≥0) : ℂ) by
        rw [NNReal.coe_add, Complex.ofReal_add, Complex.ofReal_add]; rfl]

end StrictStability

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma pareto_ray_tail_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) {n : ℕ} {x : ℝ} (h1 : 1 ≤ (n : ℝ) * x)
    {B : Set E} (hBm : MeasurableSet B) :
    ((paretoMeasure 1 1).map (fun r : ℝ ↦ r • u)).real
        {y : E | (n : ℝ) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} =
      @ite ℝ (u ∈ B) (Classical.propDecidable _) ((n : ℝ) * x)⁻¹ 0 := by
  classical
  let ν₁ := paretoMeasure 1 1
  have _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hmS : MeasurableSet {y : E | (n : ℝ) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (hBm.preimage (continuous_norm.measurable.inv.smul measurable_id))
  have hm_map : Measurable (fun r : ℝ ↦ r • u) :=
    (continuous_id.smul continuous_const).measurable
  rw [measureReal_def, Measure.map_apply hm_map hmS]
  have hpre : ((fun r : ℝ ↦ r • u) ⁻¹' {y : E | (n : ℝ) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B}) =ᵐ[ν₁]
      (if u ∈ B then Set.Ioi ((n : ℝ) * x) else ∅ : Set ℝ) := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hnorm : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one]
    have hdir : r⁻¹ • (r • u) = u := by rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnorm, hdir]
    by_cases huB : u ∈ B <;> simp [huB]
  rw [measure_congr hpre]
  by_cases huB : u ∈ B
  · simp only [huB, ↓reduceIte]
    rw [← measureReal_def]
    have hcompl : (Set.Ioi ((n : ℝ) * x) : Set ℝ) = (Set.Iic ((n : ℝ) * x))ᶜ := by
      ext r; simp
    have huniv : ν₁.real Set.univ = 1 := by simp [measureReal_def]
    rw [hcompl, measureReal_compl measurableSet_Iic, huniv,
      ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one,
      ite_eq_right_iff.mpr (fun h ↦ (h.not_ge h1).elim), Real.rpow_one, one_div]
    ring
  · simp only [huB, ↓reduceIte, measure_empty, ENNReal.toReal_zero]

private def twoDimDiscreteMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
  (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, (paretoMeasure 1 1).map (fun r : ℝ ↦ r • v i)

private instance instIsProbabilityMeasureTwoDimDiscrete :
    IsProbabilityMeasure twoDimDiscreteMeasure := by
  refine ⟨?_⟩
  have _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
  have huniv : ∀ i : Fin 4,
      ((paretoMeasure 1 1).map (fun r : ℝ ↦ r • v i)) Set.univ = 1 := fun i ↦
    ((Measure.isProbabilityMeasure_map_iff
      (continuous_id.smul continuous_const).measurable.aemeasurable).mpr
        inferInstance).measure_univ
  rw [show twoDimDiscreteMeasure Set.univ =
      (1 / 4 : ℝ≥0∞) * ∑ i : Fin 4, ((paretoMeasure 1 1).map (fun r : ℝ ↦ r • v i)) Set.univ
    from by simp [twoDimDiscreteMeasure]]
  simp_rw [huniv]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def oneDimRayParetoMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (paretoMeasure 1 1).map
    (fun r : ℝ ↦ r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))

private instance instIsProbabilityMeasureOneDimRayPareto :
    IsProbabilityMeasure oneDimRayParetoMeasure := by
  have _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_id.smul continuous_const).measurable.aemeasurable).mpr inferInstance

/-- **2D discrete symmetric stable attraction witness**: the 4-axis radial Pareto distribution
`μ = (1 / 4) • ∑ i, (paretoMeasure 1 1).map (· • v i)` on `EuclideanSpace ℝ (Fin 2)` satisfies
`HasMultivariateStableTail μ 1 Γ` for the symmetric spectral measure
`Γ = (π / 8) • ∑ i, dirac (v i)`, its uncentered `n⁻¹ • ∑ j, ω j` sums converge in distribution
to `multivariateStableMeasure 1 Γ`, and `multivariateStableMeasure 1 Γ` has a smooth density
(`≪ volume`). -/
theorem exists_twoDim_discrete_multivariateStable_attraction :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
    let c₀ : ℝ≥0 := ⟨Real.pi / 8, by positivity⟩
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure μ)
      (Γ : Measure (EuclideanSpace ℝ (Fin 2))),
      μ = (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, (paretoMeasure 1 1).map (fun r : ℝ ↦ r • v i) ∧
      Γ = (c₀ : ℝ≥0∞) • ∑ i : Fin 4, Measure.dirac (v i) ∧
      IsSymmetricAmbientSpectralMeasure Γ ∧ μ.map Neg.neg = μ ∧
      HasMultivariateStableTail μ 1 Γ ∧
      (multivariateStableMeasure 1 Γ ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 2)) ↦
          (n : ℝ) ^ (-(1 : ℝ)) • ∑ j : Fin n, ω j)
        atTop id (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ)) (multivariateStableMeasure 1 Γ) := by
  classical
  intro e₀ e₁ v c₀
  let μ := twoDimDiscreteMeasure
  let Γ : Measure (EuclideanSpace ℝ (Fin 2)) := (c₀ : ℝ≥0∞) • ∑ i : Fin 4, Measure.dirac (v i)
  let ν₁ := paretoMeasure 1 1
  have _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have hv_norm : ∀ i : Fin 4, ‖v i‖ = 1 := fun i ↦ by
    fin_cases i
    · exact he₀_norm
    · simpa [v, norm_neg] using he₀_norm
    · exact he₁_norm
    · simpa [v, norm_neg] using he₁_norm
  have hΓ_eq : Γ = (c₀ : ℝ≥0∞) •
      ((Measure.dirac e₀ + Measure.dirac (-e₀)) + (Measure.dirac e₁ + Measure.dirac (-e₁))) := by
    simp only [Γ, Fin.sum_univ_four, v, add_assoc]; rfl
  have hΓ_symm : IsSymmetricAmbientSpectralMeasure Γ := by
    rw [hΓ_eq]
    exact ((isSymmetricAmbientSpectralMeasure_dirac_add_neg he₀_norm).add
      (isSymmetricAmbientSpectralMeasure_dirac_add_neg he₁_norm)).smul c₀
  have hμ_symm : μ.map Neg.neg = μ := by
    have hneg_map : ∀ i : Fin 4,
        (ν₁.map (fun r : ℝ ↦ r • v i)).map Neg.neg = ν₁.map (fun r : ℝ ↦ r • (-v i)) := fun i ↦ by
      have hm : Measurable (fun r : ℝ ↦ r • v i) :=
        (continuous_id.smul continuous_const).measurable
      rw [Measure.map_map measurable_neg hm]
      congr 1; ext r; simp [smul_neg]
    have hsum : (∑ i : Fin 4, (ν₁.map (fun r : ℝ ↦ r • v i)).map Neg.neg) =
        ∑ i : Fin 4, ν₁.map (fun r : ℝ ↦ r • v i) := by
      simp_rw [hneg_map]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp [v]
      abel
    have hmap_sum : (∑ i : Fin 4, ν₁.map (fun r : ℝ ↦ r • v i)).map Neg.neg =
        ∑ i : Fin 4, (ν₁.map (fun r : ℝ ↦ r • v i)).map Neg.neg :=
      Measure.map_finset_sum' measurable_neg.aemeasurable
    have hsum_eq : (∑ i : Fin 4, ν₁.map (fun r : ℝ ↦ r • v i)).map Neg.neg =
        ∑ i : Fin 4, ν₁.map (fun r : ℝ ↦ r • v i) := hmap_sum.trans hsum
    change ((1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, ν₁.map (fun r : ℝ ↦ r • v i)).map Neg.neg =
      (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, ν₁.map (fun r : ℝ ↦ r • v i)
    rw [Measure.map_smul]
    · rw [hsum_eq]
    · exact measurable_neg.aemeasurable
  have htail : HasMultivariateStableTail μ 1 Γ := by
    rw [hasMultivariateStableTail_iff]
    intro x hx B hBm _
    have hlim : (fun n : ℕ ↦ (n : ℝ) * μ.real {y | (n : ℝ) ^ (1 / (1 : ℝ)) * x < ‖y‖ ∧
          (‖y‖⁻¹ • y) ∈ B}) =ᶠ[atTop]
        fun _ ↦ twoSidedStableTailConst 1 * x ^ (-(1 : ℝ)) * Γ.real B := by
      have hntop : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * x :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hx).eventually_ge_atTop 1
      filter_upwards [eventually_ge_atTop 1, hntop] with n hn hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let S : Set (Euc 2) := {y | (n : ℝ) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B}
      have hμ_eval : μ.real S = (1 / 4 : ℝ) * ∑ i : Fin 4,
          (ν₁.map (fun r : ℝ ↦ r • v i)).real S := by
        have h_i_fin : ∀ i : Fin 4, IsFiniteMeasure (ν₁.map (fun r : ℝ ↦ r • v i)) := fun i ↦
          Measure.isFiniteMeasure_map ν₁ _
        rw [measureReal_def, show μ = (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, ν₁.map (fun r : ℝ ↦ r • v i)
          from rfl, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
          Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [add_apply, measureReal_def]
        repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      have hΓ_eval : Γ.real B = (Real.pi / 8) * ∑ i : Fin 4, (if v i ∈ B then (1 : ℝ) else 0) := by
        rw [measureReal_def, show Γ = (c₀ : ℝ≥0∞) • ∑ i : Fin 4, Measure.dirac (v i) from rfl,
          smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
          Fin.sum_univ_four, Fin.sum_univ_four]
        rw [show (c₀ : ℝ) = Real.pi / 8 from rfl]
        simp only [add_apply, Measure.dirac_apply' _ hBm]
        have hne : ∀ i : Fin 4, B.indicator (1 : Euc 2 → ℝ≥0∞) (v i) ≠ ⊤ := fun i ↦ by
          by_cases h : v i ∈ B <;> simp [h]
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne 0, hne 1⟩,
              hne 2⟩) (hne 3),
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne 0, hne 1⟩) (hne 2),
          ENNReal.toReal_add (hne 0) (hne 1)]
        have hdir : ∀ i : Fin 4, (B.indicator (1 : Euc 2 → ℝ≥0∞) (v i)).toReal =
            if v i ∈ B then (1 : ℝ) else 0 := fun i ↦ by
          simp only [Set.indicator_apply, Pi.one_apply]
          split_ifs <;> simp
        simp_rw [hdir]
      have hS_i : ∀ i : Fin 4, (ν₁.map (fun r : ℝ ↦ r • v i)).real S =
          if v i ∈ B then ((n : ℝ) * x)⁻¹ else 0 := fun i ↦
        pareto_ray_tail_real (hv_norm i) hn1 hBm
      simp only [div_one, Real.rpow_one, Real.rpow_neg_one]
      rw [hμ_eval, hΓ_eval, twoSidedStableTailConst_one]
      simp_rw [hS_i]
      have hsum_eq : (∑ i : Fin 4, if v i ∈ B then ((n : ℝ) * x)⁻¹ else 0) =
          ((n : ℝ) * x)⁻¹ * ∑ i : Fin 4, (if v i ∈ B then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hsum_eq]
      field_simp [hn_pos.ne', hx.ne', Real.pi_pos.ne']
      ring
    exact tendsto_const_nhds.congr' hlim.symm
  have hac : multivariateStableMeasure 1 Γ ≪ (volume : Measure (Euc 2)) := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hb0 : b 0 = e₀ := by simp [b, EuclideanSpace.basisFun_apply, e₀]
    have hb1 : b 1 = e₁ := by simp [b, EuclideanSpace.basisFun_apply, e₁]
    have hb : ∀ j : Fin 2, b j = if j = 0 then e₀ else e₁ := fun j ↦ by
      fin_cases j <;> simp [hb0, hb1]
    have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
      simpa [hb0, hb1] using b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
    have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
    have hmat : spectralGramMatrix b (fun _ : Fin 4 ↦ (c₀ : ℝ)) v =
        Matrix.diagonal (fun _ : Fin 2 ↦ 2 * (c₀ : ℝ)) := by
      ext j k
      rw [spectralGramMatrix_apply, Fin.sum_univ_four, hb j, hb k]
      fin_cases j <;> fin_cases k
      · simp [v, inner_neg_right, he₀_norm, h01]; ring
      · simp [v, inner_neg_right, h01, h10]
      · simp [v, inner_neg_right, h01, h10]
      · simp [v, inner_neg_right, he₁_norm, h10]; ring
    have hc0_pos : (0 : ℝ) < c₀ := by change 0 < Real.pi / 8; positivity
    have hdet : (spectralGramMatrix b (fun _ : Fin 4 ↦ (c₀ : ℝ)) v).det ≠ 0 := by
      rw [hmat, Matrix.det_diagonal]
      simp [hc0_pos.ne']
    rw [show Γ = ∑ i : Fin 4, (c₀ : ℝ≥0∞) • Measure.dirac (v i) by simp [Γ, Finset.smul_sum]]
    exact multivariateStableMeasure_absolutelyContinuous_of_gramDet b (α := 1) (by norm_num)
      (fun _ ↦ c₀) v hv_norm hdet volume
  have htend : TendstoInDistribution
      (fun (n : ℕ) (ω : Fin n → Euc 2) ↦ (n : ℝ) ^ (-(1 : ℝ)) • ∑ j : Fin n, ω j)
      atTop id (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ)) (multivariateStableMeasure 1 Γ) := by
    have hξ_indep : ∀ n : ℕ, iIndepFun (fun j (ω : Fin n → Euc 2) ↦ ω j)
        (Measure.pi fun _ : Fin n ↦ μ) := fun n ↦ iIndepFun_pi (fun _ ↦ aemeasurable_id)
    have hξ_law : ∀ (n : ℕ) (j : Fin n),
        HasLaw (fun ω : Fin n → Euc 2 ↦ ω j) μ (Measure.pi fun _ : Fin n ↦ μ) := fun n j ↦
      ⟨(measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq⟩
    have hZ : HasLaw (id : Euc 2 → Euc 2) (multivariateStableMeasure 1 Γ)
        (multivariateStableMeasure 1 Γ) := ⟨aemeasurable_id, Measure.map_id⟩
    simpa only [div_one] using tendstoInDistribution_sum_inv_rpow_multivariateStable_of_symmetric
      (α := 1) hξ_indep hμ_symm hξ_law (by norm_num : (1 : ℝ) ∈ Set.Ioo 0 2)
      hΓ_symm.isAmbientSpectralMeasure htail hZ
  exact ⟨μ, inferInstance, Γ, rfl, rfl, hΓ_symm, hμ_symm, htail, hac, htend⟩

/-- **Sharpness witness (uncentered Cauchy failure when `α = 1`, `∫ s dΓ ≠ 0`)**:
the one-sided ray Pareto measure `μ = (paretoMeasure 1 1).map (· • e₀)` on
`EuclideanSpace ℝ (Fin 1)` satisfies `HasMultivariateStableTail μ 1 Γ` for
`Γ = (π / 2) • dirac e₀` (which has `∫ s dΓ ≠ 0`), and the uncentered `n⁻¹ • ∑ j, ω j`
sums fail to converge in distribution to any probability measure `ν`. -/
theorem not_tendstoInDistribution_uncentered_cauchy_dirac :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let c₀ : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ)
      (Γ : Measure (EuclideanSpace ℝ (Fin 1))),
      μ = (paretoMeasure 1 1).map (fun r : ℝ ↦ r • e₀) ∧
      Γ = (c₀ : ℝ≥0∞) • Measure.dirac e₀ ∧
      IsAmbientSpectralMeasure Γ ∧ ∫ s, s ∂Γ ≠ 0 ∧
      HasMultivariateStableTail μ 1 Γ ∧
      ∀ (ν : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure ν],
        ¬ TendstoInDistribution (fun (n : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 1)) ↦
            (n : ℝ) ^ (-(1 : ℝ)) • ∑ j : Fin n, ω j)
          atTop id (fun n ↦ Measure.pi (fun _ : Fin n ↦ μ)) ν := by
  classical
  intro e₀ c₀
  let μ := oneDimRayParetoMeasure
  let Γ : Measure (EuclideanSpace ℝ (Fin 1)) := (c₀ : ℝ≥0∞) • Measure.dirac e₀
  let ν₁ := paretoMeasure 1 1
  have _ : IsProbabilityMeasure ν₁ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  have hΓ : IsAmbientSpectralMeasure Γ := (isAmbientSpectralMeasure_dirac he₀_norm).smul c₀
  have hΓ_val : ∫ s : Euc 1, s ∂Γ = (c₀ : ℝ) • e₀ := by
    rw [show Γ = (c₀ : ℝ≥0∞) • Measure.dirac e₀ from rfl, integral_smul_measure,
      integral_dirac, ENNReal.coe_toReal]
  have hΓ_mean : ∫ s : Euc 1, s ∂Γ ≠ 0 := by
    rw [hΓ_val]
    intro hzero
    have h0 : ‖(c₀ : ℝ) • e₀‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c₀.coe_nonneg, he₀_norm, mul_one] at h0
    have hpos : (0 : ℝ) < c₀ := by change 0 < Real.pi / 2; positivity
    exact hpos.ne' h0
  have htail : HasMultivariateStableTail μ 1 Γ := by
    rw [hasMultivariateStableTail_iff]
    intro x hx B hBm _
    have hntop : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * x :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hx).eventually_ge_atTop 1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hntop] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpre : μ.real {y : Euc 1 | (n : ℝ) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} =
        if e₀ ∈ B then ((n : ℝ) * x)⁻¹ else 0 :=
      pareto_ray_tail_real (u := e₀) he₀_norm hn1 hBm
    have hΓ_eval : Γ.real B = (Real.pi / 2) * (if e₀ ∈ B then (1 : ℝ) else 0) := by
      rw [measureReal_def, show Γ = (c₀ : ℝ≥0∞) • Measure.dirac e₀ from rfl, smul_apply,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Measure.dirac_apply' _ hBm]
      rw [show (c₀ : ℝ) = Real.pi / 2 from rfl]
      simp only [Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp
    simp only [div_one, Real.rpow_one, Real.rpow_neg_one]
    rw [hpre, hΓ_eval, twoSidedStableTailConst_one]
    by_cases he : e₀ ∈ B
    · simp only [he, ↓reduceIte]
      field_simp [hn_pos.ne', hx.ne', Real.pi_pos.ne']
    · simp only [he, ↓reduceIte]; ring
  refine ⟨μ, inferInstance, Γ, rfl, rfl, hΓ, hΓ_mean, htail, fun ν _ htend ↦ ?_⟩
  let P : ∀ n, Measure (Fin n → Euc 1) := fun n ↦ Measure.pi fun _ : Fin n ↦ μ
  have hξ_indep : ∀ n : ℕ, iIndepFun (fun j (ω : Fin n → Euc 1) ↦ ω j) (P n) :=
    fun n ↦ iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hξ_law : ∀ (n : ℕ) (j : Fin n), HasLaw (fun ω : Fin n → Euc 1 ↦ ω j) μ (P n) :=
    fun n j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq⟩
  have hZ : HasLaw (id : Euc 1 → Euc 1) (multivariateStableMeasure 1 Γ)
      (multivariateStableMeasure 1 Γ) := ⟨aemeasurable_id, Measure.map_id⟩
  have hY_tend := tendstoInDistribution_sum_inv_rpow_sub_shift_multivariateStable
    hξ_indep hξ_law (by norm_num : (1 : ℝ) ∈ Set.Ioo 0 2) hΓ htail hZ
  obtain ⟨R₁, hR₁⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto
    htend.tendsto (0 : Euc 1) (show (0 : ℝ≥0∞) < 1 / 4 by norm_num)
  obtain ⟨R₂, hR₂⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto
    hY_tend.tendsto (0 : Euc 1) (show (0 : ℝ≥0∞) < 1 / 4 by norm_num)
  let κ₁ : ℝ := ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r)
    ∂(TauCeti.Probability.stableLevyMeasure 1 1)
  have hlog_ev : ∀ᶠ n : ℕ in atTop, (R₁ : ℝ) + (R₂ : ℝ) < Real.log n - κ₁ * (Real.pi / 2) := by
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      ((R₁ : ℝ) + (R₂ : ℝ) + κ₁ * (Real.pi / 2))] with n hn
    dsimp only [Function.comp_apply] at hn
    linarith
  have hΓ_inner : ⟪∫ s : Euc 1, s ∂Γ, e₀⟫_ℝ = Real.pi / 2 := by
    rw [hΓ_val, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
    rfl
  have hcenter : ∀ n : ℕ, 2 ≤ n →
      ⟪stableAttractionCentering μ 1 Γ n, e₀⟫_ℝ = Real.log n - κ₁ * (Real.pi / 2) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    simp only [stableAttractionCentering_def, ↓reduceIte, zero_add, div_one,
      Real.rpow_one, Real.rpow_neg_one]
    rw [inner_sub_left]
    have h2 : ⟪(∫ r : ℝ, (if |r| ≤ 1 then r else 0) - Real.sin r
          ∂(TauCeti.Probability.stableLevyMeasure 1 1)) • ∫ s : Euc 1, s ∂Γ, e₀⟫_ℝ =
        κ₁ * (Real.pi / 2) := by
      rw [real_inner_smul_left]
      exact congrArg (κ₁ * ·) hΓ_inner
    rw [h2]
    congr 1
    have hmB : MeasurableSet {y : Euc 1 | ‖y‖ < (n : ℝ)} :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have hintB : IntegrableOn (fun y : Euc 1 ↦ y) {y : Euc 1 | ‖y‖ < (n : ℝ)} μ :=
      (integrableOn_const (C := (n : ℝ))).mono' aestronglyMeasurable_id
        ((ae_restrict_mem hmB).mono fun y hy ↦ (Set.mem_ofPred_eq.mp hy).le)
    rw [integral_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    have hinner : ⟪∫ y in {y : Euc 1 | ‖y‖ < (n : ℝ)}, y ∂μ, e₀⟫_ℝ =
        ∫ y in {y : Euc 1 | ‖y‖ < (n : ℝ)}, ⟪y, e₀⟫_ℝ ∂μ := by
      rw [real_inner_comm]
      have h1 := ((innerSL ℝ (E := Euc 1) e₀).integral_comp_comm hintB).symm
      simp only [innerSL_apply_apply] at h1
      rw [h1]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (real_inner_comm e₀ y).symm)
    rw [hinner, ← integral_indicator hmB]
    have hm_map : Measurable (fun r : ℝ ↦ r • e₀) :=
      (continuous_id.smul continuous_const).measurable
    have hpre_int : Integrable (fun y : Euc 1 ↦ {y : Euc 1 | ‖y‖ < (n : ℝ)}.indicator
        (fun z ↦ ⟪z, e₀⟫_ℝ) y) μ := by
      rw [integrable_indicator_iff hmB]
      change Integrable (fun z : Euc 1 ↦ ⟪z, e₀⟫_ℝ) (μ.restrict {y : Euc 1 | ‖y‖ < (n : ℝ)})
      simpa [innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ (E := Euc 1) e₀).integrable_comp hintB
    change ∫ x : Euc 1, {y : Euc 1 | ‖y‖ < (n : ℝ)}.indicator (fun z ↦ ⟪z, e₀⟫_ℝ) x
        ∂((paretoMeasure 1 1).map (fun r : ℝ ↦ r • e₀)) = Real.log n
    rw [integral_map hm_map.aemeasurable hpre_int.aestronglyMeasurable]
    have hpre_eq : (fun r : ℝ ↦ {y : Euc 1 | ‖y‖ < (n : ℝ)}.indicator
        (fun z ↦ ⟪z, e₀⟫_ℝ) (r • e₀)) =ᵐ[ν₁]
        (Set.Ico (1 : ℝ) n).indicator (fun r : ℝ ↦ r) := by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1] with r hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hnorm : ‖r • e₀‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
      have hdot : ⟪r • e₀, e₀⟫_ℝ = r := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]; ring
      by_cases hrn : r < n
      · have hm1 : r • e₀ ∈ {y : Euc 1 | ‖y‖ < (n : ℝ)} := by
          change ‖r • e₀‖ < n; rwa [hnorm]
        have hm2 : r ∈ Set.Ico (1 : ℝ) n := ⟨hr, hrn⟩
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hdot]
      · have hm1 : r • e₀ ∉ {y : Euc 1 | ‖y‖ < (n : ℝ)} := by
          change ¬ ‖r • e₀‖ < n; rwa [hnorm]
        have hm2 : r ∉ Set.Ico (1 : ℝ) n := fun h ↦ hrn h.2
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [integral_congr_ae hpre_eq, integral_indicator measurableSet_Ico]
    dsimp only [ν₁]
    have hnn : (fun x : ℝ ↦ ENNReal.ofReal (paretoPDFReal 1 1 x)) =
        fun x : ℝ ↦ ((paretoPDFReal 1 1 x).toNNReal : ℝ≥0∞) :=
      funext fun _ ↦ rfl
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal, hnn,
      setIntegral_withDensity_eq_setIntegral_smul₀
        (f := fun x : ℝ ↦ (paretoPDFReal 1 1 x).toNNReal)
        (continuous_real_toNNReal.measurable.comp
          (measurable_paretoPDFReal 1 1)).aemeasurable
        _ measurableSet_Ico]
    have hcongr : Set.EqOn (fun r : ℝ ↦ (paretoPDFReal 1 1 r).toNNReal • r) (fun r : ℝ ↦ r⁻¹)
        (Set.Ioc 1 n) := fun r hr ↦ by
      have hr1 : 1 ≤ r := hr.1.le
      have hr_pos : 0 < r := zero_lt_one.trans hr.1
      have hpdf_eq : paretoPDFReal 1 1 r = r ^ (-(2 : ℝ)) := by
        rw [paretoPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hr1 h]
        norm_num
      dsimp only
      rw [NNReal.smul_def, smul_eq_mul, hpdf_eq,
        Real.coe_toNNReal _ (Real.rpow_nonneg hr_pos.le _)]
      calc r ^ (-(2 : ℝ)) * r
            = r ^ (-(2 : ℝ)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (-2 + 1 : ℝ) := (Real.rpow_add hr_pos _ _).symm
        _ = r⁻¹ := by norm_num; exact Real.rpow_neg_one r
    rw [integral_Ico_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hn1, integral_inv_of_pos zero_lt_one hn_pos, div_one]
  obtain ⟨n, hn2, hn1, hn2', hn_log⟩ :=
    ((eventually_ge_atTop 2).and (hR₁.and (hR₂.and hlog_ev))).exists
  let S_n : (Fin n → Euc 1) → Euc 1 := fun ω ↦ (n : ℝ) ^ (-(1 : ℝ)) • ∑ j : Fin n, ω j
  let Y_n : (Fin n → Euc 1) → Euc 1 := fun ω ↦ S_n ω - stableAttractionCentering μ 1 Γ n
  have hS_bd : P n {ω : Fin n → Euc 1 | (R₁ : ℝ≥0) ≤ nnDist 0 (S_n ω)} ≤ 1 / 4 := by
    have hm : ((P n).map S_n) {y : Euc 1 | R₁ ≤ nnDist (0 : Euc 1) y} =
        P n (S_n ⁻¹' {y : Euc 1 | R₁ ≤ nnDist (0 : Euc 1) y}) :=
      Measure.map_apply (by fun_prop : Measurable S_n)
        (isClosed_le (continuous_const : Continuous fun _ : Euc 1 ↦ R₁)
          ((continuous_const : Continuous fun _ : Euc 1 ↦ (0 : Euc 1)).nnDist
            continuous_id)).measurableSet
    change (P n).map S_n {y | R₁ ≤ nnDist 0 y} ≤ 1 / 4 at hn1
    exact hm ▸ hn1
  have hY_bd : P n {ω : Fin n → Euc 1 | (R₂ : ℝ≥0) ≤ nnDist 0 (Y_n ω)} ≤ 1 / 4 := by
    have hm : ((P n).map Y_n) {y : Euc 1 | R₂ ≤ nnDist (0 : Euc 1) y} =
        P n (Y_n ⁻¹' {y : Euc 1 | R₂ ≤ nnDist (0 : Euc 1) y}) :=
      Measure.map_apply (by fun_prop : Measurable Y_n)
        (isClosed_le (continuous_const : Continuous fun _ : Euc 1 ↦ R₂)
          ((continuous_const : Continuous fun _ : Euc 1 ↦ (0 : Euc 1)).nnDist
            continuous_id)).measurableSet
    simp only [div_one] at hn2'
    change (P n).map Y_n {y | R₂ ≤ nnDist 0 y} ≤ 1 / 4 at hn2'
    exact hm ▸ hn2'
  have hunion_lt :
      P n ({ω | (R₁ : ℝ≥0) ≤ nnDist 0 (S_n ω)} ∪ {ω | (R₂ : ℝ≥0) ≤ nnDist 0 (Y_n ω)}) < 1 := by
    have hadd :
        P n ({ω | (R₁ : ℝ≥0) ≤ nnDist 0 (S_n ω)} ∪ {ω | (R₂ : ℝ≥0) ≤ nnDist 0 (Y_n ω)}) ≤
          (1 / 4 : ℝ≥0∞) + 1 / 4 :=
      (measure_union_le _ _).trans (add_le_add hS_bd hY_bd)
    refine hadd.trans_lt ?_
    rw [← ENNReal.toReal_lt_toReal (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    norm_num
  have hcompl_ne : ({ω : Fin n → Euc 1 | (R₁ : ℝ≥0) ≤ nnDist 0 (S_n ω)} ∪
      {ω | (R₂ : ℝ≥0) ≤ nnDist 0 (Y_n ω)})ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, measure_univ] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨ω, hω⟩ := hcompl_ne
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω
  have hS_norm : ‖S_n ω‖ < (R₁ : ℝ) := by
    simpa [nnDist_zero_right, ← NNReal.coe_lt_coe] using hω.1
  have hY_norm : ‖Y_n ω‖ < (R₂ : ℝ) := by
    simpa [nnDist_zero_right, ← NNReal.coe_lt_coe] using hω.2
  have hc_lt : Real.log n - κ₁ * (Real.pi / 2) < (R₁ : ℝ) + (R₂ : ℝ) := by
    calc Real.log n - κ₁ * (Real.pi / 2)
        = ⟪stableAttractionCentering μ 1 Γ n, e₀⟫_ℝ := (hcenter n hn2).symm
      _ ≤ |⟪stableAttractionCentering μ 1 Γ n, e₀⟫_ℝ| := le_abs_self _
      _ ≤ ‖stableAttractionCentering μ 1 Γ n‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = ‖S_n ω - Y_n ω‖ := by simp [Y_n, he₀_norm]
      _ ≤ ‖S_n ω‖ + ‖Y_n ω‖ := norm_sub_le _ _
      _ < (R₁ : ℝ) + (R₂ : ℝ) := add_lt_add hS_norm hY_norm
  linarith

end Witnesses

end ProbabilityTheory

end
