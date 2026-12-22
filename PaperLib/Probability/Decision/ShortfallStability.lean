module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Range Preservation, Kolmogorov–Smirnov Stability, and Parametric Regularity of Expected Shortfall

This module develops range preservation, cumulative-distribution tail integration,
Kolmogorov–Smirnov uniform stability, and parametric convexity and Lipschitz continuity for
Expected Shortfall (`ProbabilityTheory.expectedShortfall` and
`ProbabilityTheory.rvExpectedShortfall`) across confidence levels $\beta \in [0, 1)$.

## Main declarations

* `ProbabilityTheory.expectedShortfall_mem_Icc_of_ae_mem_Icc`,
  `ProbabilityTheory.rvExpectedShortfall_mem_Icc_of_ae_mem_Icc`,
  `ProbabilityTheory.abs_expectedShortfall_le_of_ae_abs_le`,
  `ProbabilityTheory.abs_rvExpectedShortfall_le_of_ae_abs_le`: bounded-support range preservation
  and $L^\infty$ norm bounds on $[0, 1)$.
* `ProbabilityTheory.integral_max_sub_eq_integral_Ioc_one_sub_cdf`: tail-CDF representation of the
  stop-loss excess integral on bounded support.
* `ProbabilityTheory.abs_expectedShortfall_sub_le_kolmogorovSmirnovDist`,
  `ProbabilityTheory.abs_expectedShortfall_sub_le_of_Icc_zero`,
  `ProbabilityTheory.abs_expectedShortfall_sub_le_of_abs_le`: Kolmogorov–Smirnov stability of
  Expected Shortfall on $[a, b]$, $[0, U]$, and $[-U, U]$.
* `ProbabilityTheory.expectedShortfall_dirac`,
  `ProbabilityTheory.abs_expectedShortfall_dirac_neg_sub_dirac`: exact Dirac evaluation and
  sharpness benchmark at $\pm U$.
* `ProbabilityTheory.convexOn_rvExpectedShortfall_of_convexOn`,
  `ProbabilityTheory.lipschitzOnWith_rvExpectedShortfall_of_lipschitzOnWith`,
  `ProbabilityTheory.lipschitzWith_rvExpectedShortfall_of_lipschitzWith`,
  `ProbabilityTheory.abs_rvExpectedShortfall_sub_le_of_ae_abs_sub_le`: parametric convexity,
  Lipschitz continuity, and $L^\infty$ perturbation stability on $[0, 1)$.

## References

* Siyi Wang, Zifan Wang, Karl Henrik Johansson, Sandra Hirche, *Risk-averse learning with
  delayed feedback*, arXiv:2409.16866 (2024) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Bounded-Support Range Preservation for Expected Shortfall -/

section BoundedSupportRange

private lemma integrable_id_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) : Integrable id μ := by
  have hnonneg : 0 ≤ |a| + (b - a) := add_nonneg (abs_nonneg a) (sub_nonneg.mpr hab)
  refine (integrable_const (|a| + (b - a))).mono' aestronglyMeasurable_id ?_
  filter_upwards [hsupp] with x hx
  rw [Real.norm_eq_abs, ← sub_add_cancel x a]
  exact (abs_add_le (x - a) a).trans (by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), add_comm]
    exact add_le_add_right (sub_le_sub_right hx.2 a) _)

/-- If a Borel probability measure `μ` on `ℝ` is supported `μ`-almost everywhere in `Set.Icc a b`
(`a ≤ b`), then `expectedShortfall μ β ∈ Set.Icc a b` for every `β ∈ Set.Ico 0 1`. -/
theorem expectedShortfall_mem_Icc_of_ae_mem_Icc
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    expectedShortfall μ β ∈ Set.Icc a b := by
  have hμ_int : Integrable id μ := integrable_id_of_ae_mem_Icc hab hsupp
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [expectedShortfall_zero]
    refine ⟨?_, ?_⟩
    · calc
        a = ∫ _ : ℝ, a ∂μ := by simp
        _ ≤ ∫ x, x ∂μ := integral_mono_ae (integrable_const a) hμ_int
          (hsupp.mono fun _ hx ↦ hx.1)
    · calc
        ∫ x, x ∂μ ≤ ∫ _ : ℝ, b ∂μ := integral_mono_ae hμ_int (integrable_const b)
          (hsupp.mono fun _ hx ↦ hx.2)
        _ = b := by simp
  · have hβ_oo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ.2⟩
    have hid_eq : expectedShortfall μ β = rvExpectedShortfall μ β id := by
      rw [rvExpectedShortfall_apply, Measure.map_id]
    rw [hid_eq]
    refine ⟨?_, ?_⟩
    · rw [← rvExpectedShortfall_const (P := μ) hβ_oo a]
      exact rvExpectedShortfall_mono_ae hβ_oo (integrable_const a) hμ_int
        (hsupp.mono fun _ hx ↦ hx.1)
    · rw [← rvExpectedShortfall_const (P := μ) hβ_oo b]
      exact rvExpectedShortfall_mono_ae hβ_oo hμ_int (integrable_const b)
        (hsupp.mono fun _ hx ↦ hx.2)

/-- If an a.e.-measurable real random variable `X` on a probability space `(Ω, P)` satisfies
`X ω ∈ Set.Icc a b` almost surely (`a ≤ b`), then `rvExpectedShortfall P β X ∈ Set.Icc a b` for
every `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_mem_Icc_of_ae_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    rvExpectedShortfall P β X ∈ Set.Icc a b := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr ‹_›
  have hsupp : ∀ᵐ x ∂(P.map X), x ∈ Set.Icc a b :=
    (ae_map_iff hX_meas measurableSet_Icc).mpr hX
  rw [rvExpectedShortfall_apply]
  exact expectedShortfall_mem_Icc_of_ae_mem_Icc hab hsupp hβ

/-- If `|x| ≤ U` (`0 ≤ U`) holds `μ`-almost surely for a Borel probability measure `μ` on `ℝ`, then
`|expectedShortfall μ β| ≤ U` for every `β ∈ Set.Ico 0 1`. -/
theorem abs_expectedShortfall_le_of_ae_abs_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : ℝ} (hU : 0 ≤ U)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ U) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    |expectedShortfall μ β| ≤ U :=
  abs_le.mpr (expectedShortfall_mem_Icc_of_ae_mem_Icc (neg_le_self hU)
    (hsupp.mono fun _ hx ↦ abs_le.mp hx) hβ)

/-- If `X` is a.e.-measurable and `|X ω| ≤ U` (`0 ≤ U`) holds `P`-almost surely on a probability
space `(Ω, P)`, then `|rvExpectedShortfall P β X| ≤ U` for every `β ∈ Set.Ico 0 1`. -/
theorem abs_rvExpectedShortfall_le_of_ae_abs_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℝ} (hU : 0 ≤ U) {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, |X ω| ≤ U) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    |rvExpectedShortfall P β X| ≤ U :=
  abs_le.mpr (rvExpectedShortfall_mem_Icc_of_ae_mem_Icc (neg_le_self hU) hX_meas
    (hX.mono fun _ hx ↦ abs_le.mp hx) hβ)

end BoundedSupportRange

/-! ### Tail-CDF Identity and Kolmogorov–Smirnov Stability of Expected Shortfall -/

section KolmogorovSmirnovStability

private lemma max_sub_eq_setIntegral_Ioc_indicator {t b x : ℝ} (hxb : x ≤ b) :
    max (x - t) 0 = ∫ z in Set.Ioc t b, (Set.Ioi z).indicator (1 : ℝ → ℝ) x := by
  rcases le_or_gt x t with hxt | htx
  · rw [max_eq_right (sub_nonpos.mpr hxt)]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    simp [not_lt.mpr (hxt.trans hz.1.le)]
  · rw [max_eq_left (sub_pos.mpr htx).le]
    have hind_eq : Set.EqOn (fun z ↦ (Set.Ioi z).indicator (1 : ℝ → ℝ) x)
        ((Set.Ioo t x).indicator (1 : ℝ → ℝ)) (Set.Ioc t b) := by
      intro z hz
      simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioo, Pi.one_apply]
      by_cases hzx : z < x
      · simp [hzx, hz.1]
      · simp [hzx]
    rw [setIntegral_congr_fun measurableSet_Ioc hind_eq,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hxb))]
    simp only [Pi.one_apply]
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr htx).le, smul_eq_mul, mul_one]

/-- **Tail-CDF representation of the excess-loss integral**: if a Borel probability measure `μ` on
`ℝ` is supported `μ`-almost surely in `Set.Icc a b` and `t ∈ Set.Icc a b`, then
`∫ x, max (x - t) 0 ∂μ = ∫ z in Set.Ioc t b, (1 - cdf μ z)`. -/
theorem integral_max_sub_eq_integral_Ioc_one_sub_cdf
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    ∫ x, max (x - t) 0 ∂μ = ∫ z in Set.Ioc t b, (1 - cdf μ z) := by
  have hab : a ≤ b := hat.trans htb
  let ν : Measure ℝ := volume.restrict (Set.Ioc t b)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Real.volume_Ioc]
  let f : ℝ → ℝ → ℝ := fun x z ↦ (Set.Ioi z).indicator (1 : ℝ → ℝ) x
  have huncurry : Function.uncurry f = {p : ℝ × ℝ | p.2 < p.1}.indicator (1 : ℝ × ℝ → ℝ) := by
    ext ⟨x, z⟩
    simp [f, Set.indicator_apply]
  have hf_int : Integrable (Function.uncurry f) (μ.prod ν) := by
    rw [huncurry]
    exact (integrable_const (1 : ℝ)).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hcongr : (fun x ↦ max (x - t) 0) =ᵐ[μ] fun x ↦ ∫ z, f x z ∂ν :=
    hsupp.mono fun x hx ↦ max_sub_eq_setIntegral_Ioc_indicator hx.2
  rw [integral_congr_ae hcongr, integral_integral_swap hf_int]
  refine integral_congr_ae (ae_of_all ν fun z ↦ ?_)
  simp only [f, integral_indicator_one measurableSet_Ioi, μ.measureReal_Ioi_eq_one_sub_cdf z]

private noncomputable def clampIcc (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    clampIcc a b t ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_excess_le {a b x t β : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (hβ : β ∈ Set.Ioo 0 1) :
    clampIcc a b t + (1 - β)⁻¹ * max (x - clampIcc a b t) 0 ≤ t + (1 - β)⁻¹ * max (x - t) 0 := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  have hw : 1 ≤ (1 - β)⁻¹ := (one_le_inv₀ h1β_pos).mpr (by linarith [hβ.1])
  rcases lt_or_ge t a with hta | hat
  · have hc : clampIcc a b t = a := by
      simp only [clampIcc, min_eq_right (hta.le.trans hab), max_eq_left hta.le]
    rw [hc, max_eq_left (sub_nonneg.mpr hx.1), max_eq_left (sub_nonneg.mpr (hta.le.trans hx.1))]
    nlinarith
  · rcases le_or_gt t b with htb | hbt
    · have hc : clampIcc a b t = t := by
        simp only [clampIcc, min_eq_right htb, max_eq_right hat]
      rw [hc]
    · have hc : clampIcc a b t = b := by
        simp only [clampIcc, min_eq_left hbt.le, max_eq_right hab]
      rw [hc, max_eq_right (sub_nonpos.mpr hx.2),
        max_eq_right (sub_nonpos.mpr (hx.2.trans hbt.le))]
      linarith

private lemma integral_const_add_mul_max_sub {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (c t : ℝ) :
    ∫ x, (t + c * max (x - t) 0) ∂ν = t + c * ∫ x, max (x - t) 0 ∂ν := by
  have hcall : Integrable (fun x ↦ max (x - t) 0) ν := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hν t
  rw [integral_add (integrable_const t) (hcall.const_mul c), integral_const,
    probReal_univ, one_smul, integral_const_mul]

private lemma expectedShortfall_eq_rockafellarUryasevObj_clamp
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ} (hab : a ≤ b)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc a b) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    expectedShortfall ν β =
      rockafellarUryasevObj ν β (clampIcc a b (valueAtRisk ν β)) := by
  have hν_int : Integrable id ν := integrable_id_of_ae_mem_Icc hab hν
  set t := valueAtRisk ν β
  set t' := clampIcc a b t
  have hcall_t' : Integrable (fun x ↦ max (x - t') 0) ν := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hν_int t'
  have hcall_t : Integrable (fun x ↦ max (x - t) 0) ν := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hν_int t
  have hint_le : ∫ x, (t' + (1 - β)⁻¹ * max (x - t') 0) ∂ν ≤
      ∫ x, (t + (1 - β)⁻¹ * max (x - t) 0) ∂ν :=
    integral_mono_ae ((integrable_const t').add (hcall_t'.const_mul _))
      ((integrable_const t).add (hcall_t.const_mul _))
      (hν.mono fun _ hx ↦ clampIcc_excess_le hab hx hβ)
  have hru_le : rockafellarUryasevObj ν β t' ≤ rockafellarUryasevObj ν β t := by
    rw [rockafellarUryasevObj_apply, rockafellarUryasevObj_apply,
      ← integral_const_add_mul_max_sub hν_int, ← integral_const_add_mul_max_sub hν_int]
    exact hint_le
  exact le_antisymm (expectedShortfall_le_rockafellarUryasevObj hν_int hβ t')
    (hru_le.trans_eq (rockafellarUryasevObj_valueAtRisk hν_int hβ))

private instance instIsFiniteMeasureVolumeIoc (s b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc s b)) :=
  ⟨by simp [Real.volume_Ioc]⟩

private lemma integrableOn_one_sub_cdf_Ioc (μ : Measure ℝ) (s b : ℝ) :
    IntegrableOn (fun z ↦ 1 - cdf μ z) (Set.Ioc s b) volume := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_const.sub (cdf μ).mono.measurable).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μ z))]
  linarith [cdf_nonneg μ z]

private lemma abs_integral_max_sub_le_kolmogorovSmirnovDist
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc a b) :
    |(∫ x, max (x - s) 0 ∂μ) - (∫ x, max (x - s) 0 ∂ν)| ≤
      (b - a) * kolmogorovSmirnovDist μ ν := by
  rw [integral_max_sub_eq_integral_Ioc_one_sub_cdf has hsb hμ,
    integral_max_sub_eq_integral_Ioc_one_sub_cdf has hsb hν]
  have hint1 := integrableOn_one_sub_cdf_Ioc μ s b
  have hint2 := integrableOn_one_sub_cdf_Ioc ν s b
  have hsub_eq : (fun z ↦ (1 - cdf μ z) - (1 - cdf ν z)) = fun z ↦ cdf ν z - cdf μ z := by
    ext z; ring
  have hint_diff : IntegrableOn (fun z ↦ cdf ν z - cdf μ z) (Set.Ioc s b) volume :=
    (hint1.sub hint2).congr_fun (fun z _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
  rw [← integral_sub hint1 hint2, hsub_eq]
  calc
    |∫ z in Set.Ioc s b, (cdf ν z - cdf μ z)|
      ≤ ∫ z in Set.Ioc s b, |cdf ν z - cdf μ z| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Ioc s b, kolmogorovSmirnovDist μ ν := by
        refine setIntegral_mono_on hint_diff.abs (integrableOn_const (by simp))
          measurableSet_Ioc fun z _ ↦ ?_
        rw [kolmogorovSmirnovDist_comm]
        exact abs_cdf_sub_le_kolmogorovSmirnovDist ν μ z
    _ = (b - s) * kolmogorovSmirnovDist μ ν := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hsb), smul_eq_mul]
    _ ≤ (b - a) * kolmogorovSmirnovDist μ ν :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left has b) (kolmogorovSmirnovDist_nonneg μ ν)

private lemma integral_id_eq_add_integral_max_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    ∫ x, x ∂μ = a + ∫ x, max (x - a) 0 ∂μ := by
  have ha : (fun x : ℝ ↦ x) =ᵐ[μ] fun x ↦ a + 1 * max (x - a) 0 :=
    hμ.mono fun x hx ↦ by dsimp only; rw [max_eq_left (sub_nonneg.mpr hx.1)]; ring
  rw [integral_congr_ae ha, integral_const_add_mul_max_sub (integrable_id_of_ae_mem_Icc hab hμ),
    one_mul]

private lemma expectedShortfall_sub_le_kolmogorovSmirnovDist
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc a b)
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    expectedShortfall μ β - expectedShortfall ν β ≤
      ((b - a) / (1 - β)) * kolmogorovSmirnovDist μ ν := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [expectedShortfall_zero, expectedShortfall_zero,
      integral_id_eq_add_integral_max_sub hab hμ, integral_id_eq_add_integral_max_sub hab hν,
      sub_zero, div_one, add_sub_add_left_eq_sub]
    exact (le_abs_self _).trans
      (abs_integral_max_sub_le_kolmogorovSmirnovDist le_rfl hab hμ hν)
  · have hβ_oo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ.2⟩
    set t' := clampIcc a b (valueAtRisk ν β)
    have ht'_mem : t' ∈ Set.Icc a b := clampIcc_mem_Icc hab _
    have hle1 : expectedShortfall μ β ≤ rockafellarUryasevObj μ β t' :=
      expectedShortfall_le_rockafellarUryasevObj (integrable_id_of_ae_mem_Icc hab hμ) hβ_oo t'
    have heq2 : expectedShortfall ν β = rockafellarUryasevObj ν β t' :=
      expectedShortfall_eq_rockafellarUryasevObj_clamp hab hν hβ_oo
    have hmax_le : (∫ x, max (x - t') 0 ∂μ) - (∫ x, max (x - t') 0 ∂ν) ≤
        (b - a) * kolmogorovSmirnovDist μ ν :=
      (le_abs_self _).trans
        (abs_integral_max_sub_le_kolmogorovSmirnovDist ht'_mem.1 ht'_mem.2 hμ hν)
    calc
      expectedShortfall μ β - expectedShortfall ν β
        ≤ rockafellarUryasevObj μ β t' - rockafellarUryasevObj ν β t' := by linarith
      _ = (1 - β)⁻¹ * ((∫ x, max (x - t') 0 ∂μ) - (∫ x, max (x - t') 0 ∂ν)) := by
          simp only [rockafellarUryasevObj_apply]; ring
      _ ≤ (1 - β)⁻¹ * ((b - a) * kolmogorovSmirnovDist μ ν) :=
          mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr h1β_pos.le)
      _ = ((b - a) / (1 - β)) * kolmogorovSmirnovDist μ ν := by ring

/-- **Kolmogorov–Smirnov stability of Expected Shortfall on bounded support**: if Borel
probability measures `μ, ν` on `ℝ` are supported almost surely in `Set.Icc a b` (`a ≤ b`), then
`|expectedShortfall μ β - expectedShortfall ν β| ≤ ((b - a) / (1 - β)) * kolmogorovSmirnovDist μ ν`
for every `β ∈ Set.Ico 0 1`. -/
theorem abs_expectedShortfall_sub_le_kolmogorovSmirnovDist
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc a b)
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    |expectedShortfall μ β - expectedShortfall ν β| ≤
      ((b - a) / (1 - β)) * kolmogorovSmirnovDist μ ν := by
  refine abs_sub_le_iff.mpr ⟨expectedShortfall_sub_le_kolmogorovSmirnovDist hab hμ hν hβ, ?_⟩
  rw [kolmogorovSmirnovDist_comm]
  exact expectedShortfall_sub_le_kolmogorovSmirnovDist hab hν hμ hβ

/-- **Kolmogorov–Smirnov stability of Expected Shortfall on `[0, U]`**: for Borel probability
measures `μ, ν` supported almost surely in `Set.Icc 0 U` (`0 ≤ U`) and `β ∈ Set.Ico 0 1`,
`|expectedShortfall μ β - expectedShortfall ν β| ≤ (U / (1 - β)) * kolmogorovSmirnovDist μ ν`. -/
theorem abs_expectedShortfall_sub_le_of_Icc_zero
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : ℝ} (hU : 0 ≤ U) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 U) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 U)
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    |expectedShortfall μ β - expectedShortfall ν β| ≤
      (U / (1 - β)) * kolmogorovSmirnovDist μ ν := by
  simpa only [sub_zero] using abs_expectedShortfall_sub_le_kolmogorovSmirnovDist hU hμ hν hβ

/-- **Kolmogorov–Smirnov stability of Expected Shortfall under `|x| ≤ U`**: for Borel probability
measures `μ, ν` satisfying `|x| ≤ U` (`0 ≤ U`) almost surely and `β ∈ Set.Ico 0 1`,
`|expectedShortfall μ β - expectedShortfall ν β| ≤
(2 * U / (1 - β)) * kolmogorovSmirnovDist μ ν`. -/
theorem abs_expectedShortfall_sub_le_of_abs_le
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : ℝ} (hU : 0 ≤ U) (hμ : ∀ᵐ x ∂μ, |x| ≤ U) (hν : ∀ᵐ x ∂ν, |x| ≤ U)
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    |expectedShortfall μ β - expectedShortfall ν β| ≤
      (2 * U / (1 - β)) * kolmogorovSmirnovDist μ ν := by
  have h := abs_expectedShortfall_sub_le_kolmogorovSmirnovDist (neg_le_self hU)
    (hμ.mono fun _ hx ↦ abs_le.mp hx) (hν.mono fun _ hx ↦ abs_le.mp hx) hβ
  rwa [sub_neg_eq_add, ← two_mul] at h

/-- Expected Shortfall of a point mass `Measure.dirac c` equals `c` for every `β ∈ Set.Ico 0 1`. -/
theorem expectedShortfall_dirac (c : ℝ) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    expectedShortfall (Measure.dirac c) β = c := by
  have hmem := expectedShortfall_mem_Icc_of_ae_mem_Icc (le_refl c)
    ((ae_dirac_iff measurableSet_Icc).mpr ⟨le_rfl, le_rfl⟩) hβ
  exact le_antisymm hmem.2 hmem.1

/-- **Sharpness benchmark at `±U`**: for `0 < U` and `β ∈ Set.Ico 0 1`, the Dirac measures at
`-U` and `U` satisfy
`|expectedShortfall (Measure.dirac (-U)) β - expectedShortfall (Measure.dirac U) β| = 2 * U` and
`kolmogorovSmirnovDist (Measure.dirac (-U)) (Measure.dirac U) = 1`. -/
theorem abs_expectedShortfall_dirac_neg_sub_dirac {U : ℝ} (hU : 0 < U)
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    |expectedShortfall (Measure.dirac (-U)) β - expectedShortfall (Measure.dirac U) β| =
      2 * U ∧
    kolmogorovSmirnovDist (Measure.dirac (-U)) (Measure.dirac U) = 1 := by
  refine ⟨?_, ?_⟩
  · have hval : -U - U = -(2 * U) := by ring
    rw [expectedShortfall_dirac (-U) hβ, expectedShortfall_dirac U hβ, hval, abs_neg,
      abs_of_pos (by linarith)]
  · refine le_antisymm (kolmogorovSmirnovDist_le_one _ _) ?_
    have hneg : cdf (Measure.dirac (-U)) (-U) = 1 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp
    have hpos : cdf (Measure.dirac U) (-U) = 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp [not_le.mpr (by linarith : -U < U)]
    have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
      (Measure.dirac (-U)) (Measure.dirac U) (-U)
    rwa [hneg, hpos, sub_zero, abs_one] at hle

end KolmogorovSmirnovStability

/-! ### Parametric Convexity and Lipschitz Continuity of Random-Variable Expected Shortfall -/

section ParametricRegularity

private lemma rvExpectedShortfall_zero_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    rvExpectedShortfall P 0 X = ∫ ω, X ω ∂P := by
  rw [rvExpectedShortfall_apply, expectedShortfall_zero]
  exact integral_map hX.aemeasurable aestronglyMeasurable_id

private lemma rvExpectedShortfall_le_add_const_of_ae_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {c : ℝ} (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω + c) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    rvExpectedShortfall P β X ≤ rvExpectedShortfall P β Y + c := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [rvExpectedShortfall_zero_eq_integral hX, rvExpectedShortfall_zero_eq_integral hY]
    calc
      ∫ ω, X ω ∂P ≤ ∫ ω, (Y ω + c) ∂P :=
        integral_mono_ae hX (hY.add (integrable_const c)) hXY
      _ = (∫ ω, Y ω ∂P) + c := by
        rw [integral_add hY (integrable_const c), integral_const, probReal_univ, one_smul]
  · have hβ_oo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ.2⟩
    calc
      rvExpectedShortfall P β X
        ≤ rvExpectedShortfall P β (fun ω ↦ Y ω + c) :=
          rvExpectedShortfall_mono_ae hβ_oo hX (hY.add (integrable_const c)) hXY
      _ = rvExpectedShortfall P β Y + c := rvExpectedShortfall_add_const hβ_oo hY c

/-- **Parametric convexity of Expected Shortfall**: if `S` is convex and `x ↦ J x ω` is convex on
`S` for `P`-almost every `ω` with `J x ∈ L¹(P)` for all `x ∈ S`, then
`x ↦ rvExpectedShortfall P β (J x)` is convex on `S` for every `β ∈ Set.Ico 0 1`. -/
theorem convexOn_rvExpectedShortfall_of_convexOn
    {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set E} (hS : Convex ℝ S)
    {J : E → Ω → ℝ} (hJ_int : ∀ x ∈ S, Integrable (J x) P)
    (hJ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ S (fun x ↦ J x ω))
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    ConvexOn ℝ S (fun x ↦ rvExpectedShortfall P β (J x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb_mem : a • x + b • y ∈ S := hS hx hy ha hb hab
  have hcomb_int : Integrable (J (a • x + b • y)) P := hJ_int _ hcomb_mem
  have hlin_int : Integrable (a • J x + b • J y) P :=
    ((hJ_int x hx).smul a).add ((hJ_int y hy).smul b)
  have hae : J (a • x + b • y) ≤ᵐ[P] a • J x + b • J y :=
    hJ_conv.mono fun ω hω ↦ hω.2 hx hy ha hb hab
  dsimp only
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [rvExpectedShortfall_zero_eq_integral hcomb_int,
      rvExpectedShortfall_zero_eq_integral (hJ_int x hx),
      rvExpectedShortfall_zero_eq_integral (hJ_int y hy)]
    calc
      ∫ ω, J (a • x + b • y) ω ∂P
        ≤ ∫ ω, (a • J x + b • J y) ω ∂P := integral_mono_ae hcomb_int hlin_int hae
      _ = a * ∫ ω, J x ω ∂P + b * ∫ ω, J y ω ∂P := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [integral_add ((hJ_int x hx).const_mul a) ((hJ_int y hy).const_mul b),
          integral_const_mul, integral_const_mul]
  · have hβ_oo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ.2⟩
    calc
      rvExpectedShortfall P β (J (a • x + b • y))
        ≤ rvExpectedShortfall P β (a • J x + b • J y) :=
          rvExpectedShortfall_mono_ae hβ_oo hcomb_int hlin_int hae
      _ ≤ rvExpectedShortfall P β (a • J x) + rvExpectedShortfall P β (b • J y) :=
          rvExpectedShortfall_add_le hβ_oo ((hJ_int x hx).smul a) ((hJ_int y hy).smul b)
      _ = a * rvExpectedShortfall P β (J x) + b * rvExpectedShortfall P β (J y) := by
          rw [rvExpectedShortfall_const_smul_of_nonneg hβ_oo (hJ_int x hx) ha,
            rvExpectedShortfall_const_smul_of_nonneg hβ_oo (hJ_int y hy) hb]

/-- **Parametric Lipschitz continuity of Expected Shortfall on `S`**: if `x ↦ J x ω` is
`L`-Lipschitz on `S` for `P`-almost every `ω` with `J x ∈ L¹(P)` for all `x ∈ S`, then
`x ↦ rvExpectedShortfall P β (J x)` is `L`-Lipschitz on `S` for every `β ∈ Set.Ico 0 1`. -/
theorem lipschitzOnWith_rvExpectedShortfall_of_lipschitzOnWith
    {E Ω : Type*} [PseudoMetricSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Set E} {L : ℝ≥0}
    {J : E → Ω → ℝ} (hJ_int : ∀ x ∈ S, Integrable (J x) P)
    (hJ_lip : ∀ᵐ ω ∂P, LipschitzOnWith L (fun x ↦ J x ω) S)
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    LipschitzOnWith L (fun x ↦ rvExpectedShortfall P β (J x)) S := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  have hxy : ∀ᵐ ω ∂P, J x ω ≤ J y ω + (L : ℝ) * dist x y := by
    filter_upwards [hJ_lip] with ω hω
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hω x hx y hy
    rw [Real.dist_eq] at hdist
    linarith [(abs_le.mp hdist).2]
  have hyx : ∀ᵐ ω ∂P, J y ω ≤ J x ω + (L : ℝ) * dist x y := by
    filter_upwards [hJ_lip] with ω hω
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hω y hy x hx
    rw [Real.dist_eq, dist_comm] at hdist
    linarith [(abs_le.mp hdist).2]
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr
        (rvExpectedShortfall_le_add_const_of_ae_le (hJ_int x hx) (hJ_int y hy) hxy hβ),
      sub_le_iff_le_add'.mpr
        (rvExpectedShortfall_le_add_const_of_ae_le (hJ_int y hy) (hJ_int x hx) hyx hβ)⟩

/-- **Global parametric Lipschitz continuity of Expected Shortfall**: if `x ↦ J x ω` is
`L`-Lipschitz on `E` for `P`-almost every `ω` with `J x ∈ L¹(P)` for all `x : E`, then
`x ↦ rvExpectedShortfall P β (J x)` is `L`-Lipschitz on `E` for every `β ∈ Set.Ico 0 1`. -/
theorem lipschitzWith_rvExpectedShortfall_of_lipschitzWith
    {E Ω : Type*} [PseudoMetricSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ≥0}
    {J : E → Ω → ℝ} (hJ_int : ∀ x, Integrable (J x) P)
    (hJ_lip : ∀ᵐ ω ∂P, LipschitzWith L (fun x ↦ J x ω))
    {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    LipschitzWith L (fun x ↦ rvExpectedShortfall P β (J x)) := by
  rw [← lipschitzOnWith_univ]
  exact lipschitzOnWith_rvExpectedShortfall_of_lipschitzOnWith
    (fun x _ ↦ hJ_int x) (hJ_lip.mono fun _ hω ↦ hω.lipschitzOnWith) hβ

/-- **$L^\infty$ perturbation bound for Expected Shortfall**: if `X, Y` are `P`-integrable on a
probability space `(Ω, P)` and `|X ω - Y ω| ≤ M` holds `P`-almost surely, then
`|rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤ M` for every `β ∈ Set.Ico 0 1`. -/
theorem abs_rvExpectedShortfall_sub_le_of_ae_abs_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {M : ℝ} (hXY : ∀ᵐ ω ∂P, |X ω - Y ω| ≤ M) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    |rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤ M := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact sub_le_iff_le_add'.mpr (rvExpectedShortfall_le_add_const_of_ae_le hX hY
      (hXY.mono fun _ hω ↦ by linarith [(abs_le.mp hω).2]) hβ)
  · exact sub_le_iff_le_add'.mpr (rvExpectedShortfall_le_add_const_of_ae_le hY hX
      (hXY.mono fun _ hω ↦ by linarith [(abs_le.mp hω).1]) hβ)

end ParametricRegularity

end ProbabilityTheory
