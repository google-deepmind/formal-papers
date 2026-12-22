module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Multivariate Regular Variation on Finite-Dimensional Sup-Norm Spaces

Canonical theory of multivariate regular variation for random vectors `R : Ω → ι → ℝ` on
finite-dimensional sup-norm space `ι → ℝ` (`[Fintype ι] [Nonempty ι]`), where Mathlib's norm
is `‖x‖ = max_{i ∈ ι} |x i|`.

## Main declarations

- `ProbabilityTheory.unitSphereProj`, `ProbabilityTheory.unitSphereProj_def`,
  `ProbabilityTheory.unitSphereProj_of_ne_zero`, `ProbabilityTheory.unitSphereProj_zero`,
  `ProbabilityTheory.norm_unitSphereProj`, `ProbabilityTheory.unitSphereProj_smul_of_pos`,
  `ProbabilityTheory.norm_smul_unitSphereProj`, `ProbabilityTheory.measurable_unitSphereProj`,
  `ProbabilityTheory.continuousOn_unitSphereProj`: measurable radial projection onto the unit
  sup-norm sphere `Metric.sphere (0 : ι → ℝ) 1`.
- `ProbabilityTheory.IsPiMultivariateRegularlyVarying`,
  `ProbabilityTheory.IsPiMultivariateRegularlyVarying.congr_ae`,
  `ProbabilityTheory.IsPiMultivariateRegularlyVarying.isRegularlyVarying_norm`,
  `ProbabilityTheory.tailSphereFiniteMeasure`,
  `ProbabilityTheory.isPiMultivariateRegularlyVarying_iff_tendsto_finiteMeasure`: multivariate
  regular variation with spectral probability measure `Θ`, regular variation of `‖R‖`, and
  equivalence with weak `FiniteMeasure` convergence on the compact unit sphere.
- `ProbabilityTheory.IsPiMultivariateRegularlyVarying.tendsto_prob_homog_gt_div_norm`:
  continuous-tent sandwich limit for arbitrary continuous positively 1-homogeneous functionals `g`
  without requiring Portmanteau continuity-set assumptions on `Θ`.
- `ProbabilityTheory.IsPiMultivariateRegularlyVarying.tendsto_prob_coord_gt_div_norm`,
  `ProbabilityTheory.IsPiMultivariateRegularlyVarying.tendsto_prob_finset_max_mul_gt_div_norm`,
  `ProbabilityTheory.IsPiMultivariateRegularlyVarying.tendsto_mul_prob_finset_max_mul_gt`:
  marginal exceedance and weighted finite-maximum tail ratio limits.

## Source correspondence

- S. I. Resnick, *Extreme Values, Regular Variation and Point Processes*, Springer, 1987, Ch. 5.
- P. Embrechts, C. Klüppelberg, T. Mikosch, *Modelling Extremal Events*, Springer, 1997,
  Appendix A3.3.

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Unit Sphere Projection and Multivariate Regular Variation -/

section UnitSphereProj

/-- Radial projection of `x : ι → ℝ` onto the sup-norm unit sphere `Metric.sphere 0 1`, mapping
`0` to the constant-one vector `fun _ ↦ 1`. -/
def unitSphereProj (ι : Type*) [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    Metric.sphere (0 : ι → ℝ) 1 :=
  ⟨if x ≠ 0 then ‖x‖⁻¹ • x else fun _ ↦ 1, by
    rw [mem_sphere_zero_iff_norm]; split_ifs with hx
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · simp⟩

/-- Definitional coordinate formula for `unitSphereProj`. -/
lemma unitSphereProj_def (ι : Type*) [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    (unitSphereProj ι x).val = if x ≠ 0 then ‖x‖⁻¹ • x else fun _ ↦ 1 := rfl

@[simp, grind =]
lemma unitSphereProj_of_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : x ≠ 0) :
    (unitSphereProj ι x).val = ‖x‖⁻¹ • x := by simp [unitSphereProj_def, hx]

@[simp, grind =]
lemma unitSphereProj_zero (ι : Type*) [Fintype ι] [Nonempty ι] :
    (unitSphereProj ι (0 : ι → ℝ)).val = fun _ ↦ 1 := by simp [unitSphereProj_def]

lemma norm_unitSphereProj {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ‖(unitSphereProj ι x).val‖ = 1 := mem_sphere_zero_iff_norm.mp (unitSphereProj ι x).property

/-- Scaling a vector by a positive scalar leaves its unit-sphere projection unchanged. -/
@[simp]
lemma unitSphereProj_smul_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c)
    (x : ι → ℝ) : unitSphereProj ι (c • x) = unitSphereProj ι x := by
  ext i; by_cases hx : x = 0
  · subst hx; simp
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    simp only [unitSphereProj_of_ne_zero hcx, unitSphereProj_of_ne_zero hx,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv, mul_comm c⁻¹ ‖x‖⁻¹, mul_assoc, ← mul_assoc c⁻¹ c,
      inv_mul_cancel₀ hc.ne', one_mul]

/-- Polar decomposition identity `‖x‖ • (unitSphereProj ι x).1 = x`. -/
@[simp]
theorem norm_smul_unitSphereProj {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ‖x‖ • (unitSphereProj ι x).val = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [unitSphereProj_of_ne_zero hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
      one_smul]

/-- Borel measurability of `unitSphereProj ι`. -/
@[fun_prop]
theorem measurable_unitSphereProj (ι : Type*) [Fintype ι] [Nonempty ι] :
    Measurable (unitSphereProj ι) :=
  Measurable.subtype_mk <| Measurable.ite (measurableSet_singleton 0).compl
    (continuous_norm.measurable.inv.smul measurable_id) measurable_const

/-- Continuity of `unitSphereProj ι` away from `0`. -/
theorem continuousOn_unitSphereProj (ι : Type*) [Fintype ι] [Nonempty ι] :
    ContinuousOn (unitSphereProj ι) ({0}ᶜ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hfun : (fun x : ({0}ᶜ : Set (ι → ℝ)) ↦
      if x.val ≠ 0 then ‖x.val‖⁻¹ • x.val else fun _ ↦ 1) = fun x ↦ ‖x.val‖⁻¹ • x.val := by
    ext x i; rw [ite_eq_left (Set.mem_compl_singleton_iff.mp x.property)]
  change Continuous (fun x : ({0}ᶜ : Set (ι → ℝ)) ↦ (unitSphereProj ι x.val).val)
  simp_rw [unitSphereProj_def, hfun]
  exact Continuous.smul
    ((continuous_norm.comp continuous_subtypeVal).inv₀
      fun x ↦ norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp x.property))
    continuous_subtypeVal

end UnitSphereProj

section MultivariateRVDef

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]

/-- Multivariate regular variation of index `α > 0` with spectral probability measure `Θ` on the
sup-norm unit sphere `Metric.sphere (0 : ι → ℝ) 1`. -/
def IsPiMultivariateRegularlyVarying (P : Measure Ω) (R : Ω → ι → ℝ) (α : ℝ)
    (Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)) : Prop :=
  0 < α ∧ AEMeasurable R P ∧ IsProbabilityMeasure Θ ∧
    (∀ᶠ t : ℝ in atTop, 0 < P.real {ω | t < ‖R ω‖}) ∧
    ∀ x > 0, ∀ f : C(Metric.sphere (0 : ι → ℝ) 1, ℝ),
      Tendsto (fun t : ℝ ↦
        (∫ ω in {ω | x * t < ‖R ω‖}, f (unitSphereProj ι (R ω)) ∂P) /
          P.real {ω | t < ‖R ω‖})
        atTop (𝓝 (x ^ (-α) * ∫ θ, f θ ∂Θ))

/-- Definitional unfolding of `IsPiMultivariateRegularlyVarying`. -/
lemma isPiMultivariateRegularlyVarying_def (P : Measure Ω) (R : Ω → ι → ℝ) (α : ℝ)
    (Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)) :
    IsPiMultivariateRegularlyVarying P R α Θ =
      (0 < α ∧ AEMeasurable R P ∧ IsProbabilityMeasure Θ ∧
        (∀ᶠ t : ℝ in atTop, 0 < P.real {ω | t < ‖R ω‖}) ∧
        ∀ x > 0, ∀ f : C(Metric.sphere (0 : ι → ℝ) 1, ℝ),
          Tendsto (fun t : ℝ ↦
            (∫ ω in {ω | x * t < ‖R ω‖}, f (unitSphereProj ι (R ω)) ∂P) /
              P.real {ω | t < ‖R ω‖})
            atTop (𝓝 (x ^ (-α) * ∫ θ, f θ ∂Θ))) := rfl

/-- Characterization of `IsPiMultivariateRegularlyVarying`. -/
@[simp, grind =]
lemma isPiMultivariateRegularlyVarying_iff {P : Measure Ω} {R : Ω → ι → ℝ} {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)} :
    IsPiMultivariateRegularlyVarying P R α Θ ↔
      0 < α ∧ AEMeasurable R P ∧ IsProbabilityMeasure Θ ∧
        (∀ᶠ t : ℝ in atTop, 0 < P.real {ω | t < ‖R ω‖}) ∧
        ∀ x > 0, ∀ f : C(Metric.sphere (0 : ι → ℝ) 1, ℝ),
          Tendsto (fun t : ℝ ↦
            (∫ ω in {ω | x * t < ‖R ω‖}, f (unitSphereProj ι (R ω)) ∂P) /
              P.real {ω | t < ‖R ω‖})
            atTop (𝓝 (x ^ (-α) * ∫ θ, f θ ∂Θ)) := Iff.rfl

lemma IsPiMultivariateRegularlyVarying.pos {P : Measure Ω} {R : Ω → ι → ℝ} {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) : 0 < α := hR.1

lemma IsPiMultivariateRegularlyVarying.aemeasurable {P : Measure Ω} {R : Ω → ι → ℝ} {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) : AEMeasurable R P := hR.2.1

lemma IsPiMultivariateRegularlyVarying.isProbabilityMeasure {P : Measure Ω} {R : Ω → ι → ℝ}
    {α : ℝ} {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) : IsProbabilityMeasure Θ := hR.2.2.1

lemma IsPiMultivariateRegularlyVarying.eventually_pos_norm {P : Measure Ω} {R : Ω → ι → ℝ}
    {α : ℝ} {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) :
    ∀ᶠ t : ℝ in atTop, 0 < P.real {ω | t < ‖R ω‖} := hR.2.2.2.1

lemma IsPiMultivariateRegularlyVarying.tendsto_integral_div {P : Measure Ω} {R : Ω → ι → ℝ}
    {α : ℝ} {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) {x : ℝ} (hx : 0 < x)
    (f : C(Metric.sphere (0 : ι → ℝ) 1, ℝ)) :
    Tendsto (fun t : ℝ ↦
      (∫ ω in {ω | x * t < ‖R ω‖}, f (unitSphereProj ι (R ω)) ∂P) /
        P.real {ω | t < ‖R ω‖})
      atTop (𝓝 (x ^ (-α) * ∫ θ, f θ ∂Θ)) := hR.2.2.2.2 x hx f

private lemma ae_eq_set_of_ae_eq_fun {P : Measure Ω} {X₁ X₂ : Ω → ℝ} (h_ae : X₁ =ᵐ[P] X₂)
    (s : ℝ) : {ω | s < X₁ ω} =ᵐ[P] {ω | s < X₂ ω} :=
  h_ae.mono fun _ hω ↦ by simp [hω]

/-- Multivariate regular variation is invariant under `P`-almost-everywhere equality. -/
theorem IsPiMultivariateRegularlyVarying.congr_ae {P : Measure Ω} {R₁ R₂ : Ω → ι → ℝ} {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R₁ α Θ) (h_ae : R₁ =ᵐ[P] R₂) :
    IsPiMultivariateRegularlyVarying P R₂ α Θ := by
  have hnorm_ae : (fun ω ↦ ‖R₁ ω‖) =ᵐ[P] (fun ω ↦ ‖R₂ ω‖) :=
    h_ae.mono fun _ hω ↦ by simp [hω]
  have hnorm_eq : ∀ s : ℝ, P.real {ω | s < ‖R₁ ω‖} = P.real {ω | s < ‖R₂ ω‖} :=
    fun s ↦ measureReal_congr (ae_eq_set_of_ae_eq_fun hnorm_ae s)
  refine ⟨hR.pos, hR.aemeasurable.congr h_ae, hR.isProbabilityMeasure,
    hR.eventually_pos_norm.mono fun t ht ↦ hnorm_eq t ▸ ht, fun x hx f ↦ ?_⟩
  refine (hR.tendsto_integral_div hx f).congr fun t ↦ ?_
  have hfun : (fun ω ↦ f (unitSphereProj ι (R₁ ω))) =ᵐ[P]
      (fun ω ↦ f (unitSphereProj ι (R₂ ω))) := h_ae.mono fun ω hω ↦ by simp [hω]
  rw [setIntegral_congr_set (ae_eq_set_of_ae_eq_fun hnorm_ae (x * t)),
    integral_congr_ae (ae_restrict_of_ae hfun), hnorm_eq]

/-- For a multivariate regularly varying vector `R` of index `α`, the norm tail
`t ↦ P.real {ω | t < ‖R ω‖}` is regularly varying of index `-α`. -/
theorem IsPiMultivariateRegularlyVarying.isRegularlyVarying_norm {P : Measure Ω} {R : Ω → ι → ℝ}
    {α : ℝ} {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) :
    Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < ‖R ω‖}) (-α) := by
  refine ⟨hR.eventually_pos_norm, fun c hc ↦ ?_⟩
  have h1 := hR.tendsto_integral_div hc (1 : C(Metric.sphere (0 : ι → ℝ) 1, ℝ))
  let _ := hR.isProbabilityMeasure
  simpa using h1

/-- Scaled angular pushforward finite measure on `Metric.sphere (0 : ι → ℝ) 1` conditioned on
radial exceedance above `x * t`, normalized by `P.real {ω | t < ‖R ω‖}`. -/
def tailSphereFiniteMeasure (P : Measure Ω) [IsFiniteMeasure P] (R : Ω → ι → ℝ)
    (x t : ℝ) : FiniteMeasure (Metric.sphere (0 : ι → ℝ) 1) :=
  ⟨(ENNReal.ofReal (P.real {ω | t < ‖R ω‖})⁻¹) •
    (Measure.map (unitSphereProj ι ∘ R) (P.restrict {ω | x * t < ‖R ω‖})),
    ⟨by
      let _ : IsFiniteMeasure (P.restrict {ω | x * t < ‖R ω‖}) := inferInstance
      let _ : IsFiniteMeasure (Measure.map (unitSphereProj ι ∘ R)
        (P.restrict {ω | x * t < ‖R ω‖})) := Measure.isFiniteMeasure_map _ _
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

/-- Definitional unfolding of `tailSphereFiniteMeasure`. -/
lemma tailSphereFiniteMeasure_def (P : Measure Ω) [IsFiniteMeasure P] (R : Ω → ι → ℝ)
    (x t : ℝ) :
    (tailSphereFiniteMeasure P R x t : Measure (Metric.sphere (0 : ι → ℝ) 1)) =
      (ENNReal.ofReal (P.real {ω | t < ‖R ω‖})⁻¹) •
        (Measure.map (unitSphereProj ι ∘ R) (P.restrict {ω | x * t < ‖R ω‖})) := rfl

@[simp]
lemma integral_tailSphereFiniteMeasure {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω → ι → ℝ} (hR : AEMeasurable R P) (x t : ℝ)
    (f : Metric.sphere (0 : ι → ℝ) 1 →ᵇ ℝ) :
    ∫ θ, f θ ∂(tailSphereFiniteMeasure P R x t : Measure (Metric.sphere (0 : ι → ℝ) 1)) =
      (∫ ω in {ω | x * t < ‖R ω‖}, f (unitSphereProj ι (R ω)) ∂P) /
        P.real {ω | t < ‖R ω‖} := by
  rw [tailSphereFiniteMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul,
    integral_map ((measurable_unitSphereProj ι).comp_aemeasurable hR.restrict)
      f.continuous.measurable.aestronglyMeasurable,
    Function.comp_def, div_eq_inv_mul]

/-- Equivalence of `IsPiMultivariateRegularlyVarying` with weak `FiniteMeasure` convergence on the
compact sup-norm unit sphere. -/
theorem isPiMultivariateRegularlyVarying_iff_tendsto_finiteMeasure (P : Measure Ω)
    [IsFiniteMeasure P] (R : Ω → ι → ℝ) (α : ℝ)
    (Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)) :
    IsPiMultivariateRegularlyVarying P R α Θ ↔
      0 < α ∧ AEMeasurable R P ∧ ∃ hΘ : IsProbabilityMeasure Θ,
        (∀ᶠ t : ℝ in atTop, 0 < P.real {ω | t < ‖R ω‖}) ∧
        ∀ x > 0, Tendsto (fun t : ℝ ↦ tailSphereFiniteMeasure P R x t) atTop
          (𝓝 (⟨(ENNReal.ofReal (x ^ (-α))) • Θ, ⟨by
            have : IsProbabilityMeasure Θ := hΘ
            rw [smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩ :
            FiniteMeasure (Metric.sphere (0 : ι → ℝ) 1))) := by
  let _ : CompactSpace (Metric.sphere (0 : ι → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have h_lim_int : ∀ (hΘ : IsProbabilityMeasure Θ) {x : ℝ} (hx : 0 < x)
      (f : Metric.sphere (0 : ι → ℝ) 1 →ᵇ ℝ),
      ∫ θ, f θ ∂((⟨(ENNReal.ofReal (x ^ (-α))) • Θ, ⟨by
        have : IsProbabilityMeasure Θ := hΘ
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩ :
        FiniteMeasure (Metric.sphere (0 : ι → ℝ) 1)) :
        Measure (Metric.sphere (0 : ι → ℝ) 1)) = x ^ (-α) * ∫ θ, f θ ∂Θ := fun hΘ x hx f ↦ by
    change ∫ θ, f θ ∂((ENNReal.ofReal (x ^ (-α))) • Θ) = x ^ (-α) * ∫ θ, f θ ∂Θ
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _), smul_eq_mul]
  constructor
  · rintro ⟨hα, hR, hΘ, hpos, hlim⟩
    refine ⟨hα, hR, hΘ, hpos, fun x hx ↦ ?_⟩
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
    change Tendsto (fun i ↦ ∫ θ, f θ ∂(tailSphereFiniteMeasure P R x i :
        Measure (Metric.sphere (0 : ι → ℝ) 1))) atTop
        (𝓝 (∫ θ, f θ ∂((⟨(ENNReal.ofReal (x ^ (-α))) • Θ, ⟨by
          have : IsProbabilityMeasure Θ := hΘ
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩ :
          FiniteMeasure (Metric.sphere (0 : ι → ℝ) 1)) :
          Measure (Metric.sphere (0 : ι → ℝ) 1))))
    simp_rw [integral_tailSphereFiniteMeasure hR x _ f]
    rw [h_lim_int hΘ hx f]
    exact hlim x hx f.toContinuousMap
  · rintro ⟨hα, hR, ⟨hΘ, hpos, hlim⟩⟩
    refine ⟨hα, hR, hΘ, hpos, fun x hx f ↦ ?_⟩
    have hfm := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim x hx))
      (ContinuousMap.equivBoundedOfCompact _ _ f)
    change Tendsto (fun i ↦ ∫ θ, (ContinuousMap.equivBoundedOfCompact _ _ f) θ
        ∂(tailSphereFiniteMeasure P R x i : Measure (Metric.sphere (0 : ι → ℝ) 1))) atTop
        (𝓝 (∫ θ, (ContinuousMap.equivBoundedOfCompact _ _ f) θ
          ∂((⟨(ENNReal.ofReal (x ^ (-α))) • Θ, ⟨by
            have : IsProbabilityMeasure Θ := hΘ
            rw [smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩ :
            FiniteMeasure (Metric.sphere (0 : ι → ℝ) 1)) :
            Measure (Metric.sphere (0 : ι → ℝ) 1)))) at hfm
    rw [h_lim_int hΘ hx (ContinuousMap.equivBoundedOfCompact _ _ f)] at hfm
    exact hfm.congr fun t ↦ by
      rw [integral_tailSphereFiniteMeasure hR x t (ContinuousMap.equivBoundedOfCompact _ _ f)]
      rfl

end MultivariateRVDef

/-! ### 2. Homogeneous Functional Tail Limit via Continuous Tent Partition -/

section HomogeneousTail

private def tentFn (δ : ℝ) (j : ℕ) (u : ℝ) : ℝ := max (1 - |u / δ - (j : ℝ)|) 0

private lemma continuous_tentFn (δ : ℝ) (j : ℕ) : Continuous (tentFn δ j) :=
  ((continuous_const.sub ((continuous_id.div_const δ).sub continuous_const).abs)).max
    continuous_const

private lemma tentFn_nonneg (δ : ℝ) (j : ℕ) (u : ℝ) : 0 ≤ tentFn δ j u := le_max_right _ _

private lemma tentFn_le_one (δ : ℝ) (j : ℕ) (u : ℝ) : tentFn δ j u ≤ 1 :=
  max_le (by linarith [abs_nonneg (u / δ - (j : ℝ))]) zero_le_one

private lemma tentFn_eq_zero_of_le {δ u : ℝ} (hδ : 0 < δ) (j : ℕ)
    (hu : u ≤ ((j : ℝ) - 1) * δ) : tentFn δ j u = 0 := by
  have h1 : u / δ ≤ (j : ℝ) - 1 := (div_le_iff₀ hδ).mpr hu
  have h2 : 1 ≤ |u / δ - (j : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
  exact max_eq_right (by linarith)

private lemma tentFn_eq_zero_of_ge {δ u : ℝ} (hδ : 0 < δ) (j : ℕ)
    (hu : ((j : ℝ) + 1) * δ ≤ u) : tentFn δ j u = 0 := by
  have h1 : (j : ℝ) + 1 ≤ u / δ := (le_div_iff₀ hδ).mpr hu
  have h2 : 1 ≤ |u / δ - (j : ℝ)| := by rw [abs_of_nonneg (by linarith)]; linarith
  exact max_eq_right (by linarith)

private lemma tentFn_pos_iff {δ u : ℝ} (hδ : 0 < δ) (j : ℕ) :
    0 < tentFn δ j u ↔ ((j : ℝ) - 1) * δ < u ∧ u < ((j : ℝ) + 1) * δ := by
  rw [tentFn, lt_max_iff]; constructor
  · rintro (h | h)
    · obtain ⟨hl, hr⟩ := abs_lt.mp (by linarith : |u / δ - (j : ℝ)| < 1)
      exact ⟨(lt_div_iff₀ hδ).mp (by linarith), (div_lt_iff₀ hδ).mp (by linarith)⟩
    · exact False.elim (lt_irrefl 0 h)
  · rintro ⟨hl, hr⟩; left
    have hl' : (j : ℝ) - 1 < u / δ := (lt_div_iff₀ hδ).mpr hl
    have hr' : u / δ < (j : ℝ) + 1 := (div_lt_iff₀ hδ).mpr hr
    linarith [(abs_lt (a := u / δ - (j : ℝ)) (b := 1)).mpr ⟨by linarith, by linarith⟩]

private lemma sum_tentFn_eq_one {k : ℕ} {δ u : ℝ} (hδ : 0 < δ)
    (hu0 : 0 ≤ u) (huM : u ≤ (k : ℝ) * δ) :
    ∑ j : Fin (k + 1), tentFn δ j.val u = 1 := by
  rcases eq_or_lt_of_le huM with rfl | hu_lt
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
    · simp [tentFn, hδ.ne']
    · intro j _ hj
      have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hj)
      exact tentFn_eq_zero_of_ge hδ j.val <|
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj_lt) hδ.le
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · let m : ℕ := ⌊u / δ⌋₊
    have hm_nonneg : 0 ≤ u / δ := div_nonneg hu0 hδ.le
    have hm_lt : m < k := (Nat.floor_lt hm_nonneg).mpr ((div_lt_iff₀ hδ).mpr hu_lt)
    have hm_le : (m : ℝ) ≤ u / δ := Nat.floor_le hm_nonneg
    have hm_gt : u / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (u / δ)
    let j₀ : Fin (k + 1) := ⟨m, Nat.lt_succ_of_lt hm_lt⟩
    let j₁ : Fin (k + 1) := ⟨m + 1, Nat.succ_lt_succ hm_lt⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦
      Nat.ne_of_lt (Nat.lt_succ_self m) (congrArg Fin.val h)
    have h_other : ∀ j : Fin (k + 1), j ≠ j₀ → j ≠ j₁ → tentFn δ j.val u = 0 := by
      intro j hj0 hj1
      have hval0 : j.val ≠ m := Fin.val_ne_of_ne hj0
      have hval1 : j.val ≠ m + 1 := Fin.val_ne_of_ne hj1
      rcases Nat.lt_or_gt_of_ne hval0 with hlt | hgt
      · exact tentFn_eq_zero_of_ge hδ j.val <|
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hδ.le).trans
            ((le_div_iff₀ hδ).mp hm_le)
      · have hge2 : m + 2 ≤ j.val := by omega
        exact tentFn_eq_zero_of_le hδ j.val <|
          ((div_lt_iff₀ hδ).mp hm_gt).le.trans
            (mul_le_mul_of_nonneg_right
              (by linarith [show (m : ℝ) + 2 ≤ j.val by exact_mod_cast hge2]) hδ.le)
    rw [Finset.sum_eq_add j₀ j₁ hj_ne
      (fun j _ ⟨h0, h1⟩ ↦ h_other j h0 h1)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    have h_m : tentFn δ m u = 1 - (u / δ - m) := by
      rw [tentFn, abs_of_nonneg (sub_nonneg.mpr hm_le)]; exact max_eq_left (by linarith)
    have h_m1 : tentFn δ (m + 1) u = u / δ - m := by
      rw [tentFn, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith)]
      have heq : 1 - -(u / δ - ((m : ℝ) + 1)) = u / δ - m := by ring
      rw [heq]; exact max_eq_left (sub_nonneg.mpr hm_le)
    change tentFn δ m u + tentFn δ (m + 1) u = 1; rw [h_m, h_m1]; ring

private lemma tendsto_prob_homog_gt_div_norm_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω → ι → ℝ} (hR_meas : Measurable R) {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ)
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_homog : ∀ c ≥ 0, ∀ v, g (c • v) = c * g v) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ P.real {ω | x * t < g (R ω)} / P.real {ω | t < ‖R ω‖}) atTop
      (𝓝 (x ^ (-α) * ∫ θ, (max (g θ.val) 0) ^ α ∂Θ)) := by
  let S := Metric.sphere (0 : ι → ℝ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let _ : IsProbabilityMeasure Θ := hR.isProbabilityMeasure
  let φ : S → ℝ := fun θ ↦ max (g θ.val) 0
  have hφ_cont : Continuous φ := (hg_cont.comp continuous_subtypeVal).max continuous_const
  have hφ_nonneg : ∀ θ : S, 0 ≤ φ θ := fun θ ↦ le_max_right _ _
  obtain ⟨θ_max, _, hθ_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨unitSphereProj ι 0, Set.mem_univ _⟩ hφ_cont.continuousOn
  let M : ℝ := φ θ_max
  have hφ_le_M : ∀ θ : S, φ θ ≤ M := fun θ ↦ hθ_max (Set.mem_univ θ)
  rcases eq_or_lt_of_le (hφ_nonneg θ_max) with hM0 | hM_pos
  · have hg_nonpos : ∀ v : ι → ℝ, g v ≤ 0 := fun v ↦ by
      have hθ : g (unitSphereProj ι v).val ≤ 0 := by
        have hle := hφ_le_M (unitSphereProj ι v); dsimp only [M] at hle; rw [← hM0] at hle
        exact (le_max_left _ _).trans hle
      calc g v = g (‖v‖ • (unitSphereProj ι v).val) := by rw [norm_smul_unitSphereProj]
        _ = ‖v‖ * g (unitSphereProj ι v).val := hg_homog ‖v‖ (norm_nonneg _) _
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hθ
    have h_int0 : ∫ θ : S, (φ θ) ^ α ∂Θ = 0 := by
      have h_eq0 : (fun θ : S ↦ (φ θ) ^ α) = fun _ ↦ 0 := by
        ext θ; rw [le_antisymm (hM0 ▸ hφ_le_M θ) (hφ_nonneg θ), Real.zero_rpow hR.pos.ne']
      rw [h_eq0, integral_zero]
    rw [h_int0, mul_zero]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h_empty : {ω | x * t < g (R ω)} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hg_nonpos (R ω)).trans (mul_pos hx ht).le
    rw [h_empty, measureReal_empty, zero_div]
  · rw [Metric.tendsto_atTop]; intro ε hε
    let cx : ℝ := x ^ (-α); have hcx_pos : 0 < cx := Real.rpow_pos_of_pos hx (-α)
    let ε₁ : ℝ := ε / (2 * cx); have hε₁_pos : 0 < ε₁ := div_pos hε (mul_pos two_pos hcx_pos)
    have h_uc : UniformContinuousOn (fun u : ℝ ↦ u ^ α) (Icc 0 (2 * M)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hR.pos.le)
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp h_uc ε₁ hε₁_pos
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * M / η)
    let k : ℕ := max k₀ 2
    have hk_ge2 : 2 ≤ k := le_max_right _ _
    have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hk_ge2)
    let δ : ℝ := M / k; have hδ_pos : 0 < δ := div_pos hM_pos hk_real_pos
    have h2δ_lt : 2 * δ < η := by
      have hk_gt : 2 * M / η < k := hk₀.trans_le (by exact_mod_cast le_max_left k₀ 2)
      calc 2 * δ = (2 * M) / k := by dsimp [δ]; ring
        _ < ((k : ℝ) * η) / k := div_lt_div_of_pos_right ((div_lt_iff₀ hη_pos).mp hk_gt) hk_real_pos
        _ = η := mul_div_cancel_left₀ η hk_real_pos.ne'
    have h_kδ_le : ((k : ℝ) + 1) * δ ≤ 2 * M := by
      have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
      have h_mul : ((k : ℝ) + 1) * δ = M + M / k := by dsimp [δ]; field_simp [hk_real_pos.ne']
      linarith [div_le_div_of_nonneg_left hM_pos.le two_pos hk2_real]
    let f : Fin (k + 1) → C(S, ℝ) := fun j ↦
      ⟨fun θ ↦ tentFn δ j.val (φ θ), (continuous_tentFn δ j.val).comp hφ_cont⟩
    let b_lo : Fin (k + 1) → ℝ := fun j ↦ if 2 ≤ j.val then (((j.val : ℝ) - 1) * δ) ^ α else 0
    let b_hi : Fin (k + 1) → ℝ := fun j ↦ (((j.val : ℝ) + 1) * δ) ^ α
    have h_sum_f : ∀ θ : S, ∑ j : Fin (k + 1), f j θ = 1 := fun θ ↦
      sum_tentFn_eq_one hδ_pos (hφ_nonneg θ)
        ((hφ_le_M θ).trans_eq (by dsimp [δ]; field_simp [hk_real_pos.ne']))
    have h_ptwise_bounds : ∀ j : Fin (k + 1), ∀ θ : S,
        (b_hi j - (φ θ) ^ α) * f j θ ≤ ε₁ * f j θ ∧
        ((φ θ) ^ α - b_lo j) * f j θ ≤ ε₁ * f j θ := by
      intro j θ; have hf_nn : 0 ≤ f j θ := tentFn_nonneg δ j.val (φ θ)
      rcases eq_or_lt_of_le hf_nn with hf0 | hf_pos
      · simp [← hf0]
      · obtain ⟨h_lo_u, h_hi_u⟩ := (tentFn_pos_iff hδ_pos j.val).mp hf_pos
        have hj_le : (j.val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
        have hu_mem : φ θ ∈ Icc 0 (2 * M) := ⟨hφ_nonneg θ, (hφ_le_M θ).trans (by linarith)⟩
        have h_j1_mem : ((j.val : ℝ) + 1) * δ ∈ Icc 0 (2 * M) :=
          ⟨mul_nonneg (by positivity) hδ_pos.le,
            (mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le).trans h_kδ_le⟩
        have h_hi_dist : dist (((j.val : ℝ) + 1) * δ) (φ θ) < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_hi_u.le)]
          rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
          · rw [hj0, Nat.cast_zero, zero_add, one_mul]; linarith [hφ_nonneg θ]
          · have h1 : (1 : ℝ) ≤ j.val := by exact_mod_cast hj_pos
            linarith
        have h_hi_eps : b_hi j - (φ θ) ^ α ≤ ε₁ := by
          have h_dist := hη _ h_j1_mem _ hu_mem h_hi_dist
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
            (Real.rpow_le_rpow (hφ_nonneg θ) h_hi_u.le hR.pos.le))] at h_dist; exact h_dist.le
        have h_lo_eps : (φ θ) ^ α - b_lo j ≤ ε₁ := by
          dsimp [b_lo]; split_ifs with hj2
          · have hj2_real : (2 : ℝ) ≤ j.val := by exact_mod_cast hj2
            have h_lo_mem : ((j.val : ℝ) - 1) * δ ∈ Icc 0 (2 * M) :=
              ⟨mul_nonneg (by linarith) hδ_pos.le,
                (mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le).trans h_kδ_le⟩
            have h_lo_dist : dist (φ θ) (((j.val : ℝ) - 1) * δ) < η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_lo_u.le)]; linarith
            have h_dist := hη _ hu_mem _ h_lo_mem h_lo_dist
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
              (Real.rpow_le_rpow (mul_nonneg (by linarith) hδ_pos.le)
                h_lo_u.le hR.pos.le))] at h_dist
            exact h_dist.le
          · have hj_le1 : (j.val : ℝ) ≤ 1 := by exact_mod_cast (by omega : j.val ≤ 1)
            have hu_dist : dist (φ θ) 0 < η := by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nonneg θ)]
              have hle2 : ((j.val : ℝ) + 1) * δ ≤ 2 * δ :=
                mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
              linarith
            have h_dist := hη _ hu_mem _ ⟨le_rfl, by linarith⟩ hu_dist
            rw [Real.dist_eq, Real.zero_rpow hR.pos.ne', sub_zero,
              abs_of_nonneg (Real.rpow_nonneg (hφ_nonneg θ) α)] at h_dist
            simpa only [sub_zero] using h_dist.le
        exact ⟨mul_le_mul_of_nonneg_right h_hi_eps hf_nn,
          mul_le_mul_of_nonneg_right h_lo_eps hf_nn⟩
    have h_int_fj : ∀ j : Fin (k + 1), Integrable (fun θ : S ↦ f j θ) Θ := fun j ↦
      (f j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_int_fj_φ : ∀ j : Fin (k + 1), Integrable (fun θ : S ↦ f j θ * (φ θ) ^ α) Θ :=
      fun j ↦ ((f j).continuous.mul
        (hφ_cont.rpow_const fun _ ↦ Or.inr hR.pos.le)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let limU : ℝ := cx * ∑ j : Fin (k + 1), b_hi j * ∫ θ, f j θ ∂Θ
    let limL : ℝ := cx * ∑ j : Fin (k + 1), b_lo j * ∫ θ, f j θ ∂Θ
    let target : ℝ := cx * ∫ θ, (φ θ) ^ α ∂Θ
    have h_target_eq : ∫ θ, (φ θ) ^ α ∂Θ = ∑ j : Fin (k + 1), ∫ θ, f j θ * (φ θ) ^ α ∂Θ := by
      rw [← integral_finsetSum _ fun j _ ↦ h_int_fj_φ j]; congr 1; ext θ
      rw [← Finset.sum_mul, h_sum_f θ, one_mul]
    have h_sum_int_f : ∑ j : Fin (k + 1), ∫ θ, f j θ ∂Θ = 1 := by
      rw [← integral_finsetSum _ fun j _ ↦ h_int_fj j]; simp_rw [h_sum_f]; simp
    have h_cx_eq : cx * ε₁ = ε / 2 := by dsimp [ε₁]; field_simp [hcx_pos.ne']
    have h_limU_bd : limU ≤ target + ε / 2 := by
      have h_diff : (∑ j : Fin (k + 1), b_hi j * ∫ θ, f j θ ∂Θ) - ∫ θ, (φ θ) ^ α ∂Θ ≤ ε₁ := by
        rw [h_target_eq, ← Finset.sum_sub_distrib]
        calc ∑ j : Fin (k + 1), (b_hi j * ∫ θ, f j θ ∂Θ - ∫ θ, f j θ * (φ θ) ^ α ∂Θ)
            = ∑ j : Fin (k + 1), ∫ θ, (b_hi j - (φ θ) ^ α) * f j θ ∂Θ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← integral_const_mul, ← integral_sub ((h_int_fj j).const_mul _) (h_int_fj_φ j)]
              congr 1; ext θ; ring
          _ ≤ ∑ j : Fin (k + 1), ∫ θ, ε₁ * f j θ ∂Θ := Finset.sum_le_sum fun j _ ↦
              integral_mono (((continuous_const.sub (hφ_cont.rpow_const fun _ ↦
                Or.inr hR.pos.le)).mul (f j).continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) ((h_int_fj j).const_mul _)
                fun θ ↦ (h_ptwise_bounds j θ).1
          _ = ε₁ := by simp_rw [integral_const_mul, ← Finset.mul_sum, h_sum_int_f, mul_one]
      have h_mul := mul_le_mul_of_nonneg_left (by linarith :
        ∑ j : Fin (k + 1), b_hi j * ∫ θ, f j θ ∂Θ ≤ ∫ θ, (φ θ) ^ α ∂Θ + ε₁) hcx_pos.le
      linarith
    have h_limL_bd : target - ε / 2 ≤ limL := by
      have h_diff : ∫ θ, (φ θ) ^ α ∂Θ - ∑ j : Fin (k + 1), b_lo j * ∫ θ, f j θ ∂Θ ≤ ε₁ := by
        rw [h_target_eq, ← Finset.sum_sub_distrib]
        calc ∑ j : Fin (k + 1), (∫ θ, f j θ * (φ θ) ^ α ∂Θ - b_lo j * ∫ θ, f j θ ∂Θ)
            = ∑ j : Fin (k + 1), ∫ θ, ((φ θ) ^ α - b_lo j) * f j θ ∂Θ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← integral_const_mul, ← integral_sub (h_int_fj_φ j) ((h_int_fj j).const_mul _)]
              congr 1; ext θ; ring
          _ ≤ ∑ j : Fin (k + 1), ∫ θ, ε₁ * f j θ ∂Θ := Finset.sum_le_sum fun j _ ↦
              integral_mono ((((hφ_cont.rpow_const fun _ ↦
                Or.inr hR.pos.le).sub continuous_const).mul
                (f j).continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) ((h_int_fj j).const_mul _)
                fun θ ↦ (h_ptwise_bounds j θ).2
          _ = ε₁ := by simp_rw [integral_const_mul, ← Finset.mul_sum, h_sum_int_f, mul_one]
      have h_mul := mul_le_mul_of_nonneg_left (by linarith :
        ∫ θ, (φ θ) ^ α ∂Θ - ε₁ ≤ ∑ j : Fin (k + 1), b_lo j * ∫ θ, f j θ ∂Θ) hcx_pos.le
      linarith
    let U_sum : ℝ → ℝ := fun t ↦ ∑ j : Fin (k + 1),
      (∫ ω in {ω | (x / (((j.val : ℝ) + 1) * δ)) * t < ‖R ω‖},
        f j (unitSphereProj ι (R ω)) ∂P) / P.real {ω | t < ‖R ω‖}
    let L_sum : ℝ → ℝ := fun t ↦ ∑ j : Fin (k + 1),
      if 2 ≤ j.val then
        (∫ ω in {ω | (x / (((j.val : ℝ) - 1) * δ)) * t < ‖R ω‖},
          f j (unitSphereProj ι (R ω)) ∂P) / P.real {ω | t < ‖R ω‖}
      else 0
    have hU_lim : Tendsto U_sum atTop (𝓝 limU) := by
      have h_term : ∀ j : Fin (k + 1), Tendsto (fun t ↦
          (∫ ω in {ω | (x / (((j.val : ℝ) + 1) * δ)) * t < ‖R ω‖},
            f j (unitSphereProj ι (R ω)) ∂P) / P.real {ω | t < ‖R ω‖})
          atTop (𝓝 (cx * (b_hi j * ∫ θ, f j θ ∂Θ))) := fun j ↦ by
        have hc_pos : 0 < ((j.val : ℝ) + 1) * δ := mul_pos (by positivity) hδ_pos
        have h_rpow : (x / (((j.val : ℝ) + 1) * δ)) ^ (-α) = cx * b_hi j := by
          dsimp [cx, b_hi]
          rw [Real.div_rpow hx.le hc_pos.le, Real.rpow_neg hc_pos.le, div_inv_eq_mul]
        simpa only [h_rpow, mul_assoc] using hR.tendsto_integral_div (div_pos hx hc_pos) (f j)
      simpa only [U_sum, limU, Finset.mul_sum] using
        tendsto_finsetSum Finset.univ fun j _ ↦ h_term j
    have hL_lim : Tendsto L_sum atTop (𝓝 limL) := by
      have h_term : ∀ j : Fin (k + 1), Tendsto (fun t ↦
          if 2 ≤ j.val then
            (∫ ω in {ω | (x / (((j.val : ℝ) - 1) * δ)) * t < ‖R ω‖},
              f j (unitSphereProj ι (R ω)) ∂P) / P.real {ω | t < ‖R ω‖}
          else 0) atTop (𝓝 (cx * (b_lo j * ∫ θ, f j θ ∂Θ))) := fun j ↦ by
        by_cases hj2 : 2 ≤ j.val
        · have hj2_real : (2 : ℝ) ≤ j.val := by exact_mod_cast hj2
          have hc_pos : 0 < ((j.val : ℝ) - 1) * δ := mul_pos (by linarith) hδ_pos
          have h_rpow : (x / (((j.val : ℝ) - 1) * δ)) ^ (-α) = cx * b_lo j := by
            dsimp [cx, b_lo]; rw [ite_eq_left hj2, Real.div_rpow hx.le hc_pos.le,
              Real.rpow_neg hc_pos.le, div_inv_eq_mul]
          simpa only [ite_eq_left hj2, h_rpow, mul_assoc] using
            hR.tendsto_integral_div (div_pos hx hc_pos) (f j)
        · simp [b_lo, hj2]
      simpa only [L_sum, limL, Finset.mul_sum] using
        tendsto_finsetSum Finset.univ fun j _ ↦ h_term j
    have h_ev : ∀ᶠ t : ℝ in atTop, L_sum t ≤ P.real {ω | x * t < g (R ω)} /
        P.real {ω | t < ‖R ω‖} ∧ P.real {ω | x * t < g (R ω)} /
        P.real {ω | t < ‖R ω‖} ≤ U_sum t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hR.eventually_pos_norm] with t ht ht_pos
      have h_int_f : ∀ j : Fin (k + 1), Integrable (fun ω ↦ f j (unitSphereProj ι (R ω))) P :=
        fun j ↦ Integrable.of_bound
          ((f j).continuous.measurable.comp
            ((measurable_unitSphereProj ι).comp hR_meas)).aestronglyMeasurable
          1 (ae_of_all _ fun ω ↦ by
            change |tentFn δ j.val (φ (unitSphereProj ι (R ω)))| ≤ 1
            rw [abs_of_nonneg (tentFn_nonneg δ j.val _)]; exact tentFn_le_one δ j.val _)
      have hE_eq : P.real {ω | x * t < g (R ω)} =
          ∑ j : Fin (k + 1), ∫ ω in {ω | x * t < g (R ω)}, f j (unitSphereProj ι (R ω)) ∂P := by
        rw [← integral_finsetSum _ fun j _ ↦ (h_int_f j).integrableOn]
        simp_rw [fun ω ↦ h_sum_f (unitSphereProj ι (R ω)), setIntegral_const, smul_eq_mul, mul_one]
      have hg_iff : ∀ ω : Ω, x * t < g (R ω) ↔
          x * t < ‖R ω‖ * φ (unitSphereProj ι (R ω)) := fun ω ↦ by
        have hxt : 0 < x * t := mul_pos hx ht
        have h_eq : g (R ω) = ‖R ω‖ * g (unitSphereProj ι (R ω)).val := by
          calc g (R ω)
            _ = g (‖R ω‖ • (unitSphereProj ι (R ω)).val) := by rw [norm_smul_unitSphereProj]
            _ = ‖R ω‖ * g (unitSphereProj ι (R ω)).val := hg_homog ‖R ω‖ (norm_nonneg _) _
        constructor
        · intro hlt; rw [h_eq] at hlt
          exact hlt.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        · intro hlt
          have hφ_pos : 0 < φ (unitSphereProj ι (R ω)) := by
            by_contra hle; push Not at hle
            have hφ0 : φ (unitSphereProj ι (R ω)) = 0 := le_antisymm hle (hφ_nonneg _)
            rw [hφ0, mul_zero] at hlt; linarith
          have h_g_pos : φ (unitSphereProj ι (R ω)) = g (unitSphereProj ι (R ω)).val := by
            dsimp [φ] at hφ_pos ⊢
            have h_gt0 : 0 ≤ g (unitSphereProj ι (R ω)).val := by
              by_contra hlt'; exact hφ_pos.ne' (max_eq_right (not_le.mp hlt').le)
            exact max_eq_left h_gt0
          rwa [h_eq, ← h_g_pos]
      have hE_meas : MeasurableSet {ω | x * t < g (R ω)} :=
        measurableSet_lt measurable_const (hg_cont.measurable.comp hR_meas)
      have h_upper : ∀ j : Fin (k + 1),
          ∫ ω in {ω | x * t < g (R ω)}, f j (unitSphereProj ι (R ω)) ∂P ≤
            ∫ ω in {ω | (x / (((j.val : ℝ) + 1) * δ)) * t < ‖R ω‖},
              f j (unitSphereProj ι (R ω)) ∂P := fun j ↦ by
        let E := {ω | x * t < g (R ω)}
        let B := {ω | (x / (((j.val : ℝ) + 1) * δ)) * t < ‖R ω‖}
        have hB_meas : MeasurableSet B :=
          measurableSet_lt measurable_const (continuous_norm.measurable.comp hR_meas)
        rw [← integral_indicator hE_meas, ← integral_indicator hB_meas]
        refine integral_mono ((h_int_f j).indicator hE_meas) ((h_int_f j).indicator hB_meas)
          fun ω ↦ ?_
        by_cases hωE : ω ∈ E
        · rw [indicator_of_mem hωE]
          by_cases hf_pos : 0 < f j (unitSphereProj ι (R ω))
          · have h_up := ((tentFn_pos_iff hδ_pos j.val).mp hf_pos).2
            have h_lt := (hg_iff ω).mp hωE
            have hc_pos : 0 < ((j.val : ℝ) + 1) * δ := mul_pos (by positivity) hδ_pos
            have hωB : ω ∈ B := by
              change (x / (((j.val : ℝ) + 1) * δ)) * t < ‖R ω‖
              rw [div_mul_eq_mul_div, div_lt_iff₀ hc_pos]
              have h_le : ‖R ω‖ * φ (unitSphereProj ι (R ω)) ≤
                  ‖R ω‖ * (((j.val : ℝ) + 1) * δ) :=
                mul_le_mul_of_nonneg_left h_up.le (norm_nonneg _)
              linarith
            rw [indicator_of_mem hωB]
          · rw [le_antisymm (not_lt.mp hf_pos) (tentFn_nonneg δ j.val _)]
            exact indicator_nonneg (fun _ _ ↦ tentFn_nonneg δ j.val _) _
        · rw [indicator_of_notMem hωE]
          exact indicator_nonneg (fun _ _ ↦ tentFn_nonneg δ j.val _) _
      have h_lower : ∀ j : Fin (k + 1),
          (if 2 ≤ j.val then
            ∫ ω in {ω | (x / (((j.val : ℝ) - 1) * δ)) * t < ‖R ω‖},
              f j (unitSphereProj ι (R ω)) ∂P
          else 0) ≤ ∫ ω in {ω | x * t < g (R ω)}, f j (unitSphereProj ι (R ω)) ∂P := fun j ↦ by
        by_cases hj2 : 2 ≤ j.val
        · rw [ite_eq_left hj2]
          let E := {ω | x * t < g (R ω)}
          let A := {ω | (x / (((j.val : ℝ) - 1) * δ)) * t < ‖R ω‖}
          have hA_meas : MeasurableSet A :=
            measurableSet_lt measurable_const (continuous_norm.measurable.comp hR_meas)
          rw [← integral_indicator hA_meas, ← integral_indicator hE_meas]
          refine integral_mono ((h_int_f j).indicator hA_meas) ((h_int_f j).indicator hE_meas)
            fun ω ↦ ?_
          by_cases hωA : ω ∈ A
          · rw [indicator_of_mem hωA]
            by_cases hf_pos : 0 < f j (unitSphereProj ι (R ω))
            · have h_lo := ((tentFn_pos_iff hδ_pos j.val).mp hf_pos).1
              have hj2_real : (2 : ℝ) ≤ j.val := by exact_mod_cast hj2
              have hc_pos : 0 < ((j.val : ℝ) - 1) * δ := mul_pos (by linarith) hδ_pos
              have hωE : ω ∈ E := by
                rw [mem_ofPred_eq, hg_iff]
                have hA' : (x / (((j.val : ℝ) - 1) * δ)) * t < ‖R ω‖ := hωA
                rw [div_mul_eq_mul_div, div_lt_iff₀ hc_pos] at hA'
                have hR_pos : 0 < ‖R ω‖ := by have hxt : 0 < x * t := mul_pos hx ht; nlinarith
                exact hA'.trans (mul_lt_mul_of_pos_left h_lo hR_pos)
              rw [indicator_of_mem hωE]
            · rw [le_antisymm (not_lt.mp hf_pos) (tentFn_nonneg δ j.val _)]
              exact indicator_nonneg (fun _ _ ↦ tentFn_nonneg δ j.val _) _
          · rw [indicator_of_notMem hωA]
            exact indicator_nonneg (fun _ _ ↦ tentFn_nonneg δ j.val _) _
        · rw [ite_eq_right hj2]
          exact setIntegral_nonneg hE_meas fun _ _ ↦ tentFn_nonneg δ j.val _
      rw [hE_eq, Finset.sum_div]
      refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
      · split_ifs with hj2
        · exact div_le_div_of_nonneg_right (by simpa [hj2] using h_lower j) ht_pos.le
        · exact div_nonneg (setIntegral_nonneg hE_meas fun _ _ ↦ tentFn_nonneg δ j.val _) ht_pos.le
      · exact div_le_div_of_nonneg_right (h_upper j) ht_pos.le
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp <|
      h_ev.and <| (hU_lim.eventually (Metric.ball_mem_nhds limU (half_pos hε))).and
        (hL_lim.eventually (Metric.ball_mem_nhds limL (half_pos hε)))
    refine ⟨T₀, fun t ht ↦ ?_⟩
    obtain ⟨⟨h_lo, h_hi⟩, hU_b, hL_b⟩ := hT₀ t ht
    have hU_dist : |U_sum t - limU| < ε / 2 := by simpa [Real.dist_eq] using hU_b
    have hL_dist : |L_sum t - limL| < ε / 2 := by simpa [Real.dist_eq] using hL_b
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hL_dist).1], by linarith [(abs_lt.mp hU_dist).2]⟩

/-- Homogeneous functional tail limit: for any continuous positively 1-homogeneous functional `g`,
`P.real {ω | x * t < g (R ω)} / P.real {ω | t < ‖R ω‖} → x ^ (-α) * ∫ θ, (max (g θ.1) 0) ^ α ∂Θ`
for all `x > 0`, without requiring Portmanteau continuity-set assumptions on `Θ`. -/
theorem IsPiMultivariateRegularlyVarying.tendsto_prob_homog_gt_div_norm {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω → ι → ℝ} {α : ℝ} {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ)
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_homog : ∀ c ≥ 0, ∀ v, g (c • v) = c * g v) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ P.real {ω | x * t < g (R ω)} / P.real {ω | t < ‖R ω‖}) atTop
      (𝓝 (x ^ (-α) * ∫ θ, (max (g θ.val) 0) ^ α ∂Θ)) := by
  let R' : Ω → ι → ℝ := hR.aemeasurable.mk R
  have h_ae : R =ᵐ[P] R' := hR.aemeasurable.ae_eq_mk
  have hR' : IsPiMultivariateRegularlyVarying P R' α Θ := hR.congr_ae h_ae
  have hg_ae : (fun ω ↦ g (R ω)) =ᵐ[P] (fun ω ↦ g (R' ω)) := h_ae.mono fun _ hω ↦ by simp [hω]
  have hn_ae : (fun ω ↦ ‖R ω‖) =ᵐ[P] (fun ω ↦ ‖R' ω‖) := h_ae.mono fun _ hω ↦ by simp [hω]
  refine (tendsto_prob_homog_gt_div_norm_measurable hR.aemeasurable.measurable_mk hR'
    hg_cont hg_homog hx).congr fun t ↦ ?_
  rw [measureReal_congr (ae_eq_set_of_ae_eq_fun hg_ae (x * t)),
    measureReal_congr (ae_eq_set_of_ae_eq_fun hn_ae t)]

end HomogeneousTail

/-! ### 3. Marginal and Weighted Finite-Maximum Tail Corollaries -/

private lemma continuous_finset_sup' {ι E : Type*} [TopologicalSpace E] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun v ↦ s.sup' hs (fun i ↦ f i v)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a t ha ht ih =>
    have h_eq : (fun v ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
        (fun i ↦ f i v)) = fun v ↦ max (f a v) (t.sup' ht (fun i ↦ f i v)) := by
      ext v; exact Finset.sup'_cons (H := ht) (hb := ha) (f := fun i ↦ f i v)
    rw [h_eq]; exact (hf a).max ih

private lemma finset_sup'_const_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (a : ι → ℝ) :
    s.sup' hs (fun i ↦ c * a i) = c * s.sup' hs a := by
  classical
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    exact fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' a hi) hc
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton x => simp
    | cons x t hx ht ih =>
      rw [Finset.sup'_cons (H := ht) (hb := hx), Finset.sup'_cons (H := ht) (hb := hx),
        mul_max_of_nonneg _ _ hc]
      exact max_le_max le_rfl ih

section TailCorollaries

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]

/-- Marginal coordinate exceedance tail limit relative to `P.real {ω | t < ‖R ω‖}`. -/
theorem IsPiMultivariateRegularlyVarying.tendsto_prob_coord_gt_div_norm {P : Measure Ω}
    [IsFiniteMeasure P] {R : Ω → ι → ℝ} {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) (i₀ : ι) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ P.real {ω | x * t < R ω i₀} / P.real {ω | t < ‖R ω‖}) atTop
      (𝓝 (x ^ (-α) * ∫ θ, (max (θ.val i₀) 0) ^ α ∂Θ)) :=
  hR.tendsto_prob_homog_gt_div_norm (continuous_apply i₀)
    (fun _ _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul]) hx

/-- Weighted finite-maximum exceedance tail limit relative to `P.real {ω | t < ‖R ω‖}`. -/
theorem IsPiMultivariateRegularlyVarying.tendsto_prob_finset_max_mul_gt_div_norm {P : Measure Ω}
    [IsFiniteMeasure P] {R : Ω → ι → ℝ} {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) (s : Finset ι) (y : ι → ℝ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦
        P.real {ω | ∃ i ∈ s, x * t < y i * R ω i} / P.real {ω | t < ‖R ω‖}) atTop
      (𝓝 (x ^ (-α) * ∫ θ,
        (max (if hs : s.Nonempty then s.sup' hs (fun i ↦ y i * θ.val i) else 0) 0) ^ α ∂Θ)) := by
  let g : (ι → ℝ) → ℝ := fun v ↦
    max (if hs : s.Nonempty then s.sup' hs (fun i ↦ y i * v i) else 0) 0
  have hg_cont : Continuous g := by
    dsimp [g]; by_cases hs : s.Nonempty
    · simp only [dite_eq_left hs]
      exact (continuous_finset_sup' s hs fun i ↦ continuous_const.mul (continuous_apply i)).max
        continuous_const
    · simp only [dite_eq_right hs]; exact continuous_const
  have hg_homog : ∀ c ≥ 0, ∀ v, g (c • v) = c * g v := by
    intro c hc v; dsimp [g]; by_cases hs : s.Nonempty
    · simp only [dite_eq_left hs]
      have h_mul_comm : (fun i ↦ y i * (c • v) i) = fun i ↦ c * (y i * v i) := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
      change max (s.sup' hs fun i ↦ y i * (c • v) i) 0 = c * max (s.sup' hs fun i ↦ y i * v i) 0
      rw [h_mul_comm, finset_sup'_const_mul s hs hc, mul_max_of_nonneg _ _ hc, mul_zero]
    · simp [dite_eq_right hs]
  have h_lim := hR.tendsto_prob_homog_gt_div_norm hg_cont hg_homog hx
  have h_max_eq : ∀ θ : Metric.sphere (0 : ι → ℝ) 1, max (g θ.val) 0 =
      max (if hs : s.Nonempty then s.sup' hs (fun i ↦ y i * θ.val i) else 0) 0 := fun θ ↦
    max_eq_left (le_max_right _ _)
  simp_rw [h_max_eq] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h_set : {ω | x * t < g (R ω)} = {ω | ∃ i ∈ s, x * t < y i * R ω i} := by
    ext ω; simp only [mem_ofPred_eq, g]
    by_cases hs : s.Nonempty
    · simp only [dite_eq_left hs, lt_max_iff, Finset.lt_sup'_iff]
      exact ⟨fun h ↦ h.elim id fun h' ↦ False.elim (not_lt.mpr (mul_pos hx ht).le h'), Or.inl⟩
    · simp only [dite_eq_right hs, max_self]
      exact ⟨fun h ↦ False.elim (not_lt.mpr (mul_pos hx ht).le h),
        fun ⟨i, hi, _⟩ ↦ False.elim (hs ⟨i, hi⟩)⟩
  rw [h_set]

/-- Normalized weighted finite-maximum exceedance limit along a norming sequence `(a n, d n)`
satisfying `d n * P.real {ω | a n < R ω i₀} → 1`. -/
theorem IsPiMultivariateRegularlyVarying.tendsto_mul_prob_finset_max_mul_gt {P : Measure Ω}
    [IsFiniteMeasure P] {R : Ω → ι → ℝ} {α : ℝ}
    {Θ : Measure (Metric.sphere (0 : ι → ℝ) 1)}
    (hR : IsPiMultivariateRegularlyVarying P R α Θ) (i₀ : ι) (s : Finset ι) (y : ι → ℝ)
    {x : ℝ} (hx : 0 < x) {a d : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hd : Tendsto (fun n ↦ d n * P.real {ω | a n < R ω i₀}) atTop (𝓝 1))
    (hpos : 0 < ∫ θ, (max (θ.val i₀) 0) ^ α ∂Θ) :
    Tendsto (fun n ↦ d n * P.real {ω | ∃ i ∈ s, a n * x < y i * R ω i}) atTop
      (𝓝 (x ^ (-α) * (∫ θ,
        (max (if hs : s.Nonempty then s.sup' hs (fun i ↦ y i * θ.val i) else 0) 0) ^ α ∂Θ) /
        ∫ θ, (max (θ.val i₀) 0) ^ α ∂Θ)) := by
  have h_num := (hR.tendsto_prob_finset_max_mul_gt_div_norm s y hx).comp ha
  have h_den := (hR.tendsto_prob_coord_gt_div_norm i₀ one_pos).comp ha
  simp only [Function.comp_def, one_mul, Real.one_rpow] at h_den
  have h_den_ne : (∫ θ : Metric.sphere (0 : ι → ℝ) 1, (max (θ.val i₀) 0) ^ α ∂Θ) ≠ 0 := hpos.ne'
  have h_prod := (hd.mul h_num).div h_den h_den_ne
  rw [one_mul] at h_prod
  refine h_prod.congr' ?_
  have h_ev_den : ∀ᶠ n in atTop, 0 < P.real {ω | a n < R ω i₀} / P.real {ω | a n < ‖R ω‖} :=
    h_den.eventually (lt_mem_nhds hpos)
  filter_upwards [h_ev_den, ha.eventually hR.eventually_pos_norm] with n hn_den hn_norm
  have hn_coord : P.real {ω | a n < R ω i₀} ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hn_den; exact lt_irrefl 0 hn_den
  dsimp only [Function.comp_apply]
  have h_comm : (fun ω ↦ ∃ i ∈ s, x * a n < y i * R ω i) =
      fun ω ↦ ∃ i ∈ s, a n * x < y i * R ω i := by
    ext ω; simp only [mul_comm x (a n)]
  change (d n * P.real {ω | a n < R ω i₀} *
      (P.real {ω | ∃ i ∈ s, x * a n < y i * R ω i} / P.real {ω | a n < ‖R ω‖})) /
      (P.real {ω | a n < R ω i₀} / P.real {ω | a n < ‖R ω‖}) =
    d n * P.real {ω | ∃ i ∈ s, a n * x < y i * R ω i}
  rw [show {ω | ∃ i ∈ s, x * a n < y i * R ω i} = {ω | ∃ i ∈ s, a n * x < y i * R ω i} from
    congrArg Set.ofPred h_comm]
  field_simp [hn_coord, hn_norm.ne']

end TailCorollaries

end ProbabilityTheory
