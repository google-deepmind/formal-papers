module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Total Variation Control of Wasserstein Distances on Bounded Supports

This module establishes Villani's total variation upper bound on Wasserstein distances
(Villani, *Optimal Transport: Old and New*, Theorem 6.15) on arbitrary extended pseudometric
and pseudometric spaces, together with bounded-space specializations and sharp two-point
equality witnesses.

Given two equal-mass finite measures `μ` and `ν` on a measurable extended pseudometric space `X`
concentrated on a subset `S ⊆ X` (that is, `μ Sᶜ = 0` and `ν Sᶜ = 0`, with no measurability
requirement on `S` and no measurable-diagonal requirement on `X`), Dobrushin's maximal coupling
`ProbabilityTheory.dobrushinCoupling μ ν` is concentrated on `S ×ˢ S`, puts zero transport cost
on the diagonal component `(μ ⊓ ν).diagonalCoupling`, and allocates total mass `etvDist μ ν / 2`
to the residual product component. Consequently, for every `p ∈ (0, ∞)` and every pairwise bound
`D` on `S`,
`TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤ D ^ p.toReal * (etvDist μ ν / 2)`,
with `p = 1` specialization `TauCeti.wassersteinEDist 1 μ ν ≤ Metric.ediam S * (etvDist μ ν / 2)`,
general exponent bound
`TauCeti.wassersteinEDist p μ ν ≤ Metric.ediam S * (etvDist μ ν / 2) ^ (1 / p.toReal)`,
and `p = ∞` bound `TauCeti.wassersteinEDist ∞ μ ν ≤ Metric.ediam S`.

## Main declarations

* `MeasureTheory.measure_compl_prod_self_eq_zero_of_isCoupling`,
  `MeasureTheory.dobrushinCoupling_compl_prod_self_eq_zero`,
  `MeasureTheory.ae_mem_prod_self_dobrushinCoupling`: concentration of arbitrary couplings and
  Dobrushin plans on `S ×ˢ S`.
* `MeasureTheory.wassersteinEDist_rpow_le_mul_etvDist`,
  `MeasureTheory.wassersteinEDist_rpow_le_ediam_mul_etvDist`,
  `MeasureTheory.wassersteinEDist_le_mul_etvDist_rpow`,
  `MeasureTheory.wassersteinEDist_le_ediam_mul_etvDist_rpow`,
  `MeasureTheory.wassersteinEDist_one_le_ediam_mul_etvDist`,
  `MeasureTheory.wassersteinEDist_top_le_ediam`: Villani total variation bounds in `ℝ≥0∞`.
* `MeasureTheory.wassersteinEDist_toReal_le_diam_mul_tvDist_rpow`,
  `MeasureTheory.wassersteinEDist_one_toReal_le_diam_mul_tvDist`,
  `MeasureTheory.wassersteinEDist_top_toReal_le_diam`,
  `MeasureTheory.wassersteinEDist_le_ediam_mul_etvDist_univ`,
  `MeasureTheory.wassersteinEDist_toReal_le_diam_mul_tvDist_univ`,
  `MeasureTheory.wassersteinEDist_one_toReal_le_diam_mul_tvDist_univ`: real-valued bounds on
  bounded sets and globally bounded metric spaces.
* `MeasureTheory.wassersteinEDist_rpow_eq_edist_mul_etvDist_of_two_point`,
  `MeasureTheory.wassersteinEDist_one_dirac_zero_one_eq_ediam_mul_etvDist`,
  `MeasureTheory.wassersteinEDist_one_toReal_dirac_zero_one_eq_diam_mul_tvDist`,
  `MeasureTheory.wassersteinEDist_rpow_twoPointConvex_eq`,
  `MeasureTheory.wassersteinEDist_one_toReal_twoPointConvex_eq`: exact attainment on two-point
  supports, Dirac pairs, and two-point convex combinations.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Theorem 6.15.
* Sunrit Chakraborty, Rayleigh Lei, XuanLong Nguyen, *Learning topic hierarchies by
  tree-directed latent variable models*, arXiv:2408.14327 (2024) (source licensed under CC BY
  4.0).
-/

public section

open ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Support Concentration of Couplings and Dobrushin Plans -/

section CouplingSupport

variable {X : Type*} [MeasurableSpace X]

/-- Any coupling `π` of measures `μ` and `ν` concentrated on `S` is concentrated on `S ×ˢ S`,
with no measurability assumption required on `S`. -/
theorem measure_compl_prod_self_eq_zero_of_isCoupling {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    π (S ×ˢ S)ᶜ = 0 := by
  have hsub : (S ×ˢ S)ᶜ ⊆ Prod.fst ⁻¹' Sᶜ ∪ Prod.snd ⁻¹' Sᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_prod, not_and_or] at hz
    exact hz
  have hfst : π (Prod.fst ⁻¹' Sᶜ) ≤ μ Sᶜ := by
    calc
      π (Prod.fst ⁻¹' Sᶜ) ≤ π.map Prod.fst Sᶜ :=
        Measure.le_map_apply measurable_fst.aemeasurable Sᶜ
      _ = μ Sᶜ := by rw [← Measure.fst, hπ.fst_eq]
  have hsnd : π (Prod.snd ⁻¹' Sᶜ) ≤ ν Sᶜ := by
    calc
      π (Prod.snd ⁻¹' Sᶜ) ≤ π.map Prod.snd Sᶜ :=
        Measure.le_map_apply measurable_snd.aemeasurable Sᶜ
      _ = ν Sᶜ := by rw [← Measure.snd, hπ.snd_eq]
  exact nonpos_iff_eq_zero.mp <|
    (measure_mono hsub).trans <|
      (measure_union_le _ _).trans <|
        (add_le_add hfst hsnd).trans (by simp [hμS, hνS])

/-- Almost-everywhere membership in `S ×ˢ S` for any coupling of measures concentrated on `S`. -/
theorem ae_mem_prod_self_of_isCoupling {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsCoupling π μ ν) {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    ∀ᵐ z ∂π, z.1 ∈ S ∧ z.2 ∈ S := by
  rw [ae_iff]
  have hset : {z : X × X | ¬(z.1 ∈ S ∧ z.2 ∈ S)} = (S ×ˢ S)ᶜ := by
    ext z
    simp [mem_prod]
  rw [hset]
  exact measure_compl_prod_self_eq_zero_of_isCoupling hπ hμS hνS

/-- Dobrushin's maximal coupling plan of equal-mass finite measures concentrated on `S` assigns
zero mass to `(S ×ˢ S)ᶜ`. -/
theorem dobrushinCoupling_compl_prod_self_eq_zero {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    dobrushinCoupling μ ν (S ×ˢ S)ᶜ = 0 :=
  measure_compl_prod_self_eq_zero_of_isCoupling (isCoupling_dobrushinCoupling hmass) hμS hνS

/-- Almost-everywhere membership in `S ×ˢ S` under Dobrushin's coupling plan. -/
theorem ae_mem_prod_self_dobrushinCoupling {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    ∀ᵐ z ∂dobrushinCoupling μ ν, z.1 ∈ S ∧ z.2 ∈ S :=
  ae_mem_prod_self_of_isCoupling (isCoupling_dobrushinCoupling hmass) hμS hνS

end CouplingSupport

/-! ### 2. Villani's Total Variation Bound in `ℝ≥0∞` -/

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

private lemma lintegral_edist_rpow_diagonalCoupling {ρ : Measure X}
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂ρ.diagonalCoupling = 0 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← ρ.measurePreserving_diagonal.map_eq,
    lintegral_map (hd.pow_const p.toReal) (measurable_id'.prodMk measurable_id')]
  simp [ENNReal.zero_rpow_of_pos hp_pos]

omit [PseudoEMetricSpace X] in
private lemma etvDist_div_two_eq_sub_inf_univ {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    etvDist μ ν / 2 = (μ - (μ ⊓ ν)) univ := by
  rw [etvDist_eq_two_mul_sub_inf_univ hmass, mul_comm 2,
    ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- **Villani's total variation bound on Wasserstein distances (power form)**: for equal-mass
finite measures `μ` and `ν` concentrated on a subset `S` with pairwise distance bound `D` and any
finite positive exponent `p`,
`TauCeti.wassersteinEDist p μ ν ^ p.toReal ≤ D ^ p.toReal * (etvDist μ ν / 2)`. -/
theorem wassersteinEDist_rpow_le_mul_etvDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    {D : ℝ≥0∞} (hD : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) :
    wassersteinEDist p μ ν ^ p.toReal ≤ D ^ p.toReal * (etvDist μ ν / 2) := by
  have hν_fin : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have hπ := isCoupling_dobrushinCoupling hmass
  refine (wassersteinEDist_rpow_le_lintegral hd hp0 hp hπ).trans ?_
  set ρ₁ : Measure X := μ - (μ ⊓ ν)
  set ρ₂ : Measure X := ν - (μ ⊓ ν)
  have hρ₁_fin : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le μ Measure.sub_le
  have hρ₂_fin : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le ν Measure.sub_le
  rcases eq_or_ne (ρ₁ univ) 0 with h0 | h0
  · rw [dobrushinCoupling_of_sub_univ_eq_zero h0,
      lintegral_edist_rpow_diagonalCoupling hd hp0 hp]
    exact bot_le
  · set σ : Measure (X × X) := (ρ₁ univ)⁻¹ • ρ₁.prod ρ₂
    have hdob : dobrushinCoupling μ ν = (μ ⊓ ν).diagonalCoupling + σ :=
      dobrushinCoupling_def μ ν
    rw [hdob, lintegral_add_measure, lintegral_edist_rpow_diagonalCoupling hd hp0 hp, zero_add]
    have hσ_le : σ ≤ dobrushinCoupling μ ν := by
      rw [hdob]
      exact Measure.le_add_left le_rfl
    have hσS : σ (S ×ˢ S)ᶜ = 0 :=
      nonpos_iff_eq_zero.mp <|
        (hσ_le (S ×ˢ S)ᶜ).trans (dobrushinCoupling_compl_prod_self_eq_zero hmass hμS hνS).le
    have hae : ∀ᵐ z ∂σ, edist z.1 z.2 ^ p.toReal ≤ D ^ p.toReal := by
      have hmem : ∀ᵐ z ∂σ, z ∈ S ×ˢ S := by
        rw [ae_iff]
        exact hσS
      exact hmem.mono fun z hz ↦
        ENNReal.rpow_le_rpow (hD z.1 hz.1 z.2 hz.2) ENNReal.toReal_nonneg
    have hσ_univ : σ univ = etvDist μ ν / 2 := by
      rw [etvDist_div_two_eq_sub_inf_univ hmass]
      simp only [σ, smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod]
      rw [← sub_inf_univ_eq hmass, ← mul_assoc,
        ENNReal.inv_mul_cancel h0 (measure_ne_top ρ₁ univ), one_mul]
    calc
      ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂σ ≤ ∫⁻ _, D ^ p.toReal ∂σ := lintegral_mono_ae hae
      _ = D ^ p.toReal * σ univ := lintegral_const _
      _ = D ^ p.toReal * (etvDist μ ν / 2) := by rw [hσ_univ]

/-- Villani's total variation bound in power form stated using `Metric.ediam S`. -/
theorem wassersteinEDist_rpow_le_ediam_mul_etvDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    wassersteinEDist p μ ν ^ p.toReal ≤ Metric.ediam S ^ p.toReal * (etvDist μ ν / 2) :=
  wassersteinEDist_rpow_le_mul_etvDist hd hp0 hp hmass hμS hνS fun _ hx _ hy ↦
    Metric.edist_le_ediam_of_mem hx hy

/-- The `∞`-Wasserstein distance between equal-mass finite measures concentrated on `S` is bounded
by any pairwise distance bound `D` on `S`. -/
theorem wassersteinEDist_top_le_of_forall_edist_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    {D : ℝ≥0∞} (hD : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) :
    wassersteinEDist ∞ μ ν ≤ D := by
  refine (wassersteinEDist_le (isCoupling_dobrushinCoupling hmass) ∞).trans ?_
  rw [eLpNorm_exponent_top hd.aestronglyMeasurable]
  refine essSup_le_of_ae_le D ?_
  exact (ae_mem_prod_self_dobrushinCoupling hmass hμS hνS).mono fun z hz ↦ by
    simpa only [eNorm_eq_self] using hD z.1 hz.1 z.2 hz.2

/-- The `∞`-Wasserstein distance between equal-mass finite measures concentrated on `S` is at most
`Metric.ediam S`. -/
theorem wassersteinEDist_top_le_ediam
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    wassersteinEDist ∞ μ ν ≤ Metric.ediam S :=
  wassersteinEDist_top_le_of_forall_edist_le hd hmass hμS hνS fun _ hx _ hy ↦
    Metric.edist_le_ediam_of_mem hx hy

/-- General-exponent Villani total variation bound valid for every `p : ℝ≥0∞` (including `p = 0`,
`0 < p < ∞`, and `p = ∞`):
`TauCeti.wassersteinEDist p μ ν ≤ D * (etvDist μ ν / 2) ^ (1 / p.toReal)`. -/
theorem wassersteinEDist_le_mul_etvDist_rpow
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    {D : ℝ≥0∞} (hD : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) :
    wassersteinEDist p μ ν ≤ D * (etvDist μ ν / 2) ^ (1 / p.toReal) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [wassersteinEDist_exponent_zero hd ⟨_, isCoupling_dobrushinCoupling hmass⟩]
    exact bot_le
  · rcases eq_or_ne p ∞ with rfl | hp
    · simpa using wassersteinEDist_top_le_of_forall_edist_le hd hmass hμS hνS hD
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      have hpow := ENNReal.rpow_le_rpow
        (wassersteinEDist_rpow_le_mul_etvDist hd hp0 hp hmass hμS hνS hD)
        (by positivity : (0 : ℝ) ≤ 1 / p.toReal)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      exact hpow

/-- General-exponent Villani total variation bound in terms of `Metric.ediam S`. -/
theorem wassersteinEDist_le_ediam_mul_etvDist_rpow
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    wassersteinEDist p μ ν ≤ Metric.ediam S * (etvDist μ ν / 2) ^ (1 / p.toReal) :=
  wassersteinEDist_le_mul_etvDist_rpow hd p hmass hμS hνS fun _ hx _ hy ↦
    Metric.edist_le_ediam_of_mem hx hy

/-- The `1`-Wasserstein total variation bound with pairwise distance bound `D`:
`TauCeti.wassersteinEDist 1 μ ν ≤ D * (etvDist μ ν / 2)`. -/
theorem wassersteinEDist_one_le_mul_etvDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    {D : ℝ≥0∞} (hD : ∀ x ∈ S, ∀ y ∈ S, edist x y ≤ D) :
    wassersteinEDist 1 μ ν ≤ D * (etvDist μ ν / 2) := by
  simpa using
    wassersteinEDist_rpow_le_mul_etvDist hd one_ne_zero ENNReal.one_ne_top hmass hμS hνS hD

/-- The `1`-Wasserstein total variation bound in terms of `Metric.ediam S`:
`TauCeti.wassersteinEDist 1 μ ν ≤ Metric.ediam S * (etvDist μ ν / 2)`. -/
private theorem wassersteinEDist_one_le_ediam_mul_etvDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    wassersteinEDist 1 μ ν ≤ Metric.ediam S * (etvDist μ ν / 2) :=
  wassersteinEDist_one_le_mul_etvDist hd hmass hμS hνS fun _ hx _ hy ↦
    Metric.edist_le_ediam_of_mem hx hy

/-- Alias for `MeasureTheory.wassersteinEDist_one_le_ediam_mul_etvDist`. -/
theorem wassersteinEDist_one_le_ediam_mul_etvDist_of_support
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    wassersteinEDist 1 μ ν ≤ Metric.ediam S * (etvDist μ ν / 2) :=
  wassersteinEDist_one_le_ediam_mul_etvDist hd hmass hμS hνS

/-- Global `univ` specialization of the power-form Villani total variation bound. -/
theorem wassersteinEDist_rpow_le_ediam_mul_etvDist_univ
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    wassersteinEDist p μ ν ^ p.toReal ≤
      Metric.ediam (univ : Set X) ^ p.toReal * (etvDist μ ν / 2) :=
  wassersteinEDist_rpow_le_ediam_mul_etvDist hd hp0 hp hmass (by simp) (by simp)

/-- Global `univ` specialization of the general-exponent Villani total variation bound. -/
theorem wassersteinEDist_le_ediam_mul_etvDist_univ
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    wassersteinEDist p μ ν ≤ Metric.ediam (univ : Set X) * (etvDist μ ν / 2) ^ (1 / p.toReal) :=
  wassersteinEDist_le_ediam_mul_etvDist_rpow hd p hmass (by simp) (by simp)

/-- Global `univ` specialization of the `1`-Wasserstein total variation bound. -/
theorem wassersteinEDist_one_le_ediam_mul_etvDist_univ
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    wassersteinEDist 1 μ ν ≤ Metric.ediam (univ : Set X) * (etvDist μ ν / 2) :=
  wassersteinEDist_one_le_ediam_mul_etvDist hd hmass (by simp) (by simp)

end PseudoEMetric

/-! ### 3. Real-Valued Bounds on Bounded Sets and Bounded Metric Spaces -/

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

omit [PseudoMetricSpace X] in
private lemma etvDist_div_two_ne_top {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    etvDist μ ν / 2 ≠ ⊤ := by
  rw [etvDist_div_two_eq_sub_inf_univ hmass]
  have : IsFiniteMeasure (μ - (μ ⊓ ν)) := isFiniteMeasure_of_le μ Measure.sub_le
  exact measure_ne_top _ _

/-- On a pseudometric space, equal-mass finite measures concentrated on a bounded set have finite
`p`-Wasserstein distance for every `p : ℝ≥0∞`. -/
theorem wassersteinEDist_ne_top_of_isBounded
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hS : Bornology.IsBounded S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    wassersteinEDist p μ ν ≠ ⊤ := by
  have hle := wassersteinEDist_le_ediam_mul_etvDist_rpow hd p hmass hμS hνS
  have hdiam : Metric.ediam S ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top.mp hS
  have htv : (etvDist μ ν / 2) ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (etvDist_div_two_ne_top hmass)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hdiam htv) hle

/-- Real-valued Villani total variation bound on a bounded support `S` for every `p : ℝ≥0∞`:
`(TauCeti.wassersteinEDist p μ ν).toReal ≤ Metric.diam S * (tvDist μ ν / 2) ^ (1 / p.toReal)`. -/
theorem wassersteinEDist_toReal_le_diam_mul_tvDist_rpow
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hS : Bornology.IsBounded S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    (wassersteinEDist p μ ν).toReal ≤ Metric.diam S * (tvDist μ ν / 2) ^ (1 / p.toReal) := by
  have hdiam : Metric.ediam S ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top.mp hS
  have htv : (etvDist μ ν / 2) ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (etvDist_div_two_ne_top hmass)
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hdiam htv)
    (wassersteinEDist_le_ediam_mul_etvDist_rpow hd p hmass hμS hνS)
  rw [ENNReal.toReal_mul, ← Metric.diam, ← ENNReal.toReal_rpow, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ← tvDist] at hle
  exact hle

/-- Real-valued `1`-Wasserstein total variation bound on a bounded support `S`:
`(TauCeti.wassersteinEDist 1 μ ν).toReal ≤ Metric.diam S * (tvDist μ ν / 2)`. -/
theorem wassersteinEDist_one_toReal_le_diam_mul_tvDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hS : Bornology.IsBounded S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    (wassersteinEDist 1 μ ν).toReal ≤ Metric.diam S * (tvDist μ ν / 2) := by
  simpa using wassersteinEDist_toReal_le_diam_mul_tvDist_rpow hd 1 hmass hS hμS hνS

/-- Real-valued `∞`-Wasserstein diameter bound on a bounded support `S`. -/
theorem wassersteinEDist_top_toReal_le_diam
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {S : Set X} (hS : Bornology.IsBounded S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    (wassersteinEDist ∞ μ ν).toReal ≤ Metric.diam S := by
  have hle := ENNReal.toReal_mono (Metric.isBounded_iff_ediam_ne_top.mp hS)
    (wassersteinEDist_top_le_ediam hd hmass hμS hνS)
  rwa [← Metric.diam] at hle

/-- Real-valued Villani total variation bound on a globally bounded pseudometric space. -/
theorem wassersteinEDist_toReal_le_diam_mul_tvDist_univ [BoundedSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (p : ℝ≥0∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    (wassersteinEDist p μ ν).toReal ≤
      Metric.diam (univ : Set X) * (tvDist μ ν / 2) ^ (1 / p.toReal) :=
  wassersteinEDist_toReal_le_diam_mul_tvDist_rpow hd p hmass BoundedSpace.bounded_univ
    (by simp) (by simp)

/-- Real-valued `1`-Wasserstein total variation bound on a globally bounded pseudometric space. -/
theorem wassersteinEDist_one_toReal_le_diam_mul_tvDist_univ [BoundedSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    (wassersteinEDist 1 μ ν).toReal ≤ Metric.diam (univ : Set X) * (tvDist μ ν / 2) :=
  wassersteinEDist_one_toReal_le_diam_mul_tvDist hd hmass BoundedSpace.bounded_univ
    (by simp) (by simp)

end PseudoMetric

/-! ### 4. Two-Point Exactness and Sharpness Witnesses -/

section TwoPointSharpness

/-- **Two-point exactness of Villani's total variation bound (power form)**: whenever equal-mass
finite measures `μ` and `ν` on a measurable extended pseudometric space with measurable diagonal
are concentrated on a two-point set `{x₀, x₁}`, Villani's upper bound is attained with equality
for every `p ∈ (0, ∞)`. -/
theorem wassersteinEDist_rpow_eq_edist_mul_etvDist_of_two_point
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [MeasurableEq X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {x₀ x₁ : X} (hμ : μ ({x₀, x₁} : Set X)ᶜ = 0) (hν : ν ({x₀, x₁} : Set X)ᶜ = 0) :
    wassersteinEDist p μ ν ^ p.toReal = edist x₀ x₁ ^ p.toReal * (etvDist μ ν / 2) := by
  refine le_antisymm ?_ ?_
  · have hle := wassersteinEDist_rpow_le_ediam_mul_etvDist hd hp0 hp hmass hμ hν
    rwa [Metric.ediam_pair] at hle
  · rw [wassersteinEDist_rpow_eq_transportCost hd hp0 hp μ ν]
    refine le_transportCost fun π hπ ↦ ?_
    have hae : ∀ᵐ z ∂π,
        (diagonal X)ᶜ.indicator (fun _ ↦ edist x₀ x₁ ^ p.toReal) z ≤
          edist z.1 z.2 ^ p.toReal := by
      refine (ae_mem_prod_self_of_isCoupling hπ hμ hν).mono fun z hz ↦ ?_
      by_cases hdiag : z ∈ (diagonal X)ᶜ
      · rw [indicator_of_mem hdiag]
        have hne : z.1 ≠ z.2 := hdiag
        rcases hz with ⟨hx0 | hx1, hy0 | hy1⟩
        · exact (hne (hx0.trans hy0.symm)).elim
        · rw [hx0, hy1]
        · rw [hx1, hy0, edist_comm]
        · exact (hne (hx1.trans hy1.symm)).elim
      · rw [indicator_of_notMem hdiag]
        exact bot_le
    have htv : etvDist μ ν / 2 ≤ π (diagonal X)ᶜ := by
      have h2 := etvDist_le_two_mul_measure_compl_diagonal hπ
      calc
        etvDist μ ν / 2 ≤ (2 * π (diagonal X)ᶜ) / 2 := ENNReal.div_le_div_right h2 2
        _ = π (diagonal X)ᶜ := by
            rw [mul_comm 2, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    calc
      edist x₀ x₁ ^ p.toReal * (etvDist μ ν / 2)
          ≤ edist x₀ x₁ ^ p.toReal * π (diagonal X)ᶜ := mul_le_mul_right htv _
      _ = ∫⁻ z, (diagonal X)ᶜ.indicator (fun _ ↦ edist x₀ x₁ ^ p.toReal) z ∂π := by
          rw [lintegral_indicator_const measurableSet_diagonal.compl]
      _ ≤ ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π := lintegral_mono_ae hae

/-- **Two-point exactness of Villani's total variation bound (root form)** for `p ∈ (0, ∞)`. -/
theorem wassersteinEDist_eq_edist_mul_etvDist_rpow_of_two_point
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [MeasurableEq X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {x₀ x₁ : X} (hμ : μ ({x₀, x₁} : Set X)ᶜ = 0) (hν : ν ({x₀, x₁} : Set X)ᶜ = 0) :
    wassersteinEDist p μ ν = edist x₀ x₁ * (etvDist μ ν / 2) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have heq := congrArg (· ^ (1 / p.toReal))
    (wassersteinEDist_rpow_eq_edist_mul_etvDist_of_two_point hd hp0 hp hmass hμ hν)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at heq
  exact heq

private lemma twoPointConvex_univ {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (ENNReal.ofReal a • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 - a) • Measure.dirac (1 : ℝ)) univ = 1 := by
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
    mul_one]
  rw [← ENNReal.ofReal_add ha0 (sub_nonneg.mpr ha1), add_sub_cancel, ENNReal.ofReal_one]

private lemma twoPointConvex_compl_pair (a : ℝ) :
    (ENNReal.ofReal a • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 - a) • Measure.dirac (1 : ℝ)) ({0, 1} : Set ℝ)ᶜ = 0 := by
  have hm : MeasurableSet ({0, 1} : Set ℝ)ᶜ :=
    (MeasurableSet.singleton 0 |>.union (.singleton 1)).compl
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

private lemma etvDist_twoPointConvex {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    etvDist
      (ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - a) • Measure.dirac 1)
      (ENNReal.ofReal b • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - b) • Measure.dirac 1) =
    2 * ENNReal.ofReal |a - b| := by
  set μ : Measure ℝ :=
    ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - a) • Measure.dirac 1
  set ν : Measure ℝ :=
    ENNReal.ofReal b • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - b) • Measure.dirac 1
  have hμ1 : μ univ = 1 := twoPointConvex_univ ha0 ha1
  have hν1 : ν univ = 1 := twoPointConvex_univ hb0 hb1
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
  have hmass : μ univ = ν univ := hμ1.trans hν1.symm
  have hinf_univ : (μ ⊓ ν) univ = ENNReal.ofReal (1 - |a - b|) := by
    have hsum : min a b + min (1 - a) (1 - b) = 1 - |a - b| := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, min_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      · rw [min_eq_right hba, min_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr hba)]
        ring
    have hmin_eq :
        ENNReal.ofReal (min a b) + ENNReal.ofReal (min (1 - a) (1 - b)) =
          ENNReal.ofReal (1 - |a - b|) := by
      rw [← ENNReal.ofReal_add (le_min ha0 hb0)
        (le_min (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)), hsum]
    refine le_antisymm ?_ ?_
    · have hcov : (univ : Set ℝ) ⊆ ({0} : Set ℝ) ∪ (({1} : Set ℝ) ∪ ({0, 1} : Set ℝ)ᶜ) := by
        intro x _
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · by_cases hx1 : x = 1
          · exact Or.inr (Or.inl hx1)
          · exact Or.inr (Or.inr (by simp [hx0, hx1]))
      have h0 : (μ ⊓ ν) {0} ≤ ENNReal.ofReal (min a b) := by
        have hμ0 : μ {0} = ENNReal.ofReal a := by
          simp [μ, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
        have hν0 : ν {0} = ENNReal.ofReal b := by
          simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
        rw [ENNReal.ofReal_min]
        exact le_min ((Measure.le_iff'.mp inf_le_left {0}).trans_eq hμ0)
          ((Measure.le_iff'.mp inf_le_right {0}).trans_eq hν0)
      have h1 : (μ ⊓ ν) {1} ≤ ENNReal.ofReal (min (1 - a) (1 - b)) := by
        have hμ1' : μ {1} = ENNReal.ofReal (1 - a) := by
          simp [μ, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
        have hν1' : ν {1} = ENNReal.ofReal (1 - b) := by
          simp [ν, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
        rw [ENNReal.ofReal_min]
        exact le_min ((Measure.le_iff'.mp inf_le_left {1}).trans_eq hμ1')
          ((Measure.le_iff'.mp inf_le_right {1}).trans_eq hν1')
      have hc : (μ ⊓ ν) ({0, 1} : Set ℝ)ᶜ = 0 :=
        nonpos_iff_eq_zero.mp <|
          (Measure.le_iff'.mp inf_le_left _).trans (twoPointConvex_compl_pair a).le
      calc
        (μ ⊓ ν) univ ≤ (μ ⊓ ν) ({0} ∪ ({1} ∪ ({0, 1} : Set ℝ)ᶜ)) := measure_mono hcov
        _ ≤ (μ ⊓ ν) {0} + ((μ ⊓ ν) {1} + (μ ⊓ ν) ({0, 1} : Set ℝ)ᶜ) :=
            (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
        _ ≤ ENNReal.ofReal (min a b) + (ENNReal.ofReal (min (1 - a) (1 - b)) + 0) :=
            add_le_add h0 (add_le_add h1 hc.le)
        _ = ENNReal.ofReal (1 - |a - b|) := by rw [add_zero, hmin_eq]
    · set ρ : Measure ℝ :=
        ENNReal.ofReal (min a b) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal (min (1 - a) (1 - b)) • Measure.dirac 1
      have hρ_le : ρ ≤ μ ⊓ ν :=
        le_inf
          (Measure.le_iff'.mpr fun s ↦ by
            simp only [ρ, μ, add_apply, smul_apply, smul_eq_mul]
            gcongr <;> [exact min_le_left _ _; exact min_le_left _ _])
          (Measure.le_iff'.mpr fun s ↦ by
            simp only [ρ, ν, add_apply, smul_apply, smul_eq_mul]
            gcongr <;> [exact min_le_right _ _; exact min_le_right _ _])
      have hρ_univ : ρ univ = ENNReal.ofReal (1 - |a - b|) := by
        simpa [ρ] using hmin_eq
      exact hρ_univ.symm.trans_le (Measure.le_iff'.mp hρ_le univ)
  rw [etvDist_eq_two_mul_univ_sub_inf_univ hmass, hμ1, hinf_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by
      have : |a - b| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      linarith),
    sub_sub_cancel]

/-- Sharpness witness for Dirac measures on `S = {0, 1} ⊆ ℝ`:
`TauCeti.wassersteinEDist 1 (Measure.dirac 0) (Measure.dirac 1) =
  Metric.ediam {0, 1} * (etvDist (Measure.dirac 0) (Measure.dirac 1) / 2) = 1`. -/
theorem wassersteinEDist_one_dirac_zero_one_eq_ediam_mul_etvDist :
    wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) =
      Metric.ediam ({0, 1} : Set ℝ) *
        (etvDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) / 2) ∧
      wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
  have hw : wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
    rw [wassersteinEDist_dirac_dirac one_ne_zero]
    simp [edist_dist]
  have htv : etvDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 2 := by
    have h := etvDist_twoPointConvex (a := 1) (b := 0) zero_le_one le_rfl le_rfl zero_le_one
    simpa using h
  refine ⟨?_, hw⟩
  rw [hw, Metric.ediam_pair, htv]
  simp [edist_dist, ENNReal.div_self]

/-- Real-valued sharpness witness for Dirac measures on `S = {0, 1} ⊆ ℝ`. -/
theorem wassersteinEDist_one_toReal_dirac_zero_one_eq_diam_mul_tvDist :
    (wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))).toReal =
      Metric.diam ({0, 1} : Set ℝ) *
        (tvDist (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) / 2) ∧
      (wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))).toReal = 1 := by
  obtain ⟨heq, hw⟩ := wassersteinEDist_one_dirac_zero_one_eq_ediam_mul_etvDist
  have htoReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ← Metric.diam, ENNReal.toReal_div, ENNReal.toReal_ofNat, ← tvDist]
    at htoReal
  exact ⟨htoReal, by rw [hw, ENNReal.toReal_one]⟩

/-- Sharpness witness for arbitrary two-point convex combinations
`a • δ_0 + (1 - a) • δ_1` and `b • δ_0 + (1 - b) • δ_1` on `S = {0, 1} ⊆ ℝ` for every
`p ∈ (0, ∞)`. -/
theorem wassersteinEDist_rpow_twoPointConvex_eq {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    let μ : Measure ℝ :=
      ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - a) • Measure.dirac 1
    let ν : Measure ℝ :=
      ENNReal.ofReal b • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - b) • Measure.dirac 1
    wassersteinEDist p μ ν ^ p.toReal =
      Metric.ediam ({0, 1} : Set ℝ) ^ p.toReal * (etvDist μ ν / 2) ∧
      etvDist μ ν = 2 * ENNReal.ofReal |a - b| := by
  intro μ ν
  have hμ1 : μ univ = 1 := twoPointConvex_univ ha0 ha1
  have hν1 : ν univ = 1 := twoPointConvex_univ hb0 hb1
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
  have heq := wassersteinEDist_rpow_eq_edist_mul_etvDist_of_two_point
    (continuous_edist.measurable) hp0 hp (hμ1.trans hν1.symm)
    (twoPointConvex_compl_pair a) (twoPointConvex_compl_pair b)
  rw [← Metric.ediam_pair] at heq
  exact ⟨heq, etvDist_twoPointConvex ha0 ha1 hb0 hb1⟩

/-- Real-valued `1`-Wasserstein sharpness witness for two-point convex combinations on
`S = {0, 1} ⊆ ℝ`. -/
theorem wassersteinEDist_one_toReal_twoPointConvex_eq {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let μ : Measure ℝ :=
      ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - a) • Measure.dirac 1
    let ν : Measure ℝ :=
      ENNReal.ofReal b • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - b) • Measure.dirac 1
    (wassersteinEDist 1 μ ν).toReal = Metric.diam ({0, 1} : Set ℝ) * (tvDist μ ν / 2) ∧
      tvDist μ ν / 2 = |a - b| := by
  intro μ ν
  obtain ⟨heq, htv⟩ := wassersteinEDist_rpow_twoPointConvex_eq ha0 ha1 hb0 hb1
    one_ne_zero ENNReal.one_ne_top
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at heq
  have htoReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ← Metric.diam, ENNReal.toReal_div, ENNReal.toReal_ofNat, ← tvDist]
    at htoReal
  have htv_real : tvDist μ ν / 2 = |a - b| := by
    have h := congrArg ENNReal.toReal htv
    rw [← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h
    linarith
  exact ⟨htoReal, htv_real⟩

end TwoPointSharpness

end MeasureTheory
