module

public import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Measurable
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Uniqueness

/-!
# General, Rectifiable, and Stationary Varifolds

Allard's theory of general, rectifiable, integral, and stationary `k`-varifolds on open domains `Ω`
of a finite-dimensional real inner product space `E`:

1. **General `k`-varifolds (`MeasureTheory.IsVarifoldOn`)**: measures on `E × (E →L[ℝ] E)`
   concentrated on `Ω ×ˢ projectionGrassmannian E k` and finite on `K ×ˢ projectionGrassmannian E k`
   for compact `K ⊆ Ω`, with cone closure, open localization, and local ball characterization.
2. **Spatial weight, volume ratios, and monotone density semicontinuity**: `varifoldWeight`,
   `varifoldVolumeRatio`, `varifoldRealVolumeRatio`, `varifoldLowerDensity`, and limit existence,
   finiteness, and upper semicontinuity under local volume-ratio monotonicity.
3. **Rectifiable and integral `k`-varifolds**: `IsApproximateTangentPlaneAt` (with positive upper
   `k`-density non-degeneracy), `IsRectifiableVarifoldOn`, `IsIntegralVarifoldOn`, the rectifiable
   weight identity, and singleton vanishing for `1 ≤ k`.
4. **First variation, stationarity, mean curvature, and witnesses**: `tangentialDivergence`,
   `varifoldFirstVariation` (integrability and `ℝ`-linearity on `IsC1CompactlySupportedOn`),
   `IsStationaryVarifoldOn`, `HasGeneralizedMeanCurvatureOn`, stationary integral flat `k`-planes
   (`flatPlaneVarifold`), and non-rectifiable, non-stationary Dirac varifolds (`1 ≤ k`).

## Main declarations

- `MeasureTheory.IsVarifoldOn`, `MeasureTheory.isVarifoldOn_iff_exists_ball_lt_top`
- `MeasureTheory.varifoldWeight`, `MeasureTheory.varifoldVolumeRatio`,
  `MeasureTheory.varifoldRealVolumeRatio`, `MeasureTheory.varifoldLowerDensity`
- `MeasureTheory.IsApproximateTangentPlaneAt`,
  `MeasureTheory.not_isApproximateTangentPlaneAt_of_measure_zero`,
  `MeasureTheory.exists_measurable_approximateTangentProjection`,
  `MeasureTheory.IsRectifiableVarifoldOn`, `MeasureTheory.IsIntegralVarifoldOn`
- `MeasureTheory.tangentialDivergence`, `MeasureTheory.varifoldFirstVariation`,
  `MeasureTheory.IsC1CompactlySupportedOn`, `MeasureTheory.IsStationaryVarifoldOn`,
  `MeasureTheory.HasGeneralizedMeanCurvatureOn`
- `MeasureTheory.flatPlaneVarifold`, `MeasureTheory.isIntegralVarifoldOn_flatPlaneVarifold`,
  `MeasureTheory.varifoldWeight_flatPlaneVarifold`, `MeasureTheory.isVarifoldOn_dirac`,
  `MeasureTheory.not_isRectifiableVarifoldOn_dirac`
-/

@[expose] public section

open Set Filter Metric Module Topology
open scoped InnerProductSpace ENNReal NNReal

namespace MeasureTheory

section GeneralVarifoldBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A measure `V` on `E × (E →L[ℝ] E)` is a `k`-varifold on `Ω ⊆ E` if `Ω` is open, `V` vanishes
outside `Ω ×ˢ projectionGrassmannian E k`, and `V (K ×ˢ projectionGrassmannian E k) < ⊤` for every
compact subset `K ⊆ Ω`. -/
def IsVarifoldOn (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) : Prop :=
  IsOpen Ω ∧ V (Ω ×ˢ projectionGrassmannian E k)ᶜ = 0 ∧
    ∀ K : Set E, IsCompact K → K ⊆ Ω → V (K ×ˢ projectionGrassmannian E k) < ⊤

variable {k : ℕ} {Ω : Set E} {V V₁ V₂ : Measure (E × (E →L[ℝ] E))}

/-- Definitional unfolding of `MeasureTheory.IsVarifoldOn`. -/
theorem isVarifoldOn_def (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) :
    IsVarifoldOn k Ω V = (IsOpen Ω ∧ V (Ω ×ˢ projectionGrassmannian E k)ᶜ = 0 ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω → V (K ×ˢ projectionGrassmannian E k) < ⊤) := rfl

/-- Characterization of `MeasureTheory.IsVarifoldOn` by openness, Grassmannian concentration, and
compact cylinder finiteness. -/
@[simp, grind =] theorem isVarifoldOn_iff :
    IsVarifoldOn k Ω V ↔ IsOpen Ω ∧ V (Ω ×ˢ projectionGrassmannian E k)ᶜ = 0 ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω → V (K ×ˢ projectionGrassmannian E k) < ⊤ := Iff.rfl

/-- Every `k`-varifold on `Ω` vanishes outside `univ ×ˢ projectionGrassmannian E k`. -/
theorem IsVarifoldOn.compl_univ_prod_eq_zero (hV : IsVarifoldOn k Ω V) :
    V (univ ×ˢ projectionGrassmannian E k)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (prod_mono (subset_univ Ω) Subset.rfl)) hV.2.1

/-- Compact Grassmannian cylinder finiteness for a `k`-varifold on `Ω`. -/
theorem IsVarifoldOn.measure_prod_lt_top (hV : IsVarifoldOn k Ω V) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : V (K ×ˢ projectionGrassmannian E k) < ⊤ := hV.2.2 K hK hKΩ

/-- For every compact `K ⊆ Ω`, the full cylinder `K ×ˢ univ` has finite `V`-measure. -/
theorem IsVarifoldOn.measure_prod_univ_lt_top (hV : IsVarifoldOn k Ω V) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : V (K ×ˢ univ) < ⊤ := by
  classical
  have hsub : K ×ˢ (univ : Set (E →L[ℝ] E)) ⊆
      (K ×ˢ projectionGrassmannian E k) ∪ (Ω ×ˢ projectionGrassmannian E k)ᶜ :=
    fun ⟨_, P⟩ ⟨hxK, _⟩ ↦
      if hP : P ∈ projectionGrassmannian E k then Or.inl ⟨hxK, hP⟩ else Or.inr fun h ↦ hP h.2
  refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) ?_
  rw [hV.2.1, add_zero]; exact hV.measure_prod_lt_top hK hKΩ

/-- Restricting a `k`-varifold on `Ω` to `Ω ×ˢ projectionGrassmannian E k` leaves it unchanged. -/
theorem IsVarifoldOn.restrict_domain_prod_eq_self (hV : IsVarifoldOn k Ω V) :
    V.restrict (Ω ×ˢ projectionGrassmannian E k) = V :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hV.2.1)

/-- Restricting a `k`-varifold on `Ω` to `univ ×ˢ projectionGrassmannian E k` is the identity. -/
theorem IsVarifoldOn.restrict_univ_prod_eq_self (hV : IsVarifoldOn k Ω V) :
    V.restrict (univ ×ˢ projectionGrassmannian E k) = V :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hV.compl_univ_prod_eq_zero)

/-- The zero measure is a `k`-varifold on any open set `Ω`. -/
theorem IsVarifoldOn.zero (hΩ : IsOpen Ω) :
    IsVarifoldOn k Ω (0 : Measure (E × (E →L[ℝ] E))) := ⟨hΩ, by simp, fun _ _ _ ↦ by simp⟩

/-- Sum closure of `k`-varifolds on `Ω`. -/
theorem IsVarifoldOn.add (h₁ : IsVarifoldOn k Ω V₁) (h₂ : IsVarifoldOn k Ω V₂) :
    IsVarifoldOn k Ω (V₁ + V₂) :=
  ⟨h₁.1, by simp [h₁.2.1, h₂.2.1], fun K hK hKΩ ↦ by
    simpa only [add_apply] using ENNReal.add_lt_top.mpr
      ⟨h₁.measure_prod_lt_top hK hKΩ, h₂.measure_prod_lt_top hK hKΩ⟩⟩

/-- Nonnegative scalar-multiple closure of `k`-varifolds on `Ω`. -/
theorem IsVarifoldOn.smul (hV : IsVarifoldOn k Ω V) (c : ℝ≥0) : IsVarifoldOn k Ω (c • V) :=
  ⟨hV.1, by simp [hV.2.1], fun K hK hKΩ ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hV.measure_prod_lt_top hK hKΩ)⟩

/-- Local ball characterization of `IsVarifoldOn` via open balls `ball x r ×ˢ univ` (`x ∈ Ω`). -/
theorem isVarifoldOn_iff_exists_ball_lt_top :
    IsVarifoldOn k Ω V ↔ IsOpen Ω ∧ V (Ω ×ˢ projectionGrassmannian E k)ᶜ = 0 ∧
      ∀ x ∈ Ω, ∃ r > 0, V (ball x r ×ˢ univ) < ⊤ := by
  refine ⟨fun hV ↦ ⟨hV.1, hV.2.1, fun x hx ↦ ?_⟩, fun ⟨hΩ, hcompl, hloc⟩ ↦ ⟨hΩ, hcompl, ?_⟩⟩
  · obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hV.1.mem_nhds hx)
    exact ⟨r, hr, lt_of_le_of_lt (measure_mono (prod_mono ball_subset_closedBall Subset.rfl))
      (hV.measure_prod_univ_lt_top (isCompact_closedBall x r) hrΩ)⟩
  · intro K hK hKΩ
    choose r hr_pos hr_fin using fun x : K ↦ hloc x.val (hKΩ x.property)
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (r x))
      (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
    have hsub : K ×ˢ projectionGrassmannian E k ⊆ ⋃ x ∈ s, ball x.val (r x) ×ˢ univ := by
      rintro ⟨y, _⟩ ⟨hyK, _⟩
      obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hs hyK)
      exact mem_iUnion₂.mpr ⟨x, hxs, hyx, trivial⟩
    exact lt_of_le_of_lt ((measure_mono hsub).trans (measure_biUnion_finset_le s _))
      (ENNReal.sum_lt_top.mpr fun x _ ↦ hr_fin x)

/-- Restricting a `k`-varifold on `Ω` to `Ω' ×ˢ univ` (`IsOpen Ω'`, `Ω' ⊆ Ω`) gives a `k`-varifold
on `Ω'`. -/
theorem IsVarifoldOn.restrict_open [BorelSpace E] {Ω' : Set E} (hV : IsVarifoldOn k Ω V)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) : IsVarifoldOn k Ω' (V.restrict (Ω' ×ˢ univ)) := by
  refine ⟨hΩ', ?_, fun K hK hKΩ' ↦ lt_of_le_of_lt (Measure.restrict_apply_le _ _)
    (hV.measure_prod_lt_top hK (hKΩ'.trans hsub))⟩
  rw [Measure.restrict_apply (hΩ'.measurableSet.prod measurableSet_projectionGrassmannian).compl]
  refine measure_mono_null ?_ hV.2.1
  rintro ⟨_, _⟩ ⟨hx, hΩ'P⟩ hΩP; exact hx ⟨hΩ'P.1, hΩP.2⟩
end GeneralVarifoldBasic

/-! ### Spatial Weight Measure, Volume Ratios, and Lower Density -/

section WeightDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Spatial weight measure `‖V‖ = Measure.map Prod.fst (V.restrict (univ ×ˢ Gr_k(E)))`. -/
noncomputable def varifoldWeight (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) : Measure E :=
  Measure.map Prod.fst (V.restrict (univ ×ˢ projectionGrassmannian E k))

/-- Open-ball volume ratio `Θ^k_V(x₀, r) = ‖V‖(B(x₀, r)) / (ω_k r^k)` in `ℝ≥0∞`. -/
noncomputable def varifoldVolumeRatio (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (x₀ : E)
    (r : ℝ) : ℝ≥0∞ :=
  varifoldWeight k V (ball x₀ r) /
    (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * ENNReal.ofReal (r ^ k))

/-- Real-valued open-ball volume ratio `(varifoldVolumeRatio k V x₀ r).toReal`. -/
noncomputable def varifoldRealVolumeRatio (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (x₀ : E)
    (r : ℝ) : ℝ := (varifoldVolumeRatio k V x₀ r).toReal

/-- Lower `k`-dimensional varifold density `Θ^k(‖V‖, x₀) = liminf_{r → 0⁺} Θ^k_V(x₀, r)`. -/
noncomputable def varifoldLowerDensity (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (x₀ : E) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ varifoldVolumeRatio k V x₀ r) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.varifoldWeight`. -/
theorem varifoldWeight_def (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) :
    varifoldWeight k V = Measure.map Prod.fst (V.restrict (univ ×ˢ projectionGrassmannian E k)) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.varifoldVolumeRatio`. -/
theorem varifoldVolumeRatio_def (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (x₀ : E) (r : ℝ) :
    varifoldVolumeRatio k V x₀ r = varifoldWeight k V (ball x₀ r) /
      (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * ENNReal.ofReal (r ^ k)) := rfl

/-- Definitional unfolding of `MeasureTheory.varifoldRealVolumeRatio`. -/
theorem varifoldRealVolumeRatio_def (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (x₀ : E) (r : ℝ) :
    varifoldRealVolumeRatio k V x₀ r = (varifoldVolumeRatio k V x₀ r).toReal := rfl

/-- Definitional unfolding of `MeasureTheory.varifoldLowerDensity`. -/
theorem varifoldLowerDensity_def (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) (x₀ : E) :
    varifoldLowerDensity k V x₀ = liminf (fun r : ℝ ↦ varifoldVolumeRatio k V x₀ r) (𝓝[>] 0) := rfl

/-- On any measurable set `s ⊆ E`, `varifoldWeight k V s = V (s ×ˢ projectionGrassmannian E k)`. -/
theorem varifoldWeight_apply {k : ℕ} (V : Measure (E × (E →L[ℝ] E))) {s : Set E}
    (hs : MeasurableSet s) : varifoldWeight k V s = V (s ×ˢ projectionGrassmannian E k) := by
  rw [varifoldWeight_def, Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_fst hs)]
  congr 1; ext ⟨_, _⟩; simp

/-- The spatial weight measure of the zero varifold is `0`. -/
@[simp] theorem varifoldWeight_zero (k : ℕ) :
    varifoldWeight k (0 : Measure (E × (E →L[ℝ] E))) = 0 := by simp [varifoldWeight_def]

/-- Additivity of the spatial weight measure `MeasureTheory.varifoldWeight`. -/
@[simp] theorem varifoldWeight_add (k : ℕ) (V₁ V₂ : Measure (E × (E →L[ℝ] E))) :
    varifoldWeight k (V₁ + V₂) = varifoldWeight k V₁ + varifoldWeight k V₂ := by
  ext s hs; simp [varifoldWeight_apply _ hs]

/-- Positive scalar homogeneity of the spatial weight measure `MeasureTheory.varifoldWeight`. -/
@[simp] theorem varifoldWeight_smul (k : ℕ) (c : ℝ≥0) (V : Measure (E × (E →L[ℝ] E))) :
    varifoldWeight k (c • V) = c • varifoldWeight k V := by
  ext s hs; simp [varifoldWeight_apply _ hs]

/-- When `V` concentrates on `univ ×ˢ projectionGrassmannian E k`, `varifoldWeight k V` equals
`Measure.map Prod.fst V`. -/
theorem varifoldWeight_eq_map_fst {k : ℕ} {V : Measure (E × (E →L[ℝ] E))}
    (hV : V (univ ×ˢ projectionGrassmannian E k)ᶜ = 0) :
    varifoldWeight k V = Measure.map Prod.fst V := by
  rw [varifoldWeight_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hV)]

/-- For a `k`-varifold `V` on `Ω`, `varifoldWeight k V = Measure.map Prod.fst V`. -/
theorem IsVarifoldOn.varifoldWeight_eq_map_fst {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) :
    varifoldWeight k V = Measure.map Prod.fst V :=
  MeasureTheory.varifoldWeight_eq_map_fst hV.compl_univ_prod_eq_zero

private lemma tendsto_nhdsGT_zero_iInf_of_monotoneOn {f : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (hmono : MonotoneOn f (Ioo 0 R)) :
    Tendsto f (𝓝[>] 0) (𝓝 (⨅ r : Ioo (0 : ℝ) R, f r)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact hb.trans_le (iInf_le (fun s : Ioo (0 : ℝ) R ↦ f s) ⟨r, hr⟩)
  · obtain ⟨⟨r₀, hr₀⟩, hfr₀⟩ := iInf_lt_iff.mp ha
    filter_upwards [Ioo_mem_nhdsGT hr₀.1] with r hr
    exact (hmono ⟨hr.1, hr.2.trans hr₀.2⟩ hr₀ hr.2.le).trans_lt hfr₀

/-- Under local monotonicity of `r ↦ varifoldVolumeRatio k V x r` on `(0, R)` whenever
`closedBall x R ⊆ U`, `lim_{r → 0⁺} varifoldVolumeRatio k V x r = varifoldLowerDensity k V x`. -/
theorem tendsto_varifoldVolumeRatio_of_monotoneOn {k : ℕ} {U : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hU : IsOpen U)
    (hmono : ∀ x ∈ U, ∀ R > 0, closedBall x R ⊆ U →
      MonotoneOn (varifoldVolumeRatio k V x) (Ioo 0 R))
    {x : E} (hx : x ∈ U) :
    Tendsto (varifoldVolumeRatio k V x) (𝓝[>] 0) (𝓝 (varifoldLowerDensity k V x)) := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have ht := tendsto_nhdsGT_zero_iInf_of_monotoneOn hR (hmono x hx R hR hRU)
  rwa [varifoldLowerDensity_def, ht.liminf_eq]

/-- Upper semicontinuity of `varifoldLowerDensity k V` on an open set `U` under local
volume-ratio monotonicity. -/
theorem upperSemicontinuousOn_varifoldLowerDensity_of_monotoneOn
    {k : ℕ} {U : Set E} {V : Measure (E × (E →L[ℝ] E))} (hU : IsOpen U)
    (hmono : ∀ x ∈ U, ∀ R > 0, closedBall x R ⊆ U →
      MonotoneOn (varifoldVolumeRatio k V x) (Ioo 0 R)) :
    UpperSemicontinuousOn (varifoldLowerDensity k V) U := by
  intro x₀ hx₀ c hc
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
  have hR2 : 0 < R / 2 := half_pos hR
  have hR2U : closedBall x₀ (R / 2) ⊆ U :=
    (closedBall_subset_closedBall (half_le_self hR.le)).trans hRU
  have ht₀ := tendsto_nhdsGT_zero_iInf_of_monotoneOn hR2 (hmono x₀ hx₀ (R / 2) hR2 hR2U)
  rw [varifoldLowerDensity_def, ht₀.liminf_eq] at hc
  obtain ⟨⟨r, hr⟩, hrc⟩ := iInf_lt_iff.mp hc
  have hr_pos : 0 < r := hr.1
  have hcont_scale : ContinuousAt
      (fun δ : ℝ ↦ ENNReal.ofReal ((r / (r - δ)) ^ k) * varifoldVolumeRatio k V x₀ r) 0 := by
    have hreal : ContinuousAt (fun δ : ℝ ↦ (r / (r - δ)) ^ k) 0 :=
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp [hr_pos.ne'])).pow k
    exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.comp hreal)
      (Or.inr (hrc.trans_le le_top).ne)
  have hscale0 :
      ENNReal.ofReal ((r / (r - (0 : ℝ))) ^ k) * varifoldVolumeRatio k V x₀ r < c := by
    simpa [div_self hr_pos.ne'] using hrc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp (hcont_scale (isOpen_Iio.mem_nhds hscale0))
  let δ : ℝ := min (δ₁ / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hr_pos)
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hδ_bound : ENNReal.ofReal ((r / (r - δ)) ^ k) * varifoldVolumeRatio k V x₀ r < c := by
    refine hδ₁ (mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x₀ (lt_min hδ_pos hR2))] with y hy
  have hyd : dist y x₀ < δ := (mem_ball.mp hy).trans_le (min_le_left _ _)
  have hyR2 : dist y x₀ < R / 2 := (mem_ball.mp hy).trans_le (min_le_right _ _)
  have hy_cb : closedBall y (R / 2) ⊆ U := Subset.trans
    (fun z hz ↦ mem_closedBall.mpr (by linarith [mem_closedBall.mp hz, dist_triangle z y x₀])) hRU
  have hty := tendsto_nhdsGT_zero_iInf_of_monotoneOn hR2
    (hmono y (hy_cb (mem_closedBall_self hR2.le)) (R / 2) hR2 hy_cb)
  have hrδ_pos : 0 < r - δ := by linarith
  have hle1 : varifoldLowerDensity k V y ≤ varifoldVolumeRatio k V y (r - δ) := by
    rw [varifoldLowerDensity_def, hty.liminf_eq]
    exact iInf_le (fun s : Ioo (0 : ℝ) (R / 2) ↦ varifoldVolumeRatio k V y s)
      ⟨r - δ, hrδ_pos, by linarith [hr.2]⟩
  have hball_sub : ball y (r - δ) ⊆ ball x₀ r :=
    fun z hz ↦ mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z y x₀])
  have hratio_le : varifoldVolumeRatio k V y (r - δ) ≤
      ENNReal.ofReal ((r / (r - δ)) ^ k) * varifoldVolumeRatio k V x₀ r := by
    let ω := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
    let a := ENNReal.ofReal ((r / (r - δ)) ^ k)
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpow_eq : ENNReal.ofReal (r ^ k) = a * ENNReal.ofReal ((r - δ) ^ k) := by
      dsimp only [a]
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_cancel₀ r hrδ_pos.ne']
    have hmul_div : a * varifoldVolumeRatio k V x₀ r =
        varifoldWeight k V (ball x₀ r) / (ω * ENNReal.ofReal ((r - δ) ^ k)) := by
      calc a * varifoldVolumeRatio k V x₀ r
          = (a * varifoldWeight k V (ball x₀ r)) / (a * (ω * ENNReal.ofReal ((r - δ) ^ k))) := by
            rw [varifoldVolumeRatio_def]
            change a * (varifoldWeight k V (ball x₀ r) / (ω * ENNReal.ofReal (r ^ k))) = _
            rw [hpow_eq, show ω * (a * ENNReal.ofReal ((r - δ) ^ k)) =
              a * (ω * ENNReal.ofReal ((r - δ) ^ k)) by ring, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop), div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop), ← mul_assoc]
        _ = varifoldWeight k V (ball x₀ r) / (ω * ENNReal.ofReal ((r - δ) ^ k)) :=
            ENNReal.mul_div_mul_left _ _ ha0 hatop
    rw [hmul_div, varifoldVolumeRatio_def]; gcongr
  exact (hle1.trans hratio_le).trans_lt hδ_bound
end WeightDefs

section WeightAndDensityBorel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every compact subset `K ⊆ Ω` has finite spatial weight measure `varifoldWeight k V K < ⊤`. -/
theorem IsVarifoldOn.varifoldWeight_lt_top_of_isCompact {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : varifoldWeight k V K < ⊤ := by
  rw [varifoldWeight_apply V hK.isClosed.measurableSet]
  exact hV.measure_prod_lt_top hK hKΩ

/-- The spatial weight measure of a global `k`-varifold on `univ` is locally finite. -/
theorem IsVarifoldOn.isLocallyFiniteMeasure_varifoldWeight {k : ℕ}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k univ V) :
    IsLocallyFiniteMeasure (varifoldWeight k V) :=
  ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    hV.varifoldWeight_lt_top_of_isCompact (isCompact_closedBall x 1) (subset_univ _)⟩⟩

/-- On any open ball `B(x₀, r)` with `0 < r` and `closedBall x₀ r ⊆ Ω`, `varifoldVolumeRatio` is
finite and recovered losslessly from `varifoldRealVolumeRatio`. -/
theorem IsVarifoldOn.varifoldVolumeRatio_lt_top {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall x₀ r ⊆ Ω) :
    varifoldVolumeRatio k V x₀ r < ⊤ ∧
      ENNReal.ofReal (varifoldRealVolumeRatio k V x₀ r) = varifoldVolumeRatio k V x₀ r := by
  have hnum : varifoldWeight k V (ball x₀ r) < ⊤ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (hV.varifoldWeight_lt_top_of_isCompact (isCompact_closedBall x₀ r) hsub)
  have hden0 : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * ENNReal.ofReal (r ^ k) ≠ 0 :=
    mul_ne_zero (measure_ball_pos volume _ one_pos).ne' (ENNReal.ofReal_pos.mpr (pow_pos hr k)).ne'
  have hlt : varifoldVolumeRatio k V x₀ r < ⊤ := ENNReal.div_lt_top hnum.ne hden0
  exact ⟨hlt, ENNReal.ofReal_toReal hlt.ne⟩

/-- Under local volume-ratio monotonicity on an open subset `U ⊆ Ω`, `varifoldLowerDensity k V x`
is finite at every `x ∈ U`. -/
theorem IsVarifoldOn.varifoldLowerDensity_lt_top_of_monotoneOn {k : ℕ} {Ω U : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hmono : ∀ x ∈ U, ∀ R > 0, closedBall x R ⊆ U →
      MonotoneOn (varifoldVolumeRatio k V x) (Ioo 0 R))
    {x : E} (hx : x ∈ U) : varifoldLowerDensity k V x < ⊤ := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have ht := tendsto_nhdsGT_zero_iInf_of_monotoneOn hR (hmono x hx R hR hRU)
  rw [varifoldLowerDensity_def, ht.liminf_eq]
  have hr2 : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  exact lt_of_le_of_lt
    (iInf_le (fun s : Ioo (0 : ℝ) R ↦ varifoldVolumeRatio k V x s) ⟨R / 2, hr2⟩)
    (hV.varifoldVolumeRatio_lt_top hr2.1
      ((closedBall_subset_closedBall hr2.2.le).trans (hRU.trans hUΩ))).1

/-- Real-valued upper semicontinuity of `x ↦ (varifoldLowerDensity k V x).toReal` on `U` under
local volume-ratio monotonicity. -/
theorem IsVarifoldOn.upperSemicontinuousOn_toReal_varifoldLowerDensity_of_monotoneOn
    {k : ℕ} {Ω U : Set E} {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hmono : ∀ x ∈ U, ∀ R > 0, closedBall x R ⊆ U →
      MonotoneOn (varifoldVolumeRatio k V x) (Ioo 0 R)) :
    UpperSemicontinuousOn (fun x ↦ (varifoldLowerDensity k V x).toReal) U := by
  intro x₀ hx₀ c hc
  have hfin₀ : varifoldLowerDensity k V x₀ < ⊤ :=
    hV.varifoldLowerDensity_lt_top_of_monotoneOn hU hUΩ hmono hx₀
  have hc_nn : 0 ≤ c := ENNReal.toReal_nonneg.trans hc.le
  have hlt_enn : varifoldLowerDensity k V x₀ < ENNReal.ofReal c :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfin₀.ne).mpr hc
  filter_upwards [upperSemicontinuousOn_varifoldLowerDensity_of_monotoneOn hU hmono
    x₀ hx₀ (ENNReal.ofReal c) hlt_enn, self_mem_nhdsWithin] with y hy hyU
  have hfiny : varifoldLowerDensity k V y < ⊤ :=
    hV.varifoldLowerDensity_lt_top_of_monotoneOn hU hUΩ hmono hyU
  exact ((ENNReal.toReal_lt_toReal hfiny.ne ENNReal.ofReal_ne_top).mpr hy).trans_eq
    (ENNReal.toReal_ofReal hc_nn)
end WeightAndDensityBorel

/-! ### Rectifiable and Integral Varifolds and the Weight Formula -/

private lemma euclideanHausdorffMeasure_singleton_eq_zero_of_one_le {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} (hk : 1 ≤ k) (x₀ : X) :
    μHE[k] ({x₀} : Set X) = 0 := by
  let g : EuclideanSpace ℝ (Fin k) → X := fun _ ↦ x₀
  have hg : LipschitzOnWith 0 g {0} := (LipschitzWith.const x₀).lipschitzOnWith.mono (subset_univ _)
  have himg : g '' ({0} : Set (EuclideanSpace ℝ (Fin k))) = {x₀} := by simp [g]
  have hle := hg.euclideanHausdorffMeasure_image_le k
  rwa [himg, ENNReal.coe_zero, zero_pow (by omega), zero_mul, nonpos_iff_eq_zero] at hle

section ApproximateTangent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subspace `P : Submodule ℝ E` is an approximate tangent `k`-plane of `M ⊆ E` at `x : E` if
`Module.finrank ℝ P = k`, the upper `k`-dimensional Euclidean Hausdorff density of `M` at `x` is
strictly positive, and the `μHE[k]`-density in `closedBall x r` of points of `M` outside every cone
`{z | infDist (z - x) P ≤ ε * dist z x}` (`ε > 0`) tends to `0` as `r → 0⁺`. -/
@[nolint unusedArguments]
def IsApproximateTangentPlaneAt [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (M : Set E) (x : E) (P : Submodule ℝ E) : Prop :=
  Module.finrank ℝ P = k ∧
    0 < limsup (fun r ↦ μHE[k] (M ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) ∧
    ∀ ε > (0 : ℝ), Tendsto (fun r ↦
      μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < infDist (z - x) (P : Set E)} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unfolding identity for `MeasureTheory.IsApproximateTangentPlaneAt`. -/
theorem isApproximateTangentPlaneAt_def (k : ℕ) (M : Set E) (x : E) (P : Submodule ℝ E) :
    IsApproximateTangentPlaneAt k M x P =
      (Module.finrank ℝ P = k ∧
        0 < limsup (fun r ↦ μHE[k] (M ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) ∧
        ∀ ε > (0 : ℝ), Tendsto (fun r ↦
          μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < infDist (z - x) (P : Set E)} /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)) := rfl

/-- Characterization of `MeasureTheory.IsApproximateTangentPlaneAt` by dimension, positive upper
`k`-density, and vanishing exterior cone density. -/
@[simp, grind =] theorem isApproximateTangentPlaneAt_iff {k : ℕ} {M : Set E} {x : E}
    {P : Submodule ℝ E} : IsApproximateTangentPlaneAt k M x P ↔
      Module.finrank ℝ P = k ∧
        0 < limsup (fun r ↦ μHE[k] (M ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) ∧
        ∀ ε > (0 : ℝ), Tendsto (fun r ↦
          μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < infDist (z - x) (P : Set E)} /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- A `μHE[k]`-null set admits no approximate tangent `k`-plane at any point. -/
theorem not_isApproximateTangentPlaneAt_of_measure_zero {k : ℕ} {M : Set E} {x : E}
    {P : Submodule ℝ E} (hM : μHE[k] M = 0) : ¬ IsApproximateTangentPlaneAt k M x P := by
  rintro ⟨_, hpos, _⟩
  have hzero (r : ℝ) : μHE[k] (M ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) = 0 := by
    rw [measure_mono_null inter_subset_left hM, ENNReal.zero_div]
  simp_rw [hzero, limsup_const] at hpos; exact lt_irrefl 0 hpos

/-- The empty set admits no approximate tangent `k`-plane at any point. -/
theorem not_isApproximateTangentPlaneAt_empty (k : ℕ) (x : E) (P : Submodule ℝ E) :
    ¬ IsApproximateTangentPlaneAt k (∅ : Set E) x P :=
  not_isApproximateTangentPlaneAt_of_measure_zero measure_empty

/-- For `1 ≤ k`, a singleton `{x₀}` admits no approximate tangent `k`-plane at any point. -/
theorem not_isApproximateTangentPlaneAt_singleton {k : ℕ} {x₀ x : E} {P : Submodule ℝ E}
    (hk : 1 ≤ k) : ¬ IsApproximateTangentPlaneAt k ({x₀} : Set E) x P :=
  not_isApproximateTangentPlaneAt_of_measure_zero
    (euclideanHausdorffMeasure_singleton_eq_zero_of_one_le hk x₀)

/-- Every `k`-dimensional subspace `W : Submodule ℝ E` is an approximate tangent `k`-plane of itself
at every `x ∈ W`. -/
theorem isApproximateTangentPlaneAt_submodule {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) {x : E} (hx : x ∈ W) :
    IsApproximateTangentPlaneAt k (W : Set E) x W := by
  refine ⟨hW, ?_, fun ε hε ↦ ?_⟩
  · let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
    let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
    let φ : EuclideanSpace ℝ (Fin k) → E := fun u ↦ x + Φ u
    have hφ : Isometry φ := (isometry_add_left x).comp Φ.isometry
    have himg (r : ℝ) : φ '' closedBall (0 : EuclideanSpace ℝ (Fin k)) r =
        (W : Set E) ∩ closedBall x r := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨W.add_mem hx (eW u).property, ?_⟩
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Φ.norm_map]
        exact mem_closedBall_zero_iff.mp hu
      · rintro ⟨hzW, hzB⟩
        refine ⟨eW.symm ⟨z - x, W.sub_mem hzW hx⟩, ?_, by simp [φ, Φ]⟩
        rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
        simpa [mem_closedBall, dist_eq_norm] using hzB
    have hev : (fun r ↦ μHE[k] ((W : Set E) ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [← himg r, hφ.euclideanHausdorffMeasure_image,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact ENNReal.div_self ((measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k)) hr).trans_le
        (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
    rw [(tendsto_const_nhds.congr' hev.symm).limsup_eq]; exact zero_lt_one
  · have hzero (r : ℝ) :
        μHE[k] {z ∈ (W : Set E) ∩ closedBall x r | ε * dist z x < infDist (z - x) (W : Set E)} /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) = 0 := by
      have hempty :
          {z ∈ (W : Set E) ∩ closedBall x r | ε * dist z x < infDist (z - x) (W : Set E)} = ∅ := by
        refine eq_empty_of_forall_notMem fun z ⟨hzW, hlt⟩ ↦ ?_
        rw [infDist_zero_of_mem (W.sub_mem hzW.1 hx)] at hlt
        exact (not_lt_of_ge (by positivity)) hlt
      rw [hempty, measure_empty, ENNReal.zero_div]
    simp_rw [hzero]; exact tendsto_const_nhds
end ApproximateTangent

section RectifiableVarifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bridge to `TauCeti.CountablyRectifiable.exists_measurable_approximate_tangent_projection` and
`TauCeti.CountablyRectifiable.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div`. -/
theorem exists_measurable_approximateTangentProjection {k : ℕ} {M : Set E}
    (hM : TauCeti.CountablyRectifiable k M) (hMm : NullMeasurableSet M μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] :
    ∃ Q : E → E →L[ℝ] E, Measurable Q ∧ ∀ᵐ x ∂μHE[k], x ∈ M →
      ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection := by
  obtain ⟨Q, hQm, hQ⟩ := hM.exists_measurable_approximate_tangent_projection hMm
  have hdens := hM.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hMm
  refine ⟨Q, hQm, ?_⟩
  filter_upwards [hQ, hdens] with x hx hd hxM
  obtain ⟨P, hdim, hproj, hcone⟩ := hx hxM
  exact ⟨P, ⟨hdim, by rw [(hd hxM).limsup_eq]; exact zero_lt_one,
    TauCeti.densityZeroOutsideCones_iff.mp hcone⟩, hproj⟩

/-- A `k`-varifold `V` on `Ω` is rectifiable on `Ω` if it arises as the `(id, Q)` pushforward of
`(μHE[k].restrict M).withDensity θ` for Borel countably `k`-rectifiable `M ⊆ Ω`, Borel locally
`μHE[k]`-integrable `θ` supported strictly on `M`, and Borel approximate tangent projection `Q`. -/
def IsRectifiableVarifoldOn (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) : Prop :=
  IsVarifoldOn k Ω V ∧ ∃ (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E),
    M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧
    Measurable θ ∧ LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ x ↔ x ∈ M) ∧
    Measurable Q ∧ (∀ᵐ x ∂μHE[k], x ∈ M →
      ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
    V = Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞))

/-- An integral `k`-varifold on `Ω` is a rectifiable `k`-varifold whose multiplicity `θ` takes
values in `ℕ` for `μHE[k]`-almost every `x ∈ M`. -/
def IsIntegralVarifoldOn (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) : Prop :=
  IsVarifoldOn k Ω V ∧ ∃ (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E),
    M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧
    Measurable θ ∧ LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ x ↔ x ∈ M) ∧
    (∀ᵐ x ∂μHE[k], x ∈ M → ∃ m : ℕ, θ x = m) ∧ Measurable Q ∧ (∀ᵐ x ∂μHE[k], x ∈ M →
      ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
    V = Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞))

/-- Definitional unfolding of `MeasureTheory.IsRectifiableVarifoldOn`. -/
theorem isRectifiableVarifoldOn_def (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) :
    IsRectifiableVarifoldOn k Ω V = (IsVarifoldOn k Ω V ∧
      ∃ (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E),
      M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧ Measurable θ ∧
      LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ x ↔ x ∈ M) ∧ Measurable Q ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ P, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
      V = Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞))) :=
  rfl

/-- Characterization of `MeasureTheory.IsRectifiableVarifoldOn` via a rectifiable carrier, density,
and approximate tangent projection. -/
@[grind =] theorem isRectifiableVarifoldOn_iff {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} : IsRectifiableVarifoldOn k Ω V ↔ IsVarifoldOn k Ω V ∧
      ∃ (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E),
      M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧ Measurable θ ∧
      LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ x ↔ x ∈ M) ∧ Measurable Q ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ P, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
      V = Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞)) :=
  Iff.rfl

/-- Definitional unfolding of `MeasureTheory.IsIntegralVarifoldOn`. -/
theorem isIntegralVarifoldOn_def (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) :
    IsIntegralVarifoldOn k Ω V = (IsVarifoldOn k Ω V ∧
      ∃ (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E),
      M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧ Measurable θ ∧
      LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ x ↔ x ∈ M) ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ m : ℕ, θ x = m) ∧ Measurable Q ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ P, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
      V = Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞))) :=
  rfl

/-- Characterization of `MeasureTheory.IsIntegralVarifoldOn` via rectifiable data with `ℕ`-valued
multiplicity `μHE[k]`-a.e. on `M`. -/
@[grind =] theorem isIntegralVarifoldOn_iff {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} : IsIntegralVarifoldOn k Ω V ↔ IsVarifoldOn k Ω V ∧
      ∃ (M : Set E) (θ : E → ℝ≥0) (Q : E → E →L[ℝ] E),
      M ⊆ Ω ∧ MeasurableSet M ∧ TauCeti.CountablyRectifiable k M ∧ Measurable θ ∧
      LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k] ∧ (∀ x, 0 < θ x ↔ x ∈ M) ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ m : ℕ, θ x = m) ∧ Measurable Q ∧
      (∀ᵐ x ∂μHE[k], x ∈ M → ∃ P, IsApproximateTangentPlaneAt k M x P ∧ Q x = P.starProjection) ∧
      V = Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞)) :=
  Iff.rfl

/-- Every integral `k`-varifold on `Ω` is a rectifiable `k`-varifold on `Ω`. -/
theorem IsIntegralVarifoldOn.isRectifiableVarifoldOn {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsIntegralVarifoldOn k Ω V) :
    IsRectifiableVarifoldOn k Ω V := by
  obtain ⟨hvar, M, θ, Q, hMΩ, hMm, hMr, hθm, hθloc, hθpos, _, hQm, hQtan, hVeq⟩ := hV
  exact ⟨hvar, M, θ, Q, hMΩ, hMm, hMr, hθm, hθloc, hθpos, hQm, hQtan, hVeq⟩

/-- Every rectifiable `k`-varifold on `Ω` is a `k`-varifold on `Ω`. -/
theorem IsRectifiableVarifoldOn.isVarifoldOn {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsRectifiableVarifoldOn k Ω V) :
    IsVarifoldOn k Ω V := hV.1

/-- Constructing a `k`-varifold from rectifiable data `(M, θ, Q)` automatically satisfies
`IsVarifoldOn`. -/
theorem isVarifoldOn_map_withDensity_of_witness {k : ℕ} {Ω M : Set E} {θ : E → ℝ≥0}
    {Q : E → E →L[ℝ] E} (hΩ : IsOpen Ω) (hMΩ : M ⊆ Ω) (hMm : MeasurableSet M)
    (hθloc : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) Ω μHE[k])
    (hQm : Measurable Q) (hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k) :
    IsVarifoldOn k Ω
      (Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞))) := by
  let μ : Measure E := (μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞)
  have hgraph_m : Measurable fun x : E ↦ (x, Q x) := measurable_id.prodMk hQm
  have hae_M : ∀ᵐ x ∂(μHE[k].restrict M), (x, Q x) ∈ Ω ×ˢ projectionGrassmannian E k := by
    rw [ae_restrict_iff' hMm]; filter_upwards [hQ_gr] with x hx hxM using ⟨hMΩ hxM, hx hxM⟩
  have hae_μ : ∀ᵐ x ∂μ, (x, Q x) ∈ Ω ×ˢ projectionGrassmannian E k :=
    withDensity_absolutelyContinuous _ _ hae_M
  refine ⟨hΩ, ?_, fun K hK hKΩ ↦ ?_⟩
  · rw [Measure.map_apply hgraph_m
      (hΩ.measurableSet.prod measurableSet_projectionGrassmannian).compl]
    exact ae_iff.mp hae_μ
  · rw [Measure.map_apply hgraph_m
      (hK.isClosed.measurableSet.prod measurableSet_projectionGrassmannian)]
    refine lt_of_le_of_lt (measure_mono fun _ hx ↦ hx.1) ?_
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    have hmono : ∫⁻ x in K, (θ x : ℝ≥0∞) ∂μHE[k].restrict M ≤
        ∫⁻ x in K, ‖(θ x : ℝ)‖ₑ ∂μHE[k] :=
      (lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl).trans
        (setLIntegral_mono' hK.isClosed.measurableSet fun x _ ↦ by simp)
    exact lt_of_le_of_lt hmono (hθloc.integrableOn_compact_subset hKΩ hK).2

/-- Rectifiable weight formula: pushing forward `μ = (μHE[k].restrict M).withDensity θ` along
`x ↦ (x, Q x)` with `Q x ∈ projectionGrassmannian E k` `μHE[k]`-a.e. on `M` gives `‖V‖ = μ`. -/
theorem varifoldWeight_map_withDensity_eq {k : ℕ} {M : Set E} {θ : E → ℝ≥0}
    {Q : E → E →L[ℝ] E} (hMm : MeasurableSet M) (hQm : Measurable Q)
    (hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k) :
    varifoldWeight k
        (Measure.map (fun x ↦ (x, Q x)) ((μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞))) =
      (μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞) := by
  let μ : Measure E := (μHE[k].restrict M).withDensity fun x ↦ (θ x : ℝ≥0∞)
  have hgraph_m : Measurable fun x : E ↦ (x, Q x) := measurable_id.prodMk hQm
  have hae_μ : ∀ᵐ x ∂μ, Q x ∈ projectionGrassmannian E k :=
    withDensity_absolutelyContinuous _ _ ((ae_restrict_iff' hMm).mpr hQ_gr)
  ext s hs
  rw [varifoldWeight_apply _ hs,
    Measure.map_apply hgraph_m (hs.prod measurableSet_projectionGrassmannian)]
  let G : Set E := {x | Q x ∈ projectionGrassmannian E k}
  change μ (s ∩ G) = μ s
  have hdiff : μ (s \ G) = 0 := measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hae_μ)
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc μ s = μ (s ∩ G ∪ s \ G) := by rw [inter_union_sdiff]
    _ ≤ μ (s ∩ G) + μ (s \ G) := measure_union_le _ _
    _ = μ (s ∩ G) := by rw [hdiff, add_zero]

/-- Every rectifiable `k`-varifold on `Ω` has countably `k`-rectifiable spatial weight measure. -/
theorem IsRectifiableVarifoldOn.isRectifiableMeasure_varifoldWeight {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsRectifiableVarifoldOn k Ω V) :
    IsRectifiableMeasure k (varifoldWeight k V) := by
  obtain ⟨_, M, θ, Q, _, hMm, hMr, _, _, _, hQm, hQtan, rfl⟩ := hV
  have hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ projectionGrassmannian E k := by
    filter_upwards [hQtan] with x hx hxM
    obtain ⟨P, hP, hQP⟩ := hx hxM
    exact hQP ▸ starProjection_mem_projectionGrassmannian_iff.mpr hP.1
  rw [varifoldWeight_map_withDensity_eq hMm hQm hQ_gr]
  exact (isRectifiableMeasure_restrict_euclideanHausdorffMeasure_of_measurableSet hMm hMr)
    |>.absolutelyContinuous (withDensity_absolutelyContinuous _ _)

/-- Atom-freeness of rectifiable `k`-varifolds for `1 ≤ k`: `varifoldWeight k V {x₀} = 0`. -/
theorem IsRectifiableVarifoldOn.varifoldWeight_singleton_eq_zero {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsRectifiableVarifoldOn k Ω V) (hk : 1 ≤ k)
    (x₀ : E) : varifoldWeight k V {x₀} = 0 :=
  hV.isRectifiableMeasure_varifoldWeight.1
    (euclideanHausdorffMeasure_singleton_eq_zero_of_one_le hk x₀)
end RectifiableVarifold

/-! ### Tangential Divergence, First Variation, Stationarity, and Mean Curvature -/

section C1CompactSupportDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `X : E → E` belongs to `C^1_c(Ω; E)` if `X` is `C^1` with compact `tsupport X ⊆ Ω`. -/
def IsC1CompactlySupportedOn (Ω : Set E) (X : E → E) : Prop :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ Ω

/-- Definitional unfolding of `MeasureTheory.IsC1CompactlySupportedOn`. -/
theorem isC1CompactlySupportedOn_def (Ω : Set E) (X : E → E) :
    IsC1CompactlySupportedOn Ω X = (ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ Ω) := rfl

/-- Characterization of `MeasureTheory.IsC1CompactlySupportedOn` by `C^1` regularity, compact
support, and `tsupport X ⊆ Ω`. -/
@[simp, grind =] theorem isC1CompactlySupportedOn_iff {Ω : Set E} {X : E → E} :
    IsC1CompactlySupportedOn Ω X ↔ ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ Ω :=
  Iff.rfl

/-- Sum closure of `IsC1CompactlySupportedOn Ω`. -/
theorem IsC1CompactlySupportedOn.add {Ω : Set E} {X Y : E → E}
    (hX : IsC1CompactlySupportedOn Ω X) (hY : IsC1CompactlySupportedOn Ω Y) :
    IsC1CompactlySupportedOn Ω (X + Y) :=
  ⟨hX.1.add hY.1, hX.2.1.add hY.2.1, (tsupport_add X Y).trans (union_subset hX.2.2 hY.2.2)⟩

/-- Scalar-multiple closure of `IsC1CompactlySupportedOn Ω`. -/
theorem IsC1CompactlySupportedOn.smul {Ω : Set E} {X : E → E}
    (hX : IsC1CompactlySupportedOn Ω X) (c : ℝ) : IsC1CompactlySupportedOn Ω (c • X) :=
  ⟨contDiff_const.smul hX.1, hX.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) X).trans hX.2.2⟩
end C1CompactSupportDefs

section TangentialDivergenceDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangential divergence `div_P X(x) = tr (P ∘ DX(x))` of `X : E → E` along `P` at `x`. -/
@[nolint unusedArguments]
noncomputable def tangentialDivergence [FiniteDimensional ℝ E] (P : E →L[ℝ] E) (X : E → E)
    (x : E) : ℝ :=
  LinearMap.trace ℝ E (P.comp (fderiv ℝ X x)).toLinearMap

variable [FiniteDimensional ℝ E]

/-- Definitional unfolding of `MeasureTheory.tangentialDivergence`. -/
theorem tangentialDivergence_def (P : E →L[ℝ] E) (X : E → E) (x : E) :
    tangentialDivergence P X x = LinearMap.trace ℝ E (P.comp (fderiv ℝ X x)).toLinearMap := rfl

/-- Tangential divergence along the zero endomorphism vanishes. -/
@[simp] theorem tangentialDivergence_zero_left (X : E → E) (x : E) :
    tangentialDivergence (0 : E →L[ℝ] E) X x = 0 := by simp [tangentialDivergence_def]

/-- Tangential divergence of the zero vector field vanishes. -/
@[simp] theorem tangentialDivergence_zero_right (P : E →L[ℝ] E) (x : E) :
    tangentialDivergence P (0 : E → E) x = 0 := by simp [tangentialDivergence_def]

/-- Continuity of `(x, P) ↦ tangentialDivergence P X x` for `C^1` vector fields `X`. -/
theorem continuous_tangentialDivergence {X : E → E} (hX : ContDiff ℝ 1 X) :
    Continuous fun p : E × (E →L[ℝ] E) ↦ tangentialDivergence p.2 X p.1 := by
  let trL : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  exact trL.continuous_of_finiteDimensional.comp
    (continuous_snd.mul ((hX.continuous_fderiv one_ne_zero).comp continuous_fst))
end TangentialDivergenceDefs

section FirstVariationDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The first variation `δV(X) = ∫_{(x, P)} div_P X(x) dV(x, P)` of `V` along `X : E → E`. -/
noncomputable def varifoldFirstVariation (V : Measure (E × (E →L[ℝ] E))) (X : E → E) : ℝ :=
  ∫ p, tangentialDivergence p.2 X p.1 ∂V

/-- Definitional unfolding of `MeasureTheory.varifoldFirstVariation`. -/
theorem varifoldFirstVariation_def (V : Measure (E × (E →L[ℝ] E))) (X : E → E) :
    varifoldFirstVariation V X = ∫ p, tangentialDivergence p.2 X p.1 ∂V := rfl

/-- The first variation of any varifold along the zero vector field vanishes. -/
@[simp] theorem varifoldFirstVariation_zero (V : Measure (E × (E →L[ℝ] E))) :
    varifoldFirstVariation V (0 : E → E) = 0 := by simp [varifoldFirstVariation_def]

/-- A `k`-varifold `V` on `Ω` is stationary on `Ω` if `varifoldFirstVariation V X = 0` for all
`X ∈ C^1_c(Ω; E)`. -/
def IsStationaryVarifoldOn (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) : Prop :=
  IsVarifoldOn k Ω V ∧
    ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X → varifoldFirstVariation V X = 0

/-- A `k`-varifold `V` on `Ω` has generalized mean curvature `H : E → E` on `Ω` if for every
`X ∈ C^1_c(Ω; E)`, `x ↦ ⟪H x, X x⟫_ℝ` is `‖V‖`-integrable and
`varifoldFirstVariation V X = -∫ x, ⟪H x, X x⟫_ℝ ∂(varifoldWeight k V)`. -/
def HasGeneralizedMeanCurvatureOn (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E)))
    (H : E → E) : Prop :=
  IsVarifoldOn k Ω V ∧ ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X →
    Integrable (fun x ↦ ⟪H x, X x⟫_ℝ) (varifoldWeight k V) ∧
      varifoldFirstVariation V X = -∫ x, ⟪H x, X x⟫_ℝ ∂varifoldWeight k V

/-- Definitional unfolding of `MeasureTheory.IsStationaryVarifoldOn`. -/
theorem isStationaryVarifoldOn_def (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E))) :
    IsStationaryVarifoldOn k Ω V = (IsVarifoldOn k Ω V ∧
      ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X → varifoldFirstVariation V X = 0) := rfl

/-- Characterization of `MeasureTheory.IsStationaryVarifoldOn` by vanishing first variation on
`C^1_c(Ω; E)`. -/
@[grind =] theorem isStationaryVarifoldOn_iff {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} : IsStationaryVarifoldOn k Ω V ↔ IsVarifoldOn k Ω V ∧
      ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X → varifoldFirstVariation V X = 0 := Iff.rfl

/-- Definitional unfolding of `MeasureTheory.HasGeneralizedMeanCurvatureOn`. -/
theorem hasGeneralizedMeanCurvatureOn_def (k : ℕ) (Ω : Set E) (V : Measure (E × (E →L[ℝ] E)))
    (H : E → E) : HasGeneralizedMeanCurvatureOn k Ω V H = (IsVarifoldOn k Ω V ∧
      ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X →
        Integrable (fun x ↦ ⟪H x, X x⟫_ℝ) (varifoldWeight k V) ∧
          varifoldFirstVariation V X = -∫ x, ⟪H x, X x⟫_ℝ ∂varifoldWeight k V) := rfl

/-- Characterization of `MeasureTheory.HasGeneralizedMeanCurvatureOn` by integrability and the
first-variation mean-curvature identity on `C^1_c(Ω; E)`. -/
@[grind =] theorem hasGeneralizedMeanCurvatureOn_iff {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} {H : E → E} :
    HasGeneralizedMeanCurvatureOn k Ω V H ↔ IsVarifoldOn k Ω V ∧
      ∀ ⦃X : E → E⦄, IsC1CompactlySupportedOn Ω X →
        Integrable (fun x ↦ ⟪H x, X x⟫_ℝ) (varifoldWeight k V) ∧
          varifoldFirstVariation V X = -∫ x, ⟪H x, X x⟫_ℝ ∂varifoldWeight k V := Iff.rfl

/-- Zero generalized mean curvature on `Ω` is equivalent to stationarity on `Ω`. -/
theorem hasGeneralizedMeanCurvatureOn_zero_iff {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} :
    HasGeneralizedMeanCurvatureOn k Ω V 0 ↔ IsStationaryVarifoldOn k Ω V := by
  simp [hasGeneralizedMeanCurvatureOn_iff, isStationaryVarifoldOn_iff]
end FirstVariationDefs

section FirstVariationSmul
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Scalar homogeneity of `varifoldFirstVariation V` along differentiable vector fields. -/
theorem varifoldFirstVariation_smul (V : Measure (E × (E →L[ℝ] E))) (c : ℝ) {X : E → E}
    (hX : Differentiable ℝ X) :
    varifoldFirstVariation V (c • X) = c * varifoldFirstVariation V X := by
  have hpt (p : E × (E →L[ℝ] E)) :
      tangentialDivergence p.2 (c • X) p.1 = c * tangentialDivergence p.2 X p.1 := by
    simp [tangentialDivergence_def, fderiv_const_smul (hX p.1)]
  rw [varifoldFirstVariation_def, varifoldFirstVariation_def]
  simp_rw [hpt]; exact integral_const_mul c _
end FirstVariationSmul

section FirstVariationBorel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `(x, P) ↦ tangentialDivergence P X x` against any `k`-varifold `V` on `Ω` for
`X ∈ C^1_c(Ω; E)`. -/
theorem IsVarifoldOn.integrable_tangentialDivergence {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) {X : E → E}
    (hX : IsC1CompactlySupportedOn Ω X) :
    Integrable (fun p ↦ tangentialDivergence p.2 X p.1) V := by
  rw [← hV.restrict_univ_prod_eq_self]
  let μ := V.restrict (univ ×ˢ projectionGrassmannian E k)
  let S : Set (E × (E →L[ℝ] E)) := tsupport X ×ˢ projectionGrassmannian E k
  have hS_comp : IsCompact S := hX.2.1.isCompact.prod isCompact_projectionGrassmannian
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  have hS_fin : μ S < ⊤ := lt_of_le_of_lt (Measure.restrict_apply_le _ _)
    (hV.measure_prod_lt_top hX.2.1.isCompact hX.2.2)
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn
    (continuous_tangentialDivergence hX.1).continuousOn
  have hdom : Integrable (S.indicator fun _ ↦ max C (0 : ℝ)) μ :=
    (integrableOn_const hS_fin.ne).integrable_indicator hS_meas
  refine hdom.mono' (continuous_tangentialDivergence hX.1).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_projectionGrassmannian)]
    with p hp
  by_cases hxp : p.1 ∈ tsupport X
  · have hpS : p ∈ S := ⟨hxp, hp.2⟩
    rw [indicator_of_mem hpS]; exact (hC p hpS).trans (le_max_left C 0)
  · have hpS : p ∉ S := fun hS ↦ hxp hS.1
    rw [indicator_of_notMem hpS]; simp [tangentialDivergence_def, fderiv_of_notMem_tsupport ℝ hxp]

/-- Additivity of `varifoldFirstVariation V` on `C^1_c(Ω; E)`. -/
theorem IsVarifoldOn.varifoldFirstVariation_add {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) {X Y : E → E}
    (hX : IsC1CompactlySupportedOn Ω X) (hY : IsC1CompactlySupportedOn Ω Y) :
    varifoldFirstVariation V (X + Y) =
      varifoldFirstVariation V X + varifoldFirstVariation V Y := by
  have hpt (p : E × (E →L[ℝ] E)) : tangentialDivergence p.2 (X + Y) p.1 =
      tangentialDivergence p.2 X p.1 + tangentialDivergence p.2 Y p.1 := by
    have hdX : DifferentiableAt ℝ X p.1 := hX.1.differentiable one_ne_zero p.1
    have hdY : DifferentiableAt ℝ Y p.1 := hY.1.differentiable one_ne_zero p.1
    simp [tangentialDivergence_def, fderiv_add hdX hdY, ContinuousLinearMap.comp_add]
  rw [varifoldFirstVariation_def, varifoldFirstVariation_def, varifoldFirstVariation_def]
  simp_rw [hpt]
  exact integral_add (hV.integrable_tangentialDivergence hX) (hV.integrable_tangentialDivergence hY)
end FirstVariationBorel

/-! ### Stationary Flat `k`-Plane Varifolds versus Point-Mass Dirac Varifolds -/

section CanonicalWitnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Flat `k`-plane varifold `Measure.map (fun x ↦ (x, W.starProjection)) (μHE[k].restrict W)`. -/
noncomputable def flatPlaneVarifold (k : ℕ) (W : Submodule ℝ E) : Measure (E × (E →L[ℝ] E)) :=
  Measure.map (fun x ↦ (x, W.starProjection)) (μHE[k].restrict (W : Set E))

/-- Definitional unfolding of `MeasureTheory.flatPlaneVarifold`. -/
theorem flatPlaneVarifold_def (k : ℕ) (W : Submodule ℝ E) :
    flatPlaneVarifold k W =
      Measure.map (fun x ↦ (x, W.starProjection)) (μHE[k].restrict (W : Set E)) := rfl

private lemma euclideanHausdorffMeasure_restrict_submodule_eq_map {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) :
    ∃ Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E, range Φ = (W : Set E) ∧
      μHE[k].restrict (W : Set E) =
        Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
  have hrange : range Φ = (W : Set E) := Set.ext fun x ↦
    ⟨by rintro ⟨u, rfl⟩; exact (eW u).property, fun hx ↦ ⟨eW.symm ⟨x, hx⟩, by simp [Φ]⟩⟩
  refine ⟨Φ, hrange, ?_⟩
  rw [← hrange, ← Φ.isometry.map_euclideanHausdorffMeasure,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- For every `k`-dimensional linear subspace `W`, `flatPlaneVarifold k W` is an integral
`k`-varifold on `univ`. -/
theorem isIntegralVarifoldOn_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) :
    IsIntegralVarifoldOn k univ (flatPlaneVarifold k W) := by
  obtain ⟨Φ, hrange, hmeas_W⟩ := euclideanHausdorffMeasure_restrict_submodule_eq_map W hW
  have hWm : MeasurableSet (W : Set E) := W.isClosed_of_finiteDimensional.measurableSet
  have hWr : TauCeti.CountablyRectifiable k (W : Set E) := by
    rw [← hrange, ← image_univ]
    exact (TauCeti.CountablyRectifiable.isometry_image_iff Φ.isometry).mpr (.euclidean univ)
  let θ : E → ℝ≥0 := (W : Set E).indicator 1
  have hθm : Measurable θ := measurable_const.indicator hWm
  have hθpos (x : E) : 0 < θ x ↔ x ∈ (W : Set E) := by
    by_cases hx : x ∈ (W : Set E) <;> simp [θ, hx]
  have hθloc : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) univ μHE[k] := fun x _ ↦ by
    refine ⟨closedBall x 1, nhdsWithin_le_nhds (closedBall_mem_nhds x one_pos),
      (NNReal.continuous_coe.measurable.comp hθm).aestronglyMeasurable, ?_⟩
    have hpt : (fun y : E ↦ ‖(θ y : ℝ)‖ₑ) = (W : Set E).indicator 1 := by
      ext y; by_cases hy : y ∈ (W : Set E) <;> simp [θ, hy]
    rw [hasFiniteIntegral_iff_eNorm]
    change ∫⁻ y in closedBall x 1, ‖(θ y : ℝ)‖ₑ ∂μHE[k] < ⊤
    rw [hpt, lintegral_indicator_one hWm, Measure.restrict_apply hWm, inter_comm,
      ← Measure.restrict_apply measurableSet_closedBall, hmeas_W,
      Measure.map_apply Φ.continuous.measurable measurableSet_closedBall]
    obtain ⟨R, hR⟩ := (isCompact_closedBall x 1).isBounded.subset_closedBall 0
    refine lt_of_le_of_lt
      (measure_mono (t := closedBall (0 : EuclideanSpace ℝ (Fin k)) R) fun u hu ↦ ?_)
      measure_closedBall_lt_top
    rw [mem_closedBall_zero_iff, ← Φ.norm_map, ← mem_closedBall_zero_iff]; exact hR hu
  have hae_one : (fun x ↦ (θ x : ℝ≥0∞)) =ᵐ[μHE[k].restrict (W : Set E)] 1 :=
    (ae_restrict_iff' hWm).mpr (Eventually.of_forall fun x hx ↦ by simp [θ, hx])
  have hdens : ((μHE[k].restrict (W : Set E)).withDensity fun x ↦ (θ x : ℝ≥0∞)) =
      μHE[k].restrict (W : Set E) := by rw [withDensity_congr_ae hae_one, withDensity_one]
  let Q : E → E →L[ℝ] E := fun _ ↦ W.starProjection
  have hQ_gr : ∀ᵐ x ∂μHE[k], x ∈ (W : Set E) → Q x ∈ projectionGrassmannian E k :=
    Eventually.of_forall fun _ _ ↦ starProjection_mem_projectionGrassmannian_iff.mpr hW
  have hvar : IsVarifoldOn k univ (flatPlaneVarifold k W) := by
    rw [flatPlaneVarifold_def, ← hdens]
    exact isVarifoldOn_map_withDensity_of_witness isOpen_univ (subset_univ _) hWm hθloc
      measurable_const hQ_gr
  refine ⟨hvar, (W : Set E), θ, Q, subset_univ _, hWm, hWr, hθm, hθloc, hθpos,
    Eventually.of_forall fun x hx ↦ ⟨1, by simp [θ, hx]⟩, measurable_const,
    Eventually.of_forall fun x hx ↦ ⟨W, isApproximateTangentPlaneAt_submodule W hW hx, rfl⟩, ?_⟩
  rw [flatPlaneVarifold_def, hdens]

/-- Every flat `k`-plane varifold `flatPlaneVarifold k W` (`Module.finrank ℝ W = k`) is rectifiable
on `univ`. -/
theorem isRectifiableVarifoldOn_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) : IsRectifiableVarifoldOn k univ (flatPlaneVarifold k W) :=
  (isIntegralVarifoldOn_flatPlaneVarifold W hW).isRectifiableVarifoldOn

/-- Spatial weight of `flatPlaneVarifold k W` (`Module.finrank ℝ W = k`) is `μHE[k].restrict W`. -/
@[simp] theorem varifoldWeight_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) :
    varifoldWeight k (flatPlaneVarifold k W) = μHE[k].restrict (W : Set E) := by
  have hWm : MeasurableSet (W : Set E) := W.isClosed_of_finiteDimensional.measurableSet
  have h1 : μHE[k].restrict (W : Set E) =
      (μHE[k].restrict (W : Set E)).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞) := by simp
  rw [flatPlaneVarifold_def, h1, varifoldWeight_map_withDensity_eq hWm measurable_const
    (Eventually.of_forall fun _ _ ↦ starProjection_mem_projectionGrassmannian_iff.mpr hW), ← h1]

/-- For `x₀ ∈ Ω` (`IsOpen Ω`) and `P₀ ∈ projectionGrassmannian E k`, `Measure.dirac (x₀, P₀)` is a
`k`-varifold on `Ω` with spatial weight `Measure.dirac x₀`. -/
theorem isVarifoldOn_dirac {k : ℕ} {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    IsVarifoldOn k Ω (Measure.dirac (x₀, P₀)) ∧
      varifoldWeight k (Measure.dirac (x₀, P₀)) = Measure.dirac x₀ := by
  have hmeas_compl : MeasurableSet (Ω ×ˢ projectionGrassmannian E k)ᶜ :=
    (hΩ.measurableSet.prod measurableSet_projectionGrassmannian).compl
  have hcompl : (Measure.dirac (x₀, P₀)) (Ω ×ˢ projectionGrassmannian E k)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmeas_compl]; simp [hx₀, hP₀]
  have hvar : IsVarifoldOn k Ω (Measure.dirac (x₀, P₀)) := ⟨hΩ, hcompl, fun K hK _ ↦ by
    rw [Measure.dirac_apply' _
      (hK.isClosed.measurableSet.prod measurableSet_projectionGrassmannian)]
    exact lt_of_le_of_lt (indicator_le_self _ _ _) (by norm_num)⟩
  refine ⟨hvar, ?_⟩; ext s hs
  rw [varifoldWeight_apply _ hs,
    Measure.dirac_apply' _ (hs.prod measurableSet_projectionGrassmannian),
    Measure.dirac_apply' _ hs]
  by_cases hxs : x₀ ∈ s <;> simp [hxs, hP₀]

/-- Negative witness: for `1 ≤ k`, `x₀ ∈ Ω` (`IsOpen Ω`), and `P₀ ∈ projectionGrassmannian E k`,
`Measure.dirac (x₀, P₀)` is not rectifiable on `Ω`. -/
theorem not_isRectifiableVarifoldOn_dirac {k : ℕ} {Ω : Set E} (hk : 1 ≤ k) (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    ¬ IsRectifiableVarifoldOn k Ω (Measure.dirac (x₀, P₀)) := fun hrect ↦ by
  have h0 := hrect.varifoldWeight_singleton_eq_zero hk x₀
  rw [(isVarifoldOn_dirac hΩ hx₀ hP₀).2, Measure.dirac_apply_of_mem (mem_singleton x₀)] at h0
  exact one_ne_zero h0

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `Measure.dirac (0, id)` is not a `1`-varifold
on `univ`, since `id ∉ projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem not_isVarifoldOn_dirac_id_fin_two :
    ¬ IsVarifoldOn 1 (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (Measure.dirac (0, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  intro hV
  have hmeas : MeasurableSet
      ((univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
        projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
    (MeasurableSet.univ.prod measurableSet_projectionGrassmannian).compl
  have h0 := hV.2.1
  rw [Measure.dirac_apply' _ hmeas] at h0
  simp at h0

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the point-mass `1`-varifold
`Measure.dirac (0, planarHorizontalProj)` is not an integral `1`-varifold on `univ`. -/
theorem not_isIntegralVarifoldOn_dirac_fin_two :
    ¬ IsIntegralVarifoldOn 1 (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (Measure.dirac (0, planarHorizontalProj)) := fun h ↦
  not_isRectifiableVarifoldOn_dirac le_rfl isOpen_univ (mem_univ 0)
    planarHorizontalProj_mem_projectionGrassmannian h.isRectifiableVarifoldOn

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the constant unit vector field is `C^1` on
`univ` but fails `MeasureTheory.IsC1CompactlySupportedOn` because its support is unbounded. -/
theorem not_isC1CompactlySupportedOn_const_fin_two :
    ¬ IsC1CompactlySupportedOn (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  intro hX
  have hne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have hsupp : tsupport (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = univ := by
    rw [tsupport, Function.support_const hne, closure_univ]
  obtain ⟨R, hR⟩ := (hsupp ▸ hX.2.1.isCompact).isBounded.subset_closedBall 0
  have hmem := mem_closedBall_zero_iff.mp (hR (mem_univ ((max R 0 + 1) •
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
  simp at hmem
  linarith [le_max_left R 0]

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` for `MeasureTheory.IsStationaryVarifoldOn`
(see also `MeasureTheory.not_isStationaryVarifoldOn_dirac` in `VarifoldExcess` for a genuine
`1`-varifold counterexample). -/
theorem not_isStationaryVarifoldOn_dirac_id_fin_two :
    ¬ IsStationaryVarifoldOn 1 (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (Measure.dirac (0, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  fun h ↦ not_isVarifoldOn_dirac_id_fin_two h.1

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` for
`MeasureTheory.HasGeneralizedMeanCurvatureOn` (see also
`MeasureTheory.not_hasGeneralizedMeanCurvatureOn_dirac` in `VarifoldExcess` for a genuine
`1`-varifold counterexample). -/
theorem not_hasGeneralizedMeanCurvatureOn_dirac_id_fin_two
    (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ HasGeneralizedMeanCurvatureOn 1 (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (Measure.dirac (0, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) H :=
  fun h ↦ not_isVarifoldOn_dirac_id_fin_two h.1
end CanonicalWitnesses
end MeasureTheory

end
