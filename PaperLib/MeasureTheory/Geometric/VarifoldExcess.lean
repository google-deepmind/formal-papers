module

public import PaperLib.MeasureTheory.Geometric.Varifold

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Stationarity Witnesses and Allard's Caccioppoli Tilt-to-Height Excess

Stationarity witnesses and Allard's weighted and ball Caccioppoli tilt-to-height excess inequalities
for stationary `k`-varifolds on open domains `Ω` of a finite-dimensional real inner product space:

- **Stationarity vs. Dirac witnesses**: `isStationaryVarifoldOn_flatPlaneVarifold`,
  `not_hasGeneralizedMeanCurvatureOn_dirac`, `not_isStationaryVarifoldOn_dirac`.
- **Allard's tilt and height excess**: `varifoldTiltExcess`, `varifoldHeightExcess`,
  `IsVarifoldOn.integrableOn_tiltExcess`, `IsVarifoldOn.integrableOn_heightExcess`.
- **Weighted and ball Caccioppoli excess bounds**:
  `IsStationaryVarifoldOn.integral_sq_mul_hilbertSchmidtNormSq_le`,
  `IsStationaryVarifoldOn.varifoldTiltExcess_half_le_varifoldHeightExcess`.

## Main declarations

- `ContinuousLinearMap.continuous_hilbertSchmidtNormSq`
- `MeasureTheory.isStationaryVarifoldOn_flatPlaneVarifold`,
  `MeasureTheory.not_hasGeneralizedMeanCurvatureOn_dirac`,
  `MeasureTheory.not_isStationaryVarifoldOn_dirac`
- `MeasureTheory.varifoldTiltExcess`, `MeasureTheory.varifoldHeightExcess`,
  `MeasureTheory.IsVarifoldOn.integrableOn_tiltExcess`,
  `MeasureTheory.IsVarifoldOn.integrableOn_heightExcess`
- `MeasureTheory.IsStationaryVarifoldOn.integral_sq_mul_hilbertSchmidtNormSq_le`,
  `MeasureTheory.IsStationaryVarifoldOn.varifoldTiltExcess_half_le_varifoldHeightExcess`
- `MeasureTheory.planarHorizontalLine`, `MeasureTheory.planarHorizontalLine_caccioppoli_witness`

## References

* Otis Chodosh, Kyeongsu Choi, Christos Mantoulidis, Felix Schulze, *Mean curvature flow with
  generic low-entropy initial data*, arXiv:2102.11978 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Metric Module Topology
open scoped InnerProductSpace ENNReal NNReal

/-- Continuity of the squared Hilbert–Schmidt norm on `E →L[ℝ] E` in finite dimensions. -/
theorem ContinuousLinearMap.continuous_hilbertSchmidtNormSq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Continuous fun A : E →L[ℝ] E ↦ A.hilbertSchmidtNormSq := by
  simp_rw [ContinuousLinearMap.hilbertSchmidtNormSq_def]
  exact ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    |>.comp (ContinuousLinearMap.adjoint.continuous.mul continuous_id)

namespace MeasureTheory

section StationarityWitnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every `k`-dimensional linear subspace `W` defines a stationary `k`-varifold
`flatPlaneVarifold k W` on `univ`. -/
theorem isStationaryVarifoldOn_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) : IsStationaryVarifoldOn k univ (flatPlaneVarifold k W) := by
  refine isStationaryVarifoldOn_iff.mpr
    ⟨(isRectifiableVarifoldOn_flatPlaneVarifold W hW).isVarifoldOn, fun X hX ↦ ?_⟩
  rcases isC1CompactlySupportedOn_iff.mp hX with ⟨hX_c1, hX_supp, _⟩
  have hgm : Measurable fun x : E ↦ (x, W.starProjection) := measurable_id.prodMk measurable_const
  cases k with
  | zero =>
    have hP0 : W.starProjection = 0 := mem_singleton_iff.mp
      (projectionGrassmannian_zero (E := E) ▸ starProjection_mem_projectionGrassmannian_iff.mpr hW)
    rw [varifoldFirstVariation_def, flatPlaneVarifold_def,
      integral_map hgm.aemeasurable (continuous_tangentialDivergence hX_c1).aestronglyMeasurable]
    simp [hP0]
  | succ m =>
    let eW : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] W :=
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
    let Φ : EuclideanSpace ℝ (Fin (m + 1)) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
    have hrange : range Φ = (W : Set E) := Set.ext fun x ↦
      ⟨by rintro ⟨u, rfl⟩; exact (eW u).property, fun hx ↦ ⟨eW.symm ⟨x, hx⟩, by simp [Φ]⟩⟩
    have hmeas_W : μHE[m + 1].restrict (W : Set E) =
        Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) := by
      rw [← hrange, ← Φ.isometry.map_euclideanHausdorffMeasure,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    let L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E := Φ.toContinuousLinearMap
    let Ψ : (Fin (m + 1) → ℝ) →L[ℝ] E := A.comp L.symm.toContinuousLinearMap
    let π : E →L[ℝ] (Fin (m + 1) → ℝ) := L.toContinuousLinearMap.comp A.adjoint
    have hPW : W.starProjection = Ψ.comp π := by
      have hcomp : Ψ.comp π = A.comp A.adjoint := by ext v; simp [Ψ, π]
      rw [hcomp]; ext v
      have hmem : (A.comp A.adjoint) v ∈ W := by
        change Φ (A.adjoint v) ∈ (W : Set E); rw [← hrange]; exact mem_range_self _
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
      obtain ⟨u, rfl⟩ : w ∈ range Φ := hrange.symm ▸ show w ∈ (W : Set E) from hw
      change ⟪v - Φ (A.adjoint v), Φ u⟫_ℝ = 0
      have hadj : ⟪A.adjoint v, u⟫_ℝ = ⟪v, Φ u⟫_ℝ := A.adjoint_inner_left u v
      rw [inner_sub_left, Φ.inner_map_map, hadj, sub_self]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) =
        Measure.map L.symm (volume : Measure (Fin (m + 1) → ℝ)) :=
      (PiLp.volume_preserving_toLp (Fin (m + 1))).map_eq.symm
    have hmap_W : μHE[m + 1].restrict (W : Set E) =
        Measure.map Ψ (volume : Measure (Fin (m + 1) → ℝ)) := by
      rw [hmeas_W, hvol, Measure.map_map Φ.continuous.measurable L.symm.continuous.measurable]; rfl
    let Y : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦ π (X (Ψ u))
    have hY_c1 : ContDiff ℝ 1 Y := π.contDiff.comp (hX_c1.comp Ψ.contDiff)
    have hY_supp : HasCompactSupport Y := by
      obtain ⟨R, hR⟩ := hX_supp.isBounded.subset_closedBall 0
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin (m + 1) → ℝ) (max R 0)) fun u hu ↦ ?_
      have hXne : X (Ψ u) ≠ 0 := fun h0 ↦ hu (by simp [Y, h0])
      have hΨR : ‖Ψ u‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport X hXne))
      have hLpR : ‖L.symm u‖ ≤ R := by simpa [Ψ, A, Φ.norm_map] using hΨR
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      exact fun i ↦ (PiLp.norm_apply_le (L.symm u) i).trans (hLpR.trans (le_max_left R 0))
    have hdiv_pt (u : Fin (m + 1) → ℝ) :
        (∑ i : Fin (m + 1), fderiv ℝ Y u (Pi.single i 1) i) =
          tangentialDivergence W.starProjection X (Ψ u) := by
      have hdY : HasFDerivAt Y (π.comp ((fderiv ℝ X (Ψ u)).comp Ψ)) u :=
        π.hasFDerivAt.comp u (((hX_c1.differentiable one_ne_zero (Ψ u)).hasFDerivAt).comp u
          Ψ.hasFDerivAt)
      have htr1 : (∑ i : Fin (m + 1), fderiv ℝ Y u (Pi.single i 1) i) =
          LinearMap.trace ℝ (Fin (m + 1) → ℝ) (fderiv ℝ Y u).toLinearMap := by
        rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin (m + 1)))
          (fderiv ℝ Y u).toLinearMap]; simp [Matrix.trace]
      rw [htr1, hdY.fderiv, ← ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
        ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.comp_assoc,
        ← hPW, ← tangentialDivergence_def]
    have hf_cont : Continuous fun x : E ↦ tangentialDivergence W.starProjection X x :=
      (continuous_tangentialDivergence hX_c1).comp (continuous_id.prodMk continuous_const)
    rw [varifoldFirstVariation_def, flatPlaneVarifold_def,
      integral_map hgm.aemeasurable (continuous_tangentialDivergence hX_c1).aestronglyMeasurable,
      hmap_W]
    dsimp only; rw [integral_map Ψ.continuous.aemeasurable hf_cont.aestronglyMeasurable]
    simp_rw [← hdiv_pt]; exact (integral_divergence_eq_zero hY_c1 hY_supp).2

/-- Negative witness: for `1 ≤ k`, `x₀ ∈ Ω` (`IsOpen Ω`), and `P₀ ∈ projectionGrassmannian E k`,
`Measure.dirac (x₀, P₀)` admits no generalized mean curvature `H : E → E` on `Ω`. -/
theorem not_hasGeneralizedMeanCurvatureOn_dirac {k : ℕ} {Ω : Set E} (hk : 1 ≤ k) (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k)
    (H : E → E) : ¬ HasGeneralizedMeanCurvatureOn k Ω (Measure.dirac (x₀, P₀)) H := fun hH ↦ by
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx₀)
  let φ : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let X : E → E := fun x ↦ φ x • (x - x₀)
  have hX_tsupp : tsupport X ⊆ closedBall x₀ R :=
    (tsupport_smul_subset_left φ fun x ↦ x - x₀).trans φ.tsupport_eq.subset
  have hX : IsC1CompactlySupportedOn Ω X := isC1CompactlySupportedOn_iff.mpr
    ⟨(φ.contDiff : ContDiff ℝ 1 φ).smul (contDiff_id.sub contDiff_const),
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
        (subset_tsupport X |>.trans hX_tsupp), hX_tsupp.trans hRΩ⟩
  have hdX : HasFDerivAt X (ContinuousLinearMap.id ℝ E) x₀ :=
    ((hasFDerivAt_id x₀).sub_const x₀).congr_of_eventuallyEq
      (φ.eventuallyEq_one.mono fun x hx ↦ by simp [X, hx])
  have hfv : varifoldFirstVariation (Measure.dirac (x₀, P₀)) X = k := by
    rw [varifoldFirstVariation_def, integral_dirac, tangentialDivergence_def, hdX.fderiv,
      ContinuousLinearMap.comp_id, trace_of_mem_projectionGrassmannian hP₀]
  have hrhs := ((hasGeneralizedMeanCurvatureOn_iff.mp hH).2 hX).2
  rw [hfv, (isVarifoldOn_dirac hΩ hx₀ hP₀).2, integral_dirac] at hrhs
  simp only [X, sub_self, smul_zero, inner_zero_right, neg_zero] at hrhs
  linarith [show (0 : ℝ) < k from Nat.cast_pos.mpr (by omega)]

/-- Negative witness: for `1 ≤ k`, `x₀ ∈ Ω` (`IsOpen Ω`), and `P₀ ∈ projectionGrassmannian E k`,
`Measure.dirac (x₀, P₀)` is not stationary on `Ω`. -/
theorem not_isStationaryVarifoldOn_dirac {k : ℕ} {Ω : Set E} (hk : 1 ≤ k) (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    ¬ IsStationaryVarifoldOn k Ω (Measure.dirac (x₀, P₀)) := fun hstat ↦
  not_hasGeneralizedMeanCurvatureOn_dirac hk hΩ hx₀ hP₀ 0
    (hasGeneralizedMeanCurvatureOn_zero_iff.mpr hstat)
end StationarityWitnesses

section ExcessDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Allard's tilt-excess `E_tilt(V, P₀, x₀, r) = r⁻ᵏ ∫_{B(x₀, r) × Gr_k(E)} ‖P - P₀‖_HS² dV`. -/
noncomputable def varifoldTiltExcess (k : ℕ) (V : Measure (E × (E →L[ℝ] E)))
    (P₀ : E →L[ℝ] E) (x₀ : E) (r : ℝ) : ℝ :=
  (r ^ k)⁻¹ * ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k, (p.2 - P₀).hilbertSchmidtNormSq ∂V

/-- Allard's height-excess
`E_height(V, P₀, x₀, r) = r⁻⁽ᵏ⁺²⁾ ∫_{B(x₀, r) × Gr_k(E)} ‖P₀^⊥(x - x₀)‖² dV`. -/
noncomputable def varifoldHeightExcess (k : ℕ) (V : Measure (E × (E →L[ℝ] E)))
    (P₀ : E →L[ℝ] E) (x₀ : E) (r : ℝ) : ℝ :=
  (r ^ (k + 2))⁻¹ * ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k, ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V

/-- Definitional unfolding of `MeasureTheory.varifoldTiltExcess`. -/
theorem varifoldTiltExcess_def (k : ℕ) (V : Measure (E × (E →L[ℝ] E)))
    (P₀ : E →L[ℝ] E) (x₀ : E) (r : ℝ) : varifoldTiltExcess k V P₀ x₀ r = (r ^ k)⁻¹ *
      ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k, (p.2 - P₀).hilbertSchmidtNormSq ∂V := rfl

/-- Definitional unfolding of `MeasureTheory.varifoldHeightExcess`. -/
theorem varifoldHeightExcess_def (k : ℕ) (V : Measure (E × (E →L[ℝ] E)))
    (P₀ : E →L[ℝ] E) (x₀ : E) (r : ℝ) : varifoldHeightExcess k V P₀ x₀ r = (r ^ (k + 2))⁻¹ *
      ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k, ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V := rfl

/-- The tilt-excess of the zero varifold vanishes. -/
@[simp] theorem varifoldTiltExcess_zero (k : ℕ) (P₀ : E →L[ℝ] E) (x₀ : E) (r : ℝ) :
    varifoldTiltExcess k (0 : Measure (E × (E →L[ℝ] E))) P₀ x₀ r = 0 := by
  simp [varifoldTiltExcess_def]

/-- The height-excess of the zero varifold vanishes. -/
@[simp] theorem varifoldHeightExcess_zero (k : ℕ) (P₀ : E →L[ℝ] E) (x₀ : E) (r : ℝ) :
    varifoldHeightExcess k (0 : Measure (E × (E →L[ℝ] E))) P₀ x₀ r = 0 := by
  simp [varifoldHeightExcess_def]

/-- Nonnegativity of `varifoldTiltExcess` for `0 ≤ r`. -/
theorem varifoldTiltExcess_nonneg {k : ℕ} (V : Measure (E × (E →L[ℝ] E)))
    (P₀ : E →L[ℝ] E) (x₀ : E) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ varifoldTiltExcess k V P₀ x₀ r :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hr k))
    (integral_nonneg fun _ ↦ ContinuousLinearMap.hilbertSchmidtNormSq_nonneg _)

/-- Nonnegativity of `varifoldHeightExcess` for `0 ≤ r`. -/
theorem varifoldHeightExcess_nonneg {k : ℕ} (V : Measure (E × (E →L[ℝ] E)))
    (P₀ : E →L[ℝ] E) (x₀ : E) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ varifoldHeightExcess k V P₀ x₀ r :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hr (k + 2))) (integral_nonneg fun _ ↦ sq_nonneg _)
end ExcessDefs

section ExcessBorel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrableOn_ball_prod_of_continuous {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) {x₀ : E} {r : ℝ}
    (hsub : closedBall x₀ r ⊆ Ω) {f : E × (E →L[ℝ] E) → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball x₀ r ×ˢ projectionGrassmannian E k) V := by
  let S : Set (E × (E →L[ℝ] E)) := closedBall x₀ r ×ˢ projectionGrassmannian E k
  have hS_comp : IsCompact S := (isCompact_closedBall x₀ r).prod isCompact_projectionGrassmannian
  have hS_fin : V S < ⊤ := hV.measure_prod_lt_top (isCompact_closedBall x₀ r) hsub
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hf.continuousOn
  have hdom : IntegrableOn (fun _ ↦ max C (0 : ℝ)) S V := integrableOn_const hS_fin.ne
  have hIntS : IntegrableOn f S V := hdom.mono' hf.aestronglyMeasurable
    ((ae_restrict_mem hS_comp.isClosed.measurableSet).mono fun p hp ↦
      (hC p hp).trans (le_max_left C 0))
  exact hIntS.mono_set (prod_mono ball_subset_closedBall Subset.rfl)

/-- Integrability of the tilt-excess integrand on `ball x₀ r ×ˢ projectionGrassmannian E k` when
`closedBall x₀ r ⊆ Ω`. -/
theorem IsVarifoldOn.integrableOn_tiltExcess {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) (P₀ : E →L[ℝ] E) {x₀ : E} {r : ℝ}
    (hsub : closedBall x₀ r ⊆ Ω) :
    IntegrableOn (fun p : E × (E →L[ℝ] E) ↦ (p.2 - P₀).hilbertSchmidtNormSq)
      (ball x₀ r ×ˢ projectionGrassmannian E k) V :=
  integrableOn_ball_prod_of_continuous hV hsub
    (ContinuousLinearMap.continuous_hilbertSchmidtNormSq.comp (continuous_snd.sub continuous_const))

/-- Integrability of the height-excess integrand on `ball x₀ r ×ˢ projectionGrassmannian E k` when
`closedBall x₀ r ⊆ Ω`. -/
theorem IsVarifoldOn.integrableOn_heightExcess {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) (P₀ : E →L[ℝ] E) {x₀ : E} {r : ℝ}
    (hsub : closedBall x₀ r ⊆ Ω) :
    IntegrableOn (fun p : E × (E →L[ℝ] E) ↦ ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2)
      (ball x₀ r ×ˢ projectionGrassmannian E k) V :=
  integrableOn_ball_prod_of_continuous hV hsub
    ((P₀.orthCompl.continuous.comp (continuous_fst.sub continuous_const)).norm.pow 2)

/-- The tilt-excess of `flatPlaneVarifold k W` relative to `W.starProjection` vanishes. -/
@[simp] theorem varifoldTiltExcess_flatPlaneVarifold (k : ℕ) (W : Submodule ℝ E)
    (x₀ : E) (r : ℝ) : varifoldTiltExcess k (flatPlaneVarifold k W) W.starProjection x₀ r = 0 := by
  have hm : MeasurableSet (ball x₀ r ×ˢ projectionGrassmannian E k) :=
    isOpen_ball.measurableSet.prod measurableSet_projectionGrassmannian
  have hgm : Measurable fun x : E ↦ (x, W.starProjection) := measurable_id.prodMk measurable_const
  have hcont : Continuous fun p : E × (E →L[ℝ] E) ↦ (p.2 - W.starProjection).hilbertSchmidtNormSq :=
    ContinuousLinearMap.continuous_hilbertSchmidtNormSq.comp (continuous_snd.sub continuous_const)
  rw [varifoldTiltExcess_def, flatPlaneVarifold_def, ← integral_indicator hm,
    integral_map hgm.aemeasurable (hcont.aestronglyMeasurable.indicator hm)]
  simp [indicator]

/-- For `x₀ ∈ W`, the height-excess of `flatPlaneVarifold k W` relative to `W.starProjection`
vanishes at every scale `r`. -/
theorem varifoldHeightExcess_flatPlaneVarifold_of_mem (k : ℕ) (W : Submodule ℝ E)
    {x₀ : E} (hx₀ : x₀ ∈ W) (r : ℝ) :
    varifoldHeightExcess k (flatPlaneVarifold k W) W.starProjection x₀ r = 0 := by
  have hm : MeasurableSet (ball x₀ r ×ˢ projectionGrassmannian E k) :=
    isOpen_ball.measurableSet.prod measurableSet_projectionGrassmannian
  have hgm : Measurable fun x : E ↦ (x, W.starProjection) := measurable_id.prodMk measurable_const
  have hWm : MeasurableSet (W : Set E) := W.isClosed_of_finiteDimensional.measurableSet
  have hcont : Continuous fun p : E × (E →L[ℝ] E) ↦ ‖W.starProjection.orthCompl (p.1 - x₀)‖ ^ 2 :=
    (W.starProjection.orthCompl.continuous.comp (continuous_fst.sub continuous_const)).norm.pow 2
  rw [varifoldHeightExcess_def, flatPlaneVarifold_def, ← integral_indicator hm,
    integral_map hgm.aemeasurable (hcont.aestronglyMeasurable.indicator hm)]
  have hae : (fun x : E ↦ (ball x₀ r ×ˢ projectionGrassmannian E k).indicator
      (fun p : E × (E →L[ℝ] E) ↦ ‖W.starProjection.orthCompl (p.1 - x₀)‖ ^ 2)
      (x, W.starProjection)) =ᵐ[μHE[k].restrict (W : Set E)] fun _ ↦ (0 : ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' hWm]; refine Eventually.of_forall fun x hxW ↦ ?_
    have horth : W.starProjection.orthCompl (x - x₀) = 0 := by
      rw [ContinuousLinearMap.orthCompl_apply,
        Submodule.starProjection_eq_self_iff.mpr (W.sub_mem hxW hx₀), sub_self]
    by_cases hmem : (x, W.starProjection) ∈ ball x₀ r ×ˢ projectionGrassmannian E k
    · rw [indicator_of_mem hmem]; dsimp only; rw [horth, norm_zero, sq, mul_zero]
    · exact indicator_of_notMem hmem _
  rw [integral_congr_ae hae, integral_zero, mul_zero]
end ExcessBorel

section CaccioppoliInequalities
private lemma trace_comp_smulRight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (w : E) :
    LinearMap.trace ℝ E (P.comp (φ.smulRight w)).toLinearMap = φ (P w) := by
  have hfac : (P.comp (φ.smulRight w)).toLinearMap =
      (LinearMap.toSpanSingleton ℝ E (P w)).comp φ.toLinearMap := by ext v; simp
  rw [hfac, LinearMap.trace_comp_comm',
    LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.singleton Unit ℝ)]; simp [Matrix.trace]

private lemma integrableOn_univ_prod_of_tsupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {f : E × (E →L[ℝ] E) → ℝ} (hf : Continuous f) (hzero : ∀ p, p.1 ∉ K → f p = 0) :
    IntegrableOn f (univ ×ˢ projectionGrassmannian E k) V := by
  let μ := V.restrict (univ ×ˢ projectionGrassmannian E k)
  let S : Set (E × (E →L[ℝ] E)) := K ×ˢ projectionGrassmannian E k
  have hS_comp : IsCompact S := hK.prod isCompact_projectionGrassmannian
  have hS_fin : μ S < ⊤ := lt_of_le_of_lt (Measure.restrict_apply_le _ _)
    (hV.measure_prod_lt_top hK hKΩ)
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hf.continuousOn
  have hdom : Integrable (S.indicator fun _ ↦ max C (0 : ℝ)) μ :=
    (integrableOn_const hS_fin.ne).integrable_indicator hS_comp.isClosed.measurableSet
  refine hdom.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem
    ((MeasurableSet.univ (α := E)).prod measurableSet_projectionGrassmannian)] with p hp
  by_cases hxp : p.1 ∈ K
  · rw [indicator_of_mem (show p ∈ S from ⟨hxp, hp.2⟩)]
    exact (hC p ⟨hxp, hp.2⟩).trans (le_max_left C 0)
  · rw [indicator_of_notMem (fun hS : p ∈ S ↦ hxp hS.1), hzero p hxp, norm_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `(x, P) ↦ η(x)² ‖P - P₀‖_HS²` on `univ ×ˢ projectionGrassmannian E k` for any
compactly supported continuous cutoff `η` with `tsupport η ⊆ Ω`. -/
theorem IsVarifoldOn.integrableOn_sq_mul_hilbertSchmidtNormSq {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) (P₀ : E →L[ℝ] E)
    {η : E → ℝ} (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) :
    IntegrableOn (fun p : E × (E →L[ℝ] E) ↦ (η p.1) ^ 2 * (p.2 - P₀).hilbertSchmidtNormSq)
      (univ ×ˢ projectionGrassmannian E k) V :=
  integrableOn_univ_prod_of_tsupport hV hη_supp.isCompact hηΩ
    (((hη_cont.comp continuous_fst).pow 2).mul
      (ContinuousLinearMap.continuous_hilbertSchmidtNormSq.comp
        (continuous_snd.sub continuous_const)))
    fun _ hp ↦ by simp [image_eq_zero_of_notMem_tsupport hp]

/-- Integrability of `(x, P) ↦ ‖Dη(x)‖² ‖P₀^⊥(x - x₀)‖²` on `univ ×ˢ projectionGrassmannian E k`
for any `C¹` compactly supported cutoff `η` with `tsupport η ⊆ Ω`. -/
theorem IsVarifoldOn.integrableOn_norm_fderiv_sq_mul_orthCompl_sq {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) (P₀ : E →L[ℝ] E) (x₀ : E)
    {η : E → ℝ} (hη_c1 : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) :
    IntegrableOn (fun p : E × (E →L[ℝ] E) ↦ ‖fderiv ℝ η p.1‖ ^ 2 * ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2)
      (univ ×ˢ projectionGrassmannian E k) V :=
  integrableOn_univ_prod_of_tsupport hV hη_supp.isCompact hηΩ
    ((((hη_c1.continuous_fderiv one_ne_zero).comp continuous_fst).norm.pow 2).mul
      ((P₀.orthCompl.continuous.comp (continuous_fst.sub continuous_const)).norm.pow 2))
    fun _ hp ↦ by simp [fderiv_of_notMem_tsupport ℝ hp]

/-- Allard's weighted Caccioppoli tilt-to-height inequality for stationary `k`-varifolds: for every
`C¹` scalar cutoff `η : E → ℝ` with compact `tsupport η ⊆ Ω`,
`∫ (η x)² ‖P - P₀‖_HS² dV ≤ 8 ∫ ‖Dη(x)‖² ‖P₀^⊥(x - x₀)‖² dV` on `univ ×ˢ Gr_k(E)`. -/
theorem IsStationaryVarifoldOn.integral_sq_mul_hilbertSchmidtNormSq_le {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V)
    {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k) (x₀ : E)
    {η : E → ℝ} (hη_c1 : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) :
    ∫ p in univ ×ˢ projectionGrassmannian E k,
        (η p.1) ^ 2 * (p.2 - P₀).hilbertSchmidtNormSq ∂V ≤
      8 * ∫ p in univ ×ˢ projectionGrassmannian E k,
        ‖fderiv ℝ η p.1‖ ^ 2 * ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V := by
  rcases isStationaryVarifoldOn_iff.mp hV with ⟨hvar, hstat⟩
  let X : E → E := fun x ↦ (η x) ^ 2 • P₀.orthCompl (x - x₀)
  have hsupp_sub : Function.support X ⊆ tsupport η := fun x hx ↦
    subset_tsupport η fun h0 ↦ hx (by simp [X, h0])
  have hX : IsC1CompactlySupportedOn Ω X := isC1CompactlySupportedOn_iff.mpr
    ⟨(hη_c1.pow 2).smul (P₀.orthCompl.contDiff.comp (contDiff_id.sub contDiff_const)),
      HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact hsupp_sub,
      (closure_minimal hsupp_sub (isClosed_tsupport η)).trans hηΩ⟩
  have hpt (p : E × (E →L[ℝ] E)) (hp : p ∈ univ ×ˢ projectionGrassmannian E k) :
      (η p.1) ^ 2 * (p.2 - P₀).hilbertSchmidtNormSq ≤ 4 * tangentialDivergence p.2 X p.1 +
        8 * (‖fderiv ℝ η p.1‖ ^ 2 * ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2) := by
    rcases p with ⟨x, P⟩
    have hP : P ∈ projectionGrassmannian E k := hp.2
    let w : E := P₀.orthCompl (x - x₀)
    have hdη : HasFDerivAt η (fderiv ℝ η x) x := (hη_c1.differentiable one_ne_zero x).hasFDerivAt
    have hdη2 : HasFDerivAt (fun y ↦ (η y) ^ 2) ((2 * η x) • fderiv ℝ η x) x :=
      (hdη.pow 2).congr_fderiv (by ext v; simp)
    have hdw : HasFDerivAt (fun y ↦ P₀.orthCompl (y - x₀)) P₀.orthCompl x :=
      ((P₀.orthCompl.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hdX : HasFDerivAt X
        ((η x) ^ 2 • P₀.orthCompl + ((2 * η x) • fderiv ℝ η x).smulRight w) x := hdη2.smul hdw
    have hdiv : tangentialDivergence P X x =
        2⁻¹ * ((η x) ^ 2 * (P - P₀).hilbertSchmidtNormSq) + 2 * η x * fderiv ℝ η x (P w) := by
      rw [tangentialDivergence_def, hdX.fderiv, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul]
      have hsmul : ((2 * η x) • fderiv ℝ η x).smulRight w =
          (2 * η x) • (fderiv ℝ η x).smulRight w := by ext v; simp [mul_smul]
      rw [hsmul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul,
        map_smul, smul_eq_mul, trace_comp_smulRight,
        sub_hilbertSchmidtNormSq_eq_two_mul_trace_comp_orthCompl hP hP₀]; ring
    let A : ℝ := (η x) ^ 2 * (P - P₀).hilbertSchmidtNormSq
    let B : ℝ := ‖fderiv ℝ η x‖ ^ 2 * ‖w‖ ^ 2
    let M : ℝ := 2 * |η x| * ‖fderiv ℝ η x‖ * ‖P w‖
    have hA_nn : 0 ≤ A :=
      mul_nonneg (sq_nonneg _) (ContinuousLinearMap.hilbertSchmidtNormSq_nonneg _)
    have hB_nn : 0 ≤ B := by positivity
    have hM_nn : 0 ≤ M := by positivity
    have hM_sq : M ^ 2 ≤ 2 * A * B := by
      have hmul := mul_le_mul_of_nonneg_left (norm_apply_orthCompl_sq_le hP hP₀ (x - x₀))
        (show 0 ≤ 4 * (η x) ^ 2 * ‖fderiv ℝ η x‖ ^ 2 by positivity)
      have h1 : M ^ 2 = 4 * (η x) ^ 2 * ‖fderiv ℝ η x‖ ^ 2 * ‖P w‖ ^ 2 := by
        dsimp only [M]; rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
      linarith
    have hM_le : M ≤ A / 4 + 2 * B := by nlinarith [sq_nonneg (A / 4 - 2 * B)]
    have habs : |2 * η x * fderiv ℝ η x (P w)| ≤ M := by
      have hop : |fderiv ℝ η x (P w)| ≤ ‖fderiv ℝ η x‖ * ‖P w‖ := (fderiv ℝ η x).le_opNorm (P w)
      calc |2 * η x * fderiv ℝ η x (P w)|
          = 2 * |η x| * |fderiv ℝ η x (P w)| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |η x| * (‖fderiv ℝ η x‖ * ‖P w‖) := by gcongr
        _ = M := by ring
    linarith [(abs_le.mp habs).1]
  have hint_lhs := hvar.integrableOn_sq_mul_hilbertSchmidtNormSq P₀ hη_c1.continuous hη_supp hηΩ
  have hint_rhs := hvar.integrableOn_norm_fderiv_sq_mul_orthCompl_sq P₀ x₀ hη_c1 hη_supp hηΩ
  have hint_div : IntegrableOn (fun p ↦ tangentialDivergence p.2 X p.1)
      (univ ×ˢ projectionGrassmannian E k) V :=
    (hvar.integrable_tangentialDivergence hX).integrableOn
  have hmono := setIntegral_mono_on hint_lhs
    ((hint_div.const_mul 4).fun_add (hint_rhs.const_mul 8))
    ((MeasurableSet.univ (α := E)).prod measurableSet_projectionGrassmannian) hpt
  rw [integral_add (hint_div.const_mul 4) (hint_rhs.const_mul 8), integral_const_mul,
    integral_const_mul] at hmono
  have hdiv_int : ∫ p in univ ×ˢ projectionGrassmannian E k,
      tangentialDivergence p.2 X p.1 ∂V = 0 := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hvar.compl_univ_prod_eq_zero),
      ← varifoldFirstVariation_def, hstat hX]
  linarith

private def cubicClamp (u : ℝ) : ℝ := max 0 (min 1 u)

private def cubicStep (u : ℝ) : ℝ := (1 - cubicClamp u) ^ 2 * (1 + 2 * cubicClamp u)

private def cubicStepDeriv (u : ℝ) : ℝ := -6 * cubicClamp u * (1 - cubicClamp u)

private lemma cubicStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : cubicStep u = 1 := by
  simp [cubicStep, show cubicClamp u = 0 from max_eq_left ((min_le_right 1 u).trans hu)]

private lemma cubicStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : cubicStep u = 0 := by
  rw [cubicStep, cubicClamp, min_eq_left hu, max_eq_right zero_le_one]; norm_num

private lemma cubicStepDeriv_of_one_le {u : ℝ} (hu : 1 ≤ u) : cubicStepDeriv u = 0 := by
  rw [cubicStepDeriv, cubicClamp, min_eq_left hu, max_eq_right zero_le_one]; norm_num

private lemma abs_cubicStepDeriv_le (u : ℝ) : |cubicStepDeriv u| ≤ 3 / 2 := by
  have hc0 : 0 ≤ cubicClamp u := le_max_left 0 _
  have hc1 : cubicClamp u ≤ 1 := max_le zero_le_one (min_le_left 1 u)
  rw [show cubicStepDeriv u = -(6 * cubicClamp u * (1 - cubicClamp u)) by simp [cubicStepDeriv],
    abs_neg, abs_of_nonneg (by nlinarith)]
  nlinarith [sq_nonneg (cubicClamp u - 1 / 2)]

private lemma hasDerivAt_cubicStep (u : ℝ) : HasDerivAt cubicStep (cubicStepDeriv u) u := by
  let p : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 * (1 + 2 * t)
  have hp (t : ℝ) : HasDerivAt p (-6 * t * (1 - t)) t := by
    have hraw := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).mul
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2))
    refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]; ring
  have hp_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : cubicStep t = p t := by
    have hc : cubicClamp t = t := by rw [cubicClamp, min_eq_right ht1, max_eq_right ht0]
    simp [cubicStep, p, hc]
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hc : cubicClamp u = 0 := max_eq_left ((min_le_right 1 u).trans hu0.le)
    rw [show cubicStepDeriv u = 0 by simp [cubicStepDeriv, hc]]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hu0) fun _ ht ↦ cubicStep_of_nonpos ht.le)
  · rw [show cubicStepDeriv 0 = 0 by simp [cubicStepDeriv, cubicClamp],
      ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    have hleft : HasDerivWithinAt cubicStep 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (1 : ℝ)).congr (fun _ ht ↦ cubicStep_of_nonpos ht)
        (cubicStep_of_nonpos le_rfl)
    have hright : HasDerivWithinAt cubicStep 0 (Ici 0) 0 :=
      (show HasDerivWithinAt p 0 (Ici 0) 0 by simpa using (hp 0).hasDerivWithinAt)
        |>.congr_of_eventuallyEq (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iic 1, Iic_mem_nhds zero_lt_one, fun _ ht ↦ hp_eq ht.2 ht.1⟩)
          (hp_eq le_rfl zero_le_one)
    exact hleft.union hright
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hc : cubicClamp u = u := by rw [cubicClamp, min_eq_right hu1.le, max_eq_right hu0.le]
      rw [show cubicStepDeriv u = -6 * u * (1 - u) by simp [cubicStepDeriv, hc]]
      exact (hp u).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hu0 hu1) fun _ ht ↦ hp_eq ht.1.le ht.2.le)
    · rw [cubicStepDeriv_of_one_le le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
      have hleft : HasDerivWithinAt cubicStep 0 (Iic 1) 1 :=
        (show HasDerivWithinAt p 0 (Iic 1) 1 by simpa using (hp 1).hasDerivWithinAt)
          |>.congr_of_eventuallyEq (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Ioi 0, Ioi_mem_nhds zero_lt_one, fun _ ht ↦ hp_eq ht.1.le ht.2⟩)
            (hp_eq zero_le_one le_rfl)
      have hright : HasDerivWithinAt cubicStep 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Ici 1) (0 : ℝ)).congr (fun _ ht ↦ cubicStep_of_one_le ht)
          (cubicStep_of_one_le le_rfl)
      exact hleft.union hright
    · rw [cubicStepDeriv_of_one_le hu1.le]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hu1) fun _ ht ↦ cubicStep_of_one_le ht.le)

private lemma contDiff_cubicStep : ContDiff ℝ 1 cubicStep := by
  refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_cubicStep u).differentiableAt, ?_⟩
  have hclamp : Continuous cubicClamp := continuous_const.max (continuous_const.min continuous_id)
  rw [funext fun u ↦ (hasDerivAt_cubicStep u).deriv]
  exact (continuous_const.mul hclamp).mul (continuous_const.sub hclamp)

/-- Allard's ball Caccioppoli tilt-to-height excess inequality: for any stationary `k`-varifold
`V` on `Ω`, `P₀ ∈ projectionGrassmannian E k`, `x₀ : E`, and `0 < r` with `closedBall x₀ r ⊆ Ω`,
`varifoldTiltExcess k V P₀ x₀ (r / 2) ≤ 2 ^ (k + 10) * varifoldHeightExcess k V P₀ x₀ r`. -/
theorem IsStationaryVarifoldOn.varifoldTiltExcess_half_le_varifoldHeightExcess
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V)
    {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ r ⊆ Ω) :
    varifoldTiltExcess k V P₀ x₀ (r / 2) ≤
      (2 : ℝ) ^ (k + 10) * varifoldHeightExcess k V P₀ x₀ r := by
  have hvar : IsVarifoldOn k Ω V := (isStationaryVarifoldOn_iff.mp hV).1
  let a : ℝ := 16 / (5 * r ^ 2)
  have ha_pos : 0 < a := by positivity
  let g : E → ℝ := fun x ↦ a * ‖x - x₀‖ ^ 2 - 4 / 5
  let η : E → ℝ := fun x ↦ cubicStep (g x)
  have hη_c1 : ContDiff ℝ 1 η := contDiff_cubicStep.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sub contDiff_const)
  have hg_ge_one {x : E} (hx : 3 * r / 4 ≤ ‖x - x₀‖) : 1 ≤ g x := by
    have hmul := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hx) ha_pos.le
    have heq : a * (3 * r / 4) ^ 2 - 4 / 5 = 1 := by dsimp only [a]; field_simp; ring
    dsimp only [g]; linarith
  have hsupp_sub : Function.support η ⊆ closedBall x₀ (3 * r / 4) := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm]; by_contra hlt
    exact hx (cubicStep_of_one_le (hg_ge_one (not_le.mp hlt).le))
  have hcb_sub_ball : closedBall x₀ (3 * r / 4) ⊆ ball x₀ r := fun x hx ↦
    mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r / 4)) hsupp_sub
  have hηΩ : tsupport η ⊆ Ω := (closure_minimal hsupp_sub isClosed_closedBall).trans
    (hcb_sub_ball.trans (ball_subset_closedBall.trans hsub))
  have hfderiv_η (x : E) :
      HasFDerivAt η (cubicStepDeriv (g x) • ((2 * a) • innerSL ℝ (x - x₀))) x := by
    have hg_fd : HasFDerivAt g ((2 * a) • innerSL ℝ (x - x₀)) x := by
      have hraw := ((((hasFDerivAt_id x).sub_const x₀).norm_sq).const_mul a).sub_const (4 / 5)
      exact (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (by ext v; simp; ring)
    exact (hasDerivAt_cubicStep (g x)).comp_hasFDerivAt x hg_fd
  have hη_one {x : E} (hx : x ∈ ball x₀ (r / 2)) : η x = 1 := by
    have hlt : ‖x - x₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hx
    have hmul := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hlt.le) ha_pos.le
    have heq : a * (r / 2) ^ 2 - 4 / 5 = 0 := by dsimp only [a]; field_simp; ring
    exact cubicStep_of_nonpos (by dsimp only [g]; linarith)
  have hfderiv_zero {x : E} (hx : 3 * r / 4 ≤ ‖x - x₀‖) : fderiv ℝ η x = 0 := by
    rw [(hfderiv_η x).fderiv, cubicStepDeriv_of_one_le (hg_ge_one hx), zero_smul]
  have hfderiv_le (x : E) : ‖fderiv ℝ η x‖ ≤ 8 / r := by
    by_cases hx : 3 * r / 4 ≤ ‖x - x₀‖
    · rw [hfderiv_zero hx, norm_zero]; positivity
    · have hx_lt : ‖x - x₀‖ < 3 * r / 4 := not_le.mp hx
      rw [(hfderiv_η x).fderiv, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * a)]
      have hinner_le : ‖innerSL ℝ (x - x₀)‖ ≤ ‖x - x₀‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          change |⟪x - x₀, v⟫_ℝ| ≤ ‖x - x₀‖ * ‖v‖; exact abs_real_inner_le_norm (x - x₀) v
      have hstep : |cubicStepDeriv (g x)| * ((2 * a) * ‖innerSL ℝ (x - x₀)‖) ≤
          (3 / 2) * ((2 * a) * (3 * r / 4)) := by
        gcongr
        · exact abs_cubicStepDeriv_le (g x)
        · exact hinner_le.trans hx_lt.le
      have hval : (3 / 2) * ((2 * a) * (3 * r / 4)) = 36 / (5 * r) := by
        dsimp only [a]; field_simp; ring
      exact (hstep.trans_eq hval).trans (by rw [div_le_div_iff₀ (by positivity) hr]; linarith)
  have hweighted := hV.integral_sq_mul_hilbertSchmidtNormSq_le hP₀ x₀ hη_c1 hη_supp hηΩ
  have hm_half : MeasurableSet (ball x₀ (r / 2) ×ˢ projectionGrassmannian E k) :=
    isOpen_ball.measurableSet.prod measurableSet_projectionGrassmannian
  have hm_ball : MeasurableSet (ball x₀ r ×ˢ projectionGrassmannian E k) :=
    isOpen_ball.measurableSet.prod measurableSet_projectionGrassmannian
  have hm_univ : MeasurableSet (univ ×ˢ projectionGrassmannian E k) :=
    (MeasurableSet.univ (α := E)).prod measurableSet_projectionGrassmannian
  have hlhs_le : ∫ p in ball x₀ (r / 2) ×ˢ projectionGrassmannian E k,
      (p.2 - P₀).hilbertSchmidtNormSq ∂V ≤
      ∫ p in univ ×ˢ projectionGrassmannian E k,
        (η p.1) ^ 2 * (p.2 - P₀).hilbertSchmidtNormSq ∂V := by
    have heq_on : EqOn (fun p : E × (E →L[ℝ] E) ↦ (p.2 - P₀).hilbertSchmidtNormSq)
        (fun p ↦ (η p.1) ^ 2 * (p.2 - P₀).hilbertSchmidtNormSq)
        (ball x₀ (r / 2) ×ˢ projectionGrassmannian E k) := fun p hp ↦ by
      dsimp only; rw [hη_one hp.1, one_pow, one_mul]
    rw [setIntegral_congr_fun hm_half heq_on]
    exact setIntegral_mono_set
      (hvar.integrableOn_sq_mul_hilbertSchmidtNormSq P₀ hη_c1.continuous hη_supp hηΩ)
      (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (ContinuousLinearMap.hilbertSchmidtNormSq_nonneg _))
      (Eventually.of_forall fun _ hp ↦ ⟨trivial, hp.2⟩)
  have hrhs_eq : ∫ p in univ ×ˢ projectionGrassmannian E k,
      ‖fderiv ℝ η p.1‖ ^ 2 * ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V =
      ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k,
        ‖fderiv ℝ η p.1‖ ^ 2 * ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm_univ
      (prod_mono (subset_univ _) Subset.rfl) fun p hp ↦ ?_
    have hnot_ball : p.1 ∉ ball x₀ r := fun hb ↦ hp.2 ⟨hb, hp.1.2⟩
    rw [mem_ball, dist_eq_norm, not_lt] at hnot_ball
    rw [hfderiv_zero ((by linarith : 3 * r / 4 ≤ r).trans hnot_ball)]; simp
  have hrhs_le : ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k,
      ‖fderiv ℝ η p.1‖ ^ 2 * ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V ≤
      (64 / r ^ 2) * ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k,
        ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V := by
    have hint1 := (hvar.integrableOn_norm_fderiv_sq_mul_orthCompl_sq P₀ x₀ hη_c1 hη_supp hηΩ)
      |>.mono_set (prod_mono (subset_univ (ball x₀ r)) Subset.rfl)
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint1 ((hvar.integrableOn_heightExcess P₀ hsub).const_mul _)
      hm_ball fun p _ ↦ ?_
    have h8 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hfderiv_le p.1)
    rw [div_pow, show (8 : ℝ) ^ 2 = 64 by norm_num] at h8
    exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  have hint_bound : ∫ p in ball x₀ (r / 2) ×ˢ projectionGrassmannian E k,
      (p.2 - P₀).hilbertSchmidtNormSq ∂V ≤
      (512 / r ^ 2) * ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k,
        ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V := by
    calc ∫ p in ball x₀ (r / 2) ×ˢ projectionGrassmannian E k, (p.2 - P₀).hilbertSchmidtNormSq ∂V
        ≤ 8 * ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k,
            ‖fderiv ℝ η p.1‖ ^ 2 * ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V := by
          rw [hrhs_eq] at hweighted; exact hlhs_le.trans hweighted
      _ ≤ 8 * ((64 / r ^ 2) * ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k,
            ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V) :=
          mul_le_mul_of_nonneg_left hrhs_le (by positivity)
      _ = (512 / r ^ 2) * ∫ p in ball x₀ r ×ˢ projectionGrassmannian E k,
            ‖P₀.orthCompl (p.1 - x₀)‖ ^ 2 ∂V := by ring
  have hscale : ((r / 2) ^ k)⁻¹ * (512 / r ^ 2) = (2 : ℝ) ^ (k + 9) * (r ^ (k + 2))⁻¹ := by
    rw [div_pow, inv_div, show (512 : ℝ) = 2 ^ 9 by norm_num, pow_add (2 : ℝ) k 9, pow_add r k 2]
    field_simp
  have h9 : varifoldTiltExcess k V P₀ x₀ (r / 2) ≤
      (2 : ℝ) ^ (k + 9) * varifoldHeightExcess k V P₀ x₀ r := by
    rw [varifoldTiltExcess_def, varifoldHeightExcess_def]
    refine (mul_le_mul_of_nonneg_left hint_bound (by positivity)).trans_eq ?_
    rw [← mul_assoc, hscale, mul_assoc]
  exact h9.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (varifoldHeightExcess_nonneg V P₀ x₀ hr.le))
end CaccioppoliInequalities

section PlanarWitnesses
/-- The horizontal coordinate line `ℝ ∙ e₀` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarHorizontalLine : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The horizontal coordinate line `planarHorizontalLine` in `ℝ²` has dimension `1`. -/
theorem finrank_planarHorizontalLine : Module.finrank ℝ planarHorizontalLine = 1 :=
  finrank_span_singleton fun h0 ↦ by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0

/-- The horizontal line varifold in `ℝ²` is a stationary integral `1`-varifold on `univ`. -/
theorem isStationaryVarifoldOn_planarHorizontalLine :
    IsStationaryVarifoldOn 1 univ (flatPlaneVarifold 1 planarHorizontalLine) :=
  isStationaryVarifoldOn_flatPlaneVarifold planarHorizontalLine finrank_planarHorizontalLine

/-- Point-mass `1`-varifold at the origin in `ℝ²` is neither rectifiable nor stationary. -/
theorem planarDirac_not_rectifiable_and_not_stationary :
    ¬ IsRectifiableVarifoldOn 1 (univ : Set (EuclideanSpace ℝ (Fin 2)))
        (Measure.dirac (0, planarHorizontalProj)) ∧
      ¬ IsStationaryVarifoldOn 1 (univ : Set (EuclideanSpace ℝ (Fin 2)))
        (Measure.dirac (0, planarHorizontalProj)) :=
  ⟨not_isRectifiableVarifoldOn_dirac le_rfl isOpen_univ (mem_univ 0)
      planarHorizontalProj_mem_projectionGrassmannian,
    not_isStationaryVarifoldOn_dirac le_rfl isOpen_univ (mem_univ 0)
      planarHorizontalProj_mem_projectionGrassmannian⟩

/-- Concrete planar Caccioppoli tilt-to-height excess witness on `EuclideanSpace ℝ (Fin 2)`
comparing the stationary horizontal line varifold against `planarVerticalProj`. -/
theorem planarHorizontalLine_caccioppoli_witness :
    varifoldTiltExcess 1 (flatPlaneVarifold 1 planarHorizontalLine)
        planarVerticalProj 0 (1 / 2) ≤
      (2 : ℝ) ^ 11 * varifoldHeightExcess 1 (flatPlaneVarifold 1 planarHorizontalLine)
        planarVerticalProj 0 1 :=
  isStationaryVarifoldOn_planarHorizontalLine.varifoldTiltExcess_half_le_varifoldHeightExcess
    planarVerticalProj_mem_and_tilt_eq_two.1 0 one_pos (subset_univ _)
end PlanarWitnesses
end MeasureTheory
end
