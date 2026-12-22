/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

-- public import PaperLib.Analysis.Fourier.CircleFourier
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Rank-One Hilbert–Schmidt Bases and Polar Tensor Bases on the Unit Disk

Constructs the rank-one orthonormal Hilbert basis of `TauCeti.HilbertSchmidtOp 𝕜 E F` from Hilbert
bases of `E` and `F`, introduces the radially weighted measure `r dr` on `(0, 1)` and Lebesgue
measure on the planar unit disk `B₁(0)`, and characterizes separable polar orthonormal bases of
`L²(B₁(0))` in terms of radial Hilbert bases of `L²_r(0, 1)` under standard Lean axioms.

## Main declarations

- `HilbertBasis.inner_hilbertSchmidtRankOne_left`, `HilbertBasis.hilbertSchmidtRankOne`,
  `HilbertBasis.hilbertSchmidtRankOne_def`, `HilbertBasis.hilbertSchmidtRankOne_apply`,
  `HilbertBasis.hilbertSchmidtRankOne_repr_apply`: rank-one Hilbert–Schmidt inner product identity,
  orthonormal Hilbert basis of `TauCeti.HilbertSchmidtOp 𝕜 E F` indexed by `κ × ι`, and
  matrix-coefficient expansion.
- `MeasureTheory.radialDiskMeasure`, `MeasureTheory.integral_radialDiskMeasure`,
  `MeasureTheory.ae_radialDiskMeasure_iff`, `MeasureTheory.unitDiskMeasure`,
  `MeasureTheory.integral_unitDiskMeasure_eq_radial_circle`: weighted radial measure `r dr` on
  `(0, 1)`, planar unit-disk measure on `B₁(0)`, and polar integration formula.
- `MeasureTheory.polarDiskMode`, `MeasureTheory.coeFn_polarDiskMode`,
  `MeasureTheory.inner_polarDiskMode`, `MeasureTheory.orthonormal_polarDiskMode_iff`,
  `MeasureTheory.dense_span_polarDiskMode_iff`,
  `MeasureTheory.orthonormal_dense_polarDiskMode_iff`, `MeasureTheory.polarDiskHilbertBasis`,
  `MeasureTheory.polarDiskHilbertBasis_def`, `MeasureTheory.polarDiskHilbertBasis_apply`:
  separated polar disk modes, inner-product factorization, orthonormal-basis characterization, and
  bundled Hilbert basis of `L²(B₁(0))`.
- `MeasureTheory.const_one_radialDiskMeasure_ne_zero`,
  `MeasureTheory.instNontrivialLpRadialDiskMeasure`,
  `MeasureTheory.not_dense_span_polarDiskMode_of_eq_zero`: non-degeneracy of `L²_r(0, 1)` and
  single-sector sharpness witness.

## References

* Nuutti Hyvönen, Lisa Schätzle, *Direct reconstruction for acoustic inverse Born scattering*,
  arXiv:2606.05977 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Rank-One Orthonormal Hilbert Basis of `HilbertSchmidtOp 𝕜 E F` -/

namespace HilbertBasis

open TauCeti TauCeti.HilbertSchmidtOp

/-- Hilbert–Schmidt inner product of a rank-one operator `h ⊗ y` with an arbitrary
`T : HilbertSchmidtOp 𝕜 E F` equals `⟪y, T h⟫_𝕜`. -/
theorem inner_hilbertSchmidtRankOne_left {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (h : E) (y : F) (T : HilbertSchmidtOp 𝕜 E F) :
    ⟪rankOne (𝕜 := 𝕜) h y, T⟫_𝕜 = ⟪y, T.toContinuousLinearMap h⟫_𝕜 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [inner_eq_tsum _ T b]
  have hterm (i : _) :
      ⟪(rankOne (𝕜 := 𝕜) h y).toContinuousLinearMap (b i), T.toContinuousLinearMap (b i)⟫_𝕜 =
        ⟪(ContinuousLinearMap.adjoint T.toContinuousLinearMap) y, b i⟫_𝕜 * ⟪b i, h⟫_𝕜 := by
    rw [toContinuousLinearMap_rankOne, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left, mul_comm]
  simp_rw [hterm]
  rw [b.tsum_inner_mul_inner, ContinuousLinearMap.adjoint_inner_left]

/-- Orthonormal Hilbert basis of `TauCeti.HilbertSchmidtOp 𝕜 E F` indexed by `κ × ι` and formed by
the rank-one operators `p ↦ rankOne (b p.2) (c p.1)` from Hilbert bases `b` of `E` and `c` of
`F`. -/
def hilbertSchmidtRankOne {𝕜 E F ι κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    HilbertBasis (κ × ι) 𝕜 (HilbertSchmidtOp 𝕜 E F) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun p : κ × ι ↦ rankOne (b p.2) (c p.1))
    (by
      classical
      rw [orthonormal_iff_ite]; intro p q
      rw [inner_rankOne, orthonormal_iff_ite.mp b.orthonormal q.2 p.2,
        orthonormal_iff_ite.mp c.orthonormal p.1 q.1]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp only [hpq, ↓reduceIte]; rw [Prod.ext_iff, not_and_or] at hpq
        rcases hpq with h1 | h2
        · simp [h1]
        · simp [Ne.symm h2])
    (by
      rw [Submodule.eq_bot_iff]; intro T hT
      have hzero_mat (m : κ) (j : ι) : ⟪c m, T.toContinuousLinearMap (b j)⟫_𝕜 = 0 := by
        have hmem := (Submodule.mem_orthogonal' _ T).mp hT (rankOne (b j) (c m))
          (Submodule.subset_span ⟨(m, j), rfl⟩)
        rwa [inner_eq_zero_symm, inner_hilbertSchmidtRankOne_left] at hmem
      have hzero_col (j : ι) : T.toContinuousLinearMap (b j) = 0 :=
        c.repr.injective <| lp.ext <| funext fun m ↦ by
          rw [HilbertBasis.repr_apply_apply, map_zero, FunLike.coe_zero, Pi.zero_apply,
            hzero_mat m j]
      exact OperatorGauge.Carrier.ext <| ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) <| by
          rintro _ ⟨j, rfl⟩; simp [hzero_col j])

/-- Definitional evaluation of `HilbertBasis.hilbertSchmidtRankOne`. -/
theorem hilbertSchmidtRankOne_def {𝕜 E F ι κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (p : κ × ι) :
    hilbertSchmidtRankOne b c p = rankOne (b p.2) (c p.1) := by
  rw [hilbertSchmidtRankOne, HilbertBasis.coe_mkOfOrthogonalEqBot]

@[simp, grind =]
theorem hilbertSchmidtRankOne_apply {𝕜 E F ι κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (p : κ × ι) :
    hilbertSchmidtRankOne b c p = rankOne (b p.2) (c p.1) :=
  hilbertSchmidtRankOne_def b c p

/-- Matrix-coefficient expansion of `T : HilbertSchmidtOp 𝕜 E F` in `hilbertSchmidtRankOne b c`:
the `(m, n)`-th coordinate equals `⟪c m, T (b n)⟫_𝕜`. -/
@[simp, grind =]
theorem hilbertSchmidtRankOne_repr_apply {𝕜 E F ι κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (T : HilbertSchmidtOp 𝕜 E F) (p : κ × ι) :
    (hilbertSchmidtRankOne b c).repr T p = ⟪c p.1, T.toContinuousLinearMap (b p.2)⟫_𝕜 := by
  rw [HilbertBasis.repr_apply_apply, hilbertSchmidtRankOne_apply, inner_hilbertSchmidtRankOne_left]

end HilbertBasis

/-
/-! ### 2. Radially Weighted Space `L²_r(0, 1)` and Polar Tensor Basis of `L²(B₁(0))` -/

namespace MeasureTheory

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Weighted radial measure `r dr` on `(0, 1) ⊆ ℝ`. -/
def radialDiskMeasure : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r)

/-- Definitional unfolding of `MeasureTheory.radialDiskMeasure`. -/
theorem radialDiskMeasure_def :
    radialDiskMeasure =
      (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal r) := by rfl

/-- Total mass of `radialDiskMeasure` equals `1 / 2` in `ℝ≥0∞`. -/
@[simp, grind =] theorem radialDiskMeasure_univ :
    radialDiskMeasure Set.univ = ENNReal.ofReal (1 / 2) := by
  rw [radialDiskMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (fun r : ℝ ↦ r) (Ioo (0 : ℝ) 1) volume :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun r : ℝ ↦ r) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp

/-- Real-valued total mass of `radialDiskMeasure` equals `1 / 2`. -/
@[simp, grind =] theorem radialDiskMeasure_real_univ : radialDiskMeasure.real Set.univ = 1 / 2 := by
  rw [Measure.real, radialDiskMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

/-- `radialDiskMeasure` is a finite measure on `ℝ`. -/
instance instIsFiniteMeasureRadialDiskMeasure : IsFiniteMeasure radialDiskMeasure :=
  ⟨by rw [radialDiskMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `radialDiskMeasure` is σ-finite. -/
instance instSigmaFiniteRadialDiskMeasure : SigmaFinite radialDiskMeasure := inferInstance

/-- `radialDiskMeasure` is s-finite. -/
instance instSFiniteRadialDiskMeasure : SFinite radialDiskMeasure := inferInstance

/-- Bochner integration against `radialDiskMeasure` equals integration on `(0, 1)` against
`r • f r`. -/
theorem integral_radialDiskMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ r, f r ∂radialDiskMeasure = ∫ r in Ioo (0 : ℝ) 1, r • f r := by
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal r) := measurable_id.ennreal_ofReal
  rw [radialDiskMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [ENNReal.toReal_ofReal hr.1.le]

/-- Almost-everywhere predicates for `radialDiskMeasure` coincide with Lebesgue a.e. predicates on
`(0, 1)`. -/
theorem ae_radialDiskMeasure_iff {P : ℝ → Prop} :
    (∀ᵐ r ∂radialDiskMeasure, P r) ↔ ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), P r := by
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal r) := measurable_id.ennreal_ofReal
  rw [radialDiskMeasure_def, ae_withDensity_iff hm]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hr _ ↦ hr⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hmem
  exact hr (ENNReal.ofReal_pos.mpr hmem.1).ne'

/-- Planar Lebesgue measure restricted to `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def unitDiskMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Definitional unfolding of `MeasureTheory.unitDiskMeasure`. -/
theorem unitDiskMeasure_def :
    unitDiskMeasure = volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by rfl

/-- Total mass of `unitDiskMeasure` equals `π` in `ℝ≥0∞`. -/
@[simp, grind =] theorem unitDiskMeasure_univ :
    unitDiskMeasure Set.univ = ENNReal.ofReal Real.pi := by
  rw [unitDiskMeasure_def, Measure.restrict_apply_univ, EuclideanSpace.volume_ball_fin_two]; simp

/-- Real-valued total mass of `unitDiskMeasure` equals `π`. -/
@[simp, grind =] theorem unitDiskMeasure_real_univ : unitDiskMeasure.real Set.univ = Real.pi := by
  rw [Measure.real, unitDiskMeasure_univ, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- `unitDiskMeasure` is a finite measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsFiniteMeasureUnitDiskMeasure : IsFiniteMeasure unitDiskMeasure :=
  ⟨by rw [unitDiskMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `unitDiskMeasure` is σ-finite. -/
instance instSigmaFiniteUnitDiskMeasure : SigmaFinite unitDiskMeasure := inferInstance

/-- `unitDiskMeasure` is s-finite. -/
instance instSFiniteUnitDiskMeasure : SFinite unitDiskMeasure := inferInstance

/-- Polar integration formula on the planar unit disk `B₁(0)`. -/
theorem integral_unitDiskMeasure_eq_radial_circle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f unitDiskMeasure) :
    ∫ y, f y ∂unitDiskMeasure =
      ∫ r in Ioo (0 : ℝ) 1,
        r • ∫ u, f (r • (u : EuclideanSpace ℝ (Fin 2))) ∂unitCircleMeasure := by
  have hf_on : IntegrableOn f (Metric.ball (0 : E2) 1) volume := hf
  rw [unitDiskMeasure_def, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf_on]
  have hdim : Module.finrank ℝ E2 - 1 = 1 := by simp
  simp_rw [hdim, pow_one, unitCircleMeasure_def]

private def polarSwapDisk (p : ℝ × S1) : E2 := p.1 • (p.2 : E2)

private lemma measurable_polarSwapDisk : Measurable polarSwapDisk :=
  (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).measurable

private lemma ae_fst_pos_radialDiskMeasure_prod :
    ∀ᵐ p ∂(radialDiskMeasure.prod unitCircleMeasure), 0 < p.1 := by
  have hr : ∀ᵐ r ∂radialDiskMeasure, 0 < r :=
    ae_radialDiskMeasure_iff.mpr ((ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ h.1)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
    (hr.mono fun _ hpos ↦ Eventually.of_forall fun _ ↦ hpos)

private lemma lintegral_unitDiskMeasure_eq_prod {g : E2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂unitDiskMeasure =
      ∫⁻ p, g (polarSwapDisk p) ∂(radialDiskMeasure.prod unitCircleMeasure) := by
  have hdim : Module.finrank ℝ E2 - 1 = 1 := by simp
  have hm_id : Measurable (fun r : ℝ ↦ ENNReal.ofReal r) := measurable_id.ennreal_ofReal
  rw [unitDiskMeasure_def, ← lintegral_indicator measurableSet_ball,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hg.indicator measurableSet_ball),
    hdim, ← unitCircleMeasure_def]
  have hinner (u : S1) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 1) *
          (Metric.ball (0 : E2) 1).indicator g (r • (u : E2))) =
        ∫⁻ r, g (r • (u : E2)) ∂radialDiskMeasure := by
    have hgu : Measurable (fun r : ℝ ↦ g (r • (u : E2))) :=
      hg.comp (continuous_id.smul continuous_const).measurable
    rw [radialDiskMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hm_id hgu,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hmem : r • (u : E2) ∈ Metric.ball (0 : E2) 1 ↔ r < 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
      rw [Set.indicator_of_mem (f := fun r ↦ ENNReal.ofReal (r ^ 1) *
        (Metric.ball (0 : E2) 1).indicator g (r • (u : E2))) (mem_Ioi.mpr hr)]
      by_cases hr1 : r < 1
      · rw [Set.indicator_of_mem (s := Ioo 0 1) ⟨hr, hr1⟩,
          Set.indicator_of_mem (s := Metric.ball (0 : E2) 1) (hmem.mpr hr1), pow_one, Pi.mul_apply]
      · rw [Set.indicator_of_notMem (s := Ioo 0 1) (fun h ↦ hr1 h.2),
          Set.indicator_of_notMem (s := Metric.ball (0 : E2) 1) (hmem.not.mpr hr1), mul_zero]
    · rw [Set.indicator_of_notMem (s := Ioi 0) hr,
        Set.indicator_of_notMem (s := Ioo 0 1) (fun h ↦ hr h.1)]
  simp_rw [hinner]
  exact (lintegral_prod_symm (fun p : ℝ × S1 ↦ g (polarSwapDisk p))
    (hg.comp measurable_polarSwapDisk).aemeasurable).symm

private lemma measurePreserving_polarSwapDisk :
    MeasurePreserving polarSwapDisk (radialDiskMeasure.prod unitCircleMeasure) unitDiskMeasure := by
  refine ⟨measurable_polarSwapDisk, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_polarSwapDisk hs,
    ← lintegral_indicator_one (hs.preimage measurable_polarSwapDisk),
    ← lintegral_indicator_one hs, lintegral_unitDiskMeasure_eq_prod (measurable_one.indicator hs)]
  rfl

private lemma measurePreserving_norm_unitDiskMeasure :
    MeasurePreserving (fun y : E2 ↦ ‖y‖)
      unitDiskMeasure (ENNReal.ofReal (2 * Real.pi) • radialDiskMeasure) := by
  refine ⟨continuous_norm.measurable, ?_⟩
  rw [← measurePreserving_polarSwapDisk.map_eq,
    Measure.map_map continuous_norm.measurable measurable_polarSwapDisk]
  have hae : ((fun y : E2 ↦ ‖y‖) ∘ polarSwapDisk) =ᵐ[
      radialDiskMeasure.prod unitCircleMeasure] Prod.fst := by
    filter_upwards [ae_fst_pos_radialDiskMeasure_prod] with p hp
    have hu : ‖(p.2 : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    simp [polarSwapDisk, norm_smul, hu, Real.norm_of_nonneg hp.le]
  rw [Measure.map_congr hae, Measure.map_fst_prod, unitCircleMeasure_univ]

private lemma memLp_polarDiskSingleMode (j : ℤ) (ρ : Lp ℂ 2 radialDiskMeasure) :
    MemLp (fun y : E2 ↦ planarAngularMode j y * ρ ‖y‖) 2 unitDiskMeasure := by
  have hρ_comp : MemLp (fun y : E2 ↦ ρ ‖y‖) 2 unitDiskMeasure :=
    ((Lp.memLp ρ).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      measurePreserving_norm_unitDiskMeasure
  exact (hρ_comp.norm.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
    ((measurable_planarAngularMode j).aestronglyMeasurable.mul hρ_comp.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by rw [norm_mul, norm_planarAngularMode])

private def polarDiskSingleMode (j : ℤ) (ρ : Lp ℂ 2 radialDiskMeasure) : Lp ℂ 2 unitDiskMeasure :=
  (memLp_polarDiskSingleMode j ρ).toLp (fun y ↦ planarAngularMode j y * ρ ‖y‖)

private lemma coeFn_polarDiskSingleMode (j : ℤ) (ρ : Lp ℂ 2 radialDiskMeasure) :
    ∀ᵐ y ∂unitDiskMeasure, polarDiskSingleMode j ρ y = planarAngularMode j y * ρ ‖y‖ :=
  (memLp_polarDiskSingleMode j ρ).coeFn_toLp.mono fun _ h ↦ h

private lemma inner_polarDiskSingleMode (j₁ j₂ : ℤ) (ρ₁ ρ₂ : Lp ℂ 2 radialDiskMeasure) :
    ⟪polarDiskSingleMode j₁ ρ₁, polarDiskSingleMode j₂ ρ₂⟫_ℂ =
      if j₁ = j₂ then ⟪ρ₁, ρ₂⟫_ℂ else 0 := by
  let g : E2 → ℂ := fun y ↦ ⟪planarAngularMode j₁ y * ρ₁ ‖y‖, planarAngularMode j₂ y * ρ₂ ‖y‖⟫_ℂ
  have hae : (fun y ↦ ⟪polarDiskSingleMode j₁ ρ₁ y, polarDiskSingleMode j₂ ρ₂ y⟫_ℂ) =ᵐ[
      unitDiskMeasure] g := by
    filter_upwards [coeFn_polarDiskSingleMode j₁ ρ₁, coeFn_polarDiskSingleMode j₂ ρ₂] with y h₁ h₂
    dsimp only [g]; rw [h₁, h₂]
  have hint : Integrable g unitDiskMeasure :=
    (L2.integrable_inner (polarDiskSingleMode j₁ ρ₁) (polarDiskSingleMode j₂ ρ₂)).congr hae
  rw [L2.inner_def, integral_congr_ae hae, integral_unitDiskMeasure_eq_radial_circle hint]
  have hortho : ∫ u, ⟪circleFourierFun j₁ u, circleFourierFun j₂ u⟫_ℂ ∂unitCircleMeasure =
      if j₁ = j₂ then (1 : ℂ) else 0 := by
    have hbasis := orthonormal_iff_ite.mp circleFourierBasis.orthonormal j₁ j₂
    rw [L2.inner_def] at hbasis; rw [← hbasis]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_circleFourierBasis j₁, coeFn_circleFourierBasis j₂] with u hu₁ hu₂
    rw [hu₁, hu₂]
  have hslice : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ u, g (r • (u : E2)) ∂unitCircleMeasure =
        (if j₁ = j₂ then (1 : ℂ) else 0) * ⟪ρ₁ r, ρ₂ r⟫_ℂ := fun r hr ↦ by
    have hpt (u : S1) : g (r • (u : E2)) =
        ⟪circleFourierFun j₁ u, circleFourierFun j₂ u⟫_ℂ * ⟪ρ₁ r, ρ₂ r⟫_ℂ := by
      have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hnorm : ‖r • (u : E2)‖ = r := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.1.le]
      dsimp only [g]
      rw [hnorm, planarAngularMode_smul_of_pos j₁ hr.1, planarAngularMode_smul_of_pos j₂ hr.1,
        ← circleFourierFun_def, ← circleFourierFun_def]
      simp only [RCLike.inner_apply, map_mul]; ring
    simp_rw [hpt]; rw [integral_mul_const, hortho]
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hslice r hr]]
  split_ifs with hjj
  · subst hjj; simp_rw [one_mul]; rw [← integral_radialDiskMeasure, ← L2.inner_def]
  · simp

/-- Separated polar disk mode `(j, k) ↦ (y ↦ planarAngularMode j y * R j k ‖y‖)` in `L²(B₁(0))`
associated to a family `R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure` of radial functions. -/
def polarDiskMode (R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure) (j : ℤ) (k : ℕ) :
    Lp ℂ 2 unitDiskMeasure := polarDiskSingleMode j (R j k)

/-- Almost-everywhere evaluation of `polarDiskMode R j k` on `B₁(0)`. -/
theorem coeFn_polarDiskMode (R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure) (j : ℤ) (k : ℕ) :
    ∀ᵐ y ∂unitDiskMeasure, polarDiskMode R j k y = planarAngularMode j y * R j k ‖y‖ :=
  coeFn_polarDiskSingleMode j (R j k)

/-- Inner product factorization for `polarDiskMode`. -/
theorem inner_polarDiskMode (R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure) (j₁ j₂ : ℤ) (k₁ k₂ : ℕ) :
    ⟪polarDiskMode R j₁ k₁, polarDiskMode R j₂ k₂⟫_ℂ =
      if j₁ = j₂ then ⟪R j₁ k₁, R j₁ k₂⟫_ℂ else 0 := by
  rw [polarDiskMode, polarDiskMode, inner_polarDiskSingleMode]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma dense_span_range_iff_forall_inner_eq_zero {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v : ι → H) :
    Dense (Submodule.span ℂ (Set.range v) : Set H) ↔
      ∀ x : H, (∀ i : ι, ⟪v i, x⟫_ℂ = 0) → x = 0 := by
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  rw [S.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  constructor
  · intro horth x hx
    have hle : S ≤ (ℂ ∙ x)ᗮ := Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ by
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, hx i]
    have hcl : S.topologicalClosure ≤ (ℂ ∙ x)ᗮ :=
      S.topologicalClosure_minimal hle (Submodule.isClosed_orthogonal _)
    refine horth x ((Submodule.mem_orthogonal' _ x).mpr fun y hy ↦ ?_)
    rw [inner_eq_zero_symm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hcl hy)
  · intro h x hx
    refine h x fun i ↦ ?_
    have hxi := (Submodule.mem_orthogonal' _ x).mp hx (v i)
      (S.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩))
    rwa [inner_eq_zero_symm] at hxi

/-- Orthonormality of `(polarDiskMode R j k)_{(j, k) ∈ ℤ × ℕ}` in `L²(B₁(0))` is equivalent to
orthonormality of `(R j k)_{k ∈ ℕ}` in `L²_r(0, 1)` for every `j : ℤ`. -/
theorem orthonormal_polarDiskMode_iff (R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure) :
    Orthonormal ℂ (fun p : ℤ × ℕ ↦ polarDiskMode R p.1 p.2) ↔
      ∀ j : ℤ, Orthonormal ℂ (R j) := by
  simp_rw [orthonormal_iff_ite]
  constructor
  · intro h j k₁ k₂; simpa [inner_polarDiskMode] using h (j, k₁) (j, k₂)
  · intro h p q; rw [inner_polarDiskMode]
    by_cases hpq : p.1 = q.1
    · rcases p with ⟨j₁, k₁⟩; rcases q with ⟨j₂, k₂⟩
      dsimp only at hpq ⊢; subst hpq; simpa using h j₁ k₁ k₂
    · have hpq' : p ≠ q := fun heq ↦ hpq (congrArg Prod.fst heq)
      simp [hpq, hpq']

/-- Span density of `(polarDiskMode R j k)_{(j, k) ∈ ℤ × ℕ}` in `L²(B₁(0))` is equivalent to span
density of `(R j k)_{k ∈ ℕ}` in `L²_r(0, 1)` for every `j : ℤ`. -/
theorem dense_span_polarDiskMode_iff (R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure) :
    Dense (Submodule.span ℂ (Set.range fun p : ℤ × ℕ ↦ polarDiskMode R p.1 p.2) :
      Set (Lp ℂ 2 unitDiskMeasure)) ↔
      ∀ j : ℤ, Dense (Submodule.span ℂ (Set.range (R j)) : Set (Lp ℂ 2 radialDiskMeasure)) := by
  simp_rw [dense_span_range_iff_forall_inner_eq_zero]
  constructor
  · intro hd j ρ hρ
    have h0 : polarDiskSingleMode j ρ = 0 := hd (polarDiskSingleMode j ρ) fun p ↦ by
      rw [polarDiskMode, inner_polarDiskSingleMode]
      split_ifs with hjp
      · subst hjp; exact hρ p.2
      · rfl
    have hi := inner_polarDiskSingleMode j j ρ ρ
    simp only [↓reduceIte, h0, inner_zero_left] at hi
    exact inner_self_eq_zero.mp hi.symm
  · intro hd f hf
    let J : Lp ℂ 2 unitDiskMeasure →ₗᵢ[ℂ] Lp ℂ 2 (radialDiskMeasure.prod unitCircleMeasure) :=
      Lp.compMeasurePreservingₗᵢ (p := 2) ℂ polarSwapDisk measurePreserving_polarSwapDisk
    let F : Lp ℂ 2 (radialDiskMeasure.prod unitCircleMeasure) := J f
    have hcj_zero (j : ℤ) : ∀ᵐ r ∂radialDiskMeasure,
        ∫ u, conj (circleFourierFun j u) * F (r, u) ∂unitCircleMeasure = 0 := by
      let G : ℝ × S1 → ℂ := fun p ↦ conj (circleFourierFun j p.2) * F p
      have hG_memLp : MemLp G 2 (radialDiskMeasure.prod unitCircleMeasure) :=
        ((Lp.memLp F).norm.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
          ((Complex.continuous_conj.comp ((continuous_circleFourierFun j).comp
            continuous_snd)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
          (Eventually.of_forall fun p ↦ by simp [G, norm_circleFourierFun])
      let cj : ℝ → ℂ := fun r ↦ ∫ u, G (r, u) ∂unitCircleMeasure
      have hcj_aesm : AEStronglyMeasurable cj radialDiskMeasure :=
        (hG_memLp.integrable one_le_two).aestronglyMeasurable.integral_prod_right'
      have hcj_memLp : MemLp cj 2 radialDiskMeasure := by
        rw [memLp_iff_eLpNorm_of_isFiniteMeasure]
        have hslice_le : ∀ᵐ r ∂radialDiskMeasure,
            ‖cj r‖ₑ ≤ eLpNorm (fun u ↦ F (r, u)) 2 unitCircleMeasure := by
          filter_upwards [(Lp.memLp F).ae_memLp_prod_right] with r hr
          have heq_inner : cj r = ⟪circleFourierBasis j, hr.toLp (fun u ↦ F (r, u))⟫_ℂ := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [coeFn_circleFourierBasis j, hr.coeFn_toLp] with u hu₁ hu₂
            simp only [G, RCLike.inner_apply, hu₁, hu₂]; ring
          have hle_enn := ENNReal.ofReal_le_ofReal <|
            (heq_inner ▸ norm_inner_le_norm _ _).trans_eq
              (by rw [circleFourierBasis.orthonormal.1 j, one_mul])
          rwa [ofReal_norm, Lp.norm_toLp, ENNReal.ofReal_toReal hr.eLpNorm_ne_top] at hle_enn
        calc eLpNorm cj 2 radialDiskMeasure
            ≤ eLpNorm (fun r ↦ eLpNorm (fun u ↦ F (r, u)) 2 unitCircleMeasure) 2
                radialDiskMeasure := eLpNorm_mono_eNorm_ae hcj_aesm hslice_le
          _ = eLpNorm F 2 (radialDiskMeasure.prod unitCircleMeasure) :=
              (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable F)).symm
          _ < ∞ := Lp.eLpNorm_lt_top F
      have hcj_Lp_zero : hcj_memLp.toLp cj = 0 := hd j (hcj_memLp.toLp cj) fun k ↦ by
        let M : Lp ℂ 2 (radialDiskMeasure.prod unitCircleMeasure) := J (polarDiskMode R j k)
        have hM_coe : ⇑M =ᵐ[radialDiskMeasure.prod unitCircleMeasure]
            fun p ↦ circleFourierFun j p.2 * R j k p.1 := by
          have h1 := Lp.coeFn_compMeasurePreserving (polarDiskMode R j k)
            measurePreserving_polarSwapDisk
          have h2 := measurePreserving_polarSwapDisk.quasiMeasurePreserving.ae_eq_comp
            (coeFn_polarDiskMode R j k)
          filter_upwards [h1, h2, ae_fst_pos_radialDiskMeasure_prod] with p hp1 hp2 hp_pos
          have hu : ‖(p.2 : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
          have hnorm : ‖polarSwapDisk p‖ = p.1 := by
            simp [polarSwapDisk, norm_smul, hu, Real.norm_of_nonneg hp_pos.le]
          dsimp only [Function.comp_def] at hp1 hp2
          change (Lp.compMeasurePreserving polarSwapDisk measurePreserving_polarSwapDisk
            (polarDiskMode R j k)) p = _
          rw [hp1, hp2, hnorm, polarSwapDisk, planarAngularMode_smul_of_pos j hp_pos,
            circleFourierFun_def]
        have hMF_ae : (fun p : ℝ × S1 ↦ conj (R j k p.1) * G p) =ᵐ[
            radialDiskMeasure.prod unitCircleMeasure] fun p ↦ ⟪M p, F p⟫_ℂ := by
          filter_upwards [hM_coe] with p hp
          simp only [G, RCLike.inner_apply, hp, map_mul]; ring
        have hMF_int : Integrable (fun p : ℝ × S1 ↦ conj (R j k p.1) * G p)
            (radialDiskMeasure.prod unitCircleMeasure) :=
          (L2.integrable_inner M F).congr hMF_ae.symm
        have hcongr_r : ∫ r, ⟪R j k r, hcj_memLp.toLp cj r⟫_ℂ ∂radialDiskMeasure =
            ∫ r, ∫ u, conj (R j k r) * G (r, u) ∂unitCircleMeasure ∂radialDiskMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hcj_memLp.coeFn_toLp] with r hr
          simp only [RCLike.inner_apply, hr, cj]; rw [mul_comm, ← integral_const_mul]
        rw [L2.inner_def, hcongr_r, ← integral_prod _ hMF_int, integral_congr_ae hMF_ae,
          ← L2.inner_def, J.inner_map_map]
        exact hf (j, k)
      filter_upwards [hcj_memLp.coeFn_toLp, Lp.coeFn_zero ℂ 2 radialDiskMeasure] with r hr h0
      have hr' : (hcj_memLp.toLp cj) r =
          ∫ u, conj (circleFourierFun j u) * F (r, u) ∂unitCircleMeasure := hr
      rw [← hr', hcj_Lp_zero, h0, Pi.zero_apply]
    have hslice_zero : ∀ᵐ r ∂radialDiskMeasure,
        eLpNorm (fun u ↦ F (r, u)) 2 unitCircleMeasure = 0 := by
      filter_upwards [(Lp.memLp F).ae_memLp_prod_right, ae_all_iff.mpr hcj_zero] with r hr hall_r
      have htoLp_zero : hr.toLp (fun u ↦ F (r, u)) = 0 := by
        refine circleFourierBasis.repr.injective <| lp.ext <| funext fun j ↦ ?_
        rw [circleFourierBasis_repr_apply, map_zero, FunLike.coe_zero, Pi.zero_apply, ← hall_r j]
        refine integral_congr_ae ?_
        filter_upwards [hr.coeFn_toLp] with u hu
        have hu' : (hr.toLp (fun u ↦ F (r, u))) u = F (r, u) := hu
        rw [hu']
      have hnorm0 : ‖hr.toLp (fun u ↦ F (r, u))‖ = 0 := by simp [htoLp_zero]
      rw [Lp.norm_toLp, ENNReal.toReal_eq_zero_iff] at hnorm0
      exact hnorm0.resolve_right hr.eLpNorm_ne_top
    have heLpF : eLpNorm F 2 (radialDiskMeasure.prod unitCircleMeasure) = 0 := by
      rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable F)]
      simpa using eLpNorm_congr_ae (p := 2) hslice_zero
    have hF_norm : ‖F‖ = 0 := by rw [Lp.norm_def, heLpF, ENNReal.toReal_zero]
    exact norm_eq_zero.mp ((J.norm_map f).symm.trans hF_norm)

/-- **Polar tensor basis theorem on `B₁(0)`**: `(polarDiskMode R j k)_{(j, k) ∈ ℤ × ℕ}` is
orthonormal with dense linear span in `Lp ℂ 2 unitDiskMeasure` iff `(R j k)_{k ∈ ℕ}` is orthonormal
with dense linear span in `Lp ℂ 2 radialDiskMeasure` for every `j : ℤ`. -/
theorem orthonormal_dense_polarDiskMode_iff (R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure) :
    (Orthonormal ℂ (fun p : ℤ × ℕ ↦ polarDiskMode R p.1 p.2) ∧
      Dense (Submodule.span ℂ (Set.range fun p : ℤ × ℕ ↦ polarDiskMode R p.1 p.2) :
        Set (Lp ℂ 2 unitDiskMeasure))) ↔
      ∀ j : ℤ, Orthonormal ℂ (R j) ∧
        Dense (Submodule.span ℂ (Set.range (R j)) : Set (Lp ℂ 2 radialDiskMeasure)) := by
  rw [orthonormal_polarDiskMode_iff, dense_span_polarDiskMode_iff, forall_and]

/-- Bundled orthonormal Hilbert basis of `Lp ℂ 2 unitDiskMeasure` from radial Hilbert bases of
`L²_r(0, 1)`. -/
def polarDiskHilbertBasis (b : ℤ → HilbertBasis ℕ ℂ (Lp ℂ 2 radialDiskMeasure)) :
    HilbertBasis (ℤ × ℕ) ℂ (Lp ℂ 2 unitDiskMeasure) :=
  HilbertBasis.mk (v := fun p : ℤ × ℕ ↦ polarDiskMode (fun j k ↦ b j k) p.1 p.2)
    ((orthonormal_polarDiskMode_iff (fun j k ↦ b j k)).mpr fun j ↦ (b j).orthonormal)
    (Submodule.dense_iff_topologicalClosure_eq_top.mp
      ((dense_span_polarDiskMode_iff (fun j k ↦ b j k)).mpr fun j ↦
        Submodule.dense_iff_topologicalClosure_eq_top.mpr (b j).dense_span)).ge

/-- Definitional evaluation of `MeasureTheory.polarDiskHilbertBasis`. -/
theorem polarDiskHilbertBasis_def
    (b : ℤ → HilbertBasis ℕ ℂ (Lp ℂ 2 radialDiskMeasure)) (p : ℤ × ℕ) :
    polarDiskHilbertBasis b p = polarDiskMode (fun j k ↦ b j k) p.1 p.2 := by
  rw [polarDiskHilbertBasis, HilbertBasis.coe_mk]

@[simp, grind =]
theorem polarDiskHilbertBasis_apply
    (b : ℤ → HilbertBasis ℕ ℂ (Lp ℂ 2 radialDiskMeasure)) (p : ℤ × ℕ) :
    polarDiskHilbertBasis b p = polarDiskMode (fun j k ↦ b j k) p.1 p.2 :=
  polarDiskHilbertBasis_def b p

/-- Positive non-degeneracy witness on `L²_r(0, 1)`: the constant function `1` is nonzero. -/
theorem const_one_radialDiskMeasure_ne_zero : Lp.const 2 radialDiskMeasure (1 : ℂ) ≠ 0 := by
  intro h0
  let c₁ : Lp ℂ 2 radialDiskMeasure := Lp.const 2 radialDiskMeasure (1 : ℂ)
  have hinner0 : ⟪c₁, c₁⟫_ℂ = 0 := by rw [show c₁ = 0 from h0, inner_zero_left]
  have hinner_half : ⟪c₁, c₁⟫_ℂ = (1 / 2 : ℂ) := by
    rw [L2.inner_def]
    have hcongr : ∫ r, ⟪c₁ r, c₁ r⟫_ℂ ∂radialDiskMeasure =
        ∫ _ : ℝ, (1 : ℂ) ∂radialDiskMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 radialDiskMeasure (1 : ℂ)] with r hr
      have hr' : c₁ r = (1 : ℂ) := hr
      change ⟪c₁ r, c₁ r⟫_ℂ = 1
      rw [hr']; simp
    rw [hcongr, integral_const, radialDiskMeasure_real_univ, Complex.real_smul]; push_cast; ring
  rw [hinner_half] at hinner0; norm_num at hinner0

/-- `Lp ℂ 2 radialDiskMeasure` is nontrivial. -/
instance instNontrivialLpRadialDiskMeasure : Nontrivial (Lp ℂ 2 radialDiskMeasure) :=
  ⟨⟨Lp.const 2 radialDiskMeasure (1 : ℂ), 0, const_one_radialDiskMeasure_ne_zero⟩⟩

/-- Negative sharpness benchmark: if a single angular sector `j : ℤ` has `R j = 0`, then the linear
span of `(polarDiskMode R p.1 p.2)` fails to be dense in `Lp ℂ 2 unitDiskMeasure`. -/
theorem not_dense_span_polarDiskMode_of_eq_zero {R : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure} {j : ℤ}
    (hj : ∀ k : ℕ, R j k = 0) :
    ¬ Dense (Submodule.span ℂ (Set.range fun p : ℤ × ℕ ↦ polarDiskMode R p.1 p.2) :
      Set (Lp ℂ 2 unitDiskMeasure)) := by
  intro hd
  have hdj := (dense_span_polarDiskMode_iff R).mp hd j
  rw [dense_span_range_iff_forall_inner_eq_zero] at hdj
  exact const_one_radialDiskMeasure_ne_zero (hdj _ fun k ↦ by simp [hj k])

end MeasureTheory
-/
