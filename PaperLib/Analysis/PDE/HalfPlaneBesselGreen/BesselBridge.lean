module

public import PaperLib.Analysis.PDE.HalfPlaneBesselGreen.Operator
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Basic

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Function.Lp.CastMeasure

/-!
# Canonical Bessel Kernel, Convolution, and Sobolev Bridges for the Half-Plane Potential

Bridges `PDE.besselGreenHalfPlane` and `PDE.besselPotentialHalfPlane` onto the canonical Bessel
kernel `TauCeti.besselKernel 2`, whole-plane `L^q` convolution `TauCeti.convolutionLp` via the odd
reflection extension `PDE.halfPlaneOddExtend`, Mathlib's Bessel potential space
`BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ 2 2` (`H^{2}(ℝ²)`), and `TauCeti.Wkp`.

## Main declarations

* `PDE.besselGreenHalfPlane_eq_besselKernel`: expresses `besselGreenHalfPlane x y` in terms of
  `TauCeti.besselKernel 2`.
* `PDE.besselPotentialHalfPlane_eq_integral_besselKernel`: rescaled half-plane integral
  representation of `besselPotentialHalfPlane ω x` against `TauCeti.besselKernel 2`.
* `PDE.halfPlaneOddExtend`, `PDE.halfPlaneOddExtend_def`, `PDE.halfPlaneOddExtend_of_pos`,
  `PDE.halfPlaneOddExtend_of_neg`, `PDE.halfPlaneOddExtend_of_zero`,
  `PDE.halfPlaneOddExtend_reflectSecond`, `PDE.memLp_halfPlaneOddExtend`: odd reflection
  extension from `upperHalfPlane` across `{x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}` and its
  `MemLp` transfer.
* `PDE.besselPotentialHalfPlane_eq_integral_besselKernel_whole`,
  `PDE.besselPotentialHalfPlane_eq_convolutionLp`, `PDE.memLp_besselPotentialHalfPlane`:
  whole-plane convolution identity with `TauCeti.besselKernel 2` and `TauCeti.convolutionLp`, and
  global `L^q(ℝ²)` membership for `1 ≤ q < ∞`.
* `PDE.besselPotential_toTemperedDistribution_besselPotentialHalfPlane`,
  `PDE.memSobolev_besselPotentialHalfPlane`, `PDE.besselPotentialHalfPlaneBesselCLM`,
  `PDE.toLp_besselPotentialHalfPlaneBesselCLM`,
  `PDE.coeFn_toLp_besselPotentialHalfPlaneBesselCLM`,
  `PDE.toDistr_besselPotentialHalfPlaneBesselCLM`,
  `PDE.exists_wkp_value_eq_besselPotentialHalfPlane`:
  tempered-distribution Bessel potential identity, continuous embedding `L²(Π) →L[ℝ] H^{2}(ℝ²)`,
  and `TauCeti.Wkp` regularity on `ℝ²`.

## References

* Shanfa Lai, Guolin Qin, Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
  Quasi-Geostrophic Shallow-Water Equations*, arXiv:2206.02174 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Real Topology

namespace PDE

private def planarProdEquivBridge : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma planarProdEquivBridge_apply (p : ℝ × ℝ) :
    planarProdEquivBridge p = !₂[p.1, p.2] := rfl

private lemma volume_preserving_planarProdEquivBridge :
    MeasurePreserving planarProdEquivBridge volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- Exact expression of `besselGreenHalfPlane x y` in terms of `TauCeti.besselKernel 2`. -/
theorem besselGreenHalfPlane_eq_besselKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    besselGreenHalfPlane x y =
      ((2 * π) ^ 2)⁻¹ *
        (TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - (2 * π)⁻¹ • y) -
          TauCeti.besselKernel 2 ((2 * π)⁻¹ • reflectSecond x - (2 * π)⁻¹ • y)) := by
  rw [besselGreenHalfPlane_def, heatResolventKernel_one_eq_besselKernel,
    heatResolventKernel_one_eq_besselKernel, smul_sub, smul_sub, mul_sub]

/-- Rescaled half-plane representation of `besselPotentialHalfPlane ω x` against
`TauCeti.besselKernel 2`, using the exact Jacobian `(2 * π) ^ 2` of `u ↦ (2 * π) • u`. -/
theorem besselPotentialHalfPlane_eq_integral_besselKernel
    (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane ω x =
      ∫ u in upperHalfPlane,
        (TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - u) -
          TauCeti.besselKernel 2 ((2 * π)⁻¹ • reflectSecond x - u)) *
          ω ((2 * π) • u) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hsmul_set : (2 * π) • upperHalfPlane = upperHalfPlane := by
    ext y
    simp only [mem_smul_set, mem_upperHalfPlane_iff]
    refine ⟨?_, fun hy ↦ ⟨(2 * π)⁻¹ • y, ?_, smul_inv_smul₀ hpi.ne' y⟩⟩
    · rintro ⟨u, hu, rfl⟩; simp [mul_pos hpi hu]
    · simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hpi) hy
  have hchg := Measure.setIntegral_comp_smul_of_pos
    (μ := volume) (fun y : EuclideanSpace ℝ (Fin 2) ↦ besselGreenHalfPlane x y * ω y)
    upperHalfPlane hpi
  rw [hsmul_set, show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp, smul_eq_mul] at hchg
  rw [besselPotentialHalfPlane_def,
    show (∫ y in upperHalfPlane, besselGreenHalfPlane x y * ω y) =
      (2 * π) ^ 2 * ∫ u in upperHalfPlane,
        besselGreenHalfPlane x ((2 * π) • u) * ω ((2 * π) • u) by
      rw [hchg, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul],
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun u _ ↦ ?_
  rw [besselGreenHalfPlane_eq_besselKernel, inv_smul_smul₀ hpi.ne',
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Odd reflection extension of `ω` across `{y : EuclideanSpace ℝ (Fin 2) | y 1 = 0}`:
equals `ω x` for `x 1 > 0`, `-ω (reflectSecond x)` for `x 1 < 0`, and `0` on `{x 1 = 0}`. -/
def halfPlaneOddExtend (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < x 1 then ω x else if x 1 < 0 then -ω (reflectSecond x) else 0

/-- Unapplied formula for `halfPlaneOddExtend`. -/
theorem halfPlaneOddExtend_def (ω : EuclideanSpace ℝ (Fin 2) → ℝ) :
    halfPlaneOddExtend ω = fun x ↦
      if 0 < x 1 then ω x else if x 1 < 0 then -ω (reflectSecond x) else 0 := by rfl

@[simp, grind =]
theorem halfPlaneOddExtend_of_pos (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) :
    halfPlaneOddExtend ω x = ω x := by
  rw [halfPlaneOddExtend, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem halfPlaneOddExtend_of_neg (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 < 0) :
    halfPlaneOddExtend ω x = -ω (reflectSecond x) := by
  rw [halfPlaneOddExtend, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem halfPlaneOddExtend_of_zero (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    halfPlaneOddExtend ω x = 0 := by
  simp [halfPlaneOddExtend, hx]

@[simp, grind =]
theorem halfPlaneOddExtend_reflectSecond (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneOddExtend ω (reflectSecond x) = -halfPlaneOddExtend ω x := by
  rcases lt_trichotomy (x 1) 0 with hlt | heq | hgt
  · rw [halfPlaneOddExtend_of_pos ω (by simp [hlt]), halfPlaneOddExtend_of_neg ω hlt, neg_neg]
  · rw [halfPlaneOddExtend_of_zero ω (by simp [heq]), halfPlaneOddExtend_of_zero ω heq, neg_zero]
  · rw [halfPlaneOddExtend_of_neg ω (by simp [hgt]), reflectSecond_reflectSecond,
      halfPlaneOddExtend_of_pos ω hgt]

private lemma volume_eq_restrict_halves :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      volume.restrict upperHalfPlane + volume.restrict {x | x 1 < 0} := by
  have hmZ : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      measurable_const
  have hmL : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const).measurableSet
  have hZ0 : volume {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} = 0 := by
    rw [← volume_preserving_planarProdEquivBridge.map_eq,
      Measure.map_apply planarProdEquivBridge.measurable hmZ,
      show planarProdEquivBridge ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} =
        univ ×ˢ ({0} : Set ℝ) by
        ext ⟨a, b⟩; simp [planarProdEquivBridge_apply],
      Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have huniv : (upperHalfPlane ∪ {x | x 1 < 0}) ∪ {x | x 1 = 0} = univ := by
    ext x
    simp only [mem_union, mem_upperHalfPlane_iff, Set.mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy 0 (x 1) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  calc (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      = volume.restrict univ := Measure.restrict_univ.symm
    _ = volume.restrict ((upperHalfPlane ∪ {x | x 1 < 0}) ∪ {x | x 1 = 0}) := by rw [huniv]
    _ = volume.restrict (upperHalfPlane ∪ {x | x 1 < 0}) +
          volume.restrict {x | x 1 = 0} :=
        Measure.restrict_union (Set.disjoint_left.mpr fun x hx (hz : x 1 = 0) ↦ by
          rcases hx with hx1 | (hx2 : x 1 < 0)
          · linarith [mem_upperHalfPlane_iff.mp hx1]
          · linarith) hmZ
    _ = volume.restrict upperHalfPlane + volume.restrict {x | x 1 < 0} := by
        rw [Measure.restrict_eq_zero.mpr hZ0, add_zero,
          Measure.restrict_union (Set.disjoint_left.mpr fun x hx1 (hx2 : x 1 < 0) ↦ by
            linarith [mem_upperHalfPlane_iff.mp hx1]) hmL]

/-- `MemLp` transfer for `halfPlaneOddExtend` from `upperHalfPlane` to `ℝ²`. -/
theorem memLp_halfPlaneOddExtend {ω : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hω : MemLp ω p (volume.restrict upperHalfPlane)) :
    MemLp (halfPlaneOddExtend ω) p volume := by
  have hU : MemLp (halfPlaneOddExtend ω) p (volume.restrict upperHalfPlane) :=
    hω.ae_eq (ae_restrict_of_forall_mem measurableSet_upperHalfPlane
      fun x hx ↦ (halfPlaneOddExtend_of_pos ω (mem_upperHalfPlane_iff.mp hx)).symm)
  have hR : MemLp (fun x ↦ halfPlaneOddExtend ω (reflectSecond x)) p
      (volume.restrict upperHalfPlane) :=
    hU.neg.ae_eq (Eventually.of_forall fun x ↦ (halfPlaneOddExtend_reflectSecond ω x).symm)
  have hL : MemLp (halfPlaneOddExtend ω) p (volume.restrict {x | x 1 < 0}) := by
    have hmap : Measure.map reflectSecond (volume.restrict {x | x 1 < 0}) =
        volume.restrict upperHalfPlane := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply reflectSecond.continuous.measurable hs,
        Measure.restrict_apply (reflectSecond.continuous.measurable hs),
        Measure.restrict_apply hs,
        show reflectSecond ⁻¹' s ∩ {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} =
          reflectSecond ⁻¹' (s ∩ upperHalfPlane) by ext x; simp,
        ← Measure.map_apply reflectSecond.continuous.measurable
          (hs.inter measurableSet_upperHalfPlane),
        measurePreserving_reflectSecond.map_eq]
    rw [← hmap] at hR
    exact (reflectSecond.toHomeomorph.measurableEmbedding.memLp_map_measure_iff.mp hR).ae_eq
      (Eventually.of_forall fun x ↦ by simp)
  rw [volume_eq_restrict_halves]
  exact hU.add_measure hL

private lemma memLp_comp_smul_plane {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ≥0∞}
    (hf : MemLp f q volume) {R : ℝ} (hR : R ≠ 0) :
    MemLp (fun u : EuclideanSpace ℝ (Fin 2) ↦ f (R • u)) q volume := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smul (Units.mk0 R hR)).toMeasurableEquiv
  change MemLp (f ∘ e) q volume
  rw [← e.memLp_map_measure_iff,
    show Measure.map e volume =
      ENNReal.ofReal |(R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))⁻¹| • volume from
      Measure.map_addHaar_smul volume hR]
  exact hf.smul_measure ENNReal.ofReal_ne_top

private lemma integral_eq_add_halves {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f volume) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x =
      (∫ x in upperHalfPlane, f x) + ∫ x in upperHalfPlane, f (reflectSecond x) := by
  calc ∫ x : EuclideanSpace ℝ (Fin 2), f x
      = ∫ x, f x ∂(volume.restrict upperHalfPlane + volume.restrict {x | x 1 < 0}) := by
        rw [← volume_eq_restrict_halves]
    _ = (∫ x in upperHalfPlane, f x) + ∫ x in {x | x 1 < 0}, f x :=
        integral_add_measure hf.integrableOn hf.integrableOn
    _ = (∫ x in upperHalfPlane, f x) + ∫ x in upperHalfPlane, f (reflectSecond x) := by
        congr 1
        have h := measurePreserving_reflectSecond.setIntegral_preimage_emb
          reflectSecond.toHomeomorph.measurableEmbedding (fun x ↦ f (reflectSecond x))
          upperHalfPlane
        rw [show reflectSecond ⁻¹' upperHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} by
          ext x; simp] at h
        simpa only [reflectSecond_reflectSecond] using h

private lemma besselKernel2_reflectSecond (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.besselKernel 2 (reflectSecond z) = TauCeti.besselKernel 2 z := by
  have h1 := heatResolventKernel_one_eq_besselKernel ((2 * π) • reflectSecond z)
  have h2 := heatResolventKernel_one_eq_besselKernel ((2 * π) • z)
  rw [inv_smul_smul₀ (by positivity)] at h1 h2
  have h3 : TauCeti.heatResolventKernel 1 ((2 * π) • reflectSecond z) =
      TauCeti.heatResolventKernel 1 ((2 * π) • z) := by
    rw [← map_smul, heatResolventKernel_reflectSecond]
  rw [h1, h2] at h3
  exact mul_left_cancel₀ (by positivity : ((2 * π) ^ 2)⁻¹ ≠ 0) h3

/-- Whole-plane convolution representation of `besselPotentialHalfPlane ω` against
`TauCeti.besselKernel 2` and the dilated odd extension `u ↦ halfPlaneOddExtend ω ((2 * π) • u)`. -/
theorem besselPotentialHalfPlane_eq_integral_besselKernel_whole
    {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane ω x =
      ∫ u : EuclideanSpace ℝ (Fin 2),
        TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - u) * halfPlaneOddExtend ω ((2 * π) • u) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hK2 : MemLp (TauCeti.besselKernel 2 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume := by
    have hK_eq : (TauCeti.besselKernel 2 : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun z ↦ (2 * π) ^ 2 * TauCeti.heatResolventKernel 1 ((2 * π) • z) := by
      ext z
      have hb := heatResolventKernel_one_eq_besselKernel ((2 * π) • z)
      rw [inv_smul_smul₀ hpi.ne'] at hb
      rw [hb, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hK_eq]
    exact (memLp_comp_smul_plane memLp_heatResolventKernel_one_two hpi.ne').const_mul _
  have hK_shift (y₀ : EuclideanSpace ℝ (Fin 2)) :
      MemLp (fun u : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.besselKernel 2 (y₀ - u)) 2 volume := by
    rw [show (fun u : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.besselKernel 2 (y₀ - u)) =
        fun u ↦ TauCeti.besselKernel 2 (u - y₀) by
      ext u; rw [← TauCeti.besselKernel_neg, neg_sub]]
    exact hK2.comp_measurePreserving (measurePreserving_sub_right volume y₀)
  have hf2 : MemLp (fun u : EuclideanSpace ℝ (Fin 2) ↦
      halfPlaneOddExtend ω ((2 * π) • u)) 2 volume :=
    memLp_comp_smul_plane (memLp_halfPlaneOddExtend hω2) hpi.ne'
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - u) * halfPlaneOddExtend ω ((2 * π) • u)) volume :=
    (hK_shift ((2 * π)⁻¹ • x)).integrable_mul hf2
  rw [integral_eq_add_halves hint, besselPotentialHalfPlane_eq_integral_besselKernel]
  have hpos_ae : ∀ u ∈ upperHalfPlane,
      halfPlaneOddExtend ω ((2 * π) • u) = ω ((2 * π) • u) := fun u hu ↦
    halfPlaneOddExtend_of_pos ω (by simp [mul_pos hpi (mem_upperHalfPlane_iff.mp hu)])
  have h1 : (∫ u in upperHalfPlane,
        TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - u) * halfPlaneOddExtend ω ((2 * π) • u)) =
      ∫ u in upperHalfPlane, TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - u) * ω ((2 * π) • u) :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun u hu ↦ by rw [hpos_ae u hu]
  have h2 : (∫ u in upperHalfPlane,
        TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - reflectSecond u) *
          halfPlaneOddExtend ω ((2 * π) • reflectSecond u)) =
      ∫ u in upperHalfPlane,
        -(TauCeti.besselKernel 2 ((2 * π)⁻¹ • reflectSecond x - u) * ω ((2 * π) • u)) :=
    setIntegral_congr_fun measurableSet_upperHalfPlane fun u hu ↦ by
      have hsmul_ref : (2 * π) • reflectSecond u = reflectSecond ((2 * π) • u) := by
        ext i; fin_cases i <;> simp
      rw [hsmul_ref, halfPlaneOddExtend_reflectSecond, hpos_ae u hu,
        ← besselKernel2_reflectSecond ((2 * π)⁻¹ • x - reflectSecond u),
        map_sub, reflectSecond_reflectSecond, map_smul, mul_neg]
  rw [h1, h2, integral_neg, ← sub_eq_add_neg, ← integral_sub
    (hint.integrableOn.congr_fun
      (fun u hu ↦ congrArg (fun z ↦ TauCeti.besselKernel 2 ((2 * π)⁻¹ • x - u) * z)
        (hpos_ae u hu)) measurableSet_upperHalfPlane)
    (((hK_shift ((2 * π)⁻¹ • reflectSecond x)).integrable_mul hf2).integrableOn.congr_fun
      (fun u hu ↦ congrArg (fun z ↦ TauCeti.besselKernel 2 ((2 * π)⁻¹ • reflectSecond x - u) * z)
        (hpos_ae u hu)) measurableSet_upperHalfPlane)]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun u _ ↦ ?_
  ring

/-- Identification of `besselPotentialHalfPlane ω` with `TauCeti.convolutionLp` against
`TauCeti.besselKernel 2` for `1 ≤ q < ∞`. -/
theorem besselPotentialHalfPlane_eq_convolutionLp
    {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (g : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hg : (g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ halfPlaneOddExtend ω ((2 * π) • u)) :
    ∀ᵐ x ∂volume,
      besselPotentialHalfPlane ω x =
        (TauCeti.convolutionLp hq (TauCeti.besselKernel 2) volume g :
          EuclideanSpace ℝ (Fin 2) → ℝ) ((2 * π)⁻¹ • x) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ halfPlaneOddExtend ω ((2 * π) • u)
  have hf : MemLp f q volume := (Lp.memLp g).ae_eq hg
  have hg_eq : g = hf.toLp f := Lp.ext (hg.trans (MemLp.coeFn_toLp hf).symm)
  have hconv :=
    TauCeti.convolutionLp_ae_eq_convolution hq (TauCeti.integrable_besselKernel two_pos) hf
  rw [← hg_eq] at hconv
  filter_upwards [(Measure.quasiMeasurePreserving_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (by positivity : (2 * π)⁻¹ ≠ 0)).ae hconv] with x hx
  rw [besselPotentialHalfPlane_eq_integral_besselKernel_whole hω2 x, hx, convolution_lsmul,
    ← integral_sub_left_eq_self _ volume ((2 * π)⁻¹ • x)]
  exact integral_congr_ae (.of_forall fun u ↦ by simp [f, smul_eq_mul, sub_sub_cancel])

/-- Global `L^q(ℝ²)` membership of `besselPotentialHalfPlane ω` for `1 ≤ q < ∞`. -/
theorem memLp_besselPotentialHalfPlane
    {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (hωq : MemLp ω q (volume.restrict upperHalfPlane)) :
    MemLp (besselPotentialHalfPlane ω) q volume := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hf : MemLp (fun u : EuclideanSpace ℝ (Fin 2) ↦
      halfPlaneOddExtend ω ((2 * π) • u)) q volume :=
    memLp_comp_smul_plane (memLp_halfPlaneOddExtend hωq) hpi.ne'
  let g : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hf.toLp _
  exact MemLp.ae_eq
    (EventuallyEq.symm (besselPotentialHalfPlane_eq_convolutionLp hω2 hq g (MemLp.coeFn_toLp _)))
    (memLp_comp_smul_plane
      (Lp.memLp (TauCeti.convolutionLp hq (TauCeti.besselKernel 2) volume g))
      (inv_ne_zero hpi.ne'))

/-- Action of Mathlib's order-`2` Bessel potential operator `TemperedDistribution.besselPotential`
on the `(2 * π)`-rescaled potential `ψ_dil` (`1 ≤ q < ∞`). -/
theorem besselPotential_toTemperedDistribution_besselPotentialHalfPlane
    {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (g ψ_dil : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hg : (g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ halfPlaneOddExtend ω ((2 * π) • u))
    (hψ : (ψ_dil : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ besselPotentialHalfPlane ω ((2 * π) • u)) :
    TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin 2)) ℂ 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp ψ_dil)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hψ_eq : ψ_dil = TauCeti.convolutionLp hq (TauCeti.besselKernel 2) volume g := by
    apply Lp.ext
    filter_upwards [hψ, (Measure.quasiMeasurePreserving_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hpi.ne').ae
      (besselPotentialHalfPlane_eq_convolutionLp hω2 hq g hg)] with u hu hc
    rw [hu, hc, inv_smul_smul₀ hpi.ne']
  rw [hψ_eq]
  exact TauCeti.besselPotential_toTemperedDistribution_ofReal_convolutionLp two_pos hq g

/-- Sobolev regularity `TemperedDistribution.MemSobolev 2 q` of the `(2 * π)`-rescaled
upper half-plane Bessel potential `ψ_dil` (`1 ≤ q < ∞`). -/
theorem memSobolev_besselPotentialHalfPlane
    {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (g ψ_dil : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hg : (g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ halfPlaneOddExtend ω ((2 * π) • u))
    (hψ : (ψ_dil : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ besselPotentialHalfPlane ω ((2 * π) • u)) :
    TemperedDistribution.MemSobolev 2 q
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp ψ_dil)) :=
  ⟨Complex.ofRealCLM.compLp g,
    besselPotential_toTemperedDistribution_besselPotentialHalfPlane hω2 hq g ψ_dil hg hψ⟩

private def oddExtendDilateLp (ω : Lp ℝ 2 (volume.restrict upperHalfPlane)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (memLp_comp_smul_plane (memLp_halfPlaneOddExtend (Lp.memLp ω))
    (by positivity : (2 * π : ℝ) ≠ 0)).toLp _

private lemma oddExtendDilateLp_coeFn (ω : Lp ℝ 2 (volume.restrict upperHalfPlane)) :
    (oddExtendDilateLp ω : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ halfPlaneOddExtend (ω : EuclideanSpace ℝ (Fin 2) → ℝ) ((2 * π) • u) :=
  MemLp.coeFn_toLp _

private lemma oddExtendDilateLp_norm_le (ω : Lp ℝ 2 (volume.restrict upperHalfPlane)) :
    ‖oddExtendDilateLp ω‖ ≤ ((2 * π)⁻¹ * Real.sqrt 2) * ‖ω‖ := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := halfPlaneOddExtend (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hf2 : MemLp f 2 volume := memLp_halfPlaneOddExtend (Lp.memLp ω)
  have hnorm_dil : ‖oddExtendDilateLp ω‖ = (2 * π)⁻¹ * ‖hf2.toLp f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (oddExtendDilateLp_coeFn ω),
      eLpNorm_congr_ae (MemLp.coeFn_toLp hf2)]
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (Homeomorph.smul (Units.mk0 (2 * π) hpi.ne')).toMeasurableEquiv
    change (eLpNorm (f ∘ e) 2 volume).toReal = _
    rw [← e.measurableEmbedding.eLpNorm_map_measure,
      show Measure.map e volume =
        ENNReal.ofReal |((2 * π) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))⁻¹| • volume from
        Measure.map_addHaar_smul volume hpi.ne',
      eLpNorm_smul_measure_of_ne_top (by norm_num) f _ hf2.aestronglyMeasurable,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp,
      abs_of_pos (by positivity), smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [one_div]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 * π) 2, ← Real.rpow_mul hpi.le]
    norm_num
  have hnorm_ext : ‖hf2.toLp f‖ ^ 2 = 2 * ‖ω‖ ^ 2 := by
    have hsq_lp (μ : Measure (EuclideanSpace ℝ (Fin 2))) (g : Lp ℝ 2 μ) :
        ‖g‖ ^ 2 = ∫ x, (g : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 ∂μ := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num)
        (Lp.aestronglyMeasurable g), ENNReal.toReal_ofNat, one_div,
        ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      have hpow : (∫⁻ x, ‖(g : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ₑ ^ (2 : ℕ) ∂μ) =
          ∫⁻ x, ENNReal.ofReal ((g : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2) ∂μ :=
        lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hpow, ← ofReal_integral_eq_lintegral_ofReal
        (by simpa [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp g).integrable_norm_rpow two_ne_zero (by norm_num))
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hsec : (∫ x in upperHalfPlane, f (reflectSecond x) ^ 2) =
        ∫ x in upperHalfPlane, (ω : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 :=
      setIntegral_congr_fun measurableSet_upperHalfPlane fun x hx ↦ by
        dsimp only [f]
        rw [halfPlaneOddExtend_reflectSecond,
          halfPlaneOddExtend_of_pos _ (mem_upperHalfPlane_iff.mp hx)]
        ring
    rw [hsq_lp volume, hsq_lp (volume.restrict upperHalfPlane),
      integral_congr_ae ((MemLp.coeFn_toLp hf2).mono fun x hx ↦ by rw [hx]),
      integral_eq_add_halves (by
        simpa [Real.norm_eq_abs, sq_abs] using hf2.integrable_norm_rpow two_ne_zero (by norm_num)),
      setIntegral_congr_fun (g := fun x ↦ (ω : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2)
        measurableSet_upperHalfPlane fun x hx ↦ by
        simp [f, halfPlaneOddExtend_of_pos _ (mem_upperHalfPlane_iff.mp hx)],
      hsec, two_mul]
  have hle_ext : ‖hf2.toLp f‖ ≤ Real.sqrt 2 * ‖ω‖ :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_ext]) (by positivity)
  rw [hnorm_dil]
  calc (2 * π)⁻¹ * ‖hf2.toLp f‖ ≤ (2 * π)⁻¹ * (Real.sqrt 2 * ‖ω‖) :=
        mul_le_mul_of_nonneg_left hle_ext (by positivity)
    _ = ((2 * π)⁻¹ * Real.sqrt 2) * ‖ω‖ := by ring

private lemma ae_halfPlaneOddExtend_of_ae_upper {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : f₁ =ᵐ[volume.restrict upperHalfPlane] f₂) :
    halfPlaneOddExtend f₁ =ᵐ[volume] halfPlaneOddExtend f₂ := by
  filter_upwards [(ae_restrict_iff' measurableSet_upperHalfPlane).mp h,
    measurePreserving_reflectSecond.quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_upperHalfPlane).mp h)] with x hx1 hx2
  rcases lt_trichotomy (x 1) 0 with hlt | heq | hgt
  · rw [halfPlaneOddExtend_of_neg _ hlt, halfPlaneOddExtend_of_neg _ hlt,
      hx2 (mem_upperHalfPlane_iff.mpr (by simp [hlt]))]
  · rw [halfPlaneOddExtend_of_zero _ heq, halfPlaneOddExtend_of_zero _ heq]
  · rw [halfPlaneOddExtend_of_pos _ hgt, halfPlaneOddExtend_of_pos _ hgt,
      hx1 (mem_upperHalfPlane_iff.mpr hgt)]

private def oddExtendDilateLpCLM :
    Lp ℝ 2 (volume.restrict upperHalfPlane) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  LinearMap.mkContinuous
    { toFun := oddExtendDilateLp
      map_add' := fun ω₁ ω₂ ↦ by
        apply Lp.ext
        have hqmp := Measure.quasiMeasurePreserving_smul
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (by positivity : (2 * π : ℝ) ≠ 0)
        filter_upwards [oddExtendDilateLp_coeFn (ω₁ + ω₂),
          Lp.coeFn_add (oddExtendDilateLp ω₁) (oddExtendDilateLp ω₂),
          oddExtendDilateLp_coeFn ω₁, oddExtendDilateLp_coeFn ω₂,
          hqmp.ae (ae_halfPlaneOddExtend_of_ae_upper (Lp.coeFn_add ω₁ ω₂))] with u h0 h1 h2 h3 h4
        rw [h0, h1, Pi.add_apply, h2, h3, h4]
        rcases lt_trichotomy (((2 * π) • u) 1) 0 with hlt | heq | hgt
        · simp [halfPlaneOddExtend_of_neg _ hlt]; ring
        · simp [halfPlaneOddExtend_of_zero _ heq]
        · simp [halfPlaneOddExtend_of_pos _ hgt]
      map_smul' := fun c ω ↦ by
        apply Lp.ext
        have hqmp := Measure.quasiMeasurePreserving_smul
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (by positivity : (2 * π : ℝ) ≠ 0)
        filter_upwards [oddExtendDilateLp_coeFn (c • ω),
          Lp.coeFn_smul ((RingHom.id ℝ) c) (oddExtendDilateLp ω), oddExtendDilateLp_coeFn ω,
          hqmp.ae (ae_halfPlaneOddExtend_of_ae_upper (Lp.coeFn_smul c ω))] with u h0 h1 h2 h3
        rw [h0, h1, Pi.smul_apply, h2, smul_eq_mul, h3, RingHom.id_apply]
        rcases lt_trichotomy (((2 * π) • u) 1) 0 with hlt | heq | hgt
        · simp [halfPlaneOddExtend_of_neg _ hlt]
        · simp [halfPlaneOddExtend_of_zero _ heq]
        · simp [halfPlaneOddExtend_of_pos _ hgt] }
    ((2 * π)⁻¹ * Real.sqrt 2) oddExtendDilateLp_norm_le

/-- Continuous `ℝ`-linear map embedding `L²(Π)` into Mathlib's Bessel potential space
`H^{2}(ℝ²) = BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ 2 2` via `BesselPotentialSpace.ofLp`
and `TauCeti.convolutionLp`. -/
def besselPotentialHalfPlaneBesselCLM :
    Lp ℝ 2 (volume.restrict upperHalfPlane) →L[ℝ]
      BesselPotentialSpace (EuclideanSpace ℝ (Fin 2)) ℂ 2 2 :=
  (((BesselPotentialSpace.toLpₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ 2 2).symm.toContinuousLinearEquiv
    ).toContinuousLinearMap.restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))).comp
      oddExtendDilateLpCLM)

/-- Underlying `L²(ℝ²; ℂ)` Sobolev density of `besselPotentialHalfPlaneBesselCLM ω`. -/
theorem toLp_besselPotentialHalfPlaneBesselCLM
    (ω : Lp ℝ 2 (volume.restrict upperHalfPlane))
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hg : (g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ halfPlaneOddExtend (ω : EuclideanSpace ℝ (Fin 2) → ℝ) ((2 * π) • u)) :
    (besselPotentialHalfPlaneBesselCLM ω).toLp = Complex.ofRealCLM.compLp g := by
  have hg_eq : oddExtendDilateLp ω = g := Lp.ext ((oddExtendDilateLp_coeFn ω).trans hg.symm)
  rw [← BesselPotentialSpace.toLpₗᵢ_apply]
  simp only [besselPotentialHalfPlaneBesselCLM, oddExtendDilateLpCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearMap.mkContinuous_apply, LinearIsometryEquiv.apply_symm_apply]
  change Complex.ofRealCLM.compLp (oddExtendDilateLp ω) = Complex.ofRealCLM.compLp g
  rw [hg_eq]

/-- Almost-everywhere formula for `(besselPotentialHalfPlaneBesselCLM ω).toLp`. -/
theorem coeFn_toLp_besselPotentialHalfPlaneBesselCLM
    (ω : Lp ℝ 2 (volume.restrict upperHalfPlane)) :
    ∀ᵐ u ∂volume,
      ((besselPotentialHalfPlaneBesselCLM ω).toLp : EuclideanSpace ℝ (Fin 2) → ℂ) u =
        (halfPlaneOddExtend (ω : EuclideanSpace ℝ (Fin 2) → ℝ) ((2 * π) • u) : ℂ) := by
  rw [toLp_besselPotentialHalfPlaneBesselCLM ω (oddExtendDilateLp ω) (oddExtendDilateLp_coeFn ω)]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := volume) (oddExtendDilateLp ω),
    oddExtendDilateLp_coeFn ω] with u h1 h2
  rw [h1, Complex.ofRealCLM_apply, h2]

/-- Tempered-distribution potential of `besselPotentialHalfPlaneBesselCLM ω` identified with
`TauCeti.convolutionLp` against `TauCeti.besselKernel 2`. -/
theorem toDistr_besselPotentialHalfPlaneBesselCLM
    (ω : Lp ℝ 2 (volume.restrict upperHalfPlane))
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (hg : (g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun u ↦ halfPlaneOddExtend (ω : EuclideanSpace ℝ (Fin 2) → ℝ) ((2 * π) • u)) :
    ((besselPotentialHalfPlaneBesselCLM ω).toDistr :
        TemperedDistribution (EuclideanSpace ℝ (Fin 2)) ℂ) =
      Lp.toTemperedDistribution
        (Complex.ofRealCLM.compLp
          (TauCeti.convolutionLp (by norm_num) (TauCeti.besselKernel 2) volume g)) := by
  have hg_eq : oddExtendDilateLp ω = g := Lp.ext ((oddExtendDilateLp_coeFn ω).trans hg.symm)
  simp only [besselPotentialHalfPlaneBesselCLM, oddExtendDilateLpCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearMap.mkContinuous_apply, BesselPotentialSpace.toLpₗᵢ_symm_apply]
  change TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin 2)) ℂ (-2)
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (oddExtendDilateLp ω))) = _
  rw [hg_eq]
  exact TauCeti.besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp two_pos
    (by norm_num) g

/-- For `1 < q < ∞` and `ω ∈ L²(Π) ∩ L^q(Π)`, the rescaled potential
`u ↦ besselPotentialHalfPlane ω ((2 * π) • u)` belongs to `TauCeti.Wkp volume ⊤ q 2`. -/
theorem exists_wkp_value_eq_besselPotentialHalfPlane
    {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    (hωq : MemLp ω q (volume.restrict upperHalfPlane)) :
    ∃ w : TauCeti.Wkp volume ⊤ q 2,
      (TauCeti.Wkp.value 2 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
        fun u ↦ besselPotentialHalfPlane ω ((2 * π) • u) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hf : MemLp (fun u : EuclideanSpace ℝ (Fin 2) ↦
      halfPlaneOddExtend ω ((2 * π) • u)) q volume :=
    memLp_comp_smul_plane (memLp_halfPlaneOddExtend hωq) hpi.ne'
  let g : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hf.toLp _
  obtain ⟨w, hw⟩ :=
    TauCeti.exists_wkp_value_eq_convolutionLp_besselKernel hq hq_top (by norm_num : 0 < 2) g
  simp only [Nat.cast_ofNat] at hw
  refine ⟨w, hw.trans ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hpi.ne').ae
    (besselPotentialHalfPlane_eq_convolutionLp hω2 hq_top g (MemLp.coeFn_toLp _))] with u hu
  rw [hu, inv_smul_smul₀ hpi.ne']

end PDE

end
