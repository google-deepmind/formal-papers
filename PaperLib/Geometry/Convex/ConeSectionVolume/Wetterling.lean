module

public import PaperLib.Geometry.Convex.ConeSectionVolume.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Wetterling's Cross-Section Volume Gradient Formula and Minimum-Volume Cross-Sections

This module establishes Wetterling's formula for the Fréchet derivative and gradient of the cone
cross-section volume functional $V_K(b) = \mathcal{H}^{n - 1}(K_b)$ on the strict dual cone
$K^{*,\circ}$, together with strict convexity of the truncated cone volume $W_K(b) =
\mathrm{vol}(K_{\le}(b))$ and the existence, uniqueness, and centroid characterization of
minimum-volume sphere cross-sections:

* **Smooth parametric integral representation
  (`Convex.volume_coneTruncated_eq_integral_coneSection`)**: for fixed $b_0 \in K^{*,\circ}$ and
  every $b \in K^{*,\circ}$,
  $$\mathrm{vol}(K_{\le}(b)) = \frac{1}{n \|b_0\|} \int_{K_{b_0}} \langle b, y \rangle^{-n} \,
  d\mathcal{H}^{n-1}(y).$$
* **Gradient of truncated cone volume (`Convex.hasFDerivAt_volume_coneTruncated`,
  `Convex.hasGradientAt_volume_coneTruncated`)**:
  $$\nabla \mathrm{vol}(K_{\le}(b_0)) = -\frac{V_K(b_0)}{\|b_0\|} \, c_K(b_0).$$
* **Wetterling's cross-section volume gradient theorem (`Convex.hasFDerivAt_coneSectionVolume`,
  `Convex.hasGradientAt_coneSectionVolume`)**:
  $$\nabla V_K(b_0) = V_K(b_0) \bigl(\|b_0\|^{-2} b_0 - n \, c_K(b_0)\bigr).$$
* **Strict convexity and sphere optimality (`Convex.strictConvexOn_volume_coneTruncated`,
  `Convex.isMinOn_coneSectionVolume_sphere_iff_centroid_eq_orthProj`,
  `Convex.existsUnique_min_coneSectionVolume_sphere`)**: $W_K$ is strictly convex on
  $K^{*,\circ}$; for any radius $r > 0$, a point $b_0 \in S_r(0) \cap K^{*,\circ}$ minimizes
  $V_K$ on $S_r(0) \cap K^{*,\circ}$ if and only if the cross-section centroid equals the
  origin-to-hyperplane projection $c_K(b_0) = \|b_0\|^{-2} b_0$, in which case the minimizer is
  strictly unique; and such a unique minimizer exists whenever $K$ is salient and solid.

## Main declarations

* `Convex.volume_coneTruncated_eq_integral_coneSection`,
  `Convex.hasFDerivAt_volume_coneTruncated`, `Convex.hasGradientAt_volume_coneTruncated`,
  `Convex.coneSectionVolumeGradient`, `Convex.hasFDerivAt_coneSectionVolume`,
  `Convex.hasGradientAt_coneSectionVolume`.
* `Convex.strictConvexOn_volume_coneTruncated`,
  `Convex.isMinOn_coneSectionVolume_sphere_iff_centroid_eq_orthProj`,
  `Convex.strictMin_coneSectionVolume_sphere_of_centroid_eq_orthProj`,
  `Convex.existsUnique_min_coneSectionVolume_sphere`.

## References

* Oleg Mushkarov, Nikolai Nikolov, *On a geometric extremum problem for convex cones*,
  arXiv:2502.19381 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

section ParametricIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Fixed-basepoint parametric integral formula for the truncated cone volume: for any
`b₀, b ∈ K.strictDualCone`,
$$\mathrm{vol}(K_{\le}(b)) = (n \|b_0\|)^{-1} \int_{y \in K_{b_0}} \langle b, y \rangle^{-n} \,
d\mathcal{H}^{n - 1}(y)$$
where $n = \dim E$. -/
theorem volume_coneTruncated_eq_integral_coneSection {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b₀ b : E}
    (hb₀ : b₀ ∈ K.strictDualCone) (hb : b ∈ K.strictDualCone) :
    volume.real (coneTruncated K b) =
      ((Module.finrank ℝ E : ℝ) * ‖b₀‖)⁻¹ *
        ∫ y in properConeSection K b₀, (⟪b, y⟫ ^ Module.finrank ℝ E)⁻¹
          ∂μHE[Module.finrank ℝ E - 1] := by
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hb₀_ne : b₀ ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb₀
  have hnb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀_ne
  let u₀ : E := ‖b₀‖⁻¹ • b₀
  have hu₀_ne : u₀ ≠ 0 := smul_ne_zero (inv_ne_zero hnb₀_pos.ne') hb₀_ne
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnb₀_pos.le), inv_mul_cancel₀ hnb₀_pos.ne']
  have hspan_u₀ : ℝ ∙ u₀ = ℝ ∙ b₀ :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hnb₀_pos.ne')) b₀
  let T : Set E := coneTruncated K b
  have hT_meas : MeasurableSet T := (isClosed_coneTruncated K b).measurableSet
  have hslice_eq : ∀ s : ℝ,
      T ∩ (AffineSubspace.mk' (s • u₀ +ᵥ (0 : E)) (ℝ ∙ u₀)ᗮ : Set E) =
        {x ∈ (K : Set E) | ⟪b, x⟫ ≤ 1 ∧ ⟪b₀, x⟫ = ‖b₀‖ * s} := by
    intro s
    ext x
    have hu_inner : ⟪b₀, u₀⟫ = ‖b₀‖ := by
      dsimp [u₀]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hnb₀_pos.ne', one_mul]
    simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vadd_eq_add,
      add_zero, vsub_eq_sub, hspan_u₀, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, real_inner_smul_right, hu_inner, sub_eq_zero, T, mem_coneTruncated]
    simp only [Set.mem_ofPred_eq, and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [mul_comm]
  have hsupp : Function.support (fun s : ℝ ↦
      μHE[n - 1] (T ∩ AffineSubspace.mk' (s • u₀ +ᵥ (0 : E)) (ℝ ∙ u₀)ᗮ)) ⊆
      Set.Ici (0 : ℝ) := by
    intro s hs
    rw [Function.mem_support, hslice_eq s] at hs
    by_contra hs_neg
    rw [Set.mem_Ici, not_le] at hs_neg
    have hempty : {x ∈ (K : Set E) | ⟪b, x⟫ ≤ 1 ∧ ⟪b₀, x⟫ = ‖b₀‖ * s} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxK _ heq
      have h0 : 0 ≤ ⟪b₀, x⟫ := K.inner_nonneg_of_mem_strictDualCone hb₀ hxK
      have hneg : ‖b₀‖ * s < 0 := mul_neg_of_pos_of_neg hnb₀_pos hs_neg
      linarith
    exact hs (by rw [hempty, measure_empty])
  let F : ℝ → E → ℝ≥0∞ := fun s y ↦
    if ‖b₀‖ * s * ⟪b, y⟫ ≤ 1 then ((‖‖b₀‖ * s‖₊ ^ (n - 1) : NNReal) : ℝ≥0∞) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {p : ℝ × E | ‖b₀‖ * p.1 * ⟪b, p.2⟫ ≤ 1} :=
      (isClosed_le ((continuous_const.mul continuous_fst).mul
        (continuous_const.inner continuous_snd)) continuous_const).measurableSet
    refine Measurable.ite hset ?_ measurable_const
    exact Continuous.measurable (by fun_prop)
  let μs : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let μy : Measure E := (μHE[n - 1] : Measure E).restrict (properConeSection K b₀)
  have hμy_fin : IsFiniteMeasure μy :=
    ⟨by simpa [μy, Measure.restrict_apply_univ] using measure_coneSection_lt_top hint hb₀⟩
  have hslice_lintegral : ∀ s ∈ Set.Ioi (0 : ℝ),
      μHE[n - 1] (T ∩ AffineSubspace.mk' (s • u₀ +ᵥ (0 : E)) (ℝ ∙ u₀)ᗮ) =
        ∫⁻ y, F s y ∂μy := by
    intro s hs
    have hs_pos : 0 < s := hs
    have ht_pos : 0 < ‖b₀‖ * s := mul_pos hnb₀_pos hs_pos
    let t : ℝ := ‖b₀‖ * s
    have hslice_t : T ∩ (AffineSubspace.mk' (s • u₀ +ᵥ (0 : E)) (ℝ ∙ u₀)ᗮ : Set E) =
        t • (properConeSection K b₀ ∩ {y : E | t * ⟪b, y⟫ ≤ 1}) := by
      rw [hslice_eq s]
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne']
      simp only [Set.mem_inter_iff, mem_coneSection, Set.mem_ofPred_eq, real_inner_smul_right]
      refine ⟨fun ⟨hxK, hbx, hb₀x⟩ ↦ ⟨⟨K.smul_mem hxK (inv_nonneg.mpr ht_pos.le), ?_⟩, ?_⟩,
        fun ⟨⟨hxK, hb₀x⟩, hbx⟩ ↦ ?_⟩
      · rw [hb₀x]; exact inv_mul_cancel₀ ht_pos.ne'
      · rw [mul_inv_cancel_left₀ ht_pos.ne']; exact hbx
      · have hx_mem : x ∈ K := by
          have h := K.smul_mem hxK ht_pos.le
          rwa [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul] at h
        have hb₀x' : ⟪b₀, x⟫ = t := by
          rw [inv_mul_eq_one₀ ht_pos.ne'] at hb₀x; exact hb₀x.symm
        have hbx' : ⟪b, x⟫ ≤ 1 := by
          rwa [mul_inv_cancel_left₀ ht_pos.ne'] at hbx
        exact ⟨hx_mem, hbx', hb₀x'⟩
    have hset_meas : MeasurableSet {y : E | t * ⟪b, y⟫ ≤ 1} :=
      (isClosed_le (continuous_const.mul (continuous_const.inner continuous_id))
        continuous_const).measurableSet
    have hl_eq : ∫⁻ y, F s y ∂μy =
        ((‖t‖₊ ^ (n - 1) : NNReal) : ℝ≥0∞) *
          μHE[n - 1] (properConeSection K b₀ ∩ {y : E | t * ⟪b, y⟫ ≤ 1}) := by
      have hF_ind : ∀ y : E, F s y =
          ({y : E | t * ⟪b, y⟫ ≤ 1}.indicator
            (fun _ ↦ ((‖t‖₊ ^ (n - 1) : NNReal) : ℝ≥0∞))) y := by
        intro y
        by_cases hy : t * ⟪b, y⟫ ≤ 1 <;> simp [F, t, hy]
      simp_rw [hF_ind]
      dsimp only [μy]
      rw [lintegral_indicator hset_meas, setLIntegral_const, Measure.restrict_apply hset_meas,
        Set.inter_comm]
    rw [hslice_t, Measure.euclideanHausdorffMeasure_smul₀ (n - 1) ht_pos.ne', ENNReal.smul_def,
      smul_eq_mul, hl_eq]
  have hinner_s : ∀ y ∈ properConeSection K b₀,
      ∫⁻ s, F s y ∂μs =
        ENNReal.ofReal (((n : ℝ) * ‖b₀‖)⁻¹ * (⟪b, y⟫ ^ n)⁻¹) := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0; have := hy.2; simp [h0] at this
    have hby_pos : 0 < ⟪b, y⟫ := K.inner_mem_strictDualCone_pos hb hy.1 hy0
    let T_y : ℝ := (‖b₀‖ * ⟪b, y⟫)⁻¹
    have hT_y_pos : 0 < T_y := inv_pos.mpr (mul_pos hnb₀_pos hby_pos)
    have hF_ind : ∀ s ∈ Set.Ioi (0 : ℝ), F s y =
        (Set.Iic T_y).indicator (fun s ↦ ((‖‖b₀‖ * s‖₊ ^ (n - 1) : NNReal) : ℝ≥0∞)) s := by
      intro s _
      by_cases hs : s ≤ T_y
      · have hle : ‖b₀‖ * s * ⟪b, y⟫ ≤ 1 := by
          have : ‖b₀‖ * s * ⟪b, y⟫ = s * (‖b₀‖ * ⟪b, y⟫) := by ring
          rw [this]
          exact (le_div_iff₀ (mul_pos hnb₀_pos hby_pos)).mp (by simpa [T_y, one_div] using hs)
        simp [F, hle, Set.indicator_of_mem (Set.mem_Iic.mpr hs)]
      · have hgt : ¬ ‖b₀‖ * s * ⟪b, y⟫ ≤ 1 := by
          have : ‖b₀‖ * s * ⟪b, y⟫ = s * (‖b₀‖ * ⟪b, y⟫) := by ring
          rw [this, not_le]
          exact (inv_lt_iff_one_lt_mul₀ (mul_pos hnb₀_pos hby_pos)).mp (lt_of_not_ge hs)
        simp [F, hgt, Set.indicator_of_notMem (Set.mem_Iic.not.mpr hs)]
    dsimp only [μs]
    rw [setLIntegral_congr_fun measurableSet_Ioi hF_ind,
      lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioi]
    calc ∫⁻ s in Set.Ioc 0 T_y, ((‖‖b₀‖ * s‖₊ ^ (n - 1) : NNReal) : ℝ≥0∞)
        = ENNReal.ofReal (∫ s in Set.Ioc 0 T_y, ((‖‖b₀‖ * s‖₊ ^ (n - 1) : ℝ≥0) : ℝ)) :=
          lintegral_coe_eq_integral (fun s : ℝ ↦ ‖‖b₀‖ * s‖₊ ^ (n - 1))
            (Continuous.integrableOn_Ioc (a := (0 : ℝ)) (b := T_y) (μ := volume) (by fun_prop))
      _ = ENNReal.ofReal (∫ s in Set.Ioc 0 T_y, (‖b₀‖ * s) ^ (n - 1)) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          simp [abs_of_nonneg hs.1.le]
      _ = ENNReal.ofReal (((n : ℝ) * ‖b₀‖)⁻¹ * (⟪b, y⟫ ^ n)⁻¹) := by
          congr 1
          rw [← intervalIntegral.integral_of_le hT_y_pos.le]
          simp_rw [mul_pow, intervalIntegral.integral_const_mul, _root_.integral_pow]
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
            rw [Nat.cast_sub hn_pos, Nat.cast_one]
            ring
          rw [Nat.sub_add_cancel hn_pos, zero_pow hn_pos.ne', sub_zero, hcast]
          have hpow : ‖b₀‖ ^ (n - 1) = ‖b₀‖ ^ n * ‖b₀‖⁻¹ := by
            conv_rhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
            rw [mul_assoc, mul_inv_cancel₀ hnb₀_pos.ne', mul_one]
          rw [hpow, show T_y = (‖b₀‖ * ⟪b, y⟫)⁻¹ from rfl, inv_pow, mul_pow, mul_inv]
          field_simp [hnb₀_pos.ne', hby_pos.ne', (Nat.cast_pos.mpr hn_pos).ne']
  let g : E → ℝ := fun y ↦ ((n : ℝ) * ‖b₀‖)⁻¹ * (⟪b, y⟫ ^ n)⁻¹
  have hg_cont : ContinuousOn g (properConeSection K b₀) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun y hy ↦ ?_)
    · exact ((continuous_const.inner continuous_id).pow n).continuousOn
    · have hy0 : y ≠ 0 := by intro h0; have := hy.2; simp [h0] at this
      exact pow_ne_zero n (K.inner_mem_strictDualCone_pos hb hy.1 hy0).ne'
  obtain ⟨B, hB⟩ := (isCompact_coneSection hb₀).bddAbove_image hg_cont.norm
  have hg_int : Integrable g μy := by
    refine Integrable.of_bound
      (hg_cont.aestronglyMeasurable (isClosed_coneSection K b₀).measurableSet) B ?_
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
    exact hB (Set.mem_image_of_mem _ hy)
  have hg_nonneg : 0 ≤ᵐ[μy] g := by
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
    have hy0 : y ≠ 0 := by intro h0; have := hy.2; simp [h0] at this
    have hby : 0 < ⟪b, y⟫ := K.inner_mem_strictDualCone_pos hb hy.1 hy0
    dsimp [g]
    positivity
  have hvol_eq : volume T = ENNReal.ofReal (∫ y, g y ∂μy) := by
    calc volume T
        = μHE[n] T := by rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E)]
      _ = ‖u₀‖ₑ * ∫⁻ s : ℝ, μHE[n - 1]
            (T ∩ AffineSubspace.mk' (s • u₀ +ᵥ (0 : E)) (ℝ ∙ u₀)ᗮ) :=
          EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (0 : E) hu₀_ne hT_meas
      _ = ∫⁻ s in Set.Ici (0 : ℝ), μHE[n - 1]
            (T ∩ AffineSubspace.mk' (s • u₀ +ᵥ (0 : E)) (ℝ ∙ u₀)ᗮ) := by
          rw [show (‖u₀‖ₑ : ℝ≥0∞) = 1 by
              rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hu₀_norm,
                ENNReal.ofReal_one],
            one_mul, setLIntegral_eq_of_support_subset hsupp]
      _ = ∫⁻ s, (∫⁻ y, F s y ∂μy) ∂μs := by
          rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
          exact setLIntegral_congr_fun measurableSet_Ioi hslice_lintegral
      _ = ∫⁻ y, (∫⁻ s, F s y ∂μs) ∂μy := lintegral_lintegral_swap hF_meas.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (g y) ∂μy := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
          exact hinner_s y hy
      _ = ENNReal.ofReal (∫ y, g y ∂μy) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg).symm
  rw [Measure.real, hvol_eq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nonneg)]
  change ∫ y in properConeSection K b₀, ((n : ℝ) * ‖b₀‖)⁻¹ * (⟪b, y⟫ ^ n)⁻¹ ∂μHE[n - 1] = _
  rw [integral_const_mul]

end ParametricIntegral

/-! ### Wetterling's gradient theorem for truncated cone volume and cross-section volume -/

section WetterlingGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Equivalent form of `volume_coneTruncated_eq_coneSectionVolume_div`:
`coneSectionVolume K b = (Module.finrank ℝ E : ℝ) * ‖b‖ * volume.real (coneTruncated K b)`. -/
theorem coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b : E} (hb : b ∈ K.strictDualCone) :
    coneSectionVolume K b =
      (Module.finrank ℝ E : ℝ) * ‖b‖ * volume.real (coneTruncated K b) := by
  have hb_ne : b ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb
  have hnb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  have hdim_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [volume_coneTruncated_eq_coneSectionVolume_div hb]
  field_simp [hdim_pos.ne', hnb_pos.ne']

/-- Fréchet derivative of the truncated cone volume functional `b ↦ volume.real (coneTruncated K b)`
at `b₀ ∈ K.strictDualCone`:
$$D W_K(b_0)(h) = -\frac{V_K(b_0)}{\|b_0\|} \langle c_K(b_0), h \rangle.$$ -/
theorem hasFDerivAt_volume_coneTruncated {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b₀ : E} (hb₀ : b₀ ∈ K.strictDualCone) :
    HasFDerivAt (fun b ↦ volume.real (coneTruncated K b))
      ((-(coneSectionVolume K b₀ / ‖b₀‖)) •
        InnerProductSpace.toDual ℝ E (coneSectionCentroid K b₀)) b₀ := by
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hb₀_ne : b₀ ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb₀
  have hnb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀_ne
  let k : Set E := properConeSection K b₀
  let μy : Measure E := μHE[n - 1]
  let F : E → E → ℝ := fun b y ↦ (⟪b, y⟫ ^ n)⁻¹
  let F' : E → E → E →L[ℝ] ℝ := fun b y ↦
    (-(n : ℝ) * (⟪b, y⟫ ^ (n + 1))⁻¹) • InnerProductSpace.toDual ℝ E y
  have hinner_ne : ∀ b ∈ K.strictDualCone, ∀ y ∈ k, ⟪b, y⟫ ≠ 0 := by
    intro b hb y hy
    have hy0 : y ≠ 0 := by intro h0; have := hy.2; simp [h0] at this
    exact (K.inner_mem_strictDualCone_pos hb hy.1 hy0).ne'
  have hF_diff : ∀ y ∈ k, ∀ b ∈ K.strictDualCone, HasFDerivAt (F · y) (F' b y) b := by
    intro y hy b hb
    have hlin : HasFDerivAt (fun z : E ↦ ⟪z, y⟫) (InnerProductSpace.toDual ℝ E y) b := by
      have heq : (fun z : E ↦ ⟪z, y⟫) = InnerProductSpace.toDual ℝ E y := by
        ext z; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E y).hasFDerivAt
    have hpow := hlin.pow n
    have hinv := (hasFDerivAt_inv (pow_ne_zero n (hinner_ne b hb y hy))).comp b hpow
    refine hinv.congr_fderiv ?_
    ext h
    simp only [F', ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, nsmul_eq_mul, InnerProductSpace.toDual_apply_apply]
    have hne : ⟪b, y⟫ ≠ 0 := hinner_ne b hb y hy
    have hn_nat_pos : 0 < n := Module.finrank_pos
    have hscalar : -(n : ℝ) * (⟪b, y⟫ ^ (n + 1))⁻¹ =
        ((n : ℝ) * ⟪b, y⟫ ^ (n - 1)) * -((⟪b, y⟫ ^ n) ^ 2)⁻¹ := by
      field_simp [hne]
      rw [neg_inj, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hscalar]
    ring
  have hF₁ : ContinuousOn F.uncurry (K.strictDualCone ×ˢ k) := by
    refine ContinuousOn.inv₀ ?_ fun p hp ↦ pow_ne_zero n (hinner_ne p.1 hp.1 p.2 hp.2)
    exact ((continuous_fst.inner continuous_snd).pow n).continuousOn
  have hF₂ : ∀ y ∈ k, DifferentiableOn ℝ (fun b ↦ F b y) K.strictDualCone :=
    fun y hy b hb ↦ (hF_diff y hy b hb).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn (fun p : E × E ↦ fderiv ℝ (fun b ↦ F b p.2) p.1)
      (K.strictDualCone ×ˢ k) := by
    have hcongr : Set.EqOn (fun p : E × E ↦ fderiv ℝ (fun b ↦ F b p.2) p.1)
        (fun p : E × E ↦ F' p.1 p.2) (K.strictDualCone ×ˢ k) := fun p hp ↦
      (hF_diff p.2 hp.2 p.1 hp.1).fderiv
    refine ContinuousOn.congr ?_ hcongr
    have hsc : ContinuousOn (fun p : E × E ↦ -(n : ℝ) * (⟪p.1, p.2⟫ ^ (n + 1))⁻¹)
        (K.strictDualCone ×ˢ k) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun p hp ↦
        pow_ne_zero (n + 1) (hinner_ne p.1 hp.1 p.2 hp.2))
      exact ((continuous_fst.inner continuous_snd).pow (n + 1)).continuousOn
    exact hsc.smul ((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn
      continuousOn_snd)
  have hint_deriv :=
    _root_.hasFDerivAt_integral_of_continuousOn_fderiv (μ := μy)
      (K.isOpen_strictDualCone.mem_nhds hb₀) (isCompact_coneSection hb₀)
      (isClosed_coneSection K b₀).measurableSet (measure_coneSection_lt_top hint hb₀).ne
      Subset.rfl hF₁ hF₂ hF₃
  have hfderiv_b₀ : (fun y ↦ fderiv ℝ (fun b ↦ F b y) b₀) =ᵐ[μy.restrict k]
      fun y ↦ (-(n : ℝ)) • InnerProductSpace.toDual ℝ E y := by
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
    rw [(hF_diff y hy b₀ hb₀).fderiv]
    have h1 : ⟪b₀, y⟫ = 1 := hy.2
    simp [F', h1]
  have hint_const := (hint_deriv.congr_fderiv
    (integral_congr_ae hfderiv_b₀)).const_smul ((n : ℝ) * ‖b₀‖)⁻¹
  have heq : (fun b ↦ ((n : ℝ) * ‖b₀‖)⁻¹ • ∫ y in k, F b y ∂μy) =ᶠ[𝓝 b₀]
      (fun b ↦ volume.real (coneTruncated K b)) := by
    filter_upwards [K.isOpen_strictDualCone.mem_nhds hb₀] with b hb
    exact (volume_coneTruncated_eq_integral_coneSection hint hb₀ hb).symm
  refine (hint_const.congr_of_eventuallyEq heq.symm).congr_fderiv ?_
  ext h
  have hμy_fin : IsFiniteMeasure (μy.restrict k) :=
    ⟨by simpa [μy, k, Measure.restrict_apply_univ] using measure_coneSection_lt_top hint hb₀⟩
  have hL_int : Integrable (fun y : E ↦ (-(n : ℝ)) • InnerProductSpace.toDual ℝ E y)
      (μy.restrict k) := by
    have hcont : Continuous (fun y : E ↦ (-(n : ℝ)) • InnerProductSpace.toDual ℝ E y) :=
      (InnerProductSpace.toDual ℝ E).continuous.const_smul (-(n : ℝ))
    obtain ⟨B, hB⟩ := (isCompact_coneSection hb₀).bddAbove_image hcont.continuousOn.norm
    refine Integrable.of_bound hcont.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
    exact hB (Set.mem_image_of_mem _ hy)
  have hy_int : Integrable (fun y : E ↦ y) (μy.restrict k) := by
    obtain ⟨B, hB⟩ := (isCompact_coneSection hb₀).bddAbove_image continuous_id.continuousOn.norm
    refine Integrable.of_bound continuous_id.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
    exact hB (Set.mem_image_of_mem _ hy)
  have hcent : ∫ y in k, y ∂μy = coneSectionVolume K b₀ • coneSectionCentroid K b₀ := by
    rw [coneSectionCentroid_def, smul_smul,
      mul_inv_cancel₀ (coneSectionVolume_pos hint hb₀).ne', one_smul]
  have hdual : ∫ y in k, ⟪y, h⟫ ∂μy = ⟪∫ y in k, y ∂μy, h⟫ := by
    have hcomp := (InnerProductSpace.toDual ℝ E h).integral_comp_comm hy_int
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hcomp
  rw [smul_apply, ContinuousLinearMap.integral_apply hL_int h]
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [integral_const_mul, hdual, hcent, real_inner_smul_left]
  field_simp [hn_pos.ne', hnb₀_pos.ne']

/-- Gradient of the truncated cone volume functional `b ↦ volume.real (coneTruncated K b)` at
`b₀ ∈ K.strictDualCone`. -/
theorem hasGradientAt_volume_coneTruncated {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b₀ : E} (hb₀ : b₀ ∈ K.strictDualCone) :
    HasGradientAt (fun b ↦ volume.real (coneTruncated K b))
      ((-(coneSectionVolume K b₀ / ‖b₀‖)) • coneSectionCentroid K b₀) b₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hasFDerivAt_volume_coneTruncated hint hb₀

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- The **Wetterling gradient vector** of `coneSectionVolume K` at `b`, given by
$$V_K(b) \bigl(\|b\|^{-2} b - \dim E \cdot c_K(b)\bigr).$$ -/
noncomputable def coneSectionVolumeGradient (K : ProperCone ℝ E) (b : E) : E :=
  coneSectionVolume K b •
    (orthProjOriginHyperplane b - (Module.finrank ℝ E : ℝ) • coneSectionCentroid K b)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Definitional unfolding of `Convex.coneSectionVolumeGradient`. -/
lemma coneSectionVolumeGradient_def (K : ProperCone ℝ E) (b : E) :
    coneSectionVolumeGradient K b =
      coneSectionVolume K b •
        (orthProjOriginHyperplane b - (Module.finrank ℝ E : ℝ) • coneSectionCentroid K b) :=
  rfl

/-- **Wetterling's cross-section volume gradient theorem (Fréchet derivative)**:
for a solid proper cone `K` and `b₀ ∈ K.strictDualCone`,
$$D V_K(b_0)(h) = V_K(b_0) \bigl\langle \|b_0\|^{-2} b_0 - \dim E \cdot c_K(b_0),\;
  h \bigr\rangle.$$ -/
theorem hasFDerivAt_coneSectionVolume {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b₀ : E} (hb₀ : b₀ ∈ K.strictDualCone) :
    HasFDerivAt (coneSectionVolume K)
      (InnerProductSpace.toDual ℝ E (coneSectionVolumeGradient K b₀)) b₀ := by
  let n : ℝ := Module.finrank ℝ E
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hb₀_ne : b₀ ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb₀
  have hnb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀_ne
  have hnorm_deriv : HasFDerivAt (norm : E → ℝ)
      (InnerProductSpace.toDual ℝ E (‖b₀‖⁻¹ • b₀)) b₀ := by
    have hsq := (hasFDerivAt_id b₀).norm_sq
    have hsqrt := hsq.sqrt (pow_pos hnb₀_pos 2).ne'
    have hcongr : (fun y : E ↦ √(‖id y‖ ^ 2)) = norm := by
      ext x; simp
    rw [hcongr] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext h
    simp [Real.sqrt_sq hnb₀_pos.le, InnerProductSpace.toDual_apply_apply]
    field_simp [hnb₀_pos.ne']
  have hW_deriv := hasFDerivAt_volume_coneTruncated hint hb₀
  have hprod := (hnorm_deriv.const_mul n).mul hW_deriv
  have heq : coneSectionVolume K =ᶠ[𝓝 b₀]
      (fun y ↦ n * ‖y‖) * fun b ↦ volume.real (coneTruncated K b) := by
    filter_upwards [K.isOpen_strictDualCone.mem_nhds hb₀] with b hb
    exact coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb
  refine (hprod.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext h
  have hW0 : volume.real (coneTruncated K b₀) =
      (n * ‖b₀‖)⁻¹ * coneSectionVolume K b₀ := by
    rw [volume_coneTruncated_eq_coneSectionVolume_div hb₀, mul_inv]
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    coneSectionVolumeGradient_def, orthProjOriginHyperplane_def, real_inner_smul_left,
    inner_sub_left]
  rw [hW0]
  field_simp [hn_pos.ne', hnb₀_pos.ne']
  ring

/-- **Wetterling's cross-section volume gradient theorem**: for a solid proper cone `K` and
`b₀ ∈ K.strictDualCone`, the gradient of `coneSectionVolume K` at `b₀` is
`coneSectionVolume K b₀ •`
`(orthProjOriginHyperplane b₀ - (Module.finrank ℝ E : ℝ) • coneSectionCentroid K b₀)`. -/
theorem hasGradientAt_coneSectionVolume {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {b₀ : E} (hb₀ : b₀ ∈ K.strictDualCone) :
    HasGradientAt (coneSectionVolume K) (coneSectionVolumeGradient K b₀) b₀ :=
  hasFDerivAt_coneSectionVolume hint hb₀

end WetterlingGradient

/-! ### Strict convexity, sphere optimality, and existence/uniqueness of minimum-volume sections -/

section ConvexityAndSphereOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

private lemma strictConvexOn_inv_pow_Ioi (n : ℕ) (hn : 0 < n) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t ^ n)⁻¹) := by
  have hconv : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi 0
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ n)⁻¹) (Set.Ioi 0) :=
    ContinuousOn.inv₀ (continuous_pow n).continuousOn fun t ht ↦ pow_ne_zero n (ne_of_gt ht)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (s ^ n)⁻¹) (-(n : ℝ) * (t ^ (n + 1))⁻¹) t := by
    intro t ht
    have h := (hasDerivAt_pow n t).inv (pow_ne_zero n (ne_of_gt ht))
    convert h using 1
    have ht0 : t ≠ 0 := ne_of_gt ht
    field_simp [ht0]
    rw [neg_inj, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hmono : StrictMonoOn (deriv (fun s : ℝ ↦ (s ^ n)⁻¹)) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro a ha b hb hab
    rw [(hderiv a ha).deriv, (hderiv b hb).deriv]
    have hpow : a ^ (n + 1) < b ^ (n + 1) := pow_lt_pow_left₀ hab (le_of_lt ha) (Nat.succ_ne_zero n)
    have hinv : (b ^ (n + 1))⁻¹ < (a ^ (n + 1))⁻¹ :=
      inv_strictAnti₀ (pow_pos ha (n + 1)) hpow
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith [mul_lt_mul_of_pos_left hinv hn_pos]
  exact hmono.strictConvexOn_of_deriv hconv hcont

/-- **Strict convexity of truncated cone volume**: on the strict dual cone `K.strictDualCone`,
the truncated cone volume `b ↦ volume.real (coneTruncated K b)` is strictly convex. -/
theorem strictConvexOn_volume_coneTruncated {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) :
    StrictConvexOn ℝ K.strictDualCone (fun b ↦ volume.real (coneTruncated K b)) := by
  refine ⟨K.convex_strictDualCone, fun a ha b hb hab t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  let b₀ : E := t₁ • a + t₂ • b
  have hb₀ : b₀ ∈ K.strictDualCone := K.convex_strictDualCone ha hb ht₁.le ht₂.le hsum
  have hb₀_ne : b₀ ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb₀
  have hnb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀_ne
  have hstrict := strictConvexOn_inv_pow_Ioi n hn_pos
  have hf_eq : ∀ x ∈ K.strictDualCone,
      volume.real (coneTruncated K x) =
        ((n : ℝ) * ‖b₀‖)⁻¹ *
          ∫ y in properConeSection K b₀, (⟪x, y⟫ ^ n)⁻¹ ∂μHE[n - 1] :=
    fun x hx ↦ volume_coneTruncated_eq_integral_coneSection hint hb₀ hx
  dsimp only
  rw [show t₁ • a + t₂ • b = b₀ from rfl, hf_eq b₀ hb₀, hf_eq a ha, hf_eq b hb]
  let k : Set E := properConeSection K b₀
  let μy : Measure E := (μHE[n - 1] : Measure E).restrict k
  have hμy_fin : IsFiniteMeasure μy :=
    ⟨by simpa [μy, k, Measure.restrict_apply_univ] using measure_coneSection_lt_top hint hb₀⟩
  let fa : E → ℝ := fun y ↦ (⟪a, y⟫ ^ n)⁻¹
  let fb : E → ℝ := fun y ↦ (⟪b, y⟫ ^ n)⁻¹
  let f₀ : E → ℝ := fun y ↦ (⟪b₀, y⟫ ^ n)⁻¹
  have hint_fn : ∀ c ∈ K.strictDualCone, Integrable (fun y ↦ (⟪c, y⟫ ^ n)⁻¹) μy := by
    intro c hc
    have hcont : ContinuousOn (fun y ↦ (⟪c, y⟫ ^ n)⁻¹) k := by
      refine ContinuousOn.inv₀ ((continuous_const.inner continuous_id).pow n).continuousOn
        fun y hy ↦ ?_
      have hy0 : y ≠ 0 := by intro h0; have := hy.2; simp [h0] at this
      exact pow_ne_zero n (K.inner_mem_strictDualCone_pos hc hy.1 hy0).ne'
    obtain ⟨B, hB⟩ := (isCompact_coneSection hb₀).bddAbove_image hcont.norm
    refine Integrable.of_bound
      (hcont.aestronglyMeasurable (isClosed_coneSection K b₀).measurableSet) B ?_
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
    exact hB (Set.mem_image_of_mem _ hy)
  have ha_int := hint_fn a ha
  have hb_int := hint_fn b hb
  have h0_int := hint_fn b₀ hb₀
  let diff : E → ℝ := fun y ↦ t₁ * fa y + t₂ * fb y - f₀ y
  have hdiff_nonneg : ∀ y ∈ k, 0 ≤ diff y := by
    intro y hy
    have hy0 : y ≠ 0 := by intro h0; have := hy.2; simp [h0] at this
    have hay : 0 < ⟪a, y⟫ := K.inner_mem_strictDualCone_pos ha hy.1 hy0
    have hby : 0 < ⟪b, y⟫ := K.inner_mem_strictDualCone_pos hb hy.1 hy0
    have hcomb : ⟪b₀, y⟫ = t₁ * ⟪a, y⟫ + t₂ * ⟪b, y⟫ := by
      simp [b₀, inner_add_left, real_inner_smul_left]
    have hineq := hstrict.convexOn.2 hay hby ht₁.le ht₂.le hsum
    simp only [smul_eq_mul] at hineq
    dsimp [diff, fa, fb, f₀]
    rw [hcomb]
    linarith [hineq]
  have hex_x₀ : ∃ x₀ ∈ interior (K : Set E), ⟪a - b, x₀⟫ ≠ 0 := by
    by_contra! hall
    obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have hzero : a - b = 0 := by
      by_contra hne
      have hn : 0 < ‖a - b‖ := norm_pos_iff.mpr hne
      let v : E := x₀ + (r / (2 * ‖a - b‖)) • (a - b)
      have hv_mem : v ∈ interior (K : Set E) := interior_maximal hball isOpen_ball (by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp only [v]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hval : r / (2 * ‖a - b‖) * ‖a - b‖ = r / 2 := by field_simp [hn.ne']
        rw [hval]
        linarith)
      have h1 := hall x₀ hx₀
      have h2 := hall v hv_mem
      have hdiff0 : ⟪a - b, v - x₀⟫ = 0 := by rw [inner_sub_right, h2, h1, sub_zero]
      simp only [v, add_sub_cancel_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at hdiff0
      have hdiv0 : r / (2 * ‖a - b‖) ≠ 0 := by positivity
      rcases mul_eq_zero.mp hdiff0 with h | h
      · exact hdiv0 h
      · exact hn.ne' (sq_eq_zero_iff.mp h)
    exact hab (sub_eq_zero.mp hzero)
  obtain ⟨x₀, hx₀, hx₀_ne_inner⟩ := hex_x₀
  have hx₀_ne0 : x₀ ≠ 0 := by
    intro h0
    have : ⟪a - b, x₀⟫ = 0 := by simp [h0]
    exact hx₀_ne_inner this
  have hbx₀ : 0 < ⟪b₀, x₀⟫ := K.inner_mem_strictDualCone_pos hb₀ (interior_subset hx₀) hx₀_ne0
  let y₀ : E := (⟪b₀, x₀⟫)⁻¹ • x₀
  let e_s : E ≃ₜ E := Homeomorph.smulOfNeZero (⟪b₀, x₀⟫)⁻¹ (inv_ne_zero hbx₀.ne')
  have hy₀_int : y₀ ∈ interior (K : Set E) := interior_mono (s := e_s '' (K : Set E))
    (by rintro _ ⟨w, hw, rfl⟩; exact K.smul_mem hw (inv_nonneg.mpr hbx₀.le))
    (by rw [← e_s.image_interior]; exact ⟨x₀, hx₀, rfl⟩)
  have hy₀_k : y₀ ∈ k := ⟨interior_subset hy₀_int, by
    rw [mem_coneHyperplane, real_inner_smul_right, inv_mul_cancel₀ hbx₀.ne']⟩
  have hy₀_ne : ⟪a, y₀⟫ ≠ ⟪b, y₀⟫ := by
    intro heq
    have h0 : ⟪a - b, y₀⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
    rw [show y₀ = (⟪b₀, x₀⟫)⁻¹ • x₀ from rfl, real_inner_smul_right] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact (inv_ne_zero hbx₀.ne') h
    · exact hx₀_ne_inner h
  have hdiff_y₀_pos : 0 < diff y₀ := by
    have hay₀ : 0 < ⟪a, y₀⟫ := K.inner_mem_strictDualCone_pos ha hy₀_k.1
      (fun h0 ↦ by have := hy₀_k.2; simp [h0] at this)
    have hby₀ : 0 < ⟪b, y₀⟫ := K.inner_mem_strictDualCone_pos hb hy₀_k.1
      (fun h0 ↦ by have := hy₀_k.2; simp [h0] at this)
    have hcomb : ⟪b₀, y₀⟫ = t₁ * ⟪a, y₀⟫ + t₂ * ⟪b, y₀⟫ := by
      simp [b₀, inner_add_left, real_inner_smul_left]
    have hlt := hstrict.2 hay₀ hby₀ hy₀_ne ht₁ ht₂ hsum
    dsimp [diff, fa, fb, f₀]
    rw [hcomb]
    simpa [smul_eq_mul] using sub_pos.mpr hlt
  have hdiff_cont : ContinuousOn diff k := by
    refine ((continuousOn_const.mul ?_).add (continuousOn_const.mul ?_)).sub ?_
    · exact ContinuousOn.inv₀ ((continuous_const.inner continuous_id).pow n).continuousOn
        fun y hy ↦ pow_ne_zero n (K.inner_mem_strictDualCone_pos ha hy.1
          (fun h0 ↦ by have := hy.2; simp [h0] at this)).ne'
    · exact ContinuousOn.inv₀ ((continuous_const.inner continuous_id).pow n).continuousOn
        fun y hy ↦ pow_ne_zero n (K.inner_mem_strictDualCone_pos hb hy.1
          (fun h0 ↦ by have := hy.2; simp [h0] at this)).ne'
    · exact ContinuousOn.inv₀ ((continuous_const.inner continuous_id).pow n).continuousOn
        fun y hy ↦ pow_ne_zero n (K.inner_mem_strictDualCone_pos hb₀ hy.1
          (fun h0 ↦ by have := hy.2; simp [h0] at this)).ne'
  have hdiff_contAt : ContinuousAt diff y₀ := by
    have h1 : ∀ c : E, ContinuousAt (fun y : E ↦ ⟪c, y⟫ ^ n) y₀ := fun c ↦
      ((Continuous.inner continuous_const continuous_id).pow n).continuousAt
    have ha0 : ⟪a, y₀⟫ ≠ 0 := (K.inner_mem_strictDualCone_pos ha hy₀_k.1
      (fun h0 ↦ by have := hy₀_k.2; simp [h0] at this)).ne'
    have hb0 : ⟪b, y₀⟫ ≠ 0 := (K.inner_mem_strictDualCone_pos hb hy₀_k.1
      (fun h0 ↦ by have := hy₀_k.2; simp [h0] at this)).ne'
    have hb₀0 : ⟪b₀, y₀⟫ ≠ 0 := (K.inner_mem_strictDualCone_pos hb₀ hy₀_k.1
      (fun h0 ↦ by have := hy₀_k.2; simp [h0] at this)).ne'
    exact ((continuousAt_const.mul ((h1 a).inv₀ (pow_ne_zero n ha0))).add
      (continuousAt_const.mul ((h1 b).inv₀ (pow_ne_zero n hb0)))).sub
      ((h1 b₀).inv₀ (pow_ne_zero n hb₀0))
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀_int)
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.mp
    (hdiff_contAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hdiff_y₀_pos)))
  let ρ : ℝ := min r₁ r₂
  have hρ : 0 < ρ := lt_min hr₁ hr₂
  let p₀ : E := orthProjOriginHyperplane b₀
  let f : (ℝ ∙ b₀)ᗮ → E := fun w ↦ (w : E) + p₀
  have hf_iso : Isometry f := (isometry_add_right p₀).comp isometry_subtypeVal
  have hp₀ : p₀ ∈ coneHyperplane b₀ := orthProjOriginHyperplane_mem_coneHyperplane hb₀_ne
  let w₀ : (ℝ ∙ b₀)ᗮ := ⟨y₀ - p₀, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hy₀_k.2, hp₀,
      sub_self]⟩
  let B : Set E := f '' Metric.ball w₀ ρ
  have hB_sub_k : B ⊆ k := by
    rintro y ⟨w, hw, rfl⟩
    have hdist : dist (f w) y₀ < ρ := by
      have : dist (f w) y₀ = dist w w₀ := by
        simpa [f, w₀, dist_eq_norm, p₀] using hf_iso.dist_eq w w₀
      simpa [this] using Metric.mem_ball.mp hw
    refine ⟨hr₁_ball (hdist.trans_le (min_le_left _ _)), ?_⟩
    rw [mem_coneHyperplane, inner_add_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_add, hp₀]
  have hB_lower : ∀ y ∈ B, diff y₀ / 2 < diff y := by
    rintro y ⟨w, hw, rfl⟩
    have hdist : dist (f w) y₀ < ρ := by
      have : dist (f w) y₀ = dist w w₀ := by
        simpa [f, w₀, dist_eq_norm, p₀] using hf_iso.dist_eq w w₀
      simpa [this] using Metric.mem_ball.mp hw
    exact hr₂_ball (hdist.trans_le (min_le_right _ _))
  have hB_meas : MeasurableSet B := by
    have hcomp : IsClosed B → MeasurableSet B := IsClosed.measurableSet
    have _ := hcomp
    have hrange_eq : B = coneHyperplane b₀ ∩ Metric.ball y₀ ρ := by
      ext y
      refine ⟨?_, fun ⟨hyH, hyB⟩ ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩
        have hdist : dist (f w) y₀ < ρ := by
          have : dist (f w) y₀ = dist w w₀ := by
            simpa [f, w₀, dist_eq_norm, p₀] using hf_iso.dist_eq w w₀
          simpa [this] using Metric.mem_ball.mp hw
        refine ⟨?_, hdist⟩
        rw [mem_coneHyperplane, inner_add_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_add, hp₀]
      · have hw_orth : y - p₀ ∈ (ℝ ∙ b₀)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hyH, hp₀,
            sub_self]
        refine ⟨⟨y - p₀, hw_orth⟩, ?_, by simp [f]⟩
        rw [Metric.mem_ball]
        rw [← hf_iso.dist_eq]
        simpa [f, w₀] using hyB
    rw [hrange_eq]
    exact (isClosed_coneHyperplane b₀).measurableSet.inter isOpen_ball.measurableSet
  have hB_pos : 0 < μy B := by
    have hrank : Module.finrank ℝ (ℝ ∙ b₀)ᗮ = n - 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b₀)
      rw [finrank_span_singleton hb₀_ne] at hadd
      omega
    have hball_pos : 0 < (volume : Measure (ℝ ∙ b₀)ᗮ) (Metric.ball w₀ ρ) :=
      isOpen_ball.measure_pos volume ⟨w₀, Metric.mem_ball_self hρ⟩
    have himg_eq : μHE[n - 1] B = (volume : Measure (ℝ ∙ b₀)ᗮ) (Metric.ball w₀ ρ) := by
      rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := (ℝ ∙ b₀)ᗮ), hrank]
      exact hf_iso.euclideanHausdorffMeasure_image (Metric.ball w₀ ρ)
    have hB_restrict : μy B = μHE[n - 1] B := by
      dsimp only [μy]
      rw [Measure.restrict_apply hB_meas, Set.inter_eq_left.mpr hB_sub_k]
    rw [hB_restrict, himg_eq]
    exact hball_pos
  have hdiff_int : Integrable diff μy :=
    ((ha_int.const_mul t₁).add (hb_int.const_mul t₂)).sub h0_int
  have hdiff_pos_int : 0 < ∫ y, diff y ∂μy := by
    have hind_le : ∀ y ∈ k, (B.indicator (fun _ ↦ diff y₀ / 2)) y ≤ diff y := by
      intro y hy
      by_cases hyB : y ∈ B
      · rw [Set.indicator_of_mem hyB]
        exact (hB_lower y hyB).le
      · rw [Set.indicator_of_notMem hyB]
        exact hdiff_nonneg y hy
    have hle_ae : B.indicator (fun _ ↦ diff y₀ / 2) ≤ᵐ[μy] diff := by
      filter_upwards [ae_restrict_mem (isClosed_coneSection K b₀).measurableSet] with y hy
      exact hind_le y hy
    have hind_int : Integrable (B.indicator (fun _ ↦ diff y₀ / 2)) μy :=
      (integrable_const _).indicator hB_meas
    have hB_lt_top : μy B < ⊤ := (measure_mono hB_sub_k).trans_lt (by
      simpa [μy, k, Measure.restrict_apply_univ] using measure_coneSection_lt_top hint hb₀)
    have hpos_ind : 0 < ∫ y, (B.indicator (fun _ ↦ diff y₀ / 2)) y ∂μy := by
      rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul]
      have hreal_pos : 0 < μy.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne
      exact mul_pos hreal_pos (half_pos hdiff_y₀_pos)
    exact hpos_ind.trans_le (integral_mono_ae hind_int hdiff_int hle_ae)
  have hsplit : ∫ y in k, diff y ∂μHE[n - 1] =
      t₁ * (∫ y in k, fa y ∂μHE[n - 1]) + t₂ * (∫ y in k, fb y ∂μHE[n - 1]) -
        ∫ y in k, f₀ y ∂μHE[n - 1] := by
    have h1 : ∫ y, diff y ∂μy =
        (∫ y, t₁ * fa y ∂μy) + (∫ y, t₂ * fb y ∂μy) - ∫ y, f₀ y ∂μy := by
      have hadd := integral_add (ha_int.const_mul t₁) (hb_int.const_mul t₂)
      have hsub := integral_sub ((ha_int.const_mul t₁).add (hb_int.const_mul t₂)) h0_int
      exact hsub.trans (congrArg (· - _) hadd)
    change ∫ y, diff y ∂μy = _
    rw [h1]
    dsimp only [μy]
    rw [integral_const_mul, integral_const_mul]
  have hc_pos : 0 < ((n : ℝ) * ‖b₀‖)⁻¹ := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hn_pos) hnb₀_pos)
  change ((n : ℝ) * ‖b₀‖)⁻¹ * ∫ y in k, f₀ y ∂μHE[n - 1] <
    t₁ • (((n : ℝ) * ‖b₀‖)⁻¹ * ∫ y in k, fa y ∂μHE[n - 1]) +
      t₂ • (((n : ℝ) * ‖b₀‖)⁻¹ * ∫ y in k, fb y ∂μHE[n - 1])
  have hlt := mul_pos hc_pos hdiff_pos_int
  rw [hsplit] at hlt
  simp only [smul_eq_mul]
  linarith

private lemma strictConvexOn_grad_lt {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {a b : E}
    (ha : a ∈ K.strictDualCone) (hb : b ∈ K.strictDualCone) (hab : a ≠ b)
    {g : E} (hg : HasGradientAt (fun x ↦ volume.real (coneTruncated K x)) g a) :
    ⟪g, b - a⟫ < volume.real (coneTruncated K b) - volume.real (coneTruncated K a) := by
  let W : E → ℝ := fun x ↦ volume.real (coneTruncated K x)
  let γ : ℝ → E := fun t ↦ (1 - t) • a + t • b
  let φ : ℝ → ℝ := fun t ↦ W (γ t)
  have hstrict := strictConvexOn_volume_coneTruncated hint
  have hIcc_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K.strictDualCone := fun t ht ↦
    K.convex_strictDualCone ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hφ_strict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine ⟨convex_Icc 0 1, fun s hs t ht hst u v hu hv huv ↦ ?_⟩
    have hγ_eq : γ (u * s + v * t) = u • γ s + v • γ t := by
      have huv_eq : 1 - (u * s + v * t) = u * (1 - s) + v * (1 - t) := by
        calc 1 - (u * s + v * t) = (u + v) - (u * s + v * t) := by rw [huv]
          _ = u * (1 - s) + v * (1 - t) := by ring
      dsimp [γ]
      rw [huv_eq]
      module
    have hne : γ s ≠ γ t := by
      intro heq
      have hsub : (t - s) • (b - a) = 0 := by
        have : γ t - γ s = (t - s) • (b - a) := by dsimp [γ]; module
        rw [heq, sub_self] at this
        exact this.symm
      rcases smul_eq_zero.mp hsub with h | h
      · exact hst (by linarith)
      · exact hab (sub_eq_zero.mp h).symm
    dsimp [φ]
    rw [hγ_eq]
    exact hstrict.2 (hIcc_sub s hs) (hIcc_sub t ht) hne hu hv huv
  have hγ_deriv : HasDerivAt γ (b - a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • a) ((0 - 1 : ℝ) • a) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const a
    have h2 : HasDerivAt (fun t : ℝ ↦ t • b) ((1 : ℝ) • b) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const b
    exact (h1.add h2).congr_deriv (by module)
  have hφ_deriv : HasDerivAt φ ⟪g, b - a⟫ 0 := by
    have h0 : γ 0 = a := by simp [γ]
    rw [← h0] at hg
    have hcomp := hg.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope_le : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      slope φ 0 s ≤ slope φ 0 (1 / 2) := fun s hs ↦ by
    have hsec := hφ_strict.convexOn.secant_mono (by simp) ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
      (by norm_num) hs.1.ne' (by norm_num) hs.2.le
    simpa [slope_def_field] using hsec
  have htend : Filter.Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g, b - a⟫) :=
    hφ_deriv.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hle_half : ⟪g, b - a⟫ ≤ slope φ 0 (1 / 2) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    exact hslope_le s hs
  have hstrict_half : φ (1 / 2) < (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ 1 := by
    have hhalf : (1 / 2 : ℝ) = (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) := by norm_num
    conv_lhs => rw [hhalf]
    exact hφ_strict.2 (by simp) (by simp) zero_ne_one (by norm_num) (by norm_num) (by norm_num)
  have hhalf_lt : slope φ 0 (1 / 2) < φ 1 - φ 0 := by
    rw [slope_def_field, sub_zero]
    linarith
  have h0 : φ 0 = W a := by simp [φ, γ]
  have h1 : φ 1 = W b := by simp [φ, γ]
  linarith [hle_half.trans_lt hhalf_lt]

/-- If `b₀ ∈ Metric.sphere 0 r ∩ K.strictDualCone` (`r > 0`) satisfies
`coneSectionCentroid K b₀ = orthProjOriginHyperplane b₀`, then `b₀` is the strict global minimizer
of `coneSectionVolume K` on `Metric.sphere 0 r ∩ K.strictDualCone`. -/
theorem strictMin_coneSectionVolume_sphere_of_centroid_eq_orthProj {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {r : ℝ} (hr : 0 < r) {b₀ : E}
    (hb₀_sphere : b₀ ∈ Metric.sphere (0 : E) r) (hb₀_dual : b₀ ∈ K.strictDualCone)
    (hcent : coneSectionCentroid K b₀ = orthProjOriginHyperplane b₀) :
    ∀ b ∈ Metric.sphere (0 : E) r ∩ K.strictDualCone, b ≠ b₀ →
      coneSectionVolume K b₀ < coneSectionVolume K b := by
  have hb₀_norm : ‖b₀‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hb₀_sphere
  intro b hb hne
  have hb_norm : ‖b‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hb.1
  have hgrad := hasGradientAt_volume_coneTruncated hint hb₀_dual
  have hlt := strictConvexOn_grad_lt hint hb₀_dual hb.2 hne.symm hgrad
  have hinner_nonneg : 0 ≤ ⟪(-(coneSectionVolume K b₀ / ‖b₀‖)) • coneSectionCentroid K b₀,
      b - b₀⟫ := by
    rw [hcent, orthProjOriginHyperplane_def, smul_smul, hb₀_norm, real_inner_smul_left,
      inner_sub_right, real_inner_self_eq_norm_sq, hb₀_norm]
    have hV_pos : 0 < coneSectionVolume K b₀ := coneSectionVolume_pos hint hb₀_dual
    have hcs : ⟪b₀, b⟫ ≤ r ^ 2 := by
      have h := real_inner_le_norm b₀ b
      rw [hb₀_norm, hb_norm, ← sq] at h
      exact h
    have hcoef_pos : 0 < (coneSectionVolume K b₀ / r) * (r ^ 2)⁻¹ := by positivity
    have hdiff : ⟪b₀, b⟫ - r ^ 2 ≤ 0 := sub_nonpos.mpr hcs
    rw [neg_mul, neg_mul]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hcoef_pos.le hdiff)
  have hW_lt : volume.real (coneTruncated K b₀) < volume.real (coneTruncated K b) := by linarith
  rw [coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb₀_dual,
    coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb.2,
    hb₀_norm, hb_norm]
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  exact mul_lt_mul_of_pos_left hW_lt (mul_pos hn_pos hr)

/-- **First-order optimality criterion for minimum-volume sphere cross-sections**:
for any radius `r > 0` and any `b₀ ∈ Metric.sphere 0 r ∩ K.strictDualCone`, `b₀` minimizes
`coneSectionVolume K` on `Metric.sphere 0 r ∩ K.strictDualCone` if and only if the cross-section
centroid coincides with the orthogonal projection of the origin onto `coneHyperplane b₀`,
`coneSectionCentroid K b₀ = orthProjOriginHyperplane b₀`. -/
theorem isMinOn_coneSectionVolume_sphere_iff_centroid_eq_orthProj {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {r : ℝ} (hr : 0 < r) {b₀ : E}
    (hb₀_sphere : b₀ ∈ Metric.sphere (0 : E) r) (hb₀_dual : b₀ ∈ K.strictDualCone) :
    IsMinOn (coneSectionVolume K) (Metric.sphere (0 : E) r ∩ K.strictDualCone) b₀ ↔
      coneSectionCentroid K b₀ = orthProjOriginHyperplane b₀ := by
  refine ⟨fun hmin ↦ ?_, fun hcent b hb ↦ ?_⟩
  · have hb₀_norm : ‖b₀‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hb₀_sphere
    let g : E := coneSectionVolumeGradient K b₀
    have hgrad := hasGradientAt_coneSectionVolume hint hb₀_dual
    have h_orth : ∀ v : E, ⟪b₀, v⟫ = 0 → ⟪g, v⟫ = 0 := by
      intro v hv
      let q : ℝ → ℝ := fun t ↦ r ^ 2 + t ^ 2 * ‖v‖ ^ 2
      have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by positivity
      have hnorm_eq : ∀ t : ℝ, ‖b₀ + t • v‖ = √(q t) := fun t ↦ by
        have hv' : ⟪v, b₀⟫ = 0 := by rw [real_inner_comm, hv]
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_add_left,
          inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hb₀_norm, hv, hv']
        dsimp only [q]
        ring_nf
      let φ : ℝ → ℝ := fun t ↦ r / √(q t)
      let γ : ℝ → E := fun t ↦ φ t • (b₀ + t • v)
      have hγ_sphere : ∀ t : ℝ, γ t ∈ Metric.sphere (0 : E) r := fun t ↦ by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          hnorm_eq t]
        have hsq_pos : 0 < √(q t) := Real.sqrt_pos.mpr (hq_pos t)
        dsimp [φ]
        field_simp [hsq_pos.ne']
      have hq_deriv : HasDerivAt q 0 0 := by
        have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add (r ^ 2)
        simpa [q] using h1
      have hsqrt_deriv : HasDerivAt (fun t ↦ √(q t)) 0 0 := by
        have h := hq_deriv.sqrt (hq_pos 0).ne'
        simpa using h
      have hφ_deriv : HasDerivAt φ 0 0 := by
        have h := (hasDerivAt_const (0 : ℝ) r).div hsqrt_deriv (Real.sqrt_pos.mpr (hq_pos 0)).ne'
        convert h using 1
        simp
      have hline_deriv : HasDerivAt (fun t : ℝ ↦ b₀ + t • v) v 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add b₀
        simpa using h
      have hγ_deriv : HasDerivAt γ v 0 := by
        have hφ0 : φ 0 = 1 := by
          simp [φ, q, Real.sqrt_sq hr.le, div_self hr.ne']
        exact (hφ_deriv.smul hline_deriv).congr_deriv (by simp [hφ0])
      have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
      have hγ0 : γ 0 = b₀ := by
        simp [γ, φ, q, Real.sqrt_sq hr.le, div_self hr.ne']
      have hlocal : IsLocalMin (fun t ↦ coneSectionVolume K (γ t)) 0 := by
        have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.sphere (0 : E) r ∩ K.strictDualCone := by
          filter_upwards [hγ_cont.preimage_mem_nhds (by
            rw [hγ0]; exact K.isOpen_strictDualCone.mem_nhds hb₀_dual)] with t ht
          exact ⟨hγ_sphere t, ht⟩
        refine hmem.mono fun t ht ↦ ?_
        dsimp only
        rw [hγ0]
        exact hmin ht
      have hcomp := (hγ0 ▸ hgrad.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv
      have hderiv0 := hlocal.hasDerivAt_eq_zero hcomp
      rw [hγ0] at hderiv0
      simpa [g, InnerProductSpace.toDual_apply_apply] using hderiv0
    let α : ℝ := ⟪b₀, g⟫ / r ^ 2
    let v_perp : E := g - α • b₀
    have hv_orth : ⟪b₀, v_perp⟫ = 0 := by
      simp only [v_perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hb₀_norm, α]
      field_simp [hr.ne']
      ring
    have hv_self : ⟪v_perp, v_perp⟫ = 0 := by
      have hg_perp := h_orth v_perp hv_orth
      calc ⟪v_perp, v_perp⟫
          = ⟪g - α • b₀, v_perp⟫ := rfl
        _ = ⟪g, v_perp⟫ - α * ⟪b₀, v_perp⟫ := by rw [inner_sub_left, real_inner_smul_left]
        _ = 0 := by rw [hg_perp, hv_orth, mul_zero, sub_zero]
    have hv_zero : v_perp = 0 := inner_self_eq_zero.mp hv_self
    have hg_eq : g = α • b₀ := sub_eq_zero.mp hv_zero
    have hV_pos : 0 < coneSectionVolume K b₀ := coneSectionVolume_pos hint hb₀_dual
    let n : ℝ := Module.finrank ℝ E
    have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
    have hcent_smul : coneSectionCentroid K b₀ = (((r ^ 2)⁻¹ - α / coneSectionVolume K b₀) / n) •
        b₀ := by
      have hgrad_eq : coneSectionVolume K b₀ •
          (orthProjOriginHyperplane b₀ - n • coneSectionCentroid K b₀) = α • b₀ := hg_eq
      have hsub : orthProjOriginHyperplane b₀ - n • coneSectionCentroid K b₀ =
          (α / coneSectionVolume K b₀) • b₀ := by
        apply smul_right_injective E hV_pos.ne'
        dsimp only
        rw [smul_smul, mul_div_cancel₀ _ hV_pos.ne']
        exact hgrad_eq
      rw [orthProjOriginHyperplane_def, hb₀_norm] at hsub
      have hnc : n • coneSectionCentroid K b₀ = ((r ^ 2)⁻¹ - α / coneSectionVolume K b₀) • b₀ := by
        have heq : (r ^ 2)⁻¹ • b₀ - (α / coneSectionVolume K b₀) • b₀ =
            n • coneSectionCentroid K b₀ := by
          rw [← hsub]
          module
        rw [← sub_smul] at heq
        exact heq.symm
      calc coneSectionCentroid K b₀
          = n⁻¹ • (n • coneSectionCentroid K b₀) := by
              rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
        _ = n⁻¹ • (((r ^ 2)⁻¹ - α / coneSectionVolume K b₀) • b₀) := by rw [hnc]
        _ = (((r ^ 2)⁻¹ - α / coneSectionVolume K b₀) / n) • b₀ := by
              rw [smul_smul, inv_mul_eq_div]
    let c_coef : ℝ := ((r ^ 2)⁻¹ - α / coneSectionVolume K b₀) / n
    have hc_hyp : ⟪b₀, coneSectionCentroid K b₀⟫ = 1 :=
      coneSectionCentroid_mem_coneHyperplane hint hb₀_dual
    rw [hcent_smul] at hc_hyp
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hb₀_norm] at hc_hyp
    have hc_val : c_coef = (r ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hc_hyp
    rw [hcent_smul]
    change c_coef • b₀ = orthProjOriginHyperplane b₀
    rw [hc_val, orthProjOriginHyperplane_def, hb₀_norm]
  · rcases eq_or_ne b b₀ with rfl | hne
    · exact le_rfl
    · exact (strictMin_coneSectionVolume_sphere_of_centroid_eq_orthProj hint hr hb₀_sphere
        hb₀_dual hcent b hb hne).le

private lemma exists_ball_lt_volume_coneTruncated_of_notMem_strictDualCone {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) {r : ℝ} (hr : 0 < r) {b₁ b_inf : E}
    (hb₁_sphere : b₁ ∈ Metric.sphere (0 : E) r) (hb₁_dual : b₁ ∈ K.strictDualCone)
    (hb_inf_dual : b_inf ∈ ProperCone.innerDual (K : Set E)) (hb_inf_not : b_inf ∉ K.strictDualCone)
    (M : ℝ) :
    ∃ ε > 0, ∀ b ∈ Metric.sphere (0 : E) r ∩ K.strictDualCone,
      ‖b - b_inf‖ < ε → M < volume.real (coneTruncated K b) := by
  rw [ProperCone.mem_strictDualCone_iff_forall_pos] at hb_inf_not
  push Not at hb_inf_not
  obtain ⟨x_inf, hx_inf_K, hx_inf_ne, hx_inf_nonpos⟩ := hb_inf_not
  have hx_inf_zero : ⟪b_inf, x_inf⟫ = 0 :=
    le_antisymm hx_inf_nonpos ((ProperCone.mem_innerDual.mp hb_inf_dual) hx_inf_K |>.trans_eq
      (real_inner_comm _ _))
  have hb₁x_pos : 0 < ⟪b₁, x_inf⟫ := K.inner_mem_strictDualCone_pos hb₁_dual hx_inf_K hx_inf_ne
  let x₀ : E := (⟪b₁, x_inf⟫)⁻¹ • x_inf
  have hx₀_sec : x₀ ∈ properConeSection K b₁ :=
    ⟨K.smul_mem hx_inf_K (inv_nonneg.mpr hb₁x_pos.le), by
    rw [mem_coneHyperplane, real_inner_smul_right, inv_mul_cancel₀ hb₁x_pos.ne']⟩
  have hx₀_orth : ⟪b_inf, x₀⟫ = 0 := by rw [real_inner_smul_right, hx_inf_zero, mul_zero]
  let p₁ : E := orthProjOriginHyperplane b₁
  have hb₁_ne : b₁ ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb₁_dual
  have hp₁ : p₁ ∈ coneHyperplane b₁ := orthProjOriginHyperplane_mem_coneHyperplane hb₁_ne
  let y₁ : E := coneSectionCentroid K b₁
  have hy₁ := coneSectionCentroid_mem_interior_section hint hb₁_dual
  let w_inf : (ℝ ∙ b₁)ᗮ := ⟨x₀ - p₁, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hx₀_sec.2, hp₁,
      sub_self]⟩
  let w₁ : (ℝ ∙ b₁)ᗮ := ⟨y₁ - p₁, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hy₁.2.2, hp₁,
      sub_self]⟩
  let S₁ : Set (ℝ ∙ b₁)ᗮ := {w : (ℝ ∙ b₁)ᗮ | (w : E) + p₁ ∈ K}
  have hw₁_int : w₁ ∈ interior S₁ := by
    let f : (ℝ ∙ b₁)ᗮ → E := fun w ↦ (w : E) + p₁
    have hf_cont : Continuous f := continuous_subtypeVal.add continuous_const
    have hsub : f ⁻¹' interior (K : Set E) ⊆ S₁ :=
      fun w hw ↦ interior_subset (s := (K : Set E)) hw
    exact interior_maximal hsub (isOpen_interior.preimage hf_cont)
      (by simpa [f, w₁] using hy₁.2.1)
  obtain ⟨ρ, hρ, hball_S₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw₁_int)
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hnb₁_norm : ‖b₁‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hb₁_sphere
  let C₀ : ℝ := ‖x₀‖ + (r + 1) * ‖y₁‖ + (r + 1) * ρ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hVball_pos : 0 < (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hρ⟩).ne'
      isBounded_ball.measure_lt_top.ne
  let K₀ : ℝ := ((n : ℝ) * r * C₀ ^ n)⁻¹ *
    (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ)
  have hK₀_pos : 0 < K₀ := by positivity
  let ε : ℝ := min 1 (K₀ / (2 * (|M| + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  refine ⟨ε, hε_pos, fun b hb hdist ↦ ?_⟩
  have hb_norm : ‖b‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hb.1
  let c : (ℝ ∙ b₁)ᗮ := (1 - ε) • w_inf + ε • w₁
  let B₁ : Set (ℝ ∙ b₁)ᗮ := Metric.ball c (ε * ρ)
  have hB₁_sub : B₁ ⊆ S₁ := by
    intro w hw
    have hz_norm : ‖w - c‖ < ε * ρ := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hw
    let w' : (ℝ ∙ b₁)ᗮ := w₁ + ε⁻¹ • (w - c)
    have hw'_mem : w' ∈ Metric.ball w₁ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [w', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hε_pos.le)]
      exact (inv_mul_lt_iff₀ hε_pos).mpr hz_norm
    have hw_eq : w = (1 - ε) • w_inf + ε • w' := by
      dsimp [w', c]
      simp only [smul_add, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
      abel
    have hw'_S₁ : w' ∈ S₁ := hball_S₁ hw'_mem
    have hw_inf_S₁ : w_inf ∈ S₁ := by simpa [S₁, w_inf] using hx₀_sec.1
    change (w : E) + p₁ ∈ K
    have hvec : (w : E) + p₁ = (1 - ε) • ((w_inf : E) + p₁) + ε • ((w' : E) + p₁) := by
      rw [hw_eq]
      simp only [Submodule.coe_add, SetLike.val_smul, smul_add]
      rw [add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
    rw [hvec]
    exact K.convex hw_inf_S₁ hw'_S₁ (sub_nonneg.mpr hε_le_one) hε_pos.le (by ring)
  have hB₁_bound : ∀ w ∈ B₁, ⟪b, (w : E) + p₁⟫ ≤ C₀ * ε := by
    intro w hw
    have hz_norm : ‖w - c‖ < ε * ρ := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hw
    let z : E := ((w - c : (ℝ ∙ b₁)ᗮ) : E)
    have hz_E : ‖z‖ ≤ ε * ρ := hz_norm.le
    have hwp : (w : E) + p₁ = (1 - ε) • x₀ + ε • y₁ + z := by
      have hcw : (w : E) = (c : E) + z := by simp [z]
      rw [hcw]
      simp only [c, Submodule.coe_add, SetLike.val_smul, w_inf, w₁, smul_sub]
      module
    rw [hwp, inner_add_right, inner_add_right, real_inner_smul_right b x₀ (1 - ε),
      real_inner_smul_right b y₁ ε]
    have h1 : ⟪b, x₀⟫ = ⟪b - b_inf, x₀⟫ := by rw [inner_sub_left, hx₀_orth, sub_zero]
    have h1_le : (1 - ε) * ⟪b, x₀⟫ ≤ ε * ‖x₀‖ := by
      rw [h1]
      have hle1 : ⟪b - b_inf, x₀⟫ ≤ ‖b - b_inf‖ * ‖x₀‖ := real_inner_le_norm _ _
      have hle2 : ‖b - b_inf‖ * ‖x₀‖ ≤ ε * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)
      calc (1 - ε) * ⟪b - b_inf, x₀⟫
          ≤ (1 - ε) * (ε * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (hle1.trans hle2) (sub_nonneg.mpr hε_le_one)
        _ ≤ 1 * (ε * ‖x₀‖) := by
            refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε * ‖x₀‖ := one_mul _
    have h2_le : ε * ⟪b, y₁⟫ ≤ ε * ((r + 1) * ‖y₁‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
      have := real_inner_le_norm b y₁
      rw [hb_norm] at this
      nlinarith [norm_nonneg y₁]
    have h3_le : ⟪b, z⟫ ≤ (r + 1) * (ε * ρ) := by
      have := real_inner_le_norm b z
      rw [hb_norm] at this
      calc ⟪b, z⟫ ≤ r * ‖z‖ := this
        _ ≤ (r + 1) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (r + 1) * (ε * ρ) := mul_le_mul_of_nonneg_left hz_E (by positivity)
    calc (1 - ε) * ⟪b, x₀⟫ + ε * ⟪b, y₁⟫ + ⟪b, z⟫
        ≤ ε * ‖x₀‖ + ε * ((r + 1) * ‖y₁‖) + (r + 1) * (ε * ρ) :=
          add_le_add (add_le_add h1_le h2_le) h3_le
      _ ≤ C₀ * ε := by dsimp [C₀]; nlinarith
  let f : (ℝ ∙ b₁)ᗮ → E := fun w ↦ (w : E) + p₁
  have hf_iso : Isometry f := (isometry_add_right p₁).comp isometry_subtypeVal
  let k₁ : Set E := properConeSection K b₁
  let μy : Measure E := (μHE[n - 1] : Measure E).restrict k₁
  have hμy_fin : IsFiniteMeasure μy :=
    ⟨by simpa [μy, k₁, Measure.restrict_apply_univ] using measure_coneSection_lt_top hint hb₁_dual⟩
  have hW_eq := volume_coneTruncated_eq_integral_coneSection hint hb₁_dual hb.2
  rw [hW_eq, hnb₁_norm]
  let fB : Set E := f '' B₁
  have hfB_sub : fB ⊆ k₁ := by
    rintro y ⟨w, hw, rfl⟩
    refine ⟨hB₁_sub hw, ?_⟩
    rw [mem_coneHyperplane, inner_add_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_add, hp₁]
  have hfB_meas : MeasurableSet fB := by
    have heq : fB = coneHyperplane b₁ ∩ Metric.ball (f c) (ε * ρ) := by
      ext y
      refine ⟨?_, fun ⟨hyH, hyB⟩ ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [mem_coneHyperplane, inner_add_right,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_add, hp₁]
        · simpa [hf_iso.dist_eq] using Metric.mem_ball.mp hw
      · have hw_orth : y - p₁ ∈ (ℝ ∙ b₁)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hyH, hp₁,
            sub_self]
        refine ⟨⟨y - p₁, hw_orth⟩, ?_, by simp [f]⟩
        rw [Metric.mem_ball, ← hf_iso.dist_eq]
        simpa [f] using hyB
    rw [heq]
    exact (isClosed_coneHyperplane b₁).measurableSet.inter isOpen_ball.measurableSet
  have hintegrand_int : Integrable (fun y : E ↦ (⟪b, y⟫ ^ n)⁻¹) μy := by
    have hcont : ContinuousOn (fun y : E ↦ (⟪b, y⟫ ^ n)⁻¹) k₁ := by
      refine ContinuousOn.inv₀ ((continuous_const.inner continuous_id).pow n).continuousOn
        fun y hy ↦ pow_ne_zero n (K.inner_mem_strictDualCone_pos hb.2 hy.1
          (fun h0 ↦ by have := hy.2; simp [h0] at this)).ne'
    obtain ⟨Bnd, hBnd⟩ := (isCompact_coneSection hb₁_dual).bddAbove_image hcont.norm
    refine Integrable.of_bound
      (hcont.aestronglyMeasurable (isClosed_coneSection K b₁).measurableSet) Bnd ?_
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₁).measurableSet] with y hy
    exact hBnd (Set.mem_image_of_mem _ hy)
  have hind_low : fB.indicator (fun _ ↦ ((C₀ * ε) ^ n)⁻¹) ≤ᵐ[μy]
      (fun y : E ↦ (⟪b, y⟫ ^ n)⁻¹) := by
    filter_upwards [ae_restrict_mem (isClosed_coneSection K b₁).measurableSet] with y hy
    by_cases hyf : y ∈ fB
    · rw [Set.indicator_of_mem hyf]
      rcases hyf with ⟨w, hw, rfl⟩
      have hy0 : f w ≠ 0 := by
        intro h0
        have : ⟪b₁, f w⟫ = 0 := by simp [h0]
        have hmem := (hfB_sub ⟨w, hw, rfl⟩).2
        simp [mem_coneHyperplane] at hmem
        linarith
      have hby_pos : 0 < ⟪b, f w⟫ := K.inner_mem_strictDualCone_pos hb.2 (hB₁_sub hw) hy0
      exact inv_anti₀ (pow_pos hby_pos n) (pow_le_pow_left₀ hby_pos.le (hB₁_bound w hw) n)
    · rw [Set.indicator_of_notMem hyf]
      have hy0 : y ≠ 0 := by intro h0; have := hy.2; simp [h0] at this
      have hby_pos : 0 < ⟪b, y⟫ := K.inner_mem_strictDualCone_pos hb.2 hy.1 hy0
      positivity
  have hvol_fB : μy.real fB = ε ^ (n - 1) *
      (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
    have hrank : Module.finrank ℝ (ℝ ∙ b₁)ᗮ = n - 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b₁)
      rw [finrank_span_singleton hb₁_ne] at hadd
      omega
    have hfB_eq : μy fB = (volume : Measure (ℝ ∙ b₁)ᗮ) B₁ := by
      dsimp only [μy]
      rw [Measure.restrict_apply hfB_meas, Set.inter_eq_left.mpr hfB_sub,
        ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := (ℝ ∙ b₁)ᗮ), hrank]
      exact hf_iso.euclideanHausdorffMeasure_image B₁
    have hball_scale : (volume : Measure (ℝ ∙ b₁)ᗮ) B₁ =
        ENNReal.ofReal (ε ^ (n - 1)) *
          (volume : Measure (ℝ ∙ b₁)ᗮ) (Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
      have hB₁_img : B₁ = (fun x : (ℝ ∙ b₁)ᗮ ↦ c + x) ''
          ((ε : ℝ) • Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
        ext w
        simp only [B₁, Metric.mem_ball, dist_eq_norm, Set.mem_image, Set.mem_smul_set]
        refine ⟨fun hw ↦ ⟨w - c, ⟨ε⁻¹ • (w - c), ?_, ?_⟩, add_sub_cancel c w⟩, ?_⟩
        · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
          exact (inv_mul_lt_iff₀ hε_pos).mpr hw
        · rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
        · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
          simpa [norm_smul, Real.norm_of_nonneg hε_pos.le] using
            mul_lt_mul_of_pos_left hy hε_pos
      have hadd_eq : (fun x : (ℝ ∙ b₁)ᗮ ↦ c + x) ''
          ((ε : ℝ) • Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) =
          (fun x : (ℝ ∙ b₁)ᗮ ↦ -c + x) ⁻¹'
            ((ε : ℝ) • Metric.ball (0 : (ℝ ∙ b₁)ᗮ) ρ) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨-c + x, hx, by simp⟩
      rw [hB₁_img, hadd_eq, measure_preimage_add,
        MeasureTheory.Measure.addHaar_smul_of_nonneg _ hε_pos.le, hrank]
    rw [Measure.real, hfB_eq, hball_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hε_pos.le _)]
    rfl
  have hlow_int : μy.real fB * ((C₀ * ε) ^ n)⁻¹ ≤ ∫ y in k₁, (⟪b, y⟫ ^ n)⁻¹ ∂μHE[n - 1] := by
    have hmono := integral_mono_ae ((integrable_const _).indicator hfB_meas) hintegrand_int
      hind_low
    rw [integral_indicator hfB_meas, setIntegral_const, smul_eq_mul] at hmono
    exact hmono
  have hlow_W : K₀ * ε⁻¹ ≤ ((n : ℝ) * r)⁻¹ * ∫ y in k₁, (⟪b, y⟫ ^ n)⁻¹ ∂μHE[n - 1] := by
    have h1 : ((n : ℝ) * r)⁻¹ * (μy.real fB * ((C₀ * ε) ^ n)⁻¹) ≤
        ((n : ℝ) * r)⁻¹ * ∫ y in k₁, (⟪b, y⟫ ^ n)⁻¹ ∂μHE[n - 1] :=
      mul_le_mul_of_nonneg_left hlow_int (by positivity)
    refine le_trans ?_ h1
    rw [hvol_fB]
    have hpow_split : ε ^ n = ε ^ (n - 1) * ε := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ]
    have h_eq : ((n : ℝ) * r)⁻¹ *
        (ε ^ (n - 1) * (volume : Measure (ℝ ∙ b₁)ᗮ).real (Metric.ball 0 ρ) *
          ((C₀ * ε) ^ n)⁻¹) = K₀ * ε⁻¹ := by
      rw [mul_pow, hpow_split, mul_inv, mul_inv]
      dsimp [K₀]
      field_simp [hε_pos.ne', (pow_ne_zero (n - 1) hε_pos.ne'), hC₀_pos.ne',
        (Nat.cast_pos.mpr hn_pos).ne', hr.ne']
    exact h_eq.ge
  have hlt_M : M < K₀ * ε⁻¹ := by
    have hε_le : ε ≤ K₀ / (2 * (|M| + 1)) := min_le_right _ _
    have h_inv : 2 * (|M| + 1) / K₀ ≤ ε⁻¹ := by
      rw [← inv_div]
      exact inv_anti₀ hε_pos hε_le
    have hmul := mul_le_mul_of_nonneg_left h_inv hK₀_pos.le
    have hcalc : K₀ * (2 * (|M| + 1) / K₀) = 2 * (|M| + 1) := by field_simp [hK₀_pos.ne']
    rw [hcalc] at hmul
    linarith [le_abs_self M, abs_nonneg M, hmul]
  exact hlt_M.trans_le hlow_W

/-- **Existence and uniqueness of the minimum-volume sphere cross-section**:
for every salient solid proper cone `K` (`(K : ConvexCone ℝ E).Salient`,
`(interior (K : Set E)).Nonempty`) and every radius `r > 0`, there exists a unique
`b₀ ∈ Metric.sphere 0 r ∩ K.strictDualCone` minimizing `coneSectionVolume K` on
`Metric.sphere 0 r ∩ K.strictDualCone` (equivalently, satisfying
`coneSectionCentroid K b₀ = orthProjOriginHyperplane b₀`). -/
theorem existsUnique_min_coneSectionVolume_sphere {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) (hint : (interior (K : Set E)).Nonempty)
    {r : ℝ} (hr : 0 < r) :
    ∃! b₀ : E, b₀ ∈ Metric.sphere (0 : E) r ∩ K.strictDualCone ∧
      IsMinOn (coneSectionVolume K) (Metric.sphere (0 : E) r ∩ K.strictDualCone) b₀ := by
  let S : Set E := Metric.sphere (0 : E) r ∩ K.strictDualCone
  obtain ⟨b_init, hb_init⟩ := (K.nonempty_strictDualCone_iff).mpr hsal
  have hb_init_ne : b_init ≠ 0 := ProperCone.ne_zero_of_mem_strictDualCone hint hb_init
  have hb_init_norm : 0 < ‖b_init‖ := norm_pos_iff.mpr hb_init_ne
  let b₁ : E := (r / ‖b_init‖) • b_init
  have hb₁_S : b₁ ∈ S := by
    refine ⟨?_, K.smul_mem_strictDualCone hb_init (div_pos hr hb_init_norm)⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hb_init_norm.ne']
  let W : E → ℝ := fun b ↦ volume.real (coneTruncated K b)
  let M : ℝ := W b₁ + 1
  let C : Set E := S ∩ {b : E | W b ≤ M}
  have hC_closed : IsClosed C := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro b_inf hb_cl
    have hcl_sub :
        closure C ⊆ Metric.sphere (0 : E) r ∩ (ProperCone.innerDual (K : Set E) : Set E) := by
      refine closure_minimal ?_ (isClosed_sphere.inter
        (ProperCone.innerDual (K : Set E)).isClosed)
      intro b hb
      exact ⟨hb.1.1, K.strictDualCone_subset_innerDual hb.1.2⟩
    have hb_inf_mem := hcl_sub hb_cl
    have hb_inf_dual : b_inf ∈ K.strictDualCone := by
      by_contra hnot
      obtain ⟨ε, hε_pos, hC_empty⟩ :=
        exists_ball_lt_volume_coneTruncated_of_notMem_strictDualCone hint hr hb₁_S.1 hb₁_S.2
          hb_inf_mem.2 hnot M
      obtain ⟨b, hbC, hdb⟩ := Metric.mem_closure_iff.mp hb_cl ε hε_pos
      exact absurd (hC_empty b hbC.1 (by simpa [dist_eq_norm, norm_sub_rev] using hdb))
        (not_lt_of_ge hbC.2)
    refine ⟨⟨hb_inf_mem.1, hb_inf_dual⟩, ?_⟩
    have hW_cont : ContinuousOn W K.strictDualCone := fun b hb ↦
      (hasFDerivAt_volume_coneTruncated hint hb).continuousAt.continuousWithinAt
    have hb_cl' : b_inf ∈ closure C := hb_cl
    change W b_inf ≤ M
    by_contra! hgt
    obtain ⟨U, hU_open, hb_inf_U, hU_gt⟩ :
        ∃ U, IsOpen U ∧ b_inf ∈ U ∧ ∀ b ∈ U ∩ K.strictDualCone, M < W b := by
      have hnhds : {b : E | M < W b} ∈ 𝓝[K.strictDualCone] b_inf :=
        (hW_cont b_inf hb_inf_dual).preimage_mem_nhdsWithin (Ioi_mem_nhds hgt)
      rw [K.isOpen_strictDualCone.nhdsWithin_eq hb_inf_dual] at hnhds
      obtain ⟨U, hU_sub, hU_open, hb_inf_U⟩ := _root_.mem_nhds_iff.mp hnhds
      exact ⟨U, hU_open, hb_inf_U, fun b hb ↦ hU_sub hb.1⟩
    have hU_nhds : U ∈ 𝓝 b_inf := hU_open.mem_nhds hb_inf_U
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨b, hbC, hdb⟩ := Metric.mem_closure_iff.mp hb_cl' ε hε
    have hbU : b ∈ U := hball (by simpa [dist_comm] using hdb)
    exact (not_lt_of_ge hbC.2) (hU_gt b ⟨hbU, hbC.1.2⟩)
  have hC_compact : IsCompact C :=
    (isCompact_sphere (0 : E) r).of_isClosed_subset hC_closed fun _ hb ↦ hb.1.1
  have hC_nonempty : C.Nonempty := ⟨b₁, hb₁_S, by dsimp [M]; linarith⟩
  have hW_cont_C : ContinuousOn W C := fun b hb ↦
    (hasFDerivAt_volume_coneTruncated hint hb.1.2).continuousAt.continuousWithinAt
  obtain ⟨b₀, hb₀_C, hb₀_min_C⟩ := hC_compact.exists_isMinOn hC_nonempty hW_cont_C
  have hb₀_min_W : IsMinOn W S b₀ := by
    intro b hb
    change W b₀ ≤ W b
    by_cases hbC : b ∈ C
    · exact hb₀_min_C hbC
    · have hgt : M < W b := not_le.mp fun hle ↦ hbC ⟨hb, hle⟩
      have hb₀_le_b₁ : W b₀ ≤ W b₁ := hb₀_min_C ⟨hb₁_S, by dsimp [M]; linarith⟩
      linarith [show W b₁ < M by dsimp [M]; linarith]
  have hb₀_min_V : IsMinOn (coneSectionVolume K) S b₀ := by
    intro b hb
    change coneSectionVolume K b₀ ≤ coneSectionVolume K b
    have hb_norm : ‖b‖ = r := by simpa [S, Metric.mem_sphere, dist_zero_right] using hb.1
    have hb₀_norm : ‖b₀‖ = r := by simpa [S, Metric.mem_sphere, dist_zero_right] using hb₀_C.1.1
    rw [coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb₀_C.1.2,
      coneSectionVolume_eq_finrank_mul_norm_mul_volume_coneTruncated hint hb.2,
      hb₀_norm, hb_norm]
    have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
    exact mul_le_mul_of_nonneg_left (hb₀_min_W hb) (mul_nonneg hn_pos.le hr.le)
  refine ⟨b₀, ⟨hb₀_C.1, hb₀_min_V⟩, fun b ⟨hb_S, hb_min⟩ ↦ ?_⟩
  have hcent := (isMinOn_coneSectionVolume_sphere_iff_centroid_eq_orthProj hint hr hb₀_C.1.1
    hb₀_C.1.2).mp hb₀_min_V
  have hstrict := strictMin_coneSectionVolume_sphere_of_centroid_eq_orthProj hint hr hb₀_C.1.1
    hb₀_C.1.2 hcent
  by_contra hne
  exact not_le_of_gt (hstrict b hb_S hne) (hb_min hb₀_C.1)

end ConvexityAndSphereOptimality

section WetterlingWitnesses

/-- Non-vacuity witness for Wetterling's theorems on `EuclideanSpace ℝ (Fin 2)`:
for `ProperCone.nonnegOrthant (Fin 2)`, `coneSectionVolume` attains a unique global minimum
on `Metric.sphere 0 1 ∩ (ProperCone.nonnegOrthant (Fin 2)).strictDualCone`, and at every point
of the strict dual cone `coneSectionVolume` has a genuine Fréchet gradient given by
`coneSectionVolumeGradient`. -/
theorem existsUnique_min_coneSectionVolume_nonnegOrthant_finTwo :
    ∃! b₀ : EuclideanSpace ℝ (Fin 2),
      b₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
          (ProperCone.nonnegOrthant (Fin 2)).strictDualCone ∧
        IsMinOn (coneSectionVolume (ProperCone.nonnegOrthant (Fin 2)))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
            (ProperCone.nonnegOrthant (Fin 2)).strictDualCone) b₀ := by
  have hsal : ((ProperCone.nonnegOrthant (Fin 2) :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin 2)))).Salient := by
    rw [← ProperCone.isSalient_iff_salient_toConvexCone]
    exact (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient
  have hint : (interior (ProperCone.nonnegOrthant (Fin 2) :
      Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSolid.interior_nonempty
  exact existsUnique_min_coneSectionVolume_sphere hsal hint zero_lt_one

end WetterlingWitnesses

end Convex
