/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Grassmannian Projection Tail Bounds and Marstrand's Projection Theorem

Small-ball anti-concentration and negative-moment bounds for orthogonal projections under
`MeasureTheory.grassmannianMeasure`, together with both parts of Marstrand's projection theorem
for analytic and Borel subsets of `EuclideanSpace ℝ (Fin n)` under standard Lean axioms.

## Main results

- `MeasureTheory.uniformSphereMeasure_abs_inner_lt_le`: uniform linear anti-concentration on the
  unit sphere of any finite-dimensional real inner product space of dimension `≥ 1`.
- `MeasureTheory.map_norm_apply_sq_grassmannianMeasure`: exact $\mathrm{Beta}(m/2, (n - m)/2)$
  law of squared Grassmannian projections of a unit vector.
- `MeasureTheory.grassmannianMeasure_norm_proj_lt_le`: Grassmannian small-ball projection tail
  bound.
- `MeasureTheory.lintegral_norm_proj_rpow_neg_le` and
  `MeasureTheory.lintegral_norm_proj_rpow_neg_eq_top`: subcritical negative-moment bound and
  critical-exponent divergence.
- `MeasureTheory.ae_dimH_image_proj_eq_of_analyticSet` and `MeasureTheory.ae_dimH_image_proj_eq`:
  Marstrand's projection theorem (dimension preservation for $\dim_{\mathrm{H}} A \le m$).
- `MeasureTheory.ae_hausdorffMeasure_image_proj_pos_of_analyticSet` and
  `MeasureTheory.ae_hausdorffMeasure_image_proj_pos`: Marstrand's projection theorem (positive
  $m$-dimensional Hausdorff measure for $\dim_{\mathrm{H}} A > m$).
- `MeasureTheory.ae_dimH_image_proj_segment_fin_two` and
  `MeasureTheory.ae_hausdorffMeasure_image_proj_closedBall_pos_fin_two`: planar segment and closed
  disk witnesses, including an explicit exceptional projection direction.

## References

- J. M. Marstrand, *Some fundamental geometrical properties of plane sets of fractional
  dimensions*, Proc. London Math. Soc. (3) **4** (1954), 257–302,
  `doi:10.1112/plms/s3-4.1.257`.
- R. Kaufman, *On Hausdorff dimension of projections*, Mathematika **15** (1968), 153–155,
  `doi:10.1112/s0025579300002503`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, `doi:10.1017/CBO9780511623813`,
  `ISBN 0-521-46576-1`.
- P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781316227619`.
* Terence L. J. Harris, Pertti Mattila, *On the parabolic Hausdorff dimension of orthogonal
  projections*, arXiv:2606.27191 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Metric ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace MeasureTheory

namespace MeasureTheory

/-! ### 1. Beta Lower-Tail Helper and Sphere Linear Anti-Concentration -/

private lemma betaMeasure_Iio_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      betaMeasure a b (Iio t) ≤ ENNReal.ofReal C * ENNReal.ofReal (t ^ a) := by
  have hB : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  let Kb : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - 1))
  let M : ℝ := (1 / ProbabilityTheory.beta a b) * Kb
  have hM : 0 < M := mul_pos (one_div_pos.mpr hB) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let C : ℝ := max ((2 : ℝ) ^ a) (M / a)
  have hC : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos a) (le_max_left _ _)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hae := TauCeti.Probability.ae_mem_Ioo_betaMeasure a b; rw [ae_iff] at hae
    have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | x ∉ Ioo (0 : ℝ) 1} :=
      fun _ hx hxIoo ↦ not_lt_of_ge hxIoo.1.le hx
    rw [measure_mono_null hsub hae]; exact zero_le
  by_cases ht_half : 1 / 2 ≤ t
  · have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
    have h1 : (1 : ℝ) ≤ C * t ^ a := calc
      (1 : ℝ) = (2 * (1 / 2) : ℝ) ^ a := by norm_num
      _ = (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a := Real.mul_rpow zero_le_two (by norm_num)
      _ ≤ (2 : ℝ) ^ a * t ^ a := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by norm_num) ht_half ha.le) (Real.rpow_nonneg zero_le_two a)
      _ ≤ C * t ^ a := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht a)
    calc betaMeasure a b (Iio t) ≤ betaMeasure a b univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (C * t ^ a) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal C * ENNReal.ofReal (t ^ a) := ENNReal.ofReal_mul hC.le
  · push Not at ht_half
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo a b,
      withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hinter : Iio t ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans (by linarith)⟩⟩
    rw [hinter]
    have hpdf_le : ∀ x ∈ Ioo (0 : ℝ) t,
        betaPDF a b x ≤ ENNReal.ofReal M * ENNReal.ofReal (x ^ (a - 1)) := fun x hx ↦ by
      rw [betaPDF_of_pos_lt_one hx.1 (hx.2.trans (by linarith)), ← ENNReal.ofReal_mul hM.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1mx : (1 - x) ^ (b - 1) ≤ Kb := by
        rcases le_or_gt 0 (b - 1) with hb1 | hb1
        · exact (Real.rpow_le_rpow (x := 1 - x) (y := 1) (z := b - 1) (by linarith [hx.2])
            (by linarith [hx.1]) hb1).trans (by rw [Real.one_rpow]; exact le_max_left _ _)
        · have hneg : b - 1 = -(1 - b) := by ring
          have hle_pos : (1 / 2 : ℝ) ^ (1 - b) ≤ (1 - x) ^ (1 - b) :=
            Real.rpow_le_rpow (by norm_num) (by linarith [hx.2]) (by linarith)
          rw [hneg, Real.rpow_neg (by linarith [hx.2])]
          refine (inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hle_pos).trans ?_
          rw [← Real.rpow_neg (by norm_num), ← hneg]; exact le_max_right _ _
      calc 1 / ProbabilityTheory.beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1)
          ≤ 1 / ProbabilityTheory.beta a b * x ^ (a - 1) * Kb := mul_le_mul_of_nonneg_left h1mx
              (mul_nonneg (one_div_nonneg.mpr hB.le) (Real.rpow_nonneg hx.1.le _))
        _ = M * x ^ (a - 1) := by ring
    have hint_on : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1)) (Ioo 0 t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) t)] fun x : ℝ ↦ x ^ (a - 1) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ Real.rpow_nonneg hx.1.le _
    have hlint : ∫⁻ x in Ioo (0 : ℝ) t, ENNReal.ofReal (x ^ (a - 1)) =
        ENNReal.ofReal (t ^ a / a) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht_pos.le, integral_rpow (Or.inl (by linarith))]
      simp [sub_add_cancel, Real.zero_rpow ha.ne']
    calc ∫⁻ x in Ioo (0 : ℝ) t, betaPDF a b x
        ≤ ∫⁻ x in Ioo (0 : ℝ) t, ENNReal.ofReal M * ENNReal.ofReal (x ^ (a - 1)) :=
          setLIntegral_mono' measurableSet_Ioo hpdf_le
      _ = ENNReal.ofReal M * ENNReal.ofReal (t ^ a / a) := by
          rw [lintegral_const_mul (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ (a - 1))) _ (by fun_prop),
            hlint]
      _ = ENNReal.ofReal ((M / a) * t ^ a) := by rw [← ENNReal.ofReal_mul hM.le]; congr 1; ring
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (t ^ a) := by
          rw [← ENNReal.ofReal_mul hC.le]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le a))

private lemma le_ofReal_mul_ofReal_mul_inv_zero {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (x : ℝ≥0∞) :
    x ≤ ENNReal.ofReal C * ENNReal.ofReal a * (ENNReal.ofReal 0)⁻¹ := by
  rw [ENNReal.ofReal_zero, ENNReal.inv_zero,
    ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne' (ENNReal.ofReal_pos.mpr ha).ne')]
  exact le_top

/-- **Uniform anti-concentration for linear observables on the unit sphere**: on any
finite-dimensional real inner product space `E` with `1 ≤ Module.finrank ℝ E`, there exists
`C > 0` such that `uniformSphereMeasure E {u | |⟪v, u⟫_ℝ| < δ} ≤
ofReal C * ofReal δ * (ofReal ‖v‖)⁻¹` for all `v : E` and `δ > 0`. -/
theorem uniformSphereMeasure_abs_inner_lt_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E) (δ : ℝ), 0 < δ →
      TauCeti.Probability.uniformSphereMeasure E {u : sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| < δ} ≤
        ENNReal.ofReal C * ENNReal.ofReal δ * (ENNReal.ofReal ‖v‖)⁻¹ := by
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · refine ⟨1, zero_lt_one, fun v δ hδ ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · rw [norm_zero]
      exact le_ofReal_mul_ofReal_mul_inv_zero zero_lt_one hδ _
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : sphere (0 : E) 1 :=
        ⟨‖v‖⁻¹ • v, by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hv⟩
      have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
      by_cases hlt : δ ≤ ‖v‖
      · rw [TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one hd1.symm e]
        have hmeas : MeasurableSet {u : sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| < δ} :=
          (isOpen_lt (continuous_const.inner continuous_subtypeVal).abs
            continuous_const).measurableSet
        have he_val : |⟪v, (e : E)⟫_ℝ| = ‖v‖ := by
          simp only [e, inner_smul_right, real_inner_self_eq_norm_sq]
          rw [show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp, abs_of_pos hnv]
        have he_not : e ∉ {u : sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| < δ} := by
          rw [mem_ofPred_eq, he_val]; exact not_lt_of_ge hlt
        have hne_not : -e ∉ {u : sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| < δ} := by
          change ¬ |⟪v, -(e : E)⟫_ℝ| < δ; rw [inner_neg_right, abs_neg, he_val]
          exact not_lt_of_ge hlt
        simp [Measure.dirac_apply' _ hmeas, he_not, hne_not]
      · push Not at hlt
        have hv0 : ENNReal.ofReal ‖v‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hnv).ne'
        calc TauCeti.Probability.uniformSphereMeasure E {u | |⟪v, (u : E)⟫_ℝ| < δ}
            ≤ TauCeti.Probability.uniformSphereMeasure E univ := measure_mono (subset_univ _)
          _ = ENNReal.ofReal ‖v‖ * (ENNReal.ofReal ‖v‖)⁻¹ := by
              rw [measure_univ, ENNReal.mul_inv_cancel hv0 ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal δ * (ENNReal.ofReal ‖v‖)⁻¹ := by
              rw [ENNReal.ofReal_one, one_mul]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hlt.le) _
  · have hb : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 :=
      div_pos (sub_pos.mpr (by exact_mod_cast hd2)) two_pos
    obtain ⟨C, hC, hbeta⟩ := betaMeasure_Iio_le (a := 1 / 2) (by norm_num) hb
    refine ⟨C, hC, fun v δ hδ ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · rw [norm_zero]
      exact le_ofReal_mul_ofReal_mul_inv_zero hC hδ _
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hset : {u : sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| < δ} =
          (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ 2) ⁻¹' Iio (δ ^ 2) := by
        ext u; simp only [mem_ofPred_eq, mem_preimage, mem_Iio]
        rw [← abs_of_pos hδ, ← sq_lt_sq, abs_of_pos hδ]
      have hmeas_sq : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ ^ 2) :=
        ((continuous_const.inner continuous_subtypeVal).pow 2).measurable
      rw [hset, ← Measure.map_apply hmeas_sq measurableSet_Iio,
        TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd2 v,
        Measure.map_apply (measurable_const_mul (‖v‖ ^ 2)) measurableSet_Iio]
      have hpre : (fun x : ℝ ↦ ‖v‖ ^ 2 * x) ⁻¹' Iio (δ ^ 2) = Iio ((δ / ‖v‖) ^ 2) := by
        ext x; simp only [mem_preimage, mem_Iio]
        rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hnv), mul_comm]
      have hrpow : (((δ / ‖v‖) ^ 2) ^ (1 / 2 : ℝ)) = δ * ‖v‖⁻¹ := by
        rw [← Real.rpow_natCast (δ / ‖v‖) 2, ← Real.rpow_mul (div_pos hδ hnv).le]
        norm_num [div_eq_mul_inv]
      rw [hpre]; exact (hbeta _ (sq_nonneg _)).trans_eq
        (by rw [hrpow, ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_inv_of_pos hnv, mul_assoc])

/-! ### 2. Exact Beta Pushforward, Tail Bound, and Negative Moments on the Grassmannian -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Grass (n m : ℕ) := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m

private lemma continuous_eval_proj (n m : ℕ) : Continuous fun p : Grass n m × Euc n ↦ p.1.val p.2 :=
  isBoundedBilinearMap_apply.continuous.comp (continuous_subtypeVal.prodMap continuous_id)

private lemma coe_eq_id_of_projectionGrassmannian_self {m : ℕ} (P : Grass m m) :
    P.val = ContinuousLinearMap.id ℝ (Euc m) := by
  have hP : P.val ∈ projectionGrassmannian (Euc m) (Module.finrank ℝ (Euc m)) := by
    rw [finrank_euclideanSpace_fin]; exact P.property
  rwa [projectionGrassmannian_finrank, mem_singleton_iff] at hP

private def unitSphereOfNeZero {n : ℕ} {x : Euc n} (hx : x ≠ 0) : sphere (0 : Euc n) 1 :=
  ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hx⟩

private lemma norm_proj_eq_mul_unitSphere {n m : ℕ} {x : Euc n} (hx : x ≠ 0) (P : Grass n m) :
    ‖P.val x‖ = ‖x‖ * ‖P.val (unitSphereOfNeZero hx).val‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [show P.val (unitSphereOfNeZero hx).val =
      ‖x‖⁻¹ • P.val x from P.val.map_smul ‖x‖⁻¹ x, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), ← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul]

private lemma measurable_norm_proj_sq (n m : ℕ) (v : Euc n) :
    Measurable fun P : Grass n m ↦ ‖P.val v‖ ^ 2 :=
  (((continuous_eval_proj n m).comp
    (continuous_id.prodMk continuous_const)).norm.pow 2).measurable

private def orthSphereAct {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    sphere (0 : Euc n) 1 → sphere (0 : Euc n) 1 :=
  Subtype.map (orthToLinearIsometryEquiv Q) fun _ hx ↦ by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp hx

private lemma continuous_orthSphereAct (n : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × sphere (0 : Euc n) 1 ↦
      orthSphereAct p.1 p.2 :=
  Continuous.subtype_mk (isBoundedBilinearMap_apply.continuous.comp
    ((continuous_orthToLinearIsometryEquiv n).prodMap continuous_subtypeVal)) _

private lemma map_orthogonalHaarProbMeasure_orthSphereAct {n : ℕ} (u : sphere (0 : Euc n) 1) :
    (orthogonalHaarProbMeasure n).map (fun Q ↦ orthSphereAct Q u) =
      TauCeti.Probability.uniformSphereMeasure (Euc n) := by
  let γ := orthogonalHaarProbMeasure n
  let σ := TauCeti.Probability.uniformSphereMeasure (Euc n)
  have : Nontrivial (Euc n) := ⟨⟨u.val, 0, ne_zero_of_mem_sphere one_ne_zero u⟩⟩
  ext s hs
  let g : sphere (0 : Euc n) 1 → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  let f : Matrix.orthogonalGroup (Fin n) ℝ × sphere (0 : Euc n) 1 → ℝ≥0∞ :=
    fun p ↦ g (orthSphereAct p.1 p.2)
  have hf : Measurable f := hg.comp (continuous_orthSphereAct n).measurable
  have hact_r : ∀ Q, Measurable (orthSphereAct (n := n) Q) := fun _ ↦
    ((continuous_orthSphereAct n).comp (continuous_const.prodMk continuous_id)).measurable
  have hact_l : ∀ w, Measurable (fun Q ↦ orthSphereAct Q w) := fun _ ↦
    ((continuous_orthSphereAct n).comp (continuous_id.prodMk continuous_const)).measurable
  have hLHS : ∫⁻ w, ∫⁻ Q, f (Q, w) ∂γ ∂σ = (γ.map (fun Q ↦ orthSphereAct Q u)) s := by
    have hinner : ∀ w, ∫⁻ Q, f (Q, w) ∂γ = (γ.map (fun Q ↦ orthSphereAct Q u)) s := fun w ↦ by
      obtain ⟨U, hU⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
        (v := fun _ : Unit ↦ u.val) (w := fun _ : Unit ↦ w.val) fun _ _ ↦ by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere w]
      obtain ⟨R, hR⟩ := orthToLinearIsometryEquiv_surjective n U
      have hw : orthSphereAct R u = w :=
        Subtype.ext (by change orthToLinearIsometryEquiv R u.val = w.val; rw [hR]; exact hU ())
      rw [← hw]
      have hmul : ∀ Q, orthSphereAct Q (orthSphereAct R u) = orthSphereAct (Q * R) u := fun Q ↦
        Subtype.ext (by
          change orthToLinearIsometryEquiv Q (orthToLinearIsometryEquiv R u.val) =
            orthToLinearIsometryEquiv (Q * R) u.val; rw [map_mul]; rfl)
      change ∫⁻ Q, g (orthSphereAct Q (orthSphereAct R u)) ∂γ = _; simp_rw [hmul]
      rw [lintegral_mul_right_eq_self (fun Q ↦ g (orthSphereAct Q u)) R,
        ← lintegral_map hg (hact_l u), lintegral_indicator_one hs]
    simp_rw [hinner]; simp [σ]
  have hRHS : ∫⁻ Q, ∫⁻ w, f (Q, w) ∂σ ∂γ = σ s := by
    have hinner : ∀ Q, ∫⁻ w, f (Q, w) ∂σ = σ s := fun Q ↦ by
      change ∫⁻ w, g (orthSphereAct Q w) ∂σ = σ s
      rw [← lintegral_map hg (hact_r Q), orthSphereAct,
        (orthToLinearIsometryEquiv Q).map_uniformSphereMeasure, lintegral_indicator_one hs]
    simp_rw [hinner]; simp [γ]
  have hfub := (lintegral_prod (μ := γ) (ν := σ) f hf.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := σ) f hf.aemeasurable)
  rw [hRHS, hLHS] at hfub; exact hfub.symm

/-- **Exact Beta law of squared Grassmannian projections**: for `1 ≤ m < n` and any unit vector
`u`, `(grassmannianMeasure n m hmn.le).map (fun P ↦ ‖P.1 u.1‖ ^ 2)` equals
`betaMeasure (m / 2) ((n - m) / 2)`. -/
theorem map_norm_apply_sq_grassmannianMeasure {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (grassmannianMeasure n m hmn.le).map (fun P ↦ ‖P.val u.val‖ ^ 2) =
      betaMeasure ((m : ℝ) / 2) (((n - m : ℕ) : ℝ) / 2) := by
  let P₀ := stdCoordProj n m hmn.le
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
  have hs_ne : s.Nonempty := ⟨⟨0, by omega⟩, by simp [s]; omega⟩
  have hsc_ne : sᶜ.Nonempty := ⟨⟨m, hmn⟩, by simp [s]⟩
  have hs_card : s.card = m := by
    have hbij : s = Finset.univ.map ⟨Fin.castLE hmn.le, Fin.castLE_injective hmn.le⟩ := by
      ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hsc_card : sᶜ.card = n - m := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hact_meas : Measurable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthSphereAct Q u) :=
    ((continuous_orthSphereAct n).comp (continuous_id.prodMk continuous_const)).measurable
  have hsum_meas : Measurable (fun w : sphere (0 : Euc n) 1 ↦ ∑ i ∈ s, (w.val i) ^ 2) := by fun_prop
  rw [grassmannianMeasure_def, Measure.map_map (measurable_norm_proj_sq n m u.val)
    (measurable_orthConjProj_left P₀)]
  have hcomp : (fun P : Grass n m ↦ ‖P.val u.val‖ ^ 2) ∘ (fun Q ↦ orthConjProj Q P₀) =
      ((fun w : sphere (0 : Euc n) 1 ↦ ∑ i ∈ s, (w.val i) ^ 2) ∘
        (fun Q ↦ orthSphereAct Q u)) ∘ Inv.inv := by
    funext Q; simp only [Function.comp_apply, orthConjProj_apply, LinearIsometryEquiv.norm_map]
    have hinv : (orthToLinearIsometryEquiv Q).symm u.val = (orthSphereAct Q⁻¹ u).val := by
      change (orthToLinearIsometryEquiv Q).symm u.val = orthToLinearIsometryEquiv Q⁻¹ u.val
      rw [map_inv, LinearIsometryEquiv.coe_inv]
    rw [hinv, EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin n, ((P₀.val (orthSphereAct Q⁻¹ u).val) i) ^ 2 =
        if i ∈ s then ((orthSphereAct Q⁻¹ u).val i) ^ 2 else 0 := fun i ↦ by
      have hcoord := stdCoordProj_apply_ofLp n m hmn.le (orthSphereAct Q⁻¹ u).val i
      change ((P₀.val (orthSphereAct Q⁻¹ u).val).ofLp i) ^ 2 = _
      rw [hcoord]; by_cases hi : i.val < m <;> simp [s, hi]
    simp_rw [hterm]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcomp, ← Measure.map_map (hsum_meas.comp hact_meas) measurable_inv, Measure.map_inv_eq_self,
    ← Measure.map_map hsum_meas hact_meas, map_orthogonalHaarProbMeasure_orthSphereAct u,
    TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hs_card, hsc_card]

/-- **Grassmannian small-ball projection norm bound**: for `1 ≤ m ≤ n`, there exists `C > 0`
such that `grassmannianMeasure n m hm {P | ‖P.1 x‖ < δ} ≤ ofReal C * ofReal (δ ^ m) *
(ofReal (‖x‖ ^ m))⁻¹` for all `x` and `δ > 0`. -/
theorem grassmannianMeasure_norm_proj_lt_le {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ →
      grassmannianMeasure n m hm {P | ‖P.val x‖ < δ} ≤
        ENNReal.ofReal C * ENNReal.ofReal (δ ^ m) * (ENNReal.ofReal (‖x‖ ^ m))⁻¹ := by
  have hm_ne0 : m ≠ 0 := by omega
  rcases eq_or_lt_of_le hm with rfl | hmn
  · refine ⟨1, zero_lt_one, fun x δ hδ ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, zero_pow hm_ne0]
      exact le_ofReal_mul_ofReal_mul_inv_zero zero_lt_one (pow_pos hδ m) _
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      by_cases hlt : δ ≤ ‖x‖
      · have hemp : {P : Grass m m | ‖P.val x‖ < δ} = ∅ := by
          ext P; simp [coe_eq_id_of_projectionGrassmannian_self P, not_lt_of_ge hlt]
        simp [hemp]
      · push Not at hlt
        have hx0 : ENNReal.ofReal (‖x‖ ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hnx m)).ne'
        calc grassmannianMeasure m m le_rfl {P | ‖P.val x‖ < δ}
            ≤ grassmannianMeasure m m le_rfl univ := measure_mono (subset_univ _)
          _ = ENNReal.ofReal (‖x‖ ^ m) * (ENNReal.ofReal (‖x‖ ^ m))⁻¹ := by
              rw [measure_univ, ENNReal.mul_inv_cancel hx0 ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal (δ ^ m) * (ENNReal.ofReal (‖x‖ ^ m))⁻¹ := by
              rw [ENNReal.ofReal_one, one_mul]
              exact mul_le_mul_left
                (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hnx.le hlt.le m)) _
  · have ha : 0 < (m : ℝ) / 2 := div_pos (by exact_mod_cast hm1) two_pos
    have hb : 0 < ((n - m : ℕ) : ℝ) / 2 :=
      div_pos (by exact_mod_cast Nat.sub_pos_of_lt hmn) two_pos
    obtain ⟨C, hC, hbeta⟩ := betaMeasure_Iio_le ha hb
    refine ⟨C, hC, fun x δ hδ ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, zero_pow hm_ne0]
      exact le_ofReal_mul_ofReal_mul_inv_zero hC (pow_pos hδ m) _
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u := unitSphereOfNeZero hx
      have hq_pos : 0 < δ / ‖x‖ := div_pos hδ hnx
      have hset : {P : Grass n m | ‖P.val x‖ < δ} =
          (fun P ↦ ‖P.val u.val‖ ^ 2) ⁻¹' Iio ((δ / ‖x‖) ^ 2) := by
        ext P; simp only [mem_ofPred_eq, mem_preimage, mem_Iio, norm_proj_eq_mul_unitSphere hx P]
        rw [← lt_div_iff₀' hnx, ← abs_of_nonneg (norm_nonneg (P.val u.val)),
          ← abs_of_pos hq_pos, ← sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hq_pos]
      rw [hset, ← Measure.map_apply (measurable_norm_proj_sq n m u.val) measurableSet_Iio,
        map_norm_apply_sq_grassmannianMeasure hm1 hmn u]
      have hrpow : (((δ / ‖x‖) ^ 2) ^ ((m : ℝ) / 2)) = δ ^ m * (‖x‖ ^ m)⁻¹ := by
        rw [← Real.rpow_natCast (δ / ‖x‖) 2, ← Real.rpow_mul hq_pos.le,
          show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring,
          Real.rpow_natCast, div_pow, div_eq_mul_inv]
      exact (hbeta _ (sq_nonneg _)).trans_eq (by
        rw [hrpow, ENNReal.ofReal_mul (pow_nonneg hδ.le m),
          ENNReal.ofReal_inv_of_pos (pow_pos hnx m), mul_assoc])

private lemma lintegral_norm_proj_rpow_neg_eq_beta {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    {x : Euc n} (hx : x ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∫⁻ P, ENNReal.ofReal ‖P.val x‖ ^ (-s) ∂(grassmannianMeasure n m hmn.le) =
      ENNReal.ofReal ‖x‖ ^ (-s) *
        ∫⁻ t, ENNReal.ofReal t ^ (-s / 2)
          ∂betaMeasure ((m : ℝ) / 2) (((n - m : ℕ) : ℝ) / 2) := by
  let u := unitSphereOfNeZero hx
  have hpt : ∀ P : Grass n m, ENNReal.ofReal ‖P.val x‖ ^ (-s) =
      ENNReal.ofReal ‖x‖ ^ (-s) * ENNReal.ofReal (‖P.val u.val‖ ^ 2) ^ (-s / 2) := fun P ↦ by
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ha0 : ENNReal.ofReal ‖x‖ ^ s ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hnx) ENNReal.ofReal_ne_top).ne'
    have hatop : ENNReal.ofReal ‖x‖ ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
    rw [norm_proj_eq_mul_unitSphere hx P, ENNReal.ofReal_mul hnx.le, ENNReal.rpow_neg,
      ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop),
      ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
    congr 1; set y := ‖P.val u.val‖
    rcases eq_or_lt_of_le (show 0 ≤ y from norm_nonneg _) with hy0 | hy_pos
    · rw [← hy0, zero_pow two_ne_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs),
        ENNReal.zero_rpow_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) two_pos)]
    · have hsq : ENNReal.ofReal (y ^ 2) = ENNReal.ofReal y ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast y 2, ENNReal.ofReal_rpow_of_pos hy_pos]; norm_cast
      rw [hsq, ← ENNReal.rpow_mul]; congr 1; ring
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal t ^ (-s / 2)
  have hg : Measurable g :=
    (ENNReal.continuous_rpow_const (y := -s / 2)).measurable.comp ENNReal.measurable_ofReal
  simp_rw [hpt]
  rw [lintegral_const_mul (f := fun P : Grass n m ↦ g (‖P.val u.val‖ ^ 2)) _
      (hg.comp (measurable_norm_proj_sq n m u.val)),
    ← lintegral_map hg (measurable_norm_proj_sq n m u.val),
    map_norm_apply_sq_grassmannianMeasure hm1 hmn u]

private lemma ae_rpow_betaMeasure_aux (a b q : ℝ) :
    ((fun t : ℝ ↦ ENNReal.ofReal t ^ q) =ᵐ[betaMeasure a b]
        fun t : ℝ ↦ ENNReal.ofReal (t ^ q * (1 - t) ^ (0 : ℝ))) ∧
      (0 ≤ᵐ[betaMeasure a b] fun t : ℝ ↦ t ^ q * (1 - t) ^ (0 : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with t ht
  · rw [Real.rpow_zero, mul_one, ENNReal.ofReal_rpow_of_pos ht.1]
  · exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (by simp)

/-- **Negative-moment bound for Grassmannian projections**: for `1 ≤ m ≤ n` and `0 < s < m`,
there exists `C > 0` such that
`∫⁻ P, ENNReal.ofReal ‖P.1 x‖ ^ (-s) ∂(grassmannianMeasure n m hm) ≤ ofReal C * ofReal ‖x‖ ^ (-s)`
for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem lintegral_norm_proj_rpow_neg_le {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ P, ENNReal.ofReal ‖P.val x‖ ^ (-s) ∂(grassmannianMeasure n m hm) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖x‖ ^ (-s) := by
  rcases eq_or_lt_of_le hm with rfl | hmn
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩; simp_rw [coe_eq_id_of_projectionGrassmannian_self]; simp
  · have ha : 0 < (m : ℝ) / 2 := div_pos (by exact_mod_cast hm1) two_pos
    have hb : 0 < ((n - m : ℕ) : ℝ) / 2 :=
      div_pos (by exact_mod_cast Nat.sub_pos_of_lt hmn) two_pos
    have haq : 0 < (m : ℝ) / 2 + (-s / 2) := by linarith
    have hbr : 0 < ((n - m : ℕ) : ℝ) / 2 + 0 := by linarith
    let C : ℝ := ProbabilityTheory.beta ((m : ℝ) / 2 + (-s / 2)) (((n - m : ℕ) : ℝ) / 2 + 0) /
      ProbabilityTheory.beta ((m : ℝ) / 2) (((n - m : ℕ) : ℝ) / 2)
    have hC : 0 < C :=
      div_pos (ProbabilityTheory.beta_pos haq hbr) (ProbabilityTheory.beta_pos ha hb)
    refine ⟨C, hC, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs0),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    · rw [lintegral_norm_proj_rpow_neg_eq_beta hm1 hmn hx hs0]
      obtain ⟨hae_eq, hnn⟩ :=
        ae_rpow_betaMeasure_aux ((m : ℝ) / 2) (((n - m : ℕ) : ℝ) / 2) (-s / 2)
      have hint :=
        (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb).mpr
          ⟨haq, hbr⟩
      rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
        TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb haq hbr, mul_comm]

/-- **Sharpness at the critical exponent `s = m`**: for `1 ≤ m < n` and every `x`,
`∫⁻ P, ENNReal.ofReal ‖P.1 x‖ ^ (-(m : ℝ)) ∂(grassmannianMeasure n m hmn.le) = ⊤`. -/
theorem lintegral_norm_proj_rpow_neg_eq_top {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ P, ENNReal.ofReal ‖P.val x‖ ^ (-(m : ℝ)) ∂(grassmannianMeasure n m hmn.le) = ⊤ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hm_pos)]
  · rw [lintegral_norm_proj_rpow_neg_eq_beta hm1 hmn hx hm_pos]
    let ν := betaMeasure ((m : ℝ) / 2) (((n - m : ℕ) : ℝ) / 2)
    have ha : 0 < (m : ℝ) / 2 := div_pos hm_pos two_pos
    have hb : 0 < ((n - m : ℕ) : ℝ) / 2 :=
      div_pos (by exact_mod_cast Nat.sub_pos_of_lt hmn) two_pos
    have hnot_int : ¬ Integrable (fun t : ℝ ↦ t ^ (-(m : ℝ) / 2) * (1 - t) ^ (0 : ℝ)) ν := by
      rw [TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb]
      intro ⟨h, _⟩; linarith
    obtain ⟨hae_eq, hnn⟩ :=
      ae_rpow_betaMeasure_aux ((m : ℝ) / 2) (((n - m : ℕ) : ℝ) / 2) (-(m : ℝ) / 2)
    have htop : ∫⁻ t, ENNReal.ofReal t ^ (-(m : ℝ) / 2) ∂ν = ⊤ := by
      by_contra hlt
      refine hnot_int ⟨((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_congr_ae hae_eq.symm]
      exact lt_top_iff_ne_top.mpr hlt
    rw [htop, ENNReal.mul_top
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx)) ENNReal.ofReal_ne_top).ne']

/-! ### 3. Frostman Energy, Tonelli Helpers, and Marstrand's Theorem (Dimension Part) -/

private lemma lintegral_triple_rot {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μA : Measure A} {μB : Measure B} {μC : Measure C}
    [SFinite μA] [SFinite μB] [SFinite μC] {F : A → B → C → ℝ≥0∞}
    (hF : Measurable fun q : (A × B) × C ↦ F q.1.1 q.1.2 q.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, F a b c ∂μC ∂μB ∂μA = ∫⁻ b, ∫⁻ c, ∫⁻ a, F a b c ∂μA ∂μC ∂μB := by
  have h2 : Measurable fun p : A × B ↦ ∫⁻ c, F p.1 p.2 c ∂μC := hF.lintegral_prod_right'
  rw [lintegral_lintegral_swap h2.aemeasurable]
  refine lintegral_congr fun b ↦ lintegral_lintegral_swap ?_
  exact (hF.comp ((measurable_fst.prodMk (measurable_const (a := b))).prodMk
    measurable_snd)).aemeasurable

private lemma lintegral_double_le_of_le {B C : Type*} [MeasurableSpace B] [MeasurableSpace C]
    {μB : Measure B} {μC : Measure C} [SFinite μC] {G H : B → C → ℝ≥0∞} (c : ℝ≥0∞)
    (hH : Measurable fun p : B × C ↦ H p.1 p.2) (hle : ∀ b x, G b x ≤ c * H b x) :
    ∫⁻ b, ∫⁻ x, G b x ∂μC ∂μB ≤ c * ∫⁻ b, ∫⁻ x, H b x ∂μC ∂μB := by
  have h1 : ∀ b, Measurable (H b) := fun b ↦
    hH.comp ((measurable_const (a := b)).prodMk measurable_id)
  calc ∫⁻ b, ∫⁻ x, G b x ∂μC ∂μB ≤ ∫⁻ b, ∫⁻ x, c * H b x ∂μC ∂μB :=
        lintegral_mono fun b ↦ lintegral_mono (hle b)
    _ = c * ∫⁻ b, ∫⁻ x, H b x ∂μC ∂μB := by
        simp_rw [lintegral_const_mul _ (h1 _)]
        rw [lintegral_const_mul _ hH.lintegral_prod_right']

private lemma lintegral_edist_rpow_lt_top_of_isFrostmanMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {s t : ℝ} (hs0 : 0 < s) (hst : s < t) {C : ℝ≥0∞} (hμ : IsFrostmanMeasure μ t C ⊤) :
    ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ < ⊤ := by
  have ht0 : 0 < t := hs0.trans hst
  let q : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (s - t)
  have hq_lt1 : q < 1 := by
    dsimp only [q]; rw [show s - t = -(t - s) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.mpr (ENNReal.one_lt_rpow (by norm_num) (sub_pos.mpr hst))
  let B : ℝ≥0∞ := μ univ + C * (2 : ℝ≥0∞) ^ s * (1 - q)⁻¹
  have hB_top : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top μ univ,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hμ.const_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top))
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq_lt1).ne')⟩
  -- Step 1: Bound the Riesz s-potential uniformly at every x by dyadic shell summation.
  have hinner_le : ∀ x : X, ∫⁻ y, edist x y ^ (-s) ∂μ ≤ B := fun x ↦ by
    have hsing : μ {x} = 0 := by
      have h0 := hμ.measure_closedEBall_le x (zero_le (a := ⊤))
      rwa [Metric.closedEBall_zero, ENNReal.zero_rpow_of_pos ht0, mul_zero,
        nonpos_iff_eq_zero] at h0
    have hae_ne : ∀ᵐ y ∂μ, y ≠ x := by rw [ae_iff]; simpa using hsing
    let fk : ℕ → X → ℝ≥0∞ := fun k ↦
      (Metric.closedEBall x (((2 : ℝ≥0∞)⁻¹) ^ k)).indicator (fun _ ↦ ((2 : ℝ≥0∞) ^ s) ^ (k + 1))
    have hfk_meas : ∀ k, Measurable (fk k) := fun _ ↦
      measurable_const.indicator Metric.isClosed_closedEBall.measurableSet
    have hdom : (fun y : X ↦ edist x y ^ (-s)) ≤ᵐ[μ] fun y ↦ 1 + ∑' k, fk k y := by
      filter_upwards [hae_ne] with y hy
      by_cases hr1 : 1 ≤ edist x y
      · refine (ENNReal.rpow_neg (edist x y) s ▸ ENNReal.inv_le_one.mpr ?_).trans le_self_add
        simpa using ENNReal.rpow_le_rpow hr1 hs0.le
      · push Not at hr1
        have hex : ∃ m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ m ≤ edist x y :=
          ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).eventually
            (ge_mem_nhds (edist_pos.mpr hy.symm))).exists
        classical
        let m := Nat.find hex
        have hm_spec : ((2 : ℝ≥0∞)⁻¹) ^ m ≤ edist x y := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra hm0
          exact not_le_of_gt hr1 (by rwa [Nat.eq_zero_of_not_pos hm0, pow_zero] at hm_spec)
        let k := m - 1
        have hy_mem : y ∈ Metric.closedEBall x (((2 : ℝ≥0∞)⁻¹) ^ k) := by
          rw [Metric.mem_closedEBall, edist_comm]
          exact le_of_not_ge (Nat.find_min hex (by omega))
        have hpow : edist x y ^ (-s) ≤ ((2 : ℝ≥0∞) ^ s) ^ (k + 1) := by
          rw [(Nat.sub_add_cancel hm_pos).symm] at hm_spec
          calc edist x y ^ (-s) ≤ ((((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) ^ s)⁻¹ := by
                rw [ENNReal.rpow_neg]
                exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hm_spec hs0.le)
            _ = ((2 : ℝ≥0∞) ^ s) ^ (k + 1) := by
                rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.inv_rpow, inv_inv,
                  mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]
        exact (show edist x y ^ (-s) ≤ fk k y by simpa [fk, hy_mem] using hpow).trans
          ((le_tsum (fun j ↦ fk j y) k).trans le_add_self)
    calc ∫⁻ y, edist x y ^ (-s) ∂μ
        ≤ ∫⁻ y, (1 + ∑' k, fk k y) ∂μ := lintegral_mono_ae hdom
      _ = μ univ + ∑' k, ∫⁻ y, fk k y ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_one,
            lintegral_tsum fun k ↦ (hfk_meas k).aemeasurable]
      _ ≤ μ univ + ∑' k : ℕ, (C * (2 : ℝ≥0∞) ^ s) * q ^ k := by
          gcongr with k; dsimp only [fk]
          rw [lintegral_indicator Metric.isClosed_closedEBall.measurableSet, setLIntegral_const]
          calc ((2 : ℝ≥0∞) ^ s) ^ (k + 1) * μ (Metric.closedEBall x (((2 : ℝ≥0∞)⁻¹) ^ k))
              ≤ ((2 : ℝ≥0∞) ^ s) ^ (k + 1) * (C * ((((2 : ℝ≥0∞)⁻¹) ^ k) ^ t)) :=
                mul_le_mul_right (hμ.measure_closedEBall_le x le_top) _
            _ = (C * (2 : ℝ≥0∞) ^ s) * q ^ k := by
                have hqk : ((2 : ℝ≥0∞) ^ s) ^ k * ((((2 : ℝ≥0∞)⁻¹) ^ k) ^ t) = q ^ k := by
                  rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞) ^ s), ← ENNReal.rpow_mul,
                    ← ENNReal.rpow_natCast (2 : ℝ≥0∞)⁻¹, ← ENNReal.rpow_mul, ENNReal.inv_rpow,
                    ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
                    ← ENNReal.rpow_natCast q, ← ENNReal.rpow_mul]; congr 1; ring
                rw [pow_succ', mul_assoc ((2 : ℝ≥0∞) ^ s), ← mul_assoc (((2 : ℝ≥0∞) ^ s) ^ k),
                  mul_comm (((2 : ℝ≥0∞) ^ s) ^ k) C, mul_assoc C, hqk,
                  ← mul_assoc ((2 : ℝ≥0∞) ^ s) C, mul_comm ((2 : ℝ≥0∞) ^ s) C]
      _ = B := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  -- Step 2: Integrate the uniform potential bound against the finite measure μ.
  exact (lintegral_mono hinner_le).trans_lt
    ((lintegral_const B).trans_lt (ENNReal.mul_lt_top hB_top.lt_top (measure_lt_top μ univ)))

private lemma exists_btwn_ofReal_lt {s : ℝ} (hs : 0 ≤ s) {d : ℝ≥0∞}
    (hlt : ENNReal.ofReal s < d) :
    ∃ t : ℝ, s < t ∧ ENNReal.ofReal t < d := by
  by_cases htop : d = ⊤
  · exact ⟨s + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
  · have hs_tr : s < d.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hs htop).mp hlt
    exact ⟨(s + d.toReal) / 2, by linarith,
      (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr (by linarith)⟩

private lemma exists_compact_frostman_of_lt_dimH {n : ℕ} {A : Set (Euc n)} (hA : AnalyticSet A)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : ENNReal.ofReal r < dimH A) :
    ∃ (K : Set (Euc n)) (μ : Measure (Euc n)) (C_F : ℝ≥0∞),
      IsCompact K ∧ K ⊆ A ∧ IsFiniteMeasure μ ∧ 0 < μ K ∧ IsFrostmanMeasure μ r C_F ⊤ := by
  have hd : (Real.toNNReal r : ℝ≥0∞) < dimH A := hr_lt
  have htop := hausdorffMeasure_of_lt_dimH hd; rw [Real.coe_toNNReal r hr0] at htop
  obtain ⟨K, hK_comp, hKA, hK_pos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hr0 hA
      (htop ▸ ENNReal.zero_lt_top)
  obtain ⟨μ, C_F, hμ_fin, _, hμK_pos, hFrost⟩ :=
    exists_frostmanMeasure_of_isCompact hr0 hK_comp hK_pos
  exact ⟨K, μ, C_F, hK_comp, hKA, hμ_fin, hμK_pos, hFrost⟩

private lemma measurable_proj_edist_rpow (n m : ℕ) (s : ℝ) :
    Measurable fun q : (Grass n m × Euc n) × Euc n ↦
      edist (q.1.1.val q.1.2) (q.1.1.val q.2) ^ (-s) := by
  have hp1 : Continuous fun q : (Grass n m × Euc n) × Euc n ↦ q.1.1.val q.1.2 :=
    (continuous_eval_proj n m).comp continuous_fst
  have hp2 : Continuous fun q : (Grass n m × Euc n) × Euc n ↦ q.1.1.val q.2 :=
    (continuous_eval_proj n m).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact (ENNReal.continuous_rpow_const (y := -s)).measurable.comp
    (Continuous.edist hp1 hp2).measurable

private lemma lintegral_proj_edist_rpow_lt_top {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    {μ : Measure (Euc n)} [IsFiniteMeasure μ] {s : ℝ} (hs0 : 0 < s) (hsm : s < m)
    (hI_fin : ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ < ⊤) :
    ∫⁻ P, ∫⁻ x, ∫⁻ y, edist (P.val x) (P.val y) ^ (-s) ∂μ ∂μ ∂(grassmannianMeasure n m hm) < ⊤ := by
  obtain ⟨C_P, _, hproj⟩ := lintegral_norm_proj_rpow_neg_le hm1 hm hs0 hsm
  let γ := grassmannianMeasure n m hm
  let Φ : Grass n m → Euc n → Euc n → ℝ≥0∞ := fun P x y ↦ edist (P.val x) (P.val y) ^ (-s)
  have hker_meas : Measurable (fun p : Euc n × Euc n ↦ edist p.1 p.2 ^ (-s)) :=
    (ENNReal.continuous_rpow_const (y := -s)).measurable.comp measurable_edist
  change ∫⁻ P, ∫⁻ x, ∫⁻ y, Φ P x y ∂μ ∂μ ∂γ < ⊤
  rw [lintegral_triple_rot (F := Φ) (measurable_proj_edist_rpow n m s)]
  have hpt : ∀ x y, ∫⁻ P, Φ P x y ∂γ ≤ ENNReal.ofReal C_P * edist x y ^ (-s) := fun x y ↦ by
    have hed1 : ∀ P, Φ P x y = ENNReal.ofReal ‖P.val (x - y)‖ ^ (-s) := fun P ↦ by
      dsimp only [Φ]; rw [edist_dist, dist_eq_norm, ← P.val.map_sub]
    simp_rw [hed1]; rw [edist_dist, dist_eq_norm]; exact hproj (x - y)
  calc ∫⁻ x, ∫⁻ y, ∫⁻ P, Φ P x y ∂γ ∂μ ∂μ
      ≤ ENNReal.ofReal C_P * ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ :=
        lintegral_double_le_of_le (ENNReal.ofReal C_P) hker_meas hpt
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_fin

private lemma ae_ofReal_le_dimH_image_proj_of_lt {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    {A : Set (Euc n)} (hA : AnalyticSet A) {s : ℝ} (hs0 : 0 < s) (hsm : s < m)
    (hs_lt : ENNReal.ofReal s < dimH A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), ENNReal.ofReal s ≤ dimH (P.val '' A) := by
  -- Step 1: Extract a compact subset K ⊆ A and a t-Frostman measure μ with finite s-energy.
  obtain ⟨t, hst, ht_lt⟩ := exists_btwn_ofReal_lt hs0.le hs_lt
  obtain ⟨K, μ, C_F, hK_comp, hKA, hμ_fin, hμK_pos, hFrost⟩ :=
    exists_compact_frostman_of_lt_dimH hA (hs0.trans hst).le ht_lt
  have hI_fin : ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ < ⊤ :=
    lintegral_edist_rpow_lt_top_of_isFrostmanMeasure hs0 hst hFrost
  -- Step 2: Average the projected s-energy over the Grassmannian via Kaufman's Tonelli bound.
  have hint_γ := lintegral_proj_edist_rpow_lt_top hm1 hm hs0 hsm hI_fin
  -- Step 3: Deduce s ≤ dimH (P '' A) for γ-a.e. P from finite projected Riesz energy.
  filter_upwards
    [ae_lt_top (measurable_proj_edist_rpow n m s).lintegral_prod_right'.lintegral_prod_right'
      hint_γ.ne] with P hP_fin
  let F : Set (Euc n) := P.val '' K
  have hF_meas : MeasurableSet F := (hK_comp.image P.val.continuous).measurableSet
  let ν : Measure (Euc n) := μ.map P.val
  have hν0 : ν F ≠ 0 := by
    rw [Measure.map_apply P.val.continuous.measurable hF_meas]
    exact (hμK_pos.trans_le (measure_mono (subset_preimage_image P.val K))).ne'
  have hm1_ed : ∀ u : Euc n, Measurable (fun v ↦ edist u v ^ (-s)) := fun _ ↦
    (ENNReal.continuous_rpow_const (y := -s)).measurable.comp
      (measurable_const.edist measurable_id)
  have hm2_ed : Measurable (fun u : Euc n ↦ ∫⁻ v, edist u v ^ (-s) ∂ν) :=
    ((ENNReal.continuous_rpow_const (y := -s)).measurable.comp
      measurable_edist).lintegral_prod_right'
  have hI_ν : ∫⁻ u in F, ∫⁻ v in F, edist u v ^ (-s) ∂ν ∂ν < ⊤ := calc
    ∫⁻ u in F, ∫⁻ v in F, edist u v ^ (-s) ∂ν ∂ν
      ≤ ∫⁻ u, ∫⁻ v, edist u v ^ (-s) ∂ν ∂ν :=
        (setLIntegral_le_lintegral _ _).trans
          (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)
    _ = ∫⁻ x, ∫⁻ y, edist (P.val x) (P.val y) ^ (-s) ∂μ ∂μ := by
        rw [lintegral_map hm2_ed P.val.continuous.measurable]
        exact lintegral_congr fun x ↦ lintegral_map (hm1_ed (P.val x)) P.val.continuous.measurable
    _ < ⊤ := hP_fin
  exact (ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hs0.le hF_meas hν0 (measure_ne_top ν F)
    hI_ν).trans (dimH_mono (image_mono hKA))

/-- **Marstrand's Projection Theorem (Part 1, analytic sets)**: if `A` is an analytic subset of
`EuclideanSpace ℝ (Fin n)` with `dimH A ≤ m` (`m ≤ n`), then `dimH (P.1 '' A) = dimH A` for
`grassmannianMeasure n m hm`-almost every `P`. -/
theorem ae_dimH_image_proj_eq_of_analyticSet {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : AnalyticSet A) (hdim : dimH A ≤ m) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), dimH (P.val '' A) = dimH A := by
  have hle_all : ∀ P : Grass n m, dimH (P.val '' A) ≤ dimH A := fun P ↦ by
    have h1 : ‖P.val‖₊ ≤ (1 : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact norm_le_one_of_mem_projectionGrassmannian P.property
    exact (P.val.lipschitzWith.weaken h1).dimH_image_le A
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine Eventually.of_forall fun P ↦ le_antisymm (hle_all P) ?_
    have hA0 : dimH A = 0 := nonpos_iff_eq_zero.mp (by rwa [Nat.cast_zero] at hdim)
    rw [hA0]; exact zero_le
  · have hae_rat : ∀ᵐ P ∂(grassmannianMeasure n m hm),
        ∀ q : ℚ, 0 < (q : ℝ) → ENNReal.ofReal (q : ℝ) < dimH A →
          ENNReal.ofReal (q : ℝ) ≤ dimH (P.val '' A) := by
      rw [ae_all_iff]; intro q
      by_cases hq : 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < dimH A
      · have hqm : (q : ℝ) < m := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
          (by simpa using hq.2.trans_le hdim)
        filter_upwards [ae_ofReal_le_dimH_image_proj_of_lt hm_pos hm hA hq.1 hqm hq.2]
          with P hP _ _
        exact hP
      · exact Eventually.of_forall fun _ h1 h2 ↦ (hq ⟨h1, h2⟩).elim
    filter_upwards [hae_rat] with P hP
    refine le_antisymm (hle_all P) ?_
    by_contra hlt; push Not at hlt
    have hA_top : dimH A ≠ ⊤ := (lt_of_le_of_lt hdim (ENNReal.natCast_lt_top m)).ne
    have hPA_top : dimH (P.val '' A) ≠ ⊤ :=
      (lt_trans (lt_of_lt_of_le hlt hdim) (ENNReal.natCast_lt_top m)).ne
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (ENNReal.toReal_strict_mono hA_top hlt)
    have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq_lo
    have hcontra := ENNReal.toReal_mono hPA_top
      (hP q hq_pos ((ENNReal.ofReal_lt_iff_lt_toReal hq_pos.le hA_top).mpr hq_hi))
    rw [ENNReal.toReal_ofReal hq_pos.le] at hcontra; linarith

/-- **Marstrand's Projection Theorem (Part 1, Borel measurable sets)**: if `A` is a Borel
measurable subset of `EuclideanSpace ℝ (Fin n)` with `dimH A ≤ m` (`m ≤ n`), then
`dimH (P.1 '' A) = dimH A` for `grassmannianMeasure n m hm`-almost every `P`. -/
theorem ae_dimH_image_proj_eq {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hdim : dimH A ≤ m) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), dimH (P.val '' A) = dimH A :=
  ae_dimH_image_proj_eq_of_analyticSet hm hA.analyticSet hdim

/-! ### 4. Dyadic Ball-Mollified Densities and Marstrand's Theorem (Positive Measure Part) -/

private def mollifiedPairEnergy {n m : ℕ} (μ : Measure (Euc n)) (k : ℕ)
    (P : Grass n m) : ℝ≥0∞ :=
  let δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  ENNReal.ofReal (δ ^ (-(m : ℝ))) *
    ∫⁻ x₁, ∫⁻ x₂, {z : Euc n | ‖P.val z‖ < 2 * δ}.indicator 1 (x₁ - x₂) ∂μ ∂μ

private lemma measurable_proj_diff_ind {n m : ℕ} (r : ℝ) :
    Measurable fun q : (Grass n m × Euc n) × Euc n ↦
      ({z : Euc n | ‖q.1.1.val z‖ < r}.indicator (1 : Euc n → ℝ≥0∞) (q.1.2 - q.2)) := by
  have hc : Continuous fun q : (Grass n m × Euc n) × Euc n ↦ ‖q.1.1.val (q.1.2 - q.2)‖ :=
    ((continuous_eval_proj n m).comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd))).norm
  change Measurable ({q : (Grass n m × Euc n) × Euc n | ‖q.1.1.val (q.1.2 - q.2)‖ < r}.indicator 1)
  exact measurable_const.indicator (isOpen_lt hc continuous_const).measurableSet

private lemma measurable_mollifiedPairEnergy {n m : ℕ} (μ : Measure (Euc n)) [IsFiniteMeasure μ]
    (k : ℕ) : Measurable (mollifiedPairEnergy (m := m) μ k) :=
  measurable_const.mul ((measurable_proj_diff_ind
    (2 * (2 : ℝ) ^ (-(k : ℤ)))).lintegral_prod_right'.lintegral_prod_right')

private lemma ofReal_rpow_neg_natCast_mul_pow {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ENNReal.ofReal (δ ^ (-(m : ℝ))) * ENNReal.ofReal (δ ^ m) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), Real.rpow_neg hδ.le,
    Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hδ m).ne', ENNReal.ofReal_one]

private lemma lintegral_mollifiedPairEnergy_le {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    (μ : Measure (Euc n)) [IsFiniteMeasure μ] :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ k : ℕ,
      ∫⁻ P, mollifiedPairEnergy μ k P ∂(grassmannianMeasure n m hm) ≤
        C' * ∫⁻ x₁, ∫⁻ x₂, edist x₁ x₂ ^ (-(m : ℝ)) ∂μ ∂μ := by
  obtain ⟨C, _, htail⟩ := grassmannianMeasure_norm_proj_lt_le hm1 hm
  let C' : ℝ≥0∞ := ENNReal.ofReal C * (2 : ℝ≥0∞) ^ m
  have hC'_top : C' ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  refine ⟨C', hC'_top, fun k ↦ ?_⟩
  let γ := grassmannianMeasure n m hm
  let δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hδ : 0 < δ := zpow_pos two_pos _
  let Ψ : Grass n m → Euc n → Euc n → ℝ≥0∞ :=
    fun P x₁ x₂ ↦ {z : Euc n | ‖P.val z‖ < 2 * δ}.indicator 1 (x₁ - x₂)
  have hΨ_meas : Measurable (fun q : (Grass n m × Euc n) × Euc n ↦ Ψ q.1.1 q.1.2 q.2) :=
    measurable_proj_diff_ind (2 * δ)
  have hm_swap : Measurable (fun q : (Euc n × Euc n) × Grass n m ↦ Ψ q.2 q.1.1 q.1.2) := by
    have hc : Continuous fun q : (Euc n × Euc n) × Grass n m ↦ ‖q.2.val (q.1.1 - q.1.2)‖ :=
      ((continuous_eval_proj n m).comp (continuous_snd.prodMk
        ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))).norm
    change Measurable
      ({q : (Euc n × Euc n) × Grass n m | ‖q.2.val (q.1.1 - q.1.2)‖ < 2 * δ}.indicator 1)
    exact measurable_const.indicator (isOpen_lt hc continuous_const).measurableSet
  have hm_in : ∀ x₁, Measurable (fun x₂ ↦ ∫⁻ P, Ψ P x₁ x₂ ∂γ) := fun _ ↦
    (hm_swap.comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd)).lintegral_prod_right'
  change ∫⁻ P, ENNReal.ofReal (δ ^ (-(m : ℝ))) * ∫⁻ x₁, ∫⁻ x₂, Ψ P x₁ x₂ ∂μ ∂μ ∂γ ≤ _
  rw [lintegral_const_mul _ hΨ_meas.lintegral_prod_right'.lintegral_prod_right',
    lintegral_triple_rot (F := Ψ) hΨ_meas,
    ← lintegral_const_mul _ hm_swap.lintegral_prod_right'.lintegral_prod_right']
  simp_rw [← lintegral_const_mul _ (hm_in _)]
  refine lintegral_double_le_of_le C'
    ((ENNReal.continuous_rpow_const (y := -(m : ℝ))).measurable.comp measurable_edist)
    fun x₁ x₂ ↦ ?_
  have hmeas_P : MeasurableSet {P : Grass n m | ‖P.val (x₁ - x₂)‖ < 2 * δ} :=
    (isOpen_lt (((continuous_eval_proj n m).comp
      (continuous_id.prodMk continuous_const)).norm) continuous_const).measurableSet
  have hcancel : ENNReal.ofReal (δ ^ (-(m : ℝ))) * ENNReal.ofReal ((2 * δ) ^ m) =
      (2 : ℝ≥0∞) ^ m := by
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg zero_le_two m),
      mul_comm (ENNReal.ofReal (2 ^ m)), ← mul_assoc, ofReal_rpow_neg_natCast_mul_pow hδ m,
      one_mul, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hinv_ed : (ENNReal.ofReal (‖x₁ - x₂‖ ^ m))⁻¹ = edist x₁ x₂ ^ (-(m : ℝ)) := by
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_neg, ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.rpow_natCast]
  rw [show (∫⁻ P, Ψ P x₁ x₂ ∂γ) = γ {P | ‖P.val (x₁ - x₂)‖ < 2 * δ} from
    lintegral_indicator_one hmeas_P]
  calc ENNReal.ofReal (δ ^ (-(m : ℝ))) * γ {P | ‖P.val (x₁ - x₂)‖ < 2 * δ}
      ≤ ENNReal.ofReal (δ ^ (-(m : ℝ))) * (ENNReal.ofReal C * ENNReal.ofReal ((2 * δ) ^ m) *
          (ENNReal.ofReal (‖x₁ - x₂‖ ^ m))⁻¹) :=
        mul_le_mul_right (htail (x₁ - x₂) (2 * δ) (mul_pos two_pos hδ)) _
    _ = (ENNReal.ofReal C * (ENNReal.ofReal (δ ^ (-(m : ℝ))) * ENNReal.ofReal ((2 * δ) ^ m))) *
          (ENNReal.ofReal (‖x₁ - x₂‖ ^ m))⁻¹ := by
        rw [← mul_assoc, ← mul_assoc,
          mul_comm (ENNReal.ofReal (δ ^ (-(m : ℝ)))) (ENNReal.ofReal C),
          mul_assoc (ENNReal.ofReal C)]
    _ = C' * edist x₁ x₂ ^ (-(m : ℝ)) := by rw [hcancel, hinv_ed]

private lemma volume_image_pos_of_liminf_lt_top {n m : ℕ} (hm1 : 1 ≤ m)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (hfinW : Module.finrank ℝ W = m)
    {f : Euc n → W} (hf : Continuous f) {K : Set (Euc n)} (hK : IsCompact K)
    {μ : Measure (Euc n)} [IsFiniteMeasure μ] (hμK : 0 < μ K) {J : ℕ → ℝ≥0∞}
    (hJ : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ))) ^ (-(m : ℝ))) *
      ∫⁻ x₁, ∫⁻ x₂, {p : Euc n × Euc n |
        dist (f p.1) (f p.2) < 2 * (2 : ℝ) ^ (-(k : ℤ))}.indicator 1 (x₁, x₂) ∂μ ∂μ = J k)
    (hlim : liminf J atTop < ⊤) :
    0 < (volume : Measure W) (f '' K) := by
  -- Step 1: Set up m-ball volumes and nested dyadic thickenings shrinking to `f '' K`.
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hfinW]; exact hm1)
  let KW : Set W := f '' K
  have hKW_comp : IsCompact KW := hK.image hf
  let ωm : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1))
  have hωm_pos : 0 < ωm := ENNReal.ofReal_pos.mpr
    (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) m) (Real.Gamma_pos_of_pos (by positivity)))
  have hωm_top : ωm ≠ ⊤ := ENNReal.ofReal_ne_top
  have hball_vol : ∀ (y : W) {r : ℝ}, 0 < r →
      (volume : Measure W) (Metric.ball y r) = ENNReal.ofReal (r ^ m) * ωm := fun y {r} hr ↦ by
    rw [InnerProductSpace.volume_ball y r, hfinW, ENNReal.ofReal_pow hr.le]
  let Sk : ℕ → Set W := fun k ↦ Metric.thickening ((2 : ℝ) ^ (-(k : ℤ))) KW
  have hSk_anti : Antitone Sk := fun _ _ hk ↦
    Metric.thickening_mono (zpow_le_zpow_right₀ (by norm_num) (by omega)) KW
  have hInter : (⋂ k : ℕ, Sk k) = KW := by
    let D : Set ℝ := range fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))
    have hD_acc : ∀ ε : ℝ, 0 < ε → (D ∩ Ioc 0 ε).Nonempty := fun ε hε ↦ by
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
        rw [show (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k by
          ext k; rw [zpow_neg, zpow_natCast, inv_pow]]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨k, hk⟩ := (htend.eventually (ge_mem_nhds hε)).exists
      exact ⟨(2 : ℝ) ^ (-(k : ℤ)), ⟨k, rfl⟩, zpow_pos two_pos _, hk⟩
    have hcl := Metric.closure_eq_iInter_thickening' KW D
      (by rintro _ ⟨k, rfl⟩; exact zpow_pos two_pos _) hD_acc
    rw [hKW_comp.isClosed.closure_eq, Set.biInter_range] at hcl; exact hcl.symm
  -- Step 2: Bound `(ωm * μ K) ^ 2 ≤ (ωm * J k) * volume (Sk k)` via ball mollification and L²-CS.
  have hSk_ineq : ∀ k : ℕ, (ωm * μ K) ^ 2 ≤ (ωm * J k) * (volume : Measure W) (Sk k) := fun k ↦ by
    let δ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    have hδ : 0 < δ := zpow_pos two_pos _
    let Bp : W × Euc n → ℝ≥0∞ := fun p ↦ (Metric.ball (f p.2) δ).indicator 1 p.1
    have hBp : Measurable Bp := by
      change Measurable ({p : W × Euc n | dist p.1 (f p.2) < δ}.indicator 1)
      exact measurable_const.indicator
        (isOpen_lt (continuous_fst.dist (hf.comp continuous_snd)) continuous_const).measurableSet
    let g : W → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (δ ^ (-(m : ℝ))) * ∫⁻ x, Bp (y, x) ∂μ
    have hg_meas : Measurable g := measurable_const.mul hBp.lintegral_prod_right'
    have hcancel_δ := ofReal_rpow_neg_natCast_mul_pow hδ m
    have hL1 : ωm * μ K ≤ ∫⁻ y in Sk k, g y ∂(volume : Measure W) := by
      let νS := (volume : Measure W).restrict (Sk k)
      dsimp only [g]
      rw [lintegral_const_mul _ hBp.lintegral_prod_right',
        lintegral_lintegral_swap hBp.aemeasurable]
      have hK_le : ∀ x ∈ K, ENNReal.ofReal (δ ^ m) * ωm ≤ ∫⁻ y, Bp (y, x) ∂νS := fun x hxK ↦ by
        have hsub := Metric.ball_subset_thickening (mem_image_of_mem f hxK) δ
        change ENNReal.ofReal (δ ^ m) * ωm ≤ ∫⁻ y, (Metric.ball (f x) δ).indicator 1 y ∂νS
        rw [lintegral_indicator_one Metric.isOpen_ball.measurableSet,
          Measure.restrict_apply Metric.isOpen_ball.measurableSet,
          inter_eq_left.mpr hsub, hball_vol (f x) hδ]
      have hm_x : Measurable (fun x ↦ ∫⁻ y, Bp (y, x) ∂νS) :=
        (hBp.comp measurable_swap).lintegral_prod_right'
      calc ωm * μ K
          = ENNReal.ofReal (δ ^ (-(m : ℝ))) * ∫⁻ _ in K, ENNReal.ofReal (δ ^ m) * ωm ∂μ := by
            rw [setLIntegral_const, ← mul_assoc, ← mul_assoc, hcancel_δ, one_mul]
        _ ≤ ENNReal.ofReal (δ ^ (-(m : ℝ))) * ∫⁻ x, ∫⁻ y, Bp (y, x) ∂νS ∂μ :=
            mul_le_mul_right
              ((setLIntegral_mono hm_x hK_le).trans (setLIntegral_le_lintegral _ _)) _
    have hL2 : ∫⁻ y, g y ^ 2 ∂(volume : Measure W) ≤ ωm * J k := by
      let B2 : W → Euc n → Euc n → ℝ≥0∞ := fun y x₁ x₂ ↦ Bp (y, x₁) * Bp (y, x₂)
      have hg2 : ∀ y : W, g y ^ 2 = ENNReal.ofReal (δ ^ (-(m : ℝ))) ^ 2 *
          ∫⁻ x₁, ∫⁻ x₂, B2 y x₁ x₂ ∂μ ∂μ := fun y ↦ by
        dsimp only [g, B2]; rw [mul_pow, sq (∫⁻ x, Bp (y, x) ∂μ)]
        have hm_y : Measurable (fun x : Euc n ↦ Bp (y, x)) := measurable_const.indicator
          (isOpen_lt (continuous_const.dist hf) continuous_const).measurableSet
        rw [← lintegral_mul_const _ hm_y]
        congr 1; exact lintegral_congr fun _ ↦ (lintegral_const_mul _ hm_y).symm
      have hB2 : Measurable (fun q : (W × Euc n) × Euc n ↦ B2 q.1.1 q.1.2 q.2) :=
        (hBp.comp measurable_fst).mul
          (hBp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      simp_rw [hg2]
      rw [lintegral_const_mul _ hB2.lintegral_prod_right'.lintegral_prod_right',
        lintegral_triple_rot (F := B2) hB2]
      let Ind : Euc n → Euc n → ℝ≥0∞ :=
        fun x₁ x₂ ↦ {p : Euc n × Euc n | dist (f p.1) (f p.2) < 2 * δ}.indicator 1 (x₁, x₂)
      have hInd : Measurable (fun p : Euc n × Euc n ↦ Ind p.1 p.2) := measurable_const.indicator
        (isOpen_lt ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
          continuous_const).measurableSet
      refine (mul_le_mul_right (lintegral_double_le_of_le (ENNReal.ofReal (δ ^ m) * ωm) hInd
        fun x₁ x₂ ↦ ?_) _).trans_eq ?_
      · have hind_eq : (fun y : W ↦ B2 y x₁ x₂) =
            (Metric.ball (f x₁) δ ∩ Metric.ball (f x₂) δ).indicator 1 := by
          funext y; dsimp only [B2, Bp]
          by_cases h1 : y ∈ Metric.ball (f x₁) δ <;>
            by_cases h2 : y ∈ Metric.ball (f x₂) δ <;> simp [h1, h2]
        rw [hind_eq,
          lintegral_indicator_one (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet]
        by_cases hlt : dist (f x₁) (f x₂) < 2 * δ
        · rw [show Ind x₁ x₂ = 1 from indicator_of_mem hlt _, mul_one, ← hball_vol (f x₁) hδ]
          exact measure_mono inter_subset_left
        · rw [show Ind x₁ x₂ = 0 from indicator_of_notMem hlt _, mul_zero, nonpos_iff_eq_zero]
          have hemp : Metric.ball (f x₁) δ ∩ Metric.ball (f x₂) δ = ∅ := by
            ext y
            simp only [mem_inter_iff, Metric.mem_ball, mem_empty_iff_false, iff_false, not_and]
            intro hy1 hy2; exact hlt (by
              calc dist (f x₁) (f x₂) ≤ dist (f x₁) y + dist y (f x₂) := dist_triangle _ _ _
                _ = dist y (f x₁) + dist y (f x₂) := by rw [dist_comm (f x₁)]
                _ < 2 * δ := by linarith)
          simp [hemp]
      · rw [← mul_assoc, ← hJ k, sq, mul_assoc (ENNReal.ofReal (δ ^ (-(m : ℝ)))),
          ← mul_assoc (ENNReal.ofReal (δ ^ (-(m : ℝ)))) (ENNReal.ofReal (δ ^ m)),
          hcancel_δ, one_mul, mul_comm _ ωm, mul_assoc]
    have hCS : (∫⁻ y in Sk k, g y ∂(volume : Measure W)) ^ 2 ≤
        (∫⁻ y, g y ^ 2 ∂(volume : Measure W)) * (volume : Measure W) (Sk k) := by
      let νS := (volume : Measure W).restrict (Sk k)
      have hlp := ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq νS
        Real.HolderConjugate.two_two hg_meas.aemeasurable aemeasurable_one) zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hlp
      simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_one] at hlp
      dsimp only [νS] at hlp; rw [Measure.restrict_apply_univ] at hlp
      exact hlp.trans (mul_le_mul_left (setLIntegral_le_lintegral _ _) _)
    exact (pow_le_pow_left₀ zero_le hL1 2).trans (hCS.trans (mul_le_mul_left hL2 _))
  -- Step 3: Derive a contradiction from `volume KW = 0` via continuity from above and `liminf J`.
  by_contra h0
  have hKW0 : (volume : Measure W) KW = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
  have htend : Tendsto (fun k ↦ (volume : Measure W) (Sk k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun _ ↦ Metric.isOpen_thickening.measurableSet.nullMeasurableSet) hSk_anti
      ⟨0, (hKW_comp.isBounded.thickening.measure_lt_top (μ := (volume : Measure W))).ne⟩
    rwa [hInter, hKW0] at ht
  let M : ℝ≥0∞ := liminf J atTop + 1
  have hfreq : ∃ᶠ k in atTop, J k < M :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hlim.ne one_ne_zero)
  have hL_pos : 0 < (ωm * μ K) ^ 2 :=
    pos_iff_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero hωm_pos.ne' hμK.ne'))
  have hL_top : (ωm * μ K) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top hωm_top (measure_ne_top μ K))
  have hωM_pos : ωm * M ≠ 0 :=
    mul_ne_zero hωm_pos.ne' (pos_iff_ne_zero.mp (zero_lt_one.trans_le le_add_self))
  have hωM_top : ωm * M ≠ ⊤ :=
    ENNReal.mul_ne_top hωm_top (ENNReal.add_ne_top.mpr ⟨hlim.ne, ENNReal.one_ne_top⟩)
  have hε : 0 < ((ωm * μ K) ^ 2 / 2) / (ωm * M) :=
    ENNReal.div_pos (ENNReal.div_pos hL_pos.ne' ENNReal.ofNat_ne_top).ne' hωM_top
  obtain ⟨k, hkM, hkε⟩ := (hfreq.and_eventually (htend.eventually (gt_mem_nhds hε))).exists
  exact not_lt_of_ge ((hSk_ineq k).trans
    ((mul_le_mul' (mul_le_mul_right hkM.le ωm) hkε.le).trans_eq
      (ENNReal.mul_div_cancel hωM_pos hωM_top))) (ENNReal.half_lt_self hL_pos.ne' hL_top)

private lemma hausdorffMeasure_image_pos_of_liminf_mollifiedPairEnergy_lt_top
    {n m : ℕ} (hm1 : 1 ≤ m) {K : Set (Euc n)} (hK : IsCompact K)
    {μ : Measure (Euc n)} [IsFiniteMeasure μ] (hμK : 0 < μ K) (P : Grass n m)
    (hlim : liminf (fun k ↦ mollifiedPairEnergy μ k P) atTop < ⊤) :
    0 < μH[(m : ℝ)] (P.val '' K) := by
  let W : Submodule ℝ (Euc n) := LinearMap.range P.val.toLinearMap
  have hfinW : Module.finrank ℝ W = m := finrank_range_of_mem_projectionGrassmannian P.property
  let projW : Euc n → W := fun x ↦ ⟨P.val x, LinearMap.mem_range_self _ x⟩
  have hvol_pos : 0 < (volume : Measure W) (projW '' K) :=
    volume_image_pos_of_liminf_lt_top hm1 hfinW (P.val.continuous.subtype_mk _) hK hμK
      (fun k ↦ by
        dsimp only [mollifiedPairEnergy]; congr 1
        refine lintegral_congr fun x₁ ↦ lintegral_congr fun x₂ ↦ ?_
        have hd : dist (projW x₁) (projW x₂) = ‖P.val (x₁ - x₂)‖ := by
          rw [Subtype.dist_eq, dist_eq_norm, ← P.val.map_sub]
        by_cases h : ‖P.val (x₁ - x₂)‖ < 2 * (2 : ℝ) ^ (-(k : ℤ))
        · rw [indicator_of_mem (by change dist _ _ < _; rwa [hd]), indicator_of_mem h]; rfl
        · rw [indicator_of_notMem (by change ¬ dist _ _ < _; rwa [hd]), indicator_of_notMem h])
      hlim
  have hKW_val : Subtype.val '' (projW '' K) = P.val '' K := by ext z; simp [projW]
  have hiso : Isometry (Subtype.val : W → Euc n) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hHE_pos : 0 < μHE[m] (P.val '' K) := by
    rwa [← hKW_val, hiso.euclideanHausdorffMeasure_image, ← hfinW,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  by_contra hH0
  have hH0' : (μH[(m : ℝ)] : Measure (Euc n)) (P.val '' K) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt hH0)
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hH0', smul_zero] at hHE_pos
  exact lt_irrefl 0 hHE_pos

/-- **Marstrand's Projection Theorem (Part 2, analytic sets)**: if `A` is an analytic subset of
`EuclideanSpace ℝ (Fin n)` with `(m : ℝ≥0∞) < dimH A` (`m ≤ n`), then
`0 < μH[(m : ℝ)] (P.1 '' A)` for `grassmannianMeasure n m hm`-almost every `P`. -/
theorem ae_hausdorffMeasure_image_proj_pos_of_analyticSet {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : AnalyticSet A) (hdim : (m : ℝ≥0∞) < dimH A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), 0 < μH[(m : ℝ)] (P.val '' A) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hAne : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with rfl | hne
      · simp at hdim
      · exact hne
    refine Eventually.of_forall fun P ↦ ?_; rw [Nat.cast_zero]
    exact zero_lt_one.trans_le (Measure.one_le_hausdorffMeasure_zero_of_nonempty (hAne.image P.val))
  rcases eq_or_lt_of_le hm with rfl | hmn
  · refine Eventually.of_forall fun P ↦ ?_
    rw [coe_eq_id_of_projectionGrassmannian_self P, ContinuousLinearMap.coe_id', image_id]
    have hd : ((m : ℝ≥0) : ℝ≥0∞) < dimH A := by rwa [ENNReal.coe_natCast]
    have htop := hausdorffMeasure_of_lt_dimH hd; rw [NNReal.coe_natCast] at htop
    exact htop ▸ ENNReal.zero_lt_top
  · obtain ⟨s', hms', hs'_lt⟩ := exists_btwn_ofReal_lt (Nat.cast_nonneg m) (by simpa using hdim)
    obtain ⟨K, μ, C_F, hK_comp, hKA, hμ_fin, hμK_pos, hFrost⟩ :=
      exists_compact_frostman_of_lt_dimH hA ((Nat.cast_nonneg m).trans hms'.le) hs'_lt
    have hI_fin : ∫⁻ x₁, ∫⁻ x₂, edist x₁ x₂ ^ (-(m : ℝ)) ∂μ ∂μ < ⊤ :=
      lintegral_edist_rpow_lt_top_of_isFrostmanMeasure (by exact_mod_cast hm_pos) hms' hFrost
    obtain ⟨C', hC'_top, hJ_le⟩ := lintegral_mollifiedPairEnergy_le hm_pos hmn.le μ
    let γ := grassmannianMeasure n m hmn.le
    have hfatou : ∫⁻ P, liminf (fun k ↦ mollifiedPairEnergy μ k P) atTop ∂γ < ⊤ := calc
      ∫⁻ P, liminf (fun k ↦ mollifiedPairEnergy μ k P) atTop ∂γ
        ≤ liminf (fun k ↦ ∫⁻ P, mollifiedPairEnergy μ k P ∂γ) atTop :=
          lintegral_liminf_le (measurable_mollifiedPairEnergy μ)
      _ ≤ liminf (fun _ : ℕ ↦ C' * ∫⁻ x₁, ∫⁻ x₂, edist x₁ x₂ ^ (-(m : ℝ)) ∂μ ∂μ) atTop :=
          liminf_le_liminf (Eventually.of_forall hJ_le)
      _ = C' * ∫⁻ x₁, ∫⁻ x₂, edist x₁ x₂ ^ (-(m : ℝ)) ∂μ ∂μ := liminf_const _
      _ < ⊤ := ENNReal.mul_lt_top hC'_top.lt_top hI_fin
    filter_upwards [ae_lt_top (Measurable.liminf (measurable_mollifiedPairEnergy μ))
      hfatou.ne] with P hP_lim
    exact (hausdorffMeasure_image_pos_of_liminf_mollifiedPairEnergy_lt_top hm_pos hK_comp hμK_pos
      P hP_lim).trans_le (measure_mono (image_mono hKA))

/-- **Marstrand's Projection Theorem (Part 2, Borel measurable sets)**: if `A` is a Borel
measurable subset of `EuclideanSpace ℝ (Fin n)` with `(m : ℝ≥0∞) < dimH A` (`m ≤ n`), then
`0 < μH[(m : ℝ)] (P.1 '' A)` for `grassmannianMeasure n m hm`-almost every `P`. -/
theorem ae_hausdorffMeasure_image_proj_pos {n m : ℕ} (hm : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hdim : (m : ℝ≥0∞) < dimH A) :
    ∀ᵐ P ∂(grassmannianMeasure n m hm), 0 < μH[(m : ℝ)] (P.val '' A) :=
  ae_hausdorffMeasure_image_proj_pos_of_analyticSet hm hA.analyticSet hdim

/-! ### 5. Planar Witnesses and Exceptional Projection Directions -/

/-- **Planar segment witness and exceptional direction**: the horizontal unit segment
`S = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 = 0}` has `dimH S = 1`, satisfies
`dimH (P.1 '' S) = 1` for `grassmannianMeasure 2 1`-almost every `P`, and drops to
`dimH (planarVerticalProj '' S) = 0` along `planarVerticalProj`. -/
theorem ae_dimH_image_proj_segment_fin_two :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0}
    dimH S = 1 ∧
      (∀ᵐ P ∂(grassmannianMeasure 2 1 (by omega)), dimH (P.val '' S) = 1) ∧
      dimH (planarVerticalProj '' S) = 0 := by
  intro S
  let f : ℝ → Euc 2 := fun t ↦ EuclideanSpace.single 0 t
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [f, Real.sqrt_sq_eq_abs, Real.dist_eq]
  have hf_img : f '' Icc (0 : ℝ) 1 = S := by
    ext x; simp only [S, f, mem_image, mem_Icc, mem_ofPred_eq]
    refine ⟨by rintro ⟨t, ht, rfl⟩; simp [ht], fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, ?_⟩⟩
    ext i; fin_cases i <;> simp [hx1]
  have hS_meas : MeasurableSet S := hf_img ▸ (isCompact_Icc.image hf_iso.continuous).measurableSet
  have hdim_Icc : dimH (Icc (0 : ℝ) 1) = 1 := by
    have hH1 : μH[(1 : ℝ)] (Icc (0 : ℝ) 1) = 1 := by
      rw [hausdorffMeasure_real, Real.volume_Icc]; simp
    have h1_nn : μH[(1 : ℝ≥0)] (Icc (0 : ℝ) 1) = 1 := by rwa [NNReal.coe_one]
    exact le_antisymm
      (by simpa using dimH_le_of_hausdorffMeasure_ne_top (d := 1) (by rw [h1_nn]; simp))
      (by simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := 1) (by rw [h1_nn]; simp))
  have hdim_S : dimH S = 1 := by rw [← hf_img, hf_iso.dimH_image, hdim_Icc]
  have hae : ∀ᵐ P ∂(grassmannianMeasure 2 1 (by omega)), dimH (P.val '' S) = 1 := by
    filter_upwards [ae_dimH_image_proj_eq (m := 1) (n := 2) (by omega) hS_meas
      (by simp [hdim_S])] with P hP
    exact hP.trans hdim_S
  have hvert : planarVerticalProj '' S = {0} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    refine ⟨?_, fun hy ↦ hy ▸ ⟨0, ⟨⟨le_rfl, zero_le_one⟩, rfl⟩, map_zero _⟩⟩
    rintro ⟨x, ⟨_, hx1⟩, rfl⟩
    have horth : x ∈ (ℝ ∙ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm,
        EuclideanSpace.inner_single_left]; simp [hx1]
    exact (Submodule.starProjection_apply_eq_zero_iff _).mpr horth
  exact ⟨hdim_S, hae, by rw [hvert, dimH_singleton]⟩

/-- **Planar disk witness**: the closed unit disk in `EuclideanSpace ℝ (Fin 2)` has strictly
positive `1`-dimensional Hausdorff measure under almost every line projection. -/
theorem ae_hausdorffMeasure_image_proj_closedBall_pos_fin_two :
    ∀ᵐ P ∂(grassmannianMeasure 2 1 (by omega)),
      0 < μH[(1 : ℝ)] (P.val '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let D : Set (Euc 2) := Metric.closedBall 0 1
  have hpos : μH[((2 : ℝ≥0) : ℝ)] D ≠ 0 := by
    rw [show ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) by norm_num]; intro h0
    have hvol : (volume : Measure (Euc 2)) D = 0 := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
        Measure.euclideanHausdorffMeasure_def, smul_apply, h0, smul_zero]
    have hball : (0 : ℝ≥0∞) < (volume : Measure (Euc 2)) (Metric.ball 0 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    exact (hball.trans_le (measure_mono Metric.ball_subset_closedBall)).ne' hvol
  have hge : (2 : ℝ≥0∞) ≤ dimH D := by
    simpa using le_dimH_of_hausdorffMeasure_ne_zero (d := 2) hpos
  have hdim : ((1 : ℕ) : ℝ≥0∞) < dimH D := by
    rw [Nat.cast_one]; exact (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hge
  have hae := ae_hausdorffMeasure_image_proj_pos (m := 1) (n := 2) (by omega)
    Metric.isClosed_closedBall.measurableSet hdim
  rwa [Nat.cast_one] at hae

end MeasureTheory
end
end
