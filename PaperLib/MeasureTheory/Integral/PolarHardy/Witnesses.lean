module

public import PaperLib.MeasureTheory.Integral.PolarHardy.Bradley
public import PaperLib.MeasureTheory.Integral.PolarHardy.Endpoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Additive Haar and Euclidean Polar Decompositions and Power-Weight Witnesses

Concrete instantiations of `MeasureTheory.PolarDecomposition` on finite-dimensional real normed
spaces with additive Haar measures and on `EuclideanSpace ℝ (Fin d)` (`0 < d`), together with
exact power-weight constant evaluations and sharp two-weight Hardy inequalities at both the endpoint
`p = 1` and `p = q = 2`:

- `MeasureTheory.addHaarPolarDecomposition`, `MeasureTheory.addHaarPolarDecomposition_radialWeight`,
  and `MeasureTheory.euclideanPolarDecomposition`.
- Endpoint (`p = 1`, `1 ≤ q`) Euclidean power-weight witness:
  `MeasureTheory.euclidean_radialHardyEndpointConst_rpow` and
  `MeasureTheory.euclidean_lintegral_radialHardyOp_rpow_mul_le`.
- Bradley (`p = q = 2`) Euclidean power-weight witness:
  `MeasureTheory.euclidean_radialHardyBradleyConst_sq` and
  `MeasureTheory.euclidean_lintegral_radialHardyOp_sq_mul_le`.

## Main declarations

- `MeasureTheory.addHaarPolarDecomposition`
- `MeasureTheory.addHaarPolarDecomposition_radialWeight`
- `MeasureTheory.euclideanPolarDecomposition`
- `MeasureTheory.euclidean_radialHardyEndpointConst_rpow`
- `MeasureTheory.euclidean_lintegral_radialHardyOp_rpow_mul_le`
- `MeasureTheory.euclidean_radialHardyBradleyConst_sq`
- `MeasureTheory.euclidean_lintegral_radialHardyOp_sq_mul_le`

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

public section
namespace MeasureTheory
open Filter Metric Set
open scoped ENNReal NNReal Real Topology

section ConcretePolar

/-- Canonical polar decomposition of an additive Haar measure `μ` on a finite-dimensional real
normed space `E` around any center `a : E`. -/
noncomputable def addHaarPolarDecomposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) : PolarDecomposition μ a :=
  RadialPolarDecomposition.ofParam μ (fun x ↦ dist x a) μ.toSphere
    (fun r (u : sphere (0 : E) 1) ↦ a + r • (u : E))
    (fun r _ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)))
    (continuous_id.dist continuous_const).measurable (fun _ ↦ dist_nonneg)
    (fun _ ↦ (continuous_const.add (continuous_const.smul continuous_subtypeVal)).measurable)
    (fun hr u ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr.le])
    (fun _ ↦ measurable_const)
    (by rw [show {x : E | dist x a = 0} = {a} by ext x; simp, measure_singleton])
    (fun {φ} hφ ↦ by
      have hm : Measurable (fun p : ℝ × sphere (0 : E) 1 ↦
          φ (a + p.1 • (p.2 : E)) * ENNReal.ofReal (p.1 ^ (Module.finrank ℝ E - 1))) :=
        (hφ.comp (continuous_const.add
          (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).measurable).mul
          (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
      exact hm.lintegral_prod_right'.aemeasurable)
    (fun {φ} hφ ↦ by
      calc ∫⁻ x, φ x ∂μ = ∫⁻ x, φ (a + x) ∂μ := (lintegral_add_left_eq_self φ a).symm
        _ = ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * φ (a + r • (u : E))) ∂μ.toSphere :=
            TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
              (hφ.comp (measurable_const_add a))
        _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ u : sphere (0 : E) 1,
              φ (a + r • (u : E)) * ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) ∂μ.toSphere := by
            rw [lintegral_lintegral_swap]
            · exact lintegral_congr_ae (ae_of_all _ fun _ ↦ lintegral_congr fun _ ↦ mul_comm _ _)
            · exact ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
                (hφ.comp (continuous_const.add
                  (continuous_snd.smul (continuous_subtypeVal.comp
                    continuous_fst))).measurable)).aemeasurable)
    (fun {R} hR ↦ by
      have hbd : ∫⁻ r in Ioo 0 R, ∫⁻ _, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) ∂μ.toSphere ≤
          (ENNReal.ofReal (R ^ (Module.finrank ℝ E - 1)) * μ.toSphere univ) * ENNReal.ofReal R := by
        calc ∫⁻ r in Ioo 0 R, ∫⁻ _, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) ∂μ.toSphere
            = ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * μ.toSphere univ := by
              simp [lintegral_const]
          _ ≤ ∫⁻ _ in Ioo 0 R, ENNReal.ofReal (R ^ (Module.finrank ℝ E - 1)) * μ.toSphere univ :=
              setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun r hr ↦
                mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hr.2.le _)) _)
          _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      exact hbd.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (measure_lt_top μ.toSphere univ)) ENNReal.ofReal_lt_top))

/-- Radial Jacobian weight of `addHaarPolarDecomposition μ a` at radius `r`. -/
theorem addHaarPolarDecomposition_radialWeight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) (r : ℝ) :
    (addHaarPolarDecomposition μ a).radialWeight r =
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * μ.toSphere univ := by
  have h1 : (addHaarPolarDecomposition μ a).sphereMeasure r =
      μ.toSphere.map (fun u : sphere (0 : E) 1 ↦ a + r • (u : E)) := rfl
  have h2 (x : E) : (addHaarPolarDecomposition μ a).jacobian r x =
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) := rfl
  have hm : Measurable (fun u : sphere (0 : E) 1 ↦ a + r • (u : E)) :=
    (continuous_const.add (continuous_const.smul continuous_subtypeVal)).measurable
  rw [RadialPolarDecomposition.radialWeight_def, h1]
  simp_rw [h2]
  rw [lintegral_const, Measure.map_apply hm MeasurableSet.univ, preimage_univ]

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨(WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1), 0, fun h ↦
    one_ne_zero (congrFun (congrArg (WithLp.equiv 2 (Fin d → ℝ)) h) ⟨0, hd⟩)⟩⟩

/-- Canonical Euclidean polar decomposition of `EuclideanSpace ℝ (Fin d)` (`0 < d`) at `a`. -/
noncomputable def euclideanPolarDecomposition {d : ℕ} (hd : 0 < d) (a : EuclideanSpace ℝ (Fin d)) :
    PolarDecomposition (volume : Measure (EuclideanSpace ℝ (Fin d))) a :=
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  addHaarPolarDecomposition volume a

private lemma toSphere_univ_pos_and_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < μ.toSphere univ ∧ μ.toSphere univ < ⊤ := by
  refine ⟨?_, measure_lt_top μ.toSphere univ⟩
  have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := μ) (R := 1)
  have hball : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos μ (nonempty_ball.mpr one_pos)).ne'
      measure_ball_lt_top.ne
  rw [← h1] at hball
  have hint_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ E - 1) :=
    setIntegral_nonneg measurableSet_Ioo fun _ hx ↦ pow_nonneg hx.1.le _
  have hpos : 0 < μ.toSphere.real univ := by nlinarith
  exact (ENNReal.toReal_pos_iff.mp (by simpa [Measure.real_def] using hpos)).1

private lemma lintegral_Ioi_rpow_eq_ofReal {R a : ℝ} (hR : 0 < R) (ha : a < -1) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ a) = ENNReal.ofReal (-R ^ (a + 1) / (a + 1)) := by
  have hint := integrableOn_Ioi_rpow_of_lt ha hR
  have hnn : ∀ᵐ r ∂volume.restrict (Ioi R), 0 ≤ r ^ a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ Real.rpow_nonneg (hR.trans hr).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt ha hR]

private lemma essSup_Ioo_rpow_neg_inv {q R : ℝ} (hq : 0 < q) (hR : 0 < R) :
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (r ^ (-(1 / q))))⁻¹) (volume.restrict (Ioo 0 R)) =
      ENNReal.ofReal (R ^ (1 / q)) := by
  have hae : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      (ENNReal.ofReal (r ^ (-(1 / q))))⁻¹ = ENNReal.ofReal (r ^ (1 / q)) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    rw [Real.rpow_neg hr.1.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr.1 _), inv_inv]
  rw [essSup_congr_ae hae]
  refine le_antisymm (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.1.le hr.2.le (one_div_pos.mpr hq).le))) ?_
  by_contra hlt; rw [not_le] at hlt
  set c := essSup (fun r : ℝ ↦ ENNReal.ofReal (r ^ (1 / q))) (volume.restrict (Ioo 0 R))
  set t := c.toReal
  have ht_nn : 0 ≤ t := ENNReal.toReal_nonneg
  have ht_lt : t < R ^ (1 / q) := by
    rw [← ENNReal.ofReal_toReal (lt_trans hlt ENNReal.ofReal_lt_top).ne] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hR _)).mp hlt
  have htq_lt : t ^ q < R := by
    calc t ^ q < (R ^ (1 / q)) ^ q := Real.rpow_lt_rpow ht_nn ht_lt hq
      _ = R := by rw [← Real.rpow_mul hR.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  set r₀ := max (R / 2) (t ^ q)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
  have hr₀_lt : r₀ < R := max_lt (half_lt_self hR) htq_lt
  have hsub : Ioo r₀ R ⊆ Ioo 0 R ∩ {r : ℝ | c < ENNReal.ofReal (r ^ (1 / q))} := by
    intro r hr; refine ⟨⟨hr₀_pos.trans hr.1, hr.2⟩, ?_⟩
    have hr_gt : t ^ q < r := (le_max_right _ _).trans_lt hr.1
    have ht_lt_r : t < r ^ (1 / q) := by
      calc t = (t ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul ht_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ < r ^ (1 / q) := Real.rpow_lt_rpow (Real.rpow_nonneg ht_nn _) hr_gt (one_div_pos.mpr hq)
    rw [← ENNReal.ofReal_toReal (lt_trans hlt ENNReal.ofReal_lt_top).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (hr₀_pos.trans hr.1) _)).mpr ht_lt_r
  have hmeas0 : volume (Ioo r₀ R) = 0 := by
    have h0 : (volume.restrict (Ioo 0 R)) {r : ℝ | c < ENNReal.ofReal (r ^ (1 / q))} = 0 :=
      meas_essSup_lt (f := fun r : ℝ ↦ ENNReal.ofReal (r ^ (1 / q)))
        (μ := volume.restrict (Ioo 0 R))
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h0
    exact measure_mono_null hsub h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hmeas0; exact hr₀_lt.not_ge hmeas0

/-- Concrete endpoint (`p = 1`) power-weight evaluation on `EuclideanSpace ℝ (Fin d)` (`0 < d`,
`1 ≤ q`): for `u(x) = ‖x‖^{-(d+1)}` and `v(x) = ‖x‖^{-1/q}`,
`A_rad = vol(S^{d-1})^{1/q} ∈ (0, ∞)`. -/
theorem euclidean_radialHardyEndpointConst_rpow {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 1 ≤ q) :
    radialHardyEndpointConst (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun x ↦ dist x 0) q
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(1 / q)))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ ^ (1 / q) := by
  have hq0 := zero_lt_one.trans_le hq
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let P := euclideanPolarDecomposition hd (0 : EuclideanSpace ℝ (Fin d))
  have hS := toSphere_univ_pos_and_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hWpos (R : ℝ) : ∀ᵐ r ∂volume.restrict (Ioo 0 R), 0 < P.radialWeight r := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
    change 0 < (addHaarPolarDecomposition volume (0 : EuclideanSpace ℝ (Fin d))).radialWeight r
    rw [addHaarPolarDecomposition_radialWeight, hfin]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne' hS.1.ne'
  have hconst : ∀ R : ℝ, 0 < R →
      (∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | R < dist y 0},
          ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + 1)))) ^ (1 / q) *
        essSup (fun y : EuclideanSpace ℝ (Fin d) ↦ (ENNReal.ofReal (‖y‖ ^ (-(1 / q))))⁻¹)
          (volume.restrict {y | dist y 0 ≤ R}) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ ^ (1 / q) := by
    intro R hR
    have hU : ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | R < dist y 0},
        ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + 1))) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ * ENNReal.ofReal R⁻¹ := by
      have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-((d : ℝ) + 1)))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
      have h1 := P.lintegral_radial_gt_eq hm hR.le
      simp only [dist_zero_right] at h1 ⊢; rw [h1]
      have h2 : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-((d : ℝ) + 1))) * P.radialWeight r =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
            ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-2 : ℝ)) := by
        rw [← lintegral_const_mul' _ _ hS.2.ne]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 < r := hR.trans hr
        change ENNReal.ofReal (r ^ (-((d : ℝ) + 1))) *
          (addHaarPolarDecomposition volume 0).radialWeight r = _
        rw [addHaarPolarDecomposition_radialWeight, hfin]
        calc ENNReal.ofReal (r ^ (-((d : ℝ) + 1))) *
              (ENNReal.ofReal (r ^ (d - 1)) * (volume : Measure _).toSphere univ)
            = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (r ^ (-((d : ℝ) + 1)))) := by ring
          _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                ENNReal.ofReal (r ^ (d - 1) * r ^ (-((d : ℝ) + 1))) := by
              rw [ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
          _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                ENNReal.ofReal (r ^ (-2 : ℝ)) := by
              congr 2; rw [← Real.rpow_natCast, ← Real.rpow_add hr0, Nat.cast_sub hd, Nat.cast_one]
              congr 1; ring
      rw [h2, lintegral_Ioi_rpow_eq_ofReal hR (by norm_num : (-2 : ℝ) < -1)]
      congr 2; simp [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hV : essSup (fun y : EuclideanSpace ℝ (Fin d) ↦ (ENNReal.ofReal (‖y‖ ^ (-(1 / q))))⁻¹)
        (volume.restrict {y | dist y 0 ≤ R}) = ENNReal.ofReal (R ^ (1 / q)) := by
      have hm : Measurable (fun r : ℝ ↦ (ENNReal.ofReal (r ^ (-(1 / q))))⁻¹) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).inv
      have h1 := P.essSup_radial_eq_ball hm R (hWpos R)
      simpa only [dist_zero_right, essSup_Ioo_rpow_neg_inv hq0 hR] using h1
    rw [hU, hV, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le, mul_assoc,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hR),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_pos.mpr hR).le _),
      Real.inv_rpow hR.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hR _).ne', ENNReal.ofReal_one,
      mul_one]
  refine le_antisymm (iSup_le fun R ↦ (hconst R.val R.property).le) ?_
  exact le_trans (hconst 1 one_pos).ge (mul_le_radialHardyEndpointConst _ _ one_pos)

/-- Sharp Euclidean endpoint (`p = 1`) power-weight Hardy inequality on
`EuclideanSpace ℝ (Fin d)`. -/
theorem euclidean_lintegral_radialHardyOp_rpow_mul_le {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    (∫⁻ x, radialHardyOp volume (fun y ↦ dist y 0) f x ^ q *
        ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))) ∂volume) ^ (1 / q) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ ^ (1 / q) *
        ∫⁻ x, f x * ENNReal.ofReal (‖x‖ ^ (-(1 / q))) ∂volume := by
  have hq0 := zero_lt_one.trans_le hq
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hS := toSphere_univ_pos_and_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hA : radialHardyEndpointConst (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ dist y 0) q (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(1 / q)))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ ^ (1 / q) :=
    euclidean_radialHardyEndpointConst_rpow hd hq
  rw [← hA]
  refine lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top (euclideanPolarDecomposition hd 0) hq
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).aemeasurable hf
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) ?_
  rw [hA]; exact (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le hS.2.ne).ne

/-- Concrete Euclidean `p = q = 2` Bradley power-weight constant evaluation on
`EuclideanSpace ℝ (Fin d)` (`0 < d`): for `u(x) = ‖x‖^{-(d+2)}` and `v(x) = ‖x‖^{d-2}`,
`B_rad = vol(S^{d-1}) / 2`. -/
theorem euclidean_radialHardyBradleyConst_sq {d : ℕ} (hd : 0 < d) :
    radialHardyBradleyConst (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun x ↦ dist x 0) 2 2
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 2))))
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ ((d : ℝ) - 2))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ * ENNReal.ofReal 2⁻¹ := by
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let P := euclideanPolarDecomposition hd (0 : EuclideanSpace ℝ (Fin d))
  have hS := toSphere_univ_pos_and_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hconst : ∀ R : ℝ, 0 < R →
      (∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | R < dist y 0},
          ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + 2)))) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | dist y 0 ≤ R},
          ENNReal.ofReal (‖y‖ ^ ((d : ℝ) - 2)) ^ (-(1 / ((2 : ℝ) - 1)))) ^ (1 - 1 / (2 : ℝ)) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ * ENNReal.ofReal 2⁻¹ := by
    intro R hR
    have hU : ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | R < dist y 0},
        ENNReal.ofReal (‖y‖ ^ (-((d : ℝ) + 2))) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
          ENNReal.ofReal (R ^ (-2 : ℝ) * 2⁻¹) := by
      have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-((d : ℝ) + 2)))) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
      have h1 := P.lintegral_radial_gt_eq hm hR.le; simp only [dist_zero_right] at h1 ⊢; rw [h1]
      have h2 : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-((d : ℝ) + 2))) * P.radialWeight r =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
            ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-3 : ℝ)) := by
        rw [← lintegral_const_mul' _ _ hS.2.ne]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr0 : 0 < r := hR.trans hr
        change ENNReal.ofReal (r ^ (-((d : ℝ) + 2))) *
          (addHaarPolarDecomposition volume 0).radialWeight r = _
        rw [addHaarPolarDecomposition_radialWeight, hfin]
        calc ENNReal.ofReal (r ^ (-((d : ℝ) + 2))) *
              (ENNReal.ofReal (r ^ (d - 1)) * (volume : Measure _).toSphere univ)
            = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (r ^ (-((d : ℝ) + 2)))) := by ring
          _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                ENNReal.ofReal (r ^ (d - 1) * r ^ (-((d : ℝ) + 2))) := by
              rw [ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
          _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                ENNReal.ofReal (r ^ (-3 : ℝ)) := by
              congr 2; rw [← Real.rpow_natCast, ← Real.rpow_add hr0, Nat.cast_sub hd, Nat.cast_one]
              congr 1; ring
      rw [h2, lintegral_Ioi_rpow_eq_ofReal hR (by norm_num : (-3 : ℝ) < -1)]
      congr 2; norm_num [div_eq_mul_inv]
    have hV : ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | dist y 0 ≤ R},
        ENNReal.ofReal (‖y‖ ^ ((d : ℝ) - 2)) ^ (-(1 / ((2 : ℝ) - 1))) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
          ENNReal.ofReal (R ^ (2 : ℝ) * 2⁻¹) := by
      have hm :
          Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ ((d : ℝ) - 2)) ^ (-(1 / ((2 : ℝ) - 1)))) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).pow_const _
      have h1 := P.lintegral_radial_le_eq hm R; simp only [dist_zero_right] at h1 ⊢; rw [h1]
      have h2 : ∫⁻ r in Ioo 0 R,
            (ENNReal.ofReal (r ^ ((d : ℝ) - 2)) ^ (-(1 / ((2 : ℝ) - 1)))) * P.radialWeight r =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
            ∫⁻ r in Ioo 0 R, ENNReal.ofReal (id r) := by
        rw [← lintegral_const_mul' _ _ hS.2.ne]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        change (ENNReal.ofReal (r ^ ((d : ℝ) - 2)) ^ (-(1 / ((2 : ℝ) - 1)))) *
          (addHaarPolarDecomposition volume 0).radialWeight r = _
        rw [addHaarPolarDecomposition_radialWeight, hfin,
          show -(1 / ((2 : ℝ) - 1)) = -1 by norm_num, ENNReal.rpow_neg_one,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr.1 _), ← Real.rpow_neg hr.1.le]
        calc ENNReal.ofReal (r ^ (-((d : ℝ) - 2))) *
              (ENNReal.ofReal (r ^ (d - 1)) * (volume : Measure _).toSphere univ)
            = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                (ENNReal.ofReal (r ^ (-((d : ℝ) - 2))) * ENNReal.ofReal (r ^ (d - 1))) := by ring
          _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                ENNReal.ofReal (r ^ (-((d : ℝ) - 2)) * r ^ (d - 1)) := by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _)]
          _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
                ENNReal.ofReal (id r) := by
              congr 2; rw [← Real.rpow_natCast, ← Real.rpow_add hr.1, Nat.cast_sub hd,
                Nat.cast_one, show -((d : ℝ) - 2) + ((d : ℝ) - 1) = 1 by ring, Real.rpow_one]; rfl
      have hint : IntegrableOn id (Ioo (0 : ℝ) R) :=
        continuousOn_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hnn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ r :=
        (ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ hr.1.le
      rw [h2, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
      simp [div_eq_mul_inv]
    have hmul : (R ^ (-2 : ℝ) * 2⁻¹) * (R ^ (2 : ℝ) * 2⁻¹) = (2⁻¹ : ℝ) ^ (2 : ℝ) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hR]; norm_num
    rw [hU, hV, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hS.1.ne' hS.2.ne,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hR.le _) (by norm_num)),
      hmul, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ← ENNReal.rpow_mul]
    norm_num
  refine le_antisymm (iSup_le fun R ↦ (hconst R.val R.property).le) ?_
  exact le_trans (hconst 1 one_pos).ge (mul_le_radialHardyBradleyConst _ _ one_pos)

/-- Sharp Euclidean `p = q = 2` Bradley Hardy inequality on `EuclideanSpace ℝ (Fin d)` (`0 < d`). -/
theorem euclidean_lintegral_radialHardyOp_sq_mul_le {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hf_fin : ∫⁻ x, f x ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ ((d : ℝ) - 2)) ∂volume < ⊤) :
    (∫⁻ x, radialHardyOp volume (fun y ↦ dist y 0) f x ^ (2 : ℝ) *
        ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 2))) ∂volume) ^ (1 / (2 : ℝ)) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ *
        (∫⁻ x, f x ^ (2 : ℝ) * ENNReal.ofReal (‖x‖ ^ ((d : ℝ) - 2)) ∂volume) ^ (1 / (2 : ℝ)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hS := toSphere_univ_pos_and_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hB := euclidean_radialHardyBradleyConst_sq hd
  have hbd := lintegral_radialHardyOp_rpow_mul_le_of_one_lt (euclideanPolarDecomposition hd 0)
    one_lt_two le_rfl
    (u := fun x ↦ ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 2))))
    (v := fun x ↦ ENNReal.ofReal (‖x‖ ^ ((d : ℝ) - 2)))
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).aemeasurable
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).aemeasurable hf
    (by rw [hB]; exact ENNReal.mul_lt_top hS.2 ENNReal.ofReal_lt_top) hf_fin
  rw [hB] at hbd
  have h2c : ENNReal.ofReal ((2 : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) / (2 - 1)) ^ (1 - 1 / (2 : ℝ))) *
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ * ENNReal.ofReal 2⁻¹) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ := by
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.rpow_add two_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      mul_left_comm, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  simpa only [mul_assoc, h2c] using hbd

end ConcretePolar

end MeasureTheory
