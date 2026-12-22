module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.LpMollification

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# $L^p \times L^{p'}$ Continuity-Equation Friedrichs Commutator Bounds

Defines the continuity-equation Friedrichs commutator
`contFriedrichsCommutator ε hε b Db u x = ∫ y, u y * (⟪b x - b y, ∇ρ_ε(x - y)⟫ + tr(Db x) ρ_ε)`,
proves the uniform $L^p(K)$ difference-quotient bound for all $1 \le p \le \infty$ via smooth
mollification and Minkowski's integral inequality, and establishes the uniform $L^1(K)$ commutator
estimate in $W^{1,p}_{\mathrm{loc}} \times L^{p'}$ for conjugate exponents $(p, p')$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Distributions Gradient InnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

section ContCommutatorDef

/-- Continuity-equation Friedrichs commutator
`R_ε(b, Db, u)(x) = ∫ y, u(y) (⟪b(x) - b(y), ∇ρ_ε(x - y)⟫ + tr(Db(x)) ρ_ε(x - y))`. -/
def contFriedrichsCommutator {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, u y * (⟪b x - b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ +
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) *
      (mollifierBump ε hε).normed volume (x - y))

/-- Pointwise evaluation of `contFriedrichsCommutator`. -/
@[simp, grind =] lemma contFriedrichsCommutator_apply {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contFriedrichsCommutator ε hε b Db u x =
      ∫ y, u y * (⟪b x - b y, ∇ ((mollifierBump ε hε).normed volume) (x - y)⟫_ℝ +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) *
          (mollifierBump ε hε).normed volume (x - y)) := rfl

/-- Dimension-dependent universal constant bounding `contFriedrichsCommutator`. -/
def contCommutatorConst (d : ℕ) : ℝ :=
  (∫ w : EuclideanSpace ℝ (Fin d),
      ‖w‖ * ‖∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) 1 zero_lt_one).normed
        volume) w‖) +
    ‖TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))‖

lemma contCommutatorConst_nonneg (d : ℕ) : 0 ≤ contCommutatorConst d :=
  add_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Rescaled unit-ball representation of `contFriedrichsCommutator` via `y = x - ε • w`. -/
lemma contFriedrichsCommutator_eq_rescaled {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    contFriedrichsCommutator ε hε b Db u x =
      ∫ w, u (x - ε • w) *
        (⟪ε⁻¹ • (b x - b (x - ε • w)),
            ∇ ((mollifierBump 1 zero_lt_one).normed volume) w⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) *
            (mollifierBump 1 zero_lt_one).normed volume w) := by
  set n := Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
  have hεn : ε ^ n ≠ 0 := pow_ne_zero n hε.ne'
  rw [contFriedrichsCommutator, ← integral_sub_left_eq_self _ volume x]
  simp_rw [sub_sub_cancel]
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    u (x - ε • w) *
      (⟪ε⁻¹ • (b x - b (x - ε • w)),
          ∇ ((mollifierBump 1 zero_lt_one).normed volume) w⟫_ℝ +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) *
          (mollifierBump 1 zero_lt_one).normed volume w)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      u (x - z) * (⟪b x - b (x - z), ∇ ((mollifierBump ε hε).normed volume) z⟫_ℝ +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) *
          (mollifierBump ε hε).normed volume z) =
        (ε ^ n)⁻¹ * F (ε⁻¹ • z) := fun z ↦ by
    have hpow : (ε ^ (n + 1))⁻¹ = (ε ^ n)⁻¹ * ε⁻¹ := by rw [pow_succ, mul_inv]
    simp only [F, smul_inv_smul₀ hε.ne', gradient_mollifierBump_normed_apply_eq ε hε,
      mollifierBump_normed_apply_eq ε hε, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    rw [hpow]; ring
  simp_rw [hpt, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume F ε⁻¹ (hR := inv_nonneg.mpr hε.le),
    smul_eq_mul, inv_pow, inv_inv, inv_mul_cancel_left₀ hεn]

/-- Coordinate trace equals `LinearMap.trace` on `EuclideanSpace ℝ (Fin d)`. -/
lemma trace_eq_renormalizedTransportSpatialDiv_sum {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) A =
      ∑ i : Fin d, A (EuclideanSpace.single i 1) i := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis A.toLinearMap, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, e]

lemma measurePreserving_sub_smul {d : ℕ} (ε : ℝ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1 - ε • p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  have h := MeasurePreserving.skew_product
    (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (by fun_prop : Measurable (Function.uncurry
      fun (w x : EuclideanSpace ℝ (Fin d)) ↦ x + -(ε • w)))
    (Eventually.of_forall fun w ↦ map_add_right_eq_self volume (-(ε • w)))
  have hswap := Measure.measurePreserving_swap
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  simpa [Function.comp_def, sub_eq_add_neg] using (hswap.comp h).comp hswap

lemma quasiMeasurePreserving_fst_restrict {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    QuasiMeasurePreserving
      (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _)
      ((volume.restrict K).prod volume) volume :=
  (Measure.quasiMeasurePreserving_fst).mono_left
    (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous

lemma quasiMeasurePreserving_fst_sub_smul {d : ℕ} (ε : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1 - ε • p.2)
      ((volume.restrict K).prod volume) volume :=
  ((Measure.quasiMeasurePreserving_fst).comp
    (measurePreserving_sub_smul ε).quasiMeasurePreserving).mono_left
      (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous

lemma quasiMeasurePreserving_sub_smul_left {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) ↦ x - ε • w) volume volume := by
  have hsmul : QuasiMeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) ↦ (-ε) • w)
      volume volume := by
    refine ⟨(measurable_const_smul (-ε)).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume (neg_ne_zero.mpr hε.ne')]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hadd : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x + y) volume volume :=
    measurePreserving_add_left volume x
  simpa [Function.comp_def, sub_eq_add_neg, neg_smul] using hadd.quasiMeasurePreserving.comp hsmul

lemma quasiMeasurePreserving_sub_right_restrict {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - h)
      (volume.restrict K) volume := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - h) volume volume := by
    simpa [sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-h)
  exact hmp.quasiMeasurePreserving.mono_left Measure.restrict_le_self.absolutelyContinuous

lemma mollifierBump_normed_eq_zero_of_notMem_closedBall {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε) :
    (mollifierBump ε hε).normed volume w = 0 ∧
      ∇ ((mollifierBump ε hε).normed volume) w = 0 := by
  have hts : tsupport ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume) =
      closedBall 0 ε := by
    simpa using (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).tsupport_normed_eq
      (μ := volume)
  exact ⟨image_eq_zero_of_notMem_tsupport (hts ▸ hw),
    image_eq_zero_of_notMem_tsupport fun h ↦
      hw (tsupport_gradient_mollifierBump_normed_subset ε hε h)⟩

lemma lintegral_enorm_mollifierBump_one {d : ℕ} :
    ∫⁻ w : EuclideanSpace ℝ (Fin d),
      ‖(mollifierBump (E := EuclideanSpace ℝ (Fin d)) 1 zero_lt_one).normed volume w‖ₑ = 1 := by
  have hnn : ∀ w : EuclideanSpace ℝ (Fin d),
      0 ≤ (mollifierBump (E := EuclideanSpace ℝ (Fin d)) 1 zero_lt_one).normed volume w :=
    (mollifierBump 1 zero_lt_one).nonneg_normed
  calc ∫⁻ w, ‖(mollifierBump (E := EuclideanSpace ℝ (Fin d)) 1 zero_lt_one).normed volume w‖ₑ
      = ∫⁻ w, ENNReal.ofReal ((mollifierBump 1 zero_lt_one).normed volume w) :=
        lintegral_congr fun w ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hnn w)]
    _ = ENNReal.ofReal (∫ w, (mollifierBump 1 zero_lt_one).normed volume w) :=
        (ofReal_integral_eq_lintegral_ofReal (mollifierBump 1 zero_lt_one).integrable_normed
          (ae_of_all _ hnn)).symm
    _ = 1 := by simp [(mollifierBump 1 zero_lt_one).integral_normed]

lemma lintegral_commutatorConst_eq {d : ℕ} :
    (∫⁻ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ₑ * ‖∇ ((mollifierBump (E := EuclideanSpace ℝ (Fin d)) 1 zero_lt_one).normed
          volume) w‖ₑ) +
        ‖TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))‖ₑ =
      ENNReal.ofReal (contCommutatorConst d) := by
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ * ‖∇ ((mollifierBump 1 zero_lt_one).normed volume) w‖) volume := by
    have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        ‖w‖ * ‖∇ ((mollifierBump 1 zero_lt_one).normed volume) w‖) :=
      continuous_norm.mul (continuous_gradient_mollifierBump_normed 1 zero_lt_one).norm
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw ↦
        tsupport_gradient_mollifierBump_normed_subset 1 zero_lt_one
          (subset_tsupport (∇ ((mollifierBump 1 zero_lt_one).normed volume)) fun h0 ↦
            hw (by simp [h0])))
  rw [contCommutatorConst,
    ENNReal.ofReal_add (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _), ofReal_norm]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact lintegral_congr fun w ↦ by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

end ContCommutatorDef

section DiffQuotientLp

/-- Translation-to-thickening `eLpNorm` bound for `‖h‖ ≤ r`. -/
lemma eLpNorm_comp_sub_le_cthickening {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {K : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} {h : EuclideanSpace ℝ (Fin d)}
    (hh : ‖h‖ ≤ r) (q : ℝ≥0∞) {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x ↦ g (x - h)) q (volume.restrict K) ≤
      eLpNorm g q (volume.restrict (cthickening r K)) := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - h) volume volume := by
    simpa [sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-h)
  have hmap_le : Measure.map (fun x ↦ x - h) (volume.restrict K) ≤
      volume.restrict (cthickening r K) := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_sub_const h) hs,
      Measure.restrict_apply ((measurable_sub_const h) hs),
      Measure.restrict_apply hs]
    have hsub : (fun x ↦ x - h) ⁻¹' s ∩ K ⊆
        (fun x ↦ x - h) ⁻¹' (s ∩ cthickening r K) := by
      rintro x ⟨hxs, hxK⟩
      refine ⟨hxs, mem_cthickening_of_dist_le (x - h) x r K hxK ?_⟩
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hh
    calc volume ((fun x ↦ x - h) ⁻¹' s ∩ K)
        ≤ volume ((fun x ↦ x - h) ⁻¹' (s ∩ cthickening r K)) := measure_mono hsub
      _ = volume (s ∩ cthickening r K) :=
          hmp.measure_preimage (hs.inter isClosed_cthickening.measurableSet).nullMeasurableSet
  have hg_map : AEStronglyMeasurable g (Measure.map (fun x ↦ x - h) (volume.restrict K)) :=
    hg.mono_measure (hmap_le.trans Measure.restrict_le_self)
  have hcomp : eLpNorm (fun x ↦ g (x - h)) q (volume.restrict K) =
      eLpNorm g q (Measure.map (fun x ↦ x - h) (volume.restrict K)) :=
    (eLpNorm_map_measure hg_map (measurable_sub_const h).aemeasurable).symm
  rw [hcomp]
  exact eLpNorm_mono_measure g hmap_le

/-- Local `eLpNorm` bound for convolution with a normalized bump of outer radius `≤ r`. -/
lemma eLpNorm_normed_convolution_le_cthickening {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) {r : ℝ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (hφr : φ.rOut ≤ r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) q
        (volume.restrict K) ≤
      eLpNorm g q (volume.restrict (cthickening r K)) := by
  let gR : EuclideanSpace ℝ (Fin d) → F := (cthickening r K).indicator g
  have hagree : ∀ x ∈ K,
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gR) x := fun x hx ↦ by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) φ.rOut
    · have hmem : x - t ∈ cthickening r K := by
        refine mem_cthickening_of_dist_le (x - t) x r K hx ?_
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (mem_closedBall_zero_iff.mp ht).trans hφr
      simp [gR, Set.indicator_of_mem hmem]
    · have h0 : φ.normed volume t = 0 := by
        have hts : tsupport (φ.normed (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
            closedBall 0 φ.rOut := by
          simpa using φ.tsupport_normed_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        exact image_eq_zero_of_notMem_tsupport (hts ▸ ht)
      simp [h0]
  have hρ_int : Integrable (φ.normed volume) volume := φ.integrable_normed
  have hρ_one : eLpNorm (φ.normed volume) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable]
    have hnn : ∀ x, ‖φ.normed volume x‖ₑ = ENNReal.ofReal (φ.normed volume x) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (φ.nonneg_normed x)]
    simp_rw [hnn]
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun x ↦ φ.nonneg_normed x),
      φ.integral_normed, ENNReal.ofReal_one]
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have hgR_meas : AEStronglyMeasurable gR volume :=
    hg.indicator isClosed_cthickening.measurableSet
  have heq : eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) q
      (volume.restrict K) =
      eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gR) q
        (volume.restrict K) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hK] with x hx
    exact hagree x hx
  rw [heq]
  have hconv := MeasureTheory.eLpNorm_convolution_le
    (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F))
    hρ_int.aestronglyMeasurable hgR_meas hq
  have hbound :
      eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gR) q volume ≤
        eLpNorm gR q volume := by
    calc eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gR) q volume
        ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
            eLpNorm (φ.normed volume) 1 volume * eLpNorm gR q volume := hconv
      _ ≤ 1 * 1 * eLpNorm gR q volume := by gcongr; exact hρ_one.le
      _ = eLpNorm gR q volume := by simp
  calc eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gR) q
          (volume.restrict K)
      ≤ eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gR) q volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ eLpNorm gR q volume := hbound
    _ = eLpNorm g q (volume.restrict (cthickening r K)) :=
        eLpNorm_indicator_eq_eLpNorm_restrict
          (isClosed_cthickening (δ := r) (E := K)).measurableSet.nullMeasurableSet

/-- Smooth difference-quotient `eLpNorm` bound for all `1 ≤ p ≤ ∞`. -/
lemma eLpNorm_diffQuot_le_of_contDiff {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 1 b)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    eLpNorm (fun x ↦ ε⁻¹ • (b x - b (x - ε • w))) p (volume.restrict K) ≤
      ‖w‖ₑ * eLpNorm (fderiv ℝ b) p (volume.restrict (cthickening 1 K)) := by
  have hfd_cont : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ≤
        ‖w‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ := fun x ↦ by
    set γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x - (1 - s) • (ε • w)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (ε • w) s := fun s ↦ by
      simpa [γ] using (((hasDerivAt_id s).const_sub 1).smul_const (ε • w)).const_sub x
    have hcont_int : Continuous (fun s : ℝ ↦ fderiv ℝ b (γ s) (ε • w)) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (ε • w)).continuous.comp
        (hfd_cont.comp (continuous_const.sub
          ((continuous_const.sub continuous_id).smul continuous_const)))
    have hftc : ∫ s in (0 : ℝ)..1, fderiv ℝ b (γ s) (ε • w) = b x - b (x - ε • w) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hb.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s
          (hγ_deriv s)) (hcont_int.intervalIntegrable 0 1)]
      simp [γ]
    have hnorm : ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ≤
        ∫⁻ s in Icc (0 : ℝ) 1, ‖w‖ₑ * ‖fderiv ℝ b (γ s)‖ₑ := by
      have heq : ε⁻¹ • (b x - b (x - ε • w)) =
          ∫ s in Icc (0 : ℝ) 1, fderiv ℝ b (γ s) w := by
        rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
          ← integral_Icc_eq_integral_Ioc, ← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun s ↦ by
          dsimp only
          rw [← map_smul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul])
      rw [heq]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        mul_comm ‖w‖]
      exact ENNReal.ofReal_mono ((fderiv ℝ b (γ s)).le_opNorm w)
    exact hnorm.trans_eq (lintegral_const_mul' _ _ eNorm_ne_top)
  have hstep_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 - s) • (ε • w)‖ ≤ 1 := fun s hs ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.le]
    have hsw : ε * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
    nlinarith [hs.1, hs.2, norm_nonneg w]
  have hmeas_q :
      AEStronglyMeasurable (fun x ↦ ε⁻¹ • (b x - b (x - ε • w))) (volume.restrict K) :=
    ((hb.continuous.sub (hb.continuous.comp
      (continuous_id.sub continuous_const))).const_smul ε⁻¹).aestronglyMeasurable
  by_cases hptop : p = ⊤
  · subst hptop
    rw [eLpNorm_exponent_top hmeas_q, eLpNorm_exponent_top hfd_cont.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hK_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume.restrict K,
        ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ ≤
          eLpNormEssSup (fderiv ℝ b) (volume.restrict (cthickening 1 K)) := fun s hs ↦ by
      have hcomp := eLpNorm_comp_sub_le_cthickening (K := K) (r := 1) (hstep_le s hs) ⊤
        hfd_cont.aestronglyMeasurable
      have hms : AEStronglyMeasurable (fun x ↦ fderiv ℝ b (x - (1 - s) • (ε • w)))
          (volume.restrict K) :=
        (hfd_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      rw [eLpNorm_exponent_top hms, eLpNorm_exponent_top hfd_cont.aestronglyMeasurable] at hcomp
      exact (eNorm_ae_le_eLpNormEssSup _ _).mono fun x hx ↦ hx.trans hcomp
    have hprod_le : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d)
        ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict K),
        ‖fderiv ℝ b (p.2 - (1 - p.1) • (ε • w))‖ₑ ≤
          eLpNormEssSup (fderiv ℝ b) (volume.restrict (cthickening 1 K)) := by
      have hm_set : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) |
          ‖fderiv ℝ b (p.2 - (1 - p.1) • (ε • w))‖ₑ ≤
            eLpNormEssSup (fderiv ℝ b) (volume.restrict (cthickening 1 K))} :=
        measurableSet_le
          ((hfd_cont.comp (continuous_snd.sub
            ((continuous_const.sub continuous_fst).smul continuous_const))).measurable.eNorm)
          measurable_const
      rw [Measure.ae_prod_iff_ae_ae hm_set]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hK_le s hs
    have hswap := (Measure.measurePreserving_swap
      (μ := volume.restrict K)
      (ν := volume.restrict (Icc (0 : ℝ) 1))).quasiMeasurePreserving.ae hprod_le
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
    refine (hpt x).trans ?_
    have h1 : ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ ≤
        eLpNormEssSup (fderiv ℝ b) (volume.restrict (cthickening 1 K)) := by
      calc ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ
          ≤ ∫⁻ _ in Icc (0 : ℝ) 1,
              eLpNormEssSup (fderiv ℝ b) (volume.restrict (cthickening 1 K)) :=
            lintegral_mono_ae hx
        _ = eLpNormEssSup (fderiv ℝ b) (volume.restrict (cthickening 1 K)) := by
            simp [Real.volume_Icc]
    gcongr
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hptop hp
    have hpr_pos : 0 < p.toReal := zero_lt_one.trans_le hpr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas_q,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hfd_cont.aestronglyMeasurable]
    have hmeas_F : AEMeasurable
        (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) ↦
          ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ)
        ((volume.restrict K).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      (hfd_cont.comp (continuous_fst.sub ((continuous_const.sub continuous_snd).smul
        continuous_const))).measurable.eNorm.aemeasurable
    have hmink := TauCeti.lintegral_Lp_lintegral_le hmeas_F hpr
    have hstep_norm : ∀ s ∈ Icc (0 : ℝ) 1,
        (∫⁻ x in K, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
          (∫⁻ y in cthickening 1 K, ‖fderiv ℝ b y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
      fun s hs ↦ by
        have hcomp := eLpNorm_comp_sub_le_cthickening (K := K) (r := 1) (hstep_le s hs) p
          hfd_cont.aestronglyMeasurable
        have hms : AEStronglyMeasurable (fun x ↦ fderiv ℝ b (x - (1 - s) • (ε • w)))
            (volume.restrict K) :=
          (hfd_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hms,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hfd_cont.aestronglyMeasurable] at hcomp
    calc (∫⁻ x in K, ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∫⁻ x in K, (‖w‖ₑ *
            ∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ) ^ p.toReal) ^
            (1 / p.toReal) := by
          gcongr with x
          exact hpt x
      _ = ‖w‖ₑ * (∫⁻ x in K,
            (∫⁻ s in Icc (0 : ℝ) 1, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ) ^ p.toReal) ^
            (1 / p.toReal) := by
          have hpull : ∀ x : EuclideanSpace ℝ (Fin d),
              (‖w‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1,
                  ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ) ^ p.toReal =
                ‖w‖ₑ ^ p.toReal *
                  (∫⁻ s in Icc (0 : ℝ) 1,
                    ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ) ^ p.toReal :=
            fun x ↦ ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
          simp_rw [hpull]
          rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le eNorm_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
      _ ≤ ‖w‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1,
            (∫⁻ x in K, ‖fderiv ℝ b (x - (1 - s) • (ε • w))‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          gcongr
      _ ≤ ‖w‖ₑ * ∫⁻ _ in Icc (0 : ℝ) 1,
            (∫⁻ y in cthickening 1 K, ‖fderiv ℝ b y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hstep_norm)) _
      _ = ‖w‖ₑ * (∫⁻ y in cthickening 1 K, ‖fderiv ℝ b y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          simp [Real.volume_Icc]

/-- Uniform `L^p(K)` difference-quotient bound for any `W^{1,p}_loc` vector field `(b, Db)` and
all `1 ≤ p ≤ ∞` (thickening radius `2` to absorb smooth mollification of `(b, Db)`). -/
lemma eLpNorm_diffQuot_le_of_hasWeakFDerivOn {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) b Db)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    eLpNorm (fun x ↦ ε⁻¹ • (b x - b (x - ε • w))) p (volume.restrict K) ≤
      ‖w‖ₑ * eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
  have hb_loc : LocallyIntegrable b volume := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn
  have hDb_loc : LocallyIntegrable Db volume :=
    locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv
  set φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking zero_lt_one
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hφ_le : ∀ n : ℕ, (φ n).rOut ≤ 1 := fun n ↦ by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  set b_n : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b
  set Db_n : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Db
  have hbn_eq : ∀ n,
      b_n n = b ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume :=
    fun n ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
  have hDbn_eq : ∀ n,
      Db_n n = Db ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume :=
    fun n ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
  have hbn_cd : ∀ n, ContDiff ℝ 1 (b_n n) := fun n ↦
    hbn_eq n ▸ (φ n).hasCompactSupport_normed.contDiff_convolution_right _ hb_loc
      ((φ n).contDiff_normed (n := 1))
  have hbn_fd : ∀ n, fderiv ℝ (b_n n) = Db_n n := fun n ↦ funext fun x ↦ by
    rw [hbn_eq n, hDbn_eq n]
    exact hb.fderiv_convolution_right hb_loc hDb_loc _ (φ n).contDiff_normed
      (φ n).hasCompactSupport_normed x fun _ _ ↦ trivial
  have hεw : ‖ε • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε.le]; nlinarith [norm_nonneg w]
  have hlim_b : Tendsto (fun n ↦ ∫⁻ y in cthickening 1 K, ‖b_n n y - b y‖ₑ) atTop (𝓝 0) :=
    TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hb_loc hK.cthickening
  have hsub_t : Tendsto (fun n ↦ eLpNorm (b_n n - b) 1
      (volume.restrict (cthickening 1 K))) atTop (𝓝 0) := by
    refine hlim_b.congr fun n ↦ ?_
    have hm : AEStronglyMeasurable (b_n n - b) (volume.restrict (cthickening 1 K)) :=
      (hbn_cd n).continuous.aestronglyMeasurable.sub hb_loc.aestronglyMeasurable.restrict
    exact (eLpNorm_one_eq_lintegral_eNorm hm).symm
  have htend_m : TendstoInMeasure (volume.restrict (cthickening 1 K)) b_n atTop b :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hsub_t
  obtain ⟨ns, _, hns_ae⟩ := htend_m.exists_seq_tendsto_ae
  have hq_ae : ∀ᵐ x ∂volume.restrict K,
      Tendsto (fun k ↦ ε⁻¹ • (b_n (ns k) x - b_n (ns k) (x - ε • w))) atTop
        (𝓝 (ε⁻¹ • (b x - b (x - ε • w)))) := by
    have h1 : ∀ᵐ x ∂volume.restrict K, Tendsto (fun k ↦ b_n (ns k) x) atTop (𝓝 (b x)) :=
      ae_mono (Measure.restrict_mono (self_subset_cthickening K) le_rfl) hns_ae
    have hmap_le : Measure.map (fun x ↦ x - ε • w) (volume.restrict K) ≤
        volume.restrict (cthickening 1 K) := by
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - ε • w)
          volume volume := by
        simpa [sub_eq_add_neg] using
          measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-(ε • w))
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_sub_const (ε • w)) hs,
        Measure.restrict_apply ((measurable_sub_const (ε • w)) hs),
        Measure.restrict_apply hs]
      have hsub : (fun x ↦ x - ε • w) ⁻¹' s ∩ K ⊆
          (fun x ↦ x - ε • w) ⁻¹' (s ∩ cthickening 1 K) := by
        rintro x ⟨hxs, hxK⟩
        refine ⟨hxs, mem_cthickening_of_dist_le (x - ε • w) x 1 K hxK ?_⟩
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hεw
      calc volume ((fun x ↦ x - ε • w) ⁻¹' s ∩ K)
          ≤ volume ((fun x ↦ x - ε • w) ⁻¹' (s ∩ cthickening 1 K)) := measure_mono hsub
        _ = volume (s ∩ cthickening 1 K) :=
            hmp.measure_preimage (hs.inter isClosed_cthickening.measurableSet).nullMeasurableSet
    have hqmp : QuasiMeasurePreserving (fun x ↦ x - ε • w)
        (volume.restrict K) (volume.restrict (cthickening 1 K)) :=
      ⟨(measurable_sub_const (ε • w)).aemeasurable, hmap_le.absolutelyContinuous⟩
    have h2 : ∀ᵐ x ∂volume.restrict K,
        Tendsto (fun k ↦ b_n (ns k) (x - ε • w)) atTop (𝓝 (b (x - ε • w))) :=
      hqmp.ae hns_ae
    filter_upwards [h1, h2] with x hx1 hx2
    exact (hx1.sub hx2).const_smul ε⁻¹
  have hbound_k : ∀ k : ℕ,
      eLpNorm (fun x ↦ ε⁻¹ • (b_n (ns k) x - b_n (ns k) (x - ε • w))) p (volume.restrict K) ≤
        ‖w‖ₑ * eLpNorm Db p (volume.restrict (cthickening 2 K)) := fun k ↦ by
    have hsm := eLpNorm_diffQuot_le_of_contDiff (K := K) (hbn_cd (ns k)) hp hε hε1 hw
    rw [hbn_fd (ns k)] at hsm
    have hconv := eLpNorm_normed_convolution_le_cthickening
      (K := cthickening 1 K) isClosed_cthickening.measurableSet (r := 1)
      (φ (ns k)) (hφ_le (ns k)) hp hDb_loc.aestronglyMeasurable
    have hthick : cthickening 1 (cthickening 1 K) ⊆ cthickening 2 K := by
      have hsub := cthickening_cthickening_subset (δ := 1) (ε := 1) zero_le_one zero_le_one K
      rwa [one_add_one_eq_two] at hsub
    have hmono : eLpNorm Db p (volume.restrict (cthickening 1 (cthickening 1 K))) ≤
        eLpNorm Db p (volume.restrict (cthickening 2 K)) :=
      eLpNorm_mono_measure Db (Measure.restrict_mono hthick le_rfl)
    exact hsm.trans (mul_le_mul_right (hconv.trans hmono) _)
  have hq_meas : AEStronglyMeasurable (fun x ↦ ε⁻¹ • (b x - b (x - ε • w)))
      (volume.restrict K) :=
    (hb_loc.aestronglyMeasurable.restrict.sub
      (hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_right_restrict (ε • w) K))).const_smul ε⁻¹
  exact Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun k ↦ (((hbn_cd (ns k)).continuous.sub ((hbn_cd (ns k)).continuous.comp
      (continuous_id.sub continuous_const))).const_smul ε⁻¹).aestronglyMeasurable)
    _ hq_meas hq_ae |>.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbound_k))

end DiffQuotientLp

section ContCommutatorBounds

/-- Uniform `L^1(K)` commutator bound in `W^{1,p}_loc × L^{p'}` for conjugate `(p, p')` and
`0 < ε ≤ 1`. -/
lemma setLIntegral_enorm_contFriedrichsCommutator_le {d : ℕ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) b Db)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ x in K, ‖contFriedrichsCommutator ε hε b Db u x‖ₑ ≤
      ENNReal.ofReal (contCommutatorConst d) *
        eLpNorm u p' volume * eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
  have hp1 : 1 ≤ p := hpp'.one_le
  have : ENNReal.HolderTriple p' p 1 :=
    ⟨by simpa [add_comm] using hpp'.inv_add_inv_eq_one⟩
  set ρ₁ := (mollifierBump (E := EuclideanSpace ℝ (Fin d)) 1 zero_lt_one).normed volume
  have hb_loc : LocallyIntegrable b volume := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn
  have hDb_loc : LocallyIntegrable Db volume :=
    locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv
  have hqmp := quasiMeasurePreserving_fst_sub_smul (d := d) ε K
  have hqmp_fst := quasiMeasurePreserving_fst_restrict (d := d) K
  set trNorm : ℝ≥0∞ := ‖TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))‖ₑ
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖contFriedrichsCommutator ε hε b Db u x‖ₑ ≤
        (∫⁻ w, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ) +
          ∫⁻ w, ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ := fun x ↦ by
    rw [contFriedrichsCommutator_eq_rescaled]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hmeasA : AEMeasurable
        (fun w ↦ ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ) volume :=
      ((hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_smul_left hε x)).eNorm.mul
        ((aestronglyMeasurable_const.sub
          (hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_smul_left hε x))).const_smul ε⁻¹).eNorm).mul
        (continuous_gradient_mollifierBump_normed 1 zero_lt_one).measurable.eNorm.aemeasurable
    have hsub : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖u (x - ε • w) * (⟪ε⁻¹ • (b x - b (x - ε • w)), ∇ ρ₁ w⟫_ℝ +
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db x) * ρ₁ w)‖ₑ ≤
          ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ +
            ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ :=
      fun w ↦ by
        rw [eNorm_mul]
        refine (mul_le_mul_right ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) _).trans_eq
          (by rw [mul_add, mul_assoc, mul_assoc])
        · rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_mono (norm_inner_le_norm _ _)
        · rw [eNorm_mul]
          gcongr
          dsimp only [trNorm]
          rw [← TauCeti.traceCLM_apply, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_mono
            ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).le_opNorm _)
    exact (lintegral_mono hsub).trans_eq (lintegral_add_left' hmeasA _)
  have hm1 : AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖u (q.1 - ε • q.2)‖ₑ * ‖ε⁻¹ • (b q.1 - b (q.1 - ε • q.2))‖ₑ * ‖∇ ρ₁ q.2‖ₑ)
      ((volume.restrict K).prod volume) :=
    (((hu.comp_quasiMeasurePreserving hqmp).eNorm.mul
      (((hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_fst).sub
        (hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)).const_smul ε⁻¹).eNorm).mul
      (((continuous_gradient_mollifierBump_normed 1 zero_lt_one).comp
        continuous_snd).measurable.eNorm.aemeasurable))
  have hm2 : AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖u (q.1 - ε • q.2)‖ₑ * (trNorm * ‖Db q.1‖ₑ) * ‖ρ₁ q.2‖ₑ)
      ((volume.restrict K).prod volume) :=
    (((hu.comp_quasiMeasurePreserving hqmp).eNorm.mul
      ((hDb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_fst).eNorm.const_mul
        trNorm)).mul
      (((mollifierBump 1 zero_lt_one).continuous_normed.comp
        continuous_snd).measurable.eNorm.aemeasurable))
  have hholder1 : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫⁻ x in K, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ ≤
        ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ * eLpNorm u p' volume *
          eLpNorm Db p (volume.restrict (cthickening 2 K)) := fun w ↦ by
    by_cases hw : ‖w‖ ≤ 1
    · rw [lintegral_mul_const' _ _ eNorm_ne_top]
      have hu_w : AEStronglyMeasurable (fun x ↦ u (x - ε • w)) (volume.restrict K) :=
        hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_right_restrict (ε • w) K)
      have hq_w : AEStronglyMeasurable (fun x ↦ ε⁻¹ • (b x - b (x - ε • w)))
          (volume.restrict K) :=
        (hb_loc.aestronglyMeasurable.restrict.sub
          (hb_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_right_restrict (ε • w) K))).const_smul ε⁻¹
      have hprod_m : AEStronglyMeasurable
          (fun x ↦ ‖u (x - ε • w)‖ * ‖ε⁻¹ • (b x - b (x - ε • w))‖) (volume.restrict K) :=
        hu_w.norm.mul hq_w.norm
      have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ * ‖b‖) 1
        (μ := volume.restrict K) (p := p') (q := p) (r := 1)
        (fun _ _ ↦ hprod_m) hu_w hq_w (ae_of_all _ fun x ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
      rw [eLpNorm_one_eq_lintegral_eNorm hprod_m] at hH
      have hL_eq : (∫⁻ x in K, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ) =
          ∫⁻ x in K, ‖‖u (x - ε • w)‖ * ‖ε⁻¹ • (b x - b (x - ε • w))‖‖ₑ :=
        lintegral_congr fun x ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      have hu_le : eLpNorm (fun x ↦ u (x - ε • w)) p' (volume.restrict K) ≤
          eLpNorm u p' volume := by
        have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - ε • w)
            volume volume := by
          simpa [sub_eq_add_neg] using
            measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-(ε • w))
        calc eLpNorm (fun x ↦ u (x - ε • w)) p' (volume.restrict K)
            ≤ eLpNorm (fun x ↦ u (x - ε • w)) p' volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
          _ = eLpNorm u p' volume := eLpNorm_comp_measurePreserving hu hmp
      have hdq := eLpNorm_diffQuot_le_of_hasWeakFDerivOn hb hK hp1 hε hε1 hw
      calc (∫⁻ x in K, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ) * ‖∇ ρ₁ w‖ₑ
          ≤ (eLpNorm (fun x ↦ u (x - ε • w)) p' (volume.restrict K) *
              eLpNorm (fun x ↦ ε⁻¹ • (b x - b (x - ε • w))) p (volume.restrict K)) *
              ‖∇ ρ₁ w‖ₑ := by
            rw [hL_eq]; exact mul_le_mul_left (by simpa using hH) _
        _ ≤ (eLpNorm u p' volume *
              (‖w‖ₑ * eLpNorm Db p (volume.restrict (cthickening 2 K)))) * ‖∇ ρ₁ w‖ₑ := by
            gcongr
        _ = ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ * eLpNorm u p' volume *
              eLpNorm Db p (volume.restrict (cthickening 2 K)) := by ring
    · obtain ⟨_, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall zero_lt_one
        (by simpa [mem_closedBall_zero_iff] using hw)
      simp [ρ₁, h1]
  have hholder2 : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫⁻ x in K, ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ ≤
        trNorm * ‖ρ₁ w‖ₑ * eLpNorm u p' volume *
          eLpNorm Db p (volume.restrict (cthickening 2 K)) := fun w ↦ by
    have hre : (∫⁻ x in K, ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ) =
        trNorm * ‖ρ₁ w‖ₑ * ∫⁻ x in K, ‖u (x - ε • w)‖ₑ * ‖Db x‖ₑ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
      exact lintegral_congr fun x ↦ by ring
    rw [hre]
    have hu_w : AEStronglyMeasurable (fun x ↦ u (x - ε • w)) (volume.restrict K) :=
      hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_right_restrict (ε • w) K)
    have hDb_m : AEStronglyMeasurable Db (volume.restrict K) :=
      hDb_loc.aestronglyMeasurable.restrict
    have hprod_m : AEStronglyMeasurable (fun x ↦ ‖u (x - ε • w)‖ * ‖Db x‖)
        (volume.restrict K) := hu_w.norm.mul hDb_m.norm
    have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ * ‖b‖) 1
      (μ := volume.restrict K) (p := p') (q := p) (r := 1)
      (fun _ _ ↦ hprod_m) hu_w hDb_m (ae_of_all _ fun x ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
    rw [eLpNorm_one_eq_lintegral_eNorm hprod_m] at hH
    have hL_eq : (∫⁻ x in K, ‖u (x - ε • w)‖ₑ * ‖Db x‖ₑ) =
        ∫⁻ x in K, ‖‖u (x - ε • w)‖ * ‖Db x‖‖ₑ :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hu_le : eLpNorm (fun x ↦ u (x - ε • w)) p' (volume.restrict K) ≤
        eLpNorm u p' volume := by
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - ε • w)
          volume volume := by
        simpa [sub_eq_add_neg] using
          measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-(ε • w))
      calc eLpNorm (fun x ↦ u (x - ε • w)) p' (volume.restrict K)
          ≤ eLpNorm (fun x ↦ u (x - ε • w)) p' volume :=
            eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = eLpNorm u p' volume := eLpNorm_comp_measurePreserving hu hmp
    have hDb_le : eLpNorm Db p (volume.restrict K) ≤
        eLpNorm Db p (volume.restrict (cthickening 2 K)) :=
      eLpNorm_mono_measure Db (Measure.restrict_mono (self_subset_cthickening K) le_rfl)
    calc trNorm * ‖ρ₁ w‖ₑ * ∫⁻ x in K, ‖u (x - ε • w)‖ₑ * ‖Db x‖ₑ
        ≤ trNorm * ‖ρ₁ w‖ₑ * (eLpNorm (fun x ↦ u (x - ε • w)) p' (volume.restrict K) *
            eLpNorm Db p (volume.restrict K)) := by
          rw [hL_eq]; exact mul_le_mul_right (by simpa using hH) _
      _ ≤ trNorm * ‖ρ₁ w‖ₑ *
            (eLpNorm u p' volume * eLpNorm Db p (volume.restrict (cthickening 2 K))) := by
          gcongr
      _ = trNorm * ‖ρ₁ w‖ₑ * eLpNorm u p' volume *
            eLpNorm Db p (volume.restrict (cthickening 2 K)) := by ring
  have hT1 : (∫⁻ x in K, ∫⁻ w, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ) ≤
      (∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) * eLpNorm u p' volume *
        eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
    rw [lintegral_lintegral_swap hm1]
    calc ∫⁻ w, ∫⁻ x in K, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ
        ≤ ∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ * eLpNorm u p' volume *
            eLpNorm Db p (volume.restrict (cthickening 2 K)) := lintegral_mono hholder1
      _ = (∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) * eLpNorm u p' volume *
            eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
          have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) :=
            continuous_eNorm.measurable.mul
              (continuous_gradient_mollifierBump_normed 1 zero_lt_one).measurable.eNorm
          have h1 : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
              ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ * eLpNorm u p' volume) := hm.mul measurable_const
          rw [lintegral_mul_const _ h1, lintegral_mul_const _ hm]
  have hT2 : (∫⁻ x in K, ∫⁻ w, ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ) ≤
      trNorm * eLpNorm u p' volume * eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
    rw [lintegral_lintegral_swap hm2]
    calc ∫⁻ w, ∫⁻ x in K, ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ
        ≤ ∫⁻ w, trNorm * ‖ρ₁ w‖ₑ * eLpNorm u p' volume *
            eLpNorm Db p (volume.restrict (cthickening 2 K)) := lintegral_mono hholder2
      _ = trNorm * (∫⁻ w, ‖ρ₁ w‖ₑ) * eLpNorm u p' volume *
            eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
          have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖ρ₁ w‖ₑ) :=
            (mollifierBump 1 zero_lt_one).continuous_normed.measurable.eNorm
          have h1 : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ trNorm * ‖ρ₁ w‖ₑ) :=
            measurable_const.mul hm
          have h2 : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
              trNorm * ‖ρ₁ w‖ₑ * eLpNorm u p' volume) := h1.mul measurable_const
          rw [lintegral_mul_const _ h2, lintegral_mul_const _ h1, lintegral_const_mul _ hm]
      _ = trNorm * eLpNorm u p' volume * eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
          rw [lintegral_enorm_mollifierBump_one, mul_one]
  calc ∫⁻ x in K, ‖contFriedrichsCommutator ε hε b Db u x‖ₑ
      ≤ ∫⁻ x in K,
          ((∫⁻ w, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ) +
            ∫⁻ w, ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ) := lintegral_mono hpt
    _ = (∫⁻ x in K, ∫⁻ w, ‖u (x - ε • w)‖ₑ * ‖ε⁻¹ • (b x - b (x - ε • w))‖ₑ * ‖∇ ρ₁ w‖ₑ) +
          ∫⁻ x in K, ∫⁻ w, ‖u (x - ε • w)‖ₑ * (trNorm * ‖Db x‖ₑ) * ‖ρ₁ w‖ₑ :=
        lintegral_add_left' hm1.lintegral_prod_right' _
    _ ≤ ((∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) * eLpNorm u p' volume *
            eLpNorm Db p (volume.restrict (cthickening 2 K))) +
          trNorm * eLpNorm u p' volume *
            eLpNorm Db p (volume.restrict (cthickening 2 K)) := add_le_add hT1 hT2
    _ = ((∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) + trNorm) *
          eLpNorm u p' volume * eLpNorm Db p (volume.restrict (cthickening 2 K)) := by ring
    _ = ENNReal.ofReal (contCommutatorConst d) *
          eLpNorm u p' volume * eLpNorm Db p (volume.restrict (cthickening 2 K)) := by
        dsimp only [trNorm]; rw [lintegral_commutatorConst_eq]

end ContCommutatorBounds

end MeasureTheory.ContinuityTransportProof
