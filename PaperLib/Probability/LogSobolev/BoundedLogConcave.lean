module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import PaperLib.Probability.LogSobolev.Tensorization

import PaperLib.Probability.LogSobolev.BakryEmery
import PaperLib.Probability.RandomMatrixUniversality.BGG.BakryEmeryLSI
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Bobkov's Bounded-Support Log-Concave Logarithmic Sobolev Theorem

This module proves Bobkov's (1999, Corollary 2.3) logarithmic Sobolev inequality for log-concave
probability measures supported in a closed Euclidean ball on any finite-dimensional real inner
product space `E`, in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Support-interior regularization and quadratic Bakry–Émery tilt**: for any log-concave
   probability measure `μ` supported in `Metric.closedBall 0 r` (`0 ≤ r`), positive finrank forces
   `0 < r` and restricts `μ` to the open convex interior `U := interior (Function.support φ)`
   (`U ⊆ Metric.closedBall 0 r`). Pulling back along `(stdOrthonormalBasis ℝ E).repr.symm ∘
   WithLp.toLp 2` and tilting by `Q(x) = ‖x‖² / (2 r²) ∈ [0, 1 / 2]` yields a `(1 / r²)`-strongly
   convex potential on the open convex domain `Ω ⊆ Fin d → ℝ`.
2. **Bobkov's bounded-support LSI (`exp (1 / 2) * r²` and `5 * r²`)**: applying
   `ProbabilityTheory.bakry_emery_lsi_contDiff` to the quadratically tilted measure yields
   `LogSobolevInequality (r ^ 2)` on `EuclideanSpace ℝ (Fin d)` via
   `PiLp.norm_sq_strongDual_eq_sum`, and Holley–Stroock transfer
   (`MeasureTheory.Measure.LogSobolevInequality.tilted`) restores `μ` with constant
   `Real.exp (1 / 2) * r ^ 2 ≤ 5 * r ^ 2` (corresponding to `10 * r ^ 2` in the un-halved LSI
   convention). Translation covariance extends the bound to arbitrary ball centers.
3. **Concrete witnesses**: uniform probability measures `Convex.uniformBodyMeasure (closedBall c r)`
   and `Convex.uniformBodyMeasure (Set.Icc a b)` satisfy Bobkov's bound, whereas the smooth
   log-concave Gibbs measure `(volume : Measure ℝ).tilted (fun x ↦ -Real.sqrt (1 + x ^ 2))` shows
   that bounded support cannot be dropped.

## Main declarations

* `MeasureTheory.Measure.isLogConcaveMeasure_of_isLogConcaveDensity`: bridge from
  `MeasureTheory.IsLogConcaveDensity` to `MeasureTheory.IsLogConcaveMeasure`.
* `MeasureTheory.Measure.LogSobolevInequality.of_isLogConcaveMeasure_closedBall_zero`,
  `MeasureTheory.Measure.LogSobolevInequality.of_isLogConcaveMeasure_closedBall`,
  `MeasureTheory.Measure.LogSobolevInequality.bobkov_boundedLogConcave_closedBall_zero`,
  `MeasureTheory.Measure.LogSobolevInequality.bobkov_boundedLogConcave_closedBall`,
  `MeasureTheory.Measure.logSobolevConstant_le_of_isLogConcaveMeasure_closedBall`,
  `MeasureTheory.Measure.LogSobolevInequality.of_isLogConcaveDensity_closedBall`:
  Bobkov's bounded-support log-concave logarithmic Sobolev theorem and optimal-constant bound.
* `MeasureTheory.Measure.logSobolevInequality_uniform_closedBall`,
  `MeasureTheory.Measure.logSobolevInequality_uniform_Icc`,
  `MeasureTheory.Measure.isLogConcaveMeasure_tilted_sqrt_one_add_sq`,
  `MeasureTheory.Measure.exists_isLogConcaveMeasure_not_logSobolevInequality`:
  uniform-body positive witnesses and unbounded log-concave sharpness witness.

## References

* Curtis McDonald, Andrew R. Barron, *Rapid Bayesian Computation and Estimation for Neural
  Networks via Log-Concave Coupling*, arXiv:2411.17667 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory.Measure

section BoundedLogConcave

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at h1
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
  exact (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp h1

private lemma exp_half_le_five : Real.exp (1 / 2 : ℝ) ≤ 5 :=
  exp_half_le_two.trans (by norm_num)

private lemma isLogConcaveDensity_of_isLogConcaveMeasure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (hμ : IsLogConcaveMeasure μ) :
    ∃ φ : E → ℝ, IsLogConcaveDensity φ ∧
      μ = volume.withDensity fun x ↦ ENNReal.ofReal (φ x) := by
  obtain ⟨hprob, f, hf_meas, hflc, hμf⟩ := hμ
  obtain ⟨x₀, A, B, _, _, hbound⟩ :=
    IsLogConcaveMeasure.exists_exp_decay_density hprob hflc hμf
  let φ : E → ℝ := fun x ↦ (f x).toReal
  have hf_ne_top (x : E) : f x ≠ ⊤ :=
    ((hbound x).trans_lt ENNReal.ofReal_lt_top).ne
  have hofReal (x : E) : ENNReal.ofReal (φ x) = f x :=
    ENNReal.ofReal_toReal (hf_ne_top x)
  have hlint_one : ∫⁻ x, ENNReal.ofReal (φ x) = 1 := by
    simp_rw [hofReal]
    have hu := hprob.measure_univ
    rwa [hμf, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at hu
  have hφ_int : Integrable φ volume := by
    refine ⟨hf_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun x ↦ ‖φ x‖ₑ) = fun x ↦ ENNReal.ofReal (φ x) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [hnorm, hlint_one]
    exact ENNReal.one_lt_top
  have hφ_integral : ∫ x, φ x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hf_meas.ennreal_toReal.aestronglyMeasurable, hlint_one, ENNReal.toReal_one]
  refine ⟨φ, isLogConcaveDensity_iff.mpr ⟨InformationTheory.isProbabilityDensity_iff.mpr
    ⟨fun _ ↦ ENNReal.toReal_nonneg, hφ_int, hφ_integral⟩, ?_⟩, by simp only [hofReal, hμf]⟩
  simpa only [hofReal] using hflc

/-- Every log-concave probability density `φ` on a finite-dimensional real inner product space `E`
induces a log-concave probability measure `volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))`. -/
theorem isLogConcaveMeasure_of_isLogConcaveDensity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} (hφ : IsLogConcaveDensity φ) :
    IsLogConcaveMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) := by
  rw [isLogConcaveMeasure_def]
  refine ⟨hφ.isProbabilityDensity.isProbabilityMeasure_withDensity,
    fun x ↦ ENNReal.ofReal ((interior (Function.support φ)).indicator φ x),
    hφ.measurable_indicator_interior_support.ennreal_ofReal,
    hφ.logConcave_indicator_interior_support, ?_⟩
  exact withDensity_congr_ae
    (hφ.indicator_interior_support_ae_eq.symm.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)

private lemma sqGradNorm_comp_toLp_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin d → ℝ} (hg : DifferentiableAt ℝ g (WithLp.toLp 2 x)) :
    sqGradNorm (fun y ↦ g (WithLp.toLp 2 y)) x = ‖fderiv ℝ g (WithLp.toLp 2 x)‖ ^ 2 := by
  let toLpCLM : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  have hL_norm (T : ℝ →L[ℝ] ℝ) : ‖T‖ = |T 1| := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg (T 1)) fun u ↦ ?_
      have hTu : T u = u * T 1 := by
        calc T u = T (u • 1) := by rw [smul_eq_mul, mul_one]
          _ = u * T 1 := by rw [map_smul, smul_eq_mul]
      rw [hTu, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    · simpa [Real.norm_eq_abs] using T.le_opNorm (1 : ℝ)
  have hpyth := PiLp.norm_sq_strongDual_eq_sum (L := fderiv ℝ g (WithLp.toLp 2 x))
  rw [hpyth, sqGradNorm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_deriv :
      fderiv ℝ (fun y ↦ g (WithLp.toLp 2 y)) x (Pi.single k 1) =
        ((fderiv ℝ g (WithLp.toLp 2 x)).comp
          (toLpCLM.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) k))) 1 := by
    have hcomp : fderiv ℝ (fun y ↦ g (WithLp.toLp 2 y)) x =
        (fderiv ℝ g (WithLp.toLp 2 x)).comp toLpCLM :=
      (hg.hasFDerivAt.comp x toLpCLM.hasFDerivAt).fderiv
    rw [hcomp]
    simp [toLpCLM]
  rw [hL_norm, sq_abs, hk_deriv]

/-- **Bobkov's bounded-support log-concave logarithmic Sobolev inequality (origin-centered, sharp
`exp (1 / 2) * r ^ 2` constant)**: if `μ` is a log-concave probability measure on a
finite-dimensional real inner product space `E` supported in `Metric.closedBall 0 r` with `0 ≤ r`,
then `μ` satisfies `LogSobolevInequality` with constant `Real.exp (1 / 2) * r ^ 2`. -/
theorem LogSobolevInequality.of_isLogConcaveMeasure_closedBall_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    {r : ℝ} (hr : 0 ≤ r) (hsupp : μ (Metric.closedBall (0 : E) r)ᶜ = 0) :
    μ.LogSobolevInequality (Real.exp (1 / 2) * r ^ 2) := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  by_cases hfin : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin
    exact logSobolevInequality_of_subsingleton μ (Real.exp (1 / 2) * r ^ 2)
  · have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hfin
    have hnontriv : Nontrivial E := Module.finrank_pos_iff.mp hd_pos
    set d : ℕ := Module.finrank ℝ E
    obtain ⟨φ, hφ_lc, hμ_eq⟩ := isLogConcaveDensity_of_isLogConcaveMeasure hμ
    have hr_pos : 0 < r := by
      refine hr.lt_of_ne' fun hr0 ↦ ?_
      subst hr0
      have hcompl : (Metric.closedBall (0 : E) 0)ᶜ = ({0} : Set E)ᶜ := by simp
      rw [hcompl] at hsupp
      have hsing : μ ({0} : Set E) = 0 := by
        rw [hμ_eq, withDensity_apply _ (measurableSet_singleton 0),
          Measure.restrict_eq_zero.mpr (measure_singleton 0), lintegral_zero_measure]
      have huniv : μ Set.univ ≤ μ {0} + μ ({0} : Set E)ᶜ :=
        (measure_mono fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]).trans
          (measure_union_le _ _)
      rw [hprob.measure_univ, hsing, hsupp, add_zero] at huniv
      exact absurd huniv (by simp)
    let U : Set E := interior (Function.support φ)
    let φ₀ : E → ℝ := U.indicator φ
    have hU_open : IsOpen U := isOpen_interior
    have hU_conv : Convex ℝ U := hφ_lc.convex_support.interior
    have hφ₀_meas : Measurable φ₀ := hφ_lc.measurable_indicator_interior_support
    have hμ_eq₀ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (φ₀ x) := by
      rw [hμ_eq]
      refine withDensity_congr_ae ?_
      filter_upwards [hφ_lc.indicator_interior_support_ae_eq] with x hx
      exact congrArg ENNReal.ofReal hx.symm
    have hφ_pos_U : ∀ x ∈ U, 0 < φ x := fun x hx ↦
      lt_of_le_of_ne (hφ_lc.isProbabilityDensity.nonneg x)
        (Ne.symm (Function.mem_support.mp (interior_subset hx)))
    have hU_sub : U ⊆ Metric.closedBall (0 : E) r := by
      intro x hxU
      by_contra hxB
      let W : Set E := U ∩ (Metric.closedBall (0 : E) r)ᶜ
      have hW_open : IsOpen W := hU_open.inter Metric.isClosed_closedBall.isOpen_compl
      have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, hxU, hxB⟩
      have hμW_pos : 0 < μ W := by
        rw [hμ_eq₀, withDensity_apply _ hW_open.measurableSet,
          setLIntegral_pos_iff hφ₀_meas.ennreal_ofReal]
        refine hW_pos.trans_le (measure_mono fun y hy ↦ ⟨Function.mem_support.mpr ?_, hy⟩)
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        dsimp only [φ₀]
        rw [Set.indicator_of_mem hy.1]
        exact hφ_pos_U y hy.1
      exact absurd (hμW_pos.trans_le ((measure_mono Set.inter_subset_right).trans hsupp.le))
        (lt_irrefl 0)
    let b := stdOrthonormalBasis ℝ E
    let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b.repr
    let μ_E : Measure (EuclideanSpace ℝ (Fin d)) := μ.map e
    have hμE_prob : IsProbabilityMeasure μ_E :=
      (isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr hprob
    rw [← logSobolevInequality_map_linearIsometryEquiv_iff e]
    change μ_E.LogSobolevInequality (Real.exp (1 / 2) * r ^ 2)
    have hμE_eq : μ_E = volume.withDensity fun y ↦ ENNReal.ofReal (φ₀ (e.symm y)) := by
      let e_meas : E ≃ᵐ EuclideanSpace ℝ (Fin d) := e.toHomeomorph.toMeasurableEquiv
      have he_eq : (e : E → EuclideanSpace ℝ (Fin d)) = e_meas := rfl
      have he_symm_eq : (e.symm : EuclideanSpace ℝ (Fin d) → E) = e_meas.symm := rfl
      have he_mp : (volume : Measure E).map e_meas = volume := e.measurePreserving.map_eq
      dsimp only [μ_E]
      rw [hμ_eq₀, he_eq, e_meas.map_withDensity, he_mp]
      simp only [he_symm_eq]
    let Q_E : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / (2 * r ^ 2)) * ‖y‖ ^ 2
    have hQE_cont : Continuous Q_E := by fun_prop
    have hexp_QE : Integrable (fun y ↦ Real.exp (-Q_E y)) μ_E := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp hQE_cont.neg).aestronglyMeasurable 1 (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hnn : 0 ≤ Q_E y := by dsimp only [Q_E]; positivity
      linarith
    let ν_Q : Measure (EuclideanSpace ℝ (Fin d)) := μ_E.tilted (fun y ↦ -Q_E y)
    have hνQ_prob : IsProbabilityMeasure ν_Q := isProbabilityMeasure_tilted hexp_QE
    have hνQ_tilt : ν_Q.tilted Q_E = μ_E := by
      dsimp only [ν_Q]
      rw [tilted_tilted hexp_QE Q_E,
        show (fun x ↦ -Q_E x) + Q_E = 0 from funext fun _ ↦ neg_add_cancel _, tilted_zero]
    have hμE_supp : ∀ᵐ y ∂μ_E, e.symm y ∈ U := by
      have hm : MeasurableSet {a : EuclideanSpace ℝ (Fin d) | e.symm a ∉ U} :=
        (hU_open.preimage e.symm.continuous).measurableSet.compl
      rw [ae_iff, hμE_eq, withDensity_apply _ hm]
      have hzero : ∀ y ∈ {a : EuclideanSpace ℝ (Fin d) | e.symm a ∉ U},
          ENNReal.ofReal (φ₀ (e.symm y)) = 0 := fun y hy ↦ by
        dsimp only [φ₀]
        rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun hm hzero]
      simp
    have hQE_Icc_μE : ∀ᵐ y ∂μ_E, Q_E y ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      filter_upwards [hμE_supp] with y hyU
      have hyB : ‖e.symm y‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hyU
      have hynorm : ‖y‖ ^ 2 ≤ r ^ 2 := by
        rw [← e.symm.norm_map y]
        exact pow_le_pow_left₀ (norm_nonneg _) hyB 2
      refine ⟨by dsimp only [Q_E]; positivity, ?_⟩
      dsimp only [Q_E]
      calc (1 / (2 * r ^ 2)) * ‖y‖ ^ 2 ≤ (1 / (2 * r ^ 2)) * r ^ 2 :=
            mul_le_mul_of_nonneg_left hynorm (by positivity)
        _ = 1 / 2 := by field_simp [hr_pos.ne']
    have hQE_Icc_νQ : ∀ᵐ y ∂ν_Q, Q_E y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      (tilted_absolutelyContinuous μ_E (fun y ↦ -Q_E y)).ae_le hQE_Icc_μE
    let toLpMeas : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
      MeasurableEquiv.toLp 2 (Fin d → ℝ)
    let T : (Fin d → ℝ) → E := fun x ↦ e.symm (WithLp.toLp 2 x)
    let Ω : Set (Fin d → ℝ) := T ⁻¹' U
    have hT_cont : Continuous T :=
      e.symm.continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
    have hΩ_open : IsOpen Ω := hU_open.preimage hT_cont
    have hΩ_conv : Convex ℝ Ω := by
      let T_lin : (Fin d → ℝ) →ₗ[ℝ] E :=
        e.symm.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
      exact hU_conv.linear_preimage T_lin
    let Z : ℝ := ∫ y, Real.exp (-Q_E y) ∂μ_E
    have hZ_pos : 0 < Z := integral_exp_pos hexp_QE
    let V : (Fin d → ℝ) → ℝ := fun x ↦
      -Real.log (φ₀ (T x)) + Q_E (WithLp.toLp 2 x) + Real.log Z
    have hV_meas : Measurable V :=
      ((Real.measurable_log.comp (hφ₀_meas.comp hT_cont.measurable)).neg.add
        (hQE_cont.measurable.comp (WithLp.measurable_toLp 2 _))).add measurable_const
    have hV_sc : ProbabilityTheory.IsStronglyConvexOn Ω V (1 / r ^ 2) := by
      have hV0_sc : ProbabilityTheory.IsStronglyConvexOn Ω
          (fun x ↦ -Real.log (φ₀ (T x))) 0 := by
        rw [ProbabilityTheory.isStronglyConvexOn_def]
        intro x hx y hy θ hθ
        have hz : (1 - θ) • x + θ • y ∈ Ω :=
          hΩ_conv hx hy (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
        have hT_aff : T ((1 - θ) • x + θ • y) = (1 - θ) • T x + θ • T y := by
          dsimp only [T]
          rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul,
            e.symm.map_add, e.symm.map_smul, e.symm.map_smul]
        have hconc := (isLogConcaveDensity_iff_concaveOn_log.mp hφ_lc).2.2.2
          (interior_subset (show T x ∈ U from hx))
          (interior_subset (show T y ∈ U from hy)) (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
        simp only [Function.comp_apply, smul_eq_mul, ← hT_aff] at hconc
        dsimp only [φ₀]
        rw [Set.indicator_of_mem (show T ((1 - θ) • x + θ • y) ∈ U from hz),
          Set.indicator_of_mem (show T x ∈ U from hx),
          Set.indicator_of_mem (show T y ∈ U from hy)]
        linarith
      have hQ_eq : (fun x : Fin d → ℝ ↦ Q_E (WithLp.toLp 2 x)) =
          fun x ↦ (1 / (2 * r ^ 2)) * ∑ k : Fin d, (x k - (0 : Fin d → ℝ) k) ^ 2 := by
        ext x
        simp only [Q_E, Pi.zero_apply, sub_zero, EuclideanSpace.real_norm_sq_eq]
      have hQ_sc : ProbabilityTheory.IsStronglyConvexOn Ω
          (fun x ↦ Q_E (WithLp.toLp 2 x)) (1 / r ^ 2) := by
        rw [hQ_eq]
        have h := ProbabilityTheory.isStronglyConvexOn_sum_sq_sub Ω (0 : Fin d → ℝ)
          (a := 1 / (2 * r ^ 2))
        simpa only [show 2 * (1 / (2 * r ^ 2)) = 1 / r ^ 2 by field_simp [hr_pos.ne']] using h
      have hVQ := hV0_sc.add hQ_sc
      rw [zero_add] at hVQ
      exact hVQ.add_const (a := Real.log Z)
    let μ_Q : Measure (Fin d → ℝ) := ν_Q.map toLpMeas.symm
    have hμQ_prob : IsProbabilityMeasure μ_Q :=
      (isProbabilityMeasure_map_iff toLpMeas.symm.measurable.aemeasurable).mpr hνQ_prob
    have hμQ_eq : μ_Q =
        (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
      have hνQ_dens : ν_Q = volume.withDensity fun y ↦
          ENNReal.ofReal (φ₀ (e.symm y)) * ENNReal.ofReal (Real.exp (-Q_E y) / Z) := by
        have hZ_eq : ∫ y, Real.exp (-Q_E y) ∂μ_E = Z := rfl
        dsimp only [ν_Q, Measure.tilted]
        rw [hZ_eq, hμE_eq]
        exact (withDensity_mul volume
          (hφ₀_meas.comp e.symm.continuous.measurable).ennreal_ofReal
          ((Real.continuous_exp.comp hQE_cont.neg).div_const Z).measurable.ennreal_ofReal).symm
      have hμQ_dens : μ_Q = volume.withDensity fun x ↦
          ENNReal.ofReal (φ₀ (T x)) * ENNReal.ofReal (Real.exp (-Q_E (WithLp.toLp 2 x)) / Z) := by
        dsimp only [μ_Q]
        rw [hνQ_dens, toLpMeas.symm.map_withDensity,
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).map_eq]
        rfl
      rw [hμQ_dens, ← withDensity_indicator hΩ_open.measurableSet]
      congr 1
      ext x
      by_cases hx : x ∈ Ω
      · have hpos : 0 < φ₀ (T x) := by
          dsimp only [φ₀]
          rw [Set.indicator_of_mem (show T x ∈ U from hx)]
          exact hφ_pos_U (T x) hx
        rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul hpos.le]
        congr 1
        dsimp only [V]
        rw [show -(-Real.log (φ₀ (T x)) + Q_E (WithLp.toLp 2 x) + Real.log Z) =
            Real.log (φ₀ (T x)) + (-Q_E (WithLp.toLp 2 x) - Real.log Z) by ring,
          Real.exp_add, Real.exp_log hpos, Real.exp_sub, Real.exp_log hZ_pos]
      · have h0 : φ₀ (T x) = 0 := by
          dsimp only [φ₀]
          exact Set.indicator_of_notMem (show T x ∉ U from hx) _
        rw [Set.indicator_of_notMem hx, h0, ENNReal.ofReal_zero, zero_mul]
    have hνQ_eq_map : ν_Q = μ_Q.map toLpMeas := by
      dsimp only [μ_Q]
      rw [Measure.map_map toLpMeas.measurable toLpMeas.symm.measurable]
      simp
    have hνQ_lsi : ν_Q.LogSobolevInequality (r ^ 2) := by
      rw [LogSobolevInequality_def]
      intro g hg hdg hg2 hg2log
      let f : (Fin d → ℝ) → ℝ := fun x ↦ g (WithLp.toLp 2 x)
      have htoLp_c1 : ContDiff ℝ 1 (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff
      have hf_c1 : ContDiff ℝ 1 f := (hg.of_le (by simp)).comp htoLp_c1
      have hemb : MeasurableEmbedding (toLpMeas : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
        toLpMeas.measurableEmbedding
      have hf2_int : Integrable (fun x ↦ f x ^ 2) μ_Q := by
        rw [hνQ_eq_map] at hg2
        exact hemb.integrable_map_iff.mp hg2
      have hfent_int : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ_Q := by
        rw [hνQ_eq_map] at hg2log
        exact hemb.integrable_map_iff.mp hg2log
      have hsq_eq (x : Fin d → ℝ) :
          ProbabilityTheory.sqGradNorm f x = ‖fderiv ℝ g (WithLp.toLp 2 x)‖ ^ 2 :=
        sqGradNorm_comp_toLp_eq (hg.differentiable (by simp) _)
      have hgrad_int : Integrable (ProbabilityTheory.sqGradNorm f) μ_Q := by
        have hdg_sq : Integrable (fun y ↦ ‖fderiv ℝ g y‖ ^ 2) (μ_Q.map toLpMeas) := by
          rw [← hνQ_eq_map]
          exact hdg.integrable_sq
        exact (hemb.integrable_map_iff.mp hdg_sq).congr (ae_of_all _ fun x ↦ (hsq_eq x).symm)
      have hbe := ProbabilityTheory.bakry_emery_lsi_contDiff hΩ_open hΩ_conv hV_meas
        (by positivity : 0 < 1 / r ^ 2) hV_sc hμQ_eq hf_c1 hf2_int hfent_int hgrad_int
      have hent_eq : ν_Q.entropy (fun y ↦ g y ^ 2) = μ_Q.entropy (fun x ↦ f x ^ 2) := by
        rw [hνQ_eq_map, entropy_map hemb]
        rfl
      have henergy_eq : ∫ x, ProbabilityTheory.sqGradNorm f x ∂μ_Q =
          ∫ y, ‖fderiv ℝ g y‖ ^ 2 ∂ν_Q := by
        rw [hνQ_eq_map, hemb.integral_map]
        exact integral_congr_ae (ae_of_all _ fun x ↦ hsq_eq x)
      rw [hent_eq, entropy_def, ← henergy_eq]
      calc ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ_Q -
            (∫ x, f x ^ 2 ∂μ_Q) * Real.log (∫ x, f x ^ 2 ∂μ_Q)
          ≤ (2 / (1 / r ^ 2)) * ∫ x, ProbabilityTheory.sqGradNorm f x ∂μ_Q := hbe
        _ = 2 * r ^ 2 * ∫ x, ProbabilityTheory.sqGradNorm f x ∂μ_Q := by
            rw [div_div_eq_mul_div, div_one]
    have hμE_lsi := hνQ_lsi.tilted (sq_nonneg r) hQE_cont.aestronglyMeasurable hQE_Icc_νQ
    rw [hνQ_tilt, sub_zero] at hμE_lsi
    exact hμE_lsi

/-- **Bobkov's bounded-support log-concave logarithmic Sobolev inequality (arbitrary center, sharp
`exp (1 / 2) * r ^ 2` constant)**: if `μ` is a log-concave probability measure on `E` supported in
`Metric.closedBall c r` with `0 ≤ r`, then `μ` satisfies `LogSobolevInequality` with constant
`Real.exp (1 / 2) * r ^ 2`. -/
theorem LogSobolevInequality.of_isLogConcaveMeasure_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hsupp : μ (Metric.closedBall c r)ᶜ = 0) :
    μ.LogSobolevInequality (Real.exp (1 / 2) * r ^ 2) := by
  let ν : Measure E := μ.map (fun x ↦ (-c) + x)
  have hν_lc : IsLogConcaveMeasure ν := hμ.map_add_left (-c)
  have hν_supp : ν (Metric.closedBall (0 : E) r)ᶜ = 0 := by
    dsimp only [ν]
    rw [Measure.map_apply (measurable_const_add (-c))
      Metric.isClosed_closedBall.measurableSet.compl]
    have hpre : (fun x : E ↦ (-c) + x) ⁻¹' (Metric.closedBall (0 : E) r)ᶜ =
        (Metric.closedBall c r)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm,
        sub_zero, show (-c) + x = x - c by abel]
    rwa [hpre]
  have hν_lsi := LogSobolevInequality.of_isLogConcaveMeasure_closedBall_zero hν_lc hr hν_supp
  have hμ_eq : ν.map (fun x ↦ c + x) = μ := by
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_add c) (measurable_const_add (-c))]
    have hcomp : ((fun x : E ↦ c + x) ∘ (fun x : E ↦ (-c) + x)) = id :=
      funext fun x ↦ by simp only [Function.comp_apply, id_eq, add_neg_cancel_left]
    rw [hcomp, Measure.map_id]
  rw [← hμ_eq, logSobolevInequality_map_add_left_iff]
  exact hν_lsi

/-- **Bobkov's bounded-support log-concave logarithmic Sobolev inequality (origin-centered,
`5 * r ^ 2` form, corresponding to `10 * r ^ 2` in the un-halved LSI convention)**. -/
theorem LogSobolevInequality.bobkov_boundedLogConcave_closedBall_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    {r : ℝ} (hr : 0 ≤ r) (hsupp : μ (Metric.closedBall (0 : E) r)ᶜ = 0) :
    μ.LogSobolevInequality (5 * r ^ 2) :=
  (LogSobolevInequality.of_isLogConcaveMeasure_closedBall_zero hμ hr hsupp).mono
    (mul_le_mul_of_nonneg_right exp_half_le_five (sq_nonneg r))

/-- **Bobkov's bounded-support log-concave logarithmic Sobolev inequality (arbitrary center,
`5 * r ^ 2` form, corresponding to `10 * r ^ 2` in the un-halved LSI convention)**. -/
theorem LogSobolevInequality.bobkov_boundedLogConcave_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hsupp : μ (Metric.closedBall c r)ᶜ = 0) :
    μ.LogSobolevInequality (5 * r ^ 2) :=
  (LogSobolevInequality.of_isLogConcaveMeasure_closedBall hμ hr hsupp).mono
    (mul_le_mul_of_nonneg_right exp_half_le_five (sq_nonneg r))

/-- **Optimal logarithmic Sobolev constant bound for bounded-support log-concave measures**:
`logSobolevConstant μ ≤ ENNReal.ofReal (5 * r ^ 2)`. -/
theorem logSobolevConstant_le_of_isLogConcaveMeasure_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hsupp : μ (Metric.closedBall c r)ᶜ = 0) :
    logSobolevConstant μ ≤ ENNReal.ofReal (5 * r ^ 2) := by
  let C : ℝ≥0 := ⟨5 * r ^ 2, by positivity⟩
  exact (LogSobolevInequality.bobkov_boundedLogConcave_closedBall hμ hr hsupp :
    μ.LogSobolevInequality C).logSobolevConstant_le.trans_eq
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm

/-- **Density form of Bobkov's bounded-support log-concave LSI**: if `φ : E → ℝ` satisfies
`IsLogConcaveDensity φ` and vanishes outside `Metric.closedBall c r` (`0 ≤ r`), then
`volume.withDensity (fun x ↦ ENNReal.ofReal (φ x))` satisfies `LogSobolevInequality` with constant
`Real.exp (1 / 2) * r ^ 2`. -/
theorem LogSobolevInequality.of_isLogConcaveDensity_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} (hφ : IsLogConcaveDensity φ)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ x : E, φ x ≠ 0 → x ∈ Metric.closedBall c r) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)).LogSobolevInequality
      (Real.exp (1 / 2) * r ^ 2) := by
  refine LogSobolevInequality.of_isLogConcaveMeasure_closedBall (c := c)
    (isLogConcaveMeasure_of_isLogConcaveDensity hφ) hr ?_
  rw [withDensity_apply _ (Metric.isClosed_closedBall (x := c) (ε := r)).measurableSet.compl]
  have hzero : ∀ x ∈ (Metric.closedBall c r)ᶜ, ENNReal.ofReal (φ x) = 0 := fun x hx ↦ by
    have hx0 : φ x = 0 := by_contra fun hne ↦ hx (hsupp x hne)
    simp [hx0]
  rw [setLIntegral_congr_fun
    (Metric.isClosed_closedBall (x := c) (ε := r)).measurableSet.compl hzero]
  simp

end BoundedLogConcave

section Witnesses

/-- **Positive witness on general `E`**: the uniform probability measure
`Convex.uniformBodyMeasure (Metric.closedBall c r)` (`0 < r`) satisfies `LogSobolevInequality`
with constant `5 * r ^ 2`. -/
theorem logSobolevInequality_uniform_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : E) {r : ℝ} (hr : 0 < r) :
    (Convex.uniformBodyMeasure (Metric.closedBall c r)).LogSobolevInequality (5 * r ^ 2) := by
  have hint : (interior (Metric.closedBall c r)).Nonempty :=
    ⟨c, interior_mono Metric.ball_subset_closedBall
      (by rw [(Metric.isOpen_ball (x := c) (ε := r)).interior_eq]; exact Metric.mem_ball_self hr)⟩
  have hlc := (convex_closedBall c r).isLogConcaveMeasure_uniformBodyMeasure
    (isCompact_closedBall c r) hint
  refine LogSobolevInequality.bobkov_boundedLogConcave_closedBall (c := c) hlc hr.le ?_
  rw [Convex.uniformBodyMeasure_def, smul_apply,
    Measure.restrict_apply (Metric.isClosed_closedBall (x := c) (ε := r)).measurableSet.compl,
    Set.compl_inter_self, measure_empty, smul_zero]

/-- **Positive witness on `ℝ`**: for `a < b`, the uniform probability measure
`Convex.uniformBodyMeasure (Set.Icc a b)` satisfies `LogSobolevInequality` with constant
`5 * ((b - a) / 2) ^ 2`. -/
theorem logSobolevInequality_uniform_Icc {a b : ℝ} (hab : a < b) :
    (Convex.uniformBodyMeasure (Set.Icc a b)).LogSobolevInequality (5 * ((b - a) / 2) ^ 2) := by
  have heq : Metric.closedBall ((a + b) / 2) ((b - a) / 2) = Set.Icc a b := by
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> ring
  rw [← heq]
  exact logSobolevInequality_uniform_closedBall ((a + b) / 2) (by linarith)

/-- The smooth strictly log-concave Gibbs measure
`(volume : Measure ℝ).tilted (fun x ↦ -√(1 + x ^ 2))` is a log-concave probability measure. -/
theorem isLogConcaveMeasure_tilted_sqrt_one_add_sq :
    IsLogConcaveMeasure ((volume : Measure ℝ).tilted (fun x ↦ -√(1 + x ^ 2))) := by
  let μ : Measure ℝ := (volume : Measure ℝ).tilted (fun x ↦ -√(1 + x ^ 2))
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_tilted_sqrt_one_add_sq
  let Z : ℝ := ∫ x : ℝ, Real.exp (-√(1 + x ^ 2))
  have hZ_ne0 : Z ≠ 0 := by
    intro hZ
    have huniv : μ Set.univ = 0 := by
      change ((volume : Measure ℝ).tilted (fun x ↦ -√(1 + x ^ 2))) Set.univ = 0
      rw [Measure.tilted, show (∫ x : ℝ, Real.exp (-√(1 + x ^ 2))) = Z from rfl, hZ]
      simp
    exact one_ne_zero (hprob.measure_univ.symm.trans huniv)
  have hZ_pos : 0 < Z := lt_of_le_of_ne
    (integral_nonneg fun x ↦ (Real.exp_pos _).le) hZ_ne0.symm
  have hU_cinf : ContDiff ℝ 2 (fun x : ℝ ↦ √(1 + x ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity
  have hU_d2 (x : ℝ) : 0 ≤ deriv (deriv (fun t : ℝ ↦ √(1 + t ^ 2))) x := by
    have hsqrt_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ √(1 + s ^ 2)) (t / √(1 + t ^ 2)) t :=
      ((((hasDerivAt_id t).pow 2).const_add (1 : ℝ)).sqrt (by dsimp; positivity)).congr_deriv
        (by dsimp; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)).ne'])
    have hd2 : HasDerivAt (fun t : ℝ ↦ t / √(1 + t ^ 2))
        ((1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2))) / √(1 + x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div (hsqrt_d x) (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show deriv (fun t ↦ √(1 + t ^ 2)) = fun t ↦ t / √(1 + t ^ 2) from
        funext fun t ↦ (hsqrt_d t).deriv, hd2.deriv]
    have hpos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hnum : 0 ≤ 1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2)) := by
      rw [one_mul, sub_nonneg, mul_div_assoc', ← sq, div_le_iff₀ hpos, ← sq,
        Real.sq_sqrt (by positivity)]
      linarith
    exact div_nonneg hnum (sq_nonneg _)
  have hconv : ConvexOn ℝ univ (fun x : ℝ ↦ √(1 + x ^ 2)) := by
    have hsc := strongConvexOn_univ_of_deriv2_ge hU_cinf hU_d2
    rw [strongConvexOn_iff_convex] at hsc
    simpa using hsc
  have hconc : ConcaveOn ℝ univ (fun x : ℝ ↦ -√(1 + x ^ 2)) := hconv.neg
  have hflc : TauCeti.LogConcave
      (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-√(1 + x ^ 2)) / Z)) := by
    have hsplit :
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-√(1 + x ^ 2)) / Z)) =
          (fun _ ↦ ENNReal.ofReal Z⁻¹) *
            (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-√(1 + x ^ 2)))) := by
      ext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), div_eq_inv_mul]
    rw [hsplit]
    exact (TauCeti.logConcave_const _).mul (TauCeti.logConcave_ofReal_exp_iff.mpr hconc)
  rw [isLogConcaveMeasure_def]
  refine ⟨hprob, fun x ↦ ENNReal.ofReal (Real.exp (-√(1 + x ^ 2)) / Z),
    by fun_prop, hflc, rfl⟩

/-- **Sharpness witness**: bounded support cannot be dropped in Bobkov's theorem — there exists a
log-concave probability measure on `ℝ` (namely `volume.tilted (fun x ↦ -√(1 + x ^ 2))`) that fails
`LogSobolevInequality C` for every `C : ℝ`. -/
theorem exists_isLogConcaveMeasure_not_logSobolevInequality :
    ∃ μ : Measure ℝ, IsLogConcaveMeasure μ ∧ ∀ C : ℝ, ¬ μ.LogSobolevInequality C :=
  ⟨(volume : Measure ℝ).tilted (fun x ↦ -√(1 + x ^ 2)),
    isLogConcaveMeasure_tilted_sqrt_one_add_sq,
    not_logSobolevInequality_tilted_sqrt_one_add_sq⟩

end Witnesses

end MeasureTheory.Measure
