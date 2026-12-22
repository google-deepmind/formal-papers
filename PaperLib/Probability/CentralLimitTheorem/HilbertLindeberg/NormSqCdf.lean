module

public import PaperLib.Probability.CentralLimitTheorem.HilbertLindeberg.ArrayClt

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Norm-Squared Distribution Regularity and Pólya Convergence for Hilbert Gaussians

For any nonzero positive trace-class covariance `C ≠ 0` on a separable real Hilbert space `H`,
spectral splitting along a positive eigenvalue `lam > 0` decouples the Gaussian coordinate
`⟪·, e⟫ ~ N(0, lam)` from the orthogonal remainder `R z`, proving that the squared-norm law
`(hilbertGaussian 0 C).map (‖·‖ ^ 2)` is atomless (`NullSingletonClass`), has a continuous
cumulative distribution function vanishing on `(-∞, 0]` and strictly increasing on `[0, ∞)`, and
satisfies Pólya uniform Kolmogorov CDF convergence for Hilbert-space Lindeberg arrays.

## Main declarations

* `ProbabilityTheory.measure_norm_sq_eq_hilbertGaussian`: every sphere `{z : H | ‖z‖ ^ 2 = t}` is
  `hilbertGaussian 0 C`-null when `C ≠ 0`.
* `ProbabilityTheory.nullSingletonClass_map_norm_sq_hilbertGaussian`: atomlessness of
  `(hilbertGaussian 0 C).map (‖·‖ ^ 2)` when `C ≠ 0`.
* `ProbabilityTheory.continuous_cdf_map_norm_sq_hilbertGaussian`,
  `ProbabilityTheory.continuous_measureReal_norm_sq_le_hilbertGaussian`: global continuity of the
  squared-norm CDF.
* `ProbabilityTheory.cdf_map_norm_sq_hilbertGaussian_of_le_zero`: vanishing of the squared-norm CDF
  on `(-∞, 0]`.
* `ProbabilityTheory.strictMonoOn_measureReal_norm_sq_le_hilbertGaussian`,
  `ProbabilityTheory.strictMonoOn_cdf_map_norm_sq_hilbertGaussian`: strict monotonicity of the
  squared-norm CDF on `[0, ∞)`.
* `ProbabilityTheory.tendsto_sSup_abs_measureReal_norm_sq_le_hilbertGaussian`: uniform Kolmogorov
  CDF convergence for squared norms of Hilbert Lindeberg arrays.

## References

* Bruno Ebner, Daniel Hlubinka, *A goodness-of-fit test for the Zeta distribution with unknown
  parameter*, arXiv:2512.24128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

section HilbertNormSqCdf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma exists_eigenvector_pos_of_ne_zero {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) : ∃ (e : H) (lam : ℝ), ‖e‖ = 1 ∧ 0 < lam ∧ C e = lam • e := by
  have hfin : C.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hC_tc
  obtain ⟨s, b, lam, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (C.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hC_pos.isSymmetric
  have hC_apply (i : s) : C (b i) = lam i • b i :=
    congrFun hb_coe i ▸ (hev i).apply_eq_smul
  have hlam_nn (i : s) : 0 ≤ lam i := by
    have hi := hC_pos.re_inner_nonneg_right (b i)
    rw [RCLike.re_to_real, hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at hi
    linarith
  have hex : ∃ i : s, lam i ≠ 0 := by
    by_contra! hall; apply hC_ne; ext x
    have hsum := (b.hasSum_repr x).mapL C
    have hzero : HasSum (fun i : s ↦ C (b.repr x i • b i)) 0 :=
      hasSum_zero.congr_fun fun i ↦ by rw [map_smul, hC_apply i, hall i, zero_smul, smul_zero]
    exact hsum.unique hzero
  obtain ⟨i₀, hi₀⟩ := hex
  exact ⟨b i₀, lam i₀, b.orthonormal.1 i₀, lt_of_le_of_ne (hlam_nn i₀) hi₀.symm, hC_apply i₀⟩

private lemma map_sub_div_sqrt_two_hilbertGaussian {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    ((hilbertGaussian (0 : H) C).prod (hilbertGaussian (0 : H) C)).map
      (fun p : H × H ↦ (√2)⁻¹ • (p.1 - p.2)) = hilbertGaussian (0 : H) C := by
  let μ : Measure H := hilbertGaussian (0 : H) C
  apply Measure.ext_of_charFun; ext t
  have hprod : charFun ((μ.prod μ).map (fun p : H × H ↦ (√2)⁻¹ • (p.1 - p.2))) t =
      charFun μ ((√2)⁻¹ • t) * charFun μ ((-(√2)⁻¹) • t) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hpt (p : H × H) :
        Complex.exp ((⟪(√2)⁻¹ • (p.1 - p.2), t⟫_ℝ : ℂ) * Complex.I) =
          Complex.exp ((⟪p.1, (√2)⁻¹ • t⟫_ℝ : ℂ) * Complex.I) *
            Complex.exp ((⟪p.2, (-(√2)⁻¹) • t⟫_ℝ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      congr 3
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_right, real_inner_smul_right]
      ring
    simp_rw [hpt]
    rw [integral_prod_mul (f := fun x : H ↦ Complex.exp ((⟪x, (√2)⁻¹ • t⟫_ℝ : ℂ) * Complex.I))
      (g := fun y : H ↦ Complex.exp ((⟪y, (-(√2)⁻¹) • t⟫_ℝ : ℂ) * Complex.I)),
      ← charFun_apply, ← charFun_apply]
  rw [hprod, charFun_hilbertGaussian 0 hC_pos hC_tc, charFun_hilbertGaussian 0 hC_pos hC_tc,
    charFun_hilbertGaussian 0 hC_pos hC_tc, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  have hrt2_ne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  push_cast; field_simp [hrt2_ne]; rw [hsq]; ring

private lemma measure_map_clm_ball_zero_pos_hilbertGaussian {C : H →L[ℝ] H}
    (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (T : H →L[ℝ] H) {r : ℝ} (hr : 0 < r) :
    0 < ((hilbertGaussian (0 : H) C).map T) (Metric.ball 0 r) := by
  let μ : Measure H := hilbertGaussian (0 : H) C
  let ν : Measure H := μ.map T
  have hν_self : (ν.prod ν).map (fun p : H × H ↦ (√2)⁻¹ • (p.1 - p.2)) = ν := by
    have hprod_map : (μ.prod μ).map (Prod.map T T) = ν.prod ν :=
      (Measure.map_prod_map μ μ T.measurable T.measurable).symm
    rw [← hprod_map, Measure.map_map (by fun_prop) (by fun_prop),
      show (fun p : H × H ↦ (√2)⁻¹ • (p.1 - p.2)) ∘ Prod.map T T =
        T ∘ (fun p : H × H ↦ (√2)⁻¹ • (p.1 - p.2)) by ext p; simp [map_smul, map_sub],
      ← Measure.map_map T.measurable (by fun_prop),
      map_sub_div_sqrt_two_hilbertGaussian hC_pos hC_tc]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have huniv : (⋃ a ∈ D, Metric.ball a (r / 2)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨a, haD, ha⟩ := Metric.mem_closure_iff.mp (hDd.closure_eq ▸ Set.mem_univ x)
        (r / 2) (half_pos hr)
      exact Set.mem_biUnion haD (Metric.mem_ball.mpr ha)
  obtain ⟨a, ha_pos⟩ : ∃ a : H, 0 < ν (Metric.ball a (r / 2)) := by
    by_contra! hall
    have hzero : ν Set.univ = 0 := by
      rw [← huniv, measure_biUnion_null_iff hDc]; exact fun a _ ↦ le_antisymm (hall a) bot_le
    exact one_ne_zero (measure_univ.symm.trans hzero)
  let B : Set H := Metric.ball a (r / 2)
  have hsub : B ×ˢ B ⊆ (fun p : H × H ↦ (√2)⁻¹ • (p.1 - p.2)) ⁻¹' Metric.ball 0 r := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [B, Metric.mem_ball, dist_eq_norm] at hx hy
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hdiff : ‖x - y‖ < r := by
      rw [show x - y = (x - a) - (y - a) by abel]; linarith [norm_sub_le (x - a) (y - a)]
    have hrt2 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hrt2) (norm_nonneg _)).trans_eq
      (one_mul _)).trans_lt hdiff
  calc
    0 < ν B * ν B := ENNReal.mul_pos ha_pos.ne' ha_pos.ne'
    _ = (ν.prod ν) (B ×ˢ B) := (Measure.prod_prod B B).symm
    _ ≤ (ν.prod ν) ((fun p : H × H ↦ (√2)⁻¹ • (p.1 - p.2)) ⁻¹' Metric.ball 0 r) :=
      measure_mono hsub
    _ = ν (Metric.ball 0 r) := by
      rw [← Measure.map_apply (by fun_prop) Metric.isOpen_ball.measurableSet, hν_self]

private lemma exists_gaussian_split_eigenvector {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) :
    ∃ (v : ℝ≥0) (L₀ : H →L[ℝ] ℝ) (R : H →L[ℝ] H), v ≠ 0 ∧
      IndepFun L₀ R (hilbertGaussian (0 : H) C) ∧
      (hilbertGaussian (0 : H) C).map L₀ = gaussianReal 0 v ∧
      ∀ z : H, ‖z‖ ^ 2 = L₀ z ^ 2 + ‖R z‖ ^ 2 := by
  obtain ⟨e, lam, he, hlam, heig⟩ := exists_eigenvector_pos_of_ne_zero hC_pos hC_tc hC_ne
  let v : ℝ≥0 := ⟨lam, hlam.le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hlam.ne'
  let μ : Measure H := hilbertGaussian (0 : H) C
  let L₀ : H →L[ℝ] ℝ := innerSL ℝ e
  let R : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - L₀.smulRight e
  have hpair : HasGaussianLaw (fun z : H ↦ (L₀ z, R z)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (L₀.prod R)
  have hindep : IndepFun L₀ R μ := by
    refine hpair.indepFun_of_covariance_inner fun u y ↦ ?_
    let w : H := y - ⟪y, e⟫_ℝ • e
    have hew : ⟪e, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one]
      rw [real_inner_comm y e, sub_self]
    have hyR (z : H) : ⟪y, R z⟫_ℝ = ⟪w, z⟫_ℝ := by
      simp only [R, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        L₀, innerSL_apply_apply, w, inner_sub_right, inner_sub_left, real_inner_smul_right,
        real_inner_smul_left]
      rw [real_inner_comm z e]; ring
    have huL (z : H) : ⟪u, L₀ z⟫_ℝ = u * ⟪e, z⟫_ℝ := by simp [L₀, mul_comm]
    simp_rw [huL, hyR]
    rw [covariance_const_mul_left,
      ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := μ)),
      ← inner_centeredCovarianceOperator,
      centeredCovarianceOperator_hilbertGaussian 0 hC_pos hC_tc, heig, real_inner_smul_left, hew,
      mul_zero, mul_zero]
  have hL₀_law : μ.map L₀ = gaussianReal 0 v := by
    have hmean : μ[L₀] = 0 := by
      rw [L₀.integral_comp_id_comm IsGaussian.integrable_id, integral_hilbertGaussian, map_zero]
    have hvar : (Var[L₀; μ]).toNNReal = v := by
      apply NNReal.coe_injective
      have hcov_eq : Var[L₀; μ] = lam := by
        have hmem_e : MemLp (fun z : H ↦ ⟪e, z⟫_ℝ) 2 μ := by
          simpa using (innerSL ℝ e).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
        change Var[fun z : H ↦ ⟪e, z⟫_ℝ; μ] = lam
        rw [← covariance_self hmem_e.aemeasurable,
          ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := μ)),
          ← inner_centeredCovarianceOperator,
          centeredCovarianceOperator_hilbertGaussian 0 hC_pos hC_tc, heig, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      change (Var[L₀; μ]).toNNReal = (v : ℝ)
      rw [hcov_eq, Real.coe_toNNReal lam hlam.le]; rfl
    rw [IsGaussian.map_eq_gaussianReal L₀, hmean, hvar]
  have hnorm (z : H) : ‖z‖ ^ 2 = L₀ z ^ 2 + ‖R z‖ ^ 2 := by
    have he_R : ⟪e, R z⟫_ℝ = 0 := by
      simp only [R, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        L₀, innerSL_apply_apply, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]
    have horth : ⟪L₀ z • e, R z⟫_ℝ = 0 := by
      rw [real_inner_smul_left, he_R, mul_zero]
    have hpyth := @norm_add_sq_real H _ _ (L₀ z • e) (R z)
    rw [show L₀ z • e + R z = z by simp [L₀, R], horth, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs] at hpyth
    linarith
  exact ⟨v, L₀, R, hv, hindep, hL₀_law, hnorm⟩

/-- For a nonzero positive trace-class covariance `C ≠ 0`, every norm-squared level set
`{z : H | ‖z‖ ^ 2 = t}` is `hilbertGaussian 0 C`-null. -/
theorem measure_norm_sq_eq_hilbertGaussian {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) (t : ℝ) : hilbertGaussian (0 : H) C {z : H | ‖z‖ ^ 2 = t} = 0 := by
  obtain ⟨v, L₀, R, hv, hindep, hL₀_law, hnorm⟩ :=
    exists_gaussian_split_eigenvector hC_pos hC_tc hC_ne
  let μ : Measure H := hilbertGaussian (0 : H) C
  let E : Set (ℝ × H) := {p : ℝ × H | p.1 ^ 2 + ‖p.2‖ ^ 2 = t}
  have hE_meas : MeasurableSet E :=
    (isClosed_eq (((continuous_pow 2).comp continuous_fst).add
      ((continuous_pow 2).comp (continuous_norm.comp continuous_snd))) continuous_const)
      |>.measurableSet
  have hpre : {z : H | ‖z‖ ^ 2 = t} = (fun z : H ↦ (L₀ z, R z)) ⁻¹' E := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, hnorm z]
  have hnull : NullSingletonClass (μ.map L₀) := hL₀_law ▸ nullSingletonClass_gaussianReal hv
  rw [show hilbertGaussian (0 : H) C {z : H | ‖z‖ ^ 2 = t} = μ {z : H | ‖z‖ ^ 2 = t} from rfl,
    hpre, ← Measure.map_apply (L₀.measurable.prodMk R.measurable) hE_meas,
    hindep.map_prod_eq_prod_map_map L₀.measurable.aemeasurable R.measurable.aemeasurable,
    Measure.prod_apply_symm hE_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y ↦ ?_)
  have hsub : {x : ℝ | (x, y) ∈ E} ⊆ {√(t - ‖y‖ ^ 2), -√(t - ‖y‖ ^ 2)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, E] at hx
    have hsq : x ^ 2 = √(t - ‖y‖ ^ 2) ^ 2 := by
      linarith [Real.sq_sqrt (show 0 ≤ t - ‖y‖ ^ 2 by linarith [sq_nonneg x])]
    rcases mul_eq_zero.mp (show (x - √(t - ‖y‖ ^ 2)) * (x + √(t - ‖y‖ ^ 2)) = 0 by linarith) with
      h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  exact measure_mono_null hsub ((Set.finite_singleton _).insert _ |>.measure_zero (μ.map L₀))

/-- For a nonzero positive trace-class covariance `C ≠ 0`, the pushforward of `hilbertGaussian 0 C`
under `z ↦ ‖z‖ ^ 2` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_map_norm_sq_hilbertGaussian {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) :
    NullSingletonClass ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2) :=
  ⟨fun t ↦ by rw [Measure.map_apply (by fun_prop) (measurableSet_singleton t)]; exact
    measure_norm_sq_eq_hilbertGaussian hC_pos hC_tc hC_ne t⟩

/-- For a nonzero positive trace-class covariance `C ≠ 0`, the cumulative distribution function of
`(hilbertGaussian 0 C).map (‖·‖ ^ 2)` is continuous everywhere on `ℝ`. -/
theorem continuous_cdf_map_norm_sq_hilbertGaussian {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) : Continuous (cdf ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2)) :=
  have : NullSingletonClass ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2) :=
    nullSingletonClass_map_norm_sq_hilbertGaussian hC_pos hC_tc hC_ne
  Measure.continuous_cdf_of_noAtoms _

/-- For a nonzero positive trace-class covariance `C ≠ 0`, the sublevel probability function
`t ↦ (hilbertGaussian 0 C).real {z : H | ‖z‖ ^ 2 ≤ t}` is continuous everywhere on `ℝ`. -/
theorem continuous_measureReal_norm_sq_le_hilbertGaussian {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) :
    Continuous fun t : ℝ ↦ (hilbertGaussian (0 : H) C).real {z : H | ‖z‖ ^ 2 ≤ t} := by
  have heq : (fun t : ℝ ↦ (hilbertGaussian (0 : H) C).real {z : H | ‖z‖ ^ 2 ≤ t}) =
      cdf ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2) := by
    ext t; rw [Measure.cdf_map (hilbertGaussian (0 : H) C) (fun z : H ↦ ‖z‖ ^ 2) (by fun_prop) t]
    rfl
  rw [heq]; exact continuous_cdf_map_norm_sq_hilbertGaussian hC_pos hC_tc hC_ne

/-- For a nonzero positive trace-class covariance `C ≠ 0`, the cumulative distribution function of
`(hilbertGaussian 0 C).map (‖·‖ ^ 2)` vanishes on `(-∞, 0]`. -/
theorem cdf_map_norm_sq_hilbertGaussian_of_le_zero {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    cdf ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2) t = 0 := by
  rw [Measure.cdf_map (hilbertGaussian (0 : H) C) (fun z : H ↦ ‖z‖ ^ 2) (by fun_prop) t,
    Measure.real, ENNReal.toReal_eq_zero_iff]
  exact Or.inl (measure_mono_null (fun z hz ↦ le_antisymm ((hz : ‖z‖ ^ 2 ≤ t).trans ht)
    (sq_nonneg _)) (measure_norm_sq_eq_hilbertGaussian hC_pos hC_tc hC_ne 0))

/-- For a nonzero positive trace-class covariance `C ≠ 0`, the sublevel probability function
`t ↦ (hilbertGaussian 0 C).real {z : H | ‖z‖ ^ 2 ≤ t}` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_measureReal_norm_sq_le_hilbertGaussian {C : H →L[ℝ] H}
    (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ (hilbertGaussian (0 : H) C).real {z : H | ‖z‖ ^ 2 ≤ t})
      (Set.Ici 0) := by
  obtain ⟨v, L₀, R, hv, hindep, hL₀_law, hnorm⟩ :=
    exists_gaussian_split_eigenvector hC_pos hC_tc hC_ne
  let μ : Measure H := hilbertGaussian (0 : H) C
  intro s hs t ht hst
  have hs_nn : 0 ≤ s := hs
  let δ : ℝ := (t - s) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hst)
  let a : ℝ := √(s + δ / 2)
  let b : ℝ := √(t - δ / 2)
  let r : ℝ := √(δ / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (half_pos hδ)
  have hab : a < b := Real.sqrt_lt_sqrt (by linarith) (by dsimp only [δ]; linarith)
  let A : Set H := L₀ ⁻¹' Set.Ioo a b
  let B : Set H := R ⁻¹' Metric.ball 0 r
  have hA_pos : 0 < μ A := by
    rw [← Measure.map_apply L₀.measurable isOpen_Ioo.measurableSet, hL₀_law]
    have : (gaussianReal 0 v).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
    exact isOpen_Ioo.measure_pos _ ⟨(a + b) / 2, by linarith, by linarith⟩
  have hB_pos : 0 < μ B := by
    rw [← Measure.map_apply R.measurable Metric.isOpen_ball.measurableSet]
    exact measure_map_clm_ball_zero_pos_hilbertGaussian hC_pos hC_tc R hr_pos
  have hAB_pos : 0 < μ (A ∩ B) := by
    rw [hindep.measure_inter_preimage_eq_mul (Set.Ioo a b) (Metric.ball 0 r)
      isOpen_Ioo.measurableSet Metric.isOpen_ball.measurableSet]
    exact ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
  have hAB_sub : A ∩ B ⊆ {z : H | ‖z‖ ^ 2 ≤ t} \ {z : H | ‖z‖ ^ 2 ≤ s} := by
    rintro z ⟨⟨hza, hzb⟩, hzR⟩
    have hL_lo : s + δ / 2 < L₀ z ^ 2 := by
      have h1 := pow_lt_pow_left₀ hza ha_pos.le two_ne_zero
      dsimp only [a] at h1; rwa [Real.sq_sqrt (by linarith)] at h1
    have hR_hi : ‖R z‖ ^ 2 < δ / 2 := by
      simp only [B, Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hzR
      have h1 := pow_lt_pow_left₀ hzR (norm_nonneg _) two_ne_zero
      dsimp only [r] at h1; rwa [Real.sq_sqrt (half_pos hδ).le] at h1
    have hL_hi : L₀ z ^ 2 < t - δ / 2 := by
      have h1 := pow_lt_pow_left₀ hzb (ha_pos.trans hza).le two_ne_zero
      dsimp only [b] at h1; rwa [Real.sq_sqrt (by dsimp only [δ]; linarith)] at h1
    rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, hnorm z]
    exact ⟨by linarith, by linarith [sq_nonneg ‖R z‖]⟩
  have hdiff_pos : 0 < μ.real ({z : H | ‖z‖ ^ 2 ≤ t} \ {z : H | ‖z‖ ^ 2 ≤ s}) :=
    ENNReal.toReal_pos (hAB_pos.trans_le (measure_mono hAB_sub)).ne' (measure_ne_top μ _)
  have hdiff_eq := measureReal_sdiff (μ := μ) (s₁ := {z : H | ‖z‖ ^ 2 ≤ t})
    (s₂ := {z : H | ‖z‖ ^ 2 ≤ s}) (fun _ hz ↦ (hz : ‖_‖ ^ 2 ≤ s).trans hst.le)
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  dsimp only; linarith

/-- For a nonzero positive trace-class covariance `C ≠ 0`, the cumulative distribution function of
`(hilbertGaussian 0 C).map (‖·‖ ^ 2)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_map_norm_sq_hilbertGaussian {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) :
    StrictMonoOn (cdf ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2)) (Set.Ici 0) := by
  have heq : cdf ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2) =
      fun t : ℝ ↦ (hilbertGaussian (0 : H) C).real {z : H | ‖z‖ ^ 2 ≤ t} := by
    ext t; rw [Measure.cdf_map (hilbertGaussian (0 : H) C) (fun z : H ↦ ‖z‖ ^ 2) (by fun_prop) t]
    rfl
  rw [heq]; exact strictMonoOn_measureReal_norm_sq_le_hilbertGaussian hC_pos hC_tc hC_ne

/-- **Pólya uniform Kolmogorov CDF convergence for squared norms**: under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_hilbertGaussian_of_lindeberg` with `C ≠ 0`, the squared
norms `‖∑ m ∈ Finset.range (k n), X n m ω‖ ^ 2` satisfy uniform CDF convergence in the
Kolmogorov metric. -/
theorem tendsto_sSup_abs_measureReal_norm_sq_le_hilbertGaussian
    {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {b : HilbertBasis ι ℝ H} {X : (n : ℕ) → ℕ → Ω n → H} {k : ℕ → ℕ}
    {C : H →L[ℝ] H} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC_ne : C ≠ 0) (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P n = 0) (hlind : IsHilbertLindebergArray b X k P)
    (hcov : ∀ i j : ι, Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ⟪X n m ω, b i⟫_ℝ * ⟪X n m ω, b j⟫_ℝ ∂P n) atTop (𝓝 ⟪C (b i), b j⟫_ℝ))
    (htrace : Tendsto (fun n ↦ ∑ m ∈ Finset.range (k n),
      ∫ ω, ‖X n m ω‖ ^ 2 ∂P n) atTop (𝓝 C.operatorTrace)) :
    Tendsto (fun n ↦ sSup (Set.range fun t : ℝ ↦
      |(P n).real {ω | ‖∑ m ∈ Finset.range (k n), X n m ω‖ ^ 2 ≤ t} -
        (hilbertGaussian (0 : H) C).real {z : H | ‖z‖ ^ 2 ≤ t}|)) atTop (𝓝 0) := by
  have : NullSingletonClass ((hilbertGaussian (0 : H) C).map fun z : H ↦ ‖z‖ ^ 2) :=
    nullSingletonClass_map_norm_sq_hilbertGaussian hC_pos hC_tc hC_ne
  have hX_meas (n : ℕ) : AEMeasurable (fun ω ↦ ‖∑ m ∈ Finset.range (k n), X n m ω‖ ^ 2)
      (P n) :=
    (continuous_norm.pow 2).measurable.comp_aemeasurable <|
      Finset.aemeasurable_fun_sum _ fun m hm ↦ (hlind.memLp n (Finset.mem_range.mp hm)).aemeasurable
  exact (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub hX_meas (by fun_prop)).mp
    (tendstoInDistribution_norm_sq_hilbertGaussian hC_pos hC_tc hindep hmean hlind hcov htrace)

end HilbertNormSqCdf

end ProbabilityTheory
