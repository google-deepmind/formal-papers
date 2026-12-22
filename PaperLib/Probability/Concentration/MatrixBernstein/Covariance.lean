module

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Matrix.Realify

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Complex Matrix Bernstein via Realification and Hilbert-Space Sample Covariance Concentration

This module extends `PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic` to arbitrary
`RCLike` scalars ($\mathbb{R}$ or $\mathbb{C}$) and proves dimension-free operator-norm
concentration for sample covariance operators on Euclidean and Hilbert spaces (Moeller–Ullrich
2021, Proposition 3.8):

1. **Realification bridges (`Matrix`)**: `Matrix.trace_realify_eq_two_mul_re`,
   `Matrix.le_realify_iff`, and `Matrix.l2_opNorm_realify`.
2. **Effective-variance intrinsic Matrix Bernstein (`Matrix`)**:
   `Matrix.PosSemidef.trace_exp_smul_sub_one_le_of_norm_le`,
   `Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf_effective`,
   `Matrix.intrinsic_matrix_bernstein_norm_effective_real` (prefactor `4 * (V.trace / v)`), and
   `Matrix.intrinsic_matrix_bernstein_norm_effective` over `[RCLike 𝕜]` via `Matrix.realify`
   (prefactor `8 * (RCLike.re V.trace / v)`), requiring `2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)`
   without any `1 ≤ V.intrinsicDim` lower bound.
3. **Hilbert-space sample covariance concentration (`ProbabilityTheory`)**:
   Using Mathlib's canonical `InnerProductSpace.rankOne 𝕜 x x`, strict operator-norm concentration
   at threshold `s = max ((21 * β * Real.log m / m) * M) ‖S‖` with failure probability strictly
   below `2 ^ (3 / 4) * m ^ (1 - β)` (`3 ≤ m`, `1 < β`, a.s. `‖X i ω‖ ^ 2 ≤ M`) on Euclidean
   spaces, arbitrary Hilbert spaces with finite-range sampling, and general separable Hilbert
   spaces, plus `t > 0` exponential-confidence reparameterizations.
4. **Concrete positive and sharpness witnesses on `Fin 2`**.

## Main declarations

* `Matrix.trace_realify_eq_two_mul_re`, `Matrix.le_realify_iff`
* `Matrix.PosSemidef.trace_exp_smul_sub_one_le_of_norm_le`,
  `Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf_effective`,
  `Matrix.intrinsic_matrix_bernstein_norm_effective_real`,
  `Matrix.intrinsic_matrix_bernstein_norm_effective`
* `ProbabilityTheory.probReal_sampleCovariance_sub_gt_lt_euclidean`,
  `ProbabilityTheory.probReal_sampleCovariance_sub_le_euclidean`,
  `ProbabilityTheory.probReal_sampleCovariance_sub_gt_lt_of_finiteRange`,
  `ProbabilityTheory.probReal_sampleCovariance_sub_le_of_finiteRange`,
  `ProbabilityTheory.probReal_sampleCovariance_sub_le_of_finiteRange_exp`,
  `ProbabilityTheory.probReal_sampleCovariance_sub_gt_lt`,
  `ProbabilityTheory.probReal_sampleCovariance_sub_le`,
  `ProbabilityTheory.probReal_sampleCovariance_sub_le_exp`
* `Matrix.realify_norm_trace_witness_fin_two`,
  `Matrix.not_intrinsic_matrix_bernstein_norm_effective_of_zero_threshold`,
  `ProbabilityTheory.sampleCovariance_concentration_witness_fin_two`,
  `ProbabilityTheory.not_sampleCovariance_concentration_without_norm_bound`

## References

* Felix Bartel, Alexander D. Gilbert, Frances Y. Kuo, Ian H. Sloan, *Minimal Subsampled Rank-1
  Lattices for Multivariate Approximation with Optimal Convergence Rate*, arXiv:2506.07729
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset InnerProductSpace MeasureTheory NormedSpace ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Realification Trace, Loewner Order, and Spectral Norm Bridges -/

namespace Matrix

/-- The trace of `A.realify` for a square matrix over an `RCLike` field is twice the real part of
`A.trace`. -/
@[simp]
theorem trace_realify_eq_two_mul_re {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] (A : Matrix d d 𝕜) :
    A.realify.trace = 2 * RCLike.re A.trace := by
  simp only [trace, diag_apply, Fintype.sum_sum_type, realify_apply_inl_inl, realify_apply_inr_inr,
    map_sum]; ring

/-- Realification preserves and reflects the Loewner positive-semidefinite partial order. -/
@[simp]
theorem le_realify_iff {𝕜 d : Type*} [RCLike 𝕜] [Finite d] {A B : Matrix d d 𝕜} :
    A.realify ≤ B.realify ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff, sub_eq_add_neg, ← realify_neg, ← realify_add,
    ← sub_eq_add_neg, posSemidef_realify_iff]

private lemma posSemidef_norm_le_iff_le_smul_one {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [Nonempty d] {P : Matrix d d 𝕜} (hP : P.PosSemidef) (t : ℝ) :
    ‖P‖ ≤ t ↔ P ≤ t • (1 : Matrix d d 𝕜) := by
  refine ⟨fun ht ↦ ?_, fun hle ↦ ?_⟩
  · have hH : (t • (1 : Matrix d d 𝕜) - P).IsHermitian := by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_trivial,
        hP.isHermitian.eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ RCLike.nonneg_iff.mpr
      ⟨?_, RCLike.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm z z)⟩
    let v : EuclideanSpace 𝕜 d := WithLp.toLp 2 z
    have hnorm : RCLike.re (star z ⬝ᵥ z) = ‖v‖ ^ 2 := by
      have hi := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hi
      simpa using congrArg RCLike.re hi
    have hquad : RCLike.re (star z ⬝ᵥ P *ᵥ z) ≤ ‖P‖ * ‖v‖ ^ 2 := by
      rw [show star z ⬝ᵥ P *ᵥ z = ⟪v, toEuclideanCLM (𝕜 := 𝕜) P v⟫_𝕜 by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl]
      exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := 𝕜) P).le_opNorm v) (norm_nonneg v)
          ).trans_eq (by rw [l2_opNorm_toEuclideanCLM]; ring)))
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
      RCLike.smul_re, hnorm, sub_nonneg]
    nlinarith [sq_nonneg ‖v‖]
  · rw [hP.l2_opNorm_eq_eigenvalues₀_zero]
    let i₀ : d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)) ⟨0, Fintype.card_pos⟩
    have hi₀ := hP.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩
    let v : d → 𝕜 := WithLp.ofLp (hP.isHermitian.eigenvectorBasis i₀)
    have hnorm : RCLike.re (star v ⬝ᵥ v) = 1 := by
      have hi := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (hP.isHermitian.eigenvectorBasis i₀)
      rw [EuclideanSpace.inner_eq_star_dotProduct, hP.isHermitian.eigenvectorBasis.norm_eq_one i₀,
        dotProduct_comm] at hi
      simpa using congrArg RCLike.re hi
    have heig : P *ᵥ v = hP.isHermitian.eigenvalues i₀ • v := by
      simpa only [v, RCLike.real_smul_eq_coe_smul] using hP.isHermitian.mulVec_eigenvectorBasis i₀
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v
    simp only [sub_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_sub, dotProduct_smul, map_sub,
      RCLike.smul_re, hnorm, mul_one, sub_nonneg] at hq
    exact hi₀ ▸ hq

private lemma norm_sub_le_of_posSemidef_norm_le {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {A B : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {M : ℝ}
    (hAn : ‖A‖ ≤ M) (hBn : ‖B‖ ≤ M) : ‖A - B‖ ≤ M := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have h1 : (A - B).realify ≤ M • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
      rw [← realify_one (𝕜 := 𝕜), ← realify_smul, le_realify_iff]
      exact (Matrix.le_iff.mpr (by simpa using hB)).trans
        ((posSemidef_norm_le_iff_le_smul_one hA M).mp hAn)
    have h2 : (-(A - B).realify) ≤ M • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
      rw [← realify_neg, ← realify_one (𝕜 := 𝕜), ← realify_smul, le_realify_iff]
      exact (Matrix.le_iff.mpr (by simpa [sub_eq_add_neg, add_comm] using hA)).trans
        ((posSemidef_norm_le_iff_le_smul_one hB M).mp hBn)
    have hsym : (A - B).realify.IsSymm := (hA.isHermitian.sub hB.isHermitian).isSymm_realify
    rw [← l2_opNorm_realify, hsym.norm_le_iff_lambdaMax_le,
      hsym.lambdaMax_le_iff_le_smul_one, hsym.neg.lambdaMax_le_iff_le_smul_one]
    exact ⟨h1, h2⟩
  · have : IsEmpty d := not_nonempty_iff.mp hd
    rw [show A - B = 0 from Subsingleton.elim _ _, norm_zero]; exact (norm_nonneg A).trans hAn

/-! ### 2. Effective-Variance Intrinsic Matrix Bernstein over `RCLike` Fields -/

section EffectiveReal
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma continuous_exp_real_cov : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := by
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  exact NormedSpace.exp_continuous

private lemma trace_exp_sub_one_sub_eq_sum_cov {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A) - 1 - θ • A).trace =
      ∑ i : d, (Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i) := by
  have hθA : (θ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [trace_sub, trace_sub, ← CFC.real_exp_eq_normedSpace_exp hθA.isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    hA.trace_cfc, trace_one, trace_smul, smul_eq_mul, hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one]; rfl

private lemma exp_sub_one_sub_le_trace_cov {A : Matrix d d ℝ} (hA : A.IsHermitian) {θ s : ℝ}
    (hθ : 0 ≤ θ) (hs : 0 < s) (hlam : s ≤ A.lambdaMax) :
    Real.exp (θ * s) - 1 - θ * s ≤ (exp (θ • A) - 1 - θ • A).trace := by
  have : Nonempty d := by
    by_contra h; have : IsEmpty d := not_nonempty_iff.mp h; rw [lambdaMax_empty] at hlam; linarith
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_sub_one_sub_eq_sum_cov hA θ]
  have h1 : Real.exp (θ * hA.eigenvalues i₀) =
      Real.exp (θ * s) * Real.exp (θ * hA.eigenvalues i₀ - θ * s) := by
    rw [← Real.exp_add, add_sub_cancel]
  exact (by nlinarith [Real.add_one_le_exp (θ * hA.eigenvalues i₀ - θ * s),
      Real.one_le_exp (mul_nonneg hθ hs.le),
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hlam) hθ)] :
    Real.exp (θ * s) - 1 - θ * s ≤
      Real.exp (θ * hA.eigenvalues i₀) - 1 - θ * hA.eigenvalues i₀).trans
    (single_le_sum (f := fun i ↦ Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i)
      (fun i _ ↦ by linarith [Real.add_one_le_exp (θ * hA.eigenvalues i)]) (mem_univ i₀))

private lemma norm_exp_le_of_symm_cov {A : Matrix d d ℝ} (hA : A.IsSymm) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖exp A‖ ≤ Real.exp r := by
  have hH := isHermitian_iff_isSymm.mpr hA
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i : _ ≤ ‖A‖).trans hAr))

/-- **Effective-variance trace-exponential bound**: for any positive-semidefinite real matrix `V`
with `‖V‖ ≤ v` (`0 < v`) and every `c : ℝ`,
`(exp (c • V) - 1).trace ≤ (V.trace / v) * (Real.exp (c * v) - 1)`. -/
theorem PosSemidef.trace_exp_smul_sub_one_le_of_norm_le {V : Matrix d d ℝ} (hV : V.PosSemidef)
    {v : ℝ} (hv : 0 < v) (hVn : ‖V‖ ≤ v) (c : ℝ) :
    (exp (c • V) - 1).trace ≤ (V.trace / v) * (Real.exp (c * v) - 1) := by
  by_cases hV0 : V = 0
  · subst hV0; simp [exp_zero]
  · have hMpos : 0 < ‖V‖ := norm_pos_iff.mpr hV0
    have hstep := hV.trace_exp_smul_sub_one_le c; have hdnn := hV.intrinsicDim_nonneg
    rw [intrinsicDim_def] at hstep hdnn; set t : ℝ := ‖V‖ / v
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (c * v))
      (sub_nonneg.mpr ((div_le_one hv).mpr hVn)) (div_nonneg hMpos.le hv.le) (by ring)
    rw [show (1 - t) • (0 : ℝ) + t • (c * v) = c * ‖V‖ by
      simp only [smul_eq_mul, mul_zero, zero_add, t]; field_simp [hv.ne'], Real.exp_zero] at hconv
    simp only [smul_eq_mul, mul_one] at hconv
    have hexp : Real.exp (c * ‖V‖) - 1 ≤ t * (Real.exp (c * v) - 1) := by linarith
    refine hstep.trans ((mul_le_mul_of_nonneg_left hexp hdnn).trans_eq ?_)
    simp only [t]; field_simp [hMpos.ne', hv.ne']

/-- **Effective-variance abstract centered-MGF to one-sided tail bound**: under effective variance
proxy `v > 0` and nonnegative `d_eff ≥ 0`, whenever `2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)` (no
`1 ≤ d_eff` lower bound needed),
`μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ 2 * d_eff * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3))`. -/
theorem probReal_lambdaMax_ge_le_of_trace_exp_mgf_effective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ} (hYm : AEMeasurable Y μ)
    (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {b v d_eff : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (hd : 0 ≤ d_eff)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤
        d_eff * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * v) - 1))
    {s : ℝ} (hs : 0 < s) (hu : 2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)) :
    μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      2 * d_eff * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable B hYb
  set denom : ℝ := v + b * s / 3; have hdp : 0 < denom := by positivity
  set u : ℝ := (s ^ 2 / 2) / denom; set θ : ℝ := s / denom
  have hθ : 0 ≤ θ := (div_pos hs hdp).le
  have hθb : θ * b < 3 := by
    rw [show θ * b = s * b / denom by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hdp]
    simp only [denom]; linarith
  let f : Ω → ℝ := fun ω ↦ (exp (θ • Y ω) - 1 - θ • Y ω).trace
  have htr_cont : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
  have hexp_int : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ :=
    Integrable.of_bound ((htr_cont.comp (continuous_exp_real_cov (d := d))).measurable
      |>.comp_aemeasurable (hYm.const_smul θ)).aestronglyMeasurable
      ((Fintype.card d : ℝ) * Real.exp (θ * B)) (by
        filter_upwards [hYs, hYb] with ω hsy hbd
        exact (norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_exp_le_of_symm_cov (hsy.smul θ) (by
            simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hbd hθ))
          (Nat.cast_nonneg _)))
  let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
  have htrY : Integrable (fun ω ↦ (θ • Y ω).trace) μ := trCLM.integrable_comp (hY_int.smul θ)
  have h1_int : Integrable (fun ω ↦ (exp (θ • Y ω) - 1).trace) μ :=
    (hexp_int.sub (integrable_const (1 : Matrix d d ℝ).trace)).congr
      (Filter.Eventually.of_forall fun _ ↦ (trace_sub _ _).symm)
  set ε : ℝ := Real.exp (θ * s) - 1 - θ * s
  have hsub : {ω | s ≤ (Y ω).lambdaMax} ⊆ {ω | ε ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then Or.inl (exp_sub_one_sub_le_trace_cov
      (isHermitian_iff_isSymm.mpr hsy) hθ hs hω) else Or.inr hsy
  have hmarkov : ε * μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      d_eff * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * v) - 1) :=
    calc ε * μ.real {ω | s ≤ (Y ω).lambdaMax}
        ≤ ε * μ.real {ω | ε ≤ f ω} := mul_le_mul_of_nonneg_left
            ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
              (by simp [Measure.real, ae_iff.mp hYs]))) (by linarith [Real.add_one_le_exp (θ * s)])
      _ ≤ ∫ ω, f ω ∂μ := mul_meas_ge_le_integral_of_nonneg (by
            filter_upwards [hYs] with ω hω
            change 0 ≤ (exp (θ • Y ω) - 1 - θ • Y ω).trace
            rw [trace_exp_sub_one_sub_eq_sum_cov (isHermitian_iff_isSymm.mpr hω) θ]
            exact sum_nonneg fun i _ ↦ by
              linarith [Real.add_one_le_exp (θ * (isHermitian_iff_isSymm.mpr hω).eigenvalues i)])
            ((h1_int.sub htrY).congr (Filter.Eventually.of_forall fun _ ↦ (trace_sub _ _).symm)) ε
      _ = ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ := by
            have htr0 := trCLM.integral_comp_comm (hY_int.smul θ)
            change ∫ ω, (θ • Y ω).trace ∂μ = (∫ ω, θ • Y ω ∂μ).trace at htr0
            rw [show f = fun ω ↦ (exp (θ • Y ω) - 1).trace - (θ • Y ω).trace from
              funext fun _ ↦ trace_sub _ _, integral_sub h1_int htrY, htr0, integral_smul,
              hYmean, smul_zero, trace_zero, sub_zero]
      _ ≤ _ := hmgf θ hθ hθb
  have h1sub : 1 - θ * b / 3 = v / denom := by simp only [θ, denom]; field_simp [hdp.ne']; ring
  have hθs : θ * s = 2 * u := by simp only [θ, u]; field_simp [hdp.ne']
  rw [show ε = Real.exp (2 * u) - 1 - 2 * u by simp only [ε, hθs],
      show (θ ^ 2 / (2 * (1 - θ * b / 3))) * v = u by
        rw [h1sub]; simp only [θ, u]; field_simp [hdp.ne', hv.ne']] at hmarkov
  have hmul : Real.exp u - 1 ≤ 2 * Real.exp (-u) * (Real.exp (2 * u) - 1 - 2 * u) := by
    rw [Real.exp_neg]; simpa only [div_eq_inv_mul, mul_assoc, mul_left_comm] using
      (le_div_iff₀' (Real.exp_pos u)).mpr (exp_mul_exp_sub_one_le_two_mul_exp_two_mul hu)
  rw [neg_div denom (s ^ 2 / 2)]
  exact le_of_mul_le_mul_left (hmarkov.trans ((mul_le_mul_of_nonneg_left hmul hd).trans_eq
    (by ring))) (by linarith [Real.add_one_lt_exp (ne_of_gt (by linarith : 0 < 2 * u))])

end EffectiveReal

private lemma isSymm_finsetSum_cov {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma aemeasurable_finsetSum_cov {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

/-- **Real effective-variance intrinsic Matrix Bernstein inequality (two-sided operator norm)**
with prefactor `4 * (V.trace / v)` whenever `V.PosSemidef`, `‖V‖ ≤ v` (`0 < v`), `0 < s`, and
`2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)`. -/
theorem intrinsic_matrix_bernstein_norm_effective_real {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℝ}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b : ℝ}
    (hb : 0 ≤ b) (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {v s : ℝ} (hv : 0 < v) (hVn : ‖V‖ ≤ v)
    (hs : 0 < s) (hu : 2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * (V.trace / v) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  have hdnn : 0 ≤ V.trace / v := div_nonneg (by
    rw [hV.isHermitian.trace_eq_sum_eigenvalues]
    exact sum_nonneg fun i _ ↦ hV.eigenvalues_nonneg i) hv.le
  have hsym_sum : ∀ᵐ ω ∂μ, (∑ i ∈ s_idx, Z i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_symm] with ω hω
    exact isSymm_finsetSum_cov hω
  have hbdd_sum : ∀ᵐ ω ∂μ, ‖∑ i ∈ s_idx, Z i ω‖ ≤ (s_idx.card : ℝ) * b := by
    filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hZ_bdd] with ω hω
    exact (norm_sum_le s_idx fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))
  have hmean_sum : ∫ ω, ∑ i ∈ s_idx, Z i ω ∂μ = 0 := by
    rw [integral_finsetSum s_idx fun i hi ↦
      Integrable.of_bound (hZ_meas i).aestronglyMeasurable b (hZ_bdd i hi)]
    exact sum_eq_zero hZ_mean
  have hpos := probReal_lambdaMax_ge_le_of_trace_exp_mgf_effective
    (aemeasurable_finsetSum_cov hZ_meas s_idx) hsym_sum hbdd_sum hmean_sum hb hv hdnn
    (fun θ hθ hθb ↦ (integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd
      hV_le hθ hθb).trans (hV.trace_exp_smul_sub_one_le_of_norm_le hv hVn _)) hs hu
  have hneg := probReal_lambdaMax_ge_le_of_trace_exp_mgf_effective
    (Y := fun ω ↦ ∑ i ∈ s_idx, -Z i ω)
    (aemeasurable_finsetSum_cov (fun i ↦ (hZ_meas i).neg) s_idx)
    (by filter_upwards [hsym_sum] with ω hω; simpa only [sum_neg_distrib] using hω.neg)
    (by filter_upwards [hbdd_sum] with ω hω; simpa only [sum_neg_distrib, norm_neg] using hω)
    (by simp_rw [sum_neg_distrib]; rw [integral_neg, hmean_sum, neg_zero])
    hb hv hdnn
    (fun θ hθ hθb ↦ (integral_trace_exp_sum_sub_one_le (Z := fun i ω ↦ -Z i ω)
      (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg)
      (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
      (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
      (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
      (by simpa only [neg_sq] using hV_le) hθ hθb).trans
        (hV.trace_exp_smul_sub_one_le_of_norm_le hv hVn _)) hs hu
  have hsub : {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ⊆
      ({ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ∪
        {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax}) ∪ {ω | ¬ (∑ i ∈ s_idx, Z i ω).IsSymm} :=
    fun ω hω ↦ if hsy : (∑ i ∈ s_idx, Z i ω).IsSymm then Or.inl (by
      dsimp only [mem_ofPred_eq] at hω; rw [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω
      exact hω.imp id (fun h ↦ by simpa only [mem_ofPred_eq, sum_neg_distrib] using h))
    else Or.inr hsy
  have hunion : μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} +
        μ.real {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((by simp [Measure.real, ae_iff.mp hsym_sum] : _ = _).trans_le (measureReal_union_le _ _)))
  linarith

/-- **Complex / `RCLike` effective-variance intrinsic Matrix Bernstein inequality (two-sided
operator norm)**: proved via realification `Matrix.realify` from the real effective-variance
bound, yielding prefactor `8 * (RCLike.re V.trace / v)` whenever `V.PosSemidef`, `‖V‖ ≤ v`
(`0 < v`), `0 < s`, and `2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)`. -/
theorem intrinsic_matrix_bernstein_norm_effective {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} {b : ℝ} (hb : 0 ≤ b)
    (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d 𝕜} (hV : V.PosSemidef)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) {v s : ℝ} (hv : 0 < v) (hVn : ‖V‖ ≤ v)
    (hs : 0 < s) (hu : 2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      8 * (RCLike.re V.trace / v) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := by
  let R : Matrix d d 𝕜 →L[ℝ] Matrix (d ⊕ d) (d ⊕ d) ℝ :=
    (realifyLinearMap d d 𝕜).mkContinuous 1 fun A ↦ by simp
  have hR_apply (A : Matrix d d 𝕜) : R A = A.realify := by simp [R]
  let Z' : ι → Ω → Matrix (d ⊕ d) (d ⊕ d) ℝ := fun i ω ↦ R (Z i ω)
  have hV'_le : ∑ i ∈ s_idx, ∫ ω, (Z' i ω) ^ 2 ∂μ ≤ V.realify := by
    have hsq_eq (i : ι) (hi : i ∈ s_idx) : ∫ ω, (Z' i ω) ^ 2 ∂μ = R (∫ ω, (Z i ω) ^ 2 ∂μ) := by
      have hint : Integrable (fun ω ↦ (Z i ω) ^ 2) μ := Integrable.of_bound
        ((hZ_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
          filter_upwards [hZ_bdd i hi] with ω hω
          exact (norm_pow_le' _ (by decide)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
      rw [← R.integral_comp_comm hint]; congr 1; ext ω; simp only [Z', hR_apply, sq, realify_mul]
    rw [sum_congr rfl hsq_eq, ← map_sum, hR_apply, le_realify_iff]; exact hV_le
  have hres := intrinsic_matrix_bernstein_norm_effective_real (Z := Z')
    (hZ_ind.comp (fun _ ↦ R) (fun _ ↦ R.continuous.measurable))
    (fun i ↦ R.continuous.measurable.comp_aemeasurable (hZ_meas i)) hb
    (fun i hi ↦ by filter_upwards [hZ_herm i hi] with ω hω
                   simpa only [Z', hR_apply] using hω.isSymm_realify)
    (fun i hi ↦ by
      rw [R.integral_comp_comm (Integrable.of_bound (hZ_meas i).aestronglyMeasurable b
        (hZ_bdd i hi)), hZ_mean i hi, map_zero])
    (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω
                   simpa only [Z', hR_apply, l2_opNorm_realify] using hω)
    (posSemidef_realify_iff.mpr hV) hV'_le hv (by simpa only [l2_opNorm_realify] using hVn) hs hu
  rw [show {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} = {ω | s ≤ ‖∑ i ∈ s_idx, Z' i ω‖} by
    ext ω; dsimp only [mem_ofPred_eq, Z']; rw [← map_sum R, hR_apply, l2_opNorm_realify]]
  refine hres.trans_eq ?_; rw [trace_realify_eq_two_mul_re]; ring

end Matrix

/-! ### 3. Hilbert-Space Sample Covariance Concentration -/

namespace ProbabilityTheory

private lemma one_lt_log_of_three_le {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) < Real.log (m : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < m)]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith [Real.exp_one_lt_d9]

private lemma sampleCovariance_tight_bound_lt {m : ℕ} (hm : 3 ≤ m) {β : ℝ} (hβ : 1 < β) :
    (8 / (21 * β * Real.log (m : ℝ))) * (m : ℝ) ^ (1 - (63 / 8 : ℝ) * β) <
      (2 : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (1 - β) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog : (1 : ℝ) < Real.log (m : ℝ) := one_lt_log_of_three_le hm
  have hpref : 8 / (21 * β * Real.log (m : ℝ)) < (2 : ℝ) ^ ((3 : ℝ) / 4) :=
    ((div_lt_one (by positivity)).mpr (by nlinarith)).trans
      (Real.one_lt_rpow (by norm_num) (by norm_num))
  exact (mul_lt_mul_of_pos_right hpref (Real.rpow_pos_of_pos (by linarith) _)).trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith))
      (Real.rpow_nonneg (by norm_num) _))

private lemma probReal_sub_le_of_gt_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {s C : ℝ} (hf : AEMeasurable f μ)
    (hgt : μ.real {ω | s < f ω} < C) : 1 - C < μ.real {ω | f ω ≤ s} := by
  have hnm : NullMeasurableSet {ω | s < f ω} μ :=
    hf.nullMeasurableSet_preimage (s := Set.Ioi s) isOpen_Ioi.measurableSet
  rw [show {ω | f ω ≤ s} = {ω | s < f ω}ᶜ by ext ω; simp [not_lt], probReal_compl_eq_one_sub₀ hnm]
  linarith

private lemma aestronglyMeasurable_finsetSum_cov {ι Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] {f : ι → Ω → E} (s : Finset ι)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact aestronglyMeasurable_const
  | @insert a s' ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma sampleCovariance_exp_reparam {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    let β : ℝ := (Real.log (m : ℝ) + t) / Real.log (m : ℝ)
    1 < β ∧ 21 * β * Real.log (m : ℝ) = 21 * (Real.log (m : ℝ) + t) ∧
      (m : ℝ) ^ (1 - β) = Real.exp (-t) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog : 0 < Real.log (m : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hm)
  refine ⟨by rw [one_lt_div hlog]; linarith, by field_simp [hlog.ne'], ?_⟩
  rw [Real.rpow_def_of_pos hm_pos]; congr 1; field_simp [hlog.ne']; ring

private lemma continuous_selfRankOne {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] : Continuous (fun x : H ↦ rankOne 𝕜 x x) := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨min 1 (ε / (2 * ‖x‖ + 2)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hsplit : rankOne 𝕜 y y - rankOne 𝕜 x x = rankOne 𝕜 (y - x) y + rankOne 𝕜 x (y - x) := by
    simp only [map_sub, sub_apply]; abel
  have hny : ‖y‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_norm_le y x, hy.trans_le (min_le_left _ _)]
  have hnorm : ‖rankOne 𝕜 y y - rankOne 𝕜 x x‖ ≤ (‖y‖ + ‖x‖) * ‖y - x‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq (by rw [norm_rankOne, norm_rankOne]; ring)
  have hlt : (2 * ‖x‖ + 2) * ‖y - x‖ < ε := by
    have h2 := hy.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖x‖ + 2), mul_comm] at h2
  nlinarith [norm_nonneg (y - x)]

section EuclideanMatrixHelpers
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

private lemma symm_toEuclideanCLM_rankOne_eq (x : EuclideanSpace 𝕜 d) :
    (Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm (rankOne 𝕜 x x) =
      Matrix.vecMulVec x.ofLp (star x.ofLp) := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜))
  rw [StarAlgEquiv.apply_symm_apply]; apply ContinuousLinearMap.ext; intro v
  have h := congrArg (fun M ↦ Matrix.toEuclideanLin M v)
    (InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := 𝕜) x x)
  rw [LinearEquiv.apply_symm_apply] at h; simpa [Matrix.toEuclideanCLM_apply] using h

private lemma posSemidef_symm_toEuclideanCLM_rankOne (x : EuclideanSpace 𝕜 d) :
    ((Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm (rankOne 𝕜 x x)).PosSemidef := by
  rw [symm_toEuclideanCLM_rankOne_eq]
  have hH : (Matrix.vecMulVec x.ofLp (star x.ofLp)).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  have hmul : star z ⬝ᵥ Matrix.vecMulVec x.ofLp (star x.ofLp) *ᵥ z =
      (starRingEnd 𝕜 (star x.ofLp ⬝ᵥ z)) * (star x.ofLp ⬝ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, RCLike.conj_mul]; exact RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩

private lemma re_trace_symm_toEuclideanCLM_rankOne (x : EuclideanSpace 𝕜 d) :
    RCLike.re ((Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm (rankOne 𝕜 x x)).trace = ‖x‖ ^ 2 := by
  rw [symm_toEuclideanCLM_rankOne_eq]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, EuclideanSpace.norm_sq_eq,
    Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]

private lemma integral_mono_loewner_ae_rcLike {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d 𝕜} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  let R : Matrix d d 𝕜 →L[ℝ] Matrix (d ⊕ d) (d ⊕ d) ℝ :=
    (Matrix.realifyLinearMap d d 𝕜).mkContinuous 1 fun A ↦ by simp
  have hR (A : Matrix d d 𝕜) : R A = A.realify := by simp [R]
  rw [← Matrix.le_realify_iff, ← hR, ← hR, ← R.integral_comp_comm hf, ← R.integral_comp_comm hg,
    Matrix.le_iff, ← integral_sub (R.integrable_comp hg) (R.integrable_comp hf)]
  have hpsd : ∀ᵐ ω ∂μ, (R (g ω) - R (f ω)).PosSemidef := by
    filter_upwards [hfg] with ω hω
    simpa only [hR] using Matrix.le_iff.mp (Matrix.le_realify_iff.mpr hω)
  let trT : Matrix (d ⊕ d) (d ⊕ d) ℝ →L[ℝ] Matrix (d ⊕ d) (d ⊕ d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
        map_smul' := Matrix.transpose_smul }
  have hsym : (∫ ω, (R (g ω) - R (f ω)) ∂μ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; change (∫ ω, (R (g ω) - R (f ω)) ∂μ)ᵀ = _
    have hT := (trT.integral_comp_comm ((R.integrable_comp hg).sub (R.integrable_comp hf))).symm
    change (∫ ω, (R (g ω) - R (f ω)) ∂μ)ᵀ = ∫ ω, (R (g ω) - R (f ω))ᵀ ∂μ at hT
    rw [hT]; exact integral_congr_ae (by
      filter_upwards [hpsd] with ω hω; exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
  let L : Matrix (d ⊕ d) (d ⊕ d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hL := (L.integral_comp_comm ((R.integrable_comp hg).sub (R.integrable_comp hf))).symm
  change star v ⬝ᵥ (∫ ω, (R (g ω) - R (f ω)) ∂μ) *ᵥ v =
    ∫ ω, (star v ⬝ᵥ (R (g ω) - R (f ω)) *ᵥ v) ∂μ at hL
  rw [hL]; exact integral_nonneg_of_ae (by
    filter_upwards [hpsd] with ω hω; exact hω.re_dotProduct_nonneg v)

private lemma integral_rankOneMat_props {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} {Y : Ω → EuclideanSpace 𝕜 d} (hYm : AEMeasurable Y μ)
    (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ^ 2 ≤ M) {Smat : Matrix d d 𝕜}
    (hmean : ∫ ω, (Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm (rankOne 𝕜 (Y ω) (Y ω)) ∂μ =
      Smat) :
    Smat.PosSemidef ∧ ‖Smat‖ ≤ M ∧ RCLike.re Smat.trace ≤ M ∧
      ∫ ω, ((Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)).symm (rankOne 𝕜 (Y ω) (Y ω)) - Smat) ^ 2 ∂μ ≤
        M • Smat := by
  let e := Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)
  let R : EuclideanSpace 𝕜 d → Matrix d d 𝕜 := fun x ↦ e.symm (rankOne 𝕜 x x)
  have hR_norm (x : EuclideanSpace 𝕜 d) : ‖R x‖ = ‖x‖ ^ 2 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, show Matrix.toEuclideanCLM (𝕜 := 𝕜) (R x) =
      rankOne 𝕜 x x from e.apply_symm_apply _, norm_rankOne, sq]
  have hR_cont : Continuous R := Matrix.continuous_toEuclideanCLM_symm.comp continuous_selfRankOne
  have hR_int : Integrable (fun ω ↦ R (Y ω)) μ :=
    Integrable.of_bound (hR_cont.measurable.comp_aemeasurable hYm).aestronglyMeasurable M
      (by filter_upwards [hYb] with ω hω; rwa [hR_norm])
  have hSmat_psd : Smat.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, ← hmean]
    exact (integral_zero (μ := μ) (G := Matrix d d 𝕜)).symm ▸
      integral_mono_loewner_ae_rcLike (integrable_const 0) hR_int
        (Filter.Eventually.of_forall fun _ ↦
          Matrix.nonneg_iff_posSemidef.mpr (posSemidef_symm_toEuclideanCLM_rankOne _))
  have hSmat_norm : ‖Smat‖ ≤ M := by
    rw [← hmean]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hR_int.norm
      (integrable_const M) (by filter_upwards [hYb] with ω hω; rwa [hR_norm])).trans_eq (by simp))
  have hSmat_tr : RCLike.re Smat.trace ≤ M := by
    let reTr : Matrix d d 𝕜 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ RCLike.re A.trace, map_add' := fun _ _ ↦ by simp [Matrix.trace_add],
        map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul, RCLike.smul_re] }
    have hcomm := reTr.integral_comp_comm hR_int; rw [hmean] at hcomm
    rw [show RCLike.re Smat.trace = reTr Smat from rfl, ← hcomm]
    exact (integral_mono_ae (reTr.integrable_comp hR_int) (integrable_const M) (by
      filter_upwards [hYb] with ω hω
      change RCLike.re (R (Y ω)).trace ≤ M
      rwa [show R (Y ω) = _ from rfl, re_trace_symm_toEuclideanCLM_rankOne])).trans_eq (by simp)
  have hRsq_int : Integrable (fun ω ↦ (R (Y ω)) ^ 2) μ := Integrable.of_bound
    ((hR_cont.measurable.comp_aemeasurable hYm).pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hYb] with ω hω
      exact (norm_pow_le' _ (by decide)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (by rwa [hR_norm]) 2))
  let mulR : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * Smat, map_add' := fun _ _ ↦ add_mul _ _ _,
      map_smul' := fun _ _ ↦ smul_mul_assoc _ _ _ }
  let mulL : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Smat * A, map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ mul_smul_comm _ _ _ }
  have h1 : Integrable (fun ω ↦ R (Y ω) * Smat) μ := mulR.integrable_comp hR_int
  have h2 : Integrable (fun ω ↦ Smat * R (Y ω)) μ := mulL.integrable_comp hR_int
  have hsub1 : Integrable (fun ω ↦ (R (Y ω)) ^ 2 - R (Y ω) * Smat) μ := hRsq_int.sub h1
  have hsub2 : Integrable (fun ω ↦ (R (Y ω)) ^ 2 - R (Y ω) * Smat - Smat * R (Y ω)) μ :=
    hsub1.sub h2
  have hcent : ∫ ω, (R (Y ω) - Smat) ^ 2 ∂μ = (∫ ω, (R (Y ω)) ^ 2 ∂μ) - Smat ^ 2 := by
    simp_rw [show ∀ ω, (R (Y ω) - Smat) ^ 2 =
      (R (Y ω)) ^ 2 - R (Y ω) * Smat - Smat * R (Y ω) + Smat ^ 2 from fun _ ↦ by
        simp only [sq, mul_sub, sub_mul]; abel]
    rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 h2, integral_sub hRsq_int h1,
      integral_const, probReal_univ, one_smul]
    have hc1 : ∫ ω, R (Y ω) * Smat ∂μ = Smat ^ 2 := by
      change ∫ ω, mulR (R (Y ω)) ∂μ = _; rw [mulR.integral_comp_comm hR_int, hmean, sq]; rfl
    have hc2 : ∫ ω, Smat * R (Y ω) ∂μ = Smat ^ 2 := by
      change ∫ ω, mulL (R (Y ω)) ∂μ = _; rw [mulL.integral_comp_comm hR_int, hmean, sq]; rfl
    rw [hc1, hc2]; abel
  have hSsq_psd : (Smat ^ 2).PosSemidef := by
    rw [sq]; nth_rw 1 [← hSmat_psd.isHermitian.eq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hR_sq (x : EuclideanSpace 𝕜 d) : (R x) ^ 2 = (‖x‖ ^ 2 : ℝ) • R x := by
    apply EquivLike.injective e
    rw [sq, map_mul, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, StarAlgEquiv.apply_symm_apply]
    change rankOne 𝕜 x x ∘L rankOne 𝕜 x x = _
    rw [rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  have hvar : ∫ ω, (R (Y ω) - Smat) ^ 2 ∂μ ≤ M • Smat := by
    refine (show ∫ ω, (R (Y ω) - Smat) ^ 2 ∂μ ≤ ∫ ω, (R (Y ω)) ^ 2 ∂μ by
      rw [hcent, Matrix.le_iff]; simpa using hSsq_psd).trans ?_
    rw [← hmean, ← integral_smul]
    refine integral_mono_loewner_ae_rcLike hRsq_int (hR_int.smul M) ?_
    filter_upwards [hYb] with ω hω
    rw [hR_sq, Matrix.le_iff, ← sub_smul]
    exact (posSemidef_symm_toEuclideanCLM_rankOne _).smul (sub_nonneg.mpr hω)
  exact ⟨hSmat_psd, hSmat_norm, hSmat_tr, hvar⟩

end EuclideanMatrixHelpers

private lemma probReal_sampleCovariance_sub_gt_eq_zero_of_zero {𝕜 d Ω : Type*} [RCLike 𝕜]
    [Fintype d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 3 ≤ m) {X : Fin m → Ω → EuclideanSpace 𝕜 d}
    {S : EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d}
    (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ (0 : ℝ)) {s : ℝ} (hs : ‖S‖ ≤ s) :
    μ.real {ω | s < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖} = 0 := by
  have hX0 (i : Fin m) : ∀ᵐ ω ∂μ, X i ω = 0 := by
    filter_upwards [hX_bdd i] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hω (sq_nonneg _)))
  have hS0 : S = 0 := by
    rw [← hS ⟨0, by omega⟩, integral_congr_ae (f := fun ω ↦ rankOne 𝕜 (X ⟨0, by omega⟩ ω)
      (X ⟨0, by omega⟩ ω)) (g := fun _ ↦ 0) (by
        filter_upwards [hX0 ⟨0, by omega⟩] with ω hω; simp [hω]), integral_zero]
  have hzero : ∀ᵐ ω ∂μ, ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖ ≤ s := by
    filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin m)).countable_toSet).mpr
      (fun i _ ↦ hX0 i)] with ω hω
    have hsum0 : ∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω) = 0 :=
      sum_eq_zero fun i _ ↦ by simp [hω i (mem_univ i)]
    rw [hsum0, hS0, smul_zero, sub_zero, norm_zero]
    exact (norm_nonneg S).trans hs
  have hsub : {ω | s < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖} ⊆
      {ω | ¬ ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖ ≤ s} :=
    fun _ hω ↦ not_le.mpr hω
  have hzero_m : μ {ω | ¬ ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖ ≤ s} = 0 :=
    ae_iff.mp hzero
  exact le_antisymm ((measureReal_mono hsub).trans_eq
    (by rw [Measure.real, hzero_m, ENNReal.toReal_zero])) measureReal_nonneg

private lemma probReal_sampleCovariance_sub_gt_le_tight_euclidean {𝕜 d Ω : Type*} [RCLike 𝕜]
    [Fintype d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 3 ≤ m) {β M : ℝ} (hβ : 1 < β) (hM : 0 ≤ M)
    {X : Fin m → Ω → EuclideanSpace 𝕜 d} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {S : EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d}
    (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    μ.real {ω | s < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖} ≤
      (8 / (21 * β * Real.log (m : ℝ))) * (m : ℝ) ^ (1 - (63 / 8 : ℝ) * β) := by
  classical
  intro s
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog : (1 : ℝ) < Real.log (m : ℝ) := one_lt_log_of_three_le hm
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  have hβ_pos : 0 < β := by linarith
  rcases hM.eq_or_lt with rfl | hM_pos
  · rw [probReal_sampleCovariance_sub_gt_eq_zero_of_zero hm hS hX_bdd (le_max_right _ _)]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hm_pos.le _)
  · let e := Matrix.toEuclideanCLM (n := d) (𝕜 := 𝕜)
    let eSymmCLM : (EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d) →L[ℝ] Matrix d d 𝕜 :=
      LinearMap.mkContinuous
        { toFun := e.symm, map_add' := map_add e.symm
          map_smul' := fun r T ↦ by
            simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul] }
        1 (fun T ↦ by
          change ‖e.symm T‖ ≤ 1 * ‖T‖
          rw [one_mul, ← Matrix.l2_opNorm_toEuclideanCLM,
            show Matrix.toEuclideanCLM (𝕜 := 𝕜) (e.symm T) = T from e.apply_symm_apply T])
    have heS (T) : eSymmCLM T = e.symm T := rfl
    let R : EuclideanSpace 𝕜 d → Matrix d d 𝕜 := fun x ↦ e.symm (rankOne 𝕜 x x)
    have hR_cont : Continuous R := Matrix.continuous_toEuclideanCLM_symm.comp continuous_selfRankOne
    have hR_norm (x : EuclideanSpace 𝕜 d) : ‖R x‖ = ‖x‖ ^ 2 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, show Matrix.toEuclideanCLM (𝕜 := 𝕜) (R x) =
        rankOne 𝕜 x x from e.apply_symm_apply _, norm_rankOne, sq]
    let Smat : Matrix d d 𝕜 := e.symm S
    have hR_int (i : Fin m) : Integrable (fun ω ↦ R (X i ω)) μ :=
      Integrable.of_bound (hR_cont.measurable.comp_aemeasurable (hX_meas i)).aestronglyMeasurable M
        (by filter_upwards [hX_bdd i] with ω hω; rwa [hR_norm])
    have hR_mean (i : Fin m) : ∫ ω, R (X i ω) ∂μ = Smat := by
      have hintOp : Integrable (fun ω ↦ rankOne 𝕜 (X i ω) (X i ω)) μ :=
        Integrable.of_bound
          (continuous_selfRankOne.comp_aestronglyMeasurable (hX_meas i).aestronglyMeasurable) M
          (by filter_upwards [hX_bdd i] with ω hω; simpa only [norm_rankOne, ← sq] using hω)
      exact (eSymmCLM.integral_comp_comm hintOp).trans (congrArg eSymmCLM (hS i))
    have hprops (i : Fin m) :=
      integral_rankOneMat_props (hX_meas i) (hX_bdd i) (hR_mean i)
    obtain ⟨hSmat_psd, hSmat_norm, hSmat_tr, _⟩ := hprops ⟨0, by omega⟩
    let Z : Fin m → Ω → Matrix d d 𝕜 := fun i ω ↦ (m : ℝ)⁻¹ • (R (X i ω) - Smat)
    let V : Matrix d d 𝕜 := (M / (m : ℝ)) • Smat; let b : ℝ := M / (m : ℝ)
    let v : ℝ := (M / (m : ℝ)) * s
    have hs_ge : (21 * β * Real.log (m : ℝ) / (m : ℝ)) * M ≤ s := le_max_left _ _
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
    have hv_pos : 0 < v := by positivity
    have hVn : ‖V‖ ≤ v := by
      have hSn : ‖Smat‖ = ‖S‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact congrArg norm (e.apply_symm_apply S)
      simp only [V, v, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ M / m), hSn]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hZ_cont : Continuous fun x : EuclideanSpace 𝕜 d ↦ (m : ℝ)⁻¹ • (R x - Smat) :=
      (hR_cont.sub continuous_const).const_smul (m : ℝ)⁻¹
    have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
      have hterm (i : Fin m) : ∫ ω, (Z i ω) ^ 2 ∂μ ≤ (M / (m : ℝ) ^ 2) • Smat := by
        have hZsq (ω : Ω) : (Z i ω) ^ 2 = ((m : ℝ) ^ 2)⁻¹ • (R (X i ω) - Smat) ^ 2 := by
          simp only [Z, sq, smul_mul_smul_comm, mul_inv]
        simp_rw [hZsq, integral_smul]
        rw [show (M / (m : ℝ) ^ 2) • Smat = ((m : ℝ) ^ 2)⁻¹ • (M • Smat) by
          rw [smul_smul, div_eq_inv_mul, mul_comm], Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp (hprops i).2.2.2).smul (inv_nonneg.mpr (sq_nonneg (m : ℝ)))
      exact (sum_le_sum fun i _ ↦ hterm i).trans_eq (by
        rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        congr 1; field_simp [hm_pos.ne'])
    have hu_eq : (s ^ 2 / 2) / (v + b * s / 3) = (3 / 8 : ℝ) * ((m : ℝ) * s / M) := by
      simp only [v, b]; field_simp [hm_pos.ne', hM_pos.ne', hs_pos.ne']; ring
    have hu_ge : (63 / 8 : ℝ) * β * Real.log (m : ℝ) ≤ (s ^ 2 / 2) / (v + b * s / 3) := by
      rw [hu_eq]
      have hms : 21 * β * Real.log (m : ℝ) ≤ (m : ℝ) * s / M := by
        rw [le_div_iff₀ hM_pos]
        have h1 := mul_le_mul_of_nonneg_left hs_ge hm_pos.le
        have h2 : (m : ℝ) * ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) =
            21 * β * Real.log (m : ℝ) * M := by field_simp [hm_pos.ne']
        linarith
      linarith
    have hbern := Matrix.intrinsic_matrix_bernstein_norm_effective (Z := Z)
      (hX_ind.comp (fun _ x ↦ (m : ℝ)⁻¹ • (R x - Smat)) (fun _ ↦ hZ_cont.measurable))
      (fun i ↦ hZ_cont.measurable.comp_aemeasurable (hX_meas i)) (by positivity : 0 ≤ b)
      (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          ((posSemidef_symm_toEuclideanCLM_rankOne _).isHermitian.sub hSmat_psd.isHermitian).eq])
      (fun i _ ↦ by
        simp only [Z, integral_smul, integral_sub (hR_int i) (integrable_const Smat),
          integral_const, probReal_univ, one_smul, hR_mean i, sub_self, smul_zero])
      (fun i _ ↦ by
        filter_upwards [hX_bdd i] with ω hω
        simp only [Z, b, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (Matrix.norm_sub_le_of_posSemidef_norm_le
          (posSemidef_symm_toEuclideanCLM_rankOne _) hSmat_psd (by rwa [hR_norm]) hSmat_norm)
          (inv_nonneg.mpr hm_pos.le))
      (hSmat_psd.smul (by positivity)) hV_le hv_pos hVn hs_pos (by nlinarith)
    have hnorm_eq (ω : Ω) :
        ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖ = ‖∑ i : Fin m, Z i ω‖ := by
      have hsum : ∑ i : Fin m, Z i ω =
          eSymmCLM ((m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S) := by
        rw [map_sub, map_smul, map_sum]
        simp only [heS, Z, ← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul,
          Smat, R]
      rw [hsum, heS, ← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]
    have htr_ratio : RCLike.re V.trace / v ≤ (m : ℝ) / (21 * β * Real.log (m : ℝ)) := by
      have htrV : RCLike.re V.trace = (M / (m : ℝ)) * RCLike.re Smat.trace := by
        simp [V, Matrix.trace_smul, RCLike.smul_re]
      rw [htrV, show (M / (m : ℝ)) * RCLike.re Smat.trace / ((M / (m : ℝ)) * s) =
        RCLike.re Smat.trace / s by field_simp [hm_pos.ne', hM_pos.ne', hs_pos.ne']]
      exact ((div_le_div_of_nonneg_right hSmat_tr hs_pos.le).trans
        (div_le_div_of_nonneg_left hM_pos.le (by positivity) hs_ge)).trans_eq
        (by field_simp [hm_pos.ne', hM_pos.ne', hβ_pos.ne', hlog_pos.ne'])
    have hexp_le : Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) ≤ (m : ℝ) ^ (-(63 / 8 : ℝ) * β) := by
      rw [Real.rpow_def_of_pos hm_pos, neg_div]; exact Real.exp_le_exp.mpr (by linarith)
    calc μ.real {ω | s < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖}
        ≤ μ.real {ω | s ≤ ‖∑ i : Fin m, Z i ω‖} :=
            measureReal_mono fun ω hω ↦ by
              dsimp only [mem_ofPred_eq] at hω ⊢; rw [← hnorm_eq ω]; exact hω.le
      _ ≤ 8 * (RCLike.re V.trace / v) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) := hbern
      _ ≤ 8 * ((m : ℝ) / (21 * β * Real.log (m : ℝ))) * (m : ℝ) ^ (-(63 / 8 : ℝ) * β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htr_ratio (by norm_num)) hexp_le
            (Real.exp_nonneg _) (by positivity)
      _ = (8 / (21 * β * Real.log (m : ℝ))) * (m : ℝ) ^ (1 - (63 / 8 : ℝ) * β) := by
          rw [show (1 - (63 / 8 : ℝ) * β) = 1 + (-(63 / 8 : ℝ) * β) by ring,
            Real.rpow_add hm_pos, Real.rpow_one]; ring

section EuclideanCovariance
variable {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Euclidean sample covariance concentration (upper tail, Moeller–Ullrich Proposition 3.8)**:
for independent `X : Fin m → Ω → EuclideanSpace 𝕜 d` (`3 ≤ m`, `1 < β`, `0 ≤ M`) with common
covariance `S = ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ` and a.s. `‖X i ω‖ ^ 2 ≤ M`, the probability
that the sample covariance deviates from `S` in operator norm by strictly more than
`s = max ((21 * β * Real.log m / m) * M) ‖S‖` is strictly less than `2 ^ (3 / 4) * m ^ (1 - β)`. -/
theorem probReal_sampleCovariance_sub_gt_lt_euclidean {m : ℕ} (hm : 3 ≤ m) {β M : ℝ} (hβ : 1 < β)
    (hM : 0 ≤ M) {X : Fin m → Ω → EuclideanSpace 𝕜 d} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {S : EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d}
    (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    μ.real {ω | s < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖} <
      (2 : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (1 - β) :=
  (probReal_sampleCovariance_sub_gt_le_tight_euclidean hm hβ hM hX_ind hX_meas hS hX_bdd).trans_lt
    (sampleCovariance_tight_bound_lt hm hβ)

/-- **Euclidean sample covariance concentration (high-probability complement form)**:
under the hypotheses of `probReal_sampleCovariance_sub_gt_lt_euclidean`, the sample covariance
stays within operator-norm distance `s = max ((21 * β * Real.log m / m) * M) ‖S‖` of `S` with
probability strictly exceeding `1 - 2 ^ (3 / 4) * m ^ (1 - β)`. -/
theorem probReal_sampleCovariance_sub_le_euclidean {m : ℕ} (hm : 3 ≤ m) {β M : ℝ} (hβ : 1 < β)
    (hM : 0 ≤ M) {X : Fin m → Ω → EuclideanSpace 𝕜 d} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {S : EuclideanSpace 𝕜 d →L[𝕜] EuclideanSpace 𝕜 d}
    (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    1 - (2 : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (1 - β) <
      μ.real {ω | ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖ ≤ s} := by
  intro s
  let f : Ω → ℝ := fun ω ↦ ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖
  have hsm : AEStronglyMeasurable (fun ω ↦ (m : ℝ)⁻¹ •
      (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S) μ :=
    ((aestronglyMeasurable_finsetSum_cov Finset.univ fun i _ ↦
      continuous_selfRankOne.comp_aestronglyMeasurable (hX_meas i).aestronglyMeasurable).const_smul
      (m : ℝ)⁻¹).sub aestronglyMeasurable_const
  exact probReal_sub_le_of_gt_lt (f := f) hsm.norm.aemeasurable
    (probReal_sampleCovariance_sub_gt_lt_euclidean hm hβ hM hX_ind hX_meas hS hX_bdd)

end EuclideanCovariance

/-! ### 4. Arbitrary and Separable Hilbert Spaces -/

private lemma opNorm_comp3_le {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {A : F →L[𝕜] G} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) : ‖A ∘L B ∘L C‖ ≤ ‖B‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hA (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (norm_nonneg _)) zero_le_one
        ).trans_eq (by ring)

private def sandwichOpCLM {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (A : F →L[𝕜] E) (B : E →L[𝕜] F) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    (F →L[𝕜] F) →L[ℝ] (E →L[𝕜] E) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ A ∘L T ∘L B
      map_add' := fun _ _ ↦ by apply ContinuousLinearMap.ext; intro _; simp
      map_smul' := fun r T ↦ by
        apply ContinuousLinearMap.ext; intro v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, RingHom.id_apply,
          RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul] }
    1 (fun _ ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using opNorm_comp3_le hA hB)

section HilbertProjection
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma subspace_iso_props (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] :
    let b := stdOrthonormalBasis 𝕜 W
    let ι : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) →L[𝕜] H :=
      (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).toContinuousLinearMap
    ι.adjoint ∘L ι = ContinuousLinearMap.id 𝕜 _ ∧ ι ∘L ι.adjoint = W.starProjection ∧
      ‖ι‖ ≤ 1 ∧ ‖ι.adjoint‖ ≤ 1 := by
  intro b ι
  have hι : ‖ι‖ ≤ 1 := ι.opNorm_le_bound zero_le_one fun u ↦ by
    simpa only [one_mul, ι, LinearIsometry.coe_toContinuousLinearMap] using
      ((W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).norm_map u).le
  have hιs : ‖ι.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hleft : ι.adjoint ∘L ι = ContinuousLinearMap.id 𝕜 _ := by
    apply ContinuousLinearMap.ext; intro u; apply ext_inner_right 𝕜; intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).inner_map_map u v
  have hright : ι ∘L ι.adjoint = W.starProjection := by
    apply ContinuousLinearMap.ext; intro z
    have hmem_W (x : H) (hx : x ∈ W) : ι (ι.adjoint x) = x := by
      let u := b.repr ⟨x, hx⟩; have hιu : ι u = x := by simp [ι, u]
      rw [← hιu]; exact congrArg ι (DFunLike.congr_fun hleft u)
    have horth : ι.adjoint (Wᗮ.starProjection z) = 0 := by
      apply ext_inner_left 𝕜; intro u
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact (Submodule.mem_orthogonal W _).mp (Wᗮ.starProjection_apply_mem z) (ι u)
        (SetLike.coe_mem _)
    conv_lhs => rw [← W.starProjection_add_starProjection_orthogonal z]
    rw [ContinuousLinearMap.comp_apply, map_add, horth, add_zero,
      hmem_W _ (W.starProjection_apply_mem z)]
  exact ⟨hleft, hright, hι, hιs⟩

private lemma compress_rankOne_eq {r : ℕ} (ι : EuclideanSpace 𝕜 (Fin r) →L[𝕜] H) (x : H) :
    ι.adjoint ∘L rankOne 𝕜 x x ∘L ι = rankOne 𝕜 (ι.adjoint x) (ι.adjoint x) := by
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
    ContinuousLinearMap.adjoint_inner_left]

private lemma norm_starProjection_conj_eq_compress (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W]
    (T : H →L[𝕜] H) :
    let b := stdOrthonormalBasis 𝕜 W
    let ι : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) →L[𝕜] H :=
      (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).toContinuousLinearMap
    ‖W.starProjection ∘L T ∘L W.starProjection‖ = ‖ι.adjoint ∘L T ∘L ι‖ := by
  intro b ι
  obtain ⟨hleft, hright, hι, hιs⟩ := subspace_iso_props W
  have hleft' (u : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W))) : ι.adjoint (ι u) = u :=
    DFunLike.congr_fun hleft u
  refine le_antisymm ?_ ?_
  · rw [← hright, show (ι ∘L ι.adjoint) ∘L T ∘L (ι ∘L ι.adjoint) =
      ι ∘L (ι.adjoint ∘L T ∘L ι) ∘L ι.adjoint from ContinuousLinearMap.ext fun _ ↦ rfl]
    exact opNorm_comp3_le hι hιs
  · rw [show ι.adjoint ∘L T ∘L ι = ι.adjoint ∘L (W.starProjection ∘L T ∘L W.starProjection) ∘L ι by
      rw [← hright]; apply ContinuousLinearMap.ext; intro v
      change ι.adjoint (T (ι v)) = ι.adjoint (ι (ι.adjoint (T (ι (ι.adjoint (ι v))))))
      rw [hleft' v, hleft']]
    exact opNorm_comp3_le hιs hι

private lemma starProjection_comp_of_le {U V : Submodule 𝕜 H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (hUV : U ≤ V) :
    V.starProjection ∘L U.starProjection = U.starProjection ∧
      U.starProjection ∘L V.starProjection = U.starProjection := by
  have hadj (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] :
      K.starProjection.adjoint = K.starProjection := by
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_left 𝕜; intro y
    rw [ContinuousLinearMap.adjoint_inner_right, Submodule.inner_starProjection_left_eq_right]
  have h1 : V.starProjection ∘L U.starProjection = U.starProjection :=
    ContinuousLinearMap.ext fun x ↦
      V.starProjection_eq_self_iff.mpr (hUV (U.starProjection_apply_mem x))
  exact ⟨h1, by
    simpa only [ContinuousLinearMap.adjoint_comp, hadj] using
      congrArg ContinuousLinearMap.adjoint h1⟩

omit [CompleteSpace H] in
private lemma opNorm_gt_iff_exists_starProjection_gt (U : ℕ → Submodule 𝕜 H)
    [∀ n, (U n).HasOrthogonalProjection] (hU : Monotone U)
    (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure) (T : H →L[𝕜] H) (s : ℝ) :
    s < ‖T‖ ↔ ∃ n : ℕ, s < ‖(U n).starProjection ∘L T ∘L (U n).starProjection‖ := by
  have hp (n : ℕ) : ‖(U n).starProjection‖ ≤ 1 :=
    (U n).starProjection.opNorm_le_bound zero_le_one fun x ↦ by
      simpa only [one_mul] using (U n).norm_starProjection_apply_le x
  refine ⟨fun hs ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_le (opNorm_comp3_le (hp n) (hp n))⟩
  by_cases hs0 : s < 0
  · exact ⟨0, hs0.trans_le (norm_nonneg _)⟩
  · push Not at hs0
    obtain ⟨v, hv⟩ : ∃ v : H, s * ‖v‖ < ‖T v‖ := by
      by_contra hall; push Not at hall; exact hs.not_ge (T.opNorm_le_bound hs0 hall)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hv
    let w : H := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hwn : ‖w‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne']
    have hTw : s < ‖T w‖ := by
      rw [show T w = ((‖v‖⁻¹ : ℝ) : 𝕜) • T v from map_smul T _ v, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_eq_div, lt_div_iff₀ hvn]; exact hv
    have ht1 := Submodule.starProjection_tendsto_self U hU w hdense
    have ht2 := Submodule.starProjection_tendsto_self U hU (T w) hdense
    have ht3 : Tendsto (fun n ↦ (U n).starProjection (T ((U n).starProjection w)))
        atTop (𝓝 (T w)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ((T.continuous.tendsto w).comp ht1)) (ε / 2)
        (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht2) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, show (U n).starProjection (T ((U n).starProjection w)) - T w =
        (U n).starProjection (T ((U n).starProjection w) - T w) +
          ((U n).starProjection (T w) - T w) by rw [map_sub]; abel]
      have h1 : ‖(U n).starProjection (T ((U n).starProjection w) - T w)‖ < ε / 2 :=
        ((U n).norm_starProjection_apply_le _).trans_lt
          (by simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn))
      have h2 : ‖(U n).starProjection (T w) - T w‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
      linarith [norm_add_le ((U n).starProjection (T ((U n).starProjection w) - T w))
        ((U n).starProjection (T w) - T w)]
    obtain ⟨n, hn⟩ := (ht3.norm.eventually (Ioi_mem_nhds hTw)).exists
    exact ⟨n, hn.trans_le (by
      simpa only [ContinuousLinearMap.comp_apply, hwn, mul_one] using
        ((U n).starProjection ∘L T ∘L (U n).starProjection).le_opNorm w)⟩

end HilbertProjection

private lemma aemeasurable_comp_fin_integrable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {n : ℕ} {k : Ω → Fin n}
    (hk : AEMeasurable k μ) (g : Fin n → E) : Integrable (fun ω ↦ g (k ω)) μ := by
  have hint' : Integrable (fun ω ↦ g (hk.mk k ω)) μ := by
    rw [show (fun ω ↦ g (hk.mk k ω)) = fun ω ↦ ∑ j : Fin n,
        (hk.mk k ⁻¹' {j}).indicator (fun _ ↦ g j) ω by
      funext ω
      rw [Finset.sum_eq_single (hk.mk k ω) (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_indicator_iff (hk.measurable_mk (measurableSet_singleton j))).mpr
        (integrableOn_const (measure_ne_top μ _))
  exact hint'.congr (by filter_upwards [hk.ae_eq_mk] with ω hω; rw [hω])

private lemma probReal_sampleCovariance_starProjection_le_tight {𝕜 H Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H]
    [CompleteSpace H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W] {m : ℕ} (hm : 3 ≤ m) {β M : ℝ} (hβ : 1 < β)
    (hM : 0 ≤ M) {X : Fin m → Ω → H} {S : H →L[𝕜] H}
    (hX_int : ∀ i, Integrable (fun ω ↦ rankOne 𝕜 (X i ω) (X i ω)) μ)
    (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M)
    (hW_ind : iIndepFun (fun i ω ↦ ((W.subtypeₗᵢ.comp
      (stdOrthonormalBasis 𝕜 W).repr.symm.toLinearIsometry).toContinuousLinearMap.adjoint)
        (X i ω)) μ)
    (hW_meas : ∀ i, AEMeasurable (fun ω ↦ ((W.subtypeₗᵢ.comp
      (stdOrthonormalBasis 𝕜 W).repr.symm.toLinearIsometry).toContinuousLinearMap.adjoint)
        (X i ω)) μ) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    μ.real {ω | s < ‖W.starProjection ∘L
        ((m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S) ∘L W.starProjection‖} ≤
      (8 / (21 * β * Real.log (m : ℝ))) * (m : ℝ) ^ (1 - (63 / 8 : ℝ) * β) := by
  intro s
  let ι : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) →L[𝕜] H :=
    (W.subtypeₗᵢ.comp (stdOrthonormalBasis 𝕜 W).repr.symm.toLinearIsometry).toContinuousLinearMap
  obtain ⟨_, _, hι, hιs⟩ := subspace_iso_props W
  let Ψ := sandwichOpCLM ι.adjoint ι hιs hι
  let Xw : Fin m → Ω → EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) := fun i ω ↦ ι.adjoint (X i ω)
  have hXw_bdd (i : Fin m) : ∀ᵐ ω ∂μ, ‖Xw i ω‖ ^ 2 ≤ M := by
    filter_upwards [hX_bdd i] with ω hω
    exact (pow_le_pow_left₀ (norm_nonneg _) ((ι.adjoint.le_opNorm _).trans
      (by nlinarith [norm_nonneg (X i ω)])) 2).trans hω
  have hSw (i : Fin m) : ∫ ω, rankOne 𝕜 (Xw i ω) (Xw i ω) ∂μ = Ψ S := by
    rw [← hS i, ← Ψ.integral_comp_comm (hX_int i)]
    congr 1; funext ω; exact (compress_rankOne_eq ι (X i ω)).symm
  have hΨS_le : ‖Ψ S‖ ≤ ‖S‖ := by
    have hΨ1 : ‖Ψ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact (Ψ.le_opNorm S).trans (by nlinarith [norm_nonneg S])
  let sw : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖Ψ S‖
  have hsub : {ω | s < ‖W.starProjection ∘L
        ((m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S) ∘L W.starProjection‖} ⊆
      {ω | sw < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (Xw i ω) (Xw i ω)) - Ψ S‖} := fun ω hω ↦ by
    dsimp only [mem_ofPred_eq] at hω ⊢
    set A := (m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S
    have hΨA : Ψ A = (m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (Xw i ω) (Xw i ω)) - Ψ S := by
      simp only [A, map_sub, map_smul, map_sum]
      congr 2; exact sum_congr rfl fun i _ ↦ compress_rankOne_eq ι (X i ω)
    rw [← hΨA]; change sw < ‖ι.adjoint ∘L A ∘L ι‖
    rw [← norm_starProjection_conj_eq_compress W A]
    exact (max_le_max_left _ hΨS_le).trans_lt hω
  exact (measureReal_mono hsub).trans
    (probReal_sampleCovariance_sub_gt_le_tight_euclidean hm hβ hM hW_ind hW_meas hSw hXw_bdd)

section FiniteRangeCovariance
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [InnerProductSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Hilbert-space sample covariance concentration for finite-range sampling (upper tail)**:
in an arbitrary Hilbert space `H` over `[RCLike 𝕜]`, for `y : Fin n → H` with `‖y j‖ ^ 2 ≤ M`
and independent indices `k : Fin m → Ω → Fin n` (`3 ≤ m`, `1 < β`, `0 ≤ M`) having common
covariance `S = ∫ ω, rankOne 𝕜 (y (k i ω)) (y (k i ω)) ∂μ`, the operator-norm deviation exceeds
`s = max ((21 * β * Real.log m / m) * M) ‖S‖` with probability strictly less than
`2 ^ (3 / 4) * m ^ (1 - β)`. -/
theorem probReal_sampleCovariance_sub_gt_lt_of_finiteRange {m n : ℕ} (hm : 3 ≤ m) {β M : ℝ}
    (hβ : 1 < β) (hM : 0 ≤ M) {y : Fin n → H} (hy : ∀ j : Fin n, ‖y j‖ ^ 2 ≤ M)
    {k : Fin m → Ω → Fin n} (hk_ind : iIndepFun k μ) (hk_meas : ∀ i, AEMeasurable (k i) μ)
    {S : H →L[𝕜] H} (hS : ∀ i, ∫ ω, rankOne 𝕜 (y (k i ω)) (y (k i ω)) ∂μ = S) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    μ.real {ω | s < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω))) - S‖} <
      (2 : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (1 - β) := by
  intro s
  let W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range y)
  have _ : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
  let ι : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 W)) →L[𝕜] H :=
    (W.subtypeₗᵢ.comp (stdOrthonormalBasis 𝕜 W).repr.symm.toLinearIsometry).toContinuousLinearMap
  obtain ⟨_, hright, hι, hιs⟩ := subspace_iso_props W
  let Ψ := sandwichOpCLM ι.adjoint ι hιs hι; let Φ := sandwichOpCLM ι ι.adjoint hι hιs
  have hProj_rankOne (j : Fin n) :
      W.starProjection ∘L rankOne 𝕜 (y j) (y j) ∘L W.starProjection = rankOne 𝕜 (y j) (y j) := by
    have hyW : y j ∈ W := Submodule.subset_span ⟨j, rfl⟩
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
      W.starProjection_eq_self_iff.mpr hyW]
    rw [← Submodule.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hyW]
  have hProj_S : W.starProjection ∘L S ∘L W.starProjection = S := by
    have hfac (T : H →L[𝕜] H) : W.starProjection ∘L T ∘L W.starProjection = (Φ.comp Ψ) T := by
      rw [← hright]; apply ContinuousLinearMap.ext; intro _; rfl
    rw [hfac S, ← hS ⟨0, by omega⟩, ← (Φ.comp Ψ).integral_comp_comm
      (aemeasurable_comp_fin_integrable (hk_meas ⟨0, by omega⟩) (fun j ↦ rankOne 𝕜 (y j) (y j)))]
    congr 1; funext ω; rw [← hfac, hProj_rankOne]
  have hPA (ω : Ω) :
      W.starProjection ∘L ((m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω))) - S) ∘L
        W.starProjection = (m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω))) - S := by
    have hsum : W.starProjection ∘L (∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω))) ∘L
        W.starProjection = ∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω)) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
      exact sum_congr rfl fun i _ ↦ DFunLike.congr_fun (hProj_rankOne (k i ω)) v
    apply ContinuousLinearMap.ext; intro v
    have h1 := DFunLike.congr_fun hsum v; have h2 := DFunLike.congr_fun hProj_S v
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, map_sub,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, h1, h2]
  have htight := probReal_sampleCovariance_starProjection_le_tight W hm hβ hM
    (X := fun i ω ↦ y (k i ω))
    (fun i ↦ aemeasurable_comp_fin_integrable (hk_meas i) (fun j ↦ rankOne 𝕜 (y j) (y j)))
    hS (fun i ↦ Filter.Eventually.of_forall fun ω ↦ hy (k i ω))
    (hk_ind.comp (fun _ j ↦ ι.adjoint (y j)) (fun _ ↦ measurable_of_finite _))
    (fun i ↦ (measurable_of_finite (fun j ↦ ι.adjoint (y j))).comp_aemeasurable (hk_meas i))
  simp_rw [hPA] at htight
  exact htight.trans_lt (sampleCovariance_tight_bound_lt hm hβ)

/-- **Hilbert-space sample covariance concentration for finite-range sampling (complement form)**:
under the hypotheses of `probReal_sampleCovariance_sub_gt_lt_of_finiteRange`, the operator-norm
deviation is at most `s = max ((21 * β * Real.log m / m) * M) ‖S‖` with probability strictly
exceeding `1 - 2 ^ (3 / 4) * m ^ (1 - β)`. -/
theorem probReal_sampleCovariance_sub_le_of_finiteRange {m n : ℕ} (hm : 3 ≤ m) {β M : ℝ}
    (hβ : 1 < β) (hM : 0 ≤ M) {y : Fin n → H} (hy : ∀ j : Fin n, ‖y j‖ ^ 2 ≤ M)
    {k : Fin m → Ω → Fin n} (hk_ind : iIndepFun k μ) (hk_meas : ∀ i, AEMeasurable (k i) μ)
    {S : H →L[𝕜] H} (hS : ∀ i, ∫ ω, rankOne 𝕜 (y (k i ω)) (y (k i ω)) ∂μ = S) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    1 - (2 : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (1 - β) <
      μ.real {ω | ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω))) - S‖ ≤ s} := by
  intro s
  let f : Ω → ℝ := fun ω ↦ ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω))) - S‖
  have hf_meas : AEMeasurable f μ :=
    (measurable_of_finite (fun g : Fin m → Fin n ↦ ‖(m : ℝ)⁻¹ •
      (∑ i : Fin m, rankOne 𝕜 (y (g i)) (y (g i))) - S‖)).comp_aemeasurable
      (AEMeasurable.of_eval hk_meas)
  exact probReal_sub_le_of_gt_lt (f := f) hf_meas
    (probReal_sampleCovariance_sub_gt_lt_of_finiteRange hm hβ hM hy hk_ind hk_meas hS)

/-- **Exponential-confidence reparameterization for finite-range Hilbert-space sample covariance**:
setting `β = (Real.log m + t) / Real.log m` for `t > 0` yields failure probability strictly below
`2 ^ (3 / 4) * Real.exp (-t)` at threshold `max ((21 * (Real.log m + t) / m) * M) ‖S‖`. -/
theorem probReal_sampleCovariance_sub_le_of_finiteRange_exp {m n : ℕ} (hm : 3 ≤ m) {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) {y : Fin n → H} (hy : ∀ j : Fin n, ‖y j‖ ^ 2 ≤ M)
    {k : Fin m → Ω → Fin n} (hk_ind : iIndepFun k μ) (hk_meas : ∀ i, AEMeasurable (k i) μ)
    {S : H →L[𝕜] H} (hS : ∀ i, ∫ ω, rankOne 𝕜 (y (k i ω)) (y (k i ω)) ∂μ = S) :
    1 - (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.exp (-t) <
      μ.real {ω | ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (y (k i ω)) (y (k i ω))) - S‖ ≤
        max ((21 * (Real.log (m : ℝ) + t) / (m : ℝ)) * M) ‖S‖} := by
  obtain ⟨hβ, hcoeff, hrpow⟩ := sampleCovariance_exp_reparam hm ht
  simpa only [hcoeff, hrpow] using
    probReal_sampleCovariance_sub_le_of_finiteRange hm hβ hM hy hk_ind hk_meas hS

end FiniteRangeCovariance

section SeparableCovariance
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [InnerProductSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Separable Hilbert-space sample covariance concentration (upper tail, Moeller–Ullrich
Proposition 3.8)**: for independent `AEMeasurable` random vectors `X : Fin m → Ω → H` (`3 ≤ m`,
`1 < β`, `0 ≤ M`) with common covariance `S = ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ` and a.s.
`‖X i ω‖ ^ 2 ≤ M`, the operator-norm deviation exceeds `s = max ((21 * β * Real.log m / m) * M) ‖S‖`
with probability strictly less than `2 ^ (3 / 4) * m ^ (1 - β)`. -/
theorem probReal_sampleCovariance_sub_gt_lt {m : ℕ} (hm : 3 ≤ m) {β M : ℝ} (hβ : 1 < β) (hM : 0 ≤ M)
    {X : Fin m → Ω → H} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {S : H →L[𝕜] H} (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    μ.real {ω | s < ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖} <
      (2 : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (1 - β) := by
  intro s
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq H
  let W : ℕ → Submodule 𝕜 H := fun n ↦ Submodule.span 𝕜 (u '' (Finset.range n : Set ℕ))
  have hW_fd (n : ℕ) : FiniteDimensional 𝕜 (W n) :=
    FiniteDimensional.span_of_finite 𝕜 ((Finset.range n).finite_toSet.image u)
  have hW_proj (n : ℕ) : (W n).HasOrthogonalProjection :=
    have : FiniteDimensional 𝕜 (W n) := hW_fd n; Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hW_mono : Monotone W := fun a b hab ↦ Submodule.span_mono (Set.image_mono (fun k hk ↦ by
    simp only [Finset.mem_coe, Finset.mem_range] at hk ⊢; omega))
  have hW_dense : ⊤ ≤ (⨆ n, W n).topologicalClosure := fun x _ ↦ by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono (fun y hy ↦ ?_) (hu_dense x)
    obtain ⟨k, rfl⟩ := hy
    exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨k, by simp, rfl⟩)
  let A : Ω → (H →L[𝕜] H) := fun ω ↦ (m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S
  let E : ℕ → Set Ω := fun n ↦ {ω | s < ‖(W n).starProjection ∘L A ω ∘L (W n).starProjection‖}
  have hE_union : {ω | s < ‖A ω‖} = ⋃ n : ℕ, E n := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, E]
    exact opNorm_gt_iff_exists_starProjection_gt W hW_mono hW_dense (A ω) s
  have hE_mono : Monotone E := fun a b hab ω hω ↦ by
    dsimp only [E, mem_ofPred_eq] at hω ⊢
    obtain ⟨h1, h2⟩ := starProjection_comp_of_le (hW_mono hab)
    have hp : ‖(W a).starProjection‖ ≤ 1 :=
      (W a).starProjection.opNorm_le_bound zero_le_one fun x ↦ by
        simpa only [one_mul] using (W a).norm_starProjection_apply_le x
    refine hω.trans_le (by
      rw [show (W a).starProjection ∘L A ω ∘L (W a).starProjection =
        (W a).starProjection ∘L ((W b).starProjection ∘L A ω ∘L (W b).starProjection) ∘L
          (W a).starProjection by
        apply ContinuousLinearMap.ext; intro v; simp only [ContinuousLinearMap.comp_apply]
        have h1' (x) : (W b).starProjection ((W a).starProjection x) = (W a).starProjection x :=
          DFunLike.congr_fun h1 x
        have h2' (x) : (W a).starProjection ((W b).starProjection x) = (W a).starProjection x :=
          DFunLike.congr_fun h2 x
        rw [h1' v, h2']]
      exact opNorm_comp3_le hp hp)
  have hX_int (i : Fin m) : Integrable (fun ω ↦ rankOne 𝕜 (X i ω) (X i ω)) μ :=
    Integrable.of_bound
      (continuous_selfRankOne.comp_aestronglyMeasurable (hX_meas i).aestronglyMeasurable) M
      (by filter_upwards [hX_bdd i] with ω hω; simpa only [norm_rankOne, ← sq] using hω)
  have hE_bound (n : ℕ) :
      μ.real (E n) ≤ (8 / (21 * β * Real.log (m : ℝ))) * (m : ℝ) ^ (1 - (63 / 8 : ℝ) * β) := by
    have _ : FiniteDimensional 𝕜 (W n) := hW_fd n
    let ι := ((W n).subtypeₗᵢ.comp
      (stdOrthonormalBasis 𝕜 (W n)).repr.symm.toLinearIsometry).toContinuousLinearMap
    exact probReal_sampleCovariance_starProjection_le_tight (W n) hm hβ hM hX_int hS hX_bdd
      (hX_ind.comp (fun _ ↦ ι.adjoint) (fun _ ↦ ι.adjoint.continuous.measurable))
      (fun i ↦ ι.adjoint.continuous.measurable.comp_aemeasurable (hX_meas i))
  have htend : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 (μ.real (⋃ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hE_mono)
  rw [hE_union]
  exact (le_of_tendsto htend (Filter.Eventually.of_forall hE_bound)).trans_lt
    (sampleCovariance_tight_bound_lt hm hβ)

/-- **Separable Hilbert-space sample covariance concentration (high-probability complement form)**:
under the hypotheses of `probReal_sampleCovariance_sub_gt_lt`, the operator-norm deviation is at
most `s = max ((21 * β * Real.log m / m) * M) ‖S‖` with probability strictly exceeding
`1 - 2 ^ (3 / 4) * m ^ (1 - β)`. -/
theorem probReal_sampleCovariance_sub_le {m : ℕ} (hm : 3 ≤ m) {β M : ℝ} (hβ : 1 < β) (hM : 0 ≤ M)
    {X : Fin m → Ω → H} (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {S : H →L[𝕜] H} (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M) :
    let s : ℝ := max ((21 * β * Real.log (m : ℝ) / (m : ℝ)) * M) ‖S‖
    1 - (2 : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (1 - β) <
      μ.real {ω | ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖ ≤ s} := by
  intro s
  let f : Ω → ℝ := fun ω ↦ ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖
  have hsm : AEStronglyMeasurable (fun ω ↦ (m : ℝ)⁻¹ •
      (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S) μ :=
    ((aestronglyMeasurable_finsetSum_cov Finset.univ fun i _ ↦
      continuous_selfRankOne.comp_aestronglyMeasurable (hX_meas i).aestronglyMeasurable).const_smul
      (m : ℝ)⁻¹).sub aestronglyMeasurable_const
  exact probReal_sub_le_of_gt_lt (f := f) hsm.norm.aemeasurable
    (probReal_sampleCovariance_sub_gt_lt hm hβ hM hX_ind hX_meas hS hX_bdd)

/-- **Exponential-confidence reparameterization for separable Hilbert-space sample covariance**:
setting `β = (Real.log m + t) / Real.log m` for `t > 0` yields failure probability strictly below
`2 ^ (3 / 4) * Real.exp (-t)` at threshold `max ((21 * (Real.log m + t) / m) * M) ‖S‖`. -/
theorem probReal_sampleCovariance_sub_le_exp {m : ℕ} (hm : 3 ≤ m) {t M : ℝ} (ht : 0 < t)
    (hM : 0 ≤ M) {X : Fin m → Ω → H} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {S : H →L[𝕜] H}
    (hS : ∀ i, ∫ ω, rankOne 𝕜 (X i ω) (X i ω) ∂μ = S)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ^ 2 ≤ M) :
    1 - (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.exp (-t) <
      μ.real {ω | ‖(m : ℝ)⁻¹ • (∑ i : Fin m, rankOne 𝕜 (X i ω) (X i ω)) - S‖ ≤
        max ((21 * (Real.log (m : ℝ) + t) / (m : ℝ)) * M) ‖S‖} := by
  obtain ⟨hβ, hcoeff, hrpow⟩ := sampleCovariance_exp_reparam hm ht
  simpa only [hcoeff, hrpow] using
    probReal_sampleCovariance_sub_le hm hβ hM hX_ind hX_meas hS hX_bdd

end SeparableCovariance

end ProbabilityTheory

/-! ### 5. Concrete Positive and Sharpness Witnesses on `Fin 2` -/

namespace Matrix

/-- Positive complex `Fin 2` witness for realification trace doubling, `ℓ²`-operator norm
preservation, and Loewner order reflection on a Hermitian matrix with nonzero imaginary
off-diagonal entries (`A = [[1, i], [-i, 1]]`, `A.trace = 2`, `‖A‖ = 2`). -/
theorem realify_norm_trace_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then Complex.I else -Complex.I
    A.IsHermitian ∧ A.PosSemidef ∧ A.realify.trace = 4 ∧
      ‖A.realify‖ = ‖A‖ ∧ ‖A‖ = 2 ∧ 0 ≤ A.realify := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then Complex.I else -Complex.I
  have hH : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hAsq : A * A = (2 : ℝ) • A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hpsd : A.PosSemidef := by
    rw [show A = (1 / 2 : ℝ) • (Aᴴ * A) by rw [hH.eq, hAsq, smul_smul]; norm_num]
    exact (posSemidef_conjTranspose_mul_self A).smul (by norm_num)
  have htr : A.realify.trace = 4 := by
    rw [trace_realify_eq_two_mul_re]; simp [A, trace, diag_apply]; norm_num
  have hnorm : ‖A‖ = 2 := by
    have hsq : ‖A‖ * ‖A‖ = 2 * ‖A‖ := by
      rw [← l2_opNorm_conjTranspose_mul_self, hH.eq, hAsq, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hpos : 0 < ‖A‖ := norm_pos_iff.mpr fun h ↦ by
      have := congrFun (congrFun h 0) 0; simp [A] at this
    nlinarith
  exact ⟨hH, hpsd, htr, l2_opNorm_realify A, hnorm,
    nonneg_iff_posSemidef.mpr (posSemidef_realify_iff.mpr hpsd)⟩

/-- Negative sharpness witness on nontrivial `Fin 2`: dropping the positive-threshold and
`2 / 5 ≤ (s ^ 2 / 2) / (v + b * s / 3)` hypotheses causes
`intrinsic_matrix_bernstein_norm_effective` to fail strictly (`1 > 0` at `s = 0`, `v = 1`, `V = 0`,
`Z = 0`). -/
theorem not_intrinsic_matrix_bernstein_norm_effective_of_zero_threshold :
    ∃ (μ : Measure (Fin 2)),
      let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 0
      let V : Matrix (Fin 2) (Fin 2) ℂ := 0
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ (∀ i, AEMeasurable (Z i) μ) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, (Z i ω).IsHermitian) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin 1)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
        V.PosSemidef ∧ (∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V) ∧
        ‖V‖ ≤ (1 : ℝ) ∧
        μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), Z i ω‖} = 1 ∧
        8 * (RCLike.re V.trace / 1) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (1 + 0 * 0 / 3)) = 0 ∧
        ¬ (μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), Z i ω‖} ≤
          8 * (RCLike.re V.trace / 1) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (1 + 0 * 0 / 3))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_mul_cancel]⟩
  have hind : iIndepFun (fun (_ : Fin 1) (_ : Fin 2) ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hS : S = {0} := by
        ext j; simp [Subsingleton.elim j 0, Subsingleton.elim (0 : Fin 1) i, hi]
      subst hS; simp
  have h1 : μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin 1)),
      (0 : Matrix (Fin 2) (Fin 2) ℂ)‖} = 1 := by simp [probReal_univ]
  exact ⟨μ, hμ, hind, fun _ ↦ aemeasurable_const,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ isHermitian_zero,
    fun _ _ ↦ by simp, fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    PosSemidef.zero, by simp, by simp, h1, by simp, by rw [h1]; norm_num⟩

end Matrix

namespace ProbabilityTheory

/-- Positive `Fin 2` complex witness for `probReal_sampleCovariance_sub_le_of_finiteRange`:
uniform i.i.d. draws from the standard orthonormal basis of `EuclideanSpace ℂ (Fin 2)` with
`m = 3`, `β = 2`, `M = 1`, and covariance `S = (1 / 2) • id`. -/
theorem sampleCovariance_concentration_witness_fin_two :
    ∃ (μ : Measure (Fin 3 → Fin 2)) (k : Fin 3 → (Fin 3 → Fin 2) → Fin 2),
      let y : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℂ)
      let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℂ _
      IsProbabilityMeasure μ ∧ iIndepFun k μ ∧ (∀ i, AEMeasurable (k i) μ) ∧
        (∀ j, ‖y j‖ ^ 2 ≤ (1 : ℝ)) ∧
        (∀ i, ∫ ω, rankOne ℂ (y (k i ω)) (y (k i ω)) ∂μ = S) ∧
        1 - (2 : ℝ) ^ ((3 : ℝ) / 4) * (3 : ℝ) ^ (1 - (2 : ℝ)) <
          μ.real {ω | ‖(3 : ℝ)⁻¹ • (∑ i : Fin 3, rankOne ℂ (y (k i ω)) (y (k i ω))) - S‖ ≤
            max ((21 * (2 : ℝ) * Real.log (3 : ℝ) / (3 : ℝ)) * (1 : ℝ)) ‖S‖} := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsUniformFintype (id : Fin 2 → Fin 2) ν :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [ν]⟩
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let μ : Measure (Fin 3 → Fin 2) := Measure.pi fun _ : Fin 3 ↦ ν
  have _ : IsProbabilityMeasure μ := inferInstance
  let k : Fin 3 → (Fin 3 → Fin 2) → Fin 2 := fun i ω ↦ ω i
  have hk_ind : iIndepFun k μ :=
    iIndepFun_pi (X := fun (_ : Fin 3) ↦ (id : Fin 2 → Fin 2)) (fun _ ↦ aemeasurable_id)
  have hk_unif (i : Fin 3) : IsUniformFintype (k i) μ := isUniformFintype_iff.mpr
    ⟨fun a ↦ (measurable_pi_apply i) (measurableSet_singleton a), fun a ↦ by
      rw [(measurePreserving_eval (fun _ ↦ ν) i).measure_preimage
        (measurableSet_singleton a).nullMeasurableSet]
      simpa [Fintype.card_fin] using hν.measure_preimage_singleton a⟩
  let y : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℂ)
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℂ _
  have hy : ∀ j : Fin 2, ‖y j‖ ^ 2 ≤ (1 : ℝ) := fun j ↦ by simp [y]
  have hS (i : Fin 3) : ∫ ω, rankOne ℂ (y (k i ω)) (y (k i ω)) ∂μ = S := by
    rw [(hk_unif i).integral_comp (fun j ↦ rankOne ℂ (y j) (y j))]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; congr 1
    apply ContinuousLinearMap.ext; intro v; apply WithLp.ofLp_injective 2; ext j
    rw [Fin.sum_univ_two]
    simp only [add_apply, rankOne_apply, y, EuclideanSpace.inner_single_left,
      ContinuousLinearMap.id_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
    fin_cases j <;> simp
  exact ⟨μ, k, inferInstance, hk_ind, fun i ↦ (measurable_pi_apply i).aemeasurable, hy, hS,
    probReal_sampleCovariance_sub_le_of_finiteRange (m := 3) (by decide) (by norm_num)
      zero_le_one hy hk_ind (fun i ↦ (measurable_pi_apply i).aemeasurable) hS⟩

/-- Negative sharpness witness on nontrivial `EuclideanSpace ℝ (Fin 2)`: dropping the pointwise
norm bound `‖y j‖ ^ 2 ≤ M` (taking `M = 0` while `y 0 = e₀`, `y 1 = 0`, `m = 3`, `β = 10`) causes
sample-covariance concentration to fail strictly (`1 / 64 > 2 ^ (3 / 4) * 3 ^ (-9)`). -/
theorem not_sampleCovariance_concentration_without_norm_bound :
    ∃ (μ : Measure (Fin 3 → Fin 2)) (k : Fin 3 → (Fin 3 → Fin 2) → Fin 2),
      let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0]
      let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (4 : ℝ)⁻¹ • rankOne ℝ (y 0) (y 0)
      let s : ℝ := max ((21 * (10 : ℝ) * Real.log (3 : ℝ) / (3 : ℝ)) * (0 : ℝ)) ‖S‖
      IsProbabilityMeasure μ ∧ iIndepFun k μ ∧ (∀ i, AEMeasurable (k i) μ) ∧
        (∀ i, ∫ ω, rankOne ℝ (y (k i ω)) (y (k i ω)) ∂μ = S) ∧
        ¬ (μ.real {ω | s < ‖(3 : ℝ)⁻¹ • (∑ i : Fin 3, rankOne ℝ (y (k i ω)) (y (k i ω))) - S‖} <
          (2 : ℝ) ^ ((3 : ℝ) / 4) * (3 : ℝ) ^ (1 - (10 : ℝ))) := by
  let ν : Measure (Fin 2) :=
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : Fin 2) + ((3 : ℝ≥0∞) / 4) • Measure.dirac (1 : Fin 2)
  have _ : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [show (4 : ℝ≥0∞)⁻¹ = 1 / 4 from (one_div _).symm, ← ENNReal.add_div,
      show (1 : ℝ≥0∞) + 3 = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hν0 : ν {0} = (4 : ℝ≥0∞)⁻¹ := by
    simp [ν, Measure.dirac_apply' _ (measurableSet_singleton (0 : Fin 2))]
  have hν1 : ν {1} = (3 : ℝ≥0∞) / 4 := by
    simp [ν, Measure.dirac_apply' _ (measurableSet_singleton (1 : Fin 2))]
  let μ : Measure (Fin 3 → Fin 2) := Measure.pi fun _ : Fin 3 ↦ ν
  have _ : IsProbabilityMeasure μ := inferInstance
  let k : Fin 3 → (Fin 3 → Fin 2) → Fin 2 := fun i ω ↦ ω i
  have hk_ind : iIndepFun k μ :=
    iIndepFun_pi (X := fun (_ : Fin 3) ↦ (id : Fin 2 → Fin 2)) (fun _ ↦ aemeasurable_id)
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0]
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := rankOne ℝ (y 0) (y 0)
  have hP₀_norm : ‖P₀‖ = 1 := by simp [P₀, y]
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (4 : ℝ)⁻¹ • P₀
  have hS_norm : ‖S‖ = (4 : ℝ)⁻¹ := by simp [S, norm_smul, hP₀_norm]
  have hS (i : Fin 3) : ∫ ω, rankOne ℝ (y (k i ω)) (y (k i ω)) ∂μ = S := by
    have hmap : μ.map (fun ω : Fin 3 → Fin 2 ↦ ω i) = ν :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ ν) i).map_eq
    have heq := integral_map (μ := μ) (φ := fun ω : Fin 3 → Fin 2 ↦ ω i)
      (f := fun j : Fin 2 ↦ rankOne ℝ (y j) (y j))
      (measurable_pi_apply i).aemeasurable (measurable_of_finite _).aestronglyMeasurable
    change ∫ ω, rankOne ℝ (y (ω i)) (y (ω i)) ∂μ = S
    rw [← heq, hmap, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [Measure.real, hν0, hν1, y, S, P₀]
  let s : ℝ := max ((21 * (10 : ℝ) * Real.log (3 : ℝ) / (3 : ℝ)) * (0 : ℝ)) ‖S‖
  have hmem : (fun _ : Fin 3 ↦ (0 : Fin 2)) ∈ {ω | s < ‖(3 : ℝ)⁻¹ •
      (∑ i : Fin 3, rankOne ℝ (y (k i ω)) (y (k i ω))) - S‖} := by
    dsimp only [mem_ofPred_eq]
    have hsum : (3 : ℝ)⁻¹ • (∑ _i : Fin 3, P₀) - S = (3 / 4 : ℝ) • P₀ := by
      rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      simp only [Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul, S]
      nth_rw 1 [← one_smul ℝ P₀]; rw [← sub_smul]; norm_num
    change s < ‖(3 : ℝ)⁻¹ • (∑ _i : Fin 3, P₀) - S‖
    rw [hsum, norm_smul, hP₀_norm, show s = (4 : ℝ)⁻¹ by simp [s, hS_norm]]; norm_num
  have hprob_ge : (1 / 64 : ℝ) ≤ μ.real {ω | s < ‖(3 : ℝ)⁻¹ •
      (∑ i : Fin 3, rankOne ℝ (y (k i ω)) (y (k i ω))) - S‖} := by
    refine le_trans ?_ (measureReal_mono (singleton_subset_iff.mpr hmem))
    have hpi : μ {(fun _ : Fin 3 ↦ (0 : Fin 2))} = ((4 : ℝ≥0∞)⁻¹) ^ 3 := by
      rw [show ({(fun _ : Fin 3 ↦ (0 : Fin 2))} : Set (Fin 3 → Fin 2)) =
        Set.univ.pi (fun _ : Fin 3 ↦ ({0} : Set (Fin 2))) by ext ω; simp [funext_iff],
        Measure.pi_pi]
      simp [hν0]
    rw [Measure.real, hpi, ENNReal.toReal_pow, ENNReal.toReal_inv]; norm_num
  have hrhs_lt : (2 : ℝ) ^ ((3 : ℝ) / 4) * (3 : ℝ) ^ (1 - (10 : ℝ)) < (1 / 64 : ℝ) := by
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 4) < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (3 : ℝ) / 4 < 1)
    rw [show (3 : ℝ) ^ (1 - (10 : ℝ)) = ((3 : ℝ) ^ (9 : ℕ))⁻¹ by
      rw [show (1 - (10 : ℝ)) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]]
    nlinarith [show ((3 : ℝ) ^ (9 : ℕ))⁻¹ = 1 / 19683 by norm_num]
  exact ⟨μ, k, inferInstance, hk_ind, fun i ↦ (measurable_pi_apply i).aemeasurable, hS,
    not_lt.mpr (hrhs_lt.le.trans hprob_ge)⟩

end ProbabilityTheory
