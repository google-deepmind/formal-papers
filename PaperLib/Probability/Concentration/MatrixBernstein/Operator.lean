module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Dimension-Free Operator Bernstein Inequalities on Separable Real Hilbert Spaces

This module lifts the finite-dimensional intrinsic-dimension Matrix Bernstein inequality
(`PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic`) to arbitrary separable real
Hilbert spaces via finite-dimensional Galerkin / orthogonal-projection compressions, proving
the dimension-free Operator Bernstein inequality of Minsker (2017) and Tropp (2015).

1. **Relaxed-variance-bound finite-dimensional Matrix Bernstein**:
   Using monotonicity of `x ↦ (exp (c * x) - 1) / x` on `(0, ∞)` (`c ≥ 0`), any PSD matrix
   `V₀ ≤ V` with `‖V₀‖ ≤ R` (`0 < R`) satisfies
   `(exp (c • V₀) - 1).trace ≤ (V.trace / R) * (exp (c * R) - 1)`.
   Combining this with the sharp scalar Markov optimization yields:
   * `Matrix.intrinsic_matrix_bernstein_lambdaMax_of_norm_le` (prefactor `2 * (V.trace / R)`) and
     `Matrix.intrinsic_matrix_bernstein_norm_of_norm_le` (prefactor `4 * (V.trace / R)`), valid
     for every `s > 0` whenever `R ≤ V.trace` or `2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)` (in
     particular whenever `s ≥ √R + b / 3`), for any upper bound `R ≥ ‖∑ i ∈ s_idx, ∫ (Z i) ^ 2‖`;
   * unconditional versions `Matrix.intrinsic_matrix_bernstein_lambdaMax_of_norm_le_max_one`
     (prefactor `2 * max 1 (V.trace / R)`) and
     `Matrix.intrinsic_matrix_bernstein_norm_of_norm_le_max_one` (prefactor
     `4 * max 1 (V.trace / R)`), valid for all `s > 0` and all `R > 0`.
2. **Finite-dimensional Hilbert-basis Galerkin compression (`compressionMatrix`)**:
   Given a Hilbert basis `b : HilbertBasis κ ℝ H` and a finite subset `F : Finset κ`,
   `ContinuousLinearMap.compressionMatrix b F T : Matrix F F ℝ` has entries `⟪b i.1, T (b j.1)⟫_ℝ`
   and is bundled as `ContinuousLinearMap.compressionMatrixCLM b F`. We establish entrywise
   evaluation, continuity, measurability, self-adjointness to symmetry, positivity to PSD,
   Loewner monotonicity, operator-norm contraction `‖compressionMatrix b F T‖ ≤ ‖T‖`, square
   domination `(compressionMatrix b F T) ^ 2 ≤ compressionMatrix b F (T ∘L T)` for self-adjoint
   `T`, trace domination `(compressionMatrix b F V).trace ≤ V.operatorTrace` for positive
   trace-class `V`, and monotone exhaustion
   `‖T‖ = ⨆ m, ‖compressionMatrix b (F m) T‖` along any increasing chain `F : ℕ → Finset κ`
   covering `Set.univ`.
3. **Separable Hilbert-space Operator Bernstein inequalities**:
   In `ProbabilityTheory`, `operator_bernstein_norm` proves that for mutually independent centered
   bounded self-adjoint random operators `Z i : Ω → (H →L[ℝ] H)` on a separable real Hilbert space
   `H` with `∑ i ∈ s_idx, ∫ (Z i ∘L Z i) ≤ V` (`0 ≤ V`, `V.nuclearENorm < ⊤`) and
   `‖∑ i ∈ s_idx, ∫ (Z i ∘L Z i)‖ ≤ R` (`0 < R`), for every `s > 0` with
   `R ≤ V.operatorTrace ∨ 2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)`,
   `μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖}` is at most
   `4 * (V.operatorTrace / R) * exp (-(s ^ 2 / 2) / (R + b * s / 3))`,
   alongside the unconditional `4 * max 1 (V.operatorTrace / R)` version
   `operator_bernstein_norm_max_one`, the empirical-average specialization
   `operator_bernstein_norm_avg`, and the Minsker `28 * (V.operatorTrace / R)` form
   `operator_bernstein_norm_avg_minsker`.
4. **Nontrivial witnesses**:
   Concrete positive witnesses on `EuclideanSpace ℝ (Fin 2)` and on the infinite-dimensional
   separable Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` (Rademacher-signed rank-one operator along
   `lp.single 2 0 1`), plus a negative sharpness witness showing that dropping `0 < s` breaks the
   inequality at `(V = 0, s = 0)`.

## Main declarations

* `Matrix.PosSemidef.trace_exp_smul_sub_one_le_of_le_of_norm_le`,
  `Matrix.probReal_lambdaMax_ge_le_of_trace_exp_mgf_of_norm_le`,
  `Matrix.intrinsic_matrix_bernstein_lambdaMax_of_norm_le`,
  `Matrix.intrinsic_matrix_bernstein_norm_of_norm_le`,
  `Matrix.intrinsic_matrix_bernstein_lambdaMax_of_norm_le_max_one`,
  `Matrix.intrinsic_matrix_bernstein_norm_of_norm_le_max_one`
* `ContinuousLinearMap.compressionMatrix`, `ContinuousLinearMap.compressionMatrix_def`,
  `ContinuousLinearMap.compressionMatrix_apply`, `ContinuousLinearMap.compressionMatrixCLM`,
  `ContinuousLinearMap.compressionMatrixCLM_apply`,
  `ContinuousLinearMap.isSymm_compressionMatrix`,
  `ContinuousLinearMap.posSemidef_compressionMatrix`,
  `ContinuousLinearMap.compressionMatrix_mono`,
  `ContinuousLinearMap.norm_compressionMatrix_le`,
  `ContinuousLinearMap.compressionMatrix_sq_le_compressionMatrix_comp`,
  `ContinuousLinearMap.trace_compressionMatrix_le_operatorTrace`,
  `ContinuousLinearMap.norm_compressionMatrix_mono`,
  `ContinuousLinearMap.iSup_norm_compressionMatrix_eq_norm`
* `ProbabilityTheory.operator_bernstein_norm`,
  `ProbabilityTheory.operator_bernstein_norm_max_one`,
  `ProbabilityTheory.operator_bernstein_norm_avg`,
  `ProbabilityTheory.operator_bernstein_norm_avg_minsker`
* `ProbabilityTheory.operator_bernstein_witness_fin_two`,
  `ProbabilityTheory.operator_bernstein_witness_lp_two`,
  `ProbabilityTheory.not_operator_bernstein_of_zero_variance_zero_threshold`

## References

* Cong Ma, Reese Pathak, Martin J. Wainwright, *Optimally tackling covariate shift in RKHS-based
  nonparametric regression*, arXiv:2205.02986 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset InnerProductSpace MeasureTheory NormedSpace ProbabilityTheory Set
open TopologicalSpace Topology
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Relaxed-Variance-Bound Finite-Dimensional Matrix Bernstein -/

namespace Matrix

private lemma isSymm_finsetSum {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsSymm]
  | @insert a s' ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s')).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isSymm_sum_ae {d ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ι → Ω → Matrix d d ℝ} (s : Finset ι) (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZs] with ω hω; exact isSymm_finsetSum hω

private lemma aemeasurable_finsetSum {d ι Ω : Type*} [Finite d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [sum_insert ha]; exact (hZm a).add ih

private lemma norm_sum_le_ae {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ι → Ω → Matrix d d ℝ} {b : ℝ} (s : Finset ι)
    (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * b := by
  classical
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hZb] with ω hω
  exact (norm_sum_le s fun i ↦ Z i ω).trans ((sum_le_sum fun i hi ↦ hω i hi).trans (by simp))

private lemma integrable_trace_exp_smul {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) : Integrable (fun ω ↦ (exp (θ • Y ω)).trace) μ := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have htr : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
  have hc : Continuous fun M : Matrix d d ℝ ↦ (exp (θ • M)).trace :=
    htr.comp (NormedSpace.exp_continuous.comp (continuous_const_smul θ))
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (θ * B)) ?_
  filter_upwards [hYs, hYb] with ω hs hb
  have hH := isHermitian_iff_isSymm.mpr (hs.smul θ)
  have hexp_le : ‖exp (θ • Y ω)‖ ≤ Real.exp (θ * B) := by
    rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
    refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    have heig : |hH.eigenvalues i| ≤ ‖θ • Y ω‖ := by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
    exact heig.trans (by
      simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hb hθ)
  exact (norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _))

private lemma trace_exp_sub_one_sub_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    (exp (θ • A) - 1 - θ • A).trace =
      ∑ i : d, (Real.exp (θ * hA.eigenvalues i) - 1 - θ * hA.eigenvalues i) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcA : (θ • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  rw [trace_sub, trace_sub, ← CFC.real_exp_eq_normedSpace_exp hcA.isSelfAdjoint,
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint, hA.trace_cfc,
    trace_one, trace_smul, smul_eq_mul, hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]

private lemma exp_sub_one_sub_le_trace_of_lambdaMax_ge {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsHermitian) {θ s : ℝ} (hθ : 0 ≤ θ) (hs : 0 < s)
    (hlam : s ≤ A.lambdaMax) :
    Real.exp (θ * s) - 1 - θ * s ≤ (exp (θ • A) - 1 - θ • A).trace := by
  have : Nonempty d := by
    by_contra h; have : IsEmpty d := not_nonempty_iff.mp h; rw [lambdaMax_empty] at hlam; linarith
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [trace_exp_sub_one_sub_eq_sum hA θ]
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

private lemma measureReal_norm_ge_le_add_lambdaMax {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm) (s : ℝ) :
    μ.real {ω | s ≤ ‖Y ω‖} ≤
      μ.real {ω | s ≤ (Y ω).lambdaMax} + μ.real {ω | s ≤ (-Y ω).lambdaMax} := by
  have hsub : {ω | s ≤ ‖Y ω‖} ⊆
      ({ω | s ≤ (Y ω).lambdaMax} ∪ {ω | s ≤ (-Y ω).lambdaMax}) ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
    if hsy : (Y ω).IsSymm then Or.inl (by
      dsimp only [mem_ofPred_eq] at hω; rwa [hsy.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω)
    else Or.inr hsy
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((by simp [Measure.real, ae_iff.mp hYs] : _ = _).trans_le (measureReal_union_le _ _)))

private lemma two_div_five_lt_log_two : (2 / 5 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp (2 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
    rw [← Real.exp_natCast_mul, show Real.exp ((5 : ℕ) * (2 / 5 : ℝ)) = Real.exp 1 * Real.exp 1 by
      rw [← Real.exp_add]; norm_num]; nlinarith [Real.exp_pos 1]
  by_contra h; push Not at h; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 5]

/-- Sharp scalar ratio inequality for `u ≥ 3 / 8` (strictly below `2 / 5`), enabling
closed-threshold continuity at `u = 2 / 5` during the infinite-dimensional limit. -/
private lemma exp_mul_exp_sub_one_le_two_mul_exp_two_mul_of_three_eighths {u : ℝ}
    (hu : 3 / 8 ≤ u) :
    Real.exp u * (Real.exp u - 1) ≤ 2 * (Real.exp (2 * u) - 1 - 2 * u) := by
  have hu0 : 0 ≤ u := by linarith
  have h1 := Real.sum_le_exp_of_nonneg hu0 4
  have h2 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * u) 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h1 h2
  have hexp2 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]
  have hpoly : 0 ≤ (3 / 2 : ℝ) * u ^ 2 + (5 / 2) * u - 1 := by nlinarith
  nlinarith [mul_nonneg hu0 hpoly]

private lemma exp_sub_one_div_le_of_le {c x R : ℝ} (hx : 0 < x) (hxR : x ≤ R) :
    (Real.exp (c * x) - 1) / x ≤ (Real.exp (c * R) - 1) / R := by
  have hR : 0 < R := hx.trans_le hxR
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (c * R))
    (sub_nonneg.mpr ((div_le_one hR).mpr hxR)) (div_nonneg hx.le hR.le) (by ring)
  rw [show (1 - x / R) • (0 : ℝ) + (x / R) • (c * R) = c * x by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hR.ne'], Real.exp_zero] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  rw [div_le_div_iff₀ hx hR]
  have hmul := mul_le_mul_of_nonneg_left hconv hR.le
  have : R * (1 - x / R + x / R * Real.exp (c * R)) = R - x + x * Real.exp (c * R) := by
    field_simp [hR.ne']
  linarith

private lemma posSemidef_trace_nonneg_local {d : Type*} [Fintype d] {V : Matrix d d ℝ}
    (hV : V.PosSemidef) : 0 ≤ V.trace := by
  classical
  rw [hV.isHermitian.trace_eq_sum_eigenvalues]
  exact sum_nonneg fun i _ ↦ hV.eigenvalues_nonneg i

private lemma posSemidef_integral_of_ae {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix d d ℝ} (hf_int : Integrable f μ)
    (hf_psd : ∀ᵐ ω ∂μ, (f ω).PosSemidef) : (∫ ω, f ω ∂μ).PosSemidef := by
  let T : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hsymm : (∫ ω, f ω ∂μ).IsSymm := by
    have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
    change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ; rw [hT]
    exact integral_congr_ae (by
      filter_upwards [hf_psd] with ω hω; exact isHermitian_iff_isSymm.mp hω.1)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  let L : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  change 0 ≤ L (∫ ω, f ω ∂μ)
  rw [← L.integral_comp_comm hf_int]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf_psd] with ω hω
  exact hω.re_dotProduct_nonneg v

private lemma posSemidef_sum_integral_sq {d ι Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → Matrix d d ℝ}
    (hZm : ∀ i, AEMeasurable (Z i) μ) {s : Finset ι} {b : ℝ}
    (hZs : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) :
    (∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ).PosSemidef := by
  classical
  have hterm (i : ι) (hi : i ∈ s) : (∫ ω, (Z i ω) ^ 2 ∂μ).PosSemidef := by
    refine posSemidef_integral_of_ae (Integrable.of_bound
      ((hZm i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
        filter_upwards [hZb i hi] with ω hω
        exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))) ?_
    filter_upwards [hZs i hi] with ω hω
    have hH : (Z i ω)ᴴ = Z i ω := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hω.eq
    rw [sq, show Z i ω * Z i ω = (Z i ω)ᴴ * Z i ω by rw [hH]]
    exact posSemidef_conjTranspose_mul_self (Z i ω)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr
    (isSymm_finsetSum fun i hi ↦ isHermitian_iff_isSymm.mp (hterm i hi).1)) fun v ↦ ?_
  simp only [sum_mulVec, dotProduct_sum]
  exact sum_nonneg fun i hi ↦ (hterm i hi).re_dotProduct_nonneg v

section RelaxedMatrixBernstein

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Relaxed intrinsic-dimension trace-exponential bound**: for any positive-semidefinite
`V₀ ≤ V` with `‖V₀‖ ≤ R` (`0 < R`) and any `c ≥ 0`,
`(exp (c • V₀) - 1).trace ≤ (V.trace / R) * (exp (c * R) - 1)`. -/
theorem PosSemidef.trace_exp_smul_sub_one_le_of_le_of_norm_le {V₀ V : Matrix d d ℝ}
    (hV₀ : V₀.PosSemidef) (hV₀_le : V₀ ≤ V) {R : ℝ} (hR : 0 < R) (hV₀_norm : ‖V₀‖ ≤ R)
    {c : ℝ} (hc : 0 ≤ c) :
    (exp (c • V₀) - 1).trace ≤ (V.trace / R) * (Real.exp (c * R) - 1) := by
  have htr_le : V₀.trace ≤ V.trace := by
    have hdiff : 0 ≤ (V - V₀).trace := posSemidef_trace_nonneg_local (Matrix.le_iff.mp hV₀_le)
    rw [trace_sub] at hdiff; linarith
  have hV_tr_nn : 0 ≤ V.trace := (posSemidef_trace_nonneg_local hV₀).trans htr_le
  have hexpR_nn : 0 ≤ Real.exp (c * R) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc hR.le))
  by_cases h0 : V₀ = 0
  · subst h0; simp only [smul_zero, exp_zero, sub_self, trace_zero]
    exact mul_nonneg (div_nonneg hV_tr_nn hR.le) hexpR_nn
  · have hpos : 0 < ‖V₀‖ := norm_pos_iff.mpr h0
    have h1 := hV₀.trace_exp_smul_sub_one_le c
    rw [intrinsicDim_def] at h1
    have h2 : (V₀.trace / ‖V₀‖) * (Real.exp (c * ‖V₀‖) - 1) ≤
        (V₀.trace / R) * (Real.exp (c * R) - 1) := by
      have hdiv := exp_sub_one_div_le_of_le (c := c) hpos hV₀_norm
      have hmul := mul_le_mul_of_nonneg_left hdiv (posSemidef_trace_nonneg_local hV₀)
      simpa only [div_mul_eq_mul_div, mul_div_assoc] using hmul
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right htr_le hR.le) hexpR_nn)

/-- **Abstract relaxed-variance centered-MGF to one-sided tail bound**: if centered bounded
symmetric `Y` satisfies `∫ (exp (θ • Y) - 1).trace ≤ D * (exp (g(θ) * R) - 1)` for all
`θ ∈ [0, 3 / b)` with `0 < R` and `0 ≤ D`, then for every `s > 0` satisfying either
`D = 0`, `1 ≤ D`, or `3 / 8 ≤ (s ^ 2 / 2) / (R + b * s / 3)`,
`μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ 2 * D * exp (-(s ^ 2 / 2) / (R + b * s / 3))`. -/
theorem probReal_lambdaMax_ge_le_of_trace_exp_mgf_of_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Matrix d d ℝ}
    (hYm : AEMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, (Y ω).IsSymm)
    {B : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) (hYmean : ∫ ω, Y ω ∂μ = 0)
    {b R D : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (hD : 0 ≤ D)
    (hmgf : ∀ θ : ℝ, 0 ≤ θ → θ * b < 3 →
      ∫ ω, (exp (θ • Y ω) - 1).trace ∂μ ≤
        D * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * R) - 1))
    {s : ℝ} (hs : 0 < s)
    (hreg : D = 0 ∨ 1 ≤ D ∨ 3 / 8 ≤ (s ^ 2 / 2) / (R + b * s / 3)) :
    μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
      2 * D * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable B hYb
  have hmarkov {θ : ℝ} (hθ : 0 ≤ θ) (hθb : θ * b < 3) :
      (Real.exp (θ * s) - 1 - θ * s) * μ.real {ω | s ≤ (Y ω).lambdaMax} ≤
        D * (Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * R) - 1) := by
    let f : Ω → ℝ := fun ω ↦ (exp (θ • Y ω) - 1 - θ • Y ω).trace
    have hexp_int := integrable_trace_exp_smul hYm hYs hYb hθ
    let trCLM : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.trace, map_add' := trace_add, map_smul' := fun _ _ ↦ by simp }
    have htrY : Integrable (fun ω ↦ (θ • Y ω).trace) μ := trCLM.integrable_comp (hY_int.smul θ)
    have h1_int : Integrable (fun ω ↦ (exp (θ • Y ω) - 1).trace) μ :=
      (hexp_int.sub (integrable_const (1 : Matrix d d ℝ).trace)).congr
        (Filter.Eventually.of_forall fun _ ↦ (trace_sub _ _).symm)
    set ε : ℝ := Real.exp (θ * s) - 1 - θ * s
    have hsub : {ω | s ≤ (Y ω).lambdaMax} ⊆ {ω | ε ≤ f ω} ∪ {ω | ¬ (Y ω).IsSymm} := fun ω hω ↦
      if hsy : (Y ω).IsSymm then Or.inl (exp_sub_one_sub_le_trace_of_lambdaMax_ge
        (isHermitian_iff_isSymm.mpr hsy) hθ hs hω) else Or.inr hsy
    calc ε * μ.real {ω | s ≤ (Y ω).lambdaMax}
        ≤ ε * μ.real {ω | ε ≤ f ω} := mul_le_mul_of_nonneg_left
            ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
              (by simp [Measure.real, ae_iff.mp hYs]))) (by linarith [Real.add_one_le_exp (θ * s)])
      _ ≤ ∫ ω, f ω ∂μ := mul_meas_ge_le_integral_of_nonneg (by
            filter_upwards [hYs] with ω hω; change 0 ≤ (exp (θ • Y ω) - 1 - θ • Y ω).trace
            rw [trace_exp_sub_one_sub_eq_sum (isHermitian_iff_isSymm.mpr hω) θ]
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
  set denom : ℝ := R + b * s / 3; have hdp : 0 < denom := by positivity
  set u : ℝ := (s ^ 2 / 2) / denom; rw [neg_div denom (s ^ 2 / 2)]
  have hlarge (hu38 : 3 / 8 ≤ u) :
      μ.real {ω | s ≤ (Y ω).lambdaMax} ≤ 2 * D * Real.exp (-u) := by
    set θ : ℝ := s / denom
    have hm := hmarkov (div_pos hs hdp).le (by
      rw [show θ * b = s * b / denom by simp [θ, div_mul_eq_mul_div], div_lt_iff₀ hdp]
      simp only [denom]; linarith)
    have h1sub : 1 - θ * b / 3 = R / denom := by
      simp only [θ, denom]; field_simp [hdp.ne']; ring
    rw [show θ * s = 2 * u by simp only [θ, u]; field_simp [hdp.ne'],
      show (θ ^ 2 / (2 * (1 - θ * b / 3))) * R = u by
        rw [h1sub]; simp only [θ, u]; field_simp [hdp.ne', hR.ne']] at hm
    have hmul : Real.exp u - 1 ≤ 2 * Real.exp (-u) * (Real.exp (2 * u) - 1 - 2 * u) := by
      rw [Real.exp_neg]; simpa only [div_eq_inv_mul, mul_assoc, mul_left_comm] using
        (le_div_iff₀' (Real.exp_pos u)).mpr
          (exp_mul_exp_sub_one_le_two_mul_exp_two_mul_of_three_eighths hu38)
    exact le_of_mul_le_mul_left (hm.trans ((mul_le_mul_of_nonneg_left hmul hD).trans_eq (by ring)))
      (by linarith [Real.add_one_lt_exp (ne_of_gt (by linarith : 0 < 2 * u))])
  rcases hreg with rfl | hD1 | hu38
  · set θ : ℝ := 1 / (b + 1); have hθ_pos : 0 < θ := by positivity
    have hm := hmarkov hθ_pos.le (by
      have : b / (b + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      rw [show θ * b = b / (b + 1) by simp [θ, div_eq_mul_inv, mul_comm]]; linarith)
    simp only [zero_mul, mul_zero] at hm ⊢
    nlinarith [Real.add_one_lt_exp (ne_of_gt (mul_pos hθ_pos hs)),
      measureReal_nonneg (μ := μ) (s := {ω | s ≤ (Y ω).lambdaMax})]
  · by_cases hu : u ≤ Real.log 2
    · have hexp : (1 / 2 : ℝ) ≤ Real.exp (-u) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]]
        exact Real.exp_le_exp.mpr (neg_le_neg hu)
      nlinarith [measureReal_le_one (μ := μ) (s := {ω | s ≤ (Y ω).lambdaMax})]
    · push Not at hu; exact hlarge (by linarith [two_div_five_lt_log_two])
  · exact hlarge hu38

section RelaxedIndependentTail

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ι → Ω → Matrix d d ℝ}

private lemma intrinsic_matrix_bernstein_lambdaMax_aux (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b R D : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (hD : 0 ≤ D) (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0) (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ R) (hVD : V.trace / R ≤ D)
    {s : ℝ} (hs : 0 < s) (hreg : D = 0 ∨ 1 ≤ D ∨ 3 / 8 ≤ (s ^ 2 / 2) / (R + b * s / 3)) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      2 * D * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) := by
  have hV₀_psd := posSemidef_sum_integral_sq hZ_meas hZ_symm hZ_bdd
  have hYmean : ∫ ω, (∑ i ∈ s_idx, Z i ω) ∂μ = 0 := by
    rw [integral_finsetSum s_idx fun i hi ↦
      Integrable.of_bound (hZ_meas i).aestronglyMeasurable b (hZ_bdd i hi)]
    exact sum_eq_zero hZ_mean
  refine probReal_lambdaMax_ge_le_of_trace_exp_mgf_of_norm_le
    (aemeasurable_finsetSum hZ_meas s_idx) (isSymm_sum_ae s_idx hZ_symm)
    (norm_sum_le_ae s_idx hZ_bdd) hYmean hb hR hD (fun θ hθ hθb ↦ ?_) hs hreg
  have hg_nn : 0 ≤ θ ^ 2 / (2 * (1 - θ * b / 3)) := div_nonneg (sq_nonneg θ) (by linarith)
  have hexp_nn : 0 ≤ Real.exp ((θ ^ 2 / (2 * (1 - θ * b / 3))) * R) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hg_nn hR.le))
  exact ((integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd le_rfl hθ
    hθb).trans (hV₀_psd.trace_exp_smul_sub_one_le_of_le_of_norm_le hV_le hR hV_norm hg_nn)).trans
    (mul_le_mul_of_nonneg_right hVD hexp_nn)

private lemma intrinsic_matrix_bernstein_norm_aux (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b R D : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (hD : 0 ≤ D) (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0) (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : Matrix d d ℝ} (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ R) (hVD : V.trace / R ≤ D)
    {s : ℝ} (hs : 0 < s) (hreg : D = 0 ∨ 1 ≤ D ∨ 3 / 8 ≤ (s ^ 2 / 2) / (R + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * D * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) := by
  have hpos := intrinsic_matrix_bernstein_lambdaMax_aux hZ_ind hZ_meas hb hR hD hZ_symm hZ_mean
    hZ_bdd hV_le hV_norm hVD hs hreg
  have hneg := intrinsic_matrix_bernstein_lambdaMax_aux (Z := fun i ω ↦ -Z i ω)
    (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg) hb hR hD
    (fun i hi ↦ by filter_upwards [hZ_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero])
    (fun i hi ↦ by filter_upwards [hZ_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    (by simpa only [neg_sq] using hV_le) (by simpa only [neg_sq] using hV_norm) hVD hs hreg
  have hunion := measureReal_norm_ge_le_add_lambdaMax (μ := μ) (isSymm_sum_ae s_idx hZ_symm) s
  rw [show {ω | s ≤ (-(∑ i ∈ s_idx, Z i ω)).lambdaMax} =
      {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).lambdaMax} by ext ω; simp [sum_neg_distrib]] at hunion
  linarith

/-- **Relaxed-variance-bound intrinsic-dimension Matrix Bernstein inequality (one-sided
`lambdaMax`)**: for independent centered bounded symmetric `Z i` (`i ∈ s_idx`) with
`∑ i ∈ s_idx, ∫ (Z i) ^ 2 ≤ V`, `‖∑ i ∈ s_idx, ∫ (Z i) ^ 2‖ ≤ R` (`0 < R`), and `0 < s`,
whenever `R ≤ V.trace` or `2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)`,
`μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax}` is at most
`2 * (V.trace / R) * exp (-(s ^ 2 / 2) / (R + b * s / 3))`. -/
theorem intrinsic_matrix_bernstein_lambdaMax_of_norm_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ}
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (hreg : R ≤ V.trace ∨ 2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      2 * (V.trace / R) * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) := by
  have hV_tr_nn : 0 ≤ V.trace := by
    have h0 := posSemidef_trace_nonneg_local (posSemidef_sum_integral_sq hZ_meas hZ_symm hZ_bdd)
    have hdiff := posSemidef_trace_nonneg_local (Matrix.le_iff.mp hV_le)
    rw [trace_sub] at hdiff; linarith
  refine intrinsic_matrix_bernstein_lambdaMax_aux hZ_ind hZ_meas hb hR (div_nonneg hV_tr_nn hR.le)
    hZ_symm hZ_mean hZ_bdd hV_le hV_norm le_rfl hs ?_
  rcases hreg with hRV | hu
  · exact Or.inr (Or.inl ((one_le_div hR).mpr hRV))
  · exact Or.inr (Or.inr (by linarith))

/-- **Relaxed-variance-bound intrinsic-dimension Matrix Bernstein inequality (two-sided operator
norm)** with prefactor `4 * (V.trace / R)`: holds for every `s > 0` whenever `R ≤ V.trace` or
`2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)`. -/
theorem intrinsic_matrix_bernstein_norm_of_norm_le (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ}
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (hreg : R ≤ V.trace ∨ 2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * (V.trace / R) * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) := by
  have hV_tr_nn : 0 ≤ V.trace := by
    have h0 := posSemidef_trace_nonneg_local (posSemidef_sum_integral_sq hZ_meas hZ_symm hZ_bdd)
    have hdiff := posSemidef_trace_nonneg_local (Matrix.le_iff.mp hV_le)
    rw [trace_sub] at hdiff; linarith
  refine intrinsic_matrix_bernstein_norm_aux hZ_ind hZ_meas hb hR (div_nonneg hV_tr_nn hR.le)
    hZ_symm hZ_mean hZ_bdd hV_le hV_norm le_rfl hs ?_
  rcases hreg with hRV | hu
  · exact Or.inr (Or.inl ((one_le_div hR).mpr hRV))
  · exact Or.inr (Or.inr (by linarith))

/-- **Unconditional relaxed-variance-bound Matrix Bernstein inequality (one-sided `lambdaMax`)**
with prefactor `2 * max 1 (V.trace / R)` (valid for all `s > 0` and all `R > 0`). -/
theorem intrinsic_matrix_bernstein_lambdaMax_of_norm_le_max_one (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ}
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ R) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).lambdaMax} ≤
      2 * max 1 (V.trace / R) * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) :=
  intrinsic_matrix_bernstein_lambdaMax_aux hZ_ind hZ_meas hb hR (by positivity) hZ_symm hZ_mean
    hZ_bdd hV_le hV_norm (le_max_right 1 _) hs (Or.inr (Or.inl (le_max_left 1 _)))

/-- **Unconditional relaxed-variance-bound Matrix Bernstein inequality (two-sided operator norm)**
with prefactor `4 * max 1 (V.trace / R)`, valid for every `s > 0` and every `R > 0`. -/
theorem intrinsic_matrix_bernstein_norm_of_norm_le_max_one (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ) {s_idx : Finset ι} {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (hZ_symm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsSymm) (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b) {V : Matrix d d ℝ}
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ R) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * max 1 (V.trace / R) * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) :=
  intrinsic_matrix_bernstein_norm_aux hZ_ind hZ_meas hb hR (by positivity) hZ_symm hZ_mean hZ_bdd
    hV_le hV_norm (le_max_right 1 _) hs (Or.inr (Or.inl (le_max_left 1 _)))

end RelaxedIndependentTail

end RelaxedMatrixBernstein

end Matrix

/-! ### 2. Finite-Dimensional Hilbert-Basis Galerkin Compression -/

namespace ContinuousLinearMap

section GalerkinCompressionBasic

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Finite-dimensional Galerkin compression matrix** of `T : H →L[ℝ] H` with respect to a finite
subset `F : Finset κ` of a Hilbert basis `b : HilbertBasis κ ℝ H`, having entries
`(i, j) ↦ ⟪b i.1, T (b j.1)⟫_ℝ`. -/
def compressionMatrix (b : HilbertBasis κ ℝ H) (F : Finset κ) (T : H →L[ℝ] H) : Matrix F F ℝ :=
  Matrix.of fun i j ↦ ⟪b i.val, T (b j.val)⟫_ℝ

/-- Definitional unfolding of `ContinuousLinearMap.compressionMatrix`. -/
lemma compressionMatrix_def (b : HilbertBasis κ ℝ H) (F : Finset κ) (T : H →L[ℝ] H) :
    compressionMatrix b F T = Matrix.of fun i j ↦ ⟪b i.val, T (b j.val)⟫_ℝ := by rfl

@[simp, grind =]
lemma compressionMatrix_apply (b : HilbertBasis κ ℝ H) (F : Finset κ) (T : H →L[ℝ] H) (i j : F) :
    compressionMatrix b F T i j = ⟪b i.val, T (b j.val)⟫_ℝ := by rfl

@[simp, grind =]
lemma compressionMatrix_zero (b : HilbertBasis κ ℝ H) (F : Finset κ) :
    compressionMatrix b F (0 : H →L[ℝ] H) = 0 := by
  ext i j; simp

@[simp, grind =]
lemma compressionMatrix_add (b : HilbertBasis κ ℝ H) (F : Finset κ) (S T : H →L[ℝ] H) :
    compressionMatrix b F (S + T) = compressionMatrix b F S + compressionMatrix b F T := by
  ext i j; simp [inner_add_right]

@[simp, grind =]
lemma compressionMatrix_sub (b : HilbertBasis κ ℝ H) (F : Finset κ) (S T : H →L[ℝ] H) :
    compressionMatrix b F (S - T) = compressionMatrix b F S - compressionMatrix b F T := by
  ext i j; simp [inner_sub_right]

@[simp, grind =]
lemma compressionMatrix_neg (b : HilbertBasis κ ℝ H) (F : Finset κ) (T : H →L[ℝ] H) :
    compressionMatrix b F (-T) = -compressionMatrix b F T := by
  ext i j; simp

@[simp, grind =]
lemma compressionMatrix_smul (b : HilbertBasis κ ℝ H) (F : Finset κ) (c : ℝ) (T : H →L[ℝ] H) :
    compressionMatrix b F (c • T) = c • compressionMatrix b F T := by
  ext i j; simp [inner_smul_right]

private lemma dotProduct_compressionMatrix_mulVec (b : HilbertBasis κ ℝ H) (F : Finset κ)
    (T : H →L[ℝ] H) (x y : F → ℝ) :
    x ⬝ᵥ (compressionMatrix b F T) *ᵥ y =
      ⟪∑ i : F, x i • b i.val, T (∑ j : F, y j • b j.val)⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, compressionMatrix_apply, map_sum, map_smul, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, conj_trivial, mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_sum_smul_hilbertBasis (b : HilbertBasis κ ℝ H) (F : Finset κ)
    (x : EuclideanSpace ℝ F) :
    ‖∑ i : F, x.ofLp i • b i.val‖ = ‖x‖ := by
  have hsq : ‖∑ i : F, x.ofLp i • b i.val‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    have horth : Orthonormal ℝ (fun i : F ↦ b i.val) :=
      b.orthonormal.comp Subtype.val Subtype.val_injective
    have hinner := horth.inner_sum x.ofLp x.ofLp Finset.univ
    simp only [conj_trivial] at hinner
    rw [hinner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Operator-norm contraction of Galerkin compression**:
`‖compressionMatrix b F T‖ ≤ ‖T‖` under `Matrix.Norms.L2Operator`. -/
theorem norm_compressionMatrix_le [DecidableEq κ] (b : HilbertBasis κ ℝ H) (F : Finset κ)
    (T : H →L[ℝ] H) : ‖compressionMatrix b F T‖ ≤ ‖T‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  set y : EuclideanSpace ℝ F := Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F T) x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; positivity
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsq : ‖y‖ ^ 2 ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
      have h1 : ‖y‖ ^ 2 = ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F T) x⟫_ℝ :=
        (real_inner_self_eq_norm_sq y).symm
      rw [h1, Matrix.inner_toEuclideanCLM, dotProduct_compressionMatrix_mulVec]
      calc ⟪∑ i : F, y.ofLp i • b i.val, T (∑ j : F, x.ofLp j • b j.val)⟫_ℝ
          ≤ ‖∑ i : F, y.ofLp i • b i.val‖ * ‖T (∑ j : F, x.ofLp j • b j.val)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖∑ i : F, y.ofLp i • b i.val‖ * (‖T‖ * ‖∑ j : F, x.ofLp j • b j.val‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
        _ = ‖T‖ * ‖x‖ * ‖y‖ := by
            rw [norm_sum_smul_hilbertBasis b F y, norm_sum_smul_hilbertBasis b F x]; ring
    nlinarith

/-- **Bundled continuous linear Galerkin compression map**
`compressionMatrixCLM b F : (H →L[ℝ] H) →L[ℝ] Matrix F F ℝ` (under `Matrix.Norms.L2Operator`),
having operator norm at most `1`. -/
def compressionMatrixCLM [DecidableEq κ] (b : HilbertBasis κ ℝ H) (F : Finset κ) :
    (H →L[ℝ] H) →L[ℝ] Matrix F F ℝ :=
  LinearMap.mkContinuous
    { toFun := compressionMatrix b F
      map_add' := compressionMatrix_add b F
      map_smul' := fun c T ↦ compressionMatrix_smul b F c T }
    1 (fun T ↦ by
      change ‖compressionMatrix b F T‖ ≤ 1 * ‖T‖
      simpa only [one_mul] using norm_compressionMatrix_le b F T)

@[simp, grind =]
lemma compressionMatrixCLM_apply [DecidableEq κ] (b : HilbertBasis κ ℝ H) (F : Finset κ)
    (T : H →L[ℝ] H) : compressionMatrixCLM b F T = compressionMatrix b F T := by rfl

lemma norm_compressionMatrixCLM_le [DecidableEq κ] (b : HilbertBasis κ ℝ H) (F : Finset κ) :
    ‖compressionMatrixCLM b F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Monotonicity of the Galerkin compression norm in the finite index set `F`. -/
theorem norm_compressionMatrix_mono [DecidableEq κ] (b : HilbertBasis κ ℝ H)
    {F₁ F₂ : Finset κ} (hF : F₁ ⊆ F₂) (T : H →L[ℝ] H) :
    ‖compressionMatrix b F₁ T‖ ≤ ‖compressionMatrix b F₂ T‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let extVec : EuclideanSpace ℝ F₂ := WithLp.toLp 2 fun j : F₂ ↦
    if hj : j.val ∈ F₁ then x.ofLp ⟨j.val, hj⟩ else 0
  have hext_norm : ‖extVec‖ = ‖x‖ := by
    have hsq : ‖extVec‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, extVec, Real.norm_eq_abs, sq_abs]
      let g : κ → ℝ := fun j ↦ (if hj : j ∈ F₁ then x.ofLp ⟨j, hj⟩ else 0) ^ 2
      have h1 : ∑ j : F₂, (if hj : j.val ∈ F₁ then x.ofLp ⟨j.val, hj⟩ else 0) ^ 2 = ∑ j ∈ F₂, g j :=
        Finset.sum_attach F₂ g
      have h2 : ∑ j ∈ F₁, g j = ∑ j : F₁, x.ofLp j ^ 2 := by
        rw [← Finset.sum_attach F₁ g]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.property]
      rw [h1, ← h2]
      exact (Finset.sum_subset hF fun j _ hj ↦ by simp [g, hj]).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hmul_eq (i : F₁) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F₁ T) x).ofLp i =
        (Matrix.toEuclideanCLM (𝕜 :=
            ℝ) (compressionMatrix b F₂ T) extVec).ofLp ⟨i.val, hF i.property⟩ := by
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, compressionMatrix_apply,
      extVec]
    let g : κ → ℝ := fun j ↦
      ⟪b i.val, T (b j)⟫_ℝ * (if hj : j ∈ F₁ then x.ofLp ⟨j, hj⟩ else 0)
    have h1 : ∑ j : F₁, ⟪b i.val, T (b j.val)⟫_ℝ * x.ofLp j = ∑ j ∈ F₁, g j := by
      rw [← Finset.sum_attach F₁ g]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.property]
    have h2 : ∑ j : F₂, ⟪b i.val, T (b j.val)⟫_ℝ *
        (if hj : j.val ∈ F₁ then x.ofLp ⟨j.val, hj⟩ else 0) = ∑ j ∈ F₂, g j :=
      Finset.sum_attach F₂ g
    rw [h1, h2]
    exact Finset.sum_subset hF fun j _ hj ↦ by simp [g, hj]
  have hnorm_le :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F₁ T) x‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F₂ T) extVec‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simp_rw [hmul_eq]
    let emb : F₁ ↪ F₂ := ⟨fun i ↦ ⟨i.val, hF i.property⟩, fun _ _ h ↦
      Subtype.ext (congrArg (fun z : F₂ ↦ z.val) h)⟩
    calc ∑ i : F₁, ((Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F₂ T) extVec).ofLp
            (emb i)) ^ 2
        = ∑ j ∈ Finset.univ.map emb,
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F₂ T) extVec).ofLp j) ^ 2 := by
          rw [Finset.sum_map]
      _ ≤ ∑ j : F₂,
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b F₂ T) extVec).ofLp j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact hnorm_le.trans (((Matrix.toEuclideanCLM (𝕜 := ℝ)
    (compressionMatrix b F₂ T)).le_opNorm extVec).trans_eq (by rw [hext_norm]))

/-- **Monotone norm exhaustion of bounded operators by Galerkin compressions**: for any Hilbert
basis `b : HilbertBasis κ ℝ H` and any increasing chain `F : ℕ → Finset κ` covering `Set.univ`,
`⨆ m, ‖compressionMatrix b (F m) T‖ = ‖T‖`. -/
theorem iSup_norm_compressionMatrix_eq_norm [DecidableEq κ] (b : HilbertBasis κ ℝ H)
    {F : ℕ → Finset κ} (hF_mono : Monotone F) (hF_cover : ⋃ m, (F m : Set κ) = Set.univ)
    (T : H →L[ℝ] H) : (⨆ m, ‖compressionMatrix b (F m) T‖) = ‖T‖ := by
  have hbdd : BddAbove (Set.range fun m ↦ ‖compressionMatrix b (F m) T‖) :=
    ⟨‖T‖, by rintro _ ⟨m, rfl⟩; exact norm_compressionMatrix_le b (F m) T⟩
  refine le_antisymm (ciSup_le fun m ↦ norm_compressionMatrix_le b (F m) T) ?_
  set M : ℝ := ⨆ m, ‖compressionMatrix b (F m) T‖
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (le_ciSup hbdd 0)
  refine ContinuousLinearMap.opNorm_le_bound T hM_nn fun v ↦ ?_
  have hbil (u : H) : |⟪u, T v⟫_ℝ| ≤ M * ‖u‖ * ‖v‖ := by
    let proj (m : ℕ) (w : H) : H := ∑ i ∈ F m, b.repr w i • b i
    have hproj_tendsto (w : H) : Tendsto (fun m ↦ proj m w) atTop (𝓝 w) := by
      have hhas : Tendsto (fun s : Finset κ ↦ ∑ i ∈ s, b.repr w i • b i) atTop (𝓝 w) :=
        b.hasSum_repr w
      refine hhas.comp ?_
      rw [tendsto_atTop_atTop]
      intro s
      have hmem (x : κ) : ∃ m, x ∈ F m := by
        have hx : x ∈ ⋃ m, (F m : Set κ) := hF_cover ▸ Set.mem_univ x
        simpa only [Set.mem_iUnion, Finset.mem_coe] using hx
      choose mOf hmOf using hmem
      refine ⟨s.sup mOf, fun n hn ↦ ?_⟩
      intro x hx
      exact hF_mono ((Finset.le_sup hx).trans hn) (hmOf x)
    have hproj_norm (m : ℕ) (w : H) : ‖proj m w‖ ≤ ‖w‖ := by
      have hsq : ‖proj m w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
        simp only [conj_trivial, ← sq, b.repr_apply_apply]
        have hparseval : HasSum (fun i : κ ↦ (⟪b i, w⟫_ℝ) ^ 2) (‖w‖ ^ 2) := by
          have h1 := b.hasSum_inner_mul_inner w w
          rw [real_inner_self_eq_norm_sq] at h1
          exact h1.congr_fun fun i ↦ by rw [real_inner_comm, sq]
        exact sum_le_hasSum (F m) (fun i _ ↦ sq_nonneg _) hparseval
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hstep (m : ℕ) : |⟪proj m u, T (proj m v)⟫_ℝ| ≤ M * ‖u‖ * ‖v‖ := by
      let xu : EuclideanSpace ℝ (F m) := WithLp.toLp 2 fun i : F m ↦ b.repr u i.val
      let xv : EuclideanSpace ℝ (F m) := WithLp.toLp 2 fun i : F m ↦ b.repr v i.val
      have hpu : proj m u = ∑ i : F m, xu.ofLp i • b i.val := by
        simp only [proj, xu]; exact (Finset.sum_attach (F m) _).symm
      have hpv : proj m v = ∑ i : F m, xv.ofLp i • b i.val := by
        simp only [proj, xv]; exact (Finset.sum_attach (F m) _).symm
      rw [hpu, hpv, ← dotProduct_compressionMatrix_mulVec, ← Matrix.inner_toEuclideanCLM]
      calc |⟪xu, Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b (F m) T) xv⟫_ℝ|
          ≤ ‖xu‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b (F m) T) xv‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖xu‖ * (‖compressionMatrix b (F m) T‖ * ‖xv‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (compressionMatrix b (F m) T)).le_opNorm xv
        _ ≤ ‖xu‖ * (M * ‖xv‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_ciSup hbdd m) (norm_nonneg _)) (norm_nonneg _)
        _ = M * ‖proj m u‖ * ‖proj m v‖ := by
            rw [hpu, hpv, norm_sum_smul_hilbertBasis b (F m) xu,
              norm_sum_smul_hilbertBasis b (F m) xv]; ring
        _ ≤ M * ‖u‖ * ‖v‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hproj_norm m u) hM_nn) (hproj_norm m v)
              (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _))
    have htend : Tendsto (fun m ↦ |⟪proj m u, T (proj m v)⟫_ℝ|) atTop (𝓝 |⟪u, T v⟫_ℝ|) :=
      ((hproj_tendsto u).inner (T.continuous.tendsto v |>.comp (hproj_tendsto v))).abs
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  by_cases hTv : T v = 0
  · rw [hTv, norm_zero]; positivity
  · have hpos : 0 < ‖T v‖ := norm_pos_iff.mpr hTv
    have h1 := hbil (T v)
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
    nlinarith

end GalerkinCompressionBasic

section GalerkinCompressionComplete

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Galerkin compression preserves self-adjointness as matrix symmetry. -/
theorem isSymm_compressionMatrix (b : HilbertBasis κ ℝ H) (F : Finset κ) {T : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) : (compressionMatrix b F T).IsSymm := by
  ext i j
  change ⟪b j.val, T (b i.val)⟫_ℝ = ⟪b i.val, T (b j.val)⟫_ℝ
  rw [← adjoint_inner_left T, hT.adjoint_eq, real_inner_comm]

/-- Galerkin compression preserves positivity as positive semidefiniteness. -/
theorem posSemidef_compressionMatrix (b : HilbertBasis κ ℝ H) (F : Finset κ) {T : H →L[ℝ] H}
    (hT : 0 ≤ T) : (compressionMatrix b F T).PosSemidef := by
  have hpos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_compressionMatrix b F hpos.isSelfAdjoint)) fun x ↦ ?_
  simpa only [star_trivial, dotProduct_compressionMatrix_mulVec] using
    hpos.inner_nonneg_right (∑ i : F, x i • b i.val)

/-- Galerkin compression is monotone for the Loewner orders on `H →L[ℝ] H` and `Matrix F F ℝ`. -/
theorem compressionMatrix_mono (b : HilbertBasis κ ℝ H) (F : Finset κ) {S T : H →L[ℝ] H}
    (hST : S ≤ T) : compressionMatrix b F S ≤ compressionMatrix b F T := by
  rw [Matrix.le_iff, ← compressionMatrix_sub]
  exact posSemidef_compressionMatrix b F (sub_nonneg.mpr hST)

/-- **Square domination of Galerkin compression**: for any self-adjoint `T : H →L[ℝ] H`,
`(compressionMatrix b F T) ^ 2 ≤ compressionMatrix b F (T ∘L T)` (reflecting `P_F ≤ 1`). -/
theorem compressionMatrix_sq_le_compressionMatrix_comp [DecidableEq κ] (b : HilbertBasis κ ℝ H)
    (F : Finset κ) {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    (compressionMatrix b F T) ^ 2 ≤ compressionMatrix b F (T ∘L T) := by
  have hsymm_sq : ((compressionMatrix b F T) ^ 2).IsSymm := by
    rw [sq, Matrix.IsSymm, Matrix.transpose_mul, (isSymm_compressionMatrix b F hT).eq]
  have hsymm_comp : (compressionMatrix b F (T ∘L T)).IsSymm :=
    isSymm_compressionMatrix b F (by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hT ⊢
      intro x y
      change ⟪(T : H →ₗ[ℝ] H) (T x), y⟫_ℝ = ⟪x, (T : H →ₗ[ℝ] H) (T y)⟫_ℝ
      rw [hT (T x) y]
      exact hT x (T y))
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hsymm_comp.sub hsymm_sq)) fun x ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  set u : H := ∑ i : F, x i • b i.val
  have hrhs : x ⬝ᵥ compressionMatrix b F (T ∘L T) *ᵥ x = ‖T u‖ ^ 2 := by
    rw [dotProduct_compressionMatrix_mulVec]
    change ⟪u, T (T u)⟫_ℝ = ‖T u‖ ^ 2
    rw [← adjoint_inner_left T, hT.adjoint_eq, real_inner_self_eq_norm_sq]
  have hlhs : x ⬝ᵥ (compressionMatrix b F T) ^ 2 *ᵥ x = ∑ i ∈ F, (⟪b i, T u⟫_ℝ) ^ 2 := by
    have hmul : x ⬝ᵥ (compressionMatrix b F T) ^ 2 *ᵥ x =
        ((compressionMatrix b F T) *ᵥ x) ⬝ᵥ ((compressionMatrix b F T) *ᵥ x) := by
      rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, (isSymm_compressionMatrix b F hT).eq]
    rw [hmul, dotProduct]
    have hentry (i : F) : (compressionMatrix b F T *ᵥ x) i = ⟪b i.val, T u⟫_ℝ := by
      simp only [Matrix.mulVec, dotProduct, compressionMatrix_apply, u, map_sum, map_smul,
        inner_sum, inner_smul_right, mul_comm]
    simp_rw [hentry, ← sq]
    exact Finset.sum_attach F (fun i ↦ (⟪b i, T u⟫_ℝ) ^ 2)
  rw [hlhs, hrhs]
  have hparseval : HasSum (fun i : κ ↦ (⟪b i, T u⟫_ℝ) ^ 2) (‖T u‖ ^ 2) := by
    have h1 := b.hasSum_inner_mul_inner (T u) (T u)
    rw [real_inner_self_eq_norm_sq] at h1
    exact h1.congr_fun fun i ↦ by rw [real_inner_comm, sq]
  exact sum_le_hasSum F (fun i _ ↦ sq_nonneg _) hparseval

/-- **Trace domination of Galerkin compression**: for any positive trace-class operator
`V : H →L[ℝ] H`, `(compressionMatrix b F V).trace ≤ V.operatorTrace`. -/
theorem trace_compressionMatrix_le_operatorTrace (b : HilbertBasis κ ℝ H) (F : Finset κ)
    {V : H →L[ℝ] H} (hV_pos : 0 ≤ V) (hV_tc : V.nuclearENorm < ⊤) :
    (compressionMatrix b F V).trace ≤ V.operatorTrace := by
  have hV_mem :
      V ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hV_tc
  have hsum := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hV_mem b
  have htsum := ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hV_mem b
  have hpos : V.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hV_pos
  rw [← htsum, Matrix.trace]
  have hattach : (∑ i : F, ⟪b i.val, V (b i.val)⟫_ℝ) = ∑ i ∈ F, ⟪b i, V (b i)⟫_ℝ :=
    Finset.sum_attach F (fun i ↦ ⟪b i, V (b i)⟫_ℝ)
  change ∑ i : F, ⟪b i.val, V (b i.val)⟫_ℝ ≤ ∑' i : κ, ⟪b i, V (b i)⟫_ℝ
  rw [hattach]
  exact Summable.sum_le_tsum F (fun i _ ↦ hpos.inner_nonneg_right (b i)) hsum

end GalerkinCompressionComplete

end ContinuousLinearMap

/-! ### 3. Separable Hilbert-Space Operator Bernstein Inequalities -/

namespace ProbabilityTheory

private lemma countable_of_orthonormal_real {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeparableSpace H] {e : κ → H} (he : Orthonormal ℝ e) :
    Countable κ := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hchoose (i : κ) : ∃ d ∈ D, dist d (e i) < (1 : ℝ) / 2 := by
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense (e i) (1 / 2) (by norm_num)
    exact ⟨d, hdD, by simpa [Metric.mem_ball] using hdB⟩
  let f : κ → D := fun i ↦ ⟨(hchoose i).choose, (hchoose i).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hd_eq : (hchoose i).choose = (hchoose j).choose := congrArg Subtype.val hij
    have h1 : dist (hchoose i).choose (e i) < 1 / 2 := (hchoose i).choose_spec.2
    have h2 : dist (hchoose j).choose (e j) < 1 / 2 := (hchoose j).choose_spec.2
    rw [← hd_eq] at h2
    have hdist : dist (e i) (e j) < 1 := by
      calc dist (e i) (e j) ≤ dist (e i) (hchoose i).choose + dist (hchoose i).choose (e j) :=
            dist_triangle _ _ _
        _ = dist (hchoose i).choose (e i) + dist (hchoose i).choose (e j) := by rw [dist_comm]
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    have hsq : dist (e i) (e j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, he.1 i, he.1 j, he.2 hne]; norm_num
    nlinarith [dist_nonneg (x := e i) (y := e j)]
  have _ : Countable D := hD_cnt.to_subtype
  exact Function.Injective.countable hf_inj

private lemma exists_monotone_finset_cover {κ : Type*} [Countable κ] :
    ∃ F : ℕ → Finset κ, Monotone F ∧ ⋃ m, (F m : Set κ) = Set.univ := by
  classical
  rcases isEmpty_or_nonempty κ with hE | hNE
  · exact ⟨fun _ ↦ ∅, monotone_const, Set.eq_univ_of_forall fun x ↦ IsEmpty.elim hE x⟩
  · obtain ⟨g, hg⟩ := exists_surjective_nat κ
    refine ⟨fun m ↦ (Finset.range (m + 1)).image g, fun m n hmn ↦
      Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hmn)), ?_⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, rfl⟩ := hg x
    exact Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)⟩

private lemma integrable_comp_self_clm {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → H →L[ℝ] H} (hZ_meas : AEStronglyMeasurable Z μ)
    {b : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    Integrable (fun ω ↦ Z ω ∘L Z ω) μ := by
  have hcomp_meas : AEStronglyMeasurable (fun ω ↦ Z ω ∘L Z ω) μ :=
    ((ContinuousLinearMap.compL ℝ H H H).continuous₂.comp_aestronglyMeasurable
      (hZ_meas.prodMk hZ_meas))
  refine Integrable.of_bound hcomp_meas (b ^ 2) ?_
  filter_upwards [hZ_bdd] with ω hω
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hω
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    rw [sq]; exact mul_le_mul hω hω (norm_nonneg _) hb0)

private lemma matrix_norm_le_of_posSemidef_le {d : Type*} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℝ} (hA : A.PosSemidef) (hAB : A ≤ B) : ‖A‖ ≤ ‖B‖ := by
  have hB : B.PosSemidef := by
    have hdiff := Matrix.le_iff.mp hAB
    simpa only [sub_add_cancel] using hdiff.add hA
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rw [← hA.lambdaMax_eq_norm, ← hB.lambdaMax_eq_norm]
    exact (hA.isHermitian.lambdaMax_le_iff_le_smul_one _).mpr
      (hAB.trans ((hB.isHermitian.lambdaMax_le_iff_le_smul_one _).mp le_rfl))
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp [Subsingleton.elim A 0, Subsingleton.elim B 0]

private lemma half_le_bernstein_exponent_of_ge_sqrt_add {R b s : ℝ} (hR : 0 < R) (hb : 0 ≤ b)
    (hs : Real.sqrt R + b / 3 ≤ s) : (1 / 2 : ℝ) ≤ (s ^ 2 / 2) / (R + b * s / 3) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hden : 0 < R + b * s / 3 := by positivity
  rw [le_div_iff₀ hden]
  have hsqrt : Real.sqrt R ≤ s - b / 3 := by linarith
  have hsq : R ≤ (s - b / 3) ^ 2 := by
    calc R = (Real.sqrt R) ^ 2 := (Real.sq_sqrt hR.le).symm
      _ ≤ (s - b / 3) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg R) hsqrt 2
  have hterm : b * (s - b / 3) ≥ 0 := mul_nonneg hb (by linarith [Real.sqrt_nonneg R])
  nlinarith

private lemma operatorTrace_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {V : H →L[ℝ] H} (hV_pos : 0 ≤ V)
    (hV_tc : V.nuclearENorm < ⊤) : 0 ≤ V.operatorTrace := by
  obtain ⟨κ, b₀, -⟩ := exists_hilbertBasis ℝ H
  have htr := ContinuousLinearMap.trace_compressionMatrix_le_operatorTrace b₀ ∅ hV_pos hV_tc
  simpa only [Matrix.trace, Matrix.diag, Finset.univ_eq_empty, Finset.sum_empty] using htr

section OperatorBernstein

variable {H ι Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ι → Ω → H →L[ℝ] H}

private lemma operator_bernstein_norm_aux (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ) {s_idx : Finset ι} {b R D : ℝ}
    (hb : 0 ≤ b) (hR : 0 < R) (hD : 0 ≤ D)
    (hZ_sa : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω))
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : H →L[ℝ] H} (hV_pos : 0 ≤ V) (hV_tc : V.nuclearENorm < ⊤)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ R)
    (hVD : V.operatorTrace / R ≤ D) {s : ℝ} (hs : 0 < s)
    (hreg : D = 0 ∨ 1 ≤ D ∨ 3 / 8 < (s ^ 2 / 2) / (R + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * D * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) := by
  classical
  obtain ⟨κ, b₀, -⟩ := exists_hilbertBasis ℝ H
  have _ : Countable κ := countable_of_orthonormal_real b₀.orthonormal
  obtain ⟨F, hF_mono, hF_cover⟩ := exists_monotone_finset_cover (κ := κ)
  set S : Ω → H →L[ℝ] H := fun ω ↦ ∑ i ∈ s_idx, Z i ω
  have hcomp_bound (m : ℕ) (r : ℝ) (hr : 0 < r)
      (hreg_r : D = 0 ∨ 1 ≤ D ∨ 3 / 8 ≤ (r ^ 2 / 2) / (R + b * r / 3)) :
      μ.real {ω | r ≤ ‖ContinuousLinearMap.compressionMatrix b₀ (F m) (S ω)‖} ≤
        4 * D * Real.exp (-(r ^ 2 / 2) / (R + b * r / 3)) := by
    let C := ContinuousLinearMap.compressionMatrixCLM b₀ (F m)
    let M : ι → Ω → Matrix (F m) (F m) ℝ := fun i ω ↦ C (Z i ω)
    have hM_ind : iIndepFun M μ := hZ_ind.comp (fun _ ↦ C) (fun _ ↦ C.continuous.measurable)
    have hM_meas (i : ι) : AEMeasurable (M i) μ :=
      (C.continuous.comp_aestronglyMeasurable (hZ_meas i)).aemeasurable
    have hM_symm (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, (M i ω).IsSymm := by
      filter_upwards [hZ_sa i hi] with ω hω
      exact ContinuousLinearMap.isSymm_compressionMatrix b₀ (F m) hω
    have hM_mean (i : ι) (hi : i ∈ s_idx) : ∫ ω, M i ω ∂μ = 0 := by
      have hZi_int : Integrable (Z i) μ := Integrable.of_bound (hZ_meas i) b (hZ_bdd i hi)
      change ∫ ω, C (Z i ω) ∂μ = 0
      rw [C.integral_comp_comm hZi_int, hZ_mean i hi, map_zero]
    have hM_bdd (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, ‖M i ω‖ ≤ b := by
      filter_upwards [hZ_bdd i hi] with ω hω
      exact (ContinuousLinearMap.norm_compressionMatrix_le b₀ (F m) (Z i ω)).trans hω
    have hW₀_psd := Matrix.posSemidef_sum_integral_sq hM_meas hM_symm hM_bdd
    have hW₀_le_Csum :
        ∑ i ∈ s_idx, ∫ ω, (M i ω) ^ 2 ∂μ ≤ C (∑ i ∈ s_idx, ∫ ω, (Z i ω ∘L Z i ω) ∂μ) := by
      rw [map_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsq_int : Integrable (fun ω ↦ (M i ω) ^ 2) μ := Integrable.of_bound
        ((hM_meas i).pow_const 2).aestronglyMeasurable (b ^ 2) (by
          filter_upwards [hM_bdd i hi] with ω hω
          exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
      have hZsq_int : Integrable (fun ω ↦ Z i ω ∘L Z i ω) μ :=
        integrable_comp_self_clm (hZ_meas i) (hZ_bdd i hi)
      rw [← C.integral_comp_comm hZsq_int]
      have hC_int : Integrable (fun ω ↦ C (Z i ω ∘L Z i ω)) μ := C.integrable_comp hZsq_int
      rw [Matrix.le_iff, ← integral_sub hC_int hsq_int]
      refine Matrix.posSemidef_integral_of_ae (hC_int.sub hsq_int) ?_
      filter_upwards [hZ_sa i hi] with ω hω
      exact Matrix.le_iff.mp
        (ContinuousLinearMap.compressionMatrix_sq_le_compressionMatrix_comp b₀ (F m) hω)
    have hW₀_le_Vm : ∑ i ∈ s_idx, ∫ ω, (M i ω) ^ 2 ∂μ ≤ C V :=
      hW₀_le_Csum.trans (ContinuousLinearMap.compressionMatrix_mono b₀ (F m) hV_le)
    have hW₀_norm : ‖∑ i ∈ s_idx, ∫ ω, (M i ω) ^ 2 ∂μ‖ ≤ R :=
      (matrix_norm_le_of_posSemidef_le hW₀_psd hW₀_le_Csum).trans
        ((ContinuousLinearMap.norm_compressionMatrix_le b₀ (F m) _).trans hV_norm)
    have hVm_tr : (C V).trace / R ≤ D :=
      (div_le_div_of_nonneg_right
        (ContinuousLinearMap.trace_compressionMatrix_le_operatorTrace b₀ (F m) hV_pos hV_tc)
        hR.le).trans hVD
    have hCS : ∀ ω, ContinuousLinearMap.compressionMatrix b₀ (F m) (S ω) = ∑ i ∈ s_idx, M i ω :=
      fun ω ↦ map_sum C (fun i ↦ Z i ω) s_idx
    simp_rw [hCS]
    exact Matrix.intrinsic_matrix_bernstein_norm_aux hM_ind hM_meas hb hR hD hM_symm hM_mean
      hM_bdd hW₀_le_Vm hW₀_norm hVm_tr hr hreg_r
  have hstrict (r : ℝ) (hr : 0 < r)
      (hreg_r : D = 0 ∨ 1 ≤ D ∨ 3 / 8 ≤ (r ^ 2 / 2) / (R + b * r / 3)) :
      μ.real {ω | r < ‖S ω‖} ≤ 4 * D * Real.exp (-(r ^ 2 / 2) / (R + b * r / 3)) := by
    let E : ℕ → Set Ω := fun m ↦ {ω | r < ‖ContinuousLinearMap.compressionMatrix b₀ (F m) (S ω)‖}
    have hE_mono : Monotone E := fun m n hmn ω hω ↦ lt_of_lt_of_le hω
      (ContinuousLinearMap.norm_compressionMatrix_mono b₀ (hF_mono hmn) (S ω))
    have hE_union : {ω | r < ‖S ω‖} = ⋃ m, E m := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
      rw [← ContinuousLinearMap.iSup_norm_compressionMatrix_eq_norm b₀ hF_mono hF_cover (S ω)]
      exact lt_ciSup_iff ⟨‖S ω‖, by
        rintro _ ⟨m, rfl⟩; exact ContinuousLinearMap.norm_compressionMatrix_le b₀ (F m) (S ω)⟩
    have htend : Tendsto (fun m ↦ μ.real (E m)) atTop (𝓝 (μ.real (⋃ m, E m))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hE_mono)
    rw [hE_union]
    refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
    have hsub : E m ⊆ {ω | r ≤ ‖ContinuousLinearMap.compressionMatrix b₀ (F m) (S ω)‖} :=
      fun _ hω ↦ le_of_lt (show r < _ from hω)
    exact (measureReal_mono hsub).trans (hcomp_bound m r hr hreg_r)
  let rSeq : ℕ → ℝ := fun k ↦ s * (1 - 1 / ((k : ℝ) + 2))
  have hrSeq_pos (k : ℕ) : 0 < rSeq k := by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsub : 0 < 1 - 1 / ((k : ℝ) + 2) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hk)
    exact mul_pos hs hsub
  have hrSeq_lt (k : ℕ) : rSeq k < s := by
    have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    nlinarith
  have hrSeq_tendsto : Tendsto rSeq atTop (𝓝 s) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun k : ℕ ↦ s * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (s * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
    simpa only [sub_zero, mul_one] using h2
  have hexp_cont : ContinuousAt (fun r : ℝ ↦ (r ^ 2 / 2) / (R + b * r / 3)) s := by
    have hden_ne : R + b * s / 3 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hrhs_tendsto :
      Tendsto (fun k ↦ 4 * D * Real.exp (-(rSeq k ^ 2 / 2) / (R + b * rSeq k / 3))) atTop
        (𝓝 (4 * D * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)))) := by
    have hneg : ContinuousAt (fun r : ℝ ↦ -(r ^ 2 / 2) / (R + b * r / 3)) s := by
      have hden_ne : R + b * s / 3 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    exact tendsto_const_nhds.mul ((Real.continuous_exp.continuousAt.comp hneg).tendsto.comp
      hrSeq_tendsto)
  have hev : ∀ᶠ k in atTop,
      μ.real {ω | s ≤ ‖S ω‖} ≤
        4 * D * Real.exp (-(rSeq k ^ 2 / 2) / (R + b * rSeq k / 3)) := by
    have hreg_ev : ∀ᶠ k in atTop,
        D = 0 ∨ 1 ≤ D ∨ 3 / 8 ≤ (rSeq k ^ 2 / 2) / (R + b * rSeq k / 3) := by
      rcases hreg with h0 | h1 | hgt
      · exact Eventually.of_forall fun _ ↦ Or.inl h0
      · exact Eventually.of_forall fun _ ↦ Or.inr (Or.inl h1)
      · have ht : Tendsto (fun k ↦ (rSeq k ^ 2 / 2) / (R + b * rSeq k / 3)) atTop
            (𝓝 ((s ^ 2 / 2) / (R + b * s / 3))) := hexp_cont.tendsto.comp hrSeq_tendsto
        filter_upwards [ht.eventually (Ioi_mem_nhds hgt)] with k hk
        exact Or.inr (Or.inr (le_of_lt hk))
    filter_upwards [hreg_ev] with k hk
    have hsub : {ω | s ≤ ‖S ω‖} ⊆ {ω | rSeq k < ‖S ω‖} := fun _ hω ↦ lt_of_lt_of_le (hrSeq_lt k) hω
    exact (measureReal_mono hsub).trans (hstrict (rSeq k) (hrSeq_pos k) hk)
  exact ge_of_tendsto hrhs_tendsto hev

/-- **Dimension-free Operator Bernstein inequality on separable real Hilbert spaces**
(Minsker 2017; Tropp 2015): for mutually independent centered bounded self-adjoint random
operators `Z i : Ω → (H →L[ℝ] H)` (`i ∈ s_idx`) on a separable real Hilbert space `H` with
`‖Z i ω‖ ≤ b` a.e., positive trace-class variance bound `∑ i ∈ s_idx, ∫ (Z i ∘L Z i) ≤ V`,
and variance-norm bound `‖∑ i ∈ s_idx, ∫ (Z i ∘L Z i)‖ ≤ R` (`0 < R`), for every `s > 0`
satisfying either `R ≤ V.operatorTrace` or `2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)` (in particular
whenever `s ≥ √R + b / 3`), `μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖}` is at most
`4 * (V.operatorTrace / R) * exp (-(s ^ 2 / 2) / (R + b * s / 3))`. -/
theorem operator_bernstein_norm (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ) {s_idx : Finset ι} {b R : ℝ}
    (hb : 0 ≤ b) (hR : 0 < R)
    (hZ_sa : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω))
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : H →L[ℝ] H} (hV_pos : 0 ≤ V) (hV_tc : V.nuclearENorm < ⊤)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ R)
    {s : ℝ} (hs : 0 < s)
    (hreg : R ≤ V.operatorTrace ∨ 2 / 5 ≤ (s ^ 2 / 2) / (R + b * s / 3)) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * (V.operatorTrace / R) * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) := by
  refine operator_bernstein_norm_aux hZ_ind hZ_meas hb hR
    (div_nonneg (operatorTrace_nonneg_of_nonneg hV_pos hV_tc) hR.le)
    hZ_sa hZ_mean hZ_bdd hV_pos hV_tc hV_le hV_norm le_rfl hs ?_
  rcases hreg with hRV | hu
  · exact Or.inr (Or.inl ((one_le_div hR).mpr hRV))
  · exact Or.inr (Or.inr (by linarith))

/-- **Unconditional dimension-free Operator Bernstein inequality on separable real Hilbert spaces**
with prefactor `4 * max 1 (V.operatorTrace / R)`, valid for every `s > 0` and every `R > 0`. -/
theorem operator_bernstein_norm_max_one (hZ_ind : iIndepFun Z μ)
    (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ) {s_idx : Finset ι} {b R : ℝ}
    (hb : 0 ≤ b) (hR : 0 < R)
    (hZ_sa : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω))
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b)
    {V : H →L[ℝ] H} (hV_pos : 0 ≤ V) (hV_tc : V.nuclearENorm < ⊤)
    (hV_le : ∑ i ∈ s_idx, ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ V)
    (hV_norm : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ R)
    {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      4 * max 1 (V.operatorTrace / R) * Real.exp (-(s ^ 2 / 2) / (R + b * s / 3)) :=
  operator_bernstein_norm_aux hZ_ind hZ_meas hb hR (by positivity) hZ_sa hZ_mean hZ_bdd
    hV_pos hV_tc hV_le hV_norm (le_max_right 1 _) hs (Or.inr (Or.inl (le_max_left 1 _)))

/-- **Empirical-average Operator Bernstein inequality** (Minsker 2017): for `n > 0` mutually
independent centered bounded self-adjoint random operators `Z i : Ω → (H →L[ℝ] H)` with
`‖Z i ω‖ ≤ L` a.e., `∫ (Z i ∘L Z i) ≤ V` (`0 ≤ V`, `V.nuclearENorm < ⊤`), and
`‖∫ (Z i ∘L Z i)‖ ≤ R` (`0 < R`), for every `t > 0` satisfying either `R ≤ V.operatorTrace` or
`2 / 5 ≤ ((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3)` (in particular whenever
`t ≥ √(R / n) + L / (3 * n)`), `μ.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖}` is at most
`4 * (V.operatorTrace / R) * exp (-((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3))`. -/
theorem operator_bernstein_norm_avg {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → H →L[ℝ] H}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (hZ_sa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω))
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L)
    {V : H →L[ℝ] H} (hV_pos : 0 ≤ V) (hV_tc : V.nuclearENorm < ⊤)
    (hV_le : ∀ i, ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ V)
    (hV_norm : ∀ i, ‖∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ R)
    {t : ℝ} (ht : 0 < t)
    (hreg : R ≤ V.operatorTrace ∨ 2 / 5 ≤ ((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3)) :
    μ.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} ≤
      4 * (V.operatorTrace / R) * Real.exp (-((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hV_n_pos : 0 ≤ (n : ℝ) • V := smul_nonneg hn_pos.le hV_pos
  have hV_n_tc : ((n : ℝ) • V).nuclearENorm < ⊤ := by
    rw [ContinuousLinearMap.nuclearENorm_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hV_tc
  have hV_n_le : ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ (n : ℝ) • V := by
    calc ∑ i : Fin n, ∫ ω, (Z i ω ∘L Z i ω) ∂μ
        ≤ ∑ _i : Fin n, V := Finset.sum_le_sum fun i _ ↦ hV_le i
      _ = (n : ℝ) • V := by simp [Nat.cast_smul_eq_nsmul]
  have hV_n_norm : ‖∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤
      (n : ℝ) * R := by
    calc ‖∑ i : Fin n, ∫ ω, (Z i ω ∘L Z i ω) ∂μ‖
        ≤ ∑ i : Fin n, ‖∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ ↦ hV_norm i
      _ = (n : ℝ) * R := by simp
  have htr_eq : ((n : ℝ) • V).operatorTrace / ((n : ℝ) * R) = V.operatorTrace / R := by
    rw [ContinuousLinearMap.operatorTrace_smul, mul_div_mul_left _ _ hn_pos.ne']
  have hexp_eq : (((n : ℝ) * t) ^ 2 / 2) / ((n : ℝ) * R + L * ((n : ℝ) * t) / 3) =
      ((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3) := by
    have hden : R + L * t / 3 ≠ 0 := by positivity
    have hden' : (n : ℝ) * R + L * ((n : ℝ) * t) / 3 ≠ 0 := by positivity
    field_simp [hn_pos.ne', hden, hden']
  have hset : {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} =
      {ω | (n : ℝ) * t ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin n)), Z i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← div_eq_inv_mul, le_div_iff₀' hn_pos]
  rw [hset]
  have hmain := operator_bernstein_norm hZ_ind hZ_meas (s_idx := Finset.univ) hL
    (mul_pos hn_pos hR) (fun i _ ↦ hZ_sa i) (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_bdd i)
    hV_n_pos hV_n_tc hV_n_le hV_n_norm (mul_pos hn_pos ht) (by
      rcases hreg with hRV | hu
      · left
        rw [ContinuousLinearMap.operatorTrace_smul]
        exact mul_le_mul_of_nonneg_left hRV hn_pos.le
      · right; rwa [hexp_eq])
  rw [htr_eq, neg_div, hexp_eq, ← neg_div] at hmain
  exact hmain

/-- **Minsker (2017) empirical-average Operator Bernstein inequality**: for `n > 0`, mutually
independent centered bounded self-adjoint `Z i : Ω → (H →L[ℝ] H)` with `‖Z i ω‖ ≤ L` a.e.,
`∫ (Z i ∘L Z i) ≤ V` (`0 ≤ V`, `V.nuclearENorm < ⊤`), `‖∫ (Z i ∘L Z i)‖ ≤ R` (`0 < R`), and
`t ≥ √(R / n) + L / (3 * n)`, `μ.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖}` is at most
`28 * (V.operatorTrace / R) * exp (-((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3))`. -/
theorem operator_bernstein_norm_avg_minsker {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → H →L[ℝ] H}
    (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) μ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (hZ_sa : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω))
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ L)
    {V : H →L[ℝ] H} (hV_pos : 0 ≤ V) (hV_tc : V.nuclearENorm < ⊤)
    (hV_le : ∀ i, ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ V)
    (hV_norm : ∀ i, ‖∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ R)
    {t : ℝ} (ht : Real.sqrt (R / (n : ℝ)) + L / (3 * (n : ℝ)) ≤ t) :
    μ.real {ω | t ≤ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω‖} ≤
      28 * (V.operatorTrace / R) * Real.exp (-((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hu_ge : (1 / 2 : ℝ) ≤ ((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3) := by
    have hnt : Real.sqrt ((n : ℝ) * R) + L / 3 ≤ (n : ℝ) * t := by
      have hmul := mul_le_mul_of_nonneg_left ht hn_pos.le
      have hsq : (n : ℝ) * Real.sqrt (R / (n : ℝ)) = Real.sqrt ((n : ℝ) * R) := by
        calc (n : ℝ) * Real.sqrt (R / (n : ℝ))
            = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (R / (n : ℝ)) := by rw [Real.sqrt_sq hn_pos.le]
          _ = Real.sqrt ((n : ℝ) ^ 2 * (R / (n : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt ((n : ℝ) * R) := by congr 1; field_simp [hn_pos.ne']
      have hlin : (n : ℝ) * (L / (3 * (n : ℝ))) = L / 3 := by field_simp [hn_pos.ne']
      linarith
    have h1 := half_le_bernstein_exponent_of_ge_sqrt_add (mul_pos hn_pos hR) hL hnt
    have heq : (((n : ℝ) * t) ^ 2 / 2) / ((n : ℝ) * R + L * ((n : ℝ) * t) / 3) =
        ((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3) := by
      have hden : R + L * t / 3 ≠ 0 := by positivity
      have hden' : (n : ℝ) * R + L * ((n : ℝ) * t) / 3 ≠ 0 := by positivity
      field_simp [hn_pos.ne', hden, hden']
    rwa [heq] at h1
  have h4 := operator_bernstein_norm_avg hn hZ_ind hZ_meas hL hR hZ_sa hZ_mean hZ_bdd hV_pos
    hV_tc hV_le hV_norm ht_pos (Or.inr (by linarith))
  have hprod_nn : 0 ≤ (V.operatorTrace / R) * Real.exp (-((n : ℝ) * t ^ 2 / 2) / (R + L * t / 3)) :=
    mul_nonneg (div_nonneg (operatorTrace_nonneg_of_nonneg hV_pos hV_tc) hR.le) (Real.exp_nonneg _)
  linarith

end OperatorBernstein

/-! ### 4. Concrete Finite- and Infinite-Dimensional Witnesses -/

private lemma isProbabilityMeasure_fin2_uniform :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 2))) := ⟨by
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma iIndepFun_fin1 {α : Type*} [MeasurableSpace α] {μ : Measure (Fin 2)}
    [IsProbabilityMeasure μ] (Z : Fin 1 → Fin 2 → α) : iIndepFun Z μ :=
  iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets _ ↦ by
    by_cases h0 : (0 : Fin 1) ∈ s
    · have hs : s = {0} := by ext i; fin_cases i; simp [h0]
      subst hs; simp
    · have hs : s = ∅ := by ext i; fin_cases i; simp [h0]
      subst hs; simp

private lemma rankOne_unit_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : H} (hu : ‖u‖ = 1) :
    let P : H →L[ℝ] H := rankOne ℝ u u
    IsSelfAdjoint P ∧ 0 ≤ P ∧ P.nuclearENorm < ⊤ ∧ P.operatorTrace = 1 ∧ ‖P‖ = 1 ∧
      P ∘L P = P := by
  intro P
  have hpos : P.IsPositive := isPositive_rankOne_self u
  have htc : P.nuclearENorm < ⊤ := by
    rw [ContinuousLinearMap.nuclearENorm_rankOne, ← ofReal_norm, hu, ENNReal.ofReal_one, mul_one]
    exact ENNReal.one_lt_top
  have htr : P.operatorTrace = 1 := by
    rw [ContinuousLinearMap.operatorTrace_rankOne, real_inner_self_eq_norm_sq, hu]; norm_num
  have hcomp : P ∘L P = P := by
    ext x
    simp only [P, ContinuousLinearMap.comp_apply, rankOne_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hnorm : ‖P‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ ?_) ?_
    · simp only [P, rankOne_apply, norm_smul, hu, mul_one, Real.norm_eq_abs, one_mul]
      exact (abs_real_inner_le_norm u x).trans (by rw [hu, one_mul])
    · have h1 := P.le_opNorm u
      simp only [P, rankOne_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, mul_one] at h1
      exact h1
  exact ⟨hpos.isSelfAdjoint, ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos, htc, htr, hnorm,
    hcomp⟩

private lemma rademacher_rankOne_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] {u : H} (hu : ‖u‖ = 1) :
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let P : H →L[ℝ] H := rankOne ℝ u u
    let Z : Fin 1 → Fin 2 → H →L[ℝ] H := fun _ ω ↦ if ω = 0 then P else -P
    IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ P.operatorTrace = 1 ∧ ‖P‖ = 1 ∧
      μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
      μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
        4 * (P.operatorTrace / 1) * Real.exp (-((1 : ℝ) ^ 2 / 2) / (1 + 1 * 1 / 3)) := by
  intro μ P Z
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_fin2_uniform
  obtain ⟨hP_sa, hP_pos, hP_tc, hP_tr, hP_norm, hP_sq⟩ := rankOne_unit_props hu
  have hZ_ind : iIndepFun Z μ := iIndepFun_fin1 Z
  have hZ_meas (i : Fin 1) : AEStronglyMeasurable (Z i) μ :=
    (continuous_of_discreteTopology (f := Z i)).aestronglyMeasurable
  have hZ_sa (i : Fin 1) (_ : i ∈ (Finset.univ : Finset (Fin 1))) :
      ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω) :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [Z]; split_ifs
      · exact hP_sa
      · exact hP_sa.neg
  have hZ_mean (i : Fin 1) (_ : i ∈ (Finset.univ : Finset (Fin 1))) : ∫ ω, Z i ω ∂μ = 0 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [μ, Z, ENNReal.toReal_inv]
  have hZ_bdd (i : Fin 1) (_ : i ∈ (Finset.univ : Finset (Fin 1))) : ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      dsimp only [Z]; split_ifs
      · exact hP_norm.le
      · rw [norm_neg]; exact hP_norm.le
  have hZ_sq (i : Fin 1) : ∫ ω, (Z i ω ∘L Z i ω) ∂μ = P := by
    have hconst : (fun ω ↦ Z i ω ∘L Z i ω) = fun _ ↦ P := funext fun ω ↦ by
      dsimp only [Z]; split_ifs
      · exact hP_sq
      · rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg]; exact hP_sq
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ P := by
    simp [hZ_sq]
  have hV_norm : ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ 1 := by
    simp only [Fin.sum_univ_one, hZ_sq]; exact hP_norm.le
  have hprob : μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    have huniv : {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.sum_univ_one]
      dsimp only [Z]; split_ifs
      · exact hP_norm.ge
      · rw [norm_neg]; exact hP_norm.ge
    rw [huniv, probReal_univ]
  exact ⟨hμ_prob, hZ_ind, hP_tr, hP_norm, hprob,
    operator_bernstein_norm hZ_ind hZ_meas zero_le_one zero_lt_one hZ_sa hZ_mean hZ_bdd
      hP_pos hP_tc hV_le hV_norm zero_lt_one (Or.inl (by rw [hP_tr]))⟩

/-- **Concrete finite-dimensional positive witness** on nontrivial `EuclideanSpace ℝ (Fin 2)`:
a Rademacher-signed rank-one projection along `e₀` satisfies all hypotheses of
`operator_bernstein_norm` with `V.operatorTrace = 1`, `‖V‖ = 1`, exact tail probability `1`,
and the dimension-free Operator Bernstein bound `1 ≤ 4 * exp (-3 / 8)`. -/
theorem operator_bernstein_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        V.operatorTrace = 1 ∧ ‖V‖ = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          4 * (V.operatorTrace / 1) * Real.exp (-((1 : ℝ) ^ 2 / 2) / (1 + 1 * 1 / 3)) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨hμ, hind, htr, hnorm, hprob, hbd⟩ := rademacher_rankOne_witness hu
  exact ⟨_, _, rankOne ℝ u u, inferInstance, hμ, hind, htr, hnorm, hprob, hbd⟩

/-- **Concrete infinite-dimensional separable Hilbert-space witness** on `lp (fun _ : ℕ ↦ ℝ) 2`:
a Rademacher-signed rank-one projection along `lp.single 2 0 1` satisfies all hypotheses of
`operator_bernstein_norm` on an infinite-dimensional separable real Hilbert space with
`V.operatorTrace = 1`, `‖V‖ = 1`, exact tail probability `1`, and the dimension-free bound. -/
theorem operator_bernstein_witness_lp_two :
    ∃ (μ : Measure (Fin 2))
      (Z : Fin 1 → Fin 2 → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))
      (V : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
      Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧ SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧ V.operatorTrace = 1 ∧ ‖V‖ = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        μ.real {ω : Fin 2 | (1 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          4 * (V.operatorTrace / 1) * Real.exp (-((1 : ℝ) ^ 2 / 2) / (1 + 1 * 1 / 3)) := by
  have hsep : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num)
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, lp.norm_single]
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨u, 0, fun h ↦ by simp [h] at hu⟩⟩
  obtain ⟨hμ, hind, htr, hnorm, hprob, hbd⟩ := rademacher_rankOne_witness hu
  exact ⟨_, _, rankOne ℝ u u, hnt, hsep, hμ, hind, htr, hnorm, hprob, hbd⟩

/-- **Negative sharpness witness** at `(V = 0, s = 0)` on `EuclideanSpace ℝ (Fin 2)`: dropping
`0 < s` (and `R ≤ V.operatorTrace`) breaks the Operator Bernstein bound (`1 > 0`). -/
theorem not_operator_bernstein_of_zero_variance_zero_threshold :
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
        (∀ i : Fin 1, ∀ᵐ ω ∂μ, IsSelfAdjoint (Z i ω)) ∧
        (∀ i : Fin 1, ∫ ω, Z i ω ∂μ = 0) ∧
        (∀ i : Fin 1, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (0 : ℝ)) ∧
        0 ≤ V ∧ V.nuclearENorm < ⊤ ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω ∘L Z i ω) ∂μ ≤ V ∧
        ‖∑ i ∈ (Finset.univ : Finset (Fin 1)), ∫ ω, (Z i ω ∘L Z i ω) ∂μ‖ ≤ (1 : ℝ) ∧
        μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 ∧
        4 * (V.operatorTrace / 1) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (1 + 0 * 0 / 3)) = 0 ∧
        ¬ (μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} ≤
          4 * (V.operatorTrace / 1) * Real.exp (-((0 : ℝ) ^ 2 / 2) / (1 + 0 * 0 / 3))) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_fin2_uniform
  let Z : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ 0
  have hlhs : μ.real {ω : Fin 2 | (0 : ℝ) ≤ ‖∑ i : Fin 1, Z i ω‖} = 1 := by
    simp [Z, probReal_univ]
  exact ⟨μ, Z, 0, hμ, iIndepFun_fin1 Z,
    fun _ ↦ Eventually.of_forall fun _ ↦
      (ContinuousLinearMap.isPositive_zero (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).isSelfAdjoint,
    fun _ ↦ by simp [Z], fun _ ↦ Eventually.of_forall fun _ ↦ by simp [Z], le_rfl,
    by simp, by simp [Z], by simp [Z], hlhs, by simp, by rw [hlhs]; norm_num⟩

end ProbabilityTheory
