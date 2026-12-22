module

public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.Distributions.HilbertGaussian

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Hilbert-Space Gaussian Quadratic Forms and Sharp Lipschitz Concentration

Infinite-dimensional Hanson–Wright concentration for Gaussian quadratic forms, multi-probe
Hutchinson trace estimation, and sharp dimension-free Lipschitz and convex Gaussian concentration
on real separable Hilbert spaces, built on `PaperLib.Probability.Distributions.HilbertGaussian`
and Gross's Gaussian LSI (`PaperLib.Probability.LogSobolev.Gaussian`):

1. **Covariance bridge**: `centeredCovarianceOperator μ = covarianceOperator μ` when `μ[id] = 0`.
2. **Quadratic form concentration**: `∫ g, ⟪g, A g⟫_ℝ ∂μ = (A ∘L K_μ).operatorTrace`,
   two-sided sub-gamma MGF, Bernstein, quantile, `min`-rate, and `‖K_μ‖ ≤ 1` tail bounds.
3. **Multi-probe Hutchinson (`ProbabilityTheory.hilbertHutchinsonEst`)**: unbiasedness, sub-gamma
   MGF bounds, and sample-complexity tail bounds.
4. **Sharp Lipschitz & convex concentration (`ProbabilityTheory.HasConvexConcentration`)**: via
   Karhunen–Loève projections, Gross's LSI, and Fatou's lemma, `K_lip`-Lipschitz `φ` is
   integrable with proxy `K_lip ^ 2 * ‖K_μ‖₊`, yielding `HasConvexConcentration μ √(2 * ‖K_μ‖)`
   (`√2` for `‖K_μ‖ ≤ 1`) and strict tails `< 2 * exp`.
5. **Nontrivial & sharpness witnesses**: `EuclideanSpace ℝ (Fin 2)`, non-existence of identity
   covariance on `ℓ²(ℕ, ℝ)`, and exact sharpness `↔ √2 ≤ α` on `gaussianReal 0 1`.

## Main declarations

* `ProbabilityTheory.centeredCovarianceOperator_eq_covarianceOperator_of_integral_eq_zero`
* `ProbabilityTheory.IsGaussian.integral_inner_apply`,
  `IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace{_of_hs}`,
  `IsGaussian.measureReal_abs_inner_apply_sub_{ge_le,ge_le_of_hs,gt_quantile_le_of_hs}`,
  `IsGaussian.measureReal_abs_inner_apply_sub_ge_{min_le_of_hs,le_of_hs_of_norm_le_one}`
* `ProbabilityTheory.hilbertHutchinsonEst`, `iIndepFun.integral_hilbertHutchinsonEst`,
  `iIndepFun.hasTwoSidedSubGammaMGF_hilbertHutchinsonEst_sub{_of_hs}`,
  `iIndepFun.measureReal_abs_hilbertHutchinsonEst_sub_ge_{le,min_le,le_of_norm_le_one}` (HS)
* `ProbabilityTheory.HasConvexConcentration`, `HasConvexConcentration.mono`,
  `HasConvexConcentration.measureReal_abs_sub_integral_ge_lt`,
  `HasSubgaussianMGF.measureReal_{ge_lt,abs_ge_lt}`,
  `IsGaussian.hasSubgaussianMGF_sub_integral_of_lipschitzWith`,
  `IsGaussian.hasConvexConcentration{_of_le,_sqrt_two_of_norm_le_one}`,
  `IsGaussian.measureReal_abs_sub_integral_ge_lt_of_lipschitzWith`,
  `IsGaussian.hasSubgaussianMGF_norm_add_adjoint_apply_sub_integral`
* `ProbabilityTheory.exists_nontrivial_hilbert_gaussian_qf_witness`,
  `not_exists_isGaussian_centeredCovarianceOperator_id_lp_nat`,
  `hasConvexConcentration_gaussianReal_zero_one_iff`, `not_hasConvexConcentration_gaussianReal_half`

## References

* Jennifer Zvonek, Andrew Horning, Alex Townsend, *ContHutch++: Stochastic trace estimation for
  implicit integral operators*, arXiv:2311.07035 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real ContinuousLinearMap Finset
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
  Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Covariance operator bridge and spectral projection helpers -/

section BridgeAndHelpers

/-- For any finite Borel measure `μ` on a real Hilbert space `H` with zero mean
(`∫ z, z ∂μ = 0`), `centeredCovarianceOperator μ` agrees with `covarianceOperator μ`. -/
theorem centeredCovarianceOperator_eq_covarianceOperator_of_integral_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsFiniteMeasure μ]
    (h0 : ∫ z, z ∂μ = 0) :
    centeredCovarianceOperator μ = covarianceOperator μ := by
  by_cases hmem : MemLp id 2 μ
  · ext1 x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_centeredCovarianceOperator, covarianceBilin_apply hmem, covarianceOperator_inner hmem]
    simp_rw [id_eq, h0, sub_zero]
  · rw [centeredCovarianceOperator_of_not_memLp hmem, covarianceOperator_of_not_memLp hmem]

private lemma countable_of_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (2⁻¹ : ℝ))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.inner_eq_zero hij]; norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

private lemma hasTwoSidedSubGammaMGF_of_tendsto_pointwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z_seq : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v c : ℝ≥0}
    (hZ_meas : AEStronglyMeasurable Z μ) (hsg : ∀ n, HasTwoSidedSubGammaMGF (Z_seq n) v c μ)
    (htend : ∀ ω, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (Z ω))) :
    HasTwoSidedSubGammaMGF Z v c μ := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hint_fn (t : ℝ) (hct : (c : ℝ) * |t| < 1) :
      Integrable (fun ω ↦ Real.exp (t * Z ω)) μ ∧
        mgf Z μ t ≤ Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|))) := by
    have hF_lim (ω) : liminf (fun n ↦ ENNReal.ofReal (Real.exp (t * Z_seq n ω))) atTop =
        ENNReal.ofReal (Real.exp (t * Z ω)) :=
      (ENNReal.continuous_ofReal.tendsto _ |>.comp ((Real.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul (htend ω)))).liminf_eq
    have hG_lint : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * |t|)))) :=
      (lintegral_congr fun ω ↦ (hF_lim ω).symm).trans_le
        ((lintegral_liminf_le' fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
            (Real.continuous_exp.measurable.comp_aemeasurable
              ((measurable_const_mul t).comp_aemeasurable (hsg n).right.aemeasurable))).trans
          (liminf_le_of_frequently_le' <| .of_forall fun n ↦ by
            dsimp only [Function.comp_def]
            rw [← ofReal_integral_eq_lintegral_ofReal ((hsg n).integrable_exp_mul hct)
              (.of_forall fun _ ↦ (Real.exp_pos _).le)]
            exact ENNReal.ofReal_le_ofReal ((hsg n).mgf_le hct)))
    have hint_Z : Integrable (fun ω ↦ Real.exp (t * Z ω)) μ :=
      (integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable (hZ_meas.const_mul t)).aemeasurable)
        (hG_lint.trans_lt ENNReal.ofReal_lt_top).ne).congr
        (.of_forall fun ω ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
    refine ⟨hint_Z, ?_⟩
    rw [mgf, ← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal hint_Z (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hG_lint
  exact ⟨fun t hct ↦ (hint_fn t hct).1, fun t hct ↦ (hint_fn t hct).2⟩

private lemma mem_traceClass_of_nuclearENorm_lt_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : T.nuclearENorm < ⊤) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]

private lemma exists_nat_finset_exhaustion (s : Type*) [Countable s] :
    ∃ F : ℕ → Finset s, Tendsto F atTop atTop := by
  classical
  let _ : Encodable s := Encodable.ofCountable s
  let F : ℕ → Finset s :=
    fun n ↦ (Finset.range n).biUnion fun k ↦ (Encodable.decode₂ s k).toFinset
  have hF_mono : Monotone F :=
    fun _ _ h ↦ Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h)
  refine ⟨F, tendsto_atTop_atTop.mpr fun A ↦ ?_⟩
  induction A using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
  | @insert a _ _ ih =>
    obtain ⟨n₁, hn₁⟩ := ih
    refine ⟨max n₁ (Encodable.encode a + 1), fun n hn ↦ Finset.insert_subset_iff.mpr
      ⟨hF_mono (le_trans (le_max_right _ _) hn) (Finset.mem_biUnion.mpr
        ⟨Encodable.encode a, Finset.mem_range.mpr (Nat.lt_succ_self _),
          by simp [Encodable.decode₂_encode]⟩), hn₁ n (le_trans (le_max_left _ _) hn)⟩⟩

private lemma tendsto_finset_sum_of_hasSum {s M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {F : ℕ → Finset s} (hF : Tendsto F atTop atTop) {f : s → M} {a : M} (hf : HasSum f a) :
    Tendsto (fun n ↦ ∑ i : F n, f i.val) atTop (𝓝 a) :=
  (hf.comp hF).congr' (.of_forall fun n ↦ (Finset.sum_coe_sort (F n) f).symm)

private lemma tendsto_basisProj_sum {H s : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis s ℝ H) {F : ℕ → Finset s} (hF : Tendsto F atTop atTop)
    (v : H) : Tendsto (fun n ↦ ∑ i : F n, ⟪e i.val, v⟫_ℝ • e i.val) atTop (𝓝 v) := by
  have hsum := e.hasSum_repr v; simp_rw [e.repr_apply_apply] at hsum
  exact tendsto_finset_sum_of_hasSum hF hsum

private lemma exists_spectral_data_of_isPositive_of_nuclearENorm_lt_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : H →L[ℝ] H} (hK_pos : K.IsPositive) (hK_fin : K.nuclearENorm < ⊤) :
    ∃ (s : Set H) (e : HilbertBasis s ℝ H) (nu : s → ℝ),
      (∀ i : s, K (e i) = nu i • e i) ∧ (∀ i : s, 0 ≤ nu i) ∧
        (∀ i : s, nu i ≤ ‖K‖) ∧ Summable nu ∧ (∑' i : s, nu i) = K.operatorTrace := by
  obtain ⟨s, e, nu, he_coe, hev⟩ := exists_hilbertBasis_forall_hasEigenvector
    (K.isCompactOperator_of_nuclearENorm_ne_top hK_fin.ne) hK_pos.isSymmetric
  have hKe (i : s) : K (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have h := hK_pos.re_inner_nonneg_right (e i : H)
    rw [hKe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h; simpa using h
  have hK_mem := mem_traceClass_of_nuclearENorm_lt_top hK_fin
  have hdiag (i : s) : ⟪e i, K (e i)⟫_ℝ = nu i := by
    rw [hKe i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]; simp
  refine ⟨s, e, nu, hKe, hnu_nn, fun i ↦ ?_,
    (hasSummableDiagonalTrace_of_mem_traceClass hK_mem e).congr hdiag, ?_⟩
  · have hle := K.le_opNorm (e i)
    rwa [hKe i, norm_smul, Real.norm_of_nonneg (hnu_nn i), e.orthonormal.1 i, mul_one, mul_one]
      at hle
  · rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hK_mem e]
    exact tsum_congr fun i ↦ (hdiag i).symm

private noncomputable def basisProjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Type*} (e : HilbertBasis s ℝ H) (A : Finset s) : H →L[ℝ] EuclideanSpace ℝ A :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (fun i : A ↦ ⟪e i.val, x⟫_ℝ)
     map_add' := fun _ _ ↦ by ext; simp [inner_add_right]
     map_smul' := fun _ _ ↦ by ext; simp [inner_smul_right] } :
      H →ₗ[ℝ] EuclideanSpace ℝ A).mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [Finset.sum_coe_sort A (fun i ↦ ‖⟪e i, x⟫_ℝ‖ ^ 2)]
    exact e.orthonormal.sum_inner_products_le x

private lemma basisProjCLM_adjoint_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Type*} (e : HilbertBasis s ℝ H)
    (A : Finset s) (y : EuclideanSpace ℝ A) :
    (basisProjCLM e A).adjoint y = ∑ i : A, y i • e i.val := by
  refine ext_inner_right ℝ fun x ↦ ?_; rw [adjoint_inner_left, sum_inner]
  simp only [real_inner_smul_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    basisProjCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_basisProjCLM_adjoint_comp_sqrt_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Type*} [DecidableEq s]
    (e : HilbertBasis s ℝ H) {nu : s → ℝ} (hnu_nn : ∀ i, 0 ≤ nu i) {C : ℝ}
    (hC : ∀ i, nu i ≤ C) (hC_nn : 0 ≤ C) (A : Finset s) :
    ‖(basisProjCLM e A).adjoint ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.diagonal fun i : A ↦ nu i.val))‖
      ≤ √C := by
  let S : Matrix A A ℝ := Matrix.diagonal fun i : A ↦ nu i.val
  have hS_psd : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hnu_nn i.val
  have hadj : ‖(basisProjCLM e A).adjoint‖ ≤ 1 := by
    rw [adjoint.norm_map]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hC_nn]
  let y := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z
  have hy_le : ‖((basisProjCLM e A).adjoint ∘L
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) z‖ ^ 2 ≤ ⟪y, y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (((basisProjCLM e A).adjoint.le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) hadj)) 2
  have hy_S : ⟪y, y⟫_ℝ = ⟪z, S.toEuclideanLin z⟫_ℝ := by
    have h1y : (1 : Matrix A A ℝ).toEuclideanLin y = y := by ext i; simp
    simpa [y, h1y, CFC.sqrt_mul_sqrt_self S (Matrix.PosSemidef.nonneg hS_psd)] using
      Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S 1 z
  have hz_S : ⟪z, S.toEuclideanLin z⟫_ℝ = ∑ i : A, nu i.val * z i ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, S, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine hy_le.trans ?_; rw [hy_S, hz_S]
  refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hC i.val)
    (sq_nonneg _)).trans_eq ?_
  rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]; simp [sq]

private lemma map_basisProjCLM_sub_mean_eq_multivariateGaussian {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsGaussian μ]
    {s : Set H} [DecidableEq s] (e : HilbertBasis s ℝ H) {nu : s → ℝ}
    (hKe : ∀ i : s, centeredCovarianceOperator μ (e i) = nu i • e i)
    (hnu_nn : ∀ i : s, 0 ≤ nu i) (A : Finset s) :
    μ.map (fun g ↦ basisProjCLM e A (g - μ[id])) =
      multivariateGaussian 0 (Matrix.diagonal fun i : A ↦ nu i.val) := by
  let S : Matrix A A ℝ := Matrix.diagonal fun i : A ↦ nu i.val
  have hS_psd : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hnu_nn i.val
  refine Measure.ext_of_charFun (funext fun y ↦ ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_multivariateGaussian hS_psd]
  let u : H := ∑ i : A, y i • e i.val
  have hinner_u (x : H) : ⟪basisProjCLM e A x, y⟫_ℝ = ⟪x, u⟫_ℝ := by
    simp only [u, inner_sum, real_inner_smul_right, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, basisProjCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]
  have hfactor (g : H) : Complex.exp ((⟪g - μ[id], u⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp (-((⟪μ[id], u⟫_ℝ : ℂ) * Complex.I)) *
        Complex.exp ((⟪g, u⟫_ℝ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [inner_sub_left, Complex.ofReal_sub]; ring
  have hcov_u : ⟪centeredCovarianceOperator μ u, u⟫_ℝ = y.ofLp ⬝ᵥ S.mulVec y.ofLp := by
    have hKu : centeredCovarianceOperator μ u = ∑ i : A, (nu i.val * y i) • e i.val := by
      dsimp only [u]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hKe i.val, smul_smul, mul_comm]
    rw [hKu, sum_inner]
    simp only [u, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      dotProduct, S, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [e.orthonormal.inner_eq_zero (Subtype.coe_injective.ne hji.symm)]; ring)
      (fun hni ↦ absurd (Finset.mem_univ i) hni), real_inner_self_eq_norm_sq, e.orthonormal.1 i.val]
    ring
  simp_rw [hinner_u, hfactor, integral_const_mul, ← charFun_apply, IsGaussian.charFun_inner_eq,
    hcov_u]
  rw [← Complex.exp_add]; congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, real_inner_comm u]; ring

private lemma neg_sq_div_two_mul_le_min_rate {v c t m : ℝ} (hv : 0 < v) (hc : 0 < c)
    (ht : 0 ≤ t) (hm : 0 < m) :
    -t ^ 2 / (2 * (2 * v / m + 2 * c / m * t)) ≤ -(m / 8) * min (t ^ 2 / v) (t / c) := by
  have hsum : 2 * (2 * v / m + 2 * c / m * t) ≤ 8 / m * max v (c * t) := by
    have h1 := le_max_left v (c * t); have h2 := le_max_right v (c * t)
    rw [show 8 / m * max v (c * t) = (8 * max v (c * t)) / m by ring,
      show 2 * (2 * v / m + 2 * c / m * t) = (4 * v + 4 * (c * t)) / m by ring]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  have hmin : (m / 8) * min (t ^ 2 / v) (t / c) ≤ t ^ 2 / (8 / m * max v (c * t)) := by
    rcases ht.eq_or_lt with rfl | ht0; · simp
    rcases le_total v (c * t) with hvc | hvc
    · rw [max_eq_right hvc, min_eq_right ((div_le_div_iff₀ hc hv).2
          ((mul_le_mul_of_nonneg_left hvc ht).trans_eq (by ring)))]; field_simp; ring_nf; rfl
    · rw [max_eq_left hvc, min_eq_left ((div_le_div_iff₀ hv hc).2
          ((by ring : t ^ 2 * c = t * (c * t)).trans_le (mul_le_mul_of_nonneg_left hvc ht)))]
      field_simp; rfl
  rw [neg_div, neg_mul]
  exact neg_le_neg (hmin.trans (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hsum))

end BridgeAndHelpers

/-! ### 2. Expectation and sub-gamma concentration of Hilbert-space Gaussian quadratic forms -/

section GaussianQuadraticForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma inner_toEuclideanLin_basisProjCLM_eq {s : Type*} [DecidableEq s]
    (e : HilbertBasis s ℝ H) (A : Finset s) (B : H →L[ℝ] H) (w z : EuclideanSpace ℝ A) :
    ⟪w, (Matrix.of fun i j : A ↦ ⟪e i.val, B (e j.val)⟫_ℝ).toEuclideanLin z⟫_ℝ =
      ⟪(basisProjCLM e A).adjoint w, B ((basisProjCLM e A).adjoint z)⟫_ℝ := by
  rw [basisProjCLM_adjoint_apply, basisProjCLM_adjoint_apply, sum_inner]
  simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_isSymmetric_of_bound
    (μ : Measure H) [IsGaussian μ] (h0 : ∫ g, g ∂μ = 0) {B : H →L[ℝ] H}
    (hB : B.IsSymmetric) {s : Set H} (e : HilbertBasis s ℝ H) (nu : s → ℝ)
    (hKe : ∀ i : s, centeredCovarianceOperator μ (e i) = nu i • e i)
    (hnu_nn : ∀ i : s, 0 ≤ nu i)
    (hnu_le_K : ∀ i : s, nu i ≤ ‖centeredCovarianceOperator μ‖) {v₀ : ℝ≥0}
    (hv₀ : ∀ A : Finset s,
      (∑ i : A, ∑ j : A, nu i.val * nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) ≤ (v₀ : ℝ)) :
    HasTwoSidedSubGammaMGF
      (fun g : H ↦ ⟪g, B g⟫_ℝ - (B ∘L centeredCovarianceOperator μ).operatorTrace)
      (2 * v₀) (2 * ‖B‖₊ * ‖centeredCovarianceOperator μ‖₊) μ := by
  classical
  let K := centeredCovarianceOperator μ
  have hBK_mem := mem_traceClass_of_nuclearENorm_lt_top
    (PaperLib.ContinuousLinearMap.norm_operatorTrace_comp_le_of_isPositive B
      (isPositive_centeredCovarianceOperator μ)
      (nuclearENorm_centeredCovarianceOperator_lt_top (IsGaussian.memLp_two_id (μ := μ)))).1
  have hcount : Countable s := countable_of_orthonormal e.orthonormal
  obtain ⟨F, hF_tend⟩ := exists_nat_finset_exhaustion s
  have hproj (A : Finset s) : HasTwoSidedSubGammaMGF
      (fun g : H ↦ ⟪∑ i : A, ⟪e i.val, g⟫_ℝ • e i.val,
        B (∑ i : A, ⟪e i.val, g⟫_ℝ • e i.val)⟫_ℝ - ∑ i : A, nu i.val * ⟪e i.val, B (e i.val)⟫_ℝ)
      (2 * v₀) (2 * ‖B‖₊ * ‖K‖₊) μ := by
    let proj := basisProjCLM e A
    let Θ : Matrix A A ℝ := Matrix.of fun i j ↦ ⟪e i.val, B (e j.val)⟫_ℝ
    have hΘ_herm : Θ.IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Θ, Matrix.of_apply]
      simpa [real_inner_comm] using (hB (e j.val) (e i.val)).symm
    let S : Matrix A A ℝ := Matrix.diagonal fun i : A ↦ nu i.val
    have hS_psd : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hnu_nn i.val
    have hlaw_π : μ.map proj = multivariateGaussian 0 S := by
      simpa [proj, S, h0] using map_basisProjCLM_sub_mean_eq_multivariateGaussian μ e hKe hnu_nn A
    let M : Matrix A A ℝ := CFC.sqrt S * Θ * CFC.sqrt S
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hsg_mv : HasTwoSidedSubGammaMGF
        (fun y : EuclideanSpace ℝ A ↦ ⟪y, Θ.toEuclideanLin y⟫_ℝ - (Θ * S).trace)
        (2 * Real.toNNReal (Θ * S * Θ * S).trace) (2 * ‖M‖₊) (multivariateGaussian 0 S) := by
      have hsg_std := hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
        (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ_herm)
      have heq_f (z) : ⟪T z, Θ.toEuclideanLin (T z)⟫_ℝ - M.trace =
          ⟪z, M.toEuclideanLin z⟫_ℝ - M.trace := by
        dsimp only [T, M]; rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]
      rw [← hS_psd.trace_sqrt_mul_mul_sqrt Θ, ← hS_psd.trace_sqrt_mul_mul_sqrt_mul_self Θ,
        TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
        hasTwoSidedSubGammaMGF_iff_abs]
      refine ⟨fun t hct ↦ (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
          ((hsg_std.integrable_exp_mul hct).congr (.of_forall fun z ↦ by
            dsimp only [Function.comp_def]; rw [heq_f z])), fun t hct ↦ ?_⟩
      change mgf (fun y ↦ ⟪y, Θ.toEuclideanLin y⟫_ℝ - M.trace)
        (Measure.map T (stdGaussian (EuclideanSpace ℝ A))) t ≤ _
      rw [mgf_map (by fun_prop) (by fun_prop)]
      exact (mgf_congr (.of_forall heq_f)).trans_le (hsg_std.mgf_le hct)
    have hquad_eq (g : H) : ⟪proj g, Θ.toEuclideanLin (proj g)⟫_ℝ = ⟪∑ i : A,
        ⟪e i.val, g⟫_ℝ • e i.val, B (∑ i : A, ⟪e i.val, g⟫_ℝ • e i.val)⟫_ℝ := by
      rw [inner_toEuclideanLin_basisProjCLM_eq, basisProjCLM_adjoint_apply]; rfl
    have htr_ΘS : (Θ * S).trace = ∑ i : A, nu i.val * ⟪e i.val, B (e i.val)⟫_ℝ := by
      simp [Matrix.trace, Matrix.mul_apply, S, Matrix.diagonal_apply, Θ, mul_comm]
    have htr2_ΘS : (Θ * S * Θ * S).trace =
        ∑ i : A, ∑ j : A, nu i.val * nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, S, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Θ, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ⟪e j.val, B (e i.val)⟫_ℝ = ⟪e i.val, B (e j.val)⟫_ℝ by
        simpa [real_inner_comm] using (hB (e j.val) (e i.val)).symm]; ring
    have hM_norm : ‖M‖₊ ≤ ‖B‖₊ * ‖K‖₊ := by
      change ‖M‖ ≤ ‖B‖ * ‖K‖; rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]
      let T_A := proj.adjoint ∘L T
      have hTA := norm_basisProjCLM_adjoint_comp_sqrt_le e hnu_nn hnu_le_K (norm_nonneg K) A
      have hM_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) M = T_A.adjoint ∘L B ∘L T_A := by
        ext1 z; refine ext_inner_left ℝ fun w ↦ ?_
        rw [comp_apply, comp_apply, adjoint_inner_right, Matrix.toEuclideanCLM_apply]
        have hsqrt_adj : T = T.adjoint := by
          dsimp only [T]; rw [Matrix.adjoint_toEuclideanCLM]; congr 1
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq.symm
        have h1 : ⟪w, M.toEuclideanLin z⟫_ℝ = ⟪T w, Θ.toEuclideanLin (T z)⟫_ℝ := by
          simp only [M, ← Matrix.toEuclideanCLM_apply, map_mul, ContinuousLinearMap.mul_def]
          change ⟪w, T (Θ.toEuclideanLin (T z))⟫_ℝ = ⟪T w, Θ.toEuclideanLin (T z)⟫_ℝ
          rw [hsqrt_adj, adjoint_inner_right, ← hsqrt_adj]
        rw [h1, inner_toEuclideanLin_basisProjCLM_eq]; rfl
      rw [hM_eq]
      refine ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
        (norm_nonneg _))).trans ?_; rw [adjoint.norm_map]
      calc ‖T_A‖ * (‖B‖ * ‖T_A‖) = ‖B‖ * (‖T_A‖ * ‖T_A‖) := by ring
        _ ≤ ‖B‖ * (√‖K‖ * √‖K‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul hTA hTA (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ = ‖B‖ * ‖K‖ := by rw [Real.mul_self_sqrt (norm_nonneg K)]
    exact ((HasTwoSidedSubGammaMGF.of_map proj.continuous.measurable.aemeasurable
        (hlaw_π.symm ▸ hsg_mv)).mono
      (mul_le_mul_of_nonneg_left (Real.toNNReal_le_iff_le_coe.mpr (htr2_ΘS ▸ hv₀ A)) zero_le)
      ((mul_le_mul_of_nonneg_left hM_norm zero_le).trans_eq (mul_assoc _ _ _).symm)).congr
      (.of_forall fun g ↦ by dsimp only [Function.comp_def]; rw [hquad_eq g, htr_ΘS])
  refine hasTwoSidedSubGammaMGF_of_tendsto_pointwise (((Continuous.inner continuous_id
    B.continuous).sub continuous_const).measurable.aestronglyMeasurable) (fun n ↦ hproj (F n))
    fun g ↦ ?_
  have hP_tend := tendsto_basisProj_sum e hF_tend g
  have htr_hasSum :
      HasSum (fun i : s ↦ nu i * ⟪e i, B (e i)⟫_ℝ) (B ∘L K).operatorTrace := by
    have heq (i : s) : ⟪e i, (B ∘L K) (e i)⟫_ℝ = nu i * ⟪e i, B (e i)⟫_ℝ := by
      simp [K, comp_apply, hKe, map_smul, inner_smul_right]
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hBK_mem e, tsum_congr heq]
    exact ((hasSummableDiagonalTrace_of_mem_traceClass hBK_mem e).congr heq).hasSum
  exact (hP_tend.inner (B.continuous.tendsto g |>.comp hP_tend)).sub
    (tendsto_finset_sum_of_hasSum hF_tend htr_hasSum)

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma inner_symmPart_eq (A : H →L[ℝ] H) (g : H) :
    ⟪g, ((1 / 2 : ℝ) • (A + adjoint A)) g⟫_ℝ = ⟪g, A g⟫_ℝ := by
  simp only [smul_apply, add_apply, inner_smul_right, inner_add_right, adjoint_inner_right]
  rw [real_inner_comm (A g) g]; ring

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma isSymmetric_symmPart (A : H →L[ℝ] H) :
    ((1 / 2 : ℝ) • (A + adjoint A)).IsSymmetric := fun x y ↦ by
  simp only [toLinearMap_smul, toLinearMap_add, LinearMap.smul_apply, LinearMap.add_apply,
    coe_coe, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    adjoint_inner_left, adjoint_inner_right, starRingEnd_apply, star_trivial]; ring

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma opNorm_symmPart_le (A : H →L[ℝ] H) :
    ‖(1 / 2 : ℝ) • (A + adjoint A)‖₊ ≤ ‖A‖₊ := by
  change ‖(1 / 2 : ℝ) • (A + adjoint A)‖ ≤ ‖A‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖A + adjoint A‖
      ≤ (1 / 2 : ℝ) * (‖A‖ + ‖adjoint A‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖A‖ := by rw [adjoint.norm_map]; ring

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma operatorTrace_symmPart_comp (A : H →L[ℝ] H) {K : H →L[ℝ] H}
    (hK_pos : K.IsPositive) (hK_fin : K.nuclearENorm < ⊤) :
    (((1 / 2 : ℝ) • (A + adjoint A)) ∘L K).operatorTrace = (A ∘L K).operatorTrace := by
  obtain ⟨s, e, nu, hKe, -, -, -, -⟩ :=
    exists_spectral_data_of_isPositive_of_nuclearENorm_lt_top hK_pos hK_fin
  have hmem (T : H →L[ℝ] H) := mem_traceClass_of_nuclearENorm_lt_top
    (PaperLib.ContinuousLinearMap.norm_operatorTrace_comp_le_of_isPositive T hK_pos hK_fin).1
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass (hmem _) e,
    ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass (hmem _) e]
  exact tsum_congr fun i ↦ by
    simp only [comp_apply, hKe i, map_smul, inner_smul_right, inner_symmPart_eq]

private lemma hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_bound
    (μ : Measure H) [IsGaussian μ] (h0 : ∫ g, g ∂μ = 0) (A : H →L[ℝ] H)
    {s : Set H} (e : HilbertBasis s ℝ H) (nu : s → ℝ)
    (hKe : ∀ i : s, centeredCovarianceOperator μ (e i) = nu i • e i)
    (hnu_nn : ∀ i : s, 0 ≤ nu i)
    (hnu_le_K : ∀ i : s, nu i ≤ ‖centeredCovarianceOperator μ‖) {v₀ : ℝ≥0}
    (hv₀ : ∀ C : Finset s, (∑ i : C, ∑ j : C, nu i.val * nu j.val *
      ⟪e i.val, ((1 / 2 : ℝ) • (A + adjoint A)) (e j.val)⟫_ℝ ^ 2) ≤ (v₀ : ℝ)) :
    HasTwoSidedSubGammaMGF
      (fun g : H ↦ ⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace)
      (2 * v₀) (2 * ‖A‖₊ * ‖centeredCovarianceOperator μ‖₊) μ := by
  have htr_eq : (((1 / 2 : ℝ) • (A + adjoint A)) ∘L
      centeredCovarianceOperator μ).operatorTrace =
      (A ∘L centeredCovarianceOperator μ).operatorTrace :=
    operatorTrace_symmPart_comp A (isPositive_centeredCovarianceOperator μ)
      (nuclearENorm_centeredCovarianceOperator_lt_top (IsGaussian.memLp_two_id (μ := μ)))
  have hsg := (hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_isSymmetric_of_bound
    μ h0 (isSymmetric_symmPart A) e nu hKe hnu_nn hnu_le_K hv₀).congr
    (Y := fun g : H ↦ ⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace)
    (.of_forall fun g ↦ by dsimp only; rw [inner_symmPart_eq A g, htr_eq])
  exact hsg.mono le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (opNorm_symmPart_le A) zero_le) zero_le)

private lemma integrable_inner_apply_gaussian (μ : Measure H) [IsGaussian μ] (A : H →L[ℝ] H) :
    Integrable (fun g : H ↦ ⟪g, A g⟫_ℝ) μ :=
  (((IsGaussian.memLp_two_id (μ := μ)).integrable_norm_pow (by norm_num)).const_mul ‖A‖).mono'
    (Continuous.inner continuous_id A.continuous).aestronglyMeasurable (.of_forall fun g ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (A.le_opNorm g) (norm_nonneg g)).trans_eq (by
          rw [id_eq]; ring)))

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
private lemma opNorm_pos_of_hs_pos {A : H →L[ℝ] H} (hA : 0 < A.hilbertSchmidtNorm) :
    0 < ‖A‖ := by
  by_contra! hle; have hA0 : A = 0 := norm_le_zero_iff.mp hle; simp [hA0] at hA

private lemma neg_min_rate_le_norm_le_one {a c k t m : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hk1 : k ≤ 1) (ht : 0 ≤ t) (hm : 0 ≤ m) (ha : 0 ≤ a) :
    -m * min (t ^ 2 / (a ^ 2 * k ^ 2)) (t / (c * k)) ≤
      -m * min (t ^ 2 / (a ^ 2 * k)) (t / c) := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp [div_nonneg ht (mul_pos hc hk).le, div_nonneg ht hc.le]
  have h1 := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith : k ^ 2 ≤ k) (sq_nonneg a))
  have h2 := div_le_div_of_nonneg_left ht (by positivity) (mul_le_of_le_one_right hc.le hk1)
  nlinarith [min_le_min h1 h2]

/-- **Two-sided sub-gamma MGF bound for Hilbert-space Gaussian quadratic forms (general `A`)**:
for centered Gaussian Borel `μ` on `H` and bounded `A : H →L[ℝ] H`,
`g ↦ ⟪g, A g⟫_ℝ - (A ∘L K_μ).operatorTrace` satisfies `HasTwoSidedSubGammaMGF` with parameters
`(2 * ‖A‖₊ ^ 2 * ‖K_μ‖₊ * K_μ.operatorTrace.toNNReal, 2 * ‖A‖₊ * ‖K_μ‖₊)`. -/
theorem IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace
    (μ : Measure H) [IsGaussian μ] (h0 : ∫ g, g ∂μ = 0) (A : H →L[ℝ] H) :
    HasTwoSidedSubGammaMGF
      (fun g : H ↦ ⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace)
      (2 * ‖A‖₊ ^ 2 * ‖centeredCovarianceOperator μ‖₊ *
        Real.toNNReal (centeredCovarianceOperator μ).operatorTrace)
      (2 * ‖A‖₊ * ‖centeredCovarianceOperator μ‖₊) μ := by
  let K := centeredCovarianceOperator μ; let B := (1 / 2 : ℝ) • (A + adjoint A)
  obtain ⟨s, e, nu, hKe, hnu_nn, hnu_le_K, hnu_sum, htr_K⟩ :=
    exists_spectral_data_of_isPositive_of_nuclearENorm_lt_top
      (isPositive_centeredCovarianceOperator μ)
      (nuclearENorm_centeredCovarianceOperator_lt_top (IsGaussian.memLp_two_id (μ := μ)))
  have hK_tr_nn : 0 ≤ K.operatorTrace := htr_K ▸ tsum_nonneg hnu_nn
  let v₀ : ℝ≥0 := ‖A‖₊ ^ 2 * ‖K‖₊ * Real.toNNReal K.operatorTrace
  have hv₀ (C : Finset s) : (∑ i : C, ∑ j : C,
      nu i.val * nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) ≤ (v₀ : ℝ) := by
    have hrow (i : C) :
        (∑ j : C, nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) ≤ ‖K‖ * ‖A‖ ^ 2 := by
      have h1 : (∑ j : C, nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) ≤
          ‖K‖ * ∑ j ∈ C, ‖⟪e j, B (e i.val)⟫_ℝ‖ ^ 2 := by
        rw [← Finset.sum_coe_sort C fun j ↦ ‖⟪e j, B (e i.val)⟫_ℝ‖ ^ 2, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hBij : ⟪e i.val, B (e j.val)⟫_ℝ = ⟪e j.val, B (e i.val)⟫_ℝ := by
          dsimp only [B]
          simpa [real_inner_comm] using (isSymmetric_symmPart A (e i.val) (e j.val)).symm
        rw [Real.norm_eq_abs, sq_abs, hBij]
        exact mul_le_mul_of_nonneg_right (hnu_le_K j.val) (sq_nonneg _)
      have hB_le : ‖B (e i.val)‖ ≤ ‖A‖ := ((B.le_opNorm (e i.val)).trans_eq
        (by rw [e.orthonormal.1 i.val, mul_one])).trans
        (show ‖B‖ ≤ ‖A‖ from NNReal.coe_le_coe.mpr (opNorm_symmPart_le A))
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((e.orthonormal.sum_inner_products_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hB_le 2))
        (norm_nonneg K))
    calc (∑ i : C, ∑ j : C, nu i.val * nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2)
        = ∑ i : C, nu i.val * ∑ j : C, nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ (∑ i ∈ C, nu i) * (‖K‖ * ‖A‖ ^ 2) := by
          rw [← Finset.sum_coe_sort C nu, Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hnu_nn i.val)
      _ ≤ K.operatorTrace * (‖K‖ * ‖A‖ ^ 2) := mul_le_mul_of_nonneg_right
          (htr_K ▸ hnu_sum.sum_le_tsum C fun i _ ↦ hnu_nn i) (by positivity)
      _ = (v₀ : ℝ) := by dsimp only [v₀]; push_cast; rw [Real.coe_toNNReal _ hK_tr_nn]; ring
  simpa only [v₀, K, mul_assoc] using
    hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_bound μ h0 A e nu hKe hnu_nn hnu_le_K
      hv₀

/-- **Two-sided sub-gamma MGF bound for Hilbert–Schmidt Gaussian quadratic forms**: when `A` is
Hilbert–Schmidt, `g ↦ ⟪g, A g⟫_ℝ - (A ∘L K_μ).operatorTrace` satisfies
`HasTwoSidedSubGammaMGF` with variance `2 * (A.hilbertSchmidtNorm ^ 2).toNNReal * ‖K_μ‖₊ ^ 2`
and scale `2 * ‖A‖₊ * ‖K_μ‖₊`. -/
theorem IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_hs
    (μ : Measure H) [IsGaussian μ] (h0 : ∫ g, g ∂μ = 0) {A : H →L[ℝ] H}
    (hA : A.IsHilbertSchmidt) :
    HasTwoSidedSubGammaMGF
      (fun g : H ↦ ⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace)
      (2 * Real.toNNReal (A.hilbertSchmidtNorm ^ 2) * ‖centeredCovarianceOperator μ‖₊ ^ 2)
      (2 * ‖A‖₊ * ‖centeredCovarianceOperator μ‖₊) μ := by
  let K := centeredCovarianceOperator μ; let B := (1 / 2 : ℝ) • (A + adjoint A)
  have hB_hs : B.IsHilbertSchmidt := (hA.add hA.adjoint).smul (1 / 2 : ℝ)
  have hB_norm_hs : B.hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm := by
    obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℝ H
    calc B.hilbertSchmidtNorm
        = (1 / 2 : ℝ) * (A + adjoint A).hilbertSchmidtNorm := by
          dsimp only [B]; rw [hilbertSchmidtNorm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (A.hilbertSchmidtNorm + (adjoint A).hilbertSchmidtNorm) :=
          mul_le_mul_of_nonneg_left
            (hilbertSchmidtNorm_add_le A (adjoint A) b₀ (hA.hilbertSchmidtEnergy_ne_top b₀))
            (by positivity)
      _ = A.hilbertSchmidtNorm := by rw [hilbertSchmidtNorm_adjoint]; ring
  obtain ⟨s, e, nu, hKe, hnu_nn, hnu_le_K, -, -⟩ :=
    exists_spectral_data_of_isPositive_of_nuclearENorm_lt_top
      (isPositive_centeredCovarianceOperator μ)
      (nuclearENorm_centeredCovarianceOperator_lt_top (IsGaussian.memLp_two_id (μ := μ)))
  let v₀ : ℝ≥0 := Real.toNNReal (A.hilbertSchmidtNorm ^ 2) * ‖K‖₊ ^ 2
  have hv₀ (C : Finset s) : (∑ i : C, ∑ j : C,
      nu i.val * nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) ≤ (v₀ : ℝ) := by
    have hcol (j : C) : (∑ i : C, ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) ≤ ‖B (e j.val)‖ ^ 2 := by
      have hsq : (∑ i : C, ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) =
          ∑ i ∈ C, ‖⟪e i, B (e j.val)⟫_ℝ‖ ^ 2 := by
        rw [← Finset.sum_coe_sort C fun i ↦ ‖⟪e i, B (e j.val)⟫_ℝ‖ ^ 2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      exact hsq ▸ e.orthonormal.sum_inner_products_le (B (e j.val))
    have hsum_le :
        (∑ j : C, ∑ i : C, ⟪e i.val, B (e j.val)⟫_ℝ ^ 2) ≤ B.hilbertSchmidtNorm ^ 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ hcol j).trans ?_
      rw [Finset.sum_coe_sort C (fun j ↦ ‖B (e j)‖ ^ 2), ← hB_hs.tsum_norm_sq_apply e]
      exact (hB_hs.summable_norm_sq_apply e).sum_le_tsum C fun _ _ ↦ sq_nonneg _
    calc (∑ i : C, ∑ j : C, nu i.val * nu j.val * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2)
        ≤ ∑ i : C, ∑ j : C, ‖K‖ ^ 2 * ⟪e i.val, B (e j.val)⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            ((mul_le_mul (hnu_le_K i.val) (hnu_le_K j.val) (hnu_nn j.val) (norm_nonneg K)).trans_eq
              (sq _).symm) (sq_nonneg _)
      _ = ‖K‖ ^ 2 * ∑ j : C, ∑ i : C, ⟪e i.val, B (e j.val)⟫_ℝ ^ 2 := by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ ≤ ‖K‖ ^ 2 * B.hilbertSchmidtNorm ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ ≤ ‖K‖ ^ 2 * A.hilbertSchmidtNorm ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ B.hilbertSchmidtNorm_nonneg hB_norm_hs 2) (sq_nonneg _)
      _ = (v₀ : ℝ) := by
          dsimp only [v₀]; push_cast; rw [Real.coe_toNNReal _ (sq_nonneg _)]; ring
  simpa only [v₀, K, mul_assoc] using
    hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_bound μ h0 A e nu hKe hnu_nn hnu_le_K
      hv₀

/-- **Expectation of a Hilbert-space Gaussian quadratic form**: for centered Gaussian `μ` on `H`
and bounded `A : H →L[ℝ] H`,
`∫ g, ⟪g, A g⟫_ℝ ∂μ = (A ∘L centeredCovarianceOperator μ).operatorTrace`. -/
theorem IsGaussian.integral_inner_apply (μ : Measure H) [IsGaussian μ]
    (h0 : ∫ g, g ∂μ = 0) (A : H →L[ℝ] H) :
    ∫ g, ⟪g, A g⟫_ℝ ∂μ = (A ∘L centeredCovarianceOperator μ).operatorTrace := by
  have h :=
    (IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace μ h0 A).integral_eq_zero
  rw [integral_sub (integrable_inner_apply_gaussian μ A) (integrable_const _), integral_const,
    smul_eq_mul, probReal_univ, one_mul] at h
  linarith

/-- **Bernstein tail inequality for Hilbert-space Gaussian quadratic forms (general `A`)**. -/
theorem IsGaussian.measureReal_abs_inner_apply_sub_ge_le (μ : Measure H) [IsGaussian μ]
    (h0 : ∫ g, g ∂μ = 0) (A : H →L[ℝ] H) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {g : H |
        t ≤ |⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (2 * ‖A‖ ^ 2 * ‖centeredCovarianceOperator μ‖ *
        (centeredCovarianceOperator μ).operatorTrace +
        2 * ‖A‖ * ‖centeredCovarianceOperator μ‖ * t))) := by
  have hK_tr : 0 ≤ (centeredCovarianceOperator μ).operatorTrace := by
    rw [operatorTrace_centeredCovarianceOperator (IsGaussian.memLp_two_id (μ := μ))]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  refine ((IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace
    μ h0 A).measureReal_abs_ge_le ht).trans_eq ?_
  push_cast; rw [Real.coe_toNNReal _ hK_tr]

/-- **Bernstein tail inequality for Hilbert–Schmidt Gaussian quadratic forms**. -/
theorem IsGaussian.measureReal_abs_inner_apply_sub_ge_le_of_hs (μ : Measure H) [IsGaussian μ]
    (h0 : ∫ g, g ∂μ = 0) {A : H →L[ℝ] H} (hA : A.IsHilbertSchmidt)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {g : H |
        t ≤ |⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (2 * A.hilbertSchmidtNorm ^ 2 *
        ‖centeredCovarianceOperator μ‖ ^ 2 +
        2 * ‖A‖ * ‖centeredCovarianceOperator μ‖ * t))) := by
  refine ((IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_hs
    μ h0 hA).measureReal_abs_ge_le ht).trans_eq ?_
  push_cast; rw [Real.coe_toNNReal _ (sq_nonneg _)]

/-- **Hanson–Wright quantile bound for Hilbert–Schmidt Gaussian quadratic forms**. -/
theorem IsGaussian.measureReal_abs_inner_apply_sub_gt_quantile_le_of_hs
    (μ : Measure H) [IsGaussian μ] (h0 : ∫ g, g ∂μ = 0) {A : H →L[ℝ] H}
    (hA : A.IsHilbertSchmidt) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {g : H | 2 * A.hilbertSchmidtNorm * ‖centeredCovarianceOperator μ‖ * √s +
        2 * ‖A‖ * ‖centeredCovarianceOperator μ‖ * s <
        |⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-s) := by
  have hq := (IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_hs
    μ h0 hA).measureReal_abs_gt_quantile_le hs
  have hsqrt : √(2 * ((2 * Real.toNNReal (A.hilbertSchmidtNorm ^ 2) *
      ‖centeredCovarianceOperator μ‖₊ ^ 2 : ℝ≥0) : ℝ) * s) =
      2 * A.hilbertSchmidtNorm * ‖centeredCovarianceOperator μ‖ * √s := by
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg _),
      show 2 * (2 * A.hilbertSchmidtNorm ^ 2 * ‖centeredCovarianceOperator μ‖ ^ 2) * s =
        (2 * A.hilbertSchmidtNorm * ‖centeredCovarianceOperator μ‖) ^ 2 * s by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two
        A.hilbertSchmidtNorm_nonneg) (norm_nonneg _))]
  rw [hsqrt] at hq; push_cast at hq; exact hq

/-- **Hanson–Wright `min`-rate tail bound for Hilbert–Schmidt Gaussian quadratic forms**. -/
theorem IsGaussian.measureReal_abs_inner_apply_sub_ge_min_le_of_hs (μ : Measure H) [IsGaussian μ]
    (h0 : ∫ g, g ∂μ = 0) {A : H →L[ℝ] H} (hA : A.IsHilbertSchmidt)
    (hA_pos : 0 < A.hilbertSchmidtNorm) (hK_pos : 0 < ‖centeredCovarianceOperator μ‖)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {g : H |
        t ≤ |⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-(1 / 8 : ℝ) *
        min (t ^ 2 / (A.hilbertSchmidtNorm ^ 2 * ‖centeredCovarianceOperator μ‖ ^ 2))
          (t / (‖A‖ * ‖centeredCovarianceOperator μ‖))) := by
  refine (IsGaussian.measureReal_abs_inner_apply_sub_ge_le_of_hs μ h0 hA ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  simpa only [div_one, mul_assoc] using neg_sq_div_two_mul_le_min_rate (m := 1)
    (mul_pos (sq_pos_of_pos hA_pos) (sq_pos_of_pos hK_pos))
    (mul_pos (opNorm_pos_of_hs_pos hA_pos) hK_pos) ht zero_lt_one

/-- **Hanson–Wright `‖K‖ ≤ 1` specialization for Hilbert–Schmidt Gaussian forms**. -/
theorem IsGaussian.measureReal_abs_inner_apply_sub_ge_le_of_hs_of_norm_le_one
    (μ : Measure H) [IsGaussian μ] (h0 : ∫ g, g ∂μ = 0) {A : H →L[ℝ] H}
    (hA : A.IsHilbertSchmidt) (hA_pos : 0 < A.hilbertSchmidtNorm)
    (hK_pos : 0 < ‖centeredCovarianceOperator μ‖)
    (hK_le : ‖centeredCovarianceOperator μ‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {g : H |
        t ≤ |⟪g, A g⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-(1 / 8 : ℝ) *
        min (t ^ 2 / (A.hilbertSchmidtNorm ^ 2 * ‖centeredCovarianceOperator μ‖))
          (t / ‖A‖)) := by
  refine (IsGaussian.measureReal_abs_inner_apply_sub_ge_min_le_of_hs
    μ h0 hA hA_pos hK_pos ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  simpa only [neg_mul] using neg_min_rate_le_norm_le_one (opNorm_pos_of_hs_pos hA_pos)
    hK_pos hK_le ht (by positivity) A.hilbertSchmidtNorm_nonneg

end GaussianQuadraticForm

/-! ### 3. Multi-probe Hutchinson trace estimator -/

section Hutchinson

variable {Ω H : Type*}

/-- Multi-probe Hutchinson trace estimator `m⁻¹ * ∑ j : Fin m, ⟪g j ω, A (g j ω)⟫_ℝ`
for `(A ∘L centeredCovarianceOperator μ).operatorTrace` (returning `0` when `m = 0`). -/
@[expose] def hilbertHutchinsonEst [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (m : ℕ) (g : Fin m → Ω → H) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, ⟪g j ω, A (g j ω)⟫_ℝ

/-- Definitional unfolding of `hilbertHutchinsonEst`. -/
lemma hilbertHutchinsonEst_def [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (m : ℕ) (g : Fin m → Ω → H) (ω : Ω) :
    hilbertHutchinsonEst A m g ω =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ⟪g j ω, A (g j ω)⟫_ℝ := rfl

/-- Evaluating `hilbertHutchinsonEst` at the zero operator gives `0`. -/
@[simp] lemma hilbertHutchinsonEst_zero_left [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (g : Fin m → Ω → H) (ω : Ω) :
    hilbertHutchinsonEst (0 : H →L[ℝ] H) m g ω = 0 := by simp [hilbertHutchinsonEst]

/-- Evaluating `hilbertHutchinsonEst` with zero probes (`m = 0`) gives `0`. -/
@[simp] lemma hilbertHutchinsonEst_zero_nat [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (g : Fin 0 → Ω → H) (ω : Ω) :
    hilbertHutchinsonEst A 0 g ω = 0 := by simp [hilbertHutchinsonEst]

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Unbiasedness of the Hutchinson estimator**: for `m ≥ 1` identically distributed centered
Gaussian probes `g j ~ μ`,
`∫ ω, hilbertHutchinsonEst A m g ω ∂P = (A ∘L K_μ).operatorTrace`. -/
theorem iIndepFun.integral_hilbertHutchinsonEst {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {μ : Measure H} [IsGaussian μ] (h0 : ∫ x, x ∂μ = 0)
    (A : H →L[ℝ] H) {m : ℕ} (hm : 0 < m) {g : Fin m → Ω → H}
    (hg_law : ∀ j, HasLaw (g j) μ P) :
    ∫ ω, hilbertHutchinsonEst A m g ω ∂P =
      (A ∘L centeredCovarianceOperator μ).operatorTrace := by
  have hmeas : AEStronglyMeasurable (fun x : H ↦ ⟪x, A x⟫_ℝ) μ :=
    (Continuous.inner continuous_id A.continuous).aestronglyMeasurable
  have hint_q (j : Fin m) : Integrable (fun ω ↦ ⟪g j ω, A (g j ω)⟫_ℝ) P := by
    have hq := integrable_inner_apply_gaussian μ A; rw [← (hg_law j).map_eq] at hq
    exact (integrable_map_measure hq.aestronglyMeasurable (hg_law j).aemeasurable).mp hq
  simp_rw [hilbertHutchinsonEst_def, integral_const_mul]
  rw [integral_finsetSum _ fun j _ ↦ hint_q j]
  have hterm (j : Fin m) : ∫ ω, ⟪g j ω, A (g j ω)⟫_ℝ ∂P =
      (A ∘L centeredCovarianceOperator μ).operatorTrace := by
    change ∫ ω, ((fun x : H ↦ ⟪x, A x⟫_ℝ) ∘ g j) ω ∂P = _
    rw [(hg_law j).integral_comp hmeas, IsGaussian.integral_inner_apply μ h0 A]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp

omit [SecondCountableTopology H] in
private lemma hasTwoSidedSubGammaMGF_hutchinson_of_single {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H}
    (A : H →L[ℝ] H) {m : ℕ} (hm : 0 < m) {g : Fin m → Ω → H}
    (hg_indep : iIndepFun g P) (hg_law : ∀ j, HasLaw (g j) μ P) {v₀ c₀ : ℝ≥0}
    (hsingle : HasTwoSidedSubGammaMGF (fun x : H ↦
      ⟪x, A x⟫_ℝ - (A ∘L centeredCovarianceOperator μ).operatorTrace) v₀ c₀ μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦
      hilbertHutchinsonEst A m g ω - (A ∘L centeredCovarianceOperator μ).operatorTrace)
      (v₀ / m) (c₀ / m) P := by
  let tr := (A ∘L centeredCovarianceOperator μ).operatorTrace
  let Y : Fin m → Ω → ℝ := fun j ω ↦ ⟪g j ω, A (g j ω)⟫_ℝ - tr
  have hY_indep : iIndepFun Y P := hg_indep.comp (fun _ x ↦ ⟪x, A x⟫_ℝ - tr)
    fun _ ↦ ((Continuous.inner continuous_id A.continuous).sub continuous_const).measurable
  have hY_sg (j : Fin m) (_ : j ∈ Finset.univ) : HasTwoSidedSubGammaMGF (Y j) v₀ c₀ P :=
    HasTwoSidedSubGammaMGF.of_map (X := fun x : H ↦ ⟪x, A x⟫_ℝ - tr) (hg_law j).aemeasurable
      ((hg_law j).map_eq.symm ▸ hsingle)
  have hscaled := ((HasTwoSidedSubGammaMGF.sum_of_iIndepFun hY_indep hY_sg).mono le_rfl
    (Finset.sup_le fun _ _ ↦ le_rfl)).const_mul (m : ℝ)⁻¹
  have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnn : ‖(m : ℝ)⁻¹‖₊ = (m : ℝ≥0)⁻¹ := by ext; simp
  rw [show ‖(m : ℝ)⁻¹‖₊ ^ 2 * ∑ _j : Fin m, v₀ = v₀ / m by
      rw [hnn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp,
    show ‖(m : ℝ)⁻¹‖₊ * c₀ = c₀ / m by rw [hnn, div_eq_inv_mul]] at hscaled
  refine hscaled.congr (.of_forall fun ω ↦ ?_)
  dsimp only [Y, hilbertHutchinsonEst_def, tr]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub]
  congr 1; field_simp

/-- **Two-sided sub-gamma MGF bound for the Hutchinson estimator (general bounded `A`)**. -/
theorem iIndepFun.hasTwoSidedSubGammaMGF_hilbertHutchinsonEst_sub {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} [IsGaussian μ]
    (h0 : ∫ x, x ∂μ = 0) (A : H →L[ℝ] H) {m : ℕ} (hm : 0 < m) {g : Fin m → Ω → H}
    (hg_indep : iIndepFun g P) (hg_law : ∀ j, HasLaw (g j) μ P) :
    HasTwoSidedSubGammaMGF (fun ω ↦
      hilbertHutchinsonEst A m g ω - (A ∘L centeredCovarianceOperator μ).operatorTrace)
      (2 * ‖A‖₊ ^ 2 * ‖centeredCovarianceOperator μ‖₊ *
        Real.toNNReal (centeredCovarianceOperator μ).operatorTrace / m)
      (2 * ‖A‖₊ * ‖centeredCovarianceOperator μ‖₊ / m) P :=
  hasTwoSidedSubGammaMGF_hutchinson_of_single A hm hg_indep hg_law
    (IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace μ h0 A)

/-- **Two-sided sub-gamma MGF bound for the Hutchinson estimator (Hilbert–Schmidt `A`)**. -/
theorem iIndepFun.hasTwoSidedSubGammaMGF_hilbertHutchinsonEst_sub_of_hs {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} [IsGaussian μ]
    (h0 : ∫ x, x ∂μ = 0) {A : H →L[ℝ] H} (hA : A.IsHilbertSchmidt) {m : ℕ} (hm : 0 < m)
    {g : Fin m → Ω → H} (hg_indep : iIndepFun g P) (hg_law : ∀ j, HasLaw (g j) μ P) :
    HasTwoSidedSubGammaMGF (fun ω ↦
      hilbertHutchinsonEst A m g ω - (A ∘L centeredCovarianceOperator μ).operatorTrace)
      (2 * Real.toNNReal (A.hilbertSchmidtNorm ^ 2) *
        ‖centeredCovarianceOperator μ‖₊ ^ 2 / m)
      (2 * ‖A‖₊ * ‖centeredCovarianceOperator μ‖₊ / m) P :=
  hasTwoSidedSubGammaMGF_hutchinson_of_single A hm hg_indep hg_law
    (IsGaussian.hasTwoSidedSubGammaMGF_inner_apply_sub_operatorTrace_of_hs μ h0 hA)

/-- **Bernstein tail bound for the Hilbert–Schmidt multi-probe Hutchinson estimator**. -/
theorem iIndepFun.measureReal_abs_hilbertHutchinsonEst_sub_ge_le_of_hs
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H}
    [IsGaussian μ] (h0 : ∫ x, x ∂μ = 0) {A : H →L[ℝ] H} (hA : A.IsHilbertSchmidt)
    {m : ℕ} (hm : 0 < m) {g : Fin m → Ω → H} (hg_indep : iIndepFun g P)
    (hg_law : ∀ j, HasLaw (g j) μ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hilbertHutchinsonEst A m g ω -
        (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (2 * A.hilbertSchmidtNorm ^ 2 *
        ‖centeredCovarianceOperator μ‖ ^ 2 / m +
        2 * ‖A‖ * ‖centeredCovarianceOperator μ‖ / m * t))) := by
  refine ((hg_indep.hasTwoSidedSubGammaMGF_hilbertHutchinsonEst_sub_of_hs h0 hA hm
    hg_law).measureReal_abs_ge_le ht).trans_eq ?_
  push_cast; rw [Real.coe_toNNReal _ (sq_nonneg _)]

/-- **Hanson–Wright `min`-rate sample-complexity tail bound for the HS Hutchinson estimator**. -/
theorem iIndepFun.measureReal_abs_hilbertHutchinsonEst_sub_ge_min_le_of_hs
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H}
    [IsGaussian μ] (h0 : ∫ x, x ∂μ = 0) {A : H →L[ℝ] H} (hA : A.IsHilbertSchmidt)
    (hA_pos : 0 < A.hilbertSchmidtNorm) (hK_pos : 0 < ‖centeredCovarianceOperator μ‖)
    {m : ℕ} (hm : 0 < m) {g : Fin m → Ω → H} (hg_indep : iIndepFun g P)
    (hg_law : ∀ j, HasLaw (g j) μ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hilbertHutchinsonEst A m g ω -
        (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-((m : ℝ) / 8) *
        min (t ^ 2 / (A.hilbertSchmidtNorm ^ 2 * ‖centeredCovarianceOperator μ‖ ^ 2))
          (t / (‖A‖ * ‖centeredCovarianceOperator μ‖))) := by
  refine (hg_indep.measureReal_abs_hilbertHutchinsonEst_sub_ge_le_of_hs
    h0 hA hm hg_law ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  simpa only [mul_assoc] using neg_sq_div_two_mul_le_min_rate
    (mul_pos (sq_pos_of_pos hA_pos) (sq_pos_of_pos hK_pos))
    (mul_pos (opNorm_pos_of_hs_pos hA_pos) hK_pos) ht (Nat.cast_pos.mpr hm)

/-- **`‖K‖ ≤ 1` specialization of the Hutchinson Hanson–Wright tail bound**. -/
theorem iIndepFun.measureReal_abs_hilbertHutchinsonEst_sub_ge_le_of_hs_of_norm_le_one
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H}
    [IsGaussian μ] (h0 : ∫ x, x ∂μ = 0) {A : H →L[ℝ] H} (hA : A.IsHilbertSchmidt)
    (hA_pos : 0 < A.hilbertSchmidtNorm) (hK_pos : 0 < ‖centeredCovarianceOperator μ‖)
    (hK_le : ‖centeredCovarianceOperator μ‖ ≤ 1) {m : ℕ} (hm : 0 < m)
    {g : Fin m → Ω → H} (hg_indep : iIndepFun g P) (hg_law : ∀ j, HasLaw (g j) μ P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hilbertHutchinsonEst A m g ω -
        (A ∘L centeredCovarianceOperator μ).operatorTrace|} ≤
      2 * Real.exp (-((m : ℝ) / 8) *
        min (t ^ 2 / (A.hilbertSchmidtNorm ^ 2 * ‖centeredCovarianceOperator μ‖))
          (t / ‖A‖)) := by
  refine (hg_indep.measureReal_abs_hilbertHutchinsonEst_sub_ge_min_le_of_hs
    h0 hA hA_pos hK_pos hm hg_law ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  simpa only [neg_mul] using neg_min_rate_le_norm_le_one (opNorm_pos_of_hs_pos hA_pos)
    hK_pos hK_le ht (by positivity) A.hilbertSchmidtNorm_nonneg

end Hutchinson

/-! ### 4. Sharp Lipschitz and convex Gaussian concentration via Karhunen–Loève and LSI -/

section LipschitzAndConvexConcentration

/-- A measure `μ` on a real normed space `E` satisfies *convex Lipschitz concentration* with
scale `α ≥ 0` if every convex `1`-Lipschitz `φ : E → ℝ` is `μ`-integrable and `φ - ∫ y, φ y ∂μ`
is sub-Gaussian with variance proxy `Real.toNNReal (α ^ 2 / 2)`. -/
def HasConvexConcentration {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ φ : E → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ →
    Integrable φ μ ∧
      HasSubgaussianMGF (fun x ↦ φ x - ∫ y, φ y ∂μ) (Real.toNNReal (α ^ 2 / 2)) μ

/-- Definitional unfolding of `HasConvexConcentration`. -/
lemma hasConvexConcentration_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    HasConvexConcentration μ α ↔ 0 ≤ α ∧
      ∀ φ : E → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → Integrable φ μ ∧
        HasSubgaussianMGF (fun x ↦ φ x - ∫ y, φ y ∂μ)
          (Real.toNNReal (α ^ 2 / 2)) μ := Iff.rfl

/-- Simp characterization of `HasConvexConcentration`. -/
@[simp, grind =] lemma hasConvexConcentration_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {α : ℝ} :
    HasConvexConcentration μ α ↔ 0 ≤ α ∧
      ∀ φ : E → ℝ, ConvexOn ℝ Set.univ φ → LipschitzWith 1 φ → Integrable φ μ ∧
        HasSubgaussianMGF (fun x ↦ φ x - ∫ y, φ y ∂μ)
          (Real.toNNReal (α ^ 2 / 2)) μ := Iff.rfl

/-- Nonnegativity of the concentration scale `α` from `HasConvexConcentration μ α`. -/
lemma HasConvexConcentration.nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {α : ℝ}
    (h : HasConvexConcentration μ α) : 0 ≤ α := h.1

/-- Monotonicity of `HasConvexConcentration` in the scale parameter `α`. -/
theorem HasConvexConcentration.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {α β : ℝ} (h : HasConvexConcentration μ α)
    (hαβ : α ≤ β) : HasConvexConcentration μ β := by
  refine ⟨h.1.trans hαβ, fun φ hc hl ↦ ⟨(h.2 φ hc hl).1, hasTwoSidedSubGammaMGF_zero_right_iff.mp
    ((hasTwoSidedSubGammaMGF_zero_right_iff.mpr (h.2 φ hc hl).2).mono
      (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ h.1 hαβ 2) zero_le_two)) le_rfl)⟩⟩

/-- **Strict one-sided tail inequality for sub-Gaussian variables**: on a probability space, if
`HasSubgaussianMGF X v μ` and `0 < t`, then `μ.real {ω | t ≤ X ω} < exp (-t ^ 2 / (2 * v))`. -/
theorem HasSubgaussianMGF.measureReal_ge_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF X v μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ X ω} < Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have hnull : μ {ω | t ≤ X ω} = 0 := measure_mono_null
      (fun ω (hω : t ≤ X ω) ↦ (ht.trans_le hω).ne') h.ae_eq_zero_of_hasSubgaussianMGF_zero
    simp [measureReal_def, hnull]
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    let lam : ℝ := t / (v : ℝ); let s : Set Ω := {ω | X ω < t}
    have hsc_eq : sᶜ = {ω | t ≤ X ω} := by ext ω; simp [s]
    have hs_meas : NullMeasurableSet s μ :=
      nullMeasurableSet_lt h.aestronglyMeasurable.aemeasurable aemeasurable_const
    have hs_pos : 0 < μ s := by
      by_contra! hle
      have hae : ∀ᵐ ω ∂μ, t ≤ X ω := by
        rw [ae_iff]; simpa [s, not_le] using nonpos_iff_eq_zero.mp hle
      have hle_int : ∫ _, t ∂μ ≤ ∫ ω, X ω ∂μ :=
        integral_mono_ae (integrable_const t) h.integrable hae
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hle_int
      linarith [h.hasTwoSidedSubGammaMGF.integral_eq_zero]
    have hint_exp := h.integrable_exp_mul lam
    have hpos_int : 0 < ∫ ω in s, Real.exp (lam * X ω) ∂μ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
        hint_exp.integrableOn).mpr ?_
      rw [Function.support_eq_univ (fun _ ↦ (Real.exp_pos _).ne'), Set.univ_inter]
      exact hs_pos
    have hsplit := integral_add_compl₀ hs_meas hint_exp
    have hsc_le :
        Real.exp (lam * t) * μ.real sᶜ ≤ ∫ ω in sᶜ, Real.exp (lam * X ω) ∂μ := by
      rw [mul_comm (Real.exp _), ← smul_eq_mul, ← setIntegral_const]
      refine integral_mono_ae (integrableOn_const (hs := measure_ne_top μ sᶜ))
        hint_exp.integrableOn ?_
      filter_upwards [ae_restrict_mem₀ hs_meas.compl] with ω hω
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by simpa [s] using hω) (div_pos ht hv_pos).le)
    have hmgf : Real.exp (lam * t) * μ.real sᶜ < Real.exp ((v : ℝ) * lam ^ 2 / 2) :=
      (by linarith : Real.exp (lam * t) * μ.real sᶜ <
        ∫ ω, Real.exp (lam * X ω) ∂μ).trans_le (h.mgf_le lam)
    have hmul := mul_lt_mul_of_pos_left hmgf (Real.exp_pos (-(lam * t)))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add,
      hsc_eq] at hmul
    refine hmul.trans_eq ?_; congr 1; dsimp only [lam]; field_simp; ring

/-- **Strict two-sided tail inequality for sub-Gaussian variables**: on a probability space,
if `HasSubgaussianMGF X v μ` and `0 < t`, then
`μ.real {ω | t ≤ |X ω|} < 2 * exp (-t ^ 2 / (2 * v))`. -/
theorem HasSubgaussianMGF.measureReal_abs_ge_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF X v μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |X ω|} < 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := fun ω hω ↦ by
    rcases le_abs'.mp (Set.mem_ofPred_eq.mp hω) with h1 | h1
    · exact Or.inr (Set.mem_ofPred_eq.mpr (by simpa only [Pi.neg_apply] using le_neg.mp h1))
    · exact Or.inl (Set.mem_ofPred_eq.mpr h1)
  calc μ.real {ω | t ≤ |X ω|}
      ≤ μ.real {ω | t ≤ X ω} + μ.real {ω | t ≤ (-X) ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ < Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        add_lt_add (h.measureReal_ge_lt ht) (h.neg.measureReal_ge_lt ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by ring

/-- **Strict two-sided tail inequality under `HasConvexConcentration`**: on a probability space,
every convex `1`-Lipschitz `φ` satisfies
`μ.real {x | t ≤ |φ x - ∫ y, φ y ∂μ|} < 2 * exp (-t ^ 2 / α ^ 2)` for every `0 < t`. -/
theorem HasConvexConcentration.measureReal_abs_sub_integral_ge_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (h : HasConvexConcentration μ α) {φ : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hlip : LipschitzWith 1 φ) {t : ℝ} (ht : 0 < t) :
    μ.real {x : E | t ≤ |φ x - ∫ y, φ y ∂μ|} < 2 * Real.exp (-t ^ 2 / α ^ 2) := by
  have hlt := (h.2 φ hconv hlip).2.measureReal_abs_ge_lt ht
  rwa [Real.coe_toNNReal _ (by positivity), show 2 * (α ^ 2 / 2) = α ^ 2 by ring] at hlt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Sharp dimension-free Lipschitz Gaussian concentration (MGF form)** via Karhunen–Loève
finite-dimensional projections, Gross's finite-dimensional Gaussian LSI, and Fatou's lemma: for
any Gaussian Borel probability measure `μ` on a real separable Hilbert space `H` and any
`K_lip`-Lipschitz `φ : H → ℝ` (no convexity required), `φ` is `μ`-integrable and
`φ - ∫ x, φ x ∂μ` is sub-Gaussian with proxy `K_lip ^ 2 * ‖centeredCovarianceOperator μ‖₊`. -/
theorem IsGaussian.hasSubgaussianMGF_sub_integral_of_lipschitzWith (μ : Measure H) [IsGaussian μ]
    {K_lip : ℝ≥0} {φ : H → ℝ} (hlip : LipschitzWith K_lip φ) :
    Integrable φ μ ∧
      HasSubgaussianMGF (fun g ↦ φ g - ∫ x, φ x ∂μ)
        (K_lip ^ 2 * ‖centeredCovarianceOperator μ‖₊) μ := by
  classical
  let K := centeredCovarianceOperator μ; let m : H := μ[id]
  obtain ⟨s, e, nu, hKe, hnu_nn, hnu_le_K, -, -⟩ :=
    exists_spectral_data_of_isPositive_of_nuclearENorm_lt_top
      (isPositive_centeredCovarianceOperator μ)
      (nuclearENorm_centeredCovarianceOperator_lt_top (IsGaussian.memLp_two_id (μ := μ)))
  have hcount : Countable s := countable_of_orthonormal e.orthonormal
  obtain ⟨F, hF_tend⟩ := exists_nat_finset_exhaustion s
  have hφ_cont : Continuous φ := hlip.continuous
  have hφ_int : Integrable φ μ := by
    refine ((integrable_const |φ 0|).add
      (((IsGaussian.memLp_two_id (μ := μ)).norm.integrable one_le_two).const_mul
        (K_lip : ℝ))).mono' hφ_cont.aestronglyMeasurable (.of_forall fun g ↦ ?_)
    have hdist : |φ g - φ 0| ≤ (K_lip : ℝ) * ‖g‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hlip.dist_le_mul g 0
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; rw [id_eq]
    linarith [abs_sub_abs_le_abs_sub (φ g) (φ 0)]
  let P_map (A : Finset s) (g : H) : H := m + (basisProjCLM e A).adjoint (basisProjCLM e A (g - m))
  have hP_cont (A : Finset s) : Continuous (P_map A) := by fun_prop
  have hP_norm_sub (A : Finset s) (g : H) : ‖P_map A g - g‖ ≤ 2 * ‖g - m‖ := by
    have h1 : ‖basisProjCLM e A‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hp : ‖(basisProjCLM e A).adjoint (basisProjCLM e A (g - m))‖ ≤ ‖g - m‖ :=
      ((basisProjCLM e A).adjoint.le_opNorm _).trans <| by
        rw [adjoint.norm_map]
        exact (mul_le_mul h1 ((basisProjCLM e A).le_opNorm _ |>.trans
          (mul_le_of_le_one_left (norm_nonneg _) h1)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    rw [show P_map A g - g = (basisProjCLM e A).adjoint (basisProjCLM e A (g - m)) - (g - m) by
      dsimp only [P_map]; abel]
    linarith [norm_sub_le ((basisProjCLM e A).adjoint (basisProjCLM e A (g - m))) (g - m)]
  have hP_sg (A : Finset s) :
      HasSubgaussianMGF (fun g : H ↦ φ (P_map A g) - ∫ x, φ (P_map A x) ∂μ)
        (K_lip ^ 2 * ‖K‖₊) μ := by
    let S : Matrix A A ℝ := Matrix.diagonal fun i : A ↦ nu i.val
    have hS_psd : S.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hnu_nn i.val
    let T_A : EuclideanSpace ℝ A →L[ℝ] H :=
      (basisProjCLM e A).adjoint ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hTA_norm := norm_basisProjCLM_adjoint_comp_sqrt_le e hnu_nn hnu_le_K (norm_nonneg K) A
    let shiftT : EuclideanSpace ℝ A → H := fun y ↦ m + T_A y
    let C_lip : ℝ≥0 := K_lip * Real.toNNReal √‖K‖
    have hrK : (Real.toNNReal √‖K‖ : ℝ) = √‖K‖ :=
      Real.coe_toNNReal _ (Real.sqrt_nonneg _)
    have hψ_lip : LipschitzWith C_lip (φ ∘ shiftT) := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      have hd :
          dist (φ (shiftT y₁)) (φ (shiftT y₂)) ≤ (K_lip : ℝ) * ‖T_A (y₁ - y₂)‖ := by
        simpa [shiftT, dist_eq_norm, map_sub] using hlip.dist_le_mul (shiftT y₁) (shiftT y₂)
      exact hd.trans ((mul_le_mul_of_nonneg_left ((T_A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hTA_norm (norm_nonneg _))) K_lip.coe_nonneg).trans_eq
        (by rw [dist_eq_norm, NNReal.coe_mul, hrK]; ring))
    have hC_sq : C_lip ^ 2 = K_lip ^ 2 * ‖K‖₊ := by
      ext; simp [C_lip, hrK, mul_pow, Real.sq_sqrt (norm_nonneg K)]
    have hsg_std : HasSubgaussianMGF
        (fun y ↦ φ (shiftT y) - ∫ w, φ (shiftT w) ∂stdGaussian (EuclideanSpace ℝ A))
        (K_lip ^ 2 * ‖K‖₊) (stdGaussian (EuclideanSpace ℝ A)) := by
      simpa only [Function.comp_def, hC_sq] using
        hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hψ_lip
    have hmap_eq : μ.map (P_map A) = (stdGaussian (EuclideanSpace ℝ A)).map shiftT := by
      change μ.map ((fun w ↦ m + (basisProjCLM e A).adjoint w) ∘
          fun g ↦ basisProjCLM e A (g - m)) =
        (stdGaussian _).map ((fun w ↦ m + (basisProjCLM e A).adjoint w) ∘
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))
      rw [← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop),
        map_basisProjCLM_sub_mean_eq_multivariateGaussian μ e hKe hnu_nn A,
        TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    let μ₀ := ∫ w, φ (shiftT w) ∂stdGaussian (EuclideanSpace ℝ A)
    have hint_eq : ∫ x, φ (P_map A x) ∂μ = μ₀ := by
      rw [← integral_map (hP_cont A).measurable.aemeasurable hφ_cont.aestronglyMeasurable,
        hmap_eq, integral_map (by fun_prop) hφ_cont.aestronglyMeasurable]
    rw [hint_eq]
    change HasSubgaussianMGF ((fun z ↦ φ z - μ₀) ∘ P_map A) (K_lip ^ 2 * ‖K‖₊) μ
    refine HasSubgaussianMGF.of_map (hP_cont A).measurable.aemeasurable ?_
    rw [hmap_eq]
    refine ⟨fun t ↦ (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
        (hsg_std.integrable_exp_mul t), fun t ↦ ?_⟩
    change ∫ z, Real.exp (t * (φ z - μ₀)) ∂(stdGaussian _).map shiftT ≤ _
    rw [integral_map (by fun_prop) (by fun_prop)]; exact hsg_std.mgf_le t
  have hP_tend (g : H) : Tendsto (fun n ↦ P_map (F n) g) atTop (𝓝 g) := by
    have hadd := (tendsto_const_nhds (x := m)).add (tendsto_basisProj_sum e hF_tend (g - m))
    rw [add_sub_cancel] at hadd
    exact hadd.congr fun n ↦ by dsimp only [P_map]; rw [basisProjCLM_adjoint_apply]; rfl
  have hint_tend :
      Tendsto (fun n ↦ ∫ x, φ (P_map (F n) x) ∂μ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
    have hsub :=
      ((IsGaussian.memLp_two_id (μ := μ)).sub (memLp_const m)).norm.integrable one_le_two
    refine tendsto_integral_of_dominated_convergence
      (fun g ↦ |φ g| + (K_lip : ℝ) * (2 * ‖g - m‖))
      (fun n ↦ (hφ_cont.comp (hP_cont (F n))).aestronglyMeasurable)
      (hφ_int.abs.add (hsub.const_mul 2 |>.const_mul (K_lip : ℝ)))
      (fun n ↦ .of_forall fun g ↦ ?_)
      (.of_forall fun g ↦ hφ_cont.tendsto g |>.comp (hP_tend g))
    have h1 : |φ (P_map (F n) g) - φ g| ≤ (K_lip : ℝ) * ‖P_map (F n) g - g‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul (P_map (F n) g) g
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hP_norm_sub (F n) g) K_lip.coe_nonneg)
    rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (φ (P_map (F n) g)) (φ g)]
  exact ⟨hφ_int, hasTwoSidedSubGammaMGF_zero_right_iff.mp
    (hasTwoSidedSubGammaMGF_of_tendsto_pointwise
      ((hφ_cont.sub continuous_const).measurable.aestronglyMeasurable)
      (fun n ↦ hasTwoSidedSubGammaMGF_zero_right_iff.mpr (hP_sg (F n)))
      fun g ↦ (hφ_cont.tendsto g |>.comp (hP_tend g)).sub hint_tend)⟩

/-- **Sharp convex Lipschitz concentration of Hilbert-space Gaussians**: every Gaussian
Borel measure `μ` on `H` satisfies `HasConvexConcentration μ √(2 * ‖K_μ‖)`
(optimal constant `√2` when `‖K_μ‖ ≤ 1`). -/
theorem IsGaussian.hasConvexConcentration (μ : Measure H) [IsGaussian μ] :
    HasConvexConcentration μ √(2 * ‖centeredCovarianceOperator μ‖) := by
  refine ⟨Real.sqrt_nonneg _, fun φ _ hlip ↦ ?_⟩
  obtain ⟨hint, hsg⟩ := IsGaussian.hasSubgaussianMGF_sub_integral_of_lipschitzWith μ hlip
  have hproxy : Real.toNNReal (√(2 * ‖centeredCovarianceOperator μ‖) ^ 2 / 2) =
      (1 : ℝ≥0) ^ 2 * ‖centeredCovarianceOperator μ‖₊ := by
    ext; rw [Real.coe_toNNReal _ (by positivity), Real.sq_sqrt (by positivity)]; simp
  exact ⟨hint, hproxy ▸ hsg⟩

/-- Monotone scale extension of `IsGaussian.hasConvexConcentration`. -/
theorem IsGaussian.hasConvexConcentration_of_le (μ : Measure H) [IsGaussian μ] {α : ℝ}
    (hα : √(2 * ‖centeredCovarianceOperator μ‖) ≤ α) : HasConvexConcentration μ α :=
  (IsGaussian.hasConvexConcentration μ).mono hα

/-- **`‖K_μ‖ ≤ 1` sharp convex concentration specialization**:
`HasConvexConcentration μ √2`. -/
theorem IsGaussian.hasConvexConcentration_sqrt_two_of_norm_le_one (μ : Measure H) [IsGaussian μ]
    (hK : ‖centeredCovarianceOperator μ‖ ≤ 1) : HasConvexConcentration μ √2 :=
  IsGaussian.hasConvexConcentration_of_le μ (Real.sqrt_le_sqrt (by nlinarith))

/-- **Sharp two-sided Lipschitz Gaussian tail inequality**: for Gaussian Borel `μ` on `H`,
`K_lip`-Lipschitz `φ : H → ℝ`, and `0 < t`,
`μ.real {g | t ≤ |φ g - ∫ y, φ y ∂μ|} < 2 * exp (-t ^ 2 / (2 * K_lip ^ 2 * ‖K_μ‖))`. -/
theorem IsGaussian.measureReal_abs_sub_integral_ge_lt_of_lipschitzWith (μ : Measure H)
    [IsGaussian μ] {K_lip : ℝ≥0} {φ : H → ℝ} (hlip : LipschitzWith K_lip φ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {g : H | t ≤ |φ g - ∫ y, φ y ∂μ|} <
      2 * Real.exp (-t ^ 2 / (2 * (K_lip : ℝ) ^ 2 * ‖centeredCovarianceOperator μ‖)) := by
  have hlt :=
    (IsGaussian.hasSubgaussianMGF_sub_integral_of_lipschitzWith μ hlip).2.measureReal_abs_ge_lt ht
  rwa [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, ← mul_assoc] at hlt

/-- **Sharp sub-Gaussian concentration for the symmetrized operator norm**:
`g ↦ ‖(A + A.adjoint) g‖ - ∫ y, ‖(A + A.adjoint) y‖ ∂μ` is sub-Gaussian with sharp
variance proxy `‖A + A.adjoint‖₊ ^ 2 * ‖centeredCovarianceOperator μ‖₊`. -/
theorem IsGaussian.hasSubgaussianMGF_norm_add_adjoint_apply_sub_integral (μ : Measure H)
    [IsGaussian μ] (A : H →L[ℝ] H) :
    HasSubgaussianMGF (fun g : H ↦ ‖(A + adjoint A) g‖ - ∫ y, ‖(A + adjoint A) y‖ ∂μ)
      (‖A + adjoint A‖₊ ^ 2 * ‖centeredCovarianceOperator μ‖₊) μ := by
  let S := A + adjoint A
  refine (IsGaussian.hasSubgaussianMGF_sub_integral_of_lipschitzWith μ
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, coe_nnNorm]
      exact (abs_norm_sub_norm_le (S x) (S y)).trans
        ((by rw [← map_sub] : ‖S x - S y‖ = ‖S (x - y)‖).trans_le
          (S.le_opNorm (x - y))))).2

end LipschitzAndConvexConcentration

/-! ### 5. Domain-authentic `[Nontrivial]` and sharpness witnesses -/

section Witnesses

/-- **Nontrivial Hilbert-space Gaussian quadratic-form witness**: on `EuclideanSpace ℝ (Fin 2)`
equipped with `stdGaussian`, `A = ContinuousLinearMap.id ℝ _` is nonzero Hilbert–Schmidt with
trace `2`, and all results of Section 2 apply non-vacuously. -/
theorem exists_nontrivial_hilbert_gaussian_qf_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : SecondCountableTopology H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : Nontrivial H) (μ : Measure H) (_ : IsGaussian μ) (A : H →L[ℝ] H),
      (∫ g, g ∂μ = 0) ∧ A.IsHilbertSchmidt ∧ 0 < A.hilbertSchmidtNorm ∧
        0 < ‖centeredCovarianceOperator μ‖ ∧
        ∫ g, ⟪g, A g⟫_ℝ ∂μ = (A ∘L centeredCovarianceOperator μ).operatorTrace := by
  let H := EuclideanSpace ℝ (Fin 2); let μ : Measure H := stdGaussian H
  let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have h0 : ∫ g, g ∂μ = 0 := by simp [μ]
  have hcov : centeredCovarianceOperator μ = 1 := by
    ext1 u; refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_centeredCovarianceOperator, covarianceBilin_stdGaussian, innerSL_apply_apply]; rfl
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  have hA_en : A.hilbertSchmidtEnergy b ≠ ⊤ := by simp [A, hilbertSchmidtEnergy_def]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, inferInstance, A, h0,
    (A.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).2 hA_en,
    lt_of_lt_of_le (by simp [A]) (A.norm_le_hilbertSchmidtNorm b hA_en),
    by rw [hcov]; norm_num, IsGaussian.integral_inner_apply μ h0 A⟩

/-- **Trace-class necessity sharpness witness**: there is no Gaussian Borel measure `μ` on
`ℓ²(ℕ, ℝ)` whose centered covariance operator is `1`. -/
theorem not_exists_isGaussian_centeredCovarianceOperator_id_lp_nat :
    ¬ ∃ (_ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (_ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (μ : Measure (lp (fun _ : ℕ ↦ ℝ) 2)) (_ : IsGaussian μ),
      centeredCovarianceOperator μ =
        (1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rintro ⟨_, _, μ, _, hid⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hsumm : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
    (summable_norm_inner_apply_of_mem_traceClass
      (centeredCovarianceOperator_mem_traceClass (IsGaussian.memLp_two_id (μ := μ))) b).congr
      fun n ↦ by rw [hid, one_apply_eq_self, real_inner_self_eq_norm_sq, b.orthonormal.1 n]; simp
  exact zero_ne_one (tendsto_nhds_unique hsumm.tendsto_atTop_zero tendsto_const_nhds)

/-- **Exact sharpness of the `√2` convex Gaussian concentration scale**: under `gaussianReal 0 1`
on `ℝ`, `HasConvexConcentration (gaussianReal 0 1) α` holds if and only if `√2 ≤ α`. -/
theorem hasConvexConcentration_gaussianReal_zero_one_iff (α : ℝ) :
    HasConvexConcentration (gaussianReal 0 1) α ↔ √2 ≤ α := by
  refine ⟨fun hcc ↦ ?_, fun hle ↦ ?_⟩
  · have hm := (hcc.2 id (convexOn_id convex_univ) LipschitzWith.id).2.mgf_le 1
    have hmgf : mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) 1 = Real.exp (1 / 2) := by
      simpa [Function.id_def] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
    simp_rw [id_eq, integral_id_gaussianReal, sub_zero] at hm
    rw [hmgf, Real.coe_toNNReal _ (by positivity), Real.exp_le_exp] at hm
    exact Real.sqrt_le_iff.mpr ⟨hcc.nonneg, by linarith⟩
  · have hcov_le : ‖centeredCovarianceOperator (gaussianReal 0 1)‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun x ↦ by
        have h_eq : centeredCovarianceOperator (gaussianReal 0 1) x = x := by
          refine ext_inner_right ℝ fun y ↦ ?_
          rw [inner_centeredCovarianceOperator, covarianceBilin_real, variance_id_gaussianReal]
          simp [RCLike.inner_apply]; ring
        rw [h_eq, one_mul]
    exact IsGaussian.hasConvexConcentration_of_le (gaussianReal 0 1)
      ((Real.sqrt_le_sqrt (by nlinarith)).trans hle)

/-- **Convex concentration constant negative witness**: under `gaussianReal 0 1`, `φ = id` is
convex and `1`-Lipschitz, yet `HasConvexConcentration (gaussianReal 0 1) (1 / 2)` fails. -/
theorem not_hasConvexConcentration_gaussianReal_half :
    ¬ HasConvexConcentration (gaussianReal 0 1) (1 / 2) := by
  rw [hasConvexConcentration_gaussianReal_zero_one_iff]
  have h1 : (1 / 2 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end Witnesses

end ProbabilityTheory
