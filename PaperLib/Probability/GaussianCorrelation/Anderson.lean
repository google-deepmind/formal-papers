module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Anderson's Inequality for Centered Gaussian Measures

Anderson's inequality states that translating a measurable, convex, origin-symmetric set $K$ in a
real vector space cannot increase its measure under a centered Gaussian distribution $\mu$: for
every shift $y$,
$$
  \mu(y + K) \le \mu(K).
$$
More generally, for any measurable, even, quasiconcave function $f \colon E \to [0, \infty]$ and
any shift $y \in E$,
$$
  \int_E f(x + y)\,\mathrm{d}\mu(x) \le \int_E f(x)\,\mathrm{d}\mu(x),
$$
with the opposite inequality when $f$ is even and quasiconvex.

We establish the set inequality first for continuous linear pushforwards of any negation-invariant
measure satisfying the Prékopa--Leindler inequality at weight $1/2$, deduce it for standard
Gaussians via their log-concave Lebesgue density, and extend it to arbitrary centered Gaussian
measures (including degenerate and singular covariances) and measurable even
quasiconcave/quasiconvex functionals via the layer-cake representation.

## Main declarations

- `MeasureTheory.Measure.HasPrekopaLeindler.measure_map_vadd_le_of_convex_symmetric`:
  Anderson's inequality for continuous linear images of negation-invariant Prékopa--Leindler
  measures at weight $1/2$.
- `ProbabilityTheory.hasPrekopaLeindler_stdGaussian`: `stdGaussian E` satisfies Prékopa--Leindler
  for every weight $0 \le \theta \le 1$.
- `ProbabilityTheory.stdGaussian_vadd_le_of_convex_symmetric`: Anderson's inequality for
  `stdGaussian E`.
- `ProbabilityTheory.multivariateGaussian_vadd_le_of_convex_symmetric`: Anderson's inequality for
  `multivariateGaussian 0 S` for arbitrary (possibly singular) matrices `S`.
- `ProbabilityTheory.IsGaussian.measure_vadd_le_of_convex_symmetric`: Anderson's inequality for
  arbitrary centered `IsGaussian` measures on finite-dimensional real inner product spaces.
- `ProbabilityTheory.IsGaussian.lintegral_add_le_of_quasiconcave`: functional Anderson inequality
  for `ℝ≥0∞`-valued measurable even quasiconcave functions.
- `ProbabilityTheory.IsGaussian.le_lintegral_add_of_quasiconvex`: dual functional Anderson
  inequality for `ℝ≥0∞`-valued measurable even quasiconvex functions.
- `ProbabilityTheory.IsGaussian.integral_add_le_of_quasiconcave`: real-valued Bochner integral
  Anderson inequality for integrable even quasiconcave functions.
- `ProbabilityTheory.HasGaussianLaw.measure_vadd_le_of_convex_symmetric`: random-vector form of
  Anderson's inequality.
- `ProbabilityTheory.anderson_gaussianReal_witness` and
  `ProbabilityTheory.anderson_not_symmetric_witness`: `[Nontrivial]` positive and sharpness
  witnesses on $\mathbb{R}$.

## References

* Volker Betz, Steffen Polzer, *A functional central limit theorem for Polaron path measures*,
  arXiv:2106.06447 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MatrixOrder NNReal Pointwise RealInnerProductSpace

section PrekopaAnderson

private lemma measurableSet_vadd_of_measurable {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hK : MeasurableSet K) (y : E) : MeasurableSet (y +ᵥ K) := by
  have hpre : y +ᵥ K = (fun x ↦ x - y) ⁻¹' K := by
    ext x
    simp only [mem_vadd_set, vadd_eq_add, mem_preimage]
    exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk, fun hx ↦ ⟨x - y, hx, by abel⟩⟩
  rw [hpre]
  exact hK.preimage (continuous_id.sub continuous_const).measurable

/-- **Anderson's inequality for linear images of symmetric Prékopa--Leindler measures**: if `ν` is
negation-invariant and has the Prékopa--Leindler property at weight `1 / 2`, and `T : F →L[ℝ] E` is
a continuous linear map, then `(ν.map T) (y +ᵥ K) ≤ (ν.map T) K` for every measurable, convex,
origin-symmetric set `K ⊆ E` and every shift `y ∈ E`. -/
theorem MeasureTheory.Measure.HasPrekopaLeindler.measure_map_vadd_le_of_convex_symmetric
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure F} [ν.IsNegInvariant] (hν : ν.HasPrekopaLeindler (1 / 2))
    (T : F →L[ℝ] E) {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (y : E) :
    (ν.map T) (y +ᵥ K) ≤ (ν.map T) K := by
  have hyK_meas : MeasurableSet (y +ᵥ K) := measurableSet_vadd_of_measurable hK_meas y
  set A₀ : Set F := T ⁻¹' (y +ᵥ K)
  set K₀ : Set F := T ⁻¹' K
  have hA₀_meas : MeasurableSet A₀ := hyK_meas.preimage T.continuous.measurable
  have hK₀_meas : MeasurableSet K₀ := hK_meas.preimage T.continuous.measurable
  have hnegA₀_meas : MeasurableSet (-A₀) := hA₀_meas.preimage measurable_neg
  have hPL := (Measure.hasPrekopaLeindler_def ν (1 / 2)).mp hν
    (measurable_one.indicator hA₀_meas) (measurable_one.indicator hnegA₀_meas)
    (measurable_one.indicator hK₀_meas) ?_
  · simp only [lintegral_indicator_one hA₀_meas, lintegral_indicator_one hnegA₀_meas,
      lintegral_indicator_one hK₀_meas, Measure.measure_neg ν A₀] at hPL
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at hPL
    norm_num at hPL
    rw [Measure.map_apply T.continuous.measurable hyK_meas,
      Measure.map_apply T.continuous.measurable hK_meas]
    exact hPL
  · intro u v
    by_cases hu : u ∈ A₀
    · by_cases hv : v ∈ -A₀
      · have hu' : T u ∈ y +ᵥ K := hu
        have hv' : T (-v) ∈ y +ᵥ K := hv
        rcases mem_vadd_set.mp hu' with ⟨k₁, hk₁, hku⟩
        rcases mem_vadd_set.mp hv' with ⟨k₂, hk₂, hkv⟩
        have hTv : T v = -y + (-k₂) := by
          rw [map_neg, vadd_eq_add] at hkv
          calc
            T v = -(-T v) := (neg_neg _).symm
            _ = -(y + k₂) := by rw [hkv]
            _ = -y + (-k₂) := by abel
        have hTu : T u = y + k₁ := by simpa [vadd_eq_add] using hku.symm
        have hmid : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v ∈ K₀ := by
          change T ((1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v) ∈ K
          rw [map_add, map_smul, map_smul, hTu, hTv]
          have hcomb : (1 - (1 / 2 : ℝ)) • (y + k₁) + (1 / 2 : ℝ) • (-y + -k₂) =
              (1 - (1 / 2 : ℝ)) • k₁ + (1 / 2 : ℝ) • (-k₂) := by
            rw [smul_add, smul_add, smul_neg]
            norm_num
            abel
          rw [hcomb]
          exact hK_conv hk₁ (hK_sym k₂ hk₂) (by norm_num) (by norm_num) (by norm_num)
        rw [indicator_of_mem hu, indicator_of_mem hv, indicator_of_mem hmid]
        simp
      · rw [indicator_of_notMem hv, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          mul_zero]
        exact zero_le
    · rw [indicator_of_notMem hu, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2),
        zero_mul]
      exact zero_le

/-- Direct (unmapped) **Anderson's inequality** for a negation-invariant measure satisfying the
Prékopa--Leindler inequality at weight `1 / 2`. -/
theorem MeasureTheory.Measure.HasPrekopaLeindler.measure_vadd_le_of_convex_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [ν.IsNegInvariant] (hν : ν.HasPrekopaLeindler (1 / 2))
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (y : E) :
    ν (y +ᵥ K) ≤ ν K := by
  simpa using hν.measure_map_vadd_le_of_convex_symmetric
    (ContinuousLinearMap.id ℝ E) hK_meas hK_conv hK_sym y

end PrekopaAnderson

namespace ProbabilityTheory

section GaussianMeasures

/-- The standard Gaussian measure on a finite-dimensional real inner product space satisfies the
Prékopa--Leindler inequality at every weight `0 ≤ θ ≤ 1`. -/
theorem hasPrekopaLeindler_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (stdGaussian E).HasPrekopaLeindler θ := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm]
  refine (TauCeti.hasPrekopaLeindler_volume E hθ₀ hθ₁).withDensity hθ₀ hθ₁ (by fun_prop) ?_
  have hconst : TauCeti.LogConcave fun _ : E ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) :=
    TauCeti.logConcave_const _
  have hexp : TauCeti.LogConcave fun x : E ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
    TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num)
  convert hconst.mul hexp using 2 with x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring_nf

private instance isNegInvariant_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsNegInvariant :=
  ⟨IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian⟩

/-- Every centered Gaussian measure on a finite-dimensional real inner product space `E` is the
pushforward of `stdGaussian (EuclideanSpace ℝ (Fin d))` under a continuous linear map. -/
theorem IsGaussian.exists_stdGaussian_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0) :
    ∃ T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E,
      μ = (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map T := by
  set d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let eCLM : E →L[ℝ] EuclideanSpace ℝ (Fin d) := e.toContinuousLinearEquiv.toContinuousLinearMap
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map eCLM
  have hν_mean : ν[id] = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [id_eq]
    rw [eCLM.integral_comp_id_comm IsGaussian.integrable_id, hμ, map_zero]
  let S : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ cov[fun x : EuclideanSpace ℝ (Fin d) ↦ x i, fun x ↦ x j; ν]
  have hcoord_memLp : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 ν :=
    fun i ↦ IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hS_pos : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j
      exact covariance_comm _ _
    · have hsum_cov : dotProduct (star v) (S.mulVec v) =
          Var[fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, v i * x i; ν] := by
        have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, v i * x i) =
            ∑ i, fun x : EuclideanSpace ℝ (Fin d) ↦ v i * x i := by
          ext x
          simp
        rw [hfun, variance_sum (fun i ↦ (hcoord_memLp i).const_mul (v i))]
        simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, star_trivial]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right, covariance_comm]
        ring
      rw [hsum_cov]
      exact variance_nonneg _ _
  have hν_eq : ν = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · rw [hν_mean, integral_id_multivariateGaussian']
    · ext u w
      rw [covarianceBilin_multivariateGaussian hS_pos,
        covarianceBilin_apply_eq_cov (μ := ν) IsGaussian.memLp_two_id u w]
      have hu_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) =
          fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, u i * x i := by
        ext x
        simp [PiLp.inner_apply, mul_comm]
      have hw_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫) =
          fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j, w j * x j := by
        ext x
        simp [PiLp.inner_apply, mul_comm]
      rw [hu_eq, hw_eq,
        covariance_fun_sum_fun_sum (fun i ↦ (hcoord_memLp i).const_mul (u i))
          (fun j ↦ (hcoord_memLp j).const_mul (w j))]
      simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
  refine ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)), ?_⟩
  have hμ_eq : μ = ν.map (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [eCLM]
  rw [hμ_eq, hν_eq, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Anderson's inequality for standard Gaussian measures**: for any finite-dimensional real inner
product space `E`, measurable convex origin-symmetric set `K ⊆ E`, and shift `y ∈ E`,
`stdGaussian E (y +ᵥ K) ≤ stdGaussian E K`. -/
theorem stdGaussian_vadd_le_of_convex_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (y : E) :
    stdGaussian E (y +ᵥ K) ≤ stdGaussian E K :=
  (hasPrekopaLeindler_stdGaussian E (by norm_num)
    (by norm_num)).measure_vadd_le_of_convex_symmetric hK_meas hK_conv hK_sym y

/-- **Anderson's inequality for centered multivariate Gaussian measures**: for any finite index
type `ι`, arbitrary matrix `S : Matrix ι ι ℝ` (possibly singular), measurable convex
origin-symmetric set `K ⊆ EuclideanSpace ℝ ι`, and shift `y`,
`multivariateGaussian 0 S (y +ᵥ K) ≤ multivariateGaussian 0 S K`. -/
theorem multivariateGaussian_vadd_le_of_convex_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {K : Set (EuclideanSpace ℝ ι)} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (y : EuclideanSpace ℝ ι) :
    multivariateGaussian 0 S (y +ᵥ K) ≤ multivariateGaussian 0 S K := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
  exact (hasPrekopaLeindler_stdGaussian (EuclideanSpace ℝ ι) (by norm_num)
    (by norm_num)).measure_map_vadd_le_of_convex_symmetric
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) hK_meas hK_conv hK_sym y

/-- **Anderson's inequality for arbitrary centered Gaussian measures** on a finite-dimensional real
inner product space: if `μ` is `IsGaussian` with `∫ x, x ∂μ = 0`, then `μ (y +ᵥ K) ≤ μ K` for
every measurable, convex, origin-symmetric set `K` and shift `y`. -/
theorem IsGaussian.measure_vadd_le_of_convex_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (y : E) :
    μ (y +ᵥ K) ≤ μ K := by
  obtain ⟨T, rfl⟩ := IsGaussian.exists_stdGaussian_map μ hμ
  exact (hasPrekopaLeindler_stdGaussian _ (by norm_num)
    (by norm_num)).measure_map_vadd_le_of_convex_symmetric T hK_meas hK_conv hK_sym y

/-- **One-dimensional Anderson's inequality** for `gaussianReal 0 v`. -/
theorem gaussianReal_vadd_le_of_convex_symmetric (v : ℝ≥0) {K : Set ℝ}
    (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (y : ℝ) :
    gaussianReal 0 v (y +ᵥ K) ≤ gaussianReal 0 v K :=
  IsGaussian.measure_vadd_le_of_convex_symmetric (gaussianReal 0 v)
    (by simp [integral_id_gaussianReal]) hK_meas hK_conv hK_sym y

/-- **Random-vector Anderson's inequality**: if `X : Ω → E` has a centered Gaussian law
(`∫ ω, X ω ∂P = 0`), then `P (X ⁻¹' (y +ᵥ K)) ≤ P (X ⁻¹' K)` for every measurable, convex,
origin-symmetric `K` and `y`. -/
theorem HasGaussianLaw.measure_vadd_le_of_convex_symmetric {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → E} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {K : Set E} (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (y : E) :
    P (X ⁻¹' (y +ᵥ K)) ≤ P (X ⁻¹' K) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    simpa using hmean
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable
      (measurableSet_vadd_of_measurable hK_meas y),
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable hK_meas]
  exact IsGaussian.measure_vadd_le_of_convex_symmetric (P.map X) hmap_mean
    hK_meas hK_conv hK_sym y

end GaussianMeasures

section FunctionalAnderson

private lemma preimage_add_right_eq_neg_vadd {E : Type*} [AddCommGroup E] (S : Set E) (y : E) :
    (fun x ↦ x + y) ⁻¹' S = (-y) +ᵥ S := by
  ext x
  simp only [mem_preimage, mem_vadd_set, vadd_eq_add]
  exact ⟨fun hx ↦ ⟨x + y, hx, by abel⟩, by rintro ⟨z, hz, rfl⟩; simpa using hz⟩

private lemma lintegral_eq_setLIntegral_meas_ofReal_lt {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  have h := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hf one_pos
  simpa using h

/-- **Functional Anderson's inequality (`ℝ≥0∞` quasiconcave case)**: for a centered Gaussian
measure `μ` on a finite-dimensional real inner product space `E`, any measurable, even,
quasiconcave function `f : E → ℝ≥0∞`, and any shift `y ∈ E`,
`∫⁻ x, f (x + y) ∂μ ≤ ∫⁻ x, f x ∂μ`. -/
theorem IsGaussian.lintegral_add_le_of_quasiconcave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {f : E → ℝ≥0∞} (hf_meas : Measurable f) (hf_even : ∀ x, f (-x) = f x)
    (hf_qc : QuasiconcaveOn ℝ Set.univ f) (y : E) :
    ∫⁻ x, f (x + y) ∂μ ≤ ∫⁻ x, f x ∂μ := by
  rw [lintegral_eq_setLIntegral_meas_ofReal_lt μ (f := fun x ↦ f (x + y))
      (hf_meas.comp (measurable_id.add_const y)).aemeasurable,
    lintegral_eq_setLIntegral_meas_ofReal_lt μ (f := f) hf_meas.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  set S : Set E := {x | ENNReal.ofReal t < f x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf_meas
  have hS_conv : Convex ℝ S := by
    simpa [S] using hf_qc.convex_gt (ENNReal.ofReal t)
  have hS_sym : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    simpa [S, hf_even x] using hx
  have hpre : {x | ENNReal.ofReal t < f (x + y)} = (-y) +ᵥ S :=
    preimage_add_right_eq_neg_vadd S y
  rw [hpre]
  exact IsGaussian.measure_vadd_le_of_convex_symmetric μ hμ hS_meas hS_conv hS_sym (-y)

/-- Left-addition form of `ProbabilityTheory.IsGaussian.lintegral_add_le_of_quasiconcave`. -/
theorem IsGaussian.lintegral_add_left_le_of_quasiconcave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {f : E → ℝ≥0∞} (hf_meas : Measurable f) (hf_even : ∀ x, f (-x) = f x)
    (hf_qc : QuasiconcaveOn ℝ Set.univ f) (y : E) :
    ∫⁻ x, f (y + x) ∂μ ≤ ∫⁻ x, f x ∂μ := by
  simpa only [add_comm y] using
    IsGaussian.lintegral_add_le_of_quasiconcave μ hμ hf_meas hf_even hf_qc y

/-- **Dual functional Anderson's inequality (`ℝ≥0∞` quasiconvex case)**: for a centered Gaussian
measure `μ` on a finite-dimensional real inner product space `E`, any measurable, even,
quasiconvex function `g : E → ℝ≥0∞`, and any shift `y ∈ E`,
`∫⁻ x, g x ∂μ ≤ ∫⁻ x, g (x + y) ∂μ`. -/
theorem IsGaussian.le_lintegral_add_of_quasiconvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {g : E → ℝ≥0∞} (hg_meas : Measurable g) (hg_even : ∀ x, g (-x) = g x)
    (hg_qx : QuasiconvexOn ℝ Set.univ g) (y : E) :
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g (x + y) ∂μ := by
  rw [lintegral_eq_setLIntegral_meas_ofReal_lt μ (f := g) hg_meas.aemeasurable,
    lintegral_eq_setLIntegral_meas_ofReal_lt μ (f := fun x ↦ g (x + y))
      (hg_meas.comp (measurable_id.add_const y)).aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  set K : Set E := {x | g x ≤ ENNReal.ofReal t}
  have hK_meas : MeasurableSet K := measurableSet_le hg_meas measurable_const
  have hK_conv : Convex ℝ K := by
    simpa [K] using hg_qx (ENNReal.ofReal t)
  have hK_sym : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by
    simpa [K, hg_even x] using hx
  have hcompl_eq : {x | ENNReal.ofReal t < g x} = Kᶜ := by
    ext x
    simp [K]
  have hcompl_shift : {x | ENNReal.ofReal t < g (x + y)} = ((-y) +ᵥ K)ᶜ := by
    rw [← preimage_add_right_eq_neg_vadd K y]
    ext x
    simp [K]
  have hyK_meas : MeasurableSet ((-y) +ᵥ K) := measurableSet_vadd_of_measurable hK_meas (-y)
  have hand := IsGaussian.measure_vadd_le_of_convex_symmetric μ hμ hK_meas hK_conv hK_sym (-y)
  rw [hcompl_eq, hcompl_shift, measure_compl hK_meas (measure_ne_top μ K),
    measure_compl hyK_meas (measure_ne_top μ _), measure_univ]
  exact tsub_le_tsub_left hand 1

/-- Multivariate Gaussian form of `ProbabilityTheory.IsGaussian.lintegral_add_le_of_quasiconcave`
for an arbitrary matrix `S : Matrix ι ι ℝ`. -/
theorem multivariateGaussian_lintegral_add_le_of_quasiconcave
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    {f : EuclideanSpace ℝ ι → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_even : ∀ x, f (-x) = f x) (hf_qc : QuasiconcaveOn ℝ Set.univ f)
    (y : EuclideanSpace ℝ ι) :
    ∫⁻ x, f (x + y) ∂(multivariateGaussian 0 S) ≤ ∫⁻ x, f x ∂(multivariateGaussian 0 S) :=
  IsGaussian.lintegral_add_le_of_quasiconcave (multivariateGaussian 0 S)
    integral_id_multivariateGaussian hf_meas hf_even hf_qc y

private lemma quasiconcaveOn_ennreal_ofReal_posPart {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf_qc : QuasiconcaveOn ℝ Set.univ f) :
    QuasiconcaveOn ℝ Set.univ fun x ↦ ENNReal.ofReal (max (f x) 0) :=
  hf_qc.monotone_comp (g := fun t : ℝ ↦ ENNReal.ofReal (max t 0))
    fun _ _ hab ↦ ENNReal.ofReal_le_ofReal (max_le_max_right 0 hab)

private lemma quasiconvexOn_ennreal_ofReal_negPart {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf_qc : QuasiconcaveOn ℝ Set.univ f) :
    QuasiconvexOn ℝ Set.univ fun x ↦ ENNReal.ofReal (max (-f x) 0) :=
  hf_qc.antitone_comp (g := fun t : ℝ ↦ ENNReal.ofReal (max (-t) 0))
    fun _ _ hab ↦ ENNReal.ofReal_le_ofReal (max_le_max_right 0 (neg_le_neg hab))

/-- **Real-valued functional Anderson's inequality**: for a centered Gaussian measure `μ` on a
finite-dimensional real inner product space `E`, any measurable, even, quasiconcave function
`f : E → ℝ` that is integrable along with `x ↦ f (x + y)`,
`∫ x, f (x + y) ∂μ ≤ ∫ x, f x ∂μ`. -/
theorem IsGaussian.integral_add_le_of_quasiconcave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_even : ∀ x, f (-x) = f x)
    (hf_qc : QuasiconcaveOn ℝ Set.univ f) {y : E}
    (hf_int : Integrable f μ) (hfy_int : Integrable (fun x ↦ f (x + y)) μ) :
    ∫ x, f (x + y) ∂μ ≤ ∫ x, f x ∂μ := by
  let fp : E → ℝ := fun x ↦ max (f x) 0
  let fn : E → ℝ := fun x ↦ max (-f x) 0
  have hfp_meas : Measurable fp := hf_meas.max measurable_const
  have hfn_meas : Measurable fn := hf_meas.neg.max measurable_const
  have hfp_even : ∀ x, ENNReal.ofReal (fp (-x)) = ENNReal.ofReal (fp x) := fun x ↦ by
    simp [fp, hf_even x]
  have hfn_even : ∀ x, ENNReal.ofReal (fn (-x)) = ENNReal.ofReal (fn x) := fun x ↦ by
    simp [fn, hf_even x]
  have hpos := IsGaussian.lintegral_add_le_of_quasiconcave μ hμ
    hfp_meas.ennreal_ofReal hfp_even (quasiconcaveOn_ennreal_ofReal_posPart hf_qc) y
  have hneg := IsGaussian.le_lintegral_add_of_quasiconvex μ hμ
    hfn_meas.ennreal_ofReal hfn_even (quasiconvexOn_ennreal_ofReal_negPart hf_qc) y
  have hfp_int : Integrable fp μ := hf_int.pos_part
  have hfn_int : Integrable fn μ := hf_int.neg_part
  have hfyp_int : Integrable (fun x ↦ fp (x + y)) μ := hfy_int.pos_part
  have hfyn_int : Integrable (fun x ↦ fn (x + y)) μ := hfy_int.neg_part
  have hpos_real : ∫ x, fp (x + y) ∂μ ≤ ∫ x, fp x ∂μ := by
    refine (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun x : E ↦ (le_max_right (f x) 0 : 0 ≤ fp x))).mp ?_
    calc
      ENNReal.ofReal (∫ x, fp (x + y) ∂μ) = ∫⁻ x, ENNReal.ofReal (fp (x + y)) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hfyp_int (.of_forall fun _ ↦ le_max_right _ _)
      _ ≤ ∫⁻ x, ENNReal.ofReal (fp x) ∂μ := hpos
      _ = ENNReal.ofReal (∫ x, fp x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hfp_int (.of_forall fun _ ↦ le_max_right _ _)).symm
  have hneg_real : ∫ x, fn x ∂μ ≤ ∫ x, fn (x + y) ∂μ := by
    refine (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun x : E ↦ (le_max_right (-f (x + y)) 0 : 0 ≤ fn (x + y)))).mp ?_
    calc
      ENNReal.ofReal (∫ x, fn x ∂μ) = ∫⁻ x, ENNReal.ofReal (fn x) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hfn_int (.of_forall fun _ ↦ le_max_right _ _)
      _ ≤ ∫⁻ x, ENNReal.ofReal (fn (x + y)) ∂μ := hneg
      _ = ENNReal.ofReal (∫ x, fn (x + y) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hfyn_int (.of_forall fun _ ↦ le_max_right _ _)).symm
  have hsplit : ∫ x, f x ∂μ = ∫ x, fp x ∂μ - ∫ x, fn x ∂μ := by
    rw [← integral_sub hfp_int hfn_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  have hsplit_y : ∫ x, f (x + y) ∂μ = ∫ x, fp (x + y) ∂μ - ∫ x, fn (x + y) ∂μ := by
    rw [← integral_sub hfyp_int hfyn_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (max_zero_sub_max_neg_zero_eq_self (f (x + y))).symm
  rw [hsplit, hsplit_y]
  linarith

end FunctionalAnderson

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on $\mathbb{R}$: $K = [-1, 1]$ is measurable, convex, and
origin-symmetric, and satisfies `gaussianReal 0 1 ((1 : ℝ) +ᵥ K) ≤ gaussianReal 0 1 K`. -/
theorem anderson_gaussianReal_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    MeasurableSet K ∧ Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧
      gaussianReal 0 1 ((1 : ℝ) +ᵥ K) ≤ gaussianReal 0 1 K := by
  have hK_meas : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
  have hK_conv : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc (-1) 1
  have hK_sym : ∀ x ∈ Set.Icc (-1 : ℝ) 1, -x ∈ Set.Icc (-1 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ⟨hK_meas, hK_conv, hK_sym,
    gaussianReal_vadd_le_of_convex_symmetric 1 hK_meas hK_conv hK_sym 1⟩

/-- Sharpness witness for origin-symmetry on $\mathbb{R}$: $K = [1, 3]$ is measurable and convex
but not origin-symmetric, and translating by $-2$ strictly increases its standard Gaussian
measure (`gaussianReal 0 1 K < gaussianReal 0 1 ((-2 : ℝ) +ᵥ K)`). -/
theorem anderson_not_symmetric_witness :
    let K : Set ℝ := Set.Icc (1 : ℝ) 3
    MeasurableSet K ∧ Convex ℝ K ∧ ¬ (∀ x ∈ K, -x ∈ K) ∧
      gaussianReal 0 1 K < gaussianReal 0 1 ((-2 : ℝ) +ᵥ K) := by
  refine ⟨measurableSet_Icc, convex_Icc 1 3, ?_, ?_⟩
  · intro h
    have hmem : (-1 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := h 1 ⟨le_rfl, by norm_num⟩
    linarith [hmem.1]
  · have hshift : (-2 : ℝ) +ᵥ Set.Icc (1 : ℝ) 3 = Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp only [mem_vadd_set, vadd_eq_add, mem_Icc]
      exact ⟨by rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨x + 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hgauss_fin : ∀ s : Set ℝ, MeasurableSet s →
        ∫⁻ x in s, gaussianPDF 0 1 x ≠ ⊤ := fun s hs ↦ by
      rw [← withDensity_apply _ hs, ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
      exact measure_ne_top _ _
    rw [hshift, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Icc, withDensity_apply _ measurableSet_Icc]
    have htrans : ∫⁻ x in Set.Icc (1 : ℝ) 3, gaussianPDF 0 1 x =
        ∫⁻ x in Set.Icc (-1 : ℝ) 1, gaussianPDF 0 1 (x + 2) := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
        ← lintegral_add_right_eq_self (fun x ↦ (Set.Icc (1 : ℝ) 3).indicator (gaussianPDF 0 1) x) 2]
      refine lintegral_congr fun x ↦ ?_
      have hmem : x + 2 ∈ Set.Icc (1 : ℝ) 3 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      simp [indicator_apply, hmem]
    rw [htrans]
    have hsplit_le : ∫⁻ x in Set.Icc (-1 : ℝ) 0, gaussianPDF 0 1 (x + 2) ≤
        ∫⁻ x in Set.Icc (-1 : ℝ) 0, gaussianPDF 0 1 x := by
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
      simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (by positivity))
      have hx1 : -1 ≤ x := hx.1
      nlinarith
    have hsplit_lt : ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 (x + 2) <
        ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x := by
      have hbound : ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 (x + 2) ≤
          ENNReal.ofReal (Real.exp (-3 / 2 : ℝ)) *
            ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
        simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx0 : 0 < x := hx.1
        have hcalc : Real.exp (-3 / 2 : ℝ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
            (√(2 * Real.pi))⁻¹ * Real.exp (-3 / 2 + -x ^ 2 / 2) := by
          rw [Real.exp_add]
          ring
        rw [hcalc]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
      have hpos : 0 < ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x := by
        have hmin : gaussianPDF 0 1 1 * volume (Set.Ioc (0 : ℝ) 1) ≤
            ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
          simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by positivity))
          nlinarith [hx.1, hx.2]
        have h1pos : 0 < gaussianPDF 0 1 1 :=
          ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 1 one_ne_zero)
        have hvpos : (0 : ℝ≥0∞) < volume (Set.Ioc (0 : ℝ) 1) := by
          rw [Real.volume_Ioc]
          norm_num
        exact lt_of_lt_of_le (ENNReal.mul_pos h1pos.ne' hvpos.ne') hmin
      have hne_top : ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x ≠ ⊤ :=
        hgauss_fin _ measurableSet_Ioc
      have hlt_one : ENNReal.ofReal (Real.exp (-3 / 2 : ℝ)) < 1 :=
        ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      calc
        ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 (x + 2)
            ≤ ENNReal.ofReal (Real.exp (-3 / 2 : ℝ)) *
                ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x := hbound
        _ = (∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x) *
              ENNReal.ofReal (Real.exp (-3 / 2 : ℝ)) := mul_comm _ _
        _ < (∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x) * 1 :=
            ENNReal.mul_lt_mul_right hpos.ne' hne_top hlt_one
        _ = ∫⁻ x in Set.Ioc (0 : ℝ) 1, gaussianPDF 0 1 x := mul_one _
    have hunion : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1 := by
      ext x
      simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt x 0 with hx | hx
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Icc (-1 : ℝ) 0) (Set.Ioc (0 : ℝ) 1) := by
      rw [Set.disjoint_left]
      rintro x ⟨_, h1⟩ ⟨h2, _⟩
      linarith
    have hne_top_le : ∫⁻ x in Set.Icc (-1 : ℝ) 0, gaussianPDF 0 1 (x + 2) ≠ ⊤ := by
      have hle : ∫⁻ x in Set.Icc (-1 : ℝ) 0, gaussianPDF 0 1 (x + 2) ≤
          ∫⁻ x in Set.Icc (-1 : ℝ) 1, gaussianPDF 0 1 (x + 2) :=
        lintegral_mono_set (Icc_subset_Icc_right (by norm_num))
      rw [← htrans] at hle
      exact ne_top_of_le_ne_top (hgauss_fin _ measurableSet_Icc) hle
    rw [hunion, lintegral_union measurableSet_Ioc hdisj, lintegral_union measurableSet_Ioc hdisj]
    exact ENNReal.add_lt_add_of_le_of_lt hne_top_le hsplit_le hsplit_lt

end Witnesses

end ProbabilityTheory
