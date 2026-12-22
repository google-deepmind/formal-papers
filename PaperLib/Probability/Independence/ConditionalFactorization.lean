module

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Probability.Independence.Integration

/-!
# Conditional Independence Factorization of Conditional Expectations and Matrices

This module develops factorization results for conditional expectations and conditional
covariances under conditional independence:

1. **Fiberwise Independence of the Conditional Expectation Kernel**: under
   `CondIndepFun m' hm' f g μ` on a standard Borel space `Ω` with countably generated (or
   countable `Ω`) codomains, the regular conditional probabilities `condExpKernel μ m' ω` render
   `f` and `g` independent for `μ.trim hm'`-a.e. and `μ`-a.e. `ω`.
2. **Bilinear and Scalar Factorization**: continuous bilinear pairings `B (X ω) (Y ω)` and real
   products `X * Y` factor through conditional expectation `μ[· | m']` under `CondIndepFun`, and
   square-integrable conditionally independent real variables have `cov[X, Y; μ | m'] =ᵐ[μ] 0`.
3. **Matrix-Vector and Euclidean Operator Factorization**: conditional independence of random
   matrices `H` and random vectors `g` implies `μ[H *ᵥ g | m'] =ᵐ[μ] μ[H | m'] *ᵥ μ[g | m']`
   (under the elementwise matrix norm) and `μ[H.toEuclideanCLM g | m'] =ᵐ[μ]
   (μ[H | m']).toEuclideanCLM (μ[g | m'])` (under the $\ell^2$ operator norm).
4. **Finite Witness**: an explicit witness on `Bool × Bool × Bool` conditioned on the first
   coordinate exhibiting both conditional factorization and dependent non-factorization.

## Main declarations

- `Matrix.elementwiseContinuousENorm`,
  `Matrix.elementwiseBorelSpace`.
- `ProbabilityTheory.CondIndepFun.ae_indepFun_condExpKernel`,
  `ProbabilityTheory.CondIndepFun.ae_indepFun_condExpKernel'`.
- `ProbabilityTheory.CondIndepFun.condExp_bilin_ae_eq`,
  `ProbabilityTheory.CondIndepFun.condExp_mul_ae_eq`,
  `ProbabilityTheory.CondIndepFun.condExp_fun_mul_ae_eq`,
  `ProbabilityTheory.CondIndepFun.condCov_ae_eq_zero`.
- `ProbabilityTheory.CondIndepFun.condExp_mulVec_ae_eq`,
  `ProbabilityTheory.CondIndepFun.condExp_toEuclideanCLM_ae_eq`.
- `ProbabilityTheory.exists_condIndepFun_condExp_mul_eq_and_ne`.

## References

* Nikhil Nayak, Julia White, Urchade Zaratiana, Kelton Zhang, Henrijs Princis, et al.,
  *Correcting Stochastic Update Bias in Preconditioned Language Model Optimizers*,
  arXiv:2605.20756 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory MeasurableSpace
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Matrix

/-- Elementwise supremum `ContinuousENorm` aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
def elementwiseContinuousENorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

/-- Elementwise supremum `BorelSpace` aligned with `Matrix.normedAddCommGroup`'s topology. -/
theorem elementwiseBorelSpace {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    @BorelSpace (Matrix m n E)
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace inferInstance :=
  inferInstanceAs <| BorelSpace (m → n → E)

namespace Norms.Elementwise
attribute [scoped instance] Matrix.elementwiseContinuousENorm Matrix.elementwiseBorelSpace
end Norms.Elementwise

end Matrix

namespace ProbabilityTheory

/-! ### 1. Fiberwise Independence of the Conditional Expectation Kernel -/

section KernelIndependence

variable {Ω β γ : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace β] [MeasurableSpace γ] [CountableOrCountablyGenerated Ω (β × γ)]
  {f : Ω → β} {g : Ω → γ}

/-- If `f` and `g` are conditionally independent given `m'` with respect to `μ`, then `f` and `g`
are independent under the regular conditional probability `condExpKernel μ m' ω` for
`μ.trim hm'`-almost every `ω`. -/
theorem CondIndepFun.ae_indepFun_condExpKernel (hfg : CondIndepFun m' hm' f g μ)
    (hf : Measurable f) (hg : Measurable g) :
    ∀ᵐ ω ∂(μ.trim hm'), f ⟂ᵢ[condExpKernel μ m' ω] g := by
  have hmap : (condExpKernel μ m').map (fun ω ↦ (f ω, g ω)) =ᵐ[μ.trim hm']
      (condExpKernel μ m').map f ×ₖ (condExpKernel μ m').map g :=
    (condIndepFun_iff_map_prod_eq_prod_map_map hf hg).mp hfg
  filter_upwards [hmap] with ω hω
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  simpa only [Kernel.map_apply _ (hf.prodMk hg), Kernel.prod_apply,
    Kernel.map_apply _ hf, Kernel.map_apply _ hg] using hω

/-- Corollary of `ProbabilityTheory.CondIndepFun.ae_indepFun_condExpKernel` with respect to
`μ`. -/
theorem CondIndepFun.ae_indepFun_condExpKernel' (hfg : CondIndepFun m' hm' f g μ)
    (hf : Measurable f) (hg : Measurable g) :
    ∀ᵐ ω ∂μ, f ⟂ᵢ[condExpKernel μ m' ω] g :=
  ae_of_ae_trim hm' (hfg.ae_indepFun_condExpKernel hf hg)

end KernelIndependence

/-! ### 2. Continuous Bilinear, Scalar Multiplication, and Conditional Covariance Factorization -/

section BilinearAndScalar

variable {Ω E₁ E₂ E₃ : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]

/-- Continuous bilinear factorization of conditional expectation under conditional
independence. -/
theorem CondIndepFun.condExp_bilin_ae_eq {X : Ω → E₁} {Y : Ω → E₂} (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (hXY : CondIndepFun m' hm' X Y μ) (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ)
    (hB_int : Integrable (fun ω ↦ B (X ω) (Y ω)) μ) :
    μ[fun ω ↦ B (X ω) (Y ω) | m'] =ᵐ[μ] fun ω ↦ B (μ[X | m'] ω) (μ[Y | m'] ω) := by
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm' hB_int,
    condExp_ae_eq_integral_condExpKernel hm' hX_int,
    condExp_ae_eq_integral_condExpKernel hm' hY_int,
    hX_int.condExpKernel_ae (m := m'), hY_int.condExpKernel_ae (m := m'),
    hXY.ae_indepFun_condExpKernel' hX_meas hY_meas] with ω hBω hXω hYω hXk hYk hind
  rw [hBω, hXω, hYω]
  exact hind.integral_bilin hXk hYk B

/-- Scalar conditional expectation factorization for conditionally independent real variables. -/
theorem CondIndepFun.condExp_mul_ae_eq {X Y : Ω → ℝ} (hXY : CondIndepFun m' hm' X Y μ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) (hXY_int : Integrable (X * Y) μ) :
    μ[X * Y | m'] =ᵐ[μ] μ[X | m'] * μ[Y | m'] := by
  have h : μ[fun ω ↦ X ω * Y ω | m'] =ᵐ[μ] fun ω ↦ μ[X | m'] ω * μ[Y | m'] ω := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      hXY.condExp_bilin_ae_eq (ContinuousLinearMap.mul ℝ ℝ) hX_meas hY_meas hX_int hY_int hXY_int
  exact h

/-- Pointwise form of `ProbabilityTheory.CondIndepFun.condExp_mul_ae_eq`. -/
theorem CondIndepFun.condExp_fun_mul_ae_eq {X Y : Ω → ℝ} (hXY : CondIndepFun m' hm' X Y μ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ)
    (hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ) :
    μ[fun ω ↦ X ω * Y ω | m'] =ᵐ[μ] fun ω ↦ μ[X | m'] ω * μ[Y | m'] ω :=
  hXY.condExp_mul_ae_eq hX_meas hY_meas hX_int hY_int hXY_int

/-- Square-integrable conditionally independent real random variables have zero conditional
covariance almost surely. -/
theorem CondIndepFun.condCov_ae_eq_zero {X Y : Ω → ℝ} (hXY : CondIndepFun m' hm' X Y μ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ) :
    cov[X, Y; μ | m'] =ᵐ[μ] 0 := by
  filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hm' hX_L2 hY_L2,
    hXY.condExp_mul_ae_eq hX_meas hY_meas (hX_L2.integrable one_le_two)
      (hY_L2.integrable one_le_two) (hX_L2.integrable_mul hY_L2)] with ω hcov hmul
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.mul_apply] at hcov hmul ⊢
  rw [hcov, hmul, sub_self]

end BilinearAndScalar

/-! ### 3. Matrix-Vector and Euclidean Linear Map Factorization -/

section MatrixMulVec

open scoped Matrix Matrix.Norms.Elementwise

variable {Ω m n : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype m] [Fintype n]

private def mulVecCLMBilin :
    Matrix m n ℝ →L[ℝ] (n → ℝ) →L[ℝ] (m → ℝ) :=
  ((LinearMap.toContinuousLinearMap.toLinearMap).comp
    (Matrix.mulVecBilin ℝ ℝ : Matrix m n ℝ →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (m → ℝ))).toContinuousLinearMap

/-- Conditional expectation factorization for matrix-vector multiplication under the elementwise
matrix norm. -/
theorem CondIndepFun.condExp_mulVec_ae_eq {H : Ω → Matrix m n ℝ} {g : Ω → n → ℝ}
    (hHg : CondIndepFun m' hm' H g μ) (hH_meas : Measurable H) (hg_meas : Measurable g)
    (hH_int : Integrable H μ) (hg_int : Integrable g μ)
    (hHg_int : Integrable (fun ω ↦ H ω *ᵥ g ω) μ) :
    μ[fun ω ↦ H ω *ᵥ g ω | m'] =ᵐ[μ] fun ω ↦ (μ[H | m'] ω) *ᵥ (μ[g | m'] ω) :=
  hHg.condExp_bilin_ae_eq (mulVecCLMBilin (m := m) (n := n)) hH_meas hg_meas hH_int hg_int hHg_int

end MatrixMulVec

section MatrixEuclideanCLM

open scoped Matrix.Norms.L2Operator

variable {Ω n : Type*} {m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  [StandardBorelSpace Ω] {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype n] [DecidableEq n]

private def toEuclideanCLMBilin :
    Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
      map_add' := map_add _
      map_smul' := map_smul _ }

/-- Conditional expectation factorization for `Matrix.toEuclideanCLM` acting on
`EuclideanSpace ℝ n` under the $\ell^2$ operator norm on `Matrix n n ℝ`. -/
theorem CondIndepFun.condExp_toEuclideanCLM_ae_eq
    {H : Ω → Matrix n n ℝ} {g : Ω → EuclideanSpace ℝ n}
    (hHg : CondIndepFun m' hm' H g μ) (hH_meas : Measurable H) (hg_meas : Measurable g)
    (hH_int : Integrable H μ) (hg_int : Integrable g μ)
    (hHg_int : Integrable (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (H ω) (g ω)) μ) :
    μ[fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (H ω) (g ω) | m'] =ᵐ[μ]
      fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (μ[H | m'] ω) (μ[g | m'] ω) := by
  have : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ (Matrix n n ℝ)
  exact hHg.condExp_bilin_ae_eq (toEuclideanCLMBilin (n := n)) hH_meas hg_meas hH_int hg_int
    hHg_int

end MatrixEuclideanCLM

/-! ### 4. Nontrivial Separation Witness on `Bool × Bool × Bool` -/

section Witness

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private def uniformBoolCube : Measure (Bool × Bool × Bool) := (8⁻¹ : ℝ≥0∞) • Measure.count

private lemma instIsProbabilityMeasureUniformBoolCube :
    IsProbabilityMeasure uniformBoolCube :=
  ⟨by
    rw [uniformBoolCube, smul_apply, smul_eq_mul, Measure.count_univ]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_uniformBoolCube (f : Bool × Bool × Bool → ℝ) :
    ∫ ω, f ω ∂uniformBoolCube =
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f (a, b, c)) / 8 := by
  rw [uniformBoolCube, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype (μ := Measure.count) (Integrable.of_finite (f := f)),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [Measure.real_def, smul_eq_mul]; ring

private lemma condExp_fst_uniformBoolCube (f : Bool × Bool × Bool → ℝ) :
    uniformBoolCube[f |
        MeasurableSpace.comap (fun ω : Bool × Bool × Bool ↦ ω.1) inferInstance]
      =ᵐ[uniformBoolCube] fun ω ↦ (∑ b : Bool, ∑ c : Bool, f (ω.1, b, c)) / 4 := by
  have : IsProbabilityMeasure uniformBoolCube := instIsProbabilityMeasureUniformBoolCube
  let π₁ : Bool × Bool × Bool → Bool := fun ω ↦ ω.1
  have hgm : StronglyMeasurable[MeasurableSpace.comap π₁ inferInstance]
      (fun ω : Bool × Bool × Bool ↦ (∑ b : Bool, ∑ c : Bool, f (ω.1, b, c)) / 4) :=
    ((measurable_of_finite (fun a : Bool ↦ (∑ b : Bool, ∑ c : Bool, f (a, b, c)) / 4)).comp
      (comap_measurable π₁)).stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (measurable_of_finite π₁).comap_le
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite) ?_ hgm.aestronglyMeasurable
  rintro s ⟨t, _, rfl⟩ _
  rw [← integral_indicator (measurable_of_finite π₁ (MeasurableSet.of_discrete (s := t))),
    ← integral_indicator (measurable_of_finite π₁ (MeasurableSet.of_discrete (s := t))),
    integral_uniformBoolCube, integral_uniformBoolCube]
  have hterm (a : Bool) :
      (∑ b : Bool, ∑ c : Bool,
        (π₁ ⁻¹' t).indicator
          (fun ω : Bool × Bool × Bool ↦ (∑ b' : Bool, ∑ c' : Bool, f (ω.1, b', c')) / 4)
          (a, b, c)) =
        ∑ b : Bool, ∑ c : Bool, (π₁ ⁻¹' t).indicator f (a, b, c) := by
    by_cases ha : a ∈ t <;> simp [Set.indicator, π₁, ha]; ring
  simp_rw [hterm]

/-- Explicit witness on the finite probability space `Bool × Bool × Bool` conditioned on the first
coordinate: `(X, Y)` is conditionally independent (even though unconditionally correlated,
`cov[X, Y; μ] ≠ 0`), so `μ[X * Y | m'] =ᵐ[μ] μ[X | m'] * μ[Y | m']` and
`cov[X, Y; μ | m'] =ᵐ[μ] 0`; meanwhile `(X, Z)` fails conditional independence, fails conditional
expectation factorization, and has nonzero conditional covariance. -/
theorem exists_condIndepFun_condExp_mul_eq_and_ne :
    ∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X Y Z : Bool × Bool × Bool → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      MemLp X 2 μ ∧ MemLp Y 2 μ ∧ MemLp Z 2 μ ∧
      cov[X, Y; μ] ≠ 0 ∧
      ∃ (m' : MeasurableSpace (Bool × Bool × Bool))
        (hm' : m' ≤ Prod.instMeasurableSpace),
        CondIndepFun m' hm' X Y μ ∧
        μ[X * Y | m'] =ᵐ[μ] μ[X | m'] * μ[Y | m'] ∧
        cov[X, Y; μ | m'] =ᵐ[μ] 0 ∧
        ¬ CondIndepFun m' hm' X Z μ ∧
        ¬ (μ[X * Z | m'] =ᵐ[μ] μ[X | m'] * μ[Z | m']) ∧
        ¬ (cov[X, Z; μ | m'] =ᵐ[μ] 0) := by
  classical
  have : IsProbabilityMeasure uniformBoolCube := instIsProbabilityMeasureUniformBoolCube
  let π₁ : Bool × Bool × Bool → Bool := fun ω ↦ ω.1
  let X : Bool × Bool × Bool → ℝ := fun ω ↦ boolSign ω.1 + boolSign ω.2.1
  let Y : Bool × Bool × Bool → ℝ := fun ω ↦ boolSign ω.1 + boolSign ω.2.2
  let Z : Bool × Bool × Bool → ℝ := fun ω ↦ boolSign ω.1 - boolSign ω.2.1
  have hEX : ∫ ω, X ω ∂uniformBoolCube = 0 := by
    rw [integral_uniformBoolCube]; simp [X, boolSign]; norm_num
  have hEY : ∫ ω, Y ω ∂uniformBoolCube = 0 := by
    rw [integral_uniformBoolCube]; simp [Y, boolSign]; norm_num
  have hcovXY_uncond : cov[X, Y; uniformBoolCube] ≠ 0 := by
    rw [covariance_eq_sub (MemLp.of_discrete (μ := uniformBoolCube) (p := 2))
      (MemLp.of_discrete (μ := uniformBoolCube) (p := 2)), hEX, hEY, mul_zero, sub_zero,
      integral_uniformBoolCube]
    simp only [Pi.mul_apply, X, Y, boolSign, Fintype.sum_bool]
    norm_num
  refine ⟨uniformBoolCube, instIsProbabilityMeasureUniformBoolCube, X, Y, Z,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    MemLp.of_discrete, MemLp.of_discrete, MemLp.of_discrete, hcovXY_uncond,
    MeasurableSpace.comap π₁ inferInstance, (measurable_of_finite π₁).comap_le, ?_⟩
  have hm' : MeasurableSpace.comap π₁ inferInstance ≤ Prod.instMeasurableSpace :=
    (measurable_of_finite π₁).comap_le
  have hind : CondIndepFun (MeasurableSpace.comap π₁ inferInstance) hm' X Y uniformBoolCube := by
    rw [condIndepFun_iff_condExp_inter_preimage_eq_mul Measurable.of_discrete
      Measurable.of_discrete]
    intro s t _ _
    have h1 := condExp_fst_uniformBoolCube ((X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)))
    have h2 := condExp_fst_uniformBoolCube ((Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)))
    have h12 := condExp_fst_uniformBoolCube (((X ⁻¹' s ∩ Y ⁻¹' t)).indicator (fun _ ↦ (1 : ℝ)))
    filter_upwards [h1, h2, h12] with ω h1ω h2ω h12ω
    change uniformBoolCube[(X ⁻¹' s ∩ Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap π₁ inferInstance] ω =
      uniformBoolCube[(X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap π₁ inferInstance] ω *
        uniformBoolCube[(Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap π₁ inferInstance] ω
    rw [h1ω, h2ω, h12ω]
    let u : Bool → ℝ := fun b ↦ if boolSign ω.1 + boolSign b ∈ s then 1 else 0
    let v : Bool → ℝ := fun c ↦ if boolSign ω.1 + boolSign c ∈ t then 1 else 0
    have hu (b c : Bool) :
        (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) (ω.1, b, c) = u b := by
      simp [Set.indicator, X, u]
    have hv (b c : Bool) :
        (Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) (ω.1, b, c) = v c := by
      simp [Set.indicator, Y, v]
    have huv (b c : Bool) :
        (X ⁻¹' s ∩ Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) (ω.1, b, c) = u b * v c := by
      by_cases hb : boolSign ω.1 + boolSign b ∈ s <;>
        by_cases hc : boolSign ω.1 + boolSign c ∈ t <;>
        simp [Set.indicator, X, Y, u, v, hb, hc]
    simp_rw [huv, hu, hv, Fintype.sum_bool]
    ring
  have hmulXY : uniformBoolCube[X * Y | MeasurableSpace.comap π₁ inferInstance]
      =ᵐ[uniformBoolCube]
      uniformBoolCube[X | MeasurableSpace.comap π₁ inferInstance] *
        uniformBoolCube[Y | MeasurableSpace.comap π₁ inferInstance] :=
    hind.condExp_mul_ae_eq Measurable.of_discrete Measurable.of_discrete
      Integrable.of_finite Integrable.of_finite Integrable.of_finite
  have hcovXY : cov[X, Y; uniformBoolCube |
      MeasurableSpace.comap π₁ inferInstance] =ᵐ[uniformBoolCube] 0 :=
    hind.condCov_ae_eq_zero Measurable.of_discrete Measurable.of_discrete
      MemLp.of_discrete MemLp.of_discrete
  have hceX : uniformBoolCube[X | MeasurableSpace.comap π₁ inferInstance] =ᵐ[uniformBoolCube]
      fun ω ↦ boolSign ω.1 := by
    filter_upwards [condExp_fst_uniformBoolCube X] with ω hω
    rw [hω]; simp [X, boolSign]; ring
  have hceZ : uniformBoolCube[Z | MeasurableSpace.comap π₁ inferInstance] =ᵐ[uniformBoolCube]
      fun ω ↦ boolSign ω.1 := by
    filter_upwards [condExp_fst_uniformBoolCube Z] with ω hω
    rw [hω]; simp [Z, boolSign]; ring
  have hXZ_zero : X * Z = 0 := by
    ext ⟨a, b, c⟩
    cases a <;> cases b <;> simp [X, Z, boolSign]
  have hmulXZ_ne : ¬ (uniformBoolCube[X * Z | MeasurableSpace.comap π₁ inferInstance]
      =ᵐ[uniformBoolCube]
      uniformBoolCube[X | MeasurableSpace.comap π₁ inferInstance] *
        uniformBoolCube[Z | MeasurableSpace.comap π₁ inferInstance]) := by
    intro heq
    have h01 : (0 : Bool × Bool × Bool → ℝ) =ᵐ[uniformBoolCube] fun _ ↦ (1 : ℝ) := by
      filter_upwards [heq, hceX, hceZ] with ω hω hXω hZω
      simp only [hXZ_zero, condExp_zero, Pi.zero_apply, Pi.mul_apply] at hω ⊢
      rw [hω, hXω, hZω]
      cases ω.1 <;> simp [boolSign]
    have hint := integral_congr_ae h01
    norm_num at hint
  have hnot_ind : ¬ CondIndepFun (MeasurableSpace.comap π₁ inferInstance) hm' X Z
      uniformBoolCube :=
    fun h ↦ hmulXZ_ne (h.condExp_mul_ae_eq Measurable.of_discrete Measurable.of_discrete
      Integrable.of_finite Integrable.of_finite Integrable.of_finite)
  have hcovXZ_ne : ¬ (cov[X, Z; uniformBoolCube |
      MeasurableSpace.comap π₁ inferInstance] =ᵐ[uniformBoolCube] 0) := by
    intro h0
    have hcov_eq : cov[X, Z; uniformBoolCube | MeasurableSpace.comap π₁ inferInstance]
        =ᵐ[uniformBoolCube] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hm'
        (MemLp.of_discrete (f := X) (μ := uniformBoolCube) (p := 2))
        (MemLp.of_discrete (f := Z) (μ := uniformBoolCube) (p := 2)),
        hceX, hceZ] with ω hω hXω hZω
      simp only [hXZ_zero, condExp_zero, Pi.sub_apply, Pi.zero_apply, Pi.mul_apply] at hω ⊢
      rw [hω, hXω, hZω]
      cases ω.1 <;> simp [boolSign]
    have h01 : (0 : Bool × Bool × Bool → ℝ) =ᵐ[uniformBoolCube] fun _ ↦ (-1 : ℝ) :=
      h0.symm.trans hcov_eq
    have hint := integral_congr_ae h01
    norm_num at hint
  exact ⟨hind, hmulXY, hcovXY, hnot_ind, hmulXZ_ne, hcovXZ_ne⟩

end Witness

end ProbabilityTheory
