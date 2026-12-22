module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import PaperLib.Probability.Concentration.SubgaussianQuadraticForm.GaussianTail

/-!
# Subgaussian Random Vectors and Positive-Semidefinite Quadratic-Form Concentration

Directional subgaussian random vectors, Gaussian decoupling exponential moment bounds, and sharp
dimension-free upper tail inequalities for positive-semidefinite quadratic forms $\|A X\|_2^2$:

1. **Subgaussian random vectors**:
   `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF` (factored onto the canonical
   `_root_.ProbabilityTheory.IsSubgaussianVec` carrier from
   `PaperLib.Statistics.HighDimensional.SubgaussianProcess`), equivalence with directional
   `_root_.ProbabilityTheory.HasSubgaussianMGF`, closure under independent coordinates and
   isotropic Gaussians, and `[Nontrivial]` positive and negative witnesses.
2. **Gaussian decoupling MGF bounds**:
   `PaperLib.ProbabilityTheory.IndepFun.bilinear_mgf_le_stdGaussian_quad_linear`,
   `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le_stdGaussian`,
   and `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le`.
3. **Sharp PSD quadratic-form tail inequalities**:
   `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_quadForm_gt_le` (general
   $\mu, \sigma$),
   `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_quadForm_gt_le_zero_one`
   ($\mu = 0, \sigma = 1$), and
   `PaperLib.ProbabilityTheory.iIndepFun.measureReal_quadForm_gt_le_of_mem_Icc` (bounded /
   Rademacher coordinates).

## Main declarations

- `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF`,
  `PaperLib.ProbabilityTheory.hasSubgaussianVectorMGF_iff_hasSubgaussianMGF`,
  `PaperLib.ProbabilityTheory.exists_hasSubgaussianVectorMGF_and_not_hasSubgaussianVectorMGF`.
- `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le_stdGaussian`,
  `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le`.
- `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_quadForm_gt_le`,
  `PaperLib.ProbabilityTheory.HasSubgaussianVectorMGF.measureReal_quadForm_gt_le_zero_one`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_quadForm_gt_le_of_mem_Icc`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace PaperLib.ProbabilityTheory

/-! ### 1. Subgaussian random vectors and canonical examples -/

section SubgaussianVectors

/-- A random vector $X : \Omega \to \mathrm{EuclideanSpace}\ \mathbb{R}\ n$ has a
$\sigma$-subgaussian moment-generating function around mean proxy $\mu$ under $P$ if $\sigma \ge 0$
and the centered vector $X - \mu$ is $\sigma^2$-sub-Gaussian in the sense of
`_root_.ProbabilityTheory.IsSubgaussianVec` (equivalently, for every direction
$\alpha \in \mathrm{EuclideanSpace}\ \mathbb{R}\ n$,
$\exp\langle \alpha, X - \mu\rangle$ is $P$-integrable with
$\int \exp\langle \alpha, X(\omega) - \mu\rangle\,dP(\omega)
  \le \exp(\|\alpha\|_2^2 \sigma^2 / 2)$). -/
@[expose]
def HasSubgaussianVectorMGF {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (X : Ω → EuclideanSpace ℝ n) (μ : EuclideanSpace ℝ n) (σ : ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  0 ≤ σ ∧ _root_.ProbabilityTheory.IsSubgaussianVec (fun ω ↦ X ω - μ)
    (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P

/-- Equivalence between `HasSubgaussianVectorMGF` and directionwise scalar `HasSubgaussianMGF`. -/
theorem hasSubgaussianVectorMGF_iff_hasSubgaussianMGF {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ} {P : Measure Ω} :
    HasSubgaussianVectorMGF X μ σ P ↔
      0 ≤ σ ∧ ∀ α : EuclideanSpace ℝ n,
        HasSubgaussianMGF (fun ω ↦ inner ℝ α (X ω - μ))
          ⟨‖α‖ ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ P := by
  refine and_congr_right fun _ ↦ ?_
  rw [isSubgaussianVec_iff]
  refine forall_congr' fun α ↦ ?_
  have hparam : ‖α‖₊ ^ 2 * NNReal.mk (σ ^ 2) (sq_nonneg σ) =
      ⟨‖α‖ ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ :=
    NNReal.coe_injective (by simp; rfl)
  rw [hparam]

/-- Unfolding characterization of `HasSubgaussianVectorMGF`. -/
@[grind =]
theorem hasSubgaussianVectorMGF_iff {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ} {P : Measure Ω} :
    HasSubgaussianVectorMGF X μ σ P ↔
      0 ≤ σ ∧ ∀ α : EuclideanSpace ℝ n,
        Integrable (fun ω ↦ _root_.Real.exp (inner ℝ α (X ω - μ))) P ∧
          ∫ ω, _root_.Real.exp (inner ℝ α (X ω - μ)) ∂P ≤
            _root_.Real.exp (‖α‖ ^ 2 * σ ^ 2 / 2) := by
  rw [hasSubgaussianVectorMGF_iff_hasSubgaussianMGF]
  refine and_congr_right fun _hσ ↦ ⟨fun h α ↦ ?_, fun h α ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have h1 := h α
    refine ⟨by simpa only [one_mul] using h1.integrable_exp_mul 1, ?_⟩
    have hm := h1.mgf_le 1
    rw [mgf] at hm
    change ∫ x, _root_.Real.exp (1 * inner ℝ α (X x - μ)) ∂P ≤
      _root_.Real.exp ((‖α‖ ^ 2 * σ ^ 2) * 1 ^ 2 / 2) at hm
    simpa only [one_mul, one_pow, mul_one] using hm
  · have ht := (h (t • α)).1
    simpa only [real_inner_smul_left] using ht
  · have ht := (h (t • α)).2
    rw [mgf]
    change ∫ x, _root_.Real.exp (t * inner ℝ α (X x - μ)) ∂P ≤
      _root_.Real.exp ((‖α‖ ^ 2 * σ ^ 2) * t ^ 2 / 2)
    simpa only [real_inner_smul_left, norm_smul, _root_.Real.norm_eq_abs, mul_pow, sq_abs,
      show t ^ 2 * ‖α‖ ^ 2 * σ ^ 2 / 2 = (‖α‖ ^ 2 * σ ^ 2) * t ^ 2 / 2 by ring] using ht

/-- Exponential-moment characterization of `HasSubgaussianVectorMGF`. -/
theorem hasSubgaussianVectorMGF_def {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (X : Ω → EuclideanSpace ℝ n) (μ : EuclideanSpace ℝ n) (σ : ℝ) (P : Measure Ω) :
    HasSubgaussianVectorMGF X μ σ P ↔
      0 ≤ σ ∧ ∀ α : EuclideanSpace ℝ n,
        Integrable (fun ω ↦ _root_.Real.exp (inner ℝ α (X ω - μ))) P ∧
          ∫ ω, _root_.Real.exp (inner ℝ α (X ω - μ)) ∂P ≤ _root_.Real.exp (‖α‖ ^ 2 * σ ^ 2 / 2) :=
  hasSubgaussianVectorMGF_iff

/-- Directionwise `HasSubgaussianMGF` extraction from `HasSubgaussianVectorMGF`. -/
theorem HasSubgaussianVectorMGF.hasSubgaussianMGF_inner {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ} {P : Measure Ω}
    (hX : HasSubgaussianVectorMGF X μ σ P) (α : EuclideanSpace ℝ n) :
    HasSubgaussianMGF (fun ω ↦ inner ℝ α (X ω - μ))
      ⟨‖α‖ ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ P :=
  (hasSubgaussianVectorMGF_iff_hasSubgaussianMGF.mp hX).2 α

/-- Every random vector satisfying `HasSubgaussianVectorMGF` is automatically `AEMeasurable`. -/
theorem HasSubgaussianVectorMGF.aemeasurable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ} {P : Measure Ω}
    (hX : HasSubgaussianVectorMGF X μ σ P) :
    AEMeasurable X P := by
  have hcoord : ∀ j : n, AEMeasurable (fun ω ↦ (X ω).ofLp j) P := fun j ↦ by
    have hj := (hX.2.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable
    have heq : (fun ω ↦ (X ω).ofLp j) = fun ω ↦ (X ω - μ) j + μ.ofLp j := by
      ext ω
      simp
    rw [heq]
    exact hj.add_const _
  have hpi : AEMeasurable (fun ω ↦ (X ω).ofLp) P := aemeasurable_pi_iff.mpr hcoord
  have hcont : Continuous (WithLp.toLp 2 : (n → ℝ) → EuclideanSpace ℝ n) :=
    PiLp.continuous_toLp 2 _
  refine (hcont.measurable.comp_aemeasurable hpi).congr (.of_forall fun ω ↦ ?_)
  simp [Function.comp_apply]

/-- Monotonicity of `HasSubgaussianVectorMGF` in the variance proxy parameter $\sigma$. -/
theorem HasSubgaussianVectorMGF.mono {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ σ' : ℝ} {P : Measure Ω}
    (hX : HasSubgaussianVectorMGF X μ σ P) (hσσ' : σ ≤ σ') :
    HasSubgaussianVectorMGF X μ σ' P :=
  ⟨hX.1.trans hσσ',
    hX.2.mono (show NNReal.mk (σ ^ 2) (sq_nonneg σ) ≤ NNReal.mk (σ' ^ 2) (sq_nonneg σ') from
      pow_le_pow_left₀ hX.1 hσσ' 2)⟩

/-- At $\sigma = 0$, any subgaussian random vector equals its center $\mu$ almost everywhere. -/
theorem HasSubgaussianVectorMGF.ae_eq_of_zero {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {P : Measure Ω}
    (hX : HasSubgaussianVectorMGF X μ 0 P) :
    X =ᵐ[P] fun _ ↦ μ := by
  have hcoord : ∀ j : n, ∀ᵐ ω ∂P, (X ω).ofLp j = μ.ofLp j := fun j ↦ by
    have hj := hX.2.hasSubgaussianMGF_coord_euclideanSpace j
    have h0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by ext; simp
    rw [h0] at hj
    filter_upwards [hj.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
    simp only [Pi.zero_apply, PiLp.sub_apply] at hω
    linarith
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext j
  exact hω j

/-- Independent coordinates with scalar `HasSubgaussianMGF` assemble into a subgaussian random
vector on `EuclideanSpace ℝ n`. -/
theorem HasSubgaussianVectorMGF.of_iIndepFun_hasSubgaussianMGF {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] {P : Measure Ω} {x : n → Ω → ℝ} {μ : n → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : iIndepFun x P)
    (hx : ∀ j, HasSubgaussianMGF (fun ω ↦ x j ω - μ j) ⟨σ ^ 2, sq_nonneg σ⟩ P) :
    HasSubgaussianVectorMGF (fun ω ↦ WithLp.toLp 2 (fun j ↦ x j ω)) (WithLp.toLp 2 μ) σ P := by
  refine ⟨hσ, ?_⟩
  have hindep' : iIndepFun (fun j ω ↦ x j ω - μ j) P :=
    hindep.comp (fun j u ↦ u - μ j) (fun _ ↦ by fun_prop)
  exact (isSubgaussianVec_euclideanSpace_of_iIndepFun hindep' hx).congr
    (.of_forall fun ω ↦ by ext j; simp)

/-- Exact exponential moment of a linear functional under the isotropic Gaussian measure
`stdGaussian`: for every $v \in \mathrm{EuclideanSpace}\ \mathbb{R}\ m$,
$$\int \exp\langle v, z\rangle\,d(\mathrm{stdGaussian}\ z) =
  \exp\!\left(\frac{\|v\|_2^2}{2}\right).$$ -/
theorem integral_exp_inner_stdGaussian {m : Type*} [Fintype m] (v : EuclideanSpace ℝ m) :
    Integrable (fun z : EuclideanSpace ℝ m ↦ _root_.Real.exp (inner ℝ v z))
      (stdGaussian (EuclideanSpace ℝ m)) ∧
      ∫ z : EuclideanSpace ℝ m, _root_.Real.exp (inner ℝ v z) ∂(stdGaussian (EuclideanSpace ℝ m)) =
        _root_.Real.exp (‖v‖ ^ 2 / 2) := by
  classical
  let b : OrthonormalBasis m ℝ (EuclideanSpace ℝ m) := EuclideanSpace.basisFun m ℝ
  let μpi : Measure (m → ℝ) := Measure.pi fun _ : m ↦ gaussianReal 0 1
  let T : (m → ℝ) → EuclideanSpace ℝ m := fun y ↦ ∑ i, y i • b i
  have hstd : stdGaussian (EuclideanSpace ℝ m) = μpi.map T :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hindep : iIndepFun (fun (i : m) (y : m → ℝ) ↦ y i) μpi :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  let Y : m → (m → ℝ) → ℝ := fun i y ↦ inner ℝ v (b i) * y i
  have hindY : iIndepFun Y μpi :=
    hindep.comp (fun i u ↦ inner ℝ v (b i) * u) (fun _ ↦ by fun_prop)
  have hY_int : ∀ i ∈ (Finset.univ : Finset m),
      Integrable (fun y : m → ℝ ↦ _root_.Real.exp (1 * Y i y)) μpi := fun i _ ↦ by
    simp only [one_mul, Y]
    have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (inner ℝ v (b i))
    have hj : HasLaw (fun y : m → ℝ ↦ y i) (gaussianReal 0 1) μpi :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have hm_exp : Measurable fun u : ℝ ↦ _root_.Real.exp (inner ℝ v (b i) * u) :=
      _root_.Real.continuous_exp.comp (continuous_const.mul continuous_id) |>.measurable
    exact (integrable_map_measure hm_exp.aestronglyMeasurable hj.aemeasurable).mp
      (by rwa [hj.map_eq])
  have hint_pi : Integrable (fun y : m → ℝ ↦ _root_.Real.exp (∑ i, Y i y)) μpi := by
    have h := hindY.integrable_exp_mul_sum (t := 1) (fun i ↦ by fun_prop) hY_int
    simpa only [one_mul, Finset.sum_apply] using h
  have hmgf_pi : ∫ y : m →
    ℝ, _root_.Real.exp (∑ i, Y i y) ∂μpi = _root_.Real.exp (‖v‖ ^ 2 / 2) := by
    have h1 : (∫ y : m → ℝ, _root_.Real.exp (∑ i, Y i y) ∂μpi) = mgf (∑ i, Y i) μpi 1 := by
      simp [mgf, Finset.sum_apply]
    rw [h1, hindY.mgf_sum (fun i ↦ by fun_prop) Finset.univ]
    have hterm : ∀ i : m, mgf (Y i) μpi 1 = _root_.Real.exp (inner ℝ v (b i) ^ 2 / 2) := fun i ↦ by
      have hj : HasLaw (fun y : m → ℝ ↦ y i) (gaussianReal 0 1) μpi :=
        ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
      have hm := mgf_gaussianReal hj (inner ℝ v (b i))
      simpa only [mgf, one_mul, Y, zero_mul, NNReal.coe_one, one_mul, zero_add] using hm
    simp_rw [hterm, ← _root_.Real.exp_sum, ← Finset.sum_div]
    congr 2
    refine (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]).trans ?_
    simpa only [_root_.Real.norm_eq_abs, sq_abs] using b.sum_sq_inner_right v
  have hT_meas : Measurable T := by fun_prop
  have hg_meas : Measurable fun z : EuclideanSpace ℝ m ↦ _root_.Real.exp (inner ℝ v z) :=
    (_root_.Real.continuous_exp.comp (continuous_const.inner continuous_id)).measurable
  have hcomp : (fun z : EuclideanSpace ℝ m ↦ _root_.Real.exp (inner ℝ v z)) ∘ T =
      fun y : m → ℝ ↦ _root_.Real.exp (∑ i, Y i y) := by
    ext y; simp only [Function.comp_apply, T, inner_sum, real_inner_smul_right, Y, mul_comm (y _)]
  rw [hstd]
  refine ⟨(integrable_map_measure hg_meas.aestronglyMeasurable hT_meas.aemeasurable).mpr
      (by rwa [hcomp]), ?_⟩
  rw [integral_map hT_meas.aemeasurable hg_meas.aestronglyMeasurable]
  exact (integral_congr_ae (.of_forall fun y ↦ congrFun hcomp y)).trans hmgf_pi

/-- Every isotropic centered Gaussian random vector `HasLaw X (stdGaussian (EuclideanSpace ℝ n)) P`
is $1$-subgaussian around $0$. -/
theorem HasSubgaussianVectorMGF.of_hasLaw_stdGaussian {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ n)) P) :
    HasSubgaussianVectorMGF X 0 1 P := by
  rw [hasSubgaussianVectorMGF_iff]
  refine ⟨zero_le_one, fun α ↦ ?_⟩
  obtain ⟨hint, heq⟩ := integral_exp_inner_stdGaussian α
  have hg_meas : Measurable fun z : EuclideanSpace ℝ n ↦ _root_.Real.exp (inner ℝ α z) :=
    (_root_.Real.continuous_exp.comp (continuous_const.inner continuous_id)).measurable
  have hintP : Integrable (fun ω ↦ _root_.Real.exp (inner ℝ α (X ω - 0))) P := by
    simp only [sub_zero]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hX.aemeasurable).mp
      (by rwa [hX.map_eq])
  refine ⟨hintP, ?_⟩
  simp only [sub_zero, one_pow, mul_one]
  rw [← heq, ← hX.map_eq, integral_map hX.aemeasurable hg_meas.aestronglyMeasurable]

/-- **`[Nontrivial]` Positive and Negative Witnesses for `HasSubgaussianVectorMGF`**: on
`EuclideanSpace ℝ (Fin 2)`, the isotropic Gaussian measure satisfies
`HasSubgaussianVectorMGF id 0 1`, whereas a random vector with a unit-scale Laplace coordinate
fails `HasSubgaussianVectorMGF` for every $\sigma \in \mathbb{R}$. -/
theorem exists_hasSubgaussianVectorMGF_and_not_hasSubgaussianVectorMGF :
    (HasSubgaussianVectorMGF (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 1
        (stdGaussian (EuclideanSpace ℝ (Fin 2)))) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (X : Ω → EuclideanSpace ℝ (Fin 2)),
        ∀ σ : ℝ, ¬ HasSubgaussianVectorMGF X 0 σ P := by
  refine ⟨HasSubgaussianVectorMGF.of_hasLaw_stdGaussian ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  obtain ⟨Ω, mΩ, hNontriv, P, Y, hP, _, hnot⟩ :=
    exists_nontrivial_hasTwoSidedSubGammaMGF_and_not_hasSubgaussianMGF
  let X : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ EuclideanSpace.single 0 (Y ω)
  refine ⟨Ω, mΩ, hNontriv, P, hP, X, fun σ hsg ↦ ?_⟩
  have h0 := hsg.hasSubgaussianMGF_inner (EuclideanSpace.single 0 1)
  apply hnot ⟨‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 * σ ^ 2, by positivity⟩
  refine h0.congr (.of_forall fun ω ↦ ?_)
  simp [X, EuclideanSpace.inner_single_left]

end SubgaussianVectors

/-! ### 2. Auxiliary Gaussian decoupling and quadratic MGF bounds -/

section QuadraticMGFBounds

private theorem continuous_toLp_mulVec {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) :
    Continuous fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  change Continuous fun x : EuclideanSpace ℝ n ↦ ∑ j : n, A i j * x.ofLp j
  have hsum : ∀ s : Finset n,
      Continuous fun x : EuclideanSpace ℝ n ↦ ∑ j ∈ s, A i j * x.ofLp j := fun s ↦ by
    classical
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      have hterm : Continuous fun x : EuclideanSpace ℝ n ↦ A i a * x.ofLp a :=
        continuous_const.mul (PiLp.continuous_apply 2 _ a)
      have hadd : Continuous fun x : EuclideanSpace ℝ n ↦
          A i a * x.ofLp a + ∑ j ∈ s, A i j * x.ofLp j :=
        continuous_add.comp (hterm.prodMk ih)
      simpa only [Finset.sum_cons ha] using hadd
  exact hsum Finset.univ

/-- **Bilinear Gaussian Decoupling Lower Bound**: if $Z \sim \mathcal{N}(0, I_m)$ is independent of
$X$ and $\exp(\lambda \langle Z, A X\rangle)$ is $P$-integrable, then for all
$\varepsilon \in \mathbb{R}$,
$$\exp\!\left(\frac{\lambda^2 \varepsilon}{2}\right)
  \mathbb{P}\!\left[\|A X\|_2^2 > \varepsilon\right]
  \le \mathbb{E}\!\left[\exp(\lambda \langle Z, A X\rangle)\right].$$ -/
theorem IndepFun.exp_mul_measureReal_quadForm_gt_le_bilinear_mgf {Ω m n : Type*}
    [MeasurableSpace Ω] [Fintype m] [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ n} {Z : Ω → EuclideanSpace ℝ m} (hX_meas : AEMeasurable X P)
    (hXZ : IndepFun X Z P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ m)) P)
    (A : Matrix m n ℝ) (lam ε : ℝ)
    (hint : Integrable
      (fun ω ↦ _root_.Real.exp (lam * inner ℝ (Z ω) (WithLp.toLp 2 (A *ᵥ (X ω).ofLp)))) P) :
    _root_.Real.exp (lam ^ 2 * ε / 2) *
        P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 > ε} ≤
      ∫ ω, _root_.Real.exp (lam * inner ℝ (Z ω) (WithLp.toLp 2 (A *ᵥ (X ω).ofLp))) ∂P := by
  let γm := stdGaussian (EuclideanSpace ℝ m)
  let hmap := hXZ.map_prod_eq_prod_map_map hX_meas hZ.aemeasurable
  let f : EuclideanSpace ℝ n × EuclideanSpace ℝ m → ℝ := fun p ↦
    _root_.Real.exp (lam * inner ℝ p.2 (WithLp.toLp 2 (A *ᵥ p.1.ofLp)))
  have hf_meas : Measurable f := by
    have hc1 : Continuous fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ p.2 := continuous_snd
    have hc2 : Continuous fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        WithLp.toLp 2 (A *ᵥ p.1.ofLp) := (continuous_toLp_mulVec A).comp continuous_fst
    exact (_root_.Real.continuous_exp.comp (continuous_const.mul (hc1.inner hc2))).measurable
  have hprod_int : Integrable f ((P.map X).prod γm) := by
    dsimp only [γm]
    rw [← hZ.map_eq, ← hmap]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable
      (hX_meas.prodMk hZ.aemeasurable)).mpr hint
  have hint_eq : ∫ ω, _root_.Real.exp (lam * inner ℝ (Z ω) (WithLp.toLp 2 (A *ᵥ (X ω).ofLp))) ∂P =
      ∫ x, _root_.Real.exp (lam ^ 2 * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 / 2) ∂(P.map X) := by
    have h1 : ∫ ω, f (X ω, Z ω) ∂P = ∫ p, f p ∂((P.map X).prod γm) := by
      dsimp only [γm]
      rw [← hZ.map_eq, ← hmap, integral_map (hX_meas.prodMk hZ.aemeasurable)
        hf_meas.aestronglyMeasurable]
    rw [h1, integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hinner : ∀ z : EuclideanSpace ℝ m,
        lam * inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
          inner ℝ (lam • WithLp.toLp 2 (A *ᵥ x.ofLp)) z := fun z ↦ by
      rw [real_inner_smul_left, real_inner_comm]
    simp_rw [f, hinner]
    rw [(integral_exp_inner_stdGaussian (lam • WithLp.toLp 2 (A *ᵥ x.ofLp))).2,
      norm_smul, _root_.Real.norm_eq_abs, mul_pow, sq_abs]
  have hX_int : Integrable (fun x : EuclideanSpace ℝ n ↦
      _root_.Real.exp (lam ^ 2 * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 / 2)) (P.map X) := by
    have hi := hprod_int.integral_prod_left
    refine hi.congr (.of_forall fun x ↦ ?_)
    have hinner : ∀ z : EuclideanSpace ℝ m,
        lam * inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
          inner ℝ (lam • WithLp.toLp 2 (A *ᵥ x.ofLp)) z := fun z ↦ by
      rw [real_inner_smul_left, real_inner_comm]
    simp_rw [f, hinner]
    rw [(integral_exp_inner_stdGaussian (lam • WithLp.toLp 2 (A *ᵥ x.ofLp))).2,
      norm_smul, _root_.Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hint_eq]
  let E : Set (EuclideanSpace ℝ n) := {x | ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 > ε}
  have hE_meas : MeasurableSet E := by
    have hm : Continuous fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp) := by continuity
    exact measurableSet_lt measurable_const (hm.norm.pow 2).measurable
  have hprob : P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 > ε} = (P.map X).real E := by
    simp only [measureReal_def]
    rw [Measure.map_apply_of_aemeasurable hX_meas hE_meas]
    rfl
  rw [hprob]
  have hind_le : ∀ x : EuclideanSpace ℝ n,
      E.indicator (fun _ ↦ _root_.Real.exp (lam ^ 2 * ε / 2)) x ≤
        _root_.Real.exp (lam ^ 2 * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 / 2) := fun x ↦ by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact _root_.Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_lt hx) (sq_nonneg lam)) zero_le_two)
    · rw [Set.indicator_of_notMem hx]
      exact (_root_.Real.exp_pos _).le
  have hle := integral_mono ((integrable_const _).indicator hE_meas) hX_int hind_le
  rwa [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle

/-- **Bilinear Gaussian Decoupling Upper Bound**: if $X$ satisfies `HasSubgaussianVectorMGF X μ σ P`
and $Z \sim \mathcal{N}(0, I_m)$ is independent of $X$, then for any $\lambda \in \mathbb{R}$ with
$\lambda^2 \sigma^2 \|A^{\mathsf{T}} A\| < 1$,
$$\mathbb{E}\!\left[\exp(\lambda \langle Z, A X\rangle)\right]
  \le \mathbb{E}\!\left[\exp\!\left(\frac{\lambda^2 \sigma^2}{2} \|A^{\mathsf{T}} Z\|_2^2
    + \lambda \langle A \mu, Z\rangle\right)\right].$$ -/
theorem IndepFun.bilinear_mgf_le_stdGaussian_quad_linear {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ}
    (hX : HasSubgaussianVectorMGF X μ σ P) {Z : Ω → EuclideanSpace ℝ m}
    (hXZ : IndepFun X Z P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ m)) P)
    (A : Matrix m n ℝ) {lam : ℝ} (hlam : lam ^ 2 * σ ^ 2 * ‖Aᵀ * A‖ < 1) :
    Integrable (fun ω ↦ _root_.Real.exp (lam * inner ℝ (Z ω) (WithLp.toLp 2 (A *ᵥ (X ω).ofLp)))) P ∧
      ∫ ω, _root_.Real.exp (lam * inner ℝ (Z ω) (WithLp.toLp 2 (A *ᵥ (X ω).ofLp))) ∂P ≤
        ∫ ω, _root_.Real.exp (lam ^ 2 * σ ^ 2 / 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ (Z ω).ofLp)‖ ^ 2 +
            lam * inner ℝ (WithLp.toLp 2 (A *ᵥ μ.ofLp)) (Z ω)) ∂P := by
  let γm := stdGaussian (EuclideanSpace ℝ m)
  have hX_meas : AEMeasurable X P := hX.aemeasurable
  have hmap := hXZ.map_prod_eq_prod_map_map hX_meas hZ.aemeasurable
  let f : EuclideanSpace ℝ n × EuclideanSpace ℝ m → ℝ := fun p ↦
    _root_.Real.exp (lam * inner ℝ p.2 (WithLp.toLp 2 (A *ᵥ p.1.ofLp)))
  have hf_meas : Measurable f := by
    have hc1 : Continuous fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ p.2 := continuous_snd
    have hc2 : Continuous fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        WithLp.toLp 2 (A *ᵥ p.1.ofLp) := (continuous_toLp_mulVec A).comp continuous_fst
    exact (_root_.Real.continuous_exp.comp (continuous_const.mul (hc1.inner hc2))).measurable
  have hinner_adj : ∀ (x : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ m),
      lam * inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
        inner ℝ (lam • WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)) (x - μ) +
          inner ℝ (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z := fun x z ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change lam * ((A *ᵥ x.ofLp) ⬝ᵥ z.ofLp) =
      (x.ofLp - μ.ofLp) ⬝ᵥ (lam • (Aᵀ *ᵥ z.ofLp)) + z.ofLp ⬝ᵥ (lam • (A *ᵥ μ.ofLp))
    have h1 : (A *ᵥ x.ofLp) ⬝ᵥ z.ofLp = x.ofLp ⬝ᵥ (Aᵀ *ᵥ z.ofLp) := by
      rw [dotProduct_comm, _root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose,
        dotProduct_comm]
    have h2 : (A *ᵥ μ.ofLp) ⬝ᵥ z.ofLp = μ.ofLp ⬝ᵥ (Aᵀ *ᵥ z.ofLp) := by
      rw [dotProduct_comm, _root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose,
        dotProduct_comm]
    rw [dotProduct_smul, sub_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm z.ofLp, h1, h2]
    ring
  obtain ⟨hub_int, _⟩ := integral_exp_quad_add_linear_stdGaussian_le A
    (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) (γ := lam ^ 2 * σ ^ 2 / 2) (by positivity)
    (by linarith)
  have htonelli : ∫⁻ p, ENNReal.ofReal (f p) ∂((P.map X).prod γm) < ⊤ := by
    rw [lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable]
    have hle_z : ∀ z : EuclideanSpace ℝ m,
        ∫⁻ x, ENNReal.ofReal (f (x, z)) ∂(P.map X) ≤
          ENNReal.ofReal (_root_.Real.exp (lam ^ 2 * σ ^ 2 / 2 *
            ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 +
            inner ℝ (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z)) := fun z ↦ by
      let α : EuclideanSpace ℝ n := lam • WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)
      let c : ℝ := inner ℝ (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z
      have hfx : ∀ x : EuclideanSpace ℝ n,
          f (x, z) = _root_.Real.exp (inner ℝ α (x - μ)) * _root_.Real.exp c := fun x ↦ by
        simp only [f, hinner_adj x z, _root_.Real.exp_add, α, c]
      have hg_meas : Measurable fun x : EuclideanSpace ℝ n ↦
          _root_.Real.exp (inner ℝ α (x - μ)) * _root_.Real.exp c :=
        ((_root_.Real.continuous_exp.comp
          (continuous_const.inner (continuous_id.sub continuous_const))).mul
          continuous_const).measurable
      rw [show (fun x ↦ ENNReal.ofReal (f (x, z))) =
          fun x ↦ ENNReal.ofReal (_root_.Real.exp (inner ℝ α (x - μ)) * _root_.Real.exp c) by
        ext x; rw [hfx],
        lintegral_map' hg_meas.ennreal_ofReal.aemeasurable hX_meas]
      have hint_α := (((hasSubgaussianVectorMGF_iff.mp hX).2 α).1).mul_const (_root_.Real.exp c)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_α
        (.of_forall fun _ ↦ mul_nonneg (_root_.Real.exp_pos _).le (_root_.Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_mul_const]
      refine (mul_le_mul_of_nonneg_right ((hasSubgaussianVectorMGF_iff.mp hX).2 α).2
        (_root_.Real.exp_pos _).le).trans_eq ?_
      rw [← _root_.Real.exp_add]
      congr 1
      simp only [α, norm_smul, _root_.Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    refine lt_of_le_of_lt (lintegral_mono hle_z) ?_
    dsimp only [γm]
    rw [← ofReal_integral_eq_lintegral_ofReal hub_int
      (.of_forall fun _ ↦ (_root_.Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hprod_int : Integrable f ((P.map X).prod γm) :=
    ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (_root_.Real.exp_pos _).le)).mpr htonelli⟩
  have hint_P : Integrable (fun ω ↦ f (X ω, Z ω)) P := by
    refine (integrable_map_measure hf_meas.aestronglyMeasurable
      (hX_meas.prodMk hZ.aemeasurable)).mp ?_
    rwa [hmap, hZ.map_eq]
  refine ⟨hint_P, ?_⟩
  have h1 : ∫ ω, f (X ω, Z ω) ∂P = ∫ p, f p ∂((P.map X).prod γm) := by
    dsimp only [γm]
    rw [← hZ.map_eq, ← hmap, integral_map (hX_meas.prodMk hZ.aemeasurable)
      hf_meas.aestronglyMeasurable]
  rw [h1, integral_prod_symm _ hprod_int]
  have h2 : ∫ z, (∫ x, f (x, z) ∂(P.map X)) ∂γm ≤
      ∫ z, _root_.Real.exp (lam ^ 2 * σ ^ 2 / 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 +
        inner ℝ (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z) ∂γm := by
    refine integral_mono hprod_int.integral_prod_right hub_int fun z ↦ ?_
    let α : EuclideanSpace ℝ n := lam • WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)
    let c : ℝ := inner ℝ (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z
    have hg_meas : Measurable fun x : EuclideanSpace ℝ n ↦ f (x, z) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    rw [integral_map hX_meas hg_meas.aestronglyMeasurable]
    have hfx : (fun ω ↦ f (X ω, z)) =
        fun ω ↦ _root_.Real.exp (inner ℝ α (X ω - μ)) * _root_.Real.exp c := by
      ext ω; simp only [f, hinner_adj (X ω) z, _root_.Real.exp_add, α, c]
    rw [hfx, integral_mul_const]
    refine (mul_le_mul_of_nonneg_right ((hasSubgaussianVectorMGF_iff.mp hX).2 α).2
      (_root_.Real.exp_pos _).le).trans_eq ?_
    rw [← _root_.Real.exp_add]; congr 1
    simp only [α, norm_smul, _root_.Real.norm_eq_abs, mul_pow, sq_abs]; ring
  refine h2.trans_eq ?_
  have hrhs_meas : Measurable fun z : EuclideanSpace ℝ m ↦
      _root_.Real.exp (lam ^ 2 * σ ^ 2 / 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 +
        inner ℝ (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z) := by
    have hm1 : Continuous fun z : EuclideanSpace ℝ m ↦ WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp) :=
      continuous_toLp_mulVec Aᵀ
    have hm2 : Continuous fun z : EuclideanSpace ℝ m ↦
        inner ℝ (lam • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z := continuous_const.inner continuous_id
    exact (_root_.Real.continuous_exp.comp
      ((continuous_const.mul (hm1.norm.pow 2)).add hm2)).measurable
  dsimp only [γm]
  rw [← hZ.map_eq, integral_map hZ.aemeasurable hrhs_meas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  simp only [real_inner_smul_left]

/-- **Quadratic Form Exponential Moment Bound via Isotropic Gaussian**: if $X$ satisfies
`HasSubgaussianVectorMGF X μ σ P`, then for any matrix $A \in \mathbb{R}^{m \times n}$ and any
$\eta \ge 0$ with $2 \sigma^2 \|A^{\mathsf{T}} A\| \eta < 1$, $\exp(\eta \|A X\|_2^2)$ is
$P$-integrable and
$$\mathbb{E}\!\left[\exp(\eta \|A X\|_2^2)\right]
  \le \int \exp\!\left(\sigma^2 \|A^{\mathsf{T}} z\|_2^2 \eta
    + \langle A \mu, z\rangle \sqrt{2 \eta}\right)\,d(\mathrm{stdGaussian}\ z).$$ -/
theorem HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le_stdGaussian {Ω m n : Type*}
    [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ}
    (hX : HasSubgaussianVectorMGF X μ σ P) (A : Matrix m n ℝ) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 2 * σ ^ 2 * ‖Aᵀ * A‖ * η < 1) :
    Integrable (fun ω ↦ _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2)) P ∧
      ∫ ω, _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2) ∂P ≤
        ∫ z : EuclideanSpace ℝ m,
          _root_.Real.exp (σ ^ 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 * η +
            inner ℝ (WithLp.toLp 2 (A *ᵥ μ.ofLp)) z * √(2 * η))
          ∂(stdGaussian (EuclideanSpace ℝ m)) := by
  let γm := stdGaussian (EuclideanSpace ℝ m)
  have hX_meas : AEMeasurable X P := hX.aemeasurable
  have hPX_prob : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let Q := (P.map X).prod γm
  let X' : EuclideanSpace ℝ n × EuclideanSpace ℝ m → EuclideanSpace ℝ n := Prod.fst
  let Z' : EuclideanSpace ℝ n × EuclideanSpace ℝ m → EuclideanSpace ℝ m := Prod.snd
  have hX' : HasSubgaussianVectorMGF X' μ σ Q := by
    rw [hasSubgaussianVectorMGF_iff]
    refine ⟨hX.1, fun α ↦ ?_⟩
    have hg_meas : Measurable fun x : EuclideanSpace ℝ n ↦ _root_.Real.exp (inner ℝ α (x - μ)) :=
      (_root_.Real.continuous_exp.comp
        (continuous_const.inner (continuous_id.sub continuous_const))).measurable
    have hint_map : Integrable (fun x : EuclideanSpace ℝ n ↦ _root_.Real.exp (inner ℝ α (x - μ)))
        (P.map X) :=
      (integrable_map_measure hg_meas.aestronglyMeasurable hX_meas).mpr
        ((hasSubgaussianVectorMGF_iff.mp hX).2 α).1
    have hint1 : Integrable (fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        _root_.Real.exp (inner ℝ α (p.1 - μ))) Q :=
      hint_map.comp_fst (ν := γm)
    refine ⟨hint1, ?_⟩
    rw [show Q = (P.map X).prod γm from rfl, integral_prod _ hint1]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_map hX_meas hg_meas.aestronglyMeasurable]
    exact ((hasSubgaussianVectorMGF_iff.mp hX).2 α).2
  have hZ' : HasLaw Z' γm Q :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hXZ' : IndepFun X' Z' Q := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    have hid : (fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦ (X' p, Z' p)) = id := rfl
    rw [hid, Measure.map_id]
    dsimp only [Q, X', Z']
    simp [Measure.map_fst_prod, Measure.map_snd_prod]
  let lam : ℝ := √(2 * η)
  have hlam2 : lam ^ 2 = 2 * η := _root_.Real.sq_sqrt (by positivity)
  have hlam_cond : lam ^ 2 * σ ^ 2 * ‖Aᵀ * A‖ < 1 := by rw [hlam2]; linarith
  obtain ⟨hint_bilin, hle_bilin⟩ :=
    IndepFun.bilinear_mgf_le_stdGaussian_quad_linear hX' hXZ' hZ' A hlam_cond
  have hprod_eq : ∀ x : EuclideanSpace ℝ n,
      ∫ z, _root_.Real.exp (lam * inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp))) ∂γm =
        _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) := fun x ↦ by
    have hinner : ∀ z : EuclideanSpace ℝ m,
        lam * inner ℝ z (WithLp.toLp 2 (A *ᵥ x.ofLp)) =
          inner ℝ (lam • WithLp.toLp 2 (A *ᵥ x.ofLp)) z := fun z ↦ by
      rw [real_inner_smul_left, real_inner_comm]
    simp_rw [hinner]
    dsimp only [γm]
    rw [(integral_exp_inner_stdGaussian (lam • WithLp.toLp 2 (A *ᵥ x.ofLp))).2,
      norm_smul, _root_.Real.norm_eq_abs, mul_pow, sq_abs, hlam2]
    congr 1; ring
  have hq_meas : Measurable fun x : EuclideanSpace ℝ n ↦
      _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) :=
    (_root_.Real.continuous_exp.comp
      (continuous_const.mul ((continuous_toLp_mulVec A).norm.pow 2))).measurable
  have hint_mapX : Integrable (fun x : EuclideanSpace ℝ n ↦
      _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2)) (P.map X) :=
    hint_bilin.integral_prod_left.congr (.of_forall hprod_eq)
  have hint_X :
      Integrable (fun ω ↦ _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2)) P :=
    (integrable_map_measure hq_meas.aestronglyMeasurable hX_meas).mp hint_mapX
  refine ⟨hint_X, ?_⟩
  have hlhs : ∫ ω, _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2) ∂P =
      ∫ p, _root_.Real.exp (lam * inner ℝ (Z' p) (WithLp.toLp 2 (A *ᵥ (X' p).ofLp))) ∂Q := by
    rw [← integral_map hX_meas hq_meas.aestronglyMeasurable,
      show Q = (P.map X).prod γm from rfl, integral_prod _ hint_bilin]
    exact integral_congr_ae (.of_forall fun x ↦ (hprod_eq x).symm)
  rw [hlhs]
  refine hle_bilin.trans_eq ?_
  have hrhs_meas : Measurable fun z : EuclideanSpace ℝ m ↦
      _root_.Real.exp (lam ^ 2 * σ ^ 2 / 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 +
        lam * inner ℝ (WithLp.toLp 2 (A *ᵥ μ.ofLp)) z) :=
    (_root_.Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_toLp_mulVec Aᵀ).norm.pow 2)).add
        (continuous_const.mul (continuous_const.inner continuous_id)))).measurable
  rw [← integral_map hZ'.aemeasurable hrhs_meas.aestronglyMeasurable, hZ'.map_eq]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  congr 1
  rw [hlam2]
  dsimp only [lam]
  ring

/-- **Closed-Form Quadratic Exponential Moment Bound**: if $X$ satisfies
`HasSubgaussianVectorMGF X μ σ P`, then for any $A \in \mathbb{R}^{m \times n}$ and any
$\eta \ge 0$ with $2 \sigma^2 \|A^{\mathsf{T}} A\| \eta < 1$,
$$\mathbb{E}\!\left[\exp(\eta \|A X\|_2^2)\right]
  \le \exp\!\left(\sigma^2 \mathrm{tr}(A^{\mathsf{T}} A) \eta
    + \frac{\sigma^4 \mathrm{tr}((A^{\mathsf{T}} A)^2) \eta^2 + \|A \mu\|_2^2 \eta}
        {1 - 2 \sigma^2 \|A^{\mathsf{T}} A\| \eta}\right).$$ -/
theorem HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ}
    (hX : HasSubgaussianVectorMGF X μ σ P) (A : Matrix m n ℝ) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : 2 * σ ^ 2 * ‖Aᵀ * A‖ * η < 1) :
    Integrable (fun ω ↦ _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2)) P ∧
      ∫ ω, _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2) ∂P ≤
        _root_.Real.exp (σ ^ 2 * (Aᵀ * A).trace * η +
          (σ ^ 4 * ((Aᵀ * A) ^ 2).trace * η ^ 2 +
            ‖WithLp.toLp 2 (A *ᵥ μ.ofLp)‖ ^ 2 * η) /
          (1 - 2 * σ ^ 2 * ‖Aᵀ * A‖ * η)) := by
  obtain ⟨hint, hle1⟩ := hX.integral_exp_mul_quadForm_le_stdGaussian A hη0 hη
  refine ⟨hint, hle1.trans ?_⟩
  obtain ⟨_, hle2⟩ := integral_exp_quad_add_linear_stdGaussian_le A
    (√(2 * η) • WithLp.toLp 2 (A *ᵥ μ.ofLp)) (γ := σ ^ 2 * η) (by positivity)
    (by linarith)
  have hlhs_eq : (∫ z : EuclideanSpace ℝ m,
      _root_.Real.exp (σ ^ 2 * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 * η +
        inner ℝ (WithLp.toLp 2 (A *ᵥ μ.ofLp)) z * √(2 * η))
      ∂(stdGaussian (EuclideanSpace ℝ m))) =
      ∫ z : EuclideanSpace ℝ m,
        _root_.Real.exp ((σ ^ 2 * η) * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 +
          inner ℝ (√(2 * η) • WithLp.toLp 2 (A *ᵥ μ.ofLp)) z)
        ∂(stdGaussian (EuclideanSpace ℝ m)) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    congr 1
    rw [real_inner_smul_left]; ring
  rw [hlhs_eq]
  refine hle2.trans_eq ?_
  congr 1
  simp only [norm_smul, _root_.Real.norm_of_nonneg (_root_.Real.sqrt_nonneg _), mul_pow]
  rw [_root_.Real.sq_sqrt (by positivity)]
  ring

/-- Reciprocal-bound specialization of `HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le`
when $\sigma > 0$, $A \ne 0$, and $0 \le \eta < 1 / (2 \sigma^2 \|A^{\mathsf{T}} A\|)$. -/
theorem HasSubgaussianVectorMGF.integral_exp_mul_quadForm_le_of_lt_inv {Ω m n : Type*}
    [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ}
    (hX : HasSubgaussianVectorMGF X μ σ P) (hσ : 0 < σ) {A : Matrix m n ℝ} (hA : A ≠ 0) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1 / (2 * σ ^ 2 * ‖Aᵀ * A‖)) :
    ∫ ω, _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2) ∂P ≤
      _root_.Real.exp (σ ^ 2 * (Aᵀ * A).trace * η +
        (σ ^ 4 * ((Aᵀ * A) ^ 2).trace * η ^ 2 +
          ‖WithLp.toLp 2 (A *ᵥ μ.ofLp)‖ ^ 2 * η) /
        (1 - 2 * σ ^ 2 * ‖Aᵀ * A‖ * η)) := by
  have hM : 0 < ‖Aᵀ * A‖ := Matrix.opNorm_transpose_mul_self_pos_of_ne_zero hA
  exact (hX.integral_exp_mul_quadForm_le A hη0
    ((lt_div_iff₀' (by positivity : 0 < 2 * σ ^ 2 * ‖Aᵀ * A‖)).mp
      (by simpa only [one_div] using hη))).2

end QuadraticMGFBounds

/-! ### 3. Main positive semidefinite quadratic form tail inequality -/

section MainTailTheorem

/-- Intermediate $\tau$-parametrized sub-Gamma rate tail bound for $\|A X\|_2^2$ in terms of
`_root_.ProbabilityTheory.subGammaRate` ($h_1(u) = 1 + u - \sqrt{1 + 2 u}$): for $A \ne 0$,
$\sigma > 0$, and $\tau \ge 0$,
$$\mathbb{P}\!\left[\|A X\|_2^2 > \sigma^2 (\mathrm{tr}(\Sigma) + \tau)
    + \|A \mu\|_2^2 \sqrt{1 + \frac{2 \|\Sigma\| \tau}{\mathrm{tr}(\Sigma^2)}}\right]
  \le \exp\!\left(-\frac{\mathrm{tr}(\Sigma^2)}{2 \|\Sigma\|^2}
    \,\mathrm{subGammaRate}\!\left(\frac{\|\Sigma\| \tau}{\mathrm{tr}(\Sigma^2)}\right)\right).$$ -/
theorem HasSubgaussianVectorMGF.measureReal_quadForm_gt_le_subGammaRate {Ω m n : Type*}
    [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ}
    (hX : HasSubgaussianVectorMGF X μ σ P) (hσ : 0 < σ) {A : Matrix m n ℝ} (hA : A ≠ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 >
        σ ^ 2 * ((Aᵀ * A).trace + τ) +
          ‖WithLp.toLp 2 (A *ᵥ μ.ofLp)‖ ^ 2 *
            √(1 + 2 * ‖Aᵀ * A‖ * τ / ((Aᵀ * A) ^ 2).trace)} ≤
      _root_.Real.exp (-(((Aᵀ * A) ^ 2).trace / (2 * ‖Aᵀ * A‖ ^ 2) *
        subGammaRate (‖Aᵀ * A‖ * τ / ((Aᵀ * A) ^ 2).trace))) := by
  let S1 : ℝ := (Aᵀ * A).trace
  let S2 : ℝ := ((Aᵀ * A) ^ 2).trace
  let M : ℝ := ‖Aᵀ * A‖
  let N : ℝ := ‖WithLp.toLp 2 (A *ᵥ μ.ofLp)‖ ^ 2
  have hS2 : 0 < S2 := Matrix.trace_transpose_mul_self_sq_pos_of_ne_zero hA
  have hM : 0 < M := Matrix.opNorm_transpose_mul_self_pos_of_ne_zero hA
  let u : ℝ := M * τ / S2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let r : ℝ := √(1 + 2 * u)
  have hr1 : 1 ≤ r := by
    dsimp [r]; rw [_root_.Real.le_sqrt zero_le_one (by positivity)]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hr_sq : r ^ 2 = 1 + 2 * u := _root_.Real.sq_sqrt (by positivity)
  let ε : ℝ := σ ^ 2 * (S1 + τ) + N * r
  let γ : ℝ := (r - 1) / (2 * M * r)
  let η : ℝ := γ / σ ^ 2
  have hγ0 : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hr1) (by positivity)
  have hη0 : 0 ≤ η := div_nonneg hγ0 (sq_nonneg σ)
  have hden : 1 - 2 * σ ^ 2 * M * η = 1 / r := by
    dsimp [η, γ]
    field_simp [hσ.ne', hM.ne', hr_pos.ne']
    ring
  have hη_lt : 2 * σ ^ 2 * M * η < 1 := by
    have : 0 < 1 - 2 * σ ^ 2 * M * η := by rw [hden]; positivity
    linarith
  obtain ⟨hint, hmgf⟩ := hX.integral_exp_mul_quadForm_le A hη0 hη_lt
  let E : Set Ω := {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 > ε}
  have hX_meas : AEMeasurable X P := hX.aemeasurable
  have hQ_meas : AEMeasurable (fun ω ↦ ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2) P := by
    have hc : Continuous fun x : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 :=
      (continuous_toLp_mulVec A).norm.pow 2
    exact hc.measurable.comp_aemeasurable hX_meas
  have hchernoff : _root_.Real.exp (η * ε) * P.real E ≤
      ∫ ω, _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2) ∂P := by
    let p_map := P.map (fun ω ↦ ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2)
    have h1 : P.real E = p_map.real (Ioi ε) := by
      simp only [measureReal_def, p_map]
      rw [Measure.map_apply_of_aemeasurable hQ_meas measurableSet_Ioi]
      rfl
    have hm_exp : Measurable fun q : ℝ ↦ _root_.Real.exp (η * q) :=
      (_root_.Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    have h2 : ∫ ω, _root_.Real.exp (η * ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2) ∂P =
        ∫ q, _root_.Real.exp (η * q) ∂p_map :=
      (integral_map hQ_meas hm_exp.aestronglyMeasurable).symm
    have hp_int : Integrable (fun q : ℝ ↦ _root_.Real.exp (η * q)) p_map :=
      (integrable_map_measure hm_exp.aestronglyMeasurable hQ_meas).mpr hint
    rw [h1, h2]
    have hle := integral_mono
      ((integrable_const (_root_.Real.exp (η * ε))).indicator measurableSet_Ioi)
      hp_int fun q ↦ by
        by_cases hq : q ∈ Ioi ε
        · rw [Set.indicator_of_mem hq]
          exact _root_.Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hq) hη0)
        · rw [Set.indicator_of_notMem hq]; exact (_root_.Real.exp_pos _).le
    rwa [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm] at hle
  have hprob_le : P.real E ≤
      _root_.Real.exp (-η * ε + σ ^ 2 * S1 * η +
        (σ ^ 4 * S2 * η ^ 2 + N * η) / (1 - 2 * σ ^ 2 * M * η)) := by
    have hcomb := hchernoff.trans hmgf
    rw [← le_div_iff₀' (_root_.Real.exp_pos (η * ε)), ← _root_.Real.exp_sub] at hcomb
    refine hcomb.trans_eq ?_
    congr 1; dsimp [S1, S2, M, N]; ring
  have hEqE : {ω : Ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 >
      σ ^ 2 * (S1 + τ) + N * √(1 + 2 * M * τ / S2)} = E := by
    ext ω; dsimp only [E, ε, r, u]; ring_nf
  rw [hEqE]
  refine hprob_le.trans_eq ?_
  congr 1
  rw [hden]
  change -η * ε + σ ^ 2 * S1 * η + (σ ^ 4 * S2 * η ^ 2 + N * η) / (1 / r) =
    -(S2 / (2 * M ^ 2) * subGammaRate u)
  rw [subGammaRate_def]
  have hτ_eq : τ = S2 * (r ^ 2 - 1) / (2 * M) := by
    rw [hr_sq]; dsimp [u]; field_simp [hS2.ne', hM.ne']; ring
  have h1u : 1 + u - √(1 + 2 * u) = (r - 1) ^ 2 / 2 := by
    change 1 + u - r = (r - 1) ^ 2 / 2
    linarith [hr_sq]
  rw [h1u]
  dsimp only [ε, η, γ]
  rw [hτ_eq]
  field_simp [hσ.ne', hM.ne', hS2.ne', hr_pos.ne']
  ring

/-- **Subgaussian Positive Semidefinite Quadratic Form Tail Inequality**: for any matrix
$A \in \mathbb{R}^{m \times n}$ with $\Sigma := A^{\mathsf{T}} A$, any random vector $X$
satisfying `HasSubgaussianVectorMGF X μ σ P`, and any $t \ge 0$,
$$\mathbb{P}\!\Biggl[\|A X\|_2^2 > \sigma^2 \Bigl(\mathrm{tr}(\Sigma)
    + 2\sqrt{\mathrm{tr}(\Sigma^2) t} + 2 \|\Sigma\| t\Bigr)
    + \|A \mu\|_2^2 \biggl(1 + 4\biggl(\frac{\|\Sigma\|^2}{\mathrm{tr}(\Sigma^2)} t\biggr)^{1/2}
      + \frac{4 \|\Sigma\|^2}{\mathrm{tr}(\Sigma^2)} t\biggr)^{1/2}\Biggr] \le e^{-t}.$$ -/
theorem HasSubgaussianVectorMGF.measureReal_quadForm_gt_le {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {σ : ℝ}
    (hX : HasSubgaussianVectorMGF X μ σ P) (A : Matrix m n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 >
        σ ^ 2 * ((Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t) +
          ‖WithLp.toLp 2 (A *ᵥ μ.ofLp)‖ ^ 2 *
            (1 + 4 * (‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t) ^ (1 / 2 : ℝ) +
              4 * ‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t) ^ (1 / 2 : ℝ)} ≤
      _root_.Real.exp (-t) := by
  by_cases hA : A = 0
  · subst hA
    have h00 : (0 : Matrix m n ℝ)ᵀ * (0 : Matrix m n ℝ) = (0 : Matrix n n ℝ) := by simp
    have hv0 : ∀ v : n → ℝ, (0 : Matrix m n ℝ) *ᵥ v = 0 := fun _ ↦ _root_.Matrix.zero_mulVec _
    simp only [h00, hv0]
    simp [_root_.Real.exp_nonneg]
  rcases hX.1.eq_or_lt with rfl | hσ
  · have hae := hX.ae_eq_of_zero
    have h1 : 1 ≤ (1 + 4 * (‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t) ^ (1 / 2 : ℝ) +
        4 * ‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t) ^ (1 / 2 : ℝ) := by
      have hS2 : 0 < ((Aᵀ * A) ^ 2).trace := Matrix.trace_transpose_mul_self_sq_pos_of_ne_zero hA
      rw [← _root_.Real.sqrt_eq_rpow, _root_.Real.le_sqrt zero_le_one (by positivity)]
      have hnn1 : 0 ≤ (‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t) ^ (1 / 2 : ℝ) :=
        _root_.Real.rpow_nonneg (by positivity) _
      have hnn2 : 0 ≤ 4 * ‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t := by positivity
      linarith
    have hsub : {ω : Ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 >
        0 ^ 2 * ((Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t) +
          ‖WithLp.toLp 2 (A *ᵥ μ.ofLp)‖ ^ 2 *
            (1 + 4 * (‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t) ^ (1 / 2 : ℝ) +
              4 * ‖Aᵀ * A‖ ^ 2 / ((Aᵀ * A) ^ 2).trace * t) ^ (1 / 2 : ℝ)} ⊆
        {ω : Ω | X ω ≠ μ} := fun ω hω hEq ↦ by
      simp only [Set.mem_ofPred_eq, hEq, zero_pow two_ne_zero, zero_mul, zero_add] at hω
      nlinarith [sq_nonneg ‖WithLp.toLp 2 (A *ᵥ μ.ofLp)‖]
    have hae' : ∀ᵐ ω ∂P, X ω = μ := hae
    have hzero : P {ω : Ω | X ω ≠ μ} = 0 := by rwa [ae_iff] at hae'
    have hmr : P.real {ω : Ω | X ω ≠ μ} = 0 := by rw [measureReal_def, hzero, ENNReal.toReal_zero]
    exact (measureReal_mono hsub).trans (hmr.trans_le (_root_.Real.exp_pos _).le)
  let S2 : ℝ := ((Aᵀ * A) ^ 2).trace
  let M : ℝ := ‖Aᵀ * A‖
  have hS2 : 0 < S2 := Matrix.trace_transpose_mul_self_sq_pos_of_ne_zero hA
  have hM : 0 < M := Matrix.opNorm_transpose_mul_self_pos_of_ne_zero hA
  let τ : ℝ := 2 * √(S2 * t) + 2 * M * t
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hstep := hX.measureReal_quadForm_gt_le_subGammaRate hσ hA hτ
  have hrad : √(1 + 2 * M * τ / S2) =
      (1 + 4 * (M ^ 2 / S2 * t) ^ (1 / 2 : ℝ) + 4 * M ^ 2 / S2 * t) ^ (1 / 2 : ℝ) := by
    rw [← _root_.Real.sqrt_eq_rpow, ← _root_.Real.sqrt_eq_rpow]
    congr 1
    have hsq_term : 2 * M * (2 * √(S2 * t)) / S2 = 4 * √(M ^ 2 / S2 * t) := by
      have hl : 2 * M * (2 * √(S2 * t)) / S2 = 4 * (M / S2 * √(S2 * t)) := by ring
      rw [hl]
      congr 1
      have hpos : 0 ≤ M / S2 := by positivity
      calc M / S2 * √(S2 * t)
          = √((M / S2) ^ 2) * √(S2 * t) := by rw [_root_.Real.sqrt_sq hpos]
        _ = √((M / S2) ^ 2 * (S2 * t)) := (_root_.Real.sqrt_mul (sq_nonneg _) (S2 * t)).symm
        _ = √(M ^ 2 / S2 * t) := by congr 1; field_simp [hS2.ne']
    dsimp [τ]
    rw [mul_add, add_div, hsq_term]
    field_simp [hS2.ne']
    ring
  have hrate : S2 / (2 * M ^ 2) * subGammaRate (M * τ / S2) = t := by
    let r0 : ℝ := 2 * M ^ 2 / S2 * t
    have hr0 : 0 ≤ r0 := by dsimp [r0]; positivity
    have hu_eq : M * τ / S2 = r0 + √(2 * r0) := by
      dsimp [τ, r0]
      have hsq_r : 2 * M * √(S2 * t) / S2 = √(2 * (2 * M ^ 2 / S2 * t)) := by
        have hpos : 0 ≤ 2 * M / S2 := by positivity
        calc 2 * M * √(S2 * t) / S2
            = (2 * M / S2) * √(S2 * t) := by ring
          _ = √((2 * M / S2) ^ 2) * √(S2 * t) := by rw [_root_.Real.sqrt_sq hpos]
          _ = √((2 * M / S2) ^ 2 * (S2 * t)) := (_root_.Real.sqrt_mul (sq_nonneg _) (S2 * t)).symm
          _ = √(2 * (2 * M ^ 2 / S2 * t)) := by congr 1; field_simp [hS2.ne']
      have hlin_r : M * (2 * √(S2 * t) + 2 * M * t) / S2 =
          2 * M ^ 2 / S2 * t + 2 * M * √(S2 * t) / S2 := by
        field_simp [hS2.ne']; ring
      rw [hlin_r, hsq_r]
    rw [hu_eq, subGammaRate_add_sqrt_two_mul hr0]
    dsimp [r0]
    field_simp [hS2.ne', hM.ne']
  simpa only [S2, M, τ, hrad, hrate, add_assoc] using hstep

/-- **Centered Unit-Variance Specialization**: when $\mu = 0$ and $\sigma = 1$,
`HasSubgaussianVectorMGF.measureReal_quadForm_gt_le` recovers the exact isotropic Gaussian tail
bound
$$\mathbb{P}\!\left[\|A X\|_2^2 > \mathrm{tr}(\Sigma) + 2\sqrt{\mathrm{tr}(\Sigma^2) t}
  + 2 \|\Sigma\| t\right] \le e^{-t}.$$ -/
theorem HasSubgaussianVectorMGF.measureReal_quadForm_gt_le_zero_one {Ω m n : Type*}
    [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ n}
    (hX : HasSubgaussianVectorMGF X 0 1 P) (A : Matrix m n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 >
        (Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t} ≤
      _root_.Real.exp (-t) := by
  simpa using hX.measureReal_quadForm_gt_le A ht

/-- **Bounded / Rademacher Entry Quadratic Form Tail Bound**: if $x_1, \dots, x_n$ are independent
mean-zero random variables taking values in $[-1, 1]$ almost surely (in particular Rademacher
$\pm 1$ random variables), then for every $A \in \mathbb{R}^{m \times n}$ and $t \ge 0$,
$$\mathbb{P}\!\left[\|A x\|_2^2 > \mathrm{tr}(A^{\mathsf{T}} A)
    + 2\sqrt{\mathrm{tr}((A^{\mathsf{T}} A)^2) t} + 2 \|A^{\mathsf{T}} A\| t\right] \le e^{-t}.$$ -/
theorem iIndepFun.measureReal_quadForm_gt_le_of_mem_Icc {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : n → Ω → ℝ} (hindep : iIndepFun x P)
    (hmeas : ∀ j, AEMeasurable (x j) P) (hbdd : ∀ j, ∀ᵐ ω ∂P, x j ω ∈ Icc (-1 : ℝ) 1)
    (hmean : ∀ j, ∫ ω, x j ω ∂P = 0) (A : Matrix m n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ‖WithLp.toLp 2 (A *ᵥ fun j ↦ x j ω)‖ ^ 2 >
        (Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t} ≤
      _root_.Real.exp (-t) := by
  have hx_sg : ∀ j, HasSubgaussianMGF (fun ω ↦ x j ω - 0) ⟨1 ^ 2, sq_nonneg 1⟩ P := fun j ↦ by
    have h0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas j) (hbdd j) (hmean j)
    have hnorm : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = ⟨1 ^ 2, sq_nonneg 1⟩ := by
      ext
      change (‖(1 : ℝ) - (-1)‖ / 2) ^ 2 = 1 ^ 2
      norm_num
    rw [hnorm] at h0
    simpa only [sub_zero] using h0
  have hvec := HasSubgaussianVectorMGF.of_iIndepFun_hasSubgaussianMGF zero_le_one hindep hx_sg
  have hzero : (WithLp.toLp 2 fun _ : n ↦ (0 : ℝ)) = 0 := by ext; simp
  rw [hzero] at hvec
  simpa only [WithLp.ofLp_toLp] using hvec.measureReal_quadForm_gt_le_zero_one A ht

end MainTailTheorem

end PaperLib.ProbabilityTheory
