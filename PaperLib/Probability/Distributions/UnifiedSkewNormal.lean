module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Gaussian CDFs and Unified Skew-Normal Distributions

Cumulative distribution functions of multivariate Gaussian laws on finite Euclidean spaces
`EuclideanSpace ℝ ι`, the real-valued probability density of the unified skew-normal family
$\mathrm{SUN}_{\iota, \kappa}$ (Arellano-Valle and Azzalini 2006), and the exact Schur-complement
and density factorization identities underlying SUN--Probit conjugate Bayesian updating
(Fasano, Durante, and Zanella 2022).

## Main declarations

* `ProbabilityTheory.multivariateGaussianCDF`: real-valued cumulative distribution function
  `(multivariateGaussian μ S).real {y | ∀ i, y i ≤ x i}` on `EuclideanSpace ℝ ι`, with basic
  bounds (`ProbabilityTheory.multivariateGaussianCDF_nonneg`,
  `ProbabilityTheory.multivariateGaussianCDF_le_one`), strict positivity for positive-definite
  covariances (`ProbabilityTheory.multivariateGaussianCDF_pos_of_posDef`), product factorizations
  for isotropic and positive diagonal covariances
  (`ProbabilityTheory.multivariateGaussianCDF_zero_one_eq_prod`,
  `ProbabilityTheory.multivariateGaussianCDF_diagonal_eq_prod`), block-diagonal factorization
  (`ProbabilityTheory.multivariateGaussianCDF_blockDiag_eq_mul`), and diagonal coordinate
  rescaling (`ProbabilityTheory.multivariateGaussianCDF_scale_diagonal`).
* `ProbabilityTheory.unifiedSkewNormalPDFReal`: real-valued density of
  $\mathrm{SUN}_{\iota, \kappa}(\xi, \omega, \bar{\Omega}, \Delta, \gamma, \Gamma)$ on
  `EuclideanSpace ℝ ι`, with nonnegativity (`ProbabilityTheory.unifiedSkewNormalPDFReal_nonneg`),
  strict positivity (`ProbabilityTheory.unifiedSkewNormalPDFReal_pos`), and reduction to the
  multivariate Gaussian density under zero skewness or empty latent index sets
  (`ProbabilityTheory.unifiedSkewNormalPDFReal_zero_skewness`,
  `ProbabilityTheory.unifiedSkewNormalPDFReal_isEmpty_skewness`).
* `ProbabilityTheory.sunPosteriorDelta`, `ProbabilityTheory.sunPosteriorGammaVec`,
  `ProbabilityTheory.sunPosteriorGammaMat`: updated skewness matrix, latent truncation vector,
  and latent correlation/covariance matrix on `κ ⊕ m` under a Probit design matrix `X_bar`.
* `ProbabilityTheory.sunPosteriorGammaMat_sub_schur_eq_fromBlocks`: block-diagonal Schur
  complement identity for the posterior latent matrix.
* `ProbabilityTheory.unifiedSkewNormalPDFReal_mul_multivariateGaussianCDF_one`: exact product
  identity expressing a $\mathrm{SUN}_{\iota, \kappa}$ prior density multiplied by a Probit
  Gaussian CDF likelihood as the marginal normalizing ratio times a
  $\mathrm{SUN}_{\iota, \kappa \oplus m}$ posterior density.
* `ProbabilityTheory.exists_sun_probit_conjugate_witness`,
  `ProbabilityTheory.exists_unifiedSkewNormalPDFReal_ne_gaussianPDFReal`: concrete non-degenerate
  witnesses on `Fin 1`.

## References

* Dafne Zorzetto, Antonio Canale, Fabrizia Mealli, Francesca Dominici, Falco J. Bargagli-Stoffi,
  *Bayesian Nonparametrics for Principal Stratification with Continuous Post-Treatment
  Variables*, arXiv:2405.17669 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### Multivariate Gaussian Cumulative Distribution Function -/

section MultivariateCDF

/-- The cumulative distribution function of the multivariate Gaussian law
`multivariateGaussian μ S` on `EuclideanSpace ℝ ι`, evaluated at `x : EuclideanSpace ℝ ι`. -/
def multivariateGaussianCDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (multivariateGaussian μ S).real {y | ∀ i, y i ≤ x i}

/-- Definitional expansion of `multivariateGaussianCDF`. -/
theorem multivariateGaussianCDF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianCDF μ S =
      fun x ↦ (multivariateGaussian μ S).real {y | ∀ i, y i ≤ x i} := by
  ext x
  simp [multivariateGaussianCDF]

/-- Applied definitional expansion of `multivariateGaussianCDF`. -/
@[simp]
theorem multivariateGaussianCDF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianCDF μ S x = (multivariateGaussian μ S).real {y | ∀ i, y i ≤ x i} := by
  simp [multivariateGaussianCDF]

/-- Every multivariate Gaussian cumulative distribution function is nonnegative. -/
theorem multivariateGaussianCDF_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ multivariateGaussianCDF μ S x :=
  measureReal_nonneg

/-- Every multivariate Gaussian cumulative distribution function is bounded above by `1`. -/
theorem multivariateGaussianCDF_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianCDF μ S x ≤ 1 := by
  rw [multivariateGaussianCDF_apply]
  exact measureReal_le_one

private lemma measurableSet_coord_le {ι : Type*} [Finite ι] (x : EuclideanSpace ℝ ι) :
    MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i, y i ≤ x i} := by
  have heq : {y : EuclideanSpace ℝ ι | ∀ i, y i ≤ x i} = ⋂ i : ι, {y | y i ≤ x i} := by
    ext y
    simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_le (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable measurable_const

private lemma isOpen_coord_lt {ι : Type*} [Finite ι] (x : EuclideanSpace ℝ ι) :
    IsOpen {y : EuclideanSpace ℝ ι | ∀ i, y i < x i} := by
  have heq : {y : EuclideanSpace ℝ ι | ∀ i, y i < x i} = ⋂ i : ι, {y | y i < x i} := by
    ext y
    simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact isOpen_lt (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i) continuous_const

private lemma toEuclideanLin_apply {m n : Type*} (A : Matrix m n ℝ)
    [Fintype n] [DecidableEq n] (x : EuclideanSpace ℝ n) (i : m) :
    A.toEuclideanLin x i = (A *ᵥ x.ofLp) i :=
  rfl

private lemma range_toEuclideanLin_eq_top_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    LinearMap.range (Matrix.toEuclideanLin S) = ⊤ := by
  rw [← LinearMap.ker_eq_bot_iff_range_eq_top, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  have hmul : S *ᵥ y.ofLp = 0 := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hy) i
    simpa [toEuclideanLin_apply] using hi
  have hy0 : y.ofLp = 0 := Matrix.eq_zero_of_mulVec_eq_zero hS.det_pos.ne' hmul
  exact WithLp.ofLp_injective _ hy0

/-- A multivariate Gaussian cumulative distribution function with positive-definite covariance is
strictly positive at every evaluation point. -/
theorem multivariateGaussianCDF_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ x : EuclideanSpace ℝ ι) :
    0 < multivariateGaussianCDF μ S x := by
  rw [multivariateGaussianCDF_apply, measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  let U : Set (EuclideanSpace ℝ ι) := {y | ∀ i, y i < x i}
  have hU_open : IsOpen U := isOpen_coord_lt x
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 fun i ↦ x i - 1, fun i ↦ ?_⟩
    simp
  have hsupp : (multivariateGaussian μ S).support = Set.univ := by
    rw [support_multivariateGaussian hS.posSemidef μ, range_toEuclideanLin_eq_top_of_posDef hS]
    ext y
    simp
  have hU_pos : 0 < multivariateGaussian μ S U := by
    rcases hU_ne with ⟨u, hu⟩
    have hu_supp : u ∈ (multivariateGaussian μ S).support := by simp [hsupp]
    exact (Measure.mem_support_iff_forall u).mp hu_supp U (hU_open.mem_nhds hu)
  have hsub : U ⊆ {y | ∀ i, y i ≤ x i} := fun y hy i ↦ (hy i).le
  exact (hU_pos.trans_le (measure_mono hsub)).ne'

/-- For zero mean and identity covariance, `multivariateGaussianCDF` factors as the product of
standard normal cumulative distribution functions across coordinates. -/
theorem multivariateGaussianCDF_zero_one_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianCDF 0 (1 : Matrix ι ι ℝ) x = ∏ i, cdf (gaussianReal 0 1) (x i) := by
  rw [multivariateGaussianCDF_apply, multivariateGaussian_one_eq_map_pi,
    measureReal_def, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
      (measurableSet_coord_le x)]
  have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹' {y | ∀ i, y i ≤ x i} =
      Set.pi Set.univ fun i ↦ Iic (x i) := by
    ext f
    simp only [mem_preimage, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic,
      forall_true_left]
  rw [hpre, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cdf_eq_real, measureReal_def]
  simp

/-- For a positive diagonal covariance `Matrix.diagonal d`, `multivariateGaussianCDF` factors as
the product of standardized univariate Gaussian cumulative distribution functions. -/
theorem multivariateGaussianCDF_diagonal_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianCDF μ (Matrix.diagonal d) x =
      ∏ i, cdf (gaussianReal 0 1) ((x i - μ i) / √(d i)) := by
  let L : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ √(d i)
  have hcov : L * (1 : Matrix ι ι ℝ) * Lᵀ = Matrix.diagonal d := by
    rw [Matrix.mul_one]
    ext i j
    simp only [L, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hd i).le]
    · simp [hij]
  have hmean : L.toEuclideanLin (0 : EuclideanSpace ℝ ι) + μ = μ := by simp
  have hlaw : (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
      (fun z ↦ L.toEuclideanLin z + μ) = multivariateGaussian μ (Matrix.diagonal d) := by
    have h0 := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      Matrix.PosSemidef.one L μ
    rw [hcov, hmean] at h0
    exact h0
  rw [multivariateGaussianCDF_apply, ← hlaw, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_coord_le x)]
  let x' : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (x i - μ i) / √(d i)
  have hpre : (fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z + μ) ⁻¹' {y | ∀ i, y i ≤ x i} =
      {z : EuclideanSpace ℝ ι | ∀ i, z i ≤ x' i} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, PiLp.add_apply, x']
    refine forall_congr' fun i ↦ ?_
    have hLz : L.toEuclideanLin z i = √(d i) * z i := by
      simp [toEuclideanLin_apply, L, Matrix.mulVec_diagonal]
    have hsq : 0 < √(d i) := Real.sqrt_pos.mpr (hd i)
    rw [hLz, WithLp.ofLp_toLp, le_div_iff₀ hsq]
    constructor <;> intro h <;> linarith
  rw [hpre, ← measureReal_def, ← multivariateGaussianCDF_apply,
    multivariateGaussianCDF_zero_one_eq_prod]

private lemma posSemidef_fromBlocks_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {S₁ : Matrix ι₁ ι₁ ℝ} {S₂ : Matrix ι₂ ι₂ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  classical
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  have hsymm : (Matrix.fromBlocks S₁ 0 0 S₂).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hS₁.isHermitian (by simp) hS₂.isHermitian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr)) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Function.comp_apply,
      Finset.sum_const_zero, add_zero, zero_add]
  rw [hquad]
  exact add_nonneg (hS₁.dotProduct_mulVec_nonneg _) (hS₂.dotProduct_mulVec_nonneg _)

/-- A block-diagonal multivariate Gaussian cumulative distribution function factors into the
product of the two block cumulative distribution functions. -/
theorem multivariateGaussianCDF_blockDiag_eq_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    {S₁ : Matrix ι₁ ι₁ ℝ} {S₂ : Matrix ι₂ ι₂ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (x₁ : EuclideanSpace ℝ ι₁) (x₂ : EuclideanSpace ℝ ι₂) :
    multivariateGaussianCDF (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
        (Matrix.fromBlocks S₁ 0 0 S₂) (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      multivariateGaussianCDF μ₁ S₁ x₁ * multivariateGaussianCDF μ₂ S₂ x₂ := by
  let m := EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)
  let S := Matrix.fromBlocks S₁ 0 0 S₂
  have hS : S.PosSemidef := posSemidef_fromBlocks_zero hS₁ hS₂
  let π₁ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → EuclideanSpace ℝ ι₁ :=
    fun y ↦ (EuclideanSpace.sumEquivProd y).1
  let π₂ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → EuclideanSpace ℝ ι₂ :=
    fun y ↦ (EuclideanSpace.sumEquivProd y).2
  have hind : IndepFun π₁ π₂ (multivariateGaussian m S) :=
    (indepFun_sumEquivProd_multivariateGaussian_iff m hS).mpr (by ext i j; simp [S])
  have hmap₁ : (multivariateGaussian m S).map π₁ = multivariateGaussian μ₁ S₁ := by
    have hπ₁ : π₁ = fun y : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ WithLp.toLp 2 fun i ↦ y (Sum.inl i) := by
      ext y i
      rfl
    rw [hπ₁, map_comp_multivariateGaussian m hS Sum.inl]
    rfl
  have hmap₂ : (multivariateGaussian m S).map π₂ = multivariateGaussian μ₂ S₂ := by
    have hπ₂ : π₂ = fun y : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ WithLp.toLp 2 fun j ↦ y (Sum.inr j) := by
      ext y j
      rfl
    rw [hπ₂, map_comp_multivariateGaussian m hS Sum.inr]
    rfl
  let A₁ : Set (EuclideanSpace ℝ ι₁) := {y₁ | ∀ i, y₁ i ≤ x₁ i}
  let A₂ : Set (EuclideanSpace ℝ ι₂) := {y₂ | ∀ j, y₂ j ≤ x₂ j}
  have hinter : {y : EuclideanSpace ℝ (ι₁ ⊕ ι₂) |
      ∀ k, y k ≤ EuclideanSpace.sumEquivProd.symm (x₁, x₂) k} = π₁ ⁻¹' A₁ ∩ π₂ ⁻¹' A₂ := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, A₁, A₂, Sum.forall]
    rfl
  rw [multivariateGaussianCDF_apply, hinter, measureReal_def,
    hind.measure_inter_preimage_eq_mul A₁ A₂ (measurableSet_coord_le x₁)
      (measurableSet_coord_le x₂),
    ENNReal.toReal_mul,
    ← Measure.map_apply (by fun_prop) (measurableSet_coord_le x₁),
    ← Measure.map_apply (by fun_prop) (measurableSet_coord_le x₂),
    hmap₁, hmap₂, ← measureReal_def, ← measureReal_def,
    ← multivariateGaussianCDF_apply, ← multivariateGaussianCDF_apply]

/-- Rescaling all coordinates of a centered standard multivariate Gaussian cumulative distribution
function by positive diagonal factors `d i` leaves its value unchanged. -/
theorem multivariateGaussianCDF_scale_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    multivariateGaussianCDF 0 (Matrix.diagonal fun i ↦ (d i)⁻¹ ^ 2)
        (WithLp.toLp 2 fun i ↦ (d i)⁻¹ * z i) =
      multivariateGaussianCDF 0 (1 : Matrix ι ι ℝ) (WithLp.toLp 2 z) := by
  have hd_sq : ∀ i, 0 < (d i)⁻¹ ^ 2 := fun i ↦ sq_pos_of_pos (inv_pos.mpr (hd i))
  rw [multivariateGaussianCDF_diagonal_eq_prod 0 hd_sq, multivariateGaussianCDF_zero_one_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hinv_nonneg : 0 ≤ (d i)⁻¹ := inv_nonneg.mpr (hd i).le
  simp only [PiLp.zero_apply, sub_zero]
  rw [Real.sqrt_sq hinv_nonneg, div_eq_mul_inv, inv_inv, mul_comm ((d i)⁻¹ * z i), ← mul_assoc,
    mul_inv_cancel₀ (hd i).ne', one_mul]

end MultivariateCDF

/-! ### Unified Skew-Normal ($\mathrm{SUN}_{\iota, \kappa}$) Probability Density -/

section UnifiedSkewNormalDensity

/-- The real-valued probability density of the unified skew-normal distribution
$\mathrm{SUN}_{\iota, \kappa}(\xi, \omega, \bar{\Omega}, \Delta, \gamma, \Gamma)$ on
`EuclideanSpace ℝ ι` (Arellano-Valle and Azzalini 2006). -/
def unifiedSkewNormalPDFReal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ)
    (z : EuclideanSpace ℝ ι) : ℝ :=
  multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z *
    (multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
      (γ + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ)) /
     multivariateGaussianCDF 0 Γ γ)

/-- Definitional expansion of `unifiedSkewNormalPDFReal`. -/
theorem unifiedSkewNormalPDFReal_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ) :
    unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ = fun z ↦
      multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z *
        (multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
          (γ + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ)) /
         multivariateGaussianCDF 0 Γ γ) := by
  ext z
  simp [unifiedSkewNormalPDFReal]

/-- Applied definitional expansion of `unifiedSkewNormalPDFReal`. -/
@[simp]
theorem unifiedSkewNormalPDFReal_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ)
    (z : EuclideanSpace ℝ ι) :
    unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ z =
      multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z *
        (multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
          (γ + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ)) /
         multivariateGaussianCDF 0 Γ γ) := by
  simp [unifiedSkewNormalPDFReal]

/-- The unified skew-normal density is everywhere nonnegative. -/
theorem unifiedSkewNormalPDFReal_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ)
    (z : EuclideanSpace ℝ ι) :
    0 ≤ unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ z := by
  rw [unifiedSkewNormalPDFReal_apply]
  exact mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
    (div_nonneg (multivariateGaussianCDF_nonneg _ _ _) (multivariateGaussianCDF_nonneg _ _ _))

/-- When the scale covariance `Ω = diag(ω) * Ω_bar * diag(ω)`, latent covariance `Γ`, and
Schur complement `Γ - Δᵀ * Ω_bar⁻¹ * Δ` are positive definite, the unified skew-normal density
is strictly positive everywhere. -/
theorem unifiedSkewNormalPDFReal_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ)
    (hΩ : (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω).PosDef)
    (hΓ : Γ.PosDef) (hSchur : (Γ - Δᵀ * Ω_bar⁻¹ * Δ).PosDef)
    (z : EuclideanSpace ℝ ι) :
    0 < unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ z := by
  rw [unifiedSkewNormalPDFReal_apply]
  have hpdf := multivariateGaussianPDFReal_pos hΩ.det_pos ξ z
  have hnum := multivariateGaussianCDF_pos_of_posDef hSchur 0
    (γ + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ))
  have hden := multivariateGaussianCDF_pos_of_posDef hΓ 0 γ
  positivity

/-- When the skewness matrix `Δ` vanishes and `Γ` is positive definite, the unified skew-normal
density reduces to the multivariate Gaussian density with mean `ξ` and covariance
`diag(ω) * Ω_bar * diag(ω)`. -/
theorem unifiedSkewNormalPDFReal_zero_skewness {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ κ) {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosDef)
    (z : EuclideanSpace ℝ ι) :
    unifiedSkewNormalPDFReal ξ ω Ω_bar 0 γ Γ z =
      multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z := by
  rw [unifiedSkewNormalPDFReal_apply]
  have hden : multivariateGaussianCDF 0 Γ γ ≠ 0 :=
    (multivariateGaussianCDF_pos_of_posDef hΓ 0 γ).ne'
  simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, map_zero, LinearMap.zero_apply,
    add_zero]
  rw [div_self hden, mul_one]

/-- When the latent index set `κ` is empty, the unified skew-normal density reduces to the
multivariate Gaussian density with mean `ξ` and covariance `diag(ω) * Ω_bar * diag(ω)`. -/
theorem unifiedSkewNormalPDFReal_isEmpty_skewness {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (ξ : EuclideanSpace ℝ ι) (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ)
    (z : EuclideanSpace ℝ ι) :
    unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ z =
      multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z := by
  have hcdf_one : ∀ (S : Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ),
      multivariateGaussianCDF 0 S y = 1 := fun S y ↦ by
    have huniv : {w : EuclideanSpace ℝ κ | ∀ j, w j ≤ y j} = Set.univ := by
      ext w
      simp
    rw [multivariateGaussianCDF_apply, huniv, measureReal_def]
    simp
  rw [unifiedSkewNormalPDFReal_apply, hcdf_one, hcdf_one, div_one, mul_one]

end UnifiedSkewNormalDensity

/-! ### Exact SUN--Probit Conjugate Posterior Density Factorization -/

section SUNProbitConjugacy

/-- Updated skewness matrix on `κ ⊕ m` for SUN--Probit conjugate updating with design matrix
`X_bar : Matrix m ι ℝ` and positive normalization scales `d : m → ℝ`. -/
def sunPosteriorDelta {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) : Matrix ι (κ ⊕ m) ℝ :=
  Matrix.fromCols Δ (Ω_bar * Matrix.diagonal ω * X_barᵀ * Matrix.diagonal fun j ↦ (d j)⁻¹)

/-- Definitional expansion of `sunPosteriorDelta`. -/
theorem sunPosteriorDelta_def {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) :
    sunPosteriorDelta ω Ω_bar Δ X_bar d =
      Matrix.fromCols Δ (Ω_bar * Matrix.diagonal ω * X_barᵀ * Matrix.diagonal fun j ↦ (d j)⁻¹) := by
  ext i a
  simp [sunPosteriorDelta]

/-- Left block entry of `sunPosteriorDelta`. -/
@[simp]
theorem sunPosteriorDelta_apply_inl {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (i : ι) (k : κ) :
    sunPosteriorDelta ω Ω_bar Δ X_bar d i (Sum.inl k) = Δ i k := by
  simp [sunPosteriorDelta]

/-- Right block entry of `sunPosteriorDelta`. -/
@[simp]
theorem sunPosteriorDelta_apply_inr {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (i : ι) (j : m) :
    sunPosteriorDelta ω Ω_bar Δ X_bar d i (Sum.inr j) =
      (Ω_bar * Matrix.diagonal ω * X_barᵀ * Matrix.diagonal fun j ↦ (d j)⁻¹) i j := by
  simp [sunPosteriorDelta]

/-- Updated latent truncation vector on `κ ⊕ m` for SUN--Probit conjugate updating. -/
def sunPosteriorGammaVec {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype m] [DecidableEq m]
    (ξ : EuclideanSpace ℝ ι) (γ : EuclideanSpace ℝ κ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) : EuclideanSpace ℝ (κ ⊕ m) :=
  EuclideanSpace.sumEquivProd.symm
    (γ, (Matrix.diagonal (fun j ↦ (d j)⁻¹) * X_bar).toEuclideanLin ξ)

/-- Definitional expansion of `sunPosteriorGammaVec`. -/
theorem sunPosteriorGammaVec_def {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype m] [DecidableEq m]
    (ξ : EuclideanSpace ℝ ι) (γ : EuclideanSpace ℝ κ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) :
    sunPosteriorGammaVec ξ γ X_bar d =
      EuclideanSpace.sumEquivProd.symm
        (γ, (Matrix.diagonal (fun j ↦ (d j)⁻¹) * X_bar).toEuclideanLin ξ) := by
  simp [sunPosteriorGammaVec]

/-- Left block coordinate of `sunPosteriorGammaVec`. -/
@[simp]
theorem sunPosteriorGammaVec_apply_inl {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype m] [DecidableEq m]
    (ξ : EuclideanSpace ℝ ι) (γ : EuclideanSpace ℝ κ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (k : κ) :
    sunPosteriorGammaVec ξ γ X_bar d (Sum.inl k) = γ k := by
  simp [sunPosteriorGammaVec]

/-- Right block coordinate of `sunPosteriorGammaVec`. -/
@[simp]
theorem sunPosteriorGammaVec_apply_inr {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype m] [DecidableEq m]
    (ξ : EuclideanSpace ℝ ι) (γ : EuclideanSpace ℝ κ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (j : m) :
    sunPosteriorGammaVec ξ γ X_bar d (Sum.inr j) =
      (Matrix.diagonal (fun j ↦ (d j)⁻¹) * X_bar).toEuclideanLin ξ j := by
  simp [sunPosteriorGammaVec]

/-- Updated latent correlation/covariance matrix on `κ ⊕ m` for SUN--Probit conjugate updating. -/
def sunPosteriorGammaMat {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) : Matrix (κ ⊕ m) (κ ⊕ m) ℝ :=
  Matrix.fromBlocks Γ
    (Δᵀ * Matrix.diagonal ω * X_barᵀ * Matrix.diagonal fun j ↦ (d j)⁻¹)
    (Matrix.diagonal (fun j ↦ (d j)⁻¹) * X_bar * Matrix.diagonal ω * Δ)
    (Matrix.diagonal (fun j ↦ (d j)⁻¹) *
      (X_bar * (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) * X_barᵀ + 1) *
      Matrix.diagonal fun j ↦ (d j)⁻¹)

/-- Definitional expansion of `sunPosteriorGammaMat`. -/
theorem sunPosteriorGammaMat_def {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) :
    sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d =
      Matrix.fromBlocks Γ
        (Δᵀ * Matrix.diagonal ω * X_barᵀ * Matrix.diagonal fun j ↦ (d j)⁻¹)
        (Matrix.diagonal (fun j ↦ (d j)⁻¹) * X_bar * Matrix.diagonal ω * Δ)
        (Matrix.diagonal (fun j ↦ (d j)⁻¹) *
          (X_bar * (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) * X_barᵀ + 1) *
          Matrix.diagonal fun j ↦ (d j)⁻¹) := by
  ext a b
  rcases a with k₁ | j₁ <;> rcases b with k₂ | j₂ <;> simp [sunPosteriorGammaMat]

/-- Top-left block entry of `sunPosteriorGammaMat`. -/
@[simp]
theorem sunPosteriorGammaMat_apply_inl_inl {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (k₁ k₂ : κ) :
    sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d (Sum.inl k₁) (Sum.inl k₂) = Γ k₁ k₂ := by
  simp [sunPosteriorGammaMat]

/-- Top-right block entry of `sunPosteriorGammaMat`. -/
@[simp]
theorem sunPosteriorGammaMat_apply_inl_inr {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (k : κ) (j : m) :
    sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d (Sum.inl k) (Sum.inr j) =
      (Δᵀ * Matrix.diagonal ω * X_barᵀ * Matrix.diagonal fun j ↦ (d j)⁻¹) k j := by
  simp [sunPosteriorGammaMat]

/-- Bottom-left block entry of `sunPosteriorGammaMat`. -/
@[simp]
theorem sunPosteriorGammaMat_apply_inr_inl {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (j : m) (k : κ) :
    sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d (Sum.inr j) (Sum.inl k) =
      (Matrix.diagonal (fun j ↦ (d j)⁻¹) * X_bar * Matrix.diagonal ω * Δ) j k := by
  simp [sunPosteriorGammaMat]

/-- Bottom-right block entry of `sunPosteriorGammaMat`. -/
@[simp]
theorem sunPosteriorGammaMat_apply_inr_inr {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (j₁ j₂ : m) :
    sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d (Sum.inr j₁) (Sum.inr j₂) =
      ((Matrix.diagonal (fun j ↦ (d j)⁻¹) *
        (X_bar * (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) * X_barᵀ + 1) *
        Matrix.diagonal fun j ↦ (d j)⁻¹ : Matrix m m ℝ)) j₁ j₂ := by
  simp [sunPosteriorGammaMat]

private lemma sunPosteriorDelta_tr_mul_entry {ι κ m r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) (Ω_bar : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (M : Matrix ι r ℝ) :
    (∀ (k : κ) (q : r),
      ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * M) (Sum.inl k) q = (Δᵀ * M) k q) ∧
    (∀ (j : m) (q : r),
      ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * M) (Sum.inr j) q =
        ((Ω_bar * Matrix.diagonal ω * X_barᵀ * Matrix.diagonal fun j ↦ (d j)⁻¹)ᵀ * M) j q) := by
  constructor
  · intro k q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply]
  · intro j q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply]

/-- **Schur-complement block-diagonalization**: when `Ω_bar` is symmetric and nonsingular, the
posterior Schur complement `Γ_post - Δ_postᵀ * Ω_bar⁻¹ * Δ_post` decouples into the block-diagonal
matrix `fromBlocks (Γ - Δᵀ * Ω_bar⁻¹ * Δ) 0 0 (diagonal (fun j ↦ (d j)⁻¹ ^ 2))`. -/
theorem sunPosteriorGammaMat_sub_schur_eq_fromBlocks {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m]
    (ω : ι → ℝ) {Ω_bar : Matrix ι ι ℝ} (hΩ_symm : Ω_bar.IsSymm) (hΩ_bar : IsUnit Ω_bar.det)
    (Δ : Matrix ι κ ℝ) (Γ : Matrix κ κ ℝ) (X_bar : Matrix m ι ℝ) (d : m → ℝ) :
    sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d -
        (sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ * sunPosteriorDelta ω Ω_bar Δ X_bar d =
      Matrix.fromBlocks (Γ - Δᵀ * Ω_bar⁻¹ * Δ) 0 0 (Matrix.diagonal fun j ↦ (d j)⁻¹ ^ 2) := by
  let W : Matrix ι ι ℝ := Matrix.diagonal ω
  let D_inv : Matrix m m ℝ := Matrix.diagonal fun j ↦ (d j)⁻¹
  let B : Matrix ι m ℝ := Ω_bar * W * X_barᵀ * D_inv
  have hB_tr : Bᵀ = D_inv * X_bar * W * Ω_bar := by
    simp [B, W, D_inv, Matrix.mul_assoc, hΩ_symm.eq]
  have hΩ_inv_mul : Ω_bar⁻¹ * Ω_bar = 1 := Matrix.nonsing_inv_mul Ω_bar hΩ_bar
  have hΩ_mul_inv : Ω_bar * Ω_bar⁻¹ = 1 := Matrix.mul_nonsing_inv Ω_bar hΩ_bar
  have h12 : Δᵀ * Ω_bar⁻¹ * B = Δᵀ * W * X_barᵀ * D_inv := by
    calc
      Δᵀ * Ω_bar⁻¹ * (Ω_bar * W * X_barᵀ * D_inv) =
          Δᵀ * (Ω_bar⁻¹ * Ω_bar) * W * X_barᵀ * D_inv := by simp [Matrix.mul_assoc]
      _ = Δᵀ * W * X_barᵀ * D_inv := by rw [hΩ_inv_mul, Matrix.mul_one]
  have h21 : Bᵀ * Ω_bar⁻¹ * Δ = D_inv * X_bar * W * Δ := by
    calc
      Bᵀ * Ω_bar⁻¹ * Δ = D_inv * X_bar * W * (Ω_bar * Ω_bar⁻¹) * Δ := by
        rw [hB_tr]
        simp [Matrix.mul_assoc]
      _ = D_inv * X_bar * W * Δ := by rw [hΩ_mul_inv, Matrix.mul_one]
  have h22 : Bᵀ * Ω_bar⁻¹ * B = D_inv * X_bar * W * Ω_bar * W * X_barᵀ * D_inv := by
    calc
      Bᵀ * Ω_bar⁻¹ * (Ω_bar * W * X_barᵀ * D_inv) =
          D_inv * X_bar * W * (Ω_bar * Ω_bar⁻¹) * Ω_bar * W * X_barᵀ * D_inv := by
        rw [hB_tr]
        simp [Matrix.mul_assoc]
      _ = D_inv * X_bar * W * Ω_bar * W * X_barᵀ * D_inv := by
        rw [hΩ_mul_inv, Matrix.mul_one]
  have hD_sq : D_inv * D_inv = Matrix.diagonal fun j ↦ (d j)⁻¹ ^ 2 := by
    ext j₁ j₂
    simp only [D_inv, Matrix.diagonal_mul_diagonal, sq]
  have ⟨htr_inl, htr_inr⟩ := sunPosteriorDelta_tr_mul_entry ω Ω_bar Δ X_bar d Ω_bar⁻¹
  ext a b
  rcases a with k₁ | j₁ <;> rcases b with k₂ | j₂
  · have hentry : ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ *
        sunPosteriorDelta ω Ω_bar Δ X_bar d) (Sum.inl k₁) (Sum.inl k₂) =
        (Δᵀ * Ω_bar⁻¹ * Δ) k₁ k₂ := by
      simp [Matrix.mul_apply, htr_inl]
    simp [Matrix.sub_apply, hentry]
  · have hentry : ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ *
        sunPosteriorDelta ω Ω_bar Δ X_bar d) (Sum.inl k₁) (Sum.inr j₂) =
        (Δᵀ * Ω_bar⁻¹ * B) k₁ j₂ := by
      simp [Matrix.mul_apply, htr_inl, B, W, D_inv]
    simp only [Matrix.sub_apply, sunPosteriorGammaMat_apply_inl_inr, hentry, h12,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sub_self, W, D_inv]
  · have hentry : ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ *
        sunPosteriorDelta ω Ω_bar Δ X_bar d) (Sum.inr j₁) (Sum.inl k₂) =
        (Bᵀ * Ω_bar⁻¹ * Δ) j₁ k₂ := by
      simp [Matrix.mul_apply, htr_inr, B, W, D_inv]
    simp only [Matrix.sub_apply, sunPosteriorGammaMat_apply_inr_inl, hentry, h21,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, sub_self, W, D_inv]
  · have hentry : ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ *
        sunPosteriorDelta ω Ω_bar Δ X_bar d) (Sum.inr j₁) (Sum.inr j₂) =
        (Bᵀ * Ω_bar⁻¹ * B) j₁ j₂ := by
      simp [Matrix.mul_apply, htr_inr, B, W, D_inv]
    have hmat : D_inv * (X_bar * (W * Ω_bar * W) * X_barᵀ + 1) * D_inv =
        D_inv * X_bar * W * Ω_bar * W * X_barᵀ * D_inv + D_inv * D_inv := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    have hsplit : ((D_inv * (X_bar * (W * Ω_bar * W) * X_barᵀ + 1) * D_inv : Matrix m m ℝ)) j₁ j₂ =
        (Bᵀ * Ω_bar⁻¹ * B) j₁ j₂ + (Matrix.diagonal fun j ↦ (d j)⁻¹ ^ 2) j₁ j₂ := by
      rw [h22, ← hD_sq]
      exact congrFun (congrFun hmat j₁) j₂
    simp only [Matrix.sub_apply, sunPosteriorGammaMat_apply_inr_inr, hentry,
      Matrix.fromBlocks_apply₂₂]
    exact sub_eq_of_eq_add' (by simpa [W, D_inv] using hsplit)

private lemma sunPosterior_shift_eq_sumEquivProd {ι κ m : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype m] [DecidableEq m]
    (ξ : EuclideanSpace ℝ ι) {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {Ω_bar : Matrix ι ι ℝ} (hΩ_symm : Ω_bar.IsSymm) (hΩ_bar : IsUnit Ω_bar.det)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ)
    (X_bar : Matrix m ι ℝ) (d : m → ℝ) (z : EuclideanSpace ℝ ι) :
    sunPosteriorGammaVec ξ γ X_bar d +
        ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin
          (z - ξ) =
      EuclideanSpace.sumEquivProd.symm
        (γ + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ),
         WithLp.toLp 2 fun j ↦ (d j)⁻¹ * X_bar.toEuclideanLin z j) := by
  let W : Matrix ι ι ℝ := Matrix.diagonal ω
  let D_inv : Matrix m m ℝ := Matrix.diagonal fun j ↦ (d j)⁻¹
  have hW_det : IsUnit W.det := isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hω i
  have hW_mul_inv : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW_det
  have hΩ_mul_inv : Ω_bar * Ω_bar⁻¹ = 1 := Matrix.mul_nonsing_inv Ω_bar hΩ_bar
  have hprod_inr : (Ω_bar * W * X_barᵀ * D_inv)ᵀ * Ω_bar⁻¹ * W⁻¹ = D_inv * X_bar := by
    calc
      (Ω_bar * W * X_barᵀ * D_inv)ᵀ * Ω_bar⁻¹ * W⁻¹ =
          D_inv * X_bar * (W * (Ω_bar * Ω_bar⁻¹) * W⁻¹) := by
        simp [W, D_inv, hΩ_symm.eq, Matrix.mul_assoc]
      _ = D_inv * X_bar := by
        rw [hΩ_mul_inv, Matrix.mul_one, hW_mul_inv, Matrix.mul_one]
  have ⟨_, htr_inr⟩ :=
    sunPosteriorDelta_tr_mul_entry ω Ω_bar Δ X_bar d (Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹)
  have hassoc : (sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹ =
      (sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * (Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹) :=
    Matrix.mul_assoc _ _ _
  ext a
  rcases a with k | j
  · simp only [PiLp.add_apply, sunPosteriorGammaVec_apply_inl, EuclideanSpace.sumEquivProd]
    change γ k + ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ *
        (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ) (Sum.inl k) =
      γ k + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ) k
    congr 1
  · have hlin_inr : (((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ * W⁻¹).toEuclideanLin
        (z - ξ)) (Sum.inr j) = ((D_inv * X_bar).toEuclideanLin (z - ξ)) j := by
      have hentry : ∀ i, ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ * W⁻¹)
          (Sum.inr j) i = (D_inv * X_bar) j i := fun i ↦ by
        rw [show ((sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * Ω_bar⁻¹ * W⁻¹) =
            (sunPosteriorDelta ω Ω_bar Δ X_bar d)ᵀ * (Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹) from hassoc,
          htr_inr, ← Matrix.mul_assoc]
        exact congrFun (congrFun hprod_inr j) i
      simp only [toEuclideanLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hentry i]
    have hadd : ((D_inv * X_bar).toEuclideanLin ξ) j + ((D_inv * X_bar).toEuclideanLin (z - ξ)) j =
        (d j)⁻¹ * X_bar.toEuclideanLin z j := by
      rw [← PiLp.add_apply, ← map_add, add_sub_cancel]
      simp [D_inv, Matrix.mulVec_diagonal]
    simp only [PiLp.add_apply, sunPosteriorGammaVec_apply_inr, hlin_inr, W, D_inv] at hadd ⊢
    exact hadd

/-- **Exact SUN--Probit conjugate posterior density factorization** (Arellano-Valle and
Azzalini 2006; Fasano, Durante, and Zanella 2022): multiplying a $\mathrm{SUN}_{\iota, \kappa}$
prior density by a Probit Gaussian cumulative distribution function likelihood
`multivariateGaussianCDF 0 1 (X_bar.toEuclideanLin z)` yields the marginal normalizing factor
times the $\mathrm{SUN}_{\iota, \kappa \oplus m}$ posterior density. -/
theorem unifiedSkewNormalPDFReal_mul_multivariateGaussianCDF_one {ι κ m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype m] [DecidableEq m]
    (ξ : EuclideanSpace ℝ ι) {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {Ω_bar : Matrix ι ι ℝ} (hΩ_symm : Ω_bar.IsSymm) (hΩ_bar : IsUnit Ω_bar.det)
    (Δ : Matrix ι κ ℝ) (γ : EuclideanSpace ℝ κ) {Γ : Matrix κ κ ℝ}
    (hSchur : (Γ - Δᵀ * Ω_bar⁻¹ * Δ).PosDef)
    (X_bar : Matrix m ι ℝ) {d : m → ℝ} (hd : ∀ j, 0 < d j)
    (hΓ_post : (sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d).PosDef)
    (z : EuclideanSpace ℝ ι) :
    unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ z *
        multivariateGaussianCDF 0 (1 : Matrix m m ℝ) (X_bar.toEuclideanLin z) =
      (multivariateGaussianCDF 0 (sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d)
          (sunPosteriorGammaVec ξ γ X_bar d) /
        multivariateGaussianCDF 0 Γ γ) *
      unifiedSkewNormalPDFReal ξ ω Ω_bar
        (sunPosteriorDelta ω Ω_bar Δ X_bar d)
        (sunPosteriorGammaVec ξ γ X_bar d)
        (sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d) z := by
  let Γ_post := sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d
  let γ_post := sunPosteriorGammaVec ξ γ X_bar d
  let Δ_post := sunPosteriorDelta ω Ω_bar Δ X_bar d
  let S_diag : Matrix m m ℝ := Matrix.diagonal fun j ↦ (d j)⁻¹ ^ 2
  have hS_diag : S_diag.PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ sq_nonneg (d j)⁻¹
  have hcdf_post_ne : multivariateGaussianCDF 0 Γ_post γ_post ≠ 0 :=
    (multivariateGaussianCDF_pos_of_posDef hΓ_post 0 γ_post).ne'
  have hschur_mat : Γ_post - Δ_postᵀ * Ω_bar⁻¹ * Δ_post =
      Matrix.fromBlocks (Γ - Δᵀ * Ω_bar⁻¹ * Δ) 0 0 S_diag :=
    sunPosteriorGammaMat_sub_schur_eq_fromBlocks ω hΩ_symm hΩ_bar Δ Γ X_bar d
  have hshift := sunPosterior_shift_eq_sumEquivProd ξ hω hΩ_symm hΩ_bar Δ γ X_bar d z
  have hzero : (0 : EuclideanSpace ℝ (κ ⊕ m)) = EuclideanSpace.sumEquivProd.symm
      ((0 : EuclideanSpace ℝ κ), (0 : EuclideanSpace ℝ m)) := by
    ext a
    rcases a with k | j <;> rfl
  have hcdf_split : multivariateGaussianCDF 0 (Γ_post - Δ_postᵀ * Ω_bar⁻¹ * Δ_post)
      (γ_post + (Δ_postᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ)) =
      multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
        (γ + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ)) *
      multivariateGaussianCDF 0 (1 : Matrix m m ℝ) (X_bar.toEuclideanLin z) := by
    rw [hschur_mat, hshift, hzero,
      multivariateGaussianCDF_blockDiag_eq_mul _ _ hSchur.posSemidef hS_diag,
      multivariateGaussianCDF_scale_diagonal hd (fun j ↦ X_bar.toEuclideanLin z j)]
  rw [unifiedSkewNormalPDFReal_apply, unifiedSkewNormalPDFReal_apply]
  change multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z *
      (multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
        (γ + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ)) /
       multivariateGaussianCDF 0 Γ γ) *
      multivariateGaussianCDF 0 (1 : Matrix m m ℝ) (X_bar.toEuclideanLin z) =
    (multivariateGaussianCDF 0 Γ_post γ_post / multivariateGaussianCDF 0 Γ γ) *
      (multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z *
        (multivariateGaussianCDF 0 (Γ_post - Δ_postᵀ * Ω_bar⁻¹ * Δ_post)
          (γ_post + (Δ_postᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - ξ)) /
         multivariateGaussianCDF 0 Γ_post γ_post))
  rw [hcdf_split]
  field_simp [hcdf_post_ne]

/-! ### Non-Vacuity and Skewness Separation Witnesses -/

private lemma one_sub_half_sq_eq_three_quarter :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ))ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)) =
      Matrix.diagonal fun _ : Fin 1 ↦ (3 / 4 : ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Function.swap]
  norm_num

private lemma posDef_one_sub_quarter_finOne :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ))ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)).PosDef := by
  rw [one_sub_half_sq_eq_three_quarter]
  exact Matrix.PosDef.diagonal fun _ ↦ by norm_num

private lemma posDef_sunPosteriorGammaMat_witness :
    (sunPosteriorGammaMat (fun _ : Fin 1 ↦ (1 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ : Fin 1 ↦ √(2 : ℝ))).PosDef := by
  let M := sunPosteriorGammaMat (fun _ : Fin 1 ↦ (1 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ : Fin 1 ↦ √(2 : ℝ))
  have hsymm : M.IsSymm := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [M, mul_comm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  let s : ℝ := (√(2 : ℝ))⁻¹
  have hs_sq : s ^ 2 = 1 / 2 := by
    simp [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let a : ℝ := x (Sum.inl 0)
  let b : ℝ := x (Sum.inr 0)
  have h00 : M (Sum.inl 0) (Sum.inl 0) = 1 := by simp [M]
  have h01 : M (Sum.inl 0) (Sum.inr 0) = s / 2 := by simp [M, s]; ring
  have h10 : M (Sum.inr 0) (Sum.inl 0) = s / 2 := by simp [M, s]; ring
  have h11 : M (Sum.inr 0) (Sum.inr 0) = 1 := by
    have hdiag : (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))) = 1 := Matrix.diagonal_one
    have hm : ((Matrix.diagonal (fun _ : Fin 1 ↦ (√(2 : ℝ))⁻¹) *
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
          (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
            Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ))) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ + 1) *
        Matrix.diagonal (fun _ : Fin 1 ↦ (√(2 : ℝ))⁻¹) : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 =
        s * (1 + 1) * s := by
      rw [hdiag]
      simp [Matrix.mul_apply, s]
    simp only [M, sunPosteriorGammaMat_apply_inr_inr]
    rw [hm]
    nlinarith [hs_sq]
  have hquad : star x ⬝ᵥ (M *ᵥ x) = a ^ 2 + s * a * b + b ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h00, h01, h10, h11, a, b]
    ring
  rw [hquad]
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext k
    rcases k with i | i <;> fin_cases i <;> simp [a, b] at h ⊢ <;> tauto
  have hsum_sq : a ^ 2 + s * a * b + b ^ 2 = (a + s / 2 * b) ^ 2 + (7 / 8 : ℝ) * b ^ 2 := by
    nlinarith [hs_sq]
  rw [hsum_sq]
  rcases hab_ne with ha | hb
  · by_cases hb0 : b = 0
    · simp [hb0, sq_pos_of_ne_zero ha]
    · have hb_pos : 0 < (7 / 8 : ℝ) * b ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hb0)
      linarith [sq_nonneg (a + s / 2 * b)]
  · have hb_pos : 0 < (7 / 8 : ℝ) * b ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hb)
    linarith [sq_nonneg (a + s / 2 * b)]

/-- **Non-vacuity witness**: on `ι = Fin 1, κ = Fin 1, m = Fin 1`, there exist non-degenerate
skewed SUN--Probit parameters (`Δ ≠ 0`) satisfying all regularity, normalization, and positive
definiteness hypotheses together with the exact posterior density factorization. -/
theorem exists_sun_probit_conjugate_witness :
    ∃ (ξ : EuclideanSpace ℝ (Fin 1)) (ω : Fin 1 → ℝ) (Ω_bar : Matrix (Fin 1) (Fin 1) ℝ)
      (Δ : Matrix (Fin 1) (Fin 1) ℝ) (γ : EuclideanSpace ℝ (Fin 1))
      (Γ : Matrix (Fin 1) (Fin 1) ℝ) (X_bar : Matrix (Fin 1) (Fin 1) ℝ) (d : Fin 1 → ℝ),
      Δ ≠ 0 ∧
      (∀ i, ω i ≠ 0) ∧
      Ω_bar.IsSymm ∧
      IsUnit Ω_bar.det ∧
      (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω).PosDef ∧
      Γ.PosDef ∧
      (Γ - Δᵀ * Ω_bar⁻¹ * Δ).PosDef ∧
      (∀ j, 0 < d j) ∧
      (∀ j, (d j) ^ 2 =
        (X_bar * (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) * X_barᵀ + 1) j j) ∧
      (sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d).PosDef ∧
      ∀ z : EuclideanSpace ℝ (Fin 1),
        unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ z *
            multivariateGaussianCDF 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (X_bar.toEuclideanLin z) =
          (multivariateGaussianCDF 0 (sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d)
              (sunPosteriorGammaVec ξ γ X_bar d) /
            multivariateGaussianCDF 0 Γ γ) *
          unifiedSkewNormalPDFReal ξ ω Ω_bar
            (sunPosteriorDelta ω Ω_bar Δ X_bar d)
            (sunPosteriorGammaVec ξ γ X_bar d)
            (sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d) z := by
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let Ω_bar : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Δ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X_bar : Matrix (Fin 1) (Fin 1) ℝ := 1
  let d : Fin 1 → ℝ := fun _ ↦ √2
  have hω : ∀ i, ω i ≠ 0 := fun _ ↦ one_ne_zero
  have hΩ_symm : Ω_bar.IsSymm := Matrix.isSymm_one
  have hΩ_det : IsUnit Ω_bar.det := by simp [Ω_bar]
  have hΩ_pd : (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω).PosDef := by
    have heq : Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [ω, Ω_bar]
    rw [heq]
    exact Matrix.PosDef.one
  have hΓ_pd : Γ.PosDef := Matrix.PosDef.one
  have hSchur : (Γ - Δᵀ * Ω_bar⁻¹ * Δ).PosDef := posDef_one_sub_quarter_finOne
  have hd_pos : ∀ j, 0 < d j := fun _ ↦ Real.sqrt_pos.mpr (by norm_num)
  have hd_sq : ∀ j, (d j) ^ 2 =
      (X_bar * (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) * X_barᵀ + 1) j j := fun j ↦ by
    fin_cases j
    simp [d, ω, Ω_bar, X_bar, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hΓ_post : (sunPosteriorGammaMat ω Ω_bar Δ Γ X_bar d).PosDef :=
    posDef_sunPosteriorGammaMat_witness
  refine ⟨0, ω, Ω_bar, Δ, 0, Γ, X_bar, d, ?_, hω, hΩ_symm, hΩ_det, hΩ_pd, hΓ_pd, hSchur,
    hd_pos, hd_sq, hΓ_post, fun z ↦
      unifiedSkewNormalPDFReal_mul_multivariateGaussianCDF_one 0 hω hΩ_symm hΩ_det Δ 0 hSchur
        X_bar hd_pos hΓ_post z⟩
  intro hΔ
  have h00 := congrFun (congrFun hΔ 0) 0
  simp [Δ] at h00

/-- **Skewness separation witness**: on `ι = Fin 1, κ = Fin 1`, non-zero skewness `Δ ≠ 0`
strictly alters the unified skew-normal density away from the baseline multivariate Gaussian
density. -/
theorem exists_unifiedSkewNormalPDFReal_ne_gaussianPDFReal :
    ∃ (ξ : EuclideanSpace ℝ (Fin 1)) (ω : Fin 1 → ℝ) (Ω_bar : Matrix (Fin 1) (Fin 1) ℝ)
      (Δ : Matrix (Fin 1) (Fin 1) ℝ) (γ : EuclideanSpace ℝ (Fin 1))
      (Γ : Matrix (Fin 1) (Fin 1) ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      unifiedSkewNormalPDFReal ξ ω Ω_bar Δ γ Γ z ≠
        multivariateGaussianPDFReal ξ (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z := by
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let Ω_bar : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Δ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  refine ⟨0, ω, Ω_bar, Δ, 0, Γ, z, ?_⟩
  rw [unifiedSkewNormalPDFReal_apply]
  have hden : multivariateGaussianCDF 0 Γ 0 = 1 / 2 := by
    rw [multivariateGaussianCDF_zero_one_eq_prod]
    simp [cdf_gaussianReal_self 0 one_ne_zero]
  have hnum : multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
      (0 + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - 0)) =
      cdf (gaussianReal 0 1) ((1 / 2 : ℝ) / √(3 / 4 : ℝ)) := by
    rw [one_sub_half_sq_eq_three_quarter,
      multivariateGaussianCDF_diagonal_eq_prod 0 (fun _ ↦ by norm_num)]
    simp [Δ, Ω_bar, ω, z, Matrix.mulVec, dotProduct]
  have hcdf_gt : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) ((1 / 2 : ℝ) / √(3 / 4 : ℝ)) := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) / √(3 / 4 : ℝ) := by positivity
    simpa [cdf_gaussianReal_self 0 one_ne_zero] using
      strictMono_cdf_gaussianReal 0 one_ne_zero hpos
  have hratio_ne : multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
      (0 + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - 0)) /
      multivariateGaussianCDF 0 Γ 0 ≠ 1 := by
    rw [hnum, hden]
    linarith
  have hpdf_pos : 0 <
      multivariateGaussianPDFReal 0 (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z := by
    refine multivariateGaussianPDFReal_pos ?_ 0 z
    have heq : Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [ω, Ω_bar]
    rw [heq]
    simp
  intro heq
  have hmul : multivariateGaussianPDFReal 0 (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z *
      (multivariateGaussianCDF 0 (Γ - Δᵀ * Ω_bar⁻¹ * Δ)
        (0 + (Δᵀ * Ω_bar⁻¹ * (Matrix.diagonal ω)⁻¹).toEuclideanLin (z - 0)) /
       multivariateGaussianCDF 0 Γ 0) =
      multivariateGaussianPDFReal 0 (Matrix.diagonal ω * Ω_bar * Matrix.diagonal ω) z * 1 := by
    simpa using heq
  exact hratio_ne (mul_left_cancel₀ hpdf_pos.ne' hmul)

end SUNProbitConjugacy

end ProbabilityTheory
