module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Moments.Determinacy

/-!
# Selection and Selection-Normal Distributions

Given a joint distribution $P$ on $(\theta, z)$ and a measurable constraint region $\mathcal{C}$,
the **selection distribution** is the conditional law $[\theta \mid z \in \mathcal{C}]$.
When $(z, \theta)$ is jointly multivariate Gaussian on
$\mathbb{R}^{\iota} \times \mathbb{R}^{\kappa}$ with mean $(\mu_z, \mu_\theta)$ and
positive-semidefinite block covariance
$$
  \Sigma = \begin{pmatrix} S_z & S_{z\theta} \\ S_{z\theta}' & S_\theta \end{pmatrix},
$$
the resulting law is the **selection-normal distribution**
$\mathrm{SLCT\text{-}N}(\mu_z, \mu_\theta, S_z, S_\theta, S_{z\theta}, \mathcal{C})$.

This module develops the foundational measure-theoretic, density, moment-generating function,
determinacy, and affine-Gaussian closure theory of selection and selection-normal laws on
canonical `Mathlib` and `TauCeti` carriers:

1. **General selection distributions (`ProbabilityTheory.selectionDistribution`)**:
   conditioning pushforwards, law invariance, Bayes-weighting representation under prior--kernel
   composition products, and agreement with `ProbabilityTheory.condDistrib` at feasible discrete
   observations.
2. **Joint Gaussian block parameters (`ProbabilityTheory.jointGaussianMean`,
   `ProbabilityTheory.jointGaussianCov`)**: coordinate-sum packaging on
   `EuclideanSpace ℝ (ι ⊕ κ)`, submatrix projections, and positive-semidefinite /
   positive-definite block-diagonal and linear-model constructors.
3. **Selection-normal measure and density (`ProbabilityTheory.selectionNormalMeasure`,
   `ProbabilityTheory.selectionNormalPDFReal`, `ProbabilityTheory.selectionNormalPDF`)**:
   Lebesgue density formula when $S_\theta \succ 0$, `HasPDF` and Radon--Nikodym
   identification, unconstrained specialization ($\mathcal{C} = \mathrm{univ}$), and zero
   cross-covariance reduction ($S_{z\theta} = 0$).
4. **Moment-generating function, determinacy, and linear-Gaussian closure**:
   closed-form MGF on `EuclideanSpace ℝ κ`, multivariate MGF determinacy
   (`MeasureTheory.Measure.ext_of_integral_exp_inner_eq`,
   `MeasureTheory.Measure.ext_of_mgf_inner`), and closure of selection-normal random vectors under
   $A\theta + a$ with independent Gaussian innovation $a$.

## Main declarations

- `ProbabilityTheory.selectionDistribution`, `ProbabilityTheory.selectionDistribution_def`,
  `ProbabilityTheory.selectionDistribution_apply`,
  `ProbabilityTheory.selectionDistribution_eq_zero_of_measure_zero`,
  `ProbabilityTheory.selectionDistribution_univ`,
  `ProbabilityTheory.isProbabilityMeasure_selectionDistribution`,
  `ProbabilityTheory.selectionDistribution_map`,
  `ProbabilityTheory.selectionDistribution_congr_law`,
  `ProbabilityTheory.selectionDistribution_compProd_eq_weighted`,
  `ProbabilityTheory.condDistrib_eq_selectionDistribution_of_ne_zero`.
- `ProbabilityTheory.jointGaussianMean`, `ProbabilityTheory.jointGaussianMean_def`,
  `ProbabilityTheory.jointGaussianMean_apply_inl`, `ProbabilityTheory.jointGaussianMean_apply_inr`,
  `ProbabilityTheory.sumEquivProd_jointGaussianMean`, `ProbabilityTheory.jointGaussianCov`,
  `ProbabilityTheory.jointGaussianCov_def`, `ProbabilityTheory.jointGaussianCov_submatrix_inl_inl`,
  `ProbabilityTheory.jointGaussianCov_submatrix_inl_inr`,
  `ProbabilityTheory.jointGaussianCov_submatrix_inr_inl`,
  `ProbabilityTheory.jointGaussianCov_submatrix_inr_inr`,
  `ProbabilityTheory.posSemidef_jointGaussianCov_zero`,
  `ProbabilityTheory.posDef_jointGaussianCov_zero`,
  `ProbabilityTheory.posSemidef_jointGaussianCov_linear`,
  `ProbabilityTheory.posDef_jointGaussianCov_linear`.
- `ProbabilityTheory.selectionNormalMeasure`, `ProbabilityTheory.selectionNormalMeasure_def`,
  `ProbabilityTheory.selectionNormalPDFReal`, `ProbabilityTheory.selectionNormalPDFReal_def`,
  `ProbabilityTheory.selectionNormalPDF`, `ProbabilityTheory.selectionNormalPDF_def`,
  `ProbabilityTheory.selectionNormalPDFReal_nonneg`,
  `ProbabilityTheory.measurable_selectionNormalPDFReal`,
  `ProbabilityTheory.measurable_selectionNormalPDF`,
  `ProbabilityTheory.selectionNormalMeasure_eq_of_hasLaw`,
  `ProbabilityTheory.isProbabilityMeasure_selectionNormalMeasure`,
  `ProbabilityTheory.selectionNormalMeasure_univ`,
  `ProbabilityTheory.selectionNormalMeasure_zero_crossCov`,
  `ProbabilityTheory.multivariateGaussian_real_eq_integral_pdf`,
  `ProbabilityTheory.selectionNormalMeasure_eq_withDensity`,
  `ProbabilityTheory.hasPDF_selectionNormalMeasure`,
  `ProbabilityTheory.pdf_selectionNormalMeasure_ae_eq`.
- `ProbabilityTheory.integrable_exp_inner_selectionNormalMeasure`,
  `ProbabilityTheory.integral_exp_inner_selectionNormalMeasure`,
  `ProbabilityTheory.mgf_inner_selectionNormalMeasure`,
  `MeasureTheory.Measure.ext_of_integral_exp_inner_eq`,
  `MeasureTheory.Measure.ext_of_mgf_inner`,
  `ProbabilityTheory.posSemidef_jointGaussianCov_linear_left`,
  `ProbabilityTheory.selectionNormalMeasure_map_linear`,
  `ProbabilityTheory.hasLaw_linear_add_gaussian_of_selectionNormal`.

## References

* Daniel R. Kowal, Bohan Wu, *Semiparametric discrete data regression with Monte Carlo inference
  and prediction*, arXiv:2110.12316 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology

namespace ProbabilityTheory

/-! ### 1. General selection distributions -/

section SelectionDistribution

variable {Ω Θ Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace Z]

/-- The **selection distribution** $[\theta \mid z \in \mathcal{C}]$ of a parameter map
$\theta : \Omega \to \Theta$ given that $z : \Omega \to Z$ falls in $\mathcal{C} \subseteq Z$. -/
noncomputable def selectionDistribution (P : Measure Ω) (θ : Ω → Θ) (z : Ω → Z)
    (C : Set Z) : Measure Θ :=
  (ProbabilityTheory.cond P (z ⁻¹' C)).map θ

omit [MeasurableSpace Z] in
/-- Definitional equation for `ProbabilityTheory.selectionDistribution`. -/
theorem selectionDistribution_def (P : Measure Ω) (θ : Ω → Θ) (z : Ω → Z) (C : Set Z) :
    selectionDistribution P θ z C = (ProbabilityTheory.cond P (z ⁻¹' C)).map θ := rfl

/-- Evaluating `ProbabilityTheory.selectionDistribution` on a measurable set `B`. -/
theorem selectionDistribution_apply (P : Measure Ω) {θ : Ω → Θ} {z : Ω → Z} {C : Set Z}
    {B : Set Θ} (hθ : Measurable θ) (hz : Measurable z) (hC : MeasurableSet C)
    (hB : MeasurableSet B) :
    selectionDistribution P θ z C B = (P (z ⁻¹' C))⁻¹ * P (z ⁻¹' C ∩ θ ⁻¹' B) := by
  rw [selectionDistribution_def, Measure.map_apply hθ hB,
    ProbabilityTheory.cond_apply (hC.preimage hz)]

omit [MeasurableSpace Z] in
/-- When the selection event `{z ∈ C}` has measure zero, the selection distribution vanishes. -/
@[simp]
theorem selectionDistribution_eq_zero_of_measure_zero (P : Measure Ω) (θ : Ω → Θ) (z : Ω → Z)
    {C : Set Z} (h0 : P (z ⁻¹' C) = 0) :
    selectionDistribution P θ z C = 0 := by
  rw [selectionDistribution_def, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0,
    Measure.map_zero]

omit [MeasurableSpace Z] in
/-- Conditioning on the full space `Set.univ` recovers the marginal law `P.map θ`. -/
@[simp]
theorem selectionDistribution_univ (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Θ) (z : Ω → Z) :
    selectionDistribution P θ z Set.univ = P.map θ := by
  rw [selectionDistribution_def, Set.preimage_univ, ProbabilityTheory.cond_univ]

omit [MeasurableSpace Z] in
/-- On a finite measure space, `selectionDistribution` is a probability measure whenever `{z ∈ C}`
has nonzero measure. -/
theorem isProbabilityMeasure_selectionDistribution (P : Measure Ω) [IsFiniteMeasure P]
    (θ : Ω → Θ) {z : Ω → Z} {C : Set Z} (h0 : P (z ⁻¹' C) ≠ 0) :
    IsProbabilityMeasure (selectionDistribution P θ z C) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond P (z ⁻¹' C)) :=
    ProbabilityTheory.cond_isProbabilityMeasure h0
  rw [selectionDistribution_def]
  infer_instance

omit [MeasurableSpace Z] in
/-- Functoriality of `selectionDistribution` under measurable transformations of $\theta$. -/
theorem selectionDistribution_map (P : Measure Ω) {θ : Ω → Θ} (z : Ω → Z) (C : Set Z)
    {Θ' : Type*} [MeasurableSpace Θ'] {f : Θ → Θ'} (hθ : Measurable θ) (hf : Measurable f) :
    (selectionDistribution P θ z C).map f = selectionDistribution P (f ∘ θ) z C := by
  rw [selectionDistribution_def, selectionDistribution_def, Measure.map_map hf hθ]

/-- `selectionDistribution P θ z C` depends only on the joint law `P.map (fun ω ↦ (z ω, θ ω))`
for measurable `C`. -/
theorem selectionDistribution_congr_law {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {θ : Ω → Θ} {z : Ω → Z} {θ' : Ω' → Θ} {z' : Ω' → Z}
    {C : Set Z} (hθ : Measurable θ) (hz : Measurable z) (hθ' : Measurable θ') (hz' : Measurable z')
    (hC : MeasurableSet C)
    (hlaw : P.map (fun ω ↦ (z ω, θ ω)) = P'.map (fun ω ↦ (z' ω, θ' ω))) :
    selectionDistribution P θ z C = selectionDistribution P' θ' z' C := by
  ext B hB
  rw [selectionDistribution_apply P hθ hz hC hB, selectionDistribution_apply P' hθ' hz' hC hB]
  have h1 : P (z ⁻¹' C) = P.map (fun ω ↦ (z ω, θ ω)) (C ×ˢ Set.univ) := by
    rw [Measure.map_apply (hz.prodMk hθ) (hC.prod MeasurableSet.univ)]
    congr 1; ext ω; simp
  have h1' : P' (z' ⁻¹' C) = P'.map (fun ω ↦ (z' ω, θ' ω)) (C ×ˢ Set.univ) := by
    rw [Measure.map_apply (hz'.prodMk hθ') (hC.prod MeasurableSet.univ)]
    congr 1; ext ω; simp
  have h2 : P (z ⁻¹' C ∩ θ ⁻¹' B) = P.map (fun ω ↦ (z ω, θ ω)) (C ×ˢ B) := by
    rw [Measure.map_apply (hz.prodMk hθ) (hC.prod hB)]
    rfl
  have h2' : P' (z' ⁻¹' C ∩ θ' ⁻¹' B) = P'.map (fun ω ↦ (z' ω, θ' ω)) (C ×ˢ B) := by
    rw [Measure.map_apply (hz'.prodMk hθ') (hC.prod hB)]
    rfl
  rw [h1, h1', h2, h2', hlaw]

/-- Under a prior `prior` and Markov kernel $\kappa$, the selection distribution
`selectionDistribution (prior ⊗ₘ κ) Prod.fst Prod.snd C` equals the likelihood-weighted prior
`prior.weighted (fun t ↦ ((κ t).real C).toNNReal)`. -/
theorem selectionDistribution_compProd_eq_weighted (prior : Measure Θ) [IsFiniteMeasure prior]
    (κ : Kernel Θ Z) [IsMarkovKernel κ] {C : Set Z} (hC : MeasurableSet C) :
    selectionDistribution (prior ⊗ₘ κ) Prod.fst Prod.snd C =
      prior.weighted (fun t ↦ ((κ t).real C).toNNReal) := by
  ext B hB
  rw [selectionDistribution_apply (prior ⊗ₘ κ) measurable_fst measurable_snd hC hB,
    Measure.weighted_apply prior _ hB]
  have hnum : (prior ⊗ₘ κ) (Prod.snd ⁻¹' C ∩ Prod.fst ⁻¹' B) = ∫⁻ t in B, κ t C ∂prior := by
    have hpre : Prod.snd ⁻¹' C ∩ Prod.fst ⁻¹' B = (B ×ˢ C : Set (Θ × Z)) := by
      ext ⟨t, z⟩
      simp [and_comm]
    rw [hpre, Measure.compProd_apply_prod hB hC]
  have hden : (prior ⊗ₘ κ) (Prod.snd ⁻¹' C) = ∫⁻ t, κ t C ∂prior := by
    have hpre : Prod.snd ⁻¹' C = (Set.univ ×ˢ C : Set (Θ × Z)) := by
      ext ⟨t, z⟩
      simp
    rw [hpre, Measure.compProd_apply_prod MeasurableSet.univ hC, setLIntegral_univ]
  have hcoe : ∀ t : Θ, (((κ t).real C).toNNReal : ℝ≥0∞) = κ t C := fun _ ↦
    ofReal_measureReal
  simp_rw [hcoe]
  rw [hnum, hden]

/-- If a discrete observation $Y : \Omega \to K$ satisfies $\{Y = y\} = \{z \in \mathcal{C}\}$
and $P(z \in \mathcal{C}) \ne 0$, then the regular conditional distribution `condDistrib θ Y P y`
agrees with `selectionDistribution P θ z C`. -/
theorem condDistrib_eq_selectionDistribution_of_ne_zero {K : Type*} [MeasurableSpace K]
    [MeasurableSingletonClass K] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Measure Ω) [IsFiniteMeasure P] {θ : Ω → Θ} {z : Ω → Z} {Y : Ω → K} {y : K}
    {C : Set Z} (hθ : Measurable θ) (hz : Measurable z) (hY : Measurable Y)
    (hC : MeasurableSet C) (heq : ∀ ω, Y ω = y ↔ z ω ∈ C) (hpos : P (z ⁻¹' C) ≠ 0) :
    ProbabilityTheory.condDistrib θ Y P y = selectionDistribution P θ z C := by
  have hset : Y ⁻¹' {y} = z ⁻¹' C := by
    ext ω
    exact heq ω
  have hPmap : P.map Y {y} ≠ 0 := by
    rwa [Measure.map_apply hY (measurableSet_singleton y), hset]
  ext B hB
  rw [ProbabilityTheory.condDistrib_apply_of_ne_zero hY hθ y hPmap B,
    selectionDistribution_apply P hθ hz hC hB,
    Measure.map_apply hY (measurableSet_singleton y),
    Measure.map_apply (hY.prodMk hθ) ((measurableSet_singleton y).prod hB)]
  congr 1
  · rw [hset]
  · congr 1
    ext ω
    simp [heq ω]

end SelectionDistribution

/-! ### 2. Joint Gaussian block parameters -/

section JointGaussianBlocks

variable {ι κ : Type*}

/-- Block mean vector $(\mu_z, \mu_\theta) \in \mathbb{R}^{\iota \oplus \kappa}$. -/
noncomputable def jointGaussianMean (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim μz.ofLp μθ.ofLp)

/-- Definitional equation for `ProbabilityTheory.jointGaussianMean`. -/
theorem jointGaussianMean_def (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ) :
    jointGaussianMean μz μθ = WithLp.toLp 2 (Sum.elim μz.ofLp μθ.ofLp) := rfl

/-- Left-block coordinate evaluation of `ProbabilityTheory.jointGaussianMean`. -/
@[simp]
theorem jointGaussianMean_apply_inl (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ) (i : ι) :
    jointGaussianMean μz μθ (Sum.inl i) = μz i := rfl

/-- Right-block coordinate evaluation of `ProbabilityTheory.jointGaussianMean`. -/
@[simp]
theorem jointGaussianMean_apply_inr (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ) (k : κ) :
    jointGaussianMean μz μθ (Sum.inr k) = μθ k := rfl

/-- `EuclideanSpace.sumEquivProd` splits `jointGaussianMean μz μθ` into `(μz, μθ)`. -/
theorem sumEquivProd_jointGaussianMean [Fintype ι] [Fintype κ]
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ) :
    EuclideanSpace.sumEquivProd (jointGaussianMean μz μθ) = (μz, μθ) := by
  ext i <;> rfl

/-- Block covariance matrix
$\begin{pmatrix} S_z & S_{z\theta} \\ S_{z\theta}' & S_\theta \end{pmatrix}$
on $\iota \oplus \kappa$. -/
def jointGaussianCov (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks Sz Szθ Szθᵀ Sθ

/-- Definitional equation for `ProbabilityTheory.jointGaussianCov`. -/
theorem jointGaussianCov_def (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ) :
    jointGaussianCov Sz Sθ Szθ = Matrix.fromBlocks Sz Szθ Szθᵀ Sθ := rfl

/-- Upper-left block of `ProbabilityTheory.jointGaussianCov`. -/
@[simp]
theorem jointGaussianCov_submatrix_inl_inl (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ)
    (Szθ : Matrix ι κ ℝ) :
    (jointGaussianCov Sz Sθ Szθ).submatrix Sum.inl Sum.inl = Sz := rfl

/-- Upper-right block of `ProbabilityTheory.jointGaussianCov`. -/
@[simp]
theorem jointGaussianCov_submatrix_inl_inr (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ)
    (Szθ : Matrix ι κ ℝ) :
    (jointGaussianCov Sz Sθ Szθ).submatrix Sum.inl Sum.inr = Szθ := rfl

/-- Lower-left block of `ProbabilityTheory.jointGaussianCov`. -/
@[simp]
theorem jointGaussianCov_submatrix_inr_inl (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ)
    (Szθ : Matrix ι κ ℝ) :
    (jointGaussianCov Sz Sθ Szθ).submatrix Sum.inr Sum.inl = Szθᵀ := rfl

/-- Lower-right block of `ProbabilityTheory.jointGaussianCov`. -/
@[simp]
theorem jointGaussianCov_submatrix_inr_inr (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ)
    (Szθ : Matrix ι κ ℝ) :
    (jointGaussianCov Sz Sθ Szθ).submatrix Sum.inr Sum.inr = Sθ := rfl

/-- Block-diagonal covariance `jointGaussianCov Sz Sθ 0` is positive semidefinite whenever both
diagonal blocks are positive semidefinite. -/
theorem posSemidef_jointGaussianCov_zero [Finite ι] [Finite κ]
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} (hSz : Sz.PosSemidef) (hSθ : Sθ.PosSemidef) :
    (jointGaussianCov Sz Sθ 0).PosSemidef := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext (i | k) (j | l) <;> simp [jointGaussianCov_def]
    · simpa [star_trivial] using hSz.isHermitian.apply i j
    · simpa [star_trivial] using hSθ.isHermitian.apply k l
  · have hquad : star x ⬝ᵥ (jointGaussianCov Sz Sθ 0).mulVec x =
        (x ∘ Sum.inl) ⬝ᵥ Sz.mulVec (x ∘ Sum.inl) +
          (x ∘ Sum.inr) ⬝ᵥ Sθ.mulVec (x ∘ Sum.inr) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial,
        jointGaussianCov_def]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.mul_sum]
    rw [hquad]
    exact add_nonneg (hSz.dotProduct_mulVec_nonneg _) (hSθ.dotProduct_mulVec_nonneg _)

/-- Block-diagonal covariance `jointGaussianCov Sz Sθ 0` is positive definite whenever both
diagonal blocks are positive definite. -/
theorem posDef_jointGaussianCov_zero [Finite ι] [Finite κ]
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} (hSz : Sz.PosDef) (hSθ : Sθ.PosDef) :
    (jointGaussianCov Sz Sθ 0).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hpsd : (jointGaussianCov Sz Sθ 0).PosSemidef :=
    posSemidef_jointGaussianCov_zero hSz.posSemidef hSθ.posSemidef
  rw [hpsd.posDef_iff_isUnit]
  have h0 : (0 : Matrix ι κ ℝ)ᵀ = 0 := Matrix.transpose_zero
  simpa [jointGaussianCov_def, h0] using
    (Matrix.isUnit_fromBlocks_zero₂₁ (A := Sz) (B := (0 : Matrix ι κ ℝ)) (D := Sθ)).mpr
      ⟨hSz.isUnit, hSθ.isUnit⟩

/-- Linear-regression joint covariance `jointGaussianCov (A * Sθ * Aᵀ + Sz) Sθ (A * Sθ)` is
positive semidefinite whenever `Sz` and `Sθ` are positive semidefinite. -/
theorem posSemidef_jointGaussianCov_linear [Finite ι] [Fintype κ]
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} (hSz : Sz.PosSemidef) (hSθ : Sθ.PosSemidef)
    (A : Matrix ι κ ℝ) :
    (jointGaussianCov (A * Sθ * Aᵀ + Sz) Sθ (A * Sθ)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 A 0 1
  have hdiag : (jointGaussianCov Sz Sθ 0).PosSemidef :=
    posSemidef_jointGaussianCov_zero hSz hSθ
  have hconj : L * jointGaussianCov Sz Sθ 0 * Lᴴ =
      jointGaussianCov (A * Sθ * Aᵀ + Sz) Sθ (A * Sθ) := by
    have hSθ_symm : Sθᵀ = Sθ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSθ.isHermitian.eq
    ext (i | k) (j | l) <;>
      simp [L, jointGaussianCov_def, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc,
        add_comm, hSθ_symm]
  rw [← hconj]
  exact hdiag.mul_mul_conjTranspose_same L

/-- Linear-regression joint covariance `jointGaussianCov (A * Sθ * Aᵀ + Sz) Sθ (A * Sθ)` is
positive definite whenever `Sz` and `Sθ` are positive definite. -/
theorem posDef_jointGaussianCov_linear [Finite ι] [Fintype κ]
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} (hSz : Sz.PosDef) (hSθ : Sθ.PosDef)
    (A : Matrix ι κ ℝ) :
    (jointGaussianCov (A * Sθ * Aᵀ + Sz) Sθ (A * Sθ)).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  have hpsd : (jointGaussianCov (A * Sθ * Aᵀ + Sz) Sθ (A * Sθ)).PosSemidef :=
    posSemidef_jointGaussianCov_linear hSz.posSemidef hSθ.posSemidef A
  rw [hpsd.posDef_iff_isUnit]
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 A 0 1
  have hL : IsUnit L :=
    (Matrix.isUnit_fromBlocks_zero₂₁ (A := (1 : Matrix ι ι ℝ)) (B := A)
      (D := (1 : Matrix κ κ ℝ))).mpr ⟨isUnit_one, isUnit_one⟩
  have hdiag : IsUnit (jointGaussianCov Sz Sθ 0) :=
    (posDef_jointGaussianCov_zero hSz hSθ).isUnit
  have hconj : L * jointGaussianCov Sz Sθ 0 * Lᴴ =
      jointGaussianCov (A * Sθ * Aᵀ + Sz) Sθ (A * Sθ) := by
    have hSθ_symm : Sθᵀ = Sθ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSθ.isHermitian.eq
    ext (i | k) (j | l) <;>
      simp [L, jointGaussianCov_def, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc,
        add_comm, hSθ_symm]
  rw [← hconj]
  exact (hL.mul hdiag).mul hL.star

end JointGaussianBlocks

/-! ### 3. Selection-normal measure and density -/

section SelectionNormalDef

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The **selection-normal distribution**
$\mathrm{SLCT\text{-}N}(\mu_z, \mu_\theta, S_z, S_\theta, S_{z\theta}, \mathcal{C})$
on $\mathbb{R}^\kappa$, defined as the conditional law $[\theta \mid z \in \mathcal{C}]$ when
$(z, \theta)$ is jointly multivariate Gaussian with mean $(\mu_z, \mu_\theta)$ and block
covariance `jointGaussianCov Sz Sθ Szθ`. -/
noncomputable def selectionNormalMeasure
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ κ) :=
  selectionDistribution
    (multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ))
    (fun x ↦ (EuclideanSpace.sumEquivProd x).2)
    (fun x ↦ (EuclideanSpace.sumEquivProd x).1) C

/-- Definitional equation for `ProbabilityTheory.selectionNormalMeasure`. -/
theorem selectionNormalMeasure_def
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) :
    selectionNormalMeasure μz μθ Sz Sθ Szθ C =
      selectionDistribution
        (multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ))
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2)
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) C := rfl

/-- Real-valued Lebesgue density of
$\mathrm{SLCT\text{-}N}(\mu_z, \mu_\theta, S_z, S_\theta, S_{z\theta}, \mathcal{C})$:
$$
  \phi_p(\theta; \mu_\theta, S_\theta) \,
  \frac{\bar\Phi_n\{\mathcal{C}; \mu_z + S_{z\theta}S_\theta^{-1}(\theta - \mu_\theta),
    S_z - S_{z\theta}S_\theta^{-1}S_{z\theta}'\}}
  {\bar\Phi_n(\mathcal{C}; \mu_z, S_z)}.
$$ -/
noncomputable def selectionNormalPDFReal
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) (θ : EuclideanSpace ℝ κ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal μθ Sθ θ *
    ((multivariateGaussian (μz + (Szθ * Sθ⁻¹).toEuclideanLin (θ - μθ))
        (Sz - Szθ * Sθ⁻¹ * Szθᵀ)).real C /
      (multivariateGaussian μz Sz).real C)

/-- `ℝ≥0∞`-valued Lebesgue density of `ProbabilityTheory.selectionNormalMeasure`. -/
noncomputable def selectionNormalPDF
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) (θ : EuclideanSpace ℝ κ) : ℝ≥0∞ :=
  ENNReal.ofReal (selectionNormalPDFReal μz μθ Sz Sθ Szθ C θ)

/-- Definitional equation for `ProbabilityTheory.selectionNormalPDFReal`. -/
theorem selectionNormalPDFReal_def
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) :
    selectionNormalPDFReal μz μθ Sz Sθ Szθ C = fun θ ↦
      TauCeti.Probability.multivariateGaussianPDFReal μθ Sθ θ *
        ((multivariateGaussian (μz + (Szθ * Sθ⁻¹).toEuclideanLin (θ - μθ))
            (Sz - Szθ * Sθ⁻¹ * Szθᵀ)).real C /
          (multivariateGaussian μz Sz).real C) := rfl

/-- Definitional equation for `ProbabilityTheory.selectionNormalPDF`. -/
theorem selectionNormalPDF_def
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) :
    selectionNormalPDF μz μθ Sz Sθ Szθ C = fun θ ↦
      ENNReal.ofReal (selectionNormalPDFReal μz μθ Sz Sθ Szθ C θ) := rfl

/-- `ProbabilityTheory.selectionNormalPDFReal` is everywhere nonnegative. -/
theorem selectionNormalPDFReal_nonneg
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) (θ : EuclideanSpace ℝ κ) :
    0 ≤ selectionNormalPDFReal μz μθ Sz Sθ Szθ C θ := by
  rw [selectionNormalPDFReal_def]
  exact mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μθ Sθ θ)
    (div_nonneg measureReal_nonneg measureReal_nonneg)

/-- `ProbabilityTheory.selectionNormalPDFReal` is Borel measurable for measurable `C`. -/
@[fun_prop]
theorem measurable_selectionNormalPDFReal
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C) :
    Measurable (selectionNormalPDFReal μz μθ Sz Sθ Szθ C) := by
  have hm : Measurable (fun θ : EuclideanSpace ℝ κ ↦
      μz + (Szθ * Sθ⁻¹).toEuclideanLin (θ - μθ)) := by
    have hlin : Continuous (Szθ * Sθ⁻¹).toEuclideanLin.toContinuousLinearMap :=
      (Szθ * Sθ⁻¹).toEuclideanLin.toContinuousLinearMap.continuous
    exact measurable_const.add (hlin.measurable.comp (measurable_id.sub measurable_const))
  have hlaw : Measurable (fun θ : EuclideanSpace ℝ κ ↦
      multivariateGaussian (μz + (Szθ * Sθ⁻¹).toEuclideanLin (θ - μθ))
        (Sz - Szθ * Sθ⁻¹ * Szθᵀ)) :=
    measurable_multivariateGaussian.comp (hm.prodMk measurable_const)
  have hreal : Measurable (fun θ : EuclideanSpace ℝ κ ↦
      (multivariateGaussian (μz + (Szθ * Sθ⁻¹).toEuclideanLin (θ - μθ))
        (Sz - Szθ * Sθ⁻¹ * Szθᵀ)).real C) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hC).comp hlaw)
  rw [selectionNormalPDFReal_def]
  exact (TauCeti.Probability.measurable_multivariateGaussianPDFReal μθ Sθ).mul
    (hreal.div_const _)

/-- `ProbabilityTheory.selectionNormalPDF` is Borel measurable for measurable `C`. -/
@[fun_prop]
theorem measurable_selectionNormalPDF
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C) :
    Measurable (selectionNormalPDF μz μθ Sz Sθ Szθ C) :=
  (measurable_selectionNormalPDFReal μz μθ Sz Sθ Szθ hC).ennreal_ofReal

private lemma map_fst_joint_multivariateGaussian
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) :
    (multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian μz Sz := by
  have h := TauCeti.Probability.map_comp_multivariateGaussian
    (jointGaussianMean μz μθ) hS (Sum.inl : ι → ι ⊕ κ)
  have hf : (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) =
      fun x ↦ (EuclideanSpace.sumEquivProd x).1 := by
    ext x i; rfl
  have hm : (WithLp.toLp 2 fun i : ι ↦ (jointGaussianMean μz μθ) (Sum.inl i)) = μz := by
    ext i; rfl
  rwa [hf, hm, jointGaussianCov_submatrix_inl_inl] at h

private lemma map_snd_joint_multivariateGaussian
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) :
    (multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian μθ Sθ := by
  have h := TauCeti.Probability.map_comp_multivariateGaussian
    (jointGaussianMean μz μθ) hS (Sum.inr : κ → ι ⊕ κ)
  have hf : (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ WithLp.toLp 2 fun k ↦ x (Sum.inr k)) =
      fun x ↦ (EuclideanSpace.sumEquivProd x).2 := by
    ext x k; rfl
  have hm : (WithLp.toLp 2 fun k : κ ↦ (jointGaussianMean μz μθ) (Sum.inr k)) = μθ := by
    ext k; rfl
  rwa [hf, hm, jointGaussianCov_submatrix_inr_inr] at h

private noncomputable abbrev jointFst (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.sumEquivProd x).1

private noncomputable abbrev jointSnd (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ κ :=
  (EuclideanSpace.sumEquivProd x).2

omit [DecidableEq ι] [DecidableEq κ] in
@[fun_prop]
private lemma measurable_jointFst : Measurable (jointFst (ι := ι) (κ := κ)) :=
  EuclideanSpace.sumEquivProd.continuous.measurable.fst

omit [DecidableEq ι] [DecidableEq κ] in
@[fun_prop]
private lemma measurable_jointSnd : Measurable (jointSnd (ι := ι) (κ := κ)) :=
  EuclideanSpace.sumEquivProd.continuous.measurable.snd

private lemma joint_preimage_fst_eq_marginal
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C) :
    multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)
        ((fun x ↦ (EuclideanSpace.sumEquivProd x).1) ⁻¹' C) =
      multivariateGaussian μz Sz C := by
  rw [← map_fst_joint_multivariateGaussian μz μθ hS,
    Measure.map_apply measurable_jointFst hC]

/-- If `(z, θ)` has joint multivariate Gaussian law on `EuclideanSpace ℝ (ι ⊕ κ)`, then
`selectionDistribution P θ z C` equals `selectionNormalMeasure μz μθ Sz Sθ Szθ C`. -/
theorem selectionNormalMeasure_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ ι} {θ : Ω → EuclideanSpace ℝ κ}
    {μz : EuclideanSpace ℝ ι} {μθ : EuclideanSpace ℝ κ}
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    {C : Set (EuclideanSpace ℝ ι)} (hθ : Measurable θ) (hz : Measurable z)
    (hC : MeasurableSet C)
    (hlaw : HasLaw (fun ω ↦ jointGaussianMean (z ω) (θ ω))
      (multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)) P) :
    selectionDistribution P θ z C = selectionNormalMeasure μz μθ Sz Sθ Szθ C := by
  rw [selectionNormalMeasure_def]
  apply selectionDistribution_congr_law hθ hz
    (EuclideanSpace.sumEquivProd.continuous.measurable.snd)
    (EuclideanSpace.sumEquivProd.continuous.measurable.fst) hC
  let φ : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    fun x ↦ ((EuclideanSpace.sumEquivProd x).1, (EuclideanSpace.sumEquivProd x).2)
  have hφ : Measurable φ :=
    (EuclideanSpace.sumEquivProd.continuous.measurable.fst).prodMk
      (EuclideanSpace.sumEquivProd.continuous.measurable.snd)
  have hpair : (fun ω ↦ (z ω, θ ω)) = φ ∘ fun ω ↦ jointGaussianMean (z ω) (θ ω) := by
    ext ω <;> simp [φ]
  rw [hpair, ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hlaw.aemeasurable]
  exact congrArg (Measure.map φ) hlaw.map_eq

/-- `selectionNormalMeasure` is a probability measure whenever the joint covariance is positive
semidefinite, `C` is measurable, and `(multivariateGaussian μz Sz).real C > 0`. -/
theorem isProbabilityMeasure_selectionNormalMeasure
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C) :
    IsProbabilityMeasure (selectionNormalMeasure μz μθ Sz Sθ Szθ C) := by
  rw [selectionNormalMeasure_def]
  exact isProbabilityMeasure_selectionDistribution _ _ (by
    rw [joint_preimage_fst_eq_marginal μz μθ hS hC]
    exact (ENNReal.toReal_pos_iff.mp hpos).1.ne')

/-- Conditioning a selection-normal distribution on `Set.univ` recovers the unconstrained
Gaussian marginal `multivariateGaussian μθ Sθ`. -/
@[simp]
theorem selectionNormalMeasure_univ
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) :
    selectionNormalMeasure μz μθ Sz Sθ Szθ Set.univ = multivariateGaussian μθ Sθ := by
  rw [selectionNormalMeasure_def, selectionDistribution_univ,
    map_snd_joint_multivariateGaussian μz μθ hS]

/-- When the cross-covariance block vanishes ($S_{z\theta} = 0$), the selection-normal
distribution reduces to the unconstrained Gaussian law `multivariateGaussian μθ Sθ`. -/
theorem selectionNormalMeasure_zero_crossCov
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ}
    (hS : (jointGaussianCov Sz Sθ 0).PosSemidef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C) :
    selectionNormalMeasure μz μθ Sz Sθ 0 C = multivariateGaussian μθ Sθ := by
  let P := multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ 0)
  have hind : IndepFun (jointFst (ι := ι) (κ := κ)) (jointSnd (ι := ι) (κ := κ)) P :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (jointGaussianMean μz μθ) hS).mpr (jointGaussianCov_submatrix_inl_inr Sz Sθ 0)
  have hZC : P (jointFst ⁻¹' C) ≠ 0 := by
    rw [joint_preimage_fst_eq_marginal μz μθ hS hC]
    exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  ext B hB
  rw [selectionNormalMeasure_def, selectionDistribution_apply P measurable_jointSnd
    measurable_jointFst hC hB,
    hind.measure_inter_preimage_eq_mul C B hC hB, ← mul_assoc,
    ENNReal.inv_mul_cancel hZC (measure_ne_top P _), one_mul,
    ← Measure.map_apply measurable_jointSnd hB, map_snd_joint_multivariateGaussian μz μθ hS]

/-- When $S \succ 0$, the Gaussian probability $\bar\Phi_n(\mathcal{C}; \mu, S)$ equals
the Lebesgue integral $\int_{\mathcal{C}} \phi_n(x; \mu, S)\,dx$. -/
theorem multivariateGaussian_real_eq_integral_pdf
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C) :
    (multivariateGaussian μ S).real C =
      ∫ x in C, TauCeti.Probability.multivariateGaussianPDFReal μ S x := by
  have hdens : multivariateGaussian μ S =
      volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S x) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
    simp only [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [hdens, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S))
    hC.nullMeasurableSet
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aemeasurable.restrict]

/-- **Selection-normal Lebesgue density theorem**: when the joint covariance is positive
semidefinite, $S_\theta \succ 0$, and $\bar\Phi_n(\mathcal{C}; \mu_z, S_z) > 0$,
`selectionNormalMeasure` is Lebesgue measure weighted by `selectionNormalPDF`. -/
theorem selectionNormalMeasure_eq_withDensity
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSθ : Sθ.PosDef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C) :
    selectionNormalMeasure μz μθ Sz Sθ Szθ C =
      volume.withDensity (selectionNormalPDF μz μθ Sz Sθ Szθ C) := by
  let m := jointGaussianMean μz μθ
  let S := jointGaussianCov Sz Sθ Szθ
  let P := multivariateGaussian m S
  have hfact := EuclideanSpace.map_snd_fst_multivariateGaussian m hS
  have hm_snd : (EuclideanSpace.sumEquivProd m).2 = μθ := rfl
  have hS_inr : S.submatrix Sum.inr Sum.inr = Sθ := rfl
  have hcond_eq : ∀ θ : EuclideanSpace ℝ κ,
      m.gaussianCondKernel S θ =
        multivariateGaussian (μz + (Szθ * Sθ⁻¹).toEuclideanLin (θ - μθ))
          (Sz - Szθ * Sθ⁻¹ * Szθᵀ) := by
    intro θ
    rw [EuclideanSpace.gaussianCondKernel_apply,
      EuclideanSpace.gaussianCondMean_of_posDef m (hS_inr ▸ hSθ) θ,
      Matrix.gaussianCondCov_of_posDef (hS_inr ▸ hSθ)]
    rfl
  ext B hB
  rw [selectionNormalMeasure_def, selectionDistribution_apply P measurable_jointSnd
    measurable_jointFst hC hB,
    withDensity_apply _ hB, joint_preimage_fst_eq_marginal μz μθ hS hC]
  have hinter : P (jointFst ⁻¹' C ∩ jointSnd ⁻¹' B) =
      (multivariateGaussian μθ Sθ ⊗ₘ m.gaussianCondKernel S) (B ×ˢ C) := by
    have hpre : jointFst ⁻¹' C ∩ jointSnd ⁻¹' B =
        (fun x ↦ (jointSnd x, jointFst x)) ⁻¹' (B ×ˢ C) := by
      ext x
      simp [and_comm]
    rw [hpre, ← Measure.map_apply (measurable_jointSnd.prodMk measurable_jointFst) (hB.prod hC),
      hfact, hm_snd, hS_inr]
  rw [hinter, Measure.compProd_apply_prod hB hC,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hSθ μθ,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (TauCeti.Probability.measurable_multivariateGaussianPDF μθ Sθ)
      ((m.gaussianCondKernel S).measurable_coe hC) hB]
  have hden_eq : (multivariateGaussian μz Sz C)⁻¹ =
      ENNReal.ofReal ((multivariateGaussian μz Sz).real C)⁻¹ := by
    rw [← ofReal_measureReal, ENNReal.ofReal_inv_of_pos hpos]
  have hmeas_prod : Measurable fun θ : EuclideanSpace ℝ κ ↦
      TauCeti.Probability.multivariateGaussianPDF μθ Sθ θ * m.gaussianCondKernel S θ C :=
    (TauCeti.Probability.measurable_multivariateGaussianPDF μθ Sθ).mul
      ((m.gaussianCondKernel S).measurable_coe hC)
  have h_eq : (∫⁻ θ in B,
      (TauCeti.Probability.multivariateGaussianPDF μθ Sθ *
        fun θ ↦ m.gaussianCondKernel S θ C) θ ∂volume) =
      ∫⁻ θ in B,
        TauCeti.Probability.multivariateGaussianPDF μθ Sθ θ *
          m.gaussianCondKernel S θ C ∂volume := rfl
  rw [h_eq, hden_eq, ← lintegral_const_mul _ hmeas_prod]
  refine setLIntegral_congr_fun hB fun θ _ ↦ ?_
  rw [hcond_eq θ, ← ofReal_measureReal, TauCeti.Probability.multivariateGaussianPDF_def,
    selectionNormalPDF_def, selectionNormalPDFReal_def]
  dsimp only
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μθ Sθ θ),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  congr 1
  ring

/-- A random vector with a selection-normal law ($S_\theta \succ 0$) admits a Lebesgue PDF. -/
theorem hasPDF_selectionNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : Ω → EuclideanSpace ℝ κ}
    {μz : EuclideanSpace ℝ ι} {μθ : EuclideanSpace ℝ κ}
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    {C : Set (EuclideanSpace ℝ ι)}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSθ : Sθ.PosDef)
    (hC : MeasurableSet C) (hpos : 0 < (multivariateGaussian μz Sz).real C)
    (hθ : HasLaw θ (selectionNormalMeasure μz μθ Sz Sθ Szθ C) P) :
    HasPDF θ P :=
  (by rwa [← selectionNormalMeasure_eq_withDensity μz μθ hS hSθ hC hpos] :
      HasLaw θ (volume.withDensity (selectionNormalPDF μz μθ Sz Sθ Szθ C)) P).hasPDF
    (measurable_selectionNormalPDF μz μθ Sz Sθ Szθ hC).aemeasurable

/-- The Lebesgue PDF of a selection-normal random vector ($S_\theta \succ 0$) agrees
almost everywhere with `selectionNormalPDF`. -/
theorem pdf_selectionNormalMeasure_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : Ω → EuclideanSpace ℝ κ}
    {μz : EuclideanSpace ℝ ι} {μθ : EuclideanSpace ℝ κ}
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    {C : Set (EuclideanSpace ℝ ι)}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSθ : Sθ.PosDef)
    (hC : MeasurableSet C) (hpos : 0 < (multivariateGaussian μz Sz).real C)
    (hθ : HasLaw θ (selectionNormalMeasure μz μθ Sz Sθ Szθ C) P) :
    pdf θ P =ᵐ[volume] selectionNormalPDF μz μθ Sz Sθ Szθ C :=
  (by rwa [← selectionNormalMeasure_eq_withDensity μz μθ hS hSθ hC hpos] :
      HasLaw θ (volume.withDensity (selectionNormalPDF μz μθ Sz Sθ Szθ C)) P).pdf_eq
    (measurable_selectionNormalPDF μz μθ Sz Sθ Szθ hC).aemeasurable

end SelectionNormalDef

/-! ### 4. Moment-generating function, determinacy, and linear-Gaussian closure -/

section SelectionNormalMGF

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma inner_jointGaussianMean_zero_left
    (s : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    ⟪jointGaussianMean (0 : EuclideanSpace ℝ ι) s, x⟫ =
      ⟪s, (EuclideanSpace.sumEquivProd x).2⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    jointGaussianMean_apply_inl, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, jointGaussianMean_apply_inr]
  rfl

private lemma inner_jointGaussianMean_zero_mean
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ) (s : EuclideanSpace ℝ κ) :
    ⟪jointGaussianMean (0 : EuclideanSpace ℝ ι) s, jointGaussianMean μz μθ⟫ = ⟪s, μθ⟫ := by
  rw [inner_jointGaussianMean_zero_left, sumEquivProd_jointGaussianMean]

private lemma toEuclideanCLM_jointGaussianCov_zero_left [DecidableEq ι] [DecidableEq κ]
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (s : EuclideanSpace ℝ κ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jointGaussianCov Sz Sθ Szθ)
        (jointGaussianMean (0 : EuclideanSpace ℝ ι) s) =
      jointGaussianMean (Szθ.toEuclideanLin s) (Sθ.toEuclideanLin s) := by
  ext (i | k)
  · simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, jointGaussianCov_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂]
  · simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, jointGaussianCov_def, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]

private lemma inner_jointGaussianMean_zero_cov [DecidableEq ι] [DecidableEq κ]
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (s : EuclideanSpace ℝ κ) :
    ⟪jointGaussianMean (0 : EuclideanSpace ℝ ι) s,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (jointGaussianCov Sz Sθ Szθ)
          (jointGaussianMean (0 : EuclideanSpace ℝ ι) s)⟫ =
      ⟪s, Sθ.toEuclideanLin s⟫ := by
  rw [toEuclideanCLM_jointGaussianCov_zero_left, inner_jointGaussianMean_zero_left,
    sumEquivProd_jointGaussianMean]

private lemma integrable_exp_inner_joint_multivariateGaussian [DecidableEq ι] [DecidableEq κ]
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (s : EuclideanSpace ℝ κ) :
    Integrable (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦
        Real.exp ⟪s, (EuclideanSpace.sumEquivProd x).2⟫)
      (multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)) := by
  have h1 := TauCeti.Probability.integrableExpSet_inner_multivariateGaussian
    (jointGaussianMean μz μθ) (jointGaussianMean (0 : EuclideanSpace ℝ ι) s)
    (jointGaussianCov Sz Sθ Szθ)
  have hmem : (1 : ℝ) ∈ integrableExpSet
      (fun x ↦ ⟪jointGaussianMean (0 : EuclideanSpace ℝ ι) s, x⟫)
      (multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)) := by
    rw [h1]
    exact Set.mem_univ 1
  simp only [integrableExpSet, Set.mem_ofPred_eq, one_mul,
    inner_jointGaussianMean_zero_left] at hmem
  exact hmem

/-- Every directional exponential `θ ↦ exp ⟪s, θ⟫` is integrable under `selectionNormalMeasure`. -/
theorem integrable_exp_inner_selectionNormalMeasure [DecidableEq ι] [DecidableEq κ]
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    (Sz : Matrix ι ι ℝ) (Sθ : Matrix κ κ ℝ) (Szθ : Matrix ι κ ℝ)
    (C : Set (EuclideanSpace ℝ ι)) (s : EuclideanSpace ℝ κ) :
    Integrable (fun θ : EuclideanSpace ℝ κ ↦ Real.exp ⟪s, θ⟫)
      (selectionNormalMeasure μz μθ Sz Sθ Szθ C) := by
  let P := multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)
  by_cases h0 : P (jointFst ⁻¹' C) = 0
  · rw [selectionNormalMeasure_def,
      selectionDistribution_eq_zero_of_measure_zero P jointSnd jointFst h0]
    exact integrable_zero_measure
  · have hintP : Integrable (fun x ↦ Real.exp ⟪s, jointSnd x⟫) P :=
      integrable_exp_inner_joint_multivariateGaussian μz μθ Sz Sθ Szθ s
    have hcond : Integrable (fun x ↦ Real.exp ⟪s, jointSnd x⟫)
        (ProbabilityTheory.cond P (jointFst ⁻¹' C)) := by
      rw [ProbabilityTheory.cond]
      exact hintP.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr h0)
    rw [selectionNormalMeasure_def, selectionDistribution_def]
    exact (integrable_map_measure (f := jointSnd) (g := fun θ ↦ Real.exp ⟪s, θ⟫) (by fun_prop)
      measurable_jointSnd.aemeasurable).mpr hcond

/-- **Selection-normal moment-generating function**: for any positive-semidefinite joint
covariance $\Sigma$, measurable $\mathcal{C}$ with $\bar\Phi_n(\mathcal{C}; \mu_z, S_z) > 0$,
and $s \in \mathbb{R}^\kappa$,
$$
  \mathbb{E}_{[\theta \mid z \in \mathcal{C}]}\!\left[\exp(\langle s, \theta \rangle)\right]
  = \exp\!\left(\langle s, \mu_\theta \rangle + \tfrac{1}{2}\langle s, S_\theta s \rangle\right)
    \frac{\bar\Phi_n(\mathcal{C}; \mu_z + S_{z\theta} s, S_z)}
      {\bar\Phi_n(\mathcal{C}; \mu_z, S_z)}.
$$ -/
theorem integral_exp_inner_selectionNormalMeasure [DecidableEq ι] [DecidableEq κ]
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C)
    (s : EuclideanSpace ℝ κ) :
    ∫ θ, Real.exp ⟪s, θ⟫ ∂(selectionNormalMeasure μz μθ Sz Sθ Szθ C) =
      Real.exp (⟪s, μθ⟫ + ⟪s, Sθ.toEuclideanLin s⟫ / 2) *
        ((multivariateGaussian (μz + Szθ.toEuclideanLin s) Sz).real C /
          (multivariateGaussian μz Sz).real C) := by
  let E := EuclideanSpace ℝ (ι ⊕ κ)
  let m := jointGaussianMean μz μθ
  let S := jointGaussianCov Sz Sθ Szθ
  let P := multivariateGaussian m S
  have hZC_eq : P (jointFst ⁻¹' C) = multivariateGaussian μz Sz C :=
    joint_preimage_fst_eq_marginal μz μθ hS hC
  have hZC : P (jointFst ⁻¹' C) ≠ 0 := by
    rw [hZC_eq]
    exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  have hint_res : IntegrableOn (fun x ↦ Real.exp ⟪s, jointSnd x⟫) (jointFst ⁻¹' C) P :=
    (integrable_exp_inner_joint_multivariateGaussian μz μθ Sz Sθ Szθ s).integrableOn
  have hstep1 : ∫ θ, Real.exp ⟪s, θ⟫ ∂(selectionNormalMeasure μz μθ Sz Sθ Szθ C) =
      (P.real (jointFst ⁻¹' C))⁻¹ * ∫ x in jointFst ⁻¹' C, Real.exp ⟪s, jointSnd x⟫ ∂P := by
    rw [selectionNormalMeasure_def, selectionDistribution_def,
      integral_map measurable_jointSnd.aemeasurable (f := fun θ ↦ Real.exp ⟪s, θ⟫) (by fun_prop),
      ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      Measure.real_def]
  have hlint_eq : ∫ x in jointFst ⁻¹' C, Real.exp ⟪s, jointSnd x⟫ ∂P =
      (∫⁻ x in jointFst ⁻¹' C, ENNReal.ofReal (Real.exp ⟪s, jointSnd x⟫) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint_res.aestronglyMeasurable]
  let R : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := CFC.sqrt S
  let s₀ : E := jointGaussianMean (0 : EuclideanSpace ℝ ι) s
  let v : E := Matrix.toEuclideanCLM (𝕜 := ℝ) R s₀
  let m' : E := jointGaussianMean (μz + Szθ.toEuclideanLin s) (μθ + Sθ.toEuclideanLin s)
  let T : E → E := fun w ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) R w
  let T' : E → E := fun u ↦ m' + Matrix.toEuclideanCLM (𝕜 := ℝ) R u
  have hT_meas : Measurable T := by fun_prop
  have hT'_meas : Measurable T' := by fun_prop
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hm'_eq : m + Matrix.toEuclideanCLM (𝕜 := ℝ) R v = m' := by
    have hRv : Matrix.toEuclideanCLM (𝕜 := ℝ) R v =
        Matrix.toEuclideanCLM (𝕜 := ℝ) S s₀ := by
      simp only [v, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hRR]
    rw [hRv, toEuclideanCLM_jointGaussianCov_zero_left]
    ext (i | k) <;> simp [m, m']
  have hT_shift : ∀ u : E, T (u + v) = T' u := by
    intro u
    simp only [T, T', ← hm'_eq]
    rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) R).map_add u v]
    abel
  have hR_symm : ∀ w : E, ⟪s₀, Matrix.toEuclideanCLM (𝕜 := ℝ) R w⟫ = ⟪v, w⟫ := by
    intro w
    have hR_apply : ∀ i j, R i j = R j i := by
      have h := (CFC.sqrt_nonneg S).isSelfAdjoint.isHermitian
      intro i j
      simpa [star_trivial] using h.apply j i
    dsimp only [E, v]
    simp only [Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toLpLin_apply, star_trivial, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hR_apply i j]
    ring
  have hv_norm : ‖v‖ ^ 2 = ⟪s, Sθ.toEuclideanLin s⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← hR_symm v]
    have hRv : Matrix.toEuclideanCLM (𝕜 := ℝ) R v =
        Matrix.toEuclideanCLM (𝕜 := ℝ) S s₀ := by
      simp only [v, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hRR]
    rw [hRv]
    exact inner_jointGaussianMean_zero_cov Sz Sθ Szθ s
  let d : ℝ := (Fintype.card (ι ⊕ κ) : ℝ)
  let c : ℝ := Real.exp (⟪s, μθ⟫ + ⟪s, Sθ.toEuclideanLin s⟫ / 2)
  have hmeas_g : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp ⟪s, jointSnd x⟫)) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp
        (continuous_const.inner EuclideanSpace.sumEquivProd.continuous.snd))).measurable
  have hmeas_dens : Measurable (fun w : E ↦
      ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖w‖ ^ 2 / 2))) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)))).measurable
  have hlint_val : ∫⁻ x in jointFst ⁻¹' C, ENNReal.ofReal (Real.exp ⟪s, jointSnd x⟫) ∂P =
      ENNReal.ofReal c * multivariateGaussian (μz + Szθ.toEuclideanLin s) Sz C := by
    have hP_def : P = (stdGaussian E).map T := rfl
    have hmeas_gT : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp ⟪s, jointSnd (T x)⟫)) :=
      hmeas_g.comp hT_meas
    rw [hP_def, setLIntegral_map (hC.preimage measurable_jointFst) hmeas_g hT_meas,
      TauCeti.Probability.stdGaussian_eq_withDensity,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (f := fun x : E ↦ ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖x‖ ^ 2 / 2)))
        (g := fun x : E ↦ ENNReal.ofReal (Real.exp ⟪s, jointSnd (T x)⟫))
        hmeas_dens hmeas_gT ((hC.preimage measurable_jointFst).preimage hT_meas)]
    have hpt : ∀ w : E,
        ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖w‖ ^ 2 / 2)) *
            ENNReal.ofReal (Real.exp ⟪s, jointSnd (T w)⟫) =
          ENNReal.ofReal c *
            ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖w - v‖ ^ 2 / 2)) := by
      intro w
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have hexp_inner : ⟪s, jointSnd (T w)⟫ = ⟪s, μθ⟫ + ⟪v, w⟫ := by
        rw [← inner_jointGaussianMean_zero_left]
        change ⟪s₀, m + Matrix.toEuclideanCLM (𝕜 := ℝ) R w⟫ = _
        rw [inner_add_right, inner_jointGaussianMean_zero_mean, hR_symm]
      have hquad : -‖w‖ ^ 2 / 2 + (⟪s, μθ⟫ + ⟪v, w⟫) =
          (⟪s, μθ⟫ + ⟪s, Sθ.toEuclideanLin s⟫ / 2) + (-‖w - v‖ ^ 2 / 2) := by
        rw [norm_sub_sq_real, real_inner_comm w v, hv_norm]
        ring
      calc (2 * π) ^ (-d / 2) * Real.exp (-‖w‖ ^ 2 / 2) * Real.exp ⟪s, jointSnd (T w)⟫
          = (2 * π) ^ (-d / 2) * (Real.exp (-‖w‖ ^ 2 / 2) * Real.exp (⟪s, μθ⟫ + ⟪v, w⟫)) := by
            rw [hexp_inner, mul_assoc]
        _ = (2 * π) ^ (-d / 2) * Real.exp (-‖w‖ ^ 2 / 2 + (⟪s, μθ⟫ + ⟪v, w⟫)) := by
            rw [← Real.exp_add]
        _ = (2 * π) ^ (-d / 2) *
              Real.exp ((⟪s, μθ⟫ + ⟪s, Sθ.toEuclideanLin s⟫ / 2) + (-‖w - v‖ ^ 2 / 2)) := by
            rw [hquad]
        _ = c * ((2 * π) ^ (-d / 2) * Real.exp (-‖w - v‖ ^ 2 / 2)) := by
            rw [Real.exp_add]
            dsimp only [c]
            ring
    simp only [Pi.mul_apply]
    rw [setLIntegral_congr_fun ((hC.preimage measurable_jointFst).preimage hT_meas) fun w _ ↦ hpt w,
      lintegral_const_mul _ (by fun_prop),
      ← lintegral_indicator ((hC.preimage measurable_jointFst).preimage hT_meas),
      ← lintegral_add_right_eq_self _ v]
    have hind_shift : ∀ u : E,
        (T ⁻¹' (jointFst ⁻¹' C)).indicator
            (fun w ↦ ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖w - v‖ ^ 2 / 2)))
            (u + v) =
          (T' ⁻¹' (jointFst ⁻¹' C)).indicator
            (fun u ↦ ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖u‖ ^ 2 / 2))) u := by
      intro u
      have hmem : u + v ∈ T ⁻¹' (jointFst ⁻¹' C) ↔ u ∈ T' ⁻¹' (jointFst ⁻¹' C) := by
        simp only [Set.mem_preimage, hT_shift]
      by_cases hu : u ∈ T' ⁻¹' (jointFst ⁻¹' C)
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu, add_sub_cancel_right]
      · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
    simp_rw [hind_shift]
    rw [lintegral_indicator ((hC.preimage measurable_jointFst).preimage hT'_meas)]
    have hmass : ∫⁻ u in T' ⁻¹' (jointFst ⁻¹' C),
        ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖u‖ ^ 2 / 2)) ∂volume =
          multivariateGaussian (μz + Szθ.toEuclideanLin s) Sz C := by
      have h1 : ∫⁻ u in T' ⁻¹' (jointFst ⁻¹' C),
          ENNReal.ofReal ((2 * π) ^ (-d / 2) * Real.exp (-‖u‖ ^ 2 / 2)) ∂volume =
            ∫⁻ _ in T' ⁻¹' (jointFst ⁻¹' C), (1 : ℝ≥0∞) ∂(stdGaussian E) := by
        rw [TauCeti.Probability.stdGaussian_eq_withDensity,
          setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) measurable_const
            ((hC.preimage measurable_jointFst).preimage hT'_meas)]
        simp only [Pi.mul_apply, mul_one]
        refine setLIntegral_congr_fun ((hC.preimage measurable_jointFst).preimage hT'_meas)
          fun u _ ↦ ?_
        dsimp only [d]
      rw [h1, setLIntegral_one, ← Measure.map_apply hT'_meas (hC.preimage measurable_jointFst)]
      have hT'_law : (stdGaussian E).map T' = multivariateGaussian m' S := rfl
      rw [hT'_law, joint_preimage_fst_eq_marginal (μz + Szθ.toEuclideanLin s)
        (μθ + Sθ.toEuclideanLin s) hS hC]
    rw [hmass]
  rw [hstep1, hlint_eq, hlint_val,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Measure.real_def, hZC_eq, ← Measure.real_def, ← Measure.real_def]
  ring

/-- The moment-generating function `mgf (fun θ ↦ ⟪s, θ⟫) (selectionNormalMeasure ...) 1`
equals the closed-form selection-normal MGF. -/
theorem mgf_inner_selectionNormalMeasure [DecidableEq ι] [DecidableEq κ]
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (hpos : 0 < (multivariateGaussian μz Sz).real C)
    (s : EuclideanSpace ℝ κ) :
    mgf (fun θ ↦ ⟪s, θ⟫) (selectionNormalMeasure μz μθ Sz Sθ Szθ C) 1 =
      Real.exp (⟪s, μθ⟫ + ⟪s, Sθ.toEuclideanLin s⟫ / 2) *
        ((multivariateGaussian (μz + Szθ.toEuclideanLin s) Sz).real C /
          (multivariateGaussian μz Sz).real C) := by
  simp only [mgf, one_mul]
  exact integral_exp_inner_selectionNormalMeasure μz μθ hS hC hpos s

/-- **Multivariate MGF determinacy**: two finite measures on a complete second-countable real
inner product space with matching directional exponential moments `∫ exp ⟪s, x⟫` are equal. -/
theorem _root_.MeasureTheory.Measure.ext_of_integral_exp_inner_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s : E, Integrable (fun x ↦ Real.exp ⟪s, x⟫) μ)
    (heq : ∀ s : E, ∫ x, Real.exp ⟪s, x⟫ ∂μ = ∫ x, Real.exp ⟪s, x⟫ ∂ν) :
    μ = ν := by
  refine Measure.ext_of_charFun ?_
  ext s
  have hinner_meas : Measurable (fun x : E ↦ ⟪x, s⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hμ_int : (0 : ℝ) ∈ interior (integrableExpSet id (μ.map (fun x : E ↦ ⟪x, s⟫))) := by
    have huniv : integrableExpSet id (μ.map (fun x : E ↦ ⟪x, s⟫)) = Set.univ := by
      ext t
      simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, Set.mem_univ, iff_true]
      rw [integrable_map_measure (by fun_prop) hinner_meas.aemeasurable]
      simpa [Function.comp_def, real_inner_comm, inner_smul_left] using hμ (t • s)
    rw [huniv, interior_univ]
    exact Set.mem_univ 0
  have hmgf : mgf id (μ.map (fun x : E ↦ ⟪x, s⟫)) =ᶠ[𝓝 0]
      mgf id (ν.map (fun x : E ↦ ⟪x, s⟫)) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [mgf, id_eq]
    rw [integral_map hinner_meas.aemeasurable (by fun_prop),
      integral_map hinner_meas.aemeasurable (by fun_prop)]
    simpa [real_inner_comm, inner_smul_left] using heq (t • s)
  have hcf := TauCeti.charFun_eq_of_mgf_eq hμ_int hmgf
  have hcf_μ : charFun μ s = charFun (μ.map (fun x : E ↦ ⟪x, s⟫)) 1 := by
    simpa using charFun_map_eq_charFun_map_inner_one (μ := μ) aemeasurable_id s
  have hcf_ν : charFun ν s = charFun (ν.map (fun x : E ↦ ⟪x, s⟫)) 1 := by
    simpa using charFun_map_eq_charFun_map_inner_one (μ := ν) aemeasurable_id s
  rw [hcf_μ, hcf_ν, hcf]

/-- **Multivariate MGF determinacy (`mgf` form)**: two finite measures on a complete
second-countable real inner product space with matching directional MGFs at `1` are equal. -/
theorem _root_.MeasureTheory.Measure.ext_of_mgf_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s : E, Integrable (fun x ↦ Real.exp ⟪s, x⟫) μ)
    (heq : ∀ s : E, mgf (fun x ↦ ⟪s, x⟫) μ 1 = mgf (fun x ↦ ⟪s, x⟫) ν 1) :
    μ = ν := by
  refine Measure.ext_of_integral_exp_inner_eq hμ fun s ↦ ?_
  simpa only [mgf, one_mul] using heq s

omit [Fintype ι] in
/-- Left-multiplication of the $\theta$-block by an arbitrary matrix
$A : \mathbb{R}^{\kappa' \times \kappa}$ preserves positive semidefiniteness of the joint Gaussian
covariance. -/
theorem posSemidef_jointGaussianCov_linear_left
    {κ' : Type*} [Finite ι] [Finite κ']
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (A : Matrix κ' κ ℝ) :
    (jointGaussianCov Sz (A * Sθ * Aᵀ) (Szθ * Aᵀ)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ'
  let M : Matrix (ι ⊕ κ') (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 0 A
  have hconj : M * jointGaussianCov Sz Sθ Szθ * Mᴴ =
      jointGaussianCov Sz (A * Sθ * Aᵀ) (Szθ * Aᵀ) := by
    ext (i | k) (j | l) <;>
      simp [M, jointGaussianCov_def, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  rw [← hconj]
  exact hS.mul_mul_conjTranspose_same M

/-- Linear transformations preserve the selection-normal family: if
$\theta \sim \mathrm{SLCT\text{-}N}$, then
$A\theta \sim \mathrm{SLCT\text{-}N}(\mu_z, A\mu_\theta, S_z, A S_\theta A', S_{z\theta} A',
\mathcal{C})$. -/
theorem selectionNormalMeasure_map_linear [DecidableEq ι] [DecidableEq κ]
    {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (μz : EuclideanSpace ℝ ι) (μθ : EuclideanSpace ℝ κ)
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef)
    {C : Set (EuclideanSpace ℝ ι)} (hC : MeasurableSet C)
    (A : Matrix κ' κ ℝ) :
    (selectionNormalMeasure μz μθ Sz Sθ Szθ C).map (fun θ ↦ A.toEuclideanLin θ) =
      selectionNormalMeasure μz (A.toEuclideanLin μθ) Sz (A * Sθ * Aᵀ) (Szθ * Aᵀ) C := by
  let M : Matrix (ι ⊕ κ') (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 0 A
  let P := multivariateGaussian (jointGaussianMean μz μθ) (jointGaussianCov Sz Sθ Szθ)
  have hA : Measurable (fun θ : EuclideanSpace ℝ κ ↦ A.toEuclideanLin θ) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [selectionNormalMeasure_def, selectionDistribution_map P jointFst C measurable_jointSnd hA]
  refine selectionNormalMeasure_eq_of_hasLaw (hA.comp measurable_jointSnd) measurable_jointFst hC ?_
  have hM_apply : ∀ x : EuclideanSpace ℝ (ι ⊕ κ),
      jointGaussianMean (jointFst x) (A.toEuclideanLin (jointSnd x)) =
        M.toEuclideanLin x + 0 := by
    intro x
    rw [add_zero]
    ext (i | k)
    · simp [M, jointFst, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    · simp [M, jointSnd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hM_mean : M.toEuclideanLin (jointGaussianMean μz μθ) + 0 =
      jointGaussianMean μz (A.toEuclideanLin μθ) := by
    simpa [jointFst, jointSnd] using (hM_apply (jointGaussianMean μz μθ)).symm
  have hM_cov : M * jointGaussianCov Sz Sθ Szθ * M.transpose =
      jointGaussianCov Sz (A * Sθ * Aᵀ) (Szθ * Aᵀ) := by
    ext (i | k) (j | l) <;>
      simp [M, jointGaussianCov_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.mul_assoc]
  have hM_meas : Measurable (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ M.toEuclideanLin x + 0) :=
    (M.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hcomp_eq :
      (fun ω ↦ jointGaussianMean (jointFst ω) (((fun θ ↦ A.toEuclideanLin θ) ∘ jointSnd) ω)) =
        fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ M.toEuclideanLin x + 0 := by
    funext x
    exact hM_apply x
  refine ⟨hcomp_eq ▸ hM_meas.aemeasurable, ?_⟩
  rw [hcomp_eq, TauCeti.Probability.map_affine_multivariateGaussian _ hS M 0, hM_mean, hM_cov]

/-- **Linear-Gaussian closure of selection-normal laws**: if
$\theta \sim \mathrm{SLCT\text{-}N}_{n, p}(\mu_z, \mu_\theta, S_z, S_\theta, S_{z\theta},
\mathcal{C})$ and $a \sim N_q(\mu_a, S_a)$ are independent, then $A\theta + a$ has law
$\mathrm{SLCT\text{-}N}_{n, q}(\mu_z, A\mu_\theta + \mu_a, S_z, A S_\theta A' + S_a,
S_{z\theta} A', \mathcal{C})$. -/
theorem hasLaw_linear_add_gaussian_of_selectionNormal [DecidableEq ι] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {θ : Ω → EuclideanSpace ℝ κ} {a : Ω → EuclideanSpace ℝ κ'}
    {μz : EuclideanSpace ℝ ι} {μθ : EuclideanSpace ℝ κ} {μa : EuclideanSpace ℝ κ'}
    {Sz : Matrix ι ι ℝ} {Sθ : Matrix κ κ ℝ} {Szθ : Matrix ι κ ℝ} {Sa : Matrix κ' κ' ℝ}
    {C : Set (EuclideanSpace ℝ ι)}
    (hS : (jointGaussianCov Sz Sθ Szθ).PosSemidef) (hSa : Sa.PosSemidef)
    (hC : MeasurableSet C) (hpos : 0 < (multivariateGaussian μz Sz).real C)
    (hθ : HasLaw θ (selectionNormalMeasure μz μθ Sz Sθ Szθ C) P)
    (ha : HasLaw a (multivariateGaussian μa Sa) P)
    (hind : IndepFun θ a P)
    (A : Matrix κ' κ ℝ) :
    HasLaw (fun ω ↦ A.toEuclideanLin (θ ω) + a ω)
      (selectionNormalMeasure μz (A.toEuclideanLin μθ + μa) Sz (A * Sθ * Aᵀ + Sa)
        (Szθ * Aᵀ) C) P := by
  let _ : IsProbabilityMeasure (selectionNormalMeasure μz μθ Sz Sθ Szθ C) :=
    isProbabilityMeasure_selectionNormalMeasure μz μθ hS hC hpos
  let _ : IsProbabilityMeasure P := hθ.isProbabilityMeasure
  have hS_lin : (jointGaussianCov Sz (A * Sθ * Aᵀ) (Szθ * Aᵀ)).PosSemidef :=
    posSemidef_jointGaussianCov_linear_left hS A
  have hS' : (jointGaussianCov Sz (A * Sθ * Aᵀ + Sa) (Szθ * Aᵀ)).PosSemidef := by
    have hsplit : jointGaussianCov Sz (A * Sθ * Aᵀ + Sa) (Szθ * Aᵀ) =
        jointGaussianCov Sz (A * Sθ * Aᵀ) (Szθ * Aᵀ) + jointGaussianCov 0 Sa 0 := by
      ext (i | k) (j | l) <;> simp [jointGaussianCov_def]
    rw [hsplit]
    exact hS_lin.add (posSemidef_jointGaussianCov_zero Matrix.PosSemidef.zero hSa)
  let ν := selectionNormalMeasure μz (A.toEuclideanLin μθ + μa) Sz (A * Sθ * Aᵀ + Sa)
    (Szθ * Aᵀ) C
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_selectionNormalMeasure _ _ hS' hC hpos
  let hA_cont : Continuous (fun x : EuclideanSpace ℝ κ ↦ A.toEuclideanLin x) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous
  let Aθ : Ω → EuclideanSpace ℝ κ' := fun ω ↦ A.toEuclideanLin (θ ω)
  have hAθ_law : HasLaw Aθ
      (selectionNormalMeasure μz (A.toEuclideanLin μθ) Sz (A * Sθ * Aᵀ) (Szθ * Aᵀ) C) P := by
    rw [← selectionNormalMeasure_map_linear μz μθ hS hC A]
    exact (hasLaw_map hA_cont.measurable.aemeasurable).comp hθ
  have hAθ : AEMeasurable Aθ P := hAθ_law.aemeasurable
  have ha_meas : AEMeasurable a P := ha.aemeasurable
  have hsum_meas : AEMeasurable (fun ω ↦ A.toEuclideanLin (θ ω) + a ω) P := hAθ.add ha_meas
  refine ⟨hsum_meas, Measure.ext_of_integral_exp_inner_eq (fun s ↦ ?_) (fun s ↦ ?_)⟩
  · rw [integrable_map_measure (by fun_prop) hsum_meas]
    let ψ : EuclideanSpace ℝ κ' → ℝ := fun y ↦ Real.exp ⟪s, y⟫
    have hψ : Measurable ψ :=
      Real.continuous_exp.measurable.comp (continuous_const.inner continuous_id).measurable
    let f : Ω → ℝ := fun ω ↦ ψ (Aθ ω)
    let g : Ω → ℝ := fun ω ↦ ψ (a ω)
    have hind_fg : IndepFun f g P := hind.comp (hψ.comp hA_cont.measurable) hψ
    have hf : Integrable f P := by
      have h1 := integrable_exp_inner_selectionNormalMeasure μz (A.toEuclideanLin μθ) Sz
        (A * Sθ * Aᵀ) (Szθ * Aᵀ) C s
      rw [← hAθ_law.map_eq] at h1
      exact (integrable_map_measure hψ.aestronglyMeasurable hAθ).mp h1
    have hg : Integrable g P := by
      have h1 : (1 : ℝ) ∈ integrableExpSet (fun y : EuclideanSpace ℝ κ' ↦ ⟪s, y⟫)
          (multivariateGaussian μa Sa) := by
        rw [TauCeti.Probability.integrableExpSet_inner_multivariateGaussian μa s Sa]
        exact Set.mem_univ 1
      simp only [integrableExpSet, Set.mem_ofPred_eq, one_mul, ← ha.map_eq] at h1
      exact (integrable_map_measure hψ.aestronglyMeasurable ha_meas).mp h1
    have hprod_eq : (fun ω ↦ Real.exp ⟪s, A.toEuclideanLin (θ ω) + a ω⟫) = f * g := by
      ext ω
      simp only [f, g, ψ, Aθ, Pi.mul_apply, inner_add_right, Real.exp_add]
    change Integrable (fun ω ↦ Real.exp ⟪s, A.toEuclideanLin (θ ω) + a ω⟫) P
    rw [hprod_eq]
    exact hind_fg.integrable_mul hf hg
  · rw [integral_map hsum_meas (by fun_prop)]
    let ψ : EuclideanSpace ℝ κ' → ℝ := fun y ↦ Real.exp ⟪s, y⟫
    have hψ : Measurable ψ :=
      Real.continuous_exp.measurable.comp (continuous_const.inner continuous_id).measurable
    let f : Ω → ℝ := fun ω ↦ ψ (Aθ ω)
    let g : Ω → ℝ := fun ω ↦ ψ (a ω)
    have hind_fg : IndepFun f g P := hind.comp (hψ.comp hA_cont.measurable) hψ
    have hsplit : ∀ ω : Ω, Real.exp ⟪s, A.toEuclideanLin (θ ω) + a ω⟫ = f ω * g ω := fun ω ↦ by
      simp only [f, g, ψ, Aθ, inner_add_right, Real.exp_add]
    simp_rw [hsplit]
    rw [hind_fg.integral_fun_mul_eq_mul_integral
      (hψ.aemeasurable.comp_aemeasurable hAθ).aestronglyMeasurable
      (hψ.aemeasurable.comp_aemeasurable ha_meas).aestronglyMeasurable]
    have hf_int : ∫ ω, f ω ∂P =
        Real.exp (⟪s, A.toEuclideanLin μθ⟫ + ⟪s, (A * Sθ * Aᵀ).toEuclideanLin s⟫ / 2) *
          ((multivariateGaussian (μz + (Szθ * Aᵀ).toEuclideanLin s) Sz).real C /
            (multivariateGaussian μz Sz).real C) := by
      have hmap : ∫ ω, f ω ∂P =
          ∫ y, Real.exp ⟪s, y⟫ ∂(P.map Aθ) :=
        (integral_map hAθ (f := fun y : EuclideanSpace ℝ κ' ↦ Real.exp ⟪s, y⟫) (by fun_prop)).symm
      rw [hmap, hAθ_law.map_eq]
      exact integral_exp_inner_selectionNormalMeasure μz (A.toEuclideanLin μθ) hS_lin hC hpos s
    have hg_int : ∫ ω, g ω ∂P = Real.exp (⟪s, μa⟫ + ⟪s, Sa.toEuclideanLin s⟫ / 2) := by
      have hmap : ∫ ω, g ω ∂P = ∫ y, Real.exp ⟪s, y⟫ ∂(P.map a) :=
        (integral_map ha_meas (f := fun y : EuclideanSpace ℝ κ' ↦ Real.exp ⟪s, y⟫)
          (by fun_prop)).symm
      rw [hmap, ha.map_eq]
      have hmgf := TauCeti.Probability.mgf_inner_multivariateGaussian μa s hSa 1
      simp only [mgf, one_mul] at hmgf
      rw [hmgf]
      congr 2
      ring
    rw [hf_int, hg_int, integral_exp_inner_selectionNormalMeasure _ _ hS' hC hpos s]
    have hlin_add : (A * Sθ * Aᵀ + Sa).toEuclideanLin s =
        (A * Sθ * Aᵀ).toEuclideanLin s + Sa.toEuclideanLin s := by
      ext k
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hlin_add, inner_add_right, inner_add_right]
    have hexp_eq :
        Real.exp (⟪s, A.toEuclideanLin μθ⟫ + ⟪s, (A * Sθ * Aᵀ).toEuclideanLin s⟫ / 2) *
          Real.exp (⟪s, μa⟫ + ⟪s, Sa.toEuclideanLin s⟫ / 2) =
        Real.exp (⟪s, A.toEuclideanLin μθ⟫ + ⟪s, μa⟫ +
          (⟪s, (A * Sθ * Aᵀ).toEuclideanLin s⟫ + ⟪s, Sa.toEuclideanLin s⟫) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (⟪s, A.toEuclideanLin μθ⟫ + ⟪s, (A * Sθ * Aᵀ).toEuclideanLin s⟫ / 2) *
          ((multivariateGaussian (μz + (Szθ * Aᵀ).toEuclideanLin s) Sz).real C /
            (multivariateGaussian μz Sz).real C) *
          Real.exp (⟪s, μa⟫ + ⟪s, Sa.toEuclideanLin s⟫ / 2) =
        (Real.exp (⟪s, A.toEuclideanLin μθ⟫ + ⟪s, (A * Sθ * Aᵀ).toEuclideanLin s⟫ / 2) *
          Real.exp (⟪s, μa⟫ + ⟪s, Sa.toEuclideanLin s⟫ / 2)) *
          ((multivariateGaussian (μz + (Szθ * Aᵀ).toEuclideanLin s) Sz).real C /
            (multivariateGaussian μz Sz).real C) := by ring
      _ = _ := by rw [hexp_eq]

end SelectionNormalMGF

end ProbabilityTheory
