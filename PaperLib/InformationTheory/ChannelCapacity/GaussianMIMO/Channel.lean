module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Support
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Complex Gaussian MIMO Channels and Instantaneous Dispersion

This module develops the mathematical foundations of coherent complex Gaussian multiple-input
multiple-output (MIMO) wireless channels under standard Lean axioms:

1. **Complex Gaussian channel matrix ensemble**
   (`PaperLib.InformationTheory.complexGaussianMatrixMeasure`): defined as the pushforward of
   `TauCeti.Probability.properComplexGaussianMeasure 0 1` on `Fin nR × Fin nT → ℂ` to
   `Matrix (Fin nR) (Fin nT) ℂ`, establishing probability normalization, product-measure
   factorization, i.i.d. standard proper complex Gaussian entry laws, conjugate-transpose
   symmetry, and strict positivity on every nonempty open set via
   `TauCeti.Probability.support_properComplexGaussianMeasure`.
2. **Instantaneous MIMO capacity, dispersion, and spectral bounds**:
   `PaperLib.InformationTheory.mimoInstCapacityNats`,
   `PaperLib.InformationTheory.mimoInstCapacity`,
   `PaperLib.InformationTheory.mimoInstDispersionNats`, and
   `PaperLib.InformationTheory.mimoInstDispersion` for `Γ : Matrix (Fin nR) (Fin nR) ℂ`, with
   `1 ≤ Complex.re (1 + Γ).det`, spectral eigenvalue expansions via
   `Matrix.IsHermitian.spectral_theorem`, nonnegativity, uniform dispersion upper bounds
   `mimoInstDispersionNats Γ ≤ nR` and
   `mimoInstDispersion Γ ≤ nR * (Real.logb 2 (Real.exp 1)) ^ 2`, and Weinstein–Aronszajn
   symmetry `mimoInstCapacity (c • (H * Hᴴ)) = mimoInstCapacity (c • (Hᴴ * H))`.
3. **Information-density bridge** (`PaperLib.InformationTheory.mimoInfoDensityNats`):
   for `Y = A *ᵥ X + W` with independent `X ~ CN(0, I_{nT})` and `W ~ CN(0, I_{nR})` and
   `Γ = A * Aᴴ`, proving that the Gaussian log-likelihood ratio expectation equals
   `mimoInstCapacityNats Γ` and its expected conditional variance given `X` equals
   `mimoInstDispersionNats Γ`.

## Main results

* `PaperLib.InformationTheory.properComplexGaussianMeasure_zero_one_eq_pi`: product-measure
  factorization of `properComplexGaussianMeasure (0 : ι → ℂ) 1`.
* `PaperLib.InformationTheory.iIndepFun_apply_complexGaussianMatrixMeasure`: mutual independence
  of the entries of `complexGaussianMatrixMeasure nR nT`.
* `PaperLib.InformationTheory.measure_pos_of_nonempty_isOpen_complexGaussianMatrixMeasure`: strict
  positivity of `complexGaussianMatrixMeasure nR nT` on nonempty open sets.
* `PaperLib.InformationTheory.map_conjTranspose_complexGaussianMatrixMeasure`:
  conjugate-transpose invariance `(complexGaussianMatrixMeasure nR nT).map Matrix.conjTranspose =`
  `complexGaussianMatrixMeasure nT nR`.
* `PaperLib.InformationTheory.mimoInstCapacityNats_eq_sum_eigenvalues` and
  `PaperLib.InformationTheory.mimoInstDispersionNats_eq_sum_eigenvalues`: eigenvalue expansions for
  instantaneous MIMO capacity and dispersion.
* `PaperLib.InformationTheory.mimoInstDispersionNats_le` and
  `PaperLib.InformationTheory.mimoInstDispersion_le`: uniform upper bounds on instantaneous MIMO
  dispersion.
* `PaperLib.InformationTheory.det_one_add_mul_comm` and
  `PaperLib.InformationTheory.mimoInstCapacity_smul_mul_conjTranspose`: Weinstein–Aronszajn
  symmetry.
* `PaperLib.InformationTheory.integral_mimoInfoDensityNats_eq`,
  `PaperLib.InformationTheory.integral_variance_mimoInfoDensityNats_eq`, and
  `PaperLib.InformationTheory.integral_condVar_mimoInfoDensityNats_eq`: expectation and
  conditional variance of the complex Gaussian MIMO information density.

## References

* E. Telatar, *Capacity of multi-antenna Gaussian channels*, European Transactions on
  Telecommunications 10 (1999), 585–595.
* D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University Press,
  2005, Chapters 7–8 and Appendix A.
* W. Yang, G. Durisi, T. Koch, and Y. Polyanskiy, *Quasi-static multiple-antenna fading channels at
  finite blocklength*, IEEE Transactions on Information Theory 60 (2014), 4232–4265.
* Wenchi Cheng, Jingqing Wang, Zhuohui Yao, Wei Zhang, *Fundamental for Delay and Reliability
  Guarantees for Emergency UAV*, arXiv:2604.18595 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal Filter InnerProductSpace Matrix NNReal Topology

namespace PaperLib.InformationTheory

/-! ### 1. Complex Gaussian Channel Matrix Ensemble -/

private def matrixOfCurryHomeomorph (nR nT : ℕ) :
    (Fin nR × Fin nT → ℂ) ≃ₜ Matrix (Fin nR) (Fin nT) ℂ where
  toFun := Matrix.of ∘ Equiv.curry (Fin nR) (Fin nT) ℂ
  invFun G p := G p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_matrix fun i j ↦ continuous_apply (i, j)
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

/-- The i.i.d. standard proper complex Gaussian channel matrix ensemble
`CN(0, I_{nR} ⊗ I_{nT})` on `Matrix (Fin nR) (Fin nT) ℂ`, defined as the pushforward of
`TauCeti.Probability.properComplexGaussianMeasure 0 1` along
`Matrix.of ∘ Equiv.curry (Fin nR) (Fin nT) ℂ`. -/
def complexGaussianMatrixMeasure (nR nT : ℕ) : Measure (Matrix (Fin nR) (Fin nT) ℂ) :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map
    (Matrix.of ∘ Equiv.curry (Fin nR) (Fin nT) ℂ)

/-- Definitional expansion of `complexGaussianMatrixMeasure`. -/
theorem complexGaussianMatrixMeasure_def (nR nT : ℕ) :
    complexGaussianMatrixMeasure nR nT =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map
        (Matrix.of ∘ Equiv.curry (Fin nR) (Fin nT) ℂ) := by rfl

/-- `complexGaussianMatrixMeasure nR nT` is a Borel probability measure. -/
instance instIsProbabilityMeasureComplexGaussianMatrixMeasure (nR nT : ℕ) :
    IsProbabilityMeasure (complexGaussianMatrixMeasure nR nT) := by
  rw [complexGaussianMatrixMeasure_def]
  change IsProbabilityMeasure
    ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map
      (matrixOfCurryHomeomorph nR nT))
  infer_instance

/-- Each entry of a matrix distributed according to `complexGaussianMatrixMeasure nR nT` has the
one-dimensional standard proper complex Gaussian law. -/
theorem map_finOne_apply_complexGaussianMatrixMeasure (nR nT : ℕ) (i : Fin nR) (j : Fin nT) :
    (complexGaussianMatrixMeasure nR nT).map (fun G (_ : Fin 1) ↦ G i j) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1 := by
  rw [complexGaussianMatrixMeasure_def]
  change ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map
      (matrixOfCurryHomeomorph nR nT)).map (fun G (_ : Fin 1) ↦ G i j) = _
  rw [Measure.map_map (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
    (matrixOfCurryHomeomorph nR nT).continuous.measurable,
    show (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ fun (_ : Fin 1) ↦ G i j) ∘
        (matrixOfCurryHomeomorph nR nT) =
      fun z : Fin nR × Fin nT → ℂ ↦ z ∘ (fun _ : Fin 1 ↦ (i, j)) from rfl,
    TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 Matrix.PosSemidef.one]
  congr 1; ext a b; fin_cases a; fin_cases b; simp

/-- Each scalar entry `G i j` under `complexGaussianMatrixMeasure nR nT` has the standard complex
Gaussian law `(properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)`. -/
@[simp]
theorem map_apply_complexGaussianMatrixMeasure (nR nT : ℕ) (i : Fin nR) (j : Fin nT) :
    (complexGaussianMatrixMeasure nR nT).map (fun G ↦ G i j) =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
        (fun w ↦ w 0) := by
  rw [show (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G i j) =
      (fun w : Fin 1 → ℂ ↦ w 0) ∘ (fun G (_ : Fin 1) ↦ G i j) from rfl,
    ← Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ ↦ Matrix.measurable_apply),
    map_finOne_apply_complexGaussianMatrixMeasure]

/-- Standard proper complex Gaussian measure `properComplexGaussianMeasure (0 : ι → ℂ) 1` factors
as the product measure of independent one-dimensional standard complex Gaussian coordinates. -/
theorem properComplexGaussianMeasure_zero_one_eq_pi (ι : Type*)
    [Fintype ι] [DecidableEq ι] :
    TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
      Measure.pi (fun _ : ι ↦
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
          (fun w ↦ w 0)) := by
  have hS := (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff
    (1 : Matrix ι ι ℂ)).2 Matrix.PosSemidef.one
  let μ := multivariateGaussian (TauCeti.complexToRealEuclidean ι 0)
    (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ))
  let X : ι → Bool → EuclideanSpace ℝ (ι ⊕ ι) → ℝ :=
    fun i b x ↦ bif b then x (Sum.inr i) else x (Sum.inl i)
  have hX_gauss : HasGaussianLaw (fun x i b ↦ X i b x) μ := by
    convert (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun b ↦
        bif b then EuclideanSpace.proj (Sum.inr i) else EuclideanSpace.proj (Sum.inl i)) using 1
    ext x i b; cases b <;> rfl
  have hX_ind : iIndepFun (fun i x b ↦ X i b x) μ := by
    refine hX_gauss.iIndepFun_of_covariance_eval fun i j hij b c ↦ ?_
    cases b <;> cases c
    · simpa [X, μ, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inl i) (Sum.inl j)
    · simpa [X, μ, TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inl i) (Sum.inr j)
    · simpa [X, μ, TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inr i) (Sum.inl j)
    · simpa [X, μ, TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
        Matrix.one_apply, hij] using covariance_eval_multivariateGaussian
          (μ := TauCeti.complexToRealEuclidean ι 0) hS (Sum.inr i) (Sum.inr j)
  let combine : (Bool → ℝ) → ℂ := fun u ↦ (u false : ℂ) + (u true : ℂ) * Complex.I
  have hlaw_μ (i : ι) :
      HasLaw (fun x ↦ combine (fun b ↦ X i b x))
        ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
          (fun w ↦ w 0)) μ := by
    rw [show (fun x ↦ combine (fun b ↦ X i b x)) =
      (fun z : ι → ℂ ↦ z i) ∘ (TauCeti.complexToRealEuclidean ι).symm by
        ext x; simp [combine, X, TauCeti.complexToRealEuclidean_symm_apply]]
    refine ⟨((measurable_pi_apply i).comp
      (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable).aemeasurable, ?_⟩
    have hc := TauCeti.Probability.map_comp_properComplexGaussianMeasure
      (0 : ι → ℂ) Matrix.PosSemidef.one (fun _ : Fin 1 ↦ i)
    rw [show (0 : ι → ℂ) ∘ (fun _ : Fin 1 ↦ i) = 0 from rfl,
      show (1 : Matrix ι ι ℂ).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) = 1 by
        ext a b; fin_cases a; fin_cases b; simp] at hc
    rw [← Measure.map_map (measurable_pi_apply i)
      (TauCeti.complexToRealEuclidean ι).symm.continuous.measurable,
      ← TauCeti.Probability.properComplexGaussianMeasure_def (0 : ι → ℂ) (1 : Matrix ι ι ℂ),
      ← hc, Measure.map_map (measurable_pi_apply 0) (by fun_prop)]; rfl
  have hpi := ((hX_ind.comp (fun _ ↦ combine) (fun _ ↦ by fun_prop)).hasLaw_pi hlaw_μ).map_eq
  rw [show (fun x i ↦ combine (fun b ↦ X i b x)) = (TauCeti.complexToRealEuclidean ι).symm by
    ext x i; simp [combine, X, TauCeti.complexToRealEuclidean_symm_apply]] at hpi
  exact (TauCeti.Probability.properComplexGaussianMeasure_def
    (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).trans hpi

/-- The entries `(i, j) : Fin nR × Fin nT` of `complexGaussianMatrixMeasure nR nT` are mutually
independent. -/
theorem iIndepFun_apply_complexGaussianMatrixMeasure (nR nT : ℕ) :
    iIndepFun (fun (ij : Fin nR × Fin nT) (G : Matrix (Fin nR) (Fin nT) ℂ) ↦ G ij.1 ij.2)
      (complexGaussianMatrixMeasure nR nT) := by
  let ν := (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)
  have hind := iIndepFun_pi (fun _ : Fin nR × Fin nT ↦ (aemeasurable_id : AEMeasurable id ν))
  rw [← properComplexGaussianMeasure_zero_one_eq_pi (Fin nR × Fin nT)] at hind
  let φ := matrixOfCurryHomeomorph nR nT
  have hmeas_ij (ij : Fin nR × Fin nT) :
      Measurable (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G ij.1 ij.2) :=
    (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s f' hf'; rw [complexGaussianMatrixMeasure_def]
  change ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map φ)
      (⋂ ij ∈ s, (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G ij.1 ij.2) ⁻¹' f' ij) =
    ∏ ij ∈ s, ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map
      φ) ((fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G ij.1 ij.2) ⁻¹' f' ij)
  have hinter_meas :
      MeasurableSet (⋂ ij ∈ s, (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G ij.1 ij.2) ⁻¹' f' ij) :=
    MeasurableSet.biInter s.countable_toSet fun ij hij ↦ hmeas_ij ij (hf' ij hij)
  have hpre_inter :
      φ ⁻¹' (⋂ ij ∈ s, (fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G ij.1 ij.2) ⁻¹' f' ij) =
        ⋂ ij ∈ s, (fun z : Fin nR × Fin nT → ℂ ↦ z ij) ⁻¹' f' ij := by
    ext z; simp [φ, matrixOfCurryHomeomorph]
  have hind_s :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1)
          (⋂ ij ∈ s, (fun z : Fin nR × Fin nT → ℂ ↦ z ij) ⁻¹' f' ij) =
        ∏ ij ∈ s, (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1)
          ((fun z : Fin nR × Fin nT → ℂ ↦ z ij) ⁻¹' f' ij) :=
    hind s hf'
  rw [Measure.map_apply φ.continuous.measurable hinter_meas, hpre_inter, hind_s]
  refine Finset.prod_congr rfl fun ij hij ↦ ?_
  have hsingle_meas :
      MeasurableSet ((fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G ij.1 ij.2) ⁻¹' f' ij) :=
    hmeas_ij ij (hf' ij hij)
  have hpre_single :
      φ ⁻¹' ((fun G : Matrix (Fin nR) (Fin nT) ℂ ↦ G ij.1 ij.2) ⁻¹' f' ij) =
        (fun z : Fin nR × Fin nT → ℂ ↦ z ij) ⁻¹' f' ij := rfl
  rw [Measure.map_apply φ.continuous.measurable hsingle_meas, hpre_single]

/-- Every nonempty open set of complex `nR × nT` matrices has strictly positive measure under
`complexGaussianMatrixMeasure nR nT`. -/
theorem measure_pos_of_nonempty_isOpen_complexGaussianMatrixMeasure {nR nT : ℕ}
    {U : Set (Matrix (Fin nR) (Fin nT) ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < complexGaussianMatrixMeasure nR nT U := by
  obtain ⟨G₀, hG₀⟩ := hne
  have hsupp0 : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ)
      1).support = Set.univ := by
    rw [TauCeti.Probability.support_properComplexGaussianMeasure Matrix.PosSemidef.one 0]
    ext z; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact ⟨(2 : ℝ) • (TauCeti.complexToRealEuclidean _ z - TauCeti.complexToRealEuclidean _ 0),
      by ext a; simp [TauCeti.Probability.complexGaussianRealCovariance_def]⟩
  have hsupp : (complexGaussianMatrixMeasure nR nT).support = Set.univ := by
    rw [complexGaussianMatrixMeasure_def]
    change ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR × Fin nT → ℂ) 1).map
      (matrixOfCurryHomeomorph nR nT)).support = Set.univ
    rw [Measure.support_map_homeomorph, hsupp0, Set.image_univ,
      (matrixOfCurryHomeomorph nR nT).surjective.range_eq]
  by_contra h0
  have hnot : G₀ ∉ (complexGaussianMatrixMeasure nR nT).support :=
    Measure.notMem_support_iff_exists.mpr
      ⟨U, hU.mem_nhds hG₀, le_antisymm (not_lt.mp h0) zero_le⟩
  rw [hsupp] at hnot
  exact hnot (Set.mem_univ G₀)

private theorem continuous_conjTranspose (nR nT : ℕ) :
    Continuous (Matrix.conjTranspose :
      Matrix (Fin nR) (Fin nT) ℂ → Matrix (Fin nT) (Fin nR) ℂ) :=
  continuous_matrix fun i j ↦ continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

/-- Pushing forward `complexGaussianMatrixMeasure nR nT` along conjugate transpose yields
`complexGaussianMatrixMeasure nT nR`. -/
theorem map_conjTranspose_complexGaussianMatrixMeasure (nR nT : ℕ) :
    (complexGaussianMatrixMeasure nR nT).map Matrix.conjTranspose =
      complexGaussianMatrixMeasure nT nR := by
  have hstar_std :
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
        (fun w ↦ w 0)).map star =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0) := by
    let e : ℂ ≃ᵐ ℝ × ℝ :=
      { toFun := fun z ↦ (z.re, z.im)
        invFun := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
        left_inv := fun z ↦ by apply Complex.ext <;> simp
        right_inv := fun p ↦ by ext <;> simp
        measurable_toFun := Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable
        measurable_invFun := ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable }
    apply e.map_measurableEquiv_injective
    rw [Measure.map_map e.measurable continuous_star.measurable]
    have hreim := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0
    simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero,
      Matrix.one_apply_eq, Complex.one_re] at hreim
    have h1 : ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
        (fun w ↦ w 0)).map e =
        (gaussianReal 0 ((1 : ℝ) / 2).toNNReal).prod (gaussianReal 0 ((1 : ℝ) / 2).toNNReal) := by
      rw [Measure.map_map e.measurable (measurable_pi_apply 0)]; exact hreim
    have hneg_gauss :
        (gaussianReal (0 : ℝ) ((1 : ℝ) / 2).toNNReal).map Neg.neg =
          gaussianReal (0 : ℝ) ((1 : ℝ) / 2).toNNReal := by
      have h : HasLaw (-id) (gaussianReal (-0) ((1 : ℝ) / 2).toNNReal)
          (gaussianReal (0 : ℝ) ((1 : ℝ) / 2).toNNReal) :=
        gaussianReal_neg HasLaw.id
      have heq :
          (gaussianReal (0 : ℝ) ((1 : ℝ) / 2).toNNReal).map Neg.neg =
            gaussianReal (-0) ((1 : ℝ) / 2).toNNReal := h.map_eq
      simp only [neg_zero] at heq
      exact heq
    rw [h1, show (e ∘ star) = (fun p : ℝ × ℝ ↦ (p.1, -p.2)) ∘ e by ext z <;> simp [e],
      ← Measure.map_map (by fun_prop) e.measurable, h1,
      show (fun p : ℝ × ℝ ↦ (p.1, -p.2)) = Prod.map id Neg.neg by ext p <;> rfl,
      ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id, hneg_gauss]
  let ν := (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)
  have hstar_std' : ν.map (fun w : ℂ ↦ star w) = ν := hstar_std
  have hpi1 : complexGaussianMatrixMeasure nR nT =
      (Measure.pi fun _ : Fin nR × Fin nT ↦ ν).map (matrixOfCurryHomeomorph nR nT) := by
    rw [complexGaussianMatrixMeasure_def, properComplexGaussianMeasure_zero_one_eq_pi]; rfl
  have hpi2 : complexGaussianMatrixMeasure nT nR =
      (Measure.pi fun _ : Fin nT × Fin nR ↦ ν).map (matrixOfCurryHomeomorph nT nR) := by
    rw [complexGaussianMatrixMeasure_def, properComplexGaussianMeasure_zero_one_eq_pi]; rfl
  rw [hpi1, hpi2, Measure.map_map (continuous_conjTranspose nR nT).measurable
    (matrixOfCurryHomeomorph nR nT).continuous.measurable]
  let swap : (Fin nR × Fin nT → ℂ) → (Fin nT × Fin nR → ℂ) := fun z p ↦ star (z (p.2, p.1))
  rw [show Matrix.conjTranspose ∘ (matrixOfCurryHomeomorph nR nT) =
      (matrixOfCurryHomeomorph nT nR) ∘ swap by ext z i j; simp [matrixOfCurryHomeomorph, swap],
    ← Measure.map_map (matrixOfCurryHomeomorph nT nR).continuous.measurable (by fun_prop)]
  congr 1
  let eSwap : Fin nR × Fin nT ≃ Fin nT × Fin nR := Equiv.prodComm (Fin nR) (Fin nT)
  have hswap_eq : swap = (fun z : Fin nT × Fin nR → ℂ ↦ fun p ↦ star (z p)) ∘
      (fun z : Fin nR × Fin nT → ℂ ↦ z ∘ eSwap.symm) := rfl
  rw [hswap_eq, ← Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map (fun z p ↦ star (z p))
      (Measure.map (⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) eSwap))
        (Measure.pi fun _ : Fin nR × Fin nT ↦ ν)) = Measure.pi fun _ : Fin nT × Fin nR ↦ ν
  rw [(measurePreserving_piCongrLeft (fun _ : Fin nT × Fin nR ↦ ν) eSwap).map_eq,
    Measure.pi_map_pi (μ := fun _ : Fin nT × Fin nR ↦ ν) (f := fun _ (w : ℂ) ↦ star w)
      (fun _ ↦ continuous_star.measurable.aemeasurable)]
  simp only [hstar_std']

/-! ### 2. Instantaneous MIMO Capacity, Dispersion, and Spectral Bounds -/

/-- Instantaneous MIMO mutual information / capacity in nats for post-processing SNR matrix
`Γ : Matrix (Fin nR) (Fin nR) ℂ`, defined by `Real.log (Complex.re (1 + Γ).det)`. -/
def mimoInstCapacityNats {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) : ℝ :=
  Real.log (Complex.re (1 + Γ).det)

/-- Instantaneous MIMO mutual information / capacity in bits for post-processing SNR matrix
`Γ : Matrix (Fin nR) (Fin nR) ℂ`, defined by `Real.logb 2 (Complex.re (1 + Γ).det)`. -/
def mimoInstCapacity {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) : ℝ :=
  Real.logb 2 (Complex.re (1 + Γ).det)

/-- Instantaneous MIMO channel dispersion in nats^2 for post-processing SNR matrix
`Γ : Matrix (Fin nR) (Fin nR) ℂ`, defined by `Complex.re (Matrix.trace (1 - (1 + Γ)⁻¹ ^ 2))`. -/
def mimoInstDispersionNats {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) : ℝ :=
  Complex.re (Matrix.trace (1 - (1 + Γ)⁻¹ ^ 2))

/-- Instantaneous MIMO channel dispersion in bits^2 for post-processing SNR matrix
`Γ : Matrix (Fin nR) (Fin nR) ℂ`, defined by
`(Real.logb 2 (Real.exp 1)) ^ 2 * mimoInstDispersionNats Γ`. -/
def mimoInstDispersion {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 * mimoInstDispersionNats Γ

/-- Definitional expansion of `mimoInstCapacityNats`. -/
theorem mimoInstCapacityNats_def {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) :
    mimoInstCapacityNats Γ = Real.log (Complex.re (1 + Γ).det) := by rfl

/-- Definitional expansion of `mimoInstCapacity`. -/
theorem mimoInstCapacity_def {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) :
    mimoInstCapacity Γ = Real.logb 2 (Complex.re (1 + Γ).det) := by rfl

/-- Definitional expansion of `mimoInstDispersionNats`. -/
theorem mimoInstDispersionNats_def {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) :
    mimoInstDispersionNats Γ = Complex.re (Matrix.trace (1 - (1 + Γ)⁻¹ ^ 2)) := by rfl

/-- Definitional expansion of `mimoInstDispersion`. -/
theorem mimoInstDispersion_def {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) :
    mimoInstDispersion Γ = (Real.logb 2 (Real.exp 1)) ^ 2 * mimoInstDispersionNats Γ := by rfl

/-- Conversion between bit and nat instantaneous MIMO capacities:
`mimoInstCapacity Γ = mimoInstCapacityNats Γ / Real.log 2`. -/
theorem mimoInstCapacity_eq_div_log {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) :
    mimoInstCapacity Γ = mimoInstCapacityNats Γ / Real.log 2 := by rfl

/-- Conversion between bit^2 and nat^2 instantaneous MIMO dispersions:
`mimoInstDispersion Γ = mimoInstDispersionNats Γ / (Real.log 2) ^ 2`. -/
theorem mimoInstDispersion_eq_div_log_sq {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) :
    mimoInstDispersion Γ = mimoInstDispersionNats Γ / (Real.log 2) ^ 2 := by
  rw [mimoInstDispersion_def, Real.logb, Real.log_exp]; ring

/-- At zero SNR matrix, instantaneous capacity in nats vanishes. -/
@[simp] theorem mimoInstCapacityNats_zero (nR : ℕ) :
    mimoInstCapacityNats (0 : Matrix (Fin nR) (Fin nR) ℂ) = 0 := by simp [mimoInstCapacityNats]

/-- At zero SNR matrix, instantaneous capacity in bits vanishes. -/
@[simp] theorem mimoInstCapacity_zero (nR : ℕ) :
    mimoInstCapacity (0 : Matrix (Fin nR) (Fin nR) ℂ) = 0 := by simp [mimoInstCapacity]

/-- At zero SNR matrix, instantaneous dispersion in nats^2 vanishes. -/
@[simp] theorem mimoInstDispersionNats_zero (nR : ℕ) :
    mimoInstDispersionNats (0 : Matrix (Fin nR) (Fin nR) ℂ) = 0 := by simp [mimoInstDispersionNats]

/-- At zero SNR matrix, instantaneous dispersion in bits^2 vanishes. -/
@[simp] theorem mimoInstDispersion_zero (nR : ℕ) :
    mimoInstDispersion (0 : Matrix (Fin nR) (Fin nR) ℂ) = 0 := by simp [mimoInstDispersion]

private theorem posDef_one_add_of_posSemidef {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : (1 + Γ).PosDef := Matrix.PosDef.one.add_posSemidef hΓ

private theorem posSemidef_mul_conjTranspose {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℂ) :
    (G * Gᴴ).PosSemidef := by simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same G

private theorem one_add_eq_conjStarAlgAut_diagonal {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) :
    1 + Γ =
      (hΓ.isHermitian.eigenvectorUnitary : Matrix (Fin nR) (Fin nR) ℂ) *
        Matrix.diagonal (fun i : Fin nR ↦ ((1 + hΓ.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        star (hΓ.isHermitian.eigenvectorUnitary : Matrix (Fin nR) (Fin nR) ℂ) := by
  let U := (hΓ.isHermitian.eigenvectorUnitary : Matrix (Fin nR) (Fin nR) ℂ)
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hΓ.isHermitian.eigenvectorUnitary.prop
  have hspec : Γ = U * Matrix.diagonal (RCLike.ofReal ∘ hΓ.isHermitian.eigenvalues) * star U :=
    hΓ.isHermitian.spectral_theorem
  rw [show Matrix.diagonal (fun i : Fin nR ↦ ((1 + hΓ.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      (1 : Matrix (Fin nR) (Fin nR) ℂ) +
        Matrix.diagonal (RCLike.ofReal ∘ hΓ.isHermitian.eigenvalues) by
      ext i j; by_cases hij : i = j <;> simp [hij],
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, ← hspec]

/-- Determinant of `1 + Γ` in terms of the eigenvalues of a positive-semidefinite matrix `Γ`:
`(1 + Γ).det = ∏ i, (1 + hΓ.isHermitian.eigenvalues i)`. -/
theorem det_one_add_eq_prod_eigenvalues {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) :
    (1 + Γ).det = ∏ i : Fin nR, ((1 + hΓ.isHermitian.eigenvalues i : ℝ) : ℂ) := by
  rw [show (1 : Matrix (Fin nR) (Fin nR) ℂ) + Γ = 1 - (-1 : ℂ) • Γ by simp,
    hΓ.isHermitian.det_one_sub_smul]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private theorem re_det_one_add_eq_prod_eigenvalues {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) :
    Complex.re (1 + Γ).det = ∏ i : Fin nR, (1 + hΓ.isHermitian.eigenvalues i) := by
  rw [det_one_add_eq_prod_eigenvalues hΓ, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- For positive-semidefinite `Γ`, `1 ≤ Complex.re (1 + Γ).det`. -/
theorem one_le_re_det_one_add {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : 1 ≤ Complex.re (1 + Γ).det := by
  rw [re_det_one_add_eq_prod_eigenvalues hΓ]
  exact Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (hΓ.eigenvalues_nonneg i)

/-- Instantaneous MIMO capacity in nats is nonnegative for positive-semidefinite `Γ`. -/
theorem mimoInstCapacityNats_nonneg {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : 0 ≤ mimoInstCapacityNats Γ :=
  Real.log_nonneg (one_le_re_det_one_add hΓ)

/-- Instantaneous MIMO capacity in bits is nonnegative for positive-semidefinite `Γ`. -/
theorem mimoInstCapacity_nonneg {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : 0 ≤ mimoInstCapacity Γ :=
  Real.logb_nonneg one_lt_two (one_le_re_det_one_add hΓ)

/-- Spectral eigenvalue formula for instantaneous MIMO capacity in nats:
`mimoInstCapacityNats Γ = ∑ i : Fin nR, Real.log (1 + hΓ.isHermitian.eigenvalues i)`. -/
theorem mimoInstCapacityNats_eq_sum_eigenvalues {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) :
    mimoInstCapacityNats Γ = ∑ i : Fin nR, Real.log (1 + hΓ.isHermitian.eigenvalues i) := by
  rw [mimoInstCapacityNats_def, re_det_one_add_eq_prod_eigenvalues hΓ, Real.log_prod]
  exact fun i _ ↦ by linarith [hΓ.eigenvalues_nonneg i]

/-- Spectral eigenvalue formula for instantaneous MIMO dispersion in nats^2:
`mimoInstDispersionNats Γ = ∑ i : Fin nR, (1 - (1 + hΓ.isHermitian.eigenvalues i)⁻¹ ^ 2)`. -/
theorem mimoInstDispersionNats_eq_sum_eigenvalues {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) :
    mimoInstDispersionNats Γ =
      ∑ i : Fin nR, (1 - (1 + hΓ.isHermitian.eigenvalues i)⁻¹ ^ 2) := by
  let U := (hΓ.isHermitian.eigenvectorUnitary : Matrix (Fin nR) (Fin nR) ℂ)
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hΓ.isHermitian.eigenvectorUnitary.prop
  have hU2 : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hΓ.isHermitian.eigenvectorUnitary.prop
  let D := Matrix.diagonal (fun i : Fin nR ↦ ((1 + hΓ.isHermitian.eigenvalues i : ℝ) : ℂ))
  let Dinv : Matrix (Fin nR) (Fin nR) ℂ :=
    Matrix.diagonal fun i ↦ (((1 + hΓ.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)
  have hDDinv : D * Dinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq]
      exact_mod_cast mul_inv_cancel₀ (by linarith [hΓ.eigenvalues_nonneg i] :
        (1 + hΓ.isHermitian.eigenvalues i : ℝ) ≠ 0)
    · simp [D, Dinv, hij]
  have hinv : (1 + Γ)⁻¹ = U * Dinv * star U := by
    apply Matrix.inv_eq_right_inv; rw [one_add_eq_conjStarAlgAut_diagonal hΓ]
    calc U * D * star U * (U * Dinv * star U)
        = U * D * (star U * U) * Dinv * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * star U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hU1]
  have hsq : (1 + Γ)⁻¹ ^ 2 = U * (Dinv ^ 2) * star U := by
    rw [sq, hinv]
    calc U * Dinv * star U * (U * Dinv * star U)
        = U * Dinv * (star U * U) * Dinv * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Dinv * Dinv) * star U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Dinv ^ 2) * star U := by rw [sq]
  have htr : Matrix.trace (1 - (1 + Γ)⁻¹ ^ 2) = Matrix.trace (1 - Dinv ^ 2) := by
    rw [show 1 - (1 + Γ)⁻¹ ^ 2 = U * (1 - Dinv ^ 2) * star U by
        rw [hsq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [mimoInstDispersionNats_def, htr, show (1 : Matrix (Fin nR) (Fin nR) ℂ) - Dinv ^ 2 =
      Matrix.diagonal
        (fun i : Fin nR ↦ ((1 - (1 + hΓ.isHermitian.eigenvalues i)⁻¹ ^ 2 : ℝ) : ℂ)) by
    dsimp only [Dinv]; rw [Matrix.diagonal_pow]; ext i j; by_cases hij : i = j <;> simp [hij],
    Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Instantaneous MIMO dispersion in nats^2 is nonnegative for positive-semidefinite `Γ`. -/
theorem mimoInstDispersionNats_nonneg {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : 0 ≤ mimoInstDispersionNats Γ := by
  rw [mimoInstDispersionNats_eq_sum_eigenvalues hΓ]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : 1 ≤ 1 + hΓ.isHermitian.eigenvalues i := le_add_of_nonneg_right (hΓ.eigenvalues_nonneg i)
  nlinarith [inv_le_one_of_one_le₀ h1, inv_nonneg.mpr (zero_le_one.trans h1)]

/-- Instantaneous MIMO dispersion in bits^2 is nonnegative for positive-semidefinite `Γ`. -/
theorem mimoInstDispersion_nonneg {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : 0 ≤ mimoInstDispersion Γ :=
  mul_nonneg (sq_nonneg _) (mimoInstDispersionNats_nonneg hΓ)

/-- Uniform dispersion upper bound in nats^2: for every positive-semidefinite
`Γ : Matrix (Fin nR) (Fin nR) ℂ`, `mimoInstDispersionNats Γ ≤ nR`. -/
theorem mimoInstDispersionNats_le {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : mimoInstDispersionNats Γ ≤ nR := by
  rw [mimoInstDispersionNats_eq_sum_eigenvalues hΓ]
  calc ∑ i : Fin nR, (1 - (1 + hΓ.isHermitian.eigenvalues i)⁻¹ ^ 2)
      ≤ ∑ _ : Fin nR, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [sq_nonneg (1 + hΓ.isHermitian.eigenvalues i)⁻¹]
    _ = nR := by simp

/-- Uniform dispersion upper bound in bits^2: for every positive-semidefinite
`Γ : Matrix (Fin nR) (Fin nR) ℂ`,
`mimoInstDispersion Γ ≤ nR * (Real.logb 2 (Real.exp 1)) ^ 2`. -/
theorem mimoInstDispersion_le {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) : mimoInstDispersion Γ ≤ nR * (Real.logb 2 (Real.exp 1)) ^ 2 := by
  rw [mimoInstDispersion_def, mul_comm]
  exact mul_le_mul_of_nonneg_right (mimoInstDispersionNats_le hΓ) (sq_nonneg _)

private theorem det_one_add_mul_comm_of_le {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ) :
    (1 + A * B).det = (1 + B * A).det := by
  have hev := congrArg (Polynomial.eval (-1 : ℂ))
    (Matrix.charpoly_mul_comm_of_le B A (by simpa using hmn))
  have eval_charpoly (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) :
      M.charpoly.eval (-1 : ℂ) = (-1 : ℂ) ^ k * (1 + M).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
    have hmat : (Matrix.charmatrix M).map (Polynomial.evalRingHom (-1 : ℂ)) =
        (-1 : ℂ) • (1 + M) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]; ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  rw [Fintype.card_fin, Fintype.card_fin, eval_charpoly n (B * A), Polynomial.eval_mul,
    Polynomial.eval_X_pow, eval_charpoly m (A * B),
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn] at hev
  exact (mul_left_cancel₀ (pow_ne_zero n (by norm_num)) hev).symm

/-- Weinstein–Aronszajn determinant identity for rectangular matrices:
`(1 + A * B).det = (1 + B * A).det`. -/
theorem det_one_add_mul_comm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ) :
    (1 + A * B).det = (1 + B * A).det := by
  rcases le_total m n with hmn | hnm
  · exact det_one_add_mul_comm_of_le hmn A B
  · exact (det_one_add_mul_comm_of_le hnm B A).symm

/-- Weinstein–Aronszajn symmetry for instantaneous MIMO capacity in nats:
`mimoInstCapacityNats (c • (H * Hᴴ)) = mimoInstCapacityNats (c • (Hᴴ * H))` for any `c : ℝ`. -/
theorem mimoInstCapacityNats_smul_mul_conjTranspose {nR nT : ℕ}
    (c : ℝ) (H : Matrix (Fin nR) (Fin nT) ℂ) :
    mimoInstCapacityNats (c • (H * Hᴴ)) = mimoInstCapacityNats (c • (Hᴴ * H)) := by
  rw [mimoInstCapacityNats_def, mimoInstCapacityNats_def,
    show (c : ℝ) • (H * Hᴴ) = ((c : ℂ) • H) * Hᴴ by ext i j; simp [Complex.real_smul],
    show (c : ℝ) • (Hᴴ * H) = Hᴴ * ((c : ℂ) • H) by ext i j; simp [Complex.real_smul],
    det_one_add_mul_comm ((c : ℂ) • H) Hᴴ]

/-- Weinstein–Aronszajn symmetry for instantaneous MIMO capacity in bits:
`mimoInstCapacity (c • (H * Hᴴ)) = mimoInstCapacity (c • (Hᴴ * H))` for any `c : ℝ`. -/
theorem mimoInstCapacity_smul_mul_conjTranspose {nR nT : ℕ}
    (c : ℝ) (H : Matrix (Fin nR) (Fin nT) ℂ) :
    mimoInstCapacity (c • (H * Hᴴ)) = mimoInstCapacity (c • (Hᴴ * H)) := by
  rw [mimoInstCapacity_eq_div_log, mimoInstCapacity_eq_div_log,
    mimoInstCapacityNats_smul_mul_conjTranspose]

/-! ### 3. Information-Density Bridge -/

/-- Log-likelihood ratio / information density in nats for a coherent complex Gaussian MIMO
channel `Y = A *ᵥ X + W` with input `X ~ CN(0, I_{nT})` and additive noise `W ~ CN(0, I_{nR})`. -/
def mimoInfoDensityNats {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    (x : Fin nT → ℂ) (y : Fin nR → ℂ) : ℝ :=
  Real.log (TauCeti.Probability.properComplexGaussianPDFReal (A *ᵥ x) 1 y /
    TauCeti.Probability.properComplexGaussianPDFReal 0 (1 + A * Aᴴ) y)

/-- Definitional expansion of `mimoInfoDensityNats`. -/
theorem mimoInfoDensityNats_def {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    (x : Fin nT → ℂ) (y : Fin nR → ℂ) :
    mimoInfoDensityNats A x y =
      Real.log (TauCeti.Probability.properComplexGaussianPDFReal (A *ᵥ x) 1 y /
        TauCeti.Probability.properComplexGaussianPDFReal 0 (1 + A * Aᴴ) y) := by rfl

/-- Explicit Hermitian quadratic-form formula for the complex Gaussian MIMO information density:
`mimoInfoDensityNats A x y = mimoInstCapacityNats (A * Aᴴ) +`
`Complex.re (star y ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ y) - Complex.re (star (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x))`. -/
theorem mimoInfoDensityNats_eq {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    (x : Fin nT → ℂ) (y : Fin nR → ℂ) :
    mimoInfoDensityNats A x y =
      mimoInstCapacityNats (A * Aᴴ) +
        Complex.re (star y ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ y) -
        Complex.re (star (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x)) := by
  have hΓ : (A * Aᴴ).PosSemidef := posSemidef_mul_conjTranspose A
  rw [mimoInfoDensityNats_def,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ Matrix.PosDef.one,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _
      (posDef_one_add_of_posSemidef hΓ)]
  simp only [Fintype.card_fin, inv_one, Matrix.one_mulVec, Matrix.det_one, Complex.one_re,
    mul_one, sub_zero]
  set d : ℝ := Complex.re (1 + A * Aᴴ).det
  have hd : 0 < d := zero_lt_one.trans_le (one_le_re_det_one_add hΓ)
  have hpi : (0 : ℝ) < Real.pi ^ nR := pow_pos Real.pi_pos nR
  have hratio :
      (Real.exp (-Complex.re (star (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x))) / Real.pi ^ nR) /
        (Real.exp (-Complex.re (star y ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ y)) / (Real.pi ^ nR * d)) =
      d * Real.exp (Complex.re (star y ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ y) -
        Complex.re (star (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x))) := by
    rw [div_div_div_eq, mul_comm (Real.exp _) (Real.pi ^ nR * d), mul_assoc (Real.pi ^ nR) d _,
      mul_div_mul_left _ _ hpi.ne', mul_div_assoc, ← Real.exp_sub]; ring_nf
  rw [hratio, Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, mimoInstCapacityNats_def]
  ring

@[fun_prop]
private theorem continuous_mimoInfoDensityNats {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ) :
    Continuous (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦ mimoInfoDensityNats A p.1 p.2) := by
  simp_rw [mimoInfoDensityNats_eq]; fun_prop

private theorem properComplexGaussianMeasure_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    TauCeti.Probability.properComplexGaussianMeasure m₁ C₁ ∗
      TauCeti.Probability.properComplexGaussianMeasure m₂ C₂ =
      TauCeti.Probability.properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂) := by
  let L : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    (TauCeti.complexToRealEuclidean ι : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
  apply
    (TauCeti.complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective
  have hL_conv :
      (TauCeti.Probability.properComplexGaussianMeasure m₁ C₁ ∗
        TauCeti.Probability.properComplexGaussianMeasure m₂ C₂).map L =
      (TauCeti.Probability.properComplexGaussianMeasure m₁ C₁).map L ∗
        (TauCeti.Probability.properComplexGaussianMeasure m₂ C₂).map L :=
    Measure.map_conv_continuousLinearMap L
  have hmap (m : ι → ℂ) (C : Matrix ι ι ℂ) :
      (TauCeti.Probability.properComplexGaussianMeasure m C).map L =
        multivariateGaussian (TauCeti.complexToRealEuclidean ι m)
          (TauCeti.Probability.complexGaussianRealCovariance C) :=
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure m C
  change (TauCeti.Probability.properComplexGaussianMeasure m₁ C₁ ∗
      TauCeti.Probability.properComplexGaussianMeasure m₂ C₂).map L =
    (TauCeti.Probability.properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)).map L
  rw [hL_conv, hmap, hmap, hmap,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₁).2 hC₁)
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₂).2 hC₂), map_add]
  congr 1; ext a b; cases a <;> cases b <;> simp [add_div, add_comm]

/-- Output distribution of a complex Gaussian MIMO channel `Y = A *ᵥ X + W` with independent
`X ~ CN(0, I_{nT})` and `W ~ CN(0, I_{nR})`: `Y` has law
`properComplexGaussianMeasure 0 (1 + A * Aᴴ)`. -/
theorem hasLaw_add_mulVec_complexGaussianChannel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    {X : Ω → Fin nT → ℂ} {W : Ω → Fin nR → ℂ}
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hXW : IndepFun X W P) :
    HasLaw (fun ω ↦ A *ᵥ X ω + W ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 + A * Aᴴ)) P := by
  have hAX : HasLaw (fun ω ↦ A *ᵥ X ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (A * Aᴴ)) P := by
    simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_one] using
      hX.affine_properComplexGaussianMeasure Matrix.PosSemidef.one A 0
  have hmul_meas : Measurable (fun x : Fin nT → ℂ ↦ A *ᵥ x) := by fun_prop
  have hind : IndepFun (fun ω ↦ A *ᵥ X ω) W P := hXW.comp hmul_meas measurable_id
  refine ⟨(hind.hasLaw_add hAX hW).aemeasurable, ?_⟩
  change Measure.map ((fun ω ↦ A *ᵥ X ω) + W) P =
    TauCeti.Probability.properComplexGaussianMeasure 0 (1 + A * Aᴴ)
  rw [(hind.hasLaw_add hAX hW).map_eq,
    properComplexGaussianMeasure_conv 0 0 (posSemidef_mul_conjTranspose A) Matrix.PosSemidef.one]
  simp [add_comm (A * Aᴴ) 1]

private theorem integrable_dotProduct_std {n : ℕ} (v : Fin n → ℂ) :
    Integrable (fun z : Fin n → ℂ ↦ star v ⬝ᵥ z)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  simp_rw [dotProduct]
  exact integrable_finsetSum _ fun i _ ↦
    ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i 1
      (by simp)).integrable le_rfl).const_mul (star (v i))

private theorem integrable_re_dotProduct_std {n : ℕ} (v : Fin n → ℂ) :
    Integrable (fun z : Fin n → ℂ ↦ Complex.re (star v ⬝ᵥ z))
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  simpa only [RCLike.re_eq_complex_re] using (integrable_dotProduct_std v).re

private theorem integral_re_dotProduct_std {n : ℕ} (v : Fin n → ℂ) :
    ∫ z : Fin n → ℂ, Complex.re (star v ⬝ᵥ z)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = 0 := by
  have hzero : ∫ z : Fin n → ℂ, star v ⬝ᵥ z
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = 0 := by
    simp_rw [dotProduct, Pi.star_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i 1
        (by simp)).integrable le_rfl).const_mul (star (v i))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul]
    have hid_int :
        Integrable id (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ) 1) :=
      integrable_pi_iff.mpr fun j ↦
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 j 1
          (by simp)).integrable le_rfl
    have hi : ∫ z : Fin n → ℂ, z i ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = 0 := by
      simpa [TauCeti.Probability.integral_id_properComplexGaussianMeasure] using
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℂ) i).integral_comp_comm
          hid_int
    rw [hi, mul_zero]
  rw [show (fun z : Fin n → ℂ ↦ Complex.re (star v ⬝ᵥ z)) =
      fun z ↦ RCLike.re (star v ⬝ᵥ z) from rfl,
    integral_re (integrable_dotProduct_std v), hzero, map_zero]

private theorem integrable_re_dotProduct_sq_std {n : ℕ} (v : Fin n → ℂ) :
    Integrable (fun z : Fin n → ℂ ↦ Complex.re (star v ⬝ᵥ z) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  change Integrable ((fun y : ℝ ↦ y ^ 2) ∘ fun z : Fin n → ℂ ↦ Complex.re (star v ⬝ᵥ z))
    (TauCeti.Probability.properComplexGaussianMeasure 0 1)
  rw [← integrable_map_measure (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_re_dotProduct_properComplexGaussianMeasure
      (0 : Fin n → ℂ) v Matrix.PosSemidef.one]
  exact (memLp_id_gaussianReal 2).integrable_sq

private theorem integral_re_dotProduct_sq_std {n : ℕ} (v : Fin n → ℂ) :
    ∫ z : Fin n → ℂ, Complex.re (star v ⬝ᵥ z) ^ 2
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = Complex.re (star v ⬝ᵥ v) / 2 := by
  have hnonneg : 0 ≤ Complex.re (star v ⬝ᵥ v) / 2 := by
    have h0 := (RCLike.nonneg_iff.mp (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg v)).1
    simp only [RCLike.re_eq_complex_re, Matrix.one_mulVec] at h0
    exact div_nonneg h0 zero_le_two
  rw [← integral_map (f := fun y : ℝ ↦ y ^ 2)
      (φ := fun z : Fin n → ℂ ↦ Complex.re (star v ⬝ᵥ z)) (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_re_dotProduct_properComplexGaussianMeasure
      (0 : Fin n → ℂ) v Matrix.PosSemidef.one]
  simp only [dotProduct_zero, Complex.zero_re, Matrix.one_mulVec]
  have hvar := variance_eq_sub (memLp_id_gaussianReal (2 : ℝ≥0) (μ := 0)
    (v := (Complex.re (star v ⬝ᵥ v) / 2).toNNReal))
  rw [variance_id_gaussianReal] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, Real.coe_toNNReal _ hnonneg] at hvar
  exact hvar.symm

private theorem re_star_dotProduct_mulVec_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (z : Fin n → ℂ) :
    ((Complex.re (star z ⬝ᵥ H *ᵥ z) : ℝ) : ℂ) = star z ⬝ᵥ H *ᵥ z := by
  have hconj : star (star z ⬝ᵥ H *ᵥ z) = star z ⬝ᵥ H *ᵥ z := by
    calc star (star z ⬝ᵥ H *ᵥ z)
        = star (H *ᵥ z) ⬝ᵥ z := (Matrix.star_dotProduct (H *ᵥ z) z).symm
      _ = (star z ᵥ* Hᴴ) ⬝ᵥ z := by rw [Matrix.star_mulVec]
      _ = (star z ᵥ* H) ⬝ᵥ z := by rw [hH.eq]
      _ = star z ⬝ᵥ H *ᵥ z := (Matrix.dotProduct_mulVec _ _ _).symm
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def, hconj]

private theorem re_quadForm_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ) (x : Fin n → ℂ) :
    Complex.re (star (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ x)) =
      Complex.re (star x ⬝ᵥ (Aᴴ * M * A) *ᵥ x) := by
  congr 1
  simp only [Matrix.star_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.dotProduct_mulVec]

private theorem quadForm_eq_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    star z ⬝ᵥ H *ᵥ z = ∑ p : Fin n × Fin n, H p.1 p.2 * (z p.2 * star (z p.1)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem quadForm_sq_eq_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ H *ᵥ z) ^ 2 =
      ∑ q : (Fin n × Fin n) × (Fin n × Fin n),
        (H q.1.1 q.1.2 * H q.2.1 q.2.2) *
          (z q.1.2 * star (z q.1.1) * z q.2.2 * star (z q.2.1)) := by
  rw [sq, quadForm_eq_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by ring

private theorem integrable_re_quadForm_std {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    Integrable (fun z : Fin n → ℂ ↦ Complex.re (star z ⬝ᵥ H *ᵥ z))
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have hint : Integrable (fun z : Fin n → ℂ ↦ star z ⬝ᵥ H *ᵥ z)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    simp_rw [quadForm_eq_sum H]
    exact integrable_finsetSum _ fun p _ ↦ by
      simpa using (TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : Fin n → ℂ) 1 p.2 p.1).const_mul (H p.1 p.2)
  simpa only [RCLike.re_eq_complex_re] using hint.re

private theorem integral_re_quadForm_std {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) :
    ∫ z : Fin n → ℂ, Complex.re (star z ⬝ᵥ H *ᵥ z)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = Complex.re H.trace := by
  have hterm (p : Fin n × Fin n) :
      Integrable (fun z : Fin n → ℂ ↦ H p.1 p.2 * (z p.2 * star (z p.1)))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    simpa using (TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin n → ℂ) 1 p.2 p.1).const_mul (H p.1 p.2)
  have hint : Integrable (fun z : Fin n → ℂ ↦ star z ⬝ᵥ H *ᵥ z)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    simp_rw [quadForm_eq_sum H]; exact integrable_finsetSum _ fun p _ ↦ hterm p
  have hcint :
      ∫ z : Fin n → ℂ, star z ⬝ᵥ H *ᵥ z
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = H.trace := by
    simp_rw [quadForm_eq_sum H]
    rw [integral_finsetSum Finset.univ fun p _ ↦ hterm p]
    have hp (p : Fin n × Fin n) :
        ∫ z : Fin n → ℂ, H p.1 p.2 * (z p.2 * star (z p.1))
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
          H p.1 p.2 * (1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.1 := by
      rw [integral_const_mul]
      simpa using congrArg (H p.1 p.2 * ·)
        (TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
          0 Matrix.PosSemidef.one p.2 p.1)
    simp_rw [hp, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show (fun z : Fin n → ℂ ↦ Complex.re (star z ⬝ᵥ H *ᵥ z)) =
      fun z ↦ RCLike.re (star z ⬝ᵥ H *ᵥ z) from rfl,
    integral_re hint, RCLike.re_eq_complex_re, hcint]

private theorem integrable_mul_conj_four_std {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    Integrable (fun z : Fin n → ℂ ↦ z i₁ * star (z j₁) * z i₂ * star (z j₂))
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have h := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    (0 : Fin n → ℂ) 1 (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
    ![i₁, i₂] ![j₁, j₂] 0 0
  refine h.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, sub_zero]
  ring

private theorem integral_mul_conj_four_std {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n) :
    ∫ z : Fin n → ℂ, z i₁ * star (z j₁) * z i₂ * star (z j₂)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      (1 : Matrix (Fin n) (Fin n) ℂ) i₁ j₁ * (1 : Matrix (Fin n) (Fin n) ℂ) i₂ j₂ +
        (1 : Matrix (Fin n) (Fin n) ℂ) i₁ j₂ * (1 : Matrix (Fin n) (Fin n) ℂ) i₂ j₁ := by
  have heq (z : Fin n → ℂ) :
      z i₁ * star (z j₁) * z i₂ * star (z j₂) =
        (∏ k : Fin 2, (z (![i₁, i₂] k) - (0 : Fin n → ℂ) (![i₁, i₂] k))) *
          ∏ k : Fin 2, star (z (![j₁, j₂] k) - (0 : Fin n → ℂ) (![j₁, j₂] k)) := by
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, sub_zero]
    ring
  simp_rw [heq]
  rw [TauCeti.Probability.integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
    (0 : Fin n → ℂ) Matrix.PosSemidef.one ![i₁, i₂] ![j₁, j₂], Matrix.permanent_succ_column _ 0,
    Fin.sum_univ_two, Matrix.permanent_unique, Matrix.permanent_unique]
  change (1 : Matrix (Fin n) (Fin n) ℂ) i₁ j₁ * (1 : Matrix (Fin n) (Fin n) ℂ) i₂ j₂ +
      (1 : Matrix (Fin n) (Fin n) ℂ) i₂ j₁ * (1 : Matrix (Fin n) (Fin n) ℂ) i₁ j₂ = _
  ring

private theorem integrable_re_quadForm_sq_std {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    Integrable (fun z : Fin n → ℂ ↦ Complex.re (star z ⬝ᵥ H *ᵥ z) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have hint : Integrable (fun z : Fin n → ℂ ↦ (star z ⬝ᵥ H *ᵥ z) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    simp_rw [quadForm_sq_eq_sum H]
    exact integrable_finsetSum _ fun q _ ↦
      (integrable_mul_conj_four_std q.1.2 q.1.1 q.2.2 q.2.1).const_mul
        (H q.1.1 q.1.2 * H q.2.1 q.2.2)
  have heq (z : Fin n → ℂ) :
      Complex.re (star z ⬝ᵥ H *ᵥ z) ^ 2 = RCLike.re ((star z ⬝ᵥ H *ᵥ z) ^ 2) := by
    have hreal := re_star_dotProduct_mulVec_eq hH z
    conv_rhs => rw [← hreal, ← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re]
  simp_rw [heq]; exact hint.re

private theorem integral_re_quadForm_sq_std {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    ∫ z : Fin n → ℂ, Complex.re (star z ⬝ᵥ H *ᵥ z) ^ 2
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      Complex.re H.trace ^ 2 + Complex.re (H ^ 2).trace := by
  have hterm (q : (Fin n × Fin n) × (Fin n × Fin n)) :
      Integrable (fun z : Fin n → ℂ ↦
        (H q.1.1 q.1.2 * H q.2.1 q.2.2) * (z q.1.2 * star (z q.1.1) * z q.2.2 * star (z q.2.1)))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
    (integrable_mul_conj_four_std q.1.2 q.1.1 q.2.2 q.2.1).const_mul
      (H q.1.1 q.1.2 * H q.2.1 q.2.2)
  have hint : Integrable (fun z : Fin n → ℂ ↦ (star z ⬝ᵥ H *ᵥ z) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
    simp_rw [quadForm_sq_eq_sum H]; exact integrable_finsetSum _ fun q _ ↦ hterm q
  have heq (z : Fin n → ℂ) :
      Complex.re (star z ⬝ᵥ H *ᵥ z) ^ 2 = RCLike.re ((star z ⬝ᵥ H *ᵥ z) ^ 2) := by
    have hreal := re_star_dotProduct_mulVec_eq hH z
    conv_rhs => rw [← hreal, ← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hcint :
      ∫ z : Fin n → ℂ, (star z ⬝ᵥ H *ᵥ z) ^ 2
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
        H.trace ^ 2 + (H ^ 2).trace := by
    have htr1 : H.trace ^ 2 = ∑ x : Fin n, ∑ x_2 : Fin n, H x x * H x_2 x_2 := by
      simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul_sum]
    have htr2 : (H ^ 2).trace = ∑ x : Fin n, ∑ x_1 : Fin n, H x x_1 * H x_1 x := by
      simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply]
    simp_rw [quadForm_sq_eq_sum H]
    rw [integral_finsetSum Finset.univ fun q _ ↦ hterm q]
    have hq (q : (Fin n × Fin n) × (Fin n × Fin n)) :
        ∫ z : Fin n → ℂ,
          (H q.1.1 q.1.2 * H q.2.1 q.2.2) * (z q.1.2 * star (z q.1.1) * z q.2.2 * star (z q.2.1))
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
          (H q.1.1 q.1.2 * H q.2.1 q.2.2) *
            ((1 : Matrix (Fin n) (Fin n) ℂ) q.1.2 q.1.1 *
                (1 : Matrix (Fin n) (Fin n) ℂ) q.2.2 q.2.1 +
              (1 : Matrix (Fin n) (Fin n) ℂ) q.1.2 q.2.1 *
                (1 : Matrix (Fin n) (Fin n) ℂ) q.2.2 q.1.1) := by
      rw [integral_const_mul, integral_mul_conj_four_std]
    simp_rw [hq, Fintype.sum_prod_type]
    simp only [Matrix.one_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum1 : (∑ x : Fin n, ∑ x_1 : Fin n, ∑ x_2 : Fin n,
        if x_1 = x then H x x_1 * H x_2 x_2 else 0) =
        ∑ x : Fin n, ∑ x_2 : Fin n, H x x * H x_2 x_2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x_2 _ ↦ ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum1, ← htr1, ← htr2]
  simp_rw [heq]
  rw [integral_re hint, RCLike.re_eq_complex_re, hcint, Complex.add_re]
  congr 1
  have htr_im : Complex.im H.trace = 0 := by
    have h := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal] at h
    rw [h, ← Complex.ofReal_sum, Complex.ofReal_im]
  rw [sq, Complex.mul_re, htr_im, mul_zero, sub_zero, sq]

private theorem integrable_re_dotProduct_mul_re_quadForm_std {n : ℕ} (v : Fin n → ℂ)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    Integrable (fun z : Fin n → ℂ ↦ Complex.re (star v ⬝ᵥ z) * Complex.re (star z ⬝ᵥ H *ᵥ z))
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
  ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (integrable_re_dotProduct_sq_std v)).integrable_mul
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_re_quadForm_sq_std hH))

private theorem integral_re_dotProduct_mul_re_quadForm_std {n : ℕ} (v : Fin n → ℂ)
    {H : Matrix (Fin n) (Fin n) ℂ} (_hH : H.IsHermitian) :
    ∫ z : Fin n → ℂ, Complex.re (star v ⬝ᵥ z) * Complex.re (star z ⬝ᵥ H *ᵥ z)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = 0 := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  let f : (Fin n → ℂ) → ℝ := fun z ↦ Complex.re (star v ⬝ᵥ z) * Complex.re (star z ⬝ᵥ H *ᵥ z)
  have hneg : ∫ z, f z ∂μ = ∫ z, f ((-1 : ℂ) • z) ∂μ := by
    conv_lhs =>
      dsimp only [μ]
      rw [← TauCeti.Probability.properComplexGaussianMeasure_centered_rotation
        (1 : Matrix (Fin n) (Fin n) ℂ) (u := (-1 : ℂ)) (by simp)]
    exact integral_map (by fun_prop) (by fun_prop)
  have hodd (z : Fin n → ℂ) : f ((-1 : ℂ) • z) = -f z := by
    simp only [f, neg_one_smul]
    rw [show star v ⬝ᵥ -z = -(star v ⬝ᵥ z) by simp [dotProduct],
      show star (-z) ⬝ᵥ H *ᵥ -z = star z ⬝ᵥ H *ᵥ z by simp [dotProduct, Matrix.mulVec],
      Complex.neg_re, neg_mul]
  simp_rw [hodd, integral_neg] at hneg; linarith

private theorem mimoInfoDensityNats_add_mulVec_eq {nR nT : ℕ}
    (A : Matrix (Fin nR) (Fin nT) ℂ) (x : Fin nT → ℂ) (w : Fin nR → ℂ) :
    mimoInfoDensityNats A x (A *ᵥ x + w) =
      mimoInstCapacityNats (A * Aᴴ) +
        Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x)) +
        2 * Complex.re (star ((1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x)) ⬝ᵥ w) +
        Complex.re (star w ⬝ᵥ ((1 + A * Aᴴ)⁻¹ - 1) *ᵥ w) := by
  rw [mimoInfoDensityNats_eq, add_sub_cancel_left]
  set M := (1 + A * Aᴴ)⁻¹
  have hM : M.IsHermitian :=
    (posDef_one_add_of_posSemidef (posSemidef_mul_conjTranspose A)).inv.isHermitian
  have hcross :
      Complex.re (star (A *ᵥ x) ⬝ᵥ M *ᵥ w + star w ⬝ᵥ M *ᵥ (A *ᵥ x)) =
        2 * Complex.re (star (M *ᵥ (A *ᵥ x)) ⬝ᵥ w) := by
    rw [show star (A *ᵥ x) ⬝ᵥ M *ᵥ w = star (M *ᵥ (A *ᵥ x)) ⬝ᵥ w by
        rw [Matrix.dotProduct_mulVec, ← hM.eq, ← Matrix.star_mulVec, hM.eq],
      show star w ⬝ᵥ M *ᵥ (A *ᵥ x) = star (star (M *ᵥ (A *ᵥ x)) ⬝ᵥ w) by
        rw [← Matrix.star_dotProduct],
      Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hexp :
      star (A *ᵥ x + w) ⬝ᵥ M *ᵥ (A *ᵥ x + w) - star w ⬝ᵥ w =
        star (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ x) +
          (star (A *ᵥ x) ⬝ᵥ M *ᵥ w + star w ⬝ᵥ M *ᵥ (A *ᵥ x)) +
          star w ⬝ᵥ (M - 1) *ᵥ w := by
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; ring
  rw [add_sub_assoc, ← Complex.sub_re, hexp, Complex.add_re, Complex.add_re, hcross]; ring

/-- Conditional expectation of the complex Gaussian MIMO information density given `X = x`
(integrated over the independent noise `W ~ CN(0, I_{nR})`). -/
theorem integral_mimoInfoDensityNats_cond {nR nT : ℕ}
    (A : Matrix (Fin nR) (Fin nT) ℂ) (x : Fin nT → ℂ) :
    ∫ w : Fin nR → ℂ, mimoInfoDensityNats A x (A *ᵥ x + w)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      mimoInstCapacityNats (A * Aᴴ) +
        Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x)) +
        Complex.re ((1 + A * Aᴴ)⁻¹ - 1).trace := by
  simp_rw [mimoInfoDensityNats_add_mulVec_eq A x]
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR → ℂ) 1
  let c₀ := mimoInstCapacityNats (A * Aᴴ) +
    Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x))
  let u := (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x)
  let B := (1 + A * Aᴴ)⁻¹ - (1 : Matrix (Fin nR) (Fin nR) ℂ)
  have h1 : Integrable (fun _ : Fin nR → ℂ ↦ c₀) μ := integrable_const c₀
  have h2 : Integrable (fun w : Fin nR → ℂ ↦ 2 * Complex.re (star u ⬝ᵥ w)) μ :=
    (integrable_re_dotProduct_std u).const_mul 2
  have h12 : Integrable (fun w : Fin nR → ℂ ↦ c₀ + 2 * Complex.re (star u ⬝ᵥ w)) μ := h1.add h2
  have h3 : Integrable (fun w : Fin nR → ℂ ↦ Complex.re (star w ⬝ᵥ B *ᵥ w)) μ :=
    integrable_re_quadForm_std B
  change ∫ w : Fin nR → ℂ,
      (c₀ + 2 * Complex.re (star u ⬝ᵥ w) + Complex.re (star w ⬝ᵥ B *ᵥ w)) ∂μ =
    c₀ + Complex.re B.trace
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_re_dotProduct_std u, mul_zero, add_zero,
    integral_re_quadForm_std B]

private theorem memLp_two_mimoInfoDensityNats_cond {nR nT : ℕ}
    (A : Matrix (Fin nR) (Fin nT) ℂ) (x : Fin nT → ℂ) :
    MemLp (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A x (A *ᵥ x + w)) 2
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  let c₀ := mimoInstCapacityNats (A * Aᴴ) +
    Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x))
  let u := (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x)
  let B := (1 + A * Aᴴ)⁻¹ - (1 : Matrix (Fin nR) (Fin nR) ℂ)
  have hB : B.IsHermitian :=
    (posDef_one_add_of_posSemidef (posSemidef_mul_conjTranspose A)).inv.isHermitian.sub
      Matrix.isHermitian_one
  exact (((memLp_const c₀).add (((memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (integrable_re_dotProduct_sq_std u)).const_mul 2)).add
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_re_quadForm_sq_std hB))).ae_eq
    (Filter.Eventually.of_forall fun w ↦ (mimoInfoDensityNats_add_mulVec_eq A x w).symm)

/-- Conditional variance of the complex Gaussian MIMO information density given `X = x`:
`variance (fun w ↦ mimoInfoDensityNats A x (A *ᵥ x + w)) (properComplexGaussianMeasure 0 1) =`
`2 * Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ ^ 2 *ᵥ (A *ᵥ x)) +`
`Complex.re (((1 + A * Aᴴ)⁻¹ - 1) ^ 2).trace`. -/
theorem variance_mimoInfoDensityNats_cond {nR nT : ℕ}
    (A : Matrix (Fin nR) (Fin nT) ℂ) (x : Fin nT → ℂ) :
    variance (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A x (A *ᵥ x + w))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) =
      2 * Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ ^ 2 *ᵥ (A *ᵥ x)) +
        Complex.re (((1 + A * Aᴴ)⁻¹ - 1) ^ 2).trace := by
  rw [variance_eq_integral (by fun_prop), integral_mimoInfoDensityNats_cond A x]
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR → ℂ) 1
  set M := (1 + A * Aᴴ)⁻¹
  have hM : M.IsHermitian :=
    (posDef_one_add_of_posSemidef (posSemidef_mul_conjTranspose A)).inv.isHermitian
  let u := M *ᵥ (A *ᵥ x)
  let B := M - (1 : Matrix (Fin nR) (Fin nR) ℂ)
  have hB : B.IsHermitian := hM.sub Matrix.isHermitian_one
  have hdiff (w : Fin nR → ℂ) :
      (mimoInfoDensityNats A x (A *ᵥ x + w) -
        (mimoInstCapacityNats (A * Aᴴ) + Complex.re (star (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ x)) +
          Complex.re (M - 1).trace)) ^ 2 =
        4 * Complex.re (star u ⬝ᵥ w) ^ 2 +
          (4 * (Complex.re (star u ⬝ᵥ w) * Complex.re (star w ⬝ᵥ B *ᵥ w)) -
            4 * Complex.re B.trace * Complex.re (star u ⬝ᵥ w)) +
          (Complex.re (star w ⬝ᵥ B *ᵥ w) ^ 2 -
            2 * Complex.re B.trace * Complex.re (star w ⬝ᵥ B *ᵥ w) +
            Complex.re B.trace ^ 2) := by
    rw [mimoInfoDensityNats_add_mulVec_eq A x w]; dsimp only [u, B]; ring
  simp_rw [hdiff]
  have hL : Integrable (fun w : Fin nR → ℂ ↦ 4 * Complex.re (star u ⬝ᵥ w) ^ 2) μ :=
    (integrable_re_dotProduct_sq_std u).const_mul 4
  have hC1 : Integrable (fun w : Fin nR → ℂ ↦
      4 * (Complex.re (star u ⬝ᵥ w) * Complex.re (star w ⬝ᵥ B *ᵥ w))) μ :=
    (integrable_re_dotProduct_mul_re_quadForm_std u hB).const_mul 4
  have hC2 : Integrable (fun w : Fin nR → ℂ ↦
      4 * Complex.re B.trace * Complex.re (star u ⬝ᵥ w)) μ :=
    (integrable_re_dotProduct_std u).const_mul (4 * Complex.re B.trace)
  have hC : Integrable (fun w : Fin nR → ℂ ↦
      4 * (Complex.re (star u ⬝ᵥ w) * Complex.re (star w ⬝ᵥ B *ᵥ w)) -
        4 * Complex.re B.trace * Complex.re (star u ⬝ᵥ w)) μ := hC1.sub hC2
  have hLC : Integrable (fun w : Fin nR → ℂ ↦
      4 * Complex.re (star u ⬝ᵥ w) ^ 2 +
        (4 * (Complex.re (star u ⬝ᵥ w) * Complex.re (star w ⬝ᵥ B *ᵥ w)) -
          4 * Complex.re B.trace * Complex.re (star u ⬝ᵥ w))) μ := hL.add hC
  have hQ1 : Integrable (fun w : Fin nR → ℂ ↦ Complex.re (star w ⬝ᵥ B *ᵥ w) ^ 2) μ :=
    integrable_re_quadForm_sq_std hB
  have hQ2 : Integrable (fun w : Fin nR → ℂ ↦
      2 * Complex.re B.trace * Complex.re (star w ⬝ᵥ B *ᵥ w)) μ :=
    (integrable_re_quadForm_std B).const_mul (2 * Complex.re B.trace)
  have hQ12 : Integrable (fun w : Fin nR → ℂ ↦
      Complex.re (star w ⬝ᵥ B *ᵥ w) ^ 2 -
        2 * Complex.re B.trace * Complex.re (star w ⬝ᵥ B *ᵥ w)) μ := hQ1.sub hQ2
  have hQ3 : Integrable (fun _ : Fin nR → ℂ ↦ Complex.re B.trace ^ 2) μ := integrable_const _
  have hQ : Integrable (fun w : Fin nR → ℂ ↦
      Complex.re (star w ⬝ᵥ B *ᵥ w) ^ 2 -
        2 * Complex.re B.trace * Complex.re (star w ⬝ᵥ B *ᵥ w) +
        Complex.re B.trace ^ 2) μ := hQ12.add hQ3
  change ∫ w : Fin nR → ℂ,
      (4 * Complex.re (star u ⬝ᵥ w) ^ 2 +
        (4 * (Complex.re (star u ⬝ᵥ w) * Complex.re (star w ⬝ᵥ B *ᵥ w)) -
          4 * Complex.re B.trace * Complex.re (star u ⬝ᵥ w)) +
        (Complex.re (star w ⬝ᵥ B *ᵥ w) ^ 2 -
          2 * Complex.re B.trace * Complex.re (star w ⬝ᵥ B *ᵥ w) +
          Complex.re B.trace ^ 2)) ∂μ = _
  rw [integral_add hLC hQ, integral_add hL hC, integral_sub hC1 hC2,
    integral_add hQ12 hQ3, integral_sub hQ1 hQ2,
    integral_const_mul, integral_re_dotProduct_sq_std u,
    integral_const_mul, integral_re_dotProduct_mul_re_quadForm_std u hB,
    integral_const_mul, integral_re_dotProduct_std u,
    integral_re_quadForm_sq_std hB, integral_const_mul, integral_re_quadForm_std B,
    integral_const, probReal_univ, one_smul,
    show Complex.re (star u ⬝ᵥ u) = Complex.re (star (A *ᵥ x) ⬝ᵥ M ^ 2 *ᵥ (A *ᵥ x)) by
      congr 1
      calc star (M *ᵥ (A *ᵥ x)) ⬝ᵥ (M *ᵥ (A *ᵥ x))
          = (star (A *ᵥ x) ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ (A *ᵥ x)) := by rw [Matrix.star_mulVec]
        _ = (star (A *ᵥ x) ᵥ* M) ⬝ᵥ (M *ᵥ (A *ᵥ x)) := by rw [hM.eq]
        _ = star (A *ᵥ x) ⬝ᵥ (M *ᵥ (M *ᵥ (A *ᵥ x))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star (A *ᵥ x) ⬝ᵥ M ^ 2 *ᵥ (A *ᵥ x) := by rw [sq, Matrix.mulVec_mulVec]]
  ring

private theorem integrable_mimoInfoDensityNats_prod {nR nT : ℕ}
    (A : Matrix (Fin nR) (Fin nT) ℂ) :
    Integrable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
        mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2))
      ((TauCeti.Probability.properComplexGaussianMeasure 0 1).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 1)) := by
  let μX := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1
  let μW := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR → ℂ) 1
  set M : Matrix (Fin nR) (Fin nR) ℂ := (1 + A * Aᴴ)⁻¹
  let B : Matrix (Fin nR) (Fin nR) ℂ := M - 1
  have hquadX : Integrable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
      Complex.re (star (A *ᵥ p.1) ⬝ᵥ M *ᵥ (A *ᵥ p.1))) (μX.prod μW) := by
    have hq : (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
        Complex.re (star (A *ᵥ p.1) ⬝ᵥ M *ᵥ (A *ᵥ p.1))) =
        fun p ↦ Complex.re (star p.1 ⬝ᵥ (Aᴴ * M * A) *ᵥ p.1) :=
      funext fun p ↦ re_quadForm_mulVec A M p.1
    rw [hq]
    exact (integrable_re_quadForm_std (Aᴴ * M * A)).comp_fst (β := Fin nR → ℂ) (ν := μW)
  have hquadW : Integrable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
      Complex.re (star p.2 ⬝ᵥ B *ᵥ p.2)) (μX.prod μW) :=
    (integrable_re_quadForm_std B).comp_snd (α := Fin nT → ℂ) (μ := μX)
  have hcross : Integrable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
      2 * Complex.re (star (M *ᵥ (A *ᵥ p.1)) ⬝ᵥ p.2)) (μX.prod μW) := by
    simp_rw [show ∀ p : (Fin nT → ℂ) × (Fin nR → ℂ),
        2 * Complex.re (star (M *ᵥ (A *ᵥ p.1)) ⬝ᵥ p.2) =
          2 * ∑ j : Fin nR,
            (Complex.re ((M *ᵥ (A *ᵥ p.1)) j) * Complex.re (p.2 j) +
             Complex.im ((M *ᵥ (A *ᵥ p.1)) j) * Complex.im (p.2 j)) by
      intro p; congr 1; simp only [dotProduct, Complex.re_sum, Complex.mul_re, Pi.star_apply,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring_nf]
    refine Integrable.const_mul (integrable_finsetSum _ fun j _ ↦ ?_) 2
    have hcoord : Integrable (fun x : Fin nT → ℂ ↦ (M *ᵥ (A *ᵥ x)) j) μX := by
      have hcoord_eq (x : Fin nT → ℂ) : (M *ᵥ (A *ᵥ x)) j = ∑ k : Fin nT, (M * A) j k * x k := by
        rw [Matrix.mulVec_mulVec]; rfl
      simp_rw [hcoord_eq]
      exact integrable_finsetSum _ fun k _ ↦
        ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
          (0 : Fin nT → ℂ) 1 k 1 (by simp)).integrable le_rfl).const_mul ((M * A) j k)
    have hg : Integrable (fun w : Fin nR → ℂ ↦ w j) μW :=
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        (0 : Fin nR → ℂ) 1 j 1 (by simp)).integrable le_rfl
    exact (Integrable.mul_prod (α := Fin nT → ℂ) (β := Fin nR → ℂ) (μ := μX) (ν := μW)
      hcoord.re hg.re).add
      (Integrable.mul_prod (α := Fin nT → ℂ) (β := Fin nR → ℂ) (μ := μX) (ν := μW)
        hcoord.im hg.im)
  refine (((integrable_const (mimoInstCapacityNats (A * Aᴴ))).add hquadX).add
    (hcross.add hquadW)).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply]; rw [mimoInfoDensityNats_add_mulVec_eq A p.1 p.2]; ring

/-- Expectation of the complex Gaussian MIMO information density equals
`mimoInstCapacityNats (A * Aᴴ)`. -/
theorem integral_mimoInfoDensityNats_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    {X : Ω → Fin nT → ℂ} {W : Ω → Fin nR → ℂ}
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hXW : IndepFun X W P) :
    ∫ ω, mimoInfoDensityNats A (X ω) (A *ᵥ X ω + W ω) ∂P =
      mimoInstCapacityNats (A * Aᴴ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let f : (Fin nT → ℂ) × (Fin nR → ℂ) → ℝ :=
    fun p ↦ mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2)
  have hf_ae : AEStronglyMeasurable f (Measure.map (fun ω ↦ (X ω, W ω)) P) := by
    rw [(hXW.hasLaw_prod hX hW).map_eq]
    exact (integrable_mimoInfoDensityNats_prod A).aestronglyMeasurable
  have hmap_eq : ∫ ω, f (X ω, W ω) ∂P =
      ∫ p, f p ∂((TauCeti.Probability.properComplexGaussianMeasure 0 1).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 1)) := by
    rw [← (hXW.hasLaw_prod hX hW).map_eq]
    exact (integral_map (hX.aemeasurable.prodMk hW.aemeasurable) hf_ae).symm
  have hprod_int := integral_prod f (integrable_mimoInfoDensityNats_prod A)
  rw [hmap_eq, hprod_int]
  have hq (x : Fin nT → ℂ) :
      Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x)) =
      Complex.re (star x ⬝ᵥ (Aᴴ * (1 + A * Aᴴ)⁻¹ * A) *ᵥ x) :=
    re_quadForm_mulVec A (1 + A * Aᴴ)⁻¹ x
  dsimp only [f]
  simp_rw [integral_mimoInfoDensityNats_cond A, hq]
  let M := (1 + A * Aᴴ)⁻¹
  let μX := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1
  have h1 : Integrable (fun _ : Fin nT → ℂ ↦ mimoInstCapacityNats (A * Aᴴ)) μX := integrable_const _
  have h2 := integrable_re_quadForm_std (Aᴴ * M * A)
  have h12 : Integrable (fun x : Fin nT → ℂ ↦
      mimoInstCapacityNats (A * Aᴴ) + Complex.re (star x ⬝ᵥ (Aᴴ * M * A) *ᵥ x)) μX := h1.add h2
  have h3 : Integrable (fun _ : Fin nT → ℂ ↦ Complex.re (M - 1).trace) μX := integrable_const _
  change ∫ x : Fin nT → ℂ,
      (mimoInstCapacityNats (A * Aᴴ) + Complex.re (star x ⬝ᵥ (Aᴴ * M * A) *ᵥ x) +
        Complex.re (M - 1).trace) ∂μX = _
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ,
    one_smul, integral_re_quadForm_std (Aᴴ * M * A), integral_const, probReal_univ, one_smul]
  have htr : (Aᴴ * M * A).trace + (M - 1).trace = 0 := by
    rw [show (Aᴴ * M * A).trace = (M * (A * Aᴴ)).trace by
        simp only [Matrix.mul_assoc]; exact (Matrix.trace_mul_comm Aᴴ (M * A)).trans
          (by rw [Matrix.mul_assoc]),
      ← Matrix.trace_add, show M * (A * Aᴴ) + (M - 1) = M * (1 + A * Aᴴ) - 1 by
        rw [Matrix.mul_add, Matrix.mul_one]; abel,
      Matrix.nonsing_inv_mul (1 + A * Aᴴ)
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (posDef_one_add_of_posSemidef (posSemidef_mul_conjTranspose A)).isUnit),
      sub_self, Matrix.trace_zero]
  rw [add_assoc, ← Complex.add_re, htr, Complex.zero_re, add_zero]

private theorem integrable_variance_mimoInfoDensityNats_cond {nR nT : ℕ}
    (A : Matrix (Fin nR) (Fin nT) ℂ) :
    Integrable (fun x : Fin nT → ℂ ↦
        variance (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A x (A *ᵥ x + w))
          (TauCeti.Probability.properComplexGaussianMeasure 0 1))
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  have hq (x : Fin nT → ℂ) :
      Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ ^ 2 *ᵥ (A *ᵥ x)) =
      Complex.re (star x ⬝ᵥ (Aᴴ * (1 + A * Aᴴ)⁻¹ ^ 2 * A) *ᵥ x) :=
    re_quadForm_mulVec A ((1 + A * Aᴴ)⁻¹ ^ 2) x
  simp_rw [variance_mimoInfoDensityNats_cond A, hq]
  exact ((integrable_re_quadForm_std (Aᴴ * (1 + A * Aᴴ)⁻¹ ^ 2 * A)).const_mul 2).add
    (integrable_const _)

/-- Expected conditional variance (fiberwise variance over noise `W`) of the complex Gaussian MIMO
information density equals `mimoInstDispersionNats (A * Aᴴ)`. -/
theorem integral_variance_mimoInfoDensityNats_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    {X : Ω → Fin nT → ℂ}
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    ∫ ω, variance (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A (X ω) (A *ᵥ X ω + w))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) ∂P =
      mimoInstDispersionNats (A * Aᴴ) := by
  have hvar_cont : Continuous (fun x : Fin nT → ℂ ↦
      variance (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A x (A *ᵥ x + w))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1)) := by
    simp_rw [variance_mimoInfoDensityNats_cond A]; fun_prop
  rw [← integral_map hX.aemeasurable hvar_cont.aestronglyMeasurable, hX.map_eq]
  have hq (x : Fin nT → ℂ) :
      Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ ^ 2 *ᵥ (A *ᵥ x)) =
      Complex.re (star x ⬝ᵥ (Aᴴ * (1 + A * Aᴴ)⁻¹ ^ 2 * A) *ᵥ x) :=
    re_quadForm_mulVec A ((1 + A * Aᴴ)⁻¹ ^ 2) x
  simp_rw [variance_mimoInfoDensityNats_cond A, hq]
  set M := (1 + A * Aᴴ)⁻¹
  let μX := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1
  have h1 := (integrable_re_quadForm_std (Aᴴ * M ^ 2 * A)).const_mul 2
  have h2 : Integrable (fun _ : Fin nT → ℂ ↦ Complex.re ((M - 1) ^ 2).trace) μX :=
    integrable_const _
  rw [integral_add h1 h2, integral_const_mul, integral_re_quadForm_std (Aᴴ * M ^ 2 * A),
    integral_const, probReal_univ, one_smul]
  have htr : 2 • (Aᴴ * M ^ 2 * A).trace + ((M - 1) ^ 2).trace = (1 - M ^ 2).trace := by
    have htr1 : (Aᴴ * M ^ 2 * A).trace = (M ^ 2 * (A * Aᴴ)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [htr1, ← Matrix.trace_smul, ← Matrix.trace_add]
    congr 1
    have hM_inv : M * (1 + A * Aᴴ) = 1 :=
      Matrix.nonsing_inv_mul (1 + A * Aᴴ)
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (posDef_one_add_of_posSemidef (posSemidef_mul_conjTranspose A)).isUnit)
    have hMA : M * (A * Aᴴ) = 1 - M := by
      calc M * (A * Aᴴ) = M * (1 + A * Aᴴ) - M := by rw [Matrix.mul_add, Matrix.mul_one]; abel
        _ = 1 - M := by rw [hM_inv]
    have hM2A : M ^ 2 * (A * Aᴴ) = M - M ^ 2 := by
      calc M ^ 2 * (A * Aᴴ) = M * (M * (A * Aᴴ)) := by rw [sq, Matrix.mul_assoc]
        _ = M * (1 - M) := by rw [hMA]
        _ = M - M ^ 2 := by rw [Matrix.mul_sub, Matrix.mul_one, sq]
    rw [two_smul, hM2A, sq (M - 1), sub_mul, mul_sub, one_mul, mul_one, ← sq M]
    abel
  have hre : 2 * Complex.re (Aᴴ * M ^ 2 * A).trace + Complex.re ((M - 1) ^ 2).trace =
      Complex.re (2 • (Aᴴ * M ^ 2 * A).trace + ((M - 1) ^ 2).trace) := by
    simp [nsmul_eq_mul]
  rw [hre, htr, mimoInstDispersionNats_def]

private theorem setIntegral_preimage_eq_indicator_mul {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Ω → α} (hX : Measurable X) {B : Set α} (hB : MeasurableSet B)
    (f : Ω → ℝ) :
    ∫ ω in X ⁻¹' B, f ω ∂P = ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) * f ω ∂P := by
  rw [← integral_indicator (hX hB)]; congr 1; ext ω; by_cases hω : X ω ∈ B <;> simp [hω]

/-- Expected conditional variance `condVar` given `X` of the complex Gaussian MIMO information
density equals `mimoInstDispersionNats (A * Aᴴ)`. -/
theorem integral_condVar_mimoInfoDensityNats_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    {X : Ω → Fin nT → ℂ} {W : Ω → Fin nR → ℂ}
    (hX_meas : Measurable X) (hW_meas : Measurable W)
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hXW : IndepFun X W P) :
    ∫ ω, condVar (MeasurableSpace.comap X inferInstance)
        (fun ω' ↦ mimoInfoDensityNats A (X ω') (A *ᵥ X ω' + W ω')) P ω ∂P =
      mimoInstDispersionNats (A * Aᴴ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μX := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nT → ℂ) 1
  let μW := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin nR → ℂ) 1
  let Z : Ω → ℝ := fun ω ↦ mimoInfoDensityNats A (X ω) (A *ᵥ X ω + W ω)
  let g : (Fin nT → ℂ) → ℝ := fun x ↦ ∫ w, mimoInfoDensityNats A x (A *ᵥ x + w) ∂μW
  have hg_cont : Continuous g := by
    dsimp only [g, μW]; simp_rw [integral_mimoInfoDensityNats_cond A]; fun_prop
  have harg_cont : Continuous (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
      (p.1, A *ᵥ p.1 + p.2)) := by fun_prop
  have hgX_int : Integrable (fun ω ↦ g (X ω)) P := by
    have hg_int : Integrable g (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
      have hq (x : Fin nT → ℂ) :
          Complex.re (star (A *ᵥ x) ⬝ᵥ (1 + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ x)) =
          Complex.re (star x ⬝ᵥ (Aᴴ * (1 + A * Aᴴ)⁻¹ * A) *ᵥ x) :=
        re_quadForm_mulVec A (1 + A * Aᴴ)⁻¹ x
      dsimp only [g, μW]
      simp_rw [integral_mimoInfoDensityNats_cond A, hq]
      exact ((integrable_const _).add
        (integrable_re_quadForm_std (Aᴴ * (1 + A * Aᴴ)⁻¹ * A))).add (integrable_const _)
    rw [← hX.map_eq] at hg_int; exact hg_int.comp_measurable hX_meas
  have hprod := hXW.hasLaw_prod hX hW
  have hZ_int : Integrable Z P := by
    have hp := integrable_mimoInfoDensityNats_prod A
    rw [← hprod.map_eq] at hp; exact hp.comp_measurable (hX_meas.prodMk hW_meas)
  have hm_le : MeasurableSpace.comap X inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun _ ⟨_, hB, hs⟩ ↦ hs ▸ hX_meas hB
  have hcondExp : P[Z | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ g (X ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hZ_int
      (fun s _ _ ↦ hgX_int.integrableOn) ?_
      (hg_cont.stronglyMeasurable.comp_measurable
        (@comap_measurable _ _ inferInstance X)).aestronglyMeasurable).symm
    rintro s ⟨B, hB, rfl⟩ _
    rw [setIntegral_preimage_eq_indicator_mul hX_meas hB Z,
      setIntegral_preimage_eq_indicator_mul hX_meas hB (fun ω ↦ g (X ω))]
    have hdens_meas : Measurable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
        mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2)) :=
      ((continuous_mimoInfoDensityNats A).comp harg_cont).measurable
    have hind_meas : Measurable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) p.1 * mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2)) :=
      (((measurable_const (a := (1 : ℝ))).indicator hB).comp measurable_fst).mul hdens_meas
    have hind_prod : Integrable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) p.1 * mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2))
        (μX.prod μW) :=
      (integrable_mimoInfoDensityNats_prod A).norm.mono' hind_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          by_cases hp : p.1 ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp])
    have hind_prod_ae : AEStronglyMeasurable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) p.1 * mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2))
        (Measure.map (fun ω ↦ (X ω, W ω)) P) := by
      rw [hprod.map_eq]; exact hind_prod.aestronglyMeasurable
    have hint1 : ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) * Z ω ∂P =
        ∫ p : (Fin nT → ℂ) × (Fin nR → ℂ),
          B.indicator (fun _ ↦ (1 : ℝ)) p.1 * mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2)
          ∂(μX.prod μW) := by
      rw [← hprod.map_eq]
      exact (integral_map (hX_meas.prodMk hW_meas).aemeasurable hind_prod_ae).symm
    have hint2 : ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) * g (X ω) ∂P =
        ∫ x : Fin nT → ℂ, B.indicator (fun _ ↦ (1 : ℝ)) x * g x ∂μX := by
      have hg_meas : Measurable (fun x : Fin nT → ℂ ↦ B.indicator (fun _ ↦ (1 : ℝ)) x * g x) :=
        ((measurable_const (a := (1 : ℝ))).indicator hB).mul hg_cont.measurable
      have hg_ae : AEStronglyMeasurable (fun x : Fin nT → ℂ ↦ B.indicator (fun _ ↦ (1 : ℝ)) x * g x)
          (Measure.map X P) := by
        rw [hX.map_eq]; exact hg_meas.aestronglyMeasurable
      change ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) * g (X ω) ∂P =
        ∫ x : Fin nT → ℂ, B.indicator (fun _ ↦ (1 : ℝ)) x * g x
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1)
      rw [← hX.map_eq]
      exact (integral_map hX_meas.aemeasurable hg_ae).symm
    rw [hint1, hint2, integral_prod _ hind_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [integral_const_mul]
  have hvar_eq (x : Fin nT → ℂ) :
      ∫ w : Fin nR → ℂ, (mimoInfoDensityNats A x (A *ᵥ x + w) - g x) ^ 2 ∂μW =
        variance (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A x (A *ᵥ x + w)) μW :=
    (variance_eq_integral (by fun_prop)).symm
  have hsq_prod : Integrable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
      (mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2) - g p.1) ^ 2) (μX.prod μW) := by
    have hsq_cont : Continuous (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
        (mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2) - g p.1) ^ 2) :=
      (((continuous_mimoInfoDensityNats A).comp harg_cont).sub
        (hg_cont.comp continuous_fst)).pow 2
    rw [integrable_prod_iff hsq_cont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x ↦
      ((memLp_two_mimoInfoDensityNats_cond A x).sub (memLp_const (g x))).integrable_sq, ?_⟩
    refine (integrable_variance_mimoInfoDensityNats_cond A).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; rw [hvar_eq x]
  have hsq_prod_ae : AEStronglyMeasurable (fun p : (Fin nT → ℂ) × (Fin nR → ℂ) ↦
      (mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2) - g p.1) ^ 2)
      (Measure.map (fun ω ↦ (X ω, W ω)) P) := by
    rw [hprod.map_eq]; exact hsq_prod.aestronglyMeasurable
  have hsq_int : Integrable (fun ω ↦
      (Z ω - (P[Z | MeasurableSpace.comap X inferInstance]) ω) ^ 2) P := by
    have hp := hsq_prod; rw [← hprod.map_eq] at hp
    refine (hp.comp_measurable (hX_meas.prodMk hW_meas)).congr ?_
    filter_upwards [hcondExp] with ω hω; simp [Z, hω]
  have hae_sq : (fun ω ↦ (Z ω - (P[Z | MeasurableSpace.comap X inferInstance]) ω) ^ 2) =ᵐ[P]
      fun ω ↦ (Z ω - g (X ω)) ^ 2 :=
    hcondExp.mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [← setIntegral_univ (f := fun ω ↦ condVar (MeasurableSpace.comap X inferInstance) Z P ω),
    setIntegral_condVar (hm := hm_le) hsq_int MeasurableSet.univ, setIntegral_univ,
    integral_congr_ae hae_sq]
  have hmap_sq :
      ∫ ω, (Z ω - g (X ω)) ^ 2 ∂P =
        ∫ p : (Fin nT → ℂ) × (Fin nR → ℂ),
          (mimoInfoDensityNats A p.1 (A *ᵥ p.1 + p.2) - g p.1) ^ 2 ∂(μX.prod μW) := by
    rw [← hprod.map_eq]
    exact (integral_map (hX_meas.prodMk hW_meas).aemeasurable hsq_prod_ae).symm
  rw [hmap_sq, integral_prod _ hsq_prod]
  simp_rw [hvar_eq]
  have hvar_cont : Continuous (fun x : Fin nT → ℂ ↦
      variance (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A x (A *ᵥ x + w))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1)) := by
    simp_rw [variance_mimoInfoDensityNats_cond A]; fun_prop
  change ∫ x : Fin nT → ℂ,
      variance (fun w : Fin nR → ℂ ↦ mimoInfoDensityNats A x (A *ᵥ x + w))
        (TauCeti.Probability.properComplexGaussianMeasure 0 1)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0 1) = _
  rw [← hX.map_eq, integral_map hX_meas.aemeasurable hvar_cont.aestronglyMeasurable]
  exact integral_variance_mimoInfoDensityNats_eq A hX

end PaperLib.InformationTheory
