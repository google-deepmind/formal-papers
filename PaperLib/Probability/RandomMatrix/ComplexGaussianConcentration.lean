module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.BanachLocalTheory.GaussianTail
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Orthogonal Projection Independence and Lipschitz Concentration for Proper Complex Gaussians

Independence of orthogonal complex linear images (and complementary orthogonal projectors) under
isotropic proper complex Gaussian laws, together with Lipschitz sub-Gaussian MGF and one- and
two-sided tail concentration inequalities on complex Euclidean spaces.

## Main declarations

* `ProbabilityTheory.indepFun_mulVec_properComplexGaussianMeasure_of_mul_conjTranspose_eq_zero`:
  for any finite index types `ι, κ, τ`, any nonnegative variance `σsq : ℝ`, and matrices
  `A : Matrix κ ι ℂ`, `B : Matrix τ ι ℂ` with `A * Bᴴ = 0`, the linear images `g ↦ A *ᵥ g` and
  `g ↦ B *ᵥ g` are independent under `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`.
* `ProbabilityTheory.indepFun_mulVec_sub_one_properComplexGaussianMeasure`: for any matrix
  `P : Matrix ι ι ℂ` satisfying `P * (1 - P)ᴴ = 0` (in particular any orthogonal projection `P`
  with `Pᴴ = P` and `P * P = P`), `g ↦ P *ᵥ g` and `g ↦ (1 - P) *ᵥ g` are independent under
  `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`.
* `ProbabilityTheory.integrable_of_lipschitzWith_properComplexGaussianMeasure`: integrability of
  any Euclidean `L`-Lipschitz observable `f : (ι → ℂ) → ℝ` under
  `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`.
* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_properComplexGaussianMeasure_of_lipschitz`:
  for `0 ≤ σsq` and any `L`-Lipschitz function `f` with respect to the complex Euclidean `ℓ₂` norm,
  `g ↦ f g - 𝔼[f]` has sub-Gaussian MGF with variance proxy
  `(π² / 8) * L² * σsq.toNNReal` under `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`.
* `ProbabilityTheory.measureReal_setOf_le_sub_integral_properComplexGaussianMeasure_le`,
  `ProbabilityTheory.measureReal_setOf_le_abs_sub_integral_properComplexGaussianMeasure_le`:
  one-sided and two-sided sub-Gaussian tail bounds for Euclidean `L`-Lipschitz observables under
  `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`.
* `ProbabilityTheory.exists_indepFun_mulVec_properComplexGaussianMeasure_fin_two_witness`:
  concrete `Fin 2` non-vacuity witness for complementary orthogonal projection independence and
  Lipschitz concentration.

## References

* Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, Arumugam Nallanathan, *Joint Pilot and
  Payload Power Allocation for Massive-MIMO-enabled URLLC IIoT Networks*, arXiv:1912.12438
  (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### 1. Orthogonal Projection Independence for Isotropic Proper Complex Gaussians -/

section OrthogonalIndependence

private lemma posSemidef_ofReal_smul_one_complex {ι : Type*} [DecidableEq ι]
    {σsq : ℝ} (hσ : 0 ≤ σsq) :
    ((σsq : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have h : ((σsq : ℂ) • (1 : Matrix ι ι ℂ)) = σsq • (1 : Matrix ι ι ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [h]
  exact Matrix.PosSemidef.one.smul hσ

private lemma complexGaussianRealCovariance_ofReal_smul_one {ι : Type*} [DecidableEq ι]
    (σsq : ℝ) :
    complexGaussianRealCovariance ((σsq : ℂ) • (1 : Matrix ι ι ℂ)) =
      (σsq / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h]

/-- **Orthogonal linear image independence for isotropic proper complex Gaussians.**
Under `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)` with `0 ≤ σsq`, if two complex matrices
`A : Matrix κ ι ℂ` and `B : Matrix τ ι ℂ` satisfy `A * Bᴴ = 0`, then `g ↦ A *ᵥ g` and
`g ↦ B *ᵥ g` are independent. -/
theorem indepFun_mulVec_properComplexGaussianMeasure_of_mul_conjTranspose_eq_zero
    {ι κ τ : Type*} [Fintype ι] [Finite κ] [Finite τ] [DecidableEq ι]
    {σsq : ℝ} (hσ : 0 ≤ σsq)
    {A : Matrix κ ι ℂ} {B : Matrix τ ι ℂ} (hAB : A * Bᴴ = 0) :
    IndepFun (fun g : ι → ℂ ↦ A *ᵥ g) (fun g : ι → ℂ ↦ B *ᵥ g)
      (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))) := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite τ
  set C : Matrix ι ι ℂ := (σsq : ℂ) • (1 : Matrix ι ι ℂ)
  set S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := complexGaussianRealCovariance C
  have hS : S.PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 (posSemidef_ofReal_smul_one_complex hσ)
  have hcross : A.realify * S * B.realify.transpose = 0 := by
    have hS_eq : S = (σsq / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :=
      complexGaussianRealCovariance_ofReal_smul_one σsq
    rw [hS_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.realify_conjTranspose,
      ← Matrix.realify_mul, hAB, Matrix.realify_zero, smul_zero]
  have hind_real :
      IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ A.realify.toEuclideanLin x)
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ B.realify.toEuclideanLin x)
        (multivariateGaussian (complexToRealEuclidean ι 0) S) :=
    (indepFun_matrix_multivariateGaussian_iff (complexToRealEuclidean ι 0) hS
      A.realify B.realify).2 hcross
  have hind_comp := hind_real.comp
    (complexToRealEuclidean κ).symm.continuous.measurable
    (complexToRealEuclidean τ).symm.continuous.measurable
  have hlaw : HasLaw (complexToRealEuclidean ι)
      (multivariateGaussian (complexToRealEuclidean ι 0) S)
      (properComplexGaussianMeasure (0 : ι → ℂ) C) :=
    HasLaw.mk (complexToRealEuclidean ι).continuous.measurable.aemeasurable
      (map_complexToRealEuclidean_properComplexGaussianMeasure 0 C)
  have hpair : IdentDistrib
      (fun g : ι → ℂ ↦ (A *ᵥ g, B *ᵥ g))
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        ((complexToRealEuclidean κ).symm (A.realify.toEuclideanLin x),
          (complexToRealEuclidean τ).symm (B.realify.toEuclideanLin x)))
      (properComplexGaussianMeasure (0 : ι → ℂ) C)
      (multivariateGaussian (complexToRealEuclidean ι 0) S) := by
    let φ : EuclideanSpace ℝ (ι ⊕ ι) → (κ → ℂ) × (τ → ℂ) :=
      fun x ↦ ((complexToRealEuclidean κ).symm (A.realify.toEuclideanLin x),
        (complexToRealEuclidean τ).symm (B.realify.toEuclideanLin x))
    have hφ_meas : Measurable φ := by fun_prop
    have hcomp_eq : (fun g : ι → ℂ ↦ (A *ᵥ g, B *ᵥ g)) = φ ∘ complexToRealEuclidean ι := by
      funext g
      simp only [φ, Function.comp_apply, ← complexToRealEuclidean_mulVec,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hcomp_eq]
    exact ((hasLaw_map hφ_meas.aemeasurable).fun_comp hlaw).identDistrib
      (hasLaw_map hφ_meas.aemeasurable)
  exact indepFun_of_identDistrib_pair hind_comp hpair.symm

/-- **Complementary orthogonal projection independence for isotropic proper complex Gaussians.**
For any `P : Matrix ι ι ℂ` with `P * (1 - P)ᴴ = 0` (for example any Hermitian idempotent
`Pᴴ = P`, `P * P = P`, such as a rank-one orthogonal projector `P_w(g) = (⟨w, g⟩ / ‖w‖²) w`),
`g ↦ P *ᵥ g` and `g ↦ (1 - P) *ᵥ g` are independent under
`properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`. -/
theorem indepFun_mulVec_sub_one_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq)
    {P : Matrix ι ι ℂ} (hP : P * (1 - P)ᴴ = 0) :
    IndepFun (fun g : ι → ℂ ↦ P *ᵥ g) (fun g : ι → ℂ ↦ (1 - P) *ᵥ g)
      (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))) :=
  indepFun_mulVec_properComplexGaussianMeasure_of_mul_conjTranspose_eq_zero hσ hP

/-- Corollary for Hermitian idempotent (orthogonal projection) matrices `Pᴴ = P` and `P * P = P`:
`P *ᵥ g` and `(1 - P) *ᵥ g` are independent under
`properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`. -/
theorem indepFun_mulVec_sub_one_properComplexGaussianMeasure_of_isHermitian_idempotent
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq)
    {P : Matrix ι ι ℂ} (hHer : P.IsHermitian) (hIdem : P * P = P) :
    IndepFun (fun g : ι → ℂ ↦ P *ᵥ g) (fun g : ι → ℂ ↦ (1 - P) *ᵥ g)
      (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))) := by
  refine indepFun_mulVec_sub_one_properComplexGaussianMeasure hσ ?_
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHer.eq, Matrix.mul_sub, Matrix.mul_one,
    hIdem, sub_self]

end OrthogonalIndependence

/-! ### 2. Lipschitz Sub-Gaussian MGF and Tail Concentration for Proper Complex Gaussians -/

section LipschitzConcentration

private lemma dist_complexToRealEuclidean_symm_eq {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ (ι ⊕ ι)) :
    dist ((WithLp.toLp 2 ((complexToRealEuclidean ι).symm x) : EuclideanSpace ℂ ι))
      (WithLp.toLp 2 ((complexToRealEuclidean ι).symm y)) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq :
      ‖(WithLp.toLp 2 ((complexToRealEuclidean ι).symm x) : EuclideanSpace ℂ ι) -
          WithLp.toLp 2 ((complexToRealEuclidean ι).symm y)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Fintype.sum_sum_type, Real.norm_eq_abs,
      sq_abs, Complex.sq_norm, Complex.normSq_apply, complexToRealEuclidean_symm_apply_re,
      complexToRealEuclidean_symm_apply_im, Complex.sub_re, Complex.sub_im, ← pow_two,
      Finset.sum_add_distrib]
  nlinarith [norm_nonneg ((WithLp.toLp 2 ((complexToRealEuclidean ι).symm x) : EuclideanSpace ℂ ι) -
    WithLp.toLp 2 ((complexToRealEuclidean ι).symm y)), norm_nonneg (x - y)]

private lemma map_scale_stdGaussian_eq_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map
        (fun x ↦ (complexToRealEuclidean ι).symm (Real.sqrt (σsq / 2) • x)) =
      properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ)) := by
  have hscale :
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map (fun x ↦ Real.sqrt (σsq / 2) • x) =
        multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
          ((σsq / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      Matrix.PosSemidef.one (0 : EuclideanSpace ℝ (ι ⊕ ι)) (Real.sqrt (σsq / 2))
    rw [Real.sq_sqrt (by positivity : 0 ≤ σsq / 2)] at h
    simpa using h
  rw [properComplexGaussianMeasure_def, map_zero,
    complexGaussianRealCovariance_ofReal_smul_one σsq, ← hscale,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma continuous_of_euclidean_lipschitz {ι : Type*} [Fintype ι] {L : ℝ≥0}
    {f : (ι → ℂ) → ℝ} (hf : LipschitzWith L (fun z : EuclideanSpace ℂ ι ↦ f z.ofLp)) :
    Continuous f := by
  have heq : f = (fun z : EuclideanSpace ℂ ι ↦ f z.ofLp) ∘ (EuclideanSpace.equiv ι ℂ).symm := rfl
  rw [heq]
  exact hf.continuous.comp (EuclideanSpace.equiv ι ℂ).symm.continuous

/-- Any observable `f : (ι → ℂ) → ℝ` that is `L`-Lipschitz with respect to the complex Euclidean
`ℓ₂` metric (`EuclideanSpace ℂ ι`) is integrable under
`properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)`. -/
theorem integrable_of_lipschitzWith_properComplexGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq)
    {L : ℝ≥0} {f : (ι → ℂ) → ℝ}
    (hf : LipschitzWith L (fun z : EuclideanSpace ℂ ι ↦ f z.ofLp)) :
    Integrable f (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))) := by
  set φ : EuclideanSpace ℝ (ι ⊕ ι) → (ι → ℂ) :=
    fun x ↦ (complexToRealEuclidean ι).symm (Real.sqrt (σsq / 2) • x)
  have hmap := map_scale_stdGaussian_eq_properComplexGaussianMeasure (ι := ι) hσ
  set c : ℝ≥0 := (Real.sqrt (σsq / 2)).toNNReal
  have hc : (c : ℝ) = Real.sqrt (σsq / 2) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hlip : LipschitzWith (L * c) (f ∘ φ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hf.dist_le_mul
      (WithLp.toLp 2 ((complexToRealEuclidean ι).symm (Real.sqrt (σsq / 2) • x)))
      (WithLp.toLp 2 ((complexToRealEuclidean ι).symm (Real.sqrt (σsq / 2) • y)))
    rw [dist_complexToRealEuclidean_symm_eq, dist_smul₀, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      at h1
    simpa only [Function.comp_apply, φ, NNReal.coe_mul, hc, mul_assoc] using h1
  have hcont_f : Continuous f := continuous_of_euclidean_lipschitz hf
  rw [← hmap, integrable_map_measure hcont_f.aestronglyMeasurable (by fun_prop)]
  exact hlip.integrable_stdGaussian

/-- **Lipschitz sub-Gaussian MGF concentration for isotropic proper complex Gaussians.**
For `0 ≤ σsq` and any observable `f : (ι → ℂ) → ℝ` that is `L`-Lipschitz with respect to the
complex Euclidean `ℓ₂` norm (`EuclideanSpace ℂ ι`), `g ↦ f g - 𝔼[f]` has sub-Gaussian MGF under
`properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)` with variance proxy
`(NNReal.pi ^ 2 / 8) * L ^ 2 * σsq.toNNReal`. -/
theorem hasSubgaussianMGF_sub_integral_properComplexGaussianMeasure_of_lipschitz
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq)
    {L : ℝ≥0} {f : (ι → ℂ) → ℝ}
    (hf : LipschitzWith L (fun z : EuclideanSpace ℂ ι ↦ f z.ofLp)) :
    HasSubgaussianMGF
      (fun g ↦ f g -
        ∫ z, f z ∂properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ)))
      (NNReal.pi ^ 2 / 8 * L ^ 2 * σsq.toNNReal)
      (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))) := by
  set μ := properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))
  set γ := stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))
  set φ : EuclideanSpace ℝ (ι ⊕ ι) → (ι → ℂ) :=
    fun x ↦ (complexToRealEuclidean ι).symm (Real.sqrt (σsq / 2) • x)
  have hmap : γ.map φ = μ := map_scale_stdGaussian_eq_properComplexGaussianMeasure (ι := ι) hσ
  have hφ_meas : Measurable φ := by fun_prop
  set c : ℝ≥0 := (Real.sqrt (σsq / 2)).toNNReal
  have hc : (c : ℝ) = Real.sqrt (σsq / 2) := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hlip : LipschitzWith (L * c) (f ∘ φ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hf.dist_le_mul
      (WithLp.toLp 2 ((complexToRealEuclidean ι).symm (Real.sqrt (σsq / 2) • x)))
      (WithLp.toLp 2 ((complexToRealEuclidean ι).symm (Real.sqrt (σsq / 2) • y)))
    rw [dist_complexToRealEuclidean_symm_eq, dist_smul₀, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      at h1
    simpa only [Function.comp_apply, φ, NNReal.coe_mul, hc, mul_assoc] using h1
  have hsub := hasSubgaussianMGF_sub_integral_stdGaussian_of_lipschitz hlip
  have hcont_f : Continuous f := continuous_of_euclidean_lipschitz hf
  have hmean : ∫ z, f z ∂μ = ∫ x, (f ∘ φ) x ∂γ := by
    rw [← hmap, integral_map hφ_meas.aemeasurable hcont_f.aestronglyMeasurable]
    rfl
  have hv_eq : NNReal.pi ^ 2 / 4 * (L * c) ^ 2 = NNReal.pi ^ 2 / 8 * L ^ 2 * σsq.toNNReal := by
    apply NNReal.coe_injective
    push_cast
    rw [hc, Real.coe_toNNReal _ hσ, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ σsq / 2)]
    ring
  rw [hv_eq] at hsub
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hcont_exp : Continuous (fun g : ι → ℂ ↦ Real.exp (t * (f g - ∫ z, f z ∂μ))) :=
      Real.continuous_exp.comp (continuous_const.mul (hcont_f.sub continuous_const))
    have hint_map := (integrable_map_measure (g := fun g : ι → ℂ ↦
      Real.exp (t * (f g - ∫ z, f z ∂μ)))
      hcont_exp.aestronglyMeasurable hφ_meas.aemeasurable).mpr
      (by simpa only [Function.comp_def, hmean] using hsub.integrable_exp_mul t)
    rwa [hmap] at hint_map
  · have hcont_exp : Continuous (fun g : ι → ℂ ↦ Real.exp (t * (f g - ∫ z, f z ∂μ))) :=
      Real.continuous_exp.comp (continuous_const.mul (hcont_f.sub continuous_const))
    have hmgf_eq :
        ∫ g, Real.exp (t * (f g - ∫ z, f z ∂μ)) ∂μ =
          ∫ x, Real.exp (t * ((f ∘ φ) x - ∫ y, (f ∘ φ) y ∂γ)) ∂γ := by
      have hm := integral_map (μ := γ) hφ_meas.aemeasurable
        (f := fun g : ι → ℂ ↦ Real.exp (t * (f g - ∫ z, f z ∂μ)))
        hcont_exp.aestronglyMeasurable
      rw [hmap] at hm
      simpa only [Function.comp_def, hmean] using hm
    rw [mgf, hmgf_eq]
    exact hsub.mgf_le t

/-- **One-sided upper tail bound for Lipschitz observables of isotropic proper complex Gaussians.**
Under `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)` (`0 ≤ σsq`), every Euclidean `L`-Lipschitz
function `f : (ι → ℂ) → ℝ` satisfies
`ℙ(f(g) - 𝔼[f(g)] ≥ t) ≤ exp (-4 * t² / (π² * L² * σsq))` for all `0 ≤ t`. -/
theorem measureReal_setOf_le_sub_integral_properComplexGaussianMeasure_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq)
    {L : ℝ≥0} {f : (ι → ℂ) → ℝ}
    (hf : LipschitzWith L (fun z : EuclideanSpace ℂ ι ↦ f z.ofLp)) {t : ℝ} (ht : 0 ≤ t) :
    (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))).real
        {g | t ≤ f g - ∫ z, f z ∂properComplexGaussianMeasure (0 : ι → ℂ)
            ((σsq : ℂ) • (1 : Matrix ι ι ℂ))} ≤
      Real.exp (-(4 * t ^ 2) / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σsq)) := by
  have hle := (hasSubgaussianMGF_sub_integral_properComplexGaussianMeasure_of_lipschitz hσ hf)
    |>.measure_ge_le ht
  refine hle.trans_eq (congrArg Real.exp ?_)
  push_cast [NNReal.coe_real_pi]
  rw [Real.coe_toNNReal _ hσ]
  ring

/-- **Two-sided tail bound for Lipschitz observables of isotropic proper complex Gaussians.**
Under `properComplexGaussianMeasure 0 ((σsq : ℂ) • 1)` (`0 ≤ σsq`), every Euclidean `L`-Lipschitz
function `f : (ι → ℂ) → ℝ` satisfies
`ℙ(|f(g) - 𝔼[f(g)]| ≥ t) ≤ 2 * exp (-4 * t² / (π² * L² * σsq))` for all `0 ≤ t`. -/
theorem measureReal_setOf_le_abs_sub_integral_properComplexGaussianMeasure_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σsq : ℝ} (hσ : 0 ≤ σsq)
    {L : ℝ≥0} {f : (ι → ℂ) → ℝ}
    (hf : LipschitzWith L (fun z : EuclideanSpace ℂ ι ↦ f z.ofLp)) {t : ℝ} (ht : 0 ≤ t) :
    (properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))).real
        {g | t ≤ |f g - ∫ z, f z ∂properComplexGaussianMeasure (0 : ι → ℂ)
            ((σsq : ℂ) • (1 : Matrix ι ι ℂ))|} ≤
      2 * Real.exp (-(4 * t ^ 2) / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σsq)) := by
  set μ := properComplexGaussianMeasure (0 : ι → ℂ) ((σsq : ℂ) • (1 : Matrix ι ι ℂ))
  set X : (ι → ℂ) → ℝ := fun g ↦ f g - ∫ z, f z ∂μ
  have hsub := hasSubgaussianMGF_sub_integral_properComplexGaussianMeasure_of_lipschitz hσ hf
  have hset : {g | t ≤ |X g|} ⊆ {g | t ≤ X g} ∪ {g | t ≤ (-X) g} := fun g hg ↦ by
    rw [Set.mem_ofPred_eq, le_abs'] at hg
    exact hg.elim (fun h1 ↦ Or.inr (by simp only [Set.mem_ofPred_eq, Pi.neg_apply]; linarith))
      Or.inl
  set v : ℝ≥0 := NNReal.pi ^ 2 / 8 * L ^ 2 * σsq.toNNReal
  have hexp_eq :
      Real.exp (-t ^ 2 / (2 * (v : ℝ))) =
        Real.exp (-(4 * t ^ 2) / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σsq)) := by
    congr 1
    dsimp only [v]
    push_cast [NNReal.coe_real_pi]
    rw [Real.coe_toNNReal _ hσ]
    ring
  calc μ.real {g | t ≤ |X g|}
      ≤ μ.real {g | t ≤ X g} + μ.real {g | t ≤ (-X) g} :=
        (measureReal_mono hset).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-(4 * t ^ 2) / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σsq)) +
          Real.exp (-(4 * t ^ 2) / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σsq)) :=
        add_le_add (hexp_eq ▸ hsub.measure_ge_le ht) (hexp_eq ▸ hsub.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-(4 * t ^ 2) / (Real.pi ^ 2 * (L : ℝ) ^ 2 * σsq)) := by ring

end LipschitzConcentration

/-! ### 3. Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- **Non-vacuity witness on `Fin 2`.** The rank-one coordinate projector `P = diag(1, 0)` on
`Fin 2` is a nontrivial Hermitian idempotent (`P ≠ 0`, `P ≠ 1`) satisfying `P * (1 - P)ᴴ = 0`, so
`P *ᵥ g` and `(1 - P) *ᵥ g` are independent under `properComplexGaussianMeasure 0 1`, while the
`1`-Lipschitz Euclidean norm `g ↦ ‖WithLp.toLp 2 g‖` obeys the two-sided sub-Gaussian tail bound. -/
theorem exists_indepFun_mulVec_properComplexGaussianMeasure_fin_two_witness :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ,
      P ≠ 0 ∧ P ≠ 1 ∧ P.IsHermitian ∧ P * P = P ∧
      IndepFun (fun g : Fin 2 → ℂ ↦ P *ᵥ g) (fun g : Fin 2 → ℂ ↦ (1 - P) *ᵥ g)
        (properComplexGaussianMeasure (0 : Fin 2 → ℂ) ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      ∀ t : ℝ, 0 ≤ t →
        (properComplexGaussianMeasure (0 : Fin 2 → ℂ)
            ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).real
          {g | t ≤ |‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Fin 2))‖ -
            ∫ z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin 2))‖
              ∂properComplexGaussianMeasure (0 : Fin 2 → ℂ)
                ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))|} ≤
          2 * Real.exp (-(4 * t ^ 2) / Real.pi ^ 2) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  have hne0 : P ≠ 0 := fun h ↦ by
    have := congr_fun₂ h 0 0
    simp [P] at this
  have hne1 : P ≠ 1 := fun h ↦ by
    have := congr_fun₂ h 1 1
    simp [P] at this
  have hHer : P.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hIdem : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp
  refine ⟨P, hne0, hne1, hHer, hIdem, ?_, ?_⟩
  · rw [h1]
    exact indepFun_mulVec_sub_one_properComplexGaussianMeasure_of_isHermitian_idempotent
      zero_le_one hHer hIdem
  · intro t ht
    rw [h1]
    let f : (Fin 2 → ℂ) → ℝ := fun g ↦ ‖(WithLp.toLp 2 g : EuclideanSpace ℂ (Fin 2))‖
    have hlip : LipschitzWith 1 (fun z : EuclideanSpace ℂ (Fin 2) ↦ f z.ofLp) := by
      simpa [f] using (lipschitzWith_one_norm (E := EuclideanSpace ℂ (Fin 2)))
    simpa [f] using measureReal_setOf_le_abs_sub_integral_properComplexGaussianMeasure_le
      (σsq := 1) zero_le_one (f := f) hlip ht

end Witness

end ProbabilityTheory
