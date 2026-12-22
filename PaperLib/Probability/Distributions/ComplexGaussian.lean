module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Moments, Independence, and Linear MMSE for Proper Complex Gaussians

Second- and fourth-order norm moments, expectation and squared-norm expectation of inner products
and bilinear forms of independent isotropic proper complex Gaussian vectors, characterization of
independence of complex linear images via cross-covariance vanishing, and the orthogonal linear
MMSE decomposition for isotropic proper complex Gaussian observations.

## Main declarations

* `ProbabilityTheory.posSemidef_ofReal_smul_one`: positive semidefiniteness of nonnegative real
  scalar multiples of the complex identity matrix.
* `ProbabilityTheory.integrable_normSq_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_normSq_properComplexGaussianMeasure`: integrability and expectation
  `(Fintype.card ι : ℝ) * γ` of `∑ i, ‖Z ω i‖ ^ 2` for isotropic proper complex Gaussians.
* `ProbabilityTheory.integrable_normSq_sq_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_normSq_sq_properComplexGaussianMeasure`: integrability and fourth
  moment `(Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) * γ ^ 2` of
  `(∑ i, ‖Z ω i‖ ^ 2) ^ 2`.
* `ProbabilityTheory.integrable_inner_properComplexGaussianMeasure_of_indep`,
  `ProbabilityTheory.integral_inner_properComplexGaussianMeasure_of_indep`,
  `ProbabilityTheory.integral_normSq_inner_properComplexGaussianMeasure_of_indep`: integrability,
  zero mean, and second modulus moment `(Fintype.card ι : ℝ) * γ₁ * γ₂` for inner products of
  independent isotropic proper complex Gaussian vectors.
* `ProbabilityTheory.integrable_bilinear_properComplexGaussianMeasure_of_indep`,
  `ProbabilityTheory.integral_bilinear_properComplexGaussianMeasure_of_indep`,
  `ProbabilityTheory.integral_normSq_bilinear_properComplexGaussianMeasure_of_indep`: integrability,
  zero mean, and second modulus moment `(Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * β * γ₁ * γ₂`
  for bilinear forms in independent isotropic proper complex Gaussian vectors and matrices.
* `ProbabilityTheory.indepFun_complexMatrix_of_hasLaw_properComplexGaussianMeasure`:
  equivalence `IndepFun (fun ω ↦ A *ᵥ Z ω) (fun ω ↦ B *ᵥ Z ω) P ↔ A * C * Bᴴ = 0` for linear
  images of a proper complex Gaussian vector.
* `ProbabilityTheory.properComplexGaussian_mmse_decomposition`: marginal laws, independence, and
  cross-inner-product second moment of the linear MMSE estimate and estimation error.
* `ProbabilityTheory.properComplexGaussian_fin_two_witness`: concrete non-vacuity witness on
  `Fin 2 → ℂ` verifying the fourth-moment identity and MMSE decomposition.

## Formalization notes

None.

## References

* Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, Michail Matthaiou, *Network-Assisted
  Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies*, arXiv:2304.07161 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Positive Semidefiniteness and Coordinate Moment Helpers -/

section Helpers

/-- Any nonnegative real scalar multiple of the complex identity matrix is Hermitian positive
semidefinite. -/
theorem posSemidef_ofReal_smul_one {ι : Type*} [DecidableEq ι]
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((γ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have h : ((γ : ℂ) • (1 : Matrix ι ι ℂ)) = γ • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [h]
  exact Matrix.PosSemidef.one.smul hγ

private lemma memLp_two_eval_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i : ι) :
    MemLp (fun ω ↦ Z ω i) 2 P :=
  hZ.memLp_fun_comp
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C i 2 (by simp))

private lemma integrable_eval_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i : ι) :
    Integrable (fun ω ↦ Z ω i) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  exact (memLp_two_eval_properComplexGaussianMeasure hZ i).integrable one_le_two

private lemma integrable_star_eval_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i : ι) :
    Integrable (fun ω ↦ star (Z ω i)) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  exact (memLp_two_eval_properComplexGaussianMeasure hZ i).star.integrable one_le_two

private lemma integrable_eval_mul_star_eval_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (i j : ι) :
    Integrable (fun ω ↦ Z ω i * star (Z ω j)) P :=
  (memLp_two_eval_properComplexGaussianMeasure hZ i).integrable_mul
    (memLp_two_eval_properComplexGaussianMeasure hZ j).star

private lemma integral_eval_properComplexGaussianMeasure_zero
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (i : ι) :
    ∫ ω, Z ω i ∂P = 0 := by
  have hcomp := hZ.integral_comp (f := fun z : ι → ℂ ↦ z i)
    (Measurable.aestronglyMeasurable (by fun_prop))
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp]
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm
      (IsGaussian.integrable_id (μ := properComplexGaussianMeasure 0 C))
  simpa [TauCeti.Probability.integral_id_properComplexGaussianMeasure] using hproj

private lemma integral_eval_mul_star_eval_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {γ : ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P) (hγ : 0 ≤ γ)
    (i j : ι) :
    ∫ ω, Z ω i * star (Z ω j) ∂P = if i = j then (γ : ℂ) else 0 := by
  have hcomp := hZ.integral_comp (f := fun z : ι → ℂ ↦ z i * star (z j))
    (Measurable.aestronglyMeasurable (by fun_prop))
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp]
  have hC : ((γ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := posSemidef_ofReal_smul_one hγ
  have hcov := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j
  simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hcov

end Helpers

/-! ### Second and Fourth Norm Moments -/

section NormMoments

/-- The squared Euclidean norm `∑ i, ‖Z ω i‖ ^ 2` of an isotropic proper complex Gaussian random
vector is integrable. -/
theorem integrable_normSq_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {γ : ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P) :
    Integrable (fun ω ↦ ∑ i : ι, ‖Z ω i‖ ^ 2) P := by
  have hint : Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2)
      (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      0 ((γ : ℂ) • (1 : Matrix ι ι ℂ)) i
  exact hZ.integrable_fun_comp hint

/-- The expected squared Euclidean norm of a centered isotropic proper complex Gaussian vector
`Z ~ CN(0, γ I)` is `(Fintype.card ι : ℝ) * γ`. -/
theorem integral_normSq_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {γ : ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P) (hγ : 0 ≤ γ) :
    ∫ ω, (∑ i : ι, ‖Z ω i‖ ^ 2) ∂P = (Fintype.card ι : ℝ) * γ := by
  have hC : ((γ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := posSemidef_ofReal_smul_one hγ
  have hmeas : Measurable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ by fun_prop
  have hcomp := hZ.integral_comp hmeas.aestronglyMeasurable
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      0 ((γ : ℂ) • (1 : Matrix ι ι ℂ)) i]
  have hterm (i : ι) :
      ∫ z : ι → ℂ, ‖z i‖ ^ 2 ∂properComplexGaussianMeasure 0 ((γ : ℂ) • 1) = γ := by
    simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC i
  simp_rw [hterm]
  simp [mul_comm]

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma normSq_sq_eq_re_sum {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (∑ i : ι, ‖z i‖ ^ 2) ^ 2 =
      (∑ i : ι, ∑ j : ι, z i * star (z i) * z j * star (z j)).re := by
  have hterm (i : ι) : (‖z i‖ : ℂ) ^ 2 = z i * star (z i) := by
    rw [← Complex.ofReal_pow, ofReal_norm_sq]
  have hcast :
      (((∑ i : ι, ‖z i‖ ^ 2) ^ 2 : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι, z i * star (z i) * z j * star (z j) := by
    push_cast
    simp_rw [hterm, sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simpa only [Complex.ofReal_re] using congrArg Complex.re hcast

private lemma integrable_four_coord_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : ι → ℂ) (C : Matrix ι ι ℂ) (a b c d : ι) :
    Integrable (fun z : ι → ℂ ↦ (z a - m a) * star (z b - m b) * (z c - m c) * star (z d - m d))
      (properComplexGaussianMeasure m C) := by
  have h := TauCeti.Probability.integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    m C (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ![a, c] ![b, d]
    (fun k ↦ m (![a, c] k)) (fun k ↦ m (![b, d] k))
  exact h.congr (Filter.Eventually.of_forall fun z ↦ by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

private lemma integral_four_coord_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (a b c d : ι) :
    ∫ z : ι → ℂ, (z a - m a) * star (z b - m b) * (z c - m c) * star (z d - m d)
        ∂properComplexGaussianMeasure m C =
      C a b * C c d + C a d * C c b := by
  have h := TauCeti.Probability.integral_sub_mul_prod_mul_prod_conj_sub_properComplexGaussianMeasure
    m hC ({()} : Finset Unit) (Finset.univ : Finset (Fin 2)) (fun _ ↦ c) ![b, d] a
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Fin.sum_univ_two, he0, he1] at h
  simp only [Finset.prod_singleton, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure m hC c d,
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure m hC c b] at h
  calc ∫ z : ι → ℂ, (z a - m a) * star (z b - m b) * (z c - m c) * star (z d - m d)
          ∂properComplexGaussianMeasure m C
      = ∫ z : ι → ℂ, (z a - m a) * (z c - m c) * (star (z b - m b) * star (z d - m d))
          ∂properComplexGaussianMeasure m C :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = C a b * C c d + C a d * C c b := h

private lemma integrable_normSq_sq_measure {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ) :
    Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ∑ j : ι, z i * star (z i) * z j * star (z j))
      (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  simpa using integrable_four_coord_properComplexGaussianMeasure
    0 ((γ : ℂ) • (1 : Matrix ι ι ℂ)) i i j j

/-- The fourth norm moment `(∑ i, ‖Z ω i‖ ^ 2) ^ 2` of an isotropic proper complex Gaussian random
vector is integrable. -/
theorem integrable_normSq_sq_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {γ : ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P) :
    Integrable (fun ω ↦ (∑ i : ι, ‖Z ω i‖ ^ 2) ^ 2) P := by
  have hint : Integrable (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2)
      (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) := by
    have hre := (integrable_normSq_sq_measure (ι := ι) γ).re
    simp_rw [RCLike.re_eq_complex_re, ← normSq_sq_eq_re_sum] at hre
    exact hre
  exact hZ.integrable_fun_comp hint

/-- The fourth norm moment of a centered isotropic proper complex Gaussian vector `Z ~ CN(0, γ I)`
equals `(Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) * γ ^ 2`. -/
theorem integral_normSq_sq_properComplexGaussianMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {γ : ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P) (hγ : 0 ≤ γ) :
    ∫ ω, (∑ i : ι, ‖Z ω i‖ ^ 2) ^ 2 ∂P =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) * γ ^ 2 := by
  have hC : ((γ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := posSemidef_ofReal_smul_one hγ
  have hmeas : Measurable (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ by fun_prop).pow_const 2
  have hcomp := hZ.integral_comp hmeas.aestronglyMeasurable
  dsimp only [Function.comp_apply] at hcomp
  rw [hcomp]
  simp_rw [normSq_sq_eq_re_sum]
  rw [← RCLike.re_eq_complex_re, integral_re (integrable_normSq_sq_measure (ι := ι) γ)]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ by
      simpa using integrable_four_coord_properComplexGaussianMeasure
        0 ((γ : ℂ) • (1 : Matrix ι ι ℂ)) i i j j]
  have hinner (i : ι) :
      ∫ z : ι → ℂ, ∑ j : ι, z i * star (z i) * z j * star (z j)
          ∂properComplexGaussianMeasure 0 ((γ : ℂ) • 1) =
        ∑ j : ι, (((γ : ℂ) • (1 : Matrix ι ι ℂ)) i i * ((γ : ℂ) • (1 : Matrix ι ι ℂ)) j j +
          ((γ : ℂ) • (1 : Matrix ι ι ℂ)) i j * ((γ : ℂ) • (1 : Matrix ι ι ℂ)) j i) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ by
      simpa using integrable_four_coord_properComplexGaussianMeasure
        0 ((γ : ℂ) • (1 : Matrix ι ι ℂ)) i i j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using integral_four_coord_properComplexGaussianMeasure 0 hC i i j j
  simp_rw [hinner]
  have hsum :
      (∑ i : ι, ∑ j : ι,
          (((γ : ℂ) • (1 : Matrix ι ι ℂ)) i i * ((γ : ℂ) • (1 : Matrix ι ι ℂ)) j j +
            ((γ : ℂ) • (1 : Matrix ι ι ℂ)) i j * ((γ : ℂ) • (1 : Matrix ι ι ℂ)) j i)) =
        (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) * γ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.smul_apply, Matrix.one_apply, reduceIte, smul_eq_mul, mul_one,
      Finset.sum_add_distrib]
    have h1 :
        (∑ _i : ι, ∑ _j : ι, (γ : ℂ) * (γ : ℂ)) =
          ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * γ ^ 2 : ℂ) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have h2 :
        (∑ i : ι, ∑ j : ι,
          ((γ : ℂ) * if i = j then 1 else 0) * ((γ : ℂ) * if j = i then 1 else 0)) =
          ((Fintype.card ι : ℝ) * γ ^ 2 : ℂ) := by
      have hterm (i j : ι) :
          ((γ : ℂ) * if i = j then 1 else 0) * ((γ : ℂ) * if j = i then 1 else 0) =
            if j = i then (γ : ℂ) ^ 2 else 0 := by
        by_cases hij : i = j
        · subst hij; simp [sq]
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Complex.ofReal_natCast]
    rw [h1, h2]
    push_cast
    ring
  rw [hsum, RCLike.re_eq_complex_re, Complex.ofReal_re]

end NormMoments

/-! ### Inner Products and Bilinear Forms of Independent Isotropic Gaussians -/

section InnerAndBilinear

/-- The complex inner product `∑ i, U ω i * star (V ω i)` of two independent isotropic proper
complex Gaussian vectors is integrable. -/
theorem integrable_inner_properComplexGaussianMeasure_of_indep
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {U V : Ω → ι → ℂ} {γ₁ γ₂ : ℝ}
    (hUV : IndepFun U V P)
    (hU : HasLaw U (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hV : HasLaw V (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) :
    Integrable (fun ω ↦ ∑ i : ι, U ω i * star (V ω i)) P := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hind : IndepFun (fun ω ↦ U ω i) (fun ω ↦ star (V ω i)) P :=
    IndepFun.comp (φ := fun u : ι → ℂ ↦ u i) (ψ := fun v : ι → ℂ ↦ star (v i)) hUV
      (by fun_prop) (by fun_prop)
  exact hind.integrable_mul
    (integrable_eval_properComplexGaussianMeasure hU i)
    (integrable_star_eval_properComplexGaussianMeasure hV i)

/-- The complex inner product of two independent centered isotropic proper complex Gaussian vectors
has expectation zero. -/
theorem integral_inner_properComplexGaussianMeasure_of_indep
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {U V : Ω → ι → ℂ} {γ₁ γ₂ : ℝ}
    (hUV : IndepFun U V P)
    (hU : HasLaw U (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hV : HasLaw V (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) :
    ∫ ω, (∑ i : ι, U ω i * star (V ω i)) ∂P = 0 := by
  have hind (i : ι) : IndepFun (fun ω ↦ U ω i) (fun ω ↦ star (V ω i)) P :=
    IndepFun.comp (φ := fun u : ι → ℂ ↦ u i) (ψ := fun v : ι → ℂ ↦ star (v i)) hUV
      (by fun_prop) (by fun_prop)
  have hint (i : ι) : Integrable (fun ω ↦ U ω i * star (V ω i)) P :=
    (hind i).integrable_mul
      (integrable_eval_properComplexGaussianMeasure hU i)
      (integrable_star_eval_properComplexGaussianMeasure hV i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(hind i).integral_fun_mul_eq_mul_integral
    (integrable_eval_properComplexGaussianMeasure hU i).aestronglyMeasurable
    (integrable_star_eval_properComplexGaussianMeasure hV i).aestronglyMeasurable]
  simp [integral_eval_properComplexGaussianMeasure_zero hU i]

private lemma normSq_inner_eq_re_sum {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i : ι, u i * star (v i)‖ ^ 2 =
      (∑ i : ι, ∑ j : ι, (u i * star (u j)) * (v j * star (v i))).re := by
  have hcast :
      ((‖∑ i : ι, u i * star (v i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι, (u i * star (u j)) * (v j * star (v i)) := by
    rw [ofReal_norm_sq]
    simp_rw [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re hcast

/-- The expected squared modulus `‖∑ i, U ω i * star (V ω i)‖ ^ 2` of the inner product of two
independent centered isotropic proper complex Gaussian vectors `U ~ CN(0, γ₁ I)` and
`V ~ CN(0, γ₂ I)` equals `(Fintype.card ι : ℝ) * γ₁ * γ₂`. -/
theorem integral_normSq_inner_properComplexGaussianMeasure_of_indep
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {U V : Ω → ι → ℂ} {γ₁ γ₂ : ℝ}
    (hUV : IndepFun U V P)
    (hU : HasLaw U (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P) (hγ₁ : 0 ≤ γ₁)
    (hV : HasLaw V (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) (hγ₂ : 0 ≤ γ₂) :
    ∫ ω, ‖∑ i : ι, U ω i * star (V ω i)‖ ^ 2 ∂P = (Fintype.card ι : ℝ) * γ₁ * γ₂ := by
  have hind_pair (i j : ι) :
      IndepFun (fun ω ↦ U ω i * star (U ω j)) (fun ω ↦ V ω j * star (V ω i)) P :=
    IndepFun.comp (φ := fun u : ι → ℂ ↦ u i * star (u j))
      (ψ := fun v : ι → ℂ ↦ v j * star (v i)) hUV (by fun_prop) (by fun_prop)
  have hint_pair (i j : ι) :
      Integrable (fun ω ↦ (U ω i * star (U ω j)) * (V ω j * star (V ω i))) P :=
    (hind_pair i j).integrable_mul
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hU i j)
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hV j i)
  have hint_sum :
      Integrable (fun ω ↦ ∑ i : ι, ∑ j : ι, (U ω i * star (U ω j)) * (V ω j * star (V ω i))) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_pair i j
  simp_rw [normSq_inner_eq_re_sum]
  rw [← RCLike.re_eq_complex_re, integral_re hint_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
  have hterm (i j : ι) :
      ∫ ω, (U ω i * star (U ω j)) * (V ω j * star (V ω i)) ∂P =
        if j = i then ((γ₁ * γ₂ : ℝ) : ℂ) else 0 := by
    rw [(hind_pair i j).integral_fun_mul_eq_mul_integral
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hU i j).aestronglyMeasurable
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hV j i).aestronglyMeasurable]
    rw [integral_eval_mul_star_eval_properComplexGaussianMeasure hU hγ₁ i j,
      integral_eval_mul_star_eval_properComplexGaussianMeasure hV hγ₂ j i]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  have hinner (i : ι) :
      (∫ ω, ∑ j : ι, (U ω i * star (U ω j)) * (V ω j * star (V ω i)) ∂P) =
        ((γ₁ * γ₂ : ℝ) : ℂ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  simp_rw [hinner]
  simp [mul_assoc]

private lemma integrable_bilinear_term
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : Ω → ι → ℂ} {Z : Ω → (ι × κ) → ℂ} {v : Ω → κ → ℂ} {γ₁ β γ₂ : ℝ}
    (huv : IndepFun u v P)
    (huvZ : IndepFun (fun ω ↦ (u ω, v ω)) Z P)
    (hu : HasLaw u (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P)
    (hv : HasLaw v (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P)
    (i : ι) (j : κ) :
    Integrable (fun ω ↦ (star (u ω i) * star (v ω j)) * Z ω (i, j)) P := by
  have hind_uv : IndepFun (fun ω ↦ star (u ω i)) (fun ω ↦ star (v ω j)) P :=
    IndepFun.comp (φ := fun x : ι → ℂ ↦ star (x i)) (ψ := fun y : κ → ℂ ↦ star (y j)) huv
      (by fun_prop) (by fun_prop)
  have hint_uv : Integrable (fun ω ↦ star (u ω i) * star (v ω j)) P :=
    hind_uv.integrable_mul
      (integrable_star_eval_properComplexGaussianMeasure hu i)
      (integrable_star_eval_properComplexGaussianMeasure hv j)
  have hind_uvZ : IndepFun (fun ω ↦ star (u ω i) * star (v ω j)) (fun ω ↦ Z ω (i, j)) P :=
    IndepFun.comp (φ := fun p : (ι → ℂ) × (κ → ℂ) ↦ star (p.1 i) * star (p.2 j))
      (ψ := fun z : (ι × κ) → ℂ ↦ z (i, j)) huvZ (by fun_prop) (by fun_prop)
  exact hind_uvZ.integrable_mul hint_uv (integrable_eval_properComplexGaussianMeasure hZ (i, j))

/-- The bilinear form `∑ i, ∑ j, star (u ω i) * Z ω (i, j) * star (v ω j)` in mutually
independent isotropic proper complex Gaussian vectors `u`, `v` and matrix `Z` is integrable. -/
theorem integrable_bilinear_properComplexGaussianMeasure_of_indep
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : Ω → ι → ℂ} {Z : Ω → (ι × κ) → ℂ} {v : Ω → κ → ℂ} {γ₁ β γ₂ : ℝ}
    (huv : IndepFun u v P)
    (huvZ : IndepFun (fun ω ↦ (u ω, v ω)) Z P)
    (hu : HasLaw u (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P)
    (hv : HasLaw v (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) :
    Integrable (fun ω ↦ ∑ i : ι, ∑ j : κ, star (u ω i) * Z ω (i, j) * star (v ω j)) P := by
  have hrew (ω : Ω) :
      (∑ i : ι, ∑ j : κ, star (u ω i) * Z ω (i, j) * star (v ω j)) =
        ∑ i : ι, ∑ j : κ, (star (u ω i) * star (v ω j)) * Z ω (i, j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hrew]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_bilinear_term huv huvZ hu hZ hv i j

/-- The bilinear form `∑ i, ∑ j, star (u ω i) * Z ω (i, j) * star (v ω j)` in mutually
independent centered isotropic proper complex Gaussian vectors `u`, `v` and matrix `Z` has
expectation zero. -/
theorem integral_bilinear_properComplexGaussianMeasure_of_indep
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : Ω → ι → ℂ} {Z : Ω → (ι × κ) → ℂ} {v : Ω → κ → ℂ} {γ₁ β γ₂ : ℝ}
    (huv : IndepFun u v P)
    (huvZ : IndepFun (fun ω ↦ (u ω, v ω)) Z P)
    (hu : HasLaw u (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P)
    (hv : HasLaw v (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) :
    ∫ ω, (∑ i : ι, ∑ j : κ, star (u ω i) * Z ω (i, j) * star (v ω j)) ∂P = 0 := by
  have hrew (ω : Ω) :
      (∑ i : ι, ∑ j : κ, star (u ω i) * Z ω (i, j) * star (v ω j)) =
        ∑ i : ι, ∑ j : κ, (star (u ω i) * star (v ω j)) * Z ω (i, j) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hrew]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_bilinear_term huv huvZ hu hZ hv i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_bilinear_term huv huvZ hu hZ hv i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hind_uv : IndepFun (fun ω ↦ star (u ω i)) (fun ω ↦ star (v ω j)) P :=
    IndepFun.comp (φ := fun x : ι → ℂ ↦ star (x i)) (ψ := fun y : κ → ℂ ↦ star (y j)) huv
      (by fun_prop) (by fun_prop)
  have hint_uv : Integrable (fun ω ↦ star (u ω i) * star (v ω j)) P :=
    hind_uv.integrable_mul
      (integrable_star_eval_properComplexGaussianMeasure hu i)
      (integrable_star_eval_properComplexGaussianMeasure hv j)
  have hind_uvZ : IndepFun (fun ω ↦ star (u ω i) * star (v ω j)) (fun ω ↦ Z ω (i, j)) P :=
    IndepFun.comp (φ := fun p : (ι → ℂ) × (κ → ℂ) ↦ star (p.1 i) * star (p.2 j))
      (ψ := fun z : (ι × κ) → ℂ ↦ z (i, j)) huvZ (by fun_prop) (by fun_prop)
  rw [hind_uvZ.integral_fun_mul_eq_mul_integral hint_uv.aestronglyMeasurable
    (integrable_eval_properComplexGaussianMeasure hZ (i, j)).aestronglyMeasurable]
  simp [integral_eval_properComplexGaussianMeasure_zero hZ (i, j)]

private lemma normSq_bilinear_eq_re_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℂ) (Z : (ι × κ) → ℂ) (v : κ → ℂ) :
    ‖∑ i : ι, ∑ j : κ, star (u i) * Z (i, j) * star (v j)‖ ^ 2 =
      (∑ i : ι, ∑ j : κ, ∑ i' : ι, ∑ j' : κ,
        ((u i' * star (u i)) * (v j' * star (v j))) *
          (Z (i, j) * star (Z (i', j')))).re := by
  have hcast :
      ((‖∑ i : ι, ∑ j : κ, star (u i) * Z (i, j) * star (v j)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : κ, ∑ i' : ι, ∑ j' : κ,
          ((u i' * star (u i)) * (v j' * star (v j))) *
            (Z (i, j) * star (Z (i', j'))) := by
    rw [ofReal_norm_sq]
    simp_rw [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re hcast

private lemma integrable_bilinear_fourth_term
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : Ω → ι → ℂ} {Z : Ω → (ι × κ) → ℂ} {v : Ω → κ → ℂ} {γ₁ β γ₂ : ℝ}
    (huv : IndepFun u v P)
    (huvZ : IndepFun (fun ω ↦ (u ω, v ω)) Z P)
    (hu : HasLaw u (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P)
    (hv : HasLaw v (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P)
    (i i' : ι) (j j' : κ) :
    Integrable (fun ω ↦
      ((u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) *
        (Z ω (i, j) * star (Z ω (i', j')))) P := by
  have hind_uv :
      IndepFun (fun ω ↦ u ω i' * star (u ω i)) (fun ω ↦ v ω j' * star (v ω j)) P :=
    IndepFun.comp (φ := fun x : ι → ℂ ↦ x i' * star (x i))
      (ψ := fun y : κ → ℂ ↦ y j' * star (y j)) huv (by fun_prop) (by fun_prop)
  have hint_uv :
      Integrable (fun ω ↦ (u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) P :=
    hind_uv.integrable_mul
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hu i' i)
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hv j' j)
  have hind_uvZ :
      IndepFun (fun ω ↦ (u ω i' * star (u ω i)) * (v ω j' * star (v ω j)))
        (fun ω ↦ Z ω (i, j) * star (Z ω (i', j'))) P :=
    IndepFun.comp
      (φ := fun p : (ι → ℂ) × (κ → ℂ) ↦ (p.1 i' * star (p.1 i)) * (p.2 j' * star (p.2 j)))
      (ψ := fun z : (ι × κ) → ℂ ↦ z (i, j) * star (z (i', j'))) huvZ (by fun_prop) (by fun_prop)
  exact hind_uvZ.integrable_mul hint_uv
    (integrable_eval_mul_star_eval_properComplexGaussianMeasure hZ (i, j) (i', j'))

/-- The expected squared modulus `‖∑ i, ∑ j, star (u ω i) * Z ω (i, j) * star (v ω j)‖ ^ 2` for
mutually independent centered isotropic proper complex Gaussians `u ~ CN(0, γ₁ I)`,
`Z ~ CN(0, β I)`, `v ~ CN(0, γ₂ I)` equals
`(Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * β * γ₁ * γ₂`. -/
theorem integral_normSq_bilinear_properComplexGaussianMeasure_of_indep
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {u : Ω → ι → ℂ} {Z : Ω → (ι × κ) → ℂ} {v : Ω → κ → ℂ} {γ₁ β γ₂ : ℝ}
    (huv : IndepFun u v P)
    (huvZ : IndepFun (fun ω ↦ (u ω, v ω)) Z P)
    (hu : HasLaw u (properComplexGaussianMeasure 0 ((γ₁ : ℂ) • 1)) P) (hγ₁ : 0 ≤ γ₁)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P) (hβ : 0 ≤ β)
    (hv : HasLaw v (properComplexGaussianMeasure 0 ((γ₂ : ℂ) • 1)) P) (hγ₂ : 0 ≤ γ₂) :
    ∫ ω, ‖∑ i : ι, ∑ j : κ, star (u ω i) * Z ω (i, j) * star (v ω j)‖ ^ 2 ∂P =
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * β * γ₁ * γ₂ := by
  have hint_all :
      Integrable (fun ω ↦ ∑ i : ι, ∑ j : κ, ∑ i' : ι, ∑ j' : κ,
        ((u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) *
          (Z ω (i, j) * star (Z ω (i', j')))) P :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun i' _ ↦
          integrable_finsetSum Finset.univ fun j' _ ↦
            integrable_bilinear_fourth_term huv huvZ hu hZ hv i i' j j'
  simp_rw [normSq_bilinear_eq_re_sum]
  rw [← RCLike.re_eq_complex_re, integral_re hint_all]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i' _ ↦
        integrable_finsetSum Finset.univ fun j' _ ↦
          integrable_bilinear_fourth_term huv huvZ hu hZ hv i i' j j']
  have hterm (i i' : ι) (j j' : κ) :
      ∫ ω, ((u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) *
          (Z ω (i, j) * star (Z ω (i', j'))) ∂P =
        if i' = i ∧ j' = j then ((β * γ₁ * γ₂ : ℝ) : ℂ) else 0 := by
    have hind_uv :
        IndepFun (fun ω ↦ u ω i' * star (u ω i)) (fun ω ↦ v ω j' * star (v ω j)) P :=
      IndepFun.comp (φ := fun x : ι → ℂ ↦ x i' * star (x i))
        (ψ := fun y : κ → ℂ ↦ y j' * star (y j)) huv (by fun_prop) (by fun_prop)
    have hint_uv :
        Integrable (fun ω ↦ (u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) P :=
      hind_uv.integrable_mul
        (integrable_eval_mul_star_eval_properComplexGaussianMeasure hu i' i)
        (integrable_eval_mul_star_eval_properComplexGaussianMeasure hv j' j)
    have hind_uvZ :
        IndepFun (fun ω ↦ (u ω i' * star (u ω i)) * (v ω j' * star (v ω j)))
          (fun ω ↦ Z ω (i, j) * star (Z ω (i', j'))) P :=
      IndepFun.comp
        (φ := fun p : (ι → ℂ) × (κ → ℂ) ↦ (p.1 i' * star (p.1 i)) * (p.2 j' * star (p.2 j)))
        (ψ := fun z : (ι × κ) → ℂ ↦ z (i, j) * star (z (i', j'))) huvZ (by fun_prop) (by fun_prop)
    rw [hind_uvZ.integral_fun_mul_eq_mul_integral hint_uv.aestronglyMeasurable
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure
        hZ (i, j) (i', j')).aestronglyMeasurable]
    rw [hind_uv.integral_fun_mul_eq_mul_integral
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hu i' i).aestronglyMeasurable
      (integrable_eval_mul_star_eval_properComplexGaussianMeasure hv j' j).aestronglyMeasurable]
    rw [integral_eval_mul_star_eval_properComplexGaussianMeasure hu hγ₁ i' i,
      integral_eval_mul_star_eval_properComplexGaussianMeasure hv hγ₂ j' j,
      integral_eval_mul_star_eval_properComplexGaussianMeasure hZ hβ (i, j) (i', j')]
    by_cases hi : i' = i <;> by_cases hj : j' = j
    · subst hi; subst hj; simp; ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have hsum_j' (i i' : ι) (j : κ) :
      (∫ ω, ∑ j' : κ, ((u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) *
          (Z ω (i, j) * star (Z ω (i', j'))) ∂P) =
        if i' = i then ((β * γ₁ * γ₂ : ℝ) : ℂ) else 0 := by
    rw [integral_finsetSum Finset.univ fun j' _ ↦
      integrable_bilinear_fourth_term huv huvZ hu hZ hv i i' j j']
    simp_rw [hterm]
    by_cases hi : i' = i
    · simp only [hi, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hi]
  have hsum_i' (i : ι) (j : κ) :
      (∫ ω, ∑ i' : ι, ∑ j' : κ,
          ((u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) *
            (Z ω (i, j) * star (Z ω (i', j'))) ∂P) =
        ((β * γ₁ * γ₂ : ℝ) : ℂ) := by
    rw [integral_finsetSum Finset.univ fun i' _ ↦
      integrable_finsetSum Finset.univ fun j' _ ↦
        integrable_bilinear_fourth_term huv huvZ hu hZ hv i i' j j']
    simp_rw [hsum_j']
    simp only [Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  have hsum_j (i : ι) :
      (∫ ω, ∑ j : κ, ∑ i' : ι, ∑ j' : κ,
          ((u ω i' * star (u ω i)) * (v ω j' * star (v ω j))) *
            (Z ω (i, j) * star (Z ω (i', j'))) ∂P) =
        (Fintype.card κ : ℂ) * ((β * γ₁ * γ₂ : ℝ) : ℂ) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i' _ ↦
        integrable_finsetSum Finset.univ fun j' _ ↦
          integrable_bilinear_fourth_term huv huvZ hu hZ hv i i' j j']
    simp_rw [hsum_i']
    simp
  simp_rw [hsum_j]
  simp [mul_assoc]

end InnerAndBilinear

/-! ### Complex Linear Image Independence and MMSE Decomposition -/

section LinearIndependenceAndMMSE

/-- Two complex linear images `A *ᵥ Z` and `B *ᵥ Z` of a proper complex Gaussian random vector
`Z ~ CN(m, C)` (with `C` Hermitian positive semidefinite) are independent if and only if their
cross-covariance matrix `A * C * Bᴴ` vanishes. -/
theorem indepFun_complexMatrix_of_hasLaw_properComplexGaussianMeasure
    {Ω ι κ τ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Finite κ] [Finite τ] [DecidableEq ι]
    {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) P) (hC : C.PosSemidef)
    (A : Matrix κ ι ℂ) (B : Matrix τ ι ℂ) :
    IndepFun (fun ω ↦ A *ᵥ Z ω) (fun ω ↦ B *ᵥ Z ω) P ↔ A * C * Bᴴ = 0 := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite τ
  have hZ_real :
      HasLaw (fun ω ↦ complexToRealEuclidean ι (Z ω))
        (multivariateGaussian (complexToRealEuclidean ι m) (complexGaussianRealCovariance C)) P :=
    hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hreal_iff :=
    TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
      hS hZ_real A.realify B.realify
  have hA_eq :
      (fun ω ↦ A.realify.toEuclideanLin (complexToRealEuclidean ι (Z ω))) =
        fun ω ↦ complexToRealEuclidean κ (A *ᵥ Z ω) := by
    funext ω
    exact (complexToRealEuclidean_mulVec A (Z ω)).symm
  have hB_eq :
      (fun ω ↦ B.realify.toEuclideanLin (complexToRealEuclidean ι (Z ω))) =
        fun ω ↦ complexToRealEuclidean τ (B *ᵥ Z ω) := by
    funext ω
    exact (complexToRealEuclidean_mulVec B (Z ω)).symm
  have hind_iff :
      IndepFun (fun ω ↦ A *ᵥ Z ω) (fun ω ↦ B *ᵥ Z ω) P ↔
        IndepFun (fun ω ↦ complexToRealEuclidean κ (A *ᵥ Z ω))
          (fun ω ↦ complexToRealEuclidean τ (B *ᵥ Z ω)) P := by
    constructor
    · intro hind
      exact IndepFun.comp hind (complexToRealEuclidean κ).continuous.measurable
        (complexToRealEuclidean τ).continuous.measurable
    · intro hind
      have hcomp := IndepFun.comp hind (complexToRealEuclidean κ).symm.continuous.measurable
        (complexToRealEuclidean τ).symm.continuous.measurable
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hcomp
  have hcross_iff :
      A.realify * complexGaussianRealCovariance C * B.realify.transpose = 0 ↔ A * C * Bᴴ = 0 := by
    rw [complexGaussianRealCovariance_def, ← Matrix.realify_conjTranspose B, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.realify_mul, ← Matrix.realify_mul, smul_eq_zero,
      ← Matrix.realify_zero (𝕜 := ℂ), Matrix.realify_inj]
    simp only [inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [hind_iff, ← hA_eq, ← hB_eq, hreal_iff, hcross_iff]

private lemma posSemidef_fromBlocks_diag {ι : Type*} [Finite ι]
    {A D : Matrix ι ι ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hHerm : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hD.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  have hquad :
      star z ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) +
          star (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Pi.star_apply, Function.comp_apply]
  rw [hquad]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma fromCols_smul_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (x y : ι → ℂ) :
    Matrix.fromCols ((a : ℂ) • (1 : Matrix ι ι ℂ)) ((b : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ
      Sum.elim x y = (a : ℂ) • x + (b : ℂ) • y := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private lemma fromCols_mul_fromBlocks_mul_conjTranspose
    (ι : Type*) [Fintype ι] [DecidableEq ι] (a b a' b' β : ℝ) :
    Matrix.fromCols ((a : ℂ) • (1 : Matrix ι ι ℂ)) ((b : ℂ) • (1 : Matrix ι ι ℂ)) *
      Matrix.fromBlocks ((β : ℂ) • (1 : Matrix ι ι ℂ)) 0 0 (1 : Matrix ι ι ℂ) *
      (Matrix.fromCols ((a' : ℂ) • (1 : Matrix ι ι ℂ)) ((b' : ℂ) • (1 : Matrix ι ι ℂ)))ᴴ =
      (((a * β * a' + b * b' : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij, Matrix.fromCols, Matrix.fromBlocks, Matrix.one_apply]
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, Matrix.fromCols, Matrix.fromBlocks, Matrix.one_apply]

/-- **Linear MMSE orthogonal decomposition for isotropic proper complex Gaussians.**
Given jointly proper complex Gaussian signal `g ~ CN(0, β I)` and independent standard noise
`w ~ CN(0, I)` with `0 ≤ β`, and observation `y = √s • g + w` (`0 ≤ s`), the linear MMSE
estimator `gHat = c • y` (`c = √s * β / (s * β + 1)`) and estimation error `gTilde = g - gHat`
are independent proper complex Gaussian vectors with `gHat ~ CN(0, γ I)` and
`gTilde ~ CN(0, (β - γ) I)` where `γ = s * β ^ 2 / (s * β + 1)`, and
`E[‖∑ i, gTilde i * star (gHat i)‖ ^ 2] = (Fintype.card ι : ℝ) * γ * (β - γ)`. -/
theorem properComplexGaussian_mmse_decomposition
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {g w : Ω → ι → ℂ} {β s : ℝ}
    (hgw : HasLaw (fun ω ↦ Sum.elim (g ω) (w ω))
      (properComplexGaussianMeasure 0
        (Matrix.fromBlocks ((β : ℂ) • (1 : Matrix ι ι ℂ)) 0 0 1)) P)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    let y : Ω → ι → ℂ := fun ω ↦ (Real.sqrt s : ℂ) • g ω + w ω
    let c : ℝ := Real.sqrt s * β / (s * β + 1)
    let gHat : Ω → ι → ℂ := fun ω ↦ (c : ℂ) • y ω
    let gTilde : Ω → ι → ℂ := fun ω ↦ g ω - gHat ω
    let γ : ℝ := s * β ^ 2 / (s * β + 1)
    HasLaw g (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P ∧
      HasLaw gHat (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P ∧
      HasLaw gTilde (properComplexGaussianMeasure 0 (((β - γ) : ℂ) • 1)) P ∧
      IndepFun gHat gTilde P ∧
      ∫ ω, ‖∑ i : ι, gTilde ω i * star (gHat ω i)‖ ^ 2 ∂P =
        (Fintype.card ι : ℝ) * γ * (β - γ) := by
  intro y c gHat gTilde γ
  let C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    Matrix.fromBlocks ((β : ℂ) • (1 : Matrix ι ι ℂ)) 0 0 (1 : Matrix ι ι ℂ)
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag (posSemidef_ofReal_smul_one hβ)
    Matrix.PosSemidef.one
  have hg : HasLaw g (properComplexGaussianMeasure 0 ((β : ℂ) • 1)) P := by
    have hcomp := hgw.comp_properComplexGaussianMeasure hC Sum.inl
    have hsub : C.submatrix Sum.inl Sum.inl = (β : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [C]
    have hfn : (fun ω ↦ (Sum.elim (g ω) (w ω)) ∘ Sum.inl) = g := by
      funext ω
      ext i
      rfl
    have hzero : ((0 : ι ⊕ ι → ℂ) ∘ Sum.inl) = 0 := rfl
    rw [hfn, hzero, hsub] at hcomp
    exact hcomp
  let A : Matrix ι (ι ⊕ ι) ℂ :=
    Matrix.fromCols (((c * Real.sqrt s : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
      ((c : ℂ) • (1 : Matrix ι ι ℂ))
  let B : Matrix ι (ι ⊕ ι) ℂ :=
    Matrix.fromCols (((1 - c * Real.sqrt s : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
      (((-c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
  have hA_apply : (fun ω ↦ A *ᵥ Sum.elim (g ω) (w ω)) = gHat := by
    funext ω
    rw [fromCols_smul_one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, gHat, y, c]
    ring
  have hB_apply : (fun ω ↦ B *ᵥ Sum.elim (g ω) (w ω)) = gTilde := by
    funext ω
    rw [fromCols_smul_one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_neg, gTilde, gHat, y, c]
    ring
  have hden : s * β + 1 ≠ 0 := by positivity
  have hsqrt : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs
  have hc_sqrt : c * Real.sqrt s = s * β / (s * β + 1) := by
    dsimp only [c]
    calc
      Real.sqrt s * β / (s * β + 1) * Real.sqrt s
        = (Real.sqrt s * Real.sqrt s) * β / (s * β + 1) := by ring
      _ = s * β / (s * β + 1) := by rw [hsqrt]
  have hc_sq : c ^ 2 = s * β ^ 2 / (s * β + 1) ^ 2 := by
    dsimp only [c]
    rw [div_pow, mul_pow, Real.sq_sqrt hs]
  have hACA : A * C * Aᴴ = (γ : ℂ) • (1 : Matrix ι ι ℂ) := by
    have h1 := fromCols_mul_fromBlocks_mul_conjTranspose ι (c * Real.sqrt s) c (c * Real.sqrt s) c β
    have hscalar : (c * Real.sqrt s) * β * (c * Real.sqrt s) + c * c = γ := by
      have hsq : c * c = c ^ 2 := (sq c).symm
      rw [hc_sqrt, hsq, hc_sq]
      dsimp only [γ]
      field_simp [hden]
    rw [hscalar] at h1
    exact h1
  have hBCB : B * C * Bᴴ = (((β - γ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
    have h1 := fromCols_mul_fromBlocks_mul_conjTranspose ι
      (1 - c * Real.sqrt s) (-c) (1 - c * Real.sqrt s) (-c) β
    have hscalar :
        (((1 - c * Real.sqrt s) * β * (1 - c * Real.sqrt s) + (-c) * (-c) : ℝ) : ℂ) =
          (β : ℂ) - (γ : ℂ) := by
      rw [← Complex.ofReal_sub]
      congr 1
      have hsq : (-c) * (-c) = c ^ 2 := by ring
      rw [hc_sqrt, hsq, hc_sq]
      dsimp only [γ]
      field_simp [hden]
      ring
    rw [hscalar] at h1
    exact h1
  have hACB : A * C * Bᴴ = 0 := by
    have h1 := fromCols_mul_fromBlocks_mul_conjTranspose ι
      (c * Real.sqrt s) c (1 - c * Real.sqrt s) (-c) β
    have hscalar : (c * Real.sqrt s) * β * (1 - c * Real.sqrt s) + c * (-c) = 0 := by
      have hsq : c * (-c) = -(c ^ 2) := by ring
      rw [hc_sqrt, hsq, hc_sq]
      field_simp [hden]
      ring
    rw [hscalar, Complex.ofReal_zero, zero_smul] at h1
    exact h1
  have hA0 : (fun ω ↦ A *ᵥ Sum.elim (g ω) (w ω) + 0) = gHat := by
    simp [hA_apply]
  have hB0 : (fun ω ↦ B *ᵥ Sum.elim (g ω) (w ω) + 0) = gTilde := by
    simp [hB_apply]
  have hgHat : HasLaw gHat (properComplexGaussianMeasure 0 ((γ : ℂ) • 1)) P := by
    have haff := hgw.affine_properComplexGaussianMeasure hC A 0
    rw [hA0, Matrix.mulVec_zero, add_zero, hACA] at haff
    exact haff
  have hgTilde : HasLaw gTilde (properComplexGaussianMeasure 0 (((β - γ) : ℂ) • 1)) P := by
    have haff := hgw.affine_properComplexGaussianMeasure hC B 0
    rw [hB0, Matrix.mulVec_zero, add_zero, hBCB] at haff
    exact haff
  have hind : IndepFun gHat gTilde P := by
    have hindAB := (indepFun_complexMatrix_of_hasLaw_properComplexGaussianMeasure hgw hC A B).2 hACB
    simpa only [hA_apply, hB_apply] using hindAB
  have hγ_nonneg : 0 ≤ γ := div_nonneg (mul_nonneg hs (sq_nonneg β)) (by positivity)
  have hβγ_nonneg : 0 ≤ β - γ := by
    have hsub : β - γ = β / (s * β + 1) := by
      dsimp only [γ]
      field_simp [hden]
      ring
    rw [hsub]
    exact div_nonneg hβ (by positivity)
  have hgTilde' :
      HasLaw gTilde (properComplexGaussianMeasure 0 (((β - γ : ℝ) : ℂ) • 1)) P := by
    simpa only [Complex.ofReal_sub] using hgTilde
  refine ⟨hg, hgHat, hgTilde, hind, ?_⟩
  rw [integral_normSq_inner_properComplexGaussianMeasure_of_indep
    (IndepFun.symm hind) hgTilde' hβγ_nonneg hgHat hγ_nonneg]
  ring

end LinearIndependenceAndMMSE

/-! ### Non-Vacuity Witness on `Fin 2 → ℂ` -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2 → ℂ`:
1. At `γ = 2`, the fourth norm moment under `properComplexGaussianMeasure 0 ((2 : ℝ) • 1)` equals
   `24`.
2. On the canonical joint Gaussian space `(Fin 2 ⊕ Fin 2) → ℂ` with signal variance `β = 2` and
   SNR parameter `s = 3`, the MMSE decomposition yields independent proper complex Gaussian
   vectors `gHat ~ CN(0, (12 / 7) I)` and `gTilde ~ CN(0, (2 / 7) I)` with cross-inner-product
   second moment `48 / 49`. -/
theorem properComplexGaussian_fin_two_witness :
    let μ : Measure (Fin 2 → ℂ) :=
      properComplexGaussianMeasure 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let P : Measure (Fin 2 ⊕ Fin 2 → ℂ) :=
      properComplexGaussianMeasure 0
        (Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 1)
    let g : (Fin 2 ⊕ Fin 2 → ℂ) → Fin 2 → ℂ := fun ω ↦ ω ∘ Sum.inl
    let w : (Fin 2 ⊕ Fin 2 → ℂ) → Fin 2 → ℂ := fun ω ↦ ω ∘ Sum.inr
    let y : (Fin 2 ⊕ Fin 2 → ℂ) → Fin 2 → ℂ := fun ω ↦ (Real.sqrt 3 : ℂ) • g ω + w ω
    let gHat : (Fin 2 ⊕ Fin 2 → ℂ) → Fin 2 → ℂ :=
      fun ω ↦ ((Real.sqrt 3 * 2 / 7 : ℝ) : ℂ) • y ω
    let gTilde : (Fin 2 ⊕ Fin 2 → ℂ) → Fin 2 → ℂ := fun ω ↦ g ω - gHat ω
    (∫ z : Fin 2 → ℂ, (∑ i : Fin 2, ‖z i‖ ^ 2) ^ 2 ∂μ = 24) ∧
      HasLaw g (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P ∧
      HasLaw gHat (properComplexGaussianMeasure 0 (((12 / 7 : ℝ) : ℂ) • 1)) P ∧
      HasLaw gTilde (properComplexGaussianMeasure 0 (((2 / 7 : ℝ) : ℂ) • 1)) P ∧
      IndepFun gHat gTilde P ∧
      ∫ ω, ‖∑ i : Fin 2, gTilde ω i * star (gHat ω i)‖ ^ 2 ∂P = 48 / 49 := by
  intro μ P g w y gHat gTilde
  have h4 : ∫ z : Fin 2 → ℂ, (∑ i : Fin 2, ‖z i‖ ^ 2) ^ 2 ∂μ = 24 := by
    have hlaw : HasLaw (id : (Fin 2 → ℂ) → Fin 2 → ℂ)
        (properComplexGaussianMeasure 0 (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) μ := by
      have hcov : (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        simp [Complex.real_smul]
      rw [hcov]
      exact HasLaw.id
    have himm := integral_normSq_sq_properComplexGaussianMeasure hlaw (by norm_num)
    simpa [μ] using himm.trans (by norm_num)
  have hgw :
      HasLaw (fun ω ↦ Sum.elim (g ω) (w ω))
        (properComplexGaussianMeasure 0
          (Matrix.fromBlocks (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 1)) P := by
    have hfn : (fun ω : Fin 2 ⊕ Fin 2 → ℂ ↦ Sum.elim (g ω) (w ω)) = id := by
      funext ω
      exact Sum.elim_comp_inl_inr ω
    rw [hfn]
    exact HasLaw.id
  obtain ⟨hg, hgHat, hgTilde, hind, hint⟩ :=
    properComplexGaussian_mmse_decomposition hgw (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 3)
  have hnum_c : ((Real.sqrt 3 * (2 : ℝ) / (3 * 2 + 1) : ℝ) : ℂ) =
      ((Real.sqrt 3 * 2 / 7 : ℝ) : ℂ) := by
    congr 1
    norm_num
  have hnum_γ : ((3 * (2 : ℝ) ^ 2 / (3 * 2 + 1) : ℝ) : ℂ) = ((12 / 7 : ℝ) : ℂ) := by
    congr 1
    norm_num
  have hnum_βγ : (((2 : ℝ) : ℂ) - ((3 * (2 : ℝ) ^ 2 / (3 * 2 + 1) : ℝ) : ℂ)) =
      ((2 / 7 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]
    congr 1
    norm_num
  simp_rw [hnum_c] at hgHat hgTilde hind hint
  rw [hnum_γ] at hgHat
  rw [hnum_βγ] at hgTilde
  have hint' : ∫ ω, ‖∑ i : Fin 2, gTilde ω i * star (gHat ω i)‖ ^ 2 ∂P = 48 / 49 := by
    rw [hint]
    norm_num
  exact ⟨h4, hg, hgHat, hgTilde, hind, hint'⟩

end Witness

end ProbabilityTheory
