/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Support
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
import TauCeti.Probability.RandomMatrices.Ginibre.Invariant

/-!
# Complex Matrix-Normal Proper Gaussian Laws and Moments

Complex matrix-normal proper Gaussian laws `ProbabilityTheory.complexGaussianMatrix` and
`ProbabilityTheory.stdComplexGaussianMatrix` on `Matrix (Fin M) (Fin K) ℂ`, conjugated-row
independence (`ProbabilityTheory.map_star_row_complexGaussianMatrix`,
`ProbabilityTheory.iIndepFun_star_row_complexGaussianMatrix`), Kronecker vectorization law
(`ProbabilityTheory.posSemidef_one_kronecker`,
`ProbabilityTheory.map_vec_conjTranspose_complexGaussianMatrix`), bilinear matrix transport, column
splitting (`ProbabilityTheory.map_splitLastCol_stdComplexGaussianMatrix`), and first and second
matrix moments (`ProbabilityTheory.integral_id_complexGaussianMatrix`,
`ProbabilityTheory.integral_conjTranspose_mul_complexGaussianMatrix`).

## Main declarations

* `ProbabilityTheory.complexGaussianMatrix`, `ProbabilityTheory.stdComplexGaussianMatrix`
* `ProbabilityTheory.map_star_row_complexGaussianMatrix`,
  `ProbabilityTheory.iIndepFun_star_row_complexGaussianMatrix`,
  `ProbabilityTheory.posSemidef_one_kronecker`,
  `ProbabilityTheory.map_vec_conjTranspose_complexGaussianMatrix`,
  `ProbabilityTheory.hasLaw_vec_conjTranspose_complexGaussianMatrix`
* `ProbabilityTheory.map_mul_right_complexGaussianMatrix`,
  `ProbabilityTheory.map_mul_left_complexGaussianMatrix`,
  `ProbabilityTheory.map_mul_mul_complexGaussianMatrix`,
  `ProbabilityTheory.map_splitLastCol_stdComplexGaussianMatrix`,
  `ProbabilityTheory.indepFun_splitLastCol_stdComplexGaussianMatrix`
* `ProbabilityTheory.integral_id_complexGaussianMatrix`,
  `ProbabilityTheory.integral_conjTranspose_mul_complexGaussianMatrix`,
  `ProbabilityTheory.integral_conjTranspose_mul_complexGaussianMatrix_zero`,
  `ProbabilityTheory.integral_conjTranspose_mul_stdComplexGaussianMatrix`

## References

* Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi Wang, *Ergodic Rate Analysis of Reconfigurable
  Intelligent Surface-Aided Massive MIMO Systems with ZF Detectors*, arXiv:2107.07925 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Kronecker Matrix RealInnerProductSpace
namespace ProbabilityTheory
/-- The complex matrix-normal law `CN(m, I_M ⊗ Sigma)` on `M × K` complex matrices, defined so
that the conjugated rows `r ↦ star (X r)` are mutually independent `CN(star (m r), Sigma)`
random vectors. -/
noncomputable def complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix
    (Fin K) (Fin K) ℂ) : Measure (Matrix (Fin M) (Fin K) ℂ) := (Measure.pi fun _ : Fin M ↦
    properComplexGaussianMeasure (0 : Fin K → ℂ) Sigma).map (fun q ↦ m + Matrix.of fun r c ↦ star (q
    r c))

/-- Definitional unfolding of `ProbabilityTheory.complexGaussianMatrix`. -/
theorem complexGaussianMatrix_def (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix (Fin K)
    (Fin K) ℂ) : complexGaussianMatrix M K m Sigma = (Measure.pi fun _ : Fin M ↦
    properComplexGaussianMeasure (0 : Fin K → ℂ) Sigma).map (fun q ↦ m + Matrix.of fun r c ↦ star (q
    r c)) := rfl

/-- The standard `M × K` proper complex Gaussian matrix law `CN(0, I_M ⊗ I_K)`. -/
noncomputable def stdComplexGaussianMatrix (M K : ℕ) : Measure (Matrix (Fin M) (Fin K) ℂ) :=
    complexGaussianMatrix M K 0 1

/-- Definitional unfolding of `ProbabilityTheory.stdComplexGaussianMatrix`. -/
theorem stdComplexGaussianMatrix_def (M K : ℕ) : stdComplexGaussianMatrix M K =
    complexGaussianMatrix M K 0 1 := rfl

private noncomputable def conjRowsSubMeasurableEquiv (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) : (Fin
    M → Fin K → ℂ) ≃ᵐ Matrix (Fin M) (Fin K) ℂ where
  toFun q := m + Matrix.of fun r c ↦ star (q r c)
  invFun X r c := star (X r c - m r c)
  left_inv q := by ext r c; simp
  right_inv X := by ext r c; simp
  measurable_toFun := Measurable.of_eval_matrix _ fun r c ↦ measurable_const.add
      (continuous_star.measurable.comp ((measurable_pi_apply c).comp (measurable_pi_apply r)))
  measurable_invFun := Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦
      continuous_star.measurable.comp (Matrix.measurable_apply.sub measurable_const)

private lemma complexGaussianMatrix_eq_map_equiv (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma :
    Matrix (Fin K) (Fin K) ℂ) : complexGaussianMatrix M K m Sigma = (Measure.pi fun _ : Fin M ↦
    properComplexGaussianMeasure (0 : Fin K → ℂ) Sigma).map (conjRowsSubMeasurableEquiv M K m) :=
    rfl

/-- Every complex matrix-normal law `complexGaussianMatrix M K m Sigma` is a probability measure. -/
instance isProbabilityMeasure_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma
    : Matrix (Fin K) (Fin K) ℂ) : IsProbabilityMeasure (complexGaussianMatrix M K m Sigma) := by
  rw [complexGaussianMatrix_eq_map_equiv]; infer_instance

/-- Every standard complex Gaussian matrix law `stdComplexGaussianMatrix M K` is a probability
measure. -/
instance isProbabilityMeasure_stdComplexGaussianMatrix (M K : ℕ) : IsProbabilityMeasure
    (stdComplexGaussianMatrix M K) := isProbabilityMeasure_complexGaussianMatrix M K 0 1

/-- Joint parameter measurability of `complexGaussianMatrix M K m Sigma` in `(m, Sigma)`. -/
@[fun_prop] theorem measurable_complexGaussianMatrix (M K : ℕ) : Measurable fun p : Matrix (Fin M)
    (Fin K) ℂ × Matrix (Fin K) (Fin K) ℂ ↦ complexGaussianMatrix M K p.1 p.2 := by
  let rowProb : Matrix (Fin K) (Fin K) ℂ → ProbabilityMeasure (Fin K → ℂ) := fun Sigma ↦
      ⟨properComplexGaussianMeasure (0 : Fin K → ℂ) Sigma, inferInstance⟩; have hrow : Measurable
      rowProb := Measurable.subtype_mk <| measurable_properComplexGaussianMeasure.comp
      (measurable_const.prodMk (Matrix.measurable_of (Fin K) (Fin K) ℂ))
  have hpi : Measurable fun Sigma : Matrix (Fin K) (Fin K) ℂ ↦ Measure.pi fun _ : Fin M ↦
      properComplexGaussianMeasure (0 : Fin K → ℂ) Sigma := by
    have heq : (fun Sigma : Matrix (Fin K) (Fin K) ℂ ↦ (ProbabilityMeasure.pi fun _ : Fin M ↦
        rowProb Sigma).toMeasure) = fun Sigma ↦ Measure.pi fun _ : Fin M ↦
        properComplexGaussianMeasure (0 : Fin K → ℂ) Sigma :=
        (by funext Sigma; rw [ProbabilityMeasure.toMeasure_pi]; rfl) ; rw [← heq]; exact
        TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
          (ι := Fin M) rowProb hrow
  have hpiFin : Measurable fun Sigma : Matrix (Fin K) (Fin K) ℂ ↦ (⟨Measure.pi fun _ : Fin M ↦
      properComplexGaussianMeasure (0 : Fin K → ℂ) Sigma, inferInstance⟩ : FiniteMeasure (Fin M →
      Fin K → ℂ)) := hpi.subtype_mk; have hf : Measurable (Function.uncurry fun (m : Matrix (Fin M)
      (Fin K) ℂ) (q : Fin M → Fin K → ℂ) ↦ m + Matrix.of fun r c ↦ star (q r c)) :=
      Measurable.of_eval_matrix _ fun r c ↦ (Matrix.measurable_apply.comp measurable_fst).add
      (continuous_star.measurable.comp ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp
      measurable_snd))); exact
      (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry hf).comp
      ((hpiFin.comp measurable_snd).prodMk measurable_fst)

private lemma pi_dirac_zero (M K : ℕ) : (Measure.pi fun _ : Fin M ↦ Measure.dirac (0 : Fin K → ℂ)) =
    Measure.dirac (0 : Fin M → Fin K → ℂ) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  by_cases h : (0 : Fin M → Fin K → ℂ) ∈ Set.univ.pi s
  · simp only [Set.mem_pi, Set.mem_univ, Pi.zero_apply, forall_true_left] at h
    simp [Measure.dirac_apply' _ (.univ_pi hs), Measure.dirac_apply' _ (hs _), h]
  · simp only [Set.mem_pi, Set.mem_univ, Pi.zero_apply, forall_true_left, not_forall] at h
    obtain ⟨r, hr⟩ := h
    have hnot : (0 : Fin M → Fin K → ℂ) ∉ Set.univ.pi s := fun h0 ↦ hr (h0 r (Set.mem_univ r)); rw
        [Measure.dirac_apply' (0 : Fin M → Fin K → ℂ) (.univ_pi hs), Set.indicator_of_notMem hnot]
    refine (Finset.prod_eq_zero (Finset.mem_univ r) ?_).symm
    rw [Measure.dirac_apply' (0 : Fin K → ℂ) (hs r)]; exact Set.indicator_of_notMem hr 1

/-- When `¬ Sigma.PosSemidef`, `complexGaussianMatrix M K m Sigma` is `Measure.dirac m`. -/
theorem complexGaussianMatrix_of_not_posSemidef (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) {Sigma :
    Matrix (Fin K) (Fin K) ℂ} (hSigma : ¬ Sigma.PosSemidef) : complexGaussianMatrix M K m Sigma =
    Measure.dirac m := by
  rw [complexGaussianMatrix_eq_map_equiv, properComplexGaussianMeasure_of_not_posSemidef (0 : Fin K
      → ℂ) hSigma, pi_dirac_zero, Measure.map_dirac' (conjRowsSubMeasurableEquiv M K m).measurable];
      congr 1; ext r c; simp [conjRowsSubMeasurableEquiv]

/-- Zero covariance parameter gives the point mass at the mean matrix `m`. -/
@[simp] theorem complexGaussianMatrix_zero (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) :
    complexGaussianMatrix M K m 0 = Measure.dirac m := by
  rw [complexGaussianMatrix_eq_map_equiv]; simp only [properComplexGaussianMeasure_zero,
      pi_dirac_zero]; rw [Measure.map_dirac' (conjRowsSubMeasurableEquiv M K m).measurable]; congr
      1; ext r c; simp [conjRowsSubMeasurableEquiv]

/-- Almost surely under `complexGaussianMatrix M K m Sigma`, `Xᴴ * X` is positive semidefinite. -/
theorem ae_mem_posSemidef_conjTranspose_mul (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix
    (Fin K) (Fin K) ℂ) : ∀ᵐ X ∂complexGaussianMatrix M K m Sigma, (Xᴴ * X).PosSemidef :=
    Filter.Eventually.of_forall fun X ↦ Matrix.posSemidef_conjTranspose_mul_self X

private lemma map_injective_of_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ
    β) : Function.Injective (Measure.map e) := by
  intro μ ν h
  rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν)]; have hid : (e.symm ∘ e) = id := funext
      e.left_inv; rw [← hid, ← Measure.map_map e.symm.measurable e.measurable, ← Measure.map_map
      e.symm.measurable e.measurable, h]

@[fun_prop] private lemma measurable_vec_conjTranspose (M K : ℕ) : Measurable (fun X : Matrix (Fin
    M) (Fin K) ℂ ↦ (Xᴴ).vec) := Measurable.of_eval fun ⟨_, _⟩ ↦ continuous_star.measurable.comp
    Matrix.measurable_apply

private noncomputable def starMeasurableEquiv (ι : Type*) : (ι → ℂ) ≃ᵐ (ι → ℂ) where
  toFun w := star w
  invFun w := star w
  left_inv w := by simp
  right_inv w := by simp
  measurable_toFun := Measurable.of_eval fun i ↦ continuous_star.measurable.comp
      (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i ↦ continuous_star.measurable.comp
      (measurable_pi_apply i)

private lemma complexGaussianMatrix_eq_map_add (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma :
    Matrix (Fin K) (Fin K) ℂ) : complexGaussianMatrix M K m Sigma = (complexGaussianMatrix M K 0
    Sigma).map (fun X ↦ m + X) := by
  have hadd : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ m + X) := Measurable.of_eval_matrix _
      fun r c ↦ measurable_const.add Matrix.measurable_apply; rw
      [complexGaussianMatrix_eq_map_equiv, complexGaussianMatrix_eq_map_equiv, Measure.map_map hadd
      (conjRowsSubMeasurableEquiv M K 0).measurable]; congr 1; funext q; ext r c; simp
      [conjRowsSubMeasurableEquiv]

private lemma map_add_const_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (m
    c : ι → ℂ) (C : Matrix ι ι ℂ) : (properComplexGaussianMeasure m C).map (fun z ↦ z + c) =
    properComplexGaussianMeasure (m + c) C := by
  by_cases hC : C.PosSemidef
  · simpa only [Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using
      map_affine_properComplexGaussianMeasure m hC (1 : Matrix ι ι ℂ) c
  · rw [properComplexGaussianMeasure_of_not_posSemidef m hC,
      properComplexGaussianMeasure_of_not_posSemidef (m + c) hC, Measure.map_dirac' (by fun_prop)]

private lemma map_star_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι →
    ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) : (properComplexGaussianMeasure m C).map (fun z : ι →
    ℂ ↦ star z) = properComplexGaussianMeasure (star m) Cᵀ := by
  let d : ι ⊕ ι → ℝ := Sum.elim (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ (-1 : ℝ)); let D : Matrix (ι ⊕ ι)
      (ι ⊕ ι) ℝ := Matrix.diagonal d
  have hDmap (z : ι → ℂ) : complexToRealEuclidean ι (star z) = D.toEuclideanLin
      (complexToRealEuclidean ι z) := by
    ext k; rcases k with i | i <;> simp [D, d, Matrix.mulVec_diagonal]
  have hDcov : D * complexGaussianRealCovariance C * D.transpose = complexGaussianRealCovariance Cᵀ
      := by
    ext a b
    have him (i j : ι) : (C j i).im = -(C i j).im := by
      have h := congrArg Complex.im (hC.isHermitian.apply j i); simp only [Complex.star_def,
          Complex.conj_im] at h; linarith
    have hre (i j : ι) : (C j i).re = (C i j).re := by
      have h := congrArg Complex.re (hC.isHermitian.apply j i); simpa only [Complex.star_def,
          Complex.conj_re] using h.symm
    rw [show D.transpose = Matrix.diagonal d from Matrix.diagonal_transpose d, Matrix.mul_diagonal,
        Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [d, Sum.elim_inl, Sum.elim_inr, complexGaussianRealCovariance_inl_inl,
          complexGaussianRealCovariance_inl_inr, complexGaussianRealCovariance_inr_inl,
          complexGaussianRealCovariance_inr_inr, Matrix.transpose_apply, one_mul, mul_one, neg_mul,
          mul_neg, neg_neg]
    · rw [hre i j]
    · rw [him i j]; ring
    · rw [him i j]; ring
    · rw [hre i j]
  have hmap := map_affine_multivariateGaussian (complexToRealEuclidean ι m)
      ((posSemidef_complexGaussianRealCovariance_iff C).2 hC) D 0; rw [add_zero, hDcov] at hmap
  apply map_injective_of_equiv (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]; rw
      [Measure.map_map (by fun_prop) (by fun_prop)]; have hcomp : (complexToRealEuclidean ι ∘ fun z
      : ι → ℂ ↦ star z) = D.toEuclideanLin ∘ complexToRealEuclidean ι := funext hDmap; rw [hcomp, ←
      Measure.map_map (by fun_prop) (by fun_prop),
      map_complexToRealEuclidean_properComplexGaussianMeasure,
      map_complexToRealEuclidean_properComplexGaussianMeasure]; simpa only [add_zero, hDmap] using
      hmap

/-- Pushing `complexGaussianMatrix M K m Sigma` forward by conjugating each row yields the
product measure of independent proper complex Gaussian row laws `CN(star (m r), Sigma)`. -/
theorem map_star_rows_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix
    (Fin K) (Fin K) ℂ) : (complexGaussianMatrix M K m Sigma).map (fun X ↦ fun r : Fin M ↦ star (X
    r)) = Measure.pi fun r : Fin M ↦ properComplexGaussianMeasure (star (m r)) Sigma := by
  have hmeas : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r : Fin M ↦ star (X r)) :=
      Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ continuous_star.measurable.comp
      Matrix.measurable_apply; rw [complexGaussianMatrix_eq_map_equiv, Measure.map_map hmeas
      (conjRowsSubMeasurableEquiv M K m).measurable]
  have hcomp : ((fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun r : Fin M ↦ star (X r)) ∘
      conjRowsSubMeasurableEquiv M K m) = fun q r ↦ q r + star (m r) := by funext q r c; simp
      [conjRowsSubMeasurableEquiv, add_comm]
  rw [hcomp, Measure.pi_map_pi (f := fun r (z : Fin K → ℂ) ↦ z + star (m r)) fun _ ↦
      (measurable_id.add measurable_const).aemeasurable]; congr 1; funext r; simpa using
      map_add_const_properComplexGaussianMeasure (0 : Fin K → ℂ) (star (m r)) Sigma

/-- Under `complexGaussianMatrix M K m Sigma`, `fun X ↦ star (X r)` (the `r`-th column of `Xᴴ`)
has proper complex Gaussian law `CN(star (m r), Sigma)`. -/
theorem map_star_row_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix
    (Fin K) (Fin K) ℂ) (r : Fin M) : (complexGaussianMatrix M K m Sigma).map (fun X ↦ star (X r)) =
    properComplexGaussianMeasure (star (m r)) Sigma := by
  have hev : (fun X : Matrix (Fin M) (Fin K) ℂ ↦ star (X r)) = Function.eval r ∘ (fun X : Matrix
      (Fin M) (Fin K) ℂ ↦ fun r' : Fin M ↦ star (X r')) := rfl; have hrows : Measurable (fun X :
      Matrix (Fin M) (Fin K) ℂ ↦ fun r' : Fin M ↦ star (X r')) := Measurable.of_eval fun r' ↦
      Measurable.of_eval fun c ↦ continuous_star.measurable.comp Matrix.measurable_apply; rw [hev, ←
      Measure.map_map (measurable_pi_apply r) hrows, map_star_rows_complexGaussianMatrix]; exact
      (measurePreserving_eval (fun r' : Fin M ↦ properComplexGaussianMeasure (star (m r')) Sigma)
      r).map_eq

/-- Random-variable `HasLaw` form of `ProbabilityTheory.map_star_row_complexGaussianMatrix`. -/
theorem hasLaw_star_row_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma :
    Matrix (Fin K) (Fin K) ℂ) (r : Fin M) : HasLaw (fun X : Matrix (Fin M) (Fin K) ℂ ↦ star (X r))
    (properComplexGaussianMeasure (star (m r)) Sigma) (complexGaussianMatrix M K m Sigma) :=
    ⟨(Measurable.of_eval fun _ ↦ continuous_star.measurable.comp
    Matrix.measurable_apply).aemeasurable, map_star_row_complexGaussianMatrix M K m Sigma r⟩

/-- Under `complexGaussianMatrix M K m Sigma`, the conjugated rows `r ↦ (fun X ↦ star (X r))`
are mutually independent random vectors. -/
theorem iIndepFun_star_row_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma :
    Matrix (Fin K) (Fin K) ℂ) : iIndepFun (fun (r : Fin M) (X : Matrix (Fin M) (Fin K) ℂ) ↦ star (X
    r)) (complexGaussianMatrix M K m Sigma) := by
  have hmeas : ∀ r : Fin M, AEMeasurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ star (X r))
      (complexGaussianMatrix M K m Sigma) := fun r ↦ (hasLaw_star_row_complexGaussianMatrix M K m
      Sigma r).aemeasurable; rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]; simp_rw
      [map_star_row_complexGaussianMatrix]; exact map_star_rows_complexGaussianMatrix M K m Sigma

/-- Under `complexGaussianMatrix M K m Sigma` with `Sigma.PosSemidef`, row `r` has proper
complex Gaussian law `CN(m r, Sigmaᵀ)`. -/
theorem map_row_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) {Sigma : Matrix (Fin
    K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) (r : Fin M) : (complexGaussianMatrix M K m Sigma).map
    (fun X ↦ X r) = properComplexGaussianMeasure (m r) Sigmaᵀ := by
  have hstar : (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X r) = (fun z : Fin K → ℂ ↦ star z) ∘ fun X ↦
      star (X r) := by funext X; simp
  have hmeas1 : Measurable (fun z : Fin K → ℂ ↦ star z) := Measurable.of_eval fun c ↦
      continuous_star.measurable.comp (measurable_pi_apply c); have hmeas2 : Measurable (fun X :
      Matrix (Fin M) (Fin K) ℂ ↦ star (X r)) := Measurable.of_eval fun _ ↦
      continuous_star.measurable.comp Matrix.measurable_apply; rw [hstar, ← Measure.map_map hmeas1
      hmeas2, map_star_row_complexGaussianMatrix,
      map_star_properComplexGaussianMeasure (star (m r)) hSigma, star_star]

/-- Under `complexGaussianMatrix M K m Sigma`, the rows `r ↦ (fun X ↦ X r)` are mutually
independent random vectors. -/
theorem iIndepFun_row_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix
    (Fin K) (Fin K) ℂ) : iIndepFun (fun (r : Fin M) (X : Matrix (Fin M) (Fin K) ℂ) ↦ X r)
    (complexGaussianMatrix M K m Sigma) := by
  have hcomp : (fun (r : Fin M) (X : Matrix (Fin M) (Fin K) ℂ) ↦ X r) = fun r X ↦ star (star (X r))
      := by funext r X; simp
  rw [hcomp]; exact (iIndepFun_star_row_complexGaussianMatrix M K m Sigma).comp (fun _ ↦ fun z : Fin
      K → ℂ ↦ star z) (fun _ ↦ Measurable.of_eval fun c ↦ continuous_star.measurable.comp
      (measurable_pi_apply c))

/-- Under `stdComplexGaussianMatrix M K`, each row `r` has standard proper complex Gaussian law. -/
@[simp] theorem map_row_stdComplexGaussianMatrix (M K : ℕ) (r : Fin M) : (stdComplexGaussianMatrix M
    K).map (fun X ↦ X r) = properComplexGaussianMeasure (0 : Fin K → ℂ) 1 := by
  have h := map_row_complexGaussianMatrix M K 0 Matrix.PosDef.one.posSemidef r; rw
      [Matrix.transpose_one] at h; exact h

/-- The Kronecker product `1 ⊗ₖ Sigma` is positive semidefinite when `Sigma.PosSemidef`. -/
theorem posSemidef_one_kronecker (M : ℕ) {K : ℕ} {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma :
    Sigma.PosSemidef) : ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hSigma

private noncomputable def uncurryRealEquiv (M K : ℕ) : (Fin M → Fin K → ℂ) ≃L[ℝ] EuclideanSpace ℝ
    ((Fin M × Fin K) ⊕ (Fin M × Fin K)) where
  toFun q := complexToRealEuclidean (Fin M × Fin K) (Function.uncurry q)
  invFun x r c := (complexToRealEuclidean (Fin M × Fin K)).symm x (r, c)
  left_inv q := by ext r c; simp
  right_inv x := (complexToRealEuclidean (Fin M × Fin K)).apply_symm_apply x
  map_add' q₁ q₂ := by ext k; rcases k with ⟨r, c⟩ | ⟨r, c⟩ <;> simp
  map_smul' a q := by ext k; rcases k with ⟨r, c⟩ | ⟨r, c⟩ <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun r ↦ continuous_pi fun c ↦ (continuous_apply (r, c)).comp
      (complexToRealEuclidean (Fin M × Fin K)).symm.continuous

@[simp] private lemma uncurryRealEquiv_apply (M K : ℕ) (q : Fin M → Fin K → ℂ) : uncurryRealEquiv M
    K q = complexToRealEuclidean (Fin M × Fin K) (Function.uncurry q) := rfl

private lemma covarianceBilin_eq_of_coord_cov {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ
    ι)) [IsGaussian μ] (S : Matrix ι ι ℝ) (hcov : ∀ a b : ι, cov[fun z : EuclideanSpace ℝ ι ↦ z a,
    fun z : EuclideanSpace ℝ ι ↦ z b; μ] = S a b) (x y : EuclideanSpace ℝ ι) : covarianceBilin μ x y
    = x.ofLp ⬝ᵥ S *ᵥ y.ofLp := by
  classical
  rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]; have hmem : ∀ c : ι, MemLp (fun z :
      EuclideanSpace ℝ ι ↦ z c) 2 μ := fun c ↦ IsGaussian.memLp_dual μ (EuclideanSpace.proj c) 2 (by
      simp); have hx_sum : (fun z : EuclideanSpace ℝ ι ↦ ⟪x, z⟫) = ∑ a, fun z ↦ x a * z a :=
      (by funext z; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]) ; have
      hy_sum : (fun z : EuclideanSpace ℝ ι ↦ ⟪y, z⟫) = ∑ b, fun z ↦ y b * z b :=
      (by funext z; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]) ; have
      hy_mem : MemLp (fun z : EuclideanSpace ℝ ι ↦ ⟪y, z⟫) 2 μ := IsGaussian.memLp_dual μ (innerSL ℝ
      y) 2 (by simp); rw [hx_sum, covariance_sum_left (fun a ↦ (hmem a).const_mul (x a)) hy_mem];
      have hrhs : x.ofLp ⬝ᵥ S *ᵥ y.ofLp = ∑ a, ∑ b, x a * y b * S a b :=
      (by simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]) ; rw [hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hy_sum, covariance_comm, covariance_sum_left (fun b ↦ (hmem b).const_mul (y b)) ((hmem
      a).const_mul (x a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [covariance_comm, covariance_const_mul_left, covariance_const_mul_right, mul_assoc, hcov a b]

/-- Pushing `complexGaussianMatrix M K m Sigma` forward by `X ↦ (Xᴴ).vec` yields the proper
complex Gaussian law `CN((mᴴ).vec, I_M ⊗ Sigma)`. -/
theorem map_vec_conjTranspose_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) {Sigma
    : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) : (complexGaussianMatrix M K m
    Sigma).map (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec) = properComplexGaussianMeasure (mᴴ).vec
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin M) (Fin M) ℂ) Sigma) := by
  let OneM : Matrix (Fin M) (Fin M) ℂ := 1; let ν₀ := properComplexGaussianMeasure (0 : Fin K → ℂ)
      Sigma; let I₂ := (Fin M × Fin K) ⊕ (Fin M × Fin K); let E := EuclideanSpace ℝ I₂
  have hzero : (complexGaussianMatrix M K 0 Sigma).map (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec)
      = properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) (OneM ⊗ₖ Sigma) := by
    let μ₀ : Measure (Fin M → Fin K → ℂ) := Measure.pi fun _ : Fin M ↦ ν₀; let L := uncurryRealEquiv
        M K; have hmp : ∀ r : Fin M, MeasurePreserving (Function.eval r) μ₀ ν₀ := fun r ↦
        measurePreserving_eval (fun _ : Fin M ↦ ν₀) r
    have hid : IsGaussian μ₀ := by
      have hind := iIndepFun_pi (μ := fun _ : Fin M ↦ ν₀) (X := fun (_ : Fin M) (z : Fin K → ℂ) ↦ z)
          (fun _ ↦ aemeasurable_id)
      have hν₀ : IsGaussian ν₀ := by dsimp [ν₀]; infer_instance
      have hgl : ∀ r : Fin M, HasGaussianLaw (fun q : Fin M → Fin K → ℂ ↦ q r) μ₀ := fun r ↦
          ⟨(measurable_pi_apply r).aemeasurable, (hmp r).map_eq.symm ▸ hν₀⟩
      have hmap : IsGaussian (μ₀.map id) := (hind.hasGaussianLaw hgl).isGaussian_map
      rwa [Measure.map_id] at hmap
    have hgauss : IsGaussian (μ₀.map L) := isGaussian_map_equiv L
    have hcomp0 : (complexGaussianMatrix M K 0 Sigma).map (fun X : Matrix (Fin M) (Fin K) ℂ ↦
        (Xᴴ).vec) = μ₀.map Function.uncurry := by
      rw [complexGaussianMatrix_eq_map_equiv, Measure.map_map (by fun_prop)
          (conjRowsSubMeasurableEquiv M K 0).measurable]; congr 1; funext q; ext ⟨r, c⟩; simp
          [conjRowsSubMeasurableEquiv]
    rw [hcomp0]
    apply map_injective_of_equiv (complexToRealEuclidean (Fin M × Fin
        K)).toHomeomorph.toMeasurableEquiv
    simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]; rw
        [Measure.map_map (by fun_prop) (by fun_prop),
        map_complexToRealEuclidean_properComplexGaussianMeasure]; change μ₀.map L = _
    refine IsGaussian.ext ?_ ?_
    · simp only [id_eq]
      have hL_int : ∫ x : E, x ∂(μ₀.map L) = L (∫ q, q ∂μ₀) := (L : (Fin M → Fin K → ℂ) →L[ℝ]
          E).integral_id_map (IsGaussian.integrable_id (μ := μ₀))
      have hint0 : ∫ q, q ∂μ₀ = 0 := by
        ext r c; have h1 := ((ContinuousLinearMap.proj c : (Fin K → ℂ) →L[ℝ] ℂ).comp
            (ContinuousLinearMap.proj r : (Fin M → Fin K → ℂ) →L[ℝ] (Fin K → ℂ))).integral_comp_comm
            (IsGaussian.integrable_id (μ := μ₀)); have h2 := (ContinuousLinearMap.proj c : (Fin K →
            ℂ) →L[ℝ] ℂ).integral_comp_comm (IsGaussian.integrable_id (μ := ν₀)); simp only [id_eq,
            ν₀, integral_id_properComplexGaussianMeasure, ContinuousLinearMap.coe_comp,
            Function.comp_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply] at h1 h2
        have h3 : ∫ q, q r c ∂μ₀ = ∫ z, z c ∂ν₀ := by
          rw [← (hmp r).map_eq, integral_map (measurable_pi_apply r).aemeasurable (continuous_apply
              c).aestronglyMeasurable]
        exact h1.symm.trans (h3.trans h2)
      rw [integral_id_multivariateGaussian, hL_int, hint0, map_zero, map_zero]
    · ext x y
      rw [covarianceBilin_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).2
          (posSemidef_one_kronecker M hSigma))]
      refine covarianceBilin_eq_of_coord_cov (μ₀.map L) _ (fun a b ↦ ?_) x y
      have hcov_map : cov[fun z : E ↦ z a, fun z : E ↦ z b; μ₀.map L] = cov[(fun z : E ↦ z a) ∘ L,
          (fun z : E ↦ z b) ∘ L; μ₀] := covariance_map (EuclideanSpace.proj a : E →L[ℝ]
          ℝ).continuous.aestronglyMeasurable (EuclideanSpace.proj b : E →L[ℝ]
          ℝ).continuous.aestronglyMeasurable L.continuous.measurable.aemeasurable; let rowOf : I₂ →
          Fin M := Sum.elim Prod.fst Prod.fst; let partOf : I₂ → Fin K ⊕ Fin K := Sum.elim (fun p ↦
          Sum.inl p.2) (fun p ↦ Sum.inr p.2); have hfactor : ∀ k : I₂, ((fun z : E ↦ z k) ∘ L) =
          (fun z : Fin K → ℂ ↦ complexToRealEuclidean (Fin K) z (partOf k)) ∘ fun q ↦ q (rowOf k) :=
          fun k ↦ by funext q; rcases k with ⟨r, c⟩ | ⟨r, c⟩ <;> simp [L, uncurryRealEquiv_apply,
          rowOf, partOf]
      have hcov_kron : complexGaussianRealCovariance (OneM ⊗ₖ Sigma) a b = if rowOf a = rowOf b then
          complexGaussianRealCovariance Sigma (partOf a) (partOf b) else 0 := by
        rcases a with ⟨r₁, c₁⟩ | ⟨r₁, c₁⟩ <;> rcases b with ⟨r₂, c₂⟩ | ⟨r₂, c₂⟩ <;>
          by_cases hr : r₁ = r₂ <;> simp [OneM, rowOf, partOf, hr]
      rw [hcov_map, hfactor a, hfactor b, hcov_kron]
      split_ifs with hab
      · have hma : AEStronglyMeasurable (fun z : Fin K → ℂ ↦ complexToRealEuclidean (Fin K) z
          (partOf a)) (μ₀.map fun q : Fin M → Fin K → ℂ ↦ q (rowOf b)) :=
          Measurable.aestronglyMeasurable (by fun_prop)
        have hmb : AEStronglyMeasurable (fun z : Fin K → ℂ ↦ complexToRealEuclidean (Fin K) z
            (partOf b)) (μ₀.map fun q : Fin M → Fin K → ℂ ↦ q (rowOf b)) :=
            Measurable.aestronglyMeasurable (by fun_prop); rw [hab, ← covariance_map hma hmb
            (measurable_pi_apply (rowOf b)).aemeasurable, ← hab, (hmp (rowOf a)).map_eq]; have hce
            := covariance_eval_multivariateGaussian (μ := complexToRealEuclidean (Fin K) 0)
            ((posSemidef_complexGaussianRealCovariance_iff Sigma).2 hSigma) (partOf a) (partOf b);
            rw [← map_complexToRealEuclidean_properComplexGaussianMeasure, covariance_map (by
            fun_prop) (by fun_prop) (by fun_prop)] at hce; simpa [Function.comp_def] using hce
      · have hind_comp := ((iIndepFun_pi (μ := fun _ : Fin M ↦ ν₀) (X := fun (_ : Fin M) (z : Fin K
          → ℂ) ↦ z) (fun _ ↦ aemeasurable_id)).indepFun hab).comp (by fun_prop : Measurable (fun z :
          Fin K → ℂ ↦ complexToRealEuclidean (Fin K) z (partOf a))) (by fun_prop : Measurable (fun z
          : Fin K → ℂ ↦ complexToRealEuclidean (Fin K) z (partOf b)))
        have hmem_k : ∀ k : I₂, MemLp ((fun z : Fin K → ℂ ↦ complexToRealEuclidean (Fin K) z (partOf
            k)) ∘ fun q : Fin M → Fin K → ℂ ↦ q (rowOf k)) 2 μ₀ := fun k ↦ by
            rw [← hfactor k]; exact IsGaussian.memLp_dual μ₀ ((EuclideanSpace.proj k : E →L[ℝ]
                ℝ).comp (L : (Fin M → Fin K → ℂ) →L[ℝ] E)) 2 (by simp)
        exact hind_comp.covariance_eq_zero (hmem_k a) (hmem_k b)
  have hadd : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ m + X) := Measurable.of_eval_matrix _
      fun r c ↦ measurable_const.add Matrix.measurable_apply; have hshift_meas : Measurable (fun z :
      Fin M × Fin K → ℂ ↦ z + (mᴴ).vec) := Measurable.of_eval fun p ↦ (measurable_pi_apply p).add
      measurable_const; rw [complexGaussianMatrix_eq_map_add, Measure.map_map (by fun_prop) hadd];
      have hshift : ((fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec) ∘ fun X ↦ m + X) = (fun z : Fin M
      × Fin K → ℂ ↦ z + (mᴴ).vec) ∘ fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec :=
      (by funext X; ext ⟨r, c⟩; simp [add_comm]) ; rw [hshift, ← Measure.map_map hshift_meas (by
      fun_prop), hzero]; simpa using map_add_const_properComplexGaussianMeasure (0 : Fin M × Fin K →
      ℂ) (mᴴ).vec (OneM ⊗ₖ Sigma)

/-- Random-variable `HasLaw` form of
`ProbabilityTheory.map_vec_conjTranspose_complexGaussianMatrix`. -/
theorem hasLaw_vec_conjTranspose_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) : HasLaw (fun X : Matrix (Fin M)
    (Fin K) ℂ ↦ (Xᴴ).vec) (properComplexGaussianMeasure (mᴴ).vec (Matrix.kroneckerMap (· * ·) (1 :
    Matrix (Fin M) (Fin M) ℂ) Sigma)) (complexGaussianMatrix M K m Sigma) := ⟨(by fun_prop :
    Measurable fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec).aemeasurable,
    map_vec_conjTranspose_complexGaussianMatrix M K m hSigma⟩

/-- Pushing `stdComplexGaussianMatrix M K` forward by `X ↦ (Xᴴ).vec` yields the standard proper
complex Gaussian law `CN(0, I_{M × K})`. -/
@[simp] theorem map_vec_conjTranspose_stdComplexGaussianMatrix (M K : ℕ) : (stdComplexGaussianMatrix
    M K).map (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ).vec) = properComplexGaussianMeasure (0 : Fin M
    × Fin K → ℂ) 1 := by
  have h := map_vec_conjTranspose_complexGaussianMatrix M K 0 Matrix.PosDef.one.posSemidef; have h1
      : (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ) = 1 :=
      Matrix.one_kronecker_one; rw [Matrix.conjTranspose_zero, Matrix.vec_zero, h1] at h; exact h

private noncomputable def vecConjMeasurableEquiv (M K : ℕ) : Matrix (Fin M) (Fin K) ℂ ≃ᵐ ((Fin M ×
    Fin K) → ℂ) where
  toFun X := (Xᴴ).vec
  invFun v := Matrix.of fun r c ↦ star (v (r, c))
  left_inv X := by ext r c; simp
  right_inv v := by ext ⟨r, c⟩; simp
  measurable_toFun := measurable_vec_conjTranspose M K
  measurable_invFun := Measurable.of_eval_matrix _ fun r c ↦ continuous_star.measurable.comp
      (measurable_pi_apply (r, c))

/-- The centered unit-covariance complex matrix-normal law `complexGaussianMatrix M K 0 1`
coincides with `TauCeti.Probability.ginibreComplex M K`. -/
theorem complexGaussianMatrix_zero_one (M K : ℕ) :
    complexGaussianMatrix M K 0 1 = ginibreComplex M K := by
  have h1 : (complexGaussianMatrix M K 0 1).map (vecConjMeasurableEquiv M K) =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) 1 :=
    map_vec_conjTranspose_stdComplexGaussianMatrix M K
  have h2 : (ginibreComplex M K).map (vecConjMeasurableEquiv M K) =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) 1 := by
    have hct : Measurable
        (Matrix.conjTranspose : Matrix (Fin M) (Fin K) ℂ → Matrix (Fin K) (Fin M) ℂ) :=
      Measurable.of_eval_matrix _ fun _ _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
    have hvec : Measurable (Matrix.vec : Matrix (Fin K) (Fin M) ℂ → Fin M × Fin K → ℂ) :=
      measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
    change (ginibreComplex M K).map (Matrix.vec ∘ Matrix.conjTranspose) = _
    rw [← Measure.map_map hvec hct, map_conjTranspose_ginibreComplex M K,
      map_vec_ginibreComplex K M]
  have hinv := congrArg (Measure.map (vecConjMeasurableEquiv M K).symm) (h1.trans h2.symm)
  simpa [Measure.map_map, MeasurableEquiv.symm_comp_self] using hinv

@[local fun_prop] private lemma measurable_matrix_mul_right {M K p : ℕ}
    (R : Matrix (Fin K) (Fin p) ℂ) : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X * R) := by
  refine Measurable.of_eval_matrix _ fun r c ↦ ?_
  simp only [Matrix.mul_apply]; exact Finset.measurable_sum Finset.univ fun k _ ↦
      Matrix.measurable_apply.mul_const _

@[local fun_prop] private lemma measurable_matrix_mul_left {N M K : ℕ}
    (U : Matrix (Fin N) (Fin M) ℂ) : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ U * X) := by
  refine Measurable.of_eval_matrix _ fun r c ↦ ?_
  simp only [Matrix.mul_apply]; exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul Matrix.measurable_apply

@[local fun_prop] private lemma measurable_mulVec_add {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ)
    (c : ι → ℂ) : Measurable (fun z : κ → ℂ ↦ A *ᵥ z + c) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]; exact (Finset.measurable_sum Finset.univ fun
      k _ ↦ measurable_const.mul (measurable_pi_apply k)).add measurable_const

private lemma kronecker_mul_kronecker {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ} (A₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (B₁
    : Matrix (Fin m₂) (Fin n₂) ℂ) (A₂ : Matrix (Fin n₁) (Fin p₁) ℂ) (B₂ : Matrix (Fin n₂) (Fin p₂)
    ℂ) : (A₁ ⊗ₖ B₁) * (A₂ ⊗ₖ B₂) = (A₁ * A₂) ⊗ₖ (B₁ * B₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right matrix multiplication: `X ↦ X * R` maps `CN(m, I_M ⊗ Sigma)` to
`CN(m * R, I_M ⊗ (Rᴴ * Sigma * R))`. -/
theorem map_mul_right_complexGaussianMatrix (M K p : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) {Sigma :
    Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) (R : Matrix (Fin K) (Fin p) ℂ) :
    (complexGaussianMatrix M K m Sigma).map (fun X ↦ X * R) = complexGaussianMatrix M p (m * R) (Rᴴ
    * Sigma * R) := by
  have hRSigma : (Rᴴ * Sigma * R).PosSemidef := hSigma.conjTranspose_mul_mul_same R
  apply map_injective_of_equiv (vecConjMeasurableEquiv M p)
  have hcoe : (vecConjMeasurableEquiv M p : Matrix (Fin M) (Fin p) ℂ → (Fin M × Fin p → ℂ)) = fun X
      ↦ (Xᴴ).vec := rfl; rw [hcoe, map_vec_conjTranspose_complexGaussianMatrix M p (m * R) hRSigma,
      Measure.map_map (by fun_prop) (by fun_prop)]; have hlin : ((fun X : Matrix (Fin M) (Fin p) ℂ ↦
      (Xᴴ).vec) ∘ fun X : Matrix (Fin M) (Fin K) ℂ ↦ X * R) = (fun z : Fin M × Fin K → ℂ ↦ ((1 :
      Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Rᴴ) *ᵥ z + 0) ∘ fun X ↦ (Xᴴ).vec :=
      (by funext X; simp [Matrix.conjTranspose_mul, Matrix.vec_mul_eq_mulVec]) ; rw [hlin, ←
      Measure.map_map (by fun_prop) (by fun_prop), map_vec_conjTranspose_complexGaussianMatrix M K m
      hSigma, map_affine_properComplexGaussianMeasure (mᴴ).vec (posSemidef_one_kronecker M hSigma)
      ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Rᴴ) 0]; have hmean : ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Rᴴ)
      *ᵥ (mᴴ).vec + 0 = ((m * R)ᴴ).vec :=
      (by rw [add_zero, ← Matrix.vec_mul_eq_mulVec, Matrix.conjTranspose_mul])
  have hcov : ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Rᴴ) * ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma) *
      ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Rᴴ)ᴴ = (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (Rᴴ * Sigma * R)
      := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, kronecker_mul_kronecker, kronecker_mul_kronecker,
        Matrix.one_mul, Matrix.mul_one]
  rw [hmean, hcov]

/-- Left matrix multiplication: for `U * Uᴴ = 1`, `X ↦ U * X` maps `CN(m, I_M ⊗ Sigma)` to
`CN(U * m, I_N ⊗ Sigma)`. -/
theorem map_mul_left_complexGaussianMatrix (N M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) {Sigma :
    Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) {U : Matrix (Fin N) (Fin M) ℂ} (hU : U *
    Uᴴ = 1) : (complexGaussianMatrix M K m Sigma).map (fun X ↦ U * X) = complexGaussianMatrix N K (U
    * m) Sigma := by
  apply map_injective_of_equiv (vecConjMeasurableEquiv N K)
  have hcoe : (vecConjMeasurableEquiv N K : Matrix (Fin N) (Fin K) ℂ → (Fin N × Fin K → ℂ)) = fun X
      ↦ (Xᴴ).vec := rfl; rw [hcoe, map_vec_conjTranspose_complexGaussianMatrix N K (U * m) hSigma,
      Measure.map_map (by fun_prop) (by fun_prop)]; let Ubar : Matrix (Fin N) (Fin M) ℂ := U.map
      star; have hUbarT : Ubarᵀ = Uᴴ := rfl
  have hUbar_mul : Ubar * Ubarᴴ = 1 := by
    ext i j; have h := congrArg star (congrFun (congrFun hU i) j); simpa [Ubar, Matrix.mul_apply,
        Matrix.one_apply] using h
  have hlin : ((fun X : Matrix (Fin N) (Fin K) ℂ ↦ (Xᴴ).vec) ∘ fun X : Matrix (Fin M) (Fin K) ℂ ↦ U
      * X) = (fun z : Fin M × Fin K → ℂ ↦ (Ubar ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)) *ᵥ z + 0) ∘ fun X
      ↦ (Xᴴ).vec := by
    funext X; rw [Function.comp_apply, Function.comp_apply, add_zero, Matrix.kronecker_mulVec_vec,
        Matrix.one_mul, hUbarT, Matrix.conjTranspose_mul]
  rw [hlin, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_vec_conjTranspose_complexGaussianMatrix M K m hSigma,
      map_affine_properComplexGaussianMeasure (mᴴ).vec (posSemidef_one_kronecker M hSigma) (Ubar ⊗ₖ
      (1 : Matrix (Fin K) (Fin K) ℂ)) 0]
  have hmean : (Ubar ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)) *ᵥ (mᴴ).vec + 0 = ((U * m)ᴴ).vec := by
    rw [add_zero, Matrix.kronecker_mulVec_vec, Matrix.one_mul, hUbarT, Matrix.conjTranspose_mul]
  have hcov : (Ubar ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)) * ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma) *
      (Ubar ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ))ᴴ = (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ Sigma := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, kronecker_mul_kronecker,
        kronecker_mul_kronecker, Matrix.mul_one, hUbar_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hmean, hcov]

/-- Combined rectangular bilinear transport: `X ↦ U * X * R` maps `CN(m, I_M ⊗ Sigma)` to
`CN(U * m * R, I_N ⊗ (Rᴴ * Sigma * R))` whenever `U * Uᴴ = 1`. -/
theorem map_mul_mul_complexGaussianMatrix (N M K p : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) {Sigma :
    Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) {U : Matrix (Fin N) (Fin M) ℂ} (hU : U *
    Uᴴ = 1) (R : Matrix (Fin K) (Fin p) ℂ) : (complexGaussianMatrix M K m Sigma).map (fun X ↦ U * X
    * R) = complexGaussianMatrix N p (U * m * R) (Rᴴ * Sigma * R) := by
  have hcomp : (fun X : Matrix (Fin M) (Fin K) ℂ ↦ U * X * R) = (fun Y : Matrix (Fin N) (Fin K) ℂ ↦
      Y * R) ∘ fun X ↦ U * X := rfl; rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_mul_left_complexGaussianMatrix N M K m hSigma hU, map_mul_right_complexGaussianMatrix N K
      p (U * m) hSigma R]

/-- Left unitary invariance of `stdComplexGaussianMatrix M K` under `U * Uᴴ = 1`. -/
theorem map_mul_left_stdComplexGaussianMatrix (M K : ℕ) {U : Matrix (Fin M) (Fin M) ℂ} (hU : U * Uᴴ
    = 1) : (stdComplexGaussianMatrix M K).map (fun X ↦ U * X) = stdComplexGaussianMatrix M K := by
  simpa [stdComplexGaussianMatrix_def] using map_mul_left_complexGaussianMatrix M M K 0
      Matrix.PosDef.one.posSemidef hU

/-- Right unitary invariance of `stdComplexGaussianMatrix M K` under `Vᴴ * V = 1`. -/
theorem map_mul_right_stdComplexGaussianMatrix (M K : ℕ) {V : Matrix (Fin K) (Fin K) ℂ} (hV : Vᴴ * V
    = 1) : (stdComplexGaussianMatrix M K).map (fun X ↦ X * V) = stdComplexGaussianMatrix M K := by
  simpa [stdComplexGaussianMatrix_def, hV] using map_mul_right_complexGaussianMatrix M K K 0
      Matrix.PosDef.one.posSemidef V

/-- Right unitary invariance of `stdComplexGaussianMatrix M K` under `V * Vᴴ = 1`. -/
theorem map_mul_right_stdComplexGaussianMatrix_of_mul_conjTranspose (M K : ℕ) {V : Matrix (Fin K)
    (Fin K) ℂ} (hV : V * Vᴴ = 1) : (stdComplexGaussianMatrix M K).map (fun X ↦ X * V) =
    stdComplexGaussianMatrix M K := map_mul_right_stdComplexGaussianMatrix M K (mul_eq_one_comm.mpr
    hV)

private noncomputable def sumArrowMeasurableEquiv (α β : Type*) : (α ⊕ β → ℂ) ≃ᵐ (α → ℂ) × (β → ℂ)
    where
  toEquiv := Equiv.sumArrowEquivProdArrow α β ℂ
  measurable_toFun := (Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b))
  measurable_invFun := Measurable.of_eval fun x ↦ by
    rcases x with a | b
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd

private lemma properComplexGaussianMeasure_one_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] :
    properComplexGaussianMeasure (0 : ι → ℂ) 1 = Measure.pi fun _ : ι ↦
    (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z : Fin 1 → ℂ ↦ star (z 0)) := by
  let M := Fintype.card ι; let eRow : ι ≃ Fin M := Fintype.equivFin ι; let e : ι ≃ Fin M × Fin 1 :=
      eRow.trans (Equiv.prodUnique (Fin M) (Fin 1)).symm; have hvec :=
      map_vec_conjTranspose_stdComplexGaussianMatrix M 1; have hsub : (1 : Matrix (Fin M × Fin 1)
      (Fin M × Fin 1) ℂ).submatrix e e = (1 : Matrix ι ι ℂ) :=
      (by ext i j; simp [Matrix.one_apply, e.injective.eq_iff]) ; have hreidx :=
      map_comp_properComplexGaussianMeasure (0 : Fin M × Fin 1 → ℂ) Matrix.PosDef.one.posSemidef e;
      rw [hsub, show ((0 : Fin M × Fin 1 → ℂ) ∘ e) = 0 from rfl, ← hvec, Measure.map_map (by
      fun_prop) (by fun_prop)] at hreidx
  have hstar : (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
    simp [Matrix.transpose_one]
  have hpiM : (stdComplexGaussianMatrix M 1).map (fun X : Matrix (Fin M) (Fin 1) ℂ ↦ fun r : Fin M ↦
      X r 0) = Measure.pi fun _ : Fin M ↦ (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun
      z : Fin 1 → ℂ ↦ star (z 0)) := by
    rw [stdComplexGaussianMatrix_def, complexGaussianMatrix_eq_map_equiv, Measure.map_map (by
        fun_prop) (conjRowsSubMeasurableEquiv M 1 0).measurable]
    have hc : ((fun X : Matrix (Fin M) (Fin 1) ℂ ↦ fun r : Fin M ↦ X r 0) ∘
        conjRowsSubMeasurableEquiv M 1 0) = fun q r ↦ star (q r 0) := by funext q r; simp
        [conjRowsSubMeasurableEquiv]
    rw [hc, Measure.pi_map_pi (f := fun (_ : Fin M) (z : Fin 1 → ℂ) ↦ star (z 0)) fun _ ↦
        (continuous_star.measurable.comp (measurable_pi_apply 0)).aemeasurable]
  have hcr : ((fun z : ι → ℂ ↦ star z) ∘ (fun z ↦ z ∘ e) ∘ fun X : Matrix (Fin M) (Fin 1) ℂ ↦ fun p
      ↦ (Xᴴ).vec p) = (fun f : Fin M → ℂ ↦ fun i : ι ↦ f (eRow i)) ∘ fun X : Matrix (Fin M) (Fin 1)
      ℂ ↦ fun r : Fin M ↦ X r 0 := (by funext X i; simp [e, eRow]) ; rw [← hstar, ← hreidx,
      Measure.map_map (by fun_prop) (by fun_prop), hcr, ← Measure.map_map (by fun_prop) (by
      fun_prop), hpiM]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : (fun f : Fin M → ℂ ↦ fun i : ι ↦ f (eRow i)) ⁻¹' Set.univ.pi s = Set.univ.pi (fun r :
      Fin M ↦ s (eRow.symm r)) := by
    ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; exact ⟨fun h r
        ↦ by simpa using h (eRow.symm r), fun h i ↦ by simpa using h (eRow i)⟩
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs), hpre, Measure.pi_pi]; exact Fintype.prod_equiv
      eRow.symm _ _ fun _ ↦ rfl

private lemma properComplexGaussianMeasure_sum_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] : (properComplexGaussianMeasure (0 : α ⊕ β → ℂ) 1).map
    (sumArrowMeasurableEquiv α β) = (properComplexGaussianMeasure (0 : α → ℂ) 1).prod
    (properComplexGaussianMeasure (0 : β → ℂ) 1) := by
  let ν := (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun z : Fin 1 → ℂ ↦ star (z 0))
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  rw [properComplexGaussianMeasure_one_eq_pi (ι := α ⊕ β), properComplexGaussianMeasure_one_eq_pi (ι
      := α), properComplexGaussianMeasure_one_eq_pi (ι := β)]
  apply map_injective_of_equiv (sumArrowMeasurableEquiv α β).symm
  rw [Measure.map_map (sumArrowMeasurableEquiv α β).symm.measurable (sumArrowMeasurableEquiv α
      β).measurable, show ((sumArrowMeasurableEquiv α β).symm ∘ sumArrowMeasurableEquiv α β) = id
      from
      funext (sumArrowMeasurableEquiv α β).left_inv, Measure.map_id]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre : (sumArrowMeasurableEquiv α β).symm ⁻¹' Set.univ.pi s = (Set.univ.pi fun a : α ↦ s
      (Sum.inl a)) ×ˢ (Set.univ.pi fun b : β ↦ s (Sum.inr b)) := by
    ext ⟨fa, fb⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, sumArrowMeasurableEquiv]; exact ⟨fun h ↦ ⟨fun a ↦ h (Sum.inl a), fun b ↦ h
        (Sum.inr b)⟩, fun ⟨ha, hb⟩ x ↦ Sum.rec ha hb x⟩
  rw [Measure.map_apply (sumArrowMeasurableEquiv α β).symm.measurable (.univ_pi hs), hpre,
      Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]; exact (Fintype.prod_sum_type (fun x : α ⊕ β
      ↦ ν (s x))).symm

/-- Column split for `stdComplexGaussianMatrix M (K + 1)`: splitting `X` into its first `K`
columns and its last column yields the product measure of `stdComplexGaussianMatrix M K` and
`properComplexGaussianMeasure 0 1`. -/
theorem map_splitLastCol_stdComplexGaussianMatrix (M K : ℕ) : (stdComplexGaussianMatrix M (K +
    1)).map (fun X : Matrix (Fin M) (Fin (K + 1)) ℂ ↦ (Matrix.of fun r (j : Fin K) ↦ X r j.castSucc,
    fun r ↦ X r (Fin.last K))) = (stdComplexGaussianMatrix M K).prod (properComplexGaussianMeasure
    (0 : Fin M → ℂ) 1) := by
  let e : (Fin M × Fin K) ⊕ Fin M ≃ Fin M × Fin (K + 1) :=
    { toFun := Sum.elim (fun p ↦ (p.1, p.2.castSucc)) (fun r ↦ (r, Fin.last K))
      invFun := fun p ↦ Fin.lastCases (Sum.inr p.1) (fun j ↦ Sum.inl (p.1, j)) p.2
      left_inv := by rintro (⟨r, j⟩ | r) <;> simp
      right_inv := by rintro ⟨r, c⟩; induction c using Fin.lastCases <;> simp }
  let ψ : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) ≃ᵐ ((Fin M × Fin K) → ℂ) × (Fin M → ℂ) :=
      (vecConjMeasurableEquiv M K).prodCongr (starMeasurableEquiv (Fin M))
  apply map_injective_of_equiv ψ
  have hleft : ((stdComplexGaussianMatrix M (K + 1)).map (fun X : Matrix (Fin M) (Fin (K + 1)) ℂ ↦
      (Matrix.of fun r (j : Fin K) ↦ X r j.castSucc, fun r ↦ X r (Fin.last K)))).map ψ =
      ((properComplexGaussianMeasure (0 : Fin M × Fin (K + 1) → ℂ) 1).map (fun z ↦ z ∘ e)).map
      (sumArrowMeasurableEquiv (Fin M × Fin K) (Fin M)) := by
    rw [Measure.map_map ψ.measurable (by fun_prop), Measure.map_map (sumArrowMeasurableEquiv (Fin M
        × Fin K) (Fin M)).measurable (by fun_prop), ← map_vec_conjTranspose_stdComplexGaussianMatrix
        M (K + 1), Measure.map_map (by fun_prop) (by fun_prop)]; congr 1
  have hright : ((stdComplexGaussianMatrix M K).prod (properComplexGaussianMeasure (0 : Fin M → ℂ)
      1)).map ψ = (properComplexGaussianMeasure (0 : (Fin M × Fin K) → ℂ) 1).prod
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := by
    have h1 : (stdComplexGaussianMatrix M K).map (vecConjMeasurableEquiv M K) =
        properComplexGaussianMeasure (0 : (Fin M × Fin K) → ℂ) 1 :=
        map_vec_conjTranspose_stdComplexGaussianMatrix M K
    have h2 : (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map (starMeasurableEquiv (Fin M)) =
        properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := by
      simp [starMeasurableEquiv]
    have hpsi : (ψ : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) → ((Fin M × Fin K) → ℂ) × (Fin M → ℂ)) =
        Prod.map (vecConjMeasurableEquiv M K) (starMeasurableEquiv (Fin M)) := rfl; rw [hpsi, ←
        Measure.map_prod_map _ _ (vecConjMeasurableEquiv M K).measurable (starMeasurableEquiv (Fin
        M)).measurable, h1, h2]
  have hcomp : (properComplexGaussianMeasure (0 : Fin M × Fin (K + 1) → ℂ) 1).map (fun z ↦ z ∘ e) =
      properComplexGaussianMeasure (0 : (Fin M × Fin K) ⊕ Fin M → ℂ) 1 := by
    have h := map_comp_properComplexGaussianMeasure (0 : Fin M × Fin (K + 1) → ℂ)
        Matrix.PosDef.one.posSemidef e; have h1 : (1 : Matrix (Fin M × Fin (K + 1)) (Fin M × Fin (K
        + 1)) ℂ).submatrix e e = 1 := (by ext i j; simp [Matrix.one_apply, e.injective.eq_iff]) ; rw
        [h1] at h; exact h
  rw [hleft, hright, hcomp, properComplexGaussianMeasure_sum_one]

private lemma measurable_castSuccCols (M K : ℕ) : Measurable (fun X : Matrix (Fin M) (Fin (K + 1)) ℂ
    ↦ Matrix.of fun r (j : Fin K) ↦ X r j.castSucc) := Measurable.of_eval_matrix _ fun _ _ ↦
    Matrix.measurable_apply

private lemma measurable_lastCol (M K : ℕ) : Measurable (fun X : Matrix (Fin M) (Fin (K + 1)) ℂ ↦
    fun r : Fin M ↦ X r (Fin.last K)) := Measurable.of_eval fun _ ↦ Matrix.measurable_apply

private lemma map_castSuccCols_stdComplexGaussianMatrix (M K : ℕ) : (stdComplexGaussianMatrix M (K +
    1)).map (fun X : Matrix (Fin M) (Fin (K + 1)) ℂ ↦ Matrix.of fun r (j : Fin K) ↦ X r j.castSucc)
    = stdComplexGaussianMatrix M K := by
  have h := congrArg Measure.fst (map_splitLastCol_stdComplexGaussianMatrix M K); rw [Measure.fst,
      Measure.map_map measurable_fst ((measurable_castSuccCols M K).prodMk (measurable_lastCol M
      K))] at h; exact h.trans (Measure.fst_prod : ((stdComplexGaussianMatrix M K).prod
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)).fst = _)

private lemma map_lastCol_stdComplexGaussianMatrix (M K : ℕ) : (stdComplexGaussianMatrix M (K +
    1)).map (fun X : Matrix (Fin M) (Fin (K + 1)) ℂ ↦ fun r : Fin M ↦ X r (Fin.last K)) =
    properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := by
  have h := congrArg Measure.snd (map_splitLastCol_stdComplexGaussianMatrix M K); rw [Measure.snd,
      Measure.map_map measurable_snd ((measurable_castSuccCols M K).prodMk (measurable_lastCol M
      K))] at h; exact h.trans (Measure.snd_prod : ((stdComplexGaussianMatrix M K).prod
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)).snd = _)

/-- Column split independence under `stdComplexGaussianMatrix M (K + 1)`. -/
theorem indepFun_splitLastCol_stdComplexGaussianMatrix (M K : ℕ) : IndepFun (fun X : Matrix (Fin M)
    (Fin (K + 1)) ℂ ↦ Matrix.of fun r (j : Fin K) ↦ X r j.castSucc) (fun X : Matrix (Fin M) (Fin (K
    + 1)) ℂ ↦ fun r : Fin M ↦ X r (Fin.last K)) (stdComplexGaussianMatrix M (K + 1)) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_castSuccCols M K).aemeasurable
      (measurable_lastCol M K).aemeasurable, map_castSuccCols_stdComplexGaussianMatrix,
      map_lastCol_stdComplexGaussianMatrix]; exact map_splitLastCol_stdComplexGaussianMatrix M K

/-- Under `stdComplexGaussianMatrix M (K + 1)`, the first `K` columns have law
`stdComplexGaussianMatrix M K`. -/
theorem hasLaw_castSuccCols_stdComplexGaussianMatrix (M K : ℕ) : HasLaw (fun X : Matrix (Fin M) (Fin
    (K + 1)) ℂ ↦ Matrix.of fun r (j : Fin K) ↦ X r j.castSucc) (stdComplexGaussianMatrix M K)
    (stdComplexGaussianMatrix M (K + 1)) := ⟨(measurable_castSuccCols M K).aemeasurable,
    map_castSuccCols_stdComplexGaussianMatrix M K⟩

/-- Under `stdComplexGaussianMatrix M (K + 1)`, the last column has law
`properComplexGaussianMeasure (0 : Fin M → ℂ) 1`. -/
theorem hasLaw_lastCol_stdComplexGaussianMatrix (M K : ℕ) : HasLaw (fun X : Matrix (Fin M) (Fin (K +
    1)) ℂ ↦ fun r : Fin M ↦ X r (Fin.last K)) (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)
    (stdComplexGaussianMatrix M (K + 1)) := ⟨(measurable_lastCol M K).aemeasurable,
    map_lastCol_stdComplexGaussianMatrix M K⟩
open scoped Matrix.Norms.L2Operator
/-- Every entry `X ↦ X r c` belongs to `Lᵖ` for all `p ≠ ∞` under
`complexGaussianMatrix M K m Sigma`. -/
theorem memLp_apply_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix
    (Fin K) (Fin K) ℂ) (r : Fin M) (c : Fin K) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun X : Matrix (Fin
    M) (Fin K) ℂ ↦ X r c) p (complexGaussianMatrix M K m Sigma) := by
  have hbase := memLp_apply_properComplexGaussianMeasure (star (m r)) Sigma c p hp; rw [←
      map_star_row_complexGaussianMatrix M K m Sigma r] at hbase; have hrow : MemLp (fun X : Matrix
      (Fin M) (Fin K) ℂ ↦ star (X r) c) p (complexGaussianMatrix M K m Sigma) :=
      (memLp_map_measure_iff hbase.aestronglyMeasurable (hasLaw_star_row_complexGaussianMatrix M K m
      Sigma r).aemeasurable).mp hbase
  have hstar : (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X r c) = Complex.conjCLE.toContinuousLinearMap ∘
      fun X : Matrix (Fin M) (Fin K) ℂ ↦ star (X r) c := by funext X; simp
  rw [hstar]; exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' hrow

/-- Every entry `X ↦ X r c` is integrable under `complexGaussianMatrix M K m Sigma`. -/
theorem integrable_apply_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma :
    Matrix (Fin K) (Fin K) ℂ) (r : Fin M) (c : Fin K) : Integrable (fun X : Matrix (Fin M) (Fin K) ℂ
    ↦ X r c) (complexGaussianMatrix M K m Sigma) := (memLp_one_iff_integrable).mp
    (memLp_apply_complexGaussianMatrix M K m Sigma r c 1 (by simp))

private lemma matrix_eq_sum_single {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (A : Matrix a b ℂ) : A = ∑ i : a, ∑ j : b, (A i j) • Matrix.single i j (1 : ℂ)
    := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      ite_and]; simp [Finset.sum_ite_eq']

private lemma integrable_matrix_of_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M K : ℕ}
    (F : Ω → Matrix (Fin M) (Fin K) ℂ) (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) : Integrable F μ
    := by
  have hdec : F = fun ω ↦ ∑ i : Fin M, ∑ j : Fin K, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec]; exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j
      _ ↦ (hF i j).smul_const _

private lemma integral_matrix_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M K : ℕ} (F : Ω →
    Matrix (Fin M) (Fin K) ℂ) (A : Matrix (Fin M) (Fin K) ℂ) (hF : ∀ i j, Integrable (fun ω ↦ F ω i
    j) μ) (hA : ∀ i j, ∫ ω, F ω i j ∂μ = A i j) : ∫ ω, F ω ∂μ = A := by
  have hdec : F = fun ω ↦ ∑ i : Fin M, ∑ j : Fin K, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec, integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ (hF
      i j).smul_const _]
  have hsum : (∑ i : Fin M, ∫ ω, ∑ j : Fin K, (F ω i j) • Matrix.single i j (1 : ℂ) ∂μ) = ∑ i : Fin
      M, ∑ j : Fin K, (A i j) • Matrix.single i j (1 : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, hA i j]
  exact hsum.trans (matrix_eq_sum_single A).symm

/-- The identity map `X ↦ X` is integrable under `complexGaussianMatrix M K m Sigma`. -/
theorem integrable_id_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix
    (Fin K) (Fin K) ℂ) : Integrable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ X) (complexGaussianMatrix M
    K m Sigma) := integrable_matrix_of_apply _ (integrable_apply_complexGaussianMatrix M K m Sigma)

private lemma integrable_conjTranspose_mul_apply (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma :
    Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) : Integrable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ *
    X) i j) (complexGaussianMatrix M K m Sigma) := by
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]; exact integrable_finsetSum Finset.univ fun
      r _ ↦ (memLp_apply_complexGaussianMatrix M K m Sigma r i 2 (by simp)).star.integrable_mul
      (memLp_apply_complexGaussianMatrix M K m Sigma r j 2 (by simp))

/-- The right Gram product `X ↦ Xᴴ * X` is integrable under `complexGaussianMatrix M K m Sigma`. -/
theorem integrable_conjTranspose_mul_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ)
    (Sigma : Matrix (Fin K) (Fin K) ℂ) : Integrable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ Xᴴ * X)
    (complexGaussianMatrix M K m Sigma) := integrable_matrix_of_apply _
    (integrable_conjTranspose_mul_apply M K m Sigma)

/-- Entrywise expectation of `complexGaussianMatrix M K m Sigma`: `𝔼[X r c] = m r c`. -/
@[simp] theorem integral_apply_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma
    : Matrix (Fin K) (Fin K) ℂ) (r : Fin M) (c : Fin K) : ∫ X : Matrix (Fin M) (Fin K) ℂ, X r c
    ∂complexGaussianMatrix M K m Sigma = m r c := by
  have hrow := map_star_row_complexGaussianMatrix M K m Sigma r
  have hproj : ∫ X : Matrix (Fin M) (Fin K) ℂ, star (X r c) ∂complexGaussianMatrix M K m Sigma =
      star (m r c) := by
    have hclm := (ContinuousLinearMap.proj c : (Fin K → ℂ) →L[ℝ] ℂ).integral_comp_comm
        (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (star (m r)) Sigma)); simp only
        [id_eq, integral_id_properComplexGaussianMeasure] at hclm
    have heval : ∫ z : Fin K → ℂ, z c ∂(complexGaussianMatrix M K m Sigma).map (fun X ↦ star (X r))
        = star (m r c) := by rw [hrow]; exact hclm
    rw [integral_map (hasLaw_star_row_complexGaussianMatrix M K m Sigma r).aemeasurable
        (continuous_apply c).aestronglyMeasurable] at heval; exact heval
  have hconj : ∫ X : Matrix (Fin M) (Fin K) ℂ, star (X r c) ∂complexGaussianMatrix M K m Sigma =
      star (∫ X : Matrix (Fin M) (Fin K) ℂ, X r c ∂complexGaussianMatrix M K m Sigma) :=
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (integrable_apply_complexGaussianMatrix M K m Sigma r c); simpa only [star_star] using
      congrArg star (hconj.symm.trans hproj)

/-- First matrix moment: the Bochner mean of `complexGaussianMatrix M K m Sigma` is `m`. -/
@[simp] theorem integral_id_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) (Sigma :
    Matrix (Fin K) (Fin K) ℂ) : ∫ X : Matrix (Fin M) (Fin K) ℂ, X ∂complexGaussianMatrix M K m Sigma
    = m := integral_matrix_eq _ m (integrable_apply_complexGaussianMatrix M K m Sigma)
    (integral_apply_complexGaussianMatrix M K m Sigma)

private lemma integral_mul_conj_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (i j : ι) : ∫ z : ι → ℂ, z i * star (z j)
    ∂properComplexGaussianMeasure μ C = C i j + μ i * star (μ j) := by
  let ν := properComplexGaussianMeasure μ C; have hint1 : Integrable (fun z : ι → ℂ ↦ z i * star (z
      j)) ν := (memLp_apply_properComplexGaussianMeasure μ C i 2 (by simp)).integrable_mul
      (memLp_apply_properComplexGaussianMeasure μ C j 2 (by simp)).star; have hint2 : Integrable
      (fun z : ι → ℂ ↦ μ i * star (z j)) ν := ((memLp_apply_properComplexGaussianMeasure μ C j 2 (by
      simp)).star.integrable (by norm_num)).const_mul _; have hint3 : Integrable (fun z : ι → ℂ ↦ z
      i * star (μ j)) ν := ((memLp_apply_properComplexGaussianMeasure μ C i 2 (by simp)).integrable
      (by norm_num)).mul_const _; have hint4 : Integrable (fun _ : ι → ℂ ↦ μ i * star (μ j)) ν :=
      integrable_const _; have hcov : ∫ z : ι → ℂ, (z i - μ i) * star (z j - μ j) ∂ν = C i j :=
      integral_mul_conj_sub_properComplexGaussianMeasure μ hC i j; have hid_eq : (fun z : ι → ℂ ↦ (z
      i - μ i) * star (z j - μ j)) = fun z ↦ (z i * star (z j) - μ i * star (z j)) - (z i * star (μ
      j) - μ i * star (μ j)) := (by funext z; simp only [star_sub]; ring) ; have hsub1 : ∫ z : ι →
      ℂ, ((z i * star (z j) - μ i * star (z j)) - (z i * star (μ j) - μ i * star (μ j))) ∂ν = (∫ z :
      ι → ℂ, (z i * star (z j) - μ i * star (z j)) ∂ν) - (∫ z : ι → ℂ, (z i * star (μ j) - μ i *
      star (μ j)) ∂ν) := integral_sub (hint1.sub hint2) (hint3.sub hint4); have h12 : ∫ z : ι → ℂ,
      (z i * star (z j) - μ i * star (z j)) ∂ν = (∫ z : ι → ℂ, z i * star (z j) ∂ν) - (∫ z : ι → ℂ,
      μ i * star (z j) ∂ν) := integral_sub hint1 hint2; have h34 : ∫ z : ι → ℂ, (z i * star (μ j) -
      μ i * star (μ j)) ∂ν = (∫ z : ι → ℂ, z i * star (μ j) ∂ν) - (∫ _ : ι → ℂ, μ i * star (μ j) ∂ν)
      := integral_sub hint3 hint4; rw [hid_eq, hsub1, h12, h34] at hcov
  have hcoord : ∀ k : ι, ∫ z : ι → ℂ, z k ∂ν = μ k := fun k ↦ by
    simpa [ν, integral_id_properComplexGaussianMeasure] using (ContinuousLinearMap.proj k : (ι → ℂ)
        →L[ℝ] ℂ).integral_comp_comm (IsGaussian.integrable_id (μ := ν))
  have hzj : ∫ z : ι → ℂ, star (z j) ∂ν = star (μ j) := by
    have hconj : ∫ z : ι → ℂ, star (z j) ∂ν = star (∫ z : ι → ℂ, z j ∂ν) :=
        Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((memLp_apply_properComplexGaussianMeasure μ C j 1 (by simp)).integrable le_rfl); simpa only
        [star_star] using hconj.trans (congrArg star (hcoord j))
  rw [integral_const_mul, hzj, integral_mul_const, hcoord i, integral_const] at hcov; simp only
      [probReal_univ, one_smul] at hcov; rw [← hcov]; ring

private lemma integral_row_star_mul_apply (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ) {Sigma : Matrix
    (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) (r : Fin M) (i j : Fin K) : ∫ X : Matrix (Fin M)
    (Fin K) ℂ, star (X r i) * X r j ∂complexGaussianMatrix M K m Sigma = Sigma i j + star (m r i) *
    m r j := by
  have hcont : Continuous fun z : Fin K → ℂ ↦ z i * star (z j) := (continuous_apply i).mul
      (continuous_star.comp (continuous_apply j)); have hev : ∫ z : Fin K → ℂ, z i * star (z j)
      ∂(complexGaussianMatrix M K m Sigma).map (fun X ↦ star (X r)) = ∫ X : Matrix (Fin M) (Fin K)
      ℂ, star (X r i) * X r j ∂complexGaussianMatrix M K m Sigma := (integral_map
      (hasLaw_star_row_complexGaussianMatrix M K m Sigma r).aemeasurable
      hcont.aestronglyMeasurable).trans (integral_congr_ae (ae_of_all _ fun X ↦ congrArg (star (X r
      i) * ·) (star_star (X r j)))); rw [map_star_row_complexGaussianMatrix] at hev; rw [← hev];
      simpa using integral_mul_conj_properComplexGaussianMeasure (star (m r)) hSigma i j

/-- Entrywise second moment of `Xᴴ * X` under `complexGaussianMatrix M K m Sigma`. -/
theorem integral_conjTranspose_mul_apply_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K)
    ℂ) {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) (i j : Fin K) : ∫ X : Matrix
    (Fin M) (Fin K) ℂ, (Xᴴ * X) i j ∂complexGaussianMatrix M K m Sigma = (M : ℂ) * Sigma i j + (mᴴ *
    m) i j := by
  have h1 : (fun X : Matrix (Fin M) (Fin K) ℂ ↦ (Xᴴ * X) i j) = fun X ↦ ∑ r : Fin M, star (X r i) *
      X r j := by funext X; simp [Matrix.mul_apply]
  have hsum : ∫ X : Matrix (Fin M) (Fin K) ℂ, (∑ r : Fin M, star (X r i) * X r j)
      ∂complexGaussianMatrix M K m Sigma = ∑ r : Fin M, ∫ X : Matrix (Fin M) (Fin K) ℂ, star (X r i)
      * X r j ∂complexGaussianMatrix M K m Sigma := integral_finsetSum Finset.univ fun r _ ↦
      (memLp_apply_complexGaussianMatrix M K m Sigma r i 2 (by simp)).star.integrable_mul
      (memLp_apply_complexGaussianMatrix M K m Sigma r j 2 (by simp)); rw [h1, hsum]; simp_rw
      [integral_row_star_mul_apply M K m hSigma _ i j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply]

/-- Second matrix moment of `complexGaussianMatrix M K m Sigma`:
`∫ X, Xᴴ * X ∂complexGaussianMatrix M K m Sigma = (M : ℂ) • Sigma + mᴴ * m`. -/
theorem integral_conjTranspose_mul_complexGaussianMatrix (M K : ℕ) (m : Matrix (Fin M) (Fin K) ℂ)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) : ∫ X : Matrix (Fin M) (Fin K) ℂ,
    Xᴴ * X ∂complexGaussianMatrix M K m Sigma = (M : ℂ) • Sigma + mᴴ * m := integral_matrix_eq _ ((M
    : ℂ) • Sigma + mᴴ * m) (integrable_conjTranspose_mul_apply M K m Sigma) fun i j ↦ by
      rw [integral_conjTranspose_mul_apply_complexGaussianMatrix M K m hSigma i j]; simp

/-- Centered second matrix moment:
`∫ X, Xᴴ * X ∂complexGaussianMatrix M K 0 Sigma = (M : ℂ) • Sigma`. -/
theorem integral_conjTranspose_mul_complexGaussianMatrix_zero (M K : ℕ) {Sigma : Matrix (Fin K) (Fin
    K) ℂ} (hSigma : Sigma.PosSemidef) : ∫ X : Matrix (Fin M) (Fin K) ℂ, Xᴴ * X
    ∂complexGaussianMatrix M K 0 Sigma = (M : ℂ) • Sigma := by
  simpa using integral_conjTranspose_mul_complexGaussianMatrix M K 0 hSigma

/-- Second matrix moment of `stdComplexGaussianMatrix M K`:
`∫ X, Xᴴ * X ∂stdComplexGaussianMatrix M K = (M : ℂ) • 1`. -/
@[simp] theorem integral_conjTranspose_mul_stdComplexGaussianMatrix (M K : ℕ) : ∫ X : Matrix (Fin M)
    (Fin K) ℂ, Xᴴ * X ∂stdComplexGaussianMatrix M K = (M : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  simpa [stdComplexGaussianMatrix_def] using integral_conjTranspose_mul_complexGaussianMatrix_zero M
      K Matrix.PosDef.one.posSemidef
open scoped Matrix.Norms.L2Operator
/-- Concrete `2 × 2` non-vacuity witness for `complexGaussianMatrix` with non-diagonal
covariance `Sigma` and non-zero complex mean `m`. -/
theorem exists_fin_two_complexGaussianMatrix_witness : ∃ (Sigma m : Matrix (Fin 2) (Fin 2) ℂ),
    Sigma.PosSemidef ∧ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Sigma).PosSemidef ∧ Sigma 0 1 = Complex.I
    ∧ m 1 0 = Complex.I ∧ (∫ X : Matrix (Fin 2) (Fin 2) ℂ, X ∂complexGaussianMatrix 2 2 m Sigma) = m
    ∧ (∫ X : Matrix (Fin 2) (Fin 2) ℂ, Xᴴ * X ∂complexGaussianMatrix 2 2 0 Sigma) = (2 : ℂ) • Sigma
    ∧ (∫ X : Matrix (Fin 2) (Fin 2) ℂ, Xᴴ * X ∂complexGaussianMatrix 2 2 m Sigma) = (2 : ℂ) • Sigma
    + mᴴ * m := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]; let m : Matrix (Fin 2) (Fin 2) ℂ :=
      !![1, 0; Complex.I, 1]; have hpsd : (Aᴴ * A).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self A
  refine ⟨Aᴴ * A, m, hpsd, posSemidef_one_kronecker 2 hpsd, by simp [A, Matrix.mul_apply], rfl,
      integral_id_complexGaussianMatrix 2 2 m (Aᴴ * A),
      integral_conjTranspose_mul_complexGaussianMatrix_zero 2 2 hpsd,
      integral_conjTranspose_mul_complexGaussianMatrix 2 2 m hpsd⟩
end ProbabilityTheory
