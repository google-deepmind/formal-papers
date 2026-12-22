/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.RandomMatrices.Ginibre.Invariant
import TauCeti.Probability.RandomMatrices.Ginibre.Rank

/-!
# Complex Wishart Laws, First-Moment Matching, and Inverse First Moments

Noncentral and central complex Wishart laws `ProbabilityTheory.complexNoncentralWishartMeasure` and
`ProbabilityTheory.complexCentralWishartMeasure` (identifying the standard unit-scale case with
`TauCeti.Probability.gaussianGramComplex`), their first moments, first-moment matching, congruence
transport, standard complex Gaussian squared Euclidean norm gamma/inverse-gamma laws, and the
inverse first moment `𝔼[W⁻¹] = ((M : ℂ) - K)⁻¹ • Sigma⁻¹` for `K < M` and `Sigma.PosDef`.

## Main declarations

* `ProbabilityTheory.complexNoncentralWishartMeasure`,
  `ProbabilityTheory.complexCentralWishartMeasure`,
  `ProbabilityTheory.complexCentralWishartMeasure_fin_one`
* `ProbabilityTheory.integral_id_complexNoncentralWishartMeasure`,
  `ProbabilityTheory.integral_id_complexCentralWishartMeasure`,
  `ProbabilityTheory.integral_id_gaussianGramComplex`,
  `ProbabilityTheory.integral_id_complexCentralWishartMeasure_momentMatch`,
  `ProbabilityTheory.map_conjTranspose_mul_mul_complexCentralWishartMeasure`
* `ProbabilityTheory.map_re_dotProduct_self_properComplexGaussianMeasure_one`,
  `ProbabilityTheory.map_inv_re_dotProduct_self_properComplexGaussianMeasure_one`,
  `ProbabilityTheory.integrable_inv_re_dotProduct_self_properComplexGaussianMeasure_one`,
  `ProbabilityTheory.integral_inv_re_dotProduct_self_properComplexGaussianMeasure_one`
* `ProbabilityTheory.ae_isUnit_det_conjTranspose_mul_ginibreComplex`,
  `ProbabilityTheory.ae_isUnit_det_complexCentralWishartMeasure`,
  `ProbabilityTheory.integrable_inv_gaussianGramComplex`,
  `ProbabilityTheory.integral_inv_gaussianGramComplex`,
  `ProbabilityTheory.integrable_inv_complexCentralWishartMeasure`,
  `ProbabilityTheory.integral_inv_complexCentralWishartMeasure`,
  `ProbabilityTheory.integral_inv_apply_complexCentralWishartMeasure`

## References

* Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi Wang, *Ergodic Rate Analysis of Reconfigurable
  Intelligent Surface-Aided Massive MIMO Systems with ZF Detectors*, arXiv:2107.07925 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator

namespace ProbabilityTheory

@[local fun_prop] private lemma measurable_conjTranspose_mul {ι κ : Type*} [Fintype ι] :
    Measurable (fun Q : Matrix ι κ ℂ ↦ Qᴴ * Q) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply

@[local fun_prop] private lemma measurable_conjTranspose_mul_mul {κ κ' : Type*} [Fintype κ]
    (A : Matrix κ κ' ℂ) : Measurable (fun W : Matrix κ κ ℂ ↦ Aᴴ * W * A) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul Matrix.measurable_apply).mul_const _

@[local fun_prop] private lemma measurable_matrix_inv {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Measurable (fun W : Matrix κ κ ℂ ↦ W⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

/-- Noncentral complex Wishart law on `Matrix κ κ ℂ`: the pushforward of the complex matrix-normal
law `Q ~ CN(Mbar, I_ι ⊗ Sigma)` under `Q ↦ Qᴴ * Q`. -/
noncomputable def complexNoncentralWishartMeasure {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (Mbar : Matrix ι κ ℂ) (Sigma : Matrix κ κ ℂ) :
    Measure (Matrix κ κ ℂ) :=
  ((Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma).map
    (fun q ↦ Mbar + Matrix.of fun r c ↦ star (q r c))).map (fun Q ↦ Qᴴ * Q)

/-- Central complex Wishart law `CW_κ(|ι|, Sigma)` on `Matrix κ κ ℂ`. -/
noncomputable def complexCentralWishartMeasure (ι : Type*) [Fintype ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Sigma : Matrix κ κ ℂ) :
    Measure (Matrix κ κ ℂ) :=
  complexNoncentralWishartMeasure (0 : Matrix ι κ ℂ) Sigma

private lemma measurable_add_star_rows {ι κ : Type*} (Mbar : Matrix ι κ ℂ) :
    Measurable (fun q : ι → κ → ℂ ↦ Mbar + Matrix.of fun r c ↦ star (q r c)) :=
  Measurable.of_eval_matrix _ fun r c ↦ measurable_const.add
    (continuous_star.measurable.comp ((measurable_pi_apply c).comp (measurable_pi_apply r)))

/-- Every noncentral complex Wishart law is a probability measure. -/
instance isProbabilityMeasure_complexNoncentralWishartMeasure {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (Mbar : Matrix ι κ ℂ) (Sigma : Matrix κ κ ℂ) :
    IsProbabilityMeasure (complexNoncentralWishartMeasure Mbar Sigma) := by
  unfold complexNoncentralWishartMeasure
  infer_instance

/-- Every central complex Wishart law is a probability measure. -/
instance isProbabilityMeasure_complexCentralWishartMeasure (ι : Type*) [Fintype ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Sigma : Matrix κ κ ℂ) :
    IsProbabilityMeasure (complexCentralWishartMeasure ι Sigma) :=
  isProbabilityMeasure_complexNoncentralWishartMeasure (0 : Matrix ι κ ℂ) Sigma

/-- The standard central complex Wishart law `complexCentralWishartMeasure (Fin M) 1` coincides
with `TauCeti.Probability.gaussianGramComplex K M`. -/
theorem complexCentralWishartMeasure_fin_one (M K : ℕ) :
    complexCentralWishartMeasure (Fin M) (1 : Matrix (Fin K) (Fin K) ℂ) =
      gaussianGramComplex K M := by
  change (complexGaussianMatrix M K 0 1).map (fun Q ↦ Qᴴ * Q) = gaussianGramComplex K M
  rw [complexGaussianMatrix_zero_one, map_conjTranspose_mul_self_ginibreComplex]

/-- Under `complexGaussianMatrix M K Mbar Sigma`, `Q ↦ Qᴴ * Q` has law
`complexNoncentralWishartMeasure Mbar Sigma`. -/
theorem hasLaw_conjTranspose_mul_complexGaussianMatrix (M K : ℕ)
    (Mbar : Matrix (Fin M) (Fin K) ℂ) (Sigma : Matrix (Fin K) (Fin K) ℂ) :
    HasLaw (fun Q : Matrix (Fin M) (Fin K) ℂ ↦ Qᴴ * Q)
      (complexNoncentralWishartMeasure Mbar Sigma)
      (complexGaussianMatrix M K Mbar Sigma) :=
  ⟨measurable_conjTranspose_mul.aemeasurable, rfl⟩

private lemma matrix_eq_sum_single {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (A : Matrix a b ℂ) :
    A = ∑ i : a, ∑ j : b, (A i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq']

private lemma integrable_matrix_of_apply {Ω a b : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype a] [Fintype b] [DecidableEq b] (F : Ω → Matrix a b ℂ)
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) : Integrable F μ := by
  classical
  rw [show F = fun ω ↦ ∑ i : a, ∑ j : b, (F ω i j) • Matrix.single i j (1 : ℂ) from
    funext fun ω ↦ matrix_eq_sum_single (F ω)]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _

private lemma integral_matrix_eq {Ω a b : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype a] [Fintype b] [DecidableEq b] (F : Ω → Matrix a b ℂ)
    (A : Matrix a b ℂ) (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ)
    (hA : ∀ i j, ∫ ω, F ω i j ∂μ = A i j) : ∫ ω, F ω ∂μ = A := by
  classical
  have hdec : F = fun ω ↦ ∑ i : a, ∑ j : b, (F ω i j) • Matrix.single i j (1 : ℂ) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  rw [hdec, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (matrix_eq_sum_single A).symm
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_smul_const, hA i j]

private noncomputable def matrixEntryCLM {a b : Type*} [Fintype a] [Fintype b]
    (i : a) (j : b) : Matrix a b ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma memLp_eval_pi_properComplex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Sigma : Matrix κ κ ℂ) (r : ι) (c : κ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun q : ι → κ → ℂ ↦ q r c) p
      (Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma) := by
  have hbase := memLp_apply_properComplexGaussianMeasure (0 : κ → ℂ) Sigma c p hp
  rw [← (measurePreserving_eval (fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma)
    r).map_eq] at hbase
  exact (memLp_map_measure_iff hbase.aestronglyMeasurable
    (measurable_pi_apply r).aemeasurable).mp hbase

private lemma integrable_row_gram_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Mbar : Matrix ι κ ℂ) (Sigma : Matrix κ κ ℂ) (r : ι) (i j : κ) :
    Integrable (fun q : ι → κ → ℂ ↦ (star (Mbar r i) + q r i) * (Mbar r j + star (q r j)))
      (Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma) := by
  have hi : MemLp (fun q : ι → κ → ℂ ↦ star (Mbar r i) + q r i) 2
      (Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma) :=
    (memLp_const _).add (memLp_eval_pi_properComplex Sigma r i 2 (by simp))
  have hj : MemLp (fun q : ι → κ → ℂ ↦ Mbar r j + star (q r j)) 2
      (Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma) :=
    (memLp_const _).add (memLp_eval_pi_properComplex Sigma r j 2 (by simp)).star
  exact hi.integrable_mul hj

private lemma integral_row_gram_pi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Mbar : Matrix ι κ ℂ) {Sigma : Matrix κ κ ℂ} (hSigma : Sigma.PosSemidef) (r : ι) (i j : κ) :
    ∫ q : ι → κ → ℂ, (star (Mbar r i) + q r i) * (Mbar r j + star (q r j))
      ∂(Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma) =
      Sigma i j + star (Mbar r i) * Mbar r j := by
  let ν := properComplexGaussianMeasure (0 : κ → ℂ) Sigma
  have hmp := (measurePreserving_eval (fun _ : ι ↦ ν) r).map_eq
  have hcont : Continuous (fun z : κ → ℂ ↦ (star (Mbar r i) + z i) * (Mbar r j + star (z j))) :=
    (continuous_const.add (continuous_apply i)).mul
      (continuous_const.add (continuous_star.comp (continuous_apply j)))
  have hmap := integral_map (measurable_pi_apply r).aemeasurable hcont.aestronglyMeasurable
    (μ := Measure.pi fun _ : ι ↦ ν)
  rw [hmp] at hmap
  rw [← hmap]
  have hz_int (k : κ) : Integrable (fun z : κ → ℂ ↦ z k) ν :=
    (memLp_apply_properComplexGaussianMeasure (0 : κ → ℂ) Sigma k 1 (by simp)).integrable le_rfl
  have hz_zero (k : κ) : ∫ z : κ → ℂ, z k ∂ν = 0 := by
    simpa [ν, integral_id_properComplexGaussianMeasure] using
      (ContinuousLinearMap.proj k : (κ → ℂ) →L[ℝ] ℂ).integral_comp_comm
        (IsGaussian.integrable_id (μ := ν))
  have hz_star_zero (k : κ) : ∫ z : κ → ℂ, star (z k) ∂ν = 0 := by
    have hc : ∫ z : κ → ℂ, star (z k) ∂ν = star (∫ z : κ → ℂ, z k ∂ν) :=
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hz_int k)
    rw [hc, hz_zero k, star_zero]
  have hzz_int : Integrable (fun z : κ → ℂ ↦ z i * star (z j)) ν :=
    (memLp_apply_properComplexGaussianMeasure (0 : κ → ℂ) Sigma i 2 (by simp)).integrable_mul
      (memLp_apply_properComplexGaussianMeasure (0 : κ → ℂ) Sigma j 2 (by simp)).star
  have hzz : ∫ z : κ → ℂ, z i * star (z j) ∂ν = Sigma i j := by
    simpa [ν, sub_zero] using integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : κ → ℂ) hSigma i j
  have hexp : (fun z : κ → ℂ ↦ (star (Mbar r i) + z i) * (Mbar r j + star (z j))) =
      fun z ↦ (star (Mbar r i) * Mbar r j + star (Mbar r i) * star (z j)) +
        (z i * Mbar r j + z i * star (z j)) := by funext z; ring
  have h1 : Integrable (fun _ : κ → ℂ ↦ star (Mbar r i) * Mbar r j) ν := integrable_const _
  have h2 : Integrable (fun z : κ → ℂ ↦ star (Mbar r i) * star (z j)) ν :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hz_int j)).const_mul _
  have h3 : Integrable (fun z : κ → ℂ ↦ z i * Mbar r j) ν := (hz_int i).mul_const _
  have h12 : Integrable (fun z : κ → ℂ ↦ star (Mbar r i) * Mbar r j + star (Mbar r i) * star (z j))
      ν := h1.add h2
  have h34 : Integrable (fun z : κ → ℂ ↦ z i * Mbar r j + z i * star (z j)) ν := h3.add hzz_int
  rw [hexp, integral_add h12 h34, integral_add h1 h2, integral_add h3 hzz_int,
    integral_const, integral_const_mul, hz_star_zero j, integral_mul_const, hz_zero i, hzz]
  simp [add_comm]

/-- The identity map `W ↦ W` is integrable under `complexNoncentralWishartMeasure Mbar Sigma`. -/
theorem integrable_id_complexNoncentralWishartMeasure {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (Mbar : Matrix ι κ ℂ) (Sigma : Matrix κ κ ℂ) :
    Integrable (fun W : Matrix κ κ ℂ ↦ W) (complexNoncentralWishartMeasure Mbar Sigma) := by
  refine integrable_matrix_of_apply _ fun i j ↦ ?_
  rw [complexNoncentralWishartMeasure,
    Measure.map_map measurable_conjTranspose_mul (measurable_add_star_rows Mbar),
    integrable_map_measure Matrix.measurable_apply.aestronglyMeasurable
      (measurable_conjTranspose_mul.comp (measurable_add_star_rows Mbar)).aemeasurable]
  have heq : ((fun W : Matrix κ κ ℂ ↦ W i j) ∘ (fun Q : Matrix ι κ ℂ ↦ Qᴴ * Q) ∘
      fun q : ι → κ → ℂ ↦ Mbar + Matrix.of fun r c ↦ star (q r c)) =
      fun q ↦ ∑ r : ι, (star (Mbar r i) + q r i) * (Mbar r j + star (q r j)) := by
    funext q; simp [Matrix.mul_apply]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun r _ ↦ integrable_row_gram_pi Mbar Sigma r i j

/-- First matrix moment of `complexNoncentralWishartMeasure Mbar Sigma`:
`∫ W, W = (Fintype.card ι : ℂ) • Sigma + Mbarᴴ * Mbar`. -/
theorem integral_id_complexNoncentralWishartMeasure {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (Mbar : Matrix ι κ ℂ) {Sigma : Matrix κ κ ℂ}
    (hSigma : Sigma.PosSemidef) :
    ∫ W : Matrix κ κ ℂ, W ∂complexNoncentralWishartMeasure Mbar Sigma =
      (Fintype.card ι : ℂ) • Sigma + Mbarᴴ * Mbar := by
  have hint := integrable_id_complexNoncentralWishartMeasure Mbar Sigma
  refine integral_matrix_eq _ _ (fun i j ↦ (matrixEntryCLM i j).integrable_comp hint)
    fun i j ↦ ?_
  rw [complexNoncentralWishartMeasure,
    Measure.map_map measurable_conjTranspose_mul (measurable_add_star_rows Mbar),
    integral_map (measurable_conjTranspose_mul.comp (measurable_add_star_rows Mbar)).aemeasurable
      Matrix.measurable_apply.aestronglyMeasurable]
  have heq : (fun q : ι → κ → ℂ ↦
      ((fun Q : Matrix ι κ ℂ ↦ Qᴴ * Q) ∘
        fun q : ι → κ → ℂ ↦ Mbar + Matrix.of fun r c ↦ star (q r c)) q i j) =
      fun q ↦ ∑ r : ι, (star (Mbar r i) + q r i) * (Mbar r j + star (q r j)) := by
    funext q; simp [Matrix.mul_apply]
  rw [heq, integral_finsetSum Finset.univ fun r _ ↦ integrable_row_gram_pi Mbar Sigma r i j]
  simp_rw [integral_row_gram_pi Mbar hSigma _ i j, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The identity map `W ↦ W` is integrable under `complexCentralWishartMeasure ι Sigma`. -/
theorem integrable_id_complexCentralWishartMeasure (ι : Type*) [Fintype ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Sigma : Matrix κ κ ℂ) :
    Integrable (fun W : Matrix κ κ ℂ ↦ W) (complexCentralWishartMeasure ι Sigma) :=
  integrable_id_complexNoncentralWishartMeasure (0 : Matrix ι κ ℂ) Sigma

/-- First matrix moment of `complexCentralWishartMeasure ι Sigma`:
`∫ W, W = (Fintype.card ι : ℂ) • Sigma`. -/
theorem integral_id_complexCentralWishartMeasure (ι : Type*) [Fintype ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {Sigma : Matrix κ κ ℂ} (hSigma : Sigma.PosSemidef) :
    ∫ W : Matrix κ κ ℂ, W ∂complexCentralWishartMeasure ι Sigma =
      (Fintype.card ι : ℂ) • Sigma := by
  simpa [complexCentralWishartMeasure] using
    integral_id_complexNoncentralWishartMeasure (0 : Matrix ι κ ℂ) hSigma

/-- First matrix moment of `TauCeti.Probability.gaussianGramComplex K M`:
`∫ W, W = (M : ℂ) • 1`. -/
@[simp] theorem integral_id_gaussianGramComplex (K M : ℕ) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W ∂gaussianGramComplex K M =
      (M : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  rw [← complexCentralWishartMeasure_fin_one M K]
  simpa using integral_id_complexCentralWishartMeasure (Fin M)
    (Matrix.PosDef.one : (1 : Matrix (Fin K) (Fin K) ℂ).PosDef).posSemidef

/-- First-moment matching between `complexNoncentralWishartMeasure Mbar Sigma` and
`complexCentralWishartMeasure ι (Sigma + (Fintype.card ι : ℂ)⁻¹ • (Mbarᴴ * Mbar))`. -/
theorem integral_id_complexCentralWishartMeasure_momentMatch {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (hι : 0 < Fintype.card ι)
    (Mbar : Matrix ι κ ℂ) {Sigma : Matrix κ κ ℂ} (hSigma : Sigma.PosSemidef) :
    ∫ W : Matrix κ κ ℂ, W ∂complexNoncentralWishartMeasure Mbar Sigma =
      ∫ W : Matrix κ κ ℂ, W ∂complexCentralWishartMeasure ι
        (Sigma + ((Fintype.card ι : ℂ)⁻¹) • (Mbarᴴ * Mbar)) := by
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hMbar_psd : (((Fintype.card ι : ℂ)⁻¹) • (Mbarᴴ * Mbar)).PosSemidef := by
    have hreal : ((Fintype.card ι : ℂ)⁻¹) • (Mbarᴴ * Mbar) =
        ((Fintype.card ι : ℝ)⁻¹) • (Mbarᴴ * Mbar) := by
      ext i j; simp [Complex.real_smul]
    rw [hreal]
    exact (Matrix.posSemidef_conjTranspose_mul_self Mbar).smul (by positivity)
  rw [integral_id_complexNoncentralWishartMeasure Mbar hSigma,
    integral_id_complexCentralWishartMeasure ι (hSigma.add hMbar_psd), smul_add, smul_smul,
    mul_inv_cancel₀ hcard_ne, one_smul]

/-- Congruence pushforward of `complexCentralWishartMeasure`: `W ↦ Aᴴ * W * A` maps
`complexCentralWishartMeasure ι Sigma` to `complexCentralWishartMeasure ι (Aᴴ * Sigma * A)`. -/
theorem map_conjTranspose_mul_mul_complexCentralWishartMeasure (ι : Type*) [Fintype ι]
    {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {Sigma : Matrix κ κ ℂ} (hSigma : Sigma.PosSemidef) (A : Matrix κ κ' ℂ) :
    (complexCentralWishartMeasure ι Sigma).map (fun W ↦ Aᴴ * W * A) =
      complexCentralWishartMeasure ι (Aᴴ * Sigma * A) := by
  have hmeas_mul : Measurable (fun z : κ → ℂ ↦ Aᴴ *ᵥ z + 0) :=
    Measurable.of_eval fun c : κ' ↦ by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k)).add measurable_const
  have hmeas_pi : Measurable (fun (q : ι → κ → ℂ) (r : ι) ↦ Aᴴ *ᵥ q r + 0) :=
    Measurable.of_eval fun r : ι ↦ hmeas_mul.comp (measurable_pi_apply r)
  have hpi : (Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ → ℂ) Sigma).map
      (fun (q : ι → κ → ℂ) (r : ι) ↦ Aᴴ *ᵥ q r + 0) =
      Measure.pi fun _ : ι ↦ properComplexGaussianMeasure (0 : κ' → ℂ) (Aᴴ * Sigma * A) := by
    rw [Measure.pi_map_pi fun _ ↦ hmeas_mul.aemeasurable]
    congr 1; funext _
    simpa [Matrix.conjTranspose_conjTranspose] using
      map_affine_properComplexGaussianMeasure (0 : κ → ℂ) hSigma Aᴴ 0
  rw [complexCentralWishartMeasure, complexNoncentralWishartMeasure,
    complexCentralWishartMeasure, complexNoncentralWishartMeasure, ← hpi,
    Measure.map_map measurable_conjTranspose_mul (measurable_add_star_rows 0),
    Measure.map_map (measurable_conjTranspose_mul_mul A)
      (measurable_conjTranspose_mul.comp (measurable_add_star_rows 0)),
    Measure.map_map (measurable_add_star_rows 0) hmeas_pi,
    Measure.map_map measurable_conjTranspose_mul ((measurable_add_star_rows 0).comp hmeas_pi)]
  congr 1; funext q
  simp only [Function.comp_apply, zero_add]
  have hQA : (Matrix.of fun (r : ι) (c : κ) ↦ star (q r c)) * A =
      Matrix.of fun (r : ι) (c : κ') ↦ star ((Aᴴ *ᵥ q r + 0) c) := by
    ext r c; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [← hQA, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Under `properComplexGaussianMeasure 0 1` on `ι → ℂ` with `0 < Fintype.card ι`,
`z ↦ (star z ⬝ᵥ z).re` has `gammaMeasure (Fintype.card ι) 1` distribution. -/
theorem map_re_dotProduct_self_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hι : 0 < Fintype.card ι) :
    (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map
        (fun z ↦ (star z ⬝ᵥ z).re) =
      gammaMeasure (Fintype.card ι) 1 := by
  let c : ℝ := Real.sqrt (2⁻¹)
  have hc_sq : c ^ 2 = 2⁻¹ := Real.sq_sqrt (by norm_num)
  have hcov : complexGaussianRealCovariance (1 : Matrix ι ι ℂ) =
      c ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    rw [hc_sq]; ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h]
  have hgauss : (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map
      (complexToRealEuclidean ι) =
      ((Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map
        (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (0 : EuclideanSpace ℝ (ι ⊕ ι)) + c • x) := by
    have hscale_g := map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) Matrix.PosSemidef.one 0 c
    simp only [smul_zero, add_zero] at hscale_g
    rw [map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero, hcov, ← hscale_g,
      multivariateGaussian_one_eq_map_pi 0]
    simp
  have hnorm : (fun z : ι → ℂ ↦ (star z ⬝ᵥ z).re) =
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ∑ k : ι ⊕ ι, (x k) ^ 2) ∘ complexToRealEuclidean ι := by
    funext z
    rw [Function.comp_apply, ← inner_complexToRealEuclidean ι z z,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  rw [hnorm, ← Measure.map_map (by fun_prop) (by fun_prop), hgauss,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have hscale : (((fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ ∑ k : ι ⊕ ι, (x k) ^ 2) ∘
      fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (0 : EuclideanSpace ℝ (ι ⊕ ι)) + c • x) ∘
      WithLp.toLp 2) =
      (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ∘ fun y : ι ⊕ ι → ℝ ↦ ∑ k : ι ⊕ ι, (y k) ^ 2 := by
    funext y
    simp only [Function.comp_apply, zero_add, PiLp.smul_apply, smul_eq_mul, mul_pow, hc_sq,
      ← Finset.mul_sum]
  have hsum := map_sum_sq_pi_gaussianReal (ι := ι ⊕ ι) (1 : NNReal)
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) = 2 * (Fintype.card ι : ℝ) := by
    simp [Fintype.card_sum, two_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι ⊕ ι) : ℝ) := by rw [hcard]; positivity
  rw [hscale, ← Measure.map_map (by fun_prop) (by fun_prop), hsum,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [NNReal.coe_one, one_mul]
  have hid : ((fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ∘ fun x : ℝ ↦ x) = ((2⁻¹ : ℝ) * ·) := rfl
  rw [hid, chiSquaredMeasure_eq_gammaMeasure hcard_pos,
    gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2⁻¹), hcard]
  congr 1 <;> ring

/-- Under `properComplexGaussianMeasure 0 1` on `ι → ℂ` with `0 < Fintype.card ι`,
`z ↦ ((star z ⬝ᵥ z).re)⁻¹` has `inverseGammaMeasure (Fintype.card ι) 1` distribution. -/
theorem map_inv_re_dotProduct_self_properComplexGaussianMeasure_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hι : 0 < Fintype.card ι) :
    (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)).map
        (fun z ↦ ((star z ⬝ᵥ z).re)⁻¹) =
      inverseGammaMeasure (Fintype.card ι) 1 := by
  have hcomp : (fun z : ι → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹) = Inv.inv ∘ fun z ↦ (star z ⬝ᵥ z).re := rfl
  rw [hcomp, ← Measure.map_map measurable_inv (by fun_prop),
    map_re_dotProduct_self_properComplexGaussianMeasure_one hι,
    ← inverseGammaMeasure_of_pos (Nat.cast_pos.mpr hι) zero_lt_one]

/-- Integrability of `z ↦ ((star z ⬝ᵥ z).re)⁻¹` under `properComplexGaussianMeasure 0 1` when
`1 < Fintype.card ι`. -/
theorem integrable_inv_re_dotProduct_self_properComplexGaussianMeasure_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hι : 1 < Fintype.card ι) :
    Integrable (fun z : ι → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹)
      (properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)) := by
  have hι0 : 0 < Fintype.card ι := lt_trans zero_lt_one hι
  have hint : Integrable id (inverseGammaMeasure (Fintype.card ι) 1) :=
    (integrable_id_inverseGammaMeasure_iff (Nat.cast_pos.mpr hι0) zero_lt_one).mpr
      (by exact_mod_cast hι)
  rw [← map_inv_re_dotProduct_self_properComplexGaussianMeasure_one hι0] at hint
  exact (integrable_map_measure aestronglyMeasurable_id
    (by fun_prop : Measurable fun z : ι → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹).aemeasurable).mp hint

/-- Expectation of `z ↦ ((star z ⬝ᵥ z).re)⁻¹` under `properComplexGaussianMeasure 0 1` when
`1 < Fintype.card ι`. -/
theorem integral_inv_re_dotProduct_self_properComplexGaussianMeasure_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hι : 1 < Fintype.card ι) :
    ∫ z : ι → ℂ, ((star z ⬝ᵥ z).re)⁻¹
        ∂properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) =
      1 / ((Fintype.card ι : ℝ) - 1) := by
  have hι0 : 0 < Fintype.card ι := lt_trans zero_lt_one hι
  have hmap := integral_map
    (by fun_prop : Measurable fun z : ι → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹).aemeasurable
    aestronglyMeasurable_id
    (μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ))
  simp only [id_eq] at hmap
  rw [map_inv_re_dotProduct_self_properComplexGaussianMeasure_one hι0,
    integral_id_inverseGammaMeasure zero_lt_one (by exact_mod_cast hι)] at hmap
  exact hmap.symm

private noncomputable def orthProjCompl {M q : ℕ} (Z₀ : Matrix (Fin M) (Fin q) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  1 - Z₀ * (Z₀ᴴ * Z₀)⁻¹ * Z₀ᴴ

private lemma orthProjCompl_conjTranspose {M q : ℕ} (Z₀ : Matrix (Fin M) (Fin q) ℂ) :
    (orthProjCompl Z₀)ᴴ = orthProjCompl Z₀ := by
  have hA : (Z₀ᴴ * Z₀)ᴴ = Z₀ᴴ * Z₀ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [orthProjCompl, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, hA, Matrix.mul_assoc]

private lemma orthProjCompl_mul_self_right {M q : ℕ} {Z₀ : Matrix (Fin M) (Fin q) ℂ}
    (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) : orthProjCompl Z₀ * Z₀ = 0 := by
  simp only [orthProjCompl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (Z₀ᴴ * Z₀) hZ₀, Matrix.mul_one, sub_self]

private lemma conjTranspose_mul_orthProjCompl {M q : ℕ} {Z₀ : Matrix (Fin M) (Fin q) ℂ}
    (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) : Z₀ᴴ * orthProjCompl Z₀ = 0 := by
  rw [← orthProjCompl_conjTranspose, ← Matrix.conjTranspose_mul,
    orthProjCompl_mul_self_right hZ₀, Matrix.conjTranspose_zero]

private lemma orthProjCompl_mul_orthProjCompl {M q : ℕ} {Z₀ : Matrix (Fin M) (Fin q) ℂ}
    (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) : orthProjCompl Z₀ * orthProjCompl Z₀ = orthProjCompl Z₀ := by
  calc orthProjCompl Z₀ * orthProjCompl Z₀
      = orthProjCompl Z₀ * 1 - (orthProjCompl Z₀ * Z₀) * ((Z₀ᴴ * Z₀)⁻¹ * Z₀ᴴ) := by
        simp [orthProjCompl, Matrix.mul_sub, Matrix.mul_assoc]
    _ = orthProjCompl Z₀ := by rw [Matrix.mul_one, orthProjCompl_mul_self_right hZ₀,
        Matrix.zero_mul, sub_zero]

private lemma star_dotProduct_orthProjCompl_im {M q : ℕ} (Z₀ : Matrix (Fin M) (Fin q) ℂ)
    (z : Fin M → ℂ) : (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).im = 0 := by
  have h : star (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)) = star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, orthProjCompl_conjTranspose,
      ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp h

private lemma exists_isometry_orthProjCompl {M q : ℕ} (hqM : q ≤ M)
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) :
    ∃ U : Matrix (Fin (M - q)) (Fin M) ℂ,
      U * Uᴴ = 1 ∧ ∀ z : Fin M → ℂ,
        star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) := by
  let P := orthProjCompl Z₀
  let pL : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) := Matrix.toEuclideanLin P
  let zL : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) := Matrix.toEuclideanLin Z₀
  have hP_herm : Pᴴ = P := orthProjCompl_conjTranspose Z₀
  have hP_idem : P * P = P := orthProjCompl_mul_orthProjCompl hZ₀
  have hpL_apply (x : EuclideanSpace ℂ (Fin M)) : (pL x).ofLp = P *ᵥ x.ofLp := rfl
  have hzL_apply (x : EuclideanSpace ℂ (Fin q)) : (zL x).ofLp = Z₀ *ᵥ x.ofLp := rfl
  have hzL_inj : Function.Injective zL := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : Z₀ *ᵥ x.ofLp = 0 := by simpa [hzL_apply] using congrArg WithLp.ofLp hx
    have h1 : x.ofLp = 0 := by
      calc x.ofLp = ((Z₀ᴴ * Z₀)⁻¹ * (Z₀ᴴ * Z₀)) *ᵥ x.ofLp := by
            rw [Matrix.nonsing_inv_mul _ hZ₀, Matrix.one_mulVec]
        _ = (Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ (Z₀ *ᵥ x.ofLp)) := by
            simp [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact WithLp.ofLp_injective 2 h1
  have hker : LinearMap.ker pL = LinearMap.range zL := by
    ext x; constructor
    · intro hx
      have hPx : P *ᵥ x.ofLp = 0 := by simpa [hpL_apply] using congrArg WithLp.ofLp hx
      refine ⟨WithLp.toLp 2 (((Z₀ᴴ * Z₀)⁻¹ * Z₀ᴴ) *ᵥ x.ofLp), WithLp.ofLp_injective 2 ?_⟩
      have hsub : x.ofLp - Z₀ *ᵥ (((Z₀ᴴ * Z₀)⁻¹ * Z₀ᴴ) *ᵥ x.ofLp) = P *ᵥ x.ofLp := by
        simp [P, orthProjCompl, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hzL_apply, WithLp.ofLp_toLp]
      exact (sub_eq_zero.mp (hsub.trans hPx)).symm
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2
      simp only [hpL_apply, hzL_apply, P, WithLp.ofLp_zero]
      rw [Matrix.mulVec_mulVec, orthProjCompl_mul_self_right hZ₀, Matrix.zero_mulVec]
  have hdim : Module.finrank ℂ (LinearMap.range pL) = M - q := by
    have h1 := LinearMap.finrank_range_add_finrank_ker pL
    rw [hker, LinearMap.finrank_range_of_inj hzL_inj, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h1
    omega
  let b : OrthonormalBasis (Fin (M - q)) ℂ (LinearMap.range pL) :=
    (stdOrthonormalBasis ℂ (LinearMap.range pL)).reindex (finCongr hdim)
  let U : Matrix (Fin (M - q)) (Fin M) ℂ :=
    Matrix.of fun i r ↦ star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp r)
  have hinner_b (i : Fin (M - q)) (x : EuclideanSpace ℂ (Fin M)) :
      (U *ᵥ x.ofLp) i = ⟪(b i : LinearMap.range pL),
        (⟨pL x, LinearMap.mem_range_self pL x⟩ : LinearMap.range pL)⟫_ℂ := by
    obtain ⟨y, hy⟩ := (b i).property
    have hbi : P *ᵥ ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp =
        ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp := by
      have : pL (b i : EuclideanSpace ℂ (Fin M)) = (b i : EuclideanSpace ℂ (Fin M)) := by
        rw [← hy]; apply WithLp.ofLp_injective 2
        simp only [hpL_apply]
        rw [Matrix.mulVec_mulVec, hP_idem]
      exact congrArg WithLp.ofLp this
    calc (U *ᵥ x.ofLp) i
        = star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp) ⬝ᵥ x.ofLp := rfl
      _ = star (P *ᵥ ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp) ⬝ᵥ x.ofLp := by
          rw [hbi]
      _ = star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin M)).ofLp) ⬝ᵥ (P *ᵥ x.ofLp) := by
          rw [Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec]
      _ = ⟪(b i : LinearMap.range pL),
            (⟨pL x, LinearMap.mem_range_self pL x⟩ : LinearMap.range pL)⟫_ℂ := by
          simp [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, hpL_apply,
            dotProduct_comm]
  refine ⟨U, ?_, fun z ↦ ?_⟩
  · ext i j
    have horth := orthonormal_iff_ite.mp b.orthonormal i j
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
  · let x : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 z
    let u : LinearMap.range pL := ⟨pL x, LinearMap.mem_range_self pL x⟩
    have hparseval := b.sum_inner_mul_inner u u
    have hsum : star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = ∑ i : Fin (M - q), ⟪u, b i⟫_ℂ * ⟪b i, u⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change star ((U *ᵥ x.ofLp) i) * (U *ᵥ x.ofLp) i = _
      rw [hinner_b i x, Complex.star_def, inner_conj_symm]
    rw [hsum, hparseval]
    change ⟪pL x, pL x⟫_ℂ = _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, hpL_apply, x]
    rw [dotProduct_comm, Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hP_idem]

private lemma map_re_dotProduct_orthProjCompl {M q : ℕ} (hqM : q < M)
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
        (fun z ↦ (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re) =
      gammaMeasure ((M - q : ℕ) : ℝ) 1 := by
  obtain ⟨U, hU, hquad⟩ := exists_isometry_orthProjCompl hqM.le hZ₀
  have hMq : 0 < Fintype.card (Fin (M - q)) := by simp; omega
  have haff : (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map (fun z ↦ U *ᵥ z + 0) =
      properComplexGaussianMeasure (0 : Fin (M - q) → ℂ) 1 := by
    simpa [hU] using map_affine_properComplexGaussianMeasure
      (0 : Fin M → ℂ) Matrix.PosDef.one.posSemidef U 0
  have hcomp : (fun z : Fin M → ℂ ↦ (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re) =
      (fun w : Fin (M - q) → ℂ ↦ (star w ⬝ᵥ w).re) ∘ (fun z ↦ U *ᵥ z + 0) := by
    funext z; simp [hquad z]
  have hmeasU : Measurable (fun z : Fin M → ℂ ↦ U *ᵥ z + 0) :=
    Measurable.of_eval fun i : Fin (M - q) ↦ by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_const.mul (measurable_pi_apply r)).add measurable_const
  rw [hcomp, ← Measure.map_map (by fun_prop) hmeasU, haff,
    map_re_dotProduct_self_properComplexGaussianMeasure_one hMq, Fintype.card_fin]

private noncomputable def mergeLastCol {M q : ℕ}
    (p : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ)) : Matrix (Fin M) (Fin (q + 1)) ℂ :=
  Matrix.of fun r k ↦ Fin.lastCases (p.2 r) (fun j ↦ p.1 r j) k

@[local fun_prop] private lemma measurable_mergeLastCol {M q : ℕ} :
    Measurable (mergeLastCol (M := M) (q := q)) :=
  Measurable.of_eval_matrix _ fun r k ↦ by
    induction k using Fin.lastCases with
    | last =>
      simp only [mergeLastCol, Matrix.of_apply, Fin.lastCases_last]
      exact (measurable_pi_apply r : Measurable fun v : Fin M → ℂ ↦ v r).comp measurable_snd
    | cast j =>
      simp only [mergeLastCol, Matrix.of_apply, Fin.lastCases_castSucc]
      exact (Matrix.measurable_apply :
        Measurable fun A : Matrix (Fin M) (Fin q) ℂ ↦ A r j).comp measurable_fst

private lemma mergeLastCol_splitLastCol {M q : ℕ} (Z : Matrix (Fin M) (Fin (q + 1)) ℂ) :
    mergeLastCol (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q)) = Z := by
  ext r k; induction k using Fin.lastCases <;> simp [mergeLastCol]

private lemma gram_mergeLastCol_mulVec_schurVec {M q : ℕ}
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) (z : Fin M → ℂ) :
    let Z := mergeLastCol (Z₀, z)
    let w : Fin (q + 1) → ℂ := Fin.lastCases 1 (- ((Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ z)))
    Z *ᵥ w = orthProjCompl Z₀ *ᵥ z ∧
      (Zᴴ * Z) *ᵥ w = fun k ↦ if k = Fin.last q then star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) else 0 := by
  intro Z w
  have hZw : Z *ᵥ w = orthProjCompl Z₀ *ᵥ z := by
    have hsplit_mul (r : Fin M) :
        (Z *ᵥ w) r = z r - (Z₀ *ᵥ ((Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ z))) r := by
      simp only [Z, w, mergeLastCol, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.of_apply, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib, mul_one]
      ring
    ext r
    rw [hsplit_mul r]
    simp [orthProjCompl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  refine ⟨hZw, ?_⟩
  ext k
  rw [← Matrix.mulVec_mulVec, hZw]
  induction k using Fin.lastCases with
  | last =>
    simp only [↓reduceIte, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Z,
      mergeLastCol, Matrix.of_apply, Fin.lastCases_last, Pi.star_apply]
  | cast j =>
    have hne : j.castSucc ≠ Fin.last q := Fin.castSucc_ne_last j
    have h (row : Fin M) : (Zᴴ : Matrix (Fin (q + 1)) (Fin M) ℂ) j.castSucc row = (Z₀ᴴ) j row := by
      simp [Z, mergeLastCol]
    have h0 : (Z₀ᴴ *ᵥ (orthProjCompl Z₀ *ᵥ z)) j = 0 := by
      rw [Matrix.mulVec_mulVec, conjTranspose_mul_orthProjCompl hZ₀, Matrix.zero_mulVec,
        Pi.zero_apply]
    simp only [hne, ↓reduceIte, Matrix.mulVec, dotProduct, h]
    exact h0

private lemma isUnit_det_and_inv_last_mergeLastCol {M q : ℕ}
    {Z₀ : Matrix (Fin M) (Fin q) ℂ} (hZ₀ : IsUnit (Z₀ᴴ * Z₀).det) {z : Fin M → ℂ}
    (hs : star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) ≠ 0) :
    let Z := mergeLastCol (Z₀, z)
    IsUnit (Zᴴ * Z).det ∧
      (Zᴴ * Z)⁻¹ (Fin.last q) (Fin.last q) = (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z))⁻¹ := by
  intro Z
  let w : Fin (q + 1) → ℂ := Fin.lastCases 1 (- ((Z₀ᴴ * Z₀)⁻¹ *ᵥ (Z₀ᴴ *ᵥ z)))
  obtain ⟨_, hWw⟩ := gram_mergeLastCol_mulVec_schurVec hZ₀ z
  change (Zᴴ * Z) *ᵥ w =
    fun k ↦ if k = Fin.last q then star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) else 0 at hWw
  have hdet : IsUnit (Zᴴ * Z).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Zᴴ * Z).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro u hu
    change (Zᴴ * Z) *ᵥ u = 0 at hu
    have hdot : star w ⬝ᵥ ((Zᴴ * Z) *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
    have hsym : star w ⬝ᵥ ((Zᴴ * Z) *ᵥ u) =
        star (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)) * u (Fin.last q) := by
      have hH : (Zᴴ * Z)ᴴ = Zᴴ * Z := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h1 : star w ⬝ᵥ ((Zᴴ * Z) *ᵥ u) = star ((Zᴴ * Z) *ᵥ w) ⬝ᵥ u := by
        rw [Matrix.dotProduct_mulVec, ← hH, ← Matrix.star_mulVec, hH]
      rw [h1, hWw]
      simp [dotProduct, apply_ite star]
    have hulast : u (Fin.last q) = 0 := by
      rcases mul_eq_zero.mp (hsym.symm.trans hdot) with h | h
      · exact False.elim (hs (star_eq_zero.mp h))
      · exact h
    let u₀ : Fin q → ℂ := fun j ↦ u j.castSucc
    have hZu : Z *ᵥ u = Z₀ *ᵥ u₀ := by
      ext r
      simp [Z, u₀, mergeLastCol, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hulast]
    have hAu₀ : (Z₀ᴴ * Z₀) *ᵥ u₀ = 0 := by
      ext j
      have hj := congrFun hu j.castSucc
      rw [← Matrix.mulVec_mulVec, hZu] at hj
      have hj' : (Z₀ᴴ *ᵥ (Z₀ *ᵥ u₀)) j = 0 := by
        simpa [Z, mergeLastCol, Matrix.mulVec, dotProduct] using hj
      rwa [Matrix.mulVec_mulVec] at hj'
    have hu₀ : u₀ = 0 := by
      calc u₀ = ((Z₀ᴴ * Z₀)⁻¹ * (Z₀ᴴ * Z₀)) *ᵥ u₀ := by
            rw [Matrix.nonsing_inv_mul _ hZ₀, Matrix.one_mulVec]
        _ = (Z₀ᴴ * Z₀)⁻¹ *ᵥ ((Z₀ᴴ * Z₀) *ᵥ u₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hAu₀, Matrix.mulVec_zero]
    ext k; induction k using Fin.lastCases with
    | last => exact hulast
    | cast j => exact congrFun hu₀ j
  refine ⟨hdet, ?_⟩
  have hinv : ((Zᴴ * Z)⁻¹ *ᵥ ((Zᴴ * Z) *ᵥ w)) (Fin.last q) = w (Fin.last q) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hlast : ((Zᴴ * Z)⁻¹ *ᵥ ((Zᴴ * Z) *ᵥ w)) (Fin.last q) =
      (Zᴴ * Z)⁻¹ (Fin.last q) (Fin.last q) * (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)) := by
    rw [hWw]
    simp [Matrix.mulVec, dotProduct]
  have hw1 : w (Fin.last q) = 1 := by simp [w]
  rw [hlast, hw1] at hinv
  exact eq_inv_of_mul_eq_one_left hinv

private lemma measurableSet_isUnit_det {K : ℕ} :
    MeasurableSet {W : Matrix (Fin K) (Fin K) ℂ | IsUnit W.det} := by
  have heq : {W : Matrix (Fin K) (Fin K) ℂ | IsUnit W.det} =
      (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W.det) ⁻¹' {0}ᶜ := by
    ext W; simp [isUnit_iff_ne_zero]
  rw [heq]
  exact continuous_id.matrix_det.measurable (measurableSet_singleton 0).compl

/-- Almost surely under `TauCeti.Probability.ginibreComplex M K` with `K ≤ M`, `(Zᴴ * Z).det`
is a unit. -/
theorem ae_isUnit_det_conjTranspose_mul_ginibreComplex {M K : ℕ} (hKM : K ≤ M) :
    ∀ᵐ Z ∂ginibreComplex M K, IsUnit (Zᴴ * Z).det := by
  have hgram : ∀ᵐ W ∂gaussianGramComplex K M, IsUnit W.det := by
    filter_upwards [ae_det_eq_zero_iff_lt_gaussianGramComplex K M] with W hW
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ absurd (hW.mp h0) (by omega)
  rw [← map_conjTranspose_mul_self_ginibreComplex M K] at hgram
  exact (ae_map_iff measurable_conjTranspose_mul.aemeasurable measurableSet_isUnit_det).mp hgram

private lemma sqrt_conjTranspose_mul_self_and_map {M K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) :
    (CFC.sqrt Sigma)ᴴ = CFC.sqrt Sigma ∧
    (CFC.sqrt Sigma)ᴴ * CFC.sqrt Sigma = Sigma ∧
    complexCentralWishartMeasure (Fin M) Sigma =
      (gaussianGramComplex K M).map (fun W ↦ (CFC.sqrt Sigma)ᴴ * W * CFC.sqrt Sigma) := by
  have hR_herm : (CFC.sqrt Sigma)ᴴ = CFC.sqrt Sigma :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sigma)).isHermitian.eq
  have hR_sq : (CFC.sqrt Sigma)ᴴ * CFC.sqrt Sigma = Sigma := by
    rw [hR_herm]; exact CFC.sqrt_mul_sqrt_self Sigma hSigma.nonneg
  refine ⟨hR_herm, hR_sq, ?_⟩
  rw [← complexCentralWishartMeasure_fin_one M K,
    map_conjTranspose_mul_mul_complexCentralWishartMeasure (Fin M)
      Matrix.PosDef.one.posSemidef (CFC.sqrt Sigma), Matrix.mul_one, hR_sq]

/-- Almost surely under `complexCentralWishartMeasure (Fin M) Sigma` with `K ≤ M` and
`Sigma.PosDef`, `W.det` is a unit. -/
theorem ae_isUnit_det_complexCentralWishartMeasure {M K : ℕ} (hKM : K ≤ M)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosDef) :
    ∀ᵐ W ∂complexCentralWishartMeasure (Fin M) Sigma, IsUnit W.det := by
  let R := CFC.sqrt Sigma
  obtain ⟨hR_herm, hR_sq, hmap⟩ := sqrt_conjTranspose_mul_self_and_map (M := M) hSigma.posSemidef
  have hR_det : IsUnit R.det := by
    have hunit : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit
    rw [← hR_sq, Matrix.det_mul] at hunit
    exact isUnit_of_mul_isUnit_right hunit
  have hR_conj_det : IsUnit (Rᴴ).det := by rw [hR_herm]; exact hR_det
  have hstd : ∀ᵐ W ∂gaussianGramComplex K M, IsUnit W.det := by
    filter_upwards [ae_det_eq_zero_iff_lt_gaussianGramComplex K M] with W hW
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ absurd (hW.mp h0) (by omega)
  rw [hmap]
  refine (ae_map_iff (measurable_conjTranspose_mul_mul R).aemeasurable
    measurableSet_isUnit_det).mpr ?_
  filter_upwards [hstd] with W hW
  rw [Matrix.det_mul, Matrix.det_mul]
  exact (hR_conj_det.mul hW).mul hR_det

private lemma integrable_and_integral_inv_last_gaussianGramComplex {M q : ℕ}
    (hqM : q + 1 < M) :
    Integrable (fun W : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ ↦ W⁻¹ (Fin.last q) (Fin.last q))
      (gaussianGramComplex (q + 1) M) ∧
    ∫ W : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ, W⁻¹ (Fin.last q) (Fin.last q)
      ∂gaussianGramComplex (q + 1) M = ((M : ℂ) - ((q + 1 : ℕ) : ℂ))⁻¹ := by
  let μ := ginibreComplex M q
  let ν := properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  let f : Matrix (Fin M) (Fin q) ℂ × (Fin M → ℂ) → ℂ :=
    fun p ↦ ((mergeLastCol p)ᴴ * mergeLastCol p)⁻¹ (Fin.last q) (Fin.last q)
  have hf_meas : Measurable f :=
    Matrix.measurable_apply.comp
      (measurable_matrix_inv.comp (measurable_conjTranspose_mul.comp measurable_mergeLastCol))
  have hqM_lt : q < M := by omega
  have hMq0 : (0 : ℝ) < ((M - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - q)
  have hMq1 : (1 : ℝ) < ((M - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < M - q)
  have hfiber : ∀ Z₀ : Matrix (Fin M) (Fin q) ℂ, IsUnit (Z₀ᴴ * Z₀).det →
      Integrable (fun z ↦ f (Z₀, z)) ν ∧
      (∫ z, ‖f (Z₀, z)‖ ∂ν = 1 / ((M - q : ℕ) - 1 : ℝ)) ∧
      (∫ z, f (Z₀, z) ∂ν = ((M : ℂ) - ((q + 1 : ℕ) : ℂ))⁻¹) := by
    intro Z₀ hZ₀
    have hmap_re := map_re_dotProduct_orthProjCompl hqM_lt hZ₀
    have hpos : ∀ᵐ x ∂gammaMeasure ((M - q : ℕ) : ℝ) 1, 0 < x :=
      ae_pos_gammaMeasure ((M - q : ℕ) : ℝ) 1
    rw [← hmap_re] at hpos
    have hae_pos : ∀ᵐ z ∂ν, 0 < (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re :=
      ae_of_ae_map (by fun_prop :
        Measurable fun z : Fin M → ℂ ↦ (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re).aemeasurable hpos
    have hae_eq : (fun z ↦ f (Z₀, z)) =ᵐ[ν]
        fun z ↦ ((((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹ : ℝ) : ℂ) := by
      filter_upwards [hae_pos] with z hz
      have hre_eq : star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) =
          ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re : ℂ) := by
        apply Complex.ext <;> simp [star_dotProduct_orthProjCompl_im]
      have hs : star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z) ≠ 0 := fun h0 ↦ by simp [h0] at hz
      change ((mergeLastCol (Z₀, z))ᴴ * mergeLastCol (Z₀, z))⁻¹ (Fin.last q) (Fin.last q) = _
      rw [(isUnit_det_and_inv_last_mergeLastCol hZ₀ hs).2, Complex.ofReal_inv]
      exact congrArg Inv.inv hre_eq
    have hae_norm : (fun z ↦ ‖f (Z₀, z)‖) =ᵐ[ν]
        fun z ↦ ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹ := by
      filter_upwards [hae_eq, hae_pos] with z hz hpos_z
      rw [hz, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos_z.le)]
    have hmap_inv : ν.map (fun z ↦ ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹) =
        inverseGammaMeasure ((M - q : ℕ) : ℝ) 1 := by
      have hc : (fun z : Fin M → ℂ ↦ ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹) =
          Inv.inv ∘ fun z ↦ (star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re := rfl
      rw [hc, ← Measure.map_map measurable_inv (by fun_prop), hmap_re,
        ← inverseGammaMeasure_of_pos hMq0 zero_lt_one]
    have hint_ig : Integrable id (inverseGammaMeasure ((M - q : ℕ) : ℝ) 1) :=
      (integrable_id_inverseGammaMeasure_iff hMq0 zero_lt_one).mpr hMq1
    rw [← hmap_inv] at hint_ig
    have hint_re : Integrable (fun z ↦ ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹) ν :=
      (integrable_map_measure aestronglyMeasurable_id
        (by fun_prop :
          Measurable fun z : Fin M → ℂ ↦
            ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹).aemeasurable).mp hint_ig
    have hint_f : Integrable (fun z ↦ f (Z₀, z)) ν :=
      hint_re.ofReal.congr hae_eq.symm
    have hint_val_re : ∫ z, ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹ ∂ν =
        1 / ((M - q : ℕ) - 1 : ℝ) := by
      have hm := integral_map
        (by fun_prop :
          Measurable fun z : Fin M → ℂ ↦
            ((star z ⬝ᵥ (orthProjCompl Z₀ *ᵥ z)).re)⁻¹).aemeasurable
        aestronglyMeasurable_id (μ := ν)
      simp only [id_eq] at hm
      rw [hmap_inv, integral_id_inverseGammaMeasure zero_lt_one hMq1] at hm
      exact hm.symm
    have hint_norm : ∫ z, ‖f (Z₀, z)‖ ∂ν = 1 / ((M - q : ℕ) - 1 : ℝ) :=
      (integral_congr_ae hae_norm).trans hint_val_re
    have hint_val_c : ∫ z, f (Z₀, z) ∂ν = ((M : ℂ) - ((q + 1 : ℕ) : ℂ))⁻¹ := by
      have hofReal := Complex.ofRealCLM.integral_comp_comm hint_re
      simp only [Complex.ofRealCLM_apply] at hofReal
      rw [integral_congr_ae hae_eq, hofReal, hint_val_re]
      have hcast : (((M - q : ℕ) - 1 : ℝ) : ℂ) = (M : ℂ) - ((q + 1 : ℕ) : ℂ) := by
        push_cast [Nat.cast_sub hqM_lt.le]; ring
      simp [one_div, hcast]
    exact ⟨hint_f, hint_norm, hint_val_c⟩
  have hae_Z₀ :=
    ae_isUnit_det_conjTranspose_mul_ginibreComplex (M := M) (K := q) hqM_lt.le
  have hint_prod : Integrable f (μ.prod ν) := by
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_Z₀] with Z₀ hZ₀; exact (hfiber Z₀ hZ₀).1
    · refine (integrable_const (1 / ((M - q : ℕ) - 1 : ℝ))).congr ?_
      filter_upwards [hae_Z₀] with Z₀ hZ₀; exact ((hfiber Z₀ hZ₀).2.1).symm
  have hint_val_prod : ∫ p, f p ∂(μ.prod ν) = ((M : ℂ) - ((q + 1 : ℕ) : ℂ))⁻¹ := by
    rw [integral_prod f hint_prod]
    have hae_int : (fun Z₀ ↦ ∫ z, f (Z₀, z) ∂ν) =ᵐ[μ]
        fun _ ↦ ((M : ℂ) - ((q + 1 : ℕ) : ℂ))⁻¹ := by
      filter_upwards [hae_Z₀] with Z₀ hZ₀; exact (hfiber Z₀ hZ₀).2.2
    rw [integral_congr_ae hae_int, integral_const]
    simp [probReal_univ]
  have hsplit : (ginibreComplex M (q + 1)).map (fun Z : Matrix (Fin M) (Fin (q + 1)) ℂ ↦
      (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q))) =
      μ.prod ν := by
    have h := map_splitLastCol_stdComplexGaussianMatrix M q
    rwa [stdComplexGaussianMatrix_def, stdComplexGaussianMatrix_def,
      complexGaussianMatrix_zero_one, complexGaussianMatrix_zero_one] at h
  have hwish : gaussianGramComplex (q + 1) M =
      (ginibreComplex M (q + 1)).map (fun Z ↦ Zᴴ * Z) :=
    (map_conjTranspose_mul_self_ginibreComplex M (q + 1)).symm
  have hmeas_split : Measurable (fun Z : Matrix (Fin M) (Fin (q + 1)) ℂ ↦
      (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q))) :=
    (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk
      (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
  let g_last : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ → ℂ :=
    fun W ↦ W⁻¹ (Fin.last q) (Fin.last q)
  have hg_meas : Measurable g_last := Matrix.measurable_apply.comp measurable_matrix_inv
  have hf_comp : (f ∘ fun Z : Matrix (Fin M) (Fin (q + 1)) ℂ ↦
      (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q))) =
      (g_last ∘ fun Z : Matrix (Fin M) (Fin (q + 1)) ℂ ↦ Zᴴ * Z) := by
    funext Z; simp [f, g_last, mergeLastCol_splitLastCol]
  rw [← hsplit] at hint_prod hint_val_prod
  have hint_Z : Integrable (g_last ∘ fun Z : Matrix (Fin M) (Fin (q + 1)) ℂ ↦ Zᴴ * Z)
      (ginibreComplex M (q + 1)) := by
    rw [← hf_comp]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hmeas_split.aemeasurable).mp
      hint_prod
  have hint_W : Integrable g_last (gaussianGramComplex (q + 1) M) := by
    rw [hwish]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      measurable_conjTranspose_mul.aemeasurable).mpr hint_Z
  refine ⟨hint_W, ?_⟩
  have hmap_W := integral_map measurable_conjTranspose_mul.aemeasurable
    hg_meas.aestronglyMeasurable (μ := ginibreComplex M (q + 1))
  have hmap_split := integral_map hmeas_split.aemeasurable hf_meas.aestronglyMeasurable
    (μ := ginibreComplex M (q + 1))
  rw [hwish]
  exact hmap_W.trans ((congrArg (fun g ↦ ∫ Z, g Z ∂ginibreComplex M (q + 1))
    hf_comp).symm.trans (hmap_split.symm.trans hint_val_prod))

private lemma unitary_conj_inv {K : ℕ} {V : Matrix (Fin K) (Fin K) ℂ}
    (hV : Vᴴ * V = 1) (W : Matrix (Fin K) (Fin K) ℂ) :
    (Vᴴ * W * V)⁻¹ = Vᴴ * W⁻¹ * V := by
  have hVi : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv hV
  have hVhi : (Vᴴ)⁻¹ = V := by
    rw [← Matrix.conjTranspose_nonsing_inv, hVi, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hVi, hVhi, Matrix.mul_assoc]

private lemma integrable_and_integral_inv_diag_gaussianGramComplex {M K : ℕ}
    (hKM : K < M) (i : Fin K) :
    Integrable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹ i i) (gaussianGramComplex K M) ∧
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W⁻¹ i i ∂gaussianGramComplex K M =
      ((M : ℂ) - (K : ℂ))⁻¹ := by
  obtain ⟨q, rfl⟩ : ∃ q, K = q + 1 := ⟨K - 1, by have := i.pos; omega⟩
  let V : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := Matrix.swap ℂ i (Fin.last q)
  have hVh : Vᴴ = V := Matrix.conjTranspose_swap i (Fin.last q)
  have hVV : Vᴴ * V = 1 := by rw [hVh]; exact Matrix.swap_mul_self i (Fin.last q)
  have hV_unit : Vᴴ ∈ Matrix.unitaryGroup (Fin (q + 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hVV
  have hV_last (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
      (Vᴴ * A * V) (Fin.last q) (Fin.last q) = A i i := by
    dsimp [V]
    rw [Matrix.conjTranspose_swap, Matrix.mul_swap_apply_right, Matrix.swap_mul_apply_right]
  let g_last : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ → ℂ :=
    fun W ↦ W⁻¹ (Fin.last q) (Fin.last q)
  have hg_meas : Measurable g_last := Matrix.measurable_apply.comp measurable_matrix_inv
  have hfun : g_last ∘ (fun W ↦ Vᴴ * W * V) = fun W ↦ W⁻¹ i i := by
    funext W
    simp [g_last, Function.comp_apply, unitary_conj_inv hVV W, hV_last]
  obtain ⟨hint_last, hval_last⟩ := integrable_and_integral_inv_last_gaussianGramComplex hKM
  change Integrable g_last (gaussianGramComplex (q + 1) M) at hint_last
  change ∫ W, g_last W ∂gaussianGramComplex (q + 1) M = _ at hval_last
  have hconj := map_unitary_conj_gaussianGramComplex (q + 1) M Vᴴ hV_unit
  simp only [Matrix.conjTranspose_conjTranspose] at hconj
  rw [← hconj] at hint_last hval_last
  have hint_i : Integrable (fun W : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ ↦ W⁻¹ i i)
      (gaussianGramComplex (q + 1) M) := by
    rw [← hfun]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable
      (measurable_conjTranspose_mul_mul V).aemeasurable).mp hint_last
  have hval_i : ∫ W : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ, W⁻¹ i i
      ∂gaussianGramComplex (q + 1) M = ((M : ℂ) - ((q + 1 : ℕ) : ℂ))⁻¹ := by
    have hmap := integral_map (measurable_conjTranspose_mul_mul V).aemeasurable
      hg_meas.aestronglyMeasurable (μ := gaussianGramComplex (q + 1) M)
    exact (congrArg (fun g ↦ ∫ W, g W ∂gaussianGramComplex (q + 1) M) hfun).symm.trans
      (hmap.symm.trans hval_last)
  exact ⟨hint_i, hval_i⟩

/-- For `K < M`, `W ↦ W⁻¹` is integrable under `TauCeti.Probability.gaussianGramComplex K M`. -/
theorem integrable_inv_gaussianGramComplex {M K : ℕ} (hKM : K < M) :
    Integrable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹) (gaussianGramComplex K M) := by
  refine integrable_matrix_of_apply _ fun i j ↦ ?_
  have hwish : gaussianGramComplex K M = (ginibreComplex M K).map (fun Z ↦ Zᴴ * Z) :=
    (map_conjTranspose_mul_self_ginibreComplex M K).symm
  have hdiag (k : Fin K) : Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ (Zᴴ * Z)⁻¹ k k)
      (ginibreComplex M K) := by
    have hk := (integrable_and_integral_inv_diag_gaussianGramComplex hKM k).1
    rw [hwish] at hk
    exact (integrable_map_measure
      (Matrix.measurable_apply.comp measurable_matrix_inv).aestronglyMeasurable
      measurable_conjTranspose_mul.aemeasurable).mp hk
  have hij_Z : Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ (Zᴴ * Z)⁻¹ i j)
      (ginibreComplex M K) := by
    refine Integrable.mono' ((hdiag i).norm.add (hdiag j).norm)
      (Matrix.measurable_apply.comp
        (measurable_matrix_inv.comp measurable_conjTranspose_mul)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z ↦ ?_)
    have hB : ((Zᴴ * Z)⁻¹).PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self Z).inv
    have hcs := hB.normSq_le i j
    have hii : 0 ≤ (((Zᴴ * Z)⁻¹ i i).re : ℝ) := (RCLike.nonneg_iff.mp hB.diag_nonneg).1
    have hjj : 0 ≤ (((Zᴴ * Z)⁻¹ j j).re : ℝ) := (RCLike.nonneg_iff.mp hB.diag_nonneg).1
    have hre_le_i : ((Zᴴ * Z)⁻¹ i i).re ≤ ‖(Zᴴ * Z)⁻¹ i i‖ := Complex.re_le_norm _
    have hre_le_j : ((Zᴴ * Z)⁻¹ j j).re ≤ ‖(Zᴴ * Z)⁻¹ j j‖ := Complex.re_le_norm _
    have hsq : ‖(Zᴴ * Z)⁻¹ i j‖ ^ 2 ≤ (‖(Zᴴ * Z)⁻¹ i i‖ + ‖(Zᴴ * Z)⁻¹ j j‖) ^ 2 := by
      change Complex.normSq ((Zᴴ * Z)⁻¹ i j) ≤ ((Zᴴ * Z)⁻¹ i i).re * ((Zᴴ * Z)⁻¹ j j).re at hcs
      rw [← Complex.sq_norm] at hcs
      nlinarith [sq_nonneg ‖(Zᴴ * Z)⁻¹ i i‖, sq_nonneg ‖(Zᴴ * Z)⁻¹ j j‖]
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  rw [hwish]
  exact (integrable_map_measure
    (Matrix.measurable_apply.comp measurable_matrix_inv).aestronglyMeasurable
    measurable_conjTranspose_mul.aemeasurable).mpr hij_Z

/-- Inverse first moment of `TauCeti.Probability.gaussianGramComplex K M` for `K < M`:
`∫ W, W⁻¹ = ((M : ℂ) - K)⁻¹ • 1`. -/
theorem integral_inv_gaussianGramComplex {M K : ℕ} (hKM : K < M) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W⁻¹ ∂gaussianGramComplex K M =
      ((M : ℂ) - (K : ℂ))⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  have hint := integrable_inv_gaussianGramComplex hKM
  refine integral_matrix_eq _ _ (fun i j ↦ (matrixEntryCLM i j).integrable_comp hint)
    fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact (integrable_and_integral_inv_diag_gaussianGramComplex hKM i).2
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    let d : Fin K → ℂ := fun k ↦ if k = i then -1 else 1
    let V : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal d
    have hVh : Vᴴ = V := by
      dsimp [V]
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext k; by_cases hki : k = i <;> simp [d, hki]
    have hVV : Vᴴ * V = 1 := by
      rw [hVh, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext k; by_cases hki : k = i <;> simp [d, hki]
    have hV_unit : Vᴴ ∈ Matrix.unitaryGroup (Fin K) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact hVV
    let g_ij : Matrix (Fin K) (Fin K) ℂ → ℂ := fun W ↦ W⁻¹ i j
    have hg_meas : Measurable g_ij := Matrix.measurable_apply.comp measurable_matrix_inv
    have hmap := integral_map (measurable_conjTranspose_mul_mul V).aemeasurable
      hg_meas.aestronglyMeasurable
      (μ := gaussianGramComplex K M)
    have hconj := map_unitary_conj_gaussianGramComplex K M Vᴴ hV_unit
    simp only [Matrix.conjTranspose_conjTranspose] at hconj
    rw [hconj] at hmap
    have hneg : (fun W : Matrix (Fin K) (Fin K) ℂ ↦ (Vᴴ * W * V)⁻¹ i j) =
        fun W ↦ -(W⁻¹ i j) := by
      funext W
      rw [unitary_conj_inv hVV W, hVh]
      simp [V, d, Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm hij]
    change ∫ W, g_ij W ∂gaussianGramComplex K M =
      ∫ W, (Vᴴ * W * V)⁻¹ i j ∂gaussianGramComplex K M at hmap
    rw [hneg, integral_neg] at hmap
    exact CharZero.eq_neg_self_iff.mp hmap

/-- For `K < M` and `Sigma.PosDef`, `W ↦ W⁻¹` is integrable under
`complexCentralWishartMeasure (Fin M) Sigma`. -/
theorem integrable_inv_complexCentralWishartMeasure {M K : ℕ} (hKM : K < M)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosDef) :
    Integrable (fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹)
      (complexCentralWishartMeasure (Fin M) Sigma) := by
  let R := CFC.sqrt Sigma
  obtain ⟨_, _, hmap⟩ := sqrt_conjTranspose_mul_self_and_map (M := M) hSigma.posSemidef
  rw [hmap, integrable_map_measure measurable_matrix_inv.aestronglyMeasurable
    (measurable_conjTranspose_mul_mul R).aemeasurable]
  let L : Matrix (Fin K) (Fin K) ℂ →L[ℂ] Matrix (Fin K) (Fin K) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ R⁻¹ * A * (Rᴴ)⁻¹
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by simp }
  have hcomp : ((fun W : Matrix (Fin K) (Fin K) ℂ ↦ W⁻¹) ∘ fun W ↦ Rᴴ * W * R) =
      L ∘ fun W ↦ W⁻¹ := by
    funext W; simp [L, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [hcomp]
  exact L.integrable_comp (integrable_inv_gaussianGramComplex hKM)

/-- Inverse first moment of `complexCentralWishartMeasure (Fin M) Sigma` for `K < M` and
`Sigma.PosDef`: `∫ W, W⁻¹ = ((M : ℂ) - K)⁻¹ • Sigma⁻¹`. -/
theorem integral_inv_complexCentralWishartMeasure {M K : ℕ} (hKM : K < M)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosDef) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W⁻¹ ∂complexCentralWishartMeasure (Fin M) Sigma =
      ((M : ℂ) - (K : ℂ))⁻¹ • Sigma⁻¹ := by
  let R := CFC.sqrt Sigma
  obtain ⟨_, hR_sq, hmap⟩ := sqrt_conjTranspose_mul_self_and_map (M := M) hSigma.posSemidef
  let L : Matrix (Fin K) (Fin K) ℂ →L[ℂ] Matrix (Fin K) (Fin K) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ R⁻¹ * A * (Rᴴ)⁻¹
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by simp }
  have hcomp : (fun W : Matrix (Fin K) (Fin K) ℂ ↦ (Rᴴ * W * R)⁻¹) =
      fun W ↦ L W⁻¹ := by
    funext W; simp [L, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [hmap, integral_map (measurable_conjTranspose_mul_mul R).aemeasurable
    measurable_matrix_inv.aestronglyMeasurable, hcomp,
    L.integral_comp_comm (integrable_inv_gaussianGramComplex hKM),
    integral_inv_gaussianGramComplex hKM, map_smul]
  have hL1 : L 1 = Sigma⁻¹ := by
    change R⁻¹ * 1 * (Rᴴ)⁻¹ = Sigma⁻¹
    rw [Matrix.mul_one, ← Matrix.mul_inv_rev, hR_sq]
  rw [hL1]

/-- Entrywise inverse first moment of `complexCentralWishartMeasure (Fin M) Sigma` for `K < M` and
`Sigma.PosDef`: `∫ W, W⁻¹ i j = ((M : ℂ) - K)⁻¹ * Sigma⁻¹ i j`. -/
theorem integral_inv_apply_complexCentralWishartMeasure {M K : ℕ} (hKM : K < M)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosDef) (i j : Fin K) :
    ∫ W : Matrix (Fin K) (Fin K) ℂ, W⁻¹ i j ∂complexCentralWishartMeasure (Fin M) Sigma =
      ((M : ℂ) - (K : ℂ))⁻¹ * Sigma⁻¹ i j := by
  have h := (matrixEntryCLM i j).integral_comp_comm
    (integrable_inv_complexCentralWishartMeasure hKM hSigma)
  rw [integral_inv_complexCentralWishartMeasure hKM hSigma] at h
  exact h

/-- Concrete `M = 3, K = 2` non-vacuity witness for the first moment and inverse first moment of
`complexCentralWishartMeasure (Fin 3) Sigma`. -/
theorem exists_complexCentralWishart_inv_moment_witness :
    ∃ (Sigma : Matrix (Fin 2) (Fin 2) ℂ),
      Sigma.PosDef ∧
      (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W ∂complexCentralWishartMeasure (Fin 3) Sigma) =
        (3 : ℂ) • Sigma ∧
      (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W⁻¹ ∂complexCentralWishartMeasure (Fin 3) Sigma) =
        Sigma⁻¹ := by
  refine ⟨1, Matrix.PosDef.one, ?_, ?_⟩
  · simpa using integral_id_complexCentralWishartMeasure (Fin 3)
      (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef).posSemidef
  · rw [integral_inv_complexCentralWishartMeasure (M := 3) (K := 2) (by decide)
      Matrix.PosDef.one]
    norm_num

end ProbabilityTheory
