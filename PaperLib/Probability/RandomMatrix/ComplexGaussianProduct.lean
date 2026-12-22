/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Gaussian.ComplexCalculus
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Product Complex Gaussian Matrix Ensembles: Integration by Parts and Poincaré Inequalities

This module develops the product ensemble `ProbabilityTheory.complexGaussianMatrixPi` of
independent centered isotropic proper complex Gaussian random matrices
`X_k ~ CN(0, I_{L_k} ⊗ v_k I_{M_k})` over an arbitrary finite index type `κ`, together with its
continuous entrywise vectorization equivalence `ProbabilityTheory.piMatrixEquiv` under the `ℓ²`
operator norm, Wirtinger integration by parts, and Wirtinger `L²` Poincaré inequalities.

## Main declarations (in `ProbabilityTheory`)

* `complexGaussianMatrixPi`, `stdComplexGaussianMatrixPi`: independent product complex Gaussian
  matrix ensembles and standard product ensemble.
* `piMatrixEquiv`: continuous `ℂ`-linear equivalence flattening `(∀ k, Matrix (Fin (L k))
  (Fin (M k)) ℂ)` to `(Σ k, Fin (L k) × Fin (M k)) → ℂ`.
* `map_piMatrixEquiv_complexGaussianMatrixPi`: pushforward identification with the diagonal proper
  complex Gaussian law `properComplexGaussianMeasure 0 (Matrix.diagonal fun p ↦ v p.1)`.
* `memLp_apply_complexGaussianMatrixPi`: `Lᵖ` integrability of all matrix entries for `p ≠ ∞`.
* `integral_mul_eq_smul_integral_conjWirtingerDeriv_complexGaussianMatrixPi`,
  `integral_star_mul_eq_smul_integral_wirtingerDeriv_complexGaussianMatrixPi`,
  `integral_mul_eq_mul_integral_conjWirtingerDeriv_complexGaussianMatrixPi`,
  `integral_star_mul_eq_mul_integral_wirtingerDeriv_complexGaussianMatrixPi`: complex Gaussian
  integration by parts along single-entry perturbations `Pi.single k (Matrix.single i j 1)`.
* `integral_norm_sub_integral_sq_le_complexGaussianMatrixPi`,
  `variance_le_complexGaussianMatrixPi`: Wirtinger `L²` Poincaré inequalities for complex- and
  real-valued `C¹` functions of independent complex Gaussian matrices.

## References

* Hongru Li, Zeyan Zhuang, Zixin Wang, Hengtao He, Shenghui Song, et al., *Task-Oriented
  Precoding for Edge Inference over Large-Scale MIMO Systems*, arXiv:2607.17877 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Product Complex Gaussian Matrix Ensembles -/

/-- Product probability measure of independent centered isotropic proper complex Gaussian random
matrices `X k ~ CN(0, I_{L k} ⊗ v k • I_{M k})` indexed by `k : κ`. -/
def complexGaussianMatrixPi {κ : Type*} [Fintype κ] (L M : κ → ℕ) (v : κ → ℝ≥0) :
    Measure (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) :=
  Measure.pi fun k ↦ complexGaussianMatrix (L k) (M k) 0 (((v k : ℝ) : ℂ) • 1)

/-- Definitional unfolding of `ProbabilityTheory.complexGaussianMatrixPi`. -/
theorem complexGaussianMatrixPi_def {κ : Type*} [Fintype κ] (L M : κ → ℕ) (v : κ → ℝ≥0) :
    complexGaussianMatrixPi L M v =
      Measure.pi fun k ↦ complexGaussianMatrix (L k) (M k) 0 (((v k : ℝ) : ℂ) • 1) := by
  rfl

/-- Every product complex Gaussian matrix ensemble is a probability measure. -/
instance isProbabilityMeasure_complexGaussianMatrixPi {κ : Type*} [Fintype κ] (L M : κ → ℕ)
    (v : κ → ℝ≥0) : IsProbabilityMeasure (complexGaussianMatrixPi L M v) := by
  rw [complexGaussianMatrixPi_def]
  infer_instance

/-- Product probability measure of independent standard complex Gaussian random matrices
`X k ~ CN(0, I_{L k} ⊗ I_{M k})` indexed by `k : κ`. -/
def stdComplexGaussianMatrixPi {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    Measure (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) :=
  complexGaussianMatrixPi L M 1

/-- Definitional unfolding of `ProbabilityTheory.stdComplexGaussianMatrixPi`. -/
theorem stdComplexGaussianMatrixPi_def {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    stdComplexGaussianMatrixPi L M = complexGaussianMatrixPi L M 1 := by
  rfl

/-- Characterization of `stdComplexGaussianMatrixPi` as a product of `stdComplexGaussianMatrix`. -/
theorem stdComplexGaussianMatrixPi_eq_pi {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    stdComplexGaussianMatrixPi L M =
      Measure.pi fun k ↦ stdComplexGaussianMatrix (L k) (M k) := by
  simp [stdComplexGaussianMatrixPi_def, complexGaussianMatrixPi_def, stdComplexGaussianMatrix_def]

/-- Every standard product complex Gaussian matrix ensemble is a probability measure. -/
instance isProbabilityMeasure_stdComplexGaussianMatrixPi {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    IsProbabilityMeasure (stdComplexGaussianMatrixPi L M) :=
  isProbabilityMeasure_complexGaussianMatrixPi L M 1

/-! ### 2. Continuous Entrywise Equivalence and Proper Complex Gaussian Law -/

open scoped Matrix.Norms.L2Operator

private def piMatrixLinearEquiv {κ : Type*} (L M : κ → ℕ) :
    (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) ≃ₗ[ℂ]
      ((Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) where
  toFun X p := X p.1 p.2.1 p.2.2
  invFun z k := Matrix.of fun i j ↦ z ⟨k, i, j⟩
  left_inv X := by ext k i j; rfl
  right_inv z := by ext ⟨k, i, j⟩; rfl
  map_add' _ _ := by ext ⟨k, i, j⟩; rfl
  map_smul' _ _ := by ext ⟨k, i, j⟩; rfl

private lemma matrix_eq_sum_single_pi {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    A = ∑ i : m, ∑ j : n, (A i j) • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq']

private def piMatrixFwdCLM {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) →L[ℂ]
      ((Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) :=
  (piMatrixLinearEquiv L M : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) →ₗ[ℂ] _).mkContinuous
    1 fun X ↦ by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr fun ⟨k, i, j⟩ ↦ ?_
    exact (Matrix.norm_apply_le_l2_opNorm (X k) i j).trans (norm_le_pi_norm X k)

private lemma l2_opNorm_matrix_single_one_le {l m : ℕ} (i : Fin l) (j : Fin m) :
    ‖(Matrix.single i j (1 : ℂ) : Matrix (Fin l) (Fin m) ℂ)‖ ≤ 1 := by
  classical
  have hsq : (Matrix.single i j (1 : ℂ) : Matrix (Fin l) (Fin m) ℂ)ᴴ *
      (Matrix.single i j (1 : ℂ) : Matrix (Fin l) (Fin m) ℂ) =
      Matrix.diagonal (Pi.single j (1 : ℂ)) := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases ha : a = j <;> by_cases hb : b = j
      · subst ha; subst hb; simp
      · subst ha; simp [Matrix.conjTranspose_apply, Ne.symm hb]
      · subst hb; simp [Matrix.conjTranspose_apply, ha, Ne.symm ha]
      · by_cases hab : a = b
        · subst hab; simp [Matrix.conjTranspose_apply, Ne.symm ha]
        · simp [Matrix.conjTranspose_apply, Ne.symm ha, hab]
    · intro x _ hx; simp [Matrix.conjTranspose_apply, hx.symm]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hdiag : ‖(Pi.single j (1 : ℂ) : Fin m → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ by
      by_cases ha : a = j
      · subst ha; simp
      · simp [ha]
  have hnorm : ‖(Matrix.single i j (1 : ℂ) : Matrix (Fin l) (Fin m) ℂ)‖ ^ 2 ≤ 1 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hsq, Matrix.l2_opNorm_diagonal]
    exact hdiag
  nlinarith [norm_nonneg (Matrix.single i j (1 : ℂ) : Matrix (Fin l) (Fin m) ℂ)]

private def piMatrixInvBound {κ : Type*} [Fintype κ] (L M : κ → ℕ) : ℝ :=
  ∑ k : κ, (L k : ℝ) * (M k : ℝ)

private lemma piMatrixInvBound_nonneg {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    0 ≤ piMatrixInvBound L M :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma norm_piMatrixLinearEquiv_symm_le {κ : Type*} [Fintype κ] (L M : κ → ℕ)
    (z : (Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) :
    ‖(piMatrixLinearEquiv L M).symm.toLinearMap z‖ ≤ piMatrixInvBound L M * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (piMatrixInvBound_nonneg L M)
    (norm_nonneg z))).mpr fun k ↦ ?_
  classical
  have hsum : ((piMatrixLinearEquiv L M).symm.toLinearMap z k) =
      ∑ i : Fin (L k), ∑ j : Fin (M k), z ⟨k, (i, j)⟩ • Matrix.single i j (1 : ℂ) := by
    simpa [piMatrixLinearEquiv] using matrix_eq_sum_single_pi
      (Matrix.of fun (i : Fin (L k)) (j : Fin (M k)) ↦ z ⟨k, (i, j)⟩)
  rw [hsum]
  calc ‖∑ i : Fin (L k), ∑ j : Fin (M k), z ⟨k, (i, j)⟩ • Matrix.single i j (1 : ℂ)‖
      ≤ ∑ i : Fin (L k), ‖∑ j : Fin (M k), z ⟨k, (i, j)⟩ • Matrix.single i j (1 : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin (L k), ∑ j : Fin (M k), ‖z ⟨k, (i, j)⟩ • Matrix.single i j (1 : ℂ)‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i : Fin (L k), ∑ j : Fin (M k),
          ‖z ⟨k, (i, j)⟩‖ *
            ‖(Matrix.single i j (1 : ℂ) : Matrix (Fin (L k)) (Fin (M k)) ℂ)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
    _ ≤ ∑ _i : Fin (L k), ∑ _j : Fin (M k), ‖z‖ * (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul (norm_le_pi_norm z ⟨k, (i, j)⟩) (l2_opNorm_matrix_single_one_le i j)
            (norm_nonneg _) (norm_nonneg z)
    _ = ((L k : ℝ) * (M k : ℝ)) * ‖z‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ piMatrixInvBound L M * ‖z‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun k' _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Finset.mem_univ k))
          (norm_nonneg z)

private def piMatrixInvCLM {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    ((Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) →L[ℂ]
      (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) :=
  (piMatrixLinearEquiv L M).symm.toLinearMap.mkContinuous
    (piMatrixInvBound L M) (norm_piMatrixLinearEquiv_symm_le L M)

/-- Continuous `ℂ`-linear equivalence flattening a finite family of complex matrices into its
coordinate vector under the `ℓ²` operator norm. -/
def piMatrixEquiv {κ : Type*} [Fintype κ] (L M : κ → ℕ) :
    (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) ≃L[ℂ]
      ((Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) where
  toLinearEquiv := piMatrixLinearEquiv L M
  continuous_toFun := (piMatrixFwdCLM L M).continuous
  continuous_invFun := (piMatrixInvCLM L M).continuous

/-- Coordinatewise evaluation of `ProbabilityTheory.piMatrixEquiv`. -/
@[simp]
theorem piMatrixEquiv_apply {κ : Type*} [Fintype κ] (L M : κ → ℕ)
    (X : ∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) (p : Σ k : κ, Fin (L k) × Fin (M k)) :
    piMatrixEquiv L M X p = X p.1 p.2.1 p.2.2 := by
  rfl

/-- Entrywise evaluation of `(ProbabilityTheory.piMatrixEquiv L M).symm`. -/
@[simp]
theorem piMatrixEquiv_symm_apply {κ : Type*} [Fintype κ] (L M : κ → ℕ)
    (z : (Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) (k : κ) (i : Fin (L k)) (j : Fin (M k)) :
    (piMatrixEquiv L M).symm z k i j = z ⟨k, i, j⟩ := by
  rfl

/-- Inverse image of a standard basis vector under `ProbabilityTheory.piMatrixEquiv`. -/
@[simp]
theorem piMatrixEquiv_symm_single {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ)
    (k : κ) (i : Fin (L k)) (j : Fin (M k)) :
    (piMatrixEquiv L M).symm (Pi.single ⟨k, i, j⟩ 1) = Pi.single k (Matrix.single i j 1) := by
  ext k' i' j'
  by_cases hk : k' = k
  · subst hk
    simp [Pi.single_apply, Matrix.single_apply, eq_comm]
  · simp [hk]

private lemma map_star_properComplexGaussianMeasure_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (v : ℝ≥0) :
    (properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1)).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) := by
  let μ₀ : Measure (ι ⊕ ι → ℝ) := Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1
  let φ : (ι ⊕ ι → ℝ) → (ι → ℂ) :=
    fun x ↦ (complexToRealPi ι).symm (Real.sqrt ((v : ℝ) / 2) • x)
  let flip : (ι ⊕ ι → ℝ) → (ι ⊕ ι → ℝ) :=
    fun x a ↦ Sum.elim (fun _ t ↦ t) (fun _ t ↦ -t) a (x a)
  have hmap : properComplexGaussianMeasure (0 : ι → ℂ) (((v : ℝ) : ℂ) • 1) = μ₀.map φ :=
    properComplexGaussianMeasure_zero_smul_one_eq_map_pi v
  have hflip_law : μ₀.map flip = μ₀ := by
    dsimp [μ₀, flip]
    rw [Measure.pi_map_pi fun a ↦ by
      rcases a with i | i
      · exact measurable_id.aemeasurable
      · exact measurable_neg.aemeasurable]
    refine congrArg Measure.pi (funext fun a ↦ ?_)
    rcases a with i | i
    · exact Measure.map_id
    · simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hcomp : (fun z : ι → ℂ ↦ star z) ∘ φ = φ ∘ flip := by
    funext x
    ext i
    simp [φ, flip, complexToRealPi_symm_apply]
  have hstar_meas : Measurable (fun z : ι → ℂ ↦ star z) :=
    measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  have hφ_meas : Measurable φ :=
    (complexToRealPi ι).symm.continuous.measurable.comp
      (measurable_id.const_smul (Real.sqrt ((v : ℝ) / 2)))
  have hflip_meas : Measurable flip :=
    measurable_pi_iff.mpr fun a ↦ by
      rcases a with i | i
      · exact measurable_pi_apply _
      · exact (measurable_pi_apply _).neg
  rw [hmap, Measure.map_map hstar_meas hφ_meas, hcomp,
    ← Measure.map_map hφ_meas hflip_meas, hflip_law]

private lemma map_eval_complexGaussianMatrix (M K : ℕ) (v : ℝ≥0) :
    (complexGaussianMatrix M K 0 (((v : ℝ) : ℂ) • 1)).map
      (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun p : Fin M × Fin K ↦ X p.1 p.2) =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ) (((v : ℝ) : ℂ) • 1) := by
  have hSigma : (((v : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef := by
    rw [Complex.coe_smul]
    exact Matrix.PosDef.one.posSemidef.smul v.coe_nonneg
  have hkron :
      (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ (((v : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
        ((v : ℝ) : ℂ) • (1 : Matrix (Fin M × Fin K) (Fin M × Fin K) ℂ) := by
    ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    by_cases hr : r₁ = r₂ <;> by_cases hc : c₁ = c₂ <;>
      simp [Matrix.kroneckerMap_apply, hr, hc]
  have hvec := map_vec_conjTranspose_complexGaussianMatrix M K 0 hSigma
  rw [Matrix.conjTranspose_zero, Matrix.vec_zero, hkron] at hvec
  have hcomp :
      (fun X : Matrix (Fin M) (Fin K) ℂ ↦ fun p : Fin M × Fin K ↦ X p.1 p.2) =
        (fun z : Fin M × Fin K → ℂ ↦ star z) ∘
          fun X : Matrix (Fin M) (Fin K) ℂ ↦ Matrix.vec (Xᴴ) := by
    funext X ⟨r, c⟩
    simp
  have hstar_meas : Measurable (fun z : Fin M × Fin K → ℂ ↦ star z) :=
    measurable_pi_iff.mpr fun p ↦ continuous_star.measurable.comp (measurable_pi_apply p)
  have hvec_meas : Measurable (fun X : Matrix (Fin M) (Fin K) ℂ ↦ Matrix.vec (Xᴴ)) :=
    Measurable.of_eval fun ⟨_, _⟩ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  rw [hcomp, ← Measure.map_map hstar_meas hvec_meas, hvec,
    map_star_properComplexGaussianMeasure_smul_one v]

/-- Pushing `complexGaussianMatrixPi L M v` forward by `piMatrixEquiv L M` yields the centered
diagonal proper complex Gaussian vector law `CN(0, diag(v))` on `Σ k, Fin (L k) × Fin (M k)`. -/
theorem map_piMatrixEquiv_complexGaussianMatrixPi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ) (v : κ → ℝ≥0) :
    (complexGaussianMatrixPi L M v).map (piMatrixEquiv L M) =
      properComplexGaussianMeasure (0 : (Σ k : κ, Fin (L k) × Fin (M k)) → ℂ)
        (Matrix.diagonal fun p ↦ ((v p.1 : ℝ) : ℂ)) := by
  let P (k : κ) := Fin (L k) × Fin (M k)
  let idx := Σ k : κ, P k
  let evalMat : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → (∀ k : κ, P k → ℂ) :=
    fun X k p ↦ X k p.1 p.2
  let curryPi : (∀ k : κ, P k → ℂ) → (idx → ℂ) := fun y p ↦ y p.1 p.2
  have heval_meas : Measurable evalMat :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun p ↦
      (Matrix.measurable_apply (i := p.1) (j := p.2)).comp (measurable_pi_apply k)
  have hcurry_meas : Measurable curryPi :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hcomp_equiv : (piMatrixEquiv L M : (∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) → idx → ℂ) =
      curryPi ∘ evalMat := by
    funext X ⟨k, p⟩; rfl
  let toBlock (k : κ) : (P k ⊕ P k → ℝ) → (P k → ℂ) :=
    fun x ↦ (complexToRealPi (P k)).symm (Real.sqrt ((v k : ℝ) / 2) • x)
  have htoBlock_meas : ∀ k, Measurable (toBlock k) := fun k ↦
    (complexToRealPi (P k)).symm.continuous.measurable.comp
      (measurable_id.const_smul (Real.sqrt ((v k : ℝ) / 2)))
  have hstep1 : (complexGaussianMatrixPi L M v).map evalMat =
      Measure.pi fun k ↦ properComplexGaussianMeasure (0 : P k → ℂ) (((v k : ℝ) : ℂ) • 1) := by
    rw [complexGaussianMatrixPi_def, Measure.pi_map_pi (fun k ↦
      (measurable_pi_iff.mpr fun p ↦ Matrix.measurable_apply).aemeasurable)]
    exact congrArg Measure.pi (funext fun k ↦ map_eval_complexGaussianMatrix (L k) (M k) (v k))
  have hstep2 :
      (Measure.pi fun k ↦ properComplexGaussianMeasure (0 : P k → ℂ) (((v k : ℝ) : ℂ) • 1)) =
        (Measure.pi fun k ↦ Measure.pi fun _ : P k ⊕ P k ↦ gaussianReal 0 1).map
          (fun x k ↦ toBlock k (x k)) := by
    rw [Measure.pi_map_pi (fun k ↦ (htoBlock_meas k).aemeasurable)]
    exact congrArg Measure.pi (funext fun k ↦ properComplexGaussianMeasure_zero_smul_one_eq_map_pi
      (v k))
  let splitEquiv : (idx ⊕ idx) ≃ (Σ k : κ, P k ⊕ P k) :=
    { toFun := Sum.elim (fun ⟨k, p⟩ ↦ ⟨k, Sum.inl p⟩) (fun ⟨k, p⟩ ↦ ⟨k, Sum.inr p⟩)
      invFun := fun ⟨k, a⟩ ↦ Sum.casesOn a (fun p ↦ Sum.inl ⟨k, p⟩) (fun p ↦ Sum.inr ⟨k, p⟩)
      left_inv := fun a ↦ by rcases a with ⟨k, p⟩ | ⟨k, p⟩ <;> rfl
      right_inv := fun ⟨k, a⟩ ↦ by rcases a with p | p <;> rfl }
  let flattenReal : (∀ k : κ, P k ⊕ P k → ℝ) → (idx ⊕ idx → ℝ) :=
    fun x a ↦ x (splitEquiv a).1 (splitEquiv a).2
  have hflat_meas : Measurable flattenReal :=
    measurable_pi_iff.mpr fun a ↦
      (measurable_pi_apply (splitEquiv a).2).comp (measurable_pi_apply (splitEquiv a).1)
  have hflat_law :
      (Measure.pi fun k ↦ Measure.pi fun _ : P k ⊕ P k ↦ gaussianReal 0 1).map flattenReal =
        Measure.pi fun _ : idx ⊕ idx ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : flattenReal ⁻¹' Set.univ.pi s =
        Set.univ.pi fun k ↦ Set.univ.pi fun b ↦ s (splitEquiv.symm ⟨k, b⟩) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, flattenReal]
      constructor
      · intro hx k b
        have hmem := hx (splitEquiv.symm ⟨k, b⟩)
        have hsymm : splitEquiv (splitEquiv.symm ⟨k, b⟩) = ⟨k, b⟩ := splitEquiv.right_inv ⟨k, b⟩
        rw [hsymm] at hmem
        exact hmem
      · intro hx a
        have ha : splitEquiv.symm (splitEquiv a) = a := splitEquiv.left_inv a
        simpa [ha] using hx (splitEquiv a).1 (splitEquiv a).2
    rw [Measure.map_apply hflat_meas (.univ_pi hs), hpre, Measure.pi_pi]
    have hinner : (∏ k : κ, (Measure.pi fun _ : P k ⊕ P k ↦ gaussianReal 0 1)
          (Set.univ.pi fun b ↦ s (splitEquiv.symm ⟨k, b⟩))) =
        ∏ k : κ, ∏ b : P k ⊕ P k, gaussianReal 0 1 (s (splitEquiv.symm ⟨k, b⟩)) :=
      Finset.prod_congr rfl fun k _ ↦ Measure.pi_pi _ _
    rw [hinner, ← Fintype.prod_sigma (f := fun p : Σ k : κ, P k ⊕ P k ↦
      gaussianReal 0 1 (s (splitEquiv.symm p)))]
    exact Fintype.prod_equiv splitEquiv.symm
      (fun p : Σ k : κ, P k ⊕ P k ↦ gaussianReal 0 1 (s (splitEquiv.symm p)))
      (fun i : idx ⊕ idx ↦ gaussianReal 0 1 (s i)) fun _ ↦ rfl
  let toComplexAll : (idx ⊕ idx → ℝ) → (idx → ℂ) :=
    fun y ↦ (complexToRealPi idx).symm
      (fun a ↦ Real.sqrt ((v (Sum.elim id id a).1 : ℝ) / 2) * y a)
  have htoComplex_meas : Measurable toComplexAll := by
    refine (complexToRealPi idx).symm.continuous.measurable.comp ?_
    exact measurable_pi_iff.mpr fun a ↦ measurable_const.mul (measurable_pi_apply a)
  have hcomp_real :
      (curryPi ∘ fun (x : ∀ k : κ, P k ⊕ P k → ℝ) k ↦ toBlock k (x k)) =
        toComplexAll ∘ flattenReal := by
    funext x ⟨k, p⟩
    simp [curryPi, toBlock, toComplexAll, flattenReal, splitEquiv, complexToRealPi_symm_apply]
    ring
  have hmapBlock_meas : Measurable (fun (x : ∀ k : κ, P k ⊕ P k → ℝ) k ↦ toBlock k (x k)) :=
    measurable_pi_iff.mpr fun k ↦ (htoBlock_meas k).comp (measurable_pi_apply k)
  rw [hcomp_equiv, ← Measure.map_map hcurry_meas heval_meas, hstep1, hstep2,
    Measure.map_map hcurry_meas hmapBlock_meas,
    hcomp_real, ← Measure.map_map htoComplex_meas hflat_meas, hflat_law]
  exact (properComplexGaussianMeasure_zero_diagonal_eq_map_pi fun p : idx ↦ v p.1).symm

/-- Every matrix entry `X ↦ X k i j` belongs to `Lᵖ` for all `p ≠ ∞` under
`complexGaussianMatrixPi L M v`. -/
theorem memLp_apply_complexGaussianMatrixPi {κ : Type*} [Fintype κ]
    (L M : κ → ℕ) (v : κ → ℝ≥0) (k : κ) (i : Fin (L k)) (j : Fin (M k))
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k i j) p
      (complexGaussianMatrixPi L M v) := by
  classical
  let idx := Σ k' : κ, Fin (L k') × Fin (M k')
  have hbase : MemLp (fun z : idx → ℂ ↦ z ⟨k, (i, j)⟩) p
      (properComplexGaussianMeasure (0 : idx → ℂ)
        (Matrix.diagonal fun q : idx ↦ ((v q.1 : ℝ) : ℂ))) :=
    memLp_apply_properComplexGaussianMeasure 0 _ (⟨k, (i, j)⟩ : idx) p hp
  rw [← map_piMatrixEquiv_complexGaussianMatrixPi L M v] at hbase
  have hpull : MemLp ((fun z : idx → ℂ ↦ z ⟨k, (i, j)⟩) ∘ piMatrixEquiv L M) p
      (complexGaussianMatrixPi L M v) :=
    (memLp_map_measure_iff hbase.aestronglyMeasurable
      (piMatrixEquiv L M).continuous.measurable.aemeasurable).mp hbase
  exact hpull

/-- Every matrix entry `X ↦ X k i j` is integrable under `complexGaussianMatrixPi L M v`. -/
theorem integrable_apply_complexGaussianMatrixPi {κ : Type*} [Fintype κ]
    (L M : κ → ℕ) (v : κ → ℝ≥0) (k : κ) (i : Fin (L k)) (j : Fin (M k)) :
    Integrable (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k i j)
      (complexGaussianMatrixPi L M v) :=
  memLp_one_iff_integrable.mp (memLp_apply_complexGaussianMatrixPi L M v k i j 1 (by simp))

/-! ### 3. Wirtinger Integration by Parts and Poincaré Inequalities -/

section Calculus

private lemma fderiv_comp_piMatrixEquiv_symm {κ : Type*} [Fintype κ] (L M : κ → ℕ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → W} (hf : Differentiable ℝ f)
    (X : ∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (d : (Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) :
    fderiv ℝ (fun z ↦ f ((piMatrixEquiv L M).symm z)) (piMatrixEquiv L M X) d =
      fderiv ℝ f X ((piMatrixEquiv L M).symm d) := by
  let e : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) ≃L[ℂ]
      ((Σ k : κ, Fin (L k) × Fin (M k)) → ℂ) := piMatrixEquiv L M
  have hlin : HasFDerivAt (fun z ↦ e.symm z) (e.symm.toContinuousLinearMap.restrictScalars ℝ)
      (e X) :=
    (e.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
  have hfx : HasFDerivAt f (fderiv ℝ f X) (e.symm (e X)) := by
    simpa [e.symm_apply_apply] using (hf X).hasFDerivAt
  have hcomp := hfx.comp (e X) hlin
  change HasFDerivAt (fun z ↦ f (e.symm z)) _ (e X) at hcomp
  rw [hcomp.fderiv]
  rfl

private lemma wirtingerDeriv_comp_piMatrixEquiv_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L M : κ → ℕ) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → W} (hf : Differentiable ℝ f)
    (X : ∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (k : κ) (i : Fin (L k)) (j : Fin (M k)) :
    TauCeti.wirtingerDeriv (fun z ↦ f ((piMatrixEquiv L M).symm z)) (piMatrixEquiv L M X)
        (Pi.single ⟨k, i, j⟩ 1) =
      TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1)) := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    fderiv_comp_piMatrixEquiv_symm L M hf X, fderiv_comp_piMatrixEquiv_symm L M hf X,
    piMatrixEquiv_symm_single, map_smul, piMatrixEquiv_symm_single]

private lemma conjWirtingerDeriv_comp_piMatrixEquiv_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L M : κ → ℕ) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → W} (hf : Differentiable ℝ f)
    (X : ∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ)
    (k : κ) (i : Fin (L k)) (j : Fin (M k)) :
    TauCeti.conjWirtingerDeriv (fun z ↦ f ((piMatrixEquiv L M).symm z)) (piMatrixEquiv L M X)
        (Pi.single ⟨k, i, j⟩ 1) =
      TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1)) := by
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    fderiv_comp_piMatrixEquiv_symm L M hf X, fderiv_comp_piMatrixEquiv_symm L M hf X,
    piMatrixEquiv_symm_single, map_smul, piMatrixEquiv_symm_single]

private lemma map_symm_eq_complexGaussianMatrixPi {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L M : κ → ℕ) (v : κ → ℝ≥0) :
    (properComplexGaussianMeasure (0 : (Σ k : κ, Fin (L k) × Fin (M k)) → ℂ)
        (Matrix.diagonal fun p ↦ ((v p.1 : ℝ) : ℂ))).map (piMatrixEquiv L M).symm =
      complexGaussianMatrixPi L M v := by
  rw [← map_piMatrixEquiv_complexGaussianMatrixPi L M v,
    Measure.map_map (piMatrixEquiv L M).symm.continuous.measurable
      (piMatrixEquiv L M).continuous.measurable]
  have hid : (fun X ↦ (piMatrixEquiv L M).symm (piMatrixEquiv L M X)) = id :=
    funext (piMatrixEquiv L M).left_inv
  rw [show (((piMatrixEquiv L M).symm : _ → _) ∘ piMatrixEquiv L M) = id from hid, Measure.map_id]

/-- **Product complex Gaussian integration by parts (vector-valued):**
for `X ~ complexGaussianMatrixPi L M v` and `f` real-differentiable into a complex Banach space,
`𝔼[(X k i j) • f(X)] = v_k • 𝔼[\bar∂f(X)(e_{k,i,j})]`. -/
theorem integral_mul_eq_smul_integral_conjWirtingerDeriv_complexGaussianMatrixPi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ) (v : κ → ℝ≥0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → W} (hf : Differentiable ℝ f)
    (k : κ) (i : Fin (L k)) (j : Fin (M k))
    (hzf : Integrable (fun X ↦ X k i j • f X) (complexGaussianMatrixPi L M v))
    (hd1 : Integrable (fun X ↦ fderiv ℝ f X (Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v))
    (hdI : Integrable (fun X ↦ fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v)) :
    ∫ X, X k i j • f X ∂complexGaussianMatrixPi L M v =
      ((v k : ℝ) : ℂ) • ∫ X, TauCeti.conjWirtingerDeriv f X
        (Pi.single k (Matrix.single i j 1)) ∂complexGaussianMatrixPi L M v := by
  let idx := Σ k' : κ, Fin (L k') × Fin (M k')
  let e := piMatrixEquiv L M
  let μ := complexGaussianMatrixPi L M v
  let ν := properComplexGaussianMeasure (0 : idx → ℂ)
    (Matrix.diagonal fun q ↦ ((v q.1 : ℝ) : ℂ))
  let g : (idx → ℂ) → W := fun z ↦ f (e.symm z)
  have hmap_symm : ν.map e.symm = μ := map_symm_eq_complexGaussianMatrixPi L M v
  have hg_diff : Differentiable ℝ g :=
    hf.comp (e.symm.toContinuousLinearMap.restrictScalars ℝ).differentiable
  have hzg : Integrable (fun z ↦ z ⟨k, i, j⟩ • g z) ν := by
    have hcomp : (fun z : idx → ℂ ↦ z ⟨k, i, j⟩ • g z) =
        (fun X ↦ X k i j • f X) ∘ e.symm := funext fun z ↦ rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ e.symm.continuous.measurable.aemeasurable).mp ?_
    · rw [hmap_symm]; exact hzf.aestronglyMeasurable
    · rw [hmap_symm]; exact hzf
  have hgd1 : Integrable (fun z ↦ fderiv ℝ g z (Pi.single ⟨k, i, j⟩ 1)) ν := by
    have hcomp : (fun z : idx → ℂ ↦ fderiv ℝ g z (Pi.single ⟨k, i, j⟩ 1)) =
        (fun X ↦ fderiv ℝ f X (Pi.single k (Matrix.single i j 1))) ∘ e.symm := by
      funext z
      have hfd := fderiv_comp_piMatrixEquiv_symm L M hf (e.symm z) (Pi.single ⟨k, i, j⟩ 1)
      rw [show (piMatrixEquiv L M) (e.symm z) = z from e.apply_symm_apply z,
        piMatrixEquiv_symm_single] at hfd
      exact hfd
    rw [hcomp]
    refine (integrable_map_measure ?_ e.symm.continuous.measurable.aemeasurable).mp ?_
    · rw [hmap_symm]; exact hd1.aestronglyMeasurable
    · rw [hmap_symm]; exact hd1
  have hgdI : Integrable (fun z ↦ fderiv ℝ g z (Complex.I • Pi.single ⟨k, i, j⟩ 1)) ν := by
    have heq : (piMatrixEquiv L M).symm (Complex.I • Pi.single ⟨k, i, j⟩ 1) =
        Complex.I • Pi.single k (Matrix.single i j 1) := by
      rw [ContinuousLinearEquiv.map_smul, piMatrixEquiv_symm_single]
    have hcomp : (fun z : idx → ℂ ↦ fderiv ℝ g z (Complex.I • Pi.single ⟨k, i, j⟩ 1)) =
        (fun X ↦ fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1))) ∘ e.symm := by
      funext z
      have hfd := fderiv_comp_piMatrixEquiv_symm L M hf (e.symm z)
        (Complex.I • Pi.single ⟨k, i, j⟩ 1)
      rw [show (piMatrixEquiv L M) (e.symm z) = z from e.apply_symm_apply z, heq] at hfd
      exact hfd
    rw [hcomp]
    refine (integrable_map_measure ?_ e.symm.continuous.measurable.aemeasurable).mp ?_
    · rw [hmap_symm]; exact hdI.aestronglyMeasurable
    · rw [hmap_symm]; exact hdI
  have hibp := integral_mul_eq_smul_integral_conjWirtingerDeriv_properComplex_diagonal
    (fun q : idx ↦ v q.1) hg_diff ⟨k, i, j⟩ hzg hgd1 hgdI
  have hLHS : ∫ X, X k i j • f X ∂μ = ∫ z, z ⟨k, i, j⟩ • g z ∂ν := by
    rw [← hmap_symm, integral_map e.symm.continuous.measurable.aemeasurable
      (by rw [hmap_symm]; exact hzf.aestronglyMeasurable)]
    rfl
  have hcw_eq :
      (fun X ↦ TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1))) =
        fun X ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f X (Pi.single k (Matrix.single i j 1)) +
          Complex.I • fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1))) := by
    funext X; exact TauCeti.conjWirtingerDeriv_apply f X _
  have hcw_asm : AEStronglyMeasurable
      (fun X ↦ TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1))) μ := by
    rw [hcw_eq]
    exact ((hd1.aestronglyMeasurable).add
      ((hdI.aestronglyMeasurable).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have hcw_int :
      ∫ X, TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1)) ∂μ =
        ∫ z, TauCeti.conjWirtingerDeriv g z (Pi.single ⟨k, i, j⟩ 1) ∂ν := by
    rw [← hmap_symm, integral_map e.symm.continuous.measurable.aemeasurable
      (by rw [hmap_symm]; exact hcw_asm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simpa [g, e, e.apply_symm_apply] using
      (conjWirtingerDeriv_comp_piMatrixEquiv_symm L M hf (e.symm z) k i j).symm
  rw [hLHS, hcw_int, hibp]

/-- **Product complex Gaussian integration by parts (conjugate variable, vector-valued):**
for `X ~ complexGaussianMatrixPi L M v` and `f` real-differentiable into a complex Banach space,
`𝔼[star (X k i j) • f(X)] = v_k • 𝔼[∂f(X)(e_{k,i,j})]`. -/
theorem integral_star_mul_eq_smul_integral_wirtingerDeriv_complexGaussianMatrixPi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ) (v : κ → ℝ≥0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → W} (hf : Differentiable ℝ f)
    (k : κ) (i : Fin (L k)) (j : Fin (M k))
    (hzf : Integrable (fun X ↦ X k i j • f X) (complexGaussianMatrixPi L M v))
    (hd1 : Integrable (fun X ↦ fderiv ℝ f X (Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v))
    (hdI : Integrable (fun X ↦ fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v)) :
    ∫ X, star (X k i j) • f X ∂complexGaussianMatrixPi L M v =
      ((v k : ℝ) : ℂ) • ∫ X, TauCeti.wirtingerDeriv f X
        (Pi.single k (Matrix.single i j 1)) ∂complexGaussianMatrixPi L M v := by
  let idx := Σ k' : κ, Fin (L k') × Fin (M k')
  let e := piMatrixEquiv L M
  let μ := complexGaussianMatrixPi L M v
  let ν := properComplexGaussianMeasure (0 : idx → ℂ)
    (Matrix.diagonal fun q ↦ ((v q.1 : ℝ) : ℂ))
  let g : (idx → ℂ) → W := fun z ↦ f (e.symm z)
  have hmap_symm : ν.map e.symm = μ := map_symm_eq_complexGaussianMatrixPi L M v
  have hg_diff : Differentiable ℝ g :=
    hf.comp (e.symm.toContinuousLinearMap.restrictScalars ℝ).differentiable
  have hzg : Integrable (fun z ↦ z ⟨k, i, j⟩ • g z) ν := by
    have hcomp : (fun z : idx → ℂ ↦ z ⟨k, i, j⟩ • g z) =
        (fun X ↦ X k i j • f X) ∘ e.symm := funext fun z ↦ rfl
    rw [hcomp]
    refine (integrable_map_measure ?_ e.symm.continuous.measurable.aemeasurable).mp ?_
    · rw [hmap_symm]; exact hzf.aestronglyMeasurable
    · rw [hmap_symm]; exact hzf
  have hgd1 : Integrable (fun z ↦ fderiv ℝ g z (Pi.single ⟨k, i, j⟩ 1)) ν := by
    have hcomp : (fun z : idx → ℂ ↦ fderiv ℝ g z (Pi.single ⟨k, i, j⟩ 1)) =
        (fun X ↦ fderiv ℝ f X (Pi.single k (Matrix.single i j 1))) ∘ e.symm := by
      funext z
      have hfd := fderiv_comp_piMatrixEquiv_symm L M hf (e.symm z) (Pi.single ⟨k, i, j⟩ 1)
      rw [show (piMatrixEquiv L M) (e.symm z) = z from e.apply_symm_apply z,
        piMatrixEquiv_symm_single] at hfd
      exact hfd
    rw [hcomp]
    refine (integrable_map_measure ?_ e.symm.continuous.measurable.aemeasurable).mp ?_
    · rw [hmap_symm]; exact hd1.aestronglyMeasurable
    · rw [hmap_symm]; exact hd1
  have hgdI : Integrable (fun z ↦ fderiv ℝ g z (Complex.I • Pi.single ⟨k, i, j⟩ 1)) ν := by
    have heq : (piMatrixEquiv L M).symm (Complex.I • Pi.single ⟨k, i, j⟩ 1) =
        Complex.I • Pi.single k (Matrix.single i j 1) := by
      rw [ContinuousLinearEquiv.map_smul, piMatrixEquiv_symm_single]
    have hcomp : (fun z : idx → ℂ ↦ fderiv ℝ g z (Complex.I • Pi.single ⟨k, i, j⟩ 1)) =
        (fun X ↦ fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1))) ∘ e.symm := by
      funext z
      have hfd := fderiv_comp_piMatrixEquiv_symm L M hf (e.symm z)
        (Complex.I • Pi.single ⟨k, i, j⟩ 1)
      rw [show (piMatrixEquiv L M) (e.symm z) = z from e.apply_symm_apply z, heq] at hfd
      exact hfd
    rw [hcomp]
    refine (integrable_map_measure ?_ e.symm.continuous.measurable.aemeasurable).mp ?_
    · rw [hmap_symm]; exact hdI.aestronglyMeasurable
    · rw [hmap_symm]; exact hdI
  have hibp := integral_star_mul_eq_smul_integral_wirtingerDeriv_properComplex_diagonal
    (fun q : idx ↦ v q.1) hg_diff ⟨k, i, j⟩ hzg hgd1 hgdI
  have hX_cont : Continuous (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k i j) := by
    have hfn : (fun X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ ↦ X k i j) =
        (fun z : (Σ k' : κ, Fin (L k') × Fin (M k')) → ℂ ↦ z ⟨k, (i, j)⟩) ∘
          (piMatrixEquiv L M) := rfl
    rw [hfn]
    exact (continuous_apply ⟨k, (i, j)⟩).comp (piMatrixEquiv L M).continuous
  have hstar_asm : AEStronglyMeasurable (fun X ↦ star (X k i j) • f X) μ :=
    ((continuous_star.comp hX_cont).smul hf.continuous).aestronglyMeasurable
  have hLHS : ∫ X, star (X k i j) • f X ∂μ = ∫ z, star (z ⟨k, i, j⟩) • g z ∂ν := by
    rw [← hmap_symm, integral_map e.symm.continuous.measurable.aemeasurable
      (by rw [hmap_symm]; exact hstar_asm)]
    rfl
  have hw_eq :
      (fun X ↦ TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1))) =
        fun X ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f X (Pi.single k (Matrix.single i j 1)) -
          Complex.I • fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1))) := by
    funext X; exact TauCeti.wirtingerDeriv_apply f X _
  have hw_asm : AEStronglyMeasurable
      (fun X ↦ TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1))) μ := by
    rw [hw_eq]
    exact ((hd1.aestronglyMeasurable).sub
      ((hdI.aestronglyMeasurable).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have hw_int :
      ∫ X, TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1)) ∂μ =
        ∫ z, TauCeti.wirtingerDeriv g z (Pi.single ⟨k, i, j⟩ 1) ∂ν := by
    rw [← hmap_symm, integral_map e.symm.continuous.measurable.aemeasurable
      (by rw [hmap_symm]; exact hw_asm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simpa [g, e, e.apply_symm_apply] using
      (wirtingerDeriv_comp_piMatrixEquiv_symm L M hf (e.symm z) k i j).symm
  rw [hLHS, hw_int, hibp]

/-- **Scalar product complex Gaussian integration by parts:**
for `X ~ complexGaussianMatrixPi L M v` and `f` real-differentiable into `ℂ`,
`𝔼[X k i j * f(X)] = v_k * 𝔼[\bar∂f(X)(e_{k,i,j})]`. -/
theorem integral_mul_eq_mul_integral_conjWirtingerDeriv_complexGaussianMatrixPi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ) (v : κ → ℝ≥0)
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → ℂ} (hf : Differentiable ℝ f)
    (k : κ) (i : Fin (L k)) (j : Fin (M k))
    (hzf : Integrable (fun X ↦ X k i j * f X) (complexGaussianMatrixPi L M v))
    (hd1 : Integrable (fun X ↦ fderiv ℝ f X (Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v))
    (hdI : Integrable (fun X ↦ fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v)) :
    ∫ X, X k i j * f X ∂complexGaussianMatrixPi L M v =
      ((v k : ℝ) : ℂ) * ∫ X, TauCeti.conjWirtingerDeriv f X
        (Pi.single k (Matrix.single i j 1)) ∂complexGaussianMatrixPi L M v := by
  simpa only [smul_eq_mul] using
    integral_mul_eq_smul_integral_conjWirtingerDeriv_complexGaussianMatrixPi L M v hf k i j
      hzf hd1 hdI

/-- **Scalar conjugate product complex Gaussian integration by parts:**
for `X ~ complexGaussianMatrixPi L M v` and `f` real-differentiable into `ℂ`,
`𝔼[star (X k i j) * f(X)] = v_k * 𝔼[∂f(X)(e_{k,i,j})]`. -/
theorem integral_star_mul_eq_mul_integral_wirtingerDeriv_complexGaussianMatrixPi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ) (v : κ → ℝ≥0)
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → ℂ} (hf : Differentiable ℝ f)
    (k : κ) (i : Fin (L k)) (j : Fin (M k))
    (hzf : Integrable (fun X ↦ X k i j * f X) (complexGaussianMatrixPi L M v))
    (hd1 : Integrable (fun X ↦ fderiv ℝ f X (Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v))
    (hdI : Integrable (fun X ↦ fderiv ℝ f X (Complex.I • Pi.single k (Matrix.single i j 1)))
      (complexGaussianMatrixPi L M v)) :
    ∫ X, star (X k i j) * f X ∂complexGaussianMatrixPi L M v =
      ((v k : ℝ) : ℂ) * ∫ X, TauCeti.wirtingerDeriv f X
        (Pi.single k (Matrix.single i j 1)) ∂complexGaussianMatrixPi L M v := by
  simpa only [smul_eq_mul] using
    integral_star_mul_eq_smul_integral_wirtingerDeriv_complexGaussianMatrixPi L M v hf k i j
      hzf hd1 hdI

/-- **Product complex Gaussian Poincaré inequality (`ℂ`-valued):**
for `X ~ complexGaussianMatrixPi L M v` and `f` of class `C¹`,
`𝔼[‖f(X) - 𝔼f‖²] ≤ ∑_k v_k ∑_{i,j} 𝔼[‖∂f(X)(e_{k,i,j})‖² + ‖\bar∂f(X)(e_{k,i,j})‖²]`. -/
theorem integral_norm_sub_integral_sq_le_complexGaussianMatrixPi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ) (v : κ → ℝ≥0)
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hfm : MemLp f 2 (complexGaussianMatrixPi L M v))
    (hdw : ∀ k i j, MemLp (fun X ↦ TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1)))
      2 (complexGaussianMatrixPi L M v))
    (hdc : ∀ k i j, MemLp (fun X ↦
      TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1))) 2
      (complexGaussianMatrixPi L M v)) :
    let μ := complexGaussianMatrixPi L M v
    ∫ X, ‖f X - ∫ Y, f Y ∂μ‖ ^ 2 ∂μ ≤
      ∑ k : κ, (v k : ℝ) * ∑ i : Fin (L k), ∑ j : Fin (M k), ∫ X,
        (‖TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1))‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1))‖ ^ 2) ∂μ := by
  intro μ
  change MemLp f 2 μ at hfm
  let idx := Σ k : κ, Fin (L k) × Fin (M k)
  let e := piMatrixEquiv L M
  let ν := properComplexGaussianMeasure (0 : idx → ℂ)
    (Matrix.diagonal fun q ↦ ((v q.1 : ℝ) : ℂ))
  let g : (idx → ℂ) → ℂ := fun z ↦ f (e.symm z)
  have hmap_symm : ν.map e.symm = μ := map_symm_eq_complexGaussianMatrixPi L M v
  have hg_cd : ContDiff ℝ 1 g :=
    hf.comp (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hg_mem : MemLp g 2 ν := by
    rw [← hmap_symm] at hfm
    exact (memLp_map_measure_iff hfm.aestronglyMeasurable
      e.symm.continuous.measurable.aemeasurable).mp hfm
  have hgw : ∀ q : idx, MemLp (fun z ↦ TauCeti.wirtingerDeriv g z (Pi.single q 1)) 2 ν := by
    intro ⟨k, i, j⟩
    have hcomp : (fun z : idx → ℂ ↦ TauCeti.wirtingerDeriv g z (Pi.single ⟨k, i, j⟩ 1)) =
        (fun X ↦ TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1))) ∘ e.symm := by
      funext z
      simpa [g, e, e.apply_symm_apply] using
        wirtingerDeriv_comp_piMatrixEquiv_symm L M hf_diff (e.symm z) k i j
    rw [hcomp]
    have hmem := hdw k i j
    change MemLp _ 2 μ at hmem
    rw [← hmap_symm] at hmem
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable
      e.symm.continuous.measurable.aemeasurable).mp hmem
  have hgc : ∀ q : idx, MemLp (fun z ↦ TauCeti.conjWirtingerDeriv g z (Pi.single q 1)) 2 ν := by
    intro ⟨k, i, j⟩
    have hcomp : (fun z : idx → ℂ ↦ TauCeti.conjWirtingerDeriv g z (Pi.single ⟨k, i, j⟩ 1)) =
        (fun X ↦ TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1))) ∘ e.symm := by
      funext z
      simpa [g, e, e.apply_symm_apply] using
        conjWirtingerDeriv_comp_piMatrixEquiv_symm L M hf_diff (e.symm z) k i j
    rw [hcomp]
    have hmem := hdc k i j
    change MemLp _ 2 μ at hmem
    rw [← hmap_symm] at hmem
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable
      e.symm.continuous.measurable.aemeasurable).mp hmem
  have hP := integral_norm_sub_integral_sq_le_properComplex_diagonal
    (fun q : idx ↦ v q.1) hg_cd hg_mem hgw hgc
  have hmean : ∫ Y, f Y ∂μ = ∫ z, g z ∂ν := by
    rw [← hmap_symm, integral_map e.symm.continuous.measurable.aemeasurable
      (by rw [hmap_symm]; exact hfm.aestronglyMeasurable)]
  have hLHS : ∫ X, ‖f X - ∫ Y, f Y ∂μ‖ ^ 2 ∂μ = ∫ z, ‖g z - ∫ y, g y ∂ν‖ ^ 2 ∂ν := by
    rw [hmean]
    have hsub_int : Integrable (fun X ↦ ‖f X - ∫ y, g y ∂ν‖ ^ 2) μ := by
      convert (hfm.sub (memLp_const (∫ y, g y ∂ν))).norm.integrable_sq
    rw [← hmap_symm, integral_map e.symm.continuous.measurable.aemeasurable
      (by rw [hmap_symm]; exact hsub_int.aestronglyMeasurable)]
  rw [hLHS]
  refine hP.trans_eq ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hdw_mem := hdw k i j
  have hdc_mem := hdc k i j
  change MemLp _ 2 μ at hdw_mem
  change MemLp _ 2 μ at hdc_mem
  have hint_sq : Integrable (fun X ↦
      ‖TauCeti.wirtingerDeriv f X (Pi.single k (Matrix.single i j 1))‖ ^ 2 +
        ‖TauCeti.conjWirtingerDeriv f X (Pi.single k (Matrix.single i j 1))‖ ^ 2) μ := by
    convert hdw_mem.norm.integrable_sq.add hdc_mem.norm.integrable_sq
  rw [← hmap_symm, integral_map e.symm.continuous.measurable.aemeasurable
    (by rw [hmap_symm]; exact hint_sq.aestronglyMeasurable)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hwz : TauCeti.wirtingerDeriv g z (Pi.single ⟨k, i, j⟩ 1) =
      TauCeti.wirtingerDeriv f (e.symm z) (Pi.single k (Matrix.single i j 1)) := by
    simpa [e, e.apply_symm_apply] using
      wirtingerDeriv_comp_piMatrixEquiv_symm L M hf_diff (e.symm z) k i j
  have hcz : TauCeti.conjWirtingerDeriv g z (Pi.single ⟨k, i, j⟩ 1) =
      TauCeti.conjWirtingerDeriv f (e.symm z) (Pi.single k (Matrix.single i j 1)) := by
    simpa [e, e.apply_symm_apply] using
      conjWirtingerDeriv_comp_piMatrixEquiv_symm L M hf_diff (e.symm z) k i j
  dsimp only
  rw [hwz, hcz]

/-- **Product complex Gaussian Poincaré inequality (`ℝ`-valued):**
for `X ~ complexGaussianMatrixPi L M v` and `f` of class `C¹`,
`Var(f) ≤ 2 ∑_k v_k ∑_{i,j} 𝔼[‖∂f(X)(e_{k,i,j})‖²]`. -/
theorem variance_le_complexGaussianMatrixPi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (L M : κ → ℕ) (v : κ → ℝ≥0)
    {f : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfm : MemLp f 2 (complexGaussianMatrixPi L M v))
    (hdw : ∀ k i j, MemLp (fun X ↦
      TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X (Pi.single k (Matrix.single i j 1))) 2
      (complexGaussianMatrixPi L M v)) :
    let μ := complexGaussianMatrixPi L M v
    variance f μ ≤ 2 * ∑ k : κ, (v k : ℝ) * ∑ i : Fin (L k), ∑ j : Fin (M k), ∫ X,
      ‖TauCeti.wirtingerDeriv (fun Y ↦ (f Y : ℂ)) X (Pi.single k (Matrix.single i j 1))‖ ^ 2
      ∂μ := by
  intro μ
  let g : (∀ k : κ, Matrix (Fin (L k)) (Fin (M k)) ℂ) → ℂ := fun X ↦ (f X : ℂ)
  have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hf
  have hg_mem : MemLp g 2 μ := Complex.ofRealCLM.comp_memLp' hfm
  have hcw : ∀ k i j, (fun X ↦
      TauCeti.conjWirtingerDeriv g X (Pi.single k (Matrix.single i j 1))) =
      fun X ↦ star (TauCeti.wirtingerDeriv g X (Pi.single k (Matrix.single i j 1))) :=
    fun k i j ↦ funext fun X ↦ TauCeti.conjWirtingerDeriv_ofReal_comp_apply f X _
  have hdc : ∀ k i j, MemLp (fun X ↦
      TauCeti.conjWirtingerDeriv g X (Pi.single k (Matrix.single i j 1))) 2 μ := fun k i j ↦ by
    rw [hcw k i j]; exact (hdw k i j).star
  have hP := integral_norm_sub_integral_sq_le_complexGaussianMatrixPi L M v hg_cd hg_mem hdw hdc
  have hmean : ∫ Y, g Y ∂μ = ((∫ Y, f Y ∂μ : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm (hfm.integrable one_le_two)
  have hvar : variance f μ = ∫ X, ‖g X - ∫ Y, g Y ∂μ‖ ^ 2 ∂μ := by
    rw [variance_eq_integral hfm.aemeasurable, hmean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only [g, μ]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hvar]
  refine hP.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (2 : ℝ) (v k : ℝ), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_eq : (fun X ↦
      ‖TauCeti.wirtingerDeriv g X (Pi.single k (Matrix.single i j 1))‖ ^ 2 +
        ‖TauCeti.conjWirtingerDeriv g X (Pi.single k (Matrix.single i j 1))‖ ^ 2) =
      fun X ↦ 2 * ‖TauCeti.wirtingerDeriv g X (Pi.single k (Matrix.single i j 1))‖ ^ 2 := by
    funext X; rw [congrFun (hcw k i j) X, norm_star]; ring
  rw [hint_eq, integral_const_mul]

end Calculus

end ProbabilityTheory

