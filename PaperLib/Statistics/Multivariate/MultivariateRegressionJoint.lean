module

public import PaperLib.Statistics.Multivariate.MultivariateRegression
public import TauCeti.Analysis.Matrix.SchurComplement

import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.FisherSnedecor.Cdf
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Joint-Design Multivariate Regression Calibration and Separation Witnesses

This module extends `PaperLib.Statistics.Multivariate.MultivariateRegression` to joint i.i.d.
Gaussian sampling and concrete two-dimensional finite-sample calibration witnesses:

1. **Joint random-design exact $F_{p, D - (d + p) + 1}$ calibration**:
   `ProbabilityTheory.hasLaw_multivariateRegressionPredStat_joint`,
   `ProbabilityTheory.ae_posDef_samplePredCov_joint`, and
   `ProbabilityTheory.measureReal_multivariateRegressionPredEllipsoid_joint_eq`.
2. **Two-dimensional witnesses and under-coverage separations**:
   `ProbabilityTheory.exists_fin2_hotellingT2_and_regression_witness` (exact $3/4$ coverage in
   $p = 2, \nu = 2$ Hotelling $T^2$ and $d = 1, p = 2, D = 4$ regression),
   `ProbabilityTheory.exists_fin2_hotellingT2_naiveF_undercoverage_witness` ($18/25 < 3/4$
   coverage when swapping numerator d.f. to $F_{d, D - (d + p) + 1}$), and
   `ProbabilityTheory.exists_fin2_hotellingT2_naiveChiSq_undercoverage_witness` ($\le 14/19 < 3/4$
   coverage under asymptotic $\chi^2_p$ quantiles).

## References

* András Sasfi, Alberto Padoan, Ivan Markovsky, Florian Dörfler, *Gaussian behaviors and
  stochastic data-driven control*, arXiv:2607.15949 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace Kronecker

namespace ProbabilityTheory

/-! ### 1. Joint Random-Design Calibration and Almost-Sure Invertibility -/

section JointCalibration

private def extractDesignMatrix (d D : ℕ)
    (x : EuclideanSpace ℝ (Option (Fin D) × Fin d)) : Matrix (Fin d) (Fin D) ℝ :=
  Matrix.of fun i k ↦ x (some k, i)

private def extractTestPredictor (d D : ℕ)
    (x : EuclideanSpace ℝ (Option (Fin D) × Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ x (none, i)

private def extractNoiseMatrix (p D : ℕ)
    (e : EuclideanSpace ℝ (Option (Fin D) × Fin p)) : Matrix (Fin p) (Fin D) ℝ :=
  Matrix.of fun j k ↦ e (some k, j)

private def extractTestNoise (p D : ℕ)
    (e : EuclideanSpace ℝ (Option (Fin D) × Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦ e (none, j)

private lemma measurable_extractDesignMatrix (d D : ℕ) :
    Measurable (extractDesignMatrix d D) :=
  Matrix.measurable_iff.mpr fun i k ↦ (PiLp.continuous_apply 2 _ (some k, i)).measurable

private lemma measurable_extractTestPredictor (d D : ℕ) :
    Measurable (extractTestPredictor d D) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 _ (none, i)).measurable)

private lemma measurable_extractNoiseMatrix (p D : ℕ) :
    Measurable (extractNoiseMatrix p D) :=
  Matrix.measurable_iff.mpr fun j k ↦ (PiLp.continuous_apply 2 _ (some k, j)).measurable

private lemma measurable_extractTestNoise (p D : ℕ) :
    Measurable (extractTestNoise p D) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ (PiLp.continuous_apply 2 _ (none, j)).measurable)

private lemma measurable_matrix_add {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {f g : α → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x + g x :=
  Matrix.measurable_iff.mpr fun i j ↦
    (hf.eval_matrix (i := i) (j := j)).add (hg.eval_matrix (i := i) (j := j))

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {m k n : ℕ}
    {f : α → Matrix (Fin m) (Fin k) ℝ} {g : α → Matrix (Fin k) (Fin n) ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x * g x :=
  Matrix.measurable_iff.mpr fun i j ↦
    Finset.measurable_sum Finset.univ fun r _ ↦
      (hf.eval_matrix (i := i) (j := r)).mul (hg.eval_matrix (i := r) (j := j))

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {f g : α → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x - g x :=
  Matrix.measurable_iff.mpr fun i j ↦
    (hf.eval_matrix (i := i) (j := j)).sub (hg.eval_matrix (i := i) (j := j))

private lemma measurable_euclidean_inner {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ ⟪f x, g x⟫ :=
  (continuous_fst.inner continuous_snd).measurable.comp (hf.prodMk hg)

private lemma measurable_multivariateRegressionPredStat (d p D : ℕ) :
    Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦
      multivariateRegressionPredStat d p D z.1.1 z.1.2 z.2.1 z.2.2 := by
  have hX : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦ z.1.1 :=
    measurable_fst.comp measurable_fst
  have hY : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦ z.1.2 :=
    measurable_snd.comp measurable_fst
  have hx₀ : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦ z.2.1 :=
    measurable_fst.comp measurable_snd
  have hy₀ : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦ z.2.2 :=
    measurable_snd.comp measurable_snd
  have hXT : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦ z.1.1ᵀ :=
    Matrix.measurable_iff.mpr fun _ _ ↦ hX.eval_matrix
  have hYT : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦ z.1.2ᵀ :=
    Matrix.measurable_iff.mpr fun _ _ ↦ hY.eval_matrix
  have hXXT_inv : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦ (z.1.1 * z.1.1ᵀ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_matrix_mul hX hXT)
  have hOLS : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦
      multivariateRegressionOLS z.1.1 z.1.2 :=
    measurable_matrix_mul (measurable_matrix_mul hY hXT) hXXT_inv
  have hShat_inv : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦
      (multivariateRegressionSampleCov z.1.1 z.1.2)⁻¹ := by
    have hproj : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦
        (1 : Matrix (Fin D) (Fin D) ℝ) - z.1.1ᵀ * (z.1.1 * z.1.1ᵀ)⁻¹ * z.1.1 :=
      measurable_matrix_sub measurable_const
        (measurable_matrix_mul (measurable_matrix_mul hXT hXXT_inv) hX)
    exact measurable_matrix_inv.comp
      ((measurable_matrix_mul (measurable_matrix_mul hY hproj) hYT).const_smul (1 / (D : ℝ)))
  have hMatApply : ∀ {a b : ℕ}
      {f : ((Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))) → Matrix (Fin a) (Fin b) ℝ}
      {g : ((Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))) → EuclideanSpace ℝ (Fin b)},
      Measurable f → Measurable g →
      Measurable fun z ↦ (f z).toEuclideanLin (g z) := by
    intro a b f g hf hg
    refine (PiLp.continuous_toLp 2 (fun _ : Fin a ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (hf.eval_matrix (i := i) (j := j)).mul ((PiLp.continuous_apply 2 _ j).measurable.comp hg)
  have herr : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦
      z.2.2 - (multivariateRegressionOLS z.1.1 z.1.2).toEuclideanLin z.2.1 :=
    hy₀.sub (hMatApply hOLS hx₀)
  have hq1 : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦
      ⟪z.2.2 - (multivariateRegressionOLS z.1.1 z.1.2).toEuclideanLin z.2.1,
        (multivariateRegressionSampleCov z.1.1 z.1.2)⁻¹.toEuclideanLin
          (z.2.2 - (multivariateRegressionOLS z.1.1 z.1.2).toEuclideanLin z.2.1)⟫ :=
    measurable_euclidean_inner herr (hMatApply hShat_inv herr)
  have hq2 : Measurable fun z : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ↦
      ⟪z.2.1, (z.1.1 * z.1.1ᵀ)⁻¹.toEuclideanLin z.2.1⟫ :=
    measurable_euclidean_inner hx₀ (hMatApply hXXT_inv hx₀)
  exact measurable_const.mul (hq1.div (measurable_const.add hq2))

private def regressionCondCov {d p : ℕ}
    (S : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  S.submatrix Sum.inr Sum.inr -
    S.submatrix Sum.inr Sum.inl * (S.submatrix Sum.inl Sum.inl)⁻¹ * S.submatrix Sum.inl Sum.inr

private lemma posDef_regressionCondCov {d p : ℕ}
    {S : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ} (hS : S.PosDef) :
    (regressionCondCov S).PosDef := by
  let Ssw : Matrix (Fin p ⊕ Fin d) (Fin p ⊕ Fin d) ℝ :=
    S.submatrix (Equiv.sumComm (α := Fin p) (β := Fin d)) (Equiv.sumComm (α := Fin p) (β := Fin d))
  have hSsw : Ssw.PosDef := hS.submatrix (Equiv.sumComm (α := Fin p) (β := Fin d)).injective
  have hSdd : (Ssw.submatrix Sum.inr Sum.inr).PosDef := hSsw.submatrix Sum.inr_injective
  have hcond : Ssw.gaussianCondCov.PosDef := hSsw.gaussianCondCov
  have heq : Ssw.gaussianCondCov = regressionCondCov S := by
    rw [Matrix.gaussianCondCov_of_posDef hSdd]
    ext i j
    rfl
  rwa [heq] at hcond

private def jointPredictorStack {Ω : Type*} {d p D : ℕ}
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (ω : Ω) : EuclideanSpace ℝ (Option (Fin D) × Fin d) :=
  WithLp.toLp 2 fun ki ↦ Option.elim ki.1 w₀ W ω (Sum.inl ki.2)

private def jointResidualStack {Ω : Type*} {d p D : ℕ}
    (M : Matrix (Fin p) (Fin d) ℝ)
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (ω : Ω) : EuclideanSpace ℝ (Option (Fin D) × Fin p) :=
  WithLp.toLp 2 fun kj ↦
    Option.elim kj.1 w₀ W ω (Sum.inr kj.2) -
      (M.toEuclideanLin (WithLp.toLp 2 fun i ↦ Option.elim kj.1 w₀ W ω (Sum.inl i))) kj.2

private lemma joint_decomposition_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d p D : ℕ}
    {S : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ} (hS : S.PosDef)
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P)
    (hw₀ : HasLaw w₀ (multivariateGaussian 0 S) P)
    (hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 S) P) :
    let Sff := S.submatrix Sum.inl Sum.inl
    let Sdf := S.submatrix Sum.inr Sum.inl
    let M : Matrix (Fin p) (Fin d) ℝ := Sdf * Sff⁻¹
    let X_all := jointPredictorStack w₀ W
    let E_all := jointResidualStack M w₀ W
    IndepFun X_all E_all P ∧
      HasLaw X_all (multivariateGaussian 0
        ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff)) P ∧
      HasLaw E_all (multivariateGaussian 0
        ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ regressionCondCov S)) P := by
  intro Sff Sdf M X_all E_all
  have hSff : Sff.PosDef := hS.submatrix Sum.inl_injective
  have hSff_inv : Sff * Sff⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSff.det_pos.ne'.isUnit
  have hSff_invT : (Sff⁻¹)ᵀ = Sff⁻¹ := hSff.posSemidef.inv.isHermitian.eq
  have hlaw_all : ∀ k : Option (Fin D),
      HasLaw (Option.elim k w₀ W) (multivariateGaussian 0 S) P :=
    fun k ↦ match k with
      | none => hw₀
      | some k' => hW k'
  let W_stack : Ω → EuclideanSpace ℝ (Option (Fin D) × (Fin d ⊕ Fin p)) :=
    fun ω ↦ WithLp.toLp 2 fun kr ↦ Option.elim kr.1 w₀ W ω kr.2
  have hW_stack : HasLaw W_stack
      (multivariateGaussian 0 ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S)) P := by
    let eSum : (Fin d ⊕ Fin p) ≃ Fin (d + p) := finSumFinEquiv
    let W_fin : Option (Fin D) → Ω → EuclideanSpace ℝ (Fin (d + p)) :=
      fun k ω ↦ WithLp.toLp 2 fun r ↦ Option.elim k w₀ W ω (eSum.symm r)
    have hW_fin_indep : iIndepFun W_fin P :=
      hindep.comp (fun _ v ↦ WithLp.toLp 2 fun r ↦ v (eSum.symm r))
        (fun _ ↦ (PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun r ↦ (PiLp.continuous_apply 2 _ (eSum.symm r)).measurable))
    let Psum : Matrix (Fin (d + p)) (Fin d ⊕ Fin p) ℝ :=
      Matrix.of fun r s ↦ if eSum s = r then 1 else 0
    have hS_fin_pos : (Psum * S * Psumᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.posSemidef.mul_mul_conjTranspose_same Psum
    have hW_fin_law : ∀ k, HasLaw (W_fin k) (multivariateGaussian 0 (Psum * S * Psumᵀ)) P := by
      intro k
      have hW_eq : W_fin k = fun ω ↦ Psum.toEuclideanLin (Option.elim k w₀ W ω) := by
        ext ω r
        simp only [W_fin, Psum, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (eSum.symm r)
          (fun s _ hs ↦ by
            simp [show eSum s ≠ r from fun h ↦ hs (eSum.eq_symm_apply.mpr h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hW_eq]
      exact hasLaw_matrix_toEuclideanLin hS.posSemidef (hlaw_all k) Psum
    have hstack_fin := hasLaw_stack_iIndepFun hS_fin_pos W_fin hW_fin_indep hW_fin_law
    let Qback : Matrix (Option (Fin D) × (Fin d ⊕ Fin p)) (Option (Fin D) × Fin (d + p)) ℝ :=
      Matrix.of fun (k₁, s) (k₂, r) ↦ if k₁ = k₂ ∧ eSum s = r then 1 else 0
    have hW_back : W_stack = fun ω ↦ Qback.toEuclideanLin
        (WithLp.toLp 2 fun kr : Option (Fin D) × Fin (d + p) ↦ W_fin kr.1 ω kr.2) := by
      ext ω ⟨k, s⟩
      simp only [W_stack, Qback, W_fin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single k (fun k' _ hk ↦ by simp [Ne.symm hk])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      rw [Finset.sum_eq_single (eSum s) (fun r _ hr ↦ by simp [Ne.symm hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hcov_back : Qback * ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ
        (Psum * S * Psumᵀ)) * Qbackᵀ =
        (1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S := by
      ext ⟨k₁, s₁⟩ ⟨k₂, s₂⟩
      simp only [Qback, Psum, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (k₂, eSum s₂)
        (fun kr _ hkr ↦ by
          have hne : ¬ (k₂ = kr.1 ∧ eSum s₂ = kr.2) := fun ⟨h1, h2⟩ ↦ hkr (Prod.ext h1.symm h2.symm)
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single (k₁, eSum s₁)
        (fun kr _ hkr ↦ by
          have hne : ¬ (k₁ = kr.1 ∧ eSum s₁ = kr.2) := fun ⟨h1, h2⟩ ↦ hkr (Prod.ext h1.symm h2.symm)
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single s₂
        (fun s _ hs ↦ by
          have hne : eSum s ≠ eSum s₂ := fun h ↦ hs (eSum.injective h)
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ s₂) h)]
      rw [Finset.sum_eq_single s₁
        (fun s _ hs ↦ by
          have hne : eSum s ≠ eSum s₁ := fun h ↦ hs (eSum.injective h)
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ s₁) h)]
      simp
    have haff := hasLaw_matrix_toEuclideanLin
      (Matrix.PosSemidef.one.kronecker hS_fin_pos) hstack_fin Qback
    rwa [hcov_back, ← hW_back] at haff
  let PX : Matrix (Option (Fin D) × Fin d) (Option (Fin D) × (Fin d ⊕ Fin p)) ℝ :=
    Matrix.of fun (k₁, i₁) (k₂, r) ↦
      if k₁ = k₂ then Sum.elim (fun i₂ ↦ if i₁ = i₂ then 1 else 0) (fun _ ↦ 0) r else 0
  let PE : Matrix (Option (Fin D) × Fin p) (Option (Fin D) × (Fin d ⊕ Fin p)) ℝ :=
    Matrix.of fun (k₁, j₁) (k₂, r) ↦
      if k₁ = k₂ then Sum.elim (fun i₂ ↦ -M j₁ i₂) (fun j₂ ↦ if j₁ = j₂ then 1 else 0) r else 0
  have hPX_apply : X_all = fun ω ↦ PX.toEuclideanLin (W_stack ω) := by
    ext ω ⟨k, i⟩
    simp only [X_all, PX, W_stack, jointPredictorStack, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single k (fun k' _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [Fintype.sum_sum_type]
  have hPE_apply : E_all = fun ω ↦ PE.toEuclideanLin (W_stack ω) := by
    ext ω ⟨k, j⟩
    simp only [E_all, PE, W_stack, jointResidualStack, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single k (fun k' _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp only [ite_true, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_mul, Finset.sum_neg_distrib]
    ring
  have hS_block : ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hS.posSemidef
  have hPX_cov : PX * ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S) * PXᵀ =
      (1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    have hPX_el : ∀ (a b : Option (Fin D)) (r : Fin d ⊕ Fin p),
        PX (a, i₁) (b, r) =
          if a = b then Sum.elim (fun i ↦ if i₁ = i then 1 else 0) (fun _ ↦ 0) r else 0 :=
      fun _ _ _ ↦ rfl
    have hPX_el2 : ∀ (a b : Option (Fin D)) (r : Fin d ⊕ Fin p),
        PX (a, i₂) (b, r) =
          if a = b then Sum.elim (fun i ↦ if i₂ = i then 1 else 0) (fun _ ↦ 0) r else 0 :=
      fun _ _ _ ↦ rfl
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.one_apply, hPX_el, hPX_el2]
    rw [Finset.sum_eq_single (k₂, Sum.inl i₂)
      (fun kr _ hkr ↦ by
        rcases kr with ⟨k, i | j⟩
        · by_cases hk : k₂ = k
          · subst hk
            have hi : i₂ ≠ i := fun h ↦ hkr (by rw [h])
            simp [hi]
          · simp [hk]
        · simp)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (k₁, Sum.inl i₁)
      (fun kr _ hkr ↦ by
        rcases kr with ⟨k, i | j⟩
        · by_cases hk : k₁ = k
          · subst hk
            have hi : i₁ ≠ i := fun h ↦ hkr (by rw [h])
            simp [hi]
          · simp [hk]
        · simp)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [ite_true, Sum.elim_inl, one_mul, mul_one]
    split_ifs <;> simp [Sff]
  have hPE_cov : PE * ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S) * PEᵀ =
      (1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ regressionCondCov S := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    have hPE_el1 : ∀ (a b : Option (Fin D)) (r : Fin d ⊕ Fin p),
        PE (a, j₁) (b, r) =
          if a = b then Sum.elim (fun i ↦ -M j₁ i) (fun j ↦ if j₁ = j then 1 else 0) r else 0 :=
      fun _ _ _ ↦ rfl
    have hPE_el2 : ∀ (a b : Option (Fin D)) (r : Fin d ⊕ Fin p),
        PE (a, j₂) (b, r) =
          if a = b then Sum.elim (fun i ↦ -M j₂ i) (fun j ↦ if j₂ = j then 1 else 0) r else 0 :=
      fun _ _ _ ↦ rfl
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.one_apply, hPE_el1, hPE_el2, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k₂ (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ k₂) h)]
    simp only [ite_true]
    have hinner_k₁ : ∀ r₂ : Fin d ⊕ Fin p,
        (∑ x : Option (Fin D), ∑ x_1 : Fin d ⊕ Fin p,
          (if k₁ = x then Sum.elim (fun i₂ ↦ -M j₁ i₂) (fun j₂_1 ↦ if j₁ = j₂_1 then 1 else 0) x_1
            else 0) * ((if x = k₂ then (1 : ℝ) else 0) * S x_1 r₂)) =
        ∑ x_1 : Fin d ⊕ Fin p,
          Sum.elim (fun i₂ ↦ -M j₁ i₂) (fun j₂_1 ↦ if j₁ = j₂_1 then 1 else 0) x_1 *
            ((if k₁ = k₂ then (1 : ℝ) else 0) * S x_1 r₂) := by
      intro r₂
      rw [Finset.sum_eq_single k₁ (fun k _ hk ↦ by simp [Ne.symm hk])
        (fun h ↦ absurd (Finset.mem_univ k₁) h)]
      simp only [ite_true]
    simp_rw [hinner_k₁]
    split_ifs with hk
    · subst hk
      simp only [one_mul, mul_one, regressionCondCov, Matrix.sub_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_mul, Finset.sum_add_distrib]
      have hterm1 : (∑ x : Fin d, (∑ x_1 : Fin d,
          -M j₁ x_1 * S (Sum.inl x_1) (Sum.inl x)) * -M j₂ x) =
          ∑ x : Fin d, (M * Sff) j₁ x * M j₂ x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.mul_apply, Sff, Matrix.submatrix_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
      have hMSff : M * Sff = Sdf := by
        change Sdf * Sff⁻¹ * Sff = Sdf
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSff.det_pos.ne'.isUnit, Matrix.mul_one]
      rw [hterm1, hMSff]
      have hsymm : ∀ a b, S (Sum.inl a) (Sum.inr b) = S (Sum.inr b) (Sum.inl a) := by
        intro a b
        simpa using (hS.isHermitian.apply (Sum.inl a) (Sum.inr b)).symm
      have hterm13 : (∑ x : Fin d, Sdf j₁ x * M j₂ x) +
          (∑ x : Fin d, S (Sum.inr j₁) (Sum.inl x) * -M j₂ x) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        change Sdf j₁ x * M j₂ x + Sdf j₁ x * -M j₂ x = 0
        ring
      have hterm2 : (∑ x : Fin d, -M j₁ x * S (Sum.inl x) (Sum.inr j₂)) =
          - ∑ x : Fin d, (Sdf * Sff⁻¹) j₁ x * S (Sum.inl x) (Sum.inr j₂) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change -((Sdf * Sff⁻¹) j₁ x) * S (Sum.inl x) (Sum.inr j₂) =
          -((Sdf * Sff⁻¹) j₁ x * S (Sum.inl x) (Sum.inr j₂))
        ring
      change (∑ x : Fin d, Sdf j₁ x * M j₂ x) +
          (∑ x : Fin d, -M j₁ x * S (Sum.inl x) (Sum.inr j₂)) +
          ((∑ x : Fin d, S (Sum.inr j₁) (Sum.inl x) * -M j₂ x) +
            S (Sum.inr j₁) (Sum.inr j₂)) =
        S (Sum.inr j₁) (Sum.inr j₂) -
          ∑ x : Fin d, (Sdf * Sff⁻¹) j₁ x * S (Sum.inl x) (Sum.inr j₂)
      linarith [hterm13, hterm2]
    · simp
  have hPXE_cov : PX * ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S) * PEᵀ = 0 := by
    ext ⟨k₁, i₁⟩ ⟨k₂, j₂⟩
    have hPX_el : ∀ (a b : Option (Fin D)) (r : Fin d ⊕ Fin p),
        PX (a, i₁) (b, r) =
          if a = b then Sum.elim (fun i ↦ if i₁ = i then 1 else 0) (fun _ ↦ 0) r else 0 :=
      fun _ _ _ ↦ rfl
    have hPE_el : ∀ (a b : Option (Fin D)) (r : Fin d ⊕ Fin p),
        PE (a, j₂) (b, r) =
          if a = b then Sum.elim (fun i ↦ -M j₂ i) (fun j ↦ if j₂ = j then 1 else 0) r else 0 :=
      fun _ _ _ ↦ rfl
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.zero_apply, hPX_el, hPE_el, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k₂ (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_univ k₂) h)]
    simp only [ite_true]
    have hinner_k₁ : ∀ r₂ : Fin d ⊕ Fin p,
        (∑ x : Option (Fin D), ∑ x_1 : Fin d ⊕ Fin p,
          (if k₁ = x then Sum.elim (fun i ↦ if i₁ = i then 1 else 0) (fun _ ↦ 0) x_1 else 0) *
            ((if x = k₂ then (1 : ℝ) else 0) * S x_1 r₂)) =
        (if k₁ = k₂ then (1 : ℝ) else 0) * S (Sum.inl i₁) r₂ := by
      intro r₂
      rw [Finset.sum_eq_single k₁ (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ absurd (Finset.mem_univ k₁) h)]
      simp only [ite_true, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
    simp_rw [hinner_k₁]
    split_ifs with hk
    · subst hk
      simp only [one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hsymm : S (Sum.inl i₁) (Sum.inr j₂) = Sdf j₂ i₁ := by
        simpa [Sdf] using (hS.isHermitian.apply (Sum.inl i₁) (Sum.inr j₂)).symm
      have hcancel : (∑ x : Fin d, S (Sum.inl i₁) (Sum.inl x) * (-M j₂ x)) = -Sdf j₂ i₁ := by
        have h1 : (∑ x : Fin d, S (Sum.inl i₁) (Sum.inl x) * (-M j₂ x)) = -(M * Sff) j₂ i₁ := by
          simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hsymm_ff : Sff x i₁ = S (Sum.inl i₁) (Sum.inl x) := by
            simpa [Sff] using (hS.isHermitian.apply (Sum.inl x) (Sum.inl i₁)).symm
          rw [hsymm_ff]
          ring
        have hMSff : M * Sff = Sdf := by
          change Sdf * Sff⁻¹ * Sff = Sdf
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSff.det_pos.ne'.isUnit, Matrix.mul_one]
        rw [h1, hMSff]
      rw [hsymm, hcancel, neg_add_cancel]
    · simp
  have hindep_XE : IndepFun X_all E_all P := by
    rw [hPX_apply, hPE_apply]
    exact (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS_block hW_stack PX PE).mpr hPXE_cov
  have hX_law : HasLaw X_all
      (multivariateGaussian 0 ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff)) P := by
    have h := hasLaw_matrix_toEuclideanLin hS_block hW_stack PX
    rwa [hPX_cov, ← hPX_apply] at h
  have hE_law : HasLaw E_all
      (multivariateGaussian 0
        ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ regressionCondCov S)) P := by
    have h := hasLaw_matrix_toEuclideanLin hS_block hW_stack PE
    rwa [hPE_cov, ← hPE_apply] at h
  exact ⟨hindep_XE, hX_law, hE_law⟩

private lemma ae_posDef_design_mul_transpose {d D : ℕ} (hd : d ≤ D)
    {Sff : Matrix (Fin d) (Fin d) ℝ} (hSff : Sff.PosDef) :
    ∀ᵐ x : EuclideanSpace ℝ (Option (Fin D) × Fin d)
      ∂multivariateGaussian 0 ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff),
      (extractDesignMatrix d D x * (extractDesignMatrix d D x)ᵀ).PosDef := by
  let μX : Measure (EuclideanSpace ℝ (Option (Fin D) × Fin d)) :=
    multivariateGaussian 0 ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff)
  obtain ⟨hindep_all, hlaw_all⟩ :=
    iIndepFun_unstack_of_hasLaw_kronecker (P := μX) hSff.posSemidef (HasLaw.id (μ := μX))
  let Xcol : Fin D → EuclideanSpace ℝ (Option (Fin D) × Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k x ↦ WithLp.toLp 2 fun i : Fin d ↦ x (some k, i)
  have hXcol_indep : iIndepFun Xcol μX :=
    hindep_all.precomp (Option.some_injective (α := Fin D))
  have hXcol_law : ∀ k : Fin D, HasLaw (Xcol k) (multivariateGaussian 0 Sff) μX :=
    fun k ↦ hlaw_all (some k)
  let G : EuclideanSpace ℝ (Option (Fin D) × Fin d) →
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    fun x ↦ wishartGram (fun k : Fin D ↦ Xcol k x)
  have hG_law : HasLaw G (wishartGramMeasure D Sff) μX :=
    hasLaw_wishartGram_gaussian hXcol_law hXcol_indep
  have hae_wishart := ae_posDef_wishartGramMeasure hSff hd
  have hae_G : ∀ᵐ x ∂μX, (G x : Matrix (Fin d) (Fin d) ℝ).PosDef :=
    (hG_law.ae_iff (measurableSet_posDefMatrix d).mem).mpr hae_wishart
  filter_upwards [hae_G] with x hx
  have hEq : (G x : Matrix (Fin d) (Fin d) ℝ) =
      extractDesignMatrix d D x * (extractDesignMatrix d D x)ᵀ := by
    ext i j
    simp [G, coe_wishartGram, Xcol, extractDesignMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply]
  rwa [← hEq]

private lemma ae_posDef_sample_design_mul_transpose {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d p D : ℕ} (hd : d ≤ D)
    {S : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ} (hS : S.PosDef)
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P)
    (hw₀ : HasLaw w₀ (multivariateGaussian 0 S) P)
    (hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 S) P) :
    let X : Ω → Matrix (Fin d) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
    ∀ᵐ ω ∂P, (X ω * (X ω)ᵀ).PosDef := by
  intro X
  let Sff := S.submatrix Sum.inl Sum.inl
  have hSff : Sff.PosDef := hS.submatrix Sum.inl_injective
  let X_all : Ω → EuclideanSpace ℝ (Option (Fin D) × Fin d) :=
    fun ω ↦ WithLp.toLp 2 fun ki ↦ Option.elim ki.1 w₀ W ω (Sum.inl ki.2)
  have hX_coord_law : ∀ k : Option (Fin D),
      HasLaw (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ Option.elim k w₀ W ω (Sum.inl i))
        (multivariateGaussian 0 Sff) P := by
    intro k
    let Pinl : Matrix (Fin d) (Fin d ⊕ Fin p) ℝ :=
      Matrix.of fun i r ↦ Sum.elim (fun i' ↦ if i = i' then 1 else 0) (fun _ ↦ 0) r
    have hcov : Pinl * S * Pinlᵀ = Sff := by
      ext i j
      simp [Pinl, Sff, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
    have heq : (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ Option.elim k w₀ W ω (Sum.inl i)) =
        fun ω ↦ Pinl.toEuclideanLin (Option.elim k w₀ W ω) := by
      ext ω i
      simp [Pinl, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hlaw_k : HasLaw (Option.elim k w₀ W) (multivariateGaussian 0 S) P :=
      match k with
      | none => hw₀
      | some k' => hW k'
    rw [heq, ← hcov]
    exact hasLaw_matrix_toEuclideanLin hS.posSemidef hlaw_k Pinl
  have hX_coord_indep : iIndepFun
      (fun k ω ↦ WithLp.toLp 2 fun i : Fin d ↦ Option.elim k w₀ W ω (Sum.inl i)) P :=
    hindep.comp (fun _ v ↦ WithLp.toLp 2 fun i : Fin d ↦ v (Sum.inl i))
      (fun _ ↦ (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 _ (Sum.inl i)).measurable))
  have hX_all_law : HasLaw X_all
      (multivariateGaussian 0 ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff)) P :=
    hasLaw_stack_iIndepFun hSff.posSemidef _ hX_coord_indep hX_coord_law
  have hae := ae_posDef_design_mul_transpose hd hSff
  let G : EuclideanSpace ℝ (Option (Fin D) × Fin d) →
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    fun x ↦ wishartGram (fun k : Fin D ↦ WithLp.toLp 2 fun i : Fin d ↦ x (some k, i))
  have hG_meas : Measurable G :=
    measurable_wishartGram.comp (measurable_pi_iff.mpr fun k ↦
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 _ (some k, i)).measurable))
  have hmeas_pos : MeasurableSet
      {x : EuclideanSpace ℝ (Option (Fin D) × Fin d) |
        (extractDesignMatrix d D x * (extractDesignMatrix d D x)ᵀ).PosDef} := by
    have heq : {x : EuclideanSpace ℝ (Option (Fin D) × Fin d) |
        (extractDesignMatrix d D x * (extractDesignMatrix d D x)ᵀ).PosDef} =
        G ⁻¹' {A | (A : Matrix (Fin d) (Fin d) ℝ).PosDef} := by
      ext x
      have hcoe : (G x : Matrix (Fin d) (Fin d) ℝ) =
          extractDesignMatrix d D x * (extractDesignMatrix d D x)ᵀ := by
        ext i j
        simp [G, coe_wishartGram, extractDesignMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Matrix.mul_apply]
      simp [hcoe]
    rw [heq]
    exact hG_meas (measurableSet_posDefMatrix d)
  exact (hX_all_law.ae_iff hmeas_pos.mem).mpr hae

/-- **Joint random-design exact $F_{p, D - (d + p) + 1}$ calibration of multivariate Gaussian
linear regression**: when $(x_0, y_0)$ and $(X_{\cdot, k}, Y_{\cdot, k})_{k=0}^{D-1}$ are i.i.d.
$\mathcal{N}_{d + p}(0, S)$ with $S \succ 0$, $1 \le p$, and $d + p \le D$, the prediction statistic
`multivariateRegressionPredStat d p D X Y x₀ y₀` has the exact law
`fisherSnedecorMeasure p (D - (d + p) + 1)`. -/
theorem hasLaw_multivariateRegressionPredStat_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d p D : ℕ} (hp : 1 ≤ p) (hd : d + p ≤ D)
    {S : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ} (hS : S.PosDef)
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P)
    (hw₀ : HasLaw w₀ (multivariateGaussian 0 S) P)
    (hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 S) P) :
    let X : Ω → Matrix (Fin d) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
    let Y : Ω → Matrix (Fin p) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
    let x₀ : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ w₀ ω (Sum.inl i)
    let y₀ : Ω → EuclideanSpace ℝ (Fin p) :=
      fun ω ↦ WithLp.toLp 2 fun j : Fin p ↦ w₀ ω (Sum.inr j)
    HasLaw (fun ω ↦ multivariateRegressionPredStat d p D (X ω) (Y ω) (x₀ ω) (y₀ ω))
      (TauCeti.Probability.fisherSnedecorMeasure p ((D - (d + p) + 1 : ℕ) : ℝ)) P := by
  intro X Y x₀ y₀
  let Sff := S.submatrix Sum.inl Sum.inl
  let Sdf := S.submatrix Sum.inr Sum.inl
  let M : Matrix (Fin p) (Fin d) ℝ := Sdf * Sff⁻¹
  have hSff : Sff.PosDef := hS.submatrix Sum.inl_injective
  have hScond : (regressionCondCov S).PosDef := posDef_regressionCondCov hS
  let X_all := jointPredictorStack w₀ W
  let E_all := jointResidualStack M w₀ W
  obtain ⟨hindep_XE, hX_law, hE_law⟩ :=
    joint_decomposition_indepFun hS w₀ W hindep hw₀ hW
  let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin D) × Fin d))
    ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff)
  let μE := multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin D) × Fin p))
    ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ regressionCondCov S)
  let _ : IsProbabilityMeasure μX := inferInstance
  let _ : IsProbabilityMeasure μE := inferInstance
  have hprod : HasLaw (fun ω ↦ (X_all ω, E_all ω)) (μX.prod μE) P :=
    hindep_XE.hasLaw_prod hX_law hE_law
  let ψ : (Matrix (Fin d) (Fin D) ℝ × Matrix (Fin p) (Fin D) ℝ) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun z ↦ multivariateRegressionPredStat d p D z.1.1 z.1.2 z.2.1 z.2.2
  have hψ_meas : Measurable ψ := measurable_multivariateRegressionPredStat d p D
  let φ : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
      EuclideanSpace ℝ (Option (Fin D) × Fin p) → ℝ :=
    fun xe ↦
      ψ ((extractDesignMatrix d D xe.1,
          M * extractDesignMatrix d D xe.1 + extractNoiseMatrix p D xe.2),
        (extractTestPredictor d D xe.1,
          M.toEuclideanLin (extractTestPredictor d D xe.1) + extractTestNoise p D xe.2))
  have hφ_meas : Measurable φ := by
    have hXm : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦ extractDesignMatrix d D xe.1 :=
      (measurable_extractDesignMatrix d D).comp measurable_fst
    have hx₀v : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦ extractTestPredictor d D xe.1 :=
      (measurable_extractTestPredictor d D).comp measurable_fst
    have hEm : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦ extractNoiseMatrix p D xe.2 :=
      (measurable_extractNoiseMatrix p D).comp measurable_snd
    have he₀v : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦ extractTestNoise p D xe.2 :=
      (measurable_extractTestNoise p D).comp measurable_snd
    have hYm : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦
        M * extractDesignMatrix d D xe.1 + extractNoiseMatrix p D xe.2 :=
      measurable_matrix_add (measurable_matrix_mul measurable_const hXm) hEm
    have hy₀v : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦
        M.toEuclideanLin (extractTestPredictor d D xe.1) + extractTestNoise p D xe.2 :=
      (M.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hx₀v).add he₀v
    exact hψ_meas.comp ((hXm.prodMk hYm).prodMk (hx₀v.prodMk hy₀v))
  have hstat_comp : (fun ω ↦ multivariateRegressionPredStat d p D (X ω) (Y ω) (x₀ ω) (y₀ ω)) =
      fun ω ↦ φ (X_all ω, E_all ω) := by
    ext ω
    have hX_eq : extractDesignMatrix d D (X_all ω) = X ω := rfl
    have hx₀_eq : extractTestPredictor d D (X_all ω) = x₀ ω := rfl
    have hY_eq :
        M * X ω + extractNoiseMatrix p D (E_all ω) = Y ω := by
      ext j k
      simp only [X, Y, Matrix.add_apply, Matrix.mul_apply, extractNoiseMatrix,
        Matrix.of_apply, E_all, jointResidualStack,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Option.elim_some]
      ring
    have hy₀_eq : M.toEuclideanLin (x₀ ω) +
        extractTestNoise p D (E_all ω) = y₀ ω := by
      ext j
      simp only [x₀, y₀, PiLp.add_apply, extractTestNoise, E_all,
        jointResidualStack, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Option.elim_none]
      ring
    dsimp only [φ, ψ]
    rw [hX_eq, hx₀_eq, hY_eq, hy₀_eq]
  rw [hstat_comp]
  have hmap_prod : (μX.prod μE).map φ =
      fisherSnedecorMeasure p ((D - (d + p) + 1 : ℕ) : ℝ) := by
    obtain ⟨hE_indep_all, hE_law_all⟩ :=
      iIndepFun_unstack_of_hasLaw_kronecker (P := μE) hScond.posSemidef (HasLaw.id (μ := μE))
    let E_col : Fin D → EuclideanSpace ℝ (Option (Fin D) × Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun k e ↦ WithLp.toLp 2 fun j : Fin p ↦ e (some k, j)
    let e₀_col : EuclideanSpace ℝ (Option (Fin D) × Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun e ↦ WithLp.toLp 2 fun j : Fin p ↦ e (none, j)
    have hE_indep_opt : iIndepFun (fun k ↦ Option.elim k e₀_col E_col) μE := by
      refine hE_indep_all.congr fun k ↦ ae_of_all μE fun e ↦ ?_
      cases k <;> rfl
    ext s hs
    rw [Measure.map_apply hφ_meas hs, Measure.prod_apply (hφ_meas hs)]
    have hae_pos : ∀ᵐ x ∂μX,
        (extractDesignMatrix d D x * (extractDesignMatrix d D x)ᵀ).PosDef :=
      ae_posDef_design_mul_transpose (le_trans (Nat.le_add_right d p) hd) hSff
    have hintegral : ∫⁻ x : EuclideanSpace ℝ (Option (Fin D) × Fin d),
        μE (Prod.mk x ⁻¹' (φ ⁻¹' s)) ∂μX =
        ∫⁻ _ : EuclideanSpace ℝ (Option (Fin D) × Fin d),
          fisherSnedecorMeasure p ((D - (d + p) + 1 : ℕ) : ℝ) s ∂μX := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_pos] with x hx
      have hfixed := hasLaw_multivariateRegressionPredStat (P := μE) hp hd hx hScond M
        E_col e₀_col hE_indep_opt (hE_law_all none) (fun k ↦ hE_law_all (some k))
        (extractTestPredictor d D x)
      let f_e : EuclideanSpace ℝ (Option (Fin D) × Fin p) → ℝ :=
        fun e ↦ multivariateRegressionPredStat d p D (extractDesignMatrix d D x)
          (M * extractDesignMatrix d D x + Matrix.of fun i k ↦ E_col k e i)
          (extractTestPredictor d D x)
          (M.toEuclideanLin (extractTestPredictor d D x) + e₀_col e)
      have hf_eq : f_e = φ ∘ Prod.mk x := by
        ext e
        simp [f_e, φ, ψ, E_col, e₀_col, extractNoiseMatrix, extractTestNoise]
      have hf_meas : Measurable f_e := hf_eq ▸ hφ_meas.comp measurable_prodMk_left
      have hmap_eq : Measure.map f_e μE =
          fisherSnedecorMeasure p ((D - (d + p) + 1 : ℕ) : ℝ) := hfixed.map_eq
      have hpre : Prod.mk x ⁻¹' (φ ⁻¹' s) = f_e ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply hf_meas hs, hmap_eq]
    rw [hintegral, lintegral_const, measure_univ, mul_one]
  exact HasLaw.fun_comp ⟨hφ_meas.aemeasurable, hmap_prod⟩ hprod

/-- **Almost-sure positive definiteness of sample residual covariance (joint random design)**:
under the hypotheses of `hasLaw_multivariateRegressionPredStat_joint`,
`multivariateRegressionSampleCov (X ω) (Y ω)` is almost surely positive definite. -/
theorem ae_posDef_samplePredCov_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d p D : ℕ} (hd : d + p ≤ D)
    {S : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ} (hS : S.PosDef)
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P)
    (hw₀ : HasLaw w₀ (multivariateGaussian 0 S) P)
    (hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 S) P) :
    let X : Ω → Matrix (Fin d) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
    let Y : Ω → Matrix (Fin p) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
    ∀ᵐ ω ∂P, (multivariateRegressionSampleCov (X ω) (Y ω)).PosDef := by
  intro X Y
  let Sff := S.submatrix Sum.inl Sum.inl
  let Sdf := S.submatrix Sum.inr Sum.inl
  let M : Matrix (Fin p) (Fin d) ℝ := Sdf * Sff⁻¹
  have hSff : Sff.PosDef := hS.submatrix Sum.inl_injective
  have hScond : (regressionCondCov S).PosDef := posDef_regressionCondCov hS
  let X_all := jointPredictorStack w₀ W
  let E_all := jointResidualStack M w₀ W
  obtain ⟨hindep_XE, hX_law, hE_law⟩ :=
    joint_decomposition_indepFun hS w₀ W hindep hw₀ hW
  let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin D) × Fin d))
    ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ Sff)
  let μE := multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin D) × Fin p))
    ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ regressionCondCov S)
  let _ : IsProbabilityMeasure μX := inferInstance
  let _ : IsProbabilityMeasure μE := inferInstance
  have hprod : HasLaw (fun ω ↦ (X_all ω, E_all ω)) (μX.prod μE) P :=
    hindep_XE.hasLaw_prod hX_law hE_law
  let symmCov : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
      EuclideanSpace ℝ (Option (Fin D) × Fin p) →
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun xe ↦
      let Xm := extractDesignMatrix d D xe.1
      let Em := extractNoiseMatrix p D xe.2
      ⟨multivariateRegressionSampleCov Xm (M * Xm + Em),
        Matrix.isHermitian_iff_isSelfAdjoint.mp
          (multivariateRegressionSampleCov_isHermitian Xm (M * Xm + Em))⟩
  have hsymm_eq : (fun ω ↦ (⟨multivariateRegressionSampleCov (X ω) (Y ω),
      Matrix.isHermitian_iff_isSelfAdjoint.mp
        (multivariateRegressionSampleCov_isHermitian (X ω) (Y ω))⟩ :
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))) =
      fun ω ↦ symmCov (X_all ω, E_all ω) := by
    ext ω i j
    have hX_eq : extractDesignMatrix d D (X_all ω) = X ω := rfl
    have hY_eq :
        M * X ω + extractNoiseMatrix p D (E_all ω) = Y ω := by
      ext r k
      simp only [X, Y, Matrix.add_apply, Matrix.mul_apply, extractNoiseMatrix,
        Matrix.of_apply, E_all, jointResidualStack,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Option.elim_some]
      ring
    change (multivariateRegressionSampleCov (X ω) (Y ω)) i j =
      (multivariateRegressionSampleCov (extractDesignMatrix d D (X_all ω))
        (M * extractDesignMatrix d D (X_all ω) + extractNoiseMatrix p D (E_all ω))) i j
    rw [hX_eq, hY_eq]
  have hsymm_meas : Measurable symmCov := by
    refine Measurable.subtype_mk ?_
    have hXm : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦ extractDesignMatrix d D xe.1 :=
      (measurable_extractDesignMatrix d D).comp measurable_fst
    have hEm : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦ extractNoiseMatrix p D xe.2 :=
      (measurable_extractNoiseMatrix p D).comp measurable_snd
    have hXmT : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦ (extractDesignMatrix d D xe.1)ᵀ :=
      Matrix.measurable_iff.mpr fun _ _ ↦ hXm.eval_matrix
    have hYm : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦
        M * extractDesignMatrix d D xe.1 + extractNoiseMatrix p D xe.2 :=
      measurable_matrix_add (measurable_matrix_mul measurable_const hXm) hEm
    have hYmT : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦
        (M * extractDesignMatrix d D xe.1 + extractNoiseMatrix p D xe.2)ᵀ :=
      Matrix.measurable_iff.mpr fun _ _ ↦ hYm.eval_matrix
    have hXXT : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦
        extractDesignMatrix d D xe.1 * (extractDesignMatrix d D xe.1)ᵀ :=
      measurable_matrix_mul hXm hXmT
    have hXXT_inv : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦
        (extractDesignMatrix d D xe.1 * (extractDesignMatrix d D xe.1)ᵀ)⁻¹ :=
      measurable_matrix_inv.comp hXXT
    have hproj : Measurable fun xe : EuclideanSpace ℝ (Option (Fin D) × Fin d) ×
        EuclideanSpace ℝ (Option (Fin D) × Fin p) ↦
        (1 : Matrix (Fin D) (Fin D) ℝ) -
          (extractDesignMatrix d D xe.1)ᵀ *
            (extractDesignMatrix d D xe.1 * (extractDesignMatrix d D xe.1)ᵀ)⁻¹ *
            extractDesignMatrix d D xe.1 :=
      measurable_matrix_sub measurable_const
        (measurable_matrix_mul (measurable_matrix_mul hXmT hXXT_inv) hXm)
    exact (measurable_matrix_mul (measurable_matrix_mul hYm hproj) hYmT).const_smul
      (1 / (D : ℝ))
  let posSet : Set (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
    {A | (A : Matrix (Fin p) (Fin p) ℝ).PosDef}
  have hpos_meas : MeasurableSet posSet := measurableSet_posDefMatrix p
  have hprod_ae : ∀ᵐ xe ∂(μX.prod μE), symmCov xe ∈ posSet := by
    rw [ae_iff, show {a | symmCov a ∉ posSet} = (symmCov ⁻¹' posSet)ᶜ from rfl,
      Measure.prod_apply (hsymm_meas hpos_meas).compl]
    have hae_pos : ∀ᵐ x ∂μX,
        (extractDesignMatrix d D x * (extractDesignMatrix d D x)ᵀ).PosDef :=
      ae_posDef_design_mul_transpose (le_trans (Nat.le_add_right d p) hd) hSff
    obtain ⟨hE_indep_all, hE_law_all⟩ :=
      iIndepFun_unstack_of_hasLaw_kronecker (P := μE) hScond.posSemidef (HasLaw.id (μ := μE))
    let E_col : Fin D → EuclideanSpace ℝ (Option (Fin D) × Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun k e ↦ WithLp.toLp 2 fun j : Fin p ↦ e (some k, j)
    have hE_indep_fin : iIndepFun E_col μE :=
      hE_indep_all.precomp (Option.some_injective (α := Fin D))
    have hint0 : ∫⁻ x : EuclideanSpace ℝ (Option (Fin D) × Fin d),
        μE (Prod.mk x ⁻¹' (symmCov ⁻¹' posSet)ᶜ) ∂μX = 0 := by
      rw [← lintegral_zero (μ := μX)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_pos] with x hx
      have hfixed := ae_posDef_samplePredCov_of_posDef_mul_transpose (P := μE) hd hx hScond M
        E_col hE_indep_fin (fun k ↦ hE_law_all (some k))
      have hpre : Prod.mk x ⁻¹' (symmCov ⁻¹' posSet)ᶜ =
          {e : EuclideanSpace ℝ (Option (Fin D) × Fin p) |
            ¬ (multivariateRegressionSampleCov (extractDesignMatrix d D x)
              (M * extractDesignMatrix d D x + Matrix.of fun i k ↦ E_col k e i)).PosDef} :=
        rfl
      rw [hpre, ← ae_iff]
      exact hfixed
    exact hint0
  have hcomp_law : HasLaw (fun ω ↦ symmCov (X_all ω, E_all ω))
      ((μX.prod μE).map symmCov) P :=
    HasLaw.fun_comp (Y := symmCov) (X := fun ω ↦ (X_all ω, E_all ω))
      ⟨hsymm_meas.aemeasurable, rfl⟩ hprod
  have hae_final : ∀ᵐ ω ∂P, symmCov (X_all ω, E_all ω) ∈ posSet :=
    (hcomp_law.ae_iff hpos_meas.mem).mpr
      ((ae_map_iff hsymm_meas.aemeasurable hpos_meas).mpr hprod_ae)
  filter_upwards [hae_final] with ω hω
  have heq := congrArg (Subtype.val : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
    Matrix (Fin p) (Fin p) ℝ) (congrFun hsymm_eq ω)
  dsimp only [posSet, Set.mem_ofPred_eq] at hω
  rwa [← heq] at hω

/-- **Joint random-design exact $(1 - \varepsilon)$ prediction ellipsoid coverage**:
under the hypotheses of `hasLaw_multivariateRegressionPredStat_joint`, for every
$\varepsilon \in (0, 1)$, the prediction ellipsoid has exact probability $1 - \varepsilon$. -/
theorem measureReal_multivariateRegressionPredEllipsoid_joint_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d p D : ℕ} (hp : 1 ≤ p) (hd : d + p ≤ D)
    {S : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ} (hS : S.PosDef)
    (w₀ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (W : Fin D → Ω → EuclideanSpace ℝ (Fin d ⊕ Fin p))
    (hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P)
    (hw₀ : HasLaw w₀ (multivariateGaussian 0 S) P)
    (hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 S) P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let X : Ω → Matrix (Fin d) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
    let Y : Ω → Matrix (Fin p) (Fin D) ℝ :=
      fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
    let x₀ : Ω → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ w₀ ω (Sum.inl i)
    let y₀ : Ω → EuclideanSpace ℝ (Fin p) :=
      fun ω ↦ WithLp.toLp 2 fun j : Fin p ↦ w₀ ω (Sum.inr j)
    P.real {ω | ⟪y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω),
        (multivariateRegressionSampleCov (X ω) (Y ω))⁻¹.toEuclideanLin
          (y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω))⟫ ≤
        ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) *
          (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫) *
          (TauCeti.Probability.fisherSnedecorMeasure p
            ((D - (d + p) + 1 : ℕ) : ℝ)).quantile (1 - ε)} = 1 - ε := by
  intro X Y x₀ y₀
  have hlaw := hasLaw_multivariateRegressionPredStat_joint hp hd hS w₀ W hindep hw₀ hW
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hden_pos : (0 : ℝ) < ((D - (d + p) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let μF := fisherSnedecorMeasure p ((D - (d + p) + 1 : ℕ) : ℝ)
  let _ : IsProbabilityMeasure μF := isProbabilityMeasure_fisherSnedecorMeasure hp_pos hden_pos
  let _ : NullSingletonClass μF := by
    dsimp [μF]
    rw [fisherSnedecorMeasure_eq_withDensity]
    infer_instance
  have hae_XXT := ae_posDef_sample_design_mul_transpose
    (le_trans (Nat.le_add_right d p) hd) hS w₀ W hindep hw₀ hW
  set q := μF.quantile (1 - ε)
  have hset_ae : {ω | ⟪y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω),
        (multivariateRegressionSampleCov (X ω) (Y ω))⁻¹.toEuclideanLin
          (y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω))⟫ ≤
        ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) *
          (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫) * q} =ᵐ[P]
      {ω | multivariateRegressionPredStat d p D (X ω) (Y ω) (x₀ ω) (y₀ ω) ≤ q} := by
    filter_upwards [hae_XXT] with ω hXXT
    exact mem_predEllipsoid_iff_predStat_le hp hd hXXT (Y ω) (x₀ ω) (y₀ ω) q
  rw [measureReal_congr hset_ae,
    hlaw.measureReal_eq (p := fun t : ℝ ↦ t ≤ q) measurableSet_Iic, Set.Iic_def, ← cdf_eq_real]
  exact Measure.cdf_quantile_of_noAtoms μF (sub_pos.mpr hε.2) (sub_lt_self 1 hε.1)

end JointCalibration

/-! ### 2. Two-Dimensional Witnesses and Under-Coverage Separations -/

section Witnesses

private lemma quantile_fisherSnedecor_two_two_three_quarters :
    (TauCeti.Probability.fisherSnedecorMeasure 2 2).quantile (3 / 4 : ℝ) = 3 := by
  have hu : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [quantile_fisherSnedecorMeasure (by norm_num) (by norm_num) hu]
  norm_num

private lemma quantile_fisherSnedecor_one_two_three_quarters :
    (TauCeti.Probability.fisherSnedecorMeasure 1 2).quantile (3 / 4 : ℝ) = 18 / 7 := by
  have hu : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [quantile_fisherSnedecorMeasure (by norm_num) (by norm_num) hu]
  norm_num

private lemma cdf_fisherSnedecor_two_two_of_pos {x : ℝ} (hx : 0 < x) :
    cdf (TauCeti.Probability.fisherSnedecorMeasure 2 2) x = x / (1 + x) := by
  rw [cdf_fisherSnedecorMeasure_eq (by norm_num) (by norm_num) x, ite_eq_right (not_le.mpr hx)]
  have harg : (2 : ℝ) * x / (2 + 2 * x) = x / (1 + x) := by
    have hden : (1 : ℝ) + x ≠ 0 := by linarith
    field_simp [hden]
  norm_num
  rw [harg]
  have h01 : x / (1 + x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  rw [regularizedIncompleteBeta_one_right one_pos h01.1 h01.2, Real.rpow_one]

private lemma exists_fin2_hotellingT2_witness_space :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Ω → EuclideanSpace ℝ (Fin 2))
      (W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
      IsProbabilityMeasure P ∧ IndepFun Z W P ∧
        HasLaw Z (multivariateGaussian 0 1) P ∧
        HasLaw W (TauCeti.Probability.nonsingularWishartMeasure (3 : ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) P := by
  let Ω := Option (Fin 3) → EuclideanSpace ℝ (Fin 2)
  let P : Measure Ω := Measure.pi fun _ : Option (Fin 3) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))
  let _ : IsProbabilityMeasure P := inferInstance
  let Z : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω none
  let V : Fin 3 → Ω → EuclideanSpace ℝ (Fin 2) := fun r ω ↦ ω (some r)
  let W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    fun ω ↦ wishartGram (fun r ↦ V r ω)
  have hpi : iIndepFun (fun (k : Option (Fin 3)) (ω : Ω) ↦ ω k) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ : HasLaw Z (multivariateGaussian 0 1) P := by
    simpa [Z, P, multivariateGaussian_zero_one] using
      (measurePreserving_eval
        (fun _ : Option (Fin 3) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) none).hasLaw
  have hV_law : ∀ r : Fin 3, HasLaw (V r) (multivariateGaussian 0 1) P := by
    intro r
    simpa [V, P, multivariateGaussian_zero_one] using
      (measurePreserving_eval
        (fun _ : Option (Fin 3) ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))) (some r)).hasLaw
  have hV_indep : iIndepFun V P := hpi.precomp (Option.some_injective (Fin 3))
  have hW : HasLaw W (nonsingularWishartMeasure (3 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) P := by
    simpa using hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
      (p := 2) (ν := 3) Matrix.PosDef.one (by norm_num) hV_law hV_indep
  have hZW : IndepFun Z W P := by
    have hdisj : Disjoint ({none} : Finset (Option (Fin 3))) {some 0, some 1, some 2} := by decide
    have hind_fin := hpi.indepFun_finset ({none} : Finset (Option (Fin 3)))
      {some 0, some 1, some 2} hdisj (fun _ ↦ measurable_pi_apply _)
    have hZ_meas : Measurable (fun f : ∀ _ : ({none} : Finset (Option (Fin 3))),
        EuclideanSpace ℝ (Fin 2) ↦ f ⟨none, by simp⟩) :=
      measurable_pi_apply _
    have hW_meas : Measurable (fun f : ∀ _ : ({some 0, some 1, some 2} : Finset (Option (Fin 3))),
        EuclideanSpace ℝ (Fin 2) ↦
        wishartGram (fun r : Fin 3 ↦ f ⟨some r, by fin_cases r <;> simp⟩)) :=
      measurable_wishartGram.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    exact hind_fin.comp hZ_meas hW_meas
  exact ⟨Ω, inferInstance, P, Z, W, inferInstance, hZW, hZ, hW⟩

private lemma exists_fin2_regression_witness_space :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (w₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
      (W : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)),
      IsProbabilityMeasure P ∧
        iIndepFun (fun k ↦ Option.elim k w₀ W) P ∧
        HasLaw w₀ (multivariateGaussian 0 1) P ∧
        (∀ k, HasLaw (W k) (multivariateGaussian 0 1) P) := by
  let Ω := Option (Fin 4) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)
  let P : Measure Ω := Measure.pi fun _ : Option (Fin 4) ↦ multivariateGaussian 0 1
  let _ : IsProbabilityMeasure P := inferInstance
  let w₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := fun ω ↦ ω none
  let W : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := fun k ω ↦ ω (some k)
  have hindep : iIndepFun (fun k ↦ Option.elim k w₀ W) P := by
    have hpi : iIndepFun (fun (k : Option (Fin 4)) (ω : Ω) ↦ ω k) P :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    refine hpi.congr fun k ↦ ae_of_all P fun ω ↦ ?_
    cases k <;> rfl
  have hw₀ : HasLaw w₀ (multivariateGaussian 0 1) P :=
    (measurePreserving_eval (fun _ : Option (Fin 4) ↦ multivariateGaussian 0 1) none).hasLaw
  have hW : ∀ k, HasLaw (W k) (multivariateGaussian 0 1) P :=
    fun k ↦
      (measurePreserving_eval (fun _ : Option (Fin 4) ↦ multivariateGaussian 0 1) (some k)).hasLaw
  exact ⟨Ω, inferInstance, P, w₀, W, inferInstance, hindep, hw₀, hW⟩

/-- **Two-dimensional Hotelling $T^2$ and multivariate regression calibration witness**:
there exist probability spaces for $p = 2, \nu = 3$ (Hotelling $T^2$) and $d = 1, p = 2, D = 4$
(multivariate Gaussian linear regression) at significance level $\varepsilon = 1/4$ where both
the Hotelling $T^2$ ellipsoid and the regression prediction ellipsoid achieve exact coverage
$1 - \varepsilon = 3/4$. -/
theorem exists_fin2_hotellingT2_and_regression_witness :
    (∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁)
        (Z : Ω₁ → EuclideanSpace ℝ (Fin 2))
        (W : Ω₁ → selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
      IsProbabilityMeasure P₁ ∧ IndepFun Z W P₁ ∧
        HasLaw Z (multivariateGaussian 0 1) P₁ ∧
        HasLaw W (TauCeti.Probability.nonsingularWishartMeasure (3 : ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) P₁ ∧
        P₁.real {ω | ⟪Z ω, (W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤ 3} =
          3 / 4) ∧
    (∃ (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂)
        (w₀ : Ω₂ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
        (W : Fin 4 → Ω₂ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)),
      IsProbabilityMeasure P₂ ∧
        iIndepFun (fun k ↦ Option.elim k w₀ W) P₂ ∧
        HasLaw w₀ (multivariateGaussian 0 1) P₂ ∧
        (∀ k, HasLaw (W k) (multivariateGaussian 0 1) P₂) ∧
        let X : Ω₂ → Matrix (Fin 1) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
        let Y : Ω₂ → Matrix (Fin 2) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
        let x₀ : Ω₂ → EuclideanSpace ℝ (Fin 1) :=
          fun ω ↦ WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i)
        let y₀ : Ω₂ → EuclideanSpace ℝ (Fin 2) :=
          fun ω ↦ WithLp.toLp 2 fun j : Fin 2 ↦ w₀ ω (Sum.inr j)
        P₂.real {ω | ⟪y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω),
            (multivariateRegressionSampleCov (X ω) (Y ω))⁻¹.toEuclideanLin
              (y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω))⟫ ≤
            12 * (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫)} = 3 / 4) := by
  constructor
  · obtain ⟨Ω₁, _, P₁, Z, W, _, hZW, hZ, hW⟩ := exists_fin2_hotellingT2_witness_space
    have hcov := measureReal_hotellingT2_le_eq (P := P₁) (p := 2) (ν := 3)
      (by norm_num) (by norm_num) Matrix.PosDef.one hZW hZ hW (ε := 1 / 4)
      ⟨by norm_num, by norm_num⟩
    have hdeg1 : (((3 : ℕ) : ℝ) - (2 : ℕ) + 1) = 2 := by norm_num
    rw [hdeg1] at hcov
    norm_num [quantile_fisherSnedecor_two_two_three_quarters] at hcov
    exact ⟨Ω₁, inferInstance, P₁, Z, W, inferInstance, hZW, hZ, hW, hcov⟩
  · obtain ⟨Ω₂, _, P₂, w₀, W, _, hindep, hw₀, hW⟩ := exists_fin2_regression_witness_space
    have hcov := measureReal_multivariateRegressionPredEllipsoid_joint_eq (P := P₂)
      (d := 1) (p := 2) (D := 4) (by norm_num) (by norm_num) Matrix.PosDef.one
      w₀ W hindep hw₀ hW (ε := 1 / 4) ⟨by norm_num, by norm_num⟩
    have hdeg2 : ((4 - (1 + 2) + 1 : ℕ) : ℝ) = 2 := by norm_num
    have h134 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    have hnum : ((4 : ℕ) : ℝ) * 2 / 2 = 4 := by norm_num
    rw [hdeg2, h134, quantile_fisherSnedecor_two_two_three_quarters, hnum] at hcov
    have h12 : ∀ ω, 4 * (1 + ⟪WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i),
        ((Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i)) *
          (Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i))ᵀ)⁻¹.toEuclideanLin
          (WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i))⟫) * 3 =
        12 * (1 + ⟪WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i),
        ((Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i)) *
          (Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i))ᵀ)⁻¹.toEuclideanLin
          (WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i))⟫) := fun _ ↦ by ring
    have hcov' : P₂.real {ω | ⟪(WithLp.toLp 2 fun j : Fin 2 ↦ w₀ ω (Sum.inr j)) -
        (multivariateRegressionOLS (Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i))
          (Matrix.of fun j (k : Fin 4) ↦ W k ω (Sum.inr j))).toEuclideanLin
          (WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i)),
        (multivariateRegressionSampleCov (Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i))
          (Matrix.of fun j (k : Fin 4) ↦ W k ω (Sum.inr j)))⁻¹.toEuclideanLin
          ((WithLp.toLp 2 fun j : Fin 2 ↦ w₀ ω (Sum.inr j)) -
            (multivariateRegressionOLS (Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i))
              (Matrix.of fun j (k : Fin 4) ↦ W k ω (Sum.inr j))).toEuclideanLin
              (WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i)))⟫ ≤
        12 * (1 + ⟪WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i),
          ((Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i)) *
            (Matrix.of fun i (k : Fin 4) ↦ W k ω (Sum.inl i))ᵀ)⁻¹.toEuclideanLin
            (WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i))⟫)} = 3 / 4 := by
      convert hcov using 3
      ext ω
      rw [h12 ω]
    exact ⟨Ω₂, inferInstance, P₂, w₀, W, inferInstance, hindep, hw₀, hW, hcov'⟩

/-- **Numerator-degree-of-freedom under-coverage witness**: in multivariate Gaussian linear
regression with $d = 1$ predictor, $p = 2$ responses, $D = 4$ samples, and $\varepsilon = 1/4$,
replacing the true $F_{p, D - (d + p) + 1} = F_{2, 2}$ quantile by the swapped
$F_{d, D - (d + p) + 1} = F_{1, 2}$ quantile yields exact coverage $18/25 < 3/4 = 1 - \varepsilon$.
-/
theorem exists_fin2_hotellingT2_naiveF_undercoverage_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (w₀ : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2))
      (W : Fin 4 → Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 2)),
      IsProbabilityMeasure P ∧
        iIndepFun (fun k ↦ Option.elim k w₀ W) P ∧
        HasLaw w₀ (multivariateGaussian 0 1) P ∧
        (∀ k, HasLaw (W k) (multivariateGaussian 0 1) P) ∧
        let X : Ω → Matrix (Fin 1) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
        let Y : Ω → Matrix (Fin 2) (Fin 4) ℝ :=
          fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
        let x₀ : Ω → EuclideanSpace ℝ (Fin 1) :=
          fun ω ↦ WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i)
        let y₀ : Ω → EuclideanSpace ℝ (Fin 2) :=
          fun ω ↦ WithLp.toLp 2 fun j : Fin 2 ↦ w₀ ω (Sum.inr j)
        let rNaive : ℝ := (4 * 2 / (4 - 3 + 1 : ℝ)) *
          (TauCeti.Probability.fisherSnedecorMeasure 1 2).quantile (1 - 1 / 4)
        P.real {ω | ⟪y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω),
            (multivariateRegressionSampleCov (X ω) (Y ω))⁻¹.toEuclideanLin
              (y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω))⟫ ≤
            rNaive * (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫)} = 18 / 25 ∧
        (18 / 25 : ℝ) < 1 - 1 / 4 := by
  obtain ⟨Ω, _, P, w₀, W, _, hindep, hw₀, hW⟩ := exists_fin2_regression_witness_space
  refine ⟨Ω, inferInstance, P, w₀, W, inferInstance, hindep, hw₀, hW, ?_, by norm_num⟩
  let X : Ω → Matrix (Fin 1) (Fin 4) ℝ := fun ω ↦ Matrix.of fun i k ↦ W k ω (Sum.inl i)
  let Y : Ω → Matrix (Fin 2) (Fin 4) ℝ := fun ω ↦ Matrix.of fun j k ↦ W k ω (Sum.inr j)
  let x₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 fun i : Fin 1 ↦ w₀ ω (Sum.inl i)
  let y₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 fun j : Fin 2 ↦ w₀ ω (Sum.inr j)
  let rNaive : ℝ := (4 * 2 / (4 - 3 + 1 : ℝ)) *
    (TauCeti.Probability.fisherSnedecorMeasure 1 2).quantile (1 - 1 / 4)
  have hlaw := hasLaw_multivariateRegressionPredStat_joint (P := P)
    (d := 1) (p := 2) (D := 4) (by norm_num) (by norm_num) Matrix.PosDef.one w₀ W hindep hw₀ hW
  have hrNaive_eq : rNaive = ((4 : ℕ) : ℝ) * (2 : ℕ) / ((4 - (1 + 2) + 1 : ℕ) : ℝ) * (18 / 7) := by
    dsimp [rNaive]
    norm_num [quantile_fisherSnedecor_one_two_three_quarters]
  have hae_XXT := ae_posDef_sample_design_mul_transpose (P := P)
    (d := 1) (p := 2) (D := 4) (by norm_num) Matrix.PosDef.one w₀ W hindep hw₀ hW
  have hset_ae : {ω | ⟪y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω),
        (multivariateRegressionSampleCov (X ω) (Y ω))⁻¹.toEuclideanLin
          (y₀ ω - (multivariateRegressionOLS (X ω) (Y ω)).toEuclideanLin (x₀ ω))⟫ ≤
        rNaive * (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫)} =ᵐ[P]
      {ω | multivariateRegressionPredStat 1 2 4 (X ω) (Y ω) (x₀ ω) (y₀ ω) ≤ 18 / 7} := by
    filter_upwards [hae_XXT] with ω hXXT
    have hcomm : rNaive * (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫) =
        ((4 : ℕ) : ℝ) * (2 : ℕ) / ((4 - (1 + 2) + 1 : ℕ) : ℝ) *
          (1 + ⟪x₀ ω, (X ω * (X ω)ᵀ)⁻¹.toEuclideanLin (x₀ ω)⟫) * (18 / 7) := by
      rw [hrNaive_eq]
      ring
    rw [hcomm]
    exact mem_predEllipsoid_iff_predStat_le
      (by norm_num) (by norm_num) hXXT (Y ω) (x₀ ω) (y₀ ω) (18 / 7)
  have hdeg : ((4 - (1 + 2) + 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [hdeg] at hlaw
  let _ : IsProbabilityMeasure (fisherSnedecorMeasure 2 2) :=
    isProbabilityMeasure_fisherSnedecorMeasure (by norm_num) (by norm_num)
  rw [measureReal_congr hset_ae,
    hlaw.measureReal_eq (p := fun t : ℝ ↦ t ≤ (18 / 7 : ℝ)) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, cdf_fisherSnedecor_two_two_of_pos (by norm_num)]
  norm_num

/-- **Asymptotic $\chi^2_p$ under-coverage witness**: for Hotelling's $T^2$ statistic with
$p = 2, \nu = 3, S = I_2$ at $\varepsilon = 1/4$, replacing the exact finite-sample threshold
$\frac{p}{\nu - p + 1} F_{p, \nu - p + 1}^{-1}(1 - \varepsilon) = 3$ by the asymptotic
chi-squared threshold $(\chi^2_2)^{-1}(3/4)$ produces strict under-coverage
($\le 14/19 < 3/4 = 1 - \varepsilon$). -/
theorem exists_fin2_hotellingT2_naiveChiSq_undercoverage_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Ω → EuclideanSpace ℝ (Fin 2))
      (W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
      IsProbabilityMeasure P ∧ IndepFun Z W P ∧
        HasLaw Z (multivariateGaussian 0 1) P ∧
        HasLaw W (TauCeti.Probability.nonsingularWishartMeasure (3 : ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
        P.real {ω | ⟪Z ω, (W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤
            (TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - 1 / 4)} ≤ 14 / 19 ∧
        (14 / 19 : ℝ) < 1 - 1 / 4 := by
  obtain ⟨Ω, _, P, Z, W, _, hZW, hZ, hW⟩ := exists_fin2_hotellingT2_witness_space
  refine ⟨Ω, inferInstance, P, Z, W, inferInstance, hZW, hZ, hW, ?_, by norm_num⟩
  have hlaw := hasLaw_hotellingT2_of_indep (P := P) (p := 2) (ν := 3)
    (by norm_num) (by norm_num) Matrix.PosDef.one hZW hZ hW
  have hq_chi : (chiSquaredMeasure 2).quantile (1 - 1 / 4) ≤ 14 / 5 := by
    have h134 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [h134, Measure.quantile_le_iff (chiSquaredMeasure 2) (by norm_num) (by norm_num),
      cdf_chiSquaredMeasure_eq (by norm_num) (14 / 5)]
    have hnorm : (2 : ℝ) / 2 = 1 := by norm_num
    rw [hnorm, regularizedGamma_one (by norm_num)]
    have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      exact h
    have hexp25 : (37 / 25 : ℝ) ≤ Real.exp (2 / 5) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      exact h
    have hexp75 : (4 : ℝ) < Real.exp (7 / 5) := by
      have h75 : Real.exp (7 / 5) = Real.exp 1 * Real.exp (2 / 5) := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    have hexp_neg : Real.exp (-(14 / 5 / 2 : ℝ)) < 1 / 4 := by
      have hneg : -(14 / 5 / 2 : ℝ) = -(7 / 5 : ℝ) := by norm_num
      have h4 : (1 / 4 : ℝ)⁻¹ < Real.exp (7 / 5) := by linarith
      rw [hneg, Real.exp_neg]
      exact (inv_lt_comm₀ (by positivity) (by norm_num)).mpr h4
    linarith
  have h22 : ((3 : ℕ) : ℝ) - (2 : ℕ) + 1 = 2 := by norm_num
  have hsub : {ω | ⟪Z ω, (W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤
        (chiSquaredMeasure 2).quantile (1 - 1 / 4)} ⊆
      {ω | (2 : ℝ) / ((2 : ℕ) : ℝ) *
        ⟪Z ω, (W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤ 14 / 5} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hhalf : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [hhalf]
    linarith
  let _ : IsProbabilityMeasure (fisherSnedecorMeasure 2 2) :=
    isProbabilityMeasure_fisherSnedecorMeasure (by norm_num) (by norm_num)
  calc P.real {ω | ⟪Z ω, (W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤
        (chiSquaredMeasure 2).quantile (1 - 1 / 4)}
      ≤ P.real {ω | (2 : ℝ) / ((2 : ℕ) : ℝ) *
          ⟪Z ω, (W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤ 14 / 5} :=
        measureReal_mono hsub
    _ = 14 / 19 := by
        rw [h22] at hlaw
        have h22' : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [h22'] at hlaw ⊢
        rw [hlaw.measureReal_eq (p := fun t : ℝ ↦ t ≤ (14 / 5 : ℝ)) measurableSet_Iic,
          Set.Iic_def, ← cdf_eq_real, cdf_fisherSnedecor_two_two_of_pos (by norm_num)]
        norm_num

end Witnesses

end ProbabilityTheory
