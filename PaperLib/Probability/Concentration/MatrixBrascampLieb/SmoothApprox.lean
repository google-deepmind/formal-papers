module

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Smooth Compactly Supported Approximation for Matrix-Weighted Poincaré Inequalities

This module develops the $L^2(M)$-convergence and smooth compactly supported approximation
machinery for matrix-weighted means, variances, and Poincaré inequalities on
`EuclideanSpace ℝ (Fin n)` with continuous integrable positive-definite matrix weights
`M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ`.

## Main results

- `PaperLib.ProbabilityTheory.tendsto_matrixWeightedMean_of_tendsto_L2`: $L^2(M)$-convergence of a
  sequence `fseq` to `f` implies convergence of the matrix-weighted means
  `matrixWeightedMean M Set.univ`.
- `PaperLib.ProbabilityTheory.tendsto_matrixWeightedVar_of_tendsto_L2`: $L^2(M)$-convergence of
  `fseq` to `f` implies convergence of the matrix-weighted variances
  `matrixWeightedVar M Set.univ`.
- `PaperLib.ProbabilityTheory.matrixWeightedVar_le_of_forall_contDiff_hasCompactSupport`:
  reduction of a matrix-weighted Poincaré inequality for all $C^1$ maps `f` with finite $L^2(M)$
  norm and Dirichlet energy to smooth ($C^\infty$) compactly supported test maps via radial cutoff
  and shrinking bump mollification.

## References

* D. Cordero-Erausquin, *On matrix-valued log-concavity and related Prékopa and Brascamp--Lieb
  inequalities* (2019), Advances in Mathematics 351, 96--116, Section 2,
  doi:10.1016/j.aim.2019.04.046.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19, Section
  5.3, doi:10.1090/gsm/019, ISBN 978-0-8218-4974-3.
* Nikhil Bansal, Yunbum Kook, *A simpler proof of the Matrix Spencer Theorem*, arXiv:2609.16100
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Matrix Real Filter ProbabilityTheory
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder NNReal Topology Pointwise Convolution

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pointwise and Integral Cauchy--Schwarz Helpers -/

private def entryCLM (d : ℕ) (a b : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change ‖A a b‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm A a b

private def coordEvalCLM (d : ℕ) (a : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj a

private lemma norm_dotProduct_mulVec_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    ‖u ⬝ᵥ (A *ᵥ v)‖ ≤ (d : ℝ) ^ 2 * ‖A‖ * ‖u‖ * ‖v‖ := by
  rw [Real.norm_eq_abs]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ a : Fin d, ∑ b : Fin d, u a * (A a b * v b)|
      ≤ ∑ a : Fin d, |∑ b : Fin d, u a * (A a b * v b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, |u a * (A a b * v b)| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin d, ∑ b : Fin d, ‖u a‖ * (‖A a b‖ * ‖v b‖) := by
        simp [abs_mul]
    _ ≤ ∑ _a : Fin d, ∑ _b : Fin d, ‖u‖ * (‖A‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        refine mul_le_mul (norm_le_pi_norm u a)
          (mul_le_mul (Matrix.norm_apply_le_l2_opNorm A a b) (norm_le_pi_norm v b)
            (norm_nonneg _) (norm_nonneg _))
          (by positivity) (norm_nonneg _)
    _ = (d : ℝ) ^ 2 * ‖A‖ * ‖u‖ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma dotProduct_mulVec_comm_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (u v : Fin d → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  simpa using hA.star_dotProduct_mulVec_comm u v

private lemma abs_dotProduct_mulVec_le_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v)) / 2 := by
  have hcomm := dotProduct_mulVec_comm_of_isHermitian hA.isHermitian v u
  have hsub : 0 ≤ (u - v) ⬝ᵥ (A *ᵥ (u - v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u - v)
  have hadd : 0 ≤ (u + v) ⬝ᵥ (A *ᵥ (u + v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u + v)
  have hsub' : (u - v) ⬝ᵥ (A *ᵥ (u - v)) =
      u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
    ring
  have hadd' : (u + v) ⬝ᵥ (A *ᵥ (u + v)) =
      u ⬝ᵥ (A *ᵥ u) + 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v) := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hcomm]
    ring
  rw [abs_le]
  constructor <;> linarith

private lemma dotProduct_mulVec_add_le_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    (u + v) ⬝ᵥ (A *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (A *ᵥ u)) + 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  have hcomm := dotProduct_mulVec_comm_of_isHermitian hA.isHermitian v u
  have hsub : 0 ≤ (u - v) ⬝ᵥ (A *ᵥ (u - v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u - v)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_sub, sub_dotProduct,
    dotProduct_sub, hcomm] at hsub ⊢
  linarith

private lemma aestronglyMeasurable_dotProduct_mulVec {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hM : AEStronglyMeasurable M volume)
    (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (fun g ↦ u g ⬝ᵥ (M g *ᵥ v g)) volume := by
  simp_rw [dotProduct, Matrix.mulVec]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦ ?_
  have hua : AEStronglyMeasurable (fun g ↦ u g a) volume :=
    (continuous_apply a).comp_aestronglyMeasurable hu
  have hMva : AEStronglyMeasurable (fun g ↦ ∑ b : Fin d, M g a b * v g b) volume := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_
    have hMab : AEStronglyMeasurable (fun g ↦ M g a b) volume :=
      (entryCLM d a b).continuous.comp_aestronglyMeasurable hM
    have hvb : AEStronglyMeasurable (fun g ↦ v g b) volume :=
      (continuous_apply b).comp_aestronglyMeasurable hv
    exact hMab.mul hvb
  exact hua.mul hMva

private lemma integrable_dotProduct_mulVec_of_integrable {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hM_meas : AEStronglyMeasurable M volume)
    (hM_pos : ∀ g, (M g).PosDef)
    (hu_meas : AEStronglyMeasurable u volume)
    (hv_meas : AEStronglyMeasurable v volume)
    (hu_int : Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ u g)) volume)
    (hv_int : Integrable (fun g ↦ v g ⬝ᵥ (M g *ᵥ v g)) volume) :
    Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ v g)) volume := by
  refine ((hu_int.fun_add hv_int).div_const 2).mono
    (aestronglyMeasurable_dotProduct_mulVec hM_meas hu_meas hv_meas) ?_
  refine Filter.Eventually.of_forall fun g ↦ ?_
  have hcs := abs_dotProduct_mulVec_le_of_posSemidef (hM_pos g).posSemidef (u g) (v g)
  have hnn : 0 ≤ (u g ⬝ᵥ (M g *ᵥ u g) + v g ⬝ᵥ (M g *ᵥ v g)) / 2 := by
    have hu_nn : 0 ≤ u g ⬝ᵥ (M g *ᵥ u g) := by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (u g)
    have hv_nn : 0 ≤ v g ⬝ᵥ (M g *ᵥ v g) := by
      simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (v g)
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hcs

private lemma integrable_sub_dotProduct_mulVec {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hM_meas : AEStronglyMeasurable M volume)
    (hM_pos : ∀ g, (M g).PosDef)
    (hu_meas : AEStronglyMeasurable u volume)
    (hv_meas : AEStronglyMeasurable v volume)
    (hu_int : Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ u g)) volume)
    (hv_int : Integrable (fun g ↦ v g ⬝ᵥ (M g *ᵥ v g)) volume) :
    Integrable (fun g ↦ (u g - v g) ⬝ᵥ (M g *ᵥ (u g - v g))) volume := by
  have huv_int := integrable_dotProduct_mulVec_of_integrable
    hM_meas hM_pos hu_meas hv_meas hu_int hv_int
  have h_eq : (fun g ↦ (u g - v g) ⬝ᵥ (M g *ᵥ (u g - v g))) =
      fun g ↦ u g ⬝ᵥ (M g *ᵥ u g) - 2 * (u g ⬝ᵥ (M g *ᵥ v g)) +
        v g ⬝ᵥ (M g *ᵥ v g) := by
    ext g
    have hcomm := dotProduct_mulVec_comm_of_isHermitian (hM_pos g).isHermitian (v g) (u g)
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
    ring
  rw [h_eq]
  exact (hu_int.sub (huv_int.const_mul 2)).add hv_int

private lemma sq_integral_dotProduct_mulVec_le {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hM_meas : AEStronglyMeasurable M volume)
    (hM_pos : ∀ g, (M g).PosDef)
    (hu_meas : AEStronglyMeasurable u volume)
    (hv_meas : AEStronglyMeasurable v volume)
    (hu_int : Integrable (fun g ↦ u g ⬝ᵥ (M g *ᵥ u g)) volume)
    (hv_int : Integrable (fun g ↦ v g ⬝ᵥ (M g *ᵥ v g)) volume) :
    (∫ g, u g ⬝ᵥ (M g *ᵥ v g)) ^ 2 ≤
      (∫ g, u g ⬝ᵥ (M g *ᵥ u g)) * (∫ g, v g ⬝ᵥ (M g *ᵥ v g)) := by
  have huv_int := integrable_dotProduct_mulVec_of_integrable
    hM_meas hM_pos hu_meas hv_meas hu_int hv_int
  have hquad_nn : ∀ t : ℝ,
      0 ≤ (∫ g, u g ⬝ᵥ (M g *ᵥ u g)) * (t * t) +
        (2 * ∫ g, u g ⬝ᵥ (M g *ᵥ v g)) * t + ∫ g, v g ⬝ᵥ (M g *ᵥ v g) := by
    intro t
    have h_eq :
        (fun g ↦ (t • u g + v g) ⬝ᵥ (M g *ᵥ (t • u g + v g))) =
          fun g ↦ (t * t) * (u g ⬝ᵥ (M g *ᵥ u g)) +
            (2 * t) * (u g ⬝ᵥ (M g *ᵥ v g)) + v g ⬝ᵥ (M g *ᵥ v g) := by
      ext g
      have hcomm := dotProduct_mulVec_comm_of_isHermitian (hM_pos g).isHermitian (v g) (u g)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hcomm]
      ring
    have h_int_poly :
        ∫ g, (t • u g + v g) ⬝ᵥ (M g *ᵥ (t • u g + v g)) =
          (∫ g, u g ⬝ᵥ (M g *ᵥ u g)) * (t * t) +
            (2 * ∫ g, u g ⬝ᵥ (M g *ᵥ v g)) * t + ∫ g, v g ⬝ᵥ (M g *ᵥ v g) := by
      rw [h_eq, integral_add ((hu_int.const_mul (t * t)).fun_add (huv_int.const_mul (2 * t)))
          hv_int,
        integral_add (hu_int.const_mul (t * t)) (huv_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
      ring
    rw [← h_int_poly]
    refine integral_nonneg fun g ↦ ?_
    simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (t • u g + v g)
  have hdisc := discrim_le_zero hquad_nn
  dsimp only [discrim] at hdisc
  linarith

/-! ### 2. Convergence of Matrix-Weighted Means and Variances in $L^2(M)$ -/

/-- If `fseq` converges to `f` in $L^2(M)$ on `ℝⁿ`, then `matrixWeightedMean M Set.univ (fseq k)`
converges to `matrixWeightedMean M Set.univ f`. -/
theorem tendsto_matrixWeightedMean_of_tendsto_L2
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume)
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hseq_meas : ∀ k, AEStronglyMeasurable (fseq k) volume)
    (hseq_int : ∀ k, Integrable (fun g ↦ fseq k g ⬝ᵥ (M g *ᵥ fseq k g)) volume)
    (hseq_tendsto :
      Tendsto (fun k ↦ ∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ matrixWeightedMean M Set.univ (fseq k))
      atTop (𝓝 (matrixWeightedMean M Set.univ f)) := by
  have hMf_int : Integrable (fun g ↦ M g *ᵥ f g) volume := by
    simpa [IntegrableOn] using integrableOn_mulVec_of_posSemidef M Set.univ f
      hM_int.integrableOn (fun g _ ↦ (hM_pos g).posSemidef) hf_meas.restrict
      hf_int.integrableOn
  have hMseq_int : ∀ k, Integrable (fun g ↦ M g *ᵥ fseq k g) volume := fun k ↦ by
    simpa [IntegrableOn] using integrableOn_mulVec_of_posSemidef M Set.univ (fseq k)
      hM_int.integrableOn (fun g _ ↦ (hM_pos g).posSemidef) (hseq_meas k).restrict
      (hseq_int k).integrableOn
  have h_int_tendsto :
      Tendsto (fun k ↦ ∫ g, M g *ᵥ fseq k g) atTop (𝓝 (∫ g, M g *ᵥ f g)) := by
    rw [tendsto_pi_nhds]
    intro a
    let ea : Fin d → ℝ := Pi.single a (1 : ℝ)
    have hea_int : Integrable (fun g ↦ ea ⬝ᵥ (M g *ᵥ ea)) volume := by
      have h_eq : (fun g ↦ ea ⬝ᵥ (M g *ᵥ ea)) = fun g ↦ M g a a := by
        ext g
        simp [ea, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h_eq]
      exact (entryCLM d a a).integrable_comp hM_int
    have h_coord_sq :
        ∀ k, ((∫ g, M g *ᵥ fseq k g) a - (∫ g, M g *ᵥ f g) a) ^ 2 ≤
          (∫ g, ea ⬝ᵥ (M g *ᵥ ea)) *
            ∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g)) := by
      intro k
      have hdiff_int := integrable_sub_dotProduct_mulVec hM_cont.aestronglyMeasurable hM_pos
        (hseq_meas k) hf_meas (hseq_int k) hf_int
      have hcs := sq_integral_dotProduct_mulVec_le hM_cont.aestronglyMeasurable hM_pos
        aestronglyMeasurable_const ((hseq_meas k).sub hf_meas) hea_int hdiff_int
      have h_lhs :
          (∫ g, ea ⬝ᵥ (M g *ᵥ (fseq k g - f g))) =
            (∫ g, M g *ᵥ fseq k g) a - (∫ g, M g *ᵥ f g) a := by
        have h_sub_eq :
            (fun g ↦ ea ⬝ᵥ (M g *ᵥ (fseq k g - f g))) =
              fun g ↦ (M g *ᵥ fseq k g) a - (M g *ᵥ f g) a := by
          ext g
          simp [ea, dotProduct, Pi.single_apply, mulVec_sub]
        have hca := (coordEvalCLM d a).integral_comp_comm (hMseq_int k)
        have hcb := (coordEvalCLM d a).integral_comp_comm hMf_int
        have hca' : (∫ g, (M g *ᵥ fseq k g) a) = (∫ g, M g *ᵥ fseq k g) a := hca
        have hcb' : (∫ g, (M g *ᵥ f g) a) = (∫ g, M g *ᵥ f g) a := hcb
        have hint_a : Integrable (fun g ↦ (M g *ᵥ fseq k g) a) volume :=
          (coordEvalCLM d a).integrable_comp (hMseq_int k)
        have hint_b : Integrable (fun g ↦ (M g *ᵥ f g) a) volume :=
          (coordEvalCLM d a).integrable_comp hMf_int
        rw [h_sub_eq, integral_sub hint_a hint_b, hca', hcb']
      simpa [h_lhs] using hcs
    have h_sq_zero :
        Tendsto (fun k ↦ ((∫ g, M g *ᵥ fseq k g) a - (∫ g, M g *ᵥ f g) a) ^ 2)
          atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k ↦ sq_nonneg _) h_coord_sq
      simpa using hseq_tendsto.const_mul (∫ g, ea ⬝ᵥ (M g *ᵥ ea))
    have h_sub_zero :
        Tendsto (fun k ↦ (∫ g, M g *ᵥ fseq k g) a - (∫ g, M g *ᵥ f g) a) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at h_sq_zero ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h_sq_zero (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hhk := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hhk
      rw [Real.dist_eq, sub_zero]
      exact (sq_lt_sq.mp hhk).trans_le (abs_of_pos hε).le
    simpa using h_sub_zero.add_const ((∫ g, M g *ᵥ f g) a)
  have hZ_cont : Continuous fun v : Fin d → ℝ ↦ (matrixWeightTotal M Set.univ)⁻¹ *ᵥ v :=
    (Matrix.mulVecLin (matrixWeightTotal M Set.univ)⁻¹).continuous_of_finiteDimensional
  have h_mean_tendsto := hZ_cont.continuousAt.tendsto.comp h_int_tendsto
  simpa [Function.comp_def, matrixWeightedMean_def, setIntegral_univ] using h_mean_tendsto

private lemma tendsto_integral_quad_of_tendsto_L2
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume)
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hseq_meas : ∀ k, AEStronglyMeasurable (fseq k) volume)
    (hseq_int : ∀ k, Integrable (fun g ↦ fseq k g ⬝ᵥ (M g *ᵥ fseq k g)) volume)
    (hseq_tendsto :
      Tendsto (fun k ↦ ∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ g, fseq k g ⬝ᵥ (M g *ᵥ fseq k g))
      atTop (𝓝 (∫ g, f g ⬝ᵥ (M g *ᵥ f g))) := by
  have h_cross_sq :
      ∀ k, (∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ f g)) ^ 2 ≤
        (∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g))) *
          (∫ g, f g ⬝ᵥ (M g *ᵥ f g)) := by
    intro k
    have hdiff_int := integrable_sub_dotProduct_mulVec hM_cont.aestronglyMeasurable hM_pos
      (hseq_meas k) hf_meas (hseq_int k) hf_int
    exact sq_integral_dotProduct_mulVec_le hM_cont.aestronglyMeasurable hM_pos
      ((hseq_meas k).sub hf_meas) hf_meas hdiff_int hf_int
  have h_cross_sq_zero :
      Tendsto (fun k ↦ (∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ f g)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ sq_nonneg _) h_cross_sq
    simpa using hseq_tendsto.mul_const (∫ g, f g ⬝ᵥ (M g *ᵥ f g))
  have h_cross_zero :
      Tendsto (fun k ↦ ∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ f g)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at h_cross_sq_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_cross_sq_zero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hhk := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hhk
    rw [Real.dist_eq, sub_zero]
    exact (sq_lt_sq.mp hhk).trans_le (abs_of_pos hε).le
  have h_expand :
      ∀ k, (∫ g, fseq k g ⬝ᵥ (M g *ᵥ fseq k g)) =
        (∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g))) +
          2 * (∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ f g)) +
          ∫ g, f g ⬝ᵥ (M g *ᵥ f g) := by
    intro k
    have hsub_meas : AEStronglyMeasurable (fun g ↦ fseq k g - f g) volume :=
      (hseq_meas k).sub hf_meas
    have hdiff_int := integrable_sub_dotProduct_mulVec hM_cont.aestronglyMeasurable hM_pos
      (hseq_meas k) hf_meas (hseq_int k) hf_int
    have hcross_int := integrable_dotProduct_mulVec_of_integrable hM_cont.aestronglyMeasurable
      hM_pos hsub_meas hf_meas hdiff_int hf_int
    have h_pt :
        (fun g ↦ fseq k g ⬝ᵥ (M g *ᵥ fseq k g)) =
          fun g ↦ (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g)) +
            2 * ((fseq k g - f g) ⬝ᵥ (M g *ᵥ f g)) + f g ⬝ᵥ (M g *ᵥ f g) := by
      ext g
      have hcomm := dotProduct_mulVec_comm_of_isHermitian (hM_pos g).isHermitian
        (f g) (fseq k g - f g)
      have hsub : fseq k g = (fseq k g - f g) + f g := (sub_add_cancel _ _).symm
      conv_lhs => rw [hsub]
      simp only [mulVec_add, add_dotProduct, dotProduct_add, hcomm]
      ring
    rw [h_pt, integral_add (hdiff_int.fun_add (hcross_int.const_mul 2)) hf_int,
      integral_add hdiff_int (hcross_int.const_mul 2), integral_const_mul]
  simp_rw [h_expand]
  have h_sum := (hseq_tendsto.add (h_cross_zero.const_mul 2)).add_const
    (∫ g, f g ⬝ᵥ (M g *ᵥ f g))
  simpa using h_sum

/-- If `fseq` converges to `f` in $L^2(M)$ on `ℝⁿ`, then `matrixWeightedVar M Set.univ (fseq k)`
converges to `matrixWeightedVar M Set.univ f`. -/
theorem tendsto_matrixWeightedVar_of_tendsto_L2
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume)
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hseq_meas : ∀ k, AEStronglyMeasurable (fseq k) volume)
    (hseq_int : ∀ k, Integrable (fun g ↦ fseq k g ⬝ᵥ (M g *ᵥ fseq k g)) volume)
    (hseq_tendsto :
      Tendsto (fun k ↦ ∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ matrixWeightedVar M Set.univ (fseq k))
      atTop (𝓝 (matrixWeightedVar M Set.univ f)) := by
  have h_quad := tendsto_integral_quad_of_tendsto_L2 hM_cont hM_pos hf_meas hf_int
    hseq_meas hseq_int hseq_tendsto
  have h_mean := tendsto_matrixWeightedMean_of_tendsto_L2 hM_cont hM_pos hM_int
    hf_meas hf_int hseq_meas hseq_int hseq_tendsto
  let Z := matrixWeightTotal M Set.univ
  have h_quad_cont : Continuous fun m : Fin d → ℝ ↦ m ⬝ᵥ (Z *ᵥ m) :=
    continuous_id.dotProduct
      ((Matrix.mulVecLin Z).continuous_of_finiteDimensional.comp continuous_id)
  have h_mean_quad :
      Tendsto (fun k ↦ matrixWeightedMean M Set.univ (fseq k) ⬝ᵥ
          (Z *ᵥ matrixWeightedMean M Set.univ (fseq k)))
        atTop (𝓝 (matrixWeightedMean M Set.univ f ⬝ᵥ (Z *ᵥ matrixWeightedMean M Set.univ f))) :=
    h_quad_cont.continuousAt.tendsto.comp h_mean
  have h_var_f :
      matrixWeightedVar M Set.univ f =
        (∫ g, f g ⬝ᵥ (M g *ᵥ f g)) -
          matrixWeightedMean M Set.univ f ⬝ᵥ (Z *ᵥ matrixWeightedMean M Set.univ f) := by
    simpa [Z, setIntegral_univ] using matrixWeightedVar_eq_sub M Set.univ f hM_int.integrableOn
      (fun g _ ↦ hM_pos g) hf_meas.restrict hf_int.integrableOn
  have h_var_seq :
      ∀ k, matrixWeightedVar M Set.univ (fseq k) =
        (∫ g, fseq k g ⬝ᵥ (M g *ᵥ fseq k g)) -
          matrixWeightedMean M Set.univ (fseq k) ⬝ᵥ
            (Z *ᵥ matrixWeightedMean M Set.univ (fseq k)) := fun k ↦ by
    simpa [Z, setIntegral_univ] using matrixWeightedVar_eq_sub M Set.univ (fseq k)
      hM_int.integrableOn (fun g _ ↦ hM_pos g) (hseq_meas k).restrict (hseq_int k).integrableOn
  simp_rw [h_var_seq, h_var_f]
  exact h_quad.sub h_mean_quad

/-! ### 3. Compactly Supported $C^1$ Approximation by Mollification -/

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_bound_of_continuous_hasCompactSupport {n : ℕ} {E : Type*}
    [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin n) → E}
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hg_cpt.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private lemma norm_single_one_le {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  simp

private lemma integrable_quad_of_continuous_hasCompactSupport {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M)
    {h : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hh_cont : Continuous h) (hh_cpt : HasCompactSupport h) :
    Integrable (fun g ↦ h g ⬝ᵥ (M g *ᵥ h g)) volume := by
  refine (hh_cont.dotProduct (hM_cont.matrix_mulVec hh_cont)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact hh_cpt.isCompact fun g hg ↦ ?_
  by_contra hnot
  have h0 : h g = 0 := image_eq_zero_of_notMem_tsupport hnot
  exact hg (by simp [h0])

private lemma matrixWeightedVar_le_of_contDiff_hasCompactSupport
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {C : ℝ}
    (h_smooth : ∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        matrixWeightedVar M Set.univ φ ≤ C * ∫ g, ∑ i : Fin n,
          fderiv ℝ φ g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1)))
    {h : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hh_diff : ContDiff ℝ 1 h)
    (hh_cpt : HasCompactSupport h) :
    matrixWeightedVar M Set.univ h ≤ C * ∫ g, ∑ i : Fin n,
      fderiv ℝ h g (EuclideanSpace.single i 1) ⬝ᵥ
        (M g *ᵥ fderiv ℝ h g (EuclideanSpace.single i 1)) := by
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ ContDiffBump.shrinking one_pos m
  let hseq : ℕ → EuclideanSpace ℝ (Fin n) → Fin d → ℝ :=
    fun m ↦ (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1 + tsupport h
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 1).add hh_cpt.isCompact
  have hh_sub_K : tsupport h ⊆ K := by
    intro x hx
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, x, hx, zero_add x⟩
  have hseq_sub_K : ∀ m, tsupport (hseq m) ⊆ K := by
    intro m
    have hrOut : (ρ m).rOut ≤ 1 := by
      rw [ContDiffBump.rOut_shrinking one_pos m]
      exact div_le_self zero_le_one (by norm_num)
    exact (ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (ρ m)).trans
      (Set.add_subset_add_right (Metric.closedBall_subset_closedBall hrOut))
  have hseq_diff : ∀ m, ContDiff ℝ ∞ (hseq m) := fun m ↦
    (ρ m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ m).contDiff_normed (n := (⊤ : ℕ∞))) hh_diff.continuous.locallyIntegrable
  have hseq_cpt : ∀ m, HasCompactSupport (hseq m) := fun m ↦
    (ρ m).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hh_cpt
  have hseq_int : ∀ m, Integrable (fun g ↦ hseq m g ⬝ᵥ (M g *ᵥ hseq m g)) volume := fun m ↦
    integrable_quad_of_continuous_hasCompactSupport hM_cont (hseq_diff m).continuous (hseq_cpt m)
  have hh_int : Integrable (fun g ↦ h g ⬝ᵥ (M g *ᵥ h g)) volume :=
    integrable_quad_of_continuous_hasCompactSupport hM_cont hh_diff.continuous hh_cpt
  obtain ⟨BM0, hBM0⟩ := hK_cpt.exists_bound_of_continuousOn hM_cont.continuousOn
  let BM : ℝ := max BM0 0
  have hBM : ∀ g ∈ K, ‖M g‖ ≤ BM := fun g hg ↦ (hBM0 g hg).trans (le_max_left _ _)
  obtain ⟨BH, hBH_nn, hBH⟩ := exists_bound_of_continuous_hasCompactSupport
    hh_diff.continuous hh_cpt
  have h_rOut_tendsto : Tendsto (fun m ↦ (ρ m).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have h_l2_tendsto :
      Tendsto (fun m ↦ ∫ g, (hseq m g - h g) ⬝ᵥ (M g *ᵥ (hseq m g - h g))) atTop (𝓝 0) := by
    let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
      K.indicator fun _ ↦ (d : ℝ) ^ 2 * BM * (2 * BH) ^ 2
    have hbound_int : Integrable bound volume :=
      (integrable_indicator_iff hK_cpt.measurableSet).mpr
        (integrableOn_const hK_cpt.measure_lt_top.ne)
    have h_dct :
        Tendsto (fun m ↦ ∫ g, (hseq m g - h g) ⬝ᵥ (M g *ᵥ (hseq m g - h g)))
          atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) bound ?_
        hbound_int ?_ ?_
      · intro m
        exact (aestronglyMeasurable_dotProduct_mulVec hM_cont.aestronglyMeasurable
          ((hseq_diff m).continuous.aestronglyMeasurable.sub
            hh_diff.continuous.aestronglyMeasurable)
          ((hseq_diff m).continuous.aestronglyMeasurable.sub
            hh_diff.continuous.aestronglyMeasurable))
      · intro m
        refine Filter.Eventually.of_forall fun g ↦ ?_
        by_cases hg : g ∈ K
        · dsimp only [bound]
          rw [Set.indicator_of_mem hg]
          have h1 : ‖hseq m g‖ ≤ BH :=
            ContDiffBump.norm_normed_convolution_le (ρ m) (Filter.Eventually.of_forall hBH) g
          have hdiff_norm : ‖hseq m g - h g‖ ≤ 2 * BH := by
            calc ‖hseq m g - h g‖
                ≤ ‖hseq m g‖ + ‖h g‖ := norm_sub_le _ _
              _ ≤ BH + BH := add_le_add h1 (hBH g)
              _ = 2 * BH := by ring
          calc ‖(hseq m g - h g) ⬝ᵥ (M g *ᵥ (hseq m g - h g))‖
              ≤ (d : ℝ) ^ 2 * ‖M g‖ * ‖hseq m g - h g‖ * ‖hseq m g - h g‖ :=
                norm_dotProduct_mulVec_le (M g) _ _
            _ ≤ (d : ℝ) ^ 2 * BM * (2 * BH) * (2 * BH) := by
                refine mul_le_mul (mul_le_mul
                  (mul_le_mul_of_nonneg_left (hBM g hg) (by positivity))
                  hdiff_norm (norm_nonneg _) (by positivity))
                  hdiff_norm (norm_nonneg _) (by positivity)
            _ = (d : ℝ) ^ 2 * BM * (2 * BH) ^ 2 := by ring
        · have h0m : hseq m g = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ hg (hseq_sub_K m hmem)
          have h0 : h g = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ hg (hh_sub_K hmem)
          simp [bound, hg, h0m, h0]
      · refine Filter.Eventually.of_forall fun g ↦ ?_
        have hpt : Tendsto (fun m ↦ hseq m g) atTop (𝓝 (h g)) :=
          ContDiffBump.convolution_tendsto_right_of_continuous h_rOut_tendsto hh_diff.continuous g
        have hzero : Tendsto (fun m ↦ (hseq m g - h g) ⬝ᵥ (M g *ᵥ (hseq m g - h g)))
            atTop (𝓝 ((h g - h g) ⬝ᵥ (M g *ᵥ (h g - h g)))) :=
          ((continuous_id.sub continuous_const).dotProduct
            (continuous_const.matrix_mulVec
              (continuous_id.sub continuous_const))).continuousAt.tendsto.comp hpt
        simpa using hzero
    simpa using h_dct
  have h_var_tendsto :
      Tendsto (fun m ↦ matrixWeightedVar M Set.univ (hseq m))
        atTop (𝓝 (matrixWeightedVar M Set.univ h)) :=
    tendsto_matrixWeightedVar_of_tendsto_L2 hM_cont hM_pos hM_int
      hh_diff.continuous.aestronglyMeasurable hh_int
      (fun m ↦ (hseq_diff m).continuous.aestronglyMeasurable) hseq_int h_l2_tendsto
  have hdh_cont : ∀ i : Fin n, Continuous fun g ↦ fderiv ℝ h g (EuclideanSpace.single i 1) :=
    fun i ↦ (hh_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdh_cpt : ∀ i : Fin n,
      HasCompactSupport fun g ↦ fderiv ℝ h g (EuclideanSpace.single i 1) := fun i ↦
    (hh_cpt.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ ↦ L (EuclideanSpace.single i 1))
      (by simp)
  have hdh_bound : ∃ BD : ℝ, 0 ≤ BD ∧
      ∀ (i : Fin n) (g : EuclideanSpace ℝ (Fin n)),
        ‖fderiv ℝ h g (EuclideanSpace.single i 1)‖ ≤ BD := by
    have hf_cont : Continuous (fderiv ℝ h) := hh_diff.continuous_fderiv one_ne_zero
    obtain ⟨BD, hBD_nn, hBD⟩ :=
      exists_bound_of_continuous_hasCompactSupport hf_cont (hh_cpt.fderiv ℝ)
    refine ⟨BD, hBD_nn, fun i g ↦ ?_⟩
    calc ‖fderiv ℝ h g (EuclideanSpace.single i 1)‖
        ≤ ‖fderiv ℝ h g‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ BD * 1 := mul_le_mul (hBD g) (norm_single_one_le i) (norm_nonneg _) hBD_nn
      _ = BD := mul_one BD
  obtain ⟨BD, hBD_nn, hBD⟩ := hdh_bound
  have h_deriv_eq : ∀ (m : ℕ) (i : Fin n) (g : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (hseq m) g (EuclideanSpace.single i 1) =
        ((ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y ↦ fderiv ℝ h y (EuclideanSpace.single i 1)) g :=
    fun m i g ↦ hh_cpt.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ m).continuous_normed.locallyIntegrable hh_diff g (EuclideanSpace.single i 1)
  have h_dirichlet_tendsto :
      Tendsto (fun m ↦ ∫ g, ∑ i : Fin n,
        fderiv ℝ (hseq m) g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ (hseq m) g (EuclideanSpace.single i 1)))
        atTop (𝓝 (∫ g, ∑ i : Fin n,
          fderiv ℝ h g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ h g (EuclideanSpace.single i 1)))) := by
    let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
      K.indicator fun _ ↦ (n : ℝ) * ((d : ℝ) ^ 2 * BM * BD ^ 2)
    have hbound_int : Integrable bound volume :=
      (integrable_indicator_iff hK_cpt.measurableSet).mpr
        (integrableOn_const hK_cpt.measure_lt_top.ne)
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro m
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hm_cont : Continuous fun g ↦ fderiv ℝ (hseq m) g (EuclideanSpace.single i 1) :=
        (((hseq_diff m).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (hm_cont.dotProduct (hM_cont.matrix_mulVec hm_cont)).aestronglyMeasurable
    · intro m
      refine Filter.Eventually.of_forall fun g ↦ ?_
      by_cases hg : g ∈ K
      · dsimp only [bound]
        rw [Set.indicator_of_mem hg]
        calc ‖∑ i : Fin n, fderiv ℝ (hseq m) g (EuclideanSpace.single i 1) ⬝ᵥ
              (M g *ᵥ fderiv ℝ (hseq m) g (EuclideanSpace.single i 1))‖
            ≤ ∑ i : Fin n, ‖fderiv ℝ (hseq m) g (EuclideanSpace.single i 1) ⬝ᵥ
                (M g *ᵥ fderiv ℝ (hseq m) g (EuclideanSpace.single i 1))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i : Fin n, (d : ℝ) ^ 2 * BM * BD ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hdi_norm : ‖fderiv ℝ (hseq m) g (EuclideanSpace.single i 1)‖ ≤ BD := by
                rw [h_deriv_eq m i g]
                exact ContDiffBump.norm_normed_convolution_le (ρ m)
                  (Filter.Eventually.of_forall (hBD i)) g
              calc ‖fderiv ℝ (hseq m) g (EuclideanSpace.single i 1) ⬝ᵥ
                    (M g *ᵥ fderiv ℝ (hseq m) g (EuclideanSpace.single i 1))‖
                  ≤ (d : ℝ) ^ 2 * ‖M g‖ *
                      ‖fderiv ℝ (hseq m) g (EuclideanSpace.single i 1)‖ *
                      ‖fderiv ℝ (hseq m) g (EuclideanSpace.single i 1)‖ :=
                    norm_dotProduct_mulVec_le (M g) _ _
                _ ≤ (d : ℝ) ^ 2 * BM * BD * BD := by
                    refine mul_le_mul (mul_le_mul
                      (mul_le_mul_of_nonneg_left (hBM g hg) (by positivity))
                      hdi_norm (norm_nonneg _) (by positivity))
                      hdi_norm (norm_nonneg _) (by positivity)
                _ = (d : ℝ) ^ 2 * BM * BD ^ 2 := by ring
          _ = (n : ℝ) * ((d : ℝ) ^ 2 * BM * BD ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      · have h0m : fderiv ℝ (hseq m) g = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hg (hseq_sub_K m hmem)).fderiv_eq.trans
            (fderiv_const_apply 0)
        simp [bound, hg, h0m]
    · refine Filter.Eventually.of_forall fun g ↦ ?_
      refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
      have hpt :
          Tendsto (fun m ↦ fderiv ℝ (hseq m) g (EuclideanSpace.single i 1))
            atTop (𝓝 (fderiv ℝ h g (EuclideanSpace.single i 1))) := by
        simp_rw [h_deriv_eq]
        exact ContDiffBump.convolution_tendsto_right_of_continuous h_rOut_tendsto (hdh_cont i) g
      exact (continuous_id.dotProduct
        (continuous_const.matrix_mulVec continuous_id)).continuousAt.tendsto.comp hpt
  exact le_of_tendsto_of_tendsto h_var_tendsto (h_dirichlet_tendsto.const_mul C)
    (Filter.Eventually.of_forall fun m ↦ h_smooth (hseq m) (hseq_diff m) (hseq_cpt m))

/-! ### 4. Reduction to Smooth Compactly Supported Functions -/

/-- If a matrix-weighted Poincaré inequality holds for all $C^\infty$ compactly supported maps on
`EuclideanSpace ℝ (Fin n)`, then it extends to every $C^1$ map `f` whose weighted quadratic form
and Dirichlet energy are integrable. -/
theorem matrixWeightedVar_le_of_forall_contDiff_hasCompactSupport
    {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : Continuous M)
    (hM_pos : ∀ g, (M g).PosDef)
    (hM_int : Integrable M volume)
    {C : ℝ} (hC : 0 ≤ C)
    (h_smooth : ∀ φ : EuclideanSpace ℝ (Fin n) → Fin d → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        matrixWeightedVar M Set.univ φ ≤ C * ∫ g, ∑ i : Fin n,
          fderiv ℝ φ g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ φ g (EuclideanSpace.single i 1)))
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hf_int : Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) volume)
    (hgrad_int : Integrable (fun g ↦ ∑ i : Fin n,
      fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
        (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) volume) :
    matrixWeightedVar M Set.univ f ≤ C * ∫ g, ∑ i : Fin n,
      fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
        (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  let scale : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun k ↦ ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  let χ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k g ↦ b (scale k g)
  let fseq : ℕ → EuclideanSpace ℝ (Fin n) → Fin d → ℝ := fun k g ↦ χ k g • f g
  have hχ_diff : ∀ k, ContDiff ℝ 1 (χ k) := fun k ↦
    (b.contDiff (n := (1 : ℕ∞))).comp (scale k).contDiff
  have hχ_cpt : ∀ k, HasCompactSupport (χ k) := by
    intro k
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1))) fun g hg ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdist : b.rOut ≤ dist (scale k g) 0 := by
      rw [dist_zero_right]
      change (2 : ℝ) ≤ ‖((k : ℝ) + 1)⁻¹ • g‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      exact (le_inv_mul_iff₀ hk_pos).mpr (by linarith)
    exact hg (b.zero_of_le_dist hdist)
  have hfseq_diff : ∀ k, ContDiff ℝ 1 (fseq k) := fun k ↦ (hχ_diff k).smul hf_diff
  have hfseq_cpt : ∀ k, HasCompactSupport (fseq k) := fun k ↦ (hχ_cpt k).smul_right
  have hfseq_int : ∀ k, Integrable (fun g ↦ fseq k g ⬝ᵥ (M g *ᵥ fseq k g)) volume := fun k ↦
    integrable_quad_of_continuous_hasCompactSupport hM_cont (hfseq_diff k).continuous
      (hfseq_cpt k)
  have hχ_one : ∀ g, ∀ᶠ k in atTop, χ k g = 1 := by
    intro g
    have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ‖g‖) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖g‖)
    filter_upwards [htend.eventually (ge_mem_nhds one_pos)] with k hk
    refine b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖((k : ℝ) + 1)⁻¹ • g‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact hk
  have hχ_tendsto : ∀ g, Tendsto (fun k ↦ χ k g) atTop (𝓝 1) := fun g ↦
    tendsto_const_nhds.congr' ((hχ_one g).mono fun _ hk ↦ hk.symm)
  have h_l2_tendsto :
      Tendsto (fun k ↦ ∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g))) atTop (𝓝 0) := by
    have h_dct :
        Tendsto (fun k ↦ ∫ g, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g)))
          atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g))
        (fun k ↦ aestronglyMeasurable_dotProduct_mulVec hM_cont.aestronglyMeasurable
          ((hfseq_diff k).continuous.aestronglyMeasurable.sub
            hf_diff.continuous.aestronglyMeasurable)
          ((hfseq_diff k).continuous.aestronglyMeasurable.sub
            hf_diff.continuous.aestronglyMeasurable))
        hf_int ?_ ?_
      · intro k
        refine Filter.Eventually.of_forall fun g ↦ ?_
        have h_eq : (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g)) =
            (χ k g - 1) ^ 2 * (f g ⬝ᵥ (M g *ᵥ f g)) := by
          have hv : fseq k g - f g = (χ k g - 1) • f g := by
            simp [fseq, sub_smul]
          rw [hv, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        have h_f_nn : 0 ≤ f g ⬝ᵥ (M g *ᵥ f g) := by
          simpa using (hM_pos g).posSemidef.dotProduct_mulVec_nonneg (f g)
        have h_sq_le : (χ k g - 1) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ χ k g := b.nonneg
          have h1 : χ k g ≤ 1 := b.le_one
          nlinarith
        rw [h_eq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h_f_nn)]
        exact mul_le_of_le_one_left h_f_nn h_sq_le
      · refine Filter.Eventually.of_forall fun g ↦ ?_
        have h_eq : ∀ k, (fseq k g - f g) ⬝ᵥ (M g *ᵥ (fseq k g - f g)) =
            (χ k g - 1) ^ 2 * (f g ⬝ᵥ (M g *ᵥ f g)) := fun k ↦ by
          have hv : fseq k g - f g = (χ k g - 1) • f g := by
            simp [fseq, sub_smul]
          rw [hv, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        simp_rw [h_eq]
        have ht := (((hχ_tendsto g).sub_const 1).pow 2).mul_const (f g ⬝ᵥ (M g *ᵥ f g))
        simpa using ht
    simpa using h_dct
  have h_var_tendsto :
      Tendsto (fun k ↦ matrixWeightedVar M Set.univ (fseq k))
        atTop (𝓝 (matrixWeightedVar M Set.univ f)) :=
    tendsto_matrixWeightedVar_of_tendsto_L2 hM_cont hM_pos hM_int
      hf_diff.continuous.aestronglyMeasurable hf_int
      (fun k ↦ (hfseq_diff k).continuous.aestronglyMeasurable) hfseq_int h_l2_tendsto
  obtain ⟨B0, hB0_nn, hB0⟩ := exists_bound_of_continuous_hasCompactSupport
    ((b.contDiff (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero) (b.hasCompactSupport.fderiv ℝ)
  have hχ_fderiv : ∀ k g,
      fderiv ℝ (χ k) g = ((k : ℝ) + 1)⁻¹ • fderiv ℝ b (scale k g) := by
    intro k g
    have hb_has : HasFDerivAt b (fderiv ℝ b (scale k g)) (scale k g) :=
      ((b.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hcomp := hb_has.comp g (scale k).hasFDerivAt
    have h_eq : χ k = ↑b ∘ ⇑(scale k) := rfl
    rw [h_eq, hcomp.fderiv]
    ext v
    simp [scale]
  have hχ_fderiv_norm : ∀ k g, ‖fderiv ℝ (χ k) g‖ ≤ B0 / ((k : ℝ) + 1) := by
    intro k g
    rw [hχ_fderiv k g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hB0 (scale k g)) (inv_nonneg.mpr (by positivity))
  have hfseq_fderiv_apply : ∀ k g (i : Fin n),
      fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) =
        fderiv ℝ (χ k) g (EuclideanSpace.single i 1) • f g +
          χ k g • fderiv ℝ f g (EuclideanSpace.single i 1) := by
    intro k g i
    have h1 : DifferentiableAt ℝ (χ k) g := (hχ_diff k).differentiable one_ne_zero g
    have h2 : DifferentiableAt ℝ f g := hf_diff.differentiable one_ne_zero g
    have h_eq : fseq k = χ k • f := rfl
    rw [h_eq, fderiv_smul h1 h2]
    simp [add_comm]
  have h_dirichlet_tendsto :
      Tendsto (fun k ↦ ∫ g, ∑ i : Fin n,
        fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1)))
        atTop (𝓝 (∫ g, ∑ i : Fin n,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))) := by
    let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun g ↦ 2 * (n : ℝ) * B0 ^ 2 * (f g ⬝ᵥ (M g *ᵥ f g)) +
        2 * ∑ i : Fin n, fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))
    have hbound_int : Integrable bound volume :=
      (hf_int.const_mul (2 * (n : ℝ) * B0 ^ 2)).add (hgrad_int.const_mul 2)
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hk_cont : Continuous fun g ↦ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) :=
        ((hfseq_diff k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (hk_cont.dotProduct (hM_cont.matrix_mulVec hk_cont)).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun g ↦ ?_
      have hPSD := (hM_pos g).posSemidef
      have h_nn :
          0 ≤ ∑ i : Fin n, fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1)) :=
        Finset.sum_nonneg fun i _ ↦ by
          simpa using hPSD.dotProduct_mulVec_nonneg
            (fderiv ℝ (fseq k) g (EuclideanSpace.single i 1))
      rw [Real.norm_of_nonneg h_nn]
      have h_term : ∀ i : Fin n,
          fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) ⬝ᵥ
              (M g *ᵥ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1)) ≤
            2 * B0 ^ 2 * (f g ⬝ᵥ (M g *ᵥ f g)) +
              2 * (fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) := by
        intro i
        rw [hfseq_fderiv_apply k g i]
        have hadd := dotProduct_mulVec_add_le_of_posSemidef hPSD
          (fderiv ℝ (χ k) g (EuclideanSpace.single i 1) • f g)
          (χ k g • fderiv ℝ f g (EuclideanSpace.single i 1))
        have hc1 :
            (fderiv ℝ (χ k) g (EuclideanSpace.single i 1)) ^ 2 ≤ B0 ^ 2 := by
          have habs : ‖fderiv ℝ (χ k) g (EuclideanSpace.single i 1)‖ ≤ B0 := by
            calc ‖fderiv ℝ (χ k) g (EuclideanSpace.single i 1)‖
                ≤ ‖fderiv ℝ (χ k) g‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (B0 / ((k : ℝ) + 1)) * 1 :=
                  mul_le_mul (hχ_fderiv_norm k g) (norm_single_one_le i) (norm_nonneg _)
                    (div_nonneg hB0_nn (by positivity))
              _ ≤ B0 := by
                  rw [mul_one]
                  exact div_le_self hB0_nn (by norm_num)
          calc (fderiv ℝ (χ k) g (EuclideanSpace.single i 1)) ^ 2
              = ‖fderiv ℝ (χ k) g (EuclideanSpace.single i 1)‖ ^ 2 := by
                rw [Real.norm_eq_abs, sq_abs]
            _ ≤ B0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) habs 2
        have hc2 : (χ k g) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ χ k g := b.nonneg
          have h1 : χ k g ≤ 1 := b.le_one
          nlinarith
        have hf_nn : 0 ≤ f g ⬝ᵥ (M g *ᵥ f g) := by
          simpa using hPSD.dotProduct_mulVec_nonneg (f g)
        have hdf_nn : 0 ≤ fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
          simpa using hPSD.dotProduct_mulVec_nonneg (fderiv ℝ f g (EuclideanSpace.single i 1))
        calc (fderiv ℝ (χ k) g (EuclideanSpace.single i 1) • f g +
                χ k g • fderiv ℝ f g (EuclideanSpace.single i 1)) ⬝ᵥ
              (M g *ᵥ (fderiv ℝ (χ k) g (EuclideanSpace.single i 1) • f g +
                χ k g • fderiv ℝ f g (EuclideanSpace.single i 1)))
            ≤ 2 * ((fderiv ℝ (χ k) g (EuclideanSpace.single i 1)) ^ 2 *
                  (f g ⬝ᵥ (M g *ᵥ f g))) +
                2 * ((χ k g) ^ 2 * (fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                  (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))) := by
              simpa [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two,
                mul_assoc] using hadd
          _ ≤ 2 * (B0 ^ 2 * (f g ⬝ᵥ (M g *ᵥ f g))) +
                2 * (1 * (fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                  (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hf_nn) zero_le_two)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hdf_nn) zero_le_two)
          _ = 2 * B0 ^ 2 * (f g ⬝ᵥ (M g *ᵥ f g)) +
                2 * (fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                  (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) := by ring
      calc ∑ i : Fin n, fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1))
          ≤ ∑ i : Fin n, (2 * B0 ^ 2 * (f g ⬝ᵥ (M g *ᵥ f g)) +
              2 * (fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))) :=
            Finset.sum_le_sum fun i _ ↦ h_term i
        _ = bound g := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            dsimp [bound]
            ring
    · refine Filter.Eventually.of_forall fun g ↦ ?_
      refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
      have h_coeff_zero :
          Tendsto (fun k ↦ fderiv ℝ (χ k) g (EuclideanSpace.single i 1)) atTop (𝓝 0) := by
        have h_abs : ∀ k, ‖fderiv ℝ (χ k) g (EuclideanSpace.single i 1)‖ ≤ B0 / ((k : ℝ) + 1) :=
          fun k ↦ by
            calc ‖fderiv ℝ (χ k) g (EuclideanSpace.single i 1)‖
                ≤ ‖fderiv ℝ (χ k) g‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (B0 / ((k : ℝ) + 1)) * 1 :=
                  mul_le_mul (hχ_fderiv_norm k g) (norm_single_one_le i) (norm_nonneg _)
                    (div_nonneg hB0_nn (by positivity))
              _ = B0 / ((k : ℝ) + 1) := mul_one _
        have h_zero : Tendsto (fun k : ℕ ↦ B0 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            ((tendsto_const_nhds (x := B0)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
            (fun _ ↦ norm_nonneg _) h_abs
      have h_vec :
          Tendsto (fun k ↦ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1))
            atTop (𝓝 (fderiv ℝ f g (EuclideanSpace.single i 1))) := by
        simp_rw [hfseq_fderiv_apply]
        have h1 := h_coeff_zero.smul_const (f g)
        have h2 := (hχ_tendsto g).smul_const (fderiv ℝ f g (EuclideanSpace.single i 1))
        simpa using h1.add h2
      exact (continuous_id.dotProduct
        (continuous_const.matrix_mulVec continuous_id)).continuousAt.tendsto.comp h_vec
  have h_le_seq : ∀ k,
      matrixWeightedVar M Set.univ (fseq k) ≤ C * ∫ g, ∑ i : Fin n,
        fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1)) := fun k ↦
    matrixWeightedVar_le_of_contDiff_hasCompactSupport hM_cont hM_pos hM_int h_smooth
      (hfseq_diff k) (hfseq_cpt k)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_ev : ∀ᶠ k in atTop,
      (∫ g, ∑ i : Fin n, fderiv ℝ (fseq k) g (EuclideanSpace.single i 1) ⬝ᵥ
        (M g *ᵥ fderiv ℝ (fseq k) g (EuclideanSpace.single i 1))) ≤
      (∫ g, ∑ i : Fin n, fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
        (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) + ε / (C + 1) :=
    h_dirichlet_tendsto.eventually (ge_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  have h_ev_var : ∀ᶠ k in atTop,
      matrixWeightedVar M Set.univ (fseq k) ≤
        C * ((∫ g, ∑ i : Fin n, fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) + ε / (C + 1)) :=
    h_ev.mono fun k hk ↦ (h_le_seq k).trans (mul_le_mul_of_nonneg_left hk hC)
  have h_var_le :
      matrixWeightedVar M Set.univ f ≤
        C * ((∫ g, ∑ i : Fin n, fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) + ε / (C + 1)) :=
    le_of_tendsto h_var_tendsto h_ev_var
  have h_c_le : C * (ε / (C + 1)) ≤ ε := by
    have h1 : C / (C + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε.le
      _ = ε := one_mul ε
  linarith

end PaperLib.ProbabilityTheory
