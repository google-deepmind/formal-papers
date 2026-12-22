module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Statistics.GaussianProcess.NeuralKernel.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Statistics.GaussianProcess.NeuralKernel.BivariateGaussian
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Positive Semidefiniteness of Induced Neural Activation Kernels and Witnesses

This module proves that applying the closed-form bivariate Gaussian activation kernels
(`erfActivationKernel`, `erfDerivActivationKernel`, `reluActivationKernel`, and
`reluDerivActivationKernel`) entrywise to any positive-semidefinite Gram matrix or
positive-semidefinite kernel yields a positive-semidefinite kernel, and provides concrete two-point
strict positive-definiteness and parameter-sharpness results, all proved under standard Lean axioms:

1. **Positive Semidefiniteness on Finite Gram Matrices**:
   `PaperLib.ProbabilityTheory.posSemidef_erfActivationKernel_matrix`,
   `PaperLib.ProbabilityTheory.posSemidef_erfDerivActivationKernel_matrix`,
   `PaperLib.ProbabilityTheory.posSemidef_reluActivationKernel_matrix`, and
   `PaperLib.ProbabilityTheory.posSemidef_reluDerivActivationKernel_matrix`, proved by realizing any
   positive-semidefinite matrix `G : Matrix (Fin n) (Fin n) ℝ` as the covariance of a centered
   multivariate Gaussian vector on `EuclideanSpace ℝ (Fin n)` and projecting two-coordinate
   marginals via `TauCeti.Probability.map_comp_multivariateGaussian`.
2. **Recursive Kernel Composition and Inner-Product Space Kernels**:
   `PaperLib.ProbabilityTheory.posSemidef_erfActivationKernel_of_posSemidef`,
   `PaperLib.ProbabilityTheory.posSemidef_erfDerivActivationKernel_of_posSemidef`,
   `PaperLib.ProbabilityTheory.posSemidef_reluActivationKernel_of_posSemidef`, and
   `PaperLib.ProbabilityTheory.posSemidef_reluDerivActivationKernel_of_posSemidef` for arbitrary
   positive-semidefinite kernels `K : α → α → ℝ` (capturing multi-layer NNGP kernel recursion),
   together with `PaperLib.ProbabilityTheory.posSemidef_erfActivationKernel_inner` and
   `PaperLib.ProbabilityTheory.posSemidef_erfDerivActivationKernel_inner` on arbitrary real
   inner-product spaces.
3. **Strict Positive Definiteness and Sharpness Results**:
   - `PaperLib.ProbabilityTheory.exists_posDef_neuralKernel_orthonormal_fin_two`: concrete
     orthonormal `Fin 2` existence theorem on `EuclideanSpace ℝ (Fin 2)` where $G = I_2$ and all
     four induced $2 \times 2$ activation kernel matrices are strictly positive definite;
   - `PaperLib.ProbabilityTheory.exists_posDef_reluKernel_correlated_fin_two`: correlated
     unit-vector existence theorem at angle $\pi / 3$ with
     $\kappa_{\mathrm{ReLU}'}(1, 1, 1/2) = 1 / 3$ and determinant $5 / 36$;
   - `PaperLib.ProbabilityTheory.not_posSemidef_covMat2_of_sq_gt` and
     `PaperLib.ProbabilityTheory.not_integral_indicator_pos_of_zero_var`: sharpness of $c^2 \le uv$
     and strict variance positivity $u > 0, v > 0$.

## Main results

* `PaperLib.ProbabilityTheory.posSemidef_erfActivationKernel_matrix`,
  `PaperLib.ProbabilityTheory.posSemidef_erfDerivActivationKernel_matrix`,
  `PaperLib.ProbabilityTheory.posSemidef_reluActivationKernel_matrix`,
  `PaperLib.ProbabilityTheory.posSemidef_reluDerivActivationKernel_matrix`: positive
  semidefiniteness of induced activation kernel matrices on arbitrary positive-semidefinite Gram
  matrices.
* `PaperLib.ProbabilityTheory.posSemidef_erfActivationKernel_of_posSemidef`,
  `PaperLib.ProbabilityTheory.posSemidef_erfDerivActivationKernel_of_posSemidef`,
  `PaperLib.ProbabilityTheory.posSemidef_reluActivationKernel_of_posSemidef`,
  `PaperLib.ProbabilityTheory.posSemidef_reluDerivActivationKernel_of_posSemidef`: positive
  semidefiniteness of activation kernels composed with arbitrary positive-semidefinite kernels
  `K : α → α → ℝ`.
* `PaperLib.ProbabilityTheory.posSemidef_erfActivationKernel_inner`,
  `PaperLib.ProbabilityTheory.posSemidef_erfDerivActivationKernel_inner`: positive
  semidefiniteness on arbitrary real inner-product spaces.
* `PaperLib.ProbabilityTheory.exists_posDef_neuralKernel_orthonormal_fin_two`,
  `PaperLib.ProbabilityTheory.exists_posDef_reluKernel_correlated_fin_two`,
  `PaperLib.ProbabilityTheory.not_posSemidef_covMat2_of_sq_gt`,
  `PaperLib.ProbabilityTheory.not_integral_indicator_pos_of_zero_var`: strict positive-definiteness
  and parameter-sharpness results.

## References

* R. M. Neal, *Bayesian Learning for Neural Networks*, Springer, 1996,
  doi:10.1007/978-1-4612-0745-0.
* Y. Cho and L. K. Saul, *Analysis and Extension of Arc-Cosine Kernels for Large Margin
  Classification*, 2011, arXiv:1112.3712.
* J. Lee, Y. Bahri, R. Novak, S. S. Schoenholz, J. Pennington, and J. Sohl-Dickstein,
  *Deep Neural Networks as Gaussian Processes*, 2018, arXiv:1711.00165.
* A. Jacot, F. Gabriel, and C. Hongler, *Neural Tangent Kernel: Convergence and Generalization in
  Neural Networks*, 2018, arXiv:1806.07572.
* Vignesh Kothapalli, Tom Tirer, *Can Kernel Methods Explain How the Data Affects Neural
  Collapse?*, arXiv:2406.02105 (2024) (source licensed under CC BY 4.0).

## Tags

Gaussian process, neural tangent kernel, activation kernel, arc-cosine kernel, ReLU, erf,
positive semidefinite, Gram matrix
-/

public section

noncomputable section

open MeasureTheory _root_.ProbabilityTheory Filter Set
open scoped Topology NNReal MatrixOrder RealInnerProductSpace InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Positive semidefiniteness of induced activation kernels -/

section PositiveSemidefiniteness

/-- Master realization lemma: any entrywise kernel `K (G i i) (G j j) (G i j)` that agrees on
every positive-semidefinite $2 \times 2$ submatrix with the bivariate Gaussian expectation of a
square-integrable activation `φ : ℝ → ℝ` defines a positive-semidefinite matrix on `Fin n`. -/
private lemma posSemidef_of_bivariateGaussian_expectation {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_memLp : ∀ i : Fin n, MemLp (fun z : EuclideanSpace ℝ (Fin n) => φ (z i)) 2
      (multivariateGaussian 0 G))
    {K : ℝ → ℝ → ℝ → ℝ}
    (hK_eq : ∀ i j : Fin n,
      K (G i i) (G j j) (G i j) =
        ∫ x : EuclideanSpace ℝ (Fin 2), φ (x 0) * φ (x 1)
          ∂(multivariateGaussian 0 (covMat2 (G i i) (G j j) (G i j)))) :
    (Matrix.of fun i j => K (G i i) (G j j) (G i j)).PosSemidef := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 G
  have hsymm_G (i j : Fin n) : G j i = G i j := by
    simpa using hG.isHermitian.apply i j
  have hmargin (i j : Fin n) :
      K (G i i) (G j j) (G i j) = ∫ z : EuclideanSpace ℝ (Fin n), φ (z i) * φ (z j) ∂μ := by
    rw [hK_eq i j]
    let idx : Fin 2 → Fin n := ![i, j]
    have hsub : G.submatrix idx idx = covMat2 (G i i) (G j j) (G i j) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [idx, covMat2_apply_zero_zero, covMat2_apply_zero_one, covMat2_apply_one_zero,
          covMat2_apply_one_one, hsymm_G]
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hG idx
    have hm0 : WithLp.toLp 2 (fun k : Fin 2 => (0 : EuclideanSpace ℝ (Fin n)) (idx k)) = 0 := by
      ext _; simp
    rw [hm0, hsub] at hmap
    have hf_meas : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) => φ (x 0) * φ (x 1)) := by
      have hm0' : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
      have hm1' : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      exact ((hφ_meas.comp hm0').mul (hφ_meas.comp hm1')).stronglyMeasurable
    rw [← hmap, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
    congr 1 with x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, hmargin]
    congr 1 with z
    exact mul_comm _ _
  · have hint (i j : Fin n) :
        Integrable (fun z : EuclideanSpace ℝ (Fin n) => v i * (φ (z i) * φ (z j) * v j)) μ := by
      have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin n) => v i * φ (z i)) 2 μ :=
        (hφ_memLp i).const_mul (v i)
      have h2 : MemLp (fun z : EuclideanSpace ℝ (Fin n) => v j * φ (z j)) 2 μ :=
        (hφ_memLp j).const_mul (v j)
      exact (h1.integrable_mul h2).congr (ae_of_all _ fun z => by dsimp only [Pi.mul_apply]; ring)
    have hsum_int (i : Fin n) :
        Integrable
          (fun z : EuclideanSpace ℝ (Fin n) => ∑ j : Fin n, v i * (φ (z i) * φ (z j) * v j)) μ :=
      integrable_finsetSum _ fun j _ => hint i j
    have hinner_int (i : Fin n) :
        (∑ j : Fin n, v i * ((∫ z, φ (z i) * φ (z j) ∂μ) * v j)) =
          ∫ z, (∑ j : Fin n, v i * (φ (z i) * φ (z j) * v j)) ∂μ := by
      have hterm :
          (∑ j : Fin n, v i * ((∫ z, φ (z i) * φ (z j) ∂μ) * v j)) =
            ∑ j : Fin n, ∫ z, v i * (φ (z i) * φ (z j) * v j) ∂μ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (∫ z, v i * (φ (z i) * φ (z j) * v j) ∂μ) =
            v i * ∫ z, φ (z i) * φ (z j) * v j ∂μ := integral_const_mul _ _
        have h2 : (∫ z, φ (z i) * φ (z j) * v j ∂μ) =
            (∫ z, φ (z i) * φ (z j) ∂μ) * v j := integral_mul_const _ _
        rw [h1, h2]
      exact hterm.trans (integral_finsetSum Finset.univ (fun j _ => hint i j)).symm
    have hquad : star v ⬝ᵥ Matrix.mulVec (Matrix.of fun i j => K (G i i) (G j j) (G i j)) v =
        ∫ z : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, v i * φ (z i)) ^ 2 ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
        hmargin]
      simp_rw [hinner_int]
      refine (integral_finsetSum Finset.univ (fun i _ => hsum_int i)).symm.trans ?_
      congr 1 with z
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hquad]
    exact integral_nonneg fun z => sq_nonneg _

/-- Entrywise application of `erfActivationKernel` to any positive-semidefinite matrix
`G : Matrix (Fin n) (Fin n) ℝ` yields a positive-semidefinite matrix. -/
theorem posSemidef_erfActivationKernel_matrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) :
    (Matrix.of fun i j => erfActivationKernel (G i i) (G j j) (G i j)).PosSemidef := by
  refine posSemidef_of_bivariateGaussian_expectation hG TauCeti.Real.continuous_erf.measurable
    (fun i => MemLp.of_bound ?_ 1 (ae_of_all _ fun z => ?_))
    (fun i j => (integral_erf_mul_erf_multivariateGaussian
      (hG.diag_nonneg (i := i)) (hG.diag_nonneg (i := j))
      (by simpa [RCLike.normSq_eq_def', sq] using hG.normSq_le i j)).symm)
  · exact (TauCeti.Real.continuous_erf.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact (TauCeti.Real.abs_erf_lt_one _).le

/-- Entrywise application of `erfDerivActivationKernel` to any positive-semidefinite matrix
`G : Matrix (Fin n) (Fin n) ℝ` yields a positive-semidefinite matrix. -/
theorem posSemidef_erfDerivActivationKernel_matrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) :
    (Matrix.of fun i j => erfDerivActivationKernel (G i i) (G j j) (G i j)).PosSemidef := by
  have htwo_pi : 0 < 2 / Real.sqrt Real.pi := div_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)
  let ψ : ℝ → ℝ := fun t => 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)
  have hψ_cont : Continuous ψ :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)
  refine posSemidef_of_bivariateGaussian_expectation hG hψ_cont.measurable
    (fun i => MemLp.of_bound
      (hψ_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).aestronglyMeasurable
      (2 / Real.sqrt Real.pi) (ae_of_all _ fun z => ?_))
    (fun i j => (integral_deriv_erf_mul_deriv_erf_multivariateGaussian
      (hG.diag_nonneg (i := i)) (hG.diag_nonneg (i := j))
      (by simpa [RCLike.normSq_eq_def', sq] using hG.normSq_le i j)).symm)
  dsimp only [ψ]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos htwo_pi, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(z i) ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (z i)])
  nlinarith

/-- Entrywise application of `reluActivationKernel` to any positive-semidefinite matrix
`G : Matrix (Fin n) (Fin n) ℝ` with strictly positive diagonal entries yields a
positive-semidefinite matrix. -/
theorem posSemidef_reluActivationKernel_matrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) (hdiag : ∀ i, 0 < G i i) :
    (Matrix.of fun i j => reluActivationKernel (G i i) (G j j) (G i j)).PosSemidef := by
  let relu : ℝ → ℝ := fun t => max 0 t
  have hrelu_cont : Continuous relu := continuous_const.max continuous_id
  refine posSemidef_of_bivariateGaussian_expectation hG hrelu_cont.measurable
    (fun i => ?_)
    (fun i j => (integral_relu_mul_relu_multivariateGaussian (hdiag i) (hdiag j)
      (by simpa [RCLike.normSq_eq_def', sq] using hG.normSq_le i j)).symm)
  have hcoord : MemLp (fun z : EuclideanSpace ℝ (Fin n) => z i) 2 (multivariateGaussian 0 G) :=
    IsGaussian.memLp_dual (multivariateGaussian 0 G) (EuclideanSpace.proj (𝕜 := ℝ) i) 2 (by simp)
  refine hcoord.mono
    (hrelu_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  dsimp only [relu]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
  exact max_le (abs_nonneg _) (le_abs_self _)

/-- Entrywise application of `reluDerivActivationKernel` to any positive-semidefinite matrix
`G : Matrix (Fin n) (Fin n) ℝ` with strictly positive diagonal entries yields a
positive-semidefinite matrix. -/
theorem posSemidef_reluDerivActivationKernel_matrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) (hdiag : ∀ i, 0 < G i i) :
    (Matrix.of fun i j => reluDerivActivationKernel (G i i) (G j j) (G i j)).PosSemidef := by
  let ind : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Ioi
  refine posSemidef_of_bivariateGaussian_expectation hG hind_meas
    (fun i => MemLp.of_bound ?_ 1 (ae_of_all _ fun z => ?_))
    (fun i j => (integral_indicator_pos_mul_indicator_pos_multivariateGaussian (hdiag i) (hdiag j)
      (by simpa [RCLike.normSq_eq_def', sq] using hG.normSq_le i j)).symm)
  · exact (hind_meas.comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).aestronglyMeasurable
  · dsimp only [ind]
    rw [Real.norm_eq_abs]
    by_cases hz : z i ∈ Ioi (0 : ℝ) <;> simp [hz]

/-- Lifting finite `Fin n` matrix positive semidefiniteness to an arbitrary kernel
`K : α → α → ℝ` via finite-support principal submatrices. -/
private lemma posSemidef_kernel_of_fin_matrix {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.PosSemidef K) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_fin : ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ},
      G.PosSemidef → (∀ i, ∃ x : α, G i i = K x x) →
      (Matrix.of fun i j => F (G i i) (G j j) (G i j)).PosSemidef) :
    Matrix.PosSemidef (fun x y : α => F (K x x) (K y y) (K x y)) := by
  change (Matrix.of fun x y : α => F (K x x) (K y y) (K x y)).PosSemidef
  rw [Matrix.posSemidef_iff_submatrix_finset]
  intro s
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let G : Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s)) ℝ :=
    Matrix.of fun i j => K (e i : α) (e j : α)
  have hG : G.PosSemidef := hK.submatrix (fun i => (e i : α))
  have hsub := (hF_fin hG (fun i => ⟨(e i : α), rfl⟩)).submatrix e.symm
  convert hsub using 1
  ext a b
  simp [G]

/-- Composing `erfActivationKernel` with any positive-semidefinite kernel `K : α → α → ℝ`
yields a positive-semidefinite kernel. -/
theorem posSemidef_erfActivationKernel_of_posSemidef {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef (fun x y : α => erfActivationKernel (K x x) (K y y) (K x y)) :=
  posSemidef_kernel_of_fin_matrix hK
    (fun hG _ => posSemidef_erfActivationKernel_matrix hG)

/-- Composing `erfDerivActivationKernel` with any positive-semidefinite kernel `K : α → α → ℝ`
yields a positive-semidefinite kernel. -/
theorem posSemidef_erfDerivActivationKernel_of_posSemidef {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.PosSemidef K) :
    Matrix.PosSemidef (fun x y : α => erfDerivActivationKernel (K x x) (K y y) (K x y)) :=
  posSemidef_kernel_of_fin_matrix hK
    (fun hG _ => posSemidef_erfDerivActivationKernel_matrix hG)

/-- Composing `reluActivationKernel` with any positive-semidefinite kernel `K : α → α → ℝ`
having strictly positive diagonal entries `0 < K x x` yields a positive-semidefinite kernel. -/
theorem posSemidef_reluActivationKernel_of_posSemidef {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.PosSemidef K) (hdiag : ∀ x, 0 < K x x) :
    Matrix.PosSemidef (fun x y : α => reluActivationKernel (K x x) (K y y) (K x y)) :=
  posSemidef_kernel_of_fin_matrix hK
    (fun hG hGdiag => posSemidef_reluActivationKernel_matrix hG (fun i => by
      obtain ⟨x, hx⟩ := hGdiag i
      rw [hx]
      exact hdiag x))

/-- Composing `reluDerivActivationKernel` with any positive-semidefinite kernel `K : α → α → ℝ`
having strictly positive diagonal entries `0 < K x x` yields a positive-semidefinite kernel. -/
theorem posSemidef_reluDerivActivationKernel_of_posSemidef {α : Type*} {K : α → α → ℝ}
    (hK : Matrix.PosSemidef K) (hdiag : ∀ x, 0 < K x x) :
    Matrix.PosSemidef (fun x y : α => reluDerivActivationKernel (K x x) (K y y) (K x y)) :=
  posSemidef_kernel_of_fin_matrix hK
    (fun hG hGdiag => posSemidef_reluDerivActivationKernel_matrix hG (fun i => by
      obtain ⟨x, hx⟩ := hGdiag i
      rw [hx]
      exact hdiag x))

/-- Gram matrices on any real inner-product space are positive semidefinite. -/
private lemma posSemidef_gram_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (x : Fin n → V) :
    (Matrix.of fun i j => ⟪x i, x j⟫_ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [real_inner_comm]
  · have hsum : star v ⬝ᵥ Matrix.mulVec (Matrix.of fun i j => ⟪x i, x j⟫_ℝ) v =
        ‖∑ i, v i • x i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hsum]
    exact sq_nonneg _

/-- On any real inner-product space `V`, the Williams $\mathrm{erf}$ neural kernel
$(x, y) \mapsto \kappa_{\mathrm{erf}}(\|x\|^2, \|y\|^2, \langle x, y\rangle)$ is positive
semidefinite. -/
theorem posSemidef_erfActivationKernel_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    Matrix.PosSemidef (fun x y : V => erfActivationKernel (‖x‖ ^ 2) (‖y‖ ^ 2) ⟪x, y⟫_ℝ) := by
  change (Matrix.of fun x y : V => erfActivationKernel (‖x‖ ^ 2) (‖y‖ ^ 2) ⟪x, y⟫_ℝ).PosSemidef
  rw [Matrix.posSemidef_iff_submatrix_finset]
  intro s
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let M := Matrix.of fun i j : Fin (Fintype.card s) =>
    erfActivationKernel (Matrix.of (fun i j => ⟪(e i : V), (e j : V)⟫_ℝ) i i)
      (Matrix.of (fun i j => ⟪(e i : V), (e j : V)⟫_ℝ) j j)
      (Matrix.of (fun i j => ⟪(e i : V), (e j : V)⟫_ℝ) i j)
  have hM : M.PosSemidef :=
    posSemidef_erfActivationKernel_matrix (posSemidef_gram_inner fun i => (e i : V))
  have heq : M.submatrix e.symm e.symm =
      Matrix.of fun a b : s =>
        erfActivationKernel (‖(a : V)‖ ^ 2) (‖(b : V)‖ ^ 2) ⟪(a : V), (b : V)⟫_ℝ := by
    ext a b
    change erfActivationKernel ⟪(e (e.symm a) : V), (e (e.symm a) : V)⟫_ℝ
      ⟪(e (e.symm b) : V), (e (e.symm b) : V)⟫_ℝ ⟪(e (e.symm a) : V), (e (e.symm b) : V)⟫_ℝ = _
    simp only [Matrix.of_apply, Equiv.apply_symm_apply, real_inner_self_eq_norm_sq]
  convert hM.submatrix e.symm using 1
  exact heq.symm

/-- On any real inner-product space `V`, the Gaussian-derivative neural kernel
$(x, y) \mapsto \kappa_{\mathrm{erf}'}(\|x\|^2, \|y\|^2, \langle x, y\rangle)$ is positive
semidefinite. -/
theorem posSemidef_erfDerivActivationKernel_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    Matrix.PosSemidef (fun x y : V => erfDerivActivationKernel (‖x‖ ^ 2) (‖y‖ ^ 2) ⟪x, y⟫_ℝ) := by
  change (Matrix.of fun x y : V =>
    erfDerivActivationKernel (‖x‖ ^ 2) (‖y‖ ^ 2) ⟪x, y⟫_ℝ).PosSemidef
  rw [Matrix.posSemidef_iff_submatrix_finset]
  intro s
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let M := Matrix.of fun i j : Fin (Fintype.card s) =>
    erfDerivActivationKernel (Matrix.of (fun i j => ⟪(e i : V), (e j : V)⟫_ℝ) i i)
      (Matrix.of (fun i j => ⟪(e i : V), (e j : V)⟫_ℝ) j j)
      (Matrix.of (fun i j => ⟪(e i : V), (e j : V)⟫_ℝ) i j)
  have hM : M.PosSemidef :=
    posSemidef_erfDerivActivationKernel_matrix (posSemidef_gram_inner fun i => (e i : V))
  have heq : M.submatrix e.symm e.symm =
      Matrix.of fun a b : s =>
        erfDerivActivationKernel (‖(a : V)‖ ^ 2) (‖(b : V)‖ ^ 2) ⟪(a : V), (b : V)⟫_ℝ := by
    ext a b
    change erfDerivActivationKernel ⟪(e (e.symm a) : V), (e (e.symm a) : V)⟫_ℝ
      ⟪(e (e.symm b) : V), (e (e.symm b) : V)⟫_ℝ ⟪(e (e.symm a) : V), (e (e.symm b) : V)⟫_ℝ = _
    simp only [Matrix.of_apply, Equiv.apply_symm_apply, real_inner_self_eq_norm_sq]
  convert hM.submatrix e.symm using 1
  exact heq.symm

end PositiveSemidefiniteness

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma not_posSemidef_of_det_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : A 0 0 * A 1 1 - A 0 1 * A 1 0 < 0) : ¬ A.PosSemidef := fun hpsd => by
  have hdet := hpsd.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  linarith

/-- **Concrete `Fin 2` non-vacuity and strict positive-definiteness witness on orthonormal unit
vectors.** The standard orthonormal basis vectors $e_0 = (1, 0)$ and $e_1 = (0, 1)$ in
`EuclideanSpace ℝ (Fin 2)` have Gram matrix $G = I_2$, and all four induced $2 \times 2$
activation kernel matrices (`erfActivationKernel`, `erfDerivActivationKernel`,
`reluActivationKernel`, `reluDerivActivationKernel`) are strictly positive definite. -/
theorem exists_posDef_neuralKernel_orthonormal_fin_two :
    ∃ (xs : Fin 2 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ),
      Function.Injective xs ∧
      (∀ i, ‖xs i‖ = 1) ∧
      (∀ i j, G i j = ⟪xs i, xs j⟫_ℝ) ∧
      G.PosDef ∧
      (Matrix.of fun i j => erfActivationKernel (G i i) (G j j) (G i j)).PosDef ∧
      (Matrix.of fun i j => erfDerivActivationKernel (G i i) (G j j) (G i j)).PosDef ∧
      (Matrix.of fun i j => reluActivationKernel (G i i) (G j j) (G i j)).PosDef ∧
      (Matrix.of fun i j => reluDerivActivationKernel (G i i) (G j j) (G i j)).PosDef := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  let G : Matrix (Fin 2) (Fin 2) ℝ := covMat2 1 1 0
  have hne : e₀ ≠ e₁ := fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [e₀, e₁] at h0
  have hxs : Function.Injective xs := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hnorm : ∀ i, ‖xs i‖ = 1 := by
    intro i
    fin_cases i <;> simp [xs, e₀, e₁]
  have hinner : ∀ i j, G i j = ⟪xs i, xs j⟫_ℝ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [G, xs, e₀, e₁, covMat2_apply_zero_zero, covMat2_apply_zero_one,
        covMat2_apply_one_zero, covMat2_apply_one_one, EuclideanSpace.inner_single_right]
  have hG_posDef : G.PosDef := posDef_covMat2 zero_lt_one zero_lt_one (by norm_num)
  have hG_psd : G.PosSemidef := hG_posDef.posSemidef
  have hdiag : ∀ i, 0 < G i i := fun i => by
    fin_cases i <;> simp [G, covMat2_apply_zero_zero, covMat2_apply_one_one]
  have herf_psd := posSemidef_erfActivationKernel_matrix hG_psd
  have herfD_psd := posSemidef_erfDerivActivationKernel_matrix hG_psd
  have hrelu_psd := posSemidef_reluActivationKernel_matrix hG_psd hdiag
  have hreluD_psd := posSemidef_reluDerivActivationKernel_matrix hG_psd hdiag
  refine ⟨xs, G, hxs, hnorm, hinner, hG_posDef, ?_, ?_, ?_, ?_⟩
  · rw [herf_psd.posDef_iff_det_ne_zero, Matrix.det_fin_two]
    have hd : 0 < erfActivationKernel 1 1 1 := by
      rw [erfActivationKernel_self zero_le_one]
      have hasin : 0 < Real.arcsin (2 * 1 / (1 + 2 * 1)) :=
        Real.arcsin_pos.2 (by norm_num)
      positivity
    simp only [Matrix.of_apply, G, covMat2_apply_zero_zero, covMat2_apply_zero_one,
      covMat2_apply_one_zero, covMat2_apply_one_one, erfActivationKernel_zero_right, mul_zero,
      sub_zero]
    exact (mul_pos hd hd).ne'
  · rw [herfD_psd.posDef_iff_det_ne_zero, Matrix.det_fin_two]
    have h00 : erfDerivActivationKernel 1 1 1 = 4 / Real.pi / Real.sqrt 5 := by
      rw [erfDerivActivationKernel_self 1]; norm_num
    have h01 : erfDerivActivationKernel 1 1 0 = 4 / (3 * Real.pi) := by
      rw [erfDerivActivationKernel_def]
      have hsq : Real.sqrt ((1 + 2 * 1) * (1 + 2 * 1) - 4 * 0 ^ 2) = 3 := by
        rw [show (1 + 2 * (1 : ℝ)) * (1 + 2 * 1) - 4 * 0 ^ 2 = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsq]
      ring
    simp only [Matrix.of_apply, G, covMat2_apply_zero_zero, covMat2_apply_zero_one,
      covMat2_apply_one_zero, covMat2_apply_one_one, h00, h01]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdet_eq : (4 / Real.pi / Real.sqrt 5) * (4 / Real.pi / Real.sqrt 5) -
        (4 / (3 * Real.pi)) * (4 / (3 * Real.pi)) = 64 / (45 * Real.pi ^ 2) := by
      have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      calc
        (4 / Real.pi / Real.sqrt 5) * (4 / Real.pi / Real.sqrt 5) -
            (4 / (3 * Real.pi)) * (4 / (3 * Real.pi)) =
            16 / (Real.pi ^ 2 * (Real.sqrt 5 * Real.sqrt 5)) - 16 / (9 * Real.pi ^ 2) := by ring
        _ = 16 / (Real.pi ^ 2 * 5) - 16 / (9 * Real.pi ^ 2) := by rw [h5]
        _ = 64 / (45 * Real.pi ^ 2) := by field_simp; ring
    rw [hdet_eq]
    positivity
  · rw [hrelu_psd.posDef_iff_det_ne_zero, Matrix.det_fin_two]
    simp only [Matrix.of_apply, G, covMat2_apply_zero_zero, covMat2_apply_zero_one,
      covMat2_apply_one_zero, covMat2_apply_one_one, reluActivationKernel_self zero_le_one,
      reluActivationKernel_zero_right, one_mul, Real.sqrt_one]
    have hpi_gt : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hdet_pos : 0 < 1 / 2 * (1 / 2) - 1 / (2 * Real.pi) * (1 / (2 * Real.pi)) := by
      have hlt : 1 / (2 * Real.pi) < 1 / 2 :=
        one_div_lt_one_div_of_lt two_pos (by linarith)
      nlinarith [show 0 < 1 / (2 * Real.pi) by positivity]
    exact hdet_pos.ne'
  · rw [hreluD_psd.posDef_iff_det_ne_zero, Matrix.det_fin_two]
    simp only [Matrix.of_apply, G, covMat2_apply_zero_zero, covMat2_apply_zero_one,
      covMat2_apply_one_zero, covMat2_apply_one_one, reluDerivActivationKernel_self zero_lt_one,
      reluDerivActivationKernel_zero_right]
    norm_num

/-- **Concrete `Fin 2` witness on correlated unit vectors at angle $\pi / 3$.**
For $x_0 = (1, 0)$ and $x_1 = (1 / 2, \sqrt{3} / 2)$ in `EuclideanSpace ℝ (Fin 2)`, their Gram
matrix is `covMat2 1 1 (1 / 2)`, `reluDerivActivationKernel 1 1 (1 / 2) = 1 / 3`, and the induced
$\mathrm{ReLU}$ derivative kernel matrix is strictly positive definite with determinant $5 / 36$. -/
theorem exists_posDef_reluKernel_correlated_fin_two :
    ∃ (xs : Fin 2 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, ‖xs i‖ = 1) ∧
      (∀ i j, G i j = ⟪xs i, xs j⟫_ℝ) ∧
      G = covMat2 1 1 (1 / 2) ∧
      reluDerivActivationKernel (G 0 0) (G 1 1) (G 0 1) = 1 / 3 ∧
      (Matrix.of fun i j => reluDerivActivationKernel (G i i) (G j j) (G i j)).PosDef := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  let xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  let G : Matrix (Fin 2) (Fin 2) ℝ := covMat2 1 1 (1 / 2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxs0 : xs 0 = x₀ := rfl
  have hxs1 : xs 1 = x₁ := rfl
  have hnorm : ∀ i, ‖xs i‖ = 1 := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp [hxs0, x₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · rw [hxs1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [x₁, div_pow, h3]
      norm_num
  have hdot (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have hinner : ∀ i j, G i j = ⟪xs i, xs j⟫_ℝ := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [G, covMat2_apply_zero_zero, hnorm 0]
    · simp [hdot, G, hxs0, hxs1, x₀, x₁, covMat2_apply_zero_one]
    · simp [hdot, G, hxs0, hxs1, x₀, x₁, covMat2_apply_one_zero]
    · simp [G, covMat2_apply_one_one, hnorm 1]
  have hG_psd : G.PosSemidef := posSemidef_covMat2 zero_le_one zero_le_one (by norm_num)
  have hdiag : ∀ i, 0 < G i i := fun i => by
    fin_cases i <;> simp [G, covMat2_apply_zero_zero, covMat2_apply_one_one]
  have hreluD_psd := posSemidef_reluDerivActivationKernel_matrix hG_psd hdiag
  have harccos : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hval : reluDerivActivationKernel 1 1 (1 / 2) = 1 / 3 := by
    rw [reluDerivActivationKernel_def, arcCosineAngle_def]
    simp only [one_mul, Real.sqrt_one, div_one, harccos]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  refine ⟨xs, G, hnorm, hinner, rfl, by simpa [G] using hval, ?_⟩
  rw [hreluD_psd.posDef_iff_det_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.of_apply, G, covMat2_apply_zero_zero, covMat2_apply_zero_one,
    covMat2_apply_one_zero, covMat2_apply_one_one, reluDerivActivationKernel_self zero_lt_one, hval]
  norm_num

/-- **Sharpness of $c^2 \le uv$ for `covMat2`:** whenever $uv < c^2$, `covMat2 u v c` is not
positive semidefinite. -/
theorem not_posSemidef_covMat2_of_sq_gt {u v c : ℝ} (hc : u * v < c ^ 2) :
    ¬ (covMat2 u v c).PosSemidef := by
  intro h
  have hcond := (posSemidef_covMat2_iff u v c).1 h
  linarith

/-- **Sharpness witness for `erfActivationKernel`:** at `G = covMat2 1 1 (5 / 4)` (where
$c^2 = 25 / 16 > 1 = uv$), the induced `erfActivationKernel` matrix has strictly negative
determinant and is not positive semidefinite. -/
private theorem not_posSemidef_erfActivationKernel_fin_two_witness :
    let G := covMat2 1 1 (5 / 4)
    ¬ (Matrix.of fun i j => erfActivationKernel (G i i) (G j j) (G i j)).PosSemidef := by
  intro G
  refine not_posSemidef_of_det_neg ?_
  have h00 : erfActivationKernel (G 0 0) (G 0 0) (G 0 0) = 2 / Real.pi * Real.arcsin (2 / 3) := by
    simp only [G, covMat2_apply_zero_zero]
    rw [erfActivationKernel_self zero_le_one]
    norm_num
  have h01 : erfActivationKernel (G 0 0) (G 1 1) (G 0 1) = 2 / Real.pi * Real.arcsin (5 / 6) := by
    simp only [G, covMat2_apply_zero_zero, covMat2_apply_one_one, covMat2_apply_zero_one]
    rw [erfActivationKernel_def]
    have hsq : Real.sqrt (1 + 2 * (1 : ℝ)) * Real.sqrt (1 + 2 * 1) = 3 := by
      rw [Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hsq]
    norm_num
  have h10 : erfActivationKernel (G 1 1) (G 0 0) (G 1 0) = 2 / Real.pi * Real.arcsin (5 / 6) := by
    simpa [G, covMat2_apply_one_one, covMat2_apply_zero_zero, covMat2_apply_one_zero] using h01
  have h11 : erfActivationKernel (G 1 1) (G 1 1) (G 1 1) = 2 / Real.pi * Real.arcsin (2 / 3) := by
    simpa [G, covMat2_apply_one_one] using h00
  simp only [Matrix.of_apply, h00, h11, h01, h10]
  have hasin_lt : Real.arcsin (2 / 3) < Real.arcsin (5 / 6) :=
    Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have hasin_pos : 0 < Real.arcsin (2 / 3) := Real.arcsin_pos.2 (by norm_num)
  have hpi_pos : 0 < 2 / Real.pi := by positivity
  have hlt : 2 / Real.pi * Real.arcsin (2 / 3) < 2 / Real.pi * Real.arcsin (5 / 6) :=
    mul_lt_mul_of_pos_left hasin_lt hpi_pos
  nlinarith [mul_pos hpi_pos hasin_pos]

/-- **Sharpness witness for `erfDerivActivationKernel`:** at `G = covMat2 1 1 (5 / 4)` (where
$c^2 = 25 / 16 > 1 = uv$), the induced `erfDerivActivationKernel` matrix has determinant
$-144 / (55\pi^2) < 0$ and is not positive semidefinite. -/
private theorem not_posSemidef_erfDerivActivationKernel_fin_two_witness :
    let G := covMat2 1 1 (5 / 4)
    ¬ (Matrix.of fun i j => erfDerivActivationKernel (G i i) (G j j) (G i j)).PosSemidef := by
  intro G
  refine not_posSemidef_of_det_neg ?_
  have h00 : erfDerivActivationKernel (G 0 0) (G 0 0) (G 0 0) = 4 / Real.pi / Real.sqrt 5 := by
    simp only [G, covMat2_apply_zero_zero]
    rw [erfDerivActivationKernel_self 1]
    norm_num
  have h01 : erfDerivActivationKernel (G 0 0) (G 1 1) (G 0 1) = 8 / (Real.pi * Real.sqrt 11) := by
    simp only [G, covMat2_apply_zero_zero, covMat2_apply_one_one, covMat2_apply_zero_one]
    rw [erfDerivActivationKernel_def]
    have hsq : Real.sqrt ((1 + 2 * (1 : ℝ)) * (1 + 2 * 1) - 4 * (5 / 4) ^ 2) =
        Real.sqrt 11 / 2 := by
      rw [show (1 + 2 * (1 : ℝ)) * (1 + 2 * 1) - 4 * (5 / 4) ^ 2 = 11 / 4 by norm_num,
        Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h11 : Real.sqrt 11 ≠ 0 := by positivity
    field_simp
    ring
  have h10 : erfDerivActivationKernel (G 1 1) (G 0 0) (G 1 0) = 8 / (Real.pi * Real.sqrt 11) := by
    simpa [G, covMat2_apply_one_one, covMat2_apply_zero_zero, covMat2_apply_one_zero] using h01
  have h11 : erfDerivActivationKernel (G 1 1) (G 1 1) (G 1 1) = 4 / Real.pi / Real.sqrt 5 := by
    simpa [G, covMat2_apply_one_one] using h00
  simp only [Matrix.of_apply, h00, h11, h01, h10]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h11 : Real.sqrt 11 * Real.sqrt 11 = 11 := Real.mul_self_sqrt (by norm_num)
  have hdet_eq : (4 / Real.pi / Real.sqrt 5) * (4 / Real.pi / Real.sqrt 5) -
      (8 / (Real.pi * Real.sqrt 11)) * (8 / (Real.pi * Real.sqrt 11)) =
      -(144 / (55 * Real.pi ^ 2)) := by
    calc
      (4 / Real.pi / Real.sqrt 5) * (4 / Real.pi / Real.sqrt 5) -
          (8 / (Real.pi * Real.sqrt 11)) * (8 / (Real.pi * Real.sqrt 11)) =
          16 / (Real.pi ^ 2 * (Real.sqrt 5 * Real.sqrt 5)) -
            64 / (Real.pi ^ 2 * (Real.sqrt 11 * Real.sqrt 11)) := by ring
      _ = 16 / (Real.pi ^ 2 * 5) - 64 / (Real.pi ^ 2 * 11) := by rw [h5, h11]
      _ = -(144 / (55 * Real.pi ^ 2)) := by field_simp; ring
  rw [hdet_eq]
  linarith [show 0 < 144 / (55 * Real.pi ^ 2) by positivity]

/-- **Sharpness of strict variance positivity for the Heaviside step expectation identity:**
at $u = 0$, $v = 1$, $c = 0$, the Gaussian expectation of $\mathbf{1}_{(0, \infty)}(X_0)
\mathbf{1}_{(0, \infty)}(X_1)$ is $0$, whereas `reluDerivActivationKernel 0 1 0 = 1 / 4`. -/
theorem not_integral_indicator_pos_of_zero_var :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x 0) *
        (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (x 1)
      ∂(multivariateGaussian 0 (covMat2 0 1 0))) ≠
      reluDerivActivationKernel 0 1 0 := by
  let ind : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Ioi
  have hf_meas :
      StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) => ind (x 0) * ind (x 1)) := by
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    exact ((hind_meas.comp hm0).mul (hind_meas.comp hm1)).stronglyMeasurable
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
  have hMM : M * M.transpose = covMat2 0 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, covMat2_apply_zero_zero,
        covMat2_apply_zero_one, covMat2_apply_one_zero, covMat2_apply_one_one]
  have hmap :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        M.toEuclideanLin = multivariateGaussian 0 (covMat2 0 1 0) := by
    simpa [hMM] using
      TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one M 0
  rw [← hmap, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
  have hzero :
      (fun z : EuclideanSpace ℝ (Fin 2) =>
        ind ((M.toEuclideanLin z) 0) * ind ((M.toEuclideanLin z) 1)) = fun _ => 0 := by
    funext z
    have h0 : (M.toEuclideanLin z) 0 = 0 := by
      simp [M, Matrix.toEuclideanLin, Matrix.toLpLin, dotProduct, Fin.sum_univ_two]
    rw [h0]
    simp [ind]
  rw [hzero]
  simp [reluDerivActivationKernel_zero_right]

end Witnesses

end PaperLib.ProbabilityTheory
