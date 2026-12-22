module

public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Parameters

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Full-Row-Rank Affine Subspace Projection, Slack Block Matrices, and Smooth MLP Realizations

Analytical and matrix-theoretic foundations for differentiable equality- and slack-augmented
inequality-constrained affine projection layers together with smooth multilayer perceptron
realizations:

1. **Full-row-rank affine subspace projection and Karush–Kuhn–Tucker theory**: for a matrix
   $G \in \mathbb{R}^{\kappa \times \iota}$ and $\eta \in \mathbb{R}^\kappa$, we define the
   closed-form dual multiplier $\nu_{G,\eta}(\bar{y}) = (G G^\top)^{-1}(G \bar{y} - \eta)$ and
   primal projection $\pi_{G,\eta}(\bar{y}) = \bar{y} - G^\top \nu_{G,\eta}(\bar{y})$. Whenever
   $G^\top$ is injective, $\pi_{G,\eta}$ is feasible, idempotent, fixes $\mathcal{M}(G, \eta) =
   \{y \mid G y = \eta\}$, decomposes affinely via `Optimization.kerProjector` as
   $P_{\ker(G)} \bar{y} + G^\top (G G^\top)^{-1} \eta$, uniquely solves the primal-dual KKT system,
   satisfies the exact Euclidean Pythagorean identity, uniquely minimizes
   $\frac{1}{2}\|y - \bar{y}\|_2^2$ on $\{y \mid G y = \eta\}$, is firmly non-expansive and
   $1$-Lipschitz, and has constant Fréchet derivative $P_{\ker(G)}$.
2. **Slack-augmented block-triangular constraint matrices and redundant-row invariance**: the block
   lower-triangular matrix $\begin{bsmallmatrix} A & 0 \\ C & I \end{bsmallmatrix}$ converts mixed
   systems $A x = b$, $C x + s = d$ into standard affine form and has injective transpose if and
   only if $A^\top$ is injective (irrespective of rank deficiency in $C$), while pruning redundant
   linear combinations $(R A) x = R b$ preserves $\{x \mid A x = b\}$ identically.
3. **Joint smoothness and Fréchet differentiability of `TauCeti.Neuromanifold.MLPSpec`
   realizations**: lifting `MLPSpec.realize` along `MLPSpec.parameterEquiv` to Euclidean parameter,
   input, and output spaces is jointly and partially Fréchet differentiable (and $C^n$ for all
   $n \in \mathbb{N} \cup \{\infty, \omega\}$) whenever all scalar hidden activations are
   differentiable (respectively, $C^n$).
4. **Concrete `Fin` positive and sharpness witnesses**: coupled primal-slack projection on
   $\mathbb{R}^{2+1}$, failure of closed-form feasibility on a consistent duplicate-row system on
   $\mathbb{R}^2$ when $G^\top$ is not injective, and nontrivial $C^\infty$ MLP realization.

## Main definitions

- `PaperLib.Optimization.affineProjDual`: closed-form dual multiplier
  $(G G^\top)^{-1}(G \bar{y} - \eta)$.
- `PaperLib.Optimization.affineSubspaceProj`: closed-form affine subspace projection
  $\bar{y} - G^\top \nu_{G,\eta}(\bar{y})$.
- `PaperLib.Optimization.IsAffineProjKKT`: primal-dual KKT optimality conditions for affine
  subspace projection.
- `PaperLib.Optimization.affineSubspaceProjEuclidean`: closed-form Euclidean $\ell^2$ affine
  subspace projection.
- `PaperLib.Optimization.slackBlockMatrix`: block lower-triangular slack-augmented constraint
  matrix $\begin{bsmallmatrix} A & 0 \\ C & I \end{bsmallmatrix}$.
- `PaperLib.Optimization.mlpRealizeEuclidean`: Euclidean realization of
  `TauCeti.Neuromanifold.MLPSpec`.

## Main results

- **Affine subspace projection and KKT theory**: `PaperLib.Optimization.affineProjDual_def`,
  `PaperLib.Optimization.mulVec_gram_affineProjDual`,
  `PaperLib.Optimization.affineSubspaceProj_def`,
  `PaperLib.Optimization.affineSubspaceProj_eq_sub_mul_inv`,
  `PaperLib.Optimization.mulVec_affineSubspaceProj`,
  `PaperLib.Optimization.affineSubspaceProj_eq_self_iff`,
  `PaperLib.Optimization.affineSubspaceProj_idem`,
  `PaperLib.Optimization.affineSubspaceProj_eq_kerProjector_add`,
  `PaperLib.Optimization.affineSubspaceProj_sub`, `PaperLib.Optimization.isAffineProjKKT_def`,
  `PaperLib.Optimization.isAffineProjKKT_iff`, `PaperLib.Optimization.isAffineProjKKT_iff_eq`.
- **Euclidean $\ell^2$ affine projection, optimality, and Fréchet derivative**:
  `PaperLib.Optimization.affineSubspaceProjEuclidean_def`,
  `PaperLib.Optimization.ofLp_affineSubspaceProjEuclidean`,
  `PaperLib.Optimization.affineSubspaceProjEuclidean_apply`,
  `PaperLib.Optimization.mulVec_ofLp_affineSubspaceProjEuclidean`,
  `PaperLib.Optimization.norm_sub_sq_eq_affineSubspaceProjEuclidean`,
  `PaperLib.Optimization.isMinOn_half_norm_sq_affineSubspaceProjEuclidean`,
  `PaperLib.Optimization.isAffineProjEuclideanOpt_iff_eq`,
  `PaperLib.Optimization.norm_affineSubspaceProjEuclidean_sub_sq_eq_inner`,
  `PaperLib.Optimization.norm_affineSubspaceProjEuclidean_sub_sq_le_inner`,
  `PaperLib.Optimization.lipschitzWith_one_affineSubspaceProjEuclidean`,
  `PaperLib.Optimization.hasFDerivAt_affineSubspaceProjEuclidean`,
  `PaperLib.Optimization.fderiv_affineSubspaceProjEuclidean`.
- **Slack-augmented block-triangular matrices and redundant-row elimination**:
  `PaperLib.Optimization.slackBlockMatrix_def`,
  `PaperLib.Optimization.mulVec_slackBlockMatrix_sumElim`,
  `PaperLib.Optimization.mulVec_slackBlockMatrix_eq_sumElim_iff`,
  `PaperLib.Optimization.injective_transpose_mulVec_slackBlockMatrix_iff`,
  `PaperLib.Optimization.posDef_slackBlockMatrix_mul_transpose`,
  `PaperLib.Optimization.isUnit_slackBlockMatrix_mul_transpose`,
  `PaperLib.Optimization.mulVec_and_mul_mulVec_iff`,
  `PaperLib.Optimization.setOf_mulVec_and_mul_mulVec_eq`.
- **Smooth Euclidean realizations of `TauCeti.Neuromanifold.MLPSpec`**:
  `PaperLib.Optimization.mlpRealizeEuclidean_def`,
  `PaperLib.Optimization.ofLp_mlpRealizeEuclidean`,
  `PaperLib.Optimization.mlpRealizeEuclidean_apply`,
  `PaperLib.Optimization.differentiable_mlpRealizeEuclidean`,
  `PaperLib.Optimization.differentiable_mlpRealizeEuclidean_left`,
  `PaperLib.Optimization.differentiable_mlpRealizeEuclidean_right`,
  `PaperLib.Optimization.contDiff_mlpRealizeEuclidean`,
  `PaperLib.Optimization.contDiff_mlpRealizeEuclidean_left`,
  `PaperLib.Optimization.contDiff_mlpRealizeEuclidean_right`.
- **Concrete witnesses**: `PaperLib.Optimization.exists_slack_affineSubspaceProj_witness_fin1_fin2`,
  `PaperLib.Optimization.exists_affineSubspaceProj_not_injective_counterexample_fin2`,
  `PaperLib.Optimization.exists_mlpRealizeEuclidean_contDiff_witness_fin2`.

## References

* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  ISBN:978-0-521-83378-3.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer (2006),
  DOI:10.1007/978-0-387-40065-5.
* B. Amos and J. Z. Kolter, *OptNet: Differentiable Optimization as a Layer in Neural Networks*
  (2017), arXiv:1703.00443.
* K. Lee, S. Maji, A. Ravichandran, and S. Soatto, *Meta-Learning With Differentiable Convex
  Optimization*, 2019 IEEE/CVF Conference on Computer Vision and Pattern Recognition (CVPR) (2019),
  pp. 10649–10657, DOI:10.1109/cvpr.2019.01091.
* P. L. Donti, D. Rolnick, and J. Z. Kolter, *DC3: A learning method for optimization with hard
  constraints* (2021), arXiv:2104.12225.
* Trinh Tran, Binh Nguyen, Truong X. Nghiem, *HUANet: Hard-Constrained Unrolled ADMM for
  Constrained Convex Optimization*, arXiv:2604.13179 (2026) (source licensed under CC BY 4.0).

## Tags

affine projection, KKT conditions, Euclidean projection, slack variables, multilayer perceptron
-/

public section

open Matrix Optimization Set
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Full-Row-Rank Affine Subspace Projection and KKT Theory -/

section AffineProjBasic

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

/-- Closed-form dual multiplier `(G * Gᵀ)⁻¹ *ᵥ (G *ᵥ yBar - η)` associated with Euclidean
projection of `yBar : ι → ℝ` onto the affine subspace `{y | G *ᵥ y = η}`. -/
@[expose] noncomputable def affineProjDual (G : Matrix κ ι ℝ) (η : κ → ℝ) (yBar : ι → ℝ) :
    κ → ℝ :=
  (G * Gᵀ)⁻¹ *ᵥ (G *ᵥ yBar - η)

/-- Definitional unfolding of `PaperLib.Optimization.affineProjDual`. -/
theorem affineProjDual_def (G : Matrix κ ι ℝ) (η : κ → ℝ) (yBar : ι → ℝ) :
    affineProjDual G η yBar = (G * Gᵀ)⁻¹ *ᵥ (G *ᵥ yBar - η) := rfl

/-- Normal-equation recovery: when `Gᵀ.mulVec` is injective, left-multiplying
`PaperLib.Optimization.affineProjDual` by `G * Gᵀ` recovers the constraint residual
`G *ᵥ yBar - η`. -/
theorem mulVec_gram_affineProjDual {G : Matrix κ ι ℝ} (hG : Function.Injective Gᵀ.mulVec)
    (η : κ → ℝ) (yBar : ι → ℝ) :
    (G * Gᵀ) *ᵥ affineProjDual G η yBar = G *ᵥ yBar - η := by
  rw [affineProjDual_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv (G * Gᵀ)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_injective hG)),
    one_mulVec]

/-- Closed-form primal projection `yBar - Gᵀ *ᵥ affineProjDual G η yBar` onto the affine subspace
`{y | G *ᵥ y = η}`. -/
@[expose] noncomputable def affineSubspaceProj (G : Matrix κ ι ℝ) (η : κ → ℝ) (yBar : ι → ℝ) :
    ι → ℝ :=
  yBar - Gᵀ *ᵥ affineProjDual G η yBar

/-- Definitional unfolding of `PaperLib.Optimization.affineSubspaceProj`. -/
theorem affineSubspaceProj_def (G : Matrix κ ι ℝ) (η : κ → ℝ) (yBar : ι → ℝ) :
    affineSubspaceProj G η yBar = yBar - Gᵀ *ᵥ affineProjDual G η yBar := rfl

/-- Right-inverse matrix representation
`affineSubspaceProj G η yBar = yBar - (Gᵀ * (G * Gᵀ)⁻¹) *ᵥ (G *ᵥ yBar - η)`. -/
theorem affineSubspaceProj_eq_sub_mul_inv (G : Matrix κ ι ℝ) (η : κ → ℝ) (yBar : ι → ℝ) :
    affineSubspaceProj G η yBar = yBar - (Gᵀ * (G * Gᵀ)⁻¹) *ᵥ (G *ᵥ yBar - η) := by
  rw [affineSubspaceProj_def, affineProjDual_def, mulVec_mulVec]

/-- **Exact primal feasibility**: under `Function.Injective Gᵀ.mulVec`,
`G *ᵥ affineSubspaceProj G η yBar = η`. -/
theorem mulVec_affineSubspaceProj {G : Matrix κ ι ℝ} (hG : Function.Injective Gᵀ.mulVec)
    (η : κ → ℝ) (yBar : ι → ℝ) :
    G *ᵥ affineSubspaceProj G η yBar = η := by
  rw [affineSubspaceProj_def, mulVec_sub, mulVec_mulVec, mulVec_gram_affineProjDual hG,
    sub_sub_cancel]

/-- **Fixed-point characterization**: under `Function.Injective Gᵀ.mulVec`,
`affineSubspaceProj G η yBar = yBar` holds if and only if `G *ᵥ yBar = η`. -/
theorem affineSubspaceProj_eq_self_iff {G : Matrix κ ι ℝ} (hG : Function.Injective Gᵀ.mulVec)
    {η : κ → ℝ} {yBar : ι → ℝ} :
    affineSubspaceProj G η yBar = yBar ↔ G *ᵥ yBar = η := by
  constructor
  · intro h
    rw [← h]
    exact mulVec_affineSubspaceProj hG η yBar
  · intro h
    rw [affineSubspaceProj_def, affineProjDual_def, h, sub_self, mulVec_zero, mulVec_zero,
      sub_zero]

/-- **Idempotence**: under `Function.Injective Gᵀ.mulVec`, applying `affineSubspaceProj G η`
twice equals applying it once. -/
theorem affineSubspaceProj_idem {G : Matrix κ ι ℝ} (hG : Function.Injective Gᵀ.mulVec)
    (η : κ → ℝ) (yBar : ι → ℝ) :
    affineSubspaceProj G η (affineSubspaceProj G η yBar) = affineSubspaceProj G η yBar :=
  (affineSubspaceProj_eq_self_iff hG).mpr (mulVec_affineSubspaceProj hG η yBar)

section ColDecidable

variable [DecidableEq ι]

/-- **Affine null-space projector decomposition**: under `Function.Injective Gᵀ.mulVec`,
`affineSubspaceProj G η yBar = kerProjector G *ᵥ yBar + (Gᵀ * (G * Gᵀ)⁻¹) *ᵥ η`. -/
theorem affineSubspaceProj_eq_kerProjector_add {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) (yBar : ι → ℝ) :
    affineSubspaceProj G η yBar = kerProjector G *ᵥ yBar + (Gᵀ * (G * Gᵀ)⁻¹) *ᵥ η := by
  rw [affineSubspaceProj_eq_sub_mul_inv, kerProjector_eq_one_sub_transpose_mul_inv_mul hG,
    sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec yBar (Gᵀ * (G * Gᵀ)⁻¹) G]
  abel

/-- **Difference identity**: under `Function.Injective Gᵀ.mulVec`, differences of affine
projections project differences onto `ker G` via `kerProjector G`. -/
theorem affineSubspaceProj_sub {G : Matrix κ ι ℝ} (hG : Function.Injective Gᵀ.mulVec)
    (η : κ → ℝ) (y₁ y₂ : ι → ℝ) :
    affineSubspaceProj G η y₁ - affineSubspaceProj G η y₂ = kerProjector G *ᵥ (y₁ - y₂) := by
  rw [affineSubspaceProj_eq_kerProjector_add hG η y₁,
    affineSubspaceProj_eq_kerProjector_add hG η y₂, add_sub_add_right_eq_sub, ← mulVec_sub]

end ColDecidable

end AffineProjBasic

section AffineProjKKT

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Karush–Kuhn–Tucker first-order optimality conditions `yHat - yBar + Gᵀ *ᵥ ν = 0` and
`G *ᵥ yHat = η` for projecting `yBar` onto `{y | G *ᵥ y = η}`. -/
@[expose] def IsAffineProjKKT (G : Matrix κ ι ℝ) (η : κ → ℝ) (yBar yHat : ι → ℝ)
    (ν : κ → ℝ) : Prop :=
  yHat - yBar + Gᵀ *ᵥ ν = 0 ∧ G *ᵥ yHat = η

/-- Definitional unfolding of `PaperLib.Optimization.IsAffineProjKKT`. -/
theorem isAffineProjKKT_def (G : Matrix κ ι ℝ) (η : κ → ℝ) (yBar yHat : ι → ℝ) (ν : κ → ℝ) :
    IsAffineProjKKT G η yBar yHat ν = (yHat - yBar + Gᵀ *ᵥ ν = 0 ∧ G *ᵥ yHat = η) := rfl

@[grind =]
theorem isAffineProjKKT_iff {G : Matrix κ ι ℝ} {η : κ → ℝ} {yBar yHat : ι → ℝ} {ν : κ → ℝ} :
    IsAffineProjKKT G η yBar yHat ν ↔ yHat - yBar + Gᵀ *ᵥ ν = 0 ∧ G *ᵥ yHat = η := Iff.rfl

variable [DecidableEq κ]

/-- **Unique primal-dual KKT equivalence**: under `Function.Injective Gᵀ.mulVec`, `(yHat, ν)`
satisfies `IsAffineProjKKT G η yBar yHat ν` if and only if `yHat = affineSubspaceProj G η yBar`
and `ν = affineProjDual G η yBar`. -/
theorem isAffineProjKKT_iff_eq {G : Matrix κ ι ℝ} (hG : Function.Injective Gᵀ.mulVec)
    {η : κ → ℝ} {yBar yHat : ι → ℝ} {ν : κ → ℝ} :
    IsAffineProjKKT G η yBar yHat ν ↔
      yHat = affineSubspaceProj G η yBar ∧ ν = affineProjDual G η yBar := by
  rw [isAffineProjKKT_iff]
  constructor
  · rintro ⟨hstat, hfeas⟩
    have hy : yHat = yBar - Gᵀ *ᵥ ν := by
      calc yHat = yHat - yBar + Gᵀ *ᵥ ν + (yBar - Gᵀ *ᵥ ν) := by abel
        _ = yBar - Gᵀ *ᵥ ν := by rw [hstat, zero_add]
    have hgram : (G * Gᵀ) *ᵥ ν = G *ᵥ yBar - η := by
      have hmul : G *ᵥ yHat = G *ᵥ yBar - (G * Gᵀ) *ᵥ ν := by
        rw [hy, mulVec_sub, mulVec_mulVec]
      rw [hfeas] at hmul
      calc (G * Gᵀ) *ᵥ ν = G *ᵥ yBar - (G *ᵥ yBar - (G * Gᵀ) *ᵥ ν) := by abel
        _ = G *ᵥ yBar - η := by rw [← hmul]
    have hν : ν = affineProjDual G η yBar := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_injective hG)
      calc ν = ((G * Gᵀ)⁻¹ * (G * Gᵀ)) *ᵥ ν := by rw [Matrix.nonsing_inv_mul _ hu, one_mulVec]
        _ = (G * Gᵀ)⁻¹ *ᵥ ((G * Gᵀ) *ᵥ ν) := (mulVec_mulVec _ _ _).symm
        _ = affineProjDual G η yBar := by rw [hgram, affineProjDual_def]
    exact ⟨by rw [hy, hν, affineSubspaceProj_def], hν⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, mulVec_affineSubspaceProj hG η yBar⟩
    rw [affineSubspaceProj_def]
    abel

end AffineProjKKT

section AffineProjEuclidean

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

/-- Closed-form Euclidean $\ell^2$ projection onto `{y : EuclideanSpace ℝ ι | G *ᵥ y.ofLp = η}`. -/
@[expose] noncomputable def affineSubspaceProjEuclidean (G : Matrix κ ι ℝ) (η : κ → ℝ)
    (yBar : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (affineSubspaceProj G η yBar.ofLp)

/-- Definitional unfolding of `PaperLib.Optimization.affineSubspaceProjEuclidean`. -/
theorem affineSubspaceProjEuclidean_def (G : Matrix κ ι ℝ) (η : κ → ℝ)
    (yBar : EuclideanSpace ℝ ι) :
    affineSubspaceProjEuclidean G η yBar = WithLp.toLp 2 (affineSubspaceProj G η yBar.ofLp) := rfl

@[simp, grind =]
theorem ofLp_affineSubspaceProjEuclidean (G : Matrix κ ι ℝ) (η : κ → ℝ)
    (yBar : EuclideanSpace ℝ ι) :
    (affineSubspaceProjEuclidean G η yBar).ofLp = affineSubspaceProj G η yBar.ofLp := rfl

@[simp, grind =]
theorem affineSubspaceProjEuclidean_apply (G : Matrix κ ι ℝ) (η : κ → ℝ)
    (yBar : EuclideanSpace ℝ ι) (i : ι) :
    affineSubspaceProjEuclidean G η yBar i = affineSubspaceProj G η yBar.ofLp i := rfl

/-- **Exact Euclidean feasibility**: under `Function.Injective Gᵀ.mulVec`,
`G *ᵥ (affineSubspaceProjEuclidean G η yBar).ofLp = η`. -/
theorem mulVec_ofLp_affineSubspaceProjEuclidean {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) (yBar : EuclideanSpace ℝ ι) :
    G *ᵥ (affineSubspaceProjEuclidean G η yBar).ofLp = η :=
  mulVec_affineSubspaceProj hG η yBar.ofLp

private lemma inner_sub_affineSubspaceProjEuclidean_eq_zero {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) {η : κ → ℝ} (yBar : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : G *ᵥ y.ofLp = η) :
    ⟪y - affineSubspaceProjEuclidean G η yBar,
      affineSubspaceProjEuclidean G η yBar - yBar⟫_ℝ = 0 := by
  have hker : G *ᵥ (y.ofLp - affineSubspaceProj G η yBar.ofLp) = 0 := by
    rw [mulVec_sub, hy, mulVec_affineSubspaceProj hG η yBar.ofLp, sub_self]
  have hres : affineSubspaceProj G η yBar.ofLp - yBar.ofLp =
      -(Gᵀ *ᵥ affineProjDual G η yBar.ofLp) := by
    rw [affineSubspaceProj_def]
    abel
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (affineSubspaceProj G η yBar.ofLp - yBar.ofLp) ⬝ᵥ
    (y.ofLp - affineSubspaceProj G η yBar.ofLp) = 0
  rw [hres, neg_dotProduct, mulVec_transpose, ← dotProduct_mulVec, hker, dotProduct_zero, neg_zero]

/-- **Exact Euclidean Pythagorean identity**: under `Function.Injective Gᵀ.mulVec`, for every
feasible `y : EuclideanSpace ℝ ι` satisfying `G *ᵥ y.ofLp = η`,
`‖y - yBar‖ ^ 2 = ‖affineSubspaceProjEuclidean G η yBar - yBar‖ ^ 2 +
  ‖y - affineSubspaceProjEuclidean G η yBar‖ ^ 2`. -/
theorem norm_sub_sq_eq_affineSubspaceProjEuclidean {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) {η : κ → ℝ} (yBar : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : G *ᵥ y.ofLp = η) :
    ‖y - yBar‖ ^ 2 =
      ‖affineSubspaceProjEuclidean G η yBar - yBar‖ ^ 2 +
        ‖y - affineSubspaceProjEuclidean G η yBar‖ ^ 2 := by
  let p : EuclideanSpace ℝ ι := affineSubspaceProjEuclidean G η yBar
  have hsplit : y - yBar = (y - p) + (p - yBar) := (sub_add_sub_cancel y p yBar).symm
  rw [hsplit, norm_add_sq_real, inner_sub_affineSubspaceProjEuclidean_eq_zero hG yBar hy]
  ring

/-- **Global minimization of half squared Euclidean distance**: under
`Function.Injective Gᵀ.mulVec`, `affineSubspaceProjEuclidean G η yBar` minimizes
`fun y ↦ (1 / 2 : ℝ) * ‖y - yBar‖ ^ 2` over `{y : EuclideanSpace ℝ ι | G *ᵥ y.ofLp = η}`. -/
theorem isMinOn_half_norm_sq_affineSubspaceProjEuclidean {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) (yBar : EuclideanSpace ℝ ι) :
    IsMinOn (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖y - yBar‖ ^ 2)
      {y : EuclideanSpace ℝ ι | G *ᵥ y.ofLp = η}
      (affineSubspaceProjEuclidean G η yBar) := by
  intro y hy
  change (1 / 2 : ℝ) * ‖affineSubspaceProjEuclidean G η yBar - yBar‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖y - yBar‖ ^ 2
  rw [norm_sub_sq_eq_affineSubspaceProjEuclidean hG yBar hy]
  linarith [sq_nonneg ‖y - affineSubspaceProjEuclidean G η yBar‖]

/-- **Unique Euclidean metric optimality characterization**: under `Function.Injective Gᵀ.mulVec`,
`yHat` is feasible (`G *ᵥ yHat.ofLp = η`) and minimizes `fun y ↦ (1 / 2 : ℝ) * ‖y - yBar‖ ^ 2`
over `{y | G *ᵥ y.ofLp = η}` if and only if `yHat = affineSubspaceProjEuclidean G η yBar`. -/
theorem isAffineProjEuclideanOpt_iff_eq {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) {η : κ → ℝ} {yBar yHat : EuclideanSpace ℝ ι} :
    (G *ᵥ yHat.ofLp = η ∧
      IsMinOn (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖y - yBar‖ ^ 2)
        {y : EuclideanSpace ℝ ι | G *ᵥ y.ofLp = η} yHat) ↔
      yHat = affineSubspaceProjEuclidean G η yBar := by
  let p : EuclideanSpace ℝ ι := affineSubspaceProjEuclidean G η yBar
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hle : (1 / 2 : ℝ) * ‖yHat - yBar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖p - yBar‖ ^ 2 :=
      hmin (mulVec_ofLp_affineSubspaceProjEuclidean hG η yBar)
    have hpyth := norm_sub_sq_eq_affineSubspaceProjEuclidean hG yBar hfeas
    have hsq_le : ‖yHat - p‖ ^ 2 ≤ 0 := by linarith
    have hsq_zero : ‖yHat - p‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  · rintro rfl
    exact ⟨mulVec_ofLp_affineSubspaceProjEuclidean hG η yBar,
      isMinOn_half_norm_sq_affineSubspaceProjEuclidean hG η yBar⟩

/-- **Exact inner-product law for differences of Euclidean affine projections**: under
`Function.Injective Gᵀ.mulVec`,
`‖affineSubspaceProjEuclidean G η y₁ - affineSubspaceProjEuclidean G η y₂‖ ^ 2 =
  ⟪y₁ - y₂, affineSubspaceProjEuclidean G η y₁ - affineSubspaceProjEuclidean G η y₂⟫_ℝ`. -/
theorem norm_affineSubspaceProjEuclidean_sub_sq_eq_inner {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) (y₁ y₂ : EuclideanSpace ℝ ι) :
    ‖affineSubspaceProjEuclidean G η y₁ - affineSubspaceProjEuclidean G η y₂‖ ^ 2 =
      ⟪y₁ - y₂, affineSubspaceProjEuclidean G η y₁ - affineSubspaceProjEuclidean G η y₂⟫_ℝ := by
  let p₁ : EuclideanSpace ℝ ι := affineSubspaceProjEuclidean G η y₁
  let p₂ : EuclideanSpace ℝ ι := affineSubspaceProjEuclidean G η y₂
  have hker : G *ᵥ (p₁ - p₂).ofLp = 0 := by
    change G *ᵥ (p₁.ofLp - p₂.ofLp) = 0
    rw [mulVec_sub, mulVec_ofLp_affineSubspaceProjEuclidean hG η y₁,
      mulVec_ofLp_affineSubspaceProjEuclidean hG η y₂, sub_self]
  have horth : ⟪(y₁ - p₁) - (y₂ - p₂), p₁ - p₂⟫_ℝ = 0 := by
    have hdiff : ((y₁ - p₁) - (y₂ - p₂)).ofLp =
        Gᵀ *ᵥ (affineProjDual G η y₁.ofLp - affineProjDual G η y₂.ofLp) := by
      change (y₁.ofLp - affineSubspaceProj G η y₁.ofLp) -
          (y₂.ofLp - affineSubspaceProj G η y₂.ofLp) = _
      rw [affineSubspaceProj_def, affineSubspaceProj_def, mulVec_sub]
      abel
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hdiff,
      mulVec_transpose, ← dotProduct_mulVec, hker, dotProduct_zero]
  have hsplit : y₁ - y₂ = (p₁ - p₂) + ((y₁ - p₁) - (y₂ - p₂)) := by abel
  rw [hsplit, inner_add_left, horth, add_zero, real_inner_self_eq_norm_sq]

/-- **Firm non-expansiveness** of `PaperLib.Optimization.affineSubspaceProjEuclidean` under
`Function.Injective Gᵀ.mulVec`. -/
theorem norm_affineSubspaceProjEuclidean_sub_sq_le_inner {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) (y₁ y₂ : EuclideanSpace ℝ ι) :
    ‖affineSubspaceProjEuclidean G η y₁ - affineSubspaceProjEuclidean G η y₂‖ ^ 2 ≤
      ⟪y₁ - y₂, affineSubspaceProjEuclidean G η y₁ - affineSubspaceProjEuclidean G η y₂⟫_ℝ :=
  (norm_affineSubspaceProjEuclidean_sub_sq_eq_inner hG η y₁ y₂).le

/-- **`1`-Lipschitz non-expansiveness** of `PaperLib.Optimization.affineSubspaceProjEuclidean`
under `Function.Injective Gᵀ.mulVec`. -/
theorem lipschitzWith_one_affineSubspaceProjEuclidean {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) :
    LipschitzWith 1 (affineSubspaceProjEuclidean G η) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let d : EuclideanSpace ℝ ι :=
    affineSubspaceProjEuclidean G η y₁ - affineSubspaceProjEuclidean G η y₂
  have hfirm : ‖d‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖d‖ :=
    (norm_affineSubspaceProjEuclidean_sub_sq_le_inner hG η y₁ y₂).trans (real_inner_le_norm _ _)
  by_cases hd : ‖d‖ = 0
  · rw [hd]
    exact norm_nonneg _
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
    nlinarith

section FDeriv

variable [DecidableEq ι]

/-- **Exact Fréchet derivative of `PaperLib.Optimization.affineSubspaceProjEuclidean`**: under
`Function.Injective Gᵀ.mulVec`, `affineSubspaceProjEuclidean G η` has constant Fréchet derivative
`(kerProjector G).toEuclideanLin.toContinuousLinearMap` at every `yBar : EuclideanSpace ℝ ι`. -/
theorem hasFDerivAt_affineSubspaceProjEuclidean {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) (yBar : EuclideanSpace ℝ ι) :
    HasFDerivAt (affineSubspaceProjEuclidean G η)
      (kerProjector G).toEuclideanLin.toContinuousLinearMap yBar := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (kerProjector G).toEuclideanLin.toContinuousLinearMap
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 ((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ η)
  have heq : affineSubspaceProjEuclidean G η = fun y ↦ L y + c := by
    ext y : 1
    apply WithLp.ofLp_injective 2
    change affineSubspaceProj G η y.ofLp = kerProjector G *ᵥ y.ofLp + (Gᵀ * (G * Gᵀ)⁻¹) *ᵥ η
    exact affineSubspaceProj_eq_kerProjector_add hG η y.ofLp
  rw [heq]
  exact L.hasFDerivAt.add_const c

/-- Simplification rule for `fderiv ℝ (affineSubspaceProjEuclidean G η) yBar` under
`Function.Injective Gᵀ.mulVec`. -/
@[simp]
theorem fderiv_affineSubspaceProjEuclidean {G : Matrix κ ι ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (η : κ → ℝ) (yBar : EuclideanSpace ℝ ι) :
    fderiv ℝ (affineSubspaceProjEuclidean G η) yBar =
      (kerProjector G).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_affineSubspaceProjEuclidean hG η yBar).fderiv

end FDeriv

end AffineProjEuclidean

/-! ### 2. Slack-Augmented Block-Triangular Constraint Matrices and Redundant-Row Invariance -/

section SlackBlockMatrix

section Defs

variable {κ₁ κ₂ ι₁ : Type*} [DecidableEq κ₂]

/-- Block lower-triangular constraint matrix `[[A, 0], [C, 1]]` converting linear equalities
`A *ᵥ x = b` and slack-augmented linear inequalities `C *ᵥ x + s = d` into standard affine equality
form on `ι₁ ⊕ κ₂`. -/
@[expose] def slackBlockMatrix (A : Matrix κ₁ ι₁ ℝ) (C : Matrix κ₂ ι₁ ℝ) :
    Matrix (κ₁ ⊕ κ₂) (ι₁ ⊕ κ₂) ℝ :=
  Matrix.fromBlocks A 0 C 1

/-- Definitional unfolding of `PaperLib.Optimization.slackBlockMatrix`. -/
theorem slackBlockMatrix_def (A : Matrix κ₁ ι₁ ℝ) (C : Matrix κ₂ ι₁ ℝ) :
    slackBlockMatrix A C = Matrix.fromBlocks A 0 C 1 := rfl

end Defs

section MulVec

variable {κ₁ κ₂ ι₁ : Type*} [Fintype κ₂] [DecidableEq κ₂] [Fintype ι₁]

@[simp, grind =]
theorem mulVec_slackBlockMatrix_sumElim (A : Matrix κ₁ ι₁ ℝ) (C : Matrix κ₂ ι₁ ℝ)
    (x : ι₁ → ℝ) (s : κ₂ → ℝ) :
    slackBlockMatrix A C *ᵥ Sum.elim x s = Sum.elim (A *ᵥ x) (C *ᵥ x + s) := by
  rw [slackBlockMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero, one_mulVec]

/-- Block system equivalence: `slackBlockMatrix A C *ᵥ Sum.elim x s = Sum.elim b d` holds if and
only if `A *ᵥ x = b` and `C *ᵥ x + s = d`. -/
theorem mulVec_slackBlockMatrix_eq_sumElim_iff (A : Matrix κ₁ ι₁ ℝ) (C : Matrix κ₂ ι₁ ℝ)
    (x : ι₁ → ℝ) (s : κ₂ → ℝ) (b : κ₁ → ℝ) (d : κ₂ → ℝ) :
    slackBlockMatrix A C *ᵥ Sum.elim x s = Sum.elim b d ↔ A *ᵥ x = b ∧ C *ᵥ x + s = d := by
  rw [mulVec_slackBlockMatrix_sumElim]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨hb, hd⟩
    ext (i | j)
    · exact congrFun hb i
    · exact congrFun hd j

end MulVec

section FullRowRank

variable {κ₁ κ₂ ι₁ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₂]

private lemma transpose_slackBlockMatrix_mulVec_sumElim (A : Matrix κ₁ ι₁ ℝ) (C : Matrix κ₂ ι₁ ℝ)
    (u : κ₁ → ℝ) (v : κ₂ → ℝ) :
    (slackBlockMatrix A C)ᵀ *ᵥ Sum.elim u v = Sum.elim (Aᵀ *ᵥ u + Cᵀ *ᵥ v) v := by
  rw [slackBlockMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, zero_add, one_mulVec]

/-- **Bidirectional full-row-rank equivalence for `PaperLib.Optimization.slackBlockMatrix`**:
`(slackBlockMatrix A C)ᵀ.mulVec` is injective if and only if `Aᵀ.mulVec` is injective, irrespective
of any rank deficiency or duplicate rows in `C`. -/
theorem injective_transpose_mulVec_slackBlockMatrix_iff (A : Matrix κ₁ ι₁ ℝ) (C : Matrix κ₂ ι₁ ℝ) :
    Function.Injective (slackBlockMatrix A C)ᵀ.mulVec ↔ Function.Injective Aᵀ.mulVec := by
  constructor
  · intro hinj u₁ u₂ hu
    have heq : (slackBlockMatrix A C)ᵀ *ᵥ Sum.elim u₁ 0 =
        (slackBlockMatrix A C)ᵀ *ᵥ Sum.elim u₂ 0 := by
      rw [transpose_slackBlockMatrix_mulVec_sumElim, transpose_slackBlockMatrix_mulVec_sumElim,
        mulVec_zero, add_zero, add_zero, hu]
    have hsum := hinj heq
    ext k
    exact congrFun hsum (Sum.inl k)
  · intro hinj w₁ w₂ hw
    have hw₁ : Sum.elim (w₁ ∘ Sum.inl) (w₁ ∘ Sum.inr) = w₁ := by ext (_ | _) <;> rfl
    have hw₂ : Sum.elim (w₂ ∘ Sum.inl) (w₂ ∘ Sum.inr) = w₂ := by ext (_ | _) <;> rfl
    rw [← hw₁, ← hw₂, transpose_slackBlockMatrix_mulVec_sumElim,
      transpose_slackBlockMatrix_mulVec_sumElim] at hw
    have hv : w₁ ∘ Sum.inr = w₂ ∘ Sum.inr := funext fun j ↦ congrFun hw (Sum.inr j)
    have hAu : Aᵀ *ᵥ (w₁ ∘ Sum.inl) = Aᵀ *ᵥ (w₂ ∘ Sum.inl) := by
      have hinl : Aᵀ *ᵥ (w₁ ∘ Sum.inl) + Cᵀ *ᵥ (w₁ ∘ Sum.inr) =
          Aᵀ *ᵥ (w₂ ∘ Sum.inl) + Cᵀ *ᵥ (w₂ ∘ Sum.inr) :=
        funext fun i ↦ congrFun hw (Sum.inl i)
      rw [hv] at hinl
      exact add_right_cancel hinl
    have hu : w₁ ∘ Sum.inl = w₂ ∘ Sum.inl := hinj hAu
    rw [← hw₁, ← hw₂, hu, hv]

variable [Fintype ι₁]

/-- **Positive-definiteness of the slack-augmented Gram matrix**: if `Aᵀ.mulVec` is injective,
then `slackBlockMatrix A C * (slackBlockMatrix A C)ᵀ` is positive definite for every `C`. -/
theorem posDef_slackBlockMatrix_mul_transpose {A : Matrix κ₁ ι₁ ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (C : Matrix κ₂ ι₁ ℝ) :
    (slackBlockMatrix A C * (slackBlockMatrix A C)ᵀ).PosDef :=
  posDef_mul_transpose_of_injective ((injective_transpose_mulVec_slackBlockMatrix_iff A C).mpr hA)

/-- **Invertibility (`IsUnit`) of the slack-augmented Gram matrix** under
`Function.Injective Aᵀ.mulVec`. -/
theorem isUnit_slackBlockMatrix_mul_transpose [DecidableEq κ₁] {A : Matrix κ₁ ι₁ ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (C : Matrix κ₂ ι₁ ℝ) :
    IsUnit (slackBlockMatrix A C * (slackBlockMatrix A C)ᵀ) :=
  (posDef_slackBlockMatrix_mul_transpose hA C).isUnit

end FullRowRank

section RedundantRowInvariance

variable {κ₁ κ₂ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]

/-- Pointwise equivalence under redundant linear row combinations `(R * A) *ᵥ x = R *ᵥ b`. -/
theorem mulVec_and_mul_mulVec_iff (A : Matrix κ₁ ι₁ ℝ) (b : κ₁ → ℝ) (R : Matrix κ₂ κ₁ ℝ)
    (x : ι₁ → ℝ) :
    (A *ᵥ x = b ∧ (R * A) *ᵥ x = R *ᵥ b) ↔ A *ᵥ x = b :=
  ⟨And.left, fun h ↦ ⟨h, by rw [← mulVec_mulVec, h]⟩⟩

/-- **Redundant-row elimination invariance**: adjoining or eliminating linear combinations
`(R * A) *ᵥ x = R *ᵥ b` of `A *ᵥ x = b` leaves the affine solution set unchanged. -/
theorem setOf_mulVec_and_mul_mulVec_eq (A : Matrix κ₁ ι₁ ℝ) (b : κ₁ → ℝ) (R : Matrix κ₂ κ₁ ℝ) :
    {x : ι₁ → ℝ | A *ᵥ x = b ∧ (R * A) *ᵥ x = R *ᵥ b} = {x : ι₁ → ℝ | A *ᵥ x = b} := by
  ext x
  exact mulVec_and_mul_mulVec_iff A b R x

end RedundantRowInvariance

end SlackBlockMatrix

/-! ### 3. Joint Smoothness and Fréchet Differentiability of `MLPSpec` Realizations -/

section MLPDifferentiability

/-- Realization of a multilayer perceptron specification `A : TauCeti.Neuromanifold.MLPSpec ℝ L` on
Euclidean parameter space `EuclideanSpace ℝ A.ParameterIndex` and Euclidean input space
`EuclideanSpace ℝ (Fin (A.width 0))` valued in `EuclideanSpace ℝ (Fin (A.width (Fin.last L)))`. -/
@[expose] noncomputable def mlpRealizeEuclidean {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : EuclideanSpace ℝ A.ParameterIndex) (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    EuclideanSpace ℝ (Fin (A.width (Fin.last L))) :=
  WithLp.toLp 2 (A.realize (A.parameterEquiv θ.ofLp) x.ofLp)

/-- Definitional unfolding of `PaperLib.Optimization.mlpRealizeEuclidean`. -/
theorem mlpRealizeEuclidean_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : EuclideanSpace ℝ A.ParameterIndex) (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    mlpRealizeEuclidean A θ x = WithLp.toLp 2 (A.realize (A.parameterEquiv θ.ofLp) x.ofLp) := rfl

@[simp, grind =]
theorem ofLp_mlpRealizeEuclidean {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : EuclideanSpace ℝ A.ParameterIndex) (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (mlpRealizeEuclidean A θ x).ofLp = A.realize (A.parameterEquiv θ.ofLp) x.ofLp := rfl

@[simp, grind =]
theorem mlpRealizeEuclidean_apply {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : EuclideanSpace ℝ A.ParameterIndex) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (o : Fin (A.width (Fin.last L))) :
    mlpRealizeEuclidean A θ x o = A.realize (A.parameterEquiv θ.ofLp) x.ofLp o := rfl

private abbrev MLPJointSpace {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) : Type :=
  EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0))

private def mlpParamCoordCLM {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (idx : A.ParameterIndex) : MLPJointSpace A →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : A.ParameterIndex ↦ ℝ) idx).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ A.ParameterIndex)
      (EuclideanSpace ℝ (Fin (A.width 0))))

private def mlpInputCoordCLM {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (o : Fin (A.width 0)) : MLPJointSpace A →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin (A.width 0) ↦ ℝ) o).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ A.ParameterIndex)
      (EuclideanSpace ℝ (Fin (A.width 0))))

private lemma evalPrefix_parameterEquiv_succ_apply {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : EuclideanSpace ℝ A.ParameterIndex) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (i : Fin L) (o : Fin (A.width i.succ)) :
    A.evalPrefix (A.parameterEquiv θ.ofLp) x.ofLp i.succ o =
      A.layerActivation i
        ((∑ j : Fin (A.width i.castSucc),
            θ.ofLp ⟨i, Sum.inl (o, j)⟩ *
              A.evalPrefix (A.parameterEquiv θ.ofLp) x.ofLp i.castSucc j) +
          θ.ofLp ⟨i, Sum.inr o⟩) := by
  rw [A.evalPrefix_succ]
  simp only [mulVec, dotProduct, A.parameterEquiv_apply_fst, A.parameterEquiv_apply_snd]

private lemma differentiable_layerActivation {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), Differentiable ℝ (A.activation j)) (i : Fin L) :
    Differentiable ℝ (A.layerActivation i) := by
  by_cases hi : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hi]; exact hσ ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact differentiable_id

private lemma contDiff_layerActivation {L : ℕ} {n : WithTop ℕ∞}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) (i : Fin L) :
    ContDiff ℝ n (A.layerActivation i) := by
  by_cases hi : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hi]; exact hσ ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact contDiff_id

private lemma differentiable_evalPrefix_coord {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), Differentiable ℝ (A.activation j)) :
    ∀ (i : Fin (L + 1)) (o : Fin (A.width i)),
      Differentiable ℝ (fun p : MLPJointSpace A ↦
        A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp i o) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro o
    have hclm : (fun p : MLPJointSpace A ↦ A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp 0 o) =
        mlpInputCoordCLM A o := by ext p; rw [A.evalPrefix_zero]; rfl
    exact hclm ▸ (mlpInputCoordCLM A o).differentiable
  | succ i ih =>
    intro o
    have heq : (fun p : MLPJointSpace A ↦
          A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp i.succ o) =
        (A.layerActivation i) ∘ fun p : MLPJointSpace A ↦
          (∑ j : Fin (A.width i.castSucc),
              mlpParamCoordCLM A ⟨i, Sum.inl (o, j)⟩ p *
                A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp i.castSucc j) +
            mlpParamCoordCLM A ⟨i, Sum.inr o⟩ p := by
      ext p; exact evalPrefix_parameterEquiv_succ_apply A p.1 p.2 i o
    rw [heq]
    exact (differentiable_layerActivation A hσ i).comp
      ((Differentiable.fun_sum fun j _ ↦
          (mlpParamCoordCLM A ⟨i, Sum.inl (o, j)⟩).differentiable.mul (ih j)).add
        (mlpParamCoordCLM A ⟨i, Sum.inr o⟩).differentiable)

private lemma contDiff_evalPrefix_coord {L : ℕ} {n : WithTop ℕ∞}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) :
    ∀ (i : Fin (L + 1)) (o : Fin (A.width i)),
      ContDiff ℝ n (fun p : MLPJointSpace A ↦
        A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp i o) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro o
    have hclm : (fun p : MLPJointSpace A ↦ A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp 0 o) =
        mlpInputCoordCLM A o := by ext p; rw [A.evalPrefix_zero]; rfl
    exact hclm ▸ (mlpInputCoordCLM A o).contDiff
  | succ i ih =>
    intro o
    have heq : (fun p : MLPJointSpace A ↦
          A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp i.succ o) =
        (A.layerActivation i) ∘ fun p : MLPJointSpace A ↦
          (∑ j : Fin (A.width i.castSucc),
              mlpParamCoordCLM A ⟨i, Sum.inl (o, j)⟩ p *
                A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp i.castSucc j) +
            mlpParamCoordCLM A ⟨i, Sum.inr o⟩ p := by
      ext p; exact evalPrefix_parameterEquiv_succ_apply A p.1 p.2 i o
    rw [heq]
    exact (contDiff_layerActivation A hσ i).comp
      ((ContDiff.sum fun j _ ↦
          (mlpParamCoordCLM A ⟨i, Sum.inl (o, j)⟩).contDiff.mul (ih j)).add
        (mlpParamCoordCLM A ⟨i, Sum.inr o⟩).contDiff)

/-- **Joint Fréchet differentiability of `PaperLib.Optimization.mlpRealizeEuclidean`**: if every
hidden activation `A.activation j` (`j : Fin (L - 1)`) is differentiable over `ℝ`, then
`fun p ↦ mlpRealizeEuclidean A p.1 p.2` is everywhere Fréchet differentiable on the product of
Euclidean parameter and input spaces. -/
theorem differentiable_mlpRealizeEuclidean {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), Differentiable ℝ (A.activation j)) :
    Differentiable ℝ
      (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
        mlpRealizeEuclidean A p.1 p.2) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ)).symm
  have heq : (fun p : MLPJointSpace A ↦ mlpRealizeEuclidean A p.1 p.2) =
      e.toContinuousLinearMap ∘ fun p : MLPJointSpace A ↦
        fun o : Fin (A.width (Fin.last L)) ↦
          A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp (Fin.last L) o := by
    ext p o; rw [mlpRealizeEuclidean_apply, A.realize_def]; rfl
  exact heq ▸ e.toContinuousLinearMap.differentiable.comp
    (differentiable_pi.mpr (differentiable_evalPrefix_coord A hσ (Fin.last L)))

/-- **Parameter-space Fréchet differentiability** of `PaperLib.Optimization.mlpRealizeEuclidean` at
any fixed input `x`. -/
theorem differentiable_mlpRealizeEuclidean_left {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), Differentiable ℝ (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    Differentiable ℝ (fun θ : EuclideanSpace ℝ A.ParameterIndex ↦ mlpRealizeEuclidean A θ x) :=
  (differentiable_mlpRealizeEuclidean A hσ).comp (differentiable_id.prodMk (differentiable_const x))

/-- **Input-space Fréchet differentiability** of `PaperLib.Optimization.mlpRealizeEuclidean` at any
fixed parameter vector `θ`. -/
theorem differentiable_mlpRealizeEuclidean_right {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), Differentiable ℝ (A.activation j))
    (θ : EuclideanSpace ℝ A.ParameterIndex) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ mlpRealizeEuclidean A θ x) :=
  (differentiable_mlpRealizeEuclidean A hσ).comp ((differentiable_const θ).prodMk differentiable_id)

/-- **Joint `C^n` smoothness of `PaperLib.Optimization.mlpRealizeEuclidean`**: if every hidden
activation `A.activation j` (`j : Fin (L - 1)`) is `ContDiff ℝ n` (`n : WithTop ℕ∞`), then
`fun p ↦ mlpRealizeEuclidean A p.1 p.2` is `ContDiff ℝ n`. -/
theorem contDiff_mlpRealizeEuclidean {L : ℕ} {n : WithTop ℕ∞}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
        mlpRealizeEuclidean A p.1 p.2) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (A.width (Fin.last L)) ↦ ℝ)).symm
  have heq : (fun p : MLPJointSpace A ↦ mlpRealizeEuclidean A p.1 p.2) =
      e.toContinuousLinearMap ∘ fun p : MLPJointSpace A ↦
        fun o : Fin (A.width (Fin.last L)) ↦
          A.evalPrefix (A.parameterEquiv p.1.ofLp) p.2.ofLp (Fin.last L) o := by
    ext p o; rw [mlpRealizeEuclidean_apply, A.realize_def]; rfl
  exact heq ▸ e.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr (contDiff_evalPrefix_coord A hσ (Fin.last L)))

/-- **Parameter-space `C^n` smoothness** of `PaperLib.Optimization.mlpRealizeEuclidean` at any fixed
input `x`. -/
theorem contDiff_mlpRealizeEuclidean_left {L : ℕ} {n : WithTop ℕ∞}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    ContDiff ℝ n (fun θ : EuclideanSpace ℝ A.ParameterIndex ↦ mlpRealizeEuclidean A θ x) :=
  (contDiff_mlpRealizeEuclidean A hσ).comp (contDiff_id.prodMk contDiff_const)

/-- **Input-space `C^n` smoothness** of `PaperLib.Optimization.mlpRealizeEuclidean` at any fixed
parameter vector `θ`. -/
theorem contDiff_mlpRealizeEuclidean_right {L : ℕ} {n : WithTop ℕ∞}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hσ : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j))
    (θ : EuclideanSpace ℝ A.ParameterIndex) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ mlpRealizeEuclidean A θ x) :=
  (contDiff_mlpRealizeEuclidean A hσ).comp (contDiff_const.prodMk contDiff_id)

end MLPDifferentiability

/-! ### 4. Concrete `Fin` Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive slack-augmented affine projection witness on `κ₁ = Fin 1, κ₂ = Fin 1, ι₁ = Fin 2`**:
for `A = [1, 0]`, `C = [0, 1]`, `η = Sum.elim ![1] ![2]`, and infeasible `yBar = 0`,
`G = slackBlockMatrix A C` has injective transpose, `G *ᵥ yBar ≠ η`, `affineSubspaceProj G η yBar`
strictly moves `yBar` to `Sum.elim ![1, 1] ![1]` satisfying `G *ᵥ yHat = η` with strictly positive
slack `1 > 0` and dual multiplier `Sum.elim ![-1] ![-1]`, and `kerProjector G` couples the second
primal coordinate with the slack coordinate via `((u₁ - σ₀) / 2, -(u₁ - σ₀) / 2)`. -/
theorem exists_slack_affineSubspaceProj_witness_fin1_fin2 :
    ∃ (A C : Matrix (Fin 1) (Fin 2) ℝ) (b d : Fin 1 → ℝ)
      (yBar : Fin 2 ⊕ Fin 1 → ℝ),
      let G := slackBlockMatrix A C
      let η := Sum.elim b d
      Function.Injective Gᵀ.mulVec ∧
      G *ᵥ yBar ≠ η ∧
      affineSubspaceProj G η yBar ≠ yBar ∧
      affineSubspaceProj G η yBar = Sum.elim ![1, 1] ![1] ∧
      affineProjDual G η yBar = Sum.elim ![-1] ![-1] ∧
      G *ᵥ affineSubspaceProj G η yBar = η ∧
      IsAffineProjKKT G η yBar (affineSubspaceProj G η yBar) (affineProjDual G η yBar) ∧
      ∀ (u : Fin 2 → ℝ) (σ : Fin 1 → ℝ),
        kerProjector G *ᵥ Sum.elim u σ =
          Sum.elim ![0, (u 1 - σ 0) / 2] ![-(u 1 - σ 0) / 2] := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  let b : Fin 1 → ℝ := ![1]
  let d : Fin 1 → ℝ := ![2]
  let yBar : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![0, 0] ![0]
  let G : Matrix (Fin 1 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := slackBlockMatrix A C
  let η : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim b d
  have hA_inj : Function.Injective Aᵀ.mulVec := fun u₁ u₂ heq ↦ by
    ext i
    fin_cases i
    simpa [A, mulVec, dotProduct] using congrFun heq 0
  have hG_inj : Function.Injective Gᵀ.mulVec :=
    (injective_transpose_mulVec_slackBlockMatrix_iff A C).mpr hA_inj
  have hGGt : G * Gᵀ =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [G, slackBlockMatrix_def, A, C, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  have hinv_GGt : (G * Gᵀ)⁻¹ =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    apply Matrix.inv_eq_right_inv
    rw [hGGt]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hyBar_infeas : G *ᵥ yBar ≠ η := fun h ↦ by
    have h0 := congrFun h (Sum.inl 0)
    simp [G, yBar, η, b, A, mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hdual : affineProjDual G η yBar = Sum.elim ![-1] ![-1] := by
    rw [affineProjDual_def, hinv_GGt]
    ext (i | i) <;> fin_cases i <;>
      simp [G, yBar, η, b, d, A, C, mulVec, dotProduct]
  have hproj : affineSubspaceProj G η yBar = Sum.elim ![1, 1] ![1] := by
    rw [affineSubspaceProj_def, hdual]
    ext (i | i) <;> fin_cases i <;>
      simp [G, slackBlockMatrix_def, yBar, A, C, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_mulVec]
  have hmove : affineSubspaceProj G η yBar ≠ yBar := by
    rw [hproj]
    intro h
    have h0 := congrFun h (Sum.inl 0)
    simp [yBar] at h0
  have hfeas : G *ᵥ affineSubspaceProj G η yBar = η :=
    mulVec_affineSubspaceProj hG_inj η yBar
  have hkkt : IsAffineProjKKT G η yBar (affineSubspaceProj G η yBar) (affineProjDual G η yBar) :=
    (isAffineProjKKT_iff_eq hG_inj).mpr ⟨rfl, rfl⟩
  have hker : ∀ (u : Fin 2 → ℝ) (σ : Fin 1 → ℝ),
      kerProjector G *ᵥ Sum.elim u σ =
        Sum.elim ![0, (u 1 - σ 0) / 2] ![-(u 1 - σ 0) / 2] := by
    intro u σ
    rw [kerProjector_eq_one_sub_transpose_mul_inv_mul hG_inj, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, hinv_GGt]
    ext (i | i) <;> fin_cases i <;>
      simp [G, slackBlockMatrix_def, A, C, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_mulVec, Matrix.mul_apply, mulVec, dotProduct] <;> ring
  exact ⟨A, C, b, d, yBar, hG_inj, hyBar_infeas, hmove, hproj, hdual, hfeas, hkkt, hker⟩

/-- **Rank-deficient sharpness witness on `Fin 2`**: for the consistent duplicate-row system
`G = [[1, 0], [1, 0]]` and `η = ![1, 1] ∈ Set.range G.mulVec`, `Gᵀ.mulVec` is not injective and
`G *ᵥ affineSubspaceProj G η yBar ≠ η` at `yBar = 0`. -/
theorem exists_affineSubspaceProj_not_injective_counterexample_fin2 :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (η yBar : Fin 2 → ℝ),
      ¬ Function.Injective Gᵀ.mulVec ∧
      η ∈ Set.range G.mulVec ∧
      G *ᵥ affineSubspaceProj G η yBar ≠ η := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let η : Fin 2 → ℝ := ![1, 1]
  let yBar : Fin 2 → ℝ := 0
  have hnot_inj : ¬ Function.Injective Gᵀ.mulVec := fun hinj ↦ by
    have heq : Gᵀ *ᵥ ![1, -1] = Gᵀ *ᵥ ![0, 0] := by
      ext i
      fin_cases i <;> simp [G, mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := congrFun (hinj heq) 0
    norm_num at h0
  have hcons : η ∈ Set.range G.mulVec := by
    refine ⟨![1, 0], ?_⟩
    ext i
    fin_cases i <;> simp [G, η, mulVec, dotProduct]
  have hGGt : G * Gᵀ = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply]
  have hdet : (G * Gᵀ).det = 0 := by
    rw [hGGt, Matrix.det_fin_two]
    simp
  have hinv_zero : (G * Gᵀ)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet])
  have hproj_zero : affineSubspaceProj G η yBar = 0 := by
    rw [affineSubspaceProj_def, affineProjDual_def, hinv_zero, zero_mulVec, mulVec_zero, sub_zero]
  have hne : G *ᵥ affineSubspaceProj G η yBar ≠ η := by
    rw [hproj_zero, mulVec_zero]
    intro h
    have h0 := congrFun h 0
    simp [η] at h0
  exact ⟨G, η, yBar, hnot_inj, hcons, hne⟩

/-- **Smooth multilayer perceptron realization witness (`L = 2`)**: the depth-`2` specification on
widths `![2, 2, 1]` with quadratic hidden activation `t ↦ t ^ 2` has jointly `C^∞` and everywhere
Fréchet differentiable `PaperLib.Optimization.mlpRealizeEuclidean` and attains a nonzero output. -/
theorem exists_mlpRealizeEuclidean_contDiff_witness_fin2 :
    ∃ (A : TauCeti.Neuromanifold.MLPSpec ℝ 2)
      (θ : EuclideanSpace ℝ A.ParameterIndex)
      (x : EuclideanSpace ℝ (Fin (A.width 0))),
      ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
          mlpRealizeEuclidean A p.1 p.2) ∧
      Differentiable ℝ
        (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
          mlpRealizeEuclidean A p.1 p.2) ∧
      mlpRealizeEuclidean A θ x ≠ 0 := by
  let A : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := ![2, 2, 1]
      activation := fun _ t ↦ t ^ 2 }
  have hcont : ∀ j : Fin (2 - 1), ContDiff ℝ (⊤ : WithTop ℕ∞) (A.activation j) :=
    fun _ ↦ contDiff_id.pow 2
  have hdiff : ∀ j : Fin (2 - 1), Differentiable ℝ (A.activation j) :=
    fun j ↦ (hcont j).differentiable (by simp)
  let θ_param : A.Parameters := fun i ↦
    if i.val = 0 then (0, fun _ ↦ 0)
    else (0, fun _ ↦ 1)
  let θ : EuclideanSpace ℝ A.ParameterIndex := WithLp.toLp 2 (A.parameterEquiv.symm θ_param)
  let x : EuclideanSpace ℝ (Fin (A.width 0)) := 0
  let o₀ : Fin (A.width (Fin.last 2)) := ⟨0, by simp [A]⟩
  have hne : mlpRealizeEuclidean A θ x ≠ 0 := by
    intro h0
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin (A.width (Fin.last 2))) ↦ z.ofLp o₀) h0
    rw [ofLp_mlpRealizeEuclidean] at hval
    have hθ : A.parameterEquiv θ.ofLp = θ_param := A.parameterEquiv.apply_symm_apply θ_param
    rw [hθ, A.realize_succ] at hval
    simp [θ_param] at hval
  exact ⟨A, θ, x, contDiff_mlpRealizeEuclidean A hcont,
    differentiable_mlpRealizeEuclidean A hdiff, hne⟩

end Witnesses

end PaperLib.Optimization
