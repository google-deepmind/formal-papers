module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Optimization.NonlinearProgramming.CRCQ
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Hessians, Inner-$C^1$ Chain Rules, and Constant-Rank Kernels

Second-order nonsmooth analysis on Hilbert and finite-dimensional Euclidean spaces:

1. **Clarke Generalized Hessian**: `clarkeHessian W x = clarkeJacobian (gradient W) x`,
   nonemptiness, compactness, convexity, $C^2$/strict singleton collapse, self-adjointness via
   `second_derivative_symmetric_of_eventually`, and Euclidean Hessian matrix correspondence with
   `Optimization.hessianMatrix`.
2. **Inner-$C^1$ Clarke Jacobian Chain Rule** (Páles–Zeidan / Clarke): when `Y` is strictly
   differentiable ($C^1$) at `x` and `H` is locally Lipschitz at `Y x`,
   `clarkeJacobian (H ∘ Y) x ⊆ {V.comp (fderiv ℝ Y x) | V ∈ clarkeJacobian H (Y x)}`, together
   with its Euclidean coordinate matrix form.
3. **Second-Order Necessary Condition for $C^{1,1}$ Minimizers** (Hiriart-Urruty–Strodiot–Nguyen
   Theorem 3.1): at any local minimizer `x` of `W` with locally Lipschitz gradient,
   `gradient W x = 0` and every direction `d` admits `M ∈ clarkeHessian W x` with `0 ≤ ⟪d, M d⟫_ℝ`.
4. **Squared Distance to Self-Dual Proper Cones**: exact gradient formulas
   `HasGradientAt (fun z ↦ (1 / 2) * ‖K.proj (-z)‖ ^ 2) (-(K.proj (-z))) z`,
   `HasGradientAt (fun z ↦ (1 / 2) * ‖K.proj z‖ ^ 2) (K.proj z) z`, and `1`-Lipschitz
   continuity for any self-dual proper cone `K`.
5. **Lower Hemicontinuity (Inner Semicontinuity) and Kernel–Constant-Rank Equivalence**:
   metric/infimum-distance characterizations of Mathlib's `LowerHemicontinuousAt` and the
   equivalence between lower hemicontinuity (inner semicontinuity) of `y ↦ ker (A y)` and local
   rank constancy of `y ↦ A y`.
6. **Concrete `Fin` / Euclidean witnesses**: a non-singleton piecewise-quadratic $C^{1,1}$ minimizer
   exhibiting Hiriart-Urruty–Strodiot–Nguyen positivity and a `Fin 1 × Fin 1` rank-drop failure of
   kernel lower hemicontinuity.

## Main declarations

- `VariationalAnalysis.clarkeHessian`, `VariationalAnalysis.adjoint_eq_self_of_mem_clarkeHessian`,
  `VariationalAnalysis.euclideanCLMToMatrix_fderiv_gradient_eq_transpose_hessianMatrix`,
  `VariationalAnalysis.euclideanCLMToMatrix_fderiv_gradient_eq_hessianMatrix`,
  `VariationalAnalysis.euclideanCLMToMatrix_image_clarkeHessian_eq_singleton`.
- `HasStrictFDerivAt.clarkeJacobian_comp_left`, `ContDiffAt.clarkeJacobian_comp_left`,
  `VariationalAnalysis.euclideanCLMToMatrix_clarkeJacobian_comp_left`.
- `VariationalAnalysis.exists_mem_clarkeHessian_inner_nonneg_of_isLocalMin`,
  `VariationalAnalysis.exists_mem_matrix_clarkeHessian_dotProduct_mulVec_nonneg_of_isLocalMin`.
- `VariationalAnalysis.hasGradientAt_halfNormProjSq_neg`,
  `VariationalAnalysis.hasGradientAt_halfNormProjSq`,
  `VariationalAnalysis.lipschitzWith_one_grad_halfNormProjSq_neg`.
- `VariationalAnalysis.lowerHemicontinuousAt_iff_tendsto_infEDist`,
  `VariationalAnalysis.lowerHemicontinuousAt_iff_tendsto_infDist`,
  `VariationalAnalysis.lowerHemicontinuousAt_ker_iff_constantRank`.

## References

* Ellen H. Fukuda, Kosuke Okabe, *A second-order sequential optimality condition for nonlinear
  second-order cone programming problems*, arXiv:2310.01971 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology NNReal Pointwise InnerProductSpace ContDiff

namespace VariationalAnalysis

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext v; rfl

/-! ### 1. Clarke Generalized Hessian and Euclidean Matrix Correspondence -/

section ClarkeHessian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Clarke generalized Hessian** of `W : H → ℝ` at `x`: the Clarke generalized Jacobian of the
Hilbert-space gradient `gradient W` at `x`. -/
noncomputable def clarkeHessian (W : H → ℝ) (x : H) : Set (H →L[ℝ] H) :=
  clarkeJacobian (gradient W) x

/-- Definitional unfolding of `VariationalAnalysis.clarkeHessian`. -/
theorem clarkeHessian_def (W : H → ℝ) (x : H) :
    clarkeHessian W x = clarkeJacobian (gradient W) x := rfl

/-- Membership characterization for `VariationalAnalysis.clarkeHessian`. -/
@[simp, grind =] theorem mem_clarkeHessian_iff {W : H → ℝ} {x : H} {M : H →L[ℝ] H} :
    M ∈ clarkeHessian W x ↔ M ∈ clarkeJacobian (gradient W) x := Iff.rfl

/-- Convexity of `VariationalAnalysis.clarkeHessian`. -/
theorem convex_clarkeHessian (W : H → ℝ) (x : H) : Convex ℝ (clarkeHessian W x) :=
  convex_clarkeJacobian (gradient W) x

/-- When `gradient W` has a strict Fréchet derivative `L` at `x`, `clarkeHessian W x = {L}`. -/
theorem _root_.HasStrictFDerivAt.clarkeHessian_eq_singleton {W : H → ℝ} {L : H →L[ℝ] H} {x : H}
    (hW : HasStrictFDerivAt (gradient W) L x) : clarkeHessian W x = {L} :=
  hW.clarkeJacobian_eq_singleton

/-- When `W` is $C^2$ at `x`, `clarkeHessian W x = {fderiv ℝ (gradient W) x}`. -/
theorem _root_.ContDiffAt.clarkeHessian_eq_singleton {W : H → ℝ} {x : H}
    (hW : ContDiffAt ℝ 2 W x) : clarkeHessian W x = {fderiv ℝ (gradient W) x} := by
  let toDualInv : StrongDual ℝ H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad : gradient W = toDualInv ∘ fderiv ℝ W := by ext y; rfl
  have hgradC1 : ContDiffAt ℝ 1 (gradient W) x := by
    rw [hgrad]
    exact toDualInv.contDiff.contDiffAt.comp x (hW.fderiv_right (m := 1) (by norm_num))
  exact hgradC1.clarkeJacobian_eq_singleton

/-- Symmetry of `fderiv ℝ (gradient W) y` at any point where `W` is locally differentiable and
`gradient W` is differentiable (without $C^2$ regularity). -/
theorem adjoint_fderiv_gradient_eq_self {W : H → ℝ} {y : H}
    (hdiffW : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z)
    (hdiffG : DifferentiableAt ℝ (gradient W) y) :
    (fderiv ℝ (gradient W) y).adjoint = fderiv ℝ (gradient W) y := by
  let toDualCLM : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
  have hfd : fderiv ℝ W = toDualCLM ∘ gradient W := by
    ext z v
    change fderiv ℝ W z v = InnerProductSpace.toDual ℝ H (gradient W z) v
    simp [gradient]
  have hf_ev : ∀ᶠ z in 𝓝 y, HasFDerivAt W (fderiv ℝ W z) z :=
    hdiffW.mono fun _ hz ↦ hz.hasFDerivAt
  have hfd_at : HasFDerivAt (fderiv ℝ W) (toDualCLM.comp (fderiv ℝ (gradient W) y)) y := by
    rw [hfd]
    exact toDualCLM.hasFDerivAt.comp y hdiffG.hasFDerivAt
  have hsymm : ∀ v w : H,
      ⟪fderiv ℝ (gradient W) y w, v⟫_ℝ = ⟪fderiv ℝ (gradient W) y v, w⟫_ℝ := fun v w ↦ by
    have hs := second_derivative_symmetric_of_eventually hf_ev hfd_at v w
    change innerSL ℝ (fderiv ℝ (gradient W) y v) w =
      innerSL ℝ (fderiv ℝ (gradient W) y w) v at hs
    simp only [innerSL_apply_apply] at hs
    simpa [real_inner_comm] using hs.symm
  ext w
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hsymm w v]

private lemma adjoint_smul_real (a : ℝ) (A : H →L[ℝ] H) :
    (a • A).adjoint = a • A.adjoint := by
  ext w
  refine ext_inner_right ℝ fun v ↦ ?_
  simp only [ContinuousLinearMap.adjoint_inner_left, smul_apply, inner_smul_right,
    inner_smul_left, conj_trivial]

/-- Every element `M ∈ clarkeHessian W x` is self-adjoint (`M.adjoint = M`) whenever `W` is
differentiable on a neighborhood of `x`. -/
theorem adjoint_eq_self_of_mem_clarkeHessian {W : H → ℝ} {x : H}
    (hdiffW : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ W z) {M : H →L[ℝ] H}
    (hM : M ∈ clarkeHessian W x) : M.adjoint = M := by
  let S : Set (H →L[ℝ] H) := {A | A.adjoint = A}
  have hS_conv : Convex ℝ S := by
    intro A hA B hB a b _ _ _
    change (a • A + b • B).adjoint = a • A + b • B
    rw [map_add, adjoint_smul_real, adjoint_smul_real, hA, hB]
  have hS_closed : IsClosed S := isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id
  have hB_sub : bouligandJacobian (gradient W) x ⊆ S := by
    rintro B ⟨u, hux, hud, huf⟩
    obtain ⟨U, hU_diff, hU_open, hxU⟩ := eventually_nhds_iff.mp hdiffW
    have hu_ev : ∀ᶠ k in atTop, u k ∈ U := hux.eventually (IsOpen.mem_nhds hU_open hxU)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hu_ev
    have hconst : ∀ k, (fderiv ℝ (gradient W) (u (k + N))).adjoint =
        fderiv ℝ (gradient W) (u (k + N)) := fun k ↦
      adjoint_fderiv_gradient_eq_self
        (Filter.Eventually.mono (IsOpen.mem_nhds hU_open (hN (k + N) (Nat.le_add_left N k)))
          fun z hz ↦ hU_diff z hz)
        (hud (k + N))
    have huf_shift : Tendsto (fun k ↦ fderiv ℝ (gradient W) (u (k + N))) atTop (𝓝 B) :=
      huf.comp (tendsto_add_atTop_nat N)
    have hadj : Tendsto (fun k ↦ (fderiv ℝ (gradient W) (u (k + N))).adjoint) atTop
        (𝓝 B.adjoint) :=
      (ContinuousLinearMap.adjoint.continuous.tendsto B).comp huf_shift
    exact tendsto_nhds_unique (hadj.congr fun k ↦ hconst k) huf_shift
  exact (convexHull_min hB_sub hS_conv hM)

section FiniteDim

variable [FiniteDimensional ℝ H]

/-- Nonemptiness of `VariationalAnalysis.clarkeHessian` when `gradient W` is locally Lipschitz. -/
theorem nonempty_clarkeHessian {W : H → ℝ} {x : H} (hW : LocallyLipschitzAt (gradient W) x) :
    (clarkeHessian W x).Nonempty := by
  obtain ⟨K, U, hU, hlip⟩ := hW
  exact (nonempty_bouligandJacobian hU hlip).mono
    (bouligandJacobian_subset_clarkeJacobian (gradient W) x)

/-- Compactness of `VariationalAnalysis.clarkeHessian` when `gradient W` is locally Lipschitz. -/
theorem isCompact_clarkeHessian {W : H → ℝ} {x : H} (hW : LocallyLipschitzAt (gradient W) x) :
    IsCompact (clarkeHessian W x) := by
  obtain ⟨K, U, hU, hlip⟩ := hW
  exact isCompact_clarkeJacobian hU hlip

end FiniteDim

section EuclideanBridge

variable {n : ℕ}

private lemma ofLp_euclideanCLMToMatrix_mulVec {m k : ℕ}
    (M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (w : EuclideanSpace ℝ (Fin m)) :
    (M w).ofLp = euclideanCLMToMatrix m k M *ᵥ w.ofLp := by
  calc (M w).ofLp
      = (((euclideanCLMToMatrix m k).symm (euclideanCLMToMatrix m k M)) w).ofLp := by
          rw [LinearEquiv.symm_apply_apply]
    _ = euclideanCLMToMatrix m k M *ᵥ w.ofLp := ofLp_euclideanCLMToMatrix_symm_apply _ _

/-- Coordinate transpose correspondence between `fderiv ℝ (gradient W) x` and
`Optimization.hessianMatrix W x`. -/
theorem euclideanCLMToMatrix_fderiv_gradient_eq_transpose_hessianMatrix
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ (fderiv ℝ W) x) :
    euclideanCLMToMatrix n n (fderiv ℝ (gradient W) x) = (Optimization.hessianMatrix W x)ᵀ := by
  ext i j
  rw [euclideanCLMToMatrix_apply, Matrix.transpose_apply,
    Optimization.hessianMatrix_eq_fderiv_gradient hdiff j i]

/-- Under `euclideanCLMToMatrix`, `fderiv ℝ (gradient W) x` equals `Optimization.hessianMatrix W x`
when `W` is differentiable near `x` and `fderiv ℝ W` is differentiable at `x`. -/
theorem euclideanCLMToMatrix_fderiv_gradient_eq_hessianMatrix
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdiffW : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ W y)
    (hdiff : DifferentiableAt ℝ (fderiv ℝ W) x) :
    euclideanCLMToMatrix n n (fderiv ℝ (gradient W) x) = Optimization.hessianMatrix W x := by
  have hsymm : ∀ j i : Fin n,
      Optimization.hessianMatrix W x j i = Optimization.hessianMatrix W x i j := fun j i ↦ by
    simpa [Optimization.hessianMatrix_apply] using
      second_derivative_symmetric_of_eventually (hdiffW.mono fun _ hz ↦ hz.hasFDerivAt)
        hdiff.hasFDerivAt (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  rw [euclideanCLMToMatrix_fderiv_gradient_eq_transpose_hessianMatrix hdiff]
  ext i j
  rw [Matrix.transpose_apply, hsymm j i]

/-- Bilinear evaluation identity `⟪v, M w⟫_ℝ = vᵀ (euclideanCLMToMatrix n m M) w`. -/
theorem inner_eq_dotProduct_mulVec_euclideanCLMToMatrix {n m : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪v, M w⟫_ℝ = v.ofLp ⬝ᵥ (euclideanCLMToMatrix n m M *ᵥ w.ofLp) := by
  have hM := ofLp_euclideanCLMToMatrix_mulVec M w
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrFun hM i
  rw [hi, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- For $C^2$ `W : EuclideanSpace ℝ (Fin n) → ℝ`, the matrix image of `clarkeHessian W x` is the
singleton `{Optimization.hessianMatrix W x}`. -/
theorem euclideanCLMToMatrix_image_clarkeHessian_eq_singleton
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hW : ContDiffAt ℝ 2 W x) :
    euclideanCLMToMatrix n n '' clarkeHessian W x = {Optimization.hessianMatrix W x} := by
  have hdiffW : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ W y :=
    (hW.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ W) x :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hW.clarkeHessian_eq_singleton, Set.image_singleton,
    euclideanCLMToMatrix_fderiv_gradient_eq_hessianMatrix hdiffW hdiff]

end EuclideanBridge

end ClarkeHessian

/-! ### 2. Inner-$C^1$ Clarke Jacobian Composition Rule (`[PA06]` Theorem 5.1) -/

section InnerC1ChainRule

variable {E G W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Inner-$C^1$ Clarke Jacobian chain rule** (Páles–Zeidan / Clarke): if `Y` is strictly
Fréchet differentiable with derivative `DY` at `x` and `H` is locally Lipschitz at `Y x`, then
every element of `clarkeJacobian (H ∘ Y) x` has the form `V.comp DY` for some
`V ∈ clarkeJacobian H (Y x)`. -/
theorem _root_.HasStrictFDerivAt.clarkeJacobian_comp_left {Y : E → G} {H : G → W}
    {DY : E →L[ℝ] G} {x : E} (hY : HasStrictFDerivAt Y DY x)
    (hH : LocallyLipschitzAt H (Y x)) :
    clarkeJacobian (H ∘ Y) x ⊆
      (fun V : G →L[ℝ] W ↦ V.comp DY) '' clarkeJacobian H (Y x) := by
  have hYlip : LocallyLipschitzAt Y x := hY.locallyLipschitzAt
  have hsub := clarkeJacobian_comp_subset hYlip hH
  let φ : (G →L[ℝ] W) →ₗ[ℝ] (E →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ E G W).flip DY |>.toLinearMap
  have himg : {T : E →L[ℝ] W | ∃ A ∈ clarkeJacobian H (Y x), ∃ B ∈ clarkeJacobian Y x,
      T = A.comp B} = φ '' clarkeJacobian H (Y x) := by
    ext T
    rw [hY.clarkeJacobian_eq_singleton]
    simp [φ, eq_comm]
  rw [himg] at hsub
  have hconv : Convex ℝ (φ '' clarkeJacobian H (Y x)) :=
    (convex_clarkeJacobian H (Y x)).linear_image φ
  exact hsub.trans_eq hconv.convexHull_eq

/-- **$C^1$ corollary of the inner Clarke Jacobian chain rule**. -/
theorem _root_.ContDiffAt.clarkeJacobian_comp_left {Y : E → G} {H : G → W} {x : E}
    (hY : ContDiffAt ℝ 1 Y x) (hH : LocallyLipschitzAt H (Y x)) :
    clarkeJacobian (H ∘ Y) x ⊆
      (fun V : G →L[ℝ] W ↦ V.comp (fderiv ℝ Y x)) '' clarkeJacobian H (Y x) :=
  (hY.hasStrictFDerivAt_fderiv one_ne_zero).clarkeJacobian_comp_left hH

/-- Euclidean coordinate matrix form of the inner-$C^1$ Clarke Jacobian chain rule. -/
theorem euclideanCLMToMatrix_clarkeJacobian_comp_left {n s m : ℕ}
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s)}
    {H : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hY : ContDiffAt ℝ 1 Y x)
    (hH : LocallyLipschitzAt H (Y x))
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M ∈ euclideanCLMToMatrix n m '' clarkeJacobian (H ∘ Y) x) :
    ∃ V ∈ euclideanCLMToMatrix s m '' clarkeJacobian H (Y x),
      M = V * euclideanCLMToMatrix n s (fderiv ℝ Y x) := by
  obtain ⟨L, hL, rfl⟩ := hM
  obtain ⟨V, hV, rfl⟩ := hY.clarkeJacobian_comp_left hH hL
  refine ⟨euclideanCLMToMatrix s m V, ⟨V, hV, rfl⟩, ?_⟩
  ext i j
  have hcomp : ((V.comp (fderiv ℝ Y x)) (EuclideanSpace.single j (1 : ℝ))).ofLp =
      (euclideanCLMToMatrix s m V * euclideanCLMToMatrix n s (fderiv ℝ Y x)) *ᵥ
        (EuclideanSpace.single j (1 : ℝ)).ofLp := by
    rw [← Matrix.mulVec_mulVec, ContinuousLinearMap.comp_apply,
      ofLp_euclideanCLMToMatrix_mulVec V, ofLp_euclideanCLMToMatrix_mulVec (fderiv ℝ Y x)]
  have hcol := congrFun hcomp i
  rw [euclideanCLMToMatrix_apply]
  change ((V.comp (fderiv ℝ Y x)) (EuclideanSpace.single j (1 : ℝ))).ofLp i = _
  rw [hcol]
  simp [Matrix.mulVec_single]

end InnerC1ChainRule

/-! ### 3. Second-Order Necessary Optimality (`[HI84]` Theorem 3.1) -/

section SecondOrderC11

private lemma hasDerivAt_clamp_ext {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ s ∈ Icc (-r) r, HasDerivAt f (g s) s) :
    ∀ s : ℝ,
      HasDerivAt (fun t ↦ if t < -r then f (-r) + g (-r) * (t + r)
          else if t ≤ r then f t else f r + g r * (t - r))
        (if s < -r then g (-r) else if s ≤ r then g s else g r) s := by
  intro s
  let fExt := fun t : ℝ ↦ if t < -r then f (-r) + g (-r) * (t + r)
    else if t ≤ r then f t else f r + g r * (t - r)
  let gExt := fun t : ℝ ↦ if t < -r then g (-r) else if t ≤ r then g t else g r
  change HasDerivAt fExt (gExt s) s
  rcases lt_trichotomy s (-r) with hs_lt | hs_neg | hs_gt
  · have hev : fExt =ᶠ[𝓝 s] fun t ↦ f (-r) + g (-r) * (t + r) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hs_lt] with t ht
      simp [fExt, show t < -r from ht]
    have hd : HasDerivAt (fun t ↦ f (-r) + g (-r) * (t + r)) (g (-r)) s := by
      simpa using ((hasDerivAt_id s).add_const r).const_mul (g (-r)) |>.const_add (f (-r))
    dsimp only [gExt]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_lt h]
    exact hd.congr_of_eventuallyEq hev
  · subst s
    dsimp only [gExt]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -r ≤ r) h]
    have hL : HasDerivWithinAt fExt (g (-r)) (Iic (-r)) (-r) := by
      have hid : EqOn fExt (fun t ↦ f (-r) + g (-r) * (t + r)) (Iio (-r)) := fun t ht ↦ by
        simp [fExt, show t < -r from ht]
      have hhd : HasDerivWithinAt (fun t ↦ f (-r) + g (-r) * (t + r)) (g (-r))
          (Iic (-r)) (-r) := by
        simpa using (((hasDerivAt_id (-r)).add_const r).const_mul (g (-r)) |>.const_add
          (f (-r))).hasDerivWithinAt
      have heq_on : EqOn fExt (fun t ↦ f (-r) + g (-r) * (t + r)) (Iic (-r)) := by
        intro t ht
        rcases eq_or_lt_of_le (mem_Iic.mp ht) with rfl | hlt
        · simp [fExt, show -r ≤ r by linarith]
        · exact hid hlt
      exact hhd.congr heq_on (by simp [fExt, show -r ≤ r by linarith])
    have hR_sub : HasDerivWithinAt f (g (-r)) (Ici (-r) ∩ Iio r) (-r) :=
      (hf (-r) ⟨le_rfl, by linarith⟩).hasDerivWithinAt
    have hR : HasDerivWithinAt fExt (g (-r)) (Ici (-r)) (-r) := by
      rw [← hasDerivWithinAt_inter (Iio_mem_nhds (by linarith : -r < r))]
      exact hR_sub.congr (fun t ⟨ht1, ht2⟩ ↦ by simp [fExt, not_lt.mpr ht1, ht2.le])
        (by simp [fExt, show -r ≤ r by linarith])
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hL.union hR)
  · rcases lt_trichotomy s r with hs_r | hs_eq | hs_r
    · have hev : fExt =ᶠ[𝓝 s] f := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hs_gt, hs_r⟩] with t ⟨ht1, ht2⟩
        simp [fExt, not_lt.mpr ht1.le, ht2.le]
      dsimp only [gExt]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs_gt.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hs_r.le h]
      exact (hf s ⟨hs_gt.le, hs_r.le⟩).congr_of_eventuallyEq hev
    · subst s
      dsimp only [gExt]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith : -r ≤ r)),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      have hL_sub : HasDerivWithinAt f (g r) (Iic r ∩ Ioi (-r)) r :=
        (hf r ⟨by linarith, le_rfl⟩).hasDerivWithinAt
      have hL : HasDerivWithinAt fExt (g r) (Iic r) r := by
        rw [← hasDerivWithinAt_inter (Ioi_mem_nhds (by linarith : -r < r))]
        exact hL_sub.congr (fun t ⟨ht1, ht2⟩ ↦ by
            simp [fExt, not_lt.mpr (mem_Ioi.mp ht2).le, mem_Iic.mp ht1])
          (by simp [fExt, not_lt.mpr (by linarith : -r ≤ r)])
      have hR : HasDerivWithinAt fExt (g r) (Ici r) r := by
        have hhd : HasDerivWithinAt (fun t : ℝ ↦ f r + g r * (t - r)) (g r) (Ici r) r := by
          simpa using (((hasDerivAt_id r).sub_const r).const_mul (g r) |>.const_add
            (f r)).hasDerivWithinAt
        have heq_on : EqOn fExt (fun t ↦ f r + g r * (t - r)) (Ici r) := by
          intro t ht
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
          · simp [fExt, not_lt.mpr (by linarith : -r ≤ r)]
          · simp [fExt, not_lt.mpr (by linarith : -r ≤ t), not_le.mpr hgt]
        exact hhd.congr heq_on (by simp [fExt, not_lt.mpr (by linarith : -r ≤ r)])
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hL.union hR)
    · have hev : fExt =ᶠ[𝓝 s] fun t ↦ f r + g r * (t - r) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi hs_r] with t ht
        have htr : r < t := mem_Ioi.mp ht
        simp [fExt, not_lt.mpr (by linarith : -r ≤ t), not_le.mpr htr]
      have hd : HasDerivAt (fun t ↦ f r + g r * (t - r)) (g r) s := by
        simpa using ((hasDerivAt_id s).sub_const r).const_mul (g r) |>.const_add (f r)
      dsimp only [gExt]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith : -r ≤ s)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_r)]
      exact hd.congr_of_eventuallyEq hev

private lemma isLocallyLipschitzAt_clamp {g : ℝ → ℝ} {r : ℝ} {K : ℝ≥0} (hr : 0 < r)
    (hg : LipschitzOnWith K g (Icc (-r) r)) :
    ∀ z : ℝ, IsLocallyLipschitzAt
      (fun t : ℝ ↦ if t < -r then g (-r) else if t ≤ r then g t else g r) z := by
  let gExt : ℝ → ℝ := fun t ↦ if t < -r then g (-r) else if t ≤ r then g t else g r
  have hgExt : ∀ t, gExt t = g (max (-r) (min t r)) := fun t ↦ by
    dsimp [gExt]
    split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_left h1.le]
    · rw [min_eq_left h2, max_eq_right (not_lt.mp h1)]
    · rw [min_eq_right (not_le.mp h2).le, max_eq_right (by linarith)]
  have hclamp_lip : LipschitzWith 1 (fun t : ℝ ↦ max (-r) (min t r)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hmin : |min x r - min y r| ≤ |x - y| := by
      simpa using abs_min_sub_min_le_max x r y r
    have hmax : |max (-r) (min x r) - max (-r) (min y r)| ≤ |min x r - min y r| := by
      simpa using abs_max_sub_max_le_max (-r) (min x r) (-r) (min y r)
    exact hmax.trans hmin
  have hlip : LipschitzWith K gExt := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hgExt x, hgExt y]
    have hx : max (-r) (min x r) ∈ Icc (-r) r :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hy : max (-r) (min y r) ∈ Icc (-r) r :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    exact (hg.dist_le_mul _ hx _ hy).trans
      (mul_le_mul_of_nonneg_left (by simpa using hclamp_lip.dist_le_mul x y) K.coe_nonneg)
  intro z
  exact ⟨K, K.coe_nonneg, univ, univ_mem, fun x _ y _ ↦ by
    simpa [dist_eq_norm] using hlip.dist_le_mul x y⟩

/-- **Hiriart-Urruty–Strodiot–Nguyen Second-Order Necessary Optimality Condition** (`[HI84]`
Theorem 3.1): if `x` is a local minimizer of `W : H → ℝ` (`[FiniteDimensional ℝ H]`), `W` is
differentiable near `x`, and `gradient W` is locally Lipschitz at `x`, then `gradient W x = 0` and
for every direction `d : H` there exists `M ∈ clarkeHessian W x` with `0 ≤ ⟪d, M d⟫_ℝ`. -/
theorem exists_mem_clarkeHessian_inner_nonneg_of_isLocalMin {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {W : H → ℝ} {x : H} (hmin : IsLocalMin W x)
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ W y)
    (hlip : LocallyLipschitzAt (gradient W) x) :
    gradient W x = 0 ∧ ∀ d : H, ∃ M ∈ clarkeHessian W x, 0 ≤ ⟪d, M d⟫_ℝ := by
  have hf0 : fderiv ℝ W x = 0 := IsLocalMin.fderiv_eq_zero hmin
  have hgrad0 : gradient W x = 0 := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_left, hf0, zero_apply, inner_zero_left]
  refine ⟨hgrad0, fun d ↦ ?_⟩
  by_cases hd0 : d = 0
  · obtain ⟨M, hM⟩ := nonempty_clarkeHessian hlip
    exact ⟨M, hM, by simp [hd0]⟩
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  obtain ⟨r₁, hr₁, hball_min⟩ := Metric.eventually_nhds_iff_ball.mp hmin
  obtain ⟨r₂, hr₂, hball_diff⟩ := Metric.eventually_nhds_iff_ball.mp hdiff
  obtain ⟨K, r₃, hr₃, hball_lip⟩ := hlip.exists_ball_lipschitzOnWith
  let R : ℝ := min r₁ (min r₂ r₃)
  have hR : 0 < R := lt_min hr₁ (lt_min hr₂ hr₃)
  let r : ℝ := R / (2 * ‖d‖)
  have hr : 0 < r := div_pos hR (by positivity)
  have hmem_ball : ∀ s ∈ Icc (-r) r, x + s • d ∈ Metric.ball x R := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hsr : |s| ≤ r := abs_le.mpr hs
    calc |s| * ‖d‖ ≤ r * ‖d‖ := mul_le_mul_of_nonneg_right hsr hd_pos.le
      _ = R / 2 := by dsimp [r]; field_simp [hd_pos.ne']
      _ < R := half_lt_self hR
  let f : ℝ → ℝ := fun s ↦ W (x + s • d)
  let g : ℝ → ℝ := fun s ↦ ⟪gradient W (x + s • d), d⟫_ℝ
  have hf_deriv : ∀ s ∈ Icc (-r) r, HasDerivAt f (g s) s := fun s hs ↦ by
    have hxs := hball_diff _ (Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) (hmem_ball s hs))
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add x
    change HasDerivAt f ⟪gradient W (x + s • d), d⟫_ℝ s
    rw [inner_gradient_left]
    exact HasFDerivAt.comp_hasDerivAt s hxs.hasFDerivAt hline
  let Kf : ℝ≥0 := K * ⟨‖d‖ ^ 2, sq_nonneg _⟩
  have hg_lip : LipschitzOnWith Kf g (Icc (-r) r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s₁ hs₁ s₂ hs₂
    rw [Real.dist_eq]
    have hx₁ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
      (hmem_ball s₁ hs₁)
    have hx₂ := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
      (hmem_ball s₂ hs₂)
    calc |g s₁ - g s₂|
        = |⟪gradient W (x + s₁ • d) - gradient W (x + s₂ • d), d⟫_ℝ| := by
            simp only [g, inner_sub_left]
      _ ≤ ‖gradient W (x + s₁ • d) - gradient W (x + s₂ • d)‖ * ‖d‖ :=
            abs_real_inner_le_norm _ _
      _ = dist (gradient W (x + s₁ • d)) (gradient W (x + s₂ • d)) * ‖d‖ := by
            rw [dist_eq_norm]
      _ ≤ ((K : ℝ) * dist (x + s₁ • d) (x + s₂ • d)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (hball_lip.dist_le_mul _ hx₁ _ hx₂) hd_pos.le
      _ = ((K : ℝ) * ‖d‖ ^ 2) * dist s₁ s₂ := by
            rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
              ← Real.dist_eq]
            ring
  let fExt := fun t : ℝ ↦ if t < -r then f (-r) + g (-r) * (t + r)
    else if t ≤ r then f t else f r + g r * (t - r)
  let gExt := fun t : ℝ ↦ if t < -r then g (-r) else if t ≤ r then g t else g r
  have hfExt : ∀ s, HasDerivAt fExt (gExt s) s := hasDerivAt_clamp_ext hr hf_deriv
  have hgExt : ∀ z, IsLocallyLipschitzAt gExt z := isLocallyLipschitzAt_clamp hr hg_lip
  have hstep : ∀ k : ℕ, ∃ c ∈ Ioo (0 : ℝ) (r / ((k : ℝ) + 2)),
      ∃ M ∈ clarkeHessian W (x + c • d), 0 ≤ ⟪d, M d⟫_ℝ := fun k ↦ by
    let t : ℝ := r / ((k : ℝ) + 2)
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have ht_lt_r : t < r := div_lt_self hr (by linarith)
    obtain ⟨c, hc_open, ξ, hξ_mem, hrem⟩ := exists_clarkeSubdiff_second_order_remainder hfExt
      (fun z _ ↦ hgExt z) ht_pos.ne'
    have hc_ioo : c ∈ Ioo 0 t := by
      rw [openSegment_eq_Ioo ht_pos] at hc_open; exact hc_open
    have hc_in_ball : c ∈ Ioo (-r) r := ⟨by linarith [hc_ioo.1], hc_ioo.2.trans ht_lt_r⟩
    have hgExt_eq : gExt =ᶠ[𝓝 c] g := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hc_in_ball] with s ⟨hs1, hs2⟩
      simp [gExt, not_lt.mpr hs1.le, hs2.le]
    have hξ_g : ξ ∈ clarkeJacobian g c := by
      have h1 : ξ ∈ clarkeJacobian gExt c :=
        (clarkeJacobian_eq_clarkeSubdiff (hgExt c)).symm ▸ hξ_mem
      rwa [clarkeJacobian_congr hgExt_eq] at h1
    have hfExt_0 : fExt 0 = W x := by simp [fExt, f, not_lt.mpr (neg_nonpos.mpr hr.le), hr.le]
    have hfExt_t : fExt t = W (x + t • d) := by
      simp [fExt, f, not_lt.mpr (by linarith : -r ≤ t), ht_lt_r.le]
    have hgExt_0 : gExt 0 = 0 := by
      simp [gExt, g, not_lt.mpr (neg_nonpos.mpr hr.le), hr.le, hf0]
    have hmin_t : W x ≤ W (x + t • d) :=
      hball_min _ (Metric.ball_subset_ball (min_le_left _ _)
        (hmem_ball t ⟨by linarith, ht_lt_r.le⟩))
    have hξ_nonneg : 0 ≤ ξ 1 := by
      rw [hfExt_0, hfExt_t, hgExt_0, zero_mul, sub_zero, add_zero] at hrem
      have hsq : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      nlinarith
    have hchain : clarkeJacobian g c ⊆
        (fun M : H →L[ℝ] H ↦
          (innerSL ℝ d).comp (M.comp (ContinuousLinearMap.id ℝ ℝ |>.smulRight d))) ''
          clarkeHessian W (x + c • d) := by
      let γ : ℝ → H := fun s ↦ x + s • d
      have hγ : HasStrictFDerivAt γ (ContinuousLinearMap.id ℝ ℝ |>.smulRight d) c := by
        simpa [γ] using (((hasStrictFDerivAt_id c).smul_const d).const_add x)
      have hlip_grad : LocallyLipschitzAt (gradient W) (γ c) := by
        have hball_c : γ c ∈ Metric.ball x r₃ := Metric.ball_subset_ball
          ((min_le_right _ _).trans (min_le_right _ _))
          (hmem_ball c ⟨hc_in_ball.1.le, hc_in_ball.2.le⟩)
        exact hball_lip.locallyLipschitzAt (Metric.isOpen_ball.mem_nhds hball_c)
      have hcomp_lip : LocallyLipschitzAt (gradient W ∘ γ) c :=
        hlip_grad.comp hγ.locallyLipschitzAt
      have hg_eq : g = (innerSL ℝ d) ∘ (gradient W ∘ γ) := by
        ext s; simp [g, γ]
      rw [hg_eq, (innerSL ℝ d).hasStrictFDerivAt.clarkeJacobian_comp hcomp_lip]
      intro T ⟨B, hB, hTB⟩
      obtain ⟨M, hM, rfl⟩ := hγ.clarkeJacobian_comp_left hlip_grad hB
      exact ⟨M, hM, hTB⟩
    obtain ⟨M, hM, hMξ⟩ := hchain hξ_g
    refine ⟨c, hc_ioo, M, hM, ?_⟩
    have h1 := DFunLike.congr_fun hMξ 1
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at h1
    rw [h1]
    exact hξ_nonneg
  choose cs hcs Ms hMs hpos using hstep
  have hc_tend : Tendsto (fun k ↦ x + cs k • d) atTop (𝓝 x) := by
    have hinv2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by dsimp only [Function.comp_apply]; rw [one_div]; congr 1; push_cast; ring
    have hzero : Tendsto cs atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hcs k).1.le) (fun k ↦ (hcs k).2.le)
        (by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r)).mul hinv2)
    simpa using tendsto_const_nhds.add (hzero.smul_const d)
  have hbd : ∀ k, Ms k ∈ Metric.closedBall (0 : H →L[ℝ] H) K := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem_k : x + cs k • d ∈ Metric.ball x r₃ := by
      have hcs_Icc : cs k ∈ Icc (-r) r := ⟨by linarith [(hcs k).1], by
        have h2 : r / ((k : ℝ) + 2) ≤ r := div_le_self hr.le (by linarith)
        exact (hcs k).2.le.trans h2⟩
      exact Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
        (hmem_ball _ hcs_Icc)
    exact norm_le_of_mem_clarkeJacobian (Metric.isOpen_ball.mem_nhds hmem_k) hball_lip (hMs k)
  obtain ⟨M, -, φ, hφ, hMlim⟩ := (isCompact_closedBall (0 : H →L[ℝ] H) K).tendsto_subseq hbd
  refine ⟨M, mem_clarkeJacobian_of_tendsto (Metric.ball_mem_nhds x hr₃) hball_lip
    (hc_tend.comp hφ.tendsto_atTop) (fun k ↦ hMs (φ k)) hMlim, ?_⟩
  have hcont_inn : Continuous (fun A : H →L[ℝ] H ↦ ⟪d, A d⟫_ℝ) :=
    continuous_const.inner ((ContinuousLinearMap.apply ℝ H d).continuous)
  exact ge_of_tendsto ((hcont_inn.tendsto M).comp hMlim) (.of_forall fun k ↦ hpos (φ k))

/-- Matrix form of Hiriart-Urruty–Strodiot–Nguyen Theorem 3.1 on `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_mem_matrix_clarkeHessian_dotProduct_mulVec_nonneg_of_isLocalMin {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin W x) (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ W y)
    (hlip : LocallyLipschitzAt (gradient W) x) :
    gradient W x = 0 ∧
      ∀ d : EuclideanSpace ℝ (Fin n),
        ∃ M ∈ euclideanCLMToMatrix n n '' clarkeHessian W x,
          0 ≤ d.ofLp ⬝ᵥ (M *ᵥ d.ofLp) := by
  obtain ⟨hg0, hcl⟩ := exists_mem_clarkeHessian_inner_nonneg_of_isLocalMin hmin hdiff hlip
  refine ⟨hg0, fun d ↦ ?_⟩
  obtain ⟨L, hL, hLpos⟩ := hcl d
  refine ⟨euclideanCLMToMatrix n n L, ⟨L, hL, rfl⟩, ?_⟩
  rwa [← inner_eq_dotProduct_mulVec_euclideanCLMToMatrix L d d]

end SecondOrderC11

/-! ### 4. Gradient of Squared Distance to Self-Dual Cones -/

section SelfDualProjSq

/-- For any self-dual proper cone `K` in a real Hilbert space `H`, the function
`z ↦ (1 / 2) * ‖K.proj (-z)‖ ^ 2` agrees with `halfInfDistSq (K : Set H) z` and is everywhere
Fréchet differentiable with gradient `-(K.proj (-z))`. -/
theorem hasGradientAt_halfNormProjSq_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : K.IsSelfDual) (z : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖K.proj (-y)‖ ^ 2) (-(K.proj (-z))) z := by
  have heq : (fun y : H ↦ (1 / 2 : ℝ) * ‖K.proj (-y)‖ ^ 2) =
      fun y ↦ halfInfDistSq (K : Set H) y := by
    ext y
    rw [halfInfDistSq_properCone_eq_half_norm_polar_proj_sq, K.polar_proj_eq_neg_innerDual_proj_neg,
      hK.innerDual_eq, norm_neg]
  rw [heq]
  have h1 := hasGradientAt_halfInfDistSq_properCone K z
  rwa [K.polar_proj_eq_neg_innerDual_proj_neg, hK.innerDual_eq] at h1

/-- For any self-dual proper cone `K` in a real Hilbert space `H`, the function
`z ↦ (1 / 2) * ‖K.proj z‖ ^ 2` is everywhere Fréchet differentiable with gradient `K.proj z`. -/
theorem hasGradientAt_halfNormProjSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : K.IsSelfDual) (z : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖K.proj y‖ ^ 2) (K.proj z) z := by
  have heq : (fun y : H ↦ (1 / 2 : ℝ) * ‖K.proj y‖ ^ 2) =
      (fun y : H ↦ (1 / 2 : ℝ) * ‖K.proj (-y)‖ ^ 2) ∘ Neg.neg := by
    ext y; simp [neg_neg]
  rw [heq, hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_halfNormProjSq_neg hK (-z))
  have hcomp := h1.comp z (hasFDerivAt_id z).neg
  convert hcomp using 1
  ext v
  simp [toDual_eq_innerSL, innerSL_apply_apply, real_inner_comm]

/-- The gradient `z ↦ -(K.proj (-z))` of `(1 / 2) * ‖K.proj (-z)‖ ^ 2` is `1`-Lipschitz. -/
theorem lipschitzWith_one_grad_halfNormProjSq_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : ProperCone ℝ H) :
    LipschitzWith 1 (fun z : H ↦ -(K.proj (-z))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_neg_neg]
  simpa only [NNReal.coe_one, one_mul, dist_neg_neg] using
    K.lipschitzWith_one_proj.dist_le_mul (-x) (-y)

end SelfDualProjSq

/-! ### 5. Lower Hemicontinuity and Kernel–Constant-Rank Equivalence (`[EL20]` Lemma 1) -/

section InnerSemicontinuity

/-- Extended-metric characterization of lower hemicontinuity (inner semicontinuity): `F` is lower
hemicontinuous at `x` if and only if `Metric.infEDist d (F y) → 0` as `y → x` for every
`d ∈ F x`. -/
theorem lowerHemicontinuousAt_iff_tendsto_infEDist {X Y : Type*} [TopologicalSpace X]
    [PseudoEMetricSpace Y] {F : X → Set Y} {x : X} :
    LowerHemicontinuousAt F x ↔
      ∀ d ∈ F x, Tendsto (fun y ↦ Metric.infEDist d (F y)) (𝓝 x) (𝓝 0) := by
  rw [lowerHemicontinuousAt_iff]
  refine ⟨fun h d hd ↦ ?_, fun h U hU ⟨d, hdF, hdU⟩ ↦ ?_⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hmem : (F x ∩ Metric.eball d ε).Nonempty :=
      ⟨d, hd, Metric.mem_eball_self hε⟩
    filter_upwards [h (Metric.eball d ε) Metric.isOpen_eball hmem] with y ⟨w, hwF, hwB⟩
    rw [Metric.mem_eball, edist_comm] at hwB
    exact (Metric.infEDist_le_edist_of_mem hwF).trans_lt hwB |>.le
  · obtain ⟨ε₀, hε₀, hball₀⟩ := EMetric.isOpen_iff.mp hU d hdU
    let ε := min ε₀ 1
    have hε : 0 < ε := lt_min hε₀ zero_lt_one
    have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top (by simp) (min_le_right ε₀ 1)
    have hball : Metric.eball d ε ⊆ U := (Metric.eball_subset_eball (min_le_left _ _)).trans hball₀
    have hev := ENNReal.tendsto_nhds_zero.mp (h d hdF) (ε / 2)
      (ENNReal.div_pos hε.ne' (by simp))
    filter_upwards [hev] with y hy
    have hlt : Metric.infEDist d (F y) < ε := hy.trans_lt (ENNReal.half_lt_self hε.ne' hε_top)
    obtain ⟨w, hwF, hw_lt⟩ := Metric.infEDist_lt_iff.mp hlt
    rw [edist_comm] at hw_lt
    exact ⟨w, hwF, hball (Metric.mem_eball.mpr hw_lt)⟩

/-- Real-metric characterization of lower hemicontinuity (inner semicontinuity) when `F y` is
eventually nonempty near `x`: guards Mathlib's convention `Metric.infDist d ∅ = 0`. -/
theorem lowerHemicontinuousAt_iff_tendsto_infDist {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {F : X → Set Y} {x : X} (hne : ∀ᶠ y in 𝓝 x, (F y).Nonempty) :
    LowerHemicontinuousAt F x ↔
      ∀ d ∈ F x, Tendsto (fun y ↦ Metric.infDist d (F y)) (𝓝 x) (𝓝 0) := by
  rw [lowerHemicontinuousAt_iff_tendsto_infEDist]
  refine forall₂_congr fun d _ ↦ ?_
  rw [ENNReal.tendsto_nhds_zero, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have h1 := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    filter_upwards [h1, hne] with y hy hyne
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, Metric.infDist]
    have hlt : Metric.infEDist d (F y) < ENNReal.ofReal ε :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    have hne_top : Metric.infEDist d (F y) ≠ ⊤ := hlt.ne_top
    rw [← ENNReal.ofReal_toReal hne_top] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt
  · intro h ε hε
    obtain ⟨δ, hδ0, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop),
          ENNReal.ofReal_le_of_le_toReal (by linarith [ENNReal.toReal_nonneg (a := ε)])⟩
    filter_upwards [h δ hδ0, hne] with y hy ⟨w, hw⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, Metric.infDist] at hy
    have hne_top : Metric.infEDist d (F y) ≠ ⊤ :=
      (lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hw) (edist_lt_top d w)).ne
    have hlt_real : ENNReal.ofReal (Metric.infEDist d (F y)).toReal < ENNReal.ofReal δ :=
      (ENNReal.ofReal_lt_ofReal_iff hδ0).mpr hy
    rw [ENNReal.ofReal_toReal hne_top] at hlt_real
    exact hlt_real.le.trans hδ_lt

end InnerSemicontinuity

section ConstantRankKernel

private lemma continuousAt_rank_ge_of_continuousAt {X : Type*} [TopologicalSpace X]
    {m n : ℕ} {A : X → Matrix (Fin m) (Fin n) ℝ} {x : X} (hA : ContinuousAt A x) :
    ∀ᶠ y in 𝓝 x, Matrix.rank (A x) ≤ Matrix.rank (A y) := by
  let r := Matrix.rank (A x)
  obtain ⟨rEmb, cEmb, hdet⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl r)
  have hcont : ContinuousAt (fun y ↦ ((A y).submatrix rEmb cEmb).det) x :=
    (Continuous.matrix_det (Continuous.matrix_submatrix continuous_id rEmb cEmb)).continuousAt.comp
      hA
  filter_upwards [hcont.eventually_ne hdet] with y hy
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rEmb, cEmb, hy⟩

private lemma det_gram_ne_zero_of_orthonormal {d n : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u) :
    (Matrix.of fun i j : Fin d ↦ ⟪u i, u j⟫_ℝ).det ≠ 0 := by
  have h1 : (Matrix.of fun i j : Fin d ↦ ⟪u i, u j⟫_ℝ) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hu.1 i]
    · simp [hu.2 hij, Matrix.one_apply_ne hij]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

private lemma linearIndependent_of_det_gram_ne_zero {d n : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin n))
    (hdet : (Matrix.of fun i j : Fin d ↦ ⟪v i, v j⟫_ℝ).det ≠ 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmul : (Matrix.of fun i j : Fin d ↦ ⟪v i, v j⟫_ℝ) *ᵥ a = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    calc ∑ j : Fin d, ⟪v i, v j⟫_ℝ * a j
        = ∑ j : Fin d, ⟪v i, a j • v j⟫_ℝ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_right, mul_comm]
      _ = ⟪v i, ∑ j : Fin d, a j • v j⟫_ℝ := (inner_sum _ _ _).symm
      _ = 0 := by rw [ha, inner_zero_right]
  have ha0 : a = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  exact fun i ↦ congrFun ha0 i

/-- **Ekeland–Ferreira–Fukuda / Andreani et al. `[EL20]` Lemma 1**: for a continuous matrix-valued
map `A : X → Matrix (Fin m) (Fin n) ℝ`, the kernel map
`y ↦ {d : EuclideanSpace ℝ (Fin n) | A y *ᵥ d.ofLp = 0}` is lower hemicontinuous (inner
semicontinuous) at `x` if and only if `(A y).rank = (A x).rank` on a neighborhood of `x`. -/
theorem lowerHemicontinuousAt_ker_iff_constantRank {X : Type*} [TopologicalSpace X]
    {m n : ℕ} {A : X → Matrix (Fin m) (Fin n) ℝ} {x : X} (hA : ContinuousAt A x) :
    LowerHemicontinuousAt (fun y ↦ {d : EuclideanSpace ℝ (Fin n) | A y *ᵥ d.ofLp = 0}) x ↔
      ∀ᶠ y in 𝓝 x, Matrix.rank (A y) = Matrix.rank (A x) := by
  let K : X → Set (EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ {d : EuclideanSpace ℝ (Fin n) | A y *ᵥ d.ofLp = 0}
  rw [lowerHemicontinuousAt_iff]
  refine ⟨fun hIsc ↦ ?_, fun hConst ↦ ?_⟩
  · let Lx : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin m → ℝ) :=
      (A x).mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    let Kx : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker Lx
    let d := Module.finrank ℝ Kx
    let b := stdOrthonormalBasis ℝ Kx
    let u : Fin d → EuclideanSpace ℝ (Fin n) := fun i ↦ (b i).val
    have hu_mem : ∀ i, u i ∈ K x := fun i ↦ (b i).property
    have hu_ortho : Orthonormal ℝ u := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · exact b.orthonormal.1 i
      · exact b.orthonormal.2 hij
    have hdet_u : (Matrix.of fun i j : Fin d ↦ ⟪u i, u j⟫_ℝ).det ≠ 0 :=
      det_gram_ne_zero_of_orthonormal u hu_ortho
    let Gmap : (Fin d → EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun v ↦ (Matrix.of fun i j : Fin d ↦ ⟪v i, v j⟫_ℝ).det
    have hGcont : Continuous Gmap := by
      refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
      exact (continuous_apply i : Continuous fun v : Fin d → EuclideanSpace ℝ (Fin n) ↦ v i).inner
        (continuous_apply j)
    have hGopen : IsOpen {v : Fin d → EuclideanSpace ℝ (Fin n) | Gmap v ≠ 0} :=
      isOpen_ne.preimage hGcont
    obtain ⟨ε, hε, hball_gram⟩ := Metric.isOpen_iff.mp hGopen u hdet_u
    have hev_sel : ∀ᶠ y in 𝓝 x, ∀ i : Fin d, ∃ v ∈ K y, dist v (u i) < ε := by
      rw [eventually_all]
      intro i
      filter_upwards [hIsc (Metric.ball (u i) ε) Metric.isOpen_ball
        ⟨u i, hu_mem i, Metric.mem_ball_self hε⟩] with y ⟨w, hwK, hwB⟩
      exact ⟨w, hwK, Metric.mem_ball.mp hwB⟩
    filter_upwards [continuousAt_rank_ge_of_continuousAt hA, hev_sel] with y hy_ge hy_sel
    choose v hvK hvdist using hy_sel
    have hv_mem : v ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      exact hvdist
    have hv_li : LinearIndependent ℝ v :=
      linearIndependent_of_det_gram_ne_zero v (hball_gram hv_mem)
    let Ly : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin m → ℝ) :=
      (A y).mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    let Ky : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker Ly
    have hsub_map : ∀ i, v i ∈ Ky := fun i ↦ hvK i
    let vK : Fin d → Ky := fun i ↦ ⟨v i, hsub_map i⟩
    have hvK_li : LinearIndependent ℝ vK := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i, c i • v i = 0 := by simpa [vK] using congrArg Subtype.val hc
      exact (Fintype.linearIndependent_iff.mp hv_li) c hc'
    have hd_le_ker : d ≤ Module.finrank ℝ Ky := by
      have := hvK_li.fintype_card_le_finrank
      simpa [d] using this
    have hdim_x : Module.finrank ℝ (LinearMap.range (A x).mulVecLin) + d = n := by
      have h := (A x).mulVecLin.finrank_range_add_finrank_ker
      have hker_eq : Module.finrank ℝ (LinearMap.ker (A x).mulVecLin) = d := by
        let e : Kx ≃ₗ[ℝ] LinearMap.ker (A x).mulVecLin :=
          { toFun := fun ⟨z, hz⟩ ↦ ⟨z.ofLp, hz⟩
            invFun := fun ⟨w, hw⟩ ↦ ⟨WithLp.toLp 2 w, hw⟩
            left_inv := fun ⟨z, _⟩ ↦ rfl
            right_inv := fun ⟨w, _⟩ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact e.symm.finrank_eq
      rwa [hker_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have hdim_y : Module.finrank ℝ (LinearMap.range (A y).mulVecLin) + Module.finrank ℝ Ky = n := by
      have h := (A y).mulVecLin.finrank_range_add_finrank_ker
      have hker_eq : Module.finrank ℝ (LinearMap.ker (A y).mulVecLin) = Module.finrank ℝ Ky := by
        let e : Ky ≃ₗ[ℝ] LinearMap.ker (A y).mulVecLin :=
          { toFun := fun ⟨z, hz⟩ ↦ ⟨z.ofLp, hz⟩
            invFun := fun ⟨w, hw⟩ ↦ ⟨WithLp.toLp 2 w, hw⟩
            left_inv := fun ⟨z, _⟩ ↦ rfl
            right_inv := fun ⟨w, _⟩ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact e.symm.finrank_eq
      rwa [hker_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have hrank_x : Matrix.rank (A x) = Module.finrank ℝ (LinearMap.range (A x).mulVecLin) :=
      (Matrix.finrank_range_mulVecLin (A x)).symm
    have hrank_y : Matrix.rank (A y) = Module.finrank ℝ (LinearMap.range (A y).mulVecLin) :=
      (Matrix.finrank_range_mulVecLin (A y)).symm
    rw [hrank_x, hrank_y] at hy_ge ⊢
    omega
  · let r := Matrix.rank (A x)
    obtain ⟨rEmb, cEmb, hdetx⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl r)
    let B : X → Matrix (Fin r) (Fin r) ℝ := fun y ↦ (A y).submatrix rEmb cEmb
    have hB_cont : ContinuousAt B x :=
      (Continuous.matrix_submatrix continuous_id rEmb cEmb).continuousAt.comp hA
    have hBdet_cont : ContinuousAt (fun y ↦ (B y).det) x :=
      continuous_id.matrix_det.continuousAt.comp hB_cont
    have hBinv_cont : ContinuousAt (fun y ↦ (B y)⁻¹) x := by
      have heq : (fun y ↦ (B y)⁻¹) = fun y ↦ ((B y).det)⁻¹ • (B y).adjugate :=
        funext fun y ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      exact (hBdet_cont.inv₀ hdetx).smul (continuous_id.matrix_adjugate.continuousAt.comp hB_cont)
    intro U hU ⟨d, hdK, hdU⟩
    let dcorr : X → EuclideanSpace ℝ (Fin n) := fun y ↦
      d - ∑ j : Fin r, ((B y)⁻¹ *ᵥ (fun i : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i))) j •
        EuclideanSpace.single (cEmb j) (1 : ℝ)
    have hdcorr_x : dcorr x = d := by
      have hx0 : (fun i : Fin r ↦ (A x *ᵥ d.ofLp) (rEmb i)) = 0 := by
        ext i; exact congrFun (Set.mem_ofPred_eq.mp hdK) (rEmb i)
      simp [dcorr, hx0]
    have hdcorr_cont : ContinuousAt dcorr x := by
      refine continuousAt_const.sub (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
      have hj : ContinuousAt
          (fun y ↦ ((B y)⁻¹ *ᵥ (fun i : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i))) j) x := by
        have hAy : ∀ i : Fin r, ContinuousAt (fun y ↦ (A y *ᵥ d.ofLp) (rEmb i)) x := fun i ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact tendsto_finsetSum Finset.univ fun k _ ↦
            ((continuousAt_pi.mp (continuousAt_pi.mp hA (rEmb i)) k).mul continuousAt_const)
        simp only [Matrix.mulVec, dotProduct]
        exact tendsto_finsetSum Finset.univ fun k _ ↦
          ((continuousAt_pi.mp (continuousAt_pi.mp hBinv_cont j) k).mul (hAy k))
      exact hj.smul continuousAt_const
    have hdcorr_ball : ∀ᶠ y in 𝓝 x, dcorr y ∈ U :=
      hdcorr_cont.eventually (IsOpen.mem_nhds hU (hdcorr_x.symm ▸ hdU))
    filter_upwards [hConst, hBdet_cont.eventually_ne hdetx, hdcorr_ball] with y hy_rank hy_det hyU
    refine ⟨dcorr y, ?_, hyU⟩
    change A y *ᵥ (dcorr y).ofLp = 0
    let Ar := (A y).submatrix rEmb id
    have hAr_ker : Ar *ᵥ (dcorr y).ofLp = 0 := by
      ext i
      simp only [Ar, Matrix.submatrix_apply, id_eq, Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hvec : (dcorr y).ofLp = d.ofLp - ∑ j : Fin r,
          ((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i'))) j •
            (Pi.single (cEmb j) (1 : ℝ) : Fin n → ℝ) := by
        ext k
        simp only [dcorr, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single]
      have hsum_j : ∑ k : Fin n, A y (rEmb i) k *
          (∑ j : Fin r, ((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i'))) j *
            (Pi.single (cEmb j) (1 : ℝ) : Fin n → ℝ) k) =
          (B y *ᵥ ((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i')))) i := by
        have hrhs :
            (B y *ᵥ ((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i')))) i =
              ∑ j : Fin r, A y (rEmb i) (cEmb j) *
                ((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i'))) j := rfl
        rw [Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm, hrhs]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsing : ∀ k : Fin n,
            A y (rEmb i) k * (((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i'))) j *
              (Pi.single (cEmb j) (1 : ℝ) : Fin n → ℝ) k) =
            if k = cEmb j then
              A y (rEmb i) (cEmb j) * ((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i'))) j
            else 0 := fun k ↦ by
          by_cases hk : k = cEmb j
          · subst hk; simp
          · simp [hk]
        rw [Finset.sum_congr rfl fun k _ ↦ hsing k, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hmul_sub : ∑ k : Fin n, A y (rEmb i) k * (dcorr y).ofLp k =
          (A y *ᵥ d.ofLp) (rEmb i) -
            (B y *ᵥ ((B y)⁻¹ *ᵥ (fun i' : Fin r ↦ (A y *ᵥ d.ofLp) (rEmb i')))) i := by
        rw [hvec]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib]
        rw [← hsum_j]
        rfl
      rw [hmul_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hy_det),
        Matrix.one_mulVec, sub_self]
    have hker_le : LinearMap.ker (A y).mulVecLin ≤ LinearMap.ker Ar.mulVecLin := by
      intro v hv
      ext i
      have h0 := congrFun hv (rEmb i)
      simpa [Ar, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using h0
    have hAr_li : LinearIndependent ℝ Ar.row :=
      Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨cEmb, by
        rwa [Matrix.submatrix_submatrix, Function.comp_id]⟩
    have hfin_eq : Module.finrank ℝ (LinearMap.ker (A y).mulVecLin) =
        Module.finrank ℝ (LinearMap.ker Ar.mulVecLin) := by
      have h1 := (A y).mulVecLin.finrank_range_add_finrank_ker
      have h2 := Ar.mulVecLin.finrank_range_add_finrank_ker
      have h_rng1 : Module.finrank ℝ (LinearMap.range (A y).mulVecLin) = r := by
        rw [Matrix.finrank_range_mulVecLin]; exact hy_rank
      have h_rng2 : Module.finrank ℝ (LinearMap.range Ar.mulVecLin) = r := by
        rw [Matrix.finrank_range_mulVecLin]; simpa using hAr_li.rank_matrix
      omega
    have hker_eq := Submodule.eq_of_le_of_finrank_eq hker_le hfin_eq
    have hv_mem : (dcorr y).ofLp ∈ LinearMap.ker (A y).mulVecLin := by
      rw [hker_eq]
      exact hAr_ker
    exact hv_mem

/-- Row-span rank form of `[EL20]` Lemma 1 matching WCR formulations. -/
theorem lowerHemicontinuousAt_ker_iff_constantRowSpanRank {X : Type*} [TopologicalSpace X]
    {m n : ℕ} {A : X → Matrix (Fin m) (Fin n) ℝ} {x : X} (hA : ContinuousAt A x) :
    LowerHemicontinuousAt (fun y ↦ {d : EuclideanSpace ℝ (Fin n) | A y *ᵥ d.ofLp = 0}) x ↔
      ∀ᶠ y in 𝓝 x,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (A y).row)) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (A x).row)) := by
  simp only [Matrix.finrank_span_range_row]
  exact lowerHemicontinuousAt_ker_iff_constantRank hA

end ConstantRankKernel

/-! ### 6. Concrete Witnesses -/

section Witnesses

private lemma abs_pw_quad_rem (a b : ℝ) :
    |(if 0 ≤ a + b then (2 : ℝ) else 1) * (a + b) ^ 2 -
      (if 0 ≤ a then 2 else 1) * a ^ 2 -
      (if 0 ≤ a then 4 else 2) * a * b| ≤ 3 * b ^ 2 := by
  by_cases ha : 0 ≤ a <;> by_cases hab : 0 ≤ a + b <;> simp only [ha, hab, ↓reduceIte]
  · rw [show (2 : ℝ) * (a + b) ^ 2 - 2 * a ^ 2 - 4 * a * b = 2 * b ^ 2 by ring,
      abs_of_nonneg (by positivity)]
    linarith [sq_nonneg b]
  · rw [show (1 : ℝ) * (a + b) ^ 2 - 2 * a ^ 2 - 4 * a * b = 2 * b ^ 2 - (a + b) ^ 2 by ring,
      abs_le]
    constructor <;>
      nlinarith [sq_nonneg (a + b), sq_nonneg b,
        mul_nonneg ha (show (0 : ℝ) ≤ -(a + 2 * b) by linarith)]
  · rw [show (2 : ℝ) * (a + b) ^ 2 - 1 * a ^ 2 - 2 * a * b = b ^ 2 + (a + b) ^ 2 by ring,
      abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ -a by linarith) (show (0 : ℝ) ≤ a + 2 * b by linarith)]
  · rw [show (1 : ℝ) * (a + b) ^ 2 - 1 * a ^ 2 - 2 * a * b = b ^ 2 by ring,
      abs_of_nonneg (sq_nonneg _)]
    linarith [sq_nonneg b]

private lemma hasGradientAt_piecewiseQuadratic (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + (if 0 ≤ x 1 then 2 else 1) * x 1 ^ 2)
      (WithLp.toLp 2 ![2 * y 0, (if 0 ≤ y 1 then 4 else 2) * y 1]) y := by
  let W : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ x 0 ^ 2 + (if 0 ≤ x 1 then 2 else 1) * x 1 ^ 2
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hl : (fun h : EuclideanSpace ℝ (Fin 2) ↦
      W (y + h) - W y - innerSL ℝ
        (WithLp.toLp 2 ![2 * y 0, (if 0 ≤ y 1 then 4 else 2) * y 1]) h) =O[𝓝 0]
      fun h ↦ ‖h‖ ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.Eventually.of_forall fun h ↦ ?_⟩
    have h0 : |h 0| ≤ ‖h‖ := PiLp.norm_apply_le h 0
    have h1 : |h 1| ≤ ‖h‖ := PiLp.norm_apply_le h 1
    have hinner : innerSL ℝ
        (WithLp.toLp 2 ![2 * y 0, (if 0 ≤ y 1 then 4 else 2) * y 1]) h =
        2 * y 0 * h 0 + (if 0 ≤ y 1 then 4 else 2) * y 1 * h 1 := by
      simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h_est0 : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [← sq_abs (h 0)]
      exact sq_le_sq' (by linarith [norm_nonneg h, abs_nonneg (h 0)]) h0
    have h_est1 : h 1 ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [← sq_abs (h 1)]
      exact sq_le_sq' (by linarith [norm_nonneg h, abs_nonneg (h 1)]) h1
    have hWadd : W (y + h) =
        (y 0 + h 0) ^ 2 + (if 0 ≤ y 1 + h 1 then 2 else 1) * (y 1 + h 1) ^ 2 := rfl
    have hWy : W y = y 0 ^ 2 + (if 0 ≤ y 1 then 2 else 1) * y 1 ^ 2 := rfl
    rw [Real.norm_eq_abs, hinner, hWadd, hWy]
    have hrem1 := abs_pw_quad_rem (y 1) (h 1)
    have hquad :
        |((y 0 + h 0) ^ 2 + (if 0 ≤ y 1 + h 1 then 2 else 1) * (y 1 + h 1) ^ 2) -
            (y 0 ^ 2 + (if 0 ≤ y 1 then 2 else 1) * y 1 ^ 2) -
            (2 * y 0 * h 0 + (if 0 ≤ y 1 then 4 else 2) * y 1 * h 1)| ≤
          4 * ‖h‖ ^ 2 := by
      calc |((y 0 + h 0) ^ 2 + (if 0 ≤ y 1 + h 1 then 2 else 1) * (y 1 + h 1) ^ 2) -
              (y 0 ^ 2 + (if 0 ≤ y 1 then 2 else 1) * y 1 ^ 2) -
              (2 * y 0 * h 0 + (if 0 ≤ y 1 then 4 else 2) * y 1 * h 1)|
          = |(h 0 ^ 2) + ((if 0 ≤ y 1 + h 1 then 2 else 1) * (y 1 + h 1) ^ 2 -
              (if 0 ≤ y 1 then 2 else 1) * y 1 ^ 2 -
              (if 0 ≤ y 1 then 4 else 2) * y 1 * h 1)| := by
              congr 1; ring_nf
        _ ≤ |h 0 ^ 2| + |(if 0 ≤ y 1 + h 1 then 2 else 1) * (y 1 + h 1) ^ 2 -
              (if 0 ≤ y 1 then 2 else 1) * y 1 ^ 2 -
              (if 0 ≤ y 1 then 4 else 2) * y 1 * h 1| := abs_add_le _ _
        _ ≤ h 0 ^ 2 + 3 * h 1 ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact add_le_add le_rfl hrem1
        _ ≤ ‖h‖ ^ 2 + 3 * ‖h‖ ^ 2 := add_le_add h_est0 (by linarith)
        _ = 4 * ‖h‖ ^ 2 := by ring
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hquad
  refine hl.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr ⟨c, hc, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma piecewise_quadratic_diag_mem_clarkeHessian
    (s c a : ℝ) (hsa : 0 < s * a)
    (heq : ∀ z : EuclideanSpace ℝ (Fin 2), 0 < s * z 1 →
      WithLp.toLp 2 ![2 * z 0, (if 0 ≤ z 1 then 4 else 2) * z 1] =
      WithLp.toLp 2 ![2 * z 0, c * z 1]) :
    (euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![2, c]) ∈
      clarkeHessian
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + (if 0 ≤ x 1 then 2 else 1) * x 1 ^ 2)
        0 := by
  let W : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ x 0 ^ 2 + (if 0 ≤ x 1 then 2 else 1) * x 1 ^ 2
  have hgrad_eq : gradient W =
      fun y ↦ WithLp.toLp 2 ![2 * y 0, (if 0 ≤ y 1 then 4 else 2) * y 1] :=
    funext fun y ↦ (hasGradientAt_piecewiseQuadratic y).gradient
  let D := (euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![2, c])
  refine bouligandJacobian_subset_clarkeJacobian (gradient W) 0 ?_
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![0, a * ((k : ℝ) + 1)⁻¹]
  have hlin : (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * z 0, c * z 1]) = D := by
    ext z i
    rw [show (D z).ofLp i = (Matrix.diagonal ![2, c] *ᵥ z.ofLp) i by
      rw [ofLp_euclideanCLMToMatrix_symm_apply]]
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hnbhd : ∀ k : ℕ, gradient W =ᶠ[𝓝 (u k)] D := fun k ↦ by
    have hpos : 0 < s * (u k) 1 := by
      simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show s * (a * ((k : ℝ) + 1)⁻¹) = (s * a) * ((k : ℝ) + 1)⁻¹ by ring]
      positivity
    filter_upwards [((continuous_const.mul (PiLp.continuous_apply 2 _ 1)).continuousAt).eventually
      (IsOpen.mem_nhds isOpen_Ioi hpos)] with z hz
    rw [hgrad_eq]
    simpa [← hlin] using heq z (mem_Ioi.mp hz)
  refine ⟨u, ?_, fun k ↦ D.differentiableAt.congr_of_eventuallyEq (hnbhd k),
    tendsto_const_nhds.congr fun k ↦ by rw [(hnbhd k).fderiv_eq, D.fderiv]⟩
  have hpi : Tendsto (fun k : ℕ ↦ ![0, a * ((k : ℝ) + 1)⁻¹]) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp
    · simpa using (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [show (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 (0 : Fin 2 → ℝ) from rfl]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto 0 |>.comp hpi

/-- Concrete `EuclideanSpace ℝ (Fin 2)` $C^{1,1}$ witness: the piecewise quadratic
`W(x) = x₀² + (if 0 ≤ x₁ then 2 else 1) * x₁²` has a local minimum at `0`, continuous gradient
everywhere, locally Lipschitz gradient at `0`, and `clarkeHessian W 0` containing multiple distinct
matrices (`diag(2, 2)` and `diag(2, 4)`), every one positive semidefinite along all directions. -/
theorem exists_piecewise_quadratic_clarkeHessian_fin2 :
    let W : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ x 0 ^ 2 + (if 0 ≤ x 1 then 2 else 1) * x 1 ^ 2
    IsLocalMin W 0 ∧ (∀ y, DifferentiableAt ℝ W y) ∧
      LocallyLipschitzAt (gradient W) 0 ∧
      gradient W 0 = 0 ∧
      (∃ M₁ ∈ clarkeHessian W 0, ∃ M₂ ∈ clarkeHessian W 0, M₁ ≠ M₂) ∧
      ∀ d : EuclideanSpace ℝ (Fin 2), ∃ M ∈ clarkeHessian W 0, 0 ≤ ⟪d, M d⟫_ℝ := by
  let W : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ x 0 ^ 2 + (if 0 ≤ x 1 then 2 else 1) * x 1 ^ 2
  have hmin : IsLocalMin W 0 := Filter.Eventually.of_forall fun x ↦ by
    dsimp only [W]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      le_refl, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> positivity
  have hdiff : ∀ y, DifferentiableAt ℝ W y :=
    fun y ↦ (hasGradientAt_piecewiseQuadratic y).differentiableAt
  have hgrad_eq : gradient W = fun y ↦ WithLp.toLp 2 ![2 * y 0, (if 0 ≤ y 1 then 4 else 2) * y 1] :=
    funext fun y ↦ (hasGradientAt_piecewiseQuadratic y).gradient
  have hlip : LocallyLipschitzAt (gradient W) 0 := by
    refine ⟨5, univ, univ_mem, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    rw [hgrad_eq, dist_eq_norm, dist_eq_norm]
    have h5 : ((5 : ℝ≥0) : ℝ) = 5 := rfl
    rw [h5]
    have hcomp0 : |(WithLp.toLp 2 ![2 * x 0, (if 0 ≤ x 1 then 4 else 2) * x 1] -
        WithLp.toLp 2 ![2 * y 0, (if 0 ≤ y 1 then 4 else 2) * y 1]) 0| ≤ 2 * ‖x - y‖ := by
      simp only [PiLp.sub_apply, Matrix.cons_val_zero]
      rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h0 : |x 0 - y 0| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
      linarith [norm_nonneg (x - y)]
    have hcomp1 : |(WithLp.toLp 2 ![2 * x 0, (if 0 ≤ x 1 then 4 else 2) * x 1] -
        WithLp.toLp 2 ![2 * y 0, (if 0 ≤ y 1 then 4 else 2) * y 1]) 1| ≤ 4 * ‖x - y‖ := by
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 : |x 1 - y 1| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 1
      by_cases hx : 0 ≤ x 1 <;> by_cases hy : 0 ≤ y 1
      · simp only [hx, hy, ↓reduceIte]
        rw [show 4 * x 1 - 4 * y 1 = 4 * (x 1 - y 1) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        linarith
      · simp only [hx, hy, ↓reduceIte]
        have hpos : 0 ≤ x 1 := hx
        have hneg : y 1 < 0 := not_le.mp hy
        rw [abs_of_nonneg (by linarith)]
        calc 4 * x 1 - 2 * y 1 ≤ 4 * (x 1 - y 1) := by linarith
          _ ≤ 4 * |x 1 - y 1| := by rw [abs_of_nonneg (by linarith)]
          _ ≤ 4 * ‖x - y‖ := by linarith
      · simp only [hx, hy, ↓reduceIte]
        have hneg : x 1 < 0 := not_le.mp hx
        have hpos : 0 ≤ y 1 := hy
        rw [abs_of_nonpos (by linarith)]
        calc -(2 * x 1 - 4 * y 1) ≤ 4 * (y 1 - x 1) := by linarith
          _ = 4 * |x 1 - y 1| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          _ ≤ 4 * ‖x - y‖ := by linarith
      · simp only [hx, hy, ↓reduceIte]
        rw [show 2 * x 1 - 2 * y 1 = 2 * (x 1 - y 1) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [norm_nonneg (x - y)]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have ha0 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * ‖x - y‖)).mpr hcomp0
    have ha1 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 4 * ‖x - y‖)).mpr hcomp1
    rw [sq_abs] at ha0 ha1
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ‖x - y‖]
  obtain ⟨hg0, hhi⟩ := exists_mem_clarkeHessian_inner_nonneg_of_isLocalMin hmin
    (Filter.Eventually.of_forall hdiff) hlip
  refine ⟨hmin, hdiff, hlip, hg0, ?_, hhi⟩
  let D₁ := (euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![2, 4])
  let D₂ := (euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![2, 2])
  have hD₁ : D₁ ∈ clarkeHessian W 0 :=
    piecewise_quadratic_diag_mem_clarkeHessian 1 4 1 (by norm_num) fun z hz ↦ by
      have : 0 ≤ z 1 := by linarith
      simp [this]
  have hD₂ : D₂ ∈ clarkeHessian W 0 :=
    piecewise_quadratic_diag_mem_clarkeHessian (-1) 2 (-1) (by norm_num) fun z hz ↦ by
      have : ¬ 0 ≤ z 1 := by linarith
      simp [this]
  refine ⟨D₁, hD₁, D₂, hD₂, fun h ↦ ?_⟩
  have h1 := congrArg (fun L ↦ euclideanCLMToMatrix 2 2 L 1 1) h
  simp only [D₁, D₂, LinearEquiv.apply_symm_apply, Matrix.diagonal_apply_eq,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  norm_num at h1

/-- Rank-drop counterexample for `[EL20]` Lemma 1: `y ↦ Matrix.of (fun _ _ : Fin 1 ↦ y)` has
rank `0` at `y = 0` and rank `1` for `y ≠ 0`, so its kernel map fails lower hemicontinuity (inner
semicontinuity) at `0`. -/
theorem not_lowerHemicontinuousAt_ker_rank_drop :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun y _ _ ↦ y
    ¬ LowerHemicontinuousAt
      (fun y ↦ {d : EuclideanSpace ℝ (Fin 1) | A y *ᵥ d.ofLp = 0}) 0 := by
  intro A hIsc
  have hcont : ContinuousAt A 0 := (continuous_matrix fun _ _ ↦ continuous_id).continuousAt
  rw [lowerHemicontinuousAt_ker_iff_constantRank hcont] at hIsc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hIsc
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have heq := hball (r / 2) hmem
  have hr0 : Matrix.rank (A 0) = 0 := by
    change Matrix.rank (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0
    exact Matrix.rank_zero
  have hr_half : Matrix.rank (A (r / 2)) = 1 := by
    have hdet : (A (r / 2)).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      change r / 2 ≠ 0
      positivity
    exact Matrix.rank_of_det_ne_zero hdet
  omega

end Witnesses

end VariationalAnalysis
