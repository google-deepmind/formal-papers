module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.Morse.FlowExistence
public import TauCeti.Analysis.Calculus.Morse.SpectralSplitting
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous-Time Strict-Saddle Avoidance for Negative-Gradient Flows

This module develops the continuous-time strict-saddle avoidance theory for negative-gradient flows
on real Hilbert spaces, crucially allowing arbitrary zero eigenvalues (degenerate center
directions) in the Hessian at the critical point, in contrast to Morse theory at nondegenerate
critical points.

1. **Strict saddle points (`PaperLib.Optimization.IsStrictSaddlePt`)**: Hilbert-space definition
   requiring vanishing gradient and a direction of strictly negative Hessian curvature, basic
   projection and unit-direction characterizations, and finite-dimensional spectral and Morse-index
   equivalences under pointwise $C^2$ regularity (`ContDiffAt ℝ 2 f x`).
2. **Cone-Lyapunov repulsion**
   (`PaperLib.Optimization.exists_closedBall_strictSaddle_cone_repulsion`): near a $C^2$ strict
   saddle point on a finite-dimensional real Hilbert space, any two forward negative-gradient
   trajectories confined to a sufficiently small closed ball satisfy the orthogonal cone bound
   $\|P_U(\gamma_1(0) - \gamma_2(0))\| \le \|P_{U^\perp}(\gamma_1(0) - \gamma_2(0))\|$, yielding
   uniqueness along every one-dimensional unstable eigenbasis slice of the forward-confined set
   `PaperLib.Optimization.forwardConfinedSet`.
3. **Global measure-zero avoidance**
   (`PaperLib.Optimization.measure_stableSet_negativeGradientFlow_eq_zero`): Haar disintegration
   shows every local forward-confined set has additive Haar measure zero; for a globally $C^2$
   objective with globally Lipschitz gradient, covering the global stable set by smooth
   integer-time backward flow images proves that the stable set of any strict saddle point (and
   any countable union thereof) has measure zero.
4. **Positive degenerate-center and sharpness witnesses**: on `EuclideanSpace ℝ (Fin 2)`, the
   degenerate saddle $f(x) = -x_0^2 / 2$ has a nontrivial Hessian kernel (hence is not a Morse
   nondegenerate critical point) yet is a strict saddle whose stable set has volume zero, whereas
   $g(x) = \|x\|^2 / 2$ is critical at $0$, fails `PaperLib.Optimization.IsStrictSaddlePt`, and
   has global stable set `Set.univ` of nonzero volume.

## Main definitions

* `PaperLib.Optimization.IsStrictSaddlePt`
* `PaperLib.Optimization.forwardConfinedSet`

## Main results

* `PaperLib.Optimization.isStrictSaddlePt_def`, `PaperLib.Optimization.isStrictSaddlePt_iff`,
  `PaperLib.Optimization.IsStrictSaddlePt.gradient_eq_zero`,
  `PaperLib.Optimization.IsStrictSaddlePt.exists_inner_hessianOperator_neg`,
  `PaperLib.Optimization.IsStrictSaddlePt.exists_ne_zero`,
  `PaperLib.Optimization.isStrictSaddlePt_iff_exists_ne_zero`,
  `PaperLib.Optimization.isStrictSaddlePt_iff_exists_norm_eq_one`,
  `PaperLib.Optimization.isStrictSaddlePt_iff_exists_eigenvalue_neg`,
  `PaperLib.Optimization.isStrictSaddlePt_iff_morseIndex_pos`.
* `PaperLib.Optimization.forwardConfinedSet_def`,
  `PaperLib.Optimization.mem_forwardConfinedSet_iff`,
  `PaperLib.Optimization.forwardConfinedSet_subset_closedBall`,
  `PaperLib.Optimization.isClosed_forwardConfinedSet`,
  `PaperLib.Optimization.measurableSet_forwardConfinedSet`,
  `PaperLib.Optimization.stableSet_subset_iUnion_image_forwardConfinedSet`,
  `PaperLib.Optimization.exists_closedBall_strictSaddle_cone_repulsion`,
  `PaperLib.Optimization.exists_closedBall_strictSaddle_cone_repulsion_and_slice_eq`,
  `PaperLib.Optimization.exists_closedBall_strictSaddle_slice_eq`.
* `PaperLib.Optimization.measure_forwardConfinedSet_eq_zero_of_slice_eq`,
  `PaperLib.Optimization.measure_stableSet_negativeGradientFlow_eq_zero`,
  `PaperLib.Optimization.volume_stableSet_negativeGradientFlow_eq_zero`,
  `PaperLib.Optimization.setOf_tendsto_neg_gradient_eq_stableSet`,
  `PaperLib.Optimization.volume_setOf_tendsto_neg_gradient_eq_zero`,
  `PaperLib.Optimization.measure_iUnion_stableSet_strictSaddle_eq_zero`,
  `PaperLib.Optimization.volume_iUnion_stableSet_strictSaddle_eq_zero`.

## References

* J. D. Lee, M. Simchowitz, M. I. Jordan, and B. Recht, *Gradient Descent Only Converges to
  Minimizers*, COLT 2016, PMLR 49, 1246–1257.
* J. D. Lee, I. Panageas, G. Piliouras, M. Simchowitz, M. I. Jordan, and B. Recht,
  *First-Order Methods Almost Always Avoid Strict Saddle Points*, *Math. Program.* 176 (2019),
  311–337, doi:10.1007/s10107-019-01374-3.
* Ronald Katende, Henry Kasumba, *Curvature-Adaptive Perturbation and Subspace Descent for
  Robust Saddle Point Escape in High-Dimensional Optimization*, arXiv:2409.12604 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient NNReal

namespace PaperLib.Optimization

/-! ### 1. Strict Saddle Points on Real Hilbert Spaces -/

section HilbertStrictSaddle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point `x` in a real Hilbert space `E` is a **strict saddle point** of `f : E → ℝ` if
`∇ f x = 0` and there exists a direction `v : E` along which the Hessian quadratic form is strictly
negative: `⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0`. Zero eigenvalues in complementary directions
are permitted. -/
def IsStrictSaddlePt (f : E → ℝ) (x : E) : Prop :=
  ∇ f x = 0 ∧ ∃ v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0

/-- Definitional unfolding of `PaperLib.Optimization.IsStrictSaddlePt`. -/
theorem isStrictSaddlePt_def (f : E → ℝ) (x : E) :
    IsStrictSaddlePt f x = (∇ f x = 0 ∧ ∃ v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0) := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsStrictSaddlePt` in terms of vanishing gradient
and a negative-curvature direction for `TauCeti.hessianOperator`. -/
@[grind =]
theorem isStrictSaddlePt_iff {f : E → ℝ} {x : E} :
    IsStrictSaddlePt f x ↔ ∇ f x = 0 ∧ ∃ v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0 :=
  Iff.rfl

/-- The gradient of `f` vanishes at any strict saddle point. -/
theorem IsStrictSaddlePt.gradient_eq_zero {f : E → ℝ} {x : E} (h : IsStrictSaddlePt f x) :
    ∇ f x = 0 :=
  h.1

/-- At any strict saddle point there exists a direction of strictly negative Hessian curvature. -/
theorem IsStrictSaddlePt.exists_inner_hessianOperator_neg {f : E → ℝ} {x : E}
    (h : IsStrictSaddlePt f x) :
    ∃ v : E, ⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0 :=
  h.2

/-- A negative-curvature witness at a strict saddle point is automatically nonzero. -/
theorem IsStrictSaddlePt.exists_ne_zero {f : E → ℝ} {x : E} (h : IsStrictSaddlePt f x) :
    ∃ v : E, v ≠ 0 ∧ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0 := by
  obtain ⟨v, hv⟩ := h.2
  refine ⟨v, ?_, hv⟩
  rintro rfl
  simp at hv

/-- Equivalent characterization of `PaperLib.Optimization.IsStrictSaddlePt` with an explicit
`v ≠ 0` condition on the negative-curvature witness. -/
theorem isStrictSaddlePt_iff_exists_ne_zero {f : E → ℝ} {x : E} :
    IsStrictSaddlePt f x ↔
      ∇ f x = 0 ∧ ∃ v : E, v ≠ 0 ∧ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0 :=
  ⟨fun h ↦ ⟨h.1, h.exists_ne_zero⟩, fun ⟨hg, v, _, hv⟩ ↦ ⟨hg, v, hv⟩⟩

/-- Equivalent unit-sphere characterization of `PaperLib.Optimization.IsStrictSaddlePt`. -/
theorem isStrictSaddlePt_iff_exists_norm_eq_one {f : E → ℝ} {x : E} :
    IsStrictSaddlePt f x ↔
      ∇ f x = 0 ∧ ∃ v : E, ‖v‖ = 1 ∧ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ < 0 := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hg, v, _, hv⟩ ↦ ⟨hg, v, hv⟩⟩
  obtain ⟨v, hv0, hv⟩ := h.exists_ne_zero
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
  · simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    have hpos : 0 < ‖v‖⁻¹ * ‖v‖⁻¹ := mul_pos (inv_pos.2 hvn) (inv_pos.2 hvn)
    nlinarith

end HilbertStrictSaddle

section FiniteDimStrictSaddle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma inner_hessianOperator_eq_sum_eigenvalues {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (u : E) :
    ⟪u, TauCeti.hessianOperator f x u⟫_ℝ =
      ∑ i, hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvalues rfl i *
        ((hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl).repr u i) ^ 2 := by
  let hSym := hf.isSelfAdjoint_hessianOperator.isSymmetric
  let b := hSym.eigenvectorBasis rfl
  rw [real_inner_comm, ← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happ := hSym.eigenvectorBasis_apply_self_apply rfl u i
  change b.repr (TauCeti.hessianOperator f x u) i = hSym.eigenvalues rfl i * b.repr u i at happ
  rw [RCLike.inner_apply, conj_trivial, happ]
  ring

private lemma norm_sq_eq_sum_eigenvectorBasis_repr {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (u : E) :
    ‖u‖ ^ 2 =
      ∑ i, ((hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl).repr u i) ^ 2 := by
  rw [← (hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl).repr.norm_map u,
    PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- On a finite-dimensional real Hilbert space, a point `x` at which `f` is $C^2$ is a strict
saddle point if and only if `∇ f x = 0` and at least one eigenvalue of
`TauCeti.hessianOperator f x` is strictly negative. -/
theorem isStrictSaddlePt_iff_exists_eigenvalue_neg {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    IsStrictSaddlePt f x ↔
      ∇ f x = 0 ∧
        ∃ i, hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvalues rfl i < 0 := by
  let hSym := hf.isSelfAdjoint_hessianOperator.isSymmetric
  let b := hSym.eigenvectorBasis rfl
  refine and_congr_right fun _ ↦ ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra! hnonneg
    have hsum : 0 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ := by
      rw [inner_hessianOperator_eq_sum_eigenvalues hf v]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnonneg i) (sq_nonneg _)
    linarith
  · refine ⟨b i, ?_⟩
    have happ : TauCeti.hessianOperator f x (b i) = hSym.eigenvalues rfl i • b i :=
      hSym.apply_eigenvectorBasis rfl i
    rw [happ, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    linarith

/-- On a finite-dimensional real Hilbert space, a point `x` at which `f` is $C^2$ is a strict
saddle point if and only if `∇ f x = 0` and `0 < TauCeti.morseIndex f x`. -/
theorem isStrictSaddlePt_iff_morseIndex_pos {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    IsStrictSaddlePt f x ↔ ∇ f x = 0 ∧ 0 < TauCeti.morseIndex f x := by
  rw [isStrictSaddlePt_iff_exists_eigenvalue_neg hf,
    hf.morseIndex_eq_ncard_hessianOperator_eigenvalues_neg]
  refine and_congr_right fun _ ↦ ?_
  rw [Set.ncard_pos]
  exact Iff.rfl

end FiniteDimStrictSaddle

/-! ### 2. Forward-Confined Sets and Cone-Lyapunov Repulsion -/

section ForwardConfinedSet

variable {E : Type*} [PseudoMetricSpace E]

/-- The **forward-confined set** of radius `r` around `x` under a real flow `φ`: the initial
points in `Metric.closedBall x r` whose entire forward trajectories `t ≥ 0` remain inside
`Metric.closedBall x r`. -/
def forwardConfinedSet (φ : Flow ℝ E) (x : E) (r : ℝ) : Set E :=
  {y ∈ Metric.closedBall x r | ∀ t : ℝ, 0 ≤ t → φ t y ∈ Metric.closedBall x r}

/-- Definitional equality for `PaperLib.Optimization.forwardConfinedSet`. -/
theorem forwardConfinedSet_def (φ : Flow ℝ E) (x : E) (r : ℝ) :
    forwardConfinedSet φ x r =
      {y ∈ Metric.closedBall x r | ∀ t : ℝ, 0 ≤ t → φ t y ∈ Metric.closedBall x r} := by
  rfl

/-- Membership characterization of `PaperLib.Optimization.forwardConfinedSet`: `y` stays in
`Metric.closedBall x r` at all forward times `t ≥ 0`. -/
@[grind =]
theorem mem_forwardConfinedSet_iff {φ : Flow ℝ E} {x : E} {r : ℝ} {y : E} :
    y ∈ forwardConfinedSet φ x r ↔
      y ∈ Metric.closedBall x r ∧ ∀ t : ℝ, 0 ≤ t → φ t y ∈ Metric.closedBall x r :=
  Iff.rfl

/-- Every forward-confined set is contained in its defining closed ball. -/
theorem forwardConfinedSet_subset_closedBall {φ : Flow ℝ E} {x : E} {r : ℝ} :
    forwardConfinedSet φ x r ⊆ Metric.closedBall x r :=
  fun _ hy ↦ hy.1

/-- The forward-confined set `forwardConfinedSet φ x r` is closed in `E`. -/
theorem isClosed_forwardConfinedSet (φ : Flow ℝ E) (x : E) (r : ℝ) :
    IsClosed (forwardConfinedSet φ x r) := by
  have heq : forwardConfinedSet φ x r =
      Metric.closedBall x r ∩ ⋂ (t : ℝ) (_ : 0 ≤ t), (fun y ↦ φ t y) ⁻¹' Metric.closedBall x r := by
    ext y
    simp [mem_forwardConfinedSet_iff]
  rw [heq]
  exact isClosed_closedBall.inter <|
    isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_closedBall.preimage (φ.continuous_toFun t)

/-- In any space with measurable open sets, `forwardConfinedSet φ x r` is measurable. -/
theorem measurableSet_forwardConfinedSet [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ : Flow ℝ E) (x : E) (r : ℝ) :
    MeasurableSet (forwardConfinedSet φ x r) :=
  (isClosed_forwardConfinedSet φ x r).measurableSet

/-- Every point of `Flow.stableSet φ x` enters `forwardConfinedSet φ x r` (for `0 < r`) after some
natural-number time, so `Flow.stableSet φ x` is covered by the countable union of integer-time
backward flow images of `forwardConfinedSet φ x r`. -/
theorem stableSet_subset_iUnion_image_forwardConfinedSet {φ : Flow ℝ E} {x : E} {r : ℝ}
    (hr : 0 < r) :
    Flow.stableSet φ x ⊆ ⋃ k : ℕ, (φ (-(k : ℝ))) '' forwardConfinedSet φ x r := by
  intro y hy
  have hball : ∀ᶠ t in atTop, φ t y ∈ Metric.closedBall x r :=
    (Flow.mem_stableSet.1 hy).eventually (Metric.closedBall_mem_nhds x hr)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hball
  obtain ⟨k, hk⟩ := exists_nat_ge T
  refine mem_iUnion.2 ⟨k, φ (k : ℝ) y, ?_, by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]⟩
  refine mem_forwardConfinedSet_iff.2 ⟨hT (k : ℝ) hk, fun t ht ↦ ?_⟩
  rw [← φ.map_add]
  exact hT (t + (k : ℝ)) (by linarith)

end ForwardConfinedSet

section ConeRepulsion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spectral gap and quadratic-form bounds on the unstable subspace and its orthogonal complement
at a $C^2$ strict saddle point. -/
private lemma exists_unstable_spectral_gap {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hs : IsStrictSaddlePt f x) :
    ∃ γ > 0,
      (∀ z : E,
        γ * ‖hf.unstableLinearSubspace.starProjection z‖ ^ 2 ≤
          ⟪hf.unstableLinearSubspace.starProjection z,
            -TauCeti.hessianOperator f x z⟫_ℝ) ∧
      (∀ z : E,
        ⟪hf.unstableLinearSubspaceᗮ.starProjection z,
          -TauCeti.hessianOperator f x z⟫_ℝ ≤ 0) := by
  classical
  set hSym := hf.isSelfAdjoint_hessianOperator.isSymmetric
  set b := hSym.eigenvectorBasis rfl
  set ev := hSym.eigenvalues rfl
  let U := hf.unstableLinearSubspace
  obtain ⟨i₀, hi₀⟩ := (isStrictSaddlePt_iff_exists_eigenvalue_neg hf).1 hs |>.2
  let Sneg : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter fun i ↦ ev i < 0
  have hSneg : Sneg.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨imin, himin_mem, himin_le⟩ := Finset.exists_min_image Sneg (fun i ↦ -ev i) hSneg
  set γ : ℝ := -ev imin
  have hγ_pos : 0 < γ := neg_pos.2 (Finset.mem_filter.1 himin_mem).2
  have hHu_orth (u w : E) (hu : u ∈ U) (hw : w ∈ Uᗮ) :
      ⟪u, TauCeti.hessianOperator f x w⟫_ℝ = 0 ∧
        ⟪w, TauCeti.hessianOperator f x u⟫_ℝ = 0 := by
    have hHu : TauCeti.hessianOperator f x u ∈ U :=
      hf.map_hessianOperator_unstableLinearSubspace_le ⟨u, hu, rfl⟩
    have h1 : ⟪TauCeti.hessianOperator f x u, w⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hHu hw
    refine ⟨?_, ?_⟩
    · calc ⟪u, TauCeti.hessianOperator f x w⟫_ℝ
          = ⟪TauCeti.hessianOperator f x u, w⟫_ℝ := (hSym u w).symm
        _ = 0 := h1
    · rw [real_inner_comm, h1]
  refine ⟨γ, hγ_pos, fun z ↦ ?_, fun z ↦ ?_⟩
  · set u : E := U.starProjection z
    set w : E := Uᗮ.starProjection z
    have hu : u ∈ U := U.starProjection_apply_mem z
    have hw : w ∈ Uᗮ := Uᗮ.starProjection_apply_mem z
    have hzw : z = u + w := by
      simp [u, w, Submodule.starProjection_orthogonal_val]
    have hlin : ⟪u, -TauCeti.hessianOperator f x z⟫_ℝ = -⟪u, TauCeti.hessianOperator f x u⟫_ℝ := by
      rw [hzw, map_add, neg_add, inner_add_right, inner_neg_right, inner_neg_right,
        (hHu_orth u w hu hw).1, neg_zero, add_zero]
    rw [hlin, inner_hessianOperator_eq_sum_eigenvalues hf u,
      norm_sq_eq_sum_eigenvectorBasis_repr hf u, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hcoord : b.repr u i = 0
    · rw [hcoord]
      simp
    · have hisupp : i ∈ (b.toBasis.repr u).support := by
        rw [Finsupp.mem_support_iff, OrthonormalBasis.coe_toBasis_repr_apply]
        exact hcoord
      have hevi : ev i < 0 := (hf.mem_unstableLinearSubspace_iff.1 hu) i hisupp
      have hγi : γ ≤ -ev i := himin_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hevi⟩)
      nlinarith [sq_nonneg (b.repr u i)]
  · set u : E := U.starProjection z
    set w : E := Uᗮ.starProjection z
    have hu : u ∈ U := U.starProjection_apply_mem z
    have hw : w ∈ Uᗮ := Uᗮ.starProjection_apply_mem z
    have hzw : z = u + w := by
      simp [u, w, Submodule.starProjection_orthogonal_val]
    have hlin : ⟪w, -TauCeti.hessianOperator f x z⟫_ℝ = -⟪w, TauCeti.hessianOperator f x w⟫_ℝ := by
      rw [hzw, map_add, neg_add, inner_add_right, inner_neg_right, inner_neg_right,
        (hHu_orth u w hu hw).2, neg_zero, zero_add]
    rw [hlin, inner_hessianOperator_eq_sum_eigenvalues hf w]
    refine neg_nonpos.2 (Finset.sum_nonneg fun i _ ↦ ?_)
    by_cases hevi : ev i < 0
    · have hbi : b i ∈ U := by
        rw [hf.mem_unstableLinearSubspace_iff]
        intro j hj
        rw [← b.coe_toBasis, Module.Basis.repr_self, Finsupp.mem_support_single] at hj
        exact hj.1 ▸ hevi
      have hcoord : b.repr w i = 0 := by
        rw [b.repr_apply_apply]
        exact Submodule.inner_right_of_mem_orthogonal hbi hw
      rw [hcoord]
      simp
    · exact mul_nonneg (not_lt.1 hevi) (sq_nonneg _)

/-- Derivative of `t ↦ ‖P (z t)‖ ^ 2` for an orthogonal projection `P = W.starProjection`. -/
private lemma hasDerivWithinAt_norm_starProjection_sq {W : Submodule ℝ E}
    {z : ℝ → E} {v : E} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z v s t) :
    HasDerivWithinAt (fun τ ↦ ‖W.starProjection (z τ)‖ ^ 2)
      (2 * ⟪W.starProjection (z t), v⟫_ℝ) s t := by
  have hPz : HasDerivWithinAt (fun τ ↦ W.starProjection (z τ)) (W.starProjection v) s t :=
    W.starProjection.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hsq : (fun τ ↦ ‖W.starProjection (z τ)‖ ^ 2) =
      fun τ ↦ ⟪W.starProjection (z τ), W.starProjection (z τ)⟫_ℝ := by
    ext τ
    exact (real_inner_self_eq_norm_sq _).symm
  rw [hsq]
  refine (hPz.inner ℝ hPz).congr_deriv ?_
  have hadj : ⟪W.starProjection (z t), W.starProjection v⟫_ℝ = ⟪W.starProjection (z t), v⟫_ℝ := by
    have horth : ⟪W.starProjection (z t), v - W.starProjection v⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem (z t))
        (W.sub_starProjection_mem_orthogonal v)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have hadj' : ⟪W.starProjection v, W.starProjection (z t)⟫_ℝ = ⟪W.starProjection (z t), v⟫_ℝ := by
    rw [real_inner_comm, hadj]
  simp only [hadj, hadj']
  ring

/-- **Cone-Lyapunov Repulsion on Forward-Confined Orbits.**
Near a $C^2$ strict saddle point `x` on a finite-dimensional real Hilbert space `E`, there exists a
radius `r > 0` such that for any two forward negative-gradient curves `γ₁, γ₂ : ℝ → E` confined to
`Metric.closedBall x r` for all `t ≥ 0`, the unstable projection of their initial difference is
bounded by its orthogonal complement:
`‖hf.unstableLinearSubspace.starProjection (γ₁ 0 - γ₂ 0)‖ ≤
  ‖hf.unstableLinearSubspaceᗮ.starProjection (γ₁ 0 - γ₂ 0)‖`. -/
theorem exists_closedBall_strictSaddle_cone_repulsion {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hs : IsStrictSaddlePt f x) :
    ∃ r > 0, ∀ γ₁ γ₂ : ℝ → E,
      (∀ t ≥ 0, HasDerivWithinAt γ₁ (-∇ f (γ₁ t)) (Ici 0) t) →
      (∀ t ≥ 0, HasDerivWithinAt γ₂ (-∇ f (γ₂ t)) (Ici 0) t) →
      (∀ t ≥ 0, γ₁ t ∈ Metric.closedBall x r) →
      (∀ t ≥ 0, γ₂ t ∈ Metric.closedBall x r) →
      ‖hf.unstableLinearSubspace.starProjection (γ₁ 0 - γ₂ 0)‖ ≤
        ‖hf.unstableLinearSubspaceᗮ.starProjection (γ₁ 0 - γ₂ 0)‖ := by
  obtain ⟨γ, hγ_pos, hU_lower, hS_upper⟩ := exists_unstable_spectral_gap hf hs
  let ε : ℝ≥0 := ⟨γ / 4, by positivity⟩
  have hε_pos : 0 < ε := by
    change 0 < γ / 4
    positivity
  obtain ⟨r, hr_pos, hlip⟩ := hf.exists_lipschitzOnWith_negativeGradientRemainder ε hε_pos
  refine ⟨r, hr_pos, fun γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ ↦ ?_⟩
  let U := hf.unstableLinearSubspace
  let z : ℝ → E := fun t ↦ γ₁ t - γ₂ t
  let v : ℝ → E := fun t ↦ -∇ f (γ₁ t) - -∇ f (γ₂ t)
  let g : ℝ → ℝ := fun t ↦ ‖U.starProjection (z t)‖ ^ 2 - ‖Uᗮ.starProjection (z t)‖ ^ 2
  let g' : ℝ → ℝ := fun t ↦
    2 * ⟪U.starProjection (z t), v t⟫_ℝ - 2 * ⟪Uᗮ.starProjection (z t), v t⟫_ℝ
  have hg_deriv : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Ici 0) t := fun t ht ↦
    (hasDerivWithinAt_norm_starProjection_sq ((hγ₁ t ht).sub (hγ₂ t ht))).sub
      (hasDerivWithinAt_norm_starProjection_sq ((hγ₁ t ht).sub (hγ₂ t ht)))
  have hg_cont : ContinuousOn g (Ici 0) := fun t ht ↦ (hg_deriv t ht).continuousWithinAt
  have hg'_lower : ∀ t ≥ 0, 0 ≤ g t → γ * g t ≤ g' t := by
    intro t ht hgt
    set u : E := U.starProjection (z t)
    set w : E := Uᗮ.starProjection (z t)
    set rem : E := TauCeti.negativeGradientRemainder f x (γ₁ t) -
      TauCeti.negativeGradientRemainder f x (γ₂ t)
    have hzw : z t = u + w := by simp [u, w, Submodule.starProjection_orthogonal_val]
    have horth : ⟪u, w⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (U.starProjection_apply_mem _)
        (Uᗮ.starProjection_apply_mem _)
    have hpyth_add : ‖z t‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [hzw, norm_add_sq_real, horth]
      ring
    have hpyth_sub : ‖u - w‖ ^ 2 = ‖z t‖ ^ 2 := by
      rw [norm_sub_sq_real, horth, hpyth_add]
      ring
    have hnorm_uw : ‖u - w‖ = ‖z t‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hpyth_sub
    have hv_eq : v t = -TauCeti.hessianOperator f x (z t) + rem := by
      have h1 := TauCeti.neg_gradient_eq_neg_hessianOperator_add_negativeGradientRemainder
        f x (γ₁ t)
      have h2 := TauCeti.neg_gradient_eq_neg_hessianOperator_add_negativeGradientRemainder
        f x (γ₂ t)
      simp only [Pi.neg_apply] at h1 h2
      have hsub : (γ₁ t - x) - (γ₂ t - x) = z t := by
        dsimp only [z]
        abel
      calc v t = (-TauCeti.hessianOperator f x (γ₁ t - x) +
            TauCeti.negativeGradientRemainder f x (γ₁ t)) -
          (-TauCeti.hessianOperator f x (γ₂ t - x) +
            TauCeti.negativeGradientRemainder f x (γ₂ t)) := by
            dsimp only [v]
            rw [h1, h2]
        _ = -TauCeti.hessianOperator f x ((γ₁ t - x) - (γ₂ t - x)) + rem := by
            simp only [rem, map_sub]
            abel
        _ = -TauCeti.hessianOperator f x (z t) + rem := by rw [hsub]
    have hrem_norm : ‖rem‖ ≤ (γ / 4) * ‖z t‖ := by
      have h := hlip.norm_sub_le (hb₁ t ht) (hb₂ t ht)
      have hε_coe : (ε : ℝ) = γ / 4 := rfl
      rw [hε_coe] at h
      exact h
    have hcs : |⟪u - w, rem⟫_ℝ| ≤ (γ / 4) * ‖z t‖ ^ 2 := by
      calc |⟪u - w, rem⟫_ℝ| ≤ ‖u - w‖ * ‖rem‖ := abs_real_inner_le_norm _ _
        _ = ‖z t‖ * ‖rem‖ := by rw [hnorm_uw]
        _ ≤ ‖z t‖ * ((γ / 4) * ‖z t‖) :=
            mul_le_mul_of_nonneg_left hrem_norm (norm_nonneg _)
        _ = (γ / 4) * ‖z t‖ ^ 2 := by ring
    have hg'_split : g' t = 2 * ⟪u, -TauCeti.hessianOperator f x (z t)⟫_ℝ -
        2 * ⟪w, -TauCeti.hessianOperator f x (z t)⟫_ℝ + 2 * ⟪u - w, rem⟫_ℝ := by
      dsimp only [g', u, w]
      rw [hv_eq, inner_add_right, inner_add_right, inner_sub_left]
      ring
    have hu_ge : γ * ‖u‖ ^ 2 ≤ ⟪u, -TauCeti.hessianOperator f x (z t)⟫_ℝ := hU_lower (z t)
    have hw_le : ⟪w, -TauCeti.hessianOperator f x (z t)⟫_ℝ ≤ 0 := hS_upper (z t)
    have hw_sq_le : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      dsimp only [g, u, w] at hgt
      linarith
    have hz_sq_le : ‖z t‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by linarith
    have hrem_lower : -(γ / 4 * ‖z t‖ ^ 2) ≤ ⟪u - w, rem⟫_ℝ := (abs_le.1 hcs).1
    have hg_le_u : g t ≤ ‖u‖ ^ 2 := by
      dsimp only [g, u, w]
      linarith [sq_nonneg ‖w‖]
    nlinarith [hw_sq_le, hz_sq_le, hg_le_u]
  by_contra! hlt
  have hg0_pos : 0 < g 0 := by
    dsimp only [g]
    nlinarith [norm_nonneg (U.starProjection (z 0)), norm_nonneg (Uᗮ.starProjection (z 0))]
  have hg_half : ∀ t ≥ 0, g 0 / 2 ≤ g t := by
    by_contra! hdrop
    obtain ⟨T, hT0, hTg⟩ := hdrop
    let B : Set ℝ := Ici 0 ∩ g ⁻¹' Iic (g 0 / 2)
    have hB_closed : IsClosed B :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have hB_ne : B.Nonempty := ⟨T, hT0, hTg.le⟩
    have hB_bdd : BddBelow B := ⟨0, fun t ht ↦ ht.1⟩
    have ht0_mem : sInf B ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    set t₀ : ℝ := sInf B
    have ht0_nonneg : 0 ≤ t₀ := ht0_mem.1
    have hgt0_le : g t₀ ≤ g 0 / 2 := ht0_mem.2
    have hmono : MonotoneOn g (Icc 0 t₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
        (hg_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ (hg_deriv t (interior_subset ht).1).mono
          (interior_subset.trans Icc_subset_Ici_self))
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_not_B : t ∉ B := fun hmem ↦ (not_le.2 ht.2) (csInf_le hB_bdd hmem)
      have hgt_gt : g 0 / 2 < g t := by
        by_contra! hle
        exact ht_not_B ⟨ht.1.le, hle⟩
      have hgt_nonneg : 0 ≤ g t := by linarith
      exact (mul_nonneg hγ_pos.le hgt_nonneg).trans (hg'_lower t ht.1.le hgt_nonneg)
    have hg0_le : g 0 ≤ g t₀ := hmono ⟨le_rfl, ht0_nonneg⟩ ⟨ht0_nonneg, le_rfl⟩ ht0_nonneg
    linarith
  set c : ℝ := γ * (g 0 / 2)
  have hc_pos : 0 < c := by positivity
  have hlin_growth : MonotoneOn (fun t ↦ g t - c * t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun t ↦ g' t - c)
      (hg_cont.sub (continuous_const.mul continuous_id).continuousOn)
      (fun t ht ↦ ?_)
      fun t ht ↦ ?_
    · have h1 : HasDerivWithinAt g (g' t) (interior (Ici 0)) t :=
        (hg_deriv t (interior_subset ht)).mono interior_subset
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ c * s) (c * 1) (interior (Ici 0)) t :=
        ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
      simpa only [mul_one] using h1.fun_sub h2
    · have ht0 : 0 ≤ t := interior_subset ht
      have hgt_half : g 0 / 2 ≤ g t := hg_half t ht0
      have hgt_nonneg : 0 ≤ g t := by linarith
      have hg'_ge : c ≤ g' t :=
        (mul_le_mul_of_nonneg_left hgt_half hγ_pos.le).trans (hg'_lower t ht0 hgt_nonneg)
      linarith
  set T : ℝ := 4 * r ^ 2 / c + 1
  have hT_nonneg : 0 ≤ T := by positivity
  have hdiff_le := hlin_growth (le_rfl : (0 : ℝ) ∈ Ici 0) hT_nonneg hT_nonneg
  have hgT_lower : g 0 + c * T ≤ g T := by
    dsimp only at hdiff_le
    linarith
  have hzT_le : ‖z T‖ ≤ 2 * r := by
    calc ‖z T‖ = dist (γ₁ T) (γ₂ T) := (dist_eq_norm _ _).symm
      _ ≤ dist (γ₁ T) x + dist x (γ₂ T) := dist_triangle _ _ _
      _ = dist (γ₁ T) x + dist (γ₂ T) x := by rw [dist_comm x]
      _ ≤ r + r := add_le_add (mem_closedBall.1 (hb₁ T hT_nonneg))
          (mem_closedBall.1 (hb₂ T hT_nonneg))
      _ = 2 * r := by ring
  have hgT_upper : g T ≤ 4 * r ^ 2 := by
    have hproj_le : ‖U.starProjection (z T)‖ ≤ ‖z T‖ := U.norm_starProjection_apply_le (z T)
    have h1 : ‖U.starProjection (z T)‖ ^ 2 ≤ (2 * r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hproj_le.trans hzT_le) 2
    dsimp only [g]
    linarith [sq_nonneg ‖Uᗮ.starProjection (z T)‖]
  have hcT : c * T = 4 * r ^ 2 + c := by
    dsimp only [T]
    field_simp [hc_pos.ne']
  linarith [hgT_lower]

/-- **Simultaneous Cone-Lyapunov Repulsion and Unstable-Slice Uniqueness.**
Near a $C^2$ strict saddle point `x` on a finite-dimensional real Hilbert space `E`, there exists a
single radius `r > 0` such that for any two forward negative-gradient curves `γ₁, γ₂ : ℝ → E`
confined to `Metric.closedBall x r` for all `t ≥ 0`:
1. `‖hf.unstableLinearSubspace.starProjection (γ₁ 0 - γ₂ 0)‖ ≤
   ‖hf.unstableLinearSubspaceᗮ.starProjection (γ₁ 0 - γ₂ 0)‖`; and
2. for every eigenbasis index `i₀` with negative eigenvalue, if `γ₁ 0` and `γ₂ 0` agree on all
   eigenbasis coordinates `j ≠ i₀`, then `γ₁ 0 = γ₂ 0`. -/
theorem exists_closedBall_strictSaddle_cone_repulsion_and_slice_eq {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hs : IsStrictSaddlePt f x) :
    ∃ r > 0,
      (∀ γ₁ γ₂ : ℝ → E,
        (∀ t ≥ 0, HasDerivWithinAt γ₁ (-∇ f (γ₁ t)) (Ici 0) t) →
        (∀ t ≥ 0, HasDerivWithinAt γ₂ (-∇ f (γ₂ t)) (Ici 0) t) →
        (∀ t ≥ 0, γ₁ t ∈ Metric.closedBall x r) →
        (∀ t ≥ 0, γ₂ t ∈ Metric.closedBall x r) →
        ‖hf.unstableLinearSubspace.starProjection (γ₁ 0 - γ₂ 0)‖ ≤
          ‖hf.unstableLinearSubspaceᗮ.starProjection (γ₁ 0 - γ₂ 0)‖) ∧
      (∀ i₀ : Fin (Module.finrank ℝ E),
        hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvalues rfl i₀ < 0 →
        ∀ γ₁ γ₂ : ℝ → E,
          (∀ t ≥ 0, HasDerivWithinAt γ₁ (-∇ f (γ₁ t)) (Ici 0) t) →
          (∀ t ≥ 0, HasDerivWithinAt γ₂ (-∇ f (γ₂ t)) (Ici 0) t) →
          (∀ t ≥ 0, γ₁ t ∈ Metric.closedBall x r) →
          (∀ t ≥ 0, γ₂ t ∈ Metric.closedBall x r) →
          (∀ j ≠ i₀,
            (hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl).repr
                (γ₁ 0) j =
              (hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl).repr
                (γ₂ 0) j) →
          γ₁ 0 = γ₂ 0) := by
  obtain ⟨r, hr_pos, hcone⟩ := exists_closedBall_strictSaddle_cone_repulsion hf hs
  refine ⟨r, hr_pos, hcone, fun i₀ hi₀ γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂ hcoords ↦ ?_⟩
  let U := hf.unstableLinearSubspace
  have hmemU : γ₁ 0 - γ₂ 0 ∈ U := by
    rw [hf.mem_unstableLinearSubspace_iff]
    intro j hj
    by_cases hji : j = i₀
    · exact hji ▸ hi₀
    · exfalso
      rw [Finsupp.mem_support_iff, OrthonormalBasis.coe_toBasis_repr_apply, map_sub,
        PiLp.sub_apply, hcoords j hji, sub_self] at hj
      exact hj rfl
  have hPU : U.starProjection (γ₁ 0 - γ₂ 0) = γ₁ 0 - γ₂ 0 :=
    Submodule.starProjection_eq_self_iff.2 hmemU
  have hPS : Uᗮ.starProjection (γ₁ 0 - γ₂ 0) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hmemU
  have hle := hcone γ₁ γ₂ hγ₁ hγ₂ hb₁ hb₂
  rw [hPU, hPS, norm_zero] at hle
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

/-- **One-dimensional unstable slice uniqueness on forward-confined sets.**
At a $C^2$ strict saddle point `x` of `f`, let `b` be the Hessian eigenbasis.
For any negative-gradient flow `φ` of `f`, on a sufficiently small closed ball of radius `r > 0`,
for every eigenbasis index `i₀` with negative eigenvalue, any two points
`x₁, x₂ ∈ forwardConfinedSet φ x r` agreeing on all `b`-coordinates `j ≠ i₀` must coincide
(`x₁ = x₂`). -/
theorem exists_closedBall_strictSaddle_slice_eq {f : E → ℝ} {x : E} {φ : Flow ℝ E}
    (hφ : Flow.IsNegativeGradient φ f) (hf : ContDiffAt ℝ 2 f x) (hs : IsStrictSaddlePt f x) :
    ∃ r > 0, ∀ i₀ : Fin (Module.finrank ℝ E),
      hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvalues rfl i₀ < 0 →
      ∀ x₁ ∈ forwardConfinedSet φ x r, ∀ x₂ ∈ forwardConfinedSet φ x r,
        (∀ j ≠ i₀,
          (hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl).repr x₁ j =
            (hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl).repr x₂ j) →
        x₁ = x₂ := by
  obtain ⟨r, hr_pos, _, hslice⟩ := exists_closedBall_strictSaddle_cone_repulsion_and_slice_eq hf hs
  refine ⟨r, hr_pos, fun i₀ hi₀ x₁ hx₁ x₂ hx₂ hcoords ↦ ?_⟩
  have heq := hslice i₀ hi₀ (fun t ↦ φ t x₁) (fun t ↦ φ t x₂)
    (fun t _ ↦ (hφ.isIntegralCurve x₁ t).hasDerivWithinAt)
    (fun t _ ↦ (hφ.isIntegralCurve x₂ t).hasDerivWithinAt)
    hx₁.2 hx₂.2 (by simpa only [Flow.map_zero_apply] using hcoords)
  simpa only [Flow.map_zero_apply] using heq

end ConeRepulsion

/-! ### 3. Global Strict-Saddle Gradient-Flow Measure-Zero Avoidance Theorem -/

section MeasureZeroAvoidance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Any forward-confined set whose fibers along a single orthonormal-basis coordinate `i₀` are
subsingletons has additive Haar measure zero for every additive Haar measure `μ` on `E`. -/
theorem measure_forwardConfinedSet_eq_zero_of_slice_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (i₀ : ι) (φ : Flow ℝ E) (x : E) (r : ℝ)
    (hslice : ∀ x₁ ∈ forwardConfinedSet φ x r, ∀ x₂ ∈ forwardConfinedSet φ x r,
      (∀ j ≠ i₀, b.repr x₁ j = b.repr x₂ j) → x₁ = x₂)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (forwardConfinedSet φ x r) = 0 := by
  let W := forwardConfinedSet φ x r
  have hW_meas : MeasurableSet Wᶜ := (measurableSet_forwardConfinedSet φ x r).compl
  let L : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E (b i₀)
  have hae : ∀ᵐ y ∂μ, y ∈ Wᶜ := by
    refine MeasureTheory.ae_mem_of_ae_add_linearMap_mem L (volume : Measure ℝ) μ hW_meas
      fun y ↦ ?_
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ (y + L t ∈ Wᶜ)}.Subsingleton := by
      intro t₁ ht₁ t₂ ht₂
      simp only [mem_ofPred_eq, mem_compl_iff, not_not, L, LinearMap.toSpanSingleton_apply]
        at ht₁ ht₂
      have heq : y + t₁ • b i₀ = y + t₂ • b i₀ := by
        refine hslice _ ht₁ _ ht₂ fun j hj ↦ ?_
        have hbj : b.repr (b i₀) j = 0 := by
          rw [b.repr_apply_apply, b.orthonormal.2 hj]
        simp [hbj]
      have hsmul : (t₁ - t₂) • b i₀ = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel heq
      exact sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right (b.orthonormal.ne_zero i₀))
    exact hsub.measure_zero volume
  rw [ae_iff] at hae
  have hset : {a : E | a ∉ Wᶜ} = forwardConfinedSet φ x r := by
    ext a
    simp [W]
  rwa [hset] at hae

/-- **Global Strict-Saddle Gradient-Flow Measure-Zero Avoidance Theorem (Additive Haar Measure).**
Let `f : E → ℝ` be globally $C^2$ with globally `K`-Lipschitz gradient on a finite-dimensional real
Hilbert space `E`. For any strict saddle point `x` of `f` (allowing arbitrary zero eigenvalues in
the Hessian) and any additive Haar measure `μ` on `E`, the global stable set of `x` under
`TauCeti.negativeGradientFlow f hfK` has `μ`-measure zero. -/
theorem measure_stableSet_negativeGradientFlow_eq_zero {f : E → ℝ} {K : ℝ≥0}
    (hfs : ContDiff ℝ 2 f) (hfK : LipschitzWith K (∇ f)) {x : E} (hs : IsStrictSaddlePt f x)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (Flow.stableSet (TauCeti.negativeGradientFlow f hfK) x) = 0 := by
  let φ := TauCeti.negativeGradientFlow f hfK
  obtain ⟨r, hr_pos, hslice⟩ := exists_closedBall_strictSaddle_slice_eq
    (TauCeti.isNegativeGradient_negativeGradientFlow f hfK) hfs.contDiffAt hs
  obtain ⟨i₀, hi₀⟩ := (isStrictSaddlePt_iff_exists_eigenvalue_neg hfs.contDiffAt).1 hs |>.2
  have hW_zero : μ (forwardConfinedSet φ x r) = 0 :=
    measure_forwardConfinedSet_eq_zero_of_slice_eq
      (hfs.contDiffAt.isSelfAdjoint_hessianOperator.isSymmetric.eigenvectorBasis rfl)
      i₀ φ x r (hslice i₀ hi₀) μ
  refine measure_mono_null (stableSet_subset_iUnion_image_forwardConfinedSet hr_pos) ?_
  refine measure_iUnion_null fun k ↦ ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (TauCeti.differentiable_negativeGradientFlow_apply f hfK hfs (-(k : ℝ))).differentiableOn
    hW_zero

/-- **Global Strict-Saddle Gradient-Flow Measure-Zero Avoidance Theorem (`volume`).**
For a globally $C^2$ function `f : E → ℝ` with globally `K`-Lipschitz gradient on a
finite-dimensional real Hilbert space `E`, the global stable set of any strict saddle point `x`
under `TauCeti.negativeGradientFlow f hfK` has canonical `volume` zero. -/
theorem volume_stableSet_negativeGradientFlow_eq_zero {f : E → ℝ} {K : ℝ≥0}
    (hfs : ContDiff ℝ 2 f) (hfK : LipschitzWith K (∇ f)) {x : E} (hs : IsStrictSaddlePt f x) :
    volume (Flow.stableSet (TauCeti.negativeGradientFlow f hfK) x) = 0 :=
  measure_stableSet_negativeGradientFlow_eq_zero hfs hfK hs volume

/-- On any complete real Hilbert space, when `∇ f` is globally Lipschitz, the set of initial points
admitting a global negative-gradient solution curve `γ' = -∇ f ∘ γ` converging to `x` as `t → +∞`
coincides with `Flow.stableSet (TauCeti.negativeGradientFlow f hfK) x`. -/
theorem setOf_tendsto_neg_gradient_eq_stableSet {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : F → ℝ} {K : ℝ≥0}
    (hfK : LipschitzWith K (∇ f)) (x : F) :
    {x₀ : F | ∃ γ : ℝ → F, (∀ t, HasDerivAt γ (-∇ f (γ t)) t) ∧ γ 0 = x₀ ∧
      Tendsto γ atTop (𝓝 x)} =
      Flow.stableSet (TauCeti.negativeGradientFlow f hfK) x := by
  ext x₀
  simp only [mem_ofPred_eq, Flow.mem_stableSet]
  constructor
  · rintro ⟨γ, hγ, rfl, htend⟩
    have heq : γ = fun t ↦ TauCeti.negativeGradientFlow f hfK t (γ 0) :=
      funext fun t ↦ TauCeti.eq_negativeGradientFlow f hfK hγ t
    rwa [heq] at htend
  · intro htend
    exact ⟨fun t ↦ TauCeti.negativeGradientFlow f hfK t x₀,
      (TauCeti.isNegativeGradient_negativeGradientFlow f hfK).isIntegralCurve x₀,
      Flow.map_zero_apply _ x₀, htend⟩

/-- The set of initial conditions `x₀ : E` from which a global negative-gradient trajectory
`γ' = -∇ f ∘ γ` converges to a strict saddle point `x` has `volume` zero. -/
theorem volume_setOf_tendsto_neg_gradient_eq_zero {f : E → ℝ} {K : ℝ≥0}
    (hfs : ContDiff ℝ 2 f) (hfK : LipschitzWith K (∇ f)) {x : E} (hs : IsStrictSaddlePt f x) :
    volume {x₀ : E | ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (-∇ f (γ t)) t) ∧ γ 0 = x₀ ∧
      Tendsto γ atTop (𝓝 x)} = 0 := by
  rw [setOf_tendsto_neg_gradient_eq_stableSet hfK x]
  exact volume_stableSet_negativeGradientFlow_eq_zero hfs hfK hs

/-- For any countable set `S` of strict saddle points of a globally $C^2$ function `f` with
globally Lipschitz gradient, the union of their stable sets has measure zero with respect to any
additive Haar measure `μ`. -/
theorem measure_iUnion_stableSet_strictSaddle_eq_zero {f : E → ℝ} {K : ℝ≥0}
    (hfs : ContDiff ℝ 2 f) (hfK : LipschitzWith K (∇ f)) {S : Set E} (hS : S.Countable)
    (hs : ∀ x ∈ S, IsStrictSaddlePt f x) (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (⋃ x ∈ S, Flow.stableSet (TauCeti.negativeGradientFlow f hfK) x) = 0 :=
  (measure_biUnion_null_iff hS).2 fun x hx ↦
    measure_stableSet_negativeGradientFlow_eq_zero hfs hfK (hs x hx) μ

/-- For any countable set `S` of strict saddle points of a globally $C^2$ function `f` with
globally Lipschitz gradient, the union of their stable sets has `volume` zero. -/
theorem volume_iUnion_stableSet_strictSaddle_eq_zero {f : E → ℝ} {K : ℝ≥0}
    (hfs : ContDiff ℝ 2 f) (hfK : LipschitzWith K (∇ f)) {S : Set E} (hS : S.Countable)
    (hs : ∀ x ∈ S, IsStrictSaddlePt f x) :
    volume (⋃ x ∈ S, Flow.stableSet (TauCeti.negativeGradientFlow f hfK) x) = 0 :=
  measure_iUnion_stableSet_strictSaddle_eq_zero hfs hfK hS hs volume

end MeasureZeroAvoidance

/-! ### 4. Positive Degenerate-Center and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma inner_single_zero_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ = x 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma contDiff_neg_half_coord0_sq :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) =
      fun x ↦ -(L x) ^ 2 / 2 := by
    ext x
    simp [L, inner_single_zero_fin2]
  rw [heq]
  exact ((L.contDiff.pow 2).neg).div_const 2

private lemma gradient_neg_half_coord0_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) ^ 2 / 2) x =
      (-x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  have hgL : HasGradientAt L e₀ x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine L.hasFDerivAt.congr_fderiv ?_
    ext v
    simp [L]
  have hd : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / 2) (-L x) (L x) := by
    convert (((hasDerivAt_pow 2 (L x)).neg).div_const 2) using 1
    ring
  have hcomp : ((fun r : ℝ ↦ -r ^ 2 / 2) ∘ L) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) ^ 2 / 2 := by
    ext y
    simp [L, e₀, inner_single_zero_fin2]
  have hgrad := hd.comp_hasGradientAt hgL
  rw [hcomp] at hgrad
  simpa [L, e₀, inner_single_zero_fin2] using hgrad.gradient

private lemma lipschitzWith_gradient_neg_half_coord0_sq :
    LipschitzWith 1 (∇ fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) ^ 2 / 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, gradient_neg_half_coord0_sq,
    gradient_neg_half_coord0_sq]
  have hsub : (-x 0) • e₀ - (-y 0) • e₀ = (-(x 0 - y 0)) • e₀ := by
    rw [← sub_smul]
    congr 1
    ring
  rw [hsub, norm_smul, he0, mul_one, norm_neg]
  simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0

private lemma hessianOperator_neg_half_coord0_sq_zero (v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) ^ 2 / 2) 0 v =
      (-v 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -((innerSL ℝ e₀).smulRight e₀)
  have hgrad : (∇ fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) ^ 2 / 2) = ⇑A := by
    ext x
    rw [gradient_neg_half_coord0_sq]
    simp [A, e₀, inner_single_zero_fin2, neg_smul]
  rw [← TauCeti.fderiv_gradient, hgrad, A.fderiv]
  simp [A, e₀, inner_single_zero_fin2, neg_smul]

/-- **Positive degenerate-center strict-saddle witness on `EuclideanSpace ℝ (Fin 2)`.**
The planar function `f(x) = -(x 0) ^ 2 / 2` is globally $C^2$ with `1`-Lipschitz gradient, has a
nonzero Hessian kernel vector `e₁ = EuclideanSpace.single 1 1` at `0` (so `0` is *not* a Morse
nondegenerate critical point), yet satisfies `IsStrictSaddlePt f 0`, has global stable set at `0`
of `volume` zero, and has center-stable convergence locus `{x | x 0 = 0}` (a 1D line in `ℝ²`) also
of `volume` zero. -/
private theorem strictSaddle_degenerateCenter_witness :
    ∃ (hf : LipschitzWith 1 (∇ fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2)),
      ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) ∧
      TauCeti.hessianOperator (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) 0
        (EuclideanSpace.single 1 1) = 0 ∧
      ¬ TauCeti.IsNondegenerateCriticalPoint
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) 0 ∧
      IsStrictSaddlePt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) 0 ∧
      volume (Flow.stableSet
        (TauCeti.negativeGradientFlow
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) hf) 0) = 0 ∧
      {x : EuclideanSpace ℝ (Fin 2) | ∃ p, x ∈ Flow.stableSet
        (TauCeti.negativeGradientFlow
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0) ^ 2 / 2) hf) p} = {x | x 0 = 0} ∧
      volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0) ^ 2 / 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hfK : LipschitzWith 1 (∇ f) := lipschitzWith_gradient_neg_half_coord0_sq
  have hfs : ContDiff ℝ 2 f := contDiff_neg_half_coord0_sq
  have hHe1 : TauCeti.hessianOperator f 0 e₁ = 0 := by
    rw [hessianOperator_neg_half_coord0_sq_zero]
    have he10 : e₁ 0 = 0 := by simp [e₁]
    simp [he10]
  have hnot_morse : ¬ TauCeti.IsNondegenerateCriticalPoint f 0 := by
    rw [TauCeti.isNondegenerateCriticalPoint_iff_gradient]
    rintro ⟨_, _, hinv⟩
    have he1_ne : e₁ ≠ 0 := by
      intro h0
      have h1 : e₁ 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun z ↦ z 1) h0
      simp [e₁] at h1
    exact he1_ne (hinv.injective (by rw [hHe1, map_zero]))
  have hsaddle : IsStrictSaddlePt f 0 := by
    refine ⟨by simp [f, gradient_neg_half_coord0_sq], e₀, ?_⟩
    rw [hessianOperator_neg_half_coord0_sq_zero]
    have he00 : e₀ 0 = 1 := by simp [e₀]
    rw [he00, neg_one_smul, inner_neg_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖e₀‖ = 1 := by simp [e₀]
    rw [hnorm]
    norm_num
  have hflow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      TauCeti.negativeGradientFlow f hfK t x =
        (Real.exp t * x 0) • e₀ + x 1 • e₁ := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ (Real.exp τ * x 0) • e₀ + x 1 • e₁
    have hγ0 : γ 0 = x := by
      ext i
      fin_cases i <;> simp [γ, e₀, e₁]
    have hγ_deriv : ∀ τ, HasDerivAt γ (-∇ f (γ τ)) τ := by
      intro τ
      have hd1 : HasDerivAt (fun s ↦ Real.exp s * x 0) (Real.exp τ * x 0) τ :=
        (Real.hasDerivAt_exp τ).mul_const (x 0)
      have hd : HasDerivAt γ ((Real.exp τ * x 0) • e₀) τ := by
        simpa only [add_zero] using (hd1.smul_const e₀).fun_add (hasDerivAt_const τ (x 1 • e₁))
      have hvel : -∇ f (γ τ) = (Real.exp τ * x 0) • e₀ := by
        rw [gradient_neg_half_coord0_sq]
        have hγτ0 : (γ τ) 0 = Real.exp τ * x 0 := by simp [γ, e₀, e₁]
        rw [hγτ0, neg_smul, neg_neg]
      rwa [hvel]
    have heq := TauCeti.eq_negativeGradientFlow f hfK hγ_deriv t
    rw [hγ0] at heq
    exact heq.symm
  have hconv : {x : EuclideanSpace ℝ (Fin 2) | ∃ p, x ∈ Flow.stableSet
      (TauCeti.negativeGradientFlow f hfK) p} = {x | x 0 = 0} := by
    ext x
    simp only [mem_ofPred_eq, Flow.mem_stableSet]
    constructor
    · rintro ⟨p, hp⟩
      by_contra hx0
      have hcoord0 : Tendsto (fun t ↦ (TauCeti.negativeGradientFlow f hfK t x) 0) atTop
          (𝓝 (p 0)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto p).comp hp
      have hcoord0_eq : (fun t ↦ (TauCeti.negativeGradientFlow f hfK t x) 0) =
          fun t ↦ Real.exp t * x 0 := by
        ext t
        simp [hflow t x, e₀, e₁]
      rw [hcoord0_eq] at hcoord0
      have hexp : Tendsto (fun t ↦ (Real.exp t * x 0) * (x 0)⁻¹) atTop (𝓝 (p 0 * (x 0)⁻¹)) :=
        hcoord0.mul_const (x 0)⁻¹
      have hexp_eq : (fun t : ℝ ↦ (Real.exp t * x 0) * (x 0)⁻¹) = Real.exp := by
        ext t
        exact mul_inv_cancel_right₀ hx0 (Real.exp t)
      rw [hexp_eq] at hexp
      exact not_tendsto_atTop_of_tendsto_nhds hexp Real.tendsto_exp_atTop
    · intro hx0
      refine ⟨x 1 • e₁, ?_⟩
      have hconst : (fun t ↦ TauCeti.negativeGradientFlow f hfK t x) = fun _ ↦ x 1 • e₁ := by
        ext t
        simp [hflow t x, hx0]
      rw [hconst]
      exact tendsto_const_nhds
  have hline_zero : volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 0 := by
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      LinearMap.ker (innerSL ℝ e₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    have hset : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} =
        (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp [K, e₀, inner_single_zero_fin2]
    have hne_top : K ≠ ⊤ := by
      intro htop
      have hmem : e₀ ∈ K := htop ▸ Submodule.mem_top
      have h1 : ⟪e₀, e₀⟫_ℝ = 0 := LinearMap.mem_ker.1 hmem
      have hnorm : ‖e₀‖ = 1 := by simp [e₀]
      rw [real_inner_self_eq_norm_sq, hnorm] at h1
      norm_num at h1
    rw [hset]
    exact Measure.addHaar_submodule volume K hne_top
  exact ⟨hfK, hfs, hHe1, hnot_morse, hsaddle,
    volume_stableSet_negativeGradientFlow_eq_zero hfs hfK hsaddle, hconv, hline_zero⟩

/-- **Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`.**
The strongly convex quadratic `f(x) = ‖x‖ ^ 2 / 2` is globally $C^2$ with `1`-Lipschitz gradient
and satisfies `∇ f 0 = 0`, but fails `IsStrictSaddlePt f 0`; its global stable set at `0` is all
of `Set.univ`, which has nonzero `volume`. Thus the negative-curvature hypothesis in
`PaperLib.Optimization.volume_stableSet_negativeGradientFlow_eq_zero` cannot be dropped. -/
private theorem not_isStrictSaddlePt_half_norm_sq_sharpness_witness :
    ∃ (hf : LipschitzWith 1 (∇ fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2)),
      ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) ∧
      ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) 0 = 0 ∧
      ¬ IsStrictSaddlePt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) 0 ∧
      Flow.stableSet
        (TauCeti.negativeGradientFlow
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) hf) 0 = Set.univ ∧
      volume (Flow.stableSet
        (TauCeti.negativeGradientFlow
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) hf) 0) ≠ 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hgrad_eq : ∇ f = id := by
    ext x
    have hf_eq : f = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
      ext y
      dsimp only [f]
      ring
    rw [hf_eq, TauCeti.gradient_mul_norm_sq_add 1 0 x, one_smul, id_eq]
  have hfK : LipschitzWith 1 (∇ f) := by
    rw [hgrad_eq]
    exact LipschitzWith.id
  have hfs : ContDiff ℝ 2 f := (contDiff_norm_sq ℝ).div_const 2
  have hgrad0 : ∇ f 0 = 0 := by simp [hgrad_eq]
  have hnot_saddle : ¬ IsStrictSaddlePt f 0 := by
    rintro ⟨_, v, hv⟩
    have hH : TauCeti.hessianOperator f 0 = ContinuousLinearMap.id ℝ _ := by
      rw [← TauCeti.fderiv_gradient, hgrad_eq, fderiv_id]
    rw [hH, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hv
    linarith [sq_nonneg ‖v‖]
  have hstable : Flow.stableSet (TauCeti.negativeGradientFlow f hfK) 0 = Set.univ := by
    ext x
    simp only [Flow.mem_stableSet, mem_univ, iff_true]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • x
    have hγ_deriv : ∀ t, HasDerivAt γ (-∇ f (γ t)) t := by
      intro t
      have hd : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
      simpa [γ, hgrad_eq, neg_smul] using hd.smul_const x
    have hflow : (fun t ↦ TauCeti.negativeGradientFlow f hfK t x) = γ := by
      ext t
      have heq := TauCeti.eq_negativeGradientFlow f hfK hγ_deriv t
      have hγ0 : γ 0 = x := by simp [γ]
      rw [hγ0] at heq
      rw [← heq]
    rw [hflow]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using hexp.smul_const x
  have hvol_ne : volume (Flow.stableSet (TauCeti.negativeGradientFlow f hfK) 0) ≠ 0 := by
    rw [hstable]
    have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Metric.measure_ball_pos volume 0 one_pos
    exact ((hpos.trans_le (measure_mono (subset_univ _))).ne')
  exact ⟨hfK, hfs, hgrad0, hnot_saddle, hstable, hvol_ne⟩

end Witnesses

end PaperLib.Optimization
