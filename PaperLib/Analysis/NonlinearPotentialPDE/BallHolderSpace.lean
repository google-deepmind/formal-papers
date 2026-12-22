/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.HalfSpaceReflection
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Hölder Spaces and Boundary Geometry on the Unit Ball

This module constructs the Banach spaces `BallC2HolderSpace α n` and `BallC2ZeroHolderSpace α n`
of `C^{2,α}(\overline{B₁})` functions on the closed unit ball `closedBall (0 : ℝ^{n+1}) 1`,
together with interpolation inequalities, Arzelà–Ascoli compactness, and smooth boundary-flattening
diffeomorphisms at any boundary point `p ∈ sphere 0 1`.

## Main declarations

* `TauCeti.PDE.projClosedBall`: 1-Lipschitz radial projection onto `closedBall (0 : ℝ^{n+1}) 1`.
* `TauCeti.PDE.BallC2HolderSpace`: Banach space of `C^{2,α}` functions on `closedBall 0 1`.
* `TauCeti.PDE.BallC2ZeroHolderSpace`: closed Banach subspace vanishing on `sphere 0 1`.
* `TauCeti.PDE.BallC2HolderSpace.norm_secondFDeriv_le_interp` and
  `TauCeti.PDE.BallC2HolderSpace.norm_fderiv_le_interp`: boundary-compatible interpolation bounds.
* `TauCeti.PDE.BallC2HolderSpace.exists_subseq_tendsto_of_norm_le`: Arzelà–Ascoli compactness.
* `TauCeti.PDE.rotateToNegE0`, `TauCeti.PDE.ballFlatten`, `TauCeti.PDE.ballUnflatten`:
  Householder rotation and smooth local boundary-flattening diffeomorphism of `B₁`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Section 1: Radial Projection onto the Closed Unit Ball -/

section RadialProjection

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- Ambient radial projection onto `closedBall (0 : E) 1`, defined as `x / max 1 ‖x‖`. -/
@[expose] def projClosedBallVal (x : E) : E :=
  (max 1 ‖x‖)⁻¹ • x

/-- Radial projection from `E` into the subtype `closedBall (0 : E) 1`. -/
@[expose] def projClosedBall (x : E) : closedBall (0 : E) 1 :=
  ⟨projClosedBallVal x, by
    rw [mem_closedBall, dist_zero_right, projClosedBallVal, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 (le_trans zero_le_one (le_max_left _ _)))]
    have hm : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [inv_mul_le_iff₀ hm, mul_one]
    exact le_max_right _ _⟩

theorem projClosedBallVal_of_mem {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    projClosedBallVal x = x := by
  have hx1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
  simp [projClosedBallVal, max_eq_left hx1]

@[simp] theorem projClosedBall_coe (x : closedBall (0 : E) 1) :
    projClosedBall (x : E) = x :=
  Subtype.ext (projClosedBallVal_of_mem x.property)

theorem projClosedBallVal_lipschitz : LipschitzWith 1 (projClosedBallVal (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set α : ℝ := (max 1 ‖x‖)⁻¹
  set β : ℝ := (max 1 ‖y‖)⁻¹
  have hα0 : 0 < α := inv_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hβ0 : 0 < β := inv_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hβ1 : β ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  have hαx : α * ‖x‖ = min ‖x‖ 1 := by
    by_cases hx : ‖x‖ ≤ 1
    · simp [α, max_eq_left hx, min_eq_left hx]
    · have hx' : 1 < ‖x‖ := not_le.1 hx
      have hxp : 0 < ‖x‖ := zero_lt_one.trans hx'
      simp [α, max_eq_right hx'.le, min_eq_right hx'.le, inv_mul_cancel₀ hxp.ne']
  have hβy : β * ‖y‖ = min ‖y‖ 1 := by
    by_cases hy : ‖y‖ ≤ 1
    · simp [β, max_eq_left hy, min_eq_left hy]
    · have hy' : 1 < ‖y‖ := not_le.1 hy
      have hyp : 0 < ‖y‖ := zero_lt_one.trans hy'
      simp [β, max_eq_right hy'.le, min_eq_right hy'.le, inv_mul_cancel₀ hyp.ne']
  have hmin_le : (α * ‖x‖ - β * ‖y‖) ^ 2 ≤ (‖x‖ - ‖y‖) ^ 2 := by
    rw [hαx, hβy]
    have habs : |min ‖x‖ 1 - min ‖y‖ 1| ≤ |‖x‖ - ‖y‖| := by
      rcases le_total ‖x‖ 1 with hx | hx <;> rcases le_total ‖y‖ 1 with hy | hy
      · simp [min_eq_left hx, min_eq_left hy]
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · simp [min_eq_right hx, min_eq_right hy]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hinner : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm x y)
  have h1αβ : 0 ≤ 1 - α * β := by nlinarith
  have hsq : ‖α • x - β • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hα0.le, Real.norm_of_nonneg hβ0.le,
      real_inner_smul_left, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hinner h1αβ]
  change ‖α • x - β • y‖ ≤ ‖x - y‖
  nlinarith [norm_nonneg (α • x - β • y), norm_nonneg (x - y)]

theorem projClosedBall_lipschitz : LipschitzWith 1 (projClosedBall (n := n)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Subtype.dist_eq, projClosedBall] using projClosedBallVal_lipschitz.dist_le_mul x y

theorem continuous_projClosedBall : Continuous (projClosedBall (n := n)) :=
  projClosedBall_lipschitz.continuous

theorem hasFDerivAt_comp_projClosedBall_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : closedBall (0 : E) 1 → F} {g : E → F}
    (hfg : ∀ x (hx : x ∈ ball (0 : E) 1), f ⟨x, ball_subset_closedBall hx⟩ = g x)
    {x : E} (hx : x ∈ ball (0 : E) 1) {L : E →L[ℝ] F} :
    HasFDerivAt (fun y => f (projClosedBall y)) L x ↔ HasFDerivAt g L x := by
  have heq : (fun y => f (projClosedBall y)) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hpy : projClosedBall y = ⟨y, ball_subset_closedBall hy⟩ :=
      Subtype.ext (projClosedBallVal_of_mem (ball_subset_closedBall hy))
    rw [hpy]
    exact hfg y hy
  exact heq.hasFDerivAt_iff

/-- The Fréchet derivative graph on `ball (0 : E) 1` for bounded continuous fields on
`closedBall (0 : E) 1` is closed under uniform convergence. -/
theorem isClosed_setOf_hasFDerivAt_ball {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsClosed {J : (closedBall (0 : E) 1 →ᵇ Y) × (closedBall (0 : E) 1 →ᵇ (E →L[ℝ] Y)) |
      ∀ x (hx : x ∈ ball (0 : E) 1),
        HasFDerivAt (fun y => J.1 (projClosedBall y))
          (J.2 ⟨x, ball_subset_closedBall hx⟩) x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro J j hJ hjlim x hx
  have hf_unif : TendstoUniformlyOn (fun m y => (J m).1 (projClosedBall y))
      (fun y => j.1 (projClosedBall y)) atTop (ball (0 : E) 1) :=
    ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_fst.tendsto j).comp hjlim)).comp projClosedBall).tendstoUniformlyOn
  have hd_unif : TendstoUniformlyOn (fun m y => (J m).2 (projClosedBall y))
      (fun y => j.2 (projClosedBall y)) atTop (ball (0 : E) 1) :=
    ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      ((continuous_snd.tendsto j).comp hjlim)).comp projClosedBall).tendstoUniformlyOn
  have hder := hasFDerivAt_of_tendstoUniformlyOn (s := ball (0 : E) 1) isOpen_ball hd_unif
    (fun m y hy => by
      have hpy : projClosedBall y = ⟨y, ball_subset_closedBall hy⟩ :=
        Subtype.ext (projClosedBallVal_of_mem (ball_subset_closedBall hy))
      rw [hpy]
      exact hJ m y hy)
    (fun y hy => hf_unif.tendsto_at hy) hx
  have hpx : projClosedBall x = ⟨x, ball_subset_closedBall hx⟩ :=
    Subtype.ext (projClosedBallVal_of_mem (ball_subset_closedBall hx))
  rwa [hpx] at hder

end RadialProjection

/-! ### Section 2: The Banach Space `BallC2HolderSpace` -/

section BallC2Space

/-- The ambient second-order jet space on `closedBall 0 1`. -/
abbrev BallC2Jet (α : ℝ≥0) (n : ℕ) :=
  (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →ᵇ ℝ) ×
  ((closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →ᵇ
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) ×
    HolderSpace α (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))

/-- The Banach space `C^{2,α}(\overline{B₁})` on the closed unit ball `closedBall (0 : E) 1`,
represented by the closed jet `(u, Du, D²u)` whose Fréchet derivative relations hold on
`ball (0 : E) 1`. Its inherited product norm is
`max ‖u‖_∞ (max ‖Du‖_∞ (‖D²u‖_∞ + [D²u]_α))`. -/
@[expose] def BallC2HolderSpace (α : ℝ≥0) (n : ℕ) : Type _ :=
  let graph : Submodule ℝ (BallC2Jet α n) :=
    { carrier := {J |
        (∀ x (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
          HasFDerivAt (fun y => J.1 (projClosedBall y))
            (J.2.1 ⟨x, ball_subset_closedBall hx⟩) x) ∧
        (∀ x (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
          HasFDerivAt (fun y => J.2.1 (projClosedBall y))
            (J.2.2 ⟨x, ball_subset_closedBall hx⟩) x)}
      zero_mem' := ⟨fun x _ => hasFDerivAt_const (0 : ℝ) x,
        fun x _ => hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) x⟩
      add_mem' := fun {_f _g} hf hg =>
        ⟨fun x hx => (hf.1 x hx).fun_add (hg.1 x hx),
         fun x hx => (hf.2 x hx).fun_add (hg.2 x hx)⟩
      smul_mem' := fun c {_f} hf =>
        ⟨fun x hx => (hf.1 x hx).const_smul c,
         fun x hx => (hf.2 x hx).const_smul c⟩ }
  graph

namespace BallC2HolderSpace

variable {α : ℝ≥0} {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

instance instNormedAddCommGroup : NormedAddCommGroup (BallC2HolderSpace α n) := by
  unfold BallC2HolderSpace; infer_instance

instance instNormedSpace : NormedSpace ℝ (BallC2HolderSpace α n) := by
  unfold BallC2HolderSpace; infer_instance

/-- The underlying bounded continuous function on `closedBall (0 : E) 1`. -/
@[expose] def toBCF (u : BallC2HolderSpace α n) : closedBall (0 : E) 1 →ᵇ ℝ := u.val.1

/-- The first-derivative field on `closedBall (0 : E) 1`. -/
@[expose] def fderivBCF (u : BallC2HolderSpace α n) : closedBall (0 : E) 1 →ᵇ (E →L[ℝ] ℝ) :=
    u.val.2.1

/-- The `α`-Hölder second-derivative field on `closedBall (0 : E) 1`. -/
@[expose] def secondFDeriv (u : BallC2HolderSpace α n) :
    HolderSpace α (closedBall (0 : E) 1) (E →L[ℝ] E →L[ℝ] ℝ) := u.val.2.2

/-- Radial extension of `u` to the ambient space `E`. -/
@[expose] def extend (u : BallC2HolderSpace α n) (x : E) : ℝ := u.toBCF (projClosedBall x)

/-- Radial extension of `Du` to the ambient space `E`. -/
@[expose] def extendFDeriv (u : BallC2HolderSpace α n) (x : E) : E →L[ℝ] ℝ :=
  u.fderivBCF (projClosedBall x)

/-- Radial extension of `D²u` to the ambient space `E`. -/
@[expose] def extendSecondFDeriv (u : BallC2HolderSpace α n) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  u.secondFDeriv (projClosedBall x)

theorem extend_eq (u : BallC2HolderSpace α n) (x : E) :
    u.extend x = u.toBCF (projClosedBall x) := rfl

theorem extendFDeriv_eq (u : BallC2HolderSpace α n) (x : E) :
    u.extendFDeriv x = u.fderivBCF (projClosedBall x) := rfl

theorem extendSecondFDeriv_eq (u : BallC2HolderSpace α n) (x : E) :
    u.extendSecondFDeriv x = u.secondFDeriv (projClosedBall x) := rfl

instance instCoeFun : CoeFun (BallC2HolderSpace α n) fun _ => closedBall (0 : E) 1 → ℝ :=
  ⟨fun u => u.toBCF⟩

@[simp] theorem extend_of_mem (u : BallC2HolderSpace α n) {x : E}
    (hx : x ∈ closedBall (0 : E) 1) : u.extend x = u ⟨x, hx⟩ := by
  simp only [extend]
  congr 1
  exact Subtype.ext (projClosedBallVal_of_mem hx)

@[simp] theorem extendFDeriv_of_mem (u : BallC2HolderSpace α n) {x : E}
    (hx : x ∈ closedBall (0 : E) 1) : u.extendFDeriv x = u.fderivBCF ⟨x, hx⟩ := by
  simp only [extendFDeriv]
  congr 1
  exact Subtype.ext (projClosedBallVal_of_mem hx)

@[simp] theorem extendSecondFDeriv_of_mem (u : BallC2HolderSpace α n) {x : E}
    (hx : x ∈ closedBall (0 : E) 1) :
    u.extendSecondFDeriv x = u.secondFDeriv ⟨x, hx⟩ := by
  simp only [extendSecondFDeriv]
  congr 1
  exact Subtype.ext (projClosedBallVal_of_mem hx)

theorem continuous_extend (u : BallC2HolderSpace α n) : Continuous u.extend :=
  u.toBCF.continuous.comp continuous_projClosedBall

theorem continuous_extendFDeriv (u : BallC2HolderSpace α n) : Continuous u.extendFDeriv :=
  u.fderivBCF.continuous.comp continuous_projClosedBall

theorem continuous_extendSecondFDeriv (u : BallC2HolderSpace α n) :
    Continuous u.extendSecondFDeriv :=
  u.secondFDeriv.continuous.comp continuous_projClosedBall

theorem hasFDerivAt_extend (u : BallC2HolderSpace α n) {x : E} (hx : x ∈ ball (0 : E) 1) :
    HasFDerivAt u.extend (u.fderivBCF ⟨x, ball_subset_closedBall hx⟩) x :=
  u.property.1 x hx

theorem hasFDerivAt_extendFDeriv (u : BallC2HolderSpace α n) {x : E} (hx : x ∈ ball (0 : E) 1) :
    HasFDerivAt u.extendFDeriv (u.secondFDeriv ⟨x, ball_subset_closedBall hx⟩) x :=
  u.property.2 x hx

theorem fderiv_extend_eq (u : BallC2HolderSpace α n) {x : E} (hx : x ∈ ball (0 : E) 1) :
    _root_.fderiv ℝ u.extend x = u.fderivBCF ⟨x, ball_subset_closedBall hx⟩ :=
  (u.hasFDerivAt_extend hx).fderiv

theorem fderiv_fderiv_extend_eq (u : BallC2HolderSpace α n) {x : E} (hx : x ∈ ball (0 : E) 1) :
    _root_.fderiv ℝ (_root_.fderiv ℝ u.extend) x =
      u.secondFDeriv ⟨x, ball_subset_closedBall hx⟩ := by
  have heq : _root_.fderiv ℝ u.extend =ᶠ[𝓝 x] u.extendFDeriv := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [u.fderiv_extend_eq hy, u.extendFDeriv_of_mem (ball_subset_closedBall hy)]
  rw [heq.fderiv_eq]
  exact (u.hasFDerivAt_extendFDeriv hx).fderiv

theorem contDiffOn_extend (u : BallC2HolderSpace α n) :
    ContDiffOn ℝ 2 u.extend (ball (0 : E) 1) := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨u.extendFDeriv, ⟨ball (0 : E) 1, isOpen_ball.mem_nhds hx, fun y hy => by
    rw [u.extendFDeriv_of_mem (ball_subset_closedBall hy)]
    exact u.hasFDerivAt_extend hy⟩, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨u.extendSecondFDeriv, ⟨ball (0 : E) 1, isOpen_ball.mem_nhds hx, fun y hy => by
    rw [u.extendSecondFDeriv_of_mem (ball_subset_closedBall hy)]
    exact u.hasFDerivAt_extendFDeriv hy⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  exact ⟨univ, univ_mem, u.continuous_extendSecondFDeriv.continuousOn⟩

private theorem dense_ball_subtype :
    Dense (Subtype.val ⁻¹' ball (0 : E) 1 : Set (closedBall (0 : E) 1)) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := 1 - min (1 / 2) (ε / 2)
  have ht0 : 0 ≤ t := by simp only [t]; linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
  have ht1 : t < 1 := by
    simp only [t]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]
  have hy1 : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.property
  have hty_ball : t • (y : E) ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0]
    nlinarith
  refine ⟨⟨t • (y : E), ball_subset_closedBall hty_ball⟩, hty_ball, ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, show (y : E) - t • (y : E) = (1 - t) • (y : E) by module,
    norm_smul, Real.norm_of_nonneg (by linarith)]
  have h1t : 1 - t ≤ ε / 2 := by simp only [t]; linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  nlinarith [norm_nonneg (y : E)]

theorem secondFDeriv_symm (u : BallC2HolderSpace α n) (x : closedBall (0 : E) 1) (v w : E) :
    u.secondFDeriv x v w = u.secondFDeriv x w v := by
  have hcl : IsClosed {y : closedBall (0 : E) 1 | u.secondFDeriv y v w = u.secondFDeriv y w v} :=
    isClosed_eq
      (((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).continuous.comp u.secondFDeriv.continuous)
      (((ContinuousLinearMap.apply ℝ ℝ v).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w)).continuous.comp u.secondFDeriv.continuous)
  have hsub : (Subtype.val ⁻¹' ball (0 : E) 1 : Set (closedBall (0 : E) 1)) ⊆
      {y | u.secondFDeriv y v w = u.secondFDeriv y w v} := fun y hy => by
    refine second_derivative_symmetric_of_eventually_of_real (f := u.extend)
      (f' := u.extendFDeriv) ?_ (u.hasFDerivAt_extendFDeriv hy) v w
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [u.extendFDeriv_of_mem (ball_subset_closedBall hz)]
    exact u.hasFDerivAt_extend hz
  exact hcl.closure_subset_iff.mpr hsub (dense_ball_subtype x)

theorem norm_eq_max (u : BallC2HolderSpace α n) :
    ‖u‖ = max ‖u.toBCF‖ (max ‖u.fderivBCF‖ ‖u.secondFDeriv‖) := by
  change ‖(u.val : BallC2Jet α n)‖ = _
  rw [Prod.norm_def, Prod.norm_def]
  rfl

theorem norm_toBCF_le (u : BallC2HolderSpace α n) : ‖u.toBCF‖ ≤ ‖u‖ := by
  rw [norm_eq_max]; exact le_max_left _ _

theorem norm_fderivBCF_le (u : BallC2HolderSpace α n) : ‖u.fderivBCF‖ ≤ ‖u‖ := by
  rw [norm_eq_max]; exact (le_max_left _ _).trans (le_max_right _ _)

theorem norm_secondFDeriv_le (u : BallC2HolderSpace α n) : ‖u.secondFDeriv‖ ≤ ‖u‖ := by
  rw [norm_eq_max]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- Extensionality: two `C^{2,α}(\overline{B₁})` elements with equal values on `closedBall 0 1`
are equal (since `ball 0 1` is dense in `closedBall 0 1`). -/
@[ext] theorem ext {u v : BallC2HolderSpace α n} (h : ∀ x, u x = v x) : u = v := by
  have h1 : u.toBCF = v.toBCF := by ext x; exact h x
  have h_ext : u.extend = v.extend := funext fun x => by simp [extend, h1]
  have h2 : u.fderivBCF = v.fderivBCF := by
    refine BoundedContinuousFunction.ext fun x => ?_
    have hcl := isClosed_eq u.fderivBCF.continuous v.fderivBCF.continuous
    refine hcl.closure_subset_iff.mpr (fun y hy => ?_) (dense_ball_subtype x)
    change u.fderivBCF y = v.fderivBCF y
    rw [← u.fderiv_extend_eq hy, ← v.fderiv_extend_eq hy, h_ext]
  have h3 : u.secondFDeriv = v.secondFDeriv := by
    refine HolderSpace.ext fun x => ?_
    have hcl := isClosed_eq u.secondFDeriv.continuous v.secondFDeriv.continuous
    refine hcl.closure_subset_iff.mpr (fun y hy => ?_) (dense_ball_subtype x)
    change u.secondFDeriv y = v.secondFDeriv y
    rw [← u.fderiv_fderiv_extend_eq hy, ← v.fderiv_fderiv_extend_eq hy, h_ext]
  exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

/-- Construct an element of `BallC2HolderSpace α n` from classical `C²` data on `closedBall 0 1`
whose second derivative is `α`-Hölder. -/
def mkOfData {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {D2u : E → E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ≥0}
    (hu_cont : ContinuousOn u (closedBall (0 : E) 1))
    (hDu_cont : ContinuousOn Du (closedBall (0 : E) 1))
    (hD2u_cont : ContinuousOn D2u (closedBall (0 : E) 1))
    (hD2u_hol : HolderOnWith K α D2u (closedBall (0 : E) 1))
    (hu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt u (Du x) x)
    (hDu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Du (D2u x) x) :
    BallC2HolderSpace α n := by
  let uB : closedBall (0 : E) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => u x, hu_cont.domRestrict⟩
  let DuB : closedBall (0 : E) 1 →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => Du x, hDu_cont.domRestrict⟩
  let D2uB : closedBall (0 : E) 1 →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => D2u x, hD2u_cont.domRestrict⟩
  let D2uH : HolderSpace α (closedBall (0 : E) 1) (E →L[ℝ] E →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction D2uB
      ⟨K, fun x y => hD2u_hol x.val x.property y.val y.property⟩
  refine ⟨(uB, DuB, D2uH), ?_, ?_⟩
  · intro x hx
    exact (hasFDerivAt_comp_projClosedBall_iff (f := uB) (g := u) (fun _ _ => rfl) hx).2
      (hu_diff x hx)
  · intro x hx
    have hD2_at : D2uH ⟨x, ball_subset_closedBall hx⟩ = D2u x :=
      HolderSpace.ofBoundedContinuousFunction_apply D2uB _ ⟨x, ball_subset_closedBall hx⟩
    rw [hD2_at]
    exact (hasFDerivAt_comp_projClosedBall_iff (f := DuB) (g := Du) (fun _ _ => rfl) hx).2
      (hDu_diff x hx)

@[simp] theorem mkOfData_apply {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {D2u : E → E →L[ℝ] E →L[ℝ] ℝ}
    {K : ℝ≥0} (hu_cont : ContinuousOn u (closedBall (0 : E) 1))
    (hDu_cont : ContinuousOn Du (closedBall (0 : E) 1))
    (hD2u_cont : ContinuousOn D2u (closedBall (0 : E) 1))
    (hD2u_hol : HolderOnWith K α D2u (closedBall (0 : E) 1))
    (hu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt u (Du x) x)
    (hDu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Du (D2u x) x)
    (x : closedBall (0 : E) 1) :
    mkOfData (α := α) (n := n) (K := K) hu_cont hDu_cont hD2u_cont hD2u_hol hu_diff hDu_diff x =
      u x := by
  rfl

@[simp] theorem mkOfData_fderivBCF {u : E → ℝ} {Du : E → E →L[ℝ] ℝ} {D2u : E → E →L[ℝ] E →L[ℝ] ℝ}
    {K : ℝ≥0} (hu_cont : ContinuousOn u (closedBall (0 : E) 1))
    (hDu_cont : ContinuousOn Du (closedBall (0 : E) 1))
    (hD2u_cont : ContinuousOn D2u (closedBall (0 : E) 1))
    (hD2u_hol : HolderOnWith K α D2u (closedBall (0 : E) 1))
    (hu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt u (Du x) x)
    (hDu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Du (D2u x) x)
    (x : closedBall (0 : E) 1) :
    (mkOfData (α := α) (n := n) (K := K) hu_cont hDu_cont hD2u_cont hD2u_hol hu_diff
      hDu_diff).fderivBCF x = Du x := by
  rfl

@[simp] theorem mkOfData_secondFDeriv {u : E → ℝ} {Du : E → E →L[ℝ] ℝ}
    {D2u : E → E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ≥0}
    (hu_cont : ContinuousOn u (closedBall (0 : E) 1))
    (hDu_cont : ContinuousOn Du (closedBall (0 : E) 1))
    (hD2u_cont : ContinuousOn D2u (closedBall (0 : E) 1))
    (hD2u_hol : HolderOnWith K α D2u (closedBall (0 : E) 1))
    (hu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt u (Du x) x)
    (hDu_diff : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Du (D2u x) x) (x : closedBall (0 : E) 1) :
    (mkOfData (α := α) (n := n) (K := K) hu_cont hDu_cont hD2u_cont hD2u_hol hu_diff
      hDu_diff).secondFDeriv x = D2u x := by
  exact HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Projection to `toBCF` as a continuous linear map. -/
def toBCFCLM : BallC2HolderSpace α n →L[ℝ] (closedBall (0 : E) 1 →ᵇ ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (by unfold BallC2HolderSpace; exact Submodule.subtypeL _)

/-- Projection to `fderivBCF` as a continuous linear map. -/
def fderivBCFCLM : BallC2HolderSpace α n →L[ℝ] (closedBall (0 : E) 1 →ᵇ (E →L[ℝ] ℝ)) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (by unfold BallC2HolderSpace; exact Submodule.subtypeL _)

/-- Projection to `secondFDeriv` as a continuous linear map. -/
def secondFDerivCLM :
    BallC2HolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (by unfold BallC2HolderSpace; exact Submodule.subtypeL _)

@[simp] theorem toBCFCLM_apply (u : BallC2HolderSpace α n) : toBCFCLM u = u.toBCF := by rfl

@[simp] theorem fderivBCFCLM_apply (u : BallC2HolderSpace α n) : fderivBCFCLM u = u.fderivBCF := by
  rfl

@[simp] theorem secondFDerivCLM_apply (u : BallC2HolderSpace α n) :
    secondFDerivCLM u = u.secondFDeriv := by rfl

@[simp] theorem zero_apply (x : closedBall (0 : E) 1) : (0 : BallC2HolderSpace α n) x = 0 := by rfl

@[simp] theorem add_apply (u v : BallC2HolderSpace α n) (x : closedBall (0 : E) 1) :
    (u + v) x = u x + v x := by rfl

@[simp] theorem sub_apply (u v : BallC2HolderSpace α n) (x : closedBall (0 : E) 1) :
    (u - v) x = u x - v x := by rfl

@[simp] theorem smul_apply (c : ℝ) (u : BallC2HolderSpace α n) (x : closedBall (0 : E) 1) :
    (c • u) x = c * u x := by rfl

private theorem isClosed_ballC2Graph :
    IsClosed {J : BallC2Jet α n |
      (∀ x (hx : x ∈ ball (0 : E) 1),
        HasFDerivAt (fun y => J.1 (projClosedBall y))
          (J.2.1 ⟨x, ball_subset_closedBall hx⟩) x) ∧
      (∀ x (hx : x ∈ ball (0 : E) 1),
        HasFDerivAt (fun y => J.2.1 (projClosedBall y))
          (J.2.2 ⟨x, ball_subset_closedBall hx⟩) x)} := by
  let p₁ : BallC2Jet α n →
      (closedBall (0 : E) 1 →ᵇ ℝ) × (closedBall (0 : E) 1 →ᵇ (E →L[ℝ] ℝ)) :=
    fun J => (J.1, J.2.1)
  let p₂ : BallC2Jet α n →
      (closedBall (0 : E) 1 →ᵇ (E →L[ℝ] ℝ)) ×
        (closedBall (0 : E) 1 →ᵇ (E →L[ℝ] E →L[ℝ] ℝ)) :=
    fun J => (J.2.1, HolderSpace.toBoundedContinuousFunctionCLM J.2.2)
  have hp₁ : Continuous p₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hp₂ : Continuous p₂ :=
    (continuous_fst.comp continuous_snd).prodMk
      (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp
        (continuous_snd.comp continuous_snd))
  have hcl := ((isClosed_setOf_hasFDerivAt_ball (n := n) (Y := ℝ)).preimage hp₁).inter
    ((isClosed_setOf_hasFDerivAt_ball (n := n) (Y := E →L[ℝ] ℝ)).preimage hp₂)
  convert hcl using 1
  ext J
  refine and_congr Iff.rfl (forall₂_congr fun x hx => ?_)
  change HasFDerivAt (fun y => J.2.1 (projClosedBall y))
      (J.2.2 ⟨x, ball_subset_closedBall hx⟩) x ↔
    HasFDerivAt (fun y => J.2.1 (projClosedBall y))
      ((HolderSpace.toBoundedContinuousFunctionCLM J.2.2) ⟨x, ball_subset_closedBall hx⟩) x
  rw [HolderSpace.toBoundedContinuousFunctionCLM_apply,
    HolderSpace.toBoundedContinuousFunction_apply]

instance instCompleteSpace : CompleteSpace (BallC2HolderSpace α n) := by
  unfold BallC2HolderSpace
  exact (isClosed_ballC2Graph (α := α) (n := n)).completeSpace_coe

end BallC2HolderSpace

end BallC2Space

/-! ### Section 3: The Zero-Boundary Banach Subspace `BallC2ZeroHolderSpace` -/

section BallC2ZeroSpace

/-- The closed Banach subspace of `BallC2HolderSpace α n` vanishing on `sphere 0 1`. -/
@[expose] def BallC2ZeroHolderSpace (α : ℝ≥0) (n : ℕ) : Type _ :=
  let sub : Submodule ℝ (BallC2HolderSpace α n) :=
    { carrier := {u |
        ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 → u x = 0}
      zero_mem' := fun x _ => BallC2HolderSpace.zero_apply x
      add_mem' := fun {u v} hu hv x hx => by
        rw [BallC2HolderSpace.add_apply, hu x hx, hv x hx, add_zero]
      smul_mem' := fun c {u} hu x hx => by
        rw [BallC2HolderSpace.smul_apply, hu x hx, mul_zero] }
  sub

namespace BallC2ZeroHolderSpace

variable {α : ℝ≥0} {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

instance instNormedAddCommGroup : NormedAddCommGroup (BallC2ZeroHolderSpace α n) := by
  unfold BallC2ZeroHolderSpace; infer_instance

instance instNormedSpace : NormedSpace ℝ (BallC2ZeroHolderSpace α n) := by
  unfold BallC2ZeroHolderSpace; infer_instance

/-- Forget the zero boundary condition. -/
@[expose] def toBallC2 (u : BallC2ZeroHolderSpace α n) : BallC2HolderSpace α n := u.val

/-- Isometric linear inclusion into `BallC2HolderSpace α n`. -/
def toBallC2CLM : BallC2ZeroHolderSpace α n →L[ℝ] BallC2HolderSpace α n := by
  unfold BallC2ZeroHolderSpace
  exact Submodule.subtypeL _

@[simp] theorem toBallC2CLM_apply (u : BallC2ZeroHolderSpace α n) :
    toBallC2CLM u = u.toBallC2 := by rfl

@[simp] theorem toBallC2_zero : (0 : BallC2ZeroHolderSpace α n).toBallC2 = 0 := by rfl

@[simp] theorem toBallC2_add (u v : BallC2ZeroHolderSpace α n) :
    (u + v).toBallC2 = u.toBallC2 + v.toBallC2 := by rfl

@[simp] theorem toBallC2_sub (u v : BallC2ZeroHolderSpace α n) :
    (u - v).toBallC2 = u.toBallC2 - v.toBallC2 := by rfl

@[simp] theorem toBallC2_smul (c : ℝ) (u : BallC2ZeroHolderSpace α n) :
    (c • u).toBallC2 = c • u.toBallC2 := by rfl

instance instCoeFun : CoeFun (BallC2ZeroHolderSpace α n) fun _ => closedBall (0 : E) 1 → ℝ :=
  ⟨fun u => u.toBallC2⟩

theorem zero_apply (x : closedBall (0 : E) 1) : (0 : BallC2ZeroHolderSpace α n) x = 0 := by
  rfl

theorem add_apply (u v : BallC2ZeroHolderSpace α n) (x : closedBall (0 : E) 1) :
    (u + v) x = u x + v x := by rfl

theorem sub_apply (u v : BallC2ZeroHolderSpace α n) (x : closedBall (0 : E) 1) :
    (u - v) x = u x - v x := by rfl

theorem smul_apply (c : ℝ) (u : BallC2ZeroHolderSpace α n) (x : closedBall (0 : E) 1) :
    (c • u) x = c * u x := by rfl

theorem norm_toBallC2 (u : BallC2ZeroHolderSpace α n) : ‖u.toBallC2‖ = ‖u‖ := by
  unfold BallC2ZeroHolderSpace at u ⊢
  exact Submodule.norm_coe u

theorem eq_zero_of_norm_eq_one (u : BallC2ZeroHolderSpace α n) (x : closedBall (0 : E) 1)
    (hx : ‖(x : E)‖ = 1) : u x = 0 := u.property x hx

@[ext] theorem ext {u v : BallC2ZeroHolderSpace α n} (h : ∀ x, u x = v x) : u = v := by
  unfold BallC2ZeroHolderSpace at u v ⊢
  exact Subtype.ext (BallC2HolderSpace.ext h)

private theorem isClosed_zeroBoundary :
    IsClosed {u : BallC2HolderSpace α n |
      ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → u x = 0} := by
  have hEq : {u : BallC2HolderSpace α n |
      ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → u x = 0} =
      ⋂ (x : {y : closedBall (0 : E) 1 // ‖(y : E)‖ = 1}),
        {u : BallC2HolderSpace α n | u x.val = 0} := by
    ext u
    simp [Set.mem_iInter]
  rw [hEq]
  refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
  have hev : Continuous fun f : closedBall (0 : E) 1 →ᵇ ℝ => f x.val :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
      simpa only [NNReal.coe_one, one_mul] using
        BoundedContinuousFunction.dist_coe_le_dist x.val).continuous
  exact hev.comp BallC2HolderSpace.toBCFCLM.continuous

instance instCompleteSpace : CompleteSpace (BallC2ZeroHolderSpace α n) := by
  unfold BallC2ZeroHolderSpace
  exact (isClosed_zeroBoundary (α := α) (n := n)).completeSpace_coe

end BallC2ZeroHolderSpace

end BallC2ZeroSpace

/-! ### Section 4: Boundary-Compatible Interpolation on the Unit Ball -/

section BallInterpolation

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Second-derivative interpolation on the closed unit ball.** For `u ∈ C^{2,α}(\overline{B₁})`
(`α ≤ 1`) and every scale `0 < ε ≤ 1 / 4`,
`‖D²u‖_{∞; \overline{B₁}} ≤ 2 ‖u‖_∞ / ε² + 6 [D²u]_α ε^α`. -/
theorem BallC2HolderSpace.norm_secondFDeriv_le_interp (u : BallC2HolderSpace α n) (hα1 : α ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ‖u.secondFDeriv.toBoundedContinuousFunction‖ ≤
      2 * ‖u.toBCF‖ / ε ^ 2 +
        6 * (nnHolderNorm α (u.secondFDeriv : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ) *
          ε ^ (α : ℝ) := by
  set H : ℝ≥0 := nnHolderNorm α (u.secondFDeriv : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ)
  have hH_on : HolderOnWith H α u.extendSecondFDeriv (ball (0 : E) 1) := by
    intro x hx y hy
    have hx' : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx
    have hy' : y ∈ closedBall (0 : E) 1 := ball_subset_closedBall hy
    rw [u.extendSecondFDeriv_of_mem hx', u.extendSecondFDeriv_of_mem hy']
    exact u.secondFDeriv.holderWith ⟨x, hx'⟩ ⟨y, hy'⟩
  have hM : ∀ y ∈ ball (0 : E) 1, ‖u.extend y‖ ≤ ‖u.toBCF‖ := fun y hy => by
    rw [u.extend_of_mem (ball_subset_closedBall hy)]
    exact u.toBCF.norm_coe_le_norm ⟨y, ball_subset_closedBall hy⟩
  have hd1 : ∀ y ∈ ball (0 : E) 1, HasFDerivWithinAt u.extend (u.extendFDeriv y)
      (ball (0 : E) 1) y := fun y hy => by
    rw [u.extendFDeriv_of_mem (ball_subset_closedBall hy)]
    exact (u.hasFDerivAt_extend hy).hasFDerivWithinAt
  have hd2 : ∀ y ∈ ball (0 : E) 1, HasFDerivWithinAt u.extendFDeriv (u.extendSecondFDeriv y)
      (ball (0 : E) 1) y := fun y hy => by
    rw [u.extendSecondFDeriv_of_mem (ball_subset_closedBall hy)]
    exact (u.hasFDerivAt_extendFDeriv hy).hasFDerivWithinAt
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  set y : E := (1 - 3 * ε) • (x : E)
  have hx1 : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
  have h13 : 0 < 1 - 3 * ε := by linarith
  have hball_y : closedBall y (2 * ε) ⊆ ball (0 : E) 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have hy_norm : ‖y‖ ≤ 1 - 3 * ε := by
      rw [norm_smul, Real.norm_of_nonneg h13.le]; nlinarith
    have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
    linarith
  have hy_cl : y ∈ closedBall (0 : E) 1 :=
    ball_subset_closedBall (hball_y (mem_closedBall_self (by positivity)))
  have hD2y : ‖u.extendSecondFDeriv y‖ ≤ 2 * ‖u.toBCF‖ / ε ^ 2 + 3 * (H : ℝ) * ε ^ (α : ℝ) :=
    hH_on.norm_le_of_hasFDerivWithinAt_of_closedBall_two_mul_subset hd1 hd2 hM hε hball_y
  have hdist_xy : dist x ⟨y, hy_cl⟩ ≤ 3 * ε := by
    rw [Subtype.dist_eq, dist_eq_norm,
      show (x : E) - y = (3 * ε) • (x : E) by simp only [y]; module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hhol_xy : ‖u.secondFDeriv x - u.secondFDeriv ⟨y, hy_cl⟩‖ ≤
      (H : ℝ) * (3 * ε) ^ (α : ℝ) := by
    rw [← dist_eq_norm]
    exact (u.secondFDeriv.holderWith.dist_le x ⟨y, hy_cl⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_xy α.coe_nonneg)
        H.coe_nonneg)
  have h3pow : (3 : ℝ) ^ (α : ℝ) ≤ 3 := by
    conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hα1)
  have h3ε : (3 * ε) ^ (α : ℝ) ≤ 3 * ε ^ (α : ℝ) := by
    rw [Real.mul_rpow (by positivity) hε.le]; gcongr
  rw [HolderSpace.toBoundedContinuousFunction_apply]
  rw [u.extendSecondFDeriv_of_mem hy_cl] at hD2y
  have htri : ‖u.secondFDeriv x‖ ≤ ‖u.secondFDeriv x - u.secondFDeriv ⟨y, hy_cl⟩‖ +
      ‖u.secondFDeriv ⟨y, hy_cl⟩‖ := by
    simpa using norm_add_le (u.secondFDeriv x - u.secondFDeriv ⟨y, hy_cl⟩)
      (u.secondFDeriv ⟨y, hy_cl⟩)
  nlinarith [mul_le_mul_of_nonneg_left h3ε H.coe_nonneg]

private theorem norm_sub_le_of_hasFDerivAt_ball {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : E → Y} {f' : E → E →L[ℝ] Y} {C : ℝ}
    (hd : ∀ z ∈ ball (0 : E) 1, HasFDerivAt f (f' z) z)
    (hbd : ∀ z ∈ ball (0 : E) 1, ‖f' z‖ ≤ C)
    {p q : E} (hp : p ∈ ball (0 : E) 1) (hq : q ∈ ball (0 : E) 1) :
    ‖f p - f q‖ ≤ C * ‖p - q‖ := by
  let γ : ℝ → E := fun t => q + t • (p - q)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : E) 1 := fun t ht => by
    have hp1 : ‖p‖ < 1 := by simpa [mem_ball, dist_zero_right] using hp
    have hq1 : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq
    have hEq : γ t = (1 - t) • q + t • p := by simp only [γ]; module
    rw [mem_ball, dist_zero_right, hEq]
    calc ‖(1 - t) • q + t • p‖
        ≤ ‖(1 - t) • q‖ + ‖t • p‖ := norm_add_le _ _
      _ = (1 - t) * ‖q‖ + t * ‖p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1]
      _ < (1 - t) * 1 + t * 1 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · linarith
          · nlinarith [ht.2]
      _ = 1 := by ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (p - q) t := fun t => by
    have h1 := (hasDerivAt_id t).smul_const (p - q)
    simpa [γ, one_smul] using (hasDerivAt_const t q).fun_add h1
  have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) (f' (γ t) (p - q)) (Icc (0 : ℝ) 1) t := fun t ht =>
    ((hd (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' (γ t) (p - q)‖ ≤ C * ‖p - q‖ := fun t ht =>
    ((f' (γ t)).le_opNorm (p - q)).trans
      (mul_le_mul_of_nonneg_right (hbd (γ t) (hγ_mem t ht)) (norm_nonneg _))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hcomp_deriv hbound (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have h1 : γ 1 = p := by simp [γ]
  have h0 : γ 0 = q := by simp [γ]
  simpa [Function.comp_apply, h1, h0] using hmvt

/-- **First-derivative interpolation on the closed unit ball.** For `u ∈ C^{2,α}(\overline{B₁})`
(`α ≤ 1`) and every scale `0 < ε ≤ 1 / 4`,
`‖Du‖_{∞; \overline{B₁}} ≤ 7 ‖u‖_∞ / ε + 19 [D²u]_α ε^{1 + α}`. -/
theorem BallC2HolderSpace.norm_fderiv_le_interp (u : BallC2HolderSpace α n) (hα1 : α ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ‖u.fderivBCF‖ ≤
      7 * ‖u.toBCF‖ / ε +
        19 * (nnHolderNorm α (u.secondFDeriv : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ) *
          ε ^ (1 + (α : ℝ)) := by
  set H : ℝ≥0 := nnHolderNorm α (u.secondFDeriv : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ)
  have hM2 := u.norm_secondFDeriv_le_interp hα1 hε hε4
  have hH_on : HolderOnWith H α u.extendSecondFDeriv (ball (0 : E) 1) := by
    intro x hx y hy
    have hx' : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx
    have hy' : y ∈ closedBall (0 : E) 1 := ball_subset_closedBall hy
    rw [u.extendSecondFDeriv_of_mem hx', u.extendSecondFDeriv_of_mem hy']
    exact u.secondFDeriv.holderWith ⟨x, hx'⟩ ⟨y, hy'⟩
  have hM : ∀ y ∈ ball (0 : E) 1, ‖u.extend y‖ ≤ ‖u.toBCF‖ := fun y hy => by
    rw [u.extend_of_mem (ball_subset_closedBall hy)]
    exact u.toBCF.norm_coe_le_norm ⟨y, ball_subset_closedBall hy⟩
  have hd1 : ∀ y ∈ ball (0 : E) 1, HasFDerivWithinAt u.extend (u.extendFDeriv y)
      (ball (0 : E) 1) y := fun y hy => by
    rw [u.extendFDeriv_of_mem (ball_subset_closedBall hy)]
    exact (u.hasFDerivAt_extend hy).hasFDerivWithinAt
  have hd2_at : ∀ y ∈ ball (0 : E) 1, HasFDerivAt u.extendFDeriv (u.extendSecondFDeriv y) y :=
    fun y hy => by
      rw [u.extendSecondFDeriv_of_mem (ball_subset_closedBall hy)]
      exact u.hasFDerivAt_extendFDeriv hy
  have hd2 : ∀ y ∈ ball (0 : E) 1, HasFDerivWithinAt u.extendFDeriv (u.extendSecondFDeriv y)
      (ball (0 : E) 1) y := fun y hy => (hd2_at y hy).hasFDerivWithinAt
  have hball_pt : ∀ x (hx : x ∈ ball (0 : E) 1),
      ‖u.fderivBCF ⟨x, ball_subset_closedBall hx⟩‖ ≤
        7 * ‖u.toBCF‖ / ε + 19 * (H : ℝ) * ε ^ (1 + (α : ℝ)) := fun x hx => by
    set y : E := (1 - 3 * ε) • x
    have hx1 : ‖x‖ ≤ 1 := (mem_ball.1 hx |> fun h => by simpa [dist_zero_right] using h.le)
    have h13 : 0 < 1 - 3 * ε := by linarith
    have hball_y : closedBall y ε ⊆ ball (0 : E) 1 := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_zero_right]
      have hy_norm : ‖y‖ ≤ 1 - 3 * ε := by
        rw [norm_smul, Real.norm_of_nonneg h13.le]; nlinarith
      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
      linarith
    have hD1y : ‖u.extendFDeriv y‖ ≤ ‖u.toBCF‖ / ε + (H : ℝ) * ε ^ (1 + (α : ℝ)) :=
      hH_on.norm_le_of_hasFDerivWithinAt_of_closedBall_subset hd1 hd2 hM hε hball_y
    have hy_in : y ∈ ball (0 : E) 1 := hball_y (mem_closedBall_self hε.le)
    have hD2_bd : ∀ z ∈ ball (0 : E) 1,
        ‖u.extendSecondFDeriv z‖ ≤ ‖u.secondFDeriv.toBoundedContinuousFunction‖ := fun z hz => by
      rw [u.extendSecondFDeriv_of_mem (ball_subset_closedBall hz),
        ← HolderSpace.toBoundedContinuousFunction_apply]
      exact u.secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm
        ⟨z, ball_subset_closedBall hz⟩
    have hmvt := norm_sub_le_of_hasFDerivAt_ball hd2_at hD2_bd hx hy_in
    have hxy_norm : ‖x - y‖ ≤ 3 * ε := by
      rw [show x - y = (3 * ε) • x by simp only [y]; module, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      nlinarith
    have hpow : ε * ε ^ (α : ℝ) = ε ^ (1 + (α : ℝ)) := by
      rw [Real.rpow_add hε, Real.rpow_one]
    have h3ε : 3 * ε * (2 * ‖u.toBCF‖ / ε ^ 2 + 6 * (H : ℝ) * ε ^ (α : ℝ)) =
        6 * ‖u.toBCF‖ / ε + 18 * (H : ℝ) * ε ^ (1 + (α : ℝ)) := by
      rw [← hpow]; field_simp; ring
    rw [u.extendFDeriv_of_mem (ball_subset_closedBall hx)] at hmvt
    have htri : ‖u.fderivBCF ⟨x, ball_subset_closedBall hx⟩‖ ≤
        ‖u.fderivBCF ⟨x, ball_subset_closedBall hx⟩ - u.extendFDeriv y‖ +
          ‖u.extendFDeriv y‖ := by
      simpa using norm_add_le (u.fderivBCF ⟨x, ball_subset_closedBall hx⟩ - u.extendFDeriv y)
        (u.extendFDeriv y)
    have hmv2 : ‖u.fderivBCF ⟨x, ball_subset_closedBall hx⟩ - u.extendFDeriv y‖ ≤
        3 * ε * (2 * ‖u.toBCF‖ / ε ^ 2 + 6 * (H : ℝ) * ε ^ (α : ℝ)) :=
      hmvt.trans ((mul_le_mul_of_nonneg_left hxy_norm (norm_nonneg _)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hM2 (by positivity)))
    have h7 : 6 * ‖u.toBCF‖ / ε + ‖u.toBCF‖ / ε = 7 * ‖u.toBCF‖ / ε := by ring
    linarith [htri, hmv2, hD1y, h3ε, h7]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  have hcl : IsClosed {y : closedBall (0 : E) 1 |
      ‖u.fderivBCF y‖ ≤ 7 * ‖u.toBCF‖ / ε + 19 * (H : ℝ) * ε ^ (1 + (α : ℝ))} :=
    isClosed_le u.fderivBCF.continuous.norm continuous_const
  have hdense : Dense (Subtype.val ⁻¹' ball (0 : E) 1 : Set (closedBall (0 : E) 1)) := by
    intro y
    rw [Metric.mem_closure_iff]
    intro δ hδ
    set t : ℝ := 1 - min (1 / 2) (δ / 2)
    have ht0 : 0 ≤ t := by simp only [t]; linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
    have ht1 : t < 1 := by
      simp only [t]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ)]
    have hy1 : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.property
    have hty_ball : t • (y : E) ∈ ball (0 : E) 1 := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0]; nlinarith
    refine ⟨⟨t • (y : E), ball_subset_closedBall hty_ball⟩, hty_ball, ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, show (y : E) - t • (y : E) = (1 - t) • (y : E) by module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1t : 1 - t ≤ δ / 2 := by simp only [t]; linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
    nlinarith [norm_nonneg (y : E)]
  exact hcl.closure_subset_iff.mpr (fun y hy => hball_pt y hy) (hdense x)

end BallInterpolation

/-! ### Section 5: Arzelà–Ascoli Compactness on `BallC2HolderSpace` -/

section BallCompactness

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private theorem holderWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r f := fun x y => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x y)

/-- Lipschitz bound on `u.toBCF` from `‖u.fderivBCF‖`. -/
theorem BallC2HolderSpace.lipschitzWith_toBCF (u : BallC2HolderSpace α n) :
    LipschitzWith ‖u.fderivBCF‖₊ u.toBCF := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [coe_nnNorm, dist_eq_norm, Real.norm_eq_abs]
  have hball_pair : ∀ p ∈ ball (0 : E) 1, ∀ q ∈ ball (0 : E) 1,
      |u.extend p - u.extend q| ≤ ‖u.fderivBCF‖ * ‖p - q‖ := fun p hp q hq => by
    have hd : ∀ z ∈ ball (0 : E) 1, HasFDerivAt u.extend (u.extendFDeriv z) z := fun z hz => by
      rw [u.extendFDeriv_of_mem (ball_subset_closedBall hz)]
      exact u.hasFDerivAt_extend hz
    have hbd : ∀ z ∈ ball (0 : E) 1, ‖u.extendFDeriv z‖ ≤ ‖u.fderivBCF‖ := fun z hz => by
      rw [u.extendFDeriv_of_mem (ball_subset_closedBall hz)]
      exact u.fderivBCF.norm_coe_le_norm ⟨z, ball_subset_closedBall hz⟩
    simpa only [Real.norm_eq_abs] using norm_sub_le_of_hasFDerivAt_ball hd hbd hp hq
  have hlim_seq : ∀ z : closedBall (0 : E) 1,
      Tendsto (fun k : ℕ => ((1 - ((k : ℝ) + 2)⁻¹) • (z : E))) atTop (𝓝 (z : E)) := fun z => by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul
      (tendsto_const_nhds (x := (z : E)))
  have hmem_ball : ∀ (z : closedBall (0 : E) 1) (k : ℕ),
      (1 - ((k : ℝ) + 2)⁻¹) • (z : E) ∈ ball (0 : E) 1 := fun z k => by
    have hz1 : ‖(z : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.property
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.2 hk
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have h1 : Tendsto (fun k : ℕ =>
      |u.extend ((1 - ((k : ℝ) + 2)⁻¹) • (x : E)) - u.extend ((1 - ((k : ℝ) + 2)⁻¹) • (y : E))|)
      atTop (𝓝 |u.extend x - u.extend y|) :=
    ((u.continuous_extend.tendsto _ |>.comp (hlim_seq x)).sub
      (u.continuous_extend.tendsto _ |>.comp (hlim_seq y))).abs
  have h2 : Tendsto (fun k : ℕ =>
      ‖u.fderivBCF‖ *
        ‖(1 - ((k : ℝ) + 2)⁻¹) • (x : E) - (1 - ((k : ℝ) + 2)⁻¹) • (y : E)‖)
      atTop (𝓝 (‖u.fderivBCF‖ * ‖(x : E) - (y : E)‖)) :=
    tendsto_const_nhds.mul (((hlim_seq x).sub (hlim_seq y)).norm)
  have hle := le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun k => hball_pair _ (hmem_ball x k) _ (hmem_ball y k))
  rw [u.extend_of_mem x.property, u.extend_of_mem y.property, ← dist_eq_norm, ← Subtype.dist_eq]
      at hle
  simpa only [Subtype.coe_eta] using hle

/-- Lipschitz bound on `u.fderivBCF` from `‖u.secondFDeriv.toBoundedContinuousFunction‖`. -/
theorem BallC2HolderSpace.lipschitzWith_fderivBCF (u : BallC2HolderSpace α n) :
    LipschitzWith ‖u.secondFDeriv.toBoundedContinuousFunction‖₊ u.fderivBCF := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [coe_nnNorm, dist_eq_norm]
  have hball_pair : ∀ p ∈ ball (0 : E) 1, ∀ q ∈ ball (0 : E) 1,
      ‖u.extendFDeriv p - u.extendFDeriv q‖ ≤
        ‖u.secondFDeriv.toBoundedContinuousFunction‖ * ‖p - q‖ := fun p hp q hq => by
    have hd : ∀ z ∈ ball (0 : E) 1, HasFDerivAt u.extendFDeriv (u.extendSecondFDeriv z) z :=
      fun z hz => by
        rw [u.extendSecondFDeriv_of_mem (ball_subset_closedBall hz)]
        exact u.hasFDerivAt_extendFDeriv hz
    have hbd : ∀ z ∈ ball (0 : E) 1,
        ‖u.extendSecondFDeriv z‖ ≤ ‖u.secondFDeriv.toBoundedContinuousFunction‖ := fun z hz => by
      rw [u.extendSecondFDeriv_of_mem (ball_subset_closedBall hz),
        ← HolderSpace.toBoundedContinuousFunction_apply]
      exact u.secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm
        ⟨z, ball_subset_closedBall hz⟩
    exact norm_sub_le_of_hasFDerivAt_ball hd hbd hp hq
  have hlim_seq : ∀ z : closedBall (0 : E) 1,
      Tendsto (fun k : ℕ => ((1 - ((k : ℝ) + 2)⁻¹) • (z : E))) atTop (𝓝 (z : E)) := fun z => by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul
      (tendsto_const_nhds (x := (z : E)))
  have hmem_ball : ∀ (z : closedBall (0 : E) 1) (k : ℕ),
      (1 - ((k : ℝ) + 2)⁻¹) • (z : E) ∈ ball (0 : E) 1 := fun z k => by
    have hz1 : ‖(z : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.property
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.2 hk
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have h1 : Tendsto (fun k : ℕ =>
      ‖u.extendFDeriv ((1 - ((k : ℝ) + 2)⁻¹) • (x : E)) -
        u.extendFDeriv ((1 - ((k : ℝ) + 2)⁻¹) • (y : E))‖)
      atTop (𝓝 ‖u.extendFDeriv x - u.extendFDeriv y‖) :=
    ((u.continuous_extendFDeriv.tendsto _ |>.comp (hlim_seq x)).sub
      (u.continuous_extendFDeriv.tendsto _ |>.comp (hlim_seq y))).norm
  have h2 : Tendsto (fun k : ℕ =>
      ‖u.secondFDeriv.toBoundedContinuousFunction‖ *
        ‖(1 - ((k : ℝ) + 2)⁻¹) • (x : E) - (1 - ((k : ℝ) + 2)⁻¹) • (y : E)‖)
      atTop (𝓝 (‖u.secondFDeriv.toBoundedContinuousFunction‖ * ‖(x : E) - (y : E)‖)) :=
    tendsto_const_nhds.mul (((hlim_seq x).sub (hlim_seq y)).norm)
  have hle := le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun k => hball_pair _ (hmem_ball x k) _ (hmem_ball y k))
  rw [u.extendFDeriv_of_mem x.property, u.extendFDeriv_of_mem y.property] at hle
  rw [Subtype.dist_eq, dist_eq_norm]
  exact hle

/-- **Arzelà–Ascoli compactness on `BallC2HolderSpace α n`.** Every norm-bounded sequence in
`BallC2HolderSpace α n` (`0 < α`) has a subsequence whose values, gradients, and Hessians
converge uniformly on `closedBall (0 : E) 1` to an element `u ∈ BallC2HolderSpace α n` with
`‖u‖ ≤ M`. -/
theorem BallC2HolderSpace.exists_subseq_tendsto_of_norm_le (hα : 0 < α)
    {uSeq : ℕ → BallC2HolderSpace α n} {M : ℝ} (hM : ∀ m, ‖uSeq m‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u : BallC2HolderSpace α n), StrictMono φ ∧ ‖u‖ ≤ M ∧
      Tendsto (fun j => (uSeq (φ j)).toBCF) atTop (𝓝 u.toBCF) ∧
      Tendsto (fun j => (uSeq (φ j)).fderivBCF) atTop (𝓝 u.fderivBCF) ∧
      Tendsto (fun j => (uSeq (φ j)).secondFDeriv.toBoundedContinuousFunction) atTop
        (𝓝 u.secondFDeriv.toBoundedContinuousFunction) := by
  have hM0 : 0 ≤ M := (norm_nonneg (uSeq 0)).trans (hM 0)
  let bcfToC {Y : Type} [NormedAddCommGroup Y] (f : closedBall (0 : E) 1 →ᵇ Y) :
      C(closedBall (0 : E) 1, Y) := ⟨f, f.continuous⟩
  -- Step 1: Extract uniformly convergent subsequence for `uSeq`.
  have hG0_eq : Equicontinuous fun m => ⇑(bcfToC (uSeq m).toBCF) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun h => M * h)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul M) _ fun x y m => ?_
    have hlip := (uSeq m).lipschitzWith_toBCF.dist_le_mul x y
    have hnm : ‖(uSeq m).fderivBCF‖ ≤ M := (uSeq m).norm_fderivBCF_le.trans (hM m)
    exact hlip.trans (mul_le_mul_of_nonneg_right (by simpa using hnm) dist_nonneg)
  obtain ⟨g0, -, φ0, hφ0, hlim0⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG0_eq fun x =>
      ⟨closedBall (0 : ℝ) M, isCompact_closedBall 0 M, fun m => by
        rw [mem_closedBall, dist_zero_right]
        exact ((uSeq m).toBCF.norm_coe_le_norm x).trans
          ((uSeq m).norm_toBCF_le.trans (hM m))⟩).tendsto_subseq
      (fun m => subset_closure (mem_range_self m))
  -- Step 2: Refine for `fderivBCF`.
  have hG1_eq : Equicontinuous fun j => ⇑(bcfToC (uSeq (φ0 j)).fderivBCF) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun h => M * h)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul M) _ fun x y j => ?_
    have hlip := (uSeq (φ0 j)).lipschitzWith_fderivBCF.dist_le_mul x y
    have hnm : ‖(uSeq (φ0 j)).secondFDeriv.toBoundedContinuousFunction‖ ≤ M :=
      (HolderSpace.norm_toBoundedContinuousFunction_le _).trans
        ((uSeq (φ0 j)).norm_secondFDeriv_le.trans (hM (φ0 j)))
    exact hlip.trans (mul_le_mul_of_nonneg_right (by simpa using hnm) dist_nonneg)
  obtain ⟨g1, -, φ1, hφ1, hlim1⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG1_eq fun x =>
      ⟨closedBall (0 : E →L[ℝ] ℝ) M, isCompact_closedBall 0 M, fun j => by
        rw [mem_closedBall, dist_zero_right]
        exact ((uSeq (φ0 j)).fderivBCF.norm_coe_le_norm x).trans
          ((uSeq (φ0 j)).norm_fderivBCF_le.trans (hM (φ0 j)))⟩).tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
  -- Step 3: Refine for `secondFDeriv`.
  have hG2_eq : Equicontinuous fun j =>
      ⇑(bcfToC (uSeq (φ0 (φ1 j))).secondFDeriv.toBoundedContinuousFunction) := by
    have habs0 : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs : Continuous fun t : ℝ => |t|).tendsto 0
    have hmod : Tendsto (fun h : ℝ => M * |h| ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (α : ℝ) = 0 := Real.zero_rpow (by exact_mod_cast hα.ne')
      simpa [h0] using
        (((Real.continuous_rpow_const α.coe_nonneg).tendsto 0).comp habs0).const_mul M
    refine Metric.equicontinuous_of_continuity_modulus (fun h => M * |h| ^ (α : ℝ)) hmod _
      fun x y j => ?_
    have hhol := (uSeq (φ0 (φ1 j))).secondFDeriv.holderWith_nnnorm.dist_le x y
    have hnm : ‖(uSeq (φ0 (φ1 j))).secondFDeriv‖ ≤ M :=
      (uSeq (φ0 (φ1 j))).norm_secondFDeriv_le.trans (hM _)
    rw [abs_of_nonneg dist_nonneg]
    change dist ((uSeq (φ0 (φ1 j))).secondFDeriv.toBoundedContinuousFunction x)
        ((uSeq (φ0 (φ1 j))).secondFDeriv.toBoundedContinuousFunction y) ≤ _
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact hhol.trans (mul_le_mul_of_nonneg_right (by simpa using hnm) (by positivity))
  obtain ⟨g2, -, φ2, hφ2, hlim2⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG2_eq fun x =>
      ⟨closedBall (0 : E →L[ℝ] E →L[ℝ] ℝ) M, isCompact_closedBall 0 M, fun j => by
        rw [mem_closedBall, dist_zero_right]
        exact ((uSeq (φ0 (φ1 j))).secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          ((HolderSpace.norm_toBoundedContinuousFunction_le _).trans
            ((uSeq (φ0 (φ1 j))).norm_secondFDeriv_le.trans (hM _)))⟩).tendsto_subseq
      (fun j => subset_closure (mem_range_self j))
  set φ : ℕ → ℕ := φ0 ∘ φ1 ∘ φ2
  have hφ : StrictMono φ := hφ0.comp (hφ1.comp hφ2)
  let uB : closedBall (0 : E) 1 →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact g0
  let DuB : closedBall (0 : E) 1 →ᵇ (E →L[ℝ] ℝ) := BoundedContinuousFunction.mkOfCompact g1
  let D2uB : closedBall (0 : E) 1 →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact g2
  have ht0 : Tendsto (fun j => (uSeq (φ j)).toBCF) atTop (𝓝 uB) := by
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1 (hlim0.comp (hφ1.comp hφ2).tendsto_atTop)
  have ht1 : Tendsto (fun j => (uSeq (φ j)).fderivBCF) atTop (𝓝 DuB) := by
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1 (hlim1.comp hφ2.tendsto_atTop)
  have ht2 : Tendsto (fun j => (uSeq (φ j)).secondFDeriv.toBoundedContinuousFunction)
      atTop (𝓝 D2uB) := by
    rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim2
  -- Show `D2uB` is `α`-Hölder with `‖D2uB‖_∞ + [D2uB]_α ≤ M`.
  have hD2_hol : ∀ x y : closedBall (0 : E) 1,
      dist (D2uB x) (D2uB y) ≤ (M - ‖D2uB‖) * dist x y ^ (α : ℝ) := by
    intro x y
    have hptx := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ht2).tendsto_at x
    have hpty := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ht2).tendsto_at y
    have hnm_lim : Tendsto (fun j =>
        (M - ‖(uSeq (φ j)).secondFDeriv.toBoundedContinuousFunction‖) * dist x y ^ (α : ℝ))
        atTop (𝓝 ((M - ‖D2uB‖) * dist x y ^ (α : ℝ))) :=
      (tendsto_const_nhds.sub ht2.norm).mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto (hptx.dist hpty) hnm_lim (Eventually.of_forall fun j => ?_)
    have h1 := (uSeq (φ j)).secondFDeriv.holderWith.dist_le x y
    have hsum : ‖(uSeq (φ j)).secondFDeriv.toBoundedContinuousFunction‖ +
        (nnHolderNorm α ((uSeq (φ j)).secondFDeriv :
          closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ) ≤ M := by
      have hnorm_eq := HolderSpace.norm_def (uSeq (φ j)).secondFDeriv
      rw [HolderSpace.coe_toBoundedContinuousFunction] at hnorm_eq
      rw [← hnorm_eq]
      exact (uSeq (φ j)).norm_secondFDeriv_le.trans (hM (φ j))
    dsimp only
    rw [HolderSpace.toBoundedContinuousFunction_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hM_ge_D2 : ‖D2uB‖ ≤ M :=
    le_of_tendsto ht2.norm (Eventually.of_forall fun j =>
      (HolderSpace.norm_toBoundedContinuousFunction_le _).trans
        ((uSeq (φ j)).norm_secondFDeriv_le.trans (hM (φ j))))
  have hD2_mem : MemHolder α (D2uB : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) :=
    ⟨(M - ‖D2uB‖).toNNReal, holderWith_of_dist_le fun x y => by
      rw [Real.coe_toNNReal _ (by linarith)]; exact hD2_hol x y⟩
  let D2uH : HolderSpace α (closedBall (0 : E) 1) (E →L[ℝ] E →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction D2uB hD2_mem
  have hder1 : ∀ x (hx : x ∈ ball (0 : E) 1),
      HasFDerivAt (fun y => uB (projClosedBall y)) (DuB ⟨x, ball_subset_closedBall hx⟩) x :=
    (isClosed_setOf_hasFDerivAt_ball (n := n) (Y := ℝ)).mem_of_tendsto
      (ht0.prodMk_nhds ht1) (Eventually.of_forall fun j => (uSeq (φ j)).property.1)
  have hder2 : ∀ x (hx : x ∈ ball (0 : E) 1),
      HasFDerivAt (fun y => DuB (projClosedBall y)) (D2uH ⟨x, ball_subset_closedBall hx⟩) x := by
    have hlim_der2 := (isClosed_setOf_hasFDerivAt_ball (n := n) (Y := E →L[ℝ] ℝ)).mem_of_tendsto
      (ht1.prodMk_nhds ht2) (Eventually.of_forall fun j x hx => by
        change HasFDerivAt (fun y => (uSeq (φ j)).fderivBCF (projClosedBall y))
          ((uSeq (φ j)).secondFDeriv.toBoundedContinuousFunction ⟨x, ball_subset_closedBall hx⟩) x
        rw [HolderSpace.toBoundedContinuousFunction_apply]
        exact (uSeq (φ j)).property.2 x hx)
    intro x hx
    rw [HolderSpace.ofBoundedContinuousFunction_apply]
    exact hlim_der2 x hx
  let u : BallC2HolderSpace α n := ⟨(uB, DuB, D2uH), hder1, hder2⟩
  have hu_D2B : u.secondFDeriv.toBoundedContinuousFunction = D2uB :=
    HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction D2uB hD2_mem
  have hu_norm : ‖u‖ ≤ M := by
    rw [BallC2HolderSpace.norm_eq_max]
    refine max_le ?_ (max_le ?_ ?_)
    · exact le_of_tendsto ht0.norm (Eventually.of_forall fun j =>
        (uSeq (φ j)).norm_toBCF_le.trans (hM (φ j)))
    · exact le_of_tendsto ht1.norm (Eventually.of_forall fun j =>
        (uSeq (φ j)).norm_fderivBCF_le.trans (hM (φ j)))
    · rw [HolderSpace.norm_def, hu_D2B]
      have hnn : (nnHolderNorm α (D2uB : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ) ≤
          M - ‖D2uB‖ := by
        have hholW : HolderWith (M - ‖D2uB‖).toNNReal α
            (D2uB : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) :=
          holderWith_of_dist_le fun x y => by
            rw [Real.coe_toNNReal _ (by linarith)]; exact hD2_hol x y
        have hle := hholW.nnholderNorm_le
        calc (nnHolderNorm α (D2uB : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ)
            ≤ ((M - ‖D2uB‖).toNNReal : ℝ) := by exact_mod_cast hle
          _ = M - ‖D2uB‖ := Real.coe_toNNReal _ (by linarith)
      linarith
  exact ⟨φ, u, hφ, hu_norm, ht0, ht1, by rwa [hu_D2B]⟩

/-- **Arzelà–Ascoli compactness on `BallC2ZeroHolderSpace α n`.** -/
theorem BallC2ZeroHolderSpace.exists_subseq_tendsto_of_norm_le (hα : 0 < α)
    {uSeq : ℕ → BallC2ZeroHolderSpace α n} {M : ℝ} (hM : ∀ m, ‖uSeq m‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u : BallC2ZeroHolderSpace α n), StrictMono φ ∧ ‖u‖ ≤ M ∧
      Tendsto (fun j => (uSeq (φ j)).toBallC2.toBCF) atTop (𝓝 u.toBallC2.toBCF) ∧
      Tendsto (fun j => (uSeq (φ j)).toBallC2.fderivBCF) atTop (𝓝 u.toBallC2.fderivBCF) ∧
      Tendsto (fun j => (uSeq (φ j)).toBallC2.secondFDeriv.toBoundedContinuousFunction) atTop
        (𝓝 u.toBallC2.secondFDeriv.toBoundedContinuousFunction) := by
  obtain ⟨φ, u0, hφ, hu0_norm, ht0, ht1, ht2⟩ :=
    BallC2HolderSpace.exists_subseq_tendsto_of_norm_le hα (uSeq := fun m => (uSeq m).toBallC2)
      (fun m => by rw [BallC2ZeroHolderSpace.norm_toBallC2]; exact hM m)
  have hu0_bd : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → u0 x = 0 := fun x hx => by
    have hpt := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ht0).tendsto_at x
    have hzero : (fun j => (uSeq (φ j)).toBallC2.toBCF x) = fun _ => 0 :=
      funext fun j => (uSeq (φ j)).eq_zero_of_norm_eq_one x hx
    rw [hzero] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  let u : BallC2ZeroHolderSpace α n := ⟨u0, hu0_bd⟩
  exact ⟨φ, u, hφ, by rw [← BallC2ZeroHolderSpace.norm_toBallC2]; exact hu0_norm, ht0, ht1, ht2⟩

end BallCompactness

/-! ### Section 6: Boundary Rotation and Smooth Flattening of the Unit Ball -/

section BallBoundaryGeometry

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- Householder linear isometry mapping a unit vector `p` (`‖p‖ = 1`) to `-e₀`. -/
def rotateToNegE0 (p : E) (_hp : ‖p‖ = 1) : E ≃ₗᵢ[ℝ] E := by
  classical
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  by_cases hpe : p = -e0
  · exact LinearIsometryEquiv.refl ℝ E
  · have hne : p + e0 ≠ 0 := fun h => hpe (eq_neg_of_add_eq_zero_left h)
    set w : E := ‖p + e0‖⁻¹ • (p + e0)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
    have hw_sq : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    let f : E →ₗ[ℝ] E :=
      { toFun := fun x => x - (2 * ⟪x, w⟫_ℝ) • w
        map_add' := fun x y => by
          rw [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]; ring_nf }
    have hinv : ∀ x : E, f (f x) = x := fun x => by
      change (x - (2 * ⟪x, w⟫_ℝ) • w) - (2 * ⟪x - (2 * ⟪x, w⟫_ℝ) • w, w⟫_ℝ) • w = x
      rw [inner_sub_left, real_inner_smul_left, hw_sq, mul_one]
      module
    have hnorm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        change ‖x - (2 * ⟪x, w⟫_ℝ) • w‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hw_norm, mul_one,
          Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    exact { LinearEquiv.ofInvolutive f hinv with norm_map' := hnorm }

theorem rotateToNegE0_apply_self {p : E} (hp : ‖p‖ = 1) :
    rotateToNegE0 p hp p = -EuclideanSpace.single (0 : Fin (n + 1)) 1 := by
  classical
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  dsimp only [rotateToNegE0]
  split_ifs with hpe
  · simpa [e0] using hpe
  · have hne : p + e0 ≠ 0 := fun h => hpe (eq_neg_of_add_eq_zero_left h)
    have hnorm_pos : 0 < ‖p + e0‖ := norm_pos_iff.2 hne
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hinner_eq : 2 * ⟪p, p + e0⟫_ℝ = ‖p + e0‖ ^ 2 := by
      rw [inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real, hp, he0_norm]
      ring
    change p - (2 * ⟪p, ‖p + e0‖⁻¹ • (p + e0)⟫_ℝ) • (‖p + e0‖⁻¹ • (p + e0)) = -e0
    rw [real_inner_smul_right, smul_smul]
    have hcoeff : 2 * (‖p + e0‖⁻¹ * ⟪p, p + e0⟫_ℝ) * ‖p + e0‖⁻¹ = 1 := by
      have hne2 : ‖p + e0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
      calc 2 * (‖p + e0‖⁻¹ * ⟪p, p + e0⟫_ℝ) * ‖p + e0‖⁻¹
          = (2 * ⟪p, p + e0⟫_ℝ) / ‖p + e0‖ ^ 2 := by field_simp
        _ = ‖p + e0‖ ^ 2 / ‖p + e0‖ ^ 2 := by rw [hinner_eq]
        _ = 1 := div_self hne2
    rw [hcoeff, one_smul]
    abel

/-- Sum of squares of the tangential coordinates `i ≠ 0`. -/
@[expose] def tailNormSq (x : E) : ℝ :=
  ‖x‖ ^ 2 - (x 0) ^ 2

theorem tailNormSq_def (x : E) : tailNormSq x = ‖x‖ ^ 2 - (x 0) ^ 2 := rfl

theorem tailNormSq_nonneg (x : E) : 0 ≤ tailNormSq x := by
  have h0 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x (0 : Fin (n + 1))
  have hsq : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
  simp only [tailNormSq]; linarith

theorem tailNormSq_le_norm_sq (x : E) : tailNormSq x ≤ ‖x‖ ^ 2 := by
  simp only [tailNormSq]; linarith [sq_nonneg (x 0)]

theorem tailNormSq_add_smul_e0 (x : E) (t : ℝ) :
    tailNormSq (x + t • EuclideanSpace.single (0 : Fin (n + 1)) 1) = tailNormSq x := by
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_inner : ⟪x, e0⟫_ℝ = x 0 := by simp [e0]
  have h0 : (x + t • e0) 0 = x 0 + t := by simp [e0]
  simp only [tailNormSq, norm_add_sq_real, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_smul_right, he0_inner, h0]
  ring

/-- Local boundary-flattening chart `Φ(y) = y - √(1 - tailNormSq y) • e₀`, mapping
`upperHalfSpace n ∩ ball 0 (1/2)` smoothly into `ball 0 1` and `boundaryHyperplane n ∩ ball 0 (1/2)`
into `sphere 0 1`, with `Φ(0) = -e₀` and `DΦ(0) = I`. -/
@[expose] def ballFlatten (y : E) : E :=
  y - (√(1 - tailNormSq y)) • EuclideanSpace.single (0 : Fin (n + 1)) 1

theorem ballFlatten_def (y : E) :
    ballFlatten y = y - (√(1 - tailNormSq y)) • EuclideanSpace.single (0 : Fin (n + 1)) 1 := rfl

/-- Inverse boundary-flattening chart `Ψ(x) = x + √(1 - tailNormSq x) • e₀`. -/
@[expose] def ballUnflatten (x : E) : E :=
  x + (√(1 - tailNormSq x)) • EuclideanSpace.single (0 : Fin (n + 1)) 1

theorem ballUnflatten_def (x : E) :
    ballUnflatten x = x + (√(1 - tailNormSq x)) • EuclideanSpace.single (0 : Fin (n + 1)) 1 := rfl

theorem ballUnflatten_ballFlatten (y : E) : ballUnflatten (ballFlatten y) = y := by
  have htail : tailNormSq (ballFlatten y) = tailNormSq y := by
    simpa only [ballFlatten, sub_eq_add_neg, ← neg_smul] using
      tailNormSq_add_smul_e0 y (-√(1 - tailNormSq y))
  rw [ballUnflatten, htail, ballFlatten, sub_add_cancel]

theorem ballFlatten_ballUnflatten (x : E) : ballFlatten (ballUnflatten x) = x := by
  have htail : tailNormSq (ballUnflatten x) = tailNormSq x :=
    tailNormSq_add_smul_e0 x (√(1 - tailNormSq x))
  rw [ballFlatten, htail, ballUnflatten, add_sub_cancel_right]

theorem ballFlatten_zero :
    ballFlatten (0 : E) = -EuclideanSpace.single (0 : Fin (n + 1)) 1 := by
  simp [ballFlatten, tailNormSq]

theorem norm_sq_ballFlatten {y : E} (htail : tailNormSq y ≤ 1) :
    ‖ballFlatten y‖ ^ 2 = 1 + y 0 * (y 0 - 2 * √(1 - tailNormSq y)) := by
  have htail_eq : tailNormSq (ballFlatten y) = tailNormSq y := by
    simpa only [ballFlatten, sub_eq_add_neg, ← neg_smul] using
      tailNormSq_add_smul_e0 y (-√(1 - tailNormSq y))
  have h0 : (ballFlatten y) 0 = y 0 - √(1 - tailNormSq y) := by simp [ballFlatten]
  have hsq_rt : (√(1 - tailNormSq y)) ^ 2 = 1 - tailNormSq y := Real.sq_sqrt (by linarith)
  have hdef : ‖ballFlatten y‖ ^ 2 = tailNormSq (ballFlatten y) + ((ballFlatten y) 0) ^ 2 := by
    simp only [tailNormSq]; ring
  rw [hdef, htail_eq, h0]
  nlinarith [hsq_rt]

theorem ballFlatten_mapsTo_ball {y : E} (hy : y ∈ upperHalfSpace n ∩ ball (0 : E) (1 / 2)) :
    ballFlatten y ∈ ball (0 : E) 1 := by
  have hyn : ‖y‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hy.2
  have htail_lt : tailNormSq y < 1 / 4 :=
    (tailNormSq_le_norm_sq y).trans_lt (by nlinarith [norm_nonneg y])
  have hrt_gt : 1 / 2 < √(1 - tailNormSq y) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hy0_pos : 0 < y 0 := hy.1
  have hy0_lt : y 0 < 1 / 2 :=
    ((le_abs_self (y 0)).trans (PiLp.norm_apply_le y (0 : Fin (n + 1)))).trans_lt hyn
  have hsq_lt : ‖ballFlatten y‖ ^ 2 < 1 := by
    rw [norm_sq_ballFlatten (by linarith)]
    nlinarith
  rw [mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (ballFlatten y)]

theorem ballFlatten_mapsTo_closedBall {y : E}
    (hy : y ∈ closedUpperHalfSpace n ∩ ball (0 : E) (1 / 2)) :
    ballFlatten y ∈ closedBall (0 : E) 1 := by
  have hyn : ‖y‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hy.2
  have htail_lt : tailNormSq y < 1 / 4 :=
    (tailNormSq_le_norm_sq y).trans_lt (by nlinarith [norm_nonneg y])
  have hrt_gt : 1 / 2 < √(1 - tailNormSq y) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hy0_nn : 0 ≤ y 0 := hy.1
  have hy0_lt : y 0 < 1 / 2 :=
    ((le_abs_self (y 0)).trans (PiLp.norm_apply_le y (0 : Fin (n + 1)))).trans_lt hyn
  have hsq_le : ‖ballFlatten y‖ ^ 2 ≤ 1 := by
    rw [norm_sq_ballFlatten (by linarith)]
    nlinarith
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (ballFlatten y)]

theorem ballFlatten_mapsTo_sphere {y : E}
    (hy : y ∈ boundaryHyperplane n ∩ ball (0 : E) (1 / 2)) :
    ‖ballFlatten y‖ = 1 := by
  have hyn : ‖y‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hy.2
  have htail_le : tailNormSq y ≤ 1 :=
    (tailNormSq_le_norm_sq y).trans (by nlinarith [norm_nonneg y])
  have hsq : ‖ballFlatten y‖ ^ 2 = 1 := by
    rw [norm_sq_ballFlatten htail_le, hy.1]; ring
  nlinarith [norm_nonneg (ballFlatten y)]

theorem ballUnflatten_mapsTo_closedUpperHalfSpace {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    ballUnflatten x ∈ closedUpperHalfSpace n := by
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  have htail_le : tailNormSq x ≤ 1 :=
    (tailNormSq_le_norm_sq x).trans (by nlinarith [norm_nonneg x])
  have hsq_rt : (√(1 - tailNormSq x)) ^ 2 = 1 - tailNormSq x := Real.sq_sqrt (by linarith)
  have hx0_sq : (x 0) ^ 2 ≤ 1 - tailNormSq x := by
    simp only [tailNormSq]; nlinarith [norm_nonneg x]
  have hx0_ge : -√(1 - tailNormSq x) ≤ x 0 := by
    have h1 : (x 0) ^ 2 ≤ (√(1 - tailNormSq x)) ^ 2 := by linarith
    have habs : |x 0| ≤ √(1 - tailNormSq x) :=
      abs_le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
    linarith [(abs_le.1 habs).1]
  change 0 ≤ (ballUnflatten x) 0
  have h0 : (ballUnflatten x) 0 = x 0 + √(1 - tailNormSq x) := by simp [ballUnflatten]
  linarith

theorem contDiffOn_tailNormSq : ContDiff ℝ ∞ (tailNormSq (n := n)) := by
  have h0 : ContDiff ℝ ∞ (fun x : E => x 0) :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : E →L[ℝ] ℝ).contDiff
  exact (contDiff_norm_sq ℝ).sub (h0.pow 2)

theorem contDiffOn_ballFlatten :
    ContDiffOn ℝ ∞ (ballFlatten (n := n)) (ball (0 : E) (3 / 4)) := by
  have hpos : ∀ y ∈ ball (0 : E) (3 / 4), 1 - tailNormSq y ≠ 0 := fun y hy => by
    have hyn : ‖y‖ < 3 / 4 := by simpa [mem_ball, dist_zero_right] using hy
    have htl : tailNormSq y < 9 / 16 :=
      (tailNormSq_le_norm_sq y).trans_lt (by nlinarith [norm_nonneg y])
    linarith
  have hrt : ContDiffOn ℝ ∞ (fun y : E => √(1 - tailNormSq y)) (ball (0 : E) (3 / 4)) :=
    fun y hy =>
      ((Real.contDiffAt_sqrt (hpos y hy)).comp y
        ((contDiff_const.sub contDiffOn_tailNormSq).contDiffAt)).contDiffWithinAt
  exact contDiffOn_id.sub (hrt.smul contDiffOn_const)

theorem contDiffOn_ballUnflatten :
    ContDiffOn ℝ ∞ (ballUnflatten (n := n))
      (ball (-EuclideanSpace.single (0 : Fin (n + 1)) 1) (3 / 4)) := by
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hpos : ∀ x ∈ ball (-e0) (3 / 4), 1 - tailNormSq x ≠ 0 := fun x hx => by
    have hdist : ‖x - (-e0)‖ < 3 / 4 := by simpa [mem_ball, dist_eq_norm] using hx
    have htl_eq : tailNormSq (x - (-e0)) = tailNormSq x := by
      simpa [sub_neg_eq_add, one_smul] using tailNormSq_add_smul_e0 x 1
    have htl : tailNormSq x < 9 / 16 := by
      rw [← htl_eq]
      exact (tailNormSq_le_norm_sq _).trans_lt (by nlinarith [norm_nonneg (x - (-e0))])
    linarith
  have hrt : ContDiffOn ℝ ∞ (fun x : E => √(1 - tailNormSq x)) (ball (-e0) (3 / 4)) :=
    fun x hx =>
      ((Real.contDiffAt_sqrt (hpos x hx)).comp x
        ((contDiff_const.sub contDiffOn_tailNormSq).contDiffAt)).contDiffWithinAt
  exact contDiffOn_id.add (hrt.smul contDiffOn_const)

/-- Explicit derivative `D(tailNormSq)(x) v = 2 * (⟪x, v⟫ - x 0 * v 0)`. -/
theorem hasFDerivAt_tailNormSq (x : E) :
    HasFDerivAt (tailNormSq (n := n))
      ((2 : ℝ) • (innerSL ℝ x - (x 0) • innerSL ℝ (EuclideanSpace.single (0 : Fin (n + 1)) 1)))
      x := by
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hnsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
    have hEq : (fun y : E => ‖y‖ ^ 2) = fun y : E => ⟪y, y⟫_ℝ :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [hEq]
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.id_apply, id_eq]
    rw [real_inner_comm x v]; ring
  have h0 : HasFDerivAt (fun y : E => y 0) (innerSL ℝ e0) x := by
    have hEq : (fun y : E => y 0) = (innerSL ℝ e0 : E → ℝ) :=
      funext fun y => by simp [e0]
    rw [hEq]; exact (innerSL ℝ e0).hasFDerivAt
  have h0sq : HasFDerivAt (fun y : E => (y 0) ^ 2) ((2 * x 0) • innerSL ℝ e0) x := by
    have h1 : HasFDerivAt (fun y : E => (y 0) ^ 2)
        ((x 0) • innerSL ℝ e0 + (x 0) • innerSL ℝ e0) x := by
      simpa only [Pi.mul_def, sq] using h0.mul h0
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hsub : HasFDerivAt (tailNormSq (n := n))
      ((2 : ℝ) • innerSL ℝ x - (2 * x 0) • innerSL ℝ e0) x := hnsq.fun_sub h0sq
  refine hsub.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem fderiv_ballFlatten_zero :
    _root_.fderiv ℝ (ballFlatten (n := n)) 0 = ContinuousLinearMap.id ℝ E := by
  have htail0 : HasFDerivAt (tailNormSq (n := n)) (0 : E →L[ℝ] ℝ) (0 : E) :=
    (hasFDerivAt_tailNormSq (n := n) (0 : E)).congr_fderiv (by simp)
  have h1t : HasFDerivAt (fun y : E => 1 - tailNormSq y) (0 : E →L[ℝ] ℝ) (0 : E) :=
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (0 : E)).fun_sub htail0).congr_fderiv (by simp)
  have hrt : HasFDerivAt (fun y : E => √(1 - tailNormSq y)) (0 : E →L[ℝ] ℝ) (0 : E) := by
    have hsq := Real.hasDerivAt_sqrt (by simp [tailNormSq] : (1 - tailNormSq (0 : E)) ≠ 0)
    exact (hsq.comp_hasFDerivAt (0 : E) h1t).congr_fderiv (smul_zero _)
  have hflat : HasFDerivAt (ballFlatten (n := n)) (ContinuousLinearMap.id ℝ E) (0 : E) := by
    have hsm := hrt.smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).fun_sub hsm).congr_fderiv (by simp)
  exact hflat.fderiv

theorem fderiv_ballUnflatten_negE0 :
    _root_.fderiv ℝ (ballUnflatten (n := n)) (-EuclideanSpace.single (0 : Fin (n + 1)) 1) =
      ContinuousLinearMap.id ℝ E := by
  set e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have hcomp : (ballUnflatten (n := n)) ∘ (ballFlatten (n := n)) = (id : E → E) :=
    funext ballUnflatten_ballFlatten
  have h1 : HasFDerivAt (ballUnflatten (n := n))
      (_root_.fderiv ℝ (ballUnflatten (n := n)) (-e0)) (-e0) :=
    (((contDiffOn_ballUnflatten (n := n)).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4)))).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (ballFlatten (n := n))
      (_root_.fderiv ℝ (ballFlatten (n := n)) 0) (0 : E) :=
    (((contDiffOn_ballFlatten (n := n)).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_self (by norm_num : (0 : ℝ) < 3 / 4)))).differentiableAt (by simp)).hasFDerivAt
  rw [← ballFlatten_zero (n := n)] at h1
  have hc := h1.comp (0 : E) h2
  rw [hcomp, fderiv_ballFlatten_zero, ContinuousLinearMap.comp_id] at hc
  rw [ballFlatten_zero] at hc
  exact hc.unique (hasFDerivAt_id (𝕜 := ℝ) (0 : E))

end BallBoundaryGeometry

end TauCeti.PDE
