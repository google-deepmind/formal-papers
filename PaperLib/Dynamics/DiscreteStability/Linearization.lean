module

public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Nonlinear Discrete-Time Lyapunov Linearization and Stein Renorming

This module develops local stability theory and Lyapunov linearization for autonomous and
non-autonomous discrete-time dynamical systems on real normed vector spaces (Elaydi 2005,
*An Introduction to Difference Equations*, 3rd ed., Springer, §4.6 / Corollary 4.35; Agarwal 2000,
*Difference Equations and Inequalities*, 2nd ed., §5.4):

1. **Non-autonomous orbits and discrete-time Lyapunov stability predicates**:
   non-autonomous forward orbits `Dynamics.nonautoOrbit`, shared fixed points
   `Dynamics.IsNonautoFixedPt`, non-autonomous and autonomous Lyapunov stability, local
   attractivity, asymptotic stability, and local exponential stability
   (`Dynamics.IsNonautoLyapunovStablePt`, `Dynamics.IsNonautoLocallyAttractivePt`,
   `Dynamics.IsNonautoAsymptoticallyStablePt`, `Dynamics.IsNonautoLocallyExpStablePt`,
   `Dynamics.IsLyapunovStablePt`, `Dynamics.IsLocallyAttractivePt`,
   `Dynamics.IsAsymptoticallyStablePt`, `Dynamics.IsLocallyExpStablePt`), together with
   exponential-to-asymptotic implications and continuous linear conjugation invariance.
2. **Operator-norm contraction linearization
   (`Dynamics.exists_contraction_ball_of_norm_fderiv_lt_one`,
   `Dynamics.exists_closedBall_contraction_of_norm_fderiv_lt_one`,
   `Dynamics.isLocallyExpStablePt_of_norm_fderiv_lt_one`,
   `Dynamics.isAsymptoticallyStablePt_of_norm_fderiv_lt_one`)**:
   on any real normed vector space, a $C^1$ fixed point with $\|\mathrm{d}F_{x^*}\| < 1$ admits
   positively invariant open and closed contraction balls and is locally exponentially and
   asymptotically stable.
3. **Stein adapted linear isomorphism and spectral-radius linearization
   (`Dynamics.exists_steinEquiv_norm_conj_lt_one`,
   `Dynamics.IsDiscreteAttractingPt.exists_stein_contraction_ball`,
   `Dynamics.IsDiscreteAttractingPt.isLocallyExpStablePt`,
   `Dynamics.IsDiscreteAttractingPt.isAsymptoticallyStablePt`)**:
   in finite dimensions, every discrete-time attracting continuous linear endomorphism is
   conjugate via a continuous linear isomorphism to a strict Euclidean contraction on
   `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` constructed from a positive-definite solution of
   Stein's discrete Lyapunov equation; consequently every $C^1$ discrete-time attracting fixed
   point admits an adapted Euclidean contraction ball and is locally exponentially and
   asymptotically stable.
4. **Non-degenerate and sharpness witnesses**:
   a non-normal planar nonlinear system `Dynamics.nonNormalPlanarMap` on
   `EuclideanSpace ℝ (Fin 2)` with $1 < \|\mathrm{d}F_0\|$ yet locally exponentially stable at $0$,
   together with nonhyperbolic sharpness witnesses $x \mapsto x + x^2$ (unstable) and
   $x \mapsto x$ (Lyapunov stable but not locally attractive) on $\mathbb{R}$.

## Main declarations

* `Dynamics.nonautoOrbit`, `Dynamics.nonautoOrbit_def`, `Dynamics.nonautoOrbit_zero`,
  `Dynamics.nonautoOrbit_succ`, `Dynamics.nonautoOrbit_const`, `Dynamics.IsNonautoFixedPt`,
  `Dynamics.isNonautoFixedPt_def`, `Dynamics.isNonautoFixedPt_iff`,
  `Dynamics.isNonautoFixedPt_const_iff`, `Dynamics.nonautoOrbit_eq_self`.
* `Dynamics.IsNonautoLyapunovStablePt`, `Dynamics.IsNonautoLocallyAttractivePt`,
  `Dynamics.IsNonautoAsymptoticallyStablePt`, `Dynamics.IsNonautoLocallyExpStablePt`,
  `Dynamics.IsLyapunovStablePt`, `Dynamics.IsLocallyAttractivePt`,
  `Dynamics.IsAsymptoticallyStablePt`, `Dynamics.IsLocallyExpStablePt`,
  `Dynamics.IsLocallyExpStablePt.isLyapunovStablePt`,
  `Dynamics.IsLocallyExpStablePt.isLocallyAttractivePt`,
  `Dynamics.IsLocallyExpStablePt.isAsymptoticallyStablePt`,
  `Dynamics.IsLocallyExpStablePt.tendsto_atTop`, `Dynamics.isLocallyExpStablePt_conj_iff`.
* `Dynamics.exists_contraction_ball_of_norm_fderiv_lt_one`,
  `Dynamics.exists_closedBall_contraction_of_norm_fderiv_lt_one`,
  `Dynamics.isLocallyExpStablePt_of_norm_fderiv_lt_one`,
  `Dynamics.isAsymptoticallyStablePt_of_norm_fderiv_lt_one`.
* `Dynamics.exists_steinEquiv_norm_conj_lt_one`,
  `Dynamics.IsDiscreteAttractingPt.exists_stein_contraction_ball`,
  `Dynamics.IsDiscreteAttractingPt.isLocallyExpStablePt`,
  `Dynamics.IsDiscreteAttractingPt.isAsymptoticallyStablePt`.
* `Dynamics.nonNormalPlanarMap`, `Dynamics.norm_fderiv_nonNormalPlanarMap_gt_one`,
  `Dynamics.isDiscreteAttractingPt_nonNormalPlanarMap`,
  `Dynamics.isLocallyExpStablePt_nonNormalPlanarMap`,
  `Dynamics.isDiscreteNonhyperbolicPt_add_sq`, `Dynamics.not_isLyapunovStablePt_add_sq`,
  `Dynamics.not_isLocallyAttractivePt_add_sq`, `Dynamics.not_isLocallyExpStablePt_add_sq`,
  `Dynamics.isLyapunovStablePt_id_zero`, `Dynamics.not_isLocallyAttractivePt_id_zero`.

## References

* Sebastian Bock, Martin Georg Weiß, *Local Convergence of Adaptive Gradient Descent
  Optimizers*, arXiv:2102.09804 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Dynamics

/-! ### Section 1: Non-autonomous orbits and discrete-time Lyapunov stability predicates -/

section NonautoOrbits

variable {X : Type*}

/-- Forward orbit $x_{t+1} = T_t(x_t)$ of a non-autonomous discrete-time system
$T \colon \mathbb{N} \to X \to X$ starting from $x_0 \in X$. -/
def nonautoOrbit (T : ℕ → X → X) (x₀ : X) : ℕ → X :=
  Nat.rec x₀ (fun t xt ↦ T t xt)

/-- Definitional equality for `Dynamics.nonautoOrbit`. -/
lemma nonautoOrbit_def (T : ℕ → X → X) (x₀ : X) :
    nonautoOrbit T x₀ = Nat.rec x₀ (fun t xt ↦ T t xt) := rfl

/-- Initial value of a non-autonomous orbit at time $t = 0$. -/
@[simp, grind =]
lemma nonautoOrbit_zero (T : ℕ → X → X) (x₀ : X) : nonautoOrbit T x₀ 0 = x₀ := rfl

/-- One-step recursion for a non-autonomous orbit. -/
@[simp, grind =]
lemma nonautoOrbit_succ (T : ℕ → X → X) (x₀ : X) (t : ℕ) :
    nonautoOrbit T x₀ (t + 1) = T t (nonautoOrbit T x₀ t) := rfl

/-- For a time-independent map $F \colon X \to X$, the non-autonomous orbit coincides with the
iterates $F^{[t]}(x_0)$. -/
@[simp]
lemma nonautoOrbit_const (F : X → X) (x₀ : X) (t : ℕ) :
    nonautoOrbit (fun _ ↦ F) x₀ t = F^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [nonautoOrbit_succ, ih, Function.iterate_succ_apply']

/-- Predicate that $x^* \in X$ is a common fixed point of a non-autonomous family
$T \colon \mathbb{N} \to X \to X$, i.e., $T_t(x^*) = x^*$ for every $t \in \mathbb{N}$. -/
def IsNonautoFixedPt (T : ℕ → X → X) (x_star : X) : Prop :=
  ∀ t : ℕ, T t x_star = x_star

/-- Definitional equality for `Dynamics.IsNonautoFixedPt`. -/
lemma isNonautoFixedPt_def (T : ℕ → X → X) (x_star : X) :
    IsNonautoFixedPt T x_star = (∀ t : ℕ, T t x_star = x_star) := rfl

/-- Characterization of `Dynamics.IsNonautoFixedPt`. -/
lemma isNonautoFixedPt_iff {T : ℕ → X → X} {x_star : X} :
    IsNonautoFixedPt T x_star ↔ ∀ t : ℕ, T t x_star = x_star := Iff.rfl

/-- A point is a non-autonomous fixed point of the constant family $t \mapsto F$ if and only if it
is a fixed point of $F$. -/
lemma isNonautoFixedPt_const_iff {F : X → X} {x_star : X} :
    IsNonautoFixedPt (fun _ ↦ F) x_star ↔ Function.IsFixedPt F x_star := by
  simp [isNonautoFixedPt_iff, Function.IsFixedPt]

/-- Starting at a common fixed point $x^*$ of $T$, the non-autonomous orbit remains constant at
$x^*$. -/
theorem nonautoOrbit_eq_self {T : ℕ → X → X} {x_star : X} (h : IsNonautoFixedPt T x_star) (t : ℕ) :
    nonautoOrbit T x_star t = x_star := by
  induction t with
  | zero => rfl
  | succ t ih => rw [nonautoOrbit_succ, ih, h t]

end NonautoOrbits

section StabilityPredicates

variable {E : Type*} [NormedAddCommGroup E]

/-- Predicate that $x^* \in E$ is a Lyapunov-stable fixed point of a non-autonomous discrete-time
system $T \colon \mathbb{N} \to E \to E$. -/
def IsNonautoLyapunovStablePt (T : ℕ → E → E) (x_star : E) : Prop :=
  IsNonautoFixedPt T x_star ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ t : ℕ, ‖nonautoOrbit T x₀ t - x_star‖ < ε

/-- Definitional equality for `Dynamics.IsNonautoLyapunovStablePt`. -/
lemma isNonautoLyapunovStablePt_def (T : ℕ → E → E) (x_star : E) :
    IsNonautoLyapunovStablePt T x_star =
      (IsNonautoFixedPt T x_star ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
          ∀ t : ℕ, ‖nonautoOrbit T x₀ t - x_star‖ < ε) := rfl

/-- Characterization of `Dynamics.IsNonautoLyapunovStablePt`. -/
lemma isNonautoLyapunovStablePt_iff {T : ℕ → E → E} {x_star : E} :
    IsNonautoLyapunovStablePt T x_star ↔
      IsNonautoFixedPt T x_star ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
          ∀ t : ℕ, ‖nonautoOrbit T x₀ t - x_star‖ < ε := Iff.rfl

/-- Predicate that $x^* \in E$ is a locally attractive fixed point of a non-autonomous
discrete-time system $T \colon \mathbb{N} \to E \to E$. -/
def IsNonautoLocallyAttractivePt (T : ℕ → E → E) (x_star : E) : Prop :=
  IsNonautoFixedPt T x_star ∧
    ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
      Tendsto (fun t : ℕ ↦ ‖nonautoOrbit T x₀ t - x_star‖) atTop (𝓝 0)

/-- Definitional equality for `Dynamics.IsNonautoLocallyAttractivePt`. -/
lemma isNonautoLocallyAttractivePt_def (T : ℕ → E → E) (x_star : E) :
    IsNonautoLocallyAttractivePt T x_star =
      (IsNonautoFixedPt T x_star ∧
        ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
          Tendsto (fun t : ℕ ↦ ‖nonautoOrbit T x₀ t - x_star‖) atTop (𝓝 0)) := rfl

/-- Characterization of `Dynamics.IsNonautoLocallyAttractivePt`. -/
lemma isNonautoLocallyAttractivePt_iff {T : ℕ → E → E} {x_star : E} :
    IsNonautoLocallyAttractivePt T x_star ↔
      IsNonautoFixedPt T x_star ∧
        ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
          Tendsto (fun t : ℕ ↦ ‖nonautoOrbit T x₀ t - x_star‖) atTop (𝓝 0) := Iff.rfl

/-- Predicate that $x^* \in E$ is an asymptotically stable fixed point of a non-autonomous
discrete-time system $T \colon \mathbb{N} \to E \to E$. -/
def IsNonautoAsymptoticallyStablePt (T : ℕ → E → E) (x_star : E) : Prop :=
  IsNonautoLyapunovStablePt T x_star ∧ IsNonautoLocallyAttractivePt T x_star

/-- Definitional equality for `Dynamics.IsNonautoAsymptoticallyStablePt`. -/
lemma isNonautoAsymptoticallyStablePt_def (T : ℕ → E → E) (x_star : E) :
    IsNonautoAsymptoticallyStablePt T x_star =
      (IsNonautoLyapunovStablePt T x_star ∧ IsNonautoLocallyAttractivePt T x_star) := rfl

/-- Characterization of `Dynamics.IsNonautoAsymptoticallyStablePt`. -/
lemma isNonautoAsymptoticallyStablePt_iff {T : ℕ → E → E} {x_star : E} :
    IsNonautoAsymptoticallyStablePt T x_star ↔
      IsNonautoLyapunovStablePt T x_star ∧ IsNonautoLocallyAttractivePt T x_star := Iff.rfl

/-- Predicate that $x^* \in E$ is a locally exponentially stable fixed point of a non-autonomous
discrete-time system $T \colon \mathbb{N} \to E \to E$. -/
def IsNonautoLocallyExpStablePt (T : ℕ → E → E) (x_star : E) : Prop :=
  IsNonautoFixedPt T x_star ∧
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ t : ℕ, ‖nonautoOrbit T x₀ t - x_star‖ ≤ K * c ^ t * ‖x₀ - x_star‖

/-- Definitional equality for `Dynamics.IsNonautoLocallyExpStablePt`. -/
lemma isNonautoLocallyExpStablePt_def (T : ℕ → E → E) (x_star : E) :
    IsNonautoLocallyExpStablePt T x_star =
      (IsNonautoFixedPt T x_star ∧
        ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
          ∀ x₀, ‖x₀ - x_star‖ < δ →
            ∀ t : ℕ, ‖nonautoOrbit T x₀ t - x_star‖ ≤ K * c ^ t * ‖x₀ - x_star‖) := rfl

/-- Characterization of `Dynamics.IsNonautoLocallyExpStablePt`. -/
lemma isNonautoLocallyExpStablePt_iff {T : ℕ → E → E} {x_star : E} :
    IsNonautoLocallyExpStablePt T x_star ↔
      IsNonautoFixedPt T x_star ∧
        ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
          ∀ x₀, ‖x₀ - x_star‖ < δ →
            ∀ t : ℕ, ‖nonautoOrbit T x₀ t - x_star‖ ≤ K * c ^ t * ‖x₀ - x_star‖ := Iff.rfl

/-- Local exponential stability implies Lyapunov stability for a non-autonomous discrete system. -/
theorem IsNonautoLocallyExpStablePt.isNonautoLyapunovStablePt {T : ℕ → E → E} {x_star : E}
    (h : IsNonautoLocallyExpStablePt T x_star) : IsNonautoLyapunovStablePt T x_star := by
  rcases h with ⟨hfp, δ, hδ, K, hK, c, ⟨hc0, hc1⟩, hbound⟩
  refine ⟨hfp, fun ε hε ↦ ⟨min δ (ε / K), lt_min hδ (div_pos hε hK), fun x₀ hx₀ t ↦ ?_⟩⟩
  have hltδ : ‖x₀ - x_star‖ < δ := lt_of_lt_of_le hx₀ (min_le_left _ _)
  have hltε : ‖x₀ - x_star‖ < ε / K := lt_of_lt_of_le hx₀ (min_le_right _ _)
  have hct : c ^ t ≤ 1 := pow_le_one₀ hc0 hc1.le
  calc ‖nonautoOrbit T x₀ t - x_star‖
      ≤ K * c ^ t * ‖x₀ - x_star‖ := hbound x₀ hltδ t
    _ ≤ K * 1 * ‖x₀ - x_star‖ := by gcongr
    _ = K * ‖x₀ - x_star‖ := by ring
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hltε hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Local exponential stability implies local attractivity for a non-autonomous discrete system. -/
theorem IsNonautoLocallyExpStablePt.isNonautoLocallyAttractivePt {T : ℕ → E → E} {x_star : E}
    (h : IsNonautoLocallyExpStablePt T x_star) : IsNonautoLocallyAttractivePt T x_star := by
  rcases h with ⟨hfp, δ, hδ, K, _, c, ⟨hc0, hc1⟩, hbound⟩
  refine ⟨hfp, δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hlim : Tendsto (fun t : ℕ ↦ (K * ‖x₀ - x_star‖) * c ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul (K * ‖x₀ - x_star‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hlim
  calc ‖nonautoOrbit T x₀ t - x_star‖
      ≤ K * c ^ t * ‖x₀ - x_star‖ := hbound x₀ hx₀ t
    _ = (K * ‖x₀ - x_star‖) * c ^ t := by ring

/-- Local exponential stability implies asymptotic stability for a non-autonomous discrete
system. -/
theorem IsNonautoLocallyExpStablePt.isNonautoAsymptoticallyStablePt {T : ℕ → E → E} {x_star : E}
    (h : IsNonautoLocallyExpStablePt T x_star) : IsNonautoAsymptoticallyStablePt T x_star :=
  ⟨h.isNonautoLyapunovStablePt, h.isNonautoLocallyAttractivePt⟩

/-- Predicate that $x^* \in E$ is a Lyapunov-stable fixed point of an autonomous discrete-time
map $F \colon E \to E$. -/
def IsLyapunovStablePt (F : E → E) (x_star : E) : Prop :=
  Function.IsFixedPt F x_star ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ t : ℕ, ‖F^[t] x₀ - x_star‖ < ε

/-- Definitional equality for `Dynamics.IsLyapunovStablePt`. -/
lemma isLyapunovStablePt_def (F : E → E) (x_star : E) :
    IsLyapunovStablePt F x_star =
      (Function.IsFixedPt F x_star ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ t : ℕ, ‖F^[t] x₀ - x_star‖ < ε) := rfl

/-- Characterization of `Dynamics.IsLyapunovStablePt`. -/
lemma isLyapunovStablePt_iff {F : E → E} {x_star : E} :
    IsLyapunovStablePt F x_star ↔
      Function.IsFixedPt F x_star ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ t : ℕ, ‖F^[t] x₀ - x_star‖ < ε := Iff.rfl

/-- Predicate that $x^* \in E$ is a locally attractive fixed point of $F \colon E \to E$. -/
def IsLocallyAttractivePt (F : E → E) (x_star : E) : Prop :=
  Function.IsFixedPt F x_star ∧
    ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
      Tendsto (fun t : ℕ ↦ ‖F^[t] x₀ - x_star‖) atTop (𝓝 0)

/-- Definitional equality for `Dynamics.IsLocallyAttractivePt`. -/
lemma isLocallyAttractivePt_def (F : E → E) (x_star : E) :
    IsLocallyAttractivePt F x_star =
      (Function.IsFixedPt F x_star ∧
        ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
          Tendsto (fun t : ℕ ↦ ‖F^[t] x₀ - x_star‖) atTop (𝓝 0)) := rfl

/-- Characterization of `Dynamics.IsLocallyAttractivePt`. -/
lemma isLocallyAttractivePt_iff {F : E → E} {x_star : E} :
    IsLocallyAttractivePt F x_star ↔
      Function.IsFixedPt F x_star ∧
        ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
          Tendsto (fun t : ℕ ↦ ‖F^[t] x₀ - x_star‖) atTop (𝓝 0) := Iff.rfl

/-- Local attractivity yields convergence of orbits $F^{[t]}(x_0) \to x^*$ in the norm topology. -/
theorem IsLocallyAttractivePt.tendsto_atTop {F : E → E} {x_star : E}
    (h : IsLocallyAttractivePt F x_star) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ → Tendsto (fun t : ℕ ↦ F^[t] x₀) atTop (𝓝 x_star) := by
  rcases h with ⟨_, δ, hδ, hconv⟩
  exact ⟨δ, hδ, fun x₀ hx₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (hconv x₀ hx₀)⟩

/-- Predicate that $x^* \in E$ is an asymptotically stable fixed point of $F \colon E \to E$:
both Lyapunov stable and locally attractive. -/
def IsAsymptoticallyStablePt (F : E → E) (x_star : E) : Prop :=
  IsLyapunovStablePt F x_star ∧ IsLocallyAttractivePt F x_star

/-- Definitional equality for `Dynamics.IsAsymptoticallyStablePt`. -/
lemma isAsymptoticallyStablePt_def (F : E → E) (x_star : E) :
    IsAsymptoticallyStablePt F x_star =
      (IsLyapunovStablePt F x_star ∧ IsLocallyAttractivePt F x_star) := rfl

/-- Characterization of `Dynamics.IsAsymptoticallyStablePt`. -/
lemma isAsymptoticallyStablePt_iff {F : E → E} {x_star : E} :
    IsAsymptoticallyStablePt F x_star ↔
      IsLyapunovStablePt F x_star ∧ IsLocallyAttractivePt F x_star := Iff.rfl

/-- Predicate that $x^* \in E$ is a locally exponentially stable fixed point of $F \colon E \to E$:
there exist $\delta > 0$, $K > 0$, and $c \in [0, 1)$ such that
$\|F^{[t]}(x_0) - x^*\| \le K c^t \|x_0 - x^*\|$ whenever $\|x_0 - x^*\| < \delta$. -/
def IsLocallyExpStablePt (F : E → E) (x_star : E) : Prop :=
  Function.IsFixedPt F x_star ∧
    ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ t : ℕ, ‖F^[t] x₀ - x_star‖ ≤ K * c ^ t * ‖x₀ - x_star‖

/-- Definitional equality for `Dynamics.IsLocallyExpStablePt`. -/
lemma isLocallyExpStablePt_def (F : E → E) (x_star : E) :
    IsLocallyExpStablePt F x_star =
      (Function.IsFixedPt F x_star ∧
        ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
          ∀ x₀, ‖x₀ - x_star‖ < δ →
            ∀ t : ℕ, ‖F^[t] x₀ - x_star‖ ≤ K * c ^ t * ‖x₀ - x_star‖) := rfl

/-- Characterization of `Dynamics.IsLocallyExpStablePt`. -/
lemma isLocallyExpStablePt_iff {F : E → E} {x_star : E} :
    IsLocallyExpStablePt F x_star ↔
      Function.IsFixedPt F x_star ∧
        ∃ δ > 0, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
          ∀ x₀, ‖x₀ - x_star‖ < δ →
            ∀ t : ℕ, ‖F^[t] x₀ - x_star‖ ≤ K * c ^ t * ‖x₀ - x_star‖ := Iff.rfl

/-- Equivalence between non-autonomous Lyapunov stability for the constant family $t \mapsto F$
and autonomous Lyapunov stability of $F$. -/
lemma isNonautoLyapunovStablePt_const_iff {F : E → E} {x_star : E} :
    IsNonautoLyapunovStablePt (fun _ ↦ F) x_star ↔ IsLyapunovStablePt F x_star := by
  simp [isNonautoLyapunovStablePt_iff, isLyapunovStablePt_iff, isNonautoFixedPt_const_iff]

/-- Equivalence between non-autonomous local attractivity for $t \mapsto F$ and autonomous local
attractivity of $F$. -/
lemma isNonautoLocallyAttractivePt_const_iff {F : E → E} {x_star : E} :
    IsNonautoLocallyAttractivePt (fun _ ↦ F) x_star ↔ IsLocallyAttractivePt F x_star := by
  simp [isNonautoLocallyAttractivePt_iff, isLocallyAttractivePt_iff, isNonautoFixedPt_const_iff]

/-- Equivalence between non-autonomous asymptotic stability for $t \mapsto F$ and autonomous
asymptotic stability of $F$. -/
lemma isNonautoAsymptoticallyStablePt_const_iff {F : E → E} {x_star : E} :
    IsNonautoAsymptoticallyStablePt (fun _ ↦ F) x_star ↔ IsAsymptoticallyStablePt F x_star := by
  simp [isNonautoAsymptoticallyStablePt_iff, isAsymptoticallyStablePt_iff,
    isNonautoLyapunovStablePt_const_iff, isNonautoLocallyAttractivePt_const_iff]

/-- Equivalence between non-autonomous local exponential stability for $t \mapsto F$ and
autonomous local exponential stability of $F$. -/
lemma isNonautoLocallyExpStablePt_const_iff {F : E → E} {x_star : E} :
    IsNonautoLocallyExpStablePt (fun _ ↦ F) x_star ↔ IsLocallyExpStablePt F x_star := by
  simp [isNonautoLocallyExpStablePt_iff, isLocallyExpStablePt_iff, isNonautoFixedPt_const_iff]

/-- Every locally exponentially stable fixed point is Lyapunov stable. -/
theorem IsLocallyExpStablePt.isLyapunovStablePt {F : E → E} {x_star : E}
    (h : IsLocallyExpStablePt F x_star) : IsLyapunovStablePt F x_star :=
  isNonautoLyapunovStablePt_const_iff.mp
    (isNonautoLocallyExpStablePt_const_iff.mpr h).isNonautoLyapunovStablePt

/-- Every locally exponentially stable fixed point is locally attractive. -/
theorem IsLocallyExpStablePt.isLocallyAttractivePt {F : E → E} {x_star : E}
    (h : IsLocallyExpStablePt F x_star) : IsLocallyAttractivePt F x_star :=
  isNonautoLocallyAttractivePt_const_iff.mp
    (isNonautoLocallyExpStablePt_const_iff.mpr h).isNonautoLocallyAttractivePt

/-- Every locally exponentially stable fixed point is asymptotically stable. -/
theorem IsLocallyExpStablePt.isAsymptoticallyStablePt {F : E → E} {x_star : E}
    (h : IsLocallyExpStablePt F x_star) : IsAsymptoticallyStablePt F x_star :=
  ⟨h.isLyapunovStablePt, h.isLocallyAttractivePt⟩

/-- Every locally exponentially stable fixed point attracts all sufficiently close orbits in the
norm topology. -/
theorem IsLocallyExpStablePt.tendsto_atTop {F : E → E} {x_star : E}
    (h : IsLocallyExpStablePt F x_star) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ → Tendsto (fun t : ℕ ↦ F^[t] x₀) atTop (𝓝 x_star) :=
  h.isLocallyAttractivePt.tendsto_atTop

end StabilityPredicates

section ConjugationInvariance

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma isLocallyExpStablePt_of_conj (e : E ≃L[ℝ] G) {F : E → E} {x_star : E}
    (h : IsLocallyExpStablePt (fun y ↦ e (F (e.symm y))) (e x_star)) :
    IsLocallyExpStablePt F x_star := by
  rcases h with ⟨hfp, δ, hδ, K, hK, c, ⟨hc0, hc1⟩, hbound⟩
  have hfpF : Function.IsFixedPt F x_star := by
    apply e.injective
    simpa [Function.IsFixedPt] using hfp
  let M₁ : ℝ := ‖(e : E →L[ℝ] G)‖ + 1
  let M₂ : ℝ := ‖(e.symm : G →L[ℝ] E)‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  have hiter : ∀ (t : ℕ) (x : E), (fun y ↦ e (F (e.symm y)))^[t] (e x) = e (F^[t] x) := by
    intro t x
    induction t with
    | zero => rfl
    | succ t ih => simp [Function.iterate_succ_apply', ih]
  refine ⟨hfpF, δ / M₁, div_pos hδ hM₁, M₂ * K * M₁, by positivity, c, ⟨hc0, hc1⟩,
    fun x₀ hx₀ t ↦ ?_⟩
  have hy_norm : ‖e x₀ - e x_star‖ ≤ M₁ * ‖x₀ - x_star‖ := by
    calc ‖e x₀ - e x_star‖
        = ‖(e : E →L[ℝ] G) (x₀ - x_star)‖ := by rw [← map_sub]; rfl
      _ ≤ ‖(e : E →L[ℝ] G)‖ * ‖x₀ - x_star‖ := (e : E →L[ℝ] G).le_opNorm _
      _ ≤ M₁ * ‖x₀ - x_star‖ := by gcongr; linarith
  have hy_lt : ‖e x₀ - e x_star‖ < δ := by
    calc ‖e x₀ - e x_star‖
        ≤ M₁ * ‖x₀ - x_star‖ := hy_norm
      _ < M₁ * (δ / M₁) := mul_lt_mul_of_pos_left hx₀ hM₁
      _ = δ := mul_div_cancel₀ δ hM₁.ne'
  have hstep := hbound (e x₀) hy_lt t
  rw [hiter t x₀] at hstep
  calc ‖F^[t] x₀ - x_star‖
      = ‖(e.symm : G →L[ℝ] E) (e (F^[t] x₀) - e x_star)‖ := by
          rw [← map_sub]; simp
    _ ≤ ‖(e.symm : G →L[ℝ] E)‖ * ‖e (F^[t] x₀) - e x_star‖ := (e.symm : G →L[ℝ] E).le_opNorm _
    _ ≤ M₂ * ‖e (F^[t] x₀) - e x_star‖ := by gcongr; linarith
    _ ≤ M₂ * (K * c ^ t * ‖e x₀ - e x_star‖) := mul_le_mul_of_nonneg_left hstep hM₂.le
    _ ≤ M₂ * (K * c ^ t * (M₁ * ‖x₀ - x_star‖)) := by
          have hc_nn : 0 ≤ c ^ t := pow_nonneg hc0 t
          gcongr
    _ = M₂ * K * M₁ * c ^ t * ‖x₀ - x_star‖ := by ring

/-- Local exponential stability is invariant under conjugation by a continuous linear isomorphism
$e \colon E \simeq_L G$. -/
theorem isLocallyExpStablePt_conj_iff (e : E ≃L[ℝ] G) (F : E → E) (x_star : E) :
    IsLocallyExpStablePt (fun y ↦ e (F (e.symm y))) (e x_star) ↔
      IsLocallyExpStablePt F x_star := by
  refine ⟨isLocallyExpStablePt_of_conj e, fun h ↦ ?_⟩
  have h' : IsLocallyExpStablePt (fun x ↦ e.symm (e (F (e.symm (e x))))) (e.symm (e x_star)) := by
    simpa using h
  exact isLocallyExpStablePt_of_conj e.symm h'

end ConjugationInvariance

/-! ### Section 2: Operator-norm contraction linearization theorem -/

section NormContractionLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Operator-Norm Contraction Linearization Theorem.** If $F \colon E \to E$ is $C^1$ at a fixed
point $x^* \in E$ with $\|\mathrm{d}F_{x^*}\| < 1$, then for every $r > 0$ with
$B(x^*, r) \subseteq M$, there exist $\varepsilon \in (0, r]$ and $c \in [0, 1)$ such that $F$
maps $B(x^*, \varepsilon)$ into itself, is $c$-Lipschitz on $B(x^*, \varepsilon)$, and every
orbit starting in $B(x^*, \varepsilon)$ stays in $M$ with exponential contraction
$\|F^{[t]}(x_0) - x^*\| \le c^t \|x_0 - x^*\|$. -/
theorem exists_contraction_ball_of_norm_fderiv_lt_one {F : E → E} {M : Set E}
    {x_star : E} {r : ℝ} (hr : 0 < r) (hM : Metric.ball x_star r ⊆ M)
    (hfp : Function.IsFixedPt F x_star) (hC1 : ContDiffAt ℝ 1 F x_star)
    (hnorm : ‖fderiv ℝ F x_star‖ < 1) :
    ∃ ε ∈ Set.Ioc 0 r, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      Set.MapsTo F (Metric.ball x_star ε) (Metric.ball x_star ε) ∧
      LipschitzOnWith (Real.toNNReal c) F (Metric.ball x_star ε) ∧
      (∀ x₀, ‖x₀ - x_star‖ < ε → ∀ t : ℕ,
        F^[t] x₀ ∈ M ∧ ‖F^[t] x₀ - x_star‖ ≤ c ^ t * ‖x₀ - x_star‖) := by
  let c : ℝ := (‖fderiv ℝ F x_star‖ + 1) / 2
  have hc_gt : ‖fderiv ℝ F x_star‖ < c := by dsimp [c]; linarith
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [norm_nonneg (fderiv ℝ F x_star)]
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hdiff_ev : ∀ᶠ x in 𝓝 x_star, DifferentiableAt ℝ F x :=
    (hC1.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt_one
  have hcont_norm : ContinuousAt (fun x ↦ ‖fderiv ℝ F x‖) x_star :=
    (hC1.continuousAt_fderiv (by simp)).norm
  have hnorm_ev : ∀ᶠ x in 𝓝 x_star, ‖fderiv ℝ F x‖ < c :=
    hcont_norm.eventually (Iio_mem_nhds hc_gt)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hdiff_ev.and hnorm_ev)
  let ε : ℝ := min ε₀ r
  have hε_pos : 0 < ε := lt_min hε₀_pos hr
  have hε_le : ε ≤ r := min_le_right _ _
  have hball_sub_ε₀ : Metric.ball x_star ε ⊆ Metric.ball x_star ε₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_sub_M : Metric.ball x_star ε ⊆ M :=
    (Metric.ball_subset_ball hε_le).trans hM
  have hlip : LipschitzOnWith (Real.toNNReal c) F (Metric.ball x_star ε) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hε₀ (hball_sub_ε₀ hx)).1)
      (fun x hx ↦ ?_)
      (convex_ball x_star ε)
    have hle : ‖fderiv ℝ F x‖ ≤ c := (hε₀ (hball_sub_ε₀ hx)).2.le
    exact_mod_cast
      (by rwa [Real.coe_toNNReal c hc0] : (‖fderiv ℝ F x‖₊ : ℝ) ≤ (Real.toNNReal c : ℝ))
  have hstep : ∀ x ∈ Metric.ball x_star ε, ‖F x - x_star‖ ≤ c * ‖x - x_star‖ := by
    intro x hx
    have hdist := hlip.dist_le_mul x hx x_star (Metric.mem_ball_self hε_pos)
    rw [hfp.eq, Real.coe_toNNReal c hc0, dist_eq_norm, dist_eq_norm] at hdist
    exact hdist
  have hmaps : Set.MapsTo F (Metric.ball x_star ε) (Metric.ball x_star ε) := by
    intro x hx
    have hmem_x : x ∈ Metric.ball x_star ε := hx
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    calc ‖F x - x_star‖
        ≤ c * ‖x - x_star‖ := hstep x hmem_x
      _ ≤ 1 * ‖x - x_star‖ := mul_le_mul_of_nonneg_right hc1.le (norm_nonneg _)
      _ = ‖x - x_star‖ := one_mul _
      _ < ε := hx
  refine ⟨ε, ⟨hε_pos, hε_le⟩, c, ⟨hc0, hc1⟩, hmaps, hlip, fun x₀ hx₀ t ↦ ?_⟩
  have hx₀_mem : x₀ ∈ Metric.ball x_star ε := by rwa [Metric.mem_ball, dist_eq_norm]
  have hmem_ball : ∀ k : ℕ, F^[k] x₀ ∈ Metric.ball x_star ε := fun k ↦
    hmaps.iterate k hx₀_mem
  refine ⟨hball_sub_M (hmem_ball t), ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc ‖F (F^[t] x₀) - x_star‖
        ≤ c * ‖F^[t] x₀ - x_star‖ := hstep _ (hmem_ball t)
      _ ≤ c * (c ^ t * ‖x₀ - x_star‖) := mul_le_mul_of_nonneg_left ih hc0
      _ = c * c ^ t * ‖x₀ - x_star‖ := (mul_assoc _ _ _).symm

/-- **Closed-Ball Operator-Norm Contraction Corollary.** Under the hypotheses of
`exists_contraction_ball_of_norm_fderiv_lt_one`, there exist $\rho \in (0, r)$ and $c \in [0, 1)$
such that $F$ is a $c$-contraction mapping $\overline{B}(x^*, \rho)$ into itself inside $M$. -/
theorem exists_closedBall_contraction_of_norm_fderiv_lt_one {F : E → E} {M : Set E}
    {x_star : E} {r : ℝ} (hr : 0 < r) (hM : Metric.ball x_star r ⊆ M)
    (hfp : Function.IsFixedPt F x_star) (hC1 : ContDiffAt ℝ 1 F x_star)
    (hnorm : ‖fderiv ℝ F x_star‖ < 1) :
    ∃ ρ ∈ Set.Ioo 0 r, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      Set.MapsTo F (Metric.closedBall x_star ρ) (Metric.closedBall x_star ρ) ∧
      LipschitzOnWith (Real.toNNReal c) F (Metric.closedBall x_star ρ) ∧
      Metric.closedBall x_star ρ ⊆ M := by
  obtain ⟨ε, ⟨hε_pos, hε_le⟩, c, ⟨hc0, hc1⟩, _, hlip, _⟩ :=
    exists_contraction_ball_of_norm_fderiv_lt_one hr hM hfp hC1 hnorm
  let ρ : ℝ := ε / 2
  have hρ_pos : 0 < ρ := half_pos hε_pos
  have hρ_lt_ε : ρ < ε := half_lt_self hε_pos
  have hcb_sub : Metric.closedBall x_star ρ ⊆ Metric.ball x_star ε :=
    Metric.closedBall_subset_ball hρ_lt_ε
  have hlip_cb : LipschitzOnWith (Real.toNNReal c) F (Metric.closedBall x_star ρ) :=
    hlip.mono hcb_sub
  refine ⟨ρ, ⟨hρ_pos, lt_of_lt_of_le hρ_lt_ε hε_le⟩, c, ⟨hc0, hc1⟩, ?_, hlip_cb,
    hcb_sub.trans ((Metric.ball_subset_ball hε_le).trans hM)⟩
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  have hdist := hlip_cb.dist_le_mul x hx x_star (Metric.mem_closedBall_self hρ_pos.le)
  rw [hfp.eq, Real.coe_toNNReal c hc0] at hdist
  calc dist (F x) x_star
      ≤ c * dist x x_star := hdist
    _ ≤ 1 * ρ := mul_le_mul hc1.le hx dist_nonneg zero_le_one
    _ = ρ := one_mul ρ

/-- A $C^1$ fixed point with $\|\mathrm{d}F_{x^*}\| < 1$ is locally exponentially stable. -/
theorem isLocallyExpStablePt_of_norm_fderiv_lt_one {F : E → E} {x_star : E}
    (hfp : Function.IsFixedPt F x_star) (hC1 : ContDiffAt ℝ 1 F x_star)
    (hnorm : ‖fderiv ℝ F x_star‖ < 1) :
    IsLocallyExpStablePt F x_star := by
  obtain ⟨ε, ⟨hε_pos, _⟩, c, hc, _, _, hiter⟩ :=
    exists_contraction_ball_of_norm_fderiv_lt_one (r := 1) (M := Set.univ)
      zero_lt_one (Set.subset_univ _) hfp hC1 hnorm
  refine ⟨hfp, ε, hε_pos, 1, zero_lt_one, c, hc, fun x₀ hx₀ t ↦ ?_⟩
  simpa only [one_mul] using (hiter x₀ hx₀ t).2

/-- A $C^1$ fixed point with $\|\mathrm{d}F_{x^*}\| < 1$ is asymptotically stable. -/
theorem isAsymptoticallyStablePt_of_norm_fderiv_lt_one {F : E → E} {x_star : E}
    (hfp : Function.IsFixedPt F x_star) (hC1 : ContDiffAt ℝ 1 F x_star)
    (hnorm : ‖fderiv ℝ F x_star‖ < 1) :
    IsAsymptoticallyStablePt F x_star :=
  (isLocallyExpStablePt_of_norm_fderiv_lt_one hfp hC1 hnorm).isAsymptoticallyStablePt

end NormContractionLinearization

/-! ### Section 3: Stein adapted linear isomorphism and spectral-radius linearization -/

section SteinRenorming

private lemma posDef_quadratic_bounds {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    ∃ μ β : ℝ, 0 < μ ∧ 0 < β ∧
      ∀ x : Fin d → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) ∧ x ⬝ᵥ (H *ᵥ x) ≤ β * (x ⬝ᵥ x) := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.1.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hH.1.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1.spectral_theorem
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.1.eigenvalues
  let β : ℝ := Finset.univ.sup' Finset.univ_nonempty hH.1.eigenvalues
  have hμ_pos : 0 < μ := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ hH.eigenvalues_pos i
  have hβ_pos : 0 < β :=
    lt_of_lt_of_le (hH.eigenvalues_pos 0) (Finset.le_sup' hH.1.eigenvalues (Finset.mem_univ 0))
  refine ⟨μ, β, hμ_pos, hβ_pos, fun x ↦ ?_⟩
  let y : Fin d → ℝ := Uᵀ *ᵥ x
  have hquad : x ⬝ᵥ (H *ᵥ x) = ∑ i : Fin d, hH.1.eigenvalues i * y i ^ 2 := by
    calc x ⬝ᵥ (H *ᵥ x)
        = x ⬝ᵥ ((U * Matrix.diagonal hH.1.eigenvalues * Uᵀ) *ᵥ x) := by nth_rw 1 [hspec]
      _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal hH.1.eigenvalues *ᵥ y)) := by
          dsimp only [y]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (Uᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal hH.1.eigenvalues *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : Fin d, y i * (hH.1.eigenvalues i * y i) := by
          simp [y, dotProduct, Matrix.mulVec_diagonal]
      _ = ∑ i : Fin d, hH.1.eigenvalues i * y i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm : x ⬝ᵥ x = ∑ i : Fin d, y i ^ 2 := by
    calc x ⬝ᵥ x
        = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hU_mul, Matrix.one_mulVec]
      _ = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : Fin d, y i ^ 2 := by simp [y, dotProduct, sq]
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Finset.le_sup' hH.1.eigenvalues (Finset.mem_univ i))
      (sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Stein Adapted Linear-Isomorphism Contraction Lemma.** For every discrete-time attracting
continuous linear endomorphism $L \colon E \to E$ on a finite-dimensional real normed space $E$,
there exists a continuous linear isomorphism
$S \colon E \simeq_L \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ (\dim_{\mathbb{R}} E))$
such that $\|S \circ L \circ S^{-1}\| < 1$. -/
theorem exists_steinEquiv_norm_conj_lt_one (L : E →L[ℝ] E)
    (hL : IsDiscreteAttracting L.toLinearMap) :
    ∃ S : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ‖(S : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∘L L ∘L
        (S.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ < 1 := by
  set d : ℕ := Module.finrank ℝ E
  let e₀ : E ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun
  by_cases hd : d = 0
  · let S : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (e₀.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm).toContinuousLinearEquiv
    refine ⟨S, ?_⟩
    have : IsEmpty (Fin d) := hd ▸ Fin.isEmpty
    have hzero :
        (S : E →L[ℝ] EuclideanSpace ℝ (Fin d)) ∘L L ∘L
          (S.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact zero_lt_one
  · have : NeZero d := ⟨hd⟩
    let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' (e₀.conj L.toLinearMap)
    have htoLinA : A.mulVecLin = e₀.conj L.toLinearMap := LinearMap.mulVecLin_toMatrix' _
    have hSchur : A.IsSchurStable := by
      rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
      intro μ hμ
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map,
        Polynomial.eval_map] at hμ
      have haeval : Polynomial.aeval μ A.charpoly = 0 := by
        rw [Polynomial.aeval_def]
        simpa [show algebraMap ℝ ℂ = Complex.ofRealHom from RingHom.ext fun _ ↦ rfl] using hμ
      have hchar : A.charpoly = L.toLinearMap.charpoly := by
        rw [← Matrix.charpoly_mulVecLin A, htoLinA, LinearEquiv.charpoly_conj]
      rw [hchar, ← mem_complexifiedSpectrum_iff_aeval_charpoly] at haeval
      exact hL μ haeval
    obtain ⟨P, Q, hP, hQ, hPQ⟩ :=
      Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hSchur
    let U : Matrix (Fin d) (Fin d) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    have hU_mul_t : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
    have hUt_mul : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
    let ds : Fin d → ℝ := fun i ↦ Real.sqrt (hP.1.eigenvalues i)
    have hds_pos : ∀ i : Fin d, 0 < ds i := fun i ↦ Real.sqrt_pos.mpr (hP.eigenvalues_pos i)
    let R : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ds * Uᵀ
    let Rinv : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal (fun i ↦ (ds i)⁻¹)
    have hRtR : Rᵀ * R = P := by
      have hspec : P = U * Matrix.diagonal hP.1.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1.spectral_theorem
      have hds_sq : (fun i ↦ ds i * ds i) = hP.1.eigenvalues := funext fun i ↦
        Real.mul_self_sqrt (hP.eigenvalues_pos i).le
      rw [hspec]
      calc Rᵀ * R
          = (U * Matrix.diagonal ds) * (Matrix.diagonal ds * Uᵀ) := by
              simp [R, Matrix.transpose_mul]
        _ = U * (Matrix.diagonal ds * Matrix.diagonal ds) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal hP.1.eigenvalues * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal, hds_sq]
    have hR_Rinv : R * Rinv = 1 := by
      calc R * Rinv
          = Matrix.diagonal ds * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (ds i)⁻¹) := by
              simp only [R, Rinv, Matrix.mul_assoc]
        _ = Matrix.diagonal ds * Matrix.diagonal (fun i ↦ (ds i)⁻¹) := by
              rw [hUt_mul, Matrix.mul_one]
        _ = Matrix.diagonal (fun i ↦ ds i * (ds i)⁻¹) := Matrix.diagonal_mul_diagonal _ _
        _ = 1 := by simp [fun i ↦ mul_inv_cancel₀ (hds_pos i).ne']
    have hRinv_R : Rinv * R = 1 := by
      calc Rinv * R
          = U * (Matrix.diagonal (fun i ↦ (ds i)⁻¹) * Matrix.diagonal ds) * Uᵀ := by
              simp only [R, Rinv, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ (ds i)⁻¹ * ds i) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
        _ = U * 1 * Uᵀ := by simp [fun i ↦ inv_mul_cancel₀ (hds_pos i).ne']
        _ = 1 := by rw [Matrix.mul_one, hU_mul_t]
    let eR : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      LinearEquiv.ofLinearMap R.mulVecLin Rinv.mulVecLin
        (by rw [← Matrix.mulVecLin_mul, hR_Rinv, Matrix.mulVecLin_one])
        (by rw [← Matrix.mulVecLin_mul, hRinv_R, Matrix.mulVecLin_one])
    let TP : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      eR.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
    let S : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (e₀.trans TP).toContinuousLinearEquiv
    have hTP_norm_sq : ∀ x : Fin d → ℝ, ‖TP x‖ ^ 2 = x ⬝ᵥ (P *ᵥ x) := fun x ↦ by
      have hsq : ‖TP x‖ ^ 2 = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
        simpa [TP, eR, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (TP x)
      calc ‖TP x‖ ^ 2
          = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := hsq
        _ = (Rᵀᵀ *ᵥ x) ⬝ᵥ (R *ᵥ x) := by rw [Matrix.transpose_transpose]
        _ = (x ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ x) := by rw [Matrix.mulVec_transpose]
        _ = x ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ x)) := (Matrix.dotProduct_mulVec x Rᵀ (R *ᵥ x)).symm
        _ = x ⬝ᵥ ((Rᵀ * R) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ (P *ᵥ x) := by rw [hRtR]
    obtain ⟨_, β, _, hβ_pos, hP_bds⟩ := posDef_quadratic_bounds hP
    obtain ⟨μ, _, hμ_pos, _, hQ_bds⟩ := posDef_quadratic_bounds hQ
    let Mconj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (S : E →L[ℝ] EuclideanSpace ℝ (Fin d)) ∘L L ∘L
        (S.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    have hMconj_apply : ∀ u : EuclideanSpace ℝ (Fin d), Mconj u = TP (A *ᵥ TP.symm u) := fun u ↦ by
      have hconj : e₀ (L (e₀.symm (TP.symm u))) = A *ᵥ TP.symm u := by
        simpa [LinearEquiv.conj_apply, Matrix.mulVecLin_apply] using
          LinearMap.congr_fun htoLinA.symm (TP.symm u)
      simpa [Mconj, S, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.coe_toContinuousLinearEquiv_symm'] using congrArg TP hconj
    let η : ℝ := μ / β
    have hη_pos : 0 < η := div_pos hμ_pos hβ_pos
    have hstep_sq : ∀ u : EuclideanSpace ℝ (Fin d),
        ‖Mconj u‖ ^ 2 ≤ (1 - η) * ‖u‖ ^ 2 := fun u ↦ by
      let x : Fin d → ℝ := TP.symm u
      have hu_sq : ‖u‖ ^ 2 = x ⬝ᵥ (P *ᵥ x) := by
        simpa [x] using hTP_norm_sq x
      have hdiff := Matrix.dotProduct_steinLinearMap_mulVec A P x
      rw [hPQ] at hdiff
      have hQ_ge : η * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) := by
        calc η * (x ⬝ᵥ (P *ᵥ x))
            ≤ η * (β * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hP_bds x).2 hη_pos.le
          _ = μ * (x ⬝ᵥ x) := by dsimp [η]; field_simp [hβ_pos.ne']
          _ ≤ x ⬝ᵥ (Q *ᵥ x) := (hQ_bds x).1
      rw [hMconj_apply u, hTP_norm_sq (A *ᵥ x), hu_sq]
      linarith
    have h1mη_nonneg : 0 ≤ 1 - η := by
      let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
      have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
      have h := hstep_sq u₀
      rw [hu₀_norm, one_pow, mul_one] at h
      exact le_trans (sq_nonneg _) h
    let c : ℝ := Real.sqrt (1 - η)
    have hc_lt : c < 1 := by
      calc c = Real.sqrt (1 - η) := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1mη_nonneg (by linarith)
        _ = 1 := Real.sqrt_one
    have hop : ‖Mconj‖ ≤ c := by
      refine ContinuousLinearMap.opNorm_le_bound Mconj (Real.sqrt_nonneg _) fun u ↦ ?_
      have hsq : ‖Mconj u‖ ^ 2 ≤ (c * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mη_nonneg]
        exact hstep_sq u
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
    exact ⟨S, lt_of_le_of_lt hop hc_lt⟩

/-- **Adapted Stein Contraction Ball Theorem.** If $x^*$ is a $C^1$ discrete-time attracting fixed
point of $F \colon E \to E$ on a finite-dimensional real normed space $E$, then for every $r > 0$
there exist a continuous linear isomorphism
$S \colon E \simeq_L \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ (\dim_{\mathbb{R}} E))$,
a radius $\rho > 0$, and a rate $c \in [0, 1)$ such that the conjugated map $S \circ F \circ S^{-1}$
is a $c$-contraction mapping $\overline{B}(S(x^*), \rho)$ into itself and
$S^{-1}(\overline{B}(S(x^*), \rho)) \subseteq B(x^*, r)$. -/
theorem IsDiscreteAttractingPt.exists_stein_contraction_ball {F : E → E} {x_star : E}
    (hatt : IsDiscreteAttractingPt F x_star) (hC1 : ContDiffAt ℝ 1 F x_star)
    {r : ℝ} (hr : 0 < r) :
    ∃ (S : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (ρ c : ℝ),
      0 < ρ ∧ c ∈ Set.Ico (0 : ℝ) 1 ∧
      Set.MapsTo (fun y ↦ S (F (S.symm y)))
        (Metric.closedBall (S x_star) ρ) (Metric.closedBall (S x_star) ρ) ∧
      LipschitzOnWith (Real.toNNReal c) (fun y ↦ S (F (S.symm y)))
        (Metric.closedBall (S x_star) ρ) ∧
      S.symm '' Metric.closedBall (S x_star) ρ ⊆ Metric.ball x_star r := by
  obtain ⟨S, hS_norm⟩ :=
    exists_steinEquiv_norm_conj_lt_one (fderiv ℝ F x_star) hatt.isDiscreteAttracting
  let Fhat : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun y ↦ S (F (S.symm y))
  have hfp_hat : Function.IsFixedPt Fhat (S x_star) := by
    simp [Fhat, Function.IsFixedPt, hatt.isFixedPt.eq]
  have hC1_hat : ContDiffAt ℝ 1 Fhat (S x_star) := by
    have h1 : ContDiffAt ℝ 1 (fun y ↦ F (S.symm y)) (S x_star) := by
      have hF : ContDiffAt ℝ 1 F (S.symm (S x_star)) := by simpa using hC1
      exact hF.comp (S x_star) S.symm.toContinuousLinearMap.contDiff.contDiffAt
    exact S.toContinuousLinearMap.contDiff.contDiffAt.comp (S x_star) h1
  have hfderiv_hat : fderiv ℝ Fhat (S x_star) =
      (S : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∘L (fderiv ℝ F x_star) ∘L
        (S.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) := by
    have hF_d : HasFDerivAt F (fderiv ℝ F x_star) (S.symm (S x_star)) := by
      simpa using hatt.differentiableAt.hasFDerivAt
    have hcomp1 : HasFDerivAt (fun y ↦ F (S.symm y))
        ((fderiv ℝ F x_star) ∘L (S.symm : _ →L[ℝ] E)) (S x_star) :=
      hF_d.comp (S x_star) S.symm.hasFDerivAt
    have hcomp2 : HasFDerivAt Fhat
        ((S : E →L[ℝ] _) ∘L ((fderiv ℝ F x_star) ∘L (S.symm : _ →L[ℝ] E))) (S x_star) :=
      S.hasFDerivAt.comp (S x_star) hcomp1
    exact hcomp2.fderiv
  have hnorm_hat : ‖fderiv ℝ Fhat (S x_star)‖ < 1 := by rwa [hfderiv_hat]
  let M_symm : ℝ := ‖S.symm.toContinuousLinearMap‖ + 1
  have hM_pos : 0 < M_symm := by positivity
  let r' : ℝ := r / M_symm
  have hr' : 0 < r' := div_pos hr hM_pos
  have hsub : Metric.ball (S x_star) r' ⊆ S.symm ⁻¹' Metric.ball x_star r := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    calc ‖S.symm y - x_star‖
        = ‖S.symm.toContinuousLinearMap (y - S x_star)‖ := by rw [map_sub]; simp
      _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖y - S x_star‖ :=
          S.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ M_symm * ‖y - S x_star‖ := by dsimp only [M_symm]; gcongr; linarith
      _ < M_symm * (r / M_symm) := mul_lt_mul_of_pos_left hy hM_pos
      _ = r := mul_div_cancel₀ r hM_pos.ne'
  obtain ⟨ρ, ⟨hρ_pos, _⟩, c, hc, hmaps, hlip, hcb_M⟩ :=
    exists_closedBall_contraction_of_norm_fderiv_lt_one hr' hsub hfp_hat hC1_hat hnorm_hat
  exact ⟨S, ρ, c, hρ_pos, hc, hmaps, hlip, Set.image_subset_iff.mpr hcb_M⟩

/-- **Discrete-Time Lyapunov Linearization Theorem (Exponential Stability).** Every $C^1$
discrete-time attracting fixed point on a finite-dimensional real normed space is locally
exponentially stable. -/
theorem IsDiscreteAttractingPt.isLocallyExpStablePt {F : E → E} {x_star : E}
    (hatt : IsDiscreteAttractingPt F x_star) (hC1 : ContDiffAt ℝ 1 F x_star) :
    IsLocallyExpStablePt F x_star := by
  obtain ⟨S, ρ, c, hρ_pos, ⟨hc0, hc1⟩, hmaps, hlip, _⟩ :=
    hatt.exists_stein_contraction_ball hC1 zero_lt_one
  refine (isLocallyExpStablePt_conj_iff S F x_star).mp ?_
  let Fhat := fun y ↦ S (F (S.symm y))
  have hfp_hat : Function.IsFixedPt Fhat (S x_star) := by
    simp [Fhat, Function.IsFixedPt, hatt.isFixedPt.eq]
  refine ⟨hfp_hat, ρ, hρ_pos, 1, zero_lt_one, c, ⟨hc0, hc1⟩, fun y₀ hy₀ t ↦ ?_⟩
  have hy₀_mem : y₀ ∈ Metric.closedBall (S x_star) ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy₀.le
  have hmem : ∀ k : ℕ, Fhat^[k] y₀ ∈ Metric.closedBall (S x_star) ρ := fun k ↦
    hmaps.iterate k hy₀_mem
  rw [one_mul]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hstep := hlip.dist_le_mul _ (hmem t) (S x_star) (Metric.mem_closedBall_self hρ_pos.le)
    change dist (Fhat (Fhat^[t] y₀)) (Fhat (S x_star)) ≤ _ at hstep
    rw [hfp_hat.eq, Real.coe_toNNReal c hc0, dist_eq_norm, dist_eq_norm] at hstep
    calc ‖Fhat (Fhat^[t] y₀) - S x_star‖
        ≤ c * ‖Fhat^[t] y₀ - S x_star‖ := hstep
      _ ≤ c * (c ^ t * ‖y₀ - S x_star‖) := mul_le_mul_of_nonneg_left ih hc0
      _ = c * c ^ t * ‖y₀ - S x_star‖ := (mul_assoc _ _ _).symm

/-- **Discrete-Time Lyapunov Linearization Theorem (Asymptotic Stability).** Every $C^1$
discrete-time attracting fixed point on a finite-dimensional real normed space is asymptotically
stable. -/
theorem IsDiscreteAttractingPt.isAsymptoticallyStablePt {F : E → E} {x_star : E}
    (hatt : IsDiscreteAttractingPt F x_star) (hC1 : ContDiffAt ℝ 1 F x_star) :
    IsAsymptoticallyStablePt F x_star :=
  (hatt.isLocallyExpStablePt hC1).isAsymptoticallyStablePt

end SteinRenorming

/-! ### Section 4: Non-degenerate and sharpness witnesses -/

section Witnesses

/-- Non-normal planar nonlinear map on `EuclideanSpace ℝ (Fin 2)`:
$(x_0, x_1) \mapsto (\frac{1}{2} x_0 + 10 x_1 + x_1^2, \frac{1}{2} x_1)$. Its Jacobian at $0$ has
operator norm strictly greater than $1$, yet spectral radius $\frac{1}{2} < 1$. -/
noncomputable def nonNormalPlanarMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((1 / 2 : ℝ) * x 0 + 10 * x 1 + x 1 ^ 2), (1 / 2 : ℝ) * x 1]

/-- Definitional equality for `Dynamics.nonNormalPlanarMap`. -/
lemma nonNormalPlanarMap_def :
    nonNormalPlanarMap = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![((1 / 2 : ℝ) * x 0 + 10 * x 1 + x 1 ^ 2), (1 / 2 : ℝ) * x 1] := rfl

/-- Coordinate evaluation of `Dynamics.nonNormalPlanarMap`. -/
@[simp, grind =]
lemma nonNormalPlanarMap_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    nonNormalPlanarMap x i =
      (![((1 / 2 : ℝ) * x 0 + 10 * x 1 + x 1 ^ 2), (1 / 2 : ℝ) * x 1] : Fin 2 → ℝ) i := rfl

private noncomputable def nonNormalMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 10], ![0, 1 / 2]]

private noncomputable def nonNormalLin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  (e.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L
    (Matrix.toLin' nonNormalMat).toContinuousLinearMap ∘L
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))

private lemma hasFDerivAt_nonNormalPlanarMap_zero :
    HasFDerivAt nonNormalPlanarMap nonNormalLin 0 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)).comp
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ e.symm ![x 1 ^ 2, 0]
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ 0 := p₁.hasFDerivAt
    simpa [pow_two, p₁] using hp₁.fun_mul hp₁
  have hQ_pi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (![x 1 ^ 2, 0] : Fin 2 → ℝ))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_
    fin_cases i
    · simpa using hsq
    · simpa using hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
  have hQ : HasFDerivAt Q (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have h := e.symm.hasFDerivAt.comp 0 hQ_pi
    rwa [ContinuousLinearMap.comp_zero] at h
  have hdecomp : nonNormalPlanarMap = fun x ↦ nonNormalLin x + Q x := by
    ext x i
    fin_cases i <;>
      simp [nonNormalPlanarMap, nonNormalLin, nonNormalMat, Q, e, Matrix.vecHead, Matrix.vecTail,
        LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_toContinuousLinearEquiv_symm']
  rw [hdecomp]
  have hsum := nonNormalLin.hasFDerivAt.add hQ
  rwa [add_zero] at hsum

private lemma contDiffAt_nonNormalPlanarMap_zero :
    ContDiffAt ℝ 1 nonNormalPlanarMap 0 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 2)).comp
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)).comp
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := c₀.contDiff
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := c₁.contDiff
  have hc_half : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ)) := contDiff_const
  have hc_ten : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (10 : ℝ)) := contDiff_const
  have hcomp₀ : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * x 0 + 10 * x 1 + x 1 ^ 2) := by
    simpa [pow_two] using ((hc_half.mul h0).add (hc_ten.mul h1)).add (h1.mul h1)
  have hcomp₁ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * x 1) :=
    hc_half.mul h1
  have hcoord : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (![((1 / 2 : ℝ) * x 0 + 10 * x 1 + x 1 ^ 2), (1 / 2 : ℝ) * x 1] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hcomp₀
    · exact hcomp₁
  have hfull : ContDiff ℝ 1 nonNormalPlanarMap := by
    have heq : nonNormalPlanarMap = fun x ↦ e.symm
        (![((1 / 2 : ℝ) * x 0 + 10 * x 1 + x 1 ^ 2), (1 / 2 : ℝ) * x 1] : Fin 2 → ℝ) := by
      ext x i
      simp [nonNormalPlanarMap, e, LinearEquiv.coe_toContinuousLinearEquiv_symm']
    rw [heq]
    exact e.symm.toContinuousLinearMap.contDiff.comp hcoord
  exact hfull.contDiffAt

/-- The non-normal planar nonlinear map `nonNormalPlanarMap` has Jacobian operator norm strictly
greater than $1$ at $0$ in the standard Euclidean norm. -/
theorem norm_fderiv_nonNormalPlanarMap_gt_one : 1 < ‖fderiv ℝ nonNormalPlanarMap 0‖ := by
  rw [hasFDerivAt_nonNormalPlanarMap_zero.fderiv]
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hval : (nonNormalLin e₁) 0 = 10 := by
    simp [nonNormalLin, nonNormalMat, e₁, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.coe_toContinuousLinearEquiv_symm']
  have h10 : (10 : ℝ) ≤ ‖nonNormalLin e₁‖ := by
    have hle := PiLp.norm_apply_le (nonNormalLin e₁) (0 : Fin 2)
    rw [hval, Real.norm_of_nonneg (by norm_num)] at hle
    exact hle
  have hop : ‖nonNormalLin e₁‖ ≤ ‖nonNormalLin‖ := by
    simpa [he₁_norm] using nonNormalLin.le_opNorm e₁
  linarith

/-- Despite having Jacobian operator norm greater than $1$, `nonNormalPlanarMap` has a
discrete-time attracting fixed point at $0$. -/
theorem isDiscreteAttractingPt_nonNormalPlanarMap :
    IsDiscreteAttractingPt nonNormalPlanarMap 0 := by
  have hfp : Function.IsFixedPt nonNormalPlanarMap 0 := by
    ext i; fin_cases i <;> simp [nonNormalPlanarMap]
  refine ⟨hfp, hasFDerivAt_nonNormalPlanarMap_zero.differentiableAt, ?_⟩
  rw [hasFDerivAt_nonNormalPlanarMap_zero.fderiv]
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have hconj : e.conj nonNormalLin.toLinearMap = nonNormalMat.mulVecLin := by
    ext x i
    fin_cases i <;>
      simp [nonNormalLin, nonNormalMat, e, LinearEquiv.conj_apply]
  have hchar : nonNormalMat.charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) * (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [nonNormalMat]
  intro z hz
  rw [mem_complexifiedSpectrum_iff_aeval_charpoly, ← LinearEquiv.charpoly_conj e, hconj,
    Matrix.charpoly_mulVecLin, hchar, map_mul, mul_eq_zero, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, Complex.coe_algebraMap, sub_eq_zero, or_self] at hz
  rw [hz, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- By Stein renorming, `nonNormalPlanarMap` is locally exponentially stable at $0$ even though
$1 < \|\mathrm{d}F_0\|$ in the Euclidean norm. -/
theorem isLocallyExpStablePt_nonNormalPlanarMap :
    IsLocallyExpStablePt nonNormalPlanarMap 0 :=
  isDiscreteAttractingPt_nonNormalPlanarMap.isLocallyExpStablePt contDiffAt_nonNormalPlanarMap_zero

private lemma hasFDerivAt_add_sq_zero :
    HasFDerivAt (fun x : ℝ ↦ x + x ^ 2) (ContinuousLinearMap.id ℝ ℝ) 0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x + x ^ 2) (1 : ℝ) 0 := by
    have h1 := hasDerivAt_id (0 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
      hasDerivAt_pow 2 (0 : ℝ)
    simpa using h1.fun_add h2
  convert hd.hasFDerivAt using 1
  ext
  simp

/-- Nonhyperbolic sharpness witness: $x \mapsto x + x^2$ on $\mathbb{R}$ has a discrete-time
nonhyperbolic fixed point at $0$. -/
theorem isDiscreteNonhyperbolicPt_add_sq :
    IsDiscreteNonhyperbolicPt (fun x : ℝ ↦ x + x ^ 2) 0 := by
  refine ⟨by simp [Function.IsFixedPt], hasFDerivAt_add_sq_zero.differentiableAt, (1 : ℂ), ?_,
    by simp⟩
  rw [hasFDerivAt_add_sq_zero.fderiv, mem_complexifiedSpectrum_iff, spectrum.mem_iff]
  have hid : ((ContinuousLinearMap.id ℝ ℝ).toLinearMap.baseChange ℂ) = 1 := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy =>
        rw [map_add, hx, hy]
        simp
  rw [hid, map_one, sub_self]
  intro hu
  have h01 : (0 : Module.End ℂ (TensorProduct ℝ ℂ ℝ)) = 1 := by
    rcases hu with ⟨u, hu⟩
    have := congrArg (fun a ↦ a * u.inv) hu.symm
    simpa using this
  have h1 : ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) : TensorProduct ℝ ℂ ℝ) = 0 := by
    have := LinearMap.congr_fun h01 ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ))
    simpa using this.symm
  have hne : ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) : TensorProduct ℝ ℂ ℝ) ≠ 0 := by
    intro h0
    have hrid := congrArg (TensorProduct.rid ℝ ℂ) h0
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at hrid
    have hre := congrArg Complex.re hrid
    simp only [Complex.one_re, Complex.zero_re] at hre
    linarith
  exact hne h1

private lemma iterate_add_sq_ge {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (t : ℕ) :
    x₀ + (t : ℝ) * x₀ ^ 2 ≤ (fun x : ℝ ↦ x + x ^ 2)^[t] x₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hge_x₀ : x₀ ≤ (fun x : ℝ ↦ x + x ^ 2)^[t] x₀ := by
      have : (0 : ℝ) ≤ (t : ℝ) * x₀ ^ 2 := by positivity
      linarith
    have hsq : x₀ ^ 2 ≤ ((fun x : ℝ ↦ x + x ^ 2)^[t] x₀) ^ 2 := by nlinarith
    push_cast
    linarith

private lemma half_pos_and_norm_sub_zero_lt {δ : ℝ} (hδ : 0 < δ) :
    0 < δ / 2 ∧ ‖δ / 2 - (0 : ℝ)‖ < δ := by
  have hpos : 0 < δ / 2 := half_pos hδ
  rw [sub_zero, Real.norm_of_nonneg hpos.le]
  exact ⟨hpos, half_lt_self hδ⟩

/-- Sharpness witness: the nonhyperbolic fixed point $0$ of $x \mapsto x + x^2$ is not Lyapunov
stable. -/
theorem not_isLyapunovStablePt_add_sq :
    ¬ IsLyapunovStablePt (fun x : ℝ ↦ x + x ^ 2) 0 := by
  rintro ⟨_, hstab⟩
  obtain ⟨δ, hδ, hbound⟩ := hstab 1 zero_lt_one
  let x₀ : ℝ := δ / 2
  obtain ⟨hx₀_pos, hx₀_lt⟩ := half_pos_and_norm_sub_zero_lt hδ
  change 0 < x₀ at hx₀_pos
  change ‖x₀ - (0 : ℝ)‖ < δ at hx₀_lt
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / x₀ ^ 2)
  have hge := iterate_add_sq_ge hx₀_pos.le t
  have h1 : 1 < (t : ℝ) * x₀ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right ht (sq_pos_of_pos hx₀_pos)
    rwa [div_mul_cancel₀ 1 (sq_pos_of_pos hx₀_pos).ne'] at hmul
  have hlt := hbound x₀ hx₀_lt t
  have hpos_it : 0 ≤ (fun x : ℝ ↦ x + x ^ 2)^[t] x₀ := by linarith
  rw [sub_zero, Real.norm_of_nonneg hpos_it] at hlt
  linarith

/-- Sharpness witness: the nonhyperbolic fixed point $0$ of $x \mapsto x + x^2$ is not locally
attractive. -/
theorem not_isLocallyAttractivePt_add_sq :
    ¬ IsLocallyAttractivePt (fun x : ℝ ↦ x + x ^ 2) 0 := by
  rintro ⟨_, δ, hδ, hconv⟩
  let x₀ : ℝ := δ / 2
  obtain ⟨hx₀_pos, hx₀_lt⟩ := half_pos_and_norm_sub_zero_lt hδ
  change 0 < x₀ at hx₀_pos
  change ‖x₀ - (0 : ℝ)‖ < δ at hx₀_lt
  have hge : ∀ t : ℕ, x₀ ≤ ‖(fun x : ℝ ↦ x + x ^ 2)^[t] x₀ - 0‖ := fun t ↦ by
    have hit := iterate_add_sq_ge hx₀_pos.le t
    have hnn : 0 ≤ (t : ℝ) * x₀ ^ 2 := by positivity
    have hpos : 0 ≤ (fun x : ℝ ↦ x + x ^ 2)^[t] x₀ := by linarith
    rw [sub_zero, Real.norm_of_nonneg hpos]
    linarith
  have hlim := ge_of_tendsto (hconv x₀ hx₀_lt) (Eventually.of_forall hge)
  linarith

/-- Sharpness witness: the nonhyperbolic fixed point $0$ of $x \mapsto x + x^2$ is not locally
exponentially stable. -/
theorem not_isLocallyExpStablePt_add_sq :
    ¬ IsLocallyExpStablePt (fun x : ℝ ↦ x + x ^ 2) 0 :=
  fun h ↦ not_isLocallyAttractivePt_add_sq h.isLocallyAttractivePt

/-- Separation witness: the identity map on $\mathbb{R}$ is Lyapunov stable at $0$. -/
theorem isLyapunovStablePt_id_zero : IsLyapunovStablePt (id : ℝ → ℝ) 0 := by
  refine ⟨rfl, fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ t ↦ ?_⟩⟩
  simpa using hx₀

/-- Separation witness: the identity map on $\mathbb{R}$ is not locally attractive at $0$,
separating Lyapunov stability from asymptotic stability. -/
theorem not_isLocallyAttractivePt_id_zero : ¬ IsLocallyAttractivePt (id : ℝ → ℝ) 0 := by
  rintro ⟨_, δ, hδ, hconv⟩
  let x₀ : ℝ := δ / 2
  obtain ⟨hx₀_pos, hx₀_lt⟩ := half_pos_and_norm_sub_zero_lt hδ
  change 0 < x₀ at hx₀_pos
  change ‖x₀ - (0 : ℝ)‖ < δ at hx₀_lt
  have hconst : Tendsto (fun _ : ℕ ↦ x₀) atTop (𝓝 0) := by
    refine (hconv x₀ hx₀_lt).congr fun t ↦ ?_
    simp [Real.norm_of_nonneg hx₀_pos.le]
  have h0 : x₀ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  linarith

end Witnesses

end Dynamics
