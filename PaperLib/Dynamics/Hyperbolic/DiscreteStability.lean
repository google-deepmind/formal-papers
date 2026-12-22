/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.DifferenceEquation.LinearInstability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Schur Hyperbolicity, Local Attraction, and the Discrete Indirect Lyapunov Theorem

Local stability theory for discrete-time dynamical systems `x_{k+1} = g(x_k)` on real normed
spaces, built on `PaperLib.Dynamics.DifferenceEquation.LinearInstability`,
`PaperLib.Dynamics.DiscreteStability.Basic`, and Stein's discrete-time Lyapunov theorem
(`Matrix.IsSchurStable`, `Matrix.steinLinearMap`):

1. **Discrete-time local attraction and conjugation/translation invariance (`Dynamics`)**:
   `IsDiscreteLocallyAttracting` with `_def`/`_iff`/`.apply_eq`, bridges to
   `IsDiscreteLocallyAsymptoticallyStable` from `PaperLib.Dynamics.DifferenceEquation.Stability`,
   and conjugation (`*_conj_iff`) and translation (`*_translate_iff`) invariance.
2. **Schur stability and discrete hyperbolicity (`ContinuousLinearMap`, `Matrix`, `Dynamics`)**:
   `ContinuousLinearMap.IsSchurStable`, `ContinuousLinearMap.IsDiscreteHyperbolic`,
   `Matrix.IsDiscreteHyperbolic`, and `Dynamics.IsDiscreteHyperbolicFixedPt`, with spectral
   characterizations, compatibility bridges to `Dynamics.IsDiscreteAttracting`,
   `Dynamics.IsDiscreteHyperbolic`, and `Dynamics.IsDiscreteHyperbolicPt`,
   characteristic-polynomial bridges (`mulVecLin`, `toEuclideanCLM`), and conjugation/similarity
   invariance.
3. **Discrete indirect Lyapunov theorem — stable branch (`Dynamics`)**:
   `exists_ball_discreteExpDecay_of_hasFDerivAt_isSchurStable` and
   `isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isSchurStable`, with `ContDiffAt` and
   matrix-Jacobian specializations on `ι → ℝ` and `EuclideanSpace ℝ ι`.
4. **Discrete indirect Lyapunov theorem — unstable branch specializations (`Dynamics`)**:
   characteristic-polynomial root, `C^1`, `C^2`, and `EuclideanSpace ℝ ι` matrix-Jacobian
   specializations of `Dynamics.not_isDiscreteLyapunovStable_of_hasFDerivAt_exists_norm_gt_one`
   (requiring no invertibility on the linearization).
5. **Non-vacuity and sharpness witnesses (`Fin 2` and `ℝ`)**: nonlinear Schur-stable planar map,
   unstable saddle map with a zero eigenvalue, and non-hyperbolic boundary map `x ↦ x - x ^ 3`.

## References

* Manh Tuan Hoang, *A generalized nonstandard finite difference method for a class of autonomous
  dynamical systems and its applications*, arXiv:2311.15641 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped InnerProductSpace Matrix NNReal

/-! ### 1. Discrete-Time Local Attraction and Invariance -/

namespace Dynamics

section StabilityDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A fixed point `x₀` of `g : E → E` is **discrete-time locally attracting** if `g x₀ = x₀` and
every forward orbit starting within some open ball around `x₀` converges to `x₀`. -/
@[expose] def IsDiscreteLocallyAttracting (g : E → E) (x₀ : E) : Prop :=
  g x₀ = x₀ ∧ ∃ η > 0, ∀ y₀ : E, ‖y₀ - x₀‖ < η →
    Filter.Tendsto (fun k : ℕ ↦ g^[k] y₀) Filter.atTop (𝓝 x₀)

/-- Definitional unfolding of `Dynamics.IsDiscreteLocallyAttracting`. -/
theorem isDiscreteLocallyAttracting_def (g : E → E) (x₀ : E) :
    IsDiscreteLocallyAttracting g x₀ = (g x₀ = x₀ ∧ ∃ η > 0, ∀ y₀ : E, ‖y₀ - x₀‖ < η →
      Filter.Tendsto (fun k : ℕ ↦ g^[k] y₀) Filter.atTop (𝓝 x₀)) := rfl

/-- Characterization of `Dynamics.IsDiscreteLocallyAttracting`. -/
@[simp, grind =] theorem isDiscreteLocallyAttracting_iff {g : E → E} {x₀ : E} :
    IsDiscreteLocallyAttracting g x₀ ↔ g x₀ = x₀ ∧ ∃ η > 0, ∀ y₀ : E, ‖y₀ - x₀‖ < η →
      Filter.Tendsto (fun k : ℕ ↦ g^[k] y₀) Filter.atTop (𝓝 x₀) := Iff.rfl

/-- Fixed-point extraction from `Dynamics.IsDiscreteLocallyAttracting`. -/
theorem IsDiscreteLocallyAttracting.apply_eq {g : E → E} {x₀ : E}
    (h : IsDiscreteLocallyAttracting g x₀) : g x₀ = x₀ := h.1

/-- Bridge between `Dynamics.IsDiscreteLocallyAsymptoticallyStable` and the norm-ball pair
`(IsDiscreteLyapunovStable, IsDiscreteLocallyAttracting)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_locallyAttracting
    {g : E → E} {x₀ : E} :
    IsDiscreteLocallyAsymptoticallyStable g x₀ ↔
      IsDiscreteLyapunovStable g x₀ ∧ IsDiscreteLocallyAttracting g x₀ := by
  refine ⟨fun h ↦ ⟨h.isDiscreteLyapunovStable, h.isDiscreteLyapunovStable.isFixedPt, ?_⟩,
    fun ⟨hstab, hattr⟩ ↦ ?_⟩
  · obtain ⟨W, hW, hconv⟩ := h.exists_mem_nhds_tendsto
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hW
    exact ⟨η, hη, fun y₀ hy₀ ↦
      hconv y₀ (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hy₀))⟩
  · obtain ⟨_, η, hη, ha⟩ := isDiscreteLocallyAttracting_iff.mp hattr
    exact isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr.mpr
      ⟨hstab, Metric.ball x₀ η, Metric.ball_mem_nhds x₀ hη,
        fun y₀ hy₀ ↦ ha y₀ (by simpa [Metric.mem_ball, dist_eq_norm] using hy₀)⟩

/-- Projection from `Dynamics.IsDiscreteLocallyAsymptoticallyStable` to
`Dynamics.IsDiscreteLocallyAttracting`. -/
theorem IsDiscreteLocallyAsymptoticallyStable.isDiscreteLocallyAttracting {g : E → E} {x₀ : E}
    (h : IsDiscreteLocallyAsymptoticallyStable g x₀) : IsDiscreteLocallyAttracting g x₀ :=
  (isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_locallyAttracting.mp h).2

private lemma iterate_translate_apply (g : E → E) (x₀ : E) (k : ℕ) (p : E) :
    (fun q ↦ g (q + x₀) - x₀)^[k] p = g^[k] (p + x₀) - x₀ := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- Discrete-time Lyapunov stability is invariant under translating the fixed point to `0`. -/
theorem isDiscreteLyapunovStable_translate_iff (g : E → E) (x₀ : E) :
    IsDiscreteLyapunovStable (fun p ↦ g (p + x₀) - x₀) 0 ↔ IsDiscreteLyapunovStable g x₀ := by
  rw [isDiscreteLyapunovStable_iff_norm, isDiscreteLyapunovStable_iff_norm]
  refine ⟨fun hs ε hε ↦ ?_, fun hs ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := hs ε hε
    exact ⟨δ, hδ, fun y₀ hy₀ k ↦
      by simpa [iterate_translate_apply] using hb (y₀ - x₀) (by simpa using hy₀) k⟩
  · obtain ⟨δ, hδ, hb⟩ := hs ε hε
    exact ⟨δ, hδ, fun p hp k ↦
      by simpa [iterate_translate_apply] using hb (p + x₀) (by simpa using hp) k⟩

/-- Discrete-time local attraction is invariant under translating the fixed point to `0`. -/
theorem isDiscreteLocallyAttracting_translate_iff (g : E → E) (x₀ : E) :
    IsDiscreteLocallyAttracting (fun p ↦ g (p + x₀) - x₀) 0 ↔
      IsDiscreteLocallyAttracting g x₀ := by
  refine ⟨fun ⟨h0, η, hη, ha⟩ ↦ ⟨sub_eq_zero.mp (by simpa using h0), η, hη, fun y₀ hy₀ ↦ ?_⟩,
      fun ⟨hx₀, η, hη, ha⟩ ↦ ⟨by simp [hx₀], η, hη, fun p hp ↦ ?_⟩⟩
  · have hlim := ha (y₀ - x₀) (by simpa using hy₀)
    simp_rw [iterate_translate_apply, sub_add_cancel] at hlim
    exact tendsto_sub_nhds_zero_iff.mp hlim
  · simpa [iterate_translate_apply] using
      tendsto_sub_nhds_zero_iff.mpr (ha (p + x₀) (by simpa using hp))

/-- Discrete-time local asymptotic stability is invariant under translating the fixed point to
`0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_translate_iff (g : E → E) (x₀ : E) :
    IsDiscreteLocallyAsymptoticallyStable (fun p ↦ g (p + x₀) - x₀) 0 ↔
      IsDiscreteLocallyAsymptoticallyStable g x₀ := by
  simp only [isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_locallyAttracting,
    isDiscreteLyapunovStable_translate_iff, isDiscreteLocallyAttracting_translate_iff]

end StabilityDefs

section StabilityConj

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_cle_sub_lt (e : E ≃L[ℝ] F) {u v : E} {r : ℝ}
    (h : ‖u - v‖ < r / (‖(e : E →L[ℝ] F)‖ + 1)) : ‖e u - e v‖ < r := by
  have he : 0 < ‖(e : E →L[ℝ] F)‖ + 1 := by positivity
  calc ‖e u - e v‖ = ‖(e : E →L[ℝ] F) (u - v)‖ := by rw [← map_sub]; rfl
    _ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖u - v‖ :=
        ((e : E →L[ℝ] F).le_opNorm _).trans (by nlinarith [norm_nonneg (u - v)])
    _ < (‖(e : E →L[ℝ] F)‖ + 1) * (r / (‖(e : E →L[ℝ] F)‖ + 1)) := by gcongr
    _ = r := mul_div_cancel₀ r he.ne'

private lemma iterate_conj_cle (e : E ≃L[ℝ] F) (g : E → E) (k : ℕ) (y : F) :
    (fun z ↦ e (g (e.symm z)))^[k] y = e (g^[k] (e.symm y)) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- Discrete-time Lyapunov stability is invariant under conjugation by a continuous linear
equivalence `e : E ≃L[ℝ] F`. -/
theorem isDiscreteLyapunovStable_conj_iff (e : E ≃L[ℝ] F) (g : E → E) (x₀ : E) :
    IsDiscreteLyapunovStable (fun y ↦ e (g (e.symm y))) (e x₀) ↔ IsDiscreteLyapunovStable g x₀ :=
  isDiscreteLyapunovStable_homeomorph_iff e.toHomeomorph fun x ↦ by simp

private lemma isDiscreteLocallyAttracting_conj_of (e : E ≃L[ℝ] F) {g : E → E} {x₀ : E}
    (hg : IsDiscreteLocallyAttracting g x₀) :
    IsDiscreteLocallyAttracting (fun y ↦ e (g (e.symm y))) (e x₀) := by
  refine ⟨by dsimp only; rw [e.symm_apply_apply, hg.1], ?_⟩
  obtain ⟨η, hη, ha⟩ := hg.2
  refine ⟨η / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hη (by positivity), fun y₀ hy₀ ↦ ?_⟩
  simp_rw [iterate_conj_cle]
  exact (e.continuous.tendsto x₀).comp (ha (e.symm y₀) (by simpa using norm_cle_sub_lt e.symm hy₀))

/-- Discrete-time local attraction is invariant under conjugation by a continuous linear
equivalence `e : E ≃L[ℝ] F`. -/
theorem isDiscreteLocallyAttracting_conj_iff (e : E ≃L[ℝ] F) (g : E → E) (x₀ : E) :
    IsDiscreteLocallyAttracting (fun y ↦ e (g (e.symm y))) (e x₀) ↔
      IsDiscreteLocallyAttracting g x₀ :=
  ⟨fun h ↦ by simpa using isDiscreteLocallyAttracting_conj_of e.symm h,
    isDiscreteLocallyAttracting_conj_of e⟩

/-- Discrete-time local asymptotic stability is invariant under conjugation by a continuous linear
equivalence `e : E ≃L[ℝ] F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_conj_iff (e : E ≃L[ℝ] F) (g : E → E) (x₀ : E) :
    IsDiscreteLocallyAsymptoticallyStable (fun y ↦ e (g (e.symm y))) (e x₀) ↔
      IsDiscreteLocallyAsymptoticallyStable g x₀ :=
  isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e.toHomeomorph fun x ↦ by simp

end StabilityConj

end Dynamics

/-! ### 2. Schur Stability and Discrete Hyperbolicity -/

namespace ContinuousLinearMap

section SchurHyperbolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A bounded operator on a finite-dimensional real space is **Schur stable** if every complex
root of its characteristic polynomial lies strictly inside the open unit disk (`‖z‖ < 1`). -/
@[expose] def IsSchurStable (T : E →L[ℝ] E) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → ‖z‖ < 1

/-- Definitional unfolding of `ContinuousLinearMap.IsSchurStable`. -/
theorem isSchurStable_def (T : E →L[ℝ] E) :
    T.IsSchurStable = (∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → ‖z‖ < 1) := rfl

/-- Characterization of `ContinuousLinearMap.IsSchurStable`. -/
@[simp, grind =] theorem isSchurStable_iff {T : E →L[ℝ] E} :
    T.IsSchurStable ↔ ∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → ‖z‖ < 1 := Iff.rfl

/-- A bounded operator on a finite-dimensional real space is **discrete-time hyperbolic** if no
complex root of its characteristic polynomial lies on the unit circle (`‖z‖ ≠ 1`). -/
@[expose] def IsDiscreteHyperbolic (T : E →L[ℝ] E) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → ‖z‖ ≠ 1

/-- Definitional unfolding of `ContinuousLinearMap.IsDiscreteHyperbolic`. -/
theorem isDiscreteHyperbolic_def (T : E →L[ℝ] E) :
    T.IsDiscreteHyperbolic =
      (∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → ‖z‖ ≠ 1) := rfl

/-- Characterization of `ContinuousLinearMap.IsDiscreteHyperbolic`. -/
@[simp, grind =] theorem isDiscreteHyperbolic_iff {T : E →L[ℝ] E} :
    T.IsDiscreteHyperbolic ↔
      ∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → ‖z‖ ≠ 1 := Iff.rfl

/-- Every Schur-stable operator is discrete-time hyperbolic. -/
theorem IsSchurStable.isDiscreteHyperbolic {T : E →L[ℝ] E} (hT : T.IsSchurStable) :
    T.IsDiscreteHyperbolic := fun z hz ↦ ne_of_lt (hT z hz)

/-- Compatibility bridge between `ContinuousLinearMap.IsSchurStable` and
`Dynamics.IsDiscreteAttracting`. -/
theorem isSchurStable_iff_isDiscreteAttracting {T : E →L[ℝ] E} :
    T.IsSchurStable ↔ Dynamics.IsDiscreteAttracting T.toLinearMap := by
  simp only [isSchurStable_iff, Dynamics.isDiscreteAttracting_iff,
    Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]

/-- Compatibility bridge between `ContinuousLinearMap.IsDiscreteHyperbolic` and
`Dynamics.IsDiscreteHyperbolic`. -/
theorem isDiscreteHyperbolic_iff_toLinearMap {T : E →L[ℝ] E} :
    T.IsDiscreteHyperbolic ↔ Dynamics.IsDiscreteHyperbolic T.toLinearMap := by
  simp only [isDiscreteHyperbolic_iff, Dynamics.isDiscreteHyperbolic_iff,
    Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]

/-- Schur stability of a continuous linear endomorphism is invariant under conjugation by a
continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem isSchurStable_conj_iff (e : E ≃L[ℝ] F) (T : E →L[ℝ] E) :
    ((e : E →L[ℝ] F).comp (T.comp (e.symm : F →L[ℝ] E))).IsSchurStable ↔ T.IsSchurStable := by
  simp only [isSchurStable_iff, charpoly_conj]

/-- Discrete-time hyperbolicity of a continuous linear endomorphism is invariant under
conjugation by a continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem isDiscreteHyperbolic_conj_iff (e : E ≃L[ℝ] F) (T : E →L[ℝ] E) :
    ((e : E →L[ℝ] F).comp (T.comp (e.symm : F →L[ℝ] E))).IsDiscreteHyperbolic ↔
      T.IsDiscreteHyperbolic := by simp only [isDiscreteHyperbolic_iff, charpoly_conj]

/-- The zero operator is Schur stable on every finite-dimensional real normed space. -/
theorem isSchurStable_zero : (0 : E →L[ℝ] E).IsSchurStable := fun z hz ↦ by
  change aeval z (0 : Module.End ℝ E).charpoly = 0 at hz
  rw [LinearMap.charpoly_zero, map_pow, aeval_X] at hz
  by_cases hdim : Module.finrank ℝ E = 0
  · rw [hdim, pow_zero] at hz; exact absurd hz one_ne_zero
  · rw [eq_zero_of_pow_eq_zero hz, norm_zero]; exact zero_lt_one

/-- The zero operator is discrete-time hyperbolic on every finite-dimensional real normed space. -/
theorem isDiscreteHyperbolic_zero : (0 : E →L[ℝ] E).IsDiscreteHyperbolic :=
  isSchurStable_zero.isDiscreteHyperbolic

private lemma aeval_one_charpoly_eq_zero [Nontrivial E] :
    aeval (1 : ℂ) (1 : Module.End ℝ E).charpoly = 0 := by
  rw [LinearMap.charpoly_one, map_pow, map_sub, aeval_X, map_one, sub_self,
    zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne']

/-- The identity operator is not Schur stable on any nontrivial finite-dimensional space. -/
theorem not_isSchurStable_id [Nontrivial E] : ¬ (ContinuousLinearMap.id ℝ E).IsSchurStable :=
  fun h ↦ by have hlt := h 1 (aeval_one_charpoly_eq_zero (E := E)); norm_num at hlt

/-- The identity operator is not discrete-time hyperbolic on any nontrivial space. -/
theorem not_isDiscreteHyperbolic_id [Nontrivial E] :
    ¬ (ContinuousLinearMap.id ℝ E).IsDiscreteHyperbolic :=
  fun h ↦ h 1 (aeval_one_charpoly_eq_zero (E := E)) (by simp)

end SchurHyperbolic
end ContinuousLinearMap

namespace Matrix

private lemma aeval_charpoly_eq_zero_iff_eig {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (z : ℂ) :
    aeval z M.charpoly = 0 ↔ ∃ v : m → ℂ, v ≠ 0 ∧ (M.map Complex.ofRealHom) *ᵥ v = z • v := by
  have haeval : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]; rfl

section DiscreteHyperbolicMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix is **discrete-time hyperbolic** if no complex root of its characteristic
polynomial lies on the unit circle (`‖z‖ ≠ 1`). -/
@[expose] def IsDiscreteHyperbolic (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ‖z‖ ≠ 1

/-- Definitional unfolding of `Matrix.IsDiscreteHyperbolic`. -/
theorem isDiscreteHyperbolic_def (M : Matrix ι ι ℝ) :
    M.IsDiscreteHyperbolic = (∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ‖z‖ ≠ 1) := rfl

/-- Characterization of `Matrix.IsDiscreteHyperbolic`. -/
@[simp, grind =] theorem isDiscreteHyperbolic_iff {M : Matrix ι ι ℝ} :
    M.IsDiscreteHyperbolic ↔ ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ‖z‖ ≠ 1 := Iff.rfl

/-- Characteristic-polynomial root characterization of `Matrix.IsSchurStable`: a real square matrix
`M` is Schur stable if and only if every complex root of `M.charpoly` has modulus `< 1`. -/
theorem isSchurStable_iff_forall_aeval_charpoly_norm_lt_one {M : Matrix ι ι ℝ} :
    M.IsSchurStable ↔ ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ‖z‖ < 1 := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]; refine forall_congr' fun z ↦ ?_
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, aeval_charpoly_eq_zero_iff_eig]

/-- Every Schur-stable real matrix is discrete-time hyperbolic. -/
theorem IsSchurStable.isDiscreteHyperbolic {M : Matrix ι ι ℝ} (hM : M.IsSchurStable) :
    M.IsDiscreteHyperbolic := fun z hz ↦
  ne_of_lt (isSchurStable_iff_forall_aeval_charpoly_norm_lt_one.mp hM z hz)

/-- `M` is Schur stable iff `LinearMap.toContinuousLinearMap M.mulVecLin` is Schur stable. -/
theorem isSchurStable_toContinuousLinearMap_mulVecLin_iff (M : Matrix ι ι ℝ) :
    (LinearMap.toContinuousLinearMap M.mulVecLin : (ι → ℝ) →L[ℝ] (ι → ℝ)).IsSchurStable ↔
      M.IsSchurStable := by
  simp only [ContinuousLinearMap.isSchurStable_iff, charpoly_toContinuousLinearMap_mulVecLin,
    isSchurStable_iff_forall_aeval_charpoly_norm_lt_one]

/-- `M` is Schur stable iff `Matrix.toEuclideanCLM (𝕜 := ℝ) M` is Schur stable. -/
theorem isSchurStable_toEuclideanCLM_iff (M : Matrix ι ι ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) M).IsSchurStable ↔ M.IsSchurStable := by
  simp only [ContinuousLinearMap.isSchurStable_iff, charpoly_toEuclideanCLM,
    isSchurStable_iff_forall_aeval_charpoly_norm_lt_one]

/-- `M` is discrete-time hyperbolic iff `M.mulVecLin` is discrete-time hyperbolic on `ι → ℝ`. -/
theorem isDiscreteHyperbolic_toContinuousLinearMap_mulVecLin_iff (M : Matrix ι ι ℝ) :
    (LinearMap.toContinuousLinearMap M.mulVecLin :
      (ι → ℝ) →L[ℝ] (ι → ℝ)).IsDiscreteHyperbolic ↔ M.IsDiscreteHyperbolic := by
  simp only [ContinuousLinearMap.isDiscreteHyperbolic_iff, isDiscreteHyperbolic_iff,
    charpoly_toContinuousLinearMap_mulVecLin]

/-- `M` is discrete-time hyperbolic iff `Matrix.toEuclideanCLM (𝕜 := ℝ) M` is. -/
theorem isDiscreteHyperbolic_toEuclideanCLM_iff (M : Matrix ι ι ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) M).IsDiscreteHyperbolic ↔ M.IsDiscreteHyperbolic := by
  simp only [ContinuousLinearMap.isDiscreteHyperbolic_iff, isDiscreteHyperbolic_iff,
    charpoly_toEuclideanCLM]

private lemma charpoly_inv_mul_mul {A B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * A * B).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm (B⁻¹ * A) B, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mul]

/-- Schur stability of a real matrix is invariant under similarity `M ↦ B⁻¹ * M * B`. -/
theorem isSchurStable_conj_iff {M B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * M * B).IsSchurStable ↔ M.IsSchurStable := by
  simp only [isSchurStable_iff_forall_aeval_charpoly_norm_lt_one, charpoly_inv_mul_mul hB]

/-- Discrete-time hyperbolicity of a real matrix is invariant under `M ↦ B⁻¹ * M * B`. -/
theorem isDiscreteHyperbolic_conj_iff {M B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    (B⁻¹ * M * B).IsDiscreteHyperbolic ↔ M.IsDiscreteHyperbolic := by
  simp only [isDiscreteHyperbolic_iff, charpoly_inv_mul_mul hB]

/-- Transposition preserves discrete-time hyperbolicity. -/
theorem isDiscreteHyperbolic_transpose_iff {M : Matrix ι ι ℝ} :
    Mᵀ.IsDiscreteHyperbolic ↔ M.IsDiscreteHyperbolic := by
  simp only [isDiscreteHyperbolic_iff, Matrix.charpoly_transpose]

end DiscreteHyperbolicMatrix
end Matrix

namespace Dynamics
section HyperbolicFixedPt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A point `x₀ : E` is a **discrete-time hyperbolic fixed point** of `g : E → E` if `g x₀ = x₀`
and `g` has a discrete-time hyperbolic Fréchet derivative `T` at `x₀`. -/
@[expose] def IsDiscreteHyperbolicFixedPt (g : E → E) (x₀ : E) : Prop :=
  g x₀ = x₀ ∧ ∃ T : E →L[ℝ] E, HasFDerivAt g T x₀ ∧ T.IsDiscreteHyperbolic

/-- Definitional unfolding of `Dynamics.IsDiscreteHyperbolicFixedPt`. -/
theorem isDiscreteHyperbolicFixedPt_def (g : E → E) (x₀ : E) :
    IsDiscreteHyperbolicFixedPt g x₀ =
      (g x₀ = x₀ ∧ ∃ T : E →L[ℝ] E, HasFDerivAt g T x₀ ∧ T.IsDiscreteHyperbolic) := rfl

/-- Characterization of `Dynamics.IsDiscreteHyperbolicFixedPt`. -/
@[simp, grind =] theorem isDiscreteHyperbolicFixedPt_iff {g : E → E} {x₀ : E} :
    IsDiscreteHyperbolicFixedPt g x₀ ↔
      g x₀ = x₀ ∧ ∃ T : E →L[ℝ] E, HasFDerivAt g T x₀ ∧ T.IsDiscreteHyperbolic := Iff.rfl

/-- Fixed-point extraction from `Dynamics.IsDiscreteHyperbolicFixedPt`. -/
theorem IsDiscreteHyperbolicFixedPt.apply_eq {g : E → E} {x₀ : E}
    (h : IsDiscreteHyperbolicFixedPt g x₀) : g x₀ = x₀ := h.1

/-- Any fixed point with a Schur-stable Fréchet derivative is discrete-time hyperbolic. -/
theorem isDiscreteHyperbolicFixedPt_of_hasFDerivAt_isSchurStable {g : E → E} {x₀ : E}
    {T : E →L[ℝ] E} (hg0 : g x₀ = x₀) (hgderiv : HasFDerivAt g T x₀) (hT : T.IsSchurStable) :
    IsDiscreteHyperbolicFixedPt g x₀ := ⟨hg0, T, hgderiv, hT.isDiscreteHyperbolic⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma hasFDerivAt_conj_cle_iff (e : E ≃L[ℝ] F) (g : E → E) (x₀ : E) (T : E →L[ℝ] E) :
    HasFDerivAt (fun y ↦ e (g (e.symm y)))
      ((e : E →L[ℝ] F).comp (T.comp (e.symm : F →L[ℝ] E))) (e x₀) ↔ HasFDerivAt g T x₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlin : (e.symm : F →L[ℝ] E).comp
        (((e : E →L[ℝ] F).comp (T.comp (e.symm : F →L[ℝ] E))).comp (e : E →L[ℝ] F)) = T := by
      ext x; simp
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hlin] using
      (e.symm : F →L[ℝ] E).hasFDerivAt.comp x₀ (h.comp x₀ (e : E →L[ℝ] F).hasFDerivAt)
  · simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      (e : E →L[ℝ] F).hasFDerivAt.comp (e x₀)
        ((by simpa using h : HasFDerivAt g T (e.symm (e x₀))).comp (e x₀)
          (e.symm : F →L[ℝ] E).hasFDerivAt)

/-- Discrete-time hyperbolic fixed points are invariant under conjugation by `e : E ≃L[ℝ] F`. -/
theorem isDiscreteHyperbolicFixedPt_conj_iff (e : E ≃L[ℝ] F) (g : E → E) (x₀ : E) :
    IsDiscreteHyperbolicFixedPt (fun y ↦ e (g (e.symm y))) (e x₀) ↔
      IsDiscreteHyperbolicFixedPt g x₀ := by
  refine ⟨fun ⟨h0, T', hT', hhyp⟩ ↦ ?_, fun ⟨h0, T, hT, hhyp⟩ ↦ ?_⟩
  · let T : E →L[ℝ] E := (e.symm : F →L[ℝ] E).comp (T'.comp (e : E →L[ℝ] F))
    have hT'eq : (e : E →L[ℝ] F).comp (T.comp (e.symm : F →L[ℝ] E)) = T' := by ext y; simp [T]
    exact ⟨e.injective (by simpa using h0), T,
      (hasFDerivAt_conj_cle_iff e g x₀ T).mp (hT'eq ▸ hT'),
      (ContinuousLinearMap.isDiscreteHyperbolic_conj_iff e T).mp (hT'eq ▸ hhyp)⟩
  · exact ⟨by simp [h0], (e : E →L[ℝ] F).comp (T.comp (e.symm : F →L[ℝ] E)),
      (hasFDerivAt_conj_cle_iff e g x₀ T).mpr hT,
      (ContinuousLinearMap.isDiscreteHyperbolic_conj_iff e T).mpr hhyp⟩

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_translate_iff (g : E → E) (x₀ : E) (T : E →L[ℝ] E) :
    HasFDerivAt (fun p ↦ g (p + x₀) - x₀) T 0 ↔ HasFDerivAt g T x₀ := by
  have hid : T.comp (ContinuousLinearMap.id ℝ E) = T := by ext x; simp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : HasFDerivAt (fun p : E ↦ g (p + x₀)) T (x₀ - x₀) := by
      simpa [sub_self, sub_add_cancel] using h.add_const x₀
    simpa only [Function.comp_def, sub_add_cancel, hid] using HasFDerivAt.comp
      (g := fun p : E ↦ g (p + x₀)) (f := fun x : E ↦ x - x₀) x₀ h1
      ((hasFDerivAt_id x₀).sub_const x₀)
  · have hg' : HasFDerivAt g T (0 + x₀) := by rwa [zero_add]
    simpa only [Function.comp_def, id_eq, hid] using
      (hg'.comp 0 ((hasFDerivAt_id (0 : E)).add_const x₀)).sub_const x₀

/-- Discrete-time hyperbolic fixed points are invariant under translating the fixed point to `0`. -/
theorem isDiscreteHyperbolicFixedPt_translate_iff (g : E → E) (x₀ : E) :
    IsDiscreteHyperbolicFixedPt (fun p ↦ g (p + x₀) - x₀) 0 ↔
      IsDiscreteHyperbolicFixedPt g x₀ := by
  simp only [isDiscreteHyperbolicFixedPt_iff, zero_add, sub_eq_zero, hasFDerivAt_translate_iff]

/-- Compatibility bridge between `Dynamics.IsDiscreteHyperbolicFixedPt` and
`Dynamics.IsDiscreteHyperbolicPt`. -/
theorem isDiscreteHyperbolicFixedPt_iff_isDiscreteHyperbolicPt {g : E → E} {x₀ : E} :
    IsDiscreteHyperbolicFixedPt g x₀ ↔ IsDiscreteHyperbolicPt g x₀ := by
  rw [isDiscreteHyperbolicFixedPt_iff, isDiscreteHyperbolicPt_iff]
  refine ⟨fun ⟨hg0, T, hT, hhyp⟩ ↦ ⟨hg0, hT.differentiableAt, ?_⟩, fun ⟨hg0, hdiff, hhyp⟩ ↦
    ⟨hg0, fderiv ℝ g x₀, hdiff.hasFDerivAt,
      ContinuousLinearMap.isDiscreteHyperbolic_iff_toLinearMap.mpr hhyp⟩⟩
  rw [hT.fderiv, ← ContinuousLinearMap.isDiscreteHyperbolic_iff_toLinearMap]
  exact hhyp

end HyperbolicFixedPt

/-! ### 3. Discrete Indirect Lyapunov Theorem — Stable Branch -/

section DiscreteIndirectStable

private lemma inner_toEuclideanCLM_eq_dotProduct {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) P v⟫_ℝ = u.ofLp ⬝ᵥ (P *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct, mul_comm]

private lemma dotProduct_mulVec_symm {m : Type*} [Fintype m] {P : Matrix m m ℝ}
    (hP : P.IsHermitian) (a b : m → ℝ) : a ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ a) := by
  calc a ⬝ᵥ (P *ᵥ b) = (a ᵥ* P) ⬝ᵥ b := Matrix.dotProduct_mulVec _ _ _
    _ = (Pᵀ *ᵥ a) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ a) ⬝ᵥ b := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq]
    _ = b ⬝ᵥ (P *ᵥ a) := dotProduct_comm _ _

private lemma exists_ball_discreteExpDecay_euclidean {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {M : Matrix (Fin d) (Fin d) ℝ}
    {r : ℝ} (hr : 0 < r) (hh0 : h 0 = 0)
    (hhderiv : HasFDerivAt h (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0) (hM : M.IsSchurStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u₀ : EuclideanSpace ℝ (Fin d), ‖u₀‖ < δ → ∀ k : ℕ,
        ‖h^[k] u₀‖ < r ∧ ‖h^[k] u₀‖ ≤ K * θ ^ k * ‖u₀‖ := by
  obtain ⟨P, ⟨hstein, hP⟩, -⟩ :=
    Matrix.isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap.mp hM 1 Matrix.PosDef.one
  obtain ⟨c₁, c₂, hc₁, hc₂, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ u.ofLp ⬝ᵥ (P *ᵥ u.ofLp)
  have hV_low : ∀ u, c₁ * ‖u‖ ^ 2 ≤ V u := fun u ↦ by
    simpa [V, Matrix.toQuadraticForm'_apply] using (hP_bds () u).1
  let c₂' : ℝ := max c₂ 1; have hc₂'1 : 1 ≤ c₂' := le_max_right c₂ 1
  have hc₂' : 0 < c₂' := (by linarith)
  have hV_up : ∀ u, V u ≤ c₂' * ‖u‖ ^ 2 := fun u ↦
    le_trans (by simpa [V, Matrix.toQuadraticForm'_apply] using (hP_bds () u).2)
      (mul_le_mul_of_nonneg_right (le_max_left c₂ 1) (sq_nonneg _))
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) M; let Pclm := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hV_lin : ∀ u, V (L u) = V u - ‖u‖ ^ 2 := fun u ↦ by
    have hdiff := Matrix.dotProduct_steinLinearMap_mulVec M P u.ofLp
    rw [hstein, Matrix.one_mulVec] at hdiff
    have hnorm : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq u
    dsimp only [V]; rw [show (L u).ofLp = M *ᵥ u.ofLp by simp [L], hnorm]; linarith
  have hV_add : ∀ a b, V (a + b) = V a + 2 * ⟪a, Pclm b⟫_ℝ + V b := fun a b ↦ by
    have hin : ⟪a, Pclm b⟫_ℝ = a.ofLp ⬝ᵥ (P *ᵥ b.ofLp) := inner_toEuclideanCLM_eq_dotProduct P a b
    dsimp only [V]
    rw [show (a + b).ofLp = a.ofLp + b.ofLp from rfl, hin, Matrix.mulVec_add, dotProduct_add,
      add_dotProduct, add_dotProduct, dotProduct_mulVec_symm hP.isHermitian b.ofLp a.ofLp]; ring
  let C : ℝ := 2 * ‖Pclm‖ * ‖L‖ + c₂' + 1; have hC : 0 < C := by positivity
  let ε₀ : ℝ := min 1 (1 / (2 * C))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_leC : ε₀ ≤ 1 / (2 * C) := min_le_right _ _
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hhderiv.isLittleO hε₀_pos)
  let ρ : ℝ := min r ρ₁; have hρ : 0 < ρ := lt_min hr hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  let q : ℝ := 1 - 1 / (2 * c₂'); have h2c : 0 < 2 * c₂' := (by linarith)
  have hq_ge : 1 / 2 ≤ q := by
    have hdiv : 1 / (2 * c₂') ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    dsimp [q]; linarith
  have hq_pos : 0 < q := (by linarith)
  have hq_lt : q < 1 := by dsimp [q]; linarith [div_pos one_pos h2c]
  let θ : ℝ := Real.sqrt q; let K : ℝ := max 1 (Real.sqrt (c₂' / c₁))
  let δ : ℝ := min (r / 2) (Real.sqrt (Bbar / c₂'))
  refine ⟨δ, ⟨lt_min (half_pos hr) (Real.sqrt_pos.mpr (div_pos hBbar hc₂')),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩, K, le_max_left _ _, θ,
    ⟨Real.sqrt_pos.mpr hq_pos, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq_lt)⟩,
    fun u₀ hu₀ ↦ ?_⟩
  have hbelow : ∀ u, V u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hV_low u).trans hu) hc₁) (by positivity)
  have hstep : ∀ u, V u ≤ Bbar → V (h u) ≤ q * V u := fun u hu ↦ by
    have hu_lt : dist u 0 < ρ₁ := by
      rw [dist_zero_right]
      exact (hbelow u hu).trans_lt ((half_lt_self hρ).trans_le (min_le_right r ρ₁))
    have hw_le : ‖h u - L u‖ ≤ ε₀ * ‖u‖ := by simpa [hh0, L] using hrem hu_lt
    set w : EuclideanSpace ℝ (Fin d) := h u - L u
    have hin_le : 2 * ⟪L u, Pclm w⟫_ℝ ≤ 2 * ‖Pclm‖ * ‖L‖ * ε₀ * ‖u‖ ^ 2 := by
      have h1 : ⟪L u, Pclm w⟫_ℝ ≤ ‖L u‖ * ‖Pclm w‖ := real_inner_le_norm _ _
      have h4 := mul_le_mul (L.le_opNorm u)
        ((Pclm.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
      linarith [show 2 * ((‖L‖ * ‖u‖) * (‖Pclm‖ * (ε₀ * ‖u‖))) =
        2 * ‖Pclm‖ * ‖L‖ * ε₀ * ‖u‖ ^ 2 by ring]
    have hVw_le : V w ≤ c₂' * ε₀ * ‖u‖ ^ 2 := by
      calc V w ≤ c₂' * ‖w‖ ^ 2 := hV_up w
        _ ≤ c₂' * (ε₀ * ‖u‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) hc₂'.le
        _ = (c₂' * ε₀ * ε₀) * ‖u‖ ^ 2 := by ring
        _ ≤ (c₂' * ε₀) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (mul_nonneg hc₂'.le hε₀_pos.le) hε₀_le1) (sq_nonneg _)
    have hcomb : (2 * ‖Pclm‖ * ‖L‖ + c₂') * ε₀ ≤ 1 / 2 :=
      (mul_le_mul (by dsimp [C]; linarith) hε₀_leC hε₀_pos.le hC.le).trans_eq
        (by field_simp [hC.ne'])
    have hrem_le : 2 * ⟪L u, Pclm w⟫_ℝ + V w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      calc 2 * ⟪L u, Pclm w⟫_ℝ + V w
          ≤ 2 * ‖Pclm‖ * ‖L‖ * ε₀ * ‖u‖ ^ 2 + c₂' * ε₀ * ‖u‖ ^ 2 := add_le_add hin_le hVw_le
        _ = ((2 * ‖Pclm‖ * ‖L‖ + c₂') * ε₀) * ‖u‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hcomb (sq_nonneg _)
    have hVu_div : V u / c₂' ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂').mpr (by rw [mul_comm]; exact hV_up u)
    rw [show h u = L u + w by simp [w], hV_add, hV_lin]
    linarith [show q * V u = V u - (1 / 2 : ℝ) * (V u / c₂') by dsimp [q]; ring]
  have hV0 : V u₀ ≤ Bbar := by
    have hsq : ‖u₀‖ ^ 2 ≤ Bbar / c₂' := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hu₀.le.trans (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (div_pos hBbar hc₂').le] at this
    calc V u₀ ≤ c₂' * ‖u₀‖ ^ 2 := hV_up u₀
      _ ≤ c₂' * (Bbar / c₂') := mul_le_mul_of_nonneg_left hsq hc₂'.le
      _ = Bbar := mul_div_cancel₀ Bbar hc₂'.ne'
  have hind : ∀ k : ℕ, V (h^[k] u₀) ≤ Bbar ∧ V (h^[k] u₀) ≤ q ^ k * V u₀ := fun k ↦ by
    induction k with
    | zero => exact ⟨hV0, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']; have hs := hstep (h^[k] u₀) ih.1
      refine ⟨hs.trans ((mul_le_mul_of_nonneg_left ih.1 hq_pos.le).trans
        (mul_le_of_le_one_left hBbar.le hq_lt.le)), ?_⟩
      calc V (h (h^[k] u₀)) ≤ q * V (h^[k] u₀) := hs
        _ ≤ q * (q ^ k * V u₀) := mul_le_mul_of_nonneg_left ih.2 hq_pos.le
        _ = q ^ (k + 1) * V u₀ := by rw [pow_succ']; ring
  intro k; obtain ⟨hVk_bar, hVk_pow⟩ := hind k
  refine ⟨(hbelow (h^[k] u₀) hVk_bar).trans_lt ((half_lt_self hρ).trans_le (min_le_left r ρ₁)),
    le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 : c₁ * ‖h^[k] u₀‖ ^ 2 ≤ q ^ k * (c₂' * ‖u₀‖ ^ 2) :=
    (hV_low _).trans (hVk_pow.trans (mul_le_mul_of_nonneg_left (hV_up u₀) (pow_nonneg hq_pos.le k)))
  have h2 : ‖h^[k] u₀‖ ^ 2 ≤ (c₂' / c₁) * q ^ k * ‖u₀‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  have hθsq : (θ ^ k) ^ 2 = q ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hq_pos.le]
  have hKsq : c₂' / c₁ ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (c₂' / c₁))) 2
    rwa [Real.sq_sqrt (div_pos hc₂' hc₁).le] at this
  calc ‖h^[k] u₀‖ ^ 2 ≤ (c₂' / c₁) * q ^ k * ‖u₀‖ ^ 2 := h2
    _ ≤ K ^ 2 * q ^ k * ‖u₀‖ ^ 2 := by gcongr
    _ = (K * θ ^ k * ‖u₀‖) ^ 2 := by rw [mul_pow, mul_pow, hθsq]

/-- **Discrete Poincaré–Lyapunov theorem (quantitative ball and exponential decay)**: if
`g : E → E` on a finite-dimensional real normed space has fixed point `g x₀ = x₀` and
Schur-stable Fréchet derivative `T` at `x₀`, then for every prescribed radius `r > 0`, there exist
`δ ∈ (0, r)`, `K ≥ 1`, and `θ ∈ (0, 1)` such that every forward orbit starting within `δ` of `x₀`
remains in the open `r`-ball around `x₀` and decays exponentially:
`‖g^[k] y₀ - x₀‖ < r` and `‖g^[k] y₀ - x₀‖ ≤ K * θ ^ k * ‖y₀ - x₀‖` for all `k : ℕ`. -/
theorem exists_ball_discreteExpDecay_of_hasFDerivAt_isSchurStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} {T : E →L[ℝ] E} {r : ℝ} (hr : 0 < r)
    (hg0 : g x₀ = x₀) (hgderiv : HasFDerivAt g T x₀) (hT : T.IsSchurStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ y₀ : E, ‖y₀ - x₀‖ < δ → ∀ k : ℕ,
        ‖g^[k] y₀ - x₀‖ < r ∧ ‖g^[k] y₀ - x₀‖ ≤ K * θ ^ k * ‖y₀ - x₀‖ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, 1, le_rfl, 1 / 2,
      ⟨by norm_num, by norm_num⟩, fun y₀ _ k ↦ ?_⟩
    simp [Subsingleton.elim (g^[k] y₀ - x₀) 0, Subsingleton.elim (y₀ - x₀) 0, hr]
  · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
    let B : H →L[ℝ] H := (e : E →L[ℝ] H).comp (T.comp (e.symm : H →L[ℝ] E))
    let M := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm B
    have hBM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = B :=
      StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℝ)) B
    have hM : M.IsSchurStable := by
      rw [← Matrix.isSchurStable_toEuclideanCLM_iff, hBM]
      exact (ContinuousLinearMap.isSchurStable_conj_iff e T).mpr hT
    let g₀ : E → E := fun p ↦ g (p + x₀) - x₀; let h : H → H := fun u ↦ e (g₀ (e.symm u))
    have hhderiv : HasFDerivAt h (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0 := by
      rw [hBM]; simpa only [h, ContinuousLinearEquiv.symm_apply_apply, map_zero] using
        ((hasFDerivAt_conj_cle_iff e g₀ 0 T).mpr ((hasFDerivAt_translate_iff g x₀ T).mpr hgderiv))
    have hC₁ : 0 < ‖(e : E →L[ℝ] H)‖ := norm_pos_iff.mpr fun h0 ↦
      let ⟨v, hv⟩ := exists_ne (0 : E); hv (e.injective (by simpa using DFunLike.congr_fun h0 v))
    have hC₂ : 0 < ‖(e.symm : H →L[ℝ] E)‖ := norm_pos_iff.mpr fun h0 ↦
      let ⟨v, hv⟩ := exists_ne (0 : E); hv (by simpa using DFunLike.congr_fun h0 (e v))
    let C₁ : ℝ := ‖(e : E →L[ℝ] H)‖; let C₂ : ℝ := ‖(e.symm : H →L[ℝ] E)‖
    obtain ⟨δH, ⟨hδH_pos, _⟩, KH, hKH, θ, hθ, hdecH⟩ := exists_ball_discreteExpDecay_euclidean
      (r := r / C₂) (div_pos hr hC₂) (by simp [h, g₀, hg0]) hhderiv hM
    let δ : ℝ := min (r / 2) (δH / C₁); let K : ℝ := max 1 (C₂ * KH * C₁)
    refine ⟨δ, ⟨lt_min (half_pos hr) (div_pos hδH_pos hC₁),
      (min_le_left _ _).trans_lt (half_lt_self hr)⟩, K, le_max_left _ _, θ, hθ,
      fun y₀ hy₀ k ↦ ?_⟩
    have hu₀_norm : ‖e (y₀ - x₀)‖ ≤ C₁ * ‖y₀ - x₀‖ := (e : E →L[ℝ] H).le_opNorm (y₀ - x₀)
    have hu₀_lt : ‖e (y₀ - x₀)‖ < δH :=
      hu₀_norm.trans_lt ((mul_lt_mul_of_pos_left (hy₀.trans_le (min_le_right _ _)) hC₁).trans_eq
        (mul_div_cancel₀ δH hC₁.ne'))
    obtain ⟨hballH, hdec⟩ := hdecH (e (y₀ - x₀)) hu₀_lt k
    have hiter : h^[k] (e (y₀ - x₀)) = e (g^[k] y₀ - x₀) := by
      have h1 : h^[k] (e (y₀ - x₀)) = e (g₀^[k] (y₀ - x₀)) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using
          iterate_conj_cle e g₀ k (e (y₀ - x₀))
      rw [h1]; congr 1; simpa [g₀, sub_add_cancel] using iterate_translate_apply g x₀ k (y₀ - x₀)
    have hback : ‖g^[k] y₀ - x₀‖ ≤ C₂ * ‖h^[k] (e (y₀ - x₀))‖ := by
      rw [hiter]; simpa using (e.symm : H →L[ℝ] E).le_opNorm (e (g^[k] y₀ - x₀))
    refine ⟨hback.trans_lt ((mul_lt_mul_of_pos_left hballH hC₂).trans_eq
      (mul_div_cancel₀ r hC₂.ne')), ?_⟩
    have hKH0 : 0 ≤ KH := (by linarith); have hθk : 0 ≤ θ ^ k := pow_nonneg hθ.1.le k
    calc ‖g^[k] y₀ - x₀‖ ≤ C₂ * ‖h^[k] (e (y₀ - x₀))‖ := hback
      _ ≤ C₂ * (KH * θ ^ k * ‖e (y₀ - x₀)‖) := mul_le_mul_of_nonneg_left hdec hC₂.le
      _ ≤ C₂ * (KH * θ ^ k * (C₁ * ‖y₀ - x₀‖)) := by gcongr
      _ = (C₂ * KH * C₁) * θ ^ k * ‖y₀ - x₀‖ := by ring
      _ ≤ K * θ ^ k * ‖y₀ - x₀‖ := by gcongr; exact le_max_right _ _

/-- **Discrete Indirect Lyapunov Theorem (stable branch)**: if `g : E → E` on a finite-dimensional
real normed space satisfies `g x₀ = x₀` and `HasFDerivAt g T x₀` with `T.IsSchurStable`, then `x₀`
is discrete-time locally asymptotically stable for `g`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isSchurStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} {T : E →L[ℝ] E} (hg0 : g x₀ = x₀) (hgderiv : HasFDerivAt g T x₀)
    (hT : T.IsSchurStable) : IsDiscreteLocallyAsymptoticallyStable g x₀ := by
  rw [isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, _, _, _, _, hdec⟩ :=
      exists_ball_discreteExpDecay_of_hasFDerivAt_isSchurStable hε hg0 hgderiv hT
    exact ⟨δ, hδ.1, fun y₀ hy₀ k ↦ (hdec y₀ hy₀ k).1⟩
  · obtain ⟨δ, hδ, K, _, θ, hθ, hdec⟩ :=
      exists_ball_discreteExpDecay_of_hasFDerivAt_isSchurStable one_pos hg0 hgderiv hT
    refine ⟨δ, hδ.1, fun y₀ hy₀ ↦ ?_⟩
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hdec y₀ hy₀ k).2.trans_eq
        (show K * θ ^ k * ‖y₀ - x₀‖ = (K * ‖y₀ - x₀‖) * θ ^ k by ring))
      (by simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul (K * ‖y₀ - x₀‖))

/-- If `g : E → E` satisfies `g x₀ = x₀` and `HasFDerivAt g T x₀` with `T.IsSchurStable`, then
`x₀` is discrete-time Lyapunov stable for `g`. -/
theorem isDiscreteLyapunovStable_of_hasFDerivAt_isSchurStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} {T : E →L[ℝ] E} (hg0 : g x₀ = x₀) (hgderiv : HasFDerivAt g T x₀)
    (hT : T.IsSchurStable) : IsDiscreteLyapunovStable g x₀ :=
  (isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isSchurStable
    hg0 hgderiv hT).isDiscreteLyapunovStable

/-- **`C^1` corollary of the stable discrete indirect Lyapunov theorem**: if `g : E → E` is `C^1` at
a fixed point `x₀` and `fderiv ℝ g x₀` is Schur stable, then `x₀` is discrete-time locally
asymptotically stable for `g`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_contDiffAt_isSchurStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} (hg0 : g x₀ = x₀) (hg_c1 : ContDiffAt ℝ 1 g x₀)
    (hT : (fderiv ℝ g x₀).IsSchurStable) : IsDiscreteLocallyAsymptoticallyStable g x₀ :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isSchurStable hg0
    (hg_c1.differentiableAt one_ne_zero).hasFDerivAt hT

/-- **`C^2` corollary of the stable discrete indirect Lyapunov theorem**. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_contDiffAt_two_isSchurStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} (hg0 : g x₀ = x₀) (hg_c2 : ContDiffAt ℝ 2 g x₀)
    (hT : (fderiv ℝ g x₀).IsSchurStable) : IsDiscreteLocallyAsymptoticallyStable g x₀ :=
  isDiscreteLocallyAsymptoticallyStable_of_contDiffAt_isSchurStable hg0
    (hg_c2.of_le (by norm_num)) hT

/-- **Matrix-Jacobian specialization on `ι → ℝ`** of the stable discrete indirect Lyapunov
theorem. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isSchurStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ}
    {J : Matrix ι ι ℝ} (hg0 : g x₀ = x₀)
    (hgderiv : HasFDerivAt g (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsSchurStable) : IsDiscreteLocallyAsymptoticallyStable g x₀ :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isSchurStable hg0 hgderiv
    ((Matrix.isSchurStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)

/-- **Euclidean matrix-Jacobian specialization on `EuclideanSpace ℝ ι`** of the stable discrete
indirect Lyapunov theorem. -/
theorem isDiscreteLocallyAsymptoticallyStable_euclidean_of_hasFDerivAt_matrix_isSchurStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ ι} {J : Matrix ι ι ℝ} (hg0 : g x₀ = x₀)
    (hgderiv : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x₀) (hJ : J.IsSchurStable) :
    IsDiscreteLocallyAsymptoticallyStable g x₀ :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_isSchurStable hg0 hgderiv
    ((Matrix.isSchurStable_toEuclideanCLM_iff J).mpr hJ)

end DiscreteIndirectStable

/-! ### 4. Discrete Indirect Lyapunov Theorem — Unstable Branch Specializations -/

section DiscreteIndirectUnstable

/-- **Characteristic-polynomial form of the unstable discrete indirect Lyapunov theorem**: if
`g : E → E` on a finite-dimensional real normed space satisfies `g x₀ = x₀` and
`HasFDerivAt g T x₀` where `(T : E →ₗ[ℝ] E).charpoly` has a complex root `z` with `1 < ‖z‖`
(with no invertibility assumption on `T`), then `x₀` is not discrete-time Lyapunov stable for
`g`. -/
theorem not_isDiscreteLyapunovStable_of_charpoly_exists_norm_gt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} {T : E →L[ℝ] E} (hg0 : g x₀ = x₀) (hgderiv : HasFDerivAt g T x₀)
    (heig : ∃ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLyapunovStable g x₀ := by
  obtain ⟨z, hz, hgt⟩ := heig
  exact not_isDiscreteLyapunovStable_of_hasFDerivAt_exists_norm_gt_one hg0 hgderiv
    ⟨z, (mem_complexifiedSpectrum_iff_aeval_charpoly T.toLinearMap z).mpr hz, hgt⟩

/-- **Characteristic-polynomial local asymptotic instability corollary**: if `g x₀ = x₀`,
`HasFDerivAt g T x₀`, and `(T : E →ₗ[ℝ] E).charpoly` has a complex root `z` with `1 < ‖z‖`, then
`x₀` is not discrete-time locally asymptotically stable for `g`. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_charpoly_norm_gt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} {T : E →L[ℝ] E} (hg0 : g x₀ = x₀) (hgderiv : HasFDerivAt g T x₀)
    (heig : ∃ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLocallyAsymptoticallyStable g x₀ := fun h ↦
  not_isDiscreteLyapunovStable_of_charpoly_exists_norm_gt_one
    hg0 hgderiv heig h.isDiscreteLyapunovStable

/-- **`C^1` corollary of the unstable discrete indirect Lyapunov theorem**. -/
theorem not_isDiscreteLyapunovStable_of_contDiffAt_exists_norm_gt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} (hg0 : g x₀ = x₀) (hg_c1 : ContDiffAt ℝ 1 g x₀)
    (heig : ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ g x₀ : E →ₗ[ℝ] E).charpoly) = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLyapunovStable g x₀ :=
  not_isDiscreteLyapunovStable_of_charpoly_exists_norm_gt_one hg0
    (hg_c1.differentiableAt one_ne_zero).hasFDerivAt heig

/-- **`C^2` corollary of the unstable discrete indirect Lyapunov theorem**. -/
theorem not_isDiscreteLyapunovStable_of_contDiffAt_two_exists_norm_gt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {x₀ : E} (hg0 : g x₀ = x₀) (hg_c2 : ContDiffAt ℝ 2 g x₀)
    (heig : ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ g x₀ : E →ₗ[ℝ] E).charpoly) = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLyapunovStable g x₀ :=
  not_isDiscreteLyapunovStable_of_contDiffAt_exists_norm_gt_one hg0 (hg_c2.of_le (by norm_num)) heig

/-- **Euclidean matrix-Jacobian specialization on `EuclideanSpace ℝ ι`** of the unstable discrete
indirect Lyapunov theorem. -/
theorem not_isDiscreteLyapunovStable_euclidean_of_hasFDerivAt_matrix_exists_norm_gt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ ι} {J : Matrix ι ι ℝ} (hg0 : g x₀ = x₀)
    (hgderiv : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x₀)
    (heig : ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLyapunovStable g x₀ :=
  not_isDiscreteLyapunovStable_of_charpoly_exists_norm_gt_one hg0 hgderiv <| by
    simpa only [Matrix.charpoly_toEuclideanCLM] using heig

end DiscreteIndirectUnstable

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Nonlinear Schur-stable planar witness (`Fin 2`)**: the map
`g (x, y) = (x / 2 + y ^ 2, y / 3 - x ^ 2)` has a discrete-time hyperbolic fixed point at `0` with
Schur-stable Jacobian `diag(1 / 2, 1 / 3)`, and is therefore discrete-time locally asymptotically
stable at `0`. -/
theorem discreteNonlinearSchur_finTwo_witness :
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![1 / 2 * x 0 + x 1 ^ 2, 1 / 3 * x 1 - x 0 ^ 2]
    IsDiscreteHyperbolicFixedPt g 0 ∧ IsDiscreteLocallyAsymptoticallyStable g 0 := by
  dsimp only
  set g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![1 / 2 * x 0 + x 1 ^ 2, 1 / 3 * x 1 - x 0 ^ 2]
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 3]]
  let prj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
  have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g]
  have hsq (i : Fin 2) : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x i ^ 2) 0 0 :=
    (((prj i).hasFDerivAt (x := (0 : Fin 2 → ℝ))).pow 2).congr_fderiv (by ext; simp)
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ g x 0) ((1 / 2 : ℝ) • prj 0) 0 := by
    rw [← add_zero ((1 / 2 : ℝ) • prj 0)]
    convert (((1 / 2 : ℝ) • prj 0).hasFDerivAt (x := (0 : Fin 2 → ℝ))).fun_add (hsq 1)
    simp [g, prj]
  have hp1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ g x 1) ((1 / 3 : ℝ) • prj 1) 0 := by
    rw [← sub_zero ((1 / 3 : ℝ) • prj 1)]
    convert (((1 / 3 : ℝ) • prj 1).hasFDerivAt (x := (0 : Fin 2 → ℝ))).fun_sub (hsq 0)
    simp [g, prj]
  have hpi : HasFDerivAt g (LinearMap.toContinuousLinearMap J.mulVecLin) 0 := by
    rw [show LinearMap.toContinuousLinearMap J.mulVecLin =
        ContinuousLinearMap.pi ![(1 / 2 : ℝ) • prj 0, (1 / 3 : ℝ) • prj 1] by
      ext x i; fin_cases i <;> simp [J, prj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    exact hasFDerivAt_pi'.mpr fun i ↦ by fin_cases i <;> [exact hp0; exact hp1]
  have hJ_schur : J.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_aeval_charpoly_norm_lt_one]; intro z hz
    have hchar : aeval z J.charpoly = (z - 1 / 2) * (z - 1 / 3) := by
      rw [Matrix.charpoly_fin_two, show J.trace = 5 / 6 by rw [Matrix.trace_fin_two]; norm_num [J],
        show J.det = 1 / 6 by rw [Matrix.det_fin_two]; norm_num [J]]; simp; ring
    rcases mul_eq_zero.mp (hchar ▸ hz) with h1 | h2
    · rw [sub_eq_zero.mp h1]; norm_num
    · rw [sub_eq_zero.mp h2]; norm_num
  exact ⟨isDiscreteHyperbolicFixedPt_of_hasFDerivAt_isSchurStable hg0 hpi
      ((Matrix.isSchurStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ_schur),
    isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isSchurStable hg0 hpi hJ_schur⟩

/-- **Unstable saddle witness with a zero eigenvalue (`Fin 2`)**: the map `(x, y) ↦ (2 x, 0)` has
a discrete-time hyperbolic fixed point at `0`, zero is a root of its Jacobian's characteristic
polynomial (so the linearization is singular), and `0` is not discrete-time Lyapunov stable. -/
theorem discreteUnstableZeroEigen_finTwo_witness :
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![2 * x 0, 0]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
    aeval (0 : ℂ) J.charpoly = 0 ∧
      IsDiscreteHyperbolicFixedPt g 0 ∧ ¬ IsDiscreteLyapunovStable g 0 := by
  dsimp only; set g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![2 * x 0, 0]
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
  have hchar : ∀ z : ℂ, aeval z J.charpoly = (z - 2) * z := fun z ↦ by
    rw [Matrix.charpoly_fin_two, show J.trace = 2 by rw [Matrix.trace_fin_two]; norm_num [J],
      show J.det = 0 by rw [Matrix.det_fin_two]; norm_num [J]]; simp; ring
  have hderiv : HasFDerivAt g (LinearMap.toContinuousLinearMap J.mulVecLin) 0 := by
    rw [show g = ⇑(LinearMap.toContinuousLinearMap J.mulVecLin) by
      ext x i; fin_cases i <;> simp [g, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    exact (LinearMap.toContinuousLinearMap J.mulVecLin).hasFDerivAt
  have hJ_hyp : J.IsDiscreteHyperbolic := by
    rw [Matrix.isDiscreteHyperbolic_iff]; intro z hz
    rcases mul_eq_zero.mp (hchar z ▸ hz) with h2 | h0
    · rw [sub_eq_zero.mp h2]; norm_num
    · rw [h0, norm_zero]; norm_num
  refine ⟨by rw [hchar 0, mul_zero],
    ⟨by ext i; fin_cases i <;> simp [g], LinearMap.toContinuousLinearMap J.mulVecLin, hderiv,
      (Matrix.isDiscreteHyperbolic_toContinuousLinearMap_mulVecLin_iff J).mpr hJ_hyp⟩,
    not_isDiscreteLyapunovStable_of_hasFDerivAt_matrix_exists_norm_gt_one
      (by ext i; fin_cases i <;> simp [g]) hderiv
      ⟨(2 : ℂ), by rw [hchar 2, sub_self, zero_mul], by rw [Complex.norm_ofNat]; norm_num⟩⟩

/-- **Non-hyperbolic unit-circle boundary sharpness witness (`ℝ`)**: the map `g x = x - x ^ 3` has
fixed point `0` with derivative `id` (eigenvalue `1` on the unit circle), so `0` is not a
discrete-time hyperbolic fixed point, yet `0` is nevertheless discrete-time locally asymptotically
stable. -/
theorem discreteUnitCircleBoundary_real_witness :
    let g : ℝ → ℝ := fun x ↦ x - x ^ 3
    ¬ IsDiscreteHyperbolicFixedPt g 0 ∧ IsDiscreteLocallyAsymptoticallyStable g 0 := by
  dsimp only; set g : ℝ → ℝ := fun x ↦ x - x ^ 3
  have hg0 : g 0 = 0 := by norm_num [g]
  have hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ ℝ) 0 := by
    have hd : HasDerivAt g (1 : ℝ) 0 := by
      simpa [g] using ((hasDerivAt_id (0 : ℝ)).fun_sub
        (by simpa using hasDerivAt_pow 3 (0 : ℝ))).congr_deriv (sub_zero 1)
    simpa [show ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
      ContinuousLinearMap.id ℝ ℝ by ext; simp] using hd.hasFDerivAt
  have hnot_hyp : ¬ IsDiscreteHyperbolicFixedPt g 0 := fun ⟨_, _, hT, hhyp⟩ ↦
    ContinuousLinearMap.not_isDiscreteHyperbolic_id (hT.unique hderiv ▸ hhyp)
  have hstep : ∀ x : ℝ, |x| ≤ 1 / 2 → |g x| ≤ |x| ∧ |g x| = |x| * (1 - x ^ 2) := fun x hx ↦ by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hx]
    have habs : |g x| = |x| * (1 - x ^ 2) := by
      rw [show g x = x * (1 - x ^ 2) by dsimp [g]; ring, abs_mul,
        abs_of_nonneg (show 0 ≤ 1 - x ^ 2 by linarith)]
    exact ⟨habs.le.trans (mul_le_of_le_one_right (abs_nonneg x) (by linarith [sq_nonneg x])), habs⟩
  have hstab : IsDiscreteLyapunovStable g 0 := by
    rw [isDiscreteLyapunovStable_iff_norm]
    refine fun ε hε ↦ ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun y₀ hy₀ k ↦ ?_⟩
    have hy0_le : |y₀| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using (hy₀.le.trans (min_le_left _ _))
    have hind : ∀ m : ℕ, |g^[m] y₀| ≤ |y₀| := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply']; exact (hstep _ (ih.trans hy0_le)).1.trans ih
    simpa [Real.norm_eq_abs] using
      (hind k).trans_lt (by simpa [Real.norm_eq_abs] using hy₀.trans_le (min_le_right _ _))
  have hattr : IsDiscreteLocallyAttracting g 0 := by
    refine ⟨hg0, 1 / 2, by norm_num, fun y₀ hy₀ ↦ ?_⟩
    have hy0_le : |y₀| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hy₀.le
    let a : ℕ → ℝ := fun k ↦ |g^[k] y₀|
    have ha_succ_eq : ∀ k : ℕ, a (k + 1) = |g (g^[k] y₀)| := fun k ↦ by
      change |g^[k + 1] y₀| = _; rw [Function.iterate_succ_apply']
    have ha_le : ∀ k : ℕ, a k ≤ 1 / 2 := fun k ↦ by
      induction k with
      | zero => simpa [a] using hy0_le
      | succ k ih => rw [ha_succ_eq]; exact (hstep _ ih).1.trans ih
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
      rw [ha_succ_eq]; exact (hstep _ (ha_le k)).1
    have ha_lim : Tendsto a atTop (𝓝 (⨅ k, a k)) :=
      tendsto_atTop_ciInf ha_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩
    set L : ℝ := ⨅ k, a k
    have ha_succ : Tendsto (fun k ↦ a (k + 1)) atTop (𝓝 (L * (1 - L ^ 2))) := by
      have hrec : (fun k ↦ a (k + 1)) = fun k ↦ a k * (1 - (a k) ^ 2) := funext fun k ↦ by
        rw [ha_succ_eq, (hstep _ (ha_le k)).2]; dsimp [a]; rw [sq_abs]
      rw [hrec]; exact ha_lim.mul (tendsto_const_nhds.sub (ha_lim.pow 2))
    have hL_eq : L = L * (1 - L ^ 2) :=
      tendsto_nhds_unique (ha_lim.comp (tendsto_add_atTop_nat 1)) ha_succ
    rw [eq_zero_of_pow_eq_zero (by linarith : L ^ 3 = 0)] at ha_lim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [a, Real.norm_eq_abs] using ha_lim)
  exact ⟨hnot_hyp,
    isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_locallyAttracting.mpr ⟨hstab, hattr⟩⟩

end Witnesses

end Dynamics
