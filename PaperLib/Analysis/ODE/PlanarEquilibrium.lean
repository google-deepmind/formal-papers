module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarStability

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Autonomous Equilibrium Stability, Planar Indirect Lyapunov and Saddle Theorems, and Scalar Models

General autonomous ODE stability predicates on real normed spaces, indirect linearization theorems
for planar autonomous systems, planar Hurwitz eigenvalue classification, and closed-form scalar
exponential and logistic ODE solutions.

## Main declarations

* **Autonomous stability predicates**: `ODE.IsPositivelyInvariant`, `ODE.IsLyapunovStable`,
  `ODE.IsLocallyAsymptoticallyStable`, `ODE.IsGloballyAsymptoticallyStableIn`,
  `ODE.IsLyapunovStable.norm_lt_of_global`,
  `ODE.IsGloballyAsymptoticallyStableIn.isLocallyAsymptoticallyStable`,
  `ODE.isLyapunovStable_conj_iff`, `ODE.isLocallyAsymptoticallyStable_conj_iff`.
* **Planar Indirect Lyapunov Theorem**: `ODE.prodMatrixCLM`,
  `ODE.isGloballyAsymptoticallyStableIn_prodMatrixCLM`,
  `ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz`,
  `ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_charpoly_re_neg`,
  `ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz`.
* **Planar Saddle Instability & Hurwitz Trichotomy**:
  `ODE.not_isLyapunovStable_of_hasFDerivAt_det_neg_of_locallyLipschitz`,
  `ODE.not_isLyapunovStable_of_contDiffAt_det_neg`,
  `ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg`,
  `ODE.charpoly_finTwo_stableFocus`, `ODE.charpoly_finTwo_stableNode`,
  `ODE.charpoly_finTwo_degenerateStableNode`, `ODE.charpoly_finTwo_hurwitz_trichotomy`.
* **Scalar exponential & logistic ODEs**: `ODE.pos_of_hasDerivWithinAt_mul`,
  `ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg`, `ODE.eq_logistic_of_hasDerivWithinAt`.
* **Witnesses**: `ODE.stableFocusMatrix`, `ODE.saddleMatrix`,
  `ODE.isGloballyAsymptoticallyStableIn_stableFocusMatrix`,
  `ODE.not_isLyapunovStable_saddleMatrix`, `ODE.planarEquilibrium_nonlinear_witnesses`.

## References

* Jingjing Lyu, Pamela J. Schofield, Kristen M. Reaver, Matthew Beauregard, Rana D. Parshad, *A
  Comparison of the Trojan Y Chromosome Strategy to Harvesting Models for Eradication of
  Non-Native Species*, arXiv:1810.08279 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Autonomous Equilibrium Stability Predicates -/

section StabilityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `Ω ⊆ E` is **positively invariant** for an autonomous vector field `f : E → E` if every
global forward ODE solution starting in `Ω` remains in `Ω` for all `t ≥ 0`. -/
def IsPositivelyInvariant (f : E → E) (Ω : Set E) : Prop :=
  ∀ x : ℝ → E, IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ Ω → ∀ t ≥ 0, x t ∈ Ω

theorem isPositivelyInvariant_def (f : E → E) (Ω : Set E) :
    IsPositivelyInvariant f Ω =
      (∀ x : ℝ → E, IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ Ω → ∀ t ≥ 0, x t ∈ Ω) := rfl

@[grind =] theorem isPositivelyInvariant_iff {f : E → E} {Ω : Set E} :
    IsPositivelyInvariant f Ω ↔
      ∀ x : ℝ → E, IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ Ω → ∀ t ≥ 0, x t ∈ Ω := Iff.rfl

@[simp] theorem isPositivelyInvariant_univ (f : E → E) : IsPositivelyInvariant f univ :=
  fun _ _ _ _ _ ↦ mem_univ _

@[simp] theorem isPositivelyInvariant_empty (f : E → E) : IsPositivelyInvariant f ∅ :=
  fun _ _ h0 _ _ ↦ False.elim h0

/-- Positive invariance is preserved by binary intersection. -/
theorem IsPositivelyInvariant.inter {f : E → E} {Ω₁ Ω₂ : Set E}
    (h₁ : IsPositivelyInvariant f Ω₁) (h₂ : IsPositivelyInvariant f Ω₂) :
    IsPositivelyInvariant f (Ω₁ ∩ Ω₂) :=
  fun x hx hx0 t ht ↦ ⟨h₁ x hx hx0.1 t ht, h₂ x hx hx0.2 t ht⟩

/-- An equilibrium `x₀ : E` (`f x₀ = 0`) of `f : E → E` is **Lyapunov stable** if for every
`ε > 0` there exists `δ > 0` such that every local forward ODE solution on `[0, T]` (`T ≥ 0`)
starting within `δ` of `x₀` stays within `ε` of `x₀` on `[0, T]`. -/
def IsLyapunovStable (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol f univ (x 0) T x → ‖x 0 - x₀‖ < δ → ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε

theorem isLyapunovStable_def (f : E → E) (x₀ : E) :
    IsLyapunovStable f x₀ = (f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
      IsLocalForwardODESol f univ (x 0) T x → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε) := rfl

@[grind =] theorem isLyapunovStable_iff {f : E → E} {x₀ : E} :
    IsLyapunovStable f x₀ ↔ f x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
      IsLocalForwardODESol f univ (x 0) T x → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε := Iff.rfl

theorem IsLyapunovStable.apply_eq_zero {f : E → E} {x₀ : E} (h : IsLyapunovStable f x₀) :
    f x₀ = 0 := h.1

/-- Lyapunov stability controls every global forward ODE solution uniformly on `[0, ∞)`. -/
theorem IsLyapunovStable.norm_lt_of_global {f : E → E} {x₀ : E} (h : IsLyapunovStable f x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ → E, IsGlobalForwardODESol f univ (x 0) x → ‖x 0 - x₀‖ < δ →
      ∀ t ≥ 0, ‖x t - x₀‖ < ε :=
  let ⟨δ, hδ, hstab⟩ := h.2 ε hε
  ⟨δ, hδ, fun x hx h0 t ht ↦ hstab t ht x (hx.restrict_Icc ht) h0 t ⟨ht, le_rfl⟩⟩

/-- An equilibrium `x₀ : E` of `f : E → E` is **locally asymptotically stable** if it is Lyapunov
stable and there exists `δ > 0` such that every global forward ODE solution starting within `δ` of
`x₀` converges to `x₀` as `t → +∞`. -/
def IsLocallyAsymptoticallyStable (f : E → E) (x₀ : E) : Prop :=
  IsLyapunovStable f x₀ ∧ ∃ δ > 0, ∀ x : ℝ → E,
    IsGlobalForwardODESol f univ (x 0) x → ‖x 0 - x₀‖ < δ → Tendsto x atTop (𝓝 x₀)

theorem isLocallyAsymptoticallyStable_def (f : E → E) (x₀ : E) :
    IsLocallyAsymptoticallyStable f x₀ = (IsLyapunovStable f x₀ ∧ ∃ δ > 0, ∀ x : ℝ → E,
      IsGlobalForwardODESol f univ (x 0) x → ‖x 0 - x₀‖ < δ → Tendsto x atTop (𝓝 x₀)) := rfl

@[grind =] theorem isLocallyAsymptoticallyStable_iff {f : E → E} {x₀ : E} :
    IsLocallyAsymptoticallyStable f x₀ ↔ IsLyapunovStable f x₀ ∧ ∃ δ > 0, ∀ x : ℝ → E,
      IsGlobalForwardODESol f univ (x 0) x → ‖x 0 - x₀‖ < δ → Tendsto x atTop (𝓝 x₀) := Iff.rfl

theorem IsLocallyAsymptoticallyStable.isLyapunovStable {f : E → E} {x₀ : E}
    (h : IsLocallyAsymptoticallyStable f x₀) : IsLyapunovStable f x₀ := h.1

theorem IsLocallyAsymptoticallyStable.apply_eq_zero {f : E → E} {x₀ : E}
    (h : IsLocallyAsymptoticallyStable f x₀) : f x₀ = 0 := h.1.apply_eq_zero

/-- An equilibrium `x₀ ∈ Ω` of `f : E → E` is **globally asymptotically stable in `Ω`** if it is
Lyapunov stable and every global forward ODE solution starting in `Ω` converges to `x₀` as
`t → +∞`. -/
def IsGloballyAsymptoticallyStableIn (f : E → E) (Ω : Set E) (x₀ : E) : Prop :=
  x₀ ∈ Ω ∧ IsLyapunovStable f x₀ ∧ ∀ x : ℝ → E,
    IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ Ω → Tendsto x atTop (𝓝 x₀)

theorem isGloballyAsymptoticallyStableIn_def (f : E → E) (Ω : Set E) (x₀ : E) :
    IsGloballyAsymptoticallyStableIn f Ω x₀ = (x₀ ∈ Ω ∧ IsLyapunovStable f x₀ ∧ ∀ x : ℝ → E,
      IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ Ω → Tendsto x atTop (𝓝 x₀)) := rfl

@[grind =] theorem isGloballyAsymptoticallyStableIn_iff {f : E → E} {Ω : Set E} {x₀ : E} :
    IsGloballyAsymptoticallyStableIn f Ω x₀ ↔ x₀ ∈ Ω ∧ IsLyapunovStable f x₀ ∧ ∀ x : ℝ → E,
      IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ Ω → Tendsto x atTop (𝓝 x₀) := Iff.rfl

theorem IsGloballyAsymptoticallyStableIn.mem {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) : x₀ ∈ Ω := h.1

theorem IsGloballyAsymptoticallyStableIn.isLyapunovStable {f : E → E} {Ω : Set E} {x₀ : E}
    (h : IsGloballyAsymptoticallyStableIn f Ω x₀) : IsLyapunovStable f x₀ := h.2.1

/-- Global asymptotic stability in a neighborhood `Ω ∈ 𝓝 x₀` implies local asymptotic stability
at `x₀`. -/
theorem IsGloballyAsymptoticallyStableIn.isLocallyAsymptoticallyStable {f : E → E} {Ω : Set E}
    {x₀ : E} (h : IsGloballyAsymptoticallyStableIn f Ω x₀) (hΩ : Ω ∈ 𝓝 x₀) :
    IsLocallyAsymptoticallyStable f x₀ :=
  let ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  ⟨h.2.1, δ, hδ, fun x hx h0 ↦ h.2.2 x hx (hball (by rwa [Metric.mem_ball, dist_eq_norm]))⟩

end StabilityDefs

section StabilityEquiv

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

private lemma isLyapunovStable_conj_of (e : E ≃L[ℝ] F) {f : E → E} {x₀ : E}
    (hf : IsLyapunovStable f x₀) : IsLyapunovStable (fun y ↦ e (f (e.symm y))) (e x₀) := by
  refine ⟨by dsimp only; rw [e.symm_apply_apply, hf.1, map_zero], fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := hf.2 (ε / (‖(e : E →L[ℝ] F)‖ + 1)) (div_pos hε (by positivity))
  refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity),
    fun T hT y hy h0 t ht ↦ ?_⟩
  have hx : IsLocalForwardODESol f univ (e.symm (y 0)) T (fun s ↦ e.symm (y s)) :=
    ⟨hy.nonneg, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] using
        e.symm.hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using norm_cle_sub_lt e
    (hstab T hT (fun s ↦ e.symm (y s)) hx
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using norm_cle_sub_lt e.symm h0) t ht)

/-- Lyapunov stability is invariant under conjugation by a continuous linear equivalence
`e : E ≃L[ℝ] F`. -/
theorem isLyapunovStable_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) :
    IsLyapunovStable (fun y ↦ e (f (e.symm y))) (e x₀) ↔ IsLyapunovStable f x₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using isLyapunovStable_conj_of e.symm h,
   isLyapunovStable_conj_of e⟩

private lemma isLocallyAsymptoticallyStable_conj_of (e : E ≃L[ℝ] F) {f : E → E} {x₀ : E}
    (hf : IsLocallyAsymptoticallyStable f x₀) :
    IsLocallyAsymptoticallyStable (fun y ↦ e (f (e.symm y))) (e x₀) := by
  refine ⟨isLyapunovStable_conj_of e hf.1, ?_⟩
  obtain ⟨δ, hδ, hattr⟩ := hf.2
  refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity), fun y hy h0 ↦ ?_⟩
  have hx : IsGlobalForwardODESol f univ (e.symm (y 0)) (fun s ↦ e.symm (y s)) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] using
        e.symm.hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (e.continuous.tendsto x₀).comp (hattr (fun s ↦ e.symm (y s)) hx (by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using norm_cle_sub_lt e.symm h0))

/-- Local asymptotic stability is invariant under conjugation by a continuous linear equivalence
`e : E ≃L[ℝ] F`. -/
theorem isLocallyAsymptoticallyStable_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) :
    IsLocallyAsymptoticallyStable (fun y ↦ e (f (e.symm y))) (e x₀) ↔
      IsLocallyAsymptoticallyStable f x₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using
      isLocallyAsymptoticallyStable_conj_of e.symm h,
   isLocallyAsymptoticallyStable_conj_of e⟩

private lemma isLyapunovStable_translate_of (f : E → E) (x₀ : E) (hf : IsLyapunovStable f x₀) :
    IsLyapunovStable (fun p ↦ f (p + x₀)) 0 := by
  refine ⟨by simpa using hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδs⟩ := hf.2 ε hε
  refine ⟨δ, hδ, fun T hT y hy hinit t ht ↦ ?_⟩
  have hx : IsLocalForwardODESol f univ (y 0 + x₀) T (fun s ↦ y s + x₀) :=
    ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hy.hasDerivWithinAt hs).add_const x₀⟩
  simpa only [add_sub_cancel_right, sub_zero] using
    hδs T hT (fun s ↦ y s + x₀) hx (by simpa using hinit) t ht

end StabilityEquiv

/-! ### 2. Planar Matrix Linearization and Indirect Lyapunov Theorem -/

section PlanarIndirectLyapunov

/-- Continuous linear map on `ℝ × ℝ` induced by a `2 × 2` real matrix `M`, mapping
`(u, v) ↦ (M 0 0 * u + M 0 1 * v, M 1 0 * u + M 1 1 * v)`. -/
def prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem prodMatrixCLM_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM M =
      (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp, grind =] theorem prodMatrixCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    prodMatrixCLM M p = (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2) := rfl

@[simp, grind =] theorem prodMatrixCLM_zero : prodMatrixCLM 0 = 0 :=
  ContinuousLinearMap.ext fun p ↦ by simp

@[simp, grind =] theorem prodMatrixCLM_one : prodMatrixCLM 1 = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.ext fun p ↦ by simp

private def prodFinTwoCLE : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

private lemma prodFinTwoCLE_apply_zero (p : ℝ × ℝ) : prodFinTwoCLE p 0 = p.1 := rfl

private lemma prodFinTwoCLE_apply_one (p : ℝ × ℝ) : prodFinTwoCLE p 1 = p.2 := rfl

private lemma prod_norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma sum_sq_le_two_mul_prod_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _; have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
  nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2, norm_nonneg p]

private lemma prod_norm_eq_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    prodFinTwoCLE (prodMatrixCLM M p) = M *ᵥ prodFinTwoCLE p := by
  ext i; fin_cases i <;> simp [prodFinTwoCLE_apply_zero, prodFinTwoCLE_apply_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hasFDerivAt_conj_prodFinTwo {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ}
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ prodFinTwoCLE.symm (f (prodFinTwoCLE p)))
      (prodMatrixCLM M) (prodFinTwoCLE.symm x₀) := by
  have hf'' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap
      (prodFinTwoCLE (prodFinTwoCLE.symm x₀)) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hf'
  have hcomp := prodFinTwoCLE.symm.hasFDerivAt.comp (prodFinTwoCLE.symm x₀)
    (hf''.comp (prodFinTwoCLE.symm x₀) prodFinTwoCLE.hasFDerivAt)
  have hclm : prodMatrixCLM M = (prodFinTwoCLE.symm : (Fin 2 → ℝ) →L[ℝ] (ℝ × ℝ)).comp
      (M.mulVecLin.toContinuousLinearMap.comp (prodFinTwoCLE : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ))) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    ext <;> [simpa [prodFinTwoCLE] using congrFun (prod_norm_eq_mulVec M p) 0;
             simpa [prodFinTwoCLE] using congrFun (prod_norm_eq_mulVec M p) 1]
  rw [hclm]; exact hcomp

private lemma hurwitz_C_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < M.det) :
    0 < M.det + (Mᵀ * M).trace := by
  have : 0 ≤ (Mᵀ * M).trace := by rw [trace_transpose_mul_self_finTwo]; positivity
  linarith

private lemma hurwitz_quadForm_deriv {M : Matrix (Fin 2) (Fin 2) ℝ} {f : ℝ × ℝ → ℝ × ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} {t : ℝ} (hx : HasDerivWithinAt x (f (x t)) (Ici t) t) :
    let Q := planarHurwitzLyapunov M
    let w : ℝ → Fin 2 → ℝ := fun s ↦ prodFinTwoCLE (x s - x₀)
    let e : Fin 2 → ℝ := prodFinTwoCLE (f (x t) - prodMatrixCLM M (x t - x₀))
    HasDerivWithinAt (fun s ↦ w s ⬝ᵥ (Q *ᵥ w s))
      (2 * M.trace * M.det * ((x t - x₀).1 ^ 2 + (x t - x₀).2 ^ 2) + 2 * (e ⬝ᵥ (Q *ᵥ w t)))
      (Ici t) t := by
  intro Q w e
  have hw : HasDerivWithinAt w (prodFinTwoCLE (f (x t))) (Ici t) t := by
    simpa only [w, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      prodFinTwoCLE.hasFDerivAt.comp_hasDerivWithinAt t (hx.sub_const x₀)
  refine (hasDerivWithinAt_dotProduct_mulVec_finTwo Q hw).congr_deriv ?_
  have hsplit : prodFinTwoCLE (f (x t)) = M *ᵥ w t + e := by rw [← prod_norm_eq_mulVec]; simp [e]
  have hlin : (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) =
      2 * M.trace * M.det * ((x t - x₀).1 ^ 2 + (x t - x₀).2 ^ 2) := by
    rw [show (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) = w t ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ w t)
      by simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring,
      planarHurwitzLyapunov_mul_add_transpose_mul]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w, prodFinTwoCLE_apply_zero,
      prodFinTwoCLE_apply_one]; ring
  have hsym : w t ⬝ᵥ (Q *ᵥ e) = e ⬝ᵥ (Q *ᵥ w t) := by
    have h01 : Q 0 1 = Q 1 0 := by
      simpa using congrFun (congrFun (planarHurwitzLyapunov_transpose M) 1) 0
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring
  rw [hsplit, add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsym]; linarith

private lemma tendsto_const_mul_exp_neg_atTop (A : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-μ * t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using tendsto_const_nhds (x := A) |>.mul
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ))

private lemma abs_dotProduct_mulVec_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ × ℝ) :
    |prodFinTwoCLE p ⬝ᵥ (Q *ᵥ prodFinTwoCLE q)| ≤
      (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1) * ‖p‖ * ‖q‖ := by
  have ht : ∀ a b c : ℝ, |a| ≤ ‖p‖ → |c| ≤ ‖q‖ → |a * (b * c)| ≤ |b| * ‖p‖ * ‖q‖ := by
    intro a b c ha hc; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg p), abs_nonneg b]
  rw [show prodFinTwoCLE p ⬝ᵥ (Q *ᵥ prodFinTwoCLE q) =
      p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) + p.2 * (Q 1 0 * q.1) + p.2 * (Q 1 1 * q.2) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, prodFinTwoCLE_apply_zero,
      prodFinTwoCLE_apply_one]; ring]
  have ha1 := abs_add_le (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) + p.2 * (Q 1 0 * q.1))
    (p.2 * (Q 1 1 * q.2))
  nlinarith [ht p.1 (Q 0 0) q.1 (le_max_left _ _) (le_max_left _ _),
    ht p.1 (Q 0 1) q.2 (le_max_left _ _) (le_max_right _ _),
    ht p.2 (Q 1 0) q.1 (le_max_right _ _) (le_max_left _ _),
    ht p.2 (Q 1 1) q.2 (le_max_right _ _) (le_max_right _ _),
    abs_add_le (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2)) (p.2 * (Q 1 0 * q.1)),
    abs_add_le (p.1 * (Q 0 0 * q.1)) (p.1 * (Q 0 1 * q.2)), norm_nonneg p, norm_nonneg q]

private lemma continuousOn_planarQuadForm (Q : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : ℝ × ℝ)
    {x : ℝ → ℝ × ℝ} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun r ↦ prodFinTwoCLE (x r - x₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE (x r - x₀))) s :=
  (show Continuous fun p : ℝ × ℝ ↦ prodFinTwoCLE (p - x₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE (p - x₀)) by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, prodFinTwoCLE_apply_zero,
      prodFinTwoCLE_apply_one]; fun_prop).comp_continuousOn hx

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

/-- **Planar Indirect Lyapunov Theorem**: if `f : ℝ × ℝ → ℝ × ℝ` has equilibrium `f x₀ = 0` and
Fréchet derivative `prodMatrixCLM M` at `x₀` with `M.trace < 0` and `0 < M.det`, then `x₀` is
locally asymptotically stable (Lyapunov stable and locally exponentially attracting). -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (htr : M.trace < 0) (hdet : 0 < M.det) : IsLocallyAsymptoticallyStable f x₀ := by
  let Q := planarHurwitzLyapunov M; let C : ℝ := M.det + (Mᵀ * M).trace
  have hC : 0 < C := hurwitz_C_pos hdet
  let γ : ℝ := (-M.trace) * M.det; have hγ : 0 < γ := mul_pos (neg_pos.mpr htr) hdet
  let B : ℝ := |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1; have hB : 0 < B := by positivity
  let η : ℝ := γ / (2 * B); let μ : ℝ := γ / C; have hμ : 0 < μ := div_pos hγ hC
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (div_pos hγ (by positivity) : 0 < η))
  let V : (ℝ × ℝ) → ℝ := fun p ↦ prodFinTwoCLE (p - x₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE (p - x₀))
  have hV_low : ∀ p : ℝ × ℝ, M.det * ‖p - x₀‖ ^ 2 ≤ V p := fun p ↦
    (mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq (p - x₀)) hdet.le).trans
      (planarHurwitzLyapunov_quadForm_lower M (prodFinTwoCLE (p - x₀)))
  have hV_dec : ∀ p : ℝ × ℝ, ‖p - x₀‖ < ρ →
      2 * M.trace * M.det * ((p - x₀).1 ^ 2 + (p - x₀).2 ^ 2) +
        2 * (prodFinTwoCLE (f p - prodMatrixCLM M (p - x₀)) ⬝ᵥ
          (Q *ᵥ prodFinTwoCLE (p - x₀))) ≤ -μ * V p := fun p hp ↦ by
    have hrem : ‖f p - prodMatrixCLM M (p - x₀)‖ ≤ η * ‖p - x₀‖ := by
      simpa only [hf0, sub_zero] using hρ_ball (y := p) (by rwa [dist_eq_norm])
    have h1 := (abs_le.mp (abs_dotProduct_mulVec_le Q (f p - prodMatrixCLM M (p - x₀)) (p - x₀))).2
    have h2 : 2 * (B * (η * ‖p - x₀‖) * ‖p - x₀‖) = γ * ‖p - x₀‖ ^ 2 := by
      dsimp [η]; field_simp [hB.ne']
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrem hB.le) (norm_nonneg (p - x₀))
    have h4 : V p / C ≤ (p - x₀).1 ^ 2 + (p - x₀).2 ^ 2 :=
      (div_le_iff₀ hC).mpr (by rw [mul_comm]; exact planarHurwitzLyapunov_quadForm_upper M _)
    have h5 : -γ * ((p - x₀).1 ^ 2 + (p - x₀).2 ^ 2) ≤ -μ * V p :=
      (mul_le_mul_of_nonpos_left h4 (by linarith)).trans_eq (by dsimp [μ]; ring)
    nlinarith [mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq (p - x₀)) hγ.le,
      show 2 * M.trace * M.det = -2 * γ by dsimp [γ]; ring]
  have hV_init : ∀ {r : ℝ} {p : ℝ × ℝ}, 0 < r → ‖p - x₀‖ < Real.sqrt (M.det / (2 * C)) * r →
      V p < M.det * r ^ 2 := fun {r p} _ hp ↦ by
    have hu := planarHurwitzLyapunov_quadForm_upper M (prodFinTwoCLE (p - x₀))
    simp only [prodFinTwoCLE_apply_zero, prodFinTwoCLE_apply_one] at hu
    have hsq := sq_lt_sq' (by linarith [norm_nonneg (p - x₀)]) hp
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hup : V p ≤ 2 * C * ‖p - x₀‖ ^ 2 := hu.trans
      ((mul_le_mul_of_nonneg_left (sum_sq_le_two_mul_prod_norm_sq _) hC.le).trans_eq (by ring))
    exact hup.trans_lt ((mul_lt_mul_of_pos_left hsq (by positivity : 0 < 2 * C)).trans_eq
      (by field_simp [hC.ne']))
  refine ⟨⟨hf0, fun ε hε ↦ ?_⟩, Real.sqrt (M.det / (2 * C)) * (ρ / 2),
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (half_pos hρ), fun x hx hinit ↦ ?_⟩
  · let r : ℝ := min ε (ρ / 2); have hr : 0 < r := lt_min hε (half_pos hρ)
    refine ⟨Real.sqrt (M.det / (2 * C)) * r,
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hr, fun T _ x hx hinit t ht ↦ ?_⟩
    have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos
      (continuousOn_planarQuadForm Q x₀ hx.continuousOn)
      (fun s hs ↦ hurwitz_quadForm_deriv (M := M) (x₀ := x₀) (hx.hasDerivWithinAt_Ici hs))
      (hV_init hr hinit) (fun s _ hVs ↦ (hV_dec (x s)
        ((le_of_sq_le_sq (by nlinarith [hV_low (x s)]) hr.le).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hρ)))).trans
        (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          ((mul_nonneg hdet.le (sq_nonneg _)).trans (hV_low (x s))))) t ht
    exact (lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith [hV_low (x t)])).trans_le (min_le_left _ _)
  · have hr : 0 < ρ / 2 := half_pos hρ
    have hlim_sq : Tendsto (fun t : ℝ ↦ ‖x t - x₀‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_mul_exp_neg_atTop (V (x 0) / M.det) hμ)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            have hbar := le_of_hasDerivWithinAt_le_neg_below_barrier hμ
              (mul_pos hdet (sq_pos_of_pos hr)) (continuousOn_planarQuadForm Q x₀ hx.continuousOn)
              (fun s hs ↦ hurwitz_quadForm_deriv (M := M) (x₀ := x₀) (hx.hasDerivWithinAt_Ici hs))
              (hV_init hr hinit).le (fun s _ hVs ↦ hV_dec (x s)
                ((le_of_sq_le_sq (by nlinarith [hV_low (x s)]) hr.le).trans_lt
                  (half_lt_self hρ))) ht
            rw [sub_zero] at hbar; rw [div_mul_eq_mul_div, le_div_iff₀ hdet]
            linarith [hV_low (x t)])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq

/-- **Planar Indirect Lyapunov Theorem (eigenvalue form)**: if `f x₀ = 0`,
`HasFDerivAt f (prodMatrixCLM M) x₀`, and every complex root of `(M.map Complex.ofReal).charpoly`
has strictly negative real part, then `x₀` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_charpoly_re_neg {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (prodMatrixCLM M) x₀)
    (heig : ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) :
    IsLocallyAsymptoticallyStable f x₀ :=
  let ⟨htr, hdet⟩ := (forall_re_neg_of_charpoly_finTwo_iff M).mp heig
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0 hf' htr hdet

/-- **Planar Indirect Lyapunov Theorem on `Fin 2 → ℝ`**: if `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` has
`f x₀ = 0` and Fréchet derivative `M.mulVecLin.toContinuousLinearMap` at `x₀` with `M.trace < 0`
and `0 < M.det`, then `x₀` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀)
    (htr : M.trace < 0) (hdet : 0 < M.det) : IsLocallyAsymptoticallyStable f x₀ := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ prodFinTwoCLE.symm (f (prodFinTwoCLE p))
  have hg0 : g (prodFinTwoCLE.symm x₀) = 0 := by simp [g, hf0]
  simpa only [g, ContinuousLinearEquiv.apply_symm_apply] using
    (isLocallyAsymptoticallyStable_conj_iff prodFinTwoCLE g (prodFinTwoCLE.symm x₀)).mpr
      (isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hg0
        (hasFDerivAt_conj_prodFinTwo hf') htr hdet)

/-- **Global asymptotic stability for planar Hurwitz linear systems**: if `M.trace < 0` and
`0 < M.det`, then the origin `(0, 0)` is globally asymptotically stable in `Set.univ` for
`ODE.prodMatrixCLM M`. -/
theorem isGloballyAsymptoticallyStableIn_prodMatrixCLM {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdet : 0 < M.det) :
    IsGloballyAsymptoticallyStableIn (prodMatrixCLM M) univ 0 := by
  refine ⟨mem_univ 0, (isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (map_zero _) (prodMatrixCLM M).hasFDerivAt htr hdet).1, fun x hx _ ↦ ?_⟩
  let C : ℝ := M.det + (Mᵀ * M).trace
  have hα : 0 < (-M.trace) * M.det / C :=
    div_pos (mul_pos (neg_pos.mpr htr) hdet) (hurwitz_C_pos hdet)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_exp_neg_atTop (Real.sqrt (C / M.det) *
        Real.sqrt ((x 0).1 ^ 2 + (x 0).2 ^ 2)) hα)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hdec := (planarHurwitz_exp_decay htr hdet
            (prodFinTwoCLE.continuous.comp_continuousOn hx.continuousOn)
            (fun s hs ↦ by
              dsimp only [Function.comp_apply]; rw [← prod_norm_eq_mulVec]
              exact prodFinTwoCLE.hasFDerivAt.comp_hasDerivWithinAt s
                (hx.hasDerivWithinAt_Ici hs)) ht).2
          rw [sub_zero] at hdec
          exact ((Real.sqrt_sq (norm_nonneg (x t))).symm.trans_le
            (Real.sqrt_le_sqrt (prod_norm_sq_le_sum_sq (x t)))).trans hdec)

end PlanarIndirectLyapunov

/-! ### 3. Planar Saddle Instability (Chetaev) and Hurwitz Eigenvalue Trichotomy -/

section PlanarSaddleAndTrichotomy

private lemma exists_diag_cle_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0) :
    ∃ (lam₁ lam₂ : ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
      0 < lam₁ ∧ lam₂ < 0 ∧
      ∀ p : ℝ × ℝ, e.symm (prodMatrixCLM M (e p)) = (lam₁ * p.1, lam₂ * p.2) := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have hdet_eq : a * d - b * c < 0 := by simpa [a, b, c, d, Matrix.det_fin_two] using hdet
  have hdisc : 0 < (a + d) ^ 2 - 4 * (a * d - b * c) := by nlinarith [sq_nonneg (a + d)]
  let s : ℝ := Real.sqrt ((a + d) ^ 2 - 4 * (a * d - b * c))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := Real.sq_sqrt hdisc.le
  have hs_gt : |a + d| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  let lam₁ : ℝ := (a + d + s) / 2; let lam₂ : ℝ := (a + d - s) / 2
  have hchar₁ : lam₁ ^ 2 - (a + d) * lam₁ + (a * d - b * c) = 0 := by
    dsimp [lam₁]; linear_combination (1 / 4 : ℝ) * hs_sq
  have hchar₂ : lam₂ ^ 2 - (a + d) * lam₂ + (a * d - b * c) = 0 := by
    dsimp [lam₂]; linear_combination (1 / 4 : ℝ) * hs_sq
  have hmk : ∀ v₁ v₂ : ℝ × ℝ, prodMatrixCLM M v₁ = (lam₁ * v₁.1, lam₁ * v₁.2) →
      prodMatrixCLM M v₂ = (lam₂ * v₂.1, lam₂ * v₂.2) → v₁.1 * v₂.2 - v₂.1 * v₁.2 ≠ 0 →
      ∃ (l₁ l₂ : ℝ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)), 0 < l₁ ∧ l₂ < 0 ∧
        ∀ p : ℝ × ℝ, e.symm (prodMatrixCLM M (e p)) = (l₁ * p.1, l₂ * p.2) := by
    intro v₁ v₂ hv₁ hv₂ hD
    let D := v₁.1 * v₂.2 - v₂.1 * v₁.2; have hD' : D ≠ 0 := hD
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then v₁.1 else v₂.1) else (if j = 0 then v₁.2 else v₂.2)
    let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then v₂.2 / D else -v₂.1 / D)
      else (if j = 0 then -v₁.2 / D else v₁.1 / D)
    let e := ContinuousLinearEquiv.ofContinuousLinearMap (prodMatrixCLM P) (prodMatrixCLM Pinv)
      (ContinuousLinearMap.ext fun p ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          prodMatrixCLM_apply, P, Pinv, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
        ext <;> (field_simp [hD']; dsimp [D]; ring))
      (ContinuousLinearMap.ext fun p ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          prodMatrixCLM_apply, P, Pinv, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
        ext <;> (field_simp [hD']; dsimp [D]; ring))
    refine ⟨lam₁, lam₂, e, by dsimp [lam₁]; linarith [neg_le_abs (a + d)],
      by dsimp [lam₂]; linarith [le_abs_self (a + d)], fun p ↦ ?_⟩
    have hv₁1 := congrArg Prod.fst hv₁; have hv₁2 := congrArg Prod.snd hv₁
    have hv₂1 := congrArg Prod.fst hv₂; have hv₂2 := congrArg Prod.snd hv₂
    simp only [prodMatrixCLM_apply] at hv₁1 hv₁2 hv₂1 hv₂2
    rw [show prodMatrixCLM M (e p) = e (lam₁ * p.1, lam₂ * p.2) by
      simp only [e, ContinuousLinearEquiv.coe_ofContinuousLinearMap, prodMatrixCLM_apply, P,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      ext <;> [linear_combination p.1 * hv₁1 + p.2 * hv₂1;
               linear_combination p.1 * hv₁2 + p.2 * hv₂2], e.symm_apply_apply]
  by_cases hb : b ≠ 0
  · exact hmk (b, lam₁ - a) (b, lam₂ - a)
      (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;> [ring; linarith])
      (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;> [ring; linarith])
      (by rw [show b * (lam₂ - a) - b * (lam₁ - a) = -b * s by dsimp [lam₁, lam₂]; ring]
          exact mul_ne_zero (neg_ne_zero.mpr hb) hs_pos.ne')
  · push Not at hb; by_cases hc : c ≠ 0
    · exact hmk (lam₁ - d, c) (lam₂ - d, c)
        (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;>
          [linear_combination -hchar₁; ring])
        (by simp only [prodMatrixCLM_apply]; ext <;> dsimp [a, b, c, d] <;>
          [linear_combination -hchar₂; ring])
        (by rw [show (lam₁ - d) * c - (lam₂ - d) * c = s * c by dsimp [lam₁, lam₂]; ring]
            exact mul_ne_zero hs_pos.ne' hc)
    · push Not at hc
      have had : a * d < 0 := by rw [hb, hc] at hdet_eq; linarith
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul had.ne) with ha_neg | ha_pos
      · exact ⟨d, a, ContinuousLinearEquiv.prodComm ℝ ℝ ℝ, by nlinarith, ha_neg, fun p ↦ by
          change (M 1 0 * p.2 + M 1 1 * p.1, M 0 0 * p.2 + M 0 1 * p.1) = (d * p.1, a * p.2)
          dsimp [a, b, c, d] at hb hc ⊢; rw [hb, hc]; ext <;> ring⟩
      · exact ⟨a, d, ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), ha_pos, by nlinarith, fun p ↦ by
          change (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2) = (a * p.1, d * p.2)
          dsimp [a, b, c, d] at hb hc ⊢; rw [hb, hc]; ext <;> ring⟩

private lemma not_isLyapunovStable_diag_saddle {g : ℝ × ℝ → ℝ × ℝ} {lam₁ lam₂ : ℝ}
    (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g
      ((lam₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0)
    (hlip : ∃ U ∈ 𝓝 (0 : ℝ × ℝ), ∃ K : ℝ≥0, LipschitzOnWith K g U)
    (hlam₁ : 0 < lam₁) (hlam₂ : lam₂ < 0) : ¬ IsLyapunovStable g 0 := by
  intro hstab
  let c : ℝ := min lam₁ (-lam₂); have hc : 0 < c := lt_min hlam₁ (neg_pos.mpr hlam₂)
  have hc1 : c ≤ lam₁ := min_le_left _ _; have hc2 : c ≤ -lam₂ := min_le_right _ _
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hg'.isLittleO) (by positivity : 0 < c / 4))
  obtain ⟨U, hU, K, hK⟩ := hlip; obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2); have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let s : ℝ := min (δ / 2) (ε / 2); have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  have hy₀_norm : ‖((s, 0) : ℝ × ℝ)‖ = s := by
    change max |s| |(0 : ℝ)| = s; rw [abs_of_pos hs, abs_zero, max_eq_left hs.le]
  obtain ⟨y, hy_sol, hy_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball 0 R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall 0 ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall_zero_iff, hy₀_norm]; exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _))
        (by rw [hy.apply_zero, sub_zero, hy₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall_zero_iff]; rw [sub_zero] at hlt; exact hlt.le)
  let W : ℝ → ℝ := fun t ↦ (y t).1 ^ 2 - (y t).2 ^ 2
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Ici 0) :=
    (((continuous_fst.comp_continuousOn hy_sol.continuousOn).pow 2).sub
      ((continuous_snd.comp_continuousOn hy_sol.continuousOn).pow 2)).neg
  have hW_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt (fun r ↦ -W r)
      (-(2 * (y t).1 * (g (y t)).1 - 2 * (y t).2 * (g (y t)).2)) (Ici t) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun r ↦ (y r).1) (g (y t)).1 (Ici t) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hy_sol.hasDerivWithinAt_Ici ht)
    have h2 : HasDerivWithinAt (fun r ↦ (y r).2) (g (y t)).2 (Ici t) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hy_sol.hasDerivWithinAt_Ici ht)
    exact ((by simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring) :
        HasDerivWithinAt (fun r ↦ (y r).1 ^ 2) _ _ _).sub
      (by simpa only [sq] using (h2.fun_mul h2).congr_deriv (by ring) :
        HasDerivWithinAt (fun r ↦ (y r).2 ^ 2) _ _ _)).neg
  have hW_ineq : ∀ t ∈ Ici 0,
      -(2 * (y t).1 * (g (y t)).1 - 2 * (y t).2 * (g (y t)).2) ≤ -(-c) * (-W t) := fun t ht ↦ by
    let r : ℝ × ℝ := g (y t) - (lam₁ * (y t).1, lam₂ * (y t).2)
    have hr_le : ‖r‖ ≤ (c / 4) * ‖y t‖ := by
      simpa only [hg0, sub_zero, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, r] using
        hρ_ball (y := y t) (by
          simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp (hy_ball t ht)).trans_lt hε_ρ)
    have hcr : ∀ u v : ℝ, |u| ≤ ‖y t‖ → |v| ≤ (c / 4) * ‖y t‖ → |u * v| ≤ (c / 4) * ‖y t‖ ^ 2 :=
      fun u v hu hv ↦ by rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v, norm_nonneg (y t)]
    have h1 := (abs_le.mp (hcr _ _ (le_max_left _ _) ((le_max_left _ _).trans hr_le))).1
    have h2 := (abs_le.mp (hcr _ _ (le_max_right _ _) ((le_max_right _ _).trans hr_le))).2
    rw [show (g (y t)).1 = lam₁ * (y t).1 + r.1 by dsimp [r]; ring,
      show (g (y t)).2 = lam₂ * (y t).2 + r.2 by dsimp [r]; ring]; dsimp [W]
    nlinarith [prod_norm_sq_le_sum_sq (y t), sq_nonneg (y t).1, sq_nonneg (y t).2]
  let T : ℝ := (ε ^ 2 / s ^ 2) / c; have hT : 0 ≤ T := by positivity
  have hgron := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq hT
  have hW0 : W 0 = s ^ 2 := by dsimp [W]; rw [hy_sol.apply_zero]; ring
  have hWT : W T ≤ ε ^ 2 := by
    have h1 : |(y T).1| ≤ ε := (le_max_left _ _).trans (mem_closedBall_zero_iff.mp (hy_ball T hT))
    dsimp [W]; nlinarith [sq_abs (y T).1, abs_nonneg (y T).1, sq_nonneg (y T).2]
  have hlow : s ^ 2 + ε ^ 2 ≤ s ^ 2 * Real.exp (c * T) := by
    rw [show s ^ 2 + ε ^ 2 = s ^ 2 * (1 + c * T) by
      dsimp [T]; field_simp [hc.ne', (sq_pos_of_pos hs).ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c * T)]) (sq_nonneg s)
  rw [hW0, sub_zero, neg_mul c, neg_neg] at hgron; nlinarith [sq_pos_of_pos hs]

/-- **Planar Saddle Instability Theorem (locally Lipschitz form)**: if `f : ℝ × ℝ → ℝ × ℝ` has
equilibrium `f x₀ = 0`, is locally Lipschitz near `x₀`, and has Fréchet derivative
`prodMatrixCLM M` at `x₀` with `M.det < 0`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_hasFDerivAt_det_neg_of_locallyLipschitz {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀) (hdet : M.det < 0) : ¬ IsLyapunovStable f x₀ := by
  obtain ⟨lam₁, lam₂, e, hlam₁, hlam₂, hdiag⟩ := exists_diag_cle_of_det_neg hdet
  let f₀ : ℝ × ℝ → ℝ × ℝ := fun p ↦ f (p + x₀); let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ e.symm (f₀ (e p))
  have hg' : HasFDerivAt g
      ((lam₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 := by
    rw [show (lam₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
          ((prodMatrixCLM M).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) from
        ContinuousLinearMap.ext fun p ↦ (hdiag p).symm]
    exact e.symm.hasFDerivAt.comp (0 : ℝ × ℝ)
      ((show HasFDerivAt f (prodMatrixCLM M) (e 0 + x₀) by simpa using hf').comp (0 : ℝ × ℝ)
        ((e.hasFDerivAt (x := 0)).add_const x₀))
  have hglip : ∃ V ∈ 𝓝 (0 : ℝ × ℝ), ∃ K : ℝ≥0, LipschitzOnWith K g V := by
    obtain ⟨U, hU, K, hK⟩ := hlip
    refine ⟨(fun p : ℝ × ℝ ↦ e p + x₀) ⁻¹' U,
      (e.continuous.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU),
      ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖₊ * (K * ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖₊),
      e.symm.lipschitzWith.comp_lipschitzOnWith (hK.comp
        (((isometry_add_right x₀).lipschitzWith.comp e.lipschitzWith).weaken
          (by simp)).lipschitzOnWith (Set.mapsTo_preimage _ _))⟩
  intro hstab
  exact not_isLyapunovStable_diag_saddle (by simp [g, f₀, hf0]) hg' hglip hlam₁ hlam₂ <| by
    simpa only [g, map_zero, ContinuousLinearEquiv.symm_symm] using
      (isLyapunovStable_conj_iff e.symm f₀ 0).mpr (isLyapunovStable_translate_of f x₀ hstab)

/-- **Planar Saddle Instability Theorem (`C¹` form)**: if `f : ℝ × ℝ → ℝ × ℝ` satisfies
`f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, `HasFDerivAt f (prodMatrixCLM M) x₀`, and `M.det < 0`, then
`x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_det_neg {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (prodMatrixCLM M) x₀) (hdet : M.det < 0) : ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_det_neg_of_locallyLipschitz hf0 ⟨U, hU, K, hK⟩ hf' hdet

/-- **Planar Saddle Instability Theorem on `Fin 2 → ℝ`**: if `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)`
satisfies `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, `HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀`,
and `M.det < 0`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_finTwo_of_contDiffAt_det_neg {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f M.mulVecLin.toContinuousLinearMap x₀) (hdet : M.det < 0) :
    ¬ IsLyapunovStable f x₀ := fun hstab ↦ by
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ prodFinTwoCLE.symm (f (prodFinTwoCLE p))
  have hf_at : ContDiffAt ℝ 1 f (prodFinTwoCLE (prodFinTwoCLE.symm x₀)) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hf_c1
  exact not_isLyapunovStable_of_contDiffAt_det_neg
    (by simp [g, hf0] : g (prodFinTwoCLE.symm x₀) = 0)
    (prodFinTwoCLE.symm.contDiff.contDiffAt.comp _ (hf_at.comp _ prodFinTwoCLE.contDiff.contDiffAt))
    (hasFDerivAt_conj_prodFinTwo hf') hdet <| by
      simpa only [g, ContinuousLinearEquiv.symm_symm] using
        (isLyapunovStable_conj_iff prodFinTwoCLE.symm f x₀).mpr hstab

private lemma charpoly_finTwo_eval_eq_zero_iff_roots (M : Matrix (Fin 2) (Fin 2) ℝ) {μ₁ μ₂ : ℂ}
    (hsum : μ₁ + μ₂ = (M.trace : ℂ)) (hprod : μ₁ * μ₂ = (M.det : ℂ)) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = μ₁ ∨ μ = μ₂ := by
  rw [isPlanarCharRoot_iff_charpoly, isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    show μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = (μ - μ₁) * (μ - μ₂) by
      rw [← hsum, ← hprod]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Planar stable focus eigenvalues**: when `M.trace < 0` and `M.trace ^ 2 < 4 * M.det`, the
complex characteristic polynomial of `M` has two non-real complex conjugate roots
`M.trace / 2 ± i * √(M.det - M.trace ^ 2 / 4)` with negative real part. -/
theorem charpoly_finTwo_stableFocus {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdisc : M.trace ^ 2 < 4 * M.det) :
    let ω : ℝ := Real.sqrt (M.det - M.trace ^ 2 / 4)
    let μ₁ : ℂ := ⟨M.trace / 2, ω⟩; let μ₂ : ℂ := ⟨M.trace / 2, -ω⟩
    0 < ω ∧ μ₁.re < 0 ∧ μ₂.re < 0 ∧ μ₁.im ≠ 0 ∧ μ₂.im ≠ 0 ∧ μ₂ = starRingEnd ℂ μ₁ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = μ₁ ∨ μ = μ₂ := by
  intro ω μ₁ μ₂
  have hω_sq : ω ^ 2 = M.det - M.trace ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  refine ⟨hω_pos, by dsimp [μ₁]; linarith, by dsimp [μ₂]; linarith,
    hω_pos.ne', neg_ne_zero.mpr hω_pos.ne', by apply Complex.ext <;> simp [μ₁, μ₂],
    charpoly_finTwo_eval_eq_zero_iff_roots M (by apply Complex.ext <;> simp [μ₁, μ₂])
      (by apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, μ₁, μ₂]; linarith [hω_sq]
          · simp only [Complex.mul_im, Complex.ofReal_im, μ₁, μ₂]; ring)⟩

/-- **Planar stable node eigenvalues**: when `M.trace < 0`, `0 < M.det`, and
`4 * M.det < M.trace ^ 2`, the complex characteristic polynomial of `M` has two distinct strictly
negative real roots `(M.trace ± √(M.trace ^ 2 - 4 * M.det)) / 2`. -/
theorem charpoly_finTwo_stableNode {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdet : 0 < M.det) (hdisc : 4 * M.det < M.trace ^ 2) :
    let s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
    let r₁ : ℝ := (M.trace + s) / 2; let r₂ : ℝ := (M.trace - s) / 2
    r₂ < r₁ ∧ r₁ < 0 ∧ r₂ < 0 ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
  intro s r₁ r₂
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt (by linarith)
  have hs_lt : s < -M.trace := by
    rw [← Real.sqrt_sq (neg_pos.mpr htr).le]; exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
  refine ⟨by dsimp [r₁, r₂]; linarith, by dsimp [r₁]; linarith, by dsimp [r₂]; linarith,
    charpoly_finTwo_eval_eq_zero_iff_roots M
      (by exact_mod_cast (show r₁ + r₂ = M.trace by dsimp [r₁, r₂]; ring))
      (by exact_mod_cast (show r₁ * r₂ = M.det by
        dsimp [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hs_sq))⟩

/-- **Planar degenerate stable node eigenvalue**: when `M.trace < 0` and
`M.trace ^ 2 = 4 * M.det`, the complex characteristic polynomial of `M` has the unique repeated
negative real root `M.trace / 2`. -/
theorem charpoly_finTwo_degenerateStableNode {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdisc : M.trace ^ 2 = 4 * M.det) :
    M.trace / 2 < 0 ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = ((M.trace / 2 : ℝ) : ℂ) :=
  ⟨by linarith, fun μ ↦ by
    simpa [or_self] using charpoly_finTwo_eval_eq_zero_iff_roots M
      (μ₁ := ((M.trace / 2 : ℝ) : ℂ)) (μ₂ := ((M.trace / 2 : ℝ) : ℂ))
      (by exact_mod_cast (show M.trace / 2 + M.trace / 2 = M.trace by ring))
      (by exact_mod_cast (show M.trace / 2 * (M.trace / 2) = M.det by linarith)) μ⟩

/-- **Planar Hurwitz eigenvalue trichotomy**: every `2 × 2` Hurwitz matrix (`M.trace < 0`,
`0 < M.det`) is either a stable focus (`M.trace ^ 2 < 4 * M.det`), a stable node
(`4 * M.det < M.trace ^ 2`), or a degenerate stable node (`M.trace ^ 2 = 4 * M.det`). -/
theorem charpoly_finTwo_hurwitz_trichotomy {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdet : 0 < M.det) :
    (M.trace ^ 2 < 4 * M.det ∧
      ∃ ω > 0, ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ⟨M.trace / 2, ω⟩ ∨ μ = ⟨M.trace / 2, -ω⟩) ∨
    (4 * M.det < M.trace ^ 2 ∧
      ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
        ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ)) ∨
    (M.trace ^ 2 = 4 * M.det ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = ((M.trace / 2 : ℝ) : ℂ)) := by
  rcases lt_trichotomy (M.trace ^ 2) (4 * M.det) with hlt | heq | hgt
  · left; have h := charpoly_finTwo_stableFocus htr hlt
    exact ⟨hlt, Real.sqrt (M.det - M.trace ^ 2 / 4), h.1, h.2.2.2.2.2.2⟩
  · right; right; exact ⟨heq, (charpoly_finTwo_degenerateStableNode htr heq).2⟩
  · right; left; have h := charpoly_finTwo_stableNode htr hdet hgt
    exact ⟨hgt, (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2,
      (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2, h.1, h.2.1, h.2.2.2⟩

end PlanarSaddleAndTrichotomy

/-! ### 4. Scalar Exponential and Autonomous Logistic ODE Solutions -/

section ScalarExpAndLogistic

/-- **Strict positivity preservation for `y' = c * y`**: if `0 < y 0` and
`HasDerivWithinAt y (c * y t) (Set.Ici 0) t` for all `t ≥ 0`, then `0 < y t` for all `t ≥ 0`. -/
theorem pos_of_hasDerivWithinAt_mul {c : ℝ} {y : ℝ → ℝ}
    (hy0 : 0 < y 0) (hy : ∀ t ≥ 0, HasDerivWithinAt y (c * y t) (Ici 0) t) :
    ∀ t ≥ 0, 0 < y t := fun t ht ↦ by
  have hsub : uIcc 0 t ⊆ Ici 0 := fun s hs ↦ (uIcc_of_le ht ▸ hs).1
  have hsol := TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul (v := y) (c := c) (s := 0) (t := t)
    fun s hs ↦ (hy s (hsub hs)).mono hsub
  rw [hsol, sub_zero, smul_eq_mul]; exact mul_pos (Real.exp_pos _) hy0

/-- **Exponential decay to `0` for `y' = c * y` with `c < 0`**. -/
theorem tendsto_zero_of_hasDerivWithinAt_mul_neg {c : ℝ} {y : ℝ → ℝ}
    (hc : c < 0) (hy : ∀ t ≥ 0, HasDerivWithinAt y (c * y t) (Ici 0) t) :
    Tendsto y atTop (𝓝 0) :=
  (tendsto_const_mul_exp_neg_atTop (y 0) (neg_pos.mpr hc)).congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsub : uIcc 0 t ⊆ Ici 0 := fun s hs ↦ (uIcc_of_le ht ▸ hs).1
    have hsol := TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul (v := y) (c := c) (s := 0) (t := t)
      fun s hs ↦ (hy s (hsub hs)).mono hsub
    rw [hsol, sub_zero, smul_eq_mul, neg_neg, mul_comm]

private lemma locallyLipschitzOn_univ_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    LocallyLipschitzOn univ g := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := hg.contDiffAt.exists_lipschitzOnWith; ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- **Exact closed-form solution, positivity, and global convergence for the autonomous logistic
ODE** `N'(t) = r * N(t) * (1 - N(t) / K)` with `0 < r`, `0 < K`, and `0 < N 0`:
for all `t ≥ 0`, `N t = K * N 0 / (N 0 + (K - N 0) * Real.exp (-r * t))`, `0 < N t`, and
`Filter.Tendsto N Filter.atTop (𝓝 K)`. -/
theorem eq_logistic_of_hasDerivWithinAt {r K : ℝ} {N : ℝ → ℝ}
    (hr : 0 < r) (hK : 0 < K) (hN0 : 0 < N 0)
    (hN : ∀ t ≥ 0, HasDerivWithinAt N (r * N t * (1 - N t / K)) (Ici 0) t) :
    (∀ t ≥ 0, N t = K * N 0 / (N 0 + (K - N 0) * Real.exp (-r * t))) ∧
    (∀ t ≥ 0, 0 < N t) ∧ Tendsto N atTop (𝓝 K) := by
  let L : ℝ → ℝ := fun t ↦ K * N 0 / (N 0 + (K - N 0) * Real.exp (-r * t))
  have hD_pos : ∀ t ≥ 0, 0 < N 0 + (K - N 0) * Real.exp (-r * t) := fun t ht ↦ by
    rw [show N 0 + (K - N 0) * Real.exp (-r * t) =
      N 0 * (1 - Real.exp (-r * t)) + K * Real.exp (-r * t) by ring]
    nlinarith [Real.exp_pos (-r * t), Real.exp_le_one_iff.mpr (show -r * t ≤ 0 by nlinarith)]
  have hL_sol : IsGlobalForwardODESol (fun x ↦ r * x * (1 - x / K)) univ (N 0) L :=
    ⟨by dsimp [L]; simp [mul_div_cancel_left₀ (N 0) hK.ne'], fun _ _ ↦ mem_univ _, fun t ht ↦ by
      set E : ℝ := Real.exp (-r * t); set D : ℝ := N 0 + (K - N 0) * E
      have hDne : D ≠ 0 := (hD_pos t ht).ne'
      have hD_d : HasDerivAt (fun s : ℝ ↦ N 0 + (K - N 0) * Real.exp (-r * s))
          ((K - N 0) * (-r * E)) t :=
        ((by simpa [mul_comm, E] using ((hasDerivAt_id t).const_mul (-r)).exp :
          HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (-r * E) t).const_mul (K - N 0)).const_add _
      refine (((hasDerivAt_const t (K * N 0)).div hD_d hDne).congr_deriv ?_).hasDerivWithinAt
      change (0 * D - K * N 0 * ((K - N 0) * (-r * E))) / D ^ 2 =
        r * (K * N 0 / D) * (1 - (K * N 0 / D) / K)
      field_simp [hDne, hK.ne']; dsimp [D]; ring⟩
  have heq : ∀ t ≥ 0, N t = L t := fun t ht ↦ eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_univ_of_contDiff
      ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub (contDiff_id.div_const K))))
    ⟨rfl, fun _ _ ↦ mem_univ _, hN⟩ hL_sol ht
  refine ⟨heq, fun t ht ↦ by rw [heq t ht]; exact div_pos (mul_pos hK hN0) (hD_pos t ht), ?_⟩
  have hD_lim : Tendsto (fun t : ℝ ↦ N 0 + (K - N 0) * Real.exp (-r * t)) atTop (𝓝 (N 0)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_mul_exp_neg_atTop (K - N 0) hr)
  have hinv := ((continuousAt_inv₀ hN0.ne').tendsto.comp hD_lim).const_mul (K * N 0)
  rw [show K * N 0 * (N 0)⁻¹ = K by field_simp [hN0.ne']] at hinv
  exact (show Tendsto L atTop (𝓝 K) by
      simpa only [L, Function.comp_def, div_eq_mul_inv] using hinv).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq t ht).symm)

end ScalarExpAndLogistic

/-! ### 5. `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete planar stable focus matrix `[[-1, -1], [1, -1]]` with eigenvalues `-1 ± i`. -/
def stableFocusMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then -1 else (if j = 0 then 1 else -1)

/-- Concrete planar saddle matrix `[[1, 0], [0, -1]]` with eigenvalues `1` and `-1`. -/
def saddleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

theorem stableFocusMatrix_def :
    stableFocusMatrix = Matrix.of fun i j ↦ if i = 0 then -1 else (if j = 0 then 1 else -1) := rfl

theorem saddleMatrix_def :
    saddleMatrix = Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0 := rfl

@[simp, grind =] theorem stableFocusMatrix_trace : stableFocusMatrix.trace = -2 := by
  norm_num [stableFocusMatrix, Matrix.trace_fin_two]

@[simp, grind =] theorem stableFocusMatrix_det : stableFocusMatrix.det = 2 := by
  norm_num [stableFocusMatrix, Matrix.det_fin_two]

@[simp, grind =] theorem saddleMatrix_det : saddleMatrix.det = -1 := by
  norm_num [saddleMatrix, Matrix.det_fin_two]

/-- Active witness: `ODE.stableFocusMatrix` is a Hurwitz stable focus whose linear flow is
globally (hence locally) asymptotically stable at `(0, 0)`. -/
theorem isGloballyAsymptoticallyStableIn_stableFocusMatrix :
    IsGloballyAsymptoticallyStableIn (prodMatrixCLM stableFocusMatrix) univ 0 ∧
      IsLocallyAsymptoticallyStable (prodMatrixCLM stableFocusMatrix) 0 :=
  have hgas := isGloballyAsymptoticallyStableIn_prodMatrixCLM (M := stableFocusMatrix)
    (by norm_num) (by norm_num)
  ⟨hgas, hgas.isLocallyAsymptoticallyStable univ_mem⟩

/-- Sharpness witness: `ODE.saddleMatrix` has negative determinant and fails Lyapunov stability at
`(0, 0)`. -/
theorem not_isLyapunovStable_saddleMatrix : ¬ IsLyapunovStable (prodMatrixCLM saddleMatrix) 0 :=
  not_isLyapunovStable_of_contDiffAt_det_neg (map_zero _)
    (prodMatrixCLM saddleMatrix).contDiff.contDiffAt
    (prodMatrixCLM saddleMatrix).hasFDerivAt (by norm_num)

/-- Nonlinear planar witnesses on `f (u, v) = (-u + u ^ 2, -v)`:
1. `(0, 0)` is locally asymptotically stable (by the Planar Indirect Lyapunov Theorem);
2. `(0, 0)` is not globally asymptotically stable in `Set.univ` (since `(1, 0)` is an equilibrium);
3. `(1, 0)` is not Lyapunov stable (by the Planar Saddle Instability Theorem);
4. `{p | p.1 = 0}` is positively invariant while `{p | p.2 = 1}` is not positively invariant. -/
theorem planarEquilibrium_nonlinear_witnesses :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1 + p.1 ^ 2, -p.2)
    IsLocallyAsymptoticallyStable f (0, 0) ∧
    ¬ IsGloballyAsymptoticallyStableIn f univ (0, 0) ∧
    ¬ IsLyapunovStable f (1, 0) ∧
    IsPositivelyInvariant f {p : ℝ × ℝ | p.1 = 0} ∧
    ¬ IsPositivelyInvariant f {p : ℝ × ℝ | p.2 = 1} := by
  intro f
  have hf_fderiv : ∀ x₀ : ℝ × ℝ, HasFDerivAt f
      (prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then -1 + 2 * x₀.1 else -1) else 0)) x₀ := fun x₀ ↦ by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 + p.1 ^ 2)
        ((-1 + 2 * x₀.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x₀ := by
      have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x₀)
      convert hf.fun_neg.fun_add (hf.fun_mul hf) using 1
      · ext p; simp; ring
      · exact ContinuousLinearMap.ext fun p ↦ by simp; ring
    rw [show prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then -1 + 2 * x₀.1 else -1) else 0) =
        ((-1 + 2 * x₀.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) from ContinuousLinearMap.ext fun p ↦ by simp]
    exact h1.prodMk (by simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_neg)
  refine ⟨isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (by simp [f]) (hf_fderiv (0, 0))
      (by norm_num [Matrix.trace_fin_two]) (by norm_num [Matrix.det_fin_two]),
    fun hgas ↦ by
      have h01 : ((1 : ℝ), (0 : ℝ)) = (0, 0) := tendsto_nhds_unique tendsto_const_nhds
        (hgas.2.2 (fun _ ↦ (1, 0)) ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
          rw [show f (1, 0) = 0 by simp [f]]
          exact hasDerivWithinAt_const t (Ici (0 : ℝ)) ((1 : ℝ), (0 : ℝ))⟩ (mem_univ _))
      norm_num at h01,
    not_isLyapunovStable_of_contDiffAt_det_neg (by simp [f])
      ((contDiff_fst.neg.add (contDiff_fst.pow 2)).prodMk contDiff_snd.neg).contDiffAt
      (hf_fderiv (1, 0)) (by norm_num [Matrix.det_fin_two]),
    fun x hx hx0 t ht ↦ eqOn_Ici_of_locallyLipschitzOn (v := fun u : ℝ ↦ -u + u ^ 2)
      (x := fun r ↦ (x r).1) (y := fun _ ↦ 0)
      (locallyLipschitzOn_univ_of_contDiff (contDiff_id.neg.add (contDiff_id.pow 2)))
      ⟨hx0, fun _ _ ↦ mem_univ _, fun s hs ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt hs)⟩
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
        simpa using hasDerivWithinAt_const s (Ici (0 : ℝ)) (0 : ℝ)⟩ ht,
    fun hinv ↦ by
      let x : ℝ → ℝ × ℝ := fun t ↦ (0, Real.exp (-t))
      have h1 : Real.exp (-1 : ℝ) = 1 := hinv x
        ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
          simpa [x, f] using (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).prodMk
            (by simpa using (hasDerivAt_id t).fun_neg.exp.hasDerivWithinAt (s := Ici 0))⟩
        (by simp [x]) 1 zero_le_one
      linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]⟩

end Witnesses

end ODE

end
