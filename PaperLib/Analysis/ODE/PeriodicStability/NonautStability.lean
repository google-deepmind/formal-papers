module

public import PaperLib.Analysis.ODE.PeriodicStability.Disconjugacy
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Nonautonomous Trajectory Stability and Planar Schur–Cohn Discrete Lyapunov Theory

This module develops nonautonomous forward trajectory stability on real normed spaces, invariance
under topological linear conjugacies, time translations, and autonomous specialization, and the
algebraic `2 × 2` Schur–Cohn discrete Lyapunov contraction and instability dichotomy, proved under
standard Lean axioms:

## Main declarations

- `ODE.IsNonautForwardODESolIci`, `ODE.IsNonautLyapunovStableOn`,
  `ODE.IsNonautAsymptoticallyStableOn`: forward ODE solutions on `Set.Ici t₀` and nonautonomous
  Lyapunov and local asymptotic stability predicates with `_def`, `_iff`, and projection APIs.
- `ODE.isNonautLyapunovStableOn_conj_iff`, `ODE.isNonautAsymptoticallyStableOn_conj_iff`,
  `ODE.isNonautLyapunovStableOn_shift_iff`, `ODE.isNonautAsymptoticallyStableOn_shift_iff`:
  invariance under `ContinuousLinearEquiv` conjugacies and affine time translations.
- `ODE.isNonautLyapunovStableOn_const_iff_isLyapunovStable`,
  `ODE.isNonautAsymptoticallyStableOn_const_iff_isLocallyAsymptoticallyStable`: equivalence with
  autonomous equilibrium stability on proper spaces under local Lipschitz regularity.
- `ODE.schurCohnLyapunovMatrix`, `ODE.isSymm_schurCohnLyapunovMatrix`,
  `ODE.schurCohnLyapunovMatrix_sub_mul`, `ODE.posDef_schurCohnLyapunovMatrix`,
  `ODE.exists_posDef_norm_mulVec_le_of_schurCohn`,
  `ODE.exists_eigenvector_norm_gt_one_of_not_schurCohn`: algebraic discrete Lyapunov matrix
  constructing an adapted inner-product contraction norm in the interior of the `2 × 2` Schur–Cohn
  triangle, and real unstable eigenvalue/eigenvector existence across the flip and saddle
  boundaries.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral Matrix Metric Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

namespace ODE

section NonautStabilityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **forward ODE solution on `Set.Ici t₀`** for the time-dependent
vector field `f : ℝ → E → E` if `x` has derivative `f t (x t)` within `Set.Ici t₀` at every
`t ≥ t₀`. -/
def IsNonautForwardODESolIci (f : ℝ → E → E) (t₀ : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t

/-- Defining equality for `ODE.IsNonautForwardODESolIci`. -/
theorem isNonautForwardODESolIci_def (f : ℝ → E → E) (t₀ : ℝ) (x : ℝ → E) :
    IsNonautForwardODESolIci f t₀ x =
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t) := rfl

@[simp, grind =]
theorem isNonautForwardODESolIci_iff {f : ℝ → E → E} {t₀ : ℝ} {x : ℝ → E} :
    IsNonautForwardODESolIci f t₀ x ↔
      ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t := Iff.rfl

/-- Every forward ODE solution on `Set.Ici t₀` is continuous on `Set.Ici t₀`. -/
theorem IsNonautForwardODESolIci.continuousOn {f : ℝ → E → E} {t₀ : ℝ} {x : ℝ → E}
    (hx : IsNonautForwardODESolIci f t₀ x) : ContinuousOn x (Ici t₀) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- A forward ODE solution on `Set.Ici t₀` has a two-sided derivative at every `t > t₀`. -/
theorem IsNonautForwardODESolIci.hasDerivAt {f : ℝ → E → E} {t₀ : ℝ} {x : ℝ → E}
    (hx : IsNonautForwardODESolIci f t₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (f t (x t)) t :=
  (hx t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time translation of a forward ODE solution on `Set.Ici t₀`. -/
theorem IsNonautForwardODESolIci.shift {f : ℝ → E → E} {t₀ : ℝ} {x : ℝ → E}
    (hx : IsNonautForwardODESolIci f t₀ x) (s : ℝ) :
    IsNonautForwardODESolIci (fun t y ↦ f (t + s) y) (t₀ - s) (fun t ↦ x (t + s)) := by
  intro t ht
  have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Ici (t₀ - s)) (Ici t₀) := fun u hu ↦ by
    have : t₀ - s ≤ u := hu; change t₀ ≤ u + s; linarith
  simpa only [one_smul, Function.comp_def] using
    (hx (t + s) (hmaps ht)).scomp t ((hasDerivAt_id' t).add_const s).hasDerivWithinAt hmaps

/-- Post-composition by a continuous linear equivalence `e : E ≃L[ℝ] F` preserves forward ODE
solutions on `Set.Ici t₀`. -/
theorem IsNonautForwardODESolIci.comp_cle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {f : ℝ → E → E} {t₀ : ℝ} {x : ℝ → E}
    (hx : IsNonautForwardODESolIci f t₀ x) :
    IsNonautForwardODESolIci (fun t y ↦ e (f t (e.symm y))) t₀ (fun t ↦ e (x t)) := by
  intro t ht
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using
    e.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)

/-- For an autonomous vector field `g : E → E`, forward ODE solutions on `Set.Ici 0` coincide
with `ODE.IsGlobalForwardODESol g Set.univ (x 0) x`. -/
theorem isNonautForwardODESolIci_zero_const_iff_isGlobalForwardODESol {g : E → E} {x : ℝ → E} :
    IsNonautForwardODESolIci (fun _ ↦ g) 0 x ↔ IsGlobalForwardODESol g univ (x 0) x :=
  ⟨fun hx ↦ ⟨rfl, fun _ _ ↦ mem_univ _, hx⟩, fun hx ↦ hx.2.2⟩

/-- A reference trajectory `xStar : ℝ → E` is **Lyapunov stable on `Set.Ici t₀`** for
`x'(t) = f t (x t)` if `xStar` is a forward ODE solution on `Set.Ici t₀` and for every `ε > 0`
there exists `δ > 0` such that every initial state within `δ` of `xStar t₀` admits at least one
forward solution on `Set.Ici t₀` and every forward solution starting within `δ` of `xStar t₀`
remains within `ε` of `xStar t` for all `t ≥ t₀`. -/
def IsNonautLyapunovStableOn (f : ℝ → E → E) (xStar : ℝ → E) (t₀ : ℝ) : Prop :=
  IsNonautForwardODESolIci f t₀ xStar ∧
    ∀ ε > 0, ∃ δ > 0,
      (∀ x₀ : E, ‖x₀ - xStar t₀‖ < δ →
        ∃ x : ℝ → E, IsNonautForwardODESolIci f t₀ x ∧ x t₀ = x₀) ∧
      (∀ x : ℝ → E, IsNonautForwardODESolIci f t₀ x → ‖x t₀ - xStar t₀‖ < δ →
        ∀ t ∈ Ici t₀, ‖x t - xStar t‖ < ε)

/-- Defining equality for `ODE.IsNonautLyapunovStableOn`. -/
theorem isNonautLyapunovStableOn_def (f : ℝ → E → E) (xStar : ℝ → E) (t₀ : ℝ) :
    IsNonautLyapunovStableOn f xStar t₀ =
      (IsNonautForwardODESolIci f t₀ xStar ∧
        ∀ ε > 0, ∃ δ > 0,
          (∀ x₀ : E, ‖x₀ - xStar t₀‖ < δ →
            ∃ x : ℝ → E, IsNonautForwardODESolIci f t₀ x ∧ x t₀ = x₀) ∧
          (∀ x : ℝ → E, IsNonautForwardODESolIci f t₀ x → ‖x t₀ - xStar t₀‖ < δ →
            ∀ t ∈ Ici t₀, ‖x t - xStar t‖ < ε)) := rfl

@[simp, grind =]
theorem isNonautLyapunovStableOn_iff {f : ℝ → E → E} {xStar : ℝ → E} {t₀ : ℝ} :
    IsNonautLyapunovStableOn f xStar t₀ ↔
      IsNonautForwardODESolIci f t₀ xStar ∧
        ∀ ε > 0, ∃ δ > 0,
          (∀ x₀ : E, ‖x₀ - xStar t₀‖ < δ →
            ∃ x : ℝ → E, IsNonautForwardODESolIci f t₀ x ∧ x t₀ = x₀) ∧
          (∀ x : ℝ → E, IsNonautForwardODESolIci f t₀ x → ‖x t₀ - xStar t₀‖ < δ →
            ∀ t ∈ Ici t₀, ‖x t - xStar t‖ < ε) := Iff.rfl

/-- A reference trajectory `xStar : ℝ → E` is **locally asymptotically stable on `Set.Ici t₀`**
for `x'(t) = f t (x t)` if it is Lyapunov stable on `Set.Ici t₀` and there exists an attraction
radius `δ₀ > 0` such that `‖x t - xStar t‖ → 0` as `t → +∞` for every forward solution starting
within `δ₀` of `xStar t₀`. -/
def IsNonautAsymptoticallyStableOn (f : ℝ → E → E) (xStar : ℝ → E) (t₀ : ℝ) : Prop :=
  IsNonautLyapunovStableOn f xStar t₀ ∧
    ∃ δ₀ > 0, ∀ x : ℝ → E, IsNonautForwardODESolIci f t₀ x →
      ‖x t₀ - xStar t₀‖ < δ₀ → Tendsto (fun t ↦ ‖x t - xStar t‖) atTop (𝓝 0)

/-- Defining equality for `ODE.IsNonautAsymptoticallyStableOn`. -/
theorem isNonautAsymptoticallyStableOn_def (f : ℝ → E → E) (xStar : ℝ → E) (t₀ : ℝ) :
    IsNonautAsymptoticallyStableOn f xStar t₀ =
      (IsNonautLyapunovStableOn f xStar t₀ ∧
        ∃ δ₀ > 0, ∀ x : ℝ → E, IsNonautForwardODESolIci f t₀ x →
          ‖x t₀ - xStar t₀‖ < δ₀ → Tendsto (fun t ↦ ‖x t - xStar t‖) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isNonautAsymptoticallyStableOn_iff {f : ℝ → E → E} {xStar : ℝ → E} {t₀ : ℝ} :
    IsNonautAsymptoticallyStableOn f xStar t₀ ↔
      IsNonautLyapunovStableOn f xStar t₀ ∧
        ∃ δ₀ > 0, ∀ x : ℝ → E, IsNonautForwardODESolIci f t₀ x →
          ‖x t₀ - xStar t₀‖ < δ₀ → Tendsto (fun t ↦ ‖x t - xStar t‖) atTop (𝓝 0) := Iff.rfl

theorem IsNonautAsymptoticallyStableOn.isNonautLyapunovStableOn {f : ℝ → E → E} {xStar : ℝ → E}
    {t₀ : ℝ} (h : IsNonautAsymptoticallyStableOn f xStar t₀) :
    IsNonautLyapunovStableOn f xStar t₀ := h.1

end NonautStabilityDefs

section NonautStabilityEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_cle_sub_lt_of_div (e : E ≃L[ℝ] F) {u v : E} {r : ℝ}
    (h : ‖u - v‖ < r / (‖(e : E →L[ℝ] F)‖ + 1)) : ‖e u - e v‖ < r := by
  have he : 0 < ‖(e : E →L[ℝ] F)‖ + 1 := by positivity
  calc ‖e u - e v‖ = ‖(e : E →L[ℝ] F) (u - v)‖ := by rw [← map_sub]; rfl
    _ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖u - v‖ :=
        ((e : E →L[ℝ] F).le_opNorm _).trans (by nlinarith [norm_nonneg (u - v)])
    _ < (‖(e : E →L[ℝ] F)‖ + 1) * (r / (‖(e : E →L[ℝ] F)‖ + 1)) := by gcongr
    _ = r := mul_div_cancel₀ r he.ne'

private lemma isNonautLyapunovStableOn_conj_of (e : E ≃L[ℝ] F) {f : ℝ → E → E}
    {xStar : ℝ → E} {t₀ : ℝ} (hf : IsNonautLyapunovStableOn f xStar t₀) :
    IsNonautLyapunovStableOn (fun t y ↦ e (f t (e.symm y))) (fun t ↦ e (xStar t)) t₀ := by
  refine ⟨hf.1.comp_cle e, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hex, hbd⟩ := hf.2 (ε / (‖(e : E →L[ℝ] F)‖ + 1)) (div_pos hε (by positivity))
  refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity), fun y₀ hy₀ ↦ ?_,
    fun y hy hy₀ t ht ↦ ?_⟩
  · have hx₀ : ‖e.symm y₀ - xStar t₀‖ < δ := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using norm_cle_sub_lt_of_div e.symm hy₀
    obtain ⟨x, hx, hxt₀⟩ := hex (e.symm y₀) hx₀
    exact ⟨fun t ↦ e (x t), hx.comp_cle e, by simp [hxt₀]⟩
  · have hx : IsNonautForwardODESolIci f t₀ (fun s ↦ e.symm (y s)) := by
      simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.apply_symm_apply] using hy.comp_cle e.symm
    have hxt₀ : ‖e.symm (y t₀) - xStar t₀‖ < δ := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using norm_cle_sub_lt_of_div e.symm hy₀
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      norm_cle_sub_lt_of_div e (hbd (fun s ↦ e.symm (y s)) hx hxt₀ t ht)

/-- Nonautonomous Lyapunov stability on `Set.Ici t₀` is invariant under conjugation by a
continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem isNonautLyapunovStableOn_conj_iff (e : E ≃L[ℝ] F) (f : ℝ → E → E) (xStar : ℝ → E)
    (t₀ : ℝ) :
    IsNonautLyapunovStableOn (fun t y ↦ e (f t (e.symm y))) (fun t ↦ e (xStar t)) t₀ ↔
      IsNonautLyapunovStableOn f xStar t₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using isNonautLyapunovStableOn_conj_of e.symm h,
   isNonautLyapunovStableOn_conj_of e⟩

private lemma isNonautAsymptoticallyStableOn_conj_of (e : E ≃L[ℝ] F) {f : ℝ → E → E}
    {xStar : ℝ → E} {t₀ : ℝ} (hf : IsNonautAsymptoticallyStableOn f xStar t₀) :
    IsNonautAsymptoticallyStableOn (fun t y ↦ e (f t (e.symm y))) (fun t ↦ e (xStar t)) t₀ := by
  refine ⟨isNonautLyapunovStableOn_conj_of e hf.1, ?_⟩
  obtain ⟨δ₀, hδ₀, hattr⟩ := hf.2
  refine ⟨δ₀ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ₀ (by positivity), fun y hy hy₀ ↦ ?_⟩
  have hx : IsNonautForwardODESolIci f t₀ (fun s ↦ e.symm (y s)) := by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hy.comp_cle e.symm
  have hxt₀ : ‖e.symm (y t₀) - xStar t₀‖ < δ₀ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using norm_cle_sub_lt_of_div e.symm hy₀
  have htend := hattr (fun s ↦ e.symm (y s)) hx hxt₀
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (by simpa only [mul_zero] using htend.const_mul ‖(e : E →L[ℝ] F)‖)
  calc ‖y t - e (xStar t)‖ = ‖(e : E →L[ℝ] F) (e.symm (y t) - xStar t)‖ := by
        simp only [map_sub, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    _ ≤ ‖(e : E →L[ℝ] F)‖ * ‖e.symm (y t) - xStar t‖ := (e : E →L[ℝ] F).le_opNorm _

/-- Nonautonomous local asymptotic stability on `Set.Ici t₀` is invariant under conjugation by a
continuous linear equivalence `e : E ≃L[ℝ] F`. -/
theorem isNonautAsymptoticallyStableOn_conj_iff (e : E ≃L[ℝ] F) (f : ℝ → E → E) (xStar : ℝ → E)
    (t₀ : ℝ) :
    IsNonautAsymptoticallyStableOn (fun t y ↦ e (f t (e.symm y))) (fun t ↦ e (xStar t)) t₀ ↔
      IsNonautAsymptoticallyStableOn f xStar t₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using
      isNonautAsymptoticallyStableOn_conj_of e.symm h,
   isNonautAsymptoticallyStableOn_conj_of e⟩

private lemma isNonautLyapunovStableOn_shift_of (f : ℝ → E → E) (xStar : ℝ → E) (t₀ s : ℝ)
    (hf : IsNonautLyapunovStableOn f xStar t₀) :
    IsNonautLyapunovStableOn (fun t x ↦ f (t + s) x) (fun t ↦ xStar (t + s)) (t₀ - s) := by
  refine ⟨hf.1.shift s, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hex, hbd⟩ := hf.2 ε hε
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_, fun y hy hy₀ τ hτ ↦ ?_⟩
  · obtain ⟨x, hx, hxt₀⟩ := hex x₀ (by simpa [sub_add_cancel] using hx₀)
    exact ⟨fun τ ↦ x (τ + s), hx.shift s, by simp [sub_add_cancel, hxt₀]⟩
  · have hx : IsNonautForwardODESolIci f t₀ (fun t ↦ y (t - s)) := by
      have hsh := hy.shift (-s)
      have hf_eq : (fun t x ↦ f (t + -s + s) x) = f := by funext t x; simp
      have ht_eq : t₀ - s - -s = t₀ := by ring
      have hy_eq : (fun t ↦ y (t + -s)) = (fun t ↦ y (t - s)) := by
        funext t; simp [sub_eq_add_neg]
      rwa [hf_eq, ht_eq, hy_eq] at hsh
    have hxt₀ : ‖y (t₀ - s) - xStar t₀‖ < δ := by simpa [sub_add_cancel] using hy₀
    have hmem : τ + s ∈ Ici t₀ := by
      have : t₀ - s ≤ τ := hτ; change t₀ ≤ τ + s; linarith
    simpa only [add_sub_cancel_right] using hbd (fun t ↦ y (t - s)) hx hxt₀ (τ + s) hmem

/-- Affine time-translation invariance of nonautonomous Lyapunov stability. -/
theorem isNonautLyapunovStableOn_shift_iff (f : ℝ → E → E) (xStar : ℝ → E) (t₀ s : ℝ) :
    IsNonautLyapunovStableOn (fun t x ↦ f (t + s) x) (fun t ↦ xStar (t + s)) (t₀ - s) ↔
      IsNonautLyapunovStableOn f xStar t₀ :=
  ⟨fun h ↦ by
    have hsh := isNonautLyapunovStableOn_shift_of (fun t x ↦ f (t + s) x)
      (fun t ↦ xStar (t + s)) (t₀ - s) (-s) h
    have hf_eq : (fun t x ↦ f (t + -s + s) x) = f := by funext t x; simp
    have hx_eq : (fun t ↦ xStar (t + -s + s)) = xStar := by funext t; simp
    have ht_eq : t₀ - s - -s = t₀ := by ring
    rwa [hf_eq, hx_eq, ht_eq] at hsh,
   isNonautLyapunovStableOn_shift_of f xStar t₀ s⟩

private lemma isNonautAsymptoticallyStableOn_shift_of (f : ℝ → E → E) (xStar : ℝ → E) (t₀ s : ℝ)
    (hf : IsNonautAsymptoticallyStableOn f xStar t₀) :
    IsNonautAsymptoticallyStableOn (fun t x ↦ f (t + s) x) (fun t ↦ xStar (t + s)) (t₀ - s) := by
  refine ⟨isNonautLyapunovStableOn_shift_of f xStar t₀ s hf.1, ?_⟩
  obtain ⟨δ₀, hδ₀, hattr⟩ := hf.2
  refine ⟨δ₀, hδ₀, fun y hy hy₀ ↦ ?_⟩
  have hx : IsNonautForwardODESolIci f t₀ (fun t ↦ y (t - s)) := by
    have hsh := hy.shift (-s)
    have hf_eq : (fun t x ↦ f (t + -s + s) x) = f := by funext t x; simp
    have ht_eq : t₀ - s - -s = t₀ := by ring
    have hy_eq : (fun t ↦ y (t + -s)) = (fun t ↦ y (t - s)) := by
      funext t; simp [sub_eq_add_neg]
    rwa [hf_eq, ht_eq, hy_eq] at hsh
  have hxt₀ : ‖y (t₀ - s) - xStar t₀‖ < δ₀ := by simpa [sub_add_cancel] using hy₀
  have htend := hattr (fun t ↦ y (t - s)) hx hxt₀
  have hcomp := htend.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := s)))
  simpa only [Function.comp_def, id_eq, add_sub_cancel_right] using hcomp

/-- Affine time-translation invariance of nonautonomous local asymptotic stability. -/
theorem isNonautAsymptoticallyStableOn_shift_iff (f : ℝ → E → E) (xStar : ℝ → E) (t₀ s : ℝ) :
    IsNonautAsymptoticallyStableOn (fun t x ↦ f (t + s) x) (fun t ↦ xStar (t + s)) (t₀ - s) ↔
      IsNonautAsymptoticallyStableOn f xStar t₀ :=
  ⟨fun h ↦ by
    have hsh := isNonautAsymptoticallyStableOn_shift_of (fun t x ↦ f (t + s) x)
      (fun t ↦ xStar (t + s)) (t₀ - s) (-s) h
    have hf_eq : (fun t x ↦ f (t + -s + s) x) = f := by funext t x; simp
    have hx_eq : (fun t ↦ xStar (t + -s + s)) = xStar := by funext t; simp
    have ht_eq : t₀ - s - -s = t₀ := by ring
    rwa [hf_eq, hx_eq, ht_eq] at hsh,
   isNonautAsymptoticallyStableOn_shift_of f xStar t₀ s⟩

/-- On a proper real normed space, nonautonomous Lyapunov stability of a constant equilibrium
`xStar ≡ x₀` for a locally Lipschitz autonomous vector field `g` with `g x₀ = 0` is equivalent
to `ODE.IsLyapunovStable g x₀`. -/
theorem isNonautLyapunovStableOn_const_iff_isLyapunovStable [ProperSpace E]
    {g : E → E} {x₀ : E} (hg0 : g x₀ = 0)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K g U) (t₀ : ℝ) :
    IsNonautLyapunovStableOn (fun _ ↦ g) (fun _ ↦ x₀) t₀ ↔ IsLyapunovStable g x₀ := by
  have hshift : IsNonautLyapunovStableOn (fun _ ↦ g) (fun _ ↦ x₀) t₀ ↔
      IsNonautLyapunovStableOn (fun _ ↦ g) (fun _ ↦ x₀) 0 := by
    have h1 := isNonautLyapunovStableOn_shift_iff (fun _ ↦ g) (fun _ ↦ x₀) t₀ t₀
    rw [sub_self] at h1
    exact h1.symm
  rw [hshift]
  obtain ⟨U, hU_nhds, K, hK⟩ := hlip
  obtain ⟨r₀, hr₀, hball_U⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hloc_lip : LocallyLipschitzOn (ball x₀ r₀) g := fun x hx ↦
    ⟨K, ball x₀ r₀, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx), hK.mono hball_U⟩
  constructor
  · intro hnonaut
    refine ⟨hg0, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hex, hbd⟩ := hnonaut.2 (min ε r₀) (lt_min hε hr₀)
    refine ⟨δ, hδ, fun T hT x hx h0 t ht ↦ ?_⟩
    obtain ⟨xtilde, hxtilde_sol, hxtilde0⟩ := hex (x 0) h0
    have hxtilde_glob : IsGlobalForwardODESol g univ (x 0) xtilde :=
      hxtilde0 ▸ isNonautForwardODESolIci_zero_const_iff_isGlobalForwardODESol.mp hxtilde_sol
    have hxtilde_ball : ∀ s ≥ 0, xtilde s ∈ ball x₀ r₀ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hbd xtilde hxtilde_sol (by simpa [hxtilde0] using h0) s hs).trans_le (min_le_right _ _)
    suffices hagree : EqOn x xtilde (Icc 0 T) by
      rw [hagree ht]
      exact (hbd xtilde hxtilde_sol (by simpa [hxtilde0] using h0) t ht.1).trans_le
        (min_le_left _ _)
    by_contra hne
    have hx_cont : ContinuousOn x (Icc 0 T) := hx.continuousOn
    have hxtilde_cont : ContinuousOn xtilde (Icc 0 T) := (hxtilde_glob.restrict_Icc hT).continuousOn
    let S : Set ℝ := Icc 0 T ∩ {s | x s ≠ xtilde s}
    have hSne : S.Nonempty :=
      Classical.byContradiction fun hempty ↦ hne fun s hs ↦
        Classical.byContradiction fun hdiff ↦ hempty ⟨s, hs, hdiff⟩
    have hSbdd : BddBelow S := ⟨0, fun _ (h : _ ∈ Icc 0 T ∩ _) ↦ h.1.1⟩
    let τ : ℝ := sInf S
    obtain ⟨s₀, hs₀⟩ := id hSne
    have hτ_mem : τ ∈ Icc 0 T :=
      ⟨le_csInf hSne fun _ (h : _ ∈ Icc 0 T ∩ _) ↦ h.1.1, (csInf_le hSbdd hs₀).trans hs₀.1.2⟩
    have hτ_eq : x τ = xtilde τ := by
      by_cases hτ0 : τ = 0
      · rw [hτ0, hxtilde0]
      · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 (Ne.symm hτ0)
        have hIco_sub : Ico 0 τ ⊆ Icc 0 T := fun u hu ↦ ⟨hu.1, hu.2.le.trans hτ_mem.2⟩
        have hIco_eq : EqOn x xtilde (Ico 0 τ) := fun u hu ↦ by
          by_contra hdiff
          exact not_lt.mpr (csInf_le hSbdd ⟨hIco_sub hu, hdiff⟩) hu.2
        have hnhds : Ico 0 τ ∈ 𝓝[<] τ := Ico_mem_nhdsLT hτ_pos
        have hx_lim : Tendsto x (𝓝[<] τ) (𝓝 (x τ)) :=
          (hx_cont τ hτ_mem).mono_left (nhdsWithin_mono τ hIco_sub) |>.mono_left
            (nhdsWithin_le_iff.mpr hnhds)
        have hxt_lim : Tendsto xtilde (𝓝[<] τ) (𝓝 (xtilde τ)) :=
          (hxtilde_cont τ hτ_mem).mono_left (nhdsWithin_mono τ hIco_sub) |>.mono_left
            (nhdsWithin_le_iff.mpr hnhds)
        have hxt_lim' : Tendsto x (𝓝[<] τ) (𝓝 (xtilde τ)) :=
          hxt_lim.congr' (Filter.eventuallyEq_of_mem hnhds fun u hu ↦ (hIco_eq hu).symm)
        exact tendsto_nhds_unique hx_lim hxt_lim'
    have hτ_in : x τ ∈ ball x₀ r₀ := hτ_eq ▸ hxtilde_ball τ hτ_mem.1
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp (hx_cont τ hτ_mem)
      (r₀ - dist (x τ) x₀) (sub_pos.mpr hτ_in)
    let T₁ : ℝ := min T (τ + η / 2)
    have hT₁_le : T₁ ≤ T := min_le_left _ _
    have hτ_le_T₁ : τ ≤ T₁ := le_min hτ_mem.2 (by linarith)
    have h0_le_T₁ : 0 ≤ T₁ := le_trans hτ_mem.1 hτ_le_T₁
    have hx_in_T₁ : ∀ s ∈ Icc 0 T₁, x s ∈ ball x₀ r₀ := by
      intro s hs
      by_cases hst : s < τ
      · have hs_not : s ∉ S := fun hmem ↦ not_lt.mpr (csInf_le hSbdd hmem) hst
        have hseq : x s = xtilde s := by
          by_contra hdiff; exact hs_not ⟨⟨hs.1, hs.2.trans hT₁_le⟩, hdiff⟩
        rw [hseq]; exact hxtilde_ball s hs.1
      · push Not at hst
        have hdist : dist s τ < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
          have : s ≤ τ + η / 2 := hs.2.trans (min_le_right _ _); linarith
        have h1 := hη_ball ⟨hs.1, hs.2.trans hT₁_le⟩ hdist
        rw [Metric.mem_ball]
        linarith [dist_triangle (x s) (x τ) x₀]
    have hagree_T₁ : EqOn x xtilde (Icc 0 T₁) :=
      eqOn_Icc_of_locallyLipschitzOn hloc_lip
        ⟨h0_le_T₁, rfl, hx_in_T₁, (hx.restrict_Icc h0_le_T₁ hT₁_le).2.2.2⟩
        ⟨h0_le_T₁, hxtilde0, fun s hs ↦ hxtilde_ball s hs.1,
          (hxtilde_glob.restrict_Icc h0_le_T₁).2.2.2⟩
    by_cases hτT : τ = T
    · obtain ⟨s, hsS, _⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right τ one_pos)
      have hτ_le : τ ≤ s := csInf_le hSbdd hsS
      exact hsS.2 ((le_antisymm (hτT ▸ hsS.1.2) hτ_le) ▸ hτ_eq)
    · have hτ_lt_T : τ < T := lt_of_le_of_ne hτ_mem.2 hτT
      obtain ⟨s, hsS, hs_lt⟩ :=
        exists_lt_of_csInf_lt hSne (lt_min hτ_lt_T (lt_add_of_pos_right τ (half_pos hη)))
      exact hsS.2 (hagree_T₁ ⟨hsS.1.1, hs_lt.le⟩)
  · intro haut
    refine ⟨?_, fun ε hε ↦ ?_⟩
    · exact isNonautForwardODESolIci_zero_const_iff_isGlobalForwardODESol.mpr
        ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
          simpa only [hg0] using (hasDerivWithinAt_const t (Ici 0) x₀)⟩
    · let r₁ : ℝ := min (ε / 2) (r₀ / 2)
      have hr₁ : 0 < r₁ := lt_min (half_pos hε) (half_pos hr₀)
      obtain ⟨δ₁, hδ₁, hstab⟩ := haut.2 r₁ hr₁
      let δ : ℝ := min δ₁ r₁
      refine ⟨δ, lt_min hδ₁ hr₁, fun y₀ hy₀ ↦ ?_, fun x hx h0 t ht ↦ ?_⟩
      · have hK_sub : closedBall x₀ r₁ ⊆ ball x₀ r₀ := fun z hz ↦ by
          rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]
          linarith [min_le_right (ε / 2) (r₀ / 2)]
        have hy₀_mem : y₀ ∈ closedBall x₀ r₁ := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (hy₀.trans_le (min_le_right _ _)).le
        have htrap : ∀ T ≥ 0, ∀ z : ℝ → E, IsLocalForwardODESol g (ball x₀ r₀) y₀ T z →
            ∀ s ∈ Icc 0 T, z s ∈ closedBall x₀ r₁ := fun T hT z hz s hs ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hz_univ : IsLocalForwardODESol g univ (z 0) T z :=
            ⟨hz.nonneg, rfl, fun _ _ ↦ mem_univ _, hz.2.2.2⟩
          have hz0 : ‖z 0 - x₀‖ < δ₁ := by
            rw [hz.apply_zero]; exact hy₀.trans_le (min_le_left _ _)
          exact (hstab T hT z hz_univ hz0 s hs).le
        obtain ⟨x, hx_sol, _⟩ := exists_globalForwardODESol_of_compact_trap isOpen_ball hloc_lip
          (isCompact_closedBall x₀ r₁) hK_sub hy₀_mem htrap
        exact ⟨x, isNonautForwardODESolIci_zero_const_iff_isGlobalForwardODESol.mpr
          ⟨rfl, fun _ _ ↦ mem_univ _, hx_sol.2.2⟩, hx_sol.apply_zero⟩
      · have hx_glob : IsGlobalForwardODESol g univ (x 0) x :=
          isNonautForwardODESolIci_zero_const_iff_isGlobalForwardODESol.mp hx
        have hlt := hstab t ht x (hx_glob.restrict_Icc ht)
          (h0.trans_le (min_le_left _ _)) t (right_mem_Icc.mpr ht)
        linarith [min_le_left (ε / 2) (r₀ / 2)]

/-- On a proper real normed space, nonautonomous local asymptotic stability of a constant
equilibrium `xStar ≡ x₀` for a locally Lipschitz autonomous vector field `g` with `g x₀ = 0` is
equivalent to `ODE.IsLocallyAsymptoticallyStable g x₀`. -/
theorem isNonautAsymptoticallyStableOn_const_iff_isLocallyAsymptoticallyStable [ProperSpace E]
    {g : E → E} {x₀ : E} (hg0 : g x₀ = 0)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K g U) (t₀ : ℝ) :
    IsNonautAsymptoticallyStableOn (fun _ ↦ g) (fun _ ↦ x₀) t₀ ↔
      IsLocallyAsymptoticallyStable g x₀ := by
  have hshift : IsNonautAsymptoticallyStableOn (fun _ ↦ g) (fun _ ↦ x₀) t₀ ↔
      IsNonautAsymptoticallyStableOn (fun _ ↦ g) (fun _ ↦ x₀) 0 := by
    have h1 := isNonautAsymptoticallyStableOn_shift_iff (fun _ ↦ g) (fun _ ↦ x₀) t₀ t₀
    rw [sub_self] at h1
    exact h1.symm
  rw [hshift, isNonautAsymptoticallyStableOn_iff, isLocallyAsymptoticallyStable_iff,
    isNonautLyapunovStableOn_const_iff_isLyapunovStable hg0 hlip 0]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨δ₀, hδ₀, hattr⟩
    refine ⟨δ₀, hδ₀, fun x hx h0 ↦ ?_⟩
    have hx_nonaut : IsNonautForwardODESolIci (fun _ ↦ g) 0 x :=
      isNonautForwardODESolIci_zero_const_iff_isGlobalForwardODESol.mpr (hx.apply_zero ▸ hx)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hattr x hx_nonaut h0)
  · rintro ⟨δ₀, hδ₀, hattr⟩
    refine ⟨δ₀, hδ₀, fun x hx h0 ↦ ?_⟩
    have hx_glob : IsGlobalForwardODESol g univ (x 0) x :=
      isNonautForwardODESolIci_zero_const_iff_isGlobalForwardODESol.mp hx
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hattr x hx_glob h0)

end NonautStabilityEquiv

section PlanarSchurCohn

/-- Cleared-denominator discrete Lyapunov matrix
`P̃ = (1 + Δ - τ²(1 - Δ)) I₂ + (1 + Δ) Mᵀ M - τ Δ (Mᵀ + M)` for `M : Matrix (Fin 2) (Fin 2) ℝ`,
satisfying `P̃ - Mᵀ * P̃ * M = (1 - Δ)((1 + Δ)² - τ²) I₂`. -/
noncomputable def schurCohnLyapunovMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let τ : ℝ := M.trace
  let Δ : ℝ := M.det
  (1 + Δ - τ ^ 2 * (1 - Δ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (1 + Δ) • (Mᵀ * M) + (-τ * Δ) • (Mᵀ + M)

/-- Defining formula for `ODE.schurCohnLyapunovMatrix`. -/
theorem schurCohnLyapunovMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    schurCohnLyapunovMatrix M =
      (1 + M.det - M.trace ^ 2 * (1 - M.det)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 + M.det) • (Mᵀ * M) + (-M.trace * M.det) • (Mᵀ + M) := rfl

/-- `ODE.schurCohnLyapunovMatrix M` is symmetric (`P̃ᵀ = P̃`). -/
theorem isSymm_schurCohnLyapunovMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (schurCohnLyapunovMatrix M).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [schurCohnLyapunovMatrix_def, Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring

/-- Exact discrete Stein/Lyapunov identity for `2 × 2` real matrices:
`P̃ - Mᵀ * P̃ * M = (1 - M.det) * ((1 + M.det) ^ 2 - M.trace ^ 2) • 1`. -/
theorem schurCohnLyapunovMatrix_sub_mul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    schurCohnLyapunovMatrix M - Mᵀ * schurCohnLyapunovMatrix M * M =
      ((1 - M.det) * ((1 + M.det) ^ 2 - M.trace ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schurCohnLyapunovMatrix_def, Matrix.mul_apply, Matrix.trace_fin_two,
      Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

private lemma dotProduct_schurCohnLyapunovMatrix_eq (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ℝ) :
    (1 + M.det) * dotProduct v (schurCohnLyapunovMatrix M *ᵥ v) =
      (((1 + M.det) * (M *ᵥ v) 0 - M.trace * M.det * v 0) ^ 2 +
        ((1 + M.det) * (M *ᵥ v) 1 - M.trace * M.det * v 1) ^ 2) +
      ((1 + M.det) ^ 2 - M.trace ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
  simp only [schurCohnLyapunovMatrix_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two, smul_eq_mul]
  ring

private lemma dotProduct_finTwo_le_entry_sum (P : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    dotProduct u (P *ᵥ u) ≤
      (|P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1) * (u 0 ^ 2 + u 1 ^ 2) := by
  have hval : dotProduct u (P *ᵥ u) =
      P 0 0 * u 0 ^ 2 + (P 0 1 + P 1 0) * (u 0 * u 1) + P 1 1 * u 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hval]
  have hb0 : P 0 0 * u 0 ^ 2 ≤ |P 0 0| * (u 0 ^ 2 + u 1 ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _))
  have hb1 : P 1 1 * u 1 ^ 2 ≤ |P 1 1| * (u 0 ^ 2 + u 1 ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _))
  have hb01 : (P 0 1 + P 1 0) * (u 0 * u 1) ≤ (|P 0 1| + |P 1 0|) * (u 0 ^ 2 + u 1 ^ 2) := by
    have h1 : (P 0 1 + P 1 0) * (u 0 * u 1) ≤ |P 0 1 + P 1 0| * |u 0 * u 1| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |u 0 * u 1| ≤ u 0 ^ 2 + u 1 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u 0| - |u 1|), sq_abs (u 0), sq_abs (u 1)]
    exact h1.trans (mul_le_mul (abs_add_le _ _) h2 (abs_nonneg _) (by positivity))
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- Inside the Schur–Cohn triangle (`|M.det| < 1` and `|M.trace| < 1 + M.det`),
`ODE.schurCohnLyapunovMatrix M` is symmetric positive-definite. -/
theorem posDef_schurCohnLyapunovMatrix {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |M.det| < 1) (htr : |M.trace| < 1 + M.det) :
    (schurCohnLyapunovMatrix M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_schurCohnLyapunovMatrix M, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  have h1 : 0 < 1 + M.det := by linarith [(abs_lt.mp hdet).1]
  have h2 : 0 < (1 + M.det) ^ 2 - M.trace ^ 2 := by have htr_b := abs_lt.mp htr; nlinarith
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle; push Not at hle
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (by ext i; fin_cases i <;> simp [hv0, hv1])
  have hid := dotProduct_schurCohnLyapunovMatrix_eq M v
  have hrhs : 0 < (((1 + M.det) * (M *ᵥ v) 0 - M.trace * M.det * v 0) ^ 2 +
      ((1 + M.det) * (M *ᵥ v) 1 - M.trace * M.det * v 1) ^ 2) +
      ((1 + M.det) ^ 2 - M.trace ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg ((1 + M.det) * (M *ᵥ v) 0 - M.trace * M.det * v 0),
      sq_nonneg ((1 + M.det) * (M *ᵥ v) 1 - M.trace * M.det * v 1)]
  nlinarith

/-- **Planar Schur–Cohn inner-product contraction**: if `|M.det| < 1` and `|M.trace| < 1 + M.det`,
there exist a symmetric positive-definite `2 × 2` matrix `P` and `θ ∈ Set.Ioo (0 : ℝ) 1` such that
`M` is a strict contraction in the `P`-inner-product norm on `ℝ × ℝ`. -/
theorem exists_posDef_norm_mulVec_le_of_schurCohn {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |M.det| < 1) (htr : |M.trace| < 1 + M.det) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ), P.PosDef ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ v : ℝ × ℝ,
        let w := prodMatrixCLM M v
        Real.sqrt (dotProduct ![w.1, w.2] (P *ᵥ ![w.1, w.2])) ≤
          θ * Real.sqrt (dotProduct ![v.1, v.2] (P *ᵥ ![v.1, v.2])) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := schurCohnLyapunovMatrix M
  have hP : P.PosDef := posDef_schurCohnLyapunovMatrix hdet htr
  have hP_nonneg : ∀ u : Fin 2 → ℝ, 0 ≤ dotProduct u (P *ᵥ u) := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · simpa only [star_trivial] using ((Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hu).le
  let D : ℝ := (1 - M.det) * ((1 + M.det) ^ 2 - M.trace ^ 2)
  have hD : 0 < D := by
    have hdet_b := abs_lt.mp hdet; have htr_b := abs_lt.mp htr
    exact mul_pos (by linarith) (by nlinarith)
  let C : ℝ := |P 0 0| + |P 0 1| + |P 1 0| + |P 1 1| + 1
  have hC : 0 < C := by positivity
  have hstep : ∀ u : Fin 2 → ℝ,
      dotProduct (M *ᵥ u) (P *ᵥ (M *ᵥ u)) = dotProduct u (P *ᵥ u) - D * (u 0 ^ 2 + u 1 ^ 2) := by
    intro u
    have hid := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ dotProduct u (A *ᵥ u))
      (schurCohnLyapunovMatrix_sub_mul M)
    have hleft : dotProduct u ((P - Mᵀ * P * M) *ᵥ u) =
        dotProduct u (P *ᵥ u) - dotProduct (M *ᵥ u) (P *ᵥ (M *ᵥ u)) := by
      simp only [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hright : dotProduct u ((D • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ u) =
        D * (u 0 ^ 2 + u 1 ^ 2) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]; ring
    linarith
  have hDC : D ≤ C := by
    have h1 := hstep ![1, 0]; have h2 := hP_nonneg (M *ᵥ ![1, 0])
    have h3 := dotProduct_finTwo_le_entry_sum P ![1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, zero_pow two_ne_zero,
      add_zero, mul_one] at h1 h3
    linarith
  let r : ℝ := Real.sqrt (1 - D / C)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt_one : r < 1 := by
    rw [Real.sqrt_lt' one_pos]; have : 0 < D / C := div_pos hD hC; linarith
  let θ : ℝ := (1 + r) / 2
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  refine ⟨P, θ, hP, ⟨hθ_pos, by dsimp [θ]; linarith⟩, fun v ↦ ?_⟩
  intro w
  let u : Fin 2 → ℝ := ![v.1, v.2]
  have hMu : ![w.1, w.2] = M *ᵥ u := by
    ext i; fin_cases i <;>
      simp [w, u, prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hMu]
  have hsq_le : dotProduct (M *ᵥ u) (P *ᵥ (M *ᵥ u)) ≤ θ ^ 2 * dotProduct u (P *ᵥ u) := by
    have h1 := hstep u; have h2 := dotProduct_finTwo_le_entry_sum P u
    have hqu_nonneg := hP_nonneg u
    have hratio : D / C * dotProduct u (P *ᵥ u) ≤ D * (u 0 ^ 2 + u 1 ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]; nlinarith
    have hr_sq : r ^ 2 = 1 - D / C := Real.sq_sqrt (by rw [sub_nonneg, div_le_one hC]; exact hDC)
    have hr_le_θ : r ≤ θ := by dsimp [θ]; linarith
    have hr_sq_le : r ^ 2 ≤ θ ^ 2 := by nlinarith
    nlinarith
  calc Real.sqrt (dotProduct (M *ᵥ u) (P *ᵥ (M *ᵥ u)))
      ≤ Real.sqrt (θ ^ 2 * dotProduct u (P *ᵥ u)) := Real.sqrt_le_sqrt hsq_le
    _ = θ * Real.sqrt (dotProduct u (P *ᵥ u)) := by
        rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ_pos.le]

/-- **Planar Schur–Cohn boundary instability**: if either `1 + M.trace + M.det < 0` or
`1 - M.trace + M.det < 0`, then `M` has a real eigenvalue `ρ` with `1 < |ρ|` and a nonzero
eigenvector `v ≠ 0` satisfying `M *ᵥ v = ρ • v`. -/
theorem exists_eigenvector_norm_gt_one_of_not_schurCohn {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hviol : 1 + M.trace + M.det < 0 ∨ 1 - M.trace + M.det < 0) :
    ∃ (ρ : ℝ) (v : Fin 2 → ℝ), 1 < |ρ| ∧ v ≠ 0 ∧ M *ᵥ v = ρ • v := by
  let p : ℝ → ℝ := fun x ↦ x ^ 2 - M.trace * x + M.det
  have hp_cont : Continuous p := by fun_prop
  let R : ℝ := max 2 (|M.trace| + |M.det| + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_ge : |M.trace| + |M.det| + 2 ≤ R := le_max_right _ _
  have hR_sq : |M.trace| * R + |M.det| * R + 2 * R ≤ R ^ 2 := by
    have hmul : (|M.trace| + |M.det| + 2) * R ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hR_ge (by linarith)
    linarith
  have hdet_le_R : |M.det| ≤ |M.det| * R := by nlinarith [abs_nonneg M.det]
  have hp_R : 0 < p R := by
    have htr := mul_le_mul_of_nonneg_right (le_abs_self M.trace) (show (0 : ℝ) ≤ R by linarith)
    dsimp [p]; linarith [neg_abs_le M.det]
  have hp_negR : 0 < p (-R) := by
    have htr := mul_le_mul_of_nonneg_right (neg_le_abs M.trace) (show (0 : ℝ) ≤ R by linarith)
    dsimp [p]; linarith [neg_abs_le M.det]
  have hex_root : ∃ ρ : ℝ, 1 < |ρ| ∧ p ρ = 0 := by
    rcases hviol with hflip | hsaddle
    · obtain ⟨ρ, hρ_mem, hρ0⟩ := intermediate_value_Icc' (by linarith : -R ≤ -1)
        hp_cont.continuousOn ⟨by dsimp [p]; linarith, hp_negR.le⟩
      have hρ_lt : ρ < -1 := lt_of_le_of_ne hρ_mem.2 fun h ↦ by
        rw [h] at hρ0; dsimp [p] at hρ0; linarith
      exact ⟨ρ, by rw [lt_abs]; right; linarith, hρ0⟩
    · obtain ⟨ρ, hρ_mem, hρ0⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ R)
        hp_cont.continuousOn ⟨by dsimp [p]; linarith, hp_R.le⟩
      have hρ_gt : 1 < ρ := lt_of_le_of_ne hρ_mem.1 fun h ↦ by
        rw [← h] at hρ0; dsimp [p] at hρ0; linarith
      exact ⟨ρ, by rw [lt_abs]; left; exact hρ_gt, hρ0⟩
  obtain ⟨ρ, hρ_abs, hρ0⟩ := hex_root
  have hdet0 : (M - ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      sub_zero]
    have hp_eq : ρ ^ 2 - (M 0 0 + M 1 1) * ρ + (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 0 := by
      simpa [p, Matrix.trace_fin_two, Matrix.det_fin_two] using hρ0
    linarith
  obtain ⟨v, hv_ne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
  refine ⟨ρ, v, hρ_abs, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  exact hv0

end PlanarSchurCohn

end ODE
