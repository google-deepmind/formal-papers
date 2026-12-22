module

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Subspace-Constrained Lyapunov Stability, Orbital Stability, and Chetaev's Instability Theorem

Domain-agnostic stability and instability infrastructure for autonomous ordinary differential
equations $\dot{x} = f(x)$ on real normed and proper Banach spaces:

1. **Subspace-constrained equilibrium, trajectory, and orbital stability**:
   `ODE.IsLyapunovStableIn`, `ODE.IsLyapunovStableTrajectoryIn`, and `ODE.IsOrbitallyStableIn`,
   with `_def`/`_iff` characterizations, `Set.univ` specialization, constant-trajectory bridges,
   subset monotonicity, and pullback/instability transfer along lower-bounded (and
   finite-dimensional injective) continuous linear embeddings.
2. **Direct Lyapunov Stability Theorem**: general normed-space direct Lyapunov theorem
   `ODE.isLyapunovStable_of_lyapunov_hasFDerivAt` under uniform spherical lower bounds, and its
   proper-space specialization `ODE.isLyapunovStable_of_proper_lyapunov_hasFDerivAt`.
3. **Synchronized-time periodic instability & closure approximation**: instability of periodic
   trajectories under arbitrarily close period-shifted periodic perturbations
   (`ODE.not_isLyapunovStableTrajectoryIn_of_period_ne`), and trajectory instability from
   instability witnesses in `closure S` (`ODE.not_isLyapunovStableTrajectoryIn_of_closure_approx`).
4. **Chetaev's Instability Theorem**: finite-time exit from `Metric.ball x₀ r₀` across `{0 < V}`
   under uniform superlevel drift (`ODE.exists_ball_exit_of_chetaev_margin`) and continuous Fréchet
   derivatives (`ODE.exists_ball_exit_of_chetaev`), yielding constrained and unconstrained
   instability (`ODE.not_isLyapunovStableIn_of_chetaev`, `ODE.not_isLyapunovStable_of_chetaev`).
5. **Active and sharpness witnesses**: zero-linearization Chetaev instability (`f x = x ^ 2`),
   zero-linearization Lyapunov stability (`f x = -x ^ 3`), sharpness of `{0 < V}` accumulation at
   `x₀` (`f x = -x` with `V x = -x ^ 2`, and `f x = x * (x - 1)` with `V x = x - 3 / 2`), and a
   non-isochronous planar oscillator separating orbital stability from synchronized-time Lyapunov
   trajectory stability.

## Main declarations

* `ODE.IsLyapunovStableIn`, `ODE.isLyapunovStableIn_univ_iff`, `ODE.IsLyapunovStableIn.mono_set`,
  `ODE.not_isLyapunovStableIn_of_subset`, `ODE.not_isLyapunovStable_of_not_isLyapunovStableIn`
* `ODE.IsLyapunovStableTrajectoryIn`, `ODE.isLyapunovStableTrajectoryIn_const_iff`,
  `ODE.IsLyapunovStableTrajectoryIn.mono_set`, `ODE.not_isLyapunovStableTrajectoryIn_of_subset`
* `ODE.IsOrbitallyStableIn`, `ODE.IsLyapunovStableTrajectoryIn.isOrbitallyStableIn`,
  `ODE.isOrbitallyStableIn_univ_const_iff`
* `ODE.exists_pos_norm_le_of_injective`, `ODE.isLyapunovStableTrajectoryIn_of_embedding`,
  `ODE.not_isLyapunovStableTrajectoryIn_of_embedding`, `ODE.isLyapunovStableIn_of_embedding`,
  `ODE.not_isLyapunovStableIn_of_embedding`, `ODE.isLyapunovStableIn_of_injective`,
  `ODE.not_isLyapunovStableIn_of_injective`
* `ODE.isLyapunovStable_of_lyapunov_hasFDerivAt`,
  `ODE.isLyapunovStableIn_of_lyapunov_hasFDerivAt`,
  `ODE.isLyapunovStable_of_proper_lyapunov_hasFDerivAt`,
  `ODE.isLyapunovStableIn_of_proper_lyapunov_hasFDerivAt`
* `ODE.not_isLyapunovStableTrajectoryIn_of_period_ne`,
  `ODE.not_isLyapunovStableTrajectoryIn_of_closure_approx`
* `ODE.exists_pos_margin_of_continuousOn`, `ODE.exists_ball_exit_of_chetaev_margin`,
  `ODE.exists_ball_exit_of_chetaev`, `ODE.not_isLyapunovStableIn_of_chetaev_margin`,
  `ODE.not_isLyapunovStableIn_of_chetaev`, `ODE.not_isLyapunovStable_of_chetaev_margin`,
  `ODE.not_isLyapunovStable_of_chetaev`
* `ODE.not_isLyapunovStableIn_sq_Ici`, `ODE.not_isLyapunovStable_sq`,
  `ODE.isLyapunovStable_neg_cube`, `ODE.chetaev_sharpness_neg_id`,
  `ODE.chetaev_sharpness_nonempty_superlevel`, `ODE.nonIsochronousOscillator`,
  `ODE.nonIsochronousOrbit`, `ODE.isOrbitallyStableIn_nonIsochronousOrbit`,
  `ODE.not_isLyapunovStableTrajectoryIn_nonIsochronousOrbit`

## References

* Olga Rozanova, Marko Turzinsky, *On the properties of affine solutions of cold plasma
  equations*, arXiv:2211.16894 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace ODE

private lemma norm_sub_triangle {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)

private lemma exists_first_nonneg_on_Icc {g : ℝ → ℝ} {a u : ℝ} (hau : a ≤ u)
    (hg : ContinuousOn g (Icc a u)) (hga : g a < 0) (hgu : 0 ≤ g u) :
    ∃ tstar ∈ Ioc a u, g tstar = 0 ∧ ∀ s ∈ Ico a tstar, g s < 0 := by
  let C : Set ℝ := {s ∈ Icc a u | 0 ≤ g s}
  have hC_closed : IsClosed C := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf C
  have hmem : tstar ∈ C := hC_closed.csInf_mem ⟨u, ⟨hau, le_rfl⟩, hgu⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hneg : ∀ s ∈ Ico a tstar, g s < 0 := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hcont : ContinuousWithinAt g (Ico a tstar) tstar :=
    (hg tstar hmem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
  have : (𝓝[Ico a tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm
    (le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)) hmem.2, hneg⟩

/-! ## 1. Subspace-Constrained Equilibrium, Trajectory, and Orbital Stability -/

section ConstrainedStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An equilibrium `x₀ : E` (`f x₀ = 0`) is **Lyapunov stable in `S`** for `f : E → E` if `x₀ ∈ S`
and every local forward solution starting in `S` sufficiently close to `x₀` stays within `ε` of
`x₀` on `[0, T]`. -/
def IsLyapunovStableIn (f : E → E) (S : Set E) (x₀ : E) : Prop :=
  f x₀ = 0 ∧ x₀ ∈ S ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol f univ (x 0) T x → x 0 ∈ S → ‖x 0 - x₀‖ < δ →
    ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε

/-- Defining equality for `ODE.IsLyapunovStableIn`. -/
theorem isLyapunovStableIn_def (f : E → E) (S : Set E) (x₀ : E) :
    IsLyapunovStableIn f S x₀ = (f x₀ = 0 ∧ x₀ ∈ S ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
      IsLocalForwardODESol f univ (x 0) T x → x 0 ∈ S → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε) := rfl

@[grind =] theorem isLyapunovStableIn_iff {f : E → E} {S : Set E} {x₀ : E} :
    IsLyapunovStableIn f S x₀ ↔ f x₀ = 0 ∧ x₀ ∈ S ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
      IsLocalForwardODESol f univ (x 0) T x → x 0 ∈ S → ‖x 0 - x₀‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε := Iff.rfl

/-- An equilibrium that is Lyapunov stable in `S` satisfies `f x₀ = 0`. -/
theorem IsLyapunovStableIn.apply_eq_zero {f : E → E} {S : Set E} {x₀ : E}
    (h : IsLyapunovStableIn f S x₀) : f x₀ = 0 := h.1

/-- An equilibrium that is Lyapunov stable in `S` belongs to `S`. -/
theorem IsLyapunovStableIn.mem {f : E → E} {S : Set E} {x₀ : E}
    (h : IsLyapunovStableIn f S x₀) : x₀ ∈ S := h.2.1

/-- Subspace-constrained Lyapunov stability controls global forward solutions uniformly on
`[0, ∞)`. -/
theorem IsLyapunovStableIn.norm_lt_of_global {f : E → E} {S : Set E} {x₀ : E}
    (h : IsLyapunovStableIn f S x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ → E, IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ S → ‖x 0 - x₀‖ < δ →
      ∀ t ≥ 0, ‖x t - x₀‖ < ε :=
  let ⟨δ, hδ, hstab⟩ := h.2.2 ε hε
  ⟨δ, hδ, fun x hx hxS h0 t ht ↦ hstab t ht x (hx.restrict_Icc ht) hxS h0 t ⟨ht, le_rfl⟩⟩

@[simp] theorem isLyapunovStableIn_univ_iff {f : E → E} {x₀ : E} :
    IsLyapunovStableIn f univ x₀ ↔ IsLyapunovStable f x₀ := by
  rw [isLyapunovStableIn_iff, isLyapunovStable_iff]; simp

/-- Subset monotonicity for `ODE.IsLyapunovStableIn`. -/
theorem IsLyapunovStableIn.mono_set {f : E → E} {S₁ S₂ : Set E} {x₀ : E}
    (hsub : S₁ ⊆ S₂) (hx₀ : x₀ ∈ S₁) (h : IsLyapunovStableIn f S₂ x₀) :
    IsLyapunovStableIn f S₁ x₀ :=
  ⟨h.1, hx₀, fun ε hε ↦ let ⟨δ, hδ, hstab⟩ := h.2.2 ε hε
    ⟨δ, hδ, fun T hT x hx hxS₁ h0 ↦ hstab T hT x hx (hsub hxS₁) h0⟩⟩

/-- Contrapositive subset monotonicity for `ODE.IsLyapunovStableIn`. -/
theorem not_isLyapunovStableIn_of_subset {f : E → E} {S₁ S₂ : Set E} {x₀ : E}
    (hsub : S₁ ⊆ S₂) (hx₀ : x₀ ∈ S₁) (h : ¬ IsLyapunovStableIn f S₁ x₀) :
    ¬ IsLyapunovStableIn f S₂ x₀ := fun h₂ ↦ h (h₂.mono_set hsub hx₀)

/-- Instability in any subset `S` containing `x₀` rules out unconstrained Lyapunov stability. -/
theorem not_isLyapunovStable_of_not_isLyapunovStableIn {f : E → E} {S : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ S) (h : ¬ IsLyapunovStableIn f S x₀) : ¬ IsLyapunovStable f x₀ :=
  fun hstab ↦ not_isLyapunovStableIn_of_subset (subset_univ S) hx₀ h
    (isLyapunovStableIn_univ_iff.mpr hstab)

/-- A constant curve `fun _ ↦ x₀` is a global forward ODE solution in `Ω` iff `x₀ ∈ Ω` and
`f x₀ = 0`. -/
@[grind =] theorem isGlobalForwardODESol_const_iff {f : E → E} {Ω : Set E} {x₀ : E} :
    IsGlobalForwardODESol f Ω x₀ (fun _ ↦ x₀) ↔ x₀ ∈ Ω ∧ f x₀ = 0 := by
  refine ⟨fun h ↦ ⟨h.mem_domain le_rfl, (h.hasDerivAt zero_lt_one).unique
    (hasDerivAt_const (1 : ℝ) x₀)⟩, fun ⟨hΩ, hf₀⟩ ↦ ?_⟩
  rw [isGlobalForwardODESol_iff]
  exact ⟨rfl, fun _ _ ↦ hΩ, fun t _ ↦ by rw [hf₀]; exact hasDerivWithinAt_const t (Ici 0) x₀⟩

/-- A global forward trajectory `γ : ℝ → E` is **Lyapunov trajectory-stable in `S`** for `f` if
`γ 0 ∈ S` and nearby initial states in `S` remain uniformly close to `γ t` at synchronized times
`t ∈ [0, T]`. -/
def IsLyapunovStableTrajectoryIn (f : E → E) (S : Set E) (γ : ℝ → E) : Prop :=
  IsGlobalForwardODESol f univ (γ 0) γ ∧ γ 0 ∈ S ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol f univ (x 0) T x → x 0 ∈ S → ‖x 0 - γ 0‖ < δ →
    ∀ t ∈ Icc 0 T, ‖x t - γ t‖ < ε

/-- Defining equality for `ODE.IsLyapunovStableTrajectoryIn`. -/
theorem isLyapunovStableTrajectoryIn_def (f : E → E) (S : Set E) (γ : ℝ → E) :
    IsLyapunovStableTrajectoryIn f S γ = (IsGlobalForwardODESol f univ (γ 0) γ ∧ γ 0 ∈ S ∧
      ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f univ (x 0) T x →
        x 0 ∈ S → ‖x 0 - γ 0‖ < δ → ∀ t ∈ Icc 0 T, ‖x t - γ t‖ < ε) := rfl

@[grind =] theorem isLyapunovStableTrajectoryIn_iff {f : E → E} {S : Set E} {γ : ℝ → E} :
    IsLyapunovStableTrajectoryIn f S γ ↔ IsGlobalForwardODESol f univ (γ 0) γ ∧ γ 0 ∈ S ∧
      ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f univ (x 0) T x →
        x 0 ∈ S → ‖x 0 - γ 0‖ < δ → ∀ t ∈ Icc 0 T, ‖x t - γ t‖ < ε := Iff.rfl

/-- Underlying global forward solution of a stable trajectory. -/
theorem IsLyapunovStableTrajectoryIn.sol {f : E → E} {S : Set E} {γ : ℝ → E}
    (h : IsLyapunovStableTrajectoryIn f S γ) : IsGlobalForwardODESol f univ (γ 0) γ := h.1

/-- Initial-state membership `γ 0 ∈ S` of a stable trajectory in `S`. -/
theorem IsLyapunovStableTrajectoryIn.mem {f : E → E} {S : Set E} {γ : ℝ → E}
    (h : IsLyapunovStableTrajectoryIn f S γ) : γ 0 ∈ S := h.2.1

/-- Lyapunov trajectory stability controls global forward solutions uniformly on `[0, ∞)`. -/
theorem IsLyapunovStableTrajectoryIn.norm_lt_of_global {f : E → E} {S : Set E} {γ : ℝ → E}
    (h : IsLyapunovStableTrajectoryIn f S γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ → E, IsGlobalForwardODESol f univ (x 0) x → x 0 ∈ S → ‖x 0 - γ 0‖ < δ →
      ∀ t ≥ 0, ‖x t - γ t‖ < ε :=
  let ⟨δ, hδ, hstab⟩ := h.2.2 ε hε
  ⟨δ, hδ, fun x hx hxS h0 t ht ↦ hstab t ht x (hx.restrict_Icc ht) hxS h0 t ⟨ht, le_rfl⟩⟩

@[simp] theorem isLyapunovStableTrajectoryIn_const_iff {f : E → E} {S : Set E} {x₀ : E} :
    IsLyapunovStableTrajectoryIn f S (fun _ ↦ x₀) ↔ IsLyapunovStableIn f S x₀ := by
  rw [isLyapunovStableTrajectoryIn_iff, isLyapunovStableIn_iff, isGlobalForwardODESol_const_iff]
  simp

/-- Subset monotonicity for `ODE.IsLyapunovStableTrajectoryIn`. -/
theorem IsLyapunovStableTrajectoryIn.mono_set {f : E → E} {S₁ S₂ : Set E} {γ : ℝ → E}
    (hsub : S₁ ⊆ S₂) (hγ₀ : γ 0 ∈ S₁) (h : IsLyapunovStableTrajectoryIn f S₂ γ) :
    IsLyapunovStableTrajectoryIn f S₁ γ :=
  ⟨h.1, hγ₀, fun ε hε ↦ let ⟨δ, hδ, hstab⟩ := h.2.2 ε hε
    ⟨δ, hδ, fun T hT x hx hxS₁ h0 ↦ hstab T hT x hx (hsub hxS₁) h0⟩⟩

/-- Contrapositive subset monotonicity for `ODE.IsLyapunovStableTrajectoryIn`. -/
theorem not_isLyapunovStableTrajectoryIn_of_subset {f : E → E} {S₁ S₂ : Set E} {γ : ℝ → E}
    (hsub : S₁ ⊆ S₂) (hγ₀ : γ 0 ∈ S₁) (h : ¬ IsLyapunovStableTrajectoryIn f S₁ γ) :
    ¬ IsLyapunovStableTrajectoryIn f S₂ γ := fun h₂ ↦ h (h₂.mono_set hsub hγ₀)

/-- A global forward trajectory `γ : ℝ → E` in `Ω` is **orbitally stable in `S` inside `Ω`** for
`f` if `γ 0 ∈ S` and trajectories starting in `S` near `γ 0` stay within `ε` of `{γ s | s ≥ 0}`. -/
def IsOrbitallyStableIn (f : E → E) (S Ω : Set E) (γ : ℝ → E) : Prop :=
  IsGlobalForwardODESol f Ω (γ 0) γ ∧ γ 0 ∈ S ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol f Ω (x 0) T x → x 0 ∈ S → ‖x 0 - γ 0‖ < δ →
    ∀ t ∈ Icc 0 T, ∃ s ≥ 0, ‖x t - γ s‖ < ε

/-- Defining equality for `ODE.IsOrbitallyStableIn`. -/
theorem isOrbitallyStableIn_def (f : E → E) (S Ω : Set E) (γ : ℝ → E) :
    IsOrbitallyStableIn f S Ω γ = (IsGlobalForwardODESol f Ω (γ 0) γ ∧ γ 0 ∈ S ∧
      ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f Ω (x 0) T x →
        x 0 ∈ S → ‖x 0 - γ 0‖ < δ → ∀ t ∈ Icc 0 T, ∃ s ≥ 0, ‖x t - γ s‖ < ε) := rfl

@[grind =] theorem isOrbitallyStableIn_iff {f : E → E} {S Ω : Set E} {γ : ℝ → E} :
    IsOrbitallyStableIn f S Ω γ ↔ IsGlobalForwardODESol f Ω (γ 0) γ ∧ γ 0 ∈ S ∧
      ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol f Ω (x 0) T x →
        x 0 ∈ S → ‖x 0 - γ 0‖ < δ → ∀ t ∈ Icc 0 T, ∃ s ≥ 0, ‖x t - γ s‖ < ε := Iff.rfl

/-- Synchronized-time Lyapunov trajectory stability in `S` implies orbital stability in `S` inside
`Set.univ`. -/
theorem IsLyapunovStableTrajectoryIn.isOrbitallyStableIn {f : E → E} {S : Set E} {γ : ℝ → E}
    (h : IsLyapunovStableTrajectoryIn f S γ) : IsOrbitallyStableIn f S univ γ :=
  ⟨h.1, h.2.1, fun ε hε ↦ let ⟨δ, hδ, hstab⟩ := h.2.2 ε hε
    ⟨δ, hδ, fun T hT x hx hxS h0 t ht ↦ ⟨t, ht.1, hstab T hT x hx hxS h0 t ht⟩⟩⟩

/-- Subset monotonicity for `ODE.IsOrbitallyStableIn`. -/
theorem IsOrbitallyStableIn.mono_set {f : E → E} {S₁ S₂ Ω : Set E} {γ : ℝ → E}
    (hsub : S₁ ⊆ S₂) (hγ₀ : γ 0 ∈ S₁) (h : IsOrbitallyStableIn f S₂ Ω γ) :
    IsOrbitallyStableIn f S₁ Ω γ :=
  ⟨h.1, hγ₀, fun ε hε ↦ let ⟨δ, hδ, hstab⟩ := h.2.2 ε hε
    ⟨δ, hδ, fun T hT x hx hxS₁ h0 ↦ hstab T hT x hx (hsub hxS₁) h0⟩⟩

@[simp] theorem isOrbitallyStableIn_univ_const_iff {f : E → E} {S : Set E} {x₀ : E} :
    IsOrbitallyStableIn f S univ (fun _ ↦ x₀) ↔ IsLyapunovStableIn f S x₀ := by
  rw [isOrbitallyStableIn_iff, isLyapunovStableIn_iff, isGlobalForwardODESol_const_iff]
  refine ⟨fun ⟨⟨_, hf₀⟩, hxS, h⟩ ↦ ⟨hf₀, hxS, fun ε hε ↦ ?_⟩,
    fun ⟨hf₀, hxS, h⟩ ↦ ⟨⟨mem_univ x₀, hf₀⟩, hxS, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hstab⟩ := h ε hε
    exact ⟨δ, hδ, fun T hT x hx hxS₀ h0 t ht ↦ let ⟨_, _, hlt⟩ := hstab T hT x hx hxS₀ h0 t ht; hlt⟩
  · obtain ⟨δ, hδ, hstab⟩ := h ε hε
    exact ⟨δ, hδ, fun T hT x hx hxS₀ h0 t ht ↦ ⟨0, le_rfl, hstab T hT x hx hxS₀ h0 t ht⟩⟩

end ConstrainedStability

section EmbeddingTransfer

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any injective continuous linear map `ι : F →L[ℝ] E` out of a finite-dimensional real normed
space admits a positive lower norm bound `c * ‖y‖ ≤ ‖ι y‖` (in zero and positive dimensions). -/
theorem exists_pos_norm_le_of_injective [FiniteDimensional ℝ F] {ι : F →L[ℝ] E}
    (hinj : Injective ι) : ∃ c > (0 : ℝ), ∀ y : F, c * ‖y‖ ≤ ‖ι y‖ := by
  by_cases hF : Nontrivial F
  · obtain ⟨v, hv⟩ := exists_ne (0 : F)
    have hne : (sphere (0 : F) 1).Nonempty := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    obtain ⟨u, hu_mem, hu_min⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn hne
      (continuous_norm.comp ι.continuous).continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
    refine ⟨‖ι u‖, norm_pos_iff.mpr fun h ↦ hu_ne (hinj (by rwa [map_zero])), fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    · have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hle : ‖ι u‖ ≤ ‖ι (‖y‖⁻¹ • y)‖ := hu_min (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_norm.ne'])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm.le)] at hle
      exact (le_inv_mul_iff₀' hy_norm).mp hle
  · rw [not_nontrivial_iff_subsingleton] at hF
    exact ⟨1, zero_lt_one, fun y ↦ by rw [Subsingleton.elim y 0]; simp⟩

private lemma hasDerivWithinAt_of_clm_lower_bound {ι : F →L[ℝ] E} {c : ℝ}
    (hc : 0 < c) (hbound : ∀ y : F, c * ‖y‖ ≤ ‖ι y‖) {γ : ℝ → F} {d : F} {J : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt (fun s ↦ ι (γ s)) (ι d) J t) : HasDerivWithinAt γ d J t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  intro ε hε
  filter_upwards [hd (mul_pos hc hε)] with s hs
  have h1 : c * ‖γ s - γ t - (s - t) • d‖ ≤ ‖ι (γ s) - ι (γ t) - (s - t) • ι d‖ := by
    simpa only [map_sub, map_smul] using hbound (γ s - γ t - (s - t) • d)
  exact le_of_mul_le_mul_left (by linarith) hc

/-- **Trajectory stability pullback along a lower-bounded continuous linear map**: if
`ι : F →L[ℝ] E` satisfies `c * ‖y‖ ≤ ‖ι y‖` (`c > 0`), intertwines `f (ι y) = ι (g y)`, and maps `M`
into `S`, then trajectory stability of `ι ∘ γ` in `S` pulls back to `γ` in `M` when `γ 0 ∈ M`. -/
theorem isLyapunovStableTrajectoryIn_of_embedding {g : F → F} {f : E → E} {M : Set F} {S : Set E}
    {γ : ℝ → F} {ι : F →L[ℝ] E} (hc : ∃ c > (0 : ℝ), ∀ y : F, c * ‖y‖ ≤ ‖ι y‖)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hγ₀ : γ 0 ∈ M)
    (hstab : IsLyapunovStableTrajectoryIn f S (fun t ↦ ι (γ t))) :
    IsLyapunovStableTrajectoryIn g M γ := by
  obtain ⟨c, hc_pos, hbound⟩ := hc
  have hγ_sol : IsGlobalForwardODESol g univ (γ 0) γ := by
    rw [isGlobalForwardODESol_iff]
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hd := hstab.1.hasDerivWithinAt ht; rw [hinter (γ t)] at hd
    exact hasDerivWithinAt_of_clm_lower_bound hc_pos hbound hd
  refine ⟨hγ_sol, hγ₀, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 (c * ε) (mul_pos hc_pos hε)
  have hnorm_pos : 0 < ‖ι‖ + 1 := by positivity
  refine ⟨δ / (‖ι‖ + 1), div_pos hδ hnorm_pos, fun T hT y hy hyM hy0 t ht ↦ ?_⟩
  have hx : IsLocalForwardODESol f univ (ι (y 0)) T (fun s ↦ ι (y s)) := by
    rw [isLocalForwardODESol_iff]
    exact ⟨hy.nonneg, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, hinter (y s)] using
        ι.hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩
  have hx0_lt : ‖ι (y 0) - ι (γ 0)‖ < δ := by
    calc ‖ι (y 0) - ι (γ 0)‖ = ‖ι (y 0 - γ 0)‖ := by rw [← map_sub]
      _ ≤ (‖ι‖ + 1) * ‖y 0 - γ 0‖ :=
          (ι.le_opNorm _).trans (by nlinarith [norm_nonneg (y 0 - γ 0)])
      _ < (‖ι‖ + 1) * (δ / (‖ι‖ + 1)) := by gcongr
      _ = δ := mul_div_cancel₀ δ hnorm_pos.ne'
  have hxt_lt := hδ_stab T hT (fun s ↦ ι (y s)) hx (hmaps ⟨y 0, hyM, rfl⟩) hx0_lt t ht
  have hle : c * ‖y t - γ t‖ ≤ ‖ι (y t) - ι (γ t)‖ := by
    simpa only [map_sub] using hbound (y t - γ t)
  exact lt_of_mul_lt_mul_left (hle.trans_lt hxt_lt) hc_pos.le

/-- **Contrapositive trajectory instability transfer** along a lower-bounded continuous linear
map. -/
theorem not_isLyapunovStableTrajectoryIn_of_embedding {g : F → F} {f : E → E} {M : Set F}
    {S : Set E} {γ : ℝ → F} {ι : F →L[ℝ] E} (hc : ∃ c > (0 : ℝ), ∀ y : F, c * ‖y‖ ≤ ‖ι y‖)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hγ₀ : γ 0 ∈ M)
    (h : ¬ IsLyapunovStableTrajectoryIn g M γ) :
    ¬ IsLyapunovStableTrajectoryIn f S (fun t ↦ ι (γ t)) :=
  fun hstab ↦ h (isLyapunovStableTrajectoryIn_of_embedding hc hinter hmaps hγ₀ hstab)

/-- Finite-dimensional injective specialization of
`ODE.isLyapunovStableTrajectoryIn_of_embedding`. -/
theorem isLyapunovStableTrajectoryIn_of_injective [FiniteDimensional ℝ F] {g : F → F} {f : E → E}
    {M : Set F} {S : Set E} {γ : ℝ → F} {ι : F →L[ℝ] E} (hinj : Injective ι)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hγ₀ : γ 0 ∈ M)
    (hstab : IsLyapunovStableTrajectoryIn f S (fun t ↦ ι (γ t))) :
    IsLyapunovStableTrajectoryIn g M γ :=
  isLyapunovStableTrajectoryIn_of_embedding (exists_pos_norm_le_of_injective hinj) hinter hmaps
    hγ₀ hstab

/-- Finite-dimensional injective specialization of
`ODE.not_isLyapunovStableTrajectoryIn_of_embedding`. -/
theorem not_isLyapunovStableTrajectoryIn_of_injective [FiniteDimensional ℝ F] {g : F → F}
    {f : E → E} {M : Set F} {S : Set E} {γ : ℝ → F} {ι : F →L[ℝ] E} (hinj : Injective ι)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hγ₀ : γ 0 ∈ M)
    (h : ¬ IsLyapunovStableTrajectoryIn g M γ) :
    ¬ IsLyapunovStableTrajectoryIn f S (fun t ↦ ι (γ t)) :=
  not_isLyapunovStableTrajectoryIn_of_embedding (exists_pos_norm_le_of_injective hinj) hinter hmaps
    hγ₀ h

/-- **Equilibrium stability pullback along a lower-bounded continuous linear map**. -/
theorem isLyapunovStableIn_of_embedding {g : F → F} {f : E → E} {M : Set F} {S : Set E}
    {y₀ : F} {ι : F →L[ℝ] E} (hc : ∃ c > (0 : ℝ), ∀ y : F, c * ‖y‖ ≤ ‖ι y‖)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hy₀ : y₀ ∈ M)
    (hstab : IsLyapunovStableIn f S (ι y₀)) : IsLyapunovStableIn g M y₀ := by
  rw [← isLyapunovStableTrajectoryIn_const_iff] at hstab ⊢
  exact isLyapunovStableTrajectoryIn_of_embedding hc hinter hmaps hy₀ hstab

/-- **Contrapositive equilibrium instability transfer** along a lower-bounded continuous linear
map. -/
theorem not_isLyapunovStableIn_of_embedding {g : F → F} {f : E → E} {M : Set F} {S : Set E}
    {y₀ : F} {ι : F →L[ℝ] E} (hc : ∃ c > (0 : ℝ), ∀ y : F, c * ‖y‖ ≤ ‖ι y‖)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hy₀ : y₀ ∈ M)
    (h : ¬ IsLyapunovStableIn g M y₀) : ¬ IsLyapunovStableIn f S (ι y₀) :=
  fun hstab ↦ h (isLyapunovStableIn_of_embedding hc hinter hmaps hy₀ hstab)

/-- Finite-dimensional injective specialization of `ODE.isLyapunovStableIn_of_embedding`. -/
theorem isLyapunovStableIn_of_injective [FiniteDimensional ℝ F] {g : F → F} {f : E → E}
    {M : Set F} {S : Set E} {y₀ : F} {ι : F →L[ℝ] E} (hinj : Injective ι)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hy₀ : y₀ ∈ M)
    (hstab : IsLyapunovStableIn f S (ι y₀)) : IsLyapunovStableIn g M y₀ :=
  isLyapunovStableIn_of_embedding (exists_pos_norm_le_of_injective hinj) hinter hmaps hy₀ hstab

/-- Finite-dimensional injective specialization of `ODE.not_isLyapunovStableIn_of_embedding`. -/
theorem not_isLyapunovStableIn_of_injective [FiniteDimensional ℝ F] {g : F → F} {f : E → E}
    {M : Set F} {S : Set E} {y₀ : F} {ι : F →L[ℝ] E} (hinj : Injective ι)
    (hinter : ∀ y : F, f (ι y) = ι (g y)) (hmaps : ι '' M ⊆ S) (hy₀ : y₀ ∈ M)
    (h : ¬ IsLyapunovStableIn g M y₀) : ¬ IsLyapunovStableIn f S (ι y₀) :=
  not_isLyapunovStableIn_of_embedding (exists_pos_norm_le_of_injective hinj) hinter hmaps hy₀ h

end EmbeddingTransfer

/-! ## 2. Direct Lyapunov Stability Theorem -/

section DirectLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Direct Lyapunov Stability Theorem (normed-space form)**: if `r₀ > 0`, `f x₀ = 0`, `V` is
continuous at `x₀` with `V x₀ = 0`, `V` admits a positive lower bound on every sphere of radius
`ε ∈ (0, r₀)` around `x₀`, and `V` has Fréchet derivative `V' y` with `V' y (f y) ≤ 0` on
`ball x₀ r₀`, then `x₀` is Lyapunov stable for `f`. -/
theorem isLyapunovStable_of_lyapunov_hasFDerivAt {f : E → E} {x₀ : E} {r₀ : ℝ} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hr₀ : 0 < r₀) (hf₀ : f x₀ = 0) (hV₀ : V x₀ = 0)
    (hV_cont : ContinuousAt V x₀)
    (hsphere : ∀ ε ∈ Ioo 0 r₀, ∃ m > 0, ∀ y : E, ‖y - x₀‖ = ε → m ≤ V y)
    (hdiss : ∀ y ∈ ball x₀ r₀, HasFDerivAt V (V' y) y ∧ V' y (f y) ≤ 0) :
    IsLyapunovStable f x₀ := by
  rw [isLyapunovStable_iff]
  refine ⟨hf₀, fun ε hε ↦ ?_⟩
  let ε₁ : ℝ := min ε (r₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε (half_pos hr₀)
  have hε₁_lt : ε₁ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  obtain ⟨m, hm, hV_sphere⟩ := hsphere ε₁ ⟨hε₁_pos, hε₁_lt⟩
  obtain ⟨δ₀, hδ₀, hV_small⟩ := Metric.continuousAt_iff.mp hV_cont m hm
  refine ⟨min δ₀ ε₁, lt_min hδ₀ hε₁_pos, fun T hT x hx hinit t ht ↦ ?_⟩
  suffices hlt : ‖x t - x₀‖ < ε₁ from hlt.trans_le (min_le_left _ _)
  by_contra hnot
  have hg_cont : ContinuousOn (fun s ↦ ‖x s - x₀‖ - ε₁) (Icc 0 t) :=
    (((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm).sub
      continuousOn_const
  obtain ⟨tstar, htstar, hnorm_eq, hnorm_lt⟩ := exists_first_nonneg_on_Icc ht.1 hg_cont
    (sub_neg.mpr (hinit.trans_le (min_le_right _ _))) (sub_nonneg.mpr (not_lt.mp hnot))
  have hx_ball : ∀ s ∈ Icc 0 tstar, x s ∈ ball x₀ r₀ := fun s hs ↦ by
    rw [mem_ball_iff_norm]
    exact hs.2.lt_or_eq.elim (fun hslt ↦ (sub_neg.mp (hnorm_lt s ⟨hs.1, hslt⟩)).trans hε₁_lt)
      fun hseq ↦ (hseq ▸ sub_eq_zero.mp hnorm_eq).trans_lt hε₁_lt
  have hx_tstar : IsLocalForwardODESol f univ (x 0) tstar x :=
    hx.restrict_Icc htstar.1.le (htstar.2.trans ht.2)
  have hVx_cont : ContinuousOn (V ∘ x) (Icc 0 tstar) := fun s hs ↦
    (hdiss (x s) (hx_ball s hs)).1.continuousAt.comp_continuousWithinAt
      (hx_tstar.continuousOn s hs)
  have hVx_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
    (V' := fun s ↦ V' (x s) (f (x s))) (lam := 0) hVx_cont
    (fun s hs ↦ (hdiss (x s) (hx_ball s (Ico_subset_Icc_self hs))).1.comp_hasDerivWithinAt s
      (hx_tstar.hasDerivWithinAt_Ici hs))
    (fun s hs ↦ by simpa using (hdiss (x s) (hx_ball s (Ico_subset_Icc_self hs))).2)
    ⟨htstar.1.le, le_rfl⟩
  simp only [Function.comp_apply, zero_mul, neg_zero, Real.exp_zero, mul_one] at hVx_le
  have hVdist := hV_small (by rw [dist_eq_norm]; exact hinit.trans_le (min_le_left _ _))
  rw [Real.dist_eq, hV₀, sub_zero] at hVdist
  linarith [(le_abs_self (V (x 0))).trans_lt hVdist, hV_sphere (x tstar) (sub_eq_zero.mp hnorm_eq)]

/-- Subspace-constrained specialization of `ODE.isLyapunovStable_of_lyapunov_hasFDerivAt`. -/
theorem isLyapunovStableIn_of_lyapunov_hasFDerivAt {f : E → E} {S : Set E} {x₀ : E} {r₀ : ℝ}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hr₀ : 0 < r₀) (hf₀ : f x₀ = 0) (hx₀ : x₀ ∈ S)
    (hV₀ : V x₀ = 0) (hV_cont : ContinuousAt V x₀)
    (hsphere : ∀ ε ∈ Ioo 0 r₀, ∃ m > 0, ∀ y : E, ‖y - x₀‖ = ε → m ≤ V y)
    (hdiss : ∀ y ∈ ball x₀ r₀, HasFDerivAt V (V' y) y ∧ V' y (f y) ≤ 0) :
    IsLyapunovStableIn f S x₀ :=
  (isLyapunovStableIn_univ_iff.mpr
    (isLyapunovStable_of_lyapunov_hasFDerivAt hr₀ hf₀ hV₀ hV_cont hsphere hdiss)).mono_set
    (subset_univ S) hx₀

/-- **Direct Lyapunov Stability Theorem on proper spaces**: when `[ProperSpace E]`, continuity of
`V` and strict positivity `0 < V y` for `y ∈ closedBall x₀ r₀ \ {x₀}` yield uniform spherical lower
bounds via compactness of `Metric.sphere x₀ ε`. -/
theorem isLyapunovStable_of_proper_lyapunov_hasFDerivAt [ProperSpace E] {f : E → E} {x₀ : E}
    {r₀ : ℝ} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hr₀ : 0 < r₀) (hf₀ : f x₀ = 0) (hV₀ : V x₀ = 0)
    (hV_cont : ContinuousOn V (closedBall x₀ r₀))
    (hV_pos : ∀ y ∈ closedBall x₀ r₀, y ≠ x₀ → 0 < V y)
    (hdiss : ∀ y ∈ ball x₀ r₀, HasFDerivAt V (V' y) y ∧ V' y (f y) ≤ 0) :
    IsLyapunovStable f x₀ := by
  refine isLyapunovStable_of_lyapunov_hasFDerivAt hr₀ hf₀ hV₀
    (hV_cont.continuousAt (closedBall_mem_nhds _ hr₀)) (fun ε hε ↦ ?_) hdiss
  rcases (sphere x₀ ε).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, fun y hy ↦ False.elim (by
      have hmem : y ∈ sphere x₀ ε := mem_sphere_iff_norm.mpr hy; rwa [hemp] at hmem)⟩
  · have hsub : sphere x₀ ε ⊆ closedBall x₀ r₀ :=
      sphere_subset_closedBall.trans (closedBall_subset_closedBall hε.2.le)
    obtain ⟨ystar, hystar_mem, hystar_min⟩ :=
      (isCompact_sphere x₀ ε).exists_isMinOn hne (hV_cont.mono hsub)
    have hystar_ne : ystar ≠ x₀ := fun h ↦ by
      have h0 := mem_sphere_iff_norm.mp hystar_mem
      rw [h, sub_self, norm_zero] at h0; linarith [hε.1]
    exact ⟨V ystar, hV_pos ystar (hsub hystar_mem) hystar_ne,
      fun y hy ↦ hystar_min (mem_sphere_iff_norm.mpr hy)⟩

/-- Subspace-constrained proper-space Direct Lyapunov Stability Theorem. -/
theorem isLyapunovStableIn_of_proper_lyapunov_hasFDerivAt [ProperSpace E] {f : E → E} {S : Set E}
    {x₀ : E} {r₀ : ℝ} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hr₀ : 0 < r₀) (hf₀ : f x₀ = 0)
    (hx₀ : x₀ ∈ S) (hV₀ : V x₀ = 0) (hV_cont : ContinuousOn V (closedBall x₀ r₀))
    (hV_pos : ∀ y ∈ closedBall x₀ r₀, y ≠ x₀ → 0 < V y)
    (hdiss : ∀ y ∈ ball x₀ r₀, HasFDerivAt V (V' y) y ∧ V' y (f y) ≤ 0) :
    IsLyapunovStableIn f S x₀ :=
  (isLyapunovStableIn_univ_iff.mpr
    (isLyapunovStable_of_proper_lyapunov_hasFDerivAt hr₀ hf₀ hV₀ hV_cont hV_pos hdiss)).mono_set
    (subset_univ S) hx₀

end DirectLyapunov

/-! ## 3. Non-Isochronous Periodic Trajectory Instability and Closure Approximation -/

section PeriodicAndClosureInstability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Synchronized-time instability of non-isochronous periodic trajectories**: if `γ` is
`T₀`-periodic (`T₀ > 0`) with `γ (T₀ / 2) ≠ γ 0` and admits arbitrarily close `T`-periodic global
forward perturbations in `S` with `T > 0`, `T ≠ T₀`, and `|T - T₀| < δ`, then `γ` is not Lyapunov
trajectory-stable in `S`. -/
theorem not_isLyapunovStableTrajectoryIn_of_period_ne {f : E → E} {S : Set E} {γ : ℝ → E} {T₀ : ℝ}
    (hT₀ : 0 < T₀) (hper₀ : Periodic γ T₀) (hne : γ (T₀ / 2) ≠ γ 0)
    (hpert : ∀ δ > 0, ∃ T > 0, T ≠ T₀ ∧ |T - T₀| < δ ∧ ∃ x : ℝ → E,
      IsGlobalForwardODESol f univ (x 0) x ∧ Periodic x T ∧ x 0 ∈ S ∧ ‖x 0 - γ 0‖ < δ) :
    ¬ IsLyapunovStableTrajectoryIn f S γ := by
  intro hstab
  let d : ℝ := ‖γ (T₀ / 2) - γ 0‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
  obtain ⟨η₀, hη₀, hγ_near⟩ := Metric.continuousAt_iff.mp
    (hstab.1.continuousOn.continuousAt (Ici_mem_nhds (half_pos hT₀))) (d / 3) (by positivity)
  let η : ℝ := min η₀ (T₀ / 4)
  have hη_pos : 0 < η := lt_min hη₀ (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁_stab⟩ := hstab.norm_lt_of_global (show 0 < d / 3 by positivity)
  let δ : ℝ := min (min δ₁ (d / 3)) η
  obtain ⟨T, hT_pos, hT_ne, hT_diff, x, hx_sol, hx_per, hx_mem, hx0_lt⟩ :=
    hpert δ (lt_min (lt_min hδ₁ (by positivity)) hη_pos)
  have hx_all : ∀ t ≥ 0, ‖x t - γ t‖ < d / 3 :=
    hδ₁_stab x hx_sol hx_mem (hx0_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  let Δ : ℝ := |T - T₀|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hT_ne)
  have hΔ_lt_η : Δ < η := hT_diff.trans_le (min_le_right _ _)
  let n : ℕ := ⌊(T₀ / 2) / Δ⌋₊
  have hn_le : (n : ℝ) * Δ ≤ T₀ / 2 :=
    (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg (half_pos hT₀).le hΔ_pos.le))
  have hn_gt : T₀ / 2 < ((n : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one _)
  have hxnT_eq : x ((n : ℝ) * T) = x 0 := by simpa using hx_per.nat_mul n 0
  have hγnT_zero : ‖γ ((n : ℝ) * T) - γ 0‖ < 2 * d / 3 := by
    have h1 : ‖x ((n : ℝ) * T) - γ ((n : ℝ) * T)‖ < d / 3 := hx_all _ (by positivity)
    have h2 : ‖x 0 - γ 0‖ < d / 3 := hx0_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [norm_sub_rev (x _) (γ _), hxnT_eq] at h1
    linarith [norm_sub_triangle (γ ((n : ℝ) * T)) (x 0) (γ 0)]
  have hγnT_half : ‖γ ((n : ℝ) * T) - γ (T₀ / 2)‖ < d / 3 := by
    have hη_le : η ≤ η₀ := min_le_left _ _
    rcases lt_or_gt_of_ne hT_ne with hlt | hgt
    · have hΔ_eq : Δ = T₀ - T := by dsimp [Δ]; rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      let s : ℝ := T₀ - (n : ℝ) * Δ
      have hs_eq : (n : ℝ) * T = s + (((n : ℤ) - 1) : ℤ) * T₀ := by
        push_cast; dsimp [s]; rw [hΔ_eq]; ring
      rw [hs_eq, hper₀.int_mul ((n : ℤ) - 1) s, ← dist_eq_norm]
      exact hγ_near (by rw [Real.dist_eq, abs_lt]; dsimp [s]; constructor <;> linarith)
    · have hΔ_eq : Δ = T - T₀ := abs_of_pos (sub_pos.mpr hgt)
      let s : ℝ := (n : ℝ) * Δ
      have hs_eq : (n : ℝ) * T = s + (n : ℝ) * T₀ := by dsimp [s]; rw [hΔ_eq]; ring
      rw [hs_eq, hper₀.nat_mul n s, ← dist_eq_norm]
      exact hγ_near (by rw [Real.dist_eq, abs_lt]; dsimp [s]; constructor <;> linarith)
  have htri : d ≤ ‖γ (T₀ / 2) - γ ((n : ℝ) * T)‖ + ‖γ ((n : ℝ) * T) - γ 0‖ :=
    norm_sub_triangle (γ (T₀ / 2)) (γ ((n : ℝ) * T)) (γ 0)
  rw [norm_sub_rev (γ (T₀ / 2)) (γ ((n : ℝ) * T))] at htri; linarith

/-- **Trajectory instability via closure approximation on proper spaces**: if `f` is locally
Lipschitz on `univ` and for every `δ > 0` there exist `y₀ ∈ closure S` within `δ` of `γ 0` and a
local forward solution `y` on `[0, T]` starting at `y₀` reaching `2 * ε₀ ≤ ‖y T - γ T‖` (`ε₀ > 0`),
then `γ` is not Lyapunov trajectory-stable in `S`. -/
theorem not_isLyapunovStableTrajectoryIn_of_closure_approx [ProperSpace E] {f : E → E} {S : Set E}
    {γ : ℝ → E} {ε₀ : ℝ} (hf : LocallyLipschitzOn univ f) (hε₀ : 0 < ε₀)
    (happrox : ∀ δ > 0, ∃ y₀ ∈ closure S, ‖y₀ - γ 0‖ < δ ∧ ∃ T ≥ 0, ∃ y : ℝ → E,
      IsLocalForwardODESol f univ y₀ T y ∧ 2 * ε₀ ≤ ‖y T - γ T‖) :
    ¬ IsLyapunovStableTrajectoryIn f S γ := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 ε₀ hε₀
  obtain ⟨y₀, hy₀_cl, hy₀_close, T, hT, y, hy_sol, hy_far⟩ := happrox (δ / 2) (half_pos hδ)
  obtain ⟨My, hMy⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn hy_sol.continuousOn)).bddAbove
  obtain ⟨Mγ, hMγ⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_norm.comp_continuousOn (hstab.1.continuousOn.mono Icc_subset_Ici_self))).bddAbove
  let M : ℝ := max (max My Mγ) 0
  let R : ℝ := M + ε₀ + 1
  let B : Set E := closedBall 0 R
  have hy_mem_B : ∀ t ∈ Icc 0 T, y t ∈ B := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖y t‖ ≤ My := hMy ⟨t, ht, rfl⟩
    have h2 : My ≤ M := (le_max_left My Mγ).trans (le_max_left _ _)
    dsimp [R]; linarith
  have hγ_ball_B : ∀ t ∈ Icc 0 T, ∀ w : E, ‖w - γ t‖ < ε₀ → w ∈ B := fun t ht w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖γ t‖ ≤ Mγ := hMγ ⟨t, ht, rfl⟩
    have h2 : Mγ ≤ M := (le_max_right My Mγ).trans (le_max_left _ _)
    dsimp [R]; linarith [norm_le_norm_sub_add w (γ t)]
  obtain ⟨K, hK⟩ :=
    (hf.mono (subset_univ B)).exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  have hexp_pos : 0 < Real.exp ((K : ℝ) * T) + 1 := by positivity
  let η : ℝ := min (δ / 2) (ε₀ / (Real.exp ((K : ℝ) * T) + 1))
  obtain ⟨z₀, hz₀_S, hz₀_dist⟩ :=
    Metric.mem_closure_iff.mp hy₀_cl η (lt_min (half_pos hδ) (div_pos hε₀ hexp_pos))
  have hz₀_y₀ : ‖z₀ - y₀‖ < η := by rw [← dist_eq_norm, dist_comm]; exact hz₀_dist
  have hz₀_γ₀ : ‖z₀ - γ 0‖ < δ := by
    have hη_δ : η ≤ δ / 2 := min_le_left _ _
    linarith [norm_sub_triangle z₀ y₀ (γ 0)]
  have hex_z : ∃ z : ℝ → E, IsLocalForwardODESol f univ z₀ T z := by
    rcases exists_globalForwardODESol_or_compact_exit isOpen_univ hf (mem_univ z₀) with
      ⟨z, hz, _⟩ | ⟨T_max, _, z, _, hz, _, hexit⟩
    · exact ⟨z, hz.restrict_Icc hT⟩
    · rcases lt_or_ge T T_max with hlt | hge
      · exact ⟨z, hz.restrict_Icc hT hlt⟩
      · obtain ⟨t₀, ht₀, hout⟩ := hexit B (isCompact_closedBall 0 R) (subset_univ B)
        have hz_t₀ : IsLocalForwardODESol f univ z₀ t₀ z := hz.restrict_Icc ht₀.1 ht₀.2
        have hlt_ε₀ : ‖z t₀ - γ t₀‖ < ε₀ := hδ_stab t₀ ht₀.1 z
          (by rwa [hz_t₀.apply_zero]) (by rwa [hz_t₀.apply_zero])
          (by rwa [hz_t₀.apply_zero]) t₀ ⟨ht₀.1, le_rfl⟩
        exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩
          (hγ_ball_B t₀ ⟨ht₀.1, ht₀.2.le.trans hge⟩ (z t₀) hlt_ε₀))
  obtain ⟨z, hz_sol⟩ := hex_z
  have hz_γ : ∀ t ∈ Icc 0 T, ‖z t - γ t‖ < ε₀ := fun t ht ↦
    hδ_stab T hT z (by rwa [hz_sol.apply_zero]) (by rwa [hz_sol.apply_zero])
      (by rwa [hz_sol.apply_zero]) t ht
  have hgron : dist (z T) (y T) ≤ η * Real.exp ((K : ℝ) * (T - 0)) :=
    dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ f) (s := fun _ ↦ B) (K := K)
      (fun _ _ ↦ hK) hz_sol.continuousOn (fun _ ht ↦ hz_sol.hasDerivWithinAt_Ici ht)
      (fun t ht ↦ hγ_ball_B t (Ico_subset_Icc_self ht) (z t) (hz_γ t (Ico_subset_Icc_self ht)))
      hy_sol.continuousOn (fun _ ht ↦ hy_sol.hasDerivWithinAt_Ici ht)
      (fun t ht ↦ hy_mem_B t (Ico_subset_Icc_self ht))
      (by rw [dist_eq_norm, hz_sol.apply_zero, hy_sol.apply_zero]; exact hz₀_y₀.le) T ⟨hT, le_rfl⟩
  have hzy_lt : ‖y T - z T‖ < ε₀ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    calc dist (z T) (y T) ≤ η * Real.exp ((K : ℝ) * (T - 0)) := hgron
      _ ≤ (ε₀ / (Real.exp ((K : ℝ) * T) + 1)) * Real.exp ((K : ℝ) * T) := by
          rw [sub_zero]; gcongr; exact min_le_right _ _
      _ < (ε₀ / (Real.exp ((K : ℝ) * T) + 1)) * (Real.exp ((K : ℝ) * T) + 1) := by
          gcongr; linarith
      _ = ε₀ := div_mul_cancel₀ ε₀ hexp_pos.ne'
  linarith [norm_sub_triangle (y T) (z T) (γ T), hz_γ T ⟨hT, le_rfl⟩]

end PeriodicAndClosureInstability

/-! ## 4. Chetaev's Instability Theorem -/

section ChetaevGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma chetaev_linear_growth_on_closedBall {f : E → E} {Ω : Set E} {x₀ y₀ : E}
    {r₀ U η₁ : ℝ} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {x : ℝ → E}
    (hx : IsLocalForwardODESol f Ω y₀ U x) (hx_ball : ∀ s ∈ Icc 0 U, x s ∈ closedBall x₀ r₀)
    (hV_cont : ContinuousOn V (closedBall x₀ r₀))
    (hV_deriv : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y)
    (hVy₀ : 0 < V y₀) (hη₁ : 0 < η₁)
    (hm₁ : ∀ y ∈ closedBall x₀ r₀, V y₀ / 2 ≤ V y → η₁ ≤ V' y (f y)) :
    V y₀ + η₁ * U ≤ V (x U) := by
  have hVx_cont : ContinuousOn (V ∘ x) (Icc 0 U) := hV_cont.comp hx.continuousOn hx_ball
  have hgt_half : ∀ s ∈ Icc 0 U, V y₀ / 2 < V (x s) := fun s hs ↦ by
    by_contra hnot
    have hg_cont : ContinuousOn (fun r ↦ V y₀ / 2 - V (x r)) (Icc 0 s) :=
      continuousOn_const.sub (hVx_cont.mono (Icc_subset_Icc_right hs.2))
    obtain ⟨tstar, htstar, hV_eq, hV_lt⟩ := exists_first_nonneg_on_Icc hs.1 hg_cont
      (by rw [hx.apply_zero]; linarith) (sub_nonneg.mpr (not_lt.mp hnot))
    have hx_ts : IsLocalForwardODESol f Ω y₀ tstar x :=
      hx.restrict_Icc htstar.1.le (htstar.2.trans hs.2)
    have hpos_on : ∀ r ∈ Ico 0 tstar, V y₀ / 2 < V (x r) := fun r hr ↦ sub_neg.mp (hV_lt r hr)
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ -V (x r))
      (V' := fun r ↦ -(V' (x r) (f (x r)))) (lam := 0)
      (hVx_cont.mono (Icc_subset_Icc_right (htstar.2.trans hs.2))).neg
      (fun r hr ↦ ((hV_deriv (x r) (hx_ball r ⟨hr.1, hr.2.le.trans (htstar.2.trans hs.2)⟩)
        ((half_pos hVy₀).trans (hpos_on r hr))).comp_hasDerivWithinAt r
          (hx_ts.hasDerivWithinAt_Ici hr)).neg)
      (fun r hr ↦ by
        have hm := hm₁ (x r) (hx_ball r ⟨hr.1, hr.2.le.trans (htstar.2.trans hs.2)⟩)
          (hpos_on r hr).le
        simp only [zero_mul, neg_zero]; linarith)
      ⟨htstar.1.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, hx.apply_zero] at hle
    linarith [sub_eq_zero.mp hV_eq]
  have hlin := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ -(V (x r) - η₁ * r))
    (V' := fun r ↦ -(V' (x r) (f (x r)) - η₁)) (lam := 0)
    (hVx_cont.sub ((continuous_const.mul continuous_id).continuousOn)).neg
    (fun r hr ↦ (((hV_deriv (x r) (hx_ball r (Ico_subset_Icc_self hr))
      ((half_pos hVy₀).trans (hgt_half r (Ico_subset_Icc_self hr)))).comp_hasDerivWithinAt r
        (hx.hasDerivWithinAt_Ici hr)).sub
        (((hasDerivAt_id r).const_mul η₁).congr_deriv (mul_one η₁) |>.hasDerivWithinAt)).neg)
    (fun r hr ↦ by
      have hm := hm₁ (x r) (hx_ball r (Ico_subset_Icc_self hr))
        (hgt_half r (Ico_subset_Icc_self hr)).le
      simp only [zero_mul, neg_zero]; linarith)
    ⟨hx.nonneg, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, sub_zero, hx.apply_zero] at hlin
  linarith

end ChetaevGrowth

section Chetaev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Uniform positive drift on compact superlevel sets**: on a proper real normed space, if `f`,
`V`, and `V'` are continuous on `closedBall x₀ r₀` and `0 < V' y (f y)` whenever `0 < V y`, then
every superlevel `{y ∈ closedBall x₀ r₀ | c ≤ V y}` (`c > 0`) carries a uniform positive lower
bound `η ≤ V' y (f y)`. -/
theorem exists_pos_margin_of_continuousOn {f : E → E} {x₀ : E} {r₀ : ℝ} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hf_cont : ContinuousOn f (closedBall x₀ r₀))
    (hV_cont : ContinuousOn V (closedBall x₀ r₀)) (hV'_cont : ContinuousOn V' (closedBall x₀ r₀))
    (hpos : ∀ y ∈ closedBall x₀ r₀, 0 < V y → 0 < V' y (f y)) {c : ℝ} (hc : 0 < c) :
    ∃ η > 0, ∀ y ∈ closedBall x₀ r₀, c ≤ V y → η ≤ V' y (f y) := by
  let Kc : Set E := {y ∈ closedBall x₀ r₀ | c ≤ V y}
  have hKc_compact : IsCompact Kc := (isCompact_closedBall x₀ r₀).of_isClosed_subset
    (hV_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) fun _ hy ↦ hy.1
  rcases Kc.eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, fun y hy hcy ↦ False.elim (by
      have hmem : y ∈ Kc := ⟨hy, hcy⟩; rwa [hemp] at hmem)⟩
  · obtain ⟨ystar, hystar_mem, hystar_min⟩ :=
      hKc_compact.exists_isMinOn hne ((hV'_cont.clm_apply hf_cont).mono fun _ hy ↦ hy.1)
    exact ⟨V' ystar (f ystar), hpos ystar hystar_mem.1 (hc.trans_le hystar_mem.2),
      fun y hy hcy ↦ hystar_min ⟨hy, hcy⟩⟩

/-- **Chetaev Ball-Exit Theorem (uniform superlevel-margin form)**: every `y₀ ∈ ball x₀ r₀` with
`0 < V y₀` exits `ball x₀ r₀` at some finite time `T > 0` with `‖x T - x₀‖ = r₀` and
`V y₀ ≤ V (x T)`. -/
theorem exists_ball_exit_of_chetaev_margin {f : E → E} {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hΩ : IsOpen Ω) (hball_sub : closedBall x₀ r₀ ⊆ Ω)
    (hf : LocallyLipschitzOn Ω f) (hV_cont : ContinuousOn V (closedBall x₀ r₀))
    (hV_deriv : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y)
    (hmargin : ∀ c > 0, ∃ η > 0, ∀ y ∈ closedBall x₀ r₀, c ≤ V y → η ≤ V' y (f y))
    (hy₀_ball : y₀ ∈ ball x₀ r₀) (hVy₀ : 0 < V y₀) :
    ∃ T > 0, ∃ x : ℝ → E, IsLocalForwardODESol f Ω y₀ T x ∧
      (∀ t ∈ Ico 0 T, x t ∈ ball x₀ r₀) ∧ ‖x T - x₀‖ = r₀ ∧ V y₀ ≤ V (x T) := by
  obtain ⟨η₁, hη₁, hm₁⟩ := hmargin (V y₀ / 2) (half_pos hVy₀)
  have hK : IsCompact (closedBall x₀ r₀) := isCompact_closedBall x₀ r₀
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hV_cont).bddAbove
  have hex_reach : ∃ t₁ ≥ 0, ∃ x : ℝ → E, IsLocalForwardODESol f Ω y₀ t₁ x ∧ r₀ ≤ ‖x t₁ - x₀‖ := by
    rcases exists_globalForwardODESol_or_compact_exit hΩ hf
      (hball_sub (ball_subset_closedBall hy₀_ball)) with ⟨x, hx, _⟩ | ⟨T_max, _, x, _, hx, _, hexit⟩
    · by_contra hstay
      push Not at hstay
      let t₁ : ℝ := max 0 ((M - V y₀ + 1) / η₁)
      have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
      have hx_cb : ∀ s ∈ Icc 0 t₁, x s ∈ closedBall x₀ r₀ := fun s hs ↦
        mem_closedBall_iff_norm.mpr (hstay s hs.1 x (hx.restrict_Icc hs.1)).le
      have hgrowth := chetaev_linear_growth_on_closedBall (hx.restrict_Icc ht₁_nn) hx_cb
        hV_cont hV_deriv hVy₀ hη₁ hm₁
      have hVt₁_le : V (x t₁) ≤ M := hM ⟨x t₁, hx_cb t₁ ⟨ht₁_nn, le_rfl⟩, rfl⟩
      have hmul : M - V y₀ + 1 ≤ η₁ * t₁ := by
        have := mul_le_mul_of_nonneg_left (le_max_right 0 ((M - V y₀ + 1) / η₁)) hη₁.le
        rwa [mul_div_cancel₀ _ hη₁.ne'] at this
      linarith
    · obtain ⟨t₁, ht₁, hout⟩ := hexit (closedBall x₀ r₀) hK hball_sub
      have hnot_cb : x t₁ ∉ closedBall x₀ r₀ := hout t₁ ⟨le_rfl, ht₁.2⟩
      rw [mem_closedBall_iff_norm, not_le] at hnot_cb
      exact ⟨t₁, ht₁.1, x, hx.restrict_Icc ht₁.1 ht₁.2, hnot_cb.le⟩
  obtain ⟨t₁, ht₁_nn, x, hx, hnorm_ge⟩ := hex_reach
  have hg_cont : ContinuousOn (fun s ↦ ‖x s - x₀‖ - r₀) (Icc 0 t₁) :=
    ((hx.continuousOn.sub continuousOn_const).norm).sub continuousOn_const
  obtain ⟨T, hT_mem, hT_eq, hT_lt⟩ := exists_first_nonneg_on_Icc ht₁_nn hg_cont
    (by rw [hx.apply_zero]; exact sub_neg.mpr (mem_ball_iff_norm.mp hy₀_ball))
    (sub_nonneg.mpr hnorm_ge)
  have hx_T : IsLocalForwardODESol f Ω y₀ T x := hx.restrict_Icc hT_mem.1.le hT_mem.2
  have hx_in_ball : ∀ t ∈ Ico 0 T, x t ∈ ball x₀ r₀ := fun t ht ↦
    mem_ball_iff_norm.mpr (sub_neg.mp (hT_lt t ht))
  have hx_T_norm : ‖x T - x₀‖ = r₀ := sub_eq_zero.mp hT_eq
  have hx_cb : ∀ s ∈ Icc 0 T, x s ∈ closedBall x₀ r₀ := fun s hs ↦
    hs.2.lt_or_eq.elim (fun hslt ↦ ball_subset_closedBall (hx_in_ball s ⟨hs.1, hslt⟩))
      fun hseq ↦ hseq ▸ mem_closedBall_iff_norm.mpr hx_T_norm.le
  have hgrowth := chetaev_linear_growth_on_closedBall hx_T hx_cb hV_cont hV_deriv hVy₀ hη₁ hm₁
  exact ⟨T, hT_mem.1, x, hx_T, hx_in_ball, hx_T_norm, by linarith [mul_pos hη₁ hT_mem.1]⟩

/-- **Chetaev Ball-Exit Theorem (continuous-`V'` form)**: on a proper real normed space, if `f` is
locally Lipschitz on open `Ω ⊇ closedBall x₀ r₀`, `V` and `V'` are continuous on
`closedBall x₀ r₀`, and `HasFDerivAt V (V' y) y ∧ 0 < V' y (f y)` whenever `0 < V y`, then every
`y₀ ∈ ball x₀ r₀` with `0 < V y₀` exits `ball x₀ r₀` at `T > 0` with `V y₀ ≤ V (x T)`. -/
theorem exists_ball_exit_of_chetaev {f : E → E} {Ω : Set E} {x₀ y₀ : E} {r₀ : ℝ}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hΩ : IsOpen Ω) (hball_sub : closedBall x₀ r₀ ⊆ Ω)
    (hf : LocallyLipschitzOn Ω f) (hV_cont : ContinuousOn V (closedBall x₀ r₀))
    (hV'_cont : ContinuousOn V' (closedBall x₀ r₀))
    (hchetaev : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y ∧ 0 < V' y (f y))
    (hy₀_ball : y₀ ∈ ball x₀ r₀) (hVy₀ : 0 < V y₀) :
    ∃ T > 0, ∃ x : ℝ → E, IsLocalForwardODESol f Ω y₀ T x ∧
      (∀ t ∈ Ico 0 T, x t ∈ ball x₀ r₀) ∧ ‖x T - x₀‖ = r₀ ∧ V y₀ ≤ V (x T) :=
  exists_ball_exit_of_chetaev_margin hΩ hball_sub hf hV_cont
    (fun y hy hVy ↦ (hchetaev y hy hVy).1)
    (fun _ hc ↦ exists_pos_margin_of_continuousOn (hf.continuousOn.mono hball_sub) hV_cont
      hV'_cont (fun y hy hVy ↦ (hchetaev y hy hVy).2) hc)
    hy₀_ball hVy₀

/-- **Chetaev Subspace-Constrained Instability Theorem (uniform-margin form)**. -/
theorem not_isLyapunovStableIn_of_chetaev_margin {f : E → E} {S Ω : Set E} {x₀ : E} {r₀ : ℝ}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀)
    (hball_sub : closedBall x₀ r₀ ⊆ Ω) (hf : LocallyLipschitzOn Ω f)
    (hV_cont : ContinuousOn V (closedBall x₀ r₀))
    (hV_deriv : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y)
    (hmargin : ∀ c > 0, ∃ η > 0, ∀ y ∈ closedBall x₀ r₀, c ≤ V y → η ≤ V' y (f y))
    (haccum : ∀ δ > 0, ∃ y₀ ∈ ball x₀ δ ∩ S, 0 < V y₀) :
    ¬ IsLyapunovStableIn f S x₀ := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 r₀ hr₀
  obtain ⟨y₀, ⟨hy₀_δ, hy₀_S⟩, hVy₀⟩ := haccum (min δ r₀) (lt_min hδ hr₀)
  obtain ⟨T, hT_pos, x, hx_sol, _, hxT_norm, _⟩ := exists_ball_exit_of_chetaev_margin hΩ hball_sub
    hf hV_cont hV_deriv hmargin (ball_subset_ball (min_le_right δ r₀) hy₀_δ) hVy₀
  have hx_univ : IsLocalForwardODESol f univ (x 0) T x := by
    rw [hx_sol.apply_zero]; exact hx_sol.mono_domain (subset_univ Ω)
  have hy₀_lt_δ : ‖x 0 - x₀‖ < δ := by
    rw [hx_sol.apply_zero]; exact (mem_ball_iff_norm.mp hy₀_δ).trans_le (min_le_left δ r₀)
  have hlt := hδ_stab T hT_pos.le x hx_univ (by rwa [hx_sol.apply_zero]) hy₀_lt_δ T
    ⟨hT_pos.le, le_rfl⟩
  linarith

/-- **Chetaev Subspace-Constrained Instability Theorem (continuous-`V'` form)**. -/
theorem not_isLyapunovStableIn_of_chetaev {f : E → E} {S Ω : Set E} {x₀ : E} {r₀ : ℝ}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀)
    (hball_sub : closedBall x₀ r₀ ⊆ Ω) (hf : LocallyLipschitzOn Ω f)
    (hV_cont : ContinuousOn V (closedBall x₀ r₀)) (hV'_cont : ContinuousOn V' (closedBall x₀ r₀))
    (hchetaev : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y ∧ 0 < V' y (f y))
    (haccum : ∀ δ > 0, ∃ y₀ ∈ ball x₀ δ ∩ S, 0 < V y₀) :
    ¬ IsLyapunovStableIn f S x₀ :=
  not_isLyapunovStableIn_of_chetaev_margin hΩ hr₀ hball_sub hf hV_cont
    (fun y hy hVy ↦ (hchetaev y hy hVy).1)
    (fun _ hc ↦ exists_pos_margin_of_continuousOn (hf.continuousOn.mono hball_sub) hV_cont
      hV'_cont (fun y hy hVy ↦ (hchetaev y hy hVy).2) hc)
    haccum

/-- **Chetaev Instability Theorem (uniform-margin form)**. -/
theorem not_isLyapunovStable_of_chetaev_margin {f : E → E} {Ω : Set E} {x₀ : E} {r₀ : ℝ}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀)
    (hball_sub : closedBall x₀ r₀ ⊆ Ω) (hf : LocallyLipschitzOn Ω f)
    (hV_cont : ContinuousOn V (closedBall x₀ r₀))
    (hV_deriv : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y)
    (hmargin : ∀ c > 0, ∃ η > 0, ∀ y ∈ closedBall x₀ r₀, c ≤ V y → η ≤ V' y (f y))
    (haccum : ∀ δ > 0, ∃ y₀ ∈ ball x₀ δ, 0 < V y₀) :
    ¬ IsLyapunovStable f x₀ := by
  rw [← isLyapunovStableIn_univ_iff]
  exact not_isLyapunovStableIn_of_chetaev_margin hΩ hr₀ hball_sub hf hV_cont hV_deriv hmargin
    fun δ hδ ↦ let ⟨y₀, hy₀, hV⟩ := haccum δ hδ; ⟨y₀, ⟨hy₀, mem_univ y₀⟩, hV⟩

/-- **Chetaev Instability Theorem (continuous-`V'` form)**. -/
theorem not_isLyapunovStable_of_chetaev {f : E → E} {Ω : Set E} {x₀ : E} {r₀ : ℝ}
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hΩ : IsOpen Ω) (hr₀ : 0 < r₀)
    (hball_sub : closedBall x₀ r₀ ⊆ Ω) (hf : LocallyLipschitzOn Ω f)
    (hV_cont : ContinuousOn V (closedBall x₀ r₀)) (hV'_cont : ContinuousOn V' (closedBall x₀ r₀))
    (hchetaev : ∀ y ∈ closedBall x₀ r₀, 0 < V y → HasFDerivAt V (V' y) y ∧ 0 < V' y (f y))
    (haccum : ∀ δ > 0, ∃ y₀ ∈ ball x₀ δ, 0 < V y₀) :
    ¬ IsLyapunovStable f x₀ := by
  rw [← isLyapunovStableIn_univ_iff]
  exact not_isLyapunovStableIn_of_chetaev hΩ hr₀ hball_sub hf hV_cont hV'_cont hchetaev
    fun δ hδ ↦ let ⟨y₀, hy₀, hV⟩ := haccum δ hδ; ⟨y₀, ⟨hy₀, mem_univ y₀⟩, hV⟩

end Chetaev

/-! ## 5. Zero-Linearization, Sharpness, and Non-Isochronous Periodic Witnesses -/

section Witnesses

private lemma locallyLipschitzOn_univ_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} (hf : ContDiff ℝ 1 f) : LocallyLipschitzOn univ f :=
  hf.locallyLipschitz.locallyLipschitzOn

private lemma hasFDerivAt_sq (y : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ x ^ 2) (ContinuousLinearMap.toSpanSingleton ℝ (2 * y)) y :=
  (((hasDerivAt_id' y).pow 2).congr_deriv (by ring)).hasFDerivAt

/-- **Nonlinear zero-linearization Chetaev subspace instability witness**: `f x = x ^ 2` on `ℝ` has
vanishing derivative at `0`, yet Chetaev's theorem with `V x = x` proves instability in `Ici 0`. -/
theorem not_isLyapunovStableIn_sq_Ici :
    HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 ∧
      ¬ IsLyapunovStableIn (fun x : ℝ ↦ x ^ 2) (Ici 0) 0 := by
  refine ⟨((hasDerivAt_id' (0 : ℝ)).pow 2).congr_deriv (by norm_num), ?_⟩
  refine not_isLyapunovStableIn_of_chetaev (Ω := univ) (r₀ := 1) (V := id)
    (V' := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) isOpen_univ zero_lt_one (subset_univ _)
    (locallyLipschitzOn_univ_of_contDiff (by fun_prop)) continuousOn_id continuousOn_const
    (fun y _ hy ↦ ⟨hasFDerivAt_id y, sq_pos_of_pos hy⟩) fun δ hδ ↦ ?_
  refine ⟨min (δ / 2) (1 / 2), ⟨?_, le_min (by positivity) (by norm_num)⟩,
    lt_min (half_pos hδ) (by norm_num)⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (le_min (by positivity) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

/-- **Nonlinear zero-linearization Chetaev instability witness on `ℝ`**: `f x = x ^ 2` is not
Lyapunov stable at `0`. -/
theorem not_isLyapunovStable_sq : ¬ IsLyapunovStable (fun x : ℝ ↦ x ^ 2) 0 :=
  not_isLyapunovStable_of_not_isLyapunovStableIn (le_rfl : (0 : ℝ) ∈ Ici 0)
    not_isLyapunovStableIn_sq_Ici.2

/-- **Nonlinear zero-linearization Lyapunov stability witness**: `f x = -x ^ 3` on `ℝ` has vanishing
derivative at `0`, and `V x = x ^ 2` proves Lyapunov stability at `0`. -/
theorem isLyapunovStable_neg_cube :
    HasDerivAt (fun x : ℝ ↦ -x ^ 3) 0 0 ∧ IsLyapunovStable (fun x : ℝ ↦ -x ^ 3) 0 := by
  refine ⟨(((hasDerivAt_id' (0 : ℝ)).pow 3).neg).congr_deriv (by norm_num), ?_⟩
  refine isLyapunovStable_of_proper_lyapunov_hasFDerivAt (r₀ := 1) (V := fun x ↦ x ^ 2)
    (V' := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x))
    zero_lt_one (by norm_num) (by norm_num) (Continuous.continuousOn (by fun_prop))
    (fun y _ hy ↦ sq_pos_of_ne_zero hy) fun y _ ↦ ⟨hasFDerivAt_sq y, ?_⟩
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [show -y ^ 3 * (2 * y) = -2 * (y ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg (y ^ 2)]

/-- **Accumulation-sharpness witness (`f x = -x`, `V x = -x ^ 2`)**: all smoothness and implicative
Chetaev hypotheses hold on `closedBall 0 1`, yet `{0 < V}` fails to accumulate at `0` and `0` is
Lyapunov stable. -/
theorem chetaev_sharpness_neg_id :
    IsLyapunovStable (fun x : ℝ ↦ -x) 0 ∧
      (∀ y ∈ closedBall (0 : ℝ) 1, 0 < -y ^ 2 →
        HasFDerivAt (fun x : ℝ ↦ -x ^ 2) (ContinuousLinearMap.toSpanSingleton ℝ (-2 * y)) y ∧
          0 < (ContinuousLinearMap.toSpanSingleton ℝ (-2 * y)) (-y)) ∧
      ¬ (∀ δ > 0, ∃ y₀ ∈ ball (0 : ℝ) δ, 0 < -y₀ ^ 2) := by
  refine ⟨?_, fun y _ hy ↦ False.elim (by nlinarith [sq_nonneg y]), fun h ↦ ?_⟩
  · refine isLyapunovStable_of_proper_lyapunov_hasFDerivAt (r₀ := 1) (V := fun x ↦ x ^ 2)
      (V' := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x))
      zero_lt_one (by norm_num) (by norm_num) (Continuous.continuousOn (by fun_prop))
      (fun y _ hy ↦ sq_pos_of_ne_zero hy) fun y _ ↦ ⟨hasFDerivAt_sq y, ?_⟩
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; nlinarith [sq_nonneg y]
  · obtain ⟨y₀, _, hy₀⟩ := h 1 zero_lt_one; nlinarith [sq_nonneg y₀]

/-- **Non-vacuous accumulation-sharpness witness (`f x = x * (x - 1)`, `V x = x - 3 / 2`)**: on
`closedBall 0 2`, `{0 < V} = (3 / 2, 2]` is nonempty with genuine exit from `ball 0 2` starting at
`7 / 4`, yet `0` is Lyapunov stable because `{0 < V}` does not accumulate at `0`. -/
theorem chetaev_sharpness_nonempty_superlevel :
    IsLyapunovStable (fun x : ℝ ↦ x * (x - 1)) 0 ∧
      (∃ T > 0, ∃ x : ℝ → ℝ, IsLocalForwardODESol (fun x ↦ x * (x - 1)) univ (7 / 4) T x ∧
        |x T| = 2) ∧
      ¬ (∀ δ > 0, ∃ y₀ ∈ ball (0 : ℝ) δ, 0 < y₀ - 3 / 2) := by
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · refine isLyapunovStable_of_proper_lyapunov_hasFDerivAt (r₀ := 1 / 2) (V := fun x ↦ x ^ 2)
      (V' := fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x))
      (by norm_num) (by norm_num) (by norm_num) (Continuous.continuousOn (by fun_prop))
      (fun y _ hy ↦ sq_pos_of_ne_zero hy) fun y hy ↦ ⟨hasFDerivAt_sq y, ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [show y * (y - 1) * (2 * y) = 2 * y ^ 2 * (y - 1) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [(abs_lt.mp hy).2])
  · obtain ⟨T, hT, x, hx, _, hxT, _⟩ := exists_ball_exit_of_chetaev (f := fun x : ℝ ↦ x * (x - 1))
      (Ω := univ) (x₀ := 0) (y₀ := 7 / 4) (r₀ := 2) (V := fun x ↦ x - 3 / 2)
      (V' := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) isOpen_univ (subset_univ _)
      (locallyLipschitzOn_univ_of_contDiff (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) continuousOn_const
      (fun y _ hy ↦ ⟨(hasFDerivAt_id y).sub_const (3 / 2), by
        simp only [ContinuousLinearMap.id_apply]; nlinarith⟩)
      (by rw [mem_ball_zero_iff]; norm_num) (by norm_num)
    exact ⟨T, hT, x, hx, by simpa [Real.norm_eq_abs] using hxT⟩
  · obtain ⟨y₀, hy₀, hpos⟩ := h 1 zero_lt_one
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy₀; linarith [(abs_lt.mp hy₀).2]

/-- Amplitude-dependent non-isochronous planar oscillator
`f(u, v) = (-(1 + u^2 + v^2) * v, (1 + u^2 + v^2) * u)`. -/
def nonIsochronousOscillator (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(1 + p.1 ^ 2 + p.2 ^ 2) * p.2, (1 + p.1 ^ 2 + p.2 ^ 2) * p.1)

/-- Defining equality for `ODE.nonIsochronousOscillator`. -/
theorem nonIsochronousOscillator_def (p : ℝ × ℝ) :
    nonIsochronousOscillator p =
      (-(1 + p.1 ^ 2 + p.2 ^ 2) * p.2, (1 + p.1 ^ 2 + p.2 ^ 2) * p.1) := rfl

@[simp, grind =] theorem nonIsochronousOscillator_apply (p : ℝ × ℝ) :
    nonIsochronousOscillator p =
      (-(1 + p.1 ^ 2 + p.2 ^ 2) * p.2, (1 + p.1 ^ 2 + p.2 ^ 2) * p.1) := rfl

/-- Circular periodic solution family `γ_r(t) = (r cos ((1 + r^2) t), r sin ((1 + r^2) t))` of
`ODE.nonIsochronousOscillator`. -/
noncomputable def nonIsochronousOrbit (r t : ℝ) : ℝ × ℝ :=
  (r * Real.cos ((1 + r ^ 2) * t), r * Real.sin ((1 + r ^ 2) * t))

/-- Defining equality for `ODE.nonIsochronousOrbit`. -/
theorem nonIsochronousOrbit_def (r t : ℝ) :
    nonIsochronousOrbit r t =
      (r * Real.cos ((1 + r ^ 2) * t), r * Real.sin ((1 + r ^ 2) * t)) := rfl

@[simp, grind =] theorem nonIsochronousOrbit_apply (r t : ℝ) :
    nonIsochronousOrbit r t =
      (r * Real.cos ((1 + r ^ 2) * t), r * Real.sin ((1 + r ^ 2) * t)) := rfl

private lemma isGlobalForwardODESol_nonIsochronousOrbit (r : ℝ) :
    IsGlobalForwardODESol nonIsochronousOscillator univ (r, 0) (nonIsochronousOrbit r) := by
  rw [isGlobalForwardODESol_iff]
  refine ⟨by simp, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  let ω : ℝ := 1 + r ^ 2
  have h1 : HasDerivAt (fun s ↦ r * Real.cos (ω * s)) (-(r * ω * Real.sin (ω * t))) t := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      (((hasDerivAt_id t).const_mul ω).cos.const_mul r)
  have h2 : HasDerivAt (fun s ↦ r * Real.sin (ω * s)) (r * ω * Real.cos (ω * t)) t := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      (((hasDerivAt_id t).const_mul ω).sin.const_mul r)
  have hsq : 1 + (r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2 = ω := by
    dsimp [ω]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  exact ((HasDerivAt.prodMk h1 h2).congr_deriv (by
    simp only [nonIsochronousOscillator_apply, nonIsochronousOrbit_apply]
    change (-(r * ω * Real.sin (ω * t)), r * ω * Real.cos (ω * t)) =
      (-(1 + (r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2) * (r * Real.sin (ω * t)),
       (1 + (r * Real.cos (ω * t)) ^ 2 + (r * Real.sin (ω * t)) ^ 2) * (r * Real.cos (ω * t)))
    rw [hsq]; ext <;> ring)).hasDerivWithinAt

private lemma periodic_nonIsochronousOrbit (r : ℝ) :
    Periodic (nonIsochronousOrbit r) (2 * Real.pi / (1 + r ^ 2)) := fun t ↦ by
  have hω : 1 + r ^ 2 ≠ 0 := by positivity
  have hmul : (1 + r ^ 2) * (t + 2 * Real.pi / (1 + r ^ 2)) =
      (1 + r ^ 2) * t + 2 * Real.pi := by field_simp [hω]
  simp only [nonIsochronousOrbit_apply, hmul, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **Active orbital stability witness**: the unit-circle periodic orbit `nonIsochronousOrbit 1` is
orbitally stable in `Set.univ` inside `Set.univ` for `ODE.nonIsochronousOscillator`. -/
theorem isOrbitallyStableIn_nonIsochronousOrbit :
    IsOrbitallyStableIn nonIsochronousOscillator univ univ (nonIsochronousOrbit 1) := by
  rw [isOrbitallyStableIn_iff]
  refine ⟨by simpa using isGlobalForwardODESol_nonIsochronousOrbit 1, mem_univ _, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (1 / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ_pos, fun T hT x hx _ hx0 t ht ↦ ?_⟩
  let E_fn : ℝ → ℝ := fun s ↦ (x s).1 ^ 2 + (x s).2 ^ 2
  have hE_cont : ContinuousOn E_fn (Icc 0 T) :=
    ((continuous_fst.comp_continuousOn hx.continuousOn).pow 2).add
      ((continuous_snd.comp_continuousOn hx.continuousOn).pow 2)
  have hE_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt E_fn 0 (Ici s) s := fun s hs ↦ by
    have hd := hx.hasDerivWithinAt_Ici hs
    have h1 : HasDerivWithinAt (fun u ↦ (x u).1) (nonIsochronousOscillator (x s)).1 (Ici s) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd
    have h2 : HasDerivWithinAt (fun u ↦ (x u).2) (nonIsochronousOscillator (x s)).2 (Ici s) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd
    have hd1 : HasDerivWithinAt (fun u ↦ (x u).1 ^ 2)
        (2 * (x s).1 * (nonIsochronousOscillator (x s)).1) (Ici s) s := by
      simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
    have hd2 : HasDerivWithinAt (fun u ↦ (x u).2 ^ 2)
        (2 * (x s).2 * (nonIsochronousOscillator (x s)).2) (Ici s) s := by
      simpa only [sq] using (h2.fun_mul h2).congr_deriv (by ring)
    exact (hd1.add hd2).congr_deriv (by simp [nonIsochronousOscillator_apply]; ring)
  have hE_eq : E_fn t = E_fn 0 := by
    have hle1 := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := E_fn) (V' := fun _ ↦ 0)
      (lam := 0) (hE_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hE_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) (fun _ _ ↦ by norm_num) ⟨ht.1, le_rfl⟩
    have hle2 := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -E_fn s)
      (V' := fun _ ↦ 0) (lam := 0) (hE_cont.mono (Icc_subset_Icc_right ht.2)).neg
      (fun s hs ↦ (hE_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).neg.congr_deriv neg_zero)
      (fun _ _ ↦ by norm_num) ⟨ht.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle1 hle2; linarith
  have h0_norm : max |(x 0).1 - 1| |(x 0).2| < δ := by
    simpa [nonIsochronousOrbit_apply, Prod.norm_def] using hx0
  have hu0_diff : |(x 0).1 - 1| < δ := (le_max_left _ _).trans_lt h0_norm
  have hv0_diff : |(x 0).2| < δ := (le_max_right _ _).trans_lt h0_norm
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hu0_pos : 1 / 2 < (x 0).1 := by linarith [(abs_lt.mp hu0_diff).1]
  let r : ℝ := Real.sqrt (E_fn 0)
  have hr_ge : 1 / 2 < r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by dsimp [E_fn]; nlinarith [sq_nonneg (x 0).2])
  have hr_pos : 0 < r := by linarith
  have hr_sq : r ^ 2 = E_fn t := by rw [hE_eq, Real.sq_sqrt (by dsimp [E_fn]; positivity)]
  have hr_diff : |r - 1| < ε := by
    have hsq_diff : |r ^ 2 - 1| < 3 * δ := by
      have hid : r ^ 2 - 1 = ((x 0).1 - 1) * ((x 0).1 + 1) + (x 0).2 ^ 2 := by
        rw [Real.sq_sqrt (by dsimp [E_fn]; positivity)]; dsimp [E_fn]; ring
      have hu_add : |(x 0).1 + 1| < 5 / 2 := by
        rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hu0_diff).1, (abs_lt.mp hu0_diff).2]
      have hv_sq : (x 0).2 ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ_pos])
      calc |r ^ 2 - 1| ≤ |((x 0).1 - 1) * ((x 0).1 + 1)| + |(x 0).2 ^ 2| := by
            rw [hid]; exact abs_add_le _ _
        _ = |(x 0).1 - 1| * |(x 0).1 + 1| + (x 0).2 ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (x 0).2)]
        _ < δ * (5 / 2) + δ ^ 2 := by nlinarith [abs_nonneg ((x 0).1 - 1)]
        _ ≤ 3 * δ := by nlinarith
    have hprod : |r - 1| * (3 / 2) ≤ |r ^ 2 - 1| := by
      calc |r - 1| * (3 / 2) ≤ |r - 1| * |r + 1| :=
            mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by linarith)]; linarith) (abs_nonneg _)
        _ = |r ^ 2 - 1| := by rw [← abs_mul]; congr 1; ring
    linarith [min_le_right (1 / 2) (ε / 3)]
  let z : ℂ := ⟨(x t).1 / r, (x t).2 / r⟩
  have hz_normSq : Complex.normSq z = 1 := by
    dsimp only [z, Complex.normSq_mk]
    have hEt : (x t).1 ^ 2 + (x t).2 ^ 2 = r ^ 2 := hr_sq.symm
    field_simp [hr_pos.ne']; linarith
  have hz_norm : ‖z‖ = 1 := by rw [Complex.norm_def, hz_normSq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_norm
  let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]; split_ifs with harg
    · exact harg
    · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  have hcos_θ : Real.cos θ = (x t).1 / r := by
    dsimp [θ]; split_ifs <;> [skip; rw [Real.cos_add_two_pi]] <;>
      simpa [z, hz_norm] using Complex.cos_arg hz_ne
  have hsin_θ : Real.sin θ = (x t).2 / r := by
    dsimp [θ]; split_ifs <;> [skip; rw [Real.sin_add_two_pi]] <;>
      simpa [z, hz_norm] using Complex.sin_arg z
  refine ⟨θ / 2, div_nonneg hθ_nn zero_le_two, ?_⟩
  have h2s : (1 + (1 : ℝ) ^ 2) * (θ / 2) = θ := by ring
  have hx1 : (x t).1 = r * Real.cos θ := by rw [hcos_θ]; field_simp [hr_pos.ne']
  have hx2 : (x t).2 = r * Real.sin θ := by rw [hsin_θ]; field_simp [hr_pos.ne']
  change max |(x t).1 - 1 * Real.cos ((1 + 1 ^ 2) * (θ / 2))|
    |(x t).2 - 1 * Real.sin ((1 + 1 ^ 2) * (θ / 2))| < ε
  rw [h2s, one_mul, one_mul, hx1, hx2,
    show r * Real.cos θ - Real.cos θ = (r - 1) * Real.cos θ by ring,
    show r * Real.sin θ - Real.sin θ = (r - 1) * Real.sin θ by ring, abs_mul, abs_mul]
  exact max_lt
    ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans_lt (by rwa [mul_one]))
    ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)).trans_lt (by rwa [mul_one]))

/-- **Active synchronized-time instability witness**: despite being orbitally stable
(`ODE.isOrbitallyStableIn_nonIsochronousOrbit`), `nonIsochronousOrbit 1` is NOT Lyapunov
trajectory-stable in `Set.univ` for `ODE.nonIsochronousOscillator`. -/
theorem not_isLyapunovStableTrajectoryIn_nonIsochronousOrbit :
    ¬ IsLyapunovStableTrajectoryIn nonIsochronousOscillator univ (nonIsochronousOrbit 1) := by
  have hper1 : Periodic (nonIsochronousOrbit 1) Real.pi := by
    have hp := periodic_nonIsochronousOrbit 1
    rwa [show 2 * Real.pi / (1 + (1 : ℝ) ^ 2) = Real.pi by ring] at hp
  have hhalf_ne : nonIsochronousOrbit 1 (Real.pi / 2) ≠ nonIsochronousOrbit 1 0 := fun h ↦ by
    have h1 := congrArg Prod.fst h
    simp only [nonIsochronousOrbit_apply, one_mul, mul_zero, Real.cos_zero] at h1
    rw [show (1 + (1 : ℝ) ^ 2) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi] at h1
    norm_num at h1
  refine not_isLyapunovStableTrajectoryIn_of_period_ne Real.pi_pos hper1 hhalf_ne fun δ hδ ↦ ?_
  let a : ℝ := min (δ / 2) (min 1 (δ / (4 * Real.pi)))
  have ha_pos : 0 < a := lt_min (half_pos hδ) (lt_min zero_lt_one (div_pos hδ (by positivity)))
  have ha_le_one : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let r : ℝ := 1 + a
  let T : ℝ := 2 * Real.pi / (1 + r ^ 2)
  have hT_pos : 0 < T := div_pos (by positivity) (by positivity)
  have hden_ge : 2 < 1 + r ^ 2 := by dsimp [r]; nlinarith
  have hT_lt_pi : T < Real.pi := by
    dsimp [T]; rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have hT_diff : |T - Real.pi| < δ := by
    rw [abs_of_neg (sub_neg.mpr hT_lt_pi), neg_sub]
    have hden_pos : 0 < 1 + r ^ 2 := by linarith
    have hr_sq_nn : 0 ≤ r ^ 2 - 1 := by dsimp [r]; nlinarith
    have hr_sq : r ^ 2 - 1 ≤ 3 * a := by dsimp [r]; nlinarith
    have ha_pi : a ≤ δ / (4 * Real.pi) := (min_le_right _ _).trans (min_le_right _ _)
    calc Real.pi - T = Real.pi * (r ^ 2 - 1) / (1 + r ^ 2) := by
            dsimp [T]; field_simp [hden_pos.ne']; ring
      _ ≤ Real.pi * (r ^ 2 - 1) / 2 :=
          div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le hr_sq_nn) zero_lt_two hden_ge.le
      _ ≤ Real.pi * (3 * a) / 2 := by gcongr
      _ ≤ Real.pi * (3 * (δ / (4 * Real.pi))) / 2 := by gcongr
      _ = (3 / 8) * δ := by field_simp [Real.pi_ne_zero]; ring
      _ < δ := by linarith
  refine ⟨T, hT_pos, hT_lt_pi.ne, hT_diff, nonIsochronousOrbit r,
    by simpa using isGlobalForwardODESol_nonIsochronousOrbit r,
    periodic_nonIsochronousOrbit r, mem_univ _, ?_⟩
  simp only [nonIsochronousOrbit_apply, mul_zero, Real.cos_zero, Real.sin_zero, mul_one]
  change max |r - 1| |0 - 0| < δ
  rw [sub_self, abs_zero, show r - 1 = a by dsimp [r]; ring, abs_of_pos ha_pos,
    max_eq_left ha_pos.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

end Witnesses

end ODE
