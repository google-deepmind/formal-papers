module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Discrete-Time Stability, Schur Linearization, Strict Subinvariance, and Cone Comparison

This module develops foundational stability and instability theory for discrete-time autonomous
dynamical systems $x_{n+1} = f(x_n)$ on topological, metric, and finite-dimensional real normed
spaces, together with nonnegative and irreducible matrix criteria:

1. **Discrete-time Lyapunov and asymptotic stability**: topological definitions
   `Dynamics.IsDiscreteLyapunovStableIn`, `Dynamics.IsDiscreteLyapunovStable`,
   `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`,
   `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, and
   `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`, accompanied by subset monotonicity,
   `T1Space` fixed-point necessity, homeomorphism conjugacy invariance, and `PseudoMetricSpace` /
   `SeminormedAddCommGroup` characterizations.
2. **Cushing–Zhou irreducible strict subinvariance spectral criterion**: if an irreducible real
   matrix `A` satisfies `A *ᵥ v ≤ γ • v` for a nonnegative vector `v` with strict inequality in at
   least one coordinate, then `Matrix.perronRoot A < γ`
   (`Matrix.perronRoot_lt_of_isIrreducible_mulVec_le_of_lt`), yielding `A.IsSchurStable` at `γ = 1`
   (`Matrix.isSchurStable_of_isIrreducible_mulVec_le_of_lt`).
3. **Nonlinear Schur linearization**: a fixed point `xstar` of `f : (ι → ℝ) → (ι → ℝ)` whose
   Fréchet derivative has a Schur-stable matrix `J` (in particular whenever
   `Matrix.perronRoot J < 1`) is locally exponentially contracting and locally asymptotically stable
   (`Dynamics.exists_norm_iterate_sub_le_of_isSchurStable`,
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable`,
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_perronRoot_lt_one`).
4. **Nonnegative matrix comparison and supercritical Perron cone instability**: linear Schur upper
   bounds on the nonnegative orthant imply global asymptotic stability on `{x | ∀ i, 0 ≤ x i}`
   (`Dynamics.isDiscreteGloballyAsymptoticallyStableIn_nonneg_of_le_mulVec`), whereas local lower
   domination on the nonnegative orthant by `θ • A` with `A` irreducible, `1 < Matrix.perronRoot A`,
   and `(Matrix.perronRoot A)⁻¹ < θ` forces Lyapunov instability at `0` both relative to the
   nonnegative orthant and unconditionally
   (`Dynamics.not_isDiscreteLyapunovStableIn_nonneg_of_inv_perronRoot_lt`,
   `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_tendsto_nhdsWithin`,
   `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt`).
5. **Nontrivial `Fin 2 → ℝ` witnesses**: explicit contracting and expanding maps on `Fin 2 → ℝ`
   witnessing non-vacuity and non-tautology of the discrete stability predicates.

## Main declarations

- `Dynamics.IsDiscreteLyapunovStableIn`, `Dynamics.IsDiscreteLyapunovStable`,
  `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`,
  `Dynamics.IsDiscreteLocallyAsymptoticallyStable`,
  `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`.
- `Dynamics.IsDiscreteLyapunovStableIn.isFixedPt`,
  `Dynamics.isDiscreteLyapunovStableIn_homeomorph_iff`,
  `Dynamics.isDiscreteLyapunovStableIn_iff_dist`, `Dynamics.isDiscreteLyapunovStableIn_iff_norm`.
- `Matrix.isSchurStable_of_perronRoot_lt_one`, `Matrix.isSchurStable_iff_perronRoot_lt_one`,
  `Matrix.perronRoot_lt_of_isIrreducible_mulVec_le_of_lt`,
  `Matrix.perronRoot_lt_one_of_isIrreducible_mulVec_le_of_lt`,
  `Matrix.isSchurStable_of_isIrreducible_mulVec_le_of_lt`.
- `Dynamics.exists_norm_iterate_sub_le_of_hasFDerivAt_of_isSchurStable`,
  `Dynamics.exists_norm_iterate_sub_le_of_isSchurStable`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable_toMatrix'`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_perronRoot_lt_one`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isIrreducible_mulVec_le_of_lt`.
- `Dynamics.iterate_nonneg_and_le_pow_mulVec`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_nonneg_of_le_mulVec`,
  `Dynamics.not_isDiscreteLyapunovStableIn_nonneg_of_inv_perronRoot_lt`,
  `Dynamics.not_isDiscreteLyapunovStable_of_inv_perronRoot_lt`,
  `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_tendsto_nhdsWithin`,
  `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt`.
- `Dynamics.exists_isDiscreteLocallyAsymptoticallyStable_finTwo`,
  `Dynamics.exists_not_isDiscreteLyapunovStable_finTwo`.

## References

* Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy, Yang Kuang, *Dynamics of an LPAA
  model for Tribolium Growth: Insights into Population Chaos*, arXiv:2411.14603 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

/-! ### 1. Discrete-time Lyapunov and asymptotic stability definitions and general API -/

namespace Dynamics

section TopologicalDefs

variable {X : Type*} [TopologicalSpace X]

/-- A point `xstar : X` is **discrete-time Lyapunov stable relative to `s : Set X`** under
`f : X → X` if for every neighborhood `U ∈ 𝓝 xstar` there exists a neighborhood `V ∈ 𝓝 xstar`
such that every initial state `x ∈ s` with `x ∈ V` has its entire forward orbit `f^[n] x`
contained in `U`. -/
def IsDiscreteLyapunovStableIn (f : X → X) (s : Set X) (xstar : X) : Prop :=
  ∀ U ∈ 𝓝 xstar, ∃ V ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ V → ∀ n : ℕ, f^[n] x ∈ U

/-- Definitional equality for `Dynamics.IsDiscreteLyapunovStableIn`. -/
theorem isDiscreteLyapunovStableIn_def (f : X → X) (s : Set X) (xstar : X) :
    IsDiscreteLyapunovStableIn f s xstar =
      (∀ U ∈ 𝓝 xstar, ∃ V ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ V → ∀ n : ℕ, f^[n] x ∈ U) := rfl

@[simp, grind =]
theorem isDiscreteLyapunovStableIn_iff {f : X → X} {s : Set X} {xstar : X} :
    IsDiscreteLyapunovStableIn f s xstar ↔
      ∀ U ∈ 𝓝 xstar, ∃ V ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ V → ∀ n : ℕ, f^[n] x ∈ U := Iff.rfl

/-- A point `xstar : X` is **discrete-time Lyapunov stable** under `f : X → X` if it is
discrete-time Lyapunov stable relative to `Set.univ`. -/
def IsDiscreteLyapunovStable (f : X → X) (xstar : X) : Prop :=
  IsDiscreteLyapunovStableIn f Set.univ xstar

/-- Definitional equality for `Dynamics.IsDiscreteLyapunovStable`. -/
theorem isDiscreteLyapunovStable_def (f : X → X) (xstar : X) :
    IsDiscreteLyapunovStable f xstar = IsDiscreteLyapunovStableIn f Set.univ xstar := rfl

/-- Equivalence between `IsDiscreteLyapunovStable f xstar` and
`IsDiscreteLyapunovStableIn f Set.univ xstar`. -/
theorem isDiscreteLyapunovStable_iff_in_univ {f : X → X} {xstar : X} :
    IsDiscreteLyapunovStable f xstar ↔ IsDiscreteLyapunovStableIn f Set.univ xstar := Iff.rfl

@[simp, grind =]
theorem isDiscreteLyapunovStable_iff {f : X → X} {xstar : X} :
    IsDiscreteLyapunovStable f xstar ↔
      ∀ U ∈ 𝓝 xstar, ∃ V ∈ 𝓝 xstar, ∀ x ∈ V, ∀ n : ℕ, f^[n] x ∈ U := by
  simp [isDiscreteLyapunovStable_def]

/-- A point `xstar : X` is **discrete-time locally asymptotically stable relative to `s : Set X`**
under `f : X → X` if it is Lyapunov stable relative to `s` and admits a neighborhood `W ∈ 𝓝 xstar`
such that `f^[n] x → xstar` as `n → ∞` for every `x ∈ s` with `x ∈ W`. -/
def IsDiscreteLocallyAsymptoticallyStableIn (f : X → X) (s : Set X) (xstar : X) : Prop :=
  IsDiscreteLyapunovStableIn f s xstar ∧
    ∃ W ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ W → Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar)

/-- Definitional equality for `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_def (f : X → X) (s : Set X) (xstar : X) :
    IsDiscreteLocallyAsymptoticallyStableIn f s xstar =
      (IsDiscreteLyapunovStableIn f s xstar ∧
        ∃ W ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ W → Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar)) := rfl

@[simp, grind =]
theorem isDiscreteLocallyAsymptoticallyStableIn_iff {f : X → X} {s : Set X} {xstar : X} :
    IsDiscreteLocallyAsymptoticallyStableIn f s xstar ↔
      (∀ U ∈ 𝓝 xstar, ∃ V ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ V → ∀ n : ℕ, f^[n] x ∈ U) ∧
        ∃ W ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ W → Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := by
  rw [isDiscreteLocallyAsymptoticallyStableIn_def, isDiscreteLyapunovStableIn_iff]

/-- A point `xstar : X` is **discrete-time locally asymptotically stable** under `f : X → X` if it
is locally asymptotically stable relative to `Set.univ`. -/
def IsDiscreteLocallyAsymptoticallyStable (f : X → X) (xstar : X) : Prop :=
  IsDiscreteLocallyAsymptoticallyStableIn f Set.univ xstar

/-- Definitional equality for `Dynamics.IsDiscreteLocallyAsymptoticallyStable`. -/
theorem isDiscreteLocallyAsymptoticallyStable_def (f : X → X) (xstar : X) :
    IsDiscreteLocallyAsymptoticallyStable f xstar =
      IsDiscreteLocallyAsymptoticallyStableIn f Set.univ xstar := rfl

/-- Equivalence between `IsDiscreteLocallyAsymptoticallyStable f xstar` and
`IsDiscreteLocallyAsymptoticallyStableIn f Set.univ xstar`. -/
theorem isDiscreteLocallyAsymptoticallyStable_iff_in_univ {f : X → X} {xstar : X} :
    IsDiscreteLocallyAsymptoticallyStable f xstar ↔
      IsDiscreteLocallyAsymptoticallyStableIn f Set.univ xstar := Iff.rfl

@[simp, grind =]
theorem isDiscreteLocallyAsymptoticallyStable_iff {f : X → X} {xstar : X} :
    IsDiscreteLocallyAsymptoticallyStable f xstar ↔
      (∀ U ∈ 𝓝 xstar, ∃ V ∈ 𝓝 xstar, ∀ x ∈ V, ∀ n : ℕ, f^[n] x ∈ U) ∧
        ∃ W ∈ 𝓝 xstar, ∀ x ∈ W, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := by
  simp [isDiscreteLocallyAsymptoticallyStable_def]

/-- Characterization of `IsDiscreteLocallyAsymptoticallyStable` via `IsDiscreteLyapunovStable` and
local attractivity. -/
theorem isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr {f : X → X} {xstar : X} :
    IsDiscreteLocallyAsymptoticallyStable f xstar ↔
      IsDiscreteLyapunovStable f xstar ∧
        ∃ W ∈ 𝓝 xstar, ∀ x ∈ W, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := by
  simp

/-- A point `xstar : X` is **discrete-time globally asymptotically stable in `s : Set X`** under
`f : X → X` if it is Lyapunov stable relative to `s` and `f^[n] x → xstar` as `n → ∞` for every
`x ∈ s`. -/
def IsDiscreteGloballyAsymptoticallyStableIn (f : X → X) (s : Set X) (xstar : X) : Prop :=
  IsDiscreteLyapunovStableIn f s xstar ∧
    ∀ x ∈ s, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar)

/-- Definitional equality for `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_def (f : X → X) (s : Set X) (xstar : X) :
    IsDiscreteGloballyAsymptoticallyStableIn f s xstar =
      (IsDiscreteLyapunovStableIn f s xstar ∧
        ∀ x ∈ s, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar)) := rfl

@[simp, grind =]
theorem isDiscreteGloballyAsymptoticallyStableIn_iff {f : X → X} {s : Set X} {xstar : X} :
    IsDiscreteGloballyAsymptoticallyStableIn f s xstar ↔
      (∀ U ∈ 𝓝 xstar, ∃ V ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ V → ∀ n : ℕ, f^[n] x ∈ U) ∧
        ∀ x ∈ s, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_def, isDiscreteLyapunovStableIn_iff]

/-- Extract relative Lyapunov stability from `IsDiscreteLocallyAsymptoticallyStableIn`. -/
theorem IsDiscreteLocallyAsymptoticallyStableIn.isDiscreteLyapunovStableIn
    {f : X → X} {s : Set X} {xstar : X}
    (h : IsDiscreteLocallyAsymptoticallyStableIn f s xstar) :
    IsDiscreteLyapunovStableIn f s xstar := h.1

/-- Extract the attracting neighborhood from `IsDiscreteLocallyAsymptoticallyStableIn`. -/
theorem IsDiscreteLocallyAsymptoticallyStableIn.exists_mem_nhds_tendsto
    {f : X → X} {s : Set X} {xstar : X}
    (h : IsDiscreteLocallyAsymptoticallyStableIn f s xstar) :
    ∃ W ∈ 𝓝 xstar, ∀ x ∈ s, x ∈ W → Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := h.2

/-- Extract Lyapunov stability from `IsDiscreteLocallyAsymptoticallyStable`. -/
theorem IsDiscreteLocallyAsymptoticallyStable.isDiscreteLyapunovStable
    {f : X → X} {xstar : X} (h : IsDiscreteLocallyAsymptoticallyStable f xstar) :
    IsDiscreteLyapunovStable f xstar := h.1

/-- Extract the attracting neighborhood from `IsDiscreteLocallyAsymptoticallyStable`. -/
theorem IsDiscreteLocallyAsymptoticallyStable.exists_mem_nhds_tendsto
    {f : X → X} {xstar : X} (h : IsDiscreteLocallyAsymptoticallyStable f xstar) :
    ∃ W ∈ 𝓝 xstar, ∀ x ∈ W, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := by
  obtain ⟨W, hW, hattr⟩ := h.2
  exact ⟨W, hW, fun x hxW ↦ hattr x (Set.mem_univ x) hxW⟩

/-- Extract relative Lyapunov stability from `IsDiscreteGloballyAsymptoticallyStableIn`. -/
theorem IsDiscreteGloballyAsymptoticallyStableIn.isDiscreteLyapunovStableIn
    {f : X → X} {s : Set X} {xstar : X}
    (h : IsDiscreteGloballyAsymptoticallyStableIn f s xstar) :
    IsDiscreteLyapunovStableIn f s xstar := h.1

/-- Extract orbit convergence from `IsDiscreteGloballyAsymptoticallyStableIn`. -/
theorem IsDiscreteGloballyAsymptoticallyStableIn.tendsto
    {f : X → X} {s : Set X} {xstar x : X}
    (h : IsDiscreteGloballyAsymptoticallyStableIn f s xstar) (hx : x ∈ s) :
    Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xstar) := h.2 x hx

/-- Global asymptotic stability in `s` implies local asymptotic stability in `s`. -/
theorem IsDiscreteGloballyAsymptoticallyStableIn.isDiscreteLocallyAsymptoticallyStableIn
    {f : X → X} {s : Set X} {xstar : X}
    (h : IsDiscreteGloballyAsymptoticallyStableIn f s xstar) :
    IsDiscreteLocallyAsymptoticallyStableIn f s xstar :=
  ⟨h.1, Set.univ, univ_mem, fun x hxs _ ↦ h.2 x hxs⟩

/-- Relative Lyapunov stability is antitone (downward-closed) in the constraint set `s`. -/
theorem IsDiscreteLyapunovStableIn.mono {f : X → X} {s₁ s₂ : Set X} {xstar : X}
    (h : IsDiscreteLyapunovStableIn f s₂ xstar) (hsub : s₁ ⊆ s₂) :
    IsDiscreteLyapunovStableIn f s₁ xstar := fun U hU ↦ by
  obtain ⟨V, hV, hUV⟩ := h U hU
  exact ⟨V, hV, fun x hx₁ hxV n ↦ hUV x (hsub hx₁) hxV n⟩

/-- Unconditional Lyapunov stability implies Lyapunov stability relative to any subset `s`. -/
theorem IsDiscreteLyapunovStable.isDiscreteLyapunovStableIn
    {f : X → X} {xstar : X} (h : IsDiscreteLyapunovStable f xstar) (s : Set X) :
    IsDiscreteLyapunovStableIn f s xstar :=
  h.mono (Set.subset_univ s)

/-- Relative local asymptotic stability is downward-closed in the constraint set `s`. -/
theorem IsDiscreteLocallyAsymptoticallyStableIn.mono {f : X → X} {s₁ s₂ : Set X} {xstar : X}
    (h : IsDiscreteLocallyAsymptoticallyStableIn f s₂ xstar) (hsub : s₁ ⊆ s₂) :
    IsDiscreteLocallyAsymptoticallyStableIn f s₁ xstar := by
  obtain ⟨hlyap, W, hW, hattr⟩ := h
  exact ⟨hlyap.mono hsub, W, hW, fun x hx₁ hxW ↦ hattr x (hsub hx₁) hxW⟩

/-- Unconditional local asymptotic stability implies local asymptotic stability relative to any
subset `s`. -/
theorem IsDiscreteLocallyAsymptoticallyStable.isDiscreteLocallyAsymptoticallyStableIn
    {f : X → X} {xstar : X} (h : IsDiscreteLocallyAsymptoticallyStable f xstar) (s : Set X) :
    IsDiscreteLocallyAsymptoticallyStableIn f s xstar :=
  IsDiscreteLocallyAsymptoticallyStableIn.mono h (Set.subset_univ s)

/-- Global asymptotic stability in `s` is downward-closed in the constraint set `s`. -/
theorem IsDiscreteGloballyAsymptoticallyStableIn.mono {f : X → X} {s₁ s₂ : Set X} {xstar : X}
    (h : IsDiscreteGloballyAsymptoticallyStableIn f s₂ xstar) (hsub : s₁ ⊆ s₂) :
    IsDiscreteGloballyAsymptoticallyStableIn f s₁ xstar :=
  ⟨h.1.mono hsub, fun x hx₁ ↦ h.2 x (hsub hx₁)⟩

/-- In a `T1Space`, any point `xstar ∈ s` that is discrete-time Lyapunov stable relative to `s`
must be a fixed point of `f`. -/
theorem IsDiscreteLyapunovStableIn.isFixedPt [T1Space X] {f : X → X} {s : Set X} {xstar : X}
    (h : IsDiscreteLyapunovStableIn f s xstar) (hx : xstar ∈ s) :
    Function.IsFixedPt f xstar := by
  by_contra hne
  have hcompl : ({f xstar}ᶜ : Set X) ∈ 𝓝 xstar :=
    isOpen_compl_singleton.mem_nhds (Ne.symm hne)
  obtain ⟨V, hV, hUV⟩ := h ({f xstar}ᶜ) hcompl
  have hmem := hUV xstar hx (mem_of_mem_nhds hV) 1
  exact hmem rfl

/-- In a `T1Space`, any discrete-time Lyapunov stable point `xstar` is a fixed point of `f`. -/
theorem IsDiscreteLyapunovStable.isFixedPt [T1Space X] {f : X → X} {xstar : X}
    (h : IsDiscreteLyapunovStable f xstar) :
    Function.IsFixedPt f xstar :=
  IsDiscreteLyapunovStableIn.isFixedPt h (Set.mem_univ xstar)

end TopologicalDefs

section Conjugacy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Topological conjugacy along a homeomorphism `e : X ≃ₜ Y` transports `IsDiscreteLyapunovStableIn`
from `(f, s, xstar)` to `(g, e '' s, e xstar)`. -/
theorem IsDiscreteLyapunovStableIn.map_homeomorph {f : X → X} {g : Y → Y} {s : Set X} {xstar : X}
    (h : IsDiscreteLyapunovStableIn f s xstar) (e : X ≃ₜ Y) (hconj : Function.Semiconj e f g) :
    IsDiscreteLyapunovStableIn g (e '' s) (e xstar) := by
  intro U hU
  have hpre : e ⁻¹' U ∈ 𝓝 xstar := e.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, hUV⟩ := h (e ⁻¹' U) hpre
  have hV' : e.symm ⁻¹' V ∈ 𝓝 (e xstar) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  refine ⟨e.symm ⁻¹' V, hV', ?_⟩
  rintro _ ⟨x, hxs, rfl⟩ hxV n
  have hxV' : x ∈ V := by simpa using hxV
  have hiter : e (f^[n] x) = g^[n] (e x) := (hconj.iterate_right n) x
  rw [← hiter]
  exact hUV x hxs hxV' n

private lemma semiconj_symm_of_homeomorph {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : Function.Semiconj e f g) : Function.Semiconj e.symm g f := fun y ↦ by
  have hy := hconj (e.symm y)
  rw [e.apply_symm_apply] at hy
  exact e.symm_apply_eq.mpr hy.symm

/-- Equivalence of `IsDiscreteLyapunovStableIn` across a topological conjugacy `e : X ≃ₜ Y`. -/
theorem isDiscreteLyapunovStableIn_homeomorph_iff {f : X → X} {g : Y → Y} {s : Set X} {xstar : X}
    (e : X ≃ₜ Y) (hconj : Function.Semiconj e f g) :
    IsDiscreteLyapunovStableIn g (e '' s) (e xstar) ↔ IsDiscreteLyapunovStableIn f s xstar := by
  refine ⟨fun hg ↦ ?_, fun hf ↦ hf.map_homeomorph e hconj⟩
  have hback := hg.map_homeomorph e.symm (semiconj_symm_of_homeomorph e hconj)
  simpa [Set.image_image] using hback

/-- Equivalence of `IsDiscreteLyapunovStable` across a topological conjugacy `e : X ≃ₜ Y`. -/
theorem isDiscreteLyapunovStable_homeomorph_iff {f : X → X} {g : Y → Y} {xstar : X}
    (e : X ≃ₜ Y) (hconj : Function.Semiconj e f g) :
    IsDiscreteLyapunovStable g (e xstar) ↔ IsDiscreteLyapunovStable f xstar := by
  rw [isDiscreteLyapunovStable_iff_in_univ, isDiscreteLyapunovStable_iff_in_univ,
    ← isDiscreteLyapunovStableIn_homeomorph_iff e hconj]
  simp [e.surjective.range_eq]

/-- Topological conjugacy along `e : X ≃ₜ Y` transports
`IsDiscreteLocallyAsymptoticallyStableIn`. -/
theorem IsDiscreteLocallyAsymptoticallyStableIn.map_homeomorph {f : X → X} {g : Y → Y}
    {s : Set X} {xstar : X} (h : IsDiscreteLocallyAsymptoticallyStableIn f s xstar)
    (e : X ≃ₜ Y) (hconj : Function.Semiconj e f g) :
    IsDiscreteLocallyAsymptoticallyStableIn g (e '' s) (e xstar) := by
  obtain ⟨hlyap, W, hW, hattr⟩ := h
  have hW' : e.symm ⁻¹' W ∈ 𝓝 (e xstar) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hW)
  refine ⟨hlyap.map_homeomorph e hconj, e.symm ⁻¹' W, hW', ?_⟩
  rintro _ ⟨x, hxs, rfl⟩ hxW
  have hxW' : x ∈ W := by simpa using hxW
  have hlim : Tendsto (fun n : ℕ ↦ e (f^[n] x)) atTop (𝓝 (e xstar)) :=
    (e.continuous.tendsto xstar).comp (hattr x hxs hxW')
  exact hlim.congr fun n ↦ (hconj.iterate_right n) x

/-- Equivalence of `IsDiscreteLocallyAsymptoticallyStableIn` across a topological conjugacy
`e : X ≃ₜ Y`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_homeomorph_iff {f : X → X} {g : Y → Y}
    {s : Set X} {xstar : X} (e : X ≃ₜ Y) (hconj : Function.Semiconj e f g) :
    IsDiscreteLocallyAsymptoticallyStableIn g (e '' s) (e xstar) ↔
      IsDiscreteLocallyAsymptoticallyStableIn f s xstar := by
  refine ⟨fun hg ↦ ?_, fun hf ↦ hf.map_homeomorph e hconj⟩
  have hback := hg.map_homeomorph e.symm (semiconj_symm_of_homeomorph e hconj)
  simpa [Set.image_image] using hback

/-- Equivalence of `IsDiscreteLocallyAsymptoticallyStable` across a topological conjugacy
`e : X ≃ₜ Y`. -/
theorem isDiscreteLocallyAsymptoticallyStable_homeomorph_iff {f : X → X} {g : Y → Y} {xstar : X}
    (e : X ≃ₜ Y) (hconj : Function.Semiconj e f g) :
    IsDiscreteLocallyAsymptoticallyStable g (e xstar) ↔
      IsDiscreteLocallyAsymptoticallyStable f xstar := by
  rw [isDiscreteLocallyAsymptoticallyStable_iff_in_univ,
    isDiscreteLocallyAsymptoticallyStable_iff_in_univ,
    ← isDiscreteLocallyAsymptoticallyStableIn_homeomorph_iff e hconj]
  simp [e.surjective.range_eq]

/-- Equivalence of `IsDiscreteGloballyAsymptoticallyStableIn` across a topological conjugacy
`e : X ≃ₜ Y`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_homeomorph_iff {f : X → X} {g : Y → Y}
    {s : Set X} {xstar : X} (e : X ≃ₜ Y) (hconj : Function.Semiconj e f g) :
    IsDiscreteGloballyAsymptoticallyStableIn g (e '' s) (e xstar) ↔
      IsDiscreteGloballyAsymptoticallyStableIn f s xstar := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_def, isDiscreteGloballyAsymptoticallyStableIn_def,
    isDiscreteLyapunovStableIn_homeomorph_iff e hconj]
  refine and_congr_right' ⟨fun hg x hxs ↦ ?_, fun hf ↦ ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ e.symm (g^[n] (e x))) atTop (𝓝 (e.symm (e xstar))) :=
      (e.symm.continuous.tendsto (e xstar)).comp (hg (e x) ⟨x, hxs, rfl⟩)
    rw [e.symm_apply_apply] at hlim
    exact hlim.congr fun n ↦ by rw [← (hconj.iterate_right n) x, e.symm_apply_apply]
  · rintro _ ⟨x, hxs, rfl⟩
    exact ((e.continuous.tendsto xstar).comp (hf x hxs)).congr fun n ↦ (hconj.iterate_right n) x

end Conjugacy

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric `ε`-`δ` characterization of `IsDiscreteLyapunovStableIn`. -/
theorem isDiscreteLyapunovStableIn_iff_dist {f : X → X} {s : Set X} {xstar : X} :
    IsDiscreteLyapunovStableIn f s xstar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, dist x xstar < δ → ∀ n : ℕ, dist (f^[n] x) xstar < ε := by
  rw [isDiscreteLyapunovStableIn_iff]
  constructor
  · intro h ε hε
    obtain ⟨V, hV, hUV⟩ := h (Metric.ball xstar ε) (Metric.ball_mem_nhds xstar hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨δ, hδ, fun x hxs hxδ n ↦ Metric.mem_ball.mp (hUV x hxs (hball hxδ) n)⟩
  · intro h U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hUV⟩ := h ε hε
    exact ⟨Metric.ball xstar δ, Metric.ball_mem_nhds xstar hδ,
      fun x hxs hxδ n ↦ hball (hUV x hxs hxδ n)⟩

/-- Metric `ε`-`δ` characterization of `IsDiscreteLyapunovStable`. -/
theorem isDiscreteLyapunovStable_iff_dist {f : X → X} {xstar : X} :
    IsDiscreteLyapunovStable f xstar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x xstar < δ → ∀ n : ℕ, dist (f^[n] x) xstar < ε := by
  rw [isDiscreteLyapunovStable_iff_in_univ, isDiscreteLyapunovStableIn_iff_dist]
  simp

/-- Metric characterization of `IsDiscreteLocallyAsymptoticallyStableIn`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_iff_dist {f : X → X} {s : Set X} {xstar : X} :
    IsDiscreteLocallyAsymptoticallyStableIn f s xstar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, dist x xstar < δ → ∀ n : ℕ, dist (f^[n] x) xstar < ε) ∧
        ∃ r > 0, ∀ x ∈ s, dist x xstar < r →
          Tendsto (fun n : ℕ ↦ dist (f^[n] x) xstar) atTop (𝓝 0) := by
  rw [isDiscreteLocallyAsymptoticallyStableIn_def, isDiscreteLyapunovStableIn_iff_dist]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨W, hW, hattr⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
    exact ⟨r, hr, fun x hxs hxr ↦ tendsto_iff_dist_tendsto_zero.mp (hattr x hxs (hball hxr))⟩
  · rintro ⟨r, hr, hattr⟩
    exact ⟨Metric.ball xstar r, Metric.ball_mem_nhds xstar hr,
      fun x hxs hxr ↦ tendsto_iff_dist_tendsto_zero.mpr (hattr x hxs hxr)⟩

/-- Metric characterization of `IsDiscreteLocallyAsymptoticallyStable`. -/
theorem isDiscreteLocallyAsymptoticallyStable_iff_dist {f : X → X} {xstar : X} :
    IsDiscreteLocallyAsymptoticallyStable f xstar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x xstar < δ → ∀ n : ℕ, dist (f^[n] x) xstar < ε) ∧
        ∃ r > 0, ∀ x : X, dist x xstar < r →
          Tendsto (fun n : ℕ ↦ dist (f^[n] x) xstar) atTop (𝓝 0) := by
  rw [isDiscreteLocallyAsymptoticallyStable_iff_in_univ,
    isDiscreteLocallyAsymptoticallyStableIn_iff_dist]
  simp

/-- Metric characterization of `IsDiscreteGloballyAsymptoticallyStableIn`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_iff_dist {f : X → X} {s : Set X} {xstar : X} :
    IsDiscreteGloballyAsymptoticallyStableIn f s xstar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, dist x xstar < δ → ∀ n : ℕ, dist (f^[n] x) xstar < ε) ∧
        ∀ x ∈ s, Tendsto (fun n : ℕ ↦ dist (f^[n] x) xstar) atTop (𝓝 0) := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_def, isDiscreteLyapunovStableIn_iff_dist]
  exact and_congr_right' (forall₂_congr fun _ _ ↦ tendsto_iff_dist_tendsto_zero)

end PseudoMetric

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm `ε`-`δ` characterization of `IsDiscreteLyapunovStableIn` in a seminormed group. -/
theorem isDiscreteLyapunovStableIn_iff_norm {f : E → E} {s : Set E} {xstar : E} :
    IsDiscreteLyapunovStableIn f s xstar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ < ε := by
  simp_rw [isDiscreteLyapunovStableIn_iff_dist, dist_eq_norm]

/-- Norm `ε`-`δ` characterization of `IsDiscreteLyapunovStable` in a seminormed group. -/
theorem isDiscreteLyapunovStable_iff_norm {f : E → E} {xstar : E} :
    IsDiscreteLyapunovStable f xstar ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : E, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ < ε := by
  simp_rw [isDiscreteLyapunovStable_iff_dist, dist_eq_norm]

/-- Norm characterization of `IsDiscreteLocallyAsymptoticallyStableIn` in a seminormed group. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_iff_norm {f : E → E} {s : Set E} {xstar : E} :
    IsDiscreteLocallyAsymptoticallyStableIn f s xstar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ < ε) ∧
        ∃ r > 0, ∀ x ∈ s, ‖x - xstar‖ < r →
          Tendsto (fun n : ℕ ↦ ‖f^[n] x - xstar‖) atTop (𝓝 0) := by
  simp_rw [isDiscreteLocallyAsymptoticallyStableIn_iff_dist, dist_eq_norm]

/-- Norm characterization of `IsDiscreteLocallyAsymptoticallyStable` in a seminormed group. -/
theorem isDiscreteLocallyAsymptoticallyStable_iff_norm {f : E → E} {xstar : E} :
    IsDiscreteLocallyAsymptoticallyStable f xstar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x : E, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ < ε) ∧
        ∃ r > 0, ∀ x : E, ‖x - xstar‖ < r →
          Tendsto (fun n : ℕ ↦ ‖f^[n] x - xstar‖) atTop (𝓝 0) := by
  simp_rw [isDiscreteLocallyAsymptoticallyStable_iff_dist, dist_eq_norm]

/-- Norm characterization of `IsDiscreteGloballyAsymptoticallyStableIn` in a seminormed group. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_iff_norm {f : E → E} {s : Set E} {xstar : E} :
    IsDiscreteGloballyAsymptoticallyStableIn f s xstar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, ‖x - xstar‖ < δ → ∀ n : ℕ, ‖f^[n] x - xstar‖ < ε) ∧
        ∀ x ∈ s, Tendsto (fun n : ℕ ↦ ‖f^[n] x - xstar‖) atTop (𝓝 0) := by
  simp_rw [isDiscreteGloballyAsymptoticallyStableIn_iff_dist, dist_eq_norm]

end Seminormed

end Dynamics

/-! ### 2. Perron-root Schur equivalence and Cushing–Zhou irreducible strict subinvariance -/

namespace Matrix

section PerronSchurAndSubinvariance

/-- Any real square matrix `A` satisfying `Matrix.perronRoot A < 1` is Schur stable. -/
theorem isSchurStable_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hρ : perronRoot A < 1) : A.IsSchurStable := by
  obtain ⟨C, _, ρ, hρ_mem, hbound⟩ := exists_norm_pow_le_of_perronRoot_lt hρ
  rw [isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hlim : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa only [Real.norm_eq_abs] using hbound k i j) hlim)

/-- On a nonempty finite index type, `A` is Schur stable if and only if `Matrix.perronRoot A < 1`.
-/
theorem isSchurStable_iff_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} :
    A.IsSchurStable ↔ perronRoot A < 1 := by
  refine ⟨fun hA ↦ ?_, isSchurStable_of_perronRoot_lt_one⟩
  have hspec : spectralRadius ℂ (A.map Complex.ofReal) < 1 :=
    isSchurStable_iff_spectralRadius_lt_one.mp hA
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A] at hspec
  exact ENNReal.ofReal_lt_one.mp hspec

/-- **Cushing–Zhou irreducible strict subinvariance spectral criterion**: if `A : Matrix ι ι ℝ` is
irreducible and `v : ι → ℝ` is entrywise nonnegative with `(A *ᵥ v) i ≤ γ * v i` for all `i` and
strict inequality `(A *ᵥ v) i₀ < γ * v i₀` at some index `i₀`, then `Matrix.perronRoot A < γ`. -/
theorem perronRoot_lt_of_isIrreducible_mulVec_le_of_lt {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {v : ι → ℝ} {γ : ℝ}
    (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, (A *ᵥ v) i ≤ γ * v i)
    (hlt : ∃ i₀, (A *ᵥ v) i₀ < γ * v i₀) :
    perronRoot A < γ := by
  obtain ⟨i₀, hi₀⟩ := hlt
  have hne : Nonempty ι := ⟨i₀⟩
  have hAv_nonneg : 0 ≤ (A *ᵥ v) i₀ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i₀ j) (hv j)
  have hγv_pos : 0 < γ * v i₀ := hAv_nonneg.trans_lt hi₀
  have hvi₀_pos : 0 < v i₀ :=
    lt_of_le_of_ne (hv i₀) fun h0 ↦ (by simp [← h0] at hγv_pos)
  obtain ⟨r, w, u, hr, hw, hu, hAw, huA, _⟩ := exists_left_right_perron_eigenvectors hA
  have hr_eq : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hw hAw
  have hpair_eq : u ⬝ᵥ (A *ᵥ v) = r * (u ⬝ᵥ v) := by
    rw [dotProduct_mulVec, huA, smul_dotProduct, smul_eq_mul]
  have hpair_lt : u ⬝ᵥ (A *ᵥ v) < γ * (u ⬝ᵥ v) := by
    calc u ⬝ᵥ (A *ᵥ v)
        = ∑ i, u i * (A *ᵥ v) i := rfl
      _ < ∑ i, u i * (γ * v i) :=
          Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hu i).le)
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hu i₀)⟩
      _ = γ * (u ⬝ᵥ v) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have huv_pos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hu i).le (hv i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hu i₀) hvi₀_pos⟩
  rw [hpair_eq] at hpair_lt
  rw [hr_eq]
  exact lt_of_mul_lt_mul_right hpair_lt huv_pos.le

/-- Specialization of `perronRoot_lt_of_isIrreducible_mulVec_le_of_lt` at `γ = 1`: strict
subinvariance `(A *ᵥ v) ≤ v` with `(A *ᵥ v) i₀ < v i₀` for `v ≥ 0` forces `perronRoot A < 1`. -/
theorem perronRoot_lt_one_of_isIrreducible_mulVec_le_of_lt {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, (A *ᵥ v) i ≤ v i)
    (hlt : ∃ i₀, (A *ᵥ v) i₀ < v i₀) :
    perronRoot A < 1 :=
  perronRoot_lt_of_isIrreducible_mulVec_le_of_lt hA hv
    (fun i ↦ by simpa only [one_mul] using hle i)
    (let ⟨i₀, hi₀⟩ := hlt; ⟨i₀, by simpa only [one_mul] using hi₀⟩)

/-- If an irreducible matrix `A` admits a nonnegative vector `v` with `A *ᵥ v ≤ v` entrywise and
strict inequality in at least one coordinate, then `A` is Schur stable. -/
theorem isSchurStable_of_isIrreducible_mulVec_le_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, (A *ᵥ v) i ≤ v i)
    (hlt : ∃ i₀, (A *ᵥ v) i₀ < v i₀) :
    A.IsSchurStable :=
  isSchurStable_of_perronRoot_lt_one
    (perronRoot_lt_one_of_isIrreducible_mulVec_le_of_lt hA hv hle hlt)

end PerronSchurAndSubinvariance

end Matrix

/-! ### 3. Nonlinear Schur linearization theorem -/

namespace Dynamics

section SchurLinearizationHelpers

variable {ι : Type*} [Fintype ι]

private lemma pi_norm_sq_le_dotProduct (z : ι → ℝ) :
    ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
  have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (z j)
  have hle_sqrt : ‖z‖ ≤ √(z ⬝ᵥ z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i)
  calc ‖z‖ ^ 2 ≤ (√(z ⬝ᵥ z)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hle_sqrt
    _ = z ⬝ᵥ z := Real.sq_sqrt hz_nn

private lemma dotProduct_mulVec_le_sum_abs_mul_norm_sq (P : Matrix ι ι ℝ) (z : ι → ℝ) :
    z ⬝ᵥ (P *ᵥ z) ≤ (1 + ∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by
  have hsum : z ⬝ᵥ (P *ᵥ z) ≤ ∑ i : ι, ∑ j : ι, |P i j| * ‖z‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hzi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
    have hzj : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
    calc z i * (P i j * z j)
        ≤ |z i * (P i j * z j)| := le_abs_self _
      _ = |P i j| * (|z i| * |z j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |P i j| * (‖z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hzi hzj (abs_nonneg _) (norm_nonneg z)) (abs_nonneg _)
      _ = |P i j| * ‖z‖ ^ 2 := by ring
  calc z ⬝ᵥ (P *ᵥ z)
      ≤ ∑ i : ι, ∑ j : ι, |P i j| * ‖z‖ ^ 2 := hsum
    _ = (∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]
    _ ≤ (1 + ∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by
        nlinarith [sq_nonneg ‖z‖]

private lemma quad_add_le_of_posSemidef {P : Matrix ι ι ℝ} (hPs : P.IsSymm) (hP : P.PosSemidef)
    {η : ℝ} (hη : 0 < η) (u r : ι → ℝ) :
    (u + r) ⬝ᵥ (P *ᵥ (u + r)) ≤
      (1 + η) * (u ⬝ᵥ (P *ᵥ u)) + (1 + η⁻¹) * (r ⬝ᵥ (P *ᵥ r)) := by
  have hsymm : r ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs.eq, dotProduct_comm]
  have hexp : (u + r) ⬝ᵥ (P *ᵥ (u + r)) =
      u ⬝ᵥ (P *ᵥ u) + 2 * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
    ring
  have hdiff_nn : 0 ≤ (η • u - r) ⬝ᵥ (P *ᵥ (η • u - r)) := by
    simpa using hP.dotProduct_mulVec_nonneg (η • u - r)
  have hdiff_exp : (η • u - r) ⬝ᵥ (P *ᵥ (η • u - r)) =
      η ^ 2 * (u ⬝ᵥ (P *ᵥ u)) - 2 * η * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hsymm]
    ring
  rw [hdiff_exp] at hdiff_nn
  have hmul : 0 ≤ η⁻¹ * (η ^ 2 * (u ⬝ᵥ (P *ᵥ u)) - 2 * η * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) :=
    mul_nonneg (inv_nonneg.mpr hη.le) hdiff_nn
  have hsimp : η⁻¹ * (η ^ 2 * (u ⬝ᵥ (P *ᵥ u)) - 2 * η * (u ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) =
      η * (u ⬝ᵥ (P *ᵥ u)) - 2 * (u ⬝ᵥ (P *ᵥ r)) + η⁻¹ * (r ⬝ᵥ (P *ᵥ r)) := by
    field_simp [hη.ne']
  rw [hsimp] at hmul
  linarith

end SchurLinearizationHelpers

section SchurLinearization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Quantitative nonlinear Schur linearization**: if `xstar` is a fixed point of
`f : (ι → ℝ) → (ι → ℝ)` with Fréchet derivative `L` satisfying `L v = J *ᵥ v` for a Schur-stable
matrix `J`, then there exist `δ > 0`, `C > 0`, and `γ ∈ (0, 1)` such that
`‖f^[n] x - xstar‖ ≤ C * γ ^ n * ‖x - xstar‖` for all `x` with `‖x - xstar‖ < δ` and all `n : ℕ`.
-/
theorem exists_norm_iterate_sub_le_of_hasFDerivAt_of_isSchurStable
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ v, L v = J *ᵥ v)
    (hJ : J.IsSchurStable) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : ι → ℝ, ‖x - xstar‖ < δ → ∀ n : ℕ,
        ‖f^[n] x - xstar‖ ≤ C * γ ^ n * ‖x - xstar‖ := by
  let P : Matrix ι ι ℝ := Matrix.steinSeries J 1
  have hP_posDef : P.PosDef := hJ.posDef_steinSeries Matrix.PosDef.one
  have hP_symm : P.IsSymm := hJ.isSymm_steinSeries Matrix.isSymm_one
  have hP_stein : Matrix.steinLinearMap J P = 1 := hJ.steinLinearMap_steinSeries 1
  have hP_sub : (P - 1).PosSemidef :=
    hJ.posSemidef_steinSeries_sub_self Matrix.PosDef.one.posSemidef
  let V : (ι → ℝ) → ℝ := fun z ↦ z ⬝ᵥ (P *ᵥ z)
  let c₂ : ℝ := 1 + ∑ i : ι, ∑ j : ι, |P i j|
  have hc₂_ge_one : 1 ≤ c₂ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans_le hc₂_ge_one
  have hV_lo : ∀ z : ι → ℝ, ‖z‖ ^ 2 ≤ V z := fun z ↦ by
    have hsub_nn : 0 ≤ z ⬝ᵥ ((P - 1) *ᵥ z) := by simpa using hP_sub.dotProduct_mulVec_nonneg z
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hsub_nn
    exact (pi_norm_sq_le_dotProduct z).trans (sub_nonneg.mp hsub_nn)
  have hV_hi : ∀ z : ι → ℝ, V z ≤ c₂ * ‖z‖ ^ 2 :=
    dotProduct_mulVec_le_sum_abs_mul_norm_sq P
  have hV_lin : ∀ z : ι → ℝ, V (J *ᵥ z) = V z - z ⬝ᵥ z := fun z ↦ by
    have hst := Matrix.dotProduct_steinLinearMap_mulVec J P z
    rw [hP_stein, Matrix.one_mulVec] at hst
    dsimp only [V]
    linarith
  let η : ℝ := 1 / (4 * c₂)
  have hη_pos : 0 < η := by positivity
  let K : ℝ := (1 + η⁻¹) * c₂
  have hK_pos : 0 < K := by positivity
  let ε_r : ℝ := min 1 (1 / (4 * K))
  have hε_r_pos : 0 < ε_r := lt_min zero_lt_one (by positivity)
  have hε_r_le_one : ε_r ≤ 1 := min_le_left _ _
  have hε_r_le_K : ε_r ≤ 1 / (4 * K) := min_le_right _ _
  have hK_ε_sq : K * ε_r ^ 2 ≤ 1 / 4 := by
    have hsq_le : ε_r ^ 2 ≤ ε_r := by nlinarith
    have hmul1 : K * ε_r ^ 2 ≤ K * (1 / (4 * K)) :=
      mul_le_mul_of_nonneg_left (hsq_le.trans hε_r_le_K) hK_pos.le
    have hcancel : K * (1 / (4 * K)) = 1 / 4 := by field_simp [hK_pos.ne']
    rwa [hcancel] at hmul1
  obtain ⟨δ₀, hδ₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hε_r_pos)
  let q : ℝ := 1 - 1 / (2 * c₂)
  have hq_pos : 0 < q := by
    dsimp only [q]
    have h2 : 1 / (2 * c₂) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < 2 * c₂)]
  have hstep : ∀ x : ι → ℝ, ‖x - xstar‖ < δ₀ → V (f x - xstar) ≤ q * V (x - xstar) := by
    intro x hx
    let z : ι → ℝ := x - xstar
    let r : ι → ℝ := f x - f xstar - L z
    have hdecomp : f x - xstar = J *ᵥ z + r := by
      dsimp only [r, z]
      rw [hfix, hLJ (x - xstar)]
      abel
    have hr_norm : ‖r‖ ≤ ε_r * ‖z‖ := by
      have hdist : dist x xstar < δ₀ := by rwa [dist_eq_norm]
      exact hrem hdist
    have hquad := quad_add_le_of_posSemidef hP_symm hP_posDef.posSemidef hη_pos (J *ᵥ z) r
    rw [← hdecomp] at hquad
    have hterm1 : (1 + η) * V (J *ᵥ z) ≤ V z - (3 / 4) * ‖z‖ ^ 2 := by
      have hzz_nn : 0 ≤ z ⬝ᵥ z := (sq_nonneg ‖z‖).trans (pi_norm_sq_le_dotProduct z)
      have hηVz : η * V z ≤ (1 / 4) * ‖z‖ ^ 2 := by
        calc η * V z ≤ (1 / (4 * c₂)) * (c₂ * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hV_hi z) hη_pos.le
          _ = (1 / 4) * ‖z‖ ^ 2 := by field_simp [hc₂_pos.ne']
      have h1 : (1 + η) * V (J *ᵥ z) = V z - z ⬝ᵥ z + η * V z - η * (z ⬝ᵥ z) := by
        rw [hV_lin z]; ring
      have h2 : 0 ≤ η * (z ⬝ᵥ z) := mul_nonneg hη_pos.le hzz_nn
      have h3 : ‖z‖ ^ 2 ≤ z ⬝ᵥ z := pi_norm_sq_le_dotProduct z
      linarith
    have hterm2 : (1 + η⁻¹) * V r ≤ (1 / 4) * ‖z‖ ^ 2 := by
      have hr_sq : ‖r‖ ^ 2 ≤ ε_r ^ 2 * ‖z‖ ^ 2 := by
        have hmul_le := mul_le_mul hr_norm hr_norm (norm_nonneg r) (by positivity)
        simpa [sq, mul_mul_mul_comm] using hmul_le
      calc (1 + η⁻¹) * V r
          ≤ (1 + η⁻¹) * (c₂ * ‖r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hV_hi r) (by positivity)
        _ = K * ‖r‖ ^ 2 := by dsimp only [K]; ring
        _ ≤ K * (ε_r ^ 2 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hr_sq hK_pos.le
        _ = (K * ε_r ^ 2) * ‖z‖ ^ 2 := by ring
        _ ≤ (1 / 4) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hK_ε_sq (sq_nonneg ‖z‖)
    have hhalf : V (f x - xstar) ≤ V z - (1 / 2) * ‖z‖ ^ 2 := by
      dsimp only [V] at hterm1 hterm2 ⊢
      linarith
    have hVz_div : (1 / (2 * c₂)) * V z ≤ (1 / 2) * ‖z‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hV_hi z) (by positivity : 0 ≤ 1 / (2 * c₂))
      have hcancel : (1 / (2 * c₂)) * (c₂ * ‖z‖ ^ 2) = (1 / 2) * ‖z‖ ^ 2 := by
        field_simp [hc₂_pos.ne']
      rwa [hcancel] at hmul
    have hqVz : V z - (1 / 2) * ‖z‖ ^ 2 ≤ q * V z := by
      dsimp only [q]; linarith
    exact hhalf.trans hqVz
  let C : ℝ := √c₂
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hc₂_pos
  let δ : ℝ := δ₀ / C
  have hδ_pos : 0 < δ := div_pos hδ₀_pos hC_pos
  let γ : ℝ := √q
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hq_pos, by
      calc √q < √1 := Real.sqrt_lt_sqrt hq_pos.le hq_lt_one
        _ = 1 := Real.sqrt_one⟩
  refine ⟨δ, hδ_pos, C, hC_pos, γ, hγ_mem, fun x hx n ↦ ?_⟩
  have hVx_lt : V (x - xstar) < δ₀ ^ 2 := by
    have hlt1 : ‖x - xstar‖ * C < δ₀ := (lt_div_iff₀ hC_pos).mp hx
    have hnn_xC : 0 ≤ ‖x - xstar‖ * C := mul_nonneg (norm_nonneg _) hC_pos.le
    have hsq_lt : (‖x - xstar‖ * C) ^ 2 < δ₀ ^ 2 :=
      sq_lt_sq' (by linarith) hlt1
    have hCs : C ^ 2 = c₂ := Real.sq_sqrt hc₂_pos.le
    calc V (x - xstar)
        ≤ c₂ * ‖x - xstar‖ ^ 2 := hV_hi (x - xstar)
      _ = (‖x - xstar‖ * C) ^ 2 := by rw [mul_pow, hCs, mul_comm]
      _ < δ₀ ^ 2 := hsq_lt
  have horbit : ∀ m : ℕ, V (f^[m] x - xstar) ≤ q ^ m * V (x - xstar) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hqm_le_one : q ^ m ≤ 1 := pow_le_one₀ hq_pos.le hq_lt_one.le
      have hVx_nn : 0 ≤ V (x - xstar) := (sq_nonneg _).trans (hV_lo (x - xstar))
      have hVm_lt : V (f^[m] x - xstar) < δ₀ ^ 2 :=
        (ih.trans (mul_le_of_le_one_left hVx_nn hqm_le_one)).trans_lt hVx_lt
      have hnorm_m : ‖f^[m] x - xstar‖ < δ₀ := by
        have hsq_m : ‖f^[m] x - xstar‖ ^ 2 < δ₀ ^ 2 := (hV_lo _).trans_lt hVm_lt
        nlinarith [norm_nonneg (f^[m] x - xstar)]
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hstep (f^[m] x) hnorm_m).trans
        ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq (mul_assoc _ _ _).symm)
  have hsq_bound : ‖f^[n] x - xstar‖ ^ 2 ≤ (C * γ ^ n * ‖x - xstar‖) ^ 2 := by
    have hCs : C ^ 2 = c₂ := Real.sq_sqrt hc₂_pos.le
    have hγs : (γ ^ n) ^ 2 = q ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq_pos.le]
    calc ‖f^[n] x - xstar‖ ^ 2
        ≤ V (f^[n] x - xstar) := hV_lo _
      _ ≤ q ^ n * V (x - xstar) := horbit n
      _ ≤ q ^ n * (c₂ * ‖x - xstar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hV_hi _) (pow_nonneg hq_pos.le n)
      _ = (C * γ ^ n * ‖x - xstar‖) ^ 2 := by
          rw [mul_pow, mul_pow, hCs, hγs]; ring
  exact le_of_sq_le_sq hsq_bound (by have := hγ_mem.1; positivity)

/-- **Quantitative nonlinear Schur linearization** (matrix multiplication linear map form):
if `f xstar = xstar`, `HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar`, and
`J.IsSchurStable`, then `f^[n] x` decays exponentially to `xstar` on a neighborhood of `xstar`. -/
theorem exists_norm_iterate_sub_le_of_isSchurStable
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hJ : J.IsSchurStable) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : ι → ℝ, ‖x - xstar‖ < δ → ∀ n : ℕ,
        ‖f^[n] x - xstar‖ ≤ C * γ ^ n * ‖x - xstar‖ :=
  exists_norm_iterate_sub_le_of_hasFDerivAt_of_isSchurStable hfix hf (fun _ ↦ rfl) hJ

/-- **Nonlinear Schur linearization theorem** (general `ContinuousLinearMap` form): if
`f xstar = xstar`, `HasFDerivAt f L xstar` with `L v = J *ᵥ v` for all `v`, and `J.IsSchurStable`,
then `xstar` is discrete-time locally asymptotically stable under `f`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ v, L v = J *ᵥ v)
    (hJ : J.IsSchurStable) :
    IsDiscreteLocallyAsymptoticallyStable f xstar := by
  obtain ⟨δ, hδ, C, hC, γ, hγ, hbound⟩ :=
    exists_norm_iterate_sub_le_of_hasFDerivAt_of_isSchurStable hfix hf hLJ hJ
  rw [isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ?_, ⟨δ, hδ, fun x hx ↦ ?_⟩⟩
  · refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun x hx n ↦ ?_⟩
    have hxδ : ‖x - xstar‖ < δ := hx.trans_le (min_le_left _ _)
    have hxC : ‖x - xstar‖ < ε / C := hx.trans_le (min_le_right _ _)
    have hγn : γ ^ n ≤ 1 := pow_le_one₀ hγ.1.le hγ.2.le
    calc ‖f^[n] x - xstar‖
        ≤ C * γ ^ n * ‖x - xstar‖ := hbound x hxδ n
      _ ≤ C * 1 * ‖x - xstar‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγn hC.le) (norm_nonneg _)
      _ = C * ‖x - xstar‖ := by ring
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hxC hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · have hlim : Tendsto (fun n : ℕ ↦ (C * ‖x - xstar‖) * γ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul (C * ‖x - xstar‖)
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbound x hx n).trans_eq (by ring)) hlim

/-- **Nonlinear Schur linearization theorem**: if `f xstar = xstar`,
`HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar`, and `J.IsSchurStable`, then
`xstar` is discrete-time locally asymptotically stable under `f`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hJ : J.IsSchurStable) :
    IsDiscreteLocallyAsymptoticallyStable f xstar :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable hfix hf (fun _ ↦ rfl) hJ

/-- Coordinate-free `LinearMap.toMatrix'` form of nonlinear Schur linearization: if
`f xstar = xstar`, `HasFDerivAt f L xstar`, and `(LinearMap.toMatrix' L.toLinearMap).IsSchurStable`,
then `xstar` is discrete-time locally asymptotically stable under `f`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isSchurStable_toMatrix'
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (hL : (LinearMap.toMatrix' L.toLinearMap).IsSchurStable) :
    IsDiscreteLocallyAsymptoticallyStable f xstar :=
  isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable hfix hf
    (fun v ↦ by simp) hL

end SchurLinearization

section SchurLinearizationPerron

variable {ι : Type*} [Fintype ι]

/-- Spectral-radius corollary of nonlinear Schur linearization: if `f xstar = xstar`,
`HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar`, and `Matrix.perronRoot J < 1`,
then `xstar` is discrete-time locally asymptotically stable under `f`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_perronRoot_lt_one
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hρ : Matrix.perronRoot J < 1) :
    IsDiscreteLocallyAsymptoticallyStable f xstar := by
  classical
  exact isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hfix hf
    (Matrix.isSchurStable_of_perronRoot_lt_one hρ)

/-- Irreducible strict-subinvariance corollary of nonlinear Schur linearization: if
`f xstar = xstar`, `HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar`, `J` is
irreducible, and `v ≥ 0` satisfies `J *ᵥ v ≤ v` entrywise with `(J *ᵥ v) i₀ < v i₀` for some `i₀`,
then `xstar` is discrete-time locally asymptotically stable under `f`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isIrreducible_mulVec_le_of_lt
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {J : Matrix ι ι ℝ} {v : ι → ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hJ : J.IsIrreducible) (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, (J *ᵥ v) i ≤ v i)
    (hlt : ∃ i₀, (J *ᵥ v) i₀ < v i₀) :
    IsDiscreteLocallyAsymptoticallyStable f xstar := by
  classical
  exact isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hfix hf
    (Matrix.isSchurStable_of_isIrreducible_mulVec_le_of_lt hJ hv hle hlt)

end SchurLinearizationPerron

/-! ### 4. Nonnegative matrix comparison and supercritical Perron cone instability -/

section NonnegComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Nonnegative matrix iterate comparison**: if `A : Matrix ι ι ℝ` is entrywise nonnegative and
`f : (ι → ℝ) → (ι → ℝ)` preserves the nonnegative orthant `{x | ∀ i, 0 ≤ x i}` while satisfying
`f x i ≤ (A *ᵥ x) i` on `{x | ∀ i, 0 ≤ x i}`, then every iterate `f^[n] x` remains nonnegative and
satisfies `f^[n] x i ≤ ((A ^ n) *ᵥ x) i`. -/
theorem iterate_nonneg_and_le_pow_mulVec {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hf_nonneg : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ f x i)
    (hf_le : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, f x i ≤ (A *ᵥ x) i)
    (n : ℕ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∀ i, 0 ≤ f^[n] x i) ∧ ∀ i, f^[n] x i ≤ ((A ^ n) *ᵥ x) i := by
  induction n with
  | zero =>
    exact ⟨hx, fun i ↦ by simp⟩
  | succ n ih =>
    obtain ⟨hnn, hle⟩ := ih
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hf_nonneg (f^[n] x) hnn i
    · rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
      calc f (f^[n] x) i
          ≤ (A *ᵥ f^[n] x) i := hf_le (f^[n] x) hnn i
        _ = ∑ j, A i j * f^[n] x j := rfl
        _ ≤ ∑ j, A i j * ((A ^ n) *ᵥ x) j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hA_nonneg i j)
        _ = (A *ᵥ ((A ^ n) *ᵥ x)) i := rfl

/-- **Global asymptotic stability on the nonnegative orthant via linear Schur upper comparison**:
if `A : Matrix ι ι ℝ` is entrywise nonnegative and Schur stable, and `f` maps the nonnegative
orthant `{x | ∀ i, 0 ≤ x i}` into itself with `f x ≤ A *ᵥ x` entrywise, then `0` is globally
asymptotically stable in `{x | ∀ i, 0 ≤ x i}` under `f`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_nonneg_of_le_mulVec
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hA_schur : A.IsSchurStable)
    (hf_nonneg : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ f x i)
    (hf_le : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, f x i ≤ (A *ᵥ x) i) :
    IsDiscreteGloballyAsymptoticallyStableIn f {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 := by
  have hA_lim : Tendsto (fun n : ℕ ↦ A ^ n) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hA_schur
  let r : ℕ → ℝ := fun n ↦ ∑ i : ι, ∑ j : ι, |(A ^ n) i j|
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, |M i j|) := by fun_prop
    simpa [r, Function.comp_def] using (hcont.tendsto 0).comp hA_lim
  obtain ⟨B, hB⟩ := hr_lim.isBoundedUnder_le.bddAbove_range
  let K : ℝ := max B 0 + 1
  have hK_pos : 0 < K := by positivity
  have hr_le_K : ∀ n : ℕ, r n ≤ K := fun n ↦
    (hB ⟨n, rfl⟩).trans ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one))
  have hnorm_iter : ∀ (x : ι → ℝ), (∀ i, 0 ≤ x i) → ∀ n : ℕ, ‖f^[n] x‖ ≤ K * ‖x‖ := by
    intro x hx n
    obtain ⟨hfn_nn, hfn_le⟩ := iterate_nonneg_and_le_pow_mulVec hA_nonneg hf_nonneg hf_le n hx
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_pos.le (norm_nonneg x))).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hfn_nn i)]
    have hrow_le : ∑ j : ι, |(A ^ n) i j| ≤ r n :=
      Finset.single_le_sum (f := fun a : ι ↦ ∑ j : ι, |(A ^ n) a j|)
        (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc f^[n] x i
        ≤ ((A ^ n) *ᵥ x) i := hfn_le i
      _ = ∑ j : ι, (A ^ n) i j * x j := rfl
      _ ≤ ∑ j : ι, |(A ^ n) i j| * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
          have hxj : x j ≤ ‖x‖ := (le_abs_self _).trans
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
          exact mul_le_mul (le_abs_self _) hxj (hx j) (abs_nonneg _)
      _ = (∑ j : ι, |(A ^ n) i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ r n * ‖x‖ := mul_le_mul_of_nonneg_right hrow_le (norm_nonneg x)
      _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right (hr_le_K n) (norm_nonneg x)
  rw [isDiscreteGloballyAsymptoticallyStableIn_def, isDiscreteLyapunovStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ⟨ε / K, div_pos hε hK_pos, fun x hx hxδ n ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [sub_zero] at hxδ ⊢
    calc ‖f^[n] x‖
        ≤ K * ‖x‖ := hnorm_iter x hx n
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hxδ hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ (M *ᵥ x) i) := by fun_prop
    have hupper : Tendsto (fun n : ℕ ↦ ((A ^ n) *ᵥ x) i) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hA_lim
    exact squeeze_zero
      (fun n ↦ (iterate_nonneg_and_le_pow_mulVec hA_nonneg hf_nonneg hf_le n hx).1 i)
      (fun n ↦ (iterate_nonneg_and_le_pow_mulVec hA_nonneg hf_nonneg hf_le n hx).2 i) hupper

end NonnegComparison

section ConeInstability

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Supercritical Perron cone instability**: if `A : Matrix ι ι ℝ` is irreducible and on
`{x | ∀ i, 0 ≤ x i} ∩ {x | ‖x‖ < ε₀}` (`ε₀ > 0`) the map `f` satisfies
`θ * (A *ᵥ x) i ≤ f x i` for some `θ > (Matrix.perronRoot A)⁻¹` (for example any
`θ ∈ ((Matrix.perronRoot A)⁻¹, 1)` when `1 < Matrix.perronRoot A`), then `0` is not discrete-time
Lyapunov stable relative to `{x | ∀ i, 0 ≤ x i}`. -/
theorem not_isDiscreteLyapunovStableIn_nonneg_of_inv_perronRoot_lt
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA_irred : A.IsIrreducible)
    {θ ε₀ : ℝ} (hθ : (Matrix.perronRoot A)⁻¹ < θ) (hε₀ : 0 < ε₀)
    (hcone : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ‖x‖ < ε₀ → ∀ i, θ * (A *ᵥ x) i ≤ f x i) :
    ¬ IsDiscreteLyapunovStableIn f {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 := by
  intro hstab
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hA_irred.exists_mulVec_eq_smul
  have hr_eq : Matrix.perronRoot A = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hA_irred hr_pos.le hv_pos hAv
  rw [hr_eq] at hθ
  have hθ_pos : 0 < θ := (inv_pos.mpr hr_pos).trans hθ
  let q : ℝ := θ * r
  have hq_gt_one : 1 < q := by
    calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr_pos.ne').symm
      _ < θ * r := mul_lt_mul_of_pos_right hθ hr_pos
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hv_norm_pos : 0 < ‖v‖ := (hv_pos i₀).trans_le
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i₀))
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStableIn_iff_norm.mp hstab) ε₀ hε₀
  let c : ℝ := min δ ε₀ / (2 * ‖v‖)
  have hc_pos : 0 < c := div_pos (lt_min hδ_pos hε₀) (by positivity)
  let x₀ : ι → ℝ := c • v
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ mul_nonneg hc_pos.le (hv_pos i).le
  have hx₀_norm : ‖x₀‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have h1 : c * ‖v‖ = min δ ε₀ / 2 := by
      dsimp only [c]; field_simp [hv_norm_pos.ne']
    rw [h1]
    linarith [min_le_left δ ε₀]
  have horbit_lt : ∀ n : ℕ, ‖f^[n] x₀‖ < ε₀ := fun n ↦ by
    simpa using hδ x₀ hx₀_nn (by simpa using hx₀_norm) n
  have horbit_ge : ∀ n : ℕ, ∀ i : ι, q ^ n * x₀ i ≤ f^[n] x₀ i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      have hfn_nn : ∀ j : ι, 0 ≤ f^[n] x₀ j := fun j ↦
        (mul_nonneg (pow_nonneg hq_pos.le n) (hx₀_nn j)).trans (ih j)
      intro i
      rw [Function.iterate_succ_apply']
      calc q ^ (n + 1) * x₀ i
          = θ * (q ^ n * c * (r * v i)) := by
            dsimp only [q, x₀]
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [pow_succ']
            ring
        _ = θ * (q ^ n * c * (A *ᵥ v) i) := by
            have hAvi : (A *ᵥ v) i = r * v i := congr_fun hAv i
            rw [hAvi]
        _ = θ * ∑ j : ι, A i j * (q ^ n * x₀ j) := by
            simp only [Matrix.mulVec, dotProduct, x₀, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            congr 1
            ext j
            ring
        _ ≤ θ * ∑ j : ι, A i j * f^[n] x₀ j :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hA_irred.nonneg i j))
              hθ_pos.le
        _ ≤ f (f^[n] x₀) i := hcone (f^[n] x₀) hfn_nn (horbit_lt n) i
  have hx₀_i₀_pos : 0 < x₀ i₀ := mul_pos hc_pos (hv_pos i₀)
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop (ε₀ / x₀ i₀)).exists
  have hgt_ε : ε₀ < f^[N] x₀ i₀ := by
    calc ε₀ < q ^ N * x₀ i₀ := (div_lt_iff₀ hx₀_i₀_pos).mp hN
      _ ≤ f^[N] x₀ i₀ := horbit_ge N i₀
  have hle_norm : f^[N] x₀ i₀ ≤ ‖f^[N] x₀‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f^[N] x₀) i₀)
  linarith [horbit_lt N]

/-- Unconditional Lyapunov instability corollary of
`not_isDiscreteLyapunovStableIn_nonneg_of_inv_perronRoot_lt`. -/
theorem not_isDiscreteLyapunovStable_of_inv_perronRoot_lt
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA_irred : A.IsIrreducible)
    {θ ε₀ : ℝ} (hθ : (Matrix.perronRoot A)⁻¹ < θ) (hε₀ : 0 < ε₀)
    (hcone : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ‖x‖ < ε₀ → ∀ i, θ * (A *ᵥ x) i ≤ f x i) :
    ¬ IsDiscreteLyapunovStable f 0 :=
  fun h ↦ not_isDiscreteLyapunovStableIn_nonneg_of_inv_perronRoot_lt hA_irred hθ hε₀ hcone
    (h.isDiscreteLyapunovStableIn _)

/-- **State-dependent projection matrix instability** (`Tendsto` on the nonnegative orthant):
if `P : (ι → ℝ) → Matrix ι ι ℝ` converges to an irreducible matrix `A` with
`1 < Matrix.perronRoot A` along `𝓝[{x | ∀ k, 0 ≤ x k}] 0`, and `0 ≤ P x i j` on
`{x | ∀ k, 0 ≤ x k}` whenever `A i j = 0`, then `0` is not Lyapunov stable relative to
`{x | ∀ i, 0 ≤ x i}` under `x ↦ P x *ᵥ x`. -/
theorem not_isDiscreteLyapunovStableIn_mulVec_of_tendsto_nhdsWithin
    {P : (ι → ℝ) → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hA_irred : A.IsIrreducible) (hgt : 1 < Matrix.perronRoot A)
    (hlim : Tendsto P (𝓝[{x : ι → ℝ | ∀ k, 0 ≤ x k}] 0) (𝓝 A))
    (hP_zero : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, A i j = 0 → 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStableIn (fun x ↦ P x *ᵥ x) {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 := by
  let s : Set (ι → ℝ) := {x : ι → ℝ | ∀ k, 0 ≤ x k}
  have hinv_lt : (Matrix.perronRoot A)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  let θ : ℝ := ((Matrix.perronRoot A)⁻¹ + 1) / 2
  have hθ_gt : (Matrix.perronRoot A)⁻¹ < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  have hev_pair : ∀ p : ι × ι,
      ∀ᶠ x in 𝓝[s] 0, θ * A p.1 p.2 ≤ P x p.1 p.2 := fun ⟨i, j⟩ ↦ by
    rcases eq_or_lt_of_le (hA_irred.nonneg i j) with hzero | hpos
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [← hzero, mul_zero]
      exact hP_zero x hx i j hzero.symm
    · have hij_lim : Tendsto (fun x ↦ P x i j) (𝓝[s] 0) (𝓝 (A i j)) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) j
      have hlt_ij : θ * A i j < A i j := by nlinarith
      exact hij_lim.eventually (Ici_mem_nhds hlt_ij)
  have hev_all : ∀ᶠ x in 𝓝[s] 0, ∀ p : ι × ι, θ * A p.1 p.2 ≤ P x p.1 p.2 :=
    eventually_all.mpr hev_pair
  obtain ⟨ε₀, hε₀, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_all)
  refine not_isDiscreteLyapunovStableIn_nonneg_of_inv_perronRoot_lt hA_irred hθ_gt hε₀ ?_
  intro x hx hxε i
  have hdist : dist x 0 < ε₀ := by rwa [dist_zero_right]
  have hentry := hball hdist hx
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hentry (i, j)) (hx j)

/-- Unconditional Lyapunov instability for `x ↦ P x *ᵥ x` under `Tendsto` on the nonnegative
orthant. -/
theorem not_isDiscreteLyapunovStable_mulVec_of_tendsto_nhdsWithin
    {P : (ι → ℝ) → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (hA_irred : A.IsIrreducible) (hgt : 1 < Matrix.perronRoot A)
    (hlim : Tendsto P (𝓝[{x : ι → ℝ | ∀ k, 0 ≤ x k}] 0) (𝓝 A))
    (hP_zero : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, A i j = 0 → 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStable (fun x ↦ P x *ᵥ x) 0 :=
  fun h ↦ not_isDiscreteLyapunovStableIn_mulVec_of_tendsto_nhdsWithin hA_irred hgt hlim hP_zero
    (h.isDiscreteLyapunovStableIn _)

/-- Ready-to-use `ContinuousAt` instability criterion on the nonnegative orthant for
state-dependent nonnegative projection matrices `f x = P x *ᵥ x`: if `ContinuousAt P 0`,
`(P 0).IsIrreducible`, `1 < Matrix.perronRoot (P 0)`, and `P x` is entrywise nonnegative on
`{x | ∀ k, 0 ≤ x k}`, then `0` is not Lyapunov stable in `{x | ∀ i, 0 ≤ x i}`. -/
theorem not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt
    {P : (ι → ℝ) → Matrix ι ι ℝ}
    (hcont : ContinuousAt P 0) (hP0_irred : (P 0).IsIrreducible)
    (hgt : 1 < Matrix.perronRoot (P 0))
    (hP_nonneg : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStableIn (fun x ↦ P x *ᵥ x) {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 :=
  not_isDiscreteLyapunovStableIn_mulVec_of_tendsto_nhdsWithin hP0_irred hgt
    hcont.continuousWithinAt (fun x hx i j _ ↦ hP_nonneg x hx i j)

/-- Ready-to-use `ContinuousAt` unconditional Lyapunov instability criterion for state-dependent
nonnegative projection matrices `f x = P x *ᵥ x`. -/
theorem not_isDiscreteLyapunovStable_mulVec_of_continuousAt
    {P : (ι → ℝ) → Matrix ι ι ℝ}
    (hcont : ContinuousAt P 0) (hP0_irred : (P 0).IsIrreducible)
    (hgt : 1 < Matrix.perronRoot (P 0))
    (hP_nonneg : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStable (fun x ↦ P x *ᵥ x) 0 :=
  fun h ↦ not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt hcont hP0_irred hgt hP_nonneg
    (h.isDiscreteLyapunovStableIn _)

end ConeInstability

/-! ### 5. Nontrivial positive and negative stability witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the contraction `x ↦ (1 / 2 : ℝ) • x` is discrete-time
locally asymptotically stable at `0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_half_smul_finTwo :
    IsDiscreteLocallyAsymptoticallyStable (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hJ : J.IsSchurStable := Matrix.isSchurStable_smul_one (by norm_num)
  have hf : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) 0 :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).hasFDerivAt
  refine isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    (by simp) hf (fun v ↦ ?_) hJ
  simp [J, Matrix.smul_mulVec]

/-- Positive witness on `Fin 2 → ℝ`: the contraction `x ↦ (1 / 2 : ℝ) • x` is globally
asymptotically stable on the nonnegative orthant `{x | ∀ i, 0 ≤ x i}` at `0`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_half_smul_finTwo :
    IsDiscreteGloballyAsymptoticallyStableIn (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) • x)
      {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hA_nn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_schur : A.IsSchurStable := Matrix.isSchurStable_smul_one (by norm_num)
  refine isDiscreteGloballyAsymptoticallyStableIn_nonneg_of_le_mulVec hA_nn hA_schur
    (fun x hx i ↦ mul_nonneg (by norm_num) (hx i)) (fun x _ i ↦ ?_)
  simp [A, Matrix.smul_mulVec]

/-- Negative witness on `Fin 2 → ℝ`: the expanding map `x ↦ (2 : ℝ) • x` is not discrete-time
Lyapunov stable relative to `{x | ∀ i, 0 ≤ x i}` at `0`. -/
theorem not_isDiscreteLyapunovStableIn_two_smul_finTwo :
    ¬ IsDiscreteLyapunovStableIn (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x)
      {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} 0 := by
  rw [isDiscreteLyapunovStableIn_iff_norm]
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab 1 zero_lt_one
  let x₀ : Fin 2 → ℝ := fun _ ↦ δ / 2
  have hx₀_nn : ∀ i : Fin 2, 0 ≤ x₀ i := fun _ ↦ by dsimp [x₀]; positivity
  have hx₀_norm : ‖x₀ - 0‖ < δ := by
    rw [sub_zero]
    have hle : ‖x₀‖ ≤ δ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ by
      change |δ / 2| ≤ δ / 2
      rw [abs_of_nonneg (by positivity)]
    linarith
  have hiter :
      ∀ n : ℕ, ((fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x)^[n] x₀) 0 = (2 : ℝ) ^ n * (δ / 2) := by
    intro n
    induction n with
    | zero => simp [x₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Pi.smul_apply, smul_eq_mul, ih, pow_succ']
      ring
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop
      (1 / (δ / 2))).exists
  have hlt1 := hδ x₀ hx₀_nn hx₀_norm N
  rw [sub_zero] at hlt1
  have hge : 1 < ‖((fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x)^[N] x₀)‖ := by
    have hgt : 1 < (2 : ℝ) ^ N * (δ / 2) := (div_lt_iff₀ (by positivity)).mp hN
    let y : Fin 2 → ℝ := (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x)^[N] x₀
    have hy0 : y 0 ≤ ‖y‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y (0 : Fin 2))
    calc (1 : ℝ) < (2 : ℝ) ^ N * (δ / 2) := hgt
      _ = y 0 := (hiter N).symm
      _ ≤ ‖y‖ := hy0
  linarith

/-- Negative witness on `Fin 2 → ℝ`: the expanding map `x ↦ (2 : ℝ) • x` is not discrete-time
Lyapunov stable at `0`. -/
theorem not_isDiscreteLyapunovStable_two_smul_finTwo :
    ¬ IsDiscreteLyapunovStable (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) 0 :=
  fun h ↦ not_isDiscreteLyapunovStableIn_two_smul_finTwo (h.isDiscreteLyapunovStableIn _)

/-- Active witness on `Fin 2 → ℝ` for supercritical Perron cone instability: the irreducible
all-ones matrix `[[1, 1], [1, 1]]` has Perron root `2 > 1`, so `x ↦ A *ᵥ x` is not Lyapunov
stable relative to `{x | ∀ i, 0 ≤ x i}` at `0`. -/
theorem not_isDiscreteLyapunovStableIn_ones_mulVec_finTwo :
    ¬ IsDiscreteLyapunovStableIn
      (fun x : Fin 2 → ℝ ↦ Matrix.of ![![(1 : ℝ), 1], ![1, 1]] *ᵥ x)
      {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hA_nn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_irred : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hA_nn]
    intro i j
    refine Matrix.hasAccess_of_pos ?_
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_eig : A *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = (2 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hρ : Matrix.perronRoot A = 2 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hA_irred (by norm_num)
      (fun _ ↦ zero_lt_one) hA_eig
  exact not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt
    (P := fun _ : Fin 2 → ℝ ↦ A) continuousAt_const hA_irred (by linarith)
    (fun _ _ i j ↦ hA_nn i j)

/-- Non-vacuity witness on the nontrivial carrier `Fin 2 → ℝ`: there exists a map `f` for which
`0` is both locally asymptotically stable and globally asymptotically stable on the nonnegative
orthant. -/
theorem exists_isDiscreteLocallyAsymptoticallyStable_finTwo :
    ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      IsDiscreteLocallyAsymptoticallyStable f 0 ∧
        IsDiscreteGloballyAsymptoticallyStableIn f {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} 0 :=
  ⟨fun x ↦ (1 / 2 : ℝ) • x,
    isDiscreteLocallyAsymptoticallyStable_half_smul_finTwo,
    isDiscreteGloballyAsymptoticallyStableIn_half_smul_finTwo⟩

/-- Non-tautology witness on the nontrivial carrier `Fin 2 → ℝ`: there exists a map `f` fixing `0`
for which `0` is neither Lyapunov stable on the nonnegative orthant nor unconditionally Lyapunov
stable. -/
theorem exists_not_isDiscreteLyapunovStable_finTwo :
    ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      f 0 = 0 ∧
        ¬ IsDiscreteLyapunovStableIn f {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} 0 ∧
        ¬ IsDiscreteLyapunovStable f 0 :=
  ⟨fun x ↦ (2 : ℝ) • x, by simp,
    not_isDiscreteLyapunovStableIn_two_smul_finTwo,
    not_isDiscreteLyapunovStable_two_smul_finTwo⟩

end Witnesses

end Dynamics
