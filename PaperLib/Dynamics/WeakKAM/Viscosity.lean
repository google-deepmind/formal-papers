/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.LagrangianHamiltonian
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.Smul

/-!
# Crandall–Lions Viscosity Solutions on Riemannian Manifolds

Crandall–Lions viscosity solutions, subsolutions, and supersolutions for general first-order
Hamilton–Jacobi equations `G (x, d_x u, u x) = 0` and stationary equations `H (x, d_x u) = c` on
smooth Riemannian manifolds without boundary.

## Main declarations

- `Dynamics.IsManifoldHJViscositySubsolution`, `Dynamics.IsManifoldHJViscositySupersolution`,
  `Dynamics.IsManifoldHJViscositySolution`: Crandall–Lions viscosity predicates for
  `G : CotangentBundle I M × ℝ → ℝ`.
- `Dynamics.IsStationaryHJSubsolution`, `Dynamics.IsStationaryHJSupersolution`,
  `Dynamics.IsStationaryHJSolution`: stationary specializations for `H : CotangentBundle I M → ℝ`.
- `Dynamics.coordNormSq`, `Dynamics.chartQuad_contMDiffAt_and_mfderiv_zero`,
  `Dynamics.exists_pos_forall_sphere_le_coordNormSq`, `Dynamics.exists_compact_chart_ball`,
  `Dynamics.continuousAt_comp_mk_mfderiv`, `Dynamics.mk_mfderiv_eq_of_sub_eq_const`,
  `Dynamics.image_ball_mem_nhds`: reusable chart test-function and neighborhood helpers.
- `Dynamics.lipschitzWith_of_isStationaryHJSubsolution`,
  `Dynamics.lipschitzWith_coercivityBound_of_isStationaryHJSubsolution`: Lipschitz regularity of
  stationary subsolutions on compact connected Riemannian manifolds.
- `Dynamics.IsManifoldHJViscositySubsolution.of_tendstoUniformly`,
  `Dynamics.IsManifoldHJViscositySupersolution.of_tendstoUniformly`,
  `Dynamics.IsManifoldHJViscositySolution.of_tendstoUniformly`,
  `Dynamics.isManifoldHJViscositySolution_of_tendstoUniformly_on_compacts`,
  `Dynamics.isStationaryHJSolution_of_tendstoUniformly`: uniform-limit stability.
- `Dynamics.isManifoldHJViscositySubsolution_sSup`,
  `Dynamics.isManifoldHJViscositySupersolution_sInf`, `Dynamics.isStationaryHJSubsolution_sSup`,
  `Dynamics.isStationaryHJSupersolution_sInf`: envelope stability.
-/

@[expose] public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter InnerProductSpace Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Topology

/-! ### Crandall–Lions viscosity predicates and stationary specializations -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- Continuous `u : M → ℝ` is a Crandall–Lions **viscosity subsolution** of
`G (x, d_x u, u x) = 0`. -/
def IsManifoldHJViscositySubsolution (G : CotangentBundle I M × ℝ → ℝ) (u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ x₀ : M, ∀ φ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 φ x₀ →
    IsLocalMax (fun x ↦ u x - φ x) x₀ →
      G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀), u x₀) ≤ 0

/-- Definitional equality for `Dynamics.IsManifoldHJViscositySubsolution`. -/
lemma isManifoldHJViscositySubsolution_def (G : CotangentBundle I M × ℝ → ℝ) (u : M → ℝ) :
    IsManifoldHJViscositySubsolution I G u = (Continuous u ∧ ∀ x₀ : M, ∀ φ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 1 φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
        G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀), u x₀) ≤ 0) := rfl

/-- Continuous `u : M → ℝ` is a Crandall–Lions **viscosity supersolution** of
`G (x, d_x u, u x) = 0`. -/
def IsManifoldHJViscositySupersolution (G : CotangentBundle I M × ℝ → ℝ) (u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ x₀ : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ →
    IsLocalMin (fun x ↦ u x - ψ x) x₀ →
      0 ≤ G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀), u x₀)

/-- Definitional equality for `Dynamics.IsManifoldHJViscositySupersolution`. -/
lemma isManifoldHJViscositySupersolution_def (G : CotangentBundle I M × ℝ → ℝ) (u : M → ℝ) :
    IsManifoldHJViscositySupersolution I G u = (Continuous u ∧ ∀ x₀ : M, ∀ ψ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
        0 ≤ G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀), u x₀)) := rfl

/-- Continuous `u : M → ℝ` is a Crandall–Lions **viscosity solution** of `G (x, d_x u, u x) = 0`. -/
def IsManifoldHJViscositySolution (G : CotangentBundle I M × ℝ → ℝ) (u : M → ℝ) : Prop :=
  IsManifoldHJViscositySubsolution I G u ∧ IsManifoldHJViscositySupersolution I G u

/-- Definitional equality for `Dynamics.IsManifoldHJViscositySolution`. -/
lemma isManifoldHJViscositySolution_def (G : CotangentBundle I M × ℝ → ℝ) (u : M → ℝ) :
    IsManifoldHJViscositySolution I G u =
      (IsManifoldHJViscositySubsolution I G u ∧ IsManifoldHJViscositySupersolution I G u) := rfl

/-- Stationary **viscosity subsolution** of `H (x, d_x u) = c`. -/
def IsStationaryHJSubsolution (H : CotangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) : Prop :=
  IsManifoldHJViscositySubsolution I (fun p ↦ H p.1 - c) u

/-- Definitional equality for `Dynamics.IsStationaryHJSubsolution`. -/
lemma isStationaryHJSubsolution_def (H : CotangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) :
    IsStationaryHJSubsolution I H c u = IsManifoldHJViscositySubsolution I (fun p ↦ H p.1 - c) u :=
  rfl

/-- Stationary **viscosity supersolution** of `H (x, d_x u) = c`. -/
def IsStationaryHJSupersolution (H : CotangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) : Prop :=
  IsManifoldHJViscositySupersolution I (fun p ↦ H p.1 - c) u

/-- Definitional equality for `Dynamics.IsStationaryHJSupersolution`. -/
lemma isStationaryHJSupersolution_def (H : CotangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) :
    IsStationaryHJSupersolution I H c u =
      IsManifoldHJViscositySupersolution I (fun p ↦ H p.1 - c) u := rfl

/-- Stationary **viscosity solution** of `H (x, d_x u) = c`. -/
def IsStationaryHJSolution (H : CotangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) : Prop :=
  IsStationaryHJSubsolution I H c u ∧ IsStationaryHJSupersolution I H c u

/-- Definitional equality for `Dynamics.IsStationaryHJSolution`. -/
lemma isStationaryHJSolution_def (H : CotangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) :
    IsStationaryHJSolution I H c u =
      (IsStationaryHJSubsolution I H c u ∧ IsStationaryHJSupersolution I H c u) := rfl

variable {I}

@[simp, grind =]
lemma isManifoldHJViscositySubsolution_iff {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ} :
    IsManifoldHJViscositySubsolution I G u ↔ Continuous u ∧ ∀ x₀ : M, ∀ φ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 1 φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
        G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀), u x₀) ≤ 0 := Iff.rfl

@[simp, grind =]
lemma isManifoldHJViscositySupersolution_iff {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ} :
    IsManifoldHJViscositySupersolution I G u ↔ Continuous u ∧ ∀ x₀ : M, ∀ ψ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
        0 ≤ G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀), u x₀) := Iff.rfl

@[simp, grind =]
lemma isManifoldHJViscositySolution_iff {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ} :
    IsManifoldHJViscositySolution I G u ↔
      IsManifoldHJViscositySubsolution I G u ∧ IsManifoldHJViscositySupersolution I G u := Iff.rfl

@[simp, grind =]
lemma isStationaryHJSubsolution_iff {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} :
    IsStationaryHJSubsolution I H c u ↔ Continuous u ∧ ∀ x₀ : M, ∀ φ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 1 φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
        H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀)) ≤ c := by
  simp [IsStationaryHJSubsolution]

@[simp, grind =]
lemma isStationaryHJSupersolution_iff {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} :
    IsStationaryHJSupersolution I H c u ↔ Continuous u ∧ ∀ x₀ : M, ∀ ψ : M → ℝ,
      ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
        c ≤ H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀)) := by
  simp [IsStationaryHJSupersolution]

@[simp, grind =]
lemma isStationaryHJSolution_iff {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} :
    IsStationaryHJSolution I H c u ↔
      IsStationaryHJSubsolution I H c u ∧ IsStationaryHJSupersolution I H c u := Iff.rfl

/-- Every viscosity subsolution is continuous. -/
lemma IsManifoldHJViscositySubsolution.continuous {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySubsolution I G u) : Continuous u := hu.1

/-- Unpacking the differential inequality of a viscosity subsolution at a local max. -/
lemma IsManifoldHJViscositySubsolution.le_zero {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySubsolution I G u) {x₀ : M} {φ : M → ℝ}
    (hφ : ContMDiffAt I 𝓘(ℝ) 1 φ x₀) (hmax : IsLocalMax (fun x ↦ u x - φ x) x₀) :
    G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀), u x₀) ≤ 0 := hu.2 x₀ φ hφ hmax

/-- Every viscosity supersolution is continuous. -/
lemma IsManifoldHJViscositySupersolution.continuous {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySupersolution I G u) : Continuous u := hu.1

/-- Unpacking the differential inequality of a viscosity supersolution at a local min. -/
lemma IsManifoldHJViscositySupersolution.zero_le {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySupersolution I G u) {x₀ : M} {ψ : M → ℝ}
    (hψ : ContMDiffAt I 𝓘(ℝ) 1 ψ x₀) (hmin : IsLocalMin (fun x ↦ u x - ψ x) x₀) :
    0 ≤ G (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀), u x₀) := hu.2 x₀ ψ hψ hmin

/-- Every viscosity solution is continuous. -/
lemma IsManifoldHJViscositySolution.continuous {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySolution I G u) : Continuous u := hu.1.1

/-- Extracting the viscosity subsolution property from a viscosity solution. -/
lemma IsManifoldHJViscositySolution.subsolution {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySolution I G u) : IsManifoldHJViscositySubsolution I G u := hu.1

/-- Extracting the viscosity supersolution property from a viscosity solution. -/
lemma IsManifoldHJViscositySolution.supersolution {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hu : IsManifoldHJViscositySolution I G u) : IsManifoldHJViscositySupersolution I G u := hu.2

/-- Monotonicity of viscosity subsolutions under `G₁ ≤ G₂`. -/
lemma IsManifoldHJViscositySubsolution.mono {G₁ G₂ : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hG : ∀ p, G₁ p ≤ G₂ p) (hu : IsManifoldHJViscositySubsolution I G₂ u) :
    IsManifoldHJViscositySubsolution I G₁ u :=
  ⟨hu.1, fun x₀ φ hφ h ↦ (hG _).trans (hu.2 x₀ φ hφ h)⟩

/-- Monotonicity of viscosity supersolutions under `G₁ ≤ G₂`. -/
lemma IsManifoldHJViscositySupersolution.mono {G₁ G₂ : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hG : ∀ p, G₁ p ≤ G₂ p) (hu : IsManifoldHJViscositySupersolution I G₁ u) :
    IsManifoldHJViscositySupersolution I G₂ u :=
  ⟨hu.1, fun x₀ ψ hψ h ↦ (hu.2 x₀ ψ hψ h).trans (hG _)⟩

/-- Congruence for `Dynamics.IsManifoldHJViscositySubsolution`. -/
theorem IsManifoldHJViscositySubsolution.congr {G₁ G₂ : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hG : ∀ p, G₁ p = G₂ p) :
    IsManifoldHJViscositySubsolution I G₁ u ↔ IsManifoldHJViscositySubsolution I G₂ u :=
  ⟨fun h ↦ h.mono fun p ↦ (hG p).ge, fun h ↦ h.mono fun p ↦ (hG p).le⟩

/-- Congruence for `Dynamics.IsManifoldHJViscositySupersolution`. -/
theorem IsManifoldHJViscositySupersolution.congr {G₁ G₂ : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hG : ∀ p, G₁ p = G₂ p) :
    IsManifoldHJViscositySupersolution I G₁ u ↔ IsManifoldHJViscositySupersolution I G₂ u :=
  ⟨fun h ↦ h.mono fun p ↦ (hG p).le, fun h ↦ h.mono fun p ↦ (hG p).ge⟩

/-- Congruence for `Dynamics.IsManifoldHJViscositySolution`. -/
theorem IsManifoldHJViscositySolution.congr {G₁ G₂ : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ}
    (hG : ∀ p, G₁ p = G₂ p) :
    IsManifoldHJViscositySolution I G₁ u ↔ IsManifoldHJViscositySolution I G₂ u :=
  and_congr
    (IsManifoldHJViscositySubsolution.congr hG) (IsManifoldHJViscositySupersolution.congr hG)

/-- Pointwise binary maximum of two viscosity subsolutions is a viscosity subsolution. -/
lemma IsManifoldHJViscositySubsolution.sup {G : CotangentBundle I M × ℝ → ℝ} {u v : M → ℝ}
    (hu : IsManifoldHJViscositySubsolution I G u)
    (hv : IsManifoldHJViscositySubsolution I G v) :
    IsManifoldHJViscositySubsolution I G (fun x ↦ max (u x) (v x)) := by
  refine ⟨hu.continuous.max hv.continuous, fun x₀ φ hφ hm ↦ ?_⟩
  rcases le_total (v x₀) (u x₀) with h | h
  · simpa [max_eq_left h] using hu.le_zero hφ <| hm.mono fun x hx ↦ by
      dsimp only at hx ⊢; linarith [le_max_left (u x) (v x), max_eq_left h]
  · simpa [max_eq_right h] using hv.le_zero hφ <| hm.mono fun x hx ↦ by
      dsimp only at hx ⊢; linarith [le_max_right (u x) (v x), max_eq_right h]

/-- Pointwise binary minimum of two viscosity supersolutions is a viscosity supersolution. -/
lemma IsManifoldHJViscositySupersolution.inf {G : CotangentBundle I M × ℝ → ℝ} {u v : M → ℝ}
    (hu : IsManifoldHJViscositySupersolution I G u)
    (hv : IsManifoldHJViscositySupersolution I G v) :
    IsManifoldHJViscositySupersolution I G (fun x ↦ min (u x) (v x)) := by
  refine ⟨hu.continuous.min hv.continuous, fun x₀ ψ hψ hm ↦ ?_⟩
  rcases le_total (u x₀) (v x₀) with h | h
  · simpa [min_eq_left h] using hu.zero_le hψ <| hm.mono fun x hx ↦ by
      dsimp only at hx ⊢; linarith [min_le_left (u x) (v x), min_eq_left h]
  · simpa [min_eq_right h] using hv.zero_le hψ <| hm.mono fun x hx ↦ by
      dsimp only at hx ⊢; linarith [min_le_right (u x) (v x), min_eq_right h]

/-- Identification between `IsStationaryHJSolution` and `IsManifoldHJViscositySolution`. -/
lemma isStationaryHJSolution_iff_isManifoldHJViscositySolution
    {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} : IsStationaryHJSolution I H c u ↔
      IsManifoldHJViscositySolution I (fun p ↦ H p.1 - c) u := Iff.rfl

/-- Joint monotonicity of stationary viscosity subsolutions in `H` and `c`. -/
lemma IsStationaryHJSubsolution.mono {H₁ H₂ : CotangentBundle I M → ℝ} {c₁ c₂ : ℝ} {u : M → ℝ}
    (hH : ∀ z, H₁ z ≤ H₂ z) (hc : c₂ ≤ c₁) (hu : IsStationaryHJSubsolution I H₂ c₂ u) :
    IsStationaryHJSubsolution I H₁ c₁ u :=
  IsManifoldHJViscositySubsolution.mono (fun p ↦ sub_le_sub (hH p.1) hc) hu

/-- Monotonicity of stationary viscosity subsolutions in the Hamiltonian. -/
lemma IsStationaryHJSubsolution.mono_hamiltonian {H₁ H₂ : CotangentBundle I M → ℝ} {c : ℝ}
    {u : M → ℝ} (hH : ∀ z, H₁ z ≤ H₂ z) (hu : IsStationaryHJSubsolution I H₂ c u) :
    IsStationaryHJSubsolution I H₁ c u := hu.mono hH le_rfl

/-- Monotonicity of stationary viscosity subsolutions in the energy level `c`. -/
lemma IsStationaryHJSubsolution.mono_level {H : CotangentBundle I M → ℝ} {c₁ c₂ : ℝ} {u : M → ℝ}
    (hc : c₁ ≤ c₂) (hu : IsStationaryHJSubsolution I H c₁ u) :
    IsStationaryHJSubsolution I H c₂ u := hu.mono (fun _ ↦ le_rfl) hc

/-- Joint monotonicity of stationary viscosity supersolutions in `H` and `c`. -/
lemma IsStationaryHJSupersolution.mono {H₁ H₂ : CotangentBundle I M → ℝ} {c₁ c₂ : ℝ} {u : M → ℝ}
    (hH : ∀ z, H₁ z ≤ H₂ z) (hc : c₁ ≤ c₂) (hu : IsStationaryHJSupersolution I H₁ c₂ u) :
    IsStationaryHJSupersolution I H₂ c₁ u :=
  IsManifoldHJViscositySupersolution.mono (fun p ↦ sub_le_sub (hH p.1) hc) hu

/-- Monotonicity of stationary viscosity supersolutions in the Hamiltonian. -/
lemma IsStationaryHJSupersolution.mono_hamiltonian {H₁ H₂ : CotangentBundle I M → ℝ} {c : ℝ}
    {u : M → ℝ} (hH : ∀ z, H₁ z ≤ H₂ z) (hu : IsStationaryHJSupersolution I H₁ c u) :
    IsStationaryHJSupersolution I H₂ c u := hu.mono hH le_rfl

/-- Monotonicity of stationary viscosity supersolutions in the energy level `c`. -/
lemma IsStationaryHJSupersolution.mono_level {H : CotangentBundle I M → ℝ} {c₁ c₂ : ℝ} {u : M → ℝ}
    (hc : c₂ ≤ c₁) (hu : IsStationaryHJSupersolution I H c₁ u) :
    IsStationaryHJSupersolution I H c₂ u := hu.mono (fun _ ↦ le_rfl) hc

private lemma mk_mfderiv_sub_const_eq {f : M → ℝ} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀)
    (a : ℝ) : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ f x - a) x₀) :
      CotangentBundle I M) = TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) f x₀) := by
  have hc : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ r - a) (f x₀) (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (f x₀)).sub_const a).hasMFDerivAt
  refine CotangentBundle.ext rfl fun v ↦ ?_
  change (mfderiv I 𝓘(ℝ) ((fun r : ℝ ↦ r - a) ∘ f) x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v = _
  rw [(hc.comp x₀ (hf.mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv]; rfl

/-- Constant-shift invariance for stationary viscosity subsolutions. -/
theorem IsStationaryHJSubsolution.add_const {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsStationaryHJSubsolution I H c u) (a : ℝ) :
    IsStationaryHJSubsolution I H c (fun x ↦ u x + a) := by
  refine isStationaryHJSubsolution_iff.mpr ⟨hu.continuous.add continuous_const, fun x₀ φ hφ hm ↦ ?_⟩
  simpa only [mk_mfderiv_sub_const_eq hφ a] using (isStationaryHJSubsolution_iff.mp hu).2 x₀
    (fun x ↦ φ x - a) (hφ.sub contMDiffAt_const) (hm.mono fun _ hx ↦ by dsimp at hx ⊢; linarith)

/-- Constant-shift equivalence for stationary viscosity subsolutions. -/
theorem isStationaryHJSubsolution_add_const_iff {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (a : ℝ) :
    IsStationaryHJSubsolution I H c (fun x ↦ u x + a) ↔ IsStationaryHJSubsolution I H c u :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-a), fun h ↦ h.add_const a⟩

/-- Constant-shift invariance for stationary viscosity supersolutions. -/
theorem IsStationaryHJSupersolution.add_const {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsStationaryHJSupersolution I H c u) (a : ℝ) :
    IsStationaryHJSupersolution I H c (fun x ↦ u x + a) := by
  refine isStationaryHJSupersolution_iff.mpr
    ⟨hu.continuous.add continuous_const, fun x₀ ψ hψ hm ↦ ?_⟩
  simpa only [mk_mfderiv_sub_const_eq hψ a] using (isStationaryHJSupersolution_iff.mp hu).2 x₀
    (fun x ↦ ψ x - a) (hψ.sub contMDiffAt_const) (hm.mono fun _ hx ↦ by dsimp at hx ⊢; linarith)

/-- Constant-shift equivalence for stationary viscosity supersolutions. -/
theorem isStationaryHJSupersolution_add_const_iff {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (a : ℝ) :
    IsStationaryHJSupersolution I H c (fun x ↦ u x + a) ↔ IsStationaryHJSupersolution I H c u :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-a), fun h ↦ h.add_const a⟩

/-- Constant-shift invariance for stationary viscosity solutions. -/
theorem IsStationaryHJSolution.add_const {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (hu : IsStationaryHJSolution I H c u) (a : ℝ) :
    IsStationaryHJSolution I H c (fun x ↦ u x + a) := ⟨hu.1.add_const a, hu.2.add_const a⟩

/-- Constant-shift equivalence for stationary viscosity solutions. -/
theorem isStationaryHJSolution_add_const_iff {H : CotangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ}
    (a : ℝ) : IsStationaryHJSolution I H c (fun x ↦ u x + a) ↔ IsStationaryHJSolution I H c u :=
  and_congr
    (isStationaryHJSubsolution_add_const_iff a) (isStationaryHJSupersolution_add_const_iff a)

/-- Freezing the scalar argument at `ψ : C(M, ℝ)` for subsolutions. -/
theorem isManifoldHJViscositySubsolution_comp_continuous_iff {G : CotangentBundle I M × ℝ → ℝ}
    (ψ : C(M, ℝ)) {u : M → ℝ} : IsManifoldHJViscositySubsolution I (fun p ↦ G (p.1, ψ p.1.proj)) u ↔
      IsStationaryHJSubsolution I (fun z ↦ G (z, ψ z.proj)) 0 u := by
  simp [IsStationaryHJSubsolution]

/-- Freezing the scalar argument at `ψ : C(M, ℝ)` for supersolutions. -/
theorem isManifoldHJViscositySupersolution_comp_continuous_iff {G : CotangentBundle I M × ℝ → ℝ}
    (ψ : C(M, ℝ)) {u : M → ℝ} :
    IsManifoldHJViscositySupersolution I (fun p ↦ G (p.1, ψ p.1.proj)) u ↔
      IsStationaryHJSupersolution I (fun z ↦ G (z, ψ z.proj)) 0 u := by
  simp [IsStationaryHJSupersolution]

/-- Freezing the scalar argument at `ψ : C(M, ℝ)` for viscosity solutions. -/
theorem isManifoldHJViscositySolution_comp_continuous_iff {G : CotangentBundle I M × ℝ → ℝ}
    (ψ : C(M, ℝ)) {u : M → ℝ} : IsManifoldHJViscositySolution I (fun p ↦ G (p.1, ψ p.1.proj)) u ↔
      IsStationaryHJSolution I (fun z ↦ G (z, ψ z.proj)) 0 u := by
  simp [isManifoldHJViscositySolution_iff, isStationaryHJSolution_iff]

/-- Freezing the scalar argument at `u` itself for subsolutions. -/
theorem isManifoldHJViscositySubsolution_frozen_iff {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ} :
    IsManifoldHJViscositySubsolution I G u ↔
      IsStationaryHJSubsolution I (fun z ↦ G (z, u z.proj)) 0 u := by
  simp [IsStationaryHJSubsolution]

/-- Freezing the scalar argument at `u` itself for supersolutions. -/
theorem isManifoldHJViscositySupersolution_frozen_iff
    {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ} : IsManifoldHJViscositySupersolution I G u ↔
      IsStationaryHJSupersolution I (fun z ↦ G (z, u z.proj)) 0 u := by
  simp [IsStationaryHJSupersolution]

/-- Freezing the scalar argument at `u` itself for viscosity solutions. -/
theorem isManifoldHJViscositySolution_frozen_iff {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ} :
    IsManifoldHJViscositySolution I G u ↔
      IsStationaryHJSolution I (fun z ↦ G (z, u z.proj)) 0 u := by
  simp [isManifoldHJViscositySolution_iff, isStationaryHJSolution_iff]

end Predicates

/-! ### Chart quadratic test-function and local neighborhood helpers -/

section ChartHelpers

section CoordNormSq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sum of squared coordinates of `v : E` with respect to `Module.finBasis ℝ E`. -/
noncomputable def coordNormSq (v : E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ((Module.finBasis ℝ E).coord i v) ^ 2

/-- Definitional equality for `Dynamics.coordNormSq`. -/
lemma coordNormSq_def : coordNormSq (E := E) =
    fun v ↦ ∑ i : Fin (Module.finrank ℝ E), ((Module.finBasis ℝ E).coord i v) ^ 2 := rfl

@[simp, grind =]
lemma coordNormSq_apply (v : E) :
    coordNormSq v = ∑ i : Fin (Module.finrank ℝ E), ((Module.finBasis ℝ E).coord i v) ^ 2 := rfl

/-- `Dynamics.coordNormSq` is smooth (`C^∞`) on `E`. -/
lemma coordNormSq_contDiff : ContDiff ℝ ∞ (coordNormSq (E := E)) :=
  ContDiff.sum fun i _ ↦ (((Module.finBasis ℝ E).coord i).toContinuousLinearMap.contDiff).pow 2

/-- `Dynamics.coordNormSq` vanishes at `0`. -/
lemma coordNormSq_zero : coordNormSq (0 : E) = 0 := by simp

/-- `Dynamics.coordNormSq` is nonnegative everywhere. -/
lemma coordNormSq_nonneg (v : E) : 0 ≤ coordNormSq v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `Dynamics.coordNormSq` is strictly positive away from `0`. -/
lemma coordNormSq_pos {v : E} (hv : v ≠ 0) : 0 < coordNormSq v := by
  refine lt_of_le_of_ne (coordNormSq_nonneg v) (Ne.symm fun h0 ↦ hv ?_)
  have hc : ∀ i, (Module.finBasis ℝ E).repr v i = 0 := fun i ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i))
  rw [← (Module.finBasis ℝ E).sum_repr v]; simp [hc]

/-- The Fréchet derivative of `Dynamics.coordNormSq` at `0` is `0`. -/
lemma fderiv_coordNormSq_zero : fderiv ℝ (coordNormSq (E := E)) 0 = 0 :=
  IsLocalMin.fderiv_eq_zero <| Eventually.of_forall fun v ↦ by
    change coordNormSq (0 : E) ≤ coordNormSq v; rw [coordNormSq_zero]; exact coordNormSq_nonneg v

/-- On any sphere `‖v‖ = δ > 0` in finite dimension, `Dynamics.coordNormSq` has a uniform
positive lower bound `m > 0`. -/
lemma exists_pos_forall_sphere_le_coordNormSq {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ v : E, ‖v‖ = δ → m ≤ coordNormSq v := by
  by_cases hnt : Nontrivial E
  · obtain ⟨w, hw⟩ := exists_ne (0 : E); have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) δ).exists_isMinOn ⟨(δ / ‖w‖) • w, by
      simp [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hwn.le), div_mul_cancel₀ _ hwn.ne']⟩
      coordNormSq_contDiff.continuous.continuousOn
    exact ⟨coordNormSq v₀, coordNormSq_pos (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hv₀).trans_ne hδ.ne')), fun v hv ↦ hmin (by simpa)⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact ⟨1, zero_lt_one, fun v hv ↦ by
      exfalso; rw [Subsingleton.elim v 0, norm_zero] at hv; exact hδ.ne hv⟩

end CoordNormSq

section ChartTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- The chart-quadratic perturbation `x ↦ coordNormSq (extChartAt I x₀ x - extChartAt I x₀ x₀)`
is `C¹` at `x₀` with vanishing manifold derivative at `x₀`. -/
lemma chartQuad_contMDiffAt_and_mfderiv_zero [FiniteDimensional ℝ E] (x₀ : M) :
    ContMDiffAt I 𝓘(ℝ) 1 (fun x : M ↦ coordNormSq (extChartAt I x₀ x - extChartAt I x₀ x₀)) x₀ ∧
      (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ)
        (fun x : M ↦ coordNormSq (extChartAt I x₀ x - extChartAt I x₀ x₀)) x₀) :
          CotangentBundle I M).snd = 0 := by
  let q : M → E := fun x ↦ extChartAt I x₀ x - extChartAt I x₀ x₀
  have hq : ContMDiffAt I 𝓘(ℝ, E) 1 q x₀ := contMDiffAt_extChartAt.sub contMDiffAt_const
  have hc : ContDiff ℝ 1 (coordNormSq (E := E)) := coordNormSq_contDiff.of_le (by simp)
  refine ⟨hc.contDiffAt.contMDiffAt.comp x₀ hq, ?_⟩
  have hfd : HasFDerivAt (coordNormSq (E := E)) (0 : E →L[ℝ] ℝ) (q x₀) := by
    rw [show q x₀ = 0 from sub_self _, ← fderiv_coordNormSq_zero]
    exact (hc.differentiable one_ne_zero 0).hasFDerivAt
  ext v; change (mfderiv I 𝓘(ℝ) (coordNormSq ∘ q) x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v = 0
  rw [(hfd.hasMFDerivAt.comp x₀ (hq.mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv]; rfl

/-- If `f` and `g` are `C¹` at `x₀` and `mfderiv (f - g) x₀ = 0` in `T*_{x₀} M`, then their
cotangent vectors at `x₀` agree. -/
lemma mk_mfderiv_eq_of_sub_eq_const {f g : M → ℝ} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀) (hg : ContMDiffAt I 𝓘(ℝ) 1 g x₀)
    (hmf : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ f x - g x) x₀) :
      CotangentBundle I M).snd = 0) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) f x₀) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) g x₀) := by
  have hsub := mfderiv_sub (hf.mdifferentiableAt one_ne_zero) (hg.mdifferentiableAt one_ne_zero)
  change mfderiv I 𝓘(ℝ) (fun x ↦ f x - g x) x₀ = _ at hsub
  exact CotangentBundle.ext rfl fun v ↦ congrArg (fun L ↦ L v)
    (sub_eq_zero.mp (hsub.symm.trans (hmf : mfderiv I 𝓘(ℝ) (fun x ↦ f x - g x) x₀ = 0)))

private lemma continuousAt_mk_mfderiv [I.Boundaryless] [IsManifold I 1 M]
    {φ : M → ℝ} {x₀ : M} (hφ : ContMDiffAt I 𝓘(ℝ) 1 φ x₀) :
    ContinuousAt (fun y : M ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) y (mfderiv I 𝓘(ℝ) φ y) : CotangentBundle I M)) x₀ := by
  let T := trivializationAt E (TangentSpace I) x₀; have hφ_cd := hφ.contDiffAt_comp_extChartAt_symm
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id,
    ((hφ_cd.continuousAt_fderiv one_ne_zero).comp (continuousAt_extChartAt x₀)).congr ?_⟩
  filter_upwards [chart_source_mem_nhds H_mod x₀, (continuousAt_extChartAt x₀).eventually
    ((hφ_cd.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero)] with y hy hdy
  have hmf : mfderiv I 𝓘(ℝ) φ y =
      fderiv ℝ (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) ∘L T.continuousLinearMapAt ℝ y := by
    have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
      (by rwa [extChartAt_source]) hdy
    rwa [← TangentBundle.continuousLinearMapAt_trivializationAt hy] at h1
  rw [hmf]; ext v; simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  change _ = ((Trivial.trivialization M ℝ).continuousLinearMapAt ℝ y ∘L (fderiv ℝ
    (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) ∘L T.continuousLinearMapAt ℝ y) ∘L
      T.symmL ℝ y) v
  simp [T.continuousLinearMapAt_symmL (by simpa [T] using hy)]

/-- If `G : CotangentBundle I M × ℝ → ℝ` is continuous and `φ` is `C¹` at `x₀`, then
`(y, r) ↦ G ((y, mfderiv I 𝓘(ℝ) φ y), r)` is continuous at `(x₀, r₀)`. -/
lemma continuousAt_comp_mk_mfderiv [I.Boundaryless] [IsManifold I 1 M]
    {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G) {φ : M → ℝ} {x₀ : M} {r₀ : ℝ}
    (hφ : ContMDiffAt I 𝓘(ℝ) 1 φ x₀) : ContinuousAt
      (fun p : M × ℝ ↦ G (TotalSpace.mk' (E →L[ℝ] ℝ) p.1 (mfderiv I 𝓘(ℝ) φ p.1), p.2))
      (x₀, r₀) :=
  hG.continuousAt.comp (((continuousAt_mk_mfderiv (I := I) hφ).comp
    (continuousAt_fst : ContinuousAt Prod.fst (x₀, r₀))).prodMk continuousAt_snd)

/-- Every neighborhood `s ∈ 𝓝 x₀` contains the chart-inverse image of a closed coordinate ball
`closedBall (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target` with `δ > 0`. -/
lemma exists_compact_chart_ball [I.Boundaryless] (x₀ : M) {s : Set M} (hs : s ∈ 𝓝 x₀) :
    ∃ δ > 0, closedBall (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target ∧
      (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) δ ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp <| inter_mem
    ((isOpen_extChartAt_target (I := I) x₀).mem_nhds (mem_extChartAt_target x₀))
    ((continuousAt_extChartAt_symm (I := I) x₀).preimage_mem_nhds (by simpa using hs))
  refine ⟨r / 2, half_pos hr,
    (closedBall_subset_ball (half_lt_self hr)).trans (hsub.trans inter_subset_left),
    fun _ ⟨_, hq, h⟩ ↦ h ▸ (hsub ((closedBall_subset_ball (half_lt_self hr)) hq)).2⟩

/-- The chart-inverse image of an open coordinate ball around `extChartAt I x₀ x₀` is a
neighborhood of every interior point `(extChartAt I x₀).symm v_y`. -/
lemma image_ball_mem_nhds (x₀ : M) {δ : ℝ} {v_y : E}
    (hcb_target : closedBall (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target)
    (hv_y_cb : v_y ∈ closedBall (extChartAt I x₀ x₀) δ)
    (hv_y_ball : v_y ∈ ball (extChartAt I x₀ x₀) δ)
    (hy_src : (extChartAt I x₀).symm v_y ∈ (chartAt H_mod x₀).source) :
    (extChartAt I x₀).symm '' ball (extChartAt I x₀ x₀) δ ∈ 𝓝 ((extChartAt I x₀).symm v_y) := by
  have hy_ext : (extChartAt I x₀).symm v_y ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source] using hy_src
  have hball_nhds : ball (extChartAt I x₀ x₀) δ ∈
      𝓝 (extChartAt I x₀ ((extChartAt I x₀).symm v_y)) := by
    rw [(extChartAt I x₀).right_inv (hcb_target hv_y_cb)]; exact isOpen_ball.mem_nhds hv_y_ball
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy_ext,
    (continuousAt_extChartAt' hy_ext).preimage_mem_nhds hball_nhds] with z hz_src hz_ball
  exact ⟨extChartAt I x₀ z, hz_ball, (extChartAt I x₀).left_inv hz_src⟩

private noncomputable def negCotangent (z : CotangentBundle I M) : CotangentBundle I M :=
  TotalSpace.mk' (E →L[ℝ] ℝ) z.proj ((-1 : ℝ) • z.snd)

private lemma continuous_negCotangent [IsManifold I 1 M] :
    Continuous (negCotangent (I := I) (M := M)) :=
  (continuous_const (y := (-1 : ℝ))).smul_totalSpace continuous_id

private lemma isManifoldHJViscositySupersolution_iff_neg
    {G : CotangentBundle I M × ℝ → ℝ} {u : M → ℝ} : IsManifoldHJViscositySupersolution I G u ↔
      IsManifoldHJViscositySubsolution I (fun p ↦ -G (negCotangent p.1, -p.2)) (-u) := by
  have hmfn : ∀ (f : M → ℝ) (x : M), TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) (-f) x) =
      negCotangent (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) f x)) := fun f x ↦
    CotangentBundle.ext rfl fun v ↦ by
      change (mfderiv I 𝓘(ℝ) (-f) x : TangentSpace I x →L[ℝ] ℝ) v =
        ((-1 : ℝ) • mfderiv I 𝓘(ℝ) f x) v
      rw [mfderiv_neg, neg_one_smul]; rfl
  refine ⟨fun ⟨hu, hsup⟩ ↦ ⟨hu.neg, fun x₀ φ hφ hm ↦ ?_⟩,
      fun ⟨hu, hsub⟩ ↦ ⟨by simpa only [neg_neg] using hu.neg, fun x₀ ψ hψ hm ↦ ?_⟩⟩
  · have h0 := hsup x₀ (-φ) hφ.neg (hm.mono fun _ hx ↦ by dsimp at hx ⊢; linarith)
    rw [hmfn φ x₀] at h0; dsimp only [Pi.neg_apply]; rw [neg_neg]; linarith
  · have h0 := hsub x₀ (-ψ) hψ.neg (hm.mono fun _ hx ↦ by dsimp at hx ⊢; linarith)
    have hinv : negCotangent (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (-ψ) x₀)) =
        TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀) := by
      rw [hmfn ψ x₀]; refine CotangentBundle.ext rfl fun v ↦ ?_
      let L : TangentSpace I x₀ →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) ψ x₀
      change ((-1 : ℝ) • ((-1 : ℝ) • L)) v = L v; simp
    dsimp only [Pi.neg_apply] at h0; rw [hinv, neg_neg] at h0; linarith

end ChartTools

end ChartHelpers

/-! ### Classical `C¹` characterization and nontrivial witnesses -/

section ClassicalAndWitnesses

section Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]

private lemma mfderiv_eq_zero_of_isLocalMax {f : M → ℝ} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x₀) (hmax : IsLocalMax f x₀) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) f x₀) : CotangentBundle I M).snd = 0 := by
  have ht : Tendsto (extChartAt I x₀).symm (𝓝 (extChartAt I x₀ x₀)) (𝓝 x₀) := by
    simpa only [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] using
      (continuousAt_extChartAt_symm (I := I) x₀).tendsto
  have hcomp : IsLocalMax (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) :=
    (ht.eventually hmax).mono fun y hy ↦ by
      dsimp only [Function.comp_apply]; rwa [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
    (mem_extChartAt_source x₀) (hf.contDiffAt_comp_extChartAt_symm.differentiableAt one_ne_zero)
  ext v; change (mfderiv I 𝓘(ℝ) f x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v = 0
  rw [hmf, hcomp.fderiv_eq_zero]; rfl

/-- A `C¹` function `φ` is a viscosity subsolution of `G (x, d_x u, u x) = 0` iff
`G (x, d_x φ, φ x) ≤ 0` pointwise. -/
theorem isManifoldHJViscositySubsolution_iff_of_contMDiff
    {G : CotangentBundle I M × ℝ → ℝ} {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    IsManifoldHJViscositySubsolution I G φ ↔
      ∀ x : M, G (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x), φ x) ≤ 0 := by
  refine ⟨fun h x ↦ h.le_zero (hφ x) (Eventually.of_forall fun _ ↦ by simp), fun hpt ↦
    ⟨hφ.continuous, fun x₀ ψ hψ hm ↦ ?_⟩⟩
  rw [← mk_mfderiv_eq_of_sub_eq_const (hφ x₀) hψ
    (mfderiv_eq_zero_of_isLocalMax ((hφ x₀).sub hψ) hm)]; exact hpt x₀

/-- A `C¹` function `ψ` is a viscosity supersolution of `G (x, d_x u, u x) = 0` iff
`0 ≤ G (x, d_x ψ, ψ x)` pointwise. -/
theorem isManifoldHJViscositySupersolution_iff_of_contMDiff
    {G : CotangentBundle I M × ℝ → ℝ} {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) :
    IsManifoldHJViscositySupersolution I G ψ ↔
      ∀ x : M, 0 ≤ G (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) ψ x), ψ x) := by
  refine ⟨fun h x ↦ h.zero_le (hψ x) (Eventually.of_forall fun _ ↦ by simp), fun hpt ↦
    ⟨hψ.continuous, fun x₀ φ hφ hm ↦ ?_⟩⟩
  rw [mk_mfderiv_eq_of_sub_eq_const hφ (hψ x₀) (mfderiv_eq_zero_of_isLocalMax (hφ.sub (hψ x₀))
    (hm.mono fun _ hy ↦ by dsimp at hy ⊢; linarith))]; exact hpt x₀

/-- A `C¹` function `φ` is a viscosity solution of `G (x, d_x u, u x) = 0` iff
`G (x, d_x φ, φ x) = 0` pointwise. -/
theorem isManifoldHJViscositySolution_iff_of_contMDiff
    {G : CotangentBundle I M × ℝ → ℝ} {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    IsManifoldHJViscositySolution I G φ ↔
      ∀ x : M, G (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x), φ x) = 0 := by
  rw [isManifoldHJViscositySolution_iff, isManifoldHJViscositySubsolution_iff_of_contMDiff hφ,
    isManifoldHJViscositySupersolution_iff_of_contMDiff hφ]
  exact ⟨fun ⟨h1, h2⟩ x ↦ le_antisymm (h1 x) (h2 x), fun h ↦ ⟨fun x ↦ (h x).le, fun x ↦ (h x).ge⟩⟩

/-- A `C¹` function `φ` is a stationary viscosity subsolution of `H (x, d_x u) = c` iff
`H (x, d_x φ) ≤ c` pointwise. -/
theorem isStationaryHJSubsolution_iff_of_contMDiff {H : CotangentBundle I M → ℝ} {c : ℝ}
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) : IsStationaryHJSubsolution I H c φ ↔
      ∀ x : M, H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x)) ≤ c := by
  simp only [IsStationaryHJSubsolution, isManifoldHJViscositySubsolution_iff_of_contMDiff hφ,
    sub_nonpos]

/-- A `C¹` function `ψ` is a stationary viscosity supersolution of `H (x, d_x u) = c` iff
`c ≤ H (x, d_x ψ)` pointwise. -/
theorem isStationaryHJSupersolution_iff_of_contMDiff {H : CotangentBundle I M → ℝ} {c : ℝ}
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) : IsStationaryHJSupersolution I H c ψ ↔
      ∀ x : M, c ≤ H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) ψ x)) := by
  simp only [IsStationaryHJSupersolution, isManifoldHJViscositySupersolution_iff_of_contMDiff hψ,
    sub_nonneg]

/-- A `C¹` function `φ` is a stationary viscosity solution of `H (x, d_x u) = c` iff
`H (x, d_x φ) = c` pointwise. -/
theorem isStationaryHJSolution_iff_of_contMDiff {H : CotangentBundle I M → ℝ} {c : ℝ}
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) : IsStationaryHJSolution I H c φ ↔
      ∀ x : M, H (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) φ x)) = c := by
  simp only [IsStationaryHJSolution, isStationaryHJSubsolution_iff_of_contMDiff hφ,
    isStationaryHJSupersolution_iff_of_contMDiff hφ]
  exact ⟨fun ⟨h1, h2⟩ x ↦ le_antisymm (h1 x) (h2 x), fun h ↦ ⟨fun x ↦ (h x).le, fun x ↦ (h x).ge⟩⟩

end Classical

section Witnesses

private lemma mfderiv_const_real_apply_eq_zero (c x : ℝ) :
    (TotalSpace.mk' (ℝ →L[ℝ] ℝ) x (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ c) x) :
      CotangentBundle 𝓘(ℝ) ℝ).snd 1 = 0 := by
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ c) x : TangentSpace 𝓘(ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ) c)
    (1 : ℝ) = (0 : ℝ); rw [(hasMFDerivAt_const c x).mfderiv]; rfl

/-- Positive and negative witnesses on `ℝ` for general manifold Hamilton–Jacobi viscosity
predicates `G ((x, p), r) = r + (p 1) ^ 2`. -/
theorem exists_isManifoldHJViscositySolution_and_not :
    ∃ u₁ u₂ u₃ : ℝ → ℝ,
      IsManifoldHJViscositySolution 𝓘(ℝ) (fun p ↦ p.2 + (p.1.snd 1) ^ 2) u₁ ∧
      ¬ IsManifoldHJViscositySubsolution 𝓘(ℝ) (fun p ↦ p.2 + (p.1.snd 1) ^ 2) u₂ ∧
      ¬ IsManifoldHJViscositySupersolution 𝓘(ℝ) (fun p ↦ p.2 + (p.1.snd 1) ^ 2) u₃ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -1, ?_, ?_, ?_⟩
  · rw [isManifoldHJViscositySolution_iff_of_contMDiff contMDiff_const]; intro x
    have h0 := mfderiv_const_real_apply_eq_zero 0 x
    change (0 : ℝ) + ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) x
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ (0 : ℝ)) x) : CotangentBundle 𝓘(ℝ) ℝ).snd 1) ^ 2 = 0
    rw [h0]; ring
  · rw [isManifoldHJViscositySubsolution_iff_of_contMDiff contMDiff_const]; push Not; refine ⟨0, ?_⟩
    have h0 := mfderiv_const_real_apply_eq_zero 1 0
    change (0 : ℝ) < (1 : ℝ) + ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ (1 : ℝ)) 0) : CotangentBundle 𝓘(ℝ) ℝ).snd 1) ^ 2
    rw [h0]; norm_num
  · rw [isManifoldHJViscositySupersolution_iff_of_contMDiff contMDiff_const]
    push Not; refine ⟨0, ?_⟩; have h0 := mfderiv_const_real_apply_eq_zero (-1) 0
    change (-1 : ℝ) + ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ (-1 : ℝ)) 0) : CotangentBundle 𝓘(ℝ) ℝ).snd 1) ^ 2 < 0
    rw [h0]; norm_num

/-- Positive and negative witnesses on `ℝ` for stationary Hamilton–Jacobi viscosity predicates
`H (x, p) = (p 1) ^ 2`. -/
theorem exists_isStationaryHJSolution_and_not :
    ∃ u₁ u₂ : ℝ → ℝ,
      IsStationaryHJSolution 𝓘(ℝ) (fun z ↦ (z.snd 1) ^ 2) 0 u₁ ∧
      ¬ IsStationaryHJSubsolution 𝓘(ℝ) (fun z ↦ (z.snd 1) ^ 2) 0 u₂ ∧
      ¬ IsStationaryHJSupersolution 𝓘(ℝ) (fun z ↦ (z.snd 1) ^ 2) 1 u₁ := by
  refine ⟨fun _ ↦ 0, id, ?_, ?_, ?_⟩
  · rw [isStationaryHJSolution_iff_of_contMDiff contMDiff_const]; intro x
    have h0 := mfderiv_const_real_apply_eq_zero 0 x
    change ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) x (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ (0 : ℝ)) x) :
      CotangentBundle 𝓘(ℝ) ℝ).snd 1) ^ 2 = 0; rw [h0]; ring
  · rw [isStationaryHJSubsolution_iff_of_contMDiff contMDiff_id]; push Not; refine ⟨0, ?_⟩
    have hid : (TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) id (0 : ℝ)) :
        CotangentBundle 𝓘(ℝ) ℝ).snd 1 = 1 := by
      change (mfderiv 𝓘(ℝ) 𝓘(ℝ) id (0 : ℝ) :
        TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace 𝓘(ℝ) (0 : ℝ)) (1 : ℝ) = (1 : ℝ)
      rw [(hasMFDerivAt_id (I := 𝓘(ℝ)) (0 : ℝ)).mfderiv]; rfl
    change (0 : ℝ) < ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) id (0 : ℝ)) :
      CotangentBundle 𝓘(ℝ) ℝ).snd 1) ^ 2; rw [hid]; norm_num
  · rw [isStationaryHJSupersolution_iff_of_contMDiff contMDiff_const]; push Not; refine ⟨0, ?_⟩
    have h0 := mfderiv_const_real_apply_eq_zero 0 0
    change ((TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun _ : ℝ ↦ (0 : ℝ)) 0) :
      CotangentBundle 𝓘(ℝ) ℝ).snd 1) ^ 2 < 1; rw [h0]; norm_num

end Witnesses

end ClassicalAndWitnesses

/-! ### Local Euclidean Lipschitz regularity and smooth chart pullback -/

section LocalEuclideanLipschitz

private lemma quartic_step_of_ball_subsol {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {v : F → ℝ} {q₀ : F} {R K B₀ : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hv_cont : ContinuousOn v (closedBall q₀ R)) (hv_bdd : ∀ q ∈ closedBall q₀ R, |v q| ≤ B₀)
    (hv_sub : ∀ q ∈ ball q₀ R, ∀ φ : F → ℝ, ContDiff ℝ 1 φ →
      IsLocalMax (fun z ↦ v z - φ z) q → ‖fderiv ℝ φ q‖ ≤ K)
    {x y : F} (hx : x ∈ ball q₀ (R / 4)) (hy : y ∈ ball q₀ (R / 4)) {K' : ℝ} (hK' : K < K') :
    v y - v x ≤ K' * ‖y - x‖ + (64 * (2 * B₀ + 1) / R ^ 4 / 4) * ‖y - x‖ ^ 4 := by
  set M_b := 64 * (2 * B₀ + 1) / R ^ 4; have hK'0 : 0 < K' := hK.trans hK'
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hv_bdd q₀ (mem_closedBall_self hR.le))
  have hMb : 0 < M_b := by positivity
  have hd : 0 < K' ^ 2 - K ^ 2 := by nlinarith
  set C := K / Real.sqrt (K' ^ 2 - K ^ 2); have hC0 : 0 ≤ C := div_nonneg hK.le (Real.sqrt_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hvδ⟩ := Metric.continuousWithinAt_iff.mp
    (hv_cont.continuousWithinAt (ball_subset_closedBall (ball_subset_ball (by linarith) hx)))
    (ε / 2) (by positivity)
  set η := min (min (R / 4) (ε / (2 * K'))) (δ / (2 * (C + 1)))
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let φ : F → ℝ := fun q ↦ K' * Real.sqrt (‖q - x‖ ^ 2 + η ^ 2) + (M_b / 4) * (‖q - x‖ ^ 2) ^ 2
  have hφ_cd : ContDiff ℝ 1 φ :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ |>.comp (contDiff_id.sub contDiff_const)
      |>.add contDiff_const).sqrt fun q ↦ (by positivity : 0 < ‖q - x‖ ^ 2 + η ^ 2).ne')).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ |>.comp (contDiff_id.sub contDiff_const)).pow 2))
  have hcb_sub : closedBall x (R / 2) ⊆ closedBall q₀ R := fun q hq ↦ by
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    have hx' : ‖x - q₀‖ < R / 4 := by simpa [mem_ball, dist_eq_norm] using hx
    linarith [norm_add_le (q - x) (x - q₀), show ‖q - q₀‖ = ‖(q - x) + (x - q₀)‖ by abel_nf]
  obtain ⟨x_s, hx_s_mem, hx_s_max⟩ := (isCompact_closedBall x (R / 2)).exists_isMaxOn
    ⟨x, mem_closedBall_self (by positivity)⟩
    ((hv_cont.mono hcb_sub).sub hφ_cd.continuous.continuousOn)
  have hxs_in_ball : x_s ∈ ball x (R / 2) := by
    rw [mem_ball]; refine lt_of_le_of_ne (mem_closedBall.mp hx_s_mem) fun heq ↦ ?_
    rw [dist_eq_norm] at heq
    have hmax0 : v x - φ x ≤ v x_s - φ x_s := hx_s_max (mem_closedBall_self (by positivity))
    have hφx : φ x = K' * η := by simp [φ, Real.sqrt_sq hη.le]
    have h1 : K' * η ≤ K' * Real.sqrt ((R / 2) ^ 2 + η ^ 2) := mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (R / 2)])) hK'0.le
    have h2 : (M_b / 4) * ((R / 2) ^ 2) ^ 2 = 2 * B₀ + 1 := by
      dsimp only [M_b]; field_simp [hR.ne']; ring
    have hφxs : K' * η + (2 * B₀ + 1) ≤ φ x_s := by dsimp only [φ]; rw [heq]; linarith
    linarith [(abs_le.mp (hv_bdd x (hcb_sub (mem_closedBall_self (by positivity))))).1,
      (abs_le.mp (hv_bdd x_s (hcb_sub hx_s_mem))).2]
  have hxs_in_big : x_s ∈ ball q₀ R := by
    rw [mem_ball, dist_eq_norm] at hx hxs_in_ball ⊢
    linarith [norm_add_le (x_s - x) (x - q₀), show ‖x_s - q₀‖ = ‖(x_s - x) + (x - q₀)‖ by abel_nf]
  have hloc : IsLocalMax (fun q ↦ v q - φ q) x_s := Filter.mem_of_superset
    (isOpen_ball.mem_nhds hxs_in_ball) fun _ hq ↦ hx_s_max (ball_subset_closedBall hq)
  have hs : 0 < ‖x_s - x‖ ^ 2 + η ^ 2 := by positivity
  have hfd_xs : fderiv ℝ φ x_s =
      (K' / Real.sqrt (‖x_s - x‖ ^ 2 + η ^ 2) + M_b * ‖x_s - x‖ ^ 2) • innerSL ℝ (x_s - x) := by
    have hsq : HasFDerivAt (fun q : F ↦ ‖q - x‖ ^ 2) (2 • innerSL ℝ (x_s - x)) x_s := by
      simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq (x_s - x)).hasFDerivAt.comp x_s
        ((hasFDerivAt_id x_s).sub_const x)
    have hrt := ((Real.hasStrictDerivAt_sqrt hs.ne').hasDerivAt.comp_hasFDerivAt x_s
      (hsq.add_const (η ^ 2))).const_mul K'
    have hqt : HasFDerivAt (fun q : F ↦ (M_b / 4) * (‖q - x‖ ^ 2) ^ 2)
        ((M_b / 4) • ((2 * ‖x_s - x‖ ^ 2) • (2 • innerSL ℝ (x_s - x)))) x_s :=
      ((hsq.pow 2).const_mul (M_b / 4)).congr_fderiv (by
        ext w; simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, smul_eq_mul]; ring)
    have hfd_φ : HasFDerivAt φ _ x_s := hrt.add hqt
    rw [hfd_φ.fderiv]; ext w
    simp only [add_apply, smul_apply, two_smul, innerSL_apply_apply, smul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr hs).ne']; ring
  have hgn := hv_sub x_s hxs_in_big φ hφ_cd hloc
  rw [hfd_xs, norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm] at hgn
  have hgn' : K' * ‖x_s - x‖ ≤ K * Real.sqrt (‖x_s - x‖ ^ 2 + η ^ 2) := by
    rw [← div_le_iff₀ (Real.sqrt_pos.mpr hs), ← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right
      (by linarith [mul_nonneg hMb.le (sq_nonneg ‖x_s - x‖)]) (norm_nonneg _)).trans hgn
  have hsq := pow_le_pow_left₀ (by positivity) hgn' 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hs.le] at hsq
  have hxs_dist : ‖x_s - x‖ ≤ C * η := by
    have : ‖x_s - x‖ ^ 2 ≤ (C * η) ^ 2 := by
      rw [show (C * η) ^ 2 = K ^ 2 * η ^ 2 / (K' ^ 2 - K ^ 2) by
        dsimp only [C]; rw [mul_pow, div_pow, Real.sq_sqrt hd.le]; ring, le_div_iff₀ hd]; linarith
    nlinarith [norm_nonneg (x_s - x), mul_nonneg hC0 hη.le]
  have hdist_δ : dist x_s x < δ := by
    have h2 : C * η ≤ δ / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0).trans <| by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [hδ.le]
    rw [dist_eq_norm]; linarith
  have hvy : v y - φ y ≤ v x_s - φ x_s := hx_s_max (ball_subset_closedBall (by
    rw [mem_ball, dist_eq_norm] at hx hy ⊢
    linarith [norm_sub_le (y - q₀) (x - q₀), show ‖y - x‖ = ‖(y - q₀) - (x - q₀)‖ by abel_nf]))
  have hK'η : K' * η ≤ ε / 2 := (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (min_le_right _ _)) hK'0.le).trans_eq (by field_simp [hK'0.ne'])
  have hrt : Real.sqrt (‖y - x‖ ^ 2 + η ^ 2) ≤ ‖y - x‖ + η :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (y - x), hη.le]⟩
  have hφy : φ y ≤ K' * ‖y - x‖ + K' * η + (M_b / 4) * ‖y - x‖ ^ 4 := by
    dsimp only [φ]; rw [show (‖y - x‖ ^ 2) ^ 2 = ‖y - x‖ ^ 4 by ring]; nlinarith [hK'0]
  have hvx_close : |v x_s - v x| < ε / 2 := by
    simpa only [Real.dist_eq] using hvδ (hcb_sub hx_s_mem) hdist_δ
  have hφxs_nn : 0 ≤ φ x_s := by dsimp only [φ]; positivity
  linarith [(abs_lt.mp hvx_close).2]

private lemma lipschitzOnWith_ball_of_subsol_norm_bound {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {v : F → ℝ} {q₀ : F} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hv_cont : ContinuousOn v (closedBall q₀ R))
    (hv_sub : ∀ q ∈ ball q₀ R, ∀ φ : F → ℝ, ContDiff ℝ 1 φ →
      IsLocalMax (fun z ↦ v z - φ z) q → ‖fderiv ℝ φ q‖ ≤ K) :
    LipschitzOnWith K.toNNReal v (ball q₀ (R / 4)) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall q₀ R).bddAbove_image hv_cont.norm
  set B₀ := max B 0; set M_b := 64 * (2 * B₀ + 1) / R ^ 4
  have hv_bdd : ∀ q ∈ closedBall q₀ R, |v q| ≤ B₀ :=
    fun q hq ↦ (hB ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  have hseg : ∀ x ∈ ball q₀ (R / 4), ∀ y ∈ ball q₀ (R / 4), v y - v x ≤ K * ‖y - x‖ := by
    intro x hx y hy
    suffices hstrict : ∀ K' : ℝ, K < K' → v y - v x ≤ K' * ‖y - x‖ by
      rcases eq_or_ne y x with rfl | hne
      · simp
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hpos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hne
        simpa [add_mul, div_mul_cancel₀ _ hpos.ne'] using
          hstrict (K + ε / ‖y - x‖) (by linarith [div_pos hε hpos])
    intro K' hK'; let pt : ℕ → ℕ → F := fun n k ↦ x + ((k : ℝ) / (n + 1 : ℝ)) • (y - x)
    have hpt_mem : ∀ n k : ℕ, k ≤ n + 1 → pt n k ∈ ball q₀ (R / 4) := fun n k hk ↦ by
      have ht1 : (k : ℝ) / (n + 1 : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      rw [show pt n k = (1 - (k : ℝ) / (n + 1 : ℝ)) • x + ((k : ℝ) / (n + 1 : ℝ)) • y by
        dsimp only [pt]; rw [sub_smul, one_smul, smul_sub]; abel]
      exact convex_ball q₀ (R / 4) hx hy (sub_nonneg.mpr ht1) (by positivity) (by ring)
    have htel : ∀ n : ℕ, v y - v x ≤ K' * ‖y - x‖ + (M_b / 4) * ‖y - x‖ ^ 4 / ((n : ℝ) + 1) := by
      intro n; have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsum_v : ∑ k ∈ Finset.range (n + 1), (v (pt n (k + 1)) - v (pt n k)) = v y - v x := by
        rw [Finset.sum_range_sub (fun k ↦ v (pt n k))]
        simp [pt, show (n + 1 : ℝ) / (n + 1 : ℝ) = 1 from div_self hn_pos.ne']
      have hsum_le := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (n + 1)) ↦ by
        have hk_lt : k < n + 1 := Finset.mem_range.mp hk
        have hdiff : pt n (k + 1) - pt n k = (1 / ((n : ℝ) + 1)) • (y - x) := by
          dsimp only [pt]; rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1; push_cast; field_simp [hn_pos.ne']; ring
        have hnorm_d : ‖pt n (k + 1) - pt n k‖ = ‖y - x‖ / ((n : ℝ) + 1) := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        simpa only [hnorm_d] using quartic_step_of_ball_subsol hR hK hv_cont hv_bdd hv_sub
          (hpt_mem n k hk_lt.le) (hpt_mem n (k + 1) hk_lt) hK'
      rw [hsum_v, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        show ((n : ℝ) + 1) * (K' * (‖y - x‖ / ((n : ℝ) + 1)) + (M_b / 4) *
          (‖y - x‖ / ((n : ℝ) + 1)) ^ 4) = K' * ‖y - x‖ + (M_b / 4) * ‖y - x‖ ^ 4 /
          ((n : ℝ) + 1) ^ 3 by field_simp [hn_pos.ne']] at hsum_le
      exact hsum_le.trans (add_le_add_right
        (div_le_div_of_nonneg_left (by positivity) hn_pos (le_self_pow₀ hn1 (by norm_num))) _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((M_b / 4) * ‖y - x‖ ^ 4 / ε)
    have hdiv_lt : (M_b / 4) * ‖y - x‖ ^ 4 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hm := mul_lt_mul_of_pos_right (by linarith : (M_b / 4) * ‖y - x‖ ^ 4 / ε < n + 1) hε
      rw [div_mul_cancel₀ _ hε.ne'] at hm; linarith
    linarith [htel n]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK.le]
  exact abs_sub_le_iff.mpr ⟨hseg y hy x hx, by simpa only [norm_sub_rev] using hseg x hx y hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]

private noncomputable def chartToTangent (x₀ y : M) : TangentSpace I x₀ :=
  (trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀ (extChartAt I x₀ y)

private noncomputable def tangentToChart (x₀ : M) (q : TangentSpace I x₀) : M :=
  (extChartAt I x₀).symm ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ q)

private lemma tangentToChart_chartToTangent_self (x₀ : M) :
    tangentToChart (I := I) x₀ (chartToTangent (I := I) x₀ x₀) = x₀ := by
  dsimp only [tangentToChart, chartToTangent]
  rw [(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_symmL
    (FiberBundle.mem_baseSet_trivializationAt' x₀)]
  exact (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)

private lemma chartToTangent_tangentToChart {x₀ : M} {q : TangentSpace I x₀}
    (hq : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ q ∈
      (extChartAt I x₀).target) :
    chartToTangent (I := I) x₀ (tangentToChart (I := I) x₀ q) = q := by
  dsimp only [chartToTangent, tangentToChart]; rw [(extChartAt I x₀).right_inv hq]
  exact (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt
    (FiberBundle.mem_baseSet_trivializationAt' x₀) q

private lemma isLocalMax_comp_chartToTangent {x₀ : M} {q : TangentSpace I x₀}
    {u : M → ℝ} {φ : TangentSpace I x₀ → ℝ}
    (hq_tgt : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ q ∈
      (extChartAt I x₀).target) (hy_src : tangentToChart (I := I) x₀ q ∈ (chartAt H_mod x₀).source)
    (hmax : IsLocalMax (fun z ↦ (u ∘ tangentToChart (I := I) x₀) z - φ z) q) : IsLocalMax
      (fun y ↦ u y - (φ ∘ chartToTangent (I := I) x₀) y) (tangentToChart (I := I) x₀ q) := by
  let T := trivializationAt E (TangentSpace I) x₀; have hΦ_q := chartToTangent_tangentToChart hq_tgt
  have ht0 : Tendsto (chartToTangent (I := I) x₀) (𝓝 (tangentToChart (I := I) x₀ q)) (𝓝 q) := by
    have h1 := ((T.symmL ℝ x₀).continuous.continuousAt.comp
      (continuousAt_extChartAt' (I := I) (by simpa [extChartAt_source] using hy_src))).tendsto
    dsimp only [chartToTangent] at hΦ_q; change Tendsto (T.symmL ℝ x₀ ∘ extChartAt I x₀) _ _
    rwa [Function.comp_apply, hΦ_q] at h1
  have hinv_ev : ∀ᶠ z in 𝓝 (tangentToChart (I := I) x₀ q),
      tangentToChart (I := I) x₀ (chartToTangent (I := I) x₀ z) = z := by
    filter_upwards [(chartAt H_mod x₀).open_source.mem_nhds hy_src] with z hz
    dsimp only [tangentToChart, chartToTangent]
    rw [T.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    exact (extChartAt I x₀).left_inv (by simpa [extChartAt_source] using hz)
  filter_upwards [ht0.eventually hmax, hinv_ev] with z hmz hz_eq
  simpa only [Function.comp_apply, hz_eq, hΦ_q] using hmz

private lemma contMDiffAt_and_mfderiv_comp_chartToTangent [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {x₀ : M} {q : TangentSpace I x₀}
    {φ : TangentSpace I x₀ → ℝ}
    (hq_tgt : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ q ∈
      (extChartAt I x₀).target)
    (hy_src : tangentToChart (I := I) x₀ q ∈ (chartAt H_mod x₀).source) (hφ : ContDiff ℝ 1 φ) :
    ContMDiffAt I 𝓘(ℝ) 1 (φ ∘ chartToTangent (I := I) x₀) (tangentToChart (I := I) x₀ q) ∧
      (TotalSpace.mk' (E →L[ℝ] ℝ) (tangentToChart (I := I) x₀ q)
        (mfderiv I 𝓘(ℝ) (φ ∘ chartToTangent (I := I) x₀) (tangentToChart (I := I) x₀ q)) :
          CotangentBundle I M) = TotalSpace.mk' (E →L[ℝ] ℝ) (tangentToChart (I := I) x₀ q)
        ((fderiv ℝ φ q) ∘L ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀ ∘L
          (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
            (tangentToChart (I := I) x₀ q))) := by
  let T := trivializationAt E (TangentSpace I) x₀; set y := tangentToChart (I := I) x₀ q
  have hy_ext : y ∈ (extChartAt I x₀).source := by simpa [extChartAt_source] using hy_src
  have hΦ_c1 : ContMDiffAt I 𝓘(ℝ, TangentSpace I x₀) 1 (chartToTangent (I := I) x₀) y :=
    (T.symmL ℝ x₀).contMDiff.contMDiffAt.comp y ((contMDiffOn_extChartAt (I := I) (n := (1 : ℕ∞ω))
      (x := x₀) y hy_src).contMDiffAt ((chartAt H_mod x₀).open_source.mem_nhds hy_src))
  refine ⟨hφ.contMDiff.contMDiffAt.comp y hΦ_c1, CotangentBundle.ext rfl fun v ↦ ?_⟩
  have hdiff_q : HasFDerivAt φ (fderiv ℝ φ q) ((T.symmL ℝ x₀) (extChartAt I x₀ y)) :=
    (chartToTangent_tangentToChart hq_tgt) ▸ (hφ.differentiable one_ne_zero q).hasFDerivAt
  have hfd_has : HasFDerivAt ((φ ∘ chartToTangent (I := I) x₀) ∘ (extChartAt I x₀).symm)
      ((fderiv ℝ φ q) ∘L (T.symmL ℝ x₀)) (extChartAt I x₀ y) :=
    (hdiff_q.comp (extChartAt I x₀ y) (T.symmL ℝ x₀).hasFDerivAt).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_extChartAt_target (I := I) x₀).mem_nhds
        ((extChartAt I x₀).map_source hy_ext)] with e he
      dsimp only [Function.comp_apply, chartToTangent]; rw [(extChartAt I x₀).right_inv he]
  have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀) hy_ext
    hfd_has.differentiableAt
  have hchart : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y = T.continuousLinearMapAt ℝ y :=
    (TangentBundle.continuousLinearMapAt_trivializationAt hy_src).symm
  change (mfderiv I 𝓘(ℝ) (φ ∘ chartToTangent (I := I) x₀) y : TangentSpace I y →L[ℝ] ℝ) v = _
  rw [h1, hfd_has.fderiv, hchart, ContinuousLinearMap.comp_assoc]; rfl

end LocalEuclideanLipschitz

/-! ### Lipschitz regularity of stationary viscosity subsolutions -/

section LipschitzRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma eventually_dist_le_of_isStationaryHJSubsolution [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} {c K : ℝ}
    (hbound : ∀ z : CotangentBundle I M, H z ≤ c → ‖z.snd‖ ≤ K)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u) (x₀ : M)
    {r K' : ℝ} (hr : 1 < r) (hK' : 0 < K') (hKK' : K ≤ K') :
    ∀ᶠ y in 𝓝 x₀, dist (u y) (u x₀) ≤ r ^ 2 * K' * dist x₀ y := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let F := TangentSpace I x₀; let T := trivializationAt E (TangentSpace I) x₀
  let Φ : M → F := chartToTangent (I := I) x₀; let Ψ : F → M := tangentToChart (I := I) x₀
  have hΦ_cont : ContinuousAt Φ x₀ :=
    (T.symmL ℝ x₀).continuous.continuousAt.comp (continuousAt_extChartAt (I := I) x₀)
  have hΨΦ₀ : Ψ (Φ x₀) = x₀ := tangentToChart_chartToTangent_self (I := I) x₀
  have hL0 : T.continuousLinearMapAt ℝ x₀ (Φ x₀) = extChartAt I x₀ x₀ :=
    T.continuousLinearMapAt_symmL
      (FiberBundle.mem_baseSet_trivializationAt' x₀) (extChartAt I x₀ x₀)
  have hΨ_cont : Tendsto Ψ (𝓝 (Φ x₀)) (𝓝 x₀) := by
    have hc : Tendsto Ψ (𝓝 (Φ x₀)) (𝓝 (Ψ (Φ x₀))) := ((continuousAt_extChartAt_symm (I := I)
      x₀).comp_of_eq (T.continuousLinearMapAt ℝ x₀).continuous.continuousAt hL0).tendsto
    rwa [hΨΦ₀] at hc
  obtain ⟨R, hR, hR_sub⟩ := Metric.eventually_nhds_iff.mp <|
    (((isOpen_extChartAt_target x₀).preimage
        (T.continuousLinearMapAt ℝ x₀).continuous).eventually_mem
      (by rw [mem_preimage, hL0]; exact mem_extChartAt_target x₀)).and
      ((hΨ_cont.eventually (chart_source_mem_nhds H_mod x₀)).and
        (hΨ_cont.eventually (eventually_norm_symmL_trivializationAt_comp_self_lt E
          (fun x : M ↦ TangentSpace I x) x₀ hr)))
  have hv_cont : ContinuousOn (u ∘ Ψ) (closedBall (Φ x₀) (R / 2)) :=
    hu.continuous.comp_continuousOn <| (continuousOn_extChartAt_symm x₀).comp
      (T.continuousLinearMapAt ℝ x₀).continuous.continuousOn fun _ hq ↦
        (hR_sub (closedBall_subset_ball (half_lt_self hR) hq)).1
  have hv_sub : ∀ q ∈ ball (Φ x₀) (R / 2), ∀ φ : F → ℝ, ContDiff ℝ 1 φ →
      IsLocalMax (fun z ↦ (u ∘ Ψ) z - φ z) q → ‖fderiv ℝ φ q‖ ≤ r * K' := fun q hq φ hφ hmax ↦ by
    obtain ⟨hq_tgt, hy_src, hnorm_lt⟩ := hR_sub (ball_subset_ball (by linarith) hq)
    obtain ⟨hcomp_c1, hmf_eq⟩ := contMDiffAt_and_mfderiv_comp_chartToTangent hq_tgt hy_src hφ
    let z_cov : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) (Ψ q)
      ((fderiv ℝ φ q) ∘L (T.symmL ℝ x₀ ∘L T.continuousLinearMapAt ℝ (Ψ q)))
    have hH_le : H z_cov ≤ c := by
      have h0 := (isStationaryHJSubsolution_iff.mp hu).2 (Ψ q) _ hcomp_c1
        (isLocalMax_comp_chartToTangent hq_tgt hy_src hmax)
      dsimp only [Φ, Ψ] at h0; rwa [hmf_eq] at h0
    have hinv : fderiv ℝ φ q = z_cov.snd ∘L (T.symmL ℝ (Ψ q) ∘L T.continuousLinearMapAt ℝ x₀) := by
      ext v; simp only [z_cov, comp_apply,
        T.continuousLinearMapAt_symmL (by simpa [T] using hy_src),
        T.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    rw [hinv]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ((hbound z_cov hH_le).trans hKK') hnorm_lt.le (norm_nonneg _) hK'.le).trans_eq
        (mul_comm _ _))
  have hlip_q := lipschitzOnWith_ball_of_subsol_norm_bound (half_pos hR)
    (mul_pos (zero_lt_one.trans hr) hK') hv_cont hv_sub
  have hΦ_inv : ∀ᶠ y in 𝓝 x₀, Ψ (Φ y) = y := by
    filter_upwards [chart_source_mem_nhds H_mod x₀] with y hy
    dsimp only [Ψ, Φ, tangentToChart, chartToTangent]
    rw [T.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    exact (extChartAt I x₀).left_inv (by simpa [extChartAt_source] using hy)
  filter_upwards [hΦ_cont.eventually (ball_mem_nhds (Φ x₀) (by positivity : 0 < (R / 2) / 4)),
    eventually_enorm_apply_extChartAt_sub_le (I := I) (F := F) x₀ hr, hΦ_inv] with
    y hy_ball hy_ch hy_inv
  have h1 := hlip_q.dist_le_mul (Φ y) hy_ball (Φ x₀) (mem_ball_self (by positivity))
  rw [Function.comp_apply, Function.comp_apply, hy_inv, hΨΦ₀,
    Real.coe_toNNReal _ (mul_nonneg (zero_lt_one.trans hr).le hK'.le)] at h1
  have hΦ_diff : Φ y - Φ x₀ = ContinuousLinearMap.id ℝ F (extChartAt I x₀ y - extChartAt I x₀ x₀) :=
    by simp only [Φ, chartToTangent, ← map_sub]; exact symmL_trivializationAt_self (I := I) x₀ _
  have hid_le : ‖ContinuousLinearMap.id ℝ F‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal norm_id_le
  have h_en : ‖Φ y - Φ x₀‖ₑ ≤ ENNReal.ofReal r * edist x₀ y := by
    rw [hΦ_diff]; refine (hy_ch (ContinuousLinearMap.id ℝ F)).trans ?_
    gcongr; simpa using mul_le_mul_right hid_le (ENNReal.ofReal r)
  have h2 : dist (Φ y) (Φ x₀) ≤ r * dist x₀ y := by
    rw [dist_eq_norm, ← ENNReal.toReal_ofReal (norm_nonneg (Φ y - Φ x₀)), ofReal_norm]
    have h3 := ENNReal.toReal_mono (by finiteness) h_en
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_lt_one.trans hr).le, ← dist_edist] at h3
  calc dist (u y) (u x₀) ≤ (r * K') * dist (Φ y) (Φ x₀) := h1
    _ ≤ (r * K') * (r * dist x₀ y) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (zero_lt_one.trans hr).le hK'.le)
    _ = r ^ 2 * K' * dist x₀ y := by ring

/-- **Lipschitz regularity of stationary viscosity subsolutions.**
On a compact smooth Riemannian manifold without boundary, any stationary viscosity
subsolution `u` at level `c` whose sublevel covectors `{z | H z ≤ c}` have norm bounded by `K ≥ 0`
is globally `K`-Lipschitz. -/
theorem lipschitzWith_of_isStationaryHJSubsolution
    [CompactSpace M] [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} {c K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ z : CotangentBundle I M, H z ≤ c → ‖z.snd‖ ≤ K)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u) : LipschitzWith K.toNNReal u := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [Real.coe_toNNReal K hK]
  suffices hstrict : ∀ r > (1 : ℝ), ∀ K' > K, dist (u x) (u y) ≤ r ^ 2 * K' * dist x y by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_ne (dist x y) 0 with h0 | hne
    · rw [dist_eq_zero.mp h0, dist_self]; positivity
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      set K' := K + ε / (2 * dist x y); have hK'0 : 0 < K' := by positivity
      set r := Real.sqrt (1 + ε / (2 * K' * dist x y))
      have h := hstrict r (Real.lt_sqrt_of_sq_lt (by linarith [div_pos hε (by positivity :
        0 < 2 * K' * dist x y)])) K' (lt_add_of_pos_right K (by positivity))
      rw [Real.sq_sqrt (by positivity), add_mul, add_mul, one_mul, show K' * dist x y =
        K * dist x y + ε / 2 by dsimp only [K']; rw [add_mul]; field_simp [hpos.ne'],
        show ε / (2 * K' * dist x y) * K' * dist x y = ε / 2 by
          field_simp [hK'0.ne', hpos.ne']] at h; linarith
  intro r hr K' hK'; have hK'0 : 0 < K' := lt_of_le_of_lt hK hK'
  obtain ⟨γ, hγ, hγ0, hγ1, _, hsub⟩ := exists_isGeodesicCurveOn_Icc_pathELength_eq_edist
    (expDomain_eq_univ_of_compactSpace (I := I) x) y
  have hγ_cont : ContinuousOn γ (Icc 0 1) := hγ.contMDiffOn.continuousOn
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (u (γ 0)) (u (γ t)) ≤ r ^ 2 * K' * dist (γ 0) (γ t)}
  have hA_closed : IsClosed (A ∩ Icc 0 1) := by
    have heq : A ∩ Icc 0 1 = Subtype.val '' {t : Icc (0 : ℝ) 1 |
        dist (u (γ 0)) (u (γ t.val)) ≤ r ^ 2 * K' * dist (γ 0) (γ t.val)} := by
      ext t; exact ⟨fun ⟨⟨ht, hle⟩, _⟩ ↦ ⟨⟨t, ht⟩, hle, rfl⟩,
        fun ⟨⟨_, ht'⟩, hle, rfl⟩ ↦ ⟨⟨ht', hle⟩, ht'⟩⟩
    exact heq ▸ (IsClosed.isClosedEmbedding_subtypeVal isClosed_Icc).isClosedMap _
      (isClosed_le (continuous_const.dist (hu.continuous.comp hγ_cont.domRestrict))
        (continuous_const.mul (continuous_const.dist hγ_cont.domRestrict)))
  have hsub_A : Icc (0 : ℝ) 1 ⊆ A := by
    refine hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      ⟨left_mem_Icc.2 zero_le_one, by simp⟩ fun t₁ ⟨ht₁0, ht₁1⟩ ht₁_mem ↦ ?_
    have hev := eventually_dist_le_of_isStationaryHJSubsolution hbound hu (γ t₁) hr hK'0 hK'.le
    have hIoo : Ioo t₁ 1 ∈ 𝓝[>] t₁ := Ioo_mem_nhdsGT ht₁1
    have h1 : ∀ᶠ t in 𝓝[>] t₁, t ∈ Icc (0 : ℝ) 1 :=
      Filter.mem_of_superset hIoo fun _ ht ↦ ⟨ht₁0.trans ht.1.le, ht.2.le⟩
    have h2 : ∀ᶠ t in 𝓝[>] t₁, dist (u (γ t)) (u (γ t₁)) ≤ r ^ 2 * K' * dist (γ t₁) (γ t) :=
      (((hγ_cont.mono (Icc_subset_Icc_left ht₁0)).continuousWithinAt
        (left_mem_Icc.2 ht₁1.le)).tendsto.mono_left (nhdsWithin_le_iff.2
          (Filter.mem_of_superset hIoo fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩))).eventually hev
    filter_upwards [h1.and h2, self_mem_nhdsWithin] with t ⟨ht_mem, hdt⟩ ht_gt
    refine ⟨ht_mem, ?_⟩
    have hed : edist (γ 0) (γ t₁) + edist (γ t₁) (γ t) = edist (γ 0) (γ t) := by
      rw [← hsub 0 (left_mem_Icc.2 zero_le_one) t₁ ⟨ht₁0, ht₁1.le⟩ ht₁0,
        ← hsub t₁ ⟨ht₁0, ht₁1.le⟩ t ht_mem ht_gt.le,
        ← hsub 0 (left_mem_Icc.2 zero_le_one) t ht_mem (ht₁0.trans ht_gt.le)]
      exact _root_.Manifold.pathELength_add ht₁0 ht_gt.le
    have hdist := congrArg ENNReal.toReal hed
    rw [ENNReal.toReal_add (edist_ne_top _ _) (edist_ne_top _ _),
      ← dist_edist, ← dist_edist, ← dist_edist] at hdist
    calc dist (u (γ 0)) (u (γ t)) ≤ dist (u (γ 0)) (u (γ t₁)) + dist (u (γ t₁)) (u (γ t)) :=
          dist_triangle _ _ _
      _ ≤ r ^ 2 * K' * dist (γ 0) (γ t₁) + r ^ 2 * K' * dist (γ t₁) (γ t) := by
          gcongr; exacts [(ht₁_mem ⟨ht₁0, le_rfl⟩).2, by rw [dist_comm]; exact hdt]
      _ = r ^ 2 * K' * dist (γ 0) (γ t) := by rw [← mul_add, hdist]
  simpa only [hγ0, hγ1] using (hsub_A (right_mem_Icc.2 zero_le_one)).2

/-- **Lipschitz regularity for fiberwise superlinear Hamiltonians.**
On a compact smooth Riemannian manifold without boundary, any stationary viscosity
subsolution `u` of `H (x, d_x u) = c` for a fiberwise superlinear Hamiltonian `H` is globally
Lipschitz with constant `coercivityBound I H c`. -/
theorem lipschitzWith_coercivityBound_of_isStationaryHJSubsolution
    [CompactSpace M] [IsRiemannianManifold I M]
    {H : CotangentBundle I M → ℝ} (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u) :
    LipschitzWith (coercivityBound I H c).toNNReal u := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact LipschitzWith.of_dist_le_mul fun x ↦ (hM.false x).elim
  · obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.continuousOn
    have hH0 : H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ 0) ≤ c := by
      have h0 := (isStationaryHJSubsolution_iff.mp hu).2 x₀ (fun _ ↦ 0) contMDiffAt_const
        (Eventually.of_forall fun x ↦ by
          have hle : u x ≤ u x₀ := hx₀ (Set.mem_univ x); dsimp only; linarith)
      rwa [show (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) x₀) :
        CotangentBundle I M) = TotalSpace.mk' (E →L[ℝ] ℝ) x₀ 0 from CotangentBundle.ext rfl fun v ↦
          by change (mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) x₀ : TangentSpace I x₀ →L[ℝ] ℝ) v = 0
             rw [(hasMFDerivAt_const (0 : ℝ) x₀).mfderiv]; rfl] at h0
    exact lipschitzWith_of_isStationaryHJSubsolution (coercivityBound_nonneg hH_sup ⟨_, hH0⟩)
      (fun _ hz ↦ norm_le_coercivityBound hH_sup hz) hu

end LipschitzRegularity

/-! ### Stability under uniform convergence and pointwise suprema/infima -/

section StabilityAndEnvelopes

private lemma exists_localMax_in_chartBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H_mod : Type*} [TopologicalSpace H_mod]
    {I : ModelWithCorners ℝ E H_mod} {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    {x₀ : M} {ψ v : M → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcb_target : closedBall (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target)
    (hcb_c1 : ∀ y ∈ (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) δ,
      ContMDiffAt I 𝓘(ℝ) 1 ψ y ∧ y ∈ (chartAt H_mod x₀).source) (hv_cont : Continuous v)
    (hgap : ∀ v_b : E, ‖v_b - extChartAt I x₀ x₀‖ = δ →
      v ((extChartAt I x₀).symm v_b) - ψ ((extChartAt I x₀).symm v_b) < v x₀ - ψ x₀) :
    ∃ v_y ∈ closedBall (extChartAt I x₀ x₀) δ,
      IsLocalMax (fun z ↦ v z - ψ z) ((extChartAt I x₀).symm v_y) ∧
      v x₀ - ψ x₀ ≤ v ((extChartAt I x₀).symm v_y) - ψ ((extChartAt I x₀).symm v_y) := by
  have hx₀_K : x₀ ∈ (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) δ :=
    ⟨extChartAt I x₀ x₀, mem_closedBall_self hδ.le,
      (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)⟩
  obtain ⟨_, ⟨v_y, hv_y_cb, rfl⟩, hy_max⟩ := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono hcb_target)).exists_isMaxOn ⟨x₀, hx₀_K⟩
    (hv_cont.continuousOn.sub fun y hy ↦ (hcb_c1 y hy).1.continuousAt.continuousWithinAt)
  have hv_y_ball : v_y ∈ ball (extChartAt I x₀ x₀) δ := by
    rw [mem_ball]; refine lt_of_le_of_ne (mem_closedBall.mp hv_y_cb) fun heq ↦ ?_
    rw [dist_eq_norm] at heq
    have hmax0 : v x₀ - ψ x₀ ≤ v ((extChartAt I x₀).symm v_y) - ψ ((extChartAt I x₀).symm v_y) :=
      hy_max hx₀_K
    linarith [hgap v_y heq]
  exact ⟨v_y, hv_y_cb, Filter.mem_of_superset
    (image_ball_mem_nhds x₀ hcb_target hv_y_cb hv_y_ball (hcb_c1 _ ⟨v_y, hv_y_cb, rfl⟩).2)
    (by rintro _ ⟨w, hw, rfl⟩; exact hy_max ⟨w, ball_subset_closedBall hw, rfl⟩), hy_max hx₀_K⟩

private lemma isManifoldHJViscositySubsolution_of_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G) {u : M → ℝ} (hu_cont : Continuous u)
    (happrox : ∀ x₀ : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ →
      ∀ δ > 0, closedBall (extChartAt I x₀ x₀) δ ⊆ (extChartAt I x₀).target →
      (∀ y ∈ (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) δ,
        ContMDiffAt I 𝓘(ℝ) 1 ψ y ∧ y ∈ (chartAt H_mod x₀).source) →
      ∀ m > 0, (∀ v : E, ‖v - extChartAt I x₀ x₀‖ = δ →
        u ((extChartAt I x₀).symm v) - ψ ((extChartAt I x₀).symm v) ≤ u x₀ - ψ x₀ - m) →
      ∀ ρ > 0, (∀ y ∈ (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) δ,
        |u y - u x₀| < ρ / 2 ∧ |ψ y - ψ x₀| < ρ / 4) →
      ∀ ε > 0, ∃ y ∈ (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) δ,
        ∃ r : ℝ, |r - u x₀| < ρ ∧
          G (TotalSpace.mk' (E →L[ℝ] ℝ) y (mfderiv I 𝓘(ℝ) ψ y), r) ≤ ε / 2) :
    IsManifoldHJViscositySubsolution I G u := by
  refine ⟨hu_cont, fun x₀ φ hφ hmax ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩; rw [zero_add]
  let q : M → E := fun x ↦ extChartAt I x₀ x - extChartAt I x₀ x₀
  let ψ : M → ℝ := fun x ↦ φ x + coordNormSq (q x)
  have hψ_c1 : ContMDiffAt I 𝓘(ℝ) 1 ψ x₀ :=
    hφ.add (chartQuad_contMDiffAt_and_mfderiv_zero (I := I) x₀).1
  have hψ_mf0 : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) φ x₀) :=
    mk_mfderiv_eq_of_sub_eq_const hψ_c1 hφ <| by
      rw [show (fun x ↦ ψ x - φ x) = fun x ↦ coordNormSq (q x) from
        funext fun _ ↦ add_sub_cancel_left _ _]
      exact (chartQuad_contMDiffAt_and_mfderiv_zero (I := I) x₀).2
  obtain ⟨U₁, hU₁_mem, V₁, hV₁_mem, hUV⟩ := mem_nhds_prod_iff.mp
    ((continuousAt_comp_mk_mfderiv hG (r₀ := u x₀) hψ_c1).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨ρ, hρ, hV₁_ball⟩ := Metric.mem_nhds_iff.mp hV₁_mem
  have hs_nhds : {x : M | u x - φ x ≤ u x₀ - φ x₀} ∩ U₁ ∩ {x | ContMDiffAt I 𝓘(ℝ) 1 ψ x} ∩
      (chartAt H_mod x₀).source ∩
      {x | dist (u x) (u x₀) < ρ / 2 ∧ dist (ψ x) (ψ x₀) < ρ / 4} ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (inter_mem (inter_mem hmax hU₁_mem)
      ((TauCeti.isOpen_setOfPred_contMDiffAt (by simp)).mem_nhds hψ_c1))
      (chart_source_mem_nhds H_mod x₀))
      ((hu_cont.continuousAt.eventually (ball_mem_nhds (u x₀) (half_pos hρ))).and
        (hψ_c1.continuousAt.eventually (ball_mem_nhds (ψ x₀) (by positivity))))
  obtain ⟨δ, hδ, hcb_target, hcb_sub⟩ := exists_compact_chart_ball (I := I) x₀ hs_nhds
  obtain ⟨m, hm, hm_sphere⟩ := exists_pos_forall_sphere_le_coordNormSq (E := E) hδ
  have hstrict : ∀ v : E, ‖v - extChartAt I x₀ x₀‖ = δ →
      u ((extChartAt I x₀).symm v) - ψ ((extChartAt I x₀).symm v) ≤ u x₀ - ψ x₀ - m := fun v hv ↦ by
    have hv_cb : v ∈ closedBall (extChartAt I x₀ x₀) δ := by rw [mem_closedBall, dist_eq_norm, hv]
    have hqv : q ((extChartAt I x₀).symm v) = v - extChartAt I x₀ x₀ := by
      dsimp only [q]; rw [(extChartAt I x₀).right_inv (hcb_target hv_cb)]
    have hc_ge : m ≤ coordNormSq (q ((extChartAt I x₀).symm v)) := hqv ▸ hm_sphere _ hv
    have hψ0 : ψ x₀ = φ x₀ := by simp [ψ, q]
    have hmax_v : u ((extChartAt I x₀).symm v) - φ ((extChartAt I x₀).symm v) ≤ u x₀ - φ x₀ :=
      (hcb_sub ⟨v, hv_cb, rfl⟩).1.1.1.1
    dsimp only [ψ]; linarith
  obtain ⟨y, hy_mem, r, hr_close, hG_le⟩ := happrox x₀ ψ hψ_c1 δ hδ hcb_target
    (fun y hy ↦ let h := hcb_sub hy; ⟨h.1.1.2, h.1.2⟩) m hm hstrict ρ hρ
    (fun y hy ↦ let h := hcb_sub hy
      ⟨by simpa only [Real.dist_eq] using h.2.1, by simpa only [Real.dist_eq] using h.2.2⟩) ε hε
  have hdist_G := hUV (⟨(hcb_sub hy_mem).1.1.1.2,
    hV₁_ball (by simpa [Real.dist_eq] using hr_close)⟩ : (y, r) ∈ U₁ ×ˢ V₁)
  rw [mem_preimage, mem_ball, Real.dist_eq, hψ_mf0] at hdist_G; linarith [(abs_lt.mp hdist_G).1]

private lemma tendstoUniformlyOn_const_seq {α β ι : Type*} [PseudoMetricSpace β] {l : Filter ι}
    (f : α → β) (s : Set α) : TendstoUniformlyOn (fun _ ↦ f) f l s :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma tendstoUniformlyOn_sub_const_seq {ι : Type*} {l : Filter ι}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H_mod : Type*} [TopologicalSpace H_mod]
    {I : ModelWithCorners ℝ E H_mod} {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    {H : CotangentBundle I M → ℝ} {c_n : ι → ℝ} {c : ℝ}
    (hc : Tendsto c_n l (𝓝 c)) (K : Set (CotangentBundle I M × ℝ)) :
    TendstoUniformlyOn (fun n p ↦ H p.1 - c_n n) (fun p ↦ H p.1 - c) l K :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hc ε hε).mono
    fun _ hn _ _ ↦ by
      rw [Real.dist_eq] at hn
      simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using hn

section Stability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M]

/-- **Stability of viscosity subsolutions under locally uniform convergence of `Gₙ → G` on
compact subsets of `CotangentBundle I M × ℝ` and uniform convergence `uₙ → u` on `M`.** -/
theorem isManifoldHJViscositySubsolution_of_tendstoUniformly_on_compacts
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {G_n : ι → CotangentBundle I M × ℝ → ℝ} {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G)
    (hG_unif : ∀ K : Set (CotangentBundle I M × ℝ), IsCompact K → TendstoUniformlyOn G_n G l K)
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsub : ∀ᶠ n in l, IsManifoldHJViscositySubsolution I (G_n n) (u_n n)) :
    IsManifoldHJViscositySubsolution I G u := by
  refine isManifoldHJViscositySubsolution_of_approx hG
    (hunif.continuous ((hsub.mono fun _ hn ↦ hn.continuous).frequently))
    fun x₀ ψ _ δ hδ hcb_target hcb_c1 m hm hstrict ρ hρ hcb_u ε hε ↦ ?_
  let Kset := (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) δ
  let lift : M → CotangentBundle I M := fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (mfderiv I 𝓘(ℝ) ψ y)
  have hC_comp : IsCompact ((lift '' Kset) ×ˢ closedBall (u x₀) ρ) :=
    (((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hcb_target)).image_of_continuousOn fun y hy ↦
        (continuousAt_mk_mfderiv (hcb_c1 y hy).1).continuousWithinAt).prod
      (isCompact_closedBall _ _)
  have hev_G : ∀ᶠ n in l, ∀ p ∈ (lift '' Kset) ×ˢ closedBall (u x₀) ρ,
      |G_n n p - G p| < ε / 2 := (Metric.tendstoUniformlyOn_iff.mp (hG_unif _ hC_comp) (ε / 2)
    (half_pos hε)).mono fun _ hn p hp ↦ by simpa only [Real.dist_eq, abs_sub_comm] using hn p hp
  set η := min (m / 3) (ρ / 2); have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hev_u : ∀ᶠ n in l, ∀ x : M, |u_n n x - u x| < η :=
    (Metric.tendstoUniformly_iff.mp hunif η hη).mono fun _ hn x ↦ by
      simpa only [Real.dist_eq, abs_sub_comm] using hn x
  obtain ⟨n, hn_sub, hn_G, hn_u⟩ := (hsub.and (hev_G.and hev_u)).exists
  have hgap : ∀ v_b : E, ‖v_b - extChartAt I x₀ x₀‖ = δ →
      u_n n ((extChartAt I x₀).symm v_b) - ψ ((extChartAt I x₀).symm v_b) < u_n n x₀ - ψ x₀ :=
    fun v_b hv_b ↦ by
      have : η ≤ m / 3 := min_le_left _ _
      linarith [hstrict v_b hv_b, (abs_lt.mp (hn_u x₀)).1,
        (abs_lt.mp (hn_u ((extChartAt I x₀).symm v_b))).2]
  obtain ⟨v_y, hv_y_cb, hloc, _⟩ := exists_localMax_in_chartBall hδ hcb_target hcb_c1
    hn_sub.continuous hgap
  have hr_close : |u_n n ((extChartAt I x₀).symm v_y) - u x₀| < ρ := by
    have : η ≤ ρ / 2 := min_le_right _ _
    exact abs_lt.mpr
      ⟨by linarith [(abs_lt.mp (hn_u ((extChartAt I x₀).symm v_y))).1,
          (abs_lt.mp (hcb_u _ ⟨v_y, hv_y_cb, rfl⟩).1).1],
       by linarith [(abs_lt.mp (hn_u ((extChartAt I x₀).symm v_y))).2,
          (abs_lt.mp (hcb_u _ ⟨v_y, hv_y_cb, rfl⟩).1).2]⟩
  have hG_diff := hn_G _ (⟨⟨_, ⟨v_y, hv_y_cb, rfl⟩, rfl⟩,
    by rw [mem_closedBall, Real.dist_eq]; exact hr_close.le⟩ :
      (lift ((extChartAt I x₀).symm v_y), u_n n ((extChartAt I x₀).symm v_y)) ∈
        (lift '' Kset) ×ˢ closedBall (u x₀) ρ)
  have hGn_le := hn_sub.le_zero (hcb_c1 _ ⟨v_y, hv_y_cb, rfl⟩).1 hloc
  exact ⟨(extChartAt I x₀).symm v_y, ⟨v_y, hv_y_cb, rfl⟩,
    u_n n ((extChartAt I x₀).symm v_y), hr_close, by linarith [(abs_lt.mp hG_diff).1]⟩

/-- **Stability of viscosity supersolutions under locally uniform convergence of `Gₙ → G` on
compact subsets of `CotangentBundle I M × ℝ` and uniform convergence `uₙ → u` on `M`.** -/
theorem isManifoldHJViscositySupersolution_of_tendstoUniformly_on_compacts
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {G_n : ι → CotangentBundle I M × ℝ → ℝ} {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G)
    (hG_unif : ∀ K : Set (CotangentBundle I M × ℝ), IsCompact K → TendstoUniformlyOn G_n G l K)
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsup : ∀ᶠ n in l, IsManifoldHJViscositySupersolution I (G_n n) (u_n n)) :
    IsManifoldHJViscositySupersolution I G u := by
  rw [isManifoldHJViscositySupersolution_iff_neg]
  have hT : Continuous (fun p : CotangentBundle I M × ℝ ↦ (negCotangent p.1, -p.2)) :=
    (continuous_negCotangent.comp continuous_fst).prodMk continuous_snd.neg
  have hG'_unif : ∀ K : Set (CotangentBundle I M × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n p ↦ -G_n n (negCotangent p.1, -p.2))
        (fun p ↦ -G (negCotangent p.1, -p.2)) l K := fun K hK ↦
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ (Metric.tendstoUniformlyOn_iff.mp
      (hG_unif _ (hK.image hT)) ε hε).mono fun _ hn p hp ↦ by
        simpa only [Real.dist_eq, dist_neg_neg] using hn _ ⟨p, hp, rfl⟩
  have hunif_neg : TendstoUniformly (fun n x ↦ -u_n n x) (-u) l :=
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (Metric.tendstoUniformly_iff.mp hunif ε hε).mono
      fun _ hn x ↦ by simpa only [Pi.neg_apply, dist_neg_neg] using hn x
  exact isManifoldHJViscositySubsolution_of_tendstoUniformly_on_compacts (hG.comp hT).neg
    hG'_unif hunif_neg (hsup.mono fun _ hn ↦ isManifoldHJViscositySupersolution_iff_neg.mp hn)

/-- **Stability of viscosity solutions under locally uniform convergence of `Gₙ → G` on compact
subsets of `CotangentBundle I M × ℝ` and uniform convergence `uₙ → u` on `M`.** -/
theorem isManifoldHJViscositySolution_of_tendstoUniformly_on_compacts
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {G_n : ι → CotangentBundle I M × ℝ → ℝ} {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G)
    (hG_unif : ∀ K : Set (CotangentBundle I M × ℝ), IsCompact K → TendstoUniformlyOn G_n G l K)
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsol : ∀ᶠ n in l, IsManifoldHJViscositySolution I (G_n n) (u_n n)) :
    IsManifoldHJViscositySolution I G u :=
  ⟨isManifoldHJViscositySubsolution_of_tendstoUniformly_on_compacts hG hG_unif hunif
      (hsol.mono fun _ hn ↦ hn.1),
    isManifoldHJViscositySupersolution_of_tendstoUniformly_on_compacts hG hG_unif hunif
      (hsol.mono fun _ hn ↦ hn.2)⟩

/-- **Stability of viscosity subsolutions under uniform convergence.** -/
theorem IsManifoldHJViscositySubsolution.of_tendstoUniformly
    {ι : Type*} {l : Filter ι} [l.NeBot] {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G)
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsub : ∀ᶠ n in l, IsManifoldHJViscositySubsolution I G (u_n n)) :
    IsManifoldHJViscositySubsolution I G u :=
  isManifoldHJViscositySubsolution_of_tendstoUniformly_on_compacts hG
    (fun K _ ↦ tendstoUniformlyOn_const_seq G K) hunif hsub

/-- **Stability of viscosity supersolutions under uniform convergence.** -/
theorem IsManifoldHJViscositySupersolution.of_tendstoUniformly
    {ι : Type*} {l : Filter ι} [l.NeBot] {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G)
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsup : ∀ᶠ n in l, IsManifoldHJViscositySupersolution I G (u_n n)) :
    IsManifoldHJViscositySupersolution I G u :=
  isManifoldHJViscositySupersolution_of_tendstoUniformly_on_compacts hG
    (fun K _ ↦ tendstoUniformlyOn_const_seq G K) hunif hsup

/-- **Stability of viscosity solutions under uniform convergence.** -/
theorem IsManifoldHJViscositySolution.of_tendstoUniformly
    {ι : Type*} {l : Filter ι} [l.NeBot] {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G)
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsol : ∀ᶠ n in l, IsManifoldHJViscositySolution I G (u_n n)) :
    IsManifoldHJViscositySolution I G u :=
  ⟨.of_tendstoUniformly hG hunif (hsol.mono fun _ hn ↦ hn.1),
    .of_tendstoUniformly hG hunif (hsol.mono fun _ hn ↦ hn.2)⟩

/-- **Stability of stationary viscosity subsolutions under `cₙ → c` and `uₙ → u` uniformly.** -/
theorem isStationaryHJSubsolution_of_tendstoUniformly
    {ι : Type*} {l : Filter ι} [l.NeBot] {H : CotangentBundle I M → ℝ} (hH : Continuous H)
    {c_n : ι → ℝ} {c : ℝ} (hc : Tendsto c_n l (𝓝 c))
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsub : ∀ᶠ n in l, IsStationaryHJSubsolution I H (c_n n) (u_n n)) :
    IsStationaryHJSubsolution I H c u :=
  isManifoldHJViscositySubsolution_of_tendstoUniformly_on_compacts
    ((hH.comp continuous_fst).sub continuous_const)
    (fun K _ ↦ tendstoUniformlyOn_sub_const_seq hc K) hunif hsub

/-- **Stability of stationary viscosity supersolutions under `cₙ → c` and `uₙ → u` uniformly.** -/
theorem isStationaryHJSupersolution_of_tendstoUniformly
    {ι : Type*} {l : Filter ι} [l.NeBot] {H : CotangentBundle I M → ℝ} (hH : Continuous H)
    {c_n : ι → ℝ} {c : ℝ} (hc : Tendsto c_n l (𝓝 c))
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsup : ∀ᶠ n in l, IsStationaryHJSupersolution I H (c_n n) (u_n n)) :
    IsStationaryHJSupersolution I H c u :=
  isManifoldHJViscositySupersolution_of_tendstoUniformly_on_compacts
    ((hH.comp continuous_fst).sub continuous_const)
    (fun K _ ↦ tendstoUniformlyOn_sub_const_seq hc K) hunif hsup

/-- **Stability of stationary viscosity solutions under `cₙ → c` and `uₙ → u` uniformly.** -/
theorem isStationaryHJSolution_of_tendstoUniformly
    {ι : Type*} {l : Filter ι} [l.NeBot] {H : CotangentBundle I M → ℝ} (hH : Continuous H)
    {c_n : ι → ℝ} {c : ℝ} (hc : Tendsto c_n l (𝓝 c))
    {u_n : ι → M → ℝ} {u : M → ℝ} (hunif : TendstoUniformly u_n u l)
    (hsol : ∀ᶠ n in l, IsStationaryHJSolution I H (c_n n) (u_n n)) :
    IsStationaryHJSolution I H c u :=
  ⟨isStationaryHJSubsolution_of_tendstoUniformly hH hc hunif (hsol.mono fun _ hn ↦ hn.1),
    isStationaryHJSupersolution_of_tendstoUniformly hH hc hunif (hsol.mono fun _ hn ↦ hn.2)⟩

/-- **Closure of viscosity subsolutions under continuous pointwise suprema.** -/
theorem isManifoldHJViscositySubsolution_sSup
    {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G) {ℱ : Set (M → ℝ)} (hne : ℱ.Nonempty)
    (hbdd : ∀ x : M, BddAbove ((fun v : M → ℝ ↦ v x) '' ℱ))
    (hsub : ∀ v ∈ ℱ, IsManifoldHJViscositySubsolution I G v)
    (hw_cont : Continuous (fun x : M ↦ sSup ((fun v : M → ℝ ↦ v x) '' ℱ))) :
    IsManifoldHJViscositySubsolution I G (fun x : M ↦ sSup ((fun v : M → ℝ ↦ v x) '' ℱ)) := by
  set w : M → ℝ := fun x ↦ sSup ((fun v : M → ℝ ↦ v x) '' ℱ)
  refine isManifoldHJViscositySubsolution_of_approx hG hw_cont
    fun x₀ ψ _ δ hδ hcb_target hcb_c1 m hm hstrict ρ hρ hcb_w ε hε ↦ ?_
  set η := min (m / 2) (ρ / 2); have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨_, ⟨v, hv_mem, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup (hne.image _) (sub_lt_self (w x₀) hη)
  have hv_le_w : ∀ x : M, v x ≤ w x := fun x ↦ le_csSup (hbdd x) ⟨v, hv_mem, rfl⟩
  obtain ⟨v_y, hv_y_cb, hloc, hmax0⟩ := exists_localMax_in_chartBall hδ hcb_target hcb_c1
    (hsub v hv_mem).continuous fun v_b hv_b ↦ by
      have : η ≤ m / 2 := min_le_left _ _
      linarith [hstrict v_b hv_b, hv_le_w ((extChartAt I x₀).symm v_b)]
  have hr_close : |v ((extChartAt I x₀).symm v_y) - w x₀| < ρ := by
    have : η ≤ ρ / 2 := min_le_right _ _
    have := hv_le_w ((extChartAt I x₀).symm v_y)
    have := (abs_lt.mp (hcb_w _ ⟨v_y, hv_y_cb, rfl⟩).1).2
    have := (abs_lt.mp (hcb_w _ ⟨v_y, hv_y_cb, rfl⟩).2).1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨(extChartAt I x₀).symm v_y, ⟨v_y, hv_y_cb, rfl⟩, v ((extChartAt I x₀).symm v_y), hr_close,
    ((hsub v hv_mem).le_zero (hcb_c1 _ ⟨v_y, hv_y_cb, rfl⟩).1 hloc).trans (half_pos hε).le⟩

/-- **Closure of viscosity supersolutions under continuous pointwise infima.** -/
theorem isManifoldHJViscositySupersolution_sInf
    {G : CotangentBundle I M × ℝ → ℝ} (hG : Continuous G) {ℱ : Set (M → ℝ)} (hne : ℱ.Nonempty)
    (hbdd : ∀ x : M, BddBelow ((fun v : M → ℝ ↦ v x) '' ℱ))
    (hsup : ∀ v ∈ ℱ, IsManifoldHJViscositySupersolution I G v)
    (hw_cont : Continuous (fun x : M ↦ sInf ((fun v : M → ℝ ↦ v x) '' ℱ))) :
    IsManifoldHJViscositySupersolution I G (fun x : M ↦ sInf ((fun v : M → ℝ ↦ v x) '' ℱ)) := by
  rw [isManifoldHJViscositySupersolution_iff_neg]
  let ℱ' : Set (M → ℝ) := Neg.neg '' ℱ; obtain ⟨v₀, hv₀⟩ := hne
  have hbdd' : ∀ x : M, BddAbove ((fun v : M → ℝ ↦ v x) '' ℱ') := fun x ↦ let ⟨b, hb⟩ := hbdd x
    ⟨-b, by rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact neg_le_neg (hb ⟨v, hv, rfl⟩)⟩
  have heq : (-(fun x : M ↦ sInf ((fun v : M → ℝ ↦ v x) '' ℱ))) =
      fun x : M ↦ sSup ((fun v : M → ℝ ↦ v x) '' ℱ') := by
    ext x; rw [Pi.neg_apply]; refine le_antisymm ?_ ?_
    · rw [neg_le]; refine le_csInf ⟨v₀ x, v₀, hv₀, rfl⟩ fun _ ⟨v, hv, h⟩ ↦ ?_
      have hle : (-v) x ≤ sSup ((fun w : M → ℝ ↦ w x) '' ℱ') :=
        le_csSup (hbdd' x) ⟨-v, ⟨v, hv, rfl⟩, rfl⟩
      dsimp only [Pi.neg_apply] at hle; linarith
    · refine csSup_le ⟨(-v₀) x, -v₀, ⟨v₀, hv₀, rfl⟩, rfl⟩ fun _ ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦
        h ▸ neg_le_neg (csInf_le (hbdd x) ⟨v, hv, rfl⟩)
  rw [heq]; refine isManifoldHJViscositySubsolution_sSup
    (hG.comp ((continuous_negCotangent.comp continuous_fst).prodMk continuous_snd.neg)).neg
    ⟨-v₀, v₀, hv₀, rfl⟩ hbdd' ?_ (heq ▸ hw_cont.neg)
  rintro _ ⟨v, hv, rfl⟩; exact isManifoldHJViscositySupersolution_iff_neg.mp (hsup v hv)

/-- Stationary specialization: continuous pointwise supremum of stationary viscosity subsolutions
at level `c` is a stationary viscosity subsolution at level `c`. -/
theorem isStationaryHJSubsolution_sSup
    {H : CotangentBundle I M → ℝ} (hH : Continuous H) {c : ℝ} {ℱ : Set (M → ℝ)} (hne : ℱ.Nonempty)
    (hbdd : ∀ x : M, BddAbove ((fun v : M → ℝ ↦ v x) '' ℱ))
    (hsub : ∀ v ∈ ℱ, IsStationaryHJSubsolution I H c v)
    (hw_cont : Continuous (fun x : M ↦ sSup ((fun v : M → ℝ ↦ v x) '' ℱ))) :
    IsStationaryHJSubsolution I H c (fun x : M ↦ sSup ((fun v : M → ℝ ↦ v x) '' ℱ)) :=
  isManifoldHJViscositySubsolution_sSup ((hH.comp continuous_fst).sub continuous_const)
    hne hbdd hsub hw_cont

/-- Stationary specialization: continuous pointwise infimum of stationary viscosity supersolutions
at level `c` is a stationary viscosity supersolution at level `c`. -/
theorem isStationaryHJSupersolution_sInf
    {H : CotangentBundle I M → ℝ} (hH : Continuous H) {c : ℝ} {ℱ : Set (M → ℝ)} (hne : ℱ.Nonempty)
    (hbdd : ∀ x : M, BddBelow ((fun v : M → ℝ ↦ v x) '' ℱ))
    (hsup : ∀ v ∈ ℱ, IsStationaryHJSupersolution I H c v)
    (hw_cont : Continuous (fun x : M ↦ sInf ((fun v : M → ℝ ↦ v x) '' ℱ))) :
    IsStationaryHJSupersolution I H c (fun x : M ↦ sInf ((fun v : M → ℝ ↦ v x) '' ℱ)) :=
  isManifoldHJViscositySupersolution_sInf ((hH.comp continuous_fst).sub continuous_const)
    hne hbdd hsup hw_cont

end Stability

end StabilityAndEnvelopes

end Dynamics
