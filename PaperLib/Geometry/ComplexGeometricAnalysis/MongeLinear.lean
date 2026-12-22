/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeBridge

import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Inverse

/-!
# Smooth Solvability of the Linearized Complex Monge–Ampère Operator

This module proves smooth solvability and uniqueness for the linearized complex Monge–Ampère
operator `L_φ ψ = Re tr_ℂ(M_{σ_φ}⁻¹ (2 L_ψ)) - lam * ψ` at any smooth Kähler potential `φ` on a
compact connected Hausdorff complex manifold, by specializing smooth Riemannian Schrödinger
solvability (`TauCeti.Manifold.existsUnique_smoothSchrodinger_eq`) via the Kähler Laplacian
identity (`TauCeti.MongeAmpere.laplaceBeltrami_eq_two_trace_inv_mul_two_levi`).

## Main declarations

* `TauCeti.MongeAmpere.existsUnique_smooth_linearized_mongeAmpere`: smooth solvability and
  uniqueness for `Re tr_ℂ(M_{σ_φ}⁻¹ (2 L_ψ)) - lam * ψ = f` at any smooth Kähler potential `φ`.
-/

public section
noncomputable section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

section KahlerLinearized

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Smooth solvability and uniqueness of the linearized complex Monge–Ampère operator**:
for any smooth Kähler potential `φ ∈ σ.kahlerPotentials`, `lam > 0`, and smooth `f`, there exists
a unique smooth `ψ` satisfying
`Re tr_ℂ(M_{σ_φ}(x)⁻¹ * (2 L_ψ(x))) - lam * ψ(x) = f(x)` for all `x : M`. -/
theorem existsUnique_smooth_linearized_mongeAmpere
    [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {lam : ℝ} (hlam : 0 < lam)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    let b := Module.finBasisOfFinrankEq ℂ E hn
    ∃! ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M,
        (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
          ((2 : ℂ) • manifoldLeviMatrix b ψ x)).trace).re - lam * ψ x = f x := by
  intro b
  have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ_φ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ_φ.toContMDiffRiemannianMetric
  let g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x ↦ (-2 : ℝ) * f x, contMDiff_const.mul f.contMDiff⟩
  let V : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun _ ↦ 2 * lam, contMDiff_const⟩
  have hiff : ∀ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M,
        (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
          ((2 : ℂ) • manifoldLeviMatrix b ψ x)).trace).re - lam * ψ x = f x) ↔
      (∀ x : M, -laplaceBeltrami 𝓘(ℝ, E) ψ x + V x * ψ x = g x) := by
    intro ψ
    refine forall_congr' fun x ↦ ?_
    have hlap := laplaceBeltrami_eq_two_trace_inv_mul_two_levi b hσ_φ ψ x
    dsimp only at hlap
    change _ ↔ -laplaceBeltrami 𝓘(ℝ, E) ψ x + (2 * lam) * ψ x = (-2 : ℝ) * f x
    rw [hlap]
    constructor <;> intro h <;> linarith
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_smoothSchrodinger_eq (I := 𝓘(ℝ, E)) (M := M) (V := V)
    (fun _ ↦ by dsimp [V]; linarith) ⟨x₀, by dsimp [V]; linarith⟩ g
  exact ⟨ψ, (hiff ψ).mpr hψ, fun ψ₂ hψ₂ ↦ huniq ψ₂ ((hiff ψ₂).mp hψ₂)⟩

end KahlerLinearized

end TauCeti.MongeAmpere
