module

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.PDE.Biharmonic

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multidimensional Continuity Equations, Characteristic Flows, and Transport Jacobian Laws

This module develops multidimensional continuity-transport theory on `EuclideanSpace ℝ (Fin d)`:

1. Classical solutions of the multidimensional continuity equation
   $\partial_t q + \mathrm{div}(q v) = 0$ (`TauCeti.PDE.IsClassicalContinuityEquation`,
   `TauCeti.PDE.IsClassicalContinuitySolution`), with equivalent `derivWithin` / `deriv` and
   transport-expanded formulations (`TauCeti.PDE.isClassicalContinuityEquation_iff_add_eq_zero`,
   `TauCeti.PDE.isClassicalContinuityEquation_iff_deriv_of_isOpen`,
   `TauCeti.PDE.isClassicalContinuityEquation_Ioo_iff_deriv`).
2. Characteristic flow systems (`TauCeti.PDE.IsCharFlowOn`) and bridges to `ODE.nonautFlow` and
   `ODE.nonautFlowGlobal` (`TauCeti.PDE.isCharFlowOn_nonautFlow`,
   `TauCeti.PDE.isCharFlowOn_nonautFlow_of_eq_zero_compl`,
   `TauCeti.PDE.isCharFlowOn_nonautFlowGlobal`).
3. The Lagrangian characteristic pullback density
   `TauCeti.PDE.charDensity` ($q_0(\xi(t, x, 0)) \det D_x \xi(t, x, 0)$), the Liouville–Euler
   determinant-divergence identity
   (`TauCeti.PDE.det_fderiv_charFlow_eq_exp_integral_spatialDiv`,
   `TauCeti.PDE.det_fderiv_charFlow_pos`), and characteristic density conservation
   (`TauCeti.PDE.charDensity_zero`, `TauCeti.PDE.charDensity_along_characteristic`).
4. Characteristic reconstruction of classical continuity solutions
   (`TauCeti.PDE.isClassicalContinuitySolution_charDensity`,
   `TauCeti.PDE.isClassicalContinuitySolution_charDensity_of_flow_differentiable`) and
   Lagrangian–Eulerian integral transport identities via `MeasureTheory` change of variables
   (`TauCeti.PDE.integral_smul_charDensity_eq`, `TauCeti.PDE.integral_mul_charDensity_eq`).
5. Concrete radial-scaling positive and determinant-sharpness witnesses on
   `EuclideanSpace ℝ (Fin 2)` (`TauCeti.PDE.radialScalingVelocity`,
   `TauCeti.PDE.radialScalingFlow`, `TauCeti.PDE.isClassicalContinuitySolution_radialScaling`,
   `TauCeti.PDE.integral_mul_charDensity_radialScaling_closedBall`,
   `TauCeti.PDE.not_isClassicalContinuityEquation_radialScaling_noDet`).

## Main declarations

- `TauCeti.PDE.IsClassicalContinuityEquation`, `TauCeti.PDE.IsClassicalContinuitySolution`,
  `TauCeti.PDE.isClassicalContinuityEquation_iff_add_eq_zero`,
  `TauCeti.PDE.isClassicalContinuityEquation_iff_deriv_of_isOpen`,
  `TauCeti.PDE.isClassicalContinuityEquation_Ioo_iff_deriv`
- `TauCeti.PDE.IsCharFlowOn`, `TauCeti.PDE.isCharFlowOn_nonautFlow`,
  `TauCeti.PDE.isCharFlowOn_nonautFlow_of_eq_zero_compl`,
  `TauCeti.PDE.isCharFlowOn_nonautFlowGlobal`
- `TauCeti.PDE.charDensity`, `TauCeti.PDE.charDensity_zero`,
  `TauCeti.PDE.hasDerivWithinAt_fderiv_charFlow`,
  `TauCeti.PDE.det_fderiv_charFlow_eq_exp_integral_spatialDiv`,
  `TauCeti.PDE.det_fderiv_charFlow_pos`,
  `TauCeti.PDE.charDensity_along_characteristic`
- `TauCeti.PDE.differentiableWithinAt_charDensity`,
  `TauCeti.PDE.isClassicalContinuitySolution_charDensity`,
  `TauCeti.PDE.isClassicalContinuitySolution_charDensity_of_flow_differentiable`
- `TauCeti.PDE.integral_smul_charDensity_eq`, `TauCeti.PDE.integral_mul_charDensity_eq`,
  `TauCeti.PDE.integral_mul_charDensity_eq_of_isCharFlowOn`
- `TauCeti.PDE.radialScalingVelocity`, `TauCeti.PDE.radialScalingFlow`,
  `TauCeti.PDE.isCharFlowOn_radialScaling`, `TauCeti.PDE.charDensity_radialScaling`,
  `TauCeti.PDE.isClassicalContinuitySolution_radialScaling`,
  `TauCeti.PDE.integral_mul_charDensity_radialScaling_closedBall`,
  `TauCeti.PDE.not_isClassicalContinuityEquation_radialScaling_noDet`

## References

* Adeel Muneer, Tobias Schikarski, Lukas Pflug, *Exact Method of Moments for multi-dimensional
  population balance equations*, arXiv:2304.10761 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

/-! ### Classical Continuity Equations -/

section ContinuityEquation

variable {d : ℕ}

/-- A scalar density `q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` satisfies the **classical continuity
equation** with velocity `v` on `I × U` if at every `(t, x) ∈ I × U`, `q t` and `v t` are
Fréchet differentiable at `x` and `s ↦ q s x` has derivative `-spatialDiv (fun y ↦ q t y • v t y) x`
within `I` at `t`. -/
def IsClassicalContinuityEquation
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    HasDerivWithinAt (fun s ↦ q s x) (-spatialDiv (fun y ↦ q t y • v t y) x) I t ∧
      DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x

/-- Definitional equality unfolding `IsClassicalContinuityEquation`. -/
theorem isClassicalContinuityEquation_def
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalContinuityEquation v I U q =
      (∀ t ∈ I, ∀ x ∈ U,
        HasDerivWithinAt (fun s ↦ q s x) (-spatialDiv (fun y ↦ q t y • v t y) x) I t ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x) := rfl

/-- Characterization of `IsClassicalContinuityEquation`. -/
@[simp, grind =]
theorem isClassicalContinuityEquation_iff
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalContinuityEquation v I U q ↔
      ∀ t ∈ I, ∀ x ∈ U,
        HasDerivWithinAt (fun s ↦ q s x) (-spatialDiv (fun y ↦ q t y • v t y) x) I t ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x := Iff.rfl

/-- Domain monotonicity for `IsClassicalContinuityEquation`. -/
theorem IsClassicalContinuityEquation.mono
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I₁ I₂ : Set ℝ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsClassicalContinuityEquation v I₂ U₂ q) (hI : I₁ ⊆ I₂) (hU : U₁ ⊆ U₂) :
    IsClassicalContinuityEquation v I₁ U₁ q := fun t ht x hx ↦
  let ⟨hd, hqx, hvx⟩ := hq t (hI ht) x (hU hx)
  ⟨hd.mono hI, hqx, hvx⟩

/-- Time-derivative witness extracted from `IsClassicalContinuityEquation`. -/
theorem IsClassicalContinuityEquation.hasDerivWithinAt
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsClassicalContinuityEquation v I U q) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    HasDerivWithinAt (fun s ↦ q s x) (-spatialDiv (fun y ↦ q t y • v t y) x) I t :=
  (hq t ht x hx).1

/-- Spatial differentiability of `q t` extracted from `IsClassicalContinuityEquation`. -/
theorem IsClassicalContinuityEquation.differentiableAt_space
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsClassicalContinuityEquation v I U q) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    DifferentiableAt ℝ (q t) x :=
  (hq t ht x hx).2.1

/-- Spatial differentiability of `v t` extracted from `IsClassicalContinuityEquation`. -/
theorem IsClassicalContinuityEquation.differentiableAt_velocity
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsClassicalContinuityEquation v I U q) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    DifferentiableAt ℝ (v t) x :=
  (hq t ht x hx).2.2

/-- Expanded transport characterization of `IsClassicalContinuityEquation` using
`spatialDiv_smul`. -/
theorem isClassicalContinuityEquation_iff_expanded
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalContinuityEquation v I U q ↔
      ∀ t ∈ I, ∀ x ∈ U,
        HasDerivWithinAt (fun s ↦ q s x)
          (-(⟪spatialGrad (q t) x, v t x⟫_ℝ + q t x * spatialDiv (v t) x)) I t ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x := by
  constructor
  · intro h t ht x hx
    obtain ⟨hd, hqx, hvx⟩ := h t ht x hx
    rw [spatialDiv_smul hqx hvx] at hd
    exact ⟨hd, hqx, hvx⟩
  · intro h t ht x hx
    obtain ⟨hd, hqx, hvx⟩ := h t ht x hx
    rw [← spatialDiv_smul hqx hvx] at hd
    exact ⟨hd, hqx, hvx⟩

/-- On a set `I : Set ℝ` satisfying `UniqueDiffOn ℝ I`, `IsClassicalContinuityEquation` is
equivalent to the pointwise sum `derivWithin (fun s ↦ q s x) I t + div(q v)(t, x) = 0`. -/
theorem isClassicalContinuityEquation_iff_add_eq_zero
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hI : UniqueDiffOn ℝ I) :
    IsClassicalContinuityEquation v I U q ↔
      ∀ t ∈ I, ∀ x ∈ U,
        DifferentiableWithinAt ℝ (fun s ↦ q s x) I t ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x ∧
          derivWithin (fun s ↦ q s x) I t + spatialDiv (fun y ↦ q t y • v t y) x = 0 := by
  constructor
  · intro h t ht x hx
    obtain ⟨hd, hqx, hvx⟩ := h t ht x hx
    refine ⟨hd.differentiableWithinAt, hqx, hvx, ?_⟩
    rw [hd.derivWithin (hI t ht), neg_add_cancel]
  · intro h t ht x hx
    obtain ⟨hd_diff, hqx, hvx, hsum⟩ := h t ht x hx
    have heq : derivWithin (fun s ↦ q s x) I t = -spatialDiv (fun y ↦ q t y • v t y) x :=
      eq_neg_of_add_eq_zero_left hsum
    exact ⟨heq ▸ hd_diff.hasDerivWithinAt, hqx, hvx⟩

/-- Transport-expanded `derivWithin` equivalence for `IsClassicalContinuityEquation` on a
`UniqueDiffOn ℝ I` set. -/
theorem isClassicalContinuityEquation_iff_add_inner_add_mul_eq_zero
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hI : UniqueDiffOn ℝ I) :
    IsClassicalContinuityEquation v I U q ↔
      ∀ t ∈ I, ∀ x ∈ U,
        DifferentiableWithinAt ℝ (fun s ↦ q s x) I t ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x ∧
          derivWithin (fun s ↦ q s x) I t + ⟪spatialGrad (q t) x, v t x⟫_ℝ +
            q t x * spatialDiv (v t) x = 0 := by
  rw [isClassicalContinuityEquation_iff_add_eq_zero hI]
  constructor
  · intro h t ht x hx
    obtain ⟨hd, hqx, hvx, hsum⟩ := h t ht x hx
    rw [spatialDiv_smul hqx hvx, ← add_assoc] at hsum
    exact ⟨hd, hqx, hvx, hsum⟩
  · intro h t ht x hx
    obtain ⟨hd, hqx, hvx, hsum⟩ := h t ht x hx
    refine ⟨hd, hqx, hvx, ?_⟩
    rw [spatialDiv_smul hqx hvx, ← add_assoc]
    exact hsum

/-- On an open time set `I : Set ℝ`, `IsClassicalContinuityEquation` is equivalent to the
unrestricted `deriv` form `deriv (fun s ↦ q s x) t + spatialDiv (fun y ↦ q t y • v t y) x = 0`. -/
theorem isClassicalContinuityEquation_iff_deriv_of_isOpen
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hI : IsOpen I) :
    IsClassicalContinuityEquation v I U q ↔
      ∀ t ∈ I, ∀ x ∈ U,
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x ∧
          deriv (fun s ↦ q s x) t + spatialDiv (fun y ↦ q t y • v t y) x = 0 := by
  constructor
  · intro h t ht x hx
    obtain ⟨hd, hqx, hvx⟩ := h t ht x hx
    have hda : HasDerivAt (fun s ↦ q s x) (-spatialDiv (fun y ↦ q t y • v t y) x) t :=
      hd.hasDerivAt (hI.mem_nhds ht)
    exact ⟨hda.differentiableAt, hqx, hvx, by rw [hda.deriv, neg_add_cancel]⟩
  · intro h t ht x hx
    obtain ⟨hd_diff, hqx, hvx, hsum⟩ := h t ht x hx
    have heq : deriv (fun s ↦ q s x) t = -spatialDiv (fun y ↦ q t y • v t y) x :=
      eq_neg_of_add_eq_zero_left hsum
    exact ⟨(heq ▸ hd_diff.hasDerivAt).hasDerivWithinAt, hqx, hvx⟩

/-- On an open interval `Ioo a b`, `IsClassicalContinuityEquation` is equivalent to the
unrestricted `deriv` form `deriv (fun s ↦ q s x) t + spatialDiv (fun y ↦ q t y • v t y) x = 0`. -/
theorem isClassicalContinuityEquation_Ioo_iff_deriv
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalContinuityEquation v (Ioo a b) U q ↔
      ∀ t ∈ Ioo a b, ∀ x ∈ U,
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧
          DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (v t) x ∧
          deriv (fun s ↦ q s x) t + spatialDiv (fun y ↦ q t y • v t y) x = 0 :=
  isClassicalContinuityEquation_iff_deriv_of_isOpen isOpen_Ioo

/-- A scalar density `q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` is a **classical continuity solution**
for velocity `v` and initial density `q₀` on `I × U` if it satisfies `IsClassicalContinuityEquation`
on `I × U` and matches `q₀` on `U` at `t = 0`. -/
def IsClassicalContinuitySolution
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsClassicalContinuityEquation v I U q ∧ ∀ x ∈ U, q 0 x = q₀ x

/-- Definitional equality unfolding `IsClassicalContinuitySolution`. -/
theorem isClassicalContinuitySolution_def
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalContinuitySolution v I U q₀ q =
      (IsClassicalContinuityEquation v I U q ∧ ∀ x ∈ U, q 0 x = q₀ x) := rfl

/-- Characterization of `IsClassicalContinuitySolution`. -/
@[simp, grind =]
theorem isClassicalContinuitySolution_iff
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalContinuitySolution v I U q₀ q ↔
      IsClassicalContinuityEquation v I U q ∧ ∀ x ∈ U, q 0 x = q₀ x := Iff.rfl

/-- Domain monotonicity for `IsClassicalContinuitySolution`. -/
theorem IsClassicalContinuitySolution.mono
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I₁ I₂ : Set ℝ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsClassicalContinuitySolution v I₂ U₂ q₀ q) (hI : I₁ ⊆ I₂) (hU : U₁ ⊆ U₂) :
    IsClassicalContinuitySolution v I₁ U₁ q₀ q :=
  ⟨hq.1.mono hI hU, fun x hx ↦ hq.2 x (hU hx)⟩

/-- Extracting the PDE property from `IsClassicalContinuitySolution`. -/
theorem IsClassicalContinuitySolution.isClassicalContinuityEquation
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsClassicalContinuitySolution v I U q₀ q) :
    IsClassicalContinuityEquation v I U q := hq.1

/-- Extracting the initial condition at `t = 0` from `IsClassicalContinuitySolution`. -/
theorem IsClassicalContinuitySolution.init
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsClassicalContinuitySolution v I U q₀ q) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    q 0 x = q₀ x := hq.2 x hx

end ContinuityEquation

/-! ### Characteristic Flows and `ODE.nonautFlow` Bridges -/

section CharFlow

variable {d : ℕ}

/-- A two-time map `ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)` is a
**characteristic flow** for velocity `v` on `I × U` if for every `(t, x) ∈ I × U`, `ξ t x t = x`,
`ξ t x τ ∈ U` for all `τ ∈ I`, and `s ↦ ξ t x s` solves `γ'(s) = v s (γ s)` within `I`. -/
def IsCharFlowOn
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ∈ I, ∀ x ∈ U, ξ t x t = x) ∧
    (∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, ξ t x τ ∈ U) ∧
    (∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, HasDerivWithinAt (fun s ↦ ξ t x s) (v τ (ξ t x τ)) I τ)

/-- Definitional equality unfolding `IsCharFlowOn`. -/
theorem isCharFlowOn_def
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCharFlowOn v I U ξ =
      ((∀ t ∈ I, ∀ x ∈ U, ξ t x t = x) ∧
        (∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, ξ t x τ ∈ U) ∧
        (∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I,
          HasDerivWithinAt (fun s ↦ ξ t x s) (v τ (ξ t x τ)) I τ)) := rfl

/-- Characterization of `IsCharFlowOn`. -/
@[simp, grind =]
theorem isCharFlowOn_iff
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsCharFlowOn v I U ξ ↔
      (∀ t ∈ I, ∀ x ∈ U, ξ t x t = x) ∧
        (∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, ξ t x τ ∈ U) ∧
        (∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I,
          HasDerivWithinAt (fun s ↦ ξ t x s) (v τ (ξ t x τ)) I τ) := Iff.rfl

/-- Time-interval restriction monotonicity for `IsCharFlowOn`. -/
theorem IsCharFlowOn.mono
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I₁ I₂ : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsCharFlowOn v I₂ U ξ) (hI : I₁ ⊆ I₂) : IsCharFlowOn v I₁ U ξ :=
  ⟨fun t ht x hx ↦ hξ.1 t (hI ht) x hx,
   fun t ht x hx τ hτ ↦ hξ.2.1 t (hI ht) x hx τ (hI hτ),
   fun t ht x hx τ hτ ↦ (hξ.2.2 t (hI ht) x hx τ (hI hτ)).mono hI⟩

/-- Space-time restriction monotonicity for `IsCharFlowOn` onto an invariant spatial subdomain. -/
theorem IsCharFlowOn.mono_dom
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I₁ I₂ : Set ℝ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsCharFlowOn v I₂ U₂ ξ) (hI : I₁ ⊆ I₂) (hU : U₁ ⊆ U₂)
    (hinv : ∀ t ∈ I₁, ∀ x ∈ U₁, ∀ τ ∈ I₁, ξ t x τ ∈ U₁) :
    IsCharFlowOn v I₁ U₁ ξ :=
  ⟨fun t ht x hx ↦ hξ.1 t (hI ht) x (hU hx),
   hinv,
   fun t ht x hx τ hτ ↦ (hξ.2.2 t (hI ht) x (hU hx) τ (hI hτ)).mono hI⟩

/-- Initial condition `ξ t x t = x` extracted from `IsCharFlowOn`. -/
theorem IsCharFlowOn.init
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsCharFlowOn v I U ξ) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) : ξ t x t = x :=
  hξ.1 t ht x hx

/-- Spatial domain invariance `ξ t x τ ∈ U` extracted from `IsCharFlowOn`. -/
theorem IsCharFlowOn.mem
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsCharFlowOn v I U ξ) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {τ : ℝ} (hτ : τ ∈ I) : ξ t x τ ∈ U :=
  hξ.2.1 t ht x hx τ hτ

/-- Characteristic ODE derivative extracted from `IsCharFlowOn`. -/
theorem IsCharFlowOn.hasDerivWithinAt
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsCharFlowOn v I U ξ) {t : ℝ} (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {τ : ℝ} (hτ : τ ∈ I) :
    HasDerivWithinAt (fun s ↦ ξ t x s) (v τ (ξ t x τ)) I τ :=
  hξ.2.2 t ht x hx τ hτ

/-- The canonical Picard flow `ODE.nonautFlow` of a continuous, globally spatially Lipschitz
vector field on `[a, b]` satisfies `IsCharFlowOn` on `Icc a b ×ˢ univ`. -/
theorem isCharFlowOn_nonautFlow
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a b K : ℝ}
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc a b, ∀ x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) :
    IsCharFlowOn v (Icc a b) univ (fun t x τ ↦ ODE.nonautFlow v a b t x τ) :=
  ⟨fun _ ht x _ ↦ ODE.nonautFlow_init v ht x,
   fun _ _ _ _ _ _ ↦ mem_univ _,
   fun _ ht x _ _ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht hv_cont hv_lip x hτ⟩

/-- Support-trapping bridge: if `v` vanishes outside `U` on `[a, b]`, then `ODE.nonautFlow`
satisfies `IsCharFlowOn` on `Icc a b ×ˢ U`. -/
theorem isCharFlowOn_nonautFlow_of_eq_zero_compl
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {a b K : ℝ}
    (hv_cont : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc a b, ∀ x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖)
    (hsupp : ∀ t ∈ Icc a b, ∀ x, x ∉ U → v t x = 0) :
    IsCharFlowOn v (Icc a b) U (fun t x τ ↦ ODE.nonautFlow v a b t x τ) :=
  ⟨fun _ ht _ _ ↦ ODE.nonautFlow_init v ht _,
   fun _ ht _ hx _ hτ ↦ ODE.nonautFlow_mem_of_mem ht hτ hv_cont hv_lip hsupp hx,
   fun _ ht x _ _ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht hv_cont hv_lip x hτ⟩

/-- The global Picard flow `ODE.nonautFlowGlobal` of a globally continuous, uniformly Lipschitz
vector field satisfies `IsCharFlowOn` on `univ ×ˢ univ`. -/
theorem isCharFlowOn_nonautFlowGlobal
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hv_cont : Continuous (uncurry v))
    (hv_lip : ∀ t : ℝ, ∀ x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖) :
    IsCharFlowOn v univ univ (fun t x τ ↦ ODE.nonautFlowGlobal v t x τ) :=
  ⟨fun t _ x _ ↦ ODE.nonautFlowGlobal_init v t x,
   fun _ _ _ _ _ _ ↦ mem_univ _,
   fun t _ x _ τ _ ↦ (ODE.hasDerivAt_nonautFlowGlobal hv_cont hv_lip t x τ).hasDerivWithinAt⟩

end CharFlow

/-! ### Characteristic Pullback Density, Liouville–Euler Formula, and Conservation -/

section CharacteristicDensity

variable {d : ℕ}

/-- The **Lagrangian characteristic pullback density**
`charDensity q₀ ξ t x = q₀ (ξ t x 0) * (fderiv ℝ (fun y ↦ ξ t y 0) x).det`. -/
def charDensity (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  q₀ (ξ t x 0) * (fderiv ℝ (fun y ↦ ξ t y 0) x).det

/-- Function-level unfolding of `charDensity`. -/
theorem charDensity_def (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    charDensity q₀ ξ =
      fun t x ↦ q₀ (ξ t x 0) * (fderiv ℝ (fun y ↦ ξ t y 0) x).det := rfl

/-- Pointwise evaluation formula for `charDensity`. -/
@[simp, grind =]
theorem charDensity_apply (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    charDensity q₀ ξ t x = q₀ (ξ t x 0) * (fderiv ℝ (fun y ↦ ξ t y 0) x).det := rfl

/-- Zero initial density induces identically zero `charDensity`. -/
theorem charDensity_zero_density
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    charDensity (0 : EuclideanSpace ℝ (Fin d) → ℝ) ξ t x = 0 := by
  simp [charDensity_apply]

/-- Scalar homogeneity of `charDensity` in the initial density `q₀`. -/
theorem charDensity_smul (c : ℝ) (q₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    charDensity (fun y ↦ c * q₀ y) ξ t x = c * charDensity q₀ ξ t x := by
  simp only [charDensity_apply]
  ring

/-- At `t = 0`, `charDensity q₀ ξ 0 x = q₀ x` on any open set `U` supporting a characteristic
flow `ξ` with `0 ∈ I`. -/
theorem charDensity_zero
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (h0 : 0 ∈ I) (hU : IsOpen U) (hξ : IsCharFlowOn v I U ξ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    charDensity q₀ ξ 0 x = q₀ x := by
  have hev : (fun y ↦ ξ 0 y 0) =ᶠ[𝓝 x] fun y ↦ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hξ.init h0 hy
  rw [charDensity_apply, hξ.init h0 hx, hev.fderiv_eq, fderiv_fun_id]
  change q₀ x * LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = q₀ x
  simp

private noncomputable def clmToMatrixCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      Matrix (Fin d) (Fin d) ℝ where
  toFun A := Matrix.of fun i j ↦ A (EuclideanSpace.single j 1) i
  map_add' A B := by ext i j; simp
  map_smul' c A := by ext i j; simp
  cont := by
    refine continuous_matrix fun i j ↦ ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single j (1 : ℝ))).continuous)

private lemma clmToMatrixCLM_eq_toMatrix (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    clmToMatrixCLM d A =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A.toLinearMap := by
  ext i j
  simp [clmToMatrixCLM, LinearMap.toMatrix_apply]

private lemma clmToMatrixCLM_comp (d : ℕ)
    (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    clmToMatrixCLM d (A.comp B) = clmToMatrixCLM d A * clmToMatrixCLM d B := by
  rw [clmToMatrixCLM_eq_toMatrix, clmToMatrixCLM_eq_toMatrix, clmToMatrixCLM_eq_toMatrix]
  exact LinearMap.toMatrix_comp _ _ _ A.toLinearMap B.toLinearMap

private lemma clmToMatrixCLM_id (d : ℕ) :
    clmToMatrixCLM d (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [clmToMatrixCLM_eq_toMatrix]
  exact LinearMap.toMatrix_id _

private lemma clmToMatrixCLM_det (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (clmToMatrixCLM d A).det = A.det := by
  rw [clmToMatrixCLM_eq_toMatrix]
  exact LinearMap.det_toMatrix _ A.toLinearMap

private lemma clmToMatrixCLM_trace (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (clmToMatrixCLM d A).trace =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) A.toLinearMap := by
  rw [clmToMatrixCLM_eq_toMatrix]
  exact (LinearMap.trace_eq_matrix_trace ℝ _ A.toLinearMap).symm

/-- **Peano variational ODE bridge** for characteristic flows: on a convex time set `I` and an
open spatial set `U`, if `y ↦ ξ t y τ` is spatially differentiable near `(x, s)` in `I`, `v τ` is
spatially differentiable on `U`, and the pullback differential
`(y, τ) ↦ D(v τ)(ξ t y τ) ∘ D_y ξ t y τ` is jointly continuous on `U ×ˢ I`, then `r ↦ D_y ξ t x r`
solves the variational ODE within `I` at `s`. -/
theorem hasDerivWithinAt_fderiv_charFlow
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hI : Convex ℝ I) (hU : IsOpen U) (hξ : IsCharFlowOn v I U ξ)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hξ_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (fun z ↦ ξ t z τ) y)
    (hv_diff : ∀ y ∈ U, ∀ τ ∈ I, DifferentiableAt ℝ (v τ) y)
    (hcont : ContinuousWithinAt
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (fderiv ℝ (v p.2) (ξ t p.1 p.2)).comp (fderiv ℝ (fun z ↦ ξ t z p.2) p.1))
      (univ ×ˢ I) (x, s)) :
    HasDerivWithinAt (fun r ↦ fderiv ℝ (fun z ↦ ξ t z r) x)
      ((fderiv ℝ (v s) (ξ t x s)).comp (fderiv ℝ (fun z ↦ ξ t z s) x)) I s := by
  refine TauCeti.hasDerivWithinAt_spatialDeriv_of_continuousWithinAt
    (u := fun y τ ↦ ξ t y τ)
    (v := fun τ ↦ fderiv ℝ (fun z ↦ ξ t z τ) x)
    (g := fun y τ ↦ v τ (ξ t y τ))
    (w := fun y τ ↦ (fderiv ℝ (v τ) (ξ t y τ)).comp (fderiv ℝ (fun z ↦ ξ t z τ) y))
    hI hs ?_ ?_ ?_ hcont
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hξ_diff x hx τ hτ).hasFDerivAt
  · filter_upwards [prod_mem_prod (hU.mem_nhds hx) self_mem_nhdsWithin] with p hp
    exact hξ.hasDerivWithinAt ht hp.1 hp.2
  · filter_upwards [prod_mem_prod (hU.mem_nhds hx) self_mem_nhdsWithin] with p hp
    have hv_at := (hv_diff (ξ t p.1 p.2) (hξ.mem ht hp.1 hp.2) p.2 hp.2).hasFDerivAt
    have hξ_at := (hξ_diff p.1 hp.1 p.2 hp.2).hasFDerivAt
    exact hv_at.comp p.1 hξ_at

private lemma clmToMatrixCLM_hasDerivWithinAt {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' I t) :
    HasDerivWithinAt (fun r ↦ clmToMatrixCLM d (f r)) (clmToMatrixCLM d f') I t := by
  have hcomp := ((clmToMatrixCLM d).hasFDerivAt.comp_hasFDerivWithinAt t hf).hasDerivWithinAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp

private lemma det_fderiv_charFlow_eq_exp_integral_trace
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hI : I.OrdConnected) (hU : IsOpen U) (hξ : IsCharFlowOn v I U ξ)
    {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hvar : ∀ s ∈ I, HasDerivWithinAt (fun r ↦ fderiv ℝ (fun y ↦ ξ t y r) x)
      ((fderiv ℝ (v s) (ξ t x s)).comp (fderiv ℝ (fun y ↦ ξ t y s) x)) I s)
    (hcont : ContinuousOn (fun s ↦ fderiv ℝ (v s) (ξ t x s)) I) :
    (fderiv ℝ (fun y ↦ ξ t y τ) x).det =
      Real.exp (∫ s in t..τ,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (v s) (ξ t x s)).toLinearMap) := by
  let M := clmToMatrixCLM d
  let X : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ M (fderiv ℝ (fun y ↦ ξ t y s) x)
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ M (fderiv ℝ (v s) (ξ t x s))
  have hA_cont : ContinuousOn A I := M.continuous.comp_continuousOn hcont
  have hX_deriv : ∀ s ∈ I, HasDerivWithinAt X (A s * X s) I s := fun s hs ↦ by
    have hcomp := clmToMatrixCLM_hasDerivWithinAt (hvar s hs)
    simpa only [X, A, M, clmToMatrixCLM_comp] using hcomp
  have hdet := Matrix.det_eq_exp_integral_trace_mul hI hA_cont hX_deriv ht hτ
  have hev_init : (fun y ↦ ξ t y t) =ᶠ[𝓝 x] fun y ↦ y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hξ.init ht hy
  have hXt : X t = 1 := by
    change M (fderiv ℝ (fun y ↦ ξ t y t) x) = 1
    rw [hev_init.fderiv_eq, fderiv_fun_id]
    exact clmToMatrixCLM_id d
  have htr : ∀ s : ℝ, (A s).trace =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (v s) (ξ t x s)).toLinearMap :=
    fun s ↦ clmToMatrixCLM_trace d _
  rw [clmToMatrixCLM_det, hXt, Matrix.det_one, mul_one] at hdet
  simpa only [htr] using hdet

/-- **Liouville–Euler determinant-divergence identity.** On an order-connected time set `I` and
an open spatial set `U`, if `ξ` is a characteristic flow for `v` solving the variational ODE along
`τ ↦ ξ t x τ` with `s ↦ fderiv ℝ (v s) (ξ t x s)` continuous on `I` and `v s` differentiable at
`ξ t x s`, then
`(fderiv ℝ (fun y ↦ ξ t y τ) x).det = exp (∫ s in t..τ, spatialDiv (v s) (ξ t x s))`. -/
theorem det_fderiv_charFlow_eq_exp_integral_spatialDiv
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hI : I.OrdConnected) (hU : IsOpen U) (hξ : IsCharFlowOn v I U ξ)
    {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hv_diff : ∀ s ∈ I, DifferentiableAt ℝ (v s) (ξ t x s))
    (hvar : ∀ s ∈ I, HasDerivWithinAt (fun r ↦ fderiv ℝ (fun y ↦ ξ t y r) x)
      ((fderiv ℝ (v s) (ξ t x s)).comp (fderiv ℝ (fun y ↦ ξ t y s) x)) I s)
    (hcont : ContinuousOn (fun s ↦ fderiv ℝ (v s) (ξ t x s)) I) :
    (fderiv ℝ (fun y ↦ ξ t y τ) x).det = Real.exp (∫ s in t..τ, spatialDiv (v s) (ξ t x s)) := by
  rw [det_fderiv_charFlow_eq_exp_integral_trace hI hU hξ ht hτ hx hvar hcont]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  exact (spatialDiv_eq_trace_fderiv (hv_diff s (hI.uIcc_subset ht hτ hs))).symm

/-- **Positivity of the characteristic Jacobian determinant** under the variational ODE on an
order-connected time set `I` (requiring no spatial differentiability of `v` for the trace formula).
-/
theorem det_fderiv_charFlow_pos
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hI : I.OrdConnected) (hU : IsOpen U) (hξ : IsCharFlowOn v I U ξ)
    {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hvar : ∀ s ∈ I, HasDerivWithinAt (fun r ↦ fderiv ℝ (fun y ↦ ξ t y r) x)
      ((fderiv ℝ (v s) (ξ t x s)).comp (fderiv ℝ (fun y ↦ ξ t y s) x)) I s)
    (hcont : ContinuousOn (fun s ↦ fderiv ℝ (v s) (ξ t x s)) I) :
    0 < (fderiv ℝ (fun y ↦ ξ t y τ) x).det := by
  rw [det_fderiv_charFlow_eq_exp_integral_trace hI hU hξ ht hτ hx hvar hcont]
  exact Real.exp_pos _

/-- **Conservation of characteristic density along trajectories.** Under the local cocycle
`ξ s (ξ t y s) 0 = ξ t y 0` near `x` and differentiability of `z ↦ ξ s z 0` at `ξ t x s` and
`y ↦ ξ t y s` at `x`, `charDensity q₀ ξ s (ξ t x s) * (fderiv ℝ (fun y ↦ ξ t y s) x).det =
charDensity q₀ ξ t x`. -/
theorem charDensity_along_characteristic
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t s : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hcocycle : ∀ᶠ y in 𝓝 x, ξ s (ξ t y s) 0 = ξ t y 0)
    (hξs : DifferentiableAt ℝ (fun z ↦ ξ s z 0) (ξ t x s))
    (hξt : DifferentiableAt ℝ (fun y ↦ ξ t y s) x) :
    charDensity q₀ ξ s (ξ t x s) * (fderiv ℝ (fun y ↦ ξ t y s) x).det = charDensity q₀ ξ t x := by
  have heq_pt : ξ s (ξ t x s) 0 = ξ t x 0 := hcocycle.self_of_nhds
  have hcomp_fderiv :
      HasFDerivAt ((fun z ↦ ξ s z 0) ∘ (fun y ↦ ξ t y s))
        ((fderiv ℝ (fun z ↦ ξ s z 0) (ξ t x s)).comp (fderiv ℝ (fun y ↦ ξ t y s) x)) x :=
    hξs.hasFDerivAt.comp x hξt.hasFDerivAt
  have hcomp :
      fderiv ℝ (fun y ↦ ξ s (ξ t y s) 0) x =
        (fderiv ℝ (fun z ↦ ξ s z 0) (ξ t x s)).comp (fderiv ℝ (fun y ↦ ξ t y s) x) :=
    hcomp_fderiv.fderiv
  have hdet_eq :
      (fderiv ℝ (fun z ↦ ξ s z 0) (ξ t x s)).det * (fderiv ℝ (fun y ↦ ξ t y s) x).det =
        (fderiv ℝ (fun y ↦ ξ t y 0) x).det := by
    change LinearMap.det (fderiv ℝ (fun z ↦ ξ s z 0) (ξ t x s)).toLinearMap *
        LinearMap.det (fderiv ℝ (fun y ↦ ξ t y s) x).toLinearMap =
      LinearMap.det (fderiv ℝ (fun y ↦ ξ t y 0) x).toLinearMap
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ (fun z ↦ ξ s z 0) (ξ t x s)).comp (fderiv ℝ (fun y ↦ ξ t y s) x)).det = _
    rw [← hcomp, Filter.EventuallyEq.fderiv_eq hcocycle]
  rw [charDensity_apply, charDensity_apply, heq_pt, mul_assoc, hdet_eq]

/-- Open-domain variant of `charDensity_along_characteristic`. -/
theorem charDensity_along_characteristic_of_eqOn
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {t s : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hcocycle : ∀ y ∈ U, ξ s (ξ t y s) 0 = ξ t y 0)
    (hξs : DifferentiableAt ℝ (fun z ↦ ξ s z 0) (ξ t x s))
    (hξt : DifferentiableAt ℝ (fun y ↦ ξ t y s) x) :
    charDensity q₀ ξ s (ξ t x s) * (fderiv ℝ (fun y ↦ ξ t y s) x).det = charDensity q₀ ξ t x :=
  charDensity_along_characteristic (Filter.eventually_of_mem (hU.mem_nhds hx) hcocycle) hξs hξt

end CharacteristicDensity

/-! ### Classical Continuity Solutions via Characteristics -/

section ContinuitySolution

variable {d : ℕ}

/-- Joint differentiability of `uncurry (charDensity q₀ ξ)` within `I ×ˢ U` at `(t, x)` derived from
differentiability of `q₀` at `ξ t x 0` and joint differentiability of `(s, y) ↦ ξ s y 0` and
`(s, y) ↦ fderiv ℝ (fun z ↦ ξ s z 0) y` within `I ×ˢ U`. -/
theorem differentiableWithinAt_charDensity
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq₀ : DifferentiableAt ℝ q₀ (ξ t x 0))
    (hξ0 : DifferentiableWithinAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ξ p.1 p.2 0) (I ×ˢ U) (t, x))
    (hDξ0 : DifferentiableWithinAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun z ↦ ξ p.1 z 0) p.2)
      (I ×ˢ U) (t, x)) :
    DifferentiableWithinAt ℝ (uncurry (charDensity q₀ ξ)) (I ×ˢ U) (t, x) := by
  have h1 : DifferentiableWithinAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ q₀ (ξ p.1 p.2 0)) (I ×ˢ U) (t, x) :=
    hq₀.differentiableWithinAt.comp (t, x) hξ0 (mapsTo_univ _ _)
  have hdet_diff : Differentiable ℝ
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L.det) :=
    (ContinuousLinearMap.contDiff_det (r := 1)).differentiable one_ne_zero
  have h2 : DifferentiableWithinAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (fderiv ℝ (fun z ↦ ξ p.1 z 0) p.2).det)
      (I ×ˢ U) (t, x) :=
    (hdet_diff _).differentiableWithinAt.comp (t, x) hDξ0 (mapsTo_univ _ _)
  have hfun : uncurry (charDensity q₀ ξ) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        q₀ (ξ p.1 p.2 0) * (fderiv ℝ (fun z ↦ ξ p.1 z 0) p.2).det := rfl
  rw [hfun]
  exact h1.mul h2

private lemma hasDerivWithinAt_of_not_uniqueDiffWithinAt {f : ℝ → ℝ} {d' : ℝ} {I : Set ℝ} {t : ℝ}
    (ht : ¬ UniqueDiffWithinAt ℝ I t) :
    HasDerivWithinAt f d' I t := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin, Filter.neBot_iff,
    not_not] at ht
  rw [hasDerivWithinAt_iff_tendsto_slope, ht]
  exact tendsto_bot

/-- **Method of characteristics for the multidimensional continuity equation.** Let `0 ∈ I`,
`U` be open, and `ξ` be a characteristic flow for `v` on `I × U` satisfying the local cocycle
`ξ s (ξ t y s) 0 = ξ t y 0` near `x`, spatial differentiability of `ξ t · s` and `v t` on `U`,
joint differentiability of `uncurry (charDensity q₀ ξ)` within `I ×ˢ U`, and the variational
derivative `HasDerivWithinAt (fun s ↦ fderiv ℝ (fun y ↦ ξ t y s) x) (fderiv ℝ (v t) x) I t`.
Then `charDensity q₀ ξ` is a classical continuity solution `IsClassicalContinuitySolution v I U q₀`.
-/
theorem isClassicalContinuitySolution_charDensity
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (h0 : 0 ∈ I) (hU : IsOpen U) (hξ : IsCharFlowOn v I U ξ)
    (hcocycle : ∀ t ∈ I, ∀ x ∈ U, ∀ s ∈ I, ∀ᶠ y in 𝓝 x, ξ s (ξ t y s) 0 = ξ t y 0)
    (hξ_diff : ∀ t ∈ I, ∀ s ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y s) x)
    (hv_diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (v t) x)
    (hq_diff : DifferentiableOn ℝ (uncurry (charDensity q₀ ξ)) (I ×ˢ U))
    (hvar : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivWithinAt (fun s ↦ fderiv ℝ (fun y ↦ ξ t y s) x) (fderiv ℝ (v t) x) I t) :
    IsClassicalContinuitySolution v I U q₀ (charDensity q₀ ξ) := by
  refine ⟨fun t ht x hx ↦ ?_, fun x hx ↦ charDensity_zero h0 hU hξ hx⟩
  set q := charDensity q₀ ξ
  have hq_fderiv :
      HasFDerivWithinAt (uncurry q) (fderivWithin ℝ (uncurry q) (I ×ˢ U) (t, x)) (I ×ˢ U) (t, x) :=
    (hq_diff (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  let L := fderivWithin ℝ (uncurry q) (I ×ˢ U) (t, x)
  have hqt_within : HasFDerivWithinAt (q t) (L.comp (ContinuousLinearMap.inr ℝ ℝ _)) U x := by
    have hmap : MapsTo (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) U (I ×ˢ U) :=
      fun y hy ↦ ⟨ht, hy⟩
    have hinner : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ _) U x :=
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    simpa only [Function.comp_def, uncurry] using hq_fderiv.comp x hinner hmap
  have hqt_at : HasFDerivAt (q t) (L.comp (ContinuousLinearMap.inr ℝ ℝ _)) x :=
    hqt_within.hasFDerivAt (hU.mem_nhds hx)
  have hqt_diff : DifferentiableAt ℝ (q t) x := hqt_at.differentiableAt
  have hv_at : DifferentiableAt ℝ (v t) x := hv_diff t ht x hx
  have hq_time : HasDerivWithinAt (fun s ↦ q s x) (L (1, 0)) I t := by
    have hmap : MapsTo (fun s : ℝ ↦ (s, x)) I (I ×ˢ U) := fun s hs ↦ ⟨hs, hx⟩
    have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, (0 : EuclideanSpace ℝ (Fin d))) I t :=
      (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I x)
    simpa only [Function.comp_def, uncurry] using hq_fderiv.comp_hasDerivWithinAt t hcurve hmap
  refine ⟨?_, hqt_diff, hv_at⟩
  by_cases ht_u : UniqueDiffWithinAt ℝ I t
  · have hq_along : HasDerivWithinAt (fun s ↦ q s (ξ t x s)) (L (1, v t x)) I t := by
      have hmap : MapsTo (fun s : ℝ ↦ (s, ξ t x s)) I (I ×ˢ U) :=
        fun s hs ↦ ⟨hs, hξ.mem ht hx hs⟩
      have hξ_d : HasDerivWithinAt (fun s ↦ ξ t x s) (v t x) I t := by
        simpa only [hξ.init ht hx] using hξ.hasDerivWithinAt ht hx ht
      have hcurve : HasDerivWithinAt (fun s : ℝ ↦ (s, ξ t x s)) (1, v t x) I t :=
        (hasDerivWithinAt_id t I).prodMk hξ_d
      have hq_fderiv' : HasFDerivWithinAt (uncurry q) L (I ×ˢ U) (t, ξ t x t) := by
        rwa [hξ.init ht hx]
      exact hq_fderiv'.comp_hasDerivWithinAt t hcurve hmap
    have hev_init : (fun y ↦ ξ t y t) =ᶠ[𝓝 x] fun y ↦ y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hξ.init ht hy
    have hdet_deriv :
        HasDerivWithinAt (fun s ↦ (fderiv ℝ (fun y ↦ ξ t y s) x).det)
          (spatialDiv (v t) x) I t := by
      let M := clmToMatrixCLM d
      let X : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ M (fderiv ℝ (fun y ↦ ξ t y s) x)
      let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ M (fderiv ℝ (v t) x)
      have hXt : X t = 1 := by
        change M (fderiv ℝ (fun y ↦ ξ t y t) x) = 1
        rw [hev_init.fderiv_eq, fderiv_fun_id]
        exact clmToMatrixCLM_id d
      have hX_deriv : HasDerivWithinAt X (A t * X t) I t := by
        rw [hXt, mul_one]
        exact clmToMatrixCLM_hasDerivWithinAt (hvar t ht x hx)
      have hdet := Matrix.hasDerivWithinAt_det_of_mul_left hX_deriv
      have htr : (A t).trace = spatialDiv (v t) x := by
        simp only [A, M]
        rw [clmToMatrixCLM_trace, ← spatialDiv_eq_trace_fderiv hv_at]
      have hdet_eq : (fun s ↦ (X s).det) = fun s ↦ (fderiv ℝ (fun y ↦ ξ t y s) x).det := by
        funext s; exact clmToMatrixCLM_det d _
      rw [hdet_eq, hXt, Matrix.det_one, mul_one, htr] at hdet
      exact hdet
    have hdet_t : (fderiv ℝ (fun y ↦ ξ t y t) x).det = 1 := by
      rw [hev_init.fderiv_eq, fderiv_fun_id]
      change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = 1
      simp
    have hprod_deriv :
        HasDerivWithinAt (fun s ↦ q s (ξ t x s) * (fderiv ℝ (fun y ↦ ξ t y s) x).det)
          (L (1, v t x) * 1 + q t x * spatialDiv (v t) x) I t := by
      have hmul := hq_along.mul hdet_deriv
      rw [hξ.init ht hx, hdet_t] at hmul
      exact hmul
    have hprod_const :
        HasDerivWithinAt (fun s ↦ q s (ξ t x s) * (fderiv ℝ (fun y ↦ ξ t y s) x).det) 0 I t := by
      refine (hasDerivWithinAt_const t I (q t x)).congr (fun s hs ↦ ?_) ?_
      · exact charDensity_along_characteristic (hcocycle t ht x hx s hs)
          (hξ_diff s hs 0 h0 (ξ t x s) (hξ.mem ht hx hs)) (hξ_diff t ht s hs x hx)
      · exact charDensity_along_characteristic (hcocycle t ht x hx t ht)
          (hξ_diff t ht 0 h0 (ξ t x t) (hξ.mem ht hx ht)) (hξ_diff t ht t ht x hx)
    have hzero : L (1, v t x) * 1 + q t x * spatialDiv (v t) x = 0 :=
      ht_u.eq_deriv I hprod_deriv hprod_const
    have hL_split : L (1, v t x) = L (1, 0) + ⟪spatialGrad (q t) x, v t x⟫_ℝ := by
      have hadd : L (1, v t x) = L (1, 0) + L (0, v t x) := by
        rw [← map_add]
        congr 1
        ext <;> simp
      rw [hadd, spatialGrad_eq_gradient, inner_gradient_left, hqt_at.fderiv]
      simp
    have hL10 : L (1, 0) = -spatialDiv (fun y ↦ q t y • v t y) x := by
      rw [hL_split, mul_one, add_assoc, ← spatialDiv_smul hqt_diff hv_at] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    rwa [← hL10]
  · exact hasDerivWithinAt_of_not_uniqueDiffWithinAt ht_u

/-- Characteristic solution theorem deriving joint differentiability of `charDensity q₀ ξ` from
joint differentiability of `(s, y) ↦ ξ s y 0`, `(s, y) ↦ fderiv ℝ (fun z ↦ ξ s z 0) y`, and
`∀ y ∈ U, DifferentiableAt ℝ q₀ y`. -/
theorem isClassicalContinuitySolution_charDensity_of_flow_differentiable
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (h0 : 0 ∈ I) (hU : IsOpen U) (hξ : IsCharFlowOn v I U ξ)
    (hcocycle : ∀ t ∈ I, ∀ x ∈ U, ∀ s ∈ I, ∀ᶠ y in 𝓝 x, ξ s (ξ t y s) 0 = ξ t y 0)
    (hξ_diff : ∀ t ∈ I, ∀ s ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y s) x)
    (hv_diff : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (v t) x)
    (hq₀ : ∀ y ∈ U, DifferentiableAt ℝ q₀ y)
    (hξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ξ p.1 p.2 0) (I ×ˢ U))
    (hDξ0_diff : DifferentiableOn ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun z ↦ ξ p.1 z 0) p.2) (I ×ˢ U))
    (hvar : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivWithinAt (fun s ↦ fderiv ℝ (fun y ↦ ξ t y s) x) (fderiv ℝ (v t) x) I t) :
    IsClassicalContinuitySolution v I U q₀ (charDensity q₀ ξ) :=
  isClassicalContinuitySolution_charDensity h0 hU hξ hcocycle hξ_diff hv_diff
    (fun p hp ↦ differentiableWithinAt_charDensity (hq₀ _ (hξ.mem hp.1 hp.2 h0))
      (hξ0_diff p hp) (hDξ0_diff p hp))
    hvar

end ContinuitySolution

/-! ### Lagrangian–Eulerian Integral Transport Identities -/

section IntegralTransport

variable {d : ℕ}

/-- Change-of-variables transport identity onto the image set `(fun x ↦ ξ t x 0) '' 𝒳` against
any additive Haar measure `μ`. -/
theorem integral_smul_charDensity_eq_image_of_isAddHaarMeasure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure]
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → F}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    (h𝒳 : MeasurableSet 𝒳)
    (hξ_diff : ∀ x ∈ 𝒳, DifferentiableAt ℝ (fun y ↦ ξ t y 0) x)
    (hdet : ∀ x ∈ 𝒳, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hinj : InjOn (fun y ↦ ξ t y 0) 𝒳)
    (hinv : ∀ x ∈ 𝒳, ξ 0 (ξ t x 0) t = x) :
    ∫ x in 𝒳, charDensity q₀ ξ t x • V x ∂μ =
      ∫ y in (fun x ↦ ξ t x 0) '' 𝒳, q₀ y • V (ξ 0 y t) ∂μ := by
  have hf' : ∀ x ∈ 𝒳,
      HasFDerivWithinAt (fun y ↦ ξ t y 0) (fderiv ℝ (fun y ↦ ξ t y 0) x) 𝒳 x :=
    fun x hx ↦ (hξ_diff x hx).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ h𝒳 hf' hinj
    (fun y ↦ q₀ y • V (ξ 0 y t))]
  refine MeasureTheory.setIntegral_congr_fun h𝒳 fun x hx ↦ ?_
  rw [abs_of_nonneg (hdet x hx), hinv x hx, smul_smul, mul_comm, charDensity_apply]

/-- **Banach-valued Lagrangian–Eulerian integral transport identity** on a measurable subset
`𝒳 ⊆ U` (`U` open) against any additive Haar measure `μ`. -/
theorem integral_smul_charDensity_eq_of_isAddHaarMeasure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure]
    {U 𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → F} {t : ℝ}
    (hU : IsOpen U) (h𝒳_meas : MeasurableSet 𝒳) (h𝒳_sub : 𝒳 ⊆ U)
    (hmap_back : ∀ x ∈ U, ξ t x 0 ∈ U)
    (hmap_fwd : ∀ y ∈ U, ξ 0 y t ∈ U)
    (hleft_inv : ∀ x ∈ U, ξ 0 (ξ t x 0) t = x)
    (hright_inv : ∀ y ∈ U, ξ t (ξ 0 y t) 0 = y)
    (hξ_diff : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y 0) x)
    (hdet : ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hV : ∀ x ∉ 𝒳, V x = 0) (hq₀ : ∀ y ∉ 𝒳, q₀ y = 0) :
    ∫ x in 𝒳, charDensity q₀ ξ t x • V x ∂μ =
      ∫ y in 𝒳, q₀ y • V (ξ 0 y t) ∂μ := by
  have himg_eq : (fun x ↦ ξ t x 0) '' U = U := by
    refine Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hmap_back x hx) fun y hy ↦
      ⟨ξ 0 y t, hmap_fwd y hy, hright_inv y hy⟩
  have hinj : InjOn (fun x ↦ ξ t x 0) U := fun x₁ hx₁ x₂ hx₂ h ↦ by
    dsimp only at h
    calc x₁ = ξ 0 (ξ t x₁ 0) t := (hleft_inv x₁ hx₁).symm
      _ = ξ 0 (ξ t x₂ 0) t := by rw [h]
      _ = x₂ := hleft_inv x₂ hx₂
  have hU_eq := integral_smul_charDensity_eq_image_of_isAddHaarMeasure μ hU.measurableSet
    hξ_diff hdet hinj hleft_inv (q₀ := q₀) (V := V)
  rw [himg_eq] at hU_eq
  have hLHS : ∫ x in 𝒳, charDensity q₀ ξ t x • V x ∂μ =
      ∫ x in U, charDensity q₀ ξ t x • V x ∂μ := by
    rw [← integral_indicator h𝒳_meas, ← integral_indicator hU.measurableSet]
    congr 1; ext x
    by_cases hx : x ∈ 𝒳
    · simp [indicator_of_mem hx, indicator_of_mem (h𝒳_sub hx)]
    · by_cases hxU : x ∈ U
      · simp [indicator_of_notMem hx, indicator_of_mem hxU, hV x hx]
      · simp [indicator_of_notMem hx, indicator_of_notMem hxU]
  have hRHS : ∫ y in 𝒳, q₀ y • V (ξ 0 y t) ∂μ = ∫ y in U, q₀ y • V (ξ 0 y t) ∂μ := by
    rw [← integral_indicator h𝒳_meas, ← integral_indicator hU.measurableSet]
    congr 1; ext y
    by_cases hy : y ∈ 𝒳
    · simp [indicator_of_mem hy, indicator_of_mem (h𝒳_sub hy)]
    · by_cases hyU : y ∈ U
      · simp [indicator_of_notMem hy, indicator_of_mem hyU, hq₀ y hy]
      · simp [indicator_of_notMem hy, indicator_of_notMem hyU]
  rw [hLHS, hRHS, hU_eq]

/-- **Banach-valued Lagrangian–Eulerian integral transport identity** on a measurable subset
`𝒳 ⊆ U` (`U` open) with respect to Lebesgue volume. -/
theorem integral_smul_charDensity_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U 𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → F} {t : ℝ}
    (hU : IsOpen U) (h𝒳_meas : MeasurableSet 𝒳) (h𝒳_sub : 𝒳 ⊆ U)
    (hmap_back : ∀ x ∈ U, ξ t x 0 ∈ U)
    (hmap_fwd : ∀ y ∈ U, ξ 0 y t ∈ U)
    (hleft_inv : ∀ x ∈ U, ξ 0 (ξ t x 0) t = x)
    (hright_inv : ∀ y ∈ U, ξ t (ξ 0 y t) 0 = y)
    (hξ_diff : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y 0) x)
    (hdet : ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hV : ∀ x ∉ 𝒳, V x = 0) (hq₀ : ∀ y ∉ 𝒳, q₀ y = 0) :
    ∫ x in 𝒳, charDensity q₀ ξ t x • V x =
      ∫ y in 𝒳, q₀ y • V (ξ 0 y t) :=
  integral_smul_charDensity_eq_of_isAddHaarMeasure volume hU h𝒳_meas h𝒳_sub
    hmap_back hmap_fwd hleft_inv hright_inv hξ_diff hdet hV hq₀

/-- **Scalar Lagrangian–Eulerian integral transport identity** on a measurable subset
`𝒳 ⊆ U` (`U` open): `∫ x in 𝒳, V x * charDensity q₀ ξ t x = ∫ y in 𝒳, V (ξ 0 y t) * q₀ y`. -/
theorem integral_mul_charDensity_eq
    {U 𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hU : IsOpen U) (h𝒳_meas : MeasurableSet 𝒳) (h𝒳_sub : 𝒳 ⊆ U)
    (hmap_back : ∀ x ∈ U, ξ t x 0 ∈ U)
    (hmap_fwd : ∀ y ∈ U, ξ 0 y t ∈ U)
    (hleft_inv : ∀ x ∈ U, ξ 0 (ξ t x 0) t = x)
    (hright_inv : ∀ y ∈ U, ξ t (ξ 0 y t) 0 = y)
    (hξ_diff : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y 0) x)
    (hdet : ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hV : ∀ x ∉ 𝒳, V x = 0) (hq₀ : ∀ y ∉ 𝒳, q₀ y = 0) :
    ∫ x in 𝒳, V x * charDensity q₀ ξ t x =
      ∫ y in 𝒳, V (ξ 0 y t) * q₀ y := by
  simpa only [smul_eq_mul, mul_comm] using
    integral_smul_charDensity_eq hU h𝒳_meas h𝒳_sub
      hmap_back hmap_fwd hleft_inv hright_inv hξ_diff hdet hV hq₀

/-- Characteristic-flow specialization of `integral_mul_charDensity_eq` deriving the two-sided
inverse-map conditions from `IsCharFlowOn` and the flow cocycle property. -/
theorem integral_mul_charDensity_eq_of_isCharFlowOn
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {I : Set ℝ} {U 𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (h0 : 0 ∈ I) (ht : t ∈ I) (hU : IsOpen U)
    (hξ : IsCharFlowOn v I U ξ)
    (hcocycle : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x ∈ U, ξ b (ξ a x b) c = ξ a x c)
    (h𝒳_meas : MeasurableSet 𝒳) (h𝒳_sub : 𝒳 ⊆ U)
    (hξ_diff : ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ ξ t y 0) x)
    (hdet : ∀ x ∈ U, 0 ≤ (fderiv ℝ (fun y ↦ ξ t y 0) x).det)
    (hV : ∀ x ∉ 𝒳, V x = 0) (hq₀ : ∀ y ∉ 𝒳, q₀ y = 0) :
    ∫ x in 𝒳, V x * charDensity q₀ ξ t x =
      ∫ y in 𝒳, V (ξ 0 y t) * q₀ y :=
  integral_mul_charDensity_eq hU h𝒳_meas h𝒳_sub
    (fun x hx ↦ hξ.mem ht hx h0)
    (fun y hy ↦ hξ.mem h0 hy ht)
    (fun x hx ↦ by rw [hcocycle t ht 0 h0 t ht x hx, hξ.init ht hx])
    (fun y hy ↦ by rw [hcocycle 0 h0 t ht 0 h0 y hy, hξ.init h0 hy])
    hξ_diff hdet hV hq₀

end IntegralTransport

/-! ### Nontrivial Radial-Scaling Positive and Sharpness Witnesses on `ℝ²` -/

section RadialScalingWitness

/-- Radial scaling velocity field `v t x = x` on `EuclideanSpace ℝ (Fin 2)`. -/
def radialScalingVelocity (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := x

/-- Definitional equality for `radialScalingVelocity`. -/
theorem radialScalingVelocity_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialScalingVelocity t x = x := rfl

/-- Evaluation formula for `radialScalingVelocity`. -/
@[simp, grind =]
theorem radialScalingVelocity_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialScalingVelocity t x = x := rfl

/-- Exact characteristic flow `ξ t x τ = Real.exp (τ - t) • x` of `radialScalingVelocity`. -/
def radialScalingFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.exp (τ - t) • x

/-- Definitional equality for `radialScalingFlow`. -/
theorem radialScalingFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    radialScalingFlow t x τ = Real.exp (τ - t) • x := rfl

/-- Evaluation formula for `radialScalingFlow`. -/
@[simp, grind =]
theorem radialScalingFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    radialScalingFlow t x τ = Real.exp (τ - t) • x := rfl

/-- `radialScalingFlow` is a global characteristic flow for `radialScalingVelocity` on
`univ ×ˢ univ`. -/
theorem isCharFlowOn_radialScaling :
    IsCharFlowOn radialScalingVelocity univ univ radialScalingFlow := by
  refine ⟨fun t _ x _ ↦ by simp, fun _ _ _ _ _ _ ↦ mem_univ _, fun t _ x _ τ _ ↦ ?_⟩
  have hexp := (((hasDerivAt_id τ).sub_const t).exp).smul_const x
  simpa only [radialScalingFlow_apply, radialScalingVelocity_apply, mul_one,
    id_eq] using hexp.hasDerivWithinAt

/-- Exact evaluation of `charDensity q₀ radialScalingFlow t x = q₀ (exp (-t) • x) * exp (-2 * t)`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem charDensity_radialScaling (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    charDensity q₀ radialScalingFlow t x = q₀ (Real.exp (-t) • x) * Real.exp (-2 * t) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t y 0) =
      fun y ↦ Real.exp (-t) • y := by
    ext y i; simp
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-t) • y)
      (Real.exp (-t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).const_smul (Real.exp (-t))
  have hdet :
      (Real.exp (-t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det =
        Real.exp (-2 * t) := by
    change LinearMap.det (Real.exp (-t) • (LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = Real.exp (-2 * t)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      ← Real.exp_natCast_mul]
    ring_nf
  rw [charDensity_apply, hfun, hd.fderiv, hdet]
  simp

/-- **Nontrivial positive witness on `ℝ²`.** For `v t x = x`, `ξ t x τ = exp (τ - t) • x`, and
`q₀ x = ‖x‖ ^ 2`, `charDensity q₀ radialScalingFlow t x = exp (-4 * t) * ‖x‖ ^ 2` is a global
classical continuity solution `IsClassicalContinuitySolution radialScalingVelocity univ univ`. -/
theorem isClassicalContinuitySolution_radialScaling :
    IsClassicalContinuitySolution radialScalingVelocity univ univ
      (fun x ↦ ‖x‖ ^ 2) (charDensity (fun x ↦ ‖x‖ ^ 2) radialScalingFlow) := by
  have hξ0_diff :
      DifferentiableOn ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow p.1 p.2 0) (univ ×ˢ univ) := by
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow p.1 p.2 0) =
        fun p ↦ Real.exp (-p.1) • p.2 := by
      ext p i; simp
    rw [hfun]
    fun_prop
  have hDξ0_diff :
      DifferentiableOn ℝ
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun z ↦ radialScalingFlow p.1 z 0) p.2)
        (univ ×ˢ univ) := by
    have hfun :
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun z ↦ radialScalingFlow p.1 z 0) p.2) =
          fun p ↦ Real.exp (-p.1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      funext p
      have hz : (fun z : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow p.1 z 0) =
          fun z ↦ Real.exp (-p.1) • z := by
        ext z i; simp
      rw [hz]
      exact ((hasFDerivAt_id (𝕜 := ℝ) p.2).const_smul (Real.exp (-p.1))).fderiv
    rw [hfun]
    fun_prop
  refine isClassicalContinuitySolution_charDensity_of_flow_differentiable (mem_univ 0) isOpen_univ
    isCharFlowOn_radialScaling ?_ ?_ ?_ ?_ hξ0_diff hDξ0_diff ?_
  · intro t _ x _ s _
    refine Filter.Eventually.of_forall fun y ↦ ?_
    simp only [radialScalingFlow_apply, smul_smul, ← Real.exp_add]
    ring_nf
  · intro t _ s _ x _
    exact (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp (s - t)) |>.differentiableAt
  · intro t _ x _
    exact differentiableAt_id
  · intro y _
    exact (hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.differentiableAt
  · intro t _ x _
    have hfun : (fun s ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t y s) x) =
        fun s ↦ Real.exp (s - t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      funext s
      exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp (s - t))).fderiv
    rw [hfun]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s - t)) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const t).exp
    have hdrv := hexp.smul_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    have hid : fderiv ℝ (radialScalingVelocity t) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fderiv_fun_id
    simpa only [one_smul, hid] using hdrv.hasDerivWithinAt (s := univ)

/-- **Integral transport witness on `Metric.closedBall 0 1 ⊆ ℝ²`:** for `𝒳 = closedBall 0 1`,
`V = 𝒳.indicator g`, and `q₀_cut = 𝒳.indicator (fun y ↦ ‖y‖ ^ 2)` (at any `t : ℝ`), as well as
for the untruncated initial density `q₀ y = ‖y‖ ^ 2` when `0 ≤ t`, the Eulerian and Lagrangian
integrals agree exactly via `integral_mul_charDensity_eq`. -/
theorem integral_mul_charDensity_radialScaling_closedBall
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∀ t : ℝ,
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Metric.closedBall 0 1).indicator g x *
          charDensity ((Metric.closedBall 0 1).indicator fun y ↦ ‖y‖ ^ 2)
            radialScalingFlow t x =
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Metric.closedBall 0 1).indicator g (radialScalingFlow 0 y t) *
          (Metric.closedBall 0 1).indicator (fun z ↦ ‖z‖ ^ 2) y) ∧
    (∀ t : ℝ, 0 ≤ t →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Metric.closedBall 0 1).indicator g x *
          charDensity (fun y ↦ ‖y‖ ^ 2) radialScalingFlow t x =
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Metric.closedBall 0 1).indicator g (radialScalingFlow 0 y t) * ‖y‖ ^ 2) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hB : MeasurableSet B := measurableSet_closedBall
  have hξ_diff : ∀ t : ℝ, ∀ x ∈ univ,
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t y 0) x := by
    intro t x _
    simp only [radialScalingFlow_apply, zero_sub]
    exact ((hasFDerivAt_id x).const_smul (Real.exp (-t))).differentiableAt
  have hdet_nn : ∀ t : ℝ, ∀ x ∈ univ,
      0 ≤ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t y 0) x).det := by
    intro t x _
    have hd :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-t) • y) x =
          Real.exp (-t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp (-t))).fderiv
    have hdet :
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t y 0) x).det =
          Real.exp (-2 * t) := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t y 0) =
          fun y ↦ Real.exp (-t) • y := by ext y i; simp
      rw [hfun, hd]
      change LinearMap.det (Real.exp (-t) • (LinearMap.id :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
        ← Real.exp_natCast_mul]
      ring_nf
    rw [hdet]
    exact (Real.exp_pos _).le
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · refine integral_mul_charDensity_eq_of_isCharFlowOn (mem_univ 0) (mem_univ t) isOpen_univ
      isCharFlowOn_radialScaling ?_ hB (subset_univ B) (hξ_diff t) (hdet_nn t)
      (fun x hx ↦ indicator_of_notMem hx g)
      (fun y hy ↦ indicator_of_notMem hy (fun z ↦ ‖z‖ ^ 2))
    intro a _ b _ c _ x _
    simp only [radialScalingFlow_apply, smul_smul, ← Real.exp_add]
    ring_nf
  · have himg :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t x 0) '' B ⊆ B := by
      rintro y ⟨x, hx, rfl⟩
      dsimp only
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [radialScalingFlow_apply, zero_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-t) * ‖x‖ ≤ 1 * 1 :=
            mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) hx (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hinj : InjOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t x 0) B := by
      intro x₁ _ x₂ _ h
      have hx : radialScalingFlow 0 (radialScalingFlow t x₁ 0) t =
          radialScalingFlow 0 (radialScalingFlow t x₂ 0) t := congrArg (radialScalingFlow 0 · t) h
      simpa [radialScalingFlow_apply, smul_smul, ← Real.exp_add] using hx
    have h_img := integral_smul_charDensity_eq_image_of_isAddHaarMeasure volume hB
      (fun x _ ↦ hξ_diff t x (mem_univ x)) (fun x _ ↦ hdet_nn t x (mem_univ x))
      hinj
      (fun x _ ↦ by simp [radialScalingFlow_apply, smul_smul, ← Real.exp_add])
      (q₀ := fun y ↦ ‖y‖ ^ 2) (V := B.indicator g)
    have hRHS :
        ∫ y in (fun x : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t x 0) '' B,
          ‖y‖ ^ 2 • B.indicator g (radialScalingFlow 0 y t) =
        ∫ y in B, B.indicator g (radialScalingFlow 0 y t) * ‖y‖ ^ 2 := by
      have himg_meas : MeasurableSet
          ((fun x : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t x 0) '' B) :=
        MeasureTheory.measurable_image_of_fderivWithin hB
          (fun x _ ↦ (hξ_diff t x (mem_univ x)).hasFDerivAt.hasFDerivWithinAt) hinj
      rw [← integral_indicator himg_meas, ← integral_indicator hB]
      congr 1; ext y
      by_cases hy_img :
          y ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ radialScalingFlow t x 0) '' B
      · have hyB : y ∈ B := himg hy_img
        rw [indicator_of_mem hy_img, indicator_of_mem hyB, smul_eq_mul, mul_comm]
      · have hnot : radialScalingFlow 0 y t ∉ B := by
          intro hmem
          apply hy_img
          refine ⟨radialScalingFlow 0 y t, hmem, ?_⟩
          simp [radialScalingFlow_apply, smul_smul, ← Real.exp_add]
        rw [indicator_of_notMem hy_img]
        by_cases hyB : y ∈ B
        · rw [indicator_of_mem hyB, indicator_of_notMem hnot, zero_mul]
        · rw [indicator_of_notMem hyB]
    simpa only [smul_eq_mul, mul_comm] using h_img.trans hRHS

/-- **Negative sharpness witness on `ℝ²`:** omitting the Jacobian determinant factor
`(fderiv ℝ (fun y ↦ ξ t y 0) x).det` in `charDensity` causes `q₀ (radialScalingFlow t x 0)` to
fail `IsClassicalContinuityEquation radialScalingVelocity univ univ` (the time derivative gives
`-2` at `t = 0, x = e₀` whereas `-div(q v)` gives `-4`). -/
theorem not_isClassicalContinuityEquation_radialScaling_noDet :
    ¬ IsClassicalContinuityEquation radialScalingVelocity univ univ
        (fun t (x : EuclideanSpace ℝ (Fin 2)) ↦ ‖radialScalingFlow t x 0‖ ^ 2) := by
  intro h
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ ^ 2 = 1 := by
    have hn : ‖x₀‖ = 1 := by simp [x₀]
    rw [hn, one_pow]
  obtain ⟨hdt, _, _⟩ := h 0 (mem_univ 0) x₀ (mem_univ x₀)
  have hdt_val :
      HasDerivWithinAt (fun s : ℝ ↦ ‖radialScalingFlow s x₀ 0‖ ^ 2) (-2) univ 0 := by
    have hfun : (fun s : ℝ ↦ ‖radialScalingFlow s x₀ 0‖ ^ 2) = fun s ↦ Real.exp (-2 * s) := by
      ext s
      rw [radialScalingFlow_apply, zero_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        mul_pow, hx₀_norm, mul_one, ← Real.exp_natCast_mul]
      ring_nf
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).exp
    exact hd.hasDerivWithinAt
  have hdiv_val :
      spatialDiv (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖radialScalingFlow 0 y 0‖ ^ 2 • radialScalingVelocity 0 y) x₀ = 4 := by
    have hfun :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖radialScalingFlow 0 y 0‖ ^ 2 • radialScalingVelocity 0 y) =
          fun y ↦ ‖y‖ ^ 2 • y := by
      ext y i; simp [radialScalingFlow_apply, radialScalingVelocity_apply]
    rw [hfun]
    have hphi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ x₀) x₀ := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) x₀).norm_sq
    rw [spatialDiv_smul hphi.differentiableAt differentiableAt_fun_id]
    have hgrad : spatialGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x₀ = (2 : ℝ) • x₀ := by
      ext i
      simp [spatialGrad_apply, partialDeriv_apply, hphi.fderiv, two_mul,
        EuclideanSpace.inner_single_right]
    have hdiv_id : spatialDiv (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x₀ = 2 := by
      rw [spatialDiv_eq_trace_fderiv differentiableAt_fun_id, fderiv_fun_id]
      simp [LinearMap.trace_id]
    rw [hgrad, hdiv_id, real_inner_smul_left, real_inner_self_eq_norm_sq, hx₀_norm]
    norm_num
  have heq := uniqueDiffWithinAt_univ.eq_deriv univ hdt hdt_val
  rw [hdiv_val] at heq
  norm_num at heq

end RadialScalingWitness

end TauCeti.PDE
