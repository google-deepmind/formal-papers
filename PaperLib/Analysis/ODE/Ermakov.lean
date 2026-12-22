module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.SpecialFunctions.Airy

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ermakov–Pinney Equations, Ermakov–Lewis Invariants, Pinney Superposition, and Airy Modes

Real scalar theory of the Ermakov–Pinney equation `Ψ''(z) + q(z) * Ψ(z) = k * Ψ(z) ^ (-3)` and
auxiliary Hill equation `Ω''(z) + q(z) * Ω(z) = 0`: solution-space algebra, Abel–Liouville
Wronskian constancy and basis spanning, polarized Ermakov–Lewis invariants, Pinney's nonlinear
superposition principle with uniqueness/IVP/BVP theorems, involutory Courant–Snyder gauge-time
autonomisation, and affine Airy–Ermakov theory for `q(z) = a * z + b` (`a ≠ 0`) and `q(z) = -z`.

## Main declarations

* `IsHillLinearSolOn`, `IsHillLinearSol`, `IsErmakovSolOn`, `IsErmakovSol`
* `scalarWronskian_eq_of_isHillLinearSolOn`, `ermakovInvariant`, `ermakovPolarInvariant`
* `ermakovQuadForm`, `ermakovSuperposition`, `isErmakovSol_ermakovSuperposition`
* `ermakovGaugeScale`, `ermakovDualModulation`, `isErmakovSol_ermakovGaugeScale_comp_iff`
* `airyErmakovScale`, `airyErmakovAi`, `airyErmakovBi`, `isErmakovSol_ermakovSuperposition_airy`

## References

* Colin Rogers, Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction:
  nonlinear superposition principle and reciprocal transformation applications*,
  arXiv:2508.17421 (2025) (CC BY 4.0). -/

public section

open Filter Set
open scoped ContDiff Topology

namespace PaperLib.ODE

/-! ### 1. Linear Auxiliary Hill ODE and Classical Ermakov–Pinney ODE -/

/-- A real profile `Ω : ℝ → ℝ` solves `Ω''(z) + q(z) * Ω(z) = 0` on `S ⊆ ℝ` if `Ω` and
`deriv Ω` are differentiable at each `z ∈ S` and satisfy the ODE there. -/
@[expose] def IsHillLinearSolOn (q Ω : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ z ∈ S, DifferentiableAt ℝ Ω z ∧ DifferentiableAt ℝ (deriv Ω) z ∧
    deriv (deriv Ω) z + q z * Ω z = 0

/-- Definitional unfolding of `PaperLib.ODE.IsHillLinearSolOn`. -/
theorem isHillLinearSolOn_def (q Ω : ℝ → ℝ) (S : Set ℝ) :
    IsHillLinearSolOn q Ω S = (∀ z ∈ S, DifferentiableAt ℝ Ω z ∧
      DifferentiableAt ℝ (deriv Ω) z ∧ deriv (deriv Ω) z + q z * Ω z = 0) := rfl

/-- Pointwise characterization of `PaperLib.ODE.IsHillLinearSolOn`. -/
@[grind =] theorem isHillLinearSolOn_iff {q Ω : ℝ → ℝ} {S : Set ℝ} :
    IsHillLinearSolOn q Ω S ↔ ∀ z ∈ S, DifferentiableAt ℝ Ω z ∧
      DifferentiableAt ℝ (deriv Ω) z ∧ deriv (deriv Ω) z + q z * Ω z = 0 := Iff.rfl

/-- A real profile `Ω : ℝ → ℝ` solves `Ω''(z) + q(z) * Ω(z) = 0` globally on `ℝ`. -/
@[expose] def IsHillLinearSol (q Ω : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, DifferentiableAt ℝ Ω z ∧ DifferentiableAt ℝ (deriv Ω) z ∧
    deriv (deriv Ω) z + q z * Ω z = 0

/-- Definitional unfolding of `PaperLib.ODE.IsHillLinearSol`. -/
theorem isHillLinearSol_def (q Ω : ℝ → ℝ) :
    IsHillLinearSol q Ω = (∀ z : ℝ, DifferentiableAt ℝ Ω z ∧
      DifferentiableAt ℝ (deriv Ω) z ∧ deriv (deriv Ω) z + q z * Ω z = 0) := rfl

/-- Pointwise characterization of `PaperLib.ODE.IsHillLinearSol`. -/
@[grind =] theorem isHillLinearSol_iff {q Ω : ℝ → ℝ} :
    IsHillLinearSol q Ω ↔ ∀ z : ℝ, DifferentiableAt ℝ Ω z ∧
      DifferentiableAt ℝ (deriv Ω) z ∧ deriv (deriv Ω) z + q z * Ω z = 0 := Iff.rfl

/-- Solving the Hill linear equation on `Set.univ` is equivalent to solving it globally on `ℝ`. -/
theorem isHillLinearSolOn_univ {q Ω : ℝ → ℝ} :
    IsHillLinearSolOn q Ω Set.univ ↔ IsHillLinearSol q Ω := by
  simp [isHillLinearSolOn_iff, isHillLinearSol_iff]

/-- Every global Hill linear solution restricts to any subset `S ⊆ ℝ`. -/
theorem IsHillLinearSol.isHillLinearSolOn {q Ω : ℝ → ℝ} (h : IsHillLinearSol q Ω) (S : Set ℝ) :
    IsHillLinearSolOn q Ω S := fun z _ ↦ h z

/-- Subset monotonicity of `PaperLib.ODE.IsHillLinearSolOn`. -/
theorem IsHillLinearSolOn.mono {q Ω : ℝ → ℝ} {S T : Set ℝ} (h : IsHillLinearSolOn q Ω T)
    (hST : S ⊆ T) : IsHillLinearSolOn q Ω S := fun z hz ↦ h z (hST hz)

/-- Pointwise extraction of `deriv (deriv Ω) z = -q z * Ω z` from `IsHillLinearSolOn`. -/
theorem IsHillLinearSolOn.deriv_deriv_eq {q Ω : ℝ → ℝ} {S : Set ℝ} (h : IsHillLinearSolOn q Ω S)
    {z : ℝ} (hz : z ∈ S) : deriv (deriv Ω) z = -q z * Ω z := by linarith [(h z hz).2.2]

/-- Pointwise extraction of `deriv (deriv Ω) z = -q z * Ω z` from `IsHillLinearSol`. -/
theorem IsHillLinearSol.deriv_deriv_eq {q Ω : ℝ → ℝ} (h : IsHillLinearSol q Ω) (z : ℝ) :
    deriv (deriv Ω) z = -q z * Ω z := by linarith [(h z).2.2]

/-- Every global Hill linear solution is differentiable on `ℝ`. -/
theorem IsHillLinearSol.differentiable {q Ω : ℝ → ℝ} (h : IsHillLinearSol q Ω) :
    Differentiable ℝ Ω := fun z ↦ (h z).1

/-- The first derivative of every global Hill linear solution is differentiable on `ℝ`. -/
theorem IsHillLinearSol.differentiable_deriv {q Ω : ℝ → ℝ} (h : IsHillLinearSol q Ω) :
    Differentiable ℝ (deriv Ω) := fun z ↦ (h z).2.1

/-- The zero profile solves the homogeneous Hill linear equation on any subset `S ⊆ ℝ`. -/
theorem isHillLinearSolOn_zero (q : ℝ → ℝ) (S : Set ℝ) : IsHillLinearSolOn q (fun _ ↦ 0) S :=
  fun _ _ ↦ by simp [deriv_const]

/-- The zero profile solves the homogeneous Hill linear equation globally on `ℝ`. -/
theorem isHillLinearSol_zero (q : ℝ → ℝ) : IsHillLinearSol q (fun _ ↦ 0) :=
  isHillLinearSolOn_univ.mp (isHillLinearSolOn_zero q Set.univ)

/-- Negation invariance of `PaperLib.ODE.IsHillLinearSolOn` on any subset `S ⊆ ℝ`. -/
theorem IsHillLinearSolOn.neg {q Ω : ℝ → ℝ} {S : Set ℝ} (h : IsHillLinearSolOn q Ω S) :
    IsHillLinearSolOn q (-Ω) S := fun z hz ↦ by
  obtain ⟨hd, hd', _⟩ := h z hz
  have hneg : deriv (-Ω) = -deriv Ω := funext fun _ ↦ deriv.neg
  refine ⟨hd.neg, hneg ▸ hd'.neg, ?_⟩; rw [hneg, deriv.neg, Pi.neg_apply]; linarith

/-- Scalar multiplication closure of `PaperLib.ODE.IsHillLinearSolOn` on any subset `S ⊆ ℝ`. -/
theorem IsHillLinearSolOn.const_mul {q Ω : ℝ → ℝ} {S : Set ℝ} (h : IsHillLinearSolOn q Ω S)
    (c : ℝ) : IsHillLinearSolOn q (fun z ↦ c * Ω z) S := fun z hz ↦ by
  obtain ⟨hd, hd', hode⟩ := h z hz
  have hcmul : deriv (fun w ↦ c * Ω w) = fun w ↦ c * deriv Ω w :=
    funext fun _ ↦ deriv_const_mul_field c
  refine ⟨hd.const_mul c, hcmul ▸ hd'.const_mul c, ?_⟩
  rw [hcmul, deriv_const_mul_field c]; linear_combination c * hode

/-- Addition closure of `PaperLib.ODE.IsHillLinearSolOn` on an open subset `S ⊆ ℝ`. -/
theorem IsHillLinearSolOn.add {q Ω₁ Ω₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h₁ : IsHillLinearSolOn q Ω₁ S) (h₂ : IsHillLinearSolOn q Ω₂ S) :
    IsHillLinearSolOn q (fun z ↦ Ω₁ z + Ω₂ z) S := fun z hz ↦ by
  have hev : deriv (fun w ↦ Ω₁ w + Ω₂ w) =ᶠ[𝓝 z] fun w ↦ deriv Ω₁ w + deriv Ω₂ w := by
    filter_upwards [hS.mem_nhds hz] with w hw using deriv_add (h₁ w hw).1 (h₂ w hw).1
  have hd' : HasDerivAt (deriv (fun w ↦ Ω₁ w + Ω₂ w))
      (deriv (deriv Ω₁) z + deriv (deriv Ω₂) z) z :=
    (((h₁ z hz).2.1.hasDerivAt).add ((h₂ z hz).2.1.hasDerivAt)).congr_of_eventuallyEq hev
  refine ⟨(h₁ z hz).1.add (h₂ z hz).1, hd'.differentiableAt, ?_⟩
  rw [hd'.deriv]; linear_combination (h₁ z hz).2.2 + (h₂ z hz).2.2

/-- Subtraction closure of `PaperLib.ODE.IsHillLinearSolOn` on an open subset `S ⊆ ℝ`. -/
theorem IsHillLinearSolOn.sub {q Ω₁ Ω₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h₁ : IsHillLinearSolOn q Ω₁ S) (h₂ : IsHillLinearSolOn q Ω₂ S) :
    IsHillLinearSolOn q (fun z ↦ Ω₁ z - Ω₂ z) S := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using h₁.add hS h₂.neg

/-- Linear-combination closure of `PaperLib.ODE.IsHillLinearSolOn` on an open subset `S ⊆ ℝ`. -/
theorem IsHillLinearSolOn.linear_combination {q Ω₁ Ω₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h₁ : IsHillLinearSolOn q Ω₁ S) (h₂ : IsHillLinearSolOn q Ω₂ S) (c₁ c₂ : ℝ) :
    IsHillLinearSolOn q (fun z ↦ c₁ * Ω₁ z + c₂ * Ω₂ z) S :=
  (h₁.const_mul c₁).add hS (h₂.const_mul c₂)

/-- Negation invariance of `PaperLib.ODE.IsHillLinearSol`. -/
theorem IsHillLinearSol.neg {q Ω : ℝ → ℝ} (h : IsHillLinearSol q Ω) : IsHillLinearSol q (-Ω) :=
  isHillLinearSolOn_univ.mp (h.isHillLinearSolOn Set.univ).neg

/-- Scalar multiplication closure of `PaperLib.ODE.IsHillLinearSol`. -/
theorem IsHillLinearSol.const_mul {q Ω : ℝ → ℝ} (h : IsHillLinearSol q Ω) (c : ℝ) :
    IsHillLinearSol q (fun z ↦ c * Ω z) :=
  isHillLinearSolOn_univ.mp ((h.isHillLinearSolOn Set.univ).const_mul c)

/-- Addition closure of `PaperLib.ODE.IsHillLinearSol`. -/
theorem IsHillLinearSol.add {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSol q Ω₁)
    (h₂ : IsHillLinearSol q Ω₂) : IsHillLinearSol q (fun z ↦ Ω₁ z + Ω₂ z) :=
  isHillLinearSolOn_univ.mp
    ((h₁.isHillLinearSolOn Set.univ).add isOpen_univ (h₂.isHillLinearSolOn Set.univ))

/-- Subtraction closure of `PaperLib.ODE.IsHillLinearSol`. -/
theorem IsHillLinearSol.sub {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSol q Ω₁)
    (h₂ : IsHillLinearSol q Ω₂) : IsHillLinearSol q (fun z ↦ Ω₁ z - Ω₂ z) := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using h₁.add h₂.neg

/-- Linear-combination closure of `PaperLib.ODE.IsHillLinearSol` on `ℝ`. -/
theorem IsHillLinearSol.linear_combination {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSol q Ω₁)
    (h₂ : IsHillLinearSol q Ω₂) (c₁ c₂ : ℝ) : IsHillLinearSol q (fun z ↦ c₁ * Ω₁ z + c₂ * Ω₂ z) :=
  (h₁.const_mul c₁).add (h₂.const_mul c₂)

/-- A real profile `Ψ : ℝ → ℝ` solves `Ψ''(z) + q(z) * Ψ(z) = k * Ψ(z) ^ (-3)` on `S ⊆ ℝ`. -/
@[expose] def IsErmakovSolOn (q : ℝ → ℝ) (k : ℝ) (Ψ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ z ∈ S, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧ DifferentiableAt ℝ (deriv Ψ) z ∧
    deriv (deriv Ψ) z + q z * Ψ z = k * (Ψ z) ^ (-3 : ℤ)

/-- Definitional unfolding of `PaperLib.ODE.IsErmakovSolOn`. -/
theorem isErmakovSolOn_def (q : ℝ → ℝ) (k : ℝ) (Ψ : ℝ → ℝ) (S : Set ℝ) :
    IsErmakovSolOn q k Ψ S = (∀ z ∈ S, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧
      DifferentiableAt ℝ (deriv Ψ) z ∧ deriv (deriv Ψ) z + q z * Ψ z = k * (Ψ z) ^ (-3 : ℤ)) := rfl

/-- Pointwise characterization of `PaperLib.ODE.IsErmakovSolOn`. -/
@[grind =] theorem isErmakovSolOn_iff {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} {S : Set ℝ} :
    IsErmakovSolOn q k Ψ S ↔ ∀ z ∈ S, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧
      DifferentiableAt ℝ (deriv Ψ) z ∧ deriv (deriv Ψ) z + q z * Ψ z = k * (Ψ z) ^ (-3 : ℤ) :=
  Iff.rfl

/-- A real profile `Ψ : ℝ → ℝ` solves `Ψ''(z) + q(z) * Ψ(z) = k * Ψ(z) ^ (-3)` globally on `ℝ`. -/
@[expose] def IsErmakovSol (q : ℝ → ℝ) (k : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧ DifferentiableAt ℝ (deriv Ψ) z ∧
    deriv (deriv Ψ) z + q z * Ψ z = k * (Ψ z) ^ (-3 : ℤ)

/-- Definitional unfolding of `PaperLib.ODE.IsErmakovSol`. -/
theorem isErmakovSol_def (q : ℝ → ℝ) (k : ℝ) (Ψ : ℝ → ℝ) :
    IsErmakovSol q k Ψ = (∀ z : ℝ, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧
      DifferentiableAt ℝ (deriv Ψ) z ∧ deriv (deriv Ψ) z + q z * Ψ z = k * (Ψ z) ^ (-3 : ℤ)) := rfl

/-- Pointwise characterization of `PaperLib.ODE.IsErmakovSol`. -/
@[grind =] theorem isErmakovSol_iff {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} :
    IsErmakovSol q k Ψ ↔ ∀ z : ℝ, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧
      DifferentiableAt ℝ (deriv Ψ) z ∧ deriv (deriv Ψ) z + q z * Ψ z = k * (Ψ z) ^ (-3 : ℤ) :=
  Iff.rfl

/-- Solving the Ermakov–Pinney equation on `Set.univ` is equivalent to solving it globally. -/
theorem isErmakovSolOn_univ {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} :
    IsErmakovSolOn q k Ψ Set.univ ↔ IsErmakovSol q k Ψ := by
  simp [isErmakovSolOn_iff, isErmakovSol_iff]

/-- Restriction of a global Ermakov–Pinney solution to any subset `S ⊆ ℝ`. -/
theorem IsErmakovSol.isErmakovSolOn {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} (h : IsErmakovSol q k Ψ)
    (S : Set ℝ) : IsErmakovSolOn q k Ψ S := fun z _ ↦ h z

/-- Subset monotonicity of `PaperLib.ODE.IsErmakovSolOn`. -/
theorem IsErmakovSolOn.mono {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} {S T : Set ℝ}
    (h : IsErmakovSolOn q k Ψ T) (hST : S ⊆ T) : IsErmakovSolOn q k Ψ S := fun z hz ↦ h z (hST hz)

private lemma mul_zpow_neg_three_eq_div_pow_three (k x : ℝ) : k * x ^ (-3 : ℤ) = k / x ^ 3 := by
  rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]

private lemma neg_zpow_neg_three (x : ℝ) : (-x) ^ (-3 : ℤ) = -(x ^ (-3 : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, Odd.neg_pow (by decide : Odd 3), inv_neg]

/-- Sign-reflection invariance of `PaperLib.ODE.IsErmakovSolOn`. -/
theorem IsErmakovSolOn.neg {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} {S : Set ℝ}
    (h : IsErmakovSolOn q k Ψ S) : IsErmakovSolOn q k (-Ψ) S := fun z hz ↦ by
  obtain ⟨hne, hd, hd', _⟩ := h z hz
  have hneg : deriv (-Ψ) = -deriv Ψ := funext fun _ ↦ deriv.neg
  refine ⟨neg_ne_zero.mpr hne, hd.neg, hneg ▸ hd'.neg, ?_⟩
  rw [hneg, deriv.neg, Pi.neg_apply, neg_zpow_neg_three]; linarith

/-- Global sign-reflection invariance of `PaperLib.ODE.IsErmakovSol`. -/
theorem IsErmakovSol.neg {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} (h : IsErmakovSol q k Ψ) :
    IsErmakovSol q k (-Ψ) := isErmakovSolOn_univ.mp (h.isErmakovSolOn Set.univ).neg

/-- Algebraic characterization of `PaperLib.ODE.IsErmakovSolOn` in `k / Ψ z ^ 3` form. -/
theorem isErmakovSolOn_iff_div_pow_three {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} {S : Set ℝ} :
    IsErmakovSolOn q k Ψ S ↔ ∀ z ∈ S, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧
      DifferentiableAt ℝ (deriv Ψ) z ∧ deriv (deriv Ψ) z + q z * Ψ z = k / (Ψ z) ^ 3 := by
  simp only [isErmakovSolOn_iff, mul_zpow_neg_three_eq_div_pow_three]

/-- Algebraic characterization of `PaperLib.ODE.IsErmakovSol` in `k / Ψ z ^ 3` form. -/
theorem isErmakovSol_iff_div_pow_three {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} :
    IsErmakovSol q k Ψ ↔ ∀ z : ℝ, Ψ z ≠ 0 ∧ DifferentiableAt ℝ Ψ z ∧
      DifferentiableAt ℝ (deriv Ψ) z ∧ deriv (deriv Ψ) z + q z * Ψ z = k / (Ψ z) ^ 3 := by
  simp only [isErmakovSol_iff, mul_zpow_neg_three_eq_div_pow_three]

/-- For `0 < Ψ z` on `S`, `PaperLib.ODE.IsErmakovSolOn` is equivalent to the `Real.rpow` form. -/
theorem isErmakovSolOn_iff_rpow_of_pos {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} {S : Set ℝ}
    (hpos : ∀ z ∈ S, 0 < Ψ z) :
    IsErmakovSolOn q k Ψ S ↔ ∀ z ∈ S, DifferentiableAt ℝ Ψ z ∧ DifferentiableAt ℝ (deriv Ψ) z ∧
      deriv (deriv Ψ) z + q z * Ψ z = k * Real.rpow (Ψ z) (-3) := by
  rw [isErmakovSolOn_iff]; refine forall₂_congr fun z hz ↦ ?_
  rw [show Real.rpow (Ψ z) (-3 : ℝ) = (Ψ z) ^ (-3 : ℤ) by simp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos z hz).ne', h⟩⟩

/-- For `0 < Ψ z` on `ℝ`, `PaperLib.ODE.IsErmakovSol` is equivalent to the `Real.rpow` form. -/
theorem isErmakovSol_iff_rpow_of_pos {q : ℝ → ℝ} {k : ℝ} {Ψ : ℝ → ℝ} (hpos : ∀ z : ℝ, 0 < Ψ z) :
    IsErmakovSol q k Ψ ↔ ∀ z : ℝ, DifferentiableAt ℝ Ψ z ∧ DifferentiableAt ℝ (deriv Ψ) z ∧
      deriv (deriv Ψ) z + q z * Ψ z = k * Real.rpow (Ψ z) (-3) := by
  rw [← isErmakovSolOn_univ, isErmakovSolOn_iff_rpow_of_pos (fun z _ ↦ hpos z)]; simp

/-! ### 2. Abel–Liouville Wronskian Constancy and the Ermakov–Lewis Invariant -/

/-- Pointwise vanishing derivative of the scalar Wronskian of two Hill solutions on `S`. -/
theorem hasDerivAt_scalarWronskian_of_isHillLinearSolOn {q Ω₁ Ω₂ : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsHillLinearSolOn q Ω₁ S) (h₂ : IsHillLinearSolOn q Ω₂ S) {z : ℝ} (hz : z ∈ S) :
    HasDerivAt (TauCeti.scalarWronskian Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂)) 0 z := by
  rw [TauCeti.scalarWronskian_def]
  refine (((h₁ z hz).1.hasDerivAt.mul (h₂ z hz).2.1.hasDerivAt).sub
    ((h₁ z hz).2.1.hasDerivAt.mul (h₂ z hz).1.hasDerivAt)).congr_deriv ?_
  rw [h₁.deriv_deriv_eq hz, h₂.deriv_deriv_eq hz]; ring

/-- **Abel–Liouville Wronskian constancy on order-connected subsets** (`TauCeti.scalarWronskian`).
-/
theorem scalarWronskian_eq_of_isHillLinearSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J) (h₂ : IsHillLinearSolOn q Ω₂ J)
    {z z₀ : ℝ} (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    TauCeti.scalarWronskian Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) z =
      TauCeti.scalarWronskian Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) z₀ :=
  TauCeti.scalarWronskian_eq_of_sturmLiouville hJ (fun _ _ ↦ one_ne_zero)
    (fun w hw ↦ by simpa only [div_one] using (h₁ w hw).1.hasDerivAt.hasDerivWithinAt)
    (fun w hw ↦ by
      simpa only [h₁.deriv_deriv_eq hw] using (h₁ w hw).2.1.hasDerivAt.hasDerivWithinAt)
    (fun w hw ↦ by simpa only [div_one] using (h₂ w hw).1.hasDerivAt.hasDerivWithinAt)
    (fun w hw ↦ by
      simpa only [h₂.deriv_deriv_eq hw] using (h₂ w hw).2.1.hasDerivAt.hasDerivWithinAt)
    hz₀ hz

/-- **Abel–Liouville Wronskian constancy on convex subsets** (`TauCeti.scalarWronskian`). -/
theorem scalarWronskian_eq_of_isHillLinearSolOn_convex {J : Set ℝ} (hJ : Convex ℝ J)
    {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J) (h₂ : IsHillLinearSolOn q Ω₂ J)
    {z z₀ : ℝ} (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    TauCeti.scalarWronskian Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) z =
      TauCeti.scalarWronskian Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) z₀ :=
  scalarWronskian_eq_of_isHillLinearSolOn hJ.ordConnected h₁ h₂ hz hz₀

/-- Explicit determinant-difference Wronskian constancy on order-connected subsets `J ⊆ ℝ`. -/
theorem wronskian_eq_of_isHillLinearSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J) (h₂ : IsHillLinearSolOn q Ω₂ J)
    {z z₀ : ℝ} (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z = Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ :=
  by simpa only [TauCeti.scalarWronskian_deriv_apply] using
    scalarWronskian_eq_of_isHillLinearSolOn hJ h₁ h₂ hz hz₀

/-- **Global Abel–Liouville Wronskian constancy** in `TauCeti.scalarWronskian` form. -/
theorem scalarWronskian_eq_of_isHillLinearSol {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSol q Ω₁)
    (h₂ : IsHillLinearSol q Ω₂) (z z₀ : ℝ) :
    TauCeti.scalarWronskian Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) z =
      TauCeti.scalarWronskian Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) z₀ :=
  TauCeti.scalarWronskian_eq_of_hasDerivAt (q := fun w ↦ -q w) (fun w ↦ (h₂ w).1.hasDerivAt)
    (fun w ↦ by simpa only [h₂.deriv_deriv_eq w] using (h₂ w).2.1.hasDerivAt)
    (fun w ↦ (h₁ w).1.hasDerivAt)
    (fun w ↦ by simpa only [h₁.deriv_deriv_eq w] using (h₁ w).2.1.hasDerivAt) z z₀

/-- Explicit determinant-difference form of global Wronskian constancy. -/
theorem wronskian_eq_of_isHillLinearSol {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSol q Ω₁)
    (h₂ : IsHillLinearSol q Ω₂) (z z₀ : ℝ) :
    Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z = Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ :=
  by simpa only [TauCeti.scalarWronskian_deriv_apply] using
    scalarWronskian_eq_of_isHillLinearSol h₁ h₂ z z₀

/-- Nonvanishing of the scalar Wronskian at `z` precludes a simultaneous zero of `Ω₁` and `Ω₂`. -/
theorem ne_zero_or_ne_zero_of_wronskian_ne_zero {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ}
    (hW : Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z ≠ 0) : Ω₁ z ≠ 0 ∨ Ω₂ z ≠ 0 := by
  by_contra! hzero; apply hW; rw [hzero.1, hzero.2, zero_mul, mul_zero, sub_self]

/-- Nonvanishing Wronskian of Hill solutions on order-connected `J` precludes common zeros. -/
theorem ne_zero_or_ne_zero_of_isHillLinearSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J) (h₂ : IsHillLinearSolOn q Ω₂ J)
    {z₀ : ℝ} (hz₀ : z₀ ∈ J) (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0)
    {z : ℝ} (hz : z ∈ J) : Ω₁ z ≠ 0 ∨ Ω₂ z ≠ 0 :=
  ne_zero_or_ne_zero_of_wronskian_ne_zero
    ((wronskian_eq_of_isHillLinearSolOn hJ h₁ h₂ hz hz₀).symm ▸ hW)

/-- **Linear independence on open sets from nonvanishing Wronskian.** -/
theorem linearIndependent_restrict_of_wronskian_ne_zero {S : Set ℝ} (hS : IsOpen S)
    {Ω₁ Ω₂ : ℝ → ℝ} {z₀ : ℝ} (hz₀ : z₀ ∈ S)
    (h₁ : DifferentiableAt ℝ Ω₁ z₀) (h₂ : DifferentiableAt ℝ Ω₂ z₀)
    (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0) :
    LinearIndependent ℝ ![fun x : S ↦ Ω₁ x.val, fun x : S ↦ Ω₂ x.val] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hcomb : (fun z : ℝ ↦ c 0 * Ω₁ z + c 1 * Ω₂ z) =ᶠ[𝓝 z₀] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hS.mem_nhds hz₀] with z hz
    simpa [Fin.sum_univ_two] using congr_fun hc ⟨z, hz⟩
  have hval : c 0 * Ω₁ z₀ + c 1 * Ω₂ z₀ = 0 := hcomb.eq_of_nhds
  have hd : HasDerivAt (fun z : ℝ ↦ c 0 * Ω₁ z + c 1 * Ω₂ z)
      (c 0 * deriv Ω₁ z₀ + c 1 * deriv Ω₂ z₀) z₀ :=
    (h₁.hasDerivAt.const_mul (c 0)).add (h₂.hasDerivAt.const_mul (c 1))
  have hder : c 0 * deriv Ω₁ z₀ + c 1 * deriv Ω₂ z₀ = 0 := by
    rw [← hd.deriv, hcomb.deriv_eq, deriv_const]
  have hc0 : c 0 = 0 := mul_left_cancel₀ hW (by
    rw [show (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀) * c 0 =
      (c 0 * Ω₁ z₀ + c 1 * Ω₂ z₀) * deriv Ω₂ z₀ - (c 0 * deriv Ω₁ z₀ + c 1 * deriv Ω₂ z₀) * Ω₂ z₀
      by ring, hval, hder]; ring)
  have hc1 : c 1 = 0 := mul_left_cancel₀ hW (by
    rw [show (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀) * c 1 =
      Ω₁ z₀ * (c 0 * deriv Ω₁ z₀ + c 1 * deriv Ω₂ z₀) - deriv Ω₁ z₀ * (c 0 * Ω₁ z₀ + c 1 * Ω₂ z₀)
      by ring, hval, hder]; ring)
  intro i; fin_cases i <;> assumption

/-- **Global linear independence on `ℝ` from nonvanishing Wronskian.** -/
theorem linearIndependent_of_wronskian_ne_zero {Ω₁ Ω₂ : ℝ → ℝ} {z₀ : ℝ}
    (h₁ : DifferentiableAt ℝ Ω₁ z₀) (h₂ : DifferentiableAt ℝ Ω₂ z₀)
    (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0) :
    LinearIndependent ℝ ![Ω₁, Ω₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hres := linearIndependent_restrict_of_wronskian_ne_zero isOpen_univ (mem_univ z₀) h₁ h₂ hW
  rw [Fintype.linearIndependent_iff] at hres
  exact hres c (funext fun x ↦ by simpa [Fin.sum_univ_two] using congr_fun hc x.val)

/-- **Fundamental-basis spanning representation on order-connected sets.** -/
theorem eq_linear_combination_of_isHillLinearSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q Ω₁ Ω₂ Ω : ℝ → ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J) (h₂ : IsHillLinearSolOn q Ω₂ J)
    (h : IsHillLinearSolOn q Ω J) {z₀ : ℝ} (hz₀ : z₀ ∈ J)
    (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0) {z : ℝ} (hz : z ∈ J) :
    Ω z =
      ((Ω z₀ * deriv Ω₂ z₀ - deriv Ω z₀ * Ω₂ z₀) /
          (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀)) * Ω₁ z +
        ((Ω₁ z₀ * deriv Ω z₀ - deriv Ω₁ z₀ * Ω z₀) /
          (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀)) * Ω₂ z := by
  set W := Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀
  have hW_z := wronskian_eq_of_isHillLinearSolOn hJ h₁ h₂ hz hz₀
  have hW_a : Ω z * deriv Ω₂ z - deriv Ω z * Ω₂ z =
      ((Ω z₀ * deriv Ω₂ z₀ - deriv Ω z₀ * Ω₂ z₀) / W) * W := by
    rw [wronskian_eq_of_isHillLinearSolOn hJ h h₂ hz hz₀, div_mul_cancel₀ _ hW]
  have hW_b : Ω₁ z * deriv Ω z - deriv Ω₁ z * Ω z =
      ((Ω₁ z₀ * deriv Ω z₀ - deriv Ω₁ z₀ * Ω z₀) / W) * W := by
    rw [wronskian_eq_of_isHillLinearSolOn hJ h₁ h hz hz₀, div_mul_cancel₀ _ hW]
  apply mul_left_cancel₀ hW
  rw [show W * Ω z = Ω₁ z * (Ω z * deriv Ω₂ z - deriv Ω z * Ω₂ z) +
      Ω₂ z * (Ω₁ z * deriv Ω z - deriv Ω₁ z * Ω z) by dsimp only [W]; rw [← hW_z]; ring,
    hW_a, hW_b]; ring

/-- **Global fundamental-basis spanning representation on `ℝ`.** -/
theorem eq_linear_combination_of_isHillLinearSol {q Ω₁ Ω₂ Ω : ℝ → ℝ}
    (h₁ : IsHillLinearSol q Ω₁) (h₂ : IsHillLinearSol q Ω₂) (h : IsHillLinearSol q Ω)
    (z₀ : ℝ) (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0) (z : ℝ) :
    Ω z =
      ((Ω z₀ * deriv Ω₂ z₀ - deriv Ω z₀ * Ω₂ z₀) /
          (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀)) * Ω₁ z +
        ((Ω₁ z₀ * deriv Ω z₀ - deriv Ω₁ z₀ * Ω z₀) /
          (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀)) * Ω₂ z :=
  eq_linear_combination_of_isHillLinearSolOn ordConnected_univ
    (h₁.isHillLinearSolOn Set.univ) (h₂.isHillLinearSolOn Set.univ) (h.isHillLinearSolOn Set.univ)
    (mem_univ z₀) hW (mem_univ z)

/-- The **Ermakov–Lewis invariant** pairing `(Ω, Ω')` and `(Ψ, Ψ')` at coupling `k : ℝ`:
`I(z) = (Ω z * Ψ' z - Ω' z * Ψ z) ^ 2 + k * (Ω z / Ψ z) ^ 2`. -/
@[expose] noncomputable def ermakovInvariant (k : ℝ) (Ω Ω' Ψ Ψ' : ℝ → ℝ) (z : ℝ) : ℝ :=
  (Ω z * Ψ' z - Ω' z * Ψ z) ^ 2 + k * (Ω z / Ψ z) ^ 2

/-- Function-level unfolding of `PaperLib.ODE.ermakovInvariant`. -/
theorem ermakovInvariant_def (k : ℝ) (Ω Ω' Ψ Ψ' : ℝ → ℝ) : ermakovInvariant k Ω Ω' Ψ Ψ' =
    fun z ↦ (Ω z * Ψ' z - Ω' z * Ψ z) ^ 2 + k * (Ω z / Ψ z) ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.ODE.ermakovInvariant`. -/
@[simp, grind =] theorem ermakovInvariant_apply (k : ℝ) (Ω Ω' Ψ Ψ' : ℝ → ℝ) (z : ℝ) :
    ermakovInvariant k Ω Ω' Ψ Ψ' z = (Ω z * Ψ' z - Ω' z * Ψ z) ^ 2 + k * (Ω z / Ψ z) ^ 2 := rfl

/-- Expression of `PaperLib.ODE.ermakovInvariant` in terms of `TauCeti.scalarWronskian`. -/
theorem ermakovInvariant_eq_scalarWronskian_sq_add (k : ℝ) (Ω Ω' Ψ Ψ' : ℝ → ℝ) (z : ℝ) :
    ermakovInvariant k Ω Ω' Ψ Ψ' z =
      (TauCeti.scalarWronskian Ω Ω' Ψ Ψ' z) ^ 2 + k * (Ω z / Ψ z) ^ 2 := by
  rw [ermakovInvariant_apply, TauCeti.scalarWronskian_apply]

/-- The **polarized Ermakov–Lewis invariant** `J_k(Ω₁, Ω₂; Ψ)(z)` at coupling `k : ℝ`. -/
@[expose] noncomputable def ermakovPolarInvariant (k : ℝ) (Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ)
    (z : ℝ) : ℝ :=
  (Ω₁ z * Ψ' z - Ω₁' z * Ψ z) * (Ω₂ z * Ψ' z - Ω₂' z * Ψ z) + k * (Ω₁ z * Ω₂ z / Ψ z ^ 2)

/-- Function-level unfolding of `PaperLib.ODE.ermakovPolarInvariant`. -/
theorem ermakovPolarInvariant_def (k : ℝ) (Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ) :
    ermakovPolarInvariant k Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' = fun z ↦
      (Ω₁ z * Ψ' z - Ω₁' z * Ψ z) * (Ω₂ z * Ψ' z - Ω₂' z * Ψ z) + k * (Ω₁ z * Ω₂ z / Ψ z ^ 2) :=
  rfl

/-- Pointwise evaluation of `PaperLib.ODE.ermakovPolarInvariant`. -/
@[simp, grind =] theorem ermakovPolarInvariant_apply (k : ℝ) (Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ)
    (z : ℝ) : ermakovPolarInvariant k Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' z =
      (Ω₁ z * Ψ' z - Ω₁' z * Ψ z) * (Ω₂ z * Ψ' z - Ω₂' z * Ψ z) + k * (Ω₁ z * Ω₂ z / Ψ z ^ 2) :=
  rfl

/-- Symmetry of `PaperLib.ODE.ermakovPolarInvariant` in `(Ω₁, Ω₁')` and `(Ω₂, Ω₂')`. -/
theorem ermakovPolarInvariant_symm (k : ℝ) (Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ) (z : ℝ) :
    ermakovPolarInvariant k Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' z =
      ermakovPolarInvariant k Ω₂ Ω₂' Ω₁ Ω₁' Ψ Ψ' z := by
  simp only [ermakovPolarInvariant_apply]; ring

/-- Diagonal specialization `J_k(Ω, Ω; Ψ) = I_k(Ω, Ψ)`. -/
theorem ermakovPolarInvariant_self (k : ℝ) (Ω Ω' Ψ Ψ' : ℝ → ℝ) (z : ℝ) :
    ermakovPolarInvariant k Ω Ω' Ω Ω' Ψ Ψ' z = ermakovInvariant k Ω Ω' Ψ Ψ' z :=
  by simp only [ermakovPolarInvariant_apply, ermakovInvariant_apply]; ring

/-- Expression of `PaperLib.ODE.ermakovPolarInvariant` in terms of `TauCeti.scalarWronskian`. -/
theorem ermakovPolarInvariant_eq_scalarWronskian (k : ℝ) (Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ) (z : ℝ) :
    ermakovPolarInvariant k Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' z =
      TauCeti.scalarWronskian Ω₁ Ω₁' Ψ Ψ' z * TauCeti.scalarWronskian Ω₂ Ω₂' Ψ Ψ' z +
        k * (Ω₁ z * Ω₂ z / Ψ z ^ 2) := by
  rw [ermakovPolarInvariant_apply, TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply]

/-- Quadratic-polarization identity for `PaperLib.ODE.ermakovInvariant`. -/
theorem ermakovInvariant_linear_combination (k ξ₁ ξ₂ : ℝ) (Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ)
    (z : ℝ) :
    ermakovInvariant k (fun w ↦ ξ₁ * Ω₁ w + ξ₂ * Ω₂ w) (fun w ↦ ξ₁ * Ω₁' w + ξ₂ * Ω₂' w)
        Ψ Ψ' z =
      ξ₁ ^ 2 * ermakovInvariant k Ω₁ Ω₁' Ψ Ψ' z +
        2 * ξ₁ * ξ₂ * ermakovPolarInvariant k Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' z +
        ξ₂ ^ 2 * ermakovInvariant k Ω₂ Ω₂' Ψ Ψ' z := by
  simp only [ermakovInvariant_apply, ermakovPolarInvariant_apply]; ring

/-- **Pointwise conservation law for the Ermakov–Lewis invariant**. -/
theorem hasDerivAt_ermakovInvariant_eq_zero {q : ℝ → ℝ} {k : ℝ} {Ω Ψ : ℝ → ℝ} {S : Set ℝ}
    (hΩ : IsHillLinearSolOn q Ω S) (hΨ : IsErmakovSolOn q k Ψ S) {z : ℝ} (hz : z ∈ S) :
    HasDerivAt (ermakovInvariant k Ω (deriv Ω) Ψ (deriv Ψ)) 0 z := by
  obtain ⟨hdΩ, hdΩ', hodeΩ⟩ := hΩ z hz
  obtain ⟨hne, hdΨ, hdΨ', hodeΨ⟩ := hΨ z hz
  have hW : HasDerivAt (fun w ↦ Ω w * deriv Ψ w - deriv Ω w * Ψ w) (k * Ω z / (Ψ z) ^ 3) z := by
    refine ((hdΩ.hasDerivAt.mul hdΨ'.hasDerivAt).sub
      (hdΩ'.hasDerivAt.mul hdΨ.hasDerivAt)).congr_deriv ?_
    rw [mul_zpow_neg_three_eq_div_pow_three] at hodeΨ
    have hΨ'' : deriv (deriv Ψ) z = -q z * Ψ z + k / (Ψ z) ^ 3 := by linarith
    have hΩ'' : deriv (deriv Ω) z = -q z * Ω z := by linarith
    rw [hΨ'', hΩ'']; field_simp [hne]; ring
  have hQ : HasDerivAt (fun w ↦ Ω w / Ψ w)
      ((deriv Ω z * Ψ z - Ω z * deriv Ψ z) / (Ψ z) ^ 2) z :=
    hdΩ.hasDerivAt.div hdΨ.hasDerivAt hne
  rw [ermakovInvariant_def]
  refine ((hW.pow 2).add ((hQ.pow 2).const_mul k)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [hne]; ring

/-- **Pointwise conservation law for the polarized Ermakov–Lewis invariant**. -/
theorem hasDerivAt_ermakovPolarInvariant_eq_zero {q : ℝ → ℝ} {k : ℝ} {Ω₁ Ω₂ Ψ : ℝ → ℝ}
    {S : Set ℝ} (h₁ : IsHillLinearSolOn q Ω₁ S) (h₂ : IsHillLinearSolOn q Ω₂ S)
    (hΨ : IsErmakovSolOn q k Ψ S) {z : ℝ} (hz : z ∈ S) :
    HasDerivAt (ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ)) 0 z := by
  obtain ⟨hd₁, hd₁', hode₁⟩ := h₁ z hz; obtain ⟨hd₂, hd₂', hode₂⟩ := h₂ z hz
  obtain ⟨hne, hdΨ, hdΨ', hodeΨ⟩ := hΨ z hz
  rw [mul_zpow_neg_three_eq_div_pow_three] at hodeΨ
  have hΨ'' : deriv (deriv Ψ) z = -q z * Ψ z + k / (Ψ z) ^ 3 := by linarith
  have h₁'' : deriv (deriv Ω₁) z = -q z * Ω₁ z := by linarith
  have h₂'' : deriv (deriv Ω₂) z = -q z * Ω₂ z := by linarith
  have hW₁ : HasDerivAt (fun w ↦ Ω₁ w * deriv Ψ w - deriv Ω₁ w * Ψ w) (k * Ω₁ z / (Ψ z) ^ 3) z := by
    refine ((hd₁.hasDerivAt.mul hdΨ'.hasDerivAt).sub
      (hd₁'.hasDerivAt.mul hdΨ.hasDerivAt)).congr_deriv ?_
    rw [hΨ'', h₁'']; field_simp [hne]; ring
  have hW₂ : HasDerivAt (fun w ↦ Ω₂ w * deriv Ψ w - deriv Ω₂ w * Ψ w) (k * Ω₂ z / (Ψ z) ^ 3) z := by
    refine ((hd₂.hasDerivAt.mul hdΨ'.hasDerivAt).sub
      (hd₂'.hasDerivAt.mul hdΨ.hasDerivAt)).congr_deriv ?_
    rw [hΨ'', h₂'']; field_simp [hne]; ring
  have hQ : HasDerivAt (fun w ↦ Ω₁ w * Ω₂ w / Ψ w ^ 2)
      (((deriv Ω₁ z * Ω₂ z + Ω₁ z * deriv Ω₂ z) * Ψ z ^ 2 -
          Ω₁ z * Ω₂ z * (2 * Ψ z * deriv Ψ z)) / (Ψ z ^ 2) ^ 2) z :=
    (hd₁.hasDerivAt.mul hd₂.hasDerivAt).div
      ((hdΨ.hasDerivAt.pow 2).congr_deriv (by simp)) (pow_ne_zero 2 hne)
  rw [ermakovPolarInvariant_def]
  refine ((hW₁.mul hW₂).add (hQ.const_mul k)).congr_deriv ?_; field_simp [hne]; ring

private lemma eq_of_hasDerivAt_zero_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f : ℝ → ℝ} (hf : ∀ w ∈ J, HasDerivAt f 0 w) {z z₀ : ℝ} (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    f z = f z₀ := by
  rcases eq_or_ne z z₀ with rfl | hne; · rfl
  have hsub : Icc (min z z₀) (max z z₀) ⊆ J := fun w hw ↦ by
    rcases le_total z z₀ with hle | hle
    · exact hJ.out hz hz₀ (by rwa [min_eq_left hle, max_eq_right hle] at hw)
    · exact hJ.out hz₀ hz (by rwa [min_eq_right hle, max_eq_left hle] at hw)
  have hud := uniqueDiffOn_Icc (min_lt_max.mpr hne)
  have hconst := (convex_Icc (min z z₀) (max z z₀)).is_const_of_fderivWithin_eq_zero
    (fun w hw ↦ (hf w (hsub hw)).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ by simp [(hf w (hsub hw)).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hud w hw)])
    (left_mem_Icc.mpr inf_le_sup) (right_mem_Icc.mpr inf_le_sup)
  rcases le_total z z₀ with hle | hle
  · simpa [min_eq_left hle, max_eq_right hle] using hconst
  · simpa [min_eq_right hle, max_eq_left hle] using hconst.symm

/-- **Ermakov–Lewis invariant constancy on order-connected subsets.** -/
theorem ermakovInvariant_eq_of_isErmakovSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q : ℝ → ℝ} {k : ℝ} {Ω Ψ : ℝ → ℝ} (hΩ : IsHillLinearSolOn q Ω J)
    (hΨ : IsErmakovSolOn q k Ψ J) {z z₀ : ℝ} (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    ermakovInvariant k Ω (deriv Ω) Ψ (deriv Ψ) z =
      ermakovInvariant k Ω (deriv Ω) Ψ (deriv Ψ) z₀ :=
  eq_of_hasDerivAt_zero_ordConnected hJ
    (fun _ hw ↦ hasDerivAt_ermakovInvariant_eq_zero hΩ hΨ hw) hz hz₀

/-- **Ermakov–Lewis invariant constancy on convex subsets.** -/
theorem ermakovInvariant_eq_of_isErmakovSolOn_convex {J : Set ℝ} (hJ : Convex ℝ J)
    {q : ℝ → ℝ} {k : ℝ} {Ω Ψ : ℝ → ℝ} (hΩ : IsHillLinearSolOn q Ω J)
    (hΨ : IsErmakovSolOn q k Ψ J) {z z₀ : ℝ} (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    ermakovInvariant k Ω (deriv Ω) Ψ (deriv Ψ) z =
      ermakovInvariant k Ω (deriv Ω) Ψ (deriv Ψ) z₀ :=
  ermakovInvariant_eq_of_isErmakovSolOn hJ.ordConnected hΩ hΨ hz hz₀

/-- **Global Ermakov–Lewis invariant constancy** on `ℝ`. -/
theorem ermakovInvariant_eq_of_isErmakovSol {q : ℝ → ℝ} {k : ℝ} {Ω Ψ : ℝ → ℝ}
    (hΩ : IsHillLinearSol q Ω) (hΨ : IsErmakovSol q k Ψ) (z z₀ : ℝ) :
    ermakovInvariant k Ω (deriv Ω) Ψ (deriv Ψ) z =
      ermakovInvariant k Ω (deriv Ω) Ψ (deriv Ψ) z₀ :=
  ermakovInvariant_eq_of_isErmakovSolOn ordConnected_univ
    (hΩ.isHillLinearSolOn Set.univ) (hΨ.isErmakovSolOn Set.univ) (mem_univ z) (mem_univ z₀)

/-- **Polarized Ermakov–Lewis invariant constancy on order-connected subsets.** -/
theorem ermakovPolarInvariant_eq_of_isErmakovSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q : ℝ → ℝ} {k : ℝ} {Ω₁ Ω₂ Ψ : ℝ → ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J)
    (h₂ : IsHillLinearSolOn q Ω₂ J) (hΨ : IsErmakovSolOn q k Ψ J) {z z₀ : ℝ}
    (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z =
      ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z₀ :=
  eq_of_hasDerivAt_zero_ordConnected hJ
    (fun _ hw ↦ hasDerivAt_ermakovPolarInvariant_eq_zero h₁ h₂ hΨ hw) hz hz₀

/-- **Polarized Ermakov–Lewis invariant constancy on convex subsets.** -/
theorem ermakovPolarInvariant_eq_of_isErmakovSolOn_convex {J : Set ℝ} (hJ : Convex ℝ J)
    {q : ℝ → ℝ} {k : ℝ} {Ω₁ Ω₂ Ψ : ℝ → ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J)
    (h₂ : IsHillLinearSolOn q Ω₂ J) (hΨ : IsErmakovSolOn q k Ψ J) {z z₀ : ℝ}
    (hz : z ∈ J) (hz₀ : z₀ ∈ J) :
    ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z =
      ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z₀ :=
  ermakovPolarInvariant_eq_of_isErmakovSolOn hJ.ordConnected h₁ h₂ hΨ hz hz₀

/-- **Global polarized Ermakov–Lewis invariant constancy** on `ℝ`. -/
theorem ermakovPolarInvariant_eq_of_isErmakovSol {q : ℝ → ℝ} {k : ℝ} {Ω₁ Ω₂ Ψ : ℝ → ℝ}
    (h₁ : IsHillLinearSol q Ω₁) (h₂ : IsHillLinearSol q Ω₂) (hΨ : IsErmakovSol q k Ψ)
    (z z₀ : ℝ) :
    ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z =
      ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z₀ :=
  ermakovPolarInvariant_eq_of_isErmakovSolOn ordConnected_univ (h₁.isHillLinearSolOn Set.univ)
    (h₂.isHillLinearSolOn Set.univ) (hΨ.isErmakovSolOn Set.univ) (mem_univ z) (mem_univ z₀)

/-- **Algebraic amplitude-reconstruction identity** for `I_k` and `J_k` when `Ψ z ≠ 0`. -/
theorem ermakovInvariant_quadForm_identity {k : ℝ} {Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ} {z : ℝ}
    (hΨ : Ψ z ≠ 0) :
    ermakovInvariant k Ω₂ Ω₂' Ψ Ψ' z * Ω₁ z ^ 2 -
        2 * ermakovPolarInvariant k Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' z * Ω₁ z * Ω₂ z +
        ermakovInvariant k Ω₁ Ω₁' Ψ Ψ' z * Ω₂ z ^ 2 =
      (Ω₁ z * Ω₂' z - Ω₁' z * Ω₂ z) ^ 2 * Ψ z ^ 2 := by
  simp only [ermakovInvariant_apply, ermakovPolarInvariant_apply]; field_simp [hΨ]; ring

/-- **Algebraic discriminant identity** `I_k(Ω₁, Ψ) I_k(Ω₂, Ψ) - J_k(Ω₁, Ω₂; Ψ)² = k W(Ω₁, Ω₂)²`.
-/
theorem ermakovInvariant_discriminant_identity {k : ℝ} {Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' : ℝ → ℝ} {z : ℝ}
    (hΨ : Ψ z ≠ 0) :
    ermakovInvariant k Ω₁ Ω₁' Ψ Ψ' z * ermakovInvariant k Ω₂ Ω₂' Ψ Ψ' z -
        ermakovPolarInvariant k Ω₁ Ω₁' Ω₂ Ω₂' Ψ Ψ' z ^ 2 =
      k * (Ω₁ z * Ω₂' z - Ω₁' z * Ω₂ z) ^ 2 := by
  simp only [ermakovInvariant_apply, ermakovPolarInvariant_apply]; field_simp [hΨ]; ring

/-! ### 3. Pinney's Nonlinear Superposition Principle -/

/-- The binary quadratic form `c₁ * Ω₁(z) ^ 2 + 2 * c₂ * Ω₁(z) * Ω₂(z) + c₃ * Ω₂(z) ^ 2`. -/
@[expose] def ermakovQuadForm (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  c₁ * Ω₁ z ^ 2 + 2 * c₂ * Ω₁ z * Ω₂ z + c₃ * Ω₂ z ^ 2

/-- Function-level unfolding of `PaperLib.ODE.ermakovQuadForm`. -/
theorem ermakovQuadForm_def (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ : ℝ → ℝ) : ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ =
    fun z ↦ c₁ * Ω₁ z ^ 2 + 2 * c₂ * Ω₁ z * Ω₂ z + c₃ * Ω₂ z ^ 2 := rfl

/-- Pointwise evaluation of `PaperLib.ODE.ermakovQuadForm`. -/
@[simp, grind =] theorem ermakovQuadForm_apply (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ : ℝ → ℝ) (z : ℝ) :
    ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z = c₁ * Ω₁ z ^ 2 + 2 * c₂ * Ω₁ z * Ω₂ z + c₃ * Ω₂ z ^ 2 := rfl

/-- Pinney's nonlinear superposition amplitude `√(ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)`. -/
@[expose] noncomputable def ermakovSuperposition (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.sqrt (ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)

/-- Function-level unfolding of `PaperLib.ODE.ermakovSuperposition`. -/
theorem ermakovSuperposition_def (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ : ℝ → ℝ) :
    ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ = fun z ↦ Real.sqrt (ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :=
  rfl

/-- Pointwise evaluation of `PaperLib.ODE.ermakovSuperposition`. -/
@[simp, grind =] theorem ermakovSuperposition_apply (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ : ℝ → ℝ) (z : ℝ) :
    ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z = Real.sqrt (ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) := rfl

/-- Completing-the-square identity for `PaperLib.ODE.ermakovQuadForm`. -/
theorem mul_ermakovQuadForm_eq_sq_add (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ : ℝ → ℝ) (z : ℝ) :
    c₁ * ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z =
      (c₁ * Ω₁ z + c₂ * Ω₂ z) ^ 2 + (c₁ * c₃ - c₂ ^ 2) * Ω₂ z ^ 2 := by
  simp only [ermakovQuadForm_apply]; ring

/-- **Lagrange determinant identity** for `PaperLib.ODE.ermakovQuadForm`. -/
theorem ermakovQuadForm_lagrange_det (c₁ c₂ c₃ : ℝ) (Ω₁ Ω₂ Ω₁' Ω₂' : ℝ → ℝ) (z : ℝ) :
    ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z * ermakovQuadForm c₁ c₂ c₃ Ω₁' Ω₂' z -
        (c₁ * Ω₁ z * Ω₁' z + c₂ * (Ω₁ z * Ω₂' z + Ω₂ z * Ω₁' z) + c₃ * Ω₂ z * Ω₂' z) ^ 2 =
      (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * Ω₂' z - Ω₁' z * Ω₂ z) ^ 2 := by
  simp only [ermakovQuadForm_apply]; ring

/-- Strict positivity of `ermakovQuadForm` for `0 < c₁`, `0 < c₁ * c₃ - c₂ ^ 2`, and `(Ω₁, Ω₂) ≠ 0`.
-/
theorem ermakovQuadForm_pos {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ} (hc₁ : 0 < c₁)
    (hdet : 0 < c₁ * c₃ - c₂ ^ 2) (hΩ : Ω₁ z ≠ 0 ∨ Ω₂ z ≠ 0) :
    0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z := by
  refine (mul_pos_iff_of_pos_left hc₁).mp ?_; rw [mul_ermakovQuadForm_eq_sq_add]
  by_cases h₂ : Ω₂ z = 0
  · have h₁ : Ω₁ z ≠ 0 := hΩ.resolve_right (not_not.mpr h₂)
    rw [h₂, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero hc₁.ne' h₁)
  · linarith [mul_pos hdet (sq_pos_of_ne_zero h₂), sq_nonneg (c₁ * Ω₁ z + c₂ * Ω₂ z)]

/-- Strict positivity of `PaperLib.ODE.ermakovSuperposition`. -/
theorem ermakovSuperposition_pos {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ} (hc₁ : 0 < c₁)
    (hdet : 0 < c₁ * c₃ - c₂ ^ 2) (hΩ : Ω₁ z ≠ 0 ∨ Ω₂ z ≠ 0) :
    0 < ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z := Real.sqrt_pos.mpr (ermakovQuadForm_pos hc₁ hdet hΩ)

/-- `C^n` smoothness of `PaperLib.ODE.ermakovQuadForm` on `ℝ`. -/
theorem contDiff_ermakovQuadForm {n : WithTop ℕ∞} {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ n Ω₁) (h₂ : ContDiff ℝ n Ω₂) :
    ContDiff ℝ n (ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂) := by rw [ermakovQuadForm_def]; fun_prop

/-- `C^n` smoothness of `PaperLib.ODE.ermakovQuadForm` on `S`. -/
theorem contDiffOn_ermakovQuadForm {n : WithTop ℕ∞} {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {S : Set ℝ}
    (h₁ : ContDiffOn ℝ n Ω₁ S) (h₂ : ContDiffOn ℝ n Ω₂ S) :
    ContDiffOn ℝ n (ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂) S := by rw [ermakovQuadForm_def]; fun_prop

/-- Global `C^n` smoothness of `PaperLib.ODE.ermakovSuperposition`. -/
theorem contDiff_ermakovSuperposition {n : WithTop ℕ∞} {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ n Ω₁) (h₂ : ContDiff ℝ n Ω₂)
    (hpos : ∀ z : ℝ, 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :
    ContDiff ℝ n (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) :=
  (contDiff_ermakovQuadForm h₁ h₂).sqrt fun z ↦ (hpos z).ne'

/-- `C^n` smoothness of `PaperLib.ODE.ermakovSuperposition` on `S`. -/
theorem contDiffOn_ermakovSuperposition {n : WithTop ℕ∞} {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    {S : Set ℝ} (h₁ : ContDiffOn ℝ n Ω₁ S) (h₂ : ContDiffOn ℝ n Ω₂ S)
    (hpos : ∀ z ∈ S, 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :
    ContDiffOn ℝ n (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) S :=
  (contDiffOn_ermakovQuadForm h₁ h₂).sqrt fun z hz ↦ (hpos z hz).ne'

/-- Pointwise derivative of `PaperLib.ODE.ermakovQuadForm` at `z`. -/
theorem hasDerivAt_ermakovQuadForm {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z d₁ d₂ : ℝ}
    (h₁ : HasDerivAt Ω₁ d₁ z) (h₂ : HasDerivAt Ω₂ d₂ z) :
    HasDerivAt (ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂)
      (2 * (c₁ * Ω₁ z * d₁ + c₂ * (Ω₁ z * d₂ + Ω₂ z * d₁) + c₃ * Ω₂ z * d₂)) z := by
  have hd := ((h₁.pow 2).const_mul c₁).add
    (((h₁.mul h₂).const_mul (2 * c₂)).add ((h₂.pow 2).const_mul c₃))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · simp only [ermakovQuadForm_apply, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; ring
  · simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring

/-- Pointwise first derivative of `PaperLib.ODE.ermakovSuperposition`. -/
theorem hasDerivAt_ermakovSuperposition {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ}
    (h₁ : DifferentiableAt ℝ Ω₁ z) (h₂ : DifferentiableAt ℝ Ω₂ z)
    (hpos : 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :
    HasDerivAt (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)
      ((c₁ * Ω₁ z * deriv Ω₁ z + c₂ * (Ω₁ z * deriv Ω₂ z + Ω₂ z * deriv Ω₁ z) +
          c₃ * Ω₂ z * deriv Ω₂ z) / ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) z := by
  have hQ := hasDerivAt_ermakovQuadForm (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    h₁.hasDerivAt h₂.hasDerivAt
  have hsq_ne : Real.sqrt (ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [ermakovSuperposition_def]
  refine (hQ.sqrt hpos.ne').congr_deriv ?_; dsimp only; field_simp [hsq_ne]

/-- Explicit `deriv` formula for `PaperLib.ODE.ermakovSuperposition`. -/
theorem deriv_ermakovSuperposition {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ}
    (h₁ : DifferentiableAt ℝ Ω₁ z) (h₂ : DifferentiableAt ℝ Ω₂ z)
    (hpos : 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :
    deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) z =
      (c₁ * Ω₁ z * deriv Ω₁ z + c₂ * (Ω₁ z * deriv Ω₂ z + Ω₂ z * deriv Ω₁ z) +
          c₃ * Ω₂ z * deriv Ω₂ z) /
        ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z :=
  (hasDerivAt_ermakovSuperposition h₁ h₂ hpos).deriv

private lemma hasDerivAt_deriv_ermakovSuperposition {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ}
    (h₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Ω₁ w) (h₂ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Ω₂ w)
    (h₁' : DifferentiableAt ℝ (deriv Ω₁) z) (h₂' : DifferentiableAt ℝ (deriv Ω₂) z)
    (hpos : 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :
    HasDerivAt (deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂))
      ((c₁ * Ω₁ z * deriv (deriv Ω₁) z +
          c₂ * (Ω₁ z * deriv (deriv Ω₂) z + Ω₂ z * deriv (deriv Ω₁) z) +
          c₃ * Ω₂ z * deriv (deriv Ω₂) z) / ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z +
        (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 /
          (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) ^ 3) z := by
  have hd₁ : DifferentiableAt ℝ Ω₁ z := h₁.self_of_nhds
  have hd₂ : DifferentiableAt ℝ Ω₂ z := h₂.self_of_nhds
  have hpos_ev : ∀ᶠ w in 𝓝 z, 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ w :=
    (hasDerivAt_ermakovQuadForm hd₁.hasDerivAt hd₂.hasDerivAt).continuousAt.eventually
      (lt_mem_nhds hpos)
  let N : ℝ → ℝ := fun w ↦ c₁ * Ω₁ w * deriv Ω₁ w +
    c₂ * (Ω₁ w * deriv Ω₂ w + Ω₂ w * deriv Ω₁ w) + c₃ * Ω₂ w * deriv Ω₂ w
  have hev : deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) =ᶠ[𝓝 z]
      fun w ↦ N w / ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ w := by
    filter_upwards [h₁, h₂, hpos_ev] with w hw₁ hw₂ hwpos
    exact deriv_ermakovSuperposition hw₁ hw₂ hwpos
  let L := c₁ * Ω₁ z * deriv (deriv Ω₁) z +
    c₂ * (Ω₁ z * deriv (deriv Ω₂) z + Ω₂ z * deriv (deriv Ω₁) z) + c₃ * Ω₂ z * deriv (deriv Ω₂) z
  have hN : HasDerivAt N (ermakovQuadForm c₁ c₂ c₃ (deriv Ω₁) (deriv Ω₂) z + L) z := by
    have hp1 := (hd₁.hasDerivAt.const_mul c₁).mul h₁'.hasDerivAt
    have hp2 := ((hd₁.hasDerivAt.mul h₂'.hasDerivAt).add
      (hd₂.hasDerivAt.mul h₁'.hasDerivAt)).const_mul c₂
    have hp3 := (hd₂.hasDerivAt.const_mul c₃).mul h₂'.hasDerivAt
    refine ((hp1.add hp2).add hp3).congr_deriv ?_
    dsimp only [L]; simp only [ermakovQuadForm_apply]; ring
  have hΨ := hasDerivAt_ermakovSuperposition hd₁ hd₂ hpos
  have hΨ_ne : ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hΨ_sq : (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) ^ 2 =
      ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z := Real.sq_sqrt hpos.le
  refine ((hN.div hΨ hΨ_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  set Ψz := ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z
  set Q' := ermakovQuadForm c₁ c₂ c₃ (deriv Ω₁) (deriv Ω₂) z
  set D := (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2
  calc ((Q' + L) * Ψz - N z * (N z / Ψz)) / Ψz ^ 2
      = ((Q' + L) * Ψz ^ 2 - N z ^ 2) / Ψz ^ 3 := by field_simp [hΨ_ne]
    _ = (L * ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z + D) / Ψz ^ 3 := by
        rw [hΨ_sq]; congr 1; dsimp only [Q', N, D]; simp only [ermakovQuadForm_apply]; ring
    _ = L / Ψz + D / Ψz ^ 3 := by rw [← hΨ_sq]; field_simp [hΨ_ne]

/-- **Explicit second derivative of `PaperLib.ODE.ermakovSuperposition`**. -/
theorem deriv_deriv_ermakovSuperposition {c₁ c₂ c₃ : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ}
    (h₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Ω₁ w) (h₂ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Ω₂ w)
    (h₁' : DifferentiableAt ℝ (deriv Ω₁) z) (h₂' : DifferentiableAt ℝ (deriv Ω₂) z)
    (hpos : 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :
    deriv (deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)) z =
      (c₁ * Ω₁ z * deriv (deriv Ω₁) z +
          c₂ * (Ω₁ z * deriv (deriv Ω₂) z + Ω₂ z * deriv (deriv Ω₁) z) +
          c₃ * Ω₂ z * deriv (deriv Ω₂) z) / ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z +
        (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 /
          (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) ^ 3 :=
  (hasDerivAt_deriv_ermakovSuperposition h₁ h₂ h₁' h₂' hpos).deriv

private lemma pinney_operator_at {q Ω₁ Ω₂ : ℝ → ℝ} {c₁ c₂ c₃ z : ℝ} {S : Set ℝ}
    (hS : IsOpen S) (h₁ : IsHillLinearSolOn q Ω₁ S) (h₂ : IsHillLinearSolOn q Ω₂ S)
    (hz : z ∈ S) (hpos : 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z) :
    ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z ≠ 0 ∧
      DifferentiableAt ℝ (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) z ∧
      DifferentiableAt ℝ (deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)) z ∧
      deriv (deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)) z +
          q z * ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z =
        (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 /
          (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) ^ 3 := by
  have h₁_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Ω₁ w := by
    filter_upwards [hS.mem_nhds hz] with w hw using (h₁ w hw).1
  have h₂_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Ω₂ w := by
    filter_upwards [hS.mem_nhds hz] with w hw using (h₂ w hw).1
  have hΨ_ne : ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hΨ_sq : (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) ^ 2 =
      ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z := Real.sq_sqrt hpos.le
  have hd2 := hasDerivAt_deriv_ermakovSuperposition h₁_nhds h₂_nhds (h₁ z hz).2.1 (h₂ z hz).2.1 hpos
  refine ⟨hΨ_ne, (hasDerivAt_ermakovSuperposition (h₁ z hz).1 (h₂ z hz).1 hpos).differentiableAt,
    hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, h₁.deriv_deriv_eq hz, h₂.deriv_deriv_eq hz]
  have hnum : c₁ * Ω₁ z * (-q z * Ω₁ z) + c₂ * (Ω₁ z * (-q z * Ω₂ z) + Ω₂ z * (-q z * Ω₁ z)) +
      c₃ * Ω₂ z * (-q z * Ω₂ z) = -q z * (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) ^ 2 := by
    rw [hΨ_sq, ermakovQuadForm_apply]; ring
  rw [hnum]; field_simp [hΨ_ne]; ring

/-- **Pinney's nonlinear superposition theorem on open sets.** -/
theorem isErmakovSolOn_ermakovSuperposition {q : ℝ → ℝ} {c₁ c₂ c₃ k : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    {S : Set ℝ} (hS : IsOpen S) (h₁ : IsHillLinearSolOn q Ω₁ S) (h₂ : IsHillLinearSolOn q Ω₂ S)
    (hpos : ∀ z ∈ S, 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hk : ∀ z ∈ S, (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 = k) :
    IsErmakovSolOn q k (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) S := fun z hz ↦ by
  obtain ⟨hne, hd1, hd2, hode⟩ := pinney_operator_at hS h₁ h₂ hz (hpos z hz)
  exact ⟨hne, hd1, hd2, by rw [hode, hk z hz, mul_zpow_neg_three_eq_div_pow_three]⟩

/-- Evaluation of the Ermakov–Lewis invariants of Pinney's superposition amplitude. -/
theorem ermakovInvariant_ermakovSuperposition {c₁ c₂ c₃ k : ℝ} {Ω₁ Ω₂ : ℝ → ℝ} {z : ℝ}
    (h₁ : DifferentiableAt ℝ Ω₁ z) (h₂ : DifferentiableAt ℝ Ω₂ z)
    (hpos : 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hk : (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 = k) :
    ermakovInvariant k Ω₁ (deriv Ω₁) (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)
        (deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)) z =
      c₃ * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 ∧
    ermakovInvariant k Ω₂ (deriv Ω₂) (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)
        (deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)) z =
      c₁ * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 ∧
    ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂)
        (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)
        (deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂)) z =
      -c₂ * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 := by
  have hΨ_ne : ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hΨ_sq : (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z) ^ 2 =
      ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z := Real.sq_sqrt hpos.le
  rw [ermakovInvariant_apply, ermakovInvariant_apply, ermakovPolarInvariant_apply,
    deriv_ermakovSuperposition h₁ h₂ hpos, ← hk]
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hΨ_ne]; rw [hΨ_sq, ermakovQuadForm_apply]; ring

/-- **Global Pinney nonlinear superposition theorem** on `ℝ`. -/
theorem isErmakovSol_ermakovSuperposition {q : ℝ → ℝ} {c₁ c₂ c₃ k : ℝ} {Ω₁ Ω₂ : ℝ → ℝ}
    (h₁ : IsHillLinearSol q Ω₁) (h₂ : IsHillLinearSol q Ω₂)
    (hpos : ∀ z : ℝ, 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hk : ∀ z : ℝ, (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z * deriv Ω₂ z - deriv Ω₁ z * Ω₂ z) ^ 2 = k) :
    IsErmakovSol q k (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) :=
  isErmakovSolOn_univ.mp (isErmakovSolOn_ermakovSuperposition isOpen_univ
    (h₁.isHillLinearSolOn Set.univ) (h₂.isHillLinearSolOn Set.univ)
    (fun z _ ↦ hpos z) (fun z _ ↦ hk z))

/-- **Global Pinney theorem from initial Wronskian normalization** at `0`. -/
theorem isErmakovSol_ermakovSuperposition_of_wronskian {q : ℝ → ℝ} {c₁ c₂ c₃ k : ℝ}
    {Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSol q Ω₁) (h₂ : IsHillLinearSol q Ω₂)
    (hpos : ∀ z : ℝ, 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z)
    (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 = k / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsErmakovSol q k (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) := by
  refine isErmakovSol_ermakovSuperposition h₁ h₂ hpos fun z ↦ ?_
  rw [wronskian_eq_of_isHillLinearSol h₁ h₂ z 0, hdet, div_mul_cancel₀ k (pow_ne_zero 2 hW)]

/-- **Global positive-definite Pinney theorem** when `0 < c₁`, `0 < k`, `W ≠ 0`, and
`c₁ * c₃ - c₂ ^ 2 = k / W ^ 2`. -/
theorem isErmakovSol_ermakovSuperposition_of_pos_of_wronskian {q : ℝ → ℝ} {c₁ c₂ c₃ k : ℝ}
    {Ω₁ Ω₂ : ℝ → ℝ} (h₁ : IsHillLinearSol q Ω₁) (h₂ : IsHillLinearSol q Ω₂)
    (hc₁ : 0 < c₁) (hk : 0 < k) (hW : Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0 ≠ 0)
    (hdet : c₁ * c₃ - c₂ ^ 2 = k / (Ω₁ 0 * deriv Ω₂ 0 - deriv Ω₁ 0 * Ω₂ 0) ^ 2) :
    IsErmakovSol q k (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) := by
  have hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2 := hdet ▸ div_pos hk (sq_pos_of_ne_zero hW)
  refine isErmakovSol_ermakovSuperposition_of_wronskian h₁ h₂ (fun z ↦ ?_) hW hdet
  refine ermakovQuadForm_pos hc₁ hdet_pos ?_
  by_contra! hzero; have hWz := wronskian_eq_of_isHillLinearSol h₁ h₂ z 0
  rw [hzero.1, hzero.2, zero_mul, mul_zero, sub_self] at hWz; exact hW hWz.symm

/-- **Uniqueness of positive Ermakov–Pinney solutions in Pinney quadratic form** on any
order-connected set `J`. -/
theorem eq_ermakovSuperposition_of_isErmakovSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q Ω₁ Ω₂ Ψ : ℝ → ℝ} {k z₀ : ℝ} (h₁ : IsHillLinearSolOn q Ω₁ J) (h₂ : IsHillLinearSolOn q Ω₂ J)
    (hΨ : IsErmakovSolOn q k Ψ J) (hz₀ : z₀ ∈ J)
    (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0) (hpos : ∀ z ∈ J, 0 < Ψ z) :
    let W := Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀
    let α₁ := Ψ z₀ * deriv Ω₂ z₀ - deriv Ψ z₀ * Ω₂ z₀
    let α₂ := deriv Ψ z₀ * Ω₁ z₀ - Ψ z₀ * deriv Ω₁ z₀
    let c₁ := (α₁ ^ 2 + k * Ψ z₀ ^ (-2 : ℤ) * Ω₂ z₀ ^ 2) / W ^ 2
    let c₂ := (α₁ * α₂ - k * Ψ z₀ ^ (-2 : ℤ) * Ω₁ z₀ * Ω₂ z₀) / W ^ 2
    let c₃ := (α₂ ^ 2 + k * Ψ z₀ ^ (-2 : ℤ) * Ω₁ z₀ ^ 2) / W ^ 2
    ∀ z ∈ J, ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z = Ψ z ^ 2 ∧
      Ψ z = ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z := by
  intro W α₁ α₂ c₁ c₂ c₃ z hz
  have hc₁_eq : W ^ 2 * c₁ = ermakovInvariant k Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z₀ := by
    dsimp only [c₁, α₁, W]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hW), ermakovInvariant_apply, zpow_neg, zpow_ofNat]
    field_simp [(hpos z₀ hz₀).ne']; ring
  have hc₂_eq : -W ^ 2 * c₂ =
      ermakovPolarInvariant k Ω₁ (deriv Ω₁) Ω₂ (deriv Ω₂) Ψ (deriv Ψ) z₀ := by
    dsimp only [c₂, α₁, α₂, W]
    rw [neg_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hW), ermakovPolarInvariant_apply,
      zpow_neg, zpow_ofNat]; field_simp [(hpos z₀ hz₀).ne']; ring
  have hc₃_eq : W ^ 2 * c₃ = ermakovInvariant k Ω₁ (deriv Ω₁) Ψ (deriv Ψ) z₀ := by
    dsimp only [c₃, α₂, W]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hW), ermakovInvariant_apply, zpow_neg, zpow_ofNat]
    field_simp [(hpos z₀ hz₀).ne']
  have hQ_eq : W ^ 2 * ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z = W ^ 2 * Ψ z ^ 2 := by
    have hI₁ := ermakovInvariant_eq_of_isErmakovSolOn hJ h₁ hΨ hz hz₀
    have hI₂ := ermakovInvariant_eq_of_isErmakovSolOn hJ h₂ hΨ hz hz₀
    have hJ₁₂ := ermakovPolarInvariant_eq_of_isErmakovSolOn hJ h₁ h₂ hΨ hz hz₀
    have hid := ermakovInvariant_quadForm_identity (k := k) (Ω₁ := Ω₁) (Ω₁' := deriv Ω₁)
      (Ω₂ := Ω₂) (Ω₂' := deriv Ω₂) (Ψ := Ψ) (Ψ' := deriv Ψ) (hpos z hz).ne'
    rw [hI₁, hI₂, hJ₁₂, wronskian_eq_of_isHillLinearSolOn hJ h₁ h₂ hz hz₀,
      ← hc₁_eq, ← hc₂_eq, ← hc₃_eq] at hid
    calc W ^ 2 * ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z
        = (W ^ 2 * c₁) * Ω₁ z ^ 2 - 2 * (-W ^ 2 * c₂) * Ω₁ z * Ω₂ z +
            (W ^ 2 * c₃) * Ω₂ z ^ 2 := by rw [ermakovQuadForm_apply]; ring
      _ = W ^ 2 * Ψ z ^ 2 := hid
  have hQ : ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z = Ψ z ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hW) hQ_eq
  exact ⟨hQ, by rw [ermakovSuperposition_apply, hQ, Real.sqrt_sq (hpos z hz).le]⟩

/-- **Cauchy initial-value completeness of Pinney's superposition.** -/
theorem exists_ermakovSuperposition_ivp {q Ω₁ Ω₂ : ℝ → ℝ} {z₀ ψ₀ ψ₁ k : ℝ}
    (h₁ : IsHillLinearSol q Ω₁) (h₂ : IsHillLinearSol q Ω₂)
    (hW : Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀ ≠ 0) (hψ₀ : 0 < ψ₀) :
    ∃ c₁ c₂ c₃ : ℝ,
      c₁ * c₃ - c₂ ^ 2 = k / (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀) ^ 2 ∧
        ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z₀ = ψ₀ ∧
        deriv (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) z₀ = ψ₁ := by
  set A := Ω₁ z₀; set B := Ω₂ z₀; set A' := deriv Ω₁ z₀; set B' := deriv Ω₂ z₀
  set W := A * B' - A' * B; have hW_ne : W ≠ 0 := hW; have hψ₀_ne : ψ₀ ≠ 0 := hψ₀.ne'
  let m₁ := ψ₀ ^ 2; let m₂ := ψ₀ * ψ₁; let m₃ := ψ₁ ^ 2 + k / ψ₀ ^ 2
  let c₁ := (m₁ * B' ^ 2 - 2 * m₂ * B' * B + m₃ * B ^ 2) / W ^ 2
  let c₂ := (-m₁ * A' * B' + m₂ * (A * B' + A' * B) - m₃ * A * B) / W ^ 2
  let c₃ := (m₁ * A' ^ 2 - 2 * m₂ * A * A' + m₃ * A ^ 2) / W ^ 2
  have hQ : ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z₀ = ψ₀ ^ 2 := by
    rw [ermakovQuadForm_apply]; change c₁ * A ^ 2 + 2 * c₂ * A * B + c₃ * B ^ 2 = ψ₀ ^ 2
    dsimp only [c₁, c₂, c₃, m₁, m₂, m₃]; field_simp [hW_ne, hψ₀_ne]; dsimp only [W]; ring
  have hval : ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z₀ = ψ₀ := by
    rw [ermakovSuperposition_apply, hQ, Real.sqrt_sq hψ₀.le]
  refine ⟨c₁, c₂, c₃, ?_, hval, ?_⟩
  · dsimp only [c₁, c₂, c₃, m₁, m₂, m₃]; field_simp [hW_ne, hψ₀_ne]; dsimp only [W]; ring
  · rw [deriv_ermakovSuperposition (h₁ z₀).1 (h₂ z₀).1 (hQ ▸ sq_pos_of_pos hψ₀), hval]
    change (c₁ * A * A' + c₂ * (A * B' + B * A') + c₃ * B * B') / ψ₀ = ψ₁
    dsimp only [c₁, c₂, c₃, m₁, m₂, m₃]; field_simp [hW_ne, hψ₀_ne]; dsimp only [W]; ring

/-- **Positive-definite prescribed boundary-value theorem for Pinney's superposition.** -/
theorem exists_posDef_ermakovSuperposition_eq_at {Ω₁ Ω₂ : ℝ → ℝ} {z₀ W k ψ₀ : ℝ}
    (hΩ : Ω₁ z₀ ≠ 0 ∨ Ω₂ z₀ ≠ 0) (hW : W ≠ 0) (hk : 0 < k) (hψ₀ : 0 < ψ₀) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ c₁ * c₃ - c₂ ^ 2 = k / W ^ 2 ∧
      ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z₀ = ψ₀ ^ 2 ∧
      ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂ z₀ = ψ₀ := by
  let A := Ω₁ z₀; let B := Ω₂ z₀
  have hr2_pos : 0 < A ^ 2 + B ^ 2 := by
    rcases hΩ with hA | hB
    · linarith [sq_pos_of_ne_zero hA, sq_nonneg B]
    · linarith [sq_nonneg A, sq_pos_of_ne_zero hB]
  let r2 := A ^ 2 + B ^ 2; let D := k / W ^ 2; let V := ψ₀ ^ 2
  have hV_pos : 0 < V := sq_pos_of_pos hψ₀
  let α := V / r2 ^ 2; let β := D / V
  have hα_pos : 0 < α := div_pos hV_pos (sq_pos_of_pos hr2_pos)
  have hβ_pos : 0 < β := div_pos (div_pos hk (sq_pos_of_ne_zero hW)) hV_pos
  let c₁ := α * A ^ 2 + β * B ^ 2; let c₂ := (α - β) * A * B; let c₃ := α * B ^ 2 + β * A ^ 2
  have hc₁_pos : 0 < c₁ := by
    rcases hΩ with hA | hB
    · linarith [mul_pos hα_pos (sq_pos_of_ne_zero hA), mul_nonneg hβ_pos.le (sq_nonneg B)]
    · linarith [mul_nonneg hα_pos.le (sq_nonneg A), mul_pos hβ_pos (sq_pos_of_ne_zero hB)]
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'; have hV_ne : V ≠ 0 := hV_pos.ne'
  have hQ : ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z₀ = ψ₀ ^ 2 := by
    rw [ermakovQuadForm_apply]; change c₁ * A ^ 2 + 2 * c₂ * A * B + c₃ * B ^ 2 = V
    rw [show c₁ * A ^ 2 + 2 * c₂ * A * B + c₃ * B ^ 2 = α * r2 ^ 2 by
      dsimp only [c₁, c₂, c₃, r2]; ring]
    exact div_mul_cancel₀ V (pow_ne_zero 2 hr2_ne)
  refine ⟨c₁, c₂, c₃, hc₁_pos, ?_, hQ, ?_⟩
  · change c₁ * c₃ - c₂ ^ 2 = D
    rw [show c₁ * c₃ - c₂ ^ 2 = α * β * r2 ^ 2 by dsimp only [c₁, c₂, c₃, r2]; ring]
    dsimp only [α, β]; field_simp [hr2_ne, hV_ne]
  · rw [ermakovSuperposition_apply, hQ, Real.sqrt_sq hψ₀.le]

/-! ### 4. Involutory Gauge-Time Autonomisation -/

/-- The Ermakov–Courant–Snyder amplitude gauge scaling `t ↦ (ρ t)⁻¹ * u t`. -/
@[expose] noncomputable def ermakovGaugeScale (ρ u : ℝ → ℝ) (t : ℝ) : ℝ := (ρ t)⁻¹ * u t

/-- Function-level unfolding of `PaperLib.ODE.ermakovGaugeScale`. -/
theorem ermakovGaugeScale_def (ρ u : ℝ → ℝ) :
    ermakovGaugeScale ρ u = fun t ↦ (ρ t)⁻¹ * u t := rfl

/-- Pointwise evaluation of `PaperLib.ODE.ermakovGaugeScale`. -/
@[simp, grind =] theorem ermakovGaugeScale_apply (ρ u : ℝ → ℝ) (t : ℝ) :
    ermakovGaugeScale ρ u t = (ρ t)⁻¹ * u t := rfl

/-- The dual reciprocal modulation profile `t ↦ (ρ t)⁻¹`. -/
@[expose] noncomputable def ermakovDualModulation (ρ : ℝ → ℝ) (t : ℝ) : ℝ := (ρ t)⁻¹

/-- Function-level unfolding of `PaperLib.ODE.ermakovDualModulation`. -/
theorem ermakovDualModulation_def (ρ : ℝ → ℝ) : ermakovDualModulation ρ = fun t ↦ (ρ t)⁻¹ := rfl

/-- Pointwise evaluation of `PaperLib.ODE.ermakovDualModulation`. -/
@[simp, grind =] theorem ermakovDualModulation_apply (ρ : ℝ → ℝ) (t : ℝ) :
    ermakovDualModulation ρ t = (ρ t)⁻¹ := rfl

/-- Exact involutory identity for `PaperLib.ODE.ermakovDualModulation` on `ℝ`. -/
@[simp, grind =] theorem ermakovDualModulation_ermakovDualModulation (ρ : ℝ → ℝ) :
    ermakovDualModulation (ermakovDualModulation ρ) = ρ := by
  ext t; simp [ermakovDualModulation_apply]

/-- Pointwise involutory identity for `PaperLib.ODE.ermakovGaugeScale`. -/
@[grind =] theorem ermakovGaugeScale_ermakovDualModulation_apply {ρ : ℝ → ℝ} (u : ℝ → ℝ) {t : ℝ}
    (hρ : ρ t ≠ 0) :
    ermakovGaugeScale (ermakovDualModulation ρ) (ermakovGaugeScale ρ u) t = u t := by
  simp [ermakovGaugeScale_apply, ermakovDualModulation_apply, mul_inv_cancel_left₀ hρ]

/-- Function-level involutory identity for `PaperLib.ODE.ermakovGaugeScale` when `ρ ≠ 0`. -/
theorem ermakovGaugeScale_ermakovDualModulation {ρ : ℝ → ℝ} (u : ℝ → ℝ) (hρ : ∀ t : ℝ, ρ t ≠ 0) :
    ermakovGaugeScale (ermakovDualModulation ρ) (ermakovGaugeScale ρ u) = u :=
  funext fun t ↦ ermakovGaugeScale_ermakovDualModulation_apply u (hρ t)

/-- **Involutory gauge-time composition** along mutually inverse `τ` and `τ_inv`. -/
theorem ermakovGaugeScale_comp_involutive {ρ u τ τ_inv : ℝ → ℝ}
    (hρ : ∀ t : ℝ, ρ t ≠ 0) (hτ_left : ∀ t : ℝ, τ_inv (τ t) = t) (t : ℝ) :
    ermakovGaugeScale (fun s ↦ ermakovDualModulation ρ (τ_inv s))
        (fun s ↦ ermakovGaugeScale ρ u (τ_inv s)) (τ t) = u t := by
  simp [ermakovGaugeScale_apply, ermakovDualModulation_apply, hτ_left t,
    mul_inv_cancel_left₀ (hρ t)]

private lemma continuous_inv_of_strictMono_bijective {τ τ_inv : ℝ → ℝ}
    (hmono : StrictMono τ) (hleft : ∀ t : ℝ, τ_inv (τ t) = t)
    (hright : ∀ s : ℝ, τ (τ_inv s) = s) : Continuous τ_inv :=
  (OrderIso.toHomeomorph ⟨⟨τ, τ_inv, hleft, hright⟩, hmono.le_iff_le⟩).symm.continuous

/-- **Inverse-time derivative duality.** -/
theorem hasDerivAt_inv_reparam_of_ermakovDualModulation {ρ τ τ_inv : ℝ → ℝ}
    (hρ : ∀ t : ℝ, ρ t ≠ 0) (hτ_diff : Differentiable ℝ τ)
    (hτ : ∀ t : ℝ, deriv τ t = (ρ t) ^ (-2 : ℤ))
    (hleft : ∀ t : ℝ, τ_inv (τ t) = t) (hright : ∀ s : ℝ, τ (τ_inv s) = s) (s : ℝ) :
    HasDerivAt τ_inv ((ermakovDualModulation ρ (τ_inv s)) ^ (-2 : ℤ)) s := by
  have hpos : ∀ t : ℝ, 0 < deriv τ t := fun t ↦ by
    rw [hτ t, zpow_neg, zpow_ofNat]; exact inv_pos.mpr (sq_pos_of_ne_zero (hρ t))
  have hcont_inv :=
    continuous_inv_of_strictMono_bijective (strictMono_of_deriv_pos hpos) hleft hright
  have hdτ : HasDerivAt τ ((ρ (τ_inv s)) ^ (-2 : ℤ)) (τ_inv s) :=
    hτ (τ_inv s) ▸ (hτ_diff (τ_inv s)).hasDerivAt
  refine (HasDerivAt.of_local_left_inverse hcont_inv.continuousAt hdτ
    (zpow_ne_zero (-2) (hρ (τ_inv s))) (Eventually.of_forall hright)).congr_deriv ?_
  rw [ermakovDualModulation_apply, inv_zpow, ← zpow_neg]

/-- `deriv` form of inverse-time derivative duality. -/
theorem deriv_inv_reparam_eq_ermakovDualModulation_zpow {ρ τ τ_inv : ℝ → ℝ}
    (hρ : ∀ t : ℝ, ρ t ≠ 0) (hτ_diff : Differentiable ℝ τ)
    (hτ : ∀ t : ℝ, deriv τ t = (ρ t) ^ (-2 : ℤ))
    (hleft : ∀ t : ℝ, τ_inv (τ t) = t) (hright : ∀ s : ℝ, τ (τ_inv s) = s) (s : ℝ) :
    deriv τ_inv s = (ermakovDualModulation ρ (τ_inv s)) ^ (-2 : ℤ) :=
  (hasDerivAt_inv_reparam_of_ermakovDualModulation hρ hτ_diff hτ hleft hright s).deriv

/-- **First-order Wronskian invariance under Ermakov gauge-time scaling.** -/
theorem wronskian_ermakovGaugeScale_comp {ρ τ τ_inv u₁ u₂ : ℝ → ℝ}
    (hρ : ∀ t : ℝ, ρ t ≠ 0) (hρ_diff : Differentiable ℝ ρ) (hτ_diff : Differentiable ℝ τ)
    (hτ : ∀ t : ℝ, deriv τ t = (ρ t) ^ (-2 : ℤ)) (hleft : ∀ t : ℝ, τ_inv (τ t) = t)
    (hright : ∀ s : ℝ, τ (τ_inv s) = s) (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂)
    (t : ℝ) :
    ermakovGaugeScale ρ u₁ (τ_inv (τ t)) * deriv (fun s ↦ ermakovGaugeScale ρ u₂ (τ_inv s)) (τ t) -
        deriv (fun s ↦ ermakovGaugeScale ρ u₁ (τ_inv s)) (τ t) *
          ermakovGaugeScale ρ u₂ (τ_inv (τ t)) =
      u₁ t * deriv u₂ t - deriv u₁ t * u₂ t := by
  have hd_inv : ∀ s : ℝ, HasDerivAt τ_inv ((ρ (τ_inv s)) ^ (2 : ℤ)) s := fun s ↦ by
    simpa only [ermakovDualModulation_apply, inv_zpow, ← zpow_neg, neg_neg] using
      hasDerivAt_inv_reparam_of_ermakovDualModulation hρ hτ_diff hτ hleft hright s
  have hderiv : ∀ u : ℝ → ℝ, Differentiable ℝ u →
      deriv (fun s ↦ ermakovGaugeScale ρ u (τ_inv s)) (τ t) =
        ρ t * deriv u t - deriv ρ t * u t := fun u hu ↦ by
    have hd_ρ := ((hρ_diff (τ_inv (τ t))).hasDerivAt.comp (τ t) (hd_inv (τ t))).inv
      (hρ (τ_inv (τ t)))
    have hd_u := (hu (τ_inv (τ t))).hasDerivAt.comp (τ t) (hd_inv (τ t))
    refine HasDerivAt.deriv ((hd_ρ.mul hd_u).congr_deriv ?_)
    dsimp only [Function.comp_apply, Pi.inv_apply]
    rw [hleft t, zpow_ofNat]; field_simp [hρ t]; ring
  rw [hderiv u₂ hu₂, hderiv u₁ hu₁, ermakovGaugeScale_apply, ermakovGaugeScale_apply, hleft t]
  field_simp [hρ t]; ring

/-- **Second-order chain-rule identity for Ermakov gauge-time scaling.** -/
theorem deriv_deriv_mul_comp_reparam_of_isErmakovSol {q ρ τ v : ℝ → ℝ} {k : ℝ}
    (hρ : IsErmakovSol q k ρ) (hτ_diff : Differentiable ℝ τ)
    (hτ : ∀ t : ℝ, deriv τ t = (ρ t) ^ (-2 : ℤ))
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v)) (t : ℝ) :
    DifferentiableAt ℝ (fun w ↦ ρ w * v (τ w)) t ∧
      DifferentiableAt ℝ (deriv (fun w ↦ ρ w * v (τ w))) t ∧
      deriv (deriv (fun w ↦ ρ w * v (τ w))) t + q t * (ρ t * v (τ t)) =
        (ρ t) ^ (-3 : ℤ) * (deriv (deriv v) (τ t) + k * v (τ t)) := by
  have h1 : ∀ w : ℝ, HasDerivAt (fun x ↦ ρ x * v (τ x))
      (deriv ρ w * v (τ w) + (ρ w)⁻¹ * deriv v (τ w)) w := fun w ↦ by
    have hdτ : HasDerivAt τ ((ρ w) ^ (-2 : ℤ)) w := hτ w ▸ (hτ_diff w).hasDerivAt
    refine (((hρ w).2.1.hasDerivAt).mul ((hv (τ w)).hasDerivAt.comp w hdτ)).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [zpow_neg, zpow_ofNat]; field_simp [(hρ w).1]
  have hderiv_eq : deriv (fun x ↦ ρ x * v (τ x)) =
      fun w ↦ deriv ρ w * v (τ w) + (ρ w)⁻¹ * deriv v (τ w) := funext fun w ↦ (h1 w).deriv
  obtain ⟨hne, hdρ, hdρ', hodeρ⟩ := hρ t
  have hdτ_t : HasDerivAt τ ((ρ t) ^ (-2 : ℤ)) t := hτ t ▸ (hτ_diff t).hasDerivAt
  have h2 : HasDerivAt (deriv (fun x ↦ ρ x * v (τ x)))
      (deriv (deriv ρ) t * v (τ t) + (ρ t) ^ (-3 : ℤ) * deriv (deriv v) (τ t)) t := by
    rw [hderiv_eq]
    refine ((hdρ'.hasDerivAt.mul ((hv (τ t)).hasDerivAt.comp t hdτ_t)).add
      ((hdρ.hasDerivAt.inv hne).mul ((hv' (τ t)).hasDerivAt.comp t hdτ_t))).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.inv_apply]
    rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]; field_simp [hne]; ring
  exact ⟨(h1 t).differentiableAt, h2.differentiableAt,
    by rw [h2.deriv]; linear_combination v (τ t) * hodeρ⟩

private lemma deriv_deriv_ermakovGaugeScale_comp {q ρ τ τ_inv u : ℝ → ℝ} {k : ℝ}
    (hρ : IsErmakovSol q k ρ) (hτ_diff : Differentiable ℝ τ)
    (hτ : ∀ t : ℝ, deriv τ t = (ρ t) ^ (-2 : ℤ))
    (hleft : ∀ t : ℝ, τ_inv (τ t) = t) (hright : ∀ s : ℝ, τ (τ_inv s) = s)
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (s : ℝ) :
    DifferentiableAt ℝ (fun r ↦ ermakovGaugeScale ρ u (τ_inv r)) s ∧
      DifferentiableAt ℝ (deriv (fun r ↦ ermakovGaugeScale ρ u (τ_inv r))) s ∧
      deriv (deriv (fun r ↦ ermakovGaugeScale ρ u (τ_inv r))) s +
          k * ermakovGaugeScale ρ u (τ_inv s) =
        (ρ (τ_inv s)) ^ (3 : ℤ) * (deriv (deriv u) (τ_inv s) + q (τ_inv s) * u (τ_inv s)) := by
  let v : ℝ → ℝ := fun r ↦ ermakovGaugeScale ρ u (τ_inv r)
  have hρ_ne : ∀ t : ℝ, ρ t ≠ 0 := fun t ↦ (hρ t).1
  have hd_inv : ∀ r : ℝ, HasDerivAt τ_inv ((ρ (τ_inv r)) ^ (2 : ℤ)) r := fun r ↦ by
    simpa only [ermakovDualModulation_apply, inv_zpow, ← zpow_neg, neg_neg] using
      hasDerivAt_inv_reparam_of_ermakovDualModulation hρ_ne hτ_diff hτ hleft hright r
  have hv1 : ∀ r : ℝ, HasDerivAt v
      (-deriv ρ (τ_inv r) * u (τ_inv r) + ρ (τ_inv r) * deriv u (τ_inv r)) r := fun r ↦ by
    have hne := hρ_ne (τ_inv r)
    refine ((((hρ (τ_inv r)).2.1.hasDerivAt.comp r (hd_inv r)).inv hne).mul
      ((hu (τ_inv r)).hasDerivAt.comp r (hd_inv r))).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.inv_apply]; rw [zpow_ofNat]; field_simp [hne]
  have hv_deriv : deriv v =
      fun r ↦ -deriv ρ (τ_inv r) * u (τ_inv r) + ρ (τ_inv r) * deriv u (τ_inv r) :=
    funext fun r ↦ (hv1 r).deriv
  have hne := hρ_ne (τ_inv s)
  have hd1 := (((hρ (τ_inv s)).2.2.1.hasDerivAt.comp s (hd_inv s)).neg).mul
    ((hu (τ_inv s)).hasDerivAt.comp s (hd_inv s))
  have hd2 := ((hρ (τ_inv s)).2.1.hasDerivAt.comp s (hd_inv s)).mul
    ((hu' (τ_inv s)).hasDerivAt.comp s (hd_inv s))
  have hv2 : HasDerivAt (deriv v) (-k * v s +
      (ρ (τ_inv s)) ^ (3 : ℤ) * (deriv (deriv u) (τ_inv s) + q (τ_inv s) * u (τ_inv s))) s := by
    rw [hv_deriv]; refine (hd1.add hd2).congr_deriv ?_
    have hodeρ := (hρ (τ_inv s)).2.2.2; rw [mul_zpow_neg_three_eq_div_pow_three] at hodeρ
    have hρ'' : deriv (deriv ρ) (τ_inv s) = -q (τ_inv s) * ρ (τ_inv s) + k / (ρ (τ_inv s)) ^ 3 :=
      by linarith
    dsimp only [Function.comp_apply, Pi.neg_apply, v, ermakovGaugeScale_apply]
    rw [hρ'', zpow_ofNat, zpow_ofNat]; field_simp [hne]; ring
  exact ⟨(hv1 s).differentiableAt, hv2.differentiableAt, by rw [hv2.deriv]; ring⟩

/-- **Hill linear autonomisation equivalence** under `s ↦ ermakovGaugeScale ρ u (τ_inv s)`. -/
theorem isHillLinearSol_ermakovGaugeScale_comp_iff {q ρ τ τ_inv u : ℝ → ℝ} {k : ℝ}
    (hρ : IsErmakovSol q k ρ) (hτ_diff : Differentiable ℝ τ)
    (hτ : ∀ t : ℝ, deriv τ t = (ρ t) ^ (-2 : ℤ))
    (hleft : ∀ t : ℝ, τ_inv (τ t) = t) (hright : ∀ s : ℝ, τ (τ_inv s) = s) :
    IsHillLinearSol (fun _ ↦ k) (fun s ↦ ermakovGaugeScale ρ u (τ_inv s)) ↔
      IsHillLinearSol q u := by
  let v : ℝ → ℝ := fun s ↦ ermakovGaugeScale ρ u (τ_inv s)
  have hu_eq : u = fun t ↦ ρ t * v (τ t) := by
    ext t; simp [v, ermakovGaugeScale_apply, hleft t, mul_inv_cancel_left₀ (hρ t).1]
  constructor
  · intro hv; rw [hu_eq]; intro t
    obtain ⟨hd1, hd2, hid⟩ := deriv_deriv_mul_comp_reparam_of_isErmakovSol hρ hτ_diff hτ
      hv.differentiable hv.differentiable_deriv t
    exact ⟨hd1, hd2, by rw [hid, (hv (τ t)).2.2, mul_zero]⟩
  · intro hu s
    obtain ⟨hd1, hd2, hid⟩ := deriv_deriv_ermakovGaugeScale_comp hρ hτ_diff hτ hleft hright
      hu.differentiable hu.differentiable_deriv s
    exact ⟨hd1, hd2, by rw [hid, (hu (τ_inv s)).2.2, mul_zero]⟩

/-- **Nonlinear Ermakov autonomisation equivalence** under `s ↦ ermakovGaugeScale ρ u (τ_inv s)`.
-/
theorem isErmakovSol_ermakovGaugeScale_comp_iff {q ρ τ τ_inv u : ℝ → ℝ} {k c : ℝ}
    (hρ : IsErmakovSol q k ρ) (hτ_diff : Differentiable ℝ τ)
    (hτ : ∀ t : ℝ, deriv τ t = (ρ t) ^ (-2 : ℤ))
    (hleft : ∀ t : ℝ, τ_inv (τ t) = t) (hright : ∀ s : ℝ, τ (τ_inv s) = s) :
    IsErmakovSol (fun _ ↦ k) c (fun s ↦ ermakovGaugeScale ρ u (τ_inv s)) ↔ IsErmakovSol q c u := by
  let v : ℝ → ℝ := fun s ↦ ermakovGaugeScale ρ u (τ_inv s)
  have hu_eq : u = fun t ↦ ρ t * v (τ t) := by
    ext t; simp [v, ermakovGaugeScale_apply, hleft t, mul_inv_cancel_left₀ (hρ t).1]
  constructor
  · intro hv; rw [hu_eq]; intro t
    obtain ⟨hd1, hd2, hid⟩ := deriv_deriv_mul_comp_reparam_of_isErmakovSol hρ hτ_diff hτ
      (fun s ↦ (hv s).2.1) (fun s ↦ (hv s).2.2.1) t
    refine ⟨mul_ne_zero (hρ t).1 (hv (τ t)).1, hd1, hd2, ?_⟩
    rw [hid, (hv (τ t)).2.2.2, mul_zpow]; ring
  · intro hu s
    obtain ⟨hd1, hd2, hid⟩ := deriv_deriv_ermakovGaugeScale_comp hρ hτ_diff hτ hleft hright
      (fun t ↦ (hu t).2.1) (fun t ↦ (hu t).2.2.1) s
    refine ⟨mul_ne_zero (inv_ne_zero (hρ (τ_inv s)).1) (hu (τ_inv s)).1, hd1, hd2, ?_⟩
    dsimp only; rw [hid, (hu (τ_inv s)).2.2.2, ermakovGaugeScale_apply, mul_zpow, inv_zpow]
    rw [← zpow_neg]; simp only [neg_neg]; ring

/-! ### 5. Affine Airy–Ermakov Theory (`q(z) = a * z + b`), `q(z) = -z`, and Witnesses -/

/-- The real cube-root Airy–Ermakov spatial scale `α(a)` satisfying `α(a) ^ 3 = -a`, mapping
`y''(x) = x * y(x)` via `z ↦ y(α(a) * (z + b / a))` to `Ω''(z) + (a * z + b) * Ω(z) = 0`. -/
@[expose] noncomputable def airyErmakovScale (a : ℝ) : ℝ :=
  if 0 ≤ a then -(a ^ (1 / 3 : ℝ)) else (-a) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `PaperLib.ODE.airyErmakovScale`. -/
theorem airyErmakovScale_def (a : ℝ) :
    airyErmakovScale a = if 0 ≤ a then -(a ^ (1 / 3 : ℝ)) else (-a) ^ (1 / 3 : ℝ) := rfl

/-- Cube identity `(airyErmakovScale a) ^ 3 = -a` for every `a : ℝ`. -/
@[simp, grind =] theorem airyErmakovScale_pow_three (a : ℝ) : airyErmakovScale a ^ 3 = -a := by
  rw [airyErmakovScale_def]; split_ifs with ha
  · rw [Odd.neg_pow (by decide : Odd 3), ← Real.rpow_natCast (a ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul ha, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  · rw [← Real.rpow_natCast ((-a) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Strict negativity of `PaperLib.ODE.airyErmakovScale a` when `0 < a`. -/
theorem airyErmakovScale_neg {a : ℝ} (ha : 0 < a) : airyErmakovScale a < 0 := by
  rw [airyErmakovScale_def]; split_ifs with h
  · exact neg_lt_zero.mpr (Real.rpow_pos_of_pos ha _)
  · exact absurd ha.le h

/-- Strict positivity of `PaperLib.ODE.airyErmakovScale a` when `a < 0`. -/
theorem airyErmakovScale_pos {a : ℝ} (ha : a < 0) : 0 < airyErmakovScale a := by
  rw [airyErmakovScale_def]; split_ifs with h <;>
    first | linarith | exact Real.rpow_pos_of_pos (neg_pos.mpr ha) _

/-- Nonvanishing of `PaperLib.ODE.airyErmakovScale a` whenever `a ≠ 0`. -/
theorem airyErmakovScale_ne_zero {a : ℝ} (ha : a ≠ 0) : airyErmakovScale a ≠ 0 := fun h ↦ by
  have h3 := congrArg (· ^ 3) h
  rw [airyErmakovScale_pow_three, zero_pow three_ne_zero] at h3; exact ha (neg_eq_zero.mp h3)

/-- Evaluation `airyErmakovScale (-1) = 1` for the canonical Airy potential `q(z) = -z`. -/
@[simp, grind =] theorem airyErmakovScale_neg_one : airyErmakovScale (-1) = 1 :=
  by simp [airyErmakovScale_def]

/-- Evaluation `airyErmakovScale (1 / 2) = -2 ^ (-1 / 3)` for `q(z) = z / 2`. -/
theorem airyErmakovScale_half : airyErmakovScale (1 / 2) = -((2 : ℝ) ^ (-1 / 3 : ℝ)) := by
  rw [airyErmakovScale_def]; split_ifs with h
  · rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 2; norm_num
  · linarith

/-- First scaled Airy basis function `z ↦ Real.airyAi (airyErmakovScale a * (z + b / a))`. -/
@[expose] noncomputable def airyErmakovAi (a b z : ℝ) : ℝ :=
  Real.airyAi (airyErmakovScale a * (z + b / a))

/-- Function-level unfolding of `PaperLib.ODE.airyErmakovAi`. -/
theorem airyErmakovAi_def (a b : ℝ) :
    airyErmakovAi a b = fun z ↦ Real.airyAi (airyErmakovScale a * (z + b / a)) := rfl

/-- Pointwise evaluation of `PaperLib.ODE.airyErmakovAi`. -/
@[simp, grind =] theorem airyErmakovAi_apply (a b z : ℝ) :
    airyErmakovAi a b z = Real.airyAi (airyErmakovScale a * (z + b / a)) := rfl

/-- Second scaled Airy basis function `z ↦ Real.airyBi (airyErmakovScale a * (z + b / a))`. -/
@[expose] noncomputable def airyErmakovBi (a b z : ℝ) : ℝ :=
  Real.airyBi (airyErmakovScale a * (z + b / a))

/-- Function-level unfolding of `PaperLib.ODE.airyErmakovBi`. -/
theorem airyErmakovBi_def (a b : ℝ) :
    airyErmakovBi a b = fun z ↦ Real.airyBi (airyErmakovScale a * (z + b / a)) := rfl

/-- Pointwise evaluation of `PaperLib.ODE.airyErmakovBi`. -/
@[simp, grind =] theorem airyErmakovBi_apply (a b z : ℝ) :
    airyErmakovBi a b z = Real.airyBi (airyErmakovScale a * (z + b / a)) := rfl

/-- Canonical specialization `airyErmakovAi (-1) 0 = Real.airyAi`. -/
@[simp, grind =] theorem airyErmakovAi_neg_one_zero : airyErmakovAi (-1) 0 = Real.airyAi :=
  funext fun z ↦ by simp [airyErmakovAi_apply]

/-- Canonical specialization `airyErmakovBi (-1) 0 = Real.airyBi`. -/
@[simp, grind =] theorem airyErmakovBi_neg_one_zero : airyErmakovBi (-1) 0 = Real.airyBi :=
  funext fun z ↦ by simp [airyErmakovBi_apply]

private lemma contDiff_comp_airyErmakov {n : ℕ∞} {F : ℝ → ℝ} (a b : ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ n (fun z ↦ F (airyErmakovScale a * (z + b / a))) :=
  (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    (contDiff_const.mul (contDiff_id.add contDiff_const))

private lemma hasDerivAt_comp_airyErmakov {F : ℝ → ℝ} (hF : Differentiable ℝ F) (a b z : ℝ) :
    HasDerivAt (fun w ↦ F (airyErmakovScale a * (w + b / a)))
      (airyErmakovScale a * deriv F (airyErmakovScale a * (z + b / a))) z := by
  have hlin : HasDerivAt (fun w : ℝ ↦ airyErmakovScale a * (w + b / a)) (airyErmakovScale a) z := by
    simpa using (((hasDerivAt_id' z).add_const (b / a)).const_mul (airyErmakovScale a))
  exact ((hF _).hasDerivAt.comp z hlin).congr_deriv (mul_comm _ _)

private lemma deriv_deriv_comp_airyErmakov {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hode : ∀ x : ℝ, deriv (deriv F) x = x * F x) {a : ℝ} (ha : a ≠ 0) (b z : ℝ) :
    DifferentiableAt ℝ (deriv (fun w ↦ F (airyErmakovScale a * (w + b / a)))) z ∧
      deriv (deriv (fun w ↦ F (airyErmakovScale a * (w + b / a)))) z =
        -(a * z + b) * F (airyErmakovScale a * (z + b / a)) := by
  obtain ⟨hdF, hF'⟩ := contDiff_infty_iff_deriv.mp hF
  have hdF' : Differentiable ℝ (deriv F) := (contDiff_infty_iff_deriv.mp hF').1
  have h1 : deriv (fun w ↦ F (airyErmakovScale a * (w + b / a))) =
      fun w ↦ airyErmakovScale a * deriv F (airyErmakovScale a * (w + b / a)) :=
    funext fun w ↦ (hasDerivAt_comp_airyErmakov hdF a b w).deriv
  have hd2 : HasDerivAt (deriv (fun w ↦ F (airyErmakovScale a * (w + b / a))))
      (-(a * z + b) * F (airyErmakovScale a * (z + b / a))) z := by
    rw [h1]
    refine ((hasDerivAt_comp_airyErmakov hdF' a b z).const_mul (airyErmakovScale a)).congr_deriv ?_
    rw [hode (airyErmakovScale a * (z + b / a))]
    have hpow := airyErmakovScale_pow_three a
    calc _ = airyErmakovScale a ^ 3 * (z + b / a) * F (airyErmakovScale a * (z + b / a)) := by ring
      _ = _ := by rw [hpow]; field_simp [ha]
  exact ⟨hd2.differentiableAt, hd2.deriv⟩

/-- `PaperLib.ODE.airyErmakovAi a b` is `C^n` smooth (including `C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_airyErmakovAi {n : ℕ∞} (a b : ℝ) :
    ContDiff ℝ n (airyErmakovAi a b) := contDiff_comp_airyErmakov a b Real.contDiff_airyAi

/-- `PaperLib.ODE.airyErmakovBi a b` is `C^n` smooth (including `C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_airyErmakovBi {n : ℕ∞} (a b : ℝ) :
    ContDiff ℝ n (airyErmakovBi a b) := contDiff_comp_airyErmakov a b Real.contDiff_airyBi

/-- `PaperLib.ODE.airyErmakovAi a b` is differentiable everywhere on `ℝ`. -/
@[fun_prop] theorem differentiable_airyErmakovAi (a b : ℝ) : Differentiable ℝ (airyErmakovAi a b) :=
  fun z ↦ (hasDerivAt_comp_airyErmakov Real.differentiable_airyAi a b z).differentiableAt

/-- `PaperLib.ODE.airyErmakovBi a b` is differentiable everywhere on `ℝ`. -/
@[fun_prop] theorem differentiable_airyErmakovBi (a b : ℝ) : Differentiable ℝ (airyErmakovBi a b) :=
  fun z ↦ (hasDerivAt_comp_airyErmakov Real.differentiable_airyBi a b z).differentiableAt

/-- Pointwise first derivative of `PaperLib.ODE.airyErmakovAi a b`. -/
theorem deriv_airyErmakovAi (a b z : ℝ) : deriv (airyErmakovAi a b) z =
    airyErmakovScale a * deriv Real.airyAi (airyErmakovScale a * (z + b / a)) :=
  (hasDerivAt_comp_airyErmakov Real.differentiable_airyAi a b z).deriv

/-- Pointwise first derivative of `PaperLib.ODE.airyErmakovBi a b`. -/
theorem deriv_airyErmakovBi (a b z : ℝ) : deriv (airyErmakovBi a b) z =
    airyErmakovScale a * deriv Real.airyBi (airyErmakovScale a * (z + b / a)) :=
  (hasDerivAt_comp_airyErmakov Real.differentiable_airyBi a b z).deriv

/-- Pointwise second derivative of `PaperLib.ODE.airyErmakovAi a b` for `a ≠ 0`. -/
theorem deriv_deriv_airyErmakovAi {a : ℝ} (ha : a ≠ 0) (b z : ℝ) :
    deriv (deriv (airyErmakovAi a b)) z = -(a * z + b) * airyErmakovAi a b z :=
  (deriv_deriv_comp_airyErmakov Real.contDiff_airyAi Real.deriv_deriv_airyAi ha b z).2

/-- Pointwise second derivative of `PaperLib.ODE.airyErmakovBi a b` for `a ≠ 0`. -/
theorem deriv_deriv_airyErmakovBi {a : ℝ} (ha : a ≠ 0) (b z : ℝ) :
    deriv (deriv (airyErmakovBi a b)) z = -(a * z + b) * airyErmakovBi a b z :=
  (deriv_deriv_comp_airyErmakov Real.contDiff_airyBi Real.deriv_deriv_airyBi ha b z).2

/-- `PaperLib.ODE.airyErmakovAi a b` solves `Ω''(z) + (a * z + b) * Ω(z) = 0` (`a ≠ 0`). -/
theorem isHillLinearSol_airyErmakovAi {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsHillLinearSol (fun z ↦ a * z + b) (airyErmakovAi a b) := fun z ↦
  ⟨differentiable_airyErmakovAi a b z,
    (deriv_deriv_comp_airyErmakov Real.contDiff_airyAi Real.deriv_deriv_airyAi ha b z).1,
    by rw [deriv_deriv_airyErmakovAi ha]; ring⟩

/-- `PaperLib.ODE.airyErmakovBi a b` solves `Ω''(z) + (a * z + b) * Ω(z) = 0` (`a ≠ 0`). -/
theorem isHillLinearSol_airyErmakovBi {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsHillLinearSol (fun z ↦ a * z + b) (airyErmakovBi a b) := fun z ↦
  ⟨differentiable_airyErmakovBi a b z,
    (deriv_deriv_comp_airyErmakov Real.contDiff_airyBi Real.deriv_deriv_airyBi ha b z).1,
    by rw [deriv_deriv_airyErmakovBi ha]; ring⟩

/-- Canonical Airy specialization `q(z) = -z`: `Real.airyAi` solves `Ω''(z) - z * Ω(z) = 0`. -/
theorem isHillLinearSol_neg_airyAi : IsHillLinearSol (fun z ↦ -z) Real.airyAi :=
  by simpa using isHillLinearSol_airyErmakovAi (by norm_num : (-1 : ℝ) ≠ 0) 0

/-- Canonical Airy specialization `q(z) = -z`: `Real.airyBi` solves `Ω''(z) - z * Ω(z) = 0`. -/
theorem isHillLinearSol_neg_airyBi : IsHillLinearSol (fun z ↦ -z) Real.airyBi :=
  by simpa using isHillLinearSol_airyErmakovBi (by norm_num : (-1 : ℝ) ≠ 0) 0

/-- **Constant Wronskian of the affine Airy basis**:
`W(airyErmakovAi a b, airyErmakovBi a b)(z) = airyErmakovScale a / π`. -/
theorem wronskian_airyErmakovAi_airyErmakovBi (a b z : ℝ) :
    airyErmakovAi a b z * deriv (airyErmakovBi a b) z -
        deriv (airyErmakovAi a b) z * airyErmakovBi a b z =
      airyErmakovScale a / Real.pi := by
  rw [deriv_airyErmakovAi, deriv_airyErmakovBi, airyErmakovAi_apply, airyErmakovBi_apply]
  calc _ = airyErmakovScale a * (Real.airyAi (airyErmakovScale a * (z + b / a)) *
          deriv Real.airyBi (airyErmakovScale a * (z + b / a)) -
        deriv Real.airyAi (airyErmakovScale a * (z + b / a)) *
          Real.airyBi (airyErmakovScale a * (z + b / a))) := by ring
    _ = airyErmakovScale a / Real.pi := by rw [Real.wronskian_airyAi_airyBi, div_eq_mul_inv]

/-- Nonvanishing Wronskian of `airyErmakovAi a b` and `airyErmakovBi a b` (`a ≠ 0`). -/
theorem wronskian_airyErmakovAi_airyErmakovBi_ne_zero {a : ℝ} (ha : a ≠ 0) (b z : ℝ) :
    airyErmakovAi a b z * deriv (airyErmakovBi a b) z -
        deriv (airyErmakovAi a b) z * airyErmakovBi a b z ≠ 0 :=
  (wronskian_airyErmakovAi_airyErmakovBi a b z).symm ▸
    div_ne_zero (airyErmakovScale_ne_zero ha) Real.pi_ne_zero

/-- `PaperLib.ODE.airyErmakovAi a b` and `PaperLib.ODE.airyErmakovBi a b` have no common zero. -/
theorem airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero (a b z : ℝ) :
    airyErmakovAi a b z ≠ 0 ∨ airyErmakovBi a b z ≠ 0 :=
  Real.airyAi_ne_zero_or_airyBi_ne_zero (airyErmakovScale a * (z + b / a))

/-- Linear independence of `airyErmakovAi a b` and `airyErmakovBi a b` (`a ≠ 0`). -/
theorem linearIndependent_airyErmakovAi_airyErmakovBi {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    LinearIndependent ℝ ![airyErmakovAi a b, airyErmakovBi a b] :=
  linearIndependent_of_wronskian_ne_zero (differentiable_airyErmakovAi a b 0)
    (differentiable_airyErmakovBi a b 0) (wronskian_airyErmakovAi_airyErmakovBi_ne_zero ha b 0)

/-- **Affine Airy–Ermakov nonlinear superposition** (`q(z) = a * z + b`, `a ≠ 0`). -/
theorem isErmakovSol_ermakovSuperposition_airy {a b c₁ c₂ c₃ k : ℝ} (ha : a ≠ 0)
    (hc₁ : 0 < c₁) (hdet : 0 < c₁ * c₃ - c₂ ^ 2)
    (hk : (c₁ * c₃ - c₂ ^ 2) * (airyErmakovScale a / Real.pi) ^ 2 = k) :
    IsErmakovSol (fun z ↦ a * z + b) k
      (ermakovSuperposition c₁ c₂ c₃ (airyErmakovAi a b) (airyErmakovBi a b)) := by
  refine isErmakovSol_ermakovSuperposition (isHillLinearSol_airyErmakovAi ha b)
    (isHillLinearSol_airyErmakovBi ha b)
    (fun z ↦ ermakovQuadForm_pos hc₁ hdet (airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero a b z))
    fun z ↦ ?_
  rw [wronskian_airyErmakovAi_airyErmakovBi]; exact hk

/-- **Canonical Airy–Ermakov nonlinear superposition theorem** for `q(z) = -z`. -/
theorem isErmakovSol_ermakovSuperposition_neg_airy {c₁ c₂ c₃ k : ℝ}
    (hc₁ : 0 < c₁) (hdet : 0 < c₁ * c₃ - c₂ ^ 2) (hk : (c₁ * c₃ - c₂ ^ 2) / Real.pi ^ 2 = k) :
    IsErmakovSol (fun z ↦ -z) k (ermakovSuperposition c₁ c₂ c₃ Real.airyAi Real.airyBi) := by
  have h := isErmakovSol_ermakovSuperposition_airy (b := 0) (by norm_num : (-1 : ℝ) ≠ 0) hc₁ hdet
    (by simpa [airyErmakovScale_neg_one, one_div, div_eq_mul_inv, inv_pow] using hk)
  simpa [airyErmakovAi_neg_one_zero, airyErmakovBi_neg_one_zero] using h

/-- **Global smooth positive affine Airy–Ermakov boundary-value solvability** at `z₀ : ℝ`
(`q(z) = a * z + b`, `a ≠ 0`, `0 < k`, `0 < ψ₀`). -/
theorem exists_posDef_airy_ermakovSuperposition_eq_at {a b z₀ k ψ₀ : ℝ} (ha : a ≠ 0)
    (hk : 0 < k) (hψ₀ : 0 < ψ₀) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ c₁ * c₃ - c₂ ^ 2 = k / (airyErmakovScale a / Real.pi) ^ 2 ∧
        ContDiff ℝ ∞ (ermakovSuperposition c₁ c₂ c₃ (airyErmakovAi a b) (airyErmakovBi a b)) ∧
        (∀ z : ℝ, 0 < ermakovSuperposition c₁ c₂ c₃ (airyErmakovAi a b) (airyErmakovBi a b) z) ∧
        IsErmakovSol (fun z ↦ a * z + b) k
          (ermakovSuperposition c₁ c₂ c₃ (airyErmakovAi a b) (airyErmakovBi a b)) ∧
        ermakovSuperposition c₁ c₂ c₃ (airyErmakovAi a b) (airyErmakovBi a b) z₀ = ψ₀ := by
  have hW : airyErmakovScale a / Real.pi ≠ 0 :=
    div_ne_zero (airyErmakovScale_ne_zero ha) Real.pi_ne_zero
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, _, hval⟩ := exists_posDef_ermakovSuperposition_eq_at
    (airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero a b z₀) hW hk hψ₀
  have hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2 := hdet ▸ div_pos hk (sq_pos_of_ne_zero hW)
  refine ⟨c₁, c₂, c₃, hc₁, hdet,
    contDiff_ermakovSuperposition (contDiff_airyErmakovAi a b) (contDiff_airyErmakovBi a b)
      (fun z ↦ ermakovQuadForm_pos hc₁ hdet_pos
        (airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero a b z)),
    fun z ↦ ermakovSuperposition_pos hc₁ hdet_pos
      (airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero a b z),
    isErmakovSol_ermakovSuperposition_airy ha hc₁ hdet_pos
      (by rw [hdet, div_mul_cancel₀ k (pow_ne_zero 2 hW)]), hval⟩

/-- **Benchmark witness 1 (free-particle Pinney mode).** `z ↦ √(1 + z ^ 2)` solves
`PaperLib.ODE.IsErmakovSol (fun _ ↦ 0) 1`. -/
theorem isErmakovSol_sqrt_one_add_sq :
    IsErmakovSol (fun _ ↦ 0) 1 (fun z ↦ Real.sqrt (1 + z ^ 2)) := by
  have h1 : IsHillLinearSol (fun _ ↦ 0) (fun _ ↦ 1) := fun _ ↦ by simp [deriv_const]
  have hd_id : deriv (fun x : ℝ ↦ x) = fun _ ↦ 1 := funext fun x ↦ (hasDerivAt_id' x).deriv
  have hid : IsHillLinearSol (fun _ ↦ 0) (fun z ↦ z) := fun z ↦
    ⟨differentiableAt_id, hd_id ▸ differentiableAt_const 1, by rw [hd_id, deriv_const]; ring⟩
  have hsup := isErmakovSol_ermakovSuperposition (c₁ := 1) (c₂ := 0) (c₃ := 1) (k := 1) h1 hid
    (fun z ↦ by simp only [ermakovQuadForm_apply]; linarith [sq_nonneg z])
    (fun z ↦ by rw [deriv_const, hd_id]; ring)
  rwa [show ermakovSuperposition 1 0 1 (fun _ ↦ 1) (fun z ↦ z) = fun z ↦ Real.sqrt (1 + z ^ 2) by
    ext z; simp [ermakovSuperposition_apply, ermakovQuadForm_apply]] at hsup

/-- **Benchmark witness 2 (canonical Airy–Ermakov mode for `q(z) = -z`).** -/
theorem isErmakovSol_airy_sum_sq :
    ContDiff ℝ ∞ (ermakovSuperposition 1 0 1 Real.airyAi Real.airyBi) ∧
      (∀ z : ℝ, 0 < ermakovSuperposition 1 0 1 Real.airyAi Real.airyBi z) ∧
      IsErmakovSol (fun z ↦ -z) (1 / Real.pi ^ 2)
        (ermakovSuperposition 1 0 1 Real.airyAi Real.airyBi) :=
  ⟨contDiff_ermakovSuperposition Real.contDiff_airyAi Real.contDiff_airyBi
      (fun z ↦ ermakovQuadForm_pos zero_lt_one (by norm_num)
        (Real.airyAi_ne_zero_or_airyBi_ne_zero z)),
    fun z ↦ ermakovSuperposition_pos zero_lt_one (by norm_num)
      (Real.airyAi_ne_zero_or_airyBi_ne_zero z),
    isErmakovSol_ermakovSuperposition_neg_airy zero_lt_one (by norm_num) (by norm_num)⟩

/-- **Benchmark witness 3 (general affine Airy–Ermakov mode for `q(z) = a * z + b`, `a ≠ 0`).**
-/
theorem isErmakovSol_airyErmakov_sum_sq {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ContDiff ℝ ∞ (ermakovSuperposition 1 0 1 (airyErmakovAi a b) (airyErmakovBi a b)) ∧
      (∀ z : ℝ, 0 < ermakovSuperposition 1 0 1 (airyErmakovAi a b) (airyErmakovBi a b) z) ∧
      IsErmakovSol (fun z ↦ a * z + b) ((airyErmakovScale a / Real.pi) ^ 2)
        (ermakovSuperposition 1 0 1 (airyErmakovAi a b) (airyErmakovBi a b)) :=
  ⟨contDiff_ermakovSuperposition (contDiff_airyErmakovAi a b) (contDiff_airyErmakovBi a b)
      (fun z ↦ ermakovQuadForm_pos zero_lt_one (by norm_num)
        (airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero a b z)),
    fun z ↦ ermakovSuperposition_pos zero_lt_one (by norm_num)
      (airyErmakovAi_ne_zero_or_airyErmakovBi_ne_zero a b z),
    isErmakovSol_ermakovSuperposition_airy ha zero_lt_one (by norm_num) (by ring)⟩

/-- **Hypothesis-sharpness theorem for Pinney's determinant relation.** -/
theorem not_isErmakovSol_ermakovSuperposition_of_det_mul_wronskian_sq_ne
    {q Ω₁ Ω₂ : ℝ → ℝ} {c₁ c₂ c₃ k z₀ : ℝ} (h₁ : IsHillLinearSol q Ω₁) (h₂ : IsHillLinearSol q Ω₂)
    (hpos : 0 < ermakovQuadForm c₁ c₂ c₃ Ω₁ Ω₂ z₀)
    (hne : (c₁ * c₃ - c₂ ^ 2) * (Ω₁ z₀ * deriv Ω₂ z₀ - deriv Ω₁ z₀ * Ω₂ z₀) ^ 2 ≠ k) :
    ¬ IsErmakovSol q k (ermakovSuperposition c₁ c₂ c₃ Ω₁ Ω₂) := fun hsol ↦ by
  obtain ⟨hΨ_ne, _, _, hode_sup⟩ := pinney_operator_at isOpen_univ
    (h₁.isHillLinearSolOn Set.univ) (h₂.isHillLinearSolOn Set.univ) (mem_univ z₀) hpos
  have hode := (hsol z₀).2.2.2; rw [hode_sup, mul_zpow_neg_three_eq_div_pow_three] at hode
  refine hne ?_; field_simp [hΨ_ne] at hode; exact hode

/-- **Sharpness witness for `k > 0`**: no global `PaperLib.ODE.IsErmakovSol (fun _ ↦ 0) (-1)`
satisfies `Ψ 0 = 1` and `deriv Ψ 0 = 0` (`√(1 - z ^ 2)` quenches at `z = ±1`). -/
theorem not_isErmakovSol_zero_neg_one_ivp {Ψ : ℝ → ℝ}
    (hΨ : IsErmakovSol (fun _ ↦ 0) (-1) Ψ) (h0 : Ψ 0 = 1) (hd0 : deriv Ψ 0 = 0) : False := by
  have hcont : Continuous Ψ := continuous_iff_continuousAt.mpr fun z ↦ (hΨ z).2.1.continuousAt
  have hpos : ∀ z : ℝ, 0 < Ψ z := fun z ↦ by
    by_contra! hle
    have h0mem : (0 : ℝ) ∈ Set.uIcc (Ψ 0) (Ψ z) := by
      rw [Set.mem_uIcc]; exact Or.inr ⟨hle, by linarith⟩
    obtain ⟨w, _, hw⟩ := intermediate_value_uIcc hcont.continuousOn h0mem
    exact (hΨ w).1 hw
  have h1 : IsHillLinearSol (fun _ ↦ 0) (fun _ ↦ 1) := fun _ ↦ by simp [deriv_const]
  have hd_id : deriv (fun x : ℝ ↦ x) = fun _ ↦ 1 := funext fun x ↦ (hasDerivAt_id' x).deriv
  have hid : IsHillLinearSol (fun _ ↦ 0) (fun z ↦ z) := fun z ↦
    ⟨differentiableAt_id, hd_id ▸ differentiableAt_const 1, by rw [hd_id, deriv_const]; ring⟩
  have huniq := (eq_ermakovSuperposition_of_isErmakovSolOn ordConnected_univ
    (h1.isHillLinearSolOn Set.univ) (hid.isHillLinearSolOn Set.univ)
    (hΨ.isErmakovSolOn Set.univ) (mem_univ 0)
    (by rw [hd_id, deriv_const]; norm_num) (fun z _ ↦ hpos z) 1 (mem_univ 1)).1
  have hQ_pos : 0 < Ψ 1 ^ 2 := sq_pos_of_pos (hpos 1)
  rw [← huniq] at hQ_pos; simp [h0, hd0, hd_id, deriv_const, ermakovQuadForm_apply] at hQ_pos

end PaperLib.ODE
