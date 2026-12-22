/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudoParabolic.Nemytskii1D
public import PaperLib.Analysis.PseudoParabolic.Resolvent1D

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Two-Component Degasperis–Procesi System: Canonical Definitions

Canonical Sobolev carriers, pointwise multiplication operators, `L^∞` / `W^{1,∞}` norms,
nonlocal nonlinearities `F` and `E`, and solution predicates for the Cauchy problem of the
two-component Degasperis–Procesi system on `ℝ`:
`∂_t m + 3 m u_x + m_x u + ρ ρ_x = 0`, `m = u - u_{xx}`, `∂_t ρ + u ρ_x + 2 u_x ρ = 0`,
proved under standard Lean axioms.

## Main declarations

* `PDE.TwoComponentDP.RealHk`: canonical whole-line `L²` Sobolev spaces `H^k(ℝ)`.
* `PDE.TwoComponentDP.wkpSqH1`, `PDE.TwoComponentDP.wkpSqH2`,
  `PDE.TwoComponentDP.wkpMulH1`, `PDE.TwoComponentDP.wkpMulH2`,
  `PDE.TwoComponentDP.wkpMulH1H0`, and their defining identities.
* `PDE.TwoComponentDP.lInftyNormHk`, `PDE.TwoComponentDP.w1InftyNormH3`.
* `PDE.TwoComponentDP.dpNonlinF`, `PDE.TwoComponentDP.dpNonlinE`.
* `PDE.TwoComponentDP.IsSolutionOn`, `PDE.TwoComponentDP.IsHamiltonianSolutionOn`,
  `PDE.TwoComponentDP.IsSolutionOn.mono`, `PDE.TwoComponentDP.IsHamiltonianSolutionOn.mono`.

## Formalization notes

None.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE.TwoComponentDP

open MeasureTheory
open scoped ZeroAtInfty

/-! ### 1. Canonical 1D Sobolev Carriers and Pointwise Multiplication -/

/-- Canonical real whole-line `L²` Sobolev space `H^k(ℝ) = W^{k,2}(ℝ)`. -/
abbrev RealHk (k : ℕ) : Type := TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k

private lemma abs_c0_le_norm (g : C₀(ℝ, ℝ)) (x : ℝ) : |g x| ≤ ‖g‖ := by
  simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    g.toBCF.norm_coe_le_norm x

private lemma contDiff_sq_real : ContDiff ℝ 2 (fun s : ℝ ↦ s ^ 2) := contDiff_id.pow 2

/-- Pointwise squaring `u ↦ u²` on `H¹(ℝ)`. -/
def wkpSqH1 (u : RealHk 1) : RealHk 1 :=
  TauCeti.nemytskiiH1Const contDiff_sq_real 0 u

/-- Defining formula for `wkpSqH1`. -/
theorem wkpSqH1_def (u : RealHk 1) :
    wkpSqH1 u =
      TauCeti.nemytskiiH1Const (f := fun s : ℝ ↦ s ^ 2) (contDiff_id.pow 2) 0 u := by
  simp only [wkpSqH1]

/-- Vanishing of `wkpSqH1` at zero: `wkpSqH1 0 = 0`. -/
@[simp]
theorem wkpSqH1_zero : wkpSqH1 0 = 0 := by rw [wkpSqH1_def, TauCeti.nemytskiiH1Const_zero]

/-- Pointwise squaring `u ↦ u²` on `H²(ℝ)`. -/
def wkpSqH2 (u : RealHk 2) : RealHk 2 :=
  TauCeti.nemytskiiH2Const contDiff_sq_real 0 u

/-- Defining formula for `wkpSqH2`. -/
theorem wkpSqH2_def (u : RealHk 2) :
    wkpSqH2 u =
      TauCeti.nemytskiiH2Const (f := fun s : ℝ ↦ s ^ 2) (contDiff_id.pow 2) 0 u := by
  simp only [wkpSqH2]

/-- Vanishing of `wkpSqH2` at zero: `wkpSqH2 0 = 0`. -/
@[simp]
theorem wkpSqH2_zero : wkpSqH2 0 = 0 := by rw [wkpSqH2_def, TauCeti.nemytskiiH2Const_zero]

/-- Pointwise multiplication `u · v` on `H¹(ℝ)` constructed by polarization. -/
def wkpMulH1 (u v : RealHk 1) : RealHk 1 :=
  (2 : ℝ)⁻¹ • (wkpSqH1 (u + v) - wkpSqH1 u - wkpSqH1 v)

/-- Defining polarization identity for `wkpMulH1`. -/
theorem wkpMulH1_def (u v : RealHk 1) :
    wkpMulH1 u v = (2 : ℝ)⁻¹ • (wkpSqH1 (u + v) - wkpSqH1 u - wkpSqH1 v) := by
  simp only [wkpMulH1]

/-- Pointwise multiplication `u · v` on `H²(ℝ)` constructed by polarization. -/
def wkpMulH2 (u v : RealHk 2) : RealHk 2 :=
  (2 : ℝ)⁻¹ • (wkpSqH2 (u + v) - wkpSqH2 u - wkpSqH2 v)

/-- Defining polarization identity for `wkpMulH2`. -/
theorem wkpMulH2_def (u v : RealHk 2) :
    wkpMulH2 u v = (2 : ℝ)⁻¹ • (wkpSqH2 (u + v) - wkpSqH2 u - wkpSqH2 v) := by
  simp only [wkpMulH2]

/-- Pointwise multiplication `H¹(ℝ) × L²(ℝ) → L²(ℝ)` (`RealHk 1 → RealHk 0 → RealHk 0`). -/
def wkpMulH1H0 (u : RealHk 1) (v : RealHk 0) : RealHk 0 :=
  let hu := TauCeti.wkpEval1D 1 le_rfl u
  have hmem : MemLp (fun x ↦ hu x * TauCeti.wkpValue1D 0 v x) 2 (volume : Measure ℝ) :=
    ((Lp.memLp (TauCeti.wkpValue1D 0 v)).abs.const_mul ‖hu‖).mono'
      (hu.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_c0_le_norm hu x) (abs_nonneg _))
  TauCeti.wkpZeroEquivLp1D.symm (hmem.toLp _)

/-- Almost-everywhere pointwise representation of `wkpMulH1H0`. -/
theorem wkpValue1D_wkpMulH1H0_ae (u : RealHk 1) (v : RealHk 0) :
    (TauCeti.wkpValue1D 0 (wkpMulH1H0 u v) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.wkpEval1D 1 le_rfl u x * TauCeti.wkpValue1D 0 v x := by
  rw [← TauCeti.wkpZeroEquivLp1D_apply]
  simp only [wkpMulH1H0, LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

/-! ### 2. `L^∞(ℝ)` and `W^{1,∞}(ℝ)` Norms on `RealHk` -/

/-- Uniform `L^∞(ℝ)` norm on `H^k(ℝ)` (`1 ≤ k`), given by the `C₀(ℝ, ℝ)` supremum norm of the
canonical continuous representative `TauCeti.wkpEval1D k hk u`. -/
@[expose] def lInftyNormHk {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) : ℝ :=
  ‖TauCeti.wkpEval1D k hk u‖

/-- Defining formula for `lInftyNormHk`. -/
theorem lInftyNormHk_def {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    lInftyNormHk hk u = ‖TauCeti.wkpEval1D k hk u‖ := rfl

/-- Vanishing of `lInftyNormHk` at zero: `lInftyNormHk hk 0 = 0`. -/
@[simp]
theorem lInftyNormHk_zero {k : ℕ} (hk : 1 ≤ k) : lInftyNormHk hk 0 = 0 := by simp [lInftyNormHk_def]

/-- `W^{1,∞}(ℝ)` norm on `H³(ℝ)`, defined as `‖u‖_{L^∞} + ‖∂_x u‖_{L^∞}`. -/
@[expose] def w1InftyNormH3 (u : RealHk 3) : ℝ :=
  lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2)) u +
    lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 u)

/-- Defining formula for `w1InftyNormH3`. -/
theorem w1InftyNormH3_def (u : RealHk 3) :
    w1InftyNormH3 u =
      lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2)) u +
        lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 u) := rfl

/-- Vanishing of the `W^{1,∞}` norm at zero: `w1InftyNormH3 0 = 0`. -/
@[simp]
theorem w1InftyNormH3_zero : w1InftyNormH3 0 = 0 := by simp [w1InftyNormH3_def]

/-! ### 3. Nonlocal Nonlinearities `F` and `E` -/

private def dpNonlinFAux (u : RealHk 3) : RealHk (2 + 1) :=
  -(3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
    (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))

/-- Nonlocal velocity self-interaction `F(u) = -(3 / 2) ∂_x (1 - ∂_x²)⁻¹ (u²) ∈ H³(ℝ)`. -/
def dpNonlinF (u : RealHk 3) : RealHk 3 := dpNonlinFAux u

/-- Defining formula for `dpNonlinF`. -/
theorem dpNonlinF_def (u : RealHk 3) :
    dpNonlinF u = -(3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)) := by
  dsimp [dpNonlinF, dpNonlinFAux]

/-- Vanishing of `dpNonlinF` at zero: `dpNonlinF 0 = 0`. -/
@[simp]
theorem dpNonlinF_zero : dpNonlinF 0 = 0 := by
  rw [dpNonlinF_def, ← TauCeti.Wkp.lowerOrderL_apply, map_zero, wkpSqH2_zero, map_zero, smul_zero]

private def dpNonlinEAux (ρ : RealHk 2) : RealHk (2 + 1) :=
  -(1 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ)

/-- Nonlocal density coupling `E(ρ) = -(1 / 2) ∂_x (1 - ∂_x²)⁻¹ (ρ²) ∈ H³(ℝ)`. -/
def dpNonlinE (ρ : RealHk 2) : RealHk 3 := dpNonlinEAux ρ

/-- Defining formula for `dpNonlinE`. -/
theorem dpNonlinE_def (ρ : RealHk 2) :
    dpNonlinE ρ = -(1 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
      (wkpSqH2 ρ) := by
  dsimp [dpNonlinE, dpNonlinEAux]

/-- Vanishing of `dpNonlinE` at zero: `dpNonlinE 0 = 0`. -/
@[simp]
theorem dpNonlinE_zero : dpNonlinE 0 = 0 := by
  rw [dpNonlinE_def, wkpSqH2_zero, map_zero, smul_zero]

/-! ### 4. Two-Component Degasperis–Procesi Solution Predicates -/

/-- Momentum-form solution `(u, ρ)` on a time set `I ⊆ ℝ` of the two-component
Degasperis–Procesi system with `(k₁, k₂, k₃) = (1, 1, 1)` and `m = u - u_{xx}`:
`∂_t m + 3 m u_x + m_x u + ρ ρ_x = 0` in `H⁰(ℝ)` and `∂_t ρ + u ρ_x + 2 u_x ρ = 0` in `H¹(ℝ)`,
with initial data `(u(0), ρ(0)) = (u₀, ρ₀)`. -/
@[expose] def IsSolutionOn (I : Set ℝ) (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2) : Prop :=
  ContinuousOn u I ∧ ContinuousOn ρ I ∧ u 0 = u₀ ∧ ρ 0 = ρ₀ ∧
  (∀ t ∈ I, let m : RealHk 1 := TauCeti.helmholtzOp1D 1 1 (u t)
    HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 0 (TauCeti.helmholtzOp1D 1 1 (u τ)))
      (-(3 : ℝ) • wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u t)))
          (TauCeti.Wkp.lowerOrder 0 m) -
        wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
          (TauCeti.wkpDeriv1D 0 m) -
        wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 (ρ t))
          (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 (ρ t)))) I t) ∧
  (∀ t ∈ I, HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (ρ τ))
    (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
        (TauCeti.wkpDeriv1D 1 (ρ t)) -
      (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u t)))
        (TauCeti.Wkp.lowerOrder 1 (ρ t))) I t)

/-- Nonlocal hyperbolic-form solution `(u, ρ)` on a time set `I ⊆ ℝ` of the two-component
Degasperis–Procesi system:
`∂_t u + u u_x = F(u) + E(ρ)` in `H²(ℝ)` and `∂_t ρ + u ρ_x = -2 u_x ρ` in `H¹(ℝ)`,
with initial data `(u(0), ρ(0)) = (u₀, ρ₀)`. -/
@[expose] def IsHamiltonianSolutionOn (I : Set ℝ) (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2) : Prop :=
  ContinuousOn u I ∧ ContinuousOn ρ I ∧ u 0 = u₀ ∧ ρ 0 = ρ₀ ∧
  (∀ t ∈ I, HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 2 (u τ))
    (-wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (u t)) (TauCeti.wkpDeriv1D 2 (u t)) +
      TauCeti.Wkp.lowerOrder 2 (dpNonlinF (u t)) +
      TauCeti.Wkp.lowerOrder 2 (dpNonlinE (ρ t))) I t) ∧
  (∀ t ∈ I, HasDerivWithinAt (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (ρ τ))
    (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u t)))
        (TauCeti.wkpDeriv1D 1 (ρ t)) -
      (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u t)))
        (TauCeti.Wkp.lowerOrder 1 (ρ t))) I t)

/-- Monotonicity of momentum-form solutions under restriction to a subset `J ⊆ I`. -/
theorem IsSolutionOn.mono {I J : Set ℝ} (hJI : J ⊆ I)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (h : IsSolutionOn I u₀ ρ₀ u ρ) : IsSolutionOn J u₀ ρ₀ u ρ :=
  ⟨h.1.mono hJI, h.2.1.mono hJI, h.2.2.1, h.2.2.2.1,
    fun t ht ↦ (h.2.2.2.2.1 t (hJI ht)).mono hJI, fun t ht ↦ (h.2.2.2.2.2 t (hJI ht)).mono hJI⟩

/-- Monotonicity of nonlocal hyperbolic-form solutions under restriction to a subset `J ⊆ I`. -/
theorem IsHamiltonianSolutionOn.mono {I J : Set ℝ} (hJI : J ⊆ I)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    (h : IsHamiltonianSolutionOn I u₀ ρ₀ u ρ) : IsHamiltonianSolutionOn J u₀ ρ₀ u ρ :=
  ⟨h.1.mono hJI, h.2.1.mono hJI, h.2.2.1, h.2.2.2.1,
    fun t ht ↦ (h.2.2.2.2.1 t (hJI ht)).mono hJI, fun t ht ↦ (h.2.2.2.2.2 t (hJI ht)).mono hJI⟩

end PDE.TwoComponentDP
