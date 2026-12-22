module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Doss–Sussmann Dispersion Flows and Controlled Ordinary Differential Equations

Formalizes one-dimensional Doss–Sussmann dispersion flows over arbitrary (possibly degenerate)
volatilities, slice order isomorphisms $\mathbb{R} \simeq_o \mathbb{R}$, variational cocycle and
Liouville exponential positivity formulas, canonical constant-volatility and linear-volatility
dispersion flows, and exact $C^1$ chain-rule equivalence with controlled ordinary differential
equations.

## Main declarations

* `ProbabilityTheory.IsGlobalDispersionFlow`, `ProbabilityTheory.dossSussmannReducedField`,
  `ProbabilityTheory.SolvesDossSussmannReduced`, `ProbabilityTheory.dossSussmannReconstruct`.
* `ProbabilityTheory.dossSussmannFlowOrderIso`,
  `ProbabilityTheory.IsGlobalDispersionFlow.var_add`,
  `ProbabilityTheory.IsGlobalDispersionFlow.eq_exp_integral_deriv`.
* `ProbabilityTheory.constDispersionFlow`, `ProbabilityTheory.constDispersionVar`,
  `ProbabilityTheory.isGlobalDispersionFlow_constDispersionFlow`,
  `ProbabilityTheory.linDispersionFlow`, `ProbabilityTheory.linDispersionVar`,
  `ProbabilityTheory.isGlobalDispersionFlow_linDispersionFlow`.
* `ProbabilityTheory.SolvesControlledIntegralODE`,
  `ProbabilityTheory.solvesDossSussmannReduced_iff_solvesControlledIntegralODE`.

## References

* Dominic Phillips, Charles Matthews, Benedict Leimkuhler, *Numerical Methods with Coordinate
  Transforms for Efficient Brownian Dynamics Simulations*, arXiv:2307.02913 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory
open MeasureTheory Filter Set Real Function
open scoped NNReal ENNReal Topology ContDiff

section Definitions

/-- Global dispersion flow $(\Phi, J)$ for $\sigma : \mathbb{R} \to \mathbb{R}$. -/
def IsGlobalDispersionFlow (σ : ℝ → ℝ) (Φ J : ℝ → ℝ → ℝ) : Prop :=
  Continuous (uncurry Φ) ∧ Continuous (uncurry J) ∧ (∀ y, Φ 0 y = y) ∧
    (∀ z y, HasDerivAt (fun u ↦ Φ u y) (σ (Φ z y)) z) ∧ (∀ z y, 0 < J z y) ∧
    (∀ z y, HasDerivAt (fun v ↦ Φ z v) (J z y) y) ∧ ∀ z₁ z₂ y, Φ (z₁ + z₂) y = Φ z₁ (Φ z₂ y)

/-- Definitional characterization of `IsGlobalDispersionFlow`. -/
@[simp, grind =] lemma isGlobalDispersionFlow_iff {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ} :
    IsGlobalDispersionFlow σ Φ J ↔ Continuous (uncurry Φ) ∧ Continuous (uncurry J) ∧
      (∀ y, Φ 0 y = y) ∧ (∀ z y, HasDerivAt (fun u ↦ Φ u y) (σ (Φ z y)) z) ∧
      (∀ z y, 0 < J z y) ∧ (∀ z y, HasDerivAt (fun v ↦ Φ z v) (J z y) y) ∧
      ∀ z₁ z₂ y, Φ (z₁ + z₂) y = Φ z₁ (Φ z₂ y) := Iff.rfl

namespace IsGlobalDispersionFlow
variable {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}

/-- Joint continuity of the dispersion flow $\Phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
protected lemma continuous_flow (h : IsGlobalDispersionFlow σ Φ J) : Continuous (uncurry Φ) := h.1

/-- Joint continuity of the spatial variational derivative $J$. -/
protected lemma continuous_var (h : IsGlobalDispersionFlow σ Φ J) : Continuous (uncurry J) := h.2.1

/-- Identity initial condition $\Phi(0, y) = y$ of a global dispersion flow. -/
protected lemma zero_apply (h : IsGlobalDispersionFlow σ Φ J) (y : ℝ) : Φ 0 y = y := h.2.2.1 y

/-- Dispersion ODE $\partial_z \Phi(z, y) = \sigma(\Phi(z, y))$ in the increment variable $z$. -/
protected lemma hasDerivAt_fst (h : IsGlobalDispersionFlow σ Φ J) (z y : ℝ) :
    HasDerivAt (fun u ↦ Φ u y) (σ (Φ z y)) z := h.2.2.2.1 z y

/-- Strict positivity $0 < J(z, y)$ of the spatial variational derivative. -/
protected lemma var_pos (h : IsGlobalDispersionFlow σ Φ J) (z y : ℝ) : 0 < J z y := h.2.2.2.2.1 z y

/-- Nonvanishing $J(z, y) \ne 0$ of the spatial variational derivative. -/
protected lemma var_ne_zero (h : IsGlobalDispersionFlow σ Φ J) (z y : ℝ) :
    J z y ≠ 0 := (h.var_pos z y).ne'

/-- Spatial derivative $\partial_y \Phi(z, y) = J(z, y)$ in the state variable $y$. -/
protected lemma hasDerivAt_snd (h : IsGlobalDispersionFlow σ Φ J) (z y : ℝ) :
    HasDerivAt (fun v ↦ Φ z v) (J z y) y := h.2.2.2.2.2.1 z y

/-- Group flow composition law $\Phi(z_1 + z_2, y) = \Phi(z_1, \Phi(z_2, y))$. -/
protected lemma add_apply (h : IsGlobalDispersionFlow σ Φ J) (z₁ z₂ y : ℝ) :
    Φ (z₁ + z₂) y = Φ z₁ (Φ z₂ y) := h.2.2.2.2.2.2 z₁ z₂ y

/-- Continuity of $a \mapsto \Phi(f(a), g(a))$ for continuous $f, g : \alpha \to \mathbb{R}$. -/
protected lemma continuous_comp₂ {α : Type*} [TopologicalSpace α] (h : IsGlobalDispersionFlow σ Φ J)
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous (fun a ↦ Φ (f a) (g a)) :=
  h.continuous_flow.comp (hf.prodMk hg)

/-- Continuity of $a \mapsto J(f(a), g(a))$ for continuous maps $f, g : \alpha \to \mathbb{R}$. -/
protected lemma continuous_var_comp₂ {α : Type*} [TopologicalSpace α]
    (h : IsGlobalDispersionFlow σ Φ J) {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ J (f a) (g a)) := h.continuous_var.comp (hf.prodMk hg)

end IsGlobalDispersionFlow

/-- Reduced field $F(t, y) = b_{\mathrm{Strat}}(\Phi(w_t - w_0, y)) / J(w_t - w_0, y)$. -/
noncomputable def dossSussmannReducedField (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (w : ℝ≥0 → ℝ)
    (t : ℝ≥0) (y : ℝ) : ℝ := bStrat (Φ (w t - w 0) y) / J (w t - w 0) y

/-- Function-level definition of `dossSussmannReducedField`. -/
lemma dossSussmannReducedField_def (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (w : ℝ≥0 → ℝ) :
    dossSussmannReducedField Φ J bStrat w =
      fun t y ↦ bStrat (Φ (w t - w 0) y) / J (w t - w 0) y := rfl

/-- Pointwise evaluation formula for `dossSussmannReducedField`. -/
@[simp, grind =] lemma dossSussmannReducedField_apply (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) (y : ℝ) :
    dossSussmannReducedField Φ J bStrat w t y = bStrat (Φ (w t - w 0) y) / J (w t - w 0) y := rfl

/-- $Y$ solves the reduced integral equation started at $x_0$ along $w$. -/
def SolvesDossSussmannReduced (Φ J : ℝ → ℝ → ℝ) (bStrat : ℝ → ℝ) (x₀ : ℝ) (w Y : ℝ≥0 → ℝ) : Prop :=
  Continuous Y ∧ ∀ t : ℝ≥0, Y t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
    dossSussmannReducedField Φ J bStrat w s.toNNReal (Y s.toNNReal)

/-- Definitional characterization of `SolvesDossSussmannReduced`. -/
@[simp, grind =] lemma solvesDossSussmannReduced_iff {Φ J : ℝ → ℝ → ℝ} {bStrat : ℝ → ℝ} {x₀ : ℝ}
    {w Y : ℝ≥0 → ℝ} : SolvesDossSussmannReduced Φ J bStrat x₀ w Y ↔ Continuous Y ∧ ∀ t : ℝ≥0,
      Y t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        dossSussmannReducedField Φ J bStrat w s.toNNReal (Y s.toNNReal) := Iff.rfl

namespace SolvesDossSussmannReduced
variable {Φ J : ℝ → ℝ → ℝ} {bStrat : ℝ → ℝ} {x₀ : ℝ} {w Y : ℝ≥0 → ℝ}

/-- Continuity of any solution to the Doss–Sussmann reduced integral equation. -/
protected lemma continuous (hY : SolvesDossSussmannReduced Φ J bStrat x₀ w Y) : Continuous Y := hY.1

/-- Integral equation satisfied at each time $t \ge 0$ by a reduced Doss–Sussmann solution. -/
protected lemma eq_at (hY : SolvesDossSussmannReduced Φ J bStrat x₀ w Y) (t : ℝ≥0) : Y t = x₀ +
    ∫ s in (0 : ℝ)..(t : ℝ), dossSussmannReducedField Φ J bStrat w s.toNNReal (Y s.toNNReal) :=
  hY.2 t

/-- Initial condition $Y(0) = x_0$ of a reduced Doss–Sussmann solution. -/
protected lemma apply_zero (hY : SolvesDossSussmannReduced Φ J bStrat x₀ w Y) :
    Y 0 = x₀ := by simpa using hY.eq_at 0

end SolvesDossSussmannReduced

/-- Doss–Sussmann reconstructed trajectory $X_t = \Phi(w_t - w_0, Y_t)$ ($t \ge 0$). -/
def dossSussmannReconstruct (Φ : ℝ → ℝ → ℝ) (w Y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := Φ (w t - w 0) (Y t)

/-- Function-level definition of `dossSussmannReconstruct`. -/
lemma dossSussmannReconstruct_def (Φ : ℝ → ℝ → ℝ) (w Y : ℝ≥0 → ℝ) :
    dossSussmannReconstruct Φ w Y = fun t ↦ Φ (w t - w 0) (Y t) := rfl

/-- Pointwise evaluation formula for `dossSussmannReconstruct`. -/
@[simp, grind =] lemma dossSussmannReconstruct_apply (Φ : ℝ → ℝ → ℝ) (w Y : ℝ≥0 → ℝ) (t : ℝ≥0) :
    dossSussmannReconstruct Φ w Y t = Φ (w t - w 0) (Y t) := rfl

end Definitions

section FlowProperties

namespace IsGlobalDispersionFlow
variable {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}

/-- Left-inverse law $\Phi(-z, \Phi(z, y)) = y$. -/
theorem neg_apply_self (h : IsGlobalDispersionFlow σ Φ J) (z y : ℝ) : Φ (-z) (Φ z y) = y := by
  rw [← h.add_apply, neg_add_cancel, h.zero_apply]

/-- Right-inverse law $\Phi(z, \Phi(-z, x)) = x$. -/
theorem apply_neg_self (h : IsGlobalDispersionFlow σ Φ J) (z x : ℝ) : Φ z (Φ (-z) x) = x := by
  rw [← h.add_apply, add_neg_cancel, h.zero_apply]

/-- Every fixed-increment slice $y \mapsto \Phi(z, y)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_slice (h : IsGlobalDispersionFlow σ Φ J) (z : ℝ) : StrictMono (Φ z) :=
  strictMono_of_deriv_pos fun y ↦ by rw [(h.hasDerivAt_snd z y).deriv]; exact h.var_pos z y

/-- Every fixed-increment slice $y \mapsto \Phi(z, y)$ is a bijection of $\mathbb{R}$. -/
theorem bijective_slice (h : IsGlobalDispersionFlow σ Φ J) (z : ℝ) : Bijective (Φ z) :=
  ⟨fun _ _ hxy ↦ by simpa [h.neg_apply_self] using congrArg (Φ (-z)) hxy,
    fun x ↦ ⟨Φ (-z) x, h.apply_neg_self z x⟩⟩

/-- At $z = 0$, the spatial variational derivative satisfies $J(0, y) = 1$. -/
theorem var_zero (h : IsGlobalDispersionFlow σ Φ J) (y : ℝ) : J 0 y = 1 :=
  (h.hasDerivAt_snd 0 y).unique ((funext h.zero_apply : (fun v ↦ Φ 0 v) = id) ▸ hasDerivAt_id' y)

/-- Variational cocycle identity $J(z_1 + z_2, y) = J(z_1, \Phi(z_2, y))\,J(z_2, y)$. -/
theorem var_add (h : IsGlobalDispersionFlow σ Φ J) (z₁ z₂ y : ℝ) :
    J (z₁ + z₂) y = J z₁ (Φ z₂ y) * J z₂ y := (h.hasDerivAt_snd (z₁ + z₂) y).unique
  ((funext (h.add_apply z₁ z₂) : (fun v ↦ Φ (z₁ + z₂) v) = (Φ z₁) ∘ (Φ z₂)) ▸
    (h.hasDerivAt_snd z₁ (Φ z₂ y)).comp y (h.hasDerivAt_snd z₂ y))

/-- Variational inversion identity $J(-z, \Phi(z, y)) = (J(z, y))^{-1}$. -/
theorem var_neg_apply (h : IsGlobalDispersionFlow σ Φ J) (z y : ℝ) : J (-z) (Φ z y) = (J z y)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← h.var_add (-z) z y, neg_add_cancel, h.var_zero]

/-- Liouville's exponential variational identity for $\sigma \in C^1$. -/
theorem eq_exp_integral_deriv (h : IsGlobalDispersionFlow σ Φ J) (hσ : ContDiff ℝ 1 σ) {y : ℝ}
    (hJ_deriv : ∀ z, HasDerivAt (fun u ↦ J u y) (deriv σ (Φ z y) * J z y) z) (z : ℝ) :
    J z y = Real.exp (∫ u in (0 : ℝ)..z, deriv σ (Φ u y)) := by
  have hf : Continuous (fun u : ℝ ↦ deriv σ (Φ u y)) :=
    (hσ.continuous_deriv le_rfl).comp (h.continuous_comp₂ continuous_id continuous_const)
  let I : ℝ → ℝ := fun w ↦ ∫ u in (0 : ℝ)..w, deriv σ (Φ u y)
  have hQ : ∀ w : ℝ, HasDerivAt (fun w ↦ J w y * Real.exp (-I w)) 0 w := fun w ↦
    ((hJ_deriv w).mul (hf.integral_hasStrictDerivAt 0 w).hasDerivAt.neg.exp).congr_deriv (by ring)
  have hQz : J z y * Real.exp (-I z) = 1 := (is_const_of_deriv_eq_zero
    (fun w ↦ (hQ w).differentiableAt) (fun w ↦ (hQ w).deriv) z 0).trans (by simp [I, h.var_zero y])
  rw [show J z y = (J z y * Real.exp (-I z)) * Real.exp (I z) by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one], hQz, one_mul]

end IsGlobalDispersionFlow

/-- Slice order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ given by $y \mapsto \Phi(z, y)$. -/
noncomputable def dossSussmannFlowOrderIso {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (h : IsGlobalDispersionFlow σ Φ J) (z : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse (Φ z) (h.strictMono_slice z) (Φ (-z)) (h.apply_neg_self z)

/-- Forward evaluation of `dossSussmannFlowOrderIso` at $(z, y)$. -/
@[simp, grind =] lemma dossSussmannFlowOrderIso_apply {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (h : IsGlobalDispersionFlow σ Φ J) (z y : ℝ) : dossSussmannFlowOrderIso h z y = Φ z y := rfl

/-- Inverse evaluation of `dossSussmannFlowOrderIso` at $(z, x)$. -/
@[simp, grind =] lemma dossSussmannFlowOrderIso_symm_apply {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (h : IsGlobalDispersionFlow σ Φ J) (z x : ℝ) :
    (dossSussmannFlowOrderIso h z).symm x = Φ (-z) x := rfl

/-- At $z = 0$, `dossSussmannFlowOrderIso` is the identity order isomorphism `OrderIso.refl ℝ`. -/
@[simp] lemma dossSussmannFlowOrderIso_zero {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (h : IsGlobalDispersionFlow σ Φ J) : dossSussmannFlowOrderIso h 0 = OrderIso.refl ℝ := by
  ext y; simp [h.zero_apply]

/-- Additive flow composition law for `dossSussmannFlowOrderIso`. -/
theorem dossSussmannFlowOrderIso_add {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (h : IsGlobalDispersionFlow σ Φ J) (z₁ z₂ : ℝ) :
    dossSussmannFlowOrderIso h (z₁ + z₂) =
      (dossSussmannFlowOrderIso h z₂).trans (dossSussmannFlowOrderIso h z₁) := by
  ext y; simp [h.add_apply]

/-- Inversion law `(dossSussmannFlowOrderIso h (-z)) = (dossSussmannFlowOrderIso h z).symm`. -/
@[simp] theorem dossSussmannFlowOrderIso_neg {σ : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (h : IsGlobalDispersionFlow σ Φ J) (z : ℝ) :
    dossSussmannFlowOrderIso h (-z) = (dossSussmannFlowOrderIso h z).symm := by
  ext y; rfl

/-- Canonical affine translation dispersion flow $\Phi_{\mathrm{const}}(z, y) = y + \sigma_0 z$. -/
def constDispersionFlow (σ₀ z y : ℝ) : ℝ := y + σ₀ * z

/-- Function-level definition of `constDispersionFlow`. -/
lemma constDispersionFlow_def (σ₀ : ℝ) : constDispersionFlow σ₀ = fun z y ↦ y + σ₀ * z := rfl

/-- Pointwise evaluation formula for `constDispersionFlow`. -/
@[simp, grind =] lemma constDispersionFlow_apply (σ₀ z y : ℝ) :
    constDispersionFlow σ₀ z y = y + σ₀ * z := rfl

/-- Spatial variational derivative $J_{\mathrm{const}}(z, y) = 1$ of `constDispersionFlow`. -/
def constDispersionVar : ℝ → ℝ → ℝ := fun _ _ ↦ 1

/-- Function-level definition of `constDispersionVar`. -/
lemma constDispersionVar_def : constDispersionVar = fun _ _ ↦ 1 := rfl

/-- Pointwise evaluation formula for `constDispersionVar`. -/
@[simp, grind =] lemma constDispersionVar_apply (z y : ℝ) : constDispersionVar z y = 1 := rfl

/-- `constDispersionFlow` $\sigma_0$ is a global dispersion flow for $x \mapsto \sigma_0$. -/
theorem isGlobalDispersionFlow_constDispersionFlow (σ₀ : ℝ) :
    IsGlobalDispersionFlow (fun _ ↦ σ₀) (constDispersionFlow σ₀) constDispersionVar :=
  ⟨continuous_snd.add (continuous_const.mul continuous_fst), continuous_const, fun _ ↦ by simp,
    fun z y ↦ by simpa using ((hasDerivAt_id z).const_mul σ₀).const_add y, fun _ _ ↦ zero_lt_one,
    fun z y ↦ by simpa using (hasDerivAt_id y).add_const (σ₀ * z),
    fun _ _ _ ↦ by simp only [constDispersionFlow_apply]; ring⟩

/-- Negative witness for `IsGlobalDispersionFlow`: $J \equiv 0$ violates $J > 0$. -/
theorem not_isGlobalDispersionFlow_const_zero_var (σ₀ : ℝ) :
    ¬ IsGlobalDispersionFlow (fun _ ↦ σ₀) (constDispersionFlow σ₀) (fun _ _ ↦ 0) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.var_pos 0 0)

/-- Negative witness for `IsGlobalDispersionFlow`: $\Phi(z, y) = y + 1$ fails $\Phi(0, y) = y$. -/
theorem not_isGlobalDispersionFlow_bad_init :
    ¬ IsGlobalDispersionFlow 0 (fun _ y ↦ y + 1) constDispersionVar :=
  fun h ↦ by linarith [h.zero_apply 0]

/-- Canonical linear dispersion flow $\Phi_{\mathrm{lin}}(z, y) = y\,e^{\sigma_0 z}$. -/
noncomputable def linDispersionFlow (σ₀ z y : ℝ) : ℝ := y * Real.exp (σ₀ * z)

/-- Function-level definition of `linDispersionFlow`. -/
lemma linDispersionFlow_def (σ₀ : ℝ) : linDispersionFlow σ₀ = fun z y ↦ y * Real.exp (σ₀ * z) := rfl

/-- Pointwise evaluation formula for `linDispersionFlow`. -/
@[simp, grind =] lemma linDispersionFlow_apply (σ₀ z y : ℝ) :
    linDispersionFlow σ₀ z y = y * Real.exp (σ₀ * z) := rfl

/-- Spatial variational derivative $J_{\mathrm{lin}}(z, y) = e^{\sigma_0 z} > 0$. -/
noncomputable def linDispersionVar (σ₀ : ℝ) : ℝ → ℝ → ℝ := fun z _ ↦ Real.exp (σ₀ * z)

/-- Function-level definition of `linDispersionVar`. -/
lemma linDispersionVar_def (σ₀ : ℝ) : linDispersionVar σ₀ = fun z _ ↦ Real.exp (σ₀ * z) := rfl

/-- Pointwise evaluation formula for `linDispersionVar`. -/
@[simp, grind =] lemma linDispersionVar_apply (σ₀ z y : ℝ) :
    linDispersionVar σ₀ z y = Real.exp (σ₀ * z) := rfl

/-- `linDispersionFlow` $\sigma_0$ is a global dispersion flow for $\sigma(x) = \sigma_0 x$. -/
theorem isGlobalDispersionFlow_linDispersionFlow (σ₀ : ℝ) :
    IsGlobalDispersionFlow (fun x ↦ σ₀ * x) (linDispersionFlow σ₀) (linDispersionVar σ₀) := by
  have hc2 : Continuous (uncurry (linDispersionVar σ₀)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  refine ⟨continuous_snd.mul hc2, hc2, fun _ ↦ by simp, fun z y ↦ ?_, fun z _ ↦ Real.exp_pos _,
    fun z y ↦ by simpa using (hasDerivAt_id y).mul_const (Real.exp (σ₀ * z)),
    fun _ _ _ ↦ by simp only [linDispersionFlow_apply]; rw [mul_assoc, ← Real.exp_add]; ring_nf⟩
  exact (((by simpa using ((hasDerivAt_id z).const_mul σ₀).exp :
    HasDerivAt (fun u ↦ Real.exp (σ₀ * u)) (Real.exp (σ₀ * z) * σ₀) z)).const_mul y).congr_deriv
    (by simp only [linDispersionFlow_apply]; ring)

end FlowProperties

section SmoothChainRule
variable {σ bStrat : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}

/-- $X$ solves the controlled integral ODE driven by $w$ from $x_0$. -/
def SolvesControlledIntegralODE (bStrat σ : ℝ → ℝ) (x₀ : ℝ) (w : ℝ → ℝ) (X : ℝ≥0 → ℝ) : Prop :=
  Continuous X ∧ ∀ t : ℝ≥0, X t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
    (bStrat (X s.toNNReal) + σ (X s.toNNReal) * deriv w s)

/-- Definitional characterization of `SolvesControlledIntegralODE`. -/
@[simp, grind =] lemma solvesControlledIntegralODE_iff {x₀ : ℝ} {w : ℝ → ℝ} {X : ℝ≥0 → ℝ} :
    SolvesControlledIntegralODE bStrat σ x₀ w X ↔ Continuous X ∧ ∀ t : ℝ≥0, X t = x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), (bStrat (X s.toNNReal) + σ (X s.toNNReal) * deriv w s) := Iff.rfl

namespace SolvesControlledIntegralODE
variable {x₀ : ℝ} {w : ℝ → ℝ} {X : ℝ≥0 → ℝ}

/-- Continuity of any solution to the controlled integral ODE. -/
protected lemma continuous (hX : SolvesControlledIntegralODE bStrat σ x₀ w X) : Continuous X := hX.1

/-- Controlled integral equation satisfied at each time $t \ge 0$. -/
protected lemma eq_at (hX : SolvesControlledIntegralODE bStrat σ x₀ w X) (t : ℝ≥0) : X t = x₀ +
    ∫ s in (0 : ℝ)..(t : ℝ), (bStrat (X s.toNNReal) + σ (X s.toNNReal) * deriv w s) := hX.2 t

/-- Initial condition $X(0) = x_0$ of a controlled integral ODE solution. -/
protected lemma apply_zero (hX : SolvesControlledIntegralODE bStrat σ x₀ w X) :
    X 0 = x₀ := by simpa using hX.eq_at 0

end SolvesControlledIntegralODE

/-- Positive witness for `SolvesControlledIntegralODE`: $t \mapsto 2 e^t - 1$ for $w(s) = s$. -/
theorem solvesControlledIntegralODE_exp_witness :
    SolvesControlledIntegralODE id (fun _ ↦ 1) 1 id (fun t : ℝ≥0 ↦ 2 * Real.exp (t : ℝ) - 1) := by
  refine ⟨by fun_prop, fun t ↦ ?_⟩; have hc : (∫ s in (0 : ℝ)..(t : ℝ),
      (id (2 * Real.exp (s.toNNReal : ℝ) - 1) + 1 * deriv (id : ℝ → ℝ) s)) =
      ∫ s in (0 : ℝ)..(t : ℝ), 2 * Real.exp s := intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le t.coe_nonneg] at hs; simp [Real.coe_toNNReal s hs.1]
  rw [hc, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]; ring

/-- Negative witness for `SolvesControlledIntegralODE`: $X \equiv 1$ fails for $w(s) = s$. -/
theorem not_solvesControlledIntegralODE_const_witness :
    ¬ SolvesControlledIntegralODE id (fun _ ↦ 1) 1 id (fun _ : ℝ≥0 ↦ 1) :=
  fun h ↦ by have h1 := h.eq_at 1; simp at h1

private lemma hasDerivAt_dispersionFlow_comp (hflow : IsGlobalDispersionFlow σ Φ J)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) {u v : ℝ → ℝ} {s u' v' : ℝ} (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r ↦ Φ (u r) (v r)) (σ (Φ (u s) (v s)) * u' + J (u s) (v s) * v') s := by
  obtain ⟨L, hL⟩ := (hΦ.differentiable one_ne_zero).differentiableAt (x := (u s, v s))
  have hp1 : HasDerivAt ((uncurry Φ) ∘ fun x : ℝ ↦ (x, v s)) (L (1, 0)) (u s) :=
    hL.comp_hasDerivAt (u s) ((hasDerivAt_id (u s)).prodMk (hasDerivAt_const (u s) (v s)))
  have hp2 : HasDerivAt ((uncurry Φ) ∘ fun y : ℝ ↦ (u s, y)) (L (0, 1)) (v s) :=
    hL.comp_hasDerivAt (v s) ((hasDerivAt_const (v s) (u s)).prodMk (hasDerivAt_id (v s)))
  have hval : L (u', v') = σ (Φ (u s) (v s)) * u' + J (u s) (v s) * v' := by
    rw [show (u', v') = u' • ((1 : ℝ), (0 : ℝ)) + v' • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, hp1.unique (hflow.hasDerivAt_fst (u s) (v s)),
      hp2.unique (hflow.hasDerivAt_snd (u s) (v s)), smul_eq_mul, smul_eq_mul]; ring
  exact hval ▸ (hL.comp_hasDerivAt s (hu.prodMk hv) :
    HasDerivAt ((uncurry Φ) ∘ fun r ↦ (u r, v r)) (L (u', v')) s)

private lemma continuous_sigma_of_contDiff_flow (hflow : IsGlobalDispersionFlow σ Φ J)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) : Continuous σ := by
  have heq : σ = fun y : ℝ ↦ fderiv ℝ (uncurry Φ) ((0 : ℝ), y) (1, 0) := by
    ext y; have hf := ((hΦ.differentiable one_ne_zero).differentiableAt (x := (0, y))).hasFDerivAt
    have hp1 : HasDerivAt ((uncurry Φ) ∘ fun x : ℝ ↦ (x, y))
        (fderiv ℝ (uncurry Φ) ((0 : ℝ), y) (1, 0)) (0 : ℝ) :=
      hf.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
    have h0 := hflow.hasDerivAt_fst 0 y; rw [hflow.zero_apply y] at h0; exact (hp1.unique h0).symm
  exact heq ▸ (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hΦ.continuous_fderiv one_ne_zero)).comp (continuous_const.prodMk continuous_id))

private lemma dossSussmann_chain_integral (hflow : IsGlobalDispersionFlow σ Φ J)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) (hz0 : z 0 = 0)
    {U : ℝ≥0 → ℝ} (hUc : Continuous U) {x₀ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hU : ∀ t : ℝ≥0, U t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ), f s) (t : ℝ≥0) :
    Φ (z t) (U t) = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      (σ (Φ (z s) (U s.toNNReal)) * deriv z s + J (z s) (U s.toNNReal) * f s) := by
  have hσ := continuous_sigma_of_contDiff_flow hflow hΦ
  let UR : ℝ → ℝ := fun r ↦ x₀ + ∫ s in (0 : ℝ)..r, f s; let VR : ℝ → ℝ := fun r ↦ Φ (z r) (UR r)
  have hUR_eq : ∀ r : ℝ≥0, UR (r : ℝ) = U r := fun r ↦ (hU r).symm
  have hVR_d : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ), HasDerivAt VR
      (σ (Φ (z s) (U s.toNNReal)) * deriv z s + J (z s) (U s.toNNReal) * f s) s := by
    rw [uIcc_of_le t.coe_nonneg]; intro s hs; have hUR_d : HasDerivAt UR (f s) s := by
      simpa [UR] using ((hf.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add x₀
    have hc := hasDerivAt_dispersionFlow_comp hflow hΦ
      ((hz.differentiable one_ne_zero s).hasDerivAt) hUR_d; have hUs : UR s = U s.toNNReal := by
      have h := hUR_eq s.toNNReal; rwa [Real.coe_toNNReal s hs.1] at h
    rwa [hUs] at hc
  have hrhs := ((hσ.comp (hflow.continuous_comp₂ hz.continuous
    (hUc.comp continuous_real_toNNReal))).mul (hz.continuous_deriv le_rfl)).add
    ((hflow.continuous_var_comp₂ hz.continuous (hUc.comp continuous_real_toNNReal)).mul hf)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hVR_d (hrhs.intervalIntegrable 0 t)
  have hVR0 : VR 0 = x₀ := by simp [VR, UR, hz0, hflow.zero_apply]
  have hVRt : VR (t : ℝ) = Φ (z t) (U t) := by dsimp [VR]; rw [hUR_eq t]
  linarith

/-- Smooth chain-rule controlled-ODE correspondence for a $C^1$ dispersion flow and $C^1$ driver. -/
theorem solvesDossSussmannReduced_iff_solvesControlledIntegralODE
    (hflow : IsGlobalDispersionFlow σ Φ J) (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hb : Continuous bStrat)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x₀ : ℝ) (Y : ℝ≥0 → ℝ) :
    SolvesDossSussmannReduced Φ J bStrat x₀ (fun t : ℝ≥0 ↦ w t) Y ↔ SolvesControlledIntegralODE
      bStrat σ x₀ w (dossSussmannReconstruct Φ (fun t : ℝ≥0 ↦ w t) Y) := by
  let wNN : ℝ≥0 → ℝ := fun t ↦ w t; let X : ℝ≥0 → ℝ := dossSussmannReconstruct Φ wNN Y
  have hσ := continuous_sigma_of_contDiff_flow hflow hΦ
  have hz : ContDiff ℝ 1 (fun r ↦ w r - w 0) := hw.sub contDiff_const
  refine ⟨fun hY ↦ ?_, fun hX ↦ ?_⟩
  · have hws : Continuous (fun s : ℝ ↦ w (s.toNNReal : ℝ) - w 0) := (hw.continuous.comp
      (NNReal.continuous_coe.comp continuous_real_toNNReal)).sub continuous_const
    have hYr : Continuous (fun s : ℝ ↦ Y s.toNNReal) := hY.continuous.comp continuous_real_toNNReal
    have hg : Continuous (fun s : ℝ ↦ dossSussmannReducedField Φ J bStrat wNN s.toNNReal
        (Y s.toNNReal)) := (hb.comp (hflow.continuous_comp₂ hws hYr)).div
      (hflow.continuous_var_comp₂ hws hYr) fun _ ↦ hflow.var_ne_zero _ _
    refine ⟨hflow.continuous_comp₂ ((hw.continuous.comp NNReal.continuous_coe).sub continuous_const)
      hY.continuous, fun t ↦ (dossSussmann_chain_integral hflow hΦ hz (sub_self _) hY.continuous hg
        hY.eq_at t).trans (congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))⟩
    rw [uIcc_of_le t.coe_nonneg] at hs; have hs_coe := Real.coe_toNNReal s hs.1
    have hXs : Φ (w s - w 0) (Y s.toNNReal) = X s.toNNReal := by
      change _ = Φ (w (s.toNNReal : ℝ) - w 0) (Y s.toNNReal); rw [hs_coe]
    change σ (Φ (w s - w 0) (Y s.toNNReal)) * deriv (fun r ↦ w r - w 0) s +
        J (w s - w 0) (Y s.toNNReal) * (bStrat (Φ (w (s.toNNReal : ℝ) - w 0) (Y s.toNNReal)) /
          J (w (s.toNNReal : ℝ) - w 0) (Y s.toNNReal)) = _
    rw [hs_coe, mul_div_cancel₀ _ (hflow.var_ne_zero _ _), hXs,
      (((hw.differentiable one_ne_zero s).hasDerivAt).sub_const (w 0)).deriv]; ring
  · have hY_inv : ∀ t : ℝ≥0, Y t = Φ (-(w t - w 0)) (X t) := fun t ↦ by
      change Y t = Φ (-(w (t : ℝ) - w 0)) (Φ (w (t : ℝ) - w 0) (Y t)); rw [hflow.neg_apply_self]
    have hXr : Continuous (fun s : ℝ ↦ X s.toNNReal) := hX.continuous.comp continuous_real_toNNReal
    have hh : Continuous (fun s : ℝ ↦ bStrat (X s.toNNReal) + σ (X s.toNNReal) * deriv w s) :=
      (hb.comp hXr).add ((hσ.comp hXr).mul (hw.continuous_deriv le_rfl))
    refine ⟨(funext hY_inv) ▸ hflow.continuous_comp₂
      (((hw.continuous.comp NNReal.continuous_coe).sub continuous_const).neg) hX.continuous,
      fun t ↦ (hY_inv t).trans ((dossSussmann_chain_integral hflow hΦ hz.neg (by simp) hX.continuous
        hh hX.eq_at t).trans (congrArg (x₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)))⟩
    rw [uIcc_of_le t.coe_nonneg] at hs; have hs_coe := Real.coe_toNNReal s hs.1
    have hX_phi : X s.toNNReal = Φ (w s - w 0) (Y s.toNNReal) := by
      change Φ (w (s.toNNReal : ℝ) - w 0) (Y s.toNNReal) = _; rw [hs_coe]
    have hdz : deriv (fun r ↦ -(w r - w 0)) s = -deriv w s :=
      ((((hw.differentiable one_ne_zero s).hasDerivAt).sub_const (w 0)).neg).deriv
    let z₀ := w s - w 0; let y₀ := Y s.toNNReal; have hd : HasDerivAt (fun r : ℝ ↦ Φ (-r) (Φ r y₀))
        (σ (Φ (-z₀) (Φ z₀ y₀)) * (-1) + J (-z₀) (Φ z₀ y₀) * (σ (Φ z₀ y₀) * 1 + J z₀ y₀ * 0)) z₀ :=
      hasDerivAt_dispersionFlow_comp hflow hΦ (hasDerivAt_id z₀).neg
        (hasDerivAt_dispersionFlow_comp hflow hΦ (hasDerivAt_id z₀) (hasDerivAt_const z₀ y₀))
    have hc0 := hd.unique ((funext fun r ↦ hflow.neg_apply_self r y₀ :
      (fun r : ℝ ↦ Φ (-r) (Φ r y₀)) = fun _ ↦ y₀) ▸ hasDerivAt_const z₀ y₀)
    rw [hflow.neg_apply_self z₀ y₀] at hc0
    have hcancel : -σ y₀ + J (-z₀) (Φ z₀ y₀) * σ (Φ z₀ y₀) = 0 := by linarith
    change σ (Φ (-z₀) (X s.toNNReal)) * deriv (fun r ↦ -(w r - w 0)) s +
        J (-z₀) (X s.toNNReal) * (bStrat (X s.toNNReal) + σ (X s.toNNReal) * deriv w s) =
        bStrat (Φ (w (s.toNNReal : ℝ) - w 0) y₀) / J (w (s.toNNReal : ℝ) - w 0) y₀
    rw [hs_coe, hX_phi, hflow.neg_apply_self, hdz]
    linear_combination deriv w s * hcancel + bStrat (Φ z₀ y₀) * hflow.var_neg_apply z₀ y₀

end SmoothChainRule

end ProbabilityTheory

end
