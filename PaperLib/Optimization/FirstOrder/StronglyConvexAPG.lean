/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Strongly Convex Constant-Momentum Accelerated Proximal Gradient (APG)

Nesterov's constant-momentum APG method for minimizing `F(x) = G(x) + ψ(x)` on a real Hilbert
space `H`, where `G` is `μ`-strongly convex and `L`-smooth (`0 < μ ≤ L`) and `ψ : H → EReal` is
proper, lsc, and convex. A unified surrogate bracket `IsScApgSurrogate` covers both global
`HasLipschitzGrad` and domain-restricted objectives on nonempty complete convex `C ⊆ H` via
`scApgProjectedGrad` and `domainErealRegularizer`.

## Main declarations

* `TauCeti.scApgMomentum`, `TauCeti.scApgStep`, `TauCeti.scApgState`, `TauCeti.scApgX`,
  `TauCeti.scApgY`, `TauCeti.scApgPrevX`, `TauCeti.scApgAnchor`, `TauCeti.scApgLyapunov`,
  `TauCeti.scApgInitEnergy`, `TauCeti.scApgIterBound`, `TauCeti.scApgDiamIterBound`,
  `TauCeti.IsScApgSurrogate`, `TauCeti.domainErealRegularizer`, `TauCeti.scApgProjectedGrad`.
* `TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn`, `TauCeti.scApgLyapunov_succ_le`,
  `TauCeti.scApg_subdifferential_residual_sq_le`,
  `TauCeti.exists_subdifferential_residual_le_of_surrogate`,
  `TauCeti.exists_subdifferential_residual_le_of_hasLipschitzGrad`,
  `TauCeti.exists_subdifferential_residual_le_on_domain`,
  `TauCeti.exists_subdifferential_residual_le_on_domain_diam`,
  `TauCeti.exists_nontrivial_scApg_witness`.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Momentum parameter, warm-started APG recursion, and Lyapunov definitions -/

section MomentumAndRecursion
/-- Constant Nesterov momentum `(√L - √μ) / (√L + √μ)` for `μ`-strongly convex `L`-smooth APG. -/
def scApgMomentum (L μ : ℝ) : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)

/-- Defining formula for `TauCeti.scApgMomentum`. -/
theorem scApgMomentum_def (L μ : ℝ) :
    scApgMomentum L μ = (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ) := rfl

@[simp, grind =] theorem scApgMomentum_self (L : ℝ) : scApgMomentum L L = 0 := by
  simp [scApgMomentum_def]

/-- Ratio form `scApgMomentum L μ = (1 - √(μ / L)) / (1 + √(μ / L))` (`0 ≤ μ`, `0 < L`). -/
theorem scApgMomentum_eq_div_sqrt_div {L μ : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    scApgMomentum L μ = (1 - Real.sqrt (μ / L)) / (1 + Real.sqrt (μ / L)) := by
  have : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  rw [scApgMomentum_def, Real.sqrt_div hμ]; field_simp

/-- Nonnegativity `0 ≤ scApgMomentum L μ` for `0 < μ ≤ L`. -/
theorem scApgMomentum_nonneg {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) : 0 ≤ scApgMomentum L μ :=
  div_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hμL)) (by positivity)

/-- Strict upper bound `scApgMomentum L μ < 1` for `0 < μ`. -/
theorem scApgMomentum_lt_one {L μ : ℝ} (hμ : 0 < μ) : scApgMomentum L μ < 1 := by
  rw [scApgMomentum_def, div_lt_one (by positivity : 0 < Real.sqrt L + Real.sqrt μ)]
  linarith [Real.sqrt_pos.2 hμ]

/-- Strict positivity `0 < scApgMomentum L μ` whenever `0 ≤ μ < L`. -/
theorem scApgMomentum_pos_of_lt {L μ : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) : 0 < scApgMomentum L μ :=
  div_pos (sub_pos.2 (Real.sqrt_lt_sqrt hμ hμL))
    (by linarith [Real.sqrt_lt_sqrt hμ hμL, Real.sqrt_nonneg μ])

/-- Exact formula `1 - scApgMomentum L μ = 2 * √μ / (√L + √μ)` for `0 < L`. -/
theorem one_sub_scApgMomentum {L μ : ℝ} (hL : 0 < L) :
    1 - scApgMomentum L μ = 2 * Real.sqrt μ / (Real.sqrt L + Real.sqrt μ) := by
  have : Real.sqrt L + Real.sqrt μ ≠ 0 := by linarith [Real.sqrt_pos.2 hL, Real.sqrt_nonneg μ]
  rw [scApgMomentum_def]; field_simp; ring

/-- Exact formula `1 + scApgMomentum L μ = 2 * √L / (√L + √μ)` for `0 < L`. -/
theorem one_add_scApgMomentum {L μ : ℝ} (hL : 0 < L) :
    1 + scApgMomentum L μ = 2 * Real.sqrt L / (Real.sqrt L + Real.sqrt μ) := by
  have : Real.sqrt L + Real.sqrt μ ≠ 0 := by linarith [Real.sqrt_pos.2 hL, Real.sqrt_nonneg μ]
  rw [scApgMomentum_def]; field_simp; ring

/-- Contraction bound `scApgMomentum L μ ≤ √(1 - √(μ / L))` for `0 < μ ≤ L`. -/
theorem scApgMomentum_le_sqrt_one_sub {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    scApgMomentum L μ ≤ Real.sqrt (1 - Real.sqrt (μ / L)) := by
  have hL : 0 < L := hμ.trans_le hμL; rw [scApgMomentum_eq_div_sqrt_div hμ.le hL]
  set q := Real.sqrt (μ / L); have hq : 0 < q := Real.sqrt_pos.2 (div_pos hμ hL)
  have hr : 0 ≤ 1 - q := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  exact (div_le_self hr (by linarith)).trans (Real.le_sqrt_of_sq_le (by nlinarith))

/-- Explicit iteration bound `⌈√(L / μ) * log(64 * L ^ 2 * M₀ / (ε ^ 2 * μ)) + 1⌉₊`. -/
def scApgIterBound (L μ M₀ ε : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (L / μ) * Real.log (64 * L ^ 2 * M₀ / (ε ^ 2 * μ)) + 1)

/-- Defining formula for `TauCeti.scApgIterBound`. -/
theorem scApgIterBound_def (L μ M₀ ε : ℝ) : scApgIterBound L μ M₀ ε =
    Nat.ceil (Real.sqrt (L / μ) * Real.log (64 * L ^ 2 * M₀ / (ε ^ 2 * μ)) + 1) := rfl

/-- Diameter-based iteration bound `⌈√(L / μ) * log(128 * L ^ 3 * D ^ 2 / (ε ^ 2 * μ)) + 1⌉₊`. -/
def scApgDiamIterBound (L μ D ε : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (L / μ) * Real.log (128 * L ^ 3 * D ^ 2 / (ε ^ 2 * μ)) + 1)

/-- Defining formula for `TauCeti.scApgDiamIterBound`. -/
theorem scApgDiamIterBound_def (L μ D ε : ℝ) : scApgDiamIterBound L μ D ε =
    Nat.ceil (Real.sqrt (L / μ) * Real.log (128 * L ^ 3 * D ^ 2 / (ε ^ 2 * μ)) + 1) := rfl

private lemma mul_pow_one_sub_sqrt_le_sq {L μ M ε : ℝ} {t : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hε : 0 < ε) (hM : 0 ≤ M) (ht : scApgIterBound L μ M ε ≤ t + 1) :
    64 * L ^ 2 * M / μ * (1 - Real.sqrt (μ / L)) ^ t ≤ ε ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL; set q := Real.sqrt (μ / L)
  have hq : 0 < q := Real.sqrt_pos.2 (div_pos hμ hL)
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  set R := 64 * L ^ 2 * M / (ε ^ 2 * μ)
  by_cases hR : R ≤ 1
  · have : 64 * L ^ 2 * M / μ ≤ ε ^ 2 := by
      rw [div_le_iff₀ hμ]; linarith [(div_le_one (by positivity : 0 < ε ^ 2 * μ)).1 hR]
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := t) h1q (by linarith))
      (by positivity : 0 ≤ 64 * L ^ 2 * M / μ)]
  · push Not at hR; have hR_pos : 0 < R := zero_lt_one.trans hR
    have ht_r : Real.sqrt (L / μ) * Real.log R ≤ (t : ℝ) := by
      have h2 : ((scApgIterBound L μ M ε : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast ht
      rw [scApgIterBound_def] at h2; linarith [Nat.le_ceil (Real.sqrt (L / μ) * Real.log R + 1)]
    have hm := mul_le_mul_of_nonneg_left ht_r hq.le
    rw [← mul_assoc, show q * Real.sqrt (L / μ) = 1 by
      rw [← Real.sqrt_mul (div_nonneg hμ.le hL.le), show μ / L * (L / μ) = 1 by field_simp,
        Real.sqrt_one], one_mul] at hm
    have h2 := pow_le_pow_left₀ h1q
      (by linarith [Real.add_one_le_exp (-q)] : 1 - q ≤ Real.exp (-q)) t
    rw [← Real.exp_natCast_mul] at h2
    have hpow : (1 - q) ^ t ≤ R⁻¹ := (h2.trans (Real.exp_le_exp.2 (by
      linarith : (t : ℝ) * -q ≤ -Real.log R))).trans_eq (by rw [Real.exp_neg, Real.exp_log hR_pos])
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
    have : M ≠ 0 := fun h0 ↦ by simp [R, h0] at hR_pos
    dsimp only [R]; field_simp

section InitEnergyDef
variable {H : Type*} [NormedAddCommGroup H]
/-- Initial energy `M₀ = L * ‖xNeg1 - xStar‖ ^ 2 + μ * ‖xStar - x0‖ ^ 2`. -/
def scApgInitEnergy (L μ : ℝ) (xNeg1 x0 xStar : H) : ℝ :=
  L * ‖xNeg1 - xStar‖ ^ 2 + μ * ‖xStar - x0‖ ^ 2

/-- Defining formula for `TauCeti.scApgInitEnergy`. -/
theorem scApgInitEnergy_def (L μ : ℝ) (xNeg1 x0 xStar : H) :
    scApgInitEnergy L μ xNeg1 x0 xStar = L * ‖xNeg1 - xStar‖ ^ 2 + μ * ‖xStar - x0‖ ^ 2 := rfl

/-- Nonnegativity of `scApgInitEnergy` whenever `0 ≤ L` and `0 ≤ μ`. -/
theorem scApgInitEnergy_nonneg {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (xNeg1 x0 xStar : H) :
    0 ≤ scApgInitEnergy L μ xNeg1 x0 xStar := by rw [scApgInitEnergy_def]; positivity
end InitEnergyDef

section NormedDefs
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- Single step of constant-momentum strongly convex APG from `(x_t, y_t)`. -/
def scApgStep (g : H → H) (ψ : H → EReal) (L μ : ℝ) (p : H × H) : H × H :=
  let xNext := proxGradStep g ψ (Real.toNNReal L⁻¹) p.2
  (xNext, xNext + scApgMomentum L μ • (xNext - p.1))

/-- Defining formula for `TauCeti.scApgStep`. -/
theorem scApgStep_def (g : H → H) (ψ : H → EReal) (L μ : ℝ) (p : H × H) :
    scApgStep g ψ L μ p = (proxGradStep g ψ (Real.toNNReal L⁻¹) p.2,
      proxGradStep g ψ (Real.toNNReal L⁻¹) p.2 +
        scApgMomentum L μ • (proxGradStep g ψ (Real.toNNReal L⁻¹) p.2 - p.1)) := rfl

/-- Warm-started APG state `(x_t, y_t)` initialized by `x_0 = y_0 = proxGradStep ... xNeg1`. -/
def scApgState (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) : ℕ → H × H
  | 0 => let x0 := proxGradStep g ψ (Real.toNNReal L⁻¹) xNeg1; (x0, x0)
  | t + 1 => scApgStep g ψ L μ (scApgState g ψ L μ xNeg1 t)

@[simp, grind =] theorem scApgState_zero (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) :
    scApgState g ψ L μ xNeg1 0 = (proxGradStep g ψ (Real.toNNReal L⁻¹) xNeg1,
      proxGradStep g ψ (Real.toNNReal L⁻¹) xNeg1) := rfl

@[simp, grind =] theorem scApgState_succ (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgState g ψ L μ xNeg1 (t + 1) = scApgStep g ψ L μ (scApgState g ψ L μ xNeg1 t) := rfl

/-- Recursive characterization of `TauCeti.scApgState`. -/
theorem scApgState_def (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgState g ψ L μ xNeg1 t = Nat.casesOn t
      (proxGradStep g ψ (Real.toNNReal L⁻¹) xNeg1, proxGradStep g ψ (Real.toNNReal L⁻¹) xNeg1)
      (fun m ↦ scApgStep g ψ L μ (scApgState g ψ L μ xNeg1 m)) := by cases t <;> rfl

/-- Primal iterate sequence `x_t` of warm-started constant-momentum APG. -/
def scApgX (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) : H :=
  (scApgState g ψ L μ xNeg1 t).1

/-- Defining formula for `TauCeti.scApgX`. -/
theorem scApgX_def (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgX g ψ L μ xNeg1 t = (scApgState g ψ L μ xNeg1 t).1 := rfl

/-- Extrapolated sequence `y_t` of warm-started constant-momentum APG. -/
def scApgY (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) : H :=
  (scApgState g ψ L μ xNeg1 t).2

/-- Defining formula for `TauCeti.scApgY`. -/
theorem scApgY_def (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgY g ψ L μ xNeg1 t = (scApgState g ψ L μ xNeg1 t).2 := rfl

@[simp, grind =] theorem scApgX_zero (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) :
    scApgX g ψ L μ xNeg1 0 = proxGradStep g ψ (Real.toNNReal L⁻¹) xNeg1 := rfl

@[simp, grind =] theorem scApgY_zero (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) :
    scApgY g ψ L μ xNeg1 0 = scApgX g ψ L μ xNeg1 0 := rfl

@[simp, grind =] theorem scApgX_succ (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgX g ψ L μ xNeg1 (t + 1) = proxGradStep g ψ (Real.toNNReal L⁻¹) (scApgY g ψ L μ xNeg1 t) :=
  rfl

@[simp, grind =] theorem scApgY_succ (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgY g ψ L μ xNeg1 (t + 1) = scApgX g ψ L μ xNeg1 (t + 1) +
      scApgMomentum L μ • (scApgX g ψ L μ xNeg1 (t + 1) - scApgX g ψ L μ xNeg1 t) := rfl

/-- Lagged primal sequence (`0 ↦ x_0`, `t + 1 ↦ x_t`) indexing the APG anchor uniformly. -/
def scApgPrevX (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) : ℕ → H
  | 0 => scApgX g ψ L μ xNeg1 0
  | t + 1 => scApgX g ψ L μ xNeg1 t

@[simp, grind =] theorem scApgPrevX_zero (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) :
    scApgPrevX g ψ L μ xNeg1 0 = scApgX g ψ L μ xNeg1 0 := rfl

@[simp, grind =] theorem scApgPrevX_succ (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgPrevX g ψ L μ xNeg1 (t + 1) = scApgX g ψ L μ xNeg1 t := rfl

/-- Recursive characterization of `TauCeti.scApgPrevX`. -/
theorem scApgPrevX_def (g : H → H) (ψ : H → EReal) (L μ : ℝ) (xNeg1 : H) (t : ℕ) :
    scApgPrevX g ψ L μ xNeg1 t =
      Nat.casesOn t (scApgX g ψ L μ xNeg1 0) (fun m ↦ scApgX g ψ L μ xNeg1 m) := by cases t <;> rfl

/-- Nesterov estimate-sequence anchor `xCurr + ((1 - √(μ / L)) / √(μ / L)) • (xCurr - xPrev)`. -/
def scApgAnchor (L μ : ℝ) (xPrev xCurr : H) : H :=
  xCurr + ((1 - Real.sqrt (μ / L)) / Real.sqrt (μ / L)) • (xCurr - xPrev)

/-- Defining formula for `TauCeti.scApgAnchor`. -/
theorem scApgAnchor_def (L μ : ℝ) (xPrev xCurr : H) : scApgAnchor L μ xPrev xCurr =
    xCurr + ((1 - Real.sqrt (μ / L)) / Real.sqrt (μ / L)) • (xCurr - xPrev) := rfl

@[simp, grind =] theorem scApgAnchor_self (L μ : ℝ) (x : H) : scApgAnchor L μ x x = x := by
  simp [scApgAnchor_def]

/-- Nesterov–Li–Xu Lyapunov energy `(F xCurr - F xStar) + (μ / 2) * ‖anchor - xStar‖ ^ 2`. -/
def scApgLyapunov (G : H → ℝ) (ψ : H → EReal) (L μ : ℝ) (xStar xPrev xCurr : H) : ℝ :=
  (compositeObj G ψ xCurr - compositeObj G ψ xStar) +
    μ / 2 * ‖scApgAnchor L μ xPrev xCurr - xStar‖ ^ 2

/-- Defining formula for `TauCeti.scApgLyapunov`. -/
theorem scApgLyapunov_def (G : H → ℝ) (ψ : H → EReal) (L μ : ℝ) (xStar xPrev xCurr : H) :
    scApgLyapunov G ψ L μ xStar xPrev xCurr = (compositeObj G ψ xCurr - compositeObj G ψ xStar) +
      μ / 2 * ‖scApgAnchor L μ xPrev xCurr - xStar‖ ^ 2 := rfl

/-- At `xPrev = xCurr`, `scApgLyapunov` reduces to `(F x - F xStar) + (μ / 2) * ‖x - xStar‖ ^ 2`. -/
theorem scApgLyapunov_self (G : H → ℝ) (ψ : H → EReal) (L μ : ℝ) (xStar x : H) :
    scApgLyapunov G ψ L μ xStar x x =
      (compositeObj G ψ x - compositeObj G ψ xStar) + μ / 2 * ‖x - xStar‖ ^ 2 := by
  rw [scApgLyapunov_def, scApgAnchor_self]

private lemma scApgY_anchor_relation (gTil : H → H) (ψ : H → EReal) {L μ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (xNeg1 : H) (t : ℕ) :
    (1 + Real.sqrt (μ / L)) • scApgY gTil ψ L μ xNeg1 t = scApgX gTil ψ L μ xNeg1 t +
      Real.sqrt (μ / L) • scApgAnchor L μ (scApgPrevX gTil ψ L μ xNeg1 t)
        (scApgX gTil ψ L μ xNeg1 t) := by
  cases t with
  | zero => simp only [scApgY_zero, scApgPrevX_zero, scApgAnchor_self]; module
  | succ m =>
    rw [scApgY_succ, scApgPrevX_succ, scApgAnchor_def, scApgMomentum_eq_div_sqrt_div hμ.le hL,
      smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (by positivity),
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (div_pos hμ hL)).ne']; module
end NormedDefs
end MomentumAndRecursion

/-! ### Surrogate bracket, quadratic growth, and Hilbert minimizer existence -/

section MinimizerExistence
private lemma lowerSemicontinuous_erealCompositeObj_of_closed {H : Type*} [TopologicalSpace H]
    {C : Set H} {f : H → ℝ} {ψ : H → EReal} (hclosed : IsClosed C) (hdom : {x | ψ x ≠ ⊤} ⊆ C)
    (hbot : ∀ x, ψ x ≠ ⊥) (hlscψ : LowerSemicontinuous ψ) (hlscf : LowerSemicontinuousOn f C) :
    LowerSemicontinuous (erealCompositeObj f ψ) := by
  intro x r hr
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.2 (erealCompositeObj_ne_bot hbot y)
  rcases eq_or_ne r ⊤ with rfl | hr_top; · exact absurd hr not_top_lt
  set a : ℝ := r.toReal; rw [← EReal.coe_toReal hr_top hr_bot] at hr ⊢
  by_cases hxC : x ∈ C
  · have hstep (c : ℝ) (hc : c < f x) (hψc : ((a - c : ℝ) : EReal) < ψ x) :
        ∀ᶠ y in 𝓝 x, (a : EReal) < erealCompositeObj f ψ y := by
      filter_upwards [eventually_nhdsWithin_iff.1 (hlscf x hxC c hc), hlscψ x _ hψc] with y hyf hyψ
      rcases eq_or_ne (ψ y) ⊤ with hyt | hyt
      · rw [erealCompositeObj_def, hyt, EReal.coe_add_top]; exact EReal.coe_lt_top a
      · rw [erealCompositeObj_def, show (a : EReal) = (c : EReal) + ((a - c : ℝ) : EReal) by
          rw [← EReal.coe_add]; congr 1; ring]
        exact EReal.add_lt_add_of_lt_of_le (EReal.coe_lt_coe_iff.2 (hyf (hdom hyt))) hyψ.le
          (EReal.coe_ne_bot _) hyt
    rcases eq_or_ne (ψ x) ⊤ with hxtop | hxtop
    · exact hstep (f x - 1) (by linarith) (hxtop ▸ EReal.coe_lt_top _)
    · set b := (ψ x).toReal; have hxb : (b : EReal) = ψ x := EReal.coe_toReal hxtop (hbot x)
      rw [erealCompositeObj_def, ← hxb, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hr
      exact hstep (f x - (f x + b - a) / 2) (by linarith)
        (by rw [← hxb, EReal.coe_lt_coe_iff]; linarith)
  · filter_upwards [hclosed.isOpen_compl.mem_nhds hxC] with y hyC
    rw [erealCompositeObj_def, by_contra fun h ↦ hyC (hdom h), EReal.coe_add_top]
    exact EReal.coe_lt_top a
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Quadratic surrogate bracket for `G` on `dom(ψ)`: `(GTil y, gTil y)` gives both a
`μ`-strongly convex lower model and an `L`-smooth upper model at every `u` with `ψ u ≠ ⊤`. -/
def IsScApgSurrogate (G GTil : H → ℝ) (gTil : H → H) (ψ : H → EReal) (L μ : ℝ) : Prop :=
  (∀ y u : H, ψ u ≠ ⊤ → GTil y + ⟪gTil y, u - y⟫ + μ / 2 * ‖u - y‖ ^ 2 ≤ G u) ∧
    (∀ y u : H, ψ u ≠ ⊤ → G u ≤ GTil y + ⟪gTil y, u - y⟫ + L / 2 * ‖u - y‖ ^ 2)

/-- Defining condition for `TauCeti.IsScApgSurrogate`. -/
theorem isScApgSurrogate_def (G GTil : H → ℝ) (gTil : H → H) (ψ : H → EReal) (L μ : ℝ) :
    IsScApgSurrogate G GTil gTil ψ L μ =
      ((∀ y u : H, ψ u ≠ ⊤ → GTil y + ⟪gTil y, u - y⟫ + μ / 2 * ‖u - y‖ ^ 2 ≤ G u) ∧
        (∀ y u : H, ψ u ≠ ⊤ → G u ≤ GTil y + ⟪gTil y, u - y⟫ + L / 2 * ‖u - y‖ ^ 2)) := rfl

@[simp, grind =] theorem isScApgSurrogate_iff {G GTil : H → ℝ} {gTil : H → H} {ψ : H → EReal}
    {L μ : ℝ} : IsScApgSurrogate G GTil gTil ψ L μ ↔
      (∀ y u : H, ψ u ≠ ⊤ → GTil y + ⟪gTil y, u - y⟫ + μ / 2 * ‖u - y‖ ^ 2 ≤ G u) ∧
        (∀ y u : H, ψ u ≠ ⊤ → G u ≤ GTil y + ⟪gTil y, u - y⟫ + L / 2 * ‖u - y‖ ^ 2) := Iff.rfl

private lemma norm_affine_sq_eq (a b : ℝ) (hab : a + b = 1) (x y : H) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  nlinarith [norm_sub_sq_real x y, show a ^ 2 = a - a * b by rw [show b = 1 - a by linarith]; ring,
    show b ^ 2 = b - a * b by rw [show a = 1 - b by linarith]; ring]

private lemma strongConvexOn_compositeObj_of_surrogate {G GTil : H → ℝ} {gTil : H → H}
    {ψ : H → EReal} {L μ : ℝ} (hψ : IsProper ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hsurr : IsScApgSurrogate G GTil gTil ψ L μ) :
    StrongConvexOn {x | ψ x ≠ ⊤} μ (compositeObj G ψ) := by
  refine ⟨convex_setOf_ne_top hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set w := a • x + b • y; have hw := (convex_setOf_ne_top hconv) hx hy ha hb hab
  have hGw_eq : GTil w = G w := by
    have h1 := hsurr.1 w w hw; have h2 := hsurr.2 w w hw; simp at h1 h2; linarith
  have hxw : x - w = b • (x - y) := by dsimp only [w]; rw [show a = 1 - b by linarith]; module
  have hyw : y - w = (-a) • (x - y) := by dsimp only [w]; rw [show b = 1 - a by linarith]; module
  have hinner : a * ⟪gTil w, x - w⟫ + b * ⟪gTil w, y - w⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - w) + b • (y - w) = 0 by rw [hxw, hyw]; module, inner_zero_right]
  have hnorm : a * (μ / 2 * ‖x - w‖ ^ 2) + b * (μ / 2 * ‖y - w‖ ^ 2) =
      a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    rw [hxw, hyw, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg ha, mul_pow, mul_pow, show a * (μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
        b * (μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) = a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) by ring,
      hab, mul_one]
  have hψc := (convexOn_toReal hconv hψ.ne_bot).2 hx hy ha hb hab
  simp only [compositeObj_def, smul_eq_mul] at hψc ⊢
  linarith [mul_le_mul_of_nonneg_left (hGw_eq ▸ hsurr.1 w x hx) ha,
    mul_le_mul_of_nonneg_left (hGw_eq ▸ hsurr.1 w y hy) hb,
    show a * G w + b * G w = G w by rw [← add_mul, hab, one_mul]]

/-- **Hilbert-space composite minimizer existence and uniqueness** for `μ`-strongly convex lower
semicontinuous `G` on closed `C ⊇ dom(ψ)` and proper lower semicontinuous convex `ψ`. -/
theorem existsUnique_isMinOn_compositeObj_of_strongConvexOn [CompleteSpace H] {C : Set H}
    {G : H → ℝ} {ψ : H → EReal} {μ : ℝ} (hclosed : IsClosed C) (hdom : {x | ψ x ≠ ⊤} ⊆ C)
    (hψ : IsProper ψ) (hlscψ : LowerSemicontinuous ψ) (hconvψ : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hμ : 0 < μ) (hG_sc : StrongConvexOn C μ G) (hG_lsc : LowerSemicontinuousOn G C) :
    ∃! xStar : H, ψ xStar ≠ ⊤ ∧ IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar := by
  let f : H → ℝ := fun x ↦ G x - μ / 2 * ‖x‖ ^ 2; let φ : H → EReal := erealCompositeObj f ψ
  let τ : ℝ≥0 := Real.toNNReal μ⁻¹; have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hμ)
  have hφ_prop : IsProper φ := isProper_iff.2 ⟨erealCompositeObj_ne_bot hψ.ne_bot,
    hψ.exists_ne_top.elim fun x₀ hx₀ ↦ ⟨x₀, by rwa [ne_eq, erealCompositeObj_eq_top_iff]⟩⟩
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
    classical
    rw [show φ = fun x ↦ if x ∈ {z | ψ z ≠ ⊤} then (compositeObj f ψ x : EReal) else ⊤ by
      ext x; by_cases hx : ψ x ≠ ⊤
      · simp [φ, hx, erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx]
      · simp [φ, not_not.1 hx, erealCompositeObj_def]]
    refine convexOn_iff_convex_epigraph_ite.1 ((ConvexOn.subset ⟨hG_sc.1, fun x hx y hy a b ha hb
      hab ↦ by
        have hsc := hG_sc.2 hx hy ha hb hab; simp only [smul_eq_mul] at hsc ⊢
        dsimp only [f]; nlinarith [norm_affine_sq_eq a b hab x y]⟩ hdom
      (convex_setOf_ne_top hconvψ)).add (convexOn_toReal hconvψ hψ.ne_bot))
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_erealCompositeObj_of_closed hclosed
    hdom hψ.ne_bot hlscψ (hG_lsc.add
      ((continuous_const.mul (continuous_norm.pow 2)).neg.continuousOn.lowerSemicontinuousOn))
  have hpen_eq (y : H) : φ y + ((edist (0 : H) y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      erealCompositeObj G ψ y := by
    dsimp only [φ]; rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left,
      Real.coe_toNNReal _ (inv_nonneg.2 hμ.le), erealCompositeObj_def, erealCompositeObj_def]
    rcases eq_or_ne (ψ y) ⊤ with hyt | hyt
    · rw [hyt, EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top]
    · rw [← EReal.coe_toReal hyt (hψ.ne_bot y), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]; dsimp only [f]; field_simp; ring
  have hmem_iff (y : H) : y ∈ moreauYosidaResolvent φ τ 0 ↔
      ψ y ≠ ⊤ ∧ IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} y := by
    rw [mem_moreauYosidaResolvent_iff]
    simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and, hpen_eq]
    refine ⟨fun hle ↦ ?_, fun ⟨hy_t, hmin⟩ z ↦ ?_⟩
    · have hy_t : ψ y ≠ ⊤ := fun htop ↦ hψ.exists_ne_top.elim fun z₀ hz₀ ↦ hz₀ (by
        have h0 := hle z₀; rwa [erealCompositeObj_def, htop, EReal.coe_add_top, top_le_iff,
          erealCompositeObj_eq_top_iff] at h0)
      exact ⟨hy_t, isMinOn_iff.2 fun z hz ↦ by
        simpa only [erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot y) hy_t,
          erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z) hz, EReal.coe_le_coe_iff] using hle z⟩
    · rcases eq_or_ne (ψ z) ⊤ with hzt | hzt
      · rw [erealCompositeObj_eq_top_iff.2 hzt]; exact le_top
      · simpa only [erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot y) hy_t,
          erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot z) hzt, EReal.coe_le_coe_iff] using
            isMinOn_iff.1 hmin z hzt
  obtain ⟨xS, hxS, hu⟩ := existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ 0
  exact ⟨xS, (hmem_iff xS).1 hxS, fun y hy ↦ hu y ((hmem_iff y).2 hy)⟩
end MinimizerExistence

/-! ### Unified surrogate Lyapunov contraction and subdifferential residual decay -/

section SurrogateEngine
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma proxGradStep_subdiff_ineq (g : H → H) {ψ : H → EReal} {L : ℝ} (hψ : IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L)
    (y : H) {z : H} (hz : ψ z ≠ ⊤) :
    (ψ (proxGradStep g ψ (Real.toNNReal L⁻¹) y)).toReal + (L * ⟪y - proxGradStep g ψ
      (Real.toNNReal L⁻¹) y, z - proxGradStep g ψ (Real.toNNReal L⁻¹) y⟫ -
      ⟪g y, z - proxGradStep g ψ (Real.toNNReal L⁻¹) y⟫) ≤ (ψ z).toReal := by
  have hγ : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (gradMapping_sub_mem_subdifferential g hψ hlsc hconv hγ y) hz
  rwa [innerₗ_apply_apply, gradMapping_of_pos g ψ hγ y, Real.coe_toNNReal _ (inv_nonneg.2 hL.le),
    inv_inv, inner_sub_right, real_inner_smul_right, real_inner_comm (y - _) (z - _),
    real_inner_comm (g y) (z - _)] at hsub

/-- Every primal iterate `scApgX g ψ L μ xNeg1 t` (`t : ℕ`) lies in `{x | ψ x ≠ ⊤}` (`0 < L`). -/
theorem scApgX_mem_dom (g : H → H) {ψ : H → EReal} {L : ℝ} (μ : ℝ) (hψ : IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L)
    (xNeg1 : H) (t : ℕ) : ψ (scApgX g ψ L μ xNeg1 t) ≠ ⊤ := by
  cases t <;> exact apply_proxGradStep_ne_top g hψ hlsc hconv (Real.toNNReal_pos.2 (inv_pos.2 hL)) _

/-- Quadratic model argmin characterization at every APG step `t + 1`. -/
theorem scApgX_argmin_le (g : H → H) {ψ : H → EReal} {L μ : ℝ} (hψ : IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L)
    (xNeg1 : H) (t : ℕ) {y : H} (hy : ψ y ≠ ⊤) :
    ⟪g (scApgY g ψ L μ xNeg1 t), scApgX g ψ L μ xNeg1 (t + 1) - scApgY g ψ L μ xNeg1 t⟫ +
        L / 2 * ‖scApgX g ψ L μ xNeg1 (t + 1) - scApgY g ψ L μ xNeg1 t‖ ^ 2 +
        (ψ (scApgX g ψ L μ xNeg1 (t + 1))).toReal ≤
      ⟪g (scApgY g ψ L μ xNeg1 t), y - scApgY g ψ L μ xNeg1 t⟫ +
        L / 2 * ‖y - scApgY g ψ L μ xNeg1 t‖ ^ 2 + (ψ y).toReal := by
  set yt := scApgY g ψ L μ xNeg1 t; set xNext := scApgX g ψ L μ xNeg1 (t + 1)
  have hsub : (ψ xNext).toReal + (L * ⟪yt - xNext, y - xNext⟫ - ⟪g yt, y - xNext⟫) ≤ (ψ y).toReal :=
    proxGradStep_subdiff_ineq g hψ hlsc hconv hL yt hy
  have hg : ⟪g yt, y - xNext⟫ = ⟪g yt, y - yt⟫ - ⟪g yt, xNext - yt⟫ := by
    rw [← inner_sub_right, show (y - yt) - (xNext - yt) = y - xNext by abel]
  have h2 := norm_sub_sq_real (y - xNext) (yt - xNext)
  rw [show (y - xNext) - (yt - xNext) = y - yt by abel, real_inner_comm (yt - xNext) (y - xNext),
    norm_sub_rev yt xNext] at h2; nlinarith [sq_nonneg ‖y - xNext‖]

section SurrogateTheorems
variable {G : H → ℝ} {gTil : H → H} {ψ : H → EReal} {L μ : ℝ}
  (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
include hψ hlsc hconv
private lemma scApgM_nonneg {M : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (xNeg1 : H)
    {xStar : H} (hxStar_min : IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar)
    (hM : 2 * scApgLyapunov G ψ L μ xStar (scApgX gTil ψ L μ xNeg1 0)
      (scApgX gTil ψ L μ xNeg1 0) ≤ M) : 0 ≤ M := by
  rw [scApgLyapunov_self] at hM
  have := sub_nonneg.2 (hxStar_min (scApgX_mem_dom gTil μ hψ hlsc hconv (hμ.trans_le hμL) xNeg1 0))
  nlinarith [sq_nonneg ‖scApgX gTil ψ L μ xNeg1 0 - xStar‖]
variable {GTil : H → ℝ} (hsurr : IsScApgSurrogate G GTil gTil ψ L μ)
include hsurr
/-- **Unified surrogate three-point inequality** for `proxGradStep gTil ψ (toNNReal L⁻¹) y`. -/
theorem compositeObj_proxGradStep_surrogate_sub_le (hL : 0 < L) (y : H) {z : H} (hz : ψ z ≠ ⊤) :
    compositeObj G ψ (proxGradStep gTil ψ (Real.toNNReal L⁻¹) y) - compositeObj G ψ z ≤
      L * ⟪proxGradStep gTil ψ (Real.toNNReal L⁻¹) y - y, z - y⟫ -
        L / 2 * ‖proxGradStep gTil ψ (Real.toNNReal L⁻¹) y - y‖ ^ 2 - μ / 2 * ‖z - y‖ ^ 2 := by
  set xPlus := proxGradStep gTil ψ (Real.toNNReal L⁻¹) y
  have hsub := proxGradStep_subdiff_ineq gTil hψ hlsc hconv hL y hz
  have hsplit : ⟪y - xPlus, z - xPlus⟫ = ‖xPlus - y‖ ^ 2 - ⟪xPlus - y, z - y⟫ := by
    rw [show y - xPlus = -(xPlus - y) by abel, show z - xPlus = (z - y) - (xPlus - y) by abel,
      inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hg : ⟪gTil y, xPlus - y⟫ - ⟪gTil y, z - y⟫ + ⟪gTil y, z - xPlus⟫ = 0 := by
    rw [← inner_sub_right, ← inner_add_right,
      show (xPlus - y) - (z - y) + (z - xPlus) = (0 : H) by abel, inner_zero_right]
  simp only [compositeObj_def]; rw [hsplit] at hsub
  linarith [hsurr.2 y xPlus (apply_proxGradStep_ne_top gTil hψ hlsc hconv
    (Real.toNNReal_pos.2 (inv_pos.2 hL)) y), hsurr.1 y z hz]

/-- Initial Lyapunov energy bound `Φ_0(z) ≤ (L - μ) / 2 * ‖xNeg1 - z‖ ^ 2`. -/
theorem scApgLyapunov_zero_le (hL : 0 < L) (hμL : μ ≤ L) (xNeg1 : H) {z : H} (hz : ψ z ≠ ⊤) :
    scApgLyapunov G ψ L μ z (scApgX gTil ψ L μ xNeg1 0) (scApgX gTil ψ L μ xNeg1 0) ≤
      (L - μ) / 2 * ‖xNeg1 - z‖ ^ 2 := by
  rw [scApgLyapunov_self, scApgX_zero]; set x0 := proxGradStep gTil ψ (Real.toNNReal L⁻¹) xNeg1
  have h3 := compositeObj_proxGradStep_surrogate_sub_le hψ hlsc hconv hsurr hL xNeg1 hz
  have h2 := norm_sub_sq_real (x0 - xNeg1) (z - xNeg1)
  rw [show (x0 - xNeg1) - (z - xNeg1) = x0 - z by abel, norm_sub_rev z xNeg1] at h2
  rw [norm_sub_rev z xNeg1] at h3; nlinarith [mul_nonneg (sub_nonneg.2 hμL) (sq_nonneg ‖x0 - z‖)]
variable (hμ : 0 < μ) (hμL : μ ≤ L)
include hμ hμL
/-- Initial Lyapunov bound `2 * Φ_0(z) ≤ scApgInitEnergy L μ xNeg1 x_0 z`. -/
theorem two_mul_scApgLyapunov_zero_le_scApgInitEnergy (xNeg1 : H) {z : H} (hz : ψ z ≠ ⊤) :
    2 * scApgLyapunov G ψ L μ z (scApgX gTil ψ L μ xNeg1 0) (scApgX gTil ψ L μ xNeg1 0) ≤
      scApgInitEnergy L μ xNeg1 (scApgX gTil ψ L μ xNeg1 0) z := by
  have h0 := scApgLyapunov_zero_le hψ hlsc hconv hsurr (hμ.trans_le hμL) hμL xNeg1 hz
  rw [scApgInitEnergy_def]
  nlinarith [sq_nonneg ‖xNeg1 - z‖, sq_nonneg ‖z - scApgX gTil ψ L μ xNeg1 0‖]

/-- **Exact one-step geometric Lyapunov contraction:** `Φ_{t+1}(z) ≤ (1 - √(μ / L)) * Φ_t(z)`. -/
theorem scApgLyapunov_succ_le (xNeg1 : H) {z : H} (hz : ψ z ≠ ⊤) (t : ℕ) :
    scApgLyapunov G ψ L μ z (scApgPrevX gTil ψ L μ xNeg1 (t + 1))
        (scApgX gTil ψ L μ xNeg1 (t + 1)) ≤
      (1 - Real.sqrt (μ / L)) * scApgLyapunov G ψ L μ z (scApgPrevX gTil ψ L μ xNeg1 t)
        (scApgX gTil ψ L μ xNeg1 t) := by
  have hL : 0 < L := hμ.trans_le hμL; set q := Real.sqrt (μ / L)
  have hq_pos : 0 < q := Real.sqrt_pos.2 (div_pos hμ hL); have hq_ne : q ≠ 0 := hq_pos.ne'
  have hLq2 : L * q ^ 2 = μ := by rw [Real.sq_sqrt (div_nonneg hμ.le hL.le)]; field_simp
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  set xt := scApgX gTil ψ L μ xNeg1 t; set yt := scApgY gTil ψ L μ xNeg1 t
  set xNext := proxGradStep gTil ψ (Real.toNNReal L⁻¹) yt
  set vt := scApgAnchor L μ (scApgPrevX gTil ψ L μ xNeg1 t) xt
  set vNext := scApgAnchor L μ xt xNext; set pt := (1 - q) • vt + q • yt
  have hrel : (1 + q) • yt = xt + q • vt := scApgY_anchor_relation gTil ψ hμ hL xNeg1 t
  have hinner : (1 - q) * (L * ⟪xNext - yt, xt - yt⟫) + q * (L * ⟪xNext - yt, z - yt⟫) =
      -(L * q) * ⟪xNext - yt, pt - z⟫ := by
    rw [show (1 - q) * (L * ⟪xNext - yt, xt - yt⟫) + q * (L * ⟪xNext - yt, z - yt⟫) =
      L * ⟪xNext - yt, (1 - q) • (xt - yt) + q • (z - yt)⟫ by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring,
      show (1 - q) • (xt - yt) + q • (z - yt) = (-q) • (pt - z) by
        rw [show xt - yt = (-q) • (vt - yt) by
          rw [show xt - yt = (1 + q) • yt - q • vt - yt by rw [hrel]; abel]; module]
        dsimp only [pt]; module, real_inner_smul_right]; ring
  have hv_sq : μ / 2 * ‖vNext - z‖ ^ 2 =
      μ / 2 * ‖pt - z‖ ^ 2 + (L * q) * ⟪xNext - yt, pt - z⟫ + L / 2 * ‖xNext - yt‖ ^ 2 := by
    rw [show vNext - z = (pt - z) + q⁻¹ • (xNext - yt) from smul_right_injective H hq_ne (by
      dsimp only; rw [smul_add, smul_inv_smul₀ hq_ne, smul_sub,
        show q • vNext = xNext - (1 - q) • xt by
          dsimp only [vNext]
          rw [scApgAnchor_def, smul_add, smul_smul, mul_div_cancel₀ _ hq_ne]; module,
        show xt = (1 + q) • yt - q • vt by rw [hrel]; abel]; dsimp only [pt]; module),
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), mul_pow,
      real_inner_smul_right, real_inner_comm (xNext - yt) (pt - z), ← hLq2]; field_simp
  have hpt_sq : ‖pt - z‖ ^ 2 ≤ (1 - q) * ‖vt - z‖ ^ 2 + q * ‖z - yt‖ ^ 2 := by
    rw [show pt - z = (1 - q) • (vt - z) + q • (yt - z) by dsimp only [pt]; module,
      norm_affine_sq_eq (1 - q) q (sub_add_cancel 1 q), norm_sub_rev yt z]
    nlinarith [mul_nonneg h1q hq_pos.le, sq_nonneg ‖(vt - z) - (yt - z)‖]
  simp only [scApgLyapunov_def, scApgPrevX_succ, scApgX_succ]
  change (compositeObj G ψ xNext - compositeObj G ψ z) + μ / 2 * ‖vNext - z‖ ^ 2 ≤
    (1 - q) * ((compositeObj G ψ xt - compositeObj G ψ z) + μ / 2 * ‖vt - z‖ ^ 2)
  linarith [mul_le_mul_of_nonneg_left (compositeObj_proxGradStep_surrogate_sub_le hψ hlsc hconv
      hsurr hL yt (scApgX_mem_dom gTil μ hψ hlsc hconv hL xNeg1 t)) h1q,
    mul_le_mul_of_nonneg_left (compositeObj_proxGradStep_surrogate_sub_le hψ hlsc hconv hsurr
      hL yt hz) hq_pos.le, show 0 ≤ (1 - q) * (μ / 2 * ‖xt - yt‖ ^ 2) by positivity,
    mul_le_mul_of_nonneg_left hpt_sq (by positivity : 0 ≤ μ / 2)]

/-- Geometric `t`-step Lyapunov decay `Φ_t(z) ≤ (1 - √(μ / L)) ^ t * Φ_0(z)`. -/
theorem scApgLyapunov_le_pow_mul (xNeg1 : H) {z : H} (hz : ψ z ≠ ⊤) (t : ℕ) :
    scApgLyapunov G ψ L μ z (scApgPrevX gTil ψ L μ xNeg1 t) (scApgX gTil ψ L μ xNeg1 t) ≤
      (1 - Real.sqrt (μ / L)) ^ t *
        scApgLyapunov G ψ L μ z (scApgX gTil ψ L μ xNeg1 0) (scApgX gTil ψ L μ xNeg1 0) := by
  have h1q : 0 ≤ 1 - Real.sqrt (μ / L) :=
    sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one (hμ.trans_le hμL)).2 hμL))
  induction t with
  | zero => simp
  | succ m ih => exact ((scApgLyapunov_succ_le hψ hlsc hconv hsurr hμ hμL xNeg1 hz m).trans
      (mul_le_mul_of_nonneg_left ih h1q)).trans_eq (by ring)

/-- Geometric decay of primal distance: `‖x_t - xStar‖ ≤ √((1 - √(μ / L)) ^ t * (M / μ))`. -/
theorem norm_scApgX_sub_le {M : ℝ} (xNeg1 : H) {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar)
    (hM : 2 * scApgLyapunov G ψ L μ xStar (scApgX gTil ψ L μ xNeg1 0)
      (scApgX gTil ψ L μ xNeg1 0) ≤ M) (t : ℕ) :
    ‖scApgX gTil ψ L μ xNeg1 t - xStar‖ ≤ Real.sqrt ((1 - Real.sqrt (μ / L)) ^ t * (M / μ)) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hqg := (strongConvexOn_compositeObj_of_surrogate hψ hconv
    hsurr).half_mul_norm_sub_sq_le_of_isMinOn hxStar_dom hxStar_min
    (scApgX_mem_dom gTil μ hψ hlsc hconv hL xNeg1 t)
  have hlyap := scApgLyapunov_le_pow_mul hψ hlsc hconv hsurr hμ hμL xNeg1 hxStar_dom t
  rw [scApgLyapunov_def] at hlyap; refine Real.le_sqrt_of_sq_le ?_
  rw [show (1 - Real.sqrt (μ / L)) ^ t * (M / μ) = ((1 - Real.sqrt (μ / L)) ^ t * M) / μ by ring,
    le_div_iff₀ hμ]
  linarith [mul_le_mul_of_nonneg_left (show scApgLyapunov G ψ L μ xStar (scApgX gTil ψ L μ xNeg1 0)
      (scApgX gTil ψ L μ xNeg1 0) ≤ M / 2 by linarith)
      (pow_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))) t),
    show 0 ≤ μ / 2 * ‖scApgAnchor L μ (scApgPrevX gTil ψ L μ xNeg1 t)
      (scApgX gTil ψ L μ xNeg1 t) - xStar‖ ^ 2 by positivity]

/-- Geometric decay of APG step `‖x_{t+1} - y_t‖ ≤ 4 * √((1 - √(μ / L)) ^ t * (M / μ))`. -/
theorem norm_scApgX_succ_sub_scApgY_le {M : ℝ} (xNeg1 : H) {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar)
    (hM : 2 * scApgLyapunov G ψ L μ xStar (scApgX gTil ψ L μ xNeg1 0)
      (scApgX gTil ψ L μ xNeg1 0) ≤ M) (t : ℕ) :
    ‖scApgX gTil ψ L μ xNeg1 (t + 1) - scApgY gTil ψ L μ xNeg1 t‖ ≤
      4 * Real.sqrt ((1 - Real.sqrt (μ / L)) ^ t * (M / μ)) := by
  have hL := hμ.trans_le hμL; set r := 1 - Real.sqrt (μ / L); set x := scApgX gTil ψ L μ xNeg1
  have hr : 0 ≤ r := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  have hr_le : r ≤ 1 := by linarith [Real.sqrt_pos.2 (div_pos hμ hL)]
  have hM0 := scApgM_nonneg hψ hlsc hconv hμ hμL xNeg1 hxStar_min hM
  have hdist := norm_scApgX_sub_le hψ hlsc hconv hsurr hμ hμL xNeg1 hxStar_dom hxStar_min hM
  have hsucc : Real.sqrt (r ^ (t + 1) * (M / μ)) ≤ Real.sqrt (r ^ t * (M / μ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (by rw [pow_succ]; nlinarith [pow_nonneg hr t]) (div_nonneg hM0 hμ.le))
  cases t with
  | zero =>
    rw [scApgY_zero, show x 1 - x 0 = (x 1 - xStar) - (x 0 - xStar) by abel]
    linarith [norm_sub_le (x 1 - xStar) (x 0 - xStar), hdist 0, (hdist 1).trans hsucc,
      Real.sqrt_nonneg (r ^ 0 * (M / μ))]
  | succ m =>
    set α := scApgMomentum L μ; have hα0 : 0 ≤ α := scApgMomentum_nonneg hμ hμL
    have hα1 : α < 1 := scApgMomentum_lt_one hμ
    have htri : ‖x (m + 2) - scApgY gTil ψ L μ xNeg1 (m + 1)‖ ≤
        ‖x (m + 2) - xStar‖ + (1 + α) * ‖x (m + 1) - xStar‖ + α * ‖x m - xStar‖ := by
      rw [show x (m + 2) - scApgY gTil ψ L μ xNeg1 (m + 1) =
        (x (m + 2) - xStar) - (1 + α) • (x (m + 1) - xStar) + α • (x m - xStar) by
          rw [scApgY_succ]; dsimp only [x, α]; module]
      have h1 := (norm_add_le ((x (m + 2) - xStar) - (1 + α) • (x (m + 1) - xStar))
        (α • (x m - xStar))).trans (add_le_add (norm_sub_le _ _) le_rfl)
      simpa only [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + α),
        Real.norm_of_nonneg hα0] using h1
    have ht2 := (mul_le_mul_of_nonneg_left (hdist (m + 1)) (by linarith : 0 ≤ 1 + α)).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1 + α ≤ 2) (Real.sqrt_nonneg _))
    have ht3 : α * ‖x m - xStar‖ ≤ Real.sqrt (r ^ (m + 1) * (M / μ)) :=
      (mul_le_mul_of_nonneg_left (hdist m) hα0).trans
        ((mul_le_mul_of_nonneg_right (scApgMomentum_le_sqrt_one_sub hμ hμL)
          (Real.sqrt_nonneg _)).trans_eq (by rw [← Real.sqrt_mul hr]; congr 1; ring))
    linarith [(hdist (m + 2)).trans hsucc]

/-- **Subdifferential residual squared geometric decay:**
`w = g x_{t+1} - gTil y_t + L • (y_t - x_{t+1})` satisfies `w - g x_{t+1} ∈ ∂ψ(x_{t+1})` and
`‖w‖ ^ 2 ≤ (64 * L ^ 2 * M / μ) * (1 - √(μ / L)) ^ t`. -/
theorem scApg_subdifferential_residual_sq_le {g : H → H} {M : ℝ}
    (hgrad : ∀ y u : H, ψ u ≠ ⊤ → ‖g u - gTil y + L • (y - u)‖ ≤ 2 * L * ‖u - y‖)
    (xNeg1 : H) {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar)
    (hM : 2 * scApgLyapunov G ψ L μ xStar (scApgX gTil ψ L μ xNeg1 0)
      (scApgX gTil ψ L μ xNeg1 0) ≤ M) (t : ℕ) :
    let xNext := scApgX gTil ψ L μ xNeg1 (t + 1); let yCurr := scApgY gTil ψ L μ xNeg1 t
    let w := g xNext - gTil yCurr + L • (yCurr - xNext)
    w - g xNext ∈ subdifferential (innerₗ H) ψ xNext ∧
      ‖w‖ ^ 2 ≤ 64 * L ^ 2 * M / μ * (1 - Real.sqrt (μ / L)) ^ t := by
  have hL : 0 < L := hμ.trans_le hμL; have hγ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  set xNext := scApgX gTil ψ L μ xNeg1 (t + 1); set yCurr := scApgY gTil ψ L μ xNeg1 t
  set w := g xNext - gTil yCurr + L • (yCurr - xNext); refine ⟨?_, ?_⟩
  · have hsub := gradMapping_sub_mem_subdifferential gTil hψ hlsc hconv hγ yCurr
    rw [gradMapping_of_pos gTil ψ hγ yCurr, Real.coe_toNNReal _ (inv_nonneg.2 hL.le),
      inv_inv] at hsub
    rwa [show w - g xNext = L • (yCurr - xNext) - gTil yCurr by dsimp only [w]; abel]
  · have hw_le : ‖w‖ ≤ 8 * L * Real.sqrt ((1 - Real.sqrt (μ / L)) ^ t * (M / μ)) :=
      (hgrad yCurr xNext (scApgX_mem_dom gTil μ hψ hlsc hconv hL xNeg1 (t + 1))).trans
        ((mul_le_mul_of_nonneg_left (norm_scApgX_succ_sub_scApgY_le hψ hlsc hconv hsurr hμ hμL
          xNeg1 hxStar_dom hxStar_min hM t) (by positivity)).trans_eq (by ring))
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2
      ((div_le_one hL).2 hμL))) t) (div_nonneg (scApgM_nonneg hψ hlsc hconv hμ hμL xNeg1
      hxStar_min hM) hμ.le))] at hsq; exact hsq.trans_eq (by ring)

/-- **Unified surrogate stopping theorem:** for `scApgIterBound L μ M ε ≤ t + 1`
(`2 * Φ_0(xStar) ≤ M`), there exists `w` with `w - g x_{t+1} ∈ ∂ψ(x_{t+1})` and `‖w‖ ≤ ε`. -/
theorem exists_subdifferential_residual_le_of_surrogate {g : H → H} {M ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ y u : H, ψ u ≠ ⊤ → ‖g u - gTil y + L • (y - u)‖ ≤ 2 * L * ‖u - y‖)
    (xNeg1 : H) {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar)
    (hM : 2 * scApgLyapunov G ψ L μ xStar (scApgX gTil ψ L μ xNeg1 0)
      (scApgX gTil ψ L μ xNeg1 0) ≤ M) {t : ℕ} (ht : scApgIterBound L μ M ε ≤ t + 1) :
    ∃ w : H, w - g (scApgX gTil ψ L μ xNeg1 (t + 1)) ∈
        subdifferential (innerₗ H) ψ (scApgX gTil ψ L μ xNeg1 (t + 1)) ∧ ‖w‖ ≤ ε := by
  have ⟨hmem, hsq⟩ := scApg_subdifferential_residual_sq_le hψ hlsc hconv hsurr hμ hμL hgrad
    xNeg1 hxStar_dom hxStar_min hM t
  exact ⟨_, hmem, le_of_pow_le_pow_left₀ two_ne_zero hε.le (hsq.trans (mul_pow_one_sub_sqrt_le_sq
    hμ hμL hε (scApgM_nonneg hψ hlsc hconv hμ hμL xNeg1 hxStar_min hM) ht))⟩

/-- **Unified diameter stopping theorem:** when `‖xNeg1 - xStar‖ ≤ D`, every `t` with
`scApgDiamIterBound L μ D ε ≤ t + 1` yields a subdifferential residual `w` with `‖w‖ ≤ ε`. -/
theorem exists_subdifferential_residual_le_of_surrogate_diam {g : H → H} {D ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ y u : H, ψ u ≠ ⊤ → ‖g u - gTil y + L • (y - u)‖ ≤ 2 * L * ‖u - y‖)
    (xNeg1 : H) {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar)
    (hD : ‖xNeg1 - xStar‖ ≤ D) {t : ℕ} (ht : scApgDiamIterBound L μ D ε ≤ t + 1) :
    ∃ w : H, w - g (scApgX gTil ψ L μ xNeg1 (t + 1)) ∈
        subdifferential (innerₗ H) ψ (scApgX gTil ψ L μ xNeg1 (t + 1)) ∧ ‖w‖ ≤ ε := by
  have h0 := scApgLyapunov_zero_le hψ hlsc hconv hsurr (hμ.trans_le hμL) hμL xNeg1 hxStar_dom
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have hbeq : scApgIterBound L μ (2 * L * D ^ 2) ε = scApgDiamIterBound L μ D ε := by
    rw [scApgIterBound_def, scApgDiamIterBound_def,
      show 64 * L ^ 2 * (2 * L * D ^ 2) = 128 * L ^ 3 * D ^ 2 by ring]
  exact exists_subdifferential_residual_le_of_surrogate hψ hlsc hconv hsurr hμ hμL hε hgrad
    xNeg1 hxStar_dom hxStar_min (by nlinarith [sq_nonneg ‖xNeg1 - xStar‖]) (hbeq ▸ ht)
end SurrogateTheorems
end SurrogateEngine

/-! ### Global `HasLipschitzGrad` and domain-restricted projected-surrogate specializations -/

section DomainRegularizer
variable {H : Type*}
/-- Domain-restricted extended-real regularizer: equals `(h x : EReal)` on `C` and `⊤` off `C`. -/
def domainErealRegularizer (h : H → ℝ) (C : Set H) (x : H) : EReal := by
  classical exact if x ∈ C then (h x : EReal) else ⊤

/-- Defining formula for `TauCeti.domainErealRegularizer`. -/
theorem domainErealRegularizer_def (h : H → ℝ) (C : Set H) (x : H) :
    domainErealRegularizer h C x = (by classical exact if x ∈ C then (h x : EReal) else ⊤) := rfl

@[simp, grind =] theorem domainErealRegularizer_of_mem {h : H → ℝ} {C : Set H} {x : H}
    (hx : x ∈ C) : domainErealRegularizer h C x = (h x : EReal) := by
  classical simp [domainErealRegularizer_def, hx]

@[simp, grind =] theorem domainErealRegularizer_of_notMem {h : H → ℝ} {C : Set H} {x : H}
    (hx : x ∉ C) : domainErealRegularizer h C x = ⊤ := by
  classical simp [domainErealRegularizer_def, hx]

@[simp] theorem domainErealRegularizer_ne_bot (h : H → ℝ) (C : Set H) (x : H) :
    domainErealRegularizer h C x ≠ ⊥ := by by_cases hx : x ∈ C <;> simp [hx]

@[simp] theorem domainErealRegularizer_eq_top_iff {h : H → ℝ} {C : Set H} {x : H} :
    domainErealRegularizer h C x = ⊤ ↔ x ∉ C := by by_cases hx : x ∈ C <;> simp [hx]

/-- The effective domain `{x | domainErealRegularizer h C x ≠ ⊤}` equals `C`. -/
theorem setOf_domainErealRegularizer_ne_top (h : H → ℝ) (C : Set H) :
    {x : H | domainErealRegularizer h C x ≠ ⊤} = C := by ext x; simp

/-- When `h = 0`, `domainErealRegularizer 0 C` equals `VariationalAnalysis.charIndicator C`. -/
theorem domainErealRegularizer_zero_eq_charIndicator (C : Set H) :
    domainErealRegularizer (0 : H → ℝ) C = VariationalAnalysis.charIndicator C := by
  ext x; by_cases hx : x ∈ C <;> simp [hx]

/-- On a nonempty set `C`, `domainErealRegularizer h C` is proper. -/
theorem isProper_domainErealRegularizer {h : H → ℝ} {C : Set H} (hne : C.Nonempty) :
    IsProper (domainErealRegularizer h C) :=
  isProper_iff.2 ⟨domainErealRegularizer_ne_bot h C, hne.elim fun x hx ↦ ⟨x, by simp [hx]⟩⟩

/-- For closed `C` and `LowerSemicontinuousOn h C`, `domainErealRegularizer h C` is lsc. -/
theorem lowerSemicontinuous_domainErealRegularizer [TopologicalSpace H] {h : H → ℝ} {C : Set H}
    (hclosed : IsClosed C) (hlsc : LowerSemicontinuousOn h C) :
    LowerSemicontinuous (domainErealRegularizer h C) := by
  rw [show domainErealRegularizer h C = erealCompositeObj h (VariationalAnalysis.charIndicator C)
    by ext x; by_cases hx : x ∈ C <;> simp [hx, erealCompositeObj_def]]
  exact lowerSemicontinuous_erealCompositeObj_of_closed hclosed (by simp)
    (VariationalAnalysis.charIndicator_ne_bot C)
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed) hlsc
end DomainRegularizer

section GlobalAndDomain
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Epigraph convexity of `domainErealRegularizer h C` is equivalent to `ConvexOn ℝ C h`. -/
theorem convex_epigraph_domainErealRegularizer_iff {h : H → ℝ} {C : Set H} :
    Convex ℝ {p : H × ℝ | domainErealRegularizer h C p.1 ≤ p.2} ↔ ConvexOn ℝ C h := by
  classical simpa only [domainErealRegularizer_def] using
    (convexOn_iff_convex_epigraph_ite (Ω := C) (u := h)).symm

/-- Subdifferential characterization of `domainErealRegularizer h C` at `x ∈ C`. -/
theorem mem_subdifferential_domainErealRegularizer_iff {h : H → ℝ} {C : Set H} {x v : H}
    (hx : x ∈ C) : v ∈ subdifferential (innerₗ H) (domainErealRegularizer h C) x ↔
      ∀ y ∈ C, h x + ⟪v, y - x⟫ ≤ h y := by
  classical
  rw [show domainErealRegularizer h C = fun z ↦ if z ∈ C then (h z : EReal) else ⊤ from
    funext (domainErealRegularizer_def h C), mem_subdifferential_ite_iff (innerₗ H) hx]
  simp only [innerₗ_apply_apply, real_inner_comm _ v]

/-- **Global strongly convex APG stopping theorem** for `HasLipschitzGrad L G g` and
`StrongConvexOn univ μ G` (`0 < μ ≤ L`). -/
theorem exists_subdifferential_residual_le_of_hasLipschitzGrad [CompleteSpace H]
    {G : H → ℝ} {g : H → H} {ψ : H → EReal} {L μ ε : ℝ} (hψ : IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hμ : 0 < μ)
    (hμL : μ ≤ L) (hε : 0 < ε) (hG_sc : StrongConvexOn univ μ G) (hG_sm : HasLipschitzGrad L G g)
    (xNeg1 : H) {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : IsMinOn (compositeObj G ψ) {x | ψ x ≠ ⊤} xStar) {t : ℕ}
    (ht : scApgIterBound L μ (scApgInitEnergy L μ xNeg1 (scApgX g ψ L μ xNeg1 0) xStar) ε ≤
      t + 1) : ∃ w : H, w - g (scApgX g ψ L μ xNeg1 (t + 1)) ∈
        subdifferential (innerₗ H) ψ (scApgX g ψ L μ xNeg1 (t + 1)) ∧ ‖w‖ ≤ ε := by
  have hsurr : IsScApgSurrogate G G g ψ L μ :=
    ⟨fun y u _ ↦ hG_sc.add_inner_add_half_le_of_hasFDerivAt (hG_sm.hasFDerivAt y) u,
      fun y u _ ↦ hG_sm.apply_le_add_inner_add_div_norm_sq y u⟩
  refine exists_subdifferential_residual_le_of_surrogate hψ hlsc hconv hsurr hμ hμL hε
    (fun y u _ ↦ by
      have h1 := norm_add_le (g u - g y) (L • (y - u))
      rw [norm_smul, Real.norm_of_nonneg (hμ.trans_le hμL).le, norm_sub_rev y u] at h1
      linarith [hG_sm.lipschitz u y]) xNeg1 hxStar_dom hxStar_min
    (two_mul_scApgLyapunov_zero_le_scApgInitEnergy hψ hlsc hconv hsurr hμ hμL xNeg1 hxStar_dom) ht

private def scApgProjectedObj (G : H → ℝ) (g : H → H) (C : Set H) (hne : C.Nonempty)
    (hcomp : IsComplete C) (hconv : Convex ℝ C) (μ : ℝ) (y : H) : ℝ :=
  let p := GameTheory.hilbertProjection C hne hcomp hconv y
  G p + ⟪g p, y - p⟫ + μ / 2 * ‖y - p‖ ^ 2

/-- Hilbert-projected surrogate gradient `g (p y) + μ • (y - p y)` extending `g` off `C`. -/
def scApgProjectedGrad (g : H → H) (C : Set H) (hne : C.Nonempty)
    (hcomp : IsComplete C) (hconv : Convex ℝ C) (μ : ℝ) (y : H) : H :=
  let p := GameTheory.hilbertProjection C hne hcomp hconv y; g p + μ • (y - p)

/-- Defining formula for `TauCeti.scApgProjectedGrad`. -/
theorem scApgProjectedGrad_def (g : H → H) (C : Set H) (hne : C.Nonempty)
    (hcomp : IsComplete C) (hconv : Convex ℝ C) (μ : ℝ) (y : H) :
    scApgProjectedGrad g C hne hcomp hconv μ y =
      g (GameTheory.hilbertProjection C hne hcomp hconv y) +
        μ • (y - GameTheory.hilbertProjection C hne hcomp hconv y) := rfl

private lemma apply_le_add_inner_add_div_norm_sq_on {C : Set H} {G : H → ℝ} {g : H → H} {L : ℝ}
    (hconv : Convex ℝ C) (hG : ∀ x ∈ C, HasFDerivWithinAt G (innerSL ℝ (g x)) C x)
    (hg : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    G y ≤ G x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let γ := AffineMap.lineMap (k := ℝ) x y
  let B (t : ℝ) : ℝ := G x + t * ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    simpa only [γ, AffineMap.lineMap_apply_module] using
      hconv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (G ∘ γ) ⟪g (γ t), y - x⟫ (Icc 0 1) t :=
    fun t ht ↦ by
      simpa using (hG (γ t) (hseg t ht)).comp_hasDerivWithinAt t
        (AffineMap.hasDerivAt_lineMap (a := x) (b := y)).hasDerivWithinAt hseg
  have hB (t : ℝ) : HasDerivAt B (⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * t) t := by
    have hid := (hasDerivAt_id' t).mul_const ⟪g x, y - x⟫; rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const (2 : ℝ)).const_mul
      (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (G x)).add hcm
  have hle := image_le_of_deriv_right_le_deriv_boundary (fun t ht ↦ (hφ t ht).continuousWithinAt)
    (fun t ht ↦ (hφ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ico_mem_nhdsGE ht.2) fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩))
    (by simp [γ, B]) (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) (fun t ht ↦ by
      have hcs := real_inner_le_norm (g (γ t) - g x) (y - x); rw [inner_sub_left] at hcs
      have hlip := hg (γ t) (hseg t ⟨ht.1, ht.2.le⟩) x hx
      rw [show γ t - x = t • (y - x) by dsimp only [γ]; rw [AffineMap.lineMap_apply_module',
        add_sub_cancel_right], norm_smul, Real.norm_of_nonneg ht.1] at hlip
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))])
    (right_mem_Icc.2 zero_le_one)
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_one, γ, B, one_mul,
    show G x + ⟪g x, y - x⟫ + L * ‖y - x‖ ^ 2 * (1 / 2) =
      G x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 by ring] using hle

private lemma scApgProjected_surrogate_on_domain {C : Set H} {G h : H → ℝ} {g : H → H} {L μ : ℝ}
    (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hG_sc : StrongConvexOn C μ G) (hG_deriv : ∀ x ∈ C, HasFDerivWithinAt G (innerSL ℝ (g x)) C x)
    (hg_lip : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖) :
    IsScApgSurrogate G (scApgProjectedObj G g C hne hcomp hconv μ)
      (scApgProjectedGrad g C hne hcomp hconv μ) (domainErealRegularizer h C) L μ ∧
    ∀ y u : H, domainErealRegularizer h C u ≠ ⊤ →
      ‖g u - scApgProjectedGrad g C hne hcomp hconv μ y + L • (y - u)‖ ≤ 2 * L * ‖u - y‖ := by
  have hL : 0 < L := hμ.trans_le hμL
  have hdom {u : H} (hu : domainErealRegularizer h C u ≠ ⊤) : u ∈ C := by
    simpa only [ne_eq, domainErealRegularizer_eq_top_iff, not_not] using hu
  have hquad (y u : H) : let p := GameTheory.hilbertProjection C hne hcomp hconv y
      scApgProjectedObj G g C hne hcomp hconv μ y +
        ⟪scApgProjectedGrad g C hne hcomp hconv μ y, u - y⟫ + μ / 2 * ‖u - y‖ ^ 2 =
        G p + ⟪g p, u - p⟫ + μ / 2 * ‖u - p‖ ^ 2 := by
    dsimp only; rw [scApgProjectedGrad_def, inner_add_left, real_inner_smul_left]
    dsimp only [scApgProjectedObj]; set p := GameTheory.hilbertProjection C hne hcomp hconv y
    have hsq := norm_add_sq_real (y - p) (u - y)
    rw [show (y - p) + (u - y) = u - p by abel] at hsq; rw [hsq]
    linarith [show ⟪g p, y - p⟫ + ⟪g p, u - y⟫ = ⟪g p, u - p⟫ by
      rw [← inner_add_right, show (y - p) + (u - y) = u - p by abel]]
  have hpyth (y : H) {u : H} (hu : u ∈ C) :
      ‖u - GameTheory.hilbertProjection C hne hcomp hconv y‖ ^ 2 ≤ ‖u - y‖ ^ 2 := by
    set p := GameTheory.hilbertProjection C hne hcomp hconv y
    have hexp := norm_sub_sq_real (u - p) (y - p)
    rw [show (u - p) - (y - p) = u - y by abel, real_inner_comm (y - p) (u - p)] at hexp
    nlinarith [GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv y hu, sq_nonneg ‖y - p‖]
  refine ⟨⟨fun y u hu ↦ ?_, fun y u hu ↦ ?_⟩, fun y u hu ↦ ?_⟩
  · rw [hquad]; have hp := GameTheory.hilbertProjection_mem C hne hcomp hconv y
    simpa using hG_sc.add_add_le_of_hasFDerivWithinAt hp (hdom hu) (hG_deriv _ hp)
  · have hp := GameTheory.hilbertProjection_mem C hne hcomp hconv y
    nlinarith [apply_le_add_inner_add_div_norm_sq_on hconv hG_deriv hg_lip hp (hdom hu),
      hquad y u, hpyth y (hdom hu)]
  · have huC := hdom hu; set p := GameTheory.hilbertProjection C hne hcomp hconv y
    have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv y huC
    have ht1 := (hg_lip u huC p (GameTheory.hilbertProjection_mem C hne hcomp hconv y)).trans
      (mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (hpyth y huC)) hL.le)
    have ht2 : ‖(L - μ) • (y - p) + L • (p - u)‖ ≤ L * ‖u - y‖ := by
      have hnn : 0 ≤ ⟪y - p, p - u⟫ := by
        rw [show p - u = -(u - p) by abel, inner_neg_right]; linarith
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hμL),
        Real.norm_of_nonneg hL.le, mul_pow, mul_pow, mul_pow, real_inner_smul_left,
        real_inner_smul_right, norm_sub_rev u y, show y - u = (y - p) + (p - u) by abel,
        norm_add_sq_real]
      nlinarith [mul_le_mul_of_nonneg_right (show (L - μ) ^ 2 ≤ L ^ 2 by nlinarith)
          (sq_nonneg ‖y - p‖),
        mul_le_mul_of_nonneg_right (show (L - μ) * L ≤ L ^ 2 by nlinarith) hnn]
    rw [show g u - scApgProjectedGrad g C hne hcomp hconv μ y + L • (y - u) =
      (g u - g p) + ((L - μ) • (y - p) + L • (p - u)) by rw [scApgProjectedGrad_def]; module]
    exact (norm_add_le _ _).trans (by linarith)

/-- Every primal iterate `scApgX gTil (domainErealRegularizer h C) L μ xNeg1 t` lies in `C`. -/
theorem scApgX_mem_of_domainErealRegularizer [CompleteSpace H] (gTil : H → H) {h : H → ℝ}
    {C : Set H} {L : ℝ} (μ : ℝ) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : ConvexOn ℝ C h)
    (hlsc : LowerSemicontinuousOn h C) (hL : 0 < L) (xNeg1 : H) (t : ℕ) :
    scApgX gTil (domainErealRegularizer h C) L μ xNeg1 t ∈ C := by
  have hdom := scApgX_mem_dom gTil μ (isProper_domainErealRegularizer hne)
    (lowerSemicontinuous_domainErealRegularizer hcomp.isClosed hlsc)
    (convex_epigraph_domainErealRegularizer_iff.2 hconv) hL xNeg1 t
  simpa only [ne_eq, domainErealRegularizer_eq_top_iff, not_not] using hdom
section DomainStopping
variable [CompleteSpace H] {C : Set H} {G h : H → ℝ} {g : H → H} {L μ ε : ℝ}
  (hne : C.Nonempty) (hcomp : IsComplete C) (hconvC : Convex ℝ C) (hμ : 0 < μ) (hμL : μ ≤ L)
  (hε : 0 < ε) (hG_sc : StrongConvexOn C μ G)
  (hG_deriv : ∀ x ∈ C, HasFDerivWithinAt G (innerSL ℝ (g x)) C x)
  (hg_lip : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖)
  (hh_conv : ConvexOn ℝ C h) (hh_lsc : LowerSemicontinuousOn h C)
include hμ hμL hε hG_sc hG_deriv hg_lip hh_conv hh_lsc
/-- **Domain-restricted strongly convex APG stopping theorem** on nonempty complete convex `C`. -/
theorem exists_subdifferential_residual_le_on_domain (xNeg1 : H) {xStar : H} (hxStar : xStar ∈ C)
    (hxStar_min : IsMinOn (fun x ↦ G x + h x) C xStar) {t : ℕ}
    (ht : scApgIterBound L μ (scApgInitEnergy L μ xNeg1
      (scApgX (scApgProjectedGrad g C hne hcomp hconvC μ)
        (domainErealRegularizer h C) L μ xNeg1 0) xStar) ε ≤ t + 1) :
    let gTil := scApgProjectedGrad g C hne hcomp hconvC μ; let ψ := domainErealRegularizer h C
    let xNext := scApgX gTil ψ L μ xNeg1 (t + 1)
    xNext ∈ C ∧ ∃ w : H, w - g xNext ∈ subdifferential (innerₗ H) ψ xNext ∧
      (∀ y ∈ C, h xNext + ⟪w - g xNext, y - xNext⟫ ≤ h y) ∧ ‖w‖ ≤ ε := by
  let gTil := scApgProjectedGrad g C hne hcomp hconvC μ; let ψ := domainErealRegularizer h C
  have hψ := isProper_domainErealRegularizer (h := h) hne
  have hlscψ := lowerSemicontinuous_domainErealRegularizer hcomp.isClosed hh_lsc
  have hconvψ := convex_epigraph_domainErealRegularizer_iff.2 hh_conv
  have ⟨hsurr, hgrad⟩ :=
    scApgProjected_surrogate_on_domain (h := h) hne hcomp hconvC hμ hμL hG_sc hG_deriv hg_lip
  have hxStar_dom : ψ xStar ≠ ⊤ := by simp [ψ, hxStar]
  have hxC := scApgX_mem_of_domainErealRegularizer gTil μ hne hcomp hh_conv hh_lsc
    (hμ.trans_le hμL) xNeg1 (t + 1)
  obtain ⟨w, hm, hn⟩ := exists_subdifferential_residual_le_of_surrogate hψ hlscψ hconvψ
    hsurr hμ hμL hε hgrad xNeg1 hxStar_dom (isMinOn_iff.2 fun y hy ↦ by
      have hyC : y ∈ C := by simpa only [ψ, setOf_domainErealRegularizer_ne_top] using hy
      simpa only [compositeObj_def, ψ, domainErealRegularizer_of_mem hxStar,
        domainErealRegularizer_of_mem hyC, EReal.toReal_coe] using isMinOn_iff.1 hxStar_min y hyC)
    (two_mul_scApgLyapunov_zero_le_scApgInitEnergy hψ hlscψ hconvψ hsurr hμ hμL xNeg1 hxStar_dom) ht
  exact ⟨hxC, w, hm, (mem_subdifferential_domainErealRegularizer_iff hxC).1 hm, hn⟩

/-- **Domain-restricted diameter stopping theorem (minimizer-free)** on `C` of diameter `≤ D`. -/
theorem exists_subdifferential_residual_le_on_domain_diam {D : ℝ}
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D) {xNeg1 : H} (hxNeg1 : xNeg1 ∈ C)
    {t : ℕ} (ht : scApgDiamIterBound L μ D ε ≤ t + 1) :
    let gTil := scApgProjectedGrad g C hne hcomp hconvC μ; let ψ := domainErealRegularizer h C
    let xNext := scApgX gTil ψ L μ xNeg1 (t + 1)
    xNext ∈ C ∧ ∃ w : H, w - g xNext ∈ subdifferential (innerₗ H) ψ xNext ∧
      (∀ y ∈ C, h xNext + ⟪w - g xNext, y - xNext⟫ ≤ h y) ∧ ‖w‖ ≤ ε := by
  let gTil := scApgProjectedGrad g C hne hcomp hconvC μ; let ψ := domainErealRegularizer h C
  have hψ := isProper_domainErealRegularizer (h := h) hne
  have hlscψ := lowerSemicontinuous_domainErealRegularizer hcomp.isClosed hh_lsc
  have hconvψ := convex_epigraph_domainErealRegularizer_iff.2 hh_conv
  obtain ⟨xStar, ⟨hxStar_dom, hxStar_min⟩, _⟩ :=
    existsUnique_isMinOn_compositeObj_of_strongConvexOn hcomp.isClosed (by simp) hψ hlscψ hconvψ
      hμ hG_sc (ContinuousOn.lowerSemicontinuousOn fun x hx ↦ (hG_deriv x hx).continuousWithinAt)
  have ⟨hsurr, hgrad⟩ :=
    scApgProjected_surrogate_on_domain (h := h) hne hcomp hconvC hμ hμL hG_sc hG_deriv hg_lip
  have hxC := scApgX_mem_of_domainErealRegularizer gTil μ hne hcomp hh_conv hh_lsc
    (hμ.trans_le hμL) xNeg1 (t + 1)
  obtain ⟨w, hm, hn⟩ := exists_subdifferential_residual_le_of_surrogate_diam hψ hlscψ
    hconvψ hsurr hμ hμL hε hgrad xNeg1 hxStar_dom hxStar_min
    (hdiam xNeg1 hxNeg1 xStar (by simpa only [ψ, ne_eq, domainErealRegularizer_eq_top_iff,
      not_not] using hxStar_dom)) ht
  exact ⟨hxC, w, hm, (mem_subdifferential_domainErealRegularizer_iff hxC).1 hm, hn⟩
end DomainStopping
end GlobalAndDomain

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- For `G(x) = ‖x‖ ^ 2 / 2` (`g = id`, `ψ = 0`, `L = μ = 1`), every APG iterate equals `0`. -/
theorem scApgX_half_norm_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (xNeg1 : H) (t : ℕ) : scApgX (id : H → H) 0 1 1 xNeg1 t = 0 := by
  have hstep (z : H) : proxGradStep (id : H → H) 0 (Real.toNNReal (1 : ℝ)⁻¹) z = 0 := by
    rw [proxGradStep_zero_regularizer]; simp
  cases t <;> exact hstep _

/-- Active non-vacuity and sharpness witness on any nontrivial real Hilbert space `H`. -/
theorem exists_nontrivial_scApg_witness {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] :
    ∃ (G : H → ℝ) (g : H → H) (ψ : H → EReal) (xNeg1 : H),
      xNeg1 ≠ 0 ∧ IsProper ψ ∧ LowerSemicontinuous ψ ∧
        Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} ∧ StrongConvexOn univ 1 G ∧ HasLipschitzGrad 1 G g ∧
        scApgMomentum 1 1 = 0 ∧ scApgMomentum 4 1 = 1 / 3 ∧ scApgX g ψ 1 1 xNeg1 0 = 0 ∧
        ∀ ε > 0, ∀ t : ℕ, scApgIterBound 1 1
            (scApgInitEnergy 1 1 xNeg1 (scApgX g ψ 1 1 xNeg1 0) 0) ε ≤ t + 1 →
          ∃ w : H, w - g (scApgX g ψ 1 1 xNeg1 (t + 1)) ∈
            subdifferential (innerₗ H) ψ (scApgX g ψ 1 1 xNeg1 (t + 1)) ∧ ‖w‖ ≤ ε := by
  obtain ⟨xNeg1, hxNeg1⟩ := exists_ne (0 : H); let G : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hψ : IsProper (0 : H → EReal) := isProper_coe (0 : H → ℝ)
  have hconv : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := fun p hp q hq a b ha hb _ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hG_sc : StrongConvexOn univ 1 G := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [G, smul_eq_mul]; linarith [norm_affine_sq_eq a b hab x y]⟩
  have hm41 : scApgMomentum 4 1 = 1 / 3 := by
    rw [scApgMomentum_def, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_one]; norm_num
  refine ⟨G, id, 0, xNeg1, hxNeg1, hψ, continuous_const.lowerSemicontinuous, hconv, hG_sc,
    hasLipschitzGrad_half_norm_sq, scApgMomentum_self 1, hm41, scApgX_half_norm_sq xNeg1 0,
    fun ε hε t ht ↦ exists_subdifferential_residual_le_of_hasLipschitzGrad hψ
      continuous_const.lowerSemicontinuous hconv zero_lt_one le_rfl hε hG_sc
      hasLipschitzGrad_half_norm_sq xNeg1 (by simp) (isMinOn_iff.2 fun x _ ↦ by
        simp only [compositeObj_zero_right, G, norm_zero, zero_pow two_ne_zero, zero_div]
        positivity) ht⟩
end Witnesses
end TauCeti
end
