module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Competitive (Logistic) Predator--Prey Lotka--Volterra ODE System

Global well-posedness, positivity preservation, uniform invariant bounds, Volterra--Goh Lyapunov
analysis, and global asymptotic stability on $[0, \infty)$ for the competitive (logistic)
predator--prey Lotka--Volterra system
$$
  m_1'(t) = \alpha \left(1 - \frac{m_1(t)}{K}\right) m_1(t) - \beta m_1(t) m_2(t), \qquad
  m_2'(t) = -\delta m_2(t) + \gamma m_1(t) m_2(t),
$$
with parameters $\alpha, K, \beta, \delta, \gamma > 0$ (and coexistence threshold
$\delta < \gamma K$ for the interior equilibrium and asymptotic stability).

## Main declarations

* `ODE.IsLogisticLotkaVolterraSol`, `ODE.isLogisticLotkaVolterraSol_def`,
  `ODE.isLogisticLotkaVolterraSol_iff`: forward solution predicate on `[0, ∞)`.
* `ODE.logisticLotkaVolterraEquil`, `ODE.logisticLotkaVolterraEquil_def`,
  `ODE.logisticLotkaVolterraEquil_fst`, `ODE.logisticLotkaVolterraEquil_snd`,
  `ODE.logisticLotkaVolterraEquil_fst_pos`, `ODE.logisticLotkaVolterraEquil_snd_pos`,
  `ODE.logisticLotkaVolterraEquil_pos`, `ODE.isLogisticLotkaVolterraSol_const_equil`,
  `ODE.eq_logisticLotkaVolterraEquil_of_deriv_zero`: unique positive coexistence equilibrium.
* `ODE.logisticLotkaVolterra_fst_eq_exp_integral`, `ODE.logisticLotkaVolterra_snd_eq_exp_integral`,
  `ODE.pos_of_isLogisticLotkaVolterraSol`: exponential integral formulas via
  `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul` and positivity preservation.
* `ODE.logisticLVLyapunov`, `ODE.logisticLVLyapunov_def`, `ODE.logisticLVLyapunov_apply`,
  `ODE.logisticLVLyapunov_nonneg`, `ODE.logisticLVLyapunov_eq_zero_iff`,
  `ODE.hasDerivAt_logisticLVLyapunov`, `ODE.antitoneOn_logisticLVLyapunov`: Volterra--Goh
  entropy-type Lyapunov function, nonnegativity, zero characterization, negative-semidefinite
  orbital derivative, and monotonicity along positive solutions.
* `ODE.exists_bounds_of_isLogisticLotkaVolterraSol`: uniform strictly positive lower and upper
  bounds along every positive trajectory from sublevel trapping of `ODE.logisticLVLyapunov`.
* `ODE.stable_equil_of_isLogisticLotkaVolterraSol`,
  `ODE.tendsto_equil_of_isLogisticLotkaVolterraSol`: Lyapunov stability and global asymptotic
  stability of the coexistence equilibrium under standard Lean axioms via a two-step Barbalat
  argument (`ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn` and
  `ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt`).
* `ODE.exists_isLogisticLotkaVolterraSol`, `ODE.eqOn_of_isLogisticLotkaVolterraSol`: global
  forward existence on `[0, ∞)` for arbitrary positive parameters `α, K, β, δ, γ > 0` (via
  finite-horizon a priori bounds, clamped logarithmic coordinates, `ODE.globalSolution`, and
  uniqueness gluing) and uniqueness on `[0, ∞)`.
* `ODE.exists_logisticLV_witness`: concrete parameter and initial-data convergence witness.

## References

* Andrea Bondesan, Marco Menale, Giuseppe Toscani, Mattia Zanella, *Lotka-Volterra-type kinetic
  equations for interacting species*, arXiv:2502.04160 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Solution Predicate and Coexistence Equilibrium -/

section SolutionAndEquilibrium

/-- Predicate asserting that `(m₁, m₂)` solves the competitive (logistic) predator--prey
Lotka--Volterra ODE system on `[0, ∞)`:
`m₁' = α * (1 - m₁ / K) * m₁ - β * m₁ * m₂` and `m₂' = -δ * m₂ + γ * m₁ * m₂`. -/
def IsLogisticLotkaVolterraSol (α K β δ γ : ℝ) (m₁ m₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivAt m₁ (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t) t ∧
      HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t

/-- Defining equality for `ODE.IsLogisticLotkaVolterraSol`. -/
theorem isLogisticLotkaVolterraSol_def (α K β δ γ : ℝ) (m₁ m₂ : ℝ → ℝ) :
    IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂ =
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt m₁ (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t) t ∧
          HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t) := rfl

@[simp, grind =]
theorem isLogisticLotkaVolterraSol_iff {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ} :
    IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂ ↔
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt m₁ (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t) t ∧
          HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t := Iff.rfl

private lemma isLogisticLotkaVolterraSol_continuousOn {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂) :
    ContinuousOn m₁ (Ici 0) ∧ ContinuousOn m₂ (Ici 0) :=
  ⟨fun t ht ↦ (hsol t ht).1.continuousAt.continuousWithinAt,
    fun t ht ↦ (hsol t ht).2.continuousAt.continuousWithinAt⟩

/-- Unique positive coexistence equilibrium `(δ / γ, α * (γ * K - δ) / (β * γ * K))` of the
competitive (logistic) Lotka--Volterra system. -/
noncomputable def logisticLotkaVolterraEquil (α K β δ γ : ℝ) : ℝ × ℝ :=
  (δ / γ, α * (γ * K - δ) / (β * γ * K))

/-- Defining equality for `ODE.logisticLotkaVolterraEquil`. -/
theorem logisticLotkaVolterraEquil_def (α K β δ γ : ℝ) :
    logisticLotkaVolterraEquil α K β δ γ = (δ / γ, α * (γ * K - δ) / (β * γ * K)) := rfl

@[simp, grind =]
theorem logisticLotkaVolterraEquil_fst (α K β δ γ : ℝ) :
    (logisticLotkaVolterraEquil α K β δ γ).1 = δ / γ := rfl

@[simp, grind =]
theorem logisticLotkaVolterraEquil_snd (α K β δ γ : ℝ) :
    (logisticLotkaVolterraEquil α K β δ γ).2 = α * (γ * K - δ) / (β * γ * K) := rfl

/-- Positivity of the prey equilibrium component `δ / γ`. -/
theorem logisticLotkaVolterraEquil_fst_pos {α K β δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    0 < (logisticLotkaVolterraEquil α K β δ γ).1 :=
  div_pos hδ hγ

/-- Positivity of the predator equilibrium component `α * (γ * K - δ) / (β * γ * K)` under the
coexistence threshold `δ < γ * K`. -/
theorem logisticLotkaVolterraEquil_snd_pos {α K β δ γ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hcoex : δ < γ * K) :
    0 < (logisticLotkaVolterraEquil α K β δ γ).2 := by
  have hgk : 0 < γ * K - δ := sub_pos.mpr hcoex
  rw [logisticLotkaVolterraEquil_snd]
  positivity

/-- Both components of `ODE.logisticLotkaVolterraEquil` are strictly positive when
`0 < α, K, β, δ, γ` and `δ < γ * K`. -/
theorem logisticLotkaVolterraEquil_pos {α K β δ γ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hcoex : δ < γ * K) :
    0 < (logisticLotkaVolterraEquil α K β δ γ).1 ∧
      0 < (logisticLotkaVolterraEquil α K β δ γ).2 :=
  ⟨logisticLotkaVolterraEquil_fst_pos hδ hγ,
    logisticLotkaVolterraEquil_snd_pos hα hK hβ hγ hcoex⟩

/-- The constant trajectory at `ODE.logisticLotkaVolterraEquil α K β δ γ` solves the competitive
(logistic) Lotka--Volterra ODE system on `[0, ∞)`. -/
theorem isLogisticLotkaVolterraSol_const_equil {α K β δ γ : ℝ}
    (hK : K ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    IsLogisticLotkaVolterraSol α K β δ γ
      (fun _ ↦ (logisticLotkaVolterraEquil α K β δ γ).1)
      (fun _ ↦ (logisticLotkaVolterraEquil α K β δ γ).2) := by
  intro t _
  have h1 : α * (1 - (δ / γ) / K) * (δ / γ) -
      β * (δ / γ) * (α * (γ * K - δ) / (β * γ * K)) = 0 := by
    field_simp [hK, hβ, hγ]; ring
  have h2 : -δ * (α * (γ * K - δ) / (β * γ * K)) +
      γ * (δ / γ) * (α * (γ * K - δ) / (β * γ * K)) = 0 := by
    field_simp [hγ]; ring
  exact ⟨(hasDerivAt_const t _).congr_deriv h1.symm, (hasDerivAt_const t _).congr_deriv h2.symm⟩

/-- Uniqueness of the positive equilibrium: any `(x, y)` with `0 < x`, `0 < y` where both
competitive Lotka--Volterra right-hand sides vanish equals `ODE.logisticLotkaVolterraEquil`. -/
theorem eq_logisticLotkaVolterraEquil_of_deriv_zero {α K β δ γ x y : ℝ}
    (hK : K ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (h₁ : α * (1 - x / K) * x - β * x * y = 0) (h₂ : -δ * y + γ * x * y = 0) :
    (x, y) = logisticLotkaVolterraEquil α K β δ γ := by
  have hx_eq : x = δ / γ := by
    have hfac : (-δ + γ * x) * y = 0 := by linarith
    have hlin : -δ + γ * x = 0 := (mul_eq_zero.mp hfac).resolve_right hy.ne'
    exact (eq_div_iff hγ).mpr (by linarith)
  have hy_eq : y = α * (γ * K - δ) / (β * γ * K) := by
    have hfac : (α * (1 - x / K) - β * y) * x = 0 := by linarith
    have hlin : α * (1 - x / K) - β * y = 0 := (mul_eq_zero.mp hfac).resolve_right hx.ne'
    rw [hx_eq] at hlin
    have hby : β * y = α * (1 - (δ / γ) / K) := by linarith
    have hmul : β * y = β * (α * (γ * K - δ) / (β * γ * K)) := by
      rw [hby]; field_simp [hK, hβ, hγ]
    exact mul_left_cancel₀ hβ hmul
  exact Prod.ext hx_eq hy_eq

end SolutionAndEquilibrium

/-! ### 2. Exponential Integral Representation and Positivity Preservation -/

section IntegralAndPositivity

/-- Exponential integral representation of the prey population `m₁` on `[0, ∞)`. -/
theorem logisticLotkaVolterra_fst_eq_exp_integral {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂) {t : ℝ} (ht : 0 ≤ t) :
    m₁ t = Real.exp (∫ u in (0 : ℝ)..t, (α * (1 - m₁ u / K) - β * m₂ u)) * m₁ 0 := by
  obtain ⟨hm₁_cont, hm₂_cont⟩ := isLogisticLotkaVolterraSol_continuousOn hsol
  let g : ℝ → ℝ := fun u ↦ α * (1 - m₁ u / K) - β * m₂ u
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuousOn_const.mul (continuousOn_const.sub (hm₁_cont.div_const K))).sub
      (continuousOn_const.mul hm₂_cont)
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt m₁ (g u • m₁ u) (Ici 0) u := fun u hu ↦ by
    have h := (hsol u hu).1.hasDerivWithinAt (s := Ici 0)
    refine h.congr_deriv ?_
    dsimp [g]; ring
  simpa only [smul_eq_mul] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    ordConnected_Ici hg_cont hd self_mem_Ici ht

/-- Exponential integral representation of the predator population `m₂` on `[0, ∞)`. -/
theorem logisticLotkaVolterra_snd_eq_exp_integral {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂) {t : ℝ} (ht : 0 ≤ t) :
    m₂ t = Real.exp (∫ u in (0 : ℝ)..t, (-δ + γ * m₁ u)) * m₂ 0 := by
  obtain ⟨hm₁_cont, _⟩ := isLogisticLotkaVolterraSol_continuousOn hsol
  let g : ℝ → ℝ := fun u ↦ -δ + γ * m₁ u
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul hm₁_cont)
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt m₂ (g u • m₂ u) (Ici 0) u := fun u hu ↦ by
    have h := (hsol u hu).2.hasDerivWithinAt (s := Ici 0)
    refine h.congr_deriv ?_
    dsimp [g]; ring
  simpa only [smul_eq_mul] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    ordConnected_Ici hg_cont hd self_mem_Ici ht

/-- **Positivity preservation**: any competitive (logistic) Lotka--Volterra solution starting with
strictly positive initial populations `0 < m₁ 0` and `0 < m₂ 0` remains strictly positive for all
`t ≥ 0`. -/
theorem pos_of_isLogisticLotkaVolterraSol {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂)
    (hm₁₀ : 0 < m₁ 0) (hm₂₀ : 0 < m₂ 0) :
    ∀ t ≥ 0, 0 < m₁ t ∧ 0 < m₂ t := fun t ht ↦ by
  rw [logisticLotkaVolterra_fst_eq_exp_integral hsol ht,
    logisticLotkaVolterra_snd_eq_exp_integral hsol ht]
  exact ⟨mul_pos (Real.exp_pos _) hm₁₀, mul_pos (Real.exp_pos _) hm₂₀⟩

end IntegralAndPositivity

/-! ### 3. Volterra--Goh Lyapunov Function and Uniform Bounds -/

section Lyapunov

/-- Volterra--Goh Lyapunov function for the competitive (logistic) Lotka--Volterra system:
`V(x, y) = γ * (x - x_* - x_* log (x / x_*)) + β * (y - y_* - y_* log (y / y_*))`. -/
noncomputable def logisticLVLyapunov (α K β δ γ x y : ℝ) : ℝ :=
  γ * (x - δ / γ - (δ / γ) * Real.log (x / (δ / γ))) +
    β * (y - α * (γ * K - δ) / (β * γ * K) -
      (α * (γ * K - δ) / (β * γ * K)) * Real.log (y / (α * (γ * K - δ) / (β * γ * K))))

/-- Defining equality for `ODE.logisticLVLyapunov`. -/
theorem logisticLVLyapunov_def (α K β δ γ : ℝ) :
    logisticLVLyapunov α K β δ γ = fun x y ↦
      γ * (x - δ / γ - (δ / γ) * Real.log (x / (δ / γ))) +
        β * (y - α * (γ * K - δ) / (β * γ * K) -
          (α * (γ * K - δ) / (β * γ * K)) *
            Real.log (y / (α * (γ * K - δ) / (β * γ * K)))) := rfl

@[simp, grind =]
theorem logisticLVLyapunov_apply (α K β δ γ x y : ℝ) :
    logisticLVLyapunov α K β δ γ x y =
      γ * (x - δ / γ - (δ / γ) * Real.log (x / (δ / γ))) +
        β * (y - α * (γ * K - δ) / (β * γ * K) -
          (α * (γ * K - δ) / (β * γ * K)) *
            Real.log (y / (α * (γ * K - δ) / (β * γ * K)))) := rfl

private lemma entropicGap_nonneg {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    0 ≤ x - a - a * Real.log (x / a) := by
  have hlog : Real.log (x / a) ≤ x / a - 1 := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have hmul : a * (x / a - 1 - Real.log (x / a)) = x - a - a * Real.log (x / a) := by
    field_simp [ha.ne']
  rw [← hmul]
  exact mul_nonneg ha.le (sub_nonneg.mpr hlog)

private lemma entropicGap_eq_zero_iff {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    x - a - a * Real.log (x / a) = 0 ↔ x = a := by
  constructor
  · intro h
    by_contra hne
    have hdiv : x / a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq ha.ne').mp h1)
    have hlt : Real.log (x / a) < x / a - 1 := Real.log_lt_sub_one_of_pos (div_pos hx ha) hdiv
    have hpos : 0 < a * (x / a - 1 - Real.log (x / a)) := mul_pos ha (sub_pos.mpr hlt)
    have hmul : a * (x / a - 1 - Real.log (x / a)) = x - a - a * Real.log (x / a) := by
      field_simp [ha.ne']
    linarith
  · rintro rfl
    rw [div_self ha.ne', Real.log_one, mul_zero, sub_self, sub_zero]

private lemma hasDerivAt_entropicGap {x : ℝ → ℝ} {x' a t : ℝ}
    (ha : 0 < a) (hx : HasDerivAt x x' t) (hxt : 0 < x t) :
    HasDerivAt (fun s ↦ x s - a - a * Real.log (x s / a)) (x' * (1 - a / x t)) t := by
  have hdiv : HasDerivAt (fun s ↦ x s / a) (x' / a) t := hx.div_const a
  have hlog := hdiv.log (div_pos hxt ha).ne'
  refine ((hx.sub_const a).sub (hlog.const_mul a)).congr_deriv ?_
  field_simp [ha.ne', hxt.ne']

private lemma hasDerivAt_logisticLVLyapunov_core {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ} {t : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hcoex : δ < γ * K)
    (h₁ : HasDerivAt m₁ (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t) t)
    (h₂ : HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t)
    (hm₁ : 0 < m₁ t) (hm₂ : 0 < m₂ t) :
    HasDerivAt (fun s ↦ logisticLVLyapunov α K β δ γ (m₁ s) (m₂ s))
      (-(α * γ / K) * (m₁ t - δ / γ) ^ 2) t := by
  have hx_pos : 0 < δ / γ := div_pos hδ hγ
  have hgk : 0 < γ * K - δ := sub_pos.mpr hcoex
  have hy_pos : 0 < α * (γ * K - δ) / (β * γ * K) := by positivity
  have hd1 := (hasDerivAt_entropicGap hx_pos h₁ hm₁).const_mul γ
  have hd2 := (hasDerivAt_entropicGap hy_pos h₂ hm₂).const_mul β
  refine (hd1.add hd2).congr_deriv ?_
  field_simp [hK.ne', hβ.ne', hγ.ne', hm₁.ne', hm₂.ne']
  ring

/-- Nonnegativity of `ODE.logisticLVLyapunov` on the positive orthant `(0, ∞) × (0, ∞)`. -/
theorem logisticLVLyapunov_nonneg {α K β δ γ x y : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hcoex : δ < γ * K) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ logisticLVLyapunov α K β δ γ x y := by
  have hx_pos : 0 < δ / γ := div_pos hδ hγ
  have hgk : 0 < γ * K - δ := sub_pos.mpr hcoex
  have hy_pos : 0 < α * (γ * K - δ) / (β * γ * K) := by positivity
  rw [logisticLVLyapunov_apply]
  exact add_nonneg (mul_nonneg hγ.le (entropicGap_nonneg hx hx_pos))
    (mul_nonneg hβ.le (entropicGap_nonneg hy hy_pos))

/-- Zero locus characterization of `ODE.logisticLVLyapunov`: on `(0, ∞) × (0, ∞)`,
`logisticLVLyapunov α K β δ γ x y = 0` iff `(x, y)` is the coexistence equilibrium. -/
theorem logisticLVLyapunov_eq_zero_iff {α K β δ γ x y : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hcoex : δ < γ * K) (hx : 0 < x) (hy : 0 < y) :
    logisticLVLyapunov α K β δ γ x y = 0 ↔
      x = δ / γ ∧ y = α * (γ * K - δ) / (β * γ * K) := by
  have hx_pos : 0 < δ / γ := div_pos hδ hγ
  have hgk : 0 < γ * K - δ := sub_pos.mpr hcoex
  have hy_pos : 0 < α * (γ * K - δ) / (β * γ * K) := by positivity
  have ht1 : 0 ≤ γ * (x - δ / γ - (δ / γ) * Real.log (x / (δ / γ))) :=
    mul_nonneg hγ.le (entropicGap_nonneg hx hx_pos)
  have ht2 : 0 ≤ β * (y - α * (γ * K - δ) / (β * γ * K) -
      (α * (γ * K - δ) / (β * γ * K)) * Real.log (y / (α * (γ * K - δ) / (β * γ * K)))) :=
    mul_nonneg hβ.le (entropicGap_nonneg hy hy_pos)
  rw [logisticLVLyapunov_apply, add_eq_zero_iff_of_nonneg ht1 ht2,
    mul_eq_zero, or_iff_right hγ.ne', mul_eq_zero, or_iff_right hβ.ne',
    entropicGap_eq_zero_iff hx hx_pos, entropicGap_eq_zero_iff hy hy_pos]

/-- Time derivative of `ODE.logisticLVLyapunov` along any positive competitive (logistic)
Lotka--Volterra solution at `t ≥ 0`:
`(V ∘ (m₁, m₂))'(t) = -(α * γ / K) * (m₁ t - δ / γ) ^ 2`. -/
theorem hasDerivAt_logisticLVLyapunov {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hcoex : δ < γ * K)
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (hm₁ : 0 < m₁ t) (hm₂ : 0 < m₂ t) :
    HasDerivAt (fun s ↦ logisticLVLyapunov α K β δ γ (m₁ s) (m₂ s))
      (-(α * γ / K) * (m₁ t - δ / γ) ^ 2) t :=
  hasDerivAt_logisticLVLyapunov_core hα hK hβ hδ hγ hcoex (hsol t ht).1 (hsol t ht).2 hm₁ hm₂

/-- Along any positive competitive (logistic) Lotka--Volterra solution, `t ↦ V(m₁ t, m₂ t)` is
antitone on `[0, ∞)`. -/
theorem antitoneOn_logisticLVLyapunov {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hcoex : δ < γ * K)
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂)
    (hm₁₀ : 0 < m₁ 0) (hm₂₀ : 0 < m₂ 0) :
    AntitoneOn (fun t ↦ logisticLVLyapunov α K β δ γ (m₁ t) (m₂ t)) (Set.Ici 0) := by
  have hpos := pos_of_isLogisticLotkaVolterraSol hsol hm₁₀ hm₂₀
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ -(α * γ / K) * (m₁ t - δ / γ) ^ 2) (convex_Ici 0) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_logisticLVLyapunov hα hK hβ hδ hγ hcoex hsol ht
      (hpos t ht).1 (hpos t ht).2).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : t ∈ Ici (0 : ℝ) := interior_subset ht
    exact (hasDerivAt_logisticLVLyapunov hα hK hβ hδ hγ hcoex hsol ht0
      (hpos t ht0).1 (hpos t ht0).2).hasDerivWithinAt
  · intro t _
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

private lemma bounds_of_sub_one_sub_log_le {u R : ℝ} (hu : 0 < u)
    (hle : u - 1 - Real.log u ≤ R) :
    Real.exp (-(R + 1)) ≤ u ∧ u ≤ 2 * (R + 1) := by
  have hlow : Real.exp (-(R + 1)) ≤ u := by
    rw [← Real.exp_log hu]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog_half : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hu)
  have hlog_u : Real.log u ≤ u / 2 := by
    have hmul : u = 2 * (u / 2) := by ring
    conv_lhs => rw [hmul]
    rw [Real.log_mul two_ne_zero (half_pos hu).ne']
    linarith
  exact ⟨hlow, by linarith⟩

private lemma bounds_of_logisticLVLyapunov_le {α K β δ γ x y B : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hcoex : δ < γ * K) (hx : 0 < x) (hy : 0 < y)
    (hV : logisticLVLyapunov α K β δ γ x y ≤ B) :
    let xStar := δ / γ
    let yStar := α * (γ * K - δ) / (β * γ * K)
    let R₁ := B / δ
    let R₂ := B / (β * yStar)
    xStar * Real.exp (-(R₁ + 1)) ≤ x ∧ x ≤ xStar * (2 * (R₁ + 1)) ∧
      yStar * Real.exp (-(R₂ + 1)) ≤ y ∧ y ≤ yStar * (2 * (R₂ + 1)) := by
  intro xStar yStar R₁ R₂
  have hxStar : 0 < xStar := div_pos hδ hγ
  have hgk : 0 < γ * K - δ := sub_pos.mpr hcoex
  have hyStar : 0 < yStar := by positivity
  have hgap1 : 0 ≤ γ * (x - xStar - xStar * Real.log (x / xStar)) :=
    mul_nonneg hγ.le (entropicGap_nonneg hx hxStar)
  have hgap2 : 0 ≤ β * (y - yStar - yStar * Real.log (y / yStar)) :=
    mul_nonneg hβ.le (entropicGap_nonneg hy hyStar)
  rw [logisticLVLyapunov_apply] at hV
  have hB1 : γ * (x - xStar - xStar * Real.log (x / xStar)) ≤ B := by
    dsimp only [xStar, yStar] at hgap1 hgap2 ⊢; linarith
  have hB2 : β * (y - yStar - yStar * Real.log (y / yStar)) ≤ B := by
    dsimp only [xStar, yStar] at hgap1 hgap2 ⊢; linarith
  have h1_le : x / xStar - 1 - Real.log (x / xStar) ≤ R₁ := by
    have hmul : γ * (x - xStar - xStar * Real.log (x / xStar)) =
        δ * (x / xStar - 1 - Real.log (x / xStar)) := by
      dsimp [xStar]; field_simp [hγ.ne']
    rw [hmul] at hB1
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have h2_le : y / yStar - 1 - Real.log (y / yStar) ≤ R₂ := by
    have hmul : β * (y - yStar - yStar * Real.log (y / yStar)) =
        (β * yStar) * (y / yStar - 1 - Real.log (y / yStar)) := by
      field_simp [hyStar.ne']
    rw [hmul] at hB2
    exact (le_div_iff₀ (mul_pos hβ hyStar)).mpr (by linarith)
  obtain ⟨h1_low, h1_up⟩ := bounds_of_sub_one_sub_log_le (div_pos hx hxStar) h1_le
  obtain ⟨h2_low, h2_up⟩ := bounds_of_sub_one_sub_log_le (div_pos hy hyStar) h2_le
  refine ⟨by rw [mul_comm]; exact (le_div_iff₀ hxStar).mp h1_low,
    by rw [mul_comm]; exact (div_le_iff₀ hxStar).mp h1_up,
    by rw [mul_comm]; exact (le_div_iff₀ hyStar).mp h2_low,
    by rw [mul_comm]; exact (div_le_iff₀ hyStar).mp h2_up⟩

/-- **Uniform positive bounds** for competitive (logistic) Lotka--Volterra solutions: every
solution with `0 < m₁ 0` and `0 < m₂ 0` remains in a compact positive rectangle
`[c₁, C₁] × [c₂, C₂]` with `0 < c₁ ≤ C₁` and `0 < c₂ ≤ C₂` for all `t ≥ 0`. -/
theorem exists_bounds_of_isLogisticLotkaVolterraSol {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hcoex : δ < γ * K)
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂)
    (hm₁₀ : 0 < m₁ 0) (hm₂₀ : 0 < m₂ 0) :
    ∃ c₁ C₁ c₂ C₂ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < c₂ ∧ c₂ ≤ C₂ ∧
      ∀ t ≥ 0, c₁ ≤ m₁ t ∧ m₁ t ≤ C₁ ∧ c₂ ≤ m₂ t ∧ m₂ t ≤ C₂ := by
  let xStar := δ / γ
  let yStar := α * (γ * K - δ) / (β * γ * K)
  let B := logisticLVLyapunov α K β δ γ (m₁ 0) (m₂ 0)
  have hxStar : 0 < xStar := div_pos hδ hγ
  have hgk : 0 < γ * K - δ := sub_pos.mpr hcoex
  have hyStar : 0 < yStar := by positivity
  have hB : 0 ≤ B := logisticLVLyapunov_nonneg hα hK hβ hδ hγ hcoex hm₁₀ hm₂₀
  let R₁ := B / δ
  let R₂ := B / (β * yStar)
  have hR₁ : 0 ≤ R₁ := by positivity
  have hR₂ : 0 ≤ R₂ := by positivity
  refine ⟨xStar * Real.exp (-(R₁ + 1)), xStar * (2 * (R₁ + 1)),
    yStar * Real.exp (-(R₂ + 1)), yStar * (2 * (R₂ + 1)),
    by positivity, ?_, by positivity, ?_, fun t ht ↦ ?_⟩
  · have hexp : Real.exp (-(R₁ + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) hxStar.le
  · have hexp : Real.exp (-(R₂ + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) hyStar.le
  · have hpos := pos_of_isLogisticLotkaVolterraSol hsol hm₁₀ hm₂₀ t ht
    have hV_le : logisticLVLyapunov α K β δ γ (m₁ t) (m₂ t) ≤ B :=
      antitoneOn_logisticLVLyapunov hα hK hβ hδ hγ hcoex hsol hm₁₀ hm₂₀ le_rfl ht ht
    exact bounds_of_logisticLVLyapunov_le hα hK hβ hδ hγ hcoex hpos.1 hpos.2 hV_le

end Lyapunov

/-! ### 4. Global Asymptotic Stability via Two-Step Barbalat's Lemma -/

section GlobalAsymptoticStability

private lemma uniformContinuousOn_of_hasDerivAt_bound {f f' : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t)
    (hbd : ∀ t ≥ (0 : ℝ), |f' t| ≤ M) :
    UniformContinuousOn f (Ici 0) := by
  have hLip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), |f t - f s| ≤ M * |t - s| :=
    fun s hs t ht ↦ by
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ (hf r hr).hasDerivWithinAt) (fun r hr ↦ hbd r hr) hs ht
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε / (M + 1), div_pos hε (by positivity), fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |f x - f y| ≤ M * |x - y| := hLip y hy x hx
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hxy.le hM
    _ < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Lyapunov stability** of the coexistence equilibrium for the competitive (logistic)
predator--prey Lotka--Volterra system: under `0 < α, K, β, δ, γ` and `δ < γ * K`, for every
`ε > 0` there exists `η > 0` such that any solution `(m₁, m₂)` on `[0, ∞)` with
`dist (m₁ 0, m₂ 0) (logisticLotkaVolterraEquil α K β δ γ) < η` remains strictly positive and
satisfies `dist (m₁ t, m₂ t) (logisticLotkaVolterraEquil α K β δ γ) < ε` for all `t ≥ 0`. -/
theorem stable_equil_of_isLogisticLotkaVolterraSol {α K β δ γ ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hcoex : δ < γ * K) (hε : 0 < ε) :
    ∃ η > 0, ∀ m₁ m₂ : ℝ → ℝ, IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂ →
      dist (m₁ 0, m₂ 0) (logisticLotkaVolterraEquil α K β δ γ) < η →
      ∀ t ≥ 0, (0 < m₁ t ∧ 0 < m₂ t) ∧
        dist (m₁ t, m₂ t) (logisticLotkaVolterraEquil α K β δ γ) < ε := by
  let eq : ℝ × ℝ := logisticLotkaVolterraEquil α K β δ γ
  have hxStar : 0 < eq.1 := logisticLotkaVolterraEquil_fst_pos hδ hγ
  have hyStar : 0 < eq.2 := logisticLotkaVolterraEquil_snd_pos hα hK hβ hγ hcoex
  let ε' : ℝ := min ε (min (eq.1 / 2) (eq.2 / 2))
  have hε' : 0 < ε' := lt_min hε (lt_min (half_pos hxStar) (half_pos hyStar))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_x : ε' ≤ eq.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_y : ε' ≤ eq.2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hpos_of_dist : ∀ p : ℝ × ℝ, dist p eq ≤ ε' → 0 < p.1 ∧ 0 < p.2 := fun p hp ↦ by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
    exact ⟨by linarith [(abs_le.mp ((le_max_left _ _).trans hp)).1],
      by linarith [(abs_le.mp ((le_max_right _ _).trans hp)).1]⟩
  let Vpair : ℝ × ℝ → ℝ := fun p ↦ logisticLVLyapunov α K β δ γ p.1 p.2
  have hV_contAt : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → ContinuousAt Vpair p := fun p hp1 hp2 ↦ by
    have hl1 : ContinuousAt (fun q : ℝ × ℝ ↦ Real.log (q.1 / (δ / γ))) p :=
      (continuous_fst.continuousAt.div_const _).log (div_pos hp1 (div_pos hδ hγ)).ne'
    have hl2 : ContinuousAt
        (fun q : ℝ × ℝ ↦ Real.log (q.2 / (α * (γ * K - δ) / (β * γ * K)))) p :=
      (continuous_snd.continuousAt.div_const _).log (div_pos hp2 hyStar).ne'
    exact (((continuous_fst.continuousAt.sub continuousAt_const).sub
      (hl1.const_mul _)).const_mul γ).add
      (((continuous_snd.continuousAt.sub continuousAt_const).sub (hl2.const_mul _)).const_mul β)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | dist p eq = ε'}
  have hS_sub : S ⊆ Icc (eq.1 - ε') (eq.1 + ε') ×ˢ Icc (eq.2 - ε') (eq.2 + ε') := fun p hp ↦ by
    have hle : dist p eq ≤ ε' := le_of_eq hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hle
    have h1 := abs_le.mp ((le_max_left _ _).trans hle)
    have h2 := abs_le.mp ((le_max_right _ _).trans hle)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hS_compact : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const) hS_sub
  have hS_ne : S.Nonempty := ⟨(eq.1 + ε', eq.2), by
    change dist (eq.1 + ε', eq.2) eq = ε'
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp [abs_of_pos hε', hε'.le]⟩
  obtain ⟨pMin, hpMin_S, hpMin_min⟩ := hS_compact.exists_isMinOn hS_ne fun p hp ↦
    (hV_contAt p (hpos_of_dist p (le_of_eq hp)).1
      (hpos_of_dist p (le_of_eq hp)).2).continuousWithinAt
  obtain ⟨hpMin1, hpMin2⟩ := hpos_of_dist pMin (le_of_eq hpMin_S)
  have hm_pos : 0 < Vpair pMin := by
    refine lt_of_le_of_ne
      (logisticLVLyapunov_nonneg hα hK hβ hδ hγ hcoex hpMin1 hpMin2) fun h0 ↦ ?_
    have heq := (logisticLVLyapunov_eq_zero_iff hα hK hβ hδ hγ hcoex hpMin1 hpMin2).mp h0.symm
    have hp_eq : pMin = eq := Prod.ext heq.1 heq.2
    have hdist0 : dist pMin eq = 0 := by rw [hp_eq, dist_self]
    linarith [show dist pMin eq = ε' from hpMin_S]
  have hV_eq : Vpair eq = 0 :=
    (logisticLVLyapunov_eq_zero_iff hα hK hβ hδ hγ hcoex hxStar hyStar).mpr ⟨rfl, rfl⟩
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    Metric.continuousAt_iff.mp (hV_contAt eq hxStar hyStar) (Vpair pMin) hm_pos
  refine ⟨min η₀ ε', lt_min hη₀_pos hε', fun m₁ m₂ hsol hinit t ht ↦ ?_⟩
  have hinit_ε' : dist (m₁ 0, m₂ 0) eq < ε' := hinit.trans_le (min_le_right _ _)
  obtain ⟨hm₁₀, hm₂₀⟩ := hpos_of_dist (m₁ 0, m₂ 0) hinit_ε'.le
  have hpos := pos_of_isLogisticLotkaVolterraSol hsol hm₁₀ hm₂₀
  refine ⟨hpos t ht, ?_⟩
  have hV0_lt : Vpair (m₁ 0, m₂ 0) < Vpair pMin := by
    have hd := hη₀ (hinit.trans_le (min_le_left _ _))
    rwa [hV_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (logisticLVLyapunov_nonneg hα hK hβ hδ hγ hcoex hm₁₀ hm₂₀)] at hd
  suffices hlt : dist (m₁ t, m₂ t) eq < ε' from hlt.trans_le hε'_le
  by_contra hge
  obtain ⟨hm₁_cont, hm₂_cont⟩ := isLogisticLotkaVolterraSol_continuousOn hsol
  have hd_cont : ContinuousOn (fun s ↦ dist (m₁ s, m₂ s) eq) (Icc 0 t) :=
    (continuous_id.dist continuous_const).comp_continuousOn
      ((hm₁_cont.mono Icc_subset_Ici_self).prodMk (hm₂_cont.mono Icc_subset_Ici_self))
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
    intermediate_value_Icc ht hd_cont ⟨hinit_ε'.le, not_lt.mp hge⟩
  have hm_le : Vpair pMin ≤ Vpair (m₁ t₁, m₂ t₁) := hpMin_min ht₁_eq
  have hVt₁_le : Vpair (m₁ t₁, m₂ t₁) ≤ Vpair (m₁ 0, m₂ 0) :=
    antitoneOn_logisticLVLyapunov hα hK hβ hδ hγ hcoex hsol hm₁₀ hm₂₀ le_rfl ht₁_mem.1 ht₁_mem.1
  linarith

/-- **Global asymptotic stability** of the coexistence equilibrium for the competitive (logistic)
predator--prey Lotka--Volterra system: under `0 < α, K, β, δ, γ` and `δ < γ * K`, every
solution with `0 < m₁ 0` and `0 < m₂ 0` converges to `ODE.logisticLotkaVolterraEquil α K β δ γ`
as `t → +∞`. -/
theorem tendsto_equil_of_isLogisticLotkaVolterraSol {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hcoex : δ < γ * K)
    (hsol : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂)
    (hm₁₀ : 0 < m₁ 0) (hm₂₀ : 0 < m₂ 0) :
    Tendsto m₁ atTop (𝓝 (δ / γ)) ∧
      Tendsto m₂ atTop (𝓝 (α * (γ * K - δ) / (β * γ * K))) := by
  obtain ⟨c₁, C₁, c₂, C₂, hc₁, hc₁C₁, hc₂, hc₂C₂, hbd⟩ :=
    exists_bounds_of_isLogisticLotkaVolterraSol hα hK hβ hδ hγ hcoex hsol hm₁₀ hm₂₀
  obtain ⟨hm₁_cont, hm₂_cont⟩ := isLogisticLotkaVolterraSol_continuousOn hsol
  have hpos := pos_of_isLogisticLotkaVolterraSol hsol hm₁₀ hm₂₀
  let xInf : ℝ := δ / γ
  let yInf : ℝ := α * (γ * K - δ) / (β * γ * K)
  have hC₁_pos : 0 < C₁ := hc₁.trans_le hc₁C₁
  have hC₂_pos : 0 < C₂ := hc₂.trans_le hc₂C₂
  have hxInf_pos : 0 < xInf := div_pos hδ hγ
  let V : ℝ → ℝ := fun t ↦ logisticLVLyapunov α K β δ γ (m₁ t) (m₂ t)
  let w : ℝ → ℝ := fun t ↦ (m₁ t - xInf) ^ 2
  have hw_cont : ContinuousOn w (Ici 0) := (hm₁_cont.sub continuousOn_const).pow 2
  have hm₁_abs : ∀ t ≥ 0, |m₁ t| ≤ C₁ := fun t ht ↦
    abs_le.mpr ⟨by linarith [(hbd t ht).1], (hbd t ht).2.1⟩
  have hm₂_abs : ∀ t ≥ 0, |m₂ t| ≤ C₂ := fun t ht ↦
    abs_le.mpr ⟨by linarith [(hbd t ht).2.2.1], (hbd t ht).2.2.2⟩
  let M₁ : ℝ := α * (1 + C₁ / K) * C₁ + β * C₁ * C₂
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hm₁'_abs : ∀ t ≥ 0, |α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t| ≤ M₁ := fun t ht ↦ by
    have h1 := hm₁_abs t ht; have h2 := hm₂_abs t ht
    have hsub : |1 - m₁ t / K| ≤ 1 + C₁ / K :=
      (abs_sub (1 : ℝ) (m₁ t / K)).trans (by rw [abs_one, abs_div, abs_of_pos hK]; gcongr)
    have htri := abs_sub (α * (1 - m₁ t / K) * m₁ t) (β * m₁ t * m₂ t)
    simp only [abs_mul, abs_of_pos hα, abs_of_pos hβ] at htri
    exact htri.trans (by dsimp only [M₁]; gcongr)
  let M₂ : ℝ := δ * C₂ + γ * C₁ * C₂
  have hm₂'_abs : ∀ t ≥ 0, |-δ * m₂ t + γ * m₁ t * m₂ t| ≤ M₂ := fun t ht ↦ by
    have h1 := hm₁_abs t ht; have h2 := hm₂_abs t ht
    have htri := abs_add_le (-δ * m₂ t) (γ * m₁ t * m₂ t)
    simp only [abs_mul, abs_neg, abs_of_pos hδ, abs_of_pos hγ] at htri
    exact htri.trans (by dsimp only [M₂]; gcongr)
  have hw_int : IntegrableOn w (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((K / (α * γ)) * V 0) 0
      (fun T ↦ ?_) tendsto_id (eventually_ge_atTop 0 |>.mono fun T hT ↦ ?_)
    · by_cases hT0 : 0 ≤ T
      · exact ((hw_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · dsimp only [id_eq]
        rw [Ioc_eq_empty (by linarith : ¬ (0 : ℝ) < T)]; exact integrableOn_empty
    · have hV_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt V (-(α * γ / K) * w t) t := fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        exact hasDerivAt_logisticLVLyapunov hα hK hβ hδ hγ hcoex hsol ht.1
          (hpos t ht.1).1 (hpos t ht.1).2
      have hV_int : IntervalIntegrable (fun t ↦ -(α * γ / K) * w t) volume 0 T :=
        ((continuousOn_const.mul hw_cont).mono
          (uIcc_of_le hT ▸ Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT
      have hftc : ∫ t in (0 : ℝ)..T, (-(α * γ / K) * w t) = V T - V 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hV_deriv hV_int
      have hVT_nn := logisticLVLyapunov_nonneg hα hK hβ hδ hγ hcoex (hpos T hT).1 (hpos T hT).2
      rw [intervalIntegral.integral_const_mul] at hftc
      have hle : (α * γ / K) * ∫ t in (0 : ℝ)..T, w t ≤ V 0 := by linarith
      have hmul_int : ∫ t in (0 : ℝ)..T, w t ≤ (K / (α * γ)) * V 0 := by
        calc ∫ t in (0 : ℝ)..T, w t = (K / (α * γ)) * ((α * γ / K) * ∫ t in (0 : ℝ)..T, w t) := by
              field_simp [hα.ne', hγ.ne', hK.ne']
          _ ≤ (K / (α * γ)) * V 0 := mul_le_mul_of_nonneg_left hle (by positivity)
      have hnorm_eq : ∫ t in (0 : ℝ)..T, ‖w t‖ = ∫ t in (0 : ℝ)..T, w t :=
        intervalIntegral.integral_congr fun t _ ↦ by simp [w, Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [id_eq]; rwa [hnorm_eq]
  have hw_uc : UniformContinuousOn w (Ici 0) := by
    let w' : ℝ → ℝ := fun t ↦ 2 * (m₁ t - xInf) * (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t)
    have hw_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt w (w' t) t := fun t ht ↦ by
      have hm1 := (hsol t ht).1
      rw [show w = fun s ↦ (m₁ s - xInf) * (m₁ s - xInf) from funext fun _ ↦ sq _]
      exact ((hm1.sub_const xInf).mul (hm1.sub_const xInf)).congr_deriv (by dsimp [w']; ring)
    have hw'_bd : ∀ t ≥ (0 : ℝ), |w' t| ≤ 2 * (C₁ + xInf) * M₁ := fun t ht ↦ by
      have hdiff : |m₁ t - xInf| ≤ C₁ + xInf :=
        (abs_sub _ _).trans (by rw [abs_of_pos hxInf_pos]; gcongr; exact hm₁_abs t ht)
      rw [show |w' t| = 2 * |m₁ t - xInf| * |α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t| by
        simp only [w', abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]]
      gcongr; exact hm₁'_abs t ht
    exact uniformContinuousOn_of_hasDerivAt_bound (by positivity) hw_deriv hw'_bd
  have hw_lim := tendsto_zero_of_integrableOn_of_uniformContinuousOn hw_int hw_uc
  have hm₁_lim : Tendsto m₁ atTop (𝓝 xInf) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (w t)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hw_lim
    rw [Real.sqrt_zero] at hsqrt; rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [w, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  let m₁' : ℝ → ℝ := fun t ↦ α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t
  have hm₁'_uc : UniformContinuousOn m₁' (Ici 0) := by
    let m₁'' : ℝ → ℝ := fun t ↦
      (α * (1 - 2 * m₁ t / K) - β * m₂ t) * m₁' t - β * m₁ t * (-δ * m₂ t + γ * m₁ t * m₂ t)
    have hm₁'_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt m₁' (m₁'' t) t := fun t ht ↦ by
      have h1 := (hsol t ht).1; have h2 := (hsol t ht).2
      refine (((((hasDerivAt_const t (1 : ℝ)).sub (h1.div_const K)).const_mul α).mul h1).sub
        ((h1.const_mul β).mul h2)).congr_deriv ?_
      dsimp [m₁', m₁'']; field_simp [hK.ne']; ring
    let M₁'' : ℝ := (α * (1 + 2 * C₁ / K) + β * C₂) * M₁ + β * C₁ * M₂
    have hm₁''_bd : ∀ t ≥ (0 : ℝ), |m₁'' t| ≤ M₁'' := fun t ht ↦ by
      have h1 := hm₁_abs t ht; have h2 := hm₂_abs t ht
      have hsub : |1 - 2 * m₁ t / K| ≤ 1 + 2 * C₁ / K :=
        (abs_sub (1 : ℝ) (2 * m₁ t / K)).trans (by
          rw [abs_one, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hK]; gcongr)
      have hcoef : |α * (1 - 2 * m₁ t / K) - β * m₂ t| ≤ α * (1 + 2 * C₁ / K) + β * C₂ := by
        have hc := abs_sub (α * (1 - 2 * m₁ t / K)) (β * m₂ t)
        simp only [abs_mul, abs_of_pos hα, abs_of_pos hβ] at hc; exact hc.trans (by gcongr)
      have htri := abs_sub ((α * (1 - 2 * m₁ t / K) - β * m₂ t) * m₁' t)
        (β * m₁ t * (-δ * m₂ t + γ * m₁ t * m₂ t))
      simp only [abs_mul, abs_of_pos hβ] at htri
      refine htri.trans (by
        dsimp only [M₁'']; gcongr
        · exact hm₁'_abs t ht
        · exact hm₂'_abs t ht)
    exact uniformContinuousOn_of_hasDerivAt_bound (by positivity) hm₁'_deriv hm₁''_bd
  have hm₁'_lim :=
    tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hm₁_lim (fun t ht ↦ (hsol t ht).1) hm₁'_uc
  have hm₂_lim : Tendsto m₂ atTop (𝓝 yInf) := by
    have hquot : Tendsto (fun t ↦ m₁' t / m₁ t) atTop (𝓝 (0 / xInf)) :=
      hm₁'_lim.div hm₁_lim hxInf_pos.ne'
    rw [zero_div] at hquot
    have hdiv := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hm₁_lim.div_const K)).const_mul α |>.sub hquot).div_const β
    have heq_lim : (α * (1 - xInf / K) - 0) / β = yInf := by
      dsimp [xInf, yInf]; field_simp [hK.ne', hβ.ne', hγ.ne']; ring
    rw [heq_lim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hm1_ne : m₁ t ≠ 0 := (hpos t ht).1.ne'
    dsimp [m₁']; field_simp [hm1_ne, hβ.ne']; ring
  exact ⟨hm₁_lim, hm₂_lim⟩

end GlobalAsymptoticStability

/-! ### 5. Global Existence and Uniqueness on `[0, ∞)` -/

section ExistenceAndUniqueness

private def clampReal (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampReal_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    clampReal a b t ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampReal_eq_self {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    clampReal a b t = t := by
  rw [clampReal, min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_clampReal_sub_le (a b t₁ t₂ : ℝ) :
    |clampReal a b t₁ - clampReal a b t₂| ≤ |t₁ - t₂| := by
  have h1 := abs_max_sub_max_le_max a (min b t₁) a (min b t₂)
  have h2 := abs_min_sub_min_le_max b t₁ b t₂
  simp only [sub_self, abs_zero] at h1 h2
  calc
    |clampReal a b t₁ - clampReal a b t₂| ≤ max 0 |min b t₁ - min b t₂| := h1
    _ = |min b t₁ - min b t₂| := max_eq_right (abs_nonneg _)
    _ ≤ max 0 |t₁ - t₂| := h2
    _ = |t₁ - t₂| := max_eq_right (abs_nonneg _)

private lemma abs_exp_clampReal_sub_le {a b : ℝ} (hab : a ≤ b) (t₁ t₂ : ℝ) :
    |Real.exp (clampReal a b t₁) - Real.exp (clampReal a b t₂)| ≤ Real.exp b * |t₁ - t₂| := by
  have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
    (f' := Real.exp) (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos u).le]
      exact Real.exp_le_exp.mpr hu.2)
    (clampReal_mem_Icc hab t₂) (clampReal_mem_Icc hab t₁)
  simp only [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_clampReal_sub_le a b t₁ t₂) (Real.exp_pos b).le)

private lemma eqOn_Icc_of_logisticLV_deriv {α K β δ γ T : ℝ} {m₁ m₂ n₁ n₂ : ℝ → ℝ}
    (hm : ∀ t ∈ Icc 0 T,
      HasDerivAt m₁ (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t) t ∧
        HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t)
    (hn : ∀ t ∈ Icc 0 T,
      HasDerivAt n₁ (α * (1 - n₁ t / K) * n₁ t - β * n₁ t * n₂ t) t ∧
        HasDerivAt n₂ (-δ * n₂ t + γ * n₁ t * n₂ t) t)
    (h0₁ : m₁ 0 = n₁ 0) (h0₂ : m₂ 0 = n₂ 0) :
    EqOn m₁ n₁ (Icc 0 T) ∧ EqOn m₂ n₂ (Icc 0 T) := by
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (α * (1 - p.1 / K) * p.1 - β * p.1 * p.2, -δ * p.2 + γ * p.1 * p.2)
  let M : ℝ → ℝ × ℝ := fun t ↦ (m₁ t, m₂ t)
  let N : ℝ → ℝ × ℝ := fun t ↦ (n₁ t, n₂ t)
  have hM_cont : ContinuousOn M (Icc 0 T) :=
    (ContinuousOn.prodMk (fun t ht ↦ (hm t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hm t ht).2.continuousAt.continuousWithinAt))
  have hN_cont : ContinuousOn N (Icc 0 T) :=
    (ContinuousOn.prodMk (fun t ht ↦ (hn t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hn t ht).2.continuousAt.continuousWithinAt))
  obtain ⟨Rm, hRm⟩ := (isCompact_Icc.image_of_continuousOn hM_cont.norm).bddAbove
  obtain ⟨Rn, hRn⟩ := (isCompact_Icc.image_of_continuousOn hN_cont.norm).bddAbove
  let R : ℝ := max (max Rm Rn) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hM_mem : ∀ t ∈ Ico 0 T, M t ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hRm ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hN_mem : ∀ t ∈ Ico 0 T, N t ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hRn ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  let Lval : ℝ := max (|α| + 2 * R * |α / K| + 2 * R * |β|) (|δ| + 2 * R * |γ|)
  have hLval : 0 ≤ Lval := by positivity
  let L : ℝ≥0 := ⟨Lval, hLval⟩
  have hv_lip : LipschitzOnWith L v (Metric.closedBall (0 : ℝ × ℝ) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp hq
    have hp1 : |p.1| ≤ R := (Real.norm_eq_abs p.1).symm ▸ (le_max_left _ _).trans hp
    have hp2 : |p.2| ≤ R := (Real.norm_eq_abs p.2).symm ▸ (le_max_right _ _).trans hp
    have hq1 : |q.1| ≤ R := (Real.norm_eq_abs q.1).symm ▸ (le_max_left _ _).trans hq
    have hq2 : |q.2| ≤ R := (Real.norm_eq_abs q.2).symm ▸ (le_max_right _ _).trans hq
    have hdp1 : |p.1 - q.1| ≤ dist p q := Real.dist_eq p.1 q.1 ▸ le_max_left _ _
    have hdp2 : |p.2 - q.2| ≤ dist p q := Real.dist_eq p.2 q.2 ▸ le_max_right _ _
    have hmul : ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁| ≤ R → |b₂| ≤ R →
        |a₁ - a₂| ≤ dist p q → |b₁ - b₂| ≤ dist p q →
        |a₁ * b₁ - a₂ * b₂| ≤ 2 * R * dist p q := fun a₁ a₂ b₁ b₂ ha hb hda hdb ↦ by
      have hid : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + b₂ * (a₁ - a₂) := by ring
      have htri := hid ▸ abs_add_le (a₁ * (b₁ - b₂)) (b₂ * (a₁ - a₂))
      simp only [abs_mul] at htri
      nlinarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂), dist_nonneg (x := p) (y := q)]
    have hsq := hmul p.1 q.1 p.1 q.1 hp1 hq1 hdp1 hdp1
    have hpr := hmul p.1 q.1 p.2 q.2 hp1 hq2 hdp1 hdp2
    have h1 : dist (v p).1 (v q).1 ≤ Lval * dist p q := by
      rw [Real.dist_eq]
      have hd : (v p).1 - (v q).1 = α * (p.1 - q.1) - (α / K) * (p.1 * p.1 - q.1 * q.1) -
          β * (p.1 * p.2 - q.1 * q.2) := by dsimp [v]; ring
      have htri := (hd ▸ abs_sub (α * (p.1 - q.1) - (α / K) * (p.1 * p.1 - q.1 * q.1))
        (β * (p.1 * p.2 - q.1 * q.2))).trans (add_le_add (abs_sub _ _) le_rfl)
      simp only [abs_mul] at htri
      have hle : |(v p).1 - (v q).1| ≤ (|α| + 2 * R * |α / K| + 2 * R * |β|) * dist p q := by
        nlinarith [abs_nonneg α, abs_nonneg (α / K), abs_nonneg β]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    have h2 : dist (v p).2 (v q).2 ≤ Lval * dist p q := by
      rw [Real.dist_eq]
      have hd : (v p).2 - (v q).2 = -δ * (p.2 - q.2) + γ * (p.1 * p.2 - q.1 * q.2) := by
        dsimp [v]; ring
      have htri := hd ▸ abs_add_le (-δ * (p.2 - q.2)) (γ * (p.1 * p.2 - q.1 * q.2))
      simp only [abs_mul, abs_neg] at htri
      have hle : |(v p).2 - (v q).2| ≤ (|δ| + 2 * R * |γ|) * dist p q := by
        nlinarith [abs_nonneg δ, abs_nonneg γ]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    rw [Prod.dist_eq]; exact max_le h1 h2
  have heq : EqOn M N (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hv_lip) hM_cont
      (fun t ht ↦ ((hm t (Ico_subset_Icc_self ht)).1.prodMk
        (hm t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt) hM_mem hN_cont
      (fun t ht ↦ ((hn t (Ico_subset_Icc_self ht)).1.prodMk
        (hn t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt) hN_mem
      (Prod.ext h0₁ h0₂)
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

private lemma le_of_continuous_Ico {f : ℝ → ℝ} {a t : ℝ}
    (hf : Continuous f) (ht : 0 < t) (h : ∀ s ∈ Ico 0 t, a ≤ f s) : a ≤ f t := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt))
  let s : ℝ := max 0 (t - r / 2)
  have hs_mem : s ∈ Ico 0 t := ⟨le_max_left _ _, max_lt ht (by linarith)⟩
  have hs_ball : s ∈ Metric.ball t r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
    linarith [le_max_right (0 : ℝ) (t - r / 2)]
  linarith [h s hs_mem, show f s < a from hr hs_ball]

private lemma mem_Icc_of_continuous_Ico {f : ℝ → ℝ} {a b t : ℝ}
    (hf : Continuous f) (ht : 0 < t) (h : ∀ s ∈ Ico 0 t, f s ∈ Icc a b) :
    f t ∈ Icc a b :=
  ⟨le_of_continuous_Ico hf ht fun s hs ↦ (h s hs).1,
    neg_le_neg_iff.mp (le_of_continuous_Ico (f := fun x ↦ -f x) hf.neg ht
      fun s hs ↦ neg_le_neg (h s hs).2)⟩

private lemma deriv_nonneg_of_isMaxOn_Icc {f : ℝ → ℝ} {d tStar tm : ℝ}
    (htm_mem : tm ∈ Icc 0 tStar) (htm_pos : 0 < tm)
    (hmax : ∀ s ∈ Icc 0 tStar, f s ≤ f tm) (hd : HasDerivAt f d tm) : 0 ≤ d := by
  by_contra hd_neg
  push Not at hd_neg
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hd).bound (show 0 < -d / 2 by linarith))
  let s : ℝ := max (tm / 2) (tm - r / 2)
  have hs_lt : s < tm := max_lt (half_lt_self htm_pos) (by linarith)
  have hs_ball : s ∈ Metric.ball tm r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    linarith [le_max_right (tm / 2) (tm - r / 2)]
  have hbound : ‖f s - f tm - (s - tm) • d‖ ≤ (-d / 2) * ‖s - tm‖ := hr hs_ball
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_of_neg (sub_neg.mpr hs_lt)] at hbound
  nlinarith [(abs_le.mp hbound).1,
    hmax s ⟨(lt_max_of_lt_left (half_pos htm_pos)).le, hs_lt.le.trans htm_mem.2⟩]

private lemma exists_logisticLV_on_Icc {α K β δ γ x₀ y₀ T : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hT : 0 < T) :
    ∃ m₁ m₂ : ℝ → ℝ, m₁ 0 = x₀ ∧ m₂ 0 = y₀ ∧
      ∀ t ∈ Icc 0 T,
        HasDerivAt m₁ (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t) t ∧
          HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t := by
  let M₁ : ℝ := max x₀ K
  have hM₁_pos : 0 < M₁ := lt_max_of_lt_left hx₀
  have hx₀_le_M₁ : x₀ ≤ M₁ := le_max_left _ _
  have hK_le_M₁ : K ≤ M₁ := le_max_right _ _
  let M₂ : ℝ := y₀ * Real.exp (γ * M₁ * T)
  have hM₂_pos : 0 < M₂ := by positivity
  have hy₀_le_M₂ : y₀ ≤ M₂ := le_mul_of_one_le_right hy₀.le (Real.one_le_exp (by positivity))
  let rate₁ : ℝ := (α / K) * M₁ + β * M₂
  have hrate₁_pos : 0 < rate₁ := by positivity
  let c₁ : ℝ := x₀ * Real.exp (-(rate₁ * T))
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le_x₀ : c₁ ≤ x₀ :=
    mul_le_of_le_one_right hx₀.le (Real.exp_le_one_iff.mpr (by nlinarith))
  let c₂ : ℝ := y₀ * Real.exp (-(δ * T))
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_le_y₀ : c₂ ≤ y₀ :=
    mul_le_of_le_one_right hy₀.le (Real.exp_le_one_iff.mpr (by nlinarith))
  let uMin : ℝ := Real.log c₁ - 1
  let uMax : ℝ := Real.log M₁ + 1
  let vMin : ℝ := Real.log c₂ - 1
  let vMax : ℝ := Real.log M₂ + 1
  have hu_le : uMin ≤ uMax := by linarith [Real.log_le_log hc₁_pos (hc₁_le_x₀.trans hx₀_le_M₁)]
  have hv_le : vMin ≤ vMax := by linarith [Real.log_le_log hc₂_pos (hc₂_le_y₀.trans hy₀_le_M₂)]
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (α * (1 - Real.exp (clampReal uMin uMax p.1) / K) - β * Real.exp (clampReal vMin vMax p.2),
      -δ + γ * Real.exp (clampReal uMin uMax p.1))
  let Lval : ℝ := max (α / K * Real.exp uMax + β * Real.exp vMax) (γ * Real.exp uMax)
  have hLval : 0 ≤ Lval := by positivity
  let L : ℝ≥0 := ⟨Lval, hLval⟩
  have hLip : LipschitzWith L F := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    have hfst : |p.1 - q.1| ≤ dist p q := Real.dist_eq p.1 q.1 ▸ le_max_left _ _
    have hsnd : |p.2 - q.2| ≤ dist p q := Real.dist_eq p.2 q.2 ▸ le_max_right _ _
    have hdu := (abs_exp_clampReal_sub_le hu_le p.1 q.1).trans
      (mul_le_mul_of_nonneg_left hfst (Real.exp_pos uMax).le)
    have hdv := (abs_exp_clampReal_sub_le hv_le p.2 q.2).trans
      (mul_le_mul_of_nonneg_left hsnd (Real.exp_pos vMax).le)
    have h1 : dist (F p).1 (F q).1 ≤ Lval * dist p q := by
      rw [Real.dist_eq]
      have hd : (F p).1 - (F q).1 =
          -(α / K) * (Real.exp (clampReal uMin uMax p.1) - Real.exp (clampReal uMin uMax q.1)) -
            β * (Real.exp (clampReal vMin vMax p.2) - Real.exp (clampReal vMin vMax q.2)) := by
        dsimp [F]; ring
      have htri := hd ▸ abs_sub
        (-(α / K) * (Real.exp (clampReal uMin uMax p.1) - Real.exp (clampReal uMin uMax q.1)))
        (β * (Real.exp (clampReal vMin vMax p.2) - Real.exp (clampReal vMin vMax q.2)))
      simp only [abs_mul, abs_neg, abs_of_pos (div_pos hα hK), abs_of_pos hβ] at htri
      have hle : |(F p).1 - (F q).1| ≤ (α / K * Real.exp uMax + β * Real.exp vMax) * dist p q := by
        nlinarith [div_pos hα hK]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    have h2 : dist (F p).2 (F q).2 ≤ Lval * dist p q := by
      rw [Real.dist_eq]
      have hd : (F p).2 - (F q).2 =
          γ * (Real.exp (clampReal uMin uMax p.1) - Real.exp (clampReal uMin uMax q.1)) := by
        dsimp [F]; ring
      rw [hd, abs_mul, abs_of_pos hγ]
      exact (by nlinarith : γ * |Real.exp (clampReal uMin uMax p.1) -
          Real.exp (clampReal uMin uMax q.1)| ≤ (γ * Real.exp uMax) * dist p q).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    rw [Prod.dist_eq]; exact max_le h1 h2
  let z : ℝ → ℝ × ℝ := ODE.globalSolution F hLip (Real.log x₀, Real.log y₀)
  let m₁ : ℝ → ℝ := fun t ↦ Real.exp (z t).1
  let m₂ : ℝ → ℝ := fun t ↦ Real.exp (z t).2
  have hz_cont : Continuous z := ODE.continuous_globalSolution_apply F hLip _
  have hm_deriv_of_mem : ∀ t, (z t).1 ∈ Icc uMin uMax → (z t).2 ∈ Icc vMin vMax →
      HasDerivAt m₁ (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t) t ∧
        HasDerivAt m₂ (-δ * m₂ t + γ * m₁ t * m₂ t) t := fun t hu hv ↦ by
    have hz := ODE.hasDerivAt_globalSolution F hLip (Real.log x₀, Real.log y₀) t
    have hz1 : HasDerivAt (fun s ↦ (z s).1) (F (z t)).1 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hz
    have hz2 : HasDerivAt (fun s ↦ (z s).2) (F (z t)).2 t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t hz
    refine ⟨(hz1.exp).congr_deriv ?_, (hz2.exp).congr_deriv ?_⟩
    · dsimp [F, m₁, m₂]
      rw [clampReal_eq_self hu, clampReal_eq_self hv]
      ring
    · dsimp [F, m₁, m₂]
      rw [clampReal_eq_self hu]
      ring
  have htrap : ∀ t ∈ Icc 0 T, (z t).1 ∈ Ioo uMin uMax ∧ (z t).2 ∈ Ioo vMin vMax :=
    fun t ht_Icc ↦ by
      by_contra hnot
      let Ubox : Set (ℝ × ℝ) := Ioo uMin uMax ×ˢ Ioo vMin vMax
      have hUbox_open : IsOpen Ubox := isOpen_Ioo.prod isOpen_Ioo
      let S : Set ℝ := {s ∈ Icc 0 T | z s ∉ Ubox}
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (hUbox_open.isClosed_compl.preimage hz_cont)
      have hS_ne : S.Nonempty := ⟨t, ht_Icc, hnot⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
      let tStar := sInf S
      have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hz0 : z 0 = (Real.log x₀, Real.log y₀) := ODE.globalSolution_zero F hLip _
      have h0_in : z 0 ∈ Ubox := by
        rw [hz0]
        exact ⟨⟨by linarith [Real.log_le_log hc₁_pos hc₁_le_x₀],
            by linarith [Real.log_le_log hx₀ hx₀_le_M₁]⟩,
          ⟨by linarith [Real.log_le_log hc₂_pos hc₂_le_y₀],
            by linarith [Real.log_le_log hy₀ hy₀_le_M₂]⟩⟩
      have htStar_pos : 0 < tStar :=
        lt_of_le_of_ne htStar_mem.1.1 (fun h ↦ htStar_mem.2 (h ▸ h0_in))
      have htStar_le_T : tStar ≤ T := htStar_mem.1.2
      have hlt_in : ∀ s ∈ Ico 0 tStar, z s ∈ Ubox := fun s hs ↦ by
        by_contra hnout
        exact (not_le_of_gt hs.2)
          (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htStar_le_T⟩, hnout⟩)
      have hIcc_box : ∀ s ∈ Icc 0 tStar,
          (z s).1 ∈ Icc uMin uMax ∧ (z s).2 ∈ Icc vMin vMax := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact ⟨mem_Icc_of_continuous_Ico hz_cont.fst htStar_pos
              (fun r hr ↦ Ioo_subset_Icc_self (hlt_in r hr).1),
            mem_Icc_of_continuous_Ico hz_cont.snd htStar_pos
              (fun r hr ↦ Ioo_subset_Icc_self (hlt_in r hr).2)⟩
        · exact ⟨Ioo_subset_Icc_self (hlt_in s ⟨hs.1, hlt⟩).1,
            Ioo_subset_Icc_self (hlt_in s ⟨hs.1, hlt⟩).2⟩
      have hderiv_Icc : ∀ s ∈ Icc 0 tStar,
          HasDerivAt m₁ (α * (1 - m₁ s / K) * m₁ s - β * m₁ s * m₂ s) s ∧
            HasDerivAt m₂ (-δ * m₂ s + γ * m₁ s * m₂ s) s :=
        fun s hs ↦ hm_deriv_of_mem s (hIcc_box s hs).1 (hIcc_box s hs).2
      have hm₁_cont : Continuous m₁ := Real.continuous_exp.comp hz_cont.fst
      have hm₂_cont : Continuous m₂ := Real.continuous_exp.comp hz_cont.snd
      have hm₁_zero : m₁ 0 = x₀ := by dsimp [m₁]; rw [hz0, Real.exp_log hx₀]
      have hm₂_zero : m₂ 0 = y₀ := by dsimp [m₂]; rw [hz0, Real.exp_log hy₀]
      obtain ⟨tm, htm_mem, htm_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, htStar_pos.le⟩ hm₁_cont.continuousOn
      have hm₁_le_M₁ : ∀ s ∈ Icc 0 tStar, m₁ s ≤ M₁ := by
        have htm_le : m₁ tm ≤ M₁ := by
          by_contra hgt
          push Not at hgt
          have htm_pos : 0 < tm := lt_of_le_of_ne htm_mem.1 fun h0 ↦ by
            rw [← h0, hm₁_zero] at hgt; linarith
          have hd0 := deriv_nonneg_of_isMaxOn_Icc htm_mem htm_pos htm_max
            (hderiv_Icc tm htm_mem).1
          have hdiv : 1 < m₁ tm / K := (one_lt_div hK).mpr (hK_le_M₁.trans_lt hgt)
          have hneg1 : α * (1 - m₁ tm / K) * m₁ tm < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (by linarith)) (Real.exp_pos _)
          have hpos2 : 0 < β * m₁ tm * m₂ tm :=
            mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
          linarith
        exact fun s hs ↦ (htm_max hs).trans htm_le
      let g₂ : ℝ → ℝ := fun u ↦ -δ + γ * m₁ u
      have hg₂_cont : Continuous g₂ := continuous_const.add (continuous_const.mul hm₁_cont)
      have hm₂_exp : ∀ s ∈ Icc 0 tStar, m₂ s = Real.exp (∫ u in (0 : ℝ)..s, g₂ u) * y₀ :=
        fun s hs ↦ by
          have hd : ∀ u ∈ Icc 0 tStar, HasDerivWithinAt m₂ (g₂ u • m₂ u) (Icc 0 tStar) u :=
            fun u hu ↦ (hderiv_Icc u hu).2.hasDerivWithinAt.congr_deriv (by dsimp [g₂]; ring)
          have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
            ordConnected_Icc hg₂_cont.continuousOn hd ⟨le_rfl, htStar_pos.le⟩ hs
          simpa only [smul_eq_mul, hm₂_zero] using h
      have hm₂_le_M₂ : ∀ s ∈ Icc 0 tStar, m₂ s ≤ M₂ := fun s hs ↦ by
        rw [hm₂_exp s hs, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hy₀.le
        have hint : (∫ u in (0 : ℝ)..s, g₂ u) ≤ ∫ _ in (0 : ℝ)..s, (γ * M₁) :=
          intervalIntegral.integral_mono_on hs.1 (hg₂_cont.intervalIntegrable 0 s)
            intervalIntegrable_const fun u hu ↦ by
              dsimp [g₂]
              linarith [mul_le_mul_of_nonneg_left
                (hm₁_le_M₁ u ⟨hu.1, hu.2.trans hs.2⟩) hγ.le]
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
        have hs_T : s * (γ * M₁) ≤ T * (γ * M₁) :=
          mul_le_mul_of_nonneg_right (hs.2.trans htStar_le_T) (mul_pos hγ hM₁_pos).le
        linarith
      have hc₂_le_m₂ : c₂ ≤ m₂ tStar := by
        rw [hm₂_exp tStar ⟨htStar_pos.le, le_rfl⟩, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hy₀.le
        have hint : (∫ _ in (0 : ℝ)..tStar, (-δ)) ≤ ∫ u in (0 : ℝ)..tStar, g₂ u :=
          intervalIntegral.integral_mono_on htStar_pos.le intervalIntegrable_const
            (hg₂_cont.intervalIntegrable 0 tStar) fun u _ ↦ by
              dsimp [g₂]; linarith [mul_pos hγ (Real.exp_pos (z u).1)]
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
        nlinarith
      let g₁ : ℝ → ℝ := fun u ↦ α * (1 - m₁ u / K) - β * m₂ u
      have hg₁_cont : Continuous g₁ :=
        (continuous_const.mul (continuous_const.sub (hm₁_cont.div_const K))).sub
          (continuous_const.mul hm₂_cont)
      have hc₁_le_m₁ : c₁ ≤ m₁ tStar := by
        have hd : ∀ u ∈ Icc 0 tStar, HasDerivWithinAt m₁ (g₁ u • m₁ u) (Icc 0 tStar) u :=
          fun u hu ↦ (hderiv_Icc u hu).1.hasDerivWithinAt.congr_deriv (by dsimp [g₁]; ring)
        have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
          hg₁_cont.continuousOn hd ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩
        rw [smul_eq_mul, hm₁_zero, mul_comm] at h; rw [h]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx₀.le
        have hint : (∫ _ in (0 : ℝ)..tStar, (-rate₁)) ≤ ∫ u in (0 : ℝ)..tStar, g₁ u :=
          intervalIntegral.integral_mono_on htStar_pos.le intervalIntegrable_const
            (hg₁_cont.intervalIntegrable 0 tStar) fun u hu ↦ by
              have h1 := mul_le_mul_of_nonneg_left (hm₁_le_M₁ u hu) (div_pos hα hK).le
              have h2 := mul_le_mul_of_nonneg_left (hm₂_le_M₂ u hu) hβ.le
              have hrew : g₁ u = α - (α / K) * m₁ u - β * m₂ u := by dsimp [g₁]; ring
              rw [hrew]; dsimp [rate₁]; linarith
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
        nlinarith
      have hu_in : (z tStar).1 ∈ Ioo uMin uMax := ⟨by
        linarith [show Real.log c₁ ≤ (z tStar).1 by
          simpa [m₁, Real.log_exp] using Real.log_le_log hc₁_pos hc₁_le_m₁], by
        linarith [show (z tStar).1 ≤ Real.log M₁ by
          simpa [m₁, Real.log_exp] using
            Real.log_le_log (Real.exp_pos _) (hm₁_le_M₁ tStar ⟨htStar_pos.le, le_rfl⟩)]⟩
      have hv_in : (z tStar).2 ∈ Ioo vMin vMax := ⟨by
        linarith [show Real.log c₂ ≤ (z tStar).2 by
          simpa [m₂, Real.log_exp] using Real.log_le_log hc₂_pos hc₂_le_m₂], by
        linarith [show (z tStar).2 ≤ Real.log M₂ by
          simpa [m₂, Real.log_exp] using
            Real.log_le_log (Real.exp_pos _) (hm₂_le_M₂ tStar ⟨htStar_pos.le, le_rfl⟩)]⟩
      exact htStar_mem.2 ⟨hu_in, hv_in⟩
  refine ⟨m₁, m₂, ?_, ?_, fun t ht ↦ ?_⟩
  · simp [m₁, z, ODE.globalSolution_zero, Real.exp_log hx₀]
  · simp [m₂, z, ODE.globalSolution_zero, Real.exp_log hy₀]
  · have hbox := htrap t ht
    exact hm_deriv_of_mem t (Ioo_subset_Icc_self hbox.1) (Ioo_subset_Icc_self hbox.2)

/-- **Global forward existence** on `[0, ∞)` for the competitive (logistic) Lotka--Volterra
system from any strictly positive initial state `(x₀, y₀)` when `0 < α, K, β, δ, γ` (without
requiring `δ < γ * K`), via finite-horizon a priori bounds, clamped logarithmic coordinates,
`ODE.globalSolution`, and uniqueness gluing. -/
theorem exists_isLogisticLotkaVolterraSol {α K β δ γ x₀ y₀ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    ∃ m₁ m₂ : ℝ → ℝ, m₁ 0 = x₀ ∧ m₂ 0 = y₀ ∧
      IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂ := by
  choose f₁ f₂ hf₁₀ hf₂₀ hf_sol using fun n : ℕ ↦
    exists_logisticLV_on_Icc hα hK hβ hδ hγ hx₀ hy₀ (show (0 : ℝ) < (n : ℝ) + 2 by positivity)
  have hf_agree : ∀ (k m : ℕ) {s : ℝ},
      s ∈ Icc 0 (min ((k : ℝ) + 2) ((m : ℝ) + 2)) →
      f₁ k s = f₁ m s ∧ f₂ k s = f₂ m s := fun k m {s} hs ↦ by
    have hk := fun r (hr : r ∈ Icc 0 (min ((k : ℝ) + 2) ((m : ℝ) + 2))) ↦
      hf_sol k r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    have hm := fun r (hr : r ∈ Icc 0 (min ((k : ℝ) + 2) ((m : ℝ) + 2))) ↦
      hf_sol m r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    have heq := eqOn_Icc_of_logisticLV_deriv hk hm
      ((hf₁₀ k).trans (hf₁₀ m).symm) ((hf₂₀ k).trans (hf₂₀ m).symm)
    exact ⟨heq.1 hs, heq.2 hs⟩
  let m₁ : ℝ → ℝ := fun t ↦ if t ≤ 1 then f₁ 0 t else f₁ ⌊t⌋₊ t
  let m₂ : ℝ → ℝ := fun t ↦ if t ≤ 1 then f₂ 0 t else f₂ ⌊t⌋₊ t
  refine ⟨m₁, m₂, by simp [m₁, hf₁₀ 0], by simp [m₂, hf₂₀ 0], fun t ht ↦ ?_⟩
  by_cases ht1 : t < 1
  · have hev₁ : m₁ =ᶠ[𝓝 t] f₁ 0 := by
      filter_upwards [Iio_mem_nhds ht1] with s hs using by simp [m₁, le_of_lt hs]
    have hev₂ : m₂ =ᶠ[𝓝 t] f₂ 0 := by
      filter_upwards [Iio_mem_nhds ht1] with s hs using by simp [m₂, le_of_lt hs]
    have h0 := hf_sol 0 t ⟨ht, by norm_num; linarith⟩
    rw [hev₁.eq_of_nhds, hev₂.eq_of_nhds]
    exact ⟨h0.1.congr_of_eventuallyEq hev₁, h0.2.congr_of_eventuallyEq hev₂⟩
  · push Not at ht1
    let N : ℕ := ⌊t⌋₊ + 1
    have ht_lt_N : t < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one t
    have hmem_nhds : Ioo (0 : ℝ) (N : ℝ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) ht_lt_N
    have heq_on : ∀ s ∈ Ioo (0 : ℝ) (N : ℝ), m₁ s = f₁ N s ∧ m₂ s = f₂ N s := fun s hs ↦ by
      by_cases hs1 : s ≤ 1
      · simp only [m₁, m₂, hs1, ↓reduceIte]
        exact hf_agree 0 N ⟨hs.1.le, le_min (by norm_num; linarith) (by linarith [hs.2])⟩
      · simp only [m₁, m₂, hs1, ↓reduceIte]
        exact hf_agree ⌊s⌋₊ N ⟨hs.1.le,
          le_min (by linarith [Nat.lt_floor_add_one s]) (by linarith [hs.2])⟩
    have hev₁ : m₁ =ᶠ[𝓝 t] f₁ N := by
      filter_upwards [hmem_nhds] with s hs using (heq_on s hs).1
    have hev₂ : m₂ =ᶠ[𝓝 t] f₂ N := by
      filter_upwards [hmem_nhds] with s hs using (heq_on s hs).2
    have hN := hf_sol N t ⟨ht, by linarith⟩
    rw [hev₁.eq_of_nhds, hev₂.eq_of_nhds]
    exact ⟨hN.1.congr_of_eventuallyEq hev₁, hN.2.congr_of_eventuallyEq hev₂⟩

/-- **Uniqueness on `[0, ∞)`** for competitive (logistic) Lotka--Volterra solutions with identical
initial data `(m₁ 0, m₂ 0) = (n₁ 0, n₂ 0)`. -/
theorem eqOn_of_isLogisticLotkaVolterraSol {α K β δ γ : ℝ} {m₁ m₂ n₁ n₂ : ℝ → ℝ}
    (hm : IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂)
    (hn : IsLogisticLotkaVolterraSol α K β δ γ n₁ n₂)
    (h0₁ : m₁ 0 = n₁ 0) (h0₂ : m₂ 0 = n₂ 0) :
    Set.EqOn m₁ n₁ (Set.Ici 0) ∧ Set.EqOn m₂ n₂ (Set.Ici 0) := by
  have heq : ∀ T ≥ (0 : ℝ), EqOn m₁ n₁ (Icc 0 T) ∧ EqOn m₂ n₂ (Icc 0 T) := fun T _ ↦
    eqOn_Icc_of_logisticLV_deriv (fun t ht ↦ hm t ht.1) (fun t ht ↦ hn t ht.1) h0₁ h0₂
  exact ⟨fun t ht ↦ (heq t ht).1 ⟨ht, le_rfl⟩, fun t ht ↦ (heq t ht).2 ⟨ht, le_rfl⟩⟩

end ExistenceAndUniqueness

/-! ### 6. Concrete Coexistence Witness -/

section Witness

/-- Concrete coexistence witness for the competitive (logistic) Lotka--Volterra system:
with `α = 1`, `K = 10`, `β = 1/2`, `δ = 1/2`, `γ = 3/20` and initial condition `(4, 3)`, a
positive global solution exists on `[0, ∞)` with antitone Volterra--Goh Lyapunov energy and
converges to the unique coexistence equilibrium `(10/3, 4/3)`. -/
theorem exists_logisticLV_witness :
    logisticLotkaVolterraEquil 1 10 (1 / 2) (1 / 2) (3 / 20) = (10 / 3, 4 / 3) ∧
      ∃ m₁ m₂ : ℝ → ℝ, m₁ 0 = 4 ∧ m₂ 0 = 3 ∧
        IsLogisticLotkaVolterraSol 1 10 (1 / 2) (1 / 2) (3 / 20) m₁ m₂ ∧
        (∀ t ≥ 0, 0 < m₁ t ∧ 0 < m₂ t) ∧
        AntitoneOn (fun t ↦ logisticLVLyapunov 1 10 (1 / 2) (1 / 2) (3 / 20) (m₁ t) (m₂ t))
          (Set.Ici 0) ∧
        Tendsto m₁ atTop (𝓝 (10 / 3)) ∧
        Tendsto m₂ atTop (𝓝 (4 / 3)) := by
  have heq : logisticLotkaVolterraEquil 1 10 (1 / 2) (1 / 2) (3 / 20) = (10 / 3, 4 / 3) := by
    rw [logisticLotkaVolterraEquil_def]
    ext <;> norm_num
  obtain ⟨m₁, m₂, hm₁₀, hm₂₀, hsol⟩ := exists_isLogisticLotkaVolterraSol
    (α := 1) (K := 10) (β := 1 / 2) (δ := 1 / 2) (γ := 3 / 20) (x₀ := 4) (y₀ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos := pos_of_isLogisticLotkaVolterraSol hsol (by linarith) (by linarith)
  have hanti := antitoneOn_logisticLVLyapunov
    (α := 1) (K := 10) (β := 1 / 2) (δ := 1 / 2) (γ := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsol (by linarith) (by linarith)
  obtain ⟨hlim₁, hlim₂⟩ := tendsto_equil_of_isLogisticLotkaVolterraSol
    (α := 1) (K := 10) (β := 1 / 2) (δ := 1 / 2) (γ := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsol (by linarith) (by linarith)
  have h1 : (1 / 2 : ℝ) / (3 / 20) = 10 / 3 := by norm_num
  have h2 : (1 : ℝ) * (3 / 20 * 10 - 1 / 2) / (1 / 2 * (3 / 20) * 10) = 4 / 3 := by norm_num
  rw [h1] at hlim₁
  rw [h2] at hlim₂
  exact ⟨heq, m₁, m₂, hm₁₀, hm₂₀, hsol, hpos, hanti, hlim₁, hlim₂⟩

end Witness

end ODE
