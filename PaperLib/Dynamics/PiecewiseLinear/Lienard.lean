module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Dynamics.PiecewiseLinear.Basic

/-!
# Planar Two-Zone Piecewise-Linear Liénard Focus-Focus Systems

This module develops the global flow, scaling and reflection symmetries, explicit affine focus
spirals, Poincaré return map, and center-focus dichotomy for planar continuous two-zone
piecewise-linear Liénard systems $\dot{x} = f(x) - y$, $\dot{y} = x - z_0$ on
`EuclideanSpace ℝ (Fin 2)` with slope $f(x) = t_L x$ for $x \le 0$ and $f(x) = t_R x$ for $x > 0$.

## Main declarations

* `Dynamics.planarTwoZoneSlope`, `Dynamics.planarTwoZoneField`,
  `Dynamics.lipschitzWith_planarTwoZoneField`, `Dynamics.planarTwoZoneFlow`,
  `Dynamics.planarTwoZoneEq`, `Dynamics.planarTwoZoneField_eq_zero_iff`,
  `Dynamics.forall_planarTwoZoneFlow_eq_self_iff`: two-zone slope, Liénard vector field, global
  Lipschitz flow, and unique equilibrium characterization.
* `Dynamics.focusFreq`, `Dynamics.weightedTrace`, `Dynamics.strictMonoOn_weightedTrace`,
  `Dynamics.add_neg_iff_weightedTrace_add_neg`,
  `Dynamics.add_eq_zero_iff_weightedTrace_add_eq_zero`,
  `Dynamics.add_pos_iff_weightedTrace_add_pos`: focus frequency $\sqrt{4 - s^2}/2$, weighted trace
  $s / \sqrt{4 - s^2}$, and strict monotonicity on $(-2, 2)$.
* `Dynamics.planarTwoZoneFlow_smul_of_nonneg`, `Dynamics.planarTwoZoneFlow_smul`,
  `Dynamics.planarReflectX`, `Dynamics.planarTwoZoneFlow_neg_planarReflectX`: nonnegative scaling
  equivariance and reflection-time-reversal conjugacy.
* `Dynamics.planarFocusSol`, `Dynamics.hasDerivAt_planarFocusSol`, `Dynamics.focusQuadForm`,
  `Dynamics.focusQuadForm_planarFocusSol`,
  `Dynamics.planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem`,
  `Dynamics.planarTwoZoneFlow_eq_planarFocusSol_left_of_flow_mem`,
  `Dynamics.planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem`,
  `Dynamics.planarTwoZoneFlow_eq_planarFocusSol_right_of_flow_mem`,
  `Dynamics.exists_neg_pos_of_periodicTrajectory_planarTwoZoneFlow_of_ne_zero`,
  `Dynamics.exists_neg_pos_of_periodicTrajectory_planarTwoZoneFlow`: explicit affine focus
  spirals, quadratic focus form, half-plane flow agreement, and absence of single-zone periodic
  trajectories for nonzero focus traces $|t_L|, |t_R| < 2$.
* `Dynamics.planarTwoZoneFlow_zero_half_return_left`,
  `Dynamics.planarTwoZoneFlow_zero_half_return_right`,
  `Dynamics.planarTwoZoneFlow_zero_full_return`,
  `Dynamics.planarTwoZoneFlow_zero_center_of_add_eq_zero`,
  `Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_neg`,
  `Dynamics.tendsto_planarTwoZoneFlow_zero_nsmul_of_add_neg`,
  `Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_pos`: exact half-return and full
  return maps and center-focus dichotomy at $z_0 = 0$.

## References

* Jordi Penalva, Mathieu Desroches, Antonio E. Teruel, Catalina Vich, *Slow passage through a
  Hopf-like bifurcation in piecewise linear systems: application to elliptic bursting*,
  arXiv:2111.12416 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Dynamics

/-! ### Private coordinate helpers on `EuclideanSpace ℝ (Fin 2)` -/

private theorem euclideanTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private theorem norm_sq_euclideanTwo (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private theorem toLp_two_eq_smul_add (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • PiLp.single 2 (0 : Fin 2) (1 : ℝ) + b • PiLp.single 2 (1 : Fin 2) (1 : ℝ) := by
  apply euclideanTwo_ext <;> simp

private theorem hasDerivAt_toLp_two {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) t := by
  simp_rw [toLp_two_eq_smul_add]; exact (hf.smul_const _).add (hg.smul_const _)

private theorem continuous_ofLp_apply (i : Fin 2) :
    Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private theorem four_sub_sq_pos {s : ℝ} (hs : |s| < 2) : 0 < 4 - s ^ 2 := by
  have hsq : s ^ 2 < 2 ^ 2 := sq_lt_sq.2 (by simpa using hs); linarith

/-! ### 1. Planar two-zone Liénard vector field, global flow, equilibrium, and focus quantities -/

/-- Continuous two-zone piecewise-linear scalar function equal to `tL * x` on `(-∞, 0]` and
`tR * x` on `[0, ∞)`, specialized from `Dynamics.twoZoneLinear` at switching point `(0, 0)`. -/
noncomputable def planarTwoZoneSlope (tL tR x : ℝ) : ℝ :=
  twoZoneLinear tL tR 0 0 x

/-- Definitional expansion of `Dynamics.planarTwoZoneSlope`. -/
theorem planarTwoZoneSlope_def (tL tR x : ℝ) :
    planarTwoZoneSlope tL tR x = if x ≤ 0 then tL * x else tR * x := by
  rw [planarTwoZoneSlope, twoZoneLinear_def]; simp

/-- Evaluation of `Dynamics.planarTwoZoneSlope` on `(-∞, 0]`. -/
@[simp, grind =] theorem planarTwoZoneSlope_of_nonpos {tL tR x : ℝ} (hx : x ≤ 0) :
    planarTwoZoneSlope tL tR x = tL * x := by
  simpa [planarTwoZoneSlope] using
    twoZoneLinear_of_le (sL := tL) (sR := tR) (c := 0) (y₀ := 0) hx

/-- Evaluation of `Dynamics.planarTwoZoneSlope` on `[0, ∞)`. -/
@[simp, grind =] theorem planarTwoZoneSlope_of_nonneg {tL tR x : ℝ} (hx : 0 ≤ x) :
    planarTwoZoneSlope tL tR x = tR * x := by
  simpa [planarTwoZoneSlope] using
    twoZoneLinear_of_ge (sL := tL) (sR := tR) (c := 0) (y₀ := 0) hx

/-- `Dynamics.planarTwoZoneSlope` vanishes at `0`. -/
@[grind =] theorem planarTwoZoneSlope_zero (tL tR : ℝ) :
    planarTwoZoneSlope tL tR 0 = 0 := by
  simp [planarTwoZoneSlope]

/-- When both slopes equal `s`, `Dynamics.planarTwoZoneSlope s s x` reduces to `s * x`. -/
@[simp, grind =] theorem planarTwoZoneSlope_self (s x : ℝ) :
    planarTwoZoneSlope s s x = s * x := by
  rcases le_total x 0 with hx | hx <;> simp [hx]

/-- Positive homogeneity of `Dynamics.planarTwoZoneSlope` for `0 ≤ c`. -/
theorem planarTwoZoneSlope_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (tL tR x : ℝ) :
    planarTwoZoneSlope tL tR (c * x) = c * planarTwoZoneSlope tL tR x :=
  twoZoneLinear_mul_of_nonneg hc

/-- Negating both slopes negates `Dynamics.planarTwoZoneSlope`. -/
theorem planarTwoZoneSlope_neg_slopes (tL tR x : ℝ) :
    planarTwoZoneSlope (-tL) (-tR) x = -planarTwoZoneSlope tL tR x := by
  rcases le_total x 0 with hx | hx <;> simp [hx]

/-- Odd-reflection symmetry of `Dynamics.planarTwoZoneSlope`, swapping `tL` and `tR`. -/
@[simp, grind =] theorem planarTwoZoneSlope_neg (tL tR x : ℝ) :
    planarTwoZoneSlope tL tR (-x) = -planarTwoZoneSlope tR tL x := by
  rw [planarTwoZoneSlope, twoZoneLinear_origin_neg, ← planarTwoZoneSlope,
    planarTwoZoneSlope_neg_slopes]

/-- Global Lipschitz bound `max |tL| |tR|` for `Dynamics.planarTwoZoneSlope tL tR`. -/
theorem lipschitzWith_planarTwoZoneSlope (tL tR : ℝ) :
    LipschitzWith (Real.toNNReal (max |tL| |tR|)) (planarTwoZoneSlope tL tR) :=
  lipschitzWith_twoZoneLinear tL tR 0 0

/-- Continuity of `Dynamics.planarTwoZoneSlope`. -/
@[fun_prop] theorem continuous_planarTwoZoneSlope (tL tR : ℝ) :
    Continuous (planarTwoZoneSlope tL tR) :=
  continuous_twoZoneLinear tL tR 0 0

/-- Planar two-zone continuous piecewise-linear Liénard vector field
`(x, y) ↦ (planarTwoZoneSlope tL tR x - y, x - z₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarTwoZoneField (tL tR z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![planarTwoZoneSlope tL tR (w.ofLp 0) - w.ofLp 1, w.ofLp 0 - z₀]

/-- Definitional expansion of `Dynamics.planarTwoZoneField`. -/
theorem planarTwoZoneField_def (tL tR z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarTwoZoneField tL tR z₀ w =
      WithLp.toLp 2 ![planarTwoZoneSlope tL tR (w.ofLp 0) - w.ofLp 1, w.ofLp 0 - z₀] := by rfl

/-- First coordinate of `Dynamics.planarTwoZoneField`. -/
@[simp, grind =] theorem planarTwoZoneField_ofLp_zero (tL tR z₀ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (planarTwoZoneField tL tR z₀ w).ofLp 0 = planarTwoZoneSlope tL tR (w.ofLp 0) - w.ofLp 1 := by
  rfl

/-- Second coordinate of `Dynamics.planarTwoZoneField`. -/
@[simp, grind =] theorem planarTwoZoneField_ofLp_one (tL tR z₀ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (planarTwoZoneField tL tR z₀ w).ofLp 1 = w.ofLp 0 - z₀ := by rfl

/-- Global Lipschitz bound for `Dynamics.planarTwoZoneField tL tR z₀`. -/
theorem lipschitzWith_planarTwoZoneField (tL tR z₀ : ℝ) :
    LipschitzWith (Real.toNNReal (max |tL| |tR| + 2)) (planarTwoZoneField tL tR z₀) := by
  set M := max |tL| |tR|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg tL)
  have hM2 : 0 ≤ M + 2 := by linarith
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ hM2, dist_eq_norm, dist_eq_norm]
  have hdx : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 0
  have hdy : |u.ofLp 1 - v.ofLp 1| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 1
  have hslope :
      |planarTwoZoneSlope tL tR (u.ofLp 0) - planarTwoZoneSlope tL tR (v.ofLp 0)| ≤
        M * ‖u - v‖ := by
    have h1 := (lipschitzWith_planarTwoZoneSlope tL tR).dist_le_mul (u.ofLp 0) (v.ofLp 0)
    rw [Real.coe_toNNReal _ hM, Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdx hM)
  set dF := planarTwoZoneField tL tR z₀ u - planarTwoZoneField tL tR z₀ v
  have hc0 : |dF.ofLp 0| ≤ (M + 1) * ‖u - v‖ := by
    have heq : dF.ofLp 0 =
        (planarTwoZoneSlope tL tR (u.ofLp 0) - planarTwoZoneSlope tL tR (v.ofLp 0)) -
          (u.ofLp 1 - v.ofLp 1) := by simp [dF, sub_sub_sub_comm]
    rw [heq]
    linarith [abs_sub (planarTwoZoneSlope tL tR (u.ofLp 0) - planarTwoZoneSlope tL tR (v.ofLp 0))
      (u.ofLp 1 - v.ofLp 1)]
  have hc1 : |dF.ofLp 1| ≤ ‖u - v‖ := by simpa [dF] using hdx
  have hsq : ‖dF‖ ^ 2 ≤ ((M + 2) * ‖u - v‖) ^ 2 := by
    rw [norm_sq_euclideanTwo]
    have h0_sq : dF.ofLp 0 ^ 2 ≤ ((M + 1) * ‖u - v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have h1_sq : dF.ofLp 1 ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    nlinarith [norm_nonneg (u - v), sq_nonneg ‖u - v‖]
  have hnonneg : 0 ≤ (M + 2) * ‖u - v‖ := mul_nonneg hM2 (norm_nonneg _)
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg] using sq_le_sq.1 hsq

/-- Global continuous-time flow on `EuclideanSpace ℝ (Fin 2)` generated by
`Dynamics.planarTwoZoneField tL tR z₀`. -/
noncomputable def planarTwoZoneFlow (tL tR z₀ : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (planarTwoZoneField tL tR z₀) (lipschitzWith_planarTwoZoneField tL tR z₀)

/-- Definitional expansion of `Dynamics.planarTwoZoneFlow`. -/
theorem planarTwoZoneFlow_def (tL tR z₀ : ℝ) :
    planarTwoZoneFlow tL tR z₀ =
      TauCeti.flowOfLipschitz (planarTwoZoneField tL tR z₀)
        (lipschitzWith_planarTwoZoneField tL tR z₀) := by rfl

/-- Every orbit of `Dynamics.planarTwoZoneFlow` solves the two-zone Liénard ODE. -/
theorem hasDerivAt_planarTwoZoneFlow (tL tR z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ planarTwoZoneFlow tL tR z₀ s w)
      (planarTwoZoneField tL tR z₀ (planarTwoZoneFlow tL tR z₀ t w)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_planarTwoZoneField tL tR z₀) w t

/-- Global ODE uniqueness for `Dynamics.planarTwoZoneFlow`. -/
theorem eq_planarTwoZoneFlow {tL tR z₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t, HasDerivAt γ (planarTwoZoneField tL tR z₀ (γ t)) t) (t : ℝ) :
    γ t = planarTwoZoneFlow tL tR z₀ t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_planarTwoZoneField tL tR z₀) hγ t

/-- Unique equilibrium `(z₀, planarTwoZoneSlope tL tR z₀)` of
`Dynamics.planarTwoZoneField tL tR z₀`. -/
noncomputable def planarTwoZoneEq (tL tR z₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z₀, planarTwoZoneSlope tL tR z₀]

/-- Definitional expansion of `Dynamics.planarTwoZoneEq`. -/
theorem planarTwoZoneEq_def (tL tR z₀ : ℝ) :
    planarTwoZoneEq tL tR z₀ = WithLp.toLp 2 ![z₀, planarTwoZoneSlope tL tR z₀] := by rfl

/-- First coordinate of `Dynamics.planarTwoZoneEq`. -/
@[simp, grind =] theorem planarTwoZoneEq_ofLp_zero (tL tR z₀ : ℝ) :
    (planarTwoZoneEq tL tR z₀).ofLp 0 = z₀ := by rfl

/-- Second coordinate of `Dynamics.planarTwoZoneEq`. -/
@[simp, grind =] theorem planarTwoZoneEq_ofLp_one (tL tR z₀ : ℝ) :
    (planarTwoZoneEq tL tR z₀).ofLp 1 = planarTwoZoneSlope tL tR z₀ := by rfl

/-- At `z₀ = 0`, `Dynamics.planarTwoZoneEq` is the origin. -/
@[simp, grind =] theorem planarTwoZoneEq_zero (tL tR : ℝ) : planarTwoZoneEq tL tR 0 = 0 := by
  apply euclideanTwo_ext <;> simp

/-- `Dynamics.planarTwoZoneField tL tR z₀` vanishes precisely at `Dynamics.planarTwoZoneEq`. -/
@[simp, grind =] theorem planarTwoZoneField_eq_zero_iff {tL tR z₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} :
    planarTwoZoneField tL tR z₀ w = 0 ↔ w = planarTwoZoneEq tL tR z₀ := by
  constructor
  · intro hw
    have h0 : (planarTwoZoneField tL tR z₀ w).ofLp 0 = 0 := by rw [hw]; rfl
    have h1 : (planarTwoZoneField tL tR z₀ w).ofLp 1 = 0 := by rw [hw]; rfl
    simp only [planarTwoZoneField_ofLp_zero, planarTwoZoneField_ofLp_one, sub_eq_zero] at h0 h1
    exact euclideanTwo_ext h1 (by rw [planarTwoZoneEq_ofLp_one, ← h1, h0])
  · rintro rfl; apply euclideanTwo_ext <;> simp

/-- Rest-point characterization of `Dynamics.planarTwoZoneFlow`. -/
theorem forall_planarTwoZoneFlow_eq_self_iff {tL tR z₀ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} :
    (∀ t, planarTwoZoneFlow tL tR z₀ t w = w) ↔ w = planarTwoZoneEq tL tR z₀ := by
  rw [planarTwoZoneFlow_def, TauCeti.forall_flowOfLipschitz_eq_self_iff,
    planarTwoZoneField_eq_zero_iff]

/-- `Dynamics.planarTwoZoneFlow` fixes `Dynamics.planarTwoZoneEq` at every time. -/
@[simp, grind =] theorem planarTwoZoneFlow_planarTwoZoneEq (tL tR z₀ t : ℝ) :
    planarTwoZoneFlow tL tR z₀ t (planarTwoZoneEq tL tR z₀) = planarTwoZoneEq tL tR z₀ :=
  forall_planarTwoZoneFlow_eq_self_iff.2 rfl t

/-- At `z₀ = 0`, `Dynamics.planarTwoZoneFlow` fixes the origin at every time. -/
@[simp, grind =] theorem planarTwoZoneFlow_zero_zero (tL tR t : ℝ) :
    planarTwoZoneFlow tL tR 0 t 0 = 0 := by
  simpa using planarTwoZoneFlow_planarTwoZoneEq tL tR 0 t

/-- Angular frequency `√(4 - s²) / 2` of a planar linear focus with trace `s ∈ (-2, 2)`. -/
noncomputable def focusFreq (s : ℝ) : ℝ := Real.sqrt (4 - s ^ 2) / 2

/-- Definitional expansion of `Dynamics.focusFreq`. -/
theorem focusFreq_def (s : ℝ) : focusFreq s = Real.sqrt (4 - s ^ 2) / 2 := by rfl

/-- Evenness of `Dynamics.focusFreq`. -/
@[simp, grind =] theorem focusFreq_neg (s : ℝ) : focusFreq (-s) = focusFreq s := by
  simp [focusFreq_def]

/-- At `s = 0`, `Dynamics.focusFreq 0 = 1`. -/
@[simp, grind =] theorem focusFreq_zero : focusFreq 0 = 1 := by
  rw [focusFreq_def, show (4 - (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  norm_num

/-- Positivity of `Dynamics.focusFreq s` for `|s| < 2`. -/
theorem focusFreq_pos {s : ℝ} (hs : |s| < 2) : 0 < focusFreq s := by
  rw [focusFreq_def]; exact half_pos (Real.sqrt_pos.2 (four_sub_sq_pos hs))

/-- Weighted trace ratio `s / √(4 - s²)` governing half-turn spiral growth in a focus zone. -/
noncomputable def weightedTrace (s : ℝ) : ℝ := s / Real.sqrt (4 - s ^ 2)

/-- Definitional expansion of `Dynamics.weightedTrace`. -/
theorem weightedTrace_def (s : ℝ) : weightedTrace s = s / Real.sqrt (4 - s ^ 2) := by rfl

/-- Oddness of `Dynamics.weightedTrace`. -/
@[simp, grind =] theorem weightedTrace_neg (s : ℝ) : weightedTrace (-s) = -weightedTrace s := by
  rw [weightedTrace_def, weightedTrace_def, neg_sq, neg_div]

/-- At `s = 0`, `Dynamics.weightedTrace 0 = 0`. -/
@[simp, grind =] theorem weightedTrace_zero : weightedTrace 0 = 0 := by simp [weightedTrace_def]

/-- Half-period damping identity `s * (π / focusFreq s) / 2 = weightedTrace s * π`. -/
theorem mul_pi_div_focusFreq_div_two (s : ℝ) :
    s * (Real.pi / focusFreq s) / 2 = weightedTrace s * Real.pi := by
  rw [focusFreq_def, weightedTrace_def]; ring

/-- `Dynamics.weightedTrace` is strictly increasing on `Set.Ioo (-2) 2`. -/
theorem strictMonoOn_weightedTrace : StrictMonoOn weightedTrace (Set.Ioo (-2) 2) := by
  have hpos_case : ∀ {a b : ℝ}, 0 ≤ a → a < b → b < 2 → weightedTrace a < weightedTrace b := by
    intro a b ha hab hb2
    have hb_pos : 0 < b := ha.trans_lt hab
    have h4b : 0 < 4 - b ^ 2 := by nlinarith
    have h4a : 0 < 4 - a ^ 2 := by nlinarith
    have hsb : 0 < Real.sqrt (4 - b ^ 2) := Real.sqrt_pos.2 h4b
    have hsa : 0 < Real.sqrt (4 - a ^ 2) := Real.sqrt_pos.2 h4a
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [weightedTrace_zero, weightedTrace_def]; exact div_pos hb_pos hsb
    · rw [weightedTrace_def, weightedTrace_def, div_lt_div_iff₀ hsa hsb]
      exact mul_lt_mul hab (Real.sqrt_lt_sqrt h4b.le (by nlinarith)).le hsb hb_pos.le
  intro a ha b hb hab
  rcases le_or_gt 0 a with ha0 | ha0
  · exact hpos_case ha0 hab hb.2
  · rcases le_or_gt 0 b with hb0 | hb0
    · have h4a : 0 < 4 - a ^ 2 := by nlinarith [ha.1, ha.2]
      exact (div_neg_of_neg_of_pos ha0 (Real.sqrt_pos.2 h4a)).trans_le
        (div_nonneg hb0 (Real.sqrt_nonneg _))
    · have hneg := hpos_case (a := -b) (b := -a) (by linarith) (by linarith) (by linarith [ha.1])
      rwa [weightedTrace_neg, weightedTrace_neg, neg_lt_neg_iff] at hneg

/-- For `tL, tR ∈ (-2, 2)`, `tL + tR < 0` iff `weightedTrace tL + weightedTrace tR < 0`. -/
theorem add_neg_iff_weightedTrace_add_neg {tL tR : ℝ}
    (htL : tL ∈ Set.Ioo (-2) 2) (htR : tR ∈ Set.Ioo (-2) 2) :
    tL + tR < 0 ↔ weightedTrace tL + weightedTrace tR < 0 := by
  have hneg : -tR ∈ Set.Ioo (-2) 2 := ⟨by linarith [htR.2], by linarith [htR.1]⟩
  have hiff := strictMonoOn_weightedTrace.lt_iff_lt htL hneg
  rw [weightedTrace_neg] at hiff
  exact ⟨fun h ↦ by linarith [hiff.2 (by linarith)], fun h ↦ by linarith [hiff.1 (by linarith)]⟩

/-- For `tL, tR ∈ (-2, 2)`, `tL + tR = 0` iff `weightedTrace tL + weightedTrace tR = 0`. -/
theorem add_eq_zero_iff_weightedTrace_add_eq_zero {tL tR : ℝ}
    (htL : tL ∈ Set.Ioo (-2) 2) (htR : tR ∈ Set.Ioo (-2) 2) :
    tL + tR = 0 ↔ weightedTrace tL + weightedTrace tR = 0 := by
  have hneg : -tR ∈ Set.Ioo (-2) 2 := ⟨by linarith [htR.2], by linarith [htR.1]⟩
  have hiff := strictMonoOn_weightedTrace.injOn.eq_iff htL hneg
  rw [weightedTrace_neg] at hiff
  exact ⟨fun h ↦ by linarith [hiff.2 (by linarith)], fun h ↦ by linarith [hiff.1 (by linarith)]⟩

/-- For `tL, tR ∈ (-2, 2)`, `0 < tL + tR` iff `0 < weightedTrace tL + weightedTrace tR`. -/
theorem add_pos_iff_weightedTrace_add_pos {tL tR : ℝ}
    (htL : tL ∈ Set.Ioo (-2) 2) (htR : tR ∈ Set.Ioo (-2) 2) :
    0 < tL + tR ↔ 0 < weightedTrace tL + weightedTrace tR := by
  have hneg : -tR ∈ Set.Ioo (-2) 2 := ⟨by linarith [htR.2], by linarith [htR.1]⟩
  have hiff := strictMonoOn_weightedTrace.lt_iff_lt hneg htL
  rw [weightedTrace_neg] at hiff
  exact ⟨fun h ↦ by linarith [hiff.2 (by linarith)], fun h ↦ by linarith [hiff.1 (by linarith)]⟩

/-! ### 2. Scaling homogeneity, reflection-time-reversal symmetry, and explicit zone spirals -/

/-- Positive homogeneity of `Dynamics.planarTwoZoneField` for `0 ≤ c`. -/
theorem planarTwoZoneField_smul {c : ℝ} (hc : 0 ≤ c) (tL tR z₀ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    planarTwoZoneField tL tR (c * z₀) (c • w) = c • planarTwoZoneField tL tR z₀ w := by
  apply euclideanTwo_ext
  · simp only [planarTwoZoneField_ofLp_zero, PiLp.smul_apply, smul_eq_mul,
      planarTwoZoneSlope_mul_of_nonneg hc]; ring
  · simp only [planarTwoZoneField_ofLp_one, PiLp.smul_apply, smul_eq_mul]; ring

/-- Nonnegative scaling symmetry of `Dynamics.planarTwoZoneFlow` for `0 ≤ c`. -/
theorem planarTwoZoneFlow_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (tL tR z₀ t : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    planarTwoZoneFlow tL tR (c * z₀) t (c • w) = c • planarTwoZoneFlow tL tR z₀ t w := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ c • planarTwoZoneFlow tL tR z₀ s w
  have hγ : ∀ s, HasDerivAt γ (planarTwoZoneField tL tR (c * z₀) (γ s)) s := fun s ↦ by
    have hd := (hasDerivAt_planarTwoZoneFlow tL tR z₀ w s).const_smul c
    rwa [← planarTwoZoneField_smul hc] at hd
  simpa [γ, Flow.map_zero_apply] using (eq_planarTwoZoneFlow hγ t).symm

/-- Positive scaling symmetry of `Dynamics.planarTwoZoneFlow` for `0 < c`. -/
theorem planarTwoZoneFlow_smul {c : ℝ} (hc : 0 < c) (tL tR z₀ t : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    planarTwoZoneFlow tL tR (c * z₀) t (c • w) = c • planarTwoZoneFlow tL tR z₀ t w :=
  planarTwoZoneFlow_smul_of_nonneg hc.le tL tR z₀ t w

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarReflectX (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-w.ofLp 0, w.ofLp 1]

/-- Definitional expansion of `Dynamics.planarReflectX`. -/
theorem planarReflectX_def (w : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX w = WithLp.toLp 2 ![-w.ofLp 0, w.ofLp 1] := by rfl

/-- First coordinate of `Dynamics.planarReflectX`. -/
@[simp, grind =] theorem planarReflectX_ofLp_zero (w : EuclideanSpace ℝ (Fin 2)) :
    (planarReflectX w).ofLp 0 = -w.ofLp 0 := by rfl

/-- Second coordinate of `Dynamics.planarReflectX`. -/
@[simp, grind =] theorem planarReflectX_ofLp_one (w : EuclideanSpace ℝ (Fin 2)) :
    (planarReflectX w).ofLp 1 = w.ofLp 1 := by rfl

/-- `Dynamics.planarReflectX` maps `0` to `0`. -/
@[simp, grind =] theorem planarReflectX_zero : planarReflectX 0 = 0 := by
  apply euclideanTwo_ext <;> simp

/-- `Dynamics.planarReflectX` is an involution. -/
theorem planarReflectX_involutive : Involutive planarReflectX := fun w ↦ by
  apply euclideanTwo_ext <;> simp

/-- Applying `Dynamics.planarReflectX` twice gives the identity. -/
@[simp, grind =] theorem planarReflectX_planarReflectX (w : EuclideanSpace ℝ (Fin 2)) :
    planarReflectX (planarReflectX w) = w :=
  planarReflectX_involutive w

/-- `Dynamics.planarReflectX` is an isometry for the Euclidean norm. -/
@[simp, grind =] theorem norm_planarReflectX (w : EuclideanSpace ℝ (Fin 2)) :
    ‖planarReflectX w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_euclideanTwo, norm_sq_euclideanTwo]; simp

/-- Horizontal reflection transforms `planarTwoZoneField tL tR (-z₀)` into
`-planarReflectX ∘ planarTwoZoneField (-tR) (-tL) z₀`. -/
theorem planarTwoZoneField_planarReflectX (tL tR z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarTwoZoneField tL tR (-z₀) (planarReflectX w) =
      -planarReflectX (planarTwoZoneField (-tR) (-tL) z₀ w) := by
  apply euclideanTwo_ext
  · simp [planarTwoZoneSlope_neg_slopes, sub_eq_add_neg]
  · simp [sub_eq_add_neg, add_comm]

/-- Reflection-time-reversal conjugacy of `Dynamics.planarTwoZoneFlow`. -/
theorem planarTwoZoneFlow_neg_planarReflectX (tL tR z₀ t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarTwoZoneFlow tL tR (-z₀) (-t) (planarReflectX w) =
      planarReflectX (planarTwoZoneFlow (-tR) (-tL) z₀ t w) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ planarReflectX (planarTwoZoneFlow (-tR) (-tL) z₀ (-s) w)
  have hγ : ∀ s, HasDerivAt γ (planarTwoZoneField tL tR (-z₀) (γ s)) s := fun s ↦ by
    have hflow :=
      (hasDerivAt_planarTwoZoneFlow (-tR) (-tL) z₀ w (-s)).scomp s (hasDerivAt_id s).neg
    rw [neg_one_smul] at hflow
    have h0 := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ 0).comp_hasDerivAt s hflow).neg
    have h1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ 1).comp_hasDerivAt s hflow
    have href : HasDerivAt γ (planarReflectX (-planarTwoZoneField (-tR) (-tL) z₀
        (planarTwoZoneFlow (-tR) (-tL) z₀ (-s) w))) s := hasDerivAt_toLp_two h0 h1
    have hlin : planarReflectX (-planarTwoZoneField (-tR) (-tL) z₀
        (planarTwoZoneFlow (-tR) (-tL) z₀ (-s) w)) =
        -planarReflectX (planarTwoZoneField (-tR) (-tL) z₀
          (planarTwoZoneFlow (-tR) (-tL) z₀ (-s) w)) := by apply euclideanTwo_ext <;> simp
    rwa [hlin, ← planarTwoZoneField_planarReflectX] at href
  simpa [γ, Flow.map_zero_apply] using (eq_planarTwoZoneFlow hγ (-t)).symm

/-- Explicit affine focus spiral solution to `x' = s * x - y, y' = x - z₀` for `|s| < 2`. -/
noncomputable def planarFocusSol (s z₀ t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let u₀ := w.ofLp 0 - z₀
  let v₀ := w.ofLp 1 - s * z₀
  let ξ := focusFreq s
  WithLp.toLp 2
    ![z₀ + Real.exp (s * t / 2) *
        (u₀ * Real.cos (ξ * t) +
          (s * u₀ - 2 * v₀) / Real.sqrt (4 - s ^ 2) * Real.sin (ξ * t)),
      s * z₀ + Real.exp (s * t / 2) *
        (v₀ * Real.cos (ξ * t) +
          (2 * u₀ - s * v₀) / Real.sqrt (4 - s ^ 2) * Real.sin (ξ * t))]

/-- Definitional expansion of `Dynamics.planarFocusSol`. -/
theorem planarFocusSol_def (s z₀ t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarFocusSol s z₀ t w =
      WithLp.toLp 2
        ![z₀ + Real.exp (s * t / 2) *
            ((w.ofLp 0 - z₀) * Real.cos (focusFreq s * t) +
              (s * (w.ofLp 0 - z₀) - 2 * (w.ofLp 1 - s * z₀)) / Real.sqrt (4 - s ^ 2) *
                Real.sin (focusFreq s * t)),
          s * z₀ + Real.exp (s * t / 2) *
            ((w.ofLp 1 - s * z₀) * Real.cos (focusFreq s * t) +
              (2 * (w.ofLp 0 - z₀) - s * (w.ofLp 1 - s * z₀)) / Real.sqrt (4 - s ^ 2) *
                Real.sin (focusFreq s * t))] := by rfl

/-- First coordinate of `Dynamics.planarFocusSol`. -/
@[simp, grind =] theorem planarFocusSol_ofLp_zero (s z₀ t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (planarFocusSol s z₀ t w).ofLp 0 =
      z₀ + Real.exp (s * t / 2) *
        ((w.ofLp 0 - z₀) * Real.cos (focusFreq s * t) +
          (s * (w.ofLp 0 - z₀) - 2 * (w.ofLp 1 - s * z₀)) / Real.sqrt (4 - s ^ 2) *
            Real.sin (focusFreq s * t)) := by rfl

/-- Second coordinate of `Dynamics.planarFocusSol`. -/
@[simp, grind =] theorem planarFocusSol_ofLp_one (s z₀ t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (planarFocusSol s z₀ t w).ofLp 1 =
      s * z₀ + Real.exp (s * t / 2) *
        ((w.ofLp 1 - s * z₀) * Real.cos (focusFreq s * t) +
          (2 * (w.ofLp 0 - z₀) - s * (w.ofLp 1 - s * z₀)) / Real.sqrt (4 - s ^ 2) *
            Real.sin (focusFreq s * t)) := by rfl

/-- At `t = 0`, `Dynamics.planarFocusSol` equals the initial state `w`. -/
@[simp, grind =] theorem planarFocusSol_zero (s z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarFocusSol s z₀ 0 w = w := by
  apply euclideanTwo_ext <;> simp

/-- For `|s| < 2`, `t ↦ planarFocusSol s z₀ t w` solves `x' = s * x - y, y' = x - z₀`. -/
theorem hasDerivAt_planarFocusSol {s : ℝ} (hs : |s| < 2) (z₀ : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun τ ↦ planarFocusSol s z₀ τ w)
      (WithLp.toLp 2 ![s * (planarFocusSol s z₀ t w).ofLp 0 - (planarFocusSol s z₀ t w).ofLp 1,
        (planarFocusSol s z₀ t w).ofLp 0 - z₀]) t := by
  have h4 := four_sub_sq_pos hs
  set D := Real.sqrt (4 - s ^ 2)
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.2 h4).ne'
  have hD_sq : D ^ 2 = 4 - s ^ 2 := Real.sq_sqrt h4.le
  set ξ := focusFreq s
  have hξ_def : ξ = D / 2 := focusFreq_def s
  set u₀ := w.ofLp 0 - z₀; set v₀ := w.ofLp 1 - s * z₀
  set B₁ := (s * u₀ - 2 * v₀) / D; set B₂ := (2 * u₀ - s * v₀) / D
  have hexp : HasDerivAt (fun τ ↦ Real.exp (s * τ / 2)) (Real.exp (s * t / 2) * (s / 2)) t := by
    have hlin : HasDerivAt (fun τ ↦ s * τ / 2) (s / 2) t := by
      simpa [one_mul] using ((hasDerivAt_id t).const_mul s).div_const 2
    exact hlin.exp
  have hlinξ : HasDerivAt (fun τ ↦ ξ * τ) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
  have htrig₁ := (hlinξ.cos.const_mul u₀).add (hlinξ.sin.const_mul B₁)
  have htrig₂ := (hlinξ.cos.const_mul v₀).add (hlinξ.sin.const_mul B₂)
  set c := Real.cos (ξ * t); set sn := Real.sin (ξ * t); set e := Real.exp (s * t / 2)
  have hx : HasDerivAt (fun τ ↦ (planarFocusSol s z₀ τ w).ofLp 0)
      (s * (planarFocusSol s z₀ t w).ofLp 0 - (planarFocusSol s z₀ t w).ofLp 1) t := by
    refine ((hasDerivAt_const t z₀).add (hexp.mul htrig₁)).congr_deriv ?_
    rw [planarFocusSol_ofLp_zero, planarFocusSol_ofLp_one]
    change 0 + (e * (s / 2) * (u₀ * c + B₁ * sn) + e * (u₀ * (-sn * ξ) + B₁ * (c * ξ))) =
      s * (z₀ + e * (u₀ * c + B₁ * sn)) - (s * z₀ + e * (v₀ * c + B₂ * sn))
    rw [hξ_def]; simp only [B₁, B₂]; field_simp [hD_ne]
    linear_combination -e * u₀ * sn * hD_sq
  have hy : HasDerivAt (fun τ ↦ (planarFocusSol s z₀ τ w).ofLp 1)
      ((planarFocusSol s z₀ t w).ofLp 0 - z₀) t := by
    refine ((hasDerivAt_const t (s * z₀)).add (hexp.mul htrig₂)).congr_deriv ?_
    rw [planarFocusSol_ofLp_zero]
    change 0 + (e * (s / 2) * (v₀ * c + B₂ * sn) + e * (v₀ * (-sn * ξ) + B₂ * (c * ξ))) =
      (z₀ + e * (u₀ * c + B₁ * sn)) - z₀
    rw [hξ_def]; simp only [B₁, B₂]; field_simp [hD_ne]
    linear_combination -e * v₀ * sn * hD_sq
  exact (hasDerivAt_toLp_two hx hy).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ euclideanTwo_ext rfl rfl)

/-- When both zones share the same focus slope `s` (`|s| < 2`), `Dynamics.planarFocusSol s z₀ t w`
coincides globally with `Dynamics.planarTwoZoneFlow s s z₀ t w`. -/
theorem planarFocusSol_eq_planarTwoZoneFlow_self {s : ℝ} (hs : |s| < 2) (z₀ t : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    planarFocusSol s z₀ t w = planarTwoZoneFlow s s z₀ t w := by
  have hderiv : ∀ τ, HasDerivAt (fun τ ↦ planarFocusSol s z₀ τ w)
      (planarTwoZoneField s s z₀ (planarFocusSol s z₀ τ w)) τ := fun τ ↦ by
    refine (hasDerivAt_planarFocusSol hs z₀ w τ).congr_deriv ?_; apply euclideanTwo_ext <;> simp
  simpa [planarFocusSol_zero] using eq_planarTwoZoneFlow hderiv t

/-- Positive-definite quadratic focus form `(x - z₀)² - s (x - z₀)(y - s z₀) + (y - s z₀)²`. -/
def focusQuadForm (s z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w.ofLp 0 - z₀) ^ 2 - s * (w.ofLp 0 - z₀) * (w.ofLp 1 - s * z₀) + (w.ofLp 1 - s * z₀) ^ 2

/-- Definitional expansion of `Dynamics.focusQuadForm`. -/
theorem focusQuadForm_def (s z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    focusQuadForm s z₀ w =
      (w.ofLp 0 - z₀) ^ 2 - s * (w.ofLp 0 - z₀) * (w.ofLp 1 - s * z₀) +
        (w.ofLp 1 - s * z₀) ^ 2 := by rfl

private theorem focusQuadForm_eq_sum_sq (s z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    focusQuadForm s z₀ w =
      (w.ofLp 0 - z₀ - s / 2 * (w.ofLp 1 - s * z₀)) ^ 2 +
        (4 - s ^ 2) / 4 * (w.ofLp 1 - s * z₀) ^ 2 := by
  rw [focusQuadForm_def]; ring

/-- Nonnegativity of `Dynamics.focusQuadForm s z₀ w` for `|s| < 2`. -/
theorem focusQuadForm_nonneg {s : ℝ} (hs : |s| < 2) (z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ focusQuadForm s z₀ w := by
  have h4 := four_sub_sq_pos hs; rw [focusQuadForm_eq_sum_sq]; positivity

/-- For `|s| < 2`, `Dynamics.focusQuadForm s z₀ w = 0` iff `w = (z₀, s * z₀)`. -/
@[simp, grind =] theorem focusQuadForm_eq_zero_iff {s : ℝ} (hs : |s| < 2) {z₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} :
    focusQuadForm s z₀ w = 0 ↔ w = WithLp.toLp 2 ![z₀, s * z₀] := by
  have h4 := four_sub_sq_pos hs
  rw [focusQuadForm_eq_sum_sq]
  constructor
  · intro h0
    have hv : w.ofLp 1 - s * z₀ = 0 := sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg (w.ofLp 0 - z₀ - s / 2 * (w.ofLp 1 - s * z₀)),
        sq_nonneg (w.ofLp 1 - s * z₀)])
    have hu : w.ofLp 0 - z₀ = 0 := sq_eq_zero_iff.1 (by rw [hv] at h0; linarith)
    exact euclideanTwo_ext (sub_eq_zero.1 hu) (sub_eq_zero.1 hv)
  · rintro rfl
    change (z₀ - z₀ - s / 2 * (s * z₀ - s * z₀)) ^ 2 +
      (4 - s ^ 2) / 4 * (s * z₀ - s * z₀) ^ 2 = 0
    ring

/-- Strict positivity of `Dynamics.focusQuadForm s z₀ w` off `(z₀, s * z₀)` for `|s| < 2`. -/
theorem focusQuadForm_pos_iff {s : ℝ} (hs : |s| < 2) {z₀ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} :
    0 < focusQuadForm s z₀ w ↔ w ≠ WithLp.toLp 2 ![z₀, s * z₀] := by
  rw [lt_iff_le_and_ne, and_iff_right (focusQuadForm_nonneg hs z₀ w), ne_comm, ne_eq,
    focusQuadForm_eq_zero_iff hs]

/-- Exponential evolution of `Dynamics.focusQuadForm` along `Dynamics.planarFocusSol`
for `|s| < 2`. -/
theorem focusQuadForm_planarFocusSol {s : ℝ} (hs : |s| < 2) (z₀ t : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    focusQuadForm s z₀ (planarFocusSol s z₀ t w) = Real.exp (s * t) * focusQuadForm s z₀ w := by
  have h4 := four_sub_sq_pos hs
  rw [focusQuadForm_def, focusQuadForm_def, planarFocusSol_ofLp_zero, planarFocusSol_ofLp_one]
  set D := Real.sqrt (4 - s ^ 2)
  have hD_ne : D ≠ 0 := (Real.sqrt_pos.2 h4).ne'
  have hD_sq : D ^ 2 = 4 - s ^ 2 := Real.sq_sqrt h4.le
  set c := Real.cos (focusFreq s * t); set sn := Real.sin (focusFreq s * t)
  have hexp_sq : Real.exp (s * t / 2) ^ 2 = Real.exp (s * t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have htrig : c ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq (focusFreq s * t)
  rw [← hexp_sq]; field_simp [hD_ne]
  linear_combination
    Real.exp (s * t / 2) ^ 2 *
      ((w.ofLp 0 - z₀) ^ 2 - s * (w.ofLp 0 - z₀) * (w.ofLp 1 - s * z₀) + (w.ofLp 1 - s * z₀) ^ 2) *
      ((c ^ 2 - 1) * hD_sq + (4 - s ^ 2) * htrig)

/-- Left-zone flow agreement (`sol_mem` form): if `planarFocusSol tL z₀ · w` stays in `{x ≤ 0}`
throughout `uIcc 0 T` (`|tL| < 2`), then `planarTwoZoneFlow tL tR z₀ T w` equals
`planarFocusSol tL z₀ T w`. -/
theorem planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem {tL tR z₀ T : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (htL : |tL| < 2)
    (hmem : ∀ t ∈ Set.uIcc 0 T, (planarFocusSol tL z₀ t w).ofLp 0 ≤ 0) :
    planarTwoZoneFlow tL tR z₀ T w = planarFocusSol tL z₀ T w := by
  rw [planarFocusSol_eq_planarTwoZoneFlow_self htL z₀ T w, planarTwoZoneFlow_def,
    planarTwoZoneFlow_def]
  refine TauCeti.flowOfLipschitz_apply_eq_of_eqOn (lipschitzWith_planarTwoZoneField tL tR z₀)
    (lipschitzWith_planarTwoZoneField tL tL z₀) fun τ hτ ↦ ?_
  have hτ_le := hmem τ hτ
  rw [planarFocusSol_eq_planarTwoZoneFlow_self htL z₀ τ w, planarTwoZoneFlow_def] at hτ_le
  exact euclideanTwo_ext
    (by simp only [planarTwoZoneField_ofLp_zero, planarTwoZoneSlope_of_nonpos hτ_le]) rfl

/-- Left-zone flow agreement (`flow_mem` form): if `planarTwoZoneFlow tL tR z₀ · w` stays in
`{x ≤ 0}` throughout `uIcc 0 T` (`|tL| < 2`), then `planarTwoZoneFlow tL tR z₀ T w` equals
`planarFocusSol tL z₀ T w`. -/
theorem planarTwoZoneFlow_eq_planarFocusSol_left_of_flow_mem {tL tR z₀ T : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (htL : |tL| < 2)
    (hmem : ∀ t ∈ Set.uIcc 0 T, (planarTwoZoneFlow tL tR z₀ t w).ofLp 0 ≤ 0) :
    planarTwoZoneFlow tL tR z₀ T w = planarFocusSol tL z₀ T w := by
  rw [planarFocusSol_eq_planarTwoZoneFlow_self htL z₀ T w, planarTwoZoneFlow_def,
    planarTwoZoneFlow_def]
  refine (TauCeti.flowOfLipschitz_apply_eq_of_eqOn (lipschitzWith_planarTwoZoneField tL tL z₀)
    (lipschitzWith_planarTwoZoneField tL tR z₀) fun τ hτ ↦ ?_).symm
  have hτ_le := hmem τ hτ; rw [planarTwoZoneFlow_def] at hτ_le
  exact euclideanTwo_ext
    (by simp only [planarTwoZoneField_ofLp_zero, planarTwoZoneSlope_of_nonpos hτ_le]) rfl

/-- Right-zone flow agreement (`sol_mem` form): if `planarFocusSol tR z₀ · w` stays in `{0 ≤ x}`
throughout `uIcc 0 T` (`|tR| < 2`), then `planarTwoZoneFlow tL tR z₀ T w` equals
`planarFocusSol tR z₀ T w`. -/
theorem planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem {tL tR z₀ T : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (htR : |tR| < 2)
    (hmem : ∀ t ∈ Set.uIcc 0 T, 0 ≤ (planarFocusSol tR z₀ t w).ofLp 0) :
    planarTwoZoneFlow tL tR z₀ T w = planarFocusSol tR z₀ T w := by
  rw [planarFocusSol_eq_planarTwoZoneFlow_self htR z₀ T w, planarTwoZoneFlow_def,
    planarTwoZoneFlow_def]
  refine TauCeti.flowOfLipschitz_apply_eq_of_eqOn (lipschitzWith_planarTwoZoneField tL tR z₀)
    (lipschitzWith_planarTwoZoneField tR tR z₀) fun τ hτ ↦ ?_
  have hτ_ge := hmem τ hτ
  rw [planarFocusSol_eq_planarTwoZoneFlow_self htR z₀ τ w, planarTwoZoneFlow_def] at hτ_ge
  exact euclideanTwo_ext
    (by simp only [planarTwoZoneField_ofLp_zero, planarTwoZoneSlope_of_nonneg hτ_ge]) rfl

/-- Right-zone flow agreement (`flow_mem` form): if `planarTwoZoneFlow tL tR z₀ · w` stays in
`{0 ≤ x}` throughout `uIcc 0 T` (`|tR| < 2`), then `planarTwoZoneFlow tL tR z₀ T w` equals
`planarFocusSol tR z₀ T w`. -/
theorem planarTwoZoneFlow_eq_planarFocusSol_right_of_flow_mem {tL tR z₀ T : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (htR : |tR| < 2)
    (hmem : ∀ t ∈ Set.uIcc 0 T, 0 ≤ (planarTwoZoneFlow tL tR z₀ t w).ofLp 0) :
    planarTwoZoneFlow tL tR z₀ T w = planarFocusSol tR z₀ T w := by
  rw [planarFocusSol_eq_planarTwoZoneFlow_self htR z₀ T w, planarTwoZoneFlow_def,
    planarTwoZoneFlow_def]
  refine (TauCeti.flowOfLipschitz_apply_eq_of_eqOn (lipschitzWith_planarTwoZoneField tR tR z₀)
    (lipschitzWith_planarTwoZoneField tL tR z₀) fun τ hτ ↦ ?_).symm
  have hτ_ge := hmem τ hτ; rw [planarTwoZoneFlow_def] at hτ_ge
  exact euclideanTwo_ext
    (by simp only [planarTwoZoneField_ofLp_zero, planarTwoZoneSlope_of_nonneg hτ_ge]) rfl

/-- In the opposite-stability focus-focus regime `-2 < tL < 0 < tR < 2`, every periodic trajectory
enters both `{x < 0}` and `{x > 0}` strictly inside `(0, p.period)`. -/
theorem exists_neg_pos_of_periodicTrajectory_planarTwoZoneFlow {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀)) :
    (∃ t₁ ∈ Set.Ioo 0 p.period, (planarTwoZoneFlow tL tR z₀ t₁ p.point).ofLp 0 < 0) ∧
      (∃ t₂ ∈ Set.Ioo 0 p.period, 0 < (planarTwoZoneFlow tL tR z₀ t₂ p.point).ofLp 0) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hnot_eq : p.point ≠ planarTwoZoneEq tL tR z₀ := fun heq ↦ by
    obtain ⟨t, ht⟩ := p.exists_apply_ne; exact ht (by rw [heq, planarTwoZoneFlow_planarTwoZoneEq])
  have hcont : Continuous (fun t ↦ (planarTwoZoneFlow tL tR z₀ t p.point).ofLp 0) :=
    (continuous_ofLp_apply 0).comp
      ((planarTwoZoneFlow tL tR z₀).continuous continuous_id continuous_const)
  constructor
  · by_contra! hnonneg
    have hIcc : Set.Icc 0 p.period ⊆
        {t | 0 ≤ (planarTwoZoneFlow tL tR z₀ t p.point).ofLp 0} := by
      rw [← closure_Ioo p.period_pos.ne]
      exact (isClosed_le continuous_const hcont).closure_subset_iff.2 hnonneg
    have hsol := planarTwoZoneFlow_eq_planarFocusSol_right_of_flow_mem htR_abs
      (by rwa [uIcc_of_le p.period_pos.le])
    rw [p.apply_period] at hsol
    have hQ : focusQuadForm tR z₀ p.point =
        Real.exp (tR * p.period) * focusQuadForm tR z₀ p.point := by
      conv_lhs => rw [hsol]; exact focusQuadForm_planarFocusSol htR_abs z₀ p.period p.point
    have hexp : 1 < Real.exp (tR * p.period) := Real.one_lt_exp_iff.2 (mul_pos htR₁ p.period_pos)
    have hQ0 : focusQuadForm tR z₀ p.point = 0 := by
      nlinarith [focusQuadForm_nonneg htR_abs z₀ p.point]
    have hpt := (focusQuadForm_eq_zero_iff htR_abs).1 hQ0
    have hw0 : 0 ≤ p.point.ofLp 0 := by simpa using hIcc ⟨le_rfl, p.period_pos.le⟩
    have hz0 : 0 ≤ z₀ := by rw [hpt] at hw0; exact hw0
    exact hnot_eq (hpt.trans (euclideanTwo_ext rfl (planarTwoZoneSlope_of_nonneg hz0).symm))
  · by_contra! hnonpos
    have hIcc : Set.Icc 0 p.period ⊆
        {t | (planarTwoZoneFlow tL tR z₀ t p.point).ofLp 0 ≤ 0} := by
      rw [← closure_Ioo p.period_pos.ne]
      exact (isClosed_le hcont continuous_const).closure_subset_iff.2 hnonpos
    have hsol := planarTwoZoneFlow_eq_planarFocusSol_left_of_flow_mem htL_abs
      (by rwa [uIcc_of_le p.period_pos.le])
    rw [p.apply_period] at hsol
    have hQ : focusQuadForm tL z₀ p.point =
        Real.exp (tL * p.period) * focusQuadForm tL z₀ p.point := by
      conv_lhs => rw [hsol]; exact focusQuadForm_planarFocusSol htL_abs z₀ p.period p.point
    have hexp : Real.exp (tL * p.period) < 1 :=
      Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos htL₂ p.period_pos)
    have hQ0 : focusQuadForm tL z₀ p.point = 0 := by
      nlinarith [focusQuadForm_nonneg htL_abs z₀ p.point]
    have hpt := (focusQuadForm_eq_zero_iff htL_abs).1 hQ0
    have hw0 : p.point.ofLp 0 ≤ 0 := by simpa using hIcc ⟨le_rfl, p.period_pos.le⟩
    have hz0 : z₀ ≤ 0 := by rw [hpt] at hw0; exact hw0
    exact hnot_eq (hpt.trans (euclideanTwo_ext rfl (planarTwoZoneSlope_of_nonpos hz0).symm))

/-! ### 3. Exact return map and center-focus dichotomy at `z₀ = 0` -/

private theorem planarFocusSol_zero_y_axis_ofLp_zero (s v t : ℝ) :
    (planarFocusSol s 0 t (WithLp.toLp 2 ![0, v])).ofLp 0 =
      -(2 * v / Real.sqrt (4 - s ^ 2)) * Real.exp (s * t / 2) * Real.sin (focusFreq s * t) := by
  simp [planarFocusSol_ofLp_zero]; ring

private theorem mul_focusFreq_le_pi {s τ : ℝ} (hs : |s| < 2) (hτ : τ ≤ Real.pi / focusFreq s) :
    focusFreq s * τ ≤ Real.pi := by
  have hξ := focusFreq_pos hs
  exact (mul_le_mul_of_nonneg_left hτ hξ.le).trans_eq (mul_div_cancel₀ Real.pi hξ.ne')

private theorem mul_focusFreq_lt_pi {s τ : ℝ} (hs : |s| < 2) (hτ : τ < Real.pi / focusFreq s) :
    focusFreq s * τ < Real.pi := by
  have hξ := focusFreq_pos hs
  exact (mul_lt_mul_of_pos_left hτ hξ).trans_eq (mul_div_cancel₀ Real.pi hξ.ne')

private theorem planarTwoZoneFlow_zero_eq_planarFocusSol_left_on_half_period
    {tL tR y t : ℝ} (htL : |tL| < 2) (hy : 0 < y)
    (ht : t ∈ Set.Icc 0 (Real.pi / focusFreq tL)) :
    planarTwoZoneFlow tL tR 0 t (WithLp.toLp 2 ![0, y]) =
      planarFocusSol tL 0 t (WithLp.toLp 2 ![0, y]) := by
  have hD : 0 < Real.sqrt (4 - tL ^ 2) := Real.sqrt_pos.2 (four_sub_sq_pos htL)
  refine planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem htL fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ; rw [planarFocusSol_zero_y_axis_ofLp_zero]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (focusFreq_pos htL).le hτ.1) (mul_focusFreq_le_pi htL (hτ.2.trans ht.2))
  have hpos : 0 ≤ (2 * y / Real.sqrt (4 - tL ^ 2)) * Real.exp (tL * τ / 2) *
      Real.sin (focusFreq tL * τ) := by positivity
  linarith

private theorem planarTwoZoneFlow_zero_eq_planarFocusSol_right_on_half_period
    {tL tR y₁ t : ℝ} (htR : |tR| < 2) (hy₁ : 0 < y₁)
    (ht : t ∈ Set.Icc 0 (Real.pi / focusFreq tR)) :
    planarTwoZoneFlow tL tR 0 t (WithLp.toLp 2 ![0, -y₁]) =
      planarFocusSol tR 0 t (WithLp.toLp 2 ![0, -y₁]) := by
  have hD : 0 < Real.sqrt (4 - tR ^ 2) := Real.sqrt_pos.2 (four_sub_sq_pos htR)
  refine planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem htR fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ; rw [planarFocusSol_zero_y_axis_ofLp_zero]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (focusFreq_pos htR).le hτ.1) (mul_focusFreq_le_pi htR (hτ.2.trans ht.2))
  rw [show -(2 * -y₁ / Real.sqrt (4 - tR ^ 2)) = 2 * y₁ / Real.sqrt (4 - tR ^ 2) by ring]
  positivity

/-- Starting at `(0, y)` (`0 < y`) when `z₀ = 0` and `|tL| < 2`, the trajectory stays strictly in
`{x < 0}` throughout `(0, π / focusFreq tL)`. -/
theorem planarTwoZoneFlow_zero_ofLp_zero_neg_of_mem_Ioo_left {tL tR y t : ℝ}
    (htL : |tL| < 2) (hy : 0 < y) (ht : t ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) :
    (planarTwoZoneFlow tL tR 0 t (WithLp.toLp 2 ![0, y])).ofLp 0 < 0 := by
  rw [planarTwoZoneFlow_zero_eq_planarFocusSol_left_on_half_period htL hy ⟨ht.1.le, ht.2.le⟩,
    planarFocusSol_zero_y_axis_ofLp_zero]
  have hD : 0 < Real.sqrt (4 - tL ^ 2) := Real.sqrt_pos.2 (four_sub_sq_pos htL)
  have hsin := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (focusFreq_pos htL) ht.1) (mul_focusFreq_lt_pi htL ht.2)
  have hpos : 0 < (2 * y / Real.sqrt (4 - tL ^ 2)) * Real.exp (tL * t / 2) *
      Real.sin (focusFreq tL * t) := by positivity
  linarith

/-- Left half-return map at `z₀ = 0` (`|tL| < 2`, `0 < y`): at time `π / focusFreq tL`, `(0, y)`
reaches `(0, -exp(weightedTrace tL * π) * y)`. -/
theorem planarTwoZoneFlow_zero_half_return_left {tL tR y : ℝ} (htL : |tL| < 2) (hy : 0 < y) :
    planarTwoZoneFlow tL tR 0 (Real.pi / focusFreq tL) (WithLp.toLp 2 ![0, y]) =
      WithLp.toLp 2 ![0, -Real.exp (weightedTrace tL * Real.pi) * y] := by
  have hξ : 0 < focusFreq tL := focusFreq_pos htL
  rw [planarTwoZoneFlow_zero_eq_planarFocusSol_left_on_half_period htL hy
    ⟨div_nonneg Real.pi_pos.le hξ.le, le_rfl⟩]
  have hθ : focusFreq tL * (Real.pi / focusFreq tL) = Real.pi := mul_div_cancel₀ Real.pi hξ.ne'
  apply euclideanTwo_ext
  · simp [hθ]
  · rw [planarFocusSol_ofLp_one, hθ, Real.cos_pi, Real.sin_pi, mul_pi_div_focusFreq_div_two]; simp

/-- Starting at `(0, -y₁)` (`0 < y₁`) when `z₀ = 0` and `|tR| < 2`, the trajectory stays strictly
in `{x > 0}` throughout `(0, π / focusFreq tR)`. -/
theorem planarTwoZoneFlow_zero_ofLp_zero_pos_of_mem_Ioo_right {tL tR y₁ t : ℝ}
    (htR : |tR| < 2) (hy₁ : 0 < y₁) (ht : t ∈ Set.Ioo 0 (Real.pi / focusFreq tR)) :
    0 < (planarTwoZoneFlow tL tR 0 t (WithLp.toLp 2 ![0, -y₁])).ofLp 0 := by
  rw [planarTwoZoneFlow_zero_eq_planarFocusSol_right_on_half_period htR hy₁ ⟨ht.1.le, ht.2.le⟩,
    planarFocusSol_zero_y_axis_ofLp_zero]
  have hD : 0 < Real.sqrt (4 - tR ^ 2) := Real.sqrt_pos.2 (four_sub_sq_pos htR)
  have hsin := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (focusFreq_pos htR) ht.1) (mul_focusFreq_lt_pi htR ht.2)
  rw [show -(2 * -y₁ / Real.sqrt (4 - tR ^ 2)) = 2 * y₁ / Real.sqrt (4 - tR ^ 2) by ring]
  positivity

/-- Right half-return map at `z₀ = 0` (`|tR| < 2`, `0 < y₁`): at time `π / focusFreq tR`,
`(0, -y₁)` reaches `(0, exp(weightedTrace tR * π) * y₁)`. -/
theorem planarTwoZoneFlow_zero_half_return_right {tL tR y₁ : ℝ} (htR : |tR| < 2) (hy₁ : 0 < y₁) :
    planarTwoZoneFlow tL tR 0 (Real.pi / focusFreq tR) (WithLp.toLp 2 ![0, -y₁]) =
      WithLp.toLp 2 ![0, Real.exp (weightedTrace tR * Real.pi) * y₁] := by
  have hξ : 0 < focusFreq tR := focusFreq_pos htR
  rw [planarTwoZoneFlow_zero_eq_planarFocusSol_right_on_half_period htR hy₁
    ⟨div_nonneg Real.pi_pos.le hξ.le, le_rfl⟩]
  have hθ : focusFreq tR * (Real.pi / focusFreq tR) = Real.pi := mul_div_cancel₀ Real.pi hξ.ne'
  apply euclideanTwo_ext
  · simp [hθ]
  · rw [planarFocusSol_ofLp_one, hθ, Real.cos_pi, Real.sin_pi, mul_pi_div_focusFreq_div_two]; simp

/-- Full Poincaré return map on `{0} × (0, ∞)` at `z₀ = 0` (`|tL| < 2`, `|tR| < 2`, `0 < y`). -/
theorem planarTwoZoneFlow_zero_full_return {tL tR y : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hy : 0 < y) :
    planarTwoZoneFlow tL tR 0 (Real.pi / focusFreq tL + Real.pi / focusFreq tR)
        (WithLp.toLp 2 ![0, y]) =
      WithLp.toLp 2 ![0, Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi) * y] := by
  rw [add_comm (Real.pi / focusFreq tL), Flow.map_add,
    planarTwoZoneFlow_zero_half_return_left htL hy]
  have hy₁ : 0 < Real.exp (weightedTrace tL * Real.pi) * y := mul_pos (Real.exp_pos _) hy
  have hneg : WithLp.toLp 2 ![0, -Real.exp (weightedTrace tL * Real.pi) * y] =
      WithLp.toLp 2 ![0, -(Real.exp (weightedTrace tL * Real.pi) * y)] :=
    euclideanTwo_ext rfl (by simp)
  rw [hneg, planarTwoZoneFlow_zero_half_return_right htR hy₁]
  refine euclideanTwo_ext rfl ?_
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- Iterated Poincaré return map at `z₀ = 0` after `n : ℕ` full revolutions from `(0, y)`
(`0 < y`). -/
theorem planarTwoZoneFlow_zero_nsmul_full_return {tL tR y : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hy : 0 < y) (n : ℕ) :
    planarTwoZoneFlow tL tR 0 (n • (Real.pi / focusFreq tL + Real.pi / focusFreq tR))
        (WithLp.toLp 2 ![0, y]) =
      WithLp.toLp 2 ![0, Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi) ^ n * y] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul', Flow.map_add, ih]
    have hyn : 0 < Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi) ^ n * y :=
      mul_pos (pow_pos (Real.exp_pos _) n) hy
    rw [planarTwoZoneFlow_zero_full_return htL htR hyn]
    refine euclideanTwo_ext rfl ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, pow_succ']; ring

private theorem planarFocusSol_zero_neg_state (s t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    planarFocusSol s 0 t (-w) = -planarFocusSol s 0 t w := by
  apply euclideanTwo_ext <;> simp [planarFocusSol_ofLp_zero, planarFocusSol_ofLp_one] <;> ring

private theorem planarFocusSol_zero_wronskian {s : ℝ} (hs : |s| < 2) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w.ofLp 0 * (planarFocusSol s 0 t w).ofLp 1 - w.ofLp 1 * (planarFocusSol s 0 t w).ofLp 0 =
      Real.exp (s * t / 2) * (focusQuadForm s 0 w / focusFreq s) * Real.sin (focusFreq s * t) := by
  have hD_ne : Real.sqrt (4 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (four_sub_sq_pos hs)).ne'
  rw [planarFocusSol_ofLp_zero, planarFocusSol_ofLp_one, focusQuadForm_def, focusFreq_def]
  field_simp [hD_ne]; ring

private theorem exists_hit_switching_of_ofLp_zero_pos {s : ℝ} (hs : |s| < 2)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : 0 < w.ofLp 0) :
    ∃ τ ∈ Set.Ioo 0 (Real.pi / focusFreq s),
      (∀ t ∈ Set.Icc 0 τ, 0 ≤ (planarFocusSol s 0 t w).ofLp 0) ∧
      (planarFocusSol s 0 τ w).ofLp 0 = 0 ∧ 0 < (planarFocusSol s 0 τ w).ofLp 1 := by
  have hξ : 0 < focusFreq s := focusFreq_pos hs
  set T := Real.pi / focusFreq s
  have hT_pos : 0 < T := div_pos Real.pi_pos hξ
  let X : ℝ → ℝ := fun t ↦ (planarFocusSol s 0 t w).ofLp 0
  have hX_cont : Continuous X := by simp only [X, planarFocusSol_ofLp_zero]; fun_prop
  have hX0 : X 0 = w.ofLp 0 := by simp [X]
  have hXT : X T < 0 := by
    have hθ : focusFreq s * T = Real.pi := mul_div_cancel₀ Real.pi hξ.ne'
    have hval : X T = -Real.exp (s * T / 2) * w.ofLp 0 := by
      simp only [X, planarFocusSol_ofLp_zero, hθ, Real.cos_pi, Real.sin_pi]; ring
    rw [hval]; nlinarith [Real.exp_pos (s * T / 2)]
  let S : Set ℝ := {t ∈ Set.Icc 0 T | X t ≤ 0}
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  set τ := sInf S
  have hτ_mem : τ ∈ S :=
    (isClosed_Icc.inter (isClosed_le hX_cont continuous_const)).csInf_mem
      ⟨T, ⟨hT_pos.le, le_rfl⟩, hXT.le⟩ hS_bdd
  have hτ_pos : 0 < τ := hτ_mem.1.1.lt_of_ne fun h0 ↦ by linarith [show X 0 ≤ 0 from h0 ▸ hτ_mem.2]
  have hIoo_pos : ∀ t ∈ Set.Ioo 0 τ, 0 ≤ X t := fun t ht ↦ by
    by_contra! hneg
    exact notMem_of_lt_csInf ht.2 hS_bdd ⟨⟨ht.1.le, ht.2.le.trans hτ_mem.1.2⟩, hneg.le⟩
  have hIcc_nonneg : Set.Icc 0 τ ⊆ {t | 0 ≤ X t} := by
    rw [← closure_Ioo hτ_pos.ne]
    exact (isClosed_le continuous_const hX_cont).closure_subset_iff.2 hIoo_pos
  have hXτ_zero : (planarFocusSol s 0 τ w).ofLp 0 = 0 :=
    le_antisymm hτ_mem.2 (hIcc_nonneg ⟨hτ_pos.le, le_rfl⟩)
  have hτ_lt_T : τ < T := hτ_mem.1.2.lt_of_ne fun hT_eq ↦ by
    have : X τ = 0 := hXτ_zero; rw [hT_eq] at this; linarith
  have hQ_pos : 0 < focusQuadForm s 0 w := (focusQuadForm_pos_iff hs).2 fun h0 ↦ by
    have : w.ofLp 0 = 0 := by rw [h0]; rfl
    linarith
  have hsin_pos : 0 < Real.sin (focusFreq s * τ) := by
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ hτ_pos) ?_
    calc focusFreq s * τ < focusFreq s * T := mul_lt_mul_of_pos_left hτ_lt_T hξ
      _ = Real.pi := mul_div_cancel₀ Real.pi hξ.ne'
  have hwron := planarFocusSol_zero_wronskian hs τ w
  rw [hXτ_zero, mul_zero, sub_zero] at hwron
  have hrhs_pos : 0 < Real.exp (s * τ / 2) * (focusQuadForm s 0 w / focusFreq s) *
      Real.sin (focusFreq s * τ) := by positivity
  exact ⟨τ, ⟨hτ_pos, hτ_lt_T⟩, hIcc_nonneg, hXτ_zero, by nlinarith⟩

/-- At `z₀ = 0` (`|tL| < 2`, `|tR| < 2`), every nonzero forward orbit reaches the positive
`y`-semiaxis `{(0, y) | 0 < y}`. -/
theorem exists_planarTwoZoneFlow_zero_eq_pos_y_axis {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ∃ τ ≥ 0, ∃ y > 0, planarTwoZoneFlow tL tR 0 τ w = WithLp.toLp 2 ![0, y] := by
  rcases lt_trichotomy (w.ofLp 0) 0 with hx_neg | hx_zero | hx_pos
  · obtain ⟨τ₁, hτ₁, hIcc, hxτ₁, hyτ₁⟩ :=
      exists_hit_switching_of_ofLp_zero_pos htL (show 0 < (-w).ofLp 0 from neg_pos.2 hx_neg)
    have hmem_left : ∀ t ∈ Set.uIcc 0 τ₁, (planarFocusSol tL 0 t w).ofLp 0 ≤ 0 := by
      rw [uIcc_of_le hτ₁.1.le]; intro t ht
      have h := hIcc t ht; rw [planarFocusSol_zero_neg_state] at h; exact neg_nonneg.1 h
    have hflow₁ := planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem (tR := tR) htL hmem_left
    rw [planarFocusSol_zero_neg_state] at hxτ₁ hyτ₁
    set y₁ := -(planarFocusSol tL 0 τ₁ w).ofLp 1
    have hy₁_pos : 0 < y₁ := hyτ₁
    have hpt₁ : planarTwoZoneFlow tL tR 0 τ₁ w = WithLp.toLp 2 ![0, -y₁] := by
      rw [hflow₁]; exact euclideanTwo_ext (neg_eq_zero.1 hxτ₁) (by simp [y₁])
    have hTR_nn : 0 ≤ Real.pi / focusFreq tR := div_nonneg Real.pi_pos.le (focusFreq_pos htR).le
    refine ⟨τ₁ + Real.pi / focusFreq tR, add_nonneg hτ₁.1.le hTR_nn,
      Real.exp (weightedTrace tR * Real.pi) * y₁, mul_pos (Real.exp_pos _) hy₁_pos, ?_⟩
    rw [add_comm τ₁, Flow.map_add, hpt₁, planarTwoZoneFlow_zero_half_return_right htR hy₁_pos]
  · have hy_ne : w.ofLp 1 ≠ 0 := fun hy0 ↦ hw (euclideanTwo_ext hx_zero hy0)
    rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
    · set y₁ := -w.ofLp 1
      have hy₁_pos : 0 < y₁ := neg_pos.2 hy_neg
      have hw_eq : w = WithLp.toLp 2 ![0, -y₁] := euclideanTwo_ext hx_zero (by simp [y₁])
      refine ⟨Real.pi / focusFreq tR, div_nonneg Real.pi_pos.le (focusFreq_pos htR).le,
        Real.exp (weightedTrace tR * Real.pi) * y₁, mul_pos (Real.exp_pos _) hy₁_pos, ?_⟩
      rw [hw_eq, planarTwoZoneFlow_zero_half_return_right htR hy₁_pos]
    · exact ⟨0, le_rfl, w.ofLp 1, hy_pos, by
        rw [Flow.map_zero_apply]; exact euclideanTwo_ext hx_zero rfl⟩
  · obtain ⟨τ₁, hτ₁, hIcc, hxτ₁, hyτ₁⟩ := exists_hit_switching_of_ofLp_zero_pos htR hx_pos
    have hflow₁ := planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem (tL := tL) htR
      (by rwa [uIcc_of_le hτ₁.1.le])
    exact ⟨τ₁, hτ₁.1.le, (planarFocusSol tR 0 τ₁ w).ofLp 1, hyτ₁,
      hflow₁.trans (euclideanTwo_ext hxτ₁ rfl)⟩

private theorem planarTwoZoneFlow_zero_not_pos_y_of_mem_Ioo_full_return {tL tR y y' t : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hy : 0 < y) (hy' : 0 < y')
    (ht : t ∈ Set.Ioo 0 (Real.pi / focusFreq tL + Real.pi / focusFreq tR)) :
    planarTwoZoneFlow tL tR 0 t (WithLp.toLp 2 ![0, y]) ≠ WithLp.toLp 2 ![0, y'] := by
  set TL := Real.pi / focusFreq tL
  rcases lt_trichotomy t TL with hlt | rfl | hgt
  · intro heq
    have hneg := planarTwoZoneFlow_zero_ofLp_zero_neg_of_mem_Ioo_left (tR := tR) htL hy ⟨ht.1, hlt⟩
    rw [heq] at hneg; exact lt_irrefl 0 hneg
  · intro heq
    rw [planarTwoZoneFlow_zero_half_return_left htL hy] at heq
    have h1 : -Real.exp (weightedTrace tL * Real.pi) * y = y' :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    linarith [mul_pos (Real.exp_pos (weightedTrace tL * Real.pi)) hy]
  · intro heq
    have hs_mem : t - TL ∈ Set.Ioo 0 (Real.pi / focusFreq tR) := ⟨sub_pos.2 hgt, by linarith [ht.2]⟩
    rw [show t = (t - TL) + TL by ring, Flow.map_add,
      planarTwoZoneFlow_zero_half_return_left htL hy] at heq
    set y₁ := Real.exp (weightedTrace tL * Real.pi) * y
    have hy₁ : 0 < y₁ := mul_pos (Real.exp_pos _) hy
    have hneg : WithLp.toLp 2 ![0, -Real.exp (weightedTrace tL * Real.pi) * y] =
        WithLp.toLp 2 ![0, -y₁] := euclideanTwo_ext rfl (by simp [y₁])
    rw [hneg] at heq
    have hpos := planarTwoZoneFlow_zero_ofLp_zero_pos_of_mem_Ioo_right (tL := tL) htR hy₁ hs_mem
    rw [heq] at hpos; exact lt_irrefl 0 hpos

/-- Global periodic center at `z₀ = 0` when `tL + tR = 0` (`|tL| < 2`, `|tR| < 2`): every `w ≠ 0`
has return period `π / focusFreq tL + π / focusFreq tR` and is not a rest point. -/
theorem planarTwoZoneFlow_zero_center_of_add_eq_zero {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hsum : tL + tR = 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    planarTwoZoneFlow tL tR 0 (Real.pi / focusFreq tL + Real.pi / focusFreq tR) w = w ∧
      ¬ ∀ t, planarTwoZoneFlow tL tR 0 t w = w := by
  have hw_sum : weightedTrace tL + weightedTrace tR = 0 :=
    (add_eq_zero_iff_weightedTrace_add_eq_zero (abs_lt.1 htL) (abs_lt.1 htR)).1 hsum
  obtain ⟨τ, -, y, hy, hτ⟩ := exists_planarTwoZoneFlow_zero_eq_pos_y_axis htL htR hw
  constructor
  · have hret : planarTwoZoneFlow tL tR 0 (Real.pi / focusFreq tL + Real.pi / focusFreq tR)
        (planarTwoZoneFlow tL tR 0 τ w) = planarTwoZoneFlow tL tR 0 τ w := by
      rw [hτ, planarTwoZoneFlow_zero_full_return htL htR hy, hw_sum, zero_mul, Real.exp_zero,
        one_mul]
    rw [Flow.apply_comm] at hret
    exact ((planarTwoZoneFlow tL tR 0).toHomeomorph τ).injective hret
  · rwa [forall_planarTwoZoneFlow_eq_self_iff, planarTwoZoneEq_zero]

private theorem isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_ne_zero {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hsum : tL + tR ≠ 0) :
    IsEmpty (Flow.ClosedOrbit (planarTwoZoneFlow tL tR 0)) := by
  refine ⟨Flow.ClosedOrbit.ind fun p ↦ ?_⟩
  have hp_ne : p.point ≠ 0 := fun hp0 ↦ by
    obtain ⟨t, ht⟩ := p.exists_apply_ne; exact ht (by rw [hp0, planarTwoZoneFlow_zero_zero])
  obtain ⟨τ, -, y, hy, hτ⟩ := exists_planarTwoZoneFlow_zero_eq_pos_y_axis htL htR hp_ne
  have hperiod : planarTwoZoneFlow tL tR 0 p.period (WithLp.toLp 2 ![0, y]) =
      WithLp.toLp 2 ![0, y] := by rw [← hτ, Flow.apply_comm, p.apply_period]
  set T₀ := Real.pi / focusFreq tL + Real.pi / focusFreq tR
  have hT₀_pos : 0 < T₀ :=
    add_pos (div_pos Real.pi_pos (focusFreq_pos htL)) (div_pos Real.pi_pos (focusFreq_pos htR))
  set n := ⌊p.period / T₀⌋₊
  have hn_le : (n : ℝ) * T₀ ≤ p.period :=
    (le_div_iff₀ hT₀_pos).1 (Nat.floor_le (div_nonneg p.period_pos.le hT₀_pos.le))
  have hlt_succ : p.period < ((n : ℝ) + 1) * T₀ :=
    (div_lt_iff₀ hT₀_pos).1 (Nat.lt_floor_add_one _)
  set r := p.period - (n : ℝ) * T₀
  have hr_nonneg : 0 ≤ r := sub_nonneg.2 hn_le
  have hp_decomp : p.period = r + n • T₀ := by rw [nsmul_eq_mul]; linarith
  set ρ := Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  rw [hp_decomp, Flow.map_add, planarTwoZoneFlow_zero_nsmul_full_return htL htR hy n] at hperiod
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · rw [← hr0, Flow.map_zero_apply] at hperiod
    have hn_ne : n ≠ 0 := fun hn0 ↦ p.period_pos.ne' (by rw [hp_decomp, ← hr0, hn0]; simp)
    have hpow_eq : ρ ^ n * y = y :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hperiod
    have hρn_one : ρ ^ n = 1 := by nlinarith
    have hρ_one : ρ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt1 | hgt1
      · exact (pow_lt_one₀ hρ_pos.le hlt1 hn_ne).ne hρn_one
      · exact (one_lt_pow₀ hgt1 hn_ne).ne' hρn_one
    have hexp_zero : (weightedTrace tL + weightedTrace tR) * Real.pi = 0 :=
      (Real.exp_eq_one_iff _).1 hρ_one
    have hw_zero : weightedTrace tL + weightedTrace tR = 0 :=
      (mul_eq_zero.1 hexp_zero).resolve_right Real.pi_pos.ne'
    exact hsum ((add_eq_zero_iff_weightedTrace_add_eq_zero (abs_lt.1 htL) (abs_lt.1 htR)).2 hw_zero)
  · exact planarTwoZoneFlow_zero_not_pos_y_of_mem_Ioo_full_return htL htR
      (mul_pos (pow_pos hρ_pos n) hy) hy ⟨hr_pos, by linarith⟩ hperiod

/-- Absence of closed orbits in the stable-focus regime `tL + tR < 0` at `z₀ = 0`
(`|tL| < 2`, `|tR| < 2`). -/
theorem isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_neg {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hsum : tL + tR < 0) :
    IsEmpty (Flow.ClosedOrbit (planarTwoZoneFlow tL tR 0)) :=
  isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_ne_zero htL htR hsum.ne

/-- In the stable-focus regime `tL + tR < 0` at `z₀ = 0` (`|tL| < 2`, `|tR| < 2`), the Poincaré
return iterates of `(0, y)` (`0 < y`) converge to `0` as `n → ∞`. -/
theorem tendsto_planarTwoZoneFlow_zero_nsmul_of_add_neg {tL tR y : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hsum : tL + tR < 0) (hy : 0 < y) :
    Tendsto
      (fun n : ℕ ↦ planarTwoZoneFlow tL tR 0
        (n • (Real.pi / focusFreq tL + Real.pi / focusFreq tR)) (WithLp.toLp 2 ![0, y]))
      atTop (𝓝 0) := by
  have hw_neg : weightedTrace tL + weightedTrace tR < 0 :=
    (add_neg_iff_weightedTrace_add_neg (abs_lt.1 htL) (abs_lt.1 htR)).1 hsum
  set ρ := Real.exp ((weightedTrace tL + weightedTrace tR) * Real.pi)
  have hρ_lt_one : ρ < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hw_neg Real.pi_pos)
  have hpow : Tendsto (fun n : ℕ ↦ ρ ^ n * y) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hρ_lt_one).mul_const y
  have hcont : Continuous (fun v : ℝ ↦ (WithLp.toLp 2 ![0, v] : EuclideanSpace ℝ (Fin 2))) := by
    simp_rw [toLp_two_eq_smul_add]; fun_prop
  have hzero : (WithLp.toLp 2 ![0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) = 0 :=
    euclideanTwo_ext rfl (by simp)
  have hvec : Tendsto (fun n : ℕ ↦ (WithLp.toLp 2 ![0, ρ ^ n * y] : EuclideanSpace ℝ (Fin 2)))
      atTop (𝓝 0) := by rw [← hzero]; exact hcont.continuousAt.tendsto.comp hpow
  exact hvec.congr' (Eventually.of_forall fun n ↦
    (planarTwoZoneFlow_zero_nsmul_full_return htL htR hy n).symm)

/-- Absence of closed orbits in the unstable-focus regime `0 < tL + tR` at `z₀ = 0`
(`|tL| < 2`, `|tR| < 2`). -/
theorem isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_pos {tL tR : ℝ}
    (htL : |tL| < 2) (htR : |tR| < 2) (hsum : 0 < tL + tR) :
    IsEmpty (Flow.ClosedOrbit (planarTwoZoneFlow tL tR 0)) :=
  isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_ne_zero htL htR hsum.ne'

end Dynamics
