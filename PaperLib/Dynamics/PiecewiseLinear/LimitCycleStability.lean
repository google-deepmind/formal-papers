module

public import PaperLib.Dynamics.PiecewiseLinear.BoundaryBifurcation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniqueness, Opposite-Side Non-Existence, and Fixed Points of Planar Two-Zone Limit Cycles

This module extends `PaperLib.Dynamics.PiecewiseLinear.BoundaryBifurcation` to establish the
global Poincaré-map and periodic-orbit properties of the planar continuous two-zone
piecewise-linear Liénard system $\dot{x} = f_{t_L, t_R}(x) - y$, $\dot{y} = x - z_0$ on
`EuclideanSpace ℝ (Fin 2)` in the opposite-stability focus-focus regime $-2 < t_L < 0 < t_R < 2$:

1. **Exact return-curve derivatives and Cauchy mean-value identity**: exact formulas for the
   derivatives of `hopfLikeLeftEntry`, `hopfLikeLeftExit`, and `hopfLikeRightExit`, global
   strict monotonicity/anti-monotonicity of the half-return curves, well-defined Poincaré map
   `hopfLikePoincare` at `z₀ = 1`, and the Cauchy mean-value ratio
   $\frac{P(y_2)^2 - P(y_1)^2}{y_2^2 - y_1^2} = \mathrm{e}^{t_L c_L + t_R c_R}$ showing strict
   concavity of $y^2 \mapsto P(y)^2$.
2. **Fixed-point uniqueness, opposite-side non-existence, and limit-cycle uniqueness**: strict
   expansion $y < P(y)$ when $t_L + t_R > 0$, a unique positive fixed point of `hopfLikePoincare`
   when $t_L + t_R < 0$, empty `Flow.ClosedOrbit` on the non-bifurcating side ($z_0 \le 0$ when
   $t_L + t_R < 0$, and $z_0 \ge 0$ when $t_L + t_R > 0$), unique closed-orbit support
   (`c₁.support = c₂.support`), and
   `Subsingleton { c : Flow.ClosedOrbit ... // c.IsPrimitive }` on the bifurcating side.

## References

* Jordi Penalva, Mathieu Desroches, Antonio E. Teruel, Catalina Vich, *Slow passage through a
  Hopf-like bifurcation in piecewise linear systems: application to elliptic bursting*,
  arXiv:2111.12416 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Metric
open scoped Topology

namespace Dynamics

/-! ### Private Euclidean and trigonometric helpers -/

private theorem euclideanTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private theorem norm_sq_euclideanTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem mul_focusFreq_pos_lt_pi {s t : ℝ} (hs : |s| < 2)
    (ht : t ∈ Set.Ioo 0 (Real.pi / focusFreq s)) :
    0 < focusFreq s * t ∧ focusFreq s * t < Real.pi := by
  have hξ := focusFreq_pos hs
  exact ⟨mul_pos hξ ht.1,
    (mul_lt_mul_of_pos_left ht.2 hξ).trans_eq (mul_div_cancel₀ Real.pi hξ.ne')⟩

private theorem mul_focusFreq_pi_lt_two_pi {s τ : ℝ} (hs : |s| < 2)
    (hτ : τ ∈ Set.Ioo (Real.pi / focusFreq s) (2 * Real.pi / focusFreq s)) :
    Real.pi < focusFreq s * τ ∧ focusFreq s * τ < 2 * Real.pi := by
  have hξ := focusFreq_pos hs
  exact ⟨(mul_div_cancel₀ Real.pi hξ.ne').symm.trans_lt (mul_lt_mul_of_pos_left hτ.1 hξ),
    (mul_lt_mul_of_pos_left hτ.2 hξ).trans_eq (mul_div_cancel₀ (2 * Real.pi) hξ.ne')⟩

private theorem sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ}
    (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) : Real.sin x < 0 := by
  have hpos : 0 < Real.sin (x - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) (by linarith)
  rw [Real.sin_sub_pi] at hpos; linarith

/-! ### 1. Exact return-curve derivatives, strict monotonicity, and Cauchy ratio -/

/-- Exact derivative of `Dynamics.hopfLikeLeftEntry s` at any `t` with
`Real.sin (focusFreq s * t) ≠ 0`:
`(hopfLikeLeftEntry s)' t = focusFreq s * exp (-s * t / 2) * hopfLikeLeftExit s t / sin (ξ t)`. -/
theorem hasDerivAt_hopfLikeLeftEntry {s t : ℝ} (hsin : Real.sin (focusFreq s * t) ≠ 0) :
    HasDerivAt (hopfLikeLeftEntry s)
      (focusFreq s * Real.exp (-s * t / 2) * hopfLikeLeftExit s t /
        Real.sin (focusFreq s * t)) t := by
  have heq : hopfLikeLeftEntry s = fun r ↦ -hopfLikeRightEntry s r :=
    funext fun r ↦ by rw [hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry, neg_neg]
  rw [heq]
  refine (hasDerivAt_hopfLikeRightEntry hsin).neg.congr_deriv ?_
  have hexp_mul : Real.exp (-(s * t / 2)) * Real.exp (s * t / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hopfLikeLeftExit_def]
  field_simp [hsin]
  calc focusFreq s *
      (focusFreq s * 2 -
        Real.exp (-(s * t / 2)) *
          (s * Real.sin (focusFreq s * t) + focusFreq s * 2 * Real.cos (focusFreq s * t)))
      = focusFreq s ^ 2 * 2 * (Real.exp (-(s * t / 2)) * Real.exp (s * t / 2)) -
          focusFreq s * Real.exp (-(s * t / 2)) *
            (s * Real.sin (focusFreq s * t) + focusFreq s * 2 * Real.cos (focusFreq s * t)) := by
            rw [hexp_mul, mul_one]; ring
    _ = focusFreq s * Real.exp (-(s * t / 2)) *
          (-(s * Real.sin (focusFreq s * t)) +
            focusFreq s * 2 * (Real.exp (s * t / 2) - Real.cos (focusFreq s * t))) := by ring

/-- Exact derivative of `Dynamics.hopfLikeLeftExit s` at any `t` with
`Real.sin (focusFreq s * t) ≠ 0`:
`(hopfLikeLeftExit s)' t = focusFreq s * exp (s * t / 2) * hopfLikeLeftEntry s t / sin (ξ t)`. -/
theorem hasDerivAt_hopfLikeLeftExit {s t : ℝ} (hsin : Real.sin (focusFreq s * t) ≠ 0) :
    HasDerivAt (hopfLikeLeftExit s)
      (focusFreq s * Real.exp (s * t / 2) * hopfLikeLeftEntry s t /
        Real.sin (focusFreq s * t)) t := by
  have heq : hopfLikeLeftExit s = hopfLikeLeftEntry (-s) := by
    funext r
    simp only [hopfLikeLeftExit_def, hopfLikeLeftEntry_def, focusFreq_neg]; ring_nf
  rw [heq]
  have hsin' : Real.sin (focusFreq (-s) * t) ≠ 0 := by rwa [focusFreq_neg]
  refine (hasDerivAt_hopfLikeLeftEntry hsin').congr_deriv ?_
  have heq_ex : hopfLikeLeftExit (-s) t = hopfLikeLeftEntry s t := by
    simp only [hopfLikeLeftExit_def, hopfLikeLeftEntry_def, focusFreq_neg]; ring_nf
  rw [focusFreq_neg, heq_ex, neg_neg]

/-- Exact derivative of `Dynamics.hopfLikeRightExit tR` at any `τ` with
`Real.sin (focusFreq tR * τ) ≠ 0`:
`(hopfLikeRightExit tR)' τ = focusFreq tR * exp (tR * τ / 2) * hopfLikeRightEntry tR τ / sin (ξ τ)`.
-/
theorem hasDerivAt_hopfLikeRightExit {tR τ : ℝ} (hsin : Real.sin (focusFreq tR * τ) ≠ 0) :
    HasDerivAt (hopfLikeRightExit tR)
      (focusFreq tR * Real.exp (tR * τ / 2) * hopfLikeRightEntry tR τ /
        Real.sin (focusFreq tR * τ)) τ := by
  have heq : hopfLikeRightExit tR = fun r ↦ -hopfLikeLeftExit tR r :=
    funext fun r ↦ hopfLikeRightExit_eq_neg_hopfLikeLeftExit tR r
  rw [heq]
  refine (hasDerivAt_hopfLikeLeftExit hsin).neg.congr_deriv ?_
  rw [hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry]; ring

/-- Strict monotonicity of `Dynamics.hopfLikeLeftEntry tL` on `(0, π / focusFreq tL)`
for `-2 < tL < 0`. -/
theorem strictMonoOn_hopfLikeLeftEntry {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) :
    StrictMonoOn (hopfLikeLeftEntry tL) (Set.Ioo 0 (Real.pi / focusFreq tL)) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / focusFreq tL))
    (continuousOn_hopfLikeLeftEntry htL_abs) fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs
  have hsin_pos : 0 < Real.sin (focusFreq tL * s) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [(hasDerivAt_hopfLikeLeftEntry hsin_pos.ne').deriv]
  exact div_pos (mul_pos (mul_pos hξ (Real.exp_pos _)) (hopfLikeLeftExit_pos htL₁ htL₂ hs))
    hsin_pos

/-- Strict monotonicity of `Dynamics.hopfLikeLeftExit tL` on `(0, π / focusFreq tL)`
for `-2 < tL < 0`. -/
theorem strictMonoOn_hopfLikeLeftExit {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) :
    StrictMonoOn (hopfLikeLeftExit tL) (Set.Ioo 0 (Real.pi / focusFreq tL)) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hξ := focusFreq_pos htL_abs
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / focusFreq tL))
    (continuousOn_hopfLikeLeftExit htL_abs) fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs
  have hsin_pos : 0 < Real.sin (focusFreq tL * s) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [(hasDerivAt_hopfLikeLeftExit hsin_pos.ne').deriv]
  exact div_pos (mul_pos (mul_pos hξ (Real.exp_pos _)) (hopfLikeLeftEntry_pos htL₁ htL₂ hs))
    hsin_pos

/-- Global strict anti-monotonicity of `Dynamics.hopfLikeRightEntry tR` on all of
`(π / focusFreq tR, 2 * π / focusFreq tR)` for `0 < tR < 2`. -/
theorem strictAntiOn_hopfLikeRightEntry {tR : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    StrictAntiOn (hopfLikeRightEntry tR)
      (Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR)) := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  refine strictAntiOn_of_deriv_neg
    (convex_Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR))
    (continuousOn_hopfLikeRightEntry htR_abs) fun τ hτ ↦ ?_
  rw [interior_Ioo] at hτ
  obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 := sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi
  have hd : HasDerivAt (hopfLikeRightEntry tR)
      (-(focusFreq tR * Real.exp (-tR * τ / 2) * hopfLikeLeftExit tR τ /
        Real.sin (focusFreq tR * τ))) τ := by
    have heq : hopfLikeRightEntry tR = fun r ↦ -hopfLikeLeftEntry tR r :=
      funext fun r ↦ hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry tR r
    rw [heq]; exact (hasDerivAt_hopfLikeLeftEntry hsin_neg.ne).neg
  rw [hd.deriv]
  have hexit := hopfLikeRightExit_pos htR₁ htR₂ hτ
  rw [hopfLikeRightExit_eq_neg_hopfLikeLeftExit] at hexit
  have hleft_neg : hopfLikeLeftExit tR τ < 0 := by linarith
  exact neg_lt_zero.2 (div_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos hξ (Real.exp_pos _)) hleft_neg) hsin_neg)

/-- Strict anti-monotonicity of `Dynamics.hopfLikeRightExit tR` on the positive-entry locus
`{ τ ∈ Ioo (π / ξ_R) (2π / ξ_R) | 0 ≤ hopfLikeRightEntry tR τ }`. -/
theorem strictAntiOn_hopfLikeRightExit_of_entry_nonneg {tR τa τb : ℝ}
    (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hτa : τa ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR))
    (hτb : τb ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR))
    (hb_nn : 0 ≤ hopfLikeRightEntry tR τb) :
    StrictAntiOn (hopfLikeRightExit tR) (Set.Icc τa τb) := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξ := focusFreq_pos htR_abs
  have hsub : Set.Icc τa τb ⊆ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
    fun τ hτ ↦ ⟨hτa.1.trans_le hτ.1, hτ.2.trans_lt hτb.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc τa τb)
    ((continuousOn_hopfLikeRightExit htR_abs).mono hsub) fun τ hτ ↦ ?_
  rw [interior_Icc] at hτ
  have hτ_Ioo : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
    hsub ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ_Ioo
  have hsin_neg : Real.sin (focusFreq tR * τ) < 0 := sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi
  have hentry_pos : 0 < hopfLikeRightEntry tR τ :=
    hb_nn.trans_lt ((strictAntiOn_hopfLikeRightEntry htR₁ htR₂) hτ_Ioo hτb hτ.2)
  rw [(hasDerivAt_hopfLikeRightExit hsin_neg.ne).deriv]
  exact div_neg_of_pos_of_neg (mul_pos (mul_pos hξ (Real.exp_pos _)) hentry_pos) hsin_neg

/-- Unique existence of the left-zone transit time `s ∈ (0, π / focusFreq tL)` matching any entry
height `y₀ > 0` for `-2 < tL < 0`. -/
theorem exists_unique_hopfLikeLeftEntry_eq {tL y₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (hy₀ : 0 < y₀) :
    ∃! s ∈ Set.Ioo 0 (Real.pi / focusFreq tL), hopfLikeLeftEntry tL s = y₀ := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have hTL_pos : 0 < Real.pi / focusFreq tL := div_pos Real.pi_pos (focusFreq_pos htL_abs)
  obtain ⟨sa, hsa_lt, hsa_mem⟩ :=
    ((tendsto_order.1 (tendsto_hopfLikeLeftEntry_nhdsGT_zero htL₁ htL₂)).2 y₀ hy₀ |>.and
      (Ioo_mem_nhdsGT hTL_pos)).exists
  obtain ⟨sb, hsb_gt, hsb_mem⟩ :=
    ((tendsto_atTop.1 (tendsto_hopfLikeLeftEntry_nhdsLT_pi htL₁ htL₂) (y₀ + 1)).and
      (Ioo_mem_nhdsLT hsa_mem.2)).exists
  have hsub : Set.Icc sa sb ⊆ Set.Ioo 0 (Real.pi / focusFreq tL) :=
    fun s hs ↦ ⟨hsa_mem.1.trans_le hs.1, hs.2.trans_lt hsb_mem.2⟩
  obtain ⟨s, hs_cc, hs_eq⟩ := intermediate_value_Icc hsb_mem.1.le
    ((continuousOn_hopfLikeLeftEntry htL_abs).mono hsub) ⟨hsa_lt.le, by linarith⟩
  refine ⟨s, ⟨hsub hs_cc, hs_eq⟩, fun s' ⟨hs'_Ioo, hs'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_hopfLikeLeftEntry htL₁ htL₂).injOn hs'_Ioo (hsub hs_cc)
    (hs'_eq.trans hs_eq.symm)

/-- Unique existence of the right-zone transit time `τ ∈ (π / focusFreq tR, 2π / focusFreq tR)`
matching any entry depth `y₁ : ℝ` for `0 < tR < 2`. -/
theorem exists_unique_hopfLikeRightEntry_eq {tR y₁ : ℝ} (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    ∃! τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR),
      hopfLikeRightEntry tR τ = y₁ := by
  obtain ⟨τ, hτ_Ioo, hτ_eq⟩ := exists_hopfLikeRightEntry_eq htR₁ htR₂ (y₁ := y₁)
  exact ⟨τ, ⟨hτ_Ioo, hτ_eq⟩, fun τ' ⟨hτ'_Ioo, hτ'_eq⟩ ↦
    (strictAntiOn_hopfLikeRightEntry htR₁ htR₂).injOn hτ'_Ioo hτ_Ioo (hτ'_eq.trans hτ_eq.symm)⟩

/-- Left-zone half-return transit time `s(y₀) ∈ (0, π / focusFreq tL)` at `z₀ = 1`
for `-2 < tL < 0` and `y₀ > 0` (`hopfLikeLeftEntry tL (hopfLikeLeftTime tL y₀) = y₀`). -/
noncomputable def hopfLikeLeftTime (tL y₀ : ℝ) : ℝ :=
  if h : -2 < tL ∧ tL < 0 ∧ 0 < y₀ then
    Classical.choose (exists_unique_hopfLikeLeftEntry_eq h.1 h.2.1 h.2.2)
  else 0

/-- Right-zone half-return transit time `τ(y₀) ∈ (π / focusFreq tR, 2π / focusFreq tR)` at
`z₀ = 1` matching `hopfLikeLeftExit tL (hopfLikeLeftTime tL y₀)`. -/
noncomputable def hopfLikeRightTime (tL tR y₀ : ℝ) : ℝ :=
  if h : 0 < tR ∧ tR < 2 then
    Classical.choose
      (exists_unique_hopfLikeRightEntry_eq h.1 h.2
        (y₁ := hopfLikeLeftExit tL (hopfLikeLeftTime tL y₀)))
  else 0

/-- Full Poincaré return map `y₀ ↦ P(y₀)` on `{0} × (0, ∞)` at `z₀ = 1`: starting from `(0, y₀)`,
the orbit traverses `{x ≤ 0}` in time `hopfLikeLeftTime tL y₀` to `(0, -y₁)` and `{x ≥ 0}` in time
`hopfLikeRightTime tL tR y₀` back to `(0, hopfLikePoincare tL tR y₀)`. -/
noncomputable def hopfLikePoincare (tL tR y₀ : ℝ) : ℝ :=
  hopfLikeRightExit tR (hopfLikeRightTime tL tR y₀)

/-- Definitional expansion of `Dynamics.hopfLikePoincare`. -/
theorem hopfLikePoincare_def (tL tR y₀ : ℝ) :
    hopfLikePoincare tL tR y₀ = hopfLikeRightExit tR (hopfLikeRightTime tL tR y₀) := by rfl

/-- Definitional properties of `Dynamics.hopfLikeLeftTime`. -/
theorem hopfLikeLeftTime_spec {tL y₀ : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) (hy₀ : 0 < y₀) :
    hopfLikeLeftTime tL y₀ ∈ Set.Ioo 0 (Real.pi / focusFreq tL) ∧
      hopfLikeLeftEntry tL (hopfLikeLeftTime tL y₀) = y₀ := by
  have h : -2 < tL ∧ tL < 0 ∧ 0 < y₀ := ⟨htL₁, htL₂, hy₀⟩
  simpa [hopfLikeLeftTime, h] using
    (Classical.choose_spec (exists_unique_hopfLikeLeftEntry_eq htL₁ htL₂ hy₀)).1

/-- Left-inverse identity `hopfLikeLeftEntry tL (hopfLikeLeftTime tL y₀) = y₀`. -/
@[simp] theorem hopfLikeLeftEntry_hopfLikeLeftTime {tL y₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (hy₀ : 0 < y₀) :
    hopfLikeLeftEntry tL (hopfLikeLeftTime tL y₀) = y₀ :=
  (hopfLikeLeftTime_spec htL₁ htL₂ hy₀).2

/-- Default zero value of `Dynamics.hopfLikeLeftTime` for nonpositive entry height `y₀ ≤ 0`
(the definition is guarded on `-2 < tL ∧ tL < 0 ∧ 0 < y₀`). -/
@[simp] theorem hopfLikeLeftTime_of_nonpos {tL y₀ : ℝ} (hy₀ : y₀ ≤ 0) :
    hopfLikeLeftTime tL y₀ = 0 := by
  have hn : ¬ (-2 < tL ∧ tL < 0 ∧ 0 < y₀) := fun h ↦ hy₀.not_gt h.2.2
  simp [hopfLikeLeftTime, hn]

/-- Uniqueness characterization of `Dynamics.hopfLikeLeftTime`. -/
theorem hopfLikeLeftTime_eq_of_eq {tL s y₀ : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0)
    (hs : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) (heq : hopfLikeLeftEntry tL s = y₀) :
    hopfLikeLeftTime tL y₀ = s := by
  have hy₀ : 0 < y₀ := heq ▸ hopfLikeLeftEntry_pos htL₁ htL₂ hs
  have hspec := hopfLikeLeftTime_spec htL₁ htL₂ hy₀
  exact (strictMonoOn_hopfLikeLeftEntry htL₁ htL₂).injOn hspec.1 hs (hspec.2.trans heq.symm)

/-- Right-inverse identity `hopfLikeLeftTime tL (hopfLikeLeftEntry tL s) = s`. -/
@[simp] theorem hopfLikeLeftTime_hopfLikeLeftEntry {tL s : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (hs : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL)) :
    hopfLikeLeftTime tL (hopfLikeLeftEntry tL s) = s :=
  hopfLikeLeftTime_eq_of_eq htL₁ htL₂ hs rfl

/-- Strict monotonicity of `y₀ ↦ hopfLikeLeftTime tL y₀` on `(0, ∞)`. -/
theorem hopfLikeLeftTime_strictMono {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) :
    StrictMonoOn (hopfLikeLeftTime tL) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 := hopfLikeLeftTime_spec htL₁ htL₂ hy₁
  have h2 := hopfLikeLeftTime_spec htL₁ htL₂ hy₂
  by_contra! hge
  have hle := (strictMonoOn_hopfLikeLeftEntry htL₁ htL₂).monotoneOn h2.1 h1.1 hge
  linarith [h1.2, h2.2]

/-- Default zero value of `Dynamics.hopfLikeRightTime` for nonpositive right-zone trace `tR ≤ 0`
(unlike `hopfLikeLeftTime_of_nonpos`, which guards `y₀ ≤ 0`, `hopfLikeRightTime` is guarded only
on `0 < tR ∧ tR < 2`). -/
@[simp] theorem hopfLikeRightTime_of_nonpos {tL tR y₀ : ℝ} (htR : tR ≤ 0) :
    hopfLikeRightTime tL tR y₀ = 0 := by
  have hn : ¬ (0 < tR ∧ tR < 2) := fun h ↦ htR.not_gt h.1
  simp [hopfLikeRightTime, hn]

/-- Definitional properties of `Dynamics.hopfLikeRightTime`. -/
theorem hopfLikeRightTime_spec {tL tR y₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hy₀ : 0 < y₀) :
    hopfLikeRightTime tL tR y₀ ∈
        Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) ∧
      hopfLikeRightEntry tR (hopfLikeRightTime tL tR y₀) =
        hopfLikeLeftExit tL (hopfLikeLeftTime tL y₀) ∧
      0 < hopfLikeRightEntry tR (hopfLikeRightTime tL tR y₀) := by
  have h : 0 < tR ∧ tR < 2 := ⟨htR₁, htR₂⟩
  have hc := (Classical.choose_spec
    (exists_unique_hopfLikeRightEntry_eq htR₁ htR₂
      (y₁ := hopfLikeLeftExit tL (hopfLikeLeftTime tL y₀)))).1
  have hspecL := (hopfLikeLeftTime_spec htL₁ htL₂ hy₀).1
  have heq : hopfLikeRightTime tL tR y₀ =
      Classical.choose (exists_unique_hopfLikeRightEntry_eq htR₁ htR₂
        (y₁ := hopfLikeLeftExit tL (hopfLikeLeftTime tL y₀))) := by
    simp [hopfLikeRightTime, h]
  rw [heq]
  refine ⟨hc.1, hc.2, ?_⟩
  rw [hc.2]
  exact hopfLikeLeftExit_pos htL₁ htL₂ hspecL

/-- Strict anti-monotonicity of `y₀ ↦ hopfLikeRightTime tL tR y₀` on `(0, ∞)`. -/
theorem hopfLikeRightTime_strictAnti {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    StrictAntiOn (hopfLikeRightTime tL tR) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hs_lt := hopfLikeLeftTime_strictMono htL₁ htL₂ hy₁ hy₂ hlt
  have hs1 := (hopfLikeLeftTime_spec htL₁ htL₂ hy₁).1
  have hs2 := (hopfLikeLeftTime_spec htL₁ htL₂ hy₂).1
  have hex_lt : hopfLikeLeftExit tL (hopfLikeLeftTime tL y₁) <
      hopfLikeLeftExit tL (hopfLikeLeftTime tL y₂) :=
    strictMonoOn_hopfLikeLeftExit htL₁ htL₂ hs1 hs2 hs_lt
  have hr1 := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₁
  have hr2 := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₂
  by_contra! hle
  have hanti := (strictAntiOn_hopfLikeRightEntry htR₁ htR₂).antitoneOn hr1.1 hr2.1 hle
  linarith [hr1.2.1, hr2.2.1]

/-- Exact full-return formula for `Dynamics.planarTwoZoneFlow tL tR 1` starting at `(0, y₀)`
with `y₀ > 0`. -/
theorem planarTwoZoneFlow_one_full_return {tL tR y₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hy₀ : 0 < y₀) :
    planarTwoZoneFlow tL tR 1 (hopfLikeLeftTime tL y₀ + hopfLikeRightTime tL tR y₀)
        (WithLp.toLp 2 ![0, y₀]) =
      WithLp.toLp 2 ![0, hopfLikePoincare tL tR y₀] := by
  obtain ⟨hs_mem, hs_eq⟩ := hopfLikeLeftTime_spec htL₁ htL₂ hy₀
  obtain ⟨hτ_mem, hτ_eq, hτ_pos⟩ := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₀
  have hL := planarTwoZoneFlow_one_half_return_left (tR := tR) htL₁ htL₂ hs_mem
  rw [hs_eq] at hL
  rw [add_comm, Flow.map_add, hL]
  have hmid : (WithLp.toLp 2 ![0, -hopfLikeLeftExit tL (hopfLikeLeftTime tL y₀)] :
      EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![0, -hopfLikeRightEntry tR (hopfLikeRightTime tL tR y₀)] :=
    euclideanTwo_ext rfl (by simp only [Matrix.cons_val_one, hτ_eq])
  rw [hmid, planarTwoZoneFlow_one_half_return_right htR₁ htR₂ hτ_mem hτ_pos]
  rfl

/-- Uniform positive lower bound `tR / 2 < hopfLikePoincare tL tR y₀` for all `y₀ > 0`. -/
theorem half_lt_hopfLikePoincare {tL tR y₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hy₀ : 0 < y₀) :
    tR / 2 < hopfLikePoincare tL tR y₀ :=
  half_lt_hopfLikeRightExit htR₁ htR₂
    (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₀).1

/-- Strict monotonicity of `Dynamics.hopfLikePoincare tL tR` on `(0, ∞)`. -/
theorem strictMonoOn_hopfLikePoincare {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    StrictMonoOn (hopfLikePoincare tL tR) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hτ_lt := hopfLikeRightTime_strictAnti htL₁ htL₂ htR₁ htR₂ hy₁ hy₂ hlt
  have hr1 := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₁
  have hr2 := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₂
  exact (strictAntiOn_hopfLikeRightExit_of_entry_nonneg htR₁ htR₂ hr2.1 hr1.1
    hr1.2.2.le) ⟨le_rfl, hτ_lt.le⟩ ⟨hτ_lt.le, le_rfl⟩ hτ_lt

/-- Continuity of `y₀ ↦ hopfLikeLeftTime tL y₀` on `(0, ∞)`. -/
theorem continuousOn_hopfLikeLeftTime {tL : ℝ} (htL₁ : -2 < tL) (htL₂ : tL < 0) :
    ContinuousOn (hopfLikeLeftTime tL) (Set.Ioi 0) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun u x hux ↦ ?_
  have hs_mem : ∀ n : ℕ, hopfLikeLeftTime tL (u n) ∈ Set.Ioo 0 (Real.pi / focusFreq tL) :=
    fun n ↦ (hopfLikeLeftTime_spec htL₁ htL₂ (u n).property).1
  have hx_mem := (hopfLikeLeftTime_spec htL₁ htL₂ x.property).1
  have hx_pos : 0 < (x : ℝ) := x.property
  have hux' : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (x : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hux
  have hbdd : ∃ a b : ℝ, a ∈ Set.Ioo 0 (Real.pi / focusFreq tL) ∧
      b ∈ Set.Ioo 0 (Real.pi / focusFreq tL) ∧ a ≤ b ∧
      ∀ᶠ n in atTop, hopfLikeLeftTime tL (u n) ∈ Set.Icc a b := by
    have hlo := (tendsto_order.1 hux').1 ((x : ℝ) / 2) (half_lt_self hx_pos)
    have hhi := (tendsto_order.1 hux').2 ((x : ℝ) + 1) (by linarith)
    have hx_half_pos : 0 < (x : ℝ) / 2 := half_pos hx_pos
    have hx1_pos : 0 < (x : ℝ) + 1 := by linarith
    refine ⟨hopfLikeLeftTime tL ((x : ℝ) / 2), hopfLikeLeftTime tL ((x : ℝ) + 1),
      (hopfLikeLeftTime_spec htL₁ htL₂ hx_half_pos).1,
      (hopfLikeLeftTime_spec htL₁ htL₂ hx1_pos).1,
      (hopfLikeLeftTime_strictMono htL₁ htL₂ hx_half_pos hx1_pos (by linarith)).le, ?_⟩
    filter_upwards [hlo, hhi] with n hn1 hn2
    have hun_pos : 0 < (u n : ℝ) := (u n).property
    exact ⟨(hopfLikeLeftTime_strictMono htL₁ htL₂ hx_half_pos hun_pos hn1).le,
      (hopfLikeLeftTime_strictMono htL₁ htL₂ hun_pos hx1_pos hn2).le⟩
  obtain ⟨a, b, ha_mem, hb_mem, _, hIcc⟩ := hbdd
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hIcc)
  have hsubseq : ∃ s0 ∈ Set.Icc a b, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ hopfLikeLeftTime tL (u (ns (φ k)))) atTop (𝓝 s0) := by
    obtain ⟨s0, hs0, φ0, hφ0, hlim0⟩ := isCompact_Icc.tendsto_subseq
      (x := fun k ↦ hopfLikeLeftTime tL (u (ns (k + N)))) fun k ↦ hN (k + N) (Nat.le_add_left N k)
    exact ⟨s0, hs0, fun k ↦ φ0 k + N, hφ0.add_const N, hlim0⟩
  obtain ⟨s0, hs0, φ, hφ_mono, hsub⟩ := hsubseq
  have hs0_Ioo : s0 ∈ Set.Ioo 0 (Real.pi / focusFreq tL) :=
    ⟨ha_mem.1.trans_le hs0.1, hs0.2.trans_lt hb_mem.2⟩
  have hcont_L := (continuousOn_hopfLikeLeftEntry htL_abs).continuousWithinAt hs0_Ioo
  have h_lhs : Tendsto (fun k ↦ hopfLikeLeftEntry tL (hopfLikeLeftTime tL (u (ns (φ k))))) atTop
      (𝓝 (hopfLikeLeftEntry tL s0)) :=
    hcont_L.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hsub,
      Eventually.of_forall fun k ↦ hs_mem _⟩)
  have h_eq : (fun k ↦ hopfLikeLeftEntry tL (hopfLikeLeftTime tL (u (ns (φ k))))) =
      (fun k ↦ (u (ns (φ k)) : ℝ)) :=
    funext fun k ↦ (hopfLikeLeftTime_spec htL₁ htL₂ (u _).property).2
  rw [h_eq] at h_lhs
  have h_rhs : Tendsto (fun k ↦ (u (ns (φ k)) : ℝ)) atTop (𝓝 (x : ℝ)) :=
    (continuous_subtypeVal.tendsto x).comp (hux.comp (hns.comp hφ_mono.tendsto_atTop))
  have heq_val : hopfLikeLeftEntry tL s0 = hopfLikeLeftEntry tL (hopfLikeLeftTime tL x) :=
    (tendsto_nhds_unique h_lhs h_rhs).trans (hopfLikeLeftTime_spec htL₁ htL₂ x.property).2.symm
  have hs_eq : s0 = hopfLikeLeftTime tL x :=
    (strictMonoOn_hopfLikeLeftEntry htL₁ htL₂).injOn hs0_Ioo hx_mem heq_val
  refine ⟨φ, ?_⟩
  simpa [Set.domRestrict, Function.comp_def, hs_eq] using hsub

/-- Continuity of `y₀ ↦ hopfLikeRightTime tL tR y₀` on `(0, ∞)`. -/
theorem continuousOn_hopfLikeRightTime {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    ContinuousOn (hopfLikeRightTime tL tR) (Set.Ioi 0) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hcont_y1 : ContinuousOn (fun y₀ ↦ hopfLikeLeftExit tL (hopfLikeLeftTime tL y₀))
      (Set.Ioi 0) :=
    (continuousOn_hopfLikeLeftExit htL_abs).comp (continuousOn_hopfLikeLeftTime htL₁ htL₂)
      fun y₀ hy₀ ↦ (hopfLikeLeftTime_spec htL₁ htL₂ hy₀).1
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun u x hux ↦ ?_
  have hx_pos : 0 < (x : ℝ) := x.property
  have hux' : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (x : ℝ)) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hux
  have hbdd : ∃ a b : ℝ, a ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) ∧
      b ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) ∧ a ≤ b ∧
      ∀ᶠ n in atTop, hopfLikeRightTime tL tR (u n) ∈ Set.Icc a b := by
    have hlo := (tendsto_order.1 hux').1 ((x : ℝ) / 2) (half_lt_self hx_pos)
    have hhi := (tendsto_order.1 hux').2 ((x : ℝ) + 1) (by linarith)
    have hx_half_pos : 0 < (x : ℝ) / 2 := half_pos hx_pos
    have hx1_pos : 0 < (x : ℝ) + 1 := by linarith
    refine ⟨hopfLikeRightTime tL tR ((x : ℝ) + 1), hopfLikeRightTime tL tR ((x : ℝ) / 2),
      (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hx1_pos).1,
      (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hx_half_pos).1,
      (hopfLikeRightTime_strictAnti htL₁ htL₂ htR₁ htR₂ hx_half_pos hx1_pos
        (by linarith)).le, ?_⟩
    filter_upwards [hlo, hhi] with n hn1 hn2
    have hun_pos : 0 < (u n : ℝ) := (u n).property
    exact ⟨(hopfLikeRightTime_strictAnti htL₁ htL₂ htR₁ htR₂ hun_pos hx1_pos hn2).le,
      (hopfLikeRightTime_strictAnti htL₁ htL₂ htR₁ htR₂ hx_half_pos hun_pos hn1).le⟩
  obtain ⟨a, b, ha_mem, hb_mem, _, hIcc⟩ := hbdd
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hIcc)
  have hsubseq : ∃ τ0 ∈ Set.Icc a b, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ hopfLikeRightTime tL tR (u (ns (φ k)))) atTop (𝓝 τ0) := by
    obtain ⟨τ0, hτ0, φ0, hφ0, hlim0⟩ := isCompact_Icc.tendsto_subseq
      (x := fun k ↦ hopfLikeRightTime tL tR (u (ns (k + N)))) fun k ↦ hN (k + N)
        (Nat.le_add_left N k)
    exact ⟨τ0, hτ0, fun k ↦ φ0 k + N, hφ0.add_const N, hlim0⟩
  obtain ⟨τ0, hτ0, φ, hφ_mono, hsub⟩ := hsubseq
  have hτ0_Ioo : τ0 ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
    ⟨ha_mem.1.trans_le hτ0.1, hτ0.2.trans_lt hb_mem.2⟩
  have hcont_R := (continuousOn_hopfLikeRightEntry htR_abs).continuousWithinAt hτ0_Ioo
  have h_lhs : Tendsto
      (fun k ↦ hopfLikeRightEntry tR (hopfLikeRightTime tL tR (u (ns (φ k))))) atTop
      (𝓝 (hopfLikeRightEntry tR τ0)) :=
    hcont_R.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hsub,
      Eventually.of_forall fun k ↦ (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ (u _).property).1⟩)
  have h_eq : (fun k ↦ hopfLikeRightEntry tR (hopfLikeRightTime tL tR (u (ns (φ k))))) =
      (fun k ↦ hopfLikeLeftExit tL (hopfLikeLeftTime tL (u (ns (φ k))))) :=
    funext fun k ↦ (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ (u _).property).2.1
  rw [h_eq] at h_lhs
  have h_u_sub : Tendsto (fun k ↦ (u (ns (φ k)) : ℝ)) atTop (𝓝 (x : ℝ)) :=
    (continuous_subtypeVal.tendsto x).comp (hux.comp (hns.comp hφ_mono.tendsto_atTop))
  have h_rhs : Tendsto (fun k ↦ hopfLikeLeftExit tL (hopfLikeLeftTime tL (u (ns (φ k))))) atTop
      (𝓝 (hopfLikeLeftExit tL (hopfLikeLeftTime tL x))) :=
    (hcont_y1.continuousWithinAt x.property).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h_u_sub, Eventually.of_forall fun k ↦ (u _).property⟩)
  have heq_val : hopfLikeRightEntry tR τ0 =
      hopfLikeRightEntry tR (hopfLikeRightTime tL tR x) :=
    (tendsto_nhds_unique h_lhs h_rhs).trans
      (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ x.property).2.1.symm
  have hτ_eq : τ0 = hopfLikeRightTime tL tR x :=
    (strictAntiOn_hopfLikeRightEntry htR₁ htR₂).injOn hτ0_Ioo
      (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ x.property).1 heq_val
  refine ⟨φ, ?_⟩
  simpa [Set.domRestrict, Function.comp_def, hτ_eq] using hsub

/-- Continuity of `Dynamics.hopfLikePoincare tL tR` on `(0, ∞)`. -/
theorem continuousOn_hopfLikePoincare {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) :
    ContinuousOn (hopfLikePoincare tL tR) (Set.Ioi 0) := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  exact (continuousOn_hopfLikeRightExit htR_abs).comp
    (continuousOn_hopfLikeRightTime htL₁ htL₂ htR₁ htR₂)
    fun y₀ hy₀ ↦ (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₀).1

/-- **Cauchy mean-value squared-ratio identity** for `Dynamics.hopfLikePoincare tL tR`:
for `0 < y₁ < y₂`, there exist `c_L ∈ (s₁, s₂)` and `c_R ∈ (τ₂, τ₁)` such that
`P(y₂)^2 - P(y₁)^2 = exp (tL * c_L + tR * c_R) * (y₂^2 - y₁^2)`. -/
theorem hopfLikePoincare_sq_sub_sq {tL tR y₁ y₂ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂) :
    ∃ cL ∈ Set.Ioo (hopfLikeLeftTime tL y₁) (hopfLikeLeftTime tL y₂),
      ∃ cR ∈ Set.Ioo (hopfLikeRightTime tL tR y₂) (hopfLikeRightTime tL tR y₁),
        hopfLikePoincare tL tR y₂ ^ 2 - hopfLikePoincare tL tR y₁ ^ 2 =
          Real.exp (tL * cL + tR * cR) * (y₂ ^ 2 - y₁ ^ 2) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hξL := focusFreq_pos htL_abs
  have hξR := focusFreq_pos htR_abs
  have hy₂ : 0 < y₂ := hy₁.trans hy₁₂
  set s₁ := hopfLikeLeftTime tL y₁
  set s₂ := hopfLikeLeftTime tL y₂
  set τ₁ := hopfLikeRightTime tL tR y₁
  set τ₂ := hopfLikeRightTime tL tR y₂
  have hs₁ := hopfLikeLeftTime_spec htL₁ htL₂ hy₁
  have hs₂ := hopfLikeLeftTime_spec htL₁ htL₂ hy₂
  have hs₁₂ : s₁ < s₂ := hopfLikeLeftTime_strictMono htL₁ htL₂ hy₁ hy₂ hy₁₂
  have hτ₁ := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₁
  have hτ₂ := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₂
  have hτ₂₁ : τ₂ < τ₁ := hopfLikeRightTime_strictAnti htL₁ htL₂ htR₁ htR₂ hy₁ hy₂ hy₁₂
  have hsubL : Set.Icc s₁ s₂ ⊆ Set.Ioo 0 (Real.pi / focusFreq tL) :=
    fun s hs ↦ ⟨hs₁.1.1.trans_le hs.1, hs.2.trans_lt hs₂.1.2⟩
  have hsubR : Set.Icc τ₂ τ₁ ⊆
      Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
    fun τ hτ ↦ ⟨hτ₂.1.1.trans_le hτ.1, hτ.2.trans_lt hτ₁.1.2⟩
  let fL := fun s ↦ hopfLikeLeftExit tL s ^ 2
  let gL := fun s ↦ hopfLikeLeftEntry tL s ^ 2
  let fL' := fun s ↦ 2 * hopfLikeLeftExit tL s *
    (focusFreq tL * Real.exp (tL * s / 2) * hopfLikeLeftEntry tL s / Real.sin (focusFreq tL * s))
  let gL' := fun s ↦ 2 * hopfLikeLeftEntry tL s *
    (focusFreq tL * Real.exp (-tL * s / 2) * hopfLikeLeftExit tL s / Real.sin (focusFreq tL * s))
  have hfL_c : ContinuousOn fL (Set.Icc s₁ s₂) :=
    ((continuousOn_hopfLikeLeftExit htL_abs).mono hsubL).pow 2
  have hgL_c : ContinuousOn gL (Set.Icc s₁ s₂) :=
    ((continuousOn_hopfLikeLeftEntry htL_abs).mono hsubL).pow 2
  have hfL_d : ∀ s ∈ Set.Ioo s₁ s₂, HasDerivAt fL (fL' s) s := fun s hs ↦ by
    have hs_Ioo : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL) := hsubL ⟨hs.1.le, hs.2.le⟩
    obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs_Ioo
    have hsin : Real.sin (focusFreq tL * s) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
    have hd := hasDerivAt_hopfLikeLeftExit hsin
    have hmul : HasDerivAt (fun r ↦ hopfLikeLeftExit tL r * hopfLikeLeftExit tL r) (fL' s) s :=
      (hd.mul hd).congr_deriv (by dsimp [fL']; ring)
    simpa only [← sq] using hmul
  have hgL_d : ∀ s ∈ Set.Ioo s₁ s₂, HasDerivAt gL (gL' s) s := fun s hs ↦ by
    have hs_Ioo : s ∈ Set.Ioo 0 (Real.pi / focusFreq tL) := hsubL ⟨hs.1.le, hs.2.le⟩
    obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL_abs hs_Ioo
    have hsin : Real.sin (focusFreq tL * s) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
    have hd := hasDerivAt_hopfLikeLeftEntry hsin
    have hmul : HasDerivAt (fun r ↦ hopfLikeLeftEntry tL r * hopfLikeLeftEntry tL r) (gL' s) s :=
      (hd.mul hd).congr_deriv (by dsimp [gL']; ring)
    simpa only [← sq] using hmul
  obtain ⟨cL, hcL_mem, hcL_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope fL fL' hs₁₂
    hfL_c hfL_d gL gL' hgL_c hgL_d
  have hcL_Ioo : cL ∈ Set.Ioo 0 (Real.pi / focusFreq tL) :=
    ⟨hs₁.1.1.trans hcL_mem.1, hcL_mem.2.trans hs₂.1.2⟩
  have hgL'_pos : 0 < gL' cL := by
    obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL_abs hcL_Ioo
    have hsin_pos : 0 < Real.sin (focusFreq tL * cL) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    have he0 := hopfLikeLeftEntry_pos htL₁ htL₂ hcL_Ioo
    have he1 := hopfLikeLeftExit_pos htL₁ htL₂ hcL_Ioo
    dsimp [gL']
    exact mul_pos (mul_pos two_pos he0)
      (div_pos (mul_pos (mul_pos hξL (Real.exp_pos _)) he1) hsin_pos)
  have hmid_ratio : fL s₂ - fL s₁ = Real.exp (tL * cL) * (gL s₂ - gL s₁) := by
    have hg_ne : gL' cL ≠ 0 := hgL'_pos.ne'
    have hf_ratio : fL' cL / gL' cL = Real.exp (tL * cL) := by
      have hc_sin : Real.sin (focusFreq tL * cL) ≠ 0 := by
        obtain ⟨h0, hpi⟩ := mul_focusFreq_pos_lt_pi htL_abs hcL_Ioo
        exact (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
      have he0 := (hopfLikeLeftEntry_pos htL₁ htL₂ hcL_Ioo).ne'
      have he1 := (hopfLikeLeftExit_pos htL₁ htL₂ hcL_Ioo).ne'
      dsimp [fL', gL']
      field_simp [hc_sin, he0, he1, hξL.ne']
      rw [← Real.exp_add]; ring_nf
    have hg_lt : gL s₁ < gL s₂ := by
      dsimp [gL]; rw [hs₁.2, hs₂.2]; exact pow_lt_pow_left₀ hy₁₂ hy₁.le two_ne_zero
    have hg_diff : gL s₂ - gL s₁ ≠ 0 := (sub_pos.2 hg_lt).ne'
    have hcL_div : (fL s₂ - fL s₁) / (gL s₂ - gL s₁) = fL' cL / gL' cL := by
      rw [div_eq_div_iff hg_diff hg_ne, ← hcL_eq, mul_comm]
    calc fL s₂ - fL s₁
        = ((fL s₂ - fL s₁) / (gL s₂ - gL s₁)) * (gL s₂ - gL s₁) := (div_mul_cancel₀ _ hg_diff).symm
      _ = (fL' cL / gL' cL) * (gL s₂ - gL s₁) := by rw [hcL_div]
      _ = Real.exp (tL * cL) * (gL s₂ - gL s₁) := by rw [hf_ratio]
  let fR := fun τ ↦ hopfLikeRightExit tR τ ^ 2
  let gR := fun τ ↦ hopfLikeRightEntry tR τ ^ 2
  let fR' := fun τ ↦ 2 * hopfLikeRightExit tR τ *
    (focusFreq tR * Real.exp (tR * τ / 2) * hopfLikeRightEntry tR τ / Real.sin (focusFreq tR * τ))
  let gR' := fun τ ↦ 2 * hopfLikeRightEntry tR τ *
    (focusFreq tR * Real.exp (-tR * τ / 2) * hopfLikeRightExit tR τ / Real.sin (focusFreq tR * τ))
  have hfR_c : ContinuousOn fR (Set.Icc τ₂ τ₁) :=
    ((continuousOn_hopfLikeRightExit htR_abs).mono hsubR).pow 2
  have hgR_c : ContinuousOn gR (Set.Icc τ₂ τ₁) :=
    ((continuousOn_hopfLikeRightEntry htR_abs).mono hsubR).pow 2
  have hfR_d : ∀ τ ∈ Set.Ioo τ₂ τ₁, HasDerivAt fR (fR' τ) τ := fun τ hτ ↦ by
    have hτ_Ioo : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
      hsubR ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ_Ioo
    have hsin : Real.sin (focusFreq tR * τ) ≠ 0 := (sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi).ne
    have hd := hasDerivAt_hopfLikeRightExit hsin
    have hmul : HasDerivAt (fun r ↦ hopfLikeRightExit tR r * hopfLikeRightExit tR r) (fR' τ) τ :=
      (hd.mul hd).congr_deriv (by dsimp [fR']; ring)
    simpa only [← sq] using hmul
  have hgR_d : ∀ τ ∈ Set.Ioo τ₂ τ₁, HasDerivAt gR (gR' τ) τ := fun τ hτ ↦ by
    have hτ_Ioo : τ ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
      hsubR ⟨hτ.1.le, hτ.2.le⟩
    obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hτ_Ioo
    have hsin : Real.sin (focusFreq tR * τ) ≠ 0 := (sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi).ne
    have hderiv_entry : HasDerivAt (hopfLikeRightEntry tR)
        (focusFreq tR * Real.exp (-tR * τ / 2) * hopfLikeRightExit tR τ /
          Real.sin (focusFreq tR * τ)) τ := by
      have heq : hopfLikeRightEntry tR = fun r ↦ -hopfLikeLeftEntry tR r :=
        funext fun r ↦ hopfLikeRightEntry_eq_neg_hopfLikeLeftEntry tR r
      rw [heq]; refine (hasDerivAt_hopfLikeLeftEntry hsin).neg.congr_deriv ?_
      rw [hopfLikeRightExit_eq_neg_hopfLikeLeftExit]; ring
    have hmul : HasDerivAt (fun r ↦ hopfLikeRightEntry tR r * hopfLikeRightEntry tR r)
        (gR' τ) τ := (hderiv_entry.mul hderiv_entry).congr_deriv (by dsimp [gR']; ring)
    simpa only [← sq] using hmul
  obtain ⟨cR, hcR_mem, hcR_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope fR fR' hτ₂₁
    hfR_c hfR_d gR gR' hgR_c hgR_d
  have hcR_Ioo : cR ∈ Set.Ioo (Real.pi / focusFreq tR) (2 * Real.pi / focusFreq tR) :=
    ⟨hτ₂.1.1.trans hcR_mem.1, hcR_mem.2.trans hτ₁.1.2⟩
  have hRE_pos : 0 < hopfLikeRightEntry tR cR :=
    lt_trans hτ₁.2.2 ((strictAntiOn_hopfLikeRightEntry htR₁ htR₂) hcR_Ioo hτ₁.1 hcR_mem.2)
  have hRX_pos : 0 < hopfLikeRightExit tR cR := hopfLikeRightExit_pos htR₁ htR₂ hcR_Ioo
  have hsinR_neg : Real.sin (focusFreq tR * cR) < 0 := by
    obtain ⟨hpi, h2pi⟩ := mul_focusFreq_pi_lt_two_pi htR_abs hcR_Ioo
    exact sin_neg_of_pi_lt_of_lt_two_pi hpi h2pi
  have hgR'_neg : gR' cR < 0 := by
    dsimp [gR']
    exact mul_neg_of_pos_of_neg (mul_pos two_pos hRE_pos)
      (div_neg_of_pos_of_neg (mul_pos (mul_pos hξR (Real.exp_pos _)) hRX_pos) hsinR_neg)
  have hright_ratio : fR τ₂ - fR τ₁ = Real.exp (tR * cR) * (gR τ₂ - gR τ₁) := by
    have hf_ratio : fR' cR / gR' cR = Real.exp (tR * cR) := by
      dsimp [fR', gR']
      field_simp [hsinR_neg.ne, hRE_pos.ne', hRX_pos.ne', hξR.ne']
      rw [← Real.exp_add]; ring_nf
    have hg_lt : gR τ₁ < gR τ₂ := by
      dsimp [gR]; rw [hτ₁.2.1, hτ₂.2.1]
      have h1_lt : hopfLikeLeftExit tL s₁ < hopfLikeLeftExit tL s₂ :=
        strictMonoOn_hopfLikeLeftExit htL₁ htL₂ hs₁.1 hs₂.1 hs₁₂
      have h1_pos := hopfLikeLeftExit_pos htL₁ htL₂ hs₁.1
      exact pow_lt_pow_left₀ h1_lt h1_pos.le two_ne_zero
    have hg_diff : gR τ₂ - gR τ₁ ≠ 0 := (sub_pos.2 hg_lt).ne'
    have hcR_div : (fR τ₂ - fR τ₁) / (gR τ₂ - gR τ₁) = fR' cR / gR' cR := by
      rw [div_eq_div_iff hg_diff hgR'_neg.ne, ← neg_sub (fR τ₁) (fR τ₂),
        ← neg_sub (gR τ₁) (gR τ₂)]
      calc -(fR τ₁ - fR τ₂) * gR' cR
          = -((fR τ₁ - fR τ₂) * gR' cR) := neg_mul _ _
        _ = -((gR τ₁ - gR τ₂) * fR' cR) := congrArg Neg.neg hcR_eq.symm
        _ = fR' cR * -(gR τ₁ - gR τ₂) := by ring
    calc fR τ₂ - fR τ₁
        = ((fR τ₂ - fR τ₁) / (gR τ₂ - gR τ₁)) * (gR τ₂ - gR τ₁) := (div_mul_cancel₀ _ hg_diff).symm
      _ = (fR' cR / gR' cR) * (gR τ₂ - gR τ₁) := by rw [hcR_div]
      _ = Real.exp (tR * cR) * (gR τ₂ - gR τ₁) := by rw [hf_ratio]
  refine ⟨cL, hcL_mem, cR, hcR_mem, ?_⟩
  have hlink1 : gR τ₂ = fL s₂ := by dsimp [gR, fL]; rw [hτ₂.2.1]
  have hlink2 : gR τ₁ = fL s₁ := by dsimp [gR, fL]; rw [hτ₁.2.1]
  have hP1 : fR τ₁ = hopfLikePoincare tL tR y₁ ^ 2 := rfl
  have hP2 : fR τ₂ = hopfLikePoincare tL tR y₂ ^ 2 := rfl
  have hy1_eq : gL s₁ = y₁ ^ 2 := by dsimp [gL]; rw [hs₁.2]
  have hy2_eq : gL s₂ = y₂ ^ 2 := by dsimp [gL]; rw [hs₂.2]
  rw [← hP2, ← hP1, hright_ratio, hlink1, hlink2, hmid_ratio, hy2_eq, hy1_eq, ← mul_assoc,
    ← Real.exp_add, add_comm (tR * cR) (tL * cL)]

/-- **Strict concavity of `y² ↦ P(y)²`** (`hopfLikePoincare_secant_strictAnti`): for any
`0 < y₁ < y₂ < y₃`, `(P(y₃)² - P(y₂)²) / (y₃² - y₂²) < (P(y₂)² - P(y₁)²) / (y₂² - y₁²)`. -/
theorem hopfLikePoincare_secant_strictAnti {tL tR y₁ y₂ y₃ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃) :
    (hopfLikePoincare tL tR y₃ ^ 2 - hopfLikePoincare tL tR y₂ ^ 2) / (y₃ ^ 2 - y₂ ^ 2) <
      (hopfLikePoincare tL tR y₂ ^ 2 - hopfLikePoincare tL tR y₁ ^ 2) / (y₂ ^ 2 - y₁ ^ 2) := by
  have hy₂ : 0 < y₂ := hy₁.trans hy₁₂
  obtain ⟨cL₁, hcL₁, cR₁, hcR₁, hrat₁⟩ :=
    hopfLikePoincare_sq_sub_sq htL₁ htL₂ htR₁ htR₂ hy₁ hy₁₂
  obtain ⟨cL₂, hcL₂, cR₂, hcR₂, hrat₂⟩ :=
    hopfLikePoincare_sq_sub_sq htL₁ htL₂ htR₁ htR₂ hy₂ hy₂₃
  have hd₁ : y₂ ^ 2 - y₁ ^ 2 ≠ 0 := by nlinarith
  have hd₂ : y₃ ^ 2 - y₂ ^ 2 ≠ 0 := by nlinarith
  rw [hrat₁, hrat₂, mul_div_cancel_right₀ _ hd₁, mul_div_cancel_right₀ _ hd₂, Real.exp_lt_exp]
  have hL : cL₁ < cL₂ := hcL₁.2.trans hcL₂.1
  have hR : cR₂ < cR₁ := hcR₂.2.trans hcR₁.1
  nlinarith

/-! ### 2. Wrong-side non-existence, limit-cycle uniqueness, and fixed point -/

/-- When `-2 < tL < 0 < tR < 2` and `0 < tL + tR`, the Poincaré map satisfies `y < P(y)`
for every `y > 0`. -/
theorem lt_hopfLikePoincare_of_add_pos {tL tR y : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hy : 0 < y) :
    y < hopfLikePoincare tL tR y := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hw_pos : 0 < weightedTrace tL + weightedTrace tR :=
    (add_pos_iff_weightedTrace_add_pos (abs_lt.1 htL_abs) (abs_lt.1 htR_abs)).1 hsum
  by_contra! hle
  set y₀ := min (y / 2) (tR / 4)
  have hy₀ : 0 < y₀ := lt_min (half_pos hy) (by positivity)
  have hy₀_lt : y₀ < y := (min_le_left _ _).trans_lt (half_lt_self hy)
  have hPy₀ : y₀ < hopfLikePoincare tL tR y₀ :=
    ((min_le_right _ _).trans_lt (by linarith)).trans
      (half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ hy₀)
  obtain ⟨cL, hcL, cR, hcR, hrat⟩ :=
    hopfLikePoincare_sq_sub_sq htL₁ htL₂ htR₁ htR₂ hy₀ hy₀_lt
  have hP_pos := half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ hy
  have hlhs_lt : hopfLikePoincare tL tR y ^ 2 - hopfLikePoincare tL tR y₀ ^ 2 < y ^ 2 - y₀ ^ 2 := by
    have h1 : hopfLikePoincare tL tR y ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (lt_trans (by positivity) hP_pos).le hle 2
    have h2 : y₀ ^ 2 < hopfLikePoincare tL tR y₀ ^ 2 := pow_lt_pow_left₀ hPy₀ hy₀.le two_ne_zero
    linarith
  have hs_lt : cL < Real.pi / focusFreq tL :=
    hcL.2.trans (hopfLikeLeftTime_spec htL₁ htL₂ hy).1.2
  have hτ_gt : Real.pi / focusFreq tR < cR :=
    lt_trans (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy).1.1 hcR.1
  have hexp_pos : 0 < tL * cL + tR * cR := by
    have h1 : tL * (Real.pi / focusFreq tL) < tL * cL := mul_lt_mul_of_neg_left hs_lt htL₂
    have h2 : tR * (Real.pi / focusFreq tR) < tR * cR := mul_lt_mul_of_pos_left hτ_gt htR₁
    have hpiL : tL * (Real.pi / focusFreq tL) = 2 * weightedTrace tL * Real.pi := by
      linarith [mul_pi_div_focusFreq_div_two tL]
    have hpiR : tR * (Real.pi / focusFreq tR) = 2 * weightedTrace tR * Real.pi := by
      linarith [mul_pi_div_focusFreq_div_two tR]
    nlinarith [Real.pi_pos]
  have hy_sq_pos : 0 < y ^ 2 - y₀ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hy₀_lt hy₀.le two_ne_zero)
  have hge : y ^ 2 - y₀ ^ 2 < Real.exp (tL * cL + tR * cR) * (y ^ 2 - y₀ ^ 2) :=
    lt_mul_of_one_lt_left hy_sq_pos (Real.one_lt_exp_iff.2 hexp_pos)
  linarith

private theorem hopfLikePoincare_secant_contradiction {tL tR a b : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (ha_pos : 0 < a) (hab : a < b)
    (hPa : hopfLikePoincare tL tR a ≤ a) (hPb : b ≤ hopfLikePoincare tL tR b) :
    False := by
  set y₀ := min (a / 2) (tR / 4)
  have hy₀ : 0 < y₀ := lt_min (half_pos ha_pos) (by positivity)
  have hy₀_lt : y₀ < a := (min_le_left _ _).trans_lt (half_lt_self ha_pos)
  have hPy₀ : y₀ < hopfLikePoincare tL tR y₀ :=
    ((min_le_right _ _).trans_lt (by linarith)).trans
      (half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ hy₀)
  have hPa_pos : 0 < hopfLikePoincare tL tR a :=
    (by positivity : (0 : ℝ) < tR / 2).trans (half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ ha_pos)
  have hsec := hopfLikePoincare_secant_strictAnti htL₁ htL₂ htR₁ htR₂ hy₀ hy₀_lt hab
  have hy₀a_sq : 0 < a ^ 2 - y₀ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hy₀_lt hy₀.le two_ne_zero)
  have hab_sq : 0 < b ^ 2 - a ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hab ha_pos.le two_ne_zero)
  have hPy₀_sq : y₀ ^ 2 < hopfLikePoincare tL tR y₀ ^ 2 :=
    pow_lt_pow_left₀ hPy₀ hy₀.le two_ne_zero
  have hPa_sq : hopfLikePoincare tL tR a ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hPa_pos.le hPa 2
  have hPb_sq : b ^ 2 ≤ hopfLikePoincare tL tR b ^ 2 :=
    pow_le_pow_left₀ (ha_pos.trans hab).le hPb 2
  have hsec1 : (hopfLikePoincare tL tR a ^ 2 - hopfLikePoincare tL tR y₀ ^ 2) /
      (a ^ 2 - y₀ ^ 2) < 1 := (div_lt_one hy₀a_sq).2 (by linarith)
  have hsec2 : 1 ≤ (hopfLikePoincare tL tR b ^ 2 - hopfLikePoincare tL tR a ^ 2) /
      (b ^ 2 - a ^ 2) := (one_le_div hab_sq).2 (by linarith)
  linarith

/-- **Unique fixed point of `Dynamics.hopfLikePoincare tL tR`** when `-2 < tL < 0 < tR < 2`
and `tL + tR < 0`: there is a unique `y_* > 0` with `P(y_*) = y_*`, satisfying
`y < P(y) < y_*` for `0 < y < y_*` and `y_* < P(y) < y` for `y_* < y`. -/
theorem existsUnique_hopfLikePoincare_fixedPoint_of_add_neg {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hsum : tL + tR < 0) :
    ∃ yStar > 0, hopfLikePoincare tL tR yStar = yStar ∧
      (∀ y : ℝ, 0 < y → hopfLikePoincare tL tR y = y → y = yStar) ∧
      (∀ y : ℝ, 0 < y → y < yStar → y < hopfLikePoincare tL tR y ∧
        hopfLikePoincare tL tR y < yStar) ∧
      (∀ y : ℝ, yStar < y → yStar < hopfLikePoincare tL tR y ∧
        hopfLikePoincare tL tR y < y) := by
  have hmono := strictMonoOn_hopfLikePoincare htL₁ htL₂ htR₁ htR₂
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  have hex_fp : ∃ yStar > 0, hopfLikePoincare tL tR yStar = yStar := by
    have hw_neg : weightedTrace tL + weightedTrace tR < 0 :=
      (add_neg_iff_weightedTrace_add_neg (abs_lt.1 htL_abs) (abs_lt.1 htR_abs)).1 hsum
    set ε₀ := -(weightedTrace tL + weightedTrace tR) * Real.pi / 2
    have hε₀ : 0 < ε₀ := by dsimp [ε₀]; nlinarith [Real.pi_pos]
    set TL := Real.pi / focusFreq tL
    set TR := Real.pi / focusFreq tR
    set T2 := 2 * Real.pi / focusFreq tR
    have hTL_pos : 0 < TL := div_pos Real.pi_pos (focusFreq_pos htL_abs)
    have hTR_pos : 0 < TR := div_pos Real.pi_pos (focusFreq_pos htR_abs)
    have hTR_lt_T2 : TR < T2 := div_lt_div_of_pos_right (by linarith [Real.pi_pos])
      (focusFreq_pos htR_abs)
    obtain ⟨s_a, hs_a_exp, hs_a_mem⟩ := by
      have hev : ∀ᶠ s in 𝓝[<] TL, tL * s < 2 * weightedTrace tL * Real.pi + ε₀ := by
        have hcont : ContinuousAt (fun s ↦ tL * s) TL := by fun_prop
        have hval : tL * TL < 2 * weightedTrace tL * Real.pi + ε₀ := by
          dsimp [TL]; linarith [mul_pi_div_focusFreq_div_two tL]
        exact (tendsto_order.1 (hcont.tendsto.mono_left nhdsWithin_le_nhds)).2 _ hval
      exact (hev.and (Ioo_mem_nhdsLT hTL_pos)).exists
    obtain ⟨τ_a, hτ_a_exp, hτ_a_mem⟩ := by
      have hev : ∀ᶠ τ in 𝓝[>] TR, tR * τ < 2 * weightedTrace tR * Real.pi + ε₀ := by
        have hcont : ContinuousAt (fun τ ↦ tR * τ) TR := by fun_prop
        have hval : tR * TR < 2 * weightedTrace tR * Real.pi + ε₀ := by
          dsimp [TR]; linarith [mul_pi_div_focusFreq_div_two tR]
        exact (tendsto_order.1 (hcont.tendsto.mono_left nhdsWithin_le_nhds)).2 _ hval
      exact (hev.and (Ioo_mem_nhdsGT hTR_lt_T2)).exists
    have hτ_a_Ioo : τ_a ∈ Set.Ioo TR T2 := hτ_a_mem
    obtain ⟨s_b, hs_b_exit, hs_b_mem⟩ :=
      ((tendsto_atTop.1 (tendsto_hopfLikeLeftExit_nhdsLT_pi htL₁ htL₂)
        (hopfLikeRightEntry tR τ_a)).and (Ioo_mem_nhdsLT hs_a_mem.2)).exists
    have hs_b_Ioo : s_b ∈ Set.Ioo 0 TL := ⟨hs_a_mem.1.trans hs_b_mem.1, hs_b_mem.2⟩
    set y_a := hopfLikeLeftEntry tL s_b
    have hy_a_pos : 0 < y_a := hopfLikeLeftEntry_pos htL₁ htL₂ hs_b_Ioo
    have hs_ya : hopfLikeLeftTime tL y_a = s_b :=
      hopfLikeLeftTime_eq_of_eq htL₁ htL₂ hs_b_Ioo rfl
    have hτ_ya : hopfLikeRightTime tL tR y_a ≤ τ_a := by
      have hspecR := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy_a_pos
      have h1 : hopfLikeRightEntry tR τ_a ≤ hopfLikeRightEntry tR (hopfLikeRightTime tL tR y_a) :=
        by rw [hspecR.2.1, hs_ya]; exact hs_b_exit
      by_contra! hgt
      linarith [(strictAntiOn_hopfLikeRightEntry htR₁ htR₂) hτ_a_Ioo hspecR.1 hgt]
    set θ := Real.exp (Real.pi * (weightedTrace tL + weightedTrace tR))
    have hθ_pos : 0 < θ := Real.exp_pos _
    have hθ_lt_one : θ < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos hw_neg)
    have hexp_sum_le : ∀ {cL cR : ℝ}, s_b < cL → cR < hopfLikeRightTime tL tR y_a →
        tL * cL + tR * cR < Real.pi * (weightedTrace tL + weightedTrace tR) := by
      intro cL cR hcL hcR
      have hL_lt : tL * cL < tL * s_a := mul_lt_mul_of_neg_left (hs_b_mem.1.trans hcL) htL₂
      have hR_lt : tR * cR < tR * τ_a := mul_lt_mul_of_pos_left (hcR.trans_le hτ_ya) htR₁
      dsimp [ε₀] at hs_a_exp hτ_a_exp
      linarith
    set y_lo := min (y_a / 2) (tR / 4)
    have hy_lo_pos : 0 < y_lo := lt_min (half_pos hy_a_pos) (by positivity)
    have hlo_gt : 0 < hopfLikePoincare tL tR y_lo - y_lo := by
      have hP := half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ hy_lo_pos
      linarith [min_le_right (y_a / 2) (tR / 4)]
    set M := hopfLikePoincare tL tR y_a ^ 2 / (1 - θ) + y_a ^ 2 + 1
    set y_hi := max (y_a + 1) M
    have hy_a_lt_hi : y_a < y_hi := by linarith [le_max_left (y_a + 1) M]
    have hy_hi_ge1 : 1 ≤ y_hi := by
      have : 1 ≤ M := by
        dsimp [M]; linarith [div_nonneg (sq_nonneg (hopfLikePoincare tL tR y_a))
          (sub_nonneg.2 hθ_lt_one.le), sq_nonneg y_a]
      exact this.trans (le_max_right _ _)
    have hhi_sq_gt : hopfLikePoincare tL tR y_a ^ 2 + θ * (y_hi ^ 2 - y_a ^ 2) < y_hi ^ 2 := by
      have hy_hi_sq : M ≤ y_hi ^ 2 :=
        (le_max_right _ _).trans (le_self_pow₀ hy_hi_ge1 (by norm_num))
      have hM_lt : hopfLikePoincare tL tR y_a ^ 2 / (1 - θ) < y_hi ^ 2 := by
        dsimp [M] at hy_hi_sq; linarith [sq_nonneg y_a]
      have hmul := (div_lt_iff₀ (sub_pos.2 hθ_lt_one)).1 hM_lt
      linarith [mul_nonneg hθ_pos.le (sq_nonneg y_a)]
    obtain ⟨cL, hcL, cR, hcR, hrat⟩ :=
      hopfLikePoincare_sq_sub_sq htL₁ htL₂ htR₁ htR₂ hy_a_pos hy_a_lt_hi
    have hexp_lt : Real.exp (tL * cL + tR * cR) < θ :=
      Real.exp_lt_exp.2 (hexp_sum_le (hs_ya ▸ hcL.1) hcR.2)
    have hP_hi_sq : hopfLikePoincare tL tR y_hi ^ 2 < y_hi ^ 2 := by
      have hdiff_pos : 0 < y_hi ^ 2 - y_a ^ 2 :=
        sub_pos.2 (pow_lt_pow_left₀ hy_a_lt_hi hy_a_pos.le two_ne_zero)
      linarith [show hopfLikePoincare tL tR y_hi ^ 2 - hopfLikePoincare tL tR y_a ^ 2 <
        θ * (y_hi ^ 2 - y_a ^ 2) by rw [hrat]; exact mul_lt_mul_of_pos_right hexp_lt hdiff_pos]
    have hhi_lt : hopfLikePoincare tL tR y_hi - y_hi < 0 := by
      by_contra! hge
      have hsq : y_hi ^ 2 ≤ hopfLikePoincare tL tR y_hi ^ 2 :=
        pow_le_pow_left₀ (hy_a_pos.trans hy_a_lt_hi).le (by linarith) 2
      linarith
    have hcont : ContinuousOn (fun y ↦ hopfLikePoincare tL tR y - y) (Set.Icc y_lo y_hi) :=
      ((continuousOn_hopfLikePoincare htL₁ htL₂ htR₁ htR₂).mono
        fun y (hy : y ∈ Set.Icc y_lo y_hi) ↦ hy_lo_pos.trans_le hy.1).sub continuousOn_id
    obtain ⟨yStar, hyStar_mem, hzero⟩ := intermediate_value_Icc'
      ((min_le_left _ _).trans (by linarith)) hcont ⟨hhi_lt.le, hlo_gt.le⟩
    exact ⟨yStar, hy_lo_pos.trans_le hyStar_mem.1, sub_eq_zero.1 hzero⟩
  obtain ⟨yStar, hyStar_pos, hyStar_fp⟩ := hex_fp
  have huniq : ∀ y : ℝ, 0 < y → hopfLikePoincare tL tR y = y → y = yStar := by
    intro y hy hP
    rcases lt_trichotomy y yStar with hlt | rfl | hgt
    · exact False.elim (hopfLikePoincare_secant_contradiction htL₁ htL₂ htR₁ htR₂ hy hlt
        hP.le hyStar_fp.ge)
    · rfl
    · exact False.elim (hopfLikePoincare_secant_contradiction htL₁ htL₂ htR₁ htR₂ hyStar_pos hgt
        hyStar_fp.le hP.ge)
  refine ⟨yStar, hyStar_pos, hyStar_fp, huniq, fun y hy hlt ↦ ⟨?_, ?_⟩, fun y hgt ↦ ⟨?_, ?_⟩⟩
  · by_contra! hle
    exact hopfLikePoincare_secant_contradiction htL₁ htL₂ htR₁ htR₂ hy hlt hle hyStar_fp.ge
  · exact (hmono hy hyStar_pos hlt).trans_eq hyStar_fp
  · exact hyStar_fp.symm.trans_lt (hmono hyStar_pos (hyStar_pos.trans hgt) hgt)
  · by_contra! hge
    exact hopfLikePoincare_secant_contradiction htL₁ htL₂ htR₁ htR₂ hyStar_pos hgt
      hyStar_fp.le hge

private theorem flow_zsmul_fix {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {x : X} {T : ℝ}
    (hT : φ T x = x) (k : ℤ) : φ (k • T) x = x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [add_zsmul, one_zsmul, add_comm, Flow.map_add, ih, hT]
  | pred i ih =>
    apply (φ.toHomeomorph T).injective; simp only [Flow.toHomeomorph_apply, ← Flow.map_add, hT]
    rw [show T + (-(i : ℤ) - 1) • T = (-(i : ℤ)) • T by rw [sub_zsmul, one_zsmul]; abel, ih]

private theorem flow_fract_eq {X : Type*} [TopologicalSpace X] {φ : Flow ℝ X} {p : X} {T : ℝ}
    (hT0 : T ≠ 0) (hT : φ T p = p) (t : ℝ) : φ (Int.fract (t / T) * T) p = φ t p := by
  conv_rhs => rw [show t = Int.fract (t / T) * T + (⌊t / T⌋ : ℤ) • T by
    simp only [Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ hT0, sub_add_cancel]]
  rw [Flow.map_add, flow_zsmul_fix hT]

private theorem planarTwoZoneFlow_one_zero_pos_of_mem_Ioo {tL tR : ℝ}
    (htL₂ : tL < 0) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, 0 < (planarTwoZoneFlow tL tR 1 t 0).ofLp 0 := by
  let φ := planarTwoZoneFlow tL tR 1
  let X := fun t : ℝ ↦ (φ t 0).ofLp 0
  let Y := fun t : ℝ ↦ (φ t 0).ofLp 1
  let pr0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let pr1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hXc : Continuous X := pr0.continuous.comp (φ.continuous continuous_id continuous_const)
  have hXd : ∀ r, HasDerivAt X (planarTwoZoneSlope tL tR (X r) - Y r) r := fun r ↦
    (pr0.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_planarTwoZoneFlow tL tR 1 0 r)).congr_deriv
      (by simp [pr0, X, Y, φ])
  have hYd0 : HasDerivAt Y (-1) 0 :=
    (pr1.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_planarTwoZoneFlow tL tR 1 0 0)).congr_deriv
      (by simp [pr1, Flow.map_zero_apply])
  have hY_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), Y t < 0 := by
    have hY0 : Y 0 = 0 := by simp [Y, φ, Flow.map_zero_apply]
    have h1 := hYd0.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Set.Ioi _) ↦ hx.ne')
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * Y t < 0 := by
      simpa [hY0, smul_eq_mul] using (tendsto_order.1 h1).2 0 (by norm_num)
    filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
    nlinarith [inv_pos.2 ht0]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hY_neg
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  by_contra! hle
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨t, ⟨ht.1.le, le_rfl⟩⟩ hXc.continuousOn
  have hX_rStar_le : X rStar ≤ 0 := (hrStar_min ⟨ht.1.le, le_rfl⟩).trans hle
  let r₁ := if 0 < rStar then rStar else t
  have hr₁_mem : r₁ ∈ Set.Ioc 0 t := by
    dsimp [r₁]; split_ifs with h
    · exact ⟨h, hrStar_mem.2⟩
    · exact ⟨ht.1, le_rfl⟩
  have hX_r₁_le : X r₁ ≤ 0 := by
    dsimp [r₁]; split_ifs with h; exacts [hX_rStar_le, hle]
  have hr₁_min : ∀ r ∈ Set.Icc 0 r₁, X r₁ ≤ X r := fun r hr ↦ by
    dsimp [r₁] at hr ⊢; split_ifs at hr ⊢ with h
    · exact hrStar_min ⟨hr.1, hr.2.trans hrStar_mem.2⟩
    · have h0 := hrStar_min ⟨hr.1, hr.2⟩
      have ht0 := hrStar_min ⟨ht.1.le, le_rfl⟩
      have h0eq : rStar = 0 := le_antisymm (not_lt.1 h) hrStar_mem.1
      have hX0 : X 0 = 0 := by simp [X, φ, Flow.map_zero_apply]
      rw [h0eq, hX0] at h0 ht0
      change 0 ≤ X r at h0; change 0 ≤ X t at ht0; change X t ≤ 0 at hle; linarith
  have hYr₁ : Y r₁ < 0 := hδ ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₁_mem.1]
    exact hr₁_mem.2.trans_lt ht.2, hr₁_mem.1⟩
  have hslope_le : (planarTwoZoneSlope tL tR (X r₁) - Y r₁) ≤ 0 := by
    have hlim := ((hXd r₁).tendsto_slope_zero).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Set.Iio _) ↦ hx.ne)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hr₁_mem.1)] with s hs
    have hr_s : r₁ + s ∈ Set.Icc 0 r₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdiff : X (r₁ + s) - X r₁ ≥ 0 := sub_nonneg.2 (hr₁_min _ hr_s)
    simpa [smul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hs.2.le) hdiff
  rw [planarTwoZoneSlope_of_nonpos hX_r₁_le] at hslope_le
  have h1 : 0 ≤ tL * X r₁ := mul_nonneg_of_nonpos_of_nonpos htL₂.le hX_r₁_le
  linarith

/-- Every periodic trajectory of `Dynamics.planarTwoZoneFlow tL tR 1` (`-2 < tL < 0 < tR < 2`)
crosses `{0} × (0, ∞)`. -/
theorem periodicTrajectory_planarTwoZoneFlow_one_crosses_pos_y_axis {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR 1)) :
    ∃ t : ℝ, ∃ y > 0, planarTwoZoneFlow tL tR 1 t p.point = WithLp.toLp 2 ![0, y] := by
  obtain ⟨⟨t₁, _, hx₁⟩, ⟨t₂, _, hx₂⟩⟩ :=
    exists_neg_pos_of_periodicTrajectory_planarTwoZoneFlow htL₁ htL₂ htR₁ htR₂ p
  let φ := planarTwoZoneFlow tL tR 1
  let X := fun t : ℝ ↦ (φ t p.point).ofLp 0
  let Y := fun t : ℝ ↦ (φ t p.point).ofLp 1
  let pr0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hXc : Continuous X := pr0.continuous.comp (φ.continuous continuous_id continuous_const)
  have hXd : ∀ r, HasDerivAt X (planarTwoZoneSlope tL tR (X r) - Y r) r := fun r ↦
    (pr0.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_planarTwoZoneFlow tL tR 1 p.point r)).congr_deriv
      (by simp [pr0, X, Y, φ])
  set N := ⌊(t₂ - t₁) / p.period⌋₊ + 1
  set t₃ := t₁ + (N : ℤ) • p.period
  have ht₂₃ : t₂ < t₃ := by
    dsimp [t₃, N]; rw [zsmul_eq_mul]; push_cast
    linarith [(div_lt_iff₀ p.period_pos).1 (Nat.lt_floor_add_one ((t₂ - t₁) / p.period))]
  have hx₃ : X t₃ < 0 := by
    dsimp [X, t₃]; rw [Flow.map_add, flow_zsmul_fix p.apply_period]; exact hx₁
  let S : Set ℝ := { r ∈ Set.Icc t₂ t₃ | X r < 0 }
  set τ₁ := sInf S
  have hS_ne : S.Nonempty := ⟨t₃, ⟨ht₂₃.le, le_rfl⟩, hx₃⟩
  have hS_bdd : BddBelow S := ⟨t₂, fun _ hr ↦ hr.1.1⟩
  have hτ₁_mem : τ₁ ∈ Set.Icc t₂ t₃ :=
    ⟨le_csInf hS_ne fun _ hr ↦ hr.1.1, csInf_le hS_bdd ⟨⟨ht₂₃.le, le_rfl⟩, hx₃⟩⟩
  have hX_ge : ∀ r ∈ Set.Ico t₂ τ₁, 0 ≤ X r := fun r hr ↦ by
    by_contra! hlt
    exact notMem_of_lt_csInf hr.2 hS_bdd ⟨⟨hr.1, hr.2.le.trans hτ₁_mem.2⟩, hlt⟩
  have hτ₁_gt : t₂ < τ₁ := by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.mem_nhds_iff.1 (hXc.continuousAt.tendsto (Ioi_mem_nhds hx₂))
    have hlt_S : ∀ r ∈ S, t₂ + min δ (t₃ - t₂) ≤ r := fun r hr ↦ by
      by_contra! hlt
      rcases le_or_gt t₂ r with hge | hbad
      · have hpos : 0 < X r := hδ (by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hge)]
          linarith [min_le_left δ (t₃ - t₂)])
        linarith [hr.2]
      · linarith [hr.1.1]
    exact lt_of_lt_of_le (by linarith [lt_min hδ_pos (sub_pos.2 ht₂₃)]) (le_csInf hS_ne hlt_S)
  have hXτ₁_nonpos : X τ₁ ≤ 0 := by
    have hcl : τ₁ ∈ closure S := csInf_mem_closure hS_ne hS_bdd
    have hsub : S ⊆ X ⁻¹' Set.Iic 0 := fun _ hr ↦ hr.2.le
    exact (isClosed_Iic.preimage hXc).closure_subset_iff.2 hsub hcl
  have hXτ₁_nonneg : 0 ≤ X τ₁ := by
    have hcl : τ₁ ∈ closure (Set.Ico t₂ τ₁) := by
      rw [closure_Ico hτ₁_gt.ne]; exact ⟨hτ₁_gt.le, le_rfl⟩
    exact (isClosed_Ici.preimage hXc).closure_subset_iff.2 hX_ge hcl
  have hXτ₁ : X τ₁ = 0 := le_antisymm hXτ₁_nonpos hXτ₁_nonneg
  have hYτ₁_nn : 0 ≤ Y τ₁ := by
    have hlim := ((hXd τ₁).tendsto_slope_zero).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Set.Iio _) ↦ hx.ne)
    have hle : (planarTwoZoneSlope tL tR (X τ₁) - Y τ₁) ≤ 0 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hτ₁_gt)] with s hs
      have hdiff : X (τ₁ + s) - X τ₁ ≥ 0 := by
        rw [hXτ₁, sub_zero]; exact hX_ge (τ₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa [smul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hs.2.le) hdiff
    rw [hXτ₁, planarTwoZoneSlope_zero, zero_sub] at hle
    linarith
  have hYτ₁_pos : 0 < Y τ₁ := by
    rcases hYτ₁_nn.eq_or_lt with h0 | hpos; swap; · exact hpos
    exfalso
    obtain ⟨δ, hδ_pos, hδ⟩ := planarTwoZoneFlow_one_zero_pos_of_mem_Ioo (tR := tR) htL₂
    have hpt0 : φ τ₁ p.point = 0 := euclideanTwo_ext hXτ₁ h0.symm
    obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right τ₁ hδ_pos)
    have hr_gt : τ₁ < r := by
      by_contra! hle
      rcases hle.eq_or_lt with rfl | hlt
      · linarith [hXτ₁, hrS.2]
      · exact notMem_of_lt_csInf hlt hS_bdd hrS
    have hpos_r : 0 < X r := by
      dsimp [X]; rw [show r = (r - τ₁) + τ₁ by ring, Flow.map_add, hpt0]
      exact hδ (r - τ₁) ⟨sub_pos.2 hr_gt, by linarith⟩
    linarith [hrS.2]
  exact ⟨τ₁, Y τ₁, hYτ₁_pos, euclideanTwo_ext hXτ₁ rfl⟩

private theorem planarTwoZoneFlow_one_full_return_strict_sep {tL tR y₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hy₀ : 0 < y₀) :
    ∀ u ∈ Set.Ioo 0 (hopfLikeLeftTime tL y₀ + hopfLikeRightTime tL tR y₀),
      (planarTwoZoneFlow tL tR 1 u (WithLp.toLp 2 ![0, y₀])).ofLp 0 ≠ 0 ∨
        (planarTwoZoneFlow tL tR 1 u (WithLp.toLp 2 ![0, y₀])).ofLp 1 ≤ 0 := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  obtain ⟨hs_mem, hs_eq⟩ := hopfLikeLeftTime_spec htL₁ htL₂ hy₀
  obtain ⟨hτ_mem, hτ_eq, hτ_pos⟩ := hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ hy₀
  set s := hopfLikeLeftTime tL y₀
  set τ := hopfLikeRightTime tL tR y₀
  have hIccL : ∀ r ∈ Set.uIcc 0 s,
      (planarFocusSol tL 1 r (WithLp.toLp 2 ![0, y₀])).ofLp 0 ≤ 0 := by
    rw [Set.uIcc_of_le hs_mem.1.le]; intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0; · simp [planarFocusSol_zero]
    rcases hr.2.eq_or_lt with rfl | hrs
    · have hsub : ∀ q ∈ Set.uIcc 0 s,
          (planarFocusSol tL 1 q (WithLp.toLp 2 ![0, hopfLikeLeftEntry tL s])).ofLp 0 ≤ 0 := by
        rw [Set.uIcc_of_le hs_mem.1.le]; intro q hq
        rcases hq.1.eq_or_lt with rfl | hq0; · simp [planarFocusSol_zero]
        rcases hq.2.eq_or_lt with rfl | hqs
        · have hlim : Continuous (fun v ↦
              (planarFocusSol tL 1 v (WithLp.toLp 2 ![0, hopfLikeLeftEntry tL s])).ofLp 0) := by
            simp only [planarFocusSol_ofLp_zero]; fun_prop
          exact (isClosed_Iic.preimage hlim).closure_subset_iff.2
            (fun v hv ↦ (planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg
              htL₁ htL₂ hs_mem hv).le)
            (by rw [closure_Ioo hs_mem.1.ne]; exact ⟨hs_mem.1.le, le_rfl⟩)
        · exact (planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg htL₁ htL₂ hs_mem
            ⟨hq0, hqs⟩).le
      rw [hs_eq] at hsub; exact hsub s (Set.right_mem_uIcc)
    · exact (hs_eq ▸ planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg htL₁ htL₂ hs_mem
        ⟨hr0, hrs⟩).le
  have hmid : planarTwoZoneFlow tL tR 1 s (WithLp.toLp 2 ![0, y₀]) =
      WithLp.toLp 2 ![0, -hopfLikeLeftExit tL s] := by
    have hL := planarTwoZoneFlow_one_half_return_left (tR := tR) htL₁ htL₂ hs_mem
    rwa [hs_eq] at hL
  have hIccR : ∀ r ∈ Set.uIcc 0 τ,
      0 ≤ (planarFocusSol tR 1 r (WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ])).ofLp 0 := by
    rw [Set.uIcc_of_le ((div_pos Real.pi_pos (focusFreq_pos htR_abs)).trans hτ_mem.1).le]
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0; · simp [planarFocusSol_zero]
    rcases hr.2.eq_or_lt with rfl | hrτ
    · have hlim : Continuous (fun v ↦
          (planarFocusSol tR 1 v (WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ])).ofLp 0) := by
        simp only [planarFocusSol_ofLp_zero]; fun_prop
      exact (isClosed_Ici.preimage hlim).closure_subset_iff.2
        (fun v hv ↦ (planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos
          htR₁ htR₂ hτ_mem hτ_pos hv).le)
        (by rw [closure_Ioo ((div_pos Real.pi_pos (focusFreq_pos htR_abs)).trans hτ_mem.1).ne];
            exact ⟨((div_pos Real.pi_pos (focusFreq_pos htR_abs)).trans hτ_mem.1).le, le_rfl⟩)
    · exact (planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos htR₁ htR₂ hτ_mem hτ_pos
        ⟨hr0, hrτ⟩).le
  intro u hu
  rcases lt_trichotomy u s with hus | rfl | hus
  · left
    have hsub : ∀ q ∈ Set.uIcc 0 u, (planarFocusSol tL 1 q (WithLp.toLp 2 ![0, y₀])).ofLp 0 ≤ 0 :=
      fun q hq ↦ hIccL q (Set.uIcc_of_le hs_mem.1.le ▸
        ⟨(Set.uIcc_of_le hu.1.le ▸ hq).1, (Set.uIcc_of_le hu.1.le ▸ hq).2.trans hus.le⟩)
    rw [planarTwoZoneFlow_eq_planarFocusSol_left_of_sol_mem htL_abs hsub, ← hs_eq]
    exact (planarFocusSol_one_hopfLikeLeftEntry_ofLp_zero_neg htL₁ htL₂ hs_mem ⟨hu.1, hus⟩).ne
  · right; rw [hmid]; simp only [Matrix.cons_val_one]
    exact neg_nonpos.2 (hopfLikeLeftExit_pos htL₁ htL₂ hs_mem).le
  · left
    have hpt_eq : planarTwoZoneFlow tL tR 1 s (WithLp.toLp 2 ![0, y₀]) =
        WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ] := by
      rw [hmid]; exact euclideanTwo_ext rfl (by simp only [Matrix.cons_val_one, hτ_eq])
    rw [show u = (u - s) + s by ring, Flow.map_add, hpt_eq]
    have hsub : ∀ q ∈ Set.uIcc 0 (u - s),
        0 ≤ (planarFocusSol tR 1 q (WithLp.toLp 2 ![0, -hopfLikeRightEntry tR τ])).ofLp 0 :=
      fun q hq ↦ hIccR q (Set.uIcc_of_le ((div_pos Real.pi_pos
        (focusFreq_pos htR_abs)).trans hτ_mem.1).le ▸
        ⟨(Set.uIcc_of_le (sub_pos.2 hus).le ▸ hq).1,
         (Set.uIcc_of_le (sub_pos.2 hus).le ▸ hq).2.trans (by linarith [hu.2])⟩)
    rw [planarTwoZoneFlow_eq_planarFocusSol_right_of_sol_mem htR_abs hsub]
    exact (planarFocusSol_one_hopfLikeRightEntry_ofLp_zero_pos htR₁ htR₂ hτ_mem hτ_pos
      ⟨sub_pos.2 hus, by linarith [hu.2]⟩).ne'

private theorem no_periodic_if_poincare_orbit_strict {tL tR : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR 1))
    {t₀ y₀ : ℝ} (hy₀ : 0 < y₀)
    (hcross : planarTwoZoneFlow tL tR 1 t₀ p.point = WithLp.toLp 2 ![0, y₀])
    (hstrict : ∀ n m : ℕ, n ≠ m →
      (hopfLikePoincare tL tR)^[n] y₀ ≠ (hopfLikePoincare tL tR)^[m] y₀) :
    False := by
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  set T₁ := Real.pi / focusFreq tR
  have hT₁_pos : 0 < T₁ := div_pos Real.pi_pos (focusFreq_pos htR_abs)
  let φ := planarTwoZoneFlow tL tR 1
  let ySeq : ℕ → ℝ := fun n ↦ (hopfLikePoincare tL tR)^[n] y₀
  have hySeq_pos : ∀ n : ℕ, 0 < ySeq n := fun n ↦ by
    induction n with
    | zero => exact hy₀
    | succ n ih => simpa [ySeq, Function.iterate_succ_apply'] using
        (half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ ih).trans_le' (by positivity)
  let stepT : ℕ → ℝ := fun n ↦ hopfLikeLeftTime tL (ySeq n) + hopfLikeRightTime tL tR (ySeq n)
  let timeSeq : ℕ → ℝ := Nat.rec 0 fun n acc ↦ acc + stepT n
  have htime_eq : ∀ n : ℕ, φ (t₀ + timeSeq n) p.point = WithLp.toLp 2 ![0, ySeq n] := fun n ↦ by
    induction n with
    | zero => simpa [timeSeq, ySeq] using hcross
    | succ n ih =>
      dsimp [timeSeq]
      rw [← add_assoc, add_comm (t₀ + timeSeq n) (stepT n), Flow.map_add, ih]
      simpa [ySeq, Function.iterate_succ_apply', stepT] using
        planarTwoZoneFlow_one_full_return htL₁ htL₂ htR₁ htR₂ (hySeq_pos n)
  have hstep_gt : ∀ n : ℕ, T₁ < stepT n := fun n ↦ by
    have hs := (hopfLikeLeftTime_spec htL₁ htL₂ (hySeq_pos n)).1.1
    have hτ := (hopfLikeRightTime_spec htL₁ htL₂ htR₁ htR₂ (hySeq_pos n)).1.1
    dsimp [stepT, T₁]; linarith
  let r : ℕ → ℝ := fun n ↦ Int.fract ((t₀ + timeSeq n) / p.period) * p.period
  have hr_mem : ∀ n : ℕ, r n ∈ Set.Icc 0 p.period := fun _ ↦
    ⟨mul_nonneg (Int.fract_nonneg _) p.period_pos.le,
     mul_le_of_le_one_left p.period_pos.le (Int.fract_lt_one _).le⟩
  have hflow_r : ∀ n : ℕ, φ (r n) p.point = WithLp.toLp 2 ![0, ySeq n] := fun n ↦ by
    dsimp [r]; rw [flow_fract_eq p.period_pos.ne' p.apply_period]; exact htime_eq n
  have hr_sep : ∀ {i j : ℕ}, r i < r j → r i + T₁ ≤ r j := fun {i j} hlt ↦ by
    by_contra! hclose
    have hdiff_lt : r j - r i < stepT i := by linarith [hclose, hstep_gt i]
    have hflow_diff : φ (r j - r i) (WithLp.toLp 2 ![0, ySeq i]) = WithLp.toLp 2 ![0, ySeq j] := by
      rw [← hflow_r i, ← Flow.map_add, sub_add_cancel, hflow_r j]
    rcases planarTwoZoneFlow_one_full_return_strict_sep htL₁ htL₂ htR₁ htR₂ (hySeq_pos i)
        (r j - r i) ⟨sub_pos.2 hlt, hdiff_lt⟩ with hne | hle0
    · exact hne (by rw [hflow_diff]; simp)
    · rw [hflow_diff] at hle0; exact (hySeq_pos j).not_ge (by simpa using hle0)
  set N := ⌊p.period / T₁⌋₊ + 1
  let g : Fin (N + 1) → Fin N := fun i ↦ ⟨⌊r i.val / T₁⌋₊, (Nat.floor_lt (div_nonneg
    (hr_mem i.val).1 hT₁_pos.le)).2 ((div_lt_iff₀ hT₁_pos).2 ((hr_mem i.val).2.trans_lt <| by
      dsimp [N]; push_cast; exact (div_lt_iff₀ hT₁_pos).1 (Nat.lt_floor_add_one _)))⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hr_ne : r i.val ≠ r j.val := fun heq ↦ by
    have hij_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij_ne (Fin.ext h)
    have h1 : φ (r i.val) p.point = φ (r j.val) p.point := by rw [heq]
    rw [hflow_r i.val, hflow_r j.val] at h1
    have h1' : ySeq i.val = ySeq j.val := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h1
    exact hstrict i.val j.val hij_nat h1'
  have hstep_floor : ∀ {a b : ℕ}, r a < r b → ⌊r a / T₁⌋₊ + 1 ≤ ⌊r b / T₁⌋₊ := fun {a b} hlt ↦
    Nat.floor_add_one (div_nonneg (hr_mem a).1 hT₁_pos.le) ▸ Nat.floor_mono
      ((div_le_div_of_nonneg_right (hr_sep hlt) hT₁_pos.le).trans_eq'
        (by rw [add_div, div_self hT₁_pos.ne']))
  have hij_val : ⌊r i.val / T₁⌋₊ = ⌊r j.val / T₁⌋₊ := congrArg Fin.val hij_eq
  rcases lt_or_gt_of_ne hr_ne with h | h
  · linarith [hstep_floor h]
  · linarith [hstep_floor h]

private noncomputable def rescalePeriodicToOne {tL tR z₀ : ℝ} (hz₀ : 0 < z₀)
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀)) :
    Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR 1) where
  point := z₀⁻¹ • p.point
  period := p.period
  period_pos := p.period_pos
  apply_period := by
    have hc : 0 < z₀⁻¹ := inv_pos.2 hz₀
    have h := planarTwoZoneFlow_smul hc tL tR z₀ p.period p.point
    rw [inv_mul_cancel₀ hz₀.ne'] at h
    rw [h, p.apply_period]
  exists_apply_ne := by
    obtain ⟨t, ht⟩ := p.exists_apply_ne
    refine ⟨t, fun heq ↦ ht ?_⟩
    have hc : 0 < z₀⁻¹ := inv_pos.2 hz₀
    have h := planarTwoZoneFlow_smul hc tL tR z₀ t p.point
    rw [inv_mul_cancel₀ hz₀.ne'] at h
    rw [h] at heq
    exact smul_right_injective _ hc.ne' heq

private noncomputable def reflectPeriodic {tL tR z₀ : ℝ}
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR z₀)) :
    Flow.PeriodicTrajectory (planarTwoZoneFlow (-tR) (-tL) (-z₀)) where
  point := planarReflectX p.point
  period := p.period
  period_pos := p.period_pos
  apply_period := by
    have href := planarTwoZoneFlow_neg_planarReflectX (-tR) (-tL) z₀ (-p.period) p.point
    simp only [neg_neg] at href
    have hinv : planarTwoZoneFlow tL tR z₀ p.period
        (planarTwoZoneFlow tL tR z₀ (-p.period) p.point) =
        planarTwoZoneFlow tL tR z₀ p.period p.point := by
      rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply, p.apply_period]
    have hpt : planarTwoZoneFlow tL tR z₀ (-p.period) p.point = p.point :=
      ((planarTwoZoneFlow tL tR z₀).toHomeomorph p.period).injective hinv
    rw [href, hpt]
  exists_apply_ne := by
    obtain ⟨t, ht⟩ := p.exists_apply_ne
    refine ⟨-t, fun heq ↦ ht ?_⟩
    have href := planarTwoZoneFlow_neg_planarReflectX (-tR) (-tL) z₀ t p.point
    simp only [neg_neg] at href
    rw [href] at heq
    exact planarReflectX_involutive.injective heq

/-- **Opposite-side non-existence (supercritical parameters)**: when `-2 < tL < 0 < tR < 2` and
`tL + tR < 0`, `Dynamics.planarTwoZoneFlow tL tR z₀` has no closed orbits for any `z₀ ≤ 0`. -/
theorem isEmpty_closedOrbit_planarTwoZoneFlow_of_nonpos_of_add_neg {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hz₀ : z₀ ≤ 0) :
    IsEmpty (Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  rcases hz₀.eq_or_lt with rfl | hz_neg
  · exact isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_neg htL_abs htR_abs hsum
  · refine ⟨Flow.ClosedOrbit.ind fun p ↦ ?_⟩
    let q := rescalePeriodicToOne (neg_pos.2 hz_neg) (reflectPeriodic p)
    obtain ⟨t₀, y₀, hy₀, hcross⟩ := periodicTrajectory_planarTwoZoneFlow_one_crosses_pos_y_axis
      (tL := -tR) (tR := -tL) (by linarith) (by linarith) (by linarith) (by linarith) q
    have hinc : ∀ n : ℕ, (hopfLikePoincare (-tR) (-tL))^[n] y₀ <
        (hopfLikePoincare (-tR) (-tL))^[n + 1] y₀ := fun n ↦ by
      have hn_pos : 0 < (hopfLikePoincare (-tR) (-tL))^[n] y₀ := by
        induction n with
        | zero => exact hy₀
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (half_lt_hopfLikePoincare (by linarith) (by linarith) (by linarith)
            (by linarith) ih).trans_le' (by linarith [neg_pos.2 htL₂])
      rw [Function.iterate_succ_apply']
      exact lt_hopfLikePoincare_of_add_pos (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) hn_pos
    have hstrictMono := strictMono_nat_of_lt_succ hinc
    exact no_periodic_if_poincare_orbit_strict (by linarith) (by linarith) (by linarith)
      (by linarith) q hy₀ hcross fun n m hnm ↦ hstrictMono.injective.ne hnm

/-- **Opposite-side non-existence (subcritical parameters)**: when `-2 < tL < 0 < tR < 2` and
`0 < tL + tR`, `Dynamics.planarTwoZoneFlow tL tR z₀` has no closed orbits for any `0 ≤ z₀`. -/
theorem isEmpty_closedOrbit_planarTwoZoneFlow_of_nonneg_of_add_pos {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hz₀ : 0 ≤ z₀) :
    IsEmpty (Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) := by
  have htL_abs : |tL| < 2 := abs_lt.2 ⟨htL₁, htL₂.trans (by norm_num)⟩
  have htR_abs : |tR| < 2 := abs_lt.2 ⟨(by norm_num : (-2 : ℝ) < 0).trans htR₁, htR₂⟩
  rcases hz₀.eq_or_lt with rfl | hz_pos
  · exact isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_pos htL_abs htR_abs hsum
  · refine ⟨Flow.ClosedOrbit.ind fun p ↦ ?_⟩
    let q := rescalePeriodicToOne hz_pos p
    obtain ⟨t₀, y₀, hy₀, hcross⟩ :=
      periodicTrajectory_planarTwoZoneFlow_one_crosses_pos_y_axis htL₁ htL₂ htR₁ htR₂ q
    have hinc : ∀ n : ℕ, (hopfLikePoincare tL tR)^[n] y₀ < (hopfLikePoincare tL tR)^[n + 1] y₀ :=
      fun n ↦ by
        have hn_pos : 0 < (hopfLikePoincare tL tR)^[n] y₀ := by
          induction n with
          | zero => exact hy₀
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact (half_lt_hopfLikePoincare htL₁ htL₂ htR₁ htR₂ ih).trans_le' (by positivity)
        rw [Function.iterate_succ_apply']
        exact lt_hopfLikePoincare_of_add_pos htL₁ htL₂ htR₁ htR₂ hsum hn_pos
    have hstrictMono := strictMono_nat_of_lt_succ hinc
    exact no_periodic_if_poincare_orbit_strict htL₁ htL₂ htR₁ htR₂ q hy₀ hcross
      fun n m hnm ↦ hstrictMono.injective.ne hnm

/-- Every periodic trajectory of `Dynamics.planarTwoZoneFlow tL tR 1` passes through the unique
positive fixed point `![0, yStar]` of `Dynamics.hopfLikePoincare tL tR` when `-2 < tL < 0 < tR < 2`
and `tL + tR < 0`. -/
theorem periodicTrajectory_planarTwoZoneFlow_one_crosses_fixedPoint {tL tR yStar : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2) (hsum : tL + tR < 0)
    (hyStar_pos : 0 < yStar) (hyStar_fp : hopfLikePoincare tL tR yStar = yStar)
    (p : Flow.PeriodicTrajectory (planarTwoZoneFlow tL tR 1)) :
    ∃ t : ℝ, planarTwoZoneFlow tL tR 1 t p.point = WithLp.toLp 2 ![0, yStar] := by
  obtain ⟨y₀, hy₀_pos, hy₀_fp, huniq, hlt_branch, hgt_branch⟩ :=
    existsUnique_hopfLikePoincare_fixedPoint_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum
  obtain rfl : y₀ = yStar := (huniq yStar hyStar_pos hyStar_fp).symm
  obtain ⟨t₀, y, hy, hcross⟩ :=
    periodicTrajectory_planarTwoZoneFlow_one_crosses_pos_y_axis htL₁ htL₂ htR₁ htR₂ p
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · exfalso
    have hinc : ∀ n : ℕ, (hopfLikePoincare tL tR)^[n] y <
        (hopfLikePoincare tL tR)^[n + 1] y ∧
        (hopfLikePoincare tL tR)^[n + 1] y < y₀ ∧
        0 < (hopfLikePoincare tL tR)^[n] y := fun n ↦ by
      induction n with
      | zero => exact ⟨(hlt_branch y hy hlt).1, (hlt_branch y hy hlt).2, hy⟩
      | succ k ih =>
        have hyk_pos : 0 < (hopfLikePoincare tL tR)^[k + 1] y := ih.2.2.trans ih.1
        have h1 := hlt_branch _ hyk_pos ih.2.1
        exact ⟨by simpa [Function.iterate_succ_apply'] using h1.1,
          by simpa [Function.iterate_succ_apply'] using h1.2, hyk_pos⟩
    have hstrictMono := strictMono_nat_of_lt_succ fun n ↦ (hinc n).1
    exact no_periodic_if_poincare_orbit_strict htL₁ htL₂ htR₁ htR₂ p hy hcross
      fun n m hnm ↦ hstrictMono.injective.ne hnm
  · exact ⟨t₀, hcross⟩
  · exfalso
    have hdec : ∀ n : ℕ, (hopfLikePoincare tL tR)^[n + 1] y <
        (hopfLikePoincare tL tR)^[n] y ∧
        y₀ < (hopfLikePoincare tL tR)^[n + 1] y := fun n ↦ by
      induction n with
      | zero => exact ⟨(hgt_branch y hgt).2, (hgt_branch y hgt).1⟩
      | succ k ih =>
        have h1 := hgt_branch _ ih.2
        exact ⟨by simpa [Function.iterate_succ_apply'] using h1.2,
          by simpa [Function.iterate_succ_apply'] using h1.1⟩
    have hstrictAnti := strictAnti_nat_of_succ_lt
      (f := fun n ↦ (hopfLikePoincare tL tR)^[n] y) fun n ↦ (hdec n).1
    exact no_periodic_if_poincare_orbit_strict htL₁ htL₂ htR₁ htR₂ p hy hcross
      fun n m hnm ↦ hstrictAnti.injective.ne hnm

/-- **Unique closed-orbit support (supercritical regime)**: when `-2 < tL < 0 < tR < 2`,
`tL + tR < 0`, and `0 < z₀`, all closed orbits of `Dynamics.planarTwoZoneFlow tL tR z₀` share the
same phase-plane image `c₁.support = c₂.support`. -/
theorem closedOrbit_support_eq_of_pos_of_add_neg {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hz₀ : 0 < z₀)
    (c₁ c₂ : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) :
    c₁.support = c₂.support := by
  obtain ⟨yStar, hyStar_pos, hyStar_fp, _⟩ :=
    existsUnique_hopfLikePoincare_fixedPoint_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum
  induction c₁ using Flow.ClosedOrbit.ind with | h p₁ => ?_
  induction c₂ using Flow.ClosedOrbit.ind with | h p₂ => ?_
  simp only [Flow.ClosedOrbit.support_mk]
  obtain ⟨t₁, ht₁⟩ := periodicTrajectory_planarTwoZoneFlow_one_crosses_fixedPoint
    htL₁ htL₂ htR₁ htR₂ hsum hyStar_pos hyStar_fp (rescalePeriodicToOne hz₀ p₁)
  obtain ⟨t₂, ht₂⟩ := periodicTrajectory_planarTwoZoneFlow_one_crosses_fixedPoint
    htL₁ htL₂ htR₁ htR₂ hsum hyStar_pos hyStar_fp (rescalePeriodicToOne hz₀ p₂)
  have ht₁' : planarTwoZoneFlow tL tR z₀ t₁ p₁.point = z₀ • WithLp.toLp 2 ![0, yStar] := by
    have hsm := planarTwoZoneFlow_smul hz₀ tL tR 1 t₁ (z₀⁻¹ • p₁.point)
    rw [mul_one, show z₀ • (z₀⁻¹ • p₁.point) = p₁.point by rw [← mul_smul, mul_inv_cancel₀ hz₀.ne',
      one_smul]] at hsm
    rw [hsm, show planarTwoZoneFlow tL tR 1 t₁ (z₀⁻¹ • p₁.point) = WithLp.toLp 2 ![0, yStar]
      from ht₁]
  have ht₂' : planarTwoZoneFlow tL tR z₀ t₂ p₂.point = z₀ • WithLp.toLp 2 ![0, yStar] := by
    have hsm := planarTwoZoneFlow_smul hz₀ tL tR 1 t₂ (z₀⁻¹ • p₂.point)
    rw [mul_one, show z₀ • (z₀⁻¹ • p₂.point) = p₂.point by rw [← mul_smul, mul_inv_cancel₀ hz₀.ne',
      one_smul]] at hsm
    rw [hsm, show planarTwoZoneFlow tL tR 1 t₂ (z₀⁻¹ • p₂.point) = WithLp.toLp 2 ![0, yStar]
      from ht₂]
  have hjoin : planarTwoZoneFlow tL tR z₀ (t₁ - t₂) p₁.point = p₂.point := by
    rw [sub_eq_add_neg, add_comm t₁ (-t₂), Flow.map_add, ht₁', ← ht₂', ← Flow.map_add,
      neg_add_cancel, Flow.map_zero_apply]
  rw [← hjoin, Flow.orbit_apply]

/-- **Unique minimal period (supercritical regime)**: when `-2 < tL < 0 < tR < 2`, `tL + tR < 0`,
and `0 < z₀`, all closed orbits of `Dynamics.planarTwoZoneFlow tL tR z₀` share the same minimal
period `c₁.minimalPeriod = c₂.minimalPeriod`. -/
theorem closedOrbit_minimalPeriod_eq_of_pos_of_add_neg {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hz₀ : 0 < z₀)
    (c₁ c₂ : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) :
    c₁.minimalPeriod = c₂.minimalPeriod := by
  have hsup := closedOrbit_support_eq_of_pos_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum hz₀ c₁ c₂
  induction c₁ using Flow.ClosedOrbit.ind with | h p₁ => ?_
  induction c₂ using Flow.ClosedOrbit.ind with | h p₂ => ?_
  simp only [Flow.ClosedOrbit.support_mk] at hsup
  simp only [Flow.ClosedOrbit.minimalPeriod_mk]
  exact Flow.minimalPeriod_eq_of_mem_orbit _ (hsup ▸ Flow.mem_orbit_self _ p₁.point)

/-- **Unique primitive limit cycle (supercritical regime)**: when `-2 < tL < 0 < tR < 2`,
`tL + tR < 0`, and `0 < z₀`, `Dynamics.planarTwoZoneFlow tL tR z₀` has at most one primitive
closed orbit `Subsingleton { c : Flow.ClosedOrbit ... // c.IsPrimitive }`. -/
theorem subsingleton_isPrimitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : tL + tR < 0) (hz₀ : 0 < z₀) :
    Subsingleton { c : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀) // c.IsPrimitive } := by
  refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ Subtype.ext ?_⟩
  refine Flow.ClosedOrbit.ext
    (closedOrbit_support_eq_of_pos_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum hz₀ c₁ c₂) ?_
  rw [Flow.ClosedOrbit.isPrimitive_iff.1 hc₁, Flow.ClosedOrbit.isPrimitive_iff.1 hc₂]
  exact closedOrbit_minimalPeriod_eq_of_pos_of_add_neg htL₁ htL₂ htR₁ htR₂ hsum hz₀ c₁ c₂

/-- **Unique closed-orbit support (subcritical regime)**: when `-2 < tL < 0 < tR < 2`,
`0 < tL + tR`, and `z₀ < 0`, all closed orbits of `Dynamics.planarTwoZoneFlow tL tR z₀` share the
same phase-plane image `c₁.support = c₂.support`. -/
theorem closedOrbit_support_eq_of_neg_of_add_pos {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hz₀ : z₀ < 0)
    (c₁ c₂ : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) :
    c₁.support = c₂.support := by
  induction c₁ using Flow.ClosedOrbit.ind with | h p₁ => ?_
  induction c₂ using Flow.ClosedOrbit.ind with | h p₂ => ?_
  simp only [Flow.ClosedOrbit.support_mk]
  let q₁ := reflectPeriodic p₁
  let q₂ := reflectPeriodic p₂
  have hsup := closedOrbit_support_eq_of_pos_of_add_neg
    (tL := -tR) (tR := -tL) (z₀ := -z₀)
    (neg_lt_neg htR₂) (neg_lt_zero.2 htR₁) (neg_pos.2 htL₂) (neg_lt.2 htL₁)
    (by linarith [hsum]) (neg_pos.2 hz₀)
    (Flow.ClosedOrbit.mk q₁) (Flow.ClosedOrbit.mk q₂)
  simp only [Flow.ClosedOrbit.support_mk] at hsup
  obtain ⟨t, ht⟩ := (Flow.mem_orbit_iff (planarTwoZoneFlow (-tR) (-tL) (-z₀))).1
    (hsup ▸ Flow.mem_orbit_self _ q₂.point)
  have hconj := planarTwoZoneFlow_neg_planarReflectX tL tR (-z₀) t (planarReflectX p₁.point)
  simp only [neg_neg, planarReflectX_planarReflectX] at hconj
  have h2 : planarTwoZoneFlow tL tR z₀ (-t) p₁.point = p₂.point := by
    rw [hconj]
    have hreq : planarTwoZoneFlow (-tR) (-tL) (-z₀) t (planarReflectX p₁.point) =
        planarReflectX p₂.point := ht
    rw [hreq, planarReflectX_planarReflectX]
  rw [← h2, Flow.orbit_apply]

/-- **Unique minimal period (subcritical regime)**: when `-2 < tL < 0 < tR < 2`, `0 < tL + tR`,
and `z₀ < 0`, all closed orbits of `Dynamics.planarTwoZoneFlow tL tR z₀` share the same minimal
period `c₁.minimalPeriod = c₂.minimalPeriod`. -/
theorem closedOrbit_minimalPeriod_eq_of_neg_of_add_pos {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hz₀ : z₀ < 0)
    (c₁ c₂ : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀)) :
    c₁.minimalPeriod = c₂.minimalPeriod := by
  have hsup := closedOrbit_support_eq_of_neg_of_add_pos htL₁ htL₂ htR₁ htR₂ hsum hz₀ c₁ c₂
  induction c₁ using Flow.ClosedOrbit.ind with | h p₁ => ?_
  induction c₂ using Flow.ClosedOrbit.ind with | h p₂ => ?_
  simp only [Flow.ClosedOrbit.support_mk] at hsup
  simp only [Flow.ClosedOrbit.minimalPeriod_mk]
  exact Flow.minimalPeriod_eq_of_mem_orbit _ (hsup ▸ Flow.mem_orbit_self _ p₁.point)

/-- **Unique primitive limit cycle (subcritical regime)**: when `-2 < tL < 0 < tR < 2`,
`0 < tL + tR`, and `z₀ < 0`, `Dynamics.planarTwoZoneFlow tL tR z₀` has at most one primitive
closed orbit `Subsingleton { c : Flow.ClosedOrbit ... // c.IsPrimitive }`. -/
theorem subsingleton_isPrimitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos {tL tR z₀ : ℝ}
    (htL₁ : -2 < tL) (htL₂ : tL < 0) (htR₁ : 0 < tR) (htR₂ : tR < 2)
    (hsum : 0 < tL + tR) (hz₀ : z₀ < 0) :
    Subsingleton { c : Flow.ClosedOrbit (planarTwoZoneFlow tL tR z₀) // c.IsPrimitive } := by
  refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ Subtype.ext ?_⟩
  refine Flow.ClosedOrbit.ext
    (closedOrbit_support_eq_of_neg_of_add_pos htL₁ htL₂ htR₁ htR₂ hsum hz₀ c₁ c₂) ?_
  rw [Flow.ClosedOrbit.isPrimitive_iff.1 hc₁, Flow.ClosedOrbit.isPrimitive_iff.1 hc₂]
  exact closedOrbit_minimalPeriod_eq_of_neg_of_add_pos htL₁ htL₂ htR₁ htR₂ hsum hz₀ c₁ c₂

end Dynamics
