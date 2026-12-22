module

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Characteristic Flows, Inflow Transport Stability, and Space-Time Control-Volume Conservation

This module develops general 1D hyperbolic conservation-law characteristic theory, inflow-boundary
linear advection initial-boundary value problems with exact $L^p$ characteristic pullback
stability, space-time trapezoidal control-volume boundary flux conservation via moving-boundary
Leibniz differentiation, trapezoidal quadrature exactness for affine functions, and
variable-velocity advection slope deformation.

## Main declarations

* `TauCeti.PDE.charMap`, `TauCeti.PDE.strictMono_charMap_of_deriv_ge`,
  `TauCeti.PDE.bijective_charMap_of_deriv_ge`, `TauCeti.PDE.bijective_charMap_of_deriv_nonneg`,
  `TauCeti.PDE.bijective_charMap_of_lt_inv_neg_inf`,
  `TauCeti.PDE.IsQuasilinearTransportSolution.const_along_straight_characteristic`: characteristic
  flow map $x_0 \mapsto x_0 + t \, c(x_0)$, global bijectivity before breaking time, and
  straight-line characteristic constancy.
* `TauCeti.PDE.inflowBoundary`, `TauCeti.PDE.linearTransportSol`,
  `TauCeti.PDE.isClassicalConservationSolution_linearTransportSol_{init,inflow}_{pos,neg}`:
  inflow boundary $\Gamma_-$ and exact method-of-characteristics solution for
  $\partial_t u + \alpha \partial_x u = 0$ on $(a, b) \times (0, T)$.
* `TauCeti.PDE.intervalIntegral_comp_sub_shift`, `TauCeti.PDE.intervalIntegral_comp_inflow_pos`,
  `TauCeti.PDE.intervalIntegral_comp_inflow_neg`,
  `TauCeti.PDE.eLpNorm_toReal_rpow_eq_intervalIntegral`,
  `TauCeti.PDE.eLpNorm_eq_ofReal_intervalIntegral_rpow`,
  `TauCeti.PDE.integral_abs_sub_linearTransportSol_rpow_le`,
  `TauCeti.PDE.eLpNorm_sub_linearTransportSol_le`: exact characteristic pullback identities,
  canonical `MeasureTheory.eLpNorm` interval-integral bridges, and sharp $L^p$ inflow stability.
* `TauCeti.PDE.variableVelocity_advection_pde`, `TauCeti.PDE.variableVelocity_deriv_space_eq`:
  exact solution $u(t, x) = u_0(x e^{-c t})$ and slope amplification for
  $\partial_t u + c x \partial_x u = 0$.
* `TauCeti.PDE.trapezoidBoundaryFlux`,
  `TauCeti.PDE.trapezoidBoundaryFlux_eq_zero_of_isClassicalConservationSolution`,
  `TauCeti.PDE.intervalIntegral_affine_eq_trapezoid`,
  `TauCeti.PDE.intervalIntegral_affineMap_eq_trapezoid`: space-time trapezoidal boundary flux
  conservation and exact trapezoidal quadrature for affine functions.
* `TauCeti.PDE.trapezoidBoundaryFlux_linear_travelingWave_eq_zero`,
  `TauCeti.PDE.not_injective_charMap_neg_one`, `TauCeti.PDE.bijective_charMap_neg_of_lt_one`:
  non-vacuity and sharpness witnesses.

## References

* Zhiqiang Cai, Brooke Hejnal, *Evolving Neural Network (ENN) Method for One-Dimensional Scalar
  Hyperbolic Conservation Laws: I Linear and Quadratic Fluxes*, arXiv:2312.06919 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Characteristic flow map, global bijectivity, and breaking time -/

section CharacteristicMap

/-- The characteristic flow map $x_0 \mapsto x_0 + t \, c(x_0)$ propagating initial spatial
positions along straight characteristics with speed field $c : \mathbb{R} \to \mathbb{R}$ over
elapsed time $t \in \mathbb{R}$. -/
def charMap (c : ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  x₀ + t * c x₀

/-- Evaluation formula for the characteristic flow map `charMap`. -/
@[simp, grind =]
theorem charMap_apply (c : ℝ → ℝ) (t x₀ : ℝ) :
    charMap c t x₀ = x₀ + t * c x₀ := (rfl)

/-- At time `t = 0`, the characteristic flow map `charMap c 0` is the identity. -/
@[grind =]
theorem charMap_zero (c : ℝ → ℝ) (x₀ : ℝ) :
    charMap c 0 x₀ = x₀ := by simp [charMap_apply]

/-- For a constant speed field `x ↦ α`, `charMap (fun _ ↦ α) t x₀ = x₀ + t * α`. -/
theorem charMap_const (α t x₀ : ℝ) :
    charMap (fun _ ↦ α) t x₀ = x₀ + t * α := (rfl)

/-- Spatial derivative of `charMap c t`: if `c` has derivative `c'` at `x₀`, then
`x ↦ charMap c t x` has derivative `1 + t * c'` at `x₀`. -/
theorem hasDerivAt_charMap_space {c : ℝ → ℝ} {t x₀ c' : ℝ} (hc : HasDerivAt c c' x₀) :
    HasDerivAt (charMap c t) (1 + t * c') x₀ :=
  ((hasDerivAt_id x₀).add (hc.const_mul t)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ charMap_apply c t x)

/-- Temporal derivative of `charMap`: `t ↦ charMap c t x₀` has constant derivative `c x₀`. -/
theorem hasDerivAt_charMap_time (c : ℝ → ℝ) (t x₀ : ℝ) :
    HasDerivAt (fun s ↦ charMap c s x₀) (c x₀) t :=
  (((hasDerivAt_const t x₀).add ((hasDerivAt_id t).mul_const (c x₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ charMap_apply c s x₀)).congr_deriv (by ring)

/-- Lower bound `(1 + t * m) * (x₂ - x₁) ≤ charMap c t x₂ - charMap c t x₁`
for `x₁ ≤ x₂` when `c' ≥ m` and `t ≥ 0`. -/
private lemma mul_sub_le_charMap_sub {c c' : ℝ → ℝ} {m t x₁ x₂ : ℝ}
    (hc : ∀ x, HasDerivAt c (c' x) x) (hm : ∀ x, m ≤ c' x)
    (ht : 0 ≤ t) (hx : x₁ ≤ x₂) :
    (1 + t * m) * (x₂ - x₁) ≤ charMap c t x₂ - charMap c t x₁ := by
  let g : ℝ → ℝ := fun x ↦ charMap c t x - (1 + t * m) * x
  have hg : ∀ x, HasDerivAt g (t * (c' x - m)) x := fun x ↦
    ((hasDerivAt_charMap_space (t := t) (hc x)).sub
      ((hasDerivAt_id x).const_mul (1 + t * m))).congr_deriv (by ring)
  have hle : g x₁ ≤ g x₂ :=
    monotone_of_deriv_nonneg (fun x ↦ (hg x).differentiableAt)
      (fun x ↦ by rw [(hg x).deriv]; exact mul_nonneg ht (sub_nonneg.mpr (hm x))) hx
  dsimp [g] at hle
  linarith

/-- Strict monotonicity of the characteristic map before gradient blow-up: if `c` has derivative
`c'` bounded below by `m`, `t ≥ 0`, and `1 + t * m > 0`, then `charMap c t` is strictly increasing
on `ℝ`. -/
theorem strictMono_charMap_of_deriv_ge {c c' : ℝ → ℝ} {m t : ℝ}
    (hc : ∀ x, HasDerivAt c (c' x) x) (hm : ∀ x, m ≤ c' x)
    (ht : 0 ≤ t) (hpos : 0 < 1 + t * m) :
    StrictMono (charMap c t) := fun _ _ hlt ↦ by
  have hdisp := mul_sub_le_charMap_sub hc hm ht hlt.le
  have hmul : 0 < (1 + t * m) * (_ - _) := mul_pos hpos (sub_pos.mpr hlt)
  linarith

/-- Global characteristic bijectivity before breaking time: if `c` has derivative `c'` bounded
below by `m`, `t ≥ 0`, and `1 + t * m > 0`, then `charMap c t : ℝ → ℝ` is bijective. -/
theorem bijective_charMap_of_deriv_ge {c c' : ℝ → ℝ} {m t : ℝ}
    (hc : ∀ x, HasDerivAt c (c' x) x) (hm : ∀ x, m ≤ c' x)
    (ht : 0 ≤ t) (hpos : 0 < 1 + t * m) :
    Function.Bijective (charMap c t) := by
  refine ⟨(strictMono_charMap_of_deriv_ge hc hm ht hpos).injective, fun y ↦ ?_⟩
  have hcont : Continuous (charMap c t) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_charMap_space (hc x)).continuousAt
  set K : ℝ := 1 + t * m
  set M : ℝ := |y - charMap c t 0| / K + 1
  have hM : 0 ≤ M := by positivity
  have hKM : K * M = |y - charMap c t 0| + K := by dsimp [M]; field_simp [hpos.ne']
  have hupper : y ≤ charMap c t M := by
    have := mul_sub_le_charMap_sub hc hm ht hM
    linarith [le_abs_self (y - charMap c t 0)]
  have hlower : charMap c t (-M) ≤ y := by
    have := mul_sub_le_charMap_sub hc hm ht (neg_nonpos.mpr hM)
    linarith [neg_le_abs (y - charMap c t 0)]
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hlower, hupper⟩
  exact ⟨x, hx⟩

/-- Global characteristic bijectivity for nondecreasing speed profiles: if `c' ≥ 0` everywhere on
`ℝ`, then `charMap c t` is bijective for every `t ≥ 0`. -/
theorem bijective_charMap_of_deriv_nonneg {c c' : ℝ → ℝ} {t : ℝ}
    (hc : ∀ x, HasDerivAt c (c' x) x) (hnn : ∀ x, 0 ≤ c' x) (ht : 0 ≤ t) :
    Function.Bijective (charMap c t) :=
  bijective_charMap_of_deriv_ge hc hnn ht (by linarith)

/-- Global characteristic bijectivity strictly before the critical breaking time $t^* = -1 / m$:
if `c'` is bounded below by `m < 0`, then `charMap c t` is bijective for every
`0 ≤ t < -1 / m`. -/
theorem bijective_charMap_of_lt_inv_neg_inf {c c' : ℝ → ℝ} {m t : ℝ}
    (hc : ∀ x, HasDerivAt c (c' x) x) (hm : ∀ x, m ≤ c' x) (hm_neg : m < 0)
    (ht0 : 0 ≤ t) (ht : t < -1 / m) :
    Function.Bijective (charMap c t) := by
  have hpos : 0 < 1 + t * m := by
    have h1 : t * (-m) < (-1 / m) * (-m) := mul_lt_mul_of_pos_right ht (neg_pos.mpr hm_neg)
    have h2 : (-1 / m) * (-m) = 1 := by field_simp [hm_neg.ne]
    linarith
  exact bijective_charMap_of_deriv_ge hc hm ht0 hpos

/-- Straight-line characteristic constancy for quasilinear scalar conservation laws: if `u` is a
Fréchet-differentiable quasilinear transport solution on `I × Ω` with `I` convex, and the
characteristic curve `γ` from `(t₀, x₀)` remains in `Ω`, then `u` is constant along `γ` and
`γ` coincides with `t ↦ x₀ + (t - t₀) * deriv f (u (t₀, x₀))` on `I`. -/
theorem IsQuasilinearTransportSolution.const_along_straight_characteristic
    {f γ : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} {t₀ x₀ : ℝ}
    (hI : Convex ℝ I)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u (t, x))
    (hsol : IsQuasilinearTransportSolution f I Ω u)
    (hγ : ∀ t ∈ I, γ t ∈ Ω ∧ HasDerivAt γ (deriv f (u (t, γ t))) t)
    (ht₀ : t₀ ∈ I) (hγ₀ : γ t₀ = x₀) {t : ℝ} (ht : t ∈ I) :
    u (t, γ t) = u (t₀, x₀) ∧ γ t = x₀ + (t - t₀) * deriv f (u (t₀, x₀)) := by
  have hconst : ∀ s ∈ I, u (s, γ s) = u (t₀, x₀) := fun s hs ↦ by
    rw [hsol.const_along_characteristic hI hu hγ hs ht₀, hγ₀]
  refine ⟨hconst t ht, ?_⟩
  let ψ : ℝ → ℝ := fun s ↦ γ s - (x₀ + (s - t₀) * deriv f (u (t₀, x₀)))
  have hψ : ∀ s ∈ I, HasDerivAt ψ 0 s := fun s hs ↦ by
    have h1 : HasDerivAt γ (deriv f (u (t₀, x₀))) s := by
      simpa [hconst s hs] using (hγ s hs).2
    have h2 := (hasDerivAt_const s x₀).add
      (((hasDerivAt_id s).sub_const t₀).mul_const (deriv f (u (t₀, x₀))))
    exact (h1.sub h2).congr_deriv (by ring)
  have hle := hI.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s hs ↦ (hψ s hs).differentiableAt) (fun s hs ↦ by simp [(hψ s hs).deriv]) ht₀ ht
  have hzero : ψ t - ψ t₀ = 0 := norm_le_zero_iff.mp (hle.trans_eq (zero_mul _))
  have hψ₀ : ψ t₀ = 0 := by simp [ψ, hγ₀]
  dsimp [ψ] at hzero hψ₀
  linarith

/-- Sharpness witness (negative): for `c(x) = -x`, the breaking time is $t^* = 1$ and
`charMap (fun x ↦ -x) 1` collapses all of `ℝ` to `0`, hence is not injective. -/
theorem not_injective_charMap_neg_one :
    ¬ Function.Injective (charMap (fun x : ℝ ↦ -x) 1) := fun hinj ↦
  zero_ne_one (hinj (by simp [charMap_apply] : charMap (fun x : ℝ ↦ -x) 1 0 = _))

/-- Sharpness witness (positive): for `c(x) = -x`, `charMap (fun x ↦ -x) t` is bijective for
every `0 ≤ t < 1` (strictly before the breaking time $t^* = 1$). -/
theorem bijective_charMap_neg_of_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Function.Bijective (charMap (fun x : ℝ ↦ -x) t) :=
  bijective_charMap_of_lt_inv_neg_inf (m := -1)
    (fun x ↦ (hasDerivAt_id x).neg) (fun _ ↦ le_rfl) (by norm_num) ht0 (by norm_num; exact ht1)

end CharacteristicMap

/-! ### Inflow boundary and linear advection initial-boundary value problem -/

section LinearInflowTransport

/-- The inflow boundary $\Gamma_- \subseteq (0, T) \times \{a, b\}$ (in `(t, x)` coordinates) for
the one-dimensional linear advection equation $\partial_t u + \alpha \partial_x u = 0$ on
$(a, b) \times (0, T)$: `(0, T) × {a}` when $\alpha > 0$, `(0, T) × {b}` when $\alpha < 0$, and
empty when $\alpha = 0$. -/
def inflowBoundary (a b T α : ℝ) : Set (ℝ × ℝ) :=
  if 0 < α then Ioo 0 T ×ˢ {a} else if α < 0 then Ioo 0 T ×ˢ {b} else ∅

/-- Definitional unfolding of the inflow boundary `inflowBoundary`. -/
theorem inflowBoundary_def (a b T α : ℝ) :
    inflowBoundary a b T α =
      if 0 < α then Ioo 0 T ×ˢ {a} else if α < 0 then Ioo 0 T ×ˢ {b} else ∅ := (rfl)

/-- For positive advection speed `α > 0`, the inflow boundary is `(0, T) × {a}`. -/
@[simp, grind =]
theorem inflowBoundary_of_pos {a b T α : ℝ} (hα : 0 < α) :
    inflowBoundary a b T α = Ioo 0 T ×ˢ {a} := by
  rw [inflowBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- For negative advection speed `α < 0`, the inflow boundary is `(0, T) × {b}`. -/
@[simp, grind =]
theorem inflowBoundary_of_neg {a b T α : ℝ} (hα : α < 0) :
    inflowBoundary a b T α = Ioo 0 T ×ˢ {b} := by
  rw [inflowBoundary_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- For zero advection speed `α = 0`, the inflow boundary is empty. -/
@[simp, grind =]
theorem inflowBoundary_of_zero (a b T : ℝ) :
    inflowBoundary a b T 0 = ∅ := by
  rw [inflowBoundary_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]

/-- Exact method-of-characteristics solution (in `(t, x)` coordinates) of the linear advection
initial-boundary value problem $\partial_t u + \alpha \partial_x u = 0$ on $(a, b) \times (0, T)$
with initial datum `u₀` at `t = 0` and inflow boundary datum `g` on `inflowBoundary a b T α`. -/
def linearTransportSol (a b α : ℝ) (u₀ g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < α then
    if a + α * p.1 ≤ p.2 then u₀ (p.2 - α * p.1) else g (p.1 - (p.2 - a) / α)
  else if α < 0 then
    if p.2 ≤ b + α * p.1 then u₀ (p.2 - α * p.1) else g (p.1 - (p.2 - b) / α)
  else
    u₀ p.2

/-- Definitional unfolding of the linear transport solution `linearTransportSol`. -/
theorem linearTransportSol_def (a b α : ℝ) (u₀ g : ℝ → ℝ) (p : ℝ × ℝ) :
    linearTransportSol a b α u₀ g p =
      if 0 < α then
        if a + α * p.1 ≤ p.2 then u₀ (p.2 - α * p.1) else g (p.1 - (p.2 - a) / α)
      else if α < 0 then
        if p.2 ≤ b + α * p.1 then u₀ (p.2 - α * p.1) else g (p.1 - (p.2 - b) / α)
      else
        u₀ p.2 := (rfl)

/-- Value of `linearTransportSol` in the initial region `a + α * t ≤ x` when `α > 0`. -/
@[simp, grind =]
theorem linearTransportSol_init_pos {a b α t x : ℝ} {u₀ g : ℝ → ℝ}
    (hα : 0 < α) (hx : a + α * t ≤ x) :
    linearTransportSol a b α u₀ g (t, x) = u₀ (x - α * t) := by
  rw [linearTransportSol_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Value of `linearTransportSol` in the inflow region `x < a + α * t` when `α > 0`. -/
@[simp, grind =]
theorem linearTransportSol_inflow_pos {a b α t x : ℝ} {u₀ g : ℝ → ℝ}
    (hα : 0 < α) (hx : x < a + α * t) :
    linearTransportSol a b α u₀ g (t, x) = g (t - (x - a) / α) := by
  rw [linearTransportSol_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- Value of `linearTransportSol` in the initial region `x ≤ b + α * t` when `α < 0`. -/
@[simp, grind =]
theorem linearTransportSol_init_neg {a b α t x : ℝ} {u₀ g : ℝ → ℝ}
    (hα : α < 0) (hx : x ≤ b + α * t) :
    linearTransportSol a b α u₀ g (t, x) = u₀ (x - α * t) := by
  rw [linearTransportSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_left_iff.mpr fun h ↦ absurd hα h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Value of `linearTransportSol` in the inflow region `b + α * t < x` when `α < 0`. -/
@[simp, grind =]
theorem linearTransportSol_inflow_neg {a b α t x : ℝ} {u₀ g : ℝ → ℝ}
    (hα : α < 0) (hx : b + α * t < x) :
    linearTransportSol a b α u₀ g (t, x) = g (t - (x - b) / α) := by
  rw [linearTransportSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le),
    ite_eq_left_iff.mpr fun h ↦ absurd hα h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- For zero advection speed `α = 0`, `linearTransportSol` is stationary and equals `u₀ p.2`. -/
@[simp, grind =]
theorem linearTransportSol_zero_speed (a b : ℝ) (u₀ g : ℝ → ℝ) (p : ℝ × ℝ) :
    linearTransportSol a b 0 u₀ g p = u₀ p.2 := by
  rw [linearTransportSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]

/-- Initial trace at `t = 0`: for every `x ∈ [a, b]` and any speed `α ∈ ℝ`,
`linearTransportSol a b α u₀ g (0, x) = u₀ x`. -/
@[simp, grind =]
theorem linearTransportSol_time_zero {a b α x : ℝ} {u₀ g : ℝ → ℝ} (hx : x ∈ Icc a b) :
    linearTransportSol a b α u₀ g (0, x) = u₀ x := by
  rcases lt_trichotomy 0 α with hα | rfl | hα
  · rw [linearTransportSol_init_pos hα (by simpa using hx.1)]; simp
  · simp
  · rw [linearTransportSol_init_neg hα (by simpa using hx.2)]; simp

/-- Left inflow trace at `x = a` when `α > 0` and `t > 0`. -/
@[grind =]
theorem linearTransportSol_left_of_pos {a b α t : ℝ} {u₀ g : ℝ → ℝ}
    (hα : 0 < α) (ht : 0 < t) :
    linearTransportSol a b α u₀ g (t, a) = g t := by
  rw [linearTransportSol_inflow_pos hα (by linarith [mul_pos hα ht])]; simp

/-- Right inflow trace at `x = b` when `α < 0` and `t > 0`. -/
@[grind =]
theorem linearTransportSol_right_of_neg {a b α t : ℝ} {u₀ g : ℝ → ℝ}
    (hα : α < 0) (ht : 0 < t) :
    linearTransportSol a b α u₀ g (t, b) = g t := by
  rw [linearTransportSol_inflow_neg hα (by linarith [mul_neg_of_neg_of_pos hα ht])]; simp

/-- Helper: classical conservation-law verification when `u` locally matches `u₀(x - α * t)`. -/
private lemma isClassicalConservationSolution_of_eventually_traveling {α : ℝ} {I Ω : Set ℝ}
    {u : ℝ × ℝ → ℝ} {u₀ : ℝ → ℝ}
    (ht_eq : ∀ t ∈ I, ∀ x ∈ Ω,
      (fun s ↦ u (s, x)) =ᶠ[𝓝 t] fun s ↦ u₀ (x - α * s))
    (hx_eq : ∀ t ∈ I, ∀ x ∈ Ω,
      (fun y ↦ u (t, y)) =ᶠ[𝓝 x] fun y ↦ u₀ (y - α * t))
    (hu₀ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u₀ (x - α * t)) :
    IsClassicalConservationSolution (fun v ↦ α * v) I Ω u := by
  rw [isClassicalConservationSolution_iff]
  intro t ht x hx
  have ht_in : HasDerivAt (fun s : ℝ ↦ x - α * s) (0 - α * 1) t :=
    (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul α)
  have hx_in : HasDerivAt (fun y : ℝ ↦ y - α * t) 1 x := (hasDerivAt_id x).sub_const (α * t)
  have hdt : HasDerivAt (fun s ↦ u (s, x)) (deriv u₀ (x - α * t) * (0 - α * 1)) t :=
    ((hu₀ t ht x hx).hasDerivAt.comp t ht_in).congr_of_eventuallyEq (ht_eq t ht x hx)
  have hdx : HasDerivAt (fun y ↦ α * u (t, y)) (α * (deriv u₀ (x - α * t) * 1)) x :=
    (((hu₀ t ht x hx).hasDerivAt.comp x hx_in).const_mul α).congr_of_eventuallyEq
      ((hx_eq t ht x hx).mono fun _ hy ↦ congrArg (α * ·) hy)
  exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv]; ring⟩

/-- Helper: classical conservation-law verification when `u` locally matches
`g(t - (x - c) / α)`. -/
private lemma isClassicalConservationSolution_of_eventually_inflow {α c : ℝ} {I Ω : Set ℝ}
    {u : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hα : α ≠ 0)
    (ht_eq : ∀ t ∈ I, ∀ x ∈ Ω,
      (fun s ↦ u (s, x)) =ᶠ[𝓝 t] fun s ↦ g (s - (x - c) / α))
    (hx_eq : ∀ t ∈ I, ∀ x ∈ Ω,
      (fun y ↦ u (t, y)) =ᶠ[𝓝 x] fun y ↦ g (t - (y - c) / α))
    (hg : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ g (t - (x - c) / α)) :
    IsClassicalConservationSolution (fun v ↦ α * v) I Ω u := by
  rw [isClassicalConservationSolution_iff]
  intro t ht x hx
  have ht_in : HasDerivAt (fun s : ℝ ↦ s - (x - c) / α) 1 t :=
    (hasDerivAt_id t).sub_const ((x - c) / α)
  have hx_in : HasDerivAt (fun y : ℝ ↦ t - (y - c) / α) (0 - 1 / α) x :=
    (hasDerivAt_const x t).sub (((hasDerivAt_id x).sub_const c).div_const α)
  have hdt : HasDerivAt (fun s ↦ u (s, x)) (deriv g (t - (x - c) / α) * 1) t :=
    ((hg t ht x hx).hasDerivAt.comp t ht_in).congr_of_eventuallyEq (ht_eq t ht x hx)
  have hdx : HasDerivAt (fun y ↦ α * u (t, y)) (α * (deriv g (t - (x - c) / α) * (0 - 1 / α))) x :=
    (((hg t ht x hx).hasDerivAt.comp x hx_in).const_mul α).congr_of_eventuallyEq
      ((hx_eq t ht x hx).mono fun _ hy ↦ congrArg (α * ·) hy)
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]; field_simp [hα]; ring

/-- Helper: strict linear-characteristic inequality `c + α * t < x` holds on a neighborhood
in both `t` and `x`. -/
private lemma eventually_linear_lt {c α t x : ℝ} (h : c + α * t < x) :
    (∀ᶠ s in 𝓝 t, c + α * s < x) ∧ (∀ᶠ y in 𝓝 x, c + α * t < y) :=
  ⟨(isOpen_lt (continuous_const.add (continuous_const.mul continuous_id))
      continuous_const).mem_nhds h,
    (isOpen_lt continuous_const continuous_id).mem_nhds h⟩

/-- Helper: strict linear-characteristic inequality `x < c + α * t` holds on a neighborhood
in both `t` and `x`. -/
private lemma eventually_lt_linear {c α t x : ℝ} (h : x < c + α * t) :
    (∀ᶠ s in 𝓝 t, x < c + α * s) ∧ (∀ᶠ y in 𝓝 x, y < c + α * t) :=
  ⟨(isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds h,
    (isOpen_lt continuous_id continuous_const).mem_nhds h⟩

/-- Classical PDE satisfaction on any product region `I × Ω` lying strictly inside the initial
characteristic region `{a + α * t < x}` when `α > 0`. -/
theorem isClassicalConservationSolution_linearTransportSol_init_pos
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ}
    (hα : 0 < α) (hreg : ∀ t ∈ I, ∀ x ∈ Ω, a + α * t < x)
    (hu₀ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u₀ (x - α * t)) :
    IsClassicalConservationSolution (fun v ↦ α * v) I Ω (linearTransportSol a b α u₀ g) :=
  isClassicalConservationSolution_of_eventually_traveling
    (fun t ht x hx ↦ (eventually_linear_lt (hreg t ht x hx)).1.mono fun _ hs ↦
      linearTransportSol_init_pos hα hs.le)
    (fun t ht x hx ↦ (eventually_linear_lt (hreg t ht x hx)).2.mono fun _ hy ↦
      linearTransportSol_init_pos hα hy.le)
    hu₀

/-- Classical PDE satisfaction on any product region `I × Ω` lying strictly inside the inflow
characteristic region `{x < a + α * t}` when `α > 0`. -/
theorem isClassicalConservationSolution_linearTransportSol_inflow_pos
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ}
    (hα : 0 < α) (hreg : ∀ t ∈ I, ∀ x ∈ Ω, x < a + α * t)
    (hg : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ g (t - (x - a) / α)) :
    IsClassicalConservationSolution (fun v ↦ α * v) I Ω (linearTransportSol a b α u₀ g) :=
  isClassicalConservationSolution_of_eventually_inflow hα.ne'
    (fun t ht x hx ↦ (eventually_lt_linear (hreg t ht x hx)).1.mono fun _ hs ↦
      linearTransportSol_inflow_pos hα hs)
    (fun t ht x hx ↦ (eventually_lt_linear (hreg t ht x hx)).2.mono fun _ hy ↦
      linearTransportSol_inflow_pos hα hy)
    hg

/-- Classical PDE satisfaction on any product region `I × Ω` lying strictly inside the initial
characteristic region `{x < b + α * t}` when `α < 0`. -/
theorem isClassicalConservationSolution_linearTransportSol_init_neg
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ}
    (hα : α < 0) (hreg : ∀ t ∈ I, ∀ x ∈ Ω, x < b + α * t)
    (hu₀ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u₀ (x - α * t)) :
    IsClassicalConservationSolution (fun v ↦ α * v) I Ω (linearTransportSol a b α u₀ g) :=
  isClassicalConservationSolution_of_eventually_traveling
    (fun t ht x hx ↦ (eventually_lt_linear (hreg t ht x hx)).1.mono fun _ hs ↦
      linearTransportSol_init_neg hα hs.le)
    (fun t ht x hx ↦ (eventually_lt_linear (hreg t ht x hx)).2.mono fun _ hy ↦
      linearTransportSol_init_neg hα hy.le)
    hu₀

/-- Classical PDE satisfaction on any product region `I × Ω` lying strictly inside the inflow
characteristic region `{b + α * t < x}` when `α < 0`. -/
theorem isClassicalConservationSolution_linearTransportSol_inflow_neg
    {a b α : ℝ} {I Ω : Set ℝ} {u₀ g : ℝ → ℝ}
    (hα : α < 0) (hreg : ∀ t ∈ I, ∀ x ∈ Ω, b + α * t < x)
    (hg : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ g (t - (x - b) / α)) :
    IsClassicalConservationSolution (fun v ↦ α * v) I Ω (linearTransportSol a b α u₀ g) :=
  isClassicalConservationSolution_of_eventually_inflow hα.ne
    (fun t ht x hx ↦ (eventually_linear_lt (hreg t ht x hx)).1.mono fun _ hs ↦
      linearTransportSol_inflow_neg hα hs)
    (fun t ht x hx ↦ (eventually_linear_lt (hreg t ht x hx)).2.mono fun _ hy ↦
      linearTransportSol_inflow_neg hα hy)
    hg

/-! ### Variable-velocity advection and exponential gradient deformation -/

/-- Exact classical solution of the variable-velocity linear transport equation
$\partial_t u + c x \partial_x u = 0$: if `u₀` is differentiable at `x * Real.exp (-c * t)`, then
`u (t, x) = u₀ (x * Real.exp (-c * t))` satisfies `∂ₜ u + c * x * ∂ₓ u = 0`. -/
theorem variableVelocity_advection_pde {c t x : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (x * Real.exp (-c * t))) :
    deriv (fun s ↦ u₀ (x * Real.exp (-c * s))) t +
      c * x * deriv (fun y ↦ u₀ (y * Real.exp (-c * t))) x = 0 := by
  have ht_in : HasDerivAt (fun s : ℝ ↦ x * Real.exp (-c * s))
      (x * (Real.exp (-c * t) * (-c * 1))) t :=
    ((Real.hasDerivAt_exp (-c * t)).comp t ((hasDerivAt_id t).const_mul (-c))).const_mul x
  have hx_in : HasDerivAt (fun y : ℝ ↦ y * Real.exp (-c * t)) (1 * Real.exp (-c * t)) x :=
    (hasDerivAt_id x).mul_const (Real.exp (-c * t))
  have hdt : HasDerivAt (fun s ↦ u₀ (x * Real.exp (-c * s)))
      (deriv u₀ (x * Real.exp (-c * t)) * (x * (Real.exp (-c * t) * (-c * 1)))) t :=
    hu₀.hasDerivAt.comp t ht_in
  have hdx : HasDerivAt (fun y ↦ u₀ (y * Real.exp (-c * t)))
      (deriv u₀ (x * Real.exp (-c * t)) * (1 * Real.exp (-c * t))) x :=
    hu₀.hasDerivAt.comp x hx_in
  rw [hdt.deriv, hdx.deriv]
  ring

/-- Spatial derivative amplification for variable-velocity advection
$\partial_t u + c x \partial_x u = 0$: the profile `u (t, x) = u₀ (x * Real.exp (-c * t))`
exhibits exponential slope deformation
`∂ₓ u (t, x) = Real.exp (-c * t) * deriv u₀ (x * Real.exp (-c * t))`. -/
theorem variableVelocity_deriv_space_eq {c t x : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (x * Real.exp (-c * t))) :
    deriv (fun y ↦ u₀ (y * Real.exp (-c * t))) x =
      Real.exp (-c * t) * deriv u₀ (x * Real.exp (-c * t)) := by
  have hdx : HasDerivAt (fun y ↦ u₀ (y * Real.exp (-c * t)))
      (deriv u₀ (x * Real.exp (-c * t)) * (1 * Real.exp (-c * t))) x :=
    hu₀.hasDerivAt.comp x ((hasDerivAt_id x).mul_const (Real.exp (-c * t)))
  rw [hdx.deriv]
  ring

end LinearInflowTransport

/-! ### Exact $L^p$ characteristic pullback identities and stability -/

section LpCharacteristicStability

/-- Characteristic translation change of variables on the initial region:
$\int_{a + \alpha t}^{b} h(x - \alpha t) \, dx = \int_{a}^{b - \alpha t} h(y) \, dy$. -/
theorem intervalIntegral_comp_sub_shift (h : ℝ → ℝ) (a b α t : ℝ) :
    (∫ x in (a + α * t)..b, h (x - α * t)) = ∫ y in a..(b - α * t), h y := by
  rw [intervalIntegral.integral_comp_sub_right h (α * t)]
  simp only [add_sub_cancel_right]

/-- Helper: general affine inflow change of variables on an arbitrary interval `[a, b]`. -/
private lemma intervalIntegral_comp_inflow_general {α : ℝ} (hα : α ≠ 0) (h : ℝ → ℝ)
    (c t a b : ℝ) :
    (∫ x in a..b, h (t - (x - c) / α)) =
      α * ∫ s in (t - (b - c) / α)..(t - (a - c) / α), h s := by
  have hrewrite : (fun x : ℝ ↦ h (t - (x - c) / α)) =
      fun x : ℝ ↦ h ((t + c / α) - x / α) := funext fun x ↦ by congr 1; ring
  rw [hrewrite, intervalIntegral.integral_comp_sub_div h hα (t + c / α), smul_eq_mul]
  congr 1; congr 1 <;> ring

/-- Characteristic inflow change of variables for positive speed `α > 0`:
$\int_{a}^{a + \alpha t} h\bigl(t - (x - a)/\alpha\bigr)\,dx = \alpha \int_{0}^{t} h(s)\,ds$. -/
theorem intervalIntegral_comp_inflow_pos {α : ℝ} (hα : 0 < α) (h : ℝ → ℝ) (a t : ℝ) :
    (∫ x in a..(a + α * t), h (t - (x - a) / α)) = α * ∫ s in (0 : ℝ)..t, h s := by
  rw [intervalIntegral_comp_inflow_general hα.ne' h a t a (a + α * t)]
  have hlo : t - (a + α * t - a) / α = 0 := by field_simp [hα.ne']; ring
  rw [hlo, sub_self, zero_div, sub_zero]

/-- Characteristic inflow change of variables for negative speed `α < 0`:
$\int_{b + \alpha t}^{b} h\bigl(t - (x - b)/\alpha\bigr)\,dx = (-\alpha) \int_{0}^{t} h(s)\,ds$. -/
theorem intervalIntegral_comp_inflow_neg {α : ℝ} (hα : α < 0) (h : ℝ → ℝ) (b t : ℝ) :
    (∫ x in (b + α * t)..b, h (t - (x - b) / α)) = (-α) * ∫ s in (0 : ℝ)..t, h s := by
  rw [intervalIntegral_comp_inflow_general hα.ne h b t (b + α * t) b]
  have hhi : t - (b + α * t - b) / α = 0 := by field_simp [hα.ne]; ring
  rw [sub_self, zero_div, sub_zero, hhi, intervalIntegral.integral_symm 0 t]
  ring

/-- Canonical `MeasureTheory.eLpNorm` bridge to interval integrals on `(a, b)`: for `0 < p` and
`a ≤ b`, any `h ∈ L^p(a, b)` satisfies
`(eLpNorm h (ENNReal.ofReal p) (volume.restrict (Ioo a b))).toReal ^ p = ∫ x in a..b, |h x| ^ p`.
-/
theorem eLpNorm_toReal_rpow_eq_intervalIntegral {h : ℝ → ℝ} {a b p : ℝ}
    (hp : 0 < p) (hab : a ≤ b)
    (hh : MemLp h (ENNReal.ofReal p) (volume.restrict (Ioo a b))) :
    (eLpNorm h (ENNReal.ofReal p) (volume.restrict (Ioo a b))).toReal ^ p =
      ∫ x in a..b, |h x| ^ p := by
  have hlp := lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hh.aestronglyMeasurable
  rw [← toReal_eLpNorm, ENNReal.toReal_ofReal hp.le] at hlp
  have hint_nonneg : 0 ≤ ∫ x in Ioo a b, ‖h x‖ ^ p :=
    setIntegral_nonneg measurableSet_Ioo fun x _ ↦ Real.rpow_nonneg (norm_nonneg (h x)) p
  rw [hlp, ← Real.rpow_mul hint_nonneg, inv_mul_cancel₀ hp.ne', Real.rpow_one,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  simp only [Real.norm_eq_abs]

/-- Explicit `ENNReal.ofReal` formula for `MeasureTheory.eLpNorm` on `(a, b)`: for `0 < p` and
`a ≤ b`, if `h ∈ L^p(a, b)`, then `eLpNorm h (ENNReal.ofReal p) (volume.restrict (Ioo a b))`
equals `ENNReal.ofReal ((∫ x in a..b, |h x| ^ p) ^ (1 / p))`. -/
theorem eLpNorm_eq_ofReal_intervalIntegral_rpow {h : ℝ → ℝ} {a b p : ℝ}
    (hp : 0 < p) (hab : a ≤ b)
    (hh : MemLp h (ENNReal.ofReal p) (volume.restrict (Ioo a b))) :
    eLpNorm h (ENNReal.ofReal p) (volume.restrict (Ioo a b)) =
      ENNReal.ofReal ((∫ x in a..b, |h x| ^ p) ^ (1 / p)) := by
  rw [← eLpNorm_toReal_rpow_eq_intervalIntegral hp hab hh,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div, mul_inv_cancel₀ hp.ne', Real.rpow_one,
    ENNReal.ofReal_toReal hh.eLpNorm_ne_top]

/-- Helper: `IntervalIntegrable` transport along an affine inflow map `x ↦ t - (x - c) / α`. -/
private lemma intervalIntegrable_comp_inflow {α : ℝ} (hα : α ≠ 0) (φ : ℝ → ℝ)
    {c t x₁ x₂ : ℝ}
    (hφ : IntervalIntegrable φ volume (t - (x₁ - c) / α) (t - (x₂ - c) / α)) :
    IntervalIntegrable (fun x ↦ φ (t - (x - c) / α)) volume x₁ x₂ := by
  have h1 : IntervalIntegrable (fun y ↦ φ ((t + c / α) - y)) volume
      (x₁ / α) (x₂ / α) := by
    have h1' := hφ.comp_sub_left (t + c / α)
    have ha1 : (t + c / α) - (t - (x₁ - c) / α) = x₁ / α := by field_simp [hα]; ring
    have hb1 : (t + c / α) - (t - (x₂ - c) / α) = x₂ / α := by field_simp [hα]; ring
    rwa [ha1, hb1] at h1'
  have h2 := h1.comp_mul_right (c := α⁻¹)
  rw [show (x₁ / α) / α⁻¹ = x₁ by field_simp [hα],
    show (x₂ / α) / α⁻¹ = x₂ by field_simp [hα]] at h2
  exact h2.congr_ae (Eventually.of_forall fun x ↦ by dsimp only; congr 1; field_simp [hα]; ring)

/-- Helper: nonnegative sub-interval monotonicity `∫ x in c..d, φ x ≤ ∫ x in a..b, φ x`
whenever `a ≤ c ≤ d ≤ b` and `φ ≥ 0`. -/
private lemma intervalIntegral_le_of_subinterval {φ : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hnn : ∀ x, 0 ≤ φ x)
    (hint : IntervalIntegrable φ volume a b) :
    (∫ x in c..d, φ x) ≤ ∫ x in a..b, φ x := by
  have h1 := hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac (hcd.trans hdb)))
  have h2 := hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hac (hcd.trans hdb))
    (mem_uIcc_of_le (hac.trans hcd) hdb))
  have h3 := hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (hac.trans hcd) hdb))
  have hsplit : (∫ x in a..b, φ x) =
      (∫ x in a..c, φ x) + (∫ x in c..d, φ x) + (∫ x in d..b, φ x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
  have hnn1 : 0 ≤ ∫ x in a..c, φ x := intervalIntegral.integral_nonneg_of_forall hac hnn
  have hnn3 : 0 ≤ ∫ x in d..b, φ x := intervalIntegral.integral_nonneg_of_forall hdb hnn
  linarith

/-- Sharp $L^p$ characteristic stability for 1D linear advection (both `α > 0` and `α < 0`):
for any `p : ℝ` (including `p ≥ 1`), `α ≠ 0`, `0 ≤ t ≤ T`, and `a ≤ b`, the $p$-th power spatial
error at time `t` is bounded by the initial error on `[a, b]` plus `|α|` times the inflow error on
`[0, T]`. -/
theorem integral_abs_sub_linearTransportSol_rpow_le
    {a b T α t p : ℝ} {u₀ v₀ g h : ℝ → ℝ}
    (hα : α ≠ 0) (ht0 : 0 ≤ t) (htT : t ≤ T) (hab : a ≤ b)
    (hinit : IntervalIntegrable (fun x ↦ |u₀ x - v₀ x| ^ p) volume a b)
    (hinflow : IntervalIntegrable (fun s ↦ |g s - h s| ^ p) volume 0 T) :
    (∫ x in a..b, |linearTransportSol a b α u₀ g (t, x) -
        linearTransportSol a b α v₀ h (t, x)| ^ p) ≤
      (∫ x in a..b, |u₀ x - v₀ x| ^ p) + |α| * (∫ s in (0 : ℝ)..T, |g s - h s| ^ p) := by
  let E : ℝ → ℝ := fun x ↦
    |linearTransportSol a b α u₀ g (t, x) - linearTransportSol a b α v₀ h (t, x)| ^ p
  let Φ : ℝ → ℝ := fun y ↦ |u₀ y - v₀ y| ^ p
  let Ψ : ℝ → ℝ := fun s ↦ |g s - h s| ^ p
  have hΦ_nn : ∀ x : ℝ, 0 ≤ Φ x := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hΨ_nn : ∀ s : ℝ, 0 ≤ Ψ s := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hΦ_int_nn : 0 ≤ ∫ x in a..b, Φ x := intervalIntegral.integral_nonneg_of_forall hab hΦ_nn
  have hinflow_t : IntervalIntegrable Ψ volume 0 t :=
    hinflow.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ht0 htT))
  have hinflow_le : (∫ s in (0 : ℝ)..t, Ψ s) ≤ ∫ s in (0 : ℝ)..T, Ψ s :=
    intervalIntegral_le_of_subinterval le_rfl ht0 htT hΨ_nn hinflow
  change (∫ x in a..b, E x) ≤ (∫ x in a..b, Φ x) + |α| * (∫ s in (0 : ℝ)..T, Ψ s)
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · -- Negative speed `α < 0`.
    have habs : |α| = -α := abs_of_neg hneg
    rcases le_or_gt a (b + α * t) with hsplit_a | hfull
    · -- Mixed initial and inflow regions: split `[a, b]` at `b + α * t`.
      have hsplit_b : b + α * t ≤ b := by nlinarith
      have hEqL : ∀ x ∈ Ioo a (b + α * t), E x = Φ (x - α * t) := fun x hx ↦ by
        simp only [E, Φ, linearTransportSol_init_neg hneg hx.2.le]
      have hEqR : ∀ x ∈ Ioo (b + α * t) b, E x = Ψ (t - (x - b) / α) := fun x hx ↦ by
        simp only [E, Ψ, linearTransportSol_inflow_neg hneg hx.1]
      have hinit_sub : IntervalIntegrable Φ volume (a - α * t) b :=
        hinit.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by nlinarith) (by nlinarith)))
      have hL_int : IntervalIntegrable E volume a (b + α * t) :=
        (by simpa [sub_add_cancel] using hinit_sub.comp_sub_right (α * t) :
            IntervalIntegrable (fun x ↦ Φ (x - α * t)) volume a (b + α * t)).congr_uIoo
          fun x hx ↦ (hEqL x (uIoo_of_le hsplit_a ▸ hx)).symm
      have hR_int : IntervalIntegrable E volume (b + α * t) b := by
        have hin : IntervalIntegrable (fun x ↦ Ψ (t - (x - b) / α)) volume (b + α * t) b := by
          refine intervalIntegrable_comp_inflow hneg.ne Ψ ?_
          have h0 : t - (b + α * t - b) / α = 0 := by field_simp [hneg.ne]; ring
          have ht' : t - (b - b) / α = t := by simp
          rwa [h0, ht']
        exact hin.congr_uIoo fun x hx ↦ (hEqR x (uIoo_of_le hsplit_b ▸ hx)).symm
      have hL_eq : (∫ x in a..(b + α * t), E x) = ∫ y in (a - α * t)..b, Φ y := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hsplit_a hEqL,
          intervalIntegral.integral_comp_sub_right Φ (α * t)]
        simp only [add_sub_cancel_right]
      have hR_eq : (∫ x in (b + α * t)..b, E x) = (-α) * ∫ s in (0 : ℝ)..t, Ψ s := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hsplit_b hEqR]
        exact intervalIntegral_comp_inflow_neg hneg Ψ b t
      rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int, hL_eq, hR_eq, habs]
      have hL_le : (∫ y in (a - α * t)..b, Φ y) ≤ ∫ x in a..b, Φ x :=
        intervalIntegral_le_of_subinterval (by nlinarith) (by nlinarith) le_rfl hΦ_nn hinit
      have hR_le := mul_le_mul_of_nonneg_left hinflow_le (by linarith : 0 ≤ -α)
      linarith
    · -- Pure inflow region (`b + α * t < a`): every `x ∈ (a, b)` traces back to `x = b`.
      have hEq : ∀ x ∈ Ioo a b, E x = Ψ (t - (x - b) / α) := fun x hx ↦ by
        simp only [E, Ψ, linearTransportSol_inflow_neg hneg (hfull.trans hx.1)]
      have hs0 : 0 ≤ t - (a - b) / α :=
        sub_nonneg.mpr <| (div_le_iff_of_neg hneg).mpr (by linarith)
      have hst : t - (a - b) / α ≤ t :=
        sub_le_self t (div_nonneg_of_nonpos (sub_nonpos.mpr hab) hneg.le)
      have hsub_le : (∫ s in (t - (a - b) / α)..t, Ψ s) ≤ ∫ s in (0 : ℝ)..T, Ψ s :=
        intervalIntegral_le_of_subinterval hs0 hst htT hΨ_nn hinflow
      have hE_eq : (∫ x in a..b, E x) = (-α) * ∫ s in (t - (a - b) / α)..t, Ψ s := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hab hEq,
          intervalIntegral_comp_inflow_general hneg.ne Ψ b t a b]
        rw [sub_self, zero_div, sub_zero, intervalIntegral.integral_symm (t - (a - b) / α) t]
        ring
      have hR_le := mul_le_mul_of_nonneg_left hsub_le (by linarith : 0 ≤ -α)
      rw [hE_eq, habs]
      linarith
  · -- Positive speed `α > 0`.
    have habs : |α| = α := abs_of_pos hpos
    rcases le_or_gt (a + α * t) b with hsplit_b | hfull
    · -- Mixed inflow and initial regions: split `[a, b]` at `a + α * t`.
      have hsplit_a : a ≤ a + α * t := by nlinarith
      have hEqL : ∀ x ∈ Ioo a (a + α * t), E x = Ψ (t - (x - a) / α) := fun x hx ↦ by
        simp only [E, Ψ, linearTransportSol_inflow_pos hpos hx.2]
      have hEqR : ∀ x ∈ Ioo (a + α * t) b, E x = Φ (x - α * t) := fun x hx ↦ by
        simp only [E, Φ, linearTransportSol_init_pos hpos hx.1.le]
      have hinit_sub : IntervalIntegrable Φ volume a (b - α * t) :=
        hinit.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by nlinarith) (by nlinarith)))
      have hL_int : IntervalIntegrable E volume a (a + α * t) := by
        have hin : IntervalIntegrable (fun x ↦ Ψ (t - (x - a) / α)) volume a (a + α * t) := by
          refine intervalIntegrable_comp_inflow hpos.ne' Ψ ?_
          have ht' : t - (a - a) / α = t := by simp
          have h0 : t - (a + α * t - a) / α = 0 := by field_simp [hpos.ne']; ring
          rw [ht', h0]
          exact hinflow_t.symm
        exact hin.congr_uIoo fun x hx ↦ (hEqL x (uIoo_of_le hsplit_a ▸ hx)).symm
      have hR_int : IntervalIntegrable E volume (a + α * t) b :=
        (by simpa [sub_add_cancel] using hinit_sub.comp_sub_right (α * t) :
            IntervalIntegrable (fun x ↦ Φ (x - α * t)) volume (a + α * t) b).congr_uIoo
          fun x hx ↦ (hEqR x (uIoo_of_le hsplit_b ▸ hx)).symm
      have hL_eq : (∫ x in a..(a + α * t), E x) = α * ∫ s in (0 : ℝ)..t, Ψ s := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hsplit_a hEqL]
        exact intervalIntegral_comp_inflow_pos hpos Ψ a t
      have hR_eq : (∫ x in (a + α * t)..b, E x) = ∫ y in a..(b - α * t), Φ y := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hsplit_b hEqR]
        exact intervalIntegral_comp_sub_shift Φ a b α t
      rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int, hL_eq, hR_eq, habs]
      have hR_le : (∫ y in a..(b - α * t), Φ y) ≤ ∫ x in a..b, Φ x :=
        intervalIntegral_le_of_subinterval le_rfl (by nlinarith) (by nlinarith) hΦ_nn hinit
      have hL_le := mul_le_mul_of_nonneg_left hinflow_le hpos.le
      linarith
    · -- Pure inflow region (`b < a + α * t`): every `x ∈ (a, b)` traces back to `x = a`.
      have hEq : ∀ x ∈ Ioo a b, E x = Ψ (t - (x - a) / α) := fun x hx ↦ by
        simp only [E, Ψ, linearTransportSol_inflow_pos hpos (hx.2.trans hfull)]
      have hs0 : 0 ≤ t - (b - a) / α :=
        sub_nonneg.mpr <| (div_le_iff₀ hpos).mpr (by linarith)
      have hst : t - (b - a) / α ≤ t :=
        sub_le_self t (div_nonneg (sub_nonneg.mpr hab) hpos.le)
      have hsub_le : (∫ s in (t - (b - a) / α)..t, Ψ s) ≤ ∫ s in (0 : ℝ)..T, Ψ s :=
        intervalIntegral_le_of_subinterval hs0 hst htT hΨ_nn hinflow
      have hE_eq : (∫ x in a..b, E x) = α * ∫ s in (t - (b - a) / α)..t, Ψ s := by
        rw [intervalIntegral.integral_congr_Ioo_of_le hab hEq,
          intervalIntegral_comp_inflow_general hpos.ne' Ψ a t a b]
        simp only [sub_self, zero_div, sub_zero]
      have hL_le := mul_le_mul_of_nonneg_left hsub_le hpos.le
      rw [hE_eq, habs]
      linarith

/-- Canonical `MeasureTheory.eLpNorm` corollary of `integral_abs_sub_linearTransportSol_rpow_le`:
for `0 < p` (including `p ≥ 1`), `α ≠ 0`, `0 ≤ t ≤ T`, and `a ≤ b`, under `MemLp` hypotheses for
initial, inflow, and time-`t` errors, the spatial $L^p$ norm of the difference at time `t` is
bounded by the combined initial and inflow $L^p$ norms via `ENNReal.ofReal`. -/
theorem eLpNorm_sub_linearTransportSol_le
    {a b T α t p : ℝ} {u₀ v₀ g h : ℝ → ℝ}
    (hp : 0 < p) (hα : α ≠ 0) (ht0 : 0 ≤ t) (htT : t ≤ T) (hab : a ≤ b)
    (hinit : MemLp (fun x ↦ u₀ x - v₀ x) (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    (hinflow : MemLp (fun s ↦ g s - h s) (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)))
    (hsol : MemLp (fun x ↦ linearTransportSol a b α u₀ g (t, x) -
        linearTransportSol a b α v₀ h (t, x))
      (ENNReal.ofReal p) (volume.restrict (Ioo a b))) :
    eLpNorm (fun x ↦ linearTransportSol a b α u₀ g (t, x) -
        linearTransportSol a b α v₀ h (t, x))
      (ENNReal.ofReal p) (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal
        (((eLpNorm (fun x ↦ u₀ x - v₀ x) (ENNReal.ofReal p)
            (volume.restrict (Ioo a b))).toReal ^ p +
          |α| * (eLpNorm (fun s ↦ g s - h s) (ENNReal.ofReal p)
            (volume.restrict (Ioo 0 T))).toReal ^ p) ^ (1 / p)) := by
  have h0T : 0 ≤ T := ht0.trans htT
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hinit_int : IntervalIntegrable (fun x ↦ |u₀ x - v₀ x| ^ p) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab, IntegrableOn]
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hinit.integrable_norm_rpow hp₀ hptop
  have hinflow_int : IntervalIntegrable (fun s ↦ |g s - h s| ^ p) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h0T, IntegrableOn]
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hinflow.integrable_norm_rpow hp₀ hptop
  have hbd := integral_abs_sub_linearTransportSol_rpow_le hα ht0 htT hab hinit_int hinflow_int
  rw [eLpNorm_eq_ofReal_intervalIntegral_rpow hp hab hsol,
    eLpNorm_toReal_rpow_eq_intervalIntegral hp hab hinit,
    eLpNorm_toReal_rpow_eq_intervalIntegral hp h0T hinflow]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (intervalIntegral.integral_nonneg_of_forall hab fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hbd (by positivity))

end LpCharacteristicStability

/-! ### Space-time trapezoidal control-volume boundary flux conservation and quadrature -/

section SpaceTimeTrapezoid

/-- Primitive boundary flux contour integral
$\int_{\partial V} (u \, n_t + f(u) \, n_x) \, ds$ over the space-time trapezoid $V$ on $[t_1, t_2]$
bounded on the left by $x_L(t) = x_{L1} + \frac{t - t_1}{t_2 - t_1} (x_{L2} - x_{L1})$ and on the
right by $x_R(t) = x_{R1} + \frac{t - t_1}{t_2 - t_1} (x_{R2} - x_{R1})$. -/
def trapezoidBoundaryFlux (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (t₁ t₂ xL₁ xL₂ xR₁ xR₂ : ℝ) : ℝ :=
  (∫ x in xL₂..xR₂, u (t₂, x)) - (∫ x in xL₁..xR₁, u (t₁, x)) +
    (∫ t in t₁..t₂,
      (f (u (t, xR₁ + (t - t₁) / (t₂ - t₁) * (xR₂ - xR₁))) -
        u (t, xR₁ + (t - t₁) / (t₂ - t₁) * (xR₂ - xR₁)) *
          ((xR₂ - xR₁) / (t₂ - t₁)))) -
    (∫ t in t₁..t₂,
      (f (u (t, xL₁ + (t - t₁) / (t₂ - t₁) * (xL₂ - xL₁))) -
        u (t, xL₁ + (t - t₁) / (t₂ - t₁) * (xL₂ - xL₁)) *
          ((xL₂ - xL₁) / (t₂ - t₁))))

/-- Definitional unfolding of the trapezoidal boundary flux integral `trapezoidBoundaryFlux`. -/
theorem trapezoidBoundaryFlux_def (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (t₁ t₂ xL₁ xL₂ xR₁ xR₂ : ℝ) :
    trapezoidBoundaryFlux f u t₁ t₂ xL₁ xL₂ xR₁ xR₂ =
      (∫ x in xL₂..xR₂, u (t₂, x)) - (∫ x in xL₁..xR₁, u (t₁, x)) +
        (∫ t in t₁..t₂,
          (f (u (t, xR₁ + (t - t₁) / (t₂ - t₁) * (xR₂ - xR₁))) -
            u (t, xR₁ + (t - t₁) / (t₂ - t₁) * (xR₂ - xR₁)) *
              ((xR₂ - xR₁) / (t₂ - t₁)))) -
        (∫ t in t₁..t₂,
          (f (u (t, xL₁ + (t - t₁) / (t₂ - t₁) * (xL₂ - xL₁))) -
            u (t, xL₁ + (t - t₁) / (t₂ - t₁) * (xL₂ - xL₁)) *
              ((xL₂ - xL₁) / (t₂ - t₁)))) :=
  (rfl)

/-- Helper: derivative and interval inclusion for a linear trapezoid lateral edge. -/
private lemma linearEdge_hasDerivAt_and_mapsTo {A B t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ < t₂)
    (hx₁ : x₁ ∈ Icc A B) (hx₂ : x₂ ∈ Icc A B) :
    (∀ t, HasDerivAt (fun τ ↦ x₁ + (τ - t₁) / (t₂ - t₁) * (x₂ - x₁))
        ((x₂ - x₁) / (t₂ - t₁)) t) ∧
      MapsTo (fun τ ↦ x₁ + (τ - t₁) / (t₂ - t₁) * (x₂ - x₁))
        (Icc t₁ t₂) (Icc A B) := by
  have htne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.ne'
  refine ⟨fun t ↦ ?_, fun t ht_mem ↦ ?_⟩
  · have h1 := (((hasDerivAt_id t).sub_const t₁).div_const (t₂ - t₁)).mul_const (x₂ - x₁)
    exact ((hasDerivAt_const t x₁).add h1).congr_deriv (by field_simp [htne]; ring)
  · have hθ0 : 0 ≤ (t - t₁) / (t₂ - t₁) :=
      div_nonneg (sub_nonneg.mpr ht_mem.1) (sub_pos.mpr ht).le
    have hθ1 : (t - t₁) / (t₂ - t₁) ≤ 1 :=
      (div_le_one (sub_pos.mpr ht)).mpr (sub_le_sub_right ht_mem.2 t₁)
    have hconv : x₁ + (t - t₁) / (t₂ - t₁) * (x₂ - x₁) =
        (1 - (t - t₁) / (t₂ - t₁)) * x₁ + ((t - t₁) / (t₂ - t₁)) * x₂ := by ring
    dsimp only
    rw [hconv]
    exact ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2, hx₂.2]⟩

/-- Helper: interval integrability of the lateral normal flux `f(u(t, e(t))) - u(t, e(t)) * s`. -/
private lemma intervalIntegrable_lateralFlux {f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {e : ℝ → ℝ} {A B t₁ t₂ s : ℝ} (ht : t₁ ≤ t₂)
    (hu : ContinuousOn u (Icc t₁ t₂ ×ˢ Icc A B))
    (hfu : ContinuousOn (fun p : ℝ × ℝ ↦ f (u p)) (Icc t₁ t₂ ×ˢ Icc A B))
    (he_cont : ContinuousOn e (Icc t₁ t₂)) (he_map : MapsTo e (Icc t₁ t₂) (Icc A B)) :
    IntervalIntegrable (fun t ↦ f (u (t, e t)) - u (t, e t) * s) volume t₁ t₂ := by
  have hpair : ContinuousOn (fun t ↦ (t, e t)) (Icc t₁ t₂) := continuousOn_id.prodMk he_cont
  have hmap : MapsTo (fun t ↦ (t, e t)) (Icc t₁ t₂) (Icc t₁ t₂ ×ˢ Icc A B) :=
    fun t h ↦ ⟨h, he_map h⟩
  exact ((hfu.comp hpair hmap).sub
    ((hu.comp hpair hmap).mul continuousOn_const)).intervalIntegrable_of_Icc ht

/-- Space-time trapezoidal control-volume boundary flux conservation: if `u` is a classical
conservation solution on `[t₁, t₂] × [A, B]` (`t₁ < t₂`) with `xL₁, xL₂, xR₁, xR₂ ∈ [A, B]`
and `u`, `f ∘ u`, `∂ₜ u` jointly continuous on `[t₁, t₂] × [A, B]`, then
`trapezoidBoundaryFlux f u t₁ t₂ xL₁ xL₂ xR₁ xR₂ = 0`. -/
theorem trapezoidBoundaryFlux_eq_zero_of_isClassicalConservationSolution
    {f : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {A B t₁ t₂ xL₁ xL₂ xR₁ xR₂ : ℝ}
    (ht : t₁ < t₂)
    (hxL₁ : xL₁ ∈ Icc A B) (hxL₂ : xL₂ ∈ Icc A B)
    (hxR₁ : xR₁ ∈ Icc A B) (hxR₂ : xR₂ ∈ Icc A B)
    (hu_cont : ContinuousOn u (Icc t₁ t₂ ×ˢ Icc A B))
    (hfu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f (u p)) (Icc t₁ t₂ ×ˢ Icc A B))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u (s, p.2)) p.1)
      (Icc t₁ t₂ ×ˢ Icc A B))
    (hsol : IsClassicalConservationSolution f (Icc t₁ t₂) (Icc A B) u) :
    trapezoidBoundaryFlux f u t₁ t₂ xL₁ xL₂ xR₁ xR₂ = 0 := by
  have hsol' := isClassicalConservationSolution_iff.mp hsol
  have htne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.ne'
  let xL : ℝ → ℝ := fun t ↦ xL₁ + (t - t₁) / (t₂ - t₁) * (xL₂ - xL₁)
  let xR : ℝ → ℝ := fun t ↦ xR₁ + (t - t₁) / (t₂ - t₁) * (xR₂ - xR₁)
  let sL : ℝ := (xL₂ - xL₁) / (t₂ - t₁)
  let sR : ℝ := (xR₂ - xR₁) / (t₂ - t₁)
  have hxL_t₁ : xL t₁ = xL₁ := by simp [xL]
  have hxL_t₂ : xL t₂ = xL₂ := by dsimp [xL]; field_simp [htne]; ring
  have hxR_t₁ : xR t₁ = xR₁ := by simp [xR]
  have hxR_t₂ : xR t₂ = xR₂ := by dsimp [xR]; field_simp [htne]; ring
  obtain ⟨hxL_deriv, hxL_mem⟩ := linearEdge_hasDerivAt_and_mapsTo ht hxL₁ hxL₂
  obtain ⟨hxR_deriv, hxR_mem⟩ := linearEdge_hasDerivAt_and_mapsTo ht hxR₁ hxR₂
  have hxL_cont : ContinuousOn xL (Icc t₁ t₂) :=
    fun t _ ↦ (hxL_deriv t).continuousAt.continuousWithinAt
  have hxR_cont : ContinuousOn xR (Icc t₁ t₂) :=
    fun t _ ↦ (hxR_deriv t).continuousAt.continuousWithinAt
  let F : ℝ → ℝ → ℝ := fun x t ↦ u (t, x)
  let Ft : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u (s, x)) t
  have hswap : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1)) (Icc A B ×ˢ Icc t₁ t₂)
      (Icc t₁ t₂ ×ˢ Icc A B) := fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc t₁ t₂) :=
    hu_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc t₁ t₂) :=
    hut_cont.comp (continuousOn_snd.prodMk continuousOn_fst) hswap
  have hderiv_F : ∀ x ∈ Icc A B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Icc t₁ t₂) t := fun x hx t ht_mem ↦
    (hsol' t ht_mem x hx).1.hasDerivAt.hasDerivWithinAt
  let M : ℝ → ℝ := fun t ↦ ∫ x in (xL t)..(xR t), F x t
  let g : ℝ → ℝ := fun t ↦
    (f (u (t, xL t)) - u (t, xL t) * sL) - (f (u (t, xR t)) - u (t, xR t) * sR)
  have hM_cont : ContinuousOn M (Icc t₁ t₂) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hF_cont hxL_cont hxR_cont hxL_mem hxR_mem
  have hM_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt M (g t) (Icc t₁ t₂) t :=
    fun t ht_mem ↦ by
      have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
        hF_cont hFt_cont hderiv_F ht_mem
        (eventually_mem_nhdsWithin.mono fun τ hτ ↦ hxL_mem hτ)
        (eventually_mem_nhdsWithin.mono fun τ hτ ↦ hxR_mem hτ)
        (hxL_deriv t).hasDerivWithinAt (hxR_deriv t).hasDerivWithinAt
      have hflux_int : (∫ x in (xL t)..(xR t), Ft x t) =
          -(f (u (t, xR t)) - f (u (t, xL t))) := by
        have hderiv_flux : ∀ x ∈ uIcc (xL t) (xR t),
            HasDerivAt (fun y ↦ -(f (u (t, y)))) (Ft x t) x := fun x hx ↦ by
          obtain ⟨_, hfx, hpde⟩ := hsol' t ht_mem x
            (uIcc_subset_Icc (hxL_mem ht_mem) (hxR_mem ht_mem) hx)
          exact hfx.hasDerivAt.neg.congr_deriv (by dsimp [Ft]; linarith)
        have hFt_int := intervalIntegral.intervalIntegrable_slice_left hFt_cont
          (hxL_mem ht_mem) (hxR_mem ht_mem) ht_mem
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_flux hFt_int
        linarith
      refine hleib.congr_deriv ?_
      dsimp [F, g]
      linarith
  have hgR_int := intervalIntegrable_lateralFlux (s := sR) ht.le hu_cont hfu_cont hxR_cont hxR_mem
  have hgL_int := intervalIntegrable_lateralFlux (s := sL) ht.le hu_cont hfu_cont hxL_cont hxL_mem
  have hM_ftc : (∫ t in t₁..t₂, g t) = M t₂ - M t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le hM_cont
      (fun t ht_mem ↦ (hM_deriv t (Ioo_subset_Icc_self ht_mem)).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (Icc_mem_nhds ht_mem.1 ht_mem.2)))
      (hgL_int.sub hgR_int)
  rw [intervalIntegral.integral_sub hgL_int hgR_int] at hM_ftc
  have hMt₁ : M t₁ = ∫ x in xL₁..xR₁, u (t₁, x) := by simp [M, F, hxL_t₁, hxR_t₁]
  have hMt₂ : M t₂ = ∫ x in xL₂..xR₂, u (t₂, x) := by simp [M, F, hxL_t₂, hxR_t₂]
  rw [trapezoidBoundaryFlux_def]
  change (∫ x in xL₂..xR₂, u (t₂, x)) - (∫ x in xL₁..xR₁, u (t₁, x)) +
      (∫ t in t₁..t₂, (f (u (t, xR t)) - u (t, xR t) * sR)) -
      (∫ t in t₁..t₂, (f (u (t, xL t)) - u (t, xL t) * sL)) = 0
  linarith

/-- Exactness of the trapezoidal quadrature rule for every affine function $x \mapsto m x + c$ on
any real interval $[a, b]$. -/
theorem intervalIntegral_affine_eq_trapezoid (m c a b : ℝ) :
    (∫ x in a..b, (m * x + c)) = (b - a) * ((m * a + c) + (m * b + c)) / 2 := by
  have hint₁ : IntervalIntegrable (fun x : ℝ ↦ m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add hint₁ intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exactness of the trapezoidal quadrature rule for any bundled real affine map
`L : ℝ →ᵃ[ℝ] ℝ`: $\int_a^b L(x) \, dx = \frac{b - a}{2}\bigl(L(a) + L(b)\bigr)$. -/
theorem intervalIntegral_affineMap_eq_trapezoid (L : ℝ →ᵃ[ℝ] ℝ) (a b : ℝ) :
    (∫ x in a..b, L x) = (b - a) * (L a + L b) / 2 := by
  have hform : ∀ x : ℝ, L x = L.linear 1 * x + L 0 := fun x ↦ by
    have h1 := L.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h1
    have hlin : L.linear x = x * L.linear 1 := by
      simpa [smul_eq_mul] using L.linear.map_smul x (1 : ℝ)
    rw [h1, hlin]; ring
  rw [show (fun x : ℝ ↦ L x) = fun x : ℝ ↦ L.linear 1 * x + L 0 from funext hform,
    intervalIntegral_affine_eq_trapezoid, ← hform a, ← hform b]

/-- Positive non-vacuity witness for space-time trapezoidal boundary flux conservation: for any
speed `α`, interval `t₁ < t₂`, and vertices `xL₁, xL₂, xR₁, xR₂`, the linear traveling wave
`u(t, x) = x - α * t` has identically zero trapezoidal boundary flux for `f(v) = α * v`. -/
theorem trapezoidBoundaryFlux_linear_travelingWave_eq_zero
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (α xL₁ xL₂ xR₁ xR₂ : ℝ) :
    trapezoidBoundaryFlux (fun v ↦ α * v) (fun q ↦ q.2 - α * q.1)
      t₁ t₂ xL₁ xL₂ xR₁ xR₂ = 0 := by
  set A : ℝ := min (min xL₁ xL₂) (min xR₁ xR₂)
  set B : ℝ := max (max xL₁ xL₂) (max xR₁ xR₂)
  have hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 - α * q.1) (Icc t₁ t₂ ×ˢ Icc A B) :=
    (continuous_snd.sub (continuous_const.mul continuous_fst)).continuousOn
  have hut_eq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ p.2 - α * s) p.1) = fun _ ↦ -α :=
    funext fun p ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ p.2 - α * s) (0 - α * 1) p.1 :=
        (hasDerivAt_const p.1 p.2).sub ((hasDerivAt_id p.1).const_mul α)
      rw [hd.deriv]; ring
  exact trapezoidBoundaryFlux_eq_zero_of_isClassicalConservationSolution ht
    ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    hu_cont (continuousOn_const.mul hu_cont) (hut_eq ▸ continuousOn_const)
    ((isClassicalConservationSolution_linear_travelingWave α).mono (subset_univ _) (subset_univ _))

end SpaceTimeTrapezoid

end TauCeti.PDE
