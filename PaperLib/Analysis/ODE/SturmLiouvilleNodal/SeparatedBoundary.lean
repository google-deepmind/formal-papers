/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.PruferSpectral

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Carathéodory Sturm–Liouville Equations and Separated-Boundary Prüfer Theory

Foundational direct theory for regular weighted second-order Sturm–Liouville equations
`-(y')' + q(x) y = λ w(x) y` on a compact interval `[a, b]` with `w, q ∈ L¹([a, b])` and
separated boundary conditions
`y(a) cos γ + y'(a) sin γ = 0`, `y(b) cos δ + y'(b) sin δ = 0`:

1. **Weighted solution predicate and separated boundary conditions (`ODE.IsWeightedSLSolOn`,
   `ODE.HasSeparatedBC`)**: reduction to `ODE.IsCaratheodorySLSolOn (fun t ↦ q t - lam * w t) 0`,
   initial-value and boundary-adapted fundamental solutions (`ODE.weightedSLIVPSol`,
   `ODE.weightedSLBoundarySol`), Cauchy uniqueness, and Green–Lagrange Wronskian vanishing under
   separated boundary conditions.
2. **Weighted Prüfer polar coordinates from arbitrary initial angle `θ₀`
   (`ODE.weightedSLPruferPhase`, `ODE.weightedSLPruferAmp`)**: polar representation of
   `ODE.weightedSLIVPSol` and `ODE.weightedSLBoundarySol`, pointwise zero transversality, strict
   upward crossing of integer multiples of `π`, strict positivity on `(a, b]` when `0 ≤ θ₀`,
   finiteness of interior zeros, and exact interior nodal count.

## Main declarations

* `ODE.IsWeightedSLSolOn`, `ODE.isWeightedSLSolOn_def`, `ODE.isWeightedSLSolOn_iff`,
  `ODE.IsWeightedSLSolOn.to_caratheodory`, `ODE.isWeightedSLSolOn_one_iff`,
  `ODE.HasSeparatedBC`, `ODE.hasSeparatedBC_def`, `ODE.hasSeparatedBC_iff`,
  `ODE.hasSeparatedBC_wronskian_sub_eq_zero`.
* `ODE.weightedSLIVPSol`, `ODE.weightedSLIVPSolDeriv`, `ODE.weightedSLBoundarySol`,
  `ODE.weightedSLBoundarySolDeriv`, `ODE.isWeightedSLSolOn_weightedSLBoundarySol`,
  `ODE.eq_const_mul_weightedSLBoundarySol`.
* `ODE.weightedSLPruferPhase`, `ODE.weightedSLPruferAmp`,
  `ODE.weightedSLBoundarySol_eq_mul_sin`, `ODE.weightedSLBoundarySolDeriv_eq_mul_cos`,
  `ODE.hasDerivWithinAt_weightedSLPruferPhase_of_eq_int_mul_pi`,
  `ODE.weightedSLPruferPhase_gt_of_eq_int_mul_pi`,
  `ODE.weightedSLPruferPhase_lt_of_eq_int_mul_pi`,
  `ODE.weightedSLPruferPhase_pos_of_mem_Ioc`,
  `ODE.finite_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero`,
  `ODE.ncard_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero`.

## References

* Yuri Ashrafyan, Dominik L. Michels, *On Ambarzumyan-type Inverse Problems of Vibrating String
  Equations*, arXiv:2008.13035 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

section Helpers

private lemma integrableOn_mul_continuousOn_Icc_sep {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma abs_sin_sq_sub_sin_sq_le_sep (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x - y| := by
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  have htrig : Real.sin x ^ 2 - Real.sin y ^ 2 = Real.sin (x + y) * Real.sin (x - y) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination Real.sin y ^ 2 * hcx - Real.sin x ^ 2 * hcy
  rw [htrig, abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

end Helpers

/-! ### 1. Weighted Sturm–Liouville Solutions and Separated Boundary Conditions -/

section WeightedSLDefs

/-- A pair `(y, y')` is a **weighted Carathéodory Sturm–Liouville solution** of
`-(y')' + q(x) y = lam * w(x) y` on `[a, b]` if `a ≤ b`, `w` and `q` are integrable on `Icc a b`,
`y` and `y'` are continuous on `Icc a b`, and both coupled Volterra integral equations hold on
`Icc a b`. -/
@[expose] def IsWeightedSLSolOn (w q : ℝ → ℝ) (lam a b : ℝ) (y y' : ℝ → ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn w (Icc a b) ∧ IntegrableOn q (Icc a b) ∧
    ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
    (∀ x ∈ Icc a b, y x = y a + ∫ t in a..x, y' t) ∧
    (∀ x ∈ Icc a b, y' x = y' a + ∫ t in a..x, (q t - lam * w t) * y t)

/-- Definitional unfolding of `ODE.IsWeightedSLSolOn`. -/
theorem isWeightedSLSolOn_def (w q : ℝ → ℝ) (lam a b : ℝ) (y y' : ℝ → ℝ) :
    IsWeightedSLSolOn w q lam a b y y' =
      (a ≤ b ∧ IntegrableOn w (Icc a b) ∧ IntegrableOn q (Icc a b) ∧
        ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        (∀ x ∈ Icc a b, y x = y a + ∫ t in a..x, y' t) ∧
        (∀ x ∈ Icc a b, y' x = y' a + ∫ t in a..x, (q t - lam * w t) * y t)) := rfl

/-- Characterization of `ODE.IsWeightedSLSolOn`. -/
@[simp, grind =]
theorem isWeightedSLSolOn_iff (w q : ℝ → ℝ) (lam a b : ℝ) (y y' : ℝ → ℝ) :
    IsWeightedSLSolOn w q lam a b y y' ↔
      a ≤ b ∧ IntegrableOn w (Icc a b) ∧ IntegrableOn q (Icc a b) ∧
        ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        (∀ x ∈ Icc a b, y x = y a + ∫ t in a..x, y' t) ∧
        (∀ x ∈ Icc a b, y' x = y' a + ∫ t in a..x, (q t - lam * w t) * y t) := Iff.rfl

/-- Equivalence between `ODE.IsWeightedSLSolOn` and `ODE.IsCaratheodorySLSolOn` with effective
potential `q - lam * w` and spectral parameter `0`. -/
theorem IsWeightedSLSolOn.to_caratheodory {w q : ℝ → ℝ} {lam a b : ℝ} {y y' : ℝ → ℝ}
    (h : IsWeightedSLSolOn w q lam a b y y') :
    IsCaratheodorySLSolOn (fun t ↦ q t - lam * w t) 0 a b y y' := by
  rcases h with ⟨hab, hw, hq, hy, hy', h1, h2⟩
  refine ⟨hab, hq.sub (hw.const_mul lam), hy, hy', h1, fun x hx ↦ ?_⟩
  simpa only [sub_zero] using h2 x hx

/-- Equivalence between `ODE.IsWeightedSLSolOn` for unit weight `w = 1` and
`ODE.IsCaratheodorySLSolOn`. -/
theorem isWeightedSLSolOn_one_iff {q : ℝ → ℝ} {lam a b : ℝ} {y y' : ℝ → ℝ} :
    IsWeightedSLSolOn 1 q lam a b y y' ↔ IsCaratheodorySLSolOn q lam a b y y' := by
  simp only [isWeightedSLSolOn_iff, isCaratheodorySLSolOn_iff, Pi.one_apply, mul_one]
  refine ⟨fun ⟨hab, _, hq, hy, hy', h1, h2⟩ ↦ ⟨hab, hq, hy, hy', h1, h2⟩,
    fun ⟨hab, hq, hy, hy', h1, h2⟩ ↦
      ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne), hq, hy, hy', h1, h2⟩⟩

variable {w q : ℝ → ℝ} {lam a b : ℝ} {y y' : ℝ → ℝ}

/-- Endpoint ordering `a ≤ b` from `ODE.IsWeightedSLSolOn`. -/
theorem IsWeightedSLSolOn.le (h : IsWeightedSLSolOn w q lam a b y y') : a ≤ b := h.1

/-- Integrability of `w` on `Icc a b`. -/
theorem IsWeightedSLSolOn.integrableOn_weight (h : IsWeightedSLSolOn w q lam a b y y') :
    IntegrableOn w (Icc a b) := h.2.1

/-- Integrability of `q` on `Icc a b`. -/
theorem IsWeightedSLSolOn.integrableOn_potential (h : IsWeightedSLSolOn w q lam a b y y') :
    IntegrableOn q (Icc a b) := h.2.2.1

/-- Continuity of `y` on `Icc a b`. -/
theorem IsWeightedSLSolOn.continuousOn_left (h : IsWeightedSLSolOn w q lam a b y y') :
    ContinuousOn y (Icc a b) := h.2.2.2.1

/-- Continuity of `y'` on `Icc a b`. -/
theorem IsWeightedSLSolOn.continuousOn_right (h : IsWeightedSLSolOn w q lam a b y y') :
    ContinuousOn y' (Icc a b) := h.2.2.2.2.1

/-- Absolute continuity of `y` on `[a, b]`. -/
theorem IsWeightedSLSolOn.absolutelyContinuousOnInterval_left
    (h : IsWeightedSLSolOn w q lam a b y y') :
    AbsolutelyContinuousOnInterval y a b :=
  h.to_caratheodory.absolutelyContinuousOnInterval_left

/-- Absolute continuity of `y'` on `[a, b]`. -/
theorem IsWeightedSLSolOn.absolutelyContinuousOnInterval_right
    (h : IsWeightedSLSolOn w q lam a b y y') :
    AbsolutelyContinuousOnInterval y' a b :=
  h.to_caratheodory.absolutelyContinuousOnInterval_right

/-- Pointwise directional derivative `HasDerivWithinAt y (y' x) (Icc a b) x` on `Icc a b`. -/
theorem IsWeightedSLSolOn.hasDerivWithinAt_left (h : IsWeightedSLSolOn w q lam a b y y')
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivWithinAt y (y' x) (Icc a b) x :=
  h.to_caratheodory.hasDerivWithinAt_left hx

/-- Almost-everywhere derivative of `y'` on `Icc a b`. -/
theorem IsWeightedSLSolOn.ae_hasDerivAt_right (h : IsWeightedSLSolOn w q lam a b y y') :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y' ((q t - lam * w t) * y t) t := by
  simpa only [sub_zero] using h.to_caratheodory.ae_hasDerivAt_right

/-- Zero pair `(0, 0)` solves the weighted Sturm–Liouville system. -/
theorem isWeightedSLSolOn_zero (hab : a ≤ b) (hw : IntegrableOn w (Icc a b))
    (hq : IntegrableOn q (Icc a b)) : IsWeightedSLSolOn w q lam a b 0 0 :=
  ⟨hab, hw, hq, continuousOn_const, continuousOn_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scalar multiplication of a weighted Sturm–Liouville solution. -/
theorem IsWeightedSLSolOn.const_mul (h : IsWeightedSLSolOn w q lam a b y y') (c : ℝ) :
    IsWeightedSLSolOn w q lam a b (fun x ↦ c * y x) (fun x ↦ c * y' x) := by
  have hc := h.to_caratheodory.const_mul c
  refine ⟨h.le, h.integrableOn_weight, h.integrableOn_potential, hc.continuousOn_left,
    hc.continuousOn_right, hc.2.2.2.2.1, fun x hx ↦ ?_⟩
  simpa only [sub_zero] using hc.2.2.2.2.2 x hx

/-- Almost-everywhere congruence in `(w, q)` and `EqOn` congruence in `(y, y')`. -/
theorem IsWeightedSLSolOn.congr {w₂ q₂ y₂ y₂' : ℝ → ℝ}
    (h : IsWeightedSLSolOn w q lam a b y y')
    (hw : w =ᵐ[volume.restrict (Icc a b)] w₂) (hq : q =ᵐ[volume.restrict (Icc a b)] q₂)
    (hy : EqOn y y₂ (Icc a b)) (hy' : EqOn y' y₂' (Icc a b)) :
    IsWeightedSLSolOn w₂ q₂ lam a b y₂ y₂' := by
  have hq_ae : (fun t ↦ q t - lam * w t) =ᵐ[volume.restrict (Icc a b)]
      (fun t ↦ q₂ t - lam * w₂ t) := by
    filter_upwards [hw, hq] with t hwt hqt; simp [hwt, hqt]
  have hcar := h.to_caratheodory.congr hq_ae hy hy'
  refine ⟨h.le, h.integrableOn_weight.congr hw, h.integrableOn_potential.congr hq,
    hcar.continuousOn_left, hcar.continuousOn_right, hcar.2.2.2.2.1, fun x hx ↦ ?_⟩
  simpa only [sub_zero] using hcar.2.2.2.2.2 x hx

/-- Cauchy uniqueness for `ODE.IsWeightedSLSolOn` from any basepoint `x₀ ∈ Icc a b`. -/
theorem eqOn_of_isWeightedSLSolOn {y₁ y₁' y₂ y₂' : ℝ → ℝ} {x₀ : ℝ}
    (h₁ : IsWeightedSLSolOn w q lam a b y₁ y₁') (h₂ : IsWeightedSLSolOn w q lam a b y₂ y₂')
    (hx₀ : x₀ ∈ Icc a b) (hy₀ : y₁ x₀ = y₂ x₀) (hy₀' : y₁' x₀ = y₂' x₀) :
    EqOn y₁ y₂ (Icc a b) ∧ EqOn y₁' y₂' (Icc a b) :=
  eqOn_of_isCaratheodorySLSolOn h₁.to_caratheodory h₂.to_caratheodory hx₀ hy₀ hy₀'

/-- Green–Lagrange Wronskian identity for two weighted Sturm–Liouville solutions on `[c, d]`. -/
theorem green_lagrange_wronskian_weighted {w₁ q₁ w₂ q₂ u u' v v' : ℝ → ℝ}
    {lam₁ lam₂ a b c d : ℝ}
    (hu : IsWeightedSLSolOn w₁ q₁ lam₁ a b u u')
    (hv : IsWeightedSLSolOn w₂ q₂ lam₂ a b v v')
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    (u d * v' d - u' d * v d) - (u c * v' c - u' c * v c) =
      ∫ x in c..d, ((q₂ x - lam₂ * w₂ x) - (q₁ x - lam₁ * w₁ x)) * u x * v x := by
  have hgl := green_lagrange_wronskian hu.to_caratheodory hv.to_caratheodory hc hd hcd
  simpa only [sub_zero] using hgl

/-- **Separated boundary conditions** on `[a, b]` with angle parameters `γ, δ : ℝ`:
`y a * cos γ + y' a * sin γ = 0` and `y b * cos δ + y' b * sin δ = 0`. -/
@[expose] def HasSeparatedBC (y y' : ℝ → ℝ) (a b γ δ : ℝ) : Prop :=
  y a * Real.cos γ + y' a * Real.sin γ = 0 ∧ y b * Real.cos δ + y' b * Real.sin δ = 0

/-- Definitional unfolding of `ODE.HasSeparatedBC`. -/
theorem hasSeparatedBC_def (y y' : ℝ → ℝ) (a b γ δ : ℝ) :
    HasSeparatedBC y y' a b γ δ =
      (y a * Real.cos γ + y' a * Real.sin γ = 0 ∧ y b * Real.cos δ + y' b * Real.sin δ = 0) :=
  rfl

/-- Characterization of `ODE.HasSeparatedBC`. -/
@[simp, grind =]
theorem hasSeparatedBC_iff (y y' : ℝ → ℝ) (a b γ δ : ℝ) :
    HasSeparatedBC y y' a b γ δ ↔
      y a * Real.cos γ + y' a * Real.sin γ = 0 ∧ y b * Real.cos δ + y' b * Real.sin δ = 0 :=
  Iff.rfl

/-- Scaling preserves separated boundary conditions. -/
theorem HasSeparatedBC.const_mul {y y' : ℝ → ℝ} {a b γ δ : ℝ}
    (h : HasSeparatedBC y y' a b γ δ) (c : ℝ) :
    HasSeparatedBC (fun x ↦ c * y x) (fun x ↦ c * y' x) a b γ δ :=
  ⟨by linear_combination c * h.1, by linear_combination c * h.2⟩

/-- Any two pairs satisfying `ODE.HasSeparatedBC` with the same `(γ, δ)` have zero Wronskian
at both `a` and `b`, hence zero Wronskian difference on `[a, b]`. -/
theorem hasSeparatedBC_wronskian_sub_eq_zero {u u' v v' : ℝ → ℝ} {a b γ δ : ℝ}
    (hu : HasSeparatedBC u u' a b γ δ) (hv : HasSeparatedBC v v' a b γ δ) :
    (u b * v' b - u' b * v b) - (u a * v' a - u' a * v a) = 0 := by
  have hdet (x₀ y₀ x₁ y₁ θ : ℝ)
      (h₀ : x₀ * Real.cos θ + y₀ * Real.sin θ = 0)
      (h₁ : x₁ * Real.cos θ + y₁ * Real.sin θ = 0) :
      x₀ * y₁ - y₀ * x₁ = 0 := by
    have hs := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ * (x₀ * y₁ - y₀ * x₁) = 0 := by
      linear_combination y₁ * h₀ - y₀ * h₁
    have hsin : Real.sin θ * (x₀ * y₁ - y₀ * x₁) = 0 := by
      linear_combination x₀ * h₁ - x₁ * h₀
    nlinarith [sq_nonneg (x₀ * y₁ - y₀ * x₁),
      show Real.sin θ ^ 2 * (x₀ * y₁ - y₀ * x₁) = 0 by linear_combination Real.sin θ * hsin,
      show Real.cos θ ^ 2 * (x₀ * y₁ - y₀ * x₁) = 0 by linear_combination Real.cos θ * hcos]
  rw [hdet (u b) (u' b) (v b) (v' b) δ hu.2 hv.2,
    hdet (u a) (u' a) (v a) (v' a) γ hu.1 hv.1, sub_zero]

end WeightedSLDefs

/-! ### 2. Weighted IVP Solutions and Separated-Boundary Shooting Solutions -/

section WeightedIVP

/-- Initial-value solution of `-(y')' + q y = lam w y` on `[a, b]` with `y(a) = y₀, y'(a) = v₀`. -/
@[expose] noncomputable def weightedSLIVPSol (w q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) : ℝ → ℝ :=
  slIVPSol (fun t ↦ q t - lam * w t) 0 a b y₀ v₀

/-- Derivative component of `ODE.weightedSLIVPSol`. -/
@[expose] noncomputable def weightedSLIVPSolDeriv (w q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) : ℝ → ℝ :=
  slIVPSolDeriv (fun t ↦ q t - lam * w t) 0 a b y₀ v₀

/-- Definitional unfolding of `ODE.weightedSLIVPSol`. -/
theorem weightedSLIVPSol_def (w q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) :
    weightedSLIVPSol w q lam a b y₀ v₀ = slIVPSol (fun t ↦ q t - lam * w t) 0 a b y₀ v₀ := rfl

/-- Definitional unfolding of `ODE.weightedSLIVPSolDeriv`. -/
theorem weightedSLIVPSolDeriv_def (w q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) :
    weightedSLIVPSolDeriv w q lam a b y₀ v₀ =
      slIVPSolDeriv (fun t ↦ q t - lam * w t) 0 a b y₀ v₀ := rfl

@[simp]
theorem weightedSLIVPSol_initial (w q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) :
    weightedSLIVPSol w q lam a b y₀ v₀ a = y₀ :=
  slIVPSol_initial _ 0 a b y₀ v₀

@[simp]
theorem weightedSLIVPSolDeriv_initial (w q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) :
    weightedSLIVPSolDeriv w q lam a b y₀ v₀ a = v₀ :=
  slIVPSolDeriv_initial _ 0 a b y₀ v₀

/-- `ODE.weightedSLIVPSol` solves `ODE.IsWeightedSLSolOn` on `[a, b]`. -/
theorem isWeightedSLSolOn_weightedSLIVPSol {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam y₀ v₀ : ℝ) :
    IsWeightedSLSolOn w q lam a b
      (weightedSLIVPSol w q lam a b y₀ v₀) (weightedSLIVPSolDeriv w q lam a b y₀ v₀) := by
  have hq_eff : IntegrableOn (fun t ↦ q t - lam * w t) (Icc a b) := hq.sub (hw.const_mul lam)
  have hcar := isCaratheodorySLSolOn_slIVPSol hab hq_eff 0 y₀ v₀
  refine ⟨hab, hw, hq, hcar.continuousOn_left, hcar.continuousOn_right,
    fun x hx ↦ by
      simpa only [weightedSLIVPSol_def, weightedSLIVPSolDeriv_def] using hcar.2.2.2.2.1 x hx,
    fun x hx ↦ by
      simpa only [sub_zero, weightedSLIVPSol_def, weightedSLIVPSolDeriv_def] using
        hcar.2.2.2.2.2 x hx⟩

/-- Canonical left-boundary shooting solution `φ(x)` of `-(y')' + q y = lam w y` on `[a, b]`
satisfying `φ(a) = sin γ` and `φ'(a) = -cos γ` (hence `φ(a) cos γ + φ'(a) sin γ = 0`). -/
@[expose] noncomputable def weightedSLBoundarySol (w q : ℝ → ℝ) (lam γ a b : ℝ) : ℝ → ℝ :=
  weightedSLIVPSol w q lam a b (Real.sin γ) (-Real.cos γ)

/-- Derivative component of `ODE.weightedSLBoundarySol`. -/
@[expose] noncomputable def weightedSLBoundarySolDeriv (w q : ℝ → ℝ) (lam γ a b : ℝ) : ℝ → ℝ :=
  weightedSLIVPSolDeriv w q lam a b (Real.sin γ) (-Real.cos γ)

/-- Definitional unfolding of `ODE.weightedSLBoundarySol`. -/
theorem weightedSLBoundarySol_def (w q : ℝ → ℝ) (lam γ a b : ℝ) :
    weightedSLBoundarySol w q lam γ a b =
      weightedSLIVPSol w q lam a b (Real.sin γ) (-Real.cos γ) := rfl

/-- Definitional unfolding of `ODE.weightedSLBoundarySolDeriv`. -/
theorem weightedSLBoundarySolDeriv_def (w q : ℝ → ℝ) (lam γ a b : ℝ) :
    weightedSLBoundarySolDeriv w q lam γ a b =
      weightedSLIVPSolDeriv w q lam a b (Real.sin γ) (-Real.cos γ) := rfl

@[simp]
theorem weightedSLBoundarySol_initial (w q : ℝ → ℝ) (lam γ a b : ℝ) :
    weightedSLBoundarySol w q lam γ a b a = Real.sin γ :=
  weightedSLIVPSol_initial w q lam a b (Real.sin γ) (-Real.cos γ)

@[simp]
theorem weightedSLBoundarySolDeriv_initial (w q : ℝ → ℝ) (lam γ a b : ℝ) :
    weightedSLBoundarySolDeriv w q lam γ a b a = -Real.cos γ :=
  weightedSLIVPSolDeriv_initial w q lam a b (Real.sin γ) (-Real.cos γ)

/-- Left boundary condition holds automatically for `ODE.weightedSLBoundarySol`. -/
theorem weightedSLBoundarySol_left_bc (w q : ℝ → ℝ) (lam γ a b : ℝ) :
    weightedSLBoundarySol w q lam γ a b a * Real.cos γ +
      weightedSLBoundarySolDeriv w q lam γ a b a * Real.sin γ = 0 := by
  simp only [weightedSLBoundarySol_initial, weightedSLBoundarySolDeriv_initial]
  ring

/-- `ODE.weightedSLBoundarySol` is a weighted Carathéodory Sturm–Liouville solution. -/
theorem isWeightedSLSolOn_weightedSLBoundarySol {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam γ : ℝ) :
    IsWeightedSLSolOn w q lam a b
      (weightedSLBoundarySol w q lam γ a b) (weightedSLBoundarySolDeriv w q lam γ a b) :=
  isWeightedSLSolOn_weightedSLIVPSol hab hw hq lam (Real.sin γ) (-Real.cos γ)

/-- Any weighted Sturm–Liouville solution satisfying the left boundary condition at `a` with angle
`γ` is a scalar multiple of `ODE.weightedSLBoundarySol` on `Icc a b`. -/
theorem eq_const_mul_weightedSLBoundarySol {w q y y' : ℝ → ℝ} {lam γ a b : ℝ}
    (hsol : IsWeightedSLSolOn w q lam a b y y')
    (hleft : y a * Real.cos γ + y' a * Real.sin γ = 0) :
    ∃ c : ℝ,
      EqOn y (fun x ↦ c * weightedSLBoundarySol w q lam γ a b x) (Icc a b) ∧
      EqOn y' (fun x ↦ c * weightedSLBoundarySolDeriv w q lam γ a b x) (Icc a b) := by
  let c : ℝ := y a * Real.sin γ - y' a * Real.cos γ
  refine ⟨c, eqOn_of_isWeightedSLSolOn hsol
    ((isWeightedSLSolOn_weightedSLBoundarySol hsol.le hsol.integrableOn_weight
      hsol.integrableOn_potential lam γ).const_mul c)
    (left_mem_Icc.mpr hsol.le) ?_ ?_⟩
  · simp only [weightedSLBoundarySol_initial]
    linear_combination Real.cos γ * hleft + y a * (Real.sin_sq_add_cos_sq γ).symm
  · simp only [weightedSLBoundarySolDeriv_initial]
    linear_combination Real.sin γ * hleft + y' a * (Real.sin_sq_add_cos_sq γ).symm

end WeightedIVP

/-! ### 3. Weighted Prüfer Polar Coordinates and Nodal Crossings -/

section WeightedPrufer

private noncomputable def weightedSLPruferField (w q : ℝ → ℝ) (lam t θ : ℝ) : ℝ :=
  Real.cos θ ^ 2 + (lam * w t - q t) * Real.sin θ ^ 2

private lemma isCaratheodoryLipschitzOn_weightedSLPruferField {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam : ℝ) :
    IsCaratheodoryLipschitzOn (weightedSLPruferField w q lam) a b
      (fun t ↦ 1 + |lam * w t - q t|) := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hsub : IntegrableOn (fun t ↦ lam * w t - q t) (Icc a b) := (hw.const_mul lam).sub hq
  refine ⟨hab, h1.add hsub.norm, Eventually.of_forall fun t ↦ by positivity,
    fun θ ↦ aestronglyMeasurable_const.add (hsub.aestronglyMeasurable.mul_const _), by
      simpa only [weightedSLPruferField, Real.cos_zero, one_pow, Real.sin_zero,
        zero_pow two_ne_zero, mul_zero, add_zero] using h1,
    Eventually.of_forall fun t θ₁ θ₂ ↦ ?_⟩
  simp only [weightedSLPruferField, Real.norm_eq_abs]
  have hcos_diff : Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2 = -(Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2) := by
    linarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
  have hsin_le := abs_sin_sq_sub_sin_sq_le_sep θ₁ θ₂
  calc |(Real.cos θ₁ ^ 2 + (lam * w t - q t) * Real.sin θ₁ ^ 2) -
        (Real.cos θ₂ ^ 2 + (lam * w t - q t) * Real.sin θ₂ ^ 2)|
      = |(Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2) +
          (lam * w t - q t) * (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2)| := by ring_nf
    _ ≤ |Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2| +
          |(lam * w t - q t) * (Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2)| := abs_add_le _ _
    _ = |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| +
          |lam * w t - q t| * |Real.sin θ₁ ^ 2 - Real.sin θ₂ ^ 2| := by
        rw [hcos_diff, abs_neg, abs_mul]
    _ ≤ |θ₁ - θ₂| + |lam * w t - q t| * |θ₁ - θ₂| :=
        add_le_add hsin_le (mul_le_mul_of_nonneg_left hsin_le (abs_nonneg _))
    _ = (1 + |lam * w t - q t|) * |θ₁ - θ₂| := by ring

/-- Weighted Carathéodory Prüfer phase `θ` on `[a, b]` solving
`θ'(t) = cos(θ t)^2 + (lam * w t - q t) * sin(θ t)^2` a.e. with initial phase `θ(a) = θ₀`
(defaulting to `fun _ ↦ θ₀` when `¬ (a ≤ b ∧ IntegrableOn w (Icc a b) ∧ IntegrableOn q (Icc a b))`).
-/
noncomputable def weightedSLPruferPhase (w q : ℝ → ℝ) (lam θ₀ a b : ℝ) : ℝ → ℝ := by
  classical
  exact if h : a ≤ b ∧ IntegrableOn w (Icc a b) ∧ IntegrableOn q (Icc a b) then
    (isCaratheodoryLipschitzOn_weightedSLPruferField h.1 h.2.1 h.2.2 lam).forwardSol θ₀
  else fun _ ↦ θ₀

private lemma weightedSLPruferPhase_eq_forwardSol {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam θ₀ : ℝ) :
    weightedSLPruferPhase w q lam θ₀ a b =
      (isCaratheodoryLipschitzOn_weightedSLPruferField hab hw hq lam).forwardSol θ₀ := by
  classical
  simp only [weightedSLPruferPhase]; split_ifs with h <;> [rfl; exact absurd ⟨hab, hw, hq⟩ h]

@[simp, grind =]
theorem weightedSLPruferPhase_initial (w q : ℝ → ℝ) (lam θ₀ a b : ℝ) :
    weightedSLPruferPhase w q lam θ₀ a b a = θ₀ := by
  classical
  simp only [weightedSLPruferPhase]; split_ifs with h
  · exact (isCaratheodoryLipschitzOn_weightedSLPruferField h.1 h.2.1 h.2.2 lam).forwardSol_initial
      θ₀
  · rfl

/-- Continuity of `ODE.weightedSLPruferPhase` on `Icc a b`. -/
theorem continuousOn_weightedSLPruferPhase {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam θ₀ : ℝ) :
    ContinuousOn (weightedSLPruferPhase w q lam θ₀ a b) (Icc a b) := by
  rw [weightedSLPruferPhase_eq_forwardSol hab hw hq lam θ₀]
  exact (isCaratheodoryLipschitzOn_weightedSLPruferField hab hw hq lam).continuousOn_forwardSol θ₀

/-- Volterra integral equation satisfied by `ODE.weightedSLPruferPhase` on `Icc a b`. -/
theorem weightedSLPruferPhase_eq_intervalIntegral {w q : ℝ → ℝ} {lam θ₀ a b x : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx : x ∈ Icc a b) :
    weightedSLPruferPhase w q lam θ₀ a b x =
      θ₀ + ∫ t in a..x, (Real.cos (weightedSLPruferPhase w q lam θ₀ a b t) ^ 2 +
        (lam * w t - q t) * Real.sin (weightedSLPruferPhase w q lam θ₀ a b t) ^ 2) := by
  let hf := isCaratheodoryLipschitzOn_weightedSLPruferField hab hw hq lam
  have hdef : weightedSLPruferPhase w q lam θ₀ a b = hf.forwardSol θ₀ :=
    weightedSLPruferPhase_eq_forwardSol hab hw hq lam θ₀
  simpa only [hdef, weightedSLPruferField] using hf.forwardSol_eq_add_intervalIntegral θ₀ x hx

/-- Uniqueness of `ODE.weightedSLPruferPhase` via its Volterra integral equation on `Icc a b`. -/
theorem eqOn_weightedSLPruferPhase_of_eq_intervalIntegral {w q ψ : ℝ → ℝ} {lam θ₀ a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hψ : ContinuousOn ψ (Icc a b))
    (heq : ∀ x ∈ Icc a b, ψ x =
      θ₀ + ∫ t in a..x, (Real.cos (ψ t) ^ 2 + (lam * w t - q t) * Real.sin (ψ t) ^ 2)) :
    EqOn ψ (weightedSLPruferPhase w q lam θ₀ a b) (Icc a b) := by
  rw [weightedSLPruferPhase_eq_forwardSol hab hw hq lam θ₀]
  exact (isCaratheodoryLipschitzOn_weightedSLPruferField hab hw hq lam
    ).eqOn_forwardSol_of_eq_add_intervalIntegral hψ fun x hx ↦ by
      simpa only [weightedSLPruferField] using heq x hx

/-- Absolute continuity of `ODE.weightedSLPruferPhase` on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_weightedSLPruferPhase {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam θ₀ : ℝ) :
    AbsolutelyContinuousOnInterval (weightedSLPruferPhase w q lam θ₀ a b) a b := by
  rw [weightedSLPruferPhase_eq_forwardSol hab hw hq lam θ₀]
  exact (isCaratheodoryLipschitzOn_weightedSLPruferField hab hw hq lam
    ).absolutelyContinuousOnInterval_forwardSol θ₀

/-- Almost-everywhere Prüfer phase ODE satisfied by `ODE.weightedSLPruferPhase` on `[a, b]`. -/
theorem ae_hasDerivAt_weightedSLPruferPhase {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam θ₀ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (weightedSLPruferPhase w q lam θ₀ a b)
        (Real.cos (weightedSLPruferPhase w q lam θ₀ a b t) ^ 2 +
          (lam * w t - q t) * Real.sin (weightedSLPruferPhase w q lam θ₀ a b t) ^ 2) t := by
  rw [weightedSLPruferPhase_eq_forwardSol hab hw hq lam θ₀]
  exact (isCaratheodoryLipschitzOn_weightedSLPruferField hab hw hq lam).ae_hasDerivAt_forwardSol θ₀

/-- Quantitative Grönwall bound for `ODE.weightedSLPruferPhase` under changes in `(w, q, lam)`. -/
theorem abs_weightedSLPruferPhase_sub_le {w₁ q₁ w₂ q₂ : ℝ → ℝ} {lam₁ lam₂ θ₀ a b x : ℝ}
    (hw₁ : IntegrableOn w₁ (Icc a b)) (hq₁ : IntegrableOn q₁ (Icc a b))
    (hw₂ : IntegrableOn w₂ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hx : x ∈ Icc a b) :
    |weightedSLPruferPhase w₁ q₁ lam₁ θ₀ a b x - weightedSLPruferPhase w₂ q₂ lam₂ θ₀ a b x| ≤
      (∫ t in Icc a b, |(lam₁ * w₁ t - q₁ t) - (lam₂ * w₂ t - q₂ t)|) *
        Real.exp (∫ t in Icc a b, (1 + |lam₁ * w₁ t - q₁ t|)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  let hf₁ := isCaratheodoryLipschitzOn_weightedSLPruferField hab hw₁ hq₁ lam₁
  let hf₂ := isCaratheodoryLipschitzOn_weightedSLPruferField hab hw₂ hq₂ lam₂
  let θ₁ := weightedSLPruferPhase w₁ q₁ lam₁ θ₀ a b
  let θ₂ := weightedSLPruferPhase w₂ q₂ lam₂ θ₀ a b
  have hθ₁_cont := continuousOn_weightedSLPruferPhase hab hw₁ hq₁ lam₁ θ₀
  have hθ₂_cont := continuousOn_weightedSLPruferPhase hab hw₂ hq₂ lam₂ θ₀
  have hgr := norm_sub_le_of_eq_add_intervalIntegral hf₁ hθ₁_cont hθ₂_cont
    (hf₂.integrableOn_comp hθ₂_cont)
    (fun t ht ↦ by
      simpa only [weightedSLPruferPhase_initial, weightedSLPruferField] using
        weightedSLPruferPhase_eq_intervalIntegral hab hw₁ hq₁ ht)
    (fun t ht ↦ by
      simpa only [weightedSLPruferPhase_initial, weightedSLPruferField] using
        weightedSLPruferPhase_eq_intervalIntegral hab hw₂ hq₂ ht)
    x hx
  simp only [weightedSLPruferPhase_initial, sub_self, norm_zero, zero_add,
    Real.norm_eq_abs] at hgr
  have hdiff_dom : IntegrableOn
      (fun t ↦ |weightedSLPruferField w₁ q₁ lam₁ t (θ₂ t) -
        weightedSLPruferField w₂ q₂ lam₂ t (θ₂ t)|) (Icc a b) :=
    ((hf₁.integrableOn_comp hθ₂_cont).sub (hf₂.integrableOn_comp hθ₂_cont)).norm.congr
      (Eventually.of_forall fun t ↦ Real.norm_eq_abs _)
  have hdiff_iv : IntervalIntegrable
      (fun t ↦ |weightedSLPruferField w₁ q₁ lam₁ t (θ₂ t) -
        weightedSLPruferField w₂ q₂ lam₂ t (θ₂ t)|) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hdiff_dom.mono_set (Icc_subset_Icc_right hx.2))
  have hrhs_int : IntegrableOn
      (fun t ↦ |(lam₁ * w₁ t - q₁ t) - (lam₂ * w₂ t - q₂ t)|) (Icc a b) :=
    ((hw₁.const_mul lam₁).sub hq₁ |>.sub ((hw₂.const_mul lam₂).sub hq₂)).norm.congr
      (Eventually.of_forall fun t ↦ Real.norm_eq_abs _)
  have hrhs_iv : IntervalIntegrable
      (fun t ↦ |(lam₁ * w₁ t - q₁ t) - (lam₂ * w₂ t - q₂ t)|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hrhs_int
  have hpt : ∀ t, |weightedSLPruferField w₁ q₁ lam₁ t (θ₂ t) -
      weightedSLPruferField w₂ q₂ lam₂ t (θ₂ t)| ≤
      |(lam₁ * w₁ t - q₁ t) - (lam₂ * w₂ t - q₂ t)| := fun t ↦ by
    have hre : weightedSLPruferField w₁ q₁ lam₁ t (θ₂ t) -
        weightedSLPruferField w₂ q₂ lam₂ t (θ₂ t) =
        ((lam₁ * w₁ t - q₁ t) - (lam₂ * w₂ t - q₂ t)) * Real.sin (θ₂ t) ^ 2 := by
      dsimp only [weightedSLPruferField]; ring
    rw [hre, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (θ₂ t)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.sin_sq_le_one _)
  have hint_le : (∫ t in a..x, |weightedSLPruferField w₁ q₁ lam₁ t (θ₂ t) -
      weightedSLPruferField w₂ q₂ lam₂ t (θ₂ t)|) ≤
      ∫ t in Icc a b, |(lam₁ * w₁ t - q₁ t) - (lam₂ * w₂ t - q₂ t)| := by
    have h1 := intervalIntegral.integral_mono_on hx.1 hdiff_iv
      (hrhs_iv.mono_set (uIcc_of_le hx.1 ▸ uIcc_of_le hab ▸ Icc_subset_Icc_right hx.2))
      fun t _ ↦ hpt t
    have h2 := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hrhs_iv
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at h2
    exact h1.trans h2
  have hint_k : (∫ t in a..x, (1 + |lam₁ * w₁ t - q₁ t|)) ≤
      ∫ t in Icc a b, (1 + |lam₁ * w₁ t - q₁ t|) := by
    have hk_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf₁.integrableOn_bound
    exact (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ ↦ by positivity) hk_iv).trans_eq
      (by rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc])
  have hnn : 0 ≤ ∫ t in a..x, |weightedSLPruferField w₁ q₁ lam₁ t (θ₂ t) -
      weightedSLPruferField w₂ q₂ lam₂ t (θ₂ t)| :=
    intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
  exact hgr.trans (mul_le_mul hint_le (Real.exp_le_exp.mpr hint_k) (Real.exp_nonneg _)
    (hnn.trans hint_le))

/-- Almost-everywhere congruence of `ODE.weightedSLPruferPhase` in `(w, q)`. -/
theorem eqOn_weightedSLPruferPhase_of_ae_eq {w₁ q₁ w₂ q₂ : ℝ → ℝ} {lam θ₀ a b : ℝ}
    (hw₁ : IntegrableOn w₁ (Icc a b)) (hq₁ : IntegrableOn q₁ (Icc a b))
    (hw : w₁ =ᵐ[volume.restrict (Icc a b)] w₂) (hq : q₁ =ᵐ[volume.restrict (Icc a b)] q₂) :
    EqOn (weightedSLPruferPhase w₁ q₁ lam θ₀ a b)
      (weightedSLPruferPhase w₂ q₂ lam θ₀ a b) (Icc a b) := by
  have hw₂ : IntegrableOn w₂ (Icc a b) := hw₁.congr hw
  have hq₂ : IntegrableOn q₂ (Icc a b) := hq₁.congr hq
  have hz_ae : (fun t ↦ |(lam * w₁ t - q₁ t) - (lam * w₂ t - q₂ t)|) =ᵐ[volume.restrict (Icc a b)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hw, hq] with t hwt hqt
    simp [hwt, hqt]
  have hz : ∫ t in Icc a b, |(lam * w₁ t - q₁ t) - (lam * w₂ t - q₂ t)| = 0 := by
    rw [integral_congr_ae hz_ae, integral_zero]
  intro x hx
  have hb := abs_weightedSLPruferPhase_sub_le (lam₁ := lam) (lam₂ := lam) (θ₀ := θ₀)
    hw₁ hq₁ hw₂ hq₂ hx
  rw [hz, zero_mul] at hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

/-- Weighted Carathéodory Prüfer amplitude `r` on `[a, b]` associated with
`ODE.weightedSLPruferPhase`. -/
@[expose] noncomputable def weightedSLPruferAmp (w q : ℝ → ℝ) (lam θ₀ a b x : ℝ) : ℝ :=
  Real.exp (∫ t in a..x,
    (1 - (lam * w t - q t)) * Real.sin (weightedSLPruferPhase w q lam θ₀ a b t) *
      Real.cos (weightedSLPruferPhase w q lam θ₀ a b t))

/-- Function-level unfolding of `ODE.weightedSLPruferAmp`. -/
theorem weightedSLPruferAmp_def (w q : ℝ → ℝ) (lam θ₀ a b : ℝ) :
    weightedSLPruferAmp w q lam θ₀ a b = fun x ↦ Real.exp (∫ t in a..x,
      (1 - (lam * w t - q t)) * Real.sin (weightedSLPruferPhase w q lam θ₀ a b t) *
        Real.cos (weightedSLPruferPhase w q lam θ₀ a b t)) := rfl

/-- Pointwise evaluation formula for `ODE.weightedSLPruferAmp`. -/
theorem weightedSLPruferAmp_apply (w q : ℝ → ℝ) (lam θ₀ a b x : ℝ) :
    weightedSLPruferAmp w q lam θ₀ a b x = Real.exp (∫ t in a..x,
      (1 - (lam * w t - q t)) * Real.sin (weightedSLPruferPhase w q lam θ₀ a b t) *
        Real.cos (weightedSLPruferPhase w q lam θ₀ a b t)) := rfl

@[simp, grind =]
theorem weightedSLPruferAmp_initial (w q : ℝ → ℝ) (lam θ₀ a b : ℝ) :
    weightedSLPruferAmp w q lam θ₀ a b a = 1 := by
  simp [weightedSLPruferAmp_apply]

/-- Strict positivity `0 < weightedSLPruferAmp w q lam θ₀ a b x`. -/
theorem weightedSLPruferAmp_pos (w q : ℝ → ℝ) (lam θ₀ a b x : ℝ) :
    0 < weightedSLPruferAmp w q lam θ₀ a b x :=
  Real.exp_pos _

/-- Nonvanishing `weightedSLPruferAmp w q lam θ₀ a b x ≠ 0`. -/
theorem weightedSLPruferAmp_ne_zero (w q : ℝ → ℝ) (lam θ₀ a b x : ℝ) :
    weightedSLPruferAmp w q lam θ₀ a b x ≠ 0 :=
  (weightedSLPruferAmp_pos w q lam θ₀ a b x).ne'

private lemma isWeightedSLSolOn_pruferPolar {w q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (lam θ₀ : ℝ) :
    IsWeightedSLSolOn w q lam a b
      (fun x ↦ weightedSLPruferAmp w q lam θ₀ a b x *
        Real.sin (weightedSLPruferPhase w q lam θ₀ a b x))
      (fun x ↦ weightedSLPruferAmp w q lam θ₀ a b x *
        Real.cos (weightedSLPruferPhase w q lam θ₀ a b x)) := by
  let θ := weightedSLPruferPhase w q lam θ₀ a b
  let r := weightedSLPruferAmp w q lam θ₀ a b
  let g : ℝ → ℝ := fun t ↦ (1 - (lam * w t - q t)) * (Real.sin (θ t) * Real.cos (θ t))
  have hθ_ac := absolutelyContinuousOnInterval_weightedSLPruferPhase hab hw hq lam θ₀
  have hθ_cont := continuousOn_weightedSLPruferPhase hab hw hq lam θ₀
  have hcoeff_int : IntegrableOn (fun t ↦ 1 - (lam * w t - q t)) (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub ((hw.const_mul lam).sub hq)
  have hg_int : IntegrableOn g (Icc a b) :=
    integrableOn_mul_continuousOn_Icc_sep hcoeff_int
      ((Real.continuous_sin.comp_continuousOn hθ_cont).mul
        (Real.continuous_cos.comp_continuousOn hθ_cont))
  have hg_iv : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_int
  let K : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t
  have hr_eq : r = fun x ↦ Real.exp (K x) := by
    ext x; simp only [r, weightedSLPruferAmp_apply, K, g]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [θ]; ring
  have hr_ac : AbsolutelyContinuousOnInterval r a b := by
    rw [hr_eq]
    exact (hg_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  let u : ℝ → ℝ := fun x ↦ r x * Real.sin (θ x)
  let v : ℝ → ℝ := fun x ↦ r x * Real.cos (θ x)
  have hu_ac : AbsolutelyContinuousOnInterval u a b :=
    hr_ac.mul (hθ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_sin.contDiffAt)
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    hr_ac.mul (hθ_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_cos.contDiffAt)
  have hu_cont : ContinuousOn u (Icc a b) := uIcc_of_le hab ▸ hu_ac.continuousOn
  have hv_cont : ContinuousOn v (Icc a b) := uIcc_of_le hab ▸ hv_ac.continuousOn
  have hae_θ :=
    (ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_weightedSLPruferPhase hab hw hq lam θ₀)
  have hae_K := hg_iv.ae_hasDerivAt_integral
  have hae_uv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt u (v t) t ∧ HasDerivAt v ((q t - lam * w t) * u t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_θ, hae_K] with t hθt hKt ht
    have hdθ : HasDerivAt θ
        (Real.cos (θ t) ^ 2 + (lam * w t - q t) * Real.sin (θ t) ^ 2) t := hθt ht
    have hdK := hKt (uIcc_of_le hab ▸ ht) a left_mem_uIcc
    have hdr : HasDerivAt r (Real.exp (K t) * g t) t := by rw [hr_eq]; exact hdK.exp
    have hrt : Real.exp (K t) = r t := congrFun hr_eq.symm t
    have htrig : Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ t)
    refine ⟨(hdr.mul hdθ.sin).congr_deriv ?_, (hdr.mul hdθ.cos).congr_deriv ?_⟩
    · dsimp only [v, g, Function.comp_apply]
      rw [hrt]; linear_combination r t * Real.cos (θ t) * htrig
    · dsimp only [u, g, Function.comp_apply]
      rw [hrt]; linear_combination (q t - lam * w t) * r t * Real.sin (θ t) * htrig
  refine ⟨hab, hw, hq, hu_cont, hv_cont,
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hv_cont.integrableOn_Icc).mp ⟨hu_ac, hae_uv.mono fun _ h ↦ h.1⟩,
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      (integrableOn_mul_continuousOn_Icc_sep (hq.sub (hw.const_mul lam)) hu_cont)).mp
      ⟨hv_ac, hae_uv.mono fun _ h ↦ h.2⟩⟩

/-- Polar identity for `ODE.weightedSLIVPSol` with initial conditions `(sin θ₀, cos θ₀)`. -/
theorem weightedSLIVPSol_sin_cos_eq_mul_sin {w q : ℝ → ℝ} {lam θ₀ a b x : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx : x ∈ Icc a b) :
    weightedSLIVPSol w q lam a b (Real.sin θ₀) (Real.cos θ₀) x =
      weightedSLPruferAmp w q lam θ₀ a b x * Real.sin (weightedSLPruferPhase w q lam θ₀ a b x) :=
  (eqOn_of_isWeightedSLSolOn
    (isWeightedSLSolOn_weightedSLIVPSol hab hw hq lam (Real.sin θ₀) (Real.cos θ₀))
    (isWeightedSLSolOn_pruferPolar hab hw hq lam θ₀)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).1 hx

/-- Polar identity for `ODE.weightedSLIVPSolDeriv` with initial conditions `(sin θ₀, cos θ₀)`. -/
theorem weightedSLIVPSolDeriv_sin_cos_eq_mul_cos {w q : ℝ → ℝ} {lam θ₀ a b x : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx : x ∈ Icc a b) :
    weightedSLIVPSolDeriv w q lam a b (Real.sin θ₀) (Real.cos θ₀) x =
      weightedSLPruferAmp w q lam θ₀ a b x * Real.cos (weightedSLPruferPhase w q lam θ₀ a b x) :=
  (eqOn_of_isWeightedSLSolOn
    (isWeightedSLSolOn_weightedSLIVPSol hab hw hq lam (Real.sin θ₀) (Real.cos θ₀))
    (isWeightedSLSolOn_pruferPolar hab hw hq lam θ₀)
    (left_mem_Icc.mpr hab) (by simp) (by simp)).2 hx

/-- Polar identity for `ODE.weightedSLBoundarySol` with `θ₀ = π - γ`. -/
theorem weightedSLBoundarySol_eq_mul_sin {w q : ℝ → ℝ} {lam γ a b x : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx : x ∈ Icc a b) :
    weightedSLBoundarySol w q lam γ a b x =
      weightedSLPruferAmp w q lam (Real.pi - γ) a b x *
        Real.sin (weightedSLPruferPhase w q lam (Real.pi - γ) a b x) := by
  simpa only [weightedSLBoundarySol_def, Real.sin_pi_sub, Real.cos_pi_sub] using
    weightedSLIVPSol_sin_cos_eq_mul_sin (θ₀ := Real.pi - γ) hab hw hq hx

/-- Polar identity for `ODE.weightedSLBoundarySolDeriv` with `θ₀ = π - γ`. -/
theorem weightedSLBoundarySolDeriv_eq_mul_cos {w q : ℝ → ℝ} {lam γ a b x : ℝ}
    (hab : a ≤ b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx : x ∈ Icc a b) :
    weightedSLBoundarySolDeriv w q lam γ a b x =
      weightedSLPruferAmp w q lam (Real.pi - γ) a b x *
        Real.cos (weightedSLPruferPhase w q lam (Real.pi - γ) a b x) := by
  simpa only [weightedSLBoundarySolDeriv_def, Real.sin_pi_sub, Real.cos_pi_sub] using
    weightedSLIVPSolDeriv_sin_cos_eq_mul_cos (θ₀ := Real.pi - γ) hab hw hq hx

/-- **Pointwise zero transversality**: whenever `weightedSLPruferPhase w q lam θ₀ a b x₀ = k * π`
at `x₀ ∈ Icc a b`, `weightedSLPruferPhase` has directional derivative `1` within `Icc a b` at
`x₀`. -/
theorem hasDerivWithinAt_weightedSLPruferPhase_of_eq_int_mul_pi
    {w q : ℝ → ℝ} {lam θ₀ a b x₀ : ℝ} {k : ℤ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : weightedSLPruferPhase w q lam θ₀ a b x₀ = (k : ℝ) * Real.pi) :
    HasDerivWithinAt (weightedSLPruferPhase w q lam θ₀ a b) 1 (Icc a b) x₀ := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  let S := weightedSLIVPSol w q lam a b (Real.sin θ₀) (Real.cos θ₀)
  let S' := weightedSLIVPSolDeriv w q lam a b (Real.sin θ₀) (Real.cos θ₀)
  let θ := weightedSLPruferPhase w q lam θ₀ a b
  let r := weightedSLPruferAmp w q lam θ₀ a b
  have hS_sol := isWeightedSLSolOn_weightedSLIVPSol hab hw hq lam (Real.sin θ₀) (Real.cos θ₀)
  have hSx₀ : S x₀ = 0 := by
    rw [show S x₀ = weightedSLIVPSol w q lam a b (Real.sin θ₀) (Real.cos θ₀) x₀ from rfl,
      weightedSLIVPSol_sin_cos_eq_mul_sin hab hw hq hx₀, hθ₀, Real.sin_int_mul_pi, mul_zero]
  have hsign_ne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  have hS'x₀_ne : S' x₀ ≠ 0 := by
    rw [show S' x₀ = weightedSLIVPSolDeriv w q lam a b (Real.sin θ₀) (Real.cos θ₀) x₀ from rfl,
      weightedSLIVPSolDeriv_sin_cos_eq_mul_cos hab hw hq hx₀, hθ₀, Real.cos_int_mul_pi]
    exact mul_ne_zero (weightedSLPruferAmp_ne_zero w q lam θ₀ a b x₀) hsign_ne
  have hquot_deriv : HasDerivWithinAt (fun x ↦ S x / S' x) 1 (Icc a b) x₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiv := (hasDerivWithinAt_iff_tendsto_slope.mp (hS_sol.hasDerivWithinAt_left hx₀)).div
      (((hS_sol.continuousOn_right x₀ hx₀).mono sdiff_subset).tendsto) hS'x₀_ne
    rw [div_self hS'x₀_ne] at hdiv
    refine hdiv.congr fun x ↦ ?_
    simp only [Pi.div_apply, slope_def_field, div_div]
    change (S x - S x₀) / ((x - x₀) * S' x) = (S x / S' x - S x₀ / S' x₀) / (x - x₀)
    rw [hSx₀, sub_zero, zero_div, sub_zero, div_div, mul_comm (x - x₀) (S' x)]
  have hcomp : HasDerivWithinAt (fun x ↦ (k : ℝ) * Real.pi + Real.arctan (S x / S' x)) 1
      (Icc a b) x₀ := by
    have harctan : HasDerivAt Real.arctan 1 (S x₀ / S' x₀) := by
      simpa only [hSx₀, zero_div, zero_pow two_ne_zero, add_zero, div_one] using
        Real.hasDerivAt_arctan (S x₀ / S' x₀)
    exact ((harctan.comp_hasDerivWithinAt x₀ hquot_deriv).const_add
      ((k : ℝ) * Real.pi)).congr_deriv (mul_one 1)
  have hθ_cont : ContinuousWithinAt θ (Icc a b) x₀ :=
    continuousOn_weightedSLPruferPhase hab hw hq lam θ₀ x₀ hx₀
  have hnear : ∀ᶠ x in 𝓝[Icc a b] x₀,
      x ∈ Icc a b ∧ θ x - (k : ℝ) * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hmem_ioo : Ioo ((k : ℝ) * Real.pi - Real.pi / 2) ((k : ℝ) * Real.pi + Real.pi / 2) ∈
        𝓝 (θ x₀) := by
      change Ioo ((k : ℝ) * Real.pi - Real.pi / 2) ((k : ℝ) * Real.pi + Real.pi / 2) ∈
        𝓝 (weightedSLPruferPhase w q lam θ₀ a b x₀)
      rw [hθ₀]; exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [eventually_mem_nhdsWithin, hθ_cont.eventually hmem_ioo] with x hx hθx
    exact ⟨hx, ⟨by linarith [hθx.1], by linarith [hθx.2]⟩⟩
  refine hcomp.congr_of_eventuallyEq (hnear.mono fun x ⟨hx, hδ⟩ ↦ ?_) (by simp [S, hSx₀, hθ₀])
  set δ := θ x - (k : ℝ) * Real.pi
  have hθ_split : θ x = δ + (k : ℝ) * Real.pi := by dsimp [δ]; ring
  have hcos_ne : Real.cos δ ≠ 0 := (Real.cos_pos_of_mem_Ioo hδ).ne'
  have hr_ne : r x ≠ 0 := weightedSLPruferAmp_ne_zero w q lam θ₀ a b x
  have htan : S x / S' x = Real.tan δ := by
    change weightedSLIVPSol w q lam a b (Real.sin θ₀) (Real.cos θ₀) x /
      weightedSLIVPSolDeriv w q lam a b (Real.sin θ₀) (Real.cos θ₀) x = Real.tan δ
    rw [weightedSLIVPSol_sin_cos_eq_mul_sin hab hw hq hx,
      weightedSLIVPSolDeriv_sin_cos_eq_mul_cos hab hw hq hx]
    change (r x * Real.sin (θ x)) / (r x * Real.cos (θ x)) = Real.tan δ
    rw [hθ_split, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.tan_eq_sin_div_cos]
    field_simp [hr_ne, hsign_ne, hcos_ne]
  dsimp only; rw [htan, Real.arctan_tan hδ.1 hδ.2]; dsimp [δ]; ring

/-- **Strict upward crossing to the right of any `k * π` crossing (`k : ℤ`)**. -/
theorem weightedSLPruferPhase_gt_of_eq_int_mul_pi
    {w q : ℝ → ℝ} {lam θ₀ a b x₀ x : ℝ} {k : ℤ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : weightedSLPruferPhase w q lam θ₀ a b x₀ = (k : ℝ) * Real.pi)
    (hx : x ∈ Ioc x₀ b) :
    (k : ℝ) * Real.pi < weightedSLPruferPhase w q lam θ₀ a b x := by
  by_contra! hle
  have hab : a ≤ b := hx₀.1.trans (hx.1.le.trans hx.2)
  let θ := weightedSLPruferPhase w q lam θ₀ a b
  have hθ_cont := continuousOn_weightedSLPruferPhase hab hw hq lam θ₀
  have hd₀ := hasDerivWithinAt_weightedSLPruferPhase_of_eq_int_mul_pi hw hq hx₀ hθ₀
  have : (𝓝[Ioo x₀ x] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
    rw [closure_Ioo hx.1.ne]; exact left_mem_Icc.mpr hx.1.le
  have hslope₀ : Tendsto (slope θ x₀) (𝓝[Ioo x₀ x] x₀) (𝓝 1) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd₀).mono_left
      (nhdsWithin_mono x₀ fun s hs ↦ ⟨⟨hx₀.1.trans hs.1.le, hs.2.le.trans hx.2⟩, hs.1.ne'⟩)
  obtain ⟨x₂, hx₂_mem, hx₂_slope⟩ :=
    ((eventually_mem_nhdsWithin (a := x₀) (s := Ioo x₀ x)).and
      (hslope₀.eventually (Ioi_mem_nhds zero_lt_one))).exists
  have hθ_x₂ : (k : ℝ) * Real.pi < θ x₂ := by
    rw [slope_def_field, show θ x₀ = (k : ℝ) * Real.pi from hθ₀] at hx₂_slope
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hx₂_mem.1)).mp hx₂_slope)
  let S_bad : Set ℝ := Icc x₂ x ∩ θ ⁻¹' Iic ((k : ℝ) * Real.pi)
  have hsub₂ : Icc x₂ x ⊆ Icc a b := Icc_subset_Icc (hx₀.1.trans hx₂_mem.1.le) hx.2
  have hclosed : IsClosed S_bad :=
    (hθ_cont.mono hsub₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd_bad : BddBelow S_bad := ⟨x₂, fun s hs ↦ hs.1.1⟩
  let xs : ℝ := sInf S_bad
  have hxs_mem : xs ∈ S_bad := hclosed.csInf_mem ⟨x, ⟨hx₂_mem.2.le, le_rfl⟩, hle⟩ hbdd_bad
  have hx₂_lt_xs : x₂ < xs := hxs_mem.1.1.lt_of_ne fun heq ↦ by
    linarith [show θ x₂ ≤ (k : ℝ) * Real.pi from heq ▸ hxs_mem.2]
  have hxs_ab : xs ∈ Icc a b := hsub₂ hxs_mem.1
  have hgt_left : ∀ s ∈ Ioo x₂ xs, (k : ℝ) * Real.pi < θ s := fun s hs ↦ by
    by_contra! hs_le
    exact hs.2.not_ge (csInf_le hbdd_bad ⟨⟨hs.1.le, hs.2.le.trans hxs_mem.1.2⟩, hs_le⟩)
  have : (𝓝[Ioo x₂ xs] xs).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
    rw [closure_Ioo hx₂_lt_xs.ne]; exact right_mem_Icc.mpr hx₂_lt_xs.le
  have hsub_xs : Ioo x₂ xs ⊆ Icc a b := fun s hs ↦ hsub₂ ⟨hs.1.le, hs.2.le.trans hxs_mem.1.2⟩
  have hθ_xs : θ xs = (k : ℝ) * Real.pi := le_antisymm hxs_mem.2
    (ge_of_tendsto (((hθ_cont xs hxs_ab).mono hsub_xs).tendsto)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_left s hs).le))
  have hd_xs := hasDerivWithinAt_weightedSLPruferPhase_of_eq_int_mul_pi hw hq hxs_ab hθ_xs
  have hslope_xs : Tendsto (slope θ xs) (𝓝[Ioo x₂ xs] xs) (𝓝 1) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd_xs).mono_left
      (nhdsWithin_mono xs fun s hs ↦ ⟨hsub_xs hs, hs.2.ne⟩)
  have h1_le_0 : (1 : ℝ) ≤ 0 := le_of_tendsto hslope_xs
    (eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [slope_def_field, hθ_xs]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hgt_left s hs).le)
        (sub_nonpos.mpr hs.2.le))
  linarith

/-- **Strict separation to the left of any `k * π` crossing (`k : ℤ`)**. -/
theorem weightedSLPruferPhase_lt_of_eq_int_mul_pi
    {w q : ℝ → ℝ} {lam θ₀ a b x₀ x : ℝ} {k : ℤ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hx₀ : x₀ ∈ Icc a b)
    (hθ₀ : weightedSLPruferPhase w q lam θ₀ a b x₀ = (k : ℝ) * Real.pi)
    (hx : x ∈ Ico a x₀) :
    weightedSLPruferPhase w q lam θ₀ a b x < (k : ℝ) * Real.pi := by
  by_contra! hge
  rcases hge.eq_or_lt with heq | hlt
  · linarith [weightedSLPruferPhase_gt_of_eq_int_mul_pi hw hq
      ⟨hx.1, hx.2.le.trans hx₀.2⟩ heq.symm ⟨hx.2, hx₀.2⟩]
  · have hab : a ≤ b := hx₀.1.trans hx₀.2
    let θ := weightedSLPruferPhase w q lam θ₀ a b
    have hθ_cont := continuousOn_weightedSLPruferPhase hab hw hq lam θ₀
    have hd₀ := hasDerivWithinAt_weightedSLPruferPhase_of_eq_int_mul_pi hw hq hx₀ hθ₀
    have : (𝓝[Ioo x x₀] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
      rw [closure_Ioo hx.2.ne]; exact right_mem_Icc.mpr hx.2.le
    have hslope₀ : Tendsto (slope θ x₀) (𝓝[Ioo x x₀] x₀) (𝓝 1) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd₀).mono_left
        (nhdsWithin_mono x₀ fun s hs ↦ ⟨⟨hx.1.trans hs.1.le, hs.2.le.trans hx₀.2⟩, hs.2.ne⟩)
    obtain ⟨x₂, hx₂_mem, hx₂_slope⟩ :=
      ((eventually_mem_nhdsWithin (a := x₀) (s := Ioo x x₀)).and
        (hslope₀.eventually (Ioi_mem_nhds zero_lt_one))).exists
    have hθ_x₂ : θ x₂ < (k : ℝ) * Real.pi := by
      by_contra! hnn
      have hnonpos : slope θ x₀ x₂ ≤ 0 := by
        rw [slope_def_field, show θ x₀ = (k : ℝ) * Real.pi from hθ₀]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hnn) (sub_nonpos.mpr hx₂_mem.2.le)
      linarith [hx₂_slope]
    have hsub_iv : Icc x x₂ ⊆ Icc a b := Icc_subset_Icc hx.1 (hx₂_mem.2.le.trans hx₀.2)
    obtain ⟨c, hc_mem, hθc⟩ := intermediate_value_Icc' hx₂_mem.1.le (hθ_cont.mono hsub_iv)
      ⟨hθ_x₂.le, hlt.le⟩
    linarith [weightedSLPruferPhase_gt_of_eq_int_mul_pi hw hq (hsub_iv hc_mem) hθc
      ⟨hc_mem.2.trans_lt hx₂_mem.2, hx₀.2⟩]

/-- Strict positivity `0 < weightedSLPruferPhase w q lam θ₀ a b x` on `Ioc a b` whenever
`0 ≤ θ₀`. -/
theorem weightedSLPruferPhase_pos_of_mem_Ioc
    {w q : ℝ → ℝ} {lam θ₀ a b x : ℝ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hθ₀ : 0 ≤ θ₀) (hx : x ∈ Ioc a b) :
    0 < weightedSLPruferPhase w q lam θ₀ a b x := by
  have hab : a ≤ b := hx.1.le.trans hx.2
  rcases hθ₀.eq_or_lt with rfl | hpos
  · simpa using weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := 0) hw hq
      (left_mem_Icc.mpr hab) (by simp) hx
  · by_contra! hle
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1.le
      ((continuousOn_weightedSLPruferPhase hab hw hq lam θ₀).mono (Icc_subset_Icc_right hx.2))
      ⟨hle, by simpa using hpos.le⟩
    have hac : a < c := hc.1.lt_of_ne fun heq ↦ by
      linarith [show weightedSLPruferPhase w q lam θ₀ a b a = 0 from heq ▸ hc0,
        weightedSLPruferPhase_initial w q lam θ₀ a b]
    have hlt_a := weightedSLPruferPhase_lt_of_eq_int_mul_pi (k := 0) hw hq
      ⟨hc.1, hc.2.trans hx.2⟩ (by simpa using hc0) ⟨le_rfl, hac⟩
    rw [weightedSLPruferPhase_initial] at hlt_a
    simp only [Int.cast_zero, zero_mul] at hlt_a
    linarith

/-- Unique interior `k * π` crossing characterization when `θ₀ < k * π`. -/
theorem existsUnique_mem_Ioo_weightedSLPruferPhase_eq_int_mul_pi_iff
    {w q : ℝ → ℝ} {lam θ₀ a b : ℝ} {k : ℤ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hθ₀_lt : θ₀ < (k : ℝ) * Real.pi) :
    (∃! x ∈ Ioo a b, weightedSLPruferPhase w q lam θ₀ a b x = (k : ℝ) * Real.pi) ↔
      (k : ℝ) * Real.pi < weightedSLPruferPhase w q lam θ₀ a b b := by
  refine ⟨fun ⟨x₀, ⟨hx₀, hθ₀⟩, _⟩ ↦
    weightedSLPruferPhase_gt_of_eq_int_mul_pi hw hq (Ioo_subset_Icc_self hx₀) hθ₀ ⟨hx₀.2, le_rfl⟩,
    fun hlt_b ↦ ?_⟩
  obtain ⟨x₀, hx₀, hθ₀⟩ := intermediate_value_Ioo hab.le
    (continuousOn_weightedSLPruferPhase hab.le hw hq lam θ₀)
    ⟨by simpa only [weightedSLPruferPhase_initial] using hθ₀_lt, hlt_b⟩
  refine ⟨x₀, ⟨hx₀, hθ₀⟩, fun x₁ ⟨hx₁, hθ₁⟩ ↦ ?_⟩
  rcases lt_trichotomy x₁ x₀ with hlt | rfl | hgt
  · linarith [weightedSLPruferPhase_lt_of_eq_int_mul_pi hw hq (Ioo_subset_Icc_self hx₀) hθ₀
      ⟨hx₁.1.le, hlt⟩]
  · rfl
  · linarith [weightedSLPruferPhase_gt_of_eq_int_mul_pi hw hq (Ioo_subset_Icc_self hx₀) hθ₀
      ⟨hgt, hx₁.2.le⟩]

/-- Finiteness of the interior zero set of `ODE.weightedSLBoundarySol` when `0 ≤ θ₀ < π`. -/
theorem finite_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero
    {w q : ℝ → ℝ} {lam γ a b : ℝ}
    (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hγ : γ ∈ Ioc 0 Real.pi) :
    {x ∈ Ioo a b | weightedSLBoundarySol w q lam γ a b x = 0}.Finite := by
  rcases lt_or_ge a b with hab | hba
  · let θ := weightedSLPruferPhase w q lam (Real.pi - γ) a b
    have hθ_pos : ∀ x ∈ Ioo a b, 0 < θ x := fun x hx ↦
      weightedSLPruferPhase_pos_of_mem_Ioc hw hq (by linarith [hγ.2]) (Ioo_subset_Ioc_self hx)
    have hzero_iff : ∀ x ∈ Ioo a b, weightedSLBoundarySol w q lam γ a b x = 0 ↔
        ∃ k : ℕ, 1 ≤ k ∧ θ x = (k : ℝ) * Real.pi := fun x hx ↦ by
      rw [weightedSLBoundarySol_eq_mul_sin hab.le hw hq (Ioo_subset_Icc_self hx),
        mul_eq_zero_iff_left (weightedSLPruferAmp_ne_zero w q lam (Real.pi - γ) a b x),
        Real.sin_eq_zero_iff]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, by simpa using hk.symm⟩⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left (hm.symm ▸ hθ_pos x hx) Real.pi_pos.le
      have hm_ge1 : 1 ≤ m := Int.add_one_le_iff.mpr (Int.cast_pos.mp hm_pos)
      refine ⟨m.toNat, by omega, ?_⟩
      dsimp only [θ]; rw [← hm]; congr 1
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm
    refine (finite_Iic ⌊θ b / Real.pi⌋₊).of_injOn (f := fun x ↦ ⌊θ x / Real.pi⌋₊)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hfl ↦ ?_)
    · obtain ⟨k, _, hθx⟩ := (hzero_iff x hx.1).mp hx.2
      have hlt_b : θ x < θ b := by
        dsimp only [θ]
        rw [show weightedSLPruferPhase w q lam (Real.pi - γ) a b x = θ x from rfl, hθx]
        exact weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := k) hw hq
          (Ioo_subset_Icc_self hx.1) (by simpa [θ] using hθx) ⟨hx.1.2, le_rfl⟩
      exact Nat.floor_mono (div_le_div_of_nonneg_right hlt_b.le Real.pi_pos.le)
    · obtain ⟨k₁, hk₁, hθ₁⟩ := (hzero_iff x₁ hx₁.1).mp hx₁.2
      obtain ⟨k₂, _, hθ₂⟩ := (hzero_iff x₂ hx₂.1).mp hx₂.2
      have hf₁ : ⌊θ x₁ / Real.pi⌋₊ = k₁ := by
        dsimp only [θ] at hθ₁ ⊢
        rw [hθ₁, mul_div_cancel_right₀ _ Real.pi_pos.ne', Nat.floor_natCast]
      have hf₂ : ⌊θ x₂ / Real.pi⌋₊ = k₂ := by
        dsimp only [θ] at hθ₂ ⊢
        rw [hθ₂, mul_div_cancel_right₀ _ Real.pi_pos.ne', Nat.floor_natCast]
      have hk_eq : k₁ = k₂ := hf₁.symm.trans (hfl.trans hf₂)
      have hlt₁ : Real.pi - γ < ((k₁ : ℤ) : ℝ) * Real.pi := by
        have h1le : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
        push_cast; nlinarith [h1le, hγ.1, Real.pi_pos]
      have hexu := (existsUnique_mem_Ioo_weightedSLPruferPhase_eq_int_mul_pi_iff (k := k₁)
        hab hw hq hlt₁).mpr <| by
        simpa [θ] using weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := k₁) hw hq
          (Ioo_subset_Icc_self hx₁.1) (by simpa [θ] using hθ₁) ⟨hx₁.1.2, le_rfl⟩
      exact hexu.unique ⟨hx₁.1, by simpa [θ] using hθ₁⟩
        ⟨hx₂.1, by simpa [θ, hk_eq] using hθ₂⟩
  · have hemp : {x ∈ Ioo a b | weightedSLBoundarySol w q lam γ a b x = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.1.1, hx.1.2, hba]
    exact hemp ▸ finite_empty

/-- **Exact interior nodal count for `ODE.weightedSLBoundarySol`**: when `γ ∈ (0, π]`,
`δ ∈ [0, π)`, and `θ(b) = n * π + (π - δ)`, `weightedSLBoundarySol` has exactly `n` zeros in
`Ioo a b`. -/
theorem ncard_setOf_mem_Ioo_weightedSLBoundarySol_eq_zero
    {w q : ℝ → ℝ} {lam γ δ a b : ℝ} {n : ℕ}
    (hab : a < b) (hw : IntegrableOn w (Icc a b)) (hq : IntegrableOn q (Icc a b))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hθb : weightedSLPruferPhase w q lam (Real.pi - γ) a b b =
      (n : ℝ) * Real.pi + (Real.pi - δ)) :
    {x ∈ Ioo a b | weightedSLBoundarySol w q lam γ a b x = 0}.ncard = n := by
  let θ := weightedSLPruferPhase w q lam (Real.pi - γ) a b
  have hθ_pos : ∀ x ∈ Ioo a b, 0 < θ x := fun x hx ↦
    weightedSLPruferPhase_pos_of_mem_Ioc hw hq (by linarith [hγ.2]) (Ioo_subset_Ioc_self hx)
  have hzero_iff : ∀ x ∈ Ioo a b, weightedSLBoundarySol w q lam γ a b x = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ θ x = (k : ℝ) * Real.pi := fun x hx ↦ by
    rw [weightedSLBoundarySol_eq_mul_sin hab.le hw hq (Ioo_subset_Icc_self hx),
      mul_eq_zero_iff_left (weightedSLPruferAmp_ne_zero w q lam (Real.pi - γ) a b x),
      Real.sin_eq_zero_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, by simpa using hk.symm⟩⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left (hm.symm ▸ hθ_pos x hx) Real.pi_pos.le
    have hm_ge1 : 1 ≤ m := Int.add_one_le_iff.mpr (Int.cast_pos.mp hm_pos)
    refine ⟨m.toNat, by omega, ?_⟩
    dsimp only [θ]; rw [← hm]; congr 1
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm
  have hex : ∀ i : ℕ, i < n →
      ∃! x ∈ Ioo a b, θ x = (((i + 1 : ℕ) : ℤ) : ℝ) * Real.pi := fun i hi ↦ by
    have hlt0 : Real.pi - γ < (((i + 1 : ℕ) : ℤ) : ℝ) * Real.pi := by
      have h1le : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast Nat.succ_pos i
      push_cast; nlinarith [h1le, hγ.1, Real.pi_pos]
    have hltb : (((i + 1 : ℕ) : ℤ) : ℝ) * Real.pi < θ b := by
      dsimp only [θ]; rw [hθb]
      have hin : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n)
      have hpi_sub : 0 < Real.pi - δ := sub_pos.mpr hδ.2
      push_cast at hin ⊢; nlinarith [Real.pi_pos, hpi_sub, hin]
    exact (existsUnique_mem_Ioo_weightedSLPruferPhase_eq_int_mul_pi_iff hab hw hq hlt0).mpr hltb
  let f (i : ℕ) (hi : i < n) : ℝ := (hex i hi).choose
  refine Set.ncard_eq_of_bijective f (fun x hx ↦ ?_) (fun i hi ↦ ?_) (fun i j hi hj heq ↦ ?_)
  · obtain ⟨k, hk, hθx⟩ := (hzero_iff x hx.1).mp hx.2
    have hlt : (k : ℝ) * Real.pi < (n : ℝ) * Real.pi + (Real.pi - δ) := hθb ▸
      weightedSLPruferPhase_gt_of_eq_int_mul_pi (k := k) hw hq (Ioo_subset_Icc_self hx.1)
        (by simpa [θ] using hθx) ⟨hx.1.2, le_rfl⟩
    have hlt' : (k : ℝ) * Real.pi < ((n + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; linarith [hδ.1]
    have hkn : k < n + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt' Real.pi_pos.le
    have hi : k - 1 < n := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    refine ⟨k - 1, hi, ?_⟩
    exact ((hex (k - 1) hi).choose_spec.2 x
      ⟨hx.1, by push_cast; rw [← hk_eq] at hθx; exact_mod_cast hθx⟩).symm
  · obtain ⟨hmem, hθi⟩ := (hex i hi).choose_spec.1
    exact ⟨hmem, (hzero_iff _ hmem).mpr ⟨i + 1, Nat.succ_pos i, by simpa using hθi⟩⟩
  · have hθi := (hex i hi).choose_spec.1.2
    have hθj := (hex j hj).choose_spec.1.2
    have hmul : ((i + 1 : ℕ) : ℝ) * Real.pi = ((j + 1 : ℕ) : ℝ) * Real.pi := by
      have hi' : θ (f i hi) = ((i + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp only [f]; simpa using hθi
      have hj' : θ (f j hj) = ((j + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp only [f]; simpa using hθj
      exact hi'.symm.trans ((congrArg θ heq).trans hj')
    have hcast : (i + 1 : ℕ) = j + 1 := by
      exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' hmul
    omega

end WeightedPrufer

end ODE
