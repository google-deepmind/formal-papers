/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Convex.LowerDiniSubgradient
public import PaperLib.Analysis.Convex.StrongQuasiconvexProjection
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import PaperLib.Analysis.Real.DiniIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper Directional Dini Derivatives, Gâteaux Calculus on Sets, and Strong Quasiconvexity

This module develops the extended-real upper directional Dini derivative `upperDiniDeriv`, Saks'
one-sided right-Dini recovery inequalities for upper semicontinuous and continuous functions,
domain-wise Gâteaux differentiability `GateauxDifferentiableOn` and affine-segment regularity, and
the hierarchy of strict, uniform, and quadratic-modulus strong quasiconvexity
(`StrictQuasiconvexOn`, `UniformQuasiconvexOn`, `StrongQuasiconvexOn`) culminating in the
Arrow–Enthoven first-order characterization of quasiconvexity on open convex domains and
domain-authentic separation witnesses.

## Main declarations

* `upperDiniDeriv`, `upperDiniDeriv_def`, `upperDiniDeriv_eq_limsup`,
  `lowerDiniDeriv_le_upperDiniDeriv`, `upperDiniDeriv_zero_right`, `upperDiniDeriv_const`,
  `upperDiniDeriv_neg`, `lowerDiniDeriv_neg`, `upperDiniDeriv_smul_right_of_pos`,
  `upperDiniDeriv_add_linear`, `upperDiniDeriv_line_eq`, `lowerDiniDeriv_line_eq`:
  extended-real upper directional Dini derivative, duality with `lowerDiniDeriv`, positive
  homogeneity, linear-shift rule, and basepoint shift identities along affine rays.
* `upperDiniDeriv_le_of_eventually`, `le_upperDiniDeriv_of_frequently`,
  `upperDiniDeriv_le_of_forall_pos_eventually`, `le_upperDiniDeriv_of_forall_pos_frequently`,
  `LipschitzWith.neg_mul_norm_le_upperDiniDeriv`, `LipschitzWith.upperDiniDeriv_le_mul_norm`,
  `LipschitzWith.upperDiniDeriv_ne_bot`, `LipschitzWith.upperDiniDeriv_ne_top`,
  `LipschitzWith.upperDiniDeriv_eq_coe_limsup`, `HasLineDerivAt.upperDiniDeriv_eq`,
  `HasFDerivAt.upperDiniDeriv_eq`: filter bounds, Lipschitz finiteness, real `Filter.limsup`
  agreement, and classical/Fréchet derivative compatibility.
* `Real.intervalIntegral_le_sub_of_le_upperRightDini`,
  `Real.intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini`: Saks' integral recovery
  theorem from lower bounds on `Real.upperRightDini`.
* `GateauxDifferentiableOn`, `DifferentiableOn.gateauxDifferentiableOn`,
  `IsOpen.hasGateauxDerivWithinAt_iff`, `IsOpen.gateauxDifferentiableWithinAt_iff`,
  `IsOpen.gateauxDifferentiableOn_iff`, `IsOpen.gateauxDerivWithin_eq`,
  `IsOpen.hasGateauxDerivAt_congr`, `HasGateauxDerivAt.lowerDiniDeriv_eq`,
  `HasGateauxDerivAt.upperDiniDeriv_eq`, `HasGateauxDerivAt.lowerDiniSubdiff_eq_singleton`,
  `continuousOn_segment_iff_Icc`, `GateauxDifferentiableOn.hasDerivWithinAt_line`,
  `GateauxDifferentiableOn.hasDerivAt_line`, `GateauxDifferentiableOn.continuousOn_segment`:
  set-wise Gâteaux differentiability, open-domain upgrades, Dini subdifferential collapse, and
  segment continuity on convex sets.
* `StrictQuasiconvexOn`, `UniformQuasiconvexOn`, `StrongQuasiconvexOn`,
  `strictQuasiconvexOn_iff_openSegment`, `strongQuasiconvexOn_iff`,
  `strongQuasiconvexOn_iff_segment`, `Convex.isStronglyQuasiconvex_iff_strictQuasiconvexOn_univ`,
  `StrongQuasiconvexOn.mul_norm_sq_le_gateauxDeriv`, `quasiconvexOn_iff_gateauxDeriv_nonneg`,
  `quasiconvexOn_iff_fderiv_nonneg`: strict, uniform, and `γ`-strong quasiconvexity, uniqueness of
  minimizers, and the Arrow–Enthoven characterization.
* `strictQuasiconvexOn_pow_three_not_strongQuasiconvexOn`,
  `strongQuasiconvexOn_div_one_add_sq_not_convexOn`: separation witnesses `t ↦ t ^ 3` on `ℝ` and
  `t ↦ t ^ 2 / (1 + t ^ 2)` on `Set.Ioo (-1) 1`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

/-! ### 1. Extended-Real Upper Directional Dini Derivative and Affine-Line Shifts -/

section UpperDiniVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The extended-real upper directional Dini derivative of `f : E → ℝ` at `x` in direction `v`,
defined as the one-dimensional upper right Dini derivative of `t ↦ f (x + t • v)` at `0`. -/
noncomputable def upperDiniDeriv (f : E → ℝ) (x v : E) : EReal :=
  Real.upperRightDini (fun t : ℝ ↦ f (x + t • v)) 0

/-- Definitional expansion of `upperDiniDeriv` via `Real.upperRightDini`. -/
theorem upperDiniDeriv_def (f : E → ℝ) (x v : E) :
    upperDiniDeriv f x v = Real.upperRightDini (fun t : ℝ ↦ f (x + t • v)) 0 := rfl

/-- Characterization of `upperDiniDeriv` as the `EReal`-valued `Filter.limsup` of forward
difference quotients `(f (x + t • v) - f x) / t` along `𝓝[>] (0 : ℝ)`. -/
theorem upperDiniDeriv_eq_limsup (f : E → ℝ) (x v : E) :
    upperDiniDeriv f x v =
      Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [upperDiniDeriv_def, Real.upperRightDini_def]
  congr 1; ext t; simp [slope_def_field]

/-- The lower directional Dini derivative is at most the upper directional Dini derivative. -/
theorem lowerDiniDeriv_le_upperDiniDeriv (f : E → ℝ) (x v : E) :
    lowerDiniDeriv f x v ≤ upperDiniDeriv f x v := by
  rw [lowerDiniDeriv_def, upperDiniDeriv_def]
  exact Real.lowerRightDini_le_upperRightDini _ 0

/-- The upper directional Dini derivative in direction `0` vanishes. -/
@[simp, grind =]
theorem upperDiniDeriv_zero_right (f : E → ℝ) (x : E) : upperDiniDeriv f x 0 = 0 := by
  simp [upperDiniDeriv_def]

/-- The upper directional Dini derivative of a constant function vanishes. -/
@[simp]
theorem upperDiniDeriv_const (c : ℝ) (x v : E) : upperDiniDeriv (fun _ ↦ c) x v = 0 := by
  simp [upperDiniDeriv_def]

/-- Negating `f` transforms `upperDiniDeriv` into `-lowerDiniDeriv`. -/
theorem upperDiniDeriv_neg (f : E → ℝ) (x v : E) :
    upperDiniDeriv (fun y ↦ -f y) x v = -lowerDiniDeriv f x v := by
  rw [upperDiniDeriv_def, lowerDiniDeriv_def, ← Real.upperRightDini_neg]

/-- Negating `f` transforms `lowerDiniDeriv` into `-upperDiniDeriv`. -/
theorem lowerDiniDeriv_neg (f : E → ℝ) (x v : E) :
    lowerDiniDeriv (fun y ↦ -f y) x v = -upperDiniDeriv f x v := by
  rw [lowerDiniDeriv_def, upperDiniDeriv_def, ← Real.lowerRightDini_neg]

/-- Positive homogeneity of `upperDiniDeriv` in the direction argument. -/
theorem upperDiniDeriv_smul_right_of_pos (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 < c) :
    upperDiniDeriv f x (c • v) = (c : EReal) * upperDiniDeriv f x v := by
  have h := lowerDiniDeriv_smul_right_of_pos (fun y ↦ -f y) x v hc
  rw [lowerDiniDeriv_neg, lowerDiniDeriv_neg] at h
  have hmul : (c : EReal) * -upperDiniDeriv f x v = -((c : EReal) * upperDiniDeriv f x v) := by
    induction upperDiniDeriv f x v using EReal.rec with
    | bot =>
      rw [EReal.neg_bot, EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc, EReal.neg_bot]
    | top =>
      rw [EReal.neg_top, EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_top_of_pos hc, EReal.neg_top]
    | coe r =>
      rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_neg, mul_neg]
  exact neg_inj.mp (h.trans hmul)

/-- Adding a linear functional shifts `upperDiniDeriv` unconditionally by `(L v : EReal)`. -/
@[simp]
theorem upperDiniDeriv_add_linear (f : E → ℝ) (L : E →ₗ[ℝ] ℝ) (x v : E) :
    upperDiniDeriv (fun y ↦ f y + L y) x v = upperDiniDeriv f x v + (L v : EReal) := by
  have h : (fun t : ℝ ↦ f (x + t • v) + L (x + t • v)) =
      fun t : ℝ ↦ f (x + t • v) + (L v * t + L x) := by
    ext t; simp [map_add, map_smul, smul_eq_mul, mul_comm, add_comm]
  rw [upperDiniDeriv_def, h, Real.upperRightDini_add_linear, upperDiniDeriv_def]

/-- Upper bound on `upperDiniDeriv` from an eventual bound on forward difference quotients along
`𝓝[>] (0 : ℝ)`. -/
theorem upperDiniDeriv_le_of_eventually {f : E → ℝ} {x v : E} {b : EReal}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), (((f (x + t • v) - f x) / t : ℝ) : EReal) ≤ b) :
    upperDiniDeriv f x v ≤ b := by
  rw [upperDiniDeriv_eq_limsup]
  exact Filter.limsup_le_of_le (by isBoundedDefault) h

/-- Lower bound on `upperDiniDeriv` from a frequent bound on forward difference quotients along
`𝓝[>] (0 : ℝ)`. -/
theorem le_upperDiniDeriv_of_frequently {f : E → ℝ} {x v : E} {b : EReal}
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), b ≤ (((f (x + t • v) - f x) / t : ℝ) : EReal)) :
    b ≤ upperDiniDeriv f x v := by
  rw [upperDiniDeriv_eq_limsup]
  exact Filter.le_limsup_of_frequently_le h (by isBoundedDefault)

/-- Upper bound on `upperDiniDeriv` from eventual `ε`-slack upper bounds on forward difference
quotients for every `ε > 0`. -/
theorem upperDiniDeriv_le_of_forall_pos_eventually {f : E → ℝ} {x v : E} {b : ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), (f (x + t • v) - f x) / t ≤ b + ε) :
    upperDiniDeriv f x v ≤ b := by
  refine le_of_forall_gt fun y hy ↦ ?_
  obtain ⟨c, hbc, hcy⟩ := EReal.exists_between_coe_real hy
  have hev := h (c - b) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hbc))
  exact (upperDiniDeriv_le_of_eventually <| hev.mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr (by linarith)).trans_lt hcy

/-- Lower bound on `upperDiniDeriv` from frequent `ε`-slack lower bounds on forward difference
quotients for every `ε > 0`. -/
theorem le_upperDiniDeriv_of_forall_pos_frequently {f : E → ℝ} {x v : E} {b : ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ᶠ t in 𝓝[>] (0 : ℝ), b - ε ≤ (f (x + t • v) - f x) / t) :
    (b : EReal) ≤ upperDiniDeriv f x v := by
  refine le_of_forall_lt fun y hy ↦ ?_
  obtain ⟨c, hyc, hcb⟩ := EReal.exists_between_coe_real hy
  have hfreq := h (b - c) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcb))
  exact hyc.trans_le (le_upperDiniDeriv_of_frequently <| hfreq.mono fun _ ht ↦
    EReal.coe_le_coe_iff.mpr (by linarith))

private lemma map_add_left_nhdsGT_zero (s : ℝ) :
    Filter.map (fun r : ℝ ↦ s + r) (𝓝[>] (0 : ℝ)) = 𝓝[>] s := by
  have himg : (fun r : ℝ ↦ s + r) '' Set.Ioi (0 : ℝ) = Set.Ioi s := by
    ext y
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ lt_add_of_pos_right s hr,
      fun hy ↦ ⟨y - s, sub_pos.mpr hy, add_sub_cancel s y⟩⟩
  have hmap := (Homeomorph.addLeft s).isEmbedding.map_nhdsWithin_eq (Set.Ioi 0) 0
  change Filter.map (fun r : ℝ ↦ s + r) (𝓝[Set.Ioi 0] 0) =
    𝓝[(fun r : ℝ ↦ s + r) '' Set.Ioi 0] (s + 0) at hmap
  rwa [himg, add_zero] at hmap

/-- Basepoint shift identity for `upperDiniDeriv` along an affine line `t ↦ x + t • v`. -/
theorem upperDiniDeriv_line_eq (f : E → ℝ) (x v : E) (s : ℝ) :
    upperDiniDeriv f (x + s • v) v = Real.upperRightDini (fun t : ℝ ↦ f (x + t • v)) s := by
  rw [upperDiniDeriv_def, Real.upperRightDini_def, Real.upperRightDini_def,
    ← map_add_left_nhdsGT_zero s]
  change Filter.limsSup (Filter.map
      (fun r : ℝ ↦ ((slope (fun r ↦ f ((x + s • v) + r • v)) 0 r : ℝ) : EReal)) (𝓝[>] (0 : ℝ))) =
    Filter.limsSup (Filter.map
      (fun y : ℝ ↦ ((slope (fun t ↦ f (x + t • v)) s y : ℝ) : EReal))
      (Filter.map (fun r : ℝ ↦ s + r) (𝓝[>] (0 : ℝ))))
  rw [Filter.map_map]
  congr 2; ext r
  simp only [Function.comp_apply, slope_def_field, sub_zero, add_sub_cancel_left, add_smul,
    add_assoc, zero_smul, add_zero]

/-- Basepoint shift identity for `lowerDiniDeriv` along an affine line `t ↦ x + t • v`. -/
theorem lowerDiniDeriv_line_eq (f : E → ℝ) (x v : E) (s : ℝ) :
    lowerDiniDeriv f (x + s • v) v = Real.lowerRightDini (fun t : ℝ ↦ f (x + t • v)) s := by
  have h := upperDiniDeriv_line_eq (fun y ↦ -f y) x v s
  rw [upperDiniDeriv_neg] at h
  have hrhs : Real.upperRightDini (fun t : ℝ ↦ -f (x + t • v)) s =
      -Real.lowerRightDini (fun t : ℝ ↦ f (x + t • v)) s :=
    Real.upperRightDini_neg (fun t : ℝ ↦ f (x + t • v)) s
  exact neg_inj.mp (h.trans hrhs)

/-- If `f` has a two-sided line derivative `f'` at `x` along `v`, then `upperDiniDeriv f x v`
equals `(f' : EReal)`. -/
theorem HasLineDerivAt.upperDiniDeriv_eq {f : E → ℝ} {f' : ℝ} {x v : E}
    (hf : HasLineDerivAt ℝ f f' x v) : upperDiniDeriv f x v = (f' : EReal) :=
  (Real.hasDerivAt_iff_dini.mp hf).1

end UpperDiniVectorSpace

section UpperDiniSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a `K`-Lipschitz function `f`, `-(K * ‖v‖) ≤ upperDiniDeriv f x v`. -/
theorem LipschitzWith.neg_mul_norm_le_upperDiniDeriv {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) :
    (-((K : ℝ) * ‖v‖) : EReal) ≤ upperDiniDeriv f x v :=
  (hf.neg_mul_norm_le_lowerDiniDeriv x v).trans (lowerDiniDeriv_le_upperDiniDeriv f x v)

/-- For a `K`-Lipschitz function `f`, `upperDiniDeriv f x v ≤ K * ‖v‖`. -/
theorem LipschitzWith.upperDiniDeriv_le_mul_norm {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) :
    upperDiniDeriv f x v ≤ ((K : ℝ) * ‖v‖ : EReal) := by
  refine upperDiniDeriv_le_of_eventually ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  have hdist : |f (x + t • v) - f x| ≤ (K : ℝ) * (t * ‖v‖) := by
    simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le] using
      hf.dist_le_mul (x + t • v) x
  have hsec : (f (x + t • v) - f x) / t ≤ (K : ℝ) * ‖v‖ := by
    rw [div_le_iff₀ ht]; linarith [le_of_abs_le hdist]
  exact EReal.coe_le_coe_iff.mpr hsec

/-- The upper directional Dini derivative of a Lipschitz function is never `⊥`. -/
theorem LipschitzWith.upperDiniDeriv_ne_bot {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) : upperDiniDeriv f x v ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hf.neg_mul_norm_le_upperDiniDeriv x v)

/-- The upper directional Dini derivative of a Lipschitz function is never `⊤`. -/
theorem LipschitzWith.upperDiniDeriv_ne_top {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) : upperDiniDeriv f x v ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hf.upperDiniDeriv_le_mul_norm x v)

/-- For a globally Lipschitz function, the `EReal`-valued `upperDiniDeriv` equals the coercion of
the real `Filter.limsup` of forward difference quotients along `𝓝[>] (0 : ℝ)`. -/
theorem LipschitzWith.upperDiniDeriv_eq_coe_limsup {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (x v : E) :
    upperDiniDeriv f x v =
      ((Filter.limsup (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0) : ℝ) : EReal) := by
  rw [upperDiniDeriv_eq_limsup]
  have habs : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(f (x + t • v) - f x) / t| ≤ (K : ℝ) * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    have hdist : |f (x + t • v) - f x| ≤ (K : ℝ) * (t * ‖v‖) := by
      simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le] using
        hf.dist_le_mul (x + t • v) x
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; linarith
  have hge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ (f (x + t • v) - f x) / t) :=
    ⟨-((K : ℝ) * ‖v‖), habs.mono fun _ ht ↦ neg_le_of_abs_le ht⟩
  have hle : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ (f (x + t • v) - f x) / t) :=
    ⟨(K : ℝ) * ‖v‖, habs.mono fun _ ht ↦ le_of_abs_le ht⟩
  exact (Monotone.map_limsup_of_continuousAt (f := Real.toEReal) EReal.coe_strictMono.monotone
    (fun t ↦ (f (x + t • v) - f x) / t) continuous_coe_real_ereal.continuousAt
    hle hge.isCoboundedUnder_le).symm

/-- If `f` has Fréchet derivative `f'` at `x`, then `upperDiniDeriv f x v = (f' v : EReal)` for
every direction `v`. -/
theorem HasFDerivAt.upperDiniDeriv_eq {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (v : E) : upperDiniDeriv f x v = (f' v : EReal) :=
  (hasGateauxDerivAt_iff.mp hf.hasGateauxDerivAt v).upperDiniDeriv_eq

end UpperDiniSeminormed

/-! ### 2. Saks' Semicontinuous and Continuous Dini Recovery Theorems -/

namespace Real

/-- **Saks' Semicontinuous Right-Dini Recovery Inequality**: if `a ≤ b`, `F` is upper
semicontinuous on `Set.Icc a b`, `g` is lower semicontinuous on `Set.Icc a b` and Lebesgue
integrable on `a..b`, and `(g s : EReal) ≤ Real.upperRightDini F s` for every `s ∈ Set.Ico a b`,
then `∫ s in a..b, g s ≤ F b - F a`. -/
theorem intervalIntegral_le_sub_of_le_upperRightDini {F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : UpperSemicontinuousOn F (Set.Icc a b))
    (hg : LowerSemicontinuousOn g (Set.Icc a b))
    (hint : IntervalIntegrable g MeasureTheory.volume a b)
    (hd : ∀ s ∈ Set.Ico a b, (g s : EReal) ≤ Real.upperRightDini F s) :
    ∫ s in a..b, g s ≤ F b - F a := by
  have hneg := sub_le_intervalIntegral_of_lowerRightDini_le hab
    (lowerSemicontinuousOn_neg_iff.mpr hF) (upperSemicontinuousOn_neg_iff.mpr hg) hint.neg
    fun s hs ↦ by
      change lowerRightDini (fun t ↦ -F t) s ≤ ((-g s : ℝ) : EReal)
      rw [lowerRightDini_neg, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hd s hs)
  change -F b - -F a ≤ ∫ t in a..b, -g t at hneg
  rw [intervalIntegral.integral_neg] at hneg
  linarith

/-- **Saks' Continuous Right-Dini Recovery Theorem**: if `F` and `g` are continuous on `I : Set ℝ`
with `(g s : EReal) ≤ Real.upperRightDini F s` for every `s ∈ I`, and `a ≤ b` satisfies
`Set.Icc a b ⊆ I`, then `∫ s in a..b, g s ≤ F b - F a`. -/
theorem intervalIntegral_le_sub_of_continuousOn_of_le_upperRightDini {F g : ℝ → ℝ} {I : Set ℝ}
    (hF : ContinuousOn F I) (hg : ContinuousOn g I)
    (hd : ∀ s ∈ I, (g s : EReal) ≤ Real.upperRightDini F s) {a b : ℝ} (hab : a ≤ b)
    (habI : Set.Icc a b ⊆ I) :
    ∫ s in a..b, g s ≤ F b - F a :=
  intervalIntegral_le_sub_of_le_upperRightDini hab
    (hF.mono habI).upperSemicontinuousOn
    (hg.mono habI).lowerSemicontinuousOn
    ((hg.mono (by rw [Set.uIcc_of_le hab]; exact habI)).intervalIntegrable)
    fun s hs ↦ hd s (habI (Set.Ico_subset_Icc_self hs))

end Real

/-! ### 3. Gâteaux Differentiability on Sets and Segment Continuity -/

section GateauxOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜) in
/-- `f : E → F` is Gâteaux differentiable on `s : Set E` over `𝕜` if it is Gâteaux differentiable
within `s` at every point `x ∈ s`. -/
def GateauxDifferentiableOn (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, GateauxDifferentiableWithinAt 𝕜 f s x

/-- Definitional expansion of `GateauxDifferentiableOn`. -/
theorem gateauxDifferentiableOn_def (f : E → F) (s : Set E) :
    GateauxDifferentiableOn 𝕜 f s = ∀ x ∈ s, GateauxDifferentiableWithinAt 𝕜 f s x := rfl

/-- Characterization of `GateauxDifferentiableOn`. -/
@[simp, grind =]
theorem gateauxDifferentiableOn_iff {f : E → F} {s : Set E} :
    GateauxDifferentiableOn 𝕜 f s ↔ ∀ x ∈ s, GateauxDifferentiableWithinAt 𝕜 f s x := Iff.rfl

/-- `GateauxDifferentiableOn` on `Set.univ` is equivalent to global pointwise
`GateauxDifferentiableAt`. -/
@[simp high]
theorem gateauxDifferentiableOn_univ {f : E → F} :
    GateauxDifferentiableOn 𝕜 f Set.univ ↔ ∀ x, GateauxDifferentiableAt 𝕜 f x := by
  simp [gateauxDifferentiableOn_iff]

/-- Monotonicity of `GateauxDifferentiableOn` in the domain set. -/
theorem GateauxDifferentiableOn.mono {f : E → F} {s t : Set E}
    (hf : GateauxDifferentiableOn 𝕜 f t) (hst : s ⊆ t) : GateauxDifferentiableOn 𝕜 f s :=
  fun x hx ↦
    let ⟨_, hf'⟩ := gateauxDifferentiableWithinAt_iff.mp (hf x (hst hx))
    (hf'.mono hst).gateauxDifferentiableWithinAt

/-- Every Fréchet-differentiable map on `s` is Gâteaux differentiable on `s`. -/
theorem DifferentiableOn.gateauxDifferentiableOn {f : E → F} {s : Set E}
    (hf : DifferentiableOn 𝕜 f s) : GateauxDifferentiableOn 𝕜 f s :=
  fun x hx ↦ (hf x hx).gateauxDifferentiableWithinAt

/-- Directional derivative projection of `HasGateauxDerivAt`. -/
theorem HasGateauxDerivAt.hasLineDerivAt {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasGateauxDerivAt f f' x) (v : E) : HasLineDerivAt 𝕜 f (f' v) x v :=
  hasGateauxDerivAt_iff.mp hf v

/-- On an open set `s`, `HasGateauxDerivWithinAt` at `x ∈ s` is equivalent to
`HasGateauxDerivAt`. -/
theorem IsOpen.hasGateauxDerivWithinAt_iff {f : E → F} {f' : E →L[𝕜] F} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) :
    HasGateauxDerivWithinAt f f' s x ↔ HasGateauxDerivAt f f' x :=
  ⟨fun h ↦ h.hasGateauxDerivAt (hs.mem_nhds hx), fun h ↦ h.hasGateauxDerivWithinAt s⟩

/-- On an open set `s`, `GateauxDifferentiableWithinAt` at `x ∈ s` is equivalent to
`GateauxDifferentiableAt`. -/
theorem IsOpen.gateauxDifferentiableWithinAt_iff {f : E → F} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) :
    GateauxDifferentiableWithinAt 𝕜 f s x ↔ GateauxDifferentiableAt 𝕜 f x := by
  rw [_root_.gateauxDifferentiableWithinAt_iff, _root_.gateauxDifferentiableAt_iff]
  exact exists_congr fun _ ↦ hs.hasGateauxDerivWithinAt_iff hx

/-- On an open set `s`, `GateauxDifferentiableOn 𝕜 f s` is equivalent to pointwise
`GateauxDifferentiableAt 𝕜 f x` for all `x ∈ s`. -/
theorem IsOpen.gateauxDifferentiableOn_iff {f : E → F} {s : Set E} (hs : IsOpen s) :
    GateauxDifferentiableOn 𝕜 f s ↔ ∀ x ∈ s, GateauxDifferentiableAt 𝕜 f x := by
  rw [_root_.gateauxDifferentiableOn_iff]
  exact forall₂_congr fun _ hx ↦ hs.gateauxDifferentiableWithinAt_iff hx

/-- On an open set `s`, `gateauxDerivWithin` at `x ∈ s` coincides with `gateauxDeriv`. -/
theorem IsOpen.gateauxDerivWithin_eq {f : E → F} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) : gateauxDerivWithin 𝕜 f s x = gateauxDeriv 𝕜 f x := by
  by_cases h : GateauxDifferentiableAt 𝕜 f x
  · have hw : GateauxDifferentiableWithinAt 𝕜 f s x :=
      (hs.gateauxDifferentiableWithinAt_iff hx).mpr h
    exact ((hs.hasGateauxDerivWithinAt_iff hx).mp hw.hasGateauxDerivWithinAt).unique
      h.hasGateauxDerivAt
  · have hw : ¬ GateauxDifferentiableWithinAt 𝕜 f s x := by
      rwa [hs.gateauxDifferentiableWithinAt_iff hx]
    rw [gateauxDerivWithin_zero_of_not_gateauxDifferentiableWithinAt hw,
      gateauxDeriv_zero_of_not_gateauxDifferentiableAt h]

/-- Local congruence of `HasGateauxDerivAt` on an open neighborhood `s`. -/
theorem IsOpen.hasGateauxDerivAt_congr {f f₁ : E → F} {f' : E →L[𝕜] F} {s : Set E} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) (hf : HasGateauxDerivAt f f' x) (h : Set.EqOn f₁ f s) :
    HasGateauxDerivAt f₁ f' x :=
  hf.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) h)

end GateauxOn

section GateauxDini

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` has Gâteaux derivative `f'` at `x`, then `lowerDiniDeriv f x v = (f' v : EReal)` for
every direction `v`. -/
theorem HasGateauxDerivAt.lowerDiniDeriv_eq {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasGateauxDerivAt f f' x) (v : E) : lowerDiniDeriv f x v = (f' v : EReal) :=
  (hf.hasLineDerivAt v).lowerDiniDeriv_eq

/-- If `f` has Gâteaux derivative `f'` at `x`, then `upperDiniDeriv f x v = (f' v : EReal)` for
every direction `v`. -/
theorem HasGateauxDerivAt.upperDiniDeriv_eq {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasGateauxDerivAt f f' x) (v : E) : upperDiniDeriv f x v = (f' v : EReal) :=
  (hf.hasLineDerivAt v).upperDiniDeriv_eq

/-- At any Gâteaux-differentiable point `x` with Gâteaux derivative `f'`, the lower Dini
subdifferential collapses to `{f'}`. -/
theorem HasGateauxDerivAt.lowerDiniSubdiff_eq_singleton {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasGateauxDerivAt f f' x) : lowerDiniSubdiff f x = {f'} :=
  lowerDiniSubdiff_eq_singleton_of_forall_hasLineDerivAt hf.hasLineDerivAt

end GateauxDini

section SegmentContinuity

/-- Continuity of `f` on the closed segment `segment ℝ x y` in a real normed space is equivalent to
continuity of the affine parameterization `t ↦ f (x + t • (y - x))` on `Set.Icc 0 1`. -/
theorem continuousOn_segment_iff_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [TopologicalSpace F] {f : E → F} {x y : E} :
    ContinuousOn f (segment ℝ x y) ↔
      ContinuousOn (fun t : ℝ ↦ f (x + t • (y - x))) (Set.Icc 0 1) := by
  constructor
  · intro hf
    have hγ : Continuous (fun t : ℝ ↦ x + t • (y - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine hf.comp hγ.continuousOn fun t ht ↦ ?_
    rw [segment_eq_image']; exact Set.mem_image_of_mem _ ht
  · intro hIcc
    rcases eq_or_ne x y with rfl | hxy
    · rw [segment_same]; exact continuousOn_singleton f x
    · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
      let τ : E → ℝ := fun z ↦ ‖z - x‖ / ‖y - x‖
      have hτ_cont : Continuous τ :=
        ((continuous_id.sub continuous_const).norm).div_const ‖y - x‖
      have hτ_seg : ∀ z ∈ segment ℝ x y, τ z ∈ Set.Icc 0 1 ∧ x + τ z • (y - x) = z := by
        intro z hz
        rw [segment_eq_image'] at hz
        obtain ⟨t, ht, hzt⟩ := hz
        dsimp only at hzt
        subst hzt
        have hτ_eq : τ (x + t • (y - x)) = t := by
          simp only [τ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
            mul_div_cancel_right₀ t hnorm_pos.ne']
        exact ⟨by rwa [hτ_eq], by rw [hτ_eq]⟩
      refine (hIcc.comp hτ_cont.continuousOn fun z hz ↦ (hτ_seg z hz).1).congr fun z hz ↦ ?_
      dsimp only [Function.comp_apply]
      rw [(hτ_seg z hz).2]

/-- If `f` is Gâteaux differentiable on a convex set `s` containing `x` and `y`, then the affine
slice `r ↦ f (x + r • (y - x))` has one-dimensional derivative within `Set.Icc 0 1` at every
`t ∈ Set.Icc 0 1`. -/
theorem GateauxDifferentiableOn.hasDerivWithinAt_line {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
    {f : E → F} {x y : E} {t : ℝ} (hs : Convex ℝ s) (hf : GateauxDifferentiableOn ℝ f s)
    (hx : x ∈ s) (hy : y ∈ s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r : ℝ ↦ f (x + r • (y - x)))
      (gateauxDerivWithin ℝ f s (x + t • (y - x)) (y - x)) (Set.Icc 0 1) t := by
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, x + r • (y - x) ∈ segment ℝ x y := fun r hr ↦ by
    rw [segment_eq_image']; exact Set.mem_image_of_mem _ hr
  have hsub : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have hz : x + t • (y - x) ∈ s := hsub (hseg t ht)
  have hline : HasDerivWithinAt (fun u : ℝ ↦ f (x + t • (y - x) + u • (y - x)))
      (gateauxDerivWithin ℝ f s (x + t • (y - x)) (y - x))
      ((fun u : ℝ ↦ x + t • (y - x) + u • (y - x)) ⁻¹' s) 0 :=
    hasGateauxDerivWithinAt_iff.mp (hf _ hz).hasGateauxDerivWithinAt (y - x)
  have hshift : HasDerivAt (fun r : ℝ ↦ r - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hmaps : MapsTo (fun r : ℝ ↦ r - t) (Set.Icc 0 1)
      ((fun u : ℝ ↦ x + t • (y - x) + u • (y - x)) ⁻¹' s) := by
    intro r hr
    change x + t • (y - x) + (r - t) • (y - x) ∈ s
    have heq : x + t • (y - x) + (r - t) • (y - x) = x + r • (y - x) := by rw [sub_smul]; abel
    rw [heq]; exact hsub (hseg r hr)
  have hcomp :=
    HasDerivWithinAt.scomp_of_eq t hline hshift.hasDerivWithinAt hmaps (sub_self t).symm
  simpa only [one_smul] using hcomp.congr
    (fun r _ ↦ by dsimp; congr 1; rw [sub_smul]; abel) (by dsimp; congr 1; simp)

/-- If `f` is Gâteaux differentiable on an open convex set `s` containing `x` and `y`, then the
affine slice `r ↦ f (x + r • (y - x))` has classical two-sided derivative
`gateauxDeriv ℝ f (x + t • (y - x)) (y - x)` at every `t ∈ Set.Icc 0 1`. -/
theorem GateauxDifferentiableOn.hasDerivAt_line {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
    {f : E → F} {x y : E} {t : ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hf : GateauxDifferentiableOn ℝ f s) (hx : x ∈ s) (hy : y ∈ s)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ ↦ f (x + r • (y - x)))
      (gateauxDeriv ℝ f (x + t • (y - x)) (y - x)) t := by
  have hz : x + t • (y - x) ∈ s :=
    hs_conv.segment_subset hx hy (by rw [segment_eq_image']; exact Set.mem_image_of_mem _ ht)
  have hline : HasDerivAt (fun u : ℝ ↦ f (x + t • (y - x) + u • (y - x)))
      (gateauxDeriv ℝ f (x + t • (y - x)) (y - x)) 0 :=
    ((hs_open.gateauxDifferentiableOn_iff.mp hf _ hz).hasGateauxDerivAt).hasLineDerivAt (y - x)
  have hshift : HasDerivAt (fun r : ℝ ↦ r - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.scomp_of_eq t hline hshift (sub_self t).symm
  simpa only [one_smul] using hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by dsimp; congr 1; rw [sub_smul]; abel)

/-- Every map that is Gâteaux differentiable on a convex set `s` in a real normed space is
continuous along every closed segment `segment ℝ x y` with `x, y ∈ s`. -/
theorem GateauxDifferentiableOn.continuousOn_segment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
    {f : E → F} {x y : E} (hs : Convex ℝ s) (hf : GateauxDifferentiableOn ℝ f s)
    (hx : x ∈ s) (hy : y ∈ s) :
    ContinuousOn f (segment ℝ x y) :=
  continuousOn_segment_iff_Icc.mpr fun _ ht ↦
    (hf.hasDerivWithinAt_line hs hx hy ht).continuousWithinAt

end SegmentContinuity

/-! ### 4. Strict, Uniform, and Strong Quasiconvexity and the Arrow–Enthoven Theorem -/

section StrictQuasiconvex

/-- A function `f : E → β` is *strictly quasiconvex* on `s : Set E` over `𝕜` if `s` is `𝕜`-convex
and `f (a • x + b • y) < max (f x) (f y)` for all distinct `x, y ∈ s` and positive weights `a, b`
with `a + b = 1`. -/
def StrictQuasiconvexOn (𝕜 : Type*) {E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] (s : Set E) (f : E → β) : Prop :=
  Convex 𝕜 s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
      f (a • x + b • y) < max (f x) (f y)

section BasicAPI

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [LinearOrder β] {s t : Set E} {f : E → β}

variable (𝕜) in
/-- Definitional expansion of `StrictQuasiconvexOn`. -/
theorem strictQuasiconvexOn_def (s : Set E) (f : E → β) :
    StrictQuasiconvexOn 𝕜 s f =
      (Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) < max (f x) (f y)) := rfl

/-- Characterization of `StrictQuasiconvexOn`. -/
@[simp, grind =]
theorem strictQuasiconvexOn_iff :
    StrictQuasiconvexOn 𝕜 s f ↔
      Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 →
          f (a • x + b • y) < max (f x) (f y) := Iff.rfl

/-- Characterization of `StrictQuasiconvexOn` via `openSegment`. -/
theorem strictQuasiconvexOn_iff_openSegment :
    StrictQuasiconvexOn 𝕜 s f ↔
      Convex 𝕜 s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → ∀ ⦃z⦄, z ∈ openSegment 𝕜 x y →
          f z < max (f x) (f y) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦
    imp_congr_right fun _ ↦ ?_
  constructor
  · rintro h z ⟨a, b, ha, hb, hab, rfl⟩
    exact h ha hb hab
  · intro h a b ha hb hab
    exact h ⟨a, b, ha, hb, hab, rfl⟩

/-- The domain of a strictly quasiconvex function is convex. -/
theorem StrictQuasiconvexOn.convex (hf : StrictQuasiconvexOn 𝕜 s f) : Convex 𝕜 s := hf.1

/-- Restriction of a strictly quasiconvex function to a convex subset remains strictly
quasiconvex. -/
theorem Convex.strictQuasiconvexOn_restrict (hf : StrictQuasiconvexOn 𝕜 s f) (hts : t ⊆ s)
    (ht : Convex 𝕜 t) : StrictQuasiconvexOn 𝕜 t f :=
  ⟨ht, fun _ hx _ hy hxy _ _ ha hb hab ↦ hf.2 (hts hx) (hts hy) hxy ha hb hab⟩

/-- Postcomposing a strictly quasiconvex function with a map strictly monotone on a set containing
`f '' s` preserves strict quasiconvexity. -/
theorem StrictQuasiconvexOn.strictMonoOn_comp {γ : Type*} [LinearOrder γ] {g : β → γ} {u : Set β}
    (hf : StrictQuasiconvexOn 𝕜 s f) (hg : StrictMonoOn g u) (hmem : MapsTo f s u) :
    StrictQuasiconvexOn 𝕜 s (g ∘ f) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hf.2 hx hy hxy ha hb hab
  have hz : a • x + b • y ∈ s := hf.1 hx hy ha.le hb.le hab
  rcases le_total (f x) (f y) with hle | hle
  · rw [max_eq_right hle] at hlt
    exact (hg (hmem hz) (hmem hy) hlt).trans_le (le_max_right _ _)
  · rw [max_eq_left hle] at hlt
    exact (hg (hmem hz) (hmem hx) hlt).trans_le (le_max_left _ _)

end BasicAPI

/-- Every strictly quasiconvex function on a `𝕜`-module is quasiconvex. -/
theorem StrictQuasiconvexOn.quasiconvexOn {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [LinearOrder β] {s : Set E} {f : E → β}
    (hf : StrictQuasiconvexOn 𝕜 s f) : QuasiconvexOn 𝕜 s f := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hab, one_smul, max_self]
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab; subst hab; simp
      · exact (hf.2 hx hy hxy ha' hb' hab).le

/-- Every strictly convex function into a linearly ordered `𝕜`-module with monotone scalar
multiplication is strictly quasiconvex. -/
theorem StrictConvexOn.strictQuasiconvexOn {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 E] [Module 𝕜 β] [PosSMulMono 𝕜 β] {s : Set E} {f : E → β}
    (hf : StrictConvexOn 𝕜 s f) : StrictQuasiconvexOn 𝕜 s f := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ (hf.2 hx hy hxy ha hb hab).trans_le ?_⟩
  calc
    a • f x + b • f y ≤ a • max (f x) (f y) + b • max (f x) (f y) :=
      add_le_add (smul_le_smul_of_nonneg_left (le_max_left _ _) ha.le)
        (smul_le_smul_of_nonneg_left (le_max_right _ _) hb.le)
    _ = max (f x) (f y) := by rw [← add_smul, hab, one_smul]

/-- On a convex subset of a strictly ordered scalar ring `𝕜`, every strictly monotone function is
strictly quasiconvex. -/
theorem StrictMonoOn.strictQuasiconvexOn {𝕜 β : Type*} [Semiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {s : Set 𝕜} {f : 𝕜 → β}
    (hf : StrictMonoOn f s) (hs : Convex 𝕜 s) : StrictQuasiconvexOn 𝕜 s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hz : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hcomb : a • x + b • y < y := by
      calc a • x + b • y = a * x + b * y := rfl
        _ < a * y + b * y := add_lt_add_left (mul_lt_mul_of_pos_left hlt ha) _
        _ = y := by rw [← add_mul, hab, one_mul]
    exact (hf hz hy hcomb).trans_le (le_max_right _ _)
  · have hcomb : a • x + b • y < x := by
      calc a • x + b • y = a * x + b * y := rfl
        _ < a * x + b * x := add_lt_add_right (mul_lt_mul_of_pos_left hgt hb) _
        _ = x := by rw [← add_mul, hab, one_mul]
    exact (hf hz hx hcomb).trans_le (le_max_left _ _)

/-- On a convex subset of a strictly ordered scalar ring `𝕜`, every strictly antitone function is
strictly quasiconvex. -/
theorem StrictAntiOn.strictQuasiconvexOn {𝕜 β : Type*} [Semiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {s : Set 𝕜} {f : 𝕜 → β}
    (hf : StrictAntiOn f s) (hs : Convex 𝕜 s) : StrictQuasiconvexOn 𝕜 s f := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hz : a • x + b • y ∈ s := hs hx hy ha.le hb.le hab
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hcomb : x < a • x + b • y := by
      calc x = (a + b) * x := by rw [hab, one_mul]
        _ = a * x + b * x := add_mul a b x
        _ < a * x + b * y := add_lt_add_right (mul_lt_mul_of_pos_left hlt hb) _
    exact (hf hx hz hcomb).trans_le (le_max_left _ _)
  · have hcomb : y < a • x + b • y := by
      calc y = (a + b) * y := by rw [hab, one_mul]
        _ = a * y + b * y := add_mul a b y
        _ < a * x + b * y := add_lt_add_left (mul_lt_mul_of_pos_left hgt ha) _
    exact (hf hy hz hcomb).trans_le (le_max_right _ _)

/-- A strictly quasiconvex function over a strictly ordered division semiring has at most one
minimizer on its domain `s`. -/
theorem StrictQuasiconvexOn.unique_isMinOn {𝕜 E β : Type*} [DivisionSemiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] [LinearOrder β]
    {s : Set E} {f : E → β} (hf : StrictQuasiconvexOn 𝕜 s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hminx : IsMinOn f s x) (hminy : IsMinOn f s y) :
    x = y := by
  by_contra hxy
  have ha : (0 : 𝕜) < 1 / 2 := div_pos zero_lt_one zero_lt_two
  have hab : (1 / 2 : 𝕜) + 1 / 2 = 1 := add_halves (1 : 𝕜)
  have hm : (1 / 2 : 𝕜) • x + (1 / 2 : 𝕜) • y ∈ s := hf.1 hx hy ha.le ha.le hab
  have hlt := hf.2 hx hy hxy ha ha hab
  have heq : f x = f y := le_antisymm (hminx hy) (hminy hx)
  rw [heq, max_self] at hlt
  exact not_lt_of_ge (hminy hm) hlt

/-- `Convex.IsStronglyQuasiconvex φ` (modulus-free strict quasiconvexity on `E`) is equivalent to
`StrictQuasiconvexOn ℝ Set.univ φ`. -/
theorem Convex.isStronglyQuasiconvex_iff_strictQuasiconvexOn_univ {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {φ : E → ℝ} :
    Convex.IsStronglyQuasiconvex φ ↔ StrictQuasiconvexOn ℝ Set.univ φ := by
  rw [Convex.isStronglyQuasiconvex_iff, strictQuasiconvexOn_iff]
  refine ⟨fun h ↦ ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩,
    fun h x y hxy t ht0 ht1 ↦ ?_⟩
  · have hb' : b = 1 - a := by linarith
    subst hb'
    exact h hxy ha (by linarith)
  · exact h.2 (Set.mem_univ x) (Set.mem_univ y) hxy ht0 (sub_pos.mpr ht1) (add_sub_cancel t 1)

end StrictQuasiconvex

section UniformAndStrongQuasiconvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` on a real normed space is *uniformly quasiconvex* on `s` with modulus
`φ : ℝ → ℝ` if `s` is convex and `f (a • x + b • y) ≤ max (f x) (f y) - a * b * φ ‖x - y‖` for
all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`. -/
def UniformQuasiconvexOn (s : Set E) (φ : ℝ → ℝ) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ max (f x) (f y) - a * b * φ ‖x - y‖

/-- A function `f : E → ℝ` on a real normed space is *`γ`-strongly quasiconvex* on `s` if it is
uniformly quasiconvex on `s` with quadratic modulus `r ↦ γ / 2 * r ^ 2`. -/
def StrongQuasiconvexOn (s : Set E) (γ : ℝ) (f : E → ℝ) : Prop :=
  UniformQuasiconvexOn s (fun r ↦ γ / (2 : ℝ) * r ^ 2) f

section UniformAPI

variable {s : Set E} {φ ψ : ℝ → ℝ} {f : E → ℝ}

/-- Definitional expansion of `UniformQuasiconvexOn`. -/
theorem uniformQuasiconvexOn_def (s : Set E) (φ : ℝ → ℝ) (f : E → ℝ) :
    UniformQuasiconvexOn s φ f =
      (Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ max (f x) (f y) - a * b * φ ‖x - y‖) := rfl

/-- Characterization of `UniformQuasiconvexOn`. -/
theorem uniformQuasiconvexOn_iff :
    UniformQuasiconvexOn s φ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ max (f x) (f y) - a * b * φ ‖x - y‖ := Iff.rfl

/-- The domain of a uniformly quasiconvex function is convex. -/
theorem UniformQuasiconvexOn.convex (hf : UniformQuasiconvexOn s φ f) : Convex ℝ s := hf.1

/-- `UniformQuasiconvexOn` is antitone in the modulus `φ`. -/
theorem UniformQuasiconvexOn.mono (hψφ : ψ ≤ φ) (hf : UniformQuasiconvexOn s φ f) :
    UniformQuasiconvexOn s ψ f :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ (hf.2 hx hy ha hb hab).trans <| by gcongr; apply hψφ⟩

/-- Uniform quasiconvexity with zero modulus is equivalent to `QuasiconvexOn`. -/
@[simp]
theorem uniformQuasiconvexOn_zero : UniformQuasiconvexOn s 0 f ↔ QuasiconvexOn ℝ s f := by
  rw [uniformQuasiconvexOn_iff, quasiconvexOn_iff_le_max]
  simp

/-- Every uniformly convex function with modulus `φ` is uniformly quasiconvex with the same modulus
`φ`. -/
theorem UniformConvexOn.uniformQuasiconvexOn (hf : UniformConvexOn s φ f) :
    UniformQuasiconvexOn s φ f :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ (hf.2 hx hy ha hb hab).trans <| by
    simp only [smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (f x) (f y)) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (f x) (f y)) hb
    have h3 : a * max (f x) (f y) + b * max (f x) (f y) = max (f x) (f y) := by
      rw [← add_mul, hab, one_mul]
    linarith⟩

/-- A uniformly quasiconvex function with nonnegative modulus `0 ≤ φ` is quasiconvex. -/
theorem UniformQuasiconvexOn.quasiconvexOn (hf : UniformQuasiconvexOn s φ f) (hφ : 0 ≤ φ) :
    QuasiconvexOn ℝ s f := by
  simpa using hf.mono hφ

/-- A uniformly quasiconvex function whose modulus `φ` is strictly positive away from `0` is
strictly quasiconvex. -/
theorem UniformQuasiconvexOn.strictQuasiconvexOn (hf : UniformQuasiconvexOn s φ f)
    (hφ : ∀ r ≠ 0, 0 < φ r) : StrictQuasiconvexOn ℝ s f := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦
    (hf.2 hx hy ha.le hb.le hab).trans_lt (sub_lt_self _ ?_)⟩
  have hnorm : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  exact mul_pos (mul_pos ha hb) (hφ _ hnorm)

end UniformAPI

section StrongAPI

variable {s : Set E} {γ γ₁ γ₂ : ℝ} {f : E → ℝ}

/-- Definitional expansion of `StrongQuasiconvexOn` via `UniformQuasiconvexOn`. -/
theorem strongQuasiconvexOn_def (s : Set E) (γ : ℝ) (f : E → ℝ) :
    StrongQuasiconvexOn s γ f = UniformQuasiconvexOn s (fun r ↦ γ / (2 : ℝ) * r ^ 2) f := rfl

/-- Single-parameter `[0, 1]` characterization of `StrongQuasiconvexOn`. -/
theorem strongQuasiconvexOn_iff :
    StrongQuasiconvexOn s γ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
        f (x + t • (y - x)) ≤ max (f x) (f y) - γ / 2 * t * (1 - t) * ‖y - x‖ ^ 2 := by
  rw [strongQuasiconvexOn_def, uniformQuasiconvexOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy t ht0 ht1 ↦ ?_,
    fun h x hx y hy a b ha hb hab ↦ ?_⟩
  · have hstep := h hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hmod : (1 - t) * t * (γ / 2 * ‖x - y‖ ^ 2) = γ / 2 * t * (1 - t) * ‖y - x‖ ^ 2 := by
      rw [norm_sub_rev]; ring
    rwa [hpt, hmod] at hstep
  · have ha' : a = 1 - b := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hstep := h hx hy hb hb1
    have hpt : a • x + b • y = x + b • (y - x) := by rw [ha']; module
    have hmod : a * b * (γ / 2 * ‖x - y‖ ^ 2) = γ / 2 * b * (1 - b) * ‖y - x‖ ^ 2 := by
      rw [ha', norm_sub_rev]; ring
    rwa [← hpt, ← hmod] at hstep

private lemma segment_norm_mul_eq {x y : E} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(x + t • (y - x)) - x‖ * ‖y - (x + t • (y - x))‖ = t * (1 - t) * ‖y - x‖ ^ 2 := by
  have h1 : (x + t • (y - x)) - x = t • (y - x) := add_sub_cancel_left x _
  have h2 : y - (x + t • (y - x)) = (1 - t) • (y - x) := by module
  rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
  ring

/-- Segment-distance characterization of `StrongQuasiconvexOn`: `f` is `γ`-strongly quasiconvex on
`s` if and only if `s` is convex and `f z + γ / 2 * ‖z - x‖ * ‖y - z‖ ≤ f y` whenever `x, y ∈ s`,
`z ∈ segment ℝ x y`, and `f x ≤ f y`. -/
theorem strongQuasiconvexOn_iff_segment :
    StrongQuasiconvexOn s γ f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ segment ℝ x y → f x ≤ f y →
        f z + γ / 2 * ‖z - x‖ * ‖y - z‖ ≤ f y := by
  rw [strongQuasiconvexOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy z hz hfxy ↦ ?_,
    fun h x hx y hy t ht0 ht1 ↦ ?_⟩
  · rw [segment_eq_image'] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, hzt⟩ := hz
    dsimp only at hzt
    subst hzt
    have hstep := h hx hy ht0 ht1
    rw [max_eq_right hfxy] at hstep
    have hprod := segment_norm_mul_eq (x := x) (y := y) ht0 ht1
    rw [mul_assoc (γ / 2), hprod]
    linarith
  · let z : E := x + t • (y - x)
    have hz : z ∈ segment ℝ x y := by
      rw [segment_eq_image']; exact Set.mem_image_of_mem _ ⟨ht0, ht1⟩
    have hprod : ‖z - x‖ * ‖y - z‖ = t * (1 - t) * ‖y - x‖ ^ 2 :=
      segment_norm_mul_eq ht0 ht1
    rcases le_total (f x) (f y) with hfxy | hfyx
    · rw [max_eq_right hfxy]
      have hstep := h hx hy hz hfxy
      rw [mul_assoc (γ / 2), hprod] at hstep
      linarith
    · rw [max_eq_left hfyx]
      have hz_symm : z ∈ segment ℝ y x := segment_symm ℝ x y ▸ hz
      have hstep := h hy hx hz_symm hfyx
      rw [norm_sub_rev z y, norm_sub_rev x z, mul_assoc (γ / 2), mul_comm ‖y - z‖ ‖z - x‖,
        hprod] at hstep
      linarith

/-- The domain of a `γ`-strongly quasiconvex function is convex. -/
theorem StrongQuasiconvexOn.convex (hf : StrongQuasiconvexOn s γ f) : Convex ℝ s := hf.1

/-- `StrongQuasiconvexOn` is antitone in the strong quasiconvexity modulus `γ`. -/
theorem StrongQuasiconvexOn.mono (hγ : γ₁ ≤ γ₂) (hf : StrongQuasiconvexOn s γ₂ f) :
    StrongQuasiconvexOn s γ₁ f :=
  UniformQuasiconvexOn.mono (fun r ↦ by gcongr) hf

/-- `0`-strong quasiconvexity is equivalent to `QuasiconvexOn`. -/
@[simp]
theorem strongQuasiconvexOn_zero : StrongQuasiconvexOn s 0 f ↔ QuasiconvexOn ℝ s f := by
  simp [StrongQuasiconvexOn, ← Pi.zero_def]

/-- Every `γ`-strongly convex function is `γ`-strongly quasiconvex with the same modulus `γ`. -/
theorem StrongConvexOn.strongQuasiconvexOn (hf : StrongConvexOn s γ f) :
    StrongQuasiconvexOn s γ f :=
  UniformConvexOn.uniformQuasiconvexOn hf

/-- Every `γ`-strongly quasiconvex function with `0 ≤ γ` is quasiconvex. -/
theorem StrongQuasiconvexOn.quasiconvexOn (hf : StrongQuasiconvexOn s γ f) (hγ : 0 ≤ γ) :
    QuasiconvexOn ℝ s f :=
  UniformQuasiconvexOn.quasiconvexOn hf fun r ↦ by positivity

/-- Every `γ`-strongly quasiconvex function with `0 < γ` is strictly quasiconvex. -/
theorem StrongQuasiconvexOn.strictQuasiconvexOn (hf : StrongQuasiconvexOn s γ f) (hγ : 0 < γ) :
    StrictQuasiconvexOn ℝ s f :=
  UniformQuasiconvexOn.strictQuasiconvexOn hf fun r hr ↦ by positivity

/-- Every `γ`-strongly quasiconvex function with `0 < γ` has at most one minimizer on `s`. -/
theorem StrongQuasiconvexOn.unique_isMinOn (hf : StrongQuasiconvexOn s γ f) (hγ : 0 < γ)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hminx : IsMinOn f s x) (hminy : IsMinOn f s y) :
    x = y :=
  (hf.strictQuasiconvexOn hγ).unique_isMinOn hx hy hminx hminy

/-- First-order quadratic lower bound for `γ`-strongly quasiconvex functions: if `f` is
`γ`-strongly quasiconvex on `s`, `x, y ∈ s`, `f` is Gâteaux differentiable at `y`, and
`f x ≤ f y`, then `γ / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ f y (y - x)`. -/
theorem StrongQuasiconvexOn.mul_norm_sq_le_gateauxDeriv (hf : StrongQuasiconvexOn s γ f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hdiff : GateauxDifferentiableAt ℝ f y)
    (hfxy : f x ≤ f y) :
    γ / 2 * ‖y - x‖ ^ 2 ≤ gateauxDeriv ℝ f y (y - x) := by
  have hder : HasDerivAt (fun u : ℝ ↦ f (y + u • (y - x))) (gateauxDeriv ℝ f y (y - x)) 0 :=
    hdiff.hasGateauxDerivAt.hasLineDerivAt (y - x)
  have htend_rhs : Tendsto (slope (fun u : ℝ ↦ f (y + u • (y - x))) 0) (𝓝[<] (0 : ℝ))
      (𝓝 (gateauxDeriv ℝ f y (y - x))) :=
    (hasDerivAt_iff_tendsto_slope.mp hder).mono_left (nhdsLT_le_nhdsNE 0)
  have htend_lhs : Tendsto (fun u : ℝ ↦ γ / 2 * (1 + u) * ‖y - x‖ ^ 2) (𝓝[<] (0 : ℝ))
      (𝓝 (γ / 2 * ‖y - x‖ ^ 2)) := by
    have hcont : Continuous (fun u : ℝ ↦ γ / 2 * (1 + u) * ‖y - x‖ ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with u hu
  have ht0 : 0 ≤ 1 + u := by linarith [hu.1]
  have ht1 : 1 + u ≤ 1 := by linarith [hu.2]
  have hpt : y + u • (y - x) = x + (1 + u) • (y - x) := by module
  have hsqc := (strongQuasiconvexOn_iff.mp hf).2 hx hy ht0 ht1
  rw [← hpt, max_eq_right hfxy] at hsqc
  have hdiff_le : f (y + u • (y - x)) - f y ≤ u * (γ / 2 * (1 + u) * ‖y - x‖ ^ 2) := by linarith
  rw [slope_def_field, sub_zero, zero_smul, add_zero]
  have hdiv := div_le_div_of_nonpos_of_le hu.2.le hdiff_le
  rwa [mul_div_cancel_left₀ _ hu.2.ne] at hdiv

end StrongAPI

/-- **Arrow–Enthoven Quasiconvexity Characterization (Gâteaux form)**: for a function `f : E → ℝ`
that is Gâteaux differentiable on an open convex subset `s` of a real normed space `E`, `f` is
quasiconvex on `s` if and only if `0 ≤ gateauxDeriv ℝ f y (y - x)` for all `x, y ∈ s` satisfying
`f x ≤ f y`. -/
theorem quasiconvexOn_iff_gateauxDeriv_nonneg {s : Set E} {f : E → ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : GateauxDifferentiableOn ℝ f s) :
    QuasiconvexOn ℝ s f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → f x ≤ f y → 0 ≤ gateauxDeriv ℝ f y (y - x) := by
  constructor
  · intro hq x hx y hy hfxy
    have hsqc : StrongQuasiconvexOn s 0 f := strongQuasiconvexOn_zero.mpr hq
    have hdiff : GateauxDifferentiableAt ℝ f y :=
      (hs_open.gateauxDifferentiableOn_iff.mp hf) y hy
    simpa using hsqc.mul_norm_sq_le_gateauxDeriv hx hy hdiff hfxy
  · intro hcond
    rw [quasiconvexOn_iff_le_max]
    refine ⟨hs_conv, fun a_pt ha_pt b_pt hb_pt u v hu hv huv ↦ ?_⟩
    have hpt : u • a_pt + v • b_pt = a_pt + v • (b_pt - a_pt) := by
      have hu' : u = 1 - v := by linarith
      rw [hu']; module
    rw [hpt]
    rcases eq_or_lt_of_le hv with rfl | hv0
    · simp
    rcases eq_or_lt_of_le hu with hu0 | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; simp
    have hv1 : v < 1 := by linarith
    by_contra! hgt
    set M : ℝ := max (f a_pt) (f b_pt)
    let g : ℝ → ℝ := fun t ↦ f (a_pt + t • (b_pt - a_pt))
    let g' : ℝ → ℝ := fun t ↦ gateauxDeriv ℝ f (a_pt + t • (b_pt - a_pt)) (b_pt - a_pt)
    have hg_der : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t :=
      fun t ht ↦ hf.hasDerivAt_line hs_open hs_conv ha_pt hb_pt ht
    let S : Set ℝ := {t ∈ Set.Icc 0 v | g t ≤ M}
    have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hv0.le⟩, by simp [g, M]⟩
    have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
    have hS_bdd : BddAbove S := ⟨v, fun _ ht ↦ ht.1.2⟩
    let α : ℝ := sSup S
    have hα0 : 0 ≤ α := le_csSup hS_bdd h0_mem
    have hαv_le : α ≤ v := csSup_le hS_ne fun _ ht ↦ ht.1.2
    have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hαv_le.trans hv1.le⟩
    have hgα_le : g α ≤ M := by
      by_contra! hlt
      have hcont : ContinuousAt g α := (hg_der α hα_Icc).continuousAt
      obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.mem_nhds_iff.mp (hcont.eventually (lt_mem_nhds hlt))
      have hub : ∀ t ∈ S, t ≤ α - δ / 2 := by
        intro t ht
        have ht_le_α : t ≤ α := le_csSup hS_bdd ht
        by_contra! hgt_t
        have hmem_ball : t ∈ Metric.ball α δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le_α)]
          linarith
        exact not_lt_of_ge ht.2 (hball hmem_ball)
      linarith [csSup_le hS_ne hub]
    have hαv : α < v := lt_of_le_of_ne hαv_le fun heq ↦ not_lt_of_ge (heq ▸ hgα_le) hgt
    have hIcc_sub : Set.Icc α v ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hα0 hv1.le
    have hg_cont : ContinuousOn g (Set.Icc α v) :=
      fun t ht ↦ (hg_der t (hIcc_sub ht)).continuousAt.continuousWithinAt
    obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hαv hg_cont
      fun t ht ↦ hg_der t (hIcc_sub (Set.Ioo_subset_Icc_self ht))
    have hc_not_S : c ∉ S := fun hcS ↦ not_lt_of_ge (le_csSup hS_bdd hcS) hc_Ioo.1
    have hc_Icc0v : c ∈ Set.Icc 0 v := ⟨hα0.trans hc_Ioo.1.le, hc_Ioo.2.le⟩
    have hM_lt_gc : M < g c := lt_of_not_ge fun hle ↦ hc_not_S ⟨hc_Icc0v, hle⟩
    have hg'_pos : 0 < g' c := by
      rw [hc_eq]
      exact div_pos (sub_pos.mpr (hgα_le.trans_lt hgt)) (sub_pos.mpr hαv)
    let y : E := a_pt + c • (b_pt - a_pt)
    have hy : y ∈ s := hs_conv.segment_subset ha_pt hb_pt (by
      rw [segment_eq_image']
      exact Set.mem_image_of_mem _ (hIcc_sub (Set.Ioo_subset_Icc_self hc_Ioo)))
    have hfb_le_fy : f b_pt ≤ f y := (le_max_right (f a_pt) (f b_pt)).trans hM_lt_gc.le
    have hnonneg := hcond hb_pt hy hfb_le_fy
    have hyb : y - b_pt = (c - 1) • (b_pt - a_pt) := by
      dsimp [y]; module
    rw [hyb, map_smul, smul_eq_mul] at hnonneg
    have hclt1 : c - 1 < 0 := sub_neg.mpr (hc_Ioo.2.trans hv1)
    nlinarith [mul_neg_of_neg_of_pos hclt1 hg'_pos]

/-- **Arrow–Enthoven Quasiconvexity Characterization (Fréchet form)**: for a function `f : E → ℝ`
that is Fréchet differentiable on an open convex subset `s` of a real normed space `E`, `f` is
quasiconvex on `s` if and only if `0 ≤ fderiv ℝ f y (y - x)` for all `x, y ∈ s` satisfying
`f x ≤ f y`. -/
theorem quasiconvexOn_iff_fderiv_nonneg {s : Set E} {f : E → ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : DifferentiableOn ℝ f s) :
    QuasiconvexOn ℝ s f ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → f x ≤ f y → 0 ≤ fderiv ℝ f y (y - x) := by
  rw [quasiconvexOn_iff_gateauxDeriv_nonneg hs_open hs_conv hf.gateauxDifferentiableOn]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y hy ↦ imp_congr_right fun _ ↦ ?_
  rw [((hf y hy).differentiableAt (hs_open.mem_nhds hy)).gateauxDeriv_eq_fderiv]

end UniformAndStrongQuasiconvex

/-! ### 5. Domain-Authentic Separation Witnesses -/

section Witnesses

/-- **Strict vs. strong quasiconvexity separation witness**: the cubic `t ↦ t ^ 3` is strictly
quasiconvex on `ℝ`, yet fails `StrongQuasiconvexOn Set.univ γ` for every positive modulus `γ > 0`
due to its flat inflection point at `0`. -/
theorem strictQuasiconvexOn_pow_three_not_strongQuasiconvexOn :
    StrictQuasiconvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 3) ∧
      ∀ γ : ℝ, 0 < γ → ¬ StrongQuasiconvexOn Set.univ γ (fun t : ℝ ↦ t ^ 3) := by
  constructor
  · have hmono : StrictMonoOn (fun t : ℝ ↦ t ^ 3) Set.univ := by
      intro x _ y _ hxy
      have hdiff : y ^ 3 - x ^ 3 = (y - x) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2) := by ring
      have hpos : 0 < (x + y / 2) ^ 2 + 3 / 4 * y ^ 2 := by
        by_cases hy0 : y = 0
        · subst hy0; simp [sq_pos_of_ne_zero hxy.ne]
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (mul_pos (by norm_num) (sq_pos_of_ne_zero hy0))
      nlinarith [mul_pos (sub_pos.mpr hxy) hpos]
    exact hmono.strictQuasiconvexOn convex_univ
  · intro γ hγ hsqc
    let r : ℝ := γ / 8
    have hr : 0 < r := by positivity
    have hstep := (strongQuasiconvexOn_iff.mp hsqc).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ r)
      (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hmax : max ((0 : ℝ) ^ 3) (r ^ 3) = r ^ 3 :=
      max_eq_right (by simpa using pow_nonneg hr.le 3)
    rw [hmax] at hstep
    simp only [smul_eq_mul, sub_zero, zero_add, Real.norm_eq_abs, sq_abs] at hstep
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    dsimp [r] at hstep hr2
    nlinarith

/-- **Strong quasiconvexity vs. convexity separation witness**: on the open interval
`Set.Ioo (-1 : ℝ) 1`, the rational saturating penalty `t ↦ t ^ 2 / (1 + t ^ 2)` is
`(1 / 2)`-strongly quasiconvex yet fails `ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)`. -/
theorem strongQuasiconvexOn_div_one_add_sq_not_convexOn :
    StrongQuasiconvexOn (Set.Ioo (-1 : ℝ) 1) (1 / 2) (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2)) ∧
      ¬ ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2)) := by
  constructor
  · rw [strongQuasiconvexOn_iff_segment]
    refine ⟨convex_Ioo (-1) 1, fun x hx y hy z hz hfxy ↦ ?_⟩
    have hz_mem : z ∈ Set.Ioo (-1 : ℝ) 1 := (convex_Ioo (-1) 1).segment_subset hx hy hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, hzt⟩ := hz
    dsimp only at hzt
    have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have hy2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    have hz2 : z ^ 2 < 1 := by nlinarith [hz_mem.1, hz_mem.2]
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have h1z : 0 < 1 + z ^ 2 := by positivity
    have hden_pos : 0 < (1 + y ^ 2) * (1 + z ^ 2) := mul_pos h1y h1z
    have hden_le : (1 + y ^ 2) * (1 + z ^ 2) ≤ 4 := by nlinarith
    have hx_le_y : x ^ 2 ≤ y ^ 2 := by
      have hmul := (div_le_div_iff₀ h1x h1y).mp hfxy
      nlinarith
    have hprod : ‖z - x‖ * ‖y - z‖ = t * (1 - t) * (y - x) ^ 2 := by
      rw [← hzt]
      simpa only [Real.norm_eq_abs, sq_abs] using segment_norm_mul_eq (x := x) (y := y) ht0 ht1
    have hpoly : y ^ 2 - z ^ 2 = t * (1 - t) * (y - x) ^ 2 + (1 - t) * (y ^ 2 - x ^ 2) := by
      rw [← hzt, smul_eq_mul]; ring
    have hnum_ge : t * (1 - t) * (y - x) ^ 2 ≤ y ^ 2 - z ^ 2 := by
      rw [hpoly]; nlinarith [sub_nonneg.mpr ht1, sub_nonneg.mpr hx_le_y]
    have hquad_nonneg : 0 ≤ t * (1 - t) * (y - x) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    have hdiff_eq : y ^ 2 / (1 + y ^ 2) - z ^ 2 / (1 + z ^ 2) =
        (y ^ 2 - z ^ 2) / ((1 + y ^ 2) * (1 + z ^ 2)) := by
      field_simp [h1y.ne', h1z.ne']; ring
    have hfrac : (1 / 2 : ℝ) / 2 * (t * (1 - t) * (y - x) ^ 2) ≤
        (y ^ 2 - z ^ 2) / ((1 + y ^ 2) * (1 + z ^ 2)) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    rw [mul_assoc ((1 / 2 : ℝ) / 2), hprod]
    linarith [hdiff_eq, hfrac]
  · intro hconv
    have hx : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have hy : (9 / 10 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have h2 := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h2
    norm_num at h2

end Witnesses
