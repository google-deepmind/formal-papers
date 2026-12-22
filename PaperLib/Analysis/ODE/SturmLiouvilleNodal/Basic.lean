/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory Sturm–Liouville Equations, Fundamental Solutions, and Wronskian Theory

Foundational theory of regular second-order Sturm–Liouville equations `-y'' + q(x) y = λ y` on
compact intervals `[a, b]` with integrable real potential `q ∈ L¹([a, b])`:

1. **Carathéodory Sturm–Liouville solution predicate (`ODE.IsCaratheodorySLSolOn`)**: coupled
   Volterra integral formulation, equivalence with absolute continuity and directional/a.e.
   derivatives, a.e./`EqOn` congruence, subinterval restriction, adjacent-interval `C¹` gluing
   (`ODE.IsCaratheodorySLSolOn.glue`), `ℝ`-linearity, potential-spectral shift invariance, spatial
   reflection symmetry `x ↦ a + b - x`, and classical `C²([a, b])` equivalence when `q` is
   continuous on `[a, b]` (`a < b`).
2. **Fundamental solutions, Cauchy uniqueness, $L^1$ Grönwall stability, and Wronskian**:
   Carathéodory IVP propagator (`ODE.slIVPSol`, `ODE.slIVPSolDeriv`), canonical sine-like
   (`ODE.slFundamentalS`, `ODE.slFundamentalSDeriv`) and cosine-like (`ODE.slFundamentalC`,
   `ODE.slFundamentalCDeriv`) fundamental solutions, quantitative $L^1$ Grönwall perturbation
   estimates (`ODE.abs_sub_add_abs_sub_le_of_isCaratheodorySLSolOn`, `ODE.norm_slIVPSol_sub_le`),
   two-sided Cauchy uniqueness from any basepoint `x₀ ∈ [a, b]`, zero simplicity, fundamental
   basis expansion, Green–Lagrange Wronskian identity, and `[Nontrivial]` witnesses.

## Main declarations

* `ODE.IsCaratheodorySLSolOn`, `ODE.isCaratheodorySLSolOn_def`, `ODE.isCaratheodorySLSolOn_iff`,
  `ODE.IsCaratheodorySLSolOn.congr`, `ODE.IsCaratheodorySLSolOn.mono_Icc`,
  `ODE.IsCaratheodorySLSolOn.trans`, `ODE.IsCaratheodorySLSolOn.glue`,
  `ODE.IsCaratheodorySLSolOn.zero`, `ODE.IsCaratheodorySLSolOn.add`,
  `ODE.IsCaratheodorySLSolOn.sub`, `ODE.IsCaratheodorySLSolOn.const_mul`,
  `ODE.IsCaratheodorySLSolOn.neg`, `ODE.IsCaratheodorySLSolOn.hasDerivWithinAt_left`,
  `ODE.IsCaratheodorySLSolOn.absolutelyContinuousOnInterval_left`,
  `ODE.IsCaratheodorySLSolOn.absolutelyContinuousOnInterval_right`,
  `ODE.IsCaratheodorySLSolOn.ae_hasDerivAt_right`,
  `ODE.isCaratheodorySLSolOn_iff_absolutelyContinuousOnInterval`,
  `ODE.isCaratheodorySLSolOn_add_const_iff`, `ODE.IsCaratheodorySLSolOn.reverse`,
  `ODE.isCaratheodorySLSolOn_reverse_iff`, `ODE.IsCaratheodorySLSolOn.contDiffOn_two`,
  `ODE.isCaratheodorySLSolOn_iff_contDiffOn_two`.
* `ODE.slIVPSol`, `ODE.slIVPSolDeriv`, `ODE.isCaratheodorySLSolOn_slIVPSol`,
  `ODE.slFundamentalS`, `ODE.slFundamentalSDeriv`, `ODE.isCaratheodorySLSolOn_slFundamentalS`,
  `ODE.slFundamentalC`, `ODE.slFundamentalCDeriv`, `ODE.isCaratheodorySLSolOn_slFundamentalC`,
  `ODE.slIVPSol_add_const`, `ODE.slFundamentalS_add_const`, `ODE.slFundamentalC_add_const`,
  `ODE.abs_sub_add_abs_sub_le_of_isCaratheodorySLSolOn`, `ODE.norm_slIVPSol_sub_le`,
  `ODE.eqOn_of_isCaratheodorySLSolOn`, `ODE.eqOn_zero_of_isCaratheodorySLSolOn`,
  `ODE.deriv_ne_zero_of_eq_zero_of_isCaratheodorySLSolOn`, `ODE.eq_linear_comb_slFundamental`,
  `ODE.green_lagrange_wronskian`, `ODE.wronskian_eq_of_isCaratheodorySLSolOn`,
  `ODE.wronskian_slFundamentalC_slFundamentalS`.
* `ODE.isCaratheodorySLSolOn_step_and_not_contDiffOn_two`,
  `ODE.not_isCaratheodorySLSolOn_const_one`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace ODE

section Helpers

private lemma measurePreserving_sub_left_Icc (a b : ℝ) :
    MeasurePreserving (fun s ↦ a + b - s)
      (volume.restrict (Icc a b)) (volume.restrict (Icc a b)) := by
  have hpre : (fun s ↦ a + b - s) ⁻¹' Icc a b = Icc a b := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)).restrict_preimage
    (s := Icc a b) measurableSet_Icc
  rwa [hpre] at hmp

private lemma mapsTo_sub_left_Icc' (a b : ℝ) :
    MapsTo (fun r ↦ a + b - r) (Icc a b) (Icc a b) :=
  fun _ hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩

private lemma integrableOn_mul_continuousOn_Icc {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_of_integrableOn_sub {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : IntervalIntegrable g volume c d := by
  rcases le_total c d with hcd | hdc
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hg.mono_set (Icc_subset_Icc hc.1 hd.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hdc).mpr
      (hg.mono_set (Icc_subset_Icc hd.1 hc.2))).symm

private lemma hasDerivWithinAt_primitive_Icc {g : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ t in a..u, g t) (g x) (Icc a b) x := by
  have : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_of_integrableOn_sub hg.integrableOn_Icc (left_mem_Icc.mpr hab) hx)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)

private lemma integrableOn_add_const_iff_Icc {q : ℝ → ℝ} {a b : ℝ} (c : ℝ) :
    IntegrableOn (fun x ↦ q x + c) (Icc a b) ↔ IntegrableOn q (Icc a b) := by
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  exact ⟨fun h ↦ (h.sub hc_int).congr_fun (fun x _ ↦ add_sub_cancel_right (q x) c)
    measurableSet_Icc, fun h ↦ h.add hc_int⟩

end Helpers

/-! ### 1. Carathéodory Sturm–Liouville Solution Predicate -/

section SolutionPredicate

/-- A pair of real functions `(y, y')` is a **Carathéodory Sturm–Liouville solution** of
`-y'' + q(x) y = lam * y` on `[a, b]` if `a ≤ b`, `q` is integrable on `Icc a b`, `y` and `y'` are
continuous on `Icc a b`, and `y`, `y'` satisfy the coupled Volterra system on `Icc a b`. -/
@[expose] def IsCaratheodorySLSolOn (q : ℝ → ℝ) (lam a b : ℝ) (y y' : ℝ → ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn q (Icc a b) ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
    (∀ x ∈ Icc a b, y x = y a + ∫ t in a..x, y' t) ∧
    (∀ x ∈ Icc a b, y' x = y' a + ∫ t in a..x, (q t - lam) * y t)

/-- Definitional unfolding of `ODE.IsCaratheodorySLSolOn`. -/
theorem isCaratheodorySLSolOn_def (q : ℝ → ℝ) (lam a b : ℝ) (y y' : ℝ → ℝ) :
    IsCaratheodorySLSolOn q lam a b y y' =
      (a ≤ b ∧ IntegrableOn q (Icc a b) ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        (∀ x ∈ Icc a b, y x = y a + ∫ t in a..x, y' t) ∧
        (∀ x ∈ Icc a b, y' x = y' a + ∫ t in a..x, (q t - lam) * y t)) := rfl

@[simp, grind =]
theorem isCaratheodorySLSolOn_iff (q : ℝ → ℝ) (lam a b : ℝ) (y y' : ℝ → ℝ) :
    IsCaratheodorySLSolOn q lam a b y y' ↔
      a ≤ b ∧ IntegrableOn q (Icc a b) ∧ ContinuousOn y (Icc a b) ∧ ContinuousOn y' (Icc a b) ∧
        (∀ x ∈ Icc a b, y x = y a + ∫ t in a..x, y' t) ∧
        (∀ x ∈ Icc a b, y' x = y' a + ∫ t in a..x, (q t - lam) * y t) := Iff.rfl

section Accessors

variable {q : ℝ → ℝ} {lam a b : ℝ} {y y' : ℝ → ℝ}

/-- Endpoint ordering `a ≤ b` from `ODE.IsCaratheodorySLSolOn`. -/
theorem IsCaratheodorySLSolOn.le (h : IsCaratheodorySLSolOn q lam a b y y') : a ≤ b := h.1

/-- Integrability of the potential `q` on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.integrableOn_potential (h : IsCaratheodorySLSolOn q lam a b y y') :
    IntegrableOn q (Icc a b) := h.2.1

/-- Continuity of `y` on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.continuousOn_left (h : IsCaratheodorySLSolOn q lam a b y y') :
    ContinuousOn y (Icc a b) := h.2.2.1

/-- Continuity of `y'` on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.continuousOn_right (h : IsCaratheodorySLSolOn q lam a b y y') :
    ContinuousOn y' (Icc a b) := h.2.2.2.1

/-- First Volterra integral equation `y x = y a + ∫ t in a..x, y' t` on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.eq_add_intervalIntegral_left
    (h : IsCaratheodorySLSolOn q lam a b y y') (x : ℝ) (hx : x ∈ Icc a b) :
    y x = y a + ∫ t in a..x, y' t := h.2.2.2.2.1 x hx

/-- Second Volterra integral equation `y' x = y' a + ∫ t in a..x, (q t - lam) * y t` on
`Icc a b`. -/
theorem IsCaratheodorySLSolOn.eq_add_intervalIntegral_right
    (h : IsCaratheodorySLSolOn q lam a b y y') (x : ℝ) (hx : x ∈ Icc a b) :
    y' x = y' a + ∫ t in a..x, (q t - lam) * y t := h.2.2.2.2.2 x hx

/-- Integrability of `t ↦ q t - lam` on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.integrableOn_potential_sub
    (h : IsCaratheodorySLSolOn q lam a b y y') : IntegrableOn (fun t ↦ q t - lam) (Icc a b) :=
  h.integrableOn_potential.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))

/-- Integrability of `t ↦ (q t - lam) * y t` on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.integrableOn_rhs (h : IsCaratheodorySLSolOn q lam a b y y') :
    IntegrableOn (fun t ↦ (q t - lam) * y t) (Icc a b) :=
  integrableOn_mul_continuousOn_Icc h.integrableOn_potential_sub h.continuousOn_left

/-- Congruence of `ODE.IsCaratheodorySLSolOn` under a.e. equality of `q` and `EqOn` of `(y, y')`. -/
theorem IsCaratheodorySLSolOn.congr {q₂ y₂ y₂' : ℝ → ℝ}
    (h : IsCaratheodorySLSolOn q lam a b y y') (hq : q =ᵐ[volume.restrict (Icc a b)] q₂)
    (hy : EqOn y y₂ (Icc a b)) (hy' : EqOn y' y₂' (Icc a b)) :
    IsCaratheodorySLSolOn q₂ lam a b y₂ y₂' := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.le
  refine ⟨h.le, h.integrableOn_potential.congr hq, h.continuousOn_left.congr hy.symm,
    h.continuousOn_right.congr hy'.symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hy hx, ← hy ha, h.eq_add_intervalIntegral_left x hx]
    exact congrArg (y a + ·) (intervalIntegral.integral_congr fun t ht ↦
      hy' ⟨(uIcc_of_le hx.1 ▸ ht).1, (uIcc_of_le hx.1 ▸ ht).2.trans hx.2⟩)
  · rw [← hy' hx, ← hy' ha, h.eq_add_intervalIntegral_right x hx]
    refine congrArg (y' a + ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hq] with t ht htx
    have htb : t ∈ Icc a b := ⟨(uIoc_of_le hx.1 ▸ htx).1.le, (uIoc_of_le hx.1 ▸ htx).2.trans hx.2⟩
    rw [ht htb, hy htb]

/-- Two-point interval-integral relation `y x₂ - y x₁ = ∫ t in x₁..x₂, y' t` on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.sub_eq_intervalIntegral_left
    (h : IsCaratheodorySLSolOn q lam a b y y') {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) : y x₂ - y x₁ = ∫ t in x₁..x₂, y' t := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.le
  rw [h.eq_add_intervalIntegral_left x₂ hx₂, h.eq_add_intervalIntegral_left x₁ hx₁,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_sub h.continuousOn_right.integrableOn_Icc ha hx₁)
      (intervalIntegrable_of_integrableOn_sub h.continuousOn_right.integrableOn_Icc hx₁ hx₂)]
  ring

/-- Two-point interval-integral relation `y' x₂ - y' x₁ = ∫ t in x₁..x₂, (q t - lam) * y t`. -/
theorem IsCaratheodorySLSolOn.sub_eq_intervalIntegral_right
    (h : IsCaratheodorySLSolOn q lam a b y y') {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) :
    y' x₂ - y' x₁ = ∫ t in x₁..x₂, (q t - lam) * y t := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.le
  rw [h.eq_add_intervalIntegral_right x₂ hx₂, h.eq_add_intervalIntegral_right x₁ hx₁,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_sub h.integrableOn_rhs ha hx₁)
      (intervalIntegrable_of_integrableOn_sub h.integrableOn_rhs hx₁ hx₂)]
  ring

/-- Subinterval restriction of `ODE.IsCaratheodorySLSolOn` from `[a, b]` to `[c, d] ⊆ [a, b]`. -/
theorem IsCaratheodorySLSolOn.mono_Icc (h : IsCaratheodorySLSolOn q lam a b y y')
    {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsCaratheodorySLSolOn q lam c d y y' := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hc : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
  refine ⟨hcd, h.integrableOn_potential.mono_set hsub, h.continuousOn_left.mono hsub,
    h.continuousOn_right.mono hsub, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · linarith [h.sub_eq_intervalIntegral_left hc (hsub hx)]
  · linarith [h.sub_eq_intervalIntegral_right hc (hsub hx)]

/-- Concatenation of `ODE.IsCaratheodorySLSolOn` for `(y, y')` across `[a, c]` and `[c, b]`. -/
theorem IsCaratheodorySLSolOn.trans {c : ℝ}
    (h₁ : IsCaratheodorySLSolOn q lam a c y y') (h₂ : IsCaratheodorySLSolOn q lam c b y y') :
    IsCaratheodorySLSolOn q lam a b y y' := by
  have hab : a ≤ b := h₁.le.trans h₂.le
  have hunion : Icc a c ∪ Icc c b = Icc a b := by
    ext x; simp only [mem_union, mem_Icc]
    exact ⟨fun hx ↦ hx.elim (fun h ↦ ⟨h.1, h.2.trans h₂.le⟩) (fun h ↦ ⟨h₁.le.trans h.1, h.2⟩),
      fun hx ↦ (le_total x c).imp (fun hxc ↦ ⟨hx.1, hxc⟩) (fun hcx ↦ ⟨hcx, hx.2⟩)⟩
  have hq : IntegrableOn q (Icc a b) :=
    hunion ▸ h₁.integrableOn_potential.union h₂.integrableOn_potential
  have hy : ContinuousOn y (Icc a b) :=
    hunion ▸ (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
      ⟨h₁.continuousOn_left, h₂.continuousOn_left⟩
  have hy' : ContinuousOn y' (Icc a b) :=
    hunion ▸ (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
      ⟨h₁.continuousOn_right, h₂.continuousOn_right⟩
  have hrhs : IntegrableOn (fun t ↦ (q t - lam) * y t) (Icc a b) :=
    integrableOn_mul_continuousOn_Icc
      (hq.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))) hy
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hc : c ∈ Icc a b := ⟨h₁.le, h₂.le⟩
  refine ⟨hab, hq, hy, hy', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_total x c with hxc | hcx
    · exact h₁.eq_add_intervalIntegral_left x ⟨hx.1, hxc⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrableOn_sub hy'.integrableOn_Icc ha hc)
        (intervalIntegrable_of_integrableOn_sub hy'.integrableOn_Icc hc hx), ← add_assoc,
        ← h₁.eq_add_intervalIntegral_left c ⟨h₁.le, le_rfl⟩,
        h₂.eq_add_intervalIntegral_left x ⟨hcx, hx.2⟩]
  · rcases le_total x c with hxc | hcx
    · exact h₁.eq_add_intervalIntegral_right x ⟨hx.1, hxc⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrableOn_sub hrhs ha hc)
        (intervalIntegrable_of_integrableOn_sub hrhs hc hx), ← add_assoc,
        ← h₁.eq_add_intervalIntegral_right c ⟨h₁.le, le_rfl⟩,
        h₂.eq_add_intervalIntegral_right x ⟨hcx, hx.2⟩]

/-- **Adjacent-interval `C¹` gluing of Carathéodory Sturm–Liouville solutions**: if `(y₁, y₁')`
solves `(q, lam)` on `[a, c]` and `(y₂, y₂')` solves `(q, lam)` on `[c, b]` with `y₁ c = y₂ c` and
`y₁' c = y₂' c`, then the glued pair solves `(q, lam)` on `[a, b]`. -/
theorem IsCaratheodorySLSolOn.glue {c : ℝ} {y₁ y₁' y₂ y₂' : ℝ → ℝ}
    (h₁ : IsCaratheodorySLSolOn q lam a c y₁ y₁') (h₂ : IsCaratheodorySLSolOn q lam c b y₂ y₂')
    (hyc : y₁ c = y₂ c) (hy'c : y₁' c = y₂' c) :
    IsCaratheodorySLSolOn q lam a b
      (fun x ↦ if x ≤ c then y₁ x else y₂ x) (fun x ↦ if x ≤ c then y₁' x else y₂' x) := by
  refine (h₁.congr EventuallyEq.rfl
    (fun x hx ↦ by split_ifs with hxc <;> [rfl; exact absurd hx.2 hxc])
    (fun x hx ↦ by split_ifs with hxc <;> [rfl; exact absurd hx.2 hxc])).trans
    (h₂.congr EventuallyEq.rfl (fun x hx ↦ ?_) (fun x hx ↦ ?_))
  · split_ifs with hxc
    · obtain rfl : x = c := le_antisymm hxc hx.1; exact hyc.symm
    · rfl
  · split_ifs with hxc
    · obtain rfl : x = c := le_antisymm hxc hx.1; exact hy'c.symm
    · rfl

/-- The zero pair `(0, 0)` solves `ODE.IsCaratheodorySLSolOn` when `a ≤ b` and `q` is integrable. -/
theorem IsCaratheodorySLSolOn.zero (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) :
    IsCaratheodorySLSolOn q lam a b 0 0 :=
  ⟨hab, hq, continuousOn_const, continuousOn_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scalar multiplication of a Carathéodory Sturm–Liouville solution by `c : ℝ`. -/
theorem IsCaratheodorySLSolOn.const_mul (h : IsCaratheodorySLSolOn q lam a b y y') (c : ℝ) :
    IsCaratheodorySLSolOn q lam a b (fun x ↦ c * y x) (fun x ↦ c * y' x) := by
  refine ⟨h.le, h.integrableOn_potential, continuousOn_const.mul h.continuousOn_left,
    continuousOn_const.mul h.continuousOn_right, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only; rw [intervalIntegral.integral_const_mul, h.eq_add_intervalIntegral_left x hx]; ring
  · dsimp only
    have hmul : (fun t ↦ (q t - lam) * (c * y t)) = fun t ↦ c * ((q t - lam) * y t) := by
      ext t; ring
    rw [hmul, intervalIntegral.integral_const_mul, h.eq_add_intervalIntegral_right x hx]; ring

/-- Negation of a Carathéodory Sturm–Liouville solution. -/
theorem IsCaratheodorySLSolOn.neg (h : IsCaratheodorySLSolOn q lam a b y y') :
    IsCaratheodorySLSolOn q lam a b (fun x ↦ -y x) (fun x ↦ -y' x) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Pointwise sum of two Carathéodory Sturm–Liouville solutions for `(q, lam)` on `[a, b]`. -/
theorem IsCaratheodorySLSolOn.add {y₁ y₁' y₂ y₂' : ℝ → ℝ}
    (h₁ : IsCaratheodorySLSolOn q lam a b y₁ y₁') (h₂ : IsCaratheodorySLSolOn q lam a b y₂ y₂') :
    IsCaratheodorySLSolOn q lam a b (fun x ↦ y₁ x + y₂ x) (fun x ↦ y₁' x + y₂' x) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h₁.le
  refine ⟨h₁.le, h₁.integrableOn_potential, h₁.continuousOn_left.add h₂.continuousOn_left,
    h₁.continuousOn_right.add h₂.continuousOn_right, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [intervalIntegral.integral_add
        (intervalIntegrable_of_integrableOn_sub h₁.continuousOn_right.integrableOn_Icc ha hx)
        (intervalIntegrable_of_integrableOn_sub h₂.continuousOn_right.integrableOn_Icc ha hx),
      h₁.eq_add_intervalIntegral_left x hx, h₂.eq_add_intervalIntegral_left x hx]; ring
  · dsimp only
    have hadd : (fun t ↦ (q t - lam) * (y₁ t + y₂ t)) =
        fun t ↦ (q t - lam) * y₁ t + (q t - lam) * y₂ t := by ext t; ring
    rw [hadd, intervalIntegral.integral_add
        (intervalIntegrable_of_integrableOn_sub h₁.integrableOn_rhs ha hx)
        (intervalIntegrable_of_integrableOn_sub h₂.integrableOn_rhs ha hx),
      h₁.eq_add_intervalIntegral_right x hx, h₂.eq_add_intervalIntegral_right x hx]; ring

/-- Pointwise difference of two Carathéodory Sturm–Liouville solutions on `[a, b]`. -/
theorem IsCaratheodorySLSolOn.sub {y₁ y₁' y₂ y₂' : ℝ → ℝ}
    (h₁ : IsCaratheodorySLSolOn q lam a b y₁ y₁') (h₂ : IsCaratheodorySLSolOn q lam a b y₂ y₂') :
    IsCaratheodorySLSolOn q lam a b (fun x ↦ y₁ x - y₂ x) (fun x ↦ y₁' x - y₂' x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- **Everywhere directional differentiability of `y`** on `Icc a b`. -/
theorem IsCaratheodorySLSolOn.hasDerivWithinAt_left
    (h : IsCaratheodorySLSolOn q lam a b y y') {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt y (y' x) (Icc a b) x :=
  ((hasDerivWithinAt_primitive_Icc h.le h.continuousOn_right hx).const_add (y a)).congr
    (fun u hu ↦ h.eq_add_intervalIntegral_left u hu) (h.eq_add_intervalIntegral_left x hx)

/-- Absolute continuity of `y` on `[a, b]`. -/
theorem IsCaratheodorySLSolOn.absolutelyContinuousOnInterval_left
    (h : IsCaratheodorySLSolOn q lam a b y y') : AbsolutelyContinuousOnInterval y a b :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    h.continuousOn_right.integrableOn_Icc).mpr h.eq_add_intervalIntegral_left).1

/-- Almost-everywhere differentiability `HasDerivAt y (y' x) x` on `[a, b]`. -/
theorem IsCaratheodorySLSolOn.ae_hasDerivAt_left (h : IsCaratheodorySLSolOn q lam a b y y') :
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt y (y' x) x :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    h.continuousOn_right.integrableOn_Icc).mpr h.eq_add_intervalIntegral_left).2

/-- Absolute continuity of `y'` on `[a, b]`. -/
theorem IsCaratheodorySLSolOn.absolutelyContinuousOnInterval_right
    (h : IsCaratheodorySLSolOn q lam a b y y') : AbsolutelyContinuousOnInterval y' a b :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    h.integrableOn_rhs).mpr h.eq_add_intervalIntegral_right).1

/-- Almost-everywhere differential equation `HasDerivAt y' ((q x - lam) * y x) x` on `[a, b]`. -/
theorem IsCaratheodorySLSolOn.ae_hasDerivAt_right (h : IsCaratheodorySLSolOn q lam a b y y') :
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt y' ((q x - lam) * y x) x :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    h.integrableOn_rhs).mpr h.eq_add_intervalIntegral_right).2

/-- **AC-and-derivative characterization of `ODE.IsCaratheodorySLSolOn`**. -/
theorem isCaratheodorySLSolOn_iff_absolutelyContinuousOnInterval :
    IsCaratheodorySLSolOn q lam a b y y' ↔
      a ≤ b ∧ IntegrableOn q (Icc a b) ∧
        AbsolutelyContinuousOnInterval y a b ∧ AbsolutelyContinuousOnInterval y' a b ∧
        (∀ x ∈ Icc a b, HasDerivWithinAt y (y' x) (Icc a b) x) ∧
        (∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt y' ((q x - lam) * y x) x) := by
  refine ⟨fun h ↦ ⟨h.le, h.integrableOn_potential, h.absolutelyContinuousOnInterval_left,
    h.absolutelyContinuousOnInterval_right, fun _ hx ↦ h.hasDerivWithinAt_left hx,
    h.ae_hasDerivAt_right⟩, fun ⟨hab, hq, hy_ac, hy'_ac, hy_d, hy'_d⟩ ↦ ?_⟩
  have hy_cont : ContinuousOn y (Icc a b) := uIcc_of_le hab ▸ hy_ac.continuousOn
  have hy'_cont : ContinuousOn y' (Icc a b) := uIcc_of_le hab ▸ hy'_ac.continuousOn
  have hae_y : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt y (y' x) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hne_a, hne_b] with x hxa hxb hx
    exact (hy_d x hx).hasDerivAt (Icc_mem_nhds (hx.1.lt_of_ne' hxa) (hx.2.lt_of_ne hxb))
  exact ⟨hab, hq, hy_cont, hy'_cont,
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hy'_cont.integrableOn_Icc).mp ⟨hy_ac, hae_y⟩,
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      (integrableOn_mul_continuousOn_Icc
        (hq.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))) hy_cont)).mp ⟨hy'_ac, hy'_d⟩⟩

/-- **Shift invariance**: adding `c : ℝ` to both `q` and `lam` preserves `IsCaratheodorySLSolOn`. -/
theorem isCaratheodorySLSolOn_add_const_iff (c : ℝ) :
    IsCaratheodorySLSolOn (fun x ↦ q x + c) (lam + c) a b y y' ↔
      IsCaratheodorySLSolOn q lam a b y y' := by
  simp only [isCaratheodorySLSolOn_iff, integrableOn_add_const_iff_Icc c, add_sub_add_right_eq_sub]

/-- **Spatial reflection / time-reversal symmetry** `x ↦ a + b - x`. -/
theorem IsCaratheodorySLSolOn.reverse (h : IsCaratheodorySLSolOn q lam a b y y') :
    IsCaratheodorySLSolOn (fun x ↦ q (a + b - x)) lam a b
      (fun x ↦ y (a + b - x)) (fun x ↦ -y' (a + b - x)) := by
  have hmap := mapsTo_sub_left_Icc' a b
  have hmp := measurePreserving_sub_left_Icc a b
  have hb : b ∈ Icc a b := right_mem_Icc.mpr h.le
  refine ⟨h.le, hmp.integrable_comp_of_integrable h.integrableOn_potential,
    h.continuousOn_left.comp (continuous_const.sub continuous_id).continuousOn hmap,
    (h.continuousOn_right.comp (continuous_const.sub continuous_id).continuousOn hmap).neg,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    have hcomp : (∫ t in a..x, -y' (a + b - t)) = -∫ s in (a + b - x)..b, y' s := by
      rw [intervalIntegral.integral_neg]; congr 1
      simpa only [add_sub_cancel_left] using
        intervalIntegral.integral_comp_sub_left y' (a + b) (a := a) (b := x)
    rw [hcomp, add_sub_cancel_left, ← h.sub_eq_intervalIntegral_left (hmap hx) hb]; ring
  · dsimp only
    have hcomp : (∫ t in a..x, (q (a + b - t) - lam) * y (a + b - t)) =
        ∫ s in (a + b - x)..b, (q s - lam) * y s := by
      simpa only [add_sub_cancel_left] using
        intervalIntegral.integral_comp_sub_left (fun s ↦ (q s - lam) * y s) (a + b)
          (a := a) (b := x)
    rw [hcomp, add_sub_cancel_left, ← h.sub_eq_intervalIntegral_right (hmap hx) hb]; ring

/-- Bidirectional time-reversal characterization of `ODE.IsCaratheodorySLSolOn`. -/
theorem isCaratheodorySLSolOn_reverse_iff :
    IsCaratheodorySLSolOn (fun x ↦ q (a + b - x)) lam a b
      (fun x ↦ y (a + b - x)) (fun x ↦ -y' (a + b - x)) ↔
      IsCaratheodorySLSolOn q lam a b y y' :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel, neg_neg] using h.reverse, IsCaratheodorySLSolOn.reverse⟩

/-- Everywhere directional differentiability of `y'` within `Icc a b` when `q` is continuous. -/
theorem IsCaratheodorySLSolOn.hasDerivWithinAt_right_of_continuousOn
    (h : IsCaratheodorySLSolOn q lam a b y y') (hq_cont : ContinuousOn q (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) : HasDerivWithinAt y' ((q x - lam) * y x) (Icc a b) x :=
  ((hasDerivWithinAt_primitive_Icc h.le
    ((hq_cont.sub (continuousOn_const (c := lam))).mul h.continuousOn_left)
    hx).const_add (y' a)).congr
    (fun u hu ↦ h.eq_add_intervalIntegral_right u hu) (h.eq_add_intervalIntegral_right x hx)

/-- **Classical `C²([a, b])` regularity upgrade** when `a < b` and `q` is continuous on
`Icc a b`. -/
theorem IsCaratheodorySLSolOn.contDiffOn_two (h : IsCaratheodorySLSolOn q lam a b y y')
    (hab : a < b) (hq_cont : ContinuousOn q (Icc a b)) : ContDiffOn ℝ 2 y (Icc a b) := by
  have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hrhs_cont : ContinuousOn (fun x ↦ (q x - lam) * y x) (Icc a b) :=
    (hq_cont.sub (continuousOn_const (c := lam))).mul h.continuousOn_left
  have hy'_c1 : ContDiffOn ℝ 1 y' (Icc a b) :=
    (contDiffOn_one_iff_derivWithin hs).mpr
      ⟨fun _ hx ↦ (h.hasDerivWithinAt_right_of_continuousOn hq_cont hx).differentiableWithinAt,
        hrhs_cont.congr fun x hx ↦
          (h.hasDerivWithinAt_right_of_continuousOn hq_cont hx).derivWithin (hs x hx)⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
  exact ⟨fun _ hx ↦ (h.hasDerivWithinAt_left hx).differentiableWithinAt, fun hω ↦ by simp at hω,
    hy'_c1.congr fun x hx ↦ (h.hasDerivWithinAt_left hx).derivWithin (hs x hx)⟩

/-- **Classical `C²([a, b])` equivalence for continuous potentials** (`a < b`). -/
theorem isCaratheodorySLSolOn_iff_contDiffOn_two
    (hab : a < b) (hq_cont : ContinuousOn q (Icc a b)) :
    IsCaratheodorySLSolOn q lam a b y y' ↔
      ContDiffOn ℝ 2 y (Icc a b) ∧
        (∀ x ∈ Icc a b, derivWithin y (Icc a b) x = y' x) ∧
        (∀ x ∈ Icc a b, derivWithin y' (Icc a b) x = (q x - lam) * y x) := by
  have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨fun h ↦ ⟨h.contDiffOn_two hab hq_cont,
    fun x hx ↦ (h.hasDerivWithinAt_left hx).derivWithin (hs x hx),
    fun x hx ↦ (h.hasDerivWithinAt_right_of_continuousOn hq_cont hx).derivWithin (hs x hx)⟩, ?_⟩
  rintro ⟨hy_c2, hy_d1, hy_d2⟩
  have hy_split := hy_c2
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hs] at hy_split
  have hy'_c1 : ContDiffOn ℝ 1 y' (Icc a b) := hy_split.2.2.congr fun x hx ↦ (hy_d1 x hx).symm
  have hy'_diff : DifferentiableOn ℝ y' (Icc a b) :=
    ((contDiffOn_one_iff_derivWithin hs).mp hy'_c1).1
  have hy_cont : ContinuousOn y (Icc a b) := hy_split.1.continuousOn
  have hy'_cont : ContinuousOn y' (Icc a b) := hy'_c1.continuousOn
  have hrhs_cont : ContinuousOn (fun t ↦ (q t - lam) * y t) (Icc a b) :=
    (hq_cont.sub (continuousOn_const (c := lam))).mul hy_cont
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  refine ⟨hab.le, hq_cont.integrableOn_Icc, hy_cont, hy'_cont, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hy_cont.mono (Icc_subset_Icc_right hx.2))
      (fun t ht ↦ (hy_d1 t ⟨ht.1.le, ht.2.le.trans hx.2⟩ ▸
        (hy_split.1 t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
      (intervalIntegrable_of_integrableOn_sub hy'_cont.integrableOn_Icc ha hx)]
  · linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hy'_cont.mono (Icc_subset_Icc_right hx.2))
      (fun t ht ↦ (hy_d2 t ⟨ht.1.le, ht.2.le.trans hx.2⟩ ▸
        (hy'_diff t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
      (intervalIntegrable_of_integrableOn_sub hrhs_cont.integrableOn_Icc ha hx)]

end Accessors

end SolutionPredicate

/-! ### 2. Fundamental Solutions, Cauchy Uniqueness, $L^1$ Stability, and Green–Lagrange Identity -/

section FundamentalAndUniqueness

private def slPlanarField (q : ℝ → ℝ) (lam : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, (q t - lam) * z.1)

private lemma isCaratheodoryLipschitzOn_slPlanarField {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    IsCaratheodoryLipschitzOn (slPlanarField q lam) a b (fun t ↦ 1 + |q t - lam|) := by
  have hsub : IntegrableOn (fun t ↦ q t - lam) (Icc a b) :=
    hq.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine ⟨hab, h1.add hsub.norm, Eventually.of_forall fun t ↦ by positivity,
    fun z ↦ aestronglyMeasurable_const.prodMk (hsub.aestronglyMeasurable.mul_const z.1),
    by simp [slPlanarField], Eventually.of_forall fun t z w ↦ ?_⟩
  simp only [slPlanarField, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
    ← mul_sub, abs_mul]
  exact max_le
    ((le_max_right _ _).trans ((one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (q t - lam)]) (by positivity))))
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

private noncomputable def slIVPPair (q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) : ℝ → ℝ × ℝ := by
  classical
  exact if h : a ≤ b ∧ IntegrableOn q (Icc a b) then
    (isCaratheodoryLipschitzOn_slPlanarField h.1 h.2 lam).forwardSol (y₀, v₀)
  else fun _ ↦ (y₀, v₀)

private lemma forwardSol_congr_planar {a b y₀ v₀ : ℝ}
    {f₁ f₂ : ℝ → ℝ × ℝ → ℝ × ℝ} {k₁ k₂ : ℝ → ℝ} (hf : f₁ = f₂) (hk : k₁ = k₂)
    (h₁ : IsCaratheodoryLipschitzOn f₁ a b k₁) (h₂ : IsCaratheodoryLipschitzOn f₂ a b k₂) :
    h₁.forwardSol (y₀, v₀) = h₂.forwardSol (y₀, v₀) := by subst hf; subst hk; rfl

private lemma slIVPPair_add_const (q : ℝ → ℝ) (lam c a b y₀ v₀ : ℝ) :
    slIVPPair (fun x ↦ q x + c) (lam + c) a b y₀ v₀ = slIVPPair q lam a b y₀ v₀ := by
  classical
  have hfield : slPlanarField (fun x ↦ q x + c) (lam + c) = slPlanarField q lam := by
    ext t z <;> simp [slPlanarField, add_sub_add_right_eq_sub]
  have hbnd : (fun t ↦ 1 + |(q t + c) - (lam + c)|) = fun t ↦ 1 + |q t - lam| := by
    ext t; simp [add_sub_add_right_eq_sub]
  simp only [slIVPPair]; split_ifs with h₁ h₂ h₂
  · exact forwardSol_congr_planar hfield hbnd _ _
  · exact absurd ⟨h₁.1, (integrableOn_add_const_iff_Icc c).mp h₁.2⟩ h₂
  · exact absurd ⟨h₂.1, (integrableOn_add_const_iff_Icc c).mpr h₂.2⟩ h₁
  · rfl

/-- First component `y` of the global Carathéodory Sturm–Liouville IVP solution on `[a, b]` with
initial data `(y(a), y'(a)) = (y₀, v₀)` (defaulting to `y₀` outside valid domain hypotheses). -/
noncomputable def slIVPSol (q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) : ℝ → ℝ :=
  fun x ↦ (slIVPPair q lam a b y₀ v₀ x).1

/-- Derivative component `y'` of `ODE.slIVPSol` with `(y(a), y'(a)) = (y₀, v₀)` (defaulting to `v₀`
outside valid domain hypotheses). -/
noncomputable def slIVPSolDeriv (q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) : ℝ → ℝ :=
  fun x ↦ (slIVPPair q lam a b y₀ v₀ x).2

@[simp, grind =] theorem slIVPSol_initial (q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) :
    slIVPSol q lam a b y₀ v₀ a = y₀ := by
  classical simp only [slIVPSol, slIVPPair]; split_ifs with h <;>
    [simp [IsCaratheodoryLipschitzOn.forwardSol_initial]; rfl]

@[simp, grind =] theorem slIVPSolDeriv_initial (q : ℝ → ℝ) (lam a b y₀ v₀ : ℝ) :
    slIVPSolDeriv q lam a b y₀ v₀ a = v₀ := by
  classical simp only [slIVPSolDeriv, slIVPPair]; split_ifs with h <;>
    [simp [IsCaratheodoryLipschitzOn.forwardSol_initial]; rfl]

/-- Potential-spectral shift invariance of `ODE.slIVPSol`. -/
@[simp] theorem slIVPSol_add_const (q : ℝ → ℝ) (lam c a b y₀ v₀ : ℝ) :
    slIVPSol (fun x ↦ q x + c) (lam + c) a b y₀ v₀ = slIVPSol q lam a b y₀ v₀ := by
  ext x; simp only [slIVPSol, slIVPPair_add_const]

/-- Potential-spectral shift invariance of `ODE.slIVPSolDeriv`. -/
@[simp] theorem slIVPSolDeriv_add_const (q : ℝ → ℝ) (lam c a b y₀ v₀ : ℝ) :
    slIVPSolDeriv (fun x ↦ q x + c) (lam + c) a b y₀ v₀ = slIVPSolDeriv q lam a b y₀ v₀ := by
  ext x; simp only [slIVPSolDeriv, slIVPPair_add_const]

/-- **Existence of Carathéodory Sturm–Liouville IVP solutions** on `[a, b]`. -/
theorem isCaratheodorySLSolOn_slIVPSol {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam y₀ v₀ : ℝ) :
    IsCaratheodorySLSolOn q lam a b
      (slIVPSol q lam a b y₀ v₀) (slIVPSolDeriv q lam a b y₀ v₀) := by
  classical
  let hf := isCaratheodoryLipschitzOn_slPlanarField hab hq lam
  let Z := hf.forwardSol (y₀, v₀)
  have hpair : slIVPPair q lam a b y₀ v₀ = Z := by
    simp only [slIVPPair, Z]; split_ifs with h <;> [rfl; exact absurd ⟨hab, hq⟩ h]
  have hZ_cont : ContinuousOn Z (Icc a b) := hf.continuousOn_forwardSol (y₀, v₀)
  have hZ_int : IntegrableOn (fun s ↦ slPlanarField q lam s (Z s)) (Icc a b) :=
    hf.integrableOn_comp hZ_cont
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  refine ⟨hab, hq, continuous_fst.comp_continuousOn (hpair ▸ hZ_cont),
    continuous_snd.comp_continuousOn (hpair ▸ hZ_cont), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hi := intervalIntegrable_of_integrableOn_sub hZ_int ha hx
    have heq := congrArg (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (hf.forwardSol_eq_add_intervalIntegral (y₀, v₀) x hx)
    change (ContinuousLinearMap.fst ℝ ℝ ℝ) (Z x) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ) ((y₀, v₀) + ∫ s in a..x, slPlanarField q lam s (Z s)) at heq
    rw [map_add, ← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi] at heq
    simpa only [slIVPSol, slIVPSolDeriv, hpair, Z, IsCaratheodoryLipschitzOn.forwardSol_initial,
      ContinuousLinearMap.coe_fst', slPlanarField] using heq
  · have hi := intervalIntegrable_of_integrableOn_sub hZ_int ha hx
    have heq := congrArg (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (hf.forwardSol_eq_add_intervalIntegral (y₀, v₀) x hx)
    change (ContinuousLinearMap.snd ℝ ℝ ℝ) (Z x) =
      (ContinuousLinearMap.snd ℝ ℝ ℝ) ((y₀, v₀) + ∫ s in a..x, slPlanarField q lam s (Z s)) at heq
    rw [map_add, ← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi] at heq
    simpa only [slIVPSol, slIVPSolDeriv, hpair, Z, IsCaratheodoryLipschitzOn.forwardSol_initial,
      ContinuousLinearMap.coe_snd', slPlanarField] using heq

/-- Canonical Dirichlet sine-like fundamental solution `S` with `(S(a), S'(a)) = (0, 1)`. -/
@[expose] noncomputable def slFundamentalS (q : ℝ → ℝ) (lam a b : ℝ) : ℝ → ℝ :=
  slIVPSol q lam a b 0 1

/-- Derivative `S'` of `ODE.slFundamentalS` with `(S(a), S'(a)) = (0, 1)`. -/
@[expose] noncomputable def slFundamentalSDeriv (q : ℝ → ℝ) (lam a b : ℝ) : ℝ → ℝ :=
  slIVPSolDeriv q lam a b 0 1

/-- Definitional unfolding of `ODE.slFundamentalS`. -/
theorem slFundamentalS_def (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalS q lam a b = slIVPSol q lam a b 0 1 := rfl

/-- Definitional unfolding of `ODE.slFundamentalSDeriv`. -/
theorem slFundamentalSDeriv_def (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalSDeriv q lam a b = slIVPSolDeriv q lam a b 0 1 := rfl

@[simp, grind =] theorem slFundamentalS_initial (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalS q lam a b a = 0 := slIVPSol_initial q lam a b 0 1

@[simp, grind =] theorem slFundamentalSDeriv_initial (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalSDeriv q lam a b a = 1 := slIVPSolDeriv_initial q lam a b 0 1

/-- Potential-spectral shift invariance of `ODE.slFundamentalS`. -/
@[simp] theorem slFundamentalS_add_const (q : ℝ → ℝ) (lam c a b : ℝ) :
    slFundamentalS (fun x ↦ q x + c) (lam + c) a b = slFundamentalS q lam a b :=
  slIVPSol_add_const q lam c a b 0 1

/-- Potential-spectral shift invariance of `ODE.slFundamentalSDeriv`. -/
@[simp] theorem slFundamentalSDeriv_add_const (q : ℝ → ℝ) (lam c a b : ℝ) :
    slFundamentalSDeriv (fun x ↦ q x + c) (lam + c) a b = slFundamentalSDeriv q lam a b :=
  slIVPSolDeriv_add_const q lam c a b 0 1

/-- `(slFundamentalS, slFundamentalSDeriv)` solves `-y'' + q(x) y = lam * y` on `[a, b]`. -/
theorem isCaratheodorySLSolOn_slFundamentalS {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    IsCaratheodorySLSolOn q lam a b
      (slFundamentalS q lam a b) (slFundamentalSDeriv q lam a b) :=
  isCaratheodorySLSolOn_slIVPSol hab hq lam 0 1

/-- Canonical Neumann cosine-like fundamental solution `C` with `(C(a), C'(a)) = (1, 0)`. -/
@[expose] noncomputable def slFundamentalC (q : ℝ → ℝ) (lam a b : ℝ) : ℝ → ℝ :=
  slIVPSol q lam a b 1 0

/-- Derivative `C'` of `ODE.slFundamentalC` with `(C(a), C'(a)) = (1, 0)`. -/
@[expose] noncomputable def slFundamentalCDeriv (q : ℝ → ℝ) (lam a b : ℝ) : ℝ → ℝ :=
  slIVPSolDeriv q lam a b 1 0

/-- Definitional unfolding of `ODE.slFundamentalC`. -/
theorem slFundamentalC_def (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalC q lam a b = slIVPSol q lam a b 1 0 := rfl

/-- Definitional unfolding of `ODE.slFundamentalCDeriv`. -/
theorem slFundamentalCDeriv_def (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalCDeriv q lam a b = slIVPSolDeriv q lam a b 1 0 := rfl

@[simp, grind =] theorem slFundamentalC_initial (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalC q lam a b a = 1 := slIVPSol_initial q lam a b 1 0

@[simp, grind =] theorem slFundamentalCDeriv_initial (q : ℝ → ℝ) (lam a b : ℝ) :
    slFundamentalCDeriv q lam a b a = 0 := slIVPSolDeriv_initial q lam a b 1 0

/-- Potential-spectral shift invariance of `ODE.slFundamentalC`. -/
@[simp] theorem slFundamentalC_add_const (q : ℝ → ℝ) (lam c a b : ℝ) :
    slFundamentalC (fun x ↦ q x + c) (lam + c) a b = slFundamentalC q lam a b :=
  slIVPSol_add_const q lam c a b 1 0

/-- Potential-spectral shift invariance of `ODE.slFundamentalCDeriv`. -/
@[simp] theorem slFundamentalCDeriv_add_const (q : ℝ → ℝ) (lam c a b : ℝ) :
    slFundamentalCDeriv (fun x ↦ q x + c) (lam + c) a b = slFundamentalCDeriv q lam a b :=
  slIVPSolDeriv_add_const q lam c a b 1 0

/-- `(slFundamentalC, slFundamentalCDeriv)` solves `-y'' + q(x) y = lam * y` on `[a, b]`. -/
theorem isCaratheodorySLSolOn_slFundamentalC {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (lam : ℝ) :
    IsCaratheodorySLSolOn q lam a b
      (slFundamentalC q lam a b) (slFundamentalCDeriv q lam a b) :=
  isCaratheodorySLSolOn_slIVPSol hab hq lam 1 0

/-- **Quantitative $L^1$ Grönwall perturbation bound for Carathéodory Sturm–Liouville
solutions**. -/
theorem abs_sub_add_abs_sub_le_of_isCaratheodorySLSolOn
    {q₁ q₂ y₁ y₁' y₂ y₂' : ℝ → ℝ} {lam₁ lam₂ a b : ℝ}
    (h₁ : IsCaratheodorySLSolOn q₁ lam₁ a b y₁ y₁')
    (h₂ : IsCaratheodorySLSolOn q₂ lam₂ a b y₂ y₂') :
    ∀ x ∈ Icc a b, |y₁ x - y₂ x| + |y₁' x - y₂' x| ≤
      (|y₁ a - y₂ a| + |y₁' a - y₂' a| +
        ∫ t in a..b, |(q₁ t - lam₁) - (q₂ t - lam₂)| * |y₂ t|) *
          Real.exp (∫ t in a..b, (1 + |q₁ t - lam₁|)) := by
  have hab : a ≤ b := h₁.le
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  let u : ℝ → ℝ := fun r ↦ |y₁ r - y₂ r| + |y₁' r - y₂' r|
  let k : ℝ → ℝ := fun t ↦ 1 + |q₁ t - lam₁|
  let rem : ℝ → ℝ := fun t ↦ |(q₁ t - lam₁) - (q₂ t - lam₂)| * |y₂ t|
  have hu_cont : ContinuousOn u (Icc a b) :=
    (continuous_abs.comp_continuousOn (h₁.continuousOn_left.sub h₂.continuousOn_left)).add
      (continuous_abs.comp_continuousOn (h₁.continuousOn_right.sub h₂.continuousOn_right))
  have hk_int : IntegrableOn k (Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add h₁.integrableOn_potential_sub.norm
  have hrem_int : IntegrableOn rem (Icc a b) := integrableOn_mul_continuousOn_Icc
    (h₁.integrableOn_potential_sub.sub h₂.integrableOn_potential_sub).norm
    (continuous_abs.comp_continuousOn h₂.continuousOn_left)
  have hku_int : IntegrableOn (fun t ↦ k t * u t) (Icc a b) :=
    integrableOn_mul_continuousOn_Icc hk_int hu_cont
  let C₀ : ℝ := |y₁ a - y₂ a| + |y₁' a - y₂' a| + ∫ t in a..b, rem t
  have hgr : ∀ r ∈ Icc a b, u r ≤ C₀ + ∫ t in a..r, k t * u t := fun r hr ↦ by
    have hi_y₁' := intervalIntegrable_of_integrableOn_sub h₁.continuousOn_right.integrableOn_Icc
      ha hr
    have hi_y₂' := intervalIntegrable_of_integrableOn_sub h₂.continuousOn_right.integrableOn_Icc
      ha hr
    have hi_r₁ := intervalIntegrable_of_integrableOn_sub h₁.integrableOn_rhs ha hr
    have hi_r₂ := intervalIntegrable_of_integrableOn_sub h₂.integrableOn_rhs ha hr
    have hi_ku := intervalIntegrable_of_integrableOn_sub hku_int ha hr
    have hi_rem := intervalIntegrable_of_integrableOn_sub hrem_int ha hr
    have hy_diff : y₁ r - y₂ r = (y₁ a - y₂ a) + ∫ t in a..r, (y₁' t - y₂' t) := by
      rw [h₁.eq_add_intervalIntegral_left r hr, h₂.eq_add_intervalIntegral_left r hr,
        intervalIntegral.integral_sub hi_y₁' hi_y₂']; ring
    have hy'_diff : y₁' r - y₂' r = (y₁' a - y₂' a) +
        ∫ t in a..r, ((q₁ t - lam₁) * y₁ t - (q₂ t - lam₂) * y₂ t) := by
      rw [h₁.eq_add_intervalIntegral_right r hr, h₂.eq_add_intervalIntegral_right r hr,
        intervalIntegral.integral_sub hi_r₁ hi_r₂]; ring
    have hbnd₁ : |y₁ r - y₂ r| ≤ |y₁ a - y₂ a| + ∫ t in a..r, |y₁' t - y₂' t| := by
      rw [hy_diff]; refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun t ↦ y₁' t - y₂' t) (μ := volume) hr.1
    have hpt : ∀ t, |(q₁ t - lam₁) * y₁ t - (q₂ t - lam₂) * y₂ t| ≤
        |q₁ t - lam₁| * |y₁ t - y₂ t| + rem t := fun t ↦ by
      rw [show (q₁ t - lam₁) * y₁ t - (q₂ t - lam₂) * y₂ t =
        (q₁ t - lam₁) * (y₁ t - y₂ t) + ((q₁ t - lam₁) - (q₂ t - lam₂)) * y₂ t by ring]
      simpa only [abs_mul] using abs_add_le ((q₁ t - lam₁) * (y₁ t - y₂ t))
        (((q₁ t - lam₁) - (q₂ t - lam₂)) * y₂ t)
    have hi_qdiff : IntervalIntegrable (fun t ↦ |q₁ t - lam₁| * |y₁ t - y₂ t|) volume a r :=
      intervalIntegrable_of_integrableOn_sub
        (integrableOn_mul_continuousOn_Icc h₁.integrableOn_potential_sub.norm
          (continuous_abs.comp_continuousOn (h₁.continuousOn_left.sub h₂.continuousOn_left))) ha hr
    have hbnd₂ : |y₁' r - y₂' r| ≤ |y₁' a - y₂' a| +
        (∫ t in a..r, |q₁ t - lam₁| * |y₁ t - y₂ t|) + ∫ t in a..r, rem t := by
      have hnorm : ‖∫ t in a..r, ((q₁ t - lam₁) * y₁ t - (q₂ t - lam₂) * y₂ t)‖ ≤
          ∫ t in a..r, (|q₁ t - lam₁| * |y₁ t - y₂ t| + rem t) :=
        intervalIntegral.norm_integral_le_of_norm_le hr.1
          (Eventually.of_forall fun t _ ↦ by simpa only [Real.norm_eq_abs] using hpt t)
          (hi_qdiff.add hi_rem)
      rw [Real.norm_eq_abs, intervalIntegral.integral_add hi_qdiff hi_rem] at hnorm
      rw [hy'_diff]; linarith [abs_add_le (y₁' a - y₂' a)
        (∫ t in a..r, ((q₁ t - lam₁) * y₁ t - (q₂ t - lam₂) * y₂ t))]
    have hi_abs_y' : IntervalIntegrable (fun t ↦ |y₁' t - y₂' t|) volume a r :=
      (hi_y₁'.sub hi_y₂').norm
    have hsum_le : (∫ t in a..r, |y₁' t - y₂' t|) +
        (∫ t in a..r, |q₁ t - lam₁| * |y₁ t - y₂ t|) ≤ ∫ t in a..r, k t * u t := by
      rw [← intervalIntegral.integral_add hi_abs_y' hi_qdiff]
      refine intervalIntegral.integral_mono_on hr.1 (hi_abs_y'.add hi_qdiff) hi_ku fun t _ ↦ ?_
      dsimp only [k, u]
      nlinarith [abs_nonneg (y₁ t - y₂ t), abs_nonneg (y₁' t - y₂' t), abs_nonneg (q₁ t - lam₁)]
    have hrem_mono : (∫ t in a..r, rem t) ≤ ∫ t in a..b, rem t :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall fun t ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (intervalIntegrable_of_integrableOn_sub hrem_int ha hb)
    dsimp only [u, C₀]; linarith
  intro x hx
  have hle_x := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hk_int
    (Eventually.of_forall fun t ↦ by dsimp only [k]; positivity) hgr x hx
  have hk_mono : (∫ t in a..x, k t) ≤ ∫ t in a..b, k t :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun t ↦ by dsimp only [k]; positivity)
      (intervalIntegrable_of_integrableOn_sub hk_int ha hb)
  have hC₀_nn : 0 ≤ C₀ := by
    have hint_nn : 0 ≤ ∫ t in a..b, rem t :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only [C₀]; positivity
  exact hle_x.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mono) hC₀_nn)

/-- **Quantitative $L^1$ Grönwall perturbation bound for `ODE.slIVPSol`** under joint perturbations
of `(q, lam)` and initial data `(y₀, v₀)`. -/
theorem norm_slIVPSol_sub_le {q₁ q₂ : ℝ → ℝ} {lam₁ lam₂ a b y₁ v₁ y₂ v₂ x : ℝ}
    (hq₁ : IntegrableOn q₁ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b)) (hx : x ∈ Icc a b) :
    ‖slIVPSol q₁ lam₁ a b y₁ v₁ x - slIVPSol q₂ lam₂ a b y₂ v₂ x‖ +
      ‖slIVPSolDeriv q₁ lam₁ a b y₁ v₁ x - slIVPSolDeriv q₂ lam₂ a b y₂ v₂ x‖ ≤
    (‖y₁ - y₂‖ + ‖v₁ - v₂‖ +
      ∫ t in a..b, ‖(q₁ t - lam₁) - (q₂ t - lam₂)‖ * ‖slIVPSol q₂ lam₂ a b y₂ v₂ t‖) *
      Real.exp (∫ t in a..b, (1 + ‖q₁ t - lam₁‖)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  simpa only [Real.norm_eq_abs, slIVPSol_initial, slIVPSolDeriv_initial] using
    abs_sub_add_abs_sub_le_of_isCaratheodorySLSolOn
      (isCaratheodorySLSolOn_slIVPSol hab hq₁ lam₁ y₁ v₁)
      (isCaratheodorySLSolOn_slIVPSol hab hq₂ lam₂ y₂ v₂) x hx

private lemma eqOn_of_isCaratheodorySLSolOn_left {q y₁ y₁' y₂ y₂' : ℝ → ℝ} {lam a b : ℝ}
    (h₁ : IsCaratheodorySLSolOn q lam a b y₁ y₁') (h₂ : IsCaratheodorySLSolOn q lam a b y₂ y₂')
    (hy : y₁ a = y₂ a) (hy' : y₁' a = y₂' a) :
    EqOn y₁ y₂ (Icc a b) ∧ EqOn y₁' y₂' (Icc a b) := by
  have hbound : ∀ x ∈ Icc a b, |y₁ x - y₂ x| + |y₁' x - y₂' x| ≤ 0 := fun x hx ↦ by
    simpa only [hy, hy', sub_self, abs_zero, zero_mul, add_zero, intervalIntegral.integral_zero]
      using abs_sub_add_abs_sub_le_of_isCaratheodorySLSolOn h₁ h₂ x hx
  refine ⟨fun x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp ?_),
    fun x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
  · linarith [hbound x hx, abs_nonneg (y₁' x - y₂' x)]
  · linarith [hbound x hx, abs_nonneg (y₁ x - y₂ x)]

/-- **Global two-sided Cauchy uniqueness** from any basepoint `x₀ ∈ Icc a b`. -/
theorem eqOn_of_isCaratheodorySLSolOn {q y₁ y₁' y₂ y₂' : ℝ → ℝ} {lam a b x₀ : ℝ}
    (h₁ : IsCaratheodorySLSolOn q lam a b y₁ y₁') (h₂ : IsCaratheodorySLSolOn q lam a b y₂ y₂')
    (hx₀ : x₀ ∈ Icc a b) (hy₀ : y₁ x₀ = y₂ x₀) (hy₀' : y₁' x₀ = y₂' x₀) :
    EqOn y₁ y₂ (Icc a b) ∧ EqOn y₁' y₂' (Icc a b) := by
  have hfwd := eqOn_of_isCaratheodorySLSolOn_left
    (h₁.mono_Icc hx₀.1 hx₀.2 le_rfl) (h₂.mono_Icc hx₀.1 hx₀.2 le_rfl) hy₀ hy₀'
  have hbwd := eqOn_of_isCaratheodorySLSolOn_left
    (h₁.mono_Icc le_rfl hx₀.1 hx₀.2).reverse (h₂.mono_Icc le_rfl hx₀.1 hx₀.2).reverse
    (by simpa only [add_sub_cancel_left] using hy₀)
    (by simpa only [add_sub_cancel_left, neg_inj] using hy₀')
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_total x₀ x with hle | hle
    · exact hfwd.1 ⟨hle, hx.2⟩
    · have hmem : a + x₀ - x ∈ Icc a x₀ := ⟨by linarith, by linarith [hx.1]⟩
      simpa only [sub_sub_cancel] using hbwd.1 hmem
  · rcases le_total x₀ x with hle | hle
    · exact hfwd.2 ⟨hle, hx.2⟩
    · have hmem : a + x₀ - x ∈ Icc a x₀ := ⟨by linarith, by linarith [hx.1]⟩
      exact neg_inj.mp (by simpa only [sub_sub_cancel] using hbwd.2 hmem)

/-- **Homogeneous Cauchy uniqueness**: `y x₀ = 0` and `y' x₀ = 0` imply `(y, y') ≡ (0, 0)` on
`Icc a b`. -/
theorem eqOn_zero_of_isCaratheodorySLSolOn {q y y' : ℝ → ℝ} {lam a b x₀ : ℝ}
    (h : IsCaratheodorySLSolOn q lam a b y y')
    (hx₀ : x₀ ∈ Icc a b) (hy₀ : y x₀ = 0) (hy₀' : y' x₀ = 0) :
    EqOn y 0 (Icc a b) ∧ EqOn y' 0 (Icc a b) :=
  eqOn_of_isCaratheodorySLSolOn h (IsCaratheodorySLSolOn.zero h.le h.integrableOn_potential)
    hx₀ hy₀ hy₀'

/-- **Zero simplicity**: any solution not identically zero on `Icc a b` has `y' x₀ ≠ 0` at every
zero `y x₀ = 0`. -/
theorem deriv_ne_zero_of_eq_zero_of_isCaratheodorySLSolOn {q y y' : ℝ → ℝ} {lam a b x₀ : ℝ}
    (h : IsCaratheodorySLSolOn q lam a b y y')
    (hne : ∃ x ∈ Icc a b, y x ≠ 0) (hx₀ : x₀ ∈ Icc a b) (hy₀ : y x₀ = 0) :
    y' x₀ ≠ 0 := fun hy₀' ↦ by
  obtain ⟨x, hx, hyx⟩ := hne
  exact hyx ((eqOn_zero_of_isCaratheodorySLSolOn h hx₀ hy₀ hy₀').1 hx)

/-- **Fundamental basis representation**: `y = y(a) C + y'(a) S` and `y' = y(a) C' + y'(a) S'` on
`Icc a b`. -/
theorem eq_linear_comb_slFundamental {q y y' : ℝ → ℝ} {lam a b : ℝ}
    (h : IsCaratheodorySLSolOn q lam a b y y') :
    (∀ x ∈ Icc a b,
      y x = y a * slFundamentalC q lam a b x + y' a * slFundamentalS q lam a b x) ∧
    (∀ x ∈ Icc a b,
      y' x = y a * slFundamentalCDeriv q lam a b x + y' a * slFundamentalSDeriv q lam a b x) := by
  have hC := isCaratheodorySLSolOn_slFundamentalC h.le h.integrableOn_potential lam
  have hS := isCaratheodorySLSolOn_slFundamentalS h.le h.integrableOn_potential lam
  have heq := eqOn_of_isCaratheodorySLSolOn h ((hC.const_mul (y a)).add (hS.const_mul (y' a)))
    (left_mem_Icc.mpr h.le) (by simp) (by simp)
  exact ⟨fun x hx ↦ heq.1 hx, fun x hx ↦ heq.2 hx⟩

/-- Restriction invariance of `ODE.slIVPSol` and `ODE.slIVPSolDeriv` in the right endpoint. -/
theorem slIVPSol_eq_of_le {q : ℝ → ℝ} {lam a b₁ b₂ y₀ v₀ : ℝ}
    (hab₁ : a ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hq : IntegrableOn q (Icc a b₂)) :
    EqOn (slIVPSol q lam a b₁ y₀ v₀) (slIVPSol q lam a b₂ y₀ v₀) (Icc a b₁) ∧
      EqOn (slIVPSolDeriv q lam a b₁ y₀ v₀) (slIVPSolDeriv q lam a b₂ y₀ v₀) (Icc a b₁) :=
  eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slIVPSol hab₁ (hq.mono_set (Icc_subset_Icc_right hb₁₂)) lam y₀ v₀)
    ((isCaratheodorySLSolOn_slIVPSol (hab₁.trans hb₁₂) hq lam y₀ v₀).mono_Icc le_rfl hab₁ hb₁₂)
    (left_mem_Icc.mpr hab₁) (by simp) (by simp)

/-- Restriction invariance of `ODE.slFundamentalS` and `ODE.slFundamentalSDeriv` in `b`. -/
theorem slFundamentalS_eq_of_le {q : ℝ → ℝ} {lam a b₁ b₂ : ℝ}
    (hab₁ : a ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hq : IntegrableOn q (Icc a b₂)) :
    EqOn (slFundamentalS q lam a b₁) (slFundamentalS q lam a b₂) (Icc a b₁) ∧
      EqOn (slFundamentalSDeriv q lam a b₁) (slFundamentalSDeriv q lam a b₂) (Icc a b₁) :=
  slIVPSol_eq_of_le hab₁ hb₁₂ hq

/-- Restriction invariance of `ODE.slFundamentalC` and `ODE.slFundamentalCDeriv` in `b`. -/
theorem slFundamentalC_eq_of_le {q : ℝ → ℝ} {lam a b₁ b₂ : ℝ}
    (hab₁ : a ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hq : IntegrableOn q (Icc a b₂)) :
    EqOn (slFundamentalC q lam a b₁) (slFundamentalC q lam a b₂) (Icc a b₁) ∧
      EqOn (slFundamentalCDeriv q lam a b₁) (slFundamentalCDeriv q lam a b₂) (Icc a b₁) :=
  slIVPSol_eq_of_le hab₁ hb₁₂ hq

/-- **Green–Lagrange Wronskian identity** on any compact subinterval `[c, d] ⊆ [a, b]`. -/
theorem green_lagrange_wronskian {q₁ q₂ u u' v v' : ℝ → ℝ} {lam₁ lam₂ a b c d : ℝ}
    (hu : IsCaratheodorySLSolOn q₁ lam₁ a b u u') (hv : IsCaratheodorySLSolOn q₂ lam₂ a b v v')
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    (u d * v' d - u' d * v d) - (u c * v' c - u' c * v c) =
      ∫ t in c..d, ((q₂ t - q₁ t) - (lam₂ - lam₁)) * u t * v t := by
  have hu_cd := hu.mono_Icc hc.1 hcd hd.2
  have hv_cd := hv.mono_Icc hc.1 hcd hd.2
  let W : ℝ → ℝ := fun t ↦ u t * v' t - u' t * v t
  have hW_ac : AbsolutelyContinuousOnInterval W c d :=
    (hu_cd.absolutelyContinuousOnInterval_left.mul hv_cd.absolutelyContinuousOnInterval_right).sub
      (hu_cd.absolutelyContinuousOnInterval_right.mul hv_cd.absolutelyContinuousOnInterval_left)
  rw [show (u d * v' d - u' d * v d) - (u c * v' c - u' c * v c) = W d - W c from rfl,
    ← hW_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_cd.ae_hasDerivAt_left,
    (ae_restrict_iff' measurableSet_Icc).mp hu_cd.ae_hasDerivAt_right,
    (ae_restrict_iff' measurableSet_Icc).mp hv_cd.ae_hasDerivAt_left,
    (ae_restrict_iff' measurableSet_Icc).mp hv_cd.ae_hasDerivAt_right]
    with t hut hu't hvt hv't ht
  have ht_cd : t ∈ Icc c d := Ioc_subset_Icc_self (uIoc_of_le hcd ▸ ht)
  exact ((((hut ht_cd).mul (hv't ht_cd)).sub ((hu't ht_cd).mul (hvt ht_cd))).congr_deriv
    (by ring : u' t * v' t + u t * ((q₂ t - lam₂) * v t) -
      (((q₁ t - lam₁) * u t) * v t + u' t * v' t) =
      ((q₂ t - q₁ t) - (lam₂ - lam₁)) * u t * v t)).deriv

/-- **Constancy of the Wronskian** across `Icc a b` for solutions of the same `(q, lam)`. -/
theorem wronskian_eq_of_isCaratheodorySLSolOn {q u u' v v' : ℝ → ℝ} {lam a b x₁ x₂ : ℝ}
    (hu : IsCaratheodorySLSolOn q lam a b u u') (hv : IsCaratheodorySLSolOn q lam a b v v')
    (hx₁ : x₁ ∈ Icc a b) (hx₂ : x₂ ∈ Icc a b) :
    u x₁ * v' x₁ - u' x₁ * v x₁ = u x₂ * v' x₂ - u' x₂ * v x₂ := by
  rcases le_total x₁ x₂ with hle | hle
  · have h := green_lagrange_wronskian hu hv hx₁ hx₂ hle
    simp only [sub_self, zero_mul, intervalIntegral.integral_zero] at h; linarith
  · have h := green_lagrange_wronskian hu hv hx₂ hx₁ hle
    simp only [sub_self, zero_mul, intervalIntegral.integral_zero] at h; linarith

/-- **Unit Wronskian of the canonical fundamental pair**: `C x * S' x - C' x * S x = 1` on
`Icc a b`. -/
theorem wronskian_slFundamentalC_slFundamentalS {q : ℝ → ℝ} {lam a b x : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Icc a b) :
    slFundamentalC q lam a b x * slFundamentalSDeriv q lam a b x -
      slFundamentalCDeriv q lam a b x * slFundamentalS q lam a b x = 1 := by
  rw [wronskian_eq_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_slFundamentalC hab hq lam)
    (isCaratheodorySLSolOn_slFundamentalS hab hq lam) hx (left_mem_Icc.mpr hab)]
  simp
end FundamentalAndUniqueness

/-! ### 3. `[Nontrivial]` Witnesses and Sharpness of Classical $C^2$ Regularity -/

section Witnesses
private lemma isCaratheodorySLSolOn_zero_one_sin_cos :
    IsCaratheodorySLSolOn 0 1 0 1 Real.sin Real.cos := by
  refine ⟨zero_le_one, integrableOn_zero, Real.continuous_sin.continuousOn,
    Real.continuous_cos.continuousOn, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · linarith [Real.sin_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_sin t) (Real.continuous_cos.intervalIntegrable 0 x)]
  · have hd : ∀ t ∈ uIcc 0 x, HasDerivAt Real.cos (((0 : ℝ) - 1) * Real.sin t) t :=
      fun t _ ↦ (Real.hasDerivAt_cos t).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul Real.continuous_sin).intervalIntegrable 0 x)
    simp only [Pi.zero_apply]; linarith [Real.cos_zero]

/-- **Positive discontinuous $L^1$ witness and sharpness of classical $C^2$ regularity**: for the
step potential `qStep := (Icc 0 1).indicator 1` on `[0, 2]` and `lam = 2`, `(S, S')` satisfies
`ODE.IsCaratheodorySLSolOn` on `[0, 2]`, yet `S` does NOT belong to `ContDiffOn ℝ 2 _ (Icc 0 2)`. -/
theorem isCaratheodorySLSolOn_step_and_not_contDiffOn_two :
    let qStep : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    IsCaratheodorySLSolOn qStep 2 0 2
      (slFundamentalS qStep 2 0 2) (slFundamentalSDeriv qStep 2 0 2) ∧
      ¬ ContDiffOn ℝ 2 (slFundamentalS qStep 2 0 2) (Icc 0 2) := by
  intro qStep
  have hq_int : IntegrableOn qStep (Icc 0 2) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
  have hsol := isCaratheodorySLSolOn_slFundamentalS (by norm_num : (0 : ℝ) ≤ 2) hq_int 2
  refine ⟨hsol, fun hc2 ↦ ?_⟩
  set S := slFundamentalS qStep 2 0 2
  set S' := slFundamentalSDeriv qStep 2 0 2
  have hsol_left : IsCaratheodorySLSolOn 0 1 0 1 S S' := by
    refine (isCaratheodorySLSolOn_add_const_iff 1).mp ?_
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    refine (hsol.mono_Icc le_rfl zero_le_one (by norm_num)).congr ?_ (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp [qStep, Set.indicator_of_mem ht]
  have hS1 : S 1 = Real.sin 1 := by
    simpa using (eqOn_of_isCaratheodorySLSolOn hsol_left isCaratheodorySLSolOn_zero_one_sin_cos
      (left_mem_Icc.mpr zero_le_one) (by simp [S]) (by simp [S'])).1
      (right_mem_Icc.mpr zero_le_one)
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hd_left : HasDerivWithinAt S' (-Real.sin 1) (Icc 0 1) 1 := by
    simpa [hS1] using hsol_left.hasDerivWithinAt_right_of_continuousOn continuousOn_const
      (right_mem_Icc.mpr zero_le_one)
  have hsol_right : IsCaratheodorySLSolOn 0 2 1 2 S S' := by
    refine (hsol.mono_Icc zero_le_one (by norm_num) le_rfl).congr ?_ (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    change ∀ᵐ t ∂volume.restrict (Icc (1 : ℝ) 2), qStep t = 0
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne1] with t ht1 ht
    simp [qStep, Set.indicator_of_notMem (fun hm : t ∈ Icc (0 : ℝ) 1 ↦ ht1 (le_antisymm hm.2 ht.1))]
  have hd_right : HasDerivWithinAt S' (-2 * Real.sin 1) (Icc 1 2) 1 := by
    simpa [hS1] using hsol_right.hasDerivWithinAt_right_of_continuousOn continuousOn_const
      (left_mem_Icc.mpr (by norm_num))
  have hc2_ioo : ContDiffOn ℝ 2 S (Ioo 0 2) := hc2.mono Ioo_subset_Icc_self
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    at hc2_ioo
  have hdiff_S' : DifferentiableAt ℝ S' 1 :=
    ((hc2_ioo.2.2.congr fun x hx ↦
      ((hsol.hasDerivWithinAt_left (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).deriv.symm).differentiableOn one_ne_zero).differentiableAt
      (Ioo_mem_nhds zero_lt_one one_lt_two)
  have hu01 := uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)
  have hu12 := uniqueDiffOn_Icc one_lt_two 1 (left_mem_Icc.mpr one_lt_two.le)
  have heq₁ := (hdiff_S'.hasDerivAt.hasDerivWithinAt (s := Icc 0 1)).derivWithin hu01
  have heq₂ := (hdiff_S'.hasDerivAt.hasDerivWithinAt (s := Icc 1 2)).derivWithin hu12
  rw [hd_left.derivWithin hu01] at heq₁
  rw [hd_right.derivWithin hu12] at heq₂
  linarith

/-- **Negative witness**: the constant pair `(1, 0)` does NOT satisfy
`ODE.IsCaratheodorySLSolOn 0 1 0 π` on `[0, π]`. -/
theorem not_isCaratheodorySLSolOn_const_one :
    ¬ IsCaratheodorySLSolOn 0 1 0 Real.pi (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro h
  have hpi := h.eq_add_intervalIntegral_right Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
  simp only [Pi.zero_apply, zero_sub, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_neg, mul_one] at hpi
  linarith [Real.pi_pos]
end Witnesses
end ODE
