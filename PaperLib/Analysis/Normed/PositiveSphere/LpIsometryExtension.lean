/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.PositiveSphere.ContinuousMapExtension
public import PaperLib.Analysis.Normed.PositiveSphere.LpConeExtension

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.MeasureTheory.Function.Lp.StrictConvex

/-!
# Positive-Sphere Tingley Isometric Extension on $L^p$ Spaces (`1 ≤ p ≤ ∞`)

This module proves that every surjective isometry between the positive unit spheres of real or
complex $L^p$ spaces (`1 < p < ∞`) extends uniquely to a linear isometric order isomorphism on the
whole spaces, and combines this strictly convex regime with the $L^1$ and $L^\infty$ positive-sphere
extension theorems to establish the unified positive-sphere Tingley theorem on complex $L^p$ spaces
across the entire range `1 ≤ p ≤ ∞` for arbitrary measure spaces.

1. **Strictly convex real $L^p$ positive-sphere extension (`1 < p < ∞`)**:
   - `MeasureTheory.Lp.existsUnique_linearIsometryEquiv_of_positiveUnitSphere_of_lt`:
     characterizes disjointness `x ⊓ y = 0` on `S(Lp ℝ p μ)⁺` metrically via
     `‖x - y‖ = 2 ^ (1 / p.toReal)`, proves that surjective positive-sphere isometries preserve
     disjoint sphere combinations `a • u + b • v` (`a ^ q + b ^ q = 1`) via support decomposition,
     strict antitonicity of `t ↦ (1 - t) ^ q + (1 - t ^ q)` on `[0, 1]`, and strict convexity ray
     alignment on `Lp ℝ p ν`, and invokes `MeasureTheory.Lp.linearIsometryEquivOfPositiveCone`.
2. **Complexification for `1 < p < ∞` and unified `1 ≤ p ≤ ∞` theorem**:
   - `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_of_lt`:
     transports real positive-sphere extension to `Lp ℂ p μ` (`1 < p < ∞`) via
     `realPositiveUnitSphereEquiv` and `complexifyOrderIso`.
   - `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere`:
     unifies `p = 1`, `1 < p < ∞`, and `p = ∞` for `Lp ℂ p μ` (`[Fact (1 ≤ p)]`).

All results are proved under standard Lean axioms for arbitrary measure spaces.

## Main declarations

* `MeasureTheory.Lp.existsUnique_linearIsometryEquiv_of_positiveUnitSphere_of_lt`
* `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_of_lt`
* `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere`

## References

* Min-Ruei Lin, *Metric Rigidity in Anchored Sobolev Spaces on Intervals*, arXiv:2607.27646
  (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal Topology

namespace MeasureTheory.Lp

section ScalarInequalities

private lemma sub_rpow_le_add_rpow_of_le {s t q : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hq : 1 < q) :
    (s - t) ^ q ≤ s ^ q + t ^ q := by
  have h1 : (s - t) ^ q ≤ s ^ q :=
    Real.rpow_le_rpow (sub_nonneg.mpr hts) (sub_le_self s ht) (by linarith)
  linarith [Real.rpow_nonneg ht q]

private lemma abs_sub_rpow_le_add_rpow {s t q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 1 < q) :
    |s - t| ^ q ≤ s ^ q + t ^ q := by
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact sub_rpow_le_add_rpow_of_le ht hts hq
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), add_comm]
    exact sub_rpow_le_add_rpow_of_le hs hst hq

private lemma sub_rpow_eq_add_rpow_iff_of_le {s t q : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hq : 1 < q) :
    (s - t) ^ q = s ^ q + t ^ q ↔ t = 0 := by
  have hq0 : 0 < q := by linarith
  refine ⟨fun heq ↦ ?_, fun ht0 ↦ by rw [ht0, sub_zero, Real.zero_rpow hq0.ne', add_zero]⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · linarith [Real.rpow_lt_rpow (sub_nonneg.mpr hts) (sub_lt_self s ht_pos) hq0,
      Real.rpow_pos_of_pos ht_pos q]

private lemma abs_sub_rpow_eq_add_rpow_iff {s t q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 1 < q) :
    |s - t| ^ q = s ^ q + t ^ q ↔ min s t = 0 := by
  rcases le_total t s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts), min_eq_right hts]
    exact sub_rpow_eq_add_rpow_iff_of_le ht hts hq
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), add_comm, min_eq_left hst]
    exact sub_rpow_eq_add_rpow_iff_of_le hs hst hq

private lemma eq_of_rpow_eq {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 < q)
    (h : x ^ q = y ^ q) : x = y := by
  calc x = (x ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul hx, mul_one_div_cancel hq.ne', Real.rpow_one]
    _ = (y ^ q) ^ (1 / q) := by rw [h]
    _ = y := by rw [← Real.rpow_mul hy, mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma le_one_of_rpow_le_one {x q : ℝ} (hq : 0 < q) (hx : x ^ q ≤ 1) : x ≤ 1 := by
  by_contra hlt; push Not at hlt
  have hgt : (1 : ℝ) < x ^ q := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hlt hq
  linarith

private lemma strictAntiOn_one_sub_rpow_add {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (fun t : ℝ ↦ (1 - t) ^ q + (1 - t ^ q)) (Icc 0 1) := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ q + (1 - x ^ q))
        (q * (1 - t) ^ (q - 1) * (0 - 1) + (0 - q * t ^ (q - 1))) t := by
    have h1 := (Real.hasDerivAt_rpow_const (p := q) (Or.inr hq.le)).comp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have h2 := (hasDerivAt_const t (1 : ℝ)).sub
      (Real.hasDerivAt_rpow_const (p := q) (Or.inr hq.le))
    exact h1.fun_add h2
  have hcont : Continuous (fun x : ℝ ↦ (1 - x) ^ q + (1 - x ^ q)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hderiv t).deriv]
  have hp1 : 0 < (1 - t) ^ (q - 1) := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) (q - 1)
  have hp2 : 0 < t ^ (q - 1) := Real.rpow_pos_of_pos ht.1 (q - 1)
  nlinarith

end ScalarInequalities

section StrictlyConvexLpPositiveSphere

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}

private lemma one_lt_toReal_of_lt (hp1 : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1

private lemma eq_posPart_sub_negPart_lp (u : Lp ℝ p μ) : u = (u ⊔ 0) - ((-u) ⊔ 0) := by
  ext1
  filter_upwards [Lp.coeFn_sub (u ⊔ 0) ((-u) ⊔ 0), Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
    Lp.coeFn_zero ℝ p μ, Lp.coeFn_neg u] with ω hs h1 h2 h0 hneg
  rw [hs, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
  rcases le_total 0 (u ω) with huω | huω
  · rw [max_eq_left huω, max_eq_right (neg_nonpos.mpr huω), sub_zero]
  · rw [max_eq_right huω, max_eq_left (neg_nonneg.mpr huω), zero_sub, neg_neg]

private lemma ae_eq_zero_or_of_inf_eq_zero {u v : Lp ℝ p μ} (huv : u ⊓ v = 0) :
    ∀ᵐ ω ∂μ, u ω = 0 ∨ v ω = 0 := by
  have h0 : ⇑(u ⊓ v) =ᵐ[μ] ⇑(0 : Lp ℝ p μ) := by rw [huv]
  filter_upwards [Lp.coeFn_inf u v, h0, Lp.coeFn_zero ℝ p μ] with ω hinf hz h0'
  have hmin : min (u ω) (v ω) = 0 := by rw [← Pi.inf_apply, ← hinf, hz, h0', Pi.zero_apply]
  rcases min_cases (u ω) (v ω) with ⟨he, _⟩ | ⟨he, _⟩
  · exact Or.inl (he.symm.trans hmin)
  · exact Or.inr (he.symm.trans hmin)

private lemma norm_add_rpow_of_ae_eq_zero_or (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {f g : Lp ℝ p μ} (hdisj : ∀ᵐ ω ∂μ, f ω = 0 ∨ g ω = 0) :
    ‖f + g‖ ^ p.toReal = ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : 0 < p.toReal := zero_lt_one.trans (one_lt_toReal_of_lt hp1 hp_top)
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + g),
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f,
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top g,
    ← integral_add ((Lp.memLp f).integrable_norm_rpow hp0 hp_top)
      ((Lp.memLp g).integrable_norm_rpow hp0 hp_top)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g, hdisj] with ω hadd hor
  rw [hadd, Pi.add_apply]
  rcases hor with h0 | h0 <;> simp [h0, Real.zero_rpow hq0.ne']

private noncomputable def indicatorLp (w : Lp ℝ p ν) {S : Set β} (hS : MeasurableSet S) :
    Lp ℝ p ν :=
  ((Lp.memLp w).indicator hS.nullMeasurableSet).toLp (S.indicator w)

private lemma coeFn_indicatorLp (w : Lp ℝ p ν) {S : Set β} (hS : MeasurableSet S) :
    ⇑(indicatorLp w hS) =ᵐ[ν] S.indicator w :=
  ((Lp.memLp w).indicator hS.nullMeasurableSet).coeFn_toLp

variable [Fact (1 ≤ p)]

private lemma norm_sub_rpow_indicatorLp (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w u : Lp ℝ p ν} {S : Set β} (hS : MeasurableSet S) (hw : ‖w‖ = 1)
    (hu_supp : ∀ᵐ ω ∂ν, ω ∉ S → u ω = 0) :
    ‖w - u‖ ^ p.toReal =
      ‖u - indicatorLp w hS‖ ^ p.toReal + (1 - ‖indicatorLp w hS‖ ^ p.toReal) := by
  have hw_split : w = indicatorLp w hS + indicatorLp w hS.compl := by
    ext1
    filter_upwards [Lp.coeFn_add (indicatorLp w hS) (indicatorLp w hS.compl),
      coeFn_indicatorLp w hS, coeFn_indicatorLp w hS.compl] with ω hadd hc1 hc2
    rw [hadd, Pi.add_apply, hc1, hc2]
    by_cases hω : ω ∈ S <;> simp [hω]
  have hdisj_w : ∀ᵐ ω ∂ν, (indicatorLp w hS) ω = 0 ∨ (indicatorLp w hS.compl) ω = 0 := by
    filter_upwards [coeFn_indicatorLp w hS, coeFn_indicatorLp w hS.compl] with ω hc1 hc2
    rw [hc1, hc2]
    by_cases hω : ω ∈ S <;> simp [hω]
  have hw_norm : ‖indicatorLp w hS‖ ^ p.toReal + ‖indicatorLp w hS.compl‖ ^ p.toReal = 1 := by
    have h1 : ‖w‖ ^ p.toReal = 1 := by rw [hw, Real.one_rpow]
    rwa [hw_split, norm_add_rpow_of_ae_eq_zero_or hp1 hp_top hdisj_w] at h1
  have hsub_split : w - u = (indicatorLp w hS - u) + indicatorLp w hS.compl := by
    conv_lhs => rw [hw_split]
    abel
  have hdisj_sub : ∀ᵐ ω ∂ν, (indicatorLp w hS - u) ω = 0 ∨ (indicatorLp w hS.compl) ω = 0 := by
    filter_upwards [Lp.coeFn_sub (indicatorLp w hS) u, coeFn_indicatorLp w hS,
      coeFn_indicatorLp w hS.compl, hu_supp] with ω hsub hc1 hc2 hu0
    rw [hsub, Pi.sub_apply, hc1, hc2]
    by_cases hω : ω ∈ S
    · exact Or.inr (by simp [hω])
    · exact Or.inl (by rw [indicator_of_notMem hω, hu0 hω, sub_self])
  rw [hsub_split, norm_add_rpow_of_ae_eq_zero_or hp1 hp_top hdisj_sub, norm_sub_rev]
  linarith

private lemma eq_smul_of_norm_sub_rpow [StrictConvexSpace ℝ (Lp ℝ p ν)]
    {u w : Lp ℝ p ν} {a q : ℝ} (hq : 0 < q) (ha1 : a ≤ 1)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = a) (hsub : ‖u - w‖ ^ q = (1 - a) ^ q) :
    w = a • u := by
  have hnorm_sub : ‖u - w‖ = 1 - a :=
    eq_of_rpow_eq (norm_nonneg _) (sub_nonneg.mpr ha1) hq hsub
  have hray : SameRay ℝ (u - w) w := by
    refine sameRay_iff_norm_add.mpr ?_
    rw [sub_add_cancel, hu, hnorm_sub, hw]
    ring
  have hray_eq : (1 - a) • w = a • (u - w) := by
    have h := sameRay_iff_norm_smul_eq.mp hray
    rwa [hnorm_sub, hw] at h
  calc w = (1 - a) • w + a • w := by module
    _ = a • (u - w) + a • w := by rw [hray_eq]
    _ = a • u := by module

omit [Fact (1 ≤ p)] in
private lemma inf_eq_zero_iff_norm_sub_rpow (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) :
    x.val ⊓ y.val = 0 ↔ ‖x.val - y.val‖ ^ p.toReal = 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq1 : 1 < p.toReal := one_lt_toReal_of_lt hp1 hp_top
  let q : ℝ := p.toReal
  have hint_sub : Integrable (fun ω ↦ ‖(x.val - y.val) ω‖ ^ q) μ :=
    (Lp.memLp (x.val - y.val)).integrable_norm_rpow hp0 hp_top
  have hint_x : Integrable (fun ω ↦ ‖x.val ω‖ ^ q) μ :=
    (Lp.memLp x.val).integrable_norm_rpow hp0 hp_top
  have hint_y : Integrable (fun ω ↦ ‖y.val ω‖ ^ q) μ :=
    (Lp.memLp y.val).integrable_norm_rpow hp0 hp_top
  have hint_sum : Integrable (fun ω ↦ ‖x.val ω‖ ^ q + ‖y.val ω‖ ^ q) μ := hint_x.add hint_y
  have hsum_int : ∫ ω, (‖x.val ω‖ ^ q + ‖y.val ω‖ ^ q) ∂μ = 2 := by
    rw [integral_add hint_x hint_y,
      Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top x.val,
      Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top y.val,
      x.property.1, y.property.1, Real.one_rpow]
    norm_num
  have hae_le : (fun ω ↦ ‖(x.val - y.val) ω‖ ^ q) ≤ᵐ[μ] fun ω ↦ ‖x.val ω‖ ^ q + ‖y.val ω‖ ^ q := by
    filter_upwards [Lp.coeFn_sub x.val y.val, (Lp.coeFn_nonneg x.val).mpr x.property.2,
      (Lp.coeFn_nonneg y.val).mpr y.property.2] with ω hsub hx0 hy0
    rw [Pi.zero_apply] at hx0 hy0
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hx0, Real.norm_of_nonneg hy0]
    exact abs_sub_rpow_le_add_rpow hx0 hy0 hq1
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (x.val - y.val), ← hsum_int,
    integral_eq_iff_of_ae_le hint_sub hint_sum hae_le, Lp.ext_iff]
  refine ⟨fun hmin ↦ ?_, fun hae_eq ↦ ?_⟩
  · filter_upwards [hmin, Lp.coeFn_inf x.val y.val, Lp.coeFn_zero ℝ p μ, Lp.coeFn_sub x.val y.val,
      (Lp.coeFn_nonneg x.val).mpr x.property.2, (Lp.coeFn_nonneg y.val).mpr y.property.2]
      with ω hm hinf hz hsub hx0 hy0
    rw [Pi.zero_apply] at hx0 hy0
    have hmin_eq : min (x.val ω) (y.val ω) = 0 := by
      rw [← Pi.inf_apply, ← hinf, hm, hz, Pi.zero_apply]
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hx0, Real.norm_of_nonneg hy0]
    exact (abs_sub_rpow_eq_add_rpow_iff hx0 hy0 hq1).mpr hmin_eq
  · filter_upwards [hae_eq, Lp.coeFn_inf x.val y.val, Lp.coeFn_zero ℝ p μ, Lp.coeFn_sub x.val y.val,
      (Lp.coeFn_nonneg x.val).mpr x.property.2, (Lp.coeFn_nonneg y.val).mpr y.property.2]
      with ω heq hinf hz hsub hx0 hy0
    rw [Pi.zero_apply] at hx0 hy0
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hx0,
      Real.norm_of_nonneg hy0] at heq
    rw [hinf, Pi.inf_apply, hz, Pi.zero_apply]
    exact (abs_sub_rpow_eq_add_rpow_iff hx0 hy0 hq1).mp heq

private lemma inf_eq_zero_iff_norm_sub (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) :
    x.val ⊓ y.val = 0 ↔ ‖x.val - y.val‖ = (2 : ℝ) ^ (1 / p.toReal) := by
  have hq0 : 0 < p.toReal := zero_lt_one.trans (one_lt_toReal_of_lt hp1 hp_top)
  rw [inf_eq_zero_iff_norm_sub_rpow hp1 hp_top x y]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ‖x.val - y.val‖
        = (‖x.val - y.val‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
      _ = (2 : ℝ) ^ (1 / p.toReal) := by rw [h]
  · rw [h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hq0.ne',
      Real.rpow_one]

private lemma isometry_inf_eq_zero_iff (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Δ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hiso : Isometry Δ) (x y : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) :
    (Δ x).val ⊓ (Δ y).val = 0 ↔ x.val ⊓ y.val = 0 := by
  rw [inf_eq_zero_iff_norm_sub hp1 hp_top, inf_eq_zero_iff_norm_sub hp1 hp_top]
  have hd : ‖(Δ x).val - (Δ y).val‖ = ‖x.val - y.val‖ := by
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, ← Subtype.dist_eq, ← Subtype.dist_eq]
    exact hiso.dist_eq x y
  rw [hd]

private noncomputable def disjSphereComb (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) (huv : u.val ⊓ v.val = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ p.toReal + b ^ p.toReal = 1) :
    NormedSpace.positiveUnitSphere (Lp ℝ p μ) :=
  ⟨a • u.val + b • v.val, by
    have hq0 : 0 < p.toReal := zero_lt_one.trans (one_lt_toReal_of_lt hp1 hp_top)
    rw [NormedSpace.mem_positiveUnitSphere_iff]
    refine ⟨?_, add_nonneg (smul_nonneg ha u.property.2) (smul_nonneg hb v.property.2)⟩
    have hdisj : ∀ᵐ ω ∂μ, (a • u.val) ω = 0 ∨ (b • v.val) ω = 0 := by
      filter_upwards [Lp.coeFn_smul a u.val, Lp.coeFn_smul b v.val,
        ae_eq_zero_or_of_inf_eq_zero huv] with ω hau hbv hor
      rw [hau, hbv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases hor with h0 | h0 <;> simp [h0]
    have hrpow : ‖a • u.val + b • v.val‖ ^ p.toReal = (1 : ℝ) ^ p.toReal := by
      rw [norm_add_rpow_of_ae_eq_zero_or hp1 hp_top hdisj, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
        u.property.1, v.property.1, mul_one, mul_one, hab, Real.one_rpow]
    exact eq_of_rpow_eq (norm_nonneg _) zero_le_one hq0 hrpow⟩

private lemma norm_disjSphereComb_sub_left_rpow (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) (huv : u.val ⊓ v.val = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1)
    (hab : a ^ p.toReal + b ^ p.toReal = 1) :
    ‖(disjSphereComb hp1 hp_top u v huv ha hb hab).val - u.val‖ ^ p.toReal =
      (1 - a) ^ p.toReal + (1 - a ^ p.toReal) := by
  have hsub : (disjSphereComb hp1 hp_top u v huv ha hb hab).val - u.val =
      (a - 1) • u.val + b • v.val := by
    change (a • u.val + b • v.val) - u.val = (a - 1) • u.val + b • v.val
    module
  have hdisj : ∀ᵐ ω ∂μ, ((a - 1) • u.val) ω = 0 ∨ (b • v.val) ω = 0 := by
    filter_upwards [Lp.coeFn_smul (a - 1) u.val, Lp.coeFn_smul b v.val,
      ae_eq_zero_or_of_inf_eq_zero huv] with ω hau hbv hor
    rw [hau, hbv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases hor with h0 | h0 <;> simp [h0]
  rw [hsub, norm_add_rpow_of_ae_eq_zero_or hp1 hp_top hdisj, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha1),
    abs_of_nonneg hb, u.property.1, v.property.1, mul_one, mul_one]
  linarith

private lemma isometryEquiv_map_disjSphereComb (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    (u v : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) (huv : u.val ⊓ v.val = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ p.toReal + b ^ p.toReal = 1) :
    (e (disjSphereComb hp1 hp_top u v huv ha.le hb.le hab)).val =
      a • (e u).val + b • (e v).val := by
  have hq1 : 1 < p.toReal := one_lt_toReal_of_lt hp1 hp_top
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq1
  let q : ℝ := p.toReal
  have ha1 : a ≤ 1 := le_one_of_rpow_le_one hq0 (by linarith [Real.rpow_pos_of_pos hb q])
  have hb1 : b ≤ 1 := le_one_of_rpow_le_one hq0 (by linarith [Real.rpow_pos_of_pos ha q])
  let w := disjSphereComb hp1 hp_top u v huv ha.le hb.le hab
  let u' : Lp ℝ p ν := (e u).val
  let v' : Lp ℝ p ν := (e v).val
  let w' : Lp ℝ p ν := (e w).val
  have hu'v' : u' ⊓ v' = 0 := (isometry_inf_eq_zero_iff hp1 hp_top e.isometry u v).mpr huv
  have hdist_u : ‖w' - u'‖ ^ q = (1 - a) ^ q + (1 - a ^ q) := by
    have hd : ‖w' - u'‖ = ‖w.val - u.val‖ := by
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, ← Subtype.dist_eq, ← Subtype.dist_eq]
      exact e.dist_eq w u
    rw [hd]
    exact norm_disjSphereComb_sub_left_rpow hp1 hp_top u v huv ha.le hb.le ha1 hab
  have hdist_v : ‖w' - v'‖ ^ q = (1 - b) ^ q + (1 - b ^ q) := by
    have hd : ‖w' - v'‖ = ‖w.val - v.val‖ := by
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, ← Subtype.dist_eq, ← Subtype.dist_eq]
      exact e.dist_eq w v
    have hcomm : w.val = (disjSphereComb hp1 hp_top v u (inf_comm u.val v.val ▸ huv) hb.le ha.le
        (add_comm (a ^ q) (b ^ q) ▸ hab)).val := by
      change a • u.val + b • v.val = b • v.val + a • u.val
      exact add_comm _ _
    rw [hd, hcomm]
    exact norm_disjSphereComb_sub_left_rpow hp1 hp_top v u (inf_comm u.val v.val ▸ huv)
      hb.le ha.le hb1 (add_comm (a ^ q) (b ^ q) ▸ hab)
  let f₀ : β → ℝ := (Lp.aestronglyMeasurable u').mk u'
  let g₀ : β → ℝ := (Lp.aestronglyMeasurable v').mk v'
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable u').stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable v').stronglyMeasurable_mk.measurable
  let A : Set β := {ω | 0 < f₀ ω}
  let B : Set β := {ω | 0 < g₀ ω} \ A
  let C : Set β := (A ∪ B)ᶜ
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf₀_meas
  have hB : MeasurableSet B := (measurableSet_lt measurable_const hg₀_meas).diff hA
  have hC : MeasurableSet C := (hA.union hB).compl
  let wA : Lp ℝ p ν := indicatorLp w' hA
  let wB : Lp ℝ p ν := indicatorLp w' hB
  let wC : Lp ℝ p ν := indicatorLp w' hC
  have hw_sum : w' = wA + wB + wC := by
    ext1
    filter_upwards [Lp.coeFn_add (wA + wB) wC, Lp.coeFn_add wA wB,
      coeFn_indicatorLp w' hA, coeFn_indicatorLp w' hB, coeFn_indicatorLp w' hC]
      with ω h12 h1 hcA hcB hcC
    rw [h12, Pi.add_apply, h1, Pi.add_apply, hcA, hcB, hcC]
    by_cases hωA : ω ∈ A
    · have hωB : ω ∉ B := fun h ↦ h.2 hωA
      have hωC : ω ∉ C := fun h ↦ h (Or.inl hωA)
      simp [hωA, hωB, hωC]
    · by_cases hωB : ω ∈ B
      · have hωC : ω ∉ C := fun h ↦ h (Or.inr hωB)
        simp [hωA, hωB, hωC]
      · have hωC : ω ∈ C := fun h ↦ h.elim hωA hωB
        simp [hωA, hωB, hωC]
  have hu'_supp : ∀ᵐ ω ∂ν, ω ∉ A → u' ω = 0 := by
    filter_upwards [(Lp.aestronglyMeasurable u').ae_eq_mk,
      (Lp.coeFn_nonneg u').mpr (e u).property.2] with ω hmk hu'0 hnotA
    rw [Pi.zero_apply] at hu'0
    change ¬ (0 < f₀ ω) at hnotA
    linarith
  have hv'_supp : ∀ᵐ ω ∂ν, ω ∉ B → v' ω = 0 := by
    filter_upwards [(Lp.aestronglyMeasurable u').ae_eq_mk,
      (Lp.aestronglyMeasurable v').ae_eq_mk,
      (Lp.coeFn_nonneg v').mpr (e v).property.2,
      ae_eq_zero_or_of_inf_eq_zero hu'v'] with ω hmku hmkv hv'0 hor hnotB
    rw [Pi.zero_apply] at hv'0
    by_cases hωA : ω ∈ A
    · change 0 < f₀ ω at hωA
      rcases hor with hu0 | hv0
      · linarith
      · exact hv0
    · have hnotg : ¬ (0 < g₀ ω) := fun hg ↦ hnotB ⟨hg, hωA⟩
      linarith
  have hdisj_AB : ∀ᵐ ω ∂ν, wA ω = 0 ∨ wB ω = 0 := by
    filter_upwards [coeFn_indicatorLp w' hA, coeFn_indicatorLp w' hB] with ω hcA hcB
    rw [hcA, hcB]
    by_cases hωA : ω ∈ A
    · have hωB : ω ∉ B := fun h ↦ h.2 hωA
      exact Or.inr (indicator_of_notMem hωB _)
    · exact Or.inl (indicator_of_notMem hωA _)
  have hdisj_AB_C : ∀ᵐ ω ∂ν, (wA + wB) ω = 0 ∨ wC ω = 0 := by
    filter_upwards [Lp.coeFn_add wA wB, coeFn_indicatorLp w' hA,
      coeFn_indicatorLp w' hB, coeFn_indicatorLp w' hC] with ω hadd hcA hcB hcC
    rw [hadd, Pi.add_apply, hcA, hcB, hcC]
    by_cases hωC : ω ∈ C
    · have hωA : ω ∉ A := fun h ↦ hωC (Or.inl h)
      have hωB : ω ∉ B := fun h ↦ hωC (Or.inr h)
      exact Or.inl (by simp [hωA, hωB])
    · exact Or.inr (indicator_of_notMem hωC _)
  have hnorm_sum : ‖wA‖ ^ q + ‖wB‖ ^ q + ‖wC‖ ^ q = 1 := by
    have h1 : ‖w'‖ ^ q = 1 := by rw [(e w).property.1, Real.one_rpow]
    rwa [hw_sum, norm_add_rpow_of_ae_eq_zero_or hp1 hp_top hdisj_AB_C,
      norm_add_rpow_of_ae_eq_zero_or hp1 hp_top hdisj_AB] at h1
  have hsub_u := norm_sub_rpow_indicatorLp hp1 hp_top hA (e w).property.1 hu'_supp
  have hsub_v := norm_sub_rpow_indicatorLp hp1 hp_top hB (e w).property.1 hv'_supp
  have hx1 : ‖wA‖ ≤ 1 := le_one_of_rpow_le_one hq0
    (by linarith [Real.rpow_nonneg (norm_nonneg wB) q, Real.rpow_nonneg (norm_nonneg wC) q])
  have hy1 : ‖wB‖ ≤ 1 := le_one_of_rpow_le_one hq0
    (by linarith [Real.rpow_nonneg (norm_nonneg wA) q, Real.rpow_nonneg (norm_nonneg wC) q])
  have hrev_u : (1 - ‖wA‖) ^ q ≤ ‖u' - wA‖ ^ q := by
    have hle : 1 - ‖wA‖ ≤ ‖u' - wA‖ := by
      have h := norm_sub_norm_le (e u).val wA
      rwa [(e u).property.1] at h
    exact Real.rpow_le_rpow (sub_nonneg.mpr hx1) hle hq0.le
  have hrev_v : (1 - ‖wB‖) ^ q ≤ ‖v' - wB‖ ^ q := by
    have hle : 1 - ‖wB‖ ≤ ‖v' - wB‖ := by
      have h := norm_sub_norm_le (e v).val wB
      rwa [(e v).property.1] at h
    exact Real.rpow_le_rpow (sub_nonneg.mpr hy1) hle hq0.le
  have hanti := strictAntiOn_one_sub_rpow_add hq1
  have ha_le : a ≤ ‖wA‖ := by
    by_contra hlt; push Not at hlt
    have hstrict := hanti ⟨norm_nonneg wA, hx1⟩ ⟨ha.le, ha1⟩ hlt
    linarith
  have hb_le : b ≤ ‖wB‖ := by
    by_contra hlt; push Not at hlt
    have hstrict := hanti ⟨norm_nonneg wB, hy1⟩ ⟨hb.le, hb1⟩ hlt
    linarith
  have haq_le : a ^ q ≤ ‖wA‖ ^ q := Real.rpow_le_rpow ha.le ha_le hq0.le
  have hbq_le : b ^ q ≤ ‖wB‖ ^ q := Real.rpow_le_rpow hb.le hb_le hq0.le
  have hwC0 : 0 ≤ ‖wC‖ ^ q := Real.rpow_nonneg (norm_nonneg wC) q
  have hx_eq : ‖wA‖ = a := by
    rcases eq_or_lt_of_le ha_le with heq | hlt
    · exact heq.symm
    · linarith [Real.rpow_lt_rpow ha.le hlt hq0]
  have hy_eq : ‖wB‖ = b := by
    rcases eq_or_lt_of_le hb_le with heq | hlt
    · exact heq.symm
    · linarith [Real.rpow_lt_rpow hb.le hlt hq0]
  have hwC_zero : wC = 0 := by
    have hr0 : ‖wC‖ ^ q = (0 : ℝ) ^ q := by
      rw [Real.zero_rpow hq0.ne']
      linarith [hx_eq ▸ haq_le, hy_eq ▸ hbq_le]
    exact norm_eq_zero.mp (eq_of_rpow_eq (norm_nonneg wC) le_rfl hq0 hr0)
  have : StrictConvexSpace ℝ (Lp ℝ p ν) := MeasureTheory.Lp.strictConvexSpace hp1 hp_top
  have hwA_eq : wA = a • u' := eq_smul_of_norm_sub_rpow hq0 ha1 (e u).property.1 hx_eq
    (by rw [hx_eq] at hsub_u; linarith)
  have hwB_eq : wB = b • v' := eq_smul_of_norm_sub_rpow hq0 hb1 (e v).property.1 hy_eq
    (by rw [hy_eq] at hsub_v; linarith)
  change w' = a • u' + b • v'
  rw [hw_sum, hwA_eq, hwB_eq, hwC_zero, add_zero]

private noncomputable def toPosUnitSphereLp {u : Lp ℝ p μ} (hu : 0 ≤ u) (hne : u ≠ 0) :
    NormedSpace.positiveUnitSphere (Lp ℝ p μ) :=
  ⟨‖u‖⁻¹ • u, by
    rw [NormedSpace.mem_positiveUnitSphere_iff]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hne
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr hn.le) hu⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩

private noncomputable def coneExtend
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    (u : Lp ℝ p μ) : Lp ℝ p ν := by
  classical
  exact if hu : 0 ≤ u ∧ u ≠ 0 then ‖u‖ • (e (toPosUnitSphereLp hu.1 hu.2)).val else 0

private lemma coneExtend_zero
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)) :
    coneExtend e 0 = 0 := by
  classical
  dsimp only [coneExtend]
  split_ifs with h
  · exact False.elim (h.2 rfl)
  · rfl

private lemma coneExtend_sphere
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    (x : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) :
    coneExtend e x.val = (e x).val := by
  classical
  have hx_ne : x.val ≠ 0 := fun h0 ↦
    zero_ne_one ((by rw [h0, norm_zero] : ‖x.val‖ = 0).symm.trans x.property.1)
  dsimp only [coneExtend]
  split_ifs with h
  · have hsub : toPosUnitSphereLp h.1 h.2 = x := by
      ext1; change ‖x.val‖⁻¹ • x.val = x.val; simp [x.property.1]
    rw [hsub, x.property.1, one_smul]
  · exact False.elim (h ⟨x.property.2, hx_ne⟩)

private lemma coneExtend_nonneg
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {u : Lp ℝ p μ} : 0 ≤ coneExtend e u := by
  classical
  dsimp only [coneExtend]
  split_ifs with h
  · exact smul_nonneg (norm_nonneg u) (e _).property.2
  · exact le_rfl

private lemma coneExtend_norm
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {u : Lp ℝ p μ} (hu : 0 ≤ u) : ‖coneExtend e u‖ = ‖u‖ := by
  classical
  dsimp only [coneExtend]
  split_ifs with h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u), (e _).property.1, mul_one]
  · have hu0 : u = 0 := by by_contra hne; exact h ⟨hu, hne⟩
    rw [hu0, norm_zero, norm_zero]

private lemma coneExtend_smul
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {r : ℝ} {u : Lp ℝ p μ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    coneExtend e (r • u) = r • coneExtend e u := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_smul, zero_smul, coneExtend_zero]
  · by_cases hu0 : u = 0
    · rw [hu0, smul_zero, coneExtend_zero, smul_zero]
    · classical
      have hru_ne : r • u ≠ 0 := smul_ne_zero hr_pos.ne' hu0
      have hru_nonneg : 0 ≤ r • u := smul_nonneg hr hu
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      dsimp only [coneExtend]
      split_ifs with h1 h2 h2
      · have hnorm_ru : ‖r • u‖ = r * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        have hsub : toPosUnitSphereLp h1.1 h1.2 = toPosUnitSphereLp h2.1 h2.2 := by
          ext1; change ‖r • u‖⁻¹ • (r • u) = ‖u‖⁻¹ • u
          rw [hnorm_ru, mul_inv_rev, smul_smul]
          congr 1; field_simp [hr_pos.ne', hn.ne']
        rw [hsub, hnorm_ru, mul_smul]
      · exact False.elim (h2 ⟨hu, hu0⟩)
      · exact False.elim (h1 ⟨hru_nonneg, hru_ne⟩)
      · exact False.elim (h2 ⟨hu, hu0⟩)

private lemma coneExtend_symm_apply
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {u : Lp ℝ p μ} (hu : 0 ≤ u) :
    coneExtend e.symm (coneExtend e u) = u := by
  by_cases hu0 : u = 0
  · rw [hu0, coneExtend_zero, coneExtend_zero]
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let xu := toPosUnitSphereLp hu hu0
    have hu_eq : u = ‖u‖ • xu.val := (smul_inv_smul₀ hn.ne' u).symm
    calc coneExtend e.symm (coneExtend e u)
        = coneExtend e.symm (coneExtend e (‖u‖ • xu.val)) :=
          congrArg (fun z ↦ coneExtend e.symm (coneExtend e z)) hu_eq
      _ = ‖u‖ • (e.symm (e xu)).val := by
          rw [coneExtend_smul e hn.le xu.property.2, coneExtend_sphere e xu,
            coneExtend_smul e.symm hn.le (e xu).property.2, coneExtend_sphere e.symm (e xu)]
      _ = u := by rw [e.symm_apply_apply, ← hu_eq]

private lemma coneExtend_continuousOn
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)) :
    ContinuousOn (coneExtend e) {u : Lp ℝ p μ | 0 ≤ u} := by
  have hlip : ∀ u ∈ {w : Lp ℝ p μ | 0 ≤ w}, ∀ v ∈ {w : Lp ℝ p μ | 0 ≤ w},
      ‖coneExtend e u - coneExtend e v‖ ≤ 3 * ‖u - v‖ := by
    intro u hu v hv
    by_cases hu0 : u = 0
    · rw [hu0, coneExtend_zero, zero_sub, zero_sub, norm_neg, norm_neg, coneExtend_norm e hv]
      linarith [norm_nonneg v]
    · by_cases hv0 : v = 0
      · rw [hv0, coneExtend_zero, sub_zero, sub_zero, coneExtend_norm e hu]
        linarith [norm_nonneg u]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let xu := toPosUnitSphereLp hu hu0
        let xv := toPosUnitSphereLp hv hv0
        have hFu : coneExtend e u = ‖u‖ • (e xu).val := by
          rw [← coneExtend_sphere e xu, ← coneExtend_smul e hnu.le xu.property.2]
          exact congrArg (coneExtend e) (smul_inv_smul₀ hnu.ne' u).symm
        have hFv : coneExtend e v = ‖v‖ • (e xv).val := by
          rw [← coneExtend_sphere e xv, ← coneExtend_smul e hnv.le xv.property.2]
          exact congrArg (coneExtend e) (smul_inv_smul₀ hnv.ne' v).symm
        rw [hFu, hFv]
        have hsplit : ‖u‖ • (e xu).val - ‖v‖ • (e xv).val =
            (‖u‖ - ‖v‖) • (e xu).val + ‖v‖ • ((e xu).val - (e xv).val) := by module
        have hiso_uv : ‖(e xu).val - (e xv).val‖ = ‖xu.val - xv.val‖ := by
          rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, ← Subtype.dist_eq, ← Subtype.dist_eq]
          exact e.dist_eq xu xv
        have hscaled : ‖v‖ * ‖xu.val - xv.val‖ = ‖(‖v‖ * ‖u‖⁻¹) • u - v‖ := by
          have hid : ‖v‖ • (xu.val - xv.val) = (‖v‖ * ‖u‖⁻¹) • u - v := by
            change ‖v‖ • (‖u‖⁻¹ • u - ‖v‖⁻¹ • v) = (‖v‖ * ‖u‖⁻¹) • u - v
            rw [smul_sub, smul_smul, smul_inv_smul₀ hnv.ne']
          rw [← hid, norm_smul, Real.norm_eq_abs, abs_of_pos hnv]
        have hscaled_le : ‖(‖v‖ * ‖u‖⁻¹) • u - v‖ ≤ |‖v‖ - ‖u‖| + ‖u - v‖ := by
          have hrew : (‖v‖ * ‖u‖⁻¹) • u - v = (‖v‖ * ‖u‖⁻¹ - 1) • u + (u - v) := by module
          rw [hrew]
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [norm_smul, Real.norm_eq_abs]
          have hmul : |‖v‖ * ‖u‖⁻¹ - 1| * ‖u‖ = |(‖v‖ * ‖u‖⁻¹ - 1) * ‖u‖| := by
            rw [abs_mul, abs_of_pos hnu]
          have hsimp : (‖v‖ * ‖u‖⁻¹ - 1) * ‖u‖ = ‖v‖ - ‖u‖ := by field_simp [hnu.ne']
          rw [hmul, hsimp]
        calc ‖‖u‖ • (e xu).val - ‖v‖ • (e xv).val‖
            = ‖(‖u‖ - ‖v‖) • (e xu).val + ‖v‖ • ((e xu).val - (e xv).val)‖ := by rw [hsplit]
          _ ≤ ‖(‖u‖ - ‖v‖) • (e xu).val‖ + ‖‖v‖ • ((e xu).val - (e xv).val)‖ := norm_add_le _ _
          _ = |‖u‖ - ‖v‖| + ‖v‖ * ‖xu.val - xv.val‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnv,
                (e xu).property.1, mul_one, hiso_uv]
          _ = |‖u‖ - ‖v‖| + ‖(‖v‖ * ‖u‖⁻¹) • u - v‖ := by rw [hscaled]
          _ ≤ ‖u - v‖ + (‖u - v‖ + ‖u - v‖) := by
              refine add_le_add (abs_norm_sub_norm_le u v)
                (hscaled_le.trans (add_le_add ?_ le_rfl))
              rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
          _ = 3 * ‖u - v‖ := by ring
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / 3, by positivity, fun v hv hdist ↦ ?_⟩
  rw [dist_eq_norm_sub] at hdist ⊢
  calc ‖coneExtend e v - coneExtend e u‖
      ≤ 3 * ‖v - u‖ := hlip v hv u hu
    _ < 3 * (ε / 3) := mul_lt_mul_of_pos_left hdist (by norm_num)
    _ = ε := by ring

private lemma coneExtend_disj_add (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {u v : Lp ℝ p μ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ⊓ v = 0) :
    coneExtend e (u + v) = coneExtend e u + coneExtend e v := by
  by_cases hu0 : u = 0
  · rw [hu0, zero_add, coneExtend_zero, zero_add]
  · by_cases hv0 : v = 0
    · rw [hv0, add_zero, coneExtend_zero, add_zero]
    · have hq0 : 0 < p.toReal := zero_lt_one.trans (one_lt_toReal_of_lt hp1 hp_top)
      let q : ℝ := p.toReal
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hsum_rpow : ‖u + v‖ ^ q = ‖u‖ ^ q + ‖v‖ ^ q :=
        norm_add_rpow_of_ae_eq_zero_or hp1 hp_top (ae_eq_zero_or_of_inf_eq_zero huv)
      have hc_rpow_pos : 0 < ‖u + v‖ ^ q := by
        rw [hsum_rpow]
        exact add_pos (Real.rpow_pos_of_pos hnu q) (Real.rpow_pos_of_pos hnv q)
      have hc_pos : 0 < ‖u + v‖ := by
        by_contra hle; push Not at hle
        have hc0 : ‖u + v‖ = 0 := le_antisymm hle (norm_nonneg _)
        rw [hc0, Real.zero_rpow hq0.ne'] at hc_rpow_pos
        exact lt_irrefl 0 hc_rpow_pos
      let xu := toPosUnitSphereLp hu hu0
      let xv := toPosUnitSphereLp hv hv0
      have hxu_xv : xu.val ⊓ xv.val = 0 := by
        ext1
        filter_upwards [Lp.coeFn_inf xu.val xv.val, Lp.coeFn_smul ‖u‖⁻¹ u, Lp.coeFn_smul ‖v‖⁻¹ v,
          ae_eq_zero_or_of_inf_eq_zero huv, (Lp.coeFn_nonneg u).mpr hu,
          (Lp.coeFn_nonneg v).mpr hv, Lp.coeFn_zero ℝ p μ]
          with ω hinf hsu hsv hor huω hvω hz
        rw [Pi.zero_apply] at huω hvω
        rw [hinf, Pi.inf_apply, hz, Pi.zero_apply]
        change min ((‖u‖⁻¹ • u) ω) ((‖v‖⁻¹ • v) ω) = 0
        rw [hsu, hsv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        rcases hor with huω0 | hvω0
        · rw [huω0, mul_zero, min_eq_left (mul_nonneg (inv_nonneg.mpr hnv.le) hvω)]
        · rw [hvω0, mul_zero, min_eq_right (mul_nonneg (inv_nonneg.mpr hnu.le) huω)]
      let a : ℝ := ‖u‖ / ‖u + v‖
      let b : ℝ := ‖v‖ / ‖u + v‖
      have ha : 0 < a := div_pos hnu hc_pos
      have hb : 0 < b := div_pos hnv hc_pos
      have hab : a ^ q + b ^ q = 1 := by
        dsimp only [a, b]
        rw [Real.div_rpow hnu.le hc_pos.le, Real.div_rpow hnv.le hc_pos.le, ← add_div,
          ← hsum_rpow, div_self hc_rpow_pos.ne']
      let w := disjSphereComb hp1 hp_top xu xv hxu_xv ha.le hb.le hab
      have huv_eq : u + v = ‖u + v‖ • w.val := by
        change u + v = ‖u + v‖ • (a • (‖u‖⁻¹ • u) + b • (‖v‖⁻¹ • v))
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hc1 : ‖u + v‖ * a * ‖u‖⁻¹ = 1 := by dsimp only [a]; field_simp [hc_pos.ne', hnu.ne']
        have hc2 : ‖u + v‖ * b * ‖v‖⁻¹ = 1 := by dsimp only [b]; field_simp [hc_pos.ne', hnv.ne']
        rw [hc1, hc2, one_smul, one_smul]
      have hFu : coneExtend e u = ‖u‖ • (e xu).val := by
        rw [← coneExtend_sphere e xu, ← coneExtend_smul e hnu.le xu.property.2]
        exact congrArg (coneExtend e) (smul_inv_smul₀ hnu.ne' u).symm
      have hFv : coneExtend e v = ‖v‖ • (e xv).val := by
        rw [← coneExtend_sphere e xv, ← coneExtend_smul e hnv.le xv.property.2]
        exact congrArg (coneExtend e) (smul_inv_smul₀ hnv.ne' v).symm
      rw [huv_eq, coneExtend_smul e hc_pos.le w.property.2, coneExtend_sphere e w,
        isometryEquiv_map_disjSphereComb hp1 hp_top e xu xv hxu_xv ha hb hab,
        smul_add, smul_smul, smul_smul, hFu, hFv]
      have hd1 : ‖u + v‖ * a = ‖u‖ := by dsimp only [a]; field_simp [hc_pos.ne']
      have hd2 : ‖u + v‖ * b = ‖v‖ := by dsimp only [b]; field_simp [hc_pos.ne']
      rw [hd1, hd2]

/-- Every surjective isometry between the positive unit spheres of real $L^p$ spaces (`1 < p < ∞`)
extends uniquely to a surjective real-linear isometric order isomorphism on the whole spaces. -/
theorem existsUnique_linearIsometryEquiv_of_positiveUnitSphere_of_lt
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Δ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! T : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν,
      (∀ u, 0 ≤ T u ↔ 0 ≤ u) ∧
        ∀ x : NormedSpace.positiveUnitSphere (Lp ℝ p μ), T x.val = (Δ x).val := by
  let e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ p ν) :=
    { Equiv.ofBijective Δ ⟨hiso.injective, hsurj⟩ with isometry_toFun := hiso }
  have hGF : ∀ {v : Lp ℝ p ν}, 0 ≤ v → coneExtend e (coneExtend e.symm v) = v := fun hv ↦ by
    simpa only [IsometryEquiv.symm_symm] using coneExtend_symm_apply e.symm hv
  let T := linearIsometryEquivOfPositiveCone hp_top (coneExtend e)
    (coneExtend e.symm) (fun _ ↦ coneExtend_nonneg e) (fun _ ↦ coneExtend_nonneg e.symm)
    (coneExtend_symm_apply e) hGF (coneExtend_norm e) (coneExtend_smul e)
    (coneExtend_continuousOn e) (coneExtend_disj_add hp1 hp_top e)
  have hT_eq : ∀ x : NormedSpace.positiveUnitSphere (Lp ℝ p μ), T x.val = (Δ x).val := fun x ↦ by
    change linearIsometryEquivOfPositiveCone _ _ _ _ _ _ _ _ _ _ _ x.val = (Δ x).val
    rw [linearIsometryEquivOfPositiveCone_apply_of_nonneg hp_top (coneExtend e)
      (coneExtend e.symm) (fun _ ↦ coneExtend_nonneg e) (fun _ ↦ coneExtend_nonneg e.symm)
      (coneExtend_symm_apply e) hGF (coneExtend_norm e) (coneExtend_smul e)
      (coneExtend_continuousOn e) (coneExtend_disj_add hp1 hp_top e) x.property.2]
    exact coneExtend_sphere e x
  refine ⟨T, ⟨linearIsometryEquivOfPositiveCone_nonneg_iff hp_top (coneExtend e)
    (coneExtend e.symm) (fun _ ↦ coneExtend_nonneg e) (fun _ ↦ coneExtend_nonneg e.symm)
    (coneExtend_symm_apply e) hGF (coneExtend_norm e) (coneExtend_smul e)
    (coneExtend_continuousOn e) (coneExtend_disj_add hp1 hp_top e), hT_eq⟩, fun S ⟨_, hS_eq⟩ ↦ ?_⟩
  have hcone : ∀ u : Lp ℝ p μ, 0 ≤ u → S u = T u := fun u hu ↦ by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let xu := toPosUnitSphereLp hu hu0
      have hu_eq : u = ‖u‖ • xu.val := (smul_inv_smul₀ hn.ne' u).symm
      calc S u = S (‖u‖ • xu.val) := congrArg S hu_eq
        _ = ‖u‖ • S xu.val := map_smul S _ _
        _ = ‖u‖ • T xu.val := by rw [hS_eq xu, hT_eq xu]
        _ = T (‖u‖ • xu.val) := (map_smul T _ _).symm
        _ = T u := congrArg T hu_eq.symm
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [eq_posPart_sub_negPart_lp f, map_sub, map_sub, hcone _ le_sup_right, hcone _ le_sup_right]

/-- Every surjective isometry between the positive unit spheres of complex $L^p$ spaces
(`1 < p < ∞`) extends uniquely to a complex-linear isometric order isomorphism on the whole
spaces. -/
theorem existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_of_lt
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℂ p ν)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν,
      NormedSpace.IsComplexLinearIsometricOrderIso Φ ∧
        ∀ x : NormedSpace.positiveUnitSphere (Lp ℂ p μ), Φ x.val = (Δ x).val := by
  let e₁ := realPositiveUnitSphereEquiv (μ := μ) (p := p)
  let e₂ := realPositiveUnitSphereEquiv (μ := ν) (p := p)
  let Δ₀ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν) :=
    fun u ↦ e₂.symm (Δ (e₁ u))
  obtain ⟨T₀, ⟨hT₀_ord, hT₀_eq⟩, _⟩ :=
    existsUnique_linearIsometryEquiv_of_positiveUnitSphere_of_lt hp1 hp_top (Δ := Δ₀)
      (e₂.symm.surjective.comp (hsurj.comp e₁.surjective))
      (e₂.symm.isometry.comp (hiso.comp e₁.isometry))
  let Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν := complexifyOrderIso T₀ hT₀_ord
  have hΦ_sphere : ∀ x : NormedSpace.positiveUnitSphere (Lp ℂ p μ),
      Φ x.val = (Δ x).val := fun x ↦ by
    let u : NormedSpace.positiveUnitSphere (Lp ℝ p μ) := e₁.symm x
    have hxu : x = e₁ u := (e₁.apply_symm_apply x).symm
    have hval : x.val = ofRealLI ℂ p μ u.val :=
      (congrArg Subtype.val hxu).trans (realPositiveUnitSphereEquiv_coe u)
    calc Φ x.val = complexifyOrderIso T₀ hT₀_ord (ofRealLI ℂ p μ u.val) := by rw [hval]
      _ = ofRealLI ℂ p ν (T₀ u.val) := complexifyOrderIso_ofReal T₀ hT₀_ord u.val
      _ = ofRealLI ℂ p ν (Δ₀ u).val := by rw [hT₀_eq u]
      _ = (e₂ (Δ₀ u)).val := (realPositiveUnitSphereEquiv_coe (Δ₀ u)).symm
      _ = (Δ x).val := by
          change (e₂ (e₂.symm (Δ (e₁ u)))).val = (Δ x).val
          rw [e₂.apply_symm_apply, ← hxu]
  refine ⟨Φ, ⟨complexifyOrderIso_isOrderIso T₀ hT₀_ord, hΦ_sphere⟩, fun Ψ ⟨_, hΨ_sphere⟩ ↦ ?_⟩
  have hlin := eq_of_eqOn_positiveUnitSphere Ψ.toLinearIsometry.toLinearMap
    Φ.toLinearIsometry.toLinearMap fun w hw ↦ (hΨ_sphere ⟨w, hw⟩).trans (hΦ_sphere ⟨w, hw⟩).symm
  exact LinearIsometryEquiv.ext fun f ↦ LinearMap.congr_fun hlin f

/-- Unified positive-sphere Tingley extension theorem on complex $L^p$ spaces (`1 ≤ p ≤ ∞`):
every surjective isometry between the positive unit spheres of `Lp ℂ p μ` and `Lp ℂ p ν` extends
uniquely to a complex-linear isometric order isomorphism `Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν`. -/
theorem existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℂ p ν)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν,
      NormedSpace.IsComplexLinearIsometricOrderIso Φ ∧
        ∀ x : NormedSpace.positiveUnitSphere (Lp ℂ p μ), Φ x.val = (Δ x).val := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with hp1 | hp1
  · subst hp1
    exact existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_one hsurj hiso
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · exact existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_top hsurj hiso
    · exact existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_of_lt
        hp1 hp_top hsurj hiso

end StrictlyConvexLpPositiveSphere

end MeasureTheory.Lp
