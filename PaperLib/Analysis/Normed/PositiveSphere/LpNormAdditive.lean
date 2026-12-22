/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.PositiveSphere.LpConeExtension

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Uniform.Function
import Mathlib.Analysis.Convex.Uniform.Space
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Norm-Additive Positive-Sphere Isometric Extension on $L^p$ ($1 < p < \infty$)

This module proves that for $1 < p < \infty$ and arbitrary measure spaces $(X, \mu)$ and
$(Y, \nu)$, every surjective norm-additive map between the positive unit spheres of real or
complex $L^p$ spaces extends uniquely to a real- or complex-linear isometric order isomorphism
on the whole spaces:

1. **Real $L^p$ norm-additive extension (`1 < p < ∞`)**:
   - `MeasureTheory.Lp.existsUnique_linearIsometryEquiv_of_isNormAdditiveMap`: every surjective
     norm-additive map `φ : S(Lp ℝ p μ)⁺ → S(Lp ℝ p ν)⁺` extends uniquely to a surjective
     real-linear isometric order isomorphism `T : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν`.
2. **Complex $L^p$ norm-additive extension (`1 < p < ∞`)**:
   - `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_isNormAdditiveMap`: every
     surjective norm-additive map `φ : S(Lp ℂ p μ)⁺ → S(Lp ℂ p ν)⁺` extends uniquely to a
     complex-linear isometric order isomorphism `Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν`.

All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.Lp.existsUnique_linearIsometryEquiv_of_isNormAdditiveMap`
* `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_isNormAdditiveMap`

## References

* Min-Ruei Lin, *Metric Rigidity in Anchored Sobolev Spaces on Intervals*, arXiv:2607.27646
  (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal Topology

namespace MeasureTheory.Lp

section RealPowInequalities

private lemma one_lt_toReal {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1

private lemma isNormAdditiveMap_apply {E F : Type*} [Add E] [Norm E] [Add F] [Norm F]
    {A : Set E} {B : Set F} {ψ : A → B} (hψ : NormedSpace.IsNormAdditiveMap ψ) (x y : A) :
    ‖(ψ x : F) + (ψ y : F)‖ = ‖(x : E) + (y : E)‖ := by
  rw [NormedSpace.isNormAdditiveMap_iff] at hψ
  exact hψ x y

private lemma rpow_le_one_of_le {q t : ℝ} (hq0 : 0 < q) (ht0 : 0 ≤ t) (htq : t ^ q ≤ 1) :
    t ≤ 1 := by
  calc t = (t ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv ht0 hq0.ne').symm
    _ ≤ 1 ^ q⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg ht0 q) htq (inv_nonneg.mpr hq0.le)
    _ = 1 := Real.one_rpow _

private lemma add_rpow_lt_rpow_add_of_pos {q s t : ℝ} (hq : 1 < q) (hs : 0 < s) (ht : 0 < t) :
    s ^ q + t ^ q < (s + t) ^ q := by
  have hst : 0 < s + t := add_pos hs ht
  have hu0 : 0 < s / (s + t) := div_pos hs hst
  have hu1 : s / (s + t) < 1 := (div_lt_one hst).mpr (lt_add_of_pos_right s ht)
  have hv0 : 0 < t / (s + t) := div_pos ht hst
  have hv1 : t / (s + t) < 1 := (div_lt_one hst).mpr (lt_add_of_pos_left t hs)
  have hsum_lt : (s / (s + t)) ^ q + (t / (s + t)) ^ q < 1 := by
    calc (s / (s + t)) ^ q + (t / (s + t)) ^ q
        < s / (s + t) + t / (s + t) :=
          add_lt_add (Real.rpow_lt_self_of_lt_one hu0 hu1 hq)
            (Real.rpow_lt_self_of_lt_one hv0 hv1 hq)
      _ = 1 := by rw [← add_div, div_self hst.ne']
  rw [Real.div_rpow hs.le hst.le q, Real.div_rpow ht.le hst.le q, ← add_div] at hsum_lt
  exact (div_lt_one (Real.rpow_pos_of_pos hst q)).mp hsum_lt

private lemma add_rpow_le_rpow_add {q s t : ℝ} (hq : 1 < q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ q + t ^ q ≤ (s + t) ^ q := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Real.zero_rpow hq0]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow hq0]
    · exact (add_rpow_lt_rpow_add_of_pos hq hs_pos ht_pos).le

private lemma add_rpow_eq_rpow_add_iff {q s t : ℝ} (hq : 1 < q) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ q + t ^ q = (s + t) ^ q ↔ min s t = 0 := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  refine ⟨fun heq ↦ ?_, fun hmin ↦ ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact min_eq_left ht
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact min_eq_right hs
      · exact False.elim ((add_rpow_lt_rpow_add_of_pos hq hs_pos ht_pos).ne heq)
  · rcases min_cases s t with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm.symm.trans hmin, Real.zero_rpow hq0, zero_add, zero_add]
    · rw [hm.symm.trans hmin, Real.zero_rpow hq0, add_zero, add_zero]

private lemma strictMonoOn_rpow_add_one_sub {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (fun t : ℝ ↦ (t + 1) ^ q + (1 - t ^ q)) (Set.Icc 0 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hcont : Continuous (fun t : ℝ ↦ (t + 1) ^ q + (1 - t ^ q)) :=
    ((continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hq0.le).add
      (continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le))
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd1 : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ q) (1 * q * (t + 1) ^ (q - 1)) t :=
    ((hasDerivAt_id t).add_const (1 : ℝ)).rpow_const (Or.inr hq.le)
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ q) (0 - 1 * q * t ^ (q - 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).rpow_const (Or.inr hq.le))
  have hd : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ q + (1 - s ^ q))
      (1 * q * (t + 1) ^ (q - 1) + (0 - 1 * q * t ^ (q - 1))) t := hd1.add hd2
  rw [hd.deriv]
  have hpow_lt : t ^ (q - 1) < (t + 1) ^ (q - 1) :=
    Real.rpow_lt_rpow ht.1.le (by linarith) (sub_pos.mpr hq)
  have hpos : 0 < q * ((t + 1) ^ (q - 1) - t ^ (q - 1)) :=
    mul_pos hq0 (sub_pos.mpr hpow_lt)
  linarith

end RealPowInequalities

section ConvexityAndDisjointness

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}

private lemma eq_posPart_sub_negPart (u : Lp ℝ p μ) : u = (u ⊔ 0) - ((-u) ⊔ 0) := by
  ext1
  filter_upwards [Lp.coeFn_sub (u ⊔ 0) ((-u) ⊔ 0), Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
    Lp.coeFn_zero ℝ p μ, Lp.coeFn_neg u] with x hs h1 h2 h0 hneg
  rw [hs, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
  rcases le_total 0 (u x) with hux | hux
  · rw [max_eq_left hux, max_eq_right (neg_nonpos.mpr hux), sub_zero]
  · rw [max_eq_right hux, max_eq_left (neg_nonneg.mpr hux), zero_sub, neg_neg]

private lemma inf_add_eq_zero_of_inf_eq_zero {a b₁ b₂ : Lp ℝ p μ}
    (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (h1 : a ⊓ b₁ = 0) (h2 : a ⊓ b₂ = 0) :
    a ⊓ (b₁ + b₂) = 0 := by
  ext1
  have h1' : ⇑(a ⊓ b₁) =ᵐ[μ] ⇑(0 : Lp ℝ p μ) := by rw [h1]
  have h2' : ⇑(a ⊓ b₂) =ᵐ[μ] ⇑(0 : Lp ℝ p μ) := by rw [h2]
  filter_upwards [Lp.coeFn_inf a (b₁ + b₂), Lp.coeFn_add b₁ b₂, Lp.coeFn_inf a b₁,
    Lp.coeFn_inf a b₂, h1', h2', Lp.coeFn_zero ℝ p μ, (Lp.coeFn_nonneg a).mpr ha,
    (Lp.coeFn_nonneg b₁).mpr hb₁, (Lp.coeFn_nonneg b₂).mpr hb₂]
    with x hinf hadd hi1 hi2 hz1 hz2 hz ha0 hb10 hb20
  rw [Pi.zero_apply] at ha0 hb10 hb20
  rw [hinf, Pi.inf_apply, hadd, Pi.add_apply, hz, Pi.zero_apply]
  have hm1 : min (a x) (b₁ x) = 0 := by rw [← Pi.inf_apply, ← hi1, hz1, hz, Pi.zero_apply]
  have hm2 : min (a x) (b₂ x) = 0 := by rw [← Pi.inf_apply, ← hi2, hz2, hz, Pi.zero_apply]
  rcases eq_or_lt_of_le ha0 with hax | hax
  · rw [← hax, min_eq_left (add_nonneg hb10 hb20)]
  · have hb1x : b₁ x = 0 := by
      rcases min_cases (a x) (b₁ x) with ⟨he, _⟩ | ⟨he, _⟩
      · linarith
      · exact he.symm.trans hm1
    have hb2x : b₂ x = 0 := by
      rcases min_cases (a x) (b₂ x) with ⟨he, _⟩ | ⟨he, _⟩
      · linarith
      · exact he.symm.trans hm2
    rw [hb1x, hb2x, add_zero, min_eq_right ha0]

private lemma smul_inf_smul_eq_zero {r s : ℝ} {a b : Lp ℝ p μ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) :
    (r • a) ⊓ (s • b) = 0 := by
  ext1
  have hab' : ⇑(a ⊓ b) =ᵐ[μ] ⇑(0 : Lp ℝ p μ) := by rw [hab]
  filter_upwards [Lp.coeFn_inf (r • a) (s • b), Lp.coeFn_smul r a, Lp.coeFn_smul s b,
    Lp.coeFn_inf a b, hab', Lp.coeFn_zero ℝ p μ, (Lp.coeFn_nonneg a).mpr ha,
    (Lp.coeFn_nonneg b).mpr hb] with x hinf hra hsb hi hz h0 ha0 hb0
  rw [Pi.zero_apply] at ha0 hb0
  rw [hinf, Pi.inf_apply, hra, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    h0, Pi.zero_apply]
  have hm : min (a x) (b x) = 0 := by rw [← Pi.inf_apply, ← hi, hz, h0, Pi.zero_apply]
  rcases min_cases (a x) (b x) with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he.symm.trans hm, mul_zero, min_eq_left (mul_nonneg hs hb0)]
  · rw [he.symm.trans hm, mul_zero, min_eq_right (mul_nonneg hr ha0)]

private lemma eq_norm_smul_of_norm_add_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {x y : E} (hy : ‖y‖ = 1) (hadd : ‖x + y‖ = ‖x‖ + 1) :
    x = ‖x‖ • y := by
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy.symm ▸ one_ne_zero)
  have hray : SameRay ℝ x y := sameRay_iff_norm_add.mpr (by rw [hy]; exact hadd)
  obtain ⟨r, hr, rfl⟩ := hray.exists_nonneg_right hy0
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hy, mul_one]

variable [Fact (1 ≤ p)]

private noncomputable def toPosUnitSphere {u : Lp ℝ p μ} (hu : 0 ≤ u) (hne : u ≠ 0) :
    NormedSpace.positiveUnitSphere (Lp ℝ p μ) :=
  ⟨‖u‖⁻¹ • u, by
    rw [NormedSpace.mem_positiveUnitSphere_iff]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hne
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr hn.le) hu⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩

private lemma injective_of_isNormAdditiveMap (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {φ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hφ : NormedSpace.IsNormAdditiveMap φ) :
    Function.Injective φ := by
  let _ : StrictConvexSpace ℝ (Lp ℝ p μ) := Lp.strictConvexSpace hp1 hp_top
  intro x y hxy
  have hnorm : ‖x.val + y.val‖ = ‖x.val‖ + 1 := by
    calc ‖x.val + y.val‖
        = ‖(φ x).val + (φ y).val‖ := (isNormAdditiveMap_apply hφ x y).symm
      _ = ‖(2 : ℝ) • (φ y).val‖ := by rw [hxy, two_smul]
      _ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, (φ y).property.1, mul_one]
      _ = ‖x.val‖ + 1 := by rw [x.property.1]; norm_num
  ext1
  have heq := eq_norm_smul_of_norm_add_eq y.property.1 hnorm
  rw [x.property.1, one_smul] at heq
  exact heq

private lemma continuous_of_isNormAdditiveMap (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hψ : NormedSpace.IsNormAdditiveMap ψ) :
    Continuous ψ := by
  let _ : UniformConvexSpace (Lp ℝ p ν) := Lp.uniformConvexSpace hp1 hp_top
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_forall_sphere_dist_add_le_two_sub (E := Lp ℝ p ν) hε
  refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm_sub] at hyx ⊢
  have hsum_gt : 2 - δ < ‖(ψ y).val + (ψ x).val‖ := by
    have htwo : (2 : ℝ) = ‖(y.val + x.val) + (x.val - y.val)‖ := by
      have halg : (y.val + x.val) + (x.val - y.val) = (2 : ℝ) • x.val := by module
      rw [halg, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, x.property.1, mul_one]
    have htri : 2 ≤ ‖y.val + x.val‖ + ‖y.val - x.val‖ := by
      calc (2 : ℝ) = ‖(y.val + x.val) + (x.val - y.val)‖ := htwo
        _ ≤ ‖y.val + x.val‖ + ‖x.val - y.val‖ := norm_add_le _ _
        _ = ‖y.val + x.val‖ + ‖y.val - x.val‖ := by rw [norm_sub_rev]
    rw [isNormAdditiveMap_apply hψ y x]
    linarith
  by_contra hge
  push Not at hge
  exact (not_le_of_gt hsum_gt) (huc (ψ y).property.1 (ψ x).property.1 hge)

omit [Fact (1 ≤ p)] in
private lemma norm_rpow_add_eq_iff_inf_eq_zero (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {u v : Lp ℝ p μ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖u + v‖ ^ p.toReal = ‖u‖ ^ p.toReal + ‖v‖ ^ p.toReal ↔ u ⊓ v = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := one_lt_toReal hp1 hp_top
  have hint_u := (Lp.memLp u).integrable_norm_rpow hp0 hp_top
  have hint_v := (Lp.memLp v).integrable_norm_rpow hp0 hp_top
  have hint_uv := (Lp.memLp (u + v)).integrable_norm_rpow hp0 hp_top
  have hint_sum : Integrable (fun ω ↦ ‖u ω‖ ^ p.toReal + ‖v ω‖ ^ p.toReal) μ :=
    hint_u.add hint_v
  have hae_le : (fun ω ↦ ‖u ω‖ ^ p.toReal + ‖v ω‖ ^ p.toReal) ≤ᵐ[μ]
      fun ω ↦ ‖(u + v) ω‖ ^ p.toReal := by
    filter_upwards [Lp.coeFn_add u v, (Lp.coeFn_nonneg u).mpr hu,
      (Lp.coeFn_nonneg v).mpr hv] with ω hadd huω hvω
    rw [Pi.zero_apply] at huω hvω
    rw [hadd, Pi.add_apply, Real.norm_of_nonneg huω, Real.norm_of_nonneg hvω,
      Real.norm_of_nonneg (add_nonneg huω hvω)]
    exact add_rpow_le_rpow_add hq huω hvω
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top u,
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top v,
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (u + v),
    ← integral_add hint_u hint_v, eq_comm,
    integral_eq_iff_of_ae_le hint_sum hint_uv hae_le, Lp.ext_iff]
  refine ⟨fun hae ↦ ?_, fun hinf0 ↦ ?_⟩
  · filter_upwards [hae, Lp.coeFn_add u v, Lp.coeFn_inf u v, Lp.coeFn_zero ℝ p μ,
      (Lp.coeFn_nonneg u).mpr hu, (Lp.coeFn_nonneg v).mpr hv]
      with ω heq hadd hinf hz huω hvω
    rw [Pi.zero_apply] at huω hvω
    rw [hinf, Pi.inf_apply, hz, Pi.zero_apply]
    rw [hadd, Pi.add_apply, Real.norm_of_nonneg huω, Real.norm_of_nonneg hvω,
      Real.norm_of_nonneg (add_nonneg huω hvω)] at heq
    exact (add_rpow_eq_rpow_add_iff hq huω hvω).mp heq
  · filter_upwards [hinf0, Lp.coeFn_add u v, Lp.coeFn_inf u v, Lp.coeFn_zero ℝ p μ,
      (Lp.coeFn_nonneg u).mpr hu, (Lp.coeFn_nonneg v).mpr hv]
      with ω hmin hadd hinf hz huω hvω
    rw [Pi.zero_apply] at huω hvω
    rw [hadd, Pi.add_apply, Real.norm_of_nonneg huω, Real.norm_of_nonneg hvω,
      Real.norm_of_nonneg (add_nonneg huω hvω)]
    have hm : min (u ω) (v ω) = 0 := by rw [← Pi.inf_apply, ← hinf, hmin, hz, Pi.zero_apply]
    exact (add_rpow_eq_rpow_add_iff hq huω hvω).mpr hm

private lemma inf_eq_zero_iff_norm_add (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {x y : NormedSpace.positiveUnitSphere (Lp ℝ p μ)} :
    x.val ⊓ y.val = 0 ↔ ‖x.val + y.val‖ = (2 : ℝ) ^ (1 / p.toReal) := by
  have hq0 : p.toReal ≠ 0 := (zero_lt_one.trans (one_lt_toReal hp1 hp_top)).ne'
  rw [← norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top x.property.2 y.property.2, x.property.1,
    y.property.1, Real.one_rpow, one_div]
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  rw [htwo]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.rpow_inv_rpow (by norm_num) hq0]⟩
  calc ‖x.val + y.val‖
      = (‖x.val + y.val‖ ^ p.toReal) ^ p.toReal⁻¹ :=
        (Real.rpow_rpow_inv (norm_nonneg _) hq0).symm
    _ = (2 : ℝ) ^ p.toReal⁻¹ := by rw [h]

private lemma map_inf_eq_zero_iff_of_isNormAdditiveMap (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hψ : NormedSpace.IsNormAdditiveMap ψ)
    {x y : NormedSpace.positiveUnitSphere (Lp ℝ p μ)} :
    (ψ x).val ⊓ (ψ y).val = 0 ↔ x.val ⊓ y.val = 0 := by
  rw [inf_eq_zero_iff_norm_add hp1 hp_top, inf_eq_zero_iff_norm_add hp1 hp_top,
    isNormAdditiveMap_apply hψ x y]

end ConvexityAndDisjointness

section DisjointSphereCombination

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def disjSphereComb (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {u v : NormedSpace.positiveUnitSphere (Lp ℝ p μ)} (huv : u.val ⊓ v.val = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ p.toReal + b ^ p.toReal = 1) :
    NormedSpace.positiveUnitSphere (Lp ℝ p μ) :=
  ⟨a • u.val + b • v.val, by
    rw [NormedSpace.mem_positiveUnitSphere_iff]
    have hq0 : p.toReal ≠ 0 := (zero_lt_one.trans (one_lt_toReal hp1 hp_top)).ne'
    have hdisj : (a • u.val) ⊓ (b • v.val) = 0 :=
      smul_inf_smul_eq_zero ha hb u.property.2 v.property.2 huv
    have hrpow : ‖a • u.val + b • v.val‖ ^ p.toReal = 1 := by
      rw [(norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top
          (smul_nonneg ha u.property.2) (smul_nonneg hb v.property.2)).mpr hdisj,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb, u.property.1, v.property.1, mul_one, mul_one, hab]
    refine ⟨?_, add_nonneg (smul_nonneg ha u.property.2) (smul_nonneg hb v.property.2)⟩
    calc ‖a • u.val + b • v.val‖
        = (‖a • u.val + b • v.val‖ ^ p.toReal) ^ p.toReal⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg _) hq0).symm
      _ = 1 := by rw [hrpow, Real.one_rpow]⟩

omit [Fact (1 ≤ p)] in
private lemma exists_disjoint_support_decomp {u' v' w' : Lp ℝ p ν}
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (hw' : 0 ≤ w') (huv' : u' ⊓ v' = 0) :
    ∃ wA wB wC : Lp ℝ p ν,
      0 ≤ wA ∧ 0 ≤ wB ∧ 0 ≤ wC ∧
      wA ⊓ wB = 0 ∧ wA ⊓ wC = 0 ∧ wB ⊓ wC = 0 ∧
      u' ⊓ wB = 0 ∧ u' ⊓ wC = 0 ∧ v' ⊓ wA = 0 ∧ v' ⊓ wC = 0 ∧
      w' = wA + wB + wC := by
  let gu : β → ℝ := (Lp.aestronglyMeasurable u').aemeasurable.mk u'
  let gv : β → ℝ := (Lp.aestronglyMeasurable v').aemeasurable.mk v'
  have hgu_meas : Measurable gu := (Lp.aestronglyMeasurable u').aemeasurable.measurable_mk
  have hgv_meas : Measurable gv := (Lp.aestronglyMeasurable v').aemeasurable.measurable_mk
  have hgu_ae : ⇑u' =ᵐ[ν] gu := (Lp.aestronglyMeasurable u').aemeasurable.ae_eq_mk
  have hgv_ae : ⇑v' =ᵐ[ν] gv := (Lp.aestronglyMeasurable v').aemeasurable.ae_eq_mk
  let A : Set β := {ω | 0 < gu ω}
  let B : Set β := {ω | 0 < gv ω} \ A
  let C : Set β := (A ∪ B)ᶜ
  have hA : MeasurableSet A := measurableSet_lt measurable_const hgu_meas
  have hB : MeasurableSet B := (measurableSet_lt measurable_const hgv_meas).diff hA
  have hC : MeasurableSet C := (hA.union hB).compl
  have hwA_mem : MemLp (A.indicator ⇑w') p ν := MemLp.indicator hA.nullMeasurableSet (Lp.memLp w')
  have hwB_mem : MemLp (B.indicator ⇑w') p ν := MemLp.indicator hB.nullMeasurableSet (Lp.memLp w')
  have hwC_mem : MemLp (C.indicator ⇑w') p ν := MemLp.indicator hC.nullMeasurableSet (Lp.memLp w')
  let wA : Lp ℝ p ν := hwA_mem.toLp (A.indicator ⇑w')
  let wB : Lp ℝ p ν := hwB_mem.toLp (B.indicator ⇑w')
  let wC : Lp ℝ p ν := hwC_mem.toLp (C.indicator ⇑w')
  have hnonneg_ind : ∀ {S : Set β} (hS : MemLp (S.indicator ⇑w') p ν),
      0 ≤ hS.toLp (S.indicator ⇑w') := fun {S} hS ↦ by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hS.coeFn_toLp, (Lp.coeFn_nonneg w').mpr hw'] with ω hω hwω
    rw [Pi.zero_apply] at hwω ⊢
    rw [hω]
    exact indicator_nonneg (fun _ _ ↦ hwω) ω
  have hdisj_ind : ∀ {S₁ S₂ : Set β} (hd : Disjoint S₁ S₂)
      (h1 : MemLp (S₁.indicator ⇑w') p ν) (h2 : MemLp (S₂.indicator ⇑w') p ν),
      h1.toLp (S₁.indicator ⇑w') ⊓ h2.toLp (S₂.indicator ⇑w') = 0 :=
    fun {S₁ S₂} hd h1 h2 ↦ by
      ext1
      filter_upwards [Lp.coeFn_inf (h1.toLp _) (h2.toLp _), h1.coeFn_toLp, h2.coeFn_toLp,
        Lp.coeFn_zero ℝ p ν, (Lp.coeFn_nonneg w').mpr hw'] with ω hinf hc1 hc2 hz hwω
      rw [Pi.zero_apply] at hwω
      rw [hinf, Pi.inf_apply, hc1, hc2, hz, Pi.zero_apply]
      by_cases hω1 : ω ∈ S₁
      · rw [indicator_of_mem hω1, indicator_of_notMem (Disjoint.notMem_of_mem_left hd hω1)]
        exact min_eq_right hwω
      · rw [indicator_of_notMem hω1]
        exact min_eq_left (indicator_nonneg (fun _ _ ↦ hwω) ω)
  have huv0 : ⇑(u' ⊓ v') =ᵐ[ν] ⇑(0 : Lp ℝ p ν) := by rw [huv']
  have hu'_supp : ∀ {S : Set β} (hSA : Disjoint A S) (hS : MemLp (S.indicator ⇑w') p ν),
      u' ⊓ hS.toLp (S.indicator ⇑w') = 0 := fun {S} hSA hS ↦ by
    ext1
    filter_upwards [Lp.coeFn_inf u' (hS.toLp _), hS.coeFn_toLp, Lp.coeFn_zero ℝ p ν,
      hgu_ae, (Lp.coeFn_nonneg u').mpr hu', (Lp.coeFn_nonneg w').mpr hw']
      with ω hinf hc hz hguω huω hwω
    rw [Pi.zero_apply] at huω hwω
    rw [hinf, Pi.inf_apply, hc, hz, Pi.zero_apply]
    by_cases hωS : ω ∈ S
    · have hu0 : u' ω = 0 :=
        le_antisymm (hguω.trans_le (not_lt.mp (Disjoint.notMem_of_mem_right hSA hωS))) huω
      rw [hu0]
      exact min_eq_left (indicator_nonneg (fun _ _ ↦ hwω) ω)
    · rw [indicator_of_notMem hωS]
      exact min_eq_right huω
  have hv'_supp : ∀ {S : Set β} (hSB : Disjoint B S) (hS : MemLp (S.indicator ⇑w') p ν),
      v' ⊓ hS.toLp (S.indicator ⇑w') = 0 := fun {S} hSB hS ↦ by
    ext1
    filter_upwards [Lp.coeFn_inf v' (hS.toLp _), hS.coeFn_toLp, Lp.coeFn_zero ℝ p ν,
      Lp.coeFn_inf u' v', huv0, hgu_ae, hgv_ae, (Lp.coeFn_nonneg v').mpr hv',
      (Lp.coeFn_nonneg w').mpr hw']
      with ω hinf hc hz hi huvω hguω hgvω hvω hwω
    rw [Pi.zero_apply] at hvω hwω
    rw [hinf, Pi.inf_apply, hc, hz, Pi.zero_apply]
    by_cases hωS : ω ∈ S
    · have hωB : ω ∉ B := Disjoint.notMem_of_mem_right hSB hωS
      have hv0 : v' ω = 0 := by
        by_cases hωA : ω ∈ A
        · have hu_pos : 0 < u' ω := by have hlt : 0 < gu ω := hωA; linarith
          have hmin : min (u' ω) (v' ω) = 0 := by
            rw [← Pi.inf_apply, ← hi, huvω, hz, Pi.zero_apply]
          rcases min_cases (u' ω) (v' ω) with ⟨he, _⟩ | ⟨he, _⟩
          · linarith
          · exact he.symm.trans hmin
        · exact le_antisymm (hgvω.trans_le (not_lt.mp fun hpos ↦ hωB ⟨hpos, hωA⟩)) hvω
      rw [hv0]
      exact min_eq_left (indicator_nonneg (fun _ _ ↦ hwω) ω)
    · rw [indicator_of_notMem hωS]
      exact min_eq_right hvω
  have hdAB : Disjoint A B := disjoint_sdiff_self_right
  have hdAC : Disjoint A C := disjoint_compl_right.mono_left subset_union_left
  have hdBC : Disjoint B C := disjoint_compl_right.mono_left subset_union_right
  refine ⟨wA, wB, wC, hnonneg_ind hwA_mem, hnonneg_ind hwB_mem, hnonneg_ind hwC_mem,
    hdisj_ind hdAB hwA_mem hwB_mem, hdisj_ind hdAC hwA_mem hwC_mem,
    hdisj_ind hdBC hwB_mem hwC_mem, hu'_supp hdAB hwB_mem, hu'_supp hdAC hwC_mem,
    hv'_supp hdAB.symm hwA_mem, hv'_supp hdBC hwC_mem, ?_⟩
  ext1
  filter_upwards [Lp.coeFn_add (wA + wB) wC, Lp.coeFn_add wA wB,
    hwA_mem.coeFn_toLp, hwB_mem.coeFn_toLp, hwC_mem.coeFn_toLp]
    with ω hadd1 hadd2 hcA hcB hcC
  rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hcA, hcB, hcC]
  by_cases hωA : ω ∈ A
  · have hωB : ω ∉ B := fun h ↦ h.2 hωA
    have hωC : ω ∉ C := fun h ↦ h (Or.inl hωA)
    simp [hωA, hωB, hωC]
  · by_cases hωB : ω ∈ B
    · have hωC : ω ∉ C := fun h ↦ h (Or.inr hωB)
      simp [hωA, hωB, hωC]
    · have hωC : ω ∈ C := fun h ↦ h.elim hωA hωB
      simp [hωA, hωB, hωC]

private lemma decomp_component_le_and_eq (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {s' wS wR : Lp ℝ p ν} (hs1 : ‖s'‖ = 1) (hs0 : 0 ≤ s') (hwS0 : 0 ≤ wS) (hwR0 : 0 ≤ wR)
    (hdSR : wS ⊓ wR = 0) (hd_sR : s' ⊓ wR = 0)
    (hnorm_tot : ‖wS‖ ^ p.toReal + ‖wR‖ ^ p.toReal = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hpow : ‖(wS + wR) + s'‖ ^ p.toReal = (c + 1) ^ p.toReal + (1 - c ^ p.toReal)) :
    c ≤ ‖wS‖ ∧ (‖wS‖ = c → wS = c • s') := by
  let _ : StrictConvexSpace ℝ (Lp ℝ p ν) := Lp.strictConvexSpace hp1 hp_top
  let q : ℝ := p.toReal
  have hq : 1 < q := one_lt_toReal hp1 hp_top
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hx1 : ‖wS‖ ≤ 1 := rpow_le_one_of_le hq0 (norm_nonneg wS)
    (by linarith [Real.rpow_nonneg (norm_nonneg wR) q])
  have hdecomp : ‖(wS + wR) + s'‖ ^ q = ‖wS + s'‖ ^ q + (1 - ‖wS‖ ^ q) := by
    have hrew : (wS + wR) + s' = (wS + s') + wR := by abel
    have hd_sum : (wS + s') ⊓ wR = 0 := by
      rw [inf_comm]
      exact inf_add_eq_zero_of_inf_eq_zero hwR0 hwS0 hs0
        (inf_comm wS wR ▸ hdSR) (inf_comm s' wR ▸ hd_sR)
    rw [hrew, (norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top (add_nonneg hwS0 hs0) hwR0).mpr hd_sum]
    change ‖wS + s'‖ ^ q + ‖wR‖ ^ q = ‖wS + s'‖ ^ q + (1 - ‖wS‖ ^ q)
    linarith
  have htri : ‖wS + s'‖ ≤ ‖wS‖ + 1 := by
    calc ‖wS + s'‖ ≤ ‖wS‖ + ‖s'‖ := norm_add_le _ _
      _ = ‖wS‖ + 1 := by rw [hs1]
  have hc_le : c ≤ ‖wS‖ := by
    have hg_le : (c + 1) ^ q + (1 - c ^ q) ≤ (‖wS‖ + 1) ^ q + (1 - ‖wS‖ ^ q) := by
      rw [← hpow, hdecomp]
      exact add_le_add (Real.rpow_le_rpow (norm_nonneg _) htri hq0.le) le_rfl
    by_contra hlt
    push Not at hlt
    exact (not_le_of_gt (strictMonoOn_rpow_add_one_sub hq ⟨norm_nonneg wS, hx1⟩ ⟨hc0, hc1⟩ hlt))
      hg_le
  refine ⟨hc_le, fun hxeq ↦ ?_⟩
  have hpow_eq : ‖wS + s'‖ ^ q = (c + 1) ^ q := by
    rw [hxeq] at hdecomp
    linarith
  have hnorm_eq : ‖wS + s'‖ = ‖wS‖ + 1 := by
    have h1 : ‖wS + s'‖ = c + 1 := by
      calc ‖wS + s'‖ = (‖wS + s'‖ ^ q) ^ q⁻¹ :=
            (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
        _ = ((c + 1) ^ q) ^ q⁻¹ := by rw [hpow_eq]
        _ = c + 1 := Real.rpow_rpow_inv (by linarith) hq0.ne'
    rw [h1, ← hxeq]
  rw [eq_norm_smul_of_norm_add_eq hs1 hnorm_eq, hxeq]

private lemma isNormAdditiveMap_disjSphereComb (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hψ : NormedSpace.IsNormAdditiveMap ψ)
    {u v : NormedSpace.positiveUnitSphere (Lp ℝ p μ)} (huv : u.val ⊓ v.val = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ p.toReal + b ^ p.toReal = 1) :
    (ψ (disjSphereComb hp1 hp_top huv ha.le hb.le hab)).val =
      a • (ψ u).val + b • (ψ v).val := by
  let q : ℝ := p.toReal
  have hq0 : 0 < q := zero_lt_one.trans (one_lt_toReal hp1 hp_top)
  let w := disjSphereComb hp1 hp_top huv ha.le hb.le hab
  let u' : Lp ℝ p ν := (ψ u).val
  let v' : Lp ℝ p ν := (ψ v).val
  let w' : Lp ℝ p ν := (ψ w).val
  have hu'v' : u' ⊓ v' = 0 :=
    (map_inf_eq_zero_iff_of_isNormAdditiveMap hp1 hp_top hψ).mpr huv
  have hwu_pow : ‖w' + u'‖ ^ q = (a + 1) ^ q + (1 - a ^ q) := by
    have hwu_eq : w.val + u.val = (a + 1) • u.val + b • v.val := by
      change (a • u.val + b • v.val) + u.val = (a + 1) • u.val + b • v.val; module
    have hdisj : ((a + 1) • u.val) ⊓ (b • v.val) = 0 :=
      smul_inf_smul_eq_zero (by linarith) hb.le u.property.2 v.property.2 huv
    rw [isNormAdditiveMap_apply hψ w u, hwu_eq,
      (norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top
        (smul_nonneg (by linarith) u.property.2) (smul_nonneg hb.le v.property.2)).mpr hdisj,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith), abs_of_pos hb, u.property.1, v.property.1, mul_one, mul_one]
    change (a + 1) ^ q + b ^ q = (a + 1) ^ q + (1 - a ^ q); linarith
  have hwv_pow : ‖w' + v'‖ ^ q = (b + 1) ^ q + (1 - b ^ q) := by
    have hwv_eq : w.val + v.val = a • u.val + (b + 1) • v.val := by
      change (a • u.val + b • v.val) + v.val = a • u.val + (b + 1) • v.val; module
    have hdisj : (a • u.val) ⊓ ((b + 1) • v.val) = 0 :=
      smul_inf_smul_eq_zero ha.le (by linarith) u.property.2 v.property.2 huv
    rw [isNormAdditiveMap_apply hψ w v, hwv_eq,
      (norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top
        (smul_nonneg ha.le u.property.2) (smul_nonneg (by linarith) v.property.2)).mpr hdisj,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos (by linarith), u.property.1, v.property.1, mul_one, mul_one]
    change a ^ q + (b + 1) ^ q = (b + 1) ^ q + (1 - b ^ q); linarith
  obtain ⟨wA, wB, wC, hwA0, hwB0, hwC0, hdAB, hdAC, hdBC, huB, huC, hvA, hvC, hw_eq⟩ :=
    exists_disjoint_support_decomp (u' := u') (v' := v') (w' := w')
      (ψ u).property.2 (ψ v).property.2 (ψ w).property.2 hu'v'
  have hd_ABC : wA ⊓ (wB + wC) = 0 := inf_add_eq_zero_of_inf_eq_zero hwA0 hwB0 hwC0 hdAB hdAC
  have hd_BAC : wB ⊓ (wA + wC) = 0 :=
    inf_add_eq_zero_of_inf_eq_zero hwB0 hwA0 hwC0 (inf_comm wA wB ▸ hdAB) hdBC
  have hxyz : ‖wA‖ ^ q + ‖wB‖ ^ q + ‖wC‖ ^ q = 1 := by
    have h1 : ‖w'‖ ^ q = (1 : ℝ) := by rw [(ψ w).property.1, Real.one_rpow]
    have hrew : w' = wA + (wB + wC) := by rw [hw_eq, add_assoc]
    rw [hrew, (norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top hwA0 (add_nonneg hwB0 hwC0)).mpr hd_ABC,
      (norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top hwB0 hwC0).mpr hdBC] at h1
    linarith
  have ha1 : a ≤ 1 := rpow_le_one_of_le hq0 ha.le (by linarith [Real.rpow_nonneg hb.le q])
  have hb1 : b ≤ 1 := rpow_le_one_of_le hq0 hb.le (by linarith [Real.rpow_nonneg ha.le q])
  have hcomp_u := decomp_component_le_and_eq hp1 hp_top (ψ u).property.1 (ψ u).property.2 hwA0
    (add_nonneg hwB0 hwC0) hd_ABC
    (inf_add_eq_zero_of_inf_eq_zero (ψ u).property.2 hwB0 hwC0 huB huC)
    (by rw [(norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top hwB0 hwC0).mpr hdBC]; linarith)
    ha.le ha1 (by simpa only [← add_assoc, ← hw_eq] using hwu_pow)
  have hcomp_v := decomp_component_le_and_eq hp1 hp_top (ψ v).property.1 (ψ v).property.2 hwB0
    (add_nonneg hwA0 hwC0) hd_BAC
    (inf_add_eq_zero_of_inf_eq_zero (ψ v).property.2 hwA0 hwC0 hvA hvC)
    (by rw [(norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top hwA0 hwC0).mpr hdAC]; linarith)
    hb.le hb1 (by
      have hrew : wB + (wA + wC) = w' := by rw [hw_eq]; abel
      rwa [hrew])
  have haq_le : a ^ q ≤ ‖wA‖ ^ q := Real.rpow_le_rpow ha.le hcomp_u.1 hq0.le
  have hbq_le : b ^ q ≤ ‖wB‖ ^ q := Real.rpow_le_rpow hb.le hcomp_v.1 hq0.le
  have hx_eq_a : ‖wA‖ = a := by
    rcases eq_or_lt_of_le hcomp_u.1 with heq | hlt
    · exact heq.symm
    · linarith [Real.rpow_lt_rpow ha.le hlt hq0, Real.rpow_nonneg (norm_nonneg wC) q]
  have hy_eq_b : ‖wB‖ = b := by
    rcases eq_or_lt_of_le hcomp_v.1 with heq | hlt
    · exact heq.symm
    · linarith [Real.rpow_lt_rpow hb.le hlt hq0, Real.rpow_nonneg (norm_nonneg wC) q]
  have hwC_zero : wC = 0 := by
    have hzq : ‖wC‖ ^ q = 0 := by rw [hx_eq_a, hy_eq_b] at hxyz; linarith
    refine norm_eq_zero.mp ?_
    calc ‖wC‖ = (‖wC‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg wC) hq0.ne').symm
      _ = 0 := by rw [hzq, Real.zero_rpow (inv_ne_zero hq0.ne')]
  change w' = a • u' + b • v'
  rw [hw_eq, hcomp_u.2 hx_eq_a, hcomp_v.2 hy_eq_b, hwC_zero, add_zero]

end DisjointSphereCombination

section ConeExtensionAndMainTheorems

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def coneExtend
    (ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    (u : Lp ℝ p μ) : Lp ℝ p ν := by
  classical
  exact if hu : 0 ≤ u ∧ u ≠ 0 then ‖u‖ • (ψ (toPosUnitSphere hu.1 hu.2)).val else 0

private lemma coneExtend_zero
    (ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)) :
    coneExtend ψ 0 = 0 := by
  classical
  dsimp only [coneExtend]
  split_ifs with h
  · exact False.elim (h.2 rfl)
  · rfl

private lemma coneExtend_sphere
    (ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    (x : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) :
    coneExtend ψ x.val = (ψ x).val := by
  classical
  have hx_ne : x.val ≠ 0 := by
    intro h0
    exact zero_ne_one ((by rw [h0, norm_zero] : ‖x.val‖ = 0).symm.trans x.property.1)
  dsimp only [coneExtend]
  split_ifs with h
  · have hsub : toPosUnitSphere h.1 h.2 = x := by
      ext1; change ‖x.val‖⁻¹ • x.val = x.val; simp [x.property.1]
    rw [hsub, x.property.1, one_smul]
  · exact False.elim (h ⟨x.property.2, hx_ne⟩)

private lemma coneExtend_nonneg
    (ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {u : Lp ℝ p μ} : 0 ≤ coneExtend ψ u := by
  classical
  dsimp only [coneExtend]
  split_ifs with h
  · exact smul_nonneg (norm_nonneg u) (ψ _).property.2
  · exact le_rfl

private lemma coneExtend_norm
    (ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {u : Lp ℝ p μ} (hu : 0 ≤ u) : ‖coneExtend ψ u‖ = ‖u‖ := by
  classical
  dsimp only [coneExtend]
  split_ifs with h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u), (ψ _).property.1, mul_one]
  · have hu0 : u = 0 := by by_contra hne; exact h ⟨hu, hne⟩
    rw [hu0, norm_zero, norm_zero]

private lemma coneExtend_smul
    (ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν))
    {r : ℝ} {u : Lp ℝ p μ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    coneExtend ψ (r • u) = r • coneExtend ψ u := by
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
        have hsub : toPosUnitSphere h1.1 h1.2 = toPosUnitSphere h2.1 h2.2 := by
          ext1
          change ‖r • u‖⁻¹ • (r • u) = ‖u‖⁻¹ • u
          rw [hnorm_ru, mul_inv_rev, smul_smul]
          congr 1
          field_simp [hr_pos.ne', hn.ne']
        rw [hsub, hnorm_ru, mul_smul]
      · exact False.elim (h2 ⟨hu, hu0⟩)
      · exact False.elim (h1 ⟨hru_nonneg, hru_ne⟩)
      · exact False.elim (h2 ⟨hu, hu0⟩)

private lemma coneExtend_leftInv
    {ψ₁ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    {ψ₂ : NormedSpace.positiveUnitSphere (Lp ℝ p ν) →
      NormedSpace.positiveUnitSphere (Lp ℝ p μ)}
    (hinv : ∀ x, ψ₂ (ψ₁ x) = x) {u : Lp ℝ p μ} (hu : 0 ≤ u) :
    coneExtend ψ₂ (coneExtend ψ₁ u) = u := by
  by_cases hu0 : u = 0
  · rw [hu0, coneExtend_zero, coneExtend_zero]
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let xu := toPosUnitSphere hu hu0
    have hu_eq : u = ‖u‖ • xu.val := (smul_inv_smul₀ hn.ne' u).symm
    calc coneExtend ψ₂ (coneExtend ψ₁ u)
        = coneExtend ψ₂ (coneExtend ψ₁ (‖u‖ • xu.val)) :=
          congrArg (fun z ↦ coneExtend ψ₂ (coneExtend ψ₁ z)) hu_eq
      _ = ‖u‖ • (ψ₂ (ψ₁ xu)).val := by
          rw [coneExtend_smul ψ₁ hn.le xu.property.2, coneExtend_sphere ψ₁ xu,
            coneExtend_smul ψ₂ hn.le (ψ₁ xu).property.2, coneExtend_sphere ψ₂ (ψ₁ xu)]
      _ = u := by rw [hinv xu, ← hu_eq]

private lemma coneExtend_continuousOn
    {ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hcont : Continuous ψ) :
    ContinuousOn (coneExtend ψ) {u : Lp ℝ p μ | 0 ≤ u} := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  by_cases hu0 : u = 0
  · refine ⟨ε, hε, fun v hv hdist ↦ ?_⟩
    rw [hu0, coneExtend_zero, dist_zero_right, coneExtend_norm ψ hv]
    simpa only [hu0, dist_zero_right] using hdist
  · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let xu := toPosUnitSphere hu hu0
    obtain ⟨δ₁, hδ₁, hψ_cont⟩ :=
      (Metric.continuous_iff.mp hcont) xu (ε / (2 * ‖u‖)) (by positivity)
    let δ : ℝ := min (‖u‖ / 2) (min (ε / 2) (δ₁ * ‖u‖ / 2))
    refine ⟨δ, lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun v hv hdist ↦ ?_⟩
    rw [dist_eq_norm_sub] at hdist ⊢
    have hd_u2 : ‖v - u‖ < ‖u‖ / 2 := hdist.trans_le (min_le_left _ _)
    have hd_e2 : ‖v - u‖ < ε / 2 :=
      hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd_d1 : ‖v - u‖ < δ₁ * ‖u‖ / 2 :=
      hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hnv : 0 < ‖v‖ := by
      have htri := norm_sub_norm_le u v
      rw [norm_sub_rev] at htri
      linarith
    let xv := toPosUnitSphere hv (norm_pos_iff.mp hnv)
    have hFu : coneExtend ψ u = ‖u‖ • (ψ xu).val := by
      rw [← coneExtend_sphere ψ xu, ← coneExtend_smul ψ hnu.le xu.property.2]
      exact congrArg (coneExtend ψ) (smul_inv_smul₀ hnu.ne' u).symm
    have hFv : coneExtend ψ v = ‖v‖ • (ψ xv).val := by
      rw [← coneExtend_sphere ψ xv, ← coneExtend_smul ψ hnv.le xv.property.2]
      exact congrArg (coneExtend ψ) (smul_inv_smul₀ hnv.ne' v).symm
    have hdist_xv : dist xv xu < δ₁ := by
      rw [Subtype.dist_eq, dist_eq_norm_sub]
      have hscaled : ‖u‖ * ‖xv.val - xu.val‖ ≤ 2 * ‖v - u‖ := by
        have hid : ‖u‖ • (xv.val - xu.val) = (‖u‖ * ‖v‖⁻¹ - 1) • v + (v - u) := by
          change ‖u‖ • (‖v‖⁻¹ • v - ‖u‖⁻¹ • u) = (‖u‖ * ‖v‖⁻¹ - 1) • v + (v - u)
          rw [smul_sub, smul_smul, smul_inv_smul₀ hnu.ne']; module
        have hn_eq : ‖‖u‖ • (xv.val - xu.val)‖ = ‖u‖ * ‖xv.val - xu.val‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnu]
        have h1 : ‖(‖u‖ * ‖v‖⁻¹ - 1) • v‖ = |‖u‖ - ‖v‖| := by
          have hmul : |‖u‖ * ‖v‖⁻¹ - 1| * ‖v‖ = |(‖u‖ * ‖v‖⁻¹ - 1) * ‖v‖| := by
            rw [abs_mul, abs_of_pos hnv]
          rw [norm_smul, Real.norm_eq_abs, hmul]
          exact congrArg abs (by field_simp [hnv.ne'])
        rw [← hn_eq, hid]
        calc ‖(‖u‖ * ‖v‖⁻¹ - 1) • v + (v - u)‖
            ≤ ‖(‖u‖ * ‖v‖⁻¹ - 1) • v‖ + ‖v - u‖ := norm_add_le _ _
          _ = |‖u‖ - ‖v‖| + ‖v - u‖ := by rw [h1]
          _ ≤ ‖v - u‖ + ‖v - u‖ := by
              refine add_le_add ?_ le_rfl
              rw [abs_sub_comm]
              exact abs_norm_sub_norm_le v u
          _ = 2 * ‖v - u‖ := by ring
      have hlt : ‖u‖ * ‖xv.val - xu.val‖ < δ₁ * ‖u‖ := by linarith
      exact lt_of_mul_lt_mul_right (by simpa only [mul_comm] using hlt) hnu.le
    have hψ_lt : ‖(ψ xv).val - (ψ xu).val‖ < ε / (2 * ‖u‖) := by
      simpa only [Subtype.dist_eq, dist_eq_norm_sub] using hψ_cont xv hdist_xv
    rw [hFv, hFu]
    have hsplit : ‖v‖ • (ψ xv).val - ‖u‖ • (ψ xu).val =
        (‖v‖ - ‖u‖) • (ψ xv).val + ‖u‖ • ((ψ xv).val - (ψ xu).val) := by module
    have hmul_lt : ‖u‖ * ‖(ψ xv).val - (ψ xu).val‖ < ε / 2 := by
      calc ‖u‖ * ‖(ψ xv).val - (ψ xu).val‖
          < ‖u‖ * (ε / (2 * ‖u‖)) := mul_lt_mul_of_pos_left hψ_lt hnu
        _ = ε / 2 := by field_simp [hnu.ne']
    calc ‖‖v‖ • (ψ xv).val - ‖u‖ • (ψ xu).val‖
        = ‖(‖v‖ - ‖u‖) • (ψ xv).val + ‖u‖ • ((ψ xv).val - (ψ xu).val)‖ := by rw [hsplit]
      _ ≤ ‖(‖v‖ - ‖u‖) • (ψ xv).val‖ + ‖‖u‖ • ((ψ xv).val - (ψ xu).val)‖ := norm_add_le _ _
      _ = |‖v‖ - ‖u‖| + ‖u‖ * ‖(ψ xv).val - (ψ xu).val‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hnu, (ψ xv).property.1, mul_one]
      _ ≤ ‖v - u‖ + ‖u‖ * ‖(ψ xv).val - (ψ xu).val‖ :=
          add_le_add (abs_norm_sub_norm_le v u) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hd_e2 hmul_lt
      _ = ε := add_halves ε

private lemma coneExtend_disj_add (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {ψ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hψ : NormedSpace.IsNormAdditiveMap ψ)
    {u v : Lp ℝ p μ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ⊓ v = 0) :
    coneExtend ψ (u + v) = coneExtend ψ u + coneExtend ψ v := by
  by_cases hu0 : u = 0
  · rw [hu0, zero_add, coneExtend_zero, zero_add]
  · by_cases hv0 : v = 0
    · rw [hv0, add_zero, coneExtend_zero, add_zero]
    · let q : ℝ := p.toReal
      have hq0 : 0 < q := zero_lt_one.trans (one_lt_toReal hp1 hp_top)
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hpow_uv : ‖u + v‖ ^ q = ‖u‖ ^ q + ‖v‖ ^ q :=
        (norm_rpow_add_eq_iff_inf_eq_zero hp1 hp_top hu hv).mpr huv
      have hc_pos : 0 < ‖u + v‖ := by
        have hpos_pow : 0 < ‖u + v‖ ^ q := by
          rw [hpow_uv]
          exact add_pos (Real.rpow_pos_of_pos hnu q) (Real.rpow_pos_of_pos hnv q)
        by_contra hle
        push Not at hle
        rw [le_antisymm hle (norm_nonneg _), Real.zero_rpow hq0.ne'] at hpos_pow
        exact lt_irrefl 0 hpos_pow
      let c : ℝ := ‖u + v‖
      have hc_ne : c ≠ 0 := hc_pos.ne'
      let xu := toPosUnitSphere hu hu0
      let xv := toPosUnitSphere hv hv0
      have hxu_xv : xu.val ⊓ xv.val = 0 :=
        smul_inf_smul_eq_zero (inv_nonneg.mpr hnu.le) (inv_nonneg.mpr hnv.le) hu hv huv
      let a : ℝ := ‖u‖ / c
      let b : ℝ := ‖v‖ / c
      have ha : 0 < a := div_pos hnu hc_pos
      have hb : 0 < b := div_pos hnv hc_pos
      have hab : a ^ q + b ^ q = 1 := by
        dsimp only [a, b, c]
        rw [Real.div_rpow hnu.le hc_pos.le q, Real.div_rpow hnv.le hc_pos.le q,
          ← add_div, ← hpow_uv, div_self (Real.rpow_pos_of_pos hc_pos q).ne']
      let w := disjSphereComb hp1 hp_top hxu_xv ha.le hb.le hab
      have huv_eq : u + v = c • w.val := by
        change u + v = c • (a • (‖u‖⁻¹ • u) + b • (‖v‖⁻¹ • v))
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hc1 : c * a * ‖u‖⁻¹ = 1 := by dsimp only [a]; field_simp [hc_ne, hnu.ne']
        have hc2 : c * b * ‖v‖⁻¹ = 1 := by dsimp only [b]; field_simp [hc_ne, hnv.ne']
        rw [hc1, hc2, one_smul, one_smul]
      have hFu : coneExtend ψ u = ‖u‖ • (ψ xu).val := by
        rw [← coneExtend_sphere ψ xu, ← coneExtend_smul ψ hnu.le xu.property.2]
        exact congrArg (coneExtend ψ) (smul_inv_smul₀ hnu.ne' u).symm
      have hFv : coneExtend ψ v = ‖v‖ • (ψ xv).val := by
        rw [← coneExtend_sphere ψ xv, ← coneExtend_smul ψ hnv.le xv.property.2]
        exact congrArg (coneExtend ψ) (smul_inv_smul₀ hnv.ne' v).symm
      rw [huv_eq, coneExtend_smul ψ hc_pos.le w.property.2, coneExtend_sphere ψ w,
        isNormAdditiveMap_disjSphereComb hp1 hp_top hψ hxu_xv ha hb hab,
        smul_add, smul_smul, smul_smul, hFu, hFv]
      have hd1 : c * a = ‖u‖ := by dsimp only [a]; field_simp [hc_ne]
      have hd2 : c * b = ‖v‖ := by dsimp only [b]; field_simp [hc_ne]
      rw [hd1, hd2]

/-- Every surjective norm-additive map between the positive unit spheres of real $L^p$ spaces
($1 < p < \infty$) extends uniquely to a surjective real-linear isometric order isomorphism on the
whole spaces. -/
theorem existsUnique_linearIsometryEquiv_of_isNormAdditiveMap
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {φ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν)}
    (hsurj : Function.Surjective φ) (hφ : NormedSpace.IsNormAdditiveMap φ) :
    ∃! T : Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν,
      (∀ u, 0 ≤ T u ↔ 0 ≤ u) ∧
        ∀ x : NormedSpace.positiveUnitSphere (Lp ℝ p μ), T x.val = (φ x).val := by
  let e : NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃
      NormedSpace.positiveUnitSphere (Lp ℝ p ν) :=
    Equiv.ofBijective φ ⟨injective_of_isNormAdditiveMap hp1 hp_top hφ, hsurj⟩
  have he_norm : NormedSpace.IsNormAdditiveMap e := hφ
  have hFG : ∀ {u : Lp ℝ p μ}, 0 ≤ u → coneExtend e.symm (coneExtend e u) = u :=
    fun hu ↦ coneExtend_leftInv e.symm_apply_apply hu
  have hGF : ∀ {v : Lp ℝ p ν}, 0 ≤ v → coneExtend e (coneExtend e.symm v) = v :=
    fun hv ↦ coneExtend_leftInv e.apply_symm_apply hv
  have he_cont : Continuous e := continuous_of_isNormAdditiveMap hp1 hp_top he_norm
  let T := linearIsometryEquivOfPositiveCone hp_top (coneExtend e) (coneExtend e.symm)
    (fun _ ↦ coneExtend_nonneg e) (fun _ ↦ coneExtend_nonneg e.symm)
    hFG hGF (coneExtend_norm e) (coneExtend_smul e) (coneExtend_continuousOn he_cont)
    (coneExtend_disj_add hp1 hp_top he_norm)
  have hT_eq : ∀ x : NormedSpace.positiveUnitSphere (Lp ℝ p μ), T x.val = (φ x).val := fun x ↦ by
    change linearIsometryEquivOfPositiveCone _ _ _ _ _ _ _ _ _ _ _ x.val = (φ x).val
    rw [linearIsometryEquivOfPositiveCone_apply_of_nonneg hp_top (coneExtend e)
      (coneExtend e.symm) (fun _ ↦ coneExtend_nonneg e) (fun _ ↦ coneExtend_nonneg e.symm)
      hFG hGF (coneExtend_norm e) (coneExtend_smul e) (coneExtend_continuousOn he_cont)
      (coneExtend_disj_add hp1 hp_top he_norm) x.property.2]
    exact coneExtend_sphere e x
  refine ⟨T, ⟨linearIsometryEquivOfPositiveCone_nonneg_iff hp_top (coneExtend e)
    (coneExtend e.symm) (fun _ ↦ coneExtend_nonneg e) (fun _ ↦ coneExtend_nonneg e.symm)
    hFG hGF (coneExtend_norm e) (coneExtend_smul e) (coneExtend_continuousOn he_cont)
    (coneExtend_disj_add hp1 hp_top he_norm), hT_eq⟩, fun S ⟨_, hS_eq⟩ ↦ ?_⟩
  have hcone : ∀ u : Lp ℝ p μ, 0 ≤ u → S u = T u := fun u hu ↦ by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let xu := toPosUnitSphere hu hu0
      have hu_eq : u = ‖u‖ • xu.val := (smul_inv_smul₀ hn.ne' u).symm
      calc S u = S (‖u‖ • xu.val) := congrArg S hu_eq
        _ = ‖u‖ • S xu.val := map_smul S _ _
        _ = ‖u‖ • T xu.val := by rw [hS_eq xu, hT_eq xu]
        _ = T (‖u‖ • xu.val) := (map_smul T _ _).symm
        _ = T u := congrArg T hu_eq.symm
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [eq_posPart_sub_negPart f, map_sub, map_sub, hcone _ le_sup_right, hcone _ le_sup_right]

/-- Every surjective norm-additive map between the positive unit spheres of complex $L^p$ spaces
($1 < p < \infty$) extends uniquely to a complex-linear isometric order isomorphism on the whole
spaces. -/
theorem existsUnique_isComplexLinearIsometricOrderIso_of_isNormAdditiveMap
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {φ : NormedSpace.positiveUnitSphere (Lp ℂ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℂ p ν)}
    (hsurj : Function.Surjective φ) (hφ : NormedSpace.IsNormAdditiveMap φ) :
    ∃! Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν,
      NormedSpace.IsComplexLinearIsometricOrderIso Φ ∧
        ∀ x : NormedSpace.positiveUnitSphere (Lp ℂ p μ), Φ x.val = (φ x).val := by
  let e₁ := realPositiveUnitSphereEquiv (μ := μ) (p := p)
  let e₂ := realPositiveUnitSphereEquiv (μ := ν) (p := p)
  let φ₀ : NormedSpace.positiveUnitSphere (Lp ℝ p μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ p ν) :=
    fun u ↦ e₂.symm (φ (e₁ u))
  have hφ₀_norm : NormedSpace.IsNormAdditiveMap φ₀ := by
    rw [NormedSpace.isNormAdditiveMap_iff]
    intro u v
    calc ‖(φ₀ u).val + (φ₀ v).val‖
        = ‖(φ (e₁ u)).val + (φ (e₁ v)).val‖ :=
          isNormAdditiveMap_apply
            (isNormAdditiveMap_realPositiveUnitSphereEquiv_symm (μ := ν) (p := p))
            (φ (e₁ u)) (φ (e₁ v))
      _ = ‖(e₁ u).val + (e₁ v).val‖ := isNormAdditiveMap_apply hφ (e₁ u) (e₁ v)
      _ = ‖u.val + v.val‖ :=
          isNormAdditiveMap_apply
            (isNormAdditiveMap_realPositiveUnitSphereEquiv (μ := μ) (p := p)) u v
  obtain ⟨T₀, ⟨hT₀_ord, hT₀_eq⟩, _⟩ :=
    existsUnique_linearIsometryEquiv_of_isNormAdditiveMap hp1 hp_top (φ := φ₀)
      (e₂.symm.surjective.comp (hsurj.comp e₁.surjective)) hφ₀_norm
  let Φ : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν := complexifyOrderIso T₀ hT₀_ord
  have hΦ_sphere : ∀ x : NormedSpace.positiveUnitSphere (Lp ℂ p μ),
      Φ x.val = (φ x).val := fun x ↦ by
    let u : NormedSpace.positiveUnitSphere (Lp ℝ p μ) := e₁.symm x
    have hxu : x = e₁ u := (e₁.apply_symm_apply x).symm
    have hval : x.val = ofRealLI ℂ p μ u.val :=
      (congrArg Subtype.val hxu).trans (realPositiveUnitSphereEquiv_coe u)
    calc Φ x.val = complexifyOrderIso T₀ hT₀_ord (ofRealLI ℂ p μ u.val) := by rw [hval]
      _ = ofRealLI ℂ p ν (T₀ u.val) := complexifyOrderIso_ofReal T₀ hT₀_ord u.val
      _ = ofRealLI ℂ p ν (φ₀ u).val := by rw [hT₀_eq u]
      _ = (e₂ (φ₀ u)).val := (realPositiveUnitSphereEquiv_coe (φ₀ u)).symm
      _ = (φ x).val := by
          change (e₂ (e₂.symm (φ (e₁ u)))).val = (φ x).val
          rw [e₂.apply_symm_apply, ← hxu]
  refine ⟨Φ, ⟨complexifyOrderIso_isOrderIso T₀ hT₀_ord, hΦ_sphere⟩, fun Ψ ⟨_, hΨ_sphere⟩ ↦ ?_⟩
  have hlin := eq_of_eqOn_positiveUnitSphere Ψ.toLinearIsometry.toLinearMap
    Φ.toLinearIsometry.toLinearMap fun w hw ↦ (hΨ_sphere ⟨w, hw⟩).trans (hΦ_sphere ⟨w, hw⟩).symm
  exact LinearIsometryEquiv.ext fun f ↦ LinearMap.congr_fun hlin f

end ConeExtensionAndMainTheorems

end MeasureTheory.Lp
