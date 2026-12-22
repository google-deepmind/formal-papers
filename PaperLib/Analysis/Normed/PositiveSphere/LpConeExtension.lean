/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.PositiveSphere.LpComplex

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Positive-Cone Isometric Extension and Positive-Sphere Tingley Rigidity on $L^1$

This module develops three foundational pillars for isometric extension problems from positive
cones and positive unit spheres of real and complex $L^p$ spaces (`1 ≤ p ≤ ∞`):

1. **Real/complex positive unit sphere equivalence (`1 ≤ p ≤ ∞`)**:
   - `MeasureTheory.Lp.realPositiveUnitSphereEquiv`: the canonical isometric and norm-additive
     identification `S(Lp ℝ p μ)⁺ ≃ᵢ S(Lp ℂ p μ)⁺` induced by `ofRealLI` and `reCLM`.
   - `MeasureTheory.Lp.subsingleton_iff_positiveUnitSphere_eq_empty`: `Lp ℝ p μ` is a subsingleton
     if and only if its positive unit sphere is empty.
2. **Positive-cone disjoint-additivity extension engine (`1 ≤ p < ∞`)**:
   - `MeasureTheory.Lp.linearIsometryEquivOfPositiveCone`: extends any continuous, norm-preserving,
     positively homogeneous, disjointly additive cone bijection between `{0 ≤ u} ⊆ Lp ℝ p μ` and
     `{0 ≤ v} ⊆ Lp ℝ p ν` (`p ≠ ∞`) to a surjective linear isometric order isomorphism
     `Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν` via joint simple-function refinement, cone density, and
     Riesz–Kantorovich signed decomposition.
3. **Positive-sphere Tingley theorem on $L^1$ (`p = 1`)**:
   - `MeasureTheory.Lp.existsUnique_linearIsometryEquiv_of_positiveUnitSphere_one` and
     `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_one`:
     every surjective isometry between the positive unit spheres of real or complex $L^1$ spaces
     extends uniquely to a real- or complex-linear isometric order isomorphism on the whole space,
     proved via metric betweenness characterization of order intervals and Väisälä's
     diameter-halving midpoint preservation argument.

All results are proved under standard Lean axioms for arbitrary measure spaces.

## Main declarations

* `MeasureTheory.Lp.realPositiveUnitSphereEquiv`
* `MeasureTheory.Lp.isNormAdditiveMap_realPositiveUnitSphereEquiv`
* `MeasureTheory.Lp.isNormAdditiveMap_realPositiveUnitSphereEquiv_symm`
* `MeasureTheory.Lp.subsingleton_iff_positiveUnitSphere_eq_empty`
* `MeasureTheory.Lp.linearIsometryEquivOfPositiveCone`
* `MeasureTheory.Lp.linearIsometryEquivOfPositiveCone_apply_of_nonneg`
* `MeasureTheory.Lp.linearIsometryEquivOfPositiveCone_nonneg_iff`
* `MeasureTheory.Lp.existsUnique_linearIsometryEquiv_of_positiveUnitSphere_one`
* `MeasureTheory.Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_one`

## References

* Min-Ruei Lin, *Metric Rigidity in Anchored Sobolev Spaces on Intervals*, arXiv:2607.27646
  (2026) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal Topology

namespace MeasureTheory.Lp

section RealComplexPositiveSphere

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

private lemma eq_posPart_sub_negPart (u : Lp ℝ p μ) : u = (u ⊔ 0) - ((-u) ⊔ 0) := by
  ext1
  filter_upwards [Lp.coeFn_sub (u ⊔ 0) ((-u) ⊔ 0), Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
    Lp.coeFn_zero ℝ p μ, Lp.coeFn_neg u] with x hs h1 h2 h0 hneg
  rw [hs, Pi.sub_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
  rcases le_total 0 (u x) with hux | hux
  · rw [max_eq_left hux, max_eq_right (neg_nonpos.mpr hux), sub_zero]
  · rw [max_eq_right hux, max_eq_left (neg_nonneg.mpr hux), zero_sub, neg_neg]

variable [Fact (1 ≤ p)]

private noncomputable def toPosUnitSphere {u : Lp ℝ p μ} (hu : 0 ≤ u) (hne : u ≠ 0) :
    NormedSpace.positiveUnitSphere (Lp ℝ p μ) :=
  ⟨‖u‖⁻¹ • u, by
    rw [NormedSpace.mem_positiveUnitSphere_iff]
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hne
    refine ⟨?_, smul_nonneg (inv_nonneg.mpr hn.le) hu⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩

/-- Canonical surjective isometry between the real and complex positive unit spheres of `Lp`. -/
noncomputable def realPositiveUnitSphereEquiv :
    NormedSpace.positiveUnitSphere (Lp ℝ p μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℂ p μ) where
  toFun u := ⟨ofRealLI ℂ p μ u.val, ⟨by rw [(ofRealLI ℂ p μ).norm_map]; exact u.property.1,
    ofRealLI_nonneg_iff.mpr u.property.2⟩⟩
  invFun f := ⟨reCLM ℂ p μ f.val, ⟨by
    have hf : f.val = ofRealLI ℂ p μ (reCLM ℂ p μ f.val) := eq_ofReal_re_of_nonneg f.property.2
    rw [← (ofRealLI ℂ p μ).norm_map, ← hf]
    exact f.property.1, ((nonneg_iff_re_nonneg_im_eq_zero f.val).mp f.property.2).1⟩⟩
  left_inv u := Subtype.ext (reCLM_ofRealLI u.val)
  right_inv f := Subtype.ext (eq_ofReal_re_of_nonneg f.property.2).symm
  isometry_toFun := isometry_iff_dist_eq.mpr fun u v ↦ (ofRealLI ℂ p μ).isometry.dist_eq u.val v.val

@[simp]
theorem realPositiveUnitSphereEquiv_coe
    (u : NormedSpace.positiveUnitSphere (Lp ℝ p μ)) :
    (realPositiveUnitSphereEquiv u : Lp ℂ p μ) = ofRealLI ℂ p μ u.val := by
  rfl

@[simp]
theorem realPositiveUnitSphereEquiv_symm_coe
    (f : NormedSpace.positiveUnitSphere (Lp ℂ p μ)) :
    (realPositiveUnitSphereEquiv.symm f : Lp ℝ p μ) = reCLM ℂ p μ f.val := by
  rfl

/-- The canonical identification `S(Lp ℝ p μ)⁺ ≃ᵢ S(Lp ℂ p μ)⁺` is norm-additive. -/
theorem isNormAdditiveMap_realPositiveUnitSphereEquiv :
    NormedSpace.IsNormAdditiveMap (realPositiveUnitSphereEquiv (μ := μ) (p := p)) := by
  rw [NormedSpace.isNormAdditiveMap_iff]
  intro u v
  rw [realPositiveUnitSphereEquiv_coe, realPositiveUnitSphereEquiv_coe, ← map_add,
    (ofRealLI ℂ p μ).norm_map]

/-- The inverse identification `S(Lp ℂ p μ)⁺ ≃ᵢ S(Lp ℝ p μ)⁺` is norm-additive. -/
theorem isNormAdditiveMap_realPositiveUnitSphereEquiv_symm :
    NormedSpace.IsNormAdditiveMap (realPositiveUnitSphereEquiv (μ := μ) (p := p)).symm := by
  rw [NormedSpace.isNormAdditiveMap_iff]
  intro f g
  rw [realPositiveUnitSphereEquiv_symm_coe, realPositiveUnitSphereEquiv_symm_coe,
    ← (ofRealLI ℂ p μ).norm_map, map_add, ← eq_ofReal_re_of_nonneg f.property.2,
    ← eq_ofReal_re_of_nonneg g.property.2]

/-- The real space `Lp ℝ p μ` is trivial if and only if its positive unit sphere is empty. -/
theorem subsingleton_iff_positiveUnitSphere_eq_empty :
    Subsingleton (Lp ℝ p μ) ↔ NormedSpace.positiveUnitSphere (Lp ℝ p μ) = ∅ := by
  refine ⟨fun hsub ↦ eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_, fun hemp ↦ ?_⟩
  · have hu0 : u = 0 := Subsingleton.elim u 0
    exact zero_ne_one ((by rw [hu0, norm_zero] : ‖u‖ = 0).symm.trans hu.1)
  · refine subsingleton_iff_forall_eq 0 |>.mpr fun f ↦ ?_
    have hcone : ∀ u : Lp ℝ p μ, 0 ≤ u → u = 0 := fun u hu ↦ by
      by_contra hu0
      exact eq_empty_iff_forall_notMem.mp hemp _ (toPosUnitSphere hu hu0).property
    rw [eq_posPart_sub_negPart f, hcone _ le_sup_right, hcone _ le_sup_right, sub_zero]

end RealComplexPositiveSphere

section PositiveConeExtension

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}

private lemma posPart_inf_negPart (u : Lp ℝ p μ) : (u ⊔ 0) ⊓ ((-u) ⊔ 0) = 0 := by
  ext1
  filter_upwards [Lp.coeFn_inf (u ⊔ 0) ((-u) ⊔ 0), Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
    Lp.coeFn_neg u, Lp.coeFn_zero ℝ p μ] with x hinf h1 h2 hneg h0
  rw [hinf, Pi.inf_apply, h1, h2, Pi.sup_apply, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
  rcases le_total 0 (u x) with hux | hux
  · rw [max_eq_left hux, max_eq_right (neg_nonpos.mpr hux), min_eq_right hux]
  · rw [max_eq_right hux, max_eq_left (neg_nonneg.mpr hux), min_eq_left (neg_nonneg.mpr hux)]

private lemma norm_sub_eq_norm_add_of_inf_eq_zero {a b : Lp ℝ p ν}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) :
    ‖a - b‖ = ‖a + b‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  have h0 : ⇑(a ⊓ b) =ᵐ[ν] ⇑(0 : Lp ℝ p ν) := by rw [hab]
  filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_add a b, Lp.coeFn_inf a b, h0,
    Lp.coeFn_zero ℝ p ν, (Lp.coeFn_nonneg a).mpr ha, (Lp.coeFn_nonneg b).mpr hb]
    with y hsub hadd hinf hinf0 hz _ _
  rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  have hmin : min (a y) (b y) = 0 := by rw [← Pi.inf_apply, ← hinf, hinf0, hz, Pi.zero_apply]
  rcases min_cases (a y) (b y) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · rw [hmin_eq.symm.trans hmin, zero_sub, zero_add, abs_neg]
  · rw [hmin_eq.symm.trans hmin, sub_zero, add_zero]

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

private lemma smul_inf_finset_sum_eq_zero {ι : Type*} (S : Finset ι) {d : ℝ} {wk : Lp ℝ p μ}
    {c : ι → ℝ} {w : ι → Lp ℝ p μ} (hd : 0 ≤ d) (hwk : 0 ≤ wk)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, 0 ≤ w i) (hdisj : ∀ i ∈ S, wk ⊓ w i = 0) :
    (d • wk) ⊓ (∑ i ∈ S, c i • w i) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact inf_eq_right.mpr (smul_nonneg hd hwk)
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    have hsum : 0 ≤ ∑ i ∈ S, c i • w i :=
      Finset.sum_nonneg fun i hi ↦
        smul_nonneg (hc i (Finset.mem_insert_of_mem hi)) (hw i (Finset.mem_insert_of_mem hi))
    refine inf_add_eq_zero_of_inf_eq_zero (smul_nonneg hd hwk)
      (smul_nonneg (hc j (Finset.mem_insert_self j S)) (hw j (Finset.mem_insert_self j S)))
      hsum (smul_inf_smul_eq_zero hd (hc j (Finset.mem_insert_self j S)) hwk
        (hw j (Finset.mem_insert_self j S)) (hdisj j (Finset.mem_insert_self j S)))
      (ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hdisj i (Finset.mem_insert_of_mem hi)))

private lemma coeFn_finset_sum {ι : Type*} (S : Finset ι) (g : ι → Lp ℝ p μ) :
    ⇑(∑ i ∈ S, g i) =ᵐ[μ] fun x ↦ ∑ i ∈ S, g i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | insert j S hj ih =>
    filter_upwards [Lp.coeFn_add (g j) (∑ i ∈ S, g i), ih] with x hadd hsum
    rw [Finset.sum_insert hj, hadd, Pi.add_apply, hsum, Finset.sum_insert hj]

private lemma map_inf_eq_zero_of_cone_iso
    {F : Lp ℝ p μ → Lp ℝ p ν} {G : Lp ℝ p ν → Lp ℝ p μ}
    (hG_nonneg : ∀ {v}, 0 ≤ v → 0 ≤ G v)
    (hFG : ∀ {u}, 0 ≤ u → G (F u) = u)
    (hGF : ∀ {v}, 0 ≤ v → F (G v) = v)
    (hF_zero : F 0 = 0)
    (hG_add : ∀ {v₁ v₂}, 0 ≤ v₁ → 0 ≤ v₂ → G (v₁ + v₂) = G v₁ + G v₂)
    {u₁ u₂ : Lp ℝ p μ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hdisj : u₁ ⊓ u₂ = 0)
    (hFu₁ : 0 ≤ F u₁) (hFu₂ : 0 ≤ F u₂) :
    F u₁ ⊓ F u₂ = 0 := by
  have hG_mono : ∀ {a b : Lp ℝ p ν}, 0 ≤ a → a ≤ b → G a ≤ G b := fun {a b} ha hab ↦ by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    rw [(add_sub_cancel a b).symm, hG_add ha hba]
    exact le_add_of_nonneg_right (hG_nonneg hba)
  let w : Lp ℝ p ν := F u₁ ⊓ F u₂
  have hw0 : 0 ≤ w := le_inf hFu₁ hFu₂
  have hGw_le : G w ≤ 0 :=
    hdisj ▸ le_inf (hFG hu₁ ▸ hG_mono hw0 inf_le_left) (hFG hu₂ ▸ hG_mono hw0 inf_le_right)
  have hGw_eq : G w = 0 := le_antisymm hGw_le (hG_nonneg hw0)
  change w = 0
  rw [← hGF hw0, hGw_eq, hF_zero]

private lemma posPart_add_identity (x y : Lp ℝ p μ) :
    ((x + y) ⊔ 0) + ((-x) ⊔ 0) + ((-y) ⊔ 0) = ((-(x + y)) ⊔ 0) + (x ⊔ 0) + (y ⊔ 0) := by
  have hrel : ((x + y) ⊔ 0) - ((-(x + y)) ⊔ 0) =
      ((x ⊔ 0) - ((-x) ⊔ 0)) + ((y ⊔ 0) - ((-y) ⊔ 0)) := by
    rw [← eq_posPart_sub_negPart (x + y), ← eq_posPart_sub_negPart x, ← eq_posPart_sub_negPart y]
  calc ((x + y) ⊔ 0) + ((-x) ⊔ 0) + ((-y) ⊔ 0)
      = (((x + y) ⊔ 0) - ((-(x + y)) ⊔ 0)) + ((-(x + y)) ⊔ 0) + ((-x) ⊔ 0) + ((-y) ⊔ 0) := by
          abel
    _ = (((x ⊔ 0) - ((-x) ⊔ 0)) + ((y ⊔ 0) - ((-y) ⊔ 0))) +
          ((-(x + y)) ⊔ 0) + ((-x) ⊔ 0) + ((-y) ⊔ 0) := by rw [hrel]
    _ = ((-(x + y)) ⊔ 0) + (x ⊔ 0) + (y ⊔ 0) := by abel

private lemma posPart_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (x : Lp ℝ p μ) :
    (r • x) ⊔ 0 = r • (x ⊔ 0) := by
  ext1
  filter_upwards [Lp.coeFn_sup (r • x) 0, Lp.coeFn_smul r (x ⊔ 0), Lp.coeFn_sup x 0,
    Lp.coeFn_smul r x, Lp.coeFn_zero ℝ p μ] with t h1 h2 h3 h4 h0
  rw [h1, Pi.sup_apply, h2, Pi.smul_apply, h3, Pi.sup_apply, h4, Pi.smul_apply, h0,
    Pi.zero_apply, smul_eq_mul, smul_eq_mul]
  rcases le_total 0 (x t) with hxt | hxt
  · rw [max_eq_left hxt, max_eq_left (mul_nonneg hr hxt)]
  · rw [max_eq_right hxt, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr hxt), mul_zero]

variable [Fact (1 ≤ p)]

private lemma map_finset_sum_of_disjoint
    {F : Lp ℝ p μ → Lp ℝ p ν}
    (hF_norm : ∀ {u}, 0 ≤ u → ‖F u‖ = ‖u‖)
    (hF_smul : ∀ {r : ℝ} {u}, 0 ≤ r → 0 ≤ u → F (r • u) = r • F u)
    (hF_disj_add : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → F (u + v) = F u + F v)
    {ι : Type*} (S : Finset ι) {c : ι → ℝ} {w : ι → Lp ℝ p μ}
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i ⊓ w j = 0) :
    F (∑ i ∈ S, c i • w i) = ∑ i ∈ S, c i • F (w i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact norm_eq_zero.mp (by rw [hF_norm le_rfl, norm_zero])
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have hck : 0 ≤ c k := hc k (Finset.mem_insert_self k S)
    have hwk : 0 ≤ w k := hw k (Finset.mem_insert_self k S)
    have hcS : ∀ i ∈ S, 0 ≤ c i := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have hwS : ∀ i ∈ S, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hdisj_k : ∀ i ∈ S, w k ⊓ w i = 0 := fun i hi ↦
      hdisj k (Finset.mem_insert_self k S) i (Finset.mem_insert_of_mem hi) (fun heq ↦ hk (heq ▸ hi))
    have hsum : 0 ≤ ∑ i ∈ S, c i • w i :=
      Finset.sum_nonneg fun i hi ↦ smul_nonneg (hcS i hi) (hwS i hi)
    rw [hF_disj_add (smul_nonneg hck hwk) hsum
        (smul_inf_finset_sum_eq_zero S hck hwk hcS hwS hdisj_k),
      hF_smul hck hwk,
      ih hcS hwS (fun i hi j hj hij ↦
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma map_add_simpleFunc_nonneg
    {F : Lp ℝ p μ → Lp ℝ p ν}
    (hF_norm : ∀ {u}, 0 ≤ u → ‖F u‖ = ‖u‖)
    (hF_smul : ∀ {r : ℝ} {u}, 0 ≤ r → 0 ≤ u → F (r • u) = r • F u)
    (hF_disj_add : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → F (u + v) = F u + F v)
    {s₁ s₂ : Lp.simpleFunc ℝ p μ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    F ((s₁ : Lp ℝ p μ) + (s₂ : Lp ℝ p μ)) = F s₁ + F s₂ := by
  classical
  obtain ⟨f₁, hf₁_nonneg, hf₁_ae⟩ := Lp.simpleFunc.exists_simpleFunc_nonneg_ae_eq hs₁
  obtain ⟨f₂, hf₂_nonneg, hf₂_ae⟩ := Lp.simpleFunc.exists_simpleFunc_nonneg_ae_eq hs₂
  have hf₁_mem : MemLp f₁ p μ := (Lp.memLp (s₁ : Lp ℝ p μ)).ae_eq hf₁_ae
  have hf₂_mem : MemLp f₂ p μ := (Lp.memLp (s₂ : Lp ℝ p μ)).ae_eq hf₂_ae
  let φ : SimpleFunc α (ℝ × ℝ) := SimpleFunc.pair f₁ f₂
  let R : Finset (ℝ × ℝ) := (φ.range.erase (0, 0)).filter fun ab ↦ 0 ≤ ab.1 ∧ 0 ≤ ab.2
  have hE_mem : ∀ ab ∈ R, MemLp ((φ ⁻¹' {ab}).indicator fun _ ↦ (1 : ℝ)) p μ := by
    intro ab hab
    have hab_ne : ab ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_filter.mp hab).1).1
    have hmeas : AEStronglyMeasurable ((φ ⁻¹' {ab}).indicator fun _ ↦ (1 : ℝ)) μ :=
      (measurable_const.indicator (φ.measurableSet_fiber ab)).aestronglyMeasurable
    by_cases ha0 : ab.1 ≠ 0
    · refine MemLp.mono' (hf₁_mem.norm.const_mul |ab.1|⁻¹) hmeas (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ φ ⁻¹' {ab}
      · have hfx : f₁ x = ab.1 := congrArg Prod.fst (mem_preimage.mp hx)
        simp [hx, hfx, inv_mul_cancel₀ (abs_ne_zero.mpr ha0)]
      · rw [indicator_of_notMem hx, Real.norm_eq_abs, abs_zero]
        positivity
    · push Not at ha0
      have hb0 : ab.2 ≠ 0 := fun hb ↦ hab_ne (Prod.ext ha0 hb)
      refine MemLp.mono' (hf₂_mem.norm.const_mul |ab.2|⁻¹) hmeas (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ φ ⁻¹' {ab}
      · have hfx : f₂ x = ab.2 := congrArg Prod.snd (mem_preimage.mp hx)
        simp [hx, hfx, inv_mul_cancel₀ (abs_ne_zero.mpr hb0)]
      · rw [indicator_of_notMem hx, Real.norm_eq_abs, abs_zero]
        positivity
  let w : ℝ × ℝ → Lp ℝ p μ := fun ab ↦
    if hab : ab ∈ R then (hE_mem ab hab).toLp ((φ ⁻¹' {ab}).indicator fun _ ↦ (1 : ℝ)) else 0
  have hw_eq : ∀ ab (hab : ab ∈ R),
      w ab = (hE_mem ab hab).toLp ((φ ⁻¹' {ab}).indicator fun _ ↦ (1 : ℝ)) := fun ab hab ↦ by
    simp only [w, hab, ↓reduceDIte]
  have hw_nonneg : ∀ ab ∈ R, 0 ≤ w ab := fun ab hab ↦ by
    rw [hw_eq ab hab, ← Lp.coeFn_nonneg]
    filter_upwards [(hE_mem ab hab).coeFn_toLp] with x hx
    rw [hx]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hw_disj : ∀ ab₁ ∈ R, ∀ ab₂ ∈ R, ab₁ ≠ ab₂ → w ab₁ ⊓ w ab₂ = 0 := by
    intro ab₁ h1 ab₂ h2 hne
    rw [hw_eq ab₁ h1, hw_eq ab₂ h2]
    ext1
    filter_upwards [Lp.coeFn_inf ((hE_mem ab₁ h1).toLp _) ((hE_mem ab₂ h2).toLp _),
      (hE_mem ab₁ h1).coeFn_toLp, (hE_mem ab₂ h2).coeFn_toLp, Lp.coeFn_zero ℝ p μ]
      with x hinf hc1 hc2 hz
    rw [hinf, Pi.inf_apply, hc1, hc2, hz, Pi.zero_apply]
    by_cases hx1 : x ∈ φ ⁻¹' {ab₁}
    · have hx2 : x ∉ φ ⁻¹' {ab₂} := fun hx2 ↦
        hne ((mem_singleton_iff.mp (mem_preimage.mp hx1)).symm.trans
          (mem_singleton_iff.mp (mem_preimage.mp hx2)))
      simp [hx1, hx2]
    · by_cases hx2 : x ∈ φ ⁻¹' {ab₂} <;> simp [hx1, hx2]
  have hdecomp : ∀ (π : ℝ × ℝ → ℝ) (hπ0 : π (0, 0) = 0) (f : SimpleFunc α ℝ),
      (∀ x, f x = π (φ x)) → ∀ s : Lp ℝ p μ, s =ᵐ[μ] f → s = ∑ ab ∈ R, π ab • w ab := by
    intro π hπ0 f hf_eq s hs_ae
    ext1
    have hsmul : ∀ ab ∈ R, ⇑(π ab • w ab) =ᵐ[μ]
        fun x ↦ π ab * (φ ⁻¹' {ab}).indicator (fun _ ↦ (1 : ℝ)) x := fun ab hab ↦ by
      rw [hw_eq ab hab]
      filter_upwards [Lp.coeFn_smul (π ab) ((hE_mem ab hab).toLp _),
        (hE_mem ab hab).coeFn_toLp] with x hs hc
      rw [hs, Pi.smul_apply, hc, smul_eq_mul]
    filter_upwards [hs_ae, coeFn_finset_sum R (fun ab ↦ π ab • w ab),
      (ae_ball_iff R.countable_toSet).mpr hsmul] with x hfx hsum hxall
    rw [hfx, hsum, Finset.sum_congr rfl fun ab hab ↦ hxall ab hab]
    by_cases h00 : φ x = (0, 0)
    · rw [hf_eq x, h00, hπ0, eq_comm]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hab_ne : ab ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_filter.mp hab).1).1
      have hx_not : x ∉ φ ⁻¹' {ab} := fun hx ↦ hab_ne ((mem_preimage.mp hx).symm.trans h00)
      simp [hx_not]
    · have hmemR : φ x ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨h00, φ.mem_range_self x⟩, hf₁_nonneg x, hf₂_nonneg x⟩
      rw [Finset.sum_eq_single (φ x)]
      · have hx_in : x ∈ φ ⁻¹' {φ x} := mem_preimage.mpr rfl
        rw [indicator_of_mem hx_in, mul_one, hf_eq x]
      · intro ab _ hab_ne
        have hx_not : x ∉ φ ⁻¹' {ab} := fun hx ↦ hab_ne (mem_preimage.mp hx).symm
        simp [hx_not]
      · intro hnot
        exact False.elim (hnot hmemR)
  have hs₁_decomp := hdecomp Prod.fst rfl f₁ (fun _ ↦ rfl) s₁ hf₁_ae
  have hs₂_decomp := hdecomp Prod.snd rfl f₂ (fun _ ↦ rfl) s₂ hf₂_ae
  have hsum_decomp : (s₁ : Lp ℝ p μ) + (s₂ : Lp ℝ p μ) = ∑ ab ∈ R, (ab.1 + ab.2) • w ab := by
    rw [hs₁_decomp, hs₂_decomp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ab _ ↦ (add_smul ab.1 ab.2 (w ab)).symm
  have hc1 : ∀ ab ∈ R, 0 ≤ ab.1 := fun ab hab ↦ (Finset.mem_filter.mp hab).2.1
  have hc2 : ∀ ab ∈ R, 0 ≤ ab.2 := fun ab hab ↦ (Finset.mem_filter.mp hab).2.2
  have hc12 : ∀ ab ∈ R, 0 ≤ ab.1 + ab.2 := fun ab hab ↦ add_nonneg (hc1 ab hab) (hc2 ab hab)
  rw [hsum_decomp, hs₁_decomp, hs₂_decomp,
    map_finset_sum_of_disjoint hF_norm hF_smul hF_disj_add R hc12 hw_nonneg hw_disj,
    map_finset_sum_of_disjoint hF_norm hF_smul hF_disj_add R hc1 hw_nonneg hw_disj,
    map_finset_sum_of_disjoint hF_norm hF_smul hF_disj_add R hc2 hw_nonneg hw_disj,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ab _ ↦ add_smul ab.1 ab.2 (F (w ab))

private lemma map_add_of_nonneg (hp_top : p ≠ ∞)
    {F : Lp ℝ p μ → Lp ℝ p ν}
    (hF_norm : ∀ {u}, 0 ≤ u → ‖F u‖ = ‖u‖)
    (hF_smul : ∀ {r : ℝ} {u}, 0 ≤ r → 0 ≤ u → F (r • u) = r • F u)
    (hF_cont : ContinuousOn F {u : Lp ℝ p μ | 0 ≤ u})
    (hF_disj_add : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → F (u + v) = F u + F v)
    {u v : Lp ℝ p μ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    F (u + v) = F u + F v := by
  let hd := Lp.simpleFunc.denseRange_coeSimpleFuncNonnegToLpNonneg p μ ℝ hp_top
  have hd_prod : DenseRange (Prod.map
      (Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg p μ ℝ)
      (Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg p μ ℝ)) := hd.prodMap hd
  let P : Nonneg (Lp ℝ p μ) × Nonneg (Lp ℝ p μ) → Prop :=
    fun xy ↦ F (xy.1.val + xy.2.val) = F xy.1.val + F xy.2.val
  have hF_restrict : Continuous (fun x : Nonneg (Lp ℝ p μ) ↦ F x.val) :=
    hF_cont.comp_continuous Nonneg.continuous_val fun x ↦ x.val_nonneg
  have hadd_cont : Continuous
      (fun xy : Nonneg (Lp ℝ p μ) × Nonneg (Lp ℝ p μ) ↦ F (xy.1.val + xy.2.val)) :=
    hF_cont.comp_continuous
      ((Nonneg.continuous_val.comp continuous_fst).add
        (Nonneg.continuous_val.comp continuous_snd))
      fun xy ↦ add_nonneg xy.1.val_nonneg xy.2.val_nonneg
  have hrhs_cont : Continuous
      (fun xy : Nonneg (Lp ℝ p μ) × Nonneg (Lp ℝ p μ) ↦ F xy.1.val + F xy.2.val) :=
    (hF_restrict.comp continuous_fst).add (hF_restrict.comp continuous_snd)
  have hclosed : IsClosed {xy | P xy} := isClosed_eq hadd_cont hrhs_cont
  exact DenseRange.induction_on hd_prod (p := P)
    (⟨⟨u, hu⟩, ⟨v, hv⟩⟩ : Nonneg (Lp ℝ p μ) × Nonneg (Lp ℝ p μ)) hclosed
    fun st ↦ map_add_simpleFunc_nonneg hF_norm hF_smul hF_disj_add st.1.val_nonneg st.2.val_nonneg

/-- Extend a continuous, norm-preserving, positively homogeneous, disjointly additive cone
bijection `(F, G)` between `{0 ≤ u} ⊆ Lp ℝ p μ` and `{0 ≤ v} ⊆ Lp ℝ p ν` (`1 ≤ p < ∞`) to a
surjective real-linear isometric order isomorphism `Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν`. -/
noncomputable def linearIsometryEquivOfPositiveCone (hp_top : p ≠ ∞)
    (F : Lp ℝ p μ → Lp ℝ p ν) (G : Lp ℝ p ν → Lp ℝ p μ)
    (hF_nonneg : ∀ {u}, 0 ≤ u → 0 ≤ F u)
    (hG_nonneg : ∀ {v}, 0 ≤ v → 0 ≤ G v)
    (hFG : ∀ {u}, 0 ≤ u → G (F u) = u)
    (hGF : ∀ {v}, 0 ≤ v → F (G v) = v)
    (hF_norm : ∀ {u}, 0 ≤ u → ‖F u‖ = ‖u‖)
    (hF_smul : ∀ {r : ℝ} {u}, 0 ≤ r → 0 ≤ u → F (r • u) = r • F u)
    (hF_cont : ContinuousOn F {u : Lp ℝ p μ | 0 ≤ u})
    (hF_disj_add : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → F (u + v) = F u + F v) :
    Lp ℝ p μ ≃ₗᵢ[ℝ] Lp ℝ p ν := by
  have hF_add : ∀ {u v : Lp ℝ p μ}, 0 ≤ u → 0 ≤ v → F (u + v) = F u + F v :=
    fun hu hv ↦ map_add_of_nonneg hp_top hF_norm hF_smul hF_cont hF_disj_add hu hv
  have hG_add : ∀ {v₁ v₂ : Lp ℝ p ν}, 0 ≤ v₁ → 0 ≤ v₂ → G (v₁ + v₂) = G v₁ + G v₂ := by
    intro v₁ v₂ hv₁ hv₂
    calc G (v₁ + v₂) = G (F (G v₁) + F (G v₂)) := by rw [hGF hv₁, hGF hv₂]
      _ = G (F (G v₁ + G v₂)) := by rw [← hF_add (hG_nonneg hv₁) (hG_nonneg hv₂)]
      _ = G v₁ + G v₂ := hFG (add_nonneg (hG_nonneg hv₁) (hG_nonneg hv₂))
  have hF_zero : F 0 = 0 := norm_eq_zero.mp (by rw [hF_norm le_rfl, norm_zero])
  have hT_cone_diff : ∀ {a b : Lp ℝ p μ}, 0 ≤ a → 0 ≤ b →
      F ((a - b) ⊔ 0) - F ((-(a - b)) ⊔ 0) = F a - F b := by
    intro a b ha hb
    have hid : ((a - b) ⊔ 0) + b = a + ((-(a - b)) ⊔ 0) := by
      have h := eq_posPart_sub_negPart (a - b)
      calc ((a - b) ⊔ 0) + b
          = (((a - b) ⊔ 0) - ((-(a - b)) ⊔ 0)) + ((-(a - b)) ⊔ 0) + b := by abel
        _ = (a - b) + ((-(a - b)) ⊔ 0) + b := by rw [← h]
        _ = a + ((-(a - b)) ⊔ 0) := by abel
    have hF_eq : F ((a - b) ⊔ 0) + F b = F a + F ((-(a - b)) ⊔ 0) := by
      rw [← hF_add le_sup_right hb, hid, hF_add ha le_sup_right]
    exact sub_eq_sub_iff_add_eq_add.mpr hF_eq
  have hS_cone_diff : ∀ {a b : Lp ℝ p ν}, 0 ≤ a → 0 ≤ b →
      G ((a - b) ⊔ 0) - G ((-(a - b)) ⊔ 0) = G a - G b := by
    intro a b ha hb
    have hid : ((a - b) ⊔ 0) + b = a + ((-(a - b)) ⊔ 0) := by
      have h := eq_posPart_sub_negPart (a - b)
      calc ((a - b) ⊔ 0) + b
          = (((a - b) ⊔ 0) - ((-(a - b)) ⊔ 0)) + ((-(a - b)) ⊔ 0) + b := by abel
        _ = (a - b) + ((-(a - b)) ⊔ 0) + b := by rw [← h]
        _ = a + ((-(a - b)) ⊔ 0) := by abel
    have hG_eq : G ((a - b) ⊔ 0) + G b = G a + G ((-(a - b)) ⊔ 0) := by
      rw [← hG_add le_sup_right hb, hid, hG_add ha le_sup_right]
    exact sub_eq_sub_iff_add_eq_add.mpr hG_eq
  exact
    { toFun := fun x ↦ F (x ⊔ 0) - F ((-x) ⊔ 0)
      map_add' := fun x y ↦ by
        have hid := posPart_add_identity x y
        have hF_eq : F ((x + y) ⊔ 0) + F ((-x) ⊔ 0) + F ((-y) ⊔ 0) =
            F ((-(x + y)) ⊔ 0) + F (x ⊔ 0) + F (y ⊔ 0) := by
          rw [← hF_add le_sup_right le_sup_right,
            ← hF_add (add_nonneg le_sup_right le_sup_right) le_sup_right, hid,
            hF_add (add_nonneg le_sup_right le_sup_right) le_sup_right,
            hF_add le_sup_right le_sup_right]
        calc F ((x + y) ⊔ 0) - F ((-(x + y)) ⊔ 0)
            = (F ((x + y) ⊔ 0) + F ((-x) ⊔ 0) + F ((-y) ⊔ 0)) -
                (F ((-(x + y)) ⊔ 0) + F ((-x) ⊔ 0) + F ((-y) ⊔ 0)) := by abel
          _ = (F ((-(x + y)) ⊔ 0) + F (x ⊔ 0) + F (y ⊔ 0)) -
                (F ((-(x + y)) ⊔ 0) + F ((-x) ⊔ 0) + F ((-y) ⊔ 0)) := by rw [hF_eq]
          _ = (F (x ⊔ 0) - F ((-x) ⊔ 0)) + (F (y ⊔ 0) - F ((-y) ⊔ 0)) := by abel
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        rcases le_total 0 r with hr | hr
        · have hneg : -(r • x) = r • (-x) := (smul_neg r x).symm
          rw [posPart_smul_of_nonneg hr x, hneg, posPart_smul_of_nonneg hr (-x),
            hF_smul hr le_sup_right, hF_smul hr le_sup_right, smul_sub]
        · let s := -r
          have hs : 0 ≤ s := neg_nonneg.mpr hr
          have hrx : r • x = s • (-x) := by simp [s]
          have hnrx : -(r • x) = s • x := by simp [s]
          rw [hnrx, hrx, posPart_smul_of_nonneg hs (-x), posPart_smul_of_nonneg hs x,
            hF_smul hs le_sup_right, hF_smul hs le_sup_right]
          simp only [s, neg_smul, smul_sub]
          abel
      invFun := fun y ↦ G (y ⊔ 0) - G ((-y) ⊔ 0)
      left_inv := fun x ↦ by
        dsimp only
        rw [hS_cone_diff (hF_nonneg le_sup_right) (hF_nonneg le_sup_right),
          hFG le_sup_right, hFG le_sup_right, ← eq_posPart_sub_negPart x]
      right_inv := fun y ↦ by
        dsimp only
        rw [hT_cone_diff (hG_nonneg le_sup_right) (hG_nonneg le_sup_right),
          hGF le_sup_right, hGF le_sup_right, ← eq_posPart_sub_negPart y]
      norm_map' := fun x ↦ by
        have hdisj_F : F (x ⊔ 0) ⊓ F ((-x) ⊔ 0) = 0 :=
          map_inf_eq_zero_of_cone_iso hG_nonneg hFG hGF hF_zero hG_add
            le_sup_right le_sup_right (posPart_inf_negPart x)
            (hF_nonneg le_sup_right) (hF_nonneg le_sup_right)
        calc ‖F (x ⊔ 0) - F ((-x) ⊔ 0)‖
            = ‖F (x ⊔ 0) + F ((-x) ⊔ 0)‖ :=
              norm_sub_eq_norm_add_of_inf_eq_zero (hF_nonneg le_sup_right)
                (hF_nonneg le_sup_right) hdisj_F
          _ = ‖F ((x ⊔ 0) + ((-x) ⊔ 0))‖ := by rw [← hF_add le_sup_right le_sup_right]
          _ = ‖(x ⊔ 0) + ((-x) ⊔ 0)‖ := hF_norm (add_nonneg le_sup_right le_sup_right)
          _ = ‖(x ⊔ 0) - ((-x) ⊔ 0)‖ :=
              (norm_sub_eq_norm_add_of_inf_eq_zero le_sup_right le_sup_right
                (posPart_inf_negPart x)).symm
          _ = ‖x‖ := by rw [← eq_posPart_sub_negPart x] }

theorem linearIsometryEquivOfPositiveCone_apply (hp_top : p ≠ ∞)
    (F : Lp ℝ p μ → Lp ℝ p ν) (G : Lp ℝ p ν → Lp ℝ p μ)
    (hF_nonneg : ∀ {u}, 0 ≤ u → 0 ≤ F u)
    (hG_nonneg : ∀ {v}, 0 ≤ v → 0 ≤ G v)
    (hFG : ∀ {u}, 0 ≤ u → G (F u) = u)
    (hGF : ∀ {v}, 0 ≤ v → F (G v) = v)
    (hF_norm : ∀ {u}, 0 ≤ u → ‖F u‖ = ‖u‖)
    (hF_smul : ∀ {r : ℝ} {u}, 0 ≤ r → 0 ≤ u → F (r • u) = r • F u)
    (hF_cont : ContinuousOn F {u : Lp ℝ p μ | 0 ≤ u})
    (hF_disj_add : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → F (u + v) = F u + F v)
    (x : Lp ℝ p μ) :
    linearIsometryEquivOfPositiveCone hp_top F G hF_nonneg hG_nonneg hFG hGF hF_norm hF_smul
        hF_cont hF_disj_add x =
      F (x ⊔ 0) - F ((-x) ⊔ 0) := by
  rfl

/-- `linearIsometryEquivOfPositiveCone` agrees with `F` on the positive cone `{0 ≤ u}`. -/
theorem linearIsometryEquivOfPositiveCone_apply_of_nonneg (hp_top : p ≠ ∞)
    (F : Lp ℝ p μ → Lp ℝ p ν) (G : Lp ℝ p ν → Lp ℝ p μ)
    (hF_nonneg : ∀ {u}, 0 ≤ u → 0 ≤ F u)
    (hG_nonneg : ∀ {v}, 0 ≤ v → 0 ≤ G v)
    (hFG : ∀ {u}, 0 ≤ u → G (F u) = u)
    (hGF : ∀ {v}, 0 ≤ v → F (G v) = v)
    (hF_norm : ∀ {u}, 0 ≤ u → ‖F u‖ = ‖u‖)
    (hF_smul : ∀ {r : ℝ} {u}, 0 ≤ r → 0 ≤ u → F (r • u) = r • F u)
    (hF_cont : ContinuousOn F {u : Lp ℝ p μ | 0 ≤ u})
    (hF_disj_add : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → F (u + v) = F u + F v)
    {u : Lp ℝ p μ} (hu : 0 ≤ u) :
    linearIsometryEquivOfPositiveCone hp_top F G hF_nonneg hG_nonneg hFG hGF hF_norm hF_smul
        hF_cont hF_disj_add u = F u := by
  rw [linearIsometryEquivOfPositiveCone_apply, sup_eq_left.mpr hu,
    sup_eq_right.mpr (neg_nonpos.mpr hu)]
  have hF0 : F 0 = 0 := norm_eq_zero.mp (by rw [hF_norm le_rfl, norm_zero])
  rw [hF0, sub_zero]

/-- `linearIsometryEquivOfPositiveCone` preserves and reflects the positive cone. -/
theorem linearIsometryEquivOfPositiveCone_nonneg_iff (hp_top : p ≠ ∞)
    (F : Lp ℝ p μ → Lp ℝ p ν) (G : Lp ℝ p ν → Lp ℝ p μ)
    (hF_nonneg : ∀ {u}, 0 ≤ u → 0 ≤ F u)
    (hG_nonneg : ∀ {v}, 0 ≤ v → 0 ≤ G v)
    (hFG : ∀ {u}, 0 ≤ u → G (F u) = u)
    (hGF : ∀ {v}, 0 ≤ v → F (G v) = v)
    (hF_norm : ∀ {u}, 0 ≤ u → ‖F u‖ = ‖u‖)
    (hF_smul : ∀ {r : ℝ} {u}, 0 ≤ r → 0 ≤ u → F (r • u) = r • F u)
    (hF_cont : ContinuousOn F {u : Lp ℝ p μ | 0 ≤ u})
    (hF_disj_add : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → F (u + v) = F u + F v)
    (u : Lp ℝ p μ) :
    0 ≤ linearIsometryEquivOfPositiveCone hp_top F G hF_nonneg hG_nonneg hFG hGF hF_norm hF_smul
        hF_cont hF_disj_add u ↔ 0 ≤ u := by
  let T := linearIsometryEquivOfPositiveCone hp_top F G hF_nonneg hG_nonneg hFG hGF hF_norm
    hF_smul hF_cont hF_disj_add
  refine ⟨fun hTu ↦ ?_, fun hu ↦ ?_⟩
  · have hsymm : T.symm (T u) = G ((T u) ⊔ 0) - G ((-(T u)) ⊔ 0) := rfl
    rw [T.symm_apply_apply, sup_eq_left.mpr hTu, sup_eq_right.mpr (neg_nonpos.mpr hTu)] at hsymm
    have hF0 : F 0 = 0 := norm_eq_zero.mp (by rw [hF_norm le_rfl, norm_zero])
    have hG0 : G 0 = 0 := by rw [← hF0, hFG le_rfl]
    rw [hG0, sub_zero] at hsymm
    exact hsymm ▸ hG_nonneg hTu
  · change 0 ≤ T u
    rw [linearIsometryEquivOfPositiveCone_apply_of_nonneg hp_top F G hF_nonneg hG_nonneg hFG hGF
      hF_norm hF_smul hF_cont hF_disj_add hu]
    exact hF_nonneg hu

end PositiveConeExtension

section L1PositiveSphereTingley

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private def metricBetweenSet {M : Type*} [MetricSpace M] (x y : M) : Set M :=
  {w : M | dist x w + dist w y = dist x y}

private noncomputable def halveSet {M : Type*} [MetricSpace M] (S₀ : Set M) : ℕ → Set M
  | 0 => S₀
  | n + 1 => {z ∈ halveSet S₀ n | ∀ w ∈ halveSet S₀ n, dist z w ≤ 2⁻¹ * Metric.diam (halveSet S₀ n)}

private lemma halveSet_subset_zero {M : Type*} [MetricSpace M] (S₀ : Set M) :
    ∀ n : ℕ, halveSet S₀ n ⊆ S₀
  | 0 => Subset.rfl
  | n + 1 => Subset.trans (fun _ hz ↦ hz.1) (halveSet_subset_zero S₀ n)

private lemma isBounded_halveSet {M : Type*} [MetricSpace M] {S₀ : Set M}
    (hS₀ : Bornology.IsBounded S₀) (n : ℕ) : Bornology.IsBounded (halveSet S₀ n) :=
  hS₀.subset (halveSet_subset_zero S₀ n)

private lemma diam_halveSet_le {M : Type*} [MetricSpace M] {S₀ : Set M}
    (hS₀ : Bornology.IsBounded S₀) :
    ∀ n : ℕ, Metric.diam (halveSet S₀ n) ≤ (2⁻¹ : ℝ) ^ n * Metric.diam S₀
  | 0 => by simp [halveSet]
  | n + 1 => by
    have hstep : Metric.diam (halveSet S₀ (n + 1)) ≤ 2⁻¹ * Metric.diam (halveSet S₀ n) :=
      Metric.diam_le_of_forall_dist_le
        (mul_nonneg (by norm_num) Metric.diam_nonneg)
        fun z₁ hz₁ z₂ hz₂ ↦ hz₁.2 z₂ hz₂.1
    calc Metric.diam (halveSet S₀ (n + 1))
        ≤ 2⁻¹ * Metric.diam (halveSet S₀ n) := hstep
      _ ≤ 2⁻¹ * ((2⁻¹ : ℝ) ^ n * Metric.diam S₀) :=
          mul_le_mul_of_nonneg_left (diam_halveSet_le hS₀ n) (by norm_num)
      _ = (2⁻¹ : ℝ) ^ (n + 1) * Metric.diam S₀ := by ring

private lemma image_metricBetweenSet {M₁ M₂ : Type*} [MetricSpace M₁] [MetricSpace M₂]
    (e : M₁ ≃ᵢ M₂) (x y : M₁) :
    e '' metricBetweenSet x y = metricBetweenSet (e x) (e y) := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
  · rintro ⟨w, hw, rfl⟩
    change dist (e x) (e w) + dist (e w) (e y) = dist (e x) (e y)
    rw [e.dist_eq, e.dist_eq, e.dist_eq]
    exact hw
  · change dist x (e.symm z) + dist (e.symm z) y = dist x y
    rw [← e.dist_eq x (e.symm z), ← e.dist_eq (e.symm z) y, ← e.dist_eq x y,
      e.apply_symm_apply]
    exact hz

private lemma image_halveSet {M₁ M₂ : Type*} [MetricSpace M₁] [MetricSpace M₂]
    (e : M₁ ≃ᵢ M₂) (S₀ : Set M₁) :
    ∀ n : ℕ, e '' halveSet S₀ n = halveSet (e '' S₀) n
  | 0 => rfl
  | n + 1 => by
    have ih := image_halveSet e S₀ n
    have hdiam : Metric.diam (halveSet (e '' S₀) n) = Metric.diam (halveSet S₀ n) := by
      rw [← ih, e.diam_image]
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hx_mem, hx_le⟩, rfl⟩
      refine ⟨ih ▸ mem_image_of_mem e hx_mem, fun w hw ↦ ?_⟩
      rw [← ih] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [hdiam, e.dist_eq]
      exact hx_le z hz
    · rintro ⟨hy_mem, hy_le⟩
      rw [← ih] at hy_mem
      obtain ⟨x, hx_mem, rfl⟩ := hy_mem
      refine ⟨x, ⟨hx_mem, fun z hz ↦ ?_⟩, rfl⟩
      rw [← e.dist_eq, ← hdiam]
      exact hy_le (e z) (ih ▸ mem_image_of_mem e hz)

private lemma norm_add_of_nonneg_one {u v : Lp ℝ 1 μ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖u + v‖ = ‖u‖ + ‖v‖ := by
  rw [L1.norm_eq_integral_of_nonneg (add_nonneg hu hv), L1.norm_eq_integral_of_nonneg hu,
    L1.norm_eq_integral_of_nonneg hv]
  have hcongr : ∫ t, (u + v) t ∂μ = ∫ t, (u t + v t) ∂μ :=
    integral_congr_ae (Lp.coeFn_add u v)
  rw [hcongr, integral_add (L1.integrable_coeFn u) (L1.integrable_coeFn v)]

private lemma abs_sub_add_abs_sub_eq_iff (a b c : ℝ) :
    |a - c| + |c - b| = |a - b| ↔ min a b ≤ c ∧ c ≤ max a b := by
  refine ⟨fun h ↦ ?_, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  · rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
      rcases le_total a c with hac | hca
      · refine ⟨hac, ?_⟩
        by_contra hcb
        push Not at hcb
        rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_pos (sub_pos.mpr hcb)] at h
        linarith
      · by_contra hlt
        have hac_lt : c < a :=
          (eq_or_lt_of_le hca).resolve_left fun heq ↦ hlt ⟨heq ▸ le_rfl, heq.symm ▸ hab⟩
        rw [abs_of_pos (sub_pos.mpr hac_lt),
          abs_of_nonpos (sub_nonpos.mpr (hac_lt.le.trans hab))] at h
        linarith
    · rw [min_eq_right hba, max_eq_left hba]
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
      rcases le_total b c with hbc | hcb
      · refine ⟨hbc, ?_⟩
        by_contra hca
        push Not at hca
        rw [abs_of_neg (sub_neg.mpr hca), abs_of_nonneg (sub_nonneg.mpr hbc)] at h
        linarith
      · by_contra hlt
        have hcb_lt : c < b :=
          (eq_or_lt_of_le hcb).resolve_left fun heq ↦ hlt ⟨heq ▸ le_rfl, heq.symm ▸ hba⟩
        rw [abs_of_nonneg (sub_nonneg.mpr (hcb_lt.le.trans hba)),
          abs_of_neg (sub_neg.mpr hcb_lt)] at h
        linarith
  · rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hmin
      rw [max_eq_right hab] at hmax
      rw [abs_of_nonpos (sub_nonpos.mpr hmin), abs_of_nonpos (sub_nonpos.mpr hmax),
        abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith
    · rw [min_eq_right hba] at hmin
      rw [max_eq_left hba] at hmax
      rw [abs_of_nonneg (sub_nonneg.mpr hmax), abs_of_nonneg (sub_nonneg.mpr hmin),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith

private lemma mem_metricBetweenSet_iff_Icc
    (x y w : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    w ∈ metricBetweenSet x y ↔ x.val ⊓ y.val ≤ w.val ∧ w.val ≤ x.val ⊔ y.val := by
  change dist x w + dist w y = dist x y ↔ _
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub,
    L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hae1 : (fun t ↦ ‖(x.val - w.val) t‖) =ᵐ[μ] fun t ↦ |x.val t - w.val t| := by
    filter_upwards [Lp.coeFn_sub x.val w.val] with t ht
    rw [ht, Pi.sub_apply, Real.norm_eq_abs]
  have hae2 : (fun t ↦ ‖(w.val - y.val) t‖) =ᵐ[μ] fun t ↦ |w.val t - y.val t| := by
    filter_upwards [Lp.coeFn_sub w.val y.val] with t ht
    rw [ht, Pi.sub_apply, Real.norm_eq_abs]
  have hae3 : (fun t ↦ ‖(x.val - y.val) t‖) =ᵐ[μ] fun t ↦ |x.val t - y.val t| := by
    filter_upwards [Lp.coeFn_sub x.val y.val] with t ht
    rw [ht, Pi.sub_apply, Real.norm_eq_abs]
  have hint1 : Integrable (fun t ↦ |x.val t - w.val t|) μ :=
    (L1.integrable_coeFn (x.val - w.val)).norm.congr hae1
  have hint2 : Integrable (fun t ↦ |w.val t - y.val t|) μ :=
    (L1.integrable_coeFn (w.val - y.val)).norm.congr hae2
  have hint3 : Integrable (fun t ↦ |x.val t - y.val t|) μ :=
    (L1.integrable_coeFn (x.val - y.val)).norm.congr hae3
  have hint12 : Integrable (fun t ↦ |x.val t - w.val t| + |w.val t - y.val t|) μ := hint1.add hint2
  rw [integral_congr_ae hae1, integral_congr_ae hae2, integral_congr_ae hae3,
    ← integral_add hint1 hint2, eq_comm,
    integral_eq_iff_of_ae_le hint3 hint12
      (.of_forall fun t ↦ abs_sub_le (x.val t) (w.val t) (y.val t)),
    ← Lp.coeFn_le, ← Lp.coeFn_le]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  · filter_upwards [h, Lp.coeFn_inf x.val y.val] with t ht hinf
    rw [hinf, Pi.inf_apply]
    exact ((abs_sub_add_abs_sub_eq_iff (x.val t) (y.val t) (w.val t)).mp ht.symm).1
  · filter_upwards [h, Lp.coeFn_sup x.val y.val] with t ht hsup
    rw [hsup, Pi.sup_apply]
    exact ((abs_sub_add_abs_sub_eq_iff (x.val t) (y.val t) (w.val t)).mp ht.symm).2
  · filter_upwards [hmin, hmax, Lp.coeFn_inf x.val y.val, Lp.coeFn_sup x.val y.val]
      with t ht1 ht2 hinf hsup
    rw [hinf, Pi.inf_apply] at ht1
    rw [hsup, Pi.sup_apply] at ht2
    exact ((abs_sub_add_abs_sub_eq_iff (x.val t) (y.val t) (w.val t)).mpr ⟨ht1, ht2⟩).symm

private noncomputable def sphereConvPt
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) :=
  ⟨t • x.val + (1 - t) • y.val, by
    rw [NormedSpace.mem_positiveUnitSphere_iff]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    refine ⟨?_, add_nonneg (smul_nonneg ht0 x.property.2) (smul_nonneg ht1 y.property.2)⟩
    rw [norm_add_of_nonneg_one (smul_nonneg ht0 x.property.2) (smul_nonneg ht1 y.property.2),
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
      abs_of_nonneg ht1, x.property.1, y.property.1, mul_one, mul_one, add_sub_cancel]⟩

private noncomputable def sphereMidPt
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) :=
  ⟨(2⁻¹ : ℝ) • (x.val + y.val), by
    have hmem := (sphereConvPt x y 2⁻¹ ⟨by norm_num, by norm_num⟩).property
    have heq :
        (2⁻¹ : ℝ) • (x.val + y.val) = (sphereConvPt x y 2⁻¹ ⟨by norm_num, by norm_num⟩).val := by
      change (2⁻¹ : ℝ) • (x.val + y.val) = (2⁻¹ : ℝ) • x.val + (1 - 2⁻¹ : ℝ) • y.val
      module
    rwa [heq]⟩

private lemma inf_add_sup_eq_add (u v : Lp ℝ 1 μ) : (u ⊓ v) + (u ⊔ v) = u + v := by
  ext1
  filter_upwards [Lp.coeFn_add (u ⊓ v) (u ⊔ v), Lp.coeFn_inf u v, Lp.coeFn_sup u v,
    Lp.coeFn_add u v] with t h1 hinf hsup h2
  rw [h1, Pi.add_apply, hinf, hsup, Pi.inf_apply, Pi.sup_apply, h2, Pi.add_apply, min_add_max]

private noncomputable def sphereReflMap
    (x y w : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) := by
  classical
  exact if hw : w ∈ metricBetweenSet x y then
    ⟨x.val + y.val - w.val, by
      rw [NormedSpace.mem_positiveUnitSphere_iff]
      obtain ⟨_, hmax⟩ := (mem_metricBetweenSet_iff_Icc x y w).mp hw
      have hsum : x.val + y.val = (x.val ⊓ y.val) + (x.val ⊔ y.val) :=
        (inf_add_sup_eq_add x.val y.val).symm
      have hr_ge : x.val ⊓ y.val ≤ x.val + y.val - w.val := by
        rw [hsum, add_sub_assoc]
        exact le_add_of_nonneg_right (sub_nonneg.mpr hmax)
      have hr_nonneg : 0 ≤ x.val + y.val - w.val := (le_inf x.property.2 y.property.2).trans hr_ge
      refine ⟨?_, hr_nonneg⟩
      have hnorm_sum : ‖(x.val + y.val - w.val) + w.val‖ = ‖x.val + y.val - w.val‖ + ‖w.val‖ :=
        norm_add_of_nonneg_one hr_nonneg w.property.2
      rw [sub_add_cancel, norm_add_of_nonneg_one x.property.2 y.property.2, x.property.1,
        y.property.1, w.property.1] at hnorm_sum
      linarith⟩
  else w

private lemma sphereReflMap_coe_of_mem
    {x y w : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)} (hw : w ∈ metricBetweenSet x y) :
    (sphereReflMap x y w : Lp ℝ 1 μ) = x.val + y.val - w.val := by
  classical
  dsimp only [sphereReflMap]
  split_ifs with h
  · rfl
  · exact False.elim (h hw)

private lemma sphereMidPt_mem_metricBetweenSet
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    sphereMidPt x y ∈ metricBetweenSet x y := by
  change dist x (sphereMidPt x y) + dist (sphereMidPt x y) y = dist x y
  rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
    dist_eq_norm_sub, dist_eq_norm_sub, dist_eq_norm_sub]
  have h1 : x.val - (sphereMidPt x y).val = (2⁻¹ : ℝ) • (x.val - y.val) := by
    change x.val - (2⁻¹ : ℝ) • (x.val + y.val) = (2⁻¹ : ℝ) • (x.val - y.val); module
  have h2 : (sphereMidPt x y).val - y.val = (2⁻¹ : ℝ) • (x.val - y.val) := by
    change (2⁻¹ : ℝ) • (x.val + y.val) - y.val = (2⁻¹ : ℝ) • (x.val - y.val); module
  rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  ring

private lemma sphereReflMap_mem_metricBetweenSet
    {x y w : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)} (hw : w ∈ metricBetweenSet x y) :
    sphereReflMap x y w ∈ metricBetweenSet x y := by
  rw [mem_metricBetweenSet_iff_Icc] at hw ⊢
  rw [sphereReflMap_coe_of_mem ((mem_metricBetweenSet_iff_Icc x y w).mpr hw)]
  have hsum : x.val + y.val = (x.val ⊓ y.val) + (x.val ⊔ y.val) :=
    (inf_add_sup_eq_add x.val y.val).symm
  refine ⟨?_, ?_⟩
  · rw [hsum, add_sub_assoc]
    exact le_add_of_nonneg_right (sub_nonneg.mpr hw.2)
  · have hrew : x.val + y.val - w.val = (x.val ⊔ y.val) - (w.val - (x.val ⊓ y.val)) := by
      rw [hsum]; abel
    rw [hrew]
    exact sub_le_self _ (sub_nonneg.mpr hw.1)

private lemma isBounded_metricBetweenSet
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    Bornology.IsBounded (metricBetweenSet x y) ∧ Metric.diam (metricBetweenSet x y) ≤ 2 := by
  have hbound : ∀ u ∈ metricBetweenSet x y, ∀ v ∈ metricBetweenSet x y, dist u v ≤ 2 := by
    intro u _ v _
    rw [Subtype.dist_eq, dist_eq_norm_sub]
    calc ‖u.val - v.val‖ ≤ ‖u.val‖ + ‖v.val‖ := norm_sub_le u.val v.val
      _ = 2 := by rw [u.property.1, v.property.1]; norm_num
  exact ⟨Metric.isBounded_iff.mpr ⟨2, hbound⟩,
    Metric.diam_le_of_forall_dist_le (by norm_num) hbound⟩

private lemma sphereMidPt_and_refl_mem_halveSet
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    ∀ n : ℕ, sphereMidPt x y ∈ halveSet (metricBetweenSet x y) n ∧
      ∀ w ∈ halveSet (metricBetweenSet x y) n,
        sphereReflMap x y w ∈ halveSet (metricBetweenSet x y) n
  | 0 => ⟨sphereMidPt_mem_metricBetweenSet x y, fun _ hw ↦ sphereReflMap_mem_metricBetweenSet hw⟩
  | n + 1 => by
    obtain ⟨hmid, hrefl⟩ := sphereMidPt_and_refl_mem_halveSet x y n
    have hbnd : Bornology.IsBounded (halveSet (metricBetweenSet x y) n) :=
      isBounded_halveSet (isBounded_metricBetweenSet x y).1 n
    refine ⟨⟨hmid, fun w hw ↦ ?_⟩, fun w hw ↦ ⟨hrefl w hw.1, fun z hz ↦ ?_⟩⟩
    · have hw0 : w ∈ metricBetweenSet x y := halveSet_subset_zero (metricBetweenSet x y) n hw
      have hrw : sphereReflMap x y w ∈ halveSet (metricBetweenSet x y) n := hrefl w hw
      have hdist_eq : dist (sphereMidPt x y) w = 2⁻¹ * dist (sphereReflMap x y w) w := by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm_sub, dist_eq_norm_sub,
          sphereReflMap_coe_of_mem hw0]
        have halg :
            (sphereMidPt x y).val - w.val = (2⁻¹ : ℝ) • ((x.val + y.val - w.val) - w.val) := by
          change (2⁻¹ : ℝ) • (x.val + y.val) - w.val =
            (2⁻¹ : ℝ) • ((x.val + y.val - w.val) - w.val)
          module
        rw [halg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      rw [hdist_eq]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbnd hrw hw) (by norm_num)
    · have hw0 : w ∈ metricBetweenSet x y := halveSet_subset_zero (metricBetweenSet x y) n hw.1
      have hz0 : z ∈ metricBetweenSet x y := halveSet_subset_zero (metricBetweenSet x y) n hz
      have hrz : sphereReflMap x y z ∈ halveSet (metricBetweenSet x y) n := hrefl z hz
      have hdist_eq : dist (sphereReflMap x y w) z = dist w (sphereReflMap x y z) := by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm_sub, dist_eq_norm_sub,
          sphereReflMap_coe_of_mem hw0, sphereReflMap_coe_of_mem hz0]
        have halg : (x.val + y.val - w.val) - z.val = -((w.val - (x.val + y.val - z.val))) := by
          abel
        rw [halg, norm_neg]
      rw [hdist_eq]
      exact hw.2 (sphereReflMap x y z) hrz

private lemma isometryEquiv_map_sphereMidPt
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    e (sphereMidPt x y) = sphereMidPt (e x) (e y) := by
  obtain ⟨hbnd, hdiam2⟩ := isBounded_metricBetweenSet (e x) (e y)
  have hdist_le : ∀ n : ℕ,
      dist (e (sphereMidPt x y)) (sphereMidPt (e x) (e y)) ≤ (2⁻¹ : ℝ) ^ n * 2 := fun n ↦ by
    have hm1 : e (sphereMidPt x y) ∈ halveSet (metricBetweenSet (e x) (e y)) n := by
      rw [← image_metricBetweenSet e x y, ← image_halveSet e (metricBetweenSet x y) n]
      exact mem_image_of_mem e (sphereMidPt_and_refl_mem_halveSet x y n).1
    have hm2 : sphereMidPt (e x) (e y) ∈ halveSet (metricBetweenSet (e x) (e y)) n :=
      (sphereMidPt_and_refl_mem_halveSet (e x) (e y) n).1
    calc dist (e (sphereMidPt x y)) (sphereMidPt (e x) (e y))
        ≤ Metric.diam (halveSet (metricBetweenSet (e x) (e y)) n) :=
          Metric.dist_le_diam_of_mem (isBounded_halveSet hbnd n) hm1 hm2
      _ ≤ (2⁻¹ : ℝ) ^ n * Metric.diam (metricBetweenSet (e x) (e y)) := diam_halveSet_le hbnd n
      _ ≤ (2⁻¹ : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_left hdiam2 (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (2 : ℝ)
  exact dist_le_zero.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hdist_le))

private lemma forall_Icc_of_closed_midpoint {P : Set.Icc (0 : ℝ) 1 → Prop}
    (hclosed : IsClosed {t : Set.Icc (0 : ℝ) 1 | P t})
    (h0 : P ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    (h1 : P ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
    (hmid : ∀ a b : Set.Icc (0 : ℝ) 1, P a → P b →
      P ⟨2⁻¹ * (a.val + b.val),
        ⟨by linarith [a.property.1, b.property.1], by linarith [a.property.2, b.property.2]⟩⟩) :
    ∀ t : Set.Icc (0 : ℝ) 1, P t := by
  have hdyadic : ∀ m : ℕ, ∀ k : ℕ, (hk : k ≤ 2 ^ m) →
      P ⟨(k : ℝ) / (2 : ℝ) ^ m, ⟨by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩⟩ := by
    intro m
    induction m with
    | zero =>
      intro k hk
      interval_cases k
      · convert h0 using 1; ext; norm_num
      · convert h1 using 1; ext; norm_num
    | succ m ih =>
      intro k hk
      rcases k.even_or_odd with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj : j ≤ 2 ^ m := by omega
        convert ih j hj using 1
        ext
        push_cast [pow_succ']
        field_simp
        ring
      · have hj1 : j + 1 ≤ 2 ^ m := by omega
        have hj0 : j ≤ 2 ^ m := by omega
        convert hmid _ _ (ih j hj0) (ih (j + 1) hj1) using 1
        ext
        push_cast [pow_succ']
        field_simp
        ring
  intro t
  have hfloor_le : ∀ n : ℕ, ⌊t.val * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n := fun n ↦ by
    refine Nat.floor_le_of_le ?_
    calc t.val * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right t.property.2 (by positivity)
      _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
  let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(⌊t.val * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n, ⟨by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast hfloor_le n)⟩⟩
  have hseq_mem : ∀ n : ℕ, seq n ∈ {s : Set.Icc (0 : ℝ) 1 | P s} := fun n ↦
    hdyadic n ⌊t.val * (2 : ℝ) ^ n⌋₊ (hfloor_le n)
  have htend_val : Tendsto (fun n : ℕ ↦ (seq n).val) atTop (𝓝 t.val) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have ht0 : 0 ≤ t.val * (2 : ℝ) ^ n := mul_nonneg t.property.1 (by positivity)
    have hle1 : (⌊t.val * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ t.val * (2 : ℝ) ^ n := Nat.floor_le ht0
    have hlt2 : t.val * (2 : ℝ) ^ n < (⌊t.val * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hd1 : (seq n).val ≤ t.val := (div_le_iff₀ h2pos).mpr hle1
    have hd2 : t.val - (2⁻¹ : ℝ) ^ n < (seq n).val := by
      have hdiv : t.val < ((⌊t.val * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n :=
        (lt_div_iff₀ h2pos).mpr hlt2
      rw [add_div, one_div, ← inv_pow] at hdiv
      change t.val - (2⁻¹ : ℝ) ^ n < (⌊t.val * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n
      linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hd1)]
    have hN_n := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN_n
    linarith
  exact hclosed.mem_of_tendsto (tendsto_subtype_rng.mpr htend_val) (Eventually.of_forall hseq_mem)

private lemma isometryEquiv_map_sphereConvPt
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    (x y : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ))
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (e (sphereConvPt x y t ht) : Lp ℝ 1 ν) = t • (e x).val + (1 - t) • (e y).val := by
  let f : Set.Icc (0 : ℝ) 1 → NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) :=
    fun s ↦ sphereConvPt x y s.val s.property
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.smul continuous_const).add
      ((continuous_const.sub continuous_subtypeVal).smul continuous_const)
  have hclosed : IsClosed
      {s : Set.Icc (0 : ℝ) 1 |
        (e (f s) : Lp ℝ 1 ν) = s.val • (e x).val + (1 - s.val) • (e y).val} :=
    isClosed_eq (continuous_subtypeVal.comp (e.continuous.comp hf_cont))
      ((continuous_subtypeVal.smul continuous_const).add
        ((continuous_const.sub continuous_subtypeVal).smul continuous_const))
  refine forall_Icc_of_closed_midpoint hclosed ?_ ?_ (fun a b ha hb ↦ ?_) ⟨t, ht⟩
  · have hf0 : f 0 = y := by ext1; simp [f, sphereConvPt]
    change (e (f 0) : Lp ℝ 1 ν) = (0 : ℝ) • (e x).val + (1 - (0 : ℝ)) • (e y).val
    simp [hf0]
  · have hf1 : f 1 = x := by ext1; simp [f, sphereConvPt]
    change (e (f 1) : Lp ℝ 1 ν) = (1 : ℝ) • (e x).val + (1 - (1 : ℝ)) • (e y).val
    simp [hf1]
  · have hf_mid : f ⟨2⁻¹ * (a.val + b.val),
        ⟨by linarith [a.property.1, b.property.1], by linarith [a.property.2, b.property.2]⟩⟩ =
        sphereMidPt (f a) (f b) := by
      ext1
      change (2⁻¹ * (a.val + b.val)) • x.val + (1 - 2⁻¹ * (a.val + b.val)) • y.val =
        (2⁻¹ : ℝ) • ((a.val • x.val + (1 - a.val) • y.val) + (b.val • x.val + (1 - b.val) • y.val))
      module
    change (e (f ⟨2⁻¹ * (a.val + b.val), _⟩) : Lp ℝ 1 ν) = _
    rw [hf_mid, isometryEquiv_map_sphereMidPt e (f a) (f b)]
    change (2⁻¹ : ℝ) • ((e (f a) : Lp ℝ 1 ν) + (e (f b) : Lp ℝ 1 ν)) = _
    rw [ha, hb]
    module

private noncomputable def coneExtendOne
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    (u : Lp ℝ 1 μ) : Lp ℝ 1 ν := by
  classical
  exact if hu : 0 ≤ u ∧ u ≠ 0 then ‖u‖ • (e (toPosUnitSphere hu.1 hu.2)).val else 0

private lemma coneExtendOne_zero
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν)) :
    coneExtendOne e 0 = 0 := by
  classical
  dsimp only [coneExtendOne]
  split_ifs with h
  · exact False.elim (h.2 rfl)
  · rfl

private lemma coneExtendOne_sphere
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    (x : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ)) :
    coneExtendOne e x.val = (e x).val := by
  classical
  have hx_ne : x.val ≠ 0 := fun h0 ↦
    zero_ne_one ((by rw [h0, norm_zero] : ‖x.val‖ = 0).symm.trans x.property.1)
  dsimp only [coneExtendOne]
  split_ifs with h
  · have hsub : toPosUnitSphere h.1 h.2 = x := by
      ext1
      change ‖x.val‖⁻¹ • x.val = x.val
      simp [x.property.1]
    rw [hsub, x.property.1, one_smul]
  · exact False.elim (h ⟨x.property.2, hx_ne⟩)

private lemma coneExtendOne_nonneg
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    {u : Lp ℝ 1 μ} : 0 ≤ coneExtendOne e u := by
  classical
  dsimp only [coneExtendOne]
  split_ifs with h
  · exact smul_nonneg (norm_nonneg u) (e _).property.2
  · exact le_rfl

private lemma coneExtendOne_norm
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    {u : Lp ℝ 1 μ} (hu : 0 ≤ u) : ‖coneExtendOne e u‖ = ‖u‖ := by
  classical
  dsimp only [coneExtendOne]
  split_ifs with h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u), (e _).property.1, mul_one]
  · have hu0 : u = 0 := by
      by_contra hne
      exact h ⟨hu, hne⟩
    rw [hu0, norm_zero, norm_zero]

private lemma coneExtendOne_smul
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    {r : ℝ} {u : Lp ℝ 1 μ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    coneExtendOne e (r • u) = r • coneExtendOne e u := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_smul, zero_smul, coneExtendOne_zero]
  · by_cases hu0 : u = 0
    · rw [hu0, smul_zero, coneExtendOne_zero, smul_zero]
    · classical
      have hru_ne : r • u ≠ 0 := smul_ne_zero hr_pos.ne' hu0
      have hru_nonneg : 0 ≤ r • u := smul_nonneg hr hu
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      dsimp only [coneExtendOne]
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

private lemma coneExtendOne_continuousOn
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν)) :
    ContinuousOn (coneExtendOne e) {u : Lp ℝ 1 μ | 0 ≤ u} := by
  have hlip : ∀ u ∈ {w : Lp ℝ 1 μ | 0 ≤ w}, ∀ v ∈ {w : Lp ℝ 1 μ | 0 ≤ w},
      ‖coneExtendOne e u - coneExtendOne e v‖ ≤ 3 * ‖u - v‖ := by
    intro u hu v hv
    by_cases hu0 : u = 0
    · rw [hu0, coneExtendOne_zero, zero_sub, zero_sub, norm_neg, norm_neg, coneExtendOne_norm e hv]
      linarith [norm_nonneg v]
    · by_cases hv0 : v = 0
      · rw [hv0, coneExtendOne_zero, sub_zero, sub_zero, coneExtendOne_norm e hu]
        linarith [norm_nonneg u]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let xu := toPosUnitSphere hu hu0
        let xv := toPosUnitSphere hv hv0
        have hFu : coneExtendOne e u = ‖u‖ • (e xu).val := by
          rw [← coneExtendOne_sphere e xu, ← coneExtendOne_smul e hnu.le xu.property.2]
          exact congrArg (coneExtendOne e) (smul_inv_smul₀ hnu.ne' u).symm
        have hFv : coneExtendOne e v = ‖v‖ • (e xv).val := by
          rw [← coneExtendOne_sphere e xv, ← coneExtendOne_smul e hnv.le xv.property.2]
          exact congrArg (coneExtendOne e) (smul_inv_smul₀ hnv.ne' v).symm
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
              refine add_le_add (abs_norm_sub_norm_le u v) (hscaled_le.trans (add_le_add ?_ le_rfl))
              rw [abs_sub_comm]
              exact abs_norm_sub_norm_le u v
          _ = 3 * ‖u - v‖ := by ring
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / 3, by positivity, fun v hv hdist ↦ ?_⟩
  rw [dist_eq_norm_sub] at hdist ⊢
  calc ‖coneExtendOne e v - coneExtendOne e u‖
      ≤ 3 * ‖v - u‖ := hlip v hv u hu
    _ < 3 * (ε / 3) := mul_lt_mul_of_pos_left hdist (by norm_num)
    _ = ε := by ring

private lemma coneExtendOne_add
    (e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν))
    {u v : Lp ℝ 1 μ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    coneExtendOne e (u + v) = coneExtendOne e u + coneExtendOne e v := by
  by_cases hu0 : u = 0
  · rw [hu0, zero_add, coneExtendOne_zero, zero_add]
  · by_cases hv0 : v = 0
    · rw [hv0, add_zero, coneExtendOne_zero, add_zero]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hsum_pos : 0 < ‖u‖ + ‖v‖ := add_pos hnu hnv
      let xu := toPosUnitSphere hu hu0
      let xv := toPosUnitSphere hv hv0
      let t : ℝ := ‖u‖ / (‖u‖ + ‖v‖)
      have ht : t ∈ Set.Icc 0 1 :=
        ⟨by positivity, (div_le_one hsum_pos).mpr (le_add_of_nonneg_right hnv.le)⟩
      have h1mt : 1 - t = ‖v‖ / (‖u‖ + ‖v‖) := by dsimp only [t]; field_simp [hsum_pos.ne']; ring
      have huv_eq : u + v = (‖u‖ + ‖v‖) • (sphereConvPt xu xv t ht).val := by
        change u + v = (‖u‖ + ‖v‖) • (t • (‖u‖⁻¹ • u) + (1 - t) • (‖v‖⁻¹ • v))
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1mt]
        have hc1 : (‖u‖ + ‖v‖) * t * ‖u‖⁻¹ = 1 := by
          dsimp only [t]; field_simp [hsum_pos.ne', hnu.ne']
        have hc2 : (‖u‖ + ‖v‖) * (‖v‖ / (‖u‖ + ‖v‖)) * ‖v‖⁻¹ = 1 := by
          field_simp [hsum_pos.ne', hnv.ne']
        rw [hc1, hc2, one_smul, one_smul]
      have hFu : coneExtendOne e u = ‖u‖ • (e xu).val := by
        rw [← coneExtendOne_sphere e xu, ← coneExtendOne_smul e hnu.le xu.property.2]
        exact congrArg (coneExtendOne e) (smul_inv_smul₀ hnu.ne' u).symm
      have hFv : coneExtendOne e v = ‖v‖ • (e xv).val := by
        rw [← coneExtendOne_sphere e xv, ← coneExtendOne_smul e hnv.le xv.property.2]
        exact congrArg (coneExtendOne e) (smul_inv_smul₀ hnv.ne' v).symm
      rw [huv_eq, coneExtendOne_smul e hsum_pos.le (sphereConvPt xu xv t ht).property.2,
        coneExtendOne_sphere e (sphereConvPt xu xv t ht),
        isometryEquiv_map_sphereConvPt e xu xv t ht, smul_add, smul_smul, smul_smul, h1mt,
        hFu, hFv]
      have hd1 : (‖u‖ + ‖v‖) * t = ‖u‖ := by dsimp only [t]; field_simp [hsum_pos.ne']
      have hd2 : (‖u‖ + ‖v‖) * (‖v‖ / (‖u‖ + ‖v‖)) = ‖v‖ := by field_simp [hsum_pos.ne']
      rw [hd1, hd2]

/-- Every surjective isometry between the positive unit spheres of real $L^1$ spaces extends
uniquely to a surjective real-linear isometric order isomorphism on the whole spaces. -/
theorem existsUnique_linearIsometryEquiv_of_positiveUnitSphere_one
    {Δ : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! T : Lp ℝ 1 μ ≃ₗᵢ[ℝ] Lp ℝ 1 ν,
      (∀ u, 0 ≤ T u ↔ 0 ≤ u) ∧
        ∀ x : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ), T x.val = (Δ x).val := by
  let e : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) ≃ᵢ
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν) :=
    { Equiv.ofBijective Δ ⟨hiso.injective, hsurj⟩ with isometry_toFun := hiso }
  have hFG : ∀ {u : Lp ℝ 1 μ}, 0 ≤ u → coneExtendOne e.symm (coneExtendOne e u) = u :=
    fun {u} hu ↦ by
      by_cases hu0 : u = 0
      · rw [hu0, coneExtendOne_zero, coneExtendOne_zero]
      · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let xu := toPosUnitSphere hu hu0
        have hu_eq : u = ‖u‖ • xu.val := (smul_inv_smul₀ hn.ne' u).symm
        calc coneExtendOne e.symm (coneExtendOne e u)
            = coneExtendOne e.symm (coneExtendOne e (‖u‖ • xu.val)) :=
              congrArg (fun z ↦ coneExtendOne e.symm (coneExtendOne e z)) hu_eq
          _ = ‖u‖ • (e.symm (e xu)).val := by
              rw [coneExtendOne_smul e hn.le xu.property.2, coneExtendOne_sphere e xu,
                coneExtendOne_smul e.symm hn.le (e xu).property.2,
                coneExtendOne_sphere e.symm (e xu)]
          _ = u := by rw [e.symm_apply_apply, ← hu_eq]
  have hGF : ∀ {v : Lp ℝ 1 ν}, 0 ≤ v → coneExtendOne e (coneExtendOne e.symm v) = v :=
    fun {v} hv ↦ by
      by_cases hv0 : v = 0
      · rw [hv0, coneExtendOne_zero, coneExtendOne_zero]
      · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let yv := toPosUnitSphere hv hv0
        have hv_eq : v = ‖v‖ • yv.val := (smul_inv_smul₀ hn.ne' v).symm
        calc coneExtendOne e (coneExtendOne e.symm v)
            = coneExtendOne e (coneExtendOne e.symm (‖v‖ • yv.val)) :=
              congrArg (fun z ↦ coneExtendOne e (coneExtendOne e.symm z)) hv_eq
          _ = ‖v‖ • (e (e.symm yv)).val := by
              rw [coneExtendOne_smul e.symm hn.le yv.property.2, coneExtendOne_sphere e.symm yv,
                coneExtendOne_smul e hn.le (e.symm yv).property.2,
                coneExtendOne_sphere e (e.symm yv)]
          _ = v := by rw [e.apply_symm_apply, ← hv_eq]
  let T := linearIsometryEquivOfPositiveCone ENNReal.one_ne_top (coneExtendOne e)
    (coneExtendOne e.symm) (fun _ ↦ coneExtendOne_nonneg e) (fun _ ↦ coneExtendOne_nonneg e.symm)
    hFG hGF (coneExtendOne_norm e) (coneExtendOne_smul e) (coneExtendOne_continuousOn e)
    (fun hu hv _ ↦ coneExtendOne_add e hu hv)
  have hT_eq : ∀ x : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ), T x.val = (Δ x).val := fun x ↦ by
    change linearIsometryEquivOfPositiveCone _ _ _ _ _ _ _ _ _ _ _ x.val = (Δ x).val
    rw [linearIsometryEquivOfPositiveCone_apply_of_nonneg ENNReal.one_ne_top (coneExtendOne e)
      (coneExtendOne e.symm) (fun _ ↦ coneExtendOne_nonneg e) (fun _ ↦ coneExtendOne_nonneg e.symm)
      hFG hGF (coneExtendOne_norm e) (coneExtendOne_smul e) (coneExtendOne_continuousOn e)
      (fun hu hv _ ↦ coneExtendOne_add e hu hv) x.property.2]
    exact coneExtendOne_sphere e x
  refine ⟨T, ⟨linearIsometryEquivOfPositiveCone_nonneg_iff ENNReal.one_ne_top (coneExtendOne e)
    (coneExtendOne e.symm) (fun _ ↦ coneExtendOne_nonneg e) (fun _ ↦ coneExtendOne_nonneg e.symm)
    hFG hGF (coneExtendOne_norm e) (coneExtendOne_smul e) (coneExtendOne_continuousOn e)
    (fun hu hv _ ↦ coneExtendOne_add e hu hv), hT_eq⟩, fun S ⟨_, hS_eq⟩ ↦ ?_⟩
  have hcone : ∀ u : Lp ℝ 1 μ, 0 ≤ u → S u = T u := fun u hu ↦ by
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

/-- Every surjective isometry between the positive unit spheres of complex $L^1$ spaces extends
uniquely to a complex-linear isometric order isomorphism on the whole spaces. -/
theorem existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere_one
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ 1 μ) →
      NormedSpace.positiveUnitSphere (Lp ℂ 1 ν)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! Φ : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 ν,
      NormedSpace.IsComplexLinearIsometricOrderIso Φ ∧
        ∀ x : NormedSpace.positiveUnitSphere (Lp ℂ 1 μ), Φ x.val = (Δ x).val := by
  let e₁ := realPositiveUnitSphereEquiv (μ := μ) (p := 1)
  let e₂ := realPositiveUnitSphereEquiv (μ := ν) (p := 1)
  let Δ₀ : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) →
      NormedSpace.positiveUnitSphere (Lp ℝ 1 ν) :=
    fun u ↦ e₂.symm (Δ (e₁ u))
  obtain ⟨T₀, ⟨hT₀_ord, hT₀_eq⟩, _⟩ :=
    existsUnique_linearIsometryEquiv_of_positiveUnitSphere_one (Δ := Δ₀)
      (e₂.symm.surjective.comp (hsurj.comp e₁.surjective))
      (e₂.symm.isometry.comp (hiso.comp e₁.isometry))
  let Φ : Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 ν := complexifyOrderIso T₀ hT₀_ord
  have hΦ_sphere :
      ∀ x : NormedSpace.positiveUnitSphere (Lp ℂ 1 μ), Φ x.val = (Δ x).val := fun x ↦ by
    let u : NormedSpace.positiveUnitSphere (Lp ℝ 1 μ) := e₁.symm x
    have hxu : x = e₁ u := (e₁.apply_symm_apply x).symm
    have hval : x.val = ofRealLI ℂ 1 μ u.val :=
      (congrArg Subtype.val hxu).trans (realPositiveUnitSphereEquiv_coe u)
    calc Φ x.val = complexifyOrderIso T₀ hT₀_ord (ofRealLI ℂ 1 μ u.val) := by rw [hval]
      _ = ofRealLI ℂ 1 ν (T₀ u.val) := complexifyOrderIso_ofReal T₀ hT₀_ord u.val
      _ = ofRealLI ℂ 1 ν (Δ₀ u).val := by rw [hT₀_eq u]
      _ = (e₂ (Δ₀ u)).val := (realPositiveUnitSphereEquiv_coe (Δ₀ u)).symm
      _ = (Δ x).val := by
          change (e₂ (e₂.symm (Δ (e₁ u)))).val = (Δ x).val
          rw [e₂.apply_symm_apply, ← hxu]
  refine ⟨Φ, ⟨complexifyOrderIso_isOrderIso T₀ hT₀_ord, hΦ_sphere⟩, fun Ψ ⟨_, hΨ_sphere⟩ ↦ ?_⟩
  have hlin := eq_of_eqOn_positiveUnitSphere Ψ.toLinearIsometry.toLinearMap
    Φ.toLinearIsometry.toLinearMap fun w hw ↦ (hΨ_sphere ⟨w, hw⟩).trans (hΦ_sphere ⟨w, hw⟩).symm
  exact LinearIsometryEquiv.ext fun f ↦ LinearMap.congr_fun hlin f

end L1PositiveSphereTingley

end MeasureTheory.Lp
