/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CausalGeometry
public import PaperLib.Geometry.Lorentzian.CausalPushUp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Lorentzian Arc Length and Time-Separation Function

Paper-independent theory of Lorentzian arc length and the Lorentzian time-separation (distance)
function `τ(p, q)` on any time-oriented smooth Lorentzian manifold:

* **Lorentzian arc length**: `Lorentzian.lorentzianLength`, unfolding and congruence lemmas,
  monotonicity and interval additivity, translation/reversal/affine/monotone reparametrization
  invariance, finiteness and equality with the classical interval integral on piecewise smooth
  curves, and strict positivity along piecewise-smooth future-pointing timelike curves.
* **Lorentzian time-separation**: `Lorentzian.timeSeparation`, vanishing off `CausalLt` and on the
  diagonal, monotonicity with respect to causal curves, equivalence with the `[0, 1]`-parametrized
  supremum (`Lorentzian.timeSeparation_eq_iSup_unitInterval`), strict positivity on chronological
  pairs (`Lorentzian.ChronologicalLt.timeSeparation_pos` and the full equivalence
  `Lorentzian.timeSeparation_pos_iff_chronologicalLt`), the reverse triangle inequality,
  time-reversal duality, and antisymmetry in causal spacetimes.
* **Minkowski space witnesses**: exact evaluation of the time-separation on `2`-dimensional
  Minkowski space `(ℝ × ℝ, minkowskiMetric2, minkowskiTimeOrientation2)` on timelike vertical,
  future null, and reversed past pairs.

All results are proved under standard Lean axioms.

## Main declarations

* `Lorentzian.lorentzianLength`, `Lorentzian.lorentzianLength_def`,
  `Lorentzian.lorentzianLength_eq_lintegral_Ioo`,
  `Lorentzian.lorentzianLength_eq_lintegral_curveVelocityWithin`,
  `Lorentzian.lorentzianLength_self`, `Lorentzian.lorentzianLength_congr_Ioo`,
  `Lorentzian.lorentzianLength_congr`, `Lorentzian.lorentzianLength_mono`,
  `Lorentzian.lorentzianLength_add`, `Lorentzian.lorentzianLength_comp_add_const`,
  `Lorentzian.lorentzianLength_reverse`, `Lorentzian.lorentzianLength_comp_affine`,
  `Lorentzian.IsPiecewiseContMDiffOn.lorentzianLength_comp_of_monotoneOn`,
  `Lorentzian.IsPiecewiseContMDiffOn.lorentzianLength_lt_top`,
  `Lorentzian.IsFutureCausalCurveOn.lorentzianLength_lt_top`,
  `Lorentzian.IsPiecewiseContMDiffOn.lorentzianLength_eq_ofReal_intervalIntegral`,
  `Lorentzian.IsFutureCausalCurveOn.lorentzianLength_eq_ofReal_intervalIntegral`,
  `Lorentzian.IsPiecewiseFutureTimelikeOn.lorentzianLength_pos`
* `Lorentzian.timeSeparation`, `Lorentzian.timeSeparation_def`,
  `Lorentzian.timeSeparation_self`, `Lorentzian.timeSeparation_eq_zero_of_not_causalLt`,
  `Lorentzian.timeSeparation_eq_zero_of_not_causalLe`,
  `Lorentzian.lorentzianLength_le_timeSeparation`,
  `Lorentzian.IsCausalSpacetime.lorentzianLength_le_timeSeparation`,
  `Lorentzian.timeSeparation_eq_iSup_unitInterval`,
  `Lorentzian.ChronologicalLt.timeSeparation_pos`,
  `Lorentzian.timeSeparation_pos_iff_chronologicalLt`,
  `Lorentzian.timeSeparation_add_le_of_causalLt_ne`,
  `Lorentzian.IsCausalSpacetime.timeSeparation_add_le_of_causalLt`,
  `Lorentzian.timeSeparation_add_le_of_causalLe_ne`,
  `Lorentzian.IsCausalSpacetime.timeSeparation_add_le`,
  `Lorentzian.timeSeparation_reverse`,
  `Lorentzian.IsCausalSpacetime.timeSeparation_eq_zero_of_pos`
* `Lorentzian.timeSeparation_minkowski2_vertical`,
  `Lorentzian.timeSeparation_minkowski2_null`,
  `Lorentzian.timeSeparation_minkowski2_reverse_zero`
-/

public section

noncomputable section

namespace Lorentzian

open Bundle Filter MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

section LorentzianLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-! ### 1. Lorentzian Arc Length along Curves -/

/-- The **Lorentzian arc length** of a curve `γ : ℝ → X` on `[a, b]` with respect to a smooth
nondegenerate metric `g`, defined as `∫⁻ t in Icc a b, ENNReal.ofReal √(-g (γ t) (γ' t) (γ' t))`.
Where `γ` is not differentiable or `γ' t` is spacelike, the integrand contributes `0`. -/
def lorentzianLength (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b,
    ENNReal.ofReal (Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))

/-- Unfolding lemma for `Lorentzian.lorentzianLength`. -/
theorem lorentzianLength_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) :
    lorentzianLength g γ a b =
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
  unfold lorentzianLength
  rfl

/-- Expressing `Lorentzian.lorentzianLength` as a Lebesgue integral over the open interval
`Ioo a b`. -/
theorem lorentzianLength_eq_lintegral_Ioo (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) :
    lorentzianLength g γ a b =
      ∫⁻ t in Ioo a b,
        ENNReal.ofReal (Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
  rw [lorentzianLength_def, restrict_Ioo_eq_restrict_Icc]

/-- Expressing `Lorentzian.lorentzianLength` in terms of the within-interval velocity
`curveVelocityWithin I γ (Icc a b)`. -/
theorem lorentzianLength_eq_lintegral_curveVelocityWithin
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (γ : ℝ → X) (a b : ℝ) :
    lorentzianLength g γ a b =
      ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt (-g (γ t)
        (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))) := by
  rw [lorentzianLength_def, ← restrict_Ioo_eq_restrict_Icc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

@[simp]
theorem lorentzianLength_self (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a : ℝ) : lorentzianLength g γ a a = 0 := by
  simp [lorentzianLength_def]

theorem lorentzianLength_of_le (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) {a b : ℝ} (hba : b ≤ a) : lorentzianLength g γ a b = 0 := by
  rw [lorentzianLength_eq_lintegral_Ioo, Ioo_eq_empty (not_lt.mpr hba), Measure.restrict_empty,
    lintegral_zero_measure]

private theorem apply_self_heq {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x y : X} (hxy : x = y) {v : TangentSpace I x} {w : TangentSpace I y} (hvw : HEq v w) :
    g x v v = g y w w := by
  subst hxy; rw [eq_of_heq hvw]

theorem lorentzianLength_congr_Ioo {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {γ γ' : ℝ → X} {a b : ℝ} (h : EqOn γ γ' (Ioo a b)) :
    lorentzianLength g γ a b = lorentzianLength g γ' a b := by
  simp only [lorentzianLength_eq_lintegral_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hval : γ t = γ' t := h ht
  have hnhds : γ =ᶠ[𝓝 t] γ' := eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) h
  have hvel : HEq (curveVelocity I γ t) (curveVelocity I γ' t) := by
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ, ← curveVelocityLiftWithin_snd,
      ← curveVelocityLiftWithin_snd,
      (hnhds.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq hval]
    rfl
  rw [apply_self_heq hval hvel]

theorem lorentzianLength_congr {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {γ γ' : ℝ → X} {a b : ℝ} (h : EqOn γ γ' (Icc a b)) :
    lorentzianLength g γ a b = lorentzianLength g γ' a b :=
  lorentzianLength_congr_Ioo (h.mono Ioo_subset_Icc_self)

@[gcongr]
theorem lorentzianLength_mono (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    lorentzianLength g γ a b ≤ lorentzianLength g γ a' b' := by
  simpa only [lorentzianLength_def] using lintegral_mono_set (Icc_subset_Icc ha hb)

theorem lorentzianLength_add (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    lorentzianLength g γ a b + lorentzianLength g γ b c = lorentzianLength g γ a c := by
  symm
  have hdisj : Disjoint (Icc a b) (Ioc b c) :=
    disjoint_iff_forall_ne.mpr fun x hx y hy ↦ (hx.2.trans_lt hy.1).ne
  rw [lorentzianLength_def, ← Icc_union_Ioc_eq_Icc hab hbc,
    lintegral_union measurableSet_Ioc hdisj, restrict_Ioc_eq_restrict_Icc]
  rfl

omit [IsManifold I ∞ X] in
private theorem curveVelocity_comp_affine_ne_zero (γ : ℝ → X) {c d t : ℝ} (hc : c ≠ 0) :
    curveVelocity I (fun s ↦ γ (c * s + d)) t = c • curveVelocity I γ (c * t + d) := by
  let φ : ℝ → ℝ := fun s ↦ c * s + d
  have hφ : ∀ s, HasDerivAt φ c s := fun s ↦ by
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    simpa only [mul_one] using (hid.const_mul c).add_const d
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)
  · exact curveVelocity_comp (hφ t) hmd
  · have hmd_comp : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (γ ∘ φ) t := by
      intro hcomp
      let ψ : ℝ → ℝ := fun u ↦ c⁻¹ * (u - d)
      have hψ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ (φ t) :=
        ((contDiff_const (n := 1)).mul
          (contDiff_id.sub contDiff_const)).contMDiff.mdifferentiable one_ne_zero (φ t)
      have heq : γ =ᶠ[𝓝 (φ t)] (γ ∘ φ) ∘ ψ := Filter.Eventually.of_forall fun u ↦ by
        simp only [Function.comp_apply, φ, ψ]
        rw [mul_inv_cancel_left₀ hc, sub_add_cancel]
      have ht_eq : ψ (φ t) = t := by
        simp only [φ, ψ]
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc]
      have hcomp' : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ ∘ φ) (ψ (φ t)) := by
        rw [ht_eq]
        exact hcomp
      exact hmd ((hcomp'.comp (φ t) hψ).congr_of_eventuallyEq heq)
    have hv1 : curveVelocity I (γ ∘ φ) t = 0 := by
      rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd_comp]
      exact zero_apply _
    have hv2 : curveVelocity I γ (φ t) = 0 := by
      rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd]
      exact zero_apply _
    change curveVelocity I (γ ∘ φ) t = c • curveVelocity I γ (φ t)
    rw [hv1, hv2, smul_zero]

private theorem lorentzianLength_comp_affine_ne_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b c d : ℝ) (hc : c ≠ 0) :
    lorentzianLength g (fun t ↦ γ (c * t + d)) a b =
      ∫⁻ s in (fun t : ℝ ↦ c * t + d) '' Icc a b,
        ENNReal.ofReal (Real.sqrt (-g (γ s) (curveVelocity I γ s) (curveVelocity I γ s))) := by
  let φ : ℝ → ℝ := fun t ↦ c * t + d
  have hφ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt φ c (Icc a b) t := fun t _ ↦ by
    have hid : HasDerivWithinAt (fun x : ℝ ↦ x) 1 (Icc a b) t :=
      (hasDerivAt_id t).hasDerivWithinAt
    simpa only [mul_one] using (hid.const_mul c).add_const d
  have hφ_inj : InjOn φ (Icc a b) := fun x _ y _ hxy ↦
    mul_left_cancel₀ hc (add_right_cancel hxy)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hφ_deriv hφ_inj,
    lorentzianLength_def]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [curveVelocity_comp_affine_ne_zero γ hc]
  have hsq : -g (γ (c * t + d)) (c • curveVelocity I γ (c * t + d))
        (c • curveVelocity I γ (c * t + d)) =
      c ^ 2 * (-g (γ (c * t + d)) (curveVelocity I γ (c * t + d))
        (curveVelocity I γ (c * t + d))) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg c)]

theorem lorentzianLength_comp_add_const (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b c : ℝ) :
    lorentzianLength g (fun t ↦ γ (t + c)) (a - c) (b - c) = lorentzianLength g γ a b := by
  have him : (fun t : ℝ ↦ 1 * t + c) '' Icc (a - c) (b - c) = Icc a b := by
    ext s; simp only [one_mul, mem_image, mem_Icc]
    exact ⟨by rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨s - c, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have h := lorentzianLength_comp_affine_ne_zero g γ (a - c) (b - c) 1 c one_ne_zero
  rw [him] at h
  simpa only [one_mul, lorentzianLength_def] using h

theorem lorentzianLength_reverse (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) :
    lorentzianLength g (fun t ↦ γ (a + b - t)) a b = lorentzianLength g γ a b := by
  have him : (fun t : ℝ ↦ -1 * t + (a + b)) '' Icc a b = Icc a b := by
    ext s; simp only [neg_one_mul, mem_image, mem_Icc]
    exact ⟨by rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨a + b - s, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have h := lorentzianLength_comp_affine_ne_zero g γ a b (-1) (a + b) (by norm_num)
  have hfun : (fun t : ℝ ↦ γ (-1 * t + (a + b))) = (fun t ↦ γ (a + b - t)) := by
    ext t; congr 1; ring
  rw [hfun, him] at h
  exact h

theorem lorentzianLength_comp_affine (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (γ : ℝ → X) (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    lorentzianLength g (fun t ↦ γ (c * t + d)) a b =
      lorentzianLength g γ (c * a + d) (c * b + d) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [zero_mul, zero_add, lorentzianLength_self, lorentzianLength_def,
      curveVelocity_const, map_zero, neg_zero, Real.sqrt_zero,
      ENNReal.ofReal_zero, lintegral_zero]
  · have him : (fun t : ℝ ↦ c * t + d) '' Icc a b = Icc (c * a + d) (c * b + d) := by
      ext s; simp only [mem_image, mem_Icc]
      refine ⟨?_, fun ⟨hs1, hs2⟩ ↦ ?_⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · refine ⟨(s - d) / c, ⟨?_, ?_⟩, ?_⟩
        · exact (le_div_iff₀ hc_pos).mpr (by linarith)
        · exact (div_le_iff₀ hc_pos).mpr (by linarith)
        · field_simp [hc_pos.ne']; ring
    rw [lorentzianLength_comp_affine_ne_zero g γ a b c d hc_pos.ne', him, lorentzianLength_def]

/-- Reparametrizing a piecewise-`C¹` curve by a monotone differentiable function preserves its
Lorentzian arc length. -/
theorem IsPiecewiseContMDiffOn.lorentzianLength_comp_of_monotoneOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {γ : ℝ → X} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) (h'f : DifferentiableOn ℝ f (Icc a b))
    (hγ : IsPiecewiseContMDiffOn I 1 γ (f a) (f b)) :
    lorentzianLength g (γ ∘ f) a b = lorentzianLength g γ (f a) (f b) := by
  classical
  refine hγ.induction_on (P := fun u v ↦ ∀ c d : ℝ, c ≤ d → MonotoneOn f (Icc c d) →
      DifferentiableOn ℝ f (Icc c d) → f c = u → f d = v →
      lorentzianLength g (γ ∘ f) c d = lorentzianLength g γ u v) ?_ ?_
    a b hab hf h'f rfl rfl
  · intro u v huv hsm c d hcd hf_cd h'f_cd hfc hfd
    have hcd_lt : c < d := lt_of_le_of_ne hcd fun h ↦ huv.ne (by rw [← hfc, ← hfd, h])
    have him : f '' Icc c d = Icc u v := by
      rw [← hfc, ← hfd]
      exact h'f_cd.continuousOn.image_Icc_of_monotoneOn hcd hf_cd
    have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
      (fun t ht ↦ (h'f_cd t ht).hasDerivWithinAt) hf_cd
      (fun s ↦ ENNReal.ofReal (Real.sqrt (-g (γ s) (curveVelocity I γ s) (curveVelocity I γ s))))
    rw [him] at hcov
    rw [lorentzianLength_eq_lintegral_Ioo, lorentzianLength_def, hcov,
      ← restrict_Ioo_eq_restrict_Icc]
    let S₀ : Set ℝ := {t ∈ Ioo c d | f t = u}
    let S₁ : Set ℝ := {t ∈ Ioo c d | f t = v}
    let s₀ : ℝ := if S₀.Nonempty then sSup S₀ else c
    let s₁ : ℝ := if S₁.Nonempty then sInf S₁ else d
    have hs₀_null : volume ({s₀, s₁} : Set ℝ) = 0 :=
      (Set.toFinite ({s₀, s₁} : Set ℝ)).measure_zero volume
    have hcongr_set : (Ioo c d : Set ℝ) =ᵐ[volume] (Ioo c d \ {s₀, s₁} : Set ℝ) := by
      symm
      exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hs₀_null)
    rw [Measure.restrict_congr_set hcongr_set]
    refine setLIntegral_congr_fun (measurableSet_Ioo.diff (measurableSet_singleton _ |>.insert _))
      fun t ⟨ht_oo, ht_ne⟩ ↦ ?_
    have ht_cc : t ∈ Icc c d := Ioo_subset_Icc_self ht_oo
    have hft_u : u ≤ f t := hfc ▸ hf_cd (left_mem_Icc.mpr hcd) ht_cc ht_oo.1.le
    have hft_v : f t ≤ v := hfd ▸ hf_cd ht_cc (right_mem_Icc.mpr hcd) ht_oo.2.le
    have hderiv_eq : derivWithin f (Icc c d) t = deriv f t :=
      derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)
    rw [hderiv_eq]
    rcases hft_u.eq_or_lt with hfu | hfu_lt
    · have htS₀ : t ∈ S₀ := ⟨ht_oo, hfu.symm⟩
      have hne0 : S₀.Nonempty := ⟨t, htS₀⟩
      have hs₀_eq : s₀ = sSup S₀ := by simp [s₀, hne0]
      have hbdd : BddAbove S₀ := ⟨d, fun _ h ↦ h.1.2.le⟩
      have hle_s₀ : t ≤ s₀ := hs₀_eq ▸ le_csSup hbdd htS₀
      have hne_s₀ : t ≠ s₀ := fun h ↦ ht_ne (Or.inl h)
      have hlt_s₀ : t < s₀ := lt_of_le_of_ne hle_s₀ hne_s₀
      obtain ⟨t', ht'S₀, htt'⟩ := exists_lt_of_lt_csSup hne0 (hs₀_eq ▸ hlt_s₀)
      have hflat : ∀ r ∈ Ioo c t', f r = u := fun r hr ↦ by
        have hr_cc : r ∈ Icc c d := ⟨hr.1.le, hr.2.le.trans ht'S₀.1.2.le⟩
        have h1 : u ≤ f r := hfc ▸ hf_cd (left_mem_Icc.mpr hcd) hr_cc hr.1.le
        have h2 : f r ≤ u := ht'S₀.2 ▸ hf_cd hr_cc (Ioo_subset_Icc_self ht'S₀.1) hr.2.le
        exact le_antisymm h2 h1
      have hnhds : Ioo c t' ∈ 𝓝 t := Ioo_mem_nhds ht_oo.1 htt'
      have hconst_f : f =ᶠ[𝓝 t] fun _ ↦ u := eventuallyEq_of_mem hnhds hflat
      have hconst_gf : (γ ∘ f) =ᶠ[𝓝 t] fun _ ↦ (γ ∘ f) t := by
        change (γ ∘ f) =ᶠ[𝓝 t] fun _ ↦ γ (f t)
        rw [← hfu]
        exact hconst_f.fun_comp γ
      have hvel0 : curveVelocity I (γ ∘ f) t = 0 := by
        rw [hconst_gf.curveVelocity_eq, curveVelocity_const]
      rw [hvel0, hconst_f.deriv_eq, deriv_const]
      simp only [map_zero, neg_zero, Real.sqrt_zero, ENNReal.ofReal_zero, zero_mul]
    · rcases hft_v.eq_or_lt with hfv | hfv_lt
      · have htS₁ : t ∈ S₁ := ⟨ht_oo, hfv⟩
        have hne1 : S₁.Nonempty := ⟨t, htS₁⟩
        have hs₁_eq : s₁ = sInf S₁ := by simp [s₁, hne1]
        have hbdd : BddBelow S₁ := ⟨c, fun _ h ↦ h.1.1.le⟩
        have hs₁_le : s₁ ≤ t := hs₁_eq ▸ csInf_le hbdd htS₁
        have hne_s₁ : t ≠ s₁ := fun h ↦ ht_ne (Or.inr (mem_singleton_iff.mpr h))
        have hs₁_lt : s₁ < t := lt_of_le_of_ne hs₁_le hne_s₁.symm
        obtain ⟨t', ht'S₁, ht't⟩ := exists_lt_of_csInf_lt hne1 (hs₁_eq ▸ hs₁_lt)
        have hflat : ∀ r ∈ Ioo t' d, f r = v := fun r hr ↦ by
          have hr_cc : r ∈ Icc c d := ⟨ht'S₁.1.1.le.trans hr.1.le, hr.2.le⟩
          have h1 : v ≤ f r := ht'S₁.2 ▸ hf_cd (Ioo_subset_Icc_self ht'S₁.1) hr_cc hr.1.le
          have h2 : f r ≤ v := hfd ▸ hf_cd hr_cc (right_mem_Icc.mpr hcd) hr.2.le
          exact le_antisymm h2 h1
        have hnhds : Ioo t' d ∈ 𝓝 t := Ioo_mem_nhds ht't ht_oo.2
        have hconst_f : f =ᶠ[𝓝 t] fun _ ↦ v := eventuallyEq_of_mem hnhds hflat
        have hconst_gf : (γ ∘ f) =ᶠ[𝓝 t] fun _ ↦ (γ ∘ f) t := by
          change (γ ∘ f) =ᶠ[𝓝 t] fun _ ↦ γ (f t)
          rw [hfv]
          exact hconst_f.fun_comp γ
        have hvel0 : curveVelocity I (γ ∘ f) t = 0 := by
          rw [hconst_gf.curveVelocity_eq, curveVelocity_const]
        rw [hvel0, hconst_f.deriv_eq, deriv_const]
        simp only [map_zero, neg_zero, Real.sqrt_zero, ENNReal.ofReal_zero, zero_mul]
      · have hf_diffAt : DifferentiableAt ℝ f t :=
          (h'f_cd t ht_cc).differentiableAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
        have hγ_mdiffAt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (f t) :=
          (hsm.mdifferentiableOn one_ne_zero (f t) ⟨hfu_lt.le, hfv_lt.le⟩).mdifferentiableAt
            (Icc_mem_nhds hfu_lt hfv_lt)
        have hderiv_nn : 0 ≤ deriv f t := by
          rw [← hderiv_eq]
          exact hf_cd.derivWithin_nonneg
        change ENNReal.ofReal (Real.sqrt (-g (γ (f t)) (curveVelocity I (γ ∘ f) t)
            (curveVelocity I (γ ∘ f) t))) =
          ENNReal.ofReal (deriv f t) * ENNReal.ofReal (Real.sqrt (-g (γ (f t))
            (curveVelocity I γ (f t)) (curveVelocity I γ (f t))))
        rw [curveVelocity_comp hf_diffAt.hasDerivAt hγ_mdiffAt]
        have hsq : -g (γ (f t)) (deriv f t • curveVelocity I γ (f t))
              (deriv f t • curveVelocity I γ (f t)) =
            (deriv f t) ^ 2 * (-g (γ (f t)) (curveVelocity I γ (f t))
              (curveVelocity I γ (f t))) := by
          simp only [map_smul, smul_apply, smul_eq_mul]
          ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hderiv_nn, ENNReal.ofReal_mul hderiv_nn]
  · intro u v w huv hvw ih₁ ih₂ c d hcd hf_cd h'f_cd hfc hfd
    have hv_mem : v ∈ Icc (f c) (f d) := by rw [hfc, hfd]; exact ⟨huv.le, hvw.le⟩
    obtain ⟨m, hm, hfm⟩ := intermediate_value_Icc hcd h'f_cd.continuousOn hv_mem
    have h1 := ih₁ c m hm.1 (hf_cd.mono (Icc_subset_Icc le_rfl hm.2))
      (h'f_cd.mono (Icc_subset_Icc le_rfl hm.2)) hfc hfm
    have h2 := ih₂ m d hm.2 (hf_cd.mono (Icc_subset_Icc hm.1 le_rfl))
      (h'f_cd.mono (Icc_subset_Icc hm.1 le_rfl)) hfm hfd
    rw [← lorentzianLength_add g (γ ∘ f) hm.1 hm.2, h1, h2,
      lorentzianLength_add g γ huv.le hvw.le]

/-! #### Classical interval integral, finiteness, and timelike positivity -/

private theorem continuousOn_metric_curveVelocityWithin
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {γ : ℝ → X} {u v : ℝ} (huv : u < v)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v)) :
    ContinuousOn
      (fun t ↦ g (γ t) (curveVelocityWithin I γ (Icc u v) t)
        (curveVelocityWithin I γ (Icc u v) t))
      (Icc u v) := by
  have hg_smooth :=
    (g.contMDiff.of_le (m := 0) (by simp)).comp_contMDiffOn (hγ.of_le (by simp))
  have hlift : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc u v) t)) (Icc u v) :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp)
      (uniqueDiffOn_Icc huv).uniqueMDiffOn).congr fun t _ ↦
        (curveVelocityLiftWithin_apply (I := I) γ (Icc u v) t).symm
  have happly : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 0
      (fun t ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) (γ t)
        (g (γ t) (curveVelocityWithin I γ (Icc u v) t)
          (curveVelocityWithin I γ (Icc u v) t))) (Icc u v) :=
    hg_smooth.clm_bundle_apply₂ hlift hlift
  intro t ht
  exact ((contMDiffWithinAt_totalSpace_iff.mp (happly t ht)).2).continuousWithinAt

theorem IsPiecewiseContMDiffOn.intervalIntegrable_lorentzianSpeed
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {γ : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseContMDiffOn I 1 γ a b) :
    IntervalIntegrable
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
      volume a b := by
  refine h.induction_on
    (P := fun u v ↦ IntervalIntegrable
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) volume u v)
    ?_ (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  intro u v huv hsm
  have hcont : ContinuousOn
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocityWithin I γ (Icc u v) t)
        (curveVelocityWithin I γ (Icc u v) t)))
      (Icc u v) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_metric_curveVelocityWithin g huv hsm).neg
  have hint_within : IntervalIntegrable
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocityWithin I γ (Icc u v) t)
        (curveVelocityWithin I γ (Icc u v) t)))
      volume u v :=
    hcont.intervalIntegrable_of_Icc huv.le
  refine hint_within.congr_ae ?_
  rw [uIoc_of_le huv.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Along any piecewise-`C¹` curve on `[a, b]`, the Lorentzian arc length equals `ENNReal.ofReal`
of the classical interval integral of `√(-g (γ t) (γ' t) (γ' t))`. -/
theorem IsPiecewiseContMDiffOn.lorentzianLength_eq_ofReal_intervalIntegral
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {γ : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseContMDiffOn I 1 γ a b) :
    lorentzianLength g γ a b =
      ENNReal.ofReal
        (∫ t in a..b, Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
  have hint : IntegrableOn
      (fun t ↦ Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
      (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h.lt.le).mp
      (IsPiecewiseContMDiffOn.intervalIntegrable_lorentzianSpeed g h)
  rw [intervalIntegral.integral_of_le h.lt.le,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
    lorentzianLength_def, restrict_Ioc_eq_restrict_Icc]

/-- Along any future-pointing causal curve on `[a, b]`, the Lorentzian arc length equals
`ENNReal.ofReal` of the classical interval integral of `√(-g (γ t) (γ' t) (γ' t))`. -/
theorem IsFutureCausalCurveOn.lorentzianLength_eq_ofReal_intervalIntegral
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsFutureCausalCurveOn τ γ a b) :
    lorentzianLength g γ a b =
      ENNReal.ofReal
        (∫ t in a..b, Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) :=
  IsPiecewiseContMDiffOn.lorentzianLength_eq_ofReal_intervalIntegral g
    (h.isPiecewiseContMDiffOn.of_le (by simp))

/-- Every piecewise-`C¹` curve on a compact interval has finite Lorentzian arc length. -/
theorem IsPiecewiseContMDiffOn.lorentzianLength_lt_top
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) {γ : ℝ → X} {a b : ℝ}
    (h : IsPiecewiseContMDiffOn I 1 γ a b) :
    lorentzianLength g γ a b < ⊤ := by
  rw [IsPiecewiseContMDiffOn.lorentzianLength_eq_ofReal_intervalIntegral g h]
  exact ENNReal.ofReal_lt_top

/-- Every piecewise-smooth future-pointing causal curve has finite Lorentzian arc length. -/
theorem IsFutureCausalCurveOn.lorentzianLength_lt_top
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsFutureCausalCurveOn τ γ a b) :
    lorentzianLength g γ a b < ⊤ :=
  IsPiecewiseContMDiffOn.lorentzianLength_lt_top g (h.isPiecewiseContMDiffOn.of_le (by simp))

/-- Every piecewise-smooth future-pointing timelike curve on `[a, b]` has strictly positive
Lorentzian arc length. -/
theorem IsPiecewiseFutureTimelikeOn.lorentzianLength_pos
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsPiecewiseFutureTimelikeOn τ γ a b) :
    0 < lorentzianLength g γ a b := by
  refine h.induction_on (P := fun u v ↦ 0 < lorentzianLength g γ u v) ?_
    (fun u v w huv hvw h₁ _ ↦ by
      rw [← lorentzianLength_add g γ huv.le hvw.le]
      exact lt_of_lt_of_le h₁ le_self_add)
  intro u v huv hsm hvel
  have hsm1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) := hsm.of_le (by simp)
  have hpiece : IsPiecewiseContMDiffOn I 1 γ u v := .of_contMDiffOn huv hsm1
  rw [IsPiecewiseContMDiffOn.lorentzianLength_eq_ofReal_intervalIntegral g hpiece,
    ENNReal.ofReal_pos]
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (-g (γ t) (curveVelocityWithin I γ (Icc u v) t)
    (curveVelocityWithin I γ (Icc u v) t))
  have hf_cont : ContinuousOn f (Icc u v) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_metric_curveVelocityWithin g huv hsm1).neg
  have hf_pos : 0 < ∫ t in u..v, f t := by
    refine intervalIntegral.integral_pos huv hf_cont (fun t _ ↦ Real.sqrt_nonneg _)
      ⟨u, left_mem_Icc.mpr huv.le, ?_⟩
    exact Real.sqrt_pos.mpr (neg_pos.mpr ((isFutureTimelikeVector_iff τ _ _).mp
      (hvel u (left_mem_Icc.mpr huv.le))).1)
  have heq : ∫ t in u..v, f t =
      ∫ t in u..v, Real.sqrt (-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le huv.le, ← ae_restrict_iff' measurableSet_Ioc,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [f]
    rw [curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  rwa [← heq]

end LorentzianLength

/-! ### 2. Lorentzian Time-Separation Function -/

section TimeSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- The **Lorentzian time-separation** (Lorentzian distance) `τ(p, q)` from `p` to `q`: the
supremum of Lorentzian arc lengths over all piecewise-smooth future-pointing causal curves
connecting `p` to `q` when `CausalLt τ p q` holds, and `0` otherwise. -/
def timeSeparation (τ : TimeOrientation g) (p q : X) : ℝ≥0∞ :=
  let := Classical.propDecidable
  if CausalLt τ p q then
    ⨆ (γ : ℝ → X) (a : ℝ) (b : ℝ) (_ : IsFutureCausalCurveOn τ γ a b ∧ γ a = p ∧ γ b = q),
      lorentzianLength g γ a b
  else 0

/-- Unfolding lemma for `Lorentzian.timeSeparation`. -/
theorem timeSeparation_def (τ : TimeOrientation g) (p q : X) :
    timeSeparation τ p q =
      let := Classical.propDecidable
      if CausalLt τ p q then
        ⨆ (γ : ℝ → X) (a : ℝ) (b : ℝ) (_ : IsFutureCausalCurveOn τ γ a b ∧ γ a = p ∧ γ b = q),
          lorentzianLength g γ a b
      else 0 := by
  unfold timeSeparation
  rfl

@[simp]
theorem timeSeparation_self (τ : TimeOrientation g) (p : X) :
    timeSeparation τ p p = 0 := by
  classical
  rw [timeSeparation_def, ite_eq_right_iff.mpr fun h ↦ (not_causalLt_self τ p h).elim]

theorem timeSeparation_eq_zero_of_not_causalLt {τ : TimeOrientation g} {p q : X}
    (h : ¬ CausalLt τ p q) : timeSeparation τ p q = 0 := by
  classical
  rw [timeSeparation_def, ite_eq_right_iff.mpr fun hlt ↦ (h hlt).elim]

theorem timeSeparation_eq_zero_of_not_causalLe {τ : TimeOrientation g} {p q : X}
    (h : ¬ CausalLe τ p q) : timeSeparation τ p q = 0 :=
  timeSeparation_eq_zero_of_not_causalLt fun hlt ↦ h hlt.causalLe

theorem lorentzianLength_le_timeSeparation {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    {p q : X} (hγ : IsFutureCausalCurveOn τ γ a b) (ha : γ a = p) (hb : γ b = q)
    (hpq : p ≠ q) :
    lorentzianLength g γ a b ≤ timeSeparation τ p q := by
  classical
  have hlt : CausalLt τ p q := (causalLt_iff τ p q).mpr ⟨hpq, γ, a, b, hγ, ha, hb⟩
  rw [timeSeparation_def, ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim]
  exact le_iSup_of_le γ (le_iSup_of_le a (le_iSup_of_le b
    (le_iSup_of_le ⟨hγ, ha, hb⟩ le_rfl)))

theorem IsCausalSpacetime.lorentzianLength_le_timeSeparation {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {γ : ℝ → X} {a b : ℝ} {p q : X}
    (hγ : IsFutureCausalCurveOn τ γ a b) (ha : γ a = p) (hb : γ b = q) :
    lorentzianLength g γ a b ≤ timeSeparation τ p q := by
  have hpq : p ≠ q := by
    rw [← ha, ← hb]
    exact (isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hc γ a b hγ
  exact Lorentzian.lorentzianLength_le_timeSeparation hγ ha hb hpq

private theorem isFutureCausalCurveOn_affine_unitInterval {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (hγ : IsFutureCausalCurveOn τ γ a b) :
    IsFutureCausalCurveOn τ (fun t ↦ γ ((b - a) * t + a)) 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hγ.lt
  have hraw : IsFutureCausalCurveOn τ (fun t ↦ γ ((b - a) * t + a))
      ((a - a) / (b - a)) ((b - a) / (b - a)) := by
    refine hγ.induction_on
      (P := fun u v ↦ IsFutureCausalCurveOn τ (fun t ↦ γ ((b - a) * t + a))
        ((u - a) / (b - a)) ((v - a) / (b - a))) ?_
      (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    intro u v huv hsm hvel
    have huv' : (u - a) / (b - a) < (v - a) / (b - a) :=
      div_lt_div_of_pos_right (sub_lt_sub_right huv a) hba
    have hmaps : MapsTo (fun t : ℝ ↦ (b - a) * t + a)
        (Icc ((u - a) / (b - a)) ((v - a) / (b - a))) (Icc u v) := fun t ht ↦ by
      have ht1 : u - a ≤ (b - a) * t := by
        have h1 := (div_le_iff₀ hba).mp ht.1
        linarith
      have ht2 : (b - a) * t ≤ v - a := by
        have h2 := (le_div_iff₀ hba).mp ht.2
        linarith
      exact ⟨by linarith, by linarith⟩
    refine .of_contMDiffOn huv'
      (hsm.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffOn
        hmaps)
      fun t ht ↦ ?_
    have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1
        (Icc ((u - a) / (b - a)) ((v - a) / (b - a))) t :=
      (hasDerivAt_id t).hasDerivWithinAt
    have hderiv : HasDerivWithinAt (fun s : ℝ ↦ (b - a) * s + a) (b - a)
        (Icc ((u - a) / (b - a)) ((v - a) / (b - a))) t := by
      simpa only [mul_one] using (hid.const_mul (b - a)).add_const a
    have hvc := curveVelocityWithin_comp (I := I) (γ := γ) (φ := fun s : ℝ ↦ (b - a) * s + a)
      (s := Icc u v) (u := Icc ((u - a) / (b - a)) ((v - a) / (b - a))) (t := t) (c := b - a)
      hderiv hmaps (hsm.mdifferentiableOn (by simp) _ (hmaps ht))
      (uniqueDiffOn_Icc huv' t ht)
    change IsFutureCausalVector τ (γ ((b - a) * t + a))
      (curveVelocityWithin I (γ ∘ fun s : ℝ ↦ (b - a) * s + a)
        (Icc ((u - a) / (b - a)) ((v - a) / (b - a))) t)
    rw [hvc]
    exact (hvel ((b - a) * t + a) (hmaps ht)).smul hba
  have h0 : (a - a) / (b - a) = 0 := by simp
  have h1 : (b - a) / (b - a) = 1 := div_self hba.ne'
  rwa [h0, h1] at hraw

/-- The time-separation `timeSeparation τ p q` equals the supremum of Lorentzian lengths over
piecewise-smooth future-pointing causal curves parametrized on `[0, 1]`. -/
theorem timeSeparation_eq_iSup_unitInterval (τ : TimeOrientation g) (p q : X) :
    timeSeparation τ p q =
      let := Classical.propDecidable
      if p = q then 0
      else ⨆ (γ : ℝ → X) (_ : IsFutureCausalCurveOn τ γ 0 1 ∧ γ 0 = p ∧ γ 1 = q),
        lorentzianLength g γ 0 1 := by
  classical
  by_cases hpq : p = q
  · subst hpq
    rw [timeSeparation_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  rw [ite_eq_right_iff.mpr fun h ↦ (hpq h).elim, timeSeparation_def]
  by_cases hlt : CausalLt τ p q
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦
        iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
      let γ' : ℝ → X := fun t ↦ γ ((b - a) * t + a)
      have hγ' : IsFutureCausalCurveOn τ γ' 0 1 := isFutureCausalCurveOn_affine_unitInterval hγ
      have ha' : γ' 0 = p := by simp [γ', ha]
      have hb' : γ' 1 = q := by simp [γ', hb]
      have hlen : lorentzianLength g γ a b = lorentzianLength g γ' 0 1 := by
        have haff := lorentzianLength_comp_affine g γ 0 1 (sub_pos.mpr hγ.lt).le a
        simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at haff
        exact haff.symm
      rw [hlen]
      exact le_iSup_of_le γ' (le_iSup_of_le ⟨hγ', ha', hb'⟩ le_rfl)
    · refine iSup_le fun γ ↦ iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
      exact le_iSup_of_le γ (le_iSup_of_le 0 (le_iSup_of_le 1
        (le_iSup_of_le ⟨hγ, ha, hb⟩ le_rfl)))
  · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
    symm
    rw [ENNReal.iSup_eq_zero]
    intro γ
    rw [ENNReal.iSup_eq_zero]
    rintro ⟨hγ, ha, hb⟩
    exact (hlt ((causalLt_iff τ p q).mpr ⟨hpq, γ, 0, 1, hγ, ha, hb⟩)).elim

theorem IsCausalSpacetime.timeSeparation_eq_iSup_unitInterval {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) (p q : X) :
    timeSeparation τ p q =
      ⨆ (γ : ℝ → X) (_ : IsFutureCausalCurveOn τ γ 0 1 ∧ γ 0 = p ∧ γ 1 = q),
        lorentzianLength g γ 0 1 := by
  classical
  rw [Lorentzian.timeSeparation_eq_iSup_unitInterval]
  split_ifs with hpq
  · subst hpq
    symm
    rw [ENNReal.iSup_eq_zero]
    intro γ
    rw [ENNReal.iSup_eq_zero]
    rintro ⟨hγ, ha, hb⟩
    exact ((isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hc γ 0 1 hγ
      (ha.trans hb.symm)).elim
  · rfl

/-- If `p ≪ q` (`ChronologicalLt τ p q`), then `0 < timeSeparation τ p q`. -/
theorem ChronologicalLt.timeSeparation_pos {τ : TimeOrientation g} {p q : X}
    (h : ChronologicalLt τ p q) : 0 < timeSeparation τ p q := by
  obtain ⟨hpq, γ, a, b, hγ, ha, hb⟩ := (chronologicalLt_iff τ p q).mp h
  exact lt_of_lt_of_le hγ.lorentzianLength_pos
    (lorentzianLength_le_timeSeparation hγ.isFutureCausalCurveOn ha hb hpq)

private theorem exists_chronoLt_of_isFutureCausalCurveOn_length_pos
    [FiniteDimensional ℝ E] [I.Boundaryless] {n : ℕ} (hg : IsLorentzianMetric n g)
    {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn τ γ a b) (hlen : 0 < lorentzianLength g γ a b) :
    ChronoLt τ (γ a) (γ b) := by
  have hex : ∃ u v t₀, a ≤ u ∧ u < v ∧ v ≤ b ∧ t₀ ∈ Icc u v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v) ∧
      (∀ t ∈ Icc u v, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc u v) t)) ∧
      IsFutureTimelikeVector τ (γ t₀) (curveVelocityWithin I γ (Icc u v) t₀) := by
    by_contra hnone
    push Not at hnone
    have hzero : lorentzianLength g γ a b = 0 := by
      refine hγ.induction_on (P := fun u v ↦ (a ≤ u ∧ v ≤ b) → lorentzianLength g γ u v = 0)
        ?_ ?_ ⟨le_rfl, le_rfl⟩
      · intro u v huv hsm hvel ⟨hau, hvb⟩
        have hnull : ∀ t ∈ Ioo u v,
            g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 0 := fun t ht ↦ by
          have ht_cc : t ∈ Icc u v := Ioo_subset_Icc_self ht
          have hfc := (isFutureCausalVector_iff τ _ _).mp (hvel t ht_cc)
          have hnot_tl := hnone u v t hau huv hvb ht_cc hsm hvel
          rw [isFutureTimelikeVector_iff] at hnot_tl
          have hle : g (γ t) (curveVelocityWithin I γ (Icc u v) t)
              (curveVelocityWithin I γ (Icc u v) t) ≤ 0 := hfc.1
          have hge : 0 ≤ g (γ t) (curveVelocityWithin I γ (Icc u v) t)
              (curveVelocityWithin I γ (Icc u v) t) := by
            by_contra hlt
            push Not at hlt
            exact hnot_tl ⟨hlt, hfc.2⟩
          rw [curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hle hge
          exact le_antisymm hle hge
        rw [lorentzianLength_eq_lintegral_Ioo]
        refine setLIntegral_eq_zero measurableSet_Ioo fun t ht ↦ ?_
        simp [hnull t ht]
      · intro u v w huv hvw ih₁ ih₂ ⟨hau, hwb⟩
        rw [← lorentzianLength_add g γ huv.le hvw.le,
          ih₁ ⟨hau, hvw.le.trans hwb⟩, ih₂ ⟨hau.trans huv.le, hwb⟩, zero_add]
    exact hlen.ne' hzero
  obtain ⟨u, v, t₀, hau, huv, hvb, ht₀, hsm, _, htl⟩ := hex
  have htl' := (isFutureTimelikeVector_iff τ _ _).mp htl
  have hsm1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) := hsm.of_le (by simp)
  have hcont : ContinuousOn
      (fun t ↦ g (γ t) (curveVelocityWithin I γ (Icc u v) t)
        (curveVelocityWithin I γ (Icc u v) t))
      (Icc u v) :=
    continuousOn_metric_curveVelocityWithin g huv hsm1
  have hcont_t : ContinuousOn
      (fun t ↦ g (γ t) (τ (γ t)) (curveVelocityWithin I γ (Icc u v) t))
      (Icc u v) := by
    have hτ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0 (fun t ↦ TotalSpace.mk' E (γ t) (τ (γ t)))
        (Icc u v) :=
      (τ.contMDiff.of_le (by simp)).comp_contMDiffOn (hsm1.of_le (by simp))
    have hg_sm :=
      (g.contMDiff.of_le (m := 0) (by simp)).comp_contMDiffOn (hsm1.of_le (by simp))
    have hlift : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc u v) t)) (Icc u v) :=
      (hsm1.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp)
        (uniqueDiffOn_Icc huv).uniqueMDiffOn).congr fun t _ ↦
          (curveVelocityLiftWithin_apply (I := I) γ (Icc u v) t).symm
    have happly : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 0
        (fun t ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) (γ t)
          (g (γ t) (τ (γ t)) (curveVelocityWithin I γ (Icc u v) t))) (Icc u v) :=
      hg_sm.clm_bundle_apply₂ hτ_sm hlift
    intro t ht
    exact ((contMDiffWithinAt_totalSpace_iff.mp (happly t ht)).2).continuousWithinAt
  have hpre_open : (fun t ↦ g (γ t) (curveVelocityWithin I γ (Icc u v) t)
      (curveVelocityWithin I γ (Icc u v) t)) ⁻¹' Iio 0 ∈ 𝓝[Icc u v] t₀ :=
    (hcont t₀ ht₀).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds htl'.1)
  have hpre_t : (fun t ↦ g (γ t) (τ (γ t)) (curveVelocityWithin I γ (Icc u v) t)) ⁻¹' Iio 0 ∈
      𝓝[Icc u v] t₀ :=
    (hcont_t t₀ ht₀).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds htl'.2)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hpre_open hpre_t)
  obtain ⟨s₁, s₂, hs₁_u, hs₁_lt, hs₂_v, hsub_s⟩ :
      ∃ s₁ s₂ : ℝ, u ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ v ∧ Icc s₁ s₂ ⊆ Metric.ball t₀ δ ∩ Icc u v := by
    rcases ht₀.1.eq_or_lt with rfl | hu_lt
    · refine ⟨u, min v (u + δ / 2), le_rfl, lt_min huv (by linarith), min_le_left _ _,
        fun r hr ↦ ⟨?_, hr.1, hr.2.trans (min_le_left _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      have h1 : r ≤ u + δ / 2 := hr.2.trans (min_le_right _ _)
      linarith
    · rcases ht₀.2.eq_or_lt with htv | hv_lt
      · refine ⟨max u (v - δ / 2), v, le_max_left _ _, max_lt huv (by linarith), le_rfl,
          fun r hr ↦ ⟨?_, (le_max_left _ _).trans hr.1, hr.2⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, htv, abs_of_nonpos (sub_nonpos.mpr hr.2)]
        have h1 : v - δ / 2 ≤ r := (le_max_right _ _).trans hr.1
        linarith
      · refine ⟨max u (t₀ - δ / 2), min v (t₀ + δ / 2), le_max_left _ _,
          lt_min (max_lt huv (by linarith)) (max_lt (by linarith) (by linarith)), min_le_left _ _,
          fun r hr ↦ ⟨?_, (le_max_left _ _).trans hr.1, hr.2.trans (min_le_left _ _)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : t₀ - δ / 2 ≤ r := (le_max_right _ _).trans hr.1
        have h2 : r ≤ t₀ + δ / 2 := hr.2.trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
  have htl_piece : IsPiecewiseFutureTimelikeOn τ γ s₁ s₂ := by
    have hsub_uv : Icc s₁ s₂ ⊆ Icc u v := Icc_subset_Icc hs₁_u hs₂_v
    refine .of_contMDiffOn hs₁_lt (hsm.mono hsub_uv) fun t ht ↦ ?_
    rw [curveVelocityWithin_subset hsub_uv (uniqueDiffOn_Icc hs₁_lt t ht)
      (hsm.mdifferentiableOn (by simp) t (hsub_uv ht))]
    exact (isFutureTimelikeVector_iff τ _ _).mpr (hδ_sub (hsub_s ht))
  have hch_s : ChronoLt τ (γ s₁) (γ s₂) :=
    (chronoLt_iff τ _ _).mpr ⟨γ, s₁, s₂, htl_piece, rfl, rfl⟩
  have hle_left : CausalLe τ (γ a) (γ s₁) := by
    have has₁ : a ≤ s₁ := hau.trans hs₁_u
    rcases has₁.eq_or_lt with hEq | hlt
    · rw [hEq]; exact .refl _ _
    · exact (causalLe_iff τ _ _).mpr
        (Or.inr ⟨γ, a, s₁, hγ.mono le_rfl hlt (hs₁_lt.le.trans (hs₂_v.trans hvb)), rfl, rfl⟩)
  have hle_right : CausalLe τ (γ s₂) (γ b) := by
    have hs₂b : s₂ ≤ b := hs₂_v.trans hvb
    rcases hs₂b.eq_or_lt with hEq | hlt
    · rw [hEq]; exact .refl _ _
    · exact (causalLe_iff τ _ _).mpr
        (Or.inr ⟨γ, s₂, b, hγ.mono (hau.trans (hs₁_u.trans hs₁_lt.le)) hlt le_rfl, rfl, rfl⟩)
  exact (Lorentzian.CausalLe.trans_chronoLt hg hle_left hch_s).trans_causalLe hg hle_right

/-- If `0 < timeSeparation τ p q` on a boundaryless finite-dimensional Lorentzian manifold, then
`p ≪ q` (`ChronologicalLt τ p q`). -/
theorem chronologicalLt_of_timeSeparation_pos [FiniteDimensional ℝ E] [I.Boundaryless]
    {n : ℕ} (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {p q : X}
    (h : 0 < timeSeparation τ p q) : ChronologicalLt τ p q := by
  classical
  by_cases hlt : CausalLt τ p q
  · rw [timeSeparation_def, ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim] at h
    obtain ⟨γ, hpos⟩ := lt_iSup_iff.mp h
    obtain ⟨a, hpos⟩ := lt_iSup_iff.mp hpos
    obtain ⟨b, hpos⟩ := lt_iSup_iff.mp hpos
    obtain ⟨⟨hγ, ha, hb⟩, hlen⟩ := lt_iSup_iff.mp hpos
    have hch := exists_chronoLt_of_isFutureCausalCurveOn_length_pos hg hγ hlen
    rw [ha, hb] at hch
    exact (chronologicalLt_iff τ p q).mpr ⟨hlt.ne, (chronoLt_iff τ p q).mp hch⟩
  · rw [timeSeparation_eq_zero_of_not_causalLt hlt] at h
    exact (lt_irrefl 0 h).elim

/-- On a boundaryless finite-dimensional Lorentzian manifold, `0 < timeSeparation τ p q` if and
only if `p ≪ q` (`ChronologicalLt τ p q`). -/
theorem timeSeparation_pos_iff_chronologicalLt [FiniteDimensional ℝ E] [I.Boundaryless]
    {n : ℕ} (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {p q : X} :
    0 < timeSeparation τ p q ↔ ChronologicalLt τ p q :=
  ⟨chronologicalLt_of_timeSeparation_pos hg, ChronologicalLt.timeSeparation_pos⟩

theorem IsCausalSpacetime.timeSeparation_pos_iff_chronoLt [FiniteDimensional ℝ E]
    [I.Boundaryless] {n : ℕ} (hg : IsLorentzianMetric n g) {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {p q : X} :
    0 < timeSeparation τ p q ↔ ChronoLt τ p q := by
  rw [timeSeparation_pos_iff_chronologicalLt hg, chronoLt_iff_chronologicalLt hc]

/-- **Reverse triangle inequality (non-causal form with explicit endpoint condition)**: if `p < q`,
`q < r`, and `p ≠ r`, then `τ(p, q) + τ(q, r) ≤ τ(p, r)`. -/
theorem timeSeparation_add_le_of_causalLt_ne {τ : TimeOrientation g} {p q r : X}
    (hpq : CausalLt τ p q) (hqr : CausalLt τ q r) (hpr : p ≠ r) :
    timeSeparation τ p q + timeSeparation τ q r ≤ timeSeparation τ p r := by
  classical
  have : Nonempty (ℝ → X) := ⟨fun _ ↦ p⟩
  obtain ⟨_, γ₁₀, a₁₀, b₁₀, hγ₁₀, ha₁₀, hb₁₀⟩ := (causalLt_iff τ p q).mp hpq
  obtain ⟨_, γ₂₀, a₂₀, b₂₀, hγ₂₀, ha₂₀, hb₂₀⟩ := (causalLt_iff τ q r).mp hqr
  have hpair :
      ∀ (γ₁ : ℝ → X) (a₁ b₁ : ℝ),
        (IsFutureCausalCurveOn τ γ₁ a₁ b₁ ∧ γ₁ a₁ = p ∧ γ₁ b₁ = q) →
        ∀ (γ₂ : ℝ → X) (a₂ b₂ : ℝ),
          (IsFutureCausalCurveOn τ γ₂ a₂ b₂ ∧ γ₂ a₂ = q ∧ γ₂ b₂ = r) →
          lorentzianLength g γ₁ a₁ b₁ + lorentzianLength g γ₂ a₂ b₂ ≤
            timeSeparation τ p r := by
    rintro γ₁ a₁ b₁ ⟨hγ₁, ha₁, hb₁⟩ γ₂ a₂ b₂ ⟨hγ₂, ha₂, hb₂⟩
    let shift : ℝ := a₂ - b₁
    let γ₂' : ℝ → X := fun t ↦ γ₂ (t + shift)
    have hγ₂' : IsFutureCausalCurveOn τ γ₂' b₁ (b₂ - shift) := by
      have htmp := hγ₂.comp_add_const (c := shift)
      have hleft : a₂ - shift = b₁ := by dsimp [shift]; ring
      rwa [hleft] at htmp
    let γ : ℝ → X := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
    have heq₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
    have heq₂ : EqOn γ γ₂' (Icc b₁ (b₂ - shift)) := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp only [γ, le_rfl, ↓reduceIte, γ₂', shift, add_sub_cancel]
        exact hb₁.trans ha₂.symm
      · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim
    have hγ : IsFutureCausalCurveOn τ γ a₁ (b₂ - shift) :=
      (hγ₁.congr heq₁).trans (hγ₂'.congr heq₂)
    have ha : γ a₁ = p := (heq₁ (left_mem_Icc.mpr hγ₁.lt.le)).trans ha₁
    have hb : γ (b₂ - shift) = r := by
      have hr := hγ₂'.lt.le
      have h1 : γ (b₂ - shift) = γ₂ b₂ := by
        simpa only [γ₂', shift, sub_add_cancel] using heq₂ (right_mem_Icc.mpr hr)
      exact h1.trans hb₂
    have hlen₁ : lorentzianLength g γ₁ a₁ b₁ = lorentzianLength g γ a₁ b₁ :=
      (lorentzianLength_congr heq₁).symm
    have hlen₂ : lorentzianLength g γ₂ a₂ b₂ = lorentzianLength g γ b₁ (b₂ - shift) := by
      have hshift : lorentzianLength g γ₂' b₁ (b₂ - shift) = lorentzianLength g γ₂ a₂ b₂ := by
        have htmp := lorentzianLength_comp_add_const g γ₂ a₂ b₂ shift
        have hleft : a₂ - shift = b₁ := by dsimp [shift]; ring
        rwa [hleft] at htmp
      rw [← hshift]
      exact (lorentzianLength_congr heq₂).symm
    rw [hlen₁, hlen₂, lorentzianLength_add g γ hγ₁.lt.le hγ₂'.lt.le]
    exact lorentzianLength_le_timeSeparation hγ ha hb hpr
  have hright :
      ∀ (γ₁ : ℝ → X) (a₁ b₁ : ℝ),
        (IsFutureCausalCurveOn τ γ₁ a₁ b₁ ∧ γ₁ a₁ = p ∧ γ₁ b₁ = q) →
        lorentzianLength g γ₁ a₁ b₁ + timeSeparation τ q r ≤ timeSeparation τ p r := by
    intro γ₁ a₁ b₁ h₁
    rw [timeSeparation_def, ite_eq_left_iff.mpr fun hn ↦ (hn hqr).elim, ENNReal.add_iSup]
    refine iSup_le fun γ₂ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun a₂ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun b₂ ↦ ?_
    by_cases h₂ : IsFutureCausalCurveOn τ γ₂ a₂ b₂ ∧ γ₂ a₂ = q ∧ γ₂ b₂ = r
    · rw [iSup_pos h₂]
      exact hpair γ₁ a₁ b₁ h₁ γ₂ a₂ b₂ h₂
    · simp only [h₂, iSup_false, bot_eq_zero, add_zero]
      exact (le_add_right le_rfl).trans (hpair γ₁ a₁ b₁ h₁ γ₂₀ a₂₀ b₂₀ ⟨hγ₂₀, ha₂₀, hb₂₀⟩)
  rw [timeSeparation_def, ite_eq_left_iff.mpr fun hn ↦ (hn hpq).elim, ENNReal.iSup_add]
  refine iSup_le fun γ₁ ↦ ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun a₁ ↦ ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun b₁ ↦ ?_
  by_cases h₁ : IsFutureCausalCurveOn τ γ₁ a₁ b₁ ∧ γ₁ a₁ = p ∧ γ₁ b₁ = q
  · rw [iSup_pos h₁]
    exact hright γ₁ a₁ b₁ h₁
  · simp only [h₁, iSup_false, bot_eq_zero, zero_add]
    exact (le_add_left le_rfl).trans (hright γ₁₀ a₁₀ b₁₀ ⟨hγ₁₀, ha₁₀, hb₁₀⟩)

/-- **Reverse triangle inequality** for strict causal pairs in a causal spacetime: if `p < q` and
`q < r`, then `τ(p, q) + τ(q, r) ≤ τ(p, r)`. -/
theorem IsCausalSpacetime.timeSeparation_add_le_of_causalLt {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {p q r : X} (hpq : CausalLt τ p q) (hqr : CausalLt τ q r) :
    timeSeparation τ p q + timeSeparation τ q r ≤ timeSeparation τ p r :=
  timeSeparation_add_le_of_causalLt_ne hpq hqr (hpq.trans hc hqr).ne

/-- **Reverse triangle inequality** for `CausalLe` pairs with distinct outer endpoints. -/
theorem timeSeparation_add_le_of_causalLe_ne {τ : TimeOrientation g} {p q r : X}
    (hpq : CausalLe τ p q) (hqr : CausalLe τ q r) (hpr : p ≠ r) :
    timeSeparation τ p q + timeSeparation τ q r ≤ timeSeparation τ p r := by
  by_cases hpq_eq : p = q
  · subst hpq_eq; simp
  by_cases hqr_eq : q = r
  · subst hqr_eq; simp
  exact timeSeparation_add_le_of_causalLt_ne
    ((causalLt_iff_causalLe_and_ne τ p q).mpr ⟨hpq, hpq_eq⟩)
    ((causalLt_iff_causalLe_and_ne τ q r).mpr ⟨hqr, hqr_eq⟩) hpr

/-- **Reverse triangle inequality** in a causal spacetime: whenever `p ≤ q ≤ r`,
`τ(p, q) + τ(q, r) ≤ τ(p, r)`. -/
theorem IsCausalSpacetime.timeSeparation_add_le {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {p q r : X} (hpq : CausalLe τ p q) (hqr : CausalLe τ q r) :
    timeSeparation τ p q + timeSeparation τ q r ≤ timeSeparation τ p r := by
  by_cases hpr : p = r
  · subst hpr
    have hpq_eq : p = q := (isCausalSpacetime_iff τ).mp hc p q hpq hqr
    subst hpq_eq
    simp
  · exact timeSeparation_add_le_of_causalLe_ne hpq hqr hpr

/-- **Time-reversal symmetry**: reversing the time orientation swaps the arguments of
`timeSeparation`. -/
@[simp]
theorem timeSeparation_reverse (τ : TimeOrientation g) (p q : X) :
    timeSeparation (reverseTimeOrientation τ) q p = timeSeparation τ p q := by
  classical
  by_cases hlt : CausalLt τ p q
  · have hlt_rev : CausalLt (reverseTimeOrientation τ) q p :=
      (causalLt_reverse_iff τ q p).mpr hlt
    rw [timeSeparation_def, ite_eq_left_iff.mpr fun hn ↦ (hn hlt_rev).elim,
      timeSeparation_def, ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦
        iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
      let γ' : ℝ → X := fun t ↦ γ (a + b - t)
      have hγ' : IsFutureCausalCurveOn τ γ' a b := by
        have hr := IsFutureCausalCurveOn.reverse hγ
        rwa [reverseTimeOrientation_involutive] at hr
      have ha' : γ' a = p := by simp [γ', hb]
      have hb' : γ' b = q := by simp [γ', ha]
      rw [← lorentzianLength_reverse g γ a b]
      exact le_iSup_of_le γ' (le_iSup_of_le a (le_iSup_of_le b
        (le_iSup_of_le ⟨hγ', ha', hb'⟩ le_rfl)))
    · refine iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦
        iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
      let γ' : ℝ → X := fun t ↦ γ (a + b - t)
      have hγ' : IsFutureCausalCurveOn (reverseTimeOrientation τ) γ' a b :=
        IsFutureCausalCurveOn.reverse hγ
      have ha' : γ' a = q := by simp [γ', hb]
      have hb' : γ' b = p := by simp [γ', ha]
      rw [← lorentzianLength_reverse g γ a b]
      exact le_iSup_of_le γ' (le_iSup_of_le a (le_iSup_of_le b
        (le_iSup_of_le ⟨hγ', ha', hb'⟩ le_rfl)))
  · have hlt_rev : ¬ CausalLt (reverseTimeOrientation τ) q p := by
      rwa [causalLt_reverse_iff]
    rw [timeSeparation_eq_zero_of_not_causalLt hlt_rev, timeSeparation_eq_zero_of_not_causalLt hlt]

/-- **Antisymmetry of time-separation in a causal spacetime**: if `0 < τ(p, q)`, then
`τ(q, p) = 0`. -/
theorem IsCausalSpacetime.timeSeparation_eq_zero_of_pos {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {p q : X} (hpos : 0 < timeSeparation τ p q) :
    timeSeparation τ q p = 0 := by
  have hpq : CausalLt τ p q := by
    by_contra hnot
    rw [timeSeparation_eq_zero_of_not_causalLt hnot] at hpos
    exact lt_irrefl 0 hpos
  refine timeSeparation_eq_zero_of_not_causalLt fun hqp ↦ ?_
  exact hpq.ne ((isCausalSpacetime_iff τ).mp hc p q hpq.causalLe hqp.causalLe)

end TimeSeparation

/-! ### 3. Concrete Time-Separation Witnesses on `2`-Dimensional Minkowski Space -/

section Minkowski2Witnesses

private theorem lorentzianLength_minkowski2_le_linear {γ : ℝ → ℝ × ℝ} {a b c : ℝ}
    (hc : 0 < c) (hγ : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ a b) :
    lorentzianLength minkowskiMetric2 γ a b ≤
      ENNReal.ofReal ((c / 2) * (((γ b).2 - (γ b).1) - ((γ a).2 - (γ a).1)) +
        (1 / (2 * c)) * (((γ b).2 + (γ b).1) - ((γ a).2 + (γ a).1))) := by
  let φ : ℝ → ℝ := fun r ↦
    (c / 2) * ((γ r).2 - (γ r).1) + (1 / (2 * c)) * ((γ r).2 + (γ r).1)
  have hdiff : ∀ u v, IsFutureCausalCurveOn minkowskiTimeOrientation2 γ u v →
      lorentzianLength minkowskiMetric2 γ u v ≤ ENNReal.ofReal (φ v - φ u) ∧ φ u ≤ φ v := by
    intro u v huv_curve
    refine huv_curve.induction_on
      (P := fun s t ↦
        lorentzianLength minkowskiMetric2 γ s t ≤ ENNReal.ofReal (φ t - φ s) ∧ φ s ≤ φ t) ?_ ?_
    · intro s t hst hsm hvel
      have hsm1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ (Icc s t) := hsm.of_le (by simp)
      have hpiece : IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ × ℝ) 1 γ s t :=
        .of_contMDiffOn hst hsm1
      have hcd : ContDiffOn ℝ 1 γ (Icc s t) := contMDiffOn_iff_contDiffOn.mp hsm1
      have hcdφ : ContDiffOn ℝ 1 φ (Icc s t) :=
        ((contDiffOn_const.mul (hcd.snd.sub hcd.fst)).add
          (contDiffOn_const.mul (hcd.snd.add hcd.fst)))
      have hd_lin : ∀ r ∈ Icc s t, derivWithin φ (Icc s t) r =
          (c / 2) * ((derivWithin γ (Icc s t) r).2 - (derivWithin γ (Icc s t) r).1) +
            (1 / (2 * c)) * ((derivWithin γ (Icc s t) r).2 + (derivWithin γ (Icc s t) r).1) := by
        intro r hr_cc
        have hmd : DifferentiableWithinAt ℝ γ (Icc s t) r :=
          hcd.differentiableOn one_ne_zero r hr_cc
        have h1 : HasDerivWithinAt (fun q ↦ (γ q).1) (derivWithin γ (Icc s t) r).1 (Icc s t) r :=
          hmd.hasDerivWithinAt.fst
        have h2 : HasDerivWithinAt (fun q ↦ (γ q).2) (derivWithin γ (Icc s t) r).2 (Icc s t) r :=
          hmd.hasDerivWithinAt.snd
        have hφd := ((h2.sub h1).const_mul (c / 2)).add ((h2.add h1).const_mul (1 / (2 * c)))
        exact hφd.derivWithin (uniqueDiffOn_Icc hst r hr_cc)
      have hd_nonneg : ∀ r ∈ Icc s t, 0 ≤ derivWithin φ (Icc s t) r := by
        intro r hr_cc
        have hfc := (isFutureCausalVector_iff minkowskiTimeOrientation2 _ _).mp (hvel r hr_cc)
        rw [minkowskiMetric2_apply, minkowskiMetric2_apply,
          minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin] at hfc
        rw [hd_lin r hr_cc]
        set dx := (derivWithin γ (Icc s t) r).1
        set dy := (derivWithin γ (Icc s t) r).2
        have hsq_nn : 0 ≤ dy ^ 2 - dx ^ 2 := by nlinarith [hfc.1]
        have hpos_dy : 0 < dy := by linarith [hfc.2]
        have hdx_le : |dx| ≤ dy := (abs_le_of_sq_le_sq' (by rw [sq_abs]; linarith) hpos_dy.le).2
        have hdm_nn : 0 ≤ dy - dx := by linarith [(abs_le.mp hdx_le).2]
        have hdp_nn : 0 ≤ dy + dx := by linarith [(abs_le.mp hdx_le).1]
        positivity
      refine ⟨?_, ?_⟩
      · rw [IsPiecewiseContMDiffOn.lorentzianLength_eq_ofReal_intervalIntegral
          minkowskiMetric2 hpiece]
        refine ENNReal.ofReal_le_ofReal ?_
        have hint1 : IntervalIntegrable
            (fun r ↦ Real.sqrt (-minkowskiMetric2 (γ r)
              (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ r) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ r)))
            volume s t :=
          IsPiecewiseContMDiffOn.intervalIntegrable_lorentzianSpeed minkowskiMetric2 hpiece
        have hint2 : IntervalIntegrable (derivWithin φ (Icc s t)) volume s t :=
          (hcdφ.continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl).intervalIntegrable_of_Icc
            hst.le
        have hftc : ∫ r in s..t, derivWithin φ (Icc s t) r = φ t - φ s := by
          have hint_deriv : IntervalIntegrable (deriv φ) volume s t := by
            refine hint2.congr_ae ?_
            rw [uIoc_of_le hst.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact derivWithin_of_mem_nhds (f := φ) (Icc_mem_nhds hr.1 hr.2)
          have heq : ∫ r in s..t, derivWithin φ (Icc s t) r = ∫ r in s..t, deriv φ r := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hst.le, ← ae_restrict_iff' measurableSet_Ioc,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact derivWithin_of_mem_nhds (f := φ) (Icc_mem_nhds hr.1 hr.2)
          rw [heq]
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hcdφ.continuousOn
            (fun r hr ↦ ?_) hint_deriv
          exact ((hcdφ.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).differentiableAt
            (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
        rw [← hftc]
        refine intervalIntegral.integral_mono_ae_restrict hst.le hint1 hint2 ?_
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr_cc : r ∈ Icc s t := Ioo_subset_Icc_self hr
        have hnhds : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
        have hrhs_nn : 0 ≤ (c / 2) * ((derivWithin γ (Icc s t) r).2 -
            (derivWithin γ (Icc s t) r).1) + (1 / (2 * c)) *
            ((derivWithin γ (Icc s t) r).2 + (derivWithin γ (Icc s t) r).1) := by
          rw [← hd_lin r hr_cc]
          exact hd_nonneg r hr_cc
        rw [← curveVelocityWithin_of_mem_nhds hnhds, minkowskiMetric2_apply,
          curveVelocityWithin_eq_derivWithin, hd_lin r hr_cc]
        set dx := (derivWithin γ (Icc s t) r).1
        set dy := (derivWithin γ (Icc s t) r).2
        have hsq_le : -(dx * dx - dy * dy) ≤
            ((c / 2) * (dy - dx) + (1 / (2 * c)) * (dy + dx)) ^ 2 := by
          have hid : ((c / 2) * (dy - dx) + (1 / (2 * c)) * (dy + dx)) ^ 2 -
              (-(dx * dx - dy * dy)) =
              ((c / 2) * (dy - dx) - (1 / (2 * c)) * (dy + dx)) ^ 2 := by
            field_simp [hc.ne']; ring
          nlinarith [sq_nonneg ((c / 2) * (dy - dx) - (1 / (2 * c)) * (dy + dx))]
        exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hrhs_nn)
      · have hmon : MonotoneOn φ (Icc s t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc s t) hcdφ.continuousOn
            ((hcdφ.differentiableOn one_ne_zero).mono interior_subset) fun r hr ↦ ?_
          rw [interior_Icc] at hr
          rw [← derivWithin_of_mem_nhds (f := φ) (Icc_mem_nhds hr.1 hr.2)]
          exact hd_nonneg r (Ioo_subset_Icc_self hr)
        exact hmon (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst.le
    · intro u v w huv hvw ih₁ ih₂
      refine ⟨?_, ih₁.2.trans ih₂.2⟩
      rw [← lorentzianLength_add minkowskiMetric2 γ huv.le hvw.le]
      refine (add_le_add ih₁.1 ih₂.1).trans ?_
      rw [show φ w - φ u = (φ v - φ u) + (φ w - φ v) by ring,
        ENNReal.ofReal_add (sub_nonneg.mpr ih₁.2) (sub_nonneg.mpr ih₂.2)]
  have h1 := (hdiff a b hγ).1
  refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
  dsimp only [φ]; ring

private theorem lorentzianLength_minkowski2_le_time_diff {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ a b) :
    lorentzianLength minkowskiMetric2 γ a b ≤ ENNReal.ofReal ((γ b).2 - (γ a).2) := by
  have h1 := lorentzianLength_minkowski2_le_linear zero_lt_one hγ
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  ring_nf
  exact le_rfl

/-- **Minkowski time-separation witness (vertical timelike pair)**:
`timeSeparation minkowskiTimeOrientation2 (0, 0) (0, 1) = 1`. -/
theorem timeSeparation_minkowski2_vertical :
    timeSeparation minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [timeSeparation_def]
    split_ifs with hlt
    · refine iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦
        iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
      have hle := lorentzianLength_minkowski2_le_time_diff hγ
      rw [ha, hb] at hle
      simpa using hle
    · simp
  · let γ : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (Icc 0 1) :=
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    have hγ : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ 0 1 := by
      refine .of_contMDiffOn zero_lt_one hsm fun t ht ↦ ?_
      have hderiv : derivWithin γ (Icc 0 1) t = (0, 1) :=
        (((hasFDerivAt_const (0 : ℝ) t).prodMk
          (hasFDerivAt_id t)).hasDerivAt).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hderiv]
      norm_num
    have hlen : lorentzianLength minkowskiMetric2 γ 0 1 = 1 := by
      have hpiece : IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ × ℝ) 1 γ 0 1 :=
        hγ.isPiecewiseContMDiffOn.of_le (by simp)
      rw [IsPiecewiseContMDiffOn.lorentzianLength_eq_ofReal_intervalIntegral
        minkowskiMetric2 hpiece]
      have hderiv_all : ∀ t : ℝ, curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t = ((0 : ℝ), (1 : ℝ)) := fun t ↦ by
        rw [curveVelocity_eq_deriv]
        exact (((hasFDerivAt_const (0 : ℝ) t).prodMk
          (hasFDerivAt_id t)).hasDerivAt).deriv
      have hint : ∫ t in (0 : ℝ)..1, Real.sqrt (-minkowskiMetric2 (γ t)
          (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t)) = 1 := by
        simp_rw [minkowskiMetric2_apply, hderiv_all]
        norm_num
      rw [hint, ENNReal.ofReal_one]
    have hne : ((0 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) := by norm_num
    exact hlen ▸ lorentzianLength_le_timeSeparation hγ rfl rfl hne

/-- **Minkowski time-separation witness (future null pair)**:
`timeSeparation minkowskiTimeOrientation2 (0, 0) (1, 1) = 0`. -/
theorem timeSeparation_minkowski2_null :
    timeSeparation minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) = 0 := by
  classical
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  let c : ℝ := (ε : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr hε.pos
  rw [timeSeparation_def]
  split_ifs with hlt
  · refine iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦
      iSup_le fun ⟨hγ, ha, hb⟩ ↦ ?_
    have hle := lorentzianLength_minkowski2_le_linear hc hγ
    rw [ha, hb] at hle
    have hcalc : (c / 2) * (((1 : ℝ) - 1) - (0 - 0)) +
        (1 / (2 * c)) * (((1 : ℝ) + 1) - (0 + 0)) = (ε : ℝ) := by
      dsimp only [c]; field_simp [hε.pos.ne']; ring
    rw [hcalc, ENNReal.ofReal_coe_nnreal] at hle
    exact hle
  · simp

/-- **Minkowski time-separation witness (past-directed pair)**:
`timeSeparation minkowskiTimeOrientation2 (0, 1) (0, 0) = 0`. -/
theorem timeSeparation_minkowski2_reverse_zero :
    timeSeparation minkowskiTimeOrientation2 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (0 : ℝ)) = 0 := by
  refine timeSeparation_eq_zero_of_not_causalLt fun hlt ↦ ?_
  obtain ⟨_, γ, a, b, hγ, ha, hb⟩ := (causalLt_iff _ _ _).mp hlt
  have htime : (γ a).2 < (γ b).2 := by
    refine hγ.induction_on (P := fun u v ↦ (γ u).2 < (γ v).2) ?_
      (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    intro u v huv hsm hvel
    have hcd : ContDiffOn ℝ 1 γ (Icc u v) :=
      contMDiffOn_iff_contDiffOn.mp (hsm.of_le (by simp))
    have hmon : StrictMonoOn (fun t ↦ (γ t).2) (Icc u v) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u v) hcd.snd.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_cc : t ∈ Icc u v := Ioo_subset_Icc_self ht
      have hfc := (isFutureCausalVector_iff minkowskiTimeOrientation2 _ _).mp (hvel t ht_cc)
      rw [minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin] at hfc
      have hmd : DifferentiableWithinAt ℝ γ (Icc u v) t :=
        hcd.differentiableOn one_ne_zero t ht_cc
      have h2 : HasDerivWithinAt (fun r ↦ (γ r).2) (derivWithin γ (Icc u v) t).2 (Icc u v) t :=
        hmd.hasDerivWithinAt.snd
      have hd2 : deriv (fun r ↦ (γ r).2) t = (derivWithin γ (Icc u v) t).2 := by
        rw [← derivWithin_of_mem_nhds (f := fun r ↦ (γ r).2) (Icc_mem_nhds ht.1 ht.2)]
        exact h2.derivWithin (uniqueDiffOn_Icc huv t ht_cc)
      rw [hd2]
      linarith [hfc.2]
    exact hmon (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  rw [ha, hb] at htime
  norm_num at htime

end Minkowski2Witnesses

end Lorentzian

end
