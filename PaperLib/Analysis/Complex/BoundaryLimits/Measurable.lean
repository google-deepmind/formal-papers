/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BoundaryLimits.Stolz
public import PaperLib.Analysis.Complex.HardySpace.Disk

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic

/-!
# Radial and Angular Limits into `OnePoint ℂ`, Generalized Stolz Equivalence, and Measurability

This module provides:
1. `Complex.HasRadialLimitAt`, `Complex.radialLimit`, `Complex.HasAngularLimitAt`, and
   `Complex.HasAngularLimitAt.hasRadialLimitAt`.
2. Equivalence between standard and generalized Stolz angular limits
   (`Complex.hasAngularLimitAt_iff_genStolzAngle`).
3. Pommerenke's Borel measurability theorems (`Complex.measurableSet_hasRadialLimitAt`,
   `Complex.measurable_radialLimit`, `Complex.measurableSet_radialLimit_preimage`).

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate OnePoint Real

namespace Complex

/-! ### Radial and Angular Limits into `OnePoint ℂ` and Borel Measurability -/

/-- Scoped Borel `MeasurableSpace` on the Riemann sphere `OnePoint ℂ`. -/
noncomputable scoped instance instMeasurableSpaceOnePointComplex :
    MeasurableSpace (OnePoint ℂ) :=
  borel (OnePoint ℂ)

/-- Scoped `BorelSpace` instance on `OnePoint ℂ`. -/
scoped instance instBorelSpaceOnePointComplex : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

private def onePointComplexEquivSphere :
    OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

private lemma onePointComplex_secondCountable : SecondCountableTopology (OnePoint ℂ) :=
  onePointComplexEquivSphere.isEmbedding.secondCountableTopology

/-- `h : ℂ → OnePoint ℂ` has **radial limit** `v` at `ξ` if `h (r * ξ) → v` as `r → 1⁻`. -/
def HasRadialLimitAt (h : ℂ → OnePoint ℂ) (ξ : ℂ) (v : OnePoint ℂ) : Prop :=
  Tendsto (fun r : ℝ ↦ h ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 v)

theorem hasRadialLimitAt_def (h : ℂ → OnePoint ℂ) (ξ : ℂ) (v : OnePoint ℂ) :
    HasRadialLimitAt h ξ v ↔
      Tendsto (fun r : ℝ ↦ h ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 v) := Iff.rfl

@[simp, grind =]
theorem hasRadialLimitAt_iff {h : ℂ → OnePoint ℂ} {ξ : ℂ} {v : OnePoint ℂ} :
    HasRadialLimitAt h ξ v ↔
      Tendsto (fun r : ℝ ↦ h ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 v) := Iff.rfl

/-- Uniqueness of radial limits into `OnePoint ℂ`. -/
theorem HasRadialLimitAt.unique {h : ℂ → OnePoint ℂ} {ξ : ℂ} {v₁ v₂ : OnePoint ℂ}
    (h₁ : HasRadialLimitAt h ξ v₁) (h₂ : HasRadialLimitAt h ξ v₂) : v₁ = v₂ := by
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot (le_refl _)
  exact tendsto_nhds_unique h₁ h₂

/-- The radial limit value `radialLimit h ξ` of `h : ℂ → OnePoint ℂ` at `ξ`, returning
`∞` when no radial limit exists. -/
def radialLimit (h : ℂ → OnePoint ℂ) (ξ : ℂ) : OnePoint ℂ :=
  @dite _ (∃ v : OnePoint ℂ, HasRadialLimitAt h ξ v) (Classical.propDecidable _)
    (fun hex ↦ Classical.choose hex) (fun _ ↦ ∞)

theorem radialLimit_def (h : ℂ → OnePoint ℂ) (ξ : ℂ) :
    radialLimit h ξ =
      @dite _ (∃ v : OnePoint ℂ, HasRadialLimitAt h ξ v) (Classical.propDecidable _)
        (fun hex ↦ Classical.choose hex) (fun _ ↦ ∞) :=
  rfl

theorem HasRadialLimitAt.radialLimit_eq {h : ℂ → OnePoint ℂ} {ξ : ℂ} {v : OnePoint ℂ}
    (hv : HasRadialLimitAt h ξ v) : radialLimit h ξ = v := by
  have hex : ∃ w, HasRadialLimitAt h ξ w := ⟨v, hv⟩
  rw [radialLimit_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).unique hv

theorem hasRadialLimitAt_radialLimit {h : ℂ → OnePoint ℂ} {ξ : ℂ}
    (hex : ∃ v : OnePoint ℂ, HasRadialLimitAt h ξ v) :
    HasRadialLimitAt h ξ (radialLimit h ξ) := by
  obtain ⟨v, hv⟩ := hex
  rwa [hv.radialLimit_eq]

@[simp]
theorem radialLimit_const (v : OnePoint ℂ) (ξ : ℂ) :
    radialLimit (fun _ ↦ v) ξ = v :=
  HasRadialLimitAt.radialLimit_eq tendsto_const_nhds

/-- `h : ℂ → OnePoint ℂ` has **angular limit** `v` at `ξ` if `h z → v` inside every Stolz angle
`diskStolzAngle α ρ ξ` (`α ∈ Ioo 0 (π / 2)`, `ρ > 0`). -/
def HasAngularLimitAt (h : ℂ → OnePoint ℂ) (ξ : ℂ) (v : OnePoint ℂ) : Prop :=
  ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto h (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 v)

theorem hasAngularLimitAt_def (h : ℂ → OnePoint ℂ) (ξ : ℂ) (v : OnePoint ℂ) :
    HasAngularLimitAt h ξ v ↔
      ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto h (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 v) := Iff.rfl

@[simp, grind =]
theorem hasAngularLimitAt_iff {h : ℂ → OnePoint ℂ} {ξ : ℂ} {v : OnePoint ℂ} :
    HasAngularLimitAt h ξ v ↔
      ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto h (𝓝[diskStolzAngle α ρ ξ] ξ) (𝓝 v) := Iff.rfl

/-- An angular limit at `ξ ∈ sphere 0 1` implies the radial limit at `ξ` with the same value. -/
theorem HasAngularLimitAt.hasRadialLimitAt {h : ℂ → OnePoint ℂ} {ξ : ℂ} {v : OnePoint ℂ}
    (hξ : ξ ∈ sphere (0 : ℂ) 1) (hang : HasAngularLimitAt h ξ v) :
    HasRadialLimitAt h ξ v := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hmem : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * ξ ∈ diskStolzAngle (π / 4) 1 ξ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact radialSegment_subset_diskStolzAngle (by positivity) le_rfl hξ1 ⟨r, by simpa using hr, rfl⟩
  have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ))
      (𝓝[diskStolzAngle (π / 4) 1 ξ] ξ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hmem⟩
    have hc : ContinuousAt (fun r : ℝ ↦ (r : ℂ) * ξ) 1 :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact (hang (π / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ 1 one_pos).comp ht

/-- Positive non-vacuity witness for `HasAngularLimitAt` and `HasRadialLimitAt`. -/
theorem hasAngularLimitAt_const (v : OnePoint ℂ) (ξ : ℂ) :
    HasAngularLimitAt (fun _ ↦ v) ξ v :=
  fun _ _ _ _ ↦ tendsto_const_nhds

/-- Negative witness: `radialLimit` distinguishes distinct constant functions. -/
theorem not_hasRadialLimitAt_const_ne {v₁ v₂ : OnePoint ℂ} (hne : v₁ ≠ v₂) (ξ : ℂ) :
    ¬ HasRadialLimitAt (fun _ ↦ v₁) ξ v₂ := fun h ↦ by
  have h1 : HasRadialLimitAt (fun _ ↦ v₁) ξ v₁ := tendsto_const_nhds
  exact hne (HasRadialLimitAt.unique h1 h)

/-! #### Generalized Stolz equivalence (`hasAngularLimitAt_iff_genStolzAngle`) -/

/-- Argument stability under asymptotic positive real scaling. -/
lemma abs_arg_lt_of_tendsto_posReal {ι : Type*} {l : Filter ι} {u w : ι → ℂ} {c : ℝ}
    (hc : 0 < c) (hlim : Tendsto (fun i ↦ w i / u i) l (𝓝 (c : ℂ)))
    (hu_ne : ∀ᶠ i in l, u i ≠ 0) {α₁ α₂ : ℝ} (_ : 0 < α₁) (hα₂ : α₂ < π / 2)
    (h12 : α₁ < α₂) :
    (∀ᶠ i in l, |arg (u i)| < α₁ → |arg (w i)| < α₂) := by
  let ε : ℝ := min ((α₂ - α₁) / 2) (π / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have harg_c : arg (c : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hc.le
  have hc_slit : (c : ℂ) ∈ slitPlane := Or.inl (by simp [hc])
  have harg_lim : Tendsto (fun i ↦ arg (w i / u i)) l (𝓝 0) := by
    have ht := (Complex.continuousAt_arg hc_slit).tendsto.comp hlim
    rw [Function.comp_def, harg_c] at ht; exact ht
  have hw_ne : ∀ᶠ i in l, w i ≠ 0 := by
    filter_upwards [hlim.eventually_ne hc_ne, hu_ne] with i hdiv hui hw0
    simp [hw0] at hdiv
  filter_upwards [harg_lim.eventually (Metric.ball_mem_nhds 0 hε), hu_ne, hw_ne]
    with i harg_i hui hwi hu_ang
  have harg_i' : |arg (w i / u i)| < ε := by
    simpa [Metric.mem_ball, Real.dist_eq] using harg_i
  have harg_small : |arg (w i / u i)| < α₂ - α₁ :=
    harg_i'.trans_le ((min_le_left _ _).trans (by linarith))
  have h2 : |arg (w i / u i)| < π / 2 :=
    harg_i'.trans_le ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
  have habs : |arg (u i) + arg (w i / u i)| < π := by
    have := (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hu_ang.le h2)
    linarith [h12, hα₂]
  have hsum_in : arg (u i) + arg (w i / u i) ∈ Set.Ioc (-π) π :=
    ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
  have harg_eq : arg (w i) = arg (u i) + arg (w i / u i) := by
    have hmul := Complex.arg_mul hui (div_ne_zero hwi hui) hsum_in
    rwa [mul_div_cancel₀ _ hui] at hmul
  rw [harg_eq]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Tangent of `|arg z|` equals `|z.im / z.re|` in the right half-plane `0 < z.re`. -/
lemma abs_im_div_re_eq_tan_abs_arg {z : ℂ} (hz : 0 < z.re) :
    |z.im / z.re| = Real.tan |arg z| := by
  have habs : |arg z| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg z]
  rcases lt_or_ge (arg z) 0 with h | h
  · have hpos : 0 ≤ Real.tan (-arg z) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr h.le)
        (by linarith [(abs_lt.mp habs).1])
    rw [abs_of_neg h, ← neg_neg (Real.tan (arg z)), abs_neg, ← Real.tan_neg, abs_of_nonneg hpos]
  · rw [abs_of_nonneg h, abs_of_nonneg
      (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h (abs_lt.mp habs).2.le)]

private lemma abs_arg_neg_I_mul_sub_lt_iff {x α : ℝ} (hα : α ∈ Ioo 0 (π / 2)) {w : ℂ}
    (hw : 0 < w.im) :
    |arg (-I * (w - (x : ℂ)))| < α ↔ |w.re - x| / w.im < Real.tan α := by
  have hre : (-I * (w - (x : ℂ))).re = w.im := by simp [Complex.mul_re]
  have him : (-I * (w - (x : ℂ))).im = -(w.re - x) := by simp [Complex.mul_im]
  have hpos : 0 < (-I * (w - (x : ℂ))).re := hre ▸ hw
  have habs : |arg (-I * (w - (x : ℂ)))| < π / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  rw [← Real.strictMonoOn_tan.lt_iff_lt
    ⟨by linarith [abs_nonneg (arg (-I * (w - (x : ℂ)))), Real.pi_pos], habs⟩
    ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩,
    ← abs_im_div_re_eq_tan_abs_arg hpos, hre, him, abs_div, abs_neg, abs_of_pos hw]

private lemma diskInvolMobius_ratio_tendsto {p ξ : ℂ} (hp : ‖p‖ < 1) (hξ : ‖ξ‖ = 1) :
    Tendsto (fun z : ℂ ↦
        (1 - diskInvolMobius p z / diskInvolMobius p ξ) / (1 - z / ξ))
      (𝓝[{z : ℂ | z ≠ ξ}] ξ)
      (𝓝 (((1 - ‖p‖ ^ 2) / ‖ξ - p‖ ^ 2 : ℝ) : ℂ)) := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  have hξp : ξ - p ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; rw [hξ] at hp; exact lt_irrefl 1 hp
  have hpx : p - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hξp))
  have hdenξ : 1 - starRingEnd ℂ p * ξ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hξ.le hp
  have hp_sq : p * starRingEnd ℂ p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  have hξ_sq : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj', hξ, Complex.ofReal_one, one_pow]
  have hprod_eq : (1 - starRingEnd ℂ p * ξ) * (ξ - p) = ξ * ((‖ξ - p‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((‖ξ - p‖ ^ 2 : ℝ) : ℂ) = (ξ - p) * (starRingEnd ℂ ξ - starRingEnd ℂ p) by
      rw [← map_sub, Complex.mul_conj', ← Complex.ofReal_pow]]
    calc (1 - starRingEnd ℂ p * ξ) * (ξ - p)
        = (ξ - p) * (ξ * starRingEnd ℂ ξ) - ξ * (starRingEnd ℂ p * (ξ - p)) := by
          rw [hξ_sq, mul_one]; ring
      _ = ξ * ((ξ - p) * (starRingEnd ℂ ξ - starRingEnd ℂ p)) := by ring
  have hcont : ContinuousAt (fun z : ℂ ↦
      ((1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ p * z)) * (ξ / (ξ - p))) ξ :=
    (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      hdenξ).mul continuousAt_const
  have hval : ((1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ p * ξ)) * (ξ / (ξ - p)) =
      (((1 - ‖p‖ ^ 2) / ‖ξ - p‖ ^ 2 : ℝ) : ℂ) := by
    rw [div_mul_div_comm, hprod_eq, mul_comm (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) ξ,
      mul_div_mul_left _ _ hξ0]
    push_cast; rfl
  refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuousAt_const.sub
      (continuousAt_const.mul continuousAt_id)).eventually_ne hdenξ)] with z hz_ne hdenz
  change z ≠ ξ at hz_ne
  change 1 - starRingEnd ℂ p * z ≠ 0 at hdenz
  have hMξ : diskInvolMobius p ξ ≠ 0 := by
    rw [diskInvolMobius_def, div_ne_zero_iff]
    exact ⟨hpx, hdenξ⟩
  have hdiff : diskInvolMobius p ξ - diskInvolMobius p z =
      (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) * (z - ξ) /
        ((1 - starRingEnd ℂ p * ξ) * (1 - starRingEnd ℂ p * z)) := by
    rw [diskInvolMobius_def, diskInvolMobius_def, div_sub_div _ _ hdenξ hdenz]
    congr 1
    calc (p - ξ) * (1 - starRingEnd ℂ p * z) - (1 - starRingEnd ℂ p * ξ) * (p - z)
        = (z - ξ) - (p * starRingEnd ℂ p) * (z - ξ) := by ring
      _ = (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) * (z - ξ) := by rw [hp_sq]; ring
  rw [one_sub_div hMξ, one_sub_div hξ0, hdiff, diskInvolMobius_def]
  have hxz : ξ - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  field_simp [hdenξ, hdenz, hξ0, hpx, hxz]
  ring

private lemma cayleyAt_ratio_tendsto {p ξ : ℂ} (hp : ‖p‖ = 1) (hξ : ‖ξ‖ = 1) (hξp : ξ ≠ p) :
    Tendsto (fun z : ℂ ↦
        (-I * (cayleyAt p z - ((cayleyAt p ξ).re : ℂ))) / (1 - z / ξ))
      (𝓝[{z : ℂ | z ≠ ξ}] ξ)
      (𝓝 (((2 / ‖p - ξ‖ ^ 2 : ℝ) : ℂ))) := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (hp ▸ one_ne_zero)
  have hpξ : p - ξ ≠ 0 := sub_ne_zero.mpr hξp.symm
  have hre_eq : ((cayleyAt p ξ).re : ℂ) = cayleyAt p ξ := by
    rw [← Complex.conj_eq_iff_re]; exact Complex.ext rfl (by simp [cayleyAt_im_eq_zero hp hξ hξp])
  have hp_sq : p * starRingEnd ℂ p = 1 := by
    rw [Complex.mul_conj', hp, Complex.ofReal_one, one_pow]
  have hξ_sq : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj', hξ, Complex.ofReal_one, one_pow]
  have hp_inv : starRingEnd ℂ p = p⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm, hp_sq])
  have hξ_inv : starRingEnd ℂ ξ = ξ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm, hξ_sq])
  have hsq_eq : (p - ξ) ^ 2 / (p * ξ) = -(((‖p - ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [show ((‖p - ξ‖ ^ 2 : ℝ) : ℂ) = (p - ξ) * (starRingEnd ℂ p - starRingEnd ℂ ξ) by
      rw [← map_sub, Complex.mul_conj', ← Complex.ofReal_pow], hp_inv, hξ_inv]
    field_simp [hp0, hξ0]; ring
  have hcont : ContinuousAt (fun z : ℂ ↦ -(2 * p * ξ / ((p - z) * (p - ξ)))) ξ :=
    (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)
      (mul_ne_zero hpξ hpξ)).neg
  have hval : -(2 * p * ξ / ((p - ξ) * (p - ξ))) = (((2 / ‖p - ξ‖ ^ 2 : ℝ) : ℂ)) := by
    have hne : ((‖p - ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [ne_eq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero]; exact hpξ
    rw [← sq]
    calc -(2 * p * ξ / (p - ξ) ^ 2) = -2 / ((p - ξ) ^ 2 / (p * ξ)) := by
          field_simp [hp0, hξ0, hpξ]
      _ = -2 / -(((‖p - ξ‖ ^ 2 : ℝ) : ℂ)) := by rw [hsq_eq]
      _ = (((2 / ‖p - ξ‖ ^ 2 : ℝ) : ℂ)) := by push_cast; field_simp [hne]
  refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuousAt_const.sub continuousAt_id).eventually_ne hpξ)]
    with z hz_ne hpz
  change z ≠ ξ at hz_ne
  change p - z ≠ 0 at hpz
  rw [hre_eq, cayleyAt_def, cayleyAt_def, one_sub_div hξ0]
  have hxz : ξ - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  have hdiff : -I * (I * ((p + z) / (p - z)) - I * ((p + ξ) / (p - ξ))) =
      2 * p * (z - ξ) / ((p - z) * (p - ξ)) := by
    have h1 : (p + z) / (p - z) - (p + ξ) / (p - ξ) =
        2 * p * (z - ξ) / ((p - z) * (p - ξ)) := by
      rw [div_sub_div _ _ hpz hpξ]; congr 1; ring
    calc -I * (I * ((p + z) / (p - z)) - I * ((p + ξ) / (p - ξ)))
        = (-I * I) * ((p + z) / (p - z) - (p + ξ) / (p - ξ)) := by ring
      _ = 2 * p * (z - ξ) / ((p - z) * (p - ξ)) := by
          rw [h1, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hdiff]
  have hneg : z - ξ = -(ξ - z) := by ring
  rw [hneg]
  field_simp [hξ0, hpz, hpξ, hxz]

private lemma raw_stolz_mem_horocycle {α₂ : ℝ} (hα₂ : α₂ ∈ Ioo 0 (π / 2)) {w ξ : ℂ}
    (hξ1 : ‖ξ‖ = 1) (hw : w ∈ ball (0 : ℂ) 1) (harg : |arg (1 - w / ξ)| < α₂)
    (hdist : w ∈ ball ξ (Real.cos α₂)) :
    ‖w - ξ / 2‖ < 1 / 2 := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ1 ▸ one_ne_zero)
  set q : ℂ := w / ξ
  have hq1 : ‖q‖ < 1 := by rw [norm_div, hξ1, div_one]; exact mem_ball_zero_iff.mp hw
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq1; exact lt_irrefl 1 hq1
  have hq_dist : ‖1 - q‖ < Real.cos α₂ := by
    rw [mem_ball, dist_eq_norm] at hdist
    rw [show 1 - q = (ξ - w) / ξ by dsimp [q]; field_simp [hξ0], norm_div, hξ1, div_one,
      norm_sub_rev]
    exact hdist
  have habs_lt : |arg (1 - q)| < π / 2 := harg.trans hα₂.2
  have hcos_lt : Real.cos α₂ < Real.cos (arg (1 - q)) := by
    rw [← Real.cos_abs (arg (1 - q))]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, habs_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨hα₂.1.le, hα₂.2.le.trans (by linarith [Real.pi_pos])⟩ harg
  have hre : ‖1 - q‖ ^ 2 < (1 - q).re := by
    have hre_eq : (1 - q).re = ‖1 - q‖ * Real.cos (arg (1 - q)) :=
      (Complex.norm_mul_cos_arg (1 - q)).symm
    rw [hre_eq]
    nlinarith [mul_lt_mul_of_pos_left (hq_dist.trans hcos_lt) (norm_pos_iff.mpr h1q)]
  have hq_hor : ‖q - 1 / 2‖ < 1 / 2 := by
    have hsq : ‖1 - q‖ ^ 2 = 1 - 2 * q.re + ‖q‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im]; ring
    have h1 : ‖q - 1 / 2‖ ^ 2 = ‖q‖ ^ 2 - q.re + 1 / 4 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
        show (1 / 2 : ℂ).im = 0 by norm_num]; ring
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), h1]
    simp only [sub_re, one_re] at hre; linarith
  simpa [q, show w - ξ / 2 = ξ * (w / ξ - 1 / 2) by field_simp [hξ0], norm_mul, hξ1] using hq_hor

/-- Equivalence between `Complex.HasAngularLimitAt` (defined via standard Stolz angles) and
limits along generalized Stolz angles `genStolzAngle α ρ ξ p` for any basepoint
`p ∈ closedBall 0 1` with `p ≠ ξ`. -/
theorem hasAngularLimitAt_iff_genStolzAngle {h : ℂ → OnePoint ℂ} {p ξ : ℂ}
    (hp : p ∈ closedBall (0 : ℂ) 1) (hξ : ξ ∈ sphere (0 : ℂ) 1) (hξp : ξ ≠ p)
    {v : OnePoint ℂ} :
    HasAngularLimitAt h ξ v ↔
      ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto h (𝓝[genStolzAngle α ρ ξ p] ξ) (𝓝 v) := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ1 ▸ one_ne_zero)
  have hu_ne : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | z ≠ ξ}] ξ, 1 - z / ξ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ξ)
    rw [sub_ne_zero]; exact fun h ↦ hz (by rw [eq_div_iff hξ0, one_mul] at h; exact h.symm)
  have hball_ne : 𝓝[ball (0 : ℂ) 1] ξ ≤ 𝓝[{z : ℂ | z ≠ ξ}] ξ := by
    refine nhdsWithin_mono _ fun z hz hzx ↦ ?_
    subst hzx; rw [mem_ball_zero_iff, hξ1] at hz; exact lt_irrefl 1 hz
  have hnorm_tendsto : ∀ s : Set ℂ, Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[s] ξ) (𝓝 1) := fun s ↦ by
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[s] ξ) (𝓝 ‖ξ‖) :=
      continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hξ1] at ht
  have htrans : ∀ (_ : ∀ α ρ, α ∈ Ioo 0 (π / 2) → 0 < ρ →
        ∀ α₂ ρ₂, α₂ ∈ Ioo 0 (π / 2) → 0 < ρ₂ → α < α₂ →
          𝓝[diskStolzAngle α ρ ξ] ξ ≤ 𝓝[genStolzAngle α₂ ρ₂ ξ p] ξ)
      (_ : ∀ α ρ, α ∈ Ioo 0 (π / 2) → 0 < ρ →
        ∀ α₂ ρ₂, α₂ ∈ Ioo 0 (π / 2) → 0 < ρ₂ → α < α₂ →
          𝓝[genStolzAngle α ρ ξ p] ξ ≤ 𝓝[diskStolzAngle α₂ ρ₂ ξ] ξ),
      HasAngularLimitAt h ξ v ↔
        ∀ α ∈ Ioo 0 (π / 2), ∀ ρ > 0, Tendsto h (𝓝[genStolzAngle α ρ ξ p] ξ) (𝓝 v) := by
    intro hgen hsub
    refine ⟨fun hang α hα ρ hρ ↦ ?_, fun hgen' α hα ρ hρ ↦ ?_⟩
    · have hα' : (α + π / 2) / 2 ∈ Ioo 0 (π / 2) := ⟨by linarith [hα.1, hα.2], by linarith [hα.2]⟩
      exact (hang _ hα' 1 one_pos).mono_left (hsub α ρ hα hρ _ 1 hα' one_pos (by linarith [hα.2]))
    · have hα' : (α + π / 2) / 2 ∈ Ioo 0 (π / 2) := ⟨by linarith [hα.1, hα.2], by linarith [hα.2]⟩
      exact (hgen' _ hα' 1 one_pos).mono_left (hgen α ρ hα hρ _ 1 hα' one_pos (by linarith [hα.2]))
  by_cases hp1 : ‖p‖ < 1
  · have hratio := (diskInvolMobius_ratio_tendsto hp1 hξ1).mono_left hball_ne
    have hc_pos : 0 < (1 - ‖p‖ ^ 2) / ‖ξ - p‖ ^ 2 :=
      div_pos (sub_pos.mpr (by nlinarith [norm_nonneg p]))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hξp)))
    have hM_cont : ContinuousAt (diskInvolMobius p) ξ :=
      ((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hξ1.le hp1))
    have hMξ1 : ‖diskInvolMobius p ξ‖ = 1 := norm_diskInvolMobius_eq_one hp1 hξ1
    refine htrans (fun α ρ hα _ α₂ ρ₂ hα₂ _ hlt ↦ ?_)
        (fun α ρ hα _ α₂ ρ₂ hα₂ _ hlt ↦ ?_)
    · rw [nhdsWithin_le_iff]
      have harg_ev := (abs_arg_lt_of_tendsto_posReal hc_pos
        (u := fun z : ℂ ↦ 1 - z / ξ)
        (w := fun z : ℂ ↦ 1 - diskInvolMobius p z / diskInvolMobius p ξ)
        (by simpa [Function.comp_def] using hratio)
        (hu_ne.filter_mono hball_ne) hα.1 hα₂.2 hlt).filter_mono
        (nhdsWithin_mono (s := diskStolzAngle α ρ ξ) ξ
          fun _ hz ↦ (mem_diskStolzAngle_iff.mp hz).1)
      have hM_norm_ev : ∀ᶠ z in 𝓝[diskStolzAngle α ρ ξ] ξ,
          1 - ρ₂ < ‖diskInvolMobius p z‖ := by
        have ht := hM_cont.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := diskStolzAngle α ρ ξ))
        rw [hMξ1] at ht; exact ht.eventually (Ioi_mem_nhds (by linarith))
      have hcos : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₂.1, hα₂.2], hα₂.2⟩
      have ht_ball : ∀ᶠ z in 𝓝[diskStolzAngle α ρ ξ] ξ,
          diskInvolMobius p z ∈ ball (diskInvolMobius p ξ) (Real.cos α₂) :=
        (hM_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hcos)
      filter_upwards [self_mem_nhdsWithin, harg_ev, hM_norm_ev, ht_ball]
        with z hz_st hz_arg hz_norm hz_ball
      have hMb : diskInvolMobius p z ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr (norm_diskInvolMobius_lt_one hp1 (mem_ball_zero_iff.mp hz_st.1))
      simp only [genStolzAngle_def, hp1, ↓reduceIte, mem_inter_iff, mem_preimage,
        mem_diskStolzAngle_iff, mem_ball_zero_iff]
      exact ⟨mem_ball_zero_iff.mp hz_st.1, mem_ball_zero_iff.mp hMb, hz_arg hz_st.2.1, hz_norm,
        raw_stolz_mem_horocycle hα₂ hMξ1 hMb (hz_arg hz_st.2.1) hz_ball⟩
    · rw [nhdsWithin_le_iff]
      have hM_inv : Tendsto
          (fun z : ℂ ↦ (1 - z / ξ) / (1 - diskInvolMobius p z / diskInvolMobius p ξ))
          (𝓝[ball (0 : ℂ) 1] ξ)
          (𝓝 ((((1 - ‖p‖ ^ 2) / ‖ξ - p‖ ^ 2 : ℝ)⁻¹ : ℂ))) := by
        simpa [Complex.ofReal_inv] using
          (hratio.inv₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')).congr'
            (Eventually.of_forall fun z ↦ by simp)
      have hw_ne : ∀ᶠ z : ℂ in 𝓝[ball (0 : ℂ) 1] ξ,
          1 - diskInvolMobius p z / diskInvolMobius p ξ ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin] with z hz h0
        have hm1 : ‖diskInvolMobius p z‖ < 1 :=
          norm_diskInvolMobius_lt_one hp1 (mem_ball_zero_iff.mp hz)
        have hmξ : diskInvolMobius p ξ ≠ 0 := norm_ne_zero_iff.mp (hMξ1 ▸ one_ne_zero)
        have heq : diskInvolMobius p z = diskInvolMobius p ξ := by
          rwa [sub_eq_zero, eq_comm, div_eq_one_iff_eq hmξ] at h0
        rw [heq, hMξ1] at hm1; exact lt_irrefl 1 hm1
      have harg_ev := (abs_arg_lt_of_tendsto_posReal (inv_pos.mpr hc_pos)
        (u := fun z : ℂ ↦ 1 - diskInvolMobius p z / diskInvolMobius p ξ)
        (w := fun z : ℂ ↦ 1 - z / ξ)
        (by simpa [Function.comp_def] using hM_inv) hw_ne
        hα.1 hα₂.2 hlt).filter_mono (nhdsWithin_mono _ (genStolzAngle_subset_ball α ρ ξ p))
      have hnorm_ev : ∀ᶠ z in 𝓝[genStolzAngle α ρ ξ p] ξ, 1 - ρ₂ < ‖z‖ :=
        (hnorm_tendsto _).eventually (Ioi_mem_nhds (by linarith))
      have hraw : 𝓝[genStolzAngle α ρ ξ p] ξ ≤
          𝓝[{z ∈ ball (0 : ℂ) 1 | |arg (1 - z / ξ)| < α₂ ∧ 1 - ρ₂ < ‖z‖}] ξ := by
        rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin, harg_ev, hnorm_ev] with z hz_gen hz_arg hz_norm
        simp only [genStolzAngle_def, hp1, ↓reduceIte, mem_inter_iff, mem_preimage,
          mem_diskStolzAngle_iff] at hz_gen
        exact ⟨hz_gen.1, hz_arg hz_gen.2.2.1, hz_norm⟩
      exact nhdsWithin_le_iff.mp (hraw.trans (nhdsWithin_diskStolzAngle_eq_raw hα₂ hξ1).ge)
  · have hp_sph : ‖p‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hp) (not_lt.mp hp1)
    have hratio := (cayleyAt_ratio_tendsto hp_sph hξ1 hξp).mono_left hball_ne
    have hc_pos : 0 < 2 / ‖p - ξ‖ ^ 2 :=
      div_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hξp.symm)))
    have hC_cont : ContinuousAt (cayleyAt p) ξ :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hξp.symm))
    have hC_im0 : (cayleyAt p ξ).im = 0 := cayleyAt_im_eq_zero hp_sph hξ1 hξp
    refine htrans (fun α ρ hα _ α₂ ρ₂ hα₂ hρ₂ hlt ↦ ?_)
        (fun α ρ hα _ α₂ ρ₂ hα₂ _ hlt ↦ ?_)
    · rw [nhdsWithin_le_iff]
      have harg_ev := (abs_arg_lt_of_tendsto_posReal hc_pos
        (u := fun z : ℂ ↦ 1 - z / ξ)
        (w := fun z : ℂ ↦ -I * (cayleyAt p z - ((cayleyAt p ξ).re : ℂ)))
        (by simpa [Function.comp_def] using hratio)
        (hu_ne.filter_mono hball_ne) hα.1 hα₂.2 hlt).filter_mono
        (nhdsWithin_mono (s := diskStolzAngle α ρ ξ) ξ
          fun _ hz ↦ (mem_diskStolzAngle_iff.mp hz).1)
      have hC_im_lt : ∀ᶠ z in 𝓝[diskStolzAngle α ρ ξ] ξ, (cayleyAt p z).im < ρ₂ := by
        have ht := (continuous_im.continuousAt.comp hC_cont).tendsto.mono_left
          (nhdsWithin_le_nhds (s := diskStolzAngle α ρ ξ))
        change Tendsto (fun z : ℂ ↦ (cayleyAt p z).im) (𝓝[diskStolzAngle α ρ ξ] ξ)
          (𝓝 ((cayleyAt p ξ).im)) at ht
        rw [hC_im0] at ht
        exact ht.eventually (Iio_mem_nhds hρ₂)
      filter_upwards [self_mem_nhdsWithin, harg_ev, hC_im_lt] with z hz_st hz_arg hz_im
      have him_pos : 0 < (cayleyAt p z).im := (cayleyAt_im_pos_iff hp_sph fun h ↦ by
        have hz_b : z ∈ ball (0 : ℂ) 1 := (mem_diskStolzAngle_iff.mp hz_st).1
        subst h; rw [mem_ball_zero_iff, hp_sph] at hz_b; exact lt_irrefl 1 hz_b).mpr
        (mem_diskStolzAngle_iff.mp hz_st).1
      simp only [genStolzAngle_def, hp1, ↓reduceIte, mem_inter_iff, mem_preimage,
        mem_uhpStolzAngle_iff]
      exact ⟨hz_st.1, him_pos, hz_im,
        (abs_arg_neg_I_mul_sub_lt_iff hα₂ him_pos).mp (hz_arg hz_st.2.1)⟩
    · rw [nhdsWithin_le_iff]
      have hC_inv : Tendsto (fun z : ℂ ↦
          (1 - z / ξ) / (-I * (cayleyAt p z - ((cayleyAt p ξ).re : ℂ))))
          (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (((2 / ‖p - ξ‖ ^ 2 : ℝ)⁻¹ : ℂ))) := by
        simpa [Complex.ofReal_inv] using
          (hratio.inv₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')).congr'
            (Eventually.of_forall fun z ↦ by simp)
      have hw_ne : ∀ᶠ z : ℂ in 𝓝[ball (0 : ℂ) 1] ξ,
          -I * (cayleyAt p z - ((cayleyAt p ξ).re : ℂ)) ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin] with z hz h0
        have him : 0 < (cayleyAt p z).im := (cayleyAt_im_pos_iff hp_sph fun h ↦ by
          subst h; rw [mem_ball_zero_iff, hp_sph] at hz; exact lt_irrefl 1 hz).mpr hz
        have hsub0 : cayleyAt p z - ((cayleyAt p ξ).re : ℂ) = 0 :=
          (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr I_ne_zero)
        have := congrArg Complex.im hsub0; simp at this; linarith
      have harg_ev := (abs_arg_lt_of_tendsto_posReal (inv_pos.mpr hc_pos)
        (u := fun z : ℂ ↦ -I * (cayleyAt p z - ((cayleyAt p ξ).re : ℂ)))
        (w := fun z : ℂ ↦ 1 - z / ξ)
        (by simpa [Function.comp_def] using hC_inv) hw_ne
        hα.1 hα₂.2 hlt).filter_mono (nhdsWithin_mono _ (genStolzAngle_subset_ball α ρ ξ p))
      have hnorm_ev : ∀ᶠ z in 𝓝[genStolzAngle α ρ ξ p] ξ, 1 - ρ₂ < ‖z‖ :=
        (hnorm_tendsto _).eventually (Ioi_mem_nhds (by linarith))
      have hraw : 𝓝[genStolzAngle α ρ ξ p] ξ ≤
          𝓝[{z ∈ ball (0 : ℂ) 1 | |arg (1 - z / ξ)| < α₂ ∧ 1 - ρ₂ < ‖z‖}] ξ := by
        rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin, harg_ev, hnorm_ev] with z hz_gen hz_arg hz_norm
        simp only [genStolzAngle_def, hp1, ↓reduceIte, mem_inter_iff, mem_preimage,
          mem_uhpStolzAngle_iff] at hz_gen
        exact ⟨hz_gen.1,
          hz_arg ((abs_arg_neg_I_mul_sub_lt_iff hα hz_gen.2.1).mpr hz_gen.2.2.2), hz_norm⟩
      exact nhdsWithin_le_iff.mp (hraw.trans (nhdsWithin_diskStolzAngle_eq_raw hα₂ hξ1).ge)

/-! #### Pommerenke Borel measurability (`thm-mesurabilitat-funcions-disk`) -/

private lemma measurableSet_exists_radialLimit_metric {β : Type*} [MetricSpace β]
    [CompleteSpace β] {F : ℂ → β} (hF : ContinuousOn F (ball (0 : ℂ) 1)) :
    MeasurableSet {ξ ∈ unitCircleSet |
      ∃ L : β, Tendsto (fun r : ℝ ↦ F ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 L)} := by
  let S : Set ℂ := unitCircleSet
  have hS_closed : IsClosed S := isClosed_sphere
  have hlim_eq : {ξ ∈ S | ∃ L : β, Tendsto (fun r : ℝ ↦ F ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 L)} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ p ∈ (Set.range ((↑) : ℚ → ℝ) ∩ Ioo (1 - 1 / ((m : ℝ) + 1)) 1),
        ⋂ q ∈ (Set.range ((↑) : ℚ → ℝ) ∩ Ioo (1 - 1 / ((m : ℝ) + 1)) 1),
          {ξ : ℂ | ξ ∈ S ∧ dist (F ((p : ℂ) * ξ)) (F ((q : ℂ) * ξ)) ≤ 1 / ((k : ℝ) + 1)} := by
    ext ξ; simp only [mem_iInter, mem_iUnion, Set.mem_ofPred_eq]
    by_cases hξS : ξ ∈ S
    · simp only [hξS, true_and]
      have hξ : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξS
      have hcont_r : ContinuousOn (fun r : ℝ ↦ F ((r : ℂ) * ξ)) (Ico (0 : ℝ) 1) :=
        hF.comp (continuous_ofReal.continuousOn.mul continuousOn_const) fun r hr ↦ by
          rw [mem_ball_zero_iff, norm_mul, hξ, mul_one, Complex.norm_of_nonneg hr.1]; exact hr.2
      constructor
      · rintro ⟨L, hL⟩ k
        obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp
          (hL (ball_mem_nhds L (show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity)))
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
        refine ⟨m, fun p hp q hq ↦ ?_⟩
        have hball : ∀ r ∈ Ioo (1 - 1 / ((m : ℝ) + 1)) 1, r ∈ ball (1 : ℝ) δ := fun r hr ↦ by
          rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
          linarith [hr.1]
        have hdp := mem_ball.mp (hδ_mem ⟨hball p hp.2, hp.2.2⟩)
        have hdq := mem_ball.mp (hδ_mem ⟨hball q hq.2, hq.2.2⟩)
        exact (dist_triangle_right _ _ L).trans (by
          calc dist (F ((p : ℂ) * ξ)) L + dist (F ((q : ℂ) * ξ)) L
              ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_le_add hdp.le hdq.le
            _ = 1 / ((k : ℝ) + 1) := by field_simp; ring)
      · intro hosc
        have hcau : Cauchy (Filter.map (fun r : ℝ ↦ F ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ))) := by
          rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by positivity)
          obtain ⟨m, hm⟩ := hosc k
          let a : ℝ := max 0 (1 - 1 / ((m : ℝ) + 1))
          have ha1 : a < 1 :=
            max_lt one_pos (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
          refine ⟨(fun r : ℝ ↦ F ((r : ℂ) * ξ)) '' Ioo a 1, image_mem_map (Ioo_mem_nhdsLT ha1), ?_⟩
          rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
          have happrox : ∀ r ∈ Ioo a 1, ∃ q ∈ Set.range ((↑) : ℚ → ℝ) ∩
              Ioo (1 - 1 / ((m : ℝ) + 1)) 1, dist (F ((r : ℂ) * ξ)) (F ((q : ℂ) * ξ)) < ε / 4 := by
            intro r hr
            obtain ⟨δ, hδ, hδ_m⟩ := Metric.continuousWithinAt_iff.mp
              (hcont_r r ⟨(le_max_left _ _).trans hr.1.le, hr.2⟩) (ε / 4) (by positivity)
            let η : ℝ := min δ r
            have hη : 0 < η := lt_min hδ (lt_of_le_of_lt (le_max_left _ _) hr.1)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (1 - 1 / ((m : ℝ) + 1)) (r - η) <
                min 1 (r + η) from lt_trans
              (max_lt (lt_of_le_of_lt (le_max_right _ _) hr.1) (by linarith))
              (lt_min hr.2 (by linarith)))
            have hq_mem : (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∩ Ioo (1 - 1 / ((m : ℝ) + 1)) 1 :=
              ⟨⟨q, rfl⟩, lt_of_le_of_lt (le_max_left _ _) hq1, lt_of_lt_of_le hq2 (min_le_left _ _)⟩
            have hqd : |(q : ℝ) - r| < η := abs_lt.mpr
              ⟨by linarith [le_max_right (1 - 1 / ((m : ℝ) + 1)) (r - η)],
               by linarith [min_le_right 1 (r + η)]⟩
            have hq_ico : (q : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by
              linarith [(abs_lt.mp hqd).1, min_le_right δ r], hq_mem.2.2⟩
            have hdist_q : dist (F (((q : ℝ) : ℂ) * ξ)) (F ((r : ℂ) * ξ)) < ε / 4 :=
              hδ_m hq_ico (by simpa [Real.dist_eq] using hqd.trans_le (min_le_left _ _))
            exact ⟨q, hq_mem, by rwa [dist_comm]⟩
          obtain ⟨q₁, hq₁, hd1⟩ := happrox r₁ hr₁
          obtain ⟨q₂, hq₂, hd2⟩ := happrox r₂ hr₂
          have hm12 := hm q₁ hq₁ q₂ hq₂
          calc dist (F ((r₁ : ℂ) * ξ)) (F ((r₂ : ℂ) * ξ))
              ≤ dist (F ((r₁ : ℂ) * ξ)) (F ((q₁ : ℂ) * ξ)) +
                dist (F ((q₁ : ℂ) * ξ)) (F ((q₂ : ℂ) * ξ)) +
                dist (F ((q₂ : ℂ) * ξ)) (F ((r₂ : ℂ) * ξ)) := dist_triangle4 _ _ _ _
            _ < ε / 4 + ε / 2 + ε / 4 := by
                linarith [hd1, hd2, dist_comm (F ((q₂ : ℂ) * ξ)) (F ((r₂ : ℂ) * ξ))]
            _ = ε := by ring
        exact CompleteSpace.complete hcau
    · simp only [hξS, false_and, false_iff]
      intro h; obtain ⟨m, hm⟩ := h 0
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show 1 - 1 / ((m : ℝ) + 1) < 1 by
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      exact hm q ⟨⟨q, rfl⟩, hq1, hq2⟩ q ⟨⟨q, rfl⟩, hq1, hq2⟩
  change MeasurableSet {ξ ∈ S | ∃ L : β, Tendsto (fun r : ℝ ↦ F ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 L)}
  rw [hlim_eq]
  refine .iInter fun k ↦ .iUnion fun m ↦ ?_
  have hQ : (Set.range ((↑) : ℚ → ℝ) ∩ Ioo (1 - 1 / ((m : ℝ) + 1)) 1).Countable :=
    (Set.countable_range _).mono inter_subset_left
  refine MeasurableSet.biInter hQ fun p hp ↦ MeasurableSet.biInter hQ fun q hq ↦ ?_
  have h1m : (0 : ℝ) ≤ 1 - 1 / ((m : ℝ) + 1) := by
    rw [sub_nonneg]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hcont_r : ∀ r ∈ Ioo (1 - 1 / ((m : ℝ) + 1)) 1,
      ContinuousOn (fun ξ : ℂ ↦ F ((r : ℂ) * ξ)) S := fun r hr ↦
    hF.comp (continuousOn_const.mul continuousOn_id) fun ξ hξ ↦ by
      rw [mem_ball_zero_iff, norm_mul, mem_unitCircleSet_iff.mp hξ, mul_one,
        Complex.norm_of_nonneg (h1m.trans hr.1.le)]; exact hr.2
  have hcont_dist : ContinuousOn (fun ξ : ℂ ↦ dist (F ((p : ℂ) * ξ)) (F ((q : ℂ) * ξ))) S :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp (hcont_r p hp.2)).dist
        (continuousOn_iff_continuous_domRestrict.mp (hcont_r q hq.2)))
  exact (hcont_dist.preimage_isClosed_of_isClosed hS_closed isClosed_Iic).measurableSet

/-- **Pommerenke's measurability theorem (existence locus)**: for any `h : ℂ → OnePoint ℂ`
continuous on `ball 0 1`, the set of boundary points where `h` admits a radial limit is Borel. -/
theorem measurableSet_hasRadialLimitAt {h : ℂ → OnePoint ℂ}
    (hh : ContinuousOn h (ball (0 : ℂ) 1)) :
    MeasurableSet {ξ ∈ unitCircleSet | ∃ v : OnePoint ℂ, HasRadialLimitAt h ξ v} := by
  let e := onePointComplexEquivSphere
  have hm := measurableSet_exists_radialLimit_metric (e.continuous.comp_continuousOn hh)
  have heq : {ξ ∈ unitCircleSet | ∃ v : OnePoint ℂ, HasRadialLimitAt h ξ v} =
      {ξ ∈ unitCircleSet |
        ∃ L, Tendsto (fun r : ℝ ↦ (e ∘ h) ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 L)} := by
    ext ξ; exact and_congr_right fun _ ↦
      ⟨fun ⟨v, hv⟩ ↦ ⟨e v, e.continuous.continuousAt.tendsto.comp hv⟩,
       fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
         simpa [Function.comp_def] using e.symm.continuous.continuousAt.tendsto.comp hw⟩⟩
  rwa [heq]

/-- **Pommerenke's measurability theorem (radial extension)**: `ξ ↦ radialLimit h ξ` (extended
by `∞` off `unitCircleSet`) is Borel measurable on `ℂ`. -/
theorem measurable_radialLimit {h : ℂ → OnePoint ℂ}
    (hh : ContinuousOn h (ball (0 : ℂ) 1)) :
    Measurable (fun ξ : ℂ ↦
      @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _) (radialLimit h ξ) ∞) := by
  classical
  let _ : TopologicalSpace.MetrizableSpace (OnePoint ℂ) :=
    onePointComplexEquivSphere.isEmbedding.metrizableSpace
  let _ : SecondCountableTopology (OnePoint ℂ) := onePointComplex_secondCountable
  let E : Set ℂ := {ξ ∈ unitCircleSet | ∃ v : OnePoint ℂ, HasRadialLimitAt h ξ v}
  have hE : MeasurableSet E := measurableSet_hasRadialLimitAt hh
  have hseq_meas : ∀ n : ℕ, Measurable (fun ξ : ℂ ↦
      if ξ ∈ E then h (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ξ) else ∞) := fun n ↦ by
    let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hr0 : 0 < r := by
      dsimp [r]; rw [sub_pos]; exact (div_lt_one (by positivity)).mpr (by linarith)
    have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hcont : ContinuousOn (fun ξ : ℂ ↦ h ((r : ℂ) * ξ)) unitCircleSet :=
      hh.comp (continuousOn_const.mul continuousOn_id) fun ξ hξ ↦ by
        rw [mem_ball_zero_iff, norm_mul, mem_unitCircleSet_iff.mp hξ, mul_one,
          Complex.norm_of_nonneg hr0.le]; exact hr1
    let g_r : ℂ → OnePoint ℂ := fun ξ ↦ if ξ ∈ unitCircleSet then h ((r : ℂ) * ξ) else ∞
    have hm_sub : Measurable (unitCircleSet.domRestrict (fun ξ : ℂ ↦ h ((r : ℂ) * ξ))) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
    have hm_S : Measurable g_r := by
      intro U hU
      have heqU : g_r ⁻¹' U =
          ((↑) : unitCircleSet → ℂ) ''
            ((unitCircleSet.domRestrict (fun ξ : ℂ ↦ h ((r : ℂ) * ξ))) ⁻¹' U) ∪
            (if ∞ ∈ U then unitCircleSetᶜ else ∅) := by
        ext ξ
        by_cases hξS : ξ ∈ unitCircleSet
        · simp only [g_r, mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
            exists_eq_right, Set.domRestrict_apply, mem_ite_empty_right, mem_compl_iff]
          split_ifs
          exact ⟨fun hmem ↦ Or.inl ⟨hξS, hmem⟩,
            fun hmem ↦ hmem.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd hξS h2.2)⟩
        · simp only [g_r, mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
            exists_eq_right, Set.domRestrict_apply, mem_ite_empty_right, mem_compl_iff]
          split_ifs
          exact ⟨fun hmem ↦ Or.inr ⟨hmem, hξS⟩,
            fun hmem ↦ hmem.elim (fun h1 ↦ absurd h1.1 hξS) (fun h2 ↦ h2.1)⟩
      rw [heqU]
      refine (measurableSet_unitCircleSet.subtype_image (hm_sub hU)).union ?_
      by_cases hinf : ∞ ∈ U
      · simpa [hinf] using measurableSet_unitCircleSet.compl
      · simp [hinf]
    have hfun_eq : (fun ξ : ℂ ↦ if ξ ∈ E then h ((r : ℂ) * ξ) else ∞) =
        fun ξ : ℂ ↦ if ξ ∈ E then g_r ξ else ∞ := by
      funext ξ; by_cases hξ : ξ ∈ E
      · dsimp [g_r]; split_ifs with hs
        · rfl
        · exact absurd hξ.1 hs
      · split_ifs; rfl
    rw [hfun_eq]
    exact Measurable.ite hE hm_S measurable_const
  have heq : (fun ξ : ℂ ↦
        @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _) (radialLimit h ξ) ∞) =
      fun ξ : ℂ ↦ if ξ ∈ E then radialLimit h ξ else ∞ := by
    ext ξ; by_cases hξ : ξ ∈ E
    · have hs : ξ ∈ unitCircleSet := hξ.1
      split_ifs; rfl
    · by_cases hs : ξ ∈ unitCircleSet
      · have hnot : ¬ ∃ v, HasRadialLimitAt h ξ v := fun hv ↦ hξ ⟨hs, hv⟩
        split_ifs
        rw [radialLimit_def]; split_ifs; rfl
      · split_ifs; rfl
  rw [heq]
  refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ E
  · simp only [hξ, ↓reduceIte]
    have hlim := hasRadialLimitAt_radialLimit hξ.2
    refine hlim.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    · change 1 - 1 / ((n : ℝ) + 2) < 1
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  · simp [hξ]

/-- **Pommerenke's measurability theorem (Borel preimages)**: for every Borel set
`A : Set (OnePoint ℂ)` and continuous `h : ball 0 1 → OnePoint ℂ`,
`{ξ ∈ unitCircleSet | ∃ v ∈ A, HasRadialLimitAt h ξ v}` is Borel measurable. -/
theorem measurableSet_radialLimit_preimage {h : ℂ → OnePoint ℂ}
    (hh : ContinuousOn h (ball (0 : ℂ) 1)) {A : Set (OnePoint ℂ)} (hA : MeasurableSet A) :
    MeasurableSet {ξ ∈ unitCircleSet | ∃ v ∈ A, HasRadialLimitAt h ξ v} := by
  have heq : {ξ ∈ unitCircleSet | ∃ v ∈ A, HasRadialLimitAt h ξ v} =
      {ξ ∈ unitCircleSet | ∃ v, HasRadialLimitAt h ξ v} ∩
        (fun ξ ↦ @ite _ (ξ ∈ unitCircleSet) (Classical.propDecidable _)
          (radialLimit h ξ) ∞) ⁻¹' A := by
    ext ξ; simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hξS, v, hvA, hv⟩
      refine ⟨⟨hξS, v, hv⟩, ?_⟩
      split_ifs
      rwa [hv.radialLimit_eq]
    · rintro ⟨⟨hξS, v, hv⟩, hmem⟩
      split_ifs at hmem
      rw [hv.radialLimit_eq] at hmem
      exact ⟨hξS, v, hmem, hv⟩
  rw [heq]
  exact (measurableSet_hasRadialLimitAt hh).inter ((measurable_radialLimit hh) hA)

end Complex
