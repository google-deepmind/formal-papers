module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sharp One-Endpoint Wirtinger Inequalities on `H^1(a, b)`

This module establishes the sharp one-endpoint Wirtinger inequality on the one-dimensional Hilbert
Sobolev space `H^1(a, b) = TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` (`a < b`) via a
singularity-free Riccati integration-by-parts identity, together with quarter-wave attainment and
necessity of the endpoint boundary condition.

## Main declarations

* `Sobolev.norm_value_sq_le_wirtinger_of_left_eq_zero`,
  `Sobolev.norm_value_le_wirtinger_of_left_eq_zero`,
  `Sobolev.integral_norm_sq_le_wirtinger_of_left_eq_zero`: sharp Wirtinger inequalities on
  `H^1(a, b)` when the left endpoint trace vanishes (`u(a) = 0`).
* `Sobolev.norm_value_sq_le_wirtinger_of_right_eq_zero`,
  `Sobolev.norm_value_le_wirtinger_of_right_eq_zero`,
  `Sobolev.integral_norm_sq_le_wirtinger_of_right_eq_zero`: symmetric sharp Wirtinger inequalities
  on `H^1(a, b)` when the right endpoint trace vanishes (`u(b) = 0`).
* `Sobolev.exists_wirtinger_quarterWave_eq`: quarter-wave mode
  `sin(π (x - a) / (2 (b - a)))` attaining exact equality in the one-endpoint Wirtinger bound.
* `Sobolev.not_wirtinger_without_endpoint_zero`: failure of the Wirtinger inequality on the
  constant function `u ≡ 1` without an endpoint boundary condition.

## References

* Julia Kalosha, Yevgeniia Yevgenieva, Alexander Zuyev, *Partial Stabilization of an Orbiting
  Satellite Model with a Flexible Attachment*, arXiv:2311.09691 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

namespace Sobolev

open TauCeti

local instance instIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

private lemma norm_sq_eq_integral_Ioo_two {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖f‖ ^ 2 = ∫ x in Ioo a b, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun x _ ↦ ?_)
  simp [sq]

private lemma integral_Ioo_eq_intervalIntegral_of_le {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma wirtinger_riccati_eps {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (h_end : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∨
      W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ‖W1p.value u‖ ^ 2 ≤ 4 * (b - a + ε) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  set Lε : ℝ := b - a + ε
  have hLε : 0 < Lε := by dsimp [Lε]; linarith
  set ω_eps : ℝ := Real.pi / (2 * Lε)
  have hω : 0 < ω_eps := div_pos Real.pi_pos (by positivity)
  let g : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hg_cont : Continuous g :=
    (W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hg_deriv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (W1p.gradient u t) t :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab u
  have hg_ae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g :=
    W1p.value_ae_eq_intervalRepresentativeL hab u
  have hga : g a = W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
    simp only [g, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]
  have hgb : g b = W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
    simp only [g, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]
  have hg2_ac : AbsolutelyContinuousOnInterval (fun x ↦ g x * g x) a b := hg_ac.mul hg_ac
  have hg2_deriv : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun x ↦ g x * g x) (2 * g t * W1p.gradient u t) t := by
    filter_upwards [hg_deriv] with t ht hmem
    exact ((ht hmem).mul (ht hmem)).congr_deriv (by ring)
  have h_ibp_bound : ∀ h : ℝ → ℝ,
      (∀ x ∈ Icc a b, HasDerivAt h (-ω_eps ^ 2 - h x ^ 2) x) → ContinuousOn h (Icc a b) →
      g b * g b * h b - g a * g a * h a = 0 →
      ‖W1p.value u‖ ^ 2 ≤ 4 * Lε ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    intro h hh_deriv hh_cont hboundary
    have hh'_int : IntervalIntegrable (fun t ↦ -ω_eps ^ 2 - h t ^ 2) volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab.le]
      exact continuousOn_const.sub (hh_cont.pow 2)
    have hh_ac : AbsolutelyContinuousOnInterval h a b := by
      have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ h a) a b :=
        (LipschitzWith.const (h a)).lipschitzOnWith.absolutelyContinuousOnInterval
      refine (h0.add (hh'_int.absolutelyContinuousOnInterval_intervalIntegral
        (c := a) left_mem_uIcc)).congr ?_
      rw [uIcc_of_le hab.le]; intro x hx
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hh_deriv t (by
          rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩))
        (hh'_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab.le]; exact hx)))
      simp only [Pi.add_apply, hsub]; ring
    have hh_ae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt h (-ω_eps ^ 2 - h t ^ 2) t :=
      ae_of_all _ fun t ht ↦ hh_deriv t (by
        have hsub : uIoc a b ⊆ uIcc a b := uIoc_subset_uIcc
        rw [uIcc_of_le hab.le] at hsub; exact hsub ht)
    have hibp :=
      AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
        hg2_ac hh_ac hg2_deriv hh_ae
    rw [hboundary] at hibp
    have hdu_int : IntervalIntegrable (fun t ↦ (W1p.gradient u : ℝ → ℝ) t ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
      exact (Lp.memLp (W1p.gradient u)).integrable_sq
    have hgrad_int : IntervalIntegrable (fun t ↦ (W1p.gradient u : ℝ → ℝ) t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
      exact (Lp.memLp (W1p.gradient u)).integrable one_le_two
    have hg_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
      (hg_cont.pow 2).intervalIntegrable a b
    have h1_int :
        IntervalIntegrable (fun t ↦ g t * g t * (-ω_eps ^ 2 - h t ^ 2)) volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab.le]
      exact ContinuousOn.mul (hg_cont.continuousOn.mul hg_cont.continuousOn)
        (continuousOn_const.sub (hh_cont.pow 2))
    have h2_int :
        IntervalIntegrable (fun t ↦ 2 * g t * W1p.gradient u t * h t) volume a b := by
      have hgh : ContinuousOn (fun t ↦ 2 * g t * h t) (uIcc a b) := by
        rw [uIcc_of_le hab.le]
        exact (continuousOn_const.mul hg_cont.continuousOn).mul hh_cont
      have hfun : (fun t ↦ 2 * g t * W1p.gradient u t * h t) =
          fun t ↦ (2 * g t * h t) * W1p.gradient u t := by ext t; ring
      rw [hfun]
      exact hgrad_int.continuousOn_mul hgh
    have hsq_nonneg : 0 ≤ ∫ t in a..b, (W1p.gradient u t - g t * h t) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hsq_eq : (∫ t in a..b, (W1p.gradient u t - g t * h t) ^ 2) =
        (∫ t in a..b, (W1p.gradient u t) ^ 2) - ω_eps ^ 2 * (∫ t in a..b, g t ^ 2) := by
      have hcongr : ∀ t, (W1p.gradient u t - g t * h t) ^ 2 =
          ((W1p.gradient u t) ^ 2 - ω_eps ^ 2 * g t ^ 2) -
            (g t * g t * (-ω_eps ^ 2 - h t ^ 2) +
              2 * g t * W1p.gradient u t * h t) := fun t ↦ by ring
      simp_rw [hcongr]
      rw [intervalIntegral.integral_sub (hdu_int.sub (hg_int.const_mul (ω_eps ^ 2)))
            (h1_int.add h2_int),
        intervalIntegral.integral_sub hdu_int (hg_int.const_mul (ω_eps ^ 2)),
        intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul]
      linarith
    have hgu_norm : ∫ t in a..b, g t ^ 2 = ‖W1p.value u‖ ^ 2 := by
      rw [← integral_Ioo_eq_intervalIntegral_of_le hab.le, norm_sq_eq_integral_Ioo_two]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hg_ae] with t ht hmem
      rw [ht hmem]
    have hdu_norm : ∫ t in a..b, (W1p.gradient u t) ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
      rw [← integral_Ioo_eq_intervalIntegral_of_le hab.le, norm_sq_eq_integral_Ioo_two]
    rw [hgu_norm, hdu_norm] at hsq_eq
    have hdiv : ‖W1p.value u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 / ω_eps ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hω)).2 (by linarith)
    refine hdiv.trans_eq ?_; dsimp [ω_eps]; field_simp [Real.pi_ne_zero, hLε.ne']; ring
  have h_riccati_cot : ∀ (s c : ℝ), s ^ 2 = 1 →
      (∀ x ∈ Icc a b, 0 < ω_eps * (s * (x - c) + ε)) →
      (∀ x ∈ Icc a b, ω_eps * (s * (x - c) + ε) ≤ Real.pi / 2) →
      ∀ x ∈ Icc a b, HasDerivAt
        (fun t ↦ s * ω_eps * (Real.cos (ω_eps * (s * (t - c) + ε)) /
          Real.sin (ω_eps * (s * (t - c) + ε))))
        (-ω_eps ^ 2 - (s * ω_eps * (Real.cos (ω_eps * (s * (x - c) + ε)) /
          Real.sin (ω_eps * (s * (x - c) + ε)))) ^ 2) x := by
    intro s c hs2 hpos hle x hx
    set θ : ℝ → ℝ := fun t ↦ ω_eps * (s * (t - c) + ε)
    have hθ : HasDerivAt θ (ω_eps * s) x := by
      simpa using (((((hasDerivAt_id x).sub_const c).const_mul s).add_const ε).const_mul ω_eps)
    have hsin : 0 < Real.sin (θ x) :=
      Real.sin_pos_of_pos_of_lt_pi (hpos x hx) ((hle x hx).trans_lt (by linarith [Real.pi_pos]))
    have hcos_d : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ x) * (ω_eps * s)) x :=
      (Real.hasDerivAt_cos (θ x)).comp x hθ
    have hsin_d : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ x) * (ω_eps * s)) x :=
      (Real.hasDerivAt_sin (θ x)).comp x hθ
    refine ((hcos_d.div hsin_d hsin.ne').const_mul (s * ω_eps)).congr_deriv ?_
    have hpyth : Real.sin (θ x) ^ 2 + Real.cos (θ x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ x)
    have hsne : Real.sin (θ x) ≠ 0 := hsin.ne'
    have hsne2 : Real.sin (θ x) ^ 2 ≠ 0 := pow_ne_zero 2 hsne
    dsimp [θ]; dsimp [θ] at hsne hsne2 hpyth; field_simp [hsne, hsne2]
    rw [hs2]; ring
  rcases h_end with ha0 | hb0
  · let h : ℝ → ℝ := fun x ↦ 1 * ω_eps * (Real.cos (ω_eps * (1 * (x - a) + ε)) /
        Real.sin (ω_eps * (1 * (x - a) + ε)))
    have hh_deriv : ∀ x ∈ Icc a b, HasDerivAt h (-ω_eps ^ 2 - h x ^ 2) x :=
      h_riccati_cot 1 a (one_pow 2) (fun x hx ↦ mul_pos hω (by linarith [hx.1])) fun x hx ↦ by
        have hle : 1 * (x - a) + ε ≤ Lε := by dsimp [Lε]; linarith [hx.2]
        calc ω_eps * (1 * (x - a) + ε) ≤ ω_eps * Lε := mul_le_mul_of_nonneg_left hle hω.le
          _ = Real.pi / 2 := by dsimp [ω_eps]; field_simp [hLε.ne']
    have hhb : h b = 0 := by
      have harg : ω_eps * (1 * (b - a) + ε) = Real.pi / 2 := by
        dsimp [ω_eps, Lε]; field_simp [hLε.ne']
      dsimp [h]; rw [harg, Real.cos_pi_div_two]; ring
    refine h_ibp_bound h hh_deriv
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt) ?_
    rw [hga, ha0, hhb]; ring
  · let h : ℝ → ℝ := fun x ↦ (-1) * ω_eps * (Real.cos (ω_eps * ((-1) * (x - b) + ε)) /
        Real.sin (ω_eps * ((-1) * (x - b) + ε)))
    have hh_deriv : ∀ x ∈ Icc a b, HasDerivAt h (-ω_eps ^ 2 - h x ^ 2) x :=
      h_riccati_cot (-1) b (by norm_num) (fun x hx ↦ mul_pos hω (by linarith [hx.2]))
        fun x hx ↦ by
          have hle : (-1) * (x - b) + ε ≤ Lε := by dsimp [Lε]; linarith [hx.1]
          calc ω_eps * ((-1) * (x - b) + ε) ≤ ω_eps * Lε := mul_le_mul_of_nonneg_left hle hω.le
            _ = Real.pi / 2 := by dsimp [ω_eps]; field_simp [hLε.ne']
    have hha : h a = 0 := by
      have harg : ω_eps * ((-1) * (a - b) + ε) = Real.pi / 2 := by
        dsimp [ω_eps, Lε]; field_simp [hLε.ne']; ring
      dsimp [h]; rw [harg, Real.cos_pi_div_two]; ring
    refine h_ibp_bound h hh_deriv
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt) ?_
    rw [hgb, hb0, hha]; ring

private lemma wirtinger_of_left_or_right {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (h_end : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∨
      W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    ‖W1p.value u‖ ^ 2 ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hlim_rhs : Tendsto (fun n ↦ 4 * (b - a + ε n) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2)
      atTop (nhds (4 * (b - a + 0) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2)) :=
    (((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).div_const _).mul
      continuous_const).continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim_rhs
  exact ge_of_tendsto' hlim_rhs fun n ↦
    wirtinger_riccati_eps hab u h_end (by dsimp [ε]; positivity)

/-- **Sharp one-endpoint Wirtinger inequality on `H^1(a, b)` (left-clamped endpoint `u(a) = 0`).**
Every `u ∈ H^1(a, b) = W^{1,2}(a, b)` whose continuous representative vanishes at `a` satisfies
`‖u‖_{L²(a, b)}² ≤ (4 (b - a)² / π²) ‖u'‖_{L²(a, b)}²`. -/
theorem norm_value_sq_le_wirtinger_of_left_eq_zero {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (ha : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ‖W1p.value u‖ ^ 2 ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 :=
  wirtinger_of_left_or_right hab u (Or.inl ha)

/-- Norm-level one-endpoint Wirtinger inequality on `H^1(a, b)` for `u(a) = 0`:
`‖u‖_{L²(a, b)} ≤ (2 (b - a) / π) ‖u'‖_{L²(a, b)}`. -/
theorem norm_value_le_wirtinger_of_left_eq_zero {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (ha : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ‖W1p.value u‖ ≤ 2 * (b - a) / Real.pi * ‖W1p.gradient u‖ := by
  have hsq := norm_value_sq_le_wirtinger_of_left_eq_zero hab u ha
  have hL : 0 ≤ 2 * (b - a) / Real.pi := by positivity
  rw [show 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 =
    (2 * (b - a) / Real.pi * ‖W1p.gradient u‖) ^ 2 by ring] at hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hL (norm_nonneg _))] using
    Real.sqrt_le_sqrt hsq

/-- Integral form of the one-endpoint Wirtinger inequality on `H^1(a, b)` for `u(a) = 0`. -/
theorem integral_norm_sq_le_wirtinger_of_left_eq_zero {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (ha : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0) :
    ∫ x in Ioo a b, (W1p.value u x) ^ 2 ≤
      4 * (b - a) ^ 2 / Real.pi ^ 2 * ∫ x in Ioo a b, (W1p.gradient u x) ^ 2 := by
  rw [← norm_sq_eq_integral_Ioo_two, ← norm_sq_eq_integral_Ioo_two]
  exact norm_value_sq_le_wirtinger_of_left_eq_zero hab u ha

/-- **Sharp one-endpoint Wirtinger inequality on `H^1(a, b)` (right-clamped endpoint `u(b) = 0`).**
Every `u ∈ H^1(a, b) = W^{1,2}(a, b)` whose continuous representative vanishes at `b` satisfies
`‖u‖_{L²(a, b)}² ≤ (4 (b - a)² / π²) ‖u'‖_{L²(a, b)}²`. -/
theorem norm_value_sq_le_wirtinger_of_right_eq_zero {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hb : W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    ‖W1p.value u‖ ^ 2 ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 :=
  wirtinger_of_left_or_right hab u (Or.inr hb)

/-- Norm-level one-endpoint Wirtinger inequality on `H^1(a, b)` for `u(b) = 0`:
`‖u‖_{L²(a, b)} ≤ (2 (b - a) / π) ‖u'‖_{L²(a, b)}`. -/
theorem norm_value_le_wirtinger_of_right_eq_zero {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hb : W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    ‖W1p.value u‖ ≤ 2 * (b - a) / Real.pi * ‖W1p.gradient u‖ := by
  have hsq := norm_value_sq_le_wirtinger_of_right_eq_zero hab u hb
  have hL : 0 ≤ 2 * (b - a) / Real.pi := by positivity
  rw [show 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 =
    (2 * (b - a) / Real.pi * ‖W1p.gradient u‖) ^ 2 by ring] at hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hL (norm_nonneg _))] using
    Real.sqrt_le_sqrt hsq

/-- Integral form of the one-endpoint Wirtinger inequality on `H^1(a, b)` for `u(b) = 0`. -/
theorem integral_norm_sq_le_wirtinger_of_right_eq_zero {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hb : W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    ∫ x in Ioo a b, (W1p.value u x) ^ 2 ≤
      4 * (b - a) ^ 2 / Real.pi ^ 2 * ∫ x in Ioo a b, (W1p.gradient u x) ^ 2 := by
  rw [← norm_sq_eq_integral_Ioo_two, ← norm_sq_eq_integral_Ioo_two]
  exact norm_value_sq_le_wirtinger_of_right_eq_zero hab u hb

/-- **Sharpness witness for the one-endpoint Wirtinger constant:** the quarter-wave mode
`φ(x) = sin(π (x - a) / (2 (b - a)))` belongs to `H^1(a, b)`, satisfies `φ(a) = 0` and `φ(b) = 1`,
has `‖u‖_{L²}² = (b - a) / 2`, and attains exact equality in the Wirtinger bound. -/
theorem exists_wirtinger_quarterWave_eq {a b : ℝ} (hab : a < b) :
    ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2, u ≠ 0 ∧
      W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 1 ∧
      ‖W1p.value u‖ ^ 2 = (b - a) / 2 ∧
      ‖W1p.value u‖ ^ 2 = 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  set ω₀ : ℝ := Real.pi / (2 * L)
  have hω₀ : 0 < ω₀ := div_pos Real.pi_pos (by positivity)
  let φ : ℝ → ℝ := fun x ↦ Real.sin (ω₀ * (x - a))
  let φ' : ℝ → ℝ := fun x ↦ ω₀ * Real.cos (ω₀ * (x - a))
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x ↦
    ((Real.hasDerivAt_sin (ω₀ * (x - a))).comp x
      (by simpa using (((hasDerivAt_id x).sub_const a).const_mul ω₀))).congr_deriv (mul_comm _ _)
  have hφ_cd : ContDiff ℝ 1 φ :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hφ_mem : MemLp φ 2 (volume.restrict (Ioo a b)) :=
    hφ_cd.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hφ'_cont : Continuous φ' := continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hφ'_mem : MemLp φ' 2 (volume.restrict (Ioo a b)) :=
    hφ'_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  let Dφ : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' x)
  have hD_apply : ∀ x v, Dφ x v = v * φ' x := fun _ _ ↦ rfl
  have hF : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ φ Dφ := by
    have hline : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ φ φ' 1 :=
      hasWeakLineDerivOn_of_hasLineDerivAt
        (hφ_cd.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioo)
        (hφ'_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
          simpa using (hφ_deriv x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv := hline.smul_direction v
    rw [smul_eq_mul, mul_one] at hv
    refine hv.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul]; rfl
  have hD_mem : MemLp Dφ 2 (volume.restrict (Ioo a b)) := by
    refine hφ'_mem.congr_norm
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
        hφ'_cont).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine le_antisymm (by simpa [hD_apply, Real.norm_eq_abs] using (Dφ x).le_opNorm (1 : ℝ))
      (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
        rw [hD_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm])
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hφ_mem hD_mem hF
  have hrep : W1p.intervalRepresentativeL hab u =
      ⟨fun t : Icc a b ↦ φ t.val, hφ_cd.continuous.continuousOn.domRestrict⟩ := by
    refine (W1p.intervalRepresentativeL_eq_iff hab u _).2 ?_
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact ht
  have ha_val : W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [hrep]; change φ a = 0; simp [φ]
  have hb_val : W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 1 := by
    have harg : ω₀ * (b - a) = Real.pi / 2 := by dsimp [ω₀, L]; field_simp [hL.ne']
    rw [hrep]; change φ b = 1; dsimp [φ]; rw [harg, Real.sin_pi_div_two]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hb_val; simp at hb_val
  have hF_prim : ∀ (s : ℝ) (x : ℝ), HasDerivAt
      (fun t : ℝ ↦ (t - a) / 2 + s * Real.sin (2 * ω₀ * (t - a)) / (4 * ω₀))
      (1 / 2 + s * Real.cos (2 * ω₀ * (x - a)) / 2) x := fun s x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) / 2) (1 / 2) x := by
      simpa using (((hasDerivAt_id x).sub_const a).div_const (2 : ℝ))
    have harg : HasDerivAt (fun t : ℝ ↦ 2 * ω₀ * (t - a)) (2 * ω₀) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul (2 * ω₀))
    refine (h1.add ((((Real.hasDerivAt_sin (2 * ω₀ * (x - a))).comp x harg).const_mul s).div_const
      (4 * ω₀))).congr_deriv ?_
    field_simp [hω₀.ne']; ring
  have h2ωL : 2 * ω₀ * (b - a) = Real.pi := by dsimp [ω₀, L]; field_simp [hL.ne']
  have hint_sin : ∫ x in a..b, φ x ^ 2 = (b - a) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hF_prim (-1) x).congr_deriv (by
        have hc := Real.cos_two_mul (ω₀ * (x - a))
        have hp := Real.sin_sq_add_cos_sq (ω₀ * (x - a))
        rw [show 2 * (ω₀ * (x - a)) = 2 * ω₀ * (x - a) by ring] at hc
        dsimp [φ]; linarith)) ((hφ_cd.continuous.fun_pow 2).intervalIntegrable a b)]
    simp [h2ωL, Real.sin_pi]
  have hint_cos : ∫ x in a..b, Real.cos (ω₀ * (x - a)) ^ 2 = (b - a) / 2 := by
    have hcos_c : Continuous (fun x ↦ Real.cos (ω₀ * (x - a))) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hF_prim 1 x).congr_deriv (by
        have hc := Real.cos_two_mul (ω₀ * (x - a))
        rw [show 2 * (ω₀ * (x - a)) = 2 * ω₀ * (x - a) by ring] at hc; linarith))
      ((hcos_c.fun_pow 2).intervalIntegrable a b)]
    simp [h2ωL, Real.sin_pi]
  have hnorm_u : ‖W1p.value u‖ ^ 2 = (b - a) / 2 := by
    rw [norm_sq_eq_integral_Ioo_two, integral_Ioo_eq_intervalIntegral_of_le hab.le, ← hint_sin]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hab.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hu_val, volume.ae_ne b] with
      t ht hne hm
    rw [ht ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩]
  have hdual : ∀ A : ℝ →L[ℝ] ℝ, (InnerProductSpace.toDual ℝ ℝ).symm A = A 1 := fun A ↦ by
    simpa [RCLike.inner_apply, conj_trivial] using
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ)) (y := A)
  have hnorm_du : ‖W1p.gradient u‖ ^ 2 = ω₀ ^ 2 * ((b - a) / 2) := by
    rw [norm_sq_eq_integral_Ioo_two, integral_Ioo_eq_intervalIntegral_of_le hab.le, ← hint_cos,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hab.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hu_grad, volume.ae_ne b] with
      t ht hne hm
    rw [ht ⟨hm.1, lt_of_le_of_ne hm.2 hne⟩, hdual, hD_apply, one_mul]; dsimp [φ']; ring
  refine ⟨u, hu_ne, ha_val, hb_val, hnorm_u, ?_⟩
  rw [hnorm_u, hnorm_du]; dsimp [ω₀, L]; field_simp [hL.ne', Real.pi_ne_zero]; norm_num

/-- **Necessity of the endpoint boundary condition:** without vanishing at an endpoint, the
Wirtinger inequality fails on the constant class `u ≡ 1` in `H^1(a, b)`. -/
theorem not_wirtinger_without_endpoint_zero {a b : ℝ} (hab : a < b) :
    ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.gradient u = 0 ∧ ‖W1p.value u‖ ^ 2 = b - a ∧
      4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient u‖ ^ 2 < ‖W1p.value u‖ ^ 2 := by
  have hconst : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun _ : ℝ ↦ (1 : ℝ))
      (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) :=
    hasWeakFDerivOn_iff.2 fun v ↦ hasWeakLineDerivOn_of_hasLineDerivAt
        (continuousOn_const.locallyIntegrableOn measurableSet_Ioo)
        (continuousOn_const.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
          simpa using (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt v
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_const (p := 2) (1 : ℝ)) (memLp_const (p := 2) (0 : ℝ →L[ℝ] ℝ)) hconst
  have hg : W1p.gradient u = 0 := by
    apply Lp.ext
    filter_upwards [hu_grad, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx1 hx2
    rw [hx1, map_zero]; exact ((Pi.zero_apply x).symm).trans hx2.symm
  have hv : ‖W1p.value u‖ ^ 2 = b - a := by
    rw [norm_sq_eq_integral_Ioo_two]
    have hint : ∫ x in Ioo a b, (W1p.value u x) ^ 2 = ∫ _ in Ioo a b, (1 : ℝ) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hu_val] with x hx hmem
      rw [hx hmem]; norm_num
    rw [hint, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, mul_one]
  refine ⟨u, hg, hv, ?_⟩
  rw [hg, norm_zero, hv]; linarith [sub_pos.mpr hab]

end Sobolev
