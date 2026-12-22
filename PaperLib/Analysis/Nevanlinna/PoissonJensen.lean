module

public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.Analysis.Meromorphic.Divisor
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Poisson–Jensen Formula and Blaschke Circle-Average Estimates

This module develops Blaschke factors on disks of arbitrary radius `R > 0`, establishes the full
undifferentiated and differentiated Poisson–Jensen formulas for meromorphic functions on closed
disks, and proves the quantitative circle-average estimates used in Nevanlinna value distribution
theory (including the logarithmic derivative lemma and subnormal shift estimates).

## Main declarations

* `ValueDistribution.blaschkeFactor`: the Blaschke factor
  `R * (z - a) / (R ^ 2 - starRingEnd ℂ a * z)` on the disk of radius `R`.
* `ValueDistribution.denom_blaschkeFactor_ne_zero`, `ValueDistribution.analyticAt_blaschkeFactor`,
  `ValueDistribution.blaschkeFactor_ne_zero`,
  `ValueDistribution.norm_blaschkeFactor_eq_one_of_mem_sphere`,
  `ValueDistribution.norm_blaschkeFactor_le_one_of_mem_closedBall`,
  `ValueDistribution.deriv_div_blaschkeFactor`: analyticity, modulus, and logarithmic derivative
  of `ValueDistribution.blaschkeFactor`.
* `ValueDistribution.exists_radius_no_divisor_on_sphere`: every open radial interval `(r₁, r₂)`
  with `0 < r₁ < r₂` contains a radius `R` whose circle avoids the zeros and poles of a
  meromorphic function.
* `ValueDistribution.poisson_jensen_formula`: the full Poisson–Jensen identity expressing
  `Real.log ‖f z‖` as the planar Poisson integral of `Real.log ‖f ·‖` plus the divisor-weighted
  Blaschke sum.
* `ValueDistribution.deriv_div_eq_poisson_jensen`: the differentiated Poisson–Jensen formula for
  the logarithmic derivative `deriv f z / f z`.
* `ValueDistribution.circleAverage_inv_norm_sub_sq`: exact circle average of `‖a - z‖⁻¹ ^ 2`
  for `0 < r < ‖a‖`.
* `ValueDistribution.circleAverage_neg_log_norm_blaschkeFactor`,
  `ValueDistribution.circleAverage_neg_log_norm_blaschkeFactor_shift_le`: exact and shifted upper
  bounds for the circle average of `-Real.log ‖blaschkeFactor R a ·‖`.
* `ValueDistribution.circleAverage_abs_log_norm_eq`: identity expressing the circle average of
  `|Real.log ‖f ζ‖|` as `proximity f ⊤ R + proximity f 0 R`.

## References

* Rui-Chun Chen, Zhi-Tao Wen, *Difference "abc" theorem for entire functions and Difference
  analogue of truncated version of Nevanlinna second main theorem*, arXiv:2405.06317 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter InnerProductSpace MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ComplexConjugate

namespace ValueDistribution

/-! ### Section 1: Blaschke Factors on the Disk of Radius `R` -/

/-- The Blaschke factor on the disk of radius `R` with zero at `a`, given by
`z ↦ R * (z - a) / (R ^ 2 - starRingEnd ℂ a * z)`. -/
noncomputable def blaschkeFactor (R : ℝ) (a z : ℂ) : ℂ :=
  (R : ℂ) * (z - a) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)

/-- Definitional unfolding of `ValueDistribution.blaschkeFactor`. -/
theorem blaschkeFactor_def (R : ℝ) (a z : ℂ) :
    blaschkeFactor R a z = (R : ℂ) * (z - a) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) := by
  rw [blaschkeFactor]

@[simp, grind =]
theorem blaschkeFactor_self (R : ℝ) (a : ℂ) : blaschkeFactor R a a = 0 := by
  simp [blaschkeFactor_def]

@[simp, grind =]
theorem blaschkeFactor_zero_radius (a z : ℂ) : blaschkeFactor 0 a z = 0 := by
  simp [blaschkeFactor_def]

/-- Evaluating `blaschkeFactor R 0 z` when `R ≠ 0` gives `z / R`. -/
theorem blaschkeFactor_zero_left {R : ℝ} (hR : R ≠ 0) (z : ℂ) :
    blaschkeFactor R 0 z = z / (R : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  simp only [blaschkeFactor_def, sub_zero, map_zero, zero_mul]
  field_simp [hRc]

/-- Evaluating `blaschkeFactor R a 0` when `R ≠ 0` gives `-a / R`. -/
theorem blaschkeFactor_apply_zero {R : ℝ} (hR : R ≠ 0) (a : ℂ) :
    blaschkeFactor R a 0 = -a / (R : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  simp only [blaschkeFactor_def, zero_sub, mul_zero, sub_zero]
  field_simp [hRc]

/-- The denominator `R ^ 2 - starRingEnd ℂ a * z` of a Blaschke factor on the disk of radius `R`
is nonzero whenever `0 < R`, `‖a‖ < R`, and `‖z‖ ≤ R`. -/
theorem denom_blaschkeFactor_ne_zero {R : ℝ} {a z : ℂ}
    (hR : 0 < R) (ha : ‖a‖ < R) (hz : ‖z‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ a * z ≠ 0 := by
  intro h0
  have heq : ‖(R : ℂ) ^ 2‖ = ‖starRingEnd ℂ a * z‖ := by
    rw [sub_eq_zero.mp h0]
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at heq
  have hlt : ‖a‖ * ‖z‖ < R ^ 2 := calc
    ‖a‖ * ‖z‖ ≤ ‖a‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
    _ < R * R := mul_lt_mul_of_pos_right ha hR
    _ = R ^ 2 := (sq R).symm
  linarith

/-- For `0 < R`, `‖a‖ < R`, and `‖z‖ ≤ R`, the Blaschke factor `blaschkeFactor R a` is analytic
at `z`. -/
theorem analyticAt_blaschkeFactor {R : ℝ} {a z : ℂ}
    (hR : 0 < R) (ha : ‖a‖ < R) (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (blaschkeFactor R a) z := by
  have hfun : blaschkeFactor R a =
      fun w ↦ (R : ℂ) * (w - a) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) :=
    funext (blaschkeFactor_def R a)
  rw [hfun]
  exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (denom_blaschkeFactor_ne_zero hR ha hz)

/-- For `0 < R`, `‖a‖ < R`, `‖z‖ ≤ R`, and `z ≠ a`, the Blaschke factor `blaschkeFactor R a z`
is nonzero. -/
theorem blaschkeFactor_ne_zero {R : ℝ} {a z : ℂ}
    (hR : 0 < R) (ha : ‖a‖ < R) (hz : ‖z‖ ≤ R) (hza : z ≠ a) :
    blaschkeFactor R a z ≠ 0 := by
  rw [blaschkeFactor_def]
  exact div_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hza))
    (denom_blaschkeFactor_ne_zero hR ha hz)

private lemma norm_denom_blaschkeFactor_sq_sub_norm_num_sq (R : ℝ) (a z : ℂ) :
    ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ^ 2 - ‖(R : ℂ) * (z - a)‖ ^ 2 =
      (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * conj w).re := fun w ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have ha_sq : a * conj a = (‖a‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hz_sq : z * conj z = (‖z‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hsq, hsq, ← Complex.sub_re]
  have halg : ((R : ℂ) ^ 2 - conj a * z) * conj ((R : ℂ) ^ 2 - conj a * z) -
      (R : ℂ) * (z - a) * conj ((R : ℂ) * (z - a)) =
      (((R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
    simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
    linear_combination (z * conj z - (R : ℂ) ^ 2) * ha_sq +
      ((‖a‖ : ℂ) ^ 2 - (R : ℂ) ^ 2) * hz_sq
  rw [halg, Complex.ofReal_re]

/-- On the boundary circle `‖z‖ = R`, a Blaschke factor with zero `‖a‖ < R` has modulus `1`. -/
theorem norm_blaschkeFactor_eq_one_of_mem_sphere {R : ℝ} {a z : ℂ}
    (hR : 0 < R) (ha : ‖a‖ < R) (hz : ‖z‖ = R) :
    ‖blaschkeFactor R a z‖ = 1 := by
  have hden := denom_blaschkeFactor_ne_zero hR ha hz.le
  rw [blaschkeFactor_def, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hid := norm_denom_blaschkeFactor_sq_sub_norm_num_sq R a z
  rw [hz, sub_self, mul_zero, sub_eq_zero] at hid
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm

/-- On the closed disk `‖z‖ ≤ R`, a Blaschke factor with zero `‖a‖ < R` has modulus at most `1`. -/
theorem norm_blaschkeFactor_le_one_of_mem_closedBall {R : ℝ} {a z : ℂ}
    (hR : 0 < R) (ha : ‖a‖ < R) (hz : ‖z‖ ≤ R) :
    ‖blaschkeFactor R a z‖ ≤ 1 := by
  have hden_pos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ :=
    norm_pos_iff.mpr (denom_blaschkeFactor_ne_zero hR ha hz)
  rw [blaschkeFactor_def, norm_div, div_le_one hden_pos]
  have hid := norm_denom_blaschkeFactor_sq_sub_norm_num_sq R a z
  have hnonneg : 0 ≤ (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  have hsq : ‖(R : ℂ) * (z - a)‖ ^ 2 ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ^ 2 := by linarith
  nlinarith [norm_nonneg ((R : ℂ) * (z - a)), norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)]

/-- Explicit formula for the logarithmic derivative of a Blaschke factor on the closed disk of
radius `R` away from its zero `a`. -/
theorem deriv_div_blaschkeFactor {R : ℝ} {a z : ℂ}
    (hR : 0 < R) (ha : ‖a‖ < R) (hz : ‖z‖ ≤ R) (hza : z ≠ a) :
    deriv (blaschkeFactor R a) z / blaschkeFactor R a z =
      (z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) := by
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ a * z ≠ 0 :=
    denom_blaschkeFactor_ne_zero hR ha hz
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hnum_d : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * (w - a)) (R : ℂ) z := by
    simpa using ((hasDerivAt_id z).sub_const a).const_mul (R : ℂ)
  have hden_d : HasDerivAt (fun w : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ a * w)
      (-starRingEnd ℂ a) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ a * w) (starRingEnd ℂ a * 1) z :=
      (hasDerivAt_id z).const_mul (starRingEnd ℂ a)
    simpa using (hasDerivAt_const z ((R : ℂ) ^ 2)).fun_sub h1
  have hbf_d : HasDerivAt (blaschkeFactor R a)
      (((R : ℂ) * ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) -
        (R : ℂ) * (z - a) * (-starRingEnd ℂ a)) /
        ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) ^ 2) z := by
    have hfun : blaschkeFactor R a =
        fun w ↦ (R : ℂ) * (w - a) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) :=
      funext (blaschkeFactor_def R a)
    rw [hfun]
    exact hnum_d.div hden_d hden_ne
  rw [hbf_d.deriv, blaschkeFactor_def]
  field_simp [hden_ne, hRc, hza']
  ring

/-! ### Section 2: Radius Avoidance Lemma -/

/-- Every open radial interval `(r₁, r₂)` with `0 < r₁ < r₂` contains a radius `R` such that the
global divisor of a meromorphic function `f : ℂ → ℂ` vanishes identically on `sphere 0 R`. -/
theorem exists_radius_no_divisor_on_sphere {f : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hf : Meromorphic f) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ R ∈ Set.Ioo r₁ r₂, ∀ z ∈ Metric.sphere (0 : ℂ) R,
      MeromorphicOn.divisor f Set.univ z = 0 := by
  set D := MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) r₂)
  have hfin : ((fun z : ℂ ↦ ‖z‖) '' D.support).Finite :=
    (D.finiteSupport (isCompact_closedBall 0 r₂)).image _
  have hinf : (Set.Ioo r₁ r₂ \ ((fun z : ℂ ↦ ‖z‖) '' D.support)).Infinite :=
    (Set.Ioo_infinite hr₁₂).sdiff hfin
  obtain ⟨R, hR_Ioo, hR_notMem⟩ := hinf.nonempty
  refine ⟨R, hR_Ioo, fun z hz ↦ ?_⟩
  have hR_pos : 0 < R := hr₁.trans hR_Ioo.1
  have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) r₂ := by
    rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
    exact hR_Ioo.2.le
  have hDz : D z = 0 := by
    by_contra hne
    exact hR_notMem ⟨z, hne, hz_norm⟩
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ z)]
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz_cb] at hDz
  exact hDz

/-! ### Section 3: Full and Differentiated Poisson–Jensen Formulas -/

private lemma extract_blaschke_factorization {f : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hR : 0 < R)
    (hf : MeromorphicOn f (Metric.closedBall 0 R))
    (hntop : ∀ u ∈ Metric.closedBall 0 R, meromorphicOrderAt f u ≠ ⊤)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      MeromorphicOn.divisor f (Metric.closedBall 0 R) ζ = 0)
    (hz : z ∈ Metric.ball (0 : ℂ) R)
    (hfz : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0) :
    let D := MeromorphicOn.divisor f (Metric.closedBall 0 R)
    ∃ (S : Finset ℂ) (h : ℂ → ℂ),
      (∀ a, a ∈ S ↔ a ∈ D.support) ∧
      (∀ a ∈ S, ‖a‖ < R) ∧
      z ∉ S ∧
      AnalyticOnNhd ℂ h (Metric.closedBall 0 R) ∧
      (∀ w ∈ Metric.closedBall 0 R, h w ≠ 0) ∧
      (f =ᶠ[codiscreteWithin (Metric.closedBall 0 R)]
        fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w) ∧
      (f =ᶠ[𝓝 z] fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w) := by
  intro D
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 R)
  set S : Finset ℂ := hD_fin.toFinset
  have hS_iff : ∀ a, a ∈ S ↔ a ∈ D.support := fun a ↦ hD_fin.mem_toFinset
  have hS_ball : ∀ a ∈ S, ‖a‖ < R := by
    intro a ha
    have ha_supp : a ∈ D.support := (hS_iff a).mp ha
    have ha_cb : a ∈ Metric.closedBall (0 : ℂ) R := D.supportWithinDomain ha_supp
    have ha_le : ‖a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using ha_cb
    refine lt_of_le_of_ne ha_le fun heq ↦ ?_
    have ha_sph : a ∈ Metric.sphere (0 : ℂ) R := by
      simpa [Metric.mem_sphere, dist_zero_right] using heq
    exact ha_supp (hsph a ha_sph)
  have hz_notMem : z ∉ S := by
    rw [hS_iff, Function.mem_support, not_not]
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz
    rw [MeromorphicOn.divisor_apply hf hz_cb,
      hfz.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfz0, WithTop.untop₀_zero]
  obtain ⟨g, h₁g, h₂g, h₃g⟩ :=
    hf.extract_zeros_poles (fun u ↦ hntop u.val u.property) hD_fin
  let h : ℂ → ℂ := fun w ↦
    (∏ a ∈ S, (((R : ℂ) ^ 2 - starRingEnd ℂ a * w) / (R : ℂ)) ^ D a) * g w
  have hq_ne : ∀ a ∈ S, ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) / (R : ℂ) ≠ 0 := by
    intro a ha w hw
    have hw_le : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact div_ne_zero (denom_blaschkeFactor_ne_zero hR (hS_ball a ha) hw_le)
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have h₁h : AnalyticOnNhd ℂ h (Metric.closedBall 0 R) := by
    intro w hw
    refine (Finset.analyticAt_fun_prod S fun a ha ↦ ?_).mul (h₁g w hw)
    have hq_an : AnalyticAt ℂ
        (fun u : ℂ ↦ ((R : ℂ) ^ 2 - starRingEnd ℂ a * u) / (R : ℂ)) w :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div
        analyticAt_const (Complex.ofReal_ne_zero.mpr hR.ne')
    exact hq_an.fun_zpow (hq_ne a ha w hw)
  have h₂h : ∀ w ∈ Metric.closedBall (0 : ℂ) R, h w ≠ 0 := by
    intro w hw
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_) (h₂g ⟨w, hw⟩)
    exact zpow_ne_zero _ (hq_ne a ha w hw)
  have hfac_eq : ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      (Function.factorizedRational D • g) w = (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w := by
    intro w hw
    have hw_le : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hmul_sub : (fun u : ℂ ↦ (· - u) ^ D u).mulSupport ⊆ S := by
      intro u hu
      rw [Finset.mem_coe, hS_iff]
      change u ∈ Function.support (D : ℂ → ℤ)
      rwa [← Function.FactorizedRational.mulSupport]
    rw [Pi.smul_apply', smul_eq_mul, Function.factorizedRational,
      finprod_eq_prod_of_mulSupport_subset _ hmul_sub, Finset.prod_apply]
    dsimp only [h]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp only [Pi.pow_apply, ← mul_zpow]
    congr 1
    have hden := denom_blaschkeFactor_ne_zero hR (hS_ball a ha) hw_le
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [blaschkeFactor_def, div_mul_div_comm, eq_div_iff (mul_ne_zero hden hRc)]
    ring
  have h₃h : f =ᶠ[codiscreteWithin (Metric.closedBall 0 R)]
      fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w := by
    filter_upwards [h₃g, self_mem_codiscreteWithin (Metric.closedBall 0 R)] with w hw hwc
    rw [hw, hfac_eq w hwc]
  have hB_an : AnalyticAt ℂ (fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w) z := by
    have hz_le : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    refine (Finset.analyticAt_fun_prod S fun a ha ↦ ?_).mul
      (h₁h z (Metric.ball_subset_closedBall hz))
    have hza : z ≠ a := fun heq ↦ hz_notMem (heq ▸ ha)
    exact (analyticAt_blaschkeFactor hR (hS_ball a ha) hz_le).fun_zpow
      (blaschkeFactor_ne_zero hR (hS_ball a ha) hz_le hza)
  have hnhdsNE : f =ᶠ[𝓝[≠] z] fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w := by
    have hball : f =ᶠ[codiscreteWithin (Metric.ball 0 R)]
        fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w :=
      h₃h.filter_mono (codiscreteWithin_mono Metric.ball_subset_closedBall)
    have hwithin : f =ᶠ[𝓝[Metric.ball 0 R \ {z}] z]
        fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w :=
      hball.filter_mono (nhdsWithin_le_codiscreteWithin hz)
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at hwithin ⊢
    filter_upwards [hwithin, Metric.isOpen_ball.mem_nhds hz] with w hw hwb hne
    exact hw ⟨hwb, hne⟩
  have hval_z : f z = (∏ a ∈ S, blaschkeFactor R a z ^ D a) * h z :=
    tendsto_nhds_unique (hfz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hB_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hnhdsNE.symm)
  have hnhds : f =ᶠ[𝓝 z] fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w := by
    rw [Filter.EventuallyEq, ← nhdsNE_sup_pure, Filter.eventually_sup]
    exact ⟨hnhdsNE, hval_z⟩
  exact ⟨S, h, hS_iff, hS_ball, hz_notMem, h₁h, h₂h, h₃h, hnhds⟩

private lemma log_norm_eq_codiscrete_sphere_of_blaschke {f h : ℂ → ℂ} {R : ℝ}
    {S : Finset ℂ} {D : ℂ → ℤ}
    (hR : 0 < R) (hS_ball : ∀ a ∈ S, ‖a‖ < R)
    (h₃h : f =ᶠ[codiscreteWithin (Metric.closedBall 0 R)]
      fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w) :
    (fun ζ : ℂ ↦ Real.log ‖h ζ‖) =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |R|)]
      fun ζ : ℂ ↦ Real.log ‖f ζ‖ := by
  rw [abs_of_pos hR]
  filter_upwards [codiscreteWithin_mono Metric.sphere_subset_closedBall h₃h,
    self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) R)] with ζ hζ hζ_sph
  have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph
  have hB_norm : ‖∏ a ∈ S, blaschkeFactor R a ζ ^ D a‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun a ha ↦ ?_
    rw [norm_zpow, norm_blaschkeFactor_eq_one_of_mem_sphere hR (hS_ball a ha) hζ_norm, one_zpow]
  rw [hζ, norm_mul, hB_norm, one_mul]

private lemma deriv_div_eq_circleAverage_herglotz {h : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hR : 0 < R)
    (h₁h : AnalyticOnNhd ℂ h (Metric.closedBall 0 R))
    (h₂h : ∀ w ∈ Metric.closedBall 0 R, h w ≠ 0)
    (hz : z ∈ Metric.ball (0 : ℂ) R) :
    deriv h z / h z =
      circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (Real.log ‖h ζ‖ : ℂ)) 0 R := by
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz
  have hlog_h_cont : ContinuousOn (fun ζ : ℂ ↦ Real.log ‖h ζ‖) (Metric.sphere (0 : ℂ) |R|) := by
    rw [abs_of_pos hR]
    exact ((h₁h.mono Metric.sphere_subset_closedBall).continuousOn.norm).log fun ζ hζ ↦
      norm_ne_zero_iff.mpr (h₂h ζ (Metric.sphere_subset_closedBall hζ))
  have hlog_h_int : CircleIntegrable (fun ζ : ℂ ↦ Real.log ‖h ζ‖) 0 R :=
    hlog_h_cont.circleIntegrable'
  have hlog_hc_int : CircleIntegrable (fun ζ : ℂ ↦ (Real.log ‖h ζ‖ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hlog_h_int ⊢
    exact Complex.ofRealCLM.integrable_comp hlog_h_int
  let H : ℂ → ℂ := fun w ↦
    circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (Real.log ‖h ζ‖ : ℂ)) 0 R
  have hH_re : ∀ w ∈ Metric.ball (0 : ℂ) R, (H w).re = Real.log ‖h w‖ := by
    intro w hw
    have hw_not_sph : w ∉ Metric.sphere (0 : ℂ) |R| := by
      rw [abs_of_pos hR]
      exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hw
    have hharm : HarmonicOnNhd (fun u ↦ Real.log ‖h u‖) (Metric.closedBall 0 R) :=
      fun u hu ↦ (h₁h u hu).harmonicAt_log_norm (h₂h u hu)
    rw [re_circleAverage_herglotzRieszKernel_smul hlog_h_int hw_not_sph,
      hharm.circleAverage_re_herglotzRieszKernel_smul hw]
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) R) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul hlog_hc_int).mono fun _ hw ↦ by
      rw [Set.mem_compl_iff, abs_of_pos hR]
      exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hw
  let ψ : ℂ → ℂ := fun w ↦ Complex.exp (H w) / h w
  have hψ_norm : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖ψ w‖ = 1 := fun w hw ↦ by
    have hhw_pos : 0 < ‖h w‖ := norm_pos_iff.mpr (h₂h w (Metric.ball_subset_closedBall hw))
    rw [show ψ w = Complex.exp (H w) / h w from rfl, norm_div, Complex.norm_exp,
      hH_re w hw, Real.exp_log hhw_pos, div_self hhw_pos.ne']
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) R) :=
    hH_diff.cexp.div (h₁h.mono Metric.ball_subset_closedBall).differentiableOn
      fun w hw ↦ h₂h w (Metric.ball_subset_closedBall hw)
  have hψ_const : Set.EqOn ψ (Function.const ℂ (ψ z)) (Metric.ball (0 : ℂ) R) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) R).isPreconnected Metric.isOpen_ball hψ_diff hz
      (fun w hw ↦ by simp [hψ_norm w hw, hψ_norm z hz])
  have hψ_deriv_zero : deriv ψ z = 0 := by
    have hev : ψ =ᶠ[𝓝 z] fun _ ↦ ψ z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hψ_const hw
    rw [hev.deriv_eq, deriv_const]
  have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR]
    exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz
  have hH_deriv : HasDerivAt H
      (circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) • (Real.log ‖h ζ‖ : ℂ)) 0 R) z :=
    hasDerivAt_circleAverage_herglotzRieszKernel_smul hlog_hc_int hz_not_sph
  have hdψ : HasDerivAt ψ
      ((Complex.exp (H z) * deriv H z * h z - Complex.exp (H z) * deriv h z) / h z ^ 2) z :=
    (hH_deriv.differentiableAt.hasDerivAt.cexp).div (h₁h z hz_cb).differentiableAt.hasDerivAt
      (h₂h z hz_cb)
  have hnum0 : Complex.exp (H z) * (deriv H z * h z - deriv h z) = 0 := by
    have h0 := (div_eq_zero_iff.mp (hdψ.deriv.symm.trans hψ_deriv_zero)).resolve_right
      (pow_ne_zero 2 (h₂h z hz_cb))
    linear_combination h0
  have hsub : deriv H z * h z - deriv h z = 0 :=
    (mul_eq_zero.mp hnum0).resolve_left (Complex.exp_ne_zero _)
  have hH_eq : deriv h z / h z = deriv H z := by
    rw [div_eq_iff (h₂h z hz_cb)]
    linear_combination -hsub
  simpa only [smul_eq_mul] using hH_eq.trans hH_deriv.deriv

/-- **Full Poisson–Jensen Formula**: for a function `f : ℂ → ℂ` meromorphic on `closedBall 0 R`
(`0 < R`) with nowhere-infinite order and no zeros or poles on `sphere 0 R`, and any interior
point `z ∈ ball 0 R` at which `f` is analytic and nonzero, `Real.log ‖f z‖` equals the planar
Poisson integral of `Real.log ‖f ·‖` on `sphere 0 R` plus the divisor-weighted sum of
`Real.log ‖blaschkeFactor R a z‖` over `a ∈ ball 0 R`. -/
theorem poisson_jensen_formula {f : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hR : 0 < R)
    (hf : MeromorphicOn f (Metric.closedBall 0 R))
    (hntop : ∀ u ∈ Metric.closedBall 0 R, meromorphicOrderAt f u ≠ ⊤)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      MeromorphicOn.divisor f (Metric.closedBall 0 R) ζ = 0)
    (hz : z ∈ Metric.ball (0 : ℂ) R)
    (hfz : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0) :
    Real.log ‖f z‖ =
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z +
        ∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
          (MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℝ) *
            Real.log ‖blaschkeFactor R a z‖ := by
  classical
  let D := MeromorphicOn.divisor f (Metric.closedBall 0 R)
  obtain ⟨S, h, hS_iff, hS_ball, hz_notMem, h₁h, h₂h, h₃h, hnhds⟩ :=
    extract_blaschke_factorization hR hf hntop hsph hz hfz hfz0
  have hz_le : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz
  have hval : f z = (∏ a ∈ S, blaschkeFactor R a z ^ D a) * h z := hnhds.eq_of_nhds
  have hbf_ne : ∀ a ∈ S, ‖blaschkeFactor R a z ^ D a‖ ≠ 0 := fun a ha ↦
    norm_ne_zero_iff.mpr (zpow_ne_zero _
      (blaschkeFactor_ne_zero hR (hS_ball a ha) hz_le fun heq ↦ hz_notMem (heq ▸ ha)))
  have hlog_fz : Real.log ‖f z‖ =
      Real.log ‖h z‖ + ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖ := by
    rw [hval, norm_mul, Real.log_mul
        (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun a ha ↦
          norm_ne_zero_iff.mp (hbf_ne a ha)))
        (norm_ne_zero_iff.mpr (h₂h z hz_cb)),
      norm_prod, Real.log_prod hbf_ne, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_zpow, Real.log_zpow]
  have hlog_hz : Real.log ‖h z‖ =
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z := by
    have hharm : HarmonicOnNhd (fun w ↦ Real.log ‖h w‖) (Metric.closedBall 0 R) :=
      fun w hw ↦ (h₁h w hw).harmonicAt_log_norm (h₂h w hw)
    rw [← hharm.circleAverage_poissonKernel_smul hz, TauCeti.planarPoissonIntegral_def]
    refine circleAverage_congr_codiscreteWithin ?_ hR.ne'
    filter_upwards [log_norm_eq_codiscrete_sphere_of_blaschke hR hS_ball h₃h] with ζ hζ
    change poissonKernel 0 z ζ * Real.log ‖h ζ‖ = poissonKernel 0 z ζ * Real.log ‖f ζ‖
    rw [hζ]
  have hsum_eq : ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖ =
      ∑ᶠ a ∈ Metric.ball (0 : ℂ) R, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖ := by
    symm
    refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
      (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
    simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
    exact (hS_iff a).mpr ha.2.1
  rw [hlog_fz, hlog_hz, hsum_eq]

/-- **Differentiated Poisson–Jensen Formula**: under the hypotheses of `poisson_jensen_formula`,
the logarithmic derivative `deriv f z / f z` equals the differentiated Herglotz–Riesz circle
average of `Real.log ‖f ·‖` plus the divisor-weighted sum of the logarithmic derivatives of the
Blaschke factors `blaschkeFactor R a` at `z`. -/
theorem deriv_div_eq_poisson_jensen {f : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (hR : 0 < R)
    (hf : MeromorphicOn f (Metric.closedBall 0 R))
    (hntop : ∀ u ∈ Metric.closedBall 0 R, meromorphicOrderAt f u ≠ ⊤)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      MeromorphicOn.divisor f (Metric.closedBall 0 R) ζ = 0)
    (hz : z ∈ Metric.ball (0 : ℂ) R)
    (hfz : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0) :
    deriv f z / f z =
      circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (Real.log ‖f ζ‖ : ℂ)) 0 R +
        ∑ᶠ a ∈ Metric.ball (0 : ℂ) R,
          (MeromorphicOn.divisor f (Metric.closedBall 0 R) a : ℂ) *
            ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)) := by
  classical
  let D := MeromorphicOn.divisor f (Metric.closedBall 0 R)
  obtain ⟨S, h, hS_iff, hS_ball, hz_notMem, h₁h, h₂h, h₃h, hnhds⟩ :=
    extract_blaschke_factorization hR hf hntop hsph hz hfz hfz0
  have hz_le : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz
  have hlogDeriv_h : deriv h z / h z =
      circleAverage (fun ζ ↦ (2 * ζ / (ζ - z) ^ 2) * (Real.log ‖f ζ‖ : ℂ)) 0 R := by
    rw [deriv_div_eq_circleAverage_herglotz hR h₁h h₂h hz]
    refine circleAverage_congr_codiscreteWithin ?_ hR.ne'
    filter_upwards [log_norm_eq_codiscrete_sphere_of_blaschke hR hS_ball h₃h] with ζ hζ
    rw [hζ]
  have hbf_ne : ∀ a ∈ S, blaschkeFactor R a z ^ D a ≠ 0 := fun a ha ↦
    zpow_ne_zero _ (blaschkeFactor_ne_zero hR (hS_ball a ha) hz_le fun heq ↦ hz_notMem (heq ▸ ha))
  have hbf_an : ∀ a ∈ S, AnalyticAt ℂ (fun w ↦ blaschkeFactor R a w ^ D a) z := fun a ha ↦
    (analyticAt_blaschkeFactor hR (hS_ball a ha) hz_le).fun_zpow
      (blaschkeFactor_ne_zero hR (hS_ball a ha) hz_le fun heq ↦ hz_notMem (heq ▸ ha))
  have hlogDeriv_f : deriv f z / f z =
      logDeriv (fun w ↦ ∏ a ∈ S, blaschkeFactor R a w ^ D a) z + deriv h z / h z := by
    rw [← logDeriv_apply, (logDeriv_congr_nhds hnhds).eq_of_nhds,
      show (fun w ↦ (∏ a ∈ S, blaschkeFactor R a w ^ D a) * h w) =
        (fun w ↦ ∏ a ∈ S, blaschkeFactor R a w ^ D a) * h from rfl,
      logDeriv_mul z (Finset.prod_ne_zero_iff.mpr hbf_ne) (h₂h z hz_cb)
        (Finset.analyticAt_fun_prod S hbf_an).differentiableAt (h₁h z hz_cb).differentiableAt,
      logDeriv_apply h z]
  have hlogDeriv_B : logDeriv (fun w ↦ ∏ a ∈ S, blaschkeFactor R a w ^ D a) z =
      ∑ a ∈ S, (D a : ℂ) *
        ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)) := by
    have hprod_eq : (fun w ↦ ∏ a ∈ S, blaschkeFactor R a w ^ D a) =
        ∏ a ∈ S, fun w ↦ blaschkeFactor R a w ^ D a := by
      ext w
      simp [Finset.prod_apply]
    rw [hprod_eq, logDeriv_prod (s := S) (f := fun a w ↦ blaschkeFactor R a w ^ D a)
      hbf_ne (fun a ha ↦ (hbf_an a ha).differentiableAt)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hza : z ≠ a := fun heq ↦ hz_notMem (heq ▸ ha)
    rw [logDeriv_fun_zpow (analyticAt_blaschkeFactor hR (hS_ball a ha) hz_le).differentiableAt
      (D a), logDeriv_apply, deriv_div_blaschkeFactor hR (hS_ball a ha) hz_le hza]
  have hsum_eq :
      ∑ a ∈ S, (D a : ℂ) *
        ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)) =
      ∑ᶠ a ∈ Metric.ball (0 : ℂ) R, (D a : ℂ) *
        ((z - a)⁻¹ + starRingEnd ℂ a / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)) := by
    symm
    refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
      (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
    simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
    exact (hS_iff a).mpr ha.2.1
  rw [hlogDeriv_f, hlogDeriv_h, hlogDeriv_B, hsum_eq, add_comm]

/-! ### Section 4: Key Circle-Average Estimates -/

/-- Exact circle average of `z ↦ ‖a - z‖⁻¹ ^ 2` over the circle of radius `r > 0` when
`r < ‖a‖`. -/
theorem circleAverage_inv_norm_sub_sq {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : r < ‖a‖) :
    circleAverage (fun z ↦ ‖a - z‖⁻¹ ^ 2) 0 r = (‖a‖ ^ 2 - r ^ 2)⁻¹ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hr.trans ha)
  have hdiff_pos : 0 < ‖a‖ ^ 2 - r ^ 2 := by nlinarith
  let w₀ : ℂ := (r : ℂ) ^ 2 / starRingEnd ℂ a
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) |r| := by
    rw [mem_ball_zero_iff, abs_of_pos hr]
    simp only [w₀, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_conj]
    rw [div_lt_iff₀ (hr.trans ha)]
    nlinarith
  have hpk : Set.EqOn (poissonKernel 0 w₀)
      (fun z ↦ (‖a‖ ^ 2 - r ^ 2) * ‖a - z‖⁻¹ ^ 2) (Metric.sphere (0 : ℂ) |r|) := by
    intro z hz
    have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hz
    have hconj_ne : starRingEnd ℂ a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha0
    have hzz : z * starRingEnd ℂ z = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
      norm_cast
    have hsub_eq : z - w₀ = z * starRingEnd ℂ (a - z) / starRingEnd ℂ a := by
      dsimp only [w₀]
      rw [map_sub, eq_div_iff hconj_ne, sub_mul, div_mul_cancel₀ _ hconj_ne]
      linear_combination hzz
    have hden_norm : ‖z - w₀‖ ^ 2 = r ^ 2 * ‖a - z‖ ^ 2 / ‖a‖ ^ 2 := by
      rw [hsub_eq, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, hz_norm,
        div_pow, mul_pow]
    have hw₀_norm : ‖w₀‖ ^ 2 = r ^ 4 / ‖a‖ ^ 2 := by
      simp only [w₀, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_conj, div_pow]
      ring
    have haz_ne : ‖a - z‖ ≠ 0 := by
      intro h0
      have haz : a = z := sub_eq_zero.mp (norm_eq_zero.mp h0)
      rw [haz, hz_norm] at ha
      exact lt_irrefl r ha
    change poissonKernel 0 w₀ z = (‖a‖ ^ 2 - r ^ 2) * ‖a - z‖⁻¹ ^ 2
    rw [poissonKernel_def, sub_zero, sub_zero, hz_norm, hw₀_norm, hden_norm, inv_pow]
    field_simp [hr.ne', (hr.trans ha).ne', haz_ne]
  have h1 : (1 : ℝ) = (‖a‖ ^ 2 - r ^ 2) * circleAverage (fun z ↦ ‖a - z‖⁻¹ ^ 2) 0 r := by
    calc (1 : ℝ)
        = circleAverage (poissonKernel 0 w₀) 0 r :=
            (TauCeti.circleAverage_poissonKernel hw₀_ball).symm
      _ = circleAverage (fun z ↦ (‖a‖ ^ 2 - r ^ 2) * ‖a - z‖⁻¹ ^ 2) 0 r :=
          circleAverage_congr_sphere hpk
      _ = (‖a‖ ^ 2 - r ^ 2) * circleAverage (fun z ↦ ‖a - z‖⁻¹ ^ 2) 0 r := by
          simpa only [smul_eq_mul] using circleAverage_fun_smul (a := ‖a‖ ^ 2 - r ^ 2)
            (f := fun z ↦ ‖a - z‖⁻¹ ^ 2) (c := (0 : ℂ)) (R := r)
  rw [eq_inv_of_mul_eq_one_right h1.symm]

private lemma circleAverage_log_norm_sub_const_eq_log_max {r : ℝ} (hr : 0 < r) (b : ℂ) :
    circleAverage (fun z ↦ Real.log ‖z - b‖) 0 r = Real.log (max r ‖b‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    zero_sub, norm_neg, Real.posLog_def, Pi.sup_apply, Pi.zero_apply, inv_mul_eq_div]
  by_cases hle : ‖b‖ ≤ r
  · rw [max_eq_left hle,
      sup_eq_left.mpr (Real.log_nonpos (by positivity) ((div_le_one hr).mpr hle)), add_zero]
  · push Not at hle
    rw [max_eq_right hle.le,
      sup_eq_right.mpr (Real.log_nonneg ((one_le_div hr).mpr hle.le)),
      Real.log_div (by linarith) hr.ne', add_sub_cancel]

private lemma circleAverage_neg_log_norm_blaschkeFactor_shift_eq {r R : ℝ} {c a : ℂ}
    (hr : 0 < r) (hcR : r + ‖c‖ < R) (ha : ‖a‖ < R) :
    circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) 0 r =
      Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖ - Real.log R - Real.log (max r ‖a - c‖) := by
  have hR : 0 < R := by linarith [norm_nonneg c]
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) |r|,
      (R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c) ≠ 0 := by
    intro z hz
    rw [mem_closedBall_zero_iff, abs_of_pos hr] at hz
    have hzc : ‖z + c‖ ≤ R := (norm_add_le z c).trans (by linarith)
    exact denom_blaschkeFactor_ne_zero hR ha hzc
  have hden_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c))
      (Metric.closedBall (0 : ℂ) |r|) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.add analyticOnNhd_const))
  have hcod : (fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) =ᶠ[codiscreteWithin
      (Metric.sphere (0 : ℂ) |r|)]
      fun z ↦ (Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ - Real.log R) -
        Real.log ‖z - (a - c)‖ := by
    filter_upwards [compl_singleton_mem_codiscreteWithin (s := Metric.sphere (0 : ℂ) |r|) (a - c),
      self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with z hz hzs
    have hz_ne : z + c - a ≠ 0 := by
      have hzne : z ≠ a - c := by simpa using hz
      intro h0
      exact hzne (by linear_combination h0)
    have hden_z : (R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c) ≠ 0 :=
      hden_ne z (Metric.sphere_subset_closedBall hzs)
    rw [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.log_div (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr hz_ne)) (norm_ne_zero_iff.mpr hden_z),
      Real.log_mul hR.ne' (norm_ne_zero_iff.mpr hz_ne)]
    have hsub : z + c - a = z - (a - c) := by ring
    rw [hsub]
    ring
  have h1_int : CircleIntegrable
      (fun z ↦ Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖) 0 r :=
    (hden_an.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have h2_int : CircleIntegrable (fun _ : ℂ ↦ Real.log R) 0 r := circleIntegrable_const _ _ _
  have h3_int : CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - (a - c)‖) 0 r :=
    (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
  rw [circleAverage_congr_codiscreteWithin hcod hr.ne',
    circleAverage_fun_sub (f₁ := fun z ↦
      Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ - Real.log R)
      (f₂ := fun z ↦ Real.log ‖z - (a - c)‖) (h1_int.sub h2_int) h3_int,
    circleAverage_fun_sub (f₁ := fun z ↦ Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖)
      (f₂ := fun _ ↦ Real.log R) h1_int h2_int,
    hden_an.circleAverage_log_norm_of_ne_zero hden_ne,
    circleAverage_const, circleAverage_log_norm_sub_const_eq_log_max hr (a - c)]
  simp

/-- Exact circle average of `-Real.log ‖blaschkeFactor R a z‖` over the circle of radius `r`
for `0 < r < R` and `‖a‖ < R`. -/
theorem circleAverage_neg_log_norm_blaschkeFactor {r R : ℝ} {a : ℂ}
    (hr : 0 < r) (hrR : r < R) (ha : ‖a‖ < R) :
    circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r =
      Real.log (R / max r ‖a‖) := by
  have hR : 0 < R := hr.trans hrR
  have h := circleAverage_neg_log_norm_blaschkeFactor_shift_eq (c := 0) hr (by simpa using hrR) ha
  simp only [add_zero, mul_zero, sub_zero, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hR.le, Real.log_pow, Nat.cast_ofNat] at h
  rw [h, Real.log_div hR.ne' (lt_max_of_lt_left hr).ne']
  ring

/-- Upper bound for the shifted circle average of `-Real.log ‖blaschkeFactor R a (z + c)‖`
over the circle of radius `r > 0` whenever `r + ‖c‖ < R` and `‖a‖ < R`. -/
theorem circleAverage_neg_log_norm_blaschkeFactor_shift_le {r R : ℝ} {c a : ℂ}
    (hr : 0 < r) (hcR : r + ‖c‖ < R) (ha : ‖a‖ < R) :
    circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) 0 r ≤
      (R - r + ‖c‖) / r := by
  have hR : 0 < R := by linarith [norm_nonneg c]
  have hc_lt : ‖c‖ < R := by linarith
  have hden_pos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖ :=
    norm_pos_iff.mpr (denom_blaschkeFactor_ne_zero hR ha hc_lt.le)
  have hden_le : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖ ≤ R * (R + ‖c‖) := by
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖
        ≤ ‖(R : ℂ) ^ 2‖ + ‖starRingEnd ℂ a * c‖ := norm_sub_le _ _
      _ = R ^ 2 + ‖a‖ * ‖c‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj]
      _ ≤ R ^ 2 + R * ‖c‖ := by gcongr
      _ = R * (R + ‖c‖) := by ring
  have hR_add_pos : 0 < R + ‖c‖ := by linarith [norm_nonneg c]
  rw [circleAverage_neg_log_norm_blaschkeFactor_shift_eq hr hcR ha]
  calc Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖ - Real.log R - Real.log (max r ‖a - c‖)
      ≤ Real.log (R * (R + ‖c‖)) - Real.log R - Real.log r := by
        gcongr
        exact le_max_left r ‖a - c‖
    _ = Real.log ((R + ‖c‖) / r) := by
        rw [Real.log_mul hR.ne' hR_add_pos.ne', Real.log_div hR_add_pos.ne' hr.ne']
        ring
    _ ≤ (R + ‖c‖) / r - 1 := Real.log_le_sub_one_of_pos (div_pos hR_add_pos hr)
    _ = (R - r + ‖c‖) / r := by field_simp [hr.ne']; ring

/-- For a meromorphic function `f : ℂ → ℂ`, the circle average of `|Real.log ‖f ζ‖|` on any circle
of radius `R` centered at `0` equals `proximity f ⊤ R + proximity f 0 R`. -/
theorem circleAverage_abs_log_norm_eq {f : ℂ → ℂ} {R : ℝ} (hf : Meromorphic f) :
    circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R = proximity f ⊤ R + proximity f 0 R := by
  rw [proximity_top, proximity_zero, ← circleAverage_fun_add]
  · refine circleAverage_congr_sphere fun ζ _ ↦ ?_
    exact Real.abs_log_eq_posLog_add_posLog_inv ‖f ζ‖
  · exact hf.meromorphicOn.circleIntegrable_posLog_norm
  · have hinv : (fun ζ ↦ log⁺ ‖f ζ‖⁻¹) = fun ζ ↦ log⁺ ‖f⁻¹ ζ‖ := by
      ext ζ
      simp
    rw [hinv]
    exact hf.inv.meromorphicOn.circleIntegrable_posLog_norm

end ValueDistribution
