module

public import PaperLib.Analysis.ODE.WeightedRadialRobin.Volterra

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Canonical Regular Shooting Solution for Singular Weighted Radial Sturm–Liouville Equations

This module constructs the canonical regular shooting solution
$w_\lambda(r) = r^\ell y_\lambda(r)$ ($y_\lambda(0) = 1$) of the singular weighted radial
Sturm–Liouville equation
$$w''(r) + \left(\frac{m - 1}{r} + h'(r)\right) w'(r)
  + \left(\lambda - \frac{\ell(\ell + m - 2)}{r^2}\right) w(r) = 0$$
for integer dimension $m \ge 1$, radius $R > 0$, spherical harmonic degree $\ell \in \mathbb{N}$,
spectral parameter $\lambda \in \mathbb{R}$, and weight $h \in C^1([0, R])$. It establishes
$C^1(\mathbb{R}) \cap C^2((0, R])$ regularity, initial conditions at $r = 0$, scalar-multiple
uniqueness among regular solutions on $[0, R]$, and joint continuity in $(\lambda, r)$.

## Main declarations

* `ODE.weightedRadialShoot`, `ODE.weightedRadialShoot_def`, `ODE.weightedRadialShoot_apply`,
  `ODE.contDiff_one_weightedRadialShoot`, `ODE.isWeightedRadialSol_weightedRadialShoot`:
  canonical regular shooting solution $w_\lambda(r) = r^\ell y_\lambda(r)$ and its ODE solution
  property.
* `ODE.weightedRadialShoot_zero_of_zero`, `ODE.deriv_weightedRadialShoot_zero_of_zero`,
  `ODE.hasDerivWithinAt_weightedRadialShoot_zero_of_zero`, `ODE.weightedRadialShoot_zero_of_pos`,
  `ODE.weightedRadialShoot_zero_of_one`, `ODE.deriv_weightedRadialShoot_zero_of_one`,
  `ODE.hasDerivWithinAt_weightedRadialShoot_zero_of_one`: boundary values and derivatives at $0$.
* `ODE.eq_mul_weightedRadialShoot_zero`, `ODE.eq_mul_weightedRadialShoot_zero_of_deriv`,
  `ODE.eq_mul_weightedRadialShoot_zero_of_hasDerivWithinAt`,
  `ODE.exists_eq_mul_weightedRadialShoot_of_pos`, `ODE.eq_mul_weightedRadialShoot_one`:
  scalar-multiple uniqueness of regular radial solutions on $[0, R]$.
* `ODE.continuous_weightedRadialShoot_uncurry`, `ODE.continuous_deriv_weightedRadialShoot_uncurry`,
  `ODE.continuous_weightedRadialShoot`, `ODE.continuous_deriv_weightedRadialShoot_right`:
  joint continuous dependence of $w_\lambda(r)$ and $w_\lambda'(r)$ on $(\lambda, r)$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace ODE

/-! ### Canonical Regular Shooting Solution -/

section CanonicalShooting

/-- **Canonical regular shooting solution** `w_λ(r) = r^ℓ y_λ(r)` on `ℝ` for the singular weighted
radial Sturm–Liouville equation. -/
noncomputable def weightedRadialShoot (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) : ℝ :=
  r ^ ℓ * weightedRadialShootFactor m ℓ hm hR hh lam r

/-- Function-level unfolding of `ODE.weightedRadialShoot`. -/
theorem weightedRadialShoot_def (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    weightedRadialShoot m ℓ hm hR hh lam =
      fun r ↦ r ^ ℓ * weightedRadialShootFactor m ℓ hm hR hh lam r := by rfl

/-- Pointwise factorization `w_λ(r) = r^ℓ y_λ(r)` of `ODE.weightedRadialShoot`. -/
theorem weightedRadialShoot_apply (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) :
    weightedRadialShoot m ℓ hm hR hh lam r =
      r ^ ℓ * weightedRadialShootFactor m ℓ hm hR hh lam r := by rfl

private lemma hasDerivAt_weightedRadialShoot_all (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) :
    HasDerivAt (weightedRadialShoot m ℓ hm hR hh lam)
      ((if ℓ = 0 then 0 else (ℓ : ℝ) * r ^ (ℓ - 1)) *
          weightedRadialShootFactor m ℓ hm hR hh lam r +
        r ^ ℓ * deriv (weightedRadialShootFactor m ℓ hm hR hh lam) r) r := by
  have hy_der := hasDerivAt_weightedRadialShootFactor m ℓ hm hR hh lam r
  rcases ℓ with _ | k
  · simp only [weightedRadialShoot_def, pow_zero, one_mul, ↓reduceIte, zero_mul, zero_add]
    exact hy_der
  · simp only [weightedRadialShoot_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact (hasDerivAt_pow (k + 1) r).mul hy_der

private lemma deriv_weightedRadialShoot_eq (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) :
    deriv (weightedRadialShoot m ℓ hm hR hh lam) r =
      (if ℓ = 0 then 0 else (ℓ : ℝ) * r ^ (ℓ - 1)) *
          weightedRadialShootFactor m ℓ hm hR hh lam r +
        r ^ ℓ * deriv (weightedRadialShootFactor m ℓ hm hR hh lam) r :=
  (hasDerivAt_weightedRadialShoot_all m ℓ hm hR hh lam r).deriv

/-- Global `C¹(ℝ)` regularity of `ODE.weightedRadialShoot`. -/
theorem contDiff_one_weightedRadialShoot (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    ContDiff ℝ 1 (weightedRadialShoot m ℓ hm hR hh lam) :=
  (contDiff_id.pow ℓ).mul (contDiff_one_weightedRadialShootFactor m ℓ hm hR hh lam)

/-- **The canonical shooting function `ODE.weightedRadialShoot` solves `ODE.IsWeightedRadialSol`.**
-/
theorem isWeightedRadialSol_weightedRadialShoot (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    IsWeightedRadialSol m ℓ h lam R (weightedRadialShoot m ℓ hm hR hh lam) := by
  have hc1 := contDiff_one_weightedRadialShoot m ℓ hm hR hh lam
  refine ⟨(contDiff_id.pow ℓ).contDiffOn.mul
    (contDiffOn_two_weightedRadialShootFactor m ℓ hm hR hh lam),
    hc1.continuous.continuousOn, (hc1.continuous_deriv le_rfl).continuousOn, ?_⟩
  intro r hr
  have hr_ne : r ≠ 0 := hr.1.ne'
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · set y := weightedRadialShootFactor m 0 hm hR hh lam
    have hd2 := hasDerivAt_deriv_weightedRadialShootFactor m 0 hm hR hh lam hr
    have hw_eq : weightedRadialShoot m 0 hm hR hh lam = y := by
      ext s; simp [weightedRadialShoot_apply, y]
    rw [hw_eq, hd2.deriv]
    simp only [CharP.cast_eq_zero, mul_zero, add_zero, zero_mul, zero_div, zero_add]; ring
  · rcases eq_or_ne ℓ 1 with rfl | hℓ1
    · set y := weightedRadialShootFactor m 1 hm hR hh lam
      have hy_r := hasDerivAt_weightedRadialShootFactor m 1 hm hR hh lam r
      have hd2 := hasDerivAt_deriv_weightedRadialShootFactor m 1 hm hR hh lam hr
      have hdw_eq : deriv (weightedRadialShoot m 1 hm hR hh lam) =
          fun s ↦ y s + s * deriv y s := by
        ext s; simp [deriv_weightedRadialShoot_eq, y]
      have hddw : HasDerivAt (deriv (weightedRadialShoot m 1 hm hR hh lam))
          (deriv y r + (1 * deriv y r + r * (-(((m : ℝ) + 2 * ((1 : ℕ) : ℝ) - 1) / r +
            deriv h r) * deriv y r - (((1 : ℕ) : ℝ) * deriv h r / r + lam) * y r))) r :=
        (hy_r.add ((hasDerivAt_id' r).mul hd2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ congrFun hdw_eq s)
      rw [hddw.deriv, hdw_eq, weightedRadialShoot_apply]
      simp only [Nat.cast_one, pow_one, one_mul, y]
      field_simp [hr_ne]; ring
    · have hℓ2 : 2 ≤ ℓ := by omega
      set y := weightedRadialShootFactor m ℓ hm hR hh lam
      have hy_r := hasDerivAt_weightedRadialShootFactor m ℓ hm hR hh lam r
      have hd2 := hasDerivAt_deriv_weightedRadialShootFactor m ℓ hm hR hh lam hr
      have hdw_eq : deriv (weightedRadialShoot m ℓ hm hR hh lam) =
          fun s ↦ (ℓ : ℝ) * s ^ (ℓ - 1) * y s + s ^ ℓ * deriv y s := by
        ext s; simp [deriv_weightedRadialShoot_eq, hℓ0, y]
      have hddw : HasDerivAt (deriv (weightedRadialShoot m ℓ hm hR hh lam))
          (((ℓ : ℝ) * (((ℓ - 1 : ℕ) : ℝ) * r ^ (ℓ - 2)) * y r +
              (ℓ : ℝ) * r ^ (ℓ - 1) * deriv y r) +
            (((ℓ : ℝ) * r ^ (ℓ - 1)) * deriv y r + r ^ ℓ *
              (-(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / r + deriv h r) * deriv y r -
                ((ℓ : ℝ) * deriv h r / r + lam) * y r))) r :=
        ((((hasDerivAt_pow (ℓ - 1) r).const_mul (ℓ : ℝ)).mul hy_r).add
          ((hasDerivAt_pow ℓ r).mul hd2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by
            rw [hdw_eq]; dsimp only [Pi.add_apply, Pi.mul_apply])
      rw [hddw.deriv, hdw_eq, weightedRadialShoot_apply]
      have hr1 : r ^ (ℓ - 1) = r ^ (ℓ - 2) * r := by
        conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ]
      have hr2 : r ^ ℓ = r ^ (ℓ - 2) * r ^ 2 := by
        conv_lhs => rw [show ℓ = (ℓ - 2) + 2 by omega, pow_add]
      have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp only [y] at hr1 hr2 ⊢
      rw [hr1, hr2, hcast]
      field_simp [hr_ne]; ring

/-- Value `w_λ(0) = 1` when `ℓ = 0`. -/
@[simp, grind =]
theorem weightedRadialShoot_zero_of_zero (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    weightedRadialShoot m 0 hm hR hh lam 0 = 1 := by
  simp [weightedRadialShoot_apply]

/-- Derivative `deriv w_λ 0 = 0` when `ℓ = 0`. -/
@[simp, grind =]
theorem deriv_weightedRadialShoot_zero_of_zero (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    deriv (weightedRadialShoot m 0 hm hR hh lam) 0 = 0 := by
  simp [deriv_weightedRadialShoot_eq]

/-- Within-`[0, R]` derivative `HasDerivWithinAt w_λ 0 (Icc 0 R) 0` when `ℓ = 0`. -/
theorem hasDerivWithinAt_weightedRadialShoot_zero_of_zero (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    HasDerivWithinAt (weightedRadialShoot m 0 hm hR hh lam) 0 (Icc 0 R) 0 := by
  simpa using (isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam).hasDerivWithinAt_left
    hR ⟨le_rfl, hR.le⟩

/-- Value `w_λ(0) = 0` whenever `1 ≤ ℓ`. -/
theorem weightedRadialShoot_zero_of_pos (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    weightedRadialShoot m ℓ hm hR hh lam 0 = 0 := by
  rw [weightedRadialShoot_apply, zero_pow (by omega), zero_mul]

/-- Value `w_λ(0) = 0` when `ℓ = 1`. -/
@[simp, grind =]
theorem weightedRadialShoot_zero_of_one (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    weightedRadialShoot m 1 hm hR hh lam 0 = 0 :=
  weightedRadialShoot_zero_of_pos m le_rfl hm hR hh lam

/-- Derivative `deriv w_λ 0 = 1` when `ℓ = 1`. -/
@[simp, grind =]
theorem deriv_weightedRadialShoot_zero_of_one (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    deriv (weightedRadialShoot m 1 hm hR hh lam) 0 = 1 := by
  simp [deriv_weightedRadialShoot_eq]

/-- Within-`[0, R]` derivative `HasDerivWithinAt w_λ 1 (Icc 0 R) 0` when `ℓ = 1`. -/
theorem hasDerivWithinAt_weightedRadialShoot_zero_of_one (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    HasDerivWithinAt (weightedRadialShoot m 1 hm hR hh lam) 1 (Icc 0 R) 0 := by
  simpa using (isWeightedRadialSol_weightedRadialShoot m 1 hm hR hh lam).hasDerivWithinAt_left
    hR ⟨le_rfl, hR.le⟩

/-! ### Scalar-Multiple Uniqueness of Regular Radial Solutions -/

private lemma eq_const_mul_shoot_of_wronskian_zero {m ℓ : ℕ} {h u : ℝ → ℝ} {lam R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hu : IsWeightedRadialSol m ℓ h lam R u)
    (hW : ∀ r ∈ Ioc 0 R,
      deriv u r * weightedRadialShoot m ℓ hm hR hh lam r -
        u r * deriv (weightedRadialShoot m ℓ hm hR hh lam) r = 0) :
    ∃ c : ℝ, ∀ r ∈ Icc 0 R, u r = c * weightedRadialShoot m ℓ hm hR hh lam r := by
  set w := weightedRadialShoot m ℓ hm hR hh lam
  set y := weightedRadialShootFactor m ℓ hm hR hh lam
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam
  have hy_cont : Continuous y :=
    (contDiff_one_weightedRadialShootFactor m ℓ hm hR hh lam).continuous
  have hy0 : 0 < y 0 := by simp [y]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.eventually_nhds_iff.1
    ((hy_cont.continuousAt (x := 0)).eventually (Ioi_mem_nhds hy0))
  let δ : ℝ := min R (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min hR (half_pos hδ₀_pos)
  have hδ_le : δ ≤ R := min_le_left _ _
  have hw_pos : ∀ s ∈ Ioc 0 δ, 0 < w s := fun s hs ↦ by
    have hs_dist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_lt ((min_le_right R (δ₀ / 2)).trans_lt (half_lt_self hδ₀_pos))
    exact mul_pos (pow_pos hs.1 ℓ) (hδ₀_ball hs_dist)
  let c : ℝ := u δ / w δ
  have hu_eq_ioc : EqOn u (fun s ↦ c * w s) (Ioc 0 δ) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hsδ
    · exact (div_mul_cancel₀ (u δ) (hw_pos δ ⟨hs.1, le_rfl⟩).ne').symm
    · have hq_cont : ContinuousOn (fun t ↦ u t / w t) (Icc s δ) :=
        (hu.continuousOn.mono (Icc_subset_Icc hs.1.le hδ_le)).div
          (hw.continuousOn.mono (Icc_subset_Icc hs.1.le hδ_le))
          fun t ht ↦ (hw_pos t ⟨hs.1.trans_le ht.1, ht.2⟩).ne'
      have hq_der : ∀ t ∈ Ioo s δ, HasDerivAt (fun x ↦ u x / w x) 0 t := fun t ht ↦ by
        have hwt : w t ≠ 0 := (hw_pos t ⟨hs.1.trans ht.1, ht.2.le⟩).ne'
        refine ((hu.hasDerivAt_left ⟨hs.1.trans ht.1, ht.2.trans_le hδ_le⟩).div
          (hw.hasDerivAt_left ⟨hs.1.trans ht.1, ht.2.trans_le hδ_le⟩) hwt).congr_deriv ?_
        rw [hW t ⟨hs.1.trans ht.1, ht.2.le.trans hδ_le⟩, zero_div]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsδ.le hq_cont hq_der
        IntervalIntegrable.zero
      rw [intervalIntegral.integral_zero] at hftc
      exact (div_eq_iff (hw_pos s ⟨hs.1, hsδ.le⟩).ne').1 (by linarith)
  have hu_eq_δ : EqOn u (fun s ↦ c * w s) (Icc 0 δ) :=
    hu_eq_ioc.of_subset_closure (hu.continuousOn.mono (Icc_subset_Icc_right hδ_le))
      (continuousOn_const.mul (hw.continuousOn.mono (Icc_subset_Icc_right hδ_le)))
      Ioc_subset_Icc_self (closure_Ioc hδ_pos.ne).ge
  refine ⟨c, fun r hr ↦ ?_⟩
  rcases le_or_gt r δ with hrδ | hrδ
  · exact hu_eq_δ ⟨hr.1, hrδ⟩
  · let a : ℝ := δ / 2
    have ha_pos : 0 < a := half_pos hδ_pos
    have ha_le : a ≤ R := (half_lt_self hδ_pos).le.trans hδ_le
    have hp_cont : ContinuousOn (fun t : ℝ ↦ t ^ (m - 1) * Real.exp (h t)) (Icc a R) :=
      (continuous_pow (m - 1)).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn
          (hh.continuousOn.mono (Icc_subset_Icc ha_pos.le le_rfl)))
    have hq_cont : ContinuousOn (fun t : ℝ ↦
        (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / t ^ 2) *
          t ^ (m - 1) * Real.exp (h t)) (Icc a R) :=
      ((continuousOn_const.sub (continuousOn_const.div (continuous_pow 2).continuousOn
        fun t (ht : t ∈ Icc a R) ↦ pow_ne_zero 2 (ha_pos.trans_le ht.1).ne')).mul
        (continuous_pow (m - 1)).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn
          (hh.continuousOn.mono (Icc_subset_Icc ha_pos.le le_rfl)))
    have hda : deriv u a = deriv (fun t ↦ c * w t) a :=
      Filter.EventuallyEq.deriv_eq
        (eventually_of_mem (Icc_mem_nhds ha_pos (half_lt_self hδ_pos)) hu_eq_δ)
    exact (eq_on_Icc_of_isSturmLiouvilleSolOn hp_cont hq_cont
      (hu.isSturmLiouvilleSolOn_Icc hm hh ha_pos ha_le le_rfl)
      ((hw.const_mul c).isSturmLiouvilleSolOn_Icc hm hh ha_pos ha_le le_rfl)
      (left_mem_Icc.2 ha_le) (hu_eq_δ ⟨ha_pos.le, (half_lt_self hδ_pos).le⟩)
      (by rw [hda]) r ⟨(half_lt_self hδ_pos).le.trans hrδ.le, hr.2⟩).1

/-- **Scalar-multiple uniqueness for `ℓ = 0` radial solutions** (`m = 1 → deriv u 0 = 0`): every
regular `ℓ = 0` solution on `[0, R]` equals `u 0 * weightedRadialShoot m 0 hm hR hh lam`. -/
theorem eq_mul_weightedRadialShoot_zero (m : ℕ) {h u : ℝ → ℝ} {lam R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hu : IsWeightedRadialSol m 0 h lam R u) (hu0 : m = 1 → deriv u 0 = 0) :
    ∀ r ∈ Icc 0 R, u r = u 0 * weightedRadialShoot m 0 hm hR hh lam r := by
  have hw := isWeightedRadialSol_weightedRadialShoot m 0 hm hR hh lam
  obtain ⟨c, hc⟩ := eq_const_mul_shoot_of_wronskian_zero hm hR hh hu fun r hr ↦ by
    have hwr := weightedRadial_wronskian_integral hm hh le_rfl hr.1.le hr.2 hu hw
    have ha0 : (0 : ℝ) ^ (m - 1) * Real.exp (h 0) *
        (deriv u 0 * weightedRadialShoot m 0 hm hR hh lam 0 -
          u 0 * deriv (weightedRadialShoot m 0 hm hR hh lam) 0) = 0 := by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp [hu0 rfl]
      · rw [zero_pow (by omega), zero_mul, zero_mul]
    rw [ha0, sub_zero, show ∫ s in (0 : ℝ)..r, (lam - lam) * s ^ (m - 1) * Real.exp (h s) *
      u s * weightedRadialShoot m 0 hm hR hh lam s = 0 by simp] at hwr
    exact (mul_eq_zero.1 hwr).resolve_left
      (mul_pos (pow_pos hr.1 (m - 1)) (Real.exp_pos (h r))).ne'
  have hc0 : u 0 = c := by simpa using hc 0 ⟨le_rfl, hR.le⟩
  intro r hr; rw [hc r hr, hc0]

/-- Specialization of `ODE.eq_mul_weightedRadialShoot_zero` assuming `deriv u 0 = 0`. -/
theorem eq_mul_weightedRadialShoot_zero_of_deriv (m : ℕ) {h u : ℝ → ℝ} {lam R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hu : IsWeightedRadialSol m 0 h lam R u) (hu0 : deriv u 0 = 0) :
    ∀ r ∈ Icc 0 R, u r = u 0 * weightedRadialShoot m 0 hm hR hh lam r :=
  eq_mul_weightedRadialShoot_zero m hm hR hh hu fun _ ↦ hu0

/-- Specialization of `ODE.eq_mul_weightedRadialShoot_zero` assuming
`HasDerivWithinAt u 0 (Icc 0 R) 0`. -/
theorem eq_mul_weightedRadialShoot_zero_of_hasDerivWithinAt (m : ℕ) {h u : ℝ → ℝ} {lam R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hu : IsWeightedRadialSol m 0 h lam R u) (hu0 : HasDerivWithinAt u 0 (Icc 0 R) 0) :
    ∀ r ∈ Icc 0 R, u r = u 0 * weightedRadialShoot m 0 hm hR hh lam r :=
  eq_mul_weightedRadialShoot_zero_of_deriv m hm hR hh hu
    ((hu.derivWithin_eq_deriv hR ⟨le_rfl, hR.le⟩).symm.trans
      (hu0.derivWithin (uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩)))

/-- **Scalar-multiple uniqueness for `1 ≤ ℓ` radial solutions** vanishing at `0`. -/
theorem exists_eq_mul_weightedRadialShoot_of_pos (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {h u : ℝ → ℝ}
    {lam R : ℝ} (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hu : IsWeightedRadialSol m ℓ h lam R u) (hu0 : u 0 = 0) :
    ∃ c : ℝ, ∀ r ∈ Icc 0 R, u r = c * weightedRadialShoot m ℓ hm hR hh lam r := by
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam
  refine eq_const_mul_shoot_of_wronskian_zero hm hR hh hu fun r hr ↦ ?_
  have hwr := weightedRadial_wronskian_integral hm hh le_rfl hr.1.le hr.2 hu hw
  have ha0 : (0 : ℝ) ^ (m - 1) * Real.exp (h 0) *
      (deriv u 0 * weightedRadialShoot m ℓ hm hR hh lam 0 -
        u 0 * deriv (weightedRadialShoot m ℓ hm hR hh lam) 0) = 0 := by
    rw [weightedRadialShoot_zero_of_pos m hℓ hm hR hh lam, hu0, mul_zero, zero_mul, sub_self,
      mul_zero]
  rw [ha0, sub_zero, show ∫ s in (0 : ℝ)..r, (lam - lam) * s ^ (m - 1) * Real.exp (h s) *
    u s * weightedRadialShoot m ℓ hm hR hh lam s = 0 by simp] at hwr
  exact (mul_eq_zero.1 hwr).resolve_left
    (mul_pos (pow_pos hr.1 (m - 1)) (Real.exp_pos (h r))).ne'

/-- **Scalar-multiple uniqueness for `ℓ = 1` radial solutions** vanishing at `0`: every solution
`u` with `u 0 = 0` equals `deriv u 0 * weightedRadialShoot m 1 hm hR hh lam` on `[0, R]`. -/
theorem eq_mul_weightedRadialShoot_one (m : ℕ) {h u : ℝ → ℝ} {lam R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hu : IsWeightedRadialSol m 1 h lam R u) (hu0 : u 0 = 0) :
    ∀ r ∈ Icc 0 R, u r = deriv u 0 * weightedRadialShoot m 1 hm hR hh lam r := by
  obtain ⟨c, hc⟩ := exists_eq_mul_weightedRadialShoot_of_pos m le_rfl hm hR hh hu hu0
  have hd_cw : HasDerivWithinAt u (c * 1) (Icc 0 R) 0 :=
    ((hasDerivWithinAt_weightedRadialShoot_zero_of_one m hm hR hh lam).const_mul c).congr
      (fun r hr ↦ hc r hr) (hc 0 ⟨le_rfl, hR.le⟩)
  have hc_eq : deriv u 0 = c * 1 :=
    (hu.derivWithin_eq_deriv hR ⟨le_rfl, hR.le⟩).symm.trans
      (hd_cw.derivWithin (uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩))
  rw [mul_one] at hc_eq
  intro r hr; rw [hc r hr, hc_eq]

/-! ### Continuous Dependence on the Spectral Parameter `lam` -/

/-- Joint continuity of `(lam, r) ↦ weightedRadialShoot m ℓ hm hR hh lam r` on `ℝ × ℝ`. -/
theorem continuous_weightedRadialShoot_uncurry (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun p : ℝ × ℝ ↦ weightedRadialShoot m ℓ hm hR hh p.1 p.2) :=
  ((continuous_pow ℓ).comp continuous_snd).mul
    (continuous_weightedRadialShootFactor_uncurry m ℓ hm hR hh)

/-- Joint continuity of `(lam, r) ↦ deriv (weightedRadialShoot m ℓ hm hR hh lam) r` on `ℝ × ℝ`. -/
theorem continuous_deriv_weightedRadialShoot_uncurry (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (weightedRadialShoot m ℓ hm hR hh p.1) p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦
      (if ℓ = 0 then 0 else (ℓ : ℝ) * p.2 ^ (ℓ - 1)) *
          weightedRadialShootFactor m ℓ hm hR hh p.1 p.2 +
        p.2 ^ ℓ * deriv (weightedRadialShootFactor m ℓ hm hR hh p.1) p.2) := by
    refine (?_ : Continuous fun p : ℝ × ℝ ↦
        (if ℓ = 0 then 0 else (ℓ : ℝ) * p.2 ^ (ℓ - 1)) *
          weightedRadialShootFactor m ℓ hm hR hh p.1 p.2).add
      (((continuous_pow ℓ).comp continuous_snd).mul
        (continuous_deriv_weightedRadialShootFactor_uncurry m ℓ hm hR hh))
    split_ifs
    · exact continuous_const.mul (continuous_weightedRadialShootFactor_uncurry m ℓ hm hR hh)
    · exact (continuous_const.mul ((continuous_pow (ℓ - 1)).comp continuous_snd)).mul
        (continuous_weightedRadialShootFactor_uncurry m ℓ hm hR hh)
  exact hc.congr fun p ↦ (deriv_weightedRadialShoot_eq m ℓ hm hR hh p.1 p.2).symm

/-- Joint continuity of `(lam, r) ↦ weightedRadialShoot m ℓ hm hR hh lam r` on `ℝ × Icc 0 R`. -/
theorem continuous_weightedRadialShoot (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun p : ℝ × Icc (0 : ℝ) R ↦ weightedRadialShoot m ℓ hm hR hh p.1 p.2) :=
  (continuous_weightedRadialShoot_uncurry m ℓ hm hR hh).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- Continuity of `lam ↦ deriv (weightedRadialShoot m ℓ hm hR hh lam) R` on `ℝ`. -/
theorem continuous_deriv_weightedRadialShoot_right (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun lam : ℝ ↦ deriv (weightedRadialShoot m ℓ hm hR hh lam) R) :=
  (continuous_deriv_weightedRadialShoot_uncurry m ℓ hm hR hh).comp
    (continuous_id.prodMk continuous_const)

end CanonicalShooting

end ODE

end
