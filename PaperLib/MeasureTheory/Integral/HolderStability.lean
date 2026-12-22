module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Aldaz's Quantitative Stability of Hölder's Inequality

This module establishes Aldaz's quantitative two-sided stability of Hölder's inequality, the
associated Cauchy–Schwarz $L^1$-to-$L^2$ stability bridge, sequential stability of normalized
power densities, discrete $\ell^p(\mathbb{Z})$ specializations via counting measure, and concrete
equality and strict-separation witnesses.

For $\alpha \in (0, 1)$ and $s, t \ge 0$, the pointwise Young-stability inequalities compare the
Young deficit $\alpha s^2 + (1 - \alpha) t^2 - s^{2\alpha} t^{2(1-\alpha)}$ against $(s - t)^2$
with sharp constants $\min(\alpha, 1 - \alpha)$ and $\max(\alpha, 1 - \alpha)$. Integrating
these pointwise bounds for the $L^2$-normalized half-power densities
$u := |f|^{p/2} / \lVert f \rVert_p^{p/2}$ and $v := |g|^{q/2} / \lVert g \rVert_q^{q/2}$ yields
Aldaz's two-sided stability bounds for the normalized Hölder deficit
$1 - \int |f g|\,\mathrm{d}\mu / (\lVert f \rVert_p \lVert g \rVert_q)$, while Cauchy–Schwarz
controls $\int |u^2 - v^2|\,\mathrm{d}\mu$ by $2 \sqrt{\int (u - v)^2\,\mathrm{d}\mu}$, forcing
$L^1(\mu)$-convergence of the normalized densities $|f_n|^p / \lVert f_n \rVert_p^p$ and
$|g_n|^q / \lVert g_n \rVert_q^q$ whenever the Hölder ratio tends to $1$.

## Main declarations

- `MeasureTheory.min_mul_sub_sq_le_add_sub_rpow_mul`,
  `MeasureTheory.add_sub_rpow_mul_le_max_mul_sub_sq`:
  pointwise two-sided scalar Young-stability inequalities for $\alpha \in (0, 1)$ and $s, t \ge 0$.
- `MeasureTheory.integrable_holderNormalized_sub_sq`,
  `MeasureTheory.integrable_holderNormalized_sq_sub_sq`:
  integrability of $(u - v)^2$ and $|u^2 - v^2|$ for normalized half-power densities.
- `MeasureTheory.min_mul_integral_sub_sq_le_one_sub_div_holder`,
  `MeasureTheory.one_sub_div_holder_le_max_mul_integral_sub_sq`:
  Aldaz's lower and upper quantitative stability bounds for Bochner Hölder's inequality.
- `MeasureTheory.integral_abs_sq_sub_sq_le_two_mul_sqrt`,
  `MeasureTheory.integral_abs_sq_sub_sq_le_two_mul_sqrt_holder`,
  `MeasureTheory.integral_abs_rpow_div_sub_rpow_div_le_sqrt_holder`:
  Cauchy–Schwarz $L^1$-to-$L^2$ stability bridges for normalized densities.
- `MeasureTheory.tendsto_integral_abs_rpow_div_sub_rpow_div_zero`,
  `MeasureTheory.tendsto_integral_abs_rpow_div_integral_sub_zero`:
  sequential stability of normalized power densities when the Hölder ratio tends to $1$.
- `MeasureTheory.summable_holderNormalized_sub_sq_int`,
  `MeasureTheory.min_mul_tsum_sub_sq_le_one_sub_div_holder_int`,
  `MeasureTheory.one_sub_div_holder_le_max_mul_tsum_sub_sq_int`,
  `MeasureTheory.tsum_abs_sq_sub_sq_le_two_mul_sqrt_int`,
  `MeasureTheory.tsum_abs_rpow_div_sub_rpow_div_le_sqrt_holder_int`,
  `MeasureTheory.tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int`:
  discrete `tsum` specializations over $\mathbb{Z}$ via `Measure.count`.
- `MeasureTheory.young_stability_eq_witness_half`,
  `MeasureTheory.young_stability_strict_witness`,
  `MeasureTheory.young_stability_sharpness_witness`,
  `MeasureTheory.holder_stability_eq_witness_bool`,
  `MeasureTheory.holder_stability_strict_witness_bool`,
  `MeasureTheory.holder_stability_strict_witness_Icc`,
  `MeasureTheory.tsum_holder_stability_strict_witness_int`,
  `MeasureTheory.tendsto_tsum_holder_stability_witness_int`:
  equality, strict-separation, sharpness, and sequential stability witnesses.

## References

* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Part 1: Scalar pointwise Young-stability inequalities -/

section PointwiseYoungStability

private lemma rpow_two_mul_mul_rpow_two_one_sub_scale {α s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) :
    s ^ (2 * α) * t ^ (2 * (1 - α)) = (s / t) ^ (2 * α) * t ^ 2 := by
  have hr : 0 ≤ s / t := div_nonneg hs ht.le
  calc
    s ^ (2 * α) * t ^ (2 * (1 - α))
        = (s / t * t) ^ (2 * α) * t ^ (2 * (1 - α)) := by rw [div_mul_cancel₀ s ht.ne']
    _ = (s / t) ^ (2 * α) * (t ^ (2 * α) * t ^ (2 * (1 - α))) := by
        rw [Real.mul_rpow hr ht.le, mul_assoc]
    _ = (s / t) ^ (2 * α) * t ^ 2 := by
        rw [← Real.rpow_add ht, show 2 * α + 2 * (1 - α) = (2 : ℝ) by ring, Real.rpow_two]

private lemma min_mul_sub_sq_le_of_le_half {α s t : ℝ}
    (hα₀ : 0 < α) (hα_half : α ≤ 1 / 2) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    α * (s - t) ^ 2 ≤ α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α)) := by
  rcases eq_or_lt_of_le hα_half with rfl | hα_lt
  · rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, show 2 * (1 - (1 / 2 : ℝ)) = 1 by norm_num,
      Real.rpow_one, Real.rpow_one]
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith)]
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, le_refl]
  let r : ℝ := s / t
  have hr : 0 ≤ r := div_nonneg hs ht_pos.le
  have hpq : (2 * α)⁻¹.HolderConjugate (1 - 2 * α)⁻¹ :=
    Real.HolderConjugate.inv_one_sub_inv (by linarith) (by linarith)
  have hyoung := Real.young_inequality_of_nonneg (Real.rpow_nonneg hr (2 * α)) zero_le_one hpq
  rw [mul_one, ← Real.rpow_mul hr, mul_inv_cancel₀ (by linarith), Real.rpow_one,
    Real.one_rpow, div_inv_eq_mul, div_inv_eq_mul, mul_comm r (2 * α), one_mul] at hyoung
  have hdiff :
      α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α)) - α * (s - t) ^ 2 =
        t ^ 2 * (2 * α * r + (1 - 2 * α) - r ^ (2 * α)) := by
    rw [rpow_two_mul_mul_rpow_two_one_sub_scale hs ht_pos]
    dsimp [r]
    field_simp [ht_pos.ne']
    ring
  have hrhs : 0 ≤ t ^ 2 * (2 * α * r + (1 - 2 * α) - r ^ (2 * α)) :=
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hyoung)
  linarith

/-- **Lower scalar Young-stability inequality**: for `0 < α < 1` and `s, t ≥ 0`,
`min α (1 - α) * (s - t) ^ 2 ≤ α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α))`. -/
theorem min_mul_sub_sq_le_add_sub_rpow_mul {α s t : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min α (1 - α) * (s - t) ^ 2 ≤
      α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α)) := by
  rcases le_total α (1 / 2) with hα_le | hα_ge
  · rw [min_eq_left (by linarith)]
    exact min_mul_sub_sq_le_of_le_half hα₀ hα_le hs ht
  · rw [min_eq_right (by linarith)]
    have hsym := min_mul_sub_sq_le_of_le_half (sub_pos.2 hα₁) (by linarith) ht hs
    rw [show 1 - (1 - α) = α by ring] at hsym
    linarith [show (t - s) ^ 2 = (s - t) ^ 2 by ring,
      show t ^ (2 * (1 - α)) * s ^ (2 * α) = s ^ (2 * α) * t ^ (2 * (1 - α)) by ring]

private lemma upper_young_unit_nonneg {α r : ℝ} (hα₀ : 0 < α) (hα_lt : α < 1 / 2) (hr : 0 ≤ r) :
    0 ≤ (1 - 2 * α) * r ^ 2 - 2 * (1 - α) * r + r ^ (2 * α) := by
  let h : ℝ → ℝ := fun x ↦ (1 - 2 * α) * x ^ 2 - 2 * (1 - α) * x + x ^ (2 * α)
  let h' : ℝ → ℝ := fun x ↦ 2 * (1 - 2 * α) * x - 2 * (1 - α) + 2 * α * x ^ (2 * α - 1)
  let h'' : ℝ → ℝ := fun x ↦ 2 * (1 - 2 * α) * (1 - α * x ^ (2 * α - 2))
  have hh_cont : Continuous h :=
    ((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul continuous_id)).add
      (Real.continuous_rpow_const (by linarith))
  have hh_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt h (h' x) x := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - 2 * α) * y ^ 2)
        ((1 - 2 * α) * (1 * x + x * 1)) x := by
      simpa only [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).const_mul (1 - 2 * α)
    have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - α) * y) (2 * (1 - α) * 1) x := by
      simpa only [mul_assoc] using (hasDerivAt_id' x).const_mul (2 * (1 - α))
    have hd3 := Real.hasDerivAt_rpow_const (p := 2 * α) (Or.inl hx.ne')
    exact ((hd1.fun_sub hd2).fun_add hd3).congr_deriv (by dsimp [h']; ring)
  have hh'_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt h' (h'' x) x := by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - 2 * α) * y - 2 * (1 - α))
        (2 * (1 - 2 * α) * 1) x := by
      simpa only [mul_assoc] using
        ((hasDerivAt_id' x).const_mul (2 * (1 - 2 * α))).sub_const (2 * (1 - α))
    have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * α * y ^ (2 * α - 1))
        (2 * α * ((2 * α - 1) * x ^ (2 * α - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (p := 2 * α - 1) (Or.inl hx.ne')).const_mul (2 * α)
    refine (hd1.fun_add hd2).congr_deriv ?_
    dsimp [h'']
    rw [show (2 * α - 1 - 1 : ℝ) = 2 * α - 2 by ring]
    ring
  have hh0 : h 0 = 0 := by simp [h, Real.zero_rpow (by linarith : (2 * α : ℝ) ≠ 0)]
  have hh1 : h 1 = 0 := by simp [h]; ring
  have hh'1 : h' 1 = 0 := by simp [h']; ring
  have h2α : 0 < 2 - 2 * α := by linarith
  let r₀ : ℝ := α ^ (2 - 2 * α)⁻¹
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hα₀ _
  have hr₀_lt_one : r₀ < 1 := Real.rpow_lt_one hα₀.le (by linarith) (inv_pos.2 h2α)
  have hr₀_eq : α * r₀ ^ (2 * α - 2) = 1 := by
    rw [show (2 * α - 2 : ℝ) = -(2 - 2 * α) by ring, Real.rpow_neg hr₀_pos.le,
      ← Real.rpow_mul hα₀.le, inv_mul_cancel₀ h2α.ne', Real.rpow_one, mul_inv_cancel₀ hα₀.ne']
  have h_mono_deriv : MonotoneOn h' (Ici r₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h'') (convex_Ici r₀)
      (fun x hx ↦ (hh'_deriv (lt_of_lt_of_le hr₀_pos hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) ?_
    · rw [interior_Ici] at hx
      exact (hh'_deriv (hr₀_pos.trans hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hpow : x ^ (2 * α - 2) ≤ r₀ ^ (2 * α - 2) :=
        Real.rpow_le_rpow_of_nonpos hr₀_pos hx.le (by linarith)
      have hfac : 0 ≤ 1 - α * x ^ (2 * α - 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hpow hα₀.le]
      exact mul_nonneg (by linarith) hfac
  have h_anti_mid : AntitoneOn h (Icc r₀ 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Icc r₀ 1) hh_cont.continuousOn
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hh_deriv (hr₀_pos.trans hx.1)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      rw [← hh'1]
      exact h_mono_deriv hx.1.le (mem_Ici.2 hr₀_lt_one.le) hx.2.le
  have hr₀_nonneg : 0 ≤ h r₀ := by
    rw [← hh1]
    exact h_anti_mid (left_mem_Icc.2 hr₀_lt_one.le) (right_mem_Icc.2 hr₀_lt_one.le)
      hr₀_lt_one.le
  rcases le_total r r₀ with hrr₀ | hr₀r
  · have h_conc : ConcaveOn ℝ (Icc 0 r₀) h := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := h') (f'' := h'') (convex_Icc 0 r₀)
        hh_cont.continuousOn (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hh_deriv hx.1).hasDerivWithinAt
      · rw [interior_Icc] at hx
        exact (hh'_deriv hx.1).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have hpow : r₀ ^ (2 * α - 2) ≤ x ^ (2 * α - 2) :=
          Real.rpow_le_rpow_of_nonpos hx.1 hx.2.le (by linarith)
        have hfac : 1 - α * x ^ (2 * α - 2) ≤ 0 := by
          nlinarith [mul_le_mul_of_nonneg_left hpow hα₀.le]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac
    have hcomb := h_conc.2 (left_mem_Icc.2 hr₀_pos.le) (right_mem_Icc.2 hr₀_pos.le)
      (sub_nonneg.2 ((div_le_one hr₀_pos).2 hrr₀)) (div_nonneg hr hr₀_pos.le) (by ring)
    have hlin : ((1 : ℝ) - r / r₀) • (0 : ℝ) + (r / r₀) • r₀ = r := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ r hr₀_pos.ne'
    rw [hlin, smul_eq_mul, smul_eq_mul, hh0, mul_zero, zero_add] at hcomb
    exact le_trans (mul_nonneg (div_nonneg hr hr₀_pos.le) hr₀_nonneg) hcomb
  · rcases le_total r 1 with hr1 | h1r
    · rw [← hh1]
      exact h_anti_mid ⟨hr₀r, hr1⟩ (right_mem_Icc.2 hr₀_lt_one.le) hr1
    · have h_mono : MonotoneOn h (Ici 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h') (convex_Ici 1) hh_cont.continuousOn
          (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [interior_Ici] at hx
          exact (hh_deriv (zero_lt_one.trans hx)).hasDerivWithinAt
        · rw [interior_Ici] at hx
          rw [← hh'1]
          exact h_mono_deriv (mem_Ici.2 hr₀_lt_one.le) (mem_Ici.2 (hr₀_lt_one.le.trans hx.le))
            hx.le
      rw [← hh1]
      exact h_mono (mem_Ici.2 le_rfl) (mem_Ici.2 h1r) h1r

private lemma add_sub_rpow_mul_le_of_le_half {α s t : ℝ}
    (hα₀ : 0 < α) (hα_half : α ≤ 1 / 2) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α)) ≤ (1 - α) * (s - t) ^ 2 := by
  rcases eq_or_lt_of_le hα_half with rfl | hα_lt
  · rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, show 2 * (1 - (1 / 2 : ℝ)) = 1 by norm_num,
      Real.rpow_one, Real.rpow_one]
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (by linarith)]
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    nlinarith [sq_nonneg s]
  let r : ℝ := s / t
  have hr : 0 ≤ r := div_nonneg hs ht_pos.le
  have hunit := upper_young_unit_nonneg hα₀ hα_lt hr
  have hdiff :
      (1 - α) * (s - t) ^ 2 - (α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α))) =
        t ^ 2 * ((1 - 2 * α) * r ^ 2 - 2 * (1 - α) * r + r ^ (2 * α)) := by
    rw [rpow_two_mul_mul_rpow_two_one_sub_scale hs ht_pos]
    dsimp [r]
    field_simp [ht_pos.ne']
    ring
  have hrhs : 0 ≤ t ^ 2 * ((1 - 2 * α) * r ^ 2 - 2 * (1 - α) * r + r ^ (2 * α)) :=
    mul_nonneg (sq_nonneg t) hunit
  linarith

/-- **Upper scalar Young-stability inequality**: for `0 < α < 1` and `s, t ≥ 0`,
`α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α)) ≤ max α (1 - α) * (s - t) ^ 2`. -/
theorem add_sub_rpow_mul_le_max_mul_sub_sq {α s t : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    α * s ^ 2 + (1 - α) * t ^ 2 - s ^ (2 * α) * t ^ (2 * (1 - α)) ≤
      max α (1 - α) * (s - t) ^ 2 := by
  rcases le_total α (1 / 2) with hα_le | hα_ge
  · rw [max_eq_right (by linarith)]
    exact add_sub_rpow_mul_le_of_le_half hα₀ hα_le hs ht
  · rw [max_eq_left (by linarith)]
    have hsym := add_sub_rpow_mul_le_of_le_half (sub_pos.2 hα₁) (by linarith) ht hs
    rw [show 1 - (1 - α) = α by ring] at hsym
    linarith [show (t - s) ^ 2 = (s - t) ^ 2 by ring,
      show t ^ (2 * (1 - α)) * s ^ (2 * α) = s ^ (2 * α) * t ^ (2 * (1 - α)) by ring]

end PointwiseYoungStability

/-! ### Part 2: Aldaz's quantitative stability of Hölder's inequality -/

section BochnerHolderStability

private lemma norm_rpow_half_sq_eq {r : ℝ} (hr : 0 < r) {I : ℝ} (hI : 0 < I) :
    ((I ^ (1 / r)) ^ (r / 2)) ^ 2 = I := by
  rw [← Real.rpow_mul hI.le, show (1 / r) * (r / 2) = 1 / 2 by field_simp [hr.ne'],
    ← Real.rpow_natCast, ← Real.rpow_mul hI.le,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma norm_rpow_eq_integral {r : ℝ} (hr : 0 < r) {I : ℝ} (hI : 0 < I) :
    (I ^ (1 / r)) ^ r = I := by
  rw [← Real.rpow_mul hI.le, one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma normalized_half_sq_eq {r : ℝ} (hr : 0 < r) (a : ℝ) {I : ℝ} (hI : 0 < I) :
    (|a| ^ (r / 2) / (I ^ (1 / r)) ^ (r / 2)) ^ 2 = |a| ^ r / I := by
  rw [div_pow, norm_rpow_half_sq_eq hr hI, ← Real.rpow_natCast (|a| ^ (r / 2)),
    ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]

private lemma normalized_half_rpow_two_inv_eq {r : ℝ} (hr : 0 < r) (a : ℝ) {I : ℝ} (hI : 0 < I) :
    (|a| ^ (r / 2) / (I ^ (1 / r)) ^ (r / 2)) ^ (2 * r⁻¹) = |a| / I ^ (1 / r) := by
  have hN : 0 < I ^ (1 / r) := Real.rpow_pos_of_pos hI _
  rw [Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hN.le,
    show (r / 2) * (2 * r⁻¹) = 1 by field_simp [hr.ne'], Real.rpow_one, Real.rpow_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ} {f g : Ω → ℝ}

private lemma integral_abs_rpow_pos_of_norm_pos {r : ℝ} (hr : 0 < r) {h : Ω → ℝ}
    (hh_pos : 0 < (∫ x, |h x| ^ r ∂μ) ^ (1 / r)) :
    0 < ∫ x, |h x| ^ r ∂μ := by
  have hnn : 0 ≤ ∫ x, |h x| ^ r ∂μ := integral_nonneg fun _ ↦ by positivity
  refine lt_of_le_of_ne hnn ?_
  intro h0
  rw [← h0, Real.zero_rpow (one_div_pos.2 hr).ne'] at hh_pos
  exact lt_irrefl _ hh_pos

private lemma aestronglyMeasurable_abs_rpow_div {r : ℝ} {h : Ω → ℝ}
    (hh : AEStronglyMeasurable h μ) (c : ℝ) :
    AEStronglyMeasurable (fun x ↦ |h x| ^ (r / 2) / c) μ :=
  (((continuous_abs.comp_aestronglyMeasurable hh).aemeasurable.pow_const
    (r / 2)).div_const c).aestronglyMeasurable

private lemma integrable_sq_of_normalized_half {r : ℝ} (hr : 0 < r) {h : Ω → ℝ}
    (hh_int : Integrable (fun x ↦ |h x| ^ r) μ) (hI : 0 < ∫ x, |h x| ^ r ∂μ) :
    Integrable (fun x ↦ (|h x| ^ (r / 2) / ((∫ y, |h y| ^ r ∂μ) ^ (1 / r)) ^ (r / 2)) ^ 2) μ := by
  simp_rw [normalized_half_sq_eq hr _ hI]
  exact hh_int.div_const _

private lemma integral_sq_normalized_half_eq_one {r : ℝ} (hr : 0 < r) {h : Ω → ℝ}
    (hI : 0 < ∫ x, |h x| ^ r ∂μ) :
    ∫ x, (|h x| ^ (r / 2) / ((∫ y, |h y| ^ r ∂μ) ^ (1 / r)) ^ (r / 2)) ^ 2 ∂μ = 1 := by
  simp_rw [normalized_half_sq_eq hr _ hI, integral_div]
  exact div_self hI.ne'

private lemma holder_normalized_pointwise_bounds (hpq : p.HolderConjugate q)
    (hf_pos : 0 < ∫ x, |f x| ^ p ∂μ) (hg_pos : 0 < ∫ x, |g x| ^ q ∂μ) (x : Ω) :
    let u : Ω → ℝ := fun y ↦ |f y| ^ (p / 2) / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun y ↦ |g y| ^ (q / 2) / ((∫ z, |g z| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    min p⁻¹ q⁻¹ * (u x - v x) ^ 2 ≤
        p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2 -
          |f x * g x| / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q)) ∧
      p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2 -
          |f x * g x| / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q)) ≤
        max p⁻¹ q⁻¹ * (u x - v x) ^ 2 := by
  intro u v
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hu_nn : 0 ≤ u x := by positivity
  have hv_nn : 0 ≤ v x := by positivity
  have hα₀ : 0 < p⁻¹ := hpq.inv_pos
  have hα₁ : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpq.lt
  have h1m : 1 - p⁻¹ = q⁻¹ := hpq.one_sub_inv
  have hprod :
      u x ^ (2 * p⁻¹) * v x ^ (2 * (1 - p⁻¹)) =
        |f x * g x| / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q)) := by
    rw [h1m]
    change (|f x| ^ (p / 2) / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)) ^ (2 * p⁻¹) *
        (|g x| ^ (q / 2) / ((∫ z, |g z| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)) ^ (2 * q⁻¹) = _
    rw [normalized_half_rpow_two_inv_eq hp_pos (f x) hf_pos,
      normalized_half_rpow_two_inv_eq hq_pos (g x) hg_pos, div_mul_div_comm, abs_mul]
  have hlo := min_mul_sub_sq_le_add_sub_rpow_mul hα₀ hα₁ hu_nn hv_nn
  have hhi := add_sub_rpow_mul_le_max_mul_sub_sq hα₀ hα₁ hu_nn hv_nn
  rw [h1m] at hlo hhi hprod
  rw [← hprod]
  exact ⟨hlo, hhi⟩

/-- Integrability of `(u - v) ^ 2` for the `L²`-normalized half-power functions
`u x = |f x| ^ (p / 2) / ‖f‖_p ^ (p / 2)` and `v x = |g x| ^ (q / 2) / ‖g‖_q ^ (q / 2)`. -/
theorem integrable_holderNormalized_sub_sq (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    Integrable (fun x ↦ (u x - v x) ^ 2) μ := by
  intro u v
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := integrable_sq_of_normalized_half hpq.pos hfp hIf
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := integrable_sq_of_normalized_half hpq.symm.pos hgq hIg
  have hum : AEStronglyMeasurable u μ := aestronglyMeasurable_abs_rpow_div hf _
  have hvm : AEStronglyMeasurable v μ := aestronglyMeasurable_abs_rpow_div hg _
  refine ((hu2.const_mul 2).add (hv2.const_mul 2)).mono' ((hum.sub hvm).pow 2) ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (u x + v x)]

/-- Integrability of `|u ^ 2 - v ^ 2|` for the `L²`-normalized half-power functions `u` and `v`. -/
theorem integrable_holderNormalized_sq_sub_sq (hpq : p.HolderConjugate q)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    Integrable (fun x ↦ |u x ^ 2 - v x ^ 2|) μ := by
  intro u v
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := integrable_sq_of_normalized_half hpq.pos hfp hIf
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := integrable_sq_of_normalized_half hpq.symm.pos hgq hIg
  exact (hu2.sub hv2).abs

private lemma integrable_holder_deficit (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    Integrable (fun x ↦ p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2 -
      |f x * g x| / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q))) μ := by
  intro u v
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := integrable_sq_of_normalized_half hpq.pos hfp hIf
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := integrable_sq_of_normalized_half hpq.symm.pos hgq hIg
  have hfg : Integrable (fun x ↦ |f x * g x|) μ :=
    integrable_abs_mul_of_integrable_rpow hpq hf hg hfp hgq
  exact ((hu2.const_mul p⁻¹).add (hv2.const_mul q⁻¹)).sub (hfg.div_const _)

private lemma integral_holder_deficit_eq (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    ∫ x, (p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2 -
        |f x * g x| / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q))) ∂μ =
      1 - (∫ x, |f x * g x| ∂μ) /
        ((∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) := by
  intro u v
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := integrable_sq_of_normalized_half hpq.pos hfp hIf
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := integrable_sq_of_normalized_half hpq.symm.pos hgq hIg
  have hfg : Integrable (fun x ↦ |f x * g x|) μ :=
    integrable_abs_mul_of_integrable_rpow hpq hf hg hfp hgq
  have hsum_int : Integrable (fun x ↦ p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2) μ :=
    (hu2.const_mul p⁻¹).add (hv2.const_mul q⁻¹)
  have hsub := integral_sub hsum_int (hfg.div_const
    ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q)))
  have hadd := integral_add (hu2.const_mul p⁻¹) (hv2.const_mul q⁻¹)
  change ∫ x, (p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2 -
      |f x * g x| / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q))) ∂μ =
    (∫ x, p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2 ∂μ) -
      ∫ x, |f x * g x| / ((∫ z, |f z| ^ p ∂μ) ^ (1 / p) * (∫ z, |g z| ^ q ∂μ) ^ (1 / q)) ∂μ at hsub
  change ∫ x, p⁻¹ * u x ^ 2 + q⁻¹ * v x ^ 2 ∂μ =
    (∫ x, p⁻¹ * u x ^ 2 ∂μ) + ∫ x, q⁻¹ * v x ^ 2 ∂μ at hadd
  rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_div,
    integral_sq_normalized_half_eq_one hpq.pos hIf,
    integral_sq_normalized_half_eq_one hpq.symm.pos hIg,
    mul_one, mul_one, hpq.inv_add_inv_eq_one]

/-- **Aldaz's quantitative stability of Hölder's inequality (lower bound)**: for conjugate
exponents `p, q`, positive `Lᵖ` and `Lᵠ` norms, and `u := |f| ^ (p / 2) / ‖f‖_p ^ (p / 2)`,
`v := |g| ^ (q / 2) / ‖g‖_q ^ (q / 2)`,
`min p⁻¹ q⁻¹ * ∫ (u - v) ^ 2 ∂μ ≤ 1 - (∫ |f * g| ∂μ) / (‖f‖_p * ‖g‖_q)`. -/
theorem min_mul_integral_sub_sq_le_one_sub_div_holder (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    min p⁻¹ q⁻¹ * ∫ x, (u x - v x) ^ 2 ∂μ ≤
      1 - (∫ x, |f x * g x| ∂μ) /
        ((∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) := by
  intro u v
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  have hsub := integrable_holderNormalized_sub_sq hpq hf hg hfp hgq hf_pos hg_pos
  have hdef_int := integrable_holder_deficit hpq hf hg hfp hgq hf_pos hg_pos
  rw [← integral_const_mul, ← integral_holder_deficit_eq hpq hf hg hfp hgq hf_pos hg_pos]
  exact integral_mono (hsub.const_mul _) hdef_int
    fun x ↦ (holder_normalized_pointwise_bounds hpq hIf hIg x).1

/-- **Aldaz's quantitative stability of Hölder's inequality (upper bound)**: for conjugate
exponents `p, q`, positive `Lᵖ` and `Lᵠ` norms, and `u := |f| ^ (p / 2) / ‖f‖_p ^ (p / 2)`,
`v := |g| ^ (q / 2) / ‖g‖_q ^ (q / 2)`,
`1 - (∫ |f * g| ∂μ) / (‖f‖_p * ‖g‖_q) ≤ max p⁻¹ q⁻¹ * ∫ (u - v) ^ 2 ∂μ`. -/
theorem one_sub_div_holder_le_max_mul_integral_sub_sq (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    1 - (∫ x, |f x * g x| ∂μ) /
        ((∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) ≤
      max p⁻¹ q⁻¹ * ∫ x, (u x - v x) ^ 2 ∂μ := by
  intro u v
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  have hsub := integrable_holderNormalized_sub_sq hpq hf hg hfp hgq hf_pos hg_pos
  have hdef_int := integrable_holder_deficit hpq hf hg hfp hgq hf_pos hg_pos
  rw [← integral_const_mul, ← integral_holder_deficit_eq hpq hf hg hfp hgq hf_pos hg_pos]
  exact integral_mono hdef_int (hsub.const_mul _)
    fun x ↦ (holder_normalized_pointwise_bounds hpq hIf hIg x).2

/-- **Cauchy–Schwarz $L^1$-to-$L^2$ stability bridge**: if `u^2, v^2 ∈ L¹(μ)` with `∫ u^2 ∂μ ≤ 1`
and `∫ v^2 ∂μ ≤ 1`, then `∫ |u^2 - v^2| ∂μ ≤ 2 * √(∫ (u - v)^2 ∂μ)`. -/
theorem integral_abs_sq_sub_sq_le_two_mul_sqrt {u v : Ω → ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ)
    (hu_norm : ∫ x, u x ^ 2 ∂μ ≤ 1) (hv_norm : ∫ x, v x ^ 2 ∂μ ≤ 1) :
    ∫ x, |u x ^ 2 - v x ^ 2| ∂μ ≤ 2 * √(∫ x, (u x - v x) ^ 2 ∂μ) := by
  have hsub2 : Integrable (fun x ↦ |(u x - v x)| ^ (2 : ℝ)) μ := by
    refine ((hu2.const_mul 2).add (hv2.const_mul 2)).mono'
      (((continuous_abs.comp_aestronglyMeasurable (hu.sub hv)).aemeasurable.pow_const
        2).aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.rpow_two, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u x + v x)]
  have hadd2 : Integrable (fun x ↦ |(u x + v x)| ^ (2 : ℝ)) μ := by
    refine ((hu2.const_mul 2).add (hv2.const_mul 2)).mono'
      (((continuous_abs.comp_aestronglyMeasurable (hu.add hv)).aemeasurable.pow_const
        2).aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.rpow_two, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u x - v x)]
  have hhold := integral_abs_mul_le_rpow_mul_rpow Real.HolderConjugate.two_two
    (hu.sub hv) (hu.add hv) hsub2 hadd2
  have hcongr_lhs : ∫ x, |u x ^ 2 - v x ^ 2| ∂μ = ∫ x, |(u x - v x) * (u x + v x)| ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show u x ^ 2 - v x ^ 2 = (u x - v x) * (u x + v x) by ring]
  have hadd_le : ∫ x, |(u x + v x)| ^ (2 : ℝ) ∂μ ≤ 4 := by
    calc
      ∫ x, |(u x + v x)| ^ (2 : ℝ) ∂μ
          ≤ ∫ x, (2 * u x ^ 2 + 2 * v x ^ 2) ∂μ := by
            refine integral_mono hadd2 ((hu2.const_mul 2).add (hv2.const_mul 2)) fun x ↦ ?_
            dsimp only [Pi.add_apply]
            rw [Real.rpow_two, sq_abs]
            nlinarith [sq_nonneg (u x - v x)]
      _ = 2 * ∫ x, u x ^ 2 ∂μ + 2 * ∫ x, v x ^ 2 ∂μ := by
            have hadd := integral_add (hu2.const_mul 2) (hv2.const_mul 2)
            change ∫ x, (2 * u x ^ 2 + 2 * v x ^ 2) ∂μ =
              (∫ x, 2 * u x ^ 2 ∂μ) + ∫ x, 2 * v x ^ 2 ∂μ at hadd
            rw [hadd, integral_const_mul, integral_const_mul]
      _ ≤ 4 := by linarith
  have hadd_sqrt : (∫ x, |(u x + v x)| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow]
    calc
      √(∫ x, |(u x + v x)| ^ (2 : ℝ) ∂μ) ≤ √4 := Real.sqrt_le_sqrt hadd_le
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsub_eq : (∫ x, |(u x - v x)| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      √(∫ x, (u x - v x) ^ 2 ∂μ) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, sq_abs]
  rw [hcongr_lhs]
  calc
    ∫ x, |(u x - v x) * (u x + v x)| ∂μ
        ≤ (∫ x, |(u x - v x)| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫ x, |(u x + v x)| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hhold
    _ ≤ √(∫ x, (u x - v x) ^ 2 ∂μ) * 2 := by
        rw [hsub_eq]
        exact mul_le_mul_of_nonneg_left hadd_sqrt (Real.sqrt_nonneg _)
    _ = 2 * √(∫ x, (u x - v x) ^ 2 ∂μ) := mul_comm _ _

/-- **Cauchy–Schwarz $L^1$-to-$L^2$ stability bridge** specialized to the Hölder-normalized
half-power densities `u x = |f x| ^ (p / 2) / ‖f‖_p ^ (p / 2)` and
`v x = |g x| ^ (q / 2) / ‖g‖_q ^ (q / 2)`. -/
theorem integral_abs_sq_sub_sq_le_two_mul_sqrt_holder (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    ∫ x, |u x ^ 2 - v x ^ 2| ∂μ ≤ 2 * √(∫ x, (u x - v x) ^ 2 ∂μ) := by
  intro u v
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  exact integral_abs_sq_sub_sq_le_two_mul_sqrt
    (aestronglyMeasurable_abs_rpow_div hf _) (aestronglyMeasurable_abs_rpow_div hg _)
    (integrable_sq_of_normalized_half hpq.pos hfp hIf)
    (integrable_sq_of_normalized_half hpq.symm.pos hgq hIg)
    (integral_sq_normalized_half_eq_one hpq.pos hIf).le
    (integral_sq_normalized_half_eq_one hpq.symm.pos hIg).le

private lemma inv_min_inv_eq_max (hp : 0 < p) (hq : 0 < q) : (min p⁻¹ q⁻¹)⁻¹ = max p q := by
  rcases le_total p q with hpq | hqp
  · have hinv : q⁻¹ ≤ p⁻¹ := inv_anti₀ hp hpq
    rw [min_eq_right hinv, inv_inv, max_eq_right hpq]
  · have hinv : p⁻¹ ≤ q⁻¹ := inv_anti₀ hq hqp
    rw [min_eq_left hinv, inv_inv, max_eq_left hqp]

/-- **Quantitative $L^1(\mu)$ density stability from the Hölder ratio deficit**:
`∫ |(|f|^p / ‖f‖_p^p - |g|^q / ‖g‖_q^q)| ∂μ ≤
2 * √(max p q * (1 - ∫ |f * g| ∂μ / (‖f‖_p * ‖g‖_q)))`. -/
theorem integral_abs_rpow_div_sub_rpow_div_le_sqrt_holder (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ)
    (hf_pos : 0 < (∫ x, |f x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : 0 < (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) :
    ∫ x, |(|f x| ^ p / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ p -
        |g x| ^ q / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ q)| ∂μ ≤
      2 * √(max p q * (1 - (∫ x, |f x * g x| ∂μ) /
        ((∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q)))) := by
  have hIf : 0 < ∫ x, |f x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos hf_pos
  have hIg : 0 < ∫ x, |g x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos hg_pos
  let u : Ω → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
  let v : Ω → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
  have hu2_eq (x : Ω) : u x ^ 2 = |f x| ^ p / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ p := by
    dsimp [u]
    rw [normalized_half_sq_eq hpq.pos _ hIf, norm_rpow_eq_integral hpq.pos hIf]
  have hv2_eq (x : Ω) : v x ^ 2 = |g x| ^ q / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ q := by
    dsimp [v]
    rw [normalized_half_sq_eq hpq.symm.pos _ hIg, norm_rpow_eq_integral hpq.symm.pos hIg]
  have hlhs_eq :
      ∫ x, |(|f x| ^ p / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ p -
          |g x| ^ q / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ q)| ∂μ =
        ∫ x, |u x ^ 2 - v x ^ 2| ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← hu2_eq x, ← hv2_eq x]
  have hbridge := integral_abs_sq_sub_sq_le_two_mul_sqrt_holder hpq hf hg hfp hgq hf_pos hg_pos
  have haldaz := min_mul_integral_sub_sq_le_one_sub_div_holder hpq hf hg hfp hgq hf_pos hg_pos
  have hmin_pos : 0 < min p⁻¹ q⁻¹ := lt_min hpq.inv_pos hpq.symm.inv_pos
  have hL2_le :
      ∫ x, (u x - v x) ^ 2 ∂μ ≤
        max p q * (1 - (∫ x, |f x * g x| ∂μ) /
          ((∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q))) := by
    have hmul := mul_le_mul_of_nonneg_left haldaz (inv_nonneg.2 hmin_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hmin_pos.ne', one_mul,
      inv_min_inv_eq_max hpq.pos hpq.symm.pos] at hmul
  rw [hlhs_eq]
  exact hbridge.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2_le) (by norm_num))

end BochnerHolderStability

/-! ### Part 3: Sequential stability of Hölder's inequality -/

section SequentialStability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ}

/-- **Sequential stability of Hölder's inequality**: if a sequence of pairs `(f n, g n)` with
positive `Lᵖ` and `Lᵠ` norms satisfies `(∫ |f n * g n| ∂μ) / (‖f n‖_p * ‖g n‖_q) → 1`, then the
normalized power densities `|f n| ^ p / ‖f n‖_p ^ p` and `|g n| ^ q / ‖g n‖_q ^ q` converge to each
other in `L¹(μ)`. -/
theorem tendsto_integral_abs_rpow_div_sub_rpow_div_zero (hpq : p.HolderConjugate q)
    {f g : ℕ → Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hfp : ∀ n, Integrable (fun x ↦ |f n x| ^ p) μ)
    (hgq : ∀ n, Integrable (fun x ↦ |g n x| ^ q) μ)
    (hf_pos : ∀ n, 0 < (∫ x, |f n x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : ∀ n, 0 < (∫ x, |g n x| ^ q ∂μ) ^ (1 / q))
    (htend : Tendsto (fun n ↦ (∫ x, |f n x * g n x| ∂μ) /
      ((∫ x, |f n x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g n x| ^ q ∂μ) ^ (1 / q))) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ x, |(|f n x| ^ p / ((∫ y, |f n y| ^ p ∂μ) ^ (1 / p)) ^ p -
      |g n x| ^ q / ((∫ y, |g n y| ^ q ∂μ) ^ (1 / q)) ^ q)| ∂μ) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n ↦ 2 * √(max p q * (1 - (∫ x, |f n x * g n x| ∂μ) /
      ((∫ x, |f n x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g n x| ^ q ∂μ) ^ (1 / q))))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n ↦ max p q * (1 - (∫ x, |f n x * g n x| ∂μ) /
        ((∫ x, |f n x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g n x| ^ q ∂μ) ^ (1 / q)))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend).const_mul (max p q)
    simpa using (hzero.sqrt.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
  exact integral_abs_rpow_div_sub_rpow_div_le_sqrt_holder hpq (hf n) (hg n) (hfp n) (hgq n)
    (hf_pos n) (hg_pos n)

/-- **Sequential stability of Hölder's inequality** with `∫ |f n| ^ p ∂μ` and `∫ |g n| ^ q ∂μ`
directly in the denominators. -/
theorem tendsto_integral_abs_rpow_div_integral_sub_zero (hpq : p.HolderConjugate q)
    {f g : ℕ → Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hfp : ∀ n, Integrable (fun x ↦ |f n x| ^ p) μ)
    (hgq : ∀ n, Integrable (fun x ↦ |g n x| ^ q) μ)
    (hf_pos : ∀ n, 0 < (∫ x, |f n x| ^ p ∂μ) ^ (1 / p))
    (hg_pos : ∀ n, 0 < (∫ x, |g n x| ^ q ∂μ) ^ (1 / q))
    (htend : Tendsto (fun n ↦ (∫ x, |f n x * g n x| ∂μ) /
      ((∫ x, |f n x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g n x| ^ q ∂μ) ^ (1 / q))) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ x, |(|f n x| ^ p / ∫ y, |f n y| ^ p ∂μ -
      |g n x| ^ q / ∫ y, |g n y| ^ q ∂μ)| ∂μ) atTop (𝓝 0) := by
  have hmain :=
    tendsto_integral_abs_rpow_div_sub_rpow_div_zero hpq hf hg hfp hgq hf_pos hg_pos htend
  refine hmain.congr fun n ↦ ?_
  have hIf : 0 < ∫ x, |f n x| ^ p ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.pos (hf_pos n)
  have hIg : 0 < ∫ x, |g n x| ^ q ∂μ := integral_abs_rpow_pos_of_norm_pos hpq.symm.pos (hg_pos n)
  rw [norm_rpow_eq_integral hpq.pos hIf, norm_rpow_eq_integral hpq.symm.pos hIg]

end SequentialStability

/-! ### Part 4: Discrete `tsum` specializations over `ℤ` via `Measure.count` -/

section DiscreteIntTsum

variable {p q : ℝ} {a b : ℤ → ℝ}

private lemma integrable_count_int_iff_summable {h : ℤ → ℝ} (hh : ∀ k, 0 ≤ h k) :
    Integrable h (Measure.count : Measure ℤ) ↔ Summable h := by
  rw [integrable_count_iff]
  simp_rw [Real.norm_of_nonneg (hh _)]

private lemma integral_count_int_eq_tsum {h : ℤ → ℝ}
    (hh : Integrable h (Measure.count : Measure ℤ)) :
    ∫ k : ℤ, h k ∂Measure.count = ∑' k : ℤ, h k := by
  rw [integral_countable hh]
  refine tsum_congr fun k ↦ ?_
  rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private lemma aestronglyMeasurable_count_int (h : ℤ → ℝ) :
    AEStronglyMeasurable h (Measure.count : Measure ℤ) :=
  (Measurable.of_discrete (f := h)).aestronglyMeasurable

private lemma integrable_count_abs_rpow {r : ℝ} {h : ℤ → ℝ}
    (hh : Summable (fun k : ℤ ↦ |h k| ^ r)) :
    Integrable (fun k : ℤ ↦ |h k| ^ r) (Measure.count : Measure ℤ) :=
  (integrable_count_int_iff_summable fun _ ↦ by positivity).2 hh

private lemma count_rpow_norm_pos {r : ℝ} {h : ℤ → ℝ}
    (hh_int : Integrable (fun k : ℤ ↦ |h k| ^ r) (Measure.count : Measure ℤ))
    (hh_pos : 0 < (∑' k : ℤ, |h k| ^ r) ^ (1 / r)) :
    0 < (∫ k : ℤ, |h k| ^ r ∂Measure.count) ^ (1 / r) := by
  rwa [integral_count_int_eq_tsum hh_int]

/-- Summability of the `L²`-difference and `L¹`-difference terms in the discrete `ℤ` Hölder
stability inequality. -/
theorem summable_holderNormalized_sub_sq_int (hpq : p.HolderConjugate q)
    (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) (hb : Summable (fun k : ℤ ↦ |b k| ^ q))
    (ha_pos : 0 < (∑' k : ℤ, |a k| ^ p) ^ (1 / p))
    (hb_pos : 0 < (∑' k : ℤ, |b k| ^ q) ^ (1 / q)) :
    let u : ℤ → ℝ := fun k ↦ |a k| ^ (p / 2) / ((∑' j : ℤ, |a j| ^ p) ^ (1 / p)) ^ (p / 2)
    let v : ℤ → ℝ := fun k ↦ |b k| ^ (q / 2) / ((∑' j : ℤ, |b j| ^ q) ^ (1 / q)) ^ (q / 2)
    Summable (fun k : ℤ ↦ |a k * b k|) ∧ Summable (fun k : ℤ ↦ (u k - v k) ^ 2) ∧
      Summable (fun k : ℤ ↦ |u k ^ 2 - v k ^ 2|) := by
  intro u v
  have ha_int := integrable_count_abs_rpow ha
  have hb_int := integrable_count_abs_rpow hb
  have hab_int := integrable_abs_mul_of_integrable_rpow hpq
    (aestronglyMeasurable_count_int a) (aestronglyMeasurable_count_int b) ha_int hb_int
  have hsub_int := integrable_holderNormalized_sub_sq hpq
    (aestronglyMeasurable_count_int a) (aestronglyMeasurable_count_int b)
    ha_int hb_int (count_rpow_norm_pos ha_int ha_pos) (count_rpow_norm_pos hb_int hb_pos)
  have hsq_int := integrable_holderNormalized_sq_sub_sq hpq ha_int hb_int
    (count_rpow_norm_pos ha_int ha_pos) (count_rpow_norm_pos hb_int hb_pos)
  dsimp only [u, v]
  simp_rw [← integral_count_int_eq_tsum ha_int, ← integral_count_int_eq_tsum hb_int]
  refine ⟨?_, ?_, ?_⟩
  · exact (integrable_count_int_iff_summable fun _ ↦ abs_nonneg _).1 hab_int
  · exact (integrable_count_int_iff_summable fun _ ↦ sq_nonneg _).1 hsub_int
  · exact (integrable_count_int_iff_summable fun _ ↦ abs_nonneg _).1 hsq_int

/-- **Discrete `tsum` over `ℤ` Aldaz stability (lower bound)**: via `Measure.count` on `ℤ`. -/
theorem min_mul_tsum_sub_sq_le_one_sub_div_holder_int (hpq : p.HolderConjugate q)
    (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) (hb : Summable (fun k : ℤ ↦ |b k| ^ q))
    (ha_pos : 0 < (∑' k : ℤ, |a k| ^ p) ^ (1 / p))
    (hb_pos : 0 < (∑' k : ℤ, |b k| ^ q) ^ (1 / q)) :
    let u : ℤ → ℝ := fun k ↦ |a k| ^ (p / 2) / ((∑' j : ℤ, |a j| ^ p) ^ (1 / p)) ^ (p / 2)
    let v : ℤ → ℝ := fun k ↦ |b k| ^ (q / 2) / ((∑' j : ℤ, |b j| ^ q) ^ (1 / q)) ^ (q / 2)
    min p⁻¹ q⁻¹ * ∑' k : ℤ, (u k - v k) ^ 2 ≤
      1 - (∑' k : ℤ, |a k * b k|) /
        ((∑' k : ℤ, |a k| ^ p) ^ (1 / p) * (∑' k : ℤ, |b k| ^ q) ^ (1 / q)) := by
  intro u v
  have ha_int := integrable_count_abs_rpow ha
  have hb_int := integrable_count_abs_rpow hb
  have hsum := summable_holderNormalized_sub_sq_int hpq ha hb ha_pos hb_pos
  have hab_int := (integrable_count_int_iff_summable fun _ ↦ abs_nonneg _).2 hsum.1
  have hsub_int := (integrable_count_int_iff_summable fun _ ↦ sq_nonneg _).2 hsum.2.1
  have hmain := min_mul_integral_sub_sq_le_one_sub_div_holder hpq
    (aestronglyMeasurable_count_int a) (aestronglyMeasurable_count_int b)
    ha_int hb_int (count_rpow_norm_pos ha_int ha_pos) (count_rpow_norm_pos hb_int hb_pos)
  dsimp only at hmain
  simp_rw [integral_count_int_eq_tsum ha_int, integral_count_int_eq_tsum hb_int,
    integral_count_int_eq_tsum hab_int] at hmain
  rwa [integral_count_int_eq_tsum hsub_int] at hmain

/-- **Discrete `tsum` over `ℤ` Aldaz stability (upper bound)**: via `Measure.count` on `ℤ`. -/
theorem one_sub_div_holder_le_max_mul_tsum_sub_sq_int (hpq : p.HolderConjugate q)
    (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) (hb : Summable (fun k : ℤ ↦ |b k| ^ q))
    (ha_pos : 0 < (∑' k : ℤ, |a k| ^ p) ^ (1 / p))
    (hb_pos : 0 < (∑' k : ℤ, |b k| ^ q) ^ (1 / q)) :
    let u : ℤ → ℝ := fun k ↦ |a k| ^ (p / 2) / ((∑' j : ℤ, |a j| ^ p) ^ (1 / p)) ^ (p / 2)
    let v : ℤ → ℝ := fun k ↦ |b k| ^ (q / 2) / ((∑' j : ℤ, |b j| ^ q) ^ (1 / q)) ^ (q / 2)
    1 - (∑' k : ℤ, |a k * b k|) /
        ((∑' k : ℤ, |a k| ^ p) ^ (1 / p) * (∑' k : ℤ, |b k| ^ q) ^ (1 / q)) ≤
      max p⁻¹ q⁻¹ * ∑' k : ℤ, (u k - v k) ^ 2 := by
  intro u v
  have ha_int := integrable_count_abs_rpow ha
  have hb_int := integrable_count_abs_rpow hb
  have hsum := summable_holderNormalized_sub_sq_int hpq ha hb ha_pos hb_pos
  have hab_int := (integrable_count_int_iff_summable fun _ ↦ abs_nonneg _).2 hsum.1
  have hsub_int := (integrable_count_int_iff_summable fun _ ↦ sq_nonneg _).2 hsum.2.1
  have hmain := one_sub_div_holder_le_max_mul_integral_sub_sq hpq
    (aestronglyMeasurable_count_int a) (aestronglyMeasurable_count_int b)
    ha_int hb_int (count_rpow_norm_pos ha_int ha_pos) (count_rpow_norm_pos hb_int hb_pos)
  dsimp only at hmain
  simp_rw [integral_count_int_eq_tsum ha_int, integral_count_int_eq_tsum hb_int,
    integral_count_int_eq_tsum hab_int] at hmain
  rwa [integral_count_int_eq_tsum hsub_int] at hmain

/-- **Discrete `tsum` over `ℤ` Cauchy–Schwarz $L^1$-to-$L^2$ stability bridge**. -/
theorem tsum_abs_sq_sub_sq_le_two_mul_sqrt_int {u v : ℤ → ℝ}
    (hu2 : Summable (fun k : ℤ ↦ u k ^ 2)) (hv2 : Summable (fun k : ℤ ↦ v k ^ 2))
    (hu_norm : ∑' k : ℤ, u k ^ 2 ≤ 1) (hv_norm : ∑' k : ℤ, v k ^ 2 ≤ 1) :
    ∑' k : ℤ, |u k ^ 2 - v k ^ 2| ≤ 2 * √(∑' k : ℤ, (u k - v k) ^ 2) := by
  have hu2_int : Integrable (fun k : ℤ ↦ u k ^ 2) Measure.count :=
    (integrable_count_int_iff_summable fun _ ↦ sq_nonneg _).2 hu2
  have hv2_int : Integrable (fun k : ℤ ↦ v k ^ 2) Measure.count :=
    (integrable_count_int_iff_summable fun _ ↦ sq_nonneg _).2 hv2
  have hu_norm' : ∫ k : ℤ, u k ^ 2 ∂Measure.count ≤ 1 := by
    rwa [integral_count_int_eq_tsum hu2_int]
  have hv_norm' : ∫ k : ℤ, v k ^ 2 ∂Measure.count ≤ 1 := by
    rwa [integral_count_int_eq_tsum hv2_int]
  have hdiff_int : Integrable (fun k : ℤ ↦ |u k ^ 2 - v k ^ 2|) Measure.count :=
    (hu2_int.sub hv2_int).abs
  have hsub_int : Integrable (fun k : ℤ ↦ (u k - v k) ^ 2) Measure.count := by
    refine ((hu2_int.const_mul 2).add (hv2_int.const_mul 2)).mono'
      (aestronglyMeasurable_count_int _) ?_
    filter_upwards with k
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u k + v k)]
  have hmain := integral_abs_sq_sub_sq_le_two_mul_sqrt
    (aestronglyMeasurable_count_int u) (aestronglyMeasurable_count_int v)
    hu2_int hv2_int hu_norm' hv_norm'
  rwa [integral_count_int_eq_tsum hdiff_int, integral_count_int_eq_tsum hsub_int] at hmain

/-- **Discrete `tsum` over `ℤ` quantitative $\ell^1(\mathbb{Z})$ density stability bound**. -/
theorem tsum_abs_rpow_div_sub_rpow_div_le_sqrt_holder_int (hpq : p.HolderConjugate q)
    (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) (hb : Summable (fun k : ℤ ↦ |b k| ^ q))
    (ha_pos : 0 < (∑' k : ℤ, |a k| ^ p) ^ (1 / p))
    (hb_pos : 0 < (∑' k : ℤ, |b k| ^ q) ^ (1 / q)) :
    ∑' k : ℤ, |(|a k| ^ p / ((∑' j : ℤ, |a j| ^ p) ^ (1 / p)) ^ p -
        |b k| ^ q / ((∑' j : ℤ, |b j| ^ q) ^ (1 / q)) ^ q)| ≤
      2 * √(max p q * (1 - (∑' k : ℤ, |a k * b k|) /
        ((∑' k : ℤ, |a k| ^ p) ^ (1 / p) * (∑' k : ℤ, |b k| ^ q) ^ (1 / q)))) := by
  have ha_int := integrable_count_abs_rpow ha
  have hb_int := integrable_count_abs_rpow hb
  have hsum := summable_holderNormalized_sub_sq_int hpq ha hb ha_pos hb_pos
  have hab_int := (integrable_count_int_iff_summable fun _ ↦ abs_nonneg _).2 hsum.1
  have hdiff_int : Integrable (fun k : ℤ ↦
      |(|a k| ^ p / ((∫ j : ℤ, |a j| ^ p ∂Measure.count) ^ (1 / p)) ^ p -
        |b k| ^ q / ((∫ j : ℤ, |b j| ^ q ∂Measure.count) ^ (1 / q)) ^ q)|) Measure.count :=
    ((ha_int.div_const _).sub (hb_int.div_const _)).abs
  have hmain := integral_abs_rpow_div_sub_rpow_div_le_sqrt_holder hpq
    (aestronglyMeasurable_count_int a) (aestronglyMeasurable_count_int b)
    ha_int hb_int (count_rpow_norm_pos ha_int ha_pos) (count_rpow_norm_pos hb_int hb_pos)
  rw [integral_count_int_eq_tsum hdiff_int, integral_count_int_eq_tsum ha_int,
    integral_count_int_eq_tsum hb_int, integral_count_int_eq_tsum hab_int] at hmain
  exact hmain

/-- **Discrete `tsum` over `ℤ` sequential stability of Hölder's inequality**. -/
theorem tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int (hpq : p.HolderConjugate q)
    {a b : ℕ → ℤ → ℝ}
    (ha : ∀ n, Summable (fun k : ℤ ↦ |a n k| ^ p))
    (hb : ∀ n, Summable (fun k : ℤ ↦ |b n k| ^ q))
    (ha_pos : ∀ n, 0 < (∑' k : ℤ, |a n k| ^ p) ^ (1 / p))
    (hb_pos : ∀ n, 0 < (∑' k : ℤ, |b n k| ^ q) ^ (1 / q))
    (htend : Tendsto (fun n ↦ (∑' k : ℤ, |a n k * b n k|) /
      ((∑' k : ℤ, |a n k| ^ p) ^ (1 / p) * (∑' k : ℤ, |b n k| ^ q) ^ (1 / q))) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∑' k : ℤ, |(|a n k| ^ p / ((∑' j : ℤ, |a n j| ^ p) ^ (1 / p)) ^ p -
      |b n k| ^ q / ((∑' j : ℤ, |b n j| ^ q) ^ (1 / q)) ^ q)|) atTop (𝓝 0) := by
  have ha_int (n : ℕ) := integrable_count_abs_rpow (ha n)
  have hb_int (n : ℕ) := integrable_count_abs_rpow (hb n)
  have htend' : Tendsto (fun n ↦ (∫ k : ℤ, |a n k * b n k| ∂Measure.count) /
      ((∫ k : ℤ, |a n k| ^ p ∂Measure.count) ^ (1 / p) *
        (∫ k : ℤ, |b n k| ^ q ∂Measure.count) ^ (1 / q))) atTop (𝓝 1) := by
    refine htend.congr fun n ↦ ?_
    have hsum := summable_holderNormalized_sub_sq_int hpq (ha n) (hb n) (ha_pos n) (hb_pos n)
    have hab_int := (integrable_count_int_iff_summable fun _ ↦ abs_nonneg _).2 hsum.1
    rw [integral_count_int_eq_tsum (ha_int n), integral_count_int_eq_tsum (hb_int n),
      integral_count_int_eq_tsum hab_int]
  have hmain := tendsto_integral_abs_rpow_div_sub_rpow_div_zero hpq
    (fun n ↦ aestronglyMeasurable_count_int (a n))
    (fun n ↦ aestronglyMeasurable_count_int (b n)) ha_int hb_int
    (fun n ↦ count_rpow_norm_pos (ha_int n) (ha_pos n))
    (fun n ↦ count_rpow_norm_pos (hb_int n) (hb_pos n)) htend'
  refine hmain.congr fun n ↦ ?_
  have hdiff_int : Integrable (fun k : ℤ ↦
      |(|a n k| ^ p / ((∫ j : ℤ, |a n j| ^ p ∂Measure.count) ^ (1 / p)) ^ p -
        |b n k| ^ q / ((∫ j : ℤ, |b n j| ^ q ∂Measure.count) ^ (1 / q)) ^ q)|) Measure.count :=
    (((ha_int n).div_const _).sub ((hb_int n).div_const _)).abs
  rw [integral_count_int_eq_tsum hdiff_int, integral_count_int_eq_tsum (ha_int n),
    integral_count_int_eq_tsum (hb_int n)]

end DiscreteIntTsum

/-! ### Part 5: Equality, strict separation, sharpness, and sequential witnesses -/

section Witnesses

/-- Equality witness for the scalar Young-stability inequality at `α = 1 / 2`: for all `s, t ≥ 0`,
both the lower and upper bounds collapse to `(1 / 2) * (s - t) ^ 2`. -/
theorem young_stability_eq_witness_half {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min (1 / 2 : ℝ) (1 - 1 / 2) * (s - t) ^ 2 =
        (1 / 2 : ℝ) * s ^ 2 + (1 - 1 / 2) * t ^ 2 -
          s ^ (2 * (1 / 2 : ℝ)) * t ^ (2 * (1 - 1 / 2 : ℝ)) ∧
      (1 / 2 : ℝ) * s ^ 2 + (1 - 1 / 2) * t ^ 2 -
          s ^ (2 * (1 / 2 : ℝ)) * t ^ (2 * (1 - 1 / 2 : ℝ)) =
        max (1 / 2 : ℝ) (1 - 1 / 2) * (s - t) ^ 2 := by
  have hlo := min_mul_sub_sq_le_add_sub_rpow_mul (α := 1 / 2) (by norm_num) (by norm_num) hs ht
  have hhi := add_sub_rpow_mul_le_max_mul_sub_sq (α := 1 / 2) (by norm_num) (by norm_num) hs ht
  simp only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, show 2 * (1 - 1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one] at hlo hhi ⊢
  norm_num at hlo hhi ⊢
  exact ⟨by linarith, by linarith⟩

/-- Strict separation witness for the scalar Young-stability inequality at `α = 1 / 4`, `s = 4`,
`t = 1`: `9 / 4 < 11 / 4 < 27 / 4`. -/
theorem young_stability_strict_witness :
    min (1 / 4 : ℝ) (1 - 1 / 4) * ((4 : ℝ) - 1) ^ 2 <
        (1 / 4 : ℝ) * (4 : ℝ) ^ 2 + (1 - 1 / 4) * (1 : ℝ) ^ 2 -
          (4 : ℝ) ^ (2 * (1 / 4 : ℝ)) * (1 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) ∧
      (1 / 4 : ℝ) * (4 : ℝ) ^ 2 + (1 - 1 / 4) * (1 : ℝ) ^ 2 -
          (4 : ℝ) ^ (2 * (1 / 4 : ℝ)) * (1 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) <
        max (1 / 4 : ℝ) (1 - 1 / 4) * ((4 : ℝ) - 1) ^ 2 := by
  have h4 : (4 : ℝ) ^ (2 * (1 / 4 : ℝ)) = 2 := by
    rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, Real.one_rpow]
  norm_num

/-- Sharpness witness for the scalar Young-stability constants `min α (1 - α)` and `max α (1 - α)`
at `α = 1 / 4`: the lower bound is attained at `(s, t) = (1, 0)` and the upper bound is attained
at `(s, t) = (0, 1)`. -/
theorem young_stability_sharpness_witness :
    min (1 / 4 : ℝ) (1 - 1 / 4) * ((1 : ℝ) - 0) ^ 2 =
        (1 / 4 : ℝ) * (1 : ℝ) ^ 2 + (1 - 1 / 4) * (0 : ℝ) ^ 2 -
          (1 : ℝ) ^ (2 * (1 / 4 : ℝ)) * (0 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) ∧
      (1 / 4 : ℝ) * (0 : ℝ) ^ 2 + (1 - 1 / 4) * (1 : ℝ) ^ 2 -
          (0 : ℝ) ^ (2 * (1 / 4 : ℝ)) * (1 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) =
        max (1 / 4 : ℝ) (1 - 1 / 4) * ((0 : ℝ) - 1) ^ 2 := by
  rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  norm_num

/-- Equality witness for Aldaz's Hölder stability on `Bool` with counting measure: for `p = q = 2`,
`f b = if b then 2 else 1`, and `g b = if b then 4 else 2`, both stability bounds and the `L¹`
normalized density difference equal `0`. -/
theorem holder_stability_eq_witness_bool :
    let μ : Measure Bool := Measure.count
    let f : Bool → ℝ := fun b ↦ if b then 2 else 1
    let g : Bool → ℝ := fun b ↦ if b then 4 else 2
    let u : Bool → ℝ := fun b ↦
      |f b| ^ ((2 : ℝ) / 2) / ((∫ y, |f y| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ ((2 : ℝ) / 2)
    let v : Bool → ℝ := fun b ↦
      |g b| ^ ((2 : ℝ) / 2) / ((∫ y, |g y| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ ((2 : ℝ) / 2)
    (min (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ * ∫ b, (u b - v b) ^ 2 ∂μ = 0) ∧
      (1 - (∫ b, |f b * g b| ∂μ) /
        ((∫ b, |f b| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ b, |g b| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) = 0) ∧
      (∫ b, |u b ^ 2 - v b ^ 2| ∂μ = 0) := by
  intro μ f g u v
  have hf_int : ∫ b, |f b| ^ (2 : ℝ) ∂μ = 5 := by
    dsimp [μ]
    rw [integral_count, Fintype.sum_bool]
    simp [f]
    norm_num
  have hg_int : ∫ b, |g b| ^ (2 : ℝ) ∂μ = 20 := by
    dsimp [μ]
    rw [integral_count, Fintype.sum_bool]
    simp [g]
    norm_num
  have hfg_int : ∫ b, |f b * g b| ∂μ = 10 := by
    dsimp [μ]
    rw [integral_count, Fintype.sum_bool]
    simp [f, g]
    norm_num
  have h20 : (20 : ℝ) ^ (1 / (2 : ℝ)) = 2 * (5 : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, show (20 : ℝ) = 2 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have huv_eq (b : Bool) : u b = v b := by
    dsimp [u, v]
    rw [hf_int, hg_int, h20]
    cases b <;> simp [f, g] <;> ring
  have hnorm_prod :
      (∫ b, |f b| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ b, |g b| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 10 := by
    rw [hf_int, hg_int, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num),
      show (5 : ℝ) * 20 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · simp [huv_eq]
  · rw [hfg_int, hnorm_prod]
    norm_num
  · simp [huv_eq]

/-- Strict separation witness for Aldaz's Hölder stability on `Bool` with counting measure for
conjugate exponents `p = 4`, `q = 4 / 3`, `f b = if b then 1 else 0`, `g b = 1`:
both the lower and upper stability inequalities are strict. -/
theorem holder_stability_strict_witness_bool :
    let μ : Measure Bool := Measure.count
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    let g : Bool → ℝ := fun _ ↦ 1
    let p : ℝ := 4
    let q : ℝ := 4 / 3
    let u : Bool → ℝ := fun b ↦ |f b| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : Bool → ℝ := fun b ↦ |g b| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    min p⁻¹ q⁻¹ * ∫ b, (u b - v b) ^ 2 ∂μ <
        1 - (∫ b, |f b * g b| ∂μ) /
          ((∫ b, |f b| ^ p ∂μ) ^ (1 / p) * (∫ b, |g b| ^ q ∂μ) ^ (1 / q)) ∧
      1 - (∫ b, |f b * g b| ∂μ) /
          ((∫ b, |f b| ^ p ∂μ) ^ (1 / p) * (∫ b, |g b| ^ q ∂μ) ^ (1 / q)) <
        max p⁻¹ q⁻¹ * ∫ b, (u b - v b) ^ 2 ∂μ := by
  intro μ f g p q u v
  have hf_int : ∫ b, |f b| ^ p ∂μ = 1 := by
    dsimp [μ]
    rw [integral_count, Fintype.sum_bool]
    simp [f, p]
  have hg_int : ∫ b, |g b| ^ q ∂μ = 2 := by
    dsimp [μ]
    rw [integral_count, Fintype.sum_bool]
    simp [g]
    norm_num
  have hfg_int : ∫ b, |f b * g b| ∂μ = 1 := by
    dsimp [μ]
    rw [integral_count, Fintype.sum_bool]
    simp [f, g]
  let t : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht4 : t ^ 4 = 1 / 2 := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ht_lo : (0.84 : ℝ) < t := by
    have hpow : (0.84 : ℝ) ^ 4 < t ^ 4 := by rw [ht4]; norm_num
    by_contra hle
    have h1 : t ^ 4 ≤ (0.84 : ℝ) ^ 4 := pow_le_pow_left₀ ht_pos.le (not_lt.1 hle) 4
    linarith
  have ht_hi : t < (0.85 : ℝ) := by
    have hpow : t ^ 4 < (0.85 : ℝ) ^ 4 := by rw [ht4]; norm_num
    by_contra hle
    have h1 : (0.85 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hle) 4
    linarith
  have h2q : ((2 : ℝ) ^ (1 / q))⁻¹ = t ^ 3 := by
    rw [show 1 / q = (3 : ℝ) / 4 by norm_num [q], ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2q_half : (((2 : ℝ) ^ (1 / q)) ^ (q / 2))⁻¹ = t ^ 2 := by
    rw [← Real.rpow_mul (by norm_num),
      show (1 / q) * (q / 2) = 1 / 2 by field_simp [show q ≠ 0 by norm_num [q]],
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdef_eq :
      1 - (∫ b, |f b * g b| ∂μ) /
          ((∫ b, |f b| ^ p ∂μ) ^ (1 / p) * (∫ b, |g b| ^ q ∂μ) ^ (1 / q)) =
        1 - t ^ 3 := by
    rw [hf_int, hg_int, hfg_int, Real.one_rpow, one_mul, div_eq_mul_inv, one_mul, h2q]
  have hl2_eq : ∫ b, (u b - v b) ^ 2 ∂μ = 2 - 2 * t ^ 2 := by
    dsimp [μ]
    rw [integral_count, Fintype.sum_bool]
    have hp2 : p / 2 = 2 := by norm_num [p]
    have hut : u true = 1 := by
      dsimp [u]
      rw [hf_int, hp2, Real.one_rpow, Real.one_rpow, div_one]
      simp [f]
    have huf : u false = 0 := by
      dsimp [u]
      rw [hf_int, hp2, Real.one_rpow, Real.one_rpow, div_one]
      simp [f]
    have hv_val (b : Bool) : v b = t ^ 2 := by
      dsimp [v]
      rw [hg_int]
      simp only [g, abs_one, Real.one_rpow, div_eq_mul_inv, one_mul]
      convert h2q_half using 2
      norm_num [q]
    rw [hut, huf, hv_val true]
    ring_nf
    rw [ht4]
    ring
  have hmin_eq : min p⁻¹ q⁻¹ = 1 / 4 := by norm_num [p, q]
  have hmax_eq : max p⁻¹ q⁻¹ = 3 / 4 := by norm_num [p, q]
  rw [hdef_eq, hl2_eq, hmin_eq, hmax_eq]
  constructor
  · nlinarith [mul_self_nonneg t]
  · nlinarith [mul_self_nonneg t]

/-- Rational strict-separation witness on `[0, 1]` with Lebesgue measure for `p = 4`, `q = 4 / 3`,
`f = 1_{[0, 1 / 16]}`, `g = 1`: `3 / 8 < 7 / 8 < 9 / 8`. -/
theorem holder_stability_strict_witness_Icc :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ := (Icc (0 : ℝ) (1 / 16)).indicator (fun _ ↦ 1)
    let g : ℝ → ℝ := fun _ ↦ 1
    let p : ℝ := 4
    let q : ℝ := 4 / 3
    let u : ℝ → ℝ := fun x ↦ |f x| ^ (p / 2) / ((∫ y, |f y| ^ p ∂μ) ^ (1 / p)) ^ (p / 2)
    let v : ℝ → ℝ := fun x ↦ |g x| ^ (q / 2) / ((∫ y, |g y| ^ q ∂μ) ^ (1 / q)) ^ (q / 2)
    min p⁻¹ q⁻¹ * ∫ x, (u x - v x) ^ 2 ∂μ = 3 / 8 ∧
      1 - (∫ x, |f x * g x| ∂μ) /
          ((∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q)) = 7 / 8 ∧
      max p⁻¹ q⁻¹ * ∫ x, (u x - v x) ^ 2 ∂μ = 9 / 8 := by
  intro μ f g p q u v
  have hsub : Icc (0 : ℝ) (1 / 16) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num)
  have hvol_unit : (volume (Icc (0 : ℝ) 1)).toReal = 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hvol_sub : μ.real (Icc (0 : ℝ) (1 / 16)) = 1 / 16 := by
    rw [Measure.real_def, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hsub,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hf_int : ∫ x, |f x| ^ p ∂μ = 1 / 16 := by
    have hfun : (fun x ↦ |f x| ^ p) = (Icc (0 : ℝ) (1 / 16)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      dsimp [f, p]
      by_cases hx : x ∈ Icc (0 : ℝ) (1 / 16)
      · simp only [Set.indicator_of_mem hx]; norm_num
      · simp only [Set.indicator_of_notMem hx]; norm_num
    rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    exact hvol_sub
  have hg_int : ∫ x, |g x| ^ q ∂μ = 1 := by
    have hfun : (fun x ↦ |g x| ^ q) = fun _ ↦ (1 : ℝ) := by
      ext x; simp [g]
    rw [hfun, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ]
    exact hvol_unit
  have hfg_int : ∫ x, |f x * g x| ∂μ = 1 / 16 := by
    have hfun : (fun x ↦ |f x * g x|) = (Icc (0 : ℝ) (1 / 16)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      dsimp [f, g]
      by_cases hx : x ∈ Icc (0 : ℝ) (1 / 16)
      · simp only [Set.indicator_of_mem hx]; norm_num
      · simp only [Set.indicator_of_notMem hx]; norm_num
    rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    exact hvol_sub
  have hnorm_f : (1 / 16 : ℝ) ^ (1 / p) = 1 / 2 := by
    rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num [p]
  have hnorm_f_half : ((1 / 16 : ℝ) ^ (1 / p)) ^ (p / 2) = 1 / 4 := by
    rw [hnorm_f]
    norm_num [p]
  have hl2_eq : ∫ x, (u x - v x) ^ 2 ∂μ = 3 / 2 := by
    have hp2 : p / 2 = 2 := by norm_num [p]
    have hu_eq : u = (Icc (0 : ℝ) (1 / 16)).indicator (fun _ ↦ (4 : ℝ)) := by
      ext x
      dsimp [u, f]
      rw [hf_int, hnorm_f_half, hp2]
      by_cases hx : x ∈ Icc (0 : ℝ) (1 / 16)
      · simp only [Set.indicator_of_mem hx]; norm_num
      · simp only [Set.indicator_of_notMem hx]; norm_num
    have hv_eq : v = fun _ ↦ (1 : ℝ) := by
      ext x
      dsimp [v]
      rw [hg_int]
      simp [g]
    have hfun : (fun x ↦ (u x - v x) ^ 2) =
        fun x ↦ (Icc (0 : ℝ) (1 / 16)).indicator (fun _ ↦ (8 : ℝ)) x + 1 := by
      ext x
      rw [hu_eq, hv_eq]
      by_cases hx : x ∈ Icc (0 : ℝ) (1 / 16)
      · simp only [Set.indicator_of_mem hx]; norm_num
      · simp only [Set.indicator_of_notMem hx]; norm_num
    have hind_int : Integrable ((Icc (0 : ℝ) (1 / 16)).indicator (fun _ ↦ (8 : ℝ))) μ := by
      rw [integrable_indicator_iff measurableSet_Icc]
      have hfin : μ (Icc (0 : ℝ) (1 / 16)) < ⊤ := by
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hsub]
        exact measure_Icc_lt_top
      exact integrableOn_const hfin.ne
    have hfin_univ : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
    rw [hfun, integral_add hind_int h1_int, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, integral_const, smul_eq_mul, mul_one]
    have hvol_all : μ.real univ = 1 := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
      exact hvol_unit
    rw [hvol_sub, hvol_all]
    norm_num
  have hmin_eq : min p⁻¹ q⁻¹ = 1 / 4 := by norm_num [p, q]
  have hmax_eq : max p⁻¹ q⁻¹ = 3 / 4 := by norm_num [p, q]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmin_eq, hl2_eq]; norm_num
  · rw [hf_int, hg_int, hfg_int, hnorm_f, Real.one_rpow]; norm_num
  · rw [hmax_eq, hl2_eq]; norm_num

/-- Discrete `tsum` over `ℤ` rational strict-separation witness for `p = 4`, `q = 4 / 3`,
`a = 1_{0}`, `b = 1_{[0, 16) ∩ ℤ}`: `3 / 8 < 7 / 8 < 9 / 8` and `15 / 8 ≤ 2 * √(3 / 2)`. -/
theorem tsum_holder_stability_strict_witness_int :
    let a : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let b : ℤ → ℝ := fun k ↦ if 0 ≤ k ∧ k < 16 then 1 else 0
    let p : ℝ := 4
    let q : ℝ := 4 / 3
    let u : ℤ → ℝ := fun k ↦ |a k| ^ (p / 2) / ((∑' j : ℤ, |a j| ^ p) ^ (1 / p)) ^ (p / 2)
    let v : ℤ → ℝ := fun k ↦ |b k| ^ (q / 2) / ((∑' j : ℤ, |b j| ^ q) ^ (1 / q)) ^ (q / 2)
    min p⁻¹ q⁻¹ * ∑' k : ℤ, (u k - v k) ^ 2 = 3 / 8 ∧
      1 - (∑' k : ℤ, |a k * b k|) /
          ((∑' k : ℤ, |a k| ^ p) ^ (1 / p) * (∑' k : ℤ, |b k| ^ q) ^ (1 / q)) = 7 / 8 ∧
      max p⁻¹ q⁻¹ * ∑' k : ℤ, (u k - v k) ^ 2 = 9 / 8 ∧
      ∑' k : ℤ, |u k ^ 2 - v k ^ 2| = 15 / 8 := by
  intro a b p q u v
  let S : Finset ℤ := Finset.Ico 0 16
  have hS_card : S.card = 16 := by decide
  have ha_sum : ∑' k : ℤ, |a k| ^ p = 1 := by
    have hfun : (fun k : ℤ ↦ |a k| ^ p) = fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [a, hk, p]
    rw [hfun, tsum_ite_eq]
  have hb_sum : ∑' k : ℤ, |b k| ^ q = 16 := by
    have hfun : (fun k : ℤ ↦ |b k| ^ q) = fun k ↦ if k ∈ S then (1 : ℝ) else 0 := by
      ext k
      by_cases hk : k ∈ S
      · have hk' : 0 ≤ k ∧ k < 16 := Finset.mem_Ico.1 hk
        simp [b, hk, hk']
      · have hk' : ¬(0 ≤ k ∧ k < 16) := fun h ↦ hk (Finset.mem_Ico.2 h)
        simp [b, hk, hk', Real.zero_rpow (by norm_num [q] : q ≠ 0)]
    rw [hfun, tsum_eq_sum (s := S) fun k hk ↦ by simp [hk]]
    simp [Finset.sum_ite_mem, hS_card]
  have hab_sum : ∑' k : ℤ, |a k * b k| = 1 := by
    have hfun : (fun k : ℤ ↦ |a k * b k|) = fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [a, b]
      · simp [a, hk]
    rw [hfun, tsum_ite_eq]
  have h16_norm : (16 : ℝ) ^ (1 / q) = 8 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num [q]
  have h16_half : ((16 : ℝ) ^ (1 / q)) ^ (q / 2) = 4 := by
    rw [h16_norm, show q / 2 = (2 : ℝ) / 3 by norm_num [q],
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hu_eval (k : ℤ) : u k = if k = 0 then 1 else 0 := by
    dsimp [u]
    rw [ha_sum, Real.one_rpow, Real.one_rpow, div_one]
    by_cases hk : k = 0 <;> simp [a, hk, Real.zero_rpow (by norm_num [p] : p / 2 ≠ 0)]
  have hv_eval (k : ℤ) : v k = if k ∈ S then 1 / 4 else 0 := by
    dsimp [v]
    rw [hb_sum, h16_half]
    by_cases hk : k ∈ S
    · have hk' : 0 ≤ k ∧ k < 16 := Finset.mem_Ico.1 hk
      simp [b, hk, hk']
    · have hk' : ¬(0 ≤ k ∧ k < 16) := fun h ↦ hk (Finset.mem_Ico.2 h)
      simp [b, hk, hk', Real.zero_rpow (by norm_num [q] : q / 2 ≠ 0)]
  have hl2_sum : ∑' k : ℤ, (u k - v k) ^ 2 = 3 / 2 := by
    have hsupp : ∀ k ∉ S, (u k - v k) ^ 2 = 0 := by
      intro k hk
      have hk0 : k ≠ 0 := fun h ↦ hk (by subst h; decide)
      simp [hu_eval, hv_eval, hk0, hk]
    rw [tsum_eq_sum hsupp,
      ← Finset.add_sum_erase S (fun k ↦ (u k - v k) ^ 2) (show (0 : ℤ) ∈ S by decide)]
    have h0 : (u 0 - v 0) ^ 2 = 9 / 16 := by
      simp [hu_eval, hv_eval, S]; norm_num
    have hrest : ∑ k ∈ S.erase 0, (u k - v k) ^ 2 = 15 / 16 := by
      have hterm : ∀ k ∈ S.erase 0, (u k - v k) ^ 2 = (1 / 16 : ℝ) := by
        intro k hk
        simp [hu_eval, hv_eval, Finset.ne_of_mem_erase hk, Finset.mem_of_mem_erase hk]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (by decide),
        hS_card, nsmul_eq_mul]
      norm_num
    rw [h0, hrest]; norm_num
  have hl1_sum : ∑' k : ℤ, |u k ^ 2 - v k ^ 2| = 15 / 8 := by
    have hsupp : ∀ k ∉ S, |u k ^ 2 - v k ^ 2| = 0 := by
      intro k hk
      have hk0 : k ≠ 0 := fun h ↦ hk (by subst h; decide)
      simp [hu_eval, hv_eval, hk0, hk]
    rw [tsum_eq_sum hsupp,
      ← Finset.add_sum_erase S (fun k ↦ |u k ^ 2 - v k ^ 2|) (show (0 : ℤ) ∈ S by decide)]
    have h0 : |u 0 ^ 2 - v 0 ^ 2| = 15 / 16 := by
      simp [hu_eval, hv_eval, S]; norm_num
    have hrest : ∑ k ∈ S.erase 0, |u k ^ 2 - v k ^ 2| = 15 / 16 := by
      have hterm : ∀ k ∈ S.erase 0, |u k ^ 2 - v k ^ 2| = (1 / 16 : ℝ) := by
        intro k hk
        simp [hu_eval, hv_eval, Finset.ne_of_mem_erase hk, Finset.mem_of_mem_erase hk]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (by decide),
        hS_card, nsmul_eq_mul]
      norm_num
    rw [h0, hrest]; norm_num
  have hmin_eq : min p⁻¹ q⁻¹ = 1 / 4 := by norm_num [p, q]
  have hmax_eq : max p⁻¹ q⁻¹ = 3 / 4 := by norm_num [p, q]
  refine ⟨?_, ?_, ?_, hl1_sum⟩
  · rw [hmin_eq, hl2_sum]; norm_num
  · rw [ha_sum, hb_sum, hab_sum, Real.one_rpow, h16_norm]; norm_num
  · rw [hmax_eq, hl2_sum]; norm_num

/-- Non-vacuity sequential stability witness on `ℤ` with `p = q = 2`: taking
`a n k = 1` at `k = 0`, `1 / (n + 1)` at `k = 1`, `0` elsewhere, and `b n = 1_{0}`, the Hölder
ratio tends to `1`, and `tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int` yields `L¹(ℤ)`
convergence of the normalized densities to `0`. -/
theorem tendsto_tsum_holder_stability_witness_int :
    let a : ℕ → ℤ → ℝ := fun n k ↦ if k = 0 then 1 else if k = 1 then ((n : ℝ) + 1)⁻¹ else 0
    let b : ℕ → ℤ → ℝ := fun _ k ↦ if k = 0 then 1 else 0
    Tendsto (fun n ↦ ∑' k : ℤ,
      |(|a n k| ^ (2 : ℝ) / ((∑' j : ℤ, |a n j| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) -
        |b n k| ^ (2 : ℝ) / ((∑' j : ℤ, |b n j| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ))|)
      atTop (𝓝 0) := by
  intro a b
  have ha_eval (n : ℕ) : ∑' k : ℤ, |a n k| ^ (2 : ℝ) = 1 + ((n : ℝ) + 1)⁻¹ ^ 2 := by
    have hsupp : ∀ k ∉ ({0, 1} : Finset ℤ), |a n k| ^ (2 : ℝ) = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [a, hk.1, hk.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
    simp [a]
  have hb_eval (n : ℕ) : ∑' k : ℤ, |b n k| ^ (2 : ℝ) = 1 := by
    have hfun : (fun k : ℤ ↦ |b n k| ^ (2 : ℝ)) = fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [b, hk]
    rw [hfun, tsum_ite_eq]
  have hab_eval (n : ℕ) : ∑' k : ℤ, |a n k * b n k| = 1 := by
    have hfun : (fun k : ℤ ↦ |a n k * b n k|) = fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; by_cases hk : k = 0 <;> simp [a, b, hk]
    rw [hfun, tsum_ite_eq]
  have ha_summable (n : ℕ) : Summable (fun k : ℤ ↦ |a n k| ^ (2 : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [a, hk.1, hk.2]
  have hb_summable (n : ℕ) : Summable (fun k : ℤ ↦ |b n k| ^ (2 : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [b, hk]
  have ha_pos (n : ℕ) : 0 < (∑' k : ℤ, |a n k| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [ha_eval n]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hb_pos (n : ℕ) : 0 < (∑' k : ℤ, |b n k| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [hb_eval n, Real.one_rpow]
    exact zero_lt_one
  have htend_ratio :
      Tendsto (fun n ↦ (∑' k : ℤ, |a n k * b n k|) /
        ((∑' k : ℤ, |a n k| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑' k : ℤ, |b n k| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 1) := by
      have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (ht0.pow 2)
    have hden : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (1 / (2 : ℝ))) atTop (𝓝 1) := by
      simpa using (hinv.rpow tendsto_const_nhds (Or.inl (by norm_num)))
    have hrec : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((1 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (1 / (2 : ℝ)) * 1))
        atTop (𝓝 ((1 : ℝ) / (1 * 1))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div (hden.mul tendsto_const_nhds) (by norm_num)
    have hrec' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((1 + ((n : ℝ) + 1)⁻¹ ^ 2) ^ (1 / (2 : ℝ)) * 1))
        atTop (𝓝 1) := by
      simpa using hrec
    refine hrec'.congr fun n ↦ ?_
    rw [hab_eval n, ha_eval n, hb_eval n, Real.one_rpow]
  exact tendsto_tsum_abs_rpow_div_sub_rpow_div_zero_int Real.HolderConjugate.two_two
    ha_summable hb_summable ha_pos hb_pos htend_ratio

end Witnesses

end MeasureTheory
