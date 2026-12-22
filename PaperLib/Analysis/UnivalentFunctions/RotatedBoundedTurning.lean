module

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.UnivalentFunctions.BoundedTurning
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Rotated Bounded Turning Functions and MacGregor's Coefficient Bound

This module develops the class of analytic functions of rotated bounded turning of order $\beta$
on `Metric.ball (0 : ℂ) 1` (`Complex.IsRotatedBoundedTurning`), proves MacGregor's (1962) sharp
Taylor coefficient bound $|a_n| \le 2(1 - \beta)/n$ ($n \ge 2$) via reduction to the normalized
Carathéodory class $\mathcal{P}$, establishes univalence (`Complex.IsSchlicht`) for $\beta \ge 0$
via the Noshiro–Warschawski criterion, clarifies the relationship with
`Complex.IsNoshiroWarschawski`, and constructs sharpness and negative-order non-univalence
witnesses.

## Main declarations

- `Complex.IsRotatedBoundedTurning`, `Complex.isRotatedBoundedTurning_def`,
  `Complex.isRotatedBoundedTurning_iff`, `Complex.IsRotatedBoundedTurning.isNormalizedAnalytic`,
  `Complex.IsRotatedBoundedTurning.lt_one`, `Complex.IsRotatedBoundedTurning.congr`,
  `Complex.IsRotatedBoundedTurning.mono`, `Complex.IsRotatedBoundedTurning.comp_conj_mul`:
  definition and basic structural properties of the rotated bounded turning class.
- `Complex.IsRotatedBoundedTurning.norm_taylorCoeffZero_le`: MacGregor's sharp coefficient bound
  `‖taylorCoeffZero f n‖ ≤ 2 * (1 - β) / n` for all `2 ≤ n`.
- `Complex.IsRotatedBoundedTurning.isSchlicht`,
  `Complex.IsNoshiroWarschawski.isRotatedBoundedTurning`,
  `Complex.isNoshiroWarschawski_of_re_deriv_gt`: univalence for `0 ≤ β` and bridges with
  `Complex.IsNoshiroWarschawski`.
- `Complex.rotatedBoundedTurningExtremal`, `Complex.rotatedBoundedTurningExtremal_def`,
  `Complex.rotatedBoundedTurningExtremal_apply`, `Complex.rotatedBoundedTurningExtremal_zero`,
  `Complex.isRotatedBoundedTurning_id`, `Complex.not_isRotatedBoundedTurning_const`,
  `Complex.not_isRotatedBoundedTurning_of_one_le`,
  `Complex.not_isRotatedBoundedTurning_koebeFun_of_neg_one_lt`,
  `Complex.not_isRotatedBoundedTurning_koebeFun`, `Complex.isRotatedBoundedTurning_add_sq`,
  `Complex.not_isSchlicht_add_sq`, `Complex.exists_isRotatedBoundedTurning_neg_not_isSchlicht`,
  `Complex.isRotatedBoundedTurning_logOneSub`,
  `Complex.taylorCoeffZero_rotatedBoundedTurningExtremal`,
  `Complex.norm_taylorCoeffZero_rotatedBoundedTurningExtremal`,
  `Complex.exists_isRotatedBoundedTurning_norm_taylorCoeffZero_eq`,
  `Complex.exists_isRotatedBoundedTurning_zero_not_isNoshiroWarschawski`:
  extremal, Koebe obstruction, negative-order non-univalence, and strict-inclusion witnesses.

## References

* Koneri Chandrasekran, Devasir John Prabhakaran, *Geometric properties of Clausen's
  Hypergeometric Function $_3F_2(a,b,c;d,e;z)$*, arXiv:1912.11821 (2019) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Private analytic and trigonometric helpers -/

private lemma one_sub_mem_slitPlane_of_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := by
  refine Or.inl ?_
  have hre : z.re < 1 := (re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  simpa using sub_pos.mpr hre

private lemma half_lt_inv_one_sub_re {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < ((1 - z)⁻¹).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_re : 0 < (1 - z).re := by
    have := (re_le_norm z).trans_lt hz1
    simpa using sub_pos.mpr this
  have hne : 1 - z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at h1z_re; exact lt_irrefl 0 h1z_re
  have hns_pos : 0 < normSq (1 - z) := normSq_pos.mpr hne
  have hns_lt : normSq (1 - z) < 2 * (1 - z).re := by
    have hz_ns : normSq z < 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub, mul_neg, neg_mul,
      neg_neg] at hz_ns ⊢
    linarith
  rw [inv_re, lt_div_iff₀ hns_pos]
  linarith

private lemma exp_ofReal_mul_I_mul_ofReal_re (η r : ℝ) :
    (Complex.exp ((η : ℂ) * I) * (r : ℂ)).re = r * Real.cos η := by
  rw [mul_re, exp_ofReal_mul_I_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_comm]

private lemma exp_ofReal_mul_I_mul_ofReal_im (η r : ℝ) :
    (Complex.exp ((η : ℂ) * I) * (r : ℂ)).im = r * Real.sin η := by
  rw [mul_im, exp_ofReal_mul_I_im, ofReal_re, ofReal_im, mul_zero, zero_add, mul_comm]

/-! ### Rotated bounded turning class and basic properties -/

section RotatedBoundedTurningClass

/-- The class of analytic functions of rotated bounded turning of order `β : ℝ` on
`Metric.ball (0 : ℂ) 1`: functions `f ∈ Complex.IsNormalizedAnalytic` admitting an angle
`η ∈ (-π / 2, π / 2)` such that `0 < (Complex.exp (η * I) * (deriv f z - β)).re` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsRotatedBoundedTurning (β : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∃ η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp ((η : ℂ) * I) * (deriv f z - (β : ℂ))).re

/-- Definitional characterization of `Complex.IsRotatedBoundedTurning`. -/
theorem isRotatedBoundedTurning_def {β : ℝ} {f : ℂ → ℂ} :
    IsRotatedBoundedTurning β f ↔
      IsNormalizedAnalytic f ∧
        ∃ η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            0 < (Complex.exp ((η : ℂ) * I) * (deriv f z - (β : ℂ))).re :=
  Iff.rfl

/-- Simp and grind characterization of `Complex.IsRotatedBoundedTurning`. -/
@[simp, grind =]
theorem isRotatedBoundedTurning_iff {β : ℝ} {f : ℂ → ℂ} :
    IsRotatedBoundedTurning β f ↔
      IsNormalizedAnalytic f ∧
        ∃ η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            0 < (Complex.exp ((η : ℂ) * I) * (deriv f z - (β : ℂ))).re :=
  Iff.rfl

/-- Every function in `Complex.IsRotatedBoundedTurning β` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsRotatedBoundedTurning.isNormalizedAnalytic {β : ℝ} {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) : IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsRotatedBoundedTurning β` forces `β < 1` via evaluation at `0`. -/
theorem IsRotatedBoundedTurning.lt_one {β : ℝ} {f : ℂ → ℂ} (hf : IsRotatedBoundedTurning β f) :
    β < 1 := by
  obtain ⟨η, hη, hpos⟩ := hf.2
  have h0 := hpos 0 (mem_ball_self one_pos)
  rw [hf.isNormalizedAnalytic.deriv_zero,
    show (1 : ℂ) - (β : ℂ) = ((1 - β : ℝ) : ℂ) by push_cast; ring,
    exp_ofReal_mul_I_mul_ofReal_re] at h0
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo hη
  nlinarith

/-- Membership in `Complex.IsRotatedBoundedTurning β` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsRotatedBoundedTurning.congr {β : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsRotatedBoundedTurning β f₂ := by
  obtain ⟨η, hη, hpos⟩ := hf.2
  refine ⟨hf.isNormalizedAnalytic.congr heq, η, hη, fun z hz ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  exact hpos z hz

/-- Order monotonicity for `Complex.IsRotatedBoundedTurning`: if `β₁ ≤ β₂` and
`IsRotatedBoundedTurning β₂ f`, then `IsRotatedBoundedTurning β₁ f`. -/
theorem IsRotatedBoundedTurning.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β₂ f) : IsRotatedBoundedTurning β₁ f := by
  obtain ⟨η, hη, hpos⟩ := hf.2
  refine ⟨hf.isNormalizedAnalytic, η, hη, fun z hz ↦ ?_⟩
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo hη
  have hsplit : Complex.exp ((η : ℂ) * I) * (deriv f z - (β₁ : ℂ)) =
      Complex.exp ((η : ℂ) * I) * (deriv f z - (β₂ : ℂ)) +
        Complex.exp ((η : ℂ) * I) * ((β₂ - β₁ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit, add_re, exp_ofReal_mul_I_mul_ofReal_re]
  nlinarith [hpos z hz, sub_nonneg.mpr hβ]

/-- Rotational invariance of `Complex.IsRotatedBoundedTurning`: for `‖u‖ = 1` and
`IsRotatedBoundedTurning β f`, the rotated function `z ↦ u⁻¹ * f (u * z)` also belongs to
`Complex.IsRotatedBoundedTurning β`. -/
theorem IsRotatedBoundedTurning.comp_conj_mul {β : ℝ} {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsRotatedBoundedTurning β (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hfA := hf.isNormalizedAnalytic
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdiff : DifferentiableOn ℂ (fun z ↦ u⁻¹ * f (u * z)) (Metric.ball 0 1) :=
    (differentiableOn_const u⁻¹).mul
      (hfA.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps)
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ u⁻¹ * f (u * w)) (deriv f (u * z)) z := fun z hz ↦ by
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    exact ((hfd.comp z hlin).const_mul u⁻¹).congr_deriv (by
      rw [mul_comm (deriv f (u * z)) u, inv_mul_cancel_left₀ hu0])
  have hgA : IsNormalizedAnalytic (fun z ↦ u⁻¹ * f (u * z)) :=
    isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [hfA.map_zero],
      by simpa [hfA.deriv_zero] using (hd 0 (mem_ball_self one_pos)).deriv⟩
  obtain ⟨η, hη, hpos⟩ := hf.2
  refine ⟨hgA, η, hη, fun z hz ↦ ?_⟩
  rw [(hd z hz).deriv]
  exact hpos (u * z) (hmaps hz)

end RotatedBoundedTurningClass

/-! ### MacGregor coefficient bound, univalence, and Noshiro–Warschawski bridges -/

section CoefficientBoundAndUnivalence

/-- **MacGregor's coefficient bound (1962):** every function `f` in
`Complex.IsRotatedBoundedTurning β` satisfies `‖taylorCoeffZero f n‖ ≤ 2 * (1 - β) / n` for all
`2 ≤ n`. -/
theorem IsRotatedBoundedTurning.norm_taylorCoeffZero_le {β : ℝ} {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ 2 * (1 - β) / (n : ℝ) := by
  obtain ⟨η, hη, hpos⟩ := hf.2
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo hη
  have h1β : 0 < 1 - β := sub_pos.mpr hf.lt_one
  let c : ℝ := (1 - β) * Real.cos η
  have hc_pos : 0 < c := mul_pos h1β hcos
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_pos.ne'
  let b : ℂ := -(Complex.exp ((η : ℂ) * I) * (β : ℂ) +
    (((1 - β) * Real.sin η : ℝ) : ℂ) * I) / (c : ℂ)
  let a : ℂ := Complex.exp ((η : ℂ) * I) / (c : ℂ)
  let g : ℂ → ℂ := fun z ↦
    (Complex.exp ((η : ℂ) * I) * (deriv f z - (β : ℂ)) -
      (((1 - β) * Real.sin η : ℝ) : ℂ) * I) / (c : ℂ)
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (((differentiableOn_const _).mul (hf1.sub (differentiableOn_const _))).sub
      (differentiableOn_const _)).div_const _
  have hg_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (g z).re := fun z hz ↦ by
    dsimp only [g]
    rw [div_ofReal_re, sub_re, show ((((1 - β) * Real.sin η : ℝ) : ℂ) * I).re = 0 by simp,
      sub_zero]
    exact div_nonneg (hpos z hz).le hc_pos.le
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [hf.isNormalizedAnalytic.deriv_zero,
      show (1 : ℂ) - (β : ℂ) = ((1 - β : ℝ) : ℂ) by push_cast; ring]
    have hnum : Complex.exp ((η : ℂ) * I) * ((1 - β : ℝ) : ℂ) -
        (((1 - β) * Real.sin η : ℝ) : ℂ) * I = (c : ℂ) := by
      apply Complex.ext
      · rw [sub_re, exp_ofReal_mul_I_mul_ofReal_re, mul_I_re, ofReal_im, neg_zero, sub_zero,
          ofReal_re]
      · rw [sub_im, exp_ofReal_mul_I_mul_ofReal_im, mul_I_im, ofReal_re, sub_self, ofReal_im]
    rw [hnum, div_self hc_ne]
  have hg_car : IsNormalizedCaratheodory g := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    exact ⟨⟨hg_diff, hg_re⟩, hg0⟩
  have hg_eq : ∀ z : ℂ, g z = a * deriv f z + b := fun z ↦ by
    dsimp only [g, a, b]
    ring
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦
        (if k = 0 then a * taylorCoeffZero (deriv f) 0 + b
          else a * taylorCoeffZero (deriv f) k) * z ^ k) (g z) := fun z hz ↦ by
    have htot := ((hasSum_taylorCoeffZero_mul_pow hf1 hz).mul_left a).add (hasSum_ite_eq 0 b)
    rw [← hg_eq z] at htot
    refine htot.congr_fun fun k ↦ ?_
    split_ifs with hk
    · subst hk; simp
    · simp only [add_zero, mul_assoc]
  have hcoeff_g : taylorCoeffZero g m = a * taylorCoeffZero (deriv f) m := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hg_sum m]
    simp [Nat.one_le_iff_ne_zero.mp hm]
  have hbound : ‖taylorCoeffZero g m‖ ≤ 2 := by
    simpa [taylorCoeffZero_def] using hg_car.norm_iteratedDeriv_zero_div_factorial_le hm
  have hrec := taylorCoeffZero_succ_eq_deriv f m
  rw [hmn] at hrec
  have hcoeff_eq : taylorCoeffZero g m = a * ((n : ℂ) * taylorCoeffZero f n) := by
    rw [hcoeff_g, hrec]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hmn]
    field_simp [hn0]
  have ha_norm : ‖a‖ = c⁻¹ := by
    dsimp only [a]
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hc_pos.le,
      inv_eq_one_div]
  rw [hcoeff_eq, norm_mul, norm_mul, ha_norm, norm_natCast] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_cos : ‖taylorCoeffZero f n‖ ≤ 2 * (1 - β) * Real.cos η / (n : ℝ) := by
    have h1 : c⁻¹ * ((n : ℝ) * ‖taylorCoeffZero f n‖) ≤ 2 := hbound
    have h2 : (n : ℝ) * ‖taylorCoeffZero f n‖ ≤ 2 * c := by
      have := mul_le_mul_of_nonneg_left h1 hc_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_comm c 2] at this
      exact this
    rw [le_div_iff₀ hn_pos, mul_comm ‖taylorCoeffZero f n‖ (n : ℝ)]
    simpa [c, mul_assoc] using h2
  refine hle_cos.trans (div_le_div_of_nonneg_right ?_ hn_pos.le)
  exact mul_le_of_le_one_right (mul_nonneg zero_le_two h1β.le) (Real.cos_le_one η)

/-- Every function in `Complex.IsRotatedBoundedTurning β` with `0 ≤ β` is univalent on
`Metric.ball (0 : ℂ) 1` (`Complex.IsSchlicht`). -/
theorem IsRotatedBoundedTurning.isSchlicht {β : ℝ} (hβ : 0 ≤ β) {f : ℂ → ℂ}
    (hf : IsRotatedBoundedTurning β f) : IsSchlicht f := by
  obtain ⟨η, hη, hpos⟩ := hf.2
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo hη
  let h : ℂ → ℂ := fun z ↦ Complex.exp ((η : ℂ) * I) * f z
  have hderiv_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv h z).re := fun z hz ↦ by
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hhd : deriv h z = Complex.exp ((η : ℂ) * I) * deriv f z :=
      (hfd.const_mul (Complex.exp ((η : ℂ) * I))).deriv
    have hsplit : Complex.exp ((η : ℂ) * I) * deriv f z =
        Complex.exp ((η : ℂ) * I) * (deriv f z - (β : ℂ)) +
          Complex.exp ((η : ℂ) * I) * (β : ℂ) := by ring
    rw [hhd, hsplit, add_re, exp_ofReal_mul_I_mul_ofReal_re]
    nlinarith [hpos z hz]
  have hinj_h : Set.InjOn h (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hq := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) 1) hderiv_re_pos
      hz₁ hz₂ hne
    rw [heq, sub_self, zero_div, zero_re] at hq
    exact lt_irrefl 0 hq
  have hinj_f : Set.InjOn f (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦
    hinj_h hz₁ hz₂ (by dsimp only [h]; rw [heq])
  exact isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hf.isNormalizedAnalytic, hinj_f⟩

/-- Every Noshiro–Warschawski function belongs to `Complex.IsRotatedBoundedTurning β` for every
`β ≤ 0` (via `η = 0`). -/
theorem IsNoshiroWarschawski.isRotatedBoundedTurning {β : ℝ} (hβ : β ≤ 0) {f : ℂ → ℂ}
    (hf : IsNoshiroWarschawski f) : IsRotatedBoundedTurning β f := by
  have hnw := isNoshiroWarschawski_iff_deriv_re_pos.mp hf
  refine ⟨hnw.1, 0, ⟨neg_lt_zero.mpr (by positivity), by positivity⟩, fun z hz ↦ ?_⟩
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_re, ofReal_re]
  linarith [hnw.2 z hz]

/-- Every normalized analytic function satisfying the unrotated bounded turning condition
`β < (deriv f z).re` with `0 ≤ β` belongs to `Complex.IsNoshiroWarschawski`. -/
theorem isNoshiroWarschawski_of_re_deriv_gt {β : ℝ} (hβ : 0 ≤ β) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (deriv f z).re) : IsNoshiroWarschawski f :=
  isNoshiroWarschawski_iff_deriv_re_pos.mpr ⟨hf, fun z hz ↦ hβ.trans_lt (hre z hz)⟩

end CoefficientBoundAndUnivalence

/-! ### Extremal function, obstructions, and sharpness witnesses -/

section Witnesses

/-- MacGregor's logarithmic extremal function
`z ↦ (2 * β - 1) * z - 2 * (1 - β) * Complex.log (1 - z)` for `Complex.IsRotatedBoundedTurning β`.
-/
noncomputable def rotatedBoundedTurningExtremal (β : ℝ) (z : ℂ) : ℂ :=
  ((2 * β - 1 : ℝ) : ℂ) * z - ((2 * (1 - β) : ℝ) : ℂ) * Complex.log (1 - z)

/-- Definitional formula for `Complex.rotatedBoundedTurningExtremal`. -/
theorem rotatedBoundedTurningExtremal_def (β : ℝ) :
    rotatedBoundedTurningExtremal β = fun z : ℂ ↦
      ((2 * β - 1 : ℝ) : ℂ) * z - ((2 * (1 - β) : ℝ) : ℂ) * Complex.log (1 - z) := by
  ext z
  rw [rotatedBoundedTurningExtremal]

/-- Pointwise evaluation formula for `Complex.rotatedBoundedTurningExtremal`. -/
@[simp, grind =]
theorem rotatedBoundedTurningExtremal_apply (β : ℝ) (z : ℂ) :
    rotatedBoundedTurningExtremal β z =
      ((2 * β - 1 : ℝ) : ℂ) * z - ((2 * (1 - β) : ℝ) : ℂ) * Complex.log (1 - z) := by
  rw [rotatedBoundedTurningExtremal]

/-- At `β = 0`, `Complex.rotatedBoundedTurningExtremal 0` simplifies to
`z ↦ -z - 2 * Complex.log (1 - z)`. -/
theorem rotatedBoundedTurningExtremal_zero (z : ℂ) :
    rotatedBoundedTurningExtremal 0 z = -z - 2 * Complex.log (1 - z) := by
  simp only [rotatedBoundedTurningExtremal_apply]
  push_cast
  ring

/-- Positive witness: the identity map belongs to `Complex.IsRotatedBoundedTurning β` for every
`β < 1`. -/
theorem isRotatedBoundedTurning_id {β : ℝ} (hβ : β < 1) : IsRotatedBoundedTurning β id := by
  refine ⟨isNormalizedAnalytic_id, 0, ⟨neg_lt_zero.mpr (by positivity), by positivity⟩,
    fun z _ ↦ ?_⟩
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, deriv_id, sub_re, one_re,
    ofReal_re]
  linarith

/-- Negative witness: no constant function belongs to `Complex.IsRotatedBoundedTurning β`. -/
theorem not_isRotatedBoundedTurning_const (β : ℝ) (c : ℂ) :
    ¬ IsRotatedBoundedTurning β (fun _ ↦ c) := fun hf ↦
  not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Empty-order obstruction: `Complex.IsRotatedBoundedTurning β` is empty whenever `1 ≤ β`. -/
theorem not_isRotatedBoundedTurning_of_one_le {β : ℝ} (hβ : 1 ≤ β) (f : ℂ → ℂ) :
    ¬ IsRotatedBoundedTurning β f := fun hf ↦
  not_lt_of_ge hβ hf.lt_one

/-- Koebe obstruction: for every `-1 < β` (and in particular `β = 0`), the Koebe function does not
belong to `Complex.IsRotatedBoundedTurning β`. -/
theorem not_isRotatedBoundedTurning_koebeFun_of_neg_one_lt {β : ℝ} (hβ : -1 < β) :
    ¬ IsRotatedBoundedTurning β koebeFun := by
  intro hf
  have hkeq : koebeFun = ruscheweyhKernel 2 := by
    ext z
    rw [koebeFun_apply, ruscheweyhKernel_apply, div_eq_mul_inv, show (2 : ℝ) = ((2 : ℕ) : ℝ) by
      norm_num, ofReal_natCast, cpow_neg, cpow_natCast]
  have ha2 : taylorCoeffZero koebeFun 2 = 2 := by
    rw [hkeq]
    simp [Nat.factorial]
  have hle := hf.norm_taylorCoeffZero_le (n := 2) le_rfl
  rw [ha2, norm_ofNat] at hle
  linarith

/-- The Koebe function does not belong to `Complex.IsRotatedBoundedTurning 0`. -/
theorem not_isRotatedBoundedTurning_koebeFun : ¬ IsRotatedBoundedTurning 0 koebeFun :=
  not_isRotatedBoundedTurning_koebeFun_of_neg_one_lt (by norm_num)

/-- Negative-order witness: for every `β ≤ -1`, `z ↦ z + z ^ 2` belongs to
`Complex.IsRotatedBoundedTurning β`. -/
theorem isRotatedBoundedTurning_add_sq {β : ℝ} (hβ : β ≤ -1) :
    IsRotatedBoundedTurning β (fun z : ℂ ↦ z + z ^ 2) := by
  have hd : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ w + w ^ 2) (1 + 2 * z) z := fun z ↦ by
    simpa using (hasDerivAt_id' z).fun_add ((hasDerivAt_id' z).fun_pow 2)
  have hfA : IsNormalizedAnalytic (fun z : ℂ ↦ z + z ^ 2) :=
    isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.add (differentiableOn_id.pow 2),
      by simp, by simp [(hd 0).deriv]⟩
  refine ⟨hfA, 0, ⟨neg_lt_zero.mpr (by positivity), by positivity⟩, fun z hz ↦ ?_⟩
  rw [(hd z).deriv]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_re, add_re, one_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re]
  have hz_re : -1 < z.re := by
    have := neg_le_of_abs_le (abs_re_le_norm z)
    linarith [mem_ball_zero_iff.mp hz]
  linarith

/-- The quadratic polynomial `z ↦ z + z ^ 2` fails to be univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isSchlicht_add_sq : ¬ IsSchlicht (fun z : ℂ ↦ z + z ^ 2) := by
  intro hf
  have h1 : (-1 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h2 : (-3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have heq : ((-1 / 4 : ℂ) + (-1 / 4 : ℂ) ^ 2) = (-3 / 4 : ℂ) + (-3 / 4 : ℂ) ^ 2 := by norm_num
  have hinj := hf.injOn h1 h2 heq
  norm_num at hinj

/-- Necessity of `0 ≤ β` for univalence: there exist `β < 0` and `f : ℂ → ℂ` in
`Complex.IsRotatedBoundedTurning β` such that `¬ Complex.IsSchlicht f`. -/
theorem exists_isRotatedBoundedTurning_neg_not_isSchlicht :
    ∃ β < 0, ∃ f : ℂ → ℂ, IsRotatedBoundedTurning β f ∧ ¬ IsSchlicht f :=
  ⟨-2, by norm_num, fun z ↦ z + z ^ 2, isRotatedBoundedTurning_add_sq (by norm_num),
    not_isSchlicht_add_sq⟩

private lemma hasDerivAt_rotatedBoundedTurningExtremal (β : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (rotatedBoundedTurningExtremal β)
      (((2 * β - 1 : ℝ) : ℂ) + ((2 * (1 - β) : ℝ) : ℂ) * (1 - z)⁻¹) z := by
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact ((Complex.hasDerivAt_log (one_sub_mem_slitPlane_of_ball hz)).comp z hsub).congr_deriv
      (by ring)
  have hlin : HasDerivAt (fun w : ℂ ↦ ((2 * β - 1 : ℝ) : ℂ) * w) ((2 * β - 1 : ℝ) : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul ((2 * β - 1 : ℝ) : ℂ)
  refine ((hlin.sub (hlog.const_mul ((2 * (1 - β) : ℝ) : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rotatedBoundedTurningExtremal_apply β _)).congr_deriv ?_
  ring

/-- For every `β < 1`, the logarithmic extremal function `Complex.rotatedBoundedTurningExtremal β`
belongs to `Complex.IsRotatedBoundedTurning β`. -/
theorem isRotatedBoundedTurning_logOneSub {β : ℝ} (hβ : β < 1) :
    IsRotatedBoundedTurning β (rotatedBoundedTurningExtremal β) := by
  have hfA : IsNormalizedAnalytic (rotatedBoundedTurningExtremal β) := by
    refine isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦
      (hasDerivAt_rotatedBoundedTurningExtremal β hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [(hasDerivAt_rotatedBoundedTurningExtremal β (mem_ball_self one_pos)).deriv]
    push_cast
    ring
  refine ⟨hfA, 0, ⟨neg_lt_zero.mpr (by positivity), by positivity⟩, fun z hz ↦ ?_⟩
  rw [(hasDerivAt_rotatedBoundedTurningExtremal β hz).deriv]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hsplit : ((2 * β - 1 : ℝ) : ℂ) + ((2 * (1 - β) : ℝ) : ℂ) * (1 - z)⁻¹ - (β : ℂ) =
      ((2 * (1 - β) : ℝ) : ℂ) * ((1 - z)⁻¹ - (1 / 2 : ℝ)) := by
    push_cast; ring
  rw [hsplit, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, ofReal_re]
  exact mul_pos (by linarith) (sub_pos.mpr (half_lt_inv_one_sub_re hz))

/-- Closed-form Taylor coefficients of `Complex.rotatedBoundedTurningExtremal β`: for every
`β : ℝ` and `2 ≤ n`, `taylorCoeffZero (rotatedBoundedTurningExtremal β) n = 2 * (1 - β) / n`. -/
theorem taylorCoeffZero_rotatedBoundedTurningExtremal (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero (rotatedBoundedTurningExtremal β) n =
      ((2 * (1 - β) : ℝ) : ℂ) / (n : ℂ) := by
  let F : ℂ → ℂ := fun z ↦ ((2 * β - 1 : ℝ) : ℂ) + ((2 * (1 - β) : ℝ) : ℂ) * (1 - z)⁻¹
  have hev : deriv (rotatedBoundedTurningExtremal β) =ᶠ[𝓝 (0 : ℂ)] F := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact (hasDerivAt_rotatedBoundedTurningExtremal β hz).deriv
  have hF_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else ((2 * (1 - β) : ℝ) : ℂ)) * z ^ k)
        (F z) := fun z hz ↦ by
    have hg := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left
      ((2 * (1 - β) : ℝ) : ℂ)
    have htot := (hasSum_ite_eq 0 ((2 * β - 1 : ℝ) : ℂ)).add hg
    have hval : ((2 * β - 1 : ℝ) : ℂ) + ((2 * (1 - β) : ℝ) : ℂ) * (1 - z)⁻¹ = F z := rfl
    rw [hval] at htot
    refine htot.congr_fun fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; push_cast; simp; ring
    · simp [hk]
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  have hcoeff_F : taylorCoeffZero F m = ((2 * (1 - β) : ℝ) : ℂ) := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hF_sum m]
    simp [Nat.one_le_iff_ne_zero.mp hm]
  have hd_eq : taylorCoeffZero (deriv (rotatedBoundedTurningExtremal β)) m =
      taylorCoeffZero F m := by
    simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq m]
  have hrec := taylorCoeffZero_succ_eq_deriv (rotatedBoundedTurningExtremal β) m
  rw [hmn] at hrec
  rw [hrec, hd_eq, hcoeff_F]

/-- Norm of the `n`-th Taylor coefficient of `Complex.rotatedBoundedTurningExtremal β` for `β < 1`
and `2 ≤ n`, showing sharpness of `Complex.IsRotatedBoundedTurning.norm_taylorCoeffZero_le`. -/
theorem norm_taylorCoeffZero_rotatedBoundedTurningExtremal {β : ℝ} (hβ : β < 1) {n : ℕ}
    (hn : 2 ≤ n) :
    ‖taylorCoeffZero (rotatedBoundedTurningExtremal β) n‖ = 2 * (1 - β) / (n : ℝ) := by
  rw [taylorCoeffZero_rotatedBoundedTurningExtremal β hn, norm_div, norm_real,
    Real.norm_of_nonneg (by linarith), norm_natCast]

/-- Sharpness of MacGregor's coefficient bound: for every `β < 1` and `2 ≤ n`, there exists
`f ∈ Complex.IsRotatedBoundedTurning β` attaining `‖taylorCoeffZero f n‖ = 2 * (1 - β) / n`. -/
theorem exists_isRotatedBoundedTurning_norm_taylorCoeffZero_eq {β : ℝ} (hβ : β < 1) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ f : ℂ → ℂ, IsRotatedBoundedTurning β f ∧ ‖taylorCoeffZero f n‖ = 2 * (1 - β) / (n : ℝ) :=
  ⟨rotatedBoundedTurningExtremal β, isRotatedBoundedTurning_logOneSub hβ,
    norm_taylorCoeffZero_rotatedBoundedTurningExtremal hβ hn⟩

/-- Strict inclusion $\mathcal{R} \subsetneq \mathcal{R}^{\mathrm{rot}}(0)$: there exists a
function in `Complex.IsRotatedBoundedTurning 0` that does not belong to
`Complex.IsNoshiroWarschawski`. -/
theorem exists_isRotatedBoundedTurning_zero_not_isNoshiroWarschawski :
    ∃ f : ℂ → ℂ, IsRotatedBoundedTurning 0 f ∧ ¬ IsNoshiroWarschawski f := by
  let η : ℝ := Real.pi / 3
  let c : ℂ := Complex.exp (-((η : ℂ) * I))
  let f : ℂ → ℂ := fun z ↦ z - c * (z + Complex.log (1 - z))
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (1 - c * (1 - (1 - z)⁻¹)) z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z :=
      ((Complex.hasDerivAt_log (one_sub_mem_slitPlane_of_ball hz)).comp z hsub).congr_deriv
        (by ring)
    exact ((hasDerivAt_id' z).sub
      (((hasDerivAt_id' z).add hlog).const_mul c)).congr_deriv (by ring)
  have hfA : IsNormalizedAnalytic f := by
    refine isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, by simp [f], ?_⟩
    rw [(hd 0 (mem_ball_self one_pos)).deriv]
    simp
  have hη : η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp only [η]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hrot : IsRotatedBoundedTurning 0 f := by
    refine ⟨hfA, η, hη, fun z hz ↦ ?_⟩
    rw [(hd z hz).deriv, ofReal_zero, sub_zero]
    have hmul : Complex.exp ((η : ℂ) * I) * (1 - c * (1 - (1 - z)⁻¹)) =
        (Complex.exp ((η : ℂ) * I) - 1) + (1 - z)⁻¹ := by
      have hcc : Complex.exp ((η : ℂ) * I) * c = 1 := by
        dsimp only [c]
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      linear_combination -(1 - (1 - z)⁻¹) * hcc
    rw [hmul, add_re, sub_re, one_re, exp_ofReal_mul_I_re]
    have hcos : Real.cos η = 1 / 2 := Real.cos_pi_div_three
    linarith [half_lt_inv_one_sub_re hz]
  refine ⟨f, hrot, fun hnw ↦ ?_⟩
  let z₀ : ℂ := (4 / 5 : ℂ) - (1 / 5 : ℂ) * I
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg z₀)]
    have hns : ‖z₀‖ ^ 2 < 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      norm_num [z₀]
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hns
  have hre_pos := (isNoshiroWarschawski_iff_deriv_re_pos.mp hnw).2 z₀ hz₀
  rw [(hd z₀ hz₀).deriv] at hre_pos
  have hc_val : c = (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    dsimp only [c]
    rw [show -((η : ℂ) * I) = ((-η : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext
    · rw [exp_ofReal_mul_I_re, Real.cos_neg]
      simp [η, Real.cos_pi_div_three]
    · rw [exp_ofReal_mul_I_im, Real.sin_neg]
      simp [η, Real.sin_pi_div_three]
  have hinv_val : (1 - z₀)⁻¹ = (5 / 2 : ℂ) - (5 / 2 : ℂ) * I := by
    have h1z : (1 - z₀) = (1 / 5 : ℂ) + (1 / 5 : ℂ) * I := by dsimp [z₀]; ring
    rw [h1z, inv_eq_one_div, div_eq_iff (by
      intro h0; have := congrArg re h0; norm_num at this)]
    ring_nf; norm_num [I_sq]
  rw [hc_val, hinv_val] at hre_pos
  have hcalc : (1 - ((1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) *
      (1 - ((5 / 2 : ℂ) - (5 / 2 : ℂ) * I))).re = (7 - 5 * Real.sqrt 3) / 4 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by norm_num]
    simp only [sub_re, one_re, mul_re, sub_im, one_im, zero_sub, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, add_zero]
    ring
  rw [hcalc] at hre_pos
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

end Witnesses

end Complex
