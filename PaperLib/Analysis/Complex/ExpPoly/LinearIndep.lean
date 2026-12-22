module

public import PaperLib.Analysis.Complex.ExpPoly.Basic

import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Complex Exponential Polynomials: Borel--Nevanlinna Linear Independence

This module establishes the Borel--Nevanlinna linear independence theorem for complex exponential
sums over entire functions of small Nevanlinna characteristic, together with its specializations
to polynomial-exponential sums and normalized degree-`q` frequency decompositions.

## Main declarations

* `Complex.IsExpPolyOfOrderLe.characteristic_isLittleO_pow`: `Exp_{q-1}` has characteristic
  `o(r ^ q)` for `1 ≤ q`.
* `Complex.eq_zero_of_sum_mul_cexp_mul_pow_eq_zero`: Borel--Nevanlinna linear independence
  (small-characteristic version).
* `Complex.eq_zero_of_sum_eval_mul_cexp_eq_zero`: polynomial-exponential linear independence when
  exponent polynomials vanish at `0`.
* `Complex.eq_zero_of_add_sum_mul_cexp_eq_zero`,
  `Complex.eq_zero_of_add_sum_fin_mul_cexp_eq_zero`: distinct normalized degree-`q` frequency
  linear independence (`Finset` and `Fin m` forms).

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Asymptotics Filter Function MeasureTheory Metric Polynomial Real Set
open scoped ComplexConjugate ENNReal NNReal

namespace Complex

/-! ### Section 1: Borel--Nevanlinna Linear Independence -/

/-- Any exponential polynomial of order at most `q - 1` (`1 ≤ q`) has Nevanlinna characteristic
satisfying `characteristic f ⊤ =o[atTop] fun r : ℝ ↦ r ^ q`. -/
theorem IsExpPolyOfOrderLe.characteristic_isLittleO_pow {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe (q - 1) f) :
    ValueDistribution.characteristic f ⊤ =o[atTop] fun r : ℝ ↦ r ^ q := by
  have hlt : ((q - 1 : ℕ) : ℝ) < (q : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
    linarith
  have hO := hf.hasOrderLE ((q : ℝ) - 1 / 2) hlt
  have ho : (fun r : ℝ ↦ r ^ ((q : ℝ) - 1 / 2)) =o[atTop] fun r : ℝ ↦ r ^ q := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
      exact absurd h0 (pow_pos hr q).ne'
    · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← Real.rpow_natCast r q, ← Real.rpow_sub hr]
      congr 1
      ring
  exact hO.trans_isLittleO ho

private lemma exists_angle_and_sep_of_max_norm {q : ℕ} (hq : 1 ≤ q) {W' : Finset ℂ}
    (hW' : 1 < W'.card) {w₀ : ℂ} (hw₀ : w₀ ∈ W') (hmax : ∀ w ∈ W', ‖w‖ ≤ ‖w₀‖) :
    ∃ θ₀ ε δ : ℝ, 0 < ε ∧ ε ≤ Real.pi / 2 ∧ 0 < δ ∧
      ∀ θ ∈ Set.Icc (θ₀ - ε) (θ₀ + ε), ∀ w ∈ W'.erase w₀,
        ((w - w₀) * Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I)).re ≤ -δ := by
  have hw₀_ne : w₀ ≠ 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hW'
    intro h0
    have ha0 : a = 0 := norm_le_zero_iff.mp ((hmax a ha).trans (by simp [h0]))
    have hb0 : b = 0 := norm_le_zero_iff.mp ((hmax b hb).trans (by simp [h0]))
    exact hab (ha0.trans hb0.symm)
  have hq_pos : (0 : ℝ) < q := by positivity
  let θ₀ : ℝ := -w₀.arg / (q : ℝ)
  have hw₀_rot : w₀ * Complex.exp ((q : ℂ) * (θ₀ : ℂ) * Complex.I) = (‖w₀‖ : ℂ) := by
    have hqθ : (q : ℂ) * (θ₀ : ℂ) = -(w₀.arg : ℂ) := by
      dsimp only [θ₀]
      push_cast
      have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hq_c]
    rw [hqθ]
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
    rw [mul_assoc, ← Complex.exp_add]
    have hsum : (w₀.arg : ℂ) * Complex.I + -(w₀.arg : ℂ) * Complex.I = 0 := by ring
    rw [hsum, Complex.exp_zero, mul_one]
  let φ : ℂ → ℝ → ℝ := fun w θ ↦ ((w - w₀) * Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I)).re
  have hφ_neg : ∀ w ∈ W'.erase w₀, φ w θ₀ < 0 := by
    intro w hw
    have hw_in : w ∈ W' := Finset.mem_of_mem_erase hw
    have hw_ne : w ≠ w₀ := Finset.ne_of_mem_erase hw
    let u : ℂ := w * Complex.exp ((q : ℂ) * (θ₀ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ ≤ ‖w₀‖ := by
      have hexp : ‖Complex.exp ((q : ℂ) * (θ₀ : ℂ) * Complex.I)‖ = 1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using
          Complex.norm_exp_ofReal_mul_I ((q : ℝ) * θ₀)
      rw [norm_mul, hexp, mul_one]
      exact hmax w hw_in
    have hu_re_le : u.re ≤ ‖w₀‖ := (Complex.re_le_norm u).trans hu_norm
    have hu_re_lt : u.re < ‖w₀‖ := by
      refine lt_of_le_of_ne hu_re_le fun hre ↦ hw_ne ?_
      have hsq : u.re ^ 2 + u.im ^ 2 ≤ ‖w₀‖ ^ 2 := by
        calc u.re ^ 2 + u.im ^ 2 = u.re * u.re + u.im * u.im := by ring
          _ = Complex.normSq u := (Complex.normSq_apply u).symm
          _ = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
          _ ≤ ‖w₀‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) hu_norm
      have him : u.im = 0 := by
        rw [hre] at hsq
        nlinarith [sq_nonneg u.im]
      have hu_eq : u = (‖w₀‖ : ℂ) := Complex.ext (by simpa using hre) (by simpa using him)
      have heq : w * Complex.exp ((q : ℂ) * (θ₀ : ℂ) * Complex.I) =
          w₀ * Complex.exp ((q : ℂ) * (θ₀ : ℂ) * Complex.I) := hu_eq.trans hw₀_rot.symm
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) heq
    have hsub : φ w θ₀ = u.re - ‖w₀‖ := by
      dsimp only [φ, u]
      rw [sub_mul, Complex.sub_re, hw₀_rot, Complex.ofReal_re]
    linarith
  have hT_ne : (W'.erase w₀).Nonempty := by
    have hcard : 0 < (W'.erase w₀).card := by
      rw [Finset.card_erase_of_mem hw₀]
      omega
    exact Finset.card_pos.mp hcard
  let m : ℝ := (W'.erase w₀).sup' hT_ne fun w ↦ φ w θ₀
  have hm_neg : m < 0 := (Finset.sup'_lt_iff hT_ne).mpr hφ_neg
  let δ : ℝ := -m / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hcont : ∀ w : ℂ, ∃ r > 0, ∀ θ, |θ - θ₀| < r → |φ w θ - φ w θ₀| < δ := by
    intro w
    have hc : Continuous (φ w) := by
      dsimp only [φ]
      fun_prop
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt δ hδ_pos
    exact ⟨r, hr, fun θ hθ ↦ hball (by simpa [Real.dist_eq] using hθ)⟩
  choose r_fun hr_pos hr_bound using hcont
  let r₀ : ℝ := (W'.erase w₀).inf' hT_ne r_fun
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hT_ne).mpr fun w _ ↦ hr_pos w
  let ε : ℝ := min (Real.pi / 2) (r₀ / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hr₀_pos)
  have hε_pi : ε ≤ Real.pi / 2 := min_le_left _ _
  refine ⟨θ₀, ε, δ, hε_pos, hε_pi, hδ_pos, fun θ hθ w hw ↦ ?_⟩
  have hdist : |θ - θ₀| < r_fun w := by
    have h1 : |θ - θ₀| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h2 : ε ≤ r₀ / 2 := min_le_right _ _
    have h3 : r₀ ≤ r_fun w := Finset.inf'_le r_fun hw
    linarith
  have hbd := (abs_lt.mp (hr_bound w θ hdist)).2
  have hm_le : φ w θ₀ ≤ m := Finset.le_sup' (fun u ↦ φ u θ₀) hw
  dsimp only [δ] at hbd ⊢
  linarith

private lemma exists_radius_sphere_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (R₀ : ℝ) :
    ∃ r ≥ R₀, 0 < r ∧ ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf_ne
  let R₁ : ℝ := max R₀ 1
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hZ_fin : ({z ∈ closedBall (0 : ℂ) (R₁ + 1) | f z = 0}).Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hf_an isPreconnected_univ
      (mem_univ z₀) hz₀ (isCompact_closedBall (0 : ℂ) (R₁ + 1)) (subset_univ _)
  have hI_inf :
      (Set.Icc R₁ (R₁ + 1) \ (norm '' {z ∈ closedBall (0 : ℂ) (R₁ + 1) | f z = 0})).Infinite :=
    (Set.Icc_infinite (by linarith : R₁ < R₁ + 1)).sdiff (hZ_fin.image norm)
  obtain ⟨r, hr_I, hr_not⟩ := hI_inf.nonempty
  refine ⟨r, (le_max_left R₀ 1).trans hr_I.1, ?_, fun z hz hfz ↦ ?_⟩
  · exact (zero_lt_one.trans_le (le_max_right R₀ 1)).trans_le hr_I.1
  · have hzr : ‖z‖ = r := by simpa using hz
    have hz_CB : z ∈ closedBall (0 : ℂ) (R₁ + 1) := by
      rw [mem_closedBall_zero_iff, hzr]
      exact hr_I.2
    exact hr_not ⟨z, ⟨hz_CB, hfz⟩, hzr⟩

/-- **Borel--Nevanlinna linear independence (small-characteristic version)**: if `q ≥ 1`,
`W : Finset ℂ`, and `M w` are entire functions with `characteristic (M w) ⊤ =o[atTop] (· ^ q)`
satisfying `∑ w ∈ W, M w z * Complex.exp (w * z ^ q) = 0` for all `z : ℂ`, then `M w = 0` for
every `w ∈ W`. -/
theorem eq_zero_of_sum_mul_cexp_mul_pow_eq_zero {q : ℕ} (hq : 1 ≤ q) {W : Finset ℂ}
    {M : ℂ → ℂ → ℂ} (hdiff : ∀ w ∈ W, Differentiable ℂ (M w))
    (ho : ∀ w ∈ W, ValueDistribution.characteristic (M w) ⊤ =o[atTop] fun r : ℝ ↦ r ^ q)
    (hsum : ∀ z : ℂ, ∑ w ∈ W, M w z * Complex.exp (w * z ^ q) = 0) :
    ∀ w ∈ W, M w = 0 := by
  classical
  by_contra! hne
  let W' : Finset ℂ := W.filter fun w ↦ M w ≠ 0
  have hW'_ne : W'.Nonempty := by
    obtain ⟨w, hwW, hw0⟩ := hne
    exact ⟨w, Finset.mem_filter.mpr ⟨hwW, hw0⟩⟩
  have hsum' : ∀ z : ℂ, ∑ w ∈ W', M w z * Complex.exp (w * z ^ q) = 0 := fun z ↦ by
    have hsub : ∑ w ∈ W', M w z * Complex.exp (w * z ^ q) =
        ∑ w ∈ W, M w z * Complex.exp (w * z ^ q) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w hwW hw_not ↦ ?_
      have hMw : M w = 0 := by
        by_contra h0
        exact hw_not (Finset.mem_filter.mpr ⟨hwW, h0⟩)
      simp [hMw]
    rw [hsub, hsum z]
  have hcard : 1 < W'.card := by
    by_contra! hle
    have hc1 : W'.card = 1 := le_antisymm hle hW'_ne.card_pos
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hc1
    have hw₀_mem : w₀ ∈ W' := hw₀_eq ▸ Finset.mem_singleton_self w₀
    have hw₀_ne : M w₀ ≠ 0 := (Finset.mem_filter.mp hw₀_mem).2
    apply hw₀_ne
    ext z
    have hz := hsum' z
    rw [hw₀_eq, Finset.sum_singleton] at hz
    exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
  obtain ⟨w₀, hw₀_mem, hmax⟩ := W'.exists_max_image (fun w ↦ ‖w‖) hW'_ne
  have hw₀_W : w₀ ∈ W := (Finset.mem_filter.mp hw₀_mem).1
  have hw₀_ne : M w₀ ≠ 0 := (Finset.mem_filter.mp hw₀_mem).2
  obtain ⟨θ₀, ε, δ, hε_pos, hε_pi, hδ_pos, hsep⟩ :=
    exists_angle_and_sep_of_max_norm hq hcard hw₀_mem hmax
  have hMw_bound : ∀ w : ℂ, ∃ Rw : ℝ, 1 ≤ Rw ∧ (w ∈ W' → ∀ r ≥ Rw, ∀ z : ℂ, ‖z‖ = r →
      ‖M w z‖ ≤ Real.exp ((δ / 4) * r ^ q)) := by
    intro w
    by_cases hw : w ∈ W'
    · have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
      have h2 : (fun r : ℝ ↦ ValueDistribution.characteristic (M w) ⊤ (2 * r)) =o[atTop]
          fun r : ℝ ↦ r ^ q := by
        have hcomp := (ho w hwW).comp_tendsto
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        have hO : (fun r : ℝ ↦ (2 * r) ^ q) =O[atTop] fun r : ℝ ↦ r ^ q := by
          refine IsBigO.of_bound ((2 : ℝ) ^ q) (Eventually.of_forall fun r ↦ ?_)
          rw [mul_pow, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num)]
        exact hcomp.trans_isBigO hO
      obtain ⟨Rw, hRw⟩ := eventually_atTop.mp (h2.bound (by positivity : 0 < δ / 12))
      refine ⟨max Rw 1, le_max_right _ _, fun _ r hr z hzr ↦ ?_⟩
      have hr1 : 1 ≤ r := (le_max_right Rw 1).trans hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have hchar_le : ValueDistribution.characteristic (M w) ⊤ (2 * r) ≤ (δ / 12) * r ^ q := by
        have hb := hRw r ((le_max_left Rw 1).trans hr)
        rwa [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg (by linarith)),
          Real.norm_of_nonneg (pow_nonneg hr_pos.le q)] at hb
      have hpl := ValueDistribution.posLog_norm_le_characteristic_of_differentiable
        (hdiff w hwW) z (by linarith : ‖z‖ < 2 * r)
      have hratio : (2 * r + ‖z‖) / (2 * r - ‖z‖) = 3 := by
        rw [hzr]
        field_simp [hr_pos.ne']
        ring
      rw [hratio] at hpl
      have hpl_le : Real.posLog ‖M w z‖ ≤ (δ / 4) * r ^ q := by linarith
      have hnorm_le : ‖M w z‖ ≤ Real.exp (Real.posLog ‖M w z‖) := by
        rcases le_or_gt ‖M w z‖ 1 with h1 | h1
        · exact h1.trans (Real.one_le_exp Real.posLog_nonneg)
        · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le),
            Real.exp_log (zero_lt_one.trans h1)]
      exact hnorm_le.trans (Real.exp_le_exp.mpr hpl_le)
    · exact ⟨1, le_rfl, fun hw' ↦ absurd hw' hw⟩
  choose R_fun hR_one hR_bound using hMw_bound
  let R₁ : ℝ := W'.sup' hW'_ne R_fun
  have hR₁_one : 1 ≤ R₁ := (hR_one w₀).trans (Finset.le_sup' R_fun hw₀_mem)
  have hW'_bound : ∀ r ≥ R₁, ∀ w ∈ W', ∀ z : ℂ, ‖z‖ = r →
      ‖M w z‖ ≤ Real.exp ((δ / 4) * r ^ q) := fun r hr w hw z hzr ↦
    hR_bound w hw r ((Finset.le_sup' R_fun hw).trans hr) z hzr
  have hpow_top : Tendsto (fun r : ℝ ↦ r ^ q) atTop atTop :=
    tendsto_pow_atTop (by omega : q ≠ 0)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    ((hpow_top.eventually_ge_atTop (Real.log (max (W'.card : ℝ) 1) / (δ / 4))).and
      (eventually_ge_atTop R₁))
  let C₀ : ℝ :=
    max |Real.log ‖M w₀ 0‖| |Real.log ‖meromorphicTrailingCoeffAt (M w₀) 0‖|
  let α : ℝ := ε * δ / (2 * Real.pi)
  have hα_pos : 0 < α := by positivity
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp
    ((((ho w₀ hw₀_W).bound (half_pos hα_pos)).and
      (hpow_top.eventually_gt_atTop (C₀ / (α / 2)))).and (eventually_ge_atTop R₂))
  obtain ⟨r, hr_R₃, hr_pos, hne_sphere⟩ :=
    exists_radius_sphere_ne_zero (hdiff w₀ hw₀_W) hw₀_ne R₃
  obtain ⟨⟨hchar_o, hC₀_lt⟩, hr_R₂⟩ := hR₃ r hr_R₃
  obtain ⟨hlog_le, hr_R₁⟩ := hR₂ r hr_R₂
  have hr1 : 1 ≤ r := hR₁_one.trans hr_R₁
  have hr_q_pos : 0 < r ^ q := pow_pos hr_pos q
  have hchar_bound : ValueDistribution.characteristic (M w₀) ⊤ r + C₀ < α * r ^ q := by
    rw [Real.norm_of_nonneg (ValueDistribution.characteristic_nonneg hr1),
      Real.norm_of_nonneg hr_q_pos.le] at hchar_o
    have hC₀' : C₀ < (α / 2) * r ^ q := by
      rw [mul_comm]
      exact (div_lt_iff₀ (half_pos hα_pos)).mp hC₀_lt
    linarith
  have hw₀_arc : ∀ θ ∈ Set.Icc (θ₀ - ε) (θ₀ + ε),
      ‖M w₀ (circleMap 0 r θ)‖ ≤ Real.exp (-(δ / 2) * r ^ q) := by
    intro θ hθ
    let z : ℂ := circleMap 0 r θ
    have hzr : ‖z‖ = r := by simp [z, abs_of_pos hr_pos]
    have hzq : z ^ q = (r : ℂ) ^ q * Complex.exp ((q : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp only [z, circleMap]
      rw [zero_add, mul_pow, ← exp_natCast_mul]
      congr 2
      ring
    have hsum_z : M w₀ z * Complex.exp (w₀ * z ^ q) =
        - ∑ w ∈ W'.erase w₀, M w z * Complex.exp (w * z ^ q) := by
      have hz0 := hsum' z
      rw [← Finset.add_sum_erase W' _ hw₀_mem] at hz0
      exact eq_neg_of_add_eq_zero_left hz0
    have hMw₀_eq : M w₀ z =
        - ∑ w ∈ W'.erase w₀, M w z * Complex.exp ((w - w₀) * z ^ q) := by
      calc M w₀ z = (M w₀ z * Complex.exp (w₀ * z ^ q)) * Complex.exp (-w₀ * z ^ q) := by
            rw [mul_assoc, ← Complex.exp_add]
            have h0 : w₀ * z ^ q + -w₀ * z ^ q = 0 := by ring
            rw [h0, Complex.exp_zero, mul_one]
        _ = (- ∑ w ∈ W'.erase w₀, M w z * Complex.exp (w * z ^ q)) *
              Complex.exp (-w₀ * z ^ q) := by rw [hsum_z]
        _ = - ∑ w ∈ W'.erase w₀, M w z * Complex.exp ((w - w₀) * z ^ q) := by
            rw [neg_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [mul_assoc, ← Complex.exp_add]
            congr 2
            ring
    have hterm_le : ∀ w ∈ W'.erase w₀,
        ‖M w z * Complex.exp ((w - w₀) * z ^ q)‖ ≤ Real.exp (-(3 * δ / 4) * r ^ q) := by
      intro w hw
      have hw_W' : w ∈ W' := Finset.mem_of_mem_erase hw
      have hMw_le : ‖M w z‖ ≤ Real.exp ((δ / 4) * r ^ q) := hW'_bound r hr_R₁ w hw_W' z hzr
      have hre_le : ((w - w₀) * z ^ q).re ≤ -δ * r ^ q := by
        rw [hzq, ← mul_assoc, mul_comm (w - w₀) ((r : ℂ) ^ q), mul_assoc,
          show ((r : ℂ) ^ q) = ((r ^ q : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
        have hsep_w := hsep θ hθ w hw
        nlinarith [hr_q_pos]
      rw [norm_mul, Complex.norm_exp]
      calc ‖M w z‖ * Real.exp ((w - w₀) * z ^ q).re
          ≤ Real.exp ((δ / 4) * r ^ q) * Real.exp (-δ * r ^ q) :=
            mul_le_mul hMw_le (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le
              (Real.exp_pos _).le
        _ = Real.exp (-(3 * δ / 4) * r ^ q) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have hcard_le : (W'.card : ℝ) ≤ Real.exp ((δ / 4) * r ^ q) := by
      have h1 : Real.log (max (W'.card : ℝ) 1) ≤ (δ / 4) * r ^ q := by
        rw [mul_comm]
        exact (div_le_iff₀ (by positivity : 0 < δ / 4)).mp hlog_le
      calc (W'.card : ℝ) ≤ max (W'.card : ℝ) 1 := le_max_left _ _
        _ = Real.exp (Real.log (max (W'.card : ℝ) 1)) :=
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
        _ ≤ Real.exp ((δ / 4) * r ^ q) := Real.exp_le_exp.mpr h1
    calc ‖M w₀ z‖
        = ‖∑ w ∈ W'.erase w₀, M w z * Complex.exp ((w - w₀) * z ^ q)‖ := by
            rw [hMw₀_eq, norm_neg]
      _ ≤ ∑ w ∈ W'.erase w₀, ‖M w z * Complex.exp ((w - w₀) * z ^ q)‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ W'.erase w₀, Real.exp (-(3 * δ / 4) * r ^ q) := Finset.sum_le_sum hterm_le
      _ = ((W'.erase w₀).card : ℝ) * Real.exp (-(3 * δ / 4) * r ^ q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W'.card : ℝ) * Real.exp (-(3 * δ / 4) * r ^ q) := by
            gcongr
            exact Finset.erase_subset w₀ W'
      _ ≤ Real.exp ((δ / 4) * r ^ q) * Real.exp (-(3 * δ / 4) * r ^ q) := by gcongr
      _ = Real.exp (-(δ / 2) * r ^ q) := by
            rw [← Real.exp_add]
            congr 1
            ring
  have hprox_lower : α * r ^ q ≤ ValueDistribution.proximity (M w₀)⁻¹ ⊤ r := by
    let g : ℝ → ℝ := fun φ ↦ Real.posLog ‖(M w₀ (circleMap 0 r (φ + (θ₀ - ε))))⁻¹‖
    have hM_ne : ∀ φ : ℝ, M w₀ (circleMap 0 r (φ + (θ₀ - ε))) ≠ 0 := fun φ ↦
      hne_sphere _ (circleMap_mem_sphere 0 hr_pos.le (φ + (θ₀ - ε)))
    have hg_cont : Continuous g := by
      refine Real.continuous_posLog.comp (Continuous.norm (Continuous.inv₀ ?_ hM_ne))
      exact (hdiff w₀ hw₀_W).continuous.comp
        ((continuous_circleMap 0 r).comp (continuous_id.add continuous_const))
    have hprox_eq : ValueDistribution.proximity (M w₀)⁻¹ ⊤ r =
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, g φ := by
      rw [ValueDistribution.proximity_top]
      simpa [smul_eq_mul, g] using
        Real.circleAverage_eq_integral_add (f := fun z ↦ Real.posLog ‖(M w₀)⁻¹ z‖)
          (c := 0) (R := r) (θ₀ - ε)
    have h2ε_le : 2 * ε ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    have hint_split : ∫ φ in (0 : ℝ)..2 * Real.pi, g φ =
        (∫ φ in (0 : ℝ)..2 * ε, g φ) + ∫ φ in (2 * ε)..2 * Real.pi, g φ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (2 * ε))
        (hg_cont.intervalIntegrable (2 * ε) (2 * Real.pi))).symm
    have hint_tail : 0 ≤ ∫ φ in (2 * ε)..2 * Real.pi, g φ :=
      intervalIntegral.integral_nonneg h2ε_le fun _ _ ↦ Real.posLog_nonneg
    have hint_head : (2 * ε) * ((δ / 2) * r ^ q) ≤ ∫ φ in (0 : ℝ)..2 * ε, g φ := by
      have hmono : ∫ φ in (0 : ℝ)..2 * ε, ((δ / 2) * r ^ q) ≤ ∫ φ in (0 : ℝ)..2 * ε, g φ := by
        refine intervalIntegral.integral_mono_on (by positivity)
          (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
          fun φ hφ ↦ ?_
        have hθ_mem : φ + (θ₀ - ε) ∈ Set.Icc (θ₀ - ε) (θ₀ + ε) :=
          ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        have hnorm_le := hw₀_arc (φ + (θ₀ - ε)) hθ_mem
        have hpos_z : 0 < ‖M w₀ (circleMap 0 r (φ + (θ₀ - ε)))‖ :=
          norm_pos_iff.mpr (hM_ne φ)
        have hinv_ge : Real.exp ((δ / 2) * r ^ q) ≤
            ‖(M w₀ (circleMap 0 r (φ + (θ₀ - ε))))⁻¹‖ := by
          rw [norm_inv, le_inv_comm₀ (Real.exp_pos _) hpos_z, ← Real.exp_neg]
          convert hnorm_le using 2
          ring
        have hlog_ge : (δ / 2) * r ^ q ≤
            Real.log ‖(M w₀ (circleMap 0 r (φ + (θ₀ - ε))))⁻¹‖ := by
          rw [← Real.log_exp ((δ / 2) * r ^ q)]
          exact Real.log_le_log (Real.exp_pos _) hinv_ge
        calc (δ / 2) * r ^ q ≤ Real.log ‖(M w₀ (circleMap 0 r (φ + (θ₀ - ε))))⁻¹‖ := hlog_ge
          _ ≤ g φ := by
              dsimp only [g]
              rw [Real.posLog_apply]
              exact le_max_right _ _
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact hmono
    rw [hprox_eq, hint_split]
    calc α * r ^ q = (2 * Real.pi)⁻¹ * ((2 * ε) * ((δ / 2) * r ^ q)) := by
          dsimp only [α]; field_simp [Real.pi_pos.ne']
      _ ≤ (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..2 * ε, g φ) := by gcongr
      _ ≤ (2 * Real.pi)⁻¹ *
            ((∫ φ in (0 : ℝ)..2 * ε, g φ) + ∫ φ in (2 * ε)..2 * Real.pi, g φ) := by
          gcongr
          linarith
  have hchar_inv_le : ValueDistribution.proximity (M w₀)⁻¹ ⊤ r ≤
      ValueDistribution.characteristic (M w₀) ⊤ r + C₀ := by
    have hfmt := ValueDistribution.characteristic_sub_characteristic_inv_le
      (fun z ↦ (((hdiff w₀ hw₀_W).differentiableOn.analyticOnNhd isOpen_univ) z
        trivial).meromorphicAt) (R := r)
    have hsub : ValueDistribution.characteristic (M w₀)⁻¹ ⊤ r -
        ValueDistribution.characteristic (M w₀) ⊤ r ≤ C₀ := by
      linarith [(abs_le.mp hfmt).1]
    have hlogc : 0 ≤ ValueDistribution.logCounting (M w₀)⁻¹ ⊤ r :=
      ValueDistribution.logCounting_nonneg hr1
    change ValueDistribution.proximity (M w₀)⁻¹ ⊤ r +
        ValueDistribution.logCounting (M w₀)⁻¹ ⊤ r -
        ValueDistribution.characteristic (M w₀) ⊤ r ≤ C₀ at hsub
    linarith
  linarith

/-- **Borel--Nevanlinna linear independence (polynomial-exponential version)**: if `S : Finset ℂ[X]`
consists of polynomials vanishing at `0` and `∑ Q ∈ S, (P Q).eval z * Complex.exp (Q.eval z) = 0`
for all `z : ℂ`, then `P Q = 0` for every `Q ∈ S`. -/
theorem eq_zero_of_sum_eval_mul_cexp_eq_zero {S : Finset ℂ[X]} (hS0 : ∀ Q ∈ S, Q.eval 0 = 0)
    {P : ℂ[X] → ℂ[X]} (hsum : ∀ z : ℂ, ∑ Q ∈ S, (P Q).eval z * Complex.exp (Q.eval z) = 0) :
    ∀ Q ∈ S, P Q = 0 := by
  classical
  have hind : ∀ d : ℕ, ∀ S : Finset ℂ[X], (∀ Q ∈ S, Q.natDegree ≤ d) →
      (∀ Q ∈ S, Q.eval 0 = 0) → ∀ P : ℂ[X] → ℂ[X],
      (∀ z : ℂ, ∑ Q ∈ S, (P Q).eval z * Complex.exp (Q.eval z) = 0) →
      ∀ Q ∈ S, P Q = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro S hSdeg hS0 P hsum Q₀ hQ₀
      rcases d with _ | k
      · have hQ₀_zero : Q₀ = 0 := by
          have hdeg0 : Q₀.natDegree = 0 := Nat.le_zero.mp (hSdeg Q₀ hQ₀)
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_zero_eq_eval_zero,
            hS0 Q₀ hQ₀, map_zero]
        have hS_sub : S ⊆ {0} := fun Q hQ ↦ by
          rw [Finset.mem_singleton]
          have hdeg0 : Q.natDegree = 0 := Nat.le_zero.mp (hSdeg Q hQ)
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_zero_eq_eval_zero,
            hS0 Q hQ, map_zero]
        have hS_eq : S = {0} := Finset.Subset.antisymm hS_sub
          (Finset.singleton_subset_iff.mpr (hQ₀_zero ▸ hQ₀))
        rw [hQ₀_zero]
        refine Polynomial.zero_of_eval_zero _ fun z ↦ ?_
        have hz := hsum z
        rw [hS_eq, Finset.sum_singleton] at hz
        simpa using hz
      · let d' : ℕ := k + 1
        let W : Finset ℂ := S.image fun Q ↦ Q.coeff d'
        let Sw : ℂ → Finset ℂ[X] := fun w ↦ S.filter fun Q ↦ Q.coeff d' = w
        let M : ℂ → ℂ → ℂ := fun w z ↦
          ∑ Q ∈ Sw w, (P Q).eval z * Complex.exp ((Q - Polynomial.C w * Polynomial.X ^ d').eval z)
        have hM_ep : ∀ w ∈ W, IsExpPolyOfOrderLe (d' - 1) (M w) := fun w _ ↦ by
          refine IsExpPolyOfOrderLe.sum fun Q hQ ↦ ?_
          have hQS : Q ∈ S := (Finset.mem_filter.mp hQ).1
          have hQw : Q.coeff d' = w := (Finset.mem_filter.mp hQ).2
          have hdeg_sub : (Q - Polynomial.C w * Polynomial.X ^ d').natDegree ≤ d' - 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
            have hnd : d' ≤ n := by omega
            rcases eq_or_lt_of_le hnd with rfl | hgt
            · simp [hQw]
            · have hQ0 : Q.coeff n = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt ((hSdeg Q hQS).trans_lt hgt)
              simp [hQ0, hgt.ne']
          exact (isExpPolyOfOrderLe_polynomial_eval (d' - 1) (P Q)).mul
            (isExpPolyOfOrderLe_cexp_eval hdeg_sub)
        have hM_sum : ∀ z : ℂ, ∑ w ∈ W, M w z * Complex.exp (w * z ^ d') = 0 := fun z ↦ by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := S) (t := W) (g := fun Q ↦ Q.coeff d')
            (fun Q hQ ↦ Finset.mem_image_of_mem _ hQ)
            (fun Q ↦ (P Q).eval z * Complex.exp (Q.eval z))
          rw [← hsum z, ← hfib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
        have hM_zero := eq_zero_of_sum_mul_cexp_mul_pow_eq_zero (q := d') (by omega)
          (fun w hw ↦ (hM_ep w hw).differentiable)
          (fun w hw ↦ (hM_ep w hw).characteristic_isLittleO_pow (by omega))
          hM_sum
        let w₀ : ℂ := Q₀.coeff d'
        have hw₀_W : w₀ ∈ W := Finset.mem_image_of_mem _ hQ₀
        have hMw₀ : M w₀ = 0 := hM_zero w₀ hw₀_W
        let shift : ℂ[X] → ℂ[X] := fun Q ↦ Q - Polynomial.C w₀ * Polynomial.X ^ d'
        have hshift_inj : Function.Injective shift := fun Q₁ Q₂ h ↦ by
          have h' := congrArg (· + Polynomial.C w₀ * Polynomial.X ^ d') h
          dsimp only [shift] at h'
          rwa [sub_add_cancel, sub_add_cancel] at h'
        let S' : Finset ℂ[X] := (Sw w₀).image shift
        let P' : ℂ[X] → ℂ[X] := fun R ↦ P (R + Polynomial.C w₀ * Polynomial.X ^ d')
        have hS'deg : ∀ R ∈ S', R.natDegree ≤ k := fun R hR ↦ by
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
          have hQS : Q ∈ S := (Finset.mem_filter.mp hQ).1
          have hQw : Q.coeff d' = w₀ := (Finset.mem_filter.mp hQ).2
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro n hn
          dsimp only [shift]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
          have hnd : d' ≤ n := by omega
          rcases eq_or_lt_of_le hnd with rfl | hgt
          · simp [hQw]
          · have hQ0 : Q.coeff n = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt ((hSdeg Q hQS).trans_lt hgt)
            simp [hQ0, hgt.ne']
        have hS'0 : ∀ R ∈ S', R.eval 0 = 0 := fun R hR ↦ by
          obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
          have hQS : Q ∈ S := (Finset.mem_filter.mp hQ).1
          simp [shift, hS0 Q hQS, d']
        have hS'sum : ∀ z : ℂ, ∑ R ∈ S', (P' R).eval z * Complex.exp (R.eval z) = 0 := fun z ↦ by
          have himg : ∑ R ∈ S', (P' R).eval z * Complex.exp (R.eval z) =
              ∑ Q ∈ Sw w₀, (P' (shift Q)).eval z * Complex.exp ((shift Q).eval z) :=
            Finset.sum_image (fun Q₁ _ Q₂ _ h ↦ hshift_inj h)
          rw [himg]
          have heq : ∑ Q ∈ Sw w₀, (P' (shift Q)).eval z * Complex.exp ((shift Q).eval z) =
              M w₀ z := by
            refine Finset.sum_congr rfl fun Q _ ↦ ?_
            simp [P', shift]
          rw [heq, hMw₀, Pi.zero_apply]
        have hQ₀_Sw : Q₀ ∈ Sw w₀ := Finset.mem_filter.mpr ⟨hQ₀, rfl⟩
        have hP' := ih k (by omega) S' hS'deg hS'0 P' hS'sum (shift Q₀)
          (Finset.mem_image_of_mem shift hQ₀_Sw)
        simpa [P', shift] using hP'
  exact hind (S.sup Polynomial.natDegree) S (fun Q hQ ↦ Finset.le_sup hQ) hS0 P hsum

/-- **Borel--Nevanlinna linear independence (distinct normalized frequencies)**: if `q ≥ 1`,
`W : Finset ℂ` with `0 ∉ W`, and `F₀`, `F w` (`w ∈ W`) are exponential polynomials of order at
most `q - 1` satisfying `F₀ z + ∑ w ∈ W, F w z * Complex.exp (w * z ^ q) = 0` for all `z : ℂ`,
then `F₀ = 0` and `F w = 0` for every `w ∈ W`. -/
theorem eq_zero_of_add_sum_mul_cexp_eq_zero {q : ℕ} (hq : 1 ≤ q) {W : Finset ℂ}
    (hW0 : (0 : ℂ) ∉ W) {F₀ : ℂ → ℂ} {F : ℂ → ℂ → ℂ}
    (hF₀ : IsExpPolyOfOrderLe (q - 1) F₀)
    (hF : ∀ w ∈ W, IsExpPolyOfOrderLe (q - 1) (F w))
    (hsum : ∀ z : ℂ, F₀ z + ∑ w ∈ W, F w z * Complex.exp (w * z ^ q) = 0) :
    F₀ = 0 ∧ ∀ w ∈ W, F w = 0 := by
  let M : ℂ → ℂ → ℂ := fun w ↦ if w = 0 then F₀ else F w
  have hM_diff : ∀ w ∈ insert 0 W, Differentiable ℂ (M w) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwW
    · simpa [M] using hF₀.differentiable
    · have hw0 : w ≠ 0 := fun h0 ↦ hW0 (h0 ▸ hwW)
      simpa [M, hw0] using (hF w hwW).differentiable
  have hM_o : ∀ w ∈ insert 0 W,
      ValueDistribution.characteristic (M w) ⊤ =o[atTop] fun r : ℝ ↦ r ^ q := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwW
    · simpa [M] using hF₀.characteristic_isLittleO_pow hq
    · have hw0 : w ≠ 0 := fun h0 ↦ hW0 (h0 ▸ hwW)
      simpa [M, hw0] using (hF w hwW).characteristic_isLittleO_pow hq
  have hM_sum : ∀ z : ℂ, ∑ w ∈ insert 0 W, M w z * Complex.exp (w * z ^ q) = 0 := by
    intro z
    have hW_sum : ∑ w ∈ W, M w z * Complex.exp (w * z ^ q) =
        ∑ w ∈ W, F w z * Complex.exp (w * z ^ q) := by
      refine Finset.sum_congr rfl fun w hwW ↦ ?_
      have hw0 : w ≠ 0 := fun h0 ↦ hW0 (h0 ▸ hwW)
      simp [M, hw0]
    rw [Finset.sum_insert hW0, hW_sum]
    simpa [M] using hsum z
  have hM_zero := eq_zero_of_sum_mul_cexp_mul_pow_eq_zero hq hM_diff hM_o hM_sum
  refine ⟨?_, fun w hwW ↦ ?_⟩
  · simpa [M] using hM_zero 0 (Finset.mem_insert_self 0 W)
  · have hw0 : w ≠ 0 := fun h0 ↦ hW0 (h0 ▸ hwW)
    simpa [M, hw0] using hM_zero w (Finset.mem_insert_of_mem hwW)

/-- Indexed `Fin m` variant of `Complex.eq_zero_of_add_sum_mul_cexp_eq_zero`. -/
theorem eq_zero_of_add_sum_fin_mul_cexp_eq_zero {q m : ℕ} (hq : 1 ≤ q) {F₀ : ℂ → ℂ}
    {F : Fin m → ℂ → ℂ} {w : Fin m → ℂ} (hF₀ : IsExpPolyOfOrderLe (q - 1) F₀)
    (hF : ∀ j, IsExpPolyOfOrderLe (q - 1) (F j)) (hw_ne : ∀ j, w j ≠ 0)
    (hw_inj : Function.Injective w)
    (hsum : ∀ z : ℂ, F₀ z + ∑ j : Fin m, F j z * Complex.exp (w j * z ^ q) = 0) :
    F₀ = 0 ∧ ∀ j, F j = 0 := by
  classical
  let W : Finset ℂ := Finset.univ.image w
  have hW0 : (0 : ℂ) ∉ W := by
    simp only [W, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj ↦ hw_ne j hj
  let G : ℂ → ℂ → ℂ := fun u z ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ w j = u), F j z
  have hG_ep : ∀ u ∈ W, IsExpPolyOfOrderLe (q - 1) (G u) := fun u _ ↦
    IsExpPolyOfOrderLe.sum fun j _ ↦ hF j
  have hG_sum : ∀ z : ℂ, F₀ z + ∑ u ∈ W, G u z * Complex.exp (u * z ^ q) = 0 := fun z ↦ by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m))) (t := W) (g := w)
      (fun j _ ↦ Finset.mem_image_of_mem w (Finset.mem_univ j))
      (fun j ↦ F j z * Complex.exp (w j * z ^ q))
    rw [← hsum z, ← hfib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  obtain ⟨h0, hW_zero⟩ := eq_zero_of_add_sum_mul_cexp_eq_zero hq hW0 hF₀ hG_ep hG_sum
  refine ⟨h0, fun j ↦ ?_⟩
  have hGj : G (w j) = 0 := hW_zero (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j))
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ w i = w j) = {j} := by
    ext i
    simp [hw_inj.eq_iff]
  ext z
  have hGz := congr_fun hGj z
  simpa [G, hfilt] using hGz


end Complex
