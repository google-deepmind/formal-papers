module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Compact

/-!
# Cîrtoaje's Equal Variables Method for Real Symmetric Extremal Problems

This module formalizes Vasile Cîrtoaje's *Equal Variables Method* (Cîrtoaje, *Algebraic
Inequalities*, Editura GIL, 2006, Ch. 5; *Creative Math. Inform.* 24(2), 2015) under standard
Lean axioms. For `d ≥ 3`, `k ≠ 1`, and `f : ℝ → ℝ` differentiable on `(0, ∞)` with strictly
convex `u ↦ deriv f (u ^ (1 / (k - 1)))` (or `u ↦ deriv f u⁻¹` for `k = 0`), `f x + f y + f z` is
strictly increasing in `x` along continuous curves `0 < x < y x < z x` preserving `x + y + z` and
`x ^ k + y ^ k + z ^ k` (or `x * y * z`), forcing global extremizers into equal-variables form.

## Main declarations

* `Real.strict_lt_threeVar_rpow_curve`: strict increase along three-variable power-sum curves.
* `Real.equalVariables_neg_max`, `Real.equalVariables_neg_min`: global extrema for `k < 0`.
* `Real.equalVariables_zero_max`, `Real.equalVariables_zero_min`: global extrema for `k = 0`.
* `Real.equalVariables_pos_max_of_continuousWithinAt`,
  `Real.equalVariables_pos_min_of_continuousWithinAt`: global extrema for `0 < k ≠ 1` and `f`
  right-continuous at `0`.
* `Real.equalVariables_pos_max_of_tendsto_atBot`: global maximum for `0 < k ≠ 1` and
  `Tendsto f (nhdsWithin 0 (Ioi 0)) atBot`.
* `Real.exists_upper_bound_Ioc_of_convexOn_deriv_rpow`,
  `Real.not_tendsto_atTop_of_convexOn_deriv_rpow`: upper boundedness near `0⁺` for `0 < k ≠ 1`.
* `Real.equalVariables_pos_quartic_witness`, `Real.equalVariables_pos_neg_inv_atBot_witness`,
  `Real.equalVariables_zero_neg_inv_witness`, `Real.equalVariables_neg_rpow_witness`: witnesses.

## References

* Alvan Arulandu, *Resolving the Edge of a Quantum Pyramid*, arXiv:2606.14698 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace Real

open Set Filter

private def replaceThreeSort {d : ℕ} (x : Fin d → ℝ) (i₁ i₂ i₃ : Fin d) (x' y' z' : ℝ) :
    Fin d → ℝ :=
  let w := Function.update (Function.update (Function.update x i₁ x') i₂ y') i₃ z'
  w ∘ Tuple.sort w

private lemma sum_comp_replaceThreeSort_eq {d : ℕ} (x : Fin d → ℝ) {i₁ i₂ i₃ : Fin d}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (x' y' z' : ℝ) (F : ℝ → ℝ) :
    (∑ j, F (replaceThreeSort x i₁ i₂ i₃ x' y' z' j)) =
      (∑ j, F (x j)) + ((F x' + F y' + F z') - (F (x i₁) + F (x i₂) + F (x i₃))) := by
  classical
  let w := Function.update (Function.update (Function.update x i₁ x') i₂ y') i₃ z'
  change (∑ j, F (w (Tuple.sort w j))) = _; rw [Equiv.sum_comp (Tuple.sort w) (fun j ↦ F (w j))]
  let s : Finset (Fin d) := {i₁, i₂, i₃}
  have hi1 : i₁ ∉ ({i₂, i₃} : Finset (Fin d)) := by simp [h12, h13]
  have hi2 : i₂ ∉ ({i₃} : Finset (Fin d)) := by simp [h23]
  have hs_w : ∑ j ∈ s, F (w j) = F x' + F y' + F z' := by
    rw [Finset.sum_insert hi1, Finset.sum_insert hi2, Finset.sum_singleton]
    simp [w, h12, h13, h23, add_assoc]
  have hs_x : ∑ j ∈ s, F (x j) = F (x i₁) + F (x i₂) + F (x i₃) := by
    rw [Finset.sum_insert hi1, Finset.sum_insert hi2, Finset.sum_singleton, add_assoc]
  have hrest : ∑ j ∈ Finset.univ \ s, F (w j) = ∑ j ∈ Finset.univ \ s, F (x j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hj; simp [w, hj.1, hj.2.1, hj.2.2]
  rw [← Finset.sum_sdiff (Finset.subset_univ s), ← Finset.sum_sdiff (s₁ := s)
    (Finset.subset_univ s), hrest, hs_w, hs_x]; ring

private lemma replaceThreeSort_spec {d : ℕ} {P : ℝ → Prop} {x : Fin d → ℝ} (hx : ∀ i, P (x i))
    {i₁ i₂ i₃ : Fin d} (h12 : i₁ < i₂) (h23 : i₂ < i₃) {x' y' z' : ℝ}
    (hx' : P x') (hy' : P y') (hz' : P z') (hs : x' + y' + z' = x i₁ + x i₂ + x i₃)
    {G : ℝ → ℝ} (hg : G x' + G y' + G z' = G (x i₁) + G (x i₂) + G (x i₃)) (f : ℝ → ℝ) :
    let y := replaceThreeSort x i₁ i₂ i₃ x' y' z'
    ((∀ j, P (y j)) ∧ Monotone y ∧ (∑ j, y j = ∑ j, x j) ∧ ∑ j, G (y j) = ∑ j, G (x j)) ∧
      (∑ j, f (y j)) =
        (∑ j, f (x j)) + ((f x' + f y' + f z') - (f (x i₁) + f (x i₂) + f (x i₃))) := by
  have h13 := (h12.trans h23).ne
  refine ⟨⟨fun j ↦ ?_, Tuple.monotone_sort _,
    by rw [sum_comp_replaceThreeSort_eq x h12.ne h13 h23.ne x' y' z' (fun t ↦ t)]; linarith,
    by rw [sum_comp_replaceThreeSort_eq x h12.ne h13 h23.ne x' y' z' G]; linarith⟩,
    sum_comp_replaceThreeSort_eq x h12.ne h13 h23.ne x' y' z' f⟩
  classical
  let w := Function.update (Function.update (Function.update x i₁ x') i₂ y') i₃ z'
  change P (w (Tuple.sort w j)); generalize Tuple.sort w j = r
  rcases eq_or_ne r i₃ with rfl | hr3; · simpa [w] using hz'
  rcases eq_or_ne r i₂ with rfl | hr2; · simpa [w, hr3] using hy'
  rcases eq_or_ne r i₁ with rfl | hr1; · simpa [w, hr3, hr2] using hx'
  simpa [w, hr3, hr2, hr1] using hx r

private lemma rpow_lt_rpow_of_neg_exp {x y p : ℝ} (hx : 0 < x) (hxy : x < y) (hp : p < 0) :
    y ^ p < x ^ p := by
  have hy : 0 < y := hx.trans hxy
  have hinv := (inv_lt_inv₀ (rpow_pos_of_pos hy _) (rpow_pos_of_pos hx _)).mpr
    (rpow_lt_rpow hx.le hxy (neg_pos.mpr hp))
  rwa [← rpow_neg hy.le, ← rpow_neg hx.le, neg_neg] at hinv

private lemma strictConvexOn_three_point {g : ℝ → ℝ} (hg : StrictConvexOn ℝ (Ioi 0) g)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    0 < (c - b) * g a - (c - a) * g b + (b - a) * g c := by
  have hac : a < c := hab.trans hbc; have hd : 0 < c - a := sub_pos.mpr hac
  have hc := @hg.2 a ha c (ha.trans hac) hac.ne ((c - b) / (c - a)) ((b - a) / (c - a))
    (div_pos (sub_pos.mpr hbc) hd) (div_pos (sub_pos.mpr hab) hd) (by field_simp [hd.ne']; ring)
  rw [show ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b by
    simp only [smul_eq_mul]; field_simp [hd.ne']; ring] at hc
  change g b < (c - b) / (c - a) * g a + (b - a) / (c - a) * g c at hc
  have hm := mul_lt_mul_of_pos_left hc hd; field_simp [hd.ne'] at hm; linarith

private lemma strictConvexOn_chord_div_pos {g : ℝ → ℝ} (hg : StrictConvexOn ℝ (Ioi 0) g)
    {k x y z : ℝ} (hk1 : k ≠ 1) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < ((z ^ (k - 1) - y ^ (k - 1)) * g (x ^ (k - 1)) -
      (z ^ (k - 1) - x ^ (k - 1)) * g (y ^ (k - 1)) +
      (y ^ (k - 1) - x ^ (k - 1)) * g (z ^ (k - 1))) / (z ^ (k - 1) - y ^ (k - 1)) := by
  have hy : 0 < y := hx.trans hxy
  rcases lt_or_gt_of_ne hk1 with hk_lt | hk_gt
  · have hwv := rpow_lt_rpow_of_neg_exp hy hyz (sub_neg.mpr hk_lt)
    have hpos := strictConvexOn_three_point hg (rpow_pos_of_pos (hy.trans hyz) _) hwv
      (rpow_lt_rpow_of_neg_exp hx hxy (sub_neg.mpr hk_lt))
    exact div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hwv)
  · have hvw := rpow_lt_rpow hy.le hyz (sub_pos.mpr hk_gt)
    exact div_pos (strictConvexOn_three_point hg (rpow_pos_of_pos hx _)
      (rpow_lt_rpow hx.le hxy (sub_pos.mpr hk_gt)) hvw) (sub_pos.mpr hvw)

private lemma exists_uIcc_mvt_rpow {φ : ℝ → ℝ} {k : ℝ}
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (t ^ (k - 1)) t) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ξ ∈ uIcc a b, φ b - φ a = ξ ^ (k - 1) * (b - a) := by
  have hlt : ∀ {u v : ℝ}, 0 < u → u < v → ∃ ξ ∈ Icc u v, φ v - φ u = ξ ^ (k - 1) * (v - u) :=
    fun hu huv ↦ by
      obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ t ^ (k - 1)) huv
        (fun t ht ↦ (hφ t (hu.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hφ t (hu.trans ht.1))
      exact ⟨ξ, Ioo_subset_Icc_self hξ, by field_simp [sub_ne_zero.mpr huv.ne'] at hs; linarith⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, heq⟩ := hlt ha hab; exact ⟨ξ, Icc_subset_uIcc hξ, heq⟩
  · exact ⟨a, left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, heq⟩ := hlt hb hba; exact ⟨ξ, Icc_subset_uIcc' hξ, by linarith⟩

private lemma strict_lt_of_threeVar_curve {k S C x_a x_b : ℝ} (hk1 : k ≠ 1) (hlt : x_a < x_b)
    {f g φ y z : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf_cont : ContinuousOn f (Icc x_a x_b)) (hg_conv : StrictConvexOn ℝ (Ioi 0) g)
    (hg_eq : ∀ t : ℝ, 0 < t → deriv f t = g (t ^ (k - 1)))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (t ^ (k - 1)) t)
    (hy_cont : ContinuousOn y (Icc x_a x_b)) (hz_cont : ContinuousOn z (Icc x_a x_b))
    (hyz_pos : ∀ x ∈ Icc x_a x_b, 0 < y x ∧ 0 < z x)
    (hord : ∀ x ∈ Ioo x_a x_b, 0 < x ∧ x < y x ∧ y x < z x)
    (hsum : ∀ x ∈ Ioo x_a x_b, x + y x + z x = S)
    (hphi_sum : ∀ x ∈ Ioo x_a x_b, φ x + φ (y x) + φ (z x) = C) :
    f x_a + f (y x_a) + f (z x_a) < f x_b + f (y x_b) + f (z x_b) := by
  let Φ : ℝ → ℝ := fun x ↦ f x + f (y x) + f (z x)
  have hΦ_cont : ContinuousOn Φ (Icc x_a x_b) :=
    (hf_cont.add (hf_diff.continuousOn.comp hy_cont fun x hx ↦ (hyz_pos x hx).1)).add
      (hf_diff.continuousOn.comp hz_cont fun x hx ↦ (hyz_pos x hx).2)
  refine strictMonoOn_of_deriv_pos (convex_Icc x_a x_b) hΦ_cont ?_
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  rw [interior_Icc]; intro x₀ hx₀; rcases hord x₀ hx₀ with ⟨hx₀_pos, hxy₀, hyz₀⟩
  have hy₀_pos : 0 < y x₀ := hx₀_pos.trans hxy₀; have hz₀_pos : 0 < z x₀ := hy₀_pos.trans hyz₀
  have hlim_q : ∀ (q : ℝ → ℝ), ContinuousOn q (Icc x_a x_b) → 0 < q x₀ →
      ∃ ξ : ℝ → ℝ, (∀ x, 0 < q x → φ (q x) - φ (q x₀) = ξ x ^ (k - 1) * (q x - q x₀)) ∧
        Tendsto (fun x ↦ ξ x ^ (k - 1)) (nhdsWithin x₀ {x₀}ᶜ) (nhds (q x₀ ^ (k - 1))) := by
    intro q hq_c hq0
    choose ξ hξ using fun x ↦ show ∃ c ∈ uIcc (q x₀) (q x),
        0 < q x → φ (q x) - φ (q x₀) = c ^ (k - 1) * (q x - q x₀) by
      by_cases hqx : 0 < q x
      · obtain ⟨c, hc, heq⟩ := exists_uIcc_mvt_rpow hφ hq0 hqx; exact ⟨c, hc, fun _ ↦ heq⟩
      · exact ⟨q x₀, left_mem_uIcc, fun h ↦ absurd h hqx⟩
    have hq_at : Tendsto q (nhdsWithin x₀ {x₀}ᶜ) (nhds (q x₀)) :=
      ((hq_c x₀ (Ioo_subset_Icc_self hx₀)).continuousAt
        (mem_of_superset (Ioo_mem_nhds hx₀.1 hx₀.2) Ioo_subset_Icc_self)).tendsto.mono_left
        inf_le_left
    exact ⟨ξ, fun x ↦ (hξ x).2, (continuousAt_rpow_const (q x₀) (k - 1)
      (Or.inl hq0.ne')).tendsto.comp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa [min_self] using (tendsto_const_nhds (x := q x₀)).min hq_at)
        (by simpa [max_self] using (tendsto_const_nhds (x := q x₀)).max hq_at)
        (Eventually.of_forall fun x ↦ (hξ x).1.1) (Eventually.of_forall fun x ↦ (hξ x).1.2))⟩
  obtain ⟨ξx, hξx, hU⟩ := hlim_q (fun x ↦ x) continuousOn_id hx₀_pos
  obtain ⟨ξy, hξy, hV⟩ := hlim_q y hy_cont hy₀_pos
  obtain ⟨ξz, hξz, hW⟩ := hlim_q z hz_cont hz₀_pos
  have hden_ne : z x₀ ^ (k - 1) - y x₀ ^ (k - 1) ≠ 0 := by
    rcases lt_or_gt_of_ne hk1 with hlt' | hgt'
    · exact sub_ne_zero.mpr (rpow_lt_rpow_of_neg_exp hy₀_pos hyz₀ (sub_neg.mpr hlt')).ne
    · exact sub_ne_zero.mpr (rpow_lt_rpow hy₀_pos.le hyz₀ (sub_pos.mpr hgt')).ne'
  have hslope_ev : ∀ᶠ x in nhdsWithin x₀ {x₀}ᶜ,
      slope y x₀ x = -(ξz x ^ (k - 1) - ξx x ^ (k - 1)) / (ξz x ^ (k - 1) - ξy x ^ (k - 1)) ∧
      slope z x₀ x = (ξy x ^ (k - 1) - ξx x ^ (k - 1)) / (ξz x ^ (k - 1) - ξy x ^ (k - 1)) := by
    filter_upwards [(hW.sub hV).eventually_ne hden_ne,
      nhdsWithin_le_nhds (Ioo_mem_nhds hx₀.1 hx₀.2), self_mem_nhdsWithin] with x hden hx hne
    rcases hord x hx with ⟨hx_pos, hxy, hyz⟩
    have hs1 : (x - x₀) + (y x - y x₀) + (z x - z x₀) = 0 := by linarith [hsum x hx, hsum x₀ hx₀]
    have hp : (φ x - φ x₀) + (φ (y x) - φ (y x₀)) + (φ (z x) - φ (z x₀)) = 0 := by
      linarith [hphi_sum x hx, hphi_sum x₀ hx₀]
    rw [hξx x hx_pos, hξy x (hx_pos.trans hxy), hξz x ((hx_pos.trans hxy).trans hyz),
      show z x - z x₀ = -(x - x₀) - (y x - y x₀) by linarith] at hp
    have hx_sub : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hsy : slope y x₀ x =
        -(ξz x ^ (k - 1) - ξx x ^ (k - 1)) / (ξz x ^ (k - 1) - ξy x ^ (k - 1)) := by
      rw [slope_def_field]; field_simp [hden, hx_sub]; linarith
    have hsz : slope z x₀ x = -1 - slope y x₀ x := by
      rw [slope_def_field, slope_def_field]; field_simp [hx_sub]; linarith
    exact ⟨hsy, by rw [hsz, hsy]; field_simp [hden]; ring⟩
  have hdy : HasDerivAt y
      (-(z x₀ ^ (k - 1) - x₀ ^ (k - 1)) / (z x₀ ^ (k - 1) - y x₀ ^ (k - 1))) x₀ :=
    hasDerivAt_iff_tendsto_slope.mpr (((hW.sub hU).neg.div (hW.sub hV) hden_ne).congr'
      (by filter_upwards [hslope_ev] with x hx using hx.1.symm))
  have hdz : HasDerivAt z
      ((y x₀ ^ (k - 1) - x₀ ^ (k - 1)) / (z x₀ ^ (k - 1) - y x₀ ^ (k - 1))) x₀ :=
    hasDerivAt_iff_tendsto_slope.mpr (((hV.sub hU).div (hW.sub hV) hden_ne).congr'
      (by filter_upwards [hslope_ev] with x hx using hx.2.symm))
  have hdf_at : ∀ t : ℝ, 0 < t → HasDerivAt f (g (t ^ (k - 1))) t := fun t ht ↦ by
    rw [← hg_eq t ht]; exact (hf_diff.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hdΦ : HasDerivAt Φ (((z x₀ ^ (k - 1) - y x₀ ^ (k - 1)) * g (x₀ ^ (k - 1)) -
      (z x₀ ^ (k - 1) - x₀ ^ (k - 1)) * g (y x₀ ^ (k - 1)) +
      (y x₀ ^ (k - 1) - x₀ ^ (k - 1)) * g (z x₀ ^ (k - 1))) /
      (z x₀ ^ (k - 1) - y x₀ ^ (k - 1))) x₀ :=
    (((hdf_at x₀ hx₀_pos).add ((hdf_at _ hy₀_pos).comp x₀ hdy)).add
      ((hdf_at _ hz₀_pos).comp x₀ hdz)).congr_deriv (by field_simp [hden_ne]; ring)
  rw [hdΦ.deriv]; exact strictConvexOn_chord_div_pos hg_conv hk1 hx₀_pos hxy₀ hyz₀

/-- **Three-variable curve monotonicity**: along any continuous parametrization `(x, y x, z x)`
on `[x_a, x_b]` (`x_a < x_b`) with `0 < y x, z x` on `[x_a, x_b]`, `0 < x < y x < z x` on
`(x_a, x_b)`, and constant `x + y x + z x = S` and `x ^ k + y x ^ k + z x ^ k = Q` (`k ≠ 0, 1`),
`f x_a + f (y x_a) + f (z x_a) < f x_b + f (y x_b) + f (z x_b)`. -/
theorem strict_lt_threeVar_rpow_curve {k S Q x_a x_b : ℝ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hlt : x_a < x_b) {f y z : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf_cont : ContinuousOn f (Icc x_a x_b))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    (hy_cont : ContinuousOn y (Icc x_a x_b)) (hz_cont : ContinuousOn z (Icc x_a x_b))
    (hyz_pos : ∀ x ∈ Icc x_a x_b, 0 < y x ∧ 0 < z x)
    (hord : ∀ x ∈ Ioo x_a x_b, 0 < x ∧ x < y x ∧ y x < z x)
    (hsum : ∀ x ∈ Ioo x_a x_b, x + y x + z x = S)
    (hrpow : ∀ x ∈ Ioo x_a x_b, x ^ k + y x ^ k + z x ^ k = Q) :
    f x_a + f (y x_a) + f (z x_a) < f x_b + f (y x_b) + f (z x_b) :=
  strict_lt_of_threeVar_curve (φ := fun t ↦ t ^ k / k) (C := Q / k) hk1 hlt hf_diff hf_cont
    hg_conv (fun t ht ↦ by
      rw [← rpow_mul ht.le, mul_one_div_cancel (sub_ne_zero.mpr hk1), rpow_one])
    (fun t ht ↦ ((hasDerivAt_rpow_const (Or.inl ht.ne')).div_const k).congr_deriv
      (by field_simp [hk0]))
    hy_cont hz_cont hyz_pos hord hsum fun x hx ↦ by rw [← add_div, ← add_div, hrpow x hx]

private def phiK (k t : ℝ) : ℝ := if k = 0 then log t else t ^ k / k

private def tauK (k : ℝ) : ℝ := if 1 < k then 1 else -1

private lemma tauK_ne_zero (k : ℝ) : tauK k ≠ 0 := by unfold tauK; split_ifs <;> norm_num

private lemma hasDerivAt_phiK {k t : ℝ} (ht : 0 < t) : HasDerivAt (phiK k) (t ^ (k - 1)) t := by
  unfold phiK; by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, zero_sub, rpow_neg_one]; exact hasDerivAt_log ht.ne'
  · simp only [hk, ↓reduceIte]
    exact ((hasDerivAt_rpow_const (Or.inl ht.ne')).div_const k).congr_deriv (by field_simp [hk])

private lemma continuousAt_phiK_comp {k x : ℝ} {u : ℝ → ℝ} (hu : ContinuousAt u x)
    (h : 0 < u x ∨ 0 < k) : ContinuousAt (fun t ↦ phiK k (u t)) x := by
  refine (?_ : ContinuousAt (phiK k) (u x)).comp hu; unfold phiK
  rcases h with htp | hkp
  · by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]; exact continuousAt_log htp.ne'
    · simp only [hk, ↓reduceIte]; exact (continuousAt_rpow_const _ k (Or.inl htp.ne')).div_const k
  · simp only [hkp.ne', ↓reduceIte]
    exact (continuousAt_rpow_const _ k (Or.inr hkp.le)).div_const k

private lemma tauK_mul_rpow_sub_pos {k a b : ℝ} (hk1 : k ≠ 1) (ha : 0 < a) (hab : a < b) :
    0 < tauK k * (b ^ (k - 1) - a ^ (k - 1)) := by
  unfold tauK; rcases lt_or_gt_of_ne hk1 with hlt | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)]
    linarith [rpow_lt_rpow_of_neg_exp ha hab (sub_neg.mpr hlt)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    linarith [rpow_lt_rpow ha.le hab (sub_pos.mpr hgt)]

private lemma strictMonoOn_psi_phiK {k B : ℝ} (m : ℝ) (hk1 : k ≠ 1) (hm : 0 < m)
    (hBm : B < m ∨ (0 < k ∧ B ≤ m)) :
    ContinuousOn (fun d ↦ tauK k * (phiK k (m - d) + phiK k (m + d))) (Icc 0 B) ∧
      StrictMonoOn (fun d ↦ tauK k * (phiK k (m - d) + phiK k (m + d))) (Icc 0 B) := by
  let ψ : ℝ → ℝ := fun d ↦ tauK k * (phiK k (m - d) + phiK k (m + d))
  have hc1 : Continuous (fun d : ℝ ↦ m - d) := continuous_const.sub continuous_id
  have hc2 : Continuous (fun d : ℝ ↦ m + d) := continuous_const.add continuous_id
  have hcont : ContinuousOn ψ (Icc 0 B) := continuousOn_const.mul (ContinuousOn.add
    (fun d hd ↦ (continuousAt_phiK_comp hc1.continuousAt
      (by
        rcases hBm with hlt | ⟨hk, hle⟩
        · exact Or.inl (by linarith [hd.2])
        · exact Or.inr hk)).continuousWithinAt)
    (fun d hd ↦ (continuousAt_phiK_comp hc2.continuousAt
      (Or.inl (by linarith [hd.1]))).continuousWithinAt))
  refine ⟨hcont, strictMonoOn_of_deriv_pos (convex_Icc 0 B) hcont ?_⟩
  rw [interior_Icc]; intro d hd
  have hBm_le : B ≤ m := hBm.elim le_of_lt And.right
  have hsub : 0 < m - d := by linarith [hd.2]
  have hadd : 0 < m + d := by linarith [hd.1]
  have hdψ : HasDerivAt ψ (tauK k * ((m + d) ^ (k - 1) - (m - d) ^ (k - 1))) d := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ phiK k (m - t)) (-(m - d) ^ (k - 1)) d := by
      simpa [Function.comp_def, neg_mul] using
        HasDerivAt.comp d (hasDerivAt_phiK (k := k) hsub)
          ((hasDerivAt_const d m).sub (hasDerivAt_id d))
    have hd2 : HasDerivAt (fun t : ℝ ↦ phiK k (m + t)) ((m + d) ^ (k - 1)) d := by
      simpa [Function.comp_def] using
        HasDerivAt.comp d (hasDerivAt_phiK (k := k) hadd)
          ((hasDerivAt_const d m).add (hasDerivAt_id d))
    exact ((hd1.add hd2).const_mul (tauK k)).congr_deriv (by ring)
  rw [hdψ.deriv]; exact tauK_mul_rpow_sub_pos hk1 hsub (by linarith [hd.1])

private lemma continuousAt_psi_bounds {k S C x : ℝ} (hx_nn : 0 ≤ x) (hx_or_k : 0 < x ∨ 0 < k)
    (hxm : x < (S - x) / 2) :
    ContinuousAt (fun t ↦ tauK k * (C - phiK k t)) x ∧
      ContinuousAt (fun t ↦ tauK k * (2 * phiK k ((S - t) / 2))) x ∧
      ContinuousAt (fun t ↦ tauK k * (phiK k t + phiK k (S - 2 * t))) x := by
  have hm_c : Continuous (fun t : ℝ ↦ (S - t) / 2) :=
    (continuous_const.sub continuous_id).div_const 2
  have hz_c : Continuous (fun t : ℝ ↦ S - 2 * t) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  exact ⟨continuousAt_const.mul
      (continuousAt_const.sub (continuousAt_phiK_comp continuousAt_id hx_or_k)),
    continuousAt_const.mul (continuousAt_const.mul
      (continuousAt_phiK_comp hm_c.continuousAt (Or.inl (hx_nn.trans_lt hxm)))),
    continuousAt_const.mul ((continuousAt_phiK_comp continuousAt_id hx_or_k).add
      (continuousAt_phiK_comp hz_c.continuousAt (Or.inl (by linarith))))⟩

private lemma perturb_phiK_curve {k S C x_a x_b : ℝ} (hk1 : k ≠ 1) (hlt : x_a < x_b)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf_cont : ContinuousOn f (Icc x_a x_b))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    (hxa_nn : 0 ≤ x_a) (hxa_or_k : 0 < x_a ∨ 0 < k) (hxb_m : x_b < (S - x_b) / 2)
    (h_left : tauK k * (2 * phiK k ((S - x_a) / 2)) ≤ tauK k * (C - phiK k x_a))
    (h_right : tauK k * (C - phiK k x_b) ≤ tauK k * (phiK k x_b + phiK k (S - 2 * x_b))) :
    ∃ y z : ℝ → ℝ,
      (∀ x ∈ Icc x_a x_b, 0 < y x ∧ 0 < z x ∧ x + y x + z x = S ∧
        phiK k x + phiK k (y x) + phiK k (z x) = C) ∧
      (∀ x ∈ Icc x_a x_b, ∀ y₀ z₀ : ℝ, x ≤ y₀ → y₀ ≤ z₀ →
        x + y₀ + z₀ = S → phiK k x + phiK k y₀ + phiK k z₀ = C → y x = y₀ ∧ z x = z₀) ∧
      f x_a + f (y x_a) + f (z x_a) < f x_b + f (y x_b) + f (z x_b) := by
  classical
  let m : ℝ → ℝ := fun x ↦ (S - x) / 2; let B : ℝ → ℝ := fun x ↦ m x - x
  let T : ℝ → ℝ := fun x ↦ tauK k * (C - phiK k x)
  let Ψ : ℝ → ℝ → ℝ := fun x d ↦ tauK k * (phiK k (m x - d) + phiK k (m x + d))
  have hx_lt_m : ∀ x ∈ Icc x_a x_b, x < m x := fun x hx ↦ by dsimp [m]; linarith [hx.2, hxb_m]
  have hx_ok : ∀ x ∈ Icc x_a x_b, 0 < x ∨ 0 < k := fun x hx ↦ hxa_or_k.imp (·.trans_le hx.1) id
  have hc_bds := fun x hx ↦ continuousAt_psi_bounds (S := S) (C := C)
    (hxa_nn.trans hx.1) (hx_ok x hx) (hx_lt_m x hx)
  let g0 : ℝ → ℝ := fun x ↦ T x - tauK k * (2 * phiK k (m x))
  have hg0_mono : StrictMonoOn g0 (Icc x_a x_b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x_a x_b)
      (fun x hx ↦ ((hc_bds x hx).1.sub (hc_bds x hx).2.1).continuousWithinAt) ?_
    rw [interior_Icc]; intro x hx; have hxp : 0 < x := hxa_nn.trans_lt hx.1
    have hxm : x < m x := hx_lt_m x (Ioo_subset_Icc_self hx)
    have hdg : HasDerivAt g0 (tauK k * (m x ^ (k - 1) - x ^ (k - 1))) x :=
      ((((hasDerivAt_const x C).sub (hasDerivAt_phiK hxp)).const_mul (tauK k)).sub
        ((((hasDerivAt_phiK (hxp.trans hxm)).comp x
          (((hasDerivAt_const x S).sub (hasDerivAt_id x)).div_const 2)).const_mul 2).const_mul
          (tauK k))).congr_deriv (by dsimp [m]; ring)
    rw [hdg.deriv]; exact tauK_mul_rpow_sub_pos hk1 hxp hxm
  let E : ℝ → ℝ := fun x ↦ T x - tauK k * (phiK k x + phiK k (S - 2 * x))
  have hE_mono : StrictMonoOn E (Icc x_a x_b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x_a x_b)
      (fun x hx ↦ ((hc_bds x hx).1.sub (hc_bds x hx).2.2).continuousWithinAt) ?_
    rw [interior_Icc]; intro x hx; have hxp : 0 < x := hxa_nn.trans_lt hx.1
    have hxz : x < S - 2 * x := by
      have := hx_lt_m x (Ioo_subset_Icc_self hx); dsimp [m] at this; linarith
    have hdE : HasDerivAt E (2 * (tauK k * ((S - 2 * x) ^ (k - 1) - x ^ (k - 1)))) x :=
      ((((hasDerivAt_const x C).sub (hasDerivAt_phiK hxp)).const_mul (tauK k)).sub
        (((hasDerivAt_phiK hxp).add ((hasDerivAt_phiK (hxp.trans hxz)).comp x
          ((hasDerivAt_const x S).sub ((hasDerivAt_id x).const_mul 2)))).const_mul
          (tauK k))).congr_deriv (by ring)
    rw [hdE.deriv]; linarith [tauK_mul_rpow_sub_pos hk1 hxp hxz]
  have hm_cont : Continuous m := (continuous_const.sub continuous_id).div_const 2
  have hB_cont : ContinuousOn B (Icc x_a x_b) := (hm_cont.sub continuous_id).continuousOn
  have hT_cont : ContinuousOn T (Icc x_a x_b) := fun x hx ↦ (hc_bds x hx).1.continuousWithinAt
  have hΨ_d : ∀ x ∈ Icc x_a x_b, ContinuousOn (Ψ x) (Icc 0 (B x)) ∧
      StrictMonoOn (Ψ x) (Icc 0 (B x)) := fun x hx ↦
    strictMonoOn_psi_phiK (m x) hk1 ((hxa_nn.trans hx.1).trans_lt (hx_lt_m x hx))
      (by
        rcases hx_ok x hx with hxp | hkp
        · exact Or.inl (by dsimp [B]; linarith)
        · exact Or.inr ⟨hkp, by dsimp [B]; linarith [hxa_nn.trans hx.1]⟩)
  have hΨB_eq : ∀ x, Ψ x (B x) = tauK k * (phiK k x + phiK k (S - 2 * x)) := fun x ↦ by
    dsimp [Ψ, B, m]; congr 1
    rw [show (S - x) / 2 - ((S - x) / 2 - x) = x by ring,
      show (S - x) / 2 + ((S - x) / 2 - x) = S - 2 * x by ring]
  choose δ hδ using fun x ↦ show ∃ d, x ∈ Icc x_a x_b → d ∈ Icc 0 (B x) ∧ Ψ x d = T x by
    by_cases hx : x ∈ Icc x_a x_b
    · have h1 := (sub_nonneg.mpr h_left).trans
        (hg0_mono.monotoneOn (left_mem_Icc.mpr hlt.le) hx hx.1)
      have h2 := (hE_mono.monotoneOn hx (right_mem_Icc.mpr hlt.le) hx.2).trans
        (sub_nonpos.mpr h_right)
      have hΨ0 : Ψ x 0 = tauK k * (2 * phiK k (m x)) := by dsimp [Ψ]; ring_nf
      have hmem : T x ∈ Icc (Ψ x 0) (Ψ x (B x)) := ⟨by rw [hΨ0]; dsimp [g0] at h1; linarith,
        by rw [hΨB_eq]; dsimp [E] at h2; linarith⟩
      obtain ⟨d, hd, heq⟩ :=
        intermediate_value_Icc (sub_pos.mpr (hx_lt_m x hx)).le (hΨ_d x hx).1 hmem
      exact ⟨d, fun _ ↦ ⟨hd, heq⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  have hΨ_cx : ∀ d : ℝ, 0 ≤ d → ∀ x₀ ∈ Icc x_a x_b, d < B x₀ →
      ContinuousWithinAt (fun x ↦ Ψ x d) (Icc x_a x_b) x₀ := fun d hd x₀ hx₀ hdB ↦ by
    have hsub : 0 < m x₀ - d := by dsimp [B] at hdB; linarith [hxa_nn.trans hx₀.1]
    have hadd : 0 < m x₀ + d := by dsimp [B] at hdB; linarith [hxa_nn.trans hx₀.1]
    exact (continuousAt_const.mul
      ((continuousAt_phiK_comp (hm_cont.sub continuous_const).continuousAt (Or.inl hsub)).add
        (continuousAt_phiK_comp (hm_cont.add continuous_const).continuousAt
          (Or.inl hadd)))).continuousWithinAt
  have hδ_cont : ContinuousOn δ (Icc x_a x_b) := fun x₀ hx₀ ↦
    Metric.continuousWithinAt_iff'.mpr fun ε hε ↦ by
      have hup : ∀ᶠ x in nhdsWithin x₀ (Icc x_a x_b), δ x < δ x₀ + ε := by
        rcases eq_or_lt_of_le (hδ x₀ hx₀).1.2 with heqB | hltB
        · filter_upwards [(hB_cont x₀ hx₀).eventually
            (gt_mem_nhds (show B x₀ < B x₀ + ε by linarith)), self_mem_nhdsWithin] with x hBx hx
          linarith [(hδ x hx).1.2, heqB]
        · let d_hi := min (δ x₀ + ε / 2) ((δ x₀ + B x₀) / 2)
          have hd_gt : δ x₀ < d_hi := lt_min (by linarith) (by linarith)
          have hd_ltB : d_hi < B x₀ := (min_le_right _ _).trans_lt (by linarith)
          have hd_nn : 0 ≤ d_hi := (hδ x₀ hx₀).1.1.trans hd_gt.le
          have hT_lt : T x₀ < Ψ x₀ d_hi := (hδ x₀ hx₀).2 ▸
            (hΨ_d x₀ hx₀).2 (hδ x₀ hx₀).1 ⟨hd_nn, hd_ltB.le⟩ hd_gt
          filter_upwards [(hB_cont x₀ hx₀).eventually (lt_mem_nhds hd_ltB),
            ((hΨ_cx d_hi hd_nn x₀ hx₀ hd_ltB).sub (hT_cont x₀ hx₀)).eventually
              (lt_mem_nhds (sub_pos.mpr hT_lt)), self_mem_nhdsWithin] with x hBx hΨx hx
          have hlt_d : δ x < d_hi := by
            by_contra! hle
            linarith [(hΨ_d x hx).2.monotoneOn ⟨hd_nn, hBx.le⟩ (hδ x hx).1 hle,
              (hδ x hx).2, sub_pos.mp hΨx]
          exact hlt_d.trans_le ((min_le_left _ _).trans (by linarith))
      have hlo : ∀ᶠ x in nhdsWithin x₀ (Icc x_a x_b), δ x₀ - ε < δ x := by
        rcases eq_or_lt_of_le (hδ x₀ hx₀).1.1 with heq0 | hgt0
        · filter_upwards [self_mem_nhdsWithin] with x hx; linarith [(hδ x hx).1.1, heq0]
        · let d_lo := max (δ x₀ / 2) (δ x₀ - ε / 2)
          have hd_pos : 0 < d_lo := lt_of_lt_of_le (half_pos hgt0) (le_max_left _ _)
          have hd_lt : d_lo < δ x₀ := max_lt (by linarith) (by linarith)
          have hd_ltB : d_lo < B x₀ := hd_lt.trans_le (hδ x₀ hx₀).1.2
          have hΨ_lt : Ψ x₀ d_lo < T x₀ := (hδ x₀ hx₀).2 ▸
            (hΨ_d x₀ hx₀).2 ⟨hd_pos.le, hd_ltB.le⟩ (hδ x₀ hx₀).1 hd_lt
          filter_upwards [(hB_cont x₀ hx₀).eventually (lt_mem_nhds hd_ltB),
            ((hT_cont x₀ hx₀).sub (hΨ_cx d_lo hd_pos.le x₀ hx₀ hd_ltB)).eventually
              (lt_mem_nhds (sub_pos.mpr hΨ_lt)), self_mem_nhdsWithin] with x hBx hΨx hx
          have hgt_d : d_lo < δ x := by
            by_contra! hle
            linarith [(hΨ_d x hx).2.monotoneOn (hδ x hx).1 ⟨hd_pos.le, hBx.le⟩ hle,
              (hδ x hx).2, sub_pos.mp hΨx]
          exact (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans hgt_d
      exact (hup.and hlo).mono fun x ⟨hu, hl⟩ ↦ by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  let y : ℝ → ℝ := fun x ↦ m x - δ x; let z : ℝ → ℝ := fun x ↦ m x + δ x
  have hyz_props : ∀ x ∈ Icc x_a x_b, 0 < y x ∧ 0 < z x ∧ x + y x + z x = S ∧
      phiK k x + phiK k (y x) + phiK k (z x) = C := fun x hx ↦ by
    have hd_mem := (hδ x hx).1
    have hphi_eq : phiK k x + phiK k (y x) + phiK k (z x) = C := by
      have heq := mul_left_cancel₀ (tauK_ne_zero k) (hδ x hx).2; dsimp [y, z]; linarith
    have hy_pos : 0 < y x := by
      rcases eq_or_lt_of_le (hxa_nn.trans hx.1) with hx0 | hxp
      · rcases eq_or_lt_of_le hd_mem.2 with hd_eq | hd_lt
        · exfalso
          have hlt_xb : x < x_b := by linarith [hlt, hx.1]
          have hEn := (hE_mono hx (right_mem_Icc.mpr hlt.le) hlt_xb).trans_le
            (sub_nonpos.mpr h_right)
          have heq := (hδ x hx).2; rw [hd_eq, hΨB_eq] at heq; dsimp [E] at hEn; linarith
        · dsimp [y, B] at hd_lt ⊢; linarith
      · dsimp [y, B] at hd_mem ⊢; linarith [hd_mem.2]
    exact ⟨hy_pos, by dsimp [y, z] at hy_pos ⊢; linarith [hd_mem.1],
      by dsimp [y, z, m]; ring, hphi_eq⟩
  have hpin : ∀ x ∈ Icc x_a x_b, ∀ y₀ z₀ : ℝ, x ≤ y₀ → y₀ ≤ z₀ →
      x + y₀ + z₀ = S → phiK k x + phiK k y₀ + phiK k z₀ = C → y x = y₀ ∧ z x = z₀ := by
    intro x hx y₀ z₀ hxy₀ hyz₀ hs₀ hc₀; let d₀ := (z₀ - y₀) / 2
    have hm₀ : m x = (y₀ + z₀) / 2 := by dsimp [m]; linarith
    have hy₀_eq : m x - d₀ = y₀ := by rw [hm₀]; dsimp [d₀]; ring
    have hz₀_eq : m x + d₀ = z₀ := by rw [hm₀]; dsimp [d₀]; ring
    have hd0_nn : 0 ≤ d₀ := by dsimp [d₀]; linarith
    have hd0_leB : d₀ ≤ B x := by dsimp [d₀, B]; rw [hm₀]; linarith
    have hd_eq : d₀ = δ x := (hΨ_d x hx).2.injOn ⟨hd0_nn, hd0_leB⟩ (hδ x hx).1
      (by dsimp [Ψ, T] at *; rw [hy₀_eq, hz₀_eq, (hδ x hx).2]; congr 1; linarith)
    exact ⟨by dsimp [y]; rw [← hd_eq, hy₀_eq], by dsimp [z]; rw [← hd_eq, hz₀_eq]⟩
  have hord : ∀ x ∈ Ioo x_a x_b, 0 < x ∧ x < y x ∧ y x < z x := fun x hx ↦ by
    have hx' := Ioo_subset_Icc_self hx
    have h1 := (sub_nonneg.mpr h_left).trans_lt
      (hg0_mono (left_mem_Icc.mpr hlt.le) hx' hx.1)
    have h2 := (hE_mono hx' (right_mem_Icc.mpr hlt.le) hx.2).trans_le (sub_nonpos.mpr h_right)
    have hΨ0 : Ψ x 0 = tauK k * (2 * phiK k (m x)) := by dsimp [Ψ]; ring_nf
    have hd0 : 0 < δ x := lt_of_le_of_ne (hδ x hx').1.1 fun h ↦ by
      have heq := h ▸ (hδ x hx').2; rw [hΨ0] at heq; dsimp [g0] at h1; linarith
    have hdB : δ x < B x := lt_of_le_of_ne (hδ x hx').1.2 fun h ↦ by
      have heq := h ▸ (hδ x hx').2; rw [hΨB_eq] at heq; dsimp [E] at h2; linarith
    exact ⟨hxa_nn.trans_lt hx.1, by dsimp [y, B] at hdB ⊢; linarith, by dsimp [y, z]; linarith⟩
  exact ⟨y, z, hyz_props, hpin, strict_lt_of_threeVar_curve hk1 hlt hf_diff hf_cont hg_conv
    (fun t ht ↦ by rw [← rpow_mul ht.le, mul_one_div_cancel (sub_ne_zero.mpr hk1), rpow_one])
    (fun _ ht ↦ hasDerivAt_phiK ht) (hm_cont.continuousOn.sub hδ_cont)
    (hm_cont.continuousOn.add hδ_cont) (fun x hx ↦ ⟨(hyz_props x hx).1, (hyz_props x hx).2.1⟩)
    hord (fun x hx ↦ (hyz_props x (Ioo_subset_Icc_self hx)).2.2.1)
    (fun x hx ↦ (hyz_props x (Ioo_subset_Icc_self hx)).2.2.2)⟩

private lemma psi_at_triple {k x₀ y₀ z₀ : ℝ} (hk1 : k ≠ 1) (hx₀_nn : 0 ≤ x₀)
    (hx₀_or_k : 0 < x₀ ∨ 0 < k) (hxy₀ : x₀ ≤ y₀) (hyz₀ : y₀ ≤ z₀) (hxz₀ : x₀ < z₀) :
    let S := x₀ + y₀ + z₀; let C := phiK k x₀ + phiK k y₀ + phiK k z₀
    0 < (S - x₀) / 2 - x₀ ∧
      tauK k * (2 * phiK k ((S - x₀) / 2)) ≤ tauK k * (C - phiK k x₀) ∧
      (y₀ < z₀ → tauK k * (2 * phiK k ((S - x₀) / 2)) < tauK k * (C - phiK k x₀)) ∧
      tauK k * (C - phiK k x₀) ≤ tauK k * (phiK k x₀ + phiK k (S - 2 * x₀)) ∧
      (x₀ < y₀ → tauK k * (C - phiK k x₀) < tauK k * (phiK k x₀ + phiK k (S - 2 * x₀))) := by
  intro S C; let d₀ := (z₀ - y₀) / 2
  have hm₀ : (S - x₀) / 2 = (y₀ + z₀) / 2 := by dsimp [S]; ring
  have hd₀_mem : d₀ ∈ Icc 0 ((S - x₀) / 2 - x₀) := ⟨by dsimp [d₀]; linarith,
    by dsimp [d₀]; rw [hm₀]; linarith⟩
  have hB₀_pos : 0 < (S - x₀) / 2 - x₀ := by rw [hm₀]; linarith
  have hmono₀ := (strictMonoOn_psi_phiK (B := (S - x₀) / 2 - x₀) ((S - x₀) / 2) hk1
    (by rw [hm₀]; linarith)
    (hx₀_or_k.imp (fun _ ↦ by linarith) (fun hkp ↦ ⟨hkp, by linarith⟩))).2
  have hmid₀ : phiK k ((S - x₀) / 2 - d₀) + phiK k ((S - x₀) / 2 + d₀) = C - phiK k x₀ := by
    rw [show (S - x₀) / 2 - d₀ = y₀ by rw [hm₀]; dsimp [d₀]; ring,
      show (S - x₀) / 2 + d₀ = z₀ by rw [hm₀]; dsimp [d₀]; ring]; dsimp [C]; ring
  have heq1 : (S - x₀) / 2 - ((S - x₀) / 2 - x₀) = x₀ := by ring
  have heq2 : (S - x₀) / 2 + ((S - x₀) / 2 - x₀) = S - 2 * x₀ := by ring
  refine ⟨hB₀_pos,
    by have h := hmono₀.monotoneOn ⟨le_rfl, hB₀_pos.le⟩ hd₀_mem hd₀_mem.1
       simpa [hmid₀, two_mul] using h,
    fun hyz ↦ by
      have h := hmono₀ ⟨le_rfl, hB₀_pos.le⟩ hd₀_mem (by dsimp [d₀]; linarith)
      simpa [hmid₀, two_mul] using h,
    by have h := hmono₀.monotoneOn hd₀_mem ⟨hB₀_pos.le, le_rfl⟩ hd₀_mem.2
       simpa only [hmid₀, heq1, heq2] using h,
    fun hxy ↦ by
      have h := hmono₀ hd₀_mem ⟨hB₀_pos.le, le_rfl⟩ (by dsimp [d₀]; rw [hm₀]; linarith)
      simpa only [hmid₀, heq1, heq2] using h⟩

private lemma exists_perturb_up {k x₀ y₀ z₀ : ℝ} (hk1 : k ≠ 1)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf_x₀ : ContinuousWithinAt f (Ici 0) x₀)
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    (hx₀_nn : 0 ≤ x₀) (hx₀_or_k : 0 < x₀ ∨ 0 < k) (hxy₀ : x₀ < y₀) (hyz₀ : y₀ ≤ z₀) :
    ∃ x' y' z' : ℝ, 0 < x' ∧ 0 < y' ∧ 0 < z' ∧ x' + y' + z' = x₀ + y₀ + z₀ ∧
      phiK k x' + phiK k y' + phiK k z' = phiK k x₀ + phiK k y₀ + phiK k z₀ ∧
      f x₀ + f y₀ + f z₀ < f x' + f y' + f z' := by
  let S := x₀ + y₀ + z₀; let C := phiK k x₀ + phiK k y₀ + phiK k z₀
  obtain ⟨hB₀_pos, hlow₀_le, _, _, hhigh₀_fn⟩ :=
    psi_at_triple hk1 hx₀_nn hx₀_or_k hxy₀.le hyz₀ (hxy₀.trans_le hyz₀)
  obtain ⟨c1_0, _, c3_0⟩ :=
    continuousAt_psi_bounds (S := S) (C := C) hx₀_nn hx₀_or_k (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((c3_0.sub c1_0).eventually (lt_mem_nhds (sub_pos.mpr (hhigh₀_fn hxy₀))))
  let δ := min (ε / 2) (((S - x₀) / 2 - x₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hB₀_pos)
  have hf_cont : ContinuousOn f (Icc x₀ (x₀ + δ)) := fun t ht ↦ by
    rcases eq_or_lt_of_le (hx₀_nn.trans ht.1) with _ | htp
    · have ht0 : t = x₀ := by linarith [ht.1]
      subst ht0; exact hf_x₀.mono fun u hu ↦ hx₀_nn.trans hu.1
    · exact (hf_diff.differentiableAt (Ioi_mem_nhds htp)).continuousAt.continuousWithinAt
  have hxb : x₀ + δ ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) (((S - x₀) / 2 - x₀) / 2); exact ⟨by linarith, by linarith⟩
  obtain ⟨y, z, hp, hpin, hlt_Phi⟩ := perturb_phiK_curve hk1 (show x₀ < x₀ + δ by linarith)
    hf_diff hf_cont hg_conv hx₀_nn hx₀_or_k
    (by dsimp [δ]; linarith [min_le_right (ε / 2) (((S - x₀) / 2 - x₀) / 2)])
    hlow₀_le (sub_pos.mp (hball hxb)).le
  have hyz₀_eq := hpin x₀ (left_mem_Icc.mpr (by linarith)) y₀ z₀ hxy₀.le hyz₀ rfl rfl
  have hr := hp (x₀ + δ) (right_mem_Icc.mpr (by linarith))
  exact ⟨x₀ + δ, y (x₀ + δ), z (x₀ + δ), by linarith, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2,
    by rwa [hyz₀_eq.1, hyz₀_eq.2] at hlt_Phi⟩

private lemma exists_perturb_down {k x₀ y₀ z₀ : ℝ} (hk1 : k ≠ 1)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    (hx₀ : 0 < x₀) (hxy₀ : x₀ ≤ y₀) (hyz₀ : y₀ < z₀) :
    ∃ x' y' z' : ℝ, 0 < x' ∧ 0 < y' ∧ 0 < z' ∧ x' + y' + z' = x₀ + y₀ + z₀ ∧
      phiK k x' + phiK k y' + phiK k z' = phiK k x₀ + phiK k y₀ + phiK k z₀ ∧
      f x' + f y' + f z' < f x₀ + f y₀ + f z₀ := by
  let S := x₀ + y₀ + z₀; let C := phiK k x₀ + phiK k y₀ + phiK k z₀
  obtain ⟨hB₀_pos, _, hlow₀_fn, hhigh₀_le, _⟩ :=
    psi_at_triple hk1 hx₀.le (Or.inl hx₀) hxy₀ hyz₀.le (hxy₀.trans_lt hyz₀)
  obtain ⟨c1_0, c2_0, _⟩ :=
    continuousAt_psi_bounds (S := S) (C := C) hx₀.le (Or.inl hx₀) (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((c1_0.sub c2_0).eventually (lt_mem_nhds (sub_pos.mpr (hlow₀_fn hyz₀))))
  let δ := min (ε / 2) (x₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hx₀)
  have hxa_pos : 0 < x₀ - δ := by dsimp [δ]; linarith [min_le_right (ε / 2) (x₀ / 2)]
  have hxa_b : x₀ - δ ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) (x₀ / 2); exact ⟨by linarith, by linarith⟩
  obtain ⟨y, z, hp, hpin, hlt_Phi⟩ := perturb_phiK_curve hk1 (show x₀ - δ < x₀ by linarith)
    hf_diff (hf_diff.continuousOn.mono fun x hx ↦ hxa_pos.trans_le hx.1) hg_conv
    hxa_pos.le (Or.inl hxa_pos) (by linarith) (sub_pos.mp (hball hxa_b)).le hhigh₀_le
  have hyz₀_eq := hpin x₀ (right_mem_Icc.mpr (by linarith)) y₀ z₀ hxy₀ hyz₀.le rfl rfl
  have hl := hp (x₀ - δ) (left_mem_Icc.mpr (by linarith))
  exact ⟨x₀ - δ, y (x₀ - δ), z (x₀ - δ), hxa_pos, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2,
    by rwa [hyz₀_eq.1, hyz₀_eq.2] at hlt_Phi⟩

private lemma exists_Ioc_of_eventually_Ioi {x₀ : ℝ} {P : ℝ → Prop}
    (hev : ∀ᶠ x in nhdsWithin x₀ (Ioi x₀), P x) : ∃ δ > 0, ∀ x ∈ Ioc x₀ (x₀ + δ), P x := by
  obtain ⟨U, hU_open, hx₀U, hU_sub⟩ := mem_nhdsWithin.mp hev
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  refine ⟨ε / 2, half_pos hε, fun x hx ↦ hU_sub ⟨hball ?_, hx.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma continuous_sum_fin {d : ℕ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hg : ∀ i, Continuous (g i)) : Continuous fun x : Fin d → ℝ ↦ ∑ i, g i x := by
  classical
  refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]; exact continuous_add.comp ((hg i).prodMk ih)

private lemma continuousOn_sum_fin {d : ℕ} {S : Set (Fin d → ℝ)} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hg : ∀ i, ContinuousOn (g i) S) : ContinuousOn (fun x : Fin d → ℝ ↦ ∑ i, g i x) S := by
  classical
  refine Finset.univ.induction_on (by simpa using continuousOn_const) fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]; exact continuous_add.comp_continuousOn ((hg i).prodMk ih)

private lemma continuous_prod_fin {d : ℕ} : Continuous fun x : Fin d → ℝ ↦ ∏ i, x i := by
  classical
  refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi ih ↦ ?_
  simp_rw [Finset.prod_insert hi]; exact continuous_mul.comp ((continuous_apply i).prodMk ih)

private lemma isCompact_box_eq {d : ℕ} {lo hi S C : ℝ} {G : (Fin d → ℝ) → ℝ} (hG : Continuous G) :
    IsCompact {x : Fin d → ℝ | (∀ i, lo ≤ x i ∧ x i ≤ hi) ∧ Monotone x ∧
      (∑ i, x i = S) ∧ G x = C} := by
  have hmono_cl : IsClosed {x : Fin d → ℝ | Monotone x} := by
    rw [show {x : Fin d → ℝ | Monotone x} =
        ⋂ (i : Fin d) (j : Fin d) (_ : i ≤ j), {x | x i ≤ x j} by ext x; simp [Monotone]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  rw [show {x : Fin d → ℝ | (∀ i, lo ≤ x i ∧ x i ≤ hi) ∧ Monotone x ∧
      (∑ i, x i = S) ∧ G x = C} = (Set.pi univ fun _ : Fin d ↦ Icc lo hi) ∩
        ({x | Monotone x} ∩ ({x | ∑ i, x i = S} ∩ {x | G x = C})) by
    ext x; simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left,
      Set.mem_ofPred_eq]]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (hmono_cl.inter ((isClosed_eq (continuous_sum_fin fun i ↦ continuous_apply i)
      continuous_const).inter (isClosed_eq hG continuous_const)))

private lemma sorted_mem_rpow_pos {d : ℕ} {k : ℝ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let x₀ := a ∘ Tuple.sort a
    (∀ i, 0 < x₀ i) ∧ Monotone x₀ ∧ (∑ i, x₀ i = ∑ i, a i) ∧ (∑ i, x₀ i ^ k = ∑ i, a i ^ k) :=
  ⟨fun _ ↦ ha _, Tuple.monotone_sort a, Equiv.sum_comp (Tuple.sort a) a,
    Equiv.sum_comp (Tuple.sort a) fun i ↦ a i ^ k⟩

private lemma max_min_phiK_pos_pattern {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk1 : k ≠ 1) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1))))) {S C : ℝ} :
    let M : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = S) ∧ ∑ i, phiK k (x i) = C}
    (∀ x ∈ M, (∀ y ∈ M, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
      ∀ i : Fin d, i.val + 1 < d → x i = x ⟨0, by omega⟩) ∧
    (∀ x ∈ M, (∀ y ∈ M, ∑ i, f (x i) ≤ ∑ i, f (y i)) →
      ∀ i : Fin d, 0 < i.val → x i = x ⟨d - 1, by omega⟩) := by
  intro M; let i₀ : Fin d := ⟨0, by omega⟩; let i_last : Fin d := ⟨d - 1, by omega⟩
  refine ⟨fun x hx hmax i hi ↦ ?_, fun x hx hmin i hi ↦ ?_⟩
  · rcases eq_or_lt_of_le (show i₀ ≤ i from Fin.le_def.mpr (Nat.zero_le _)) with rfl | h0i; · rfl
    by_contra hne; have hil : i < i_last := Fin.lt_def.mpr (by dsimp [i_last]; omega)
    have hf_at := (hf_diff.differentiableAt (Ioi_mem_nhds (hx.1 i₀))).continuousAt
    obtain ⟨x', y', z', hx', hy', hz', hs', hp', hf'⟩ :=
      exists_perturb_up hk1 hf_diff hf_at.continuousWithinAt hg_conv (hx.1 i₀).le
        (Or.inl (hx.1 i₀)) (lt_of_le_of_ne (hx.2.1 h0i.le) (Ne.symm hne)) (hx.2.1 hil.le)
    obtain ⟨hy, hfy⟩ := replaceThreeSort_spec hx.1 h0i hil hx' hy' hz' hs' hp' f
    linarith [hmax _ ⟨hy.1, hy.2.1, hy.2.2.1.trans hx.2.2.1, hy.2.2.2.trans hx.2.2.2⟩]
  · have h0i : i₀ < i := Fin.lt_def.mpr hi
    rcases eq_or_lt_of_le (show i ≤ i_last from Fin.le_def.mpr (by dsimp [i_last]; omega))
      with rfl | hil; · rfl
    by_contra hne
    obtain ⟨x', y', z', hx', hy', hz', hs', hp', hf'⟩ :=
      exists_perturb_down hk1 hf_diff hg_conv (hx.1 i₀) (hx.2.1 h0i.le)
        (lt_of_le_of_ne (hx.2.1 hil.le) hne)
    obtain ⟨hy, hfy⟩ := replaceThreeSort_spec hx.1 h0i hil hx' hy' hz' hs' hp' f
    linarith [hmin _ ⟨hy.1, hy.2.1, hy.2.2.1.trans hx.2.2.1, hy.2.2.2.trans hx.2.2.2⟩]

private lemma rpow_set_eq_phiK_set {d : ℕ} {k : ℝ} (hk0 : k ≠ 0) (a : Fin d → ℝ) :
    {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ ∑ i, x i ^ k = ∑ i, a i ^ k} =
    {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ ∑ i, phiK k (x i) = ∑ i, phiK k (a i)} := by
  ext x; simp only [Set.mem_ofPred_eq, phiK, hk0, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (mul_left_inj' (inv_ne_zero hk0)).symm

private lemma prod_set_eq_phiK_zero_set {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ ∏ i, x i = ∏ i, a i} =
    {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ ∑ i, phiK 0 (x i) = ∑ i, phiK 0 (a i)} := by
  ext x; simp only [Set.mem_ofPred_eq, phiK, ↓reduceIte]
  refine and_congr_right fun hxp ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← log_prod (fun i _ ↦ (hxp i).ne'), ← log_prod (fun i _ ↦ (ha i).ne')]
  exact (log_injOn_pos.eq_iff (Finset.prod_pos fun i _ ↦ hxp i)
    (Finset.prod_pos fun i _ ↦ ha i)).symm

private lemma isCompact_neg_rpow_set {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : k < 0)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    IsCompact {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ ∑ i, x i ^ k = ∑ i, a i ^ k} := by
  let A := ∑ i, a i; let Q := ∑ i, a i ^ k
  have hQ_pos : 0 < Q := Finset.sum_pos (fun i _ ↦ rpow_pos_of_pos (ha i) k)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let lo := Q ^ (1 / k); have hlo_pos : 0 < lo := rpow_pos_of_pos hQ_pos (1 / k)
  have hG_cont : Continuous (fun x : Fin d → ℝ ↦ ∑ i, (max lo (x i)) ^ k) :=
    continuous_sum_fin fun i ↦ (continuous_const.max (continuous_apply i)).rpow_const
      fun _ ↦ Or.inl (lt_of_lt_of_le hlo_pos (le_max_left _ _)).ne'
  convert isCompact_box_eq (lo := lo) (hi := A) (S := A) (C := Q) hG_cont using 1
  ext x; refine ⟨fun ⟨hxp, hmo, hs, hq⟩ ↦ ?_, fun ⟨hb, hmo, hs, hq⟩ ↦ ?_⟩
  · have hbound : ∀ i, lo ≤ x i ∧ x i ≤ A := fun i ↦ by
      refine ⟨?_, (Finset.single_le_sum (fun j _ ↦ (hxp j).le) (Finset.mem_univ i)).trans_eq hs⟩
      have hik := (Finset.single_le_sum (fun j _ ↦ (rpow_pos_of_pos (hxp j) k).le)
        (Finset.mem_univ i)).trans_eq hq
      by_contra! hlt; have hgt := rpow_lt_rpow_of_neg_exp (hxp i) hlt hk
      rw [show lo ^ k = Q by
        dsimp [lo]; rw [← rpow_mul hQ_pos.le, one_div_mul_cancel hk.ne, rpow_one]] at hgt
      linarith
    exact ⟨hbound, hmo, hs, by simp_rw [fun i ↦ max_eq_right (hbound i).1]; exact hq⟩
  · exact ⟨fun i ↦ hlo_pos.trans_le (hb i).1, hmo, hs,
      by simp_rw [fun i ↦ max_eq_right (hb i).1] at hq; exact hq⟩

private lemma isCompact_zero_prod_set {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    IsCompact {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ ∏ i, x i = ∏ i, a i} := by
  let A := ∑ i, a i; let P := ∏ i, a i
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦ ha i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let lo := P / A ^ (d - 1)
  have hlo_pos : 0 < lo := div_pos (Finset.prod_pos fun i _ ↦ ha i) (pow_pos hA_pos _)
  convert isCompact_box_eq (lo := lo) (hi := A) (S := A) (C := P) continuous_prod_fin using 1
  ext x; refine ⟨fun ⟨hxp, hmo, hs, hp⟩ ↦ ⟨fun i ↦ ?_, hmo, hs, hp⟩,
    fun ⟨hb, hmo, hs, hp⟩ ↦ ⟨fun i ↦ hlo_pos.trans_le (hb i).1, hmo, hs, hp⟩⟩
  have hiA : ∀ j, x j ≤ A := fun j ↦
    (Finset.single_le_sum (fun r _ ↦ (hxp r).le) (Finset.mem_univ j)).trans_eq hs
  refine ⟨(div_le_iff₀ (pow_pos hA_pos _)).mpr ?_, hiA i⟩
  change ∏ j, a j ≤ _; rw [← hp, ← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun r _ ↦ (hxp r).le)
    fun r _ ↦ hiA r) (hxp i).le).trans_eq (by simp)

private lemma continuousOn_sum_f_pos {d : ℕ} {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioi 0))
    {S : Set (Fin d → ℝ)} (hS : ∀ x ∈ S, ∀ i, 0 < x i) :
    ContinuousOn (fun x : Fin d → ℝ ↦ ∑ i, f (x i)) S :=
  continuousOn_sum_fin fun i ↦ hf.continuousOn.comp (continuous_apply i).continuousOn
    fun x hx ↦ hS x hx i

/-- **Cîrtoaje's equal variables theorem for negative power exponent (maximum)**: `∑ i, f (x i)`
attains its global maximum on the ordered positive feasible set (`k < 0`), and every global
maximizer satisfies `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}`. -/
theorem equalVariables_neg_max {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : k < 0) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_star ∈ S, ∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x_star i)) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        ∀ i : Fin d, i.val + 1 < d → x i = x ⟨0, by omega⟩ := by
  intro S
  obtain ⟨x_star, hx_mem, hx_max⟩ := (isCompact_neg_rpow_set hd hk ha).exists_isMaxOn
    ⟨_, sorted_mem_rpow_pos ha⟩ (continuousOn_sum_f_pos hf_diff fun _ hx ↦ hx.1)
  refine ⟨⟨x_star, hx_mem, fun y hy ↦ hx_max hy⟩, ?_⟩
  rw [show S = _ from rpow_set_eq_phiK_set hk.ne a]
  exact (max_min_phiK_pos_pattern hd (by linarith) hf_diff hg_conv).1

/-- **Cîrtoaje's equal variables theorem for negative power exponent (minimum)**: `∑ i, f (x i)`
attains its global minimum on the ordered positive feasible set (`k < 0`), and every global
minimizer satisfies `x₀ ≤ x₁ = ⋯ = x_{d-1}`. -/
theorem equalVariables_neg_min {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : k < 0) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_star ∈ S, ∀ y ∈ S, ∑ i, f (x_star i) ≤ ∑ i, f (y i)) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (x i) ≤ ∑ i, f (y i)) →
        ∀ i : Fin d, 0 < i.val → x i = x ⟨d - 1, by omega⟩ := by
  intro S
  obtain ⟨x_star, hx_mem, hx_min⟩ := (isCompact_neg_rpow_set hd hk ha).exists_isMinOn
    ⟨_, sorted_mem_rpow_pos ha⟩ (continuousOn_sum_f_pos hf_diff fun _ hx ↦ hx.1)
  refine ⟨⟨x_star, hx_mem, fun y hy ↦ hx_min hy⟩, ?_⟩
  rw [show S = _ from rpow_set_eq_phiK_set hk.ne a]
  exact (max_min_phiK_pos_pattern hd (by linarith) hf_diff hg_conv).2

/-- **Cîrtoaje's equal variables theorem for fixed sum and product (maximum)**: `∑ i, f (x i)`
attains its global maximum on the ordered positive feasible set with prescribed sum and product,
and every global maximizer satisfies `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}`. -/
theorem equalVariables_zero_max {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f u⁻¹))
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let S₀ : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∏ i, x i = ∏ i, a i)}
    (∃ x_star ∈ S₀, ∀ y ∈ S₀, ∑ i, f (y i) ≤ ∑ i, f (x_star i)) ∧
      ∀ x ∈ S₀, (∀ y ∈ S₀, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        ∀ i : Fin d, i.val + 1 < d → x i = x ⟨0, by omega⟩ := by
  intro S₀
  obtain ⟨x_star, hx_mem, hx_max⟩ := (isCompact_zero_prod_set hd ha).exists_isMaxOn
    ⟨a ∘ Tuple.sort a, fun _ ↦ ha _, Tuple.monotone_sort a, Equiv.sum_comp (Tuple.sort a) a,
      Equiv.prod_comp (Tuple.sort a) a⟩ (continuousOn_sum_f_pos hf_diff fun _ hx ↦ hx.1)
  refine ⟨⟨x_star, hx_mem, fun y hy ↦ hx_max hy⟩, ?_⟩
  rw [show S₀ = _ from prod_set_eq_phiK_zero_set ha]
  exact (max_min_phiK_pos_pattern (k := 0) hd (by norm_num) hf_diff
    (by simpa [rpow_neg_one] using hg_conv)).1

/-- **Cîrtoaje's equal variables theorem for fixed sum and product (minimum)**: `∑ i, f (x i)`
attains its global minimum on the ordered positive feasible set with prescribed sum and product,
and every global minimizer satisfies `x₀ ≤ x₁ = ⋯ = x_{d-1}`. -/
theorem equalVariables_zero_min {d : ℕ} (hd : 3 ≤ d) {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f u⁻¹))
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let S₀ : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∏ i, x i = ∏ i, a i)}
    (∃ x_star ∈ S₀, ∀ y ∈ S₀, ∑ i, f (x_star i) ≤ ∑ i, f (y i)) ∧
      ∀ x ∈ S₀, (∀ y ∈ S₀, ∑ i, f (x i) ≤ ∑ i, f (y i)) →
        ∀ i : Fin d, 0 < i.val → x i = x ⟨d - 1, by omega⟩ := by
  intro S₀
  obtain ⟨x_star, hx_mem, hx_min⟩ := (isCompact_zero_prod_set hd ha).exists_isMinOn
    ⟨a ∘ Tuple.sort a, fun _ ↦ ha _, Tuple.monotone_sort a, Equiv.sum_comp (Tuple.sort a) a,
      Equiv.prod_comp (Tuple.sort a) a⟩ (continuousOn_sum_f_pos hf_diff fun _ hx ↦ hx.1)
  refine ⟨⟨x_star, hx_mem, fun y hy ↦ hx_min hy⟩, ?_⟩
  rw [show S₀ = _ from prod_set_eq_phiK_zero_set ha]
  exact (max_min_phiK_pos_pattern (k := 0) hd (by norm_num) hf_diff
    (by simpa [rpow_neg_one] using hg_conv)).2

private lemma isCompact_nonneg_rpow_set {d : ℕ} {k : ℝ} (hk : 0 < k) (a : Fin d → ℝ) :
    IsCompact {x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ Monotone x ∧
      (∑ i, x i = ∑ i, a i) ∧ ∑ i, x i ^ k = ∑ i, a i ^ k} := by
  let A := ∑ i, a i
  have hG_cont : Continuous (fun x : Fin d → ℝ ↦ ∑ i, x i ^ k) :=
    continuous_sum_fin fun i ↦ (continuous_apply i).rpow_const fun _ ↦ Or.inr hk.le
  convert isCompact_box_eq (lo := 0) (hi := A) (S := A) (C := ∑ i, a i ^ k) hG_cont using 1
  ext x; refine ⟨fun ⟨hxnn, hmo, hs, hq⟩ ↦ ⟨fun i ↦ ⟨hxnn i,
    (Finset.single_le_sum (fun j _ ↦ hxnn j) (Finset.mem_univ i)).trans_eq hs⟩, hmo, hs, hq⟩,
    fun ⟨hb, hmo, hs, hq⟩ ↦ ⟨fun i ↦ (hb i).1, hmo, hs, hq⟩⟩

private lemma continuousOn_Ici_of_diff_Ioi {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0) : ContinuousOn f (Ici 0) := fun t ht ↦ by
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htp
  · exact hf0
  · exact (hf_diff.differentiableAt (Ioi_mem_nhds htp)).continuousAt.continuousWithinAt

/-- **Cîrtoaje's equal variables theorem for positive power exponent and right-continuous boundary
(maximum)**: `∑ i, f (x i)` attains its global maximum on the ordered nonnegative feasible set
(`0 < k`, `k ≠ 1`), and every global maximizer satisfies `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}` (with
`0 < x₀` whenever `a` has at least two positive entries). -/
theorem equalVariables_pos_max_of_continuousWithinAt {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : 0 < k)
    (hk1 : k ≠ 1) {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_star ∈ S, ∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x_star i)) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        (∀ i : Fin d, i.val + 1 < d → x i = x ⟨0, by omega⟩) ∧
          ((∃ i j : Fin d, i ≠ j ∧ 0 < a i ∧ 0 < a j) → 0 < x ⟨0, by omega⟩) := by
  intro S; have hf_Ici := continuousOn_Ici_of_diff_Ioi hf_diff hf0
  obtain ⟨x_star, hx_mem, hx_max⟩ := (isCompact_nonneg_rpow_set hk a).exists_isMaxOn
    ⟨a ∘ Tuple.sort a, fun _ ↦ ha _, Tuple.monotone_sort a, Equiv.sum_comp (Tuple.sort a) a,
      Equiv.sum_comp (Tuple.sort a) fun i ↦ a i ^ k⟩
    (continuousOn_sum_fin fun i ↦ hf_Ici.comp (continuous_apply i).continuousOn fun x hx ↦ hx.1 i)
  refine ⟨⟨x_star, hx_mem, fun y hy ↦ hx_max hy⟩, fun x hx hmax ↦ ?_⟩
  let i₀ : Fin d := ⟨0, by omega⟩; let i_last : Fin d := ⟨d - 1, by omega⟩
  have hpat : ∀ i : Fin d, i.val + 1 < d → x i = x i₀ := fun i hi ↦ by
    rcases eq_or_lt_of_le (show i₀ ≤ i from Fin.le_def.mpr (Nat.zero_le _)) with rfl | h0i; · rfl
    by_contra hne_i; have hil : i < i_last := Fin.lt_def.mpr (by dsimp [i_last]; omega)
    obtain ⟨x', y', z', hx', hy', hz', hs', hp', hf'⟩ :=
      exists_perturb_up hk1 hf_diff (hf_Ici (x i₀) (hx.1 i₀)) hg_conv (hx.1 i₀) (Or.inr hk)
        (lt_of_le_of_ne (hx.2.1 h0i.le) (Ne.symm hne_i)) (hx.2.1 hil.le)
    simp only [phiK, hk.ne', ↓reduceIte, div_eq_mul_inv, ← add_mul] at hp'
    obtain ⟨hy, hfy⟩ := replaceThreeSort_spec (G := fun t ↦ t ^ k) hx.1 h0i hil
      hx'.le hy'.le hz'.le hs' (mul_right_cancel₀ (inv_ne_zero hk.ne') hp') f
    linarith [hmax _ ⟨hy.1, hy.2.1, hy.2.2.1.trans hx.2.2.1, hy.2.2.2.trans hx.2.2.2⟩]
  refine ⟨hpat, fun ⟨r₁, r₂, hr12, hr1, hr2⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le (hx.1 i₀) with hx0_zero | hx0_pos
  · exfalso
    have hzero_lt : ∀ i : Fin d, i ≠ i_last → x i = 0 := fun i hi ↦ by
      have : i.val ≠ d - 1 := fun h ↦ hi (Fin.ext h); rw [hpat i (by omega), ← hx0_zero]
    have hA_eq : ∑ i, a i = x i_last := by
      rw [← hx.2.2.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_last),
        Finset.sum_eq_zero fun i hi ↦ hzero_lt i (Finset.ne_of_mem_erase hi), add_zero]
    have hAk_eq : ∑ i, a i ^ k = x i_last ^ k := by
      rw [← hx.2.2.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_last), Finset.sum_eq_zero
        fun i hi ↦ by rw [hzero_lt i (Finset.ne_of_mem_erase hi), zero_rpow hk.ne'], add_zero]
    have hA_gt : a r₁ + a r₂ ≤ x i_last := by
      classical rw [← hA_eq, ← Finset.sum_pair hr12]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ ha i
    have hxl : 0 < x i_last := by linarith
    have hs : ∀ p : ℝ, 0 < p → p < 1 → tauK k * (p ^ k - p) < 0 := fun p hpp hplt ↦ by
      have := mul_pos hpp (tauK_mul_rpow_sub_pos hk1 hpp hplt)
      rw [one_rpow, show p * (tauK k * (1 - p ^ (k - 1))) = -tauK k * (p ^ (1 + (k - 1)) - p) by
        rw [rpow_add hpp, rpow_one]; ring, add_sub_cancel] at this; linarith
    have hp_le : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → tauK k * (p ^ k - p) ≤ 0 := fun p hp0 hp1 ↦ by
      rcases eq_or_lt_of_le hp0 with rfl | hpp; · simp [zero_rpow hk.ne']
      rcases eq_or_lt_of_le hp1 with rfl | hlt; · simp
      exact (hs p hpp hlt).le
    have hsum_zero : ∑ i, tauK k * ((a i / x i_last) ^ k - a i / x i_last) = 0 := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, div_rpow (ha _) hxl.le, div_eq_mul_inv,
        ← Finset.sum_mul, hA_eq, hAk_eq, mul_inv_cancel₀ hxl.ne',
        mul_inv_cancel₀ (rpow_pos_of_pos hxl k).ne', sub_self, mul_zero]
    have hsum_neg : ∑ i, tauK k * ((a i / x i_last) ^ k - a i / x i_last) < 0 :=
      (Finset.sum_lt_sum (fun i _ ↦ hp_le _ (div_nonneg (ha i) hxl.le) ((div_le_one hxl).mpr
          ((Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)).trans_eq hA_eq)))
        ⟨r₁, Finset.mem_univ _, hs _ (div_pos hr1 hxl) ((div_lt_one hxl).mpr (by linarith))⟩
        ).trans_eq Finset.sum_const_zero
    linarith
  · exact hx0_pos

/-- **Cîrtoaje's equal variables theorem for positive power exponent and right-continuous boundary
(minimum)**: `∑ i, f (x i)` attains its global minimum on the ordered nonnegative feasible set
(`0 < k`, `k ≠ 1`), and every global minimizer has a zero prefix followed by at most one
intermediate coordinate and equal upper coordinates. -/
theorem equalVariables_pos_min_of_continuousWithinAt {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : 0 < k)
    (hk1 : k ≠ 1) {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_star ∈ S, ∀ y ∈ S, ∑ i, f (x_star i) ≤ ∑ i, f (y i)) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (x i) ≤ ∑ i, f (y i)) →
        ∃ j : Fin d, (∀ i : Fin d, i < j → x i = 0) ∧
          ∀ i : Fin d, j < i → x i = x ⟨d - 1, by omega⟩ := by
  intro S; have hf_Ici := continuousOn_Ici_of_diff_Ioi hf_diff hf0
  obtain ⟨x_star, hx_mem, hx_min⟩ := (isCompact_nonneg_rpow_set hk a).exists_isMinOn
    ⟨a ∘ Tuple.sort a, fun _ ↦ ha _, Tuple.monotone_sort a, Equiv.sum_comp (Tuple.sort a) a,
      Equiv.sum_comp (Tuple.sort a) fun i ↦ a i ^ k⟩
    (continuousOn_sum_fin fun i ↦ hf_Ici.comp (continuous_apply i).continuousOn fun x hx ↦ hx.1 i)
  refine ⟨⟨x_star, hx_mem, fun y hy ↦ hx_min hy⟩, fun x hx hmin ↦ ?_⟩
  classical
  let i_last : Fin d := ⟨d - 1, by omega⟩
  by_cases hpos : ∃ r : Fin d, 0 < x r
  · let P : Finset (Fin d) := Finset.univ.filter fun r ↦ 0 < x r
    have hP_ne : P.Nonempty := by
      rcases hpos with ⟨r, hr⟩; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let j := P.min' hP_ne
    have hj_pos : 0 < x j := (Finset.mem_filter.mp (Finset.min'_mem P hP_ne)).2
    refine ⟨j, fun i hij ↦ by_contra fun hne0 ↦ not_le_of_gt hij (Finset.min'_le P i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hx.1 i) (Ne.symm hne0)⟩)),
      fun i hij ↦ ?_⟩
    rcases eq_or_lt_of_le (show i ≤ i_last from Fin.le_def.mpr (by dsimp [i_last]; omega))
      with rfl | hil; · rfl
    by_contra hne_l
    obtain ⟨x', y', z', hx', hy', hz', hs', hp', hf'⟩ :=
      exists_perturb_down hk1 hf_diff hg_conv hj_pos (hx.2.1 hij.le)
        (lt_of_le_of_ne (hx.2.1 hil.le) hne_l)
    simp only [phiK, hk.ne', ↓reduceIte, div_eq_mul_inv, ← add_mul] at hp'
    obtain ⟨hy, hfy⟩ := replaceThreeSort_spec (G := fun t ↦ t ^ k) hx.1 hij hil
      hx'.le hy'.le hz'.le hs' (mul_right_cancel₀ (inv_ne_zero hk.ne') hp') f
    linarith [hmin _ ⟨hy.1, hy.2.1, hy.2.2.1.trans hx.2.2.1, hy.2.2.2.trans hx.2.2.2⟩]
  · push Not at hpos
    exact ⟨i_last, fun i _ ↦ le_antisymm (hpos i) (hx.1 i),
      fun i hi ↦ absurd hi (not_lt.mpr (Fin.le_def.mpr (by dsimp [i_last]; omega)))⟩

/-- **Cîrtoaje's equal variables theorem for positive power exponent with `-∞` barrier at `0⁺`
(maximum)**: for `Tendsto f (nhdsWithin 0 (Ioi 0)) atBot`, `∑ i, f (x i)` attains its global
maximum on the ordered positive feasible set (`0 < k`, `k ≠ 1`), and every global maximizer
satisfies `x₀ = ⋯ = x_{d-2} ≤ x_{d-1}`. -/
theorem equalVariables_pos_max_of_tendsto_atBot {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : 0 < k)
    (hk1 : k ≠ 1) {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hlim : Tendsto f (nhdsWithin 0 (Ioi 0)) atBot)
    (hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1)))))
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    let S : Set (Fin d → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∑ i, x i ^ k = ∑ i, a i ^ k)}
    (∃ x_star ∈ S, ∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x_star i)) ∧
      ∀ x ∈ S, (∀ y ∈ S, ∑ i, f (y i) ≤ ∑ i, f (x i)) →
        ∀ i : Fin d, i.val + 1 < d → x i = x ⟨0, by omega⟩ := by
  intro S; let A := ∑ i, a i
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦ ha i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_Ioc_of_eventually_Ioi (tendsto_atBot.mp hlim 0)
  let c₀ := min r₀ (A / 2)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ((min_le_right r₀ (A / 2)).trans (show A / 2 ≤ A by linarith)))
    (hf_diff.continuousOn.mono fun t ht ↦ (lt_min hr₀_pos (half_pos hA_pos)).trans_le ht.1)
  let M := max 0 (f t_max)
  have hf_le_M : ∀ t ∈ Ioc 0 A, f t ≤ M := fun t ht ↦
    if htc : t ≤ c₀ then
      (hr₀ t ⟨ht.1, by linarith [min_le_left r₀ (A / 2)]⟩).trans (le_max_left _ _)
    else (ht_max ⟨(not_le.mp htc).le, ht.2⟩).trans (le_max_right _ _)
  let x₀ := a ∘ Tuple.sort a; have hx₀_mem : x₀ ∈ S := sorted_mem_rpow_pos ha
  let B₀ := ∑ i, f (x₀ i)
  obtain ⟨η, hη_pos, hη⟩ :=
    exists_Ioc_of_eventually_Ioi (tendsto_atBot.mp hlim (B₀ - (d - 1 : ℝ) * M - 1))
  have hsub_ge : ∀ y ∈ S, B₀ ≤ ∑ i, f (y i) → ∀ j, η ≤ y j := fun y hy hBy j ↦ by
    by_contra! hlt; have hf_lt := hη (y j) ⟨hy.1 j, by linarith⟩
    have hrest : ∑ i ∈ Finset.univ.erase j, f (y i) ≤ (d - 1 : ℝ) * M := by
      rw [show (d - 1 : ℝ) = ((Finset.univ.erase j).card : ℝ) by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one], ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ ↦ hf_le_M (y i) ⟨hy.1 i,
        (Finset.single_le_sum (fun r _ ↦ (hy.1 r).le) (Finset.mem_univ i)).trans_eq hy.2.2.1⟩
    linarith [Finset.add_sum_erase Finset.univ (fun i ↦ f (y i)) (Finset.mem_univ j)]
  let K : Set (Fin d → ℝ) := {y | (∀ i, η ≤ y i ∧ y i ≤ A) ∧ Monotone y ∧
    (∑ i, y i = A) ∧ ∑ i, y i ^ k = ∑ i, a i ^ k}
  have hx₀_K : x₀ ∈ K := ⟨fun i ↦ ⟨hsub_ge x₀ hx₀_mem le_rfl i,
    (Finset.single_le_sum (fun r _ ↦ (hx₀_mem.1 r).le) (Finset.mem_univ i)).trans_eq
      hx₀_mem.2.2.1⟩, hx₀_mem.2.1, hx₀_mem.2.2.1, hx₀_mem.2.2.2⟩
  have hK_sub : K ⊆ S :=
    fun y hy ↦ ⟨fun i ↦ hη_pos.trans_le (hy.1 i).1, hy.2.1, hy.2.2.1, hy.2.2.2⟩
  have hK_comp : IsCompact K := isCompact_box_eq
    (continuous_sum_fin fun i ↦ (continuous_apply i).rpow_const fun _ ↦ Or.inr hk.le)
  obtain ⟨x_star, hx_K, hx_max⟩ := hK_comp.exists_isMaxOn ⟨x₀, hx₀_K⟩
    (continuousOn_sum_f_pos hf_diff fun y hy ↦ (hK_sub hy).1)
  refine ⟨⟨x_star, hK_sub hx_K, fun y hy ↦ ?_⟩, ?_⟩
  · by_cases hBy : B₀ ≤ ∑ i, f (y i)
    · exact hx_max ⟨fun i ↦ ⟨hsub_ge y hy hBy i,
        (Finset.single_le_sum (fun r _ ↦ (hy.1 r).le) (Finset.mem_univ i)).trans_eq hy.2.2.1⟩,
        hy.2.1, hy.2.2.1, hy.2.2.2⟩
    · exact (not_le.mp hBy).le.trans (hx_max hx₀_K)
  · rw [show S = _ from rpow_set_eq_phiK_set hk.ne' a]
    exact (max_min_phiK_pos_pattern hd hk1 hf_diff hg_conv).1

private lemma convexOn_three_point {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ioi 0) g)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (c - a) * g b ≤ (c - b) * g a + (b - a) * g c := by
  have hac : a < c := hab.trans hbc; have hd : 0 < c - a := sub_pos.mpr hac
  have hc := @hg.2 a ha c (ha.trans hac) ((c - b) / (c - a)) ((b - a) / (c - a))
    (div_nonneg (sub_pos.mpr hbc).le hd.le) (div_nonneg (sub_pos.mpr hab).le hd.le)
    (by field_simp [hd.ne']; ring)
  rw [show ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b by
    simp only [smul_eq_mul]; field_simp [hd.ne']; ring] at hc
  change g b ≤ (c - b) / (c - a) * g a + (b - a) / (c - a) * g c at hc
  have hm := mul_le_mul_of_nonneg_left hc hd.le; field_simp [hd.ne'] at hm; linarith

/-- For `0 < k` (`k ≠ 1`) and `f` differentiable on `(0, ∞)` such that
`u ↦ deriv f (u ^ (1 / (k - 1)))` is convex on `(0, ∞)`, `f` is bounded above on `(0, 1]`. -/
theorem exists_upper_bound_Ioc_of_convexOn_deriv_rpow {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : ConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1))))) :
    ∃ M : ℝ, ∀ t ∈ Ioc 0 1, f t ≤ M := by
  let g : ℝ → ℝ := fun u ↦ deriv f (u ^ (1 / (k - 1)))
  let m₀ : ℝ := if k < 1 then 2 * (g 1 - g (1 / 2)) else g 2 - g 1; let c₀ : ℝ := g 1 - m₀
  have hg_lb : ∀ s : ℝ, 0 < s → s < 1 → c₀ + m₀ * s ^ (k - 1) ≤ g (s ^ (k - 1)) := by
    intro s hs0 hs1; rcases lt_or_gt_of_ne hk1 with hlt1 | hgt1
    · have hu1 : 1 < s ^ (k - 1) := by
        simpa using rpow_lt_rpow_of_neg_exp hs0 hs1 (sub_neg.mpr hlt1)
      have hc := convexOn_three_point hg_conv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hu1
      have hm₀_eq : m₀ = 2 * (g 1 - g (1 / 2)) := ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h
      dsimp [c₀]; rw [hm₀_eq]; dsimp [g] at hc ⊢; linarith
    · have hu1 : s ^ (k - 1) < 1 := by simpa using rpow_lt_rpow hs0.le hs1 (sub_pos.mpr hgt1)
      have hc := convexOn_three_point hg_conv (rpow_pos_of_pos hs0 _) hu1
        (by norm_num : (1 : ℝ) < 2)
      have hm₀_eq : m₀ = g 2 - g 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt1.le)
      have hid : g 1 - (g 2 - g 1) + (g 2 - g 1) * s ^ (k - 1) =
          (2 - s ^ (k - 1)) * g 1 - (1 - s ^ (k - 1)) * g 2 := by ring
      dsimp [c₀]; rw [hm₀_eq, hid]; dsimp [g] at hc ⊢; linarith
  let H : ℝ → ℝ := fun s ↦ f s - c₀ * s - m₀ / k * s ^ k
  have hH_deriv : ∀ s : ℝ, 0 < s → HasDerivAt H (g (s ^ (k - 1)) - c₀ - m₀ * s ^ (k - 1)) s := by
    intro s hs
    have hdf : HasDerivAt f (g (s ^ (k - 1))) s := by
      have hd := (hf_diff.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
      rwa [show deriv f s = g (s ^ (k - 1)) by
        dsimp [g]; rw [← rpow_mul hs.le, mul_one_div_cancel (sub_ne_zero.mpr hk1), rpow_one]]
        at hd
    have hdr := ((hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (m₀ / k)).congr_deriv
      (show m₀ / k * (k * s ^ (k - 1)) = m₀ * s ^ (k - 1) by field_simp [hk.ne'])
    exact ((hdf.sub ((hasDerivAt_id s).const_mul c₀)).sub hdr).congr_deriv (by ring)
  refine ⟨H 1 + |c₀| + |m₀| / k, fun t ht ↦ ?_⟩
  have hHt_le : H t ≤ H 1 := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt; · exact le_rfl
    refine monotoneOn_of_deriv_nonneg (convex_Icc t 1)
      (fun s hs ↦ (hH_deriv s (ht.1.trans_le hs.1)).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]
          exact fun s hs ↦ (hH_deriv s (ht.1.trans hs.1)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro s hs; rw [(hH_deriv s (ht.1.trans hs.1)).deriv]
          linarith [hg_lb s (ht.1.trans hs.1) hs.2])
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  have hc₀_le : c₀ * t ≤ |c₀| := (mul_le_mul_of_nonneg_right (le_abs_self c₀) ht.1.le).trans
    ((mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c₀)).trans_eq (mul_one _))
  have hm₀_le' : m₀ / k * t ^ k ≤ |m₀| / k :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self m₀) hk.le)
      (rpow_pos_of_pos ht.1 k).le).trans ((mul_le_mul_of_nonneg_left
      (rpow_le_one ht.1.le ht.2 hk.le) (div_nonneg (abs_nonneg m₀) hk.le)).trans_eq (mul_one _))
  dsimp [H] at hHt_le; linarith

/-- For `0 < k` (`k ≠ 1`) and `f` differentiable on `(0, ∞)` such that
`u ↦ deriv f (u ^ (1 / (k - 1)))` is convex on `(0, ∞)`, `f` cannot diverge to `+∞` at `0⁺`. -/
theorem not_tendsto_atTop_of_convexOn_deriv_rpow {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hg_conv : ConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / (k - 1))))) :
    ¬ Tendsto f (nhdsWithin 0 (Ioi 0)) atTop := by
  intro hlim
  obtain ⟨M, hM⟩ := exists_upper_bound_Ioc_of_convexOn_deriv_rpow hk hk1 hf_diff hg_conv
  have hev : ∀ᶠ t in nhdsWithin 0 (Ioi 0), M + 1 ≤ f t ∧ t ∈ Ioc 0 1 :=
    (tendsto_atTop.mp hlim (M + 1)).and
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)))
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, hge, ht⟩ := hev.exists; linarith [hM t ht]

section Witnesses

private lemma vec123_props :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    (∀ i, 0 < a i) ∧ Monotone a := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ ?_⟩
  rw [Fin.le_def] at hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num

private lemma strictConvexOn_const_mul_congr {c : ℝ} (hc : 0 < c) {g h : ℝ → ℝ}
    (hg : StrictConvexOn ℝ (Ioi 0) g) (heq : ∀ u ∈ Ioi (0 : ℝ), c * g u = h u) :
    StrictConvexOn ℝ (Ioi 0) h :=
  ⟨hg.1, fun x hx y hy hne a b ha hb hab ↦ by
    have hmem : a • x + b • y ∈ Ioi (0 : ℝ) := hg.1 hx hy ha.le hb.le hab
    rw [← heq _ hmem, ← heq x hx, ← heq y hy]
    simpa [smul_eq_mul, mul_add, mul_left_comm] using
      mul_lt_mul_of_pos_left (hg.2 hx hy hne ha hb hab) hc⟩

private lemma diffOn_neg_inv : DifferentiableOn ℝ (fun t : ℝ ↦ -t⁻¹) (Ioi 0) := fun _ ht ↦
  ((differentiableAt_inv (mem_Ioi.mp ht).ne').neg).differentiableWithinAt

private lemma deriv_neg_inv {t : ℝ} (ht : t ≠ 0) : deriv (fun s : ℝ ↦ -s⁻¹) t = (t ^ 2)⁻¹ := by
  have hd : HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((t ^ 2)⁻¹) t :=
    (HasDerivAt.neg (hasDerivAt_inv ht)).congr_deriv (neg_neg _)
  exact hd.deriv

/-- Concrete witness for `Real.equalVariables_pos_max_of_continuousWithinAt` at `d = 3`, `k = 2`,
`f t = t ^ 4`, and `a = ![1, 2, 3]`. -/
theorem equalVariables_pos_quartic_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let S : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧
      (∑ i, x i ^ (2 : ℝ) = ∑ i, a i ^ (2 : ℝ))}
    ∃ x_star ∈ S, 0 < x_star 0 ∧ x_star 1 = x_star 0 ∧ (98 : ℝ) < ∑ i, x_star i ^ 4 := by
  intro a S
  have hg_conv : StrictConvexOn ℝ (Ioi 0)
      (fun u : ℝ ↦ deriv (fun t : ℝ ↦ t ^ 4) (u ^ (1 / ((2 : ℝ) - 1)))) :=
    strictConvexOn_const_mul_congr (by norm_num : (0 : ℝ) < 4)
      ((strictConvexOn_rpow (by norm_num : (1 : ℝ) < 3)).subset Ioi_subset_Ici_self
        (convex_Ioi 0)) fun u _ ↦ by
        rw [show u ^ (1 / ((2 : ℝ) - 1)) = u by norm_num, (hasDerivAt_pow 4 u).deriv, rpow_ofNat]
        norm_num
  obtain ⟨⟨x_star, hx_mem, hx_max⟩, h_uniq⟩ := equalVariables_pos_max_of_continuousWithinAt
    le_rfl zero_lt_two (by norm_num) (differentiable_pow 4).differentiableOn
    (continuous_pow 4).continuousWithinAt hg_conv (fun i ↦ (vec123_props.1 i).le)
  have ha_mem : a ∈ S := ⟨fun i ↦ (vec123_props.1 i).le, vec123_props.2, rfl, rfl⟩
  have h_pat := h_uniq x_star hx_mem hx_max
  have hlt : ∑ i, a i ^ 4 < ∑ i, x_star i ^ 4 := lt_of_le_of_ne (hx_max a ha_mem) fun heq ↦ by
    have := (h_uniq a ha_mem fun y hy ↦ (hx_max y hy).trans_eq heq.symm).1 1 (by omega)
    norm_num [a] at this
  have ha_sum : ∑ i, a i ^ 4 = 98 := by simp [Fin.sum_univ_three, a]; norm_num
  exact ⟨x_star, hx_mem, h_pat.2 ⟨0, 1, by decide, by norm_num [a], by norm_num [a]⟩,
    h_pat.1 1 (by omega), ha_sum ▸ hlt⟩

/-- Concrete witness for `Real.equalVariables_pos_max_of_tendsto_atBot` at `d = 3`, `k = 2`,
`f t = -t⁻¹`, and `a = ![1, 2, 3]`. -/
theorem equalVariables_pos_neg_inv_atBot_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let S : Set (Fin 3 → ℝ) := {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧
      (∑ i, x i ^ (2 : ℝ) = ∑ i, a i ^ (2 : ℝ))}
    ∃ x_star ∈ S, x_star 1 = x_star 0 ∧ ∑ i, -(a i)⁻¹ < ∑ i, -(x_star i)⁻¹ := by
  intro a S
  have hg_conv : StrictConvexOn ℝ (Ioi 0)
      (fun u : ℝ ↦ deriv (fun t : ℝ ↦ -t⁻¹) (u ^ (1 / ((2 : ℝ) - 1)))) :=
    strictConvexOn_const_mul_congr zero_lt_one
      (strictConvexOn_zpow (m := -2) (by decide) (by decide)) fun u hu ↦ by
        rw [one_mul, show u ^ (1 / ((2 : ℝ) - 1)) = u by norm_num,
          deriv_neg_inv (mem_Ioi.mp hu).ne', zpow_neg]; rfl
  obtain ⟨⟨x_star, hx_mem, hx_max⟩, h_uniq⟩ := equalVariables_pos_max_of_tendsto_atBot
    le_rfl zero_lt_two (by norm_num) diffOn_neg_inv
    (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero) hg_conv vec123_props.1
  have ha_mem : a ∈ S := ⟨vec123_props.1, vec123_props.2, rfl, rfl⟩
  exact ⟨x_star, hx_mem, h_uniq x_star hx_mem hx_max 1 (by omega),
    lt_of_le_of_ne (hx_max a ha_mem) fun heq ↦ by
      have := h_uniq a ha_mem (fun y hy ↦ (hx_max y hy).trans_eq heq.symm) 1 (by omega)
      norm_num [a] at this⟩

/-- Concrete witness for `Real.equalVariables_zero_max` at `d = 3`, `f t = -t⁻¹`, and
`a = ![1, 2, 3]` under fixed sum and product. -/
theorem equalVariables_zero_neg_inv_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let S₀ : Set (Fin 3 → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧ (∏ i, x i = ∏ i, a i)}
    ∃ x_star ∈ S₀, x_star 1 = x_star 0 ∧ ∑ i, -(a i)⁻¹ < ∑ i, -(x_star i)⁻¹ := by
  intro a S₀
  have hg_conv : StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv (fun t : ℝ ↦ -t⁻¹) u⁻¹) :=
    strictConvexOn_const_mul_congr zero_lt_one
      ((strictConvexOn_pow (by omega : 2 ≤ 2)).subset Ioi_subset_Ici_self (convex_Ioi 0))
      fun u hu ↦ by
        rw [one_mul, deriv_neg_inv (inv_ne_zero (mem_Ioi.mp hu).ne'), inv_pow, inv_inv]
  obtain ⟨⟨x_star, hx_mem, hx_max⟩, h_uniq⟩ :=
    equalVariables_zero_max le_rfl diffOn_neg_inv hg_conv vec123_props.1
  have ha_mem : a ∈ S₀ := ⟨vec123_props.1, vec123_props.2, rfl, rfl⟩
  exact ⟨x_star, hx_mem, h_uniq x_star hx_mem hx_max 1 (by omega),
    lt_of_le_of_ne (hx_max a ha_mem) fun heq ↦ by
      have := h_uniq a ha_mem (fun y hy ↦ (hx_max y hy).trans_eq heq.symm) 1 (by omega)
      norm_num [a] at this⟩

/-- Concrete witness for `Real.equalVariables_neg_min` at `d = 3`, `k = -1`,
`f t = -(t ^ (-2 : ℝ))`, and `a = ![1, 2, 3]`. -/
theorem equalVariables_neg_rpow_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let S : Set (Fin 3 → ℝ) := {x | (∀ i, 0 < x i) ∧ Monotone x ∧ (∑ i, x i = ∑ i, a i) ∧
      (∑ i, x i ^ (-1 : ℝ) = ∑ i, a i ^ (-1 : ℝ))}
    ∃ x_star ∈ S, x_star 1 = x_star 2 ∧
      ∑ i, -(x_star i ^ (-2 : ℝ)) < ∑ i, -(a i ^ (-2 : ℝ)) := by
  intro a S
  have hf_diff : DifferentiableOn ℝ (fun t : ℝ ↦ -(t ^ (-2 : ℝ))) (Ioi 0) := fun _ ht ↦
    ((hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp ht).ne')).neg).differentiableAt
      |>.differentiableWithinAt
  have hg_conv : StrictConvexOn ℝ (Ioi 0)
      (fun u : ℝ ↦ deriv (fun t : ℝ ↦ -(t ^ (-2 : ℝ))) (u ^ (1 / ((-1 : ℝ) - 1)))) :=
    strictConvexOn_const_mul_congr zero_lt_two
      ((strictConvexOn_rpow (by norm_num : (1 : ℝ) < 3 / 2)).subset
        Ioi_subset_Ici_self (convex_Ioi 0)) fun u hu ↦ by
        let w := u ^ (1 / ((-1 : ℝ) - 1))
        have hwp : 0 < w := rpow_pos_of_pos hu _
        have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ (-2 : ℝ))) (2 * w ^ ((-2 : ℝ) - 1)) w :=
          (HasDerivAt.neg (hasDerivAt_rpow_const (Or.inl hwp.ne'))).congr_deriv (by ring)
        change 2 * u ^ ((3 / 2 : ℝ)) = deriv (fun t : ℝ ↦ -(t ^ (-2 : ℝ))) w
        rw [hd.deriv]; dsimp [w]; rw [← rpow_mul (mem_Ioi.mp hu).le]; norm_num
  obtain ⟨⟨x_star, hx_mem, hx_min⟩, h_uniq⟩ := equalVariables_neg_min le_rfl
    (by norm_num : (-1 : ℝ) < 0) hf_diff hg_conv vec123_props.1
  have ha_mem : a ∈ S := ⟨vec123_props.1, vec123_props.2, rfl, rfl⟩
  exact ⟨x_star, hx_mem, h_uniq x_star hx_mem hx_min 1 (by omega),
    lt_of_le_of_ne (hx_min a ha_mem) fun heq ↦ by
      have := h_uniq a ha_mem (fun y hy ↦ heq ▸ hx_min y hy) 1 (by omega)
      norm_num [a] at this⟩

end Witnesses
end Real
end
end
