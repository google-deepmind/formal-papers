module

public import PaperLib.Dynamics.Interval.BasinDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lebesgue Nullity of Critical-Free Interval Repellers and Basin Complements

This module establishes Lebesgue measure-zero theorems for compact invariant critical-free
repellers and global basin complements under smooth one-dimensional maps on $\mathbb{R}$ with
negative Schwarzian derivative:

1. **Lebesgue nullity of critical-free repellers**: if $f : \mathbb{R} \to \mathbb{R}$ has
   negative Schwarzian on $\mathbb{R}$ and bounded displacement $|f(x) - x| \le M$, and
   $U \subseteq \mathbb{R}$ is a backward-invariant open basin containing all critical points of
   $f$ whose orbits eventually enter an open set $V$ strictly separated from $K = [a, b]
   \setminus U$ and from all forward critical orbits, then $\mathrm{volume}(K) = 0$.
2. **Global Lebesgue nullity of basin complements**: if $U$ is also forward-invariant, then
   $\mathrm{volume}(\mathbb{R} \setminus U) = 0$.

## Main declarations

- `Dynamics.HasNegSchwarzianOn.measure_repeller_eq_zero`: Lebesgue nullity
  $\mathrm{volume}([a, b] \setminus U) = 0$ of compact invariant critical-free repellers.
- `Dynamics.HasNegSchwarzianOn.measure_compl_basin_eq_zero`: global Lebesgue nullity
  $\mathrm{volume}(U^c) = 0$ of the complement of the attracting basin.

## References

* Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios
  Piliouras, *Interval maps mimicking circle rotations*, arXiv:2411.01495 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology Set MeasureTheory NNReal ENNReal Metric

namespace Dynamics

section RepellerMeasureZero

private lemma continuous_deriv_iterate_of_hasNegSchwarzianOn
    {f : ℝ → ℝ} (hf : HasNegSchwarzianOn f Set.univ) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (f^[m]) ∧ Continuous (deriv (f^[m])) := by
  have hcont_f : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf.contDiffAt (Set.mem_univ z)).continuousAt
  have hm_iter := hf.iterate (Set.mapsTo_univ _ _) hm
  refine ⟨hcont_f.iterate m, continuous_iff_continuousAt.mpr fun z ↦ ?_⟩
  exact (((hm_iter.contDiffAt (Set.mem_univ z)).derivWithin (m := 2) (by norm_num)).differentiableAt
    (by norm_num)).continuousAt

private lemma exists_left_noncrit_bound
    {f : ℝ → ℝ} {a b M d₀ x r₀ : ℝ} {U : Set ℝ} {m : ℕ}
    (hf : HasNegSchwarzianOn f Set.univ) (hbdd : ∀ z : ℝ, |f z - z| ≤ M)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hU_bwd : f ⁻¹' U ⊆ U) (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    (hKcrit_sep : ∀ y ∈ Set.Icc a b \ U, ∀ c : ℝ, deriv f c = 0 →
      ∀ k : ℕ, 1 ≤ k → d₀ ≤ |f^[k] c - y|)
    (hx_K : x ∈ Set.Icc a b \ U)
    (hm : 1 ≤ m) (hr₀ : 0 < r₀) (hr₀_d : 2 * r₀ ≤ d₀) :
    ∃ A_m : ℝ, A_m < x ∧ (∀ z ∈ Set.Icc A_m x, deriv (f^[m]) z ≠ 0) ∧
      r₀ < |f^[m] A_m - f^[m] x| := by
  have hdiff_f : ∀ z, DifferentiableAt ℝ f z :=
    fun z ↦ (hf.contDiffAt (Set.mem_univ z)).differentiableAt (by norm_num)
  obtain ⟨hcont_m, hcont_dm⟩ := continuous_deriv_iterate_of_hasNegSchwarzianOn hf hm
  have hnc_x : deriv (f^[m]) x ≠ 0 := crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U hx_K.2 m
  have hym_K : f^[m] x ∈ Set.Icc a b \ U :=
    ⟨hmaps.iterate m hx_K.1, not_mem_U_iterate hU_bwd m hx_K.2⟩
  let S_L : Set ℝ := {z : ℝ | z ≤ x ∧ deriv (f^[m]) z = 0}
  by_cases hSL : S_L.Nonempty
  · have hSL_closed : IsClosed S_L :=
      isClosed_Iic.inter (isClosed_singleton.preimage hcont_dm)
    have hSL_bdd : BddAbove S_L := ⟨x, fun _ hz ↦ hz.1⟩
    let A₀ : ℝ := sSup S_L
    have hA₀_mem : A₀ ∈ S_L := hSL_closed.csSup_mem hSL hSL_bdd
    have hA₀_lt : A₀ < x := lt_of_le_of_ne hA₀_mem.1 (fun heq ↦ hnc_x (heq ▸ hA₀_mem.2))
    have hsep_A₀ : 2 * r₀ ≤ |f^[m] A₀ - f^[m] x| := by
      obtain ⟨j, hj, hfc⟩ := iterate_crit_back hdiff_f m A₀ hA₀_mem.2
      have h1 := hKcrit_sep (f^[m] x) hym_K (f^[j] A₀) hfc (m - j) (by omega)
      rw [← Function.iterate_add_apply, show (m - j) + j = m by omega] at h1
      exact hr₀_d.trans h1
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hcont_m.continuousAt (x := A₀)) (r₀ / 2) (half_pos hr₀)
    let A_m : ℝ := A₀ + min (δ / 2) ((x - A₀) / 2)
    have hA₀_Am : A₀ < A_m := by
      dsimp [A_m]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hA₀_lt))]
    have hAm_x : A_m < x := by
      dsimp [A_m]; linarith [min_le_right (δ / 2) ((x - A₀) / 2)]
    refine ⟨A_m, hAm_x, fun z hz hzd ↦ ?_, ?_⟩
    · have hle : z ≤ A₀ := le_csSup hSL_bdd ⟨hz.2, hzd⟩
      linarith [hz.1]
    · have hdist : dist A_m A₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hA₀_Am)]
        dsimp [A_m]; linarith [min_le_left (δ / 2) ((x - A₀) / 2)]
      have h1 := hball hdist
      rw [Real.dist_eq] at h1
      have htri := abs_sub_le (f^[m] A₀) (f^[m] A_m) (f^[m] x)
      rw [abs_sub_comm (f^[m] A₀) (f^[m] A_m)] at htri
      linarith
  · obtain ⟨A_m, hAm_lt, hAm_x⟩ :=
      ((tendsto_atBot.mp (tendsto_iterate_atBot_of_disp hbdd m) (f^[m] x - 3 * r₀)).and
        (eventually_lt_atBot x)).exists
    refine ⟨A_m, hAm_x, fun z hz hzd ↦ hSL ⟨z, hz.2, hzd⟩, ?_⟩
    have h1 : 3 * r₀ ≤ f^[m] x - f^[m] A_m := by linarith
    exact (by linarith : r₀ < 3 * r₀).trans_le
      (h1.trans (by rw [abs_sub_comm]; exact le_abs_self _))

private lemma exists_right_noncrit_bound
    {f : ℝ → ℝ} {a b M d₀ x r₀ : ℝ} {U : Set ℝ} {m : ℕ}
    (hf : HasNegSchwarzianOn f Set.univ) (hbdd : ∀ z : ℝ, |f z - z| ≤ M)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hU_bwd : f ⁻¹' U ⊆ U) (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    (hKcrit_sep : ∀ y ∈ Set.Icc a b \ U, ∀ c : ℝ, deriv f c = 0 →
      ∀ k : ℕ, 1 ≤ k → d₀ ≤ |f^[k] c - y|)
    (hx_K : x ∈ Set.Icc a b \ U)
    (hm : 1 ≤ m) (hr₀ : 0 < r₀) (hr₀_d : 2 * r₀ ≤ d₀) :
    ∃ B_m : ℝ, x < B_m ∧ (∀ z ∈ Set.Icc x B_m, deriv (f^[m]) z ≠ 0) ∧
      r₀ < |f^[m] B_m - f^[m] x| := by
  have hdiff_f : ∀ z, DifferentiableAt ℝ f z :=
    fun z ↦ (hf.contDiffAt (Set.mem_univ z)).differentiableAt (by norm_num)
  obtain ⟨hcont_m, hcont_dm⟩ := continuous_deriv_iterate_of_hasNegSchwarzianOn hf hm
  have hnc_x : deriv (f^[m]) x ≠ 0 := crit_iterate_not_mem_U hdiff_f hU_bwd hcrit_U hx_K.2 m
  have hym_K : f^[m] x ∈ Set.Icc a b \ U :=
    ⟨hmaps.iterate m hx_K.1, not_mem_U_iterate hU_bwd m hx_K.2⟩
  let S_R : Set ℝ := {z : ℝ | x ≤ z ∧ deriv (f^[m]) z = 0}
  by_cases hSR : S_R.Nonempty
  · have hSR_closed : IsClosed S_R :=
      isClosed_Ici.inter (isClosed_singleton.preimage hcont_dm)
    have hSR_bdd : BddBelow S_R := ⟨x, fun _ hz ↦ hz.1⟩
    let B₀ : ℝ := sInf S_R
    have hB₀_mem : B₀ ∈ S_R := hSR_closed.csInf_mem hSR hSR_bdd
    have hx_B₀ : x < B₀ := lt_of_le_of_ne hB₀_mem.1 (fun heq ↦ hnc_x (heq.symm ▸ hB₀_mem.2))
    have hsep_B₀ : 2 * r₀ ≤ |f^[m] B₀ - f^[m] x| := by
      obtain ⟨j, hj, hfc⟩ := iterate_crit_back hdiff_f m B₀ hB₀_mem.2
      have h1 := hKcrit_sep (f^[m] x) hym_K (f^[j] B₀) hfc (m - j) (by omega)
      rw [← Function.iterate_add_apply, show (m - j) + j = m by omega] at h1
      exact hr₀_d.trans h1
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hcont_m.continuousAt (x := B₀)) (r₀ / 2) (half_pos hr₀)
    let B_m : ℝ := B₀ - min (δ / 2) ((B₀ - x) / 2)
    have hx_Bm : x < B_m := by
      dsimp [B_m]; linarith [min_le_right (δ / 2) ((B₀ - x) / 2)]
    have hBm_B₀ : B_m < B₀ := by
      dsimp [B_m]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx_B₀))]
    refine ⟨B_m, hx_Bm, fun z hz hzd ↦ ?_, ?_⟩
    · have hle : B₀ ≤ z := csInf_le hSR_bdd ⟨hz.1, hzd⟩
      linarith [hz.2]
    · have hdist : dist B_m B₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hBm_B₀)]
        dsimp [B_m]; linarith [min_le_left (δ / 2) ((B₀ - x) / 2)]
      have h1 := hball hdist
      rw [Real.dist_eq] at h1
      have htri := abs_sub_le (f^[m] B₀) (f^[m] B_m) (f^[m] x)
      rw [abs_sub_comm (f^[m] B₀) (f^[m] B_m)] at htri
      linarith
  · obtain ⟨B_m, hBm_gt, hx_Bm⟩ :=
      ((tendsto_atTop.mp (tendsto_iterate_atTop_of_disp hbdd m) (f^[m] x + 3 * r₀)).and
        (eventually_gt_atTop x)).exists
    refine ⟨B_m, hx_Bm, fun z hz hzd ↦ hSR ⟨z, hz.1, hzd⟩, ?_⟩
    have h1 : 3 * r₀ ≤ f^[m] B_m - f^[m] x := by linarith
    exact (by linarith : r₀ < 3 * r₀).trans_le (h1.trans (le_abs_self _))

private lemma exists_pullback_subinterval
    {f : ℝ → ℝ} {a b M d₀ x r₀ : ℝ} {U : Set ℝ} {m : ℕ}
    (hf : HasNegSchwarzianOn f Set.univ) (hbdd : ∀ z : ℝ, |f z - z| ≤ M)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hU_bwd : f ⁻¹' U ⊆ U) (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    (hKcrit_sep : ∀ y ∈ Set.Icc a b \ U, ∀ c : ℝ, deriv f c = 0 →
      ∀ k : ℕ, 1 ≤ k → d₀ ≤ |f^[k] c - y|)
    (hx_K : x ∈ Set.Icc a b \ U)
    (hm : 1 ≤ m) (hr₀ : 0 < r₀) (hr₀_d : 2 * r₀ ≤ d₀) :
    ∃ A_m u_m v_m B_m : ℝ, A_m < u_m ∧ u_m < x ∧ x < v_m ∧ v_m < B_m ∧
      HasNonposSchwarzianOn (f^[m]) (Set.Icc A_m B_m) ∧
      (∀ z ∈ Set.Icc A_m B_m, deriv (f^[m]) z ≠ 0) ∧
      f^[m] '' Set.Icc u_m v_m = Set.Icc (f^[m] x - r₀ / 3) (f^[m] x + r₀ / 3) ∧
      1 * |f^[m] v_m - f^[m] u_m| ≤ |f^[m] u_m - f^[m] A_m| ∧
      1 * |f^[m] v_m - f^[m] u_m| ≤ |f^[m] B_m - f^[m] v_m| := by
  obtain ⟨hcont_m, hcont_dm⟩ := continuous_deriv_iterate_of_hasNegSchwarzianOn hf hm
  have hm_iter := hf.iterate (Set.mapsTo_univ _ _) hm
  obtain ⟨A_m, hAx, hnc_L, hsep_L⟩ := exists_left_noncrit_bound hf hbdd hmaps hU_bwd hcrit_U
    hKcrit_sep hx_K hm hr₀ hr₀_d
  obtain ⟨B_m, hxB, hnc_R, hsep_R⟩ := exists_right_noncrit_bound hf hbdd hmaps hU_bwd hcrit_U
    hKcrit_sep hx_K hm hr₀ hr₀_d
  have hAB : A_m < B_m := hAx.trans hxB
  have hnc_AB : ∀ z ∈ Set.Icc A_m B_m, deriv (f^[m]) z ≠ 0 := fun z hz ↦ by
    rcases le_total z x with hzx | hxz
    · exact hnc_L z ⟨hz.1, hzx⟩
    · exact hnc_R z ⟨hxz, hz.2⟩
  have hS_AB : HasNonposSchwarzianOn (f^[m]) (Set.Icc A_m B_m) :=
    hm_iter.hasNonposSchwarzianOn.mono (Set.subset_univ _)
  have hmono_AB : StrictMonoOn (f^[m]) (Set.Icc A_m B_m) ∨
      StrictAntiOn (f^[m]) (Set.Icc A_m B_m) :=
    strictMono_or_anti_on_of_deriv_ne_zero hAB hcont_m hcont_dm hnc_AB
  have hA_mem : A_m ∈ Set.Icc A_m B_m := Set.left_mem_Icc.mpr hAB.le
  have hx_mem : x ∈ Set.Icc A_m B_m := ⟨hAx.le, hxB.le⟩
  have hB_mem : B_m ∈ Set.Icc A_m B_m := Set.right_mem_Icc.mpr hAB.le
  rcases hmono_AB with hsm | hsa
  · have hAx_val : f^[m] A_m < f^[m] x := hsm hA_mem hx_mem hAx
    have hxB_val : f^[m] x < f^[m] B_m := hsm hx_mem hB_mem hxB
    have hA_bound : f^[m] A_m < f^[m] x - r₀ := by
      rw [abs_of_neg (sub_neg.mpr hAx_val), neg_sub] at hsep_L
      linarith
    have hB_bound : f^[m] x + r₀ < f^[m] B_m := by
      rw [abs_of_pos (sub_pos.mpr hxB_val)] at hsep_R
      linarith
    obtain ⟨u_m, hu_mem, hu_val⟩ := intermediate_value_Icc hAx.le hcont_m.continuousOn
      (⟨by linarith, by linarith⟩ : f^[m] x - r₀ / 3 ∈ Set.Icc (f^[m] A_m) (f^[m] x))
    obtain ⟨v_m, hv_mem, hv_val⟩ := intermediate_value_Icc hxB.le hcont_m.continuousOn
      (⟨by linarith, by linarith⟩ : f^[m] x + r₀ / 3 ∈ Set.Icc (f^[m] x) (f^[m] B_m))
    have hAu : A_m < u_m := lt_of_le_of_ne hu_mem.1 (fun heq ↦ by linarith [heq ▸ hu_val])
    have hux : u_m < x := lt_of_le_of_ne hu_mem.2 (fun heq ↦ by linarith [heq ▸ hu_val])
    have hxv : x < v_m := lt_of_le_of_ne hv_mem.1 (fun heq ↦ by linarith [heq ▸ hv_val])
    have hvB : v_m < B_m := lt_of_le_of_ne hv_mem.2 (fun heq ↦ by linarith [heq ▸ hv_val])
    have himg : f^[m] '' Set.Icc u_m v_m = Set.Icc (f^[m] x - r₀ / 3) (f^[m] x + r₀ / 3) := by
      rw [image_Icc_eq_of_strictMono_or_anti (hux.trans hxv).le hcont_m.continuousOn
        (Or.inl (hsm.mono (Set.Icc_subset_Icc hAu.le hvB.le))), hu_val, hv_val]
      congr 1
      · exact min_eq_left (by linarith)
      · exact max_eq_right (by linarith)
    refine ⟨A_m, u_m, v_m, B_m, hAu, hux, hxv, hvB, hS_AB, hnc_AB, himg, ?_, ?_⟩
    · rw [hu_val, hv_val,
        abs_of_pos (by linarith : 0 < (f^[m] x + r₀ / 3) - (f^[m] x - r₀ / 3)),
        abs_of_pos (by linarith : 0 < (f^[m] x - r₀ / 3) - f^[m] A_m)]
      linarith
    · rw [hu_val, hv_val,
        abs_of_pos (by linarith : 0 < (f^[m] x + r₀ / 3) - (f^[m] x - r₀ / 3)),
        abs_of_pos (by linarith : 0 < f^[m] B_m - (f^[m] x + r₀ / 3))]
      linarith
  · have hAx_val : f^[m] x < f^[m] A_m := hsa hA_mem hx_mem hAx
    have hxB_val : f^[m] B_m < f^[m] x := hsa hx_mem hB_mem hxB
    have hA_bound : f^[m] x + r₀ < f^[m] A_m := by
      rw [abs_of_pos (sub_pos.mpr hAx_val)] at hsep_L
      linarith
    have hB_bound : f^[m] B_m < f^[m] x - r₀ := by
      rw [abs_of_neg (sub_neg.mpr hxB_val), neg_sub] at hsep_R
      linarith
    obtain ⟨u_m, hu_mem, hu_val⟩ := intermediate_value_Icc' hAx.le hcont_m.continuousOn
      (⟨by linarith, by linarith⟩ : f^[m] x + r₀ / 3 ∈ Set.Icc (f^[m] x) (f^[m] A_m))
    obtain ⟨v_m, hv_mem, hv_val⟩ := intermediate_value_Icc' hxB.le hcont_m.continuousOn
      (⟨by linarith, by linarith⟩ : f^[m] x - r₀ / 3 ∈ Set.Icc (f^[m] B_m) (f^[m] x))
    have hAu : A_m < u_m := lt_of_le_of_ne hu_mem.1 (fun heq ↦ by linarith [heq ▸ hu_val])
    have hux : u_m < x := lt_of_le_of_ne hu_mem.2 (fun heq ↦ by linarith [heq ▸ hu_val])
    have hxv : x < v_m := lt_of_le_of_ne hv_mem.1 (fun heq ↦ by linarith [heq ▸ hv_val])
    have hvB : v_m < B_m := lt_of_le_of_ne hv_mem.2 (fun heq ↦ by linarith [heq ▸ hv_val])
    have himg : f^[m] '' Set.Icc u_m v_m = Set.Icc (f^[m] x - r₀ / 3) (f^[m] x + r₀ / 3) := by
      rw [image_Icc_eq_of_strictMono_or_anti (hux.trans hxv).le hcont_m.continuousOn
        (Or.inr (hsa.mono (Set.Icc_subset_Icc hAu.le hvB.le))), hu_val, hv_val]
      congr 1
      · exact min_eq_right (by linarith)
      · exact max_eq_left (by linarith)
    refine ⟨A_m, u_m, v_m, B_m, hAu, hux, hxv, hvB, hS_AB, hnc_AB, himg, ?_, ?_⟩
    · rw [hu_val, hv_val,
        abs_of_neg (by linarith : (f^[m] x - r₀ / 3) - (f^[m] x + r₀ / 3) < 0),
        abs_of_neg (by linarith : (f^[m] x + r₀ / 3) - f^[m] A_m < 0)]
      linarith
    · rw [hu_val, hv_val,
        abs_of_neg (by linarith : (f^[m] x - r₀ / 3) - (f^[m] x + r₀ / 3) < 0),
        abs_of_neg (by linarith : f^[m] B_m - (f^[m] x - r₀ / 3) < 0)]
      linarith

/-- **Lebesgue nullity of critical-free repellers**: under the hypotheses of
`Dynamics.HasNegSchwarzianOn.dense_basin`, the compact invariant critical-free repeller
$K = [a, b] \setminus U$ has Lebesgue measure zero. -/
theorem HasNegSchwarzianOn.measure_repeller_eq_zero
    {f : ℝ → ℝ} {a b M d₀ : ℝ} {U V : Set ℝ}
    (hf : HasNegSchwarzianOn f Set.univ)
    (hbdd : ∀ x : ℝ, |f x - x| ≤ M)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b) (hright : ∀ x ≥ b, a ≤ f x ∧ f x < x)
    (hU_open : IsOpen U) (hU_bwd : f ⁻¹' U ⊆ U)
    (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    (hd₀ : 0 < d₀)
    (hU_enter : ∀ w ∈ U, ∃ N : ℕ, ∀ m ≥ N, f^[m] w ∈ V)
    (hKV_sep : ∀ y ∈ Set.Icc a b \ U, ∀ v ∈ V, d₀ ≤ |v - y|)
    (hKcrit_sep : ∀ y ∈ Set.Icc a b \ U, ∀ c : ℝ, deriv f c = 0 →
      ∀ m : ℕ, 1 ≤ m → d₀ ≤ |f^[m] c - y|) :
    volume (Set.Icc a b \ U) = 0 := by
  let K : Set ℝ := Set.Icc a b \ U
  change volume K = 0
  have hK_compact : IsCompact K := isCompact_Icc.diff hU_open
  have hK_meas : MeasurableSet K := hK_compact.measurableSet
  by_contra hK_ne
  have hdens_ae : ∀ᵐ x ∂volume.restrict K, x ∈ K ∧
      ∀ {ι : Type} {l : Filter ι} (w : ι → ℝ) (δ : ι → ℝ) (_ : Tendsto δ l (𝓝[>] 0))
        (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (1 * δ j)),
        Tendsto (fun j ↦ volume (K ∩ closedBall (w j) (δ j)) / volume (closedBall (w j) (δ j)))
          l (𝓝 1) :=
    (ae_restrict_mem hK_meas).and (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume K 1)
  have hK_pos : volume.restrict K Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact hK_ne
  obtain ⟨x, hx_K, hx_dens⟩ : ∃ x : ℝ, x ∈ K ∧
      ∀ {ι : Type} {l : Filter ι} (w : ι → ℝ) (δ : ι → ℝ) (_ : Tendsto δ l (𝓝[>] 0))
        (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (1 * δ j)),
        Tendsto (fun j ↦ volume (K ∩ closedBall (w j) (δ j)) / volume (closedBall (w j) (δ j)))
          l (𝓝 1) := by
    by_contra hnot
    have heq : {x : ℝ | ¬ (x ∈ K ∧ ∀ {ι : Type} {l : Filter ι} (w : ι → ℝ) (δ : ι → ℝ)
        (_ : Tendsto δ l (𝓝[>] 0)) (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (1 * δ j)),
        Tendsto (fun j ↦ volume (K ∩ closedBall (w j) (δ j)) / volume (closedBall (w j) (δ j)))
          l (𝓝 1))} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun z hz ↦ hnot ⟨z, hz.1, hz.2⟩
    rw [ae_iff, heq] at hdens_ae
    exact hK_pos hdens_ae
  have hcont_f : Continuous f :=
    continuous_iff_continuousAt.mpr fun z ↦ (hf.contDiffAt (Set.mem_univ z)).continuousAt
  have hcont_iter : ∀ m : ℕ, Continuous (f^[m]) := fun m ↦ hcont_f.iterate m
  have hU_dense : Dense U := hf.dense_basin hbdd hmaps hleft hright hU_open hU_bwd hcrit_U hd₀
    hU_enter hKV_sep hKcrit_sep
  have hax : a < x := by
    refine lt_of_le_of_ne hx_K.1.1 fun heq ↦ ?_
    have htend := hx_dens (fun _ : ℝ ↦ x) id tendsto_id
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦
        mem_closedBall_self (mul_nonneg zero_le_one hr.le))
    have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        volume (K ∩ closedBall x r) / volume (closedBall x r) ≤ (1 : ℝ≥0∞) / 2 := by
      refine eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_
      rw [Real.closedBall_eq_Icc, Real.volume_Icc, show (x + r) - (x - r) = 2 * r by ring]
      have hsub : K ∩ Set.Icc (x - r) (x + r) ⊆ Set.Icc a (a + r) := fun z ⟨hzK, _, hzr⟩ ↦
        ⟨hzK.1.1, by linarith⟩
      have hvol_le : volume (K ∩ Set.Icc (x - r) (x + r)) ≤ ENNReal.ofReal r := by
        calc volume (K ∩ Set.Icc (x - r) (x + r))
            ≤ volume (Set.Icc a (a + r)) := measure_mono hsub
          _ = ENNReal.ofReal ((a + r) - a) := Real.volume_Icc
          _ = ENNReal.ofReal r := by ring_nf
      have hvol_ball : ENNReal.ofReal (2 * r) = ENNReal.ofReal r * 2 := by
        rw [mul_comm, ENNReal.ofReal_mul hr.le]
        norm_num
      rw [hvol_ball, ENNReal.div_le_iff_le_mul (Or.inr (by norm_num)) (Or.inr (by norm_num)),
        mul_left_comm, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      exact hvol_le
    have hlim_le : (1 : ℝ≥0∞) ≤ 1 / 2 := le_of_tendsto htend hle
    norm_num at hlim_le
  have hxb : x < b := by
    refine lt_of_le_of_ne hx_K.1.2 fun heq ↦ ?_
    have htend := hx_dens (fun _ : ℝ ↦ x) id tendsto_id
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦
        mem_closedBall_self (mul_nonneg zero_le_one hr.le))
    have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        volume (K ∩ closedBall x r) / volume (closedBall x r) ≤ (1 : ℝ≥0∞) / 2 := by
      refine eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_
      rw [Real.closedBall_eq_Icc, Real.volume_Icc, show (x + r) - (x - r) = 2 * r by ring]
      have hsub : K ∩ Set.Icc (x - r) (x + r) ⊆ Set.Icc (b - r) b := fun z ⟨hzK, hzl, _⟩ ↦
        ⟨by linarith, hzK.1.2⟩
      have hvol_le : volume (K ∩ Set.Icc (x - r) (x + r)) ≤ ENNReal.ofReal r := by
        calc volume (K ∩ Set.Icc (x - r) (x + r))
            ≤ volume (Set.Icc (b - r) b) := measure_mono hsub
          _ = ENNReal.ofReal (b - (b - r)) := Real.volume_Icc
          _ = ENNReal.ofReal r := by ring_nf
      have hvol_ball : ENNReal.ofReal (2 * r) = ENNReal.ofReal r * 2 := by
        rw [mul_comm, ENNReal.ofReal_mul hr.le]
        norm_num
      rw [hvol_ball, ENNReal.div_le_iff_le_mul (Or.inr (by norm_num)) (Or.inr (by norm_num)),
        mul_left_comm, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      exact hvol_le
    have hlim_le : (1 : ℝ≥0∞) ≤ 1 / 2 := le_of_tendsto htend hle
    norm_num at hlim_le
  have hym_K : ∀ m : ℕ, f^[m] x ∈ K := fun m ↦
    ⟨hmaps.iterate m hx_K.1, not_mem_U_iterate hU_bwd m hx_K.2⟩
  obtain ⟨y_star, _, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hym_K
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_ge : ∀ k : ℕ, 1 ≤ ψ k := fun k ↦
    (Nat.succ_pos k).trans_le (hφ_mono.id_le (k + 1))
  have hψ_tend : Tendsto (fun k ↦ f^[ψ k] x) atTop (𝓝 y_star) :=
    hφ_tend.comp (tendsto_add_atTop_nat 1)
  let r₀ : ℝ := d₀ / 2
  have hr₀ : 0 < r₀ := half_pos hd₀
  have hr₀_d : 2 * r₀ ≤ d₀ := by dsimp [r₀]; linarith
  choose A u v B hAu hux hxv hvB hS_AB hnc_AB himg hL_sp hR_sp using fun k : ℕ ↦
    exists_pullback_subinterval hf hbdd hmaps hU_bwd hcrit_U hKcrit_sep hx_K (hψ_ge k) hr₀ hr₀_d
  have hv_u_tend : Tendsto (fun k ↦ v k - u k) atTop (𝓝 0) := by
    by_contra ht
    rw [Metric.tendsto_atTop] at ht
    push Not at ht
    obtain ⟨ε₀, hε₀, hε₀_freq⟩ := ht
    have hdist_eq : ∀ k : ℕ, dist (v k - u k) 0 = v k - u k := fun k ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ((hux k).trans (hxv k)))]
    by_cases hL_freq : ∀ N : ℕ, ∃ k ≥ N, ε₀ / 2 ≤ x - u k
    · obtain ⟨w, hw_ioo, hw_U⟩ := hU_dense.inter_open_nonempty (Set.Ioo (x - ε₀ / 2) x)
        isOpen_Ioo ⟨x - ε₀ / 4, by linarith, by linarith⟩
      obtain ⟨N_w, hN_w⟩ := hU_enter w hw_U
      obtain ⟨k, hk_ge, hk_le⟩ := hL_freq N_w
      have hψ_ge_Nw : N_w ≤ ψ k :=
        hk_ge.trans (Nat.le_trans (Nat.le_succ k) (hφ_mono.id_le (k + 1)))
      have hw_V : f^[ψ k] w ∈ V := hN_w (ψ k) hψ_ge_Nw
      have hw_Icc : w ∈ Set.Icc (u k) (v k) :=
        ⟨by linarith [hw_ioo.1], hw_ioo.2.le.trans (hxv k).le⟩
      have hw_img : f^[ψ k] w ∈ Set.Icc (f^[ψ k] x - r₀ / 3) (f^[ψ k] x + r₀ / 3) :=
        himg k ▸ Set.mem_image_of_mem (f^[ψ k]) hw_Icc
      have hd_le : |f^[ψ k] w - f^[ψ k] x| ≤ r₀ / 3 :=
        abs_sub_le_iff.mpr ⟨by linarith [hw_img.2], by linarith [hw_img.1]⟩
      have hd_ge : d₀ ≤ |f^[ψ k] w - f^[ψ k] x| :=
        hKV_sep (f^[ψ k] x) (hym_K (ψ k)) (f^[ψ k] w) hw_V
      dsimp [r₀] at hd_le
      linarith
    · push Not at hL_freq
      obtain ⟨N₀, hN₀⟩ := hL_freq
      obtain ⟨w, hw_ioo, hw_U⟩ := hU_dense.inter_open_nonempty (Set.Ioo x (x + ε₀ / 2))
        isOpen_Ioo ⟨x + ε₀ / 4, by linarith, by linarith⟩
      obtain ⟨N_w, hN_w⟩ := hU_enter w hw_U
      obtain ⟨k, hk_ge, hk_dist⟩ := hε₀_freq (max N₀ N_w)
      rw [hdist_eq k] at hk_dist
      have hL_lt : x - u k < ε₀ / 2 := hN₀ k ((le_max_left N₀ N_w).trans hk_ge)
      have hR_ge : ε₀ / 2 ≤ v k - x := by linarith
      have hψ_ge_Nw : N_w ≤ ψ k := ((le_max_right N₀ N_w).trans hk_ge).trans
        (Nat.le_trans (Nat.le_succ k) (hφ_mono.id_le (k + 1)))
      have hw_V : f^[ψ k] w ∈ V := hN_w (ψ k) hψ_ge_Nw
      have hw_Icc : w ∈ Set.Icc (u k) (v k) :=
        ⟨(hux k).le.trans hw_ioo.1.le, by linarith [hw_ioo.2]⟩
      have hw_img : f^[ψ k] w ∈ Set.Icc (f^[ψ k] x - r₀ / 3) (f^[ψ k] x + r₀ / 3) :=
        himg k ▸ Set.mem_image_of_mem (f^[ψ k]) hw_Icc
      have hd_le : |f^[ψ k] w - f^[ψ k] x| ≤ r₀ / 3 :=
        abs_sub_le_iff.mpr ⟨by linarith [hw_img.2], by linarith [hw_img.1]⟩
      have hd_ge : d₀ ≤ |f^[ψ k] w - f^[ψ k] x| :=
        hKV_sep (f^[ψ k] x) (hym_K (ψ k)) (f^[ψ k] w) hw_V
      dsimp [r₀] at hd_le
      linarith
  have hu_tend : Tendsto u atTop (𝓝 x) := by
    have hdiff : Tendsto (fun k ↦ x - u k) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_u_tend
        (fun k ↦ sub_nonneg.mpr (hux k).le) (fun k ↦ by linarith [hxv k])
    simpa using (tendsto_const_nhds (x := x)).sub hdiff
  have hv_tend : Tendsto v atTop (𝓝 x) := by
    have hdiff : Tendsto (fun k ↦ v k - x) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_u_tend
        (fun k ↦ sub_nonneg.mpr (hxv k).le) (fun k ↦ by linarith [hux k])
    simpa using (tendsto_const_nhds (x := x)).add hdiff
  obtain ⟨z₀, hz₀_ioo, hz₀_U⟩ := hU_dense.inter_open_nonempty
    (Set.Ioo (y_star - r₀ / 6) (y_star + r₀ / 6)) isOpen_Ioo
    ⟨y_star, by linarith, by linarith⟩
  obtain ⟨ε_H, hε_H, hball_H⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioo.inter hU_open) z₀ ⟨hz₀_ioo, hz₀_U⟩
  let p : ℝ := z₀ - ε_H / 2
  let q : ℝ := z₀ + ε_H / 2
  have hpq : p < q := by dsimp [p, q]; linarith
  have hH_sub_ball : Set.Icc p q ⊆ Metric.ball z₀ ε_H := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [p] at hz; linarith [hz.1], by dsimp [q] at hz; linarith [hz.2]⟩
  have hH_sub_ioo : Set.Icc p q ⊆ Set.Ioo (y_star - r₀ / 6) (y_star + r₀ / 6) :=
    hH_sub_ball.trans (hball_H.trans Set.inter_subset_left)
  have hH_sub_U : Set.Icc p q ⊆ U :=
    hH_sub_ball.trans (hball_H.trans Set.inter_subset_right)
  let w : ℕ → ℝ := fun k ↦ (u k + v k) / 2
  let δ : ℕ → ℝ := fun k ↦ (v k - u k) / 2
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ half_pos (sub_pos.mpr ((hux k).trans (hxv k)))
  have hball_eq : ∀ k : ℕ, closedBall (w k) (δ k) = Set.Icc (u k) (v k) := fun k ↦ by
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> dsimp [w, δ] <;> ring
  have hδ_tend : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ hδ_pos k)
    simpa using hv_u_tend.div_const 2
  have hdens_seq := hx_dens w δ hδ_tend (Eventually.of_forall fun k ↦ by
    rw [one_mul, hball_eq k]
    exact ⟨(hux k).le, (hxv k).le⟩)
  simp_rw [hball_eq] at hdens_seq
  have hev_ineq : ∀ᶠ k in atTop,
      ENNReal.ofReal (8 * r₀ / 3) *
          (volume (K ∩ Set.Icc (u k) (v k)) / volume (Set.Icc (u k) (v k))) +
        ENNReal.ofReal (q - p) ≤ ENNReal.ofReal (8 * r₀ / 3) := by
    filter_upwards [hu_tend (Ici_mem_nhds hax), hv_tend (Iic_mem_nhds hxb),
      Metric.tendsto_nhds.mp hψ_tend (r₀ / 6) (by positivity)] with k hauk hvkb hy_dist
    have huv_sub_ab : Set.Icc (u k) (v k) ⊆ Set.Icc a b := Set.Icc_subset_Icc hauk hvkb
    have hH_sub_img : Set.Icc p q ⊆ f^[ψ k] '' Set.Icc (u k) (v k) := by
      rw [himg k]
      intro z hz
      have hz_ioo := hH_sub_ioo hz
      rw [Real.dist_eq, abs_lt] at hy_dist
      exact ⟨by linarith [hz_ioo.1], by linarith [hz_ioo.2]⟩
    let E_k : Set ℝ := Set.Icc (u k) (v k) ∩ (f^[ψ k]) ⁻¹' Set.Icc p q
    have himg_Ek : f^[ψ k] '' E_k = Set.Icc p q := by
      dsimp [E_k]
      rw [Set.image_inter_preimage, Set.inter_eq_self_of_subset_right hH_sub_img]
    have hdisj : Disjoint (K ∩ Set.Icc (u k) (v k)) E_k := by
      rw [Set.disjoint_left]
      rintro z ⟨hzK, _⟩ ⟨_, hz_pre⟩
      exact not_mem_U_iterate hU_bwd (ψ k) hzK.2 (hH_sub_U hz_pre)
    have hmeas1 : MeasurableSet (K ∩ Set.Icc (u k) (v k)) := hK_meas.inter measurableSet_Icc
    have hmeas2 : MeasurableSet E_k :=
      measurableSet_Icc.inter (measurableSet_Icc.preimage (hcont_iter (ψ k)).measurable)
    have hsum_vol :
        volume (K ∩ Set.Icc (u k) (v k)) + volume E_k ≤ volume (Set.Icc (u k) (v k)) := by
      rw [← measure_union hdisj hmeas2]
      exact measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_left)
    have hkoebe := (hS_AB k).measure_image_le_of_koebe (hAu k) ((hux k).trans (hxv k)) (hvB k)
      zero_lt_one (hnc_AB k) (hL_sp k) (hR_sp k) (E := E_k) Set.inter_subset_left
    rw [himg_Ek, himg k] at hkoebe
    simp_rw [Real.volume_Icc] at hkoebe
    rw [show (f^[ψ k] x + r₀ / 3) - (f^[ψ k] x - r₀ / 3) = 2 * r₀ / 3 by ring,
      show ((1 + 1 : ℝ) / 1) ^ 2 = 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) * (2 * r₀ / 3) = 8 * r₀ / 3 by ring] at hkoebe
    set I_k := Set.Icc (u k) (v k)
    set ρ_k := volume (K ∩ I_k) / volume I_k
    have huv_lt : u k < v k := (hux k).trans (hxv k)
    have hvol_eq : volume I_k = ENNReal.ofReal (v k - u k) := Real.volume_Icc
    have hvol_ne0 : volume I_k ≠ 0 := by
      rw [hvol_eq]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv_lt)).ne'
    have hvol_netop : volume I_k ≠ ⊤ := by
      rw [hvol_eq]
      exact ENNReal.ofReal_ne_top
    have hdiv_mul : ρ_k * volume I_k = volume (K ∩ I_k) :=
      ENNReal.div_mul_cancel hvol_ne0 hvol_netop
    have hmul_le : (ENNReal.ofReal (8 * r₀ / 3) * ρ_k + ENNReal.ofReal (q - p)) * volume I_k ≤
        ENNReal.ofReal (8 * r₀ / 3) * volume I_k := by
      calc (ENNReal.ofReal (8 * r₀ / 3) * ρ_k + ENNReal.ofReal (q - p)) * volume I_k
          = ENNReal.ofReal (8 * r₀ / 3) * (ρ_k * volume I_k) +
              ENNReal.ofReal (q - p) * volume I_k := by ring
        _ = ENNReal.ofReal (8 * r₀ / 3) * volume (K ∩ I_k) +
              ENNReal.ofReal (q - p) * volume I_k := by rw [hdiv_mul]
        _ ≤ ENNReal.ofReal (8 * r₀ / 3) * volume (K ∩ I_k) +
              ENNReal.ofReal (8 * r₀ / 3) * volume E_k :=
              add_le_add le_rfl (by simpa only [← hvol_eq] using hkoebe)
        _ = ENNReal.ofReal (8 * r₀ / 3) * (volume (K ∩ I_k) + volume E_k) := by ring
        _ ≤ ENNReal.ofReal (8 * r₀ / 3) * volume I_k :=
              mul_le_mul_of_nonneg_left hsum_vol bot_le
    exact (ENNReal.mul_le_mul_iff_left hvol_ne0 hvol_netop).mp hmul_le
  have htend_lhs : Tendsto
      (fun k ↦ ENNReal.ofReal (8 * r₀ / 3) *
        (volume (K ∩ Set.Icc (u k) (v k)) / volume (Set.Icc (u k) (v k))) +
        ENNReal.ofReal (q - p))
      atTop (𝓝 (ENNReal.ofReal (8 * r₀ / 3) * 1 + ENNReal.ofReal (q - p))) :=
    (ENNReal.Tendsto.const_mul hdens_seq (Or.inr ENNReal.ofReal_ne_top)).add_const _
  have hlim_le := le_of_tendsto htend_lhs hev_ineq
  rw [mul_one, ← ENNReal.ofReal_add (by positivity) (sub_pos.mpr hpq).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlim_le
  linarith

/-- **Global Lebesgue nullity of attracting basin complements**: if $f : \mathbb{R} \to \mathbb{R}$
has negative Schwarzian on $\mathbb{R}$ and bounded displacement $|f(x) - x| \le M$, and
$U \subseteq \mathbb{R}$ is a forward- and backward-invariant open basin containing all critical
points of $f$ whose orbits enter an open set $V$ strictly separated from $[a, b] \setminus U$ and
all forward critical orbits, then $\mathbb{R} \setminus U$ has Lebesgue measure zero. -/
theorem HasNegSchwarzianOn.measure_compl_basin_eq_zero
    {f : ℝ → ℝ} {a b M d₀ : ℝ} {U V : Set ℝ}
    (hf : HasNegSchwarzianOn f Set.univ)
    (hbdd : ∀ x : ℝ, |f x - x| ≤ M)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hleft : ∀ x ≤ a, x < f x ∧ f x ≤ b) (hright : ∀ x ≥ b, a ≤ f x ∧ f x < x)
    (hU_open : IsOpen U) (hU_fwd : Set.MapsTo f U U) (hU_bwd : f ⁻¹' U ⊆ U)
    (hcrit_U : ∀ c : ℝ, deriv f c = 0 → c ∈ U)
    (hd₀ : 0 < d₀)
    (hU_enter : ∀ w ∈ U, ∃ N : ℕ, ∀ m ≥ N, f^[m] w ∈ V)
    (hKV_sep : ∀ y ∈ Set.Icc a b \ U, ∀ v ∈ V, d₀ ≤ |v - y|)
    (hKcrit_sep : ∀ y ∈ Set.Icc a b \ U, ∀ c : ℝ, deriv f c = 0 →
      ∀ m : ℕ, 1 ≤ m → d₀ ≤ |f^[m] c - y|) :
    volume Uᶜ = 0 := by
  let K : Set ℝ := Set.Icc a b \ U
  have hK_null : volume K = 0 := hf.measure_repeller_eq_zero hbdd hmaps hleft hright hU_open
    hU_bwd hcrit_U hd₀ hU_enter hKV_sep hKcrit_sep
  have hcont_f : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_f : ∀ x, DifferentiableAt ℝ f x :=
    fun x ↦ (hf.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hcover : Uᶜ ⊆ ⋃ N : ℕ, (f^[N]) ⁻¹' K := by
    intro x hx
    rw [Set.mem_compl_iff] at hx
    obtain ⟨N, hN⟩ := orbit_enters_Icc hcont_f hmaps hleft hright x
    exact Set.mem_iUnion.mpr ⟨N, hN N le_rfl, not_mem_U_iterate hU_bwd N hx⟩
  have hpre_null : ∀ N : ℕ, volume ((f^[N]) ⁻¹' K) = 0 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hK_null
    · have hN_iter := hf.iterate (Set.mapsTo_univ _ _) hN
      have hC1_N : ContDiff ℝ 1 (f^[N]) :=
        contDiff_iff_contDiffAt.mpr fun x ↦
          (hN_iter.contDiffAt (Set.mem_univ x)).of_le (by norm_num)
      have hnc_pre : ∀ x ∈ (f^[N]) ⁻¹' K, deriv (f^[N]) x ≠ 0 := fun x hx hcd ↦ by
        obtain ⟨j, hj, hfc⟩ := iterate_crit_back hdiff_f N x hcd
        have hmem_U : f^[N] x ∈ U := by
          rw [show N = (N - j) + j by omega, Function.iterate_add_apply]
          exact hU_fwd.iterate (N - j) (hcrit_U (f^[j] x) hfc)
        exact hx.2 hmem_U
      let I := {p : ℚ × ℚ //
        (p.1 : ℝ) ≤ p.2 ∧ ∀ y ∈ Set.Icc (p.1 : ℝ) p.2, deriv (f^[N]) y ≠ 0}
      have hcov_N : (f^[N]) ⁻¹' K ⊆ ⋃ p : I, (f^[N]) ⁻¹' K ∩ Set.Icc (p.val.1 : ℝ) p.val.2 := by
        intro x hx
        refine Set.mem_iUnion.mpr ?_
        have hopen : IsOpen {y : ℝ | deriv (f^[N]) y ≠ 0} :=
          isOpen_ne.preimage (hC1_N.continuous_deriv le_rfl)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x (hnc_pre x hx)
        obtain ⟨p, _, hxp⟩ := exists_rat_btwn (sub_lt_self x hε)
        obtain ⟨q, hxq, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
        have hpq : (p : ℝ) ≤ q := (hxp.trans hxq).le
        have hsub_ball : Set.Icc (p : ℝ) q ⊆ Metric.ball x ε := fun y hy ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hnc : ∀ y ∈ Set.Icc (p : ℝ) q, deriv (f^[N]) y ≠ 0 :=
          fun y hy ↦ hball (hsub_ball hy)
        exact ⟨⟨(p, q), hpq, hnc⟩, hx, hxp.le, hxq.le⟩
      have hB_null : ∀ p : I, volume ((f^[N]) ⁻¹' K ∩ Set.Icc (p.val.1 : ℝ) p.val.2) = 0 :=
        fun p ↦ measure_preimage_inter_Icc_eq_zero hC1_N p.property.1 p.property.2 hK_null
      exact measure_mono_null hcov_N (measure_iUnion_null hB_null)
  exact measure_mono_null hcover (measure_iUnion_null hpre_null)

end RepellerMeasureZero

end Dynamics
