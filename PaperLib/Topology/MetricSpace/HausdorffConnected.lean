/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Connectedness of Hausdorff Limits and Isometry Invariance

This module establishes isometry invariance for the Pompeiu--Hausdorff distance and extended
distance (including unit-modulus rotations in `ℂ`), proves that nonempty compact limits of
connected subsets in the Hausdorff topology remain connected, and supplies positive and negative
boundary witnesses on `ℝ`, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Metric.hausdorffEDist_image_isometry`, `Metric.hausdorffDist_image_isometry`: invariance of
  `Metric.hausdorffEDist` and `Metric.hausdorffDist` under arbitrary isometries.
* `Metric.hausdorffDist_smul_circle`: invariance of `Metric.hausdorffDist` on `ℂ` under
  multiplication by unit-modulus scalars `ζ : ℂ` with `‖ζ‖ = 1`.
* `Metric.isConnected_of_tendsto_hausdorffEDist`: a nonempty compact set `L` that is the
  `Metric.hausdorffEDist` limit of connected sets `K n` in a pseudo-emetric space is connected.
* `Metric.isConnected_of_tendsto_hausdorffDist`: real Hausdorff distance version requiring
  `Bornology.IsBounded (K n)` to rule out infinite-edistance truncation `ENNReal.toReal ⊤ = 0`.
* `Metric.isConnected_Icc_zero_one_witness`,
  `Metric.not_isConnected_of_unbounded_hausdorffDist_witness`: positive convergence witness and
  negative unbounded-sequence boundary witness on `ℝ`.

## References

* Gerald Beer, *Topologies on Closed and Closed Convex Sets*, Mathematics and Its Applications,
  Kluwer Academic Publishers, 1993, doi:10.1007/978-94-015-8149-3.
* A. R. Mirotin, *On the spectra of multidimensional normal discrete Hausdorff operators*,
  arXiv:2307.03271 (2023) (source licensed under CC BY 4.0).

## Tags

Hausdorff distance, connected set, continuum, isometry invariance
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Metric

section IsometryInvariance

/-- Invariance of `Metric.hausdorffEDist` under isometries between pseudo-emetric spaces. -/
theorem hausdorffEDist_image_isometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (C D : Set X) :
    hausdorffEDist (f '' C) (f '' D) = hausdorffEDist C D :=
  hausdorffEDist_image hf

/-- Invariance of `Metric.hausdorffDist` under isometries between pseudo-metric spaces. -/
theorem hausdorffDist_image_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (C D : Set X) :
    hausdorffDist (f '' C) (f '' D) = hausdorffDist C D :=
  hausdorffDist_image hf

private lemma isometry_mul_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Isometry (fun z : ℂ ↦ ζ * z) :=
  Isometry.of_dist_eq fun z w ↦ by
    rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, Complex.norm_mul, hζ, one_mul]

/-- Multiplication by a complex scalar `ζ` with `‖ζ‖ = 1` preserves `Metric.hausdorffDist` on
subsets of `ℂ`. -/
theorem hausdorffDist_smul_circle {ζ : ℂ} (hζ : ‖ζ‖ = 1) (C D : Set ℂ) :
    hausdorffDist ((fun z ↦ ζ * z) '' C) ((fun z ↦ ζ * z) '' D) = hausdorffDist C D :=
  hausdorffDist_image_isometry (isometry_mul_circle hζ) C D

end IsometryInvariance

section HausdorffLimitConnectedness

/-- A nonempty compact subset `L` that is the `Metric.hausdorffEDist` limit of a sequence of
connected sets `K n` in a pseudo-emetric space is connected. -/
theorem isConnected_of_tendsto_hausdorffEDist {X : Type*} [PseudoEMetricSpace X]
    {K : ℕ → Set X} {L : Set X} (hK : ∀ n, IsConnected (K n))
    (hL_cpt : IsCompact L) (hL_ne : L.Nonempty)
    (htend : Tendsto (fun n ↦ hausdorffEDist (K n) L) atTop (𝓝 0)) :
    IsConnected L := by
  -- Step 1: Assume a closed separation `A, B` of `L` with both pieces nonempty.
  refine ⟨hL_ne, isPreconnected_iff_subset_of_disjoint_closed.mpr fun A B hA hB hcov hAB ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hnotA, hnotB⟩ := hnot
  have hA'_ne : (L ∩ A).Nonempty := by
    obtain ⟨a, haL, haB⟩ := not_subset.mp hnotB
    exact ⟨a, haL, (hcov haL).resolve_right haB⟩
  have hB'_ne : (L ∩ B).Nonempty := by
    obtain ⟨b, hbL, hbA⟩ := not_subset.mp hnotA
    exact ⟨b, hbL, (hcov hbL).resolve_left hbA⟩
  have hdisj_AB : Disjoint (L ∩ A) B :=
    disjoint_left.mpr fun _ hxA hxB ↦ hAB.subset ⟨hxA.1, hxA.2, hxB⟩
  -- Step 2: Separate the compact piece `L ∩ A` from the closed set `B` by `r > 0`, and pick `n`
  -- with `hausdorffEDist (K n) L < δ := r / 3`.
  obtain ⟨r, hr_pos, hr_dist⟩ := exists_pos_forall_lt_edist (hL_cpt.inter_right hA) hB hdisj_AB
  set δ : ℝ := (r : ℝ) / 3
  have hδ_pos : 0 < δ := by positivity
  have hofReal_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ_pos
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hofReal_pos)).exists
  -- Step 3: Show the open `δ`-thickenings of `L ∩ A` and `L ∩ B` disconnect `K n`.
  let U : Set X := thickening δ (L ∩ A)
  let V : Set X := thickening δ (L ∩ B)
  have hK_cov : K n ⊆ U ∪ V := fun x hxK ↦ by
    obtain ⟨z, hzL, hxz⟩ := exists_edist_lt_of_hausdorffEDist_lt hxK hn
    rcases hcov hzL with hzA | hzB
    · exact Or.inl ((mem_thickening_iff_exists_edist_lt _ _).mpr ⟨z, ⟨hzL, hzA⟩, hxz⟩)
    · exact Or.inr ((mem_thickening_iff_exists_edist_lt _ _).mpr ⟨z, ⟨hzL, hzB⟩, hxz⟩)
  have hUV_disj : Disjoint U V := disjoint_left.mpr fun x hxU hxV ↦ by
    obtain ⟨a, ha, hxa⟩ := (mem_thickening_iff_exists_edist_lt _ _).mp hxU
    obtain ⟨b, hb, hxb⟩ := (mem_thickening_iff_exists_edist_lt _ _).mp hxV
    have hlt : edist a b < (r : ℝ≥0∞) := calc
      edist a b ≤ edist a x + edist x b := edist_triangle a x b
      _ = edist x a + edist x b := by rw [edist_comm a x]
      _ < ENNReal.ofReal δ + ENNReal.ofReal δ := ENNReal.add_lt_add hxa hxb
      _ = ENNReal.ofReal (δ + δ) := (ENNReal.ofReal_add hδ_pos.le hδ_pos.le).symm
      _ ≤ (r : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by dsimp [δ]; linarith [NNReal.coe_pos.mpr hr_pos])
    exact absurd hlt (not_lt_of_ge (hr_dist a ha b hb.2).le)
  have hn' : hausdorffEDist L (K n) < ENNReal.ofReal δ := by
    rwa [hausdorffEDist_comm]
  have hK_inter : ∀ {S : Set X}, S ⊆ L → S.Nonempty → (K n ∩ thickening δ S).Nonempty := by
    intro S hSL ⟨s, hs⟩
    obtain ⟨x, hxK, hsx⟩ := exists_edist_lt_of_hausdorffEDist_lt (hSL hs) hn'
    rw [edist_comm] at hsx
    exact ⟨x, hxK, (mem_thickening_iff_exists_edist_lt _ _).mpr ⟨s, hs, hsx⟩⟩
  have hKU : (K n ∩ U).Nonempty := hK_inter inter_subset_left hA'_ne
  have hKV : (K n ∩ V).Nonempty := hK_inter inter_subset_left hB'_ne
  obtain ⟨z, _, hzU, hzV⟩ :=
    (hK n).isPreconnected U V isOpen_thickening isOpen_thickening hK_cov hKU hKV
  exact disjoint_left.mp hUV_disj hzU hzV

/-- A nonempty compact subset `L` that is the `Metric.hausdorffDist` limit of a sequence of
bounded connected sets `K n` in a pseudo-metric space is connected. -/
theorem isConnected_of_tendsto_hausdorffDist {X : Type*} [PseudoMetricSpace X]
    {K : ℕ → Set X} {L : Set X} (hK_bdd : ∀ n, Bornology.IsBounded (K n))
    (hK : ∀ n, IsConnected (K n)) (hL_cpt : IsCompact L) (hL_ne : L.Nonempty)
    (htend : Tendsto (fun n ↦ hausdorffDist (K n) L) atTop (𝓝 0)) :
    IsConnected L := by
  have heq : (fun n ↦ hausdorffEDist (K n) L) = fun n ↦ ENNReal.ofReal (hausdorffDist (K n) L) := by
    ext n
    have hfin : hausdorffEDist (K n) L ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (hK n).nonempty hL_ne (hK_bdd n)
        hL_cpt.isBounded
    exact (ENNReal.ofReal_toReal hfin).symm
  refine isConnected_of_tendsto_hausdorffEDist hK hL_cpt hL_ne ?_
  rw [heq]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend

end HausdorffLimitConnectedness

section Witnesses

/-- Positive witness on `ℝ`: the compact intervals `[0, 1 + 1 / (n + 1)]` are bounded and
connected and converge in `Metric.hausdorffDist` to `[0, 1]`, which is connected. -/
theorem isConnected_Icc_zero_one_witness :
    (∀ n : ℕ, Bornology.IsBounded (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1)))) ∧
      (∀ n : ℕ, IsConnected (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1)))) ∧
      IsCompact (Icc (0 : ℝ) 1) ∧
      (Icc (0 : ℝ) 1).Nonempty ∧
      Tendsto (fun n : ℕ ↦
        hausdorffDist (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) (Icc (0 : ℝ) 1)) atTop (𝓝 0) ∧
      IsConnected (Icc (0 : ℝ) 1) := by
  have hbdd : ∀ n : ℕ, Bornology.IsBounded (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) := fun _ ↦
    isBounded_Icc _ _
  have hconn : ∀ n : ℕ, IsConnected (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) := fun n ↦
    isConnected_Icc (by positivity)
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have hbound : ∀ n : ℕ,
      hausdorffDist (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) (Icc (0 : ℝ) 1) ≤
        1 / ((n : ℝ) + 1) := fun n ↦ by
    refine hausdorffDist_le_of_infDist (by positivity) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · rcases le_or_gt x 1 with hx1 | hx1
      · exact (infDist_zero_of_mem (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1, hx1⟩)).le.trans
          (by positivity)
      · refine (infDist_le_dist_of_mem
          (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)).trans ?_
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx1)]
        linarith [hx.2]
    · have hyK : y ∈ Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1)) :=
        ⟨hy.1, hy.2.trans (le_add_of_nonneg_right (by positivity))⟩
      exact (infDist_zero_of_mem hyK).le.trans (by positivity)
  have htend : Tendsto (fun n : ℕ ↦
      hausdorffDist (Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))) (Icc (0 : ℝ) 1)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hausdorffDist_nonneg) hbound tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨hbdd, hconn, isCompact_Icc, hne, htend,
    isConnected_of_tendsto_hausdorffDist hbdd hconn isCompact_Icc hne htend⟩

/-- Negative boundary witness on `ℝ`: dropping boundedness allows the constant unbounded connected
sequence `Set.Ici 0` and the disconnected compact nonempty set `{0, 2}`, which satisfy
`Metric.hausdorffDist (Set.Ici 0) {0, 2} = 0` via the `ENNReal.toReal ⊤ = 0` convention while
`Metric.hausdorffEDist (Set.Ici 0) {0, 2} = ⊤`. -/
theorem not_isConnected_of_unbounded_hausdorffDist_witness :
    (∀ _ : ℕ, IsConnected (Ici (0 : ℝ))) ∧
      ¬ Bornology.IsBounded (Ici (0 : ℝ)) ∧
      IsCompact ({(0 : ℝ), 2} : Set ℝ) ∧
      ({(0 : ℝ), 2} : Set ℝ).Nonempty ∧
      hausdorffEDist (Ici (0 : ℝ)) {(0 : ℝ), 2} = ⊤ ∧
      hausdorffDist (Ici (0 : ℝ)) {(0 : ℝ), 2} = 0 ∧
      Tendsto (fun _ : ℕ ↦ hausdorffDist (Ici (0 : ℝ)) {(0 : ℝ), 2}) atTop (𝓝 0) ∧
      ¬ IsConnected ({(0 : ℝ), 2} : Set ℝ) := by
  have hIci_conn : ∀ _ : ℕ, IsConnected (Ici (0 : ℝ)) := fun _ ↦ isConnected_Ici
  have hIci_unbdd : ¬ Bornology.IsBounded (Ici (0 : ℝ)) := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hle : dist (n : ℝ) 0 ≤ R := mem_closedBall.mp (hR (Nat.cast_nonneg n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hle
    linarith
  have hL_cpt : IsCompact ({(0 : ℝ), 2} : Set ℝ) := isCompact_singleton.insert 0
  have hL_ne : ({(0 : ℝ), 2} : Set ℝ).Nonempty := ⟨0, Or.inl rfl⟩
  have hedist_top : hausdorffEDist (Ici (0 : ℝ)) {(0 : ℝ), 2} = ⊤ := by
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_gt (hausdorffDist (Ici (0 : ℝ)) {(0 : ℝ), 2})
    have hlt : hausdorffEDist (Ici (0 : ℝ)) {(0 : ℝ), 2} < (N : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (hausdorffDist_nonneg.trans_lt hN)).mpr hN
    have hmem : (N : ℝ) + 2 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by positivity)
    have hle : (N : ℝ≥0∞) ≤ infEDist ((N : ℝ) + 2) {(0 : ℝ), 2} := by
      refine le_infEDist.mpr ?_
      rintro y (rfl | rfl) <;> rw [edist_dist, ← ENNReal.ofReal_natCast] <;>
        refine ENNReal.ofReal_le_ofReal ?_ <;> rw [Real.dist_eq]
      · rw [sub_zero, abs_of_nonneg (add_nonneg (Nat.cast_nonneg N) (by norm_num))]; linarith
      · rw [show (N : ℝ) + 2 - 2 = (N : ℝ) by ring, abs_of_nonneg (Nat.cast_nonneg N)]
    exact absurd ((hle.trans (infEDist_le_hausdorffEDist_of_mem hmem)).trans_lt hlt) (lt_irrefl _)
  have hdist_zero : hausdorffDist (Ici (0 : ℝ)) {(0 : ℝ), 2} = 0 := by
    rw [hausdorffDist, hedist_top, ENNReal.toReal_top]
  have hnot_conn : ¬ IsConnected ({(0 : ℝ), 2} : Set ℝ) := by
    intro hc
    obtain ⟨z, _, hz1, hz2⟩ := hc.isPreconnected (Iio (1 : ℝ)) (Ioi (1 : ℝ)) isOpen_Iio isOpen_Ioi
      (fun x hx ↦ by rcases hx with rfl | rfl <;> [left; right] <;> norm_num)
      ⟨0, Or.inl rfl, by norm_num⟩ ⟨2, Or.inr rfl, by norm_num⟩
    exact absurd (hz2.trans hz1) (lt_irrefl 1)
  refine ⟨hIci_conn, hIci_unbdd, hL_cpt, hL_ne, hedist_top, hdist_zero, ?_, hnot_conn⟩
  simp only [hdist_zero, tendsto_const_nhds]

end Witnesses

end Metric
