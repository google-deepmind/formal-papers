/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.GraphDimension.Basic

/-!
# Hölder and Oscillation Graph Dimension Bounds

This module proves quantitative box-counting dimension bounds for function graphs on compact
intervals `[a, b]`: upper box-counting dimension bounds `1 + M * (1 - σ)` for `σ`-Hölder functions
into `EuclideanSpace ℝ (Fin M)` and `2 - σ` for real-valued `σ`-Hölder functions, together with
Falconer's oscillation lower bound `2 - σ ≤ Metric.lowerBoxDim (graphOn f (Icc a b))` for
continuous real-valued functions. All results are proved unconditionally under standard Lean
axioms.

## Main results

* `MeasureTheory.upperBoxDim_graphOn_Icc_le_of_holderOnWith_euclidean`: upper box-counting
  dimension bound `1 + M * (1 - σ)` for `σ`-Hölder maps into `EuclideanSpace ℝ (Fin M)`.
* `MeasureTheory.upperBoxDim_graphOn_Icc_le_of_holderOnWith`: upper box-counting dimension bound
  `2 - σ` for real-valued `σ`-Hölder functions.
* `MeasureTheory.lowerBoxDim_graphOn_Icc_ge_of_oscillation`: Falconer's oscillation lower bound
  `2 - σ ≤ Metric.lowerBoxDim (graphOn f (Icc a b))`.

## References

* K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, 2014, ISBN 978-1-119-94239-9, Proposition 11.1.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, `doi:10.1017/CBO9780511623813`, ISBN 0-521-46576-1.
* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

section HolderAndOscillation

private lemma coveringNumber_le_of_finset_cover {Z : Type*} [PseudoMetricSpace Z]
    {A : Set Z} {ε : ℝ≥0} {D : Finset Z} (hDA : (D : Set Z) ⊆ A)
    (hcov : A ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ)) :
    Metric.coveringNumber ε A ≤ D.card :=
  ((Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ hx ↦ by
    simpa using hcov hx).coveringNumber_le_encard hDA).trans_eq
    (Set.encard_coe_eq_coe_finsetCard D)

private lemma norm_euclideanSpace_le_sum_abs {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    ‖v‖ ≤ ∑ j : Fin M, |v j| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ j : Fin M, |v j|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin M, ‖v j‖ ^ 2 ≤ ∑ j : Fin M, (∑ k : Fin M, |v k|) * |v j| :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs, sq]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j))
              (abs_nonneg (v j))
      _ = (∑ j : Fin M, |v j|) ^ 2 := by rw [← Finset.mul_sum, sq]
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma isCover_graphOn_strip_euclidean {M : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin M))
    {u v : ℝ} (S : Set ℝ) (hS_sub : S ⊆ Icc u v) {y₀ : EuclideanSpace ℝ (Fin M)} {R ε : ℝ}
    (huv : v - u ≤ ε) (hε : 0 < ε) (hfR : ∀ t ∈ S, ∀ j : Fin M, |f t j - y₀ j| ≤ R) :
    ∃ D : Finset (ℝ × EuclideanSpace ℝ (Fin M)),
      (D : Set (ℝ × EuclideanSpace ℝ (Fin M))) ⊆ graphOn f S ∧
      graphOn f S ⊆ ⋃ d ∈ D, Metric.closedBall d ε ∧
      D.card ≤ (⌊2 * R / (ε / ((M : ℝ) + 1))⌋₊ + 1) ^ M := by
  classical
  let δ : ℝ := ε / ((M : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let m : ℕ := ⌊2 * R / δ⌋₊ + 1
  let bin : (Fin M → Fin m) → Set ℝ := fun c ↦
    {t ∈ S | ∀ j : Fin M,
      y₀ j - R + (c j : ℝ) * δ ≤ f t j ∧ f t j ≤ y₀ j - R + ((c j : ℝ) + 1) * δ}
  let picks : Finset (Fin M → Fin m) :=
    (Finset.univ : Finset (Fin M → Fin m)).filter fun c ↦ (bin c).Nonempty
  choose pick hpick using fun (c : picks) ↦ (Finset.mem_filter.mp c.property).2
  let D : Finset (ℝ × EuclideanSpace ℝ (Fin M)) := picks.attach.image fun c ↦ (pick c, f (pick c))
  refine ⟨D, fun q hq ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨c, _, rfl⟩
    exact ⟨pick c, (hpick c).1, rfl⟩
  · rw [mem_graphOn] at hp
    rcases hp with ⟨htS, hfp⟩
    have hp_eq : p = (p.1, f p.1) := Prod.ext rfl hfp.symm
    rw [hp_eq]
    have hc : ∀ j : Fin M, ∃ cj : Fin m,
        y₀ j - R + (cj : ℝ) * δ ≤ f p.1 j ∧ f p.1 j ≤ y₀ j - R + ((cj : ℝ) + 1) * δ := fun j ↦ by
      have hj := abs_le.mp (hfR p.1 htS j)
      let k : ℕ := ⌊(f p.1 j - (y₀ j - R)) / δ⌋₊
      have hk_le :=
        Nat.floor_le (div_nonneg (by linarith [hj.1]) hδ.le : 0 ≤ (f p.1 j - (y₀ j - R)) / δ)
      have hk_lt := Nat.lt_floor_add_one ((f p.1 j - (y₀ j - R)) / δ)
      refine ⟨⟨k, Nat.lt_succ_of_le (Nat.le_floor (hk_le.trans
        (div_le_div_of_nonneg_right (by linarith [hj.2]) hδ.le)))⟩,
        by dsimp only; linarith [(le_div_iff₀ hδ).mp hk_le],
        by dsimp only; linarith [(div_lt_iff₀ hδ).mp hk_lt]⟩
    choose c hc using hc
    have hc_mem : c ∈ picks := Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨p.1, htS, hc⟩⟩
    refine mem_iUnion₂.mpr ⟨(pick ⟨c, hc_mem⟩, f (pick ⟨c, hc_mem⟩)),
      Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨c, hc_mem⟩), ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · have ht1 := hS_sub htS
      have ht2 := hS_sub (hpick ⟨c, hc_mem⟩).1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2, huv]
    · rw [dist_eq_norm]
      calc ‖f p.1 - f (pick ⟨c, hc_mem⟩)‖ ≤ ∑ j : Fin M, |f p.1 j - f (pick ⟨c, hc_mem⟩) j| :=
            norm_euclideanSpace_le_sum_abs _
        _ ≤ ∑ _j : Fin M, δ := Finset.sum_le_sum fun j _ ↦ by
            have hcj := hc j
            have hpk := (hpick ⟨c, hc_mem⟩).2 j
            rw [abs_le]
            constructor <;> linarith [hcj.1, hcj.2, hpk.1, hpk.2]
        _ = (M : ℝ) * δ := by simp
        _ ≤ ε := by
            dsimp only [δ]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) ≤ (M : ℝ) + 1)
              hε.le).trans_eq (mul_comm _ _)
  · calc D.card ≤ picks.attach.card := Finset.card_image_le
      _ = picks.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (Fin M → Fin m)).card := Finset.card_filter_le _ _
      _ = m ^ M := by simp

/-- Upper box-counting dimension bound for graphs of $\sigma$-Hölder functions into
`EuclideanSpace ℝ (Fin M)`. -/
theorem upperBoxDim_graphOn_Icc_le_of_holderOnWith_euclidean {M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin M)} {a b : ℝ} {C σ : ℝ≥0} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hf : HolderOnWith C σ f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (1 + (M : ℝ) * (1 - (σ : ℝ))) := by
  -- Step 1: Handle the degenerate interval `b ≤ a`.
  rcases le_or_gt b a with hba | hab
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · rw [Set.Icc_self, Set.graphOn_singleton, Metric.upperBoxDim_singleton]
      exact zero_le
    · rw [Set.Icc_eq_empty_of_lt hlt, Set.graphOn_empty, Metric.upperBoxDim_empty]
      exact zero_le
  -- Step 2: Reduce to `Metric.HasBoxScaling` and verify boundedness of the graph.
  let s_real : ℝ := 1 + (M : ℝ) * (1 - (σ : ℝ))
  have hs_nonneg : 0 ≤ s_real := by
    have : 0 ≤ 1 - (σ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hσ1)
    positivity
  let s : ℝ≥0 := Real.toNNReal s_real
  let K_real : ℝ := ((b - a) + 1) * (2 * (C : ℝ) * ((M : ℝ) + 1) + 1) ^ M
  let K : ℝ≥0 := Real.toNNReal K_real
  have hbdd : Bornology.IsBounded (graphOn f (Icc a b)) := by
    refine Metric.isBounded_iff.mpr ⟨max (b - a) (C * (b - a) ^ (σ : ℝ)), fun p hp q hq ↦ ?_⟩
    rw [mem_graphOn] at hp hq
    rw [Prod.dist_eq]
    have hpq1 : dist p.1 q.1 ≤ b - a := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    refine max_le (hpq1.trans (le_max_left _ _)) ?_
    rw [← hp.2, ← hq.2]
    exact (hf.dist_le_of_le hp.1 hq.1 hpq1).trans (le_max_right _ _)
  suffices hbox : Metric.HasBoxScaling K s (graphOn f (Icc a b)) by
    simpa [s, Real.coe_toNNReal s_real hs_nonneg, s_real, ENNReal.ofReal_coe_nnreal] using
      (Metric.upperBoxDim_le_of_hasBoxScaling hbox).trans_eq ENNReal.ofReal_coe_nnreal.symm
  -- Step 3: Cover each vertical strip of width `ε` and form their finite union `D`.
  refine ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩
  have hε_pos : (0 : ℝ) < ε := hε0
  have hε_le1 : (ε : ℝ) ≤ 1 := hε1
  let N : ℕ := ⌊(b - a) / (ε : ℝ)⌋₊ + 1
  have hstrip : ∀ k : ℕ, ∃ D : Finset (ℝ × EuclideanSpace ℝ (Fin M)),
      (D : Set (ℝ × EuclideanSpace ℝ (Fin M))) ⊆
        graphOn f (Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)) ∧
      graphOn f (Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)) ⊆
        ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) ∧
      D.card ≤ (⌊2 * ((C : ℝ) * (ε : ℝ) ^ (σ : ℝ)) / ((ε : ℝ) / ((M : ℝ) + 1))⌋₊ + 1) ^ M := by
    intro k
    let S : Set ℝ := Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)
    rcases S.eq_empty_or_nonempty with hS | ⟨t₀, ht₀⟩
    · exact ⟨∅, by simp [S, hS], by simp [S, hS], by positivity⟩
    · refine isCover_graphOn_strip_euclidean f S inter_subset_right (y₀ := f t₀)
        (by linarith) hε_pos fun t ht j ↦ ?_
      have hdist_t : dist t t₀ ≤ (ε : ℝ) := by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [ht.2.1, ht.2.2, ht₀.2.1, ht₀.2.2]
      have hcoord : |f t j - f t₀ j| ≤ dist (f t) (f t₀) := by
        simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (f t - f t₀) j
      have hholder : dist (f t) (f t₀) ≤ (C : ℝ) * (ε : ℝ) ^ (σ : ℝ) :=
        (hf.dist_le ht.1 ht₀.1).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hdist_t (NNReal.coe_pos.mpr hσ0).le) C.coe_nonneg)
      exact hcoord.trans hholder
  choose Dk hDk_sub hDk_cov hDk_card using hstrip
  classical
  let D : Finset (ℝ × EuclideanSpace ℝ (Fin M)) := (Finset.range N).biUnion Dk
  have hDA : (D : Set (ℝ × EuclideanSpace ℝ (Fin M))) ⊆ graphOn f (Icc a b) := fun p hp ↦ by
    simp only [D, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_range, mem_iUnion] at hp
    rcases hp with ⟨k, _, hpk⟩
    exact graphOn_mono f inter_subset_left (hDk_sub k hpk)
  have hD_cov : graphOn f (Icc a b) ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) := by
    rintro p hp
    rw [mem_graphOn] at hp
    let k : ℕ := ⌊(p.1 - a) / (ε : ℝ)⌋₊
    have hk_lt : k < N := Nat.lt_succ_of_le (Nat.le_floor
      ((Nat.floor_le (div_nonneg (sub_nonneg.mpr hp.1.1) hε_pos.le)).trans
        (div_le_div_of_nonneg_right (sub_le_sub_right hp.1.2 a) hε_pos.le)))
    have hpk_mem : p ∈ graphOn f (Icc a b ∩ Icc (a + k * ε) (a + (k + 1) * ε)) := by
      rw [mem_graphOn]
      refine ⟨⟨hp.1, ?_, ?_⟩, hp.2⟩
      · have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hp.1.1) hε_pos.le)
        linarith [(le_div_iff₀ hε_pos).mp hfl]
      · linarith [(div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one ((p.1 - a) / (ε : ℝ)))]
    rcases mem_iUnion₂.mp (hDk_cov k hpk_mem) with ⟨d, hd, hpd⟩
    exact mem_iUnion₂.mpr ⟨d, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, hd⟩, hpd⟩
  -- Step 4: Bound `D.card` by `K * ε⁻¹ ^ (1 + M * (1 - σ))`.
  have hcard_le : (D.card : ℝ) ≤ K_real * (ε : ℝ)⁻¹ ^ s_real := by
    have hinv1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := one_le_inv₀ hε_pos |>.mpr hε_le1
    have hN_le : (N : ℝ) ≤ ((b - a) + 1) * (ε : ℝ)⁻¹ := by
      have h1 : (⌊(b - a) / (ε : ℝ)⌋₊ : ℝ) ≤ (b - a) * (ε : ℝ)⁻¹ :=
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab.le) hε_pos.le)).trans_eq (div_eq_mul_inv _ _)
      dsimp only [N]
      push_cast
      linarith only [h1, hinv1]
    have hpow_eq : (ε : ℝ) ^ (σ : ℝ) / (ε : ℝ) = (ε : ℝ)⁻¹ ^ (1 - (σ : ℝ)) := by
      rw [Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le, neg_sub,
        Real.rpow_sub hε_pos, Real.rpow_one]
    have hfrac0 : 2 * ((C : ℝ) * (ε : ℝ) ^ (σ : ℝ)) / ((ε : ℝ) / ((M : ℝ) + 1)) =
        2 * (C : ℝ) * ((M : ℝ) + 1) * ((ε : ℝ) ^ (σ : ℝ) / (ε : ℝ)) := by
      have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hε_pos.ne', hM1]
    have hm_le : (⌊2 * ((C : ℝ) * (ε : ℝ) ^ (σ : ℝ)) / ((ε : ℝ) / ((M : ℝ) + 1))⌋₊ + 1 : ℝ) ≤
        (2 * (C : ℝ) * ((M : ℝ) + 1) + 1) * (ε : ℝ)⁻¹ ^ (1 - (σ : ℝ)) := by
      have hfl := Nat.floor_le (div_nonneg (by positivity) (div_pos hε_pos (by positivity)).le :
        0 ≤ 2 * ((C : ℝ) * (ε : ℝ) ^ (σ : ℝ)) / ((ε : ℝ) / ((M : ℝ) + 1)))
      have hfl' : (⌊2 * ((C : ℝ) * (ε : ℝ) ^ (σ : ℝ)) / ((ε : ℝ) / ((M : ℝ) + 1))⌋₊ : ℝ) ≤
          2 * (C : ℝ) * ((M : ℝ) + 1) * (ε : ℝ)⁻¹ ^ (1 - (σ : ℝ)) := by
        simpa [hfrac0, hpow_eq] using hfl
      have hge1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ ^ (1 - (σ : ℝ)) :=
        Real.one_le_rpow hinv1 (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hσ1))
      linarith only [hfl', hge1]
    have hpow_M := (pow_le_pow_left₀ (by positivity) hm_le M).trans_eq (mul_pow _ _ M)
    have hpow_s : (ε : ℝ)⁻¹ * ((ε : ℝ)⁻¹ ^ (1 - (σ : ℝ))) ^ M = (ε : ℝ)⁻¹ ^ s_real := by
      rw [← Real.rpow_natCast ((ε : ℝ)⁻¹ ^ (1 - (σ : ℝ))) M, ← Real.rpow_mul (by positivity)]
      conv_lhs => lhs; rw [← Real.rpow_one (ε : ℝ)⁻¹]
      rw [← Real.rpow_add (inv_pos.mpr hε_pos)]
      congr 1
      dsimp only [s_real]
      ring
    have hD_card : (D.card : ℝ) ≤ (N : ℝ) *
        (⌊2 * ((C : ℝ) * (ε : ℝ) ^ (σ : ℝ)) / ((ε : ℝ) / ((M : ℝ) + 1))⌋₊ + 1 : ℝ) ^ M := by
      have hle_nat : D.card ≤ ∑ _k ∈ Finset.range N,
          (⌊2 * ((C : ℝ) * (ε : ℝ) ^ (σ : ℝ)) / ((ε : ℝ) / ((M : ℝ) + 1))⌋₊ + 1) ^ M :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ hDk_card k)
      exact_mod_cast hle_nat.trans_eq (by simp [Finset.sum_const])
    calc (D.card : ℝ) ≤ _ := hD_card
      _ ≤ (((b - a) + 1) * (ε : ℝ)⁻¹) *
            ((2 * (C : ℝ) * ((M : ℝ) + 1) + 1) ^ M * ((ε : ℝ)⁻¹ ^ (1 - (σ : ℝ))) ^ M) :=
          mul_le_mul hN_le hpow_M (by positivity) (by positivity)
      _ = K_real * (ε : ℝ)⁻¹ ^ s_real := by dsimp only [K_real]; rw [← hpow_s]; ring
  calc (Metric.coveringNumber ε (graphOn f (Icc a b)) : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) :=
        ENat.toENNReal_mono (coveringNumber_le_of_finset_cover hDA hD_cov)
    _ = ENNReal.ofReal (D.card : ℝ) := (ENNReal.ofReal_natCast D.card).symm
    _ ≤ ENNReal.ofReal (K_real * (ε : ℝ)⁻¹ ^ s_real) := ENNReal.ofReal_le_ofReal hcard_le
    _ = ↑(K * ε⁻¹ ^ (s : ℝ)) := by
        rw [← Real.coe_toNNReal K_real (by positivity), ← Real.coe_toNNReal s_real hs_nonneg]
        change ENNReal.ofReal ((K : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ)) = _
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← NNReal.coe_inv,
          ← NNReal.coe_rpow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]

/-- Upper box-counting dimension bound for graphs of real $\sigma$-Hölder functions on `[a, b]`. -/
theorem upperBoxDim_graphOn_Icc_le_of_holderOnWith {f : ℝ → ℝ} {a b : ℝ} {C σ : ℝ≥0}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hf : HolderOnWith C σ f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ ENNReal.ofReal (2 - (σ : ℝ)) := by
  let fE : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ f t)
  have hdistE : ∀ y₁ y₂ : ℝ,
      dist ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ y₁))
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ y₂)) = dist y₁ y₂ := fun y₁ y₂ ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hfE : HolderOnWith C σ fE (Icc a b) := fun x hx y hy ↦ by
    rw [edist_dist, hdistE, ← edist_dist]
    exact hf x hx y hy
  let φ : (ℝ × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 1)) :=
    fun p ↦ (p.1, (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ p.2))
  have himg : φ '' graphOn f (Icc a b) = graphOn fE (Icc a b) := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_graphOn, Prod.ext_iff, φ]
    refine ⟨fun ⟨⟨_, _⟩, ⟨hx', hfx'⟩, hfst, hy⟩ ↦ ?_,
      fun ⟨hx, rfl⟩ ↦ ⟨(x, f x), ⟨hx, rfl⟩, rfl, by ext i; simp [fE]⟩⟩
    dsimp only at hfst hfx' hy
    subst hfst
    rw [← hfx'] at hy
    exact ⟨hx', hy⟩
  have hbi : BiLipschitzOnWith 1 1 φ (graphOn f (Icc a b)) := by
    rw [biLipschitzOnWith_iff_dist]
    intro p _ q _
    simp only [NNReal.coe_one, one_mul]
    rw [Prod.dist_eq, Prod.dist_eq]
    dsimp only [φ]
    rw [hdistE]
    exact ⟨le_rfl, le_rfl⟩
  have hbox_eq : Metric.upperBoxDim (graphOn fE (Icc a b)) =
      Metric.upperBoxDim (graphOn f (Icc a b)) := by
    rw [← himg]
    exact hbi.upperBoxDim_image
  rw [← hbox_eq, show (2 : ℝ) - (σ : ℝ) = 1 + (1 : ℕ) * (1 - (σ : ℝ)) by norm_num; ring]
  exact upperBoxDim_graphOn_Icc_le_of_holderOnWith_euclidean hσ0 hσ1 hfE

private lemma finset_cover_card_ge_of_oscillation {f : ℝ → ℝ} {a b σ c₀ δ₀ ε : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hc₀ : 0 < c₀)
    (hosc : ∀ t₁ ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ t₂ ∈ Icc a b, |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ σ ≤ |f t₁ - f t₂|)
    (hε_pos : 0 < ε) (h2εδ₀ : 2 * ε ≤ δ₀) (h14εba : 14 * ε ≤ b - a)
    {D : Finset (ℝ × ℝ)} (hD_cov : graphOn f (Icc a b) ⊆ ⋃ d ∈ D, Metric.closedBall d ε) :
    ((b - a) / 14) * (c₀ * (2 : ℝ) ^ (σ - 1)) * ε ^ (σ - 2) ≤ (D.card : ℝ) := by
  classical
  -- Step 1: Partition `[a, b]` into `N` well-separated subintervals `J k ⊆ [a, b]`.
  let N : ℕ := ⌊(b - a) / (7 * ε)⌋₊
  have hN_ge : (b - a) / (14 * ε) ≤ (N : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((b - a) / (7 * ε))
    have h1_le : (1 : ℝ) ≤ (b - a) / (14 * ε) := by
      rw [one_le_div (by positivity)]
      exact h14εba
    have h2x : (b - a) / (7 * ε) = 2 * ((b - a) / (14 * ε)) := by ring
    dsimp only [N]
    linarith [hfl, h1_le, h2x]
  let J : ℕ → Set ℝ := fun k ↦ Icc (a + 7 * k * ε) (a + (7 * k + 4) * ε)
  have hJ_sub : ∀ k < N, J k ⊆ Icc a b := fun k hk t ht ↦ by
    have : 0 ≤ b - a := by linarith
    have hk_real : ((k : ℝ) + 1) ≤ (b - a) / (7 * ε) :=
      (by exact_mod_cast hk : ((k : ℝ) + 1) ≤ N).trans (Nat.floor_le (by positivity))
    have h7 : 7 * ((k : ℝ) + 1) * ε ≤ b - a := by
      linarith [(le_div_iff₀ (by positivity : 0 < 7 * ε)).mp hk_real]
    have h4 : (7 * (k : ℝ) + 4) * ε ≤ 7 * ((k : ℝ) + 1) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
    have h0 : 0 ≤ 7 * (k : ℝ) * ε := by positivity
    exact ⟨by linarith [ht.1, h0], by linarith [ht.2, h4, h7]⟩
  -- Step 2: Covering balls meeting distinct strips `J k₁ × ℝ` and `J k₂ × ℝ` are disjoint.
  let Dk : ℕ → Finset (ℝ × ℝ) := fun k ↦
    D.filter fun d ↦ (Metric.closedBall d ε ∩ (J k ×ˢ univ)).Nonempty
  have hDk_disj : Set.Pairwise (Finset.range N : Set ℕ) fun k₁ k₂ ↦ Disjoint (Dk k₁) (Dk k₂) := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rcases (Finset.mem_filter.mp hd₁).2 with ⟨p₁, hp₁_ball, hp₁_J, _⟩
    rcases (Finset.mem_filter.mp hd₂).2 with ⟨p₂, hp₂_ball, hp₂_J, _⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
      at hp₁_ball hp₂_ball
    have hp12 : |p₁.1 - p₂.1| ≤ 2 * ε := abs_le.mpr
      ⟨by linarith [hp₁_ball.1.1, hp₂_ball.1.2], by linarith [hp₁_ball.1.2, hp₂_ball.1.1]⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
      have hgap : (3 : ℝ) * ε ≤ ((7 * (k₂ : ℝ)) - (7 * (k₁ : ℝ) + 4)) * ε :=
        mul_le_mul_of_nonneg_right (by linarith [hle]) hε_pos.le
      linarith only [(abs_le.mp hp12).1, hp₁_J.2, hp₂_J.1, hgap, hε_pos]
    · have hle : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt
      have hgap : (3 : ℝ) * ε ≤ ((7 * (k₁ : ℝ)) - (7 * (k₂ : ℝ) + 4)) * ε :=
        mul_le_mul_of_nonneg_right (by linarith [hle]) hε_pos.le
      linarith only [(abs_le.mp hp12).2, hp₁_J.1, hp₂_J.2, hgap, hε_pos]
  -- Step 3: Oscillation and the intermediate value theorem lower-bound each `(Dk k).card`.
  have hDk_card : ∀ k < N, c₀ * (2 * ε) ^ σ ≤ ((Dk k).card : ℝ) * (2 * ε) := by
    intro k hk
    let t₁ : ℝ := a + (7 * (k : ℝ) + 2) * ε
    have ht₁_mem : t₁ ∈ J k := ⟨by linarith [hε_pos], by linarith [hε_pos]⟩
    obtain ⟨t₂, _, ht₁₂, hosc_t⟩ :=
      hosc t₁ (hJ_sub k hk ht₁_mem) (2 * ε) (by positivity) h2εδ₀
    have ht₂_mem : t₂ ∈ J k := by
      have habs := abs_le.mp ht₁₂
      dsimp only [t₁] at habs
      exact ⟨by linarith [habs.1, habs.2], by linarith [habs.1, habs.2]⟩
    have h_iv : Icc (min (f t₁) (f t₂)) (max (f t₁) (f t₂)) ⊆ f '' J k := by
      have himg := isPreconnected_Icc.image f (hf.mono (hJ_sub k hk))
      rcases le_total (f t₁) (f t₂) with h12 | h21
      · simpa [min_eq_left h12, max_eq_right h12] using
          himg.Icc_subset (mem_image_of_mem f ht₁_mem) (mem_image_of_mem f ht₂_mem)
      · simpa [min_eq_right h21, max_eq_left h21] using
          himg.Icc_subset (mem_image_of_mem f ht₂_mem) (mem_image_of_mem f ht₁_mem)
    have hfJ_sub : f '' J k ⊆ ⋃ d ∈ Dk k, Icc (d.2 - ε) (d.2 + ε) := by
      rintro _ ⟨t, htJ, rfl⟩
      rcases mem_iUnion₂.mp (hD_cov ((mem_graphOn (x := (t, f t))).mpr
        ⟨hJ_sub k hk htJ, rfl⟩)) with ⟨d, hdD, hball⟩
      have hd_k : d ∈ Dk k := Finset.mem_filter.mpr ⟨hdD, ⟨(t, f t), hball, htJ, trivial⟩⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
        abs_le, abs_le] at hball
      exact mem_iUnion₂.mpr ⟨d, hd_k, by linarith [hball.2.1], by linarith [hball.2.2]⟩
    have hvol_le : volume (Icc (min (f t₁) (f t₂)) (max (f t₁) (f t₂))) ≤
        ∑ d ∈ Dk k, volume (Icc (d.2 - ε) (d.2 + ε)) :=
      (measure_mono (h_iv.trans hfJ_sub)).trans (measure_biUnion_finset_le _ _)
    have hvol_rhs : (∑ d ∈ Dk k, volume (Icc (d.2 - ε) (d.2 + ε))) =
        ENNReal.ofReal (((Dk k).card : ℝ) * (2 * ε)) := by
      have hterm : ∀ d : ℝ × ℝ, volume (Icc (d.2 - ε) (d.2 + ε)) =
          ENNReal.ofReal (2 * ε) := fun d ↦ by rw [Real.volume_Icc]; congr 1; ring
      simp only [hterm, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [Real.volume_Icc, hvol_rhs, ENNReal.ofReal_le_ofReal_iff (by positivity),
      max_sub_min_eq_abs, abs_sub_comm] at hvol_le
    exact hosc_t.trans hvol_le
  -- Step 4: Sum over the `N` disjoint strip subcollections to bound `D.card`.
  have hsum_ge : (N : ℝ) * (c₀ * (2 * ε) ^ (σ - 1)) ≤ (D.card : ℝ) := by
    have hterm_ge : ∀ k ∈ Finset.range N, c₀ * (2 * ε) ^ (σ - 1) ≤ ((Dk k).card : ℝ) := by
      intro k hk
      have h2ε_pos : 0 < 2 * ε := by positivity
      have hk' := (div_le_iff₀ h2ε_pos).mpr (hDk_card k (Finset.mem_range.mp hk))
      have heq : c₀ * (2 * ε) ^ (σ - 1) = c₀ * (2 * ε) ^ σ / (2 * ε) := by
        rw [mul_div_assoc, Real.rpow_sub h2ε_pos, Real.rpow_one]
      exact heq.trans_le hk'
    have hsub : (Finset.range N).biUnion Dk ⊆ D := fun d hd ↦
      (Finset.mem_filter.mp (Finset.mem_biUnion.mp hd).choose_spec.2).1
    have hcard_sum : ((Finset.range N).biUnion Dk).card = ∑ k ∈ Finset.range N, (Dk k).card :=
      Finset.card_biUnion fun k₁ hk₁ k₂ hk₂ hne ↦ hDk_disj hk₁ hk₂ hne
    calc (N : ℝ) * (c₀ * (2 * ε) ^ (σ - 1)) = ∑ _k ∈ Finset.range N, _ := by simp
      _ ≤ ∑ k ∈ Finset.range N, ((Dk k).card : ℝ) := Finset.sum_le_sum hterm_ge
      _ ≤ (D.card : ℝ) := by exact_mod_cast hcard_sum ▸ Finset.card_le_card hsub
  have hpow_comb : ε⁻¹ * (2 * ε) ^ (σ - 1) = (2 : ℝ) ^ (σ - 1) * ε ^ (σ - 2) := by
    rw [Real.mul_rpow zero_le_two hε_pos.le, ← Real.rpow_neg_one ε, mul_left_comm,
      ← Real.rpow_add hε_pos, show -1 + (σ - 1) = σ - 2 by ring]
  calc ((b - a) / 14) * (c₀ * (2 : ℝ) ^ (σ - 1)) * ε ^ (σ - 2)
      = ((b - a) / 14) * (c₀ * ((2 : ℝ) ^ (σ - 1) * ε ^ (σ - 2))) := by ring
    _ = ((b - a) / 14) * (c₀ * (ε⁻¹ * (2 * ε) ^ (σ - 1))) := by rw [← hpow_comb]
    _ = ((b - a) / (14 * ε)) * (c₀ * (2 * ε) ^ (σ - 1)) := by ring
    _ ≤ (N : ℝ) * (c₀ * (2 * ε) ^ (σ - 1)) := mul_le_mul_of_nonneg_right hN_ge (by positivity)
    _ ≤ (D.card : ℝ) := hsum_ge

/-- **Falconer Proposition 11.1 (Oscillation Lower Bound)**: if $f : [a, b] \to \mathbb{R}$ is
continuous ($a < b$) and every $t_1 \in [a, b]$ and $0 < \delta \le \delta_0$ admits
$t_2 \in [a, b]$ with $|t_1 - t_2| \le \delta$ and $c_0 \delta^\sigma \le |f(t_1) - f(t_2)|$, then
$2 - \sigma \le \underline{\dim}_{\mathrm{B}}(\mathrm{graphOn}\,f\,[a, b])$. -/
theorem lowerBoxDim_graphOn_Icc_ge_of_oscillation {f : ℝ → ℝ} {a b σ c₀ δ₀ : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) (hσ1 : σ ≤ 1)
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ₀)
    (hosc : ∀ t₁ ∈ Icc a b, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ t₂ ∈ Icc a b, |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ σ ≤ |f t₁ - f t₂|) :
    ENNReal.ofReal (2 - σ) ≤ Metric.lowerBoxDim (graphOn f (Icc a b)) := by
  classical
  -- Step 1: Assume a covering exponent `s < 2 - σ` and choose a sufficiently small scale `ε`.
  have h2σ_pos : 0 < 2 - σ := by linarith
  rw [Metric.lowerBoxDim_def]
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_contra! hlt
  have hs_lt : (s : ℝ) < 2 - σ :=
    (ENNReal.ofReal_lt_ofReal_iff h2σ_pos).mp (by simpa [ENNReal.ofReal_coe_nnreal] using hlt)
  let c₁ : ℝ := ((b - a) / 14) * (c₀ * (2 : ℝ) ^ (σ - 1))
  have hc₁_pos : 0 < c₁ := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  have hpow_tend : Tendsto (fun ε : ℝ ↦ (C : ℝ) * ε ^ (2 - σ - (s : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hexp_pos : 0 < 2 - σ - (s : ℝ) := sub_pos.mpr hs_lt
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (2 - σ - (s : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hexp_pos.ne'] using
        ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0.const_mul (C : ℝ)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp (hpow_tend (Iio_mem_nhds hc₁_pos))
  let δ_min : ℝ := min (δ₀ / 2) (min ((b - a) / 14) (δ₁ / 2))
  have hδ_min_pos : 0 < δ_min := lt_min (half_pos hδ₀) (lt_min (by linarith) (half_pos hδ₁_pos))
  obtain ⟨ε, hε0, hεδ, hε_cov⟩ := hC.2 (Real.toNNReal_pos.mpr hδ_min_pos)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε0
  have hε_le : (ε : ℝ) ≤ δ_min :=
    (NNReal.coe_le_coe.mpr hεδ).trans_eq (Real.coe_toNNReal δ_min hδ_min_pos.le)
  have h2εδ₀ : 2 * (ε : ℝ) ≤ δ₀ := by linarith [hε_le.trans (min_le_left _ _)]
  have h14εba : 14 * (ε : ℝ) ≤ b - a := by
    linarith [hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hCε_lt : (C : ℝ) * (ε : ℝ) ^ (2 - σ - (s : ℝ)) < c₁ := by
    refine hδ₁_bound ⟨?_, hε_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith [hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))]
  -- Step 2: Apply the finite-cover lower bound to a minimal `ε`-cover.
  have hcov_ne_top : Metric.coveringNumber ε (graphOn f (Icc a b)) ≠ ⊤ := fun htop ↦ by
    have htop_le : (⊤ : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by simpa [htop] using hε_cov
    exact ENNReal.coe_ne_top (top_le_iff.mp htop_le)
  have hD_min := Metric.finite_minimalCover (ε := ε) (A := graphOn f (Icc a b))
  let Df : Finset (ℝ × ℝ) := hD_min.toFinset
  have hDf_card : (Df.card : ℝ) = (Metric.coveringNumber ε (graphOn f (Icc a b))).toNat := by
    have h1 : (Df.card : ℕ∞) = Metric.coveringNumber ε (graphOn f (Icc a b)) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hD_min.coe_toFinset,
        Metric.encard_minimalCover hcov_ne_top]
    exact_mod_cast ENat.natCast_toNat hcov_ne_top ▸ congrArg ENat.toNat h1
  have hcov_fin : c₁ * (ε : ℝ) ^ (σ - 2) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) := by
    have hD_cov : graphOn f (Icc a b) ⊆ ⋃ d ∈ Df, Metric.closedBall d (ε : ℝ) := by
      intro p hp
      rcases mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_minimalCover hcov_ne_top) hp) with ⟨d, hd, hpd⟩
      exact mem_iUnion₂.mpr ⟨d, hD_min.mem_toFinset.mpr hd, hpd⟩
    have h1 : c₁ * (ε : ℝ) ^ (σ - 2) ≤ (Df.card : ℝ) :=
      finset_cover_card_ge_of_oscillation hf hc₀ hosc hε_pos h2εδ₀ h14εba hD_cov
    rw [hDf_card] at h1
    have h2 :
        ((Metric.coveringNumber ε (graphOn f (Icc a b))).toNat : ℝ≥0) ≤ C * ε⁻¹ ^ (s : ℝ) := by
      have hε_cov' := hε_cov
      rw [← ENat.natCast_toNat hcov_ne_top] at hε_cov'
      rw [← ENNReal.coe_le_coe, ENNReal.coe_natCast]
      exact hε_cov'
    exact h1.trans (by exact_mod_cast NNReal.coe_le_coe.mpr h2)
  -- Step 3: Contradict `C * ε ^ (2 - σ - s) < c₁`.
  have hmul : c₁ ≤ (C : ℝ) * (ε : ℝ) ^ (2 - σ - (s : ℝ)) := by
    have h1 : c₁ = (c₁ * (ε : ℝ) ^ (σ - 2)) * (ε : ℝ) ^ (2 - σ) := by
      rw [mul_assoc, ← Real.rpow_add hε_pos]
      simp
    have h2 : (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) * (ε : ℝ) ^ (2 - σ) =
        (C : ℝ) * (ε : ℝ) ^ (2 - σ - (s : ℝ)) := by
      rw [Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le, mul_assoc, ← Real.rpow_add hε_pos]
      congr 2
      ring
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_right hcov_fin (Real.rpow_pos_of_pos hε_pos _).le
  linarith

end HolderAndOscillation

end MeasureTheory
