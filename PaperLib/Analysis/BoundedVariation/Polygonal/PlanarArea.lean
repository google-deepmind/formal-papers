module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus

/-!
# Greedy Metric-Entropy Coverings and Zero Planar Area

Greedy metric-entropy closed-ball coverings for continuous curves of finite $p$-variation
(`0 < p`) in arbitrary pseudometric spaces, quantitative scale-`δ` Lebesgue measure bounds,
and vanishing of two-dimensional Lebesgue measure for continuous planar curves of finite
$p$-variation (`0 < p < 2`) in both `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `exists_finset_closedBall_cover_of_hasFinitePVariationOn`: greedy metric-entropy closed-ball
  covering bound (`0 < p`, `0 < δ`) for continuous curves of finite $p$-variation on `[a, b]`.
- `volume_image_Icc_le_of_hasFinitePVariationOn`: quantitative scale-`δ` bound (`0 < p`, `0 < δ`)
  on the two-dimensional Lebesgue measure of `γ '' Set.Icc a b` in `ℝ × ℝ`.
- `measure_image_Icc_eq_zero_of_hasFinitePVariationOn`,
  `measure_image_Icc_eq_zero_of_hasFinitePVariationOn_euclidean`: zero two-dimensional Lebesgue
  measure (`0 < p < 2`) in `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`.
- `exists_continuous_hasFinitePVariationOn_and_volume_image_eq_zero`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` for `1 ≤ p < 2`.

## References

* George Galvin, *An elementary proof of an isoperimetric inequality for paths with finite
  $p$-variation*, arXiv:1801.00303 (2018) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Greedy metric-entropy closed-ball cover and zero planar area -/

section GreedyCover
variable {X : Type*} [PseudoMetricSpace X]

private def greedyBallStepSet (γ : ℝ → X) (b δ x : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Icc x b ∧ ∀ s ∈ Icc x t, dist (γ s) (γ x) ≤ δ}

private noncomputable def greedyBallStep (γ : ℝ → X) (b δ x : ℝ) : ℝ :=
  sSup (greedyBallStepSet γ b δ x)

private lemma self_mem_greedyBallStepSet (γ : ℝ → X) {b δ x : ℝ} (hxb : x ≤ b) (hδ : 0 ≤ δ) :
    x ∈ greedyBallStepSet γ b δ x := by
  refine ⟨⟨le_rfl, hxb⟩, fun s hs ↦ ?_⟩
  rcases le_antisymm hs.2 hs.1 with rfl; simpa using hδ

private lemma bddAbove_greedyBallStepSet (γ : ℝ → X) (b δ x : ℝ) :
    BddAbove (greedyBallStepSet γ b δ x) := ⟨b, fun _ ht ↦ ht.1.2⟩

private lemma greedyBallStep_mem_Icc (γ : ℝ → X) {b δ x : ℝ} (hxb : x ≤ b) (hδ : 0 ≤ δ) :
    greedyBallStep γ b δ x ∈ Icc x b :=
  ⟨le_csSup (bddAbove_greedyBallStepSet γ b δ x) (self_mem_greedyBallStepSet γ hxb hδ),
    csSup_le ⟨x, self_mem_greedyBallStepSet γ hxb hδ⟩ fun _ ht ↦ ht.1.2⟩

private lemma dist_le_of_mem_Icc_greedyBallStep {γ : ℝ → X} {a b δ x : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hx : x ∈ Icc a b) (hδ : 0 ≤ δ)
    {s : ℝ} (hs : s ∈ Icc x (greedyBallStep γ b δ x)) : dist (γ s) (γ x) ≤ δ := by
  have hy_mem : greedyBallStep γ b δ x ∈ Icc x b := greedyBallStep_mem_Icc γ hx.2 hδ
  have hlt : ∀ u ∈ Ico x (greedyBallStep γ b δ x), dist (γ u) (γ x) ≤ δ := fun u hu ↦ by
    obtain ⟨t, ht_mem, hut⟩ := (lt_csSup_iff (bddAbove_greedyBallStepSet γ b δ x)
      ⟨x, self_mem_greedyBallStepSet γ hx.2 hδ⟩).mp hu.2
    exact ht_mem.2 u ⟨hu.1, hut.le⟩
  rcases lt_or_eq_of_le hs.2 with hslt | rfl
  · exact hlt s ⟨hs.1, hslt⟩
  · rcases eq_or_lt_of_le hs.1 with heq | hxlt
    · rw [← heq, dist_self]; exact hδ
    · by_contra hgt; push Not at hgt
      obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hγ (greedyBallStep γ b δ x) ⟨hx.1.trans hy_mem.1, hy_mem.2⟩)
        (dist (γ (greedyBallStep γ b δ x)) (γ x) - δ) (sub_pos.mpr hgt)
      let u := max x (greedyBallStep γ b δ x - r / 2)
      have hu_Ico : u ∈ Ico x (greedyBallStep γ b δ x) :=
        ⟨le_max_left _ _, max_lt hxlt (sub_lt_self _ (half_pos hr))⟩
      have hu_ab : u ∈ Icc a b := ⟨hx.1.trans hu_Ico.1, hu_Ico.2.le.trans hy_mem.2⟩
      have hu_dist : dist u (greedyBallStep γ b δ x) < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_Ico.2)]
        linarith [le_max_right x (greedyBallStep γ b δ x - r / 2)]
      linarith [hball hu_ab hu_dist, hlt u hu_Ico,
        dist_triangle (γ (greedyBallStep γ b δ x)) (γ u) (γ x),
        dist_comm (γ (greedyBallStep γ b δ x)) (γ u)]

private lemma le_dist_greedyBallStep_of_lt {γ : ℝ → X} {a b δ x : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hx : x ∈ Icc a b) (hδ : 0 < δ)
    (hlt : greedyBallStep γ b δ x < b) : δ ≤ dist (γ (greedyBallStep γ b δ x)) (γ x) := by
  let y := greedyBallStep γ b δ x
  have hy_mem : y ∈ Icc x b := greedyBallStep_mem_Icc γ hx.2 hδ.le
  by_contra hlt_δ; push Not at hlt_δ
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp
    (hγ y ⟨hx.1.trans hy_mem.1, hy_mem.2⟩) (δ - dist (γ y) (γ x)) (sub_pos.mpr hlt_δ)
  let t := min b (y + r / 2)
  have hyt : y < t := lt_min hlt (lt_add_of_pos_right y (half_pos hr))
  have ht_mem : t ∈ greedyBallStepSet γ b δ x := by
    refine ⟨⟨hy_mem.1.trans hyt.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
    rcases le_or_gt s y with hsy | hys
    · exact dist_le_of_mem_Icc_greedyBallStep hγ hx hδ.le ⟨hs.1, hsy⟩
    · have hs_ab : s ∈ Icc a b := ⟨hx.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩
      have hs_dist : dist s y < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hys)]
        linarith [hs.2.trans (min_le_right b (y + r / 2))]
      linarith [hball hs_ab hs_dist, dist_triangle (γ s) (γ y) (γ x)]
  exact hyt.not_ge (le_csSup (bddAbove_greedyBallStepSet γ b δ x) ht_mem)

private noncomputable def greedyBallSeq (γ : ℝ → X) (a b δ : ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => greedyBallStep γ b δ (greedyBallSeq γ a b δ k)

private lemma greedyBallSeq_mem_Icc (γ : ℝ → X) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) (k : ℕ) :
    greedyBallSeq γ a b δ k ∈ Icc a b := by
  induction k with
  | zero => exact ⟨le_rfl, hab⟩
  | succ k ih =>
    have h1 := greedyBallStep_mem_Icc γ ih.2 hδ
    exact ⟨ih.1.trans h1.1, h1.2⟩

private lemma monotone_greedyBallSeq (γ : ℝ → X) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    Monotone (greedyBallSeq γ a b δ) :=
  monotone_nat_of_le_succ fun k ↦
    (greedyBallStep_mem_Icc γ (greedyBallSeq_mem_Icc γ hab hδ k).2 hδ).1

private lemma greedyBallSeq_eq_right {γ : ℝ → X} {a b p δ : ℝ} (hab : a ≤ b) (hp : 0 < p)
    (hδ : 0 < δ) (hcont : ContinuousOn γ (Icc a b)) (hvar : HasFinitePVariationOn p γ (Icc a b)) :
    greedyBallSeq γ a b δ (⌊(pVariationSeminorm p γ (Icc a b) / δ) ^ p⌋₊ + 1) = b := by
  let u := greedyBallSeq γ a b δ
  have hu_mono : Monotone u := monotone_greedyBallSeq γ hab hδ.le
  have hu_mem : ∀ k, u k ∈ Icc a b := greedyBallSeq_mem_Icc γ hab hδ.le
  let R := (pVariationSeminorm p γ (Icc a b) / δ) ^ p
  let N := ⌊R⌋₊ + 1
  refine le_antisymm (hu_mem N).2 ?_
  by_contra hlt; push Not at hlt
  have hstep : ∀ k ∈ Finset.range N, δ ^ p ≤ dist (γ (u (k + 1))) (γ (u k)) ^ p := fun k hk ↦
    Real.rpow_le_rpow hδ.le
      (le_dist_greedyBallStep_of_lt hcont (hu_mem k) hδ
        ((hu_mono (Finset.mem_range.mp hk)).trans_lt hlt))
      hp.le
  have hsum : (N : ℝ) * δ ^ p ≤ pVariationSeminorm p γ (Icc a b) ^ p := calc
    (N : ℝ) * δ ^ p = ∑ _k ∈ Finset.range N, δ ^ p := by simp
    _ ≤ ∑ k ∈ Finset.range N, dist (γ (u (k + 1))) (γ (u k)) ^ p := Finset.sum_le_sum hstep
    _ ≤ pVariationSeminorm p γ (Icc a b) ^ p :=
        hvar.sum_dist_rpow_le hp (hu_mono.monotoneOn _) fun i _ ↦ hu_mem i
  have hdiv : (N : ℝ) ≤ R := by
    rw [show R = pVariationSeminorm p γ (Icc a b) ^ p / δ ^ p from
      Real.div_rpow (pVariationSeminorm_nonneg p γ (Icc a b)) hδ.le p]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ p)).mpr hsum
  have hgt : R < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one R
  exact hgt.not_ge hdiv

/-- **Greedy closed-ball metric-entropy cover.** For any `[PseudoMetricSpace X]`, `0 < p`, `0 < δ`,
and `γ : ℝ → X` continuous and of finite $p$-variation on `Set.Icc a b`, there exists a finite
subset `F ⊆ γ '' Set.Icc a b` of cardinality at most
`⌊(pVariationSeminorm p γ (Set.Icc a b) / δ) ^ p⌋₊ + 1` whose closed `δ`-balls cover
`γ '' Set.Icc a b`. -/
theorem exists_finset_closedBall_cover_of_hasFinitePVariationOn {γ : ℝ → X} {a b p δ : ℝ}
    (hp : 0 < p) (hδ : 0 < δ) (hcont : ContinuousOn γ (Icc a b))
    (hvar : HasFinitePVariationOn p γ (Icc a b)) :
    ∃ F : Finset X, (↑F : Set X) ⊆ γ '' Icc a b ∧
      F.card ≤ ⌊(pVariationSeminorm p γ (Icc a b) / δ) ^ p⌋₊ + 1 ∧
      γ '' Icc a b ⊆ ⋃ z ∈ F, Metric.closedBall z δ := by
  classical
  rcases lt_or_ge b a with hba | hab
  · refine ⟨∅, ?_, Nat.zero_le _, ?_⟩ <;> simp [Icc_eq_empty_of_lt hba]
  · let u := greedyBallSeq γ a b δ
    have hu_mem : ∀ k, u k ∈ Icc a b := greedyBallSeq_mem_Icc γ hab hδ.le
    let N := ⌊(pVariationSeminorm p γ (Icc a b) / δ) ^ p⌋₊ + 1
    have huN : u N = b := greedyBallSeq_eq_right hab hp hδ hcont hvar
    let F : Finset X := (Finset.range N).image fun k ↦ γ (u k)
    have hF_sub : (↑F : Set X) ⊆ γ '' Icc a b := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨u k, hu_mem k, rfl⟩
    refine ⟨F, hF_sub, Finset.card_image_le.trans_eq (Finset.card_range N), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hcov : ∀ m : ℕ, 0 < m → Icc a (u m) ⊆ ⋃ k ∈ Finset.range m, Icc (u k) (u (k + 1)) := by
      intro m hm
      induction m with
      | zero => exact (Nat.lt_irrefl 0 hm).elim
      | succ m ih =>
        intro s hs
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · exact mem_biUnion (Finset.mem_range.mpr zero_lt_one) hs
        · rcases le_or_gt s (u m) with hle | hgt
          · exact Subset.trans (ih hm_pos)
              (biUnion_subset_biUnion_left (Finset.range_mono (Nat.le_succ m))) ⟨hs.1, hle⟩
          · exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self m)) ⟨hgt.le, hs.2⟩
    have ht_union : t ∈ ⋃ k ∈ Finset.range N, Icc (u k) (u (k + 1)) :=
      hcov N (Nat.succ_pos _) ⟨ht.1, huN.symm ▸ ht.2⟩
    simp only [mem_iUnion, exists_prop] at ht_union ⊢
    obtain ⟨k, hk, htk⟩ := ht_union
    exact ⟨γ (u k), Finset.mem_image_of_mem _ hk,
      Metric.mem_closedBall.mpr (dist_le_of_mem_Icc_greedyBallStep hcont (hu_mem k) hδ.le htk)⟩

end GreedyCover

section PlanarZeroArea

/-- Quantitative scale-`δ` bound (`0 < p`, `0 < δ`) on the two-dimensional Lebesgue measure of
`γ '' Set.Icc a b` in `ℝ × ℝ` for a continuous path of finite $p$-variation. -/
theorem volume_image_Icc_le_of_hasFinitePVariationOn {γ : ℝ → ℝ × ℝ} {a b p δ : ℝ} (hp : 0 < p)
    (hδ : 0 < δ) (hcont : ContinuousOn γ (Icc a b))
    (hvar : HasFinitePVariationOn p γ (Icc a b)) :
    volume (γ '' Icc a b) ≤
      ENNReal.ofReal (4 * (ePVariationOn p γ (Icc a b)).toReal * δ ^ (2 - p) + 4 * δ ^ 2) := by
  let V := (ePVariationOn p γ (Icc a b)).toReal
  obtain ⟨F, -, hcard, hcov⟩ :=
    exists_finset_closedBall_cover_of_hasFinitePVariationOn hp hδ hcont hvar
  have hR_eq : (pVariationSeminorm p γ (Icc a b) / δ) ^ p = V / δ ^ p := by
    rw [Real.div_rpow (pVariationSeminorm_nonneg p γ (Icc a b)) hδ.le p,
      pVariationSeminorm_rpow hp]
  rw [hR_eq] at hcard
  have hV_nonneg : 0 ≤ V / δ ^ p := div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hδ.le p)
  have hcard_real : (F.card : ℝ) ≤ V / δ ^ p + 1 := by
    have h1 : (F.card : ℝ) ≤ ((⌊V / δ ^ p⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    push_cast at h1; linarith [Nat.floor_le hV_nonneg]
  have hball_vol : ∀ z : ℝ × ℝ, volume (Metric.closedBall z δ) = ENNReal.ofReal (4 * δ ^ 2) :=
    fun ⟨z₁, z₂⟩ ↦ by
      rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
        Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  calc volume (γ '' Icc a b)
      ≤ volume (⋃ z ∈ F, Metric.closedBall z δ) := measure_mono hcov
    _ ≤ ∑ z ∈ F, volume (Metric.closedBall z δ) := measure_biUnion_finset_le F _
    _ = ∑ _z ∈ F, ENNReal.ofReal (4 * δ ^ 2) :=
        Finset.sum_congr rfl fun z _ ↦ hball_vol z
    _ = ENNReal.ofReal ((F.card : ℝ) * (4 * δ ^ 2)) := by simp [ENNReal.ofReal_mul]
    _ ≤ ENNReal.ofReal ((V / δ ^ p + 1) * (4 * δ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_real (by positivity))
    _ = ENNReal.ofReal (4 * V * δ ^ (2 - p) + 4 * δ ^ 2) := by
        congr 1
        have hpow : δ ^ (2 : ℝ) / δ ^ p = δ ^ (2 - p) := (Real.rpow_sub hδ 2 p).symm
        have hsq : δ ^ 2 = δ ^ (2 : ℝ) := (Real.rpow_two δ).symm
        calc (V / δ ^ p + 1) * (4 * δ ^ 2) = 4 * V * (δ ^ 2 / δ ^ p) + 4 * δ ^ 2 := by ring
          _ = 4 * V * δ ^ (2 - p) + 4 * δ ^ 2 := by rw [hsq, hpow, ← hsq]

/-- **Zero planar Lebesgue measure (`0 < p < 2`) in `ℝ × ℝ`.** Every curve `γ : ℝ → ℝ × ℝ`
continuous on `Set.Icc a b` with finite $p$-variation (`0 < p < 2`) has image of two-dimensional
Lebesgue measure zero. -/
theorem measure_image_Icc_eq_zero_of_hasFinitePVariationOn {γ : ℝ → ℝ × ℝ} {a b p : ℝ}
    (hp : 0 < p) (hp2 : p < 2) (hcont : ContinuousOn γ (Icc a b))
    (hvar : HasFinitePVariationOn p γ (Icc a b)) :
    volume (γ '' Icc a b) = 0 := by
  let V := (ePVariationOn p γ (Icc a b)).toReal
  have htend : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (4 * V * ((n : ℝ) + 1)⁻¹ ^ (2 - p) + 4 * ((n : ℝ) + 1)⁻¹ ^ 2))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 4 * V * ((n : ℝ) + 1)⁻¹ ^ (2 - p)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hp2).ne'] using
        (hinv.rpow_const (Or.inr (sub_nonneg.mpr hp2.le))).const_mul (4 * V)
    have h2 : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (hinv.pow 2).const_mul 4
    simpa using h1.add h2
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_))
  exact volume_image_Icc_le_of_hasFinitePVariationOn hp (inv_pos.mpr (Nat.cast_add_one_pos n))
    hcont hvar

private noncomputable def planeEquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private lemma measurePreserving_planeEquivProd :
    MeasurePreserving planeEquivProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- **Zero planar Lebesgue measure (`0 < p < 2`) in `EuclideanSpace ℝ (Fin 2)`.** Every curve
`γ : ℝ → EuclideanSpace ℝ (Fin 2)` continuous on `Set.Icc a b` with finite $p$-variation
(`0 < p < 2`) has image of two-dimensional Lebesgue measure zero. -/
theorem measure_image_Icc_eq_zero_of_hasFinitePVariationOn_euclidean
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hcont : ContinuousOn γ (Icc a b)) (hvar : HasFinitePVariationOn p γ (Icc a b)) :
    volume (γ '' Icc a b) = 0 := by
  have hpre : planeEquivProd ⁻¹' ((planeEquivProd ∘ γ) '' Icc a b) = γ '' Icc a b := by
    rw [image_comp, planeEquivProd.injective.preimage_image]
  have hcont' : ContinuousOn (planeEquivProd ∘ γ) (Icc a b) :=
    planeEquivProd.continuous.comp_continuousOn hcont
  have hvar' : HasFinitePVariationOn p (planeEquivProd ∘ γ) (Icc a b) :=
    planeEquivProd.toContinuousLinearMap.hasFinitePVariationOn_comp hp.le hvar
  rw [← hpre, measurePreserving_planeEquivProd.measure_preimage_emb
    planeEquivProd.toHomeomorph.measurableEmbedding]
  exact measure_image_Icc_eq_zero_of_hasFinitePVariationOn hp hp2 hcont' hvar'

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`1 ≤ p < 2`): a non-constant continuous
planar curve of positive finite $p$-variation on `[0, 1]` whose image has Lebesgue measure `0`. -/
theorem exists_continuous_hasFinitePVariationOn_and_volume_image_eq_zero {p : ℝ} (hp : 1 ≤ p)
    (hp2 : p < 2) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), Continuous γ ∧ γ 0 ≠ γ 1 ∧
      HasFinitePVariationOn p γ (Icc 0 1) ∧ volume (γ '' Icc 0 1) = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hid : HasFinitePVariationOn p (id : ℝ → ℝ) (Icc 0 1) :=
    ((hasFinitePVariationOn_one_iff id (Icc 0 1)).mpr (BoundedVariationOn.id_Icc 0 1)).of_le
      zero_lt_one hp
  have hvar : HasFinitePVariationOn p (L ∘ id) (Icc 0 1) :=
    L.hasFinitePVariationOn_comp (zero_le_one.trans hp) hid
  have hne : (L ∘ id) 0 ≠ (L ∘ id) 1 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    simp [L, v] at h0
  exact ⟨L ∘ id, L.continuous, hne, hvar,
    measure_image_Icc_eq_zero_of_hasFinitePVariationOn_euclidean (zero_lt_one.trans_le hp) hp2
      L.continuous.continuousOn hvar⟩

end PlanarZeroArea

end
