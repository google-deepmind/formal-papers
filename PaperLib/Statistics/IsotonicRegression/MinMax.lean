module

public import PaperLib.Statistics.IsotonicRegression.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Sort

/-!
# Level-Set Optimality, Min--Max Duality, and Interval-Block Reduction

Characterization II (level-set average optimality), Characterization I (Robertson--Wright--Dykstra
$\min$--$\max$ and $\max$--$\min$ representations, monotonicity, and $L^{\infty}$ contractivity),
and ordered interval-block reduction with adjacent-violator pooling invariance.

## Main declarations

- `ProbabilityTheory.eq_antitoneLSE_iff_levelFinset`,
  `ProbabilityTheory.weightedMean_inter_levelFinset_antitoneLSE_ge`,
  `ProbabilityTheory.weightedMean_inter_levelFinset_antitoneLSE_le`,
  `ProbabilityTheory.weightedMean_levelFinset_antitoneLSE`,
  `ProbabilityTheory.weightedMean_levelFinset_antitoneLSE_apply`,
  `ProbabilityTheory.sum_mul_comp_antitoneLSE_mul_sub_eq_zero`,
  `ProbabilityTheory.weightedMean_inter_leFinset_antitoneLSE_le`,
  `ProbabilityTheory.le_weightedMean_inter_geFinset_antitoneLSE`: Characterization II and level,
  sublevel, and superlevel weighted-mean bounds.
- `ProbabilityTheory.upperSetsContaining`, `ProbabilityTheory.lowerSetsContaining`,
  `ProbabilityTheory.antitoneLSE_eq_inf'_sup'`, `ProbabilityTheory.antitoneLSE_eq_sup'_inf'`,
  `ProbabilityTheory.isotoneLSE_eq_sup'_inf'`, `ProbabilityTheory.isotoneLSE_eq_inf'_sup'`,
  `ProbabilityTheory.antitoneLSE_mono`, `ProbabilityTheory.isotoneLSE_mono`,
  `ProbabilityTheory.abs_antitoneLSE_sub_le`, `ProbabilityTheory.antitoneLSE_fin_eq_inf'_sup'`,
  `ProbabilityTheory.antitoneLSE_fin_eq_sup'_inf'`: $\min$--$\max$ and $\max$--$\min$ duality,
  monotonicity, $L^{\infty}$ non-expansiveness, and `Finset.Icc` specializations.
- `ProbabilityTheory.IntervalBlockPartition`, `ProbabilityTheory.weightedSqLoss_expand`,
  `ProbabilityTheory.antitoneLSE_eq_expand_antitoneLSE`,
  `ProbabilityTheory.exists_canonical_intervalBlockPartition`,
  `ProbabilityTheory.blockPairPerturb`, `ProbabilityTheory.blockPairPerturb_mem_antitoneCone`,
  `ProbabilityTheory.exists_pos_blockPairPerturb_mem_antitoneCone`,
  `ProbabilityTheory.hasDerivAt_weightedSqLoss_blockPairPerturb`,
  `ProbabilityTheory.antitoneLSE_const_on_union_of_weightedMean_le`,
  `ProbabilityTheory.antitoneLSE_eq_of_le_succ`: interval-block reduction, canonical level-set
  blocks, directional perturbation, and adjacent-violator pooling invariance.

## References

* Alexander Henzi, Alexandre Moesching, Lutz Duembgen, *Accelerating the pool-adjacent-violators
  algorithm for isotonic distributional regression*, arXiv:2006.05527 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Helper identities for weighted means and discrete layer-cake sums -/

section Helpers
variable {ι : Type*}

private lemma weightedMean_neg (w z : ι → ℝ) (S : Finset ι) :
    weightedMean w (-z) S = -weightedMean w z S := by
  rw [weightedMean_def, weightedMean_def, ← neg_div]; refine congrArg (· / setWeight w S) ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply, mul_neg]

private lemma weightedMean_le_iff {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {S : Finset ι} (hS : S.Nonempty) {ξ : ℝ} :
    weightedMean w z S ≤ ξ ↔ ∑ j ∈ S, w j * (z j - ξ) ≤ 0 := by
  have hwS := setWeight_pos hw hS
  have hsum : ∑ j ∈ S, w j * (z j - ξ) = setWeight w S * (weightedMean w z S - ξ) := by
    calc ∑ j ∈ S, w j * (z j - ξ) = (∑ j ∈ S, w j * z j) - (∑ j ∈ S, w j) * ξ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = setWeight w S * (weightedMean w z S - ξ) := by
          rw [← setWeight_mul_weightedMean hw z S, ← setWeight_def w S]; ring
  rw [hsum]; exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hwS.le (sub_nonpos.mpr h),
    fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h hwS)⟩

private lemma le_weightedMean_iff {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {S : Finset ι} (hS : S.Nonempty) {ξ : ℝ} :
    ξ ≤ weightedMean w z S ↔ 0 ≤ ∑ j ∈ S, w j * (z j - ξ) := by
  have h := weightedMean_le_iff hw (z := -z) hS (ξ := -ξ)
  rw [weightedMean_neg, neg_le_neg_iff] at h
  have heq : ∑ j ∈ S, w j * ((-z) j - -ξ) = -∑ j ∈ S, w j * (z j - ξ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.neg_apply]; ring
  rw [heq, neg_nonpos] at h; exact h

private lemma exists_pos_level_gap [Finite ι] (f : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : ι, f j < f i → δ ≤ f i - f j := by
  classical
  let _ := Fintype.ofFinite ι
  let D := ((Finset.univ ×ˢ Finset.univ).filter fun p : ι × ι ↦ f p.2 < f p.1).image
    fun p ↦ f p.1 - f p.2
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD, (Finset.lt_min'_iff D hD).mpr fun y hy ↦ ?_, fun i j hij ↦
      Finset.min'_le D _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩, rfl⟩)⟩
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact sub_pos.mpr (Finset.mem_filter.mp hp).2
  · exact ⟨1, zero_lt_one, fun i j hij ↦ absurd ⟨f i - f j, Finset.mem_image.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩,
        rfl⟩⟩ hD⟩

private lemma sum_mul_nonneg_le_zero_of_filter_ge_le_zero (S : Finset ι) (a : ι → ℝ) :
    ∀ n : ℕ, ∀ u : ι → ℝ,
      (@Finset.filter _ (0 < ·) (Classical.decPred _)
        (@Finset.image _ _ (Classical.decEq ℝ) u S)).card = n → (∀ j ∈ S, 0 ≤ u j) →
      (∀ t : ℝ, 0 < t → ∑ j ∈ S.filter (fun j ↦ t ≤ u j), a j ≤ 0) →
      ∑ j ∈ S, a j * u j ≤ 0 := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hcard hu_nonneg ha_le; let T := (S.image u).filter (0 < ·)
    by_cases hT : T.Nonempty
    · let m := T.min' hT; have hm_mem := Finset.min'_mem T hT
      have hm_pos : 0 < m := (Finset.mem_filter.mp hm_mem).2
      let u' : ι → ℝ := fun j ↦ if m ≤ u j then u j - m else 0
      have hu'_nonneg : ∀ j ∈ S, 0 ≤ u' j := fun _ _ ↦ by
        dsimp only [u']; split_ifs with h <;> [exact sub_nonneg.mpr h; exact le_rfl]
      have hu_eq : ∀ j ∈ S, a j * u j =
          a j * (if m ≤ u j then m else 0) + a j * u' j := fun j hj ↦ by
        dsimp only [u']; split_ifs with h
        · ring
        · have hu0 : u j = 0 := le_antisymm (not_lt.mp fun hpos ↦ h (Finset.min'_le T _
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u hj, hpos⟩))) (hu_nonneg j hj)
          rw [hu0]; ring
      have ha'_le : ∀ t : ℝ, 0 < t → ∑ j ∈ S.filter (fun j ↦ t ≤ u' j), a j ≤ 0 := fun t ht ↦ by
        have hflt : S.filter (fun j ↦ t ≤ u' j) = S.filter (fun j ↦ m + t ≤ u j) := by
          ext j; simp only [Finset.mem_filter, and_congr_right_iff]; intro _; dsimp only [u']
          split_ifs with h <;> [exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩;
            exact ⟨fun h1 ↦ absurd h1 (not_le_of_gt ht), fun h1 ↦ absurd (by linarith) h⟩]
        rw [hflt]; exact ha_le (m + t) (add_pos hm_pos ht)
      have hT'_sub : (S.image u').filter (0 < ·) ⊆ (T.erase m).image (· - m) := fun y hy ↦ by
        rcases Finset.mem_filter.mp hy with ⟨hy_img, hy_pos⟩
        rcases Finset.mem_image.mp hy_img with ⟨j, hj, rfl⟩
        dsimp only [u'] at hy_pos ⊢; split_ifs at hy_pos ⊢ with h
        · exact Finset.mem_image.mpr ⟨u j, Finset.mem_erase.mpr ⟨(by linarith : m < u j).ne',
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u hj, by linarith⟩⟩, rfl⟩
        · exact absurd hy_pos (lt_irrefl 0)
      have hcard_lt : ((S.image u').filter (0 < ·)).card < n := by
        convert hcard ▸ (Finset.card_le_card hT'_sub).trans_lt
          (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hm_mem))
      have hsplit : ∑ j ∈ S, a j * u j =
          m * ∑ j ∈ S.filter (fun j ↦ m ≤ u j), a j + ∑ j ∈ S, a j * u' j := by
        rw [Finset.sum_congr rfl hu_eq, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
      rw [hsplit]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm_pos.le (ha_le m hm_pos))
        (ih _ hcard_lt u' rfl hu'_nonneg ha'_le)
    · have hu_zero : ∀ j ∈ S, u j = 0 := fun j hj ↦ le_antisymm (not_lt.mp fun hpos ↦
        hT ⟨u j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u hj, hpos⟩⟩) (hu_nonneg j hj)
      exact (Finset.sum_eq_zero fun j hj ↦ by rw [hu_zero j hj, mul_zero]).le
end Helpers

/-! ### Level-set optimality characterization (Characterization II) -/

section LevelSetCharacterization
variable {ι X : Type*} [LE X] [Fintype ι]

private lemma antitoneLSE_toDual_neg {x : ι → X} {w z : ι → ℝ} :
    antitoneLSE (OrderDual.toDual ∘ x) w (-z) = -antitoneLSE x w z := by
  rw [← isotoneLSE_eq_antitoneLSE_toDual, isotoneLSE_def, neg_neg]

private lemma levelFinset_neg (f : ι → ℝ) (ξ : ℝ) : levelFinset (-f) (-ξ) = levelFinset f ξ := by
  ext j; simp only [mem_levelFinset_iff, Pi.neg_apply, neg_inj]

/-- Upper-set level-slice optimality bound for `antitoneLSE`. -/
theorem weightedMean_inter_levelFinset_antitoneLSE_ge [DecidableEq ι]
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {U : Finset ι} (hU : U ∈ inducedUpperSets x) {ξ : ℝ}
    (hne : (U ∩ levelFinset (antitoneLSE x w z) ξ).Nonempty) :
    ξ ≤ weightedMean w z (U ∩ levelFinset (antitoneLSE x w z) ξ) := by
  let f := antitoneLSE x w z; let S := U ∩ levelFinset f ξ
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := exists_pos_level_gap f
  let g : ι → ℝ := fun j ↦ if j ∈ S then f j - δ / 2 else f j
  have hg_cone : g ∈ antitoneCone x := by
    rw [mem_antitoneCone_iff]; intro i j hij
    have hfij := mem_antitoneCone_iff.mp (antitoneLSE_mem_antitoneCone x w z) hij; dsimp only [g]
    rcases lt_or_eq_of_le hfij with hlt | heq
    · have := hδ_gap i j hlt; split_ifs <;> linarith
    · by_cases hiS : i ∈ S
      · have hjS : j ∈ S := Finset.mem_inter.mpr ⟨(mem_inducedUpperSets_iff.mp hU)
          (Finset.mem_inter.mp hiS).1 hij, mem_levelFinset_iff.mpr
            (heq.trans (mem_levelFinset_iff.mp (Finset.mem_inter.mp hiS).2))⟩
        simp only [hiS, hjS, ↓reduceIte]; linarith
      · simp only [hiS, ↓reduceIte]; split_ifs <;> linarith
  have hvar := variational_antitoneLSE (x := x) (z := z) hw hg_cone
  have hsum : ∑ j, w j * (z j - f j) * (g j - f j) = -(δ / 2) * ∑ j ∈ S, w j * (z j - ξ) := by
    calc ∑ j, w j * (z j - f j) * (g j - f j) =
        ∑ j, (if j ∈ S then -(δ / 2) * (w j * (z j - ξ)) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [g]; split_ifs with hjS
            · rw [mem_levelFinset_iff.mp (Finset.mem_inter.mp hjS).2]; ring
            · ring
      _ = -(δ / 2) * ∑ j ∈ S, w j * (z j - ξ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  rw [hsum] at hvar; refine (le_weightedMean_iff hw hne).mpr (not_lt.mp fun hneg ↦ ?_)
  linarith [mul_pos_of_neg_of_neg (by linarith : -(δ / 2) < 0) hneg]

/-- Lower-set level-slice optimality bound for `antitoneLSE`. -/
theorem weightedMean_inter_levelFinset_antitoneLSE_le [DecidableEq ι]
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {L : Finset ι} (hL : L ∈ inducedLowerSets x) {ξ : ℝ}
    (hne : (L ∩ levelFinset (antitoneLSE x w z) ξ).Nonempty) :
    weightedMean w z (L ∩ levelFinset (antitoneLSE x w z) ξ) ≤ ξ := by
  have hU : L ∈ inducedUpperSets (OrderDual.toDual ∘ x) :=
    inducedLowerSets_eq_inducedUpperSets_toDual x ▸ hL
  have hne' : (L ∩ levelFinset (antitoneLSE (OrderDual.toDual ∘ x) w (-z)) (-ξ)).Nonempty := by
    rwa [antitoneLSE_toDual_neg, levelFinset_neg]
  have h := weightedMean_inter_levelFinset_antitoneLSE_ge hw hU hne'
  rw [antitoneLSE_toDual_neg, levelFinset_neg, weightedMean_neg] at h; linarith

/-- Level-set optimality characterization (Characterization II) of `antitoneLSE`. -/
theorem eq_antitoneLSE_iff_levelFinset [DecidableEq ι]
    {x : ι → X} {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    f = antitoneLSE x w z ↔
      f ∈ antitoneCone x ∧
      ∀ ξ ∈ Finset.univ.image f,
        (∀ U ∈ inducedUpperSets x, (U ∩ levelFinset f ξ).Nonempty →
          ξ ≤ weightedMean w z (U ∩ levelFinset f ξ)) ∧
        (∀ L ∈ inducedLowerSets x, (L ∩ levelFinset f ξ).Nonempty →
          weightedMean w z (L ∩ levelFinset f ξ) ≤ ξ) := by
  refine ⟨?_, fun ⟨hf, hlevel⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨antitoneLSE_mem_antitoneCone x w z, fun _ _ ↦
      ⟨fun _ hU hne ↦ weightedMean_inter_levelFinset_antitoneLSE_ge hw hU hne,
       fun _ hL hne ↦ weightedMean_inter_levelFinset_antitoneLSE_le hw hL hne⟩⟩
  · rw [eq_antitoneLSE_iff_variational hw]; refine ⟨hf, fun g hg ↦ ?_⟩
    rw [sum_univ_eq_sum_image_levelFinset f]; refine Finset.sum_nonpos fun ξ hξ ↦ ?_
    obtain ⟨hU_ge, hL_le⟩ := hlevel ξ hξ; let S := levelFinset f ξ
    have hsplit : ∑ j ∈ S, w j * (z j - f j) * (g j - f j) =
        (∑ j ∈ S, w j * (z j - ξ) * max (g j - ξ) 0) +
          ∑ j ∈ S, (-(w j * (z j - ξ))) * max (ξ - g j) 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mem_levelFinset_iff.mp hj]; rcases le_total ξ (g j) with hle | hle
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    rw [hsplit]; refine add_nonpos ?_ ?_
    · refine sum_mul_nonneg_le_zero_of_filter_ge_le_zero S (fun j ↦ w j * (z j - ξ)) _ _ rfl
        (fun _ _ ↦ le_max_right _ 0) fun t ht ↦ ?_
      have hflt : S.filter (fun j ↦ t ≤ max (g j - ξ) 0) = geFinset g (ξ + t) ∩ S := by
        ext j; simp only [Finset.mem_filter, Finset.mem_inter, mem_geFinset_iff]
        exact ⟨fun ⟨hj, hm⟩ ↦ ⟨(le_max_iff.mp hm).elim (fun _ ↦ by linarith)
          (fun h2 ↦ absurd h2 (not_le_of_gt ht)), hj⟩,
          fun ⟨_, hj⟩ ↦ ⟨hj, le_max_of_le_left (by linarith)⟩⟩
      rw [hflt]; rcases (geFinset g (ξ + t) ∩ S).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty]
      · exact (weightedMean_le_iff hw hne).mp
          (hL_le (geFinset g (ξ + t)) (geFinset_mem_inducedLowerSets hg (ξ + t)) hne)
    · refine sum_mul_nonneg_le_zero_of_filter_ge_le_zero S (fun j ↦ -(w j * (z j - ξ))) _ _ rfl
        (fun _ _ ↦ le_max_right _ 0) fun t ht ↦ ?_
      have hflt : S.filter (fun j ↦ t ≤ max (ξ - g j) 0) = leFinset g (ξ - t) ∩ S := by
        ext j; simp only [Finset.mem_filter, Finset.mem_inter, mem_leFinset_iff]
        exact ⟨fun ⟨hj, hm⟩ ↦ ⟨(le_max_iff.mp hm).elim (fun _ ↦ by linarith)
          (fun h2 ↦ absurd h2 (not_le_of_gt ht)), hj⟩,
          fun ⟨_, hj⟩ ↦ ⟨hj, le_max_of_le_left (by linarith)⟩⟩
      rw [hflt, Finset.sum_neg_distrib, neg_nonpos]
      rcases (leFinset g (ξ - t) ∩ S).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty]
      · exact (le_weightedMean_iff hw hne).mp
          (hU_ge (leFinset g (ξ - t)) (leFinset_mem_inducedUpperSets hg (ξ - t)) hne)

/-- Upper-set formulation of Characterization II. -/
theorem eq_antitoneLSE_iff_levelFinset_upper [DecidableEq ι]
    {x : ι → X} {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    f = antitoneLSE x w z ↔
      f ∈ antitoneCone x ∧ ∀ ξ ∈ Finset.univ.image f,
        weightedMean w z (levelFinset f ξ) = ξ ∧
        ∀ U ∈ inducedUpperSets x, (U ∩ levelFinset f ξ).Nonempty →
          ξ ≤ weightedMean w z (U ∩ levelFinset f ξ) := by
  rw [eq_antitoneLSE_iff_levelFinset hw]
  refine and_congr_right fun _ ↦ forall₂_congr fun ξ hξ ↦ ⟨fun ⟨hU, hL⟩ ↦ ?_, fun ⟨hcal, hU⟩ ↦ ?_⟩
  · rcases Finset.mem_image.mp hξ with ⟨j, _, hj⟩
    have hne : (Finset.univ ∩ levelFinset f ξ).Nonempty :=
      ⟨j, by rw [Finset.univ_inter]; exact mem_levelFinset_iff.mpr hj⟩
    have hle := hL Finset.univ (univ_mem_inducedLowerSets x) hne
    have hge := hU Finset.univ (univ_mem_inducedUpperSets x) hne
    rw [Finset.univ_inter] at hle hge; exact ⟨le_antisymm hle hge, hU⟩
  · refine ⟨hU, fun L hL hneL ↦ ?_⟩
    have hLne : (levelFinset f ξ).Nonempty :=
      ⟨hneL.choose, (Finset.mem_inter.mp hneL.choose_spec).2⟩
    have htot := le_antisymm ((weightedMean_le_iff hw hLne).mp hcal.le)
      ((le_weightedMean_iff hw hLne).mp hcal.ge)
    have hpart : (∑ j ∈ L ∩ levelFinset f ξ, w j * (z j - ξ)) +
        (∑ j ∈ Lᶜ ∩ levelFinset f ξ, w j * (z j - ξ)) = 0 := by
      have hunion : L ∩ levelFinset f ξ ∪ Lᶜ ∩ levelFinset f ξ = levelFinset f ξ := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1), hunion, htot]
    have hcompl : 0 ≤ ∑ j ∈ Lᶜ ∩ levelFinset f ξ, w j * (z j - ξ) := by
      rcases (Lᶜ ∩ levelFinset f ξ).eq_empty_or_nonempty with hemp | hneLc
      · rw [hemp, Finset.sum_empty]
      · exact (le_weightedMean_iff hw hneLc).mp
          (hU Lᶜ (mem_inducedLowerSets_iff_compl_mem_inducedUpperSets.mp hL) hneLc)
    exact (weightedMean_le_iff hw hneL).mpr (by linarith)

/-- Lower-set formulation of Characterization II. -/
theorem eq_antitoneLSE_iff_levelFinset_lower [DecidableEq ι]
    {x : ι → X} {w z f : ι → ℝ} (hw : ∀ j, 0 < w j) :
    f = antitoneLSE x w z ↔
      f ∈ antitoneCone x ∧ ∀ ξ ∈ Finset.univ.image f,
        weightedMean w z (levelFinset f ξ) = ξ ∧
        ∀ L ∈ inducedLowerSets x, (L ∩ levelFinset f ξ).Nonempty →
          weightedMean w z (L ∩ levelFinset f ξ) ≤ ξ := by
  have h := eq_antitoneLSE_iff_levelFinset_upper (x := OrderDual.toDual ∘ x) (z := -z) (f := -f) hw
  have h1 : (-f = antitoneLSE (OrderDual.toDual ∘ x) w (-z)) ↔ f = antitoneLSE x w z := by
    rw [antitoneLSE_toDual_neg, neg_inj]
  have h2 : (-f ∈ antitoneCone (OrderDual.toDual ∘ x)) ↔ f ∈ antitoneCone x := by
    rw [← isotoneCone_eq_antitoneCone_toDual, neg_mem_isotoneCone_iff]
  have himg : Finset.univ.image (-f) = (Finset.univ.image f).image (- ·) := by
    ext η; simp only [Finset.mem_image, Finset.mem_univ, true_and, Pi.neg_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨f j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
  rw [h1, h2, himg, Finset.forall_mem_image] at h
  refine h.trans (and_congr_right fun _ ↦ forall₂_congr fun ξ _ ↦ ?_)
  rw [levelFinset_neg, weightedMean_neg, neg_inj, inducedLowerSets_eq_inducedUpperSets_toDual]
  exact and_congr_right fun _ ↦ forall₂_congr fun L _ ↦ imp_congr_right fun _ ↦ by
    rw [weightedMean_neg, neg_le_neg_iff]

/-- Exact level-set calibration: `weightedMean w z (levelFinset (antitoneLSE x w z) ξ) = ξ`. -/
theorem weightedMean_levelFinset_antitoneLSE
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j) {ξ : ℝ}
    (hne : (levelFinset (antitoneLSE x w z) ξ).Nonempty) :
    weightedMean w z (levelFinset (antitoneLSE x w z) ξ) = ξ := by
  classical
  obtain ⟨j, hj⟩ := hne
  have himg := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, mem_levelFinset_iff.mp hj⟩
  exact (((eq_antitoneLSE_iff_levelFinset_upper (f := antitoneLSE x w z) hw).mp rfl).2 ξ himg).1

/-- Exact level-set calibration evaluated at `antitoneLSE x w z j`. -/
theorem weightedMean_levelFinset_antitoneLSE_apply
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j) (j : ι) :
    weightedMean w z (levelFinset (antitoneLSE x w z) (antitoneLSE x w z j)) =
      antitoneLSE x w z j :=
  weightedMean_levelFinset_antitoneLSE hw ⟨j, mem_levelFinset_iff.mpr rfl⟩

/-- Orthogonality of `z - antitoneLSE x w z` against `φ ∘ antitoneLSE x w z` for any `φ`. -/
theorem sum_mul_comp_antitoneLSE_mul_sub_eq_zero
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j) (φ : ℝ → ℝ) :
    ∑ j, w j * φ (antitoneLSE x w z j) * (z j - antitoneLSE x w z j) = 0 := by
  let f := antitoneLSE x w z; rw [sum_univ_eq_sum_image_levelFinset f]
  refine Finset.sum_eq_zero fun ξ hξ ↦ ?_; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hξ
  have hne : (levelFinset f ξ).Nonempty := ⟨j, mem_levelFinset_iff.mpr hj⟩
  have hcal := weightedMean_levelFinset_antitoneLSE (x := x) (z := z) hw hne
  have hres := le_antisymm ((weightedMean_le_iff hw hne).mp hcal.le)
    ((le_weightedMean_iff hw hne).mp hcal.ge)
  calc ∑ i ∈ levelFinset f ξ, w i * φ (f i) * (z i - f i) =
      ∑ i ∈ levelFinset f ξ, φ ξ * (w i * (z i - ξ)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [mem_levelFinset_iff.mp hi]; ring
    _ = φ ξ * ∑ i ∈ levelFinset f ξ, w i * (z i - ξ) := by rw [← Finset.mul_sum]
    _ = 0 := by rw [hres, mul_zero]

/-- Sublevel convex-combination upper bound on `L ∩ leFinset (antitoneLSE x w z) ξ`. -/
theorem weightedMean_inter_leFinset_antitoneLSE_le [DecidableEq ι]
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {L : Finset ι} (hL : L ∈ inducedLowerSets x) {ξ : ℝ}
    (hne : (L ∩ leFinset (antitoneLSE x w z) ξ).Nonempty) :
    weightedMean w z (L ∩ leFinset (antitoneLSE x w z) ξ) ≤ ξ := by
  let f := antitoneLSE x w z; refine (weightedMean_le_iff hw hne).mpr ?_
  rw [sum_eq_sum_image_inter_levelFinset f (L ∩ leFinset f ξ)]
  refine Finset.sum_nonpos fun η _ ↦ ?_; by_cases hη : η ≤ ξ
  · have heq : (L ∩ leFinset f ξ) ∩ levelFinset f η = L ∩ levelFinset f η := by
      ext j; simp only [Finset.mem_inter, mem_leFinset_iff, mem_levelFinset_iff]
      exact ⟨fun ⟨⟨hjL, _⟩, hjη⟩ ↦ ⟨hjL, hjη⟩, fun ⟨hjL, hjη⟩ ↦ ⟨⟨hjL, hjη.symm ▸ hη⟩, hjη⟩⟩
    rw [heq]; rcases (L ∩ levelFinset f η).eq_empty_or_nonempty with hemp | hneη
    · rw [hemp, Finset.sum_empty]
    · exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (sub_le_sub_left hη (z j)) (hw j).le).trans
        ((weightedMean_le_iff hw hneη).mp
          (weightedMean_inter_levelFinset_antitoneLSE_le hw hL hneη))
  · have hemp : (L ∩ leFinset f ξ) ∩ levelFinset f η = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
        simp only [Finset.mem_inter, mem_leFinset_iff, mem_levelFinset_iff] at hj
        exact hη (hj.2 ▸ hj.1.2)
    rw [hemp, Finset.sum_empty]

/-- Specialization of `weightedMean_inter_leFinset_antitoneLSE_le` at `antitoneLSE x w z i`. -/
theorem weightedMean_inter_leFinset_antitoneLSE_apply_le [DecidableEq ι]
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {L : Finset ι} (hL : L ∈ inducedLowerSets x) {i : ι} (hi : i ∈ L) :
    weightedMean w z (L ∩ leFinset (antitoneLSE x w z) (antitoneLSE x w z i)) ≤
      antitoneLSE x w z i :=
  weightedMean_inter_leFinset_antitoneLSE_le hw hL
    ⟨i, Finset.mem_inter.mpr ⟨hi, mem_leFinset_iff.mpr le_rfl⟩⟩

/-- Superlevel convex-combination lower bound on `U ∩ geFinset (antitoneLSE x w z) ξ`. -/
theorem le_weightedMean_inter_geFinset_antitoneLSE [DecidableEq ι]
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {U : Finset ι} (hU : U ∈ inducedUpperSets x) {ξ : ℝ}
    (hne : (U ∩ geFinset (antitoneLSE x w z) ξ).Nonempty) :
    ξ ≤ weightedMean w z (U ∩ geFinset (antitoneLSE x w z) ξ) := by
  have hL : U ∈ inducedLowerSets (OrderDual.toDual ∘ x) := by
    rw [inducedLowerSets_eq_inducedUpperSets_toDual]
    simpa only [mem_inducedUpperSets_iff, isInducedUpperSet_iff, Function.comp_apply,
      OrderDual.toDual_le_toDual] using hU
  have hge_eq : geFinset (antitoneLSE x w z) ξ =
      leFinset (antitoneLSE (OrderDual.toDual ∘ x) w (-z)) (-ξ) := by
    ext j; simp only [mem_geFinset_iff, mem_leFinset_iff, antitoneLSE_toDual_neg,
      Pi.neg_apply, neg_le_neg_iff]
  have hne' : (U ∩ leFinset (antitoneLSE (OrderDual.toDual ∘ x) w (-z)) (-ξ)).Nonempty := by
    rwa [← hge_eq]
  have h := weightedMean_inter_leFinset_antitoneLSE_le hw hL hne'
  rw [← hge_eq, weightedMean_neg] at h; linarith

/-- Specialization of `le_weightedMean_inter_geFinset_antitoneLSE` at `antitoneLSE x w z i`. -/
theorem apply_le_weightedMean_inter_geFinset_antitoneLSE [DecidableEq ι]
    {x : ι → X} {w z : ι → ℝ} (hw : ∀ j, 0 < w j)
    {U : Finset ι} (hU : U ∈ inducedUpperSets x) {i : ι} (hi : i ∈ U) :
    antitoneLSE x w z i ≤
      weightedMean w z (U ∩ geFinset (antitoneLSE x w z) (antitoneLSE x w z i)) :=
  le_weightedMean_inter_geFinset_antitoneLSE hw hU
    ⟨i, Finset.mem_inter.mpr ⟨hi, mem_geFinset_iff.mpr le_rfl⟩⟩

end LevelSetCharacterization

/-! ### Robertson--Wright--Dykstra min--max and max--min duality (Characterization I) -/

section MinMaxDuality
variable {ι X : Type*} [LE X] [Fintype ι]

/-- Induced upper subsets `U ∈ inducedUpperSets x` containing `j`. -/
noncomputable def upperSetsContaining (x : ι → X) (j : ι) : Finset (Finset ι) :=
  @Finset.filter _ (fun U ↦ j ∈ U) (Classical.decPred _) (inducedUpperSets x)

/-- Definitional expansion of `upperSetsContaining`. -/
theorem upperSetsContaining_def (x : ι → X) (j : ι) :
    upperSetsContaining x j =
      @Finset.filter _ (fun U ↦ j ∈ U) (Classical.decPred _) (inducedUpperSets x) := rfl

@[simp, grind =] theorem mem_upperSetsContaining_iff {x : ι → X} {j : ι} {U : Finset ι} :
    U ∈ upperSetsContaining x j ↔ U ∈ inducedUpperSets x ∧ j ∈ U := by
  simp only [upperSetsContaining_def, Finset.mem_filter]

/-- Induced lower subsets `L ∈ inducedLowerSets x` containing `j`. -/
noncomputable def lowerSetsContaining (x : ι → X) (j : ι) : Finset (Finset ι) :=
  @Finset.filter _ (fun L ↦ j ∈ L) (Classical.decPred _) (inducedLowerSets x)

/-- Definitional expansion of `lowerSetsContaining`. -/
theorem lowerSetsContaining_def (x : ι → X) (j : ι) :
    lowerSetsContaining x j =
      @Finset.filter _ (fun L ↦ j ∈ L) (Classical.decPred _) (inducedLowerSets x) := rfl

@[simp, grind =] theorem mem_lowerSetsContaining_iff {x : ι → X} {j : ι} {L : Finset ι} :
    L ∈ lowerSetsContaining x j ↔ L ∈ inducedLowerSets x ∧ j ∈ L := by
  simp only [lowerSetsContaining_def, Finset.mem_filter]

/-- `Finset.univ` belongs to `upperSetsContaining x j`. -/
theorem univ_mem_upperSetsContaining (x : ι → X) (j : ι) : Finset.univ ∈ upperSetsContaining x j :=
  mem_upperSetsContaining_iff.mpr ⟨univ_mem_inducedUpperSets x, Finset.mem_univ j⟩

/-- `upperSetsContaining x j` is nonempty. -/
theorem upperSetsContaining_nonempty (x : ι → X) (j : ι) : (upperSetsContaining x j).Nonempty :=
  ⟨Finset.univ, univ_mem_upperSetsContaining x j⟩

/-- `Finset.univ` belongs to `lowerSetsContaining x j`. -/
theorem univ_mem_lowerSetsContaining (x : ι → X) (j : ι) : Finset.univ ∈ lowerSetsContaining x j :=
  mem_lowerSetsContaining_iff.mpr ⟨univ_mem_inducedLowerSets x, Finset.mem_univ j⟩

/-- `lowerSetsContaining x j` is nonempty. -/
theorem lowerSetsContaining_nonempty (x : ι → X) (j : ι) : (lowerSetsContaining x j).Nonempty :=
  ⟨Finset.univ, univ_mem_lowerSetsContaining x j⟩

/-- Order-duality identity `lowerSetsContaining x j = upperSetsContaining (toDual ∘ x) j`. -/
theorem lowerSetsContaining_eq_upperSetsContaining_toDual (x : ι → X) (j : ι) :
    lowerSetsContaining x j = upperSetsContaining (OrderDual.toDual ∘ x) j := by
  ext L; rw [mem_lowerSetsContaining_iff, mem_upperSetsContaining_iff,
    inducedLowerSets_eq_inducedUpperSets_toDual]

/-- Any `U ∈ upperSetsContaining x j` and `L ∈ lowerSetsContaining x j` intersect nontrivially. -/
theorem inter_nonempty_of_mem_upperSetsContaining_of_mem_lowerSetsContaining [DecidableEq ι]
    {x : ι → X} {j : ι} {U L : Finset ι}
    (hU : U ∈ upperSetsContaining x j) (hL : L ∈ lowerSetsContaining x j) : (U ∩ L).Nonempty :=
  ⟨j, Finset.mem_inter.mpr
    ⟨(mem_upperSetsContaining_iff.mp hU).2, (mem_lowerSetsContaining_iff.mp hL).2⟩⟩

private lemma leFinset_mem_upperSetsContaining (x : ι → X) (w z : ι → ℝ) (j : ι) :
    leFinset (antitoneLSE x w z) (antitoneLSE x w z j) ∈ upperSetsContaining x j :=
  mem_upperSetsContaining_iff.mpr ⟨leFinset_mem_inducedUpperSets
    (antitoneLSE_mem_antitoneCone x w z) _, mem_leFinset_iff.mpr le_rfl⟩

private lemma geFinset_mem_lowerSetsContaining (x : ι → X) (w z : ι → ℝ) (j : ι) :
    geFinset (antitoneLSE x w z) (antitoneLSE x w z j) ∈ lowerSetsContaining x j :=
  mem_lowerSetsContaining_iff.mpr ⟨geFinset_mem_inducedLowerSets
    (antitoneLSE_mem_antitoneCone x w z) _, mem_geFinset_iff.mpr le_rfl⟩

/-- Robertson--Wright--Dykstra $\min$--$\max$ representation of `antitoneLSE`. -/
theorem antitoneLSE_eq_inf'_sup' [DecidableEq ι]
    {x : ι → X} {w : ι → ℝ} (hw : ∀ k, 0 < w k) (z : ι → ℝ) (j : ι) :
    antitoneLSE x w z j =
      (upperSetsContaining x j).inf' (upperSetsContaining_nonempty x j) fun U ↦
        (lowerSetsContaining x j).sup' (lowerSetsContaining_nonempty x j) fun L ↦
          weightedMean w z (U ∩ L) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun U hU ↦ le_trans (apply_le_weightedMean_inter_geFinset_antitoneLSE
      hw (mem_upperSetsContaining_iff.mp hU).1 (mem_upperSetsContaining_iff.mp hU).2)
      (Finset.le_sup' (fun L ↦ weightedMean w z (U ∩ L)) (geFinset_mem_lowerSetsContaining x w z j))
  · refine le_trans (Finset.inf'_le _ (leFinset_mem_upperSetsContaining x w z j))
      (Finset.sup'_le _ _ fun L hL ↦ ?_); rw [Finset.inter_comm]
    exact weightedMean_inter_leFinset_antitoneLSE_apply_le hw
      (mem_lowerSetsContaining_iff.mp hL).1 (mem_lowerSetsContaining_iff.mp hL).2

/-- Robertson--Wright--Dykstra $\max$--$\min$ representation of `antitoneLSE`. -/
theorem antitoneLSE_eq_sup'_inf' [DecidableEq ι]
    {x : ι → X} {w : ι → ℝ} (hw : ∀ k, 0 < w k) (z : ι → ℝ) (j : ι) :
    antitoneLSE x w z j =
      (lowerSetsContaining x j).sup' (lowerSetsContaining_nonempty x j) fun L ↦
        (upperSetsContaining x j).inf' (upperSetsContaining_nonempty x j) fun U ↦
          weightedMean w z (L ∩ U) := by
  refine le_antisymm ?_ ?_
  · refine le_trans (Finset.le_inf' _ _ fun U hU ↦ ?_)
      (Finset.le_sup' (fun L ↦ (upperSetsContaining x j).inf' (upperSetsContaining_nonempty x j)
        fun U ↦ weightedMean w z (L ∩ U)) (geFinset_mem_lowerSetsContaining x w z j))
    rw [Finset.inter_comm]; exact apply_le_weightedMean_inter_geFinset_antitoneLSE hw
      (mem_upperSetsContaining_iff.mp hU).1 (mem_upperSetsContaining_iff.mp hU).2
  · refine Finset.sup'_le _ _ fun L hL ↦
      le_trans (Finset.inf'_le _ (leFinset_mem_upperSetsContaining x w z j)) ?_
    exact weightedMean_inter_leFinset_antitoneLSE_apply_le hw
      (mem_lowerSetsContaining_iff.mp hL).1 (mem_lowerSetsContaining_iff.mp hL).2

private lemma neg_inf'_eq_sup'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (φ : α → ℝ) :
    -(s.inf' hs φ) = s.sup' hs (fun a ↦ -φ a) :=
  le_antisymm (neg_le.mp (Finset.le_inf' hs φ fun _ ha ↦ neg_le.mp
    (Finset.le_sup' (fun b ↦ -φ b) ha))) (Finset.sup'_le hs _ fun _ ha ↦
    neg_le_neg (Finset.inf'_le φ ha))

private lemma neg_sup'_eq_inf'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty) (φ : α → ℝ) :
    -(s.sup' hs φ) = s.inf' hs (fun a ↦ -φ a) := by
  have h := neg_inf'_eq_sup'_neg s hs (fun a ↦ -φ a)
  simp only [neg_neg] at h; exact (neg_eq_iff_eq_neg.mp h).symm

/-- Dual $\max$--$\min$ representation of `isotoneLSE`. -/
theorem isotoneLSE_eq_sup'_inf' [DecidableEq ι]
    {x : ι → X} {w : ι → ℝ} (hw : ∀ k, 0 < w k) (z : ι → ℝ) (j : ι) :
    isotoneLSE x w z j =
      (upperSetsContaining x j).sup' (upperSetsContaining_nonempty x j) fun U ↦
        (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
          weightedMean w z (U ∩ L) := by
  rw [isotoneLSE_apply, antitoneLSE_eq_inf'_sup' hw (-z) j, neg_inf'_eq_sup'_neg]
  refine Finset.sup'_congr (upperSetsContaining_nonempty x j) rfl fun U _ ↦ ?_
  rw [neg_sup'_eq_inf'_neg]; exact Finset.inf'_congr (lowerSetsContaining_nonempty x j) rfl
    fun L _ ↦ by rw [weightedMean_neg, neg_neg]

/-- Dual $\min$--$\max$ representation of `isotoneLSE`. -/
theorem isotoneLSE_eq_inf'_sup' [DecidableEq ι]
    {x : ι → X} {w : ι → ℝ} (hw : ∀ k, 0 < w k) (z : ι → ℝ) (j : ι) :
    isotoneLSE x w z j =
      (lowerSetsContaining x j).inf' (lowerSetsContaining_nonempty x j) fun L ↦
        (upperSetsContaining x j).sup' (upperSetsContaining_nonempty x j) fun U ↦
          weightedMean w z (L ∩ U) := by
  rw [isotoneLSE_apply, antitoneLSE_eq_sup'_inf' hw (-z) j, neg_sup'_eq_inf'_neg]
  refine Finset.inf'_congr (lowerSetsContaining_nonempty x j) rfl fun L _ ↦ ?_
  rw [neg_inf'_eq_sup'_neg]; exact Finset.sup'_congr (upperSetsContaining_nonempty x j) rfl
    fun U _ ↦ by rw [weightedMean_neg, neg_neg]

/-- Coordinatewise order monotonicity of `antitoneLSE` in the response vector `z`. -/
theorem antitoneLSE_mono {x : ι → X} {w z₁ z₂ : ι → ℝ} (hw : ∀ k, 0 < w k)
    (hz : ∀ k, z₁ k ≤ z₂ k) (j : ι) : antitoneLSE x w z₁ j ≤ antitoneLSE x w z₂ j := by
  classical
  rw [antitoneLSE_eq_inf'_sup' hw z₁ j, antitoneLSE_eq_inf'_sup' hw z₂ j]
  refine Finset.le_inf' _ _ fun U hU ↦ le_trans (Finset.inf'_le _ hU)
    (Finset.sup'_le _ _ fun L hL ↦ le_trans ?_
      (Finset.le_sup' (fun L' ↦ weightedMean w z₂ (U ∩ L')) hL))
  exact weightedMean_mono (fun k _ ↦ (hw k).le) (fun k _ ↦ hz k)

/-- Coordinatewise order monotonicity of `isotoneLSE` in the response vector `z`. -/
theorem isotoneLSE_mono {x : ι → X} {w z₁ z₂ : ι → ℝ} (hw : ∀ k, 0 < w k)
    (hz : ∀ k, z₁ k ≤ z₂ k) (j : ι) : isotoneLSE x w z₁ j ≤ isotoneLSE x w z₂ j := by
  simp only [isotoneLSE_apply, neg_le_neg_iff]
  exact antitoneLSE_mono hw (fun k ↦ neg_le_neg (hz k)) j

/-- $L^{\infty}$ non-expansiveness of `antitoneLSE`. -/
theorem abs_antitoneLSE_sub_le {x : ι → X} {w z₁ z₂ : ι → ℝ} (hw : ∀ k, 0 < w k)
    {c : ℝ} (hc : 0 ≤ c) (hz : ∀ k, |z₁ k - z₂ k| ≤ c) (j : ι) :
    |antitoneLSE x w z₁ j - antitoneLSE x w z₂ j| ≤ c := by
  rcases eq_or_lt_of_le hc with rfl | _hc_pos
  · have hz_eq : z₁ = z₂ := by ext k; exact sub_eq_zero.mp (abs_nonpos_iff.mp (hz k))
    rw [hz_eq, sub_self, abs_zero]
  · have h_up : antitoneLSE x w z₁ j ≤ antitoneLSE x w z₂ j + c := by
      rw [← congrFun (antitoneLSE_add_const hw z₂ c) j]
      exact antitoneLSE_mono hw (fun k ↦ by linarith [(abs_le.mp (hz k)).2]) j
    have h_lo : antitoneLSE x w z₂ j - c ≤ antitoneLSE x w z₁ j := by
      calc antitoneLSE x w z₂ j - c = antitoneLSE x w (fun k ↦ z₂ k + (-c)) j := by
            rw [antitoneLSE_add_const hw z₂ (-c)]; ring
        _ ≤ antitoneLSE x w z₁ j :=
            antitoneLSE_mono hw (fun k ↦ by linarith [(abs_le.mp (hz k)).1]) j
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end MinMaxDuality

/-! ### Ordered interval-block reduction, level-set blocks, and violator pooling -/

section IntervalBlocks

/-- An ordered interval-block partition of `Fin m` into `numBlocks` contiguous nonempty half-open
intervals `[bound s, bound (s + 1))` with `0 = bound 0 < bound 1 < ... < bound numBlocks = m`. -/
@[ext] structure IntervalBlockPartition (m : ℕ) where
  /-- Number of nonempty interval blocks. -/
  numBlocks : ℕ
  /-- Strictly increasing boundary indices `0 = bound 0 < ... < bound numBlocks = m`. -/
  bound : Fin (numBlocks + 1) → ℕ
  /-- Left endpoint condition `bound 0 = 0`. -/
  bound_zero : bound 0 = 0
  /-- Right endpoint condition `bound (Fin.last numBlocks) = m`. -/
  bound_last : bound (Fin.last numBlocks) = m
  /-- Strict monotonicity of the boundary indices. -/
  strictMono_bound : StrictMono bound

namespace IntervalBlockPartition
variable {m : ℕ}

/-- Positivity of `P.numBlocks` when `0 < m`. -/
theorem numBlocks_pos (P : IntervalBlockPartition m) (hm : 0 < m) : 0 < P.numBlocks := by
  by_contra h0; have hnum := Nat.eq_zero_of_not_pos h0
  have hlast : (Fin.last P.numBlocks : Fin (P.numBlocks + 1)) = 0 := by
    ext; simp only [Fin.val_last, Fin.val_zero, hnum]
  have heq : m = 0 := by rw [← P.bound_last, hlast, P.bound_zero]
  omega

/-- Upper bound `P.bound t ≤ m`. -/
theorem bound_le_last (P : IntervalBlockPartition m) (t : Fin (P.numBlocks + 1)) : P.bound t ≤ m :=
  le_trans (P.strictMono_bound.monotone (Fin.le_last t)) P.bound_last.le

private lemma bound_succ_le_castSucc (P : IntervalBlockPartition m) {u v : Fin P.numBlocks}
    (h : u < v) : P.bound u.succ ≤ P.bound v.castSucc :=
  P.strictMono_bound.monotone (show u.succ ≤ v.castSucc from Fin.le_def.mpr h)

/-- The `s`-th interval block `{j : Fin m | P.bound s.castSucc ≤ j.1 ∧ j.1 < P.bound s.succ}`. -/
def block (P : IntervalBlockPartition m) (s : Fin P.numBlocks) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ P.bound s.castSucc ≤ j.val ∧ j.val < P.bound s.succ

/-- Definitional expansion of `P.block`. -/
theorem block_def (P : IntervalBlockPartition m) (s : Fin P.numBlocks) :
    P.block s = Finset.univ.filter fun j ↦ P.bound s.castSucc ≤ j.val ∧
        j.val < P.bound s.succ := rfl

@[simp, grind =] theorem mem_block_iff (P : IntervalBlockPartition m)
    {s : Fin P.numBlocks} {j : Fin m} :
    j ∈ P.block s ↔ P.bound s.castSucc ≤ j.val ∧ j.val < P.bound s.succ := by
  simp only [block_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every block `P.block s` is nonempty. -/
theorem block_nonempty (P : IntervalBlockPartition m) (s : Fin P.numBlocks) :
    (P.block s).Nonempty :=
  let hlt := P.strictMono_bound (Fin.castSucc_lt_succ : s.castSucc < s.succ)
  ⟨⟨P.bound s.castSucc, lt_of_lt_of_le hlt (P.bound_le_last s.succ)⟩,
    (P.mem_block_iff).mpr ⟨le_rfl, hlt⟩⟩

/-- Distinct blocks `P.block s₁` and `P.block s₂` (`s₁ ≠ s₂`) are disjoint. -/
theorem disjoint_block (P : IntervalBlockPartition m) {s₁ s₂ : Fin P.numBlocks} (h : s₁ ≠ s₂) :
    Disjoint (P.block s₁) (P.block s₂) := by
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_; rw [P.mem_block_iff] at hj₁ hj₂
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have := P.bound_succ_le_castSucc hlt; omega
  · have := P.bound_succ_le_castSucc hgt; omega

/-- Every index `j : Fin m` belongs to some block `P.block s`. -/
theorem exists_mem_block (P : IntervalBlockPartition m) (j : Fin m) :
    ∃ s : Fin P.numBlocks, j ∈ P.block s := by
  have h0 := P.numBlocks_pos (Nat.zero_lt_of_lt j.isLt)
  let S := Finset.univ.filter fun s : Fin P.numBlocks ↦ P.bound s.castSucc ≤ j.val
  have hSne : S.Nonempty := ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show (⟨0, h0⟩ : Fin P.numBlocks).castSucc = 0 from Fin.ext rfl, P.bound_zero]
    exact Nat.zero_le _⟩⟩
  let s := S.max' hSne
  refine ⟨s, (P.mem_block_iff).mpr ⟨(Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩⟩
  by_contra hnot; have hle := Nat.le_of_not_lt hnot
  by_cases hs1 : s.val + 1 < P.numBlocks
  · let s' : Fin P.numBlocks := ⟨s.val + 1, hs1⟩
    exact Nat.lt_irrefl s.val (Nat.lt_of_lt_of_le (Nat.lt_succ_self s.val)
      (Finset.le_max' S s' (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rwa [show s'.castSucc = s.succ from Fin.ext rfl]⟩)))
  · rw [show s.succ = Fin.last P.numBlocks from Fin.ext (by simp; omega), P.bound_last] at hle
    exact absurd hle (Nat.not_le_of_gt j.isLt)

/-- The blocks `P.block s` partition `Finset.univ`. -/
theorem biUnion_block_eq_univ (P : IntervalBlockPartition m) :
    Finset.univ.biUnion P.block = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun j ↦
    let ⟨s, hs⟩ := P.exists_mem_block j; Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hs⟩

/-- The unique block index `s : Fin P.numBlocks` containing `j : Fin m`. -/
noncomputable def blockOfIndex (P : IntervalBlockPartition m) (j : Fin m) : Fin P.numBlocks :=
  (P.exists_mem_block j).choose

/-- Definitional expansion of `P.blockOfIndex`. -/
theorem blockOfIndex_def (P : IntervalBlockPartition m) (j : Fin m) :
    P.blockOfIndex j = (P.exists_mem_block j).choose := rfl

/-- Membership `j ∈ P.block (P.blockOfIndex j)`. -/
theorem mem_block_blockOfIndex (P : IntervalBlockPartition m) (j : Fin m) :
    j ∈ P.block (P.blockOfIndex j) := (P.exists_mem_block j).choose_spec

/-- Uniqueness of the block containing `j`. -/
theorem eq_blockOfIndex_of_mem (P : IntervalBlockPartition m) {j : Fin m} {s : Fin P.numBlocks}
    (hj : j ∈ P.block s) : s = P.blockOfIndex j := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint_block hne) hj (P.mem_block_blockOfIndex j)

/-- Membership in `P.block s` characterized by `P.blockOfIndex j = s`. -/
@[grind =] theorem mem_block_iff_blockOfIndex_eq (P : IntervalBlockPartition m)
    {j : Fin m} {s : Fin P.numBlocks} : j ∈ P.block s ↔ P.blockOfIndex j = s :=
  ⟨fun h ↦ (P.eq_blockOfIndex_of_mem h).symm, fun h ↦ h ▸ P.mem_block_blockOfIndex j⟩

/-- Monotonicity of `P.blockOfIndex`. -/
theorem blockOfIndex_mono (P : IntervalBlockPartition m) : Monotone P.blockOfIndex := by
  intro i j hij; by_contra hlt; push Not at hlt
  have hi := (P.mem_block_iff).mp (P.mem_block_blockOfIndex i)
  have hj := (P.mem_block_iff).mp (P.mem_block_blockOfIndex j)
  have := P.bound_succ_le_castSucc hlt; have hij' : i.val ≤ j.val := hij; omega

/-- Set of vectors `f : Fin m → ℝ` constant on every block `P.block s`. -/
def blockConstSet (P : IntervalBlockPartition m) : Set (Fin m → ℝ) :=
  {f | ∀ s, ∀ i ∈ P.block s, ∀ j ∈ P.block s, f i = f j}

/-- Definitional expansion of `P.blockConstSet`. -/
theorem blockConstSet_def (P : IntervalBlockPartition m) :
    P.blockConstSet = {f | ∀ s, ∀ i ∈ P.block s, ∀ j ∈ P.block s, f i = f j} := rfl

@[simp, grind =] theorem mem_blockConstSet_iff (P : IntervalBlockPartition m) {f : Fin m → ℝ} :
    f ∈ P.blockConstSet ↔ ∀ s, ∀ i ∈ P.block s, ∀ j ∈ P.block s, f i = f j := Iff.rfl

/-- Lift `φ : Fin P.numBlocks → ℝ` to a block-constant vector on `Fin m`. -/
noncomputable def expand (P : IntervalBlockPartition m) (φ : Fin P.numBlocks → ℝ) :
    Fin m → ℝ := fun j ↦ φ (P.blockOfIndex j)

/-- Definitional expansion of `P.expand`. -/
theorem expand_def (P : IntervalBlockPartition m) (φ : Fin P.numBlocks → ℝ) :
    P.expand φ = fun j ↦ φ (P.blockOfIndex j) := rfl

@[simp, grind =] theorem expand_apply (P : IntervalBlockPartition m) (φ : Fin P.numBlocks → ℝ)
    (j : Fin m) : P.expand φ j = φ (P.blockOfIndex j) := rfl

/-- Evaluation of `P.expand φ` on `j ∈ P.block s`. -/
theorem expand_apply_of_mem (P : IntervalBlockPartition m) (φ : Fin P.numBlocks → ℝ)
    {s : Fin P.numBlocks} {j : Fin m} (hj : j ∈ P.block s) : P.expand φ j = φ s := by
  rw [P.expand_apply, (P.eq_blockOfIndex_of_mem hj).symm]

/-- Membership `P.expand φ ∈ P.blockConstSet`. -/
theorem expand_mem_blockConstSet (P : IntervalBlockPartition m) (φ : Fin P.numBlocks → ℝ) :
    P.expand φ ∈ P.blockConstSet := fun _ _ hi _ hj ↦ by
  rw [P.expand_apply_of_mem φ hi, P.expand_apply_of_mem φ hj]

/-- Representation `f = P.expand φ` for `f ∈ P.blockConstSet`. -/
theorem eq_expand_of_mem_blockConstSet (P : IntervalBlockPartition m) {f : Fin m → ℝ}
    (hf : f ∈ P.blockConstSet) : ∃ φ : Fin P.numBlocks → ℝ, f = P.expand φ := by
  refine ⟨fun s ↦ f (P.block_nonempty s).choose, funext fun j ↦ ?_⟩; rw [P.expand_apply]
  exact (P.mem_blockConstSet_iff.mp hf) (P.blockOfIndex j) j (P.mem_block_blockOfIndex j)
    _ (P.block_nonempty (P.blockOfIndex j)).choose_spec

/-- Equivalence `P.expand φ ∈ antitoneCone id ↔ φ ∈ antitoneCone id`. -/
theorem expand_mem_antitoneCone_iff (P : IntervalBlockPartition m) (φ : Fin P.numBlocks → ℝ) :
    P.expand φ ∈ antitoneCone (id : Fin m → Fin m) ↔
      φ ∈ antitoneCone (id : Fin P.numBlocks → Fin P.numBlocks) := by
  simp only [mem_antitoneCone_iff, id_eq, expand_apply]
  refine ⟨fun h u v huv ↦ ?_, fun h _ _ hij ↦ h (P.blockOfIndex_mono hij)⟩
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · obtain ⟨i, hi⟩ := P.block_nonempty u; obtain ⟨j, hj⟩ := P.block_nonempty v
    have hi' := (P.mem_block_iff).mp hi; have hj' := (P.mem_block_iff).mp hj
    have hij : i ≤ j := Nat.le_of_lt
      (lt_of_lt_of_le hi'.2 (le_trans (P.bound_succ_le_castSucc hlt) hj'.1))
    rw [P.mem_block_iff_blockOfIndex_eq] at hi hj; rw [← hi, ← hj]; exact h hij

/-- Decomposition of `∑ j : Fin m, g j` into block sums. -/
theorem sum_univ_eq_sum_blocks (P : IntervalBlockPartition m) (g : Fin m → ℝ) :
    ∑ j, g j = ∑ s, ∑ j ∈ P.block s, g j := by
  rw [← P.biUnion_block_eq_univ, Finset.sum_biUnion]
  exact fun _ _ _ _ hne ↦ P.disjoint_block hne
end IntervalBlockPartition

/-- The singleton interval-block partition of `Fin m` into `m` blocks `[s, s + 1)`. -/
def singletonIntervalBlockPartition (m : ℕ) : IntervalBlockPartition m where
  numBlocks := m; bound t := t.val; bound_zero := rfl; bound_last := rfl
  strictMono_bound := Fin.val_strictMono

@[simp] theorem singletonIntervalBlockPartition_numBlocks (m : ℕ) :
    (singletonIntervalBlockPartition m).numBlocks = m := rfl

@[simp] theorem singletonIntervalBlockPartition_block {m : ℕ} (s : Fin m) :
    (singletonIntervalBlockPartition m).block s = {s} := by
  ext j; rw [(singletonIntervalBlockPartition m).mem_block_iff (s := s) (j := j),
    Finset.mem_singleton, Fin.ext_iff]
  change s.val ≤ j.val ∧ j.val < s.val + 1 ↔ j.val = s.val; omega

/-- Every `f : Fin m → ℝ` belongs to `(singletonIntervalBlockPartition m).blockConstSet`. -/
theorem mem_singletonIntervalBlockPartition_blockConstSet {m : ℕ} (f : Fin m → ℝ) :
    f ∈ (singletonIntervalBlockPartition m).blockConstSet := fun s i hi j hj ↦ by
  rw [IntervalBlockPartition.mem_block_iff] at hi hj
  exact congrArg f (Fin.ext (by change s.val ≤ i.val ∧ i.val < s.val + 1 at hi
                                change s.val ≤ j.val ∧ j.val < s.val + 1 at hj; omega))

/-- Pythagorean within- and between-block decomposition of `weightedSqLoss` on `P`. -/
theorem weightedSqLoss_expand {m : ℕ} (P : IntervalBlockPartition m)
    {w : Fin m → ℝ} (hw : ∀ j, 0 < w j) (z : Fin m → ℝ) (φ : Fin P.numBlocks → ℝ) :
    weightedSqLoss w z (P.expand φ) =
      weightedSqLoss (fun s ↦ setWeight w (P.block s)) (fun s ↦ weightedMean w z (P.block s)) φ +
        ∑ s, ∑ j ∈ P.block s, w j * (z j - weightedMean w z (P.block s)) ^ 2 := by
  rw [weightedSqLoss_def, weightedSqLoss_def, P.sum_univ_eq_sum_blocks, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; let μ := weightedMean w z (P.block s)
  have hmean : ∑ j ∈ P.block s, w j * (z j - μ) = 0 := by
    calc ∑ j ∈ P.block s, w j * (z j - μ) =
        (∑ j ∈ P.block s, w j * z j) - (∑ j ∈ P.block s, w j) * μ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [← setWeight_mul_weightedMean hw z (P.block s),
          ← setWeight_def w (P.block s), sub_self]
  calc ∑ j ∈ P.block s, w j * (z j - P.expand φ j) ^ 2 =
      ∑ j ∈ P.block s, w j * (z j - φ s) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [P.expand_apply_of_mem φ hj]
    _ = (∑ j ∈ P.block s, w j * (z j - μ) ^ 2) + 2 * (μ - φ s) * (∑ j ∈ P.block s, w j * (z j - μ))
        + (∑ j ∈ P.block s, w j) * (μ - φ s) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = setWeight w (P.block s) * (μ - φ s) ^ 2 + ∑ j ∈ P.block s, w j * (z j - μ) ^ 2 := by
        rw [hmean, mul_zero, add_zero, ← setWeight_def w (P.block s)]; ring

/-- Block-reduction optimality: when `antitoneLSE id w z` is constant on each block of `P`, it
equals `P.expand` of the block-weighted `antitoneLSE` of block means. -/
theorem antitoneLSE_eq_expand_antitoneLSE {m : ℕ} (P : IntervalBlockPartition m)
    {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j) (hconst : antitoneLSE id w z ∈ P.blockConstSet) :
    antitoneLSE id w z = P.expand (antitoneLSE id (fun s ↦ setWeight w (P.block s))
      (fun s ↦ weightedMean w z (P.block s))) := by
  let W := fun s ↦ setWeight w (P.block s); let zbar := fun s ↦ weightedMean w z (P.block s)
  have hW : ∀ s, 0 < W s := fun s ↦ setWeight_pos hw (P.block_nonempty s)
  let φstar := antitoneLSE id W zbar; obtain ⟨φ, hφ⟩ := P.eq_expand_of_mem_blockConstSet hconst
  have hφ_cone : φ ∈ antitoneCone (id : Fin P.numBlocks → Fin P.numBlocks) := by
    rw [← P.expand_mem_antitoneCone_iff, ← hφ]; exact antitoneLSE_mem_antitoneCone id w z
  symm; rw [eq_antitoneLSE_iff_isMinOn hw]
  refine ⟨(P.expand_mem_antitoneCone_iff φstar).mpr (antitoneLSE_mem_antitoneCone id W zbar),
    fun g hg ↦ ?_⟩
  have hloss : weightedSqLoss w z (P.expand φstar) ≤ weightedSqLoss w z (P.expand φ) := by
    rw [weightedSqLoss_expand P hw z φstar, weightedSqLoss_expand P hw z φ]
    exact add_le_add (weightedSqLoss_antitoneLSE_le (w := W) (z := zbar) hW hφ_cone) le_rfl
  rw [← hφ] at hloss; exact hloss.trans (weightedSqLoss_antitoneLSE_le hw hg)

private lemma mem_iff_val_lt_card_of_lower {m : ℕ} {A : Finset (Fin m)}
    (hA : ∀ i j : Fin m, i ≤ j → j ∈ A → i ∈ A) (j : Fin m) : j ∈ A ↔ j.val < A.card := by
  constructor
  · intro hj; have hle := Finset.card_le_card (fun i hi ↦ hA i j (Finset.mem_Iic.mp hi) hj)
    rw [Fin.card_Iic] at hle; exact Nat.lt_of_succ_le hle
  · intro hlt; by_contra hj
    have hle := Finset.card_le_card (show A ⊆ Finset.Iio j from fun i hi ↦
      Finset.mem_Iio.mpr (by by_contra hnot; exact hj (hA j i (not_lt.mp hnot) hi)))
    rw [Fin.card_Iio] at hle; exact absurd hlt (Nat.not_lt_of_ge hle)

/-- Canonical level-set interval-block partition (Fact 1). -/
theorem exists_canonical_intervalBlockPartition {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    (z : Fin m → ℝ) :
    ∃ P : IntervalBlockPartition m, ∃ r : Fin P.numBlocks → ℝ, StrictAnti r ∧
      (∀ s, P.block s = levelFinset (antitoneLSE id w z) (r s)) ∧
      (∀ s, r s = weightedMean w z (P.block s)) ∧ antitoneLSE id w z = P.expand r := by
  let f : Fin m → ℝ := antitoneLSE id w z
  have hf_anti := mem_antitoneCone_iff_antitone.mp (antitoneLSE_mem_antitoneCone id w z)
  let img := Finset.univ.image f; let L := (img.sort (· ≤ ·)).reverse
  have hL_len : L.length = img.card := by simp only [L, List.length_reverse, Finset.length_sort]
  have hL_nodup := List.nodup_reverse.mpr (img.sort_nodup (· ≤ ·))
  have hL_pair := List.pairwise_reverse.mpr (img.pairwise_sort (· ≤ ·))
  let d := img.card; let r : Fin d → ℝ := fun s ↦ L[s.val]'(hL_len.symm ▸ s.isLt)
  have hr_anti : StrictAnti r := fun s₁ s₂ hlt ↦ lt_of_le_of_ne
    (List.pairwise_iff_getElem.mp hL_pair s₁.val s₂.val _ _ hlt)
    (fun heq ↦ absurd (Fin.ext ((hL_nodup.getElem_inj_iff).mp heq.symm)) hlt.ne)
  have hr_mem : ∀ s : Fin d, r s ∈ img := fun s ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp (List.getElem_mem _))
  have himg_mem : ∀ ξ ∈ img, ∃ s : Fin d, r s = ξ := fun ξ hξ ↦ by
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp
      (List.mem_reverse.mpr ((Finset.mem_sort (· ≤ ·)).mpr hξ))
    exact ⟨⟨k, Nat.lt_of_lt_of_eq hk hL_len⟩, heq⟩
  let b : Fin (d + 1) → ℕ := fun t ↦ if h : t.val < d then (gtFinset f (r ⟨t.val, h⟩)).card else m
  have hgt_lower : ∀ ξ, ∀ i j : Fin m, i ≤ j → j ∈ gtFinset f ξ → i ∈ gtFinset f ξ :=
    fun _ _ _ hij hj ↦ mem_gtFinset_iff.mpr (lt_of_lt_of_le (mem_gtFinset_iff.mp hj) (hf_anti hij))
  have hb_zero : b 0 = 0 := by
    dsimp only [b]; by_cases h0 : (0 : Fin (d + 1)).val < d
    · simp only [h0, ↓reduceDIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj; obtain ⟨s, hs⟩ := himg_mem (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))
      exact absurd (mem_gtFinset_iff.mp hj)
        (not_lt_of_ge (hs ▸ hr_anti.antitone (Fin.le_def.mpr (Nat.zero_le s.val))))
    · simp only [h0, ↓reduceDIte]; by_contra hm_pos
      exact h0 (Finset.card_pos.mpr ⟨f ⟨0, Nat.pos_of_ne_zero hm_pos⟩,
        Finset.mem_image_of_mem f (Finset.mem_univ _)⟩)
  have hb_last : b (Fin.last d) = m := by dsimp only [b]; simp
  have hb_mono : StrictMono b := fun t₁ t₂ hlt ↦ by
    dsimp only [b]; by_cases h1 : t₁.val < d <;> by_cases h2 : t₂.val < d
    · simp only [h1, h2, ↓reduceDIte]
      have hr_lt := hr_anti (show (⟨t₁.val, h1⟩ : Fin d) < ⟨t₂.val, h2⟩ from hlt)
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp (hr_mem ⟨t₁.val, h1⟩)
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦
        mem_gtFinset_iff.mpr (lt_trans hr_lt (mem_gtFinset_iff.mp hj)), fun heq ↦
          absurd (mem_gtFinset_iff.mpr (hj₁.symm ▸ hr_lt))
            (by rw [← heq, mem_gtFinset_iff, hj₁]; exact lt_irrefl _)⟩)
    · simp only [h1, h2, ↓reduceDIte]
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp (hr_mem ⟨t₁.val, h1⟩)
      have hssub : gtFinset f (r ⟨t₁.val, h1⟩) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
          have hm : j₁ ∈ gtFinset f (r ⟨t₁.val, h1⟩) := heq.symm ▸ Finset.mem_univ j₁
          rw [mem_gtFinset_iff, hj₁] at hm; exact lt_irrefl _ hm⟩
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hssub
    · exact absurd (lt_trans (Fin.lt_def.mp hlt) h2) h1
    · have hle : t₂.val ≤ d := Nat.le_of_lt_succ t₂.isLt; have : t₁.val < t₂.val := hlt; omega
  let P : IntervalBlockPartition m := ⟨d, b, hb_zero, hb_last, hb_mono⟩
  have hP_block : ∀ s : Fin d, P.block s = levelFinset f (r s) := fun s ↦ by
    ext j; rw [P.mem_block_iff, mem_levelFinset_iff]
    have hlo : P.bound s.castSucc ≤ j.val ↔ f j ≤ r s := by
      have h1 : P.bound s.castSucc = (gtFinset f (r s)).card := by
        change b s.castSucc = _; dsimp only [b]; simp only [Fin.val_castSucc, s.isLt, ↓reduceDIte]
      rw [h1, ← not_lt, ← mem_iff_val_lt_card_of_lower (hgt_lower (r s)) j,
        mem_gtFinset_iff, not_lt]
    have hhi : j.val < P.bound s.succ ↔ r s ≤ f j := by
      obtain ⟨u, hu⟩ := himg_mem (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))
      by_cases hs1 : s.val + 1 < d
      · have h1 : P.bound s.succ = (gtFinset f (r ⟨s.val + 1, hs1⟩)).card := by
          change b s.succ = _; dsimp only [b]; simp only [Fin.val_succ, hs1, ↓reduceDIte]
        rw [h1, ← mem_iff_val_lt_card_of_lower (hgt_lower (r ⟨s.val + 1, hs1⟩)) j,
          mem_gtFinset_iff, ← hu]
        exact ⟨fun hlt ↦ hr_anti.antitone (Nat.le_of_lt_succ (hr_anti.lt_iff_gt.mp hlt)),
          fun hle ↦ hr_anti (Nat.lt_succ_of_le (hr_anti.le_iff_ge.mp hle))⟩
      · have hlast : s.succ = Fin.last d := Fin.ext (by simp; omega)
        rw [hlast, P.bound_last, iff_true_intro j.isLt, true_iff, ← hu]
        exact hr_anti.antitone (show u.val ≤ s.val from by have := u.isLt; omega)
    rw [hlo, hhi, le_antisymm_iff]
  refine ⟨P, r, hr_anti, hP_block, fun s ↦ ?_, funext fun j ↦ ?_⟩
  · rw [hP_block s]; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hr_mem s)
    exact (weightedMean_levelFinset_antitoneLSE hw ⟨j, mem_levelFinset_iff.mpr hj⟩).symm
  · have hj := P.mem_block_blockOfIndex j; rw [hP_block, mem_levelFinset_iff] at hj
    change f j = P.expand r j; rw [P.expand_apply, hj]

/-- Explicit adjacent-block perturbation family. -/
noncomputable def blockPairPerturb {m : ℕ} (P : IntervalBlockPartition m) (w f : Fin m → ℝ)
    (s₁ s₂ : Fin P.numBlocks) (t : ℝ) : Fin m → ℝ :=
  fun i ↦ f i - (if i ∈ P.block s₁ then t / setWeight w (P.block s₁) else 0) +
    (if i ∈ P.block s₂ then t / setWeight w (P.block s₂) else 0)

/-- Definitional expansion of `blockPairPerturb`. -/
theorem blockPairPerturb_def {m : ℕ} (P : IntervalBlockPartition m) (w f : Fin m → ℝ)
    (s₁ s₂ : Fin P.numBlocks) (t : ℝ) :
    blockPairPerturb P w f s₁ s₂ t = fun i ↦
      f i - (if i ∈ P.block s₁ then t / setWeight w (P.block s₁) else 0) +
        (if i ∈ P.block s₂ then t / setWeight w (P.block s₂) else 0) := rfl

@[simp, grind =] theorem blockPairPerturb_apply {m : ℕ} (P : IntervalBlockPartition m)
    (w f : Fin m → ℝ) (s₁ s₂ : Fin P.numBlocks) (t : ℝ) (i : Fin m) :
    blockPairPerturb P w f s₁ s₂ t i =
      f i - (if i ∈ P.block s₁ then t / setWeight w (P.block s₁) else 0) +
        (if i ∈ P.block s₂ then t / setWeight w (P.block s₂) else 0) := rfl

@[simp, grind =] theorem blockPairPerturb_zero {m : ℕ} (P : IntervalBlockPartition m)
    (w f : Fin m → ℝ) (s₁ s₂ : Fin P.numBlocks) : blockPairPerturb P w f s₁ s₂ 0 = f := by
  ext i; simp only [blockPairPerturb_apply, zero_div, ite_self, sub_zero, add_zero]

/-- Feasibility of `blockPairPerturb P w f s₁ s₂ t` in `antitoneCone id` for small `t ≥ 0`. -/
theorem blockPairPerturb_mem_antitoneCone {m : ℕ} (P : IntervalBlockPartition m)
    {w f : Fin m → ℝ} {r : Fin P.numBlocks → ℝ} (hw : ∀ j, 0 < w j)
    (hf : f ∈ antitoneCone (id : Fin m → Fin m)) (hfr : f = P.expand r)
    {s₁ s₂ : Fin P.numBlocks} (hs : s₂.val = s₁.val + 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * (1 / setWeight w (P.block s₁) + 1 / setWeight w (P.block s₂)) ≤ r s₁ - r s₂) :
    blockPairPerturb P w f s₁ s₂ t ∈ antitoneCone (id : Fin m → Fin m) := by
  have hr_anti := mem_antitoneCone_iff_antitone.mp ((P.expand_mem_antitoneCone_iff r).mp (hfr ▸ hf))
  have htW₁ := div_nonneg ht0 (setWeight_pos hw (P.block_nonempty s₁)).le
  have htW₂ := div_nonneg ht0 (setWeight_pos hw (P.block_nonempty s₂)).le
  let ψ : Fin P.numBlocks → ℝ := fun s ↦ r s - (if s = s₁ then t / setWeight w (P.block s₁) else 0)
    + (if s = s₂ then t / setWeight w (P.block s₂) else 0)
  have hpert : blockPairPerturb P w f s₁ s₂ t = P.expand ψ := by
    ext i; simp only [blockPairPerturb_apply, hfr, P.expand_apply,
      P.mem_block_iff_blockOfIndex_eq, ψ]
  rw [hpert, P.expand_mem_antitoneCone_iff, mem_antitoneCone_iff_antitone]
  have hs_ne : s₁ ≠ s₂ := fun h ↦ by simp [h] at hs
  have hgap : ψ s₂ ≤ ψ s₁ := by
    simp only [ψ, hs_ne, hs_ne.symm, ↓reduceIte, sub_zero, add_zero]
    have hmul : t / setWeight w (P.block s₁) + t / setWeight w (P.block s₂) =
        t * (1 / setWeight w (P.block s₁) + 1 / setWeight w (P.block s₂)) := by ring
    linarith
  have h_le_r : ∀ s, s ≠ s₂ → ψ s ≤ r s := fun s hs2 ↦ by
    dsimp only [ψ]; simp only [hs2, ↓reduceIte, add_zero]; split_ifs <;> linarith
  have hr_le : ∀ s, s ≠ s₁ → r s ≤ ψ s := fun s hs1 ↦ by
    dsimp only [ψ]; simp only [hs1, ↓reduceIte, sub_zero]; split_ifs <;> linarith
  intro u v huv; rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact le_rfl
  · by_cases hu1 : u = s₁
    · by_cases hv2 : v = s₂
      · exact hu1 ▸ hv2 ▸ hgap
      · have hs2v : s₂ ≤ v := Fin.le_def.mpr (by
          have h1 : s₁.val < v.val := hu1 ▸ huv_lt; have h2 : v.val ≠ s₂.val :=
              fun h ↦ hv2 (Fin.ext h)
          omega)
        exact (h_le_r v hv2).trans ((hr_anti hs2v).trans ((hr_le s₂ hs_ne.symm).trans (hu1 ▸ hgap)))
    · by_cases hv2 : v = s₂
      · have hus1 : u ≤ s₁ := Fin.le_def.mpr (by have h1 : u.val < s₂.val := hv2 ▸ huv_lt; omega)
        exact (hv2 ▸ hgap).trans ((h_le_r s₁ hs_ne).trans ((hr_anti hus1).trans (hr_le u hu1)))
      · exact (h_le_r v hv2).trans ((hr_anti huv).trans (hr_le u hu1))

/-- Existence of a positive feasibility threshold `δ > 0` for `blockPairPerturb` when `r s₂ < r s₁`.
-/
theorem exists_pos_blockPairPerturb_mem_antitoneCone {m : ℕ} (P : IntervalBlockPartition m)
    {w f : Fin m → ℝ} {r : Fin P.numBlocks → ℝ} (hw : ∀ j, 0 < w j)
    (hf : f ∈ antitoneCone (id : Fin m → Fin m)) (hfr : f = P.expand r)
    {s₁ s₂ : Fin P.numBlocks} (hs : s₂.val = s₁.val + 1) (hr : r s₂ < r s₁) :
    ∃ δ > 0, ∀ t, 0 ≤ t → t ≤ δ →
      blockPairPerturb P w f s₁ s₂ t ∈ antitoneCone (id : Fin m → Fin m) := by
  let cW := 1 / setWeight w (P.block s₁) + 1 / setWeight w (P.block s₂)
  have hcW : 0 < cW := add_pos (one_div_pos.mpr (setWeight_pos hw (P.block_nonempty s₁)))
    (one_div_pos.mpr (setWeight_pos hw (P.block_nonempty s₂)))
  refine ⟨(r s₁ - r s₂) / cW, div_pos (sub_pos.mpr hr) hcW, fun t ht0 htδ ↦
    blockPairPerturb_mem_antitoneCone P hw hf hfr hs ht0
      ((mul_le_mul_of_nonneg_right htδ hcW.le).trans_eq (div_mul_cancel₀ _ hcW.ne'))⟩

/-- Directional derivative of `t ↦ weightedSqLoss w z (blockPairPerturb P w f s₁ s₂ t)` at `0`. -/
theorem hasDerivAt_weightedSqLoss_blockPairPerturb {m : ℕ} (P : IntervalBlockPartition m)
    {w z f : Fin m → ℝ} {r : Fin P.numBlocks → ℝ} (hw : ∀ j, 0 < w j) (hfr : f = P.expand r)
    (s₁ s₂ : Fin P.numBlocks) :
    HasDerivAt (fun t ↦ weightedSqLoss w z (blockPairPerturb P w f s₁ s₂ t))
      (2 * (r s₂ - r s₁) - 2 * (weightedMean w z (P.block s₂) - weightedMean w z (P.block s₁)))
      0 := by
  let c : Fin m → ℝ := fun i ↦ (if i ∈ P.block s₂ then (setWeight w (P.block s₂))⁻¹ else 0) -
    (if i ∈ P.block s₁ then (setWeight w (P.block s₁))⁻¹ else 0)
  have hfun : (fun t ↦ weightedSqLoss w z (blockPairPerturb P w f s₁ s₂ t)) =
      fun t ↦ ∑ i, w i * (z i - (f i + t * c i)) ^ 2 := by
    ext t; rw [weightedSqLoss_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [blockPairPerturb_apply, c, div_eq_mul_inv]; split_ifs <;> ring
  rw [hfun]
  have hterm : ∀ i ∈ Finset.univ, HasDerivAt (fun t ↦ w i * (z i - (f i + t * c i)) ^ 2)
      (-(2 * w i * (z i - f i) * c i)) 0 := fun i _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ z i - (f i + t * c i)) (-c i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c i)).const_add (f i) |>.const_sub (z i)
    convert ((h1.pow 2).const_mul (w i)) using 1; simp only [Nat.cast_ofNat, zero_mul, add_zero]
    ring
  convert (HasDerivAt.fun_sum hterm) using 1
  have hblock : ∀ s : Fin P.numBlocks, (setWeight w (P.block s))⁻¹ *
      ∑ i ∈ P.block s, w i * (z i - f i) = weightedMean w z (P.block s) - r s := fun s ↦ by
    have h1 : ∑ i ∈ P.block s, w i * (z i - f i) =
        setWeight w (P.block s) * (weightedMean w z (P.block s) - r s) := by
      calc ∑ i ∈ P.block s, w i * (z i - f i) =
          (∑ i ∈ P.block s, w i * z i) - (∑ i ∈ P.block s, w i) * r s := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [hfr, P.expand_apply_of_mem r hi]; ring
        _ = setWeight w (P.block s) * (weightedMean w z (P.block s) - r s) := by
            rw [← setWeight_mul_weightedMean hw z (P.block s), ← setWeight_def w (P.block s)]; ring
    rw [h1, inv_mul_cancel_left₀ (setWeight_pos hw (P.block_nonempty s)).ne']
  have hsplit : ∀ s : Fin P.numBlocks, (setWeight w (P.block s))⁻¹ *
      ∑ i ∈ P.block s, w i * (z i - f i) =
      ∑ i, if i ∈ P.block s then w i * (z i - f i) * (setWeight w (P.block s))⁻¹ else 0 :=
    fun s ↦ by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc 2 * (r s₂ - r s₁) - 2 * (weightedMean w z (P.block s₂) - weightedMean w z (P.block s₁)) =
      -(2 * ((weightedMean w z (P.block s₂) - r s₂) - (weightedMean w z (P.block s₁) - r s₁))) := by
        ring
    _ = -(2 * ((∑ i, if i ∈ P.block s₂ then w i * (z i - f i) * (setWeight w (P.block s₂))⁻¹
          else 0) - (∑ i, if i ∈ P.block s₁ then
            w i * (z i - f i) * (setWeight w (P.block s₁))⁻¹ else 0))) := by
        rw [← hsplit s₁, ← hsplit s₂, hblock s₁, hblock s₂]
    _ = ∑ i, -(2 * w i * (z i - f i) * c i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi1 : i ∈ P.block s₁ <;> by_cases hi2 : i ∈ P.block s₂ <;>
          simp only [c, hi1, hi2, ↓reduceIte] <;> ring

/-- Adjacent-violator pooling invariance (Fact 2). -/
theorem antitoneLSE_const_on_union_of_weightedMean_le {m : ℕ} (P : IntervalBlockPartition m)
    {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j) (hconst : antitoneLSE id w z ∈ P.blockConstSet)
    {s₁ s₂ : Fin P.numBlocks} (hs : s₂.val = s₁.val + 1)
    (hmean : weightedMean w z (P.block s₁) ≤ weightedMean w z (P.block s₂)) :
    ∀ i ∈ P.block s₁ ∪ P.block s₂, ∀ j ∈ P.block s₁ ∪ P.block s₂,
      antitoneLSE id w z i = antitoneLSE id w z j := by
  let f := antitoneLSE (id : Fin m → Fin m) w z
  obtain ⟨r, hfr⟩ := P.eq_expand_of_mem_blockConstSet hconst
  have hf_cone := antitoneLSE_mem_antitoneCone (id : Fin m → Fin m) w z
  have hr_anti := mem_antitoneCone_iff_antitone.mp
    ((P.expand_mem_antitoneCone_iff r).mp (hfr ▸ hf_cone))
  rcases eq_or_lt_of_le (hr_anti (Fin.le_def.mpr (by omega) : s₁ ≤ s₂)) with hr_eq | hr_lt
  · intro i hi j hj
    have hval : ∀ k ∈ P.block s₁ ∪ P.block s₂, f k = r s₁ := fun k hk ↦
      (Finset.mem_union.mp hk).elim
        (fun hk₁ ↦ by rw [show f = P.expand r from hfr, P.expand_apply_of_mem r hk₁])
        (fun hk₂ ↦ by rw [show f = P.expand r from hfr, P.expand_apply_of_mem r hk₂, hr_eq])
    exact (hval i hi).trans (hval j hj).symm
  · exfalso
    obtain ⟨δ, hδ, hfeas⟩ := exists_pos_blockPairPerturb_mem_antitoneCone P hw hf_cone hfr hs hr_lt
    let φ : ℝ → ℝ := fun t ↦ weightedSqLoss w z (blockPairPerturb P w f s₁ s₂ t)
    let d := 2 * (r s₂ - r s₁) -
      2 * (weightedMean w z (P.block s₂) - weightedMean w z (P.block s₁))
    have hderiv := hasDerivAt_weightedSqLoss_blockPairPerturb P (z := z) hw hfr s₁ s₂
    have htend : Filter.Tendsto (fun t ↦ t⁻¹ * (φ (0 + t) - φ 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
      simpa only [smul_eq_mul] using hderiv.tendsto_slope_zero_right
    have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ * (φ (0 + t) - φ 0) < 0 :=
      htend.eventually (gt_mem_nhds (by dsimp only [d]; linarith))
    have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < δ := nhdsWithin_le_nhds (gt_mem_nhds hδ)
    have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < t := self_mem_nhdsWithin
    obtain ⟨t, ht_neg, ht_lt, ht_pos⟩ := (h1.and (h2.and h3)).exists
    have hmin : φ 0 ≤ φ t := by
      simpa only [φ, blockPairPerturb_zero] using
        weightedSqLoss_antitoneLSE_le hw (hfeas t ht_pos.le ht_lt.le)
    have hnonneg : 0 ≤ t⁻¹ * (φ (0 + t) - φ 0) := by
      rw [zero_add]; exact mul_nonneg (inv_pos.mpr ht_pos).le (sub_nonneg.mpr hmin)
    exact not_lt_of_ge hnonneg ht_neg

/-- Singleton adjacent-violator pooling corollary. -/
theorem antitoneLSE_eq_of_le_succ {m : ℕ} {w z : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    {i j : Fin m} (hij : j.val = i.val + 1) (hz : z i ≤ z j) :
    antitoneLSE id w z i = antitoneLSE id w z j := by
  let P := singletonIntervalBlockPartition m
  let i' : Fin P.numBlocks := ⟨i.val, i.isLt⟩; let j' : Fin P.numBlocks := ⟨j.val, j.isLt⟩
  have hbi : P.block i' = {i} := singletonIntervalBlockPartition_block i
  have hbj : P.block j' = {j} := singletonIntervalBlockPartition_block j
  have hmean : weightedMean w z (P.block i') ≤ weightedMean w z (P.block j') := by
    rw [hbi, hbj, weightedMean_singleton z (hw i), weightedMean_singleton z (hw j)]; exact hz
  exact antitoneLSE_const_on_union_of_weightedMean_le P hw
    (mem_singletonIntervalBlockPartition_blockConstSet _) hij hmean i
    (Finset.mem_union.mpr (Or.inl (hbi ▸ Finset.mem_singleton_self i))) j
    (Finset.mem_union.mpr (Or.inr (hbj ▸ Finset.mem_singleton_self j)))

end IntervalBlocks

private lemma Ici_mem_upperSetsContaining_fin {m : ℕ} {j a : Fin m} (ha : a ≤ j) :
    Finset.Ici a ∈ upperSetsContaining (id : Fin m → Fin m) j :=
  mem_upperSetsContaining_iff.mpr ⟨mem_inducedUpperSets_iff.mpr fun _ _ hu huv ↦
    Finset.mem_Ici.mpr (le_trans (Finset.mem_Ici.mp hu) huv), Finset.mem_Ici.mpr ha⟩

private lemma Iic_mem_lowerSetsContaining_fin {m : ℕ} {j b : Fin m} (hb : j ≤ b) :
    Finset.Iic b ∈ lowerSetsContaining (id : Fin m → Fin m) j :=
  mem_lowerSetsContaining_iff.mpr ⟨mem_inducedLowerSets_iff.mpr fun _ _ hv huv ↦
    Finset.mem_Iic.mpr (le_trans huv (Finset.mem_Iic.mp hv)), Finset.mem_Iic.mpr hb⟩

private lemma eq_Ici_min'_fin {m : ℕ} {j : Fin m} {U : Finset (Fin m)}
    (hU : U ∈ upperSetsContaining (id : Fin m → Fin m) j) : ∃ a ≤ j, U = Finset.Ici a := by
  obtain ⟨hU_up, hjU⟩ := mem_upperSetsContaining_iff.mp hU
  refine ⟨U.min' ⟨j, hjU⟩, Finset.min'_le U j hjU, Finset.ext fun k ↦ ?_⟩
  simp only [Finset.mem_Ici]; exact ⟨fun hk ↦ Finset.min'_le U k hk,
    fun hk ↦ (mem_inducedUpperSets_iff.mp hU_up) (Finset.min'_mem U ⟨j, hjU⟩) hk⟩

private lemma eq_Iic_max'_fin {m : ℕ} {j : Fin m} {L : Finset (Fin m)}
    (hL : L ∈ lowerSetsContaining (id : Fin m → Fin m) j) : ∃ b ≥ j, L = Finset.Iic b := by
  obtain ⟨hL_low, hjL⟩ := mem_lowerSetsContaining_iff.mp hL
  refine ⟨L.max' ⟨j, hjL⟩, Finset.le_max' L j hjL, Finset.ext fun k ↦ ?_⟩
  simp only [Finset.mem_Iic]; exact ⟨fun hk ↦ Finset.le_max' L k hk,
    fun hk ↦ (mem_inducedLowerSets_iff.mp hL_low) (Finset.max'_mem L ⟨j, hjL⟩) hk⟩

/-- Sublevel-set `Finset.Icc` specialization of `antitoneLSE_eq_inf'_sup'` on `Fin m`. -/
theorem antitoneLSE_fin_eq_inf'_sup' {m : ℕ} {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (z : Fin m → ℝ) (j : Fin m) :
    antitoneLSE id w z j =
      (Finset.Iic j).inf' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun a ↦
        (Finset.Ici j).sup' ⟨j, Finset.mem_Ici.mpr le_rfl⟩ fun b ↦
          weightedMean w z (Finset.Icc a b) := by
  have hI : ∀ a b : Fin m, Finset.Ici a ∩ Finset.Iic b = Finset.Icc a b := fun a b ↦ by
    ext k; simp only [Finset.mem_inter, Finset.mem_Ici, Finset.mem_Iic, Finset.mem_Icc]
  rw [antitoneLSE_eq_inf'_sup' hw z j]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun a ha ↦ le_trans
      (Finset.inf'_le _ (Ici_mem_upperSetsContaining_fin (Finset.mem_Iic.mp ha)))
      (Finset.sup'_le _ _ fun L hL ↦ ?_)
    obtain ⟨b, hjb, rfl⟩ := eq_Iic_max'_fin hL; rw [hI]
    exact Finset.le_sup' (fun c ↦ weightedMean w z (Finset.Icc a c)) (Finset.mem_Ici.mpr hjb)
  · refine Finset.le_inf' _ _ fun U hU ↦ ?_; obtain ⟨a, haj, rfl⟩ := eq_Ici_min'_fin hU
    refine le_trans (Finset.inf'_le _ (Finset.mem_Iic.mpr haj)) (Finset.sup'_le _ _ fun b hb ↦ ?_)
    rw [← hI a b]
    exact Finset.le_sup' (fun L ↦ weightedMean w z (Finset.Ici a ∩ L))
      (Iic_mem_lowerSetsContaining_fin (Finset.mem_Ici.mp hb))

/-- Sublevel-set `Finset.Icc` specialization of `antitoneLSE_eq_sup'_inf'` on `Fin m`. -/
theorem antitoneLSE_fin_eq_sup'_inf' {m : ℕ} {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (z : Fin m → ℝ) (j : Fin m) :
    antitoneLSE id w z j =
      (Finset.Ici j).sup' ⟨j, Finset.mem_Ici.mpr le_rfl⟩ fun b ↦
        (Finset.Iic j).inf' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun a ↦
          weightedMean w z (Finset.Icc a b) := by
  have hI : ∀ a b : Fin m, Finset.Iic b ∩ Finset.Ici a = Finset.Icc a b := fun a b ↦ by
    ext k; simp only [Finset.mem_inter, Finset.mem_Iic, Finset.mem_Ici, Finset.mem_Icc]
    exact and_comm
  rw [antitoneLSE_eq_sup'_inf' hw z j]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun L hL ↦ ?_; obtain ⟨b, hjb, rfl⟩ := eq_Iic_max'_fin hL
    refine le_trans (Finset.le_inf' _ _ fun a ha ↦ ?_) (Finset.le_sup' (fun c ↦
      (Finset.Iic j).inf' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun a ↦ weightedMean w z (Finset.Icc a c))
      (Finset.mem_Ici.mpr hjb))
    rw [← hI a b]
    exact Finset.inf'_le (fun U ↦ weightedMean w z (Finset.Iic b ∩ U))
      (Ici_mem_upperSetsContaining_fin (Finset.mem_Iic.mp ha))
  · refine Finset.sup'_le _ _ fun b hb ↦ le_trans (Finset.le_inf' _ _ fun U hU ↦ ?_)
      (Finset.le_sup' (fun L ↦ (upperSetsContaining (id : Fin m → Fin m) j).inf'
        (upperSetsContaining_nonempty id j) fun U ↦ weightedMean w z (L ∩ U))
        (Iic_mem_lowerSetsContaining_fin (Finset.mem_Ici.mp hb)))
    obtain ⟨a, haj, rfl⟩ := eq_Ici_min'_fin hU; rw [hI]
    exact Finset.inf'_le (fun c ↦ weightedMean w z (Finset.Icc c b)) (Finset.mem_Iic.mpr haj)

end ProbabilityTheory
