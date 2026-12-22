module

public import PaperLib.Probability.Copula.Multivariate.Basic

import PaperLib.Probability.Copula.Multivariate.Calculus
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Interval.Set.Union

/-!
# McNeil–Nešlehová Dimension Threshold and Pointwise Sharpness of `W_d`

This module proves the McNeil–Nešlehová theorem characterizing when the multivariate
Fréchet–Hoeffding lower bound `W_d` is a `d`-copula (`IsMultivariateCopula d (frechetLowerFun d) ↔
d ≤ 2`) via the exact `1 - d / 2` half-hypercube volume formula on `[1 / 2, 1]ᵈ`, constructs the
modular circular-shift `d`-copula `MultivariateCopula.modularShift` attaining `W_d(u★)` at any
prescribed anchor point `u★`, identifies the exact pointwise envelopes of `MultivariateCopula d`,
and deduces the non-existence of a concordance-least `d`-copula for every `d ≥ 3`.

## Main declarations

* `ProbabilityTheory.hyperrectVol_frechetLowerFun_half_one`,
  `ProbabilityTheory.hyperrectVol_frechetLowerFun_half_one_neg`,
  `ProbabilityTheory.isMultivariateCopula_frechetLowerFun_iff`: exact `1 - d / 2` half-hypercube
  volume and the McNeil–Nešlehová dimension threshold (`d ≤ 2`).
* `ProbabilityTheory.MultivariateCopula.shiftPrefix`,
  `ProbabilityTheory.MultivariateCopula.modularShift`,
  `ProbabilityTheory.MultivariateCopula.modularShift_self`,
  `ProbabilityTheory.MultivariateCopula.exists_eq_frechetLowerFun`: modular circular-shift
  `d`-copula attaining `W_d(u★)` at any prescribed anchor point `u★`.
* `ProbabilityTheory.MultivariateCopula.sInf_apply_eq_frechetLowerFun`,
  `ProbabilityTheory.MultivariateCopula.sSup_apply_eq_frechetUpper`,
  `ProbabilityTheory.MultivariateCopula.not_exists_least_of_three_le`: exact pointwise envelopes
  and non-existence of a concordance-least `d`-copula for `d ≥ 3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

/-! ### 1. McNeil–Nešlehová Dimension Threshold for `W_d` -/

/-- Exact evaluation of `frechetLowerFun d` at vertices of `[1 / 2, 1]ᵈ`. -/
private lemma frechetLowerFun_boxVertex_half_one {d : ℕ} (S : Finset (Fin d)) :
    frechetLowerFun d (boxVertex (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) 1 S) =
      max (1 - (S.card : ℝ) / 2) 0 := by
  rw [frechetLowerFun_def]; congr 1
  let v := boxVertex (fun _ : Fin d ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) 1 S
  have hsplit := (Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun i : Fin d ↦ (v i : ℝ))).symm
  have hs1 : (∑ i ∈ Finset.univ \ S, (v i : ℝ)) = ((Finset.univ \ S).card : ℝ) := by
    have hc : (∑ i ∈ Finset.univ \ S, (v i : ℝ)) = ∑ _i ∈ Finset.univ \ S, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [v, hi.2]
    rw [hc]; simp
  have hs2 : (∑ i ∈ S, (v i : ℝ)) = (S.card : ℝ) * (1 / 2) := by
    have hc : (∑ i ∈ S, (v i : ℝ)) = ∑ _i ∈ S, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [v, hi]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hle : S.card ≤ d := by simpa using Finset.card_le_univ S
  rw [hsplit, hs1, hs2, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub hle]; ring

/-- **Half-hypercube volume formula for `W_d`**: for every `d : ℕ`, the `d`-dimensional
`W_d`-volume of `[1 / 2, 1]ᵈ` equals `1 - d / 2`. -/
theorem hyperrectVol_frechetLowerFun_half_one (d : ℕ) :
    hyperrectVol (frechetLowerFun d) (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) 1 =
      1 - (d : ℝ) / 2 := by
  rw [hyperrectVol_def]
  have hterm (S : Finset (Fin d)) :
      (-1 : ℝ) ^ S.card *
          frechetLowerFun d (boxVertex (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) 1 S) =
        if S = ∅ then 1 else if S.card = 1 then -(1 / 2) else 0 := by
    rw [frechetLowerFun_boxVertex_half_one]
    rcases eq_or_ne S ∅ with rfl | hne
    · simp
    · simp only [hne, ↓reduceIte]; rcases eq_or_ne S.card 1 with hc1 | hc1
      · simp only [hc1, ↓reduceIte]; norm_num
      · simp only [hc1, ↓reduceIte]
        have hpos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
        have hle : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
        rw [max_eq_right (by linarith), mul_zero]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
  simp only [↓reduceIte]
  have herase : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin d)),
      (if S = ∅ then (1 : ℝ) else if S.card = 1 then -(1 / 2) else 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = 1), (-(1 / 2 : ℝ)) := by
    rw [Finset.sum_filter]
    have h0 : (if (∅ : Finset (Fin d)).card = 1 then -(1 / 2 : ℝ) else 0) = 0 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin d))), h0, zero_add]
    exact Finset.sum_congr rfl fun S hS ↦ by simp [Finset.ne_of_mem_erase hS]
  have hcard1 : (Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = 1)).card = d := by
    have heq : Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = 1) =
        (Finset.univ : Finset (Fin d)).powersetCard 1 := by ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
  rw [herase, Finset.sum_const, hcard1, nsmul_eq_mul]; ring

/-- For every `d ≥ 3`, the `W_d`-volume of `[1 / 2, 1]ᵈ` is strictly negative. -/
theorem hyperrectVol_frechetLowerFun_half_one_neg {d : ℕ} (hd : 3 ≤ d) :
    hyperrectVol (frechetLowerFun d) (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) 1 < 0 := by
  rw [hyperrectVol_frechetLowerFun_half_one d]
  linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]

/-- **McNeil–Nešlehová theorem**: for `d ≥ 1` (`[NeZero d]`), the multivariate Fréchet–Hoeffding
lower bound `frechetLowerFun d` is a `d`-copula if and only if `d ≤ 2`. -/
theorem isMultivariateCopula_frechetLowerFun_iff (d : ℕ) [NeZero d] :
    IsMultivariateCopula d (frechetLowerFun d) ↔ d ≤ 2 := by
  refine ⟨fun hC ↦ ?_, fun hd2 ↦ ?_⟩
  · by_contra hgt
    have hab : (fun _ : Fin d ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ≤ 1 :=
      fun _ ↦ by change (1 / 2 : ℝ) ≤ 1; norm_num
    exact (hyperrectVol_frechetLowerFun_half_one_neg (show 3 ≤ d by omega)).not_ge
      ((isMultivariateCopula_iff.mp hC).2.2 hab)
  · have hd1 : 1 ≤ d := NeZero.one_le
    interval_cases d
    · have heq : frechetLowerFun 1 = MultivariateCopula.indep 1 := by
        ext u; simp [frechetLowerFun_def, unitInterval.nonneg (u 0)]
      exact heq ▸ (MultivariateCopula.indep 1).isMultivariateCopula
    · rw [isMultivariateCopula_two_iff]
      have heq : (fun u v : unitInterval ↦ frechetLowerFun 2 ![u, v]) = Copula.frechetLower := by
        ext u v; simp only [frechetLowerFun_def, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_ofNat, Copula.frechetLower_apply]; norm_num
      exact heq ▸ Copula.frechetLower.isCopula

/-! ### 2. Modular Circular-Shift `d`-Copulas and Pointwise Sharpness of `W_d` -/

/-- Lebesgue measure of `{t ∈ [0, 1) | r ≤ Int.fract (t - s)}` equals `1 - r` for `r ∈ [0, 1]`. -/
private lemma measureReal_fract_sub_ge (s : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real {t : ℝ | r ≤ Int.fract (t - s)} = 1 - r := by
  let α := Int.fract s
  have hα0 : 0 ≤ α := Int.fract_nonneg s
  have hα1 : α < 1 := Int.fract_lt_one s
  have hfract (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      Int.fract (t - s) = if t < α then t - α + 1 else t - α := by
    rw [show t - s = (t - α) - (⌊s⌋ : ℝ) by dsimp only [α, Int.fract]; ring, Int.fract_sub_intCast]
    split_ifs with hlt
    · rw [← Int.fract_add_one (t - α), Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith⟩]
    · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2]⟩
  have hmeas : MeasurableSet {t : ℝ | r ≤ Int.fract (t - s)} :=
    measurableSet_le measurable_const (measurable_fract.comp (measurable_id.sub_const s))
  rw [measureReal_restrict_apply hmeas]
  rcases le_or_gt (α + r) 1 with hsum | hsum
  · have hset : {t : ℝ | r ≤ Int.fract (t - s)} ∩ Set.Ico (0 : ℝ) 1 =
        Set.Ico 0 α ∪ Set.Ico (α + r) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union]
      refine ⟨fun ⟨hr_le, ht0, ht1⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [hfract t ⟨ht0, ht1⟩] at hr_le
        split_ifs at hr_le with hlt
        · exact Or.inl ⟨ht0, hlt⟩
        · exact Or.inr ⟨by linarith, ht1⟩
      · rcases h with ⟨ht0, hlt⟩ | ⟨hge, ht1⟩
        · refine ⟨?_, ht0, hlt.trans hα1⟩
          rw [hfract t ⟨ht0, hlt.trans hα1⟩, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; linarith
        · refine ⟨?_, by linarith, ht1⟩
          rw [hfract t ⟨by linarith, ht1⟩, ite_eq_right_iff.mpr fun _ ↦ by linarith]; linarith
    have hdisj : Disjoint (Set.Ico 0 α) (Set.Ico (α + r) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [hset, measureReal_union hdisj measurableSet_Ico measure_Ico_lt_top.ne measure_Ico_lt_top.ne,
      Real.volume_real_Ico_of_le hα0, Real.volume_real_Ico_of_le hsum]; ring
  · have hset : {t : ℝ | r ≤ Int.fract (t - s)} ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (α + r - 1) α := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
      refine ⟨fun ⟨hr_le, ht0, ht1⟩ ↦ ?_, fun ⟨hge, hlt⟩ ↦ ?_⟩
      · rw [hfract t ⟨ht0, ht1⟩] at hr_le
        split_ifs at hr_le with hlt
        · exact ⟨by linarith, hlt⟩
        · exfalso; linarith
      · refine ⟨?_, by linarith, hlt.trans hα1⟩
        rw [hfract t ⟨by linarith, hlt.trans hα1⟩, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
        linarith
    rw [hset, Real.volume_real_Ico_of_le (by linarith)]; ring

namespace MultivariateCopula

/-- Partial shift `s_k(u★) = ∑_{j < k} (1 - u★_j)` for the modular circular shift `d`-copula. -/
def shiftPrefix {d : ℕ} (uStar : Fin d → unitInterval) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (if hj : j < d then 1 - (uStar ⟨j, hj⟩ : ℝ) else 0)

/-- Definitional unfolding of `MultivariateCopula.shiftPrefix`. -/
theorem shiftPrefix_def {d : ℕ} (uStar : Fin d → unitInterval) (k : ℕ) :
    shiftPrefix uStar k =
      ∑ j ∈ Finset.range k, (if hj : j < d then 1 - (uStar ⟨j, hj⟩ : ℝ) else 0) := (rfl)

/-- Initial partial shift `shiftPrefix uStar 0 = 0`. -/
@[simp]
theorem shiftPrefix_zero {d : ℕ} (uStar : Fin d → unitInterval) : shiftPrefix uStar 0 = 0 := by
  simp [shiftPrefix_def]

private lemma shiftPrefix_nonneg {d : ℕ} (uStar : Fin d → unitInterval) (k : ℕ) :
    0 ≤ shiftPrefix uStar k :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs with hj <;> [exact unitInterval.one_sub_nonneg _; rfl]

private lemma shiftPrefix_self {d : ℕ} (uStar : Fin d → unitInterval) :
    shiftPrefix uStar d = ∑ i : Fin d, (1 - (uStar i : ℝ)) := by
  rw [shiftPrefix_def, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

/-- The **modular circular shift `d`-copula** anchored at `uStar : Fin d → unitInterval`: the joint
distribution on `[0, 1]ᵈ` of `Y_i(t) = 1 - Int.fract (t - s_i)` under uniform Lebesgue measure on
`[0, 1)`, where `s_i = shiftPrefix uStar i.val`. -/
def modularShift {d : ℕ} (uStar : Fin d → unitInterval) : MultivariateCopula d where
  toFun u := (volume.restrict (Set.Ico (0 : ℝ) 1)).real
    {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ u i}
  grounded' := fun u ⟨i, hi⟩ ↦ by
    have hempty : {t : ℝ | ∀ j : Fin d, 1 - Int.fract (t - shiftPrefix uStar j.val) ≤ u j} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ht; have hti := ht i; rw [hi, Set.Icc.coe_zero] at hti
      linarith [Int.fract_lt_one (t - shiftPrefix uStar i.val)]
    rw [hempty, measureReal_empty]
  uniform_margin' i s := by
    have heq : {t : ℝ | ∀ j : Fin d,
        1 - Int.fract (t - shiftPrefix uStar j.val) ≤
          ((Function.update (1 : Fin d → unitInterval) i s j : unitInterval) : ℝ)} =
        {t : ℝ | 1 - (s : ℝ) ≤ Int.fract (t - shiftPrefix uStar i.val)} := by
      ext t; simp only [Set.mem_ofPred_eq]
      refine ⟨fun h ↦ by have hi := h i; simp only [Function.update_self] at hi; linarith,
        fun h j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self]; linarith
      · simp only [Function.update_of_ne hji, Pi.one_apply, Set.Icc.coe_one]
        linarith [Int.fract_nonneg (t - shiftPrefix uStar j.val)]
    rw [heq, measureReal_fract_sub_ge (shiftPrefix uStar i.val) (unitInterval.one_sub_nonneg s)
      (by linarith [unitInterval.nonneg s])]; ring
  hyperrectVol_nonneg' a b hab := by
    let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hmeas (i : Fin d) : Measurable (fun t : ℝ ↦ 1 - Int.fract (t - shiftPrefix uStar i.val)) :=
      measurable_const.sub (measurable_fract.comp (measurable_id.sub_const _))
    rw [hyperrectVol_measureReal_sublevel μ _ hmeas hab]
    exact measureReal_nonneg

/-- Pointwise evaluation of `MultivariateCopula.modularShift`. -/
theorem modularShift_apply {d : ℕ} (uStar u : Fin d → unitInterval) :
    modularShift uStar u = (volume.restrict (Set.Ico (0 : ℝ) 1)).real
      {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ u i} := by
  rw [← toFun_eq_coe]; rfl

/-- **Exact attainment at the anchor point**: for every `d : ℕ` and every
`uStar : Fin d → unitInterval`, `modularShift uStar uStar = frechetLowerFun d uStar`. -/
@[simp, grind =]
theorem modularShift_self {d : ℕ} (uStar : Fin d → unitInterval) :
    modularShift uStar uStar = frechetLowerFun d uStar := by
  let g : ℕ → ℝ := fun j ↦ if hj : j < d then 1 - (uStar ⟨j, hj⟩ : ℝ) else 0
  have hg_nonneg (j : ℕ) : 0 ≤ g j := by
    dsimp only [g]; split_ifs with hj <;> [exact unitInterval.one_sub_nonneg _; rfl]
  have hnot_mem {t : ℝ} (ht0 : 0 ≤ t) (hlt : t < ∑ j ∈ Finset.range d, g j)
      (h_all : ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i) : False := by
    have ht_mem : t ∈ ⋃ k ∈ Finset.range d,
        Set.Ico (∑ j ∈ Finset.range k, g j) (∑ j ∈ Finset.range (k + 1), g j) :=
      Ico_subset_biUnion_Ico d (fun k ↦ ∑ j ∈ Finset.range k, g j) (by simpa using ⟨ht0, hlt⟩)
    rw [Set.mem_iUnion₂] at ht_mem
    rcases ht_mem with ⟨k, hk_range, htk_lo, htk_hi⟩
    rw [Finset.sum_range_succ] at htk_hi
    let i : Fin d := ⟨k, Finset.mem_range.mp hk_range⟩
    have hgk : g k = 1 - (uStar i : ℝ) := by simp [g, i.isLt, i]
    have hsk : (∑ j ∈ Finset.range k, g j) = shiftPrefix uStar i.val := rfl
    rw [hsk] at htk_lo; rw [hsk, hgk] at htk_hi
    have hi := h_all i
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith [unitInterval.nonneg (uStar i)]⟩] at hi
    linarith
  have hmeas_ev : MeasurableSet
      {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} := by
    have heq : {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} =
        ⋂ i : Fin d, {t : ℝ | 1 - (uStar i : ℝ) ≤ Int.fract (t - shiftPrefix uStar i.val)} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [heq]; exact MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (measurable_fract.comp (measurable_id.sub_const _))
  rw [modularShift_apply, measureReal_restrict_apply hmeas_ev, frechetLowerFun_def]
  have hsum_ident : (∑ i : Fin d, (uStar i : ℝ)) - ((d : ℝ) - 1) =
      1 - ∑ j ∈ Finset.range d, g j := by
    have hS_eq : ∑ j ∈ Finset.range d, g j = ∑ i : Fin d, (1 - (uStar i : ℝ)) :=
      shiftPrefix_self uStar
    rw [hS_eq, Finset.sum_sub_distrib]; simp; ring
  rw [hsum_ident]
  rcases le_or_gt 1 (∑ j ∈ Finset.range d, g j) with hge1 | hlt1
  · have hempty :
        {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} ∩
          Set.Ico (0 : ℝ) 1 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h_all ht0 ht1 ↦ hnot_mem ht0 (ht1.trans_le hge1) h_all
    rw [hempty, measureReal_empty, max_eq_right (by linarith)]
  · have htail :
        {t : ℝ | ∀ i : Fin d, 1 - Int.fract (t - shiftPrefix uStar i.val) ≤ uStar i} ∩
          Set.Ico (0 : ℝ) 1 = Set.Ico (∑ j ∈ Finset.range d, g j) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
      refine ⟨fun ⟨h_all, ht0, ht1⟩ ↦ ⟨by_contra fun h ↦ hnot_mem ht0 (not_le.mp h) h_all, ht1⟩,
        fun ⟨hge, ht1⟩ ↦ ?_⟩
      have ht0 : 0 ≤ t := (Finset.sum_nonneg fun j _ ↦ hg_nonneg j).trans hge
      refine ⟨fun i ↦ ?_, ht0, ht1⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun j _ _ ↦ hg_nonneg j
      rw [Finset.sum_range_succ, show g i.val = 1 - (uStar i : ℝ) by simp [g, i.isLt]] at hle
      have hsi : ∑ j ∈ Finset.range i.val, g j = shiftPrefix uStar i.val := rfl
      have hsi_nonneg := shiftPrefix_nonneg uStar i.val
      have hts_ge : 1 - (uStar i : ℝ) ≤ t - shiftPrefix uStar i.val := by linarith
      rw [Int.fract_eq_self.mpr ⟨(unitInterval.one_sub_nonneg (uStar i)).trans hts_ge, by linarith⟩]
      linarith
    rw [htail, Real.volume_real_Ico_of_le hlt1.le, max_eq_left (by linarith)]

/-- **Pointwise sharpness of `W_d`**: for every `d : ℕ` and every point
`uStar : Fin d → unitInterval`, there exists a `d`-copula `C` attaining `C uStar = W_d(uStar)`. -/
theorem exists_eq_frechetLowerFun (d : ℕ) (uStar : Fin d → unitInterval) :
    ∃ C : MultivariateCopula d, C uStar = frechetLowerFun d uStar :=
  ⟨modularShift uStar, modularShift_self uStar⟩

/-- **Pointwise lower envelope of `d`-copulas**: for `d ≥ 1` (`[NeZero d]`) and every `u`,
`sInf ((fun C : MultivariateCopula d ↦ C u) '' Set.univ) = frechetLowerFun d u`. -/
theorem sInf_apply_eq_frechetLowerFun (d : ℕ) [NeZero d] (u : Fin d → unitInterval) :
    sInf ((fun C : MultivariateCopula d ↦ C u) '' Set.univ) = frechetLowerFun d u :=
  csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨indep d u, indep d, trivial, rfl⟩
    (by rintro _ ⟨C, _, rfl⟩; exact C.frechetLowerFun_le u)
    fun _ hw ↦ ⟨frechetLowerFun d u, ⟨modularShift u, trivial, modularShift_self u⟩, hw⟩

/-- **Pointwise upper envelope of `d`-copulas**: for `d ≥ 1` (`[NeZero d]`) and every `u`,
`sSup ((fun C : MultivariateCopula d ↦ C u) '' Set.univ) = frechetUpper d u`. -/
theorem sSup_apply_eq_frechetUpper (d : ℕ) [NeZero d] (u : Fin d → unitInterval) :
    sSup ((fun C : MultivariateCopula d ↦ C u) '' Set.univ) = frechetUpper d u :=
  csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨frechetUpper d u, frechetUpper d, trivial, rfl⟩
    (by rintro _ ⟨C, _, rfl⟩; exact C.le_frechetUpper u)
    fun _ hw ↦ ⟨frechetUpper d u, ⟨frechetUpper d, trivial, rfl⟩, hw⟩

/-- **Absence of a concordance-least `d`-copula in dimensions `d ≥ 3`**: for `3 ≤ d`, there exists
no `d`-copula `C_min` satisfying `C_min ≤ C` for all `d`-copulas `C`. -/
theorem not_exists_least_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C_min : MultivariateCopula d, ∀ C : MultivariateCopula d, C_min ≤ C := by
  let _ : NeZero d := ⟨by omega⟩
  rintro ⟨C_min, hmin⟩
  have hEq : (C_min : (Fin d → unitInterval) → ℝ) = frechetLowerFun d := by
    ext u
    exact le_antisymm
      (by simpa only [modularShift_self] using (le_def.mp (hmin (modularShift u))) u)
      (C_min.frechetLowerFun_le u)
  have hd2 := (isMultivariateCopula_frechetLowerFun_iff d).mp (hEq ▸ C_min.isMultivariateCopula)
  omega

end MultivariateCopula

end ProbabilityTheory
