module

public import PaperLib.Statistics.MultipleTesting.EValue
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Finite-Family Order Statistics, Maximizing `k`-Subsets, and Tie-Inclusion Weights

This module develops deterministic combinatorial and measure-theoretic infrastructure for
finite-family decreasing order statistics `Statistics.descOrderStat` on `ι → ℝ`:

1. **Order-statistic counting and measurability API (`Statistics.lt_descOrderStat_iff_card_ge`,
   `Statistics.descOrderStat_le_iff_card_lt`, `Statistics.descOrderStat_lt_iff_card_lt`,
   `Statistics.descOrderStat_one`, `Statistics.measurable_descOrderStat`)**:
   strict and weak counting characterizations, the `k = 1` maximum identity, and Borel
   measurability complementing `PaperLib.Statistics.MultipleTesting.EValue`.
2. **Maximizing `k`-subsets (`ProbabilityTheory.kSubsetArgmax`)**:
   the nonempty finset of `k`-element subsets maximizing `∑ j ∈ A, x j`, characterized by
   `{l | Statistics.descOrderStat x k < x l} ⊆ A ⊆ {l | Statistics.descOrderStat x k ≤ x l}`,
   so every maximizing subset has minimum entry `Statistics.descOrderStat x k`, with measurable
   level sets `measurableSet_kSubsetArgmax_eq`.
3. **Tie-inclusion weights (`ProbabilityTheory.tieInclusionWeight`)**:
   the fraction `ω_j(x)` of maximizing `k`-subsets containing `j`, summing to `k`, satisfying the
   exact piecewise binomial-ratio formula `tieInclusionWeight_eq`, slice monotonicity
   `monotone_tieInclusionWeight_slice`, and measurability.

## References

* Damian Kozbur, *Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics with
  Discussion of Applications to Multiple Testing*, arXiv:2107.10766 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Finset

/-! ### 1. Decreasing Order-Statistic Counting and Measurability API -/

namespace Statistics

/-- Strict lower-bound counting characterization of `Statistics.descOrderStat`: for
`1 ≤ k ≤ Fintype.card ι`, `c < descOrderStat v k` iff at least `k` entries strictly exceed `c`.
-/
theorem lt_descOrderStat_iff_card_ge {ι L : Type*} [Fintype ι] [LinearOrder L] [Inhabited L]
    (v : ι → L) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) (c : L) :
    c < descOrderStat v k ↔ k ≤ #(Finset.univ.filter fun i ↦ c < v i) := by
  classical
  constructor
  · intro hlt
    have hcard : k ≤ #(Finset.univ.filter fun i ↦ descOrderStat v k ≤ v i) :=
      (le_descOrderStat_iff_card_ge v hk₁ hk₂ _).mp le_rfl
    refine hcard.trans (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hlt.trans_le hi
  · intro hcard
    let F := Finset.univ.filter fun i : ι ↦ c < v i
    have hFne : F.Nonempty := Finset.card_pos.mp (hk₁.trans hcard)
    let d : L := F.inf' hFne v
    have hcd : c < d := (Finset.lt_inf'_iff hFne).mpr fun i hi ↦
      (Finset.mem_filter.mp hi).2
    have hsub : F ⊆ Finset.univ.filter fun i : ι ↦ d ≤ v i := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.inf'_le v hi⟩
    have hd_le : d ≤ descOrderStat v k :=
      (le_descOrderStat_iff_card_ge v hk₁ hk₂ d).mpr (hcard.trans (Finset.card_le_card hsub))
    exact hcd.trans_le hd_le

/-- Weak upper-bound counting characterization of `Statistics.descOrderStat`: for
`1 ≤ k ≤ Fintype.card ι`, `descOrderStat v k ≤ c` iff strictly fewer than `k` entries exceed `c`.
-/
theorem descOrderStat_le_iff_card_lt {ι L : Type*} [Fintype ι] [LinearOrder L] [Inhabited L]
    (v : ι → L) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) (c : L) :
    descOrderStat v k ≤ c ↔ #(Finset.univ.filter fun i ↦ c < v i) < k := by
  classical
  rw [← not_lt, lt_descOrderStat_iff_card_ge v hk₁ hk₂ c, not_le]

/-- Strict upper-bound counting characterization of `Statistics.descOrderStat`: for
`1 ≤ k ≤ Fintype.card ι`, `descOrderStat v k < c` iff strictly fewer than `k` entries are at
least `c`. -/
theorem descOrderStat_lt_iff_card_lt {ι L : Type*} [Fintype ι] [LinearOrder L] [Inhabited L]
    (v : ι → L) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) (c : L) :
    descOrderStat v k < c ↔ #(Finset.univ.filter fun i ↦ c ≤ v i) < k := by
  classical
  rw [← not_le, le_descOrderStat_iff_card_ge v hk₁ hk₂ c, not_le]

/-- For `k = 1` on a nonempty finite domain `ι`, `Statistics.descOrderStat v 1` equals the
maximum entry of `v`. -/
theorem descOrderStat_one {ι L : Type*} [Fintype ι] [Nonempty ι] [LinearOrder L] [Inhabited L]
    (v : ι → L) :
    descOrderStat v 1 = Finset.univ.sup' Finset.univ_nonempty v := by
  classical
  refine le_antisymm ?_ ?_
  · rw [descOrderStat_le_iff_card_lt v le_rfl Fintype.card_pos]
    have hempty : Finset.univ.filter (fun i : ι ↦
        Finset.univ.sup' Finset.univ_nonempty v < v i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      exact not_lt_of_ge (Finset.le_sup' v (Finset.mem_univ i))
    rw [hempty, Finset.card_empty]
    exact zero_lt_one
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [le_descOrderStat_iff_card_ge v le_rfl Fintype.card_pos]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

/-- Borel measurability of `fun v : ι → ℝ ↦ Statistics.descOrderStat v k`. -/
@[fun_prop]
theorem measurable_descOrderStat {ι : Type*} [Fintype ι] (k : ℕ) :
    Measurable (fun v : ι → ℝ ↦ descOrderStat v k) := by
  classical
  by_cases h : 1 ≤ k ∧ k ≤ Fintype.card ι
  · refine measurable_of_Ici fun c ↦ ?_
    have hpre : (fun v : ι → ℝ ↦ descOrderStat v k) ⁻¹' Set.Ici c =
        {v : ι → ℝ | k ≤ ∑ i : ι, if c ≤ v i then (1 : ℕ) else 0} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
        le_descOrderStat_iff_card_ge v h.1 h.2 c, Finset.card_filter]
    rw [hpre]
    refine measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  · have heq : (fun v : ι → ℝ ↦ descOrderStat v k) = fun _ ↦ 0 := by
      ext v
      rw [descOrderStat_def, dite_eq_right h]
      rfl
    rw [heq]
    exact measurable_const

end Statistics

namespace ProbabilityTheory


section KSubsetArgmax

variable {ι : Type*} [Fintype ι]

/-- The finset of `k`-element subsets `A ⊆ Finset.univ` maximizing the coordinate sum
`∑ j ∈ A, x j`. -/
def kSubsetArgmax [DecidableEq ι] (k : ℕ) (x : ι → ℝ) : Finset (Finset ι) := by
  classical
  exact (Finset.univ.powersetCard k).filter fun A ↦
    ∀ B ∈ Finset.univ.powersetCard k, ∑ j ∈ B, x j ≤ ∑ j ∈ A, x j

/-- Membership characterization of `ProbabilityTheory.kSubsetArgmax`. -/
@[simp, grind =]
theorem mem_kSubsetArgmax [DecidableEq ι] {k : ℕ} {x : ι → ℝ} {A : Finset ι} :
    A ∈ kSubsetArgmax k x ↔
      #A = k ∧ ∀ B : Finset ι, #B = k → ∑ j ∈ B, x j ≤ ∑ j ∈ A, x j := by
  classical
  simp [kSubsetArgmax, Finset.mem_powersetCard]

/-- When `k ≤ Fintype.card ι`, `kSubsetArgmax k x` is nonempty. -/
theorem kSubsetArgmax_nonempty [DecidableEq ι] {k : ℕ} (hkp : k ≤ Fintype.card ι)
    (x : ι → ℝ) : (kSubsetArgmax k x).Nonempty := by
  have hp : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa)
  obtain ⟨A, hAp, hAmax⟩ := Finset.exists_max_image _ (fun A : Finset ι ↦ ∑ j ∈ A, x j) hp
  refine ⟨A, mem_kSubsetArgmax.mpr ⟨(Finset.mem_powersetCard.mp hAp).2, fun B hBk ↦ ?_⟩⟩
  exact hAmax B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBk⟩)

private lemma sum_split_filter_ge_gt {ι : Type*} [DecidableEq ι] (S G GE : Finset ι)
    (hG_sub_GE : G ⊆ GE) (f : ι → ℝ)
    (hzero : ∀ j ∈ (S ∩ GE) \ G, f j = 0) :
    ∑ j ∈ S, f j = ∑ j ∈ S ∩ G, f j + ∑ j ∈ S \ GE, f j := by
  have h1 : ∑ j ∈ S, f j = ∑ j ∈ S \ GE, f j + ∑ j ∈ S ∩ GE, f j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S GE), Finset.sdiff_union_inter]
  have h2 : ∑ j ∈ S ∩ GE, f j = ∑ j ∈ (S ∩ GE) \ G, f j + ∑ j ∈ (S ∩ GE) ∩ G, f j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (S ∩ GE) G), Finset.sdiff_union_inter]
  have hinter : (S ∩ GE) ∩ G = S ∩ G := by
    ext j
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨hjS, _⟩, hjG⟩ ↦ ⟨hjS, hjG⟩, fun ⟨hjS, hjG⟩ ↦ ⟨⟨hjS, hG_sub_GE hjG⟩, hjG⟩⟩
  rw [h1, h2, hinter, Finset.sum_eq_zero hzero, zero_add, add_comm]

/-- Structural characterization of maximizing `k`-subsets via the threshold
`m = Statistics.descOrderStat x k`: `A ∈ kSubsetArgmax k x` iff `#A = k` and
`{l | m < x l} ⊆ A ⊆ {l | m ≤ x l}`. -/
theorem mem_kSubsetArgmax_iff [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι)
    (x : ι → ℝ) (A : Finset ι) :
    A ∈ kSubsetArgmax k x ↔
      #A = k ∧ Finset.univ.filter (fun l ↦ Statistics.descOrderStat x k < x l) ⊆ A ∧
        A ⊆ Finset.univ.filter (fun l ↦ Statistics.descOrderStat x k ≤ x l) := by
  let m := Statistics.descOrderStat x k
  let G := Finset.univ.filter (fun l : ι ↦ m < x l)
  let GE := Finset.univ.filter (fun l : ι ↦ m ≤ x l)
  have hG_lt : #G < k := (Statistics.descOrderStat_le_iff_card_lt x hk hkp m).mp le_rfl
  have hGE_ge : k ≤ #GE := (Statistics.le_descOrderStat_iff_card_ge x hk hkp m).mp le_rfl
  have hG_sub_GE : G ⊆ GE := fun l hl ↦ by
    simp only [G, GE, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.le
  have hA0 : ∃ A₀ : Finset ι, #A₀ = k ∧ G ⊆ A₀ ∧ A₀ ⊆ GE := by
    have hdiff : k - #G ≤ #(GE \ G) := by
      rw [Finset.card_sdiff_of_subset hG_sub_GE]
      omega
    obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨G ∪ E₀, ?_, Finset.subset_union_left,
      Finset.union_subset hG_sub_GE (hE₀_sub.trans Finset.sdiff_subset)⟩
    have hdisj : Disjoint G E₀ := Finset.disjoint_left.mpr fun l hl hE ↦
      (Finset.mem_sdiff.mp (hE₀_sub hE)).2 hl
    rw [Finset.card_union_of_disjoint hdisj, hE₀_card]
    omega
  have hsum_diff : ∀ S : Finset ι, #S = k →
      ∑ j ∈ S, x j - (k : ℝ) * m =
        ∑ j ∈ S ∩ G, (x j - m) + ∑ j ∈ S \ GE, (x j - m) := by
    intro S hSk
    have hsplit := sum_split_filter_ge_gt S G GE hG_sub_GE (fun j ↦ x j - m) fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_inter, GE, G, Finset.mem_filter,
        Finset.mem_univ, true_and, not_lt] at hj
      linarith [hj.1.2, hj.2]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hSk, nsmul_eq_mul] at hsplit
    exact hsplit
  have hsum_le : ∀ S : Finset ι, #S = k →
      ∑ j ∈ S, x j - (k : ℝ) * m ≤ ∑ j ∈ G, (x j - m) := by
    intro S hSk
    rw [hsum_diff S hSk]
    have h1 : ∑ j ∈ S ∩ G, (x j - m) ≤ ∑ j ∈ G, (x j - m) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j hj _ ↦ by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        linarith
    have h2 : ∑ j ∈ S \ GE, (x j - m) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ by
        simp only [Finset.mem_sdiff, GE, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hj
        linarith [hj.2]
    linarith
  obtain ⟨A₀, hA₀_card, hA₀_G, hA₀_GE⟩ := hA0
  have hA₀_eq : ∑ j ∈ A₀, x j - (k : ℝ) * m = ∑ j ∈ G, (x j - m) := by
    rw [hsum_diff A₀ hA₀_card, Finset.inter_eq_right.mpr hA₀_G,
      Finset.sdiff_eq_empty_iff_subset.mpr hA₀_GE, Finset.sum_empty, add_zero]
  rw [mem_kSubsetArgmax]
  constructor
  · rintro ⟨hAk, hmax⟩
    have hge := hmax A₀ hA₀_card
    have hA_eq : ∑ j ∈ A, x j - (k : ℝ) * m = ∑ j ∈ G, (x j - m) := by linarith [hsum_le A hAk]
    have h1 : ∑ j ∈ A ∩ G, (x j - m) ≤ ∑ j ∈ G, (x j - m) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j hj _ ↦ by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hj; linarith
    have h2 : ∑ j ∈ A \ GE, (x j - m) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ by
        simp only [Finset.mem_sdiff, GE, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hj
        linarith [hj.2]
    rw [hsum_diff A hAk] at hA_eq
    have h1_eq : ∑ j ∈ A ∩ G, (x j - m) = ∑ j ∈ G, (x j - m) := by linarith
    have h2_eq : ∑ j ∈ A \ GE, (x j - m) = 0 := by linarith
    refine ⟨hAk, ?_, ?_⟩
    · by_contra hnot
      obtain ⟨l, hlG, hlA⟩ := Finset.not_subset.mp hnot
      have hlt_term : 0 < x l - m := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlG; linarith
      have hl_sdiff : l ∈ G \ (A ∩ G) :=
        Finset.mem_sdiff.mpr ⟨hlG, fun h ↦ hlA (Finset.mem_inter.mp h).1⟩
      have hsdiff_pos : 0 < ∑ j ∈ G \ (A ∩ G), (x j - m) :=
        Finset.sum_pos' (fun j hj ↦ by
          simp only [Finset.mem_sdiff, G, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          linarith [hj.1]) ⟨l, hl_sdiff, hlt_term⟩
      have hadd := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := G))
        (f := fun j ↦ x j - m)
      rw [h1_eq] at hadd
      linarith
    · by_contra hnot
      obtain ⟨l, hlA, hlGE⟩ := Finset.not_subset.mp hnot
      have hl_sdiff : l ∈ A \ GE := Finset.mem_sdiff.mpr ⟨hlA, hlGE⟩
      have hlt_term : x l - m < 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hlGE; linarith
      have hneg : ∑ j ∈ A \ GE, (x j - m) < 0 := by
        have hpos := Finset.sum_pos' (f := fun j ↦ m - x j) (fun j hj ↦ by
          simp only [Finset.mem_sdiff, GE, Finset.mem_filter, Finset.mem_univ, true_and,
            not_le] at hj
          linarith [hj.2]) ⟨l, hl_sdiff, by linarith⟩
        simp only [Finset.sum_sub_distrib] at hpos h2_eq
        linarith
      linarith
  · rintro ⟨hAk, hGA, hAGE⟩
    refine ⟨hAk, fun B hBk ↦ ?_⟩
    have hA_eq : ∑ j ∈ A, x j - (k : ℝ) * m = ∑ j ∈ G, (x j - m) := by
      rw [hsum_diff A hAk, Finset.inter_eq_right.mpr hGA,
        Finset.sdiff_eq_empty_iff_subset.mpr hAGE, Finset.sum_empty, add_zero]
    linarith [hsum_le B hBk]

/-- Every maximizing `k`-subset `A ∈ kSubsetArgmax k x` has minimum entry
`Statistics.descOrderStat x k`. -/
theorem inf'_mem_kSubsetArgmax [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι)
    {x : ι → ℝ} {A : Finset ι} (hA : A ∈ kSubsetArgmax k x)
    (hAne : A.Nonempty :=
      Finset.card_pos.mp (hk.trans_eq ((mem_kSubsetArgmax.mp hA).1.symm))) :
    A.inf' hAne x = Statistics.descOrderStat x k := by
  obtain ⟨hAk, _, hAGE⟩ := (mem_kSubsetArgmax_iff hk hkp x A).mp hA
  refine le_antisymm ?_ (Finset.le_inf' hAne x fun j hj ↦ (Finset.mem_filter.mp (hAGE hj)).2)
  by_contra hlt
  push Not at hlt
  have hsub : A ⊆ Finset.univ.filter (fun l : ι ↦ Statistics.descOrderStat x k < x l) :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_lt_of_le hlt (Finset.inf'_le x hj)⟩
  have hcard : k ≤ #{l : ι | Statistics.descOrderStat x k < x l} := by
    simpa [hAk] using Finset.card_le_card hsub
  exact not_lt_of_ge hcard ((Statistics.descOrderStat_le_iff_card_lt x hk hkp _).mp le_rfl)

end KSubsetArgmax

/-! ### 4. Tie-Inclusion Weights -/

section TieInclusionWeight

variable {ι : Type*} [Fintype ι]

/-- The tie-inclusion weight `ω_j(x)`: the fraction of maximizing `k`-subsets containing `j`. -/
def tieInclusionWeight (k : ℕ) (x : ι → ℝ) (j : ι) : ℝ := by
  classical
  exact (#((kSubsetArgmax k x).filter (j ∈ ·)) : ℝ) / (#(kSubsetArgmax k x) : ℝ)


/-- Defining formula for `ProbabilityTheory.tieInclusionWeight` with an arbitrary
`[DecidableEq ι]` instance. -/
theorem tieInclusionWeight_def [DecidableEq ι] (k : ℕ) (x : ι → ℝ) (j : ι) :
    tieInclusionWeight k x j =
      (#((kSubsetArgmax k x).filter (j ∈ ·)) : ℝ) / (#(kSubsetArgmax k x) : ℝ) := by
  dsimp only [tieInclusionWeight]
  have heq : (Classical.decEq ι) = ‹DecidableEq ι› := Subsingleton.elim _ _
  cases heq
  rfl

/-- Nonnegativity of `ProbabilityTheory.tieInclusionWeight`. -/
theorem tieInclusionWeight_nonneg (k : ℕ) (x : ι → ℝ) (j : ι) :
    0 ≤ tieInclusionWeight k x j := by
  classical
  rw [tieInclusionWeight_def]
  positivity

/-- Upper bound `tieInclusionWeight k x j ≤ 1`. -/
theorem tieInclusionWeight_le_one (k : ℕ) (x : ι → ℝ) (j : ι) :
    tieInclusionWeight k x j ≤ 1 := by
  classical
  rw [tieInclusionWeight_def]
  by_cases h : #(kSubsetArgmax k x) = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- The tie-inclusion weights sum to `k` whenever `k ≤ Fintype.card ι`. -/
theorem sum_tieInclusionWeight {k : ℕ} (hkp : k ≤ Fintype.card ι) (x : ι → ℝ) :
    ∑ j : ι, tieInclusionWeight k x j = k := by
  classical
  simp_rw [tieInclusionWeight_def, ← Finset.sum_div]
  have hpos : (0 : ℝ) < #(kSubsetArgmax k x) :=
    Nat.cast_pos.mpr (kSubsetArgmax_nonempty hkp x).card_pos
  have hnum : ∑ j : ι, (#((kSubsetArgmax k x).filter (j ∈ ·)) : ℝ) =
      (#(kSubsetArgmax k x) : ℝ) * k := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    calc ∑ A ∈ kSubsetArgmax k x, ∑ j : ι, (if j ∈ A then (1 : ℝ) else 0)
        = ∑ A ∈ kSubsetArgmax k x, (#A : ℝ) := Finset.sum_congr rfl fun A _ ↦ by simp
      _ = ∑ _A ∈ kSubsetArgmax k x, (k : ℝ) :=
          Finset.sum_congr rfl fun A hA ↦ by rw [(mem_kSubsetArgmax.mp hA).1]
      _ = (#(kSubsetArgmax k x) : ℝ) * k := by simp
  rw [hnum, mul_div_cancel_left₀ _ hpos.ne']

private lemma card_kSubsetArgmax_eq_choose [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (x : ι → ℝ) (j : ι)
    (hxj : x j = Statistics.descOrderStat x k) :
    #(kSubsetArgmax k x) =
      (#{l : ι | x j ≤ x l} - #{l : ι | x j < x l}).choose (k - #{l : ι | x j < x l}) := by
  let G : Finset ι := Finset.univ.filter fun l ↦ x j < x l
  let GE : Finset ι := Finset.univ.filter fun l ↦ x j ≤ x l
  let E : Finset ι := GE \ G
  have hG_sub_GE : G ⊆ GE := fun l hl ↦ by
    simp only [G, GE, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl.le
  have hE_card : #E = #GE - #G := Finset.card_sdiff_of_subset hG_sub_GE
  have hgk : #G < k := by
    simpa [G, hxj] using (Statistics.descOrderStat_le_iff_card_lt x hk hkp _).mp le_rfl
  rw [← hE_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ ↦ A \ G) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAk, hGA, hAGE⟩ := (mem_kSubsetArgmax_iff hk hkp x A).mp hA
    rw [← hxj] at hGA hAGE
    refine Finset.mem_powersetCard.mpr ⟨fun l hl ↦ ?_, by rw [Finset.card_sdiff_of_subset hGA, hAk]⟩
    obtain ⟨hlA, hlG⟩ := Finset.mem_sdiff.mp hl
    exact Finset.mem_sdiff.mpr ⟨hAGE hlA, hlG⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have hGA₁ := ((mem_kSubsetArgmax_iff hk hkp x A₁).mp hA₁).2.1
    have hGA₂ := ((mem_kSubsetArgmax_iff hk hkp x A₂).mp hA₂).2.1
    rw [← hxj] at hGA₁ hGA₂
    rw [← Finset.union_sdiff_of_subset hGA₁, ← Finset.union_sdiff_of_subset hGA₂, heq]
  · intro B hB
    obtain ⟨hBE, hBk⟩ := Finset.mem_powersetCard.mp hB
    have hdisj : Disjoint G B := Finset.disjoint_left.mpr fun l hlG hlB ↦
      (Finset.mem_sdiff.mp (hBE hlB)).2 hlG
    refine ⟨G ∪ B, (mem_kSubsetArgmax_iff hk hkp x (G ∪ B)).mpr ⟨?_, ?_, ?_⟩,
      Finset.union_sdiff_cancel_left hdisj⟩
    · rw [Finset.card_union_of_disjoint hdisj, hBk]; exact Nat.add_sub_cancel' hgk.le
    · rw [← hxj]; exact Finset.subset_union_left
    · rw [← hxj]; exact Finset.union_subset hG_sub_GE (hBE.trans Finset.sdiff_subset)

private lemma card_kSubsetArgmax_filter_eq_choose [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (x : ι → ℝ) (j : ι)
    (hxj : x j = Statistics.descOrderStat x k) :
    #((kSubsetArgmax k x).filter (j ∈ ·)) =
      (#{l : ι | x j ≤ x l} - #{l : ι | x j < x l} - 1).choose
        (k - #{l : ι | x j < x l} - 1) := by
  let G : Finset ι := Finset.univ.filter fun l ↦ x j < x l
  let GE : Finset ι := Finset.univ.filter fun l ↦ x j ≤ x l
  let E : Finset ι := GE \ G
  have hG_sub_GE : G ⊆ GE := fun l hl ↦ by
    simp only [G, GE, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl.le
  have hE_card : #E = #GE - #G := Finset.card_sdiff_of_subset hG_sub_GE
  have hjE : j ∈ E := by simp [E, GE, G]
  have hEe_card : #(E.erase j) = #GE - #G - 1 := by rw [Finset.card_erase_of_mem hjE, hE_card]
  have hgk : #G < k := by
    simpa [G, hxj] using (Statistics.descOrderStat_le_iff_card_lt x hk hkp _).mp le_rfl
  rw [← hEe_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ ↦ (A \ G).erase j) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hA_arg, hjA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAk, hGA, hAGE⟩ := (mem_kSubsetArgmax_iff hk hkp x A).mp hA_arg
    rw [← hxj] at hGA hAGE
    refine Finset.mem_powersetCard.mpr ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨hlj, hl_sdiff⟩ := Finset.mem_erase.mp hl
      obtain ⟨hlA, hlG⟩ := Finset.mem_sdiff.mp hl_sdiff
      exact Finset.mem_erase.mpr ⟨hlj, Finset.mem_sdiff.mpr ⟨hAGE hlA, hlG⟩⟩
    · have hj_sdiff : j ∈ A \ G := Finset.mem_sdiff.mpr ⟨hjA, by simp [G]⟩
      rw [Finset.card_erase_of_mem hj_sdiff, Finset.card_sdiff_of_subset hGA, hAk]
  · intro A₁ hA₁ A₂ hA₂ heq
    obtain ⟨hA₁_arg, hjA₁⟩ := Finset.mem_filter.mp hA₁
    obtain ⟨hA₂_arg, hjA₂⟩ := Finset.mem_filter.mp hA₂
    have hGA₁ := ((mem_kSubsetArgmax_iff hk hkp x A₁).mp hA₁_arg).2.1
    have hGA₂ := ((mem_kSubsetArgmax_iff hk hkp x A₂).mp hA₂_arg).2.1
    rw [← hxj] at hGA₁ hGA₂
    have hsdiff_eq : A₁ \ G = A₂ \ G := by
      rw [← Finset.insert_erase (Finset.mem_sdiff.mpr ⟨hjA₁, by simp [G]⟩),
        ← Finset.insert_erase (Finset.mem_sdiff.mpr ⟨hjA₂, by simp [G]⟩), heq]
    rw [← Finset.union_sdiff_of_subset hGA₁, ← Finset.union_sdiff_of_subset hGA₂, hsdiff_eq]
  · intro C hC
    obtain ⟨hCE, hCk⟩ := Finset.mem_powersetCard.mp hC
    have hjC : j ∉ C := fun h ↦ (Finset.mem_erase.mp (hCE h)).1 rfl
    have hC_sub_E : C ⊆ E := hCE.trans (Finset.erase_subset j E)
    have hdisj_G : Disjoint G (insert j C) := Finset.disjoint_insert_right.mpr
      ⟨by simp [G], Finset.disjoint_left.mpr fun l hlG hlC ↦
        (Finset.mem_sdiff.mp (hC_sub_E hlC)).2 hlG⟩
    refine ⟨G ∪ insert j C, Finset.mem_filter.mpr
      ⟨(mem_kSubsetArgmax_iff hk hkp x (G ∪ insert j C)).mpr ⟨?_, ?_, ?_⟩,
        Finset.mem_union_right G (Finset.mem_insert_self j C)⟩,
      by rw [Finset.union_sdiff_cancel_left hdisj_G, Finset.erase_insert hjC]⟩
    · rw [Finset.card_union_of_disjoint hdisj_G, Finset.card_insert_of_notMem hjC, hCk]
      change #G + (k - #G - 1 + 1) = k
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt hgk), Nat.add_sub_cancel' hgk.le]
    · rw [← hxj]; exact Finset.subset_union_left
    · rw [← hxj]
      exact Finset.union_subset hG_sub_GE
        ((Finset.insert_subset_iff.mpr ⟨hjE, hC_sub_E⟩).trans Finset.sdiff_subset)

/-- Exact closed-form formula for `tieInclusionWeight k x j` in terms of the strict exceedance count
`g = #{l | x j < x l}` and weak exceedance count `h = #{l | x j ≤ x l}`. -/
theorem tieInclusionWeight_eq {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι)
    (x : ι → ℝ) (j : ι) :
    let g := #{l : ι | x j < x l}
    let h := #{l : ι | x j ≤ x l}
    tieInclusionWeight k x j =
      if h < k then 1 else if k ≤ g then 0 else ((k : ℝ) - g) / (h - g) := by
  classical
  intro g h
  rw [tieInclusionWeight_def]
  have hMpos : (0 : ℝ) < #(kSubsetArgmax k x) :=
    Nat.cast_pos.mpr (kSubsetArgmax_nonempty hkp x).card_pos
  by_cases hhk : h < k
  · rw [ite_eq_left hhk]
    have hlt : Statistics.descOrderStat x k < x j :=
      (Statistics.descOrderStat_lt_iff_card_lt x hk hkp (x j)).mpr hhk
    have hfilt : (kSubsetArgmax k x).filter (j ∈ ·) = kSubsetArgmax k x := by
      rw [Finset.filter_eq_self]
      intro A hA
      exact ((mem_kSubsetArgmax_iff hk hkp x A).mp hA).2.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    rw [hfilt, div_self hMpos.ne']
  · rw [ite_eq_right hhk]
    by_cases hkg : k ≤ g
    · rw [ite_eq_left hkg]
      have hgt : x j < Statistics.descOrderStat x k :=
        (Statistics.lt_descOrderStat_iff_card_ge x hk hkp (x j)).mpr hkg
      have hfilt : (kSubsetArgmax k x).filter (j ∈ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A hA hjA
        exact not_le_of_gt hgt
          (Finset.mem_filter.mp (((mem_kSubsetArgmax_iff hk hkp x A).mp hA).2.2 hjA)).2
      simp [hfilt]
    · rw [ite_eq_right hkg]
      have hgk : g < k := lt_of_not_ge hkg
      have hkh : k ≤ h := not_lt.mp hhk
      have hxj : x j = Statistics.descOrderStat x k := le_antisymm
        (not_lt.mp fun hlt ↦ hhk ((Statistics.descOrderStat_lt_iff_card_lt x hk hkp (x j)).mp hlt))
        (not_lt.mp fun hlt ↦ hkg ((Statistics.lt_descOrderStat_iff_card_ge x hk hkp (x j)).mp hlt))
      have hM_eq := card_kSubsetArgmax_eq_choose hk hkp x j hxj
      have hMj_eq := card_kSubsetArgmax_filter_eq_choose hk hkp x j hxj
      change #(kSubsetArgmax k x) = (h - g).choose (k - g) at hM_eq
      change #((kSubsetArgmax k x).filter (j ∈ ·)) = (h - g - 1).choose (k - g - 1) at hMj_eq
      rw [hM_eq, hMj_eq]
      have hbinom := Nat.add_one_mul_choose_eq (h - g - 1) (k - g - 1)
      have hhg1 : h - g - 1 + 1 = h - g := by omega
      have hkg1 : k - g - 1 + 1 = k - g := by omega
      rw [hhg1, hkg1] at hbinom
      have hbinomR : ((h - g : ℕ) : ℝ) * ((h - g - 1).choose (k - g - 1) : ℝ) =
          ((h - g).choose (k - g) : ℝ) * ((k - g : ℕ) : ℝ) := by exact_mod_cast hbinom
      have hden1 : ((h - g).choose (k - g) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hden2 : (h : ℝ) - g ≠ 0 := by
        have : (g : ℝ) < h := Nat.cast_lt.mpr (by omega); linarith
      rw [Nat.cast_sub (by omega), Nat.cast_sub hgk.le] at hbinomR
      rw [div_eq_div_iff hden1 hden2]
      linarith

/-- Slice monotonicity of `tieInclusionWeight`: if `x₁ j - x₁ l ≤ x₂ j - x₂ l` for all `l`, then
`tieInclusionWeight k x₁ j ≤ tieInclusionWeight k x₂ j`. -/
theorem monotone_tieInclusionWeight_slice {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι)
    {x₁ x₂ : ι → ℝ} (j : ι) (hdiff : ∀ l : ι, x₁ j - x₁ l ≤ x₂ j - x₂ l) :
    tieInclusionWeight k x₁ j ≤ tieInclusionWeight k x₂ j := by
  classical
  let g₁ := #{l : ι | x₁ j < x₁ l}
  let h₁ := #{l : ι | x₁ j ≤ x₁ l}
  let g₂ := #{l : ι | x₂ j < x₂ l}
  let h₂ := #{l : ι | x₂ j ≤ x₂ l}
  have hg : g₂ ≤ g₁ := Finset.card_le_card fun l hl ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; linarith [hdiff l]
  have hh : h₂ ≤ h₁ := Finset.card_le_card fun l hl ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; linarith [hdiff l]
  have hlt1 : g₁ < h₁ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl.le,
    fun heq ↦ by have hj1 : j ∈ Finset.univ.filter (fun l ↦ x₁ j ≤ x₁ l) := by simp
                 rw [← heq] at hj1; simp at hj1⟩)
  have hlt2 : g₂ < h₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun l hl ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl.le,
    fun heq ↦ by have hj2 : j ∈ Finset.univ.filter (fun l ↦ x₂ j ≤ x₂ l) := by simp
                 rw [← heq] at hj2; simp at hj2⟩)
  rw [tieInclusionWeight_eq hk hkp x₁ j, tieInclusionWeight_eq hk hkp x₂ j]
  change (if h₁ < k then 1 else if k ≤ g₁ then 0 else ((k : ℝ) - g₁) / (h₁ - g₁)) ≤
    if h₂ < k then 1 else if k ≤ g₂ then 0 else ((k : ℝ) - g₂) / (h₂ - g₂)
  by_cases ha1 : h₁ < k
  · have ha2 : h₂ < k := lt_of_le_of_lt hh ha1
    simp [ha1, ha2]
  · rw [ite_eq_right ha1]
    by_cases hb1 : k ≤ g₁
    · rw [ite_eq_left hb1]
      split_ifs with ha2 hb2
      · exact zero_le_one
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (lt_of_not_ge hb2).le))
          (sub_nonneg.mpr (Nat.cast_le.mpr hlt2.le))
    · rw [ite_eq_right hb1]
      have hg1 : (g₁ : ℝ) < k := Nat.cast_lt.mpr (lt_of_not_ge hb1)
      have hh1 : (k : ℝ) ≤ h₁ := Nat.cast_le.mpr (not_lt.mp ha1)
      have hpos1 : (0 : ℝ) < (h₁ : ℝ) - g₁ := by linarith
      by_cases ha2 : h₂ < k
      · rw [ite_eq_left ha2, div_le_one hpos1]; linarith
      · rw [ite_eq_right ha2]
        by_cases hb2 : k ≤ g₂
        · exact absurd (hb2.trans hg) hb1
        · rw [ite_eq_right hb2]
          have hg2 : (g₂ : ℝ) < k := Nat.cast_lt.mpr (lt_of_not_ge hb2)
          have hh2 : (k : ℝ) ≤ h₂ := Nat.cast_le.mpr (not_lt.mp ha2)
          have hgR : (g₂ : ℝ) ≤ g₁ := Nat.cast_le.mpr hg
          have hhR : (h₂ : ℝ) ≤ h₁ := Nat.cast_le.mpr hh
          have hpos2 : (0 : ℝ) < (h₂ : ℝ) - g₂ := by linarith
          rw [div_le_div_iff₀ hpos1 hpos2]
          nlinarith

private lemma measurableSet_mem_kSubsetArgmax [DecidableEq ι] (k : ℕ) (A : Finset ι) :
    MeasurableSet {x : ι → ℝ | A ∈ kSubsetArgmax k x} := by
  by_cases hAk : #A = k
  · have heq : {x : ι → ℝ | A ∈ kSubsetArgmax k x} =
        ⋂ B ∈ (Finset.univ.powersetCard k), {x : ι → ℝ | ∑ j ∈ B, x j ≤ ∑ j ∈ A, x j} := by
      ext x; simp [mem_kSubsetArgmax, hAk, Finset.mem_powersetCard]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun B _ ↦
      measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
        (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  · have heq : {x : ι → ℝ | A ∈ kSubsetArgmax k x} = ∅ := by
      ext x; simp [mem_kSubsetArgmax, hAk]
    rw [heq]
    exact MeasurableSet.empty

/-- Level sets `{x : ι → ℝ | kSubsetArgmax k x = M}` are Borel measurable. -/
theorem measurableSet_kSubsetArgmax_eq [DecidableEq ι] (k : ℕ)
    (M : Finset (Finset ι)) :
    MeasurableSet {x : ι → ℝ | kSubsetArgmax k x = M} := by
  by_cases hM : M ⊆ Finset.univ.powersetCard k
  · have heq : {x : ι → ℝ | kSubsetArgmax k x = M} =
        (⋂ A ∈ M, {x : ι → ℝ | A ∈ kSubsetArgmax k x}) ∩
          (⋂ A ∈ (Finset.univ.powersetCard k \ M), {x : ι → ℝ | A ∉ kSubsetArgmax k x}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨fun hx ↦ hx ▸ ⟨fun _ h ↦ h, fun _ h ↦ h.2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      ext A
      exact ⟨fun hA ↦ by_contra fun hAnM ↦ h2 A ⟨(mem_kSubsetArgmax.mp hA).1, hAnM⟩ hA, h1 A⟩
    rw [heq]
    exact MeasurableSet.inter (MeasurableSet.biInter (Finset.countable_toSet _) fun A _ ↦
        measurableSet_mem_kSubsetArgmax k A)
      (MeasurableSet.biInter (Finset.countable_toSet _) fun A _ ↦
        (measurableSet_mem_kSubsetArgmax k A).compl)
  · have heq : {x : ι → ℝ | kSubsetArgmax k x = M} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hM fun A hA ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, (mem_kSubsetArgmax.mp (hx ▸ hA)).1⟩
    rw [heq]
    exact MeasurableSet.empty

/-- Measurability of `tieInclusionWeight k · j : (ι → ℝ) → ℝ`. -/
@[fun_prop]
theorem measurable_tieInclusionWeight (k : ℕ) (j : ι) :
    Measurable fun x : ι → ℝ ↦ tieInclusionWeight k x j := by
  classical
  have heq : (fun x : ι → ℝ ↦ tieInclusionWeight k x j) =
      fun x ↦ ∑ M ∈ (Finset.univ.powersetCard k).powerset,
        {x : ι → ℝ | kSubsetArgmax k x = M}.indicator
          (fun _ ↦ (#(M.filter (j ∈ ·)) : ℝ) / (#M : ℝ)) x := by
    ext x
    have hmem : kSubsetArgmax k x ∈ (Finset.univ.powersetCard k).powerset :=
      Finset.mem_powerset.mpr fun A hA ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, (mem_kSubsetArgmax.mp hA).1⟩
    rw [Finset.sum_eq_single_of_mem (kSubsetArgmax k x) hmem]
    · simp [tieInclusionWeight_def]
    · intro M _ hM
      simp [Set.indicator, Ne.symm hM]
  rw [heq]
  exact Finset.measurable_sum _ fun M _ ↦
    measurable_const.indicator (measurableSet_kSubsetArgmax_eq k M)

end TieInclusionWeight

end ProbabilityTheory
