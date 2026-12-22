module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Without-Replacement Variances, Poisson Overflow Bounds, and Martingale Bernstein

Reusable finite-population variance, Poisson Chernoff overflow, and discrete-time martingale
concentration inequalities:

1. **Exact without-replacement subset-sum variance**:
   - `ProbabilityTheory.uniformSubsetSumMean` and `ProbabilityTheory.uniformSubsetSumVar`
     for uniformly random `a`-subsets of a finite population `s` (`#s = n`), alongside
     `ProbabilityTheory.empiricalVariance` (divisor `n`).
   - `ProbabilityTheory.uniformSubsetSumMean_eq` and
     `ProbabilityTheory.variance_uniformSubset_sum_eq` establishing the exact variance identity
     `a * (n - a) / (n - 1) * empiricalVariance s g` for `n ≥ 2` and `a ≤ n`.
2. **Poisson Chernoff overflow bound**:
   - `ProbabilityTheory.poissonOverflowBound` (`exp (-m * log (m / μ) + m - μ)` for `0 < μ`,
     `0` for `μ ≤ 0`) with `@[simp, grind =]` evaluation lemmas, nonnegativity, Bennett-rate
     equivalence, `ProbabilityTheory.poissonMeasure_real_ge_le_overflow` for `(r : ℝ) < m`, and
     exponential decay `ProbabilityTheory.poissonOverflowBound_le_exp_of_two_mul_le` for
     `2 * μ ≤ m`.
3. **Jump-martingale Bernstein maximal inequality**:
   - `MeasureTheory.Martingale.measureReal_exists_le_abs_sub_zero_gt_le_bernstein` for
     bounded-increment martingales `|M (k + 1) - M k| ≤ J` with adapted predictable quadratic
     variation envelopes `v k` summing to `≤ V` a.s.
4. **Nontrivial witness**:
   - `ProbabilityTheory.exists_nontrivial_martingaleBernstein_witness` instantiating the exact
     without-replacement variance, Poisson overflow, and martingale Bernstein bounds on concrete
     `[Nontrivial]` spaces (`Fin 3`, `ℕ`, and `rademacherMeasure` on `ℝ`).

## Main declarations

- `ProbabilityTheory.uniformSubsetSumMean`, `ProbabilityTheory.uniformSubsetSumVar`,
  `ProbabilityTheory.empiricalVariance`
- `ProbabilityTheory.uniformSubsetSumMean_eq`,
  `ProbabilityTheory.variance_uniformSubset_sum_eq`
- `ProbabilityTheory.poissonOverflowBound`, `ProbabilityTheory.poissonOverflowBound_nonneg`,
  `ProbabilityTheory.poissonOverflowBound_eq_exp_neg_bennettRate`,
  `ProbabilityTheory.poissonMeasure_real_ge_le_overflow`,
  `ProbabilityTheory.poissonOverflowBound_le_exp_of_two_mul_le`
- `MeasureTheory.Martingale.measureReal_exists_le_abs_sub_zero_gt_le_bernstein`
- `ProbabilityTheory.exists_nontrivial_martingaleBernstein_witness`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exact Finite-Population Without-Replacement Variance -/

section WithoutReplacementVariance

variable {α : Type*}

/-- Uniform average of the subset sum `∑ i ∈ A, g i` over all `a`-element subsets `A ⊆ s`. -/
def uniformSubsetSumMean (s : Finset α) (a : ℕ) (g : α → ℝ) : ℝ :=
  (∑ A ∈ s.powersetCard a, ∑ i ∈ A, g i) / (#(s.powersetCard a) : ℝ)

/-- Definitional unfolding of `uniformSubsetSumMean`. -/
theorem uniformSubsetSumMean_def (s : Finset α) (a : ℕ) (g : α → ℝ) :
    uniformSubsetSumMean s a g =
      (∑ A ∈ s.powersetCard a, ∑ i ∈ A, g i) / (#(s.powersetCard a) : ℝ) := by
  rfl

/-- Uniform variance of the subset sum `∑ i ∈ A, g i` over all `a`-element subsets `A ⊆ s`. -/
def uniformSubsetSumVar (s : Finset α) (a : ℕ) (g : α → ℝ) : ℝ :=
  (∑ A ∈ s.powersetCard a, (∑ i ∈ A, g i - uniformSubsetSumMean s a g) ^ 2) /
    (#(s.powersetCard a) : ℝ)

/-- Definitional unfolding of `uniformSubsetSumVar`. -/
theorem uniformSubsetSumVar_def (s : Finset α) (a : ℕ) (g : α → ℝ) :
    uniformSubsetSumVar s a g =
      (∑ A ∈ s.powersetCard a, (∑ i ∈ A, g i - uniformSubsetSumMean s a g) ^ 2) /
        (#(s.powersetCard a) : ℝ) := by
  rfl

/-- Population empirical variance `(#s)⁻¹ * ∑ i ∈ s, (g i - ḡ) ^ 2` with divisor `#s`. -/
def empiricalVariance (s : Finset α) (g : α → ℝ) : ℝ :=
  (∑ i ∈ s, (g i - (∑ j ∈ s, g j) / (#s : ℝ)) ^ 2) / (#s : ℝ)

/-- Definitional unfolding of `empiricalVariance`. -/
theorem empiricalVariance_def (s : Finset α) (g : α → ℝ) :
    empiricalVariance s g =
      (∑ i ∈ s, (g i - (∑ j ∈ s, g j) / (#s : ℝ)) ^ 2) / (#s : ℝ) := by
  rfl

private lemma mul_choose_eq_mul_choose_pred {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    a * n.choose a = n * (n - 1).choose (a - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases a with
    | zero => omega
    | succ k => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

private lemma card_powersetCard_filter_mem [DecidableEq α] {s : Finset α} {a : ℕ} {i : α}
    (hi : i ∈ s) (ha : 1 ≤ a) :
    #((s.powersetCard a).filter (fun A ↦ i ∈ A)) = (#s - 1).choose (a - 1) := by
  have hbij : #((s.powersetCard a).filter (fun A ↦ i ∈ A)) =
      #((s.erase i).powersetCard (a - 1)) :=
    Finset.card_bij (fun A _ ↦ A.erase i)
      (fun A hA ↦ by
        rcases Finset.mem_filter.mp hA with ⟨hAp, hiA⟩
        rcases Finset.mem_powersetCard.mp hAp with ⟨hAs, hAcard⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i hAs,
          by rw [Finset.card_erase_of_mem hiA, hAcard]⟩)
      (fun A₁ hA₁ A₂ hA₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2, heq])
      (fun B hB ↦ by
        rcases Finset.mem_powersetCard.mp hB with ⟨hBs, hBcard⟩
        have hiB : i ∉ B := fun h ↦ (Finset.mem_erase.mp (hBs h)).1 rfl
        exact ⟨insert i B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hi (hBs.trans (Finset.erase_subset i s)), by
            rw [Finset.card_insert_of_notMem hiB, hBcard]; omega⟩, Finset.mem_insert_self i B⟩,
          Finset.erase_insert hiB⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi]

private lemma card_powersetCard_filter_mem_pair [DecidableEq α] {s : Finset α} {a : ℕ}
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (ha : 2 ≤ a) :
    #((s.powersetCard a).filter (fun A ↦ i ∈ A ∧ j ∈ A)) = (#s - 2).choose (a - 2) := by
  have hbij : #((s.powersetCard a).filter (fun A ↦ i ∈ A ∧ j ∈ A)) =
      #(((s.erase i).powersetCard (a - 1)).filter (fun B ↦ j ∈ B)) :=
    Finset.card_bij (fun A _ ↦ A.erase i)
      (fun A hA ↦ by
        rcases Finset.mem_filter.mp hA with ⟨hAp, hiA, hjA⟩
        rcases Finset.mem_powersetCard.mp hAp with ⟨hAs, hAcard⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase i hAs, by rw [Finset.card_erase_of_mem hiA, hAcard]⟩,
          Finset.mem_erase.mpr ⟨hij.symm, hjA⟩⟩)
      (fun A₁ hA₁ A₂ hA₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2.1, heq])
      (fun B hB ↦ by
        rcases Finset.mem_filter.mp hB with ⟨hBp, hjB⟩
        rcases Finset.mem_powersetCard.mp hBp with ⟨hBs, hBcard⟩
        have hiB : i ∉ B := fun h ↦ (Finset.mem_erase.mp (hBs h)).1 rfl
        exact ⟨insert i B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hi (hBs.trans (Finset.erase_subset i s)),
            by rw [Finset.card_insert_of_notMem hiB, hBcard]; omega⟩,
          Finset.mem_insert_self i B, Finset.mem_insert_of_mem hjB⟩, Finset.erase_insert hiB⟩)
  rw [hbij, card_powersetCard_filter_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩) (by omega),
    Finset.card_erase_of_mem hi, Nat.sub_sub, Nat.sub_sub]

private lemma sum_powersetCard_sum {s : Finset α} {a : ℕ} (ha : 1 ≤ a) (h : α → ℝ) :
    ∑ A ∈ s.powersetCard a, ∑ i ∈ A, h i =
      (((#s - 1).choose (a - 1) : ℕ) : ℝ) * ∑ i ∈ s, h i := by
  classical
  calc ∑ A ∈ s.powersetCard a, ∑ i ∈ A, h i
      = ∑ A ∈ s.powersetCard a, ∑ i ∈ s, if i ∈ A then h i else 0 :=
        Finset.sum_congr rfl fun A hA ↦ by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hA).1]
    _ = ∑ i ∈ s, (#((s.powersetCard a).filter (fun A ↦ i ∈ A)) : ℝ) * h i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (((#s - 1).choose (a - 1) : ℕ) : ℝ) * ∑ i ∈ s, h i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [card_powersetCard_filter_mem hi ha]

/-- Exact mean of the uniform `a`-subset sum:
`uniformSubsetSumMean s a g = (a / #s) * ∑ i ∈ s, g i` for `1 ≤ #s` and `a ≤ #s`. -/
theorem uniformSubsetSumMean_eq {s : Finset α} {a : ℕ} (hs : 1 ≤ #s) (ha : a ≤ #s)
    (g : α → ℝ) :
    uniformSubsetSumMean s a g = (a : ℝ) / (#s : ℝ) * ∑ i ∈ s, g i := by
  classical
  rw [uniformSubsetSumMean_def, Finset.card_powersetCard]
  have hch : (0 : ℝ) < ((#s).choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  have hsp : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [Finset.powersetCard_zero]
  rw [sum_powersetCard_sum ha_pos g]
  have hbin :
      (a : ℝ) * ((#s).choose a : ℝ) = (#s : ℝ) * (((#s - 1).choose (a - 1) : ℕ) : ℝ) := by
    exact_mod_cast mul_choose_eq_mul_choose_pred ha_pos ha
  rw [div_eq_iff hch.ne']; field_simp [hsp.ne']; linear_combination (∑ i ∈ s, g i) * hbin.symm

/-- **Exact without-replacement subset-sum variance identity**: for a finite population `s` of
size `n ≥ 2` and sample size `a ≤ n`, the variance of `∑ i ∈ A, g i` over a uniformly random
`a`-subset `A ⊆ s` equals `(a * (n - a) / (n - 1)) * empiricalVariance s g`. -/
theorem variance_uniformSubset_sum_eq {s : Finset α} {a : ℕ} (hs : 2 ≤ #s) (ha : a ≤ #s)
    (g : α → ℝ) :
    uniformSubsetSumVar s a g =
      ((a : ℝ) * ((#s : ℝ) - (a : ℝ)) / ((#s : ℝ) - 1)) * empiricalVariance s g := by
  classical
  set n : ℕ := #s
  set μ : ℝ := (∑ j ∈ s, g j) / (n : ℝ)
  set f : α → ℝ := fun i ↦ g i - μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs
    linarith
  have hf_sum : ∑ i ∈ s, f i = 0 := by
    dsimp only [f, μ]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hmean : uniformSubsetSumMean s a g = (a : ℝ) * μ := by
    rw [uniformSubsetSumMean_eq (by omega) ha g]; dsimp only [μ]; ring
  rw [uniformSubsetSumVar_def, empiricalVariance_def, Finset.card_powersetCard, hmean]
  have hvar_f : ∑ A ∈ s.powersetCard a, (∑ i ∈ A, g i - (a : ℝ) * μ) ^ 2 =
      ∑ A ∈ s.powersetCard a, (∑ i ∈ A, f i) ^ 2 := Finset.sum_congr rfl fun A hA ↦ by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      (Finset.mem_powersetCard.mp hA).2]
  rw [hvar_f]
  have hch : (0 : ℝ) < ((n.choose a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [Finset.powersetCard_zero]
  have hsq (t : Finset α) : (∑ i ∈ t, f i) ^ 2 =
      (∑ i ∈ t, f i ^ 2) + ∑ i ∈ t, ∑ j ∈ t.erase i, f i * f j := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.add_sum_erase _ _ hi, sq]
  have hsum_sq : ∑ A ∈ s.powersetCard a, (∑ i ∈ A, f i) ^ 2 =
      (((n - 1).choose (a - 1) : ℕ) : ℝ) * (∑ i ∈ s, f i ^ 2) +
        ∑ A ∈ s.powersetCard a, ∑ i ∈ A, ∑ j ∈ A.erase i, f i * f j := by
    rw [Finset.sum_congr rfl fun A _ ↦ hsq A, Finset.sum_add_distrib, sum_powersetCard_sum ha_pos]
  have hoff_sum : ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j = -(∑ i ∈ s, f i ^ 2) := by
    have := hsq s; rw [hf_sum, zero_pow two_ne_zero] at this; linarith
  have hoff : ∑ A ∈ s.powersetCard a, ∑ i ∈ A, ∑ j ∈ A.erase i, f i * f j =
      (if 2 ≤ a then (((n - 2).choose (a - 2) : ℕ) : ℝ) else 0) *
        (-(∑ i ∈ s, f i ^ 2)) := by
    by_cases ha2 : 2 ≤ a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha2), ← hoff_sum, Finset.mul_sum]
      calc ∑ A ∈ s.powersetCard a, ∑ i ∈ A, ∑ j ∈ A.erase i, f i * f j
          = ∑ A ∈ s.powersetCard a, ∑ i ∈ s, ∑ j ∈ s.erase i,
              if i ∈ A ∧ j ∈ A then f i * f j else 0 := Finset.sum_congr rfl fun A hA ↦ by
            have hAs := (Finset.mem_powersetCard.mp hA).1
            trans ∑ i ∈ s, if i ∈ A then ∑ j ∈ A.erase i, f i * f j else 0
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAs]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hiA : i ∈ A
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hiA)]
                have heq : s.erase i ∩ A = A.erase i := by
                  ext j; simp only [Finset.mem_inter, Finset.mem_erase]
                  exact ⟨fun ⟨⟨hne, _⟩, hjA⟩ ↦ ⟨hne, hjA⟩,
                    fun ⟨hne, hjA⟩ ↦ ⟨⟨hne, hAs hjA⟩, hjA⟩⟩
                trans ∑ j ∈ s.erase i, if j ∈ A then f i * f j else 0
                · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, heq]
                · exact Finset.sum_congr rfl fun j _ ↦ by simp [hiA]
              · simp [hiA]
        _ = ∑ i ∈ s, ∑ j ∈ s.erase i,
              (#((s.powersetCard a).filter (fun A ↦ i ∈ A ∧ j ∈ A)) : ℝ) *
                (f i * f j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ s, (((n - 2).choose (a - 2) : ℕ) : ℝ) * ∑ j ∈ s.erase i, f i * f j :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
                rw [card_powersetCard_filter_mem_pair hi (Finset.mem_of_mem_erase hj)
                  (Finset.mem_erase.mp hj).1.symm ha2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha2), zero_mul]
      have ha1 : a = 1 := by omega
      subst ha1
      refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun i hi ↦ ?_
      have her : A.erase i = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hA).2]
      rw [her, Finset.sum_empty]
  have hbin1 :
      (a : ℝ) * ((n.choose a : ℕ) : ℝ) =
        (n : ℝ) * (((n - 1).choose (a - 1) : ℕ) : ℝ) := by
    exact_mod_cast mul_choose_eq_mul_choose_pred ha_pos ha
  have hbin2 : (a : ℝ) * ((a : ℝ) - 1) * ((n.choose a : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) *
        (if 2 ≤ a then (((n - 2).choose (a - 2) : ℕ) : ℝ) else 0) := by
    by_cases ha2 : 2 ≤ a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha2)]
      have hcast : ((a - 1 : ℕ) : ℝ) * (((n - 1).choose (a - 1) : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) * (((n - 2).choose (a - 2) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Nat.sub_sub] using
          mul_choose_eq_mul_choose_pred (n := n - 1) (a := a - 1) (by omega) (by omega))
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast
      linear_combination ((a : ℝ) - 1) * hbin1 + (n : ℝ) * hcast
    · have ha1 : a = 1 := by omega
      subst ha1; simp
  rw [hsum_sq, hoff]
  have hc1 :
      (((n - 1).choose (a - 1) : ℕ) : ℝ) / ((n.choose a : ℕ) : ℝ) =
        (a : ℝ) / (n : ℝ) := by
    field_simp [hch.ne', hn_pos.ne']; linarith
  have hc2 : (if 2 ≤ a then (((n - 2).choose (a - 2) : ℕ) : ℝ) else 0) /
      ((n.choose a : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    field_simp [hch.ne', hn_pos.ne', hn1_pos.ne']; linarith
  calc _ = ((((n - 1).choose (a - 1) : ℕ) : ℝ) / ((n.choose a : ℕ) : ℝ) -
          (if 2 ≤ a then (((n - 2).choose (a - 2) : ℕ) : ℝ) else 0) /
            ((n.choose a : ℕ) : ℝ)) * (∑ i ∈ s, f i ^ 2) := by ring
    _ = ((a : ℝ) / (n : ℝ) - (a : ℝ) * ((a : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
          (∑ i ∈ s, f i ^ 2) := by rw [hc1, hc2]
    _ = (a : ℝ) * ((n : ℝ) - (a : ℝ)) / ((n : ℝ) - 1) *
          ((∑ i ∈ s, f i ^ 2) / (n : ℝ)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']; ring

end WithoutReplacementVariance

/-! ### 2. Poisson Chernoff Overflow Bound -/

section PoissonOverflow

/-- Poisson Chernoff overflow bound `O(m, μ) = exp (-m * log (m / μ) + m - μ)` for `0 < μ`, and
`0` for `μ ≤ 0`. -/
def poissonOverflowBound (m mu : ℝ) : ℝ :=
  if 0 < mu then Real.exp (-m * Real.log (m / mu) + m - mu) else 0

/-- Definitional unfolding of `poissonOverflowBound`. -/
theorem poissonOverflowBound_def (m mu : ℝ) :
    poissonOverflowBound m mu =
      if 0 < mu then Real.exp (-m * Real.log (m / mu) + m - mu) else 0 := by
  rfl

/-- Evaluation of `poissonOverflowBound` when `0 < mu`. -/
@[simp, grind =]
theorem poissonOverflowBound_of_pos {m mu : ℝ} (hmu : 0 < mu) :
    poissonOverflowBound m mu = Real.exp (-m * Real.log (m / mu) + m - mu) := by
  simp [poissonOverflowBound_def, hmu]

/-- Evaluation of `poissonOverflowBound` when `mu ≤ 0`. -/
@[simp, grind =]
theorem poissonOverflowBound_of_nonpos {m mu : ℝ} (hmu : mu ≤ 0) :
    poissonOverflowBound m mu = 0 := by
  simp [poissonOverflowBound_def, not_lt.mpr hmu]

/-- `poissonOverflowBound` is always nonnegative. -/
theorem poissonOverflowBound_nonneg (m mu : ℝ) : 0 ≤ poissonOverflowBound m mu := by
  by_cases hmu : 0 < mu
  · rw [poissonOverflowBound_of_pos hmu]; exact (Real.exp_pos _).le
  · rw [poissonOverflowBound_of_nonpos (not_lt.mp hmu)]

/-- Equivalence between `poissonOverflowBound` and the Bennett–Poisson exponential rate for
`0 < mu`. -/
theorem poissonOverflowBound_eq_exp_neg_bennettRate {m mu : ℝ} (hmu : 0 < mu) :
    poissonOverflowBound m mu = Real.exp (-mu * bennettRate ((m - mu) / mu)) := by
  rw [poissonOverflowBound_of_pos hmu, bennettRate_def]
  congr 1
  have h1 : 1 + (m - mu) / mu = m / mu := by field_simp [hmu.ne']; ring
  rw [h1]
  field_simp [hmu.ne']
  ring

/-- **Poisson Chernoff overflow bound**: for any rate `r : ℝ≥0` and threshold `m` with
`(r : ℝ) < m`,
`(poissonMeasure r).real {k : ℕ | m ≤ (k : ℝ)} ≤ poissonOverflowBound m (r : ℝ)`. -/
theorem poissonMeasure_real_ge_le_overflow {r : ℝ≥0} {m : ℝ} (hm : (r : ℝ) < m) :
    (poissonMeasure r).real {k : ℕ | m ≤ (k : ℝ)} ≤ poissonOverflowBound m (r : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [NNReal.coe_zero, poissonOverflowBound_of_nonpos le_rfl]
    have hm_pos : 0 < m := by simpa using hm
    have hset : ({k : ℕ | m ≤ (k : ℝ)} : Set ℕ) ⊆ ({0}ᶜ : Set ℕ) := by
      intro k hk
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff] at hk ⊢
      rintro rfl
      simp only [Nat.cast_zero] at hk
      linarith
    have hzero : (poissonMeasure 0).real ({0}ᶜ : Set ℕ) = 0 := by
      have h0 : (poissonMeasure 0).real ({0} : Set ℕ) = 1 := by
        simpa using poissonMeasure_real_sub_le_neg_self 0
      rw [measureReal_compl (measurableSet_singleton 0), probReal_univ, h0, sub_self]
    exact (measureReal_mono hset).trans_eq hzero
  · have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr
    have hr_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
    rw [poissonOverflowBound_eq_exp_neg_bennettRate hr_real]
    have hset :
        {k : ℕ | m ≤ (k : ℝ)} = {k : ℕ | m - (r : ℝ) ≤ (k : ℝ) - (r : ℝ)} := by
      ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hset]
    exact poissonMeasure_real_sub_ge_le hr_pos (sub_nonneg.mpr hm.le)

/-- Exponential decay of `poissonOverflowBound` when `2 * mu ≤ m` (`mu ≥ 0`):
`poissonOverflowBound m mu ≤ exp (-(log 2 - 1 / 2) * m)`. -/
theorem poissonOverflowBound_le_exp_of_two_mul_le {m mu : ℝ} (hmu : 0 ≤ mu)
    (hm : 2 * mu ≤ m) :
    poissonOverflowBound m mu ≤ Real.exp (-(Real.log 2 - 1 / 2) * m) := by
  rcases eq_or_lt_of_le hmu with rfl | hmu_pos
  · rw [poissonOverflowBound_of_nonpos le_rfl]; exact (Real.exp_pos _).le
  · rw [poissonOverflowBound_of_pos hmu_pos]
    refine Real.exp_le_exp.mpr ?_
    have hm_pos : 0 < m := by linarith
    have h1 : m * Real.log (2 * mu / m) ≤ m * (2 * mu / m - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hm_pos.le
    have h2 : Real.log (2 * mu / m) = Real.log 2 - Real.log (m / mu) := by
      rw [show 2 * mu / m = 2 / (m / mu) by field_simp [hmu_pos.ne', hm_pos.ne'],
        Real.log_div two_ne_zero (div_pos hm_pos hmu_pos).ne']
    have h3 : m * (2 * mu / m - 1) = 2 * mu - m := by field_simp [hm_pos.ne']
    rw [h2, h3] at h1
    linarith

end PoissonOverflow

/-! ### 3. Jump-Martingale Bernstein Maximal Inequality -/

section JumpMartingaleBernstein

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma one_sided_bernstein_supermartingale [IsProbabilityMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {v : ℕ → Ω → ℝ} {R : ℕ} {J V θ e : ℝ}
    (hJ0 : 0 ≤ J) (hθ0 : 0 ≤ θ) (hθJ : θ * J < 3)
    (hJ : ∀ k < R, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ J)
    (hL2 : ∀ k < R, Integrable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ)
    (hv_sm : ∀ k < R, StronglyMeasurable[ℱ k] (v k))
    (hv_nn : ∀ k < R, ∀ ω, 0 ≤ v k ω)
    (hv_le : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ v k ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, e ≤ M k ω - M 0 ω} ≤
      Real.exp (-θ * e + θ ^ 2 / (2 * (1 - θ * J / 3)) * V) := by
  set ψ : ℝ := θ ^ 2 / (2 * (1 - θ * J / 3))
  have h1θJ : 0 < 1 - θ * J / 3 := by linarith
  have hψ_nn : 0 ≤ ψ := by positivity
  let A : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range (min k R), v j ω
  have hA_sm (k : ℕ) : StronglyMeasurable[ℱ k] (A k) :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hv_sm j (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right k R))).mono
        (ℱ.mono (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_left k R))))
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Real.exp (θ * (M (min k R) ω - M 0 ω) - ψ * A k ω)
  have hZ_nn (k : ℕ) (ω : Ω) : 0 ≤ Z k ω := (Real.exp_pos _).le
  have hZ_sm (k : ℕ) : StronglyMeasurable[ℱ k] (Z k) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((((hM.stronglyAdapted (min k R)).mono (ℱ.mono (min_le_left k R))).sub
        ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le k)))).const_mul θ).sub
        ((hA_sm k).const_mul ψ))
  have hZ_int (k : ℕ) : Integrable (Z k) μ := by
    have hdiff : ∀ m ≤ R, ∀ᵐ ω ∂μ, M m ω - M 0 ω ≤ (m : ℝ) * J := fun m hm ↦ by
      induction m with
      | zero => exact .of_forall fun ω ↦ by simp
      | succ j ih =>
        filter_upwards [ih (by omega), hJ j (by omega)] with ω h1 h2; push_cast; linarith
    refine Integrable.of_bound ((hZ_sm k).mono (ℱ.le k)).aestronglyMeasurable
      (Real.exp (θ * ((min k R : ℕ) * J))) ?_
    filter_upwards [hdiff (min k R) (min_le_right k R)] with ω hω
    have hA_nn : 0 ≤ A k ω := Finset.sum_nonneg fun j hj ↦
      hv_nn j (lt_of_lt_of_le (Finset.mem_range.mp hj) (min_le_right k R)) ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn k ω)]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hω hθ0])
  have hZ_super : Supermartingale Z ℱ μ := by
    refine supermartingale_nat hZ_sm hZ_int fun k ↦ ?_
    by_cases hkR : k < R
    · have hmin1 : min (k + 1) R = k + 1 := min_eq_left hkR
      have hmin0 : min k R = k := min_eq_left hkR.le
      let Δ : Ω → ℝ := fun ω ↦ M (k + 1) ω - M k ω
      let W : Ω → ℝ := fun ω ↦ Z k ω * Real.exp (-ψ * v k ω)
      have hW_sm : StronglyMeasurable[ℱ k] W :=
        (hZ_sm k).mul (Real.continuous_exp.comp_stronglyMeasurable ((hv_sm k hkR).const_mul (-ψ)))
      have hZ_fac : Z (k + 1) = W * fun ω ↦ Real.exp (θ * Δ ω) := by
        ext ω; simp only [Z, W, A, Δ, hmin1, hmin0, Pi.mul_apply, Finset.sum_range_succ,
          ← Real.exp_add]; congr 1; ring
      have hE_int : Integrable (fun ω ↦ Real.exp (θ * Δ ω)) μ := by
        have hΔ_sm : StronglyMeasurable Δ := ((hM.stronglyAdapted (k + 1)).mono
          (ℱ.le (k + 1))).sub ((hM.stronglyAdapted k).mono (ℱ.le k))
        refine Integrable.of_bound
          (Real.continuous_exp.comp_stronglyMeasurable (hΔ_sm.const_mul θ)).aestronglyMeasurable
          (Real.exp (θ * J)) ?_
        filter_upwards [hJ k hkR] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ0)
      have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
      have hpt : ∀ᵐ ω ∂μ, Real.exp (θ * Δ ω) ≤ 1 + θ * Δ ω + ψ * Δ ω ^ 2 := by
        filter_upwards [hJ k hkR] with ω hω
        have hq := Real.exp_le_one_add_add_sq_div_of_le
          (mul_le_mul_of_nonneg_left hω hθ0) (mul_nonneg hθ0 hJ0) hθJ
        have hψΔ : (θ * Δ ω) ^ 2 / (2 * (1 - θ * J / 3)) = ψ * Δ ω ^ 2 := by
          dsimp only [ψ]; ring
        linarith
      have hcond_le := condExp_mono (m := ℱ k) hE_int
        (((integrable_const 1).add (hΔ_int.const_mul θ)).add ((hL2 k hkR).const_mul ψ)) hpt
      have hcond_Δ : μ[Δ | ℱ k] =ᵐ[μ] 0 := by
        have hMk_eq :=
          condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k) (hM.integrable k)
        filter_upwards [condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k),
          hM.condExp_ae_eq (Nat.le_succ k)] with ω hsub h1
        change μ[M (k + 1) - M k | ℱ k] ω = 0
        rw [hsub, Pi.sub_apply, h1, hMk_eq, sub_self]
      have hcond_rhs : μ[fun ω ↦ 1 + θ * Δ ω + ψ * Δ ω ^ 2 | ℱ k] ≤ᵐ[μ]
          fun ω ↦ 1 + ψ * v k ω := by
        filter_upwards [condExp_add ((integrable_const 1).add (hΔ_int.const_mul θ))
            ((hL2 k hkR).const_mul ψ) (ℱ k),
          condExp_add (integrable_const 1) (hΔ_int.const_mul θ) (ℱ k),
          condExp_smul θ Δ (ℱ k), condExp_smul ψ (fun ω ↦ Δ ω ^ 2) (ℱ k),
          hcond_Δ, hv_le k hkR] with ω hadd1 hadd2 hm1 hm2 h0 hvω
        change μ[((fun _ ↦ (1 : ℝ)) + (fun ω' ↦ θ * Δ ω')) +
            (fun ω' ↦ ψ * Δ ω' ^ 2) | ℱ k] ω ≤ 1 + ψ * v k ω
        rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, condExp_const (ℱ.le k) (1 : ℝ)]
        have hm1' : μ[fun ω' ↦ θ * Δ ω' | ℱ k] ω = θ * μ[Δ | ℱ k] ω := hm1
        have h0' : μ[Δ | ℱ k] ω = 0 := h0
        have hm2' :
            μ[fun ω' ↦ ψ * Δ ω' ^ 2 | ℱ k] ω =
              ψ * μ[fun ω' ↦ Δ ω' ^ 2 | ℱ k] ω := hm2
        rw [hm1', h0', mul_zero, add_zero, hm2']
        linarith [mul_le_mul_of_nonneg_left hvω hψ_nn]
      have hpull := condExp_mul_of_stronglyMeasurable_left hW_sm
        (by rw [← hZ_fac]; exact hZ_int (k + 1)) hE_int
      filter_upwards [hpull, hcond_le, hcond_rhs] with ω hp hle hrhs
      rw [hZ_fac, hp, Pi.mul_apply]
      have hce : μ[fun ω' ↦ Real.exp (θ * Δ ω') | ℱ k] ω ≤ Real.exp (ψ * v k ω) :=
        (hle.trans hrhs).trans (by linarith [Real.add_one_le_exp (ψ * v k ω)])
      calc W ω * μ[fun ω' ↦ Real.exp (θ * Δ ω') | ℱ k] ω
          ≤ W ω * Real.exp (ψ * v k ω) :=
            mul_le_mul_of_nonneg_left hce (mul_nonneg (hZ_nn k ω) (Real.exp_pos _).le)
        _ = Z k ω := by
            simp only [W, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
              mul_one]
    · have heq : Z (k + 1) = Z k := by
        ext ω
        simp [Z, A, min_eq_right (show R ≤ k + 1 by omega), min_eq_right (show R ≤ k by omega)]
      rw [heq]
      exact (condExp_of_stronglyMeasurable (ℱ.le k) (hZ_sm k) (hZ_int k)).eventuallyEq.le
  let l : ℝ := Real.exp (θ * e - ψ * V)
  let E : Set Ω := {ω | ∃ k ≤ R, l ≤ Z k ω}
  have hE_meas : MeasurableSet E := by
    have : E = ⋃ k ∈ Finset.range (R + 1), {ω | l ≤ Z k ω} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        exists_prop]
    rw [this]; exact Finset.measurableSet_biUnion _ fun k _ ↦
      measurableSet_le measurable_const ((hZ_sm k).mono (ℱ.le k)).measurable
  let τ : Ω → WithTop ℕ := fun ω ↦ (Function.hittingBtwn (Z · ω) (Set.Ici l) 0 R : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hZ_super.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hbdd : ∀ ω, τ ω ≤ R := fun ω ↦
    WithTop.coe_le_coe.mpr (Function.hittingBtwn_le (Z · ω) (Set.Ici l) 0 R)
  have hneg_τ : stoppedValue (-Z) τ = -stoppedValue Z τ := by ext ω; simp [stoppedValue]
  have host : ∫ ω, stoppedValue Z τ ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
    have h := hZ_super.neg.expected_stoppedValue_mono
      (isStoppingTime_const ℱ (0 : ℕ)) hτ (fun _ ↦ bot_le) hbdd
    simp only [stoppedValue_const, hneg_τ, Pi.neg_apply] at h
    rwa [integral_neg, integral_neg, neg_le_neg_iff] at h
  have hint_τ : Integrable (stoppedValue Z τ) μ := by
    have h := hZ_super.neg.integrable_stoppedValue hτ hbdd
    rw [hneg_τ] at h; exact integrable_neg_iff.mp h
  have hville : μ.real E ≤ 1 / l := by
    have hle := integral_mono ((integrable_const l).indicator hE_meas) hint_τ fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]; rcases hω with ⟨k, hkR, hlk⟩
        exact stoppedValue_hittingBtwn_mem (u := Z) (s := Set.Ici l) (n := 0) (m := R)
          ⟨k, ⟨Nat.zero_le k, hkR⟩, hlk⟩
      · rw [Set.indicator_of_notMem hω]; exact hZ_nn _ ω
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
    have hZ0 : ∫ ω, Z 0 ω ∂μ = 1 := by
      have : Z 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [Z, A]
      rw [this, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]; exact (hle.trans host).trans_eq hZ0
  have hsub : {ω | ∃ k ≤ R, e ≤ M k ω - M 0 ω} ⊆
      E ∪ {ω | ¬ ∑ j ∈ Finset.range R, v j ω ≤ V} := by
    rintro ω ⟨k, hkR, hMk⟩
    by_cases hVω : ∑ j ∈ Finset.range R, v j ω ≤ V
    · left; refine ⟨k, hkR, Real.exp_le_exp.mpr ?_⟩
      have hAk : A k ω ≤ V := (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (min_le_right k R))
        fun j hj _ ↦ hv_nn j (Finset.mem_range.mp hj) ω).trans hVω
      have h1 : θ * e ≤ θ * (M (min k R) ω - M 0 ω) := by
        rw [min_eq_left hkR]; exact mul_le_mul_of_nonneg_left hMk hθ0
      nlinarith [mul_le_mul_of_nonneg_left hAk hψ_nn]
    · exact Or.inr hVω
  have hnull : μ.real {ω | ¬ ∑ j ∈ Finset.range R, v j ω ≤ V} = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp hsumV
  calc μ.real {ω | ∃ k ≤ R, e ≤ M k ω - M 0 ω}
      ≤ μ.real E + μ.real {ω | ¬ ∑ j ∈ Finset.range R, v j ω ≤ V} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 1 / l := by rw [hnull, add_zero]; exact hville
    _ = Real.exp (-θ * e + ψ * V) := by
        dsimp only [l]; rw [one_div, ← Real.exp_neg]; congr 1; ring

/-- **Discrete-time martingale Bernstein maximal inequality**: for a martingale `M` on a
probability space with increments bounded by `|M (k + 1) - M k| ≤ J` a.s. (`0 ≤ J`) and adapted
nonnegative variance envelopes `v k` satisfying
`μ[(M (k + 1) - M k) ^ 2 | ℱ k] ≤ᵐ[μ] v k` and `∑ k < R, v k ≤ᵐ[μ] V` (`0 < V`),
for every `e ≥ 0`:
`μ.real {ω | ∃ k ≤ R, e < |M k ω - M 0 ω|} ≤ 2 * exp (-e ^ 2 / (2 * (V + J * e / 3)))`. -/
theorem _root_.MeasureTheory.Martingale.measureReal_exists_le_abs_sub_zero_gt_le_bernstein
    [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {v : ℕ → Ω → ℝ} {J V e : ℝ} {R : ℕ} (hJ0 : 0 ≤ J) (hV : 0 < V) (he : 0 ≤ e)
    (hJ : ∀ k < R, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ J)
    (hv_sm : ∀ k < R, StronglyMeasurable[ℱ k] (v k))
    (hv_nn : ∀ k < R, ∀ ω, 0 ≤ v k ω)
    (hv_le : ∀ k < R, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ v k ω)
    (hsumV : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range R, v k ω ≤ V) :
    μ.real {ω | ∃ k ≤ R, e < |M k ω - M 0 ω|} ≤
      2 * Real.exp (-e ^ 2 / (2 * (V + J * e / 3))) := by
  rcases eq_or_lt_of_le he with rfl | he_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  set D : ℝ := V + J * e / 3; have hD : 0 < D := by positivity
  set θ : ℝ := e / D; have hθ0 : 0 ≤ θ := by positivity
  have hθJ : θ * J < 3 := by
    rw [show θ * J = e * J / D from div_mul_eq_mul_div e D J, div_lt_iff₀ hD]
    dsimp only [D]; linarith
  have hexp_eq : -θ * e + θ ^ 2 / (2 * (1 - θ * J / 3)) * V = -e ^ 2 / (2 * D) := by
    have h1 : 1 - θ * J / 3 = V / D := by dsimp only [θ, D]; field_simp; ring
    rw [h1]; dsimp only [θ]; field_simp; ring
  have hL2 : ∀ k < R, Integrable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ := fun k hk ↦ by
    refine Integrable.of_bound ((((hM.stronglyAdapted (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.stronglyAdapted k).mono (ℱ.le k))).pow 2).aestronglyMeasurable (J ^ 2) ?_
    filter_upwards [hJ k hk] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hpos := one_sided_bernstein_supermartingale hM hJ0 hθ0 hθJ
    (fun k hk ↦ (hJ k hk).mono fun ω hω ↦ (le_abs_self _).trans hω)
    hL2 hv_sm hv_nn hv_le hsumV (e := e)
  have hneg := one_sided_bernstein_supermartingale hM.neg hJ0 hθ0 hθJ
    (fun k hk ↦ (hJ k hk).mono fun ω hω ↦ by
      have := (neg_le_abs _).trans hω; simp only [Pi.neg_apply]; linarith)
    (fun k hk ↦ (hL2 k hk).congr (.of_forall fun ω ↦ by simp only [Pi.neg_apply]; ring))
    hv_sm hv_nn (fun k hk ↦ by
      have hsq : (fun ω' ↦ ((-M) (k + 1) ω' - (-M) k ω') ^ 2) =
          fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 := by ext ω'; simp only [Pi.neg_apply]; ring
      rw [hsq]; exact hv_le k hk) hsumV (e := e)
  rw [hexp_eq] at hpos hneg
  have hsub : {ω | ∃ k ≤ R, e < |M k ω - M 0 ω|} ⊆
      {ω | ∃ k ≤ R, e ≤ M k ω - M 0 ω} ∪
        {ω | ∃ k ≤ R, e ≤ (-M) k ω - (-M) 0 ω} := by
    rintro ω ⟨k, hkR, hgt⟩; rcases le_abs.mp hgt.le with h1 | h2
    · exact Or.inl ⟨k, hkR, h1⟩
    · exact Or.inr ⟨k, hkR, by simp only [Pi.neg_apply]; linarith⟩
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

end JumpMartingaleBernstein

/-! ### 4. Nontrivial Witness -/

section Witness

/-- Active `[Nontrivial]` witness for finite-population without-replacement variance on `Fin 3`,
Poisson Chernoff overflow on `ℕ`, and martingale Bernstein on the 1-step Rademacher martingale
`M 0 = 0`, `M (k + 1) = ω` over `rademacherMeasure`. -/
theorem exists_nontrivial_martingaleBernstein_witness :
    (uniformSubsetSumVar (Finset.univ : Finset (Fin 3)) 2 (fun i : Fin 3 ↦ (i : ℝ)) =
      (2 * (3 - 2) / (3 - 1)) *
        empiricalVariance (Finset.univ : Finset (Fin 3)) (fun i : Fin 3 ↦ (i : ℝ))) ∧
    ((poissonMeasure 1).real {k : ℕ | (2 : ℝ) ≤ (k : ℝ)} ≤
      poissonOverflowBound 2 1 ∧
      poissonOverflowBound 2 1 ≤ Real.exp (-(Real.log 2 - 1 / 2) * 2)) ∧
    ((TauCeti.Probability.rademacherMeasure).real
        {ω : ℝ | ∃ k ≤ 1, (1 / 2 : ℝ) < |(if k = 0 then (0 : ℝ) else ω) - 0|} ≤
      2 * Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * (1 + 1 * (1 / 2) / 3)))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hs : 2 ≤ #(Finset.univ : Finset (Fin 3)) := by decide
    have ha : 2 ≤ #(Finset.univ : Finset (Fin 3)) := by decide
    simpa using variance_uniformSubset_sum_eq hs ha (fun i : Fin 3 ↦ (i : ℝ))
  · exact poissonMeasure_real_ge_le_overflow (r := 1) (m := 2) (by norm_num)
  · exact poissonOverflowBound_le_exp_of_two_mul_le (m := 2) (mu := 1) (by norm_num) (by norm_num)
  · let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
    have hμ_ne : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
      ⟨fun n ↦ if n = 0 then ⊥ else inferInstance,
        fun i j hij ↦ by
          by_cases hi : i = 0
          · subst hi; simp
          · have hj : j ≠ 0 := by omega
            simp [hi, hj],
        fun n ↦ by by_cases hn : n = 0 <;> simp [hn]⟩
    let M : ℕ → ℝ → ℝ := fun n ω ↦ if n = 0 then 0 else ω
    have hM_sm : StronglyAdapted ℱ M := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; exact stronglyMeasurable_const
      · have hFn : ℱ n = (inferInstance : MeasurableSpace ℝ) := by simp [ℱ, hn]
        have hMn : M n = fun ω : ℝ ↦ ω := by ext ω; simp [M, hn]
        rw [hFn, hMn]
        exact stronglyMeasurable_id
    have hM_int : ∀ n, Integrable (M n) μ := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [M]
      · simp only [M, hn, ↓reduceIte]
        exact TauCeti.Probability.integrable_rademacherMeasure (fun ω : ℝ ↦ ω)
    have hM : Martingale M ℱ μ := by
      refine martingale_nat hM_sm hM_int fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn
        have hbot : ℱ 0 = ⊥ := rfl
        have hM1 : M 1 = fun ω : ℝ ↦ ω := by ext ω; simp [M]
        have hM0 : M 0 = fun _ : ℝ ↦ (0 : ℝ) := by ext ω; simp [M]
        rw [hbot, hM1, hM0, condExp_bot' (hμ := ⟨hμ_ne⟩)]
        filter_upwards with ω
        simp [μ, TauCeti.Probability.integral_rademacherMeasure]
      · have hFn : ℱ n = (inferInstance : MeasurableSpace ℝ) := by simp [ℱ, hn]
        have hEq : M (n + 1) = M n := by ext ω; simp [M, hn]
        rw [hEq, hFn]
        have hMn_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ)] (M n) := by
          have := hM_sm n; rwa [hFn] at this
        exact (condExp_of_stronglyMeasurable le_rfl hMn_sm (hM_int n)).eventuallyEq.symm
    have hrad_ae : ∀ᵐ ω ∂μ, ω = 1 ∨ ω = -1 := by
      rw [ae_iff, show {ω : ℝ | ¬ (ω = 1 ∨ ω = -1)} = ({1, -1}ᶜ : Set ℝ) by ext ω; simp,
        show μ = TauCeti.Probability.rademacherMeasure from rfl,
        TauCeti.Probability.rademacherMeasure_eq]
      simp
    have h := hM.measureReal_exists_le_abs_sub_zero_gt_le_bernstein
      (v := fun _ _ ↦ (1 : ℝ)) (J := 1) (V := 1) (e := 1 / 2) (R := 1)
      zero_le_one one_pos (by norm_num)
      (fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0
        filter_upwards [hrad_ae] with ω hω
        rcases hω with rfl | rfl <;> simp [M])
      (fun k hk ↦ stronglyMeasurable_const)
      (fun k hk ω ↦ zero_le_one)
      (fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0
        have hbot : ℱ 0 = ⊥ := rfl
        have hsq : (fun ω : ℝ ↦ (M 1 ω - M 0 ω) ^ 2) = fun ω ↦ ω ^ 2 := by ext ω; simp [M]
        rw [hbot, hsq, condExp_bot' (hμ := ⟨hμ_ne⟩)]
        filter_upwards with ω
        simp only [μ, probReal_univ, inv_one,
          TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]
        norm_num)
      (.of_forall fun ω ↦ by simp)
    simpa [μ, M] using h

end Witness

end ProbabilityTheory
