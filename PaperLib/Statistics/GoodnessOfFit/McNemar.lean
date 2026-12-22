/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Clustering.KMeans
public import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Exact McNemar Paired Binomial Test and Paired Binary Discordant Counts

This module develops paired binary discordant counts over an arbitrary finite sample index set `ι`
and bridges their signed difference to `ProbabilityTheory.classificationAccuracy`, together with
the exact two-sided McNemar paired binomial test on discordant cell counts `(b, c)`.

## Main definitions

- `Statistics.discordantLeftCount`, `Statistics.discordantRightCount`,
  `Statistics.discordantTotalCount`: left-, right-, and total discordant counts for paired binary
  predictors `pred₁ pred₂ : ι → Bool`.
- `Statistics.exactMcNemarOneSidedProb`: exact one-sided symmetric binomial lower-tail probability
  $\mathbb{P}(X \le \min(b, c))$ for $X \sim \mathrm{Bin}(b + c, 1 / 2)$.
- `Statistics.exactMcNemarPValue`: exact two-sided McNemar $p$-value
  $\min(1, 2\,\mathbb{P}(X \le \min(b, c)))$.

## Main results

- `Statistics.discordantRightCount_eq_discordantLeftCount_swap`,
  `Statistics.discordantTotalCount_comm`, `Statistics.discordantTotalCount_eq_card_ne`,
  `Statistics.discordantTotalCount_le_card`, `Statistics.discordantTotalCount_eq_zero_iff`,
  `Statistics.discordantTotalCount_comp_equiv`: swap symmetry, disagreement cardinality, sample
  size bound, vanishing criterion, and bijection invariance for paired discordant counts.
- `Statistics.card_filter_true_sub_eq_discordant_sub`,
  `Statistics.classificationAccuracy_sub_mul_card_eq_discordant_sub`,
  `Statistics.classificationAccuracy_sub_eq_discordant_sub_div`: net positive count difference and
  empirical `ProbabilityTheory.classificationAccuracy` difference bridge.
- `Statistics.exactMcNemarOneSidedProb_eq_sum`, `Statistics.exactMcNemarPValue_eq_min_sum`,
  `Statistics.exactMcNemarOneSidedProb_eq_regularizedIncompleteBeta`,
  `Statistics.exactMcNemarPValue_eq_min_regularizedIncompleteBeta`,
  `Statistics.exactMcNemarPValue_eq_two_mul_of_ne`,
  `Statistics.exactMcNemarPValue_eq_binomial_union`: finite binomial sum, regularized
  incomplete-beta representation via `TauCeti.regularizedIncompleteBeta`, and two-sided symmetric
  binomial tail union for `b ≠ c`.
- `Statistics.exactMcNemarOneSidedProb_pos`, `Statistics.exactMcNemarPValue_pos`,
  `Statistics.exactMcNemarOneSidedProb_self`, `Statistics.exactMcNemarPValue_self`,
  `Statistics.exactMcNemarPValue_eq_one_iff`, `Statistics.exactMcNemarPValue_lt_one_iff`,
  `Statistics.exactMcNemarPValue_zero_right`, `Statistics.exactMcNemarPValue_zero_left`,
  `Statistics.exactMcNemarPValue_mono_of_add_eq`: strict positivity, diagonal closed forms,
  exact unit-$p$-value characterization, zero-other-discordant closed forms, and monotonicity at
  fixed total discordance.

## References

- Q. McNemar, *Note on the sampling error of the difference between correlated proportions or
  percentages*, Psychometrika **12** (1947), 153–157, doi:10.1007/bf02295996.
- A. Agresti, *Categorical Data Analysis*, 2nd ed., Wiley, 2002, doi:10.1002/0471249688.
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005,
  doi:10.1007/0-387-27605-x, Zbl 1076.62018.
* Rodrigo Mendoza-Smith, *Geometric Measurements of the Axiom of Choice in Neural Proof
  Embeddings*, arXiv:2606.28572 (2026) (source licensed under CC BY 4.0).

## Tags

McNemar test, paired binary data, discordant counts, exact binomial test, classification accuracy
-/

public section

open scoped ProbabilityTheory

namespace Statistics

/-! ### Paired Binary Discordant Counts -/

section DiscordantCounts

variable {ι : Type*} [Fintype ι]

/-- Number of sample indices `i : ι` where `pred₁ i = true` and `pred₂ i = false`. -/
@[expose]
def discordantLeftCount (pred₁ pred₂ : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ pred₁ i && !pred₂ i).card

/-- Number of sample indices `i : ι` where `pred₁ i = false` and `pred₂ i = true`. -/
@[expose]
def discordantRightCount (pred₁ pred₂ : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ !pred₁ i && pred₂ i).card

/-- Total number of discordant sample indices where `pred₁` and `pred₂` disagree. -/
@[expose]
def discordantTotalCount (pred₁ pred₂ : ι → Bool) : ℕ :=
  discordantLeftCount pred₁ pred₂ + discordantRightCount pred₁ pred₂

/-- Unfolding lemma for `Statistics.discordantLeftCount`. -/
lemma discordantLeftCount_def (pred₁ pred₂ : ι → Bool) :
    discordantLeftCount pred₁ pred₂ =
      (Finset.univ.filter fun i ↦ pred₁ i && !pred₂ i).card :=
  rfl

/-- Unfolding lemma for `Statistics.discordantRightCount`. -/
lemma discordantRightCount_def (pred₁ pred₂ : ι → Bool) :
    discordantRightCount pred₁ pred₂ =
      (Finset.univ.filter fun i ↦ !pred₁ i && pred₂ i).card :=
  rfl

/-- Unfolding lemma for `Statistics.discordantTotalCount`. -/
lemma discordantTotalCount_def (pred₁ pred₂ : ι → Bool) :
    discordantTotalCount pred₁ pred₂ =
      discordantLeftCount pred₁ pred₂ + discordantRightCount pred₁ pred₂ :=
  rfl

/-- Swapping the two binary predictors exchanges `discordantRightCount` and
`discordantLeftCount`. -/
lemma discordantRightCount_eq_discordantLeftCount_swap (pred₁ pred₂ : ι → Bool) :
    discordantRightCount pred₁ pred₂ = discordantLeftCount pred₂ pred₁ := by
  rw [discordantRightCount_def, discordantLeftCount_def]
  congr 1
  ext i
  simp [Bool.and_comm]

/-- Swapping the two binary predictors sends `discordantLeftCount` to `discordantRightCount`. -/
lemma discordantLeftCount_swap (pred₁ pred₂ : ι → Bool) :
    discordantLeftCount pred₂ pred₁ = discordantRightCount pred₁ pred₂ :=
  (discordantRightCount_eq_discordantLeftCount_swap pred₁ pred₂).symm

/-- Symmetry of `Statistics.discordantTotalCount` in its two binary predictors. -/
lemma discordantTotalCount_comm (pred₁ pred₂ : ι → Bool) :
    discordantTotalCount pred₁ pred₂ = discordantTotalCount pred₂ pred₁ := by
  rw [discordantTotalCount_def, discordantTotalCount_def,
    discordantRightCount_eq_discordantLeftCount_swap pred₁ pred₂,
    discordantRightCount_eq_discordantLeftCount_swap pred₂ pred₁, add_comm]

/-- Identical binary predictors have zero left-discordant count. -/
@[simp]
lemma discordantLeftCount_self (pred : ι → Bool) :
    discordantLeftCount pred pred = 0 := by
  rw [discordantLeftCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  cases pred i <;> simp

/-- Identical binary predictors have zero right-discordant count. -/
@[simp]
lemma discordantRightCount_self (pred : ι → Bool) :
    discordantRightCount pred pred = 0 := by
  rw [discordantRightCount_eq_discordantLeftCount_swap, discordantLeftCount_self]

/-- Identical binary predictors have zero total discordant count. -/
@[simp]
lemma discordantTotalCount_self (pred : ι → Bool) :
    discordantTotalCount pred pred = 0 := by
  rw [discordantTotalCount_def, discordantLeftCount_self, discordantRightCount_self]

/-- Total discordant count equals the cardinality of the disagreement set
`{i | pred₁ i ≠ pred₂ i}`. -/
theorem discordantTotalCount_eq_card_ne (pred₁ pred₂ : ι → Bool) :
    discordantTotalCount pred₁ pred₂ = (Finset.univ.filter fun i ↦ pred₁ i ≠ pred₂ i).card := by
  classical
  rw [discordantTotalCount_def, discordantLeftCount_def, discordantRightCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases pred₁ i <;> cases pred₂ i <;> simp
  · refine Finset.disjoint_filter.mpr fun i _ h₁ h₂ ↦ ?_
    cases hp₁ : pred₁ i <;> cases hp₂ : pred₂ i <;> simp [hp₁, hp₂] at h₁ h₂

/-- The total discordant count is bounded above by the sample size `Fintype.card ι`. -/
theorem discordantTotalCount_le_card (pred₁ pred₂ : ι → Bool) :
    discordantTotalCount pred₁ pred₂ ≤ Fintype.card ι := by
  rw [discordantTotalCount_eq_card_ne]
  exact Finset.card_filter_le _ _

/-- The total discordant count vanishes if and only if the two binary predictors coincide. -/
theorem discordantTotalCount_eq_zero_iff (pred₁ pred₂ : ι → Bool) :
    discordantTotalCount pred₁ pred₂ = 0 ↔ pred₁ = pred₂ := by
  rw [discordantTotalCount_eq_card_ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · rintro rfl i _
    simp

/-- Bijection invariance of `Statistics.discordantLeftCount`. -/
theorem discordantLeftCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (pred₁ pred₂ : ι → Bool) :
    discordantLeftCount (pred₁ ∘ e) (pred₂ ∘ e) = discordantLeftCount pred₁ pred₂ := by
  rw [discordantLeftCount_def, discordantLeftCount_def]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    simpa [Function.comp_apply] using hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    exact ⟨e.symm j, by simpa [Function.comp_apply] using hj, e.apply_symm_apply j⟩

/-- Bijection invariance of `Statistics.discordantRightCount`. -/
theorem discordantRightCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (pred₁ pred₂ : ι → Bool) :
    discordantRightCount (pred₁ ∘ e) (pred₂ ∘ e) = discordantRightCount pred₁ pred₂ := by
  rw [discordantRightCount_eq_discordantLeftCount_swap,
    discordantRightCount_eq_discordantLeftCount_swap]
  exact discordantLeftCount_comp_equiv e pred₂ pred₁

/-- Bijection invariance of `Statistics.discordantTotalCount`. -/
theorem discordantTotalCount_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (pred₁ pred₂ : ι → Bool) :
    discordantTotalCount (pred₁ ∘ e) (pred₂ ∘ e) = discordantTotalCount pred₁ pred₂ := by
  rw [discordantTotalCount_def, discordantTotalCount_def,
    discordantLeftCount_comp_equiv, discordantRightCount_comp_equiv]

private lemma card_filter_true_eq_and_add_discordantLeft (pred₁ pred₂ : ι → Bool) :
    (Finset.univ.filter fun i ↦ pred₁ i = true).card =
      (Finset.univ.filter fun i ↦ pred₁ i && pred₂ i).card +
        discordantLeftCount pred₁ pred₂ := by
  classical
  rw [discordantLeftCount_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases pred₁ i <;> cases pred₂ i <;> simp
  · refine Finset.disjoint_filter.mpr fun i _ h₁ h₂ ↦ ?_
    cases hp₁ : pred₁ i <;> cases hp₂ : pred₂ i <;> simp [hp₁, hp₂] at h₁ h₂

/-- The signed difference in positive counts between two binary predictors equals the signed
difference of their left- and right-discordant counts. -/
theorem card_filter_true_sub_eq_discordant_sub (pred₁ pred₂ : ι → Bool) :
    ((Finset.univ.filter fun i ↦ pred₁ i = true).card : ℤ) -
        ((Finset.univ.filter fun i ↦ pred₂ i = true).card : ℤ) =
      (discordantLeftCount pred₁ pred₂ : ℤ) - (discordantRightCount pred₁ pred₂ : ℤ) := by
  have hpart₁ := card_filter_true_eq_and_add_discordantLeft pred₁ pred₂
  have hpart₂ := card_filter_true_eq_and_add_discordantLeft pred₂ pred₁
  have hand : (Finset.univ.filter fun i ↦ pred₂ i && pred₁ i) =
      Finset.univ.filter fun i ↦ pred₁ i && pred₂ i := by
    ext i
    simp [Bool.and_comm]
  rw [hand, discordantLeftCount_swap] at hpart₂
  omega

/-- Bridge between empirical `ProbabilityTheory.classificationAccuracy` difference and paired
binary discordant counts: multiplying the accuracy gap by `Fintype.card ι` yields the signed
difference between left- and right-discordant correctness counts. -/
theorem classificationAccuracy_sub_mul_card_eq_discordant_sub {α : Type*} [DecidableEq α]
    (c₁ c₂ y : ι → α) :
    (ProbabilityTheory.classificationAccuracy Finset.univ c₁ y -
        ProbabilityTheory.classificationAccuracy Finset.univ c₂ y) * (Fintype.card ι : ℝ) =
      (discordantLeftCount (fun i ↦ decide (c₁ i = y i)) (fun i ↦ decide (c₂ i = y i)) : ℝ) -
        (discordantRightCount (fun i ↦ decide (c₁ i = y i)) (fun i ↦ decide (c₂ i = y i)) : ℝ) := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have h₁ : discordantLeftCount (fun i ↦ decide (c₁ i = y i))
        (fun i ↦ decide (c₂ i = y i)) = 0 := by
      rw [discordantLeftCount_def, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
    have h₂ : discordantRightCount (fun i ↦ decide (c₁ i = y i))
        (fun i ↦ decide (c₂ i = y i)) = 0 := by
      rw [discordantRightCount_def, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
    simp [h₁, h₂]
  · have hcardR : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    rw [ProbabilityTheory.classificationAccuracy_apply,
      ProbabilityTheory.classificationAccuracy_apply, Finset.card_univ, ← sub_div,
      div_mul_cancel₀ _ hcardR]
    have hfilt₁ : (Finset.univ.filter fun i ↦ c₁ i = y i) =
        Finset.univ.filter fun i ↦ decide (c₁ i = y i) = true := by
      ext i
      simp
    have hfilt₂ : (Finset.univ.filter fun i ↦ c₂ i = y i) =
        Finset.univ.filter fun i ↦ decide (c₂ i = y i) = true := by
      ext i
      simp
    rw [hfilt₁, hfilt₂]
    have hZ := card_filter_true_sub_eq_discordant_sub
      (fun i ↦ decide (c₁ i = y i)) (fun i ↦ decide (c₂ i = y i))
    exact_mod_cast hZ

/-- Normalized accuracy difference bridge: the gap in empirical
`ProbabilityTheory.classificationAccuracy` equals the signed discordant difference divided by
`Fintype.card ι`. -/
theorem classificationAccuracy_sub_eq_discordant_sub_div {α : Type*} [DecidableEq α]
    (c₁ c₂ y : ι → α) :
    ProbabilityTheory.classificationAccuracy Finset.univ c₁ y -
        ProbabilityTheory.classificationAccuracy Finset.univ c₂ y =
      ((discordantLeftCount (fun i ↦ decide (c₁ i = y i)) (fun i ↦ decide (c₂ i = y i)) : ℝ) -
        (discordantRightCount (fun i ↦ decide (c₁ i = y i)) (fun i ↦ decide (c₂ i = y i)) : ℝ)) /
        (Fintype.card ι : ℝ) := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp [ProbabilityTheory.classificationAccuracy_apply]
  · have hcardR : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    rw [eq_div_iff hcardR]
    exact classificationAccuracy_sub_mul_card_eq_discordant_sub c₁ c₂ y

end DiscordantCounts

/-! ### Exact Two-Sided McNemar Paired Binomial Test -/

section ExactMcNemar

/-- One-sided lower-tail probability of the exact McNemar test for discordant counts `b, c : ℕ`,
defined as the cumulative probability $\mathbb{P}(X \le \min(b, c))$ for
$X \sim \mathrm{Bin}(b + c, 1 / 2)$. -/
@[expose]
noncomputable def exactMcNemarOneSidedProb (b c : ℕ) : ℝ :=
  Bin(b + c, ⟨1 / 2, by norm_num, by norm_num⟩).real (Set.Iic (min b c))

/-- Exact two-sided McNemar $p$-value for discordant counts `b, c : ℕ`, defined as
$\min(1, 2\,\mathbb{P}(X \le \min(b, c)))$ for $X \sim \mathrm{Bin}(b + c, 1 / 2)$. -/
@[expose]
noncomputable def exactMcNemarPValue (b c : ℕ) : ℝ :=
  min 1 (2 * exactMcNemarOneSidedProb b c)

/-- Unfolding lemma for `Statistics.exactMcNemarOneSidedProb`. -/
lemma exactMcNemarOneSidedProb_def (b c : ℕ) :
    exactMcNemarOneSidedProb b c =
      Bin(b + c, ⟨1 / 2, by norm_num, by norm_num⟩).real (Set.Iic (min b c)) :=
  rfl

/-- Unfolding lemma for `Statistics.exactMcNemarPValue`. -/
lemma exactMcNemarPValue_def (b c : ℕ) :
    exactMcNemarPValue b c = min 1 (2 * exactMcNemarOneSidedProb b c) :=
  rfl

/-- Symmetry of `Statistics.exactMcNemarOneSidedProb` in the two discordant counts. -/
lemma exactMcNemarOneSidedProb_comm (b c : ℕ) :
    exactMcNemarOneSidedProb b c = exactMcNemarOneSidedProb c b := by
  rw [exactMcNemarOneSidedProb_def, exactMcNemarOneSidedProb_def, add_comm b c, min_comm b c]

/-- Symmetry of `Statistics.exactMcNemarPValue` in the two discordant counts. -/
lemma exactMcNemarPValue_comm (b c : ℕ) :
    exactMcNemarPValue b c = exactMcNemarPValue c b := by
  rw [exactMcNemarPValue_def, exactMcNemarPValue_def, exactMcNemarOneSidedProb_comm]

private lemma binomial_half_real_singleton {n k : ℕ} (hkn : k ≤ n) :
    Bin(n, ⟨1 / 2, by norm_num, by norm_num⟩).real {k} =
      (n.choose k : ℝ) / (2 : ℝ) ^ n := by
  rw [ProbabilityTheory.binomial_real_singleton]
  have hpow : (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (n - k) = ((2 : ℝ) ^ n)⁻¹ := by
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← pow_add, Nat.add_sub_of_le hkn, one_div, inv_pow]
  rw [mul_assoc, hpow, div_eq_mul_inv]

/-- Closed-form finite binomial sum for `Statistics.exactMcNemarOneSidedProb`. -/
theorem exactMcNemarOneSidedProb_eq_sum (b c : ℕ) :
    exactMcNemarOneSidedProb b c =
      (∑ k ∈ Finset.Iic (min b c), ((b + c).choose k : ℝ)) / (2 : ℝ) ^ (b + c) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [exactMcNemarOneSidedProb_def]
  change Bin(b + c, p).real (Set.Iic (min b c)) = _
  rw [← MeasureTheory.integral_indicator_one (μ := Bin(b + c, p))
      (s := Set.Iic (min b c)) .of_discrete,
    ProbabilityTheory.integral_binomial,
    ← Finset.sum_subset (Finset.Iic_subset_Iic.mpr (by omega : min b c ≤ b + c))]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_mem : k ∈ Set.Iic (min b c) := Finset.mem_Iic.mp hk
    have hkn : k ≤ b + c := (Finset.mem_Iic.mp hk).trans (by omega)
    rw [Set.indicator_of_mem hk_mem, Pi.one_apply, smul_eq_mul, mul_one]
    have hhalf : (1 : ℝ) - (p : ℝ) = 1 / 2 := by norm_num [p]
    have hp : (p : ℝ) = 1 / 2 := rfl
    rw [hhalf, hp, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn, one_div, inv_pow,
      div_eq_mul_inv]
  · intro k _ hk'
    have hk_notMem : k ∉ Set.Iic (min b c) := fun hm ↦ hk' (Finset.mem_Iic.mpr hm)
    rw [Set.indicator_of_notMem hk_notMem, smul_zero]

private lemma binomial_half_real_Ici_eq_Iic (b c : ℕ) :
    Bin(b + c, ⟨1 / 2, by norm_num, by norm_num⟩).real (Set.Ici (max b c)) =
      exactMcNemarOneSidedProb b c := by
  rw [exactMcNemarOneSidedProb_eq_sum]
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change Bin(b + c, p).real (Set.Ici (max b c)) = _
  have hsub : Finset.Icc (max b c) (b + c) ⊆ Finset.Iic (b + c) :=
    fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2
  rw [← MeasureTheory.integral_indicator_one (μ := Bin(b + c, p))
      (s := Set.Ici (max b c)) .of_discrete,
    ProbabilityTheory.integral_binomial, ← Finset.sum_subset hsub]
  · rw [Finset.sum_div]
    refine Finset.sum_bij (fun k _ ↦ b + c - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_Iic] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_Iic] at hj
      refine ⟨b + c - j, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        omega
      · omega
    · intro k hk
      have hk_mem : k ∈ Set.Ici (max b c) := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ b + c := (Finset.mem_Icc.mp hk).2
      rw [Set.indicator_of_mem hk_mem, Pi.one_apply, smul_eq_mul, mul_one]
      have hhalf : (1 : ℝ) - (p : ℝ) = 1 / 2 := by norm_num [p]
      have hp : (p : ℝ) = 1 / 2 := rfl
      rw [hhalf, hp, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn, one_div, inv_pow,
        div_eq_mul_inv, Nat.choose_symm hkn]
  · intro k hk hk'
    have hk_notMem : k ∉ Set.Ici (max b c) := fun hm ↦
      hk' (Finset.mem_Icc.mpr ⟨hm, Finset.mem_Iic.mp hk⟩)
    rw [Set.indicator_of_notMem hk_notMem, smul_zero]

private lemma two_mul_exactMcNemarOneSidedProb_eq_binomial_union {b c : ℕ} (h : b ≠ c) :
    2 * exactMcNemarOneSidedProb b c =
      Bin(b + c, ⟨1 / 2, by norm_num, by norm_num⟩).real {k : ℕ | k ≤ min b c ∨ max b c ≤ k} := by
  have hdisj : Disjoint (Set.Iic (min b c)) (Set.Ici (max b c)) := by
    rw [Set.disjoint_left]
    intro k hk₁ hk₂
    simp only [Set.mem_Iic, Set.mem_Ici] at hk₁ hk₂
    omega
  have hunion : {k : ℕ | k ≤ min b c ∨ max b c ≤ k} =
      Set.Iic (min b c) ∪ Set.Ici (max b c) := rfl
  rw [hunion, MeasureTheory.measureReal_union hdisj .of_discrete,
    binomial_half_real_Ici_eq_Iic, ← exactMcNemarOneSidedProb_def]
  ring

/-- Closed-form finite binomial sum for `Statistics.exactMcNemarPValue`. -/
theorem exactMcNemarPValue_eq_min_sum (b c : ℕ) :
    exactMcNemarPValue b c =
      min 1 (2 * ((∑ k ∈ Finset.Iic (min b c), ((b + c).choose k : ℝ)) / (2 : ℝ) ^ (b + c))) := by
  rw [exactMcNemarPValue_def, exactMcNemarOneSidedProb_eq_sum]

/-- Strict positivity of `Statistics.exactMcNemarOneSidedProb`. -/
theorem exactMcNemarOneSidedProb_pos (b c : ℕ) :
    0 < exactMcNemarOneSidedProb b c := by
  rw [exactMcNemarOneSidedProb_eq_sum]
  refine div_pos ?_ (by positivity)
  have hmem : (0 : ℕ) ∈ Finset.Iic (min b c) := Finset.mem_Iic.mpr (Nat.zero_le _)
  have hterm : (0 : ℝ) < ((b + c).choose 0 : ℝ) := by simp
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg _) hmem)

/-- Nonnegativity of `Statistics.exactMcNemarOneSidedProb`. -/
lemma exactMcNemarOneSidedProb_nonneg (b c : ℕ) :
    0 ≤ exactMcNemarOneSidedProb b c :=
  (exactMcNemarOneSidedProb_pos b c).le

/-- Unit upper bound for `Statistics.exactMcNemarOneSidedProb`. -/
lemma exactMcNemarOneSidedProb_le_one (b c : ℕ) :
    exactMcNemarOneSidedProb b c ≤ 1 := by
  rw [exactMcNemarOneSidedProb_def]
  exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ

/-- Strict positivity of `Statistics.exactMcNemarPValue`. -/
theorem exactMcNemarPValue_pos (b c : ℕ) :
    0 < exactMcNemarPValue b c := by
  rw [exactMcNemarPValue_def]
  exact lt_min zero_lt_one (mul_pos two_pos (exactMcNemarOneSidedProb_pos b c))

/-- Nonnegativity of `Statistics.exactMcNemarPValue`. -/
lemma exactMcNemarPValue_nonneg (b c : ℕ) :
    0 ≤ exactMcNemarPValue b c :=
  (exactMcNemarPValue_pos b c).le

/-- Unit upper bound for `Statistics.exactMcNemarPValue`. -/
lemma exactMcNemarPValue_le_one (b c : ℕ) :
    exactMcNemarPValue b c ≤ 1 :=
  min_le_left _ _

/-- Regularized incomplete-beta representation of `Statistics.exactMcNemarOneSidedProb`. -/
theorem exactMcNemarOneSidedProb_eq_regularizedIncompleteBeta (b c : ℕ) :
    exactMcNemarOneSidedProb b c =
      TauCeti.regularizedIncompleteBeta (max b c : ℝ) (min b c + 1 : ℝ) (1 / 2) := by
  rw [exactMcNemarOneSidedProb_def]
  have hle : min b c ≤ b + c := by omega
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change Bin(b + c, p).real {k : ℕ | k ≤ min b c} = _
  rw [TauCeti.Probability.binomial_cumulative_eq_regularizedIncompleteBeta hle p]
  congr 1
  · rw [← Nat.cast_max]
    have hnat : min b c + max b c = b + c := min_add_max b c
    have hcast : ((min b c : ℕ) : ℝ) + ((max b c : ℕ) : ℝ) = ((b + c : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  · norm_num [p]

/-- Regularized incomplete-beta representation of `Statistics.exactMcNemarPValue`. -/
theorem exactMcNemarPValue_eq_min_regularizedIncompleteBeta (b c : ℕ) :
    exactMcNemarPValue b c =
      min 1 (2 * TauCeti.regularizedIncompleteBeta (max b c : ℝ) (min b c + 1 : ℝ) (1 / 2)) := by
  rw [exactMcNemarPValue_def, exactMcNemarOneSidedProb_eq_regularizedIncompleteBeta]

/-- For distinct discordant counts `b ≠ c`, the exact two-sided McNemar $p$-value is twice
the one-sided lower-tail probability (the unit cap is inactive). -/
theorem exactMcNemarPValue_eq_two_mul_of_ne {b c : ℕ} (h : b ≠ c) :
    exactMcNemarPValue b c = 2 * exactMcNemarOneSidedProb b c := by
  have hle : 2 * exactMcNemarOneSidedProb b c ≤ 1 := by
    rw [two_mul_exactMcNemarOneSidedProb_eq_binomial_union h]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
  rw [exactMcNemarPValue_def, min_eq_right hle]

/-- For distinct discordant counts `b ≠ c`, the lower and upper symmetric tails are disjoint and
the exact two-sided McNemar $p$-value equals the symmetric binomial tail union probability. -/
theorem exactMcNemarPValue_eq_binomial_union {b c : ℕ} (h : b ≠ c) :
    exactMcNemarPValue b c =
      Bin(b + c, ⟨1 / 2, by norm_num, by norm_num⟩).real {k : ℕ | k ≤ min b c ∨ max b c ≤ k} := by
  rw [exactMcNemarPValue_eq_two_mul_of_ne h, two_mul_exactMcNemarOneSidedProb_eq_binomial_union h]

/-- Exact diagonal formula for `Statistics.exactMcNemarOneSidedProb b b`. -/
theorem exactMcNemarOneSidedProb_self (b : ℕ) :
    exactMcNemarOneSidedProb b b =
      (1 + ((2 * b).choose b : ℝ) / (2 : ℝ) ^ (2 * b)) / 2 := by
  let μ := Bin(b + b, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hunion : Set.Iic b ∪ Set.Ici b = Set.univ := by
    ext k
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    omega
  have hinter : Set.Iic b ∩ Set.Ici b = {b} := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_singleton_iff]
    omega
  have hinc := MeasureTheory.measureReal_union_add_inter (μ := μ)
    (s := Set.Iic b) (t := Set.Ici b) .of_discrete
  rw [hunion, hinter, MeasureTheory.probReal_univ] at hinc
  have hIci : μ.real (Set.Ici b) = exactMcNemarOneSidedProb b b := by
    simpa [μ] using binomial_half_real_Ici_eq_Iic b b
  have hIic : μ.real (Set.Iic b) = exactMcNemarOneSidedProb b b := by
    simpa [μ] using (exactMcNemarOneSidedProb_def b b).symm
  have hsing : μ.real {b} = ((2 * b).choose b : ℝ) / (2 : ℝ) ^ (2 * b) := by
    have htwo : b + b = 2 * b := by omega
    simpa [μ, htwo] using binomial_half_real_singleton (n := 2 * b) (k := b) (by omega)
  linarith

/-- On the diagonal `b = c`, the exact two-sided McNemar $p$-value equals $1$. -/
@[simp]
theorem exactMcNemarPValue_self (b : ℕ) :
    exactMcNemarPValue b b = 1 := by
  rw [exactMcNemarPValue_def, exactMcNemarOneSidedProb_self]
  have hpos : (0 : ℝ) ≤ ((2 * b).choose b : ℝ) / (2 : ℝ) ^ (2 * b) := by positivity
  exact min_eq_left (by linarith)

/-- Exact characterization of `exactMcNemarPValue b c = 1`: the two-sided McNemar $p$-value
equals $1$ if and only if the discordant counts differ by at most $1$. -/
theorem exactMcNemarPValue_eq_one_iff (b c : ℕ) :
    exactMcNemarPValue b c = 1 ↔ max b c ≤ min b c + 1 := by
  constructor
  · intro h1
    by_contra hgt
    have hne : b ≠ c := by omega
    rw [exactMcNemarPValue_eq_binomial_union hne] at h1
    let μ := Bin(b + c, ⟨1 / 2, by norm_num, by norm_num⟩)
    let k₀ : ℕ := min b c + 1
    have hsub : {k : ℕ | k ≤ min b c ∨ max b c ≤ k} ⊆ ({k₀} : Set ℕ)ᶜ := by
      intro k hk
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      simp only [Set.mem_ofPred_eq] at hk
      omega
    have hmono : μ.real {k : ℕ | k ≤ min b c ∨ max b c ≤ k} ≤ μ.real ({k₀} : Set ℕ)ᶜ :=
      MeasureTheory.measureReal_mono hsub
    have hcompl : μ.real ({k₀} : Set ℕ)ᶜ = 1 - μ.real {k₀} := by
      rw [MeasureTheory.measureReal_compl .of_discrete, MeasureTheory.probReal_univ]
    have hk₀_le : k₀ ≤ b + c := by omega
    have hsing_pos : 0 < μ.real {k₀} := by
      rw [binomial_half_real_singleton hk₀_le]
      have hch : 0 < (b + c).choose k₀ := Nat.choose_pos hk₀_le
      positivity
    linarith
  · intro hle
    by_cases hbc : b = c
    · subst hbc
      exact exactMcNemarPValue_self b
    · rw [exactMcNemarPValue_eq_binomial_union hbc]
      have huniv : {k : ℕ | k ≤ min b c ∨ max b c ≤ k} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        omega
      rw [huniv, MeasureTheory.probReal_univ]

/-- Strict sub-unit $p$-value characterization: `exactMcNemarPValue b c < 1` holds if and only if
the discordant counts differ by at least $2$. -/
theorem exactMcNemarPValue_lt_one_iff (b c : ℕ) :
    exactMcNemarPValue b c < 1 ↔ min b c + 1 < max b c := by
  rw [lt_iff_le_and_ne, and_iff_right (exactMcNemarPValue_le_one b c), ne_eq,
    exactMcNemarPValue_eq_one_iff, not_le]

/-- One-sided exact McNemar probability when all `n` discordant pairs favor the first
classifier. -/
theorem exactMcNemarOneSidedProb_zero_right (n : ℕ) :
    exactMcNemarOneSidedProb n 0 = (1 / 2 : ℝ) ^ n := by
  rw [exactMcNemarOneSidedProb_eq_sum]
  have hIic : Finset.Iic (0 : ℕ) = {0} := by
    ext k
    simp
  simp [hIic, one_div, inv_pow]

/-- One-sided exact McNemar probability when all `n` discordant pairs favor the second
classifier. -/
theorem exactMcNemarOneSidedProb_zero_left (n : ℕ) :
    exactMcNemarOneSidedProb 0 n = (1 / 2 : ℝ) ^ n := by
  rw [exactMcNemarOneSidedProb_comm, exactMcNemarOneSidedProb_zero_right]

/-- Exact two-sided McNemar $p$-value when `n > 0` discordant pairs all favor the first
classifier: $p(n, 0) = (1 / 2)^{n - 1}$. -/
theorem exactMcNemarPValue_zero_right {n : ℕ} (hn : 0 < n) :
    exactMcNemarPValue n 0 = (1 / 2 : ℝ) ^ (n - 1) := by
  rw [exactMcNemarPValue_eq_two_mul_of_ne (Nat.ne_of_gt hn),
    exactMcNemarOneSidedProb_zero_right]
  have hn' : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [hn', pow_succ]
  ring

/-- Exact two-sided McNemar $p$-value when `n > 0` discordant pairs all favor the second
classifier: $p(0, n) = (1 / 2)^{n - 1}$. -/
theorem exactMcNemarPValue_zero_left {n : ℕ} (hn : 0 < n) :
    exactMcNemarPValue 0 n = (1 / 2 : ℝ) ^ (n - 1) := by
  rw [exactMcNemarPValue_comm, exactMcNemarPValue_zero_right hn]

/-- Monotonicity of `Statistics.exactMcNemarOneSidedProb` at fixed total discordance `b + c`. -/
theorem exactMcNemarOneSidedProb_mono_of_add_eq {b₁ c₁ b₂ c₂ : ℕ} (hadd : b₁ + c₁ = b₂ + c₂)
    (hmin : min b₁ c₁ ≤ min b₂ c₂) :
    exactMcNemarOneSidedProb b₁ c₁ ≤ exactMcNemarOneSidedProb b₂ c₂ := by
  rw [exactMcNemarOneSidedProb_def, exactMcNemarOneSidedProb_def, hadd]
  exact MeasureTheory.measureReal_mono (Set.Iic_subset_Iic.mpr hmin)

/-- Monotonicity of `Statistics.exactMcNemarPValue` at fixed total discordance `b + c`: a larger
minority discordant count yields a larger (less extreme) exact McNemar $p$-value. -/
theorem exactMcNemarPValue_mono_of_add_eq {b₁ c₁ b₂ c₂ : ℕ} (hadd : b₁ + c₁ = b₂ + c₂)
    (hmin : min b₁ c₁ ≤ min b₂ c₂) :
    exactMcNemarPValue b₁ c₁ ≤ exactMcNemarPValue b₂ c₂ := by
  rw [exactMcNemarPValue_def, exactMcNemarPValue_def]
  exact min_le_min_left 1 (by linarith [exactMcNemarOneSidedProb_mono_of_add_eq hadd hmin])

end ExactMcNemar

end Statistics
