module

public import PaperLib.Probability.Distributions.PoissonBinomialExtremal.PairPerturbation
public import TauCeti.Probability.Distributions.Binomial.Cdf

/-!
# Two-Point Reduction for Extremal Poisson–Binomial Lower Tails

Building on the two-coordinate variation formula and interior-constancy theorem in
`PaperLib.Probability.Distributions.PoissonBinomialExtremal.PairPerturbation`, this module
eliminates all trials of probability `1` whenever the total mean `S = ∑ i, (p i : ℝ)` satisfies
`0 < S < (k : ℝ) + 1` (`k < Fintype.card ι`), proving that the minimum lower-tail probability
`(poissonBinomialMeasure p).real (Set.Iic k)` is attained by a two-point configuration with `s`
trials of probability `0` (`s ≤ Fintype.card ι - k - 1`) and `Fintype.card ι - s` trials of equal
probability `S / (Fintype.card ι - s)`.

## Main declarations

- `ProbabilityTheory.poissonBinomial_two_point_eq_binomial`: a Poisson–binomial law with `0` on
  `Z : Finset ι` and `r` on `Zᶜ` equals `ProbabilityTheory.binomial (Fintype.card ι - Z.card) r`.
- `ProbabilityTheory.poissonBinomial_eq_map_add_binomial_of_three_part` and
  `ProbabilityTheory.poissonBinomial_real_singleton_three_part`: exact shifted binomial law and
  singleton mass formula for `{0, r, 1}` configurations.
- `ProbabilityTheory.exists_poissonBinomial_two_point_minimizer`: Hoeffding's two-point minimizer
  theorem reducing the mean-`S` minimization of `(poissonBinomialMeasure p).real (Set.Iic k)` to
  homogeneous binomial laws `Bin(Fintype.card ι - s, S / (Fintype.card ι - s))` with
  `s ≤ Fintype.card ι - k - 1`.

## References

* W. Hoeffding, "On the Distribution of the Number of Successes in Independent Trials",
  *The Annals of Mathematical Statistics* 27 (1956), 713–721, Theorem 2.
* Jean-Daniel Bancal, Pavel Sekatski, *Simple Buehler-optimal confidence intervals on the
  average success probability of independent Bernoulli trials*, arXiv:2212.12558v1 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Shifted binomial representation of two-point and three-part configurations -/

section ThreePart

/-- A Poisson–binomial law with success probability `0` on `Z` and `r` on `Zᶜ` equals the
binomial law on `Fintype.card ι - Z.card` trials with parameter `r`. -/
theorem poissonBinomial_two_point_eq_binomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Finset ι) (r : unitInterval) :
    poissonBinomialMeasure (fun i ↦ if i ∈ Z then 0 else r) =
      binomial (Fintype.card ι - Z.card) r := by
  apply measure_eq_of_pgf_eqOn
  intro z _
  rw [pgf_poissonBinomialMeasure, pgf_binomial, ← Finset.prod_mul_prod_compl Z]
  have h1 : ∏ i ∈ Z, (1 - ((if i ∈ Z then (0 : unitInterval) else r : unitInterval) : ℝ) +
      ((if i ∈ Z then (0 : unitInterval) else r : unitInterval) : ℝ) * z) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [hi]
  have h2 : ∏ i ∈ Zᶜ, (1 - ((if i ∈ Z then (0 : unitInterval) else r : unitInterval) : ℝ) +
      ((if i ∈ Z then (0 : unitInterval) else r : unitInterval) : ℝ) * z) =
      (1 - (r : ℝ) + (r : ℝ) * z) ^ (Fintype.card ι - Z.card) := by
    calc ∏ i ∈ Zᶜ, _
        = ∏ _ ∈ Zᶜ, (1 - (r : ℝ) + (r : ℝ) * z) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
      _ = (1 - (r : ℝ) + (r : ℝ) * z) ^ Zᶜ.card := Finset.prod_const _
      _ = (1 - (r : ℝ) + (r : ℝ) * z) ^ (Fintype.card ι - Z.card) := by
          rw [Finset.card_compl]
  rw [h1, one_mul, h2]

/-- A Poisson–binomial law whose probabilities take values `1` on `A`, `r` on `M`, and `0` on `Z`
for a partition `Finset.univ = A ∪ M ∪ Z` is the shift by `A.card` of `binomial M.card r`. -/
theorem poissonBinomial_eq_map_add_binomial_of_three_part {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A M Z : Finset ι) (hAM : Disjoint A M) (hAZ : Disjoint A Z)
    (hMZ : Disjoint M Z) (huniv : Finset.univ = A ∪ M ∪ Z) (p : ι → unitInterval)
    (r : unitInterval) (hpA : ∀ l ∈ A, p l = 1) (hpM : ∀ l ∈ M, p l = r)
    (hpZ : ∀ l ∈ Z, p l = 0) :
    poissonBinomialMeasure p = (binomial M.card r).map (· + A.card) := by
  apply measure_eq_of_pgf_eqOn
  intro z _
  rw [pgf_poissonBinomialMeasure, pgf_map (Measurable.of_discrete.aemeasurable)]
  have hprod_u : ∏ l : ι, (1 - (p l : ℝ) + (p l : ℝ) * z) =
      ∏ l ∈ A ∪ M ∪ Z, (1 - (p l : ℝ) + (p l : ℝ) * z) := by
    rw [← huniv]
  rw [hprod_u, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hAZ, hMZ⟩),
    Finset.prod_union hAM]
  have hA : ∏ l ∈ A, (1 - (p l : ℝ) + (p l : ℝ) * z) = z ^ A.card := by
    calc ∏ l ∈ A, (1 - (p l : ℝ) + (p l : ℝ) * z)
        = ∏ _ ∈ A, z := Finset.prod_congr rfl fun l hl ↦ by simp [hpA l hl]
      _ = z ^ A.card := Finset.prod_const _
  have hM : ∏ l ∈ M, (1 - (p l : ℝ) + (p l : ℝ) * z) =
      (1 - (r : ℝ) + (r : ℝ) * z) ^ M.card := by
    calc ∏ l ∈ M, (1 - (p l : ℝ) + (p l : ℝ) * z)
        = ∏ _ ∈ M, (1 - (r : ℝ) + (r : ℝ) * z) :=
          Finset.prod_congr rfl fun l hl ↦ by simp [hpM l hl]
      _ = (1 - (r : ℝ) + (r : ℝ) * z) ^ M.card := Finset.prod_const _
  have hZ : ∏ l ∈ Z, (1 - (p l : ℝ) + (p l : ℝ) * z) = 1 :=
    Finset.prod_eq_one fun l hl ↦ by simp [hpZ l hl]
  rw [hA, hM, hZ, mul_one, ← pgf_binomial M.card r z, pgf_def, pgf_def]
  simp only [id_eq, pow_add]
  rw [integral_mul_const, mul_comm]

/-- Exact singleton mass of a Poisson–binomial law supported on a `{0, r, 1}` partition
`Finset.univ = A ∪ M ∪ Z`. -/
theorem poissonBinomial_real_singleton_three_part {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A M Z : Finset ι) (hAM : Disjoint A M) (hAZ : Disjoint A Z) (hMZ : Disjoint M Z)
    (huniv : Finset.univ = A ∪ M ∪ Z) (p : ι → unitInterval) (r : unitInterval)
    (hpA : ∀ l ∈ A, p l = 1) (hpM : ∀ l ∈ M, p l = r) (hpZ : ∀ l ∈ Z, p l = 0) (m : ℕ) :
    (poissonBinomialMeasure p).real {m} =
      if A.card ≤ m then
        (M.card.choose (m - A.card) : ℝ) * (r : ℝ) ^ (m - A.card) *
          (1 - (r : ℝ)) ^ (M.card - (m - A.card))
      else 0 := by
  rw [poissonBinomial_eq_map_add_binomial_of_three_part A M Z hAM hAZ hMZ huniv p r hpA hpM hpZ,
    measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
  split_ifs with hm
  · have hpre : (· + A.card) ⁻¹' {m} = {m - A.card} := by
      ext j
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [hpre, ← measureReal_def, binomial_real_singleton]
  · have hpre : (· + A.card) ⁻¹' {m} = ∅ := by
      ext j
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    simp [hpre]

end ThreePart

/-! ### Private sign criterion for three-part mass differences and two-point reduction -/

section Helpers

private lemma poissonBinomial_three_part_diff_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A M Z : Finset ι) (hAM : Disjoint A M) (hAZ : Disjoint A Z) (hMZ : Disjoint M Z)
    (huniv : Finset.univ = A ∪ M ∪ Z) (p : ι → unitInterval) (r : unitInterval)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    (hpA : ∀ l ∈ A, p l = 1) (hpM : ∀ l ∈ M, p l = r) (hpZ : ∀ l ∈ Z, p l = 0)
    {k : ℕ} (hkA : A.card < k) (hkM : k < A.card + M.card + 2)
    (hmean : ((M.card + 1 : ℕ) : ℝ) * (r : ℝ) < ((k - A.card : ℕ) : ℝ)) :
    (poissonBinomialMeasure p).real {k} -
      (if 0 < k then (poissonBinomialMeasure p).real {k - 1} else 0) < 0 := by
  have hk_pos : 0 < k := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_pos h),
    poissonBinomial_real_singleton_three_part A M Z hAM hAZ hMZ huniv p r hpA hpM hpZ k,
    poissonBinomial_real_singleton_three_part A M Z hAM hAZ hMZ huniv p r hpA hpM hpZ (k - 1)]
  let d₀ := k - A.card
  have hd₀_pos : 1 ≤ d₀ := by omega
  have hd₀_le : d₀ ≤ M.card + 1 := by omega
  have hA_le_k : A.card ≤ k := hkA.le
  have hA_le_km1 : A.card ≤ k - 1 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hA_le_k h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hA_le_km1 h)]
  let d₁ := d₀ - 1
  have hd₀_eq : d₀ = d₁ + 1 := by omega
  have hsub1 : k - 1 - A.card = d₁ := by omega
  rcases eq_or_lt_of_le hd₀_le with hd₀_top | hd₀_lt
  · have hchoose0 : M.card.choose (k - A.card) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose0, Nat.cast_zero, zero_mul, zero_mul, zero_sub, neg_lt_zero, hsub1]
    have hd1_eq : d₁ = M.card := by omega
    rw [hd1_eq, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos hr0 _
  · have hd₀M : d₀ ≤ M.card := by omega
    have hsub_M : M.card - d₁ = (M.card - d₀) + 1 := by omega
    change (M.card.choose d₀ : ℝ) * (r : ℝ) ^ d₀ * (1 - (r : ℝ)) ^ (M.card - d₀) -
        (M.card.choose (k - 1 - A.card) : ℝ) * (r : ℝ) ^ (k - 1 - A.card) *
          (1 - (r : ℝ)) ^ (M.card - (k - 1 - A.card)) < 0
    rw [hsub1, hsub_M, pow_succ (1 - (r : ℝ)) (M.card - d₀)]
    conv_lhs => rw [hd₀_eq, pow_succ (r : ℝ) d₁]
    have hchoose : (M.card.choose (d₁ + 1) : ℝ) * ((d₁ : ℝ) + 1) =
        (M.card.choose d₁ : ℝ) * ((M.card : ℝ) - (d₁ : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq M.card d₁
      have hcast : ((M.card.choose (d₁ + 1) * (d₁ + 1) : ℕ) : ℝ) =
          ((M.card.choose d₁ * (M.card - d₁) : ℕ) : ℝ) := congrArg Nat.cast hnat
      have hsubM : ((M.card - d₁ : ℕ) : ℝ) = (M.card : ℝ) - (d₁ : ℝ) := Nat.cast_sub (by omega)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsubM] at hcast
      exact hcast
    have hinner : (M.card.choose (d₁ + 1) : ℝ) * (r : ℝ) -
        (M.card.choose d₁ : ℝ) * (1 - (r : ℝ)) =
        ((M.card.choose d₁ : ℝ) / ((d₁ : ℝ) + 1)) *
          (((M.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1)) := by
      have hd1_ne : (d₁ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd1_ne]
      linear_combination (r : ℝ) * hchoose
    have hfactor :
        (M.card.choose (d₁ + 1) : ℝ) * ((r : ℝ) ^ d₁ * (r : ℝ)) *
            (1 - (r : ℝ)) ^ (M.card - (d₁ + 1)) -
          (M.card.choose d₁ : ℝ) * (r : ℝ) ^ d₁ *
            ((1 - (r : ℝ)) ^ (M.card - (d₁ + 1)) * (1 - (r : ℝ))) =
        ((r : ℝ) ^ d₁ * (1 - (r : ℝ)) ^ (M.card - (d₁ + 1))) *
          (((M.card.choose d₁ : ℝ) / ((d₁ : ℝ) + 1)) *
            (((M.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1))) := by
      rw [← hinner]
      ring
    rw [hfactor]
    have hc_pos : 0 < (M.card.choose d₁ : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpref_pos : 0 < (r : ℝ) ^ d₁ * (1 - (r : ℝ)) ^ (M.card - (d₁ + 1)) :=
      mul_pos (pow_pos hr0 _) (pow_pos (sub_pos.mpr hr1) _)
    have hmean' : ((M.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1) < 0 := by
      have hmean_cast : ((M.card : ℝ) + 1) * (r : ℝ) < ((d₁ : ℝ) + 1) := by
        have hkeq : k - A.card = d₁ + 1 := by omega
        rw [hkeq] at hmean
        push_cast at hmean
        exact hmean
      exact sub_neg.mpr hmean_cast
    exact mul_neg_of_pos_of_neg hpref_pos
      (mul_neg_of_pos_of_neg (div_pos hc_pos (by positivity)) hmean')

private lemma binomial_real_Iic_lt_one {n k : ℕ} (hk : k < n) {r : unitInterval}
    (hr : 0 < (r : ℝ)) :
    (binomial n r).real (Iic k) < 1 := by
  have hdisj : Disjoint (Iic k) ({n} : Set ℕ) :=
    Set.disjoint_singleton_right.mpr (by simp only [mem_Iic]; omega)
  have hunion : (binomial n r).real (Iic k ∪ {n}) ≤ 1 := measureReal_le_one
  rw [measureReal_union hdisj .of_discrete, binomial_real_singleton] at hunion
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hunion
  have hpos : 0 < (r : ℝ) ^ n := pow_pos hr n
  linarith

end Helpers

/-! ### Public two-point minimizer theorem -/

/-- **Hoeffding's two-point minimizer theorem**: for any nonempty finite index type `ι`, threshold
`k < Fintype.card ι`, and target sum `0 < S < (k : ℝ) + 1`, there exists
`s ≤ Fintype.card ι - k - 1` such that `r := S / (Fintype.card ι - s) ∈ (0, 1)` and the
homogeneous binomial law `Bin(Fintype.card ι - s, r)` minimizes
`(poissonBinomialMeasure p).real (Set.Iic k)` over all
`p : ι → unitInterval` with `∑ i, (p i : ℝ) = S`. -/
theorem exists_poissonBinomial_two_point_minimizer {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι)
    {S : ℝ} (hS0 : 0 < S) (hSk : S < (k : ℝ) + 1) :
    ∃ (s : ℕ), s ≤ Fintype.card ι - k - 1 ∧
      ∃ hr : S / ((Fintype.card ι - s : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1,
        S / ((Fintype.card ι - s : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
        ∀ p' : ι → unitInterval, ∑ i, (p' i : ℝ) = S →
          (binomial (Fintype.card ι - s)
            ⟨S / ((Fintype.card ι - s : ℕ) : ℝ), hr⟩).real (Iic k) ≤
            (poissonBinomialMeasure p').real (Iic k) := by
  classical
  let n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hι
  have hk1_le : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hSn : S ≤ n := hSk.le.trans hk1_le
  obtain ⟨p, hp_sum, hp_min, hp_const⟩ :=
    exists_poissonBinomial_minimizer_interior_const hι k hS0.le hSn
  have hr0_mem : S / n ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hS0.le hn_pos.le, (div_le_one hn_pos).mpr hSn⟩
  let r₀ : unitInterval := ⟨S / n, hr0_mem⟩
  let p₀ : ι → unitInterval := fun _ ↦ r₀
  have hp₀_sum : ∑ i, (p₀ i : ℝ) = S := by
    simp only [p₀, r₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_pos.ne'
  have hp_lt : (poissonBinomialMeasure p).real (Iic k) < 1 := by
    have hmin₀ := hp_min p₀ hp₀_sum
    have hconst₀ : poissonBinomialMeasure p₀ = binomial n r₀ := poissonBinomialMeasure_const r₀
    rw [hconst₀] at hmin₀
    exact hmin₀.trans_lt (binomial_real_Iic_lt_one hk (div_pos hS0 hn_pos))
  let A : Finset ι := Finset.univ.filter (fun l ↦ p l = 1)
  let Z : Finset ι := Finset.univ.filter (fun l ↦ p l = 0)
  let M : Finset ι := Finset.univ.filter (fun l ↦ (p l : ℝ) ∈ Ioo (0 : ℝ) 1)
  have hpart : ∀ l : ι, l ∈ A ∨ l ∈ Z ∨ l ∈ M := by
    intro l
    have hl := (p l).property
    simp only [A, Z, M, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
    rcases eq_or_lt_of_le hl.1 with h0 | h0
    · exact Or.inr (Or.inl (Subtype.ext h0.symm))
    · rcases eq_or_lt_of_le hl.2 with h1 | h1
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
  have hdisjAM : Disjoint A M := Finset.disjoint_left.mpr fun l hlA hlM ↦ by
    simp only [A, M, Finset.mem_filter, mem_Ioo] at hlA hlM
    have : (p l : ℝ) = 1 := congrArg Subtype.val hlA.2
    linarith
  have hdisjAZ : Disjoint A Z := Finset.disjoint_left.mpr fun l hlA hlZ ↦ by
    simp only [A, Z, Finset.mem_filter] at hlA hlZ
    have h1 : (p l : ℝ) = 1 := congrArg Subtype.val hlA.2
    have h0 : (p l : ℝ) = 0 := congrArg Subtype.val hlZ.2
    linarith
  have hdisjMZ : Disjoint M Z := Finset.disjoint_left.mpr fun l hlM hlZ ↦ by
    simp only [M, Z, Finset.mem_filter, mem_Ioo] at hlM hlZ
    have h0 : (p l : ℝ) = 0 := congrArg Subtype.val hlZ.2
    linarith
  have hA_sum : ∑ l ∈ A, (p l : ℝ) = (A.card : ℝ) := by
    calc ∑ l ∈ A, (p l : ℝ) = ∑ _ ∈ A, (1 : ℝ) :=
          Finset.sum_congr rfl fun l hl ↦ congrArg Subtype.val (Finset.mem_filter.mp hl).2
      _ = (A.card : ℝ) := by simp
  have hA_le : A.card ≤ k := by
    have hsum_A : (A.card : ℝ) ≤ ∑ l, (p l : ℝ) := by
      rw [← hA_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        fun l _ _ ↦ (p l).property.1
    have hA_lt : (A.card : ℝ) < (k : ℝ) + 1 := by linarith
    have hA_lt' : A.card < k + 1 := by exact_mod_cast hA_lt
    omega
  have hk_lt_AM : k < A.card + M.card := by
    by_contra hnot
    push Not at hnot
    have hnz : (Finset.univ.filter (fun l ↦ p l ≠ 0)).card ≤ k := by
      have hsub : Finset.univ.filter (fun l ↦ p l ≠ 0) ⊆ A ∪ M := by
        intro l hl
        have hne : p l ≠ 0 := (Finset.mem_filter.mp hl).2
        rcases hpart l with hA | hZ | hM
        · exact Finset.mem_union_left M hA
        · exact absurd (Finset.mem_filter.mp hZ).2 hne
        · exact Finset.mem_union_right A hM
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A M).trans hnot)
    have h1 := poissonBinomialMeasure_real_Iic_eq_one_of_upper_le p hnz
    linarith
  have hM_pos : 0 < M.card := by omega
  obtain ⟨j, hjM⟩ := Finset.card_pos.mp hM_pos
  set r : unitInterval := p j
  have hr_mem : (r : ℝ) ∈ Ioo (0 : ℝ) 1 := (Finset.mem_filter.mp hjM).2
  have hpM : ∀ l ∈ M, p l = r := fun l hlM ↦
    hp_const l j (Finset.mem_filter.mp hlM).2 hr_mem
  have huniv_eq : Finset.univ = A ∪ M ∪ Z := by
    ext l; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    rcases hpart l with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsum_decomp : S = (A.card : ℝ) + (M.card : ℝ) * (r : ℝ) := by
    have hsum_u : ∑ l, (p l : ℝ) = ∑ l ∈ A ∪ M ∪ Z, (p l : ℝ) :=
      Finset.sum_congr huniv_eq fun _ _ ↦ rfl
    rw [← hp_sum, hsum_u,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAZ, hdisjMZ⟩),
      Finset.sum_union hdisjAM]
    have hM_sum : ∑ l ∈ M, (p l : ℝ) = (M.card : ℝ) * (r : ℝ) := by
      rw [Finset.sum_congr rfl fun l hl ↦ congrArg Subtype.val (hpM l hl)]
      simp [nsmul_eq_mul]
    have hZ_sum : ∑ l ∈ Z, (p l : ℝ) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ congrArg Subtype.val (Finset.mem_filter.mp hl).2
    rw [hA_sum, hM_sum, hZ_sum, add_zero]
  have hA_empty : A = ∅ := by
    by_contra hAne
    obtain ⟨i, hiA⟩ := Finset.ne_empty_iff_nonempty.mp hAne
    have hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdisjAM hiA (heq ▸ hjM)
    let ι' := {l : ι // l ≠ i ∧ l ≠ j}
    let pRem : ι' → unitInterval := fun l ↦ p l.val
    let A' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ A.erase i)
    let M' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ M.erase j)
    let Z' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ Z)
    have hAM' : Disjoint A' M' := Finset.disjoint_left.mpr fun l hlA hlM ↦ by
      simp only [A', M', Finset.mem_filter] at hlA hlM
      exact Finset.disjoint_left.mp hdisjAM (Finset.erase_subset _ _ hlA.2)
        (Finset.erase_subset _ _ hlM.2)
    have hAZ' : Disjoint A' Z' := Finset.disjoint_left.mpr fun l hlA hlZ ↦ by
      simp only [A', Z', Finset.mem_filter] at hlA hlZ
      exact Finset.disjoint_left.mp hdisjAZ (Finset.erase_subset _ _ hlA.2) hlZ.2
    have hMZ' : Disjoint M' Z' := Finset.disjoint_left.mpr fun l hlM hlZ ↦ by
      simp only [M', Z', Finset.mem_filter] at hlM hlZ
      exact Finset.disjoint_left.mp hdisjMZ (Finset.erase_subset _ _ hlM.2) hlZ.2
    have huniv' : Finset.univ = A' ∪ M' ∪ Z' := by
      ext l
      simp only [A', M', Z', Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, true_and, true_iff]
      rcases hpart l.val with h | h | h
      · exact Or.inl (Or.inl ⟨l.property.1, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨l.property.2, h⟩)
    have hA'_card : A'.card = A.card - 1 := by
      rw [← Finset.card_image_of_injective A' Subtype.val_injective]
      have himg : A'.image Subtype.val = A.erase i := by
        ext x
        simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨_, hl, rfl⟩
          exact hl
        · rintro ⟨h1, h2⟩
          exact ⟨⟨x, h1, fun heq ↦ Finset.disjoint_left.mp hdisjAM h2 (heq ▸ hjM)⟩,
            ⟨h1, h2⟩, rfl⟩
      rw [himg, Finset.card_erase_of_mem hiA]
    have hM'_card : M'.card = M.card - 1 := by
      rw [← Finset.card_image_of_injective M' Subtype.val_injective]
      have himg : M'.image Subtype.val = M.erase j := by
        ext x
        simp only [M', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨_, hl, rfl⟩
          exact hl
        · rintro ⟨h1, h2⟩
          exact ⟨⟨x, fun heq ↦ Finset.disjoint_left.mp hdisjAM (heq ▸ hiA) h2, h1⟩,
            ⟨h1, h2⟩, rfl⟩
      rw [himg, Finset.card_erase_of_mem hjM]
    have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨i, hiA⟩
    have hkA' : A'.card < k := by omega
    have hkM' : k < A'.card + M'.card + 2 := by omega
    have hmean' : ((M'.card + 1 : ℕ) : ℝ) * (r : ℝ) < ((k - A'.card : ℕ) : ℝ) := by
      have hM_eq : M'.card + 1 = M.card := by omega
      have hk_sub : k - A'.card = k + 1 - A.card := by omega
      rw [hM_eq, hk_sub, Nat.cast_sub (by omega)]
      push_cast
      linarith
    have hdiff_neg : (poissonBinomialMeasure pRem).real {k} -
        (if 0 < k then (poissonBinomialMeasure pRem).real {k - 1} else 0) < 0 :=
      poissonBinomial_three_part_diff_neg A' M' Z' hAM' hAZ' hMZ' huniv' pRem r
        hr_mem.1 hr_mem.2
        (fun l hl ↦ (Finset.mem_filter.mp (Finset.erase_subset _ _ (Finset.mem_filter.mp hl).2)).2)
        (fun l hl ↦ hpM l.val (Finset.erase_subset _ _ (Finset.mem_filter.mp hl).2))
        (fun l hl ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hl).2).2)
        hkA' hkM' hmean'
    set δ : ℝ := (1 - (r : ℝ)) / 2 with hδ
    have h1m_mem : 1 - δ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hr_mem.1, hr_mem.2, hδ], by linarith [hr_mem.2, hδ]⟩
    have hrp_mem : (r : ℝ) + δ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hr_mem.1, hr_mem.2, hδ], by linarith [hr_mem.2, hδ]⟩
    let p' : ι → unitInterval := fun l ↦
      if l = i then ⟨1 - δ, h1m_mem⟩ else if l = j then ⟨(r : ℝ) + δ, hrp_mem⟩ else p l
    have hpi : (p i : ℝ) = 1 := congrArg Subtype.val (Finset.mem_filter.mp hiA).2
    have hpj : (p j : ℝ) = (r : ℝ) := rfl
    have hpi' : (p' i : ℝ) = 1 - δ := by simp [p']
    have hpj' : (p' j : ℝ) = (r : ℝ) + δ := by simp [p', hij.symm]
    have hpair := poissonBinomial_real_Iic_two_coord_diff k hij (p := p) (p' := p')
      (by rw [hpi', hpj', hpi, hpj]; ring)
      (fun l hli hlj ↦ by simp [p', hli, hlj])
    have hprod_gt : 0 < (p' i : ℝ) * (p' j : ℝ) - (p i : ℝ) * (p j : ℝ) := by
      have hsq : (p' i : ℝ) * (p' j : ℝ) - (p i : ℝ) * (p j : ℝ) = ((1 - (r : ℝ)) / 2) ^ 2 := by
        rw [hpi', hpj', hpi, hpj]; dsimp [δ]; ring
      rw [hsq]
      exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hr_mem.2.ne') (by norm_num))
    have hlt_pb : (poissonBinomialMeasure p').real (Iic k) <
        (poissonBinomialMeasure p).real (Iic k) := by
      linarith [hpair.1, mul_neg_of_pos_of_neg hprod_gt hdiff_neg]
    exact not_lt_of_ge (hp_min p' (hpair.2.trans hp_sum)) hlt_pb
  have hZc_eq : Zᶜ = M := by
    ext l
    simp only [Finset.mem_compl]
    constructor
    · intro hlZ
      rcases hpart l with hA | hZ | hM
      · exact absurd hA (by simp [hA_empty])
      · exact absurd hZ hlZ
      · exact hM
    · intro hlM hlZ
      exact Finset.disjoint_left.mp hdisjMZ hlM hlZ
  have hM_card : M.card = n - Z.card := by
    rw [← hZc_eq, Finset.card_compl]
  have hA_card0 : A.card = 0 := by simp [hA_empty]
  have hZ_le : Z.card ≤ n - k - 1 := by omega
  have hr_eq : (r : ℝ) = S / ((n - Z.card : ℕ) : ℝ) := by
    rw [hA_card0, Nat.cast_zero, zero_add, hM_card] at hsum_decomp
    have hm_ne : ((n - Z.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]
    linarith
  have hr_mem' : S / ((n - Z.card : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 := hr_eq ▸ hr_mem
  have hr_Icc : S / ((n - Z.card : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hr_mem'.1.le, hr_mem'.2.le⟩
  have hp_two : p = fun l ↦ if l ∈ Z then 0 else r := by
    funext l
    by_cases hlZ : l ∈ Z
    · simp [hlZ, (Finset.mem_filter.mp hlZ).2]
    · simp [hlZ, hpM l (hZc_eq ▸ Finset.mem_compl.mpr hlZ)]
  have hmeas_eq : poissonBinomialMeasure p =
      binomial (n - Z.card) ⟨S / ((n - Z.card : ℕ) : ℝ), hr_Icc⟩ := by
    have hr_sub : r = ⟨S / ((n - Z.card : ℕ) : ℝ), hr_Icc⟩ := Subtype.ext hr_eq
    rw [hp_two, poissonBinomial_two_point_eq_binomial Z r, hr_sub]
  refine ⟨Z.card, hZ_le, hr_Icc, hr_mem', fun p' hp'_sum ↦ ?_⟩
  rw [← hmeas_eq]
  exact hp_min p' hp'_sum

end ProbabilityTheory
