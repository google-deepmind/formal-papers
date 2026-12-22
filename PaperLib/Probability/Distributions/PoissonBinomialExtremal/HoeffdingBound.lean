module

public import PaperLib.Probability.Distributions.PoissonBinomialExtremal.TwoPointMinimizer

/-!
# Hoeffding's Extremal Cumulative Distribution Bounds for Poisson–Binomial Laws

For independent Bernoulli trials with heterogeneous success probabilities `p : ι → unitInterval`
and fixed total mean `S = ∑ i, (p i : ℝ)`, Hoeffding (1956, Theorem 2) determined the sharp lower
bound on the lower-tail probability `(poissonBinomialMeasure p).real (Set.Iic k)` for every
threshold `k < Fintype.card ι`:

1. **Lower-mean regime (`(k : ℝ) ≤ S - 1`)**: the minimum lower-tail probability is `0`, attained by
   setting `k + 1` trial probabilities to `1` and distributing `S - (k + 1)` uniformly across
   the remaining trials.
2. **Upper-mean regime (`S < (k : ℝ) + 1`)**: the minimum lower-tail probability equals the minimum
   of `Bin(n - s, S / (n - s)).real (Set.Iic k) = 1 - I_{S / (n - s)}(k + 1, n - k - s)` over
   `0 ≤ s ≤ n - k - 1`, and every candidate value is attained by assigning `0` to `s` trials and
   `S / (n - s)` to the remaining `n - s` trials.
3. **Sub-threshold mean (`S ≤ (k : ℝ)`)**: the homogeneous i.i.d. binomial law (`s = 0`) minimizes
   `(poissonBinomialMeasure p).real (Set.Iic k)` among all Poisson–binomial laws with mean `S`.

## Main declarations

- `ProbabilityTheory.binomial_real_Iic_le_poissonBinomial_real_Iic` and
  `ProbabilityTheory.one_sub_regularizedIncompleteBeta_le_poissonBinomial_real_Iic`: Hoeffding's
  i.i.d. extremal lower bound when `∑ i, (p i : ℝ) ≤ (k : ℝ)`.
- `ProbabilityTheory.exists_le_poissonBinomial_real_Iic_of_lt_succ`,
  `ProbabilityTheory.le_poissonBinomial_real_Iic_of_lt_succ`, and
  `ProbabilityTheory.le_poissonBinomial_real_Iic_regularizedIncompleteBeta`: Hoeffding's sharp
  two-point extremal lower bound when `∑ i, (p i : ℝ) < (k : ℝ) + 1`.
- `ProbabilityTheory.exists_poissonBinomial_real_Iic_eq_zero`,
  `ProbabilityTheory.exists_poissonBinomial_real_Iic_eq_binomial`, and
  `ProbabilityTheory.exists_poissonBinomial_real_Iic_eq_regularizedIncompleteBeta`: exact
  achievability of the extremal bounds across all regimes.
- `ProbabilityTheory.iIndepFun.le_prob_sum_le_regularizedIncompleteBeta`: independent Bernoulli
  random-variable sum bridge to Hoeffding's regularized incomplete beta lower bound.
- `ProbabilityTheory.poissonBinomial_two_Iic_zero_extremal` and
  `ProbabilityTheory.poissonBinomial_two_Iic_one_extremal`: concrete `n = 2` sharpness witnesses.

## References

* W. Hoeffding, "On the Distribution of the Number of Successes in Independent Trials",
  *The Annals of Mathematical Statistics* 27 (1956), 713–721, Theorem 2.
* Jean-Daniel Bancal, Pavel Sekatski, *Simple Buehler-optimal confidence intervals on the
  average success probability of independent Bernoulli trials*, arXiv:2212.12558v1 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Private helpers for continuity and `S ≤ k` i.i.d. reduction -/

section Helpers

private lemma continuous_poissonBinomial_real_Iic (n k : ℕ) :
    Continuous (fun q : Fin n → unitInterval ↦ (poissonBinomialMeasure q).real (Iic k)) := by
  classical
  have hfun : (fun q : Fin n → unitInterval ↦ (poissonBinomialMeasure q).real (Iic k)) =
      fun q ↦ ∑ s ∈ Finset.univ with s.card ≤ k, (poissonBinomialWeight q s : ℝ) := by
    ext q
    exact poissonBinomialMeasure_real_Iic q k
  rw [hfun]
  simp only [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  fun_prop

private lemma binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta {m k : ℕ} (hkm : k < m)
    (r : unitInterval) :
    (binomial m r).real (Iic k) =
      1 - regularizedIncompleteBeta ((k : ℝ) + 1) ((m : ℝ) - k) (r : ℝ) := by
  rw [binomial_real_Iic, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hkm))]
  have hmk : (0 : ℝ) < (m : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  rw [regularizedIncompleteBeta_symm hmk (by positivity : (0 : ℝ) < (k : ℝ) + 1) (1 - (r : ℝ)),
    sub_sub_cancel]

private lemma poissonBinomial_two_point_iid_le_of_lt {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι)
    {p : ι → unitInterval} {S : ℝ} (hp_sum : ∑ i, (p i : ℝ) = S)
    (hS0 : 0 < S) (hSk : S < (k : ℝ)) :
    let n := Fintype.card ι
    have hr : S / n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hS0.le (Nat.cast_nonneg n),
        (div_le_one (Nat.cast_pos.mpr hι)).mpr (hSk.le.trans (by exact_mod_cast hk.le))⟩
    (binomial n ⟨S / n, hr⟩).real (Iic k) ≤ (poissonBinomialMeasure p).real (Iic k) := by
  classical
  intro n hr
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let p₀ : Fin n → unitInterval := p ∘ e.symm
  have hp₀_sum : ∑ l, (p₀ l : ℝ) = S := by
    rw [Fintype.sum_equiv e.symm (fun l ↦ (p₀ l : ℝ)) (fun i ↦ (p i : ℝ)) fun _ ↦ rfl]
    exact hp_sum
  have hmeas₀ : poissonBinomialMeasure p₀ = poissonBinomialMeasure p := by
    apply measure_eq_of_pgf_eqOn
    intro z _
    rw [pgf_poissonBinomialMeasure, pgf_poissonBinomialMeasure]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  rw [← hmeas₀]
  obtain ⟨q, hq_sum, hq_min, hq_const⟩ :=
    exists_poissonBinomial_minimizer_interior_const (ι := Fin n) (by simpa using hι) k
      hS0.le (by simpa using (hSk.le.trans (by exact_mod_cast hk.le)))
  have hq_min_p₀ := hq_min p₀ hp₀_sum
  have hq_lt : (poissonBinomialMeasure q).real (Iic k) < 1 := by
    let pUnif : Fin n → unitInterval := fun _ ↦ ⟨S / n, hr⟩
    have hUnif_sum : ∑ l, (pUnif l : ℝ) = S := by
      simp only [pUnif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hι).ne'
    have hle := hq_min pUnif hUnif_sum
    have hconst : poissonBinomialMeasure pUnif = binomial n ⟨S / n, hr⟩ := by
      change poissonBinomialMeasure (fun _ : Fin n ↦ ⟨S / n, hr⟩) = binomial n ⟨S / n, hr⟩
      rw [poissonBinomialMeasure_const, Fintype.card_fin]
    rw [hconst] at hle
    have hk_pos : 0 < (k : ℝ) := hS0.trans hSk
    have hdisj : Disjoint (Iic k) ({n} : Set ℕ) :=
      Set.disjoint_singleton_right.mpr (by simp only [mem_Iic]; omega)
    have hunion : (binomial n ⟨S / n, hr⟩).real (Iic k ∪ {n}) ≤ 1 := measureReal_le_one
    rw [measureReal_union hdisj .of_discrete, binomial_real_singleton] at hunion
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hunion
    have hpos : 0 < (S / n) ^ n := pow_pos (div_pos hS0 (Nat.cast_pos.mpr hι)) n
    linarith
  let A : Finset (Fin n) := Finset.univ.filter (fun l ↦ q l = 1)
  let Z : Finset (Fin n) := Finset.univ.filter (fun l ↦ q l = 0)
  let M : Finset (Fin n) := Finset.univ.filter (fun l ↦ (q l : ℝ) ∈ Ioo (0 : ℝ) 1)
  have hpart : ∀ l : Fin n, l ∈ A ∨ l ∈ Z ∨ l ∈ M := by
    intro l
    have hl := (q l).property
    simp only [A, Z, M, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
    rcases eq_or_lt_of_le hl.1 with h0 | h0
    · exact Or.inr (Or.inl (Subtype.ext h0.symm))
    · rcases eq_or_lt_of_le hl.2 with h1 | h1
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
  have hk_lt_AM : k < A.card + M.card := by
    by_contra hnot
    push Not at hnot
    have hnz : (Finset.univ.filter (fun l ↦ q l ≠ 0)).card ≤ k := by
      have hsub : Finset.univ.filter (fun l ↦ q l ≠ 0) ⊆ A ∪ M := by
        intro l hl
        have hne : q l ≠ 0 := (Finset.mem_filter.mp hl).2
        rcases hpart l with hA | hZ | hM
        · exact Finset.mem_union_left M hA
        · exact absurd (Finset.mem_filter.mp hZ).2 hne
        · exact Finset.mem_union_right A hM
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A M).trans hnot)
    have h1 := poissonBinomialMeasure_real_Iic_eq_one_of_upper_le q hnz
    linarith
  have hA_le : A.card ≤ k := by
    have hA_sum : (A.card : ℝ) ≤ ∑ l, (q l : ℝ) := by
      have h1 : (A.card : ℝ) = ∑ l ∈ A, (q l : ℝ) := by
        calc (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) := by simp
          _ = ∑ l ∈ A, (q l : ℝ) :=
            Finset.sum_congr rfl fun l hl ↦ (congrArg Subtype.val (Finset.mem_filter.mp hl).2).symm
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        fun l _ _ ↦ (q l).property.1
    have hlt : A.card < k + 1 := by exact_mod_cast (show (A.card : ℝ) < (k : ℝ) + 1 by linarith)
    omega
  have hM_pos : 0 < M.card := by omega
  obtain ⟨j, hjM⟩ := Finset.card_pos.mp hM_pos
  set r : unitInterval := q j
  have hr_mem : (r : ℝ) ∈ Ioo (0 : ℝ) 1 := (Finset.mem_filter.mp hjM).2
  have hqM : ∀ l ∈ M, q l = r := fun l hlM ↦
    hq_const l j (Finset.mem_filter.mp hlM).2 hr_mem
  have hZ_empty : Z = ∅ := by
    by_contra hZne
    obtain ⟨i, hiZ⟩ := Finset.ne_empty_iff_nonempty.mp hZne
    have hij : i ≠ j := fun heq ↦ by
      have h0 : (q i : ℝ) = 0 := congrArg Subtype.val (Finset.mem_filter.mp hiZ).2
      linarith [hr_mem.1, congrArg Subtype.val (congrArg q heq)]
    let ι' := {l : Fin n // l ≠ i ∧ l ≠ j}
    let qRem : ι' → unitInterval := fun l ↦ q l.val
    let A' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ A)
    let M' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ M.erase j)
    let Z' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ Z.erase i)
    have hdisjAM : Disjoint A M := Finset.disjoint_left.mpr fun l hlA hlM ↦ by
      have h1 : (q l : ℝ) = 1 := congrArg Subtype.val (Finset.mem_filter.mp hlA).2
      have hm := (Finset.mem_filter.mp hlM).2
      linarith [hm.2]
    have hdisjAZ : Disjoint A Z := Finset.disjoint_left.mpr fun l hlA hlZ ↦ by
      have h1 : (q l : ℝ) = 1 := congrArg Subtype.val (Finset.mem_filter.mp hlA).2
      have h0 : (q l : ℝ) = 0 := congrArg Subtype.val (Finset.mem_filter.mp hlZ).2
      linarith
    have hdisjMZ : Disjoint M Z := Finset.disjoint_left.mpr fun l hlM hlZ ↦ by
      have hm := (Finset.mem_filter.mp hlM).2
      have h0 : (q l : ℝ) = 0 := congrArg Subtype.val (Finset.mem_filter.mp hlZ).2
      linarith [hm.1]
    have hAM' : Disjoint A' M' := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [A', M', Finset.mem_filter] at h1 h2
      exact Finset.disjoint_left.mp hdisjAM h1.2 (Finset.erase_subset _ _ h2.2)
    have hAZ' : Disjoint A' Z' := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [A', Z', Finset.mem_filter] at h1 h2
      exact Finset.disjoint_left.mp hdisjAZ h1.2 (Finset.erase_subset _ _ h2.2)
    have hMZ' : Disjoint M' Z' := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [M', Z', Finset.mem_filter] at h1 h2
      exact Finset.disjoint_left.mp hdisjMZ (Finset.erase_subset _ _ h1.2)
        (Finset.erase_subset _ _ h2.2)
    have huniv' : Finset.univ = A' ∪ M' ∪ Z' := by
      ext l
      simp only [A', M', Z', Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, true_and, true_iff]
      rcases hpart l.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨l.property.1, h⟩
      · exact Or.inl (Or.inr ⟨l.property.2, h⟩)
    have hA'_card : A'.card = A.card := by
      rw [← Finset.card_image_of_injective A' Subtype.val_injective]
      have himg : A'.image Subtype.val = A := by
        ext x
        simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hx, rfl⟩
          exact hx
        · intro hx
          exact ⟨⟨x, fun heq ↦ Finset.disjoint_left.mp hdisjAZ hx (heq ▸ hiZ),
            fun heq ↦ Finset.disjoint_left.mp hdisjAM hx (heq ▸ hjM)⟩, hx, rfl⟩
      rw [himg]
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
          exact ⟨⟨x, fun heq ↦ Finset.disjoint_left.mp hdisjMZ h2 (heq ▸ hiZ), h1⟩,
            ⟨h1, h2⟩, rfl⟩
      rw [himg, Finset.card_erase_of_mem hjM]
    have huniv_eq : Finset.univ = A ∪ M ∪ Z := by
      ext l; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      rcases hpart l with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hsum_decomp : S = (A.card : ℝ) + (M.card : ℝ) * (r : ℝ) := by
      have h1 : ∑ l ∈ A, (q l : ℝ) = (A.card : ℝ) := by
        calc ∑ l ∈ A, (q l : ℝ) = ∑ _ ∈ A, (1 : ℝ) :=
              Finset.sum_congr rfl fun l hl ↦ congrArg Subtype.val (Finset.mem_filter.mp hl).2
          _ = (A.card : ℝ) := by simp
      have h2 : ∑ l ∈ M, (q l : ℝ) = (M.card : ℝ) * (r : ℝ) := by
        rw [Finset.sum_congr rfl fun l hl ↦ congrArg Subtype.val (hqM l hl)]
        simp [nsmul_eq_mul]
      have h3 : ∑ l ∈ Z, (q l : ℝ) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ congrArg Subtype.val (Finset.mem_filter.mp hl).2
      have hsum_u : ∑ l, (q l : ℝ) = ∑ l ∈ A ∪ M ∪ Z, (q l : ℝ) :=
        Finset.sum_congr huniv_eq fun _ _ ↦ rfl
      rw [← hq_sum, hsum_u,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAZ, hdisjMZ⟩),
        Finset.sum_union hdisjAM, h1, h2, h3, add_zero]
    have hmean' : ((M'.card + 1 : ℕ) : ℝ) * (r : ℝ) < ((k - A'.card : ℕ) : ℝ) := by
      have hM_eq : M'.card + 1 = M.card := by omega
      rw [hM_eq, hA'_card, Nat.cast_sub hA_le]
      linarith
    have hA_lt_k : A'.card < k := by
      by_contra hnot
      have hAk : A.card = k := by omega
      have hAkR : (A.card : ℝ) = k := by exact_mod_cast hAk
      have hM0 : (M.card : ℝ) * (r : ℝ) < 0 := by linarith [hsum_decomp, hSk, hAkR]
      exact absurd hM0 (not_lt.mpr (mul_nonneg (Nat.cast_nonneg _) hr_mem.1.le))
    have hkM' : k < A'.card + M'.card + 2 := by omega
    have hdiff_neg : (poissonBinomialMeasure qRem).real {k} -
        (if 0 < k then (poissonBinomialMeasure qRem).real {k - 1} else 0) < 0 := by
      have h1 : ∀ l ∈ A', qRem l = 1 :=
        fun l hl ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hl).2).2
      have h2 : ∀ l ∈ M', qRem l = r :=
        fun l hl ↦ hqM l.val (Finset.erase_subset _ _ (Finset.mem_filter.mp hl).2)
      have h3 : ∀ l ∈ Z', qRem l = 0 :=
        fun l hl ↦ (Finset.mem_filter.mp (Finset.erase_subset _ _ (Finset.mem_filter.mp hl).2)).2
      let d₀ := k - A'.card
      have hd₀_pos : 1 ≤ d₀ := by omega
      have hd₀_le : d₀ ≤ M'.card + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < k) h),
        poissonBinomial_real_singleton_three_part A' M' Z' hAM' hAZ' hMZ' huniv' qRem r
          h1 h2 h3 k,
        poissonBinomial_real_singleton_three_part A' M' Z' hAM' hAZ' hMZ' huniv' qRem r
          h1 h2 h3 (k - 1)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : A'.card ≤ k) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : A'.card ≤ k - 1) h)]
      let d₁ := d₀ - 1
      have hd₀_eq : d₀ = d₁ + 1 := by omega
      have hsub1 : k - 1 - A'.card = d₁ := by omega
      rcases eq_or_lt_of_le hd₀_le with hd₀_top | hd₀_lt
      · have hchoose0 : M'.card.choose (k - A'.card) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [hchoose0, Nat.cast_zero, zero_mul, zero_mul, zero_sub, neg_lt_zero, hsub1]
        have hd1_eq : d₁ = M'.card := by omega
        rw [hd1_eq, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        exact pow_pos hr_mem.1 _
      · have hsub_M : M'.card - d₁ = (M'.card - d₀) + 1 := by omega
        change (M'.card.choose d₀ : ℝ) * (r : ℝ) ^ d₀ * (1 - (r : ℝ)) ^ (M'.card - d₀) -
            (M'.card.choose (k - 1 - A'.card) : ℝ) * (r : ℝ) ^ (k - 1 - A'.card) *
              (1 - (r : ℝ)) ^ (M'.card - (k - 1 - A'.card)) < 0
        rw [hsub1, hsub_M, pow_succ (1 - (r : ℝ)) (M'.card - d₀)]
        conv_lhs => rw [hd₀_eq, pow_succ (r : ℝ) d₁]
        have hchoose : (M'.card.choose (d₁ + 1) : ℝ) * ((d₁ : ℝ) + 1) =
            (M'.card.choose d₁ : ℝ) * ((M'.card : ℝ) - (d₁ : ℝ)) := by
          have hnat := Nat.choose_succ_right_eq M'.card d₁
          have hcast : ((M'.card.choose (d₁ + 1) * (d₁ + 1) : ℕ) : ℝ) =
              ((M'.card.choose d₁ * (M'.card - d₁) : ℕ) : ℝ) := congrArg Nat.cast hnat
          have hsubM : ((M'.card - d₁ : ℕ) : ℝ) = (M'.card : ℝ) - (d₁ : ℝ) :=
            Nat.cast_sub (by omega)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsubM] at hcast
          exact hcast
        have hinner : (M'.card.choose (d₁ + 1) : ℝ) * (r : ℝ) -
            (M'.card.choose d₁ : ℝ) * (1 - (r : ℝ)) =
            ((M'.card.choose d₁ : ℝ) / ((d₁ : ℝ) + 1)) *
              (((M'.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1)) := by
          have hd1_ne : (d₁ : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hd1_ne]
          linear_combination (r : ℝ) * hchoose
        have hfactor :
            (M'.card.choose (d₁ + 1) : ℝ) * ((r : ℝ) ^ d₁ * (r : ℝ)) *
                (1 - (r : ℝ)) ^ (M'.card - (d₁ + 1)) -
              (M'.card.choose d₁ : ℝ) * (r : ℝ) ^ d₁ *
                ((1 - (r : ℝ)) ^ (M'.card - (d₁ + 1)) * (1 - (r : ℝ))) =
            ((r : ℝ) ^ d₁ * (1 - (r : ℝ)) ^ (M'.card - (d₁ + 1))) *
              (((M'.card.choose d₁ : ℝ) / ((d₁ : ℝ) + 1)) *
                (((M'.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1))) := by
          rw [← hinner]
          ring
        rw [hfactor]
        have hc_pos : 0 < (M'.card.choose d₁ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        have hpref_pos : 0 < (r : ℝ) ^ d₁ * (1 - (r : ℝ)) ^ (M'.card - (d₁ + 1)) :=
          mul_pos (pow_pos hr_mem.1 _) (pow_pos (sub_pos.mpr hr_mem.2) _)
        have hmean'' : ((M'.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1) < 0 := by
          have hkeq : k - A'.card = d₁ + 1 := by omega
          rw [hkeq] at hmean'
          push_cast at hmean'
          linarith
        exact mul_neg_of_pos_of_neg hpref_pos
          (mul_neg_of_pos_of_neg (div_pos hc_pos (by positivity)) hmean'')
    have hmid_mem : (r : ℝ) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
    let q' : Fin n → unitInterval := fun l ↦
      if l = i ∨ l = j then ⟨(r : ℝ) / 2, hmid_mem⟩ else q l
    have hqi : (q i : ℝ) = 0 := congrArg Subtype.val (Finset.mem_filter.mp hiZ).2
    have hqj : (q j : ℝ) = (r : ℝ) := rfl
    have hqi' : (q' i : ℝ) = (r : ℝ) / 2 := by simp [q']
    have hqj' : (q' j : ℝ) = (r : ℝ) / 2 := by simp [q']
    have hpair := poissonBinomial_real_Iic_two_coord_diff k hij (p := q) (p' := q')
      (by rw [hqi', hqj', hqi, hqj]; ring)
      (fun l hli hlj ↦ by simp [q', hli, hlj])
    have hprod_gt : 0 < (q' i : ℝ) * (q' j : ℝ) - (q i : ℝ) * (q j : ℝ) := by
      have hsq : (q' i : ℝ) * (q' j : ℝ) - (q i : ℝ) * (q j : ℝ) = ((r : ℝ) / 2) ^ 2 := by
        rw [hqi', hqj', hqi, hqj]; ring
      rw [hsq]
      exact sq_pos_of_ne_zero (div_ne_zero hr_mem.1.ne' (by norm_num))
    have hlt_pb : (poissonBinomialMeasure q').real (Iic k) <
        (poissonBinomialMeasure q).real (Iic k) := by
      linarith [hpair.1, mul_neg_of_pos_of_neg hprod_gt hdiff_neg]
    exact not_lt_of_ge (hq_min q' (hpair.2.trans hq_sum)) hlt_pb
  have hA_empty : A = ∅ := by
    by_contra hAne
    obtain ⟨i, hiA⟩ := Finset.ne_empty_iff_nonempty.mp hAne
    have hij : i ≠ j := fun heq ↦ by
      have h1 : (q i : ℝ) = 1 := congrArg Subtype.val (Finset.mem_filter.mp hiA).2
      linarith [hr_mem.2, congrArg Subtype.val (congrArg q heq)]
    have hZ_compl : Zᶜ = A ∪ M := by
      ext l
      simp only [Finset.mem_compl, Finset.mem_union]
      constructor
      · intro hlZ
        rcases hpart l with h | h | h
        · exact Or.inl h
        · exact absurd h hlZ
        · exact Or.inr h
      · rintro (hA | hM) hlZ
        · have h1 : (q l : ℝ) = 1 := congrArg Subtype.val (Finset.mem_filter.mp hA).2
          have h0 : (q l : ℝ) = 0 := congrArg Subtype.val (Finset.mem_filter.mp hlZ).2
          linarith
        · have hm := (Finset.mem_filter.mp hM).2
          have h0 : (q l : ℝ) = 0 := congrArg Subtype.val (Finset.mem_filter.mp hlZ).2
          linarith [hm.1]
    have hdisjAM : Disjoint A M := Finset.disjoint_left.mpr fun l hlA hlM ↦ by
      have h1 : (q l : ℝ) = 1 := congrArg Subtype.val (Finset.mem_filter.mp hlA).2
      have hm := (Finset.mem_filter.mp hlM).2
      linarith [hm.2]
    have hsum_AM : S = (A.card : ℝ) + (M.card : ℝ) * (r : ℝ) := by
      have huniv_AM : Finset.univ = A ∪ M := by rw [← hZ_compl, hZ_empty]; simp
      have h1 : ∑ l ∈ A, (q l : ℝ) = (A.card : ℝ) := by
        calc ∑ l ∈ A, (q l : ℝ) = ∑ _ ∈ A, (1 : ℝ) :=
              Finset.sum_congr rfl fun l hl ↦ congrArg Subtype.val (Finset.mem_filter.mp hl).2
          _ = (A.card : ℝ) := by simp
      have h2 : ∑ l ∈ M, (q l : ℝ) = (M.card : ℝ) * (r : ℝ) := by
        rw [Finset.sum_congr rfl fun l hl ↦ congrArg Subtype.val (hqM l hl)]
        simp [nsmul_eq_mul]
      have hsum_u : ∑ l, (q l : ℝ) = ∑ l ∈ A ∪ M, (q l : ℝ) :=
        Finset.sum_congr huniv_AM fun _ _ ↦ rfl
      rw [← hq_sum, hsum_u, Finset.sum_union hdisjAM, h1, h2]
    have hk_lt_n : (A.card : ℝ) + (M.card : ℝ) * (r : ℝ) < (k : ℝ) := hsum_AM ▸ hSk
    have h_abs : (M.card : ℝ) * (r : ℝ) < ((k - A.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hA_le]; linarith
    have huniv_AM : Finset.univ = A ∪ M := by rw [← hZ_compl, hZ_empty]; simp
    have hcard_AM : A.card + M.card = n := by
      have := Finset.card_union_of_disjoint hdisjAM
      rw [← huniv_AM, Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    let ι' := {l : Fin n // l ≠ i ∧ l ≠ j}
    let qRem : ι' → unitInterval := fun l ↦ q l.val
    let A' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ A.erase i)
    let M' : Finset ι' := Finset.univ.filter (fun l ↦ l.val ∈ M.erase j)
    have hAM' : Disjoint A' M' := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [A', M', Finset.mem_filter] at h1 h2
      exact Finset.disjoint_left.mp hdisjAM (Finset.erase_subset _ _ h1.2)
        (Finset.erase_subset _ _ h2.2)
    have huniv' : Finset.univ = A' ∪ M' ∪ ∅ := by
      ext l
      simp only [A', M', Finset.union_empty, Finset.mem_univ, Finset.mem_union,
        Finset.mem_filter, Finset.mem_erase, true_and, true_iff]
      rcases hpart l.val with h | h | h
      · exact Or.inl ⟨l.property.1, h⟩
      · exact absurd h (by simp [hZ_empty])
      · exact Or.inr ⟨l.property.2, h⟩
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
    have hdiff_neg : (poissonBinomialMeasure qRem).real {k} -
        (if 0 < k then (poissonBinomialMeasure qRem).real {k - 1} else 0) < 0 := by
      have h1 : ∀ l ∈ A', qRem l = 1 :=
        fun l hl ↦ (Finset.mem_filter.mp (Finset.erase_subset _ _ (Finset.mem_filter.mp hl).2)).2
      have h2 : ∀ l ∈ M', qRem l = r :=
        fun l hl ↦ hqM l.val (Finset.erase_subset _ _ (Finset.mem_filter.mp hl).2)
      have h3 : ∀ l ∈ (∅ : Finset ι'), qRem l = 0 := fun _ hl ↦ absurd hl (Finset.notMem_empty _)
      let d₀ := k - A'.card
      have hd₀_pos : 1 ≤ d₀ := by omega
      have hd₀_le : d₀ ≤ M'.card + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < k) h),
        poissonBinomial_real_singleton_three_part A' M' ∅ hAM' (Finset.disjoint_empty_right _)
          (Finset.disjoint_empty_right _) huniv' qRem r h1 h2 h3 k,
        poissonBinomial_real_singleton_three_part A' M' ∅ hAM' (Finset.disjoint_empty_right _)
          (Finset.disjoint_empty_right _) huniv' qRem r h1 h2 h3 (k - 1)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : A'.card ≤ k) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : A'.card ≤ k - 1) h)]
      let d₁ := d₀ - 1
      have hd₀_eq : d₀ = d₁ + 1 := by omega
      have hsub1 : k - 1 - A'.card = d₁ := by omega
      rcases eq_or_lt_of_le hd₀_le with hd₀_top | hd₀_lt
      · have hchoose0 : M'.card.choose (k - A'.card) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [hchoose0, Nat.cast_zero, zero_mul, zero_mul, zero_sub, neg_lt_zero, hsub1]
        have hd1_eq : d₁ = M'.card := by omega
        rw [hd1_eq, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        exact pow_pos hr_mem.1 _
      · have hsub_M : M'.card - d₁ = (M'.card - d₀) + 1 := by omega
        change (M'.card.choose d₀ : ℝ) * (r : ℝ) ^ d₀ * (1 - (r : ℝ)) ^ (M'.card - d₀) -
            (M'.card.choose (k - 1 - A'.card) : ℝ) * (r : ℝ) ^ (k - 1 - A'.card) *
              (1 - (r : ℝ)) ^ (M'.card - (k - 1 - A'.card)) < 0
        rw [hsub1, hsub_M, pow_succ (1 - (r : ℝ)) (M'.card - d₀)]
        conv_lhs => rw [hd₀_eq, pow_succ (r : ℝ) d₁]
        have hchoose : (M'.card.choose (d₁ + 1) : ℝ) * ((d₁ : ℝ) + 1) =
            (M'.card.choose d₁ : ℝ) * ((M'.card : ℝ) - (d₁ : ℝ)) := by
          have hnat := Nat.choose_succ_right_eq M'.card d₁
          have hcast : ((M'.card.choose (d₁ + 1) * (d₁ + 1) : ℕ) : ℝ) =
              ((M'.card.choose d₁ * (M'.card - d₁) : ℕ) : ℝ) := congrArg Nat.cast hnat
          have hsubM : ((M'.card - d₁ : ℕ) : ℝ) = (M'.card : ℝ) - (d₁ : ℝ) :=
            Nat.cast_sub (by omega)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsubM] at hcast
          exact hcast
        have hinner : (M'.card.choose (d₁ + 1) : ℝ) * (r : ℝ) -
            (M'.card.choose d₁ : ℝ) * (1 - (r : ℝ)) =
            ((M'.card.choose d₁ : ℝ) / ((d₁ : ℝ) + 1)) *
              (((M'.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1)) := by
          have hd1_ne : (d₁ : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hd1_ne]
          linear_combination (r : ℝ) * hchoose
        have hfactor :
            (M'.card.choose (d₁ + 1) : ℝ) * ((r : ℝ) ^ d₁ * (r : ℝ)) *
                (1 - (r : ℝ)) ^ (M'.card - (d₁ + 1)) -
              (M'.card.choose d₁ : ℝ) * (r : ℝ) ^ d₁ *
                ((1 - (r : ℝ)) ^ (M'.card - (d₁ + 1)) * (1 - (r : ℝ))) =
            ((r : ℝ) ^ d₁ * (1 - (r : ℝ)) ^ (M'.card - (d₁ + 1))) *
              (((M'.card.choose d₁ : ℝ) / ((d₁ : ℝ) + 1)) *
                (((M'.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1))) := by
          rw [← hinner]
          ring
        rw [hfactor]
        have hc_pos : 0 < (M'.card.choose d₁ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        have hpref_pos : 0 < (r : ℝ) ^ d₁ * (1 - (r : ℝ)) ^ (M'.card - (d₁ + 1)) :=
          mul_pos (pow_pos hr_mem.1 _) (pow_pos (sub_pos.mpr hr_mem.2) _)
        have hmean'' : ((M'.card : ℝ) + 1) * (r : ℝ) - ((d₁ : ℝ) + 1) < 0 := by
          have hM_eq : M'.card + 1 = M.card := by omega
          have hk_sub : k - A'.card = k + 1 - A.card := by omega
          have hd1_eq : d₁ + 1 = d₀ := by omega
          have hlt1 : ((M'.card + 1 : ℕ) : ℝ) * (r : ℝ) < ((k - A'.card : ℕ) : ℝ) := by
            rw [hM_eq, hk_sub, Nat.cast_sub (by omega)]
            push_cast
            linarith
          have hlt2 : ((M'.card : ℝ) + 1) * (r : ℝ) < ((d₁ : ℝ) + 1) := by
            have hkeq : k - A'.card = d₁ + 1 := by omega
            rw [hkeq] at hlt1
            push_cast at hlt1
            exact hlt1
          linarith
        exact mul_neg_of_pos_of_neg hpref_pos
          (mul_neg_of_pos_of_neg (div_pos hc_pos (by positivity)) hmean'')
    set δ : ℝ := (1 - (r : ℝ)) / 2 with hδ
    have h1m_mem : 1 - δ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hr_mem.1, hr_mem.2, hδ], by linarith [hr_mem.2, hδ]⟩
    have hrp_mem : (r : ℝ) + δ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hr_mem.1, hr_mem.2, hδ], by linarith [hr_mem.2, hδ]⟩
    let q' : Fin n → unitInterval := fun l ↦
      if l = i then ⟨1 - δ, h1m_mem⟩ else if l = j then ⟨(r : ℝ) + δ, hrp_mem⟩ else q l
    have hqi : (q i : ℝ) = 1 := congrArg Subtype.val (Finset.mem_filter.mp hiA).2
    have hqj : (q j : ℝ) = (r : ℝ) := rfl
    have hqi' : (q' i : ℝ) = 1 - δ := by simp [q']
    have hqj' : (q' j : ℝ) = (r : ℝ) + δ := by simp [q', hij.symm]
    have hpair := poissonBinomial_real_Iic_two_coord_diff k hij (p := q) (p' := q')
      (by rw [hqi', hqj', hqi, hqj]; ring)
      (fun l hli hlj ↦ by simp [q', hli, hlj])
    have hprod_gt : 0 < (q' i : ℝ) * (q' j : ℝ) - (q i : ℝ) * (q j : ℝ) := by
      have hsq : (q' i : ℝ) * (q' j : ℝ) - (q i : ℝ) * (q j : ℝ) = ((1 - (r : ℝ)) / 2) ^ 2 := by
        rw [hqi', hqj', hqi, hqj]; dsimp [δ]; ring
      rw [hsq]
      exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hr_mem.2.ne') (by norm_num))
    have hlt_pb : (poissonBinomialMeasure q').real (Iic k) <
        (poissonBinomialMeasure q).real (Iic k) := by
      linarith [hpair.1, mul_neg_of_pos_of_neg hprod_gt hdiff_neg]
    exact not_lt_of_ge (hq_min q' (hpair.2.trans hq_sum)) hlt_pb
  have hM_univ : M = Finset.univ := by
    ext l; simp only [Finset.mem_univ, iff_true]
    rcases hpart l with h | h | h
    · exact absurd h (by simp [hA_empty])
    · exact absurd h (by simp [hZ_empty])
    · exact h
  have hq_const' : q = fun _ ↦ r := by
    funext l; exact hqM l (hM_univ ▸ Finset.mem_univ l)
  have hr_eq : (r : ℝ) = S / n := by
    have hsum_r : ∑ _ : Fin n, (r : ℝ) = S := by simpa [hq_const'] using hq_sum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_r
    exact eq_div_of_mul_eq (Nat.cast_pos.mpr hι).ne' (by linarith)
  have hr_sub : r = ⟨S / n, hr⟩ := Subtype.ext hr_eq
  have hmeas_q : poissonBinomialMeasure q = binomial n ⟨S / n, hr⟩ := by
    rw [hq_const', hr_sub]
    simp [Fintype.card_fin]
  rw [← hmeas_q]
  exact hq_min_p₀

end Helpers

/-! ### Hoeffding's extremal lower bounds, i.i.d. specialization, and achievability -/

/-- **Hoeffding's i.i.d. extremal inequality**: when `∑ i, (p i : ℝ) ≤ (k : ℝ)` and
`k < Fintype.card ι`, the homogeneous binomial law `Bin(Fintype.card ι, r)` with the same mean
`r = (∑ i, (p i : ℝ)) / Fintype.card ι` minimizes `(poissonBinomialMeasure p).real (Set.Iic k)`. -/
theorem binomial_real_Iic_le_poissonBinomial_real_Iic {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι)
    (p : ι → unitInterval) {r : unitInterval}
    (hr : (r : ℝ) = (∑ i, (p i : ℝ)) / Fintype.card ι)
    (hSk : ∑ i, (p i : ℝ) ≤ (k : ℝ)) :
    (binomial (Fintype.card ι) r).real (Iic k) ≤ (poissonBinomialMeasure p).real (Iic k) := by
  classical
  let n := Fintype.card ι
  set S : ℝ := ∑ i, (p i : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (p i).property.1
  rcases eq_or_lt_of_le hS0 with hS_zero | hS_pos
  · have hp0 : p = 0 := by
      funext i
      exact Subtype.ext ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ (p l).property.1).mp
        hS_zero.symm i (Finset.mem_univ i))
    have hr0 : r = 0 := Subtype.ext (by rw [hr, ← hS_zero, zero_div]; rfl)
    rw [hp0, hr0]
    have hconst : poissonBinomialMeasure (0 : ι → unitInterval) = binomial n 0 :=
      poissonBinomialMeasure_const 0
    rw [hconst]
  · let e : ι ≃ Fin n := Fintype.equivFin ι
    let p₀ : Fin n → unitInterval := p ∘ e.symm
    have hmeas₀ : poissonBinomialMeasure p₀ = poissonBinomialMeasure p := by
      apply measure_eq_of_pgf_eqOn
      intro z _
      rw [pgf_poissonBinomialMeasure, pgf_poissonBinomialMeasure]
      exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
    rw [← hmeas₀]
    let c : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h1.congr fun m ↦ ?_
        dsimp
        push_cast
        ring
      have hsub : Tendsto (fun m : ℕ ↦ 1 - (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      simpa [c, sub_zero] using hsub
    have hc_mem : ∀ m : ℕ, c m ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      exact ⟨by dsimp [c]; rw [sub_pos, div_lt_one hm_pos]; linarith,
        by dsimp [c]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]⟩
    let pm : ℕ → Fin n → unitInterval := fun m l ↦
      ⟨c m * (p₀ l : ℝ), ⟨mul_nonneg (hc_mem m).1.le (p₀ l).property.1,
        (mul_le_of_le_one_left (p₀ l).property.1 (hc_mem m).2.le).trans (p₀ l).property.2⟩⟩
    let rm : ℕ → unitInterval := fun m ↦
      ⟨(c m * S) / n, ⟨div_nonneg (mul_nonneg (hc_mem m).1.le hS0) (Nat.cast_nonneg n),
        (div_le_one (Nat.cast_pos.mpr hι)).mpr ((mul_le_of_le_one_left hS0 (hc_mem m).2.le).trans
          (hSk.trans (by exact_mod_cast hk.le)))⟩⟩
    have hle_seq : ∀ m : ℕ,
        (binomial n (rm m)).real (Iic k) ≤ (poissonBinomialMeasure (pm m)).real (Iic k) := by
      intro m
      have hsum_pm : ∑ l, (pm m l : ℝ) = c m * S := by
        have hp₀_sum : ∑ l, (p₀ l : ℝ) = S := by
          rw [Fintype.sum_equiv e.symm (fun l ↦ (p₀ l : ℝ)) (fun i ↦ (p i : ℝ)) fun _ ↦ rfl]
        simp only [pm, ← Finset.mul_sum, hp₀_sum]
      simpa [Fintype.card_fin] using
        poissonBinomial_two_point_iid_le_of_lt (ι := Fin n) (by simpa using hι) (by simpa using hk)
          hsum_pm (mul_pos (hc_mem m).1 hS_pos)
          (lt_of_lt_of_le (mul_lt_of_lt_one_left hS_pos (hc_mem m).2) hSk)
    have hlhs : Tendsto (fun m : ℕ ↦ (binomial n (rm m)).real (Iic k)) atTop
        (𝓝 ((binomial n r).real (Iic k))) := by
      have hconv : ∀ m : ℕ, (binomial n (rm m)).real (Iic k) =
          (poissonBinomialMeasure (fun _ : Fin n ↦ rm m)).real (Iic k) :=
        fun m ↦ by rw [poissonBinomialMeasure_const, Fintype.card_fin]
      simp_rw [hconv]
      have hlim_r : (binomial n r).real (Iic k) =
          (poissonBinomialMeasure (fun _ : Fin n ↦ r)).real (Iic k) := by
        rw [poissonBinomialMeasure_const, Fintype.card_fin]
      rw [hlim_r]
      have hpt : Tendsto (fun m : ℕ ↦ fun _ : Fin n ↦ rm m) atTop (𝓝 (fun _ : Fin n ↦ r)) := by
        rw [tendsto_pi_nhds]
        intro _
        rw [tendsto_subtype_rng]
        have hr_val : (r : ℝ) = S / (n : ℝ) := hr
        rw [hr_val]
        simpa [rm] using (hc_lim.mul_const S).div_const (n : ℝ)
      exact (continuous_poissonBinomial_real_Iic n k).continuousAt.tendsto.comp hpt
    have hrhs : Tendsto (fun m : ℕ ↦ (poissonBinomialMeasure (pm m)).real (Iic k)) atTop
        (𝓝 ((poissonBinomialMeasure p₀).real (Iic k))) := by
      have hpt : Tendsto pm atTop (𝓝 p₀) := by
        rw [tendsto_pi_nhds]
        intro l
        rw [tendsto_subtype_rng]
        simpa [pm] using hc_lim.mul_const (p₀ l : ℝ)
      exact (continuous_poissonBinomial_real_Iic n k).continuousAt.tendsto.comp hpt
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_seq)

/-- **Regularized incomplete beta form of Hoeffding's i.i.d. extremal inequality**: when
`∑ i, (p i : ℝ) ≤ (k : ℝ)` and `k < Fintype.card ι`,
`1 - I_r(k + 1, Fintype.card ι - k) ≤ (poissonBinomialMeasure p).real (Set.Iic k)` where
`r = (∑ i, (p i : ℝ)) / Fintype.card ι`. -/
theorem one_sub_regularizedIncompleteBeta_le_poissonBinomial_real_Iic {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι)
    (p : ι → unitInterval) (hSk : ∑ i, (p i : ℝ) ≤ (k : ℝ)) :
    1 - regularizedIncompleteBeta ((k : ℝ) + 1) ((Fintype.card ι : ℝ) - k)
      ((∑ i, (p i : ℝ)) / Fintype.card ι) ≤ (poissonBinomialMeasure p).real (Iic k) := by
  have hr_mem : (∑ i, (p i : ℝ)) / Fintype.card ι ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (p i).property.1) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hι)).mpr (hSk.trans (by exact_mod_cast hk.le))⟩
  let r : unitInterval := ⟨(∑ i, (p i : ℝ)) / Fintype.card ι, hr_mem⟩
  have hle := binomial_real_Iic_le_poissonBinomial_real_Iic hι hk p (r := r) rfl hSk
  rwa [binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta hk r] at hle

/-- **Hoeffding's sharp two-point lower bound (existential form)**: for any nonempty finite index
type `ι`, threshold `k < Fintype.card ι`, and `p : ι → unitInterval` with total mean
`S = ∑ i, (p i : ℝ) < (k : ℝ) + 1`, there exists `s ≤ Fintype.card ι - k - 1` such that
`Bin(Fintype.card ι - s, S / (Fintype.card ι - s)).real (Set.Iic k) ≤
(poissonBinomialMeasure p).real (Set.Iic k)`. -/
theorem exists_le_poissonBinomial_real_Iic_of_lt_succ {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι) (p : ι → unitInterval)
    (hSk : ∑ i, (p i : ℝ) < (k : ℝ) + 1) :
    ∃ (s : ℕ), s ≤ Fintype.card ι - k - 1 ∧
      ∃ hr : (∑ i, (p i : ℝ)) / ((Fintype.card ι - s : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1,
        (binomial (Fintype.card ι - s)
          ⟨(∑ i, (p i : ℝ)) / ((Fintype.card ι - s : ℕ) : ℝ), hr⟩).real (Iic k) ≤
          (poissonBinomialMeasure p).real (Iic k) := by
  set S : ℝ := ∑ i, (p i : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (p i).property.1
  rcases eq_or_lt_of_le hS0 with hS_zero | hS_pos
  · have hr_mem : S / ((Fintype.card ι - 0 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
      rw [Nat.sub_zero, ← hS_zero, zero_div]
      exact ⟨le_rfl, zero_le_one⟩
    refine ⟨0, Nat.zero_le _, hr_mem, ?_⟩
    have hSk' : ∑ i, (p i : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr' : ((⟨S / ((Fintype.card ι - 0 : ℕ) : ℝ), hr_mem⟩ : unitInterval) : ℝ) =
        (∑ i, (p i : ℝ)) / Fintype.card ι := by
      simp [S]
    exact binomial_real_Iic_le_poissonBinomial_real_Iic hι hk p hr' hSk'
  · obtain ⟨s, hs, hr, _, hmin⟩ := exists_poissonBinomial_two_point_minimizer hι hk hS_pos hSk
    exact ⟨s, hs, hr, hmin p rfl⟩

/-- **Hoeffding's sharp two-point lower bound (universal form)**: any `t : ℝ` bounded above by
every two-point binomial tail `Bin(Fintype.card ι - s, S / (Fintype.card ι - s)).real (Set.Iic k)`
(`0 ≤ s ≤ Fintype.card ι - k - 1`) satisfies `t ≤ (poissonBinomialMeasure p).real (Set.Iic k)`. -/
theorem le_poissonBinomial_real_Iic_of_lt_succ {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι) (p : ι → unitInterval)
    (hSk : ∑ i, (p i : ℝ) < (k : ℝ) + 1) {t : ℝ}
    (ht : ∀ s : ℕ, s ≤ Fintype.card ι - k - 1 →
      ∀ hr : (∑ i, (p i : ℝ)) / ((Fintype.card ι - s : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1,
        t ≤ (binomial (Fintype.card ι - s)
          ⟨(∑ i, (p i : ℝ)) / ((Fintype.card ι - s : ℕ) : ℝ), hr⟩).real (Iic k)) :
    t ≤ (poissonBinomialMeasure p).real (Iic k) := by
  obtain ⟨s, hs, hr, hle⟩ := exists_le_poissonBinomial_real_Iic_of_lt_succ hι hk p hSk
  exact (ht s hs hr).trans hle

/-- **Regularized incomplete beta form of Hoeffding's sharp two-point lower bound**: if
`t ≤ 1 - I_{S / (n - s)}(k + 1, n - k - s)` for every admissible `0 ≤ s ≤ n - k - 1` with
`S ≤ n - s`, then `t ≤ (poissonBinomialMeasure p).real (Set.Iic k)`. -/
theorem le_poissonBinomial_real_Iic_regularizedIncompleteBeta {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι) (p : ι → unitInterval)
    (hSk : ∑ i, (p i : ℝ) < (k : ℝ) + 1) {t : ℝ}
    (ht : ∀ s : ℕ, s ≤ Fintype.card ι - k - 1 →
      ∑ i, (p i : ℝ) ≤ ((Fintype.card ι - s : ℕ) : ℝ) →
        t ≤ 1 - regularizedIncompleteBeta ((k : ℝ) + 1) (((Fintype.card ι - s : ℕ) : ℝ) - k)
          ((∑ i, (p i : ℝ)) / ((Fintype.card ι - s : ℕ) : ℝ))) :
    t ≤ (poissonBinomialMeasure p).real (Iic k) := by
  refine le_poissonBinomial_real_Iic_of_lt_succ hι hk p hSk fun s hs hr ↦ ?_
  have hkm : k < Fintype.card ι - s := by omega
  have hS_le : ∑ i, (p i : ℝ) ≤ ((Fintype.card ι - s : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((Fintype.card ι - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_one hpos).mp hr.2
  rw [binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta hkm]
  exact ht s hs hS_le

/-- **Achievability in the lower-mean regime (`(k : ℝ) ≤ S - 1`)**: when
`k + 1 ≤ S ≤ Fintype.card ι`, there exists `p : ι → unitInterval` with `∑ i, (p i : ℝ) = S`
such that `(poissonBinomialMeasure p).real (Set.Iic k) = 0`. -/
theorem exists_poissonBinomial_real_Iic_eq_zero {ι : Type*} [Fintype ι]
    (k : ℕ) {S : ℝ} (hkS : (k : ℝ) + 1 ≤ S) (hSn : S ≤ Fintype.card ι) :
    ∃ p : ι → unitInterval, ∑ i, (p i : ℝ) = S ∧ (poissonBinomialMeasure p).real (Iic k) = 0 := by
  classical
  have hk1_le_n : k + 1 ≤ Fintype.card ι := by exact_mod_cast hkS.trans hSn
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (by simpa)
  let rem := Fintype.card ι - (k + 1)
  let r_rem : ℝ := if rem = 0 then 0 else (S - ((k : ℝ) + 1)) / (rem : ℝ)
  have hr_mem : r_rem ∈ Icc (0 : ℝ) 1 := by
    dsimp [r_rem]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hrem_pos : (0 : ℝ) < rem := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hnum_le : S - ((k : ℝ) + 1) ≤ (rem : ℝ) := by
        have hrem_cast : (rem : ℝ) = (Fintype.card ι : ℝ) - ((k : ℝ) + 1) := by
          rw [Nat.cast_sub hk1_le_n, Nat.cast_add, Nat.cast_one]
        linarith
      exact ⟨div_nonneg (by linarith) hrem_pos.le, (div_le_one hrem_pos).mpr hnum_le⟩
  let p : ι → unitInterval := fun i ↦ if i ∈ A then 1 else ⟨r_rem, hr_mem⟩
  refine ⟨p, ?_, ?_⟩
  · have hAc_card : Aᶜ.card = rem := by rw [Finset.card_compl, hA_card]
    rw [← Finset.sum_add_sum_compl A (fun i ↦ (p i : ℝ))]
    have h1 : ∑ i ∈ A, (p i : ℝ) = (k : ℝ) + 1 := by
      calc ∑ i ∈ A, (p i : ℝ) = ∑ _ ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [p, hi]
        _ = (A.card : ℝ) := by simp
        _ = (k : ℝ) + 1 := by rw [hA_card]; push_cast; ring
    have h2 : ∑ i ∈ Aᶜ, (p i : ℝ) = S - ((k : ℝ) + 1) := by
      calc ∑ i ∈ Aᶜ, (p i : ℝ) = ∑ _ ∈ Aᶜ, r_rem :=
            Finset.sum_congr rfl fun i hi ↦ by simp [p, Finset.mem_compl.mp hi]
        _ = (rem : ℝ) * r_rem := by simp [nsmul_eq_mul, hAc_card]
        _ = S - ((k : ℝ) + 1) := by
            dsimp [r_rem]
            split_ifs with h0
            · have hn_eq : (Fintype.card ι : ℝ) = (k : ℝ) + 1 := by
                have : Fintype.card ι = k + 1 := by omega
                rw [this]; push_cast; ring
              have hS_eq : S = (k : ℝ) + 1 := le_antisymm (hSn.trans hn_eq.le) hkS
              rw [h0, Nat.cast_zero, zero_mul, hS_eq, sub_self]
            · have hrem_pos : (0 : ℝ) < rem := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
              exact mul_div_cancel₀ _ hrem_pos.ne'
    rw [h1, h2]
    ring
  · apply poissonBinomialMeasure_real_Iic_eq_zero_of_lt_lower
    have hsub : A ⊆ Finset.univ.filter fun i ↦ p i = 1 := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p, hi]⟩
    have hle := Finset.card_le_card hsub
    omega

/-- **Achievability of two-point binomial tails**: for every `s ≤ Fintype.card ι` and
`0 ≤ S ≤ n - s`, there exists `p : ι → unitInterval` with `∑ i, (p i : ℝ) = S` such that
`(poissonBinomialMeasure p).real (Set.Iic k) = Bin(Fintype.card ι - s, S / (Fintype.card ι - s))`
evaluated on `Set.Iic k`. -/
theorem exists_poissonBinomial_real_Iic_eq_binomial {ι : Type*} [Fintype ι]
    (k s : ℕ) (hs : s ≤ Fintype.card ι) {S : ℝ} (hS0 : 0 ≤ S)
    (hSn : S ≤ ((Fintype.card ι - s : ℕ) : ℝ)) :
    ∃ (hr : S / ((Fintype.card ι - s : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1) (p : ι → unitInterval),
      ∑ i, (p i : ℝ) = S ∧
      (poissonBinomialMeasure p).real (Iic k) =
        (binomial (Fintype.card ι - s) ⟨S / ((Fintype.card ι - s : ℕ) : ℝ), hr⟩).real (Iic k) := by
  classical
  have hr_mem : S / ((Fintype.card ι - s : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    by_cases h0 : Fintype.card ι - s = 0
    · simp only [h0, Nat.cast_zero, div_zero, mem_Icc, le_refl, zero_le_one, and_self]
    · have hpos : (0 : ℝ) < ((Fintype.card ι - s : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact ⟨div_nonneg hS0 hpos.le, (div_le_one hpos).mpr hSn⟩
  obtain ⟨Z, _, hZ_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (by simpa)
  let r : unitInterval := ⟨S / ((Fintype.card ι - s : ℕ) : ℝ), hr_mem⟩
  let p : ι → unitInterval := fun i ↦ if i ∈ Z then 0 else r
  refine ⟨hr_mem, p, ?_, ?_⟩
  · have hZc_card : Zᶜ.card = Fintype.card ι - s := by rw [Finset.card_compl, hZ_card]
    rw [← Finset.sum_add_sum_compl Z (fun i ↦ (p i : ℝ))]
    have h1 : ∑ i ∈ Z, (p i : ℝ) = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [p, hi]
    have h2 : ∑ i ∈ Zᶜ, (p i : ℝ) = ((Fintype.card ι - s : ℕ) : ℝ) * (r : ℝ) := by
      calc ∑ i ∈ Zᶜ, (p i : ℝ) = ∑ _ ∈ Zᶜ, (r : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [p, Finset.mem_compl.mp hi]
        _ = ((Fintype.card ι - s : ℕ) : ℝ) * (r : ℝ) := by simp [nsmul_eq_mul, hZc_card]
    rw [h1, zero_add, h2]
    by_cases h0 : Fintype.card ι - s = 0
    · have hS_eq : S = 0 := by
        have hS_le : S ≤ 0 := by simpa [h0] using hSn
        exact le_antisymm hS_le hS0
      simp [h0, hS_eq]
    · have hpos : (0 : ℝ) < ((Fintype.card ι - s : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact mul_div_cancel₀ _ hpos.ne'
  · rw [poissonBinomial_two_point_eq_binomial Z r, hZ_card]

/-- **Regularized incomplete beta form of two-point achievability**: for `k < Fintype.card ι - s`
and `0 ≤ S ≤ Fintype.card ι - s`, there exists `p : ι → unitInterval` with `∑ i, (p i : ℝ) = S`
such that `(poissonBinomialMeasure p).real (Set.Iic k) =
1 - I_{S / (Fintype.card ι - s)}(k + 1, Fintype.card ι - s - k)`. -/
theorem exists_poissonBinomial_real_Iic_eq_regularizedIncompleteBeta {ι : Type*} [Fintype ι]
    {k s : ℕ} (hks : k < Fintype.card ι - s) {S : ℝ} (hS0 : 0 ≤ S)
    (hSn : S ≤ ((Fintype.card ι - s : ℕ) : ℝ)) :
    ∃ p : ι → unitInterval, ∑ i, (p i : ℝ) = S ∧
      (poissonBinomialMeasure p).real (Iic k) =
        1 - regularizedIncompleteBeta ((k : ℝ) + 1) (((Fintype.card ι - s : ℕ) : ℝ) - k)
          (S / ((Fintype.card ι - s : ℕ) : ℝ)) := by
  obtain ⟨hr, p, hp_sum, hp_eq⟩ :=
    exists_poissonBinomial_real_Iic_eq_binomial k s (by omega) hS0 hSn
  refine ⟨p, hp_sum, ?_⟩
  rw [hp_eq, binomial_real_Iic_eq_one_sub_regularizedIncompleteBeta hks]

/-! ### Independent Bernoulli random variable bridges and `n = 2` sharpness witnesses -/

/-- **Hoeffding's extremal lower bound for independent Bernoulli sums (`S < k + 1`)**: if `X_i` are
independent `Ber(1, 0, p_i)` random variables under `P` and `t` bounds every two-point
incomplete-beta lower tail with mean `S = ∑ i, (p i : ℝ) < k + 1`, then
`t ≤ P.real {ω | ∑ i, X i ω ≤ k}`. -/
theorem iIndepFun.le_prob_sum_le_regularizedIncompleteBeta
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℕ}
    {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P)
    (hι : 0 < Fintype.card ι) {k : ℕ} (hk : k < Fintype.card ι)
    (hSk : ∑ i, (p i : ℝ) < (k : ℝ) + 1) {t : ℝ}
    (ht : ∀ s : ℕ, s ≤ Fintype.card ι - k - 1 →
      ∑ i, (p i : ℝ) ≤ ((Fintype.card ι - s : ℕ) : ℝ) →
        t ≤ 1 - regularizedIncompleteBeta ((k : ℝ) + 1) (((Fintype.card ι - s : ℕ) : ℝ) - k)
          ((∑ i, (p i : ℝ)) / ((Fintype.card ι - s : ℕ) : ℝ))) :
    t ≤ P.real {ω | ∑ i, X i ω ≤ k} := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hmeas : P.real {ω | ∑ i, X i ω ≤ k} = (poissonBinomialMeasure p).real (Iic k) := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rw [hmeas]
  exact le_poissonBinomial_real_Iic_regularizedIncompleteBeta hι hk p hSk ht

/-- **Concrete `n = 2`, `k = 0` sharpness witness**: for `S = 1 / 2`, the two-point configuration
`p = ![0, 1/2]` (`s = 1`) achieves lower-tail probability `1 / 2` on `Set.Iic 0`, strictly below
the homogeneous i.i.d. value `Bin(2, 1 / 4).real (Set.Iic 0) = 9 / 16` and equal to the
Hoeffding lower bound. -/
theorem poissonBinomial_two_Iic_zero_extremal :
    let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let rIid : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let p : Fin 2 → unitInterval := ![0, r]
    ∑ i, (p i : ℝ) = 1 / 2 ∧
    (poissonBinomialMeasure p).real (Iic 0) = 1 / 2 ∧
    (binomial 2 rIid).real (Iic 0) = 9 / 16 ∧
    (poissonBinomialMeasure p).real (Iic 0) < (binomial 2 rIid).real (Iic 0) ∧
    ∀ p' : Fin 2 → unitInterval, ∑ i, (p' i : ℝ) = 1 / 2 →
      (poissonBinomialMeasure p).real (Iic 0) ≤ (poissonBinomialMeasure p').real (Iic 0) := by
  intro r rIid p
  have hsum : ∑ i, (p i : ℝ) = 1 / 2 := by simp [p, r, Fin.sum_univ_two]
  have hp_val : (poissonBinomialMeasure p).real (Iic 0) = 1 / 2 := by
    have hIic0 : Iic (0 : ℕ) = {0} := by ext j; simp
    rw [hIic0, poissonBinomialMeasure_real_singleton]
    have hpow0 : (Finset.univ.powersetCard 0 : Finset (Finset (Fin 2))) = {∅} := by
      ext s; simp [Finset.powersetCard_zero]
    rw [hpow0, Finset.sum_singleton, poissonBinomialWeight_def, NNReal.coe_mul,
      Finset.prod_empty, NNReal.coe_one, one_mul, Finset.compl_empty]
    simp [Fin.prod_univ_two, p, r]
    norm_num
  have hbin_val : (binomial 2 rIid).real (Iic 0) = 9 / 16 := by
    have hIic0 : Iic (0 : ℕ) = {0} := by ext j; simp
    rw [hIic0, binomial_real_singleton]
    simp [rIid]
    norm_num
  refine ⟨hsum, hp_val, hbin_val, by linarith, fun p' hp'_sum ↦ ?_⟩
  rw [hp_val]
  refine le_poissonBinomial_real_Iic_of_lt_succ (by simp) (by simp) p'
    (by rw [hp'_sum]; norm_num) fun s hs hr ↦ ?_
  rw [Fintype.card_fin] at hs
  have hs01 : s = 0 ∨ s = 1 := by omega
  rcases hs01 with rfl | rfl
  · have hsub : (⟨(∑ i, (p' i : ℝ)) / ((Fintype.card (Fin 2) - 0 : ℕ) : ℝ), hr⟩ :
        unitInterval) = rIid := by
      apply Subtype.ext
      simp [rIid, hp'_sum]
      norm_num
    have hbin_eq : (binomial (Fintype.card (Fin 2) - 0)
        ⟨(∑ i, (p' i : ℝ)) / ((Fintype.card (Fin 2) - 0 : ℕ) : ℝ), hr⟩).real (Iic 0) =
        (binomial 2 rIid).real (Iic 0) := by
      congr 2
    rw [hbin_eq, hbin_val]
    norm_num
  · have hIic0 : Iic (0 : ℕ) = {0} := by ext j; simp
    rw [hIic0, binomial_real_singleton]
    simp only [Fintype.card_fin, Nat.reduceSub, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, Nat.sub_zero, pow_one, one_mul, hp'_sum]
    norm_num

/-- **Concrete `n = 2`, `k = 1` sharpness witness**: for `S = 3 / 2`, the i.i.d. binomial law
`Bin(2, 3 / 4)` (`s = 0`) achieves lower-tail probability `7 / 16` on `Set.Iic 1`, strictly below
the boundary configuration `![1 / 2, 1]` (`1 / 2`) and equal to the Hoeffding lower bound. -/
theorem poissonBinomial_two_Iic_one_extremal :
    let r : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let pIid : Fin 2 → unitInterval := fun _ ↦ r
    let pBdry : Fin 2 → unitInterval := ![⟨1 / 2, by norm_num, by norm_num⟩, 1]
    ∑ i, (pIid i : ℝ) = 3 / 2 ∧
    (poissonBinomialMeasure pIid).real (Iic 1) = 7 / 16 ∧
    (poissonBinomialMeasure pBdry).real (Iic 1) = 1 / 2 ∧
    (poissonBinomialMeasure pIid).real (Iic 1) < (poissonBinomialMeasure pBdry).real (Iic 1) ∧
    ∀ p' : Fin 2 → unitInterval, ∑ i, (p' i : ℝ) = 3 / 2 →
      (poissonBinomialMeasure pIid).real (Iic 1) ≤ (poissonBinomialMeasure p').real (Iic 1) := by
  intro r pIid pBdry
  have hsum : ∑ i, (pIid i : ℝ) = 3 / 2 := by simp [pIid, r]; norm_num
  have hconst : poissonBinomialMeasure pIid = binomial 2 r := by
    change poissonBinomialMeasure (fun _ : Fin 2 ↦ r) = binomial 2 r
    rw [poissonBinomialMeasure_const, Fintype.card_fin]
  have hiid_val : (poissonBinomialMeasure pIid).real (Iic 1) = 7 / 16 := by
    have hsplit : Iic (1 : ℕ) = ({0} : Set ℕ) ∪ {1} := by
      ext j
      simp only [mem_Iic, mem_union, mem_singleton_iff]
      omega
    rw [hconst, hsplit, measureReal_union (Set.disjoint_singleton.mpr (by decide)) .of_discrete,
      binomial_real_singleton, binomial_real_singleton]
    simp [r]
    norm_num
  have hbdry_val : (poissonBinomialMeasure pBdry).real (Iic 1) = 1 / 2 := by
    have hsplit : Iic (1 : ℕ) = ({0} : Set ℕ) ∪ {1} := by
      ext j; simp only [mem_Iic, mem_union, mem_singleton_iff]; omega
    rw [hsplit, measureReal_union (Set.disjoint_singleton.mpr (by decide)) .of_discrete,
      poissonBinomialMeasure_real_singleton, poissonBinomialMeasure_real_singleton]
    have hpow0 : (Finset.univ.powersetCard 0 : Finset (Finset (Fin 2))) = {∅} := by
      ext s; simp [Finset.powersetCard_zero]
    have hpow1 : (Finset.univ.powersetCard 1 : Finset (Finset (Fin 2))) =
        Finset.univ.image (fun i : Fin 2 ↦ ({i} : Finset (Fin 2))) :=
      Finset.powersetCard_one _
    rw [hpow0, hpow1, Finset.sum_singleton,
      Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h), Fin.sum_univ_two]
    have hw0 : (poissonBinomialWeight pBdry ∅ : ℝ) = 0 := by
      rw [poissonBinomialWeight_def, NNReal.coe_mul, Finset.prod_empty, NNReal.coe_one, one_mul,
        Finset.compl_empty, NNReal.coe_prod, Fin.prod_univ_two]
      simp [pBdry]
    have hw10 : (poissonBinomialWeight pBdry {0} : ℝ) = 0 := by
      rw [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_prod,
        Finset.prod_singleton]
      have hc0 : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
      rw [hc0, Finset.prod_singleton]
      simp [pBdry]
    have hw11 : (poissonBinomialWeight pBdry {1} : ℝ) = 1 / 2 := by
      rw [poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_prod,
        Finset.prod_singleton]
      have hc1 : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
      rw [hc1, Finset.prod_singleton]
      simp [pBdry, unitInterval.coe_symm_eq]
      norm_num
    rw [hw0, hw10, hw11]
    norm_num
  refine ⟨hsum, hiid_val, hbdry_val, by linarith, fun p' hp'_sum ↦ ?_⟩
  rw [hiid_val]
  refine le_poissonBinomial_real_Iic_of_lt_succ (by simp) (by simp) p'
    (by rw [hp'_sum]; norm_num) fun s hs hr ↦ ?_
  rw [Fintype.card_fin] at hs
  have hs0 : s = 0 := by omega
  subst hs0
  have hsub : (⟨(∑ i, (p' i : ℝ)) / ((Fintype.card (Fin 2) - 0 : ℕ) : ℝ), hr⟩ :
      unitInterval) = r := by
    apply Subtype.ext
    simp [r, hp'_sum]
    norm_num
  have hbin_eq : (binomial (Fintype.card (Fin 2) - 0)
      ⟨(∑ i, (p' i : ℝ)) / ((Fintype.card (Fin 2) - 0 : ℕ) : ℝ), hr⟩).real (Iic 1) =
      (binomial 2 r).real (Iic 1) := by
    congr 2
  rw [hbin_eq, ← hconst, hiid_val]

end ProbabilityTheory
