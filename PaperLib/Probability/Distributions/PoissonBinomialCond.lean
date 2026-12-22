module

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Poisson–Binomial Elementary Symmetric Polynomials and Conditional Expectations

For independent Bernoulli random variables `ξ_i ∼ Ber(1, 0, p_i)` indexed by a finite type `ι`
with total sum `Ξ = ∑ i, ξ_i`, the mass function of `Ξ` is given by the Poisson–binomial
elementary symmetric polynomial `poissonBinomialElemPoly s r` summing
`(∏ i ∈ A, r i) * ∏ i ∈ Aᶜ, (1 - r i)` over `s`-element subsets `A` of `ι`.
Conditioning on the total count `Ξ`, single-trial indicators `ξ_i` and distinct-pair products
`ξ_i * ξ_j` (`i ≠ j`) admit exact closed-form conditional expectations as ratios of leave-one-out
and leave-two-out Poisson–binomial polynomials, collapsing to `Ξ / |ι|` and
`Ξ (Ξ - 1) / (|ι| (|ι| - 1))` when all success probabilities coincide.

## Main declarations

- `ProbabilityTheory.poissonBinomialElemPoly`: symmetric polynomial of degree `s` in `r : ι → ℝ`,
  with `poissonBinomialElemPoly_def`, `poissonBinomialElemPoly_zero`,
  `poissonBinomialElemPoly_of_isEmpty`, `poissonBinomialElemPoly_eq_zero_of_card_lt`,
  `poissonBinomialElemPoly_nonneg`, and `sum_poissonBinomialElemPoly`.
- `ProbabilityTheory.poissonBinomialMeasure_real_singleton_eq_elemPoly`,
  `ProbabilityTheory.poissonBinomialMeasure_singleton_toReal_eq_elemPoly`: bridge between
  `TauCeti.Probability.poissonBinomialMeasure` and `poissonBinomialElemPoly`.
- `ProbabilityTheory.sum_filter_mem_poissonBinomialElemPoly`,
  `ProbabilityTheory.sum_filter_mem_mem_poissonBinomialElemPoly`: algebraic single-index and
  pair-index extraction identities.
- `ProbabilityTheory.poissonBinomialElemPoly_const`,
  `ProbabilityTheory.poissonBinomialElemPoly_const_ratio_one`,
  `ProbabilityTheory.poissonBinomialElemPoly_const_ratio_two`: equal-probability binomial
  simplification and exact ratio identities.
- `ProbabilityTheory.ae_poissonBinomialElemPoly_sum_pos`: almost-sure positivity of the
  Poisson–binomial denominator evaluated at `Ξ`.
- `ProbabilityTheory.condExp_bernoulli_sum`,
  `ProbabilityTheory.condExp_mul_bernoulli_sum`,
  `ProbabilityTheory.condExp_bernoulli_sum_of_const`,
  `ProbabilityTheory.condExp_mul_bernoulli_sum_of_const`: conditional expectations
  `P[ξ_i | Ξ]` and `P[ξ_i * ξ_j | Ξ]` in both heterogeneous and equal-probability regimes.
- `ProbabilityTheory.integral_mul_bernoulli_of_sum`,
  `ProbabilityTheory.integral_mul_bernoulli_eq_integral_ratio`,
  `ProbabilityTheory.integral_mul_bernoulli_mul_of_sum`,
  `ProbabilityTheory.integral_mul_bernoulli_mul_eq_integral_ratio`,
  `ProbabilityTheory.integral_mul_bernoulli_of_sum_const`,
  `ProbabilityTheory.integral_mul_bernoulli_mul_of_sum_const`: expectation formulas against
  arbitrary observables `g : ℕ → ℝ` of the total count `Ξ`.

## References

* Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, Kijung Shin, *Tackling Prevalent
  Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and
  More*, arXiv:2405.08424 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Poisson–binomial elementary symmetric polynomials -/

section ElemPoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Poisson–binomial elementary symmetric polynomial of degree `s` in `r : ι → ℝ`,
summing `(∏ i ∈ A, r i) * ∏ i ∈ Aᶜ, (1 - r i)` over all `s`-element subsets `A` of `ι`. -/
def poissonBinomialElemPoly (s : ℕ) (r : ι → ℝ) : ℝ :=
  ∑ A ∈ Finset.univ.powersetCard s, (∏ i ∈ A, r i) * ∏ i ∈ Aᶜ, (1 - r i)

/-- Unfolding formula for `ProbabilityTheory.poissonBinomialElemPoly`. -/
lemma poissonBinomialElemPoly_def (s : ℕ) (r : ι → ℝ) :
    poissonBinomialElemPoly s r =
      ∑ A ∈ Finset.univ.powersetCard s, (∏ i ∈ A, r i) * ∏ i ∈ Aᶜ, (1 - r i) :=
  rfl

/-- At degree `0`, `poissonBinomialElemPoly` reduces to `∏ i, (1 - r i)`. -/
@[simp]
theorem poissonBinomialElemPoly_zero (r : ι → ℝ) :
    poissonBinomialElemPoly 0 r = ∏ i, (1 - r i) := by
  simp [poissonBinomialElemPoly_def]

/-- The Poisson–binomial polynomial vanishes whenever the degree exceeds `Fintype.card ι`. -/
theorem poissonBinomialElemPoly_eq_zero_of_card_lt {s : ℕ} (hs : Fintype.card ι < s)
    (r : ι → ℝ) : poissonBinomialElemPoly s r = 0 := by
  rw [poissonBinomialElemPoly_def, Finset.powersetCard_eq_empty.mpr hs, Finset.sum_empty]

/-- On an empty index type, `poissonBinomialElemPoly s r` is `1` at `s = 0` and `0` otherwise. -/
@[simp]
theorem poissonBinomialElemPoly_of_isEmpty [IsEmpty ι] (s : ℕ) (r : ι → ℝ) :
    poissonBinomialElemPoly s r = if s = 0 then 1 else 0 := by
  cases s with
  | zero => simp
  | succ n =>
    simp [poissonBinomialElemPoly_eq_zero_of_card_lt (by simp : Fintype.card ι < n + 1)]

/-- When every weight lies in `[0, 1]`, the Poisson–binomial polynomial is nonnegative. -/
theorem poissonBinomialElemPoly_nonneg {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    0 ≤ poissonBinomialElemPoly s r := by
  rw [poissonBinomialElemPoly_def]
  exact Finset.sum_nonneg fun A _ ↦ mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ (hr i).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hr i).2)

/-- Summing `poissonBinomialElemPoly s r` over all degrees `0 ≤ s ≤ Fintype.card ι` yields `1`. -/
@[simp]
theorem sum_poissonBinomialElemPoly (r : ι → ℝ) :
    ∑ s ∈ Finset.range (Fintype.card ι + 1), poissonBinomialElemPoly s r = 1 := by
  simp only [poissonBinomialElemPoly_def]
  have hpow (s : ℕ) : (Finset.univ : Finset ι).powersetCard s =
      (Finset.univ : Finset (Finset ι)).filter (fun A ↦ A.card = s) := by
    ext A; simp [Finset.mem_powersetCard]
  simp_rw [hpow]
  rw [Finset.sum_fiberwise_of_maps_to
    (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le A.card_le_univ)), ← Fintype.prod_add]
  simp

/-- The real singleton mass of `TauCeti.Probability.poissonBinomialMeasure p` at `s` equals
`poissonBinomialElemPoly s (fun i ↦ (p i : ℝ))`. -/
theorem poissonBinomialMeasure_real_singleton_eq_elemPoly (p : ι → unitInterval) (s : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {s} =
      poissonBinomialElemPoly s (fun i ↦ (p i : ℝ)) := by
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton, poissonBinomialElemPoly_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp [TauCeti.Probability.poissonBinomialWeight_def, unitInterval.coe_symm_eq]

/-- The `.toReal` singleton mass of `TauCeti.Probability.poissonBinomialMeasure p` at `s` equals
`poissonBinomialElemPoly s (fun i ↦ (p i : ℝ))`. -/
theorem poissonBinomialMeasure_singleton_toReal_eq_elemPoly (p : ι → unitInterval) (s : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p {s}).toReal =
      poissonBinomialElemPoly s (fun i ↦ (p i : ℝ)) := by
  simpa only [measureReal_def] using poissonBinomialMeasure_real_singleton_eq_elemPoly p s

/-- Single-index algebraic extraction: summing the Poisson–binomial weights over `s`-element subsets
containing `i` factors out `r i` times the degree-`(s - 1)` polynomial on `{k // k ≠ i}`. -/
theorem sum_filter_mem_poissonBinomialElemPoly (i : ι) {s : ℕ} (hs : 1 ≤ s) (r : ι → ℝ) :
    ∑ A ∈ (Finset.univ.powersetCard s).filter (i ∈ ·),
        (∏ k ∈ A, r k) * ∏ k ∈ Aᶜ, (1 - r k) =
      r i * poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ r k) := by
  rw [poissonBinomialElemPoly_def, Finset.mul_sum]
  let emb : {k : ι // k ≠ i} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_bij'
    (fun A _ ↦ A.subtype (· ≠ i))
    (fun B _ ↦ insert i (B.map emb))
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hcard : (A.subtype (· ≠ i)).card = (A.erase i).card := by
      rw [Finset.card_subtype]
      congr 1; ext k; simp [and_comm]
    rw [hcard, Finset.card_erase_of_mem hA.2, hA.1]
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_insert, true_or, and_true]
    have hnot : i ∉ B.map emb := by simp [emb]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hB.2, Nat.sub_add_cancel hs]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
    ext k
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, emb,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
    by_cases hk : k = i
    · subst hk; simp [hA.2]
    · simp [hk]
  · intro B _
    ext ⟨k, hk⟩; simp [emb, hk]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
    have hprodA : ∏ k ∈ A, r k = r i * ∏ k ∈ A.subtype (· ≠ i), r k.val := by
      rw [← Finset.mul_prod_erase A r hA.2]
      congr 1
      rw [Finset.prod_subtype_eq_prod_filter]
      congr 1; ext k; simp [and_comm]
    have hprodAc : ∏ k ∈ Aᶜ, (1 - r k) = ∏ k ∈ (A.subtype (· ≠ i))ᶜ, (1 - r k.val) := by
      refine Finset.prod_bij (fun k hk ↦ ⟨k, fun hki ↦ ?_⟩) ?_ ?_ ?_ ?_
      · subst hki; exact (Finset.mem_compl.mp hk) hA.2
      · intro k hk
        simp only [Finset.mem_compl, Finset.mem_subtype] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ h; exact congrArg Subtype.val h
      · intro ⟨k, hk⟩ hmem
        exact ⟨k, by simpa [Finset.mem_compl, Finset.mem_subtype] using hmem, rfl⟩
      · intro _ _; rfl
    rw [hprodA, hprodAc, mul_assoc]

/-- Pair-index algebraic extraction: summing the Poisson–binomial weights over `s`-element subsets
containing two distinct indices `i ≠ j` factors out `r i * r j` times the degree-`(s - 2)`
polynomial on `{k // k ≠ i ∧ k ≠ j}`. -/
theorem sum_filter_mem_mem_poissonBinomialElemPoly {i j : ι} (hij : i ≠ j) {s : ℕ}
    (hs : 2 ≤ s) (r : ι → ℝ) :
    ∑ A ∈ (Finset.univ.powersetCard s).filter (fun A ↦ i ∈ A ∧ j ∈ A),
        (∏ k ∈ A, r k) * ∏ k ∈ Aᶜ, (1 - r k) =
      r i * r j * poissonBinomialElemPoly (s - 2) (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ r k) := by
  rw [poissonBinomialElemPoly_def, Finset.mul_sum]
  let emb : {k : ι // k ≠ i ∧ k ≠ j} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_bij'
    (fun A _ ↦ A.subtype (fun k ↦ k ≠ i ∧ k ≠ j))
    (fun B _ ↦ insert i (insert j (B.map emb)))
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hcard : (A.subtype (fun k ↦ k ≠ i ∧ k ≠ j)).card = ((A.erase i).erase j).card := by
      rw [Finset.card_subtype]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hj_mem : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA.2.2⟩
    rw [hcard, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem hA.2.1, hA.1]
    omega
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_insert, true_or, or_true, and_true]
    have hnotj : j ∉ B.map emb := by simp [emb]
    have hnoti : i ∉ insert j (B.map emb) := by simp [emb, hij]
    rw [Finset.card_insert_of_notMem hnoti, Finset.card_insert_of_notMem hnotj,
      Finset.card_map, hB.2]
    omega
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
    ext k
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, emb,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
    by_cases hki : k = i
    · subst hki; simp [hA.2.1]
    · by_cases hkj : k = j
      · subst hkj; simp [hA.2.2]
      · simp [hki, hkj]
  · intro B _
    ext ⟨k, hki, hkj⟩; simp [emb, hki, hkj]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
    have hj_mem : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA.2.2⟩
    have hprodA : ∏ k ∈ A, r k = r i * r j * ∏ k ∈ A.subtype (fun k ↦ k ≠ i ∧ k ≠ j), r k.val := by
      rw [← Finset.mul_prod_erase A r hA.2.1, ← Finset.mul_prod_erase (A.erase i) r hj_mem,
        ← mul_assoc]
      congr 1
      rw [Finset.prod_subtype_eq_prod_filter]
      congr 1; ext k; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    have hprodAc :
        ∏ k ∈ Aᶜ, (1 - r k) = ∏ k ∈ (A.subtype (fun k ↦ k ≠ i ∧ k ≠ j))ᶜ, (1 - r k.val) := by
      refine Finset.prod_bij (fun k hk ↦ ⟨k, ⟨fun hki ↦ ?_, fun hkj ↦ ?_⟩⟩) ?_ ?_ ?_ ?_
      · subst hki; exact (Finset.mem_compl.mp hk) hA.2.1
      · subst hkj; exact (Finset.mem_compl.mp hk) hA.2.2
      · intro k hk
        simp only [Finset.mem_compl, Finset.mem_subtype] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ h; exact congrArg Subtype.val h
      · intro ⟨k, hki, hkj⟩ hmem
        exact ⟨k, by simpa [Finset.mem_compl, Finset.mem_subtype] using hmem, rfl⟩
      · intro _ _; rfl
    rw [hprodA, hprodAc, mul_assoc]

/-- For equal probabilities `r ≡ p`, the Poisson–binomial polynomial simplifies to the binomial
mass formula `Nat.choose (Fintype.card ι) s * p ^ s * (1 - p) ^ (Fintype.card ι - s)`. -/
@[simp]
theorem poissonBinomialElemPoly_const (s : ℕ) (p : ℝ) :
    poissonBinomialElemPoly s (fun _ : ι ↦ p) =
      (Nat.choose (Fintype.card ι) s : ℝ) * p ^ s * (1 - p) ^ (Fintype.card ι - s) := by
  rw [poissonBinomialElemPoly_def]
  have hterm : ∀ A ∈ (Finset.univ : Finset ι).powersetCard s,
      (∏ _ ∈ A, p) * ∏ _ ∈ Aᶜ, (1 - p) = p ^ s * (1 - p) ^ (Fintype.card ι - s) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.prod_const, Finset.prod_const, Finset.card_compl, hA.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Exact single-variable ratio identity for constant probabilities whenever the denominator is
nonzero and `1 ≤ s`. -/
theorem poissonBinomialElemPoly_const_ratio_one (i : ι) {s : ℕ} (hs : 1 ≤ s) {p : ℝ}
    (hden : poissonBinomialElemPoly s (fun _ : ι ↦ p) ≠ 0) :
    p * poissonBinomialElemPoly (s - 1) (fun _ : {k : ι // k ≠ i} ↦ p) /
        poissonBinomialElemPoly s (fun _ : ι ↦ p) =
      (s : ℝ) / (Fintype.card ι : ℝ) := by
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [poissonBinomialElemPoly_const] at hden ⊢
  rw [poissonBinomialElemPoly_const]
  have hcard_sub : Fintype.card {k : ι // k ≠ i} = Fintype.card ι - 1 := by simp
  have hsub_eq : Fintype.card ι - 1 - (s - 1) = Fintype.card ι - s := by omega
  rw [hcard_sub, hsub_eq]
  have hp_pow : p * p ^ (s - 1) = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have hchoose : (s : ℝ) * (Nat.choose (Fintype.card ι) s : ℝ) =
      (Fintype.card ι : ℝ) * (Nat.choose (Fintype.card ι - 1) (s - 1) : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (s - 1)
    rw [Nat.sub_add_cancel hm_pos, Nat.sub_add_cancel hs, mul_comm (Nat.choose _ _)] at hnat
    exact_mod_cast hnat.symm
  have hm_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hden hm_ne]
  calc
    p * ((Nat.choose (Fintype.card ι - 1) (s - 1) : ℝ) * p ^ (s - 1) *
        (1 - p) ^ (Fintype.card ι - s)) * (Fintype.card ι : ℝ)
      = ((Fintype.card ι : ℝ) * (Nat.choose (Fintype.card ι - 1) (s - 1) : ℝ)) *
          (p * p ^ (s - 1)) * (1 - p) ^ (Fintype.card ι - s) := by ring
    _ = ((s : ℝ) * (Nat.choose (Fintype.card ι) s : ℝ)) *
          p ^ s * (1 - p) ^ (Fintype.card ι - s) := by rw [hchoose, hp_pow]
    _ = (s : ℝ) * ((Nat.choose (Fintype.card ι) s : ℝ) * p ^ s *
          (1 - p) ^ (Fintype.card ι - s)) := by ring

/-- Exact pair-variable ratio identity for constant probabilities whenever `i ≠ j`, `2 ≤ s`, and
the denominator is nonzero. -/
theorem poissonBinomialElemPoly_const_ratio_two {i j : ι} (hij : i ≠ j) {s : ℕ} (hs : 2 ≤ s)
    {p : ℝ} (hden : poissonBinomialElemPoly s (fun _ : ι ↦ p) ≠ 0) :
    p * p * poissonBinomialElemPoly (s - 2) (fun _ : {k : ι // k ≠ i ∧ k ≠ j} ↦ p) /
        poissonBinomialElemPoly s (fun _ : ι ↦ p) =
      (s : ℝ) * ((s : ℝ) - 1) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have hm_ge2 : 2 ≤ Fintype.card ι := by
    have hc := Finset.card_le_card (Finset.subset_univ ({i, j} : Finset ι))
    rwa [Finset.card_pair hij, Finset.card_univ] at hc
  rw [poissonBinomialElemPoly_const] at hden ⊢
  rw [poissonBinomialElemPoly_const]
  have hcard_sub : Fintype.card {k : ι // k ≠ i ∧ k ≠ j} = Fintype.card ι - 2 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun k : ι ↦ k ≠ i ∧ k ≠ j) =
        (Finset.univ.erase i).erase j := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have hsub_eq : Fintype.card ι - 2 - (s - 2) = Fintype.card ι - s := by omega
  rw [hcard_sub, hsub_eq]
  have hp_pow : p * p * p ^ (s - 2) = p ^ s := by
    calc
      p * p * p ^ (s - 2) = p ^ 2 * p ^ (s - 2) := by ring
      _ = p ^ (2 + (s - 2)) := (pow_add p 2 (s - 2)).symm
      _ = p ^ s := by rw [Nat.add_sub_of_le hs]
  have hchoose : (s : ℝ) * ((s : ℝ) - 1) * (Nat.choose (Fintype.card ι) s : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        (Nat.choose (Fintype.card ι - 2) (s - 2) : ℝ) := by
    have h1 := Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (s - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card ι),
      Nat.sub_add_cancel (by omega : 1 ≤ s)] at h1
    have h2 := Nat.add_one_mul_choose_eq (Fintype.card ι - 2) (s - 2)
    have hm2 : Fintype.card ι - 2 + 1 = Fintype.card ι - 1 := by omega
    have hs2 : s - 2 + 1 = s - 1 := by omega
    rw [hm2, hs2] at h2
    have hnat : s * (s - 1) * Nat.choose (Fintype.card ι) s =
        Fintype.card ι * (Fintype.card ι - 1) * Nat.choose (Fintype.card ι - 2) (s - 2) := by
      calc
        s * (s - 1) * Nat.choose (Fintype.card ι) s
          = (s - 1) * (Nat.choose (Fintype.card ι) s * s) := by ring
        _ = (s - 1) * (Fintype.card ι * Nat.choose (Fintype.card ι - 1) (s - 1)) := by rw [← h1]
        _ = Fintype.card ι * (Nat.choose (Fintype.card ι - 1) (s - 1) * (s - 1)) := by ring
        _ = Fintype.card ι * ((Fintype.card ι - 1) *
              Nat.choose (Fintype.card ι - 2) (s - 2)) := by rw [← h2]
        _ = Fintype.card ι * (Fintype.card ι - 1) *
              Nat.choose (Fintype.card ι - 2) (s - 2) := by ring
    have hreal : ((s * (s - 1) * Nat.choose (Fintype.card ι) s : ℕ) : ℝ) =
        ((Fintype.card ι * (Fintype.card ι - 1) *
          Nat.choose (Fintype.card ι - 2) (s - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)] at hreal
    exact hreal
  have hm_ne : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hm_ge2
    exact (by nlinarith : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)).ne'
  rw [div_eq_div_iff hden hm_ne]
  calc
    p * p * ((Nat.choose (Fintype.card ι - 2) (s - 2) : ℝ) * p ^ (s - 2) *
        (1 - p) ^ (Fintype.card ι - s)) *
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))
      = ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
          (Nat.choose (Fintype.card ι - 2) (s - 2) : ℝ)) *
          (p * p * p ^ (s - 2)) * (1 - p) ^ (Fintype.card ι - s) := by ring
    _ = ((s : ℝ) * ((s : ℝ) - 1) * (Nat.choose (Fintype.card ι) s : ℝ)) *
          p ^ s * (1 - p) ^ (Fintype.card ι - s) := by rw [hchoose, hp_pow]
    _ = (s : ℝ) * ((s : ℝ) - 1) * ((Nat.choose (Fintype.card ι) s : ℝ) * p ^ s *
          (1 - p) ^ (Fintype.card ι - s)) := by ring

end ElemPoly

/-! ### Conditional expectations of independent Bernoulli trials given their sum -/

section PiHelpers

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ι → unitInterval} {ξ : ι → Ω → ℕ}

private lemma aemeasurable_pi_bernoulli [Countable ι]
    (hξ : ∀ i, HasLaw (ξ i) Ber((1 : ℕ), 0, p i) P) :
    AEMeasurable (fun ω i ↦ ξ i ω) P :=
  aemeasurable_pi_iff.mpr fun i ↦ (hξ i).aemeasurable

section FintypeHelpers

variable [Fintype ι]

private lemma map_pi_bernoulli (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) Ber((1 : ℕ), 0, p i) P) :
    P.map (fun ω i ↦ ξ i ω) = Measure.pi (fun i ↦ Ber((1 : ℕ), 0, p i)) := by
  let := hindep.isProbabilityMeasure
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hξ i).aemeasurable)).mp hindep]
  exact congrArg Measure.pi (funext fun i ↦ (hξ i).map_eq)

private lemma pi_bernoulliMeasure_eq_sum_dirac [DecidableEq ι] (p : ι → unitInterval) :
    Measure.pi (fun i ↦ Ber((1 : ℕ), 0, p i)) =
      ∑ A : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight p A : ℝ≥0) •
          Measure.dirac (fun i ↦ if i ∈ A then 1 else 0) := by
  classical
  refine Measure.pi_eq (μ := fun i ↦ Ber((1 : ℕ), 0, p i)) fun s hs ↦ ?_
  rw [_root_.sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
    ENNReal.smul_def, smul_eq_mul, Set.indicator, Pi.one_apply, Set.mem_univ_pi]
  have hprod :
      ∏ i, Ber((1 : ℕ), 0, p i) (s i) =
        ∏ i, ((unitInterval.toNNReal (p i) : ℝ≥0∞) * (if (1 : ℕ) ∈ s i then 1 else 0) +
          (unitInterval.toNNReal (σ (p i)) : ℝ≥0∞) * (if (0 : ℕ) ∈ s i then 1 else 0)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [bernoulliMeasure_def]
    simp only [add_apply, _root_.smul_apply, Measure.dirac_apply' _ (hs i),
      ENNReal.smul_def, smul_eq_mul, Set.indicator, Pi.one_apply]
  rw [hprod, Fintype.prod_add]
  refine Fintype.sum_congr _ _ fun A ↦ ?_
  rw [TauCeti.Probability.poissonBinomialWeight_def]
  push_cast
  by_cases hmem : ∀ i : ι, (if i ∈ A then (1 : ℕ) else 0) ∈ s i
  · rw [ite_eq_left hmem, mul_one]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have h1 : (1 : ℕ) ∈ s i := by simpa [hi] using hmem i
      simp [h1]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ A := Finset.mem_compl.mp hi
      have h0 : (0 : ℕ) ∈ s i := by simpa [hnot] using hmem i
      simp [h0]
  · rw [ite_eq_right hmem, mul_zero]
    push Not at hmem
    obtain ⟨i₀, hi₀⟩ := hmem
    by_cases hiA : i₀ ∈ A
    · have h1 : (1 : ℕ) ∉ s i₀ := by simpa [hiA] using hi₀
      have hzero : ∏ i ∈ A, (unitInterval.toNNReal (p i) : ℝ≥0∞) *
          (if (1 : ℕ) ∈ s i then 1 else 0) = 0 :=
        Finset.prod_eq_zero hiA (by simp [h1])
      rw [hzero, zero_mul]
    · have h0 : (0 : ℕ) ∉ s i₀ := by simpa [hiA] using hi₀
      have hzero : ∏ i ∈ Aᶜ, (unitInterval.toNNReal (σ (p i)) : ℝ≥0∞) *
          (if (0 : ℕ) ∈ s i then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hiA) (by simp [h0])
      rw [hzero, mul_zero]

private lemma integrable_pi_bernoulli (p : ι → unitInterval) (F : (ι → ℕ) → ℝ) :
    Integrable F (Measure.pi fun i ↦ Ber((1 : ℕ), 0, p i)) := by
  classical
  rw [pi_bernoulliMeasure_eq_sum_dirac]
  exact integrable_finsetSum_measure.mpr fun A _ ↦
    (integrable_dirac (by simp)).smul_measure_nnreal

private lemma integral_pi_bernoulli_eq_sum [DecidableEq ι] (p : ι → unitInterval)
    (F : (ι → ℕ) → ℝ) :
    ∫ x, F x ∂Measure.pi (fun i ↦ Ber((1 : ℕ), 0, p i)) =
      ∑ A : Finset ι,
        ((∏ i ∈ A, (p i : ℝ)) * ∏ i ∈ Aᶜ, (1 - (p i : ℝ))) *
          F (fun i ↦ if i ∈ A then 1 else 0) := by
  rw [pi_bernoulliMeasure_eq_sum_dirac, integral_finsetSum_measure]
  · refine Fintype.sum_congr _ _ fun A ↦ ?_
    simp [TauCeti.Probability.poissonBinomialWeight_def, NNReal.smul_def,
      unitInterval.coe_symm_eq]
  · exact fun A _ ↦ (integrable_dirac (by simp)).smul_measure_nnreal

private lemma integral_comp_bernoulli_eq_sum [DecidableEq ι] (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) Ber((1 : ℕ), 0, p i) P) (F : (ι → ℕ) → ℝ) :
    ∫ ω, F (fun i ↦ ξ i ω) ∂P =
      ∑ A : Finset ι,
        ((∏ i ∈ A, (p i : ℝ)) * ∏ i ∈ Aᶜ, (1 - (p i : ℝ))) *
          F (fun i ↦ if i ∈ A then 1 else 0) := by
  have hmp := aemeasurable_pi_bernoulli hξ
  have hmeasF : AEStronglyMeasurable F (P.map (fun ω i ↦ ξ i ω)) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [← integral_map hmp hmeasF, map_pi_bernoulli hindep hξ,
    integral_pi_bernoulli_eq_sum]

end FintypeHelpers

private lemma integrable_comp_bernoulli [Finite ι] (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) Ber((1 : ℕ), 0, p i) P) (F : (ι → ℕ) → ℝ) :
    Integrable (fun ω ↦ F (fun i ↦ ξ i ω)) P := by
  cases nonempty_fintype ι
  have hmp := aemeasurable_pi_bernoulli hξ
  have hint : Integrable F (P.map (fun ω i ↦ ξ i ω)) := by
    rw [map_pi_bernoulli hindep hξ]
    exact integrable_pi_bernoulli p F
  exact hint.comp_aemeasurable hmp

end PiHelpers

section ConditionalExpectation

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {p : ι → unitInterval} {ξ : ι → Ω → ℕ}

/-- Almost surely under the joint law of independent Bernoulli trials `ξ`, the Poisson–binomial
polynomial denominator evaluated at the total sum `∑ k, ξ k ω` is strictly positive. -/
theorem ae_poissonBinomialElemPoly_sum_pos (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) Ber((1 : ℕ), 0, p i) P) :
    ∀ᵐ ω ∂P, 0 < poissonBinomialElemPoly (∑ k, ξ k ω) (fun k ↦ (p k : ℝ)) := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hξ
  have hμ : ∀ᵐ s ∂TauCeti.Probability.poissonBinomialMeasure p,
      0 < poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) := by
    rw [ae_iff]
    let μ := TauCeti.Probability.poissonBinomialMeasure p
    have hzero : ∀ s ∈ {s : ℕ | ¬ 0 < poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))},
        μ {s} = 0 := by
      intro s hs
      simp only [mem_ofPred_eq, not_lt] at hs
      have hge : 0 ≤ poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) :=
        poissonBinomialElemPoly_nonneg (fun k ↦ (p k).property) s
      have heq0 : poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) = 0 := le_antisymm hs hge
      rw [← poissonBinomialMeasure_singleton_toReal_eq_elemPoly] at heq0
      exact (ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right (measure_ne_top _ _)
    rw [← Set.biUnion_of_singleton {s : ℕ | ¬ 0 < poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))},
      measure_biUnion_null_iff (Set.to_countable _)]
    exact hzero
  exact (ae_map_iff hlaw.aemeasurable MeasurableSet.of_discrete).mp (hlaw.map_eq.symm ▸ hμ)

/-- Expectation of `g (∑ k, ξ k ω) * ξ i ω` for any function `g : ℕ → ℝ` of the total count of
independent Bernoulli trials. -/
theorem integral_mul_bernoulli_of_sum (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P) (i : ι) (g : ℕ → ℝ) :
    ∫ ω, g (∑ k, ξ k ω) * (ξ i ω : ℝ) ∂P =
      ∑ s ∈ Finset.Icc 1 (Fintype.card ι),
        g s * ((p i : ℝ) *
          poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ))) := by
  rw [integral_comp_bernoulli_eq_sum hindep hξ (fun x : ι → ℕ ↦ g (∑ k, x k) * (x i : ℝ))]
  have hcard (A : Finset ι) : ∑ k : ι, (if k ∈ A then 1 else 0) = A.card := by simp
  simp_rw [hcard]
  have hpow (s : ℕ) : (Finset.univ : Finset ι).powersetCard s =
      (Finset.univ : Finset (Finset ι)).filter (fun A ↦ A.card = s) := by
    ext A; simp [Finset.mem_powersetCard]
  have hfib :
      ∑ A : Finset ι,
          ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
            (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0)) =
        ∑ s ∈ Finset.range (Fintype.card ι + 1),
          ∑ A ∈ Finset.univ.powersetCard s,
            ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
              (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0)) := by
    simp_rw [hpow]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le A.card_le_univ)) _).symm
  rw [hfib]
  have hrange : Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hzero :
      ∑ A ∈ Finset.univ.powersetCard 0,
        ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
          (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0)) = 0 := by simp
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hterm :
      ∑ A ∈ Finset.univ.powersetCard s,
          ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
            (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0)) =
        g s * ∑ A ∈ (Finset.univ.powersetCard s).filter (i ∈ ·),
          (∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAs : A.card = s := (Finset.mem_powersetCard.mp hA).2
    by_cases hi : i ∈ A <;> simp [hAs, hi, mul_comm (g s)]
  rw [hterm, sum_filter_mem_poissonBinomialElemPoly i hs1]

/-- Ratio-expectation form of `ProbabilityTheory.integral_mul_bernoulli_of_sum`: for any observable
`g : ℕ → ℝ` of the total count `Ξ = ∑ k, ξ k`, `E[g(Ξ) ξ_i]` equals the expectation of `g(Ξ)` times
the conditional-expectation ratio. -/
theorem integral_mul_bernoulli_eq_integral_ratio (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P) (i : ι) (g : ℕ → ℝ) :
    ∫ ω, g (∑ k, ξ k ω) * (ξ i ω : ℝ) ∂P =
      ∫ ω, g (∑ k, ξ k ω) *
        (if 1 ≤ ∑ k, ξ k ω then
          (p i : ℝ) * poissonBinomialElemPoly (∑ k, ξ k ω - 1)
            (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) /
            poissonBinomialElemPoly (∑ k, ξ k ω) (fun k ↦ (p k : ℝ))
        else 0) ∂P := by
  rw [integral_mul_bernoulli_of_sum hindep hξ i g]
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hξ
  let R : ℕ → ℝ := fun s ↦
    if 1 ≤ s then
      (p i : ℝ) * poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) /
        poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))
    else 0
  have hrhs : ∫ ω, g (∑ k, ξ k ω) * R (∑ k, ξ k ω) ∂P =
      ∫ s, g s * R s ∂TauCeti.Probability.poissonBinomialMeasure p := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hrhs, TauCeti.Probability.integral_poissonBinomialMeasure]
  simp only [smul_eq_mul]
  have hpow (s : ℕ) : (Finset.univ : Finset ι).powersetCard s =
      (Finset.univ : Finset (Finset ι)).filter (fun A ↦ A.card = s) := by
    ext A; simp [Finset.mem_powersetCard]
  have hfib :
      ∑ A : Finset ι, (TauCeti.Probability.poissonBinomialWeight p A : ℝ) * (g A.card * R A.card) =
        ∑ s ∈ Finset.range (Fintype.card ι + 1),
          (∑ A ∈ Finset.univ.powersetCard s,
            (TauCeti.Probability.poissonBinomialWeight p A : ℝ)) * (g s * R s) := by
    simp_rw [hpow, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le A.card_le_univ))]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_filter.mp hA).2]
  rw [hfib]
  have hrange : Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hzero : (∑ A ∈ Finset.univ.powersetCard 0,
      (TauCeti.Probability.poissonBinomialWeight p A : ℝ)) * (g 0 * R 0) = 0 := by simp [R]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hw : ∑ A ∈ Finset.univ.powersetCard s,
      (TauCeti.Probability.poissonBinomialWeight p A : ℝ) =
      poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) := by
    rw [← TauCeti.Probability.poissonBinomialMeasure_real_singleton,
      poissonBinomialMeasure_real_singleton_eq_elemPoly]
  rw [hw]
  dsimp [R]
  rw [ite_eq_left hs1]
  by_cases hden : poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) = 0
  · have hle : (p i : ℝ) *
        poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) ≤
        poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) := by
      have hex := sum_filter_mem_poissonBinomialElemPoly i hs1 (fun k : ι ↦ (p k : ℝ))
      rw [← hex, poissonBinomialElemPoly_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
        mul_nonneg (Finset.prod_nonneg fun k _ ↦ (p k).property.1)
          (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (p k).property.2)
    have hnum0 : (p i : ℝ) *
        poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) = 0 :=
      le_antisymm (hle.trans_eq hden)
        (mul_nonneg (p i).property.1
          (poissonBinomialElemPoly_nonneg (fun k : {k : ι // k ≠ i} ↦ (p k.val).property) _))
    simp [hden, hnum0]
  · field_simp [hden]

/-- Expectation of `g (∑ k, ξ k ω) * ξ i ω * ξ j ω` for `i ≠ j` and any observable `g : ℕ → ℝ`
of the total count of independent Bernoulli trials. -/
theorem integral_mul_bernoulli_mul_of_sum (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P) {i j : ι} (hij : i ≠ j) (g : ℕ → ℝ) :
    ∫ ω, g (∑ k, ξ k ω) * (ξ i ω : ℝ) * (ξ j ω : ℝ) ∂P =
      ∑ s ∈ Finset.Icc 2 (Fintype.card ι),
        g s * ((p i : ℝ) * (p j : ℝ) *
          poissonBinomialElemPoly (s - 2) (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ))) := by
  rw [integral_comp_bernoulli_eq_sum hindep hξ
    (fun x : ι → ℕ ↦ g (∑ k, x k) * (x i : ℝ) * (x j : ℝ))]
  have hcard (A : Finset ι) : ∑ k : ι, (if k ∈ A then 1 else 0) = A.card := by simp
  simp_rw [hcard]
  have hpow (s : ℕ) : (Finset.univ : Finset ι).powersetCard s =
      (Finset.univ : Finset (Finset ι)).filter (fun A ↦ A.card = s) := by
    ext A; simp [Finset.mem_powersetCard]
  have hfib :
      ∑ A : Finset ι,
          ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
            (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0) * ↑(if j ∈ A then (1 : ℕ) else 0)) =
        ∑ s ∈ Finset.range (Fintype.card ι + 1),
          ∑ A ∈ Finset.univ.powersetCard s,
            ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
              (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0) *
                ↑(if j ∈ A then (1 : ℕ) else 0)) := by
    simp_rw [hpow]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le A.card_le_univ)) _).symm
  rw [hfib]
  have hsplit_range :
      ∑ s ∈ Finset.range (Fintype.card ι + 1),
          ∑ A ∈ Finset.univ.powersetCard s,
            ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
              (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0) *
                ↑(if j ∈ A then (1 : ℕ) else 0)) =
        ∑ s ∈ Finset.Icc 2 (Fintype.card ι),
          ∑ A ∈ Finset.univ.powersetCard s,
            ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
              (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0) *
                ↑(if j ∈ A then (1 : ℕ) else 0)) := by
    symm
    refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega
    · simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hs hnot
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hAs : A.card = s := (Finset.mem_powersetCard.mp hA).2
      by_cases hi : i ∈ A
      · by_cases hj : j ∈ A
        · have hpair : ({i, j} : Finset ι) ⊆ A := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hi
            · exact Finset.mem_singleton.mp hx' ▸ hj
          have hc := Finset.card_le_card hpair
          rw [Finset.card_pair hij, hAs] at hc
          omega
        · simp [hj]
      · simp [hi]
  rw [hsplit_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
  have hterm :
      ∑ A ∈ Finset.univ.powersetCard s,
          ((∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ))) *
            (g A.card * ↑(if i ∈ A then (1 : ℕ) else 0) * ↑(if j ∈ A then (1 : ℕ) else 0)) =
        g s * ∑ A ∈ (Finset.univ.powersetCard s).filter (fun A ↦ i ∈ A ∧ j ∈ A),
          (∏ k ∈ A, (p k : ℝ)) * ∏ k ∈ Aᶜ, (1 - (p k : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAs : A.card = s := (Finset.mem_powersetCard.mp hA).2
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hAs, hi, hj, mul_comm (g s)]
  rw [hterm, sum_filter_mem_mem_poissonBinomialElemPoly hij hs2]

/-- Ratio-expectation form of `ProbabilityTheory.integral_mul_bernoulli_mul_of_sum` for `i ≠ j`
and any observable `g : ℕ → ℝ` of `Ξ = ∑ k, ξ k`. -/
theorem integral_mul_bernoulli_mul_eq_integral_ratio (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P) {i j : ι} (hij : i ≠ j) (g : ℕ → ℝ) :
    ∫ ω, g (∑ k, ξ k ω) * (ξ i ω : ℝ) * (ξ j ω : ℝ) ∂P =
      ∫ ω, g (∑ k, ξ k ω) *
        (if 2 ≤ ∑ k, ξ k ω then
          (p i : ℝ) * (p j : ℝ) * poissonBinomialElemPoly (∑ k, ξ k ω - 2)
            (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) /
            poissonBinomialElemPoly (∑ k, ξ k ω) (fun k ↦ (p k : ℝ))
        else 0) ∂P := by
  rw [integral_mul_bernoulli_mul_of_sum hindep hξ hij g]
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hξ
  let R : ℕ → ℝ := fun s ↦
    if 2 ≤ s then
      (p i : ℝ) * (p j : ℝ) * poissonBinomialElemPoly (s - 2)
        (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) /
        poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))
    else 0
  have hrhs : ∫ ω, g (∑ k, ξ k ω) * R (∑ k, ξ k ω) ∂P =
      ∫ s, g s * R s ∂TauCeti.Probability.poissonBinomialMeasure p := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hrhs, TauCeti.Probability.integral_poissonBinomialMeasure]
  simp only [smul_eq_mul]
  have hpow (s : ℕ) : (Finset.univ : Finset ι).powersetCard s =
      (Finset.univ : Finset (Finset ι)).filter (fun A ↦ A.card = s) := by
    ext A; simp [Finset.mem_powersetCard]
  have hfib :
      ∑ A : Finset ι, (TauCeti.Probability.poissonBinomialWeight p A : ℝ) * (g A.card * R A.card) =
        ∑ s ∈ Finset.range (Fintype.card ι + 1),
          (∑ A ∈ Finset.univ.powersetCard s,
            (TauCeti.Probability.poissonBinomialWeight p A : ℝ)) * (g s * R s) := by
    simp_rw [hpow, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le A.card_le_univ))]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_filter.mp hA).2]
  rw [hfib]
  have hsplit_range :
      ∑ s ∈ Finset.range (Fintype.card ι + 1),
          (∑ A ∈ Finset.univ.powersetCard s,
            (TauCeti.Probability.poissonBinomialWeight p A : ℝ)) * (g s * R s) =
        ∑ s ∈ Finset.Icc 2 (Fintype.card ι),
          (∑ A ∈ Finset.univ.powersetCard s,
            (TauCeti.Probability.poissonBinomialWeight p A : ℝ)) * (g s * R s) := by
    symm
    refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega
    · simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hs hnot
      have hlt2 : ¬ 2 ≤ s := by omega
      simp [R, hlt2]
  rw [hsplit_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
  have hw : ∑ A ∈ Finset.univ.powersetCard s,
      (TauCeti.Probability.poissonBinomialWeight p A : ℝ) =
      poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) := by
    rw [← TauCeti.Probability.poissonBinomialMeasure_real_singleton,
      poissonBinomialMeasure_real_singleton_eq_elemPoly]
  rw [hw]
  dsimp [R]
  rw [ite_eq_left hs2]
  by_cases hden : poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) = 0
  · have hle : (p i : ℝ) * (p j : ℝ) *
        poissonBinomialElemPoly (s - 2) (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) ≤
        poissonBinomialElemPoly s (fun k ↦ (p k : ℝ)) := by
      have hex := sum_filter_mem_mem_poissonBinomialElemPoly hij hs2 (fun k : ι ↦ (p k : ℝ))
      rw [← hex, poissonBinomialElemPoly_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
        mul_nonneg (Finset.prod_nonneg fun k _ ↦ (p k).property.1)
          (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (p k).property.2)
    have hnum0 : (p i : ℝ) * (p j : ℝ) *
        poissonBinomialElemPoly (s - 2) (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) = 0 :=
      le_antisymm (hle.trans_eq hden)
        (mul_nonneg (mul_nonneg (p i).property.1 (p j).property.1)
          (poissonBinomialElemPoly_nonneg (fun k : {k : ι // k ≠ i ∧
            k ≠ j} ↦ (p k.val).property) _))
    simp [hden, hnum0]
  · field_simp [hden]

/-- **Conditional expectation of a single Bernoulli trial given the Poisson–binomial sum.**
Assuming `∑ k, ξ k ω` is measurable, `P[ξ_i | Ξ]` is given almost surely by the leave-one-out
Poisson–binomial polynomial ratio. -/
theorem condExp_bernoulli_sum (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P)
    (hmeas : Measurable fun ω ↦ ∑ k, ξ k ω) (i : ι) :
    P[fun ω ↦ (ξ i ω : ℝ) | MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance] =ᵐ[P]
      fun ω ↦
        if 1 ≤ ∑ k, ξ k ω then
          (p i : ℝ) * poissonBinomialElemPoly (∑ k, ξ k ω - 1)
            (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) /
            poissonBinomialElemPoly (∑ k, ξ k ω) (fun k ↦ (p k : ℝ))
        else 0 := by
  let := hindep.isProbabilityMeasure
  have hmΞ : MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance ≤ mΩ := hmeas.comap_le
  let R : ℕ → ℝ := fun s ↦
    if 1 ≤ s then
      (p i : ℝ) * poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) /
        poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))
    else 0
  have hR_meas :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance]
        (fun ω ↦ R (∑ k, ξ k ω)) :=
    ((Measurable.of_discrete : Measurable R).comp
      (comap_measurable (fun ω ↦ ∑ k, ξ k ω))).stronglyMeasurable
  have hf_int : Integrable (fun ω ↦ (ξ i ω : ℝ)) P :=
    integrable_comp_bernoulli hindep hξ (fun x ↦ (x i : ℝ))
  have hg_int : Integrable (fun ω ↦ R (∑ k, ξ k ω)) P :=
    integrable_comp_bernoulli hindep hξ (fun x ↦ R (∑ k, x k))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmΞ hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hR_meas.aestronglyMeasurable).symm
  rcases hs with ⟨T, hT, rfl⟩
  have hmpre : MeasurableSet ((fun ω ↦ ∑ k, ξ k ω) ⁻¹' T) := hmeas hT
  rw [← integral_indicator hmpre, ← integral_indicator hmpre]
  have hlhs : (fun ω ↦ ((fun ω ↦ ∑ k, ξ k ω) ⁻¹' T).indicator (fun ω ↦ R (∑ k, ξ k ω)) ω) =
      fun ω ↦ T.indicator (fun _ ↦ (1 : ℝ)) (∑ k, ξ k ω) * R (∑ k, ξ k ω) := by
    ext ω; by_cases hω : (∑ k, ξ k ω) ∈ T <;> simp [hω]
  have hrhs : (fun ω ↦ ((fun ω ↦ ∑ k, ξ k ω) ⁻¹' T).indicator (fun ω ↦ (ξ i ω : ℝ)) ω) =
      fun ω ↦ T.indicator (fun _ ↦ (1 : ℝ)) (∑ k, ξ k ω) * (ξ i ω : ℝ) := by
    ext ω; by_cases hω : (∑ k, ξ k ω) ∈ T <;> simp [hω]
  rw [hlhs, hrhs]
  exact (integral_mul_bernoulli_eq_integral_ratio hindep hξ i (T.indicator fun _ ↦ (1 : ℝ))).symm

/-- **Conditional expectation of a product of two distinct Bernoulli trials given the
Poisson–binomial sum.** -/
theorem condExp_mul_bernoulli_sum (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P)
    (hmeas : Measurable fun ω ↦ ∑ k, ξ k ω) {i j : ι} (hij : i ≠ j) :
    P[fun ω ↦ (ξ i ω : ℝ) * (ξ j ω : ℝ) |
        MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance] =ᵐ[P]
      fun ω ↦
        if 2 ≤ ∑ k, ξ k ω then
          (p i : ℝ) * (p j : ℝ) * poissonBinomialElemPoly (∑ k, ξ k ω - 2)
            (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) /
            poissonBinomialElemPoly (∑ k, ξ k ω) (fun k ↦ (p k : ℝ))
        else 0 := by
  let := hindep.isProbabilityMeasure
  have hmΞ : MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance ≤ mΩ := hmeas.comap_le
  let R : ℕ → ℝ := fun s ↦
    if 2 ≤ s then
      (p i : ℝ) * (p j : ℝ) * poissonBinomialElemPoly (s - 2)
        (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) /
        poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))
    else 0
  have hR_meas :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance]
        (fun ω ↦ R (∑ k, ξ k ω)) :=
    ((Measurable.of_discrete : Measurable R).comp
      (comap_measurable (fun ω ↦ ∑ k, ξ k ω))).stronglyMeasurable
  have hf_int : Integrable (fun ω ↦ (ξ i ω : ℝ) * (ξ j ω : ℝ)) P :=
    integrable_comp_bernoulli hindep hξ (fun x ↦ (x i : ℝ) * (x j : ℝ))
  have hg_int : Integrable (fun ω ↦ R (∑ k, ξ k ω)) P :=
    integrable_comp_bernoulli hindep hξ (fun x ↦ R (∑ k, x k))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmΞ hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hR_meas.aestronglyMeasurable).symm
  rcases hs with ⟨T, hT, rfl⟩
  have hmpre : MeasurableSet ((fun ω ↦ ∑ k, ξ k ω) ⁻¹' T) := hmeas hT
  rw [← integral_indicator hmpre, ← integral_indicator hmpre]
  have hlhs : (fun ω ↦ ((fun ω ↦ ∑ k, ξ k ω) ⁻¹' T).indicator (fun ω ↦ R (∑ k, ξ k ω)) ω) =
      fun ω ↦ T.indicator (fun _ ↦ (1 : ℝ)) (∑ k, ξ k ω) * R (∑ k, ξ k ω) := by
    ext ω; by_cases hω : (∑ k, ξ k ω) ∈ T <;> simp [hω]
  have hrhs : (fun ω ↦ ((fun ω ↦ ∑ k, ξ k ω) ⁻¹' T).indicator
      (fun ω ↦ (ξ i ω : ℝ) * (ξ j ω : ℝ)) ω) =
      fun ω ↦ T.indicator (fun _ ↦ (1 : ℝ)) (∑ k, ξ k ω) * (ξ i ω : ℝ) * (ξ j ω : ℝ) := by
    ext ω; by_cases hω : (∑ k, ξ k ω) ∈ T <;> simp [hω]
  rw [hlhs, hrhs]
  exact (integral_mul_bernoulli_mul_eq_integral_ratio hindep hξ hij
    (T.indicator fun _ ↦ (1 : ℝ))).symm

end ConditionalExpectation

section EqualProbabilities

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {p : ι → unitInterval} {ξ : ι → Ω → ℕ}

private lemma ratio_one_of_const [DecidableEq ι] {q : unitInterval} (hp : ∀ k, p k = q) (i : ι)
    {s : ℕ} (hpos : 0 < poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))) :
    (if 1 ≤ s then
        (p i : ℝ) * poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) /
          poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))
      else 0) = (s : ℝ) / (Fintype.card ι : ℝ) := by
  have hp_fun : (fun k : ι ↦ (p k : ℝ)) = fun _ ↦ (q : ℝ) := funext fun k ↦ by rw [hp k]
  have hp_sub : (fun k : {k : ι // k ≠ i} ↦ (p k : ℝ)) = fun _ ↦ (q : ℝ) :=
    funext fun k ↦ by rw [hp k.val]
  rw [hp_fun] at hpos ⊢; rw [hp_sub]
  by_cases hs : 1 ≤ s
  · rw [ite_eq_left hs, hp i, poissonBinomialElemPoly_const_ratio_one i hs hpos.ne']
  · simp [show s = 0 by omega]

private lemma ratio_two_of_const [DecidableEq ι] {q : unitInterval} (hp : ∀ k, p k = q)
    {i j : ι} (hij : i ≠ j) {s : ℕ} (hpos : 0 < poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))) :
    (if 2 ≤ s then
        (p i : ℝ) * (p j : ℝ) *
          poissonBinomialElemPoly (s - 2) (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) /
          poissonBinomialElemPoly s (fun k ↦ (p k : ℝ))
      else 0) =
      (s : ℝ) * ((s : ℝ) - 1) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have hp_fun : (fun k : ι ↦ (p k : ℝ)) = fun _ ↦ (q : ℝ) := funext fun k ↦ by rw [hp k]
  have hp_sub : (fun k : {k : ι // k ≠ i ∧ k ≠ j} ↦ (p k : ℝ)) = fun _ ↦ (q : ℝ) :=
    funext fun k ↦ by rw [hp k.val]
  rw [hp_fun] at hpos ⊢; rw [hp_sub]
  by_cases hs : 2 ≤ s
  · rw [ite_eq_left hs, hp i, hp j, poissonBinomialElemPoly_const_ratio_two hij hs hpos.ne']
  · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> simp

/-- When all success probabilities coincide (`∀ k, p k = q`), the conditional expectation of a
single trial given the sum `Ξ = ∑ k, ξ k` simplifies almost surely to `Ξ / |ι|`. -/
theorem condExp_bernoulli_sum_of_const (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P)
    (hmeas : Measurable fun ω ↦ ∑ k, ξ k ω) {q : unitInterval} (hp : ∀ k, p k = q) (i : ι) :
    P[fun ω ↦ (ξ i ω : ℝ) | MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance] =ᵐ[P]
      fun ω ↦ ((∑ k, ξ k ω : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  filter_upwards [condExp_bernoulli_sum hindep hξ hmeas i,
    ae_poissonBinomialElemPoly_sum_pos hindep hξ] with ω hcond hpos
  exact hcond.trans (ratio_one_of_const hp i hpos)

/-- When all success probabilities coincide (`∀ k, p k = q`), the conditional expectation of the
product of two distinct trials `i ≠ j` given `Ξ = ∑ k, ξ k` simplifies almost surely to
`Ξ (Ξ - 1) / (|ι| (|ι| - 1))`. -/
theorem condExp_mul_bernoulli_sum_of_const (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P)
    (hmeas : Measurable fun ω ↦ ∑ k, ξ k ω) {q : unitInterval} (hp : ∀ k, p k = q)
    {i j : ι} (hij : i ≠ j) :
    P[fun ω ↦ (ξ i ω : ℝ) * (ξ j ω : ℝ) |
        MeasurableSpace.comap (fun ω ↦ ∑ k, ξ k ω) inferInstance] =ᵐ[P]
      fun ω ↦
        ((∑ k, ξ k ω : ℕ) : ℝ) * (((∑ k, ξ k ω : ℕ) : ℝ) - 1) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  classical
  filter_upwards [condExp_mul_bernoulli_sum hindep hξ hmeas hij,
    ae_poissonBinomialElemPoly_sum_pos hindep hξ] with ω hcond hpos
  exact hcond.trans (ratio_two_of_const hp hij hpos)

/-- Equal-probability expectation against a function `g` of the sum: `E[g(Ξ) ξ_i] = E[g(Ξ) Ξ / |ι|]`
without requiring measurability of `Ξ`. -/
theorem integral_mul_bernoulli_of_sum_const (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P) {q : unitInterval} (hp : ∀ k, p k = q)
    (i : ι) (g : ℕ → ℝ) :
    ∫ ω, g (∑ k, ξ k ω) * (ξ i ω : ℝ) ∂P =
      ∫ ω, g (∑ k, ξ k ω) * (((∑ k, ξ k ω : ℕ) : ℝ) / (Fintype.card ι : ℝ)) ∂P := by
  classical
  rw [integral_mul_bernoulli_eq_integral_ratio hindep hξ i g]
  refine integral_congr_ae ?_
  filter_upwards [ae_poissonBinomialElemPoly_sum_pos hindep hξ] with ω hpos
  exact congrArg (g (∑ k, ξ k ω) * ·) (ratio_one_of_const hp i hpos)

/-- Equal-probability pair expectation against a function `g` of the sum: for `i ≠ j`,
`E[g(Ξ) ξ_i ξ_j] = E[g(Ξ) Ξ (Ξ - 1) / (|ι| (|ι| - 1))]` without requiring measurability of `Ξ`. -/
theorem integral_mul_bernoulli_mul_of_sum_const (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) Ber((1 : ℕ), 0, p k) P) {q : unitInterval} (hp : ∀ k, p k = q)
    {i j : ι} (hij : i ≠ j) (g : ℕ → ℝ) :
    ∫ ω, g (∑ k, ξ k ω) * (ξ i ω : ℝ) * (ξ j ω : ℝ) ∂P =
      ∫ ω, g (∑ k, ξ k ω) *
        (((∑ k, ξ k ω : ℕ) : ℝ) * (((∑ k, ξ k ω : ℕ) : ℝ) - 1) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) ∂P := by
  classical
  rw [integral_mul_bernoulli_mul_eq_integral_ratio hindep hξ hij g]
  refine integral_congr_ae ?_
  filter_upwards [ae_poissonBinomialElemPoly_sum_pos hindep hξ] with ω hpos
  exact congrArg (g (∑ k, ξ k ω) * ·) (ratio_two_of_const hp hij hpos)

end EqualProbabilities

end ProbabilityTheory
