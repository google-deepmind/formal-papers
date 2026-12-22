module

public import PaperLib.Probability.GeneratingFunction.HarperDarroch

import PaperLib.Probability.Distributions.PoissonBinomialCond

/-!
# General Darroch Mode Inequality for Poisson–Binomial Laws

This module extends `PaperLib.Probability.GeneratingFunction.HarperDarroch` from equal-parameter
binomial laws to general heterogeneous Poisson–binomial laws
`TauCeti.Probability.poissonBinomialMeasure p` on $\mathbb{N}$, proving complement symmetry,
deterministic-trial reductions, Darroch's sharp mode localization bound
$|m - \sum_{i \in \iota} p_i| < 1$, exact integer-mean mode uniqueness and existence, and concrete
non-binomial separation witnesses.

## Main declarations

- `ProbabilityTheory.poissonBinomialMeasure_symm_real_singleton`,
  `ProbabilityTheory.isDiscreteMode_poissonBinomial_symm_iff`: complement symmetry
  $p \mapsto 1 - p$ for singleton masses and discrete modes of Poisson–binomial laws.
- `ProbabilityTheory.mem_Icc_of_isDiscreteMode_poissonBinomial`,
  `ProbabilityTheory.poissonBinomialMeasure_equiv_congr`,
  `ProbabilityTheory.isDiscreteMode_poissonBinomial_equiv_iff`,
  `ProbabilityTheory.poissonBinomialMeasure_erase_eq_of_eq_zero`,
  `ProbabilityTheory.poissonBinomialMeasure_erase_eq_of_eq_one`,
  `ProbabilityTheory.poissonBinomialMeasure_eq_map_add_deterministic`,
  `ProbabilityTheory.isDiscreteMode_poissonBinomial_sub_deterministic`: mode support bounds and
  deterministic `0`/`1` trial reductions.
- `ProbabilityTheory.lt_add_one_of_isDiscreteMode_poissonBinomial`,
  `ProbabilityTheory.sub_one_lt_of_isDiscreteMode_poissonBinomial`,
  `ProbabilityTheory.abs_sub_mean_lt_one_of_isDiscreteMode_poissonBinomial`,
  `ProbabilityTheory.eq_of_isDiscreteMode_poissonBinomial_of_sum_eq`,
  `ProbabilityTheory.isDiscreteMode_poissonBinomial_of_sum_eq`: general Darroch mode inequality
  $|m - \sum_{i \in \iota} p_i| < 1$ and integer-mean mode characterization.
- `ProbabilityTheory.isDiscreteMode_poissonBinomial_fin2_one_third_two_thirds`,
  `ProbabilityTheory.not_isDiscreteMode_poissonBinomial_fin2_one_third_two_thirds`,
  `ProbabilityTheory.poissonBinomialMeasure_fin2_one_third_two_thirds_ne_binomial`: positive,
  negative, and non-binomial separation witnesses on `Fin 2`.

## References

* Francesco Cellarosi, *Density of large holes among power-free lattice points*,
  arXiv:2609.25457 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

section SymmetryAndSupport

private lemma poissonBinomialMeasure_real_singleton_eq_zero {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {k : ℕ} (hk : Fintype.card ι < k) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {k} = 0 := by
  rw [measureReal_def, TauCeti.Probability.poissonBinomialMeasure_singleton_eq_zero p hk,
    ENNReal.toReal_zero]

private lemma mem_Icc_of_isDiscreteMode_poissonBinomial_aux {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m : ℕ}
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    TauCeti.Probability.poissonBinomialMeasure p {m} ≠ 0 := by
  intro hzero
  have hm0 : (TauCeti.Probability.poissonBinomialMeasure p).real {m} = 0 := by
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  have hk0 : ∀ k : ℕ, (TauCeti.Probability.poissonBinomialMeasure p).real {k} = 0 := fun k ↦
    le_antisymm ((isDiscreteMode_iff.mp hmode k).trans_eq hm0) measureReal_nonneg
  have hpgf1 : TauCeti.Probability.pgf id (TauCeti.Probability.poissonBinomialMeasure p) 1 = 1 := by
    rw [TauCeti.Probability.pgf_poissonBinomialMeasure]
    simp
  have hpgf0 : TauCeti.Probability.pgf id (TauCeti.Probability.poissonBinomialMeasure p) 1 = 0 := by
    rw [TauCeti.Probability.pgf_eq_tsum _ (by norm_num)]
    simp [hk0]
  linarith

/-- Complement symmetry of Poisson–binomial singleton masses under $p \mapsto 1 - p$: for any
$k \le |\iota|$, the mass at $|\iota| - k$ under `unitInterval.symm ∘ p` equals the mass at $k$
under `p`. -/
theorem poissonBinomialMeasure_symm_real_singleton {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (TauCeti.Probability.poissonBinomialMeasure fun i ↦ unitInterval.symm (p i)).real
        {Fintype.card ι - k} =
      (TauCeti.Probability.poissonBinomialMeasure p).real {k} := by
  classical
  rw [TauCeti.Probability.poissonBinomialMeasure_real_singleton,
    TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  refine Finset.sum_bij' (fun s _ ↦ sᶜ) (fun t _ ↦ tᶜ) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, hs.2]
    omega
  · intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, ht.2]⟩
  · intro s _
    exact compl_compl s
  · intro t _
    exact compl_compl t
  · intro s _
    rw [TauCeti.Probability.poissonBinomialWeight_def,
      TauCeti.Probability.poissonBinomialWeight_def]
    simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal,
      unitInterval.symm_symm, compl_compl]
    exact mul_comm _ _

/-- Complement symmetry of discrete modes for Poisson–binomial laws: for $m \le |\iota|$,
$|\iota| - m$ is a discrete mode of the complemented law `unitInterval.symm ∘ p` if and only if
$m$ is a discrete mode of the law for `p`. -/
theorem isDiscreteMode_poissonBinomial_symm_iff {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m : ℕ} (hm : m ≤ Fintype.card ι) :
    IsDiscreteMode
        (TauCeti.Probability.poissonBinomialMeasure fun i ↦ unitInterval.symm (p i))
        (Fintype.card ι - m) ↔
      IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m := by
  simp only [isDiscreteMode_iff, poissonBinomialMeasure_symm_real_singleton p hm]
  constructor
  · intro h k
    by_cases hk : k ≤ Fintype.card ι
    · have h' := h (Fintype.card ι - k)
      rwa [← poissonBinomialMeasure_symm_real_singleton p hk]
    · rw [poissonBinomialMeasure_real_singleton_eq_zero p (not_le.mp hk)]
      exact measureReal_nonneg
  · intro h k
    by_cases hk : k ≤ Fintype.card ι
    · have hsub : Fintype.card ι - (Fintype.card ι - k) = k := by omega
      have hsymm := poissonBinomialMeasure_symm_real_singleton p
        (Nat.sub_le (Fintype.card ι) k)
      rw [hsub] at hsymm
      rw [hsymm]
      exact h (Fintype.card ι - k)
    · rw [poissonBinomialMeasure_real_singleton_eq_zero _ (not_le.mp hk)]
      exact measureReal_nonneg

/-- Support bounds for discrete modes of Poisson–binomial laws: every discrete mode $m$ lies in
the interval between the number of certain successes ($p_i = 1$) and the number of possible
successes ($p_i \ne 0$). -/
theorem mem_Icc_of_isDiscreteMode_poissonBinomial {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m : ℕ}
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    (Finset.univ.filter fun i ↦ p i = 1).card ≤ m ∧
      m ≤ (Finset.univ.filter fun i ↦ p i ≠ 0).card := by
  classical
  simpa only [Finset.filter_congr_decidable] using
    (TauCeti.Probability.poissonBinomialMeasure_singleton_ne_zero_iff p m).mp
      (mem_Icc_of_isDiscreteMode_poissonBinomial_aux hmode)

/-- Reindexing a finite Poisson–binomial family along an equivalence `e : ι' ≃ ι` preserves
`TauCeti.Probability.poissonBinomialMeasure`. -/
theorem poissonBinomialMeasure_equiv_congr {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (p : ι → unitInterval) :
    TauCeti.Probability.poissonBinomialMeasure (fun i ↦ p (e i)) =
      TauCeti.Probability.poissonBinomialMeasure p := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn
  intro z _
  rw [TauCeti.Probability.pgf_poissonBinomialMeasure,
    TauCeti.Probability.pgf_poissonBinomialMeasure]
  exact e.prod_comp fun i ↦ 1 - (p i : ℝ) + (p i : ℝ) * z

/-- Reindexing a finite Poisson–binomial family along an equivalence preserves its discrete
modes. -/
theorem isDiscreteMode_poissonBinomial_equiv_iff {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (p : ι → unitInterval) (m : ℕ) :
    IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure fun i ↦ p (e i)) m ↔
      IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m := by
  rw [poissonBinomialMeasure_equiv_congr e p]

/-- Eliminating a deterministic failure trial (`p j = 0`) leaves the Poisson–binomial law
unchanged. -/
theorem poissonBinomialMeasure_erase_eq_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → unitInterval} {j : ι} (hj : p j = 0) :
    TauCeti.Probability.poissonBinomialMeasure p =
      TauCeti.Probability.poissonBinomialMeasure (fun i : {i : ι // i ≠ j} ↦ p i) := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn
  intro z _
  rw [TauCeti.Probability.pgf_poissonBinomialMeasure,
    TauCeti.Probability.pgf_poissonBinomialMeasure]
  have hprod : ∏ i : ι, (1 - (p i : ℝ) + (p i : ℝ) * z) =
      (∏ i ∈ Finset.univ.erase j, (1 - (p i : ℝ) + (p i : ℝ) * z)) *
        (1 - (p j : ℝ) + (p j : ℝ) * z) :=
    (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)).symm
  rw [hprod, hj, Set.Icc.coe_zero]
  simp only [sub_zero, zero_mul, add_zero, mul_one]
  exact Finset.prod_subtype (Finset.univ.erase j) (p := (· ≠ j))
    (fun x ↦ by simp) fun i ↦ 1 - (p i : ℝ) + (p i : ℝ) * z

/-- Eliminating a deterministic success trial (`p j = 1`) expresses the Poisson–binomial law as the
`· + 1` pushforward of the remaining trials. -/
theorem poissonBinomialMeasure_erase_eq_of_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → unitInterval} {j : ι} (hj : p j = 1) :
    TauCeti.Probability.poissonBinomialMeasure p =
      (TauCeti.Probability.poissonBinomialMeasure (fun i : {i : ι // i ≠ j} ↦ p i)).map
        (· + 1) := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn
  intro z _
  rw [TauCeti.Probability.pgf_poissonBinomialMeasure,
    TauCeti.Probability.pgf_map Measurable.of_discrete.aemeasurable,
    TauCeti.Probability.pgf_def]
  simp only [pow_add, pow_one]
  rw [integral_mul_const, ← TauCeti.Probability.pgf_def,
    show (fun a : ℕ ↦ a) = id from rfl, TauCeti.Probability.pgf_poissonBinomialMeasure]
  have hprod : ∏ i : ι, (1 - (p i : ℝ) + (p i : ℝ) * z) =
      (∏ i ∈ Finset.univ.erase j, (1 - (p i : ℝ) + (p i : ℝ) * z)) *
        (1 - (p j : ℝ) + (p j : ℝ) * z) :=
    (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)).symm
  rw [hprod, hj, Set.Icc.coe_one]
  simp only [sub_self, zero_add, one_mul]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase j) (p := (· ≠ j))
    (fun x ↦ by simp) fun i ↦ 1 - (p i : ℝ) + (p i : ℝ) * z

private lemma filter_not_one_unitInterval {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    ((Finset.univ.filter fun i ↦ ¬ p i = 1).filter fun i ↦ p i = 0) =
        (Finset.univ.filter fun i ↦ p i = 0) ∧
      ((Finset.univ.filter fun i ↦ ¬ p i = 1).filter fun i ↦ ¬ p i = 0) =
        (Finset.univ.filter fun i ↦ 0 < (p i : ℝ) ∧ (p i : ℝ) < 1) := by
  refine ⟨?_, ?_⟩ <;> ext i <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h1 ↦ one_ne_zero (h1.symm.trans h), h⟩⟩
  · constructor
    · rintro ⟨hne1, hne0⟩
      refine ⟨lt_of_le_of_ne (p i).property.1 ?_, lt_of_le_of_ne (p i).property.2 ?_⟩
      · exact fun h ↦ hne0 (Subtype.ext h.symm)
      · exact fun h ↦ hne1 (Subtype.ext h)
    · rintro ⟨h0, h1⟩
      exact ⟨fun h ↦ by rw [h, Set.Icc.coe_one] at h1; exact lt_irrefl _ h1,
        fun h ↦ by rw [h, Set.Icc.coe_zero] at h0; exact lt_irrefl _ h0⟩

private lemma prod_unitInterval_split {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (f : ι → ℝ) :
    ∏ i : ι, f i =
      (∏ i ∈ Finset.univ.filter fun i ↦ p i = 1, f i) *
        (∏ i ∈ Finset.univ.filter fun i ↦ p i = 0, f i) *
        (∏ i : {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1}, f i.val) := by
  have h1 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι)
    (fun i ↦ p i = 1) f).symm
  have h2 := (Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter fun i ↦ ¬ p i = 1) (fun i ↦ p i = 0) f).symm
  obtain ⟨hf0, hf'⟩ := filter_not_one_unitInterval p
  have hsub : (∏ i ∈ Finset.univ.filter fun i ↦ 0 < (p i : ℝ) ∧ (p i : ℝ) < 1, f i) =
      ∏ i : {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1}, f i.val :=
    Finset.prod_subtype (Finset.univ.filter fun i ↦ 0 < (p i : ℝ) ∧ (p i : ℝ) < 1)
      (p := fun i ↦ 0 < (p i : ℝ) ∧ (p i : ℝ) < 1) (fun x ↦ by simp) f
  rw [h1, h2, hf0, hf', hsub]
  ring

private lemma sum_unitInterval_split {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (f : ι → ℝ) :
    ∑ i : ι, f i =
      (∑ i ∈ Finset.univ.filter fun i ↦ p i = 1, f i) +
        (∑ i ∈ Finset.univ.filter fun i ↦ p i = 0, f i) +
        (∑ i : {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1}, f i.val) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
    (fun i ↦ p i = 1) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun i ↦ ¬ p i = 1) (fun i ↦ p i = 0) f).symm
  obtain ⟨hf0, hf'⟩ := filter_not_one_unitInterval p
  have hsub : (∑ i ∈ Finset.univ.filter fun i ↦ 0 < (p i : ℝ) ∧ (p i : ℝ) < 1, f i) =
      ∑ i : {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1}, f i.val :=
    Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < (p i : ℝ) ∧ (p i : ℝ) < 1)
      (p := fun i ↦ 0 < (p i : ℝ) ∧ (p i : ℝ) < 1) (fun x ↦ by simp) f
  rw [h1, h2, hf0, hf', hsub]
  ring

/-- Splitting off all deterministic `0` and `1` trials reduces any Poisson–binomial law to the
`· + k₁` pushforward of the Poisson–binomial law on the strictly interior trials
$0 < p_i < 1$, where $k_1 = \#\{i \in \iota : p_i = 1\}$. -/
theorem poissonBinomialMeasure_eq_map_add_deterministic {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    TauCeti.Probability.poissonBinomialMeasure p =
      (TauCeti.Probability.poissonBinomialMeasure
          (fun i : {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1} ↦ p i)).map
        (· + (Finset.univ.filter fun i ↦ p i = 1).card) := by
  set k₁ : ℕ := (Finset.univ.filter fun i ↦ p i = 1).card
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn
  intro z _
  rw [TauCeti.Probability.pgf_poissonBinomialMeasure,
    TauCeti.Probability.pgf_map Measurable.of_discrete.aemeasurable,
    TauCeti.Probability.pgf_def]
  simp_rw [pow_add]
  rw [integral_mul_const, ← TauCeti.Probability.pgf_def,
    show (fun a : ℕ ↦ a) = id from rfl, TauCeti.Probability.pgf_poissonBinomialMeasure]
  let f : ι → ℝ := fun i ↦ 1 - (p i : ℝ) + (p i : ℝ) * z
  have hsplit := prod_unitInterval_split p f
  have hS₁ : ∏ i ∈ Finset.univ.filter (fun i ↦ p i = 1), f i = z ^ k₁ := by
    have hconst : ∀ i ∈ Finset.univ.filter (fun i ↦ p i = 1), f i = z := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [f, hi]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hS₀ : ∏ i ∈ Finset.univ.filter (fun i ↦ p i = 0), f i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [f, hi]
  rw [hsplit, hS₁, hS₀, mul_one, mul_comm (z ^ k₁)]

/-- If $m$ is a discrete mode of `TauCeti.Probability.poissonBinomialMeasure p`, then subtracting
the count $k_1$ of certain successes produces a discrete mode of the reduced Poisson–binomial law
on $\{i \in \iota : 0 < p_i < 1\}$. -/
theorem isDiscreteMode_poissonBinomial_sub_deterministic {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m : ℕ}
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    IsDiscreteMode
      (TauCeti.Probability.poissonBinomialMeasure
        (fun i : {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1} ↦ p i))
      (m - (Finset.univ.filter fun i ↦ p i = 1).card) := by
  set k₁ : ℕ := (Finset.univ.filter fun i ↦ p i = 1).card
  set q : {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1} → unitInterval := fun i ↦ p i
  have hk₁_le : k₁ ≤ m := (mem_Icc_of_isDiscreteMode_poissonBinomial hmode).1
  have hmap := poissonBinomialMeasure_eq_map_add_deterministic p
  have hmass : ∀ r : ℕ,
      (TauCeti.Probability.poissonBinomialMeasure p).real {k₁ + r} =
        (TauCeti.Probability.poissonBinomialMeasure q).real {r} := by
    intro r
    rw [hmap, measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : ((· + k₁) ⁻¹' ({k₁ + r} : Set ℕ)) = {r} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [hpre, measureReal_def]
  intro r
  rw [← hmass r, ← hmass (m - k₁), Nat.add_sub_cancel' hk₁_le]
  exact isDiscreteMode_iff.mp hmode (k₁ + r)

end SymmetryAndSupport

section HoeffdingAndDarroch

private lemma poissonBinomialElemPoly_extract_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (s : ℕ) (r : ι → ℝ) :
    poissonBinomialElemPoly s r =
      (1 - r i) * poissonBinomialElemPoly s (fun k : {k : ι // k ≠ i} ↦ r k) +
        r i * if 1 ≤ s then
          poissonBinomialElemPoly (s - 1) (fun k : {k : ι // k ≠ i} ↦ r k)
        else 0 := by
  cases s with
  | zero =>
    have hnot : ¬ (1 : ℕ) ≤ 0 := by omega
    rw [ite_eq_right hnot]
    simp only [poissonBinomialElemPoly_zero, mul_zero, add_zero]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 - r k) (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase i) (p := (· ≠ i))
      (fun x ↦ by simp) (fun k ↦ 1 - r k)
  | succ s' =>
    have hs1 : 1 ≤ s' + 1 := Nat.succ_le_succ (Nat.zero_le s')
    rw [ite_eq_left hs1, Nat.succ_sub_one, poissonBinomialElemPoly_def,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard (s' + 1)) (i ∈ ·),
      add_comm]
    congr 1
    · rw [poissonBinomialElemPoly_def, Finset.mul_sum]
      let emb : {k : ι // k ≠ i} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      refine Finset.sum_bij'
        (fun A _ ↦ A.subtype (· ≠ i))
        (fun B _ ↦ B.map emb)
        ?_ ?_ ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_subtype]
        have hfilt : Finset.filter (fun x ↦ x ≠ i) A = A := by
          ext k
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hk hki
          subst hki
          exact hA.2 hk
        rw [hfilt, hA.1]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by rw [Finset.card_map, hB.2], by simp [emb]⟩
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
        ext k
        simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_right, exists_eq_right]
        by_cases hk : k = i
        · subst hk; simp [hA.2]
        · simp [hk]
      · intro B _
        ext ⟨k, hk⟩
        simp [emb, hk]
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
        have hiAc : i ∈ Aᶜ := Finset.mem_compl.mpr hA.2
        have hprodA : ∏ k ∈ A, r k = ∏ k ∈ A.subtype (· ≠ i), r k.val := by
          rw [Finset.prod_subtype_eq_prod_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter]
          exact ⟨fun hk ↦ ⟨hk, fun hki ↦ hA.2 (hki ▸ hk)⟩, fun ⟨hk, _⟩ ↦ hk⟩
        have hprodAc : ∏ k ∈ Aᶜ, (1 - r k) =
            (1 - r i) * ∏ k ∈ (A.subtype (· ≠ i))ᶜ, (1 - r k.val) := by
          rw [← Finset.mul_prod_erase Aᶜ (fun k ↦ 1 - r k) hiAc]
          congr 1
          have hsub : (A.subtype (· ≠ i))ᶜ = Aᶜ.subtype (· ≠ i) := by
            ext ⟨k, hk⟩
            simp
          rw [hsub, ← Finset.filter_ne' Aᶜ i]
          exact (Finset.prod_subtype_eq_prod_filter (s := Aᶜ) (p := (· ≠ i))
            (f := fun k ↦ 1 - r k)).symm
        rw [hprodA, hprodAc]
        ring
    · simpa using sum_filter_mem_poissonBinomialElemPoly i hs1 r

private noncomputable def replaceTwo {n : ℕ} (q : Fin n → ℝ) (i j : Fin n) (x y : ℝ) :
    Fin n → ℝ :=
  fun k ↦ if k = i then x else if k = j then y else q k

private lemma replaceTwo_self {n : ℕ} (q : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    replaceTwo q i j (q i) (q j) = q := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [replaceTwo]
  · by_cases hkj : k = j
    · subst hkj; simp [replaceTwo, hij.symm]
    · simp [replaceTwo, hki, hkj]

private lemma sum_replaceTwo {n : ℕ} (q : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (x y : ℝ) :
    ∑ k : Fin n, replaceTwo q i j x y k =
      (∑ k : Fin n, q k) - (q i + q j) + (x + y) := by
  have hsub1 : ∀ r : Fin n → ℝ,
      ∑ k : Fin n, r k = (∑ k ∈ (Finset.univ.erase i).erase j, r k) + r i + r j := by
    intro r
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) r hj_mem]
    ring
  rw [hsub1 (replaceTwo q i j x y), hsub1 q]
  have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j, replaceTwo q i j x y k =
      ∑ k ∈ (Finset.univ.erase i).erase j, q k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_erase] at hk
    simp [replaceTwo, hk.2.1, hk.1]
  rw [hcongr]
  simp only [replaceTwo, ↓reduceIte, hij.symm]
  ring

private lemma sum_sq_replaceTwo {n : ℕ} (q : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (x y : ℝ) :
    ∑ k : Fin n, (replaceTwo q i j x y k) ^ 2 =
      (∑ k : Fin n, (q k) ^ 2) - ((q i) ^ 2 + (q j) ^ 2) + (x ^ 2 + y ^ 2) := by
  have hsub1 : ∀ r : Fin n → ℝ,
      ∑ k : Fin n, (r k) ^ 2 =
        (∑ k ∈ (Finset.univ.erase i).erase j, (r k) ^ 2) + (r i) ^ 2 + (r j) ^ 2 := by
    intro r
    have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (r k) ^ 2) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ (r k) ^ 2) hj_mem]
    ring
  rw [hsub1 (replaceTwo q i j x y), hsub1 q]
  have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j, (replaceTwo q i j x y k) ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (q k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_erase] at hk
    simp [replaceTwo, hk.2.1, hk.1]
  rw [hcongr]
  simp only [replaceTwo, ↓reduceIte, hij.symm]
  ring

private lemma replaceTwo_mem_pi {n : ℕ} {q : Fin n → ℝ} {s : Set ℝ} (hq : ∀ k, q k ∈ s)
    {a b : Fin n} (hab : a ≠ b) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    replaceTwo q a b x y ∈ Set.pi Set.univ fun _ ↦ s := by
  intro k _
  by_cases hka : k = a
  · subst hka; simpa [replaceTwo] using hx
  · by_cases hkb : k = b
    · subst hkb; simpa [replaceTwo, hka, hab.symm] using hy
    · simpa [replaceTwo, hka, hkb] using hq k

private lemma poissonBinomialElemPoly_replaceTwo_affine {n : ℕ} (q : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) (s : ℕ) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ x y : ℝ,
      poissonBinomialElemPoly s (replaceTwo q i j x y) = c₀ + c₁ * (x + y) + c₂ * (x * y) := by
  let j' : {k : Fin n // k ≠ i} := ⟨j, hij.symm⟩
  let rRest : {u : {k : Fin n // k ≠ i} // u ≠ j'} → ℝ := fun u ↦ q u.val.val
  let e : ℕ → ℝ := fun t ↦ poissonBinomialElemPoly t rRest
  let e1 : ℕ → ℝ := fun t ↦ if 1 ≤ t then e (t - 1) else 0
  let e2 : ℕ → ℝ := fun t ↦ if 2 ≤ t then e (t - 2) else 0
  refine ⟨e s, e1 s - e s, e s - 2 * e1 s + e2 s, fun x y ↦ ?_⟩
  have h1 := poissonBinomialElemPoly_extract_one i s (replaceTwo q i j x y)
  have hi_val : replaceTwo q i j x y i = x := by simp [replaceTwo]
  have hj_val : replaceTwo q i j x y j = y := by simp [replaceTwo, hij.symm]
  have hr₁_rest : ∀ t : ℕ,
      poissonBinomialElemPoly t (fun k : {k : Fin n // k ≠ i} ↦ replaceTwo q i j x y k.val) =
        (1 - y) * e t + y * e1 t := by
    intro t
    have h2 := poissonBinomialElemPoly_extract_one j' t
      (fun k : {k : Fin n // k ≠ i} ↦ replaceTwo q i j x y k.val)
    have hfun : (fun u : {u : {k : Fin n // k ≠ i} // u ≠ j'} ↦
        replaceTwo q i j x y u.val.val) = rRest := by
      ext u
      have hui : u.val.val ≠ i := u.val.property
      have huj : u.val.val ≠ j := fun h ↦ u.property (Subtype.ext h)
      simp [replaceTwo, rRest, hui, huj]
    rw [h2, hj_val, hfun]
  rw [h1, hi_val, hr₁_rest s]
  by_cases hs1 : 1 ≤ s
  · rw [ite_eq_left hs1, hr₁_rest (s - 1)]
    have he1s : e1 s = e (s - 1) := ite_eq_left hs1
    have he2s : e2 s = e1 (s - 1) := by
      simp only [e2, e1]
      by_cases hs2 : 2 ≤ s
      · rw [ite_eq_left hs2, ite_eq_left (by omega : 1 ≤ s - 1),
          show s - 2 = s - 1 - 1 by omega]
      · rw [ite_eq_right hs2, ite_eq_right (by omega : ¬ 1 ≤ s - 1)]
    rw [he1s, he2s]
    ring
  · have hs0 : s = 0 := by omega
    subst hs0
    have h10 : ¬ (1 : ℕ) ≤ 0 := by omega
    have h20 : ¬ (2 : ℕ) ≤ 0 := by omega
    rw [ite_eq_right h10]
    simp only [e1, e2]
    rw [ite_eq_right h10, ite_eq_right h20]
    ring

private lemma diff_poissonBinomialElemPoly_replaceTwo_line {n : ℕ} (q : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (m : ℕ) (sSum : ℝ) :
    ∃ A B : ℝ, ∀ t : ℝ,
      poissonBinomialElemPoly m (replaceTwo q i j t (sSum - t)) -
          poissonBinomialElemPoly (m - 1) (replaceTwo q i j t (sSum - t)) =
        A + B * (t * (sSum - t)) := by
  rcases poissonBinomialElemPoly_replaceTwo_affine q hij m with ⟨a0, a1, a2, ha⟩
  rcases poissonBinomialElemPoly_replaceTwo_affine q hij (m - 1) with ⟨b0, b1, b2, hb⟩
  refine ⟨(a0 - b0) + (a1 - b1) * sSum, a2 - b2, fun t ↦ ?_⟩
  rw [ha t (sSum - t), hb t (sSum - t)]
  have hsum : t + (sSum - t) = sSum := by ring
  rw [hsum]
  ring

private lemma continuous_poissonBinomialElemPoly {n : ℕ} (s : ℕ) :
    Continuous (fun q : Fin n → ℝ ↦ poissonBinomialElemPoly s q) := by
  simp_rw [poissonBinomialElemPoly_def]
  fun_prop

private lemma replaceTwo_line_eq_val {n m : ℕ} {μ val : ℝ} {q : Fin n → ℝ}
    (hq01 : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1) (hqsum : ∑ i : Fin n, q i = μ)
    {a b : Fin n} (ha0 : 0 < q a) (hb0 : 0 < q b) (hb1 : q b < 1)
    (hab : q a < q b)
    (hqval : poissonBinomialElemPoly m q - poissonBinomialElemPoly (m - 1) q = val)
    (hmax : ∀ r : Fin n → ℝ,
      (∀ k, r k ∈ Set.Icc (0 : ℝ) 1) → ∑ i : Fin n, r i = μ →
      poissonBinomialElemPoly m r - poissonBinomialElemPoly (m - 1) r ≤ val) :
    ∀ t : ℝ,
      poissonBinomialElemPoly m (replaceTwo q a b t (q a + q b - t)) -
        poissonBinomialElemPoly (m - 1) (replaceTwo q a b t (q a + q b - t)) = val := by
  have hab_ne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
  set sSum : ℝ := q a + q b
  set low : ℝ := max 0 (sSum - 1)
  have hlow_lt : low < q a := by
    rw [max_lt_iff]
    exact ⟨ha0, by linarith⟩
  have hq_lt_half : q a < sSum / 2 := by linarith
  have hlow_Icc : low ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  have hs_low_Icc : sSum - low ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [le_max_right (0 : ℝ) (sSum - 1)]⟩
  have hhalf_Icc : sSum / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have hlow_le : poissonBinomialElemPoly m (replaceTwo q a b low (sSum - low)) -
      poissonBinomialElemPoly (m - 1) (replaceTwo q a b low (sSum - low)) ≤ val :=
    hmax _ (fun k ↦ replaceTwo_mem_pi hq01 hab_ne hlow_Icc hs_low_Icc k (Set.mem_univ k))
      (by rw [sum_replaceTwo q hab_ne, hqsum]; ring)
  have hs_half_Icc : sSum - sSum / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have hhalf_le : poissonBinomialElemPoly m (replaceTwo q a b (sSum / 2) (sSum - sSum / 2)) -
      poissonBinomialElemPoly (m - 1) (replaceTwo q a b (sSum / 2) (sSum - sSum / 2)) ≤ val :=
    hmax _ (fun k ↦ replaceTwo_mem_pi hq01 hab_ne hhalf_Icc hs_half_Icc k (Set.mem_univ k))
      (by rw [sum_replaceTwo q hab_ne, hqsum]; ring)
  obtain ⟨cA, cB, hg⟩ := diff_poissonBinomialElemPoly_replaceTwo_line q hab_ne m sSum
  have hg_self : cA + cB * (q a * (sSum - q a)) = val := by
    have h1 := hg (q a)
    rw [show sSum - q a = q b by ring, replaceTwo_self q hab_ne] at h1
    rw [show sSum - q a = q b by ring]
    exact h1.symm.trans hqval
  have hid : ∀ t : ℝ, t * (sSum - t) = (sSum / 2) ^ 2 - (t - sSum / 2) ^ 2 := fun t ↦ by ring
  have hcB : cB = 0 := by
    rcases lt_trichotomy cB 0 with hcB | hcB | hcB
    · have hprod_lt : low * (sSum - low) < q a * (sSum - q a) := by
        rw [hid low, hid (q a)]
        nlinarith
      linarith [hg low, hlow_le, mul_lt_mul_of_neg_left hprod_lt hcB]
    · exact hcB
    · have hprod_gt : q a * (sSum - q a) < (sSum / 2) * (sSum - sSum / 2) := by
        rw [hid (q a), hid (sSum / 2)]
        nlinarith
      linarith [hg (sSum / 2), hhalf_le, mul_lt_mul_of_pos_left hprod_gt hcB]
  intro t
  rw [hg t, hcB, zero_mul, add_zero]
  rw [hcB, zero_mul, add_zero] at hg_self
  exact hg_self

private lemma binomialGenPoly_coeff_succ_lt {N m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ N) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hmean : (N : ℝ) * c ≤ (m : ℝ) - 1) :
    (binomialGenPoly N c).coeff m < (binomialGenPoly N c).coeff (m - 1) := by
  have hlt : m - 1 < N := by omega
  have hrec := coeff_binomialGenPoly_succ_mul hlt c
  have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  rw [hsucc] at hrec
  have hpos_coeff : 0 < (binomialGenPoly N c).coeff (m - 1) := by
    rw [coeff_binomialGenPoly]
    have hchoose : 0 < (N.choose (m - 1) : ℝ) := by exact_mod_cast Nat.choose_pos hlt.le
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    positivity
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hsucc
  rw [hm_cast] at hrec
  have hcoef_lt : ((N : ℝ) - ((m - 1 : ℕ) : ℝ)) * c < (m : ℝ) * (1 - c) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    nlinarith [h1c, hc0, hmean]
  have hmul_lt : (m : ℝ) * (1 - c) * (binomialGenPoly N c).coeff m <
      (m : ℝ) * (1 - c) * (binomialGenPoly N c).coeff (m - 1) := by
    rw [hrec]
    exact mul_lt_mul_of_pos_right hcoef_lt hpos_coeff
  have hm_pos : (0 : ℝ) < (m : ℝ) * (1 - c) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    positivity
  exact lt_of_mul_lt_mul_left hmul_lt hm_pos.le

private lemma f_le_zero_of_interior_const {n m : ℕ} (hm1 : 1 ≤ m) {q : Fin n → ℝ}
    (hq01 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hsum : ∑ k, q k ≤ (m : ℝ) - 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hint : ∀ k, 0 < q k → q k < 1 → q k = c) :
    poissonBinomialElemPoly m q - poissonBinomialElemPoly (m - 1) q ≤ 0 := by
  let qUnit : Fin n → unitInterval := fun k ↦ ⟨q k, hq01 k⟩
  have hqm : poissonBinomialElemPoly m q =
      (TauCeti.Probability.poissonBinomialMeasure qUnit).real {m} :=
    (poissonBinomialMeasure_real_singleton_eq_elemPoly qUnit m).symm
  have hqm1 : poissonBinomialElemPoly (m - 1) q =
      (TauCeti.Probability.poissonBinomialMeasure qUnit).real {m - 1} :=
    (poissonBinomialMeasure_real_singleton_eq_elemPoly qUnit (m - 1)).symm
  let S₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ qUnit k = 1
  let S_int : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ 0 < (qUnit k : ℝ) ∧ (qUnit k : ℝ) < 1
  set K₁ : ℕ := S₁.card
  set N : ℕ := S_int.card
  have hmean_split : ∑ k : Fin n, q k = (K₁ : ℝ) + (N : ℝ) * c := by
    have hpart : ∀ k : Fin n, q k =
        (if qUnit k = 1 then 1 else 0) +
          (if 0 < (qUnit k : ℝ) ∧ (qUnit k : ℝ) < 1 then c else 0) := by
      intro k
      rcases eq_or_lt_of_le (hq01 k).1 with h0 | h0
      · have hne1 : qUnit k ≠ 1 := fun h ↦ by
          have : q k = 1 := congrArg Subtype.val h
          linarith
        have hnot : ¬ (0 < (qUnit k : ℝ) ∧ (qUnit k : ℝ) < 1) := by
          simp [qUnit, ← h0]
        rw [ite_eq_right hne1, ite_eq_right hnot, ← h0, add_zero]
      · rcases eq_or_lt_of_le (hq01 k).2 with h1 | h1
        · have heq1 : qUnit k = 1 := Subtype.ext h1
          have hnot : ¬ (0 < (qUnit k : ℝ) ∧ (qUnit k : ℝ) < 1) := by
            simp [qUnit, h1]
          rw [ite_eq_left heq1, ite_eq_right hnot, h1, add_zero]
        · have hne1 : qUnit k ≠ 1 := fun h ↦ by
            have : q k = 1 := congrArg Subtype.val h
            linarith
          have hintk : 0 < (qUnit k : ℝ) ∧ (qUnit k : ℝ) < 1 := ⟨h0, h1⟩
          rw [ite_eq_right hne1, ite_eq_left hintk, zero_add, hint k h0 h1]
    have hs1 : ∑ k : Fin n, (if qUnit k = 1 then (1 : ℝ) else 0) = (K₁ : ℝ) := by
      simp [K₁, S₁]
    have hs2 : ∑ k : Fin n, (if 0 < (qUnit k : ℝ) ∧ (qUnit k : ℝ) < 1 then c else 0) =
        (N : ℝ) * c := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun k _ ↦ hpart k), Finset.sum_add_distrib, hs1, hs2]
  have hmap := poissonBinomialMeasure_eq_map_add_deterministic qUnit
  have hconst_sub :
      (fun i : {i : Fin n // 0 < (qUnit i : ℝ) ∧ (qUnit i : ℝ) < 1} ↦ qUnit i) =
        fun _ ↦ ⟨c, ⟨hc0.le, hc1.le⟩⟩ := by
    ext ⟨k, hk⟩
    exact hint k hk.1 hk.2
  have hpb_const :
      TauCeti.Probability.poissonBinomialMeasure
          (fun i : {i : Fin n // 0 < (qUnit i : ℝ) ∧ (qUnit i : ℝ) < 1} ↦ qUnit i) =
        binomial N ⟨c, ⟨hc0.le, hc1.le⟩⟩ := by
    rw [hconst_sub, TauCeti.Probability.poissonBinomialMeasure_const]
    congr 1
    rw [Fintype.card_subtype]
  have hmass_shift : ∀ s : ℕ,
      (TauCeti.Probability.poissonBinomialMeasure qUnit).real {s} =
        if K₁ ≤ s then (binomial N ⟨c, ⟨hc0.le, hc1.le⟩⟩).real {s - K₁} else 0 := by
    intro s
    rw [hmap, measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    by_cases hKs : K₁ ≤ s
    · rw [ite_eq_left hKs]
      have hpre : ((· + K₁) ⁻¹' ({s} : Set ℕ)) = {s - K₁} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      rw [hpre, hpb_const, measureReal_def]
    · rw [ite_eq_right hKs]
      have hpre : ((· + K₁) ⁻¹' ({s} : Set ℕ)) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        omega
      rw [hpre, measure_empty, ENNReal.toReal_zero]
  rw [hqm, hqm1]
  by_cases hN0 : N = 0
  · have hK₁_lt : K₁ < m := by
      have : (K₁ : ℝ) ≤ (m : ℝ) - 1 := by
        rw [hmean_split, hN0] at hsum
        simpa using hsum
      have : (K₁ : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hbin0 : (binomial N ⟨c, ⟨hc0.le, hc1.le⟩⟩).real {m - K₁} = 0 := by
      rw [hN0, binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : 0 < m - K₁)]
      simp
    rw [hmass_shift m, ite_eq_left hK₁_lt.le, hbin0, zero_sub, neg_nonpos]
    exact measureReal_nonneg
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hNc_pos : 0 < (N : ℝ) * c := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      positivity
    have hK₁_lt_m1 : K₁ < m - 1 := by
      have h1 : (K₁ : ℝ) < (m : ℝ) - 1 := by linarith [hmean_split, hsum, hNc_pos]
      have hm1' : (K₁ : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
        exact h1
      exact_mod_cast hm1'
    have hK₁_le_m : K₁ ≤ m := by omega
    have hK₁_le_m1 : K₁ ≤ m - 1 := hK₁_lt_m1.le
    rw [hmass_shift m, ite_eq_left hK₁_le_m, hmass_shift (m - 1), ite_eq_left hK₁_le_m1]
    set m' : ℕ := m - K₁
    have hm'_sub : m - 1 - K₁ = m' - 1 := by omega
    have hm'1 : 1 ≤ m' := by omega
    rw [hm'_sub]
    by_cases hm'N : m' ≤ N
    · rw [← coeff_binomialGenPoly_eq_binomial_real_singleton,
        ← coeff_binomialGenPoly_eq_binomial_real_singleton]
      have hNc_le : (N : ℝ) * c ≤ (m' : ℝ) - 1 := by
        have hm'cast : (m' : ℝ) = (m : ℝ) - (K₁ : ℝ) := Nat.cast_sub hK₁_le_m
        linarith [hmean_split, hsum, hm'cast]
      exact sub_nonpos.mpr (binomialGenPoly_coeff_succ_lt hm'1 hm'N hc0 hc1 hNc_le).le
    · have hltN : N < m' := Nat.lt_of_not_le hm'N
      have hbin0 : (binomial N ⟨c, ⟨hc0.le, hc1.le⟩⟩).real {m'} = 0 := by
        rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hltN]
        simp
      rw [hbin0, zero_sub, neg_nonpos]
      exact measureReal_nonneg

private lemma elemPoly_diff_nonpos_on_slice {n m : ℕ} (hm1 : 1 ≤ m) {μ : ℝ}
    (hμ_le : μ ≤ (m : ℝ) - 1)
    (hS_ne : ((Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∩
      {q | ∑ i : Fin n, q i = μ}).Nonempty) :
    ∀ q : Fin n → ℝ, (∀ k, q k ∈ Set.Icc (0 : ℝ) 1) → ∑ i : Fin n, q i = μ →
      poissonBinomialElemPoly m q - poissonBinomialElemPoly (m - 1) q ≤ 0 := by
  set f : (Fin n → ℝ) → ℝ := fun q ↦
    poissonBinomialElemPoly m q - poissonBinomialElemPoly (m - 1) q
  set Q : (Fin n → ℝ) → ℝ := fun q ↦ ∑ i : Fin n, (q i) ^ 2
  set S : Set (Fin n → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {q | ∑ i : Fin n, q i = μ}
  have hsum_cont : Continuous (fun q : Fin n → ℝ ↦ ∑ i : Fin n, q i) := by fun_prop
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (isClosed_eq hsum_cont continuous_const)
  have hf_cont : Continuous f :=
    (continuous_poissonBinomialElemPoly m).sub (continuous_poissonBinomialElemPoly (m - 1))
  have hQ_cont : Continuous Q := by fun_prop
  obtain ⟨q₀, hq₀S, hq₀max⟩ := hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn
  set M : ℝ := f q₀
  set A : Set (Fin n → ℝ) := S ∩ {q | f q = M}
  have hA_compact : IsCompact A := hS_compact.inter_right (isClosed_eq hf_cont continuous_const)
  obtain ⟨qStar, hqStarA, hqStar_max⟩ :=
    hA_compact.exists_isMaxOn ⟨q₀, hq₀S, rfl⟩ hQ_cont.continuousOn
  have hqStarS : qStar ∈ S := hqStarA.1
  have hqStar_f : f qStar = M := hqStarA.2
  have hqStar_maxf : IsMaxOn f S qStar := fun q hq ↦ (hq₀max hq).trans_eq hqStar_f.symm
  have hqStar_eq : ∀ i j : Fin n,
      0 < qStar i → qStar i < 1 → 0 < qStar j → qStar j < 1 → qStar i = qStar j := by
    intro i j hi0 hi1 hj0 hj1
    by_contra hne
    have hwlog : ∀ a b : Fin n,
        0 < qStar a → 0 < qStar b → qStar b < 1 → qStar a < qStar b → False := by
      intro a b ha0 hb0 hb1 hab
      have hab_ne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
      set sSum : ℝ := qStar a + qStar b
      set low : ℝ := max 0 (sSum - 1)
      have hlow_lt : low < qStar a := (max_lt_iff).mpr ⟨ha0, by linarith⟩
      have hlow_Icc : low ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
      have hs_low_Icc : sSum - low ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [le_max_right (0 : ℝ) (sSum - 1)]⟩
      have hlow_mem : replaceTwo qStar a b low (sSum - low) ∈ S := by
        refine ⟨replaceTwo_mem_pi (fun k ↦ hqStarS.1 k (Set.mem_univ k)) hab_ne
          hlow_Icc hs_low_Icc, ?_⟩
        change ∑ k, replaceTwo qStar a b low (sSum - low) k = μ
        have hqs : ∑ k, qStar k = μ := hqStarS.2
        rw [sum_replaceTwo qStar hab_ne, hqs]
        ring
      have hlow_f : f (replaceTwo qStar a b low (sSum - low)) = M :=
        replaceTwo_line_eq_val (fun k ↦ hqStarS.1 k (Set.mem_univ k)) hqStarS.2 ha0 hb0 hb1
          hab hqStar_f
          (fun r hr01 hrsum ↦ (hqStar_maxf ⟨fun k _ ↦ hr01 k, hrsum⟩).trans_eq hqStar_f) low
      have hQ_gt : Q qStar < Q (replaceTwo qStar a b low (sSum - low)) := by
        simp only [Q]
        rw [sum_sq_replaceTwo qStar hab_ne]
        have hid : ∀ t : ℝ, t ^ 2 + (sSum - t) ^ 2 = sSum ^ 2 / 2 + 2 * (t - sSum / 2) ^ 2 :=
          fun t ↦ by ring
        have h1 := hid low
        have h2 := hid (qStar a)
        rw [show sSum - qStar a = qStar b by ring] at h2
        have hq_lt_half : qStar a < sSum / 2 := by linarith
        nlinarith [hlow_lt, hq_lt_half]
      exact (not_le_of_gt hQ_gt) (hqStar_max ⟨hlow_mem, hlow_f⟩)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact False.elim (hwlog i j hi0 hj0 hj1 hlt)
    · exact False.elim (hwlog j i hj0 hi0 hi1 hgt)
  have hqStar_le_zero : M ≤ 0 := by
    have hqsum : ∑ k, qStar k = μ := hqStarS.2
    have hsum_le : ∑ k, qStar k ≤ (m : ℝ) - 1 := by linarith
    by_cases hex : ∃ i₀ : Fin n, 0 < qStar i₀ ∧ qStar i₀ < 1
    · rcases hex with ⟨i₀, hi0, hi1⟩
      rw [← hqStar_f]
      exact f_le_zero_of_interior_const hm1 (fun k ↦ hqStarS.1 k (Set.mem_univ k)) hsum_le
        hi0 hi1 (fun k hk0 hk1 ↦ hqStar_eq k i₀ hk0 hk1 hi0 hi1)
    · push Not at hex
      rw [← hqStar_f]
      exact f_le_zero_of_interior_const hm1 (fun k ↦ hqStarS.1 k (Set.mem_univ k)) hsum_le
        (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (fun k hk0 hk1 ↦ False.elim (lt_irrefl _ (lt_of_lt_of_le hk1 (hex k hk0))))
  intro q hq01 hqsum
  exact (hq₀max ⟨fun k _ ↦ hq01 k, hqsum⟩).trans hqStar_le_zero

private lemma lt_add_one_of_interior_poissonBinomial {n m : ℕ} (hn : 0 < n) (hm1 : 1 ≤ m)
    {p : Fin n → unitInterval} (hp_ioo : ∀ i, 0 < (p i : ℝ) ∧ (p i : ℝ) < 1)
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    (m : ℝ) < (∑ i : Fin n, (p i : ℝ)) + 1 := by
  by_contra! hle
  set μ : ℝ := ∑ i : Fin n, (p i : ℝ)
  set pReal : Fin n → ℝ := fun i ↦ (p i : ℝ)
  set f : (Fin n → ℝ) → ℝ := fun q ↦
    poissonBinomialElemPoly m q - poissonBinomialElemPoly (m - 1) q
  set Q : (Fin n → ℝ) → ℝ := fun q ↦ ∑ i : Fin n, (q i) ^ 2
  set S : Set (Fin n → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {q | ∑ i : Fin n, q i = μ}
  have hp_mem_S : pReal ∈ S := ⟨fun i _ ↦ (p i).property, rfl⟩
  have hsum_cont : Continuous (fun q : Fin n → ℝ ↦ ∑ i : Fin n, q i) := by fun_prop
  have hf_cont : Continuous f :=
    (continuous_poissonBinomialElemPoly m).sub (continuous_poissonBinomialElemPoly (m - 1))
  have hQ_cont : Continuous Q := by fun_prop
  have hf_all_nonpos : ∀ q ∈ S, f q ≤ 0 := fun q hqS ↦
    elemPoly_diff_nonpos_on_slice hm1 (by linarith) ⟨pReal, hp_mem_S⟩ q
      (fun k ↦ hqS.1 k (Set.mem_univ k)) hqS.2
  have hp_nonneg : 0 ≤ f pReal := by
    simp only [f]
    rw [← poissonBinomialMeasure_real_singleton_eq_elemPoly p m,
      ← poissonBinomialMeasure_real_singleton_eq_elemPoly p (m - 1)]
    exact sub_nonneg.mpr (isDiscreteMode_iff.mp hmode (m - 1))
  have hp_zero : f pReal = 0 := le_antisymm (hf_all_nonpos pReal hp_mem_S) hp_nonneg
  let epsFun : Fin n → ℝ := fun i ↦ min (p i : ℝ) (1 - (p i : ℝ))
  have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let eps : ℝ := Finset.inf' Finset.univ hn_ne epsFun
  have heps_pos : 0 < eps := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min (hp_ioo i).1 (sub_pos.mpr (hp_ioo i).2)
  have hp_eps : ∀ i : Fin n, eps ≤ pReal i ∧ pReal i ≤ 1 - eps := fun i ↦
    ⟨(Finset.inf'_le epsFun (Finset.mem_univ i)).trans (min_le_left _ _),
      by linarith [(Finset.inf'_le epsFun (Finset.mem_univ i)).trans (min_le_right _ _)]⟩
  let M_eps : Set (Fin n → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc eps (1 - eps)) ∩ {q | ∑ i : Fin n, q i = μ} ∩
      {q | f q = 0}
  have hp_mem_Meps : pReal ∈ M_eps := ⟨⟨fun i _ ↦ hp_eps i, rfl⟩, hp_zero⟩
  have hMeps_sub_S : M_eps ⊆ S := by
    intro q hq
    refine ⟨fun i _ ↦ ?_, hq.1.2⟩
    have hq_i := hq.1.1 i (Set.mem_univ i)
    exact ⟨heps_pos.le.trans hq_i.1, hq_i.2.trans (by linarith [heps_pos])⟩
  have hMeps_compact : IsCompact M_eps :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq hsum_cont continuous_const)).inter_right
      (isClosed_eq hf_cont continuous_const)
  obtain ⟨qMin, hqMin_mem, hqMin_min⟩ :=
    hMeps_compact.exists_isMinOn ⟨pReal, hp_mem_Meps⟩ hQ_cont.continuousOn
  have hqMin_const : ∀ i j : Fin n, qMin i = qMin j := by
    intro i j
    by_contra hne
    have hwlog : ∀ a b : Fin n, qMin a < qMin b → False := by
      intro a b hab
      have hab_ne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
      set sSum : ℝ := qMin a + qMin b
      have ha_eps : eps ≤ qMin a := (hqMin_mem.1.1 a (Set.mem_univ a)).1
      have ha_one_eps : qMin a ≤ 1 - eps := (hqMin_mem.1.1 a (Set.mem_univ a)).2
      have hb_eps : eps ≤ qMin b := (hqMin_mem.1.1 b (Set.mem_univ b)).1
      have hb_one_eps : qMin b ≤ 1 - eps := (hqMin_mem.1.1 b (Set.mem_univ b)).2
      have ha0 : 0 < qMin a := heps_pos.trans_le ha_eps
      have hb0 : 0 < qMin b := heps_pos.trans_le hb_eps
      have hb1 : qMin b < 1 := lt_of_le_of_lt hb_one_eps (by linarith [heps_pos])
      have hhalf_eps : sSum / 2 ∈ Set.Icc eps (1 - eps) :=
        ⟨by linarith [ha_eps, hb_eps], by linarith [ha_one_eps, hb_one_eps]⟩
      have hhalf_f : f (replaceTwo qMin a b (sSum / 2) (sSum / 2)) = 0 := by
        have hline := replaceTwo_line_eq_val
          (fun k ↦ (hMeps_sub_S hqMin_mem).1 k (Set.mem_univ k)) hqMin_mem.1.2
          ha0 hb0 hb1 hab hqMin_mem.2
          (fun r hr01 hrsum ↦ hf_all_nonpos r ⟨fun k _ ↦ hr01 k, hrsum⟩) (sSum / 2)
        have hhalf_eq : sSum - sSum / 2 = sSum / 2 := by ring
        rwa [hhalf_eq] at hline
      have hhalf_mem_Meps : replaceTwo qMin a b (sSum / 2) (sSum / 2) ∈ M_eps := by
        refine ⟨⟨replaceTwo_mem_pi (fun k ↦ hqMin_mem.1.1 k (Set.mem_univ k)) hab_ne
          hhalf_eps hhalf_eps, ?_⟩, hhalf_f⟩
        change ∑ k, replaceTwo qMin a b (sSum / 2) (sSum / 2) k = μ
        have hqms : ∑ k, qMin k = μ := hqMin_mem.1.2
        rw [sum_replaceTwo qMin hab_ne, hqms]
        ring
      have hQ_lt : Q (replaceTwo qMin a b (sSum / 2) (sSum / 2)) < Q qMin := by
        simp only [Q]
        rw [sum_sq_replaceTwo qMin hab_ne]
        have hdiff : (qMin a) ^ 2 + (qMin b) ^ 2 - ((sSum / 2) ^ 2 + (sSum / 2) ^ 2) =
            (qMin a - qMin b) ^ 2 / 2 := by
          simp only [sSum]
          ring
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne)]
      exact (not_le_of_gt hQ_lt) (hqMin_min hhalf_mem_Meps)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact False.elim (hwlog i j hlt)
    · exact False.elim (hwlog j i hgt)
  let i₀ : Fin n := ⟨0, hn⟩
  set c : ℝ := qMin i₀
  have hc_eps : eps ≤ c ∧ c ≤ 1 - eps := hqMin_mem.1.1 i₀ (Set.mem_univ i₀)
  have hc0 : 0 < c := heps_pos.trans_le hc_eps.1
  have hc1 : c < 1 := lt_of_le_of_lt hc_eps.2 (by linarith [heps_pos])
  have hqMin_eq_c : qMin = fun _ ↦ c := funext fun i ↦ hqMin_const i i₀
  have hmean_c : (n : ℝ) * c = μ := by
    have hsum := hqMin_mem.1.2
    rw [hqMin_eq_c] at hsum
    simpa [nsmul_eq_mul] using hsum
  have hm_le_n : m ≤ n := by
    have hsupp := (mem_Icc_of_isDiscreteMode_poissonBinomial hmode).2
    refine hsupp.trans ?_
    simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ p i ≠ 0))
  have hf_qMin : f qMin = (binomialGenPoly n c).coeff m - (binomialGenPoly n c).coeff (m - 1) := by
    simp only [f]
    rw [hqMin_eq_c]
    have hconst_pb : ∀ s : ℕ,
        poissonBinomialElemPoly s (fun _ : Fin n ↦ c) = (binomialGenPoly n c).coeff s := by
      intro s
      rw [poissonBinomialElemPoly_const, coeff_binomialGenPoly, Fintype.card_fin]
    rw [hconst_pb m, hconst_pb (m - 1)]
  have hlt : f qMin < 0 := by
    rw [hf_qMin, sub_lt_zero]
    exact binomialGenPoly_coeff_succ_lt hm1 hm_le_n hc0 hc1 (by linarith [hmean_c, hle])
  exact hlt.ne hqMin_mem.2

/-- Upper one-sided Darroch mode inequality for general Poisson–binomial laws: every discrete
mode $m$ of `TauCeti.Probability.poissonBinomialMeasure p` satisfies
$m < \sum_{i \in \iota} p_i + 1$. -/
theorem lt_add_one_of_isDiscreteMode_poissonBinomial {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m : ℕ}
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    (m : ℝ) < (∑ i : ι, (p i : ℝ)) + 1 := by
  set k₁ : ℕ := (Finset.univ.filter fun i ↦ p i = 1).card
  set I' : Type _ := {i : ι // 0 < (p i : ℝ) ∧ (p i : ℝ) < 1}
  set q : I' → unitInterval := fun i ↦ p i
  have hk₁_le : k₁ ≤ m := (mem_Icc_of_isDiscreteMode_poissonBinomial hmode).1
  have hmode_sub : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure q) (m - k₁) :=
    isDiscreteMode_poissonBinomial_sub_deterministic hmode
  have hsum_split : ∑ i : ι, (p i : ℝ) = (k₁ : ℝ) + ∑ i : I', (q i : ℝ) := by
    have hsp := sum_unitInterval_split p (fun i ↦ (p i : ℝ))
    have hS₁ : ∑ i ∈ Finset.univ.filter (fun i ↦ p i = 1), (p i : ℝ) = (k₁ : ℝ) := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i ↦ p i = 1), (p i : ℝ) = 1 := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hi, Set.Icc.coe_one]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hS₀ : ∑ i ∈ Finset.univ.filter (fun i ↦ p i = 0), (p i : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hi, Set.Icc.coe_zero]
    rw [hsp, hS₁, hS₀, add_zero]
  have hm_split : (m : ℝ) = (k₁ : ℝ) + ((m - k₁ : ℕ) : ℝ) := by
    have : m = k₁ + (m - k₁) := (Nat.add_sub_cancel' hk₁_le).symm
    exact_mod_cast this
  rw [hm_split, hsum_split]
  have hsub_lt : ((m - k₁ : ℕ) : ℝ) < (∑ i : I', (q i : ℝ)) + 1 := by
    by_cases hI' : IsEmpty I'
    · have hm0 : m - k₁ = 0 := by
        by_contra hne
        have hpos : 0 < (TauCeti.Probability.poissonBinomialMeasure q).real {0} := by
          rw [TauCeti.Probability.poissonBinomialMeasure_of_isEmpty q, measureReal_def]
          simp
        have hm0' : (TauCeti.Probability.poissonBinomialMeasure q).real {m - k₁} = 0 := by
          rw [TauCeti.Probability.poissonBinomialMeasure_of_isEmpty q, measureReal_def]
          simp [hne]
        have hle := (isDiscreteMode_iff.mp hmode_sub 0).trans_eq hm0'
        linarith
      rw [hm0, Nat.cast_zero]
      simp [Finset.sum_eq_zero]
    · rw [not_isEmpty_iff] at hI'
      set n : ℕ := Fintype.card I'
      have hn_pos : 0 < n := Fintype.card_pos
      let e : Fin n ≃ I' := (Fintype.equivFin I').symm
      let qFin : Fin n → unitInterval := fun i ↦ q (e i)
      have hmode_fin : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure qFin) (m - k₁) :=
        (isDiscreteMode_poissonBinomial_equiv_iff e q (m - k₁)).mpr hmode_sub
      have hsum_fin : ∑ i : Fin n, (qFin i : ℝ) = ∑ i : I', (q i : ℝ) :=
        e.sum_comp fun i ↦ (q i : ℝ)
      rw [← hsum_fin]
      rcases Nat.eq_zero_or_pos (m - k₁) with hm0 | hm1
      · rw [hm0, Nat.cast_zero]
        have hnonneg : 0 ≤ ∑ i : Fin n, (qFin i : ℝ) :=
          Finset.sum_nonneg fun i _ ↦ (qFin i).property.1
        linarith
      · exact lt_add_one_of_interior_poissonBinomial hn_pos hm1
          (fun i ↦ (e i).property) hmode_fin
  linarith

/-- Lower one-sided Darroch mode inequality for general Poisson–binomial laws: every discrete
mode $m$ of `TauCeti.Probability.poissonBinomialMeasure p` satisfies
$\sum_{i \in \iota} p_i - 1 < m$. -/
theorem sub_one_lt_of_isDiscreteMode_poissonBinomial {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m : ℕ}
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    (∑ i : ι, (p i : ℝ)) - 1 < (m : ℝ) := by
  have hm_le : m ≤ Fintype.card ι := by
    refine (mem_Icc_of_isDiscreteMode_poissonBinomial hmode).2.trans ?_
    exact Finset.card_filter_le _ _
  have hmode_symm := (isDiscreteMode_poissonBinomial_symm_iff hm_le).mpr hmode
  have hlt := lt_add_one_of_isDiscreteMode_poissonBinomial hmode_symm
  have hcast : ((Fintype.card ι - m : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (m : ℝ) :=
    Nat.cast_sub hm_le
  have hsum_symm : (∑ i : ι, (unitInterval.symm (p i) : ℝ)) =
      (Fintype.card ι : ℝ) - ∑ i : ι, (p i : ℝ) := by
    simp only [unitInterval.coe_symm_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hcast, hsum_symm] at hlt
  linarith

/-- General Darroch mode inequality for Poisson–binomial laws: for any finite parameter family
$p : \iota \to [0, 1]$ and any discrete mode $m \in \mathbb{N}$ of
`TauCeti.Probability.poissonBinomialMeasure p`, $|m - \sum_{i \in \iota} p_i| < 1$. -/
theorem abs_sub_mean_lt_one_of_isDiscreteMode_poissonBinomial {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m : ℕ}
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    |(m : ℝ) - ∑ i : ι, (p i : ℝ)| < 1 := by
  rw [abs_lt]
  exact ⟨by linarith [sub_one_lt_of_isDiscreteMode_poissonBinomial hmode],
    by linarith [lt_add_one_of_isDiscreteMode_poissonBinomial hmode]⟩

/-- Integer-mean uniqueness of discrete modes: if the Poisson–binomial mean
$\sum_{i \in \iota} p_i$ equals an integer $K \in \mathbb{N}$, then every discrete mode $m$ of
`TauCeti.Probability.poissonBinomialMeasure p` must equal $K$. -/
theorem eq_of_isDiscreteMode_poissonBinomial_of_sum_eq {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {m K : ℕ} (hsum : ∑ i : ι, (p i : ℝ) = (K : ℝ))
    (hmode : IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) m) :
    m = K := by
  have habs := abs_sub_mean_lt_one_of_isDiscreteMode_poissonBinomial hmode
  rw [hsum, abs_lt] at habs
  have h1 : (K : ℝ) < (m : ℝ) + 1 := by linarith [habs.1]
  have h2 : (m : ℝ) < (K : ℝ) + 1 := by linarith [habs.2]
  have h1' : K < m + 1 := by exact_mod_cast h1
  have h2' : m < K + 1 := by exact_mod_cast h2
  omega

/-- Integer-mean mode existence: if the Poisson–binomial mean $\sum_{i \in \iota} p_i$ equals an
integer $K \in \mathbb{N}$, then $K$ is a discrete mode of
`TauCeti.Probability.poissonBinomialMeasure p`. -/
theorem isDiscreteMode_poissonBinomial_of_sum_eq {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} {K : ℕ} (hsum : ∑ i : ι, (p i : ℝ) = (K : ℝ)) :
    IsDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p) K := by
  obtain ⟨m, hm⟩ := exists_isDiscreteMode (TauCeti.Probability.poissonBinomialMeasure p)
  rwa [← eq_of_isDiscreteMode_poissonBinomial_of_sum_eq hsum hm]

end HoeffdingAndDarroch

section Witnesses

private noncomputable def fin2OneThirdTwoThirds : Fin 2 → unitInterval :=
  ![⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩]

private lemma fin2OneThirdTwoThirds_real_singleton (k : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure fin2OneThirdTwoThirds).real {k} =
      if k = 0 then 2 / 9 else if k = 1 then 5 / 9 else if k = 2 then 2 / 9 else 0 := by
  have helem := poissonBinomialMeasure_real_singleton_eq_elemPoly fin2OneThirdTwoThirds k
  rw [helem, poissonBinomialElemPoly_def]
  rcases k with _ | _ | _ | k
  · norm_num [fin2OneThirdTwoThirds]
  · have hpc1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hpc1, Finset.sum_pair (by decide)]
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [hc0, hc1]
    norm_num [fin2OneThirdTwoThirds]
  · have hpc2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    rw [hpc2, Finset.sum_singleton, Finset.compl_univ, Finset.prod_empty, mul_one,
      Fin.prod_univ_two]
    norm_num [fin2OneThirdTwoThirds]
  · rw [Finset.powersetCard_eq_empty.mpr (by simp : Fintype.card (Fin 2) < k + 3),
      Finset.sum_empty]
    simp

/-- Positive non-binomial witness: on `Fin 2` with success probabilities $(1/3, 2/3)$, the
integer $m = 1$ (equal to the mean $1/3 + 2/3 = 1$) is a discrete mode. -/
theorem isDiscreteMode_poissonBinomial_fin2_one_third_two_thirds :
    IsDiscreteMode
      (TauCeti.Probability.poissonBinomialMeasure
        ![(⟨1 / 3, by norm_num⟩ : unitInterval), ⟨2 / 3, by norm_num⟩]) 1 := by
  refine isDiscreteMode_poissonBinomial_of_sum_eq (K := 1) ?_
  norm_num [Fin.sum_univ_two]

/-- Negative non-binomial witness: on `Fin 2` with success probabilities $(1/3, 2/3)$, $m = 0$ is
not a discrete mode. -/
theorem not_isDiscreteMode_poissonBinomial_fin2_one_third_two_thirds :
    ¬ IsDiscreteMode
      (TauCeti.Probability.poissonBinomialMeasure
        ![(⟨1 / 3, by norm_num⟩ : unitInterval), ⟨2 / 3, by norm_num⟩]) 0 := by
  intro hmode
  have h1 := eq_of_isDiscreteMode_poissonBinomial_of_sum_eq (K := 1)
    (by norm_num [Fin.sum_univ_two]) hmode
  omega

/-- Separation witness: the Poisson–binomial law on `Fin 2` with heterogeneous parameters
$(1/3, 2/3)$ does not coincide with any binomial distribution `ProbabilityTheory.binomial n q`. -/
theorem poissonBinomialMeasure_fin2_one_third_two_thirds_ne_binomial (n : ℕ) (q : unitInterval) :
    TauCeti.Probability.poissonBinomialMeasure
        ![(⟨1 / 3, by norm_num⟩ : unitInterval), ⟨2 / 3, by norm_num⟩] ≠
      binomial n q := by
  intro heq
  have h1 : (binomial n q).real {1} = 5 / 9 := by
    rw [← heq]
    exact (fin2OneThirdTwoThirds_real_singleton 1).trans (by norm_num)
  have h0 : (binomial n q).real {0} = 2 / 9 := by
    rw [← heq]
    exact (fin2OneThirdTwoThirds_real_singleton 0).trans (by norm_num)
  have h2 : (binomial n q).real {2} = 2 / 9 := by
    rw [← heq]
    exact (fin2OneThirdTwoThirds_real_singleton 2).trans (by norm_num)
  have h3 : (binomial n q).real {3} = 0 := by
    rw [← heq]
    exact (fin2OneThirdTwoThirds_real_singleton 3).trans (by norm_num)
  have hq_pos : 0 < (q : ℝ) := by
    by_contra hq0
    have hqeq0 : (q : ℝ) = 0 := le_antisymm (not_lt.mp hq0) q.property.1
    rw [binomial_real_singleton, hqeq0, zero_pow (by omega : 1 ≠ 0)] at h1
    norm_num at h1
  have hq_lt1 : (q : ℝ) < 1 := by
    by_contra hq1
    have hqeq1 : (q : ℝ) = 1 := le_antisymm q.property.2 (not_lt.mp hq1)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [binomial_real_singleton, Nat.choose_zero_succ] at h1
      norm_num at h1
    · rw [binomial_real_singleton, hqeq1, sub_self, Nat.sub_zero, zero_pow hn_pos.ne'] at h0
      norm_num at h0
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hlt)] at h2
    norm_num at h2
  have hn_lt3 : n < 3 := by
    by_contra hle3
    have hge3 : 3 ≤ n := not_lt.mp hle3
    have hc3 : 0 < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hge3
    have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq_lt1
    rw [binomial_real_singleton] at h3
    have hpos3 : 0 < (n.choose 3 : ℝ) * (q : ℝ) ^ 3 * (1 - (q : ℝ)) ^ (n - 3) := by positivity
    linarith
  have hn_eq2 : n = 2 := by omega
  subst hn_eq2
  rw [binomial_real_singleton] at h0 h1 h2
  norm_num at h0 h1 h2
  have hsq : 0 ≤ (2 * (q : ℝ) - 1) ^ 2 := sq_nonneg _
  linarith

end Witnesses

end ProbabilityTheory
