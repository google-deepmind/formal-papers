module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Analysis.Real.Sqrt

/-!
# Perfect Additive Complements and Mixed-Radix Structure

This module develops reusable theory on mixed-radix (Cantor) representations, general lower and
upper-tail bounds for asymptotic additive complements, and the De Bruijn–Fang–Sándor structural
classification of perfect additive complements on `ℕ`:

1. **Mixed-radix / Cantor numeral representation (`Nat.mixedRadixProd`, `Nat.mixedRadixEval`,
   `Set.mixedRadixEvenSet`, `Set.mixedRadixOddSet`)**: finite radix products
   `∏ i < k, m i`, finitely supported digit evaluations `∑ i, d i * mixedRadixProd m i`, unique
   representation when `∀ i, 2 ≤ m i`, even- and odd-indexed Cantor complements, maximal prefix
   elements (`Nat.mixedRadixEvenPrefixMax`, `Nat.mixedRadixOddPrefixMax`), exact prefix counting
   formulas, and single-step digit-increment counting identities.
2. **General `Set.IsAdditiveComplement` bounds**: nonemptiness, linear counting lower bound
   `x - c ≤ A(x) B(x)`, `EReal` limit inferior bound `1 ≤ liminf A(x) B(x) / x`, and upper-half
   overflow lower bound `(A(X) - A(X / 2)) * (B(X) - B(X / 2)) ≤ T_{A,B}(X)`.
3. **Perfect additive complements (`Set.IsPerfectAdditiveComplement`)**: pairs `A, B ⊆ ℕ` with
   `sumRepCount A B n = 1` for every `n : ℕ`, basic membership/symmetry/decimation properties,
   the prime factorization reduction step (`Set.IsPerfectAdditiveComplement.factor_step`), the
   De Bruijn–Fang–Sándor structure theorem
   (`Set.IsPerfectAdditiveComplement.eq_mixedRadix_of_infinite`) classifying infinite perfect
   additive complements as `(mixedRadixEvenSet m, mixedRadixOddSet m)` up to order, the
   divergence of `max (A(x), B(x)) / √x` when one factor is finite, and concrete positive and
   negative witnesses.

## Main declarations

- `Nat.mixedRadixProd`, `Nat.mixedRadixProd_def`, `Nat.mixedRadixProd_zero`,
  `Nat.mixedRadixProd_succ`, `Nat.mixedRadixProd_pos`, `Nat.mixedRadixProd_mono`,
  `Nat.two_pow_le_mixedRadixProd`, `Nat.one_add_sum_pred_mul_mixedRadixProd`: mixed-radix place
  values.
- `Nat.mixedRadixEval`, `Nat.mixedRadixEval_def`, `Nat.mixedRadixEval_zero`,
  `Nat.mixedRadixEval_single`, `Nat.mixedRadixEval_lt_mixedRadixProd`, `Nat.injOn_mixedRadixEval`,
  `Nat.existsUnique_mixedRadixEval`: mixed-radix evaluation and unique representation.
- `Set.mixedRadixEvenSet`, `Set.mixedRadixEvenSet_def`, `Set.mem_mixedRadixEvenSet_iff`,
  `Set.zero_mem_mixedRadixEvenSet`, `Set.mixedRadixEvenSet_infinite`,
  `Set.mixedRadixOddSet`, `Set.mixedRadixOddSet_def`, `Set.mem_mixedRadixOddSet_iff`,
  `Set.zero_mem_mixedRadixOddSet`, `Set.mixedRadixOddSet_infinite`: even- and odd-indexed Cantor
  complement sets.
- `Nat.mixedRadixEvenPrefixMax`, `Nat.mixedRadixEvenPrefixMax_def`,
  `Nat.mixedRadixEvenPrefixMax_zero`, `Set.mixedRadixEvenPrefixMax_mem`,
  `Nat.mixedRadixEvenPrefixMax_pos`, `Nat.tendsto_mixedRadixEvenPrefixMax_atTop`,
  `Nat.mixedRadixOddPrefixMax`, `Nat.mixedRadixOddPrefixMax_def`,
  `Nat.mixedRadixOddPrefixMax_zero`, `Set.mixedRadixOddPrefixMax_mem`,
  `Nat.mixedRadixOddPrefixMax_pos`, `Nat.tendsto_mixedRadixOddPrefixMax_atTop`,
  `Set.natCount_mixedRadixEvenSet_prefixMax`, `Set.natCount_mixedRadixOddSet_prefixMax`,
  `Nat.mixedRadixEval_even_ge`, `Set.natCount_mixedRadixEvenSet_le`,
  `Set.natCount_mixedRadixEvenSet_add_step`, `Nat.mixedRadixEval_odd_ge`,
  `Set.natCount_mixedRadixOddSet_le`, `Set.natCount_mixedRadixOddSet_add_step`: prefix maxima,
  exact prefix counts, and single-step increment formulas.
- `Set.IsAdditiveComplement.nonempty_left`, `Set.IsAdditiveComplement.nonempty_right`,
  `Set.IsAdditiveComplement.exists_linear_lower_bound`,
  `Set.IsAdditiveComplement.one_le_liminf_prod_div`,
  `Set.upper_half_product_le_upperTailCount`: general bounds for additive complements.
- `Set.IsPerfectAdditiveComplement`, `Set.isPerfectAdditiveComplement_def`,
  `Set.isPerfectAdditiveComplement_iff`, `Set.IsPerfectAdditiveComplement.symm`,
  `Set.isPerfectAdditiveComplement_comm`, `Set.IsPerfectAdditiveComplement.isAdditiveComplement`,
  `Set.IsPerfectAdditiveComplement.zero_mem_left`,
  `Set.IsPerfectAdditiveComplement.zero_mem_right`, `Set.IsPerfectAdditiveComplement.one_mem_xor`,
  `Set.isPerfectAdditiveComplement_singleton_zero_univ`,
  `Set.IsPerfectAdditiveComplement.factor_step`,
  `Set.IsPerfectAdditiveComplement.eq_mixedRadix_of_infinite`,
  `Set.isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet`,
  `Set.IsPerfectAdditiveComplement.tendsto_max_div_sqrt_of_finite`: perfect additive
  complements and the De Bruijn–Fang–Sándor classification.
- `Set.isPerfectAdditiveComplement_mixedRadix_binary`,
  `Set.not_isPerfectAdditiveComplement_even_odd_zero`: concrete positive and negative witnesses.

## References

* Jin-Hui Fang, Csaba Sándor, *On function $SX$ of additive complements*, arXiv:2210.09680
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Mixed-radix products and evaluations -/

section MixedRadix

/-- Mixed-radix place value `∏ i ∈ Finset.range k, m i`. -/
def mixedRadixProd (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, m i

/-- Definitional unfolding of `Nat.mixedRadixProd`. -/
theorem mixedRadixProd_def (m : ℕ → ℕ) (k : ℕ) :
    mixedRadixProd m k = ∏ i ∈ Finset.range k, m i := rfl

@[simp, grind =]
theorem mixedRadixProd_zero (m : ℕ → ℕ) : mixedRadixProd m 0 = 1 := by
  simp [mixedRadixProd_def]

/-- Successor recurrence for `Nat.mixedRadixProd`. -/
theorem mixedRadixProd_succ (m : ℕ → ℕ) (k : ℕ) :
    mixedRadixProd m (k + 1) = mixedRadixProd m k * m k := by
  simp [mixedRadixProd_def, Finset.prod_range_succ]

private lemma mixedRadixProd_shift (m : ℕ → ℕ) (k i : ℕ) :
    mixedRadixProd (fun j ↦ m (k + j)) (i + 1) =
      m k * mixedRadixProd (fun j ↦ m (k + 1 + j)) i := by
  induction i with
  | zero => simp [mixedRadixProd_succ]
  | succ i ih =>
    rw [mixedRadixProd_succ, ih, mul_assoc, show k + (i + 1) = k + 1 + i by omega,
      ← mixedRadixProd_succ]

/-- Positivity of `Nat.mixedRadixProd` when all radices below `k` are positive. -/
theorem mixedRadixProd_pos {m : ℕ → ℕ} {k : ℕ} (hm : ∀ i < k, 0 < m i) :
    0 < mixedRadixProd m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mixedRadixProd_succ]
    exact Nat.mul_pos (ih fun i hi ↦ hm i (Nat.lt_succ_of_lt hi)) (hm k (Nat.lt_succ_self k))

/-- Monotonicity of `Nat.mixedRadixProd` when all radices are at least `1`. -/
theorem mixedRadixProd_mono {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) {j k : ℕ} (hjk : j ≤ k) :
    mixedRadixProd m j ≤ mixedRadixProd m k := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · rw [mixedRadixProd_succ]
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_mul_of_pos_right _ (hm k))

/-- Exponential lower bound `2 ^ k ≤ mixedRadixProd m k` when `∀ i, 2 ≤ m i`. -/
theorem two_pow_le_mixedRadixProd {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (k : ℕ) :
    2 ^ k ≤ mixedRadixProd m k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mixedRadixProd_succ]; exact Nat.mul_le_mul ih (hm k)

/-- Telescoping identity `1 + ∑ i < k, (m i - 1) * mixedRadixProd m i = mixedRadixProd m k`. -/
theorem one_add_sum_pred_mul_mixedRadixProd {m : ℕ → ℕ} {k : ℕ} (hm : ∀ i < k, 1 ≤ m i) :
    1 + ∑ i ∈ Finset.range k, (m i - 1) * mixedRadixProd m i = mixedRadixProd m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih fun i hi ↦ hm i (Nat.lt_succ_of_lt hi),
      mixedRadixProd_succ]
    have hmk : 1 ≤ m k := hm k (Nat.lt_succ_self k)
    calc mixedRadixProd m k + (m k - 1) * mixedRadixProd m k
        = (1 + (m k - 1)) * mixedRadixProd m k := by ring
      _ = m k * mixedRadixProd m k := by rw [Nat.add_sub_of_le hmk]
      _ = mixedRadixProd m k * m k := mul_comm _ _

/-- Mixed-radix evaluation of a finitely supported digit sequence `d : ℕ →₀ ℕ` with radices
`m : ℕ → ℕ`. -/
def mixedRadixEval (m : ℕ → ℕ) (d : ℕ →₀ ℕ) : ℕ :=
  d.sum fun i c ↦ c * mixedRadixProd m i

/-- Definitional unfolding of `Nat.mixedRadixEval`. -/
theorem mixedRadixEval_def (m : ℕ → ℕ) (d : ℕ →₀ ℕ) :
    mixedRadixEval m d = d.sum fun i c ↦ c * mixedRadixProd m i := rfl

@[simp]
theorem mixedRadixEval_zero (m : ℕ → ℕ) : mixedRadixEval m 0 = 0 := by
  simp [mixedRadixEval_def]

@[simp]
theorem mixedRadixEval_single (m : ℕ → ℕ) (i c : ℕ) :
    mixedRadixEval m (Finsupp.single i c) = c * mixedRadixProd m i := by
  simp [mixedRadixEval_def]

private lemma mixedRadixEval_add (m : ℕ → ℕ) (d₁ d₂ : ℕ →₀ ℕ) :
    mixedRadixEval m (d₁ + d₂) = mixedRadixEval m d₁ + mixedRadixEval m d₂ := by
  rw [mixedRadixEval_def, mixedRadixEval_def, mixedRadixEval_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

private lemma mixedRadixEval_mono_of_le {m : ℕ → ℕ} {d₁ d₂ : ℕ →₀ ℕ} (h : ∀ i, d₁ i ≤ d₂ i) :
    mixedRadixEval m d₁ ≤ mixedRadixEval m d₂ := by
  rw [mixedRadixEval_def, mixedRadixEval_def,
    Finsupp.sum_of_support_subset d₁ Finset.subset_union_left
      (fun i c ↦ c * mixedRadixProd m i) (fun _ _ ↦ zero_mul _),
    Finsupp.sum_of_support_subset d₂ Finset.subset_union_right
      (fun i c ↦ c * mixedRadixProd m i) (fun _ _ ↦ zero_mul _)]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (h i)

/-- Strict place-value bound for a mixed-radix digit vector supported below `k`. -/
theorem mixedRadixEval_lt_mixedRadixProd {m : ℕ → ℕ} {d : ℕ →₀ ℕ} {k : ℕ}
    (hd : ∀ i, d i < m i) (hsupp : ∀ i ≥ k, d i = 0) (hm : ∀ i < k, 0 < m i) :
    mixedRadixEval m d < mixedRadixProd m k := by
  have hsub : d.support ⊆ Finset.range k := fun i hi ↦ by
    rw [Finset.mem_range]; by_contra hge
    exact (Finsupp.mem_support_iff.mp hi) (hsupp i (Nat.not_lt.mp hge))
  have hle : mixedRadixEval m d ≤ ∑ i ∈ Finset.range k, (m i - 1) * mixedRadixProd m i := by
    rw [mixedRadixEval_def, Finsupp.sum_of_support_subset d hsub
      (fun i c ↦ c * mixedRadixProd m i) fun _ _ ↦ zero_mul _]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hd i))
  have htel := one_add_sum_pred_mul_mixedRadixProd fun i hi ↦ Nat.succ_le_of_lt (hm i hi)
  omega

private lemma mixedRadixEval_lt_of_top_lt {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {d₁ d₂ : ℕ →₀ ℕ}
    (hd₁ : ∀ i, d₁ i < m i) {k : ℕ} (hk : d₁ k < d₂ k) (htop : ∀ i > k, d₁ i = d₂ i) :
    mixedRadixEval m d₁ < mixedRadixEval m d₂ := by
  have hsplit : ∀ d : ℕ →₀ ℕ,
      d = d.filter (· < k) + Finsupp.single k (d k) + d.filter (k < ·) := fun d ↦ by
    ext i; simp only [add_apply, Finsupp.filter_apply, Finsupp.single_apply]
    split_ifs <;> simp_all <;> omega
  have hhi : d₁.filter (k < ·) = d₂.filter (k < ·) := by
    ext i; simp only [Finsupp.filter_apply]; split_ifs with h
    · exact htop i h
    · rfl
  have hlow : mixedRadixEval m (d₁.filter (· < k)) < mixedRadixProd m k := by
    refine mixedRadixEval_lt_mixedRadixProd (fun i ↦ ?_) (fun i hi ↦ ?_) fun i _ ↦ hm i
    · simp only [Finsupp.filter_apply]; split_ifs
      · exact hd₁ i
      · exact hm i
    · simp only [Finsupp.filter_apply, ite_eq_right_iff]; intro hlt; omega
  rw [hsplit d₁, hsplit d₂, mixedRadixEval_add, mixedRadixEval_add, mixedRadixEval_add,
    mixedRadixEval_add, mixedRadixEval_single, mixedRadixEval_single, hhi]
  have hmul : (d₁ k + 1) * mixedRadixProd m k ≤ d₂ k * mixedRadixProd m k :=
    Nat.mul_le_mul_right _ hk
  have hstep : mixedRadixEval m (d₁.filter (· < k)) + d₁ k * mixedRadixProd m k <
      d₂ k * mixedRadixProd m k := by
    calc mixedRadixEval m (d₁.filter (· < k)) + d₁ k * mixedRadixProd m k
        < mixedRadixProd m k + d₁ k * mixedRadixProd m k := Nat.add_lt_add_right hlow _
      _ = (d₁ k + 1) * mixedRadixProd m k := by ring
      _ ≤ d₂ k * mixedRadixProd m k := hmul
  omega

private lemma exists_max_diff_of_ne {d₁ d₂ : ℕ →₀ ℕ} (hne : d₁ ≠ d₂) :
    ∃ k : ℕ, d₁ k ≠ d₂ k ∧ ∀ i > k, d₁ i = d₂ i := by
  let S : Finset ℕ := (d₁.support ∪ d₂.support).filter fun i ↦ d₁ i ≠ d₂ i
  have hmem_S : ∀ i, d₁ i ≠ d₂ i → i ∈ S := fun i hdiff ↦ Finset.mem_filter.mpr
    ⟨by rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
        by_contra hboth; push Not at hboth; exact hdiff (hboth.1.trans hboth.2.symm), hdiff⟩
  have hS : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne; ext i; by_contra hdiff
    have := hmem_S i hdiff; rw [hempty] at this; exact Finset.notMem_empty i this
  exact ⟨S.max' hS, (Finset.mem_filter.mp (S.max'_mem hS)).2,
    fun i hi ↦ by by_contra hdiff; exact (Nat.not_le.mpr hi) (S.le_max' i (hmem_S i hdiff))⟩

/-- Injectivity of `Nat.mixedRadixEval m` on bounded digit sequences when `∀ i, 2 ≤ m i`. -/
theorem injOn_mixedRadixEval {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    Set.InjOn (mixedRadixEval m) {d : ℕ →₀ ℕ | ∀ i, d i < m i} := by
  intro d₁ hd₁ d₂ hd₂ heq
  by_contra hne
  obtain ⟨k, hkne, htop⟩ := exists_max_diff_of_ne hne
  have hm0 : ∀ i, 0 < m i := fun i ↦ Nat.zero_lt_of_lt (hm i)
  rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
  · exact (mixedRadixEval_lt_of_top_lt hm0 hd₁ hlt htop).ne heq
  · exact (mixedRadixEval_lt_of_top_lt hm0 hd₂ hgt fun i hi ↦ (htop i hi).symm).ne heq.symm

/-- Unique mixed-radix representation of every natural number when `∀ i, 2 ≤ m i`. -/
theorem existsUnique_mixedRadixEval {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (n : ℕ) :
    ∃! d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ mixedRadixEval m d = n := by
  have hex_lt : ∀ k : ℕ, ∀ r < mixedRadixProd m k,
      ∃ d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ (∀ i ≥ k, d i = 0) ∧ mixedRadixEval m d = r := by
    intro k; induction k with
    | zero =>
      intro r hr; rw [mixedRadixProd_zero] at hr; obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
      exact ⟨0, fun i ↦ Nat.zero_lt_of_lt (hm i), fun _ _ ↦ rfl, mixedRadixEval_zero m⟩
    | succ k ih =>
      intro r hr; rw [mixedRadixProd_succ] at hr
      have hPk : 0 < mixedRadixProd m k := mixedRadixProd_pos fun i _ ↦ Nat.zero_lt_of_lt (hm i)
      obtain ⟨d₀, hd₀_lt, hd₀_supp, hd₀_eval⟩ := ih (r % mixedRadixProd m k) (Nat.mod_lt r hPk)
      have hq : r / mixedRadixProd m k < m k :=
        (Nat.div_lt_iff_lt_mul hPk).mpr (by rw [mul_comm]; exact hr)
      refine ⟨d₀ + Finsupp.single k (r / mixedRadixProd m k), fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · rw [add_apply, Finsupp.single_apply]; split_ifs with hik
        · rw [hik, hd₀_supp k le_rfl, zero_add]; exact hq
        · rw [add_zero]; exact hd₀_lt i
      · rw [add_apply, Finsupp.single_apply]
        have hik : i ≠ k := by omega
        simp [hik, hd₀_supp i (by omega)]
      · rw [mixedRadixEval_add, mixedRadixEval_single, hd₀_eval]
        exact Nat.mod_add_div' r (mixedRadixProd m k)
  obtain ⟨d, hd_lt, _, hd_eval⟩ := hex_lt n n
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_le_mixedRadixProd hm n))
  exact ⟨d, ⟨hd_lt, hd_eval⟩, fun e ⟨he_lt, he_eval⟩ ↦
    injOn_mixedRadixEval hm he_lt hd_lt (he_eval.trans hd_eval.symm)⟩

private lemma le_of_mixedRadixEval_le {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) {e d : ℕ →₀ ℕ}
    (hd : ∀ i, d i < m i) (hle : mixedRadixEval m e ≤ mixedRadixEval m d) (K : ℕ)
    (hK : ∀ i > K, d i = 0) :
    (∀ i > K, e i = 0) ∧ e K ≤ d K := by
  by_cases hed : e = d
  · subst hed; exact ⟨hK, le_rfl⟩
  · obtain ⟨k, hkne, htop⟩ := exists_max_diff_of_ne hed
    have hlt : e k < d k := by
      rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
      · exact hlt
      · exact absurd hle (Nat.not_le.mpr
          (mixedRadixEval_lt_of_top_lt hm hd hgt fun i hi ↦ (htop i hi).symm))
    have hkK : k ≤ K := by by_contra hgt; have := hK k (Nat.not_le.mp hgt); omega
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [htop i (Nat.lt_of_le_of_lt hkK hi), hK i hi]
    rcases Nat.eq_or_lt_of_le hkK with rfl | hltK
    · exact hlt.le
    · rw [htop K hltK]

/-- Maximal even-digit prefix value
`∑ i ∈ Finset.range s, (m (2 * i) - 1) * mixedRadixProd m (2 * i)`. -/
def mixedRadixEvenPrefixMax (m : ℕ → ℕ) (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, (m (2 * i) - 1) * mixedRadixProd m (2 * i)

/-- Definitional unfolding of `Nat.mixedRadixEvenPrefixMax`. -/
theorem mixedRadixEvenPrefixMax_def (m : ℕ → ℕ) (s : ℕ) :
    mixedRadixEvenPrefixMax m s =
      ∑ i ∈ Finset.range s, (m (2 * i) - 1) * mixedRadixProd m (2 * i) := rfl

@[simp]
theorem mixedRadixEvenPrefixMax_zero (m : ℕ → ℕ) : mixedRadixEvenPrefixMax m 0 = 0 := by
  simp [mixedRadixEvenPrefixMax_def]

/-- Maximal odd-digit prefix value
`∑ i ∈ Finset.range s, (m (2 * i + 1) - 1) * mixedRadixProd m (2 * i + 1)`. -/
def mixedRadixOddPrefixMax (m : ℕ → ℕ) (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, (m (2 * i + 1) - 1) * mixedRadixProd m (2 * i + 1)

/-- Definitional unfolding of `Nat.mixedRadixOddPrefixMax`. -/
theorem mixedRadixOddPrefixMax_def (m : ℕ → ℕ) (s : ℕ) :
    mixedRadixOddPrefixMax m s =
      ∑ i ∈ Finset.range s, (m (2 * i + 1) - 1) * mixedRadixProd m (2 * i + 1) := rfl

@[simp]
theorem mixedRadixOddPrefixMax_zero (m : ℕ → ℕ) : mixedRadixOddPrefixMax m 0 = 0 := by
  simp [mixedRadixOddPrefixMax_def]

private lemma mixedRadixParityPrefixMax_ge_pow {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (b s : ℕ) (hs : 1 ≤ s) :
    2 ^ (2 * (s - 1) + b) ≤
      ∑ i ∈ Finset.range s, (m (2 * i + b) - 1) * mixedRadixProd m (2 * i + b) := by
  have hsingle : (m (2 * (s - 1) + b) - 1) * mixedRadixProd m (2 * (s - 1) + b) ≤
      ∑ i ∈ Finset.range s, (m (2 * i + b) - 1) * mixedRadixProd m (2 * i + b) :=
    Finset.single_le_sum
      (fun i _ ↦ Nat.zero_le ((m (2 * i + b) - 1) * mixedRadixProd m (2 * i + b)))
      (Finset.mem_range.mpr (by omega))
  have hm1 : 1 ≤ m (2 * (s - 1) + b) - 1 := by have := hm (2 * (s - 1) + b); omega
  have hmul : mixedRadixProd m (2 * (s - 1) + b) ≤
      (m (2 * (s - 1) + b) - 1) * mixedRadixProd m (2 * (s - 1) + b) := by
    simpa using Nat.mul_le_mul_right (mixedRadixProd m (2 * (s - 1) + b)) hm1
  exact (two_pow_le_mixedRadixProd hm _).trans (hmul.trans hsingle)

/-- Positivity of `Nat.mixedRadixEvenPrefixMax m s` for `1 ≤ s` when `∀ i, 2 ≤ m i`. -/
theorem mixedRadixEvenPrefixMax_pos {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ} (hs : 1 ≤ s) :
    0 < mixedRadixEvenPrefixMax m s :=
  lt_of_lt_of_le (pow_pos (by decide) _) (mixedRadixParityPrefixMax_ge_pow hm 0 s hs)

/-- Positivity of `Nat.mixedRadixOddPrefixMax m s` for `1 ≤ s` when `∀ i, 2 ≤ m i`. -/
theorem mixedRadixOddPrefixMax_pos {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {s : ℕ} (hs : 1 ≤ s) :
    0 < mixedRadixOddPrefixMax m s :=
  lt_of_lt_of_le (pow_pos (by decide) _) (mixedRadixParityPrefixMax_ge_pow hm 1 s hs)

/-- Divergence of `Nat.mixedRadixEvenPrefixMax m` to `+∞` when `∀ i, 2 ≤ m i`. -/
theorem tendsto_mixedRadixEvenPrefixMax_atTop {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    Filter.Tendsto (mixedRadixEvenPrefixMax m) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun N ↦ ⟨N + 1, fun s hs ↦ ?_⟩
  exact (Nat.le_trans (by omega) Nat.lt_two_pow_self.le).trans
    (mixedRadixParityPrefixMax_ge_pow hm 0 s (by omega))

/-- Divergence of `Nat.mixedRadixOddPrefixMax m` to `+∞` when `∀ i, 2 ≤ m i`. -/
theorem tendsto_mixedRadixOddPrefixMax_atTop {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    Filter.Tendsto (mixedRadixOddPrefixMax m) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun N ↦ ⟨N + 1, fun s hs ↦ ?_⟩
  exact (Nat.le_trans (by omega) Nat.lt_two_pow_self.le).trans
    (mixedRadixParityPrefixMax_ge_pow hm 1 s (by omega))

private lemma mixedRadixEval_single_le (m : ℕ → ℕ) (d : ℕ →₀ ℕ) (j : ℕ) :
    d j * mixedRadixProd m j ≤ mixedRadixEval m d := by
  by_cases hj : j ∈ d.support
  · rw [mixedRadixEval_def, Finsupp.sum]
    exact Finset.single_le_sum (fun a _ ↦ Nat.zero_le (d a * mixedRadixProd m a)) hj
  · rw [Finsupp.notMem_support_iff.mp hj, zero_mul]; exact Nat.zero_le _

/-- Lower bound on `Nat.mixedRadixEval m d` from its `2 * k` digit. -/
theorem mixedRadixEval_even_ge (m : ℕ → ℕ) (d : ℕ →₀ ℕ) (k : ℕ) :
    d (2 * k) * mixedRadixProd m (2 * k) ≤ mixedRadixEval m d :=
  mixedRadixEval_single_le m d (2 * k)

/-- Lower bound on `Nat.mixedRadixEval m d` from its `2 * k + 1` digit. -/
theorem mixedRadixEval_odd_ge (m : ℕ → ℕ) (d : ℕ →₀ ℕ) (k : ℕ) :
    d (2 * k + 1) * mixedRadixProd m (2 * k + 1) ≤ mixedRadixEval m d :=
  mixedRadixEval_single_le m d (2 * k + 1)

end MixedRadix

end Nat

namespace Set

/-! ### 2. Even and odd Cantor complement sets and exact counting -/

section CantorSets

/-- Even-indexed mixed-radix Cantor set: natural numbers whose `m`-adic expansion has zero odd
digits. -/
def mixedRadixEvenSet (m : ℕ → ℕ) : Set ℕ :=
  {n | ∃ d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ (∀ i, d (2 * i + 1) = 0) ∧ Nat.mixedRadixEval m d = n}

/-- Definitional unfolding of `Set.mixedRadixEvenSet`. -/
theorem mixedRadixEvenSet_def (m : ℕ → ℕ) :
    mixedRadixEvenSet m =
      {n | ∃ d : ℕ →₀ ℕ,
        (∀ i, d i < m i) ∧ (∀ i, d (2 * i + 1) = 0) ∧ Nat.mixedRadixEval m d = n} := rfl

/-- Membership characterization for `Set.mixedRadixEvenSet`. -/
theorem mem_mixedRadixEvenSet_iff {m : ℕ → ℕ} {n : ℕ} :
    n ∈ mixedRadixEvenSet m ↔
      ∃ d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ (∀ i, d (2 * i + 1) = 0) ∧ Nat.mixedRadixEval m d = n :=
  Iff.rfl

/-- Odd-indexed mixed-radix Cantor set: natural numbers whose `m`-adic expansion has zero even
digits. -/
def mixedRadixOddSet (m : ℕ → ℕ) : Set ℕ :=
  {n | ∃ d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ (∀ i, d (2 * i) = 0) ∧ Nat.mixedRadixEval m d = n}

/-- Definitional unfolding of `Set.mixedRadixOddSet`. -/
theorem mixedRadixOddSet_def (m : ℕ → ℕ) :
    mixedRadixOddSet m =
      {n | ∃ d : ℕ →₀ ℕ,
        (∀ i, d i < m i) ∧ (∀ i, d (2 * i) = 0) ∧ Nat.mixedRadixEval m d = n} := rfl

/-- Membership characterization for `Set.mixedRadixOddSet`. -/
theorem mem_mixedRadixOddSet_iff {m : ℕ → ℕ} {n : ℕ} :
    n ∈ mixedRadixOddSet m ↔
      ∃ d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ (∀ i, d (2 * i) = 0) ∧ Nat.mixedRadixEval m d = n :=
  Iff.rfl

@[simp]
theorem zero_mem_mixedRadixEvenSet {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) :
    0 ∈ mixedRadixEvenSet m :=
  ⟨0, hm, fun _ ↦ rfl, Nat.mixedRadixEval_zero m⟩

@[simp]
theorem zero_mem_mixedRadixOddSet {m : ℕ → ℕ} (hm : ∀ i, 0 < m i) :
    0 ∈ mixedRadixOddSet m :=
  ⟨0, hm, fun _ ↦ rfl, Nat.mixedRadixEval_zero m⟩

private def mixedRadixParitySet (m : ℕ → ℕ) (b : ℕ) : Set ℕ :=
  {n | ∃ d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ (∀ j, j % 2 ≠ b → d j = 0) ∧ Nat.mixedRadixEval m d = n}

private lemma mixedRadixParitySet_zero (m : ℕ → ℕ) :
    mixedRadixParitySet m 0 = mixedRadixEvenSet m := by
  ext n; simp only [mixedRadixParitySet, mixedRadixEvenSet_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨d, hd, h0, heval⟩ ↦ ⟨d, hd, fun i ↦ h0 (2 * i + 1) (by omega), heval⟩,
    fun ⟨d, hd, h0, heval⟩ ↦ ⟨d, hd, fun j _ ↦ ?_, heval⟩⟩
  rw [show j = 2 * (j / 2) + 1 by omega]; exact h0 (j / 2)

private lemma mixedRadixParitySet_one (m : ℕ → ℕ) :
    mixedRadixParitySet m 1 = mixedRadixOddSet m := by
  ext n; simp only [mixedRadixParitySet, mixedRadixOddSet_def, Set.mem_ofPred_eq]
  refine ⟨fun ⟨d, hd, h0, heval⟩ ↦ ⟨d, hd, fun i ↦ h0 (2 * i) (by omega), heval⟩,
    fun ⟨d, hd, h0, heval⟩ ↦ ⟨d, hd, fun j _ ↦ ?_, heval⟩⟩
  rw [show j = 2 * (j / 2) by omega]; exact h0 (j / 2)

private noncomputable def parityVec (s b : ℕ) (f : Fin s → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin s, Finsupp.single (2 * (i : ℕ) + b) (f i)

private lemma parityVec_apply (s b : ℕ) (f : Fin s → ℕ) (j : ℕ) :
    parityVec s b f j =
      if h : j % 2 = b % 2 ∧ (j - b) / 2 < s ∧ b ≤ j then
        f ⟨(j - b) / 2, h.2.1⟩
      else 0 := by
  have hsum : ∀ t : Finset (Fin s),
      (∑ i ∈ t, Finsupp.single (2 * (i : ℕ) + b) (f i)) j =
        ∑ i ∈ t, (Finsupp.single (2 * (i : ℕ) + b) (f i)) j := fun t ↦ by
    classical
    induction t using Finset.induction with
    | empty => simp
    | @insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  dsimp only [parityVec]
  rw [hsum Finset.univ]
  split_ifs with h
  · refine (Finset.sum_eq_single (⟨(j - b) / 2, h.2.1⟩ : Fin s) (fun i _ hne ↦ ?_)
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)).trans ?_
    · rw [Finsupp.single_apply]; split_ifs with heq
      · exact (hne (Fin.ext (by dsimp only; omega))).elim
      · rfl
    · rw [Finsupp.single_apply]; split_ifs with heq
      · rfl
      · exfalso; apply heq; dsimp only; omega
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finsupp.single_apply]; split_ifs with heq
    · exfalso; apply h; refine ⟨by omega, ?_, by omega⟩; rw [heq]; have := i.isLt; omega
    · rfl

private lemma parityVec_apply_step (s b : ℕ) (f : Fin s → ℕ) (k : ℕ) :
    parityVec s b f (2 * k + b) = if h : k < s then f ⟨k, h⟩ else 0 := by
  rw [parityVec_apply]; split_ifs with h₁ h₂
  · congr 1; exact Fin.ext (by dsimp only; have := Nat.add_sub_cancel (2 * k) b; omega)
  · exfalso; apply h₂; omega
  · exfalso; apply h₁; exact ⟨by omega, by omega, by omega⟩
  · rfl

private lemma parityVec_apply_other (s b : ℕ) (hb : b < 2) (f : Fin s → ℕ) {j : ℕ}
    (hj : j % 2 ≠ b) : parityVec s b f j = 0 := by
  rw [parityVec_apply]; split_ifs with h
  · exact absurd (by omega : j % 2 = b) hj
  · rfl

private lemma mixedRadixEval_parityVec (m : ℕ → ℕ) (s b : ℕ) (f : Fin s → ℕ) :
    Nat.mixedRadixEval m (parityVec s b f) =
      ∑ i ∈ Finset.range s,
        (if h : i < s then f ⟨i, h⟩ else 0) * Nat.mixedRadixProd m (2 * i + b) := by
  have heval_sum : ∀ (t : Finset (Fin s)),
      Nat.mixedRadixEval m (∑ i ∈ t, Finsupp.single (2 * (i : ℕ) + b) (f i)) =
        ∑ i ∈ t, f i * Nat.mixedRadixProd m (2 * (i : ℕ) + b) := fun t ↦ by
    classical
    induction t using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Nat.mixedRadixEval_add, Nat.mixedRadixEval_single, ih,
        Finset.sum_insert ha]
  dsimp only [parityVec]
  rw [heval_sum Finset.univ]
  have hrew : ∑ i : Fin s, f i * Nat.mixedRadixProd m (2 * (i : ℕ) + b) =
      ∑ i : Fin s, (if h : (i : ℕ) < s then f ⟨i, h⟩ else 0) *
        Nat.mixedRadixProd m (2 * (i : ℕ) + b) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hrew]
  exact Fin.sum_univ_eq_sum_range (fun i ↦
    (if h : i < s then f ⟨i, h⟩ else 0) * Nat.mixedRadixProd m (2 * i + b)) s

private lemma prefixMax_mem_paritySet {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (b : ℕ) (hb : b < 2)
    (s : ℕ) :
    (∑ i ∈ Finset.range s, (m (2 * i + b) - 1) * Nat.mixedRadixProd m (2 * i + b)) ∈
      mixedRadixParitySet m b := by
  let f : Fin s → ℕ := fun i ↦ m (2 * (i : ℕ) + b) - 1
  refine ⟨parityVec s b f, fun j ↦ ?_, fun j hj ↦ parityVec_apply_other s b hb f hj, ?_⟩
  · rw [parityVec_apply]; split_ifs with h
    · have hj : 2 * ((j - b) / 2) + b = j := by omega
      dsimp only [f]; rw [hj]; exact Nat.sub_lt (hm j) Nat.one_pos
    · exact hm j
  · rw [mixedRadixEval_parityVec]
    refine Finset.sum_congr rfl fun i hi ↦ by simp [f, Finset.mem_range.mp hi]

/-- `Nat.mixedRadixEvenPrefixMax m s` belongs to `Set.mixedRadixEvenSet m` when `∀ i, 1 ≤ m i`. -/
theorem mixedRadixEvenPrefixMax_mem {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax m s ∈ mixedRadixEvenSet m := by
  rw [← mixedRadixParitySet_zero, Nat.mixedRadixEvenPrefixMax_def]
  simpa using prefixMax_mem_paritySet hm 0 (by decide) s

/-- `Nat.mixedRadixOddPrefixMax m s` belongs to `Set.mixedRadixOddSet m` when `∀ i, 1 ≤ m i`. -/
theorem mixedRadixOddPrefixMax_mem {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (s : ℕ) :
    Nat.mixedRadixOddPrefixMax m s ∈ mixedRadixOddSet m := by
  rw [← mixedRadixParitySet_one, Nat.mixedRadixOddPrefixMax_def]
  simpa using prefixMax_mem_paritySet hm 1 (by decide) s

/-- `Set.mixedRadixEvenSet m` is infinite when `∀ i, 2 ≤ m i`. -/
theorem mixedRadixEvenSet_infinite {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (mixedRadixEvenSet m).Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro n
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    ((Nat.tendsto_mixedRadixEvenPrefixMax_atTop hm) (Filter.Ioi_mem_atTop n))
  exact ⟨Nat.mixedRadixEvenPrefixMax m s,
    mixedRadixEvenPrefixMax_mem (fun i ↦ by have := hm i; omega) s, hs s le_rfl⟩

/-- `Set.mixedRadixOddSet m` is infinite when `∀ i, 2 ≤ m i`. -/
theorem mixedRadixOddSet_infinite {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (mixedRadixOddSet m).Infinite := by
  rw [Set.infinite_iff_exists_gt]; intro n
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    ((Nat.tendsto_mixedRadixOddPrefixMax_atTop hm) (Filter.Ioi_mem_atTop n))
  exact ⟨Nat.mixedRadixOddPrefixMax m s,
    mixedRadixOddPrefixMax_mem (fun i ↦ by have := hm i; omega) s, hs s le_rfl⟩

private lemma natCount_mixedRadixParitySet_prefixMax {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (b : ℕ) (hb : b < 2) (s : ℕ) :
    (mixedRadixParitySet m b).natCount
        (∑ i ∈ Finset.range s, (m (2 * i + b) - 1) * Nat.mixedRadixProd m (2 * i + b)) =
      ∏ i ∈ Finset.range s, m (2 * i + b) := by
  classical
  let X : ℕ := ∑ i ∈ Finset.range s, (m (2 * i + b) - 1) * Nat.mixedRadixProd m (2 * i + b)
  let dmax : ℕ →₀ ℕ := parityVec s b fun i ↦ m (2 * (i : ℕ) + b) - 1
  have hm0 : ∀ i, 0 < m i := fun i ↦ Nat.zero_lt_of_lt (hm i)
  have hdmax_eval : Nat.mixedRadixEval m dmax = X := by
    dsimp only [dmax, X]; rw [mixedRadixEval_parityVec]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  have hdmax_lt : ∀ j, dmax j < m j := fun j ↦ by
    dsimp only [dmax]; rw [parityVec_apply]; split_ifs with h
    · rw [show 2 * ((j - b) / 2) + b = j by omega]; exact Nat.sub_lt (hm0 j) Nat.one_pos
    · exact hm0 j
  have hdmax_top : ∀ j ≥ 2 * s, dmax j = 0 := fun j hj ↦ by
    dsimp only [dmax]; rw [parityVec_apply]; split_ifs with h
    · exfalso; omega
    · rfl
  let box : Finset (Fin s → ℕ) := Fintype.piFinset fun i ↦ Finset.range (m (2 * (i : ℕ) + b))
  have hncard : (box : Set (Fin s → ℕ)).ncard =
      (mixedRadixParitySet m b ∩ Set.Iic X).ncard := by
    refine Set.ncard_congr (fun g _ ↦ Nat.mixedRadixEval m (parityVec s b g)) ?_ ?_ ?_
    · intro g hg
      have hg_lt : ∀ i : Fin s, g i < m (2 * (i : ℕ) + b) := fun i ↦
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg) i)
      refine ⟨⟨parityVec s b g, fun j ↦ ?_, fun j hj ↦ parityVec_apply_other s b hb g hj, rfl⟩, ?_⟩
      · rw [parityVec_apply]; split_ifs with h
        · have hj : 2 * ((j - b) / 2) + b = j := by omega
          simpa [hj] using hg_lt ⟨(j - b) / 2, h.2.1⟩
        · exact hm0 j
      · rw [Set.mem_Iic, ← hdmax_eval]
        refine Nat.mixedRadixEval_mono_of_le fun j ↦ ?_
        dsimp only [dmax]; rw [parityVec_apply, parityVec_apply]; split_ifs with h
        · have hj : 2 * ((j - b) / 2) + b = j := by omega
          have hlt := hg_lt ⟨(j - b) / 2, h.2.1⟩; rw [hj] at hlt ⊢; exact Nat.le_pred_of_lt hlt
        · exact le_rfl
    · intro g₁ g₂ hg₁ hg₂ heval
      have hbd : ∀ g ∈ (box : Set (Fin s → ℕ)), ∀ j, parityVec s b g j < m j := fun g hg j ↦ by
        rw [parityVec_apply]; split_ifs with h
        · have hj : 2 * ((j - b) / 2) + b = j := by omega
          simpa [hj] using Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg) ⟨(j - b) / 2, h.2.1⟩)
        · exact hm0 j
      have hd_eq := Nat.injOn_mixedRadixEval hm (hbd g₁ hg₁) (hbd g₂ hg₂) heval
      funext i; have hi_eq := DFunLike.congr_fun hd_eq (2 * (i : ℕ) + b)
      rw [parityVec_apply_step s b g₁ i, parityVec_apply_step s b g₂ i] at hi_eq
      simpa [i.isLt] using hi_eq
    · rintro n ⟨⟨e, he_lt, he_par, rfl⟩, hn⟩
      rw [Set.mem_Iic, ← hdmax_eval] at hn
      have htop_e := Nat.le_of_mixedRadixEval_le hm0 hdmax_lt hn (2 * s)
        fun j hj ↦ hdmax_top j hj.le
      have he_zero : ∀ j ≥ 2 * s, e j = 0 := fun j hj ↦ by
        rcases Nat.eq_or_lt_of_le hj with rfl | hgt
        · have := hdmax_top (2 * s) le_rfl; omega
        · exact htop_e.1 j hgt
      let g : Fin s → ℕ := fun i ↦ e (2 * (i : ℕ) + b)
      refine ⟨g, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (he_lt _)), ?_⟩
      congr 1; ext j; by_cases hmod : j % 2 = b
      · have hj : j = 2 * ((j - b) / 2) + b := by omega
        by_cases hlt : (j - b) / 2 < s
        · rw [hj, parityVec_apply_step s b g ((j - b) / 2)]; simp [g, hlt]
        · rw [hj, parityVec_apply_step s b g ((j - b) / 2)]
          simp [hlt, ← hj, he_zero j (by omega)]
      · rw [parityVec_apply_other s b hb g hmod, he_par j hmod]
  rw [natCount_def, ← hncard, Set.ncard_coe_finset]
  dsimp only [box]; rw [Fintype.card_piFinset]; simp only [Finset.card_range]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ m (2 * i + b)) s

/-- Exact discrete count of `Set.mixedRadixEvenSet m` at `Nat.mixedRadixEvenPrefixMax m s`. -/
theorem natCount_mixedRadixEvenSet_prefixMax {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (mixedRadixEvenSet m).natCount (Nat.mixedRadixEvenPrefixMax m s) =
      ∏ i ∈ Finset.range s, m (2 * i) := by
  rw [← mixedRadixParitySet_zero, Nat.mixedRadixEvenPrefixMax_def]
  simpa using natCount_mixedRadixParitySet_prefixMax hm 0 (by decide) s

/-- Exact discrete count of `Set.mixedRadixOddSet m` at `Nat.mixedRadixOddPrefixMax m s`. -/
theorem natCount_mixedRadixOddSet_prefixMax {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (s : ℕ) :
    (mixedRadixOddSet m).natCount (Nat.mixedRadixOddPrefixMax m s) =
      ∏ i ∈ Finset.range s, m (2 * i + 1) := by
  rw [← mixedRadixParitySet_one, Nat.mixedRadixOddPrefixMax_def]
  simpa using natCount_mixedRadixParitySet_prefixMax hm 1 (by decide) s

private lemma natCount_mixedRadixParitySet_le {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (b : ℕ) (hb : b < 2) {d : ℕ →₀ ℕ} (hd_lt : ∀ i, d i < m i)
    (hd_par : ∀ j, j % 2 ≠ b → d j = 0) {k : ℕ} (hk_top : ∀ i > k, d (2 * i + b) = 0) :
    (mixedRadixParitySet m b).natCount (Nat.mixedRadixEval m d) ≤
      (d (2 * k + b) + 1) * ∏ i ∈ Finset.range k, m (2 * i + b) := by
  classical
  have hm0 : ∀ i, 0 < m i := fun i ↦ Nat.zero_lt_of_lt (hm i)
  have hd_gt : ∀ j > 2 * k + b, d j = 0 := fun j hj ↦ by
    by_cases hmod : j % 2 = b
    · rw [show j = 2 * ((j - b) / 2) + b by omega]; exact hk_top ((j - b) / 2) (by omega)
    · exact hd_par j hmod
  let box : Finset (ℕ × (Fin k → ℕ)) :=
    Finset.range (d (2 * k + b) + 1) ×ˢ
      Fintype.piFinset fun i : Fin k ↦ Finset.range (m (2 * (i : ℕ) + b))
  have hex_rep : ∀ x ∈ mixedRadixParitySet m b ∩ Set.Iic (Nat.mixedRadixEval m d),
      ∃ e : ℕ →₀ ℕ, (∀ i, e i < m i) ∧ (∀ j, j % 2 ≠ b → e j = 0) ∧
        Nat.mixedRadixEval m e = x ∧ (∀ j > 2 * k + b, e j = 0) ∧
        e (2 * k + b) ≤ d (2 * k + b) := by
    rintro x ⟨⟨e, he_lt, he_par, rfl⟩, hxle⟩
    have hle := Nat.le_of_mixedRadixEval_le hm0 hd_lt hxle (2 * k + b) hd_gt
    exact ⟨e, he_lt, he_par, rfl, hle.1, hle.2⟩
  let toBox : ℕ → ℕ × (Fin k → ℕ) := fun x ↦
    if hx : x ∈ mixedRadixParitySet m b ∩ Set.Iic (Nat.mixedRadixEval m d) then
      let e := (hex_rep x hx).choose
      (e (2 * k + b), fun i ↦ e (2 * (i : ℕ) + b))
    else (0, fun _ ↦ 0)
  have hle_ncard : (mixedRadixParitySet m b ∩ Set.Iic (Nat.mixedRadixEval m d)).ncard ≤
      (box : Set (ℕ × (Fin k → ℕ))).ncard := by
    refine Set.ncard_le_ncard_of_injOn toBox ?_ ?_ (Finset.finite_toSet box)
    · intro x hx
      dsimp only [toBox]; rw [dite_eq_left_of_eq_true (eq_true hx)]
      have he := (hex_rep x hx).choose_spec
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le he.2.2.2.2),
        Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (he.1 _)⟩)
    · intro x₁ hx₁ x₂ hx₂ heq
      dsimp only [toBox] at heq
      rw [dite_eq_left_of_eq_true (eq_true hx₁), dite_eq_left_of_eq_true (eq_true hx₂)] at heq
      have h1 := Prod.ext_iff.mp heq
      have he₁ := (hex_rep x₁ hx₁).choose_spec
      have he₂ := (hex_rep x₂ hx₂).choose_spec
      have he_eq : (hex_rep x₁ hx₁).choose = (hex_rep x₂ hx₂).choose := by
        ext j; by_cases hmod : j % 2 = b
        · have hj : j = 2 * ((j - b) / 2) + b := by omega
          rcases lt_trichotomy ((j - b) / 2) k with hlt | heqk | hgt
          · have hv := congrFun h1.2 ⟨(j - b) / 2, hlt⟩; dsimp only at hv; rwa [← hj] at hv
          · rw [show j = 2 * k + b by omega]; exact h1.1
          · rw [he₁.2.2.2.1 j (by omega), he₂.2.2.2.1 j (by omega)]
        · rw [he₁.2.1 j hmod, he₂.2.1 j hmod]
      rw [← he₁.2.2.1, ← he₂.2.2.1, he_eq]
  rw [natCount_def]
  refine hle_ncard.trans_eq ?_
  rw [Set.ncard_coe_finset]; dsimp only [box]
  rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
  simp only [Finset.card_range]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ m (2 * i + b)) k]

/-- Upper bound on `(mixedRadixEvenSet m).natCount (Nat.mixedRadixEval m d)` in terms of the
top nonzero even digit `d (2 * k)`. -/
theorem natCount_mixedRadixEvenSet_le {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {d : ℕ →₀ ℕ}
    (hd_lt : ∀ i, d i < m i) (hd_odd : ∀ i, d (2 * i + 1) = 0) {k : ℕ}
    (hk_top : ∀ i > k, d (2 * i) = 0) :
    (mixedRadixEvenSet m).natCount (Nat.mixedRadixEval m d) ≤
      (d (2 * k) + 1) * ∏ i ∈ Finset.range k, m (2 * i) := by
  rw [← mixedRadixParitySet_zero]
  refine natCount_mixedRadixParitySet_le hm 0 (by decide) hd_lt (fun j _ ↦ ?_) hk_top
  rw [show j = 2 * (j / 2) + 1 by omega]; exact hd_odd (j / 2)

/-- Upper bound on `(mixedRadixOddSet m).natCount (Nat.mixedRadixEval m d)` in terms of the
top nonzero odd digit `d (2 * k + 1)`. -/
theorem natCount_mixedRadixOddSet_le {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {d : ℕ →₀ ℕ}
    (hd_lt : ∀ i, d i < m i) (hd_even : ∀ i, d (2 * i) = 0) {k : ℕ}
    (hk_top : ∀ i > k, d (2 * i + 1) = 0) :
    (mixedRadixOddSet m).natCount (Nat.mixedRadixEval m d) ≤
      (d (2 * k + 1) + 1) * ∏ i ∈ Finset.range k, m (2 * i + 1) := by
  rw [← mixedRadixParitySet_one]
  refine natCount_mixedRadixParitySet_le hm 1 (by decide) hd_lt (fun j _ ↦ ?_) hk_top
  rw [show j = 2 * (j / 2) by omega]; exact hd_even (j / 2)

private lemma parityIoc_digits_eq {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (b t : ℕ) (hb : b < 2)
    {d e : ℕ →₀ ℕ} (hd_lt : ∀ i, d i < m i) (he_lt : ∀ i, e i < m i)
    (he_par : ∀ j, j % 2 ≠ b → e j = 0)
    (hprefix : ∀ i < t, d (2 * i + b) = m (2 * i + b) - 1) (ht : d (2 * t + b) < m (2 * t + b) - 1)
    (hx_gt : Nat.mixedRadixEval m d < Nat.mixedRadixEval m e)
    (hx_le : Nat.mixedRadixEval m e ≤ Nat.mixedRadixEval m (d + Finsupp.single (2 * t + b) 1)) :
    (∀ i > 2 * t + b, e i = d i) ∧ e (2 * t + b) = d (2 * t + b) + 1 := by
  set K : ℕ := 2 * t + b
  let d₁ : ℕ →₀ ℕ := d + Finsupp.single K 1
  have hm0 : ∀ i, 0 < m i := fun i ↦ Nat.zero_lt_of_lt (hm i)
  have hd₁_lt : ∀ j, d₁ j < m j := fun j ↦ by
    dsimp only [d₁]; rw [add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · rw [add_zero]; exact hd_lt j
  have htop_e : ∀ i > K, e i = d i := by
    by_contra hdiff; push Not at hdiff
    have hne : e ≠ d := fun heq ↦ by obtain ⟨i, _, hi⟩ := hdiff; exact hi (heq ▸ rfl)
    obtain ⟨k, hkne, hkt⟩ := Nat.exists_max_diff_of_ne hne
    have hkK : K < k := by
      by_contra hle; obtain ⟨i, hi_gt, hi_ne⟩ := hdiff; exact hi_ne (hkt i (by omega))
    have hd₁k : d₁ k = d k := by
      dsimp only [d₁]; rw [add_apply, Finsupp.single_apply]; simp [show k ≠ K by omega]
    have hkt₁ : ∀ i > k, e i = d₁ i := fun i hi ↦ by
      rw [hkt i hi]; dsimp only [d₁]
      rw [add_apply, Finsupp.single_apply]; simp [show i ≠ K by omega]
    rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
    · exact (Nat.mixedRadixEval_lt_of_top_lt hm0 he_lt hlt hkt).not_ge hx_gt.le
    · exact (Nat.mixedRadixEval_lt_of_top_lt hm0 hd₁_lt (by rw [hd₁k]; exact hgt)
        fun i hi ↦ (hkt₁ i hi).symm).not_ge hx_le
  refine ⟨htop_e, ?_⟩
  have hle_K : e K ≤ d K + 1 := by
    by_contra hgt
    have hd₁_gt : d₁ K < e K := by
      dsimp only [d₁]; rw [add_apply, Finsupp.single_apply]; simp; omega
    exact (Nat.mixedRadixEval_lt_of_top_lt hm0 hd₁_lt hd₁_gt fun i hi ↦ by
      rw [htop_e i hi]; dsimp only [d₁]
      rw [add_apply, Finsupp.single_apply]; simp [show i ≠ K by omega]).not_ge hx_le
  have hge_K : d K + 1 ≤ e K := by
    by_contra hlt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)) with hlt' | heqK
    · exact (Nat.mixedRadixEval_lt_of_top_lt hm0 he_lt hlt' htop_e).not_ge hx_gt.le
    · have hle_term : ∀ j, e j ≤ d j := fun j ↦ by
        rcases lt_trichotomy j K with hjK | rfl | hjK
        · by_cases hmod : j % 2 = b
          · have hj_eq : j = 2 * ((j - b) / 2) + b := by omega
            rw [hj_eq, hprefix ((j - b) / 2) (by omega)]; exact Nat.le_pred_of_lt (he_lt _)
          · rw [he_par j hmod]; exact Nat.zero_le _
        · exact heqK.le
        · exact (htop_e j hjK).le
      exact (Nat.mixedRadixEval_mono_of_le hle_term).not_gt hx_gt
  omega

private lemma natCount_mixedRadixParitySet_add_step {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (b : ℕ) (hb : b < 2) {d : ℕ →₀ ℕ} (hd_lt : ∀ i, d i < m i)
    (hd_par : ∀ j, j % 2 ≠ b → d j = 0) {t : ℕ}
    (hprefix : ∀ i < t, d (2 * i + b) = m (2 * i + b) - 1)
    (ht : d (2 * t + b) < m (2 * t + b) - 1) :
    (mixedRadixParitySet m b).natCount
        (Nat.mixedRadixEval m d + Nat.mixedRadixProd m (2 * t + b)) =
      (mixedRadixParitySet m b).natCount (Nat.mixedRadixEval m d) +
        ∏ i ∈ Finset.range t, m (2 * i + b) := by
  classical
  set K : ℕ := 2 * t + b
  let d₁ : ℕ →₀ ℕ := d + Finsupp.single K 1
  have hm0 : ∀ i, 0 < m i := fun i ↦ Nat.zero_lt_of_lt (hm i)
  have hd₁_eval : Nat.mixedRadixEval m d₁ = Nat.mixedRadixEval m d + Nat.mixedRadixProd m K := by
    dsimp only [d₁]; rw [Nat.mixedRadixEval_add, Nat.mixedRadixEval_single, one_mul]
  rw [← hd₁_eval,
    natCount_eq_add_ncard_Ioc (mixedRadixParitySet m b)
      (m := Nat.mixedRadixEval m d) (n := Nat.mixedRadixEval m d₁)
      (by rw [hd₁_eval]; exact Nat.le_add_right _ _),
    add_left_cancel_iff]
  let box : Finset (Fin t → ℕ) := Fintype.piFinset fun i ↦ Finset.range (m (2 * (i : ℕ) + b))
  let mkF : (Fin t → ℕ) → ℕ →₀ ℕ := fun g ↦
    d.filter (K < ·) + Finsupp.single K (d K + 1) + parityVec t b g
  have hmkF_apply : ∀ g j,
      mkF g j = if K < j then d j else if j = K then d K + 1
        else if h : j % 2 = b ∧ (j - b) / 2 < t ∧ b ≤ j then g ⟨(j - b) / 2, h.2.1⟩ else 0 := by
    intro g j; dsimp only [mkF]
    rw [add_apply, add_apply, Finsupp.filter_apply, Finsupp.single_apply,
      parityVec_apply, Nat.mod_eq_of_lt hb]
    rcases lt_trichotomy j K with hjK | rfl | hjK
    · simp [hjK.not_gt, hjK.ne]
    · simp [show ¬ (K % 2 = b ∧ (K - b) / 2 < t ∧ b ≤ K) by omega]
    · simp [hjK, hjK.ne', show ¬ (j % 2 = b ∧ (j - b) / 2 < t ∧ b ≤ j) by omega]
  have hmkF_par : ∀ g j, j % 2 ≠ b → mkF g j = 0 := fun g j hj ↦ by
    rw [hmkF_apply]; split_ifs with h1 h2 h3
    · exact hd_par j hj
    · exfalso; apply hj; omega
    · exfalso; apply hj; exact h3.1
    · rfl
  have hmkF_lt : ∀ g ∈ (box : Set (Fin t → ℕ)), ∀ j, mkF g j < m j := fun g hg j ↦ by
    rw [hmkF_apply]; split_ifs with h1 h2 h3
    · exact hd_lt j
    · subst h2; omega
    · have hj : 2 * ((j - b) / 2) + b = j := by omega
      simpa [hj] using Finset.mem_range.mp
        (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg) ⟨(j - b) / 2, h3.2.1⟩)
    · exact hm0 j
  have hncard : (box : Set (Fin t → ℕ)).ncard =
      (mixedRadixParitySet m b ∩ Set.Ioc (Nat.mixedRadixEval m d)
        (Nat.mixedRadixEval m d₁)).ncard := by
    refine Set.ncard_congr (fun g _ ↦ Nat.mixedRadixEval m (mkF g)) ?_ ?_ ?_
    · intro g hg
      refine ⟨⟨mkF g, hmkF_lt g hg, hmkF_par g, rfl⟩,
        ⟨Nat.mixedRadixEval_lt_of_top_lt hm0 hd_lt (k := K)
          (by rw [hmkF_apply]; simp) (fun i hi ↦ by rw [hmkF_apply]; simp [hi]),
        Nat.mixedRadixEval_mono_of_le fun j ↦ ?_⟩⟩
      dsimp only [d₁]; rw [hmkF_apply, add_apply, Finsupp.single_apply]
      rcases lt_trichotomy j K with hjK | rfl | hjK
      · simp only [hjK.not_gt, hjK.ne, ↓reduceIte, add_zero]
        split_ifs with hmod
        · have hj : 2 * ((j - b) / 2) + b = j := by omega
          have hmem := Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hg) ⟨(j - b) / 2, hmod.2.1⟩)
          have hd_eq : d j = m j - 1 := by simpa [hj] using hprefix ((j - b) / 2) hmod.2.1
          rw [hd_eq]; simpa [hj] using Nat.le_pred_of_lt hmem
        · exact Nat.zero_le _
      · simp
      · simp [hjK]
    · intro g₁ g₂ hg₁ hg₂ heval
      have hmk_eq := Nat.injOn_mixedRadixEval hm (hmkF_lt g₁ hg₁) (hmkF_lt g₂ hg₂) heval
      funext i; have hi := DFunLike.congr_fun hmk_eq (2 * (i : ℕ) + b)
      have hi_lt : (i : ℕ) < t := i.isLt
      rw [hmkF_apply, hmkF_apply] at hi
      simp only [show ¬ K < 2 * (i : ℕ) + b by omega, show (2 * (i : ℕ) + b) ≠ K by omega,
        ↓reduceIte] at hi
      have hcond : (2 * (i : ℕ) + b) % 2 = b ∧ ((2 * (i : ℕ) + b) - b) / 2 < t ∧
          b ≤ 2 * (i : ℕ) + b := ⟨by omega, by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)] at hi
      simpa [show ⟨(2 * (i : ℕ) + b - b) / 2, hcond.2.1⟩ = i from Fin.ext (by dsimp only; omega)]
        using hi
    · rintro x ⟨⟨e, he_lt, he_par, rfl⟩, hx_gt, hx_le⟩
      obtain ⟨htop_e, heK⟩ := parityIoc_digits_eq hm b t hb hd_lt he_lt he_par hprefix ht
        hx_gt hx_le
      let g : Fin t → ℕ := fun i ↦ e (2 * (i : ℕ) + b)
      refine ⟨g, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (he_lt _)), ?_⟩
      congr 1; ext j
      rw [hmkF_apply]; split_ifs with h1 h2 h3
      · exact (htop_e j h1).symm
      · subst h2; exact heK.symm
      · dsimp only [g]; rw [show 2 * ((j - b) / 2) + b = j by omega]
      · exact (he_par j (by omega)).symm
  rw [← hncard, Set.ncard_coe_finset]; dsimp only [box]
  rw [Fintype.card_piFinset]; simp only [Finset.card_range]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ m (2 * i + b)) t

/-- Single-step counting increment for `Set.mixedRadixEvenSet m` when incrementing digit `2 * j`
below a fully saturated lower prefix `i < j`. -/
theorem natCount_mixedRadixEvenSet_add_step {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {d : ℕ →₀ ℕ}
    (hd_lt : ∀ i, d i < m i) (hd_odd : ∀ i, d (2 * i + 1) = 0) {j : ℕ}
    (hprefix : ∀ i < j, d (2 * i) = m (2 * i) - 1) (hj : d (2 * j) < m (2 * j) - 1) :
    (mixedRadixEvenSet m).natCount (Nat.mixedRadixEval m d + Nat.mixedRadixProd m (2 * j)) =
      (mixedRadixEvenSet m).natCount (Nat.mixedRadixEval m d) +
        ∏ i ∈ Finset.range j, m (2 * i) := by
  rw [← mixedRadixParitySet_zero]
  refine natCount_mixedRadixParitySet_add_step hm 0 (by decide) hd_lt (fun i _ ↦ ?_) hprefix hj
  rw [show i = 2 * (i / 2) + 1 by omega]; exact hd_odd (i / 2)

/-- Single-step counting increment for `Set.mixedRadixOddSet m` when incrementing digit `2 * j + 1`
below a fully saturated lower prefix `i < j`. -/
theorem natCount_mixedRadixOddSet_add_step {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {d : ℕ →₀ ℕ}
    (hd_lt : ∀ i, d i < m i) (hd_even : ∀ i, d (2 * i) = 0) {j : ℕ}
    (hprefix : ∀ i < j, d (2 * i + 1) = m (2 * i + 1) - 1)
    (hj : d (2 * j + 1) < m (2 * j + 1) - 1) :
    (mixedRadixOddSet m).natCount (Nat.mixedRadixEval m d + Nat.mixedRadixProd m (2 * j + 1)) =
      (mixedRadixOddSet m).natCount (Nat.mixedRadixEval m d) +
        ∏ i ∈ Finset.range j, m (2 * i + 1) := by
  rw [← mixedRadixParitySet_one]
  refine natCount_mixedRadixParitySet_add_step hm 1 (by decide) hd_lt (fun i _ ↦ ?_) hprefix hj
  rw [show i = 2 * (i / 2) by omega]; exact hd_even (i / 2)

end CantorSets

/-! ### 3. General counting bounds for additive complements -/

section AdditiveComplementBounds

/-- The left factor of an asymptotic additive complement is nonempty. -/
theorem IsAdditiveComplement.nonempty_left {A B : Set ℕ} (hAB : A.IsAdditiveComplement B) :
    A.Nonempty := by
  obtain ⟨N, hN⟩ := isAdditiveComplement_iff.mp hAB
  obtain ⟨a, ha, _, _, _⟩ := hN N le_rfl
  exact ⟨a, ha⟩

/-- The right factor of an asymptotic additive complement is nonempty. -/
theorem IsAdditiveComplement.nonempty_right {A B : Set ℕ} (hAB : A.IsAdditiveComplement B) :
    B.Nonempty :=
  hAB.symm.nonempty_left

/-- Linear lower bound `x - c ≤ A.realCount x * B.realCount x` for any asymptotic additive
complement `(A, B)`. -/
theorem IsAdditiveComplement.exists_linear_lower_bound {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) :
    ∃ c : ℕ, ∀ x : ℝ, x - (c : ℝ) ≤ (A.realCount x : ℝ) * (B.realCount x : ℝ) := by
  obtain ⟨c, hc⟩ := isAdditiveComplement_iff.mp hAB
  refine ⟨c, fun x ↦ ?_⟩
  by_cases hxc : x < (c : ℝ)
  · have : (0 : ℝ) ≤ (A.realCount x : ℝ) * (B.realCount x : ℝ) := by positivity
    linarith
  · have hxge : (c : ℝ) ≤ x := not_lt.mp hxc
    have hx0 : 0 ≤ x := (Nat.cast_nonneg c).trans hxge
    let X : ℕ := ⌊x⌋₊
    have hcX : c ≤ X := Nat.le_floor hxge
    have hrect := natCount_mul_natCount_eq_sum_add_upperTailCount A B X
    have h1 : ∑ _n ∈ Finset.Ico c (X + 1), 1 ≤ ∑ n ∈ Finset.Ico c (X + 1), sumRepCount A B n :=
      Finset.sum_le_sum fun n hn ↦ sumRepCount_pos_iff.mpr (hc n (Finset.mem_Ico.mp hn).1)
    have h2 : ∑ n ∈ Finset.Ico c (X + 1), sumRepCount A B n ≤
        ∑ n ∈ Finset.range (X + 1), sumRepCount A B n :=
      Finset.sum_le_sum_of_subset fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h1
    have hnat : X + 1 - c ≤ A.natCount X * B.natCount X := by omega
    have hreal : ((X + 1 - c : ℕ) : ℝ) ≤ (A.realCount x : ℝ) * (B.realCount x : ℝ) := by
      rw [realCount_eq_natCount_floor A hx0, realCount_eq_natCount_floor B hx0]
      exact_mod_cast hnat
    have hx_lt : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [Nat.cast_sub (hcX.trans (Nat.le_succ X)), Nat.succ_eq_add_one] at hreal
    push_cast at hreal; linarith

/-- Asymptotic lower bound `1 ≤ liminf (A(x) * B(x) / x)` in `EReal` for any additive complement
`(A, B)`. -/
theorem IsAdditiveComplement.one_le_liminf_prod_div {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) :
    (1 : EReal) ≤
      Filter.liminf (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop := by
  obtain ⟨c, hc⟩ := hAB.exists_linear_lower_bound
  rw [Filter.le_liminf_iff']
  intro y hy
  induction y using EReal.rec with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
  | top => exact (not_top_lt hy).elim
  | coe r =>
    have h1r : 0 < 1 - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy)
    refine Filter.eventually_atTop.mpr ⟨max 1 ((c : ℝ) / (1 - r)), fun x hx ↦ ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
    have hcrx : (c : ℝ) ≤ (1 - r) * x := by
      rw [mul_comm]; exact (div_le_iff₀ h1r).mp ((le_max_right _ _).trans hx)
    have hprod : r * x ≤ (A.realCount x * B.realCount x : ℝ) := by
      calc r * x = x - (1 - r) * x := by ring
        _ ≤ x - (c : ℝ) := by linarith
        _ ≤ (A.realCount x : ℝ) * (B.realCount x : ℝ) := hc x
    exact EReal.coe_le_coe ((le_div_iff₀ hx0).mpr hprod)

/-- Upper-half product lower bound on the overflow count `upperTailCount A B X`. -/
theorem upper_half_product_le_upperTailCount (A B : Set ℕ) (X : ℕ) :
    (A.natCount X - A.natCount (X / 2)) * (B.natCount X - B.natCount (X / 2)) ≤
      upperTailCount A B X := by
  rw [natCount_sub_natCount_eq_ncard_Ioc A (Nat.div_le_self X 2),
    natCount_sub_natCount_eq_ncard_Ioc B (Nat.div_le_self X 2), ← Set.ncard_prod,
    upperTailCount_def]
  have hfin : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ≤ X ∧ p.2 ≤ X ∧ X < p.1 + p.2}.Finite :=
    ((Set.finite_Iic X).prod (Set.finite_Iic X)).subset fun _ ⟨_, _, haX, hbX, _⟩ ↦ ⟨haX, hbX⟩
  exact Set.ncard_le_ncard
    (fun ⟨_, _⟩ ⟨⟨haA, _, ha2⟩, ⟨hbB, _, hb2⟩⟩ ↦ ⟨haA, hbB, ha2, hb2, by omega⟩) hfin

end AdditiveComplementBounds

/-! ### 4. Perfect additive complements and the De Bruijn–Fang–Sándor theorem -/

section PerfectAdditiveComplement

/-- `A.IsPerfectAdditiveComplement B` asserts that every `n : ℕ` has a unique representation
`n = a + b` with `a ∈ A` and `b ∈ B`. -/
def IsPerfectAdditiveComplement (A B : Set ℕ) : Prop :=
  ∀ n : ℕ, sumRepCount A B n = 1

/-- Definitional unfolding of `Set.IsPerfectAdditiveComplement`. -/
theorem isPerfectAdditiveComplement_def (A B : Set ℕ) :
    A.IsPerfectAdditiveComplement B = ∀ n : ℕ, sumRepCount A B n = 1 := rfl

/-- Unique-pair characterization of `Set.IsPerfectAdditiveComplement`. -/
theorem isPerfectAdditiveComplement_iff {A B : Set ℕ} :
    A.IsPerfectAdditiveComplement B ↔ ∀ n : ℕ, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n := by
  simp only [isPerfectAdditiveComplement_def, sumRepCount_eq_one_iff]

/-- Symmetry of `Set.IsPerfectAdditiveComplement`. -/
theorem IsPerfectAdditiveComplement.symm {A B : Set ℕ} (h : A.IsPerfectAdditiveComplement B) :
    B.IsPerfectAdditiveComplement A := fun n ↦ by rw [sumRepCount_comm]; exact h n

/-- Commutativity equivalence for `Set.IsPerfectAdditiveComplement`. -/
theorem isPerfectAdditiveComplement_comm (A B : Set ℕ) :
    A.IsPerfectAdditiveComplement B ↔ B.IsPerfectAdditiveComplement A :=
  ⟨IsPerfectAdditiveComplement.symm, IsPerfectAdditiveComplement.symm⟩

/-- Every perfect additive complement is an asymptotic additive complement. -/
theorem IsPerfectAdditiveComplement.isAdditiveComplement {A B : Set ℕ}
    (h : A.IsPerfectAdditiveComplement B) : A.IsAdditiveComplement B :=
  isAdditiveComplement_iff_eventually_sumRepCount_pos.mpr
    (Filter.Eventually.of_forall fun n ↦ by rw [h n]; exact zero_lt_one)

/-- `0` belongs to the left factor of any perfect additive complement. -/
theorem IsPerfectAdditiveComplement.zero_mem_left {A B : Set ℕ}
    (h : A.IsPerfectAdditiveComplement B) : 0 ∈ A := by
  obtain ⟨⟨a, b⟩, ⟨ha, _, hab⟩, _⟩ := (isPerfectAdditiveComplement_iff.mp h) 0
  have ha0 : a = 0 := by omega
  rwa [← ha0]

/-- `0` belongs to the right factor of any perfect additive complement. -/
theorem IsPerfectAdditiveComplement.zero_mem_right {A B : Set ℕ}
    (h : A.IsPerfectAdditiveComplement B) : 0 ∈ B :=
  h.symm.zero_mem_left

/-- Exactly one factor of a perfect additive complement contains `1`. -/
theorem IsPerfectAdditiveComplement.one_mem_xor {A B : Set ℕ}
    (h : A.IsPerfectAdditiveComplement B) : (1 ∈ A ∧ 1 ∉ B) ∨ (1 ∈ B ∧ 1 ∉ A) := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := (isPerfectAdditiveComplement_iff.mp h) 1
  have hab_cases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨ha, fun h1B ↦ ?_⟩
    exact absurd (Prod.ext_iff.mp (huniq (0, 1) ⟨h.zero_mem_left, h1B, zero_add 1⟩)).1 (by decide)
  · refine Or.inr ⟨hb, fun h1A ↦ ?_⟩
    exact absurd (Prod.ext_iff.mp (huniq (1, 0) ⟨h1A, h.zero_mem_right, add_zero 1⟩)).1 (by decide)

/-- Basic finite-by-infinite witness: `{0}` and `Set.univ` form a perfect additive complement. -/
theorem isPerfectAdditiveComplement_singleton_zero_univ :
    ({0} : Set ℕ).IsPerfectAdditiveComplement Set.univ := by
  rw [isPerfectAdditiveComplement_iff]; intro n
  refine ⟨(0, n), ⟨rfl, trivial, zero_add n⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨rfl, _, hab⟩; exact Prod.ext rfl (by omega)

/-- Even and odd mixed-radix Cantor sets form a perfect additive complement whenever
`∀ i, 2 ≤ m i`. -/
theorem isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (mixedRadixEvenSet m).IsPerfectAdditiveComplement (mixedRadixOddSet m) := by
  classical
  rw [isPerfectAdditiveComplement_iff]; intro n
  obtain ⟨d, ⟨hd_lt, hd_eval⟩, hd_uniq⟩ := Nat.existsUnique_mixedRadixEval hm n
  let dEven := d.filter Even
  let dOdd := d.filter (fun i ↦ ¬ Even i)
  have hsum : dEven + dOdd = d := Finsupp.filter_add_filter_not d Even
  have hdE_lt : ∀ i, dEven i < m i := fun i ↦ by
    by_cases hi : Even i
    · simp [dEven, hi, hd_lt i]
    · simp [dEven, hi, Nat.zero_lt_of_lt (hm i)]
  have hdO_lt : ∀ i, dOdd i < m i := fun i ↦ by
    dsimp only [dOdd]; rw [Finsupp.filter_apply]; by_cases hi : Even i
    · simp [hi, Nat.zero_lt_of_lt (hm i)]
    · simp [hi, hd_lt i]
  have hdE_odd : ∀ i, dEven (2 * i + 1) = 0 := fun i ↦
    Finsupp.filter_apply_neg Even d (Nat.not_even_two_mul_add_one i)
  have hdO_even : ∀ i, dOdd (2 * i) = 0 := fun i ↦
    Finsupp.filter_apply_neg (fun i ↦ ¬ Even i) d (not_not.mpr ⟨i, by omega⟩)
  refine ⟨(Nat.mixedRadixEval m dEven, Nat.mixedRadixEval m dOdd),
    ⟨⟨dEven, hdE_lt, hdE_odd, rfl⟩, ⟨dOdd, hdO_lt, hdO_even, rfl⟩,
      by rw [← Nat.mixedRadixEval_add, hsum, hd_eval]⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨e₁, he₁_lt, he₁_odd, rfl⟩, ⟨e₂, he₂_lt, he₂_even, rfl⟩, he_sum⟩
  have he_lt : ∀ i, (e₁ + e₂) i < m i := fun i ↦ by
    rw [add_apply]
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by omega, he₂_even j, add_zero]; exact he₁_lt (2 * j)
    · rw [he₁_odd j, zero_add]; exact he₂_lt (2 * j + 1)
  have he_eq : e₁ + e₂ = d :=
    hd_uniq (e₁ + e₂) ⟨he_lt, by rw [Nat.mixedRadixEval_add]; exact he_sum⟩
  have he₁_eq : e₁ = dEven := by
    ext i; dsimp only [dEven]; rw [Finsupp.filter_apply]
    have hsum_i := DFunLike.congr_fun he_eq i; rw [add_apply] at hsum_i
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [show Even (j + j) from ⟨j, rfl⟩, ↓reduceIte]
      rw [← hsum_i, show j + j = 2 * j by omega, he₂_even j, add_zero]
    · simp only [Nat.not_even_two_mul_add_one j, ↓reduceIte, he₁_odd j]
  have he_d : dEven + e₂ = d := by rw [← he₁_eq, he_eq]
  have he₂_eq : e₂ = dOdd := add_left_cancel (he_d.trans hsum.symm)
  exact Prod.ext (congrArg (Nat.mixedRadixEval m) he₁_eq)
    (congrArg (Nat.mixedRadixEval m) he₂_eq)

private lemma factor_step_ind {A B : Set ℕ} (hAB : A.IsPerfectAdditiveComplement B)
    {m₀ : ℕ} (hm₀B : m₀ ∈ B) (hm₀_ge2 : 2 ≤ m₀)
    (hm₀_min : ∀ b ∈ B, b ≠ 0 → m₀ ≤ b) (q : ℕ) :
    (∀ b ∈ B, b < (q + 1) * m₀ → m₀ ∣ b) ∧ (∀ r < m₀, q * m₀ + r ∈ A ↔ q * m₀ ∈ A) := by
  have h0A := hAB.zero_mem_left; have h0B := hAB.zero_mem_right
  have hrep := isPerfectAdditiveComplement_iff.mp hAB
  have hsmallA : ∀ r < m₀, r ∈ A := fun r hr ↦ by
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := hrep r
    have hb0 : b = 0 := by by_contra hbne; have := hm₀_min b hb hbne; omega
    rwa [show a = r by omega] at ha
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have hdiv_q : ∀ b ∈ B, b < (q + 1) * m₀ → m₀ ∣ b := fun b hb hlt ↦ by
      by_cases hmod : b % m₀ = 0
      · exact Nat.dvd_of_mod_eq_zero hmod
      · exfalso
        set r := b % m₀; set q' := b / m₀
        have hr0 : 0 < r := Nat.pos_of_ne_zero hmod
        have hr_lt : r < m₀ := Nat.mod_lt b (by omega)
        have hb_eq : q' * m₀ + r = b := by rw [mul_comm]; exact Nat.div_add_mod b m₀
        have hq'_le : q' ≤ q := by
          by_contra hgt
          have : (q + 1) * m₀ ≤ q' * m₀ := Nat.mul_le_mul_right m₀ (Nat.not_le.mp hgt); omega
        rcases Nat.eq_zero_or_pos q' with hq'0 | hq'pos
        · rw [hq'0, zero_mul, zero_add] at hb_eq; have := hm₀_min b hb (by omega); omega
        · obtain ⟨⟨a, b'⟩, ⟨ha, hb', hab'⟩, _⟩ := hrep (q' * m₀)
          by_cases hb'_eq : b' = q' * m₀
          · obtain ⟨⟨_, _⟩, _, huniq⟩ := hrep b
            have h1 := huniq (r, q' * m₀) ⟨hsmallA r hr_lt, hb'_eq ▸ hb', by omega⟩
            have h2 := huniq (0, b) ⟨h0A, hb, zero_add b⟩
            have h0r := (Prod.ext_iff.mp (h2.trans h1.symm)).1; omega
          · have hb'_lt : b' < q' * m₀ := Nat.lt_of_le_of_ne (by omega) hb'_eq
            have hdvd_b' : m₀ ∣ b' := by
              rcases Nat.eq_or_lt_of_le hq'_le with hq'_eq | hq'_lt
              · rw [hq'_eq] at hb'_lt
                exact (ih (q - 1) (by omega)).1 b' hb' (by rwa [show q - 1 + 1 = q by omega])
              · exact (ih q' hq'_lt).1 b' hb'
                  (lt_trans hb'_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q') (by omega)))
            obtain ⟨k, hk⟩ := hdvd_b'; have hk' : b' = k * m₀ := by rw [hk, mul_comm]
            have hk_lt : k < q' := by
              by_contra hkge
              have : q' * m₀ ≤ k * m₀ := Nat.mul_le_mul_right m₀ (Nat.not_lt.mp hkge); omega
            have ha_eq : a = (q' - k) * m₀ := by rw [hk'] at hab'; rw [Nat.sub_mul]; omega
            rcases Nat.eq_zero_or_pos k with rfl | _
            · obtain ⟨⟨_, _⟩, _, huniq⟩ := hrep ((q' + 1) * m₀)
              have h1 := huniq (m₀ - r, b)
                ⟨hsmallA (m₀ - r) (by omega), hb, by rw [← hb_eq]; ring_nf; omega⟩
              have h2 := huniq (q' * m₀, m₀) ⟨by simpa [ha_eq] using ha, hm₀B, by ring⟩
              have hbm := (Prod.ext_iff.mp (h1.trans h2.symm)).2
              have hm_lt : m₀ < b := (one_mul m₀).symm.trans_lt
                ((Nat.mul_le_mul_right m₀ hq'pos).trans_lt (hb_eq ▸ Nat.lt_add_of_pos_right hr0))
              omega
            · have ha_plus : (q' - k) * m₀ + r ∈ A :=
                ((ih (q' - k) (by omega)).2 r hr_lt).mpr (ha_eq ▸ ha)
              obtain ⟨⟨_, _⟩, _, huniq⟩ := hrep b
              have h1 := huniq ((q' - k) * m₀ + r, k * m₀) ⟨ha_plus, hk' ▸ hb', by
                calc (q' - k) * m₀ + r + k * m₀ = ((q' - k) + k) * m₀ + r := by ring
                  _ = q' * m₀ + r := by rw [Nat.sub_add_cancel hk_lt.le]
                  _ = b := hb_eq⟩
              have h2 := huniq (0, b) ⟨h0A, hb, zero_add b⟩
              have hzero := (Prod.ext_iff.mp (h2.trans h1.symm)).1; omega
    refine ⟨hdiv_q, fun r hr ↦ ?_⟩
    by_cases hr0 : r = 0
    · subst hr0; simp
    have hdiv_step : ∀ a b t : ℕ, b ∈ B → a + b = t → b < (q + 1) * m₀ →
        ∃ k ≤ q, b = k * m₀ := fun _ b _ hb _ hlt ↦ by
      obtain ⟨k, hk⟩ := hdiv_q b hb hlt
      have hk_le : k ≤ q := by
        by_contra hkgt
        have hmul := Nat.mul_le_mul_right m₀ (Nat.not_le.mp hkgt)
        rw [Nat.succ_eq_add_one, mul_comm k m₀] at hmul; omega
      exact ⟨k, hk_le, by rw [hk, mul_comm]⟩
    constructor
    · intro hqmr
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := hrep (q * m₀)
      obtain ⟨k, hk_le, hb_eq⟩ := hdiv_step a b (q * m₀) hb hab (by rw [Nat.add_one_mul]; omega)
      have hk_mul : k * m₀ ≤ q * m₀ := Nat.mul_le_mul_right m₀ hk_le
      have ha_eq : a = (q - k) * m₀ := by rw [hb_eq] at hab; rw [Nat.sub_mul]; omega
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simpa [ha_eq] using ha
      · exfalso
        have hqa : (q - k) * m₀ + r ∈ A := ((ih (q - k) (by omega)).2 r hr).mpr (ha_eq ▸ ha)
        obtain ⟨⟨_, _⟩, _, huniq⟩ := hrep (q * m₀ + r)
        have h1 := huniq ((q - k) * m₀ + r, k * m₀) ⟨hqa, hb_eq ▸ hb, by
          calc (q - k) * m₀ + r + k * m₀ = ((q - k) + k) * m₀ + r := by ring
            _ = q * m₀ + r := by rw [Nat.sub_add_cancel hk_le]⟩
        have h2 := huniq (q * m₀ + r, 0) ⟨hqmr, h0B, add_zero _⟩
        have hk0 := (Prod.ext_iff.mp (h1.trans h2.symm)).2
        have : 0 < k * m₀ := Nat.mul_pos hk_pos (by omega); omega
    · intro hqm
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := hrep (q * m₀ + r)
      obtain ⟨k, hk_le, hb_eq⟩ := hdiv_step a b (q * m₀ + r) hb hab (by rw [Nat.add_one_mul]; omega)
      have hk_mul : k * m₀ ≤ q * m₀ := Nat.mul_le_mul_right m₀ hk_le
      have ha_eq : a = (q - k) * m₀ + r := by rw [hb_eq] at hab; rw [Nat.sub_mul]; omega
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simpa [ha_eq] using ha
      · exfalso
        have hqa : (q - k) * m₀ ∈ A := ((ih (q - k) (by omega)).2 r hr).mp (ha_eq ▸ ha)
        obtain ⟨⟨_, _⟩, _, huniq⟩ := hrep (q * m₀)
        have h1 := huniq ((q - k) * m₀, k * m₀) ⟨hqa, hb_eq ▸ hb, by
          calc (q - k) * m₀ + k * m₀ = ((q - k) + k) * m₀ := by ring
            _ = q * m₀ := by rw [Nat.sub_add_cancel hk_le]⟩
        have h2 := huniq (q * m₀, 0) ⟨hqm, h0B, add_zero _⟩
        have hk0 := (Prod.ext_iff.mp (h1.trans h2.symm)).2
        have : 0 < k * m₀ := Nat.mul_pos hk_pos (by omega); omega

/-- **Factorization step**: if `(A, B)` is a perfect additive complement with `1 ∈ A` and
`B ≠ {0}`, then `m₀ := sInf (B \ {0}) ≥ 2` divides every element of `B`, membership in `A` is
constant on intervals `[q * m₀, q * m₀ + m₀)`, and the decimated sets `{q | q * m₀ ∈ A}` and
`{q | q * m₀ ∈ B}` form a perfect additive complement with `1 ∈ {q | q * m₀ ∈ B}`. -/
theorem IsPerfectAdditiveComplement.factor_step {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B) (h1A : 1 ∈ A) (hB : B ≠ {0}) :
    let m₀ := sInf (B \ {0})
    2 ≤ m₀ ∧ (∀ q r, r < m₀ → (q * m₀ + r ∈ A ↔ q * m₀ ∈ A)) ∧ (∀ b ∈ B, m₀ ∣ b) ∧
      ({q | q * m₀ ∈ A}).IsPerfectAdditiveComplement {q | q * m₀ ∈ B} ∧
      1 ∈ {q | q * m₀ ∈ B} := by
  intro m₀; have h0B := hAB.zero_mem_right
  have hBne : (B \ {0}).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hB; ext x; constructor
    · intro hx; by_contra hx0; have hmem : x ∈ B \ {0} := ⟨hx, hx0⟩; rw [hempty] at hmem; exact hmem
    · rintro rfl; exact h0B
  have hm₀_mem := Nat.sInf_mem hBne; have hm₀B : m₀ ∈ B := hm₀_mem.1
  have hm₀_min : ∀ b ∈ B, b ≠ 0 → m₀ ≤ b := fun b hb hb0 ↦ Nat.sInf_le ⟨hb, hb0⟩
  have h1nB : 1 ∉ B := by
    rcases hAB.one_mem_xor with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h1A h
  have hm₀_ge2 : 2 ≤ m₀ := by
    have hne0 : m₀ ≠ 0 := hm₀_mem.2; have hne1 : m₀ ≠ 1 := fun h ↦ h1nB (h ▸ hm₀B); omega
  have hind := fun q ↦ factor_step_ind hAB hm₀B hm₀_ge2 hm₀_min q
  have hrep := isPerfectAdditiveComplement_iff.mp hAB
  have hdiv_all : ∀ b ∈ B, m₀ ∣ b := fun b hb ↦ (hind (b / m₀)).1 b hb (by
    rw [Nat.add_one_mul]
    calc b = m₀ * (b / m₀) + b % m₀ := (Nat.div_add_mod b m₀).symm
      _ < m₀ * (b / m₀) + m₀ := Nat.add_lt_add_left (Nat.mod_lt b (by omega)) _
      _ = (b / m₀) * m₀ + m₀ := by ring)
  refine ⟨hm₀_ge2, fun q r hr ↦ (hind q).2 r hr, hdiv_all, ?_, by simpa using hm₀B⟩
  rw [isPerfectAdditiveComplement_iff]; intro n
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ := hrep (n * m₀)
  obtain ⟨q₂, hq₂⟩ := hdiv_all b hb
  have hb_eq : b = q₂ * m₀ := by rw [hq₂, mul_comm]
  have hq₂_le : q₂ ≤ n := by
    by_contra hgt
    have : n * m₀ < q₂ * m₀ := Nat.mul_lt_mul_of_pos_right (Nat.not_le.mp hgt) (by omega); omega
  have ha_eq : a = (n - q₂) * m₀ := by
    rw [hb_eq] at hab; rw [Nat.sub_mul]; have : q₂ * m₀ ≤ n * m₀ := Nat.mul_le_mul_right m₀ hq₂_le
    omega
  refine ⟨(n - q₂, q₂),
    ⟨show (n - q₂) * m₀ ∈ A from ha_eq ▸ ha, show q₂ * m₀ ∈ B from hb_eq ▸ hb,
      Nat.sub_add_cancel hq₂_le⟩, ?_⟩
  rintro ⟨q₁', q₂'⟩ ⟨hq₁', hq₂', hq_sum⟩
  have h12 := Prod.ext_iff.mp (huniq (q₁' * m₀, q₂' * m₀) ⟨hq₁', hq₂', by
    calc q₁' * m₀ + q₂' * m₀ = (q₁' + q₂') * m₀ := by ring
      _ = n * m₀ := by rw [hq_sum]⟩)
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega) (h12.1.trans ha_eq))
    (Nat.eq_of_mul_eq_mul_right (by omega) (h12.2.trans hb_eq))

private lemma eq_mixedRadix_of_infinite_one_mem {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B) (hA : A.Infinite) (hB : B.Infinite) (h1A : 1 ∈ A) :
    ∃ m : ℕ → ℕ, (∀ i, 2 ≤ m i) ∧ A = mixedRadixEvenSet m ∧ B = mixedRadixOddSet m := by
  let pairSeq : ℕ → Set ℕ × Set ℕ :=
    Nat.rec (A, B) fun _ P ↦
      let m₀ := sInf (P.2 \ {0})
      ({q | q * m₀ ∈ P.2}, {q | q * m₀ ∈ P.1})
  let m : ℕ → ℕ := fun k ↦ sInf ((pairSeq k).2 \ {0})
  have hinv : ∀ k : ℕ,
      (pairSeq k).1.IsPerfectAdditiveComplement (pairSeq k).2 ∧
        1 ∈ (pairSeq k).1 ∧ (pairSeq k).1.Infinite ∧ (pairSeq k).2.Infinite := fun k ↦ by
    induction k with
    | zero => exact ⟨hAB, h1A, hA, hB⟩
    | succ k ih =>
      rcases ih with ⟨hkAB, hk1, hkA, hkB⟩
      have hstep := hkAB.factor_step hk1 (fun h ↦ (h ▸ hkB) (Set.finite_singleton 0))
      dsimp only [pairSeq]
      set m₀ := sInf ((pairSeq k).2 \ {0})
      have hm₀_ge : 2 ≤ m₀ := hstep.1
      have hinf1 : {q | q * m₀ ∈ (pairSeq k).2}.Infinite := fun hfin ↦ hkB ((hfin.image
        (fun q ↦ q * m₀)).subset fun b hb ↦ by
          obtain ⟨q, hq⟩ := hstep.2.2.1 b hb
          exact ⟨q, show q * m₀ ∈ (pairSeq k).2 by rw [mul_comm, ← hq]; exact hb,
            by rw [hq, mul_comm]⟩)
      have hinf2 : {q | q * m₀ ∈ (pairSeq k).1}.Infinite := fun hfin ↦ hkA
        (((Finset.finite_toSet (Finset.range m₀)).biUnion
          fun r _ ↦ hfin.image (fun q ↦ q * m₀ + r)).subset fun a ha ↦
            Set.mem_iUnion₂.mpr ⟨a % m₀, Finset.mem_coe.mpr
              (Finset.mem_range.mpr (Nat.mod_lt a (by omega))), a / m₀,
              show (a / m₀) * m₀ ∈ (pairSeq k).1 by
                rw [← hstep.2.1 (a / m₀) (a % m₀) (Nat.mod_lt a (by omega)),
                  show (a / m₀) * m₀ + a % m₀ = a by rw [mul_comm]; exact Nat.div_add_mod a m₀]
                exact ha,
              by dsimp only; rw [mul_comm]; exact Nat.div_add_mod a m₀⟩)
      exact ⟨hstep.2.2.2.1.symm, hstep.2.2.2.2, hinf1, hinf2⟩
  have hm_ge2 : ∀ k, 2 ≤ m k := fun k ↦ by
    rcases hinv k with ⟨hkAB, hk1, _, hkB⟩
    exact (hkAB.factor_step hk1 (fun h ↦ (h ▸ hkB) (Set.finite_singleton 0))).1
  have hchar : ∀ s k : ℕ, ∀ d : ℕ →₀ ℕ,
      (∀ i, d i < m (k + i)) → (∀ i ≥ s, d i = 0) →
      (Nat.mixedRadixEval (fun i ↦ m (k + i)) d ∈ (pairSeq k).1 ↔ ∀ i, d (2 * i + 1) = 0) ∧
      (Nat.mixedRadixEval (fun i ↦ m (k + i)) d ∈ (pairSeq k).2 ↔ ∀ i, d (2 * i) = 0) := by
    intro s; induction s with
    | zero =>
      intro k d _ hsupp; obtain rfl : d = 0 := Finsupp.ext fun i ↦ hsupp i (Nat.zero_le i)
      rw [Nat.mixedRadixEval_zero]
      exact ⟨⟨fun _ _ ↦ rfl, fun _ ↦ (hinv k).1.zero_mem_left⟩,
        ⟨fun _ _ ↦ rfl, fun _ ↦ (hinv k).1.zero_mem_right⟩⟩
    | succ s ih =>
      intro k d hd_lt hsupp
      let d' : ℕ →₀ ℕ := d.comapDomain Nat.succ Nat.succ_injective.injOn
      have hd'_lt : ∀ i, d' i < m (k + 1 + i) := fun i ↦ by
        dsimp only [d']; rw [Finsupp.comapDomain_apply]
        have := hd_lt (i + 1); rwa [show k + (i + 1) = k + 1 + i by omega] at this
      have hd'_supp : ∀ i ≥ s, d' i = 0 := fun i hi ↦ by
        dsimp only [d']; rw [Finsupp.comapDomain_apply]; exact hsupp (i + 1) (by omega)
      have hih := ih (k + 1) d' hd'_lt hd'_supp
      let q : ℕ := Nat.mixedRadixEval (fun i ↦ m (k + 1 + i)) d'
      let r : ℕ := d 0
      have hr_lt : r < m k := hd_lt 0
      have heval : Nat.mixedRadixEval (fun i ↦ m (k + i)) d = q * m k + r := by
        have hsub : d.support ⊆ Finset.range (s + 1) := fun i hi ↦ Finset.mem_range.mpr
          (by by_contra hge; exact (Finsupp.mem_support_iff.mp hi) (hsupp i (Nat.not_lt.mp hge)))
        have hsub' : d'.support ⊆ Finset.range s := fun i hi ↦ Finset.mem_range.mpr
          (by by_contra hge; exact (Finsupp.mem_support_iff.mp hi) (hd'_supp i (Nat.not_lt.mp hge)))
        rw [Nat.mixedRadixEval_def, Finsupp.sum_of_support_subset d hsub
          (fun i c ↦ c * Nat.mixedRadixProd (fun j ↦ m (k + j)) i) (fun _ _ ↦ zero_mul _),
          Finset.sum_range_succ']
        simp only [Nat.mixedRadixProd_zero, mul_one]
        have htail : ∑ i ∈ Finset.range s,
            d (i + 1) * Nat.mixedRadixProd (fun j ↦ m (k + j)) (i + 1) = q * m k := by
          dsimp only [q]
          rw [Nat.mixedRadixEval_def, Finsupp.sum_of_support_subset d' hsub'
            (fun i c ↦ c * Nat.mixedRadixProd (fun j ↦ m (k + 1 + j)) i) (fun _ _ ↦ zero_mul _),
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [d']; rw [Finsupp.comapDomain_apply, Nat.mixedRadixProd_shift]; ring
        rw [htail]
      rcases hinv k with ⟨hkAB, hk1, _, hkB⟩
      have hstep := hkAB.factor_step hk1 (fun h ↦ (h ▸ hkB) (Set.finite_singleton 0))
      rw [heval]; constructor
      · refine (hstep.2.1 q r hr_lt).trans (hih.2.trans ?_)
        simp only [d', Finsupp.comapDomain_apply]
      · by_cases hr0 : r = 0
        · have h1 : q * m k + r ∈ (pairSeq k).2 ↔ q ∈ (pairSeq (k + 1)).1 := by
            rw [hr0, add_zero]; rfl
          refine h1.trans (hih.1.trans ?_)
          constructor
          · intro h i; cases i with
            | zero => exact hr0
            | succ i =>
              have hi := h i; dsimp only [d'] at hi; rw [Finsupp.comapDomain_apply] at hi
              simpa [show 2 * (i + 1) = 2 * i + 1 + 1 by omega] using hi
          · intro h i; dsimp only [d']; rw [Finsupp.comapDomain_apply]
            simpa [show 2 * (i + 1) = 2 * i + 1 + 1 by omega] using h (i + 1)
        · constructor
          · intro hmem; exfalso
            have hdvd_r := (Nat.dvd_add_right ⟨q, mul_comm q (m k)⟩).mp (hstep.2.2.1 _ hmem)
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd_r; omega
          · intro h0; exact absurd (h0 0) hr0
  have hchar0 : ∀ n : ℕ, ∃ d : ℕ →₀ ℕ, (∀ i, d i < m i) ∧ Nat.mixedRadixEval m d = n ∧
      (∀ e : ℕ →₀ ℕ, (∀ i, e i < m i) ∧ Nat.mixedRadixEval m e = n → e = d) ∧
      (n ∈ A ↔ ∀ i, d (2 * i + 1) = 0) ∧ (n ∈ B ↔ ∀ i, d (2 * i) = 0) := fun n ↦ by
    obtain ⟨d, ⟨hd_lt, hd_eval⟩, hd_uniq⟩ := Nat.existsUnique_mixedRadixEval hm_ge2 n
    have hsupp : ∀ i ≥ d.support.sup id + 1, d i = 0 := fun i hi ↦ by
      by_contra hne
      have hle : i ≤ d.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      omega
    have hch := hchar (d.support.sup id + 1) 0 d (by simpa using hd_lt) hsupp
    have hd_ev : Nat.mixedRadixEval (fun i ↦ m (0 + i)) d = n := by simpa using hd_eval
    rw [hd_ev] at hch
    exact ⟨d, hd_lt, hd_eval, hd_uniq, hch.1, hch.2⟩
  refine ⟨m, hm_ge2, ?_, ?_⟩
  · ext n; obtain ⟨d, hd_lt, hd_eval, hd_uniq, hA_iff, _⟩ := hchar0 n
    rw [hA_iff]
    exact ⟨fun h ↦ ⟨d, hd_lt, h, hd_eval⟩,
      fun ⟨e, he_lt, he_odd, he_eval⟩ ↦ (hd_uniq e ⟨he_lt, he_eval⟩) ▸ he_odd⟩
  · ext n; obtain ⟨d, hd_lt, hd_eval, hd_uniq, _, hB_iff⟩ := hchar0 n
    rw [hB_iff]
    exact ⟨fun h ↦ ⟨d, hd_lt, h, hd_eval⟩,
      fun ⟨e, he_lt, he_even, he_eval⟩ ↦ (hd_uniq e ⟨he_lt, he_eval⟩) ▸ he_even⟩

/-- **De Bruijn–Fang–Sándor structure theorem** for infinite perfect additive complements: any
infinite pair `(A, B)` satisfying `sumRepCount A B n = 1` for all `n` coincides up to order with
`(mixedRadixEvenSet m, mixedRadixOddSet m)` for some radix sequence `m : ℕ → ℕ` with
`∀ i, 2 ≤ m i`. -/
theorem IsPerfectAdditiveComplement.eq_mixedRadix_of_infinite {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ m : ℕ → ℕ, (∀ i, 2 ≤ m i) ∧
      ((A = mixedRadixEvenSet m ∧ B = mixedRadixOddSet m) ∨
        (A = mixedRadixOddSet m ∧ B = mixedRadixEvenSet m)) := by
  rcases hAB.one_mem_xor with ⟨h1A, _⟩ | ⟨h1B, _⟩
  · obtain ⟨m, hm, hAe, hBo⟩ := eq_mixedRadix_of_infinite_one_mem hAB hA hB h1A
    exact ⟨m, hm, Or.inl ⟨hAe, hBo⟩⟩
  · obtain ⟨m, hm, hBe, hAo⟩ := eq_mixedRadix_of_infinite_one_mem hAB.symm hB hA h1B
    exact ⟨m, hm, Or.inr ⟨hAo, hBe⟩⟩

private lemma tendsto_max_div_sqrt_of_finite_left {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B) (hAfin : A.Finite) :
    Filter.Tendsto (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
      Filter.atTop Filter.atTop := by
  obtain ⟨c, hc⟩ := hAB.isAdditiveComplement.exists_linear_lower_bound
  have hK_pos : (0 : ℝ) < (A.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hAfin).mpr ⟨0, hAB.zero_mem_left⟩)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Real.tendsto_sqrt_atTop.atTop_div_const (by positivity : 0 < 2 * (A.ncard : ℝ)))
  filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * (c : ℝ)))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2c : 2 * (c : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hx1)
  have hA_le : A.realCount x ≤ A.ncard := by
    rw [realCount_eq_natCount_floor A hx0, natCount_def]
    exact Set.ncard_le_ncard Set.inter_subset_left hAfin
  have hB_ge : x / (2 * (A.ncard : ℝ)) ≤ (B.realCount x : ℝ) := by
    have hprod : x - (c : ℝ) ≤ (A.ncard : ℝ) * (B.realCount x : ℝ) :=
      (hc x).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA_le) (Nat.cast_nonneg _))
    calc x / (2 * (A.ncard : ℝ)) = (x / 2) / (A.ncard : ℝ) := by ring
      _ ≤ (x - (c : ℝ)) / (A.ncard : ℝ) := div_le_div_of_nonneg_right (by linarith) hK_pos.le
      _ ≤ (B.realCount x : ℝ) := (div_le_iff₀' hK_pos).mpr hprod
  have hmax_ge : (B.realCount x : ℝ) ≤ (max (A.realCount x) (B.realCount x) : ℝ) := by
    exact_mod_cast le_max_right (A.realCount x) (B.realCount x)
  calc Real.sqrt x / (2 * (A.ncard : ℝ))
      = (Real.sqrt x * Real.sqrt x / Real.sqrt x) / (2 * (A.ncard : ℝ)) := by
          rw [mul_div_cancel_right₀ _ hsqrt_pos.ne']
    _ = (x / (2 * (A.ncard : ℝ))) / Real.sqrt x := by rw [Real.mul_self_sqrt hx0]; ring
    _ ≤ (B.realCount x : ℝ) / Real.sqrt x := div_le_div_of_nonneg_right hB_ge hsqrt_pos.le
    _ ≤ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x :=
        div_le_div_of_nonneg_right hmax_ge hsqrt_pos.le

/-- Divergence of `max (A.realCount x) (B.realCount x) / Real.sqrt x` to `+∞` for any perfect
additive complement `(A, B)` with at least one finite factor. -/
theorem IsPerfectAdditiveComplement.tendsto_max_div_sqrt_of_finite {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B) (hfin : A.Finite ∨ B.Finite) :
    Filter.Tendsto (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
      Filter.atTop Filter.atTop := by
  rcases hfin with hA | hB
  · exact tendsto_max_div_sqrt_of_finite_left hAB hA
  · simpa [max_comm] using tendsto_max_div_sqrt_of_finite_left hAB.symm hB

end PerfectAdditiveComplement

/-! ### 5. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive infinite-factor witness: the binary Moser–de Bruijn Cantor sets `mixedRadixEvenSet`
and `mixedRadixOddSet` with constant radix `2` form an infinite perfect additive complement. -/
theorem isPerfectAdditiveComplement_mixedRadix_binary :
    (mixedRadixEvenSet fun _ ↦ 2).IsPerfectAdditiveComplement (mixedRadixOddSet fun _ ↦ 2) ∧
      (mixedRadixEvenSet fun _ ↦ 2).Infinite ∧
      (mixedRadixOddSet fun _ ↦ 2).Infinite :=
  ⟨isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet fun _ ↦ le_rfl,
    mixedRadixEvenSet_infinite fun _ ↦ le_rfl,
    mixedRadixOddSet_infinite fun _ ↦ le_rfl⟩

/-- Negative witness: `{n | Even n}` and `{0} ∪ {n | Odd n}` form an asymptotic additive
complement (see `Set.isAdditiveComplement_even_odd`) that is not perfect because `3 = 0 + 3 = 2 + 1`
has at least two representations. -/
theorem not_isPerfectAdditiveComplement_even_odd_zero :
    ¬ ({n : ℕ | Even n}).IsPerfectAdditiveComplement ({0} ∪ {n : ℕ | Odd n}) := by
  intro hperf
  obtain ⟨⟨a, b⟩, _, huniq⟩ := (isPerfectAdditiveComplement_iff.mp hperf) 3
  have h1 := huniq (0, 3) ⟨⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, by omega⟩
  have h2 := huniq (2, 1) ⟨⟨1, rfl⟩, Or.inr ⟨0, rfl⟩, by omega⟩
  exact absurd (Prod.ext_iff.mp (h1.trans h2.symm)).1 (by decide)

end Witnesses

end Set
