module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import PaperLib.Combinatorics.Additive.HigherSidon

/-!
# Tuple Representation Counts, Cauchy Convolution, and Generating Series

This module develops ordered `k`-tuple representation counts `Set.tupleRepCount A k n` on subsets
`A : Set ℕ`, counting tuples `x : Fin k → ℕ` with entries in `A` and total sum `n`:

1. **Core definitions and basic properties (`Set.tupleRepCount`)**: finiteness of representation
   fibers, exact evaluations at `k = 0, 1, 2` (including the bridge to `Set.sumRepCount`),
   vanishing on `∅`, subset monotonicity, positivity/vanishing characterizations, bridge to
   `Finset.addRepCount`, and finite-prefix congruence.
2. **Cauchy convolution, recurrence, and generating series**: unilateral Cauchy convolution
   recurrences for `k + 1` and `k₁ + k₂` via `TauCeti.cauchyConv` (both over `ℕ` and cast to any
   semiring `R`), the formal power series identity for `(PowerSeries.mk (A.indicator 1)) ^ k`,
   and the filtered-sum recurrence.
3. **Counting bounds, universal set formula, and monotonicity witnesses**: prefix-sum and pointwise
   bounds in terms of `Set.natCount`, exact stars-and-bars formulas `(n + k - 1).choose (k - 1)`
   on `Set.univ`, strict monotonicity of `(Set.univ).tupleRepCount k` for `2 ≤ k`, and negative
   witnesses for `k = 1` on `Set.univ` and for `{n : ℕ | Even n}` at all `1 ≤ k`.

## Main declarations

- `Set.tupleRepCount`, `Set.tupleRepCount_def`, `Set.finite_tupleRepSet`,
  `Set.tupleRepCount_zero`, `Set.tupleRepCount_one`, `Set.tupleRepCount_two_eq_sumRepCount`,
  `Set.tupleRepCount_empty`, `Set.tupleRepCount_mono_set`, `Set.tupleRepCount_pos_iff`,
  `Set.tupleRepCount_eq_zero_iff`, `Set.tupleRepCount_eq_addRepCount_finset`,
  `Set.tupleRepCount_prefix_congr`: ordered `k`-tuple representation counts and basic API.
- `Set.tupleRepCount_succ_eq_cauchyConv`, `Set.tupleRepCount_cast_succ_eq_cauchyConv`,
  `Set.tupleRepCount_add_eq_cauchyConv`, `PowerSeries.mk_indicator_pow`,
  `PowerSeries.coeff_mk_indicator_pow`, `Set.tupleRepCount_succ_eq_sum_filter`:
  Cauchy convolution recurrences, generating series powers, and filtered-sum formula.
- `Set.sum_range_tupleRepCount_le`, `Set.tupleRepCount_le_natCount_pow`,
  `Set.tupleRepCount_univ`, `Set.tupleRepCount_univ_succ`,
  `Set.strictMono_tupleRepCount_univ`, `Set.not_strictMono_tupleRepCount_univ_one`,
  `Set.not_strictMono_tupleRepCount_even`: counting bounds, universal stars-and-bars formula,
  and positive/sharpness monotonicity witnesses.

## References

* Jeffrey Shallit, *A Dombi Counterexample with Positive Lower Density*, arXiv:2302.02138 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped PowerSeries

namespace Set

/-! ### 1. Core definitions and basic API -/

section Core

/-- Number of ordered `k`-tuples `x : Fin k → ℕ` with all entries in `A` and total sum `n`. -/
noncomputable def tupleRepCount (A : Set ℕ) (k n : ℕ) : ℕ :=
  {x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = n}.ncard

/-- Definitional unfolding of `Set.tupleRepCount`. -/
theorem tupleRepCount_def (A : Set ℕ) (k n : ℕ) :
    A.tupleRepCount k n = {x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = n}.ncard :=
  rfl

/-- Every tuple-representation fiber `{x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = n}` is
finite. -/
theorem finite_tupleRepSet (A : Set ℕ) (k n : ℕ) :
    {x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = n}.Finite := by
  refine ((Fintype.piFinset fun _ : Fin k ↦ Finset.Iic n).finite_toSet).subset ?_
  intro x ⟨_, hx⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Iic, ← hx]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- At `k = 0`, `A.tupleRepCount 0 n` equals `1` if `n = 0` and `0` otherwise. -/
@[simp, grind =]
theorem tupleRepCount_zero (A : Set ℕ) (n : ℕ) :
    A.tupleRepCount 0 n = if n = 0 then 1 else 0 := by
  rw [tupleRepCount_def]
  split_ifs with hn
  · subst hn
    have hsing : {x : Fin 0 → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = 0} = {Fin.elim0} := by
      ext x
      simp [Subsingleton.elim x Fin.elim0]
    rw [hsing, Set.ncard_singleton]
  · have hempty : {x : Fin 0 → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = n} = ∅ := by
      ext x
      simp [Ne.symm hn]
    rw [hempty, Set.ncard_empty]

/-- At `k = 1`, `A.tupleRepCount 1 n` equals `1` if `n ∈ A` and `0` otherwise. -/
@[simp, grind =]
theorem tupleRepCount_one (A : Set ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    A.tupleRepCount 1 n = if n ∈ A then 1 else 0 := by
  rw [tupleRepCount_def]
  split_ifs with hn
  · have hsing : {x : Fin 1 → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = n} = {fun _ ↦ n} := by
      ext x
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.sum_univ_one,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hx⟩ ↦ funext fun i ↦ by fin_cases i; exact hx,
        fun hx ↦ ⟨hx ▸ hn, by simp [hx]⟩⟩
    rw [hsing, Set.ncard_singleton]
  · have hempty : {x : Fin 1 → ℕ | (∀ i, x i ∈ A) ∧ ∑ i, x i = n} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.sum_univ_one,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxA, hxn⟩
      exact hn (hxn ▸ hxA)
    rw [hempty, Set.ncard_empty]

/-- At tuple length `k = 2`, `A.tupleRepCount 2 n` coincides with `A.sumRepCount A n`. -/
theorem tupleRepCount_two_eq_sumRepCount (A : Set ℕ) (n : ℕ) :
    A.tupleRepCount 2 n = A.sumRepCount A n := by
  rw [tupleRepCount_def, sumRepCount_def]
  refine Set.ncard_congr (fun x _ ↦ (x 0, x 1)) ?_ ?_ ?_
  · intro x ⟨hxA, hsum⟩
    simp only [Fin.sum_univ_two] at hsum
    exact ⟨hxA 0, hxA 1, hsum⟩
  · intro x₁ x₂ _ _ h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    refine ⟨![a, b], ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩, rfl⟩
    simp [Fin.sum_univ_two, hab]

/-- For `1 ≤ k`, `(∅ : Set ℕ).tupleRepCount k n = 0`. -/
@[simp]
theorem tupleRepCount_empty {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∅ : Set ℕ).tupleRepCount k n = 0 := by
  rw [tupleRepCount_def]
  have hempty : {x : Fin k → ℕ | (∀ i, x i ∈ (∅ : Set ℕ)) ∧ ∑ i, x i = n} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx
    exact (hx ⟨0, hk⟩).elim
  rw [hempty, Set.ncard_empty]

/-- Monotonicity of `Set.tupleRepCount` with respect to subset inclusion. -/
theorem tupleRepCount_mono_set {A B : Set ℕ} (hAB : A ⊆ B) (k n : ℕ) :
    A.tupleRepCount k n ≤ B.tupleRepCount k n :=
  Set.ncard_le_ncard (fun _ ⟨hxA, hsum⟩ ↦ ⟨fun i ↦ hAB (hxA i), hsum⟩)
    (finite_tupleRepSet B k n)

/-- Positivity characterization of `Set.tupleRepCount`. -/
theorem tupleRepCount_pos_iff {A : Set ℕ} {k n : ℕ} :
    0 < A.tupleRepCount k n ↔ ∃ x : Fin k → ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n := by
  rw [tupleRepCount_def, Set.ncard_pos (finite_tupleRepSet A k n)]
  rfl

/-- Vanishing characterization of `Set.tupleRepCount`. -/
theorem tupleRepCount_eq_zero_iff {A : Set ℕ} {k n : ℕ} :
    A.tupleRepCount k n = 0 ↔ ¬ ∃ x : Fin k → ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n := by
  rw [← not_ne_iff, ← Nat.pos_iff_ne_zero, tupleRepCount_pos_iff]

private lemma tupleRepCount_eq_card_filter_of_le (A : Set ℕ) [DecidablePred (· ∈ A)]
    {k n M : ℕ} (hnM : n ≤ M) :
    A.tupleRepCount k n =
      ((Fintype.piFinset fun _ : Fin k ↦ (Finset.Iic M).filter (· ∈ A)).filter
        fun x ↦ ∑ i, x i = n).card := by
  rw [tupleRepCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_Iic]
  refine ⟨fun ⟨hxA, hsum⟩ ↦ ⟨fun i ↦ ⟨?_, hxA i⟩, hsum⟩,
    fun ⟨hxF, hsum⟩ ↦ ⟨fun i ↦ (hxF i).2, hsum⟩⟩
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hle.trans (hsum ▸ hnM)

/-- Bridge between `Set.tupleRepCount` and `Finset.addRepCount` on the finite prefix
`A ∩ [0, n]`. -/
theorem tupleRepCount_eq_addRepCount_finset (A : Set ℕ) [DecidablePred (· ∈ A)] (k n : ℕ) :
    A.tupleRepCount k n = Finset.addRepCount k ((Finset.Iic n).filter (· ∈ A)) n := by
  rw [Finset.addRepCount_def]
  exact tupleRepCount_eq_card_filter_of_le A le_rfl

/-- `A.tupleRepCount k n` depends only on `A ∩ [0, N]` whenever `n ≤ N`. -/
theorem tupleRepCount_prefix_congr {A B : Set ℕ} {N : ℕ}
    (hAB : ∀ m ≤ N, m ∈ A ↔ m ∈ B) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    A.tupleRepCount k n = B.tupleRepCount k n := by
  rw [tupleRepCount_def, tupleRepCount_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxA, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩, fun ⟨hxB, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  · have hle : x i ≤ N :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (hsum ▸ hn)
    exact (hAB (x i) hle).mp (hxA i)
  · have hle : x i ≤ N :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (hsum ▸ hn)
    exact (hAB (x i) hle).mpr (hxB i)

end Core

/-! ### 2. Cauchy convolution, recurrence, and generating series -/

section CauchyAndPowerSeries

/-- One-step Cauchy convolution recurrence for `Set.tupleRepCount` over `ℕ`. -/
theorem tupleRepCount_succ_eq_cauchyConv (A : Set ℕ) (k n : ℕ) :
    A.tupleRepCount (k + 1) n =
      TauCeti.cauchyConv (A.indicator (1 : ℕ → ℕ)) (A.tupleRepCount k) n := by
  classical
  let FA : Finset ℕ := (Finset.Iic n).filter (· ∈ A)
  let F : Finset (Fin (k + 1) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (k + 1) ↦ FA).filter fun x ↦ ∑ i, x i = n
  have hcard : A.tupleRepCount (k + 1) n = F.card :=
    tupleRepCount_eq_card_filter_of_le A le_rfl
  have hfib : F.card = ∑ j ∈ Finset.range (n + 1), (F.filter fun x ↦ x 0 = j).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.mpr]
    intro x hx
    have hx0 : x 0 ∈ FA :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 0
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_filter.mp hx0).1))
  rw [hcard, hfib, TauCeti.cauchyConv_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjA : j ∈ A
  · have hind : A.indicator (1 : ℕ → ℕ) j = 1 := by simp [hjA]
    rw [hind, one_mul, tupleRepCount_eq_card_filter_of_le A (Nat.sub_le n j)]
    refine Finset.card_nbij' Fin.tail (Fin.cons (α := fun _ ↦ ℕ) j) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hxF := Finset.mem_filter.mp hx.1
      have hxpi := Fintype.mem_piFinset.mp hxF.1
      have hsum_succ : x 0 + ∑ i : Fin k, x i.succ = n := by
        simpa [Fin.sum_univ_succ] using hxF.2
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i ↦ hxpi i.succ, by change ∑ i : Fin k, x i.succ = n - j; omega⟩
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨⟨fun i ↦ ?_, ?_⟩, rfl⟩
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj_le, hjA⟩
        · exact hy.1 i'
      · rw [Fin.sum_univ_succ]
        change j + ∑ i' : Fin k, y i' = n
        omega
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      ext i
      refine Fin.cases ?_ (fun _ ↦ rfl) i
      exact hx.2.symm
    · intro y _
      ext i
      simp
  · have hind : A.indicator (1 : ℕ → ℕ) j = 0 := by simp [hjA]
    rw [hind, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxj
    have hx0 : x 0 ∈ FA := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 0
    exact hjA (hxj ▸ (Finset.mem_filter.mp hx0).2)

/-- Semiring-cast one-step Cauchy convolution recurrence for `Set.tupleRepCount`. -/
theorem tupleRepCount_cast_succ_eq_cauchyConv {R : Type*} [Semiring R]
    (A : Set ℕ) (k n : ℕ) :
    (A.tupleRepCount (k + 1) n : R) =
      TauCeti.cauchyConv (A.indicator (1 : ℕ → R)) (fun m ↦ (A.tupleRepCount k m : R)) n := by
  rw [tupleRepCount_succ_eq_cauchyConv, TauCeti.cauchyConv_def, TauCeti.cauchyConv_def,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul]
  congr 1
  by_cases hj : j ∈ A <;> simp [hj]

/-- General tuple-length splitting identity for `Set.tupleRepCount` via `TauCeti.cauchyConv`. -/
theorem tupleRepCount_add_eq_cauchyConv (A : Set ℕ) (k₁ k₂ n : ℕ) :
    A.tupleRepCount (k₁ + k₂) n =
      TauCeti.cauchyConv (A.tupleRepCount k₁) (A.tupleRepCount k₂) n := by
  induction k₁ generalizing n with
  | zero =>
    rw [zero_add, TauCeti.cauchyConv_def]
    have hzero : ∀ j ∈ Finset.range (n + 1),
        A.tupleRepCount 0 j * A.tupleRepCount k₂ (n - j) =
          if j = 0 then A.tupleRepCount k₂ n else 0 := by
      intro j _
      by_cases hj : j = 0 <;> simp [hj]
    rw [Finset.sum_congr rfl hzero, Finset.sum_ite_eq']
    simp
  | succ k₁ ih =>
    rw [show (k₁ + 1) + k₂ = (k₁ + k₂) + 1 by omega, tupleRepCount_succ_eq_cauchyConv]
    have hcongr : TauCeti.cauchyConv (A.indicator (1 : ℕ → ℕ)) (A.tupleRepCount (k₁ + k₂)) n =
        TauCeti.cauchyConv (A.indicator (1 : ℕ → ℕ))
          (TauCeti.cauchyConv (A.tupleRepCount k₁) (A.tupleRepCount k₂)) n :=
      TauCeti.cauchyConv_congr_right fun m _ ↦ ih m
    rw [hcongr, ← TauCeti.cauchyConv_assoc]
    exact TauCeti.cauchyConv_congr_left fun m _ ↦ (tupleRepCount_succ_eq_cauchyConv A k₁ m).symm

/-- Filtered-sum recurrence for `Set.tupleRepCount` over `[DecidablePred (· ∈ A)]`. -/
theorem tupleRepCount_succ_eq_sum_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (k n : ℕ) :
    A.tupleRepCount (k + 1) n =
      ∑ j ∈ (Finset.range (n + 1)).filter (· ∈ A), A.tupleRepCount k (n - j) := by
  rw [tupleRepCount_succ_eq_cauchyConv, TauCeti.cauchyConv_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ A <;> simp [hj]

end CauchyAndPowerSeries

end Set

namespace PowerSeries

/-- The `k`-th power of the formal power series of the indicator of `A : Set ℕ` has coefficient
sequence `fun n ↦ (A.tupleRepCount k n : R)`. -/
theorem mk_indicator_pow {R : Type*} [Semiring R] (A : Set ℕ) (k : ℕ) :
    (PowerSeries.mk (A.indicator (1 : ℕ → R)) : R⟦X⟧) ^ k =
      PowerSeries.mk fun n ↦ (A.tupleRepCount k n : R) := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  | succ k ih =>
    rw [pow_succ', ih, ← PowerSeries.mk_cauchyConv]
    ext n
    simp [Set.tupleRepCount_cast_succ_eq_cauchyConv]

/-- The `n`-th coefficient of `(PowerSeries.mk (A.indicator (1 : ℕ → R))) ^ k` equals
`(A.tupleRepCount k n : R)` over any semiring `R`. -/
theorem coeff_mk_indicator_pow {R : Type*} [Semiring R] (A : Set ℕ) (k n : ℕ) :
    ((PowerSeries.mk (A.indicator (1 : ℕ → R)) : R⟦X⟧) ^ k).coeff n =
      (A.tupleRepCount k n : R) := by
  rw [mk_indicator_pow, coeff_mk]

end PowerSeries

namespace Set

/-! ### 3. Counting bounds, universal set formula, and monotonicity witnesses -/

section BoundsAndWitnesses

/-- Prefix-sum upper bound `∑ n ≤ N, A.tupleRepCount k n ≤ (A.natCount N) ^ k`. -/
theorem sum_range_tupleRepCount_le (A : Set ℕ) (k N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), A.tupleRepCount k n ≤ (A.natCount N) ^ k := by
  classical
  let FA : Finset ℕ := (Finset.Iic N).filter (· ∈ A)
  let img : Finset ℕ := (Fintype.piFinset fun _ : Fin k ↦ FA).image fun x ↦ ∑ i, x i
  have hle_add : ∀ n ∈ Finset.range (N + 1), A.tupleRepCount k n ≤ Finset.addRepCount k FA n := by
    intro n hn
    rw [tupleRepCount_eq_addRepCount_finset]
    refine Finset.addRepCount_mono ?_ n
    exact Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.mpr (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hn)))
  have hsum1 : ∑ n ∈ Finset.range (N + 1), A.tupleRepCount k n ≤
      ∑ n ∈ Finset.range (N + 1), Finset.addRepCount k FA n :=
    Finset.sum_le_sum hle_add
  have hsum2 : ∑ n ∈ Finset.range (N + 1), Finset.addRepCount k FA n =
      ∑ n ∈ Finset.range (N + 1) ∩ img, Finset.addRepCount k FA n := by
    refine (Finset.sum_subset Finset.inter_subset_left fun n hn hni ↦ ?_).symm
    rw [Finset.mem_inter, not_and] at hni
    exact Finset.addRepCount_eq_zero_iff.mpr (hni hn)
  have hsum3 : ∑ n ∈ Finset.range (N + 1) ∩ img, Finset.addRepCount k FA n ≤
      ∑ n ∈ img, Finset.addRepCount k FA n :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hsum4 : ∑ n ∈ img, Finset.addRepCount k FA n = (A.natCount N) ^ k := by
    rw [Finset.sum_addRepCount, ← natCount_eq_card_filter]
  exact hsum1.trans (hsum2.le.trans (hsum3.trans hsum4.le))

/-- Pointwise upper bound `A.tupleRepCount k n ≤ (A.natCount n) ^ (k - 1)` for `1 ≤ k`. -/
theorem tupleRepCount_le_natCount_pow (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    A.tupleRepCount k n ≤ (A.natCount n) ^ (k - 1) := by
  classical
  rw [tupleRepCount_eq_addRepCount_finset, natCount_eq_card_filter]
  exact Finset.addRepCount_le_card_pow hk _ n

/-- Stars-and-bars formula on `Set.univ` at tuple length `k + 1`:
`(Set.univ : Set ℕ).tupleRepCount (k + 1) n = (n + k).choose k`. -/
theorem tupleRepCount_univ_succ (k n : ℕ) :
    (Set.univ : Set ℕ).tupleRepCount (k + 1) n = Nat.choose (n + k) k := by
  induction k generalizing n with
  | zero =>
    classical
    simp
  | succ k ih =>
    classical
    rw [tupleRepCount_succ_eq_sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (· ∈ (Set.univ : Set ℕ)) = Finset.range (n + 1) := by
      ext j; simp
    rw [hfilt, ← Finset.sum_range_reflect]
    have hterm : ∑ j ∈ Finset.range (n + 1),
        (Set.univ : Set ℕ).tupleRepCount (k + 1) (n - (n + 1 - 1 - j)) =
        ∑ i ∈ Finset.range (n + 1), Nat.choose (i + k) k := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [show n - (n + 1 - 1 - i) = i by omega, ih i]
    rw [hterm, Nat.sum_range_add_choose, add_assoc]

/-- Stars-and-bars formula on `Set.univ` for `1 ≤ k`:
`(Set.univ : Set ℕ).tupleRepCount k n = (n + k - 1).choose (k - 1)`. -/
theorem tupleRepCount_univ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Set.univ : Set ℕ).tupleRepCount k n = Nat.choose (n + k - 1) (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa [Nat.add_sub_assoc] using tupleRepCount_univ_succ k' n

/-- For `2 ≤ k`, `(Set.univ : Set ℕ).tupleRepCount k` is strictly monotone. -/
theorem strictMono_tupleRepCount_univ {k : ℕ} (hk : 2 ≤ k) :
    StrictMono ((Set.univ : Set ℕ).tupleRepCount k) := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk
  subst hk'
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [tupleRepCount_univ_succ, tupleRepCount_univ_succ]
  have hpos : 0 < Nat.choose (n + (k' + 1)) k' := Nat.choose_pos (by omega)
  have hpascal : Nat.choose (n + 1 + (k' + 1)) (k' + 1) =
      Nat.choose (n + (k' + 1)) k' + Nat.choose (n + (k' + 1)) (k' + 1) := by
    rw [show n + 1 + (k' + 1) = (n + (k' + 1)) + 1 by omega]
    exact Nat.choose_succ_succ (n + (k' + 1)) k'
  omega

/-- Sharpness witness for `k = 1`: `(Set.univ : Set ℕ).tupleRepCount 1` is constant `1`, hence
not strictly monotone. -/
theorem not_strictMono_tupleRepCount_univ_one :
    ¬ StrictMono ((Set.univ : Set ℕ).tupleRepCount 1) := by
  classical
  intro h
  have hlt := h Nat.zero_lt_one
  simp at hlt

/-- Negative witness: for every `1 ≤ k`, `{n : ℕ | Even n}.tupleRepCount k` vanishes at odd `1`,
hence is not strictly monotone. -/
theorem not_strictMono_tupleRepCount_even {k : ℕ} (hk : 1 ≤ k) :
    ¬ StrictMono ({n : ℕ | Even n}.tupleRepCount k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  intro h
  have hlt := h Nat.zero_lt_one
  have hzero : ({n : ℕ | Even n}.tupleRepCount k'.succ 1) = 0 := by
    rw [tupleRepCount_eq_zero_iff]
    rintro ⟨x, hxEven, hsum⟩
    have h2 : 2 ∣ ∑ i, x i := Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp (hxEven i)
    rw [hsum] at h2
    omega
  omega

end BoundsAndWitnesses

end Set
