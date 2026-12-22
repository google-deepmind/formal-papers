/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Ordered Compositions and Indicator Generating Series

This module develops ordered $k$-composition counts `Set.compCount` on `Set ℕ` together with
indicator generating power series `PowerSeries.indicatorSeries` and their difference-coefficient
characterizations of strict monotonicity:

1. **Ordered $k$-compositions (`Set.compCount`)**: the cardinality
   `Set.compCount k A n = #{c : Fin k → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n}` of ordered
   $k$-tuples from `A` summing to `n`, with base cases `k = 0, 1, 2`, the one-step convolution
   recurrence `Set.compCount_succ_eq_sum`, iterated `TauCeti.cauchyConv` bridges, subset
   monotonicity, and positivity characterization.
2. **Indicator generating power series (`PowerSeries.indicatorSeries`)**: the formal power series
   $\sum_{n \in A} X^n \in R\llbracket X\rrbracket$ over any semiring `R`, complement identity
   over rings `PowerSeries.indicatorSeries_compl_eq_mk_one_sub`, the generating-function identity
   `PowerSeries.coeff_indicatorSeries_pow`, and coefficient formulas for
   `(1 - PowerSeries.X) * PowerSeries.indicatorSeries R A ^ k`.
3. **Strict monotonicity and order persistence**: necessity of `0 ∈ A` for `1 ≤ k`, exact
   positivity characterizations of global (`StrictMono`) and eventual
   (`StrictMonoOn ... (Set.Ici N)`) strict monotonicity via the coefficients of
   `(1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k`, persistence of strict
   monotonicity to all higher orders `k' ≥ k` (`Set.StrictMono.compCount_mono_order`), and
   concrete examples illustrating sharpness of the hypotheses.

## Main definitions

* `Set.compCount`: number of ordered `k`-compositions `c : Fin k → ℕ` of `n` with parts in `A`.
* `PowerSeries.indicatorSeries`: formal indicator generating power series
  $\sum_{n \in A} X^n \in R\llbracket X\rrbracket$.

## Main results

* `Set.compCount_zero`, `Set.compCount_one`, `Set.compCount_one_of_mem`,
  `Set.compCount_one_of_notMem`, `Set.compCount_le_one_of_one`, `Set.compCount_two_eq_sumRepCount`,
  `Set.compCount_succ_eq_sum`, `Set.compCount_eq_iter_cauchyConv`,
  `Set.compCount_cast_eq_iter_cauchyConv`, `Set.compCount_mono_set`, `Set.compCount_pos_iff`,
  `Set.compCount_succ_empty`, `Set.compCount_succ_univ`: elementary evaluations, one-step
  convolution recurrence, `TauCeti.cauchyConv` bridges, and stars-and-bars count.
* `PowerSeries.coeff_indicatorSeries`, `PowerSeries.coeff_indicatorSeries_eq_ite`,
  `PowerSeries.indicatorSeries_empty`, `PowerSeries.indicatorSeries_univ`,
  `PowerSeries.indicatorSeries_sdiff_eq_sub`, `PowerSeries.indicatorSeries_compl_eq_mk_one_sub`,
  `PowerSeries.coeff_indicatorSeries_pow`, `PowerSeries.indicatorSeries_pow_eq_mk_compCount`,
  `PowerSeries.coeff_zero_one_sub_X_mul_indicatorSeries_pow`,
  `PowerSeries.coeff_succ_one_sub_X_mul_indicatorSeries_pow`: indicator generating series and
  difference-coefficient formulas.
* `Set.not_strictMono_compCount_zero`, `Set.not_strictMono_compCount_one`,
  `Set.zero_mem_of_strictMono_compCount`, `Set.strictMonoOn_Ici_compCount_iff_forall_pos_coeff`,
  `Set.strictMono_compCount_iff_forall_pos_coeff`,
  `Set.eventually_strictMono_compCount_iff_eventually_pos_coeff`,
  `Set.StrictMono.compCount_mono_order`: strict monotonicity criteria and order persistence.
* `Set.compCount_two_univ`, `Set.strictMono_compCount_two_univ`, `Set.strictMono_compCount_univ`,
  `Set.not_strictMono_compCount_univ_one`, `Set.not_strictMono_compCount_three_Ici_one`,
  `Set.strictMonoOn_compCount_three_Ici_one`: concrete examples and sharpness of the hypotheses.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, Chapter 1, Section 1.2, ISBN 978-1-107-60262-5.
* Jason P. Bell, Jeffrey Shallit, *Counterexamples to a Conjecture of Dombi in Additive Number
  Theory*, arXiv:2212.12473 (2022) (source licensed under CC BY 4.0).

## Tags

ordered compositions, generating series, power series, strict monotonicity, additive combinatorics
-/

public section

namespace Set

/-! ### 1. Ordered $k$-compositions on `Set ℕ` -/

section CompCount

/-- Number of ordered `k`-compositions `c : Fin k → ℕ` of `n` whose parts all lie in `A`. -/
@[expose] noncomputable def compCount (k : ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  {c : Fin k → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n}.ncard

/-- Definitional unfolding of `Set.compCount`. -/
theorem compCount_def (k : ℕ) (A : Set ℕ) (n : ℕ) :
    compCount k A n = {c : Fin k → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n}.ncard := rfl

private lemma finite_compSet (k : ℕ) (A : Set ℕ) (n : ℕ) :
    {c : Fin k → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n}.Finite := by
  refine (Set.finite_range fun (f : Fin k → Fin (n + 1)) i ↦ (f i : ℕ)).subset ?_
  intro c ⟨_, hsum⟩
  have hle : ∀ i, c i < n + 1 := fun i ↦
    Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hsum)
  exact ⟨fun i ↦ ⟨c i, hle i⟩, rfl⟩

/-- Evaluation of `Set.compCount` at order `0`: `1` at `n = 0` and `0` for `n > 0`. -/
@[simp]
theorem compCount_zero (A : Set ℕ) (n : ℕ) :
    compCount 0 A n = if n = 0 then 1 else 0 := by
  rw [compCount_def]
  by_cases hn : n = 0
  · subst hn
    have huniv : {c : Fin 0 → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = 0} = Set.univ := by
      ext c
      simp
    rw [huniv]
    simp
  · have hempty : {c : Fin 0 → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n} = ∅ := by
      ext c
      simp [eq_comm, hn]
    rw [hempty]
    simp [hn]

/-- Evaluation of `Set.compCount` at order `1`. -/
theorem compCount_one (A : Set ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    compCount 1 A n = if n ∈ A then 1 else 0 := by
  rw [compCount_def]
  by_cases hn : n ∈ A
  · have hsing : {c : Fin 1 → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n} = {fun _ ↦ n} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_one]
      constructor
      · rintro ⟨_, hc⟩
        ext i
        rw [Fin.fin_one_eq_zero i, hc]
      · rintro rfl
        exact ⟨fun _ ↦ hn, rfl⟩
    rw [hsing]
    simp [hn]
  · have hempty : {c : Fin 1 → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, Fin.sum_univ_one]
      intro hc hsum
      exact hn (hsum ▸ hc 0)
    rw [hempty]
    simp [hn]

/-- Order-`1` composition count at `n ∈ A` equals `1`. -/
@[simp]
theorem compCount_one_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    compCount 1 A n = 1 := by
  classical
  simp [compCount_one, hn]

/-- Order-`1` composition count at `n ∉ A` equals `0`. -/
@[simp]
theorem compCount_one_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    compCount 1 A n = 0 := by
  classical
  simp [compCount_one, hn]

/-- Every `1`-composition count is at most `1`. -/
theorem compCount_le_one_of_one (A : Set ℕ) (n : ℕ) : compCount 1 A n ≤ 1 := by
  classical
  rw [compCount_one]
  split_ifs <;> omega

/-- Identification of order-`2` composition counts with `Set.sumRepCount A A n`. -/
theorem compCount_two_eq_sumRepCount (A : Set ℕ) (n : ℕ) :
    compCount 2 A n = sumRepCount A A n := by
  rw [compCount_def, sumRepCount_def]
  refine Set.ncard_congr (fun c _ ↦ (c 0, c 1)) ?_ ?_ ?_
  · intro c ⟨hcA, hsum⟩
    refine ⟨hcA 0, hcA 1, ?_⟩
    simpa [Fin.sum_univ_two] using hsum
  · intro c₁ c₂ _ _ h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    refine ⟨![a, b], ⟨fun i ↦ ?_, ?_⟩, rfl⟩
    · fin_cases i <;> assumption
    · simpa [Fin.sum_univ_two] using hab

private lemma ncard_biUnion_pairwiseDisjoint {α : Type*} {s : Finset ℕ} {F : ℕ → Set α}
    (hfin : ∀ a ∈ s, (F a).Finite) (hdisj : ∀ a b, a ≠ b → Disjoint (F a) (F b)) :
    (⋃ a ∈ (s : Set ℕ), F a).ncard = ∑ a ∈ s, (F a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hmem_fin : (⋃ b ∈ (s : Set ℕ), F b).Finite :=
      (s.finite_toSet.biUnion fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb))
    have hdisj_a : Disjoint (F a) (⋃ b ∈ (s : Set ℕ), F b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj a b fun hab ↦ has (hab ▸ hb)
    have hEq : (⋃ b ∈ ((insert a s : Finset ℕ) : Set ℕ), F b) =
        F a ∪ ⋃ b ∈ (s : Set ℕ), F b := by
      ext x
      simp
    rw [hEq, Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hmem_fin,
      Finset.sum_insert has, ih fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)]

/-- One-step recursive sum formula for `Set.compCount (k + 1) A n`. -/
theorem compCount_succ_eq_sum (k : ℕ) (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    compCount (k + 1) A n =
      ∑ a ∈ Finset.range (n + 1), if a ∈ A then compCount k A (n - a) else 0 := by
  let S : Set (Fin (k + 1) → ℕ) := {c | (∀ i, c i ∈ A) ∧ ∑ i, c i = n}
  let F : ℕ → Set (Fin (k + 1) → ℕ) := fun a ↦ {c | c 0 = a ∧ (∀ i, c i ∈ A) ∧ ∑ i, c i = n}
  have hS_eq : S = ⋃ a ∈ (Finset.range (n + 1) : Set ℕ), F a := by
    ext c
    simp only [S, F, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hcA, hsum⟩
      have h0le : c 0 ≤ n :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (0 : Fin (k + 1)))).trans_eq hsum
      exact ⟨c 0, Nat.lt_succ_of_le h0le, rfl, hcA, hsum⟩
    · rintro ⟨_, _, _, hcA, hsum⟩
      exact ⟨hcA, hsum⟩
  have hfin : ∀ a ∈ Finset.range (n + 1), (F a).Finite := fun a _ ↦
    (finite_compSet (k + 1) A n).subset fun _ ⟨_, hcA, hsum⟩ ↦ ⟨hcA, hsum⟩
  have hdisj : ∀ a b, a ≠ b → Disjoint (F a) (F b) := fun a b hab ↦
    Set.disjoint_left.mpr fun _ ⟨hc0a, _⟩ ⟨hc0b, _⟩ ↦ hab (hc0a.symm.trans hc0b)
  rw [compCount_def, show {c : Fin (k + 1) → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = n} = S from rfl,
    hS_eq, ncard_biUnion_pairwiseDisjoint hfin hdisj]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  by_cases haA : a ∈ A
  · simp only [haA, ↓reduceIte, compCount_def]
    refine Set.ncard_congr (fun c _ ↦ Fin.tail c) ?_ ?_ ?_
    · intro c ⟨hc0, hcA, hsum⟩
      refine ⟨fun i ↦ hcA i.succ, ?_⟩
      rw [Fin.sum_univ_succ, hc0] at hsum
      change ∑ i : Fin k, c i.succ = n - a
      omega
    · intro c₁ c₂ ⟨hc₁0, _⟩ ⟨hc₂0, _⟩ htail
      rw [← Fin.cons_self_tail c₁, ← Fin.cons_self_tail c₂, hc₁0, hc₂0, htail]
    · intro d ⟨hdA, hdsum⟩
      refine ⟨Fin.cons a d, ⟨rfl, Fin.forall_fin_succ.mpr ⟨haA, hdA⟩, ?_⟩, ?_⟩
      · rw [Fin.sum_cons, hdsum]
        omega
      · ext i
        simp
  · simp only [haA, ↓reduceIte]
    have hempty : F a = ∅ := by
      ext c
      simp only [F, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hc0 hcA _
      exact haA (hc0 ▸ hcA 0)
    simp [hempty]

/-- Bridge between `Set.compCount` and iterated `TauCeti.cauchyConv` of `ℕ`-valued indicators. -/
theorem compCount_eq_iter_cauchyConv (k : ℕ) (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    compCount k A n =
      ((fun u ↦ TauCeti.cauchyConv (fun j ↦ if j ∈ A then 1 else 0) u)^[k]
        (fun m ↦ if m = 0 then 1 else 0)) n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', TauCeti.cauchyConv_def, compCount_succ_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ih (n - a)]
    by_cases ha : a ∈ A <;> simp [ha]

/-- Bridge between `(Set.compCount k A n : R)` and iterated `TauCeti.cauchyConv` over any
semiring `R`. -/
theorem compCount_cast_eq_iter_cauchyConv {R : Type*} [Semiring R]
    (k : ℕ) (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    (compCount k A n : R) =
      ((fun u ↦ TauCeti.cauchyConv (fun j ↦ if j ∈ A then (1 : R) else 0) u)^[k]
        (fun m ↦ if m = 0 then (1 : R) else 0)) n := by
  induction k generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply, compCount_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', TauCeti.cauchyConv_def, compCount_succ_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← ih (n - a)]
    by_cases ha : a ∈ A <;> simp [ha]

/-- Monotonicity of `Set.compCount` with respect to subset inclusion. -/
theorem compCount_mono_set (k : ℕ) {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    compCount k A n ≤ compCount k B n :=
  Set.ncard_le_ncard (fun _ ⟨hcA, hsum⟩ ↦ ⟨fun i ↦ hAB (hcA i), hsum⟩) (finite_compSet k B n)

/-- Positivity characterization of `Set.compCount`: `0 < compCount k A n` iff `n` admits at
least one ordered `k`-composition from `A`. -/
theorem compCount_pos_iff {k : ℕ} {A : Set ℕ} {n : ℕ} :
    0 < compCount k A n ↔ ∃ c : Fin k → ℕ, (∀ i, c i ∈ A) ∧ ∑ i, c i = n :=
  Set.ncard_pos (finite_compSet k A n)

/-- Positive-order composition count of `∅` vanishes identically. -/
@[simp]
theorem compCount_succ_empty (k n : ℕ) : compCount (k + 1) ∅ n = 0 := by
  classical
  rw [compCount_succ_eq_sum]
  simp

end CompCount

end Set

/-! ### 2. Indicator generating series and powers -/

namespace PowerSeries

section IndicatorSeries

/-- Formal indicator generating power series $\sum_{n \in A} X^n \in R\llbracket X\rrbracket$
for a subset `A ⊆ ℕ` and semiring `R`. -/
@[expose] noncomputable def indicatorSeries (R : Type*) [Semiring R] (A : Set ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ @ite R (n ∈ A) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `PowerSeries.indicatorSeries`. -/
theorem indicatorSeries_def (R : Type*) [Semiring R] (A : Set ℕ) :
    indicatorSeries R A =
      PowerSeries.mk fun n ↦ @ite R (n ∈ A) (Classical.propDecidable _) 1 0 := rfl

/-- Coefficient extraction for `PowerSeries.indicatorSeries`. -/
@[simp]
theorem coeff_indicatorSeries {R : Type*} [Semiring R] (A : Set ℕ) (n : ℕ) :
    coeff n (indicatorSeries R A) = @ite R (n ∈ A) (Classical.propDecidable _) 1 0 :=
  coeff_mk _ _

/-- Coefficient formula for `PowerSeries.indicatorSeries` using a supplied `Decidable (n ∈ A)`
instance. -/
theorem coeff_indicatorSeries_eq_ite {R : Type*} [Semiring R] (A : Set ℕ) (n : ℕ)
    [Decidable (n ∈ A)] :
    coeff n (indicatorSeries R A) = if n ∈ A then (1 : R) else 0 := by
  rw [coeff_indicatorSeries]
  by_cases h : n ∈ A <;> simp [h]

/-- The indicator generating series of `∅` is `0`. -/
@[simp]
theorem indicatorSeries_empty (R : Type*) [Semiring R] :
    indicatorSeries R ∅ = 0 := by
  ext n
  simp

/-- The indicator generating series of `Set.univ` is `PowerSeries.mk 1`. -/
@[simp]
theorem indicatorSeries_univ (R : Type*) [Semiring R] :
    indicatorSeries R Set.univ = PowerSeries.mk 1 := by
  ext n
  simp

/-- Set-difference identity for `PowerSeries.indicatorSeries` when `B ⊆ A`. -/
theorem indicatorSeries_sdiff_eq_sub {R : Type*} [Ring R] {A B : Set ℕ} (hBA : B ⊆ A) :
    indicatorSeries R (A \ B) = indicatorSeries R A - indicatorSeries R B := by
  ext n
  classical
  by_cases hnA : n ∈ A <;> by_cases hnB : n ∈ B
  · simp [hnA, hnB]
  · simp [hnA, hnB]
  · exact absurd (hBA hnB) hnA
  · simp [hnA, hnB]

/-- Complement identity `indicatorSeries R (Set.univ \ A) = PowerSeries.mk 1 - indicatorSeries R A`
over any ring `R`. -/
theorem indicatorSeries_compl_eq_mk_one_sub {R : Type*} [Ring R] (A : Set ℕ) :
    indicatorSeries R (Set.univ \ A) = PowerSeries.mk 1 - indicatorSeries R A := by
  rw [indicatorSeries_sdiff_eq_sub (Set.subset_univ A), indicatorSeries_univ]

/-- **Generating-function identity for ordered compositions**: for any semiring `R`, `k n : ℕ`,
and `A : Set ℕ`, the `n`-th coefficient of `indicatorSeries R A ^ k` equals
`(Set.compCount k A n : R)`. -/
theorem coeff_indicatorSeries_pow {R : Type*} [Semiring R] (k : ℕ) (A : Set ℕ) (n : ℕ) :
    coeff n (indicatorSeries R A ^ k) = (Set.compCount k A n : R) := by
  classical
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Set.compCount_zero]
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Set.compCount_succ_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coeff_indicatorSeries, ih (n - a)]
    by_cases ha : a ∈ A <;> simp [ha]

/-- Power-series identity
`indicatorSeries R A ^ k = PowerSeries.mk fun n ↦ (Set.compCount k A n : R)`. -/
theorem indicatorSeries_pow_eq_mk_compCount (R : Type*) [Semiring R] (k : ℕ) (A : Set ℕ) :
    indicatorSeries R A ^ k = PowerSeries.mk fun n ↦ (Set.compCount k A n : R) := by
  ext n
  simp [coeff_indicatorSeries_pow]

/-- Constant coefficient of `(1 - PowerSeries.X) * PowerSeries.indicatorSeries R A ^ k`. -/
@[simp]
theorem coeff_zero_one_sub_X_mul_indicatorSeries_pow {R : Type*} [Ring R]
    (k : ℕ) (A : Set ℕ) :
    coeff 0 ((1 - X) * indicatorSeries R A ^ k) = (Set.compCount k A 0 : R) := by
  rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_indicatorSeries_pow]

/-- Successor coefficient of `(1 - PowerSeries.X) * PowerSeries.indicatorSeries R A ^ k`,
giving the first difference `compCount k A (n + 1) - compCount k A n`. -/
@[simp]
theorem coeff_succ_one_sub_X_mul_indicatorSeries_pow {R : Type*} [Ring R]
    (k : ℕ) (A : Set ℕ) (n : ℕ) :
    coeff (n + 1) ((1 - X) * indicatorSeries R A ^ k) =
      (Set.compCount k A (n + 1) : R) - (Set.compCount k A n : R) := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_indicatorSeries_pow,
    coeff_indicatorSeries_pow]

end IndicatorSeries

end PowerSeries

/-! ### 3. Strict monotonicity criteria and order persistence -/

namespace Set

section StrictMono

/-- Stars-and-bars formula for ordered `(d + 1)`-compositions from `Set.univ`. -/
theorem compCount_succ_univ (d n : ℕ) :
    compCount (d + 1) Set.univ n = Nat.choose (d + n) d := by
  have h := PowerSeries.coeff_indicatorSeries_pow (R := ℤ) (d + 1) Set.univ n
  rw [PowerSeries.indicatorSeries_univ, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mk] at h
  exact_mod_cast h.symm

/-- Order-`0` composition counts are never strictly increasing. -/
theorem not_strictMono_compCount_zero (A : Set ℕ) : ¬ StrictMono (compCount 0 A) := by
  intro h
  have hlt := h Nat.zero_lt_one
  simp at hlt

/-- Order-`1` composition counts are never strictly increasing. -/
theorem not_strictMono_compCount_one (A : Set ℕ) : ¬ StrictMono (compCount 1 A) := by
  intro h
  have h01 : compCount 1 A 0 < compCount 1 A 1 := h Nat.zero_lt_one
  have h12 : compCount 1 A 1 < compCount 1 A 2 := h Nat.one_lt_two
  have hle : compCount 1 A 2 ≤ 1 := compCount_le_one_of_one A 2
  omega

/-- Strict monotonicity of `Set.compCount k A` for `1 ≤ k` forces `0 ∈ A`. -/
theorem zero_mem_of_strictMono_compCount {k : ℕ} {A : Set ℕ} (hk : 1 ≤ k)
    (hmono : StrictMono (compCount k A)) : 0 ∈ A := by
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · exact (not_strictMono_compCount_one A hmono).elim
  · by_contra h0
    have hge1 : ∀ a ∈ A, 1 ≤ a := fun a ha ↦ Nat.pos_of_ne_zero fun ha0 ↦ h0 (ha0 ▸ ha)
    have hzero : ∀ n < 2, compCount k A n = 0 := by
      intro n hn
      by_contra hne
      obtain ⟨c, hcA, hsum⟩ := compCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
      have hge : k ≤ ∑ i : Fin k, c i := by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hge1 (c i) (hcA i)
      omega
    have hlt := hmono Nat.zero_lt_one
    rw [hzero 0 (by decide), hzero 1 (by decide)] at hlt
    exact Nat.lt_irrefl 0 hlt

/-- Characterization of `StrictMonoOn (Set.compCount k A) (Set.Ici N)` via positivity of the
coefficients of `(1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k` at indices
`n ≥ N + 1`. -/
theorem strictMonoOn_Ici_compCount_iff_forall_pos_coeff {k : ℕ} {A : Set ℕ} {N : ℕ} :
    StrictMonoOn (compCount k A) (Set.Ici N) ↔
      ∀ n ≥ N + 1,
        0 < PowerSeries.coeff n ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k) := by
  constructor
  · intro hmono n hn
    cases n with
    | zero => omega
    | succ m =>
      rw [PowerSeries.coeff_succ_one_sub_X_mul_indicatorSeries_pow, sub_pos]
      exact_mod_cast hmono (show N ≤ m by omega) (show N ≤ m + 1 by omega) (Nat.lt_succ_self m)
  · intro hpos a ha b _hb hab
    have hstep : ∀ m ≥ N, compCount k A m < compCount k A (m + 1) := fun m hm ↦ by
      have hm1 := hpos (m + 1) (by omega)
      rw [PowerSeries.coeff_succ_one_sub_X_mul_indicatorSeries_pow, sub_pos] at hm1
      exact_mod_cast hm1
    have hadd : ∀ d : ℕ, compCount k A a < compCount k A (a + (d + 1)) := by
      intro d
      induction d with
      | zero => exact hstep a ha
      | succ d ih =>
        exact ih.trans (hstep (a + (d + 1)) (Nat.le_trans ha (Nat.le_add_right a (d + 1))))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    rw [hd]
    exact hadd d

/-- For any `k : ℕ`, `Set.compCount k A` is strictly increasing if and only if every
coefficient of `(1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k` is strictly positive. -/
theorem strictMono_compCount_iff_forall_pos_coeff {k : ℕ} {A : Set ℕ} :
    StrictMono (compCount k A) ↔
      ∀ n, 0 < PowerSeries.coeff n ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k) := by
  constructor
  · intro hmono n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_one_sub_X_mul_indicatorSeries_pow]
      cases k with
      | zero => simp
      | succ k =>
        have h0 : 0 ∈ A := zero_mem_of_strictMono_compCount (Nat.succ_pos k) hmono
        exact_mod_cast compCount_pos_iff.mpr ⟨fun _ ↦ 0, fun _ ↦ h0, by simp⟩
    | succ n =>
      rw [PowerSeries.coeff_succ_one_sub_X_mul_indicatorSeries_pow, sub_pos]
      exact_mod_cast hmono (Nat.lt_succ_self n)
  · intro hpos
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hn := hpos (n + 1)
    rw [PowerSeries.coeff_succ_one_sub_X_mul_indicatorSeries_pow, sub_pos] at hn
    exact_mod_cast hn

/-- Eventual strict monotonicity of `Set.compCount k A` holds if and only if the coefficients of
`(1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k` are eventually strictly positive. -/
theorem eventually_strictMono_compCount_iff_eventually_pos_coeff {k : ℕ} {A : Set ℕ} :
    (∃ N : ℕ, StrictMonoOn (compCount k A) (Set.Ici N)) ↔
      ∀ᶠ n in Filter.atTop,
        0 < PowerSeries.coeff n ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ k) := by
  constructor
  · rintro ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr
      ⟨N + 1, strictMonoOn_Ici_compCount_iff_forall_pos_coeff.mp hN⟩
  · intro hev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    exact ⟨N, strictMonoOn_Ici_compCount_iff_forall_pos_coeff.mpr fun n hn ↦
      hN n ((Nat.le_succ N).trans hn)⟩

private lemma strictMono_compCount_succ {m : ℕ} {A : Set ℕ}
    (hm : StrictMono (compCount m A)) : StrictMono (compCount (m + 1) A) := by
  have hm1 : 1 ≤ m := by
    cases m with
    | zero => exact (not_strictMono_compCount_zero A hm).elim
    | succ m => exact Nat.succ_pos m
  have h0 : 0 ∈ A := zero_mem_of_strictMono_compCount hm1 hm
  have hpos : ∀ n, 0 < PowerSeries.coeff n
      ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ m) :=
    strictMono_compCount_iff_forall_pos_coeff.mp hm
  rw [strictMono_compCount_iff_forall_pos_coeff]
  intro n
  have hmul_eq :
      (1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ (m + 1) =
        PowerSeries.indicatorSeries ℤ A *
          ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ m) := by
    rw [pow_succ']
    ring
  rw [hmul_eq, PowerSeries.coeff_mul]
  have hterm_nonneg : ∀ p ∈ Finset.antidiagonal n,
      0 ≤ PowerSeries.coeff p.1 (PowerSeries.indicatorSeries ℤ A) *
        PowerSeries.coeff p.2 ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ A ^ m) := by
    intro p _
    refine mul_nonneg ?_ (hpos p.2).le
    classical
    rw [PowerSeries.coeff_indicatorSeries]
    split_ifs <;> norm_num
  have h0n : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
  have hle := Finset.single_le_sum hterm_nonneg h0n
  have h0val : PowerSeries.coeff 0 (PowerSeries.indicatorSeries ℤ A) = 1 := by
    classical
    simp [h0]
  rw [h0val, one_mul] at hle
  exact (hpos n).trans_le hle

/-- Persistence of global strict monotonicity of `Set.compCount k A` to all higher orders
`k' ≥ k`. -/
theorem StrictMono.compCount_mono_order {k k' : ℕ} {A : Set ℕ}
    (hmono : StrictMono (compCount k A)) (hk : k ≤ k') :
    StrictMono (compCount k' A) := by
  induction k' with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact hmono
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hmono
    · exact strictMono_compCount_succ (ih (Nat.lt_succ_iff.mp hlt))

end StrictMono

/-! ### 4. Examples -/

section Examples

/-- Exact evaluation `Set.compCount 2 Set.univ n = n + 1`. -/
theorem compCount_two_univ (n : ℕ) : compCount 2 Set.univ n = n + 1 := by
  simpa [add_comm] using compCount_succ_univ 1 n

/-- `Set.compCount 2 Set.univ` is strictly increasing. -/
theorem strictMono_compCount_two_univ : StrictMono (compCount 2 Set.univ) := by
  intro m n hmn
  rw [compCount_two_univ, compCount_two_univ]
  omega

/-- For all orders `k ≥ 2`, `Set.compCount k Set.univ` is strictly increasing. -/
theorem strictMono_compCount_univ {k : ℕ} (hk : 2 ≤ k) : StrictMono (compCount k Set.univ) :=
  StrictMono.compCount_mono_order strictMono_compCount_two_univ hk

/-- `Set.compCount 1 Set.univ` is not strictly increasing, showing `2 ≤ k` is sharp. -/
theorem not_strictMono_compCount_univ_one : ¬ StrictMono (compCount 1 Set.univ) :=
  not_strictMono_compCount_one Set.univ

/-- `Set.compCount 3 (Set.Ici 1)` is not globally strictly increasing, showing `0 ∈ A` is
essential. -/
theorem not_strictMono_compCount_three_Ici_one : ¬ StrictMono (compCount 3 (Set.Ici 1)) := by
  intro h
  have h0 : 0 ∈ Set.Ici (1 : ℕ) := zero_mem_of_strictMono_compCount (by decide) h
  simp at h0

/-- `Set.compCount 3 (Set.Ici 1)` is strictly increasing on `Set.Ici 2` despite failing at `0`,
separating eventual and global strict monotonicity. -/
theorem strictMonoOn_compCount_three_Ici_one :
    StrictMonoOn (compCount 3 (Set.Ici 1)) (Set.Ici 2) := by
  rw [strictMonoOn_Ici_compCount_iff_forall_pos_coeff]
  have hIci : PowerSeries.indicatorSeries ℤ (Set.Ici 1) =
      PowerSeries.X * (PowerSeries.mk 1 : PowerSeries ℤ) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  have hpow :
      ((1 : PowerSeries ℤ) - PowerSeries.X) * PowerSeries.indicatorSeries ℤ (Set.Ici 1) ^ 3 =
        PowerSeries.X ^ 3 * PowerSeries.mk fun n ↦ (n + 1 : ℤ) := by
    rw [hIci, mul_pow]
    calc
      ((1 : PowerSeries ℤ) - PowerSeries.X) *
          (PowerSeries.X ^ 3 * (PowerSeries.mk 1 : PowerSeries ℤ) ^ 3)
          = PowerSeries.X ^ 3 *
              ((PowerSeries.mk 1 : PowerSeries ℤ) * ((1 : PowerSeries ℤ) - PowerSeries.X)) *
              (PowerSeries.mk 1 : PowerSeries ℤ) ^ 2 := by ring
      _ = PowerSeries.X ^ 3 * (PowerSeries.mk 1 : PowerSeries ℤ) ^ 2 := by
          rw [PowerSeries.mk_one_mul_one_sub_eq_one ℤ, mul_one]
      _ = PowerSeries.X ^ 3 * PowerSeries.mk fun n ↦ (n + 1 : ℤ) := by
          congr 1
          rw [show (2 : ℕ) = 1 + 1 by rfl, PowerSeries.mk_one_pow_eq_mk_choose_add]
          ext n
          simp [add_comm]
  intro n hn
  rw [hpow, show n = (n - 3) + 3 by omega, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
  positivity

end Examples

end Set
