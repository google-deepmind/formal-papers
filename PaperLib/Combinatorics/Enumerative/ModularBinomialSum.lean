module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.TypeTags

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Modular Binomial Coefficient Sums and Midpoint-Distance Ordering

For a modulus `q : ℕ`, row index `n : ℕ`, and residue target `m : ℤ`, this module studies
`Nat.modChooseSum q n m = ∑ i ∈ Nat.modChooseIndices q n m, n.choose i` over all indices
`0 ≤ i ≤ n` satisfying `(i : ℤ) ≡ m [ZMOD (q : ℤ)]`, together with the scaled midpoint
distance `Nat.modChooseDist q n m : WithTop ℕ` measuring the minimum of `|2 * i - n|` over
`i ∈ Nat.modChooseIndices q n m` (taking value `⊤` when the index set is empty).

When `3 ≤ q`, modular binomial sums in row `n` are strictly decreasing functions of
`Nat.modChooseDist q n m`: two residue classes have equal modular binomial sums if and only
if they have equal midpoint distances, and one sum is strictly larger than another if and
only if its residue class lies strictly closer to `n / 2`. At `q = 2` and `1 ≤ n`, every
residue class sum equals `2 ^ (n - 1)`, showing sharpness of `3 ≤ q`.

All declarations are proved under standard Lean axioms.

## Main declarations

- **Index sets**: `Nat.modChooseIndices`, `Nat.modChooseIndices_def`,
  `Nat.mem_modChooseIndices`, `Nat.modChooseIndices_congr`,
  `Nat.modChooseIndices_add_modulus`, `Nat.modChooseIndices_sub_modulus`,
  `Nat.modChooseIndices_one`, `Nat.modChooseIndices_nonempty_of_le`,
  `Nat.card_modChooseIndices_le_one_of_lt`.
- **Modular binomial sums**: `Nat.modChooseSum`, `Nat.modChooseSum_def`,
  `Nat.modChooseSum_eq_sum_ite`, `Nat.modChooseSum_congr`, `Nat.modChooseSum_add_modulus`,
  `Nat.modChooseSum_sub_modulus`, `Nat.modChooseSum_emod`, `Nat.modChooseSum_symm`,
  `Nat.modChooseSum_zero_n`, `Nat.modChooseSum_one_modulus`, `Nat.modChooseSum_succ`,
  `Nat.sum_range_modChooseSum`, `Nat.modChooseSum_le_two_pow`, `Nat.modChooseSum_pos_iff`,
  `Nat.modChooseSum_eq_zero_iff`, `Nat.modChooseSum_pos_of_le`, `Nat.modChooseSum_two`.
- **Scaled midpoint distance**: `Nat.modChooseDist`, `Nat.modChooseDist_def`,
  `Nat.modChooseDist_eq_top_iff`, `Nat.modChooseDist_lt_top_iff`, `Nat.modChooseDist_congr`,
  `Nat.modChooseDist_add_modulus`, `Nat.modChooseDist_sub_modulus`, `Nat.modChooseDist_symm`,
  `Nat.modChooseDist_eq_natAbs`, `Nat.modChooseDist_eq_natAbs_of_abs_le`,
  `Nat.modChooseDist_half`.
- **Unimodality and modular comparison (`3 ≤ q`)**: `Nat.choose_lt_choose_iff_natAbs_lt`,
  `Nat.modChooseSum_lt_modChooseSum_iff`, `Nat.modChooseSum_le_modChooseSum_iff`,
  `Nat.modChooseSum_eq_modChooseSum_iff`.
- **Step inequalities and modal bounds**: `Nat.modChooseSum_sub_one_lt`,
  `Nat.modChooseSum_sub_one_lt_iff`, `Nat.modChooseSum_sub_one_lt_of_le`,
  `Nat.modChooseSum_sub_one_le`, `Nat.modChooseSum_le_half`,
  `Nat.modChooseSum_half_eq_succ_half`.

## References

* Yaël Dillies, Matthew Johnson, Aleksandra Kowalska, *A Generalisation of Sperner's Theorem
  Using Weighted Chains*, arXiv:2509.26493 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

private lemma emod_modEq (m : ℤ) (q : ℕ) : m % (q : ℤ) ≡ m [ZMOD (q : ℤ)] :=
  Int.emod_emod m (q : ℤ)

private lemma modEq_add_modulus (q : ℕ) (m : ℤ) : m + (q : ℤ) ≡ m [ZMOD (q : ℤ)] :=
  Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

private lemma modEq_sub_modulus (q : ℕ) (m : ℤ) : m - (q : ℤ) ≡ m [ZMOD (q : ℤ)] :=
  Int.modEq_iff_dvd.mpr ⟨1, by ring⟩

private lemma sub_modEq_sub_iff (q : ℕ) (a b c : ℤ) :
    a - b ≡ a - c [ZMOD (q : ℤ)] ↔ b ≡ c [ZMOD (q : ℤ)] := by
  simp only [Int.modEq_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by rw [mul_neg, ← hk]; ring⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by rw [mul_neg, ← hk]; ring⟩⟩

private lemma dvd_step_bounds {q : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (q : ℤ)]) :
    x = y ∨ y + (q : ℤ) ≤ x ∨ x ≤ y - (q : ℤ) := by
  rw [Int.modEq_iff_dvd] at h
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hle : (q : ℤ) ≤ y - x := Int.le_of_dvd (by omega) h
    exact Or.inr (Or.inr (by omega))
  · exact Or.inl rfl
  · rcases h with ⟨k, hk⟩
    have hdvd : (q : ℤ) ∣ x - y := ⟨-k, by rw [mul_neg, ← hk]; ring⟩
    have hle : (q : ℤ) ≤ x - y := Int.le_of_dvd (by omega) hdvd
    exact Or.inr (Or.inl (by omega))

private lemma withTop_le_iff {a b : ℕ} : (a : WithTop ℕ) ≤ (b : WithTop ℕ) ↔ a ≤ b :=
  WithTop.coe_le_coe

private lemma withTop_lt_iff {a b : ℕ} : (a : WithTop ℕ) < (b : WithTop ℕ) ↔ a < b :=
  WithTop.coe_lt_coe

private lemma withTop_eq_iff {a b : ℕ} : (a : WithTop ℕ) = (b : WithTop ℕ) ↔ a = b :=
  WithTop.coe_eq_coe

/-! ### Section 1: Modular Binomial Index Sets -/

/-- The finite set of indices `i ∈ {0, …, n}` satisfying `(i : ℤ) ≡ m [ZMOD (q : ℤ)]`. -/
def modChooseIndices (q n : ℕ) (m : ℤ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun i : ℕ ↦ ((i : ℤ) ≡ m [ZMOD (q : ℤ)])

/-- Unfolding identity for `Nat.modChooseIndices`. -/
theorem modChooseIndices_def (q n : ℕ) (m : ℤ) :
    modChooseIndices q n m =
      (Finset.range (n + 1)).filter fun i : ℕ ↦ ((i : ℤ) ≡ m [ZMOD (q : ℤ)]) := by rfl

/-- Membership characterization for `Nat.modChooseIndices`. -/
@[simp]
theorem mem_modChooseIndices {q n i : ℕ} {m : ℤ} :
    i ∈ modChooseIndices q n m ↔ i ≤ n ∧ ((i : ℤ) ≡ m [ZMOD (q : ℤ)]) := by
  rw [modChooseIndices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- Residue-class congruence invariance of `Nat.modChooseIndices`. -/
theorem modChooseIndices_congr {q n : ℕ} {m₁ m₂ : ℤ} (h : m₁ ≡ m₂ [ZMOD (q : ℤ)]) :
    modChooseIndices q n m₁ = modChooseIndices q n m₂ := by
  ext i; simp only [mem_modChooseIndices]
  exact ⟨fun ⟨hi, hm⟩ ↦ ⟨hi, hm.trans h⟩, fun ⟨hi, hm⟩ ↦ ⟨hi, hm.trans h.symm⟩⟩

/-- Periodicity of `Nat.modChooseIndices` under adding `q`. -/
@[simp]
theorem modChooseIndices_add_modulus (q n : ℕ) (m : ℤ) :
    modChooseIndices q n (m + (q : ℤ)) = modChooseIndices q n m :=
  modChooseIndices_congr (modEq_add_modulus q m)

/-- Periodicity of `Nat.modChooseIndices` under subtracting `q`. -/
@[simp]
theorem modChooseIndices_sub_modulus (q n : ℕ) (m : ℤ) :
    modChooseIndices q n (m - (q : ℤ)) = modChooseIndices q n m :=
  modChooseIndices_congr (modEq_sub_modulus q m)

/-- At modulus `q = 1`, `Nat.modChooseIndices` is the full range `{0, …, n}`. -/
@[simp]
theorem modChooseIndices_one (n : ℕ) (m : ℤ) :
    modChooseIndices 1 n m = Finset.range (n + 1) := by
  ext i; simp [Int.modEq_one]

/-- When `1 ≤ q` and `q - 1 ≤ n`, every residue class modulo `q` meets `{0, …, n}`. -/
theorem modChooseIndices_nonempty_of_le {q n : ℕ} (hq : 1 ≤ q) (hqn : q - 1 ≤ n) (m : ℤ) :
    (modChooseIndices q n m).Nonempty := by
  have h0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by omega)
  have hlt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m (by omega)
  refine ⟨(m % (q : ℤ)).toNat, mem_modChooseIndices.mpr ⟨by omega, ?_⟩⟩
  rw [Int.toNat_of_nonneg h0]; exact emod_modEq m q

/-- When `n < q`, each residue class modulo `q` has at most one element in `{0, …, n}`. -/
theorem card_modChooseIndices_le_one_of_lt {q n : ℕ} (hnq : n < q) (m : ℤ) :
    (modChooseIndices q n m).card ≤ 1 := by
  rw [Finset.card_le_one]; intro i hi j hj
  rw [mem_modChooseIndices] at hi hj
  rcases dvd_step_bounds (hi.2.trans hj.2.symm) with h | h | h <;> omega

/-! ### Section 2: Modular Binomial Sums -/

/-- The modular binomial sum `∑ i ∈ modChooseIndices q n m, n.choose i`. -/
def modChooseSum (q n : ℕ) (m : ℤ) : ℕ :=
  ∑ i ∈ modChooseIndices q n m, n.choose i

/-- Unfolding identity for `Nat.modChooseSum`. -/
theorem modChooseSum_def (q n : ℕ) (m : ℤ) :
    modChooseSum q n m = ∑ i ∈ modChooseIndices q n m, n.choose i := by rfl

/-- Indicator-sum representation of `Nat.modChooseSum` over `Finset.range (n + 1)`. -/
theorem modChooseSum_eq_sum_ite (q n : ℕ) (m : ℤ) :
    modChooseSum q n m =
      ∑ i ∈ Finset.range (n + 1), if (i : ℤ) ≡ m [ZMOD (q : ℤ)] then n.choose i else 0 := by
  rw [modChooseSum, modChooseIndices, Finset.sum_filter]

/-- Residue-class congruence invariance of `Nat.modChooseSum`. -/
theorem modChooseSum_congr {q n : ℕ} {m₁ m₂ : ℤ} (h : m₁ ≡ m₂ [ZMOD (q : ℤ)]) :
    modChooseSum q n m₁ = modChooseSum q n m₂ := by
  rw [modChooseSum, modChooseSum, modChooseIndices_congr h]

/-- Periodicity of `Nat.modChooseSum` under adding `q`. -/
@[simp]
theorem modChooseSum_add_modulus (q n : ℕ) (m : ℤ) :
    modChooseSum q n (m + (q : ℤ)) = modChooseSum q n m :=
  modChooseSum_congr (modEq_add_modulus q m)

/-- Periodicity of `Nat.modChooseSum` under subtracting `q`. -/
@[simp]
theorem modChooseSum_sub_modulus (q n : ℕ) (m : ℤ) :
    modChooseSum q n (m - (q : ℤ)) = modChooseSum q n m :=
  modChooseSum_congr (modEq_sub_modulus q m)

/-- Reduction of the target residue modulo `q` in `Nat.modChooseSum`. -/
@[simp]
theorem modChooseSum_emod (q n : ℕ) (m : ℤ) :
    modChooseSum q n (m % (q : ℤ)) = modChooseSum q n m :=
  modChooseSum_congr (emod_modEq m q)

private lemma reflect_mem_modChooseIndices {q n i : ℕ} {m : ℤ}
    (hi : i ∈ modChooseIndices q n m) : n - i ∈ modChooseIndices q n ((n : ℤ) - m) := by
  rw [mem_modChooseIndices] at hi ⊢
  exact ⟨Nat.sub_le n i,
    Int.ofNat_sub hi.1 ▸ (sub_modEq_sub_iff q (n : ℤ) (i : ℤ) m).mpr hi.2⟩

/-- Reflection symmetry `modChooseSum q n (n - m) = modChooseSum q n m` via `i ↦ n - i`. -/
theorem modChooseSum_symm (q n : ℕ) (m : ℤ) :
    modChooseSum q n ((n : ℤ) - m) = modChooseSum q n m := by
  rw [modChooseSum, modChooseSum]
  refine Finset.sum_nbij (fun i ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    have h := reflect_mem_modChooseIndices (Finset.mem_coe.mp hi)
    have hsub : (n : ℤ) - ((n : ℤ) - m) = m := by ring
    rwa [hsub] at h
  · intro i hi j hj hij
    dsimp only at hij
    rw [Finset.mem_coe, mem_modChooseIndices] at hi hj; omega
  · intro j hj
    rw [Set.mem_image]
    have hj' := Finset.mem_coe.mp hj
    have hle : j ≤ n := (mem_modChooseIndices.mp hj').1
    exact ⟨n - j, Finset.mem_coe.mpr (reflect_mem_modChooseIndices hj'), by omega⟩
  · exact fun i hi ↦ (Nat.choose_symm (mem_modChooseIndices.mp hi).1).symm

/-- Evaluation of `Nat.modChooseSum` at row `n = 0`. -/
@[simp]
theorem modChooseSum_zero_n (q : ℕ) (m : ℤ) :
    modChooseSum q 0 m = if (0 : ℤ) ≡ m [ZMOD (q : ℤ)] then 1 else 0 := by
  rw [modChooseSum_eq_sum_ite, Finset.sum_range_one, Nat.choose_self, Nat.cast_zero]

/-- At modulus `q = 1`, `Nat.modChooseSum` sums all binomial coefficients to `2 ^ n`. -/
@[simp]
theorem modChooseSum_one_modulus (n : ℕ) (m : ℤ) :
    modChooseSum 1 n m = 2 ^ n := by
  rw [modChooseSum, modChooseIndices_one, Nat.sum_range_choose]

private lemma add_one_modEq_iff (q : ℕ) (a b : ℤ) :
    a + 1 ≡ b [ZMOD (q : ℤ)] ↔ a ≡ b - 1 [ZMOD (q : ℤ)] := by
  simp only [Int.modEq_iff_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ring⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; ring⟩⟩

/-- Pascal's recurrence for modular binomial sums. -/
theorem modChooseSum_succ (q n : ℕ) (m : ℤ) :
    modChooseSum q (n + 1) m = modChooseSum q n m + modChooseSum q n (m - 1) := by
  rw [modChooseSum_eq_sum_ite, Finset.sum_range_succ', Nat.choose_zero_right]
  have hstep :
      (∑ k ∈ Finset.range (n + 1),
          if ((k + 1 : ℕ) : ℤ) ≡ m [ZMOD (q : ℤ)] then (n + 1).choose (k + 1) else 0) =
        (∑ k ∈ Finset.range (n + 1),
          if (k : ℤ) ≡ m - 1 [ZMOD (q : ℤ)] then n.choose k else 0) +
        (∑ k ∈ Finset.range (n + 1),
          if ((k + 1 : ℕ) : ℤ) ≡ m [ZMOD (q : ℤ)] then n.choose (k + 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmod : (((k + 1 : ℕ) : ℤ) ≡ m [ZMOD (q : ℤ)]) ↔ ((k : ℤ) ≡ m - 1 [ZMOD (q : ℤ)]) := by
      push_cast; exact add_one_modEq_iff q (k : ℤ) m
    rw [Nat.choose_succ_succ']
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hmod.mp h1) h2
    · exact absurd (hmod.mpr h2) h1
    · rfl
  rw [hstep, ← modChooseSum_eq_sum_ite q n (m - 1)]
  have hshift :
      (∑ k ∈ Finset.range (n + 1),
          if ((k + 1 : ℕ) : ℤ) ≡ m [ZMOD (q : ℤ)] then n.choose (k + 1) else 0) +
        (if ((0 : ℕ) : ℤ) ≡ m [ZMOD (q : ℤ)] then 1 else 0) =
      modChooseSum q n m := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, ite_self, Nat.add_zero,
      modChooseSum_eq_sum_ite, Finset.sum_range_succ', Nat.choose_zero_right]
  omega

/-- Partitioning `{0, …, n}` by residue classes modulo `q ≥ 1` sums to `2 ^ n`. -/
theorem sum_range_modChooseSum {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ r ∈ Finset.range q, modChooseSum q n r = 2 ^ n := by
  simp_rw [modChooseSum_eq_sum_ite]; rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (n + 1),
      (∑ r ∈ Finset.range q, if (i : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] then n.choose i else 0) =
        n.choose i := by
    intro i _
    have hmem : i % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt i hq)
    rw [← Finset.add_sum_erase _ _ hmem]
    have hhit : ((i : ℤ) ≡ ((i % q : ℕ) : ℤ) [ZMOD (q : ℤ)]) :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq i q).symm
    have hrest : ∑ r ∈ (Finset.range q).erase (i % q),
        (if (i : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] then n.choose i else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_erase, Finset.mem_range] at hr
      split_ifs with hmod
      · rw [Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hr.2] at hmod
        exact absurd hmod.symm hr.1
      · rfl
    rw [hrest, Nat.add_zero, ite_eq_left_iff.mpr fun h ↦ absurd hhit h]
  rw [Finset.sum_congr rfl hinner, Nat.sum_range_choose]

/-- Every modular binomial sum for `1 ≤ q` is bounded above by `2 ^ n`. -/
theorem modChooseSum_le_two_pow {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (m : ℤ) :
    modChooseSum q n m ≤ 2 ^ n := by
  have h0 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by omega)
  have hlt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m (by omega)
  set r : ℕ := (m % (q : ℤ)).toNat
  have hr_eq : (r : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg h0
  have hr_mem : r ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  calc
    modChooseSum q n m = modChooseSum q n r := by rw [hr_eq, modChooseSum_emod]
    _ ≤ ∑ j ∈ Finset.range q, modChooseSum q n j :=
      Finset.single_le_sum (f := fun j : ℕ ↦ modChooseSum q n j)
        (fun _ _ ↦ Nat.zero_le _) hr_mem
    _ = 2 ^ n := sum_range_modChooseSum hq n

/-- `Nat.modChooseSum` is positive if and only if `Nat.modChooseIndices` is nonempty. -/
theorem modChooseSum_pos_iff {q n : ℕ} {m : ℤ} :
    0 < modChooseSum q n m ↔ (modChooseIndices q n m).Nonempty := by
  rw [modChooseSum]
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos; omega
  · exact lt_of_lt_of_le (Nat.choose_pos (mem_modChooseIndices.mp hi).1)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- `Nat.modChooseSum q n m` vanishes if and only if `Nat.modChooseIndices q n m` is empty. -/
theorem modChooseSum_eq_zero_iff {q n : ℕ} {m : ℤ} :
    modChooseSum q n m = 0 ↔ modChooseIndices q n m = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, modChooseSum_pos_iff,
    ← Finset.ne_empty_iff_nonempty]

/-- When `1 ≤ q` and `q - 1 ≤ n`, every modular binomial sum is strictly positive. -/
theorem modChooseSum_pos_of_le {q n : ℕ} (hq : 1 ≤ q) (hqn : q - 1 ≤ n) (m : ℤ) :
    0 < modChooseSum q n m :=
  modChooseSum_pos_iff.mpr (modChooseIndices_nonempty_of_le hq hqn m)

/-- For modulus `q = 2` and `1 ≤ n`, both residue classes have sum `2 ^ (n - 1)`, showing
that strict unimodal comparison fails at `q = 2`. -/
theorem modChooseSum_two {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    modChooseSum 2 n m = 2 ^ (n - 1) := by
  induction n generalizing m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [modChooseSum_succ, modChooseSum_zero_n, modChooseSum_zero_n]
      simp only [Int.modEq_iff_dvd, sub_zero]
      by_cases h : (2 : ℤ) ∣ m
      · have hnot : ¬ (2 : ℤ) ∣ m - 1 := by
          rcases h with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
        split_ifs <;> omega
      · have hyes : (2 : ℤ) ∣ m - 1 := ⟨(m - 1) / 2, by omega⟩
        split_ifs <;> omega
    · rw [modChooseSum_succ, ih (by omega) m, ih (by omega) (m - 1)]
      change 2 ^ k + 2 ^ k = 2 ^ (k + 1)
      rw [Nat.pow_succ]; omega

/-! ### Section 3: Scaled Midpoint Distance of Modular Index Classes -/

/-- The minimum of `|2 * i - n|` over `i ∈ modChooseIndices q n m`, valued in `WithTop ℕ`
(`⊤` when the index set is empty). -/
def modChooseDist (q n : ℕ) (m : ℤ) : WithTop ℕ :=
  (modChooseIndices q n m).inf fun i ↦ (((2 * (i : ℤ) - (n : ℤ)).natAbs : ℕ) : WithTop ℕ)

/-- Unfolding identity for `Nat.modChooseDist`. -/
theorem modChooseDist_def (q n : ℕ) (m : ℤ) :
    modChooseDist q n m =
      (modChooseIndices q n m).inf fun i ↦
        (((2 * (i : ℤ) - (n : ℤ)).natAbs : ℕ) : WithTop ℕ) := by rfl

/-- `Nat.modChooseDist` equals `⊤` if and only if `Nat.modChooseIndices` is empty. -/
theorem modChooseDist_eq_top_iff {q n : ℕ} {m : ℤ} :
    modChooseDist q n m = ⊤ ↔ modChooseIndices q n m = ∅ := by
  rw [modChooseDist, Finset.inf_eq_top_iff, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h i hi ↦ WithTop.natCast_ne_top _ (h i hi), fun h i hi ↦ False.elim (h i hi)⟩

/-- `Nat.modChooseDist q n m` is finite (`< ⊤`) if and only if `Nat.modChooseIndices q n m` is
nonempty. -/
theorem modChooseDist_lt_top_iff {q n : ℕ} {m : ℤ} :
    modChooseDist q n m < ⊤ ↔ (modChooseIndices q n m).Nonempty := by
  rw [lt_top_iff_ne_top, Ne, modChooseDist_eq_top_iff, ← Finset.ne_empty_iff_nonempty]

/-- Residue-class congruence invariance of `Nat.modChooseDist`. -/
theorem modChooseDist_congr {q n : ℕ} {m₁ m₂ : ℤ} (h : m₁ ≡ m₂ [ZMOD (q : ℤ)]) :
    modChooseDist q n m₁ = modChooseDist q n m₂ := by
  rw [modChooseDist, modChooseDist, modChooseIndices_congr h]

/-- Periodicity of `Nat.modChooseDist` under adding `q`. -/
@[simp]
theorem modChooseDist_add_modulus (q n : ℕ) (m : ℤ) :
    modChooseDist q n (m + (q : ℤ)) = modChooseDist q n m :=
  modChooseDist_congr (modEq_add_modulus q m)

/-- Periodicity of `Nat.modChooseDist` under subtracting `q`. -/
@[simp]
theorem modChooseDist_sub_modulus (q n : ℕ) (m : ℤ) :
    modChooseDist q n (m - (q : ℤ)) = modChooseDist q n m :=
  modChooseDist_congr (modEq_sub_modulus q m)

private lemma modChooseDist_symm_le (q n : ℕ) (m : ℤ) :
    modChooseDist q n ((n : ℤ) - m) ≤ modChooseDist q n m := by
  rw [modChooseDist, modChooseDist]
  refine Finset.le_inf fun i hi ↦ (Finset.inf_le (reflect_mem_modChooseIndices hi)).trans_eq ?_
  rw [withTop_eq_iff, Int.ofNat_sub (mem_modChooseIndices.mp hi).1]; omega

/-- Reflection symmetry `modChooseDist q n (n - m) = modChooseDist q n m`. -/
theorem modChooseDist_symm (q n : ℕ) (m : ℤ) :
    modChooseDist q n ((n : ℤ) - m) = modChooseDist q n m := by
  refine le_antisymm (modChooseDist_symm_le q n m) ?_
  have h := modChooseDist_symm_le q n ((n : ℤ) - m)
  have hsub : (n : ℤ) - ((n : ℤ) - m) = m := by ring
  rwa [hsub] at h

/-- When `0 ≤ m ≤ n` is at least as close to `n / 2` as its two adjacent congruence translates
`m + q` and `m - q`, it achieves `Nat.modChooseDist q n m`. -/
theorem modChooseDist_eq_natAbs {q n : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ (n : ℤ))
    (hadd : (2 * m - (n : ℤ)).natAbs ≤ (2 * (m + (q : ℤ)) - (n : ℤ)).natAbs)
    (hsub : (2 * m - (n : ℤ)).natAbs ≤ (2 * (m - (q : ℤ)) - (n : ℤ)).natAbs) :
    modChooseDist q n m = (((2 * m - (n : ℤ)).natAbs : ℕ) : WithTop ℕ) := by
  rw [modChooseDist]
  refine le_antisymm ?_ (Finset.le_inf fun i hi ↦ ?_)
  · have hmem : m.toNat ∈ modChooseIndices q n m := by
      rw [mem_modChooseIndices, Int.toNat_of_nonneg hm0]; exact ⟨by omega, Int.ModEq.rfl⟩
    have heq : (2 * (m.toNat : ℤ) - (n : ℤ)).natAbs = (2 * m - (n : ℤ)).natAbs := by
      rw [Int.toNat_of_nonneg hm0]
    exact (Finset.inf_le hmem).trans_eq (withTop_eq_iff.mpr heq)
  · rw [mem_modChooseIndices] at hi
    have hle : (2 * m - (n : ℤ)).natAbs ≤ (2 * (i : ℤ) - (n : ℤ)).natAbs := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [Int.modEq_zero_iff.mp hi.2]
      · rcases dvd_step_bounds hi.2 with hi_eq | hhi | hlo <;> omega
    exact withTop_le_iff.mpr hle

/-- Any `0 ≤ m ≤ n` with `|2 * m - n| ≤ q` achieves `Nat.modChooseDist q n m`. -/
theorem modChooseDist_eq_natAbs_of_abs_le {q n : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ (n : ℤ))
    (hlo : -(q : ℤ) ≤ 2 * m - (n : ℤ)) (hhi : 2 * m - (n : ℤ) ≤ (q : ℤ)) :
    modChooseDist q n m = (((2 * m - (n : ℤ)).natAbs : ℕ) : WithTop ℕ) :=
  modChooseDist_eq_natAbs hm0 hmn (by omega) (by omega)

/-- The midpoint index `n / 2` achieves the minimum possible scaled distance `n % 2`. -/
theorem modChooseDist_half (q n : ℕ) :
    modChooseDist q n (n / 2 : ℕ) = ((n % 2 : ℕ) : WithTop ℕ) := by
  rw [modChooseDist]
  refine le_antisymm ?_ (Finset.le_inf fun i _ ↦ ?_)
  · have hmem : n / 2 ∈ modChooseIndices q n (n / 2 : ℕ) :=
      mem_modChooseIndices.mpr ⟨Nat.div_le_self n 2, Int.ModEq.rfl⟩
    have heq : (2 * ((n / 2 : ℕ) : ℤ) - (n : ℤ)).natAbs = n % 2 := by omega
    exact (Finset.inf_le hmem).trans_eq (withTop_eq_iff.mpr heq)
  · have hle : n % 2 ≤ (2 * (i : ℤ) - (n : ℤ)).natAbs := by omega
    exact withTop_le_iff.mpr hle

/-! ### Section 4: Strict Unimodality and Main Modular Comparison Theorem (`3 ≤ q`) -/

private lemma choose_lt_succ_of_two_mul_succ_le {n k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    n.choose k < n.choose (k + 1) := by
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hmul : n.choose k * (k + 1) < n.choose (k + 1) * (k + 1) := by
    rw [Nat.choose_succ_right_eq]; exact (Nat.mul_lt_mul_left hpos).mpr (by omega)
  exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

private lemma choose_lt_of_lt_of_two_mul_le {n j i : ℕ} (hji : j < i) (hi : 2 * i ≤ n) :
    n.choose j < n.choose i := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hji) with rfl | hjk
    · exact choose_lt_succ_of_two_mul_succ_le hi
    · exact (ih hjk (by omega)).trans (choose_lt_succ_of_two_mul_succ_le hi)

private lemma choose_lt_of_natAbs_lt {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hd : (2 * (i : ℤ) - (n : ℤ)).natAbs < (2 * (j : ℤ) - (n : ℤ)).natAbs) :
    n.choose j < n.choose i := by
  set i' : ℕ := if 2 * i ≤ n then i else n - i
  set j' : ℕ := if 2 * j ≤ n then j else n - j
  have hi'_eq : n.choose i' = n.choose i := by
    dsimp [i']; split_ifs
    · rfl
    · exact Nat.choose_symm hi
  have hj'_eq : n.choose j' = n.choose j := by
    dsimp [j']; split_ifs
    · rfl
    · exact Nat.choose_symm hj
  rw [← hj'_eq, ← hi'_eq]
  exact choose_lt_of_lt_of_two_mul_le (by dsimp [i', j']; split_ifs <;> omega)
    (by dsimp [i']; split_ifs <;> omega)

private lemma choose_eq_of_natAbs_eq {n i j : ℕ} (hi : i ≤ n) (_hj : j ≤ n)
    (hd : (2 * (i : ℤ) - (n : ℤ)).natAbs = (2 * (j : ℤ) - (n : ℤ)).natAbs) :
    n.choose i = n.choose j := by
  rcases (by omega : i = j ∨ j = n - i) with rfl | rfl
  · rfl
  · exact (Nat.choose_symm hi).symm

/-- Strict unimodality and reflection symmetry of binomial coefficients: for `i, j ≤ n`,
`n.choose j < n.choose i` holds if and only if `i` lies strictly closer to `n / 2` than `j`. -/
theorem choose_lt_choose_iff_natAbs_lt {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    n.choose j < n.choose i ↔
      (2 * (i : ℤ) - (n : ℤ)).natAbs < (2 * (j : ℤ) - (n : ℤ)).natAbs := by
  rcases lt_trichotomy
      ((2 * (i : ℤ) - (n : ℤ)).natAbs) ((2 * (j : ℤ) - (n : ℤ)).natAbs) with hlt | heq | hgt
  · exact ⟨fun _ ↦ hlt, fun _ ↦ choose_lt_of_natAbs_lt hi hj hlt⟩
  · have hce := choose_eq_of_natAbs_eq hi hj heq; omega
  · have hclt := choose_lt_of_natAbs_lt hj hi hgt; omega

private lemma modChooseIndices_eq_empty_or_singleton_of_lt {q n : ℕ} (hnq : n < q) (m : ℤ) :
    modChooseIndices q n m = ∅ ∨ ∃ i ≤ n, modChooseIndices q n m = {i} := by
  rcases (modChooseIndices q n m).eq_empty_or_nonempty with hemp | ⟨i, hi⟩
  · exact Or.inl hemp
  · have hcard := card_modChooseIndices_le_one_of_lt hnq m
    refine Or.inr ⟨i, (mem_modChooseIndices.mp hi).1, ?_⟩
    ext j; rw [Finset.mem_singleton]
    exact ⟨fun hj ↦ Finset.card_le_one.mp hcard j hj i hi, fun hji ↦ hji ▸ hi⟩

private lemma modChooseSum_order_of_lt {q n : ℕ} (hnq : n < q) (m m' : ℤ) :
    (modChooseDist q n m < modChooseDist q n m' → modChooseSum q n m' < modChooseSum q n m) ∧
      (modChooseDist q n m = modChooseDist q n m' →
        modChooseSum q n m = modChooseSum q n m') := by
  rcases modChooseIndices_eq_empty_or_singleton_of_lt hnq m with hm0 | ⟨i, hi, hmi⟩ <;>
    rcases modChooseIndices_eq_empty_or_singleton_of_lt hnq m' with hm'0 | ⟨j, hj, hm'j⟩
  · simp [modChooseDist, modChooseSum, hm0, hm'0]
  · simp [modChooseDist, modChooseSum, hm0, hm'j]
  · rw [modChooseDist, modChooseDist, modChooseSum, modChooseSum, hmi, hm'0,
      Finset.inf_singleton, Finset.inf_empty, Finset.sum_singleton, Finset.sum_empty]
    exact ⟨fun _ ↦ Nat.choose_pos hi, fun h ↦ absurd h (WithTop.natCast_ne_top _)⟩
  · rw [modChooseDist, modChooseDist, modChooseSum, modChooseSum, hmi, hm'j,
      Finset.inf_singleton, Finset.inf_singleton, Finset.sum_singleton, Finset.sum_singleton,
      withTop_lt_iff, withTop_eq_iff]
    exact ⟨choose_lt_of_natAbs_lt hi hj, choose_eq_of_natAbs_eq hi hj⟩

private lemma exists_norm_rep_of_le {q n : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (r : ℤ) :
    ∃ k : ℕ, 2 * k ≤ n ∧ n ≤ 2 * k + q ∧
      modChooseSum q n r = modChooseSum q n k ∧
      modChooseDist q n r = (((n - 2 * k : ℕ) : ℕ) : WithTop ℕ) := by
  set a : ℕ := (n + 1 - q) / 2
  have ha_div : 2 * a + (n + 1 - q) % 2 = n + 1 - q := Nat.div_add_mod (n + 1 - q) 2
  have ha_mod : (n + 1 - q) % 2 < 2 := Nat.mod_lt _ (by omega)
  set t : ℕ := ((r - (a : ℤ)) % (q : ℤ)).toNat
  have ht0 : 0 ≤ (r - (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (by omega)
  have ht_lt : (r - (a : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have ht_eq : (t : ℤ) = (r - (a : ℤ)) % (q : ℤ) := Int.toNat_of_nonneg ht0
  set m₁ : ℕ := a + t
  have hm₁_mod : (m₁ : ℤ) ≡ r [ZMOD (q : ℤ)] := by
    have h1 : (m₁ : ℤ) = (a : ℤ) + ((r - (a : ℤ)) % (q : ℤ)) := by push_cast [m₁]; rw [ht_eq]
    rw [h1]; simpa using (emod_modEq (r - (a : ℤ)) q).add_left (a : ℤ)
  have hm₁_lo : n ≤ 2 * m₁ + q := by omega
  have hm₁_hi : 2 * m₁ < n + q := by omega
  have hm₁_le : m₁ ≤ n := by omega
  by_cases hhalf : 2 * m₁ ≤ n
  · refine ⟨m₁, hhalf, hm₁_lo, (modChooseSum_congr hm₁_mod).symm, ?_⟩
    rw [← modChooseDist_congr hm₁_mod,
      modChooseDist_eq_natAbs_of_abs_le (by omega) (by omega) (by omega) (by omega)]
    have heq : (2 * (m₁ : ℤ) - (n : ℤ)).natAbs = n - 2 * m₁ := by omega
    exact withTop_eq_iff.mpr heq
  · refine ⟨n - m₁, by omega, by omega, ?_, ?_⟩
    · rw [← modChooseSum_congr hm₁_mod, ← modChooseSum_symm q n m₁, Int.ofNat_sub hm₁_le]
    · rw [← modChooseDist_congr hm₁_mod, ← modChooseDist_symm q n m₁, ← Int.ofNat_sub hm₁_le,
        modChooseDist_eq_natAbs_of_abs_le (by omega) (by omega) (by omega) (by omega)]
      have heq : (2 * ((n - m₁ : ℕ) : ℤ) - (n : ℤ)).natAbs = n - 2 * (n - m₁) := by omega
      exact withTop_eq_iff.mpr heq

private lemma modChooseDist_pred_step_lt {q n j : ℕ} (hq : 3 ≤ q) (hlo : n + 1 ≤ 2 * j + q)
    (hhi : 2 * (j + 1) ≤ n + 1) :
    modChooseDist q n ((j + 1 : ℕ) : ℤ) < modChooseDist q n ((j : ℤ) - 1) := by
  have hdist_j1 : modChooseDist q n ((j + 1 : ℕ) : ℤ) =
      (((2 * ((j + 1 : ℕ) : ℤ) - (n : ℤ)).natAbs : ℕ) : WithTop ℕ) :=
    modChooseDist_eq_natAbs_of_abs_le (by omega) (by omega) (by omega) (by omega)
  rw [hdist_j1, modChooseDist, Finset.lt_inf_iff (WithTop.natCast_lt_top _)]
  intro i hi; rw [mem_modChooseIndices] at hi
  refine withTop_lt_iff.mpr ?_
  rcases dvd_step_bounds hi.2 with hi_eq | hhi_step | hlo_step <;> omega

private lemma modChooseSum_step_nat_of_ih {q n : ℕ} (hq : 3 ≤ q)
    (ih : ∀ r r' : ℤ,
      modChooseDist q n r < modChooseDist q n r' → modChooseSum q n r' < modChooseSum q n r)
    {j : ℕ} (hlo : n + 1 ≤ 2 * j + q) (hhi : 2 * (j + 1) ≤ n + 1) :
    modChooseSum q (n + 1) j < modChooseSum q (n + 1) ((j + 1 : ℕ) : ℤ) := by
  have hlt := ih _ _ (modChooseDist_pred_step_lt hq hlo hhi)
  rw [modChooseSum_succ q n j, modChooseSum_succ q n ((j + 1 : ℕ) : ℤ)]
  have hsub : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
  rw [hsub]; omega

private lemma modChooseSum_lt_of_lt_norm_of_ih {q n : ℕ} (hq : 3 ≤ q)
    (ih : ∀ r r' : ℤ,
      modChooseDist q n r < modChooseDist q n r' → modChooseSum q n r' < modChooseSum q n r)
    {k' k : ℕ} (hkk : k' < k) (hlo : n + 1 ≤ 2 * k' + q) (hhi : 2 * k ≤ n + 1) :
    modChooseSum q (n + 1) k' < modChooseSum q (n + 1) k := by
  induction k with
  | zero => omega
  | succ j ihk =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkk) with rfl | hlt
    · exact modChooseSum_step_nat_of_ih hq ih hlo hhi
    · exact (ihk hlt (by omega)).trans (modChooseSum_step_nat_of_ih hq ih (by omega) hhi)

private lemma modChooseSum_order {q : ℕ} (hq : 3 ≤ q) (n : ℕ) :
    ∀ m m' : ℤ,
      (modChooseDist q n m < modChooseDist q n m' → modChooseSum q n m' < modChooseSum q n m) ∧
        (modChooseDist q n m = modChooseDist q n m' →
          modChooseSum q n m = modChooseSum q n m') := by
  induction n with
  | zero => exact modChooseSum_order_of_lt (by omega)
  | succ n ih =>
    rcases lt_or_ge (n + 1) q with hlt | hge
    · exact modChooseSum_order_of_lt hlt
    · intro m m'
      obtain ⟨k, hk_hi, hk_lo, hk_sum, hk_dist⟩ := exists_norm_rep_of_le (by omega) hge m
      obtain ⟨k', hk'_hi, hk'_lo, hk'_sum, hk'_dist⟩ := exists_norm_rep_of_le (by omega) hge m'
      rw [hk_dist, hk'_dist, hk_sum, hk'_sum, withTop_lt_iff, withTop_eq_iff]
      refine ⟨fun hdist ↦ ?_, fun hdist ↦ ?_⟩
      · exact modChooseSum_lt_of_lt_norm_of_ih hq (fun r r' ↦ (ih r r').1)
          (by omega) hk'_lo hk_hi
      · rw [(by omega : k = k')]

/-- **Main Modular Binomial Comparison Theorem (`3 ≤ q`)**: for every `q ≥ 3`, row `n`, and
residue classes `m, m' : ℤ`, `modChooseSum q n m' < modChooseSum q n m` holds if and only if
`modChooseDist q n m < modChooseDist q n m'`. -/
theorem modChooseSum_lt_modChooseSum_iff {q : ℕ} (hq : 3 ≤ q) (n : ℕ) (m m' : ℤ) :
    modChooseSum q n m' < modChooseSum q n m ↔ modChooseDist q n m < modChooseDist q n m' := by
  rcases lt_trichotomy (modChooseDist q n m) (modChooseDist q n m') with hlt | heq | hgt
  · exact ⟨fun _ ↦ hlt, fun _ ↦ (modChooseSum_order hq n m m').1 hlt⟩
  · rw [(modChooseSum_order hq n m m').2 heq, heq]; simp
  · have hslt := (modChooseSum_order hq n m' m).1 hgt
    exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (not_lt_of_gt hgt)⟩

/-- Weak-inequality form of the modular binomial comparison theorem for `3 ≤ q`. -/
theorem modChooseSum_le_modChooseSum_iff {q : ℕ} (hq : 3 ≤ q) (n : ℕ) (m m' : ℤ) :
    modChooseSum q n m' ≤ modChooseSum q n m ↔ modChooseDist q n m ≤ modChooseDist q n m' := by
  rw [← not_lt, modChooseSum_lt_modChooseSum_iff hq n m' m, not_lt]

/-- Equality form of the modular binomial comparison theorem for `3 ≤ q`. -/
theorem modChooseSum_eq_modChooseSum_iff {q : ℕ} (hq : 3 ≤ q) (n : ℕ) (m m' : ℤ) :
    modChooseSum q n m = modChooseSum q n m' ↔ modChooseDist q n m = modChooseDist q n m' := by
  rw [le_antisymm_iff, modChooseSum_le_modChooseSum_iff hq, modChooseSum_le_modChooseSum_iff hq,
    le_antisymm_iff, and_comm]

/-! ### Section 5: Step Inequalities and Modal Bounds -/

/-- Strict single-step growth of modular binomial sums for `3 ≤ q` and `0 ≤ m` in the lower
half of the central window `(n - q + 1, n]`. -/
theorem modChooseSum_sub_one_lt {q : ℕ} (hq : 3 ≤ q) {n : ℕ} {m : ℤ} (hm : 0 ≤ m)
    (hlo : (n : ℤ) - (q : ℤ) + 1 < 2 * m) (hhi : 2 * m ≤ (n : ℤ)) :
    modChooseSum q n (m - 1) < modChooseSum q n m := by
  rw [modChooseSum_lt_modChooseSum_iff hq]
  have hm_dist : modChooseDist q n m = (((2 * m - (n : ℤ)).natAbs : ℕ) : WithTop ℕ) :=
    modChooseDist_eq_natAbs_of_abs_le hm (by omega) (by omega) (by omega)
  rw [hm_dist, modChooseDist, Finset.lt_inf_iff (WithTop.natCast_lt_top _)]
  intro i hi; rw [mem_modChooseIndices] at hi
  refine withTop_lt_iff.mpr ?_
  rcases dvd_step_bounds hi.2 with hi_eq | hhi_step | hlo_step <;> omega

/-- Exact characterization of strict single-step growth in the central window `(n - q + 1, n]`
for `3 ≤ q`: `modChooseSum q n (m - 1) < modChooseSum q n m` holds if and only if `0 ≤ m`. -/
theorem modChooseSum_sub_one_lt_iff {q : ℕ} (hq : 3 ≤ q) {n : ℕ} {m : ℤ}
    (hlo : (n : ℤ) - (q : ℤ) + 1 < 2 * m) (hhi : 2 * m ≤ (n : ℤ)) :
    modChooseSum q n (m - 1) < modChooseSum q n m ↔ 0 ≤ m := by
  refine ⟨fun hlt ↦ ?_, fun hm ↦ modChooseSum_sub_one_lt hq hm hlo hhi⟩
  by_contra hm
  have hemp : modChooseIndices q n m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    rw [mem_modChooseIndices] at hi
    rcases dvd_step_bounds hi.2 with hi_eq | hhi_step | hlo_step <;> omega
  rw [modChooseSum_eq_zero_iff.mpr hemp] at hlt; omega

/-- Strict single-step growth of modular binomial sums for `3 ≤ q` when `q ≤ n + 1` (where
`0 ≤ m` follows automatically from `n - q + 1 < 2 * m`). -/
theorem modChooseSum_sub_one_lt_of_le {q : ℕ} (hq : 3 ≤ q) {n : ℕ} (hqn : q ≤ n + 1) {m : ℤ}
    (hlo : (n : ℤ) - (q : ℤ) + 1 < 2 * m) (hhi : 2 * m ≤ (n : ℤ)) :
    modChooseSum q n (m - 1) < modChooseSum q n m :=
  modChooseSum_sub_one_lt hq (by omega) hlo hhi

/-- Weak single-step monotonicity of modular binomial sums for `2 ≤ q` in the lower half of
the central window `(n - q + 1, n]`. -/
theorem modChooseSum_sub_one_le {q : ℕ} (hq : 2 ≤ q) {n : ℕ} {m : ℤ}
    (hlo : (n : ℤ) - (q : ℤ) + 1 < 2 * m) (hhi : 2 * m ≤ (n : ℤ)) :
    modChooseSum q n (m - 1) ≤ modChooseSum q n m := by
  by_cases hm : 0 ≤ m
  · rcases eq_or_lt_of_le hq with rfl | hq3
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hm0 : m = 0 := by omega
        subst hm0; rw [modChooseSum_zero_n, modChooseSum_zero_n]; decide
      · rw [modChooseSum_two hn, modChooseSum_two hn]
    · exact (modChooseSum_sub_one_lt hq3 hm hlo hhi).le
  · have hemp : modChooseIndices q n (m - 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      rw [mem_modChooseIndices] at hi
      rcases dvd_step_bounds hi.2 with hi_eq | hhi_step | hlo_step <;> omega
    rw [modChooseSum_eq_zero_iff.mpr hemp]; exact Nat.zero_le _

/-- For every `1 ≤ q`, row `n`, and residue `m : ℤ`, `modChooseSum q n m` is maximized at the
midpoint index `n / 2`. -/
theorem modChooseSum_le_half {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (m : ℤ) :
    modChooseSum q n m ≤ modChooseSum q n (n / 2 : ℕ) := by
  rcases (by omega : q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | hq3
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.zero_div, Nat.cast_zero, modChooseSum_zero_n, Int.ModEq.rfl, ite_true]
      split_ifs <;> omega
    · rw [modChooseSum_two hn, modChooseSum_two hn]
  · rw [modChooseSum_le_modChooseSum_iff hq3, modChooseDist_half, modChooseDist]
    refine Finset.le_inf fun i _ ↦ ?_
    have hle : n % 2 ≤ (2 * (i : ℤ) - (n : ℤ)).natAbs := by omega
    exact withTop_le_iff.mpr hle

/-- The two central indices `n / 2` and `(n + 1) / 2` have equal modular binomial sums for
every modulus `q` and row `n`. -/
theorem modChooseSum_half_eq_succ_half (q n : ℕ) :
    modChooseSum q n (n / 2 : ℕ) = modChooseSum q n ((n + 1) / 2 : ℕ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [(by omega : 2 * k / 2 = k), (by omega : (2 * k + 1) / 2 = k)]
  · rw [(by omega : (2 * k + 1) / 2 = k), (by omega : (2 * k + 1 + 1) / 2 = k + 1),
      ← modChooseSum_symm q (2 * k + 1) (k : ℤ)]
    congr 1; omega

end Nat
