module

public import PaperLib.Combinatorics.Enumerative.WeakComposition

import Mathlib.Tactic.IntervalCases

/-!
# Maximum and Second-Largest Part Products of Positive Integer Compositions

Extremal theory of part products `K.prod` over lists of natural numbers and positive integer
compositions `K ∈ posCompositions n` (`PaperLib.Combinatorics.Enumerative.WeakComposition`).

- **Maximum part product (`maxPartProduct`)**: Closed form mod `3` (`1` for `n ≤ 1`, `3 ^ (n / 3)`
  for `n ≡ 0`, `4 * 3 ^ ((n - 4) / 3)` for `n ≥ 4, n ≡ 1`, `2 * 3 ^ ((n - 2) / 3)` for
  `n ≥ 2, n ≡ 2`), shift recurrence (`n ≥ 2`), monotonicity, supermultiplicativity, unconditional
  upper bound `prod_le_maxPartProduct_sum`, `Fin k → ℕ` tuple form, and attainment.
- **Universal `8/9` gap & maximizer classification**: Every list `K : List ℕ` with
  `K.prod < maxPartProduct K.sum` satisfies `9 * K.prod ≤ 8 * maxPartProduct K.sum`. The same
  forbidden-pattern dichotomy classifies all maximizing compositions in every residue class mod `3`.
- **Exact maximizer cardinalities**: A two-value placement bijection from `Finset.powersetCard`
  evaluates `#((posCompositionsOfLength ℓ n).filter (fun K ↦ K.prod = maxPartProduct n))`: `1` at
  `ℓ = k` (`3 * k`), `k + 1` at `ℓ = k + 1` (`3 * k + 2`), and `k + 1` at `ℓ = k + 1`,
  `(k + 2).choose 2` at `ℓ = k + 2` (`3 * k + 4`).
- **Second-largest product (`n ≡ 2 mod 3`, `n ≥ 8`) & `n = 8` analysis**: Defines
  `secondMaxPartProductModTwo k := 16 * 3 ^ k`, proves the sharp bound `K.prod ≤ 16 * 3 ^ k` and
  its guarded `n ≥ 8` form, exhibits all three attainment families, and establishes the `n = 8`
  third-largest product (`15`, witness `[3, 5]`), level counts, and `1 / ℓ!` weighted rational sums
  (`1 / 2` for `18`, `25 / 24` for `16`).

## Main declarations

- Arithmetic API: `Combinatorics.maxPartProduct`, `maxPartProduct_def`, `maxPartProduct_zero`,
  `maxPartProduct_one`, `maxPartProduct_three_mul`, `maxPartProduct_three_mul_add_four`,
  `maxPartProduct_three_mul_add_two`, `maxPartProduct_pos`, `maxPartProduct_of_mod_three_eq_zero`,
  `maxPartProduct_of_mod_three_eq_one`, `maxPartProduct_of_mod_three_eq_two`,
  `maxPartProduct_add_three`, `le_maxPartProduct`, `lt_maxPartProduct_of_five_le`,
  `maxPartProduct_lt_succ`, `maxPartProduct_mono`, `maxPartProduct_mul_le`.
- Bounds & attainment: `prod_le_maxPartProduct_sum`,
  `prod_le_maxPartProduct_of_mem_posCompositions`, `prod_le_maxPartProduct_of_sum_eq`,
  `exists_mem_posCompositions_prod_eq_maxPartProduct`.
- Gap & maximizer classification: `nine_mul_prod_le_eight_mul_maxPartProduct`,
  `prod_eq_three_pow_iff_of_mem_posCompositions`, `perm_two_cons_replicate_three_iff`,
  `prod_eq_two_mul_three_pow_iff_of_mem_posCompositions`,
  `prod_eq_four_mul_three_pow_iff_of_mem_posCompositions`.
- Level cardinalities: `card_filter_prod_eq_three_pow`, `filter_prod_eq_three_pow_of_ne`,
  `card_filter_prod_eq_two_mul_three_pow`, `filter_prod_eq_two_mul_three_pow_of_ne`,
  `card_filter_prod_eq_four_mul_three_pow_succ`, `card_filter_prod_eq_four_mul_three_pow_add_two`,
  `filter_prod_eq_four_mul_three_pow_of_ne`.
- Second-largest product: `secondMaxPartProductModTwo`, `secondMaxPartProductModTwo_def`,
  `secondMaxPartProductModTwo_zero`, `secondMaxPartProductModTwo_succ`,
  `secondMaxPartProductModTwo_pos`, `secondMaxPartProductModTwo_lt_maxPartProduct`,
  `prod_le_secondMaxPartProductModTwo`, `prod_le_secondMaxPartProductModTwo_of_ne`,
  `prod_le_sixteen_mul_pow_of_mod_three_eq_two`, `prod_le_sixteen_mul_pow_of_mem_posCompositions`,
  `four_four_replicate_mem_posCompositions`, `two_two_four_replicate_mem_posCompositions`,
  `two_replicate_four_mem_posCompositions`.
- Case `n = 8` & witnesses: `prod_le_fifteen_of_sum_eight`,
  `prod_le_fifteen_of_mem_posCompositions_eight`,
  `exists_mem_posCompositions_eight_prod_eq_fifteen`,
  `prod_eq_sixteen_iff_of_mem_posCompositions_eight`, `card_filter_eight_prod_eq_eighteen`,
  `filter_eight_prod_eq_eighteen_of_ne`, `card_filter_eight_prod_eq_sixteen_two`,
  `card_filter_eight_prod_eq_sixteen_three`, `card_filter_eight_prod_eq_sixteen_four`,
  `filter_eight_prod_eq_sixteen_of_ne`, `sum_weighted_card_eight_prod_eighteen`,
  `sum_weighted_card_eight_prod_sixteen`, `maxPartProduct_small_values`,
  `prod_le_five_of_sum_five_ne_six`, `maxPartProduct_sharpness_witnesses`.

## References

* Bernhard Heim, Markus Neuhauser, *Log-Concavity of Infinite Product Generating Functions*,
  arXiv:2202.00627 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### Maximum part product function and arithmetic API -/

/-- The maximum product of natural numbers (equivalently, of a positive integer composition)
summing to `n`. -/
def maxPartProduct (n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else match n % 3 with
    | 0 => 3 ^ (n / 3)
    | 1 => 4 * 3 ^ ((n - 4) / 3)
    | _ => 2 * 3 ^ ((n - 2) / 3)

/-- Definitional unfolding of `Combinatorics.maxPartProduct`. -/
theorem maxPartProduct_def (n : ℕ) :
    maxPartProduct n =
      if n ≤ 1 then 1
      else match n % 3 with
        | 0 => 3 ^ (n / 3)
        | 1 => 4 * 3 ^ ((n - 4) / 3)
        | _ => 2 * 3 ^ ((n - 2) / 3) :=
  rfl

@[simp, grind =]
theorem maxPartProduct_zero : maxPartProduct 0 = 1 := rfl

@[simp, grind =]
theorem maxPartProduct_one : maxPartProduct 1 = 1 := rfl

@[simp, grind =]
theorem maxPartProduct_three_mul (k : ℕ) : maxPartProduct (3 * k) = 3 ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [maxPartProduct, ite_eq_right (by omega : ¬ 3 * (k + 1) ≤ 1),
      show 3 * (k + 1) % 3 = 0 by omega]; simp

@[simp, grind =]
theorem maxPartProduct_three_mul_add_four (k : ℕ) : maxPartProduct (3 * k + 4) = 4 * 3 ^ k := by
  rw [maxPartProduct, ite_eq_right (by omega : ¬ 3 * k + 4 ≤ 1),
    show (3 * k + 4) % 3 = 1 by omega]; simp

@[simp, grind =]
theorem maxPartProduct_three_mul_add_two (k : ℕ) : maxPartProduct (3 * k + 2) = 2 * 3 ^ k := by
  rw [maxPartProduct, ite_eq_right (by omega : ¬ 3 * k + 2 ≤ 1),
    show (3 * k + 2) % 3 = 2 by omega]; simp

/-- For every `n : ℕ`, `maxPartProduct n` is strictly positive. -/
theorem maxPartProduct_pos (n : ℕ) : 0 < maxPartProduct n := by
  rw [maxPartProduct]; split_ifs
  · exact Nat.one_pos
  · rcases n % 3 with _ | _ | _
    · exact Nat.pow_pos (by decide)
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- Guarded residue formula for `maxPartProduct` when `n % 3 = 0` (including `n = 0`). -/
theorem maxPartProduct_of_mod_three_eq_zero {n : ℕ} (hmod : n % 3 = 0) :
    maxPartProduct n = 3 ^ (n / 3) := by
  conv_lhs => rw [show n = 3 * (n / 3) by omega]
  exact maxPartProduct_three_mul (n / 3)

/-- Guarded residue formula for `maxPartProduct` when `4 ≤ n` and `n % 3 = 1` (`4 ≤ n` is sharp:
at `n = 1`, `maxPartProduct 1 = 1 ≠ 4`). -/
theorem maxPartProduct_of_mod_three_eq_one {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    maxPartProduct n = 4 * 3 ^ ((n - 4) / 3) := by
  conv_lhs => rw [show n = 3 * ((n - 4) / 3) + 4 by omega]
  exact maxPartProduct_three_mul_add_four ((n - 4) / 3)

/-- Guarded residue formula for `maxPartProduct` when `2 ≤ n` and `n % 3 = 2`. -/
theorem maxPartProduct_of_mod_three_eq_two {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    maxPartProduct n = 2 * 3 ^ ((n - 2) / 3) := by
  rw [maxPartProduct, ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_succ_le hn)), hmod]; rfl

private lemma decompose_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (∃ k, n = 3 * k) ∨ (∃ k, n = 3 * k + 4) ∨ (∃ k, n = 3 * k + 2) := by
  have := Nat.mod_lt n (by decide : 0 < 3)
  rcases h : n % 3 with _ | _ | _
  · exact Or.inl ⟨n / 3, by omega⟩
  · exact Or.inr (Or.inl ⟨(n - 4) / 3, by omega⟩)
  · exact Or.inr (Or.inr ⟨(n - 2) / 3, by omega⟩)

/-- Shift recurrence: for `2 ≤ n`, adding `3` triples `maxPartProduct` (`2 ≤ n` is sharp at `1`). -/
theorem maxPartProduct_add_three {n : ℕ} (hn : 2 ≤ n) :
    maxPartProduct (n + 3) = 3 * maxPartProduct n := by
  rcases decompose_ge_two hn with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show 3 * k + 3 = 3 * (k + 1) by omega, maxPartProduct_three_mul,
      maxPartProduct_three_mul, pow_succ']
  · rw [show 3 * k + 4 + 3 = 3 * (k + 1) + 4 by omega, maxPartProduct_three_mul_add_four,
      maxPartProduct_three_mul_add_four, pow_succ']; ring
  · rw [show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega, maxPartProduct_three_mul_add_two,
      maxPartProduct_three_mul_add_two, pow_succ']; ring

/-- Every natural number `n` is bounded above by `maxPartProduct n`. -/
theorem le_maxPartProduct (n : ℕ) : n ≤ maxPartProduct n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h5 : n < 5
    · interval_cases n <;> decide
    · have hrec := maxPartProduct_add_three (n := n - 3) (by omega)
      rw [show n - 3 + 3 = n by omega] at hrec; have := ih (n - 3) (by omega); omega

/-- Every natural number `n ≥ 5` is strictly smaller than `maxPartProduct n`. -/
theorem lt_maxPartProduct_of_five_le {n : ℕ} (hn : 5 ≤ n) : n < maxPartProduct n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h8 : n < 8
    · interval_cases n <;> decide
    · have hrec := maxPartProduct_add_three (n := n - 3) (by omega)
      rw [show n - 3 + 3 = n by omega] at hrec; have := ih (n - 3) (by omega) (by omega); omega

/-- Strict one-step monotonicity of `maxPartProduct` for `1 ≤ n` (sharp: fails at `n = 0`). -/
theorem maxPartProduct_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    maxPartProduct n < maxPartProduct (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · decide
  · rcases decompose_ge_two hgt with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · cases k with
      | zero => omega
      | succ k =>
        rw [show 3 * (k + 1) + 1 = 3 * k + 4 by omega, maxPartProduct_three_mul,
          maxPartProduct_three_mul_add_four, pow_succ']
        have : 0 < 3 ^ k := Nat.pow_pos (by decide); omega
    · rw [show 3 * k + 4 + 1 = 3 * (k + 1) + 2 by omega, maxPartProduct_three_mul_add_four,
        maxPartProduct_three_mul_add_two, pow_succ']
      have : 0 < 3 ^ k := Nat.pow_pos (by decide); omega
    · rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega, maxPartProduct_three_mul_add_two,
        maxPartProduct_three_mul, pow_succ']
      have : 0 < 3 ^ k := Nat.pow_pos (by decide); omega

/-- `maxPartProduct` is monotone on `ℕ`. -/
theorem maxPartProduct_mono : Monotone maxPartProduct :=
  monotone_nat_of_le_succ fun n ↦ match n with
    | 0 => by decide
    | n + 1 => le_of_lt (maxPartProduct_lt_succ (Nat.succ_pos n))

/-- Supermultiplicativity: `maxPartProduct a * maxPartProduct b ≤ maxPartProduct (a + b)`. -/
theorem maxPartProduct_mul_le (a b : ℕ) :
    maxPartProduct a * maxPartProduct b ≤ maxPartProduct (a + b) := by
  by_cases ha : a ≤ 1
  · have h1 : maxPartProduct a = 1 := by interval_cases a <;> rfl
    rw [h1, one_mul]; exact maxPartProduct_mono (Nat.le_add_left b a)
  by_cases hb : b ≤ 1
  · have h1 : maxPartProduct b = 1 := by interval_cases b <;> rfl
    rw [h1, mul_one]; exact maxPartProduct_mono (Nat.le_add_right a b)
  rcases decompose_ge_two (by omega : 2 ≤ a) with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases decompose_ge_two (by omega : 2 ≤ b) with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [maxPartProduct_three_mul, maxPartProduct_three_mul_add_four,
      maxPartProduct_three_mul_add_two]
  · rw [show 3 * i + 3 * j = 3 * (i + j) by omega, maxPartProduct_three_mul, pow_add]
  · rw [show 3 * i + (3 * j + 4) = 3 * (i + j) + 4 by omega,
      maxPartProduct_three_mul_add_four, pow_add]; exact le_of_eq (by ring)
  · rw [show 3 * i + (3 * j + 2) = 3 * (i + j) + 2 by omega,
      maxPartProduct_three_mul_add_two, pow_add]; exact le_of_eq (by ring)
  · rw [show 3 * i + 4 + 3 * j = 3 * (i + j) + 4 by omega,
      maxPartProduct_three_mul_add_four, pow_add]; exact le_of_eq (by ring)
  · rw [show 3 * i + 4 + (3 * j + 4) = 3 * (i + j + 2) + 2 by omega,
      maxPartProduct_three_mul_add_two, pow_add, pow_add]; nlinarith [Nat.zero_le (3 ^ i * 3 ^ j)]
  · rw [show 3 * i + 4 + (3 * j + 2) = 3 * (i + j + 2) by omega,
      maxPartProduct_three_mul, pow_add, pow_add]; nlinarith [Nat.zero_le (3 ^ i * 3 ^ j)]
  · rw [show 3 * i + 2 + 3 * j = 3 * (i + j) + 2 by omega,
      maxPartProduct_three_mul_add_two, pow_add]; exact le_of_eq (by ring)
  · rw [show 3 * i + 2 + (3 * j + 4) = 3 * (i + j + 2) by omega,
      maxPartProduct_three_mul, pow_add, pow_add]; nlinarith [Nat.zero_le (3 ^ i * 3 ^ j)]
  · rw [show 3 * i + 2 + (3 * j + 2) = 3 * (i + j) + 4 by omega,
      maxPartProduct_three_mul_add_four, pow_add]; exact le_of_eq (by ring)

/-! ### Upper bound and attainment for lists, compositions, and `Fin`-indexed tuples -/

/-- Unconditional upper bound: every list `K : List ℕ` satisfies `K.prod ≤ maxPartProduct K.sum`. -/
theorem prod_le_maxPartProduct_sum (K : List ℕ) : K.prod ≤ maxPartProduct K.sum := by
  induction K with
  | nil => simp
  | cons a L ih =>
    simp only [List.prod_cons, List.sum_cons]
    exact (Nat.mul_le_mul (le_maxPartProduct a) ih).trans (maxPartProduct_mul_le a L.sum)

/-- Every positive composition `K ∈ posCompositions n` satisfies `K.prod ≤ maxPartProduct n`. -/
theorem prod_le_maxPartProduct_of_mem_posCompositions {n : ℕ} {K : List ℕ}
    (hK : K ∈ posCompositions n) : K.prod ≤ maxPartProduct n :=
  (mem_posCompositions_iff.mp hK).2 ▸ prod_le_maxPartProduct_sum K

/-- `Fin k → ℕ` tuple form via `List.ofFn`: `∑ i, f i = n → ∏ i, f i ≤ maxPartProduct n`. -/
theorem prod_le_maxPartProduct_of_sum_eq {k n : ℕ} {f : Fin k → ℕ}
    (hsum : ∑ i : Fin k, f i = n) : ∏ i : Fin k, f i ≤ maxPartProduct n := by
  simpa [List.prod_ofFn, List.sum_ofFn, hsum] using prod_le_maxPartProduct_sum (List.ofFn f)

private lemma append_replicate_three_mem_pos {P : List ℕ} (hP : ∀ x ∈ P, 1 ≤ x) (k : ℕ) :
    P ++ List.replicate k 3 ∈ posCompositions (3 * k + P.sum) := by
  refine mem_posCompositions_iff.mpr ⟨fun x hx ↦ ?_, by simp [List.sum_append]; omega⟩
  exact (List.mem_append.mp hx).elim (hP x) fun h ↦ by rw [(List.mem_replicate.mp h).2]; decide

/-- Attainment: for every `n : ℕ`, some `K ∈ posCompositions n` achieves `maxPartProduct n`. -/
theorem exists_mem_posCompositions_prod_eq_maxPartProduct (n : ℕ) :
    ∃ K ∈ posCompositions n, K.prod = maxPartProduct n := by
  by_cases hn : n ≤ 1
  · interval_cases n
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[1], by simp [mem_posCompositions_iff], by simp⟩
  · rcases decompose_ge_two (by omega : 2 ≤ n) with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨List.replicate k 3,
        by simpa using append_replicate_three_mem_pos (P := []) (by simp) k, by simp⟩
    · exact ⟨4 :: List.replicate k 3,
        by simpa using append_replicate_three_mem_pos (P := [4]) (by simp) k, by simp⟩
    · exact ⟨2 :: List.replicate k 3,
        by simpa using append_replicate_three_mem_pos (P := [2]) (by simp) k, by simp⟩

/-! ### Universal `8/9` submaximal gap and exact maximizer characterizations -/

private lemma nine_mul_le_eight_mul_maxPartProduct_of_five_le {a : ℕ} (ha : 5 ≤ a) :
    9 * a ≤ 8 * maxPartProduct a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h8 : a < 8
    · interval_cases a <;> decide
    · have hrec := maxPartProduct_add_three (n := a - 3) (by omega)
      rw [show a - 3 + 3 = a by omega] at hrec
      have := ih (a - 3) (by omega) (by omega); have := le_maxPartProduct (a - 3); omega

private lemma nine_mul_le_eight_mul_maxPartProduct_one_add (b : ℕ) :
    9 * b ≤ 8 * maxPartProduct (1 + b) := by
  by_cases h5 : b < 5
  · interval_cases b <;> decide
  · exact (nine_mul_le_eight_mul_maxPartProduct_of_five_le (by omega)).trans
      (Nat.mul_le_mul_left 8 (maxPartProduct_mono (by omega)))

private lemma nine_mul_prod_le_of_perm_append {K A B : List ℕ} (hperm : K.Perm (A ++ B))
    (hA : 9 * A.prod ≤ 8 * maxPartProduct A.sum) : 9 * K.prod ≤ 8 * maxPartProduct K.sum := by
  rw [hperm.prod_eq, hperm.sum_eq, List.prod_append, List.sum_append]
  calc 9 * (A.prod * B.prod) = 9 * A.prod * B.prod := by ring
    _ ≤ 8 * maxPartProduct A.sum * maxPartProduct B.sum :=
      Nat.mul_le_mul hA (prod_le_maxPartProduct_sum B)
    _ = 8 * (maxPartProduct A.sum * maxPartProduct B.sum) := by ring
    _ ≤ 8 * maxPartProduct (A.sum + B.sum) :=
      Nat.mul_le_mul_left 8 (maxPartProduct_mul_le A.sum B.sum)

private lemma perm_replicate_two_three_four {K : List ℕ}
    (hK : ∀ x ∈ K, x = 2 ∨ x = 3 ∨ x = 4) :
    K.Perm (List.replicate (K.count 2) 2 ++ List.replicate (K.count 3) 3 ++
      List.replicate (K.count 4) 4) := by
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append, List.count_replicate]
  by_cases h2 : a = 2
  · subst h2; simp
  by_cases h3 : a = 3
  · subst h3; simp
  by_cases h4 : a = 4
  · subst h4; simp
  have hnotmem : a ∉ K := fun ha ↦ by rcases hK a ha with rfl | rfl | rfl <;> contradiction
  simp [List.count_eq_zero.mpr hnotmem, Ne.symm h2, Ne.symm h3, Ne.symm h4]

private lemma sum_eq_of_two_three_four {K : List ℕ} (hK : ∀ x ∈ K, x = 2 ∨ x = 3 ∨ x = 4) :
    K.sum = 2 * K.count 2 + 3 * K.count 3 + 4 * K.count 4 := by
  rw [(perm_replicate_two_three_four hK).sum_eq]
  simp [List.sum_append, Nat.mul_comm, Nat.add_assoc]

private lemma perm_replicate_of_le_count {x : ℕ} :
    ∀ {r : ℕ} {K : List ℕ}, r ≤ K.count x → ∃ B, K.Perm (List.replicate r x ++ B)
  | 0, K, _ => ⟨K, by simp⟩
  | r + 1, K, hr => by
    have hx : x ∈ K := List.count_pos_iff.mp (by omega)
    obtain ⟨B, hB⟩ := perm_replicate_of_le_count (r := r) (K := K.erase x)
      (by rw [List.count_erase_self]; omega)
    exact ⟨B, (List.perm_cons_erase hx).trans (by simpa [List.replicate_succ] using hB.cons x)⟩

private lemma eight_ninths_or_extremal (K : List ℕ) :
    9 * K.prod ≤ 8 * maxPartProduct K.sum ∨ K = [1] ∨
      ((∀ x ∈ K, x = 2 ∨ x = 3 ∨ x = 4) ∧
        K.count 4 ≤ 1 ∧ (K.count 4 = 1 → K.count 2 = 0) ∧ K.count 2 ≤ 2) := by
  by_cases h0 : (0 : ℕ) ∈ K
  · left; rw [List.prod_eq_zero h0]; simp
  by_cases h1 : (1 : ℕ) ∈ K
  · have hp : K.Perm (1 :: K.erase 1) := List.perm_cons_erase h1
    rcases hL : K.erase 1 with _ | ⟨b, B⟩
    · right; left; rw [hL] at hp; exact List.perm_singleton.mp hp
    · left; rw [hL] at hp
      exact nine_mul_prod_le_of_perm_append (A := [1, b]) (B := B) hp
        (by simpa using nine_mul_le_eight_mul_maxPartProduct_one_add b)
  by_cases h5 : ∃ a ∈ K, 5 ≤ a
  · left; rcases h5 with ⟨a, haK, ha5⟩
    exact nine_mul_prod_le_of_perm_append (A := [a]) (List.perm_cons_erase haK)
      (by simpa using nine_mul_le_eight_mul_maxPartProduct_of_five_le ha5)
  have h234 : ∀ x ∈ K, x = 2 ∨ x = 3 ∨ x = 4 := fun x hx ↦ by
    have : x ≠ 0 := fun h ↦ h0 (h ▸ hx); have : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
    have : x < 5 := by by_contra hge; exact h5 ⟨x, hx, by omega⟩
    omega
  by_cases hc4 : 2 ≤ K.count 4
  · left; obtain ⟨B, hp⟩ := perm_replicate_of_le_count hc4
    exact nine_mul_prod_le_of_perm_append hp (by decide)
  by_cases h42 : (4 : ℕ) ∈ K ∧ (2 : ℕ) ∈ K
  · left
    have h2' : 2 ∈ K.erase 4 := List.count_pos_iff.mp (by
      rw [List.count_erase_of_ne (by decide)]; exact List.count_pos_iff.mpr h42.2)
    have hp := (List.perm_cons_erase h42.1).trans ((List.perm_cons_erase h2').cons 4)
    exact nine_mul_prod_le_of_perm_append (A := [4, 2]) hp (by decide)
  by_cases hc2 : 3 ≤ K.count 2
  · left; obtain ⟨B, hp⟩ := perm_replicate_of_le_count hc2
    exact nine_mul_prod_le_of_perm_append hp (by decide)
  right; right
  refine ⟨h234, by omega, fun h4eq ↦ List.count_eq_zero.mpr fun h2mem ↦ ?_, by omega⟩
  exact h42 ⟨List.count_pos_iff.mp (by omega), h2mem⟩

/-- Universal `8/9` submaximal gap theorem: every list `K : List ℕ` with
`K.prod < maxPartProduct K.sum` satisfies `9 * K.prod ≤ 8 * maxPartProduct K.sum`. -/
theorem nine_mul_prod_le_eight_mul_maxPartProduct {K : List ℕ}
    (hlt : K.prod < maxPartProduct K.sum) :
    9 * K.prod ≤ 8 * maxPartProduct K.sum := by
  rcases eight_ninths_or_extremal K with hgap | rfl | ⟨h234, hc4, h42, hc2⟩
  · exact hgap
  · simp at hlt
  · have hsum := sum_eq_of_two_three_four h234
    have hprod : K.prod = 2 ^ K.count 2 * 3 ^ K.count 3 * 4 ^ K.count 4 := by
      rw [(perm_replicate_two_three_four h234).prod_eq]; simp [List.prod_append, mul_assoc]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc4 with h40 | h41
    · rcases (by omega : K.count 2 = 0 ∨ K.count 2 = 1 ∨ K.count 2 = 2) with h20 | h21 | h22
      · rw [hsum, hprod, h40, h20] at hlt; simp at hlt
      · rw [hsum, hprod, h40, h21,
          show 2 * 1 + 3 * K.count 3 + 4 * 0 = 3 * K.count 3 + 2 by omega,
          maxPartProduct_three_mul_add_two] at hlt; simp at hlt
      · rw [hsum, hprod, h40, h22,
          show 2 * 2 + 3 * K.count 3 + 4 * 0 = 3 * K.count 3 + 4 by omega,
          maxPartProduct_three_mul_add_four] at hlt; simp at hlt
    · rw [hsum, hprod, h41, h42 h41,
        show 2 * 0 + 3 * K.count 3 + 4 * 1 = 3 * K.count 3 + 4 by omega,
        maxPartProduct_three_mul_add_four] at hlt
      simp only [pow_zero, one_mul, pow_one] at hlt; omega

private lemma extremal_of_prod_eq_maxPartProduct {K : List ℕ} (hge : 2 ≤ K.sum)
    (heq : K.prod = maxPartProduct K.sum) :
    K.Perm (List.replicate (K.count 2) 2 ++ List.replicate (K.count 3) 3 ++
        List.replicate (K.count 4) 4) ∧
      K.sum = 2 * K.count 2 + 3 * K.count 3 + 4 * K.count 4 ∧
      K.count 4 ≤ 1 ∧ (K.count 4 = 1 → K.count 2 = 0) ∧ K.count 2 ≤ 2 := by
  rcases eight_ninths_or_extremal K with hgap | rfl | ⟨h234, hc4, h42, hc2⟩
  · have := maxPartProduct_pos K.sum; omega
  · simp at hge
  · exact ⟨perm_replicate_two_three_four h234, sum_eq_of_two_three_four h234, hc4, h42, hc2⟩

/-- Exact characterization of maximizing compositions of `3 * k`: the unique composition
`K ∈ posCompositions (3 * k)` with `K.prod = 3 ^ k` is `List.replicate k 3`. -/
theorem prod_eq_three_pow_iff_of_mem_posCompositions {k : ℕ} {K : List ℕ}
    (hK : K ∈ posCompositions (3 * k)) : K.prod = 3 ^ k ↔ K = List.replicate k 3 := by
  refine ⟨fun hprod ↦ ?_, by rintro rfl; simp⟩
  rcases mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
  cases k with
  | zero =>
    have hlen := length_le_sum_of_forall_pos hpos; rw [hsum] at hlen
    simpa using List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
  | succ k =>
    have heq : K.prod = maxPartProduct K.sum := by rw [hsum, maxPartProduct_three_mul, hprod]
    rcases extremal_of_prod_eq_maxPartProduct (by omega) heq with ⟨hp, hsum', hc4, h42, hc2⟩
    have h40 : K.count 4 = 0 := (Nat.le_one_iff_eq_zero_or_eq_one.mp hc4).elim id fun h ↦ by
      have := h42 h; omega
    have h20 : K.count 2 = 0 := by omega
    have h3eq : K.count 3 = k + 1 := by omega
    rw [h20, h40, h3eq] at hp
    exact List.perm_replicate.mp (by simpa using hp)

/-- Permutation characterization of `2 :: List.replicate k 3` by multiplicities and length. -/
theorem perm_two_cons_replicate_three_iff {k : ℕ} {K : List ℕ} :
    K.Perm (2 :: List.replicate k 3) ↔ K.count 2 = 1 ∧ K.count 3 = k ∧ K.length = k + 1 := by
  constructor
  · intro hp
    exact ⟨by rw [hp.count_eq, List.count_cons_self, List.count_replicate]; simp,
      by rw [hp.count_eq, List.count_cons_of_ne (by decide), List.count_replicate]; simp,
      by rw [hp.length_eq]; simp⟩
  · rintro ⟨h2, h3, hlen⟩
    have hsub : ∀ x ∈ K, x = 2 ∨ x = 3 := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨x, hx, hne2, hne3⟩
      have hsum_le : ∀ L : List ℕ, L.count 2 + L.count 3 ≤ L.length := fun L ↦ by
        induction L with
        | nil => simp
        | cons a L ih =>
          simp only [List.count_cons, List.length_cons]
          by_cases ha2 : a = 2 <;> by_cases ha3 : a = 3 <;> simp [ha2, ha3] <;> omega
      have := hsum_le (K.erase x)
      rw [List.count_erase_of_ne (Ne.symm hne2), List.count_erase_of_ne (Ne.symm hne3),
        List.length_erase_of_mem hx] at this; omega
    have h4 : K.count 4 = 0 := List.count_eq_zero.mpr fun h4mem ↦ by
      rcases hsub 4 h4mem with h | h <;> omega
    simpa [h2, h3, h4] using perm_replicate_two_three_four (fun x hx ↦ (hsub x hx).imp id Or.inl)

/-- Exact characterization of maximizing compositions of `3 * k + 2`:
`K ∈ posCompositions (3 * k + 2)` has product `2 * 3 ^ k` iff `K.Perm (2 :: List.replicate k 3)`. -/
theorem prod_eq_two_mul_three_pow_iff_of_mem_posCompositions {k : ℕ} {K : List ℕ}
    (hK : K ∈ posCompositions (3 * k + 2)) :
    K.prod = 2 * 3 ^ k ↔ K.Perm (2 :: List.replicate k 3) := by
  refine ⟨fun hprod ↦ ?_, fun hp ↦ by rw [hp.prod_eq]; simp⟩
  have hsum : K.sum = 3 * k + 2 := (mem_posCompositions_iff.mp hK).2
  have heq : K.prod = maxPartProduct K.sum := by rw [hsum, maxPartProduct_three_mul_add_two, hprod]
  rcases extremal_of_prod_eq_maxPartProduct (by omega) heq with ⟨hp, hsum', hc4, h42, hc2⟩
  have h40 : K.count 4 = 0 := (Nat.le_one_iff_eq_zero_or_eq_one.mp hc4).elim id fun h ↦ by
    have := h42 h; omega
  have h21 : K.count 2 = 1 := by omega
  have h3eq : K.count 3 = k := by omega
  simpa [h21, h3eq, h40] using hp

/-- Exact characterization of maximizing compositions of `3 * k + 4`:
`K ∈ posCompositions (3 * k + 4)` has product `4 * 3 ^ k` iff `K` is a permutation of
`4 :: List.replicate k 3` or of `2 :: 2 :: List.replicate k 3`. -/
theorem prod_eq_four_mul_three_pow_iff_of_mem_posCompositions {k : ℕ} {K : List ℕ}
    (hK : K ∈ posCompositions (3 * k + 4)) :
    K.prod = 4 * 3 ^ k ↔
      K.Perm (4 :: List.replicate k 3) ∨ K.Perm (2 :: 2 :: List.replicate k 3) := by
  constructor
  · intro hprod
    have hsum : K.sum = 3 * k + 4 := (mem_posCompositions_iff.mp hK).2
    have heq : K.prod = maxPartProduct K.sum := by
      rw [hsum, maxPartProduct_three_mul_add_four, hprod]
    rcases extremal_of_prod_eq_maxPartProduct (by omega) heq with ⟨hp, hsum', hc4, h42, hc2⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc4 with h40 | h41
    · right
      have h22 : K.count 2 = 2 := by omega
      have h3eq : K.count 3 = k := by omega
      simpa [h22, h3eq, h40] using hp
    · left
      have h20 := h42 h41
      have h3eq : K.count 3 = k := by omega
      rw [h20, h3eq, h41] at hp
      simp only [List.replicate_zero, List.nil_append, List.replicate_one] at hp
      exact hp.trans List.perm_append_comm
  · rintro (hp | hp)
    · rw [hp.prod_eq]; simp
    · rw [hp.prod_eq]; simp; ring

/-! ### Two-value placement bijection and exact cardinalities in `posCompositionsOfLength` -/

private def twoValList (m a b : ℕ) (s : Finset (Fin m)) : List ℕ :=
  List.ofFn fun i : Fin m ↦ if i ∈ s then a else b

private lemma count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (f : Fin m → α) (x : α),
      (List.ofFn f).count x = #(Finset.univ.filter fun i : Fin m ↦ f i = x)
  | 0, _, _ => by simp
  | m + 1, f, x => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card_filter (fun i ↦ f i.succ) x]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    by_cases hx : f 0 = x <;> simp [hx, Nat.add_comm]

private lemma twoValList_injective {m a b : ℕ} (hab : a ≠ b) :
    Function.Injective (twoValList m a b) := by
  intro s₁ s₂ h; ext i
  have hi : (if i ∈ s₁ then a else b) = (if i ∈ s₂ then a else b) := by
    simpa [twoValList] using congrArg (fun L ↦ L[i.val]?) h
  by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [h1, h2, hab, hab.symm] at hi ⊢

private lemma perm_twoValList_iff {m r a b : ℕ} (hab : a ≠ b) (hrm : r ≤ m) (K : List ℕ) :
    K.Perm (List.replicate r a ++ List.replicate (m - r) b) ↔
      ∃ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, twoValList m a b s = K := by
  constructor
  · intro hp
    have hlen : K.length = m := by
      rw [hp.length_eq, List.length_append, List.length_replicate, List.length_replicate]; omega
    let f : Fin m → ℕ := fun i ↦ K[i.val]'(by omega)
    have hf_eq : List.ofFn f = K := List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [f]
    refine ⟨Finset.univ.filter fun i : Fin m ↦ f i = a,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have hca : K.count a = r := by
        rw [hp.count_eq, List.count_append, List.count_replicate, List.count_replicate]
        simp [hab.symm]
      rw [← hca, ← hf_eq, count_ofFn_eq_card_filter]
    · rw [← hf_eq]
      refine List.ext_getElem (by simp [twoValList]) fun i hi _ ↦ ?_
      simp only [twoValList, List.getElem_ofFn, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hfa
      · exact hfa.symm
      · have him : i < m := by simpa [twoValList] using hi
        rcases List.mem_append.mp (hp.mem_iff.mp (List.getElem_mem _)) with ha | hb
        · exact absurd (List.mem_replicate.mp ha).2 hfa
        · exact (List.mem_replicate.mp hb).2.symm
  · rintro ⟨s, hs, rfl⟩
    have hcard : #s = r := (Finset.mem_powersetCard.mp hs).2
    rw [List.perm_iff_count]; intro x
    rw [twoValList, count_ofFn_eq_card_filter, List.count_append, List.count_replicate,
      List.count_replicate]
    by_cases hxa : x = a
    · subst hxa
      have hf : (Finset.univ.filter fun i : Fin m ↦ (if i ∈ s then x else b) = x) = s := by
        ext i; by_cases hi : i ∈ s <;> simp [hi, hab.symm]
      rw [hf, hcard]; simp [hab.symm]
    by_cases hxb : x = b
    · subst hxb
      have hf : (Finset.univ.filter fun i : Fin m ↦ (if i ∈ s then a else x) = x) = sᶜ := by
        ext i; by_cases hi : i ∈ s <;> simp [hi, hab]
      rw [hf, Finset.card_compl, Fintype.card_fin, hcard]; simp [hab]
    · have hf : (Finset.univ.filter fun i : Fin m ↦ (if i ∈ s then a else b) = x) = ∅ := by
        ext i; by_cases hi : i ∈ s <;> simp [hi, Ne.symm hxa, Ne.symm hxb]
      rw [hf]; simp [Ne.symm hxa, Ne.symm hxb]

private lemma card_filter_perm_twoVal {m r a b n : ℕ} (hab : a ≠ b) (hrm : r ≤ m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : r * a + (m - r) * b = n) :
    #((posCompositionsOfLength m n).filter fun K ↦
        K.Perm (List.replicate r a ++ List.replicate (m - r) b)) = m.choose r := by
  have heq : ((posCompositionsOfLength m n).filter fun K ↦
        K.Perm (List.replicate r a ++ List.replicate (m - r) b)) =
      ((Finset.univ : Finset (Fin m)).powersetCard r).image (twoValList m a b) := by
    ext K
    simp only [Finset.mem_filter, mem_posCompositionsOfLength_iff, Finset.mem_image,
      ← perm_twoValList_iff hab hrm]
    refine ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨?_, fun x hx ↦ ?_, ?_⟩, hp⟩⟩
    · rw [hp.length_eq, List.length_append, List.length_replicate, List.length_replicate]; omega
    · exact (List.mem_append.mp (hp.mem_iff.mp hx)).elim
        (fun h ↦ by rw [(List.mem_replicate.mp h).2]; exact ha)
        (fun h ↦ by rw [(List.mem_replicate.mp h).2]; exact hb)
    · rw [hp.sum_eq, List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul,
        smul_eq_mul]; exact hsum
  rw [heq, Finset.card_image_of_injective _ (twoValList_injective hab),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_eq_one_of_unique {ℓ n p : ℕ} {L : List ℕ}
    (hL : L ∈ posCompositionsOfLength ℓ n) (hLp : L.prod = p)
    (huniq : ∀ K ∈ posCompositionsOfLength ℓ n, K.prod = p → K = L) :
    #((posCompositionsOfLength ℓ n).filter fun K ↦ K.prod = p) = 1 := by
  have hset : ((posCompositionsOfLength ℓ n).filter fun K ↦ K.prod = p) = {L} := by
    ext K; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hK, hp⟩ ↦ huniq K hK hp, fun h ↦ h ▸ ⟨hL, hLp⟩⟩
  rw [hset, Finset.card_singleton]

private lemma filter_eq_empty_of_forall {ℓ n p : ℕ}
    (h : ∀ K ∈ posCompositions n, K.length = ℓ → K.prod = p → False) :
    ((posCompositionsOfLength ℓ n).filter fun K ↦ K.prod = p) = ∅ := by
  ext K; simp only [Finset.mem_filter, mem_posCompositionsOfLength_iff, Finset.notMem_empty,
    iff_false]
  rintro ⟨⟨hlen, hpos, hsum⟩, hp⟩; exact h K (mem_posCompositions_iff.mpr ⟨hpos, hsum⟩) hlen hp

/-- Unique maximizing composition in `posCompositionsOfLength k (3 * k)`. -/
theorem card_filter_prod_eq_three_pow (k : ℕ) :
    #((posCompositionsOfLength k (3 * k)).filter fun K ↦ K.prod = 3 ^ k) = 1 :=
  card_filter_eq_one_of_unique (L := List.replicate k 3)
    (mem_posCompositionsOfLength_iff.mpr ⟨by simp,
      fun _ hx ↦ by rw [(List.mem_replicate.mp hx).2]; decide, by simp [Nat.mul_comm]⟩)
    (by simp) fun _ hK hp ↦ (prod_eq_three_pow_iff_of_mem_posCompositions
      (mem_posCompositions_iff.mpr (mem_posCompositionsOfLength_iff.mp hK).2)).mp hp

/-- For `ℓ ≠ k`, no composition in `posCompositionsOfLength ℓ (3 * k)` attains product `3 ^ k`. -/
theorem filter_prod_eq_three_pow_of_ne {ℓ k : ℕ} (hℓ : ℓ ≠ k) :
    ((posCompositionsOfLength ℓ (3 * k)).filter fun K ↦ K.prod = 3 ^ k) = ∅ :=
  filter_eq_empty_of_forall fun _ hK hlen hp ↦ by
    rw [(prod_eq_three_pow_iff_of_mem_posCompositions hK).mp hp, List.length_replicate] at hlen
    exact hℓ hlen.symm

/-- Exactly `k + 1` compositions in `posCompositionsOfLength (k + 1) (3 * k + 2)` attain product
`2 * 3 ^ k`. -/
theorem card_filter_prod_eq_two_mul_three_pow (k : ℕ) :
    #((posCompositionsOfLength (k + 1) (3 * k + 2)).filter fun K ↦ K.prod = 2 * 3 ^ k) =
      k + 1 := by
  have hfilt : ((posCompositionsOfLength (k + 1) (3 * k + 2)).filter fun K ↦ K.prod = 2 * 3 ^ k) =
      ((posCompositionsOfLength (k + 1) (3 * k + 2)).filter fun K ↦
        K.Perm (List.replicate 1 2 ++ List.replicate (k + 1 - 1) 3)) :=
    Finset.filter_congr fun _ hK ↦ by
      simpa [Nat.add_sub_cancel] using prod_eq_two_mul_three_pow_iff_of_mem_posCompositions
        (mem_posCompositions_iff.mpr (mem_posCompositionsOfLength_iff.mp hK).2)
  rw [hfilt, card_filter_perm_twoVal (by decide) (by omega) (by decide) (by decide) (by omega),
    Nat.choose_one_right]

/-- For `ℓ ≠ k + 1`, no composition in `posCompositionsOfLength ℓ (3 * k + 2)` attains product
`2 * 3 ^ k`. -/
theorem filter_prod_eq_two_mul_three_pow_of_ne {ℓ k : ℕ} (hℓ : ℓ ≠ k + 1) :
    ((posCompositionsOfLength ℓ (3 * k + 2)).filter fun K ↦ K.prod = 2 * 3 ^ k) = ∅ :=
  filter_eq_empty_of_forall fun _ hK hlen hp ↦ by
    have hl := ((prod_eq_two_mul_three_pow_iff_of_mem_posCompositions hK).mp hp).length_eq
    simp only [List.length_cons, List.length_replicate] at hl; omega

/-- Exactly `k + 1` compositions in `posCompositionsOfLength (k + 1) (3 * k + 4)` attain product
`4 * 3 ^ k` (permutations of `4 :: List.replicate k 3`). -/
theorem card_filter_prod_eq_four_mul_three_pow_succ (k : ℕ) :
    #((posCompositionsOfLength (k + 1) (3 * k + 4)).filter fun K ↦ K.prod = 4 * 3 ^ k) =
      k + 1 := by
  have hfilt : ((posCompositionsOfLength (k + 1) (3 * k + 4)).filter fun K ↦ K.prod = 4 * 3 ^ k) =
      ((posCompositionsOfLength (k + 1) (3 * k + 4)).filter fun K ↦
        K.Perm (List.replicate 1 4 ++ List.replicate (k + 1 - 1) 3)) :=
    Finset.filter_congr fun _ hK ↦ by
      rcases mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, hpos, hsum⟩
      rw [prod_eq_four_mul_three_pow_iff_of_mem_posCompositions
        (mem_posCompositions_iff.mpr ⟨hpos, hsum⟩)]
      simp only [List.replicate_one, List.singleton_append, Nat.add_sub_cancel,
        or_iff_left_iff_imp]
      intro hp2; have hl := hp2.length_eq
      simp only [List.length_cons, List.length_replicate] at hl; omega
  rw [hfilt, card_filter_perm_twoVal (by decide) (by omega) (by decide) (by decide) (by omega),
    Nat.choose_one_right]

/-- Exactly `(k + 2).choose 2` compositions in `posCompositionsOfLength (k + 2) (3 * k + 4)`
attain product `4 * 3 ^ k` (permutations of `2 :: 2 :: List.replicate k 3`). -/
theorem card_filter_prod_eq_four_mul_three_pow_add_two (k : ℕ) :
    #((posCompositionsOfLength (k + 2) (3 * k + 4)).filter fun K ↦ K.prod = 4 * 3 ^ k) =
      (k + 2).choose 2 := by
  have hfilt : ((posCompositionsOfLength (k + 2) (3 * k + 4)).filter fun K ↦ K.prod = 4 * 3 ^ k) =
      ((posCompositionsOfLength (k + 2) (3 * k + 4)).filter fun K ↦
        K.Perm (List.replicate 2 2 ++ List.replicate (k + 2 - 2) 3)) :=
    Finset.filter_congr fun _ hK ↦ by
      rcases mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, hpos, hsum⟩
      rw [prod_eq_four_mul_three_pow_iff_of_mem_posCompositions
        (mem_posCompositions_iff.mpr ⟨hpos, hsum⟩)]
      simp only [Nat.add_sub_cancel, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, or_iff_right_iff_imp]
      intro hp4; have hl := hp4.length_eq
      simp only [List.length_cons, List.length_replicate] at hl; omega
  rw [hfilt, card_filter_perm_twoVal (by decide) (by omega) (by decide) (by decide) (by omega)]

/-- For `ℓ ≠ k + 1` and `ℓ ≠ k + 2`, no composition in `posCompositionsOfLength ℓ (3 * k + 4)`
attains product `4 * 3 ^ k`. -/
theorem filter_prod_eq_four_mul_three_pow_of_ne {ℓ k : ℕ} (h1 : ℓ ≠ k + 1) (h2 : ℓ ≠ k + 2) :
    ((posCompositionsOfLength ℓ (3 * k + 4)).filter fun K ↦ K.prod = 4 * 3 ^ k) = ∅ :=
  filter_eq_empty_of_forall fun _ hK hlen hp ↦ by
    rcases (prod_eq_four_mul_three_pow_iff_of_mem_posCompositions hK).mp hp with h | h <;>
      (have hl := h.length_eq; simp only [List.length_cons, List.length_replicate] at hl; omega)

/-! ### Second-largest product for `n ≡ 2 (mod 3)`, `n ≥ 8` -/

/-- The second-largest part product among positive compositions of `n = 3 * k + 8` (`n ≡ 2 mod 3`,
`n ≥ 8`), defined directly as `16 * 3 ^ k` to avoid `ℕ`-subtraction underflow. -/
def secondMaxPartProductModTwo (k : ℕ) : ℕ := 16 * 3 ^ k

/-- Definitional unfolding of `Combinatorics.secondMaxPartProductModTwo`. -/
theorem secondMaxPartProductModTwo_def (k : ℕ) :
    secondMaxPartProductModTwo k = 16 * 3 ^ k := rfl

@[simp, grind =]
theorem secondMaxPartProductModTwo_zero : secondMaxPartProductModTwo 0 = 16 := rfl

@[simp, grind =]
theorem secondMaxPartProductModTwo_succ (k : ℕ) :
    secondMaxPartProductModTwo (k + 1) = 3 * secondMaxPartProductModTwo k := by
  simp only [secondMaxPartProductModTwo, pow_succ']; ring

/-- `secondMaxPartProductModTwo k` is strictly positive for all `k : ℕ`. -/
theorem secondMaxPartProductModTwo_pos (k : ℕ) : 0 < secondMaxPartProductModTwo k :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- Strict gap `16 * 3 ^ k < 2 * 3 ^ (k + 2) = maxPartProduct (3 * k + 8)`. -/
theorem secondMaxPartProductModTwo_lt_maxPartProduct (k : ℕ) :
    secondMaxPartProductModTwo k < maxPartProduct (3 * k + 8) := by
  rw [secondMaxPartProductModTwo, show 3 * k + 8 = 3 * (k + 2) + 2 by omega,
    maxPartProduct_three_mul_add_two, show 3 ^ (k + 2) = 9 * 3 ^ k by rw [pow_add]; ring]
  have : 0 < 3 ^ k := Nat.pow_pos (by decide); omega

/-- Second-largest product theorem for `n = 3 * k + 8`: every list `K : List ℕ` summing to
`3 * k + 8` with `K.prod < 2 * 3 ^ (k + 2)` satisfies `K.prod ≤ 16 * 3 ^ k` (unconditional on
positivity since `0 ∈ K` yields product `0`). -/
theorem prod_le_secondMaxPartProductModTwo {k : ℕ} {K : List ℕ} (hsum : K.sum = 3 * k + 8)
    (hlt : K.prod < 2 * 3 ^ (k + 2)) : K.prod ≤ secondMaxPartProductModTwo k := by
  have hmax : maxPartProduct K.sum = 2 * 3 ^ (k + 2) := by
    rw [hsum, show 3 * k + 8 = 3 * (k + 2) + 2 by omega, maxPartProduct_three_mul_add_two]
  have hgap := nine_mul_prod_le_eight_mul_maxPartProduct (hmax ▸ hlt)
  rw [hmax, show 3 ^ (k + 2) = 9 * 3 ^ k by rw [pow_add]; ring] at hgap
  rw [secondMaxPartProductModTwo]; omega

/-- Equivalent form of `prod_le_secondMaxPartProductModTwo` using
`K.prod ≠ maxPartProduct (3 * k + 8)`. -/
theorem prod_le_secondMaxPartProductModTwo_of_ne {k : ℕ} {K : List ℕ} (hsum : K.sum = 3 * k + 8)
    (hne : K.prod ≠ maxPartProduct (3 * k + 8)) : K.prod ≤ secondMaxPartProductModTwo k := by
  have hle : K.prod ≤ maxPartProduct (3 * k + 8) := hsum ▸ prod_le_maxPartProduct_sum K
  have hmax : maxPartProduct (3 * k + 8) = 2 * 3 ^ (k + 2) := by
    rw [show 3 * k + 8 = 3 * (k + 2) + 2 by omega, maxPartProduct_three_mul_add_two]
  exact prod_le_secondMaxPartProductModTwo hsum (by omega)

/-- Guarded form in terms of `n`: for `8 ≤ n` with `n % 3 = 2`, every list summing to `n` with
`K.prod < maxPartProduct n` satisfies `K.prod ≤ 16 * 3 ^ ((n - 8) / 3)`. -/
theorem prod_le_sixteen_mul_pow_of_mod_three_eq_two {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2)
    {K : List ℕ} (hsum : K.sum = n) (hlt : K.prod < maxPartProduct n) :
    K.prod ≤ 16 * 3 ^ ((n - 8) / 3) := by
  set k := (n - 8) / 3
  have hn_eq : n = 3 * k + 8 := by omega
  rw [show maxPartProduct n = 2 * 3 ^ (k + 2) by
    rw [hn_eq, show 3 * k + 8 = 3 * (k + 2) + 2 by omega, maxPartProduct_three_mul_add_two]] at hlt
  exact prod_le_secondMaxPartProductModTwo (hsum.trans hn_eq) hlt

/-- Composition-membership form of `prod_le_sixteen_mul_pow_of_mod_three_eq_two`. -/
theorem prod_le_sixteen_mul_pow_of_mem_posCompositions {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2)
    {K : List ℕ} (hK : K ∈ posCompositions n) (hlt : K.prod < maxPartProduct n) :
    K.prod ≤ 16 * 3 ^ ((n - 8) / 3) :=
  prod_le_sixteen_mul_pow_of_mod_three_eq_two hn hmod (mem_posCompositions_iff.mp hK).2 hlt

/-- First attainment family for `16 * 3 ^ k`: `4 :: 4 :: List.replicate k 3`. -/
theorem four_four_replicate_mem_posCompositions (k : ℕ) :
    4 :: 4 :: List.replicate k 3 ∈ posCompositions (3 * k + 8) ∧
      (4 :: 4 :: List.replicate k 3).prod = 16 * 3 ^ k :=
  ⟨by simpa using append_replicate_three_mem_pos (P := [4, 4]) (by decide) k,
    by simp only [List.prod_cons, List.prod_replicate]; ring⟩

/-- Second attainment family for `16 * 3 ^ k`: `2 :: 2 :: 4 :: List.replicate k 3`. -/
theorem two_two_four_replicate_mem_posCompositions (k : ℕ) :
    2 :: 2 :: 4 :: List.replicate k 3 ∈ posCompositions (3 * k + 8) ∧
      (2 :: 2 :: 4 :: List.replicate k 3).prod = 16 * 3 ^ k :=
  ⟨by simpa using append_replicate_three_mem_pos (P := [2, 2, 4]) (by decide) k,
    by simp only [List.prod_cons, List.prod_replicate]; ring⟩

/-- Third attainment family for `16 * 3 ^ k`: `2 :: 2 :: 2 :: 2 :: List.replicate k 3`. -/
theorem two_replicate_four_mem_posCompositions (k : ℕ) :
    2 :: 2 :: 2 :: 2 :: List.replicate k 3 ∈ posCompositions (3 * k + 8) ∧
      (2 :: 2 :: 2 :: 2 :: List.replicate k 3).prod = 16 * 3 ^ k :=
  ⟨by simpa using append_replicate_three_mem_pos (P := [2, 2, 2, 2]) (by decide) k,
    by simp only [List.prod_cons, List.prod_replicate]; ring⟩

/-! ### Exact analysis at `n = 8`: third-largest product, level counts, and `1 / ℓ!` weights -/

/-- Third-largest product at `n = 8`: every list summing to `8` whose product is neither `18` nor
`16` satisfies `K.prod ≤ 15` (`17` is unattainable). -/
theorem prod_le_fifteen_of_sum_eight {K : List ℕ} (hsum : K.sum = 8)
    (hne18 : K.prod ≠ 18) (hne16 : K.prod ≠ 16) : K.prod ≤ 15 := by
  have hle18 : K.prod ≤ 18 := by
    have h := prod_le_maxPartProduct_sum K
    rwa [hsum, show maxPartProduct 8 = 18 by decide] at h
  have hle16 : K.prod ≤ 16 := by
    simpa [secondMaxPartProductModTwo] using prod_le_secondMaxPartProductModTwo (k := 0)
      (by omega : K.sum = 3 * 0 + 8) (by norm_num; omega)
  omega

/-- Composition-membership form of `prod_le_fifteen_of_sum_eight`: any `K ∈ posCompositions 8`
whose product is neither `18` nor `16` satisfies `K.prod ≤ 15`. -/
theorem prod_le_fifteen_of_mem_posCompositions_eight {K : List ℕ} (hK : K ∈ posCompositions 8)
    (hne18 : K.prod ≠ 18) (hne16 : K.prod ≠ 16) : K.prod ≤ 15 :=
  prod_le_fifteen_of_sum_eight (mem_posCompositions_iff.mp hK).2 hne18 hne16

/-- The third-largest product `15` at `n = 8` is attained by `[3, 5] ∈ posCompositions 8`. -/
theorem exists_mem_posCompositions_eight_prod_eq_fifteen :
    ∃ K ∈ posCompositions 8, K = [3, 5] ∧ K.prod = 15 :=
  ⟨[3, 5], mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, rfl, by decide⟩

/-- Exact characterization of positive compositions of `8` with product `16`:
`[4, 4]`, permutations of `[4, 2, 2]`, and `[2, 2, 2, 2]`. -/
theorem prod_eq_sixteen_iff_of_mem_posCompositions_eight {K : List ℕ}
    (hK : K ∈ posCompositions 8) :
    K.prod = 16 ↔ K = [4, 4] ∨ K.Perm [4, 2, 2] ∨ K = [2, 2, 2, 2] := by
  refine ⟨fun hprod ↦ ?_, ?_⟩
  · rcases mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
    have h1not : (1 : ℕ) ∉ K := fun h1 ↦ by
      have hp := List.perm_cons_erase h1
      have hs : (K.erase 1).sum = 7 := by have := hp.sum_eq; simp at this; omega
      have hpr : (K.erase 1).prod = 16 := by have := hp.prod_eq; simp at this; omega
      have hle := prod_le_maxPartProduct_sum (K.erase 1)
      rw [hs, show maxPartProduct 7 = 12 by decide] at hle; omega
    have h8not : (8 : ℕ) ∉ K := fun h8 ↦ by
      have hp := List.perm_cons_erase h8
      have hs : (K.erase 8).sum = 0 := by have := hp.sum_eq; simp at this; omega
      have hnil : K.erase 8 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
        (hs ▸ length_le_sum_of_forall_pos fun x hx ↦ hpos x (List.mem_of_mem_erase hx)))
      rw [hnil] at hp; have := hp.prod_eq; simp at this; omega
    have h24 : ∀ x ∈ K, x = 2 ∨ x = 4 := fun x hx ↦ by
      have : 1 ≤ x := hpos x hx; have : x ≤ 8 := hsum ▸ List.le_sum_of_mem hx
      have : x ∣ 16 := hprod ▸ List.dvd_prod hx
      have : x ≠ 1 := fun h ↦ h1not (h ▸ hx); have : x ≠ 8 := fun h ↦ h8not (h ▸ hx)
      interval_cases x <;> simp_all
    have hp := perm_replicate_two_three_four (fun x hx ↦ (h24 x hx).imp id Or.inr)
    have hc3 : K.count 3 = 0 :=
      List.count_eq_zero.mpr fun h3 ↦ by rcases h24 3 h3 with h | h <;> omega
    rw [hc3] at hp; simp only [List.replicate_zero, List.append_nil] at hp
    have hsum' : 8 = 2 * K.count 2 + 4 * K.count 4 := by
      rw [← hsum, hp.sum_eq]; simp [List.sum_append, Nat.mul_comm]
    have hc4le : K.count 4 ≤ 2 := by omega
    interval_cases hc4val : K.count 4
    · right; right; rw [show K.count 2 = 4 by omega] at hp
      simp only [List.replicate_zero, List.append_nil] at hp; exact List.perm_replicate.mp hp
    · right; left; rw [show K.count 2 = 2 by omega] at hp
      exact hp.trans (by decide : (List.replicate 2 2 ++ List.replicate 1 4).Perm [4, 2, 2])
    · left; rw [show K.count 2 = 0 by omega] at hp
      simp only [List.replicate_zero, List.nil_append] at hp; exact List.perm_replicate.mp hp
  · rintro (rfl | hp | rfl)
    · decide
    · rw [hp.prod_eq]; decide
    · decide

/-- At `n = 8`, exactly `3` compositions of length `3` attain product `18`. -/
theorem card_filter_eight_prod_eq_eighteen :
    #((posCompositionsOfLength 3 8).filter fun K ↦ K.prod = 18) = 3 := by
  simpa using card_filter_prod_eq_two_mul_three_pow 2

/-- At `n = 8`, no composition of length `ℓ ≠ 3` attains product `18`. -/
theorem filter_eight_prod_eq_eighteen_of_ne {ℓ : ℕ} (hℓ : ℓ ≠ 3) :
    ((posCompositionsOfLength ℓ 8).filter fun K ↦ K.prod = 18) = ∅ := by
  simpa using filter_prod_eq_two_mul_three_pow_of_ne (k := 2) hℓ

/-- At `n = 8`, exactly `1` composition of length `2` attains product `16`, namely `[4, 4]`. -/
theorem card_filter_eight_prod_eq_sixteen_two :
    #((posCompositionsOfLength 2 8).filter fun K ↦ K.prod = 16) = 1 :=
  card_filter_eq_one_of_unique (L := [4, 4])
    (mem_posCompositionsOfLength_iff.mpr ⟨by decide, by decide, by decide⟩) (by decide)
    fun _ hK hp ↦ by
      rcases mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, hpos, hsum⟩
      rcases (prod_eq_sixteen_iff_of_mem_posCompositions_eight
        (mem_posCompositions_iff.mpr ⟨hpos, hsum⟩)).mp hp with rfl | h | rfl
      · rfl
      · have := h.length_eq; simp at this; omega
      · simp at hlen

/-- At `n = 8`, exactly `3` compositions of length `3` attain product `16` (permutations of
`[4, 2, 2]`). -/
theorem card_filter_eight_prod_eq_sixteen_three :
    #((posCompositionsOfLength 3 8).filter fun K ↦ K.prod = 16) = 3 := by
  have hfilt : ((posCompositionsOfLength 3 8).filter fun K ↦ K.prod = 16) =
      ((posCompositionsOfLength 3 8).filter fun K ↦
        K.Perm (List.replicate 1 4 ++ List.replicate (3 - 1) 2)) :=
    Finset.filter_congr fun _ hK ↦ by
      rcases mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, hpos, hsum⟩
      rw [prod_eq_sixteen_iff_of_mem_posCompositions_eight
        (mem_posCompositions_iff.mpr ⟨hpos, hsum⟩)]
      constructor
      · rintro (rfl | hp | rfl)
        · simp at hlen
        · exact hp
        · simp at hlen
      · exact fun hp ↦ Or.inr (Or.inl hp)
  rw [hfilt, card_filter_perm_twoVal (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

/-- At `n = 8`, exactly `1` composition of length `4` attains product `16` (`[2, 2, 2, 2]`). -/
theorem card_filter_eight_prod_eq_sixteen_four :
    #((posCompositionsOfLength 4 8).filter fun K ↦ K.prod = 16) = 1 :=
  card_filter_eq_one_of_unique (L := [2, 2, 2, 2])
    (mem_posCompositionsOfLength_iff.mpr ⟨by decide, by decide, by decide⟩) (by decide)
    fun _ hK hp ↦ by
      rcases mem_posCompositionsOfLength_iff.mp hK with ⟨hlen, hpos, hsum⟩
      rcases (prod_eq_sixteen_iff_of_mem_posCompositions_eight
        (mem_posCompositions_iff.mpr ⟨hpos, hsum⟩)).mp hp with rfl | h | rfl
      · simp at hlen
      · have := h.length_eq; simp at this; omega
      · rfl

/-- At `n = 8`, no composition of length `ℓ ∉ {2, 3, 4}` attains product `16`. -/
theorem filter_eight_prod_eq_sixteen_of_ne {ℓ : ℕ} (h2 : ℓ ≠ 2) (h3 : ℓ ≠ 3) (h4 : ℓ ≠ 4) :
    ((posCompositionsOfLength ℓ 8).filter fun K ↦ K.prod = 16) = ∅ :=
  filter_eq_empty_of_forall fun _ hK hlen hp ↦ by
    rcases (prod_eq_sixteen_iff_of_mem_posCompositions_eight hK).mp hp with rfl | h | rfl
    · simp at hlen; exact h2 hlen.symm
    · have := h.length_eq; simp at this; omega
    · simp at hlen; exact h4 hlen.symm

/-- Exact `1 / ℓ!` weighted count at `n = 8` for product `18`: `3 / 3! = 1 / 2`. -/
theorem sum_weighted_card_eight_prod_eighteen :
    ∑ ℓ ∈ Finset.Icc 1 8,
        ((#((posCompositionsOfLength ℓ 8).filter fun K ↦ K.prod = 18) : ℚ) /
          (ℓ.factorial : ℚ)) = 1 / 2 := by
  rw [Finset.sum_eq_single 3]
  · rw [card_filter_eight_prod_eq_eighteen]; norm_num [Nat.factorial]
  · intro ℓ _ hne; rw [filter_eight_prod_eq_eighteen_of_ne hne]; simp
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by decide, by decide⟩) hnot

/-- Exact `1 / ℓ!` weighted count at `n = 8` for product `16`:
`1 / 2! + 3 / 3! + 1 / 4! = 25 / 24`. -/
theorem sum_weighted_card_eight_prod_sixteen :
    ∑ ℓ ∈ Finset.Icc 1 8,
        ((#((posCompositionsOfLength ℓ 8).filter fun K ↦ K.prod = 16) : ℚ) /
          (ℓ.factorial : ℚ)) = 25 / 24 := by
  rw [← Finset.sum_subset (by decide : ({2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 1 8)]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      card_filter_eight_prod_eq_sixteen_two, card_filter_eight_prod_eq_sixteen_three,
      card_filter_eight_prod_eq_sixteen_four]
    norm_num [Nat.factorial]
  · intro ℓ _ hnot
    rw [filter_eight_prod_eq_sixteen_of_ne (fun h ↦ hnot (by simp [h]))
      (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))]
    simp

/-! ### Concrete values, boundary behavior at `n = 5`, and sharpness witnesses -/

/-- Exact values of `maxPartProduct n` for `0 ≤ n ≤ 11`. -/
theorem maxPartProduct_small_values :
    maxPartProduct 0 = 1 ∧ maxPartProduct 1 = 1 ∧ maxPartProduct 2 = 2 ∧
    maxPartProduct 3 = 3 ∧ maxPartProduct 4 = 4 ∧ maxPartProduct 5 = 6 ∧
    maxPartProduct 6 = 9 ∧ maxPartProduct 7 = 12 ∧ maxPartProduct 8 = 18 ∧
    maxPartProduct 9 = 27 ∧ maxPartProduct 10 = 36 ∧ maxPartProduct 11 = 54 := by
  decide

/-- At the boundary `n = 5` (`n % 3 = 2`, `n < 8`), every list summing to `5` whose product is
not the maximum `6` satisfies `K.prod ≤ 5`. -/
theorem prod_le_five_of_sum_five_ne_six {K : List ℕ} (hsum : K.sum = 5) (hne : K.prod ≠ 6) :
    K.prod ≤ 5 := by
  have hle := prod_le_maxPartProduct_sum K
  rw [hsum, show maxPartProduct 5 = 6 by decide] at hle
  omega

/-- Non-vacuity and sharpness witnesses for `maxPartProduct` and `secondMaxPartProductModTwo`:
1. Boundary `n = 5`: `[5] ∈ posCompositions 5` has product `5` (`0 < 5 < 6 = maxPartProduct 5`),
   while the unguarded formula `16 * 3 ^ ((5 - 8) / 3) = 16 > 6`.
2. Sharpness of `4 ≤ n` in `maxPartProduct_of_mod_three_eq_one` at `n = 1`.
3. Sharpness of `2 ≤ n` in `maxPartProduct_add_three` at `n = 1`.
4. Sharpness of `5 ≤ n` in `lt_maxPartProduct_of_five_le` at `n = 4`.
5. Sharpness of `1 ≤ n` in `maxPartProduct_lt_succ` at `n = 0`.
6. Strict gap `16 * 3 ^ k < 2 * 3 ^ (k + 2)` at `k = 0, 1`. -/
theorem maxPartProduct_sharpness_witnesses :
    ([5] ∈ posCompositions 5 ∧ [5].prod = 5 ∧ 0 < 5 ∧ 5 < maxPartProduct 5 ∧
      maxPartProduct 5 < 16 * 3 ^ ((5 - 8) / 3)) ∧
    (1 % 3 = 1 ∧ maxPartProduct 1 ≠ 4 * 3 ^ ((1 - 4) / 3)) ∧
    maxPartProduct (1 + 3) ≠ 3 * maxPartProduct 1 ∧
    ¬ (4 < maxPartProduct 4) ∧
    ¬ (maxPartProduct 0 < maxPartProduct 1) ∧
    secondMaxPartProductModTwo 0 < maxPartProduct 8 ∧
    secondMaxPartProductModTwo 1 < maxPartProduct 11 :=
  ⟨⟨mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide, by decide, by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Combinatorics
