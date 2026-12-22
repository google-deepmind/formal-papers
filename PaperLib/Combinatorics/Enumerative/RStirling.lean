module

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Data.Nat.Choose.Multinomial

import TauCeti.Order.Partition.Finpartition

/-!
# $r$-Stirling Numbers of the Second Kind, $r$-Ordered Bell Numbers, and Ordered Bell Bridges

This module bridges `Nat.orderedBell` to alternating sums, surjection counts, and multinomial
coefficients over integer compositions, and develops Broder's $r$-Stirling numbers of the second
kind `Nat.rStirlingSecond` and the $r$-ordered Bell numbers `Nat.rOrderedBell`:

- **Bridges for `Nat.orderedBell`**: alternating binomial sum formula
  `Nat.orderedBell_eq_alternating_sum`, surjection enumeration
  `Nat.orderedBell_eq_sum_card_surjective`, supplementary API for Mathlib's `List.multinomial`,
  and multinomial expansions over `Combinatorics.posCompositions`,
  `Combinatorics.posCompositionsOfLength`, and `Composition`
  (`Nat.orderedBell_eq_sum_posCompositions_multinomial`,
  `Nat.sum_posCompositionsOfLength_multinomial`,
  `Nat.orderedBell_eq_sum_composition_multinomial`,
  `Nat.orderedBell_eq_sum_Icc_composition_multinomial`).
- **$r$-Stirling numbers of the second kind (`Nat.rStirlingSecond`)**: shifted auxiliary array
  `Nat.rStirlingSecondAux` and guarded `Nat.rStirlingSecond` with boundary values, vanishing above
  and below the offset diagonal, Broder's triangular recurrence `Nat.rStirlingSecond_succ_succ`,
  specializations at `r = 0` and `r = 1`, exact enumeration of finite set partitions separating a
  designated subset `t ⊆ s` (`Finpartition.card_filter_card_parts_eq_rStirlingSecond` and
  `Finpartition.card_filter_card_parts_eq_inj_fin`), surjections injective on `t`
  (`Finset.card_filter_surjective_injOn` and `Finset.card_filter_surjective_fin_add`), and the
  alternating binomial sum `Nat.factorial_mul_rStirlingSecond_eq_alternating_sum`.
- **$r$-ordered Bell numbers (`Nat.rOrderedBell`)**: Stirling-weighted definition,
  specializations at `r = 0`, `r = 1`, and `n = 0`, surjection enumeration
  `Nat.rOrderedBell_eq_sum_card_surjective`, positivity and factorial lower bound, concrete
  evaluations, and separation witnesses.

## Main declarations

- `Nat.orderedBell_eq_alternating_sum`, `Nat.orderedBell_eq_sum_card_surjective`,
  `List.multinomial_nil`, `List.multinomial_pos`, `List.multinomial_mul_prod_factorial`,
  `List.multinomial_eq_div`, `List.multinomial_eq_nat_multinomial`,
  `Nat.orderedBell_eq_sum_posCompositions_multinomial`,
  `Nat.sum_posCompositionsOfLength_multinomial`,
  `Nat.orderedBell_eq_sum_range_posCompositionsOfLength_multinomial`,
  `Nat.orderedBell_eq_sum_Icc_posCompositionsOfLength_multinomial`,
  `Nat.orderedBell_eq_sum_composition_multinomial`,
  `Nat.orderedBell_eq_sum_Icc_composition_multinomial`.
- `Nat.rStirlingSecondAux`, `Nat.rStirlingSecond`, `Nat.rStirlingSecond_def`,
  `Nat.rStirlingSecond_add_add`, `Nat.rStirlingSecond_eq_zero_of_lt_left`,
  `Nat.rStirlingSecond_eq_zero_of_lt_right`, `Nat.rStirlingSecond_eq_zero_of_lt`,
  `Nat.rStirlingSecond_self_self`, `Nat.rStirlingSecond_self_of_le`,
  `Nat.rStirlingSecond_self_left_eq_pow`, `Nat.rStirlingSecond_succ_succ`,
  `Nat.rStirlingSecond_zero_left`, `Nat.rStirlingSecond_one_left`.
- `Finpartition.card_filter_card_parts_eq_rStirlingSecond`,
  `Finpartition.card_filter_card_parts_eq_inj_fin`, `Finset.card_filter_surjective_injOn`,
  `Finset.card_filter_surjective_fin_add`,
  `Nat.factorial_mul_rStirlingSecond_eq_alternating_sum`.
- `Nat.rOrderedBell`, `Nat.rOrderedBell_def`, `Nat.rOrderedBell_zero_left`,
  `Nat.rOrderedBell_one_left`, `Nat.rOrderedBell_zero_right`,
  `Nat.rOrderedBell_eq_sum_card_surjective`, `Nat.factorial_add_le_rOrderedBell`,
  `Nat.rOrderedBell_pos`, `Nat.rStirlingSecond_two_four_three`, `Nat.rOrderedBell_two_one`,
  `Nat.rOrderedBell_two_two`, `Nat.exists_rStirling_rOrderedBell_witness`.

## References

* S. Alex Bradt, Jennifer Elder, Pamela E. Harris, Gordon Rojas Kirby, Eva Reutercrona, et al.,
  *Unit interval parking functions and the $r$-Fubini numbers*, arXiv:2401.06937 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Bridges for `Nat.orderedBell` -/

namespace Nat

/-- Alternating binomial sum expansion for `Nat.orderedBell`:
$\mathrm{orderedBell}(n) = \sum_{k=0}^{n} \sum_{j=0}^{k} (-1)^{k - j} \binom{k}{j} j^n$. -/
theorem orderedBell_eq_alternating_sum (n : ℕ) :
    (orderedBell n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n := by
  rw [orderedBell_eq_sum_factorial_mul_stirlingSecond, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ factorial_mul_stirlingSecond_eq_alternating_sum n k

/-- Surjection-count expansion for `Nat.orderedBell`:
$\mathrm{orderedBell}(n) = \sum_{k=0}^{n} \#\{f : \mathrm{Fin}\, n \to \mathrm{Fin}\, k \mid
\mathrm{Surjective}(f)\}$. -/
theorem orderedBell_eq_sum_card_surjective (n : ℕ) :
    orderedBell n =
      ∑ k ∈ Finset.range (n + 1), #{f : Fin n → Fin k | Function.Surjective f} := by
  rw [orderedBell_eq_sum_factorial_mul_stirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.card_filter_surjective, Fintype.card_fin, Fintype.card_fin]

end Nat

namespace List

/-- Empty-list evaluation `List.multinomial [] = 1`. -/
theorem multinomial_nil : ([] : List ℕ).multinomial = 1 := by
  simp [List.multinomial, Finsupp.multinomial_eq]

private lemma sum_univ_getElem (c : List ℕ) : (∑ i : Fin c.length, c[i]) = c.sum := by
  conv_rhs => rw [← List.ofFn_getElem (xs := c), List.sum_ofFn]
  rfl

private lemma prod_univ_factorial_getElem (c : List ℕ) :
    (∏ i : Fin c.length, (c[i]).factorial) = (c.map Nat.factorial).prod := by
  conv_rhs => rw [← List.ofFn_getElem (xs := c), List.map_ofFn, List.prod_ofFn]
  rfl

/-- Positivity of `List.multinomial c`. -/
theorem multinomial_pos (c : List ℕ) : 0 < c.multinomial := by
  rw [List.multinomial, Finsupp.multinomial_eq]
  exact Nat.multinomial_pos _ _

/-- Factorial product specification for `List.multinomial`:
`c.multinomial * (c.map Nat.factorial).prod = c.sum.factorial`. -/
theorem multinomial_mul_prod_factorial (c : List ℕ) :
    c.multinomial * (c.map Nat.factorial).prod = c.sum.factorial := by
  induction c with
  | nil => simp [multinomial_nil]
  | cons a c ih =>
    have hchoose : (a + c.sum).choose a * a.factorial * c.sum.factorial =
        (a + c.sum).factorial := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a c.sum)
    rw [List.multinomial_cons, List.map_cons, List.prod_cons, List.sum_cons]
    calc
      (a + c.sum).choose a * c.multinomial * (a.factorial * (c.map Nat.factorial).prod)
          = (a + c.sum).choose a * a.factorial *
              (c.multinomial * (c.map Nat.factorial).prod) := by ring
      _ = (a + c.sum).choose a * a.factorial * c.sum.factorial := by rw [ih]
      _ = (a + c.sum).factorial := hchoose

/-- Exact division formula `c.multinomial = c.sum.factorial / (c.map Nat.factorial).prod`. -/
theorem multinomial_eq_div (c : List ℕ) :
    c.multinomial = c.sum.factorial / (c.map Nat.factorial).prod := by
  have hpos : 0 < (c.map Nat.factorial).prod := by
    induction c with
    | nil => simp
    | cons a c ih =>
      rw [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (Nat.factorial_pos a) ih
  rw [← multinomial_mul_prod_factorial, Nat.mul_div_cancel _ hpos]

/-- Equivalence between `List.multinomial c` and `Nat.multinomial` indexed by `Fin c.length`. -/
theorem multinomial_eq_nat_multinomial (c : List ℕ) :
    c.multinomial = Nat.multinomial Finset.univ (fun i : Fin c.length ↦ c[i]) := by
  rw [multinomial_eq_div, Nat.multinomial, sum_univ_getElem, prod_univ_factorial_getElem]

end List

namespace Nat

/-- Positive-composition multinomial expansion of `Nat.orderedBell`:
$\mathrm{orderedBell}(n) = \sum_{c \in \mathrm{posCompositions}(n)} \binom{n}{c_1, \dots, c_k}$. -/
theorem orderedBell_eq_sum_posCompositions_multinomial (n : ℕ) :
    orderedBell n = ∑ c ∈ Combinatorics.posCompositions n, c.multinomial := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => simp [List.multinomial_nil]
  | succ m =>
    rw [orderedBell_eq_sum_Icc (m + 1) (Nat.succ_pos m),
      Combinatorics.sum_posCompositions_cons (Nat.succ_pos m)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
    have hlt : m + 1 - j < m + 1 := by omega
    rw [ih (m + 1 - j) hlt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum : c.sum = m + 1 - j := (Combinatorics.mem_posCompositions_iff.1 hc).2
    rw [List.multinomial_cons, hsum, Nat.add_sub_cancel' hjm]

private lemma factorial_succ_mul_stirlingSecond_succ_eq (n k : ℕ) :
    (k + 1).factorial * (n + 1).stirlingSecond (k + 1) =
      ∑ m ∈ Finset.range (n + 1), (n + 1).choose m * (k.factorial * m.stirlingSecond k) := by
  rw [← Int.natCast_inj, factorial_mul_stirlingSecond_eq_alternating_sum, Nat.cast_sum]
  have hcast :
      ∑ m ∈ Finset.range (n + 1),
          (((n + 1).choose m * (k.factorial * m.stirlingSecond k) : ℕ) : ℤ) =
        ∑ m ∈ Finset.range (n + 1),
          ((n + 1).choose m : ℤ) *
            ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.cast_mul, factorial_mul_stirlingSecond_eq_alternating_sum]
  rw [hcast]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (k + 1),
      ∑ m ∈ Finset.range (n + 1),
        ((n + 1).choose m : ℤ) * ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ m) =
        (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * ((i + 1 : ℤ) ^ (n + 1) - (i : ℤ) ^ (n + 1)) := by
    intro i _
    have hpow := add_pow (i : ℤ) (1 : ℤ) (n + 1)
    rw [Finset.sum_range_succ] at hpow
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hpow
    have hsum_i :
        ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℤ) * (i : ℤ) ^ m =
          (i + 1 : ℤ) ^ (n + 1) - (i : ℤ) ^ (n + 1) := by
      have h1 :
          ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℤ) * (i : ℤ) ^ m =
            ∑ m ∈ Finset.range (n + 1), (i : ℤ) ^ m * (1 : ℤ) ^ (n + 1 - m) *
              ((n + 1).choose m : ℤ) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, mul_comm]
      rw [h1]
      linarith
    calc
      ∑ m ∈ Finset.range (n + 1),
          ((n + 1).choose m : ℤ) * ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i : ℤ) ^ m)
          = (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) *
              ∑ m ∈ Finset.range (n + 1), ((n + 1).choose m : ℤ) * (i : ℤ) ^ m := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) *
            ((i + 1 : ℤ) ^ (n + 1) - (i : ℤ) ^ (n + 1)) := by rw [hsum_i]
  rw [Finset.sum_congr rfl hinner]
  have hsplit :
      ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * ((i + 1 : ℤ) ^ (n + 1) - (i : ℤ) ^ (n + 1)) =
        (∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i + 1 : ℤ) ^ (n + 1)) +
          ∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + 1 - i) * (k.choose i : ℤ) * (i : ℤ) ^ (n + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hpow : (-1 : ℤ) ^ (k + 1 - i) = -((-1 : ℤ) ^ (k - i)) := by
      rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ, mul_neg_one]
    rw [hpow]
    ring
  rw [hsplit]
  have hleft :
      ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i + 1 : ℤ) ^ (n + 1) =
        ∑ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ (k + 1 - j) * (if j = 0 then (0 : ℤ) else (k.choose (j - 1) : ℤ)) *
            (j : ℤ) ^ (n + 1) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.succ_sub_succ]
  have hright :
      ∑ i ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k + 1 - i) * (k.choose i : ℤ) * (i : ℤ) ^ (n + 1) =
        ∑ j ∈ Finset.range (k + 2),
          (-1 : ℤ) ^ (k + 1 - j) * (if j = k + 1 then (0 : ℤ) else (k.choose j : ℤ)) *
            (j : ℤ) ^ (n + 1) := by
    symm
    rw [Finset.sum_range_succ]
    simp only [ite_true, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k + 1 := (Finset.mem_range.1 hi).ne
    simp [hne]
  rw [hleft, hright, ← Finset.sum_add_distrib]
  symm
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases j with _ | j
  · simp
  · by_cases hjk : j + 1 = k + 1
    · have hj_eq : j = k := by omega
      subst hj_eq
      simp
    · have hlt : j < k := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hjk, Nat.add_sub_cancel]
      have hch : ((k + 1).choose (j + 1) : ℤ) = (k.choose j : ℤ) + (k.choose (j + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ k j
      rw [hch]
      ring

private lemma posCompositionsOfLength_succ_succ (k n : ℕ) :
    Combinatorics.posCompositionsOfLength (k + 1) (n + 1) =
      (Finset.Icc 1 (n + 1)).biUnion fun j ↦
        (Combinatorics.posCompositionsOfLength k (n + 1 - j)).image (List.cons j) := by
  ext c
  simp only [Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image]
  constructor
  · rintro ⟨hlen, hpos, hsum⟩
    rcases c with _ | ⟨j, L⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
      have hj : 1 ≤ j := hpos j (by simp)
      exact ⟨j, ⟨hj, by omega⟩, L, ⟨hlen, fun x hx ↦ hpos x (by simp [hx]), by omega⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hjn⟩, L, ⟨hLlen, hLpos, hLsum⟩, rfl⟩
    refine ⟨by simp [hLlen], fun x hx ↦ ?_, by simp [hLsum]; omega⟩
    rcases List.mem_cons.1 hx with rfl | hxL
    · exact hj1
    · exact hLpos x hxL

/-- Exact evaluation of `List.multinomial` summed over positive compositions of fixed length `k`
and sum `n`:
$\sum_{c \in \mathrm{posCompositionsOfLength}(k, n)} \binom{n}{c_1, \dots, c_k} = k!\,
\genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem sum_posCompositionsOfLength_multinomial (k n : ℕ) :
    ∑ c ∈ Combinatorics.posCompositionsOfLength k n, c.multinomial =
      k.factorial * n.stirlingSecond k := by
  induction k generalizing n with
  | zero =>
    rw [Combinatorics.posCompositionsOfLength_zero_left]
    cases n with
    | zero => simp [List.multinomial_nil]
    | succ m => simp
  | succ k ih =>
    cases n with
    | zero =>
      rw [Combinatorics.posCompositionsOfLength_zero_right]
      simp
    | succ m =>
      rw [posCompositionsOfLength_succ_succ, Finset.sum_biUnion]
      · have hterm :
            ∑ j ∈ Finset.Icc 1 (m + 1),
                ∑ c ∈ (Combinatorics.posCompositionsOfLength k (m + 1 - j)).image (List.cons j),
                  c.multinomial =
              ∑ j ∈ Finset.Icc 1 (m + 1),
                (m + 1).choose j * (k.factorial * (m + 1 - j).stirlingSecond k) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨_, hjm⟩ := Finset.mem_Icc.1 hj
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          have hcongr :
              ∑ L ∈ Combinatorics.posCompositionsOfLength k (m + 1 - j),
                  (j :: L).multinomial =
                (m + 1).choose j *
                  ∑ L ∈ Combinatorics.posCompositionsOfLength k (m + 1 - j), L.multinomial := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun L hL ↦ ?_
            have hLsum : L.sum = m + 1 - j :=
              (Combinatorics.mem_posCompositionsOfLength_iff.1 hL).2.2
            rw [List.multinomial_cons, hLsum, Nat.add_sub_cancel' hjm]
          rw [hcongr, ih (m + 1 - j)]
        rw [hterm, factorial_succ_mul_stirlingSecond_succ_eq]
        refine Finset.sum_nbij' (fun j ↦ m + 1 - j) (fun i ↦ m + 1 - i) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨_, _⟩ := Finset.mem_Icc.1 hj
          exact Finset.mem_range.2 (by omega)
        · intro i hi
          have hit := Finset.mem_range.1 hi
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro j hj
          obtain ⟨_, _⟩ := Finset.mem_Icc.1 hj
          omega
        · intro i hi
          have hit := Finset.mem_range.1 hi
          omega
        · intro j hj
          obtain ⟨_, hjm⟩ := Finset.mem_Icc.1 hj
          rw [Nat.choose_symm hjm]
      · intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.2 fun c h₁ h₂ ↦ ?_
        rcases Finset.mem_image.1 h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 h₂ with ⟨_, _, h⟩
        exact hne (List.cons.inj h).1.symm

/-- Length-stratified positive-composition multinomial expansion of `Nat.orderedBell`:
$\mathrm{orderedBell}(n) = \sum_{k=0}^{n} \sum_{c \in \mathrm{posCompositionsOfLength}(k, n)}
\binom{n}{c_1, \dots, c_k}$. -/
theorem orderedBell_eq_sum_range_posCompositionsOfLength_multinomial (n : ℕ) :
    orderedBell n =
      ∑ k ∈ Finset.range (n + 1),
        ∑ c ∈ Combinatorics.posCompositionsOfLength k n, c.multinomial := by
  rw [orderedBell_eq_sum_posCompositions_multinomial,
    Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength]

/-- Positive-length (`1 ≤ k ≤ n`) stratified positive-composition multinomial expansion of
`Nat.orderedBell` for `1 ≤ n`. -/
theorem orderedBell_eq_sum_Icc_posCompositionsOfLength_multinomial {n : ℕ} (hn : 1 ≤ n) :
    orderedBell n =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ c ∈ Combinatorics.posCompositionsOfLength k n, c.multinomial := by
  rw [orderedBell_eq_sum_range_posCompositionsOfLength_multinomial,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Combinatorics.posCompositionsOfLength_zero_left,
    ite_eq_right (by omega), Finset.sum_empty, zero_add]
  rfl

/-- Unstratified `Composition n` multinomial expansion of `Nat.orderedBell`. -/
theorem orderedBell_eq_sum_composition_multinomial (n : ℕ) :
    orderedBell n =
      ∑ c : Composition n,
        Nat.multinomial Finset.univ (fun i : Fin c.blocks.length ↦ c.blocks[i]) := by
  rw [orderedBell_eq_sum_posCompositions_multinomial, ← Finset.sum_coe_sort]
  refine (Fintype.sum_equiv (Combinatorics.compositionEquivPosCompositions n) _ _ fun c ↦ ?_).symm
  rw [← List.multinomial_eq_nat_multinomial, Combinatorics.compositionEquivPosCompositions_apply]

/-- Length-stratified (`1 ≤ k ≤ n`) `Composition n` multinomial expansion of `Nat.orderedBell` for
`1 ≤ n`. -/
theorem orderedBell_eq_sum_Icc_composition_multinomial {n : ℕ} (hn : 1 ≤ n) :
    orderedBell n =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = k),
          Nat.multinomial Finset.univ (fun i : Fin c.blocks.length ↦ c.blocks[i]) := by
  rw [orderedBell_eq_sum_composition_multinomial]
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Composition n)), c.length ∈ Finset.Icc 1 n :=
    fun c _ ↦ Finset.mem_Icc.2 ⟨c.length_pos_of_pos hn, c.length_le⟩
  exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm

end Nat

/-! ### 2. `Nat.rStirlingSecond` and Broder recurrence -/

namespace Nat

/-- Shifted $r$-Stirling numbers of the second kind `rStirlingSecondAux r n k`, representing
$\genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$ (partitions of `n + r` elements into `k + r` nonempty
blocks such that the `r` distinguished elements lie in `r` distinct blocks). -/
def rStirlingSecondAux (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => r * rStirlingSecondAux r n 0
  | n + 1, k + 1 => (k + 1 + r) * rStirlingSecondAux r n (k + 1) + rStirlingSecondAux r n k

/-- Base evaluation `Nat.rStirlingSecondAux r 0 0 = 1`. -/
@[simp, grind =]
theorem rStirlingSecondAux_zero_zero (r : ℕ) : rStirlingSecondAux r 0 0 = 1 :=
  rfl

/-- Base evaluation `Nat.rStirlingSecondAux r 0 (k + 1) = 0`. -/
@[simp, grind =]
theorem rStirlingSecondAux_zero_succ (r k : ℕ) : rStirlingSecondAux r 0 (k + 1) = 0 :=
  rfl

/-- Left-column recurrence `Nat.rStirlingSecondAux r (n + 1) 0 = r * rStirlingSecondAux r n 0`. -/
@[simp, grind =]
theorem rStirlingSecondAux_succ_zero (r n : ℕ) :
    rStirlingSecondAux r (n + 1) 0 = r * rStirlingSecondAux r n 0 :=
  rfl

/-- Broder's shifted recurrence for `Nat.rStirlingSecondAux`. -/
theorem rStirlingSecondAux_succ_succ (r n k : ℕ) :
    rStirlingSecondAux r (n + 1) (k + 1) =
      (k + 1 + r) * rStirlingSecondAux r n (k + 1) + rStirlingSecondAux r n k :=
  rfl

/-- Vanishing of `Nat.rStirlingSecondAux r n k` when `n < k`. -/
theorem rStirlingSecondAux_eq_zero_of_lt : ∀ {r n k : ℕ}, n < k → rStirlingSecondAux r n k = 0
  | _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | r, 0, k + 1, _ => rStirlingSecondAux_zero_succ r k
  | r, n + 1, k + 1, h => by
    rw [rStirlingSecondAux_succ_succ, rStirlingSecondAux_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
      rStirlingSecondAux_eq_zero_of_lt (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal evaluation `Nat.rStirlingSecondAux r n n = 1`. -/
@[simp, grind =]
theorem rStirlingSecondAux_self (r n : ℕ) : rStirlingSecondAux r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rStirlingSecondAux_succ_succ, rStirlingSecondAux_eq_zero_of_lt (Nat.lt_succ_self n),
      mul_zero, zero_add, ih]

/-- Left-column closed form `Nat.rStirlingSecondAux r n 0 = r ^ n`. -/
@[simp, grind =]
theorem rStirlingSecondAux_zero_right (r n : ℕ) : rStirlingSecondAux r n 0 = r ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rStirlingSecondAux_succ_zero, ih, pow_succ']

/-- At `r = 0`, `Nat.rStirlingSecondAux 0 n k = n.stirlingSecond k`. -/
@[simp, grind =]
theorem rStirlingSecondAux_zero_left (n k : ℕ) :
    rStirlingSecondAux 0 n k = n.stirlingSecond k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [rStirlingSecondAux_succ_succ, add_zero, ih (k + 1), ih k, stirlingSecond_succ_succ]

/-- At `r = 1`, `Nat.rStirlingSecondAux 1 n k = (n + 1).stirlingSecond (k + 1)`. -/
@[simp, grind =]
theorem rStirlingSecondAux_one_left (n k : ℕ) :
    rStirlingSecondAux 1 n k = (n + 1).stirlingSecond (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [stirlingSecond_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp [stirlingSecond_one_right]
    | succ k =>
      rw [rStirlingSecondAux_succ_succ, ih (k + 1), ih k]
      conv_rhs => rw [stirlingSecond_succ_succ]

/-- Broder's $r$-Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_r$, counting set
partitions of an $n$-element set into $k$ nonempty blocks such that a designated $r$-element subset
lies in $r$ pairwise distinct blocks (and defined to be `0` when `n < r` or `k < r`). -/
def rStirlingSecond (r n k : ℕ) : ℕ :=
  if r ≤ n ∧ r ≤ k then rStirlingSecondAux r (n - r) (k - r) else 0

/-- Definitional unfolding of `Nat.rStirlingSecond`. -/
theorem rStirlingSecond_def (r n k : ℕ) :
    rStirlingSecond r n k =
      if r ≤ n ∧ r ≤ k then rStirlingSecondAux r (n - r) (k - r) else 0 :=
  rfl

/-- Shift reduction `Nat.rStirlingSecond r (n + r) (k + r) = rStirlingSecondAux r n k`. -/
@[simp, grind =]
theorem rStirlingSecond_add_add (r n k : ℕ) :
    rStirlingSecond r (n + r) (k + r) = rStirlingSecondAux r n k := by
  rw [rStirlingSecond_def]
  split_ifs with h
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  · exact absurd ⟨Nat.le_add_left r n, Nat.le_add_left r k⟩ h

/-- Vanishing of `Nat.rStirlingSecond r n k` when `n < r`. -/
theorem rStirlingSecond_eq_zero_of_lt_left {r n k : ℕ} (h : n < r) :
    rStirlingSecond r n k = 0 := by
  rw [rStirlingSecond_def]
  split_ifs with hle
  · exact absurd hle.1 (Nat.not_le_of_gt h)
  · rfl

/-- Vanishing of `Nat.rStirlingSecond r n k` when `k < r`. -/
theorem rStirlingSecond_eq_zero_of_lt_right {r n k : ℕ} (h : k < r) :
    rStirlingSecond r n k = 0 := by
  rw [rStirlingSecond_def]
  split_ifs with hle
  · exact absurd hle.2 (Nat.not_le_of_gt h)
  · rfl

/-- Vanishing of `Nat.rStirlingSecond r n k` above the diagonal (`n < k`). -/
theorem rStirlingSecond_eq_zero_of_lt {r n k : ℕ} (h : n < k) : rStirlingSecond r n k = 0 := by
  rw [rStirlingSecond_def]
  split_ifs with hle
  · exact rStirlingSecondAux_eq_zero_of_lt (by omega)
  · rfl

/-- Base diagonal evaluation `Nat.rStirlingSecond r r r = 1`. -/
@[simp, grind =]
theorem rStirlingSecond_self_self (r : ℕ) : rStirlingSecond r r r = 1 := by
  simpa using rStirlingSecond_add_add r 0 0

/-- Diagonal evaluation `Nat.rStirlingSecond r n n = 1` for `r ≤ n`. -/
theorem rStirlingSecond_self_of_le {r n : ℕ} (hrn : r ≤ n) : rStirlingSecond r n n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
  rw [rStirlingSecond_add_add, rStirlingSecondAux_self]

/-- Left-boundary evaluation `Nat.rStirlingSecond r n r = r ^ (n - r)` for `r ≤ n`. -/
theorem rStirlingSecond_self_left_eq_pow {r n : ℕ} (hrn : r ≤ n) :
    rStirlingSecond r n r = r ^ (n - r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
  rw [Nat.add_sub_cancel, show rStirlingSecond r (m + r) r = rStirlingSecond r (m + r) (0 + r) by
    rw [zero_add], rStirlingSecond_add_add, rStirlingSecondAux_zero_right]

/-- Broder's triangular recurrence for `Nat.rStirlingSecond` whenever `r ≤ n`:
$\genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1}_r = (k + 1) \genfrac{\{}{\}}{0pt}{}{n}{k + 1}_r +
\genfrac{\{}{\}}{0pt}{}{n}{k}_r$. -/
theorem rStirlingSecond_succ_succ {r n k : ℕ} (hrn : r ≤ n) :
    rStirlingSecond r (n + 1) (k + 1) =
      (k + 1) * rStirlingSecond r n (k + 1) + rStirlingSecond r n k := by
  rcases lt_trichotomy (k + 1) r with hkr | hkr | hkr
  · have hk_lt : k < r := by omega
    rw [rStirlingSecond_eq_zero_of_lt_right hkr, rStirlingSecond_eq_zero_of_lt_right hkr,
      rStirlingSecond_eq_zero_of_lt_right hk_lt, mul_zero, add_zero]
  · have hk_lt : k < r := by omega
    rw [hkr, rStirlingSecond_self_left_eq_pow (by omega), rStirlingSecond_self_left_eq_pow hrn,
      rStirlingSecond_eq_zero_of_lt_right hk_lt, add_zero,
      show n + 1 - r = (n - r) + 1 by omega, pow_succ']
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (by omega : r ≤ k)
    rw [hj, show j + r + 1 = (j + 1) + r by omega, show m + r + 1 = (m + 1) + r by omega,
      rStirlingSecond_add_add, rStirlingSecond_add_add, rStirlingSecond_add_add,
      rStirlingSecondAux_succ_succ]

/-- At `r = 0`, `Nat.rStirlingSecond 0 n k` equals the ordinary Stirling number
`n.stirlingSecond k`. -/
@[simp, grind =]
theorem rStirlingSecond_zero_left (n k : ℕ) : rStirlingSecond 0 n k = n.stirlingSecond k := by
  simpa using rStirlingSecond_add_add 0 n k

/-- At `r = 1` with `1 ≤ n` and `1 ≤ k`, `Nat.rStirlingSecond 1 n k` coincides with the ordinary
Stirling number `n.stirlingSecond k`. -/
theorem rStirlingSecond_one_left {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    rStirlingSecond 1 n k = n.stirlingSecond k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [rStirlingSecond_add_add, rStirlingSecondAux_one_left]

end Nat

/-! ### 3. Combinatorial `Finpartition`, surjection, and alternating-sum identities -/

namespace Finpartition

section RStirlingFinpartition

variable {α : Type*} [DecidableEq α]

@[simps]
private def adjoinElemR {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) (C : Finset α)
    (hC : C ∈ Q.parts) : Finpartition (insert a s) where
  parts := insert (insert a C) (Q.parts.erase C)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨Q.disjoint.subset (Finset.coe_subset.2 (Finset.erase_subset C Q.parts)), fun D hD _ ↦
      ?_⟩
    obtain ⟨hDC, hDQ⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hD)
    exact Finset.disjoint_insert_left.2 ⟨fun ha' ↦ ha (Q.le hDQ ha'), Q.disjoint hC hDQ hDC.symm⟩
  sup_parts := calc
    (insert (insert a C) (Q.parts.erase C)).sup id
        = insert a C ⊔ (Q.parts.erase C).sup id := Finset.sup_insert
    _ = insert a (C ⊔ (Q.parts.erase C).sup id) := Finset.insert_union a C _
    _ = insert a ((insert C (Q.parts.erase C)).sup id) := by rw [Finset.sup_insert]; rfl
    _ = insert a s := by rw [Finset.insert_erase hC, Q.sup_parts]
  bot_notMem := by
    rw [Finset.mem_insert]; rintro (h | h)
    exacts [(Finset.insert_nonempty a C).ne_empty h.symm, Q.bot_notMem (Finset.mem_of_mem_erase h)]

private lemma card_parts_adjoinElemR {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) : #(adjoinElemR ha Q C hC).parts = #Q.parts := by
  have hnotMem : insert a C ∉ Q.parts.erase C := fun h ↦
    ha (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a C))
  rw [adjoinElemR_parts, Finset.card_insert_of_notMem hnotMem, Finset.card_erase_add_one hC]

private lemma part_adjoinElemR_self {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) : (adjoinElemR ha Q C hC).part a = insert a C :=
  part_eq_of_mem _ (by rw [adjoinElemR_parts]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self a C)

private lemma part_adjoinElemR_of_mem {s : Finset α} {a x : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) (hx : x ∈ s) :
    (adjoinElemR ha Q C hC).part x = if x ∈ C then insert a C else Q.part x := by
  split_ifs with hxC
  · refine part_eq_of_mem (adjoinElemR ha Q C hC) ?_ (Finset.mem_insert_of_mem hxC)
    rw [adjoinElemR_parts]
    exact Finset.mem_insert_self _ _
  · have hne : Q.part x ≠ C := fun heq ↦ hxC (heq ▸ Q.mem_part hx)
    refine part_eq_of_mem (adjoinElemR ha Q C hC) ?_ (Q.mem_part hx)
    rw [adjoinElemR_parts]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, Q.part_mem.2 hx⟩)

private lemma restrict_adjoinElemR {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    (adjoinElemR ha Q C hC).restrict (Finset.subset_insert a s) = Q := by
  refine ext_of_part fun x hx ↦ ?_
  rw [part_restrict _ _ hx, part_adjoinElemR_of_mem ha Q C hC hx]
  split_ifs with hxC
  · rw [Finset.insert_inter_of_notMem ha, Finset.inter_eq_left.2 (Q.le hC),
      Q.part_eq_of_mem hC hxC]
  · exact Finset.inter_eq_left.2 (Q.part_subset x)

private lemma parts_restrict_subset_insertR {s : Finset α} {a : α}
    (P : Finpartition (insert a s)) (hPne : P.part a ≠ {a}) :
    (P.restrict (Finset.subset_insert a s)).parts =
      insert (P.part a ∩ s) (P.parts.erase (P.part a)) := by
  have ha_part : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s)
  have hPa_mem : P.part a ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self a s)
  have hC_ne : P.part a ∩ s ≠ ∅ := fun hC0 ↦ hPne <| Finset.ext fun x ↦ by
    simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ (Finset.mem_insert.1 (P.part_subset a hx)).resolve_right fun hxs ↦
      Finset.notMem_empty x (hC0 ▸ Finset.mem_inter.2 ⟨hx, hxs⟩), fun hxa ↦ hxa ▸ ha_part⟩
  have hsubD : ∀ {D : Finset α}, D ∈ P.parts → D ≠ P.part a → D ⊆ s := fun hD hDne x hx ↦
    (Finset.mem_insert.1 (P.le hD hx)).resolve_left fun hxa ↦
      hDne (P.eq_of_mem_parts hD hPa_mem (hxa ▸ hx) ha_part)
  ext B
  simp only [parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty,
    Finset.mem_insert]
  refine ⟨fun ⟨_, D, hD, hDB⟩ ↦ ?_, fun hB ↦ ?_⟩
  · subst hDB; rcases eq_or_ne D (P.part a) with rfl | hDne
    · exact Or.inl rfl
    · change D ∩ s = P.part a ∩ s ∨ D ∩ s ≠ P.part a ∧ D ∩ s ∈ P.parts
      rw [Finset.inter_eq_left.2 (hsubD hD hDne)]; exact Or.inr ⟨hDne, hD⟩
  · rcases hB with rfl | ⟨hBne, hB⟩
    exacts [⟨hC_ne, P.part a, hPa_mem, rfl⟩,
      ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hsubD hB hBne)⟩]

private lemma injOn_part_restrict_iff {s t : Finset α} {a : α} (hts : t ⊆ s)
    (P : Finpartition (insert a s)) :
    (t : Set α).InjOn (P.restrict (Finset.subset_insert a s)).part ↔ (t : Set α).InjOn P.part := by
  constructor
  · intro hQ x hx y hy hxy
    apply hQ hx hy
    rw [part_restrict _ _ (hts hx), part_restrict _ _ (hts hy), hxy]
  · intro hP x hx y hy hxy
    have hxs : x ∈ s := hts hx
    have hys : y ∈ s := hts hy
    have hQx : x ∈ (P.restrict (Finset.subset_insert a s)).part x :=
      (P.restrict (Finset.subset_insert a s)).mem_part hxs
    have hQy : x ∈ P.part y ∩ s := by
      rw [← part_restrict P (Finset.subset_insert a s) hys, ← hxy]
      exact hQx
    have hxPy : x ∈ P.part y := (Finset.mem_inter.1 hQy).1
    have hPeq : P.part x = P.part y :=
      (P.mem_part_iff_part_eq_part (Finset.mem_insert_of_mem hxs)
        (Finset.mem_insert_of_mem hys)).1 hxPy
    exact hP hx hy hPeq

private lemma injOn_part_bot {t : Finset α} : (t : Set α).InjOn (⊥ : Finpartition t).part := by
  intro x hx y hy hxy
  rw [part_bot hx, part_bot hy, Finset.singleton_inj] at hxy
  exact hxy

private lemma eq_bot_of_injOn_part {t : Finset α} {P : Finpartition t}
    (hP : (t : Set α).InjOn P.part) : P = ⊥ := by
  refine ext_of_part fun x hx ↦ ?_
  rw [part_bot hx]
  refine Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hyt : y ∈ t := P.part_subset x hy
    have heq : P.part y = P.part x := (P.mem_part_iff_part_eq_part hyt hx).1 hy
    rw [Finset.mem_singleton]
    exact hP hyt hx heq
  · rw [Finset.mem_singleton.1 hy]
    exact P.mem_part hx

private lemma card_filter_congr_set {s₁ s₂ t : Finset α} (hs : s₁ = s₂) (k : ℕ) :
    @Finset.card (Finpartition s₁)
        (Finset.univ.filter
          (@fun P ↦ #P.parts = k ∧ (t : Set α).InjOn P.part)) =
      @Finset.card (Finpartition s₂)
        (Finset.univ.filter
          (@fun P ↦ #P.parts = k ∧ (t : Set α).InjOn P.part)) := by
  subst hs
  rfl

private lemma parts_restrict_insert_of_singleton_mem {s : Finset α} {a : α} (ha : a ∉ s)
    {P : Finpartition (insert a s)} (hPa : {a} ∈ P.parts) :
    (P.restrict (Finset.subset_insert a s)).parts = P.parts.erase {a} := by
  have hs_erase :
      (⟨(insert a s).erase a, Finset.erase_subset a _⟩ : {t : Finset α // t ⊆ insert a s}) =
        ⟨s, Finset.subset_insert a s⟩ :=
    Subtype.ext (Finset.erase_insert ha)
  have h1 := congrArg (fun t : {t : Finset α // t ⊆ insert a s} ↦
      (P.restrict t.property).parts) hs_erase
  exact h1.symm.trans (parts_restrict_erase_of_singleton_mem hPa)

private lemma card_filter_card_parts_insert_sing {s' t : Finset α} {a : α} (ha : a ∉ s')
    (hts' : t ⊆ s') (k : ℕ)
    (hk0 : #{P : Finpartition s' | #P.parts = k ∧ (t : Set α).InjOn P.part} =
      Nat.rStirlingSecond #t #s' k) :
    #{P ∈ Finset.univ.filter (fun P : Finpartition (insert a s') ↦
        #P.parts = k + 1 ∧ (t : Set α).InjOn P.part) | P.part a = {a}} =
      Nat.rStirlingSecond #t #s' k := by
  classical
  rw [← hk0]
  refine Finset.card_bij (fun P _ ↦ P.restrict (Finset.subset_insert a s')) ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨hPF, hPa⟩ := hP
    rw [Finset.mem_filter] at hPF
    obtain ⟨_, _, hPinj⟩ := hPF
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, (injOn_part_restrict_iff hts' P).2 hPinj⟩
    have hPa_mem : {a} ∈ P.parts := hPa ▸ P.part_mem.2 (Finset.mem_insert_self a s')
    rw [parts_restrict_insert_of_singleton_mem ha hPa_mem]
    have h1 := Finset.card_erase_add_one hPa_mem
    omega
  · intro P₁ hP₁ P₂ hP₂ hEq
    have hPa₁ : P₁.part a = {a} := (Finset.mem_filter.1 hP₁).2
    have hPa₂ : P₂.part a = {a} := (Finset.mem_filter.1 hP₂).2
    have hPa₁_mem : {a} ∈ P₁.parts := hPa₁ ▸ P₁.part_mem.2 (Finset.mem_insert_self a s')
    have hPa₂_mem : {a} ∈ P₂.parts := hPa₂ ▸ P₂.part_mem.2 (Finset.mem_insert_self a s')
    have hp₁ := parts_restrict_insert_of_singleton_mem ha hPa₁_mem
    have hp₂ := parts_restrict_insert_of_singleton_mem ha hPa₂_mem
    have hparts_eq : P₁.parts.erase {a} = P₂.parts.erase {a} := by
      rw [← hp₁, ← hp₂, hEq]
    exact Finpartition.ext (by
      rw [← Finset.insert_erase hPa₁_mem, ← Finset.insert_erase hPa₂_mem, hparts_eq])
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    obtain ⟨_, hQcard, hQinj⟩ := hQ
    have hunion : s' ⊔ {a} = insert a s' := by
      ext x; simp [Finset.mem_insert]
    let P : Finpartition (insert a s') :=
      Q.extend (Finset.singleton_nonempty a).ne_empty (Finset.disjoint_singleton_right.2 ha) hunion
    have hPa : P.part a = {a} :=
      part_eq_of_mem _ (by simp [P, extend_parts]) (Finset.mem_singleton_self a)
    have hPcard : #P.parts = k + 1 := by
      rw [card_extend, hQcard]
    have hrestrict : P.restrict (Finset.subset_insert a s') = Q :=
      restrict_extend Q _ (Finset.disjoint_singleton_right.2 ha) hunion
    have hPinj : (t : Set α).InjOn P.part :=
      (injOn_part_restrict_iff hts' P).1 (hrestrict ▸ hQinj)
    exact ⟨P, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hPcard, hPinj⟩,
      hPa⟩, hrestrict⟩

private lemma card_filter_card_parts_insert_nonsing {s' t : Finset α} {a : α} (ha : a ∉ s')
    (hts' : t ⊆ s') (k : ℕ)
    (hk1 : #{P : Finpartition s' | #P.parts = k + 1 ∧ (t : Set α).InjOn P.part} =
      Nat.rStirlingSecond #t #s' (k + 1)) :
    #{P ∈ Finset.univ.filter (fun P : Finpartition (insert a s') ↦
        #P.parts = k + 1 ∧ (t : Set α).InjOn P.part) | ¬P.part a = {a}} =
      (k + 1) * Nat.rStirlingSecond #t #s' (k + 1) := by
  classical
  let S₀ : Finset (Finpartition s') :=
    Finset.univ.filter fun Q ↦ #Q.parts = k + 1 ∧ (t : Set α).InjOn Q.part
  have hsigma_card :
      #(S₀.sigma fun Q ↦ Q.parts) = (k + 1) * Nat.rStirlingSecond #t #s' (k + 1) := by
    rw [Finset.card_sigma,
      Finset.sum_congr rfl (fun Q hQ ↦ (Finset.mem_filter.1 hQ).2.1), Finset.sum_const,
      smul_eq_mul, hk1, mul_comm]
  rw [← hsigma_card]
  symm
  refine Finset.card_bij
    (fun p hp ↦ adjoinElemR ha p.1 p.2 (Finset.mem_sigma.1 hp).2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.1 hp
    obtain ⟨_, hQcard, hQinj⟩ := Finset.mem_filter.1 hp1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hPinj : (t : Set α).InjOn (adjoinElemR ha p.1 p.2 hp2).part :=
      (injOn_part_restrict_iff hts' _).1
        (by simpa only [restrict_adjoinElemR ha p.1 p.2 hp2] using hQinj)
    refine ⟨⟨(card_parts_adjoinElemR ha p.1 p.2 hp2).trans hQcard, hPinj⟩, ?_⟩
    rw [part_adjoinElemR_self ha p.1 p.2 hp2]
    obtain ⟨x, hxC⟩ := p.1.nonempty_of_mem_parts hp2
    exact fun heq ↦ ha (Finset.mem_singleton.1 (heq ▸ Finset.mem_insert_of_mem hxC) ▸
      p.1.le hp2 hxC)
  · intro p₁ hp₁ p₂ hp₂ hEq
    obtain ⟨_, hc₁⟩ := Finset.mem_sigma.1 hp₁
    obtain ⟨_, hc₂⟩ := Finset.mem_sigma.1 hp₂
    have hQ : p₁.1 = p₂.1 := (restrict_adjoinElemR ha p₁.1 p₁.2 hc₁).symm.trans
      ((congrArg (fun P ↦ P.restrict (Finset.subset_insert a s')) hEq).trans
        (restrict_adjoinElemR ha p₂.1 p₂.2 hc₂))
    have hC : p₁.2 = p₂.2 := by
      have hp_part := congrArg (fun P ↦ (P.part a).erase a) hEq
      have ha₁ : a ∉ p₁.2 := fun h ↦ ha (p₁.1.le hc₁ h)
      have ha₂ : a ∉ p₂.2 := fun h ↦ ha (p₂.1.le hc₂ h)
      simpa [part_adjoinElemR_self, Finset.erase_insert ha₁, Finset.erase_insert ha₂]
        using hp_part
    exact Sigma.ext hQ (heq_of_eq hC)
  · intro P hP
    have hPF := (Finset.mem_filter.1 hP).1
    have hPcard : #P.parts = k + 1 := (Finset.mem_filter.1 hPF).2.1
    have hPinj : (t : Set α).InjOn P.part := (Finset.mem_filter.1 hPF).2.2
    have hPne : P.part a ≠ {a} := (Finset.mem_filter.1 hP).2
    let Q := P.restrict (Finset.subset_insert a s')
    let C := P.part a ∩ s'
    have ha_part : a ∈ P.part a := P.mem_part (Finset.mem_insert_self a s')
    have hPa_mem : P.part a ∈ P.parts := P.part_mem.2 (Finset.mem_insert_self a s')
    have hC_ins : insert a C = P.part a := Finset.ext fun x ↦ by
      simp only [C, Finset.mem_insert, Finset.mem_inter]
      exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [ha_part, hx],
        fun hx ↦ (Finset.mem_insert.1 (P.part_subset a hx)).imp id fun hxs ↦ ⟨hx, hxs⟩⟩
    have hQ_parts : Q.parts = insert C (P.parts.erase (P.part a)) :=
      parts_restrict_subset_insertR P hPne
    have hC_mem : C ∈ Q.parts := hQ_parts ▸ Finset.mem_insert_self C _
    have hC_notMem : C ∉ P.parts.erase (P.part a) := fun hCm ↦ by
      obtain ⟨hC_ne_Pa, hC_in_P⟩ := Finset.mem_erase.1 hCm
      obtain ⟨x, hxC⟩ := Q.nonempty_of_mem_parts hC_mem
      exact hC_ne_Pa (P.eq_of_mem_parts hC_in_P hPa_mem hxC (Finset.inter_subset_left hxC))
    have hQcard : #Q.parts = k + 1 := by
      rw [hQ_parts, Finset.card_insert_of_notMem hC_notMem,
        Finset.card_erase_add_one hPa_mem, hPcard]
    have hQinj : (t : Set α).InjOn Q.part := (injOn_part_restrict_iff hts' P).2 hPinj
    exact ⟨⟨Q, C⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hQcard, hQinj⟩,
      hC_mem⟩, Finpartition.ext <| by
        rw [adjoinElemR_parts, hC_ins, hQ_parts, Finset.erase_insert hC_notMem,
          Finset.insert_erase hPa_mem]⟩

private lemma card_filter_card_parts_eq_rStirlingSecond_aux :
    ∀ (m : ℕ) (s t : Finset α), t ⊆ s → #(s \ t) = m → ∀ (k : ℕ),
      #{P : Finpartition s | #P.parts = k ∧ (t : Set α).InjOn P.part} =
        Nat.rStirlingSecond #t #s k := by
  classical
  intro m
  induction m with
  | zero =>
    intro s t hts hm k
    have hst : s ⊆ t := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hm)
    obtain rfl : s = t := Finset.Subset.antisymm hst hts
    by_cases hk : k = #s
    · subst hk
      have hset :
          Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = #s ∧ (s : Set α).InjOn P.part) =
            {⊥} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ eq_bot_of_injOn_part h.2, fun h ↦ h ▸ ⟨card_bot s, injOn_part_bot⟩⟩
      rw [hset, Finset.card_singleton, Nat.rStirlingSecond_self_self]
    · have hset :
          Finset.univ.filter (fun P : Finpartition s ↦ #P.parts = k ∧ (s : Set α).InjOn P.part) =
            ∅ := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hcard, hinj⟩
        obtain rfl := eq_bot_of_injOn_part hinj
        exact hk (hcard.symm.trans (card_bot s))
      rw [hset, Finset.card_empty]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact (Nat.rStirlingSecond_eq_zero_of_lt_right hlt).symm
      · exact (Nat.rStirlingSecond_eq_zero_of_lt hgt).symm
  | succ m ih =>
    intro s t hts hm k
    obtain ⟨a, ha_diff⟩ := Finset.card_pos.1 (by omega : 0 < #(s \ t))
    obtain ⟨has, hat⟩ := Finset.mem_sdiff.1 ha_diff
    set s' := s.erase a
    have ha : a ∉ s' := Finset.notMem_erase a s
    have hts' : t ⊆ s' := fun x hx ↦
      Finset.mem_erase.2 ⟨fun hxa ↦ hat (hxa ▸ hx), hts hx⟩
    have hs'_diff : s' \ t = (s \ t).erase a := by
      ext x
      simp only [s', Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hm' : #(s' \ t) = m := by
      have h1 := Finset.card_erase_add_one ha_diff
      rw [hs'_diff]
      omega
    have hcard_s : #s = #s' + 1 := (Finset.card_erase_add_one has).symm
    have hs_eq : s = insert a s' := (Finset.insert_erase has).symm
    rw [hcard_s]
    cases k with
    | zero =>
      have hemp :
          Finset.univ.filter
              (fun P : Finpartition s ↦ #P.parts = 0 ∧ (t : Set α).InjOn P.part) =
            ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro P _ hP
        have hsne : s ≠ ∅ := Finset.ne_empty_of_mem has
        exact (P.parts_nonempty hsne).ne_empty (Finset.card_eq_zero.1 hP.1)
      rw [hemp, Finset.card_empty]
      rcases Nat.eq_zero_or_pos #t with ht0 | htpos
      · rw [ht0, Nat.rStirlingSecond_zero_left, Nat.stirlingSecond_succ_zero]
      · exact (Nat.rStirlingSecond_eq_zero_of_lt_right htpos).symm
    | succ k =>
      rw [card_filter_congr_set hs_eq (k + 1),
        Nat.rStirlingSecond_succ_succ (Finset.card_le_card hts'),
        ← Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun P : Finpartition (insert a s') ↦
            #P.parts = k + 1 ∧ (t : Set α).InjOn P.part) (fun P ↦ P.part a = {a}),
        card_filter_card_parts_insert_sing ha hts' k (ih s' t hts' hm' k),
        card_filter_card_parts_insert_nonsing ha hts' k (ih s' t hts' hm' (k + 1)), add_comm]

end RStirlingFinpartition

private lemma injective_fin_iff_injOn {γ : Type*} (r n : ℕ) (g : Fin (n + r) → γ) :
    Function.Injective (fun i : Fin r ↦ g ⟨i.val, by omega⟩) ↔
      ((Finset.univ.map (Fin.castLEEmb (Nat.le_add_left r n)) : Finset (Fin (n + r))) :
        Set (Fin (n + r))).InjOn g := by
  let emb : Fin r ↪ Fin (n + r) := Fin.castLEEmb (Nat.le_add_left r n)
  constructor
  · intro hinj x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨i, _, rfl⟩
    rcases hy with ⟨j, _, rfl⟩
    have hfin : (⟨i.val, by omega⟩ : Fin (n + r)) = emb i := rfl
    have hfin' : (⟨j.val, by omega⟩ : Fin (n + r)) = emb j := rfl
    rw [← hfin, ← hfin'] at hxy
    exact congrArg emb (hinj hxy)
  · intro hinj i j hxy
    have hi : (emb i : Fin (n + r)) ∈
        ((Finset.univ.map emb : Finset (Fin (n + r))) : Set (Fin (n + r))) :=
      Finset.mem_coe.2 (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)
    have hj : (emb j : Fin (n + r)) ∈
        ((Finset.univ.map emb : Finset (Fin (n + r))) : Set (Fin (n + r))) :=
      Finset.mem_coe.2 (Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩)
    exact emb.injective (hinj hi hj hxy)

/-- **Combinatorial set-partition enumeration for $r$-Stirling numbers**: for any finite sets
`t ⊆ s`, the number of finite set partitions of `s` into `k` nonempty blocks for which the
elements of `t` lie in pairwise distinct blocks equals `Nat.rStirlingSecond #t #s k`. -/
theorem card_filter_card_parts_eq_rStirlingSecond {α : Type*} [DecidableEq α]
    (s t : Finset α) (hts : t ⊆ s) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k ∧ (t : Set α).InjOn P.part} =
      Nat.rStirlingSecond #t #s k := by
  classical
  convert card_filter_card_parts_eq_rStirlingSecond_aux #(s \ t) s t hts rfl k

/-- Specialization of `Finpartition.card_filter_card_parts_eq_rStirlingSecond` to `Fin (n + r)`,
where the first `r` elements `0, ..., r - 1` lie in pairwise distinct blocks. -/
theorem card_filter_card_parts_eq_inj_fin (r n k : ℕ) :
    #{P : Finpartition (Finset.univ : Finset (Fin (n + r))) |
        #P.parts = k ∧ Function.Injective (fun i : Fin r ↦ P.part ⟨i.val, by omega⟩)} =
      Nat.rStirlingSecond r (n + r) k := by
  classical
  let t : Finset (Fin (n + r)) := Finset.univ.map (Fin.castLEEmb (Nat.le_add_left r n))
  have hfilt :
      (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin (n + r))) ↦
          #P.parts = k ∧ Function.Injective (fun i : Fin r ↦ P.part ⟨i.val, by omega⟩)) =
        Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin (n + r))) ↦
          #P.parts = k ∧ (t : Set (Fin (n + r))).InjOn P.part := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, injective_fin_iff_injOn, t]
  rw [hfilt, card_filter_card_parts_eq_rStirlingSecond Finset.univ t (Finset.subset_univ t) k]
  simp [t]

end Finpartition

namespace Finset

@[simps]
private def fiberFinpartitionR {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Surjective f) : Finpartition (Finset.univ : Finset α) where
  parts := Finset.univ.image fun b : β ↦ Finset.univ.filter (fun x ↦ f x = b)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun C₁ hC₁ C₂ hC₂ hne ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      hne (by rw [((Finset.mem_filter.1 hx₁).2).symm.trans (Finset.mem_filter.1 hx₂).2])
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ,
      Finset.mem_filter, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨f x, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨b, -, hemp⟩; obtain ⟨x, rfl⟩ := hf b
    exact Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ x, (rfl : f x = f x)⟩) hemp

private noncomputable def surjectiveInjOnEquivSigmaFinpartition {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (t : Finset α) :
    (Σ P : {P : Finpartition (Finset.univ : Finset α) //
        #P.parts = Fintype.card β ∧ (t : Set α).InjOn P.part},
      (P.val.parts ≃ β)) ≃ {f : α → β // Function.Surjective f ∧ (t : Set α).InjOn f} := by
  refine Equiv.ofBijective (fun p ↦
    ⟨fun x ↦ p.2 ⟨p.1.val.part x, p.1.val.part_mem.2 (Finset.mem_univ x)⟩,
      fun b ↦ ?_, fun x hx y hy hxy ↦ ?_⟩) ⟨?_, ?_⟩
  · let C := p.2.symm b
    obtain ⟨x, hx⟩ := p.1.val.nonempty_of_mem_parts C.property
    refine ⟨x, ?_⟩
    dsimp only
    have hpart : (⟨p.1.val.part x, p.1.val.part_mem.2 (Finset.mem_univ x)⟩ : p.1.val.parts) = C :=
      Subtype.ext (p.1.val.part_eq_of_mem C.property hx)
    rw [hpart, Equiv.apply_symm_apply]
  · exact p.1.property.2 hx hy (congrArg Subtype.val (p.2.injective hxy))
  · rintro ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ hEq
    have hfeq := congrFun (congrArg Subtype.val hEq)
    have hP : p₁ = p₂ := Subtype.ext <| Finpartition.ext_of_part fun a _ ↦ Finset.ext fun y ↦ by
      rw [p₁.val.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ a),
        p₂.val.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ a)]
      exact ⟨fun hp ↦ congrArg Subtype.val <| e₂.injective <|
          (hfeq y).symm.trans ((congrArg e₁ (Subtype.ext hp)).trans (hfeq a)),
        fun hp ↦ congrArg Subtype.val <| e₁.injective <|
          (hfeq y).trans ((congrArg e₂ (Subtype.ext hp)).trans (hfeq a).symm)⟩
    subst hP
    refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun C ↦ ?_))
    obtain ⟨x, hx⟩ := p₁.val.nonempty_of_mem_parts C.property
    have hC : (⟨p₁.val.part x, p₁.val.part_mem.2 (Finset.mem_univ x)⟩ : p₁.val.parts) = C :=
      Subtype.ext (p₁.val.part_eq_of_mem C.property hx)
    simpa [hC] using hfeq x
  · rintro ⟨f, hf, hinj_t⟩
    let P := fiberFinpartitionR f hf
    let fib : β → Finset α := fun b ↦ Finset.univ.filter (fun x ↦ f x = b)
    have hinj : Function.Injective fib := fun b₁ b₂ h ↦ by
      obtain ⟨x, rfl⟩ := hf b₁
      have hx : x ∈ fib b₂ := h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩
      exact (Finset.mem_filter.1 hx).2
    have hPcard : #P.parts = Fintype.card β := by
      rw [fiberFinpartitionR_parts, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hPinj : (t : Set α).InjOn P.part := by
      intro x hx y hy hxy
      have hxP : x ∈ P.part y := by
        rw [← hxy]
        exact P.mem_part (Finset.mem_univ x)
      have hmem : fib (f y) ∈ P.parts := by
        rw [fiberFinpartitionR_parts]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (f y))
      have hPy : P.part y = fib (f y) :=
        P.part_eq_of_mem hmem (Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩)
      rw [hPy] at hxP
      exact hinj_t hx hy (Finset.mem_filter.1 hxP).2
    let g : β → P.parts := fun b ↦
      ⟨fib b, by rw [fiberFinpartitionR_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    have hg_bij : Function.Bijective g := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨C, hC⟩ ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (fiberFinpartitionR_parts f hf ▸ hC)
        exact ⟨b, rfl⟩⟩
    refine ⟨⟨⟨P, hPcard, hPinj⟩, (Equiv.ofBijective g hg_bij).symm⟩,
      Subtype.ext (funext fun x ↦ ?_)⟩
    have hpart : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = g (f x) :=
      Subtype.ext (P.part_eq_of_mem (g (f x)).property
          (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩))
    dsimp only
    rw [hpart]
    exact (Equiv.ofBijective g hg_bij).symm_apply_apply (f x)

/-- **Surjection enumeration with injective restriction on `t`**: the number of surjective maps
`f : α → β` that are injective on `t : Finset α` equals
`(Fintype.card β).factorial * Nat.rStirlingSecond #t (Fintype.card α) (Fintype.card β)`. -/
theorem card_filter_surjective_injOn {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (t : Finset α) :
    #{f : α → β | Function.Surjective f ∧ (t : Set α).InjOn f} =
      (Fintype.card β).factorial * Nat.rStirlingSecond #t (Fintype.card α) (Fintype.card β) := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_congr (surjectiveInjOnEquivSigmaFinpartition t),
    Fintype.card_sigma]
  have hfib :
      ∀ P : {P : Finpartition (Finset.univ : Finset α) //
          #P.parts = Fintype.card β ∧ (t : Set α).InjOn P.part},
        Fintype.card (P.val.parts ≃ β) = (Fintype.card β).factorial := fun P ↦ by
    have hcard : Fintype.card P.val.parts = Fintype.card β :=
        (Fintype.card_coe P.val.parts).trans P.property.1
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), hcard]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype,
    Finpartition.card_filter_card_parts_eq_rStirlingSecond Finset.univ t (Finset.subset_univ t),
    Finset.card_univ, mul_comm]

/-- Specialization of `Finset.card_filter_surjective_injOn` to surjections
`Fin (n + r) → Fin (k + r)` injective on the first `r` coordinates. -/
theorem card_filter_surjective_fin_add (r n k : ℕ) :
    #{f : Fin (n + r) → Fin (k + r) |
        Function.Surjective f ∧ Function.Injective (fun i : Fin r ↦ f ⟨i.val, by omega⟩)} =
      (k + r).factorial * Nat.rStirlingSecond r (n + r) (k + r) := by
  classical
  let t : Finset (Fin (n + r)) := Finset.univ.map (Fin.castLEEmb (Nat.le_add_left r n))
  have hfilt :
      (Finset.univ.filter fun f : Fin (n + r) → Fin (k + r) ↦
          Function.Surjective f ∧ Function.Injective (fun i : Fin r ↦ f ⟨i.val, by omega⟩)) =
        Finset.univ.filter fun f : Fin (n + r) → Fin (k + r) ↦
          Function.Surjective f ∧ (t : Set (Fin (n + r))).InjOn f := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finpartition.injective_fin_iff_injOn, t]
  rw [hfilt, card_filter_surjective_injOn t]
  simp [t]

end Finset

namespace Nat

private lemma sub_mul_choose_succ_eq {k i : ℕ} (hik : i ≤ k) :
    (k + 1 - i) * (k + 1).choose i = (k + 1) * k.choose i := by
  have hpos : 0 < i.factorial * (k - i).factorial :=
    Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (k - i))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (k + 1 - i) * (k + 1).choose i * (i.factorial * (k - i).factorial)
        = (k + 1).choose i * i.factorial * ((k + 1 - i) * (k - i).factorial) := by ring
    _ = (k + 1).choose i * i.factorial * (k + 1 - i).factorial := by
          rw [show k + 1 - i = (k - i) + 1 by omega, Nat.factorial_succ]
    _ = (k + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    _ = (k + 1) * k.factorial := Nat.factorial_succ k
    _ = (k + 1) * (k.choose i * i.factorial * (k - i).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial hik]
    _ = (k + 1) * k.choose i * (i.factorial * (k - i).factorial) := by ring

private lemma factorial_mul_rStirlingSecondAux_eq_alternating_sum (r n k : ℕ) :
    ((k.factorial * rStirlingSecondAux r n k : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * ((i + r : ℕ) : ℤ) ^ n := by
  induction n generalizing k with
  | zero =>
    have hbin := add_pow (1 : ℤ) (-1 : ℤ) k
    have hsum :
        ∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * ((i + r : ℕ) : ℤ) ^ 0 =
          (1 + (-1 : ℤ)) ^ k := by
      rw [hbin]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_zero, mul_one, one_pow, one_mul, mul_comm]
    rw [hsum]
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      simp
      ring
    | succ k =>
      have hrec_nat :
          (k + 1).factorial * rStirlingSecondAux r (n + 1) (k + 1) =
            (k + 1 + r) * ((k + 1).factorial * rStirlingSecondAux r n (k + 1)) +
              (k + 1) * (k.factorial * rStirlingSecondAux r n k) := by
        rw [rStirlingSecondAux_succ_succ, mul_add]
        congr 1
        · ring
        · rw [Nat.factorial_succ k]
          ring
      have hrec :
          (((k + 1).factorial * rStirlingSecondAux r (n + 1) (k + 1) : ℕ) : ℤ) =
            ((k + 1 + r : ℕ) : ℤ) *
                (((k + 1).factorial * rStirlingSecondAux r n (k + 1) : ℕ) : ℤ) +
              ((k + 1 : ℕ) : ℤ) * ((k.factorial * rStirlingSecondAux r n k : ℕ) : ℤ) := by
        exact_mod_cast hrec_nat
      rw [hrec, ih (k + 1), ih k, Finset.mul_sum, Finset.mul_sum]
      have hrhs :
          ∑ i ∈ Finset.range (k + 2),
              (-1 : ℤ) ^ (k + 1 - i) * ((k + 1).choose i : ℤ) * ((i + r : ℕ) : ℤ) ^ (n + 1) =
            (∑ i ∈ Finset.range (k + 2),
                ((k + 1 + r : ℕ) : ℤ) *
                  ((-1 : ℤ) ^ (k + 1 - i) * ((k + 1).choose i : ℤ) * ((i + r : ℕ) : ℤ) ^ n)) +
              ∑ i ∈ Finset.range (k + 2),
                (-((-1 : ℤ) ^ (k + 1 - i)) * ((k + 1 - i : ℕ) : ℤ) * ((k + 1).choose i : ℤ) *
                  ((i + r : ℕ) : ℤ) ^ n) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hlin : ((i + r : ℕ) : ℤ) = ((k + 1 + r : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ) := by
          omega
        rw [pow_succ, hlin]
        ring
      rw [hrhs]
      congr 1
      conv_rhs =>
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_mul,
          add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hpow : -((-1 : ℤ) ^ (k + 1 - i)) = (-1 : ℤ) ^ (k - i) := by
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ, mul_neg_one, neg_neg]
      have hch :
          ((k + 1 - i : ℕ) : ℤ) * ((k + 1).choose i : ℤ) =
            ((k + 1 : ℕ) : ℤ) * (k.choose i : ℤ) := by
        exact_mod_cast sub_mul_choose_succ_eq hik
      rw [hpow]
      calc
        ((k + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * ((i + r : ℕ) : ℤ) ^ n)
            = (-1 : ℤ) ^ (k - i) * (((k + 1 : ℕ) : ℤ) * (k.choose i : ℤ)) *
                ((i + r : ℕ) : ℤ) ^ n := by ring
        _ = (-1 : ℤ) ^ (k - i) * (((k + 1 - i : ℕ) : ℤ) * ((k + 1).choose i : ℤ)) *
              ((i + r : ℕ) : ℤ) ^ n := by rw [← hch]
        _ = (-1 : ℤ) ^ (k - i) * ((k + 1 - i : ℕ) : ℤ) * ((k + 1).choose i : ℤ) *
              ((i + r : ℕ) : ℤ) ^ n := by ring

/-- Alternating binomial sum formula for `Nat.rStirlingSecond`:
$k! \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r = \sum_{i=0}^{k} (-1)^{k - i} \binom{k}{i}
(i + r)^n$ for all `r n k : ℕ`. -/
theorem factorial_mul_rStirlingSecond_eq_alternating_sum (r n k : ℕ) :
    ((k.factorial * rStirlingSecond r (n + r) (k + r) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * ((i + r : ℕ) : ℤ) ^ n := by
  rw [rStirlingSecond_add_add]
  exact factorial_mul_rStirlingSecondAux_eq_alternating_sum r n k

end Nat

/-! ### 4. `Nat.rOrderedBell` and concrete separation witnesses -/

namespace Nat

/-- The $r$-ordered Bell (or $r$-Fubini) number
$a_{r, n} = \sum_{k=0}^{n} (k + r)!\, \genfrac{\{}{\}}{0pt}{}{n + r}{k + r}_r$,
counting ordered set partitions of `n + r` elements whose `r` distinguished elements lie in `r`
pairwise distinct blocks. -/
def rOrderedBell (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (k + r).factorial * rStirlingSecond r (n + r) (k + r)

/-- Definitional unfolding of `Nat.rOrderedBell`. -/
theorem rOrderedBell_def (r n : ℕ) :
    rOrderedBell r n =
      ∑ k ∈ Finset.range (n + 1), (k + r).factorial * rStirlingSecond r (n + r) (k + r) :=
  rfl

/-- Specialization at `r = 0`: `Nat.rOrderedBell 0 n = orderedBell n`. -/
@[simp, grind =]
theorem rOrderedBell_zero_left (n : ℕ) : rOrderedBell 0 n = orderedBell n := by
  rw [rOrderedBell_def, orderedBell_eq_sum_factorial_mul_stirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Specialization at `r = 1`: `Nat.rOrderedBell 1 n = orderedBell (n + 1)`. -/
@[simp, grind =]
theorem rOrderedBell_one_left (n : ℕ) : rOrderedBell 1 n = orderedBell (n + 1) := by
  rw [rOrderedBell_def, orderedBell_eq_sum_factorial_mul_stirlingSecond]
  conv_rhs => rw [Finset.sum_range_succ', stirlingSecond_succ_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rStirlingSecond_one_left (Nat.succ_pos n) (Nat.succ_pos k)]

/-- Base evaluation at `n = 0`: `Nat.rOrderedBell r 0 = r.factorial`. -/
@[simp, grind =]
theorem rOrderedBell_zero_right (r : ℕ) : rOrderedBell r 0 = r.factorial := by
  rw [rOrderedBell_def, Finset.sum_range_one, zero_add, rStirlingSecond_self_self, mul_one]

/-- Surjection-count expansion for `Nat.rOrderedBell`:
`rOrderedBell r n` counts all surjective maps `f : Fin (n + r) → Fin (k + r)` (`0 ≤ k ≤ n`)
whose restriction to the first `r` coordinates is injective. -/
theorem rOrderedBell_eq_sum_card_surjective (r n : ℕ) :
    rOrderedBell r n =
      ∑ k ∈ Finset.range (n + 1),
        #{f : Fin (n + r) → Fin (k + r) |
          Function.Surjective f ∧ Function.Injective (fun i : Fin r ↦ f ⟨i.val, by omega⟩)} := by
  rw [rOrderedBell_def]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.card_filter_surjective_fin_add r n k).symm

/-- Lower bound `(n + r)! ≤ rOrderedBell r n` from the top summand `k = n`. -/
theorem factorial_add_le_rOrderedBell (r n : ℕ) : (n + r).factorial ≤ rOrderedBell r n := by
  rw [rOrderedBell_def]
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_self n)
  calc
    (n + r).factorial = (n + r).factorial * rStirlingSecond r (n + r) (n + r) := by
      rw [rStirlingSecond_self_of_le (Nat.le_add_left r n), mul_one]
    _ ≤ ∑ k ∈ Finset.range (n + 1), (k + r).factorial * rStirlingSecond r (n + r) (k + r) :=
        Finset.single_le_sum (f := fun k ↦ (k + r).factorial * rStirlingSecond r (n + r) (k + r))
          (fun _ _ ↦ Nat.zero_le _) hmem

/-- Strict positivity of `Nat.rOrderedBell r n`. -/
theorem rOrderedBell_pos (r n : ℕ) : 0 < rOrderedBell r n :=
  (Nat.factorial_pos (n + r)).trans_le (factorial_add_le_rOrderedBell r n)

/-- Concrete evaluation `Nat.rStirlingSecond 2 4 3 = 5`. -/
theorem rStirlingSecond_two_four_three : rStirlingSecond 2 4 3 = 5 := by decide

/-- Concrete evaluation `Nat.rOrderedBell 2 1 = 10`. -/
theorem rOrderedBell_two_one : rOrderedBell 2 1 = 10 := by decide

/-- Concrete evaluation `Nat.rOrderedBell 2 2 = 62`. -/
theorem rOrderedBell_two_two : rOrderedBell 2 2 = 62 := by decide

/-- Concrete non-vacuity and separation witness for $r$-Stirling and $r$-ordered Bell numbers:
verifies `rStirlingSecond 2 4 3 = 5` versus `stirlingSecond 4 3 = 6`, `rOrderedBell 2 1 = 10`,
`rOrderedBell 2 2 = 62` versus `orderedBell 4 = 75`, and the corresponding `Fin 4` partition
counts separating `{0, 1}` versus unrestricted `3`-block partitions. -/
theorem exists_rStirling_rOrderedBell_witness :
    Nontrivial (Fin 4) ∧
      rStirlingSecond 2 4 3 = 5 ∧
      Nat.stirlingSecond 4 3 = 6 ∧
      rStirlingSecond 2 4 3 ≠ Nat.stirlingSecond 4 3 ∧
      rOrderedBell 2 1 = 10 ∧
      rOrderedBell 2 2 = 62 ∧
      orderedBell 4 = 75 ∧
      rOrderedBell 2 2 ≠ orderedBell 4 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
          #P.parts = 3 ∧ Function.Injective (fun i : Fin 2 ↦ P.part ⟨i.val, by omega⟩)} = 5 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) | #P.parts = 3} = 6 := by
  refine ⟨inferInstance, rStirlingSecond_two_four_three, by decide, by decide,
    rOrderedBell_two_one, rOrderedBell_two_two, orderedBell_four, by decide, ?_, ?_⟩
  · have h4 :
        #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
            #P.parts = 3 ∧ Function.Injective (fun i : Fin 2 ↦ P.part ⟨i.val, by omega⟩)} =
          #{P : Finpartition (Finset.univ : Finset (Fin (2 + 2))) |
            #P.parts = 3 ∧ Function.Injective (fun i : Fin 2 ↦ P.part ⟨i.val, by omega⟩)} := rfl
    rw [h4, Finpartition.card_filter_card_parts_eq_inj_fin, rStirlingSecond_two_four_three]
  · rw [Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]; decide

end Nat
