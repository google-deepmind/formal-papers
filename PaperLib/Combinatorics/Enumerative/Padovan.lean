module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Padovan Numbers, Binomial Sums, and Generating Series

This module defines the Padovan sequence `Nat.padovan` ($P_0 = 1$, $P_1 = P_2 = 0$,
$P_{n+3} = P_{n+1} + P_n$, OEIS A000931), establishes its auxiliary five-step identity, recurrence
uniqueness, vanishing-index characterization, positivity, and monotonicity, proves its
combinatorial interpretation via ordered $\{2, 3\}$-compositions `Nat.twoThreeCompositions` and its
closed-interval binomial-sum expansions, and develops the Padovan ordinary generating series
`PowerSeries.padovanSeries` and its rational functional equation over arbitrary rings and fields.

## Main declarations

- `Nat.padovan`, `Nat.padovan_def`, `Nat.padovan_zero`, `Nat.padovan_one`, `Nat.padovan_two`,
  `Nat.padovan_add_three`, `Nat.padovan_add_five`: Padovan numbers, defining three-step recurrence,
  and auxiliary five-step recurrence $P_{n+5} = P_{n+4} + P_n$.
- `Nat.eq_natCast_padovan_of_rec`, `Nat.eq_padovan_of_rec`: recurrence uniqueness over arbitrary
  additive commutative monoids with one and over $\mathbb{N}$.
- `Nat.padovan_eq_zero_iff`, `Nat.padovan_pos_iff`, `Nat.padovan_pos_of_five_le`,
  `Nat.padovan_le_succ_of_four_le`, `Nat.padovan_mono_of_four_le`, `Nat.monotoneOn_padovan_Ici`,
  `Nat.padovan_le_add_two_of_one_le`, `Nat.padovan_lt_add_three_of_four_le`,
  `Nat.padovan_lt_add_two_of_six_le`, `Nat.padovan_lt_succ_of_nine_le`: vanishing set $\{1, 2, 4\}$,
  positivity, monotonicity for $n \ge 4$, and strict multi-step growth.
- `Nat.twoThreeCompositions`, `Nat.mem_twoThreeCompositions_iff`,
  `Nat.card_twoThreeCompositions`: finset of ordered $\{2, 3\}$-compositions of $m$ and the
  enumeration $|\mathcal{C}_{2, 3}(m)| = P_{m+3}$.
- `Nat.padovan_add_two_eq_sum_Icc_sub`, `Nat.padovan_add_two_eq_sum_Icc`: exact closed-interval
  binomial-sum formulas for $P_{n+2}$ ($n \ge 1$).
- `PowerSeries.padovanSeries`, `PowerSeries.one_sub_X_sq_sub_X_cube_mul_padovanSeries`,
  `PowerSeries.padovanSeries_mul_one_sub_X_sq_sub_X_cube`,
  `PowerSeries.isUnit_one_sub_X_sq_sub_X_cube`, `PowerSeries.padovanSeries_eq_mul_invOfUnit`,
  `PowerSeries.eq_padovanSeries_iff`, `PowerSeries.existsUnique_padovanSeries`,
  `PowerSeries.padovanSeries_eq_mul_inv`: Padovan ordinary generating series, functional equation
  $(1 - X^2 - X^3) P_R(X) = 1 - X^2$, unit invertibility, rational closed form, and uniqueness.

## References

* Vesna Iršič Chenoweth, Sandi Klavžar, Gregor Rus, Elif Tan, *Weighted Padovan graphs*,
  arXiv:2409.17318 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped PowerSeries

/-! ### Padovan numbers, recurrence uniqueness, positivity, and monotonicity -/

namespace Nat

/-- The `n`-th Padovan number $P_n$ (OEIS A000931), defined recursively by $P_0 = 1$,
$P_1 = 0$, $P_2 = 0$, and $P_{n + 3} = P_{n + 1} + P_n$. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => padovan (n + 1) + padovan n

/-- The zeroth Padovan number is `1`. -/
@[simp, grind =]
theorem padovan_zero : padovan 0 = 1 := rfl

/-- The first Padovan number is `0`. -/
@[simp, grind =]
theorem padovan_one : padovan 1 = 0 := rfl

/-- The second Padovan number is `0`. -/
@[simp, grind =]
theorem padovan_two : padovan 2 = 0 := rfl

/-- Three-step defining recurrence for `Nat.padovan`: $P_{n + 3} = P_{n + 1} + P_n$. -/
@[simp, grind =]
theorem padovan_add_three (n : ℕ) : padovan (n + 3) = padovan (n + 1) + padovan n := rfl

/-- Pattern-matching characterization of `Nat.padovan`. -/
theorem padovan_def (n : ℕ) :
    padovan n =
      match n with
      | 0 => 1
      | 1 => 0
      | 2 => 0
      | m + 3 => padovan (m + 1) + padovan m := by
  rcases n with _ | _ | _ | m <;> rfl

/-- Small evaluation $P_3 = 1$. -/
theorem padovan_three : padovan 3 = 1 := rfl

/-- Small evaluation $P_4 = 0$. -/
theorem padovan_four : padovan 4 = 0 := rfl

/-- Small evaluation $P_5 = 1$. -/
theorem padovan_five : padovan 5 = 1 := rfl

/-- Small evaluation $P_6 = 1$. -/
theorem padovan_six : padovan 6 = 1 := rfl

/-- Small evaluation $P_7 = 1$. -/
theorem padovan_seven : padovan 7 = 1 := rfl

/-- Small evaluation $P_8 = 2$. -/
theorem padovan_eight : padovan 8 = 2 := rfl

/-- Small evaluation $P_9 = 2$. -/
theorem padovan_nine : padovan 9 = 2 := rfl

/-- Small evaluation $P_{10} = 3$. -/
theorem padovan_ten : padovan 10 = 3 := rfl

/-- Small evaluation $P_{11} = 4$. -/
theorem padovan_eleven : padovan 11 = 4 := rfl

/-- Small evaluation $P_{12} = 5$. -/
theorem padovan_twelve : padovan 12 = 5 := rfl

/-- Small evaluation $P_{13} = 7$. -/
theorem padovan_thirteen : padovan 13 = 7 := rfl

/-- Small evaluation $P_{14} = 9$. -/
theorem padovan_fourteen : padovan 14 = 9 := rfl

/-- Small evaluation $P_{15} = 12$. -/
theorem padovan_fifteen : padovan 15 = 12 := rfl

/-- Auxiliary five-step recurrence for `Nat.padovan`: $P_{n + 5} = P_{n + 4} + P_n$. -/
theorem padovan_add_five (n : ℕ) : padovan (n + 5) = padovan (n + 4) + padovan n := by
  calc
    padovan (n + 5) = padovan ((n + 2) + 3) := rfl
    _ = padovan (n + 3) + padovan (n + 2) := padovan_add_three (n + 2)
    _ = (padovan (n + 1) + padovan n) + padovan (n + 2) := by rw [padovan_add_three]
    _ = (padovan (n + 2) + padovan (n + 1)) + padovan n := by omega
    _ = padovan ((n + 1) + 3) + padovan n := by rw [padovan_add_three]
    _ = padovan (n + 4) + padovan n := rfl

/-- Recurrence uniqueness for Padovan numbers over an additive commutative monoid with one $R$:
any sequence $f : \mathbb{N} \to R$ satisfying $f(0) = 1$, $f(1) = 0$, $f(2) = 0$, and
$f(n + 3) = f(n + 1) + f(n)$ equals the canonical cast of `Nat.padovan`. -/
theorem eq_natCast_padovan_of_rec {R : Type*} [AddCommMonoidWithOne R] {f : ℕ → R}
    (h0 : f 0 = 1) (h1 : f 1 = 0) (h2 : f 2 = 0)
    (hrec : ∀ n : ℕ, f (n + 3) = f (n + 1) + f n) (n : ℕ) :
    f n = (padovan n : R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · rw [hrec, padovan_add_three, Nat.cast_add, ih (n + 1) (by omega), ih n (by omega)]

/-- Recurrence uniqueness for `Nat.padovan` on $\mathbb{N}$. -/
theorem eq_padovan_of_rec {f : ℕ → ℕ} (h0 : f 0 = 1) (h1 : f 1 = 0) (h2 : f 2 = 0)
    (hrec : ∀ n : ℕ, f (n + 3) = f (n + 1) + f n) (n : ℕ) :
    f n = padovan n :=
  eq_natCast_padovan_of_rec h0 h1 h2 hrec n

/-- Every Padovan number $P_n$ with $n \ge 5$ is strictly positive. -/
theorem padovan_pos_of_five_le {n : ℕ} (hn : 5 ≤ n) : 0 < padovan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | m
    · omega
    · omega
    · omega
    · omega
    · omega
    · decide
    · decide
    · decide
    · rw [show m + 8 = (m + 5) + 3 from rfl, padovan_add_three]
      have hm : 0 < padovan (m + 5) := ih (m + 5) (by omega) (by omega)
      omega

/-- Exact characterization of the zero set of `Nat.padovan`:
$P_n = 0$ if and only if $n \in \{1, 2, 4\}$. -/
theorem padovan_eq_zero_iff {n : ℕ} : padovan n = 0 ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  rcases n with _ | _ | _ | _ | _ | m
  · decide
  · decide
  · decide
  · decide
  · decide
  · have hpos : 0 < padovan (m + 5) := padovan_pos_of_five_le (Nat.le_add_left 5 m)
    rw [show m + 1 + 1 + 1 + 1 + 1 = m + 5 from rfl]
    omega

/-- Exact characterization of strict positivity for `Nat.padovan`:
$0 < P_n$ if and only if $n \notin \{1, 2, 4\}$. -/
theorem padovan_pos_iff {n : ℕ} : 0 < padovan n ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm]
  simp only [ne_eq, padovan_eq_zero_iff]
  omega

/-- For $n \ge 4$, the Padovan sequence satisfies $P_n \le P_{n + 1}$. -/
theorem padovan_le_succ_of_four_le {n : ℕ} (hn : 4 ≤ n) : padovan n ≤ padovan (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 4 + 1 = m + 5 from rfl, padovan_add_five]
  exact Nat.le_add_right _ _

/-- The Padovan sequence is weakly increasing on $\{n \in \mathbb{N} : 4 \le n\}$. -/
theorem padovan_mono_of_four_le {m n : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n) :
    padovan m ≤ padovan n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (ih (by omega)) (padovan_le_succ_of_four_le (by omega))

/-- `Nat.padovan` is monotone on the ray `Set.Ici 4`. -/
theorem monotoneOn_padovan_Ici : MonotoneOn padovan (Set.Ici 4) :=
  fun _ hm _ _ hmn ↦ padovan_mono_of_four_le hm hmn

/-- For $n \ge 1$, the Padovan sequence satisfies $P_n \le P_{n + 2}$. -/
theorem padovan_le_add_two_of_one_le {n : ℕ} (hn : 1 ≤ n) : padovan n ≤ padovan (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs => rw [show m + 1 + 2 = m + 3 from rfl, padovan_add_three]
  exact Nat.le_add_right _ _

/-- For $n \ge 4$, the Padovan sequence satisfies strict three-step growth $P_n < P_{n + 3}$. -/
theorem padovan_lt_add_three_of_four_le {n : ℕ} (hn : 4 ≤ n) : padovan n < padovan (n + 3) := by
  conv_rhs => rw [padovan_add_three]
  have hpos : 0 < padovan (n + 1) := padovan_pos_of_five_le (by omega)
  omega

/-- For $n \ge 6$, the Padovan sequence satisfies strict two-step growth $P_n < P_{n + 2}$. -/
theorem padovan_lt_add_two_of_six_le {n : ℕ} (hn : 6 ≤ n) : padovan n < padovan (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs => rw [show m + 6 + 2 = (m + 5) + 3 from rfl, padovan_add_three,
    show m + 5 + 1 = m + 6 from rfl]
  have hpos : 0 < padovan (m + 5) := padovan_pos_of_five_le (by omega)
  omega

/-- For $n \ge 9$, the Padovan sequence is strictly step-by-step increasing: $P_n < P_{n + 1}$. -/
theorem padovan_lt_succ_of_nine_le {n : ℕ} (hn : 9 ≤ n) : padovan n < padovan (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  conv_rhs => rw [show m + 9 + 1 = (m + 5) + 5 from rfl, padovan_add_five,
    show m + 5 + 4 = m + 9 from rfl]
  have hpos : 0 < padovan (m + 5) := padovan_pos_of_five_le (by omega)
  omega

/-! ### Ordered `{2, 3}`-compositions and exact binomial-sum expansions -/

/-- The finset of ordered $\{2, 3\}$-compositions of $m \in \mathbb{N}$: lists of natural numbers
whose entries all belong to $\{2, 3\}$ and sum to $m$. -/
def twoThreeCompositions : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => ∅
  | 2 => {[2]}
  | m + 3 =>
    (twoThreeCompositions (m + 1)).image (2 :: ·) ∪ (twoThreeCompositions m).image (3 :: ·)

/-- Pattern-matching unfolding of `Nat.twoThreeCompositions`. -/
theorem twoThreeCompositions_def (m : ℕ) :
    twoThreeCompositions m =
      match m with
      | 0 => {[]}
      | 1 => ∅
      | 2 => {[2]}
      | k + 3 =>
        (twoThreeCompositions (k + 1)).image (2 :: ·) ∪
          (twoThreeCompositions k).image (3 :: ·) := by
  rcases m with _ | _ | _ | k <;> rfl

/-- At `m = 0`, the unique `{2, 3}`-composition is the empty list `[]`. -/
theorem twoThreeCompositions_zero : twoThreeCompositions 0 = {[]} := rfl

/-- At `m = 1`, there are no `{2, 3}`-compositions. -/
theorem twoThreeCompositions_one : twoThreeCompositions 1 = ∅ := rfl

/-- At `m = 2`, the unique `{2, 3}`-composition is `[2]`. -/
theorem twoThreeCompositions_two : twoThreeCompositions 2 = {[2]} := rfl

/-- Recursive decomposition of `Nat.twoThreeCompositions (m + 3)` by initial part `2` or `3`. -/
theorem twoThreeCompositions_add_three (m : ℕ) :
    twoThreeCompositions (m + 3) =
      (twoThreeCompositions (m + 1)).image (2 :: ·) ∪
        (twoThreeCompositions m).image (3 :: ·) := rfl

/-- A list `l` belongs to `Nat.twoThreeCompositions m` if and only if every entry of `l` is `2` or
`3` and `l.sum = m`. -/
@[simp, grind =]
theorem mem_twoThreeCompositions_iff {m : ℕ} {l : List ℕ} :
    l ∈ twoThreeCompositions m ↔ (∀ x ∈ l, x = 2 ∨ x = 3) ∧ l.sum = m := by
  induction m using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · rw [twoThreeCompositions_zero, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hl, hsum⟩
        rcases l with _ | ⟨x, xs⟩
        · rfl
        · have hx : x = 2 ∨ x = 3 := hl x List.mem_cons_self
          simp only [List.sum_cons] at hsum
          omega
    · rw [twoThreeCompositions_one]
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro hl
      rcases l with _ | ⟨x, xs⟩
      · simp
      · have hx : x = 2 ∨ x = 3 := hl x List.mem_cons_self
        simp only [List.sum_cons]
        omega
    · rw [twoThreeCompositions_two, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hl, hsum⟩
        rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · simp at hsum
        · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
          subst hsum
          rfl
        · have hx : x = 2 ∨ x = 3 := hl x List.mem_cons_self
          have hy : y = 2 ∨ y = 3 := hl y (List.mem_cons_of_mem x List.mem_cons_self)
          simp only [List.sum_cons] at hsum
          omega
    · rw [twoThreeCompositions_add_three, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases l with _ | ⟨x, xs⟩
      · simp
      · simp only [List.cons.injEq, exists_eq_right_right, List.mem_cons, forall_eq_or_imp,
          List.sum_cons]
        rw [ih (m + 1) (by omega), ih m (by omega)]
        constructor
        · rintro (⟨⟨hxs, hsum⟩, rfl⟩ | ⟨⟨hxs, hsum⟩, rfl⟩)
          · exact ⟨⟨Or.inl rfl, hxs⟩, by omega⟩
          · exact ⟨⟨Or.inr rfl, hxs⟩, by omega⟩
        · rintro ⟨⟨rfl | rfl, hxs⟩, hsum⟩
          · exact Or.inl ⟨⟨hxs, by omega⟩, rfl⟩
          · exact Or.inr ⟨⟨hxs, by omega⟩, rfl⟩

private lemma cons_injective (c : ℕ) : Function.Injective (fun l : List ℕ ↦ c :: l) :=
  fun _ _ h ↦ (List.cons.inj h).2

/-- The number of ordered $\{2, 3\}$-compositions of $m \in \mathbb{N}$ equals $P_{m + 3}$. -/
@[simp, grind =]
theorem card_twoThreeCompositions (m : ℕ) :
    (twoThreeCompositions m).card = padovan (m + 3) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · rfl
    · rfl
    · rfl
    · rw [twoThreeCompositions_add_three, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (cons_injective 2),
          Finset.card_image_of_injective _ (cons_injective 3),
          ih (m + 1) (by omega), ih m (by omega)]
        rfl
      · rw [Finset.disjoint_left]
        intro l hl2 hl3
        rw [Finset.mem_image] at hl2 hl3
        obtain ⟨a, _, rfl⟩ := hl2
        obtain ⟨b, _, hEq⟩ := hl3
        cases hEq

private def twoThreeWords : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | p + 1, 0 => (twoThreeWords p 0).image (2 :: ·)
  | 0, q + 1 => (twoThreeWords 0 q).image (3 :: ·)
  | p + 1, q + 1 =>
    (twoThreeWords p (q + 1)).image (2 :: ·) ∪ (twoThreeWords (p + 1) q).image (3 :: ·)

private lemma mem_twoThreeWords_iff {p q : ℕ} {l : List ℕ} :
    l ∈ twoThreeWords p q ↔ (∀ x ∈ l, x = 2 ∨ x = 3) ∧ l.count 2 = p ∧ l.count 3 = q := by
  induction l generalizing p q with
  | nil =>
    rcases p with _ | p <;> rcases q with _ | q <;> simp [twoThreeWords]
  | cons a t ih =>
    rcases p with _ | p <;> rcases q with _ | q
    · simp only [twoThreeWords, Finset.mem_singleton, reduceCtorEq, false_iff, not_and]
      intro ht hc2 hc3
      have ha : a = 2 ∨ a = 3 := ht a List.mem_cons_self
      rcases ha with rfl | rfl <;> simp at hc2 hc3
    · simp only [twoThreeWords, Finset.mem_image, List.cons.injEq, exists_eq_right_right,
        List.mem_cons, forall_eq_or_imp]
      rw [ih]
      constructor
      · rintro ⟨⟨ht, hc2, hc3⟩, rfl⟩
        exact ⟨⟨Or.inr rfl, ht⟩, by simp [hc2], by simp [hc3]⟩
      · rintro ⟨⟨rfl | rfl, ht⟩, hc2, hc3⟩
        · simp at hc2
        · exact ⟨⟨ht, by simpa using hc2, by simpa using hc3⟩, rfl⟩
    · simp only [twoThreeWords, Finset.mem_image, List.cons.injEq, exists_eq_right_right,
        List.mem_cons, forall_eq_or_imp]
      rw [ih]
      constructor
      · rintro ⟨⟨ht, hc2, hc3⟩, rfl⟩
        exact ⟨⟨Or.inl rfl, ht⟩, by simp [hc2], by simp [hc3]⟩
      · rintro ⟨⟨rfl | rfl, ht⟩, hc2, hc3⟩
        · exact ⟨⟨ht, by simpa using hc2, by simpa using hc3⟩, rfl⟩
        · simp at hc3
    · simp only [twoThreeWords, Finset.mem_union, Finset.mem_image, List.cons.injEq,
        exists_eq_right_right, List.mem_cons, forall_eq_or_imp]
      rw [ih, ih]
      constructor
      · rintro (⟨⟨ht, hc2, hc3⟩, rfl⟩ | ⟨⟨ht, hc2, hc3⟩, rfl⟩)
        · exact ⟨⟨Or.inl rfl, ht⟩, by simp [hc2], by simp [hc3]⟩
        · exact ⟨⟨Or.inr rfl, ht⟩, by simp [hc2], by simp [hc3]⟩
      · rintro ⟨⟨rfl | rfl, ht⟩, hc2, hc3⟩
        · exact Or.inl ⟨⟨ht, by simpa using hc2, by simpa using hc3⟩, rfl⟩
        · exact Or.inr ⟨⟨ht, by simpa using hc2, by simpa using hc3⟩, rfl⟩

private lemma card_twoThreeWords (p q : ℕ) :
    (twoThreeWords p q).card = (p + q).choose p := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => simp [twoThreeWords]
    | succ q ihq =>
      rw [twoThreeWords, Finset.card_image_of_injective _ (cons_injective 3), ihq]
      simp
  | succ p ihp =>
    induction q with
    | zero =>
      rw [twoThreeWords, Finset.card_image_of_injective _ (cons_injective 2), ihp 0]
      simp
    | succ q ihq =>
      rw [twoThreeWords, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (cons_injective 2),
          Finset.card_image_of_injective _ (cons_injective 3), ihp (q + 1), ihq,
          show p + (q + 1) = p + q + 1 by omega, show p + 1 + q = p + q + 1 by omega,
          show p + 1 + (q + 1) = p + q + 1 + 1 by omega, ← Nat.choose_succ_succ]
      · rw [Finset.disjoint_left]
        intro l hl2 hl3
        rw [Finset.mem_image] at hl2 hl3
        obtain ⟨a, _, rfl⟩ := hl2
        obtain ⟨b, _, hEq⟩ := hl3
        cases hEq

private lemma sum_eq_two_mul_count_add_three_mul_count {l : List ℕ}
    (hl : ∀ x ∈ l, x = 2 ∨ x = 3) :
    l.sum = 2 * l.count 2 + 3 * l.count 3 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x = 2 ∨ x = 3 := hl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y = 2 ∨ y = 3 := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rcases hx with rfl | rfl <;> simp [ih hxs] <;> omega

private lemma twoThreeCompositions_eq_biUnion_Icc {n : ℕ} (hn : 1 ≤ n) :
    twoThreeCompositions (n - 1) =
      (Finset.Icc (n / 2) ((2 * n - 2) / 3)).biUnion
        (fun k ↦ twoThreeWords (2 * n - 3 * k - 2) (2 * k + 1 - n)) := by
  ext l
  rw [Finset.mem_biUnion, mem_twoThreeCompositions_iff]
  constructor
  · rintro ⟨hl, hsum⟩
    have hcnt := sum_eq_two_mul_count_add_three_mul_count hl
    refine ⟨l.count 2 + 2 * l.count 3, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · rw [mem_twoThreeWords_iff]
      refine ⟨hl, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hk, hmem⟩
    rw [Finset.mem_Icc] at hk
    rw [mem_twoThreeWords_iff] at hmem
    rcases hmem with ⟨hl, hc2, hc3⟩
    have hcnt := sum_eq_two_mul_count_add_three_mul_count hl
    exact ⟨hl, by omega⟩

/-- **Binomial-sum expansion of Padovan numbers (first form).** For every integer $n \ge 1$,
$$P_{n + 2} = \sum_{k = \lfloor n / 2 \rfloor}^{\lfloor (2n - 2) / 3 \rfloor}
  \binom{n - k - 1}{2n - 3k - 2}.$$ -/
theorem padovan_add_two_eq_sum_Icc_sub {n : ℕ} (hn : 1 ≤ n) :
    padovan (n + 2) =
      ∑ k ∈ Finset.Icc (n / 2) ((2 * n - 2) / 3), (n - k - 1).choose (2 * n - 3 * k - 2) := by
  have hcard : padovan (n + 2) = (twoThreeCompositions (n - 1)).card := by
    rw [card_twoThreeCompositions, show n - 1 + 3 = n + 2 by omega]
  rw [hcard, twoThreeCompositions_eq_biUnion_Icc hn, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [card_twoThreeWords,
      show (2 * n - 3 * k - 2) + (2 * k + 1 - n) = n - k - 1 by omega]
  · intro k₁ hk₁ k₂ hk₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [mem_twoThreeWords_iff] at hl₁ hl₂
    omega

/-- **Binomial-sum expansion of Padovan numbers (second form).** For every integer $n \ge 1$,
$$P_{n + 2} = \sum_{k = \lfloor n / 2 \rfloor}^{\lfloor (2n - 2) / 3 \rfloor}
  \binom{n - k - 1}{2k + 1 - n}.$$ -/
theorem padovan_add_two_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    padovan (n + 2) =
      ∑ k ∈ Finset.Icc (n / 2) ((2 * n - 2) / 3), (n - k - 1).choose (2 * k + 1 - n) := by
  rw [padovan_add_two_eq_sum_Icc_sub hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hle : 2 * k + 1 - n ≤ n - k - 1 := by omega
  rw [← Nat.choose_symm hle,
    show (n - k - 1) - (2 * k + 1 - n) = 2 * n - 3 * k - 2 by omega]

end Nat

/-! ### Padovan ordinary generating series and rational functional equation -/

namespace PowerSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- The ordinary generating series $\sum_{n \ge 0} P_n X^n \in R\llbracket X \rrbracket$ of the
Padovan numbers over a semiring $R$. -/
def padovanSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Nat.padovan n : R)

/-- Unfolding formula for `PowerSeries.padovanSeries`. -/
theorem padovanSeries_def :
    padovanSeries R = PowerSeries.mk fun n ↦ (Nat.padovan n : R) := rfl

variable {R}

/-- The `n`-th coefficient of `PowerSeries.padovanSeries R` is `(Nat.padovan n : R)`. -/
@[simp, grind =]
theorem coeff_padovanSeries (n : ℕ) : coeff n (padovanSeries R) = (Nat.padovan n : R) :=
  coeff_mk n _

/-- The constant coefficient of `PowerSeries.padovanSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_padovanSeries : constantCoeff (padovanSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_padovanSeries, Nat.padovan_zero, Nat.cast_one]

/-- Semiring homomorphisms preserve `PowerSeries.padovanSeries`. -/
@[simp]
theorem map_padovanSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (padovanSeries R).map f = padovanSeries S := by
  ext n
  simp

end Semiring

section Ring

/-- **Left Padovan functional equation.** Over every ring $R$,
$(1 - X^2 - X^3) P_R(X) = 1 - X^2$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_X_sq_sub_X_cube_mul_padovanSeries (R : Type*) [Ring R] :
    (1 - X ^ 2 - X ^ 3) * padovanSeries R = 1 - X ^ 2 := by
  ext n
  have hmul :
      (1 - X ^ 2 - X ^ 3 : R⟦X⟧) * padovanSeries R =
        padovanSeries R - X ^ 2 * padovanSeries R - X ^ 3 * padovanSeries R := by
    rw [sub_mul, sub_mul, one_mul]
  rw [hmul, map_sub, map_sub, map_sub]
  rcases n with _ | _ | _ | m
  · simp [coeff_X_pow, coeff_X_pow_mul']
  · simp [coeff_X_pow, coeff_X_pow_mul']
  · simp [coeff_X_pow, coeff_X_pow_mul']
  · rw [show m + 1 + 1 + 1 = m + 3 from rfl]
    simp [coeff_X_pow, coeff_X_pow_mul', add_sub_cancel_left]

/-- **Right Padovan functional equation.** Over every ring $R$,
$P_R(X) (1 - X^2 - X^3) = 1 - X^2$ in $R\llbracket X \rrbracket$. -/
theorem padovanSeries_mul_one_sub_X_sq_sub_X_cube (R : Type*) [Ring R] :
    padovanSeries R * (1 - X ^ 2 - X ^ 3) = 1 - X ^ 2 := by
  have hZ : padovanSeries ℤ * (1 - X ^ 2 - X ^ 3) = 1 - X ^ 2 := by
    rw [mul_comm, one_sub_X_sq_sub_X_cube_mul_padovanSeries]
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simpa using h

/-- The cubic polynomial series $1 - X^2 - X^3$ is a unit in $R\llbracket X \rrbracket$ over any
ring $R$. -/
theorem isUnit_one_sub_X_sq_sub_X_cube (R : Type*) [Ring R] :
    IsUnit (1 - X ^ 2 - X ^ 3 : R⟦X⟧) := by
  rw [isUnit_iff_constantCoeff]
  simp

/-- **Rational closed form of `padovanSeries` via `invOfUnit`.** Over any ring $R$,
$P_R(X) = (1 - X^2) (1 - X^2 - X^3)^{-1}$ in $R\llbracket X \rrbracket$. -/
theorem padovanSeries_eq_mul_invOfUnit (R : Type*) [Ring R] :
    padovanSeries R = (1 - X ^ 2) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
  have hu : constantCoeff (1 - X ^ 2 - X ^ 3 : R⟦X⟧) = ↑(1 : Rˣ) := by simp
  calc
    padovanSeries R
        = padovanSeries R *
            ((1 - X ^ 2 - X ^ 3 : R⟦X⟧) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1) := by
      rw [mul_invOfUnit _ 1 hu, mul_one]
    _ = (padovanSeries R * (1 - X ^ 2 - X ^ 3)) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
      rw [mul_assoc]
    _ = (1 - X ^ 2) * (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 := by
      rw [padovanSeries_mul_one_sub_X_sq_sub_X_cube]

/-- Uniqueness characterization of `PowerSeries.padovanSeries`: over any ring $R$, a formal power
series $f \in R\llbracket X \rrbracket$ equals `padovanSeries R` if and only if
$(1 - X^2 - X^3) f = 1 - X^2$. -/
theorem eq_padovanSeries_iff {R : Type*} [Ring R] {f : R⟦X⟧} :
    f = padovanSeries R ↔ (1 - X ^ 2 - X ^ 3) * f = 1 - X ^ 2 := by
  constructor
  · rintro rfl
    exact one_sub_X_sq_sub_X_cube_mul_padovanSeries R
  · intro hf
    have hu : constantCoeff (1 - X ^ 2 - X ^ 3 : R⟦X⟧) = ↑(1 : Rˣ) := by simp
    have hP := one_sub_X_sq_sub_X_cube_mul_padovanSeries R
    calc
      f = (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 * ((1 - X ^ 2 - X ^ 3) * f) := by
        rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]
      _ = (1 - X ^ 2 - X ^ 3 : R⟦X⟧).invOfUnit 1 * ((1 - X ^ 2 - X ^ 3) * padovanSeries R) := by
        rw [hf, hP]
      _ = padovanSeries R := by
        rw [← mul_assoc, invOfUnit_mul _ 1 hu, one_mul]

/-- Existence and uniqueness of the solution to $(1 - X^2 - X^3) f = 1 - X^2$ in
$R\llbracket X \rrbracket$ over any ring $R$. -/
theorem existsUnique_padovanSeries (R : Type*) [Ring R] :
    ∃! f : R⟦X⟧, (1 - X ^ 2 - X ^ 3) * f = 1 - X ^ 2 :=
  ⟨padovanSeries R, one_sub_X_sq_sub_X_cube_mul_padovanSeries R,
    fun _ hf ↦ eq_padovanSeries_iff.mpr hf⟩

end Ring

section Field

/-- **Rational closed form of `padovanSeries` over a field.** Over any field $K$,
$P_K(X) = (1 - X^2) (1 - X^2 - X^3)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem padovanSeries_eq_mul_inv (K : Type*) [Field K] :
    padovanSeries K = (1 - X ^ 2) * (1 - X ^ 2 - X ^ 3)⁻¹ := by
  have hu : constantCoeff (1 - X ^ 2 - X ^ 3 : K⟦X⟧) = ↑(1 : Kˣ) := by simp
  rw [padovanSeries_eq_mul_invOfUnit K, invOfUnit_eq' _ 1 hu]

end Field

end PowerSeries
