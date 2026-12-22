module

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import PaperLib.Combinatorics.Enumerative.IntegerBinomial
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Integer Binomial Coefficients and Inclusion–Exclusion for Bounded Weak Compositions

This module extends `Ring.choose` over binomial rings and integers to arbitrary signed lower
indices `b : ℤ` by vanishing on `b < 0`, establishes exact vanishing, negation, reflection
symmetry, universal Pascal, and diagonal telescoping identities, and proves closed-form
inclusion–exclusion enumeration formulas for exact-sum and cumulative capacity-bounded weak
compositions indexed by an arbitrary finite type `ι`, together with the associated polynomial
finite-difference identity over `ℤ`, under standard Lean axioms.

- **Signed-lower-index binomial coefficients (`ringChoose` and `intChoose`)**: Extending
  `Ring.choose a n` by `0` for `b < 0` (factored onto `Combinatorics.zChoose`) yields a universal
  Pascal recurrence `ringChoose a (b - 1) + ringChoose a b = ringChoose (a + 1) b` valid for all
  `b : ℤ` without boundary case splits, exact integer vanishing
  `intChoose a b = 0 ↔ b < 0 ∨ (0 ≤ a ∧ a < b)`, upper-index negation, exact reflection symmetry
  `intChoose a b = intChoose a (a - b) ↔ 0 ≤ a ∨ (a < b ∧ b < 0)`, and diagonal telescoping sums.
- **Exact-sum bounded weak compositions (`card_boundedWeakCompositions_const_eq`)**: Combining
  stars-and-bars enumeration of unrestricted weak compositions with inclusion–exclusion over
  coordinate capacity violations `b + 1 ≤ x i` yields the alternating binomial formula for
  `#(boundedWeakCompositions (fun _ : ι ↦ b) a)` across all finite index types `ι` (including
  empty `ι`), together with truncated natural-number `Nat.choose` reductions when
  `1 ≤ Fintype.card ι`.
- **Cumulative bounded weak compositions (`boundedWeakCompositionsLE`) and finite differences**:
  Summing exact-sum slices along the diagonal Pascal telescope evaluates the cardinality of
  `{x : ι → ℕ | (∀ i, x i < q) ∧ (∑ i, x i : ℤ) ≤ r}` for every `1 ≤ q` and every `r : ℤ`.
  Specializing above full box capacity `(Fintype.card ι) * (q - 1)` and extending via polynomial
  root finiteness over `ℤ[X]` establishes
  `∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * n.choose j * intChoose (n + r - j * q) n = q ^ n`
  for all `n q : ℕ` and all `r : ℤ`.

## Main declarations

- **Signed-lower-index binomial coefficients** (`Combinatorics`):
  `Combinatorics.ringChoose`, `Combinatorics.ringChoose_def`, `Combinatorics.ringChoose_of_neg`,
  `Combinatorics.ringChoose_of_nonneg`, `Combinatorics.ringChoose_natCast_right`,
  `Combinatorics.ringChoose_zero_right`, `Combinatorics.ringChoose_one_right`,
  `Combinatorics.map_ringChoose`, `Combinatorics.ringChoose_sub_one_add`,
  `Combinatorics.ringChoose_add_sum_range`, `Combinatorics.intChoose`,
  `Combinatorics.intChoose_def`, `Combinatorics.intChoose_eq_ite`,
  `Combinatorics.intChoose_of_neg`, `Combinatorics.intChoose_of_nonneg`,
  `Combinatorics.intChoose_natCast_right`, `Combinatorics.intChoose_zero_right`,
  `Combinatorics.intChoose_one_right`, `Combinatorics.intChoose_natCast`,
  `Combinatorics.factorial_mul_intChoose_natCast`,
  `Combinatorics.intChoose_eq_zero_iff`, `Combinatorics.intChoose_nonneg_of_nonneg`,
  `Combinatorics.intChoose_neg_left`, `Combinatorics.intChoose_eq_sub_iff`,
  `Combinatorics.intChoose_eq_sub_of_nonneg`, `Combinatorics.intChoose_sub_one_add`,
  `Combinatorics.intChoose_add_sum_range`, `Combinatorics.sum_intChoose_add`,
  `Combinatorics.sum_intChoose_add_eq_iff`.
- **Inclusion–exclusion for exact-sum bounded weak compositions** (`Combinatorics`):
  `Combinatorics.boundedWeakCompositions_eq_const_self_of_forall_le`,
  `Combinatorics.card_boundedWeakCompositions_const_self_int`,
  `Combinatorics.card_boundedWeakCompositions_const_self_nonempty`,
  `Combinatorics.card_boundedWeakCompositions_const_self_of_card_pos`,
  `Combinatorics.card_boundedWeakCompositions_const_eq`,
  `Combinatorics.card_boundedWeakCompositions_const_eq_sum_min`,
  `Combinatorics.card_boundedWeakCompositions_const_eq_sum_div`.
- **Cumulative bounded weak compositions and polynomial finite differences** (`Combinatorics`):
  `Combinatorics.boundedWeakCompositionsLE`, `Combinatorics.boundedWeakCompositionsLE_def`,
  `Combinatorics.mem_boundedWeakCompositionsLE_iff`,
  `Combinatorics.boundedWeakCompositionsLE_of_neg`,
  `Combinatorics.boundedWeakCompositionsLE_zero_left`,
  `Combinatorics.boundedWeakCompositionsLE_zero_right`,
  `Combinatorics.boundedWeakCompositionsLE_mono_right`,
  `Combinatorics.card_boundedWeakCompositionsLE_equiv`,
  `Combinatorics.boundedWeakCompositionsLE_eq_piFinset_of_le`,
  `Combinatorics.card_boundedWeakCompositionsLE_of_le`,
  `Combinatorics.boundedWeakCompositionsLE_eq_biUnion`,
  `Combinatorics.card_boundedWeakCompositionsLE_eq_sum`,
  `Combinatorics.card_boundedWeakCompositionsLE_eq`,
  `Combinatorics.card_boundedWeakCompositionsLE_natCast_eq_sum_div`,
  `Combinatorics.sum_alternating_choose_intChoose_eq_pow`.

## References

* Sudhir R. Ghorpade, Rati Ludhani, *On the Minimum Distance, Minimum Weight Codewords, and the
  Dimension of Projective Reed-Muller Codes*, arXiv:2309.10196 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Finset

namespace Combinatorics

/-! ### Signed-lower-index binomial coefficients over binomial rings and `ℤ` -/

section RingChoose

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The binomial coefficient `ringChoose a b` extending `Ring.choose a n` to arbitrary signed
lower indices `b : ℤ` by vanishing whenever `b < 0` (factored onto `Combinatorics.zChoose`). -/
@[expose] def ringChoose (a : R) (b : ℤ) : R :=
  zChoose a b

/-- Explicit piecewise formula for `Combinatorics.ringChoose`. -/
theorem ringChoose_def (a : R) (b : ℤ) :
    ringChoose a b = if b < 0 then 0 else Ring.choose a b.toNat := by
  rw [ringChoose, zChoose_def]
  split_ifs <;> first | rfl | omega

/-- `ringChoose a b` vanishes whenever the lower index `b : ℤ` is negative. -/
@[simp, grind =]
theorem ringChoose_of_neg (a : R) {b : ℤ} (hb : b < 0) : ringChoose a b = 0 :=
  zChoose_of_neg a hb

/-- For nonnegative lower indices `0 ≤ b`, `ringChoose a b` agrees with `Ring.choose a b.toNat`. -/
theorem ringChoose_of_nonneg (a : R) {b : ℤ} (hb : 0 ≤ b) :
    ringChoose a b = Ring.choose a b.toNat :=
  zChoose_of_nonneg a hb

/-- At a cast natural lower index `(n : ℤ)`, `ringChoose a (n : ℤ)` reduces to `Ring.choose a n`. -/
@[simp, grind =]
theorem ringChoose_natCast_right (a : R) (n : ℕ) :
    ringChoose a (n : ℤ) = Ring.choose a n :=
  zChoose_natCast_right a n

/-- Evaluating `ringChoose a 0` yields `1`. -/
@[simp, grind =]
theorem ringChoose_zero_right (a : R) : ringChoose a 0 = 1 :=
  zChoose_zero_right a

/-- Evaluating `ringChoose a 1` yields `a`. -/
@[simp, grind =]
theorem ringChoose_one_right (a : R) : ringChoose a 1 = a :=
  zChoose_one_right a

/-- Ring homomorphisms between binomial rings preserve `ringChoose`. -/
theorem map_ringChoose {S F : Type*} [CommRing S] [BinomialRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a : R) (b : ℤ) :
    f (ringChoose a b) = ringChoose (f a) b :=
  map_zChoose f a b

/-- Universal Pascal recurrence for `ringChoose` across all signed lower indices `b : ℤ`. -/
theorem ringChoose_sub_one_add (a : R) (b : ℤ) :
    ringChoose a (b - 1) + ringChoose a b = ringChoose (a + 1) b := by
  simpa [ringChoose, sub_add_cancel] using (zChoose_succ_succ a (b - 1)).symm

/-- Unconditional diagonal Pascal telescoping sum for `ringChoose`. -/
theorem ringChoose_add_sum_range (a : R) (b : ℤ) (N : ℕ) :
    ringChoose a (b - 1) + ∑ k ∈ Finset.range N, ringChoose (a + (k : R)) (b + (k : ℤ)) =
      ringChoose (a + (N : R)) (b + (N : ℤ) - 1) :=
  zChoose_add_sum_range a b N

end RingChoose

section IntChoose

/-- The polynomial integer binomial coefficient `intChoose a b` for `a b : ℤ`, equal to `0` for
`b < 0` and to `Ring.choose a b.toNat` for `0 ≤ b` (factored onto `Combinatorics.zChoose`). -/
@[expose] def intChoose (a b : ℤ) : ℤ :=
  zChoose a b

/-- Unfolding `Combinatorics.intChoose` to `Combinatorics.ringChoose`. -/
theorem intChoose_def (a b : ℤ) : intChoose a b = ringChoose a b := by
  rfl

/-- Explicit piecewise formula for `Combinatorics.intChoose`. -/
theorem intChoose_eq_ite (a b : ℤ) :
    intChoose a b = if b < 0 then 0 else Ring.choose a b.toNat :=
  ringChoose_def a b

/-- `intChoose a b` vanishes whenever `b < 0`. -/
@[simp, grind =]
theorem intChoose_of_neg (a : ℤ) {b : ℤ} (hb : b < 0) : intChoose a b = 0 := by
  exact ringChoose_of_neg a hb

/-- For `0 ≤ b`, `intChoose a b` coincides with `Ring.choose a b.toNat`. -/
theorem intChoose_of_nonneg (a : ℤ) {b : ℤ} (hb : 0 ≤ b) :
    intChoose a b = Ring.choose a b.toNat := by
  exact ringChoose_of_nonneg a hb

/-- At a cast natural lower index `(n : ℤ)`, `intChoose a (n : ℤ)` equals `Ring.choose a n`. -/
@[simp, grind =]
theorem intChoose_natCast_right (a : ℤ) (n : ℕ) :
    intChoose a (n : ℤ) = Ring.choose a n := by
  exact ringChoose_natCast_right a n

/-- Evaluating `intChoose a 0` yields `1` for every `a : ℤ`. -/
@[simp, grind =]
theorem intChoose_zero_right (a : ℤ) : intChoose a 0 = 1 := by
  exact ringChoose_zero_right a

/-- Evaluating `intChoose a 1` yields `a` for every `a : ℤ`. -/
@[simp, grind =]
theorem intChoose_one_right (a : ℤ) : intChoose a 1 = a := by
  exact ringChoose_one_right a

/-- On nonnegative integer casts `(n : ℤ)` and `(k : ℤ)`, `intChoose` agrees with `Nat.choose`. -/
theorem intChoose_natCast (n k : ℕ) : intChoose (n : ℤ) (k : ℤ) = (n.choose k : ℤ) :=
  zChoose_natCast n k

/-- Descending-factorial product identity `(n.factorial : ℤ) * intChoose a n = ∏ i < n, (a - i)`
for all `a : ℤ` and `n : ℕ`. -/
theorem factorial_mul_intChoose_natCast (a : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * intChoose a (n : ℤ) = ∏ i ∈ Finset.range n, (a - (i : ℤ)) := by
  rw [intChoose_natCast_right, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    ← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_prod_range]

/-- Exact vanishing criterion for `intChoose`: `intChoose a b = 0` if and only if either `b < 0`
or `0 ≤ a < b`. -/
theorem intChoose_eq_zero_iff (a b : ℤ) :
    intChoose a b = 0 ↔ b < 0 ∨ (0 ≤ a ∧ a < b) := by
  by_cases hb : b < 0
  · simp [hb]
  · have hnn : 0 ≤ b := not_lt.mp hb
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = (n : ℤ) := ⟨b.toNat, (Int.toNat_of_nonneg hnn).symm⟩
    have hfac : (n.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmul : intChoose a (n : ℤ) = 0 ↔ (n.factorial : ℤ) * intChoose a (n : ℤ) = 0 :=
      ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_left hfac⟩
    rw [hmul, factorial_mul_intChoose_natCast, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_range, sub_eq_zero, hb, false_or]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr hi⟩
    · rintro ⟨ha0, han⟩
      refine ⟨a.toNat, ?_, (Int.toNat_of_nonneg ha0).symm⟩
      omega

/-- Whenever `0 ≤ a`, `intChoose a b` is nonnegative for every `b : ℤ`. -/
theorem intChoose_nonneg_of_nonneg {a : ℤ} (ha : 0 ≤ a) (b : ℤ) : 0 ≤ intChoose a b := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m : ℤ) := ⟨a.toNat, (Int.toNat_of_nonneg ha).symm⟩
  by_cases hb : b < 0
  · simp [hb]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = (k : ℤ) := ⟨b.toNat, (Int.toNat_of_nonneg (not_lt.mp hb)).symm⟩
    rw [intChoose_natCast]
    exact Nat.cast_nonneg _

/-- Upper-index negation formula for `intChoose`:
`intChoose (-a) n = (-1) ^ n * intChoose (a + n - 1) n`. -/
theorem intChoose_neg_left (a : ℤ) (n : ℕ) :
    intChoose (-a) (n : ℤ) = (-1 : ℤ) ^ n * intChoose (a + (n : ℤ) - 1) (n : ℤ) := by
  rw [intChoose_natCast_right, intChoose_natCast_right, Ring.choose_neg, Units.smul_def,
    Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- Exact reflection-symmetry characterization for `intChoose`:
`intChoose a b = intChoose a (a - b)` holds if and only if `0 ≤ a` or `a < b < 0`. -/
theorem intChoose_eq_sub_iff (a b : ℤ) :
    intChoose a b = intChoose a (a - b) ↔ 0 ≤ a ∨ (a < b ∧ b < 0) := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha, hcases⟩
    by_cases hb : 0 ≤ b
    · have hab : a - b < 0 := by omega
      have hzero : intChoose a b = 0 := by
        rw [heq, intChoose_of_neg a hab]
      rcases (intChoose_eq_zero_iff a b).mp hzero with hbn | ⟨ha0, _⟩ <;> omega
    · have hbn : b < 0 := not_le.mp hb
      have hba : b ≤ a := by
        by_contra hlt
        exact absurd hbn (not_lt.mpr (hcases (not_le.mp hlt)))
      have hzero : intChoose a (a - b) = 0 := by
        rw [← heq, intChoose_of_neg a hbn]
      rcases (intChoose_eq_zero_iff a (a - b)).mp hzero with hab | ⟨ha0, _⟩ <;> omega
  · rintro (ha | ⟨hab, hb⟩)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = (n : ℤ) := ⟨a.toNat, (Int.toNat_of_nonneg ha).symm⟩
      by_cases hb0 : b < 0
      · have hzero : intChoose (n : ℤ) ((n : ℤ) - b) = 0 :=
          (intChoose_eq_zero_iff (n : ℤ) ((n : ℤ) - b)).mpr (Or.inr ⟨ha, by omega⟩)
        rw [intChoose_of_neg _ hb0, hzero]
      · by_cases hbn : (n : ℤ) < b
        · have hzero : intChoose (n : ℤ) b = 0 :=
            (intChoose_eq_zero_iff (n : ℤ) b).mpr (Or.inr ⟨ha, hbn⟩)
          have hneg : (n : ℤ) - b < 0 := by omega
          rw [hzero, intChoose_of_neg _ hneg]
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = (k : ℤ) :=
            ⟨b.toNat, (Int.toNat_of_nonneg (not_lt.mp hb0)).symm⟩
          have hkn : k ≤ n := by omega
          have hsub : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
          rw [hsub, intChoose_natCast, intChoose_natCast, Nat.choose_symm hkn]
    · have hsub : a - b < 0 := by omega
      rw [intChoose_of_neg a hb, intChoose_of_neg a hsub]

/-- Reflection symmetry `intChoose a b = intChoose a (a - b)` for every nonnegative upper index
`0 ≤ a` and every `b : ℤ`. -/
theorem intChoose_eq_sub_of_nonneg {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    intChoose a b = intChoose a (a - b) :=
  (intChoose_eq_sub_iff a b).mpr (Or.inl ha)

/-- Universal Pascal identity `intChoose a (b - 1) + intChoose a b = intChoose (a + 1) b` for all
`a b : ℤ`. -/
theorem intChoose_sub_one_add (a b : ℤ) :
    intChoose a (b - 1) + intChoose a b = intChoose (a + 1) b :=
  ringChoose_sub_one_add a b

/-- Unconditional diagonal Pascal telescoping identity for `intChoose` across all `a b : ℤ` and
`N : ℕ`. -/
theorem intChoose_add_sum_range (a b : ℤ) (N : ℕ) :
    intChoose a (b - 1) + ∑ k ∈ Finset.range N, intChoose (a + (k : ℤ)) (b + (k : ℤ)) =
      intChoose (a + (N : ℤ)) (b + (N : ℤ) - 1) :=
  ringChoose_add_sum_range a b N

/-- Diagonal Pascal sum for `intChoose` when `c ≤ 0`: for every `m r : ℕ`,
`∑ s ∈ Finset.range (r + 1), intChoose (s + c + m - 1) (s + c) = intChoose (r + c + m) (r + c)`. -/
theorem sum_intChoose_add (m : ℕ) {c : ℤ} (hc : c ≤ 0) (r : ℕ) :
    ∑ s ∈ Finset.range (r + 1), intChoose ((s : ℤ) + c + (m : ℤ) - 1) ((s : ℤ) + c) =
      intChoose ((r : ℤ) + c + (m : ℤ)) ((r : ℤ) + c) := by
  have htel := intChoose_add_sum_range (c + (m : ℤ) - 1) c (r + 1)
  have hc1 : c - 1 < 0 := by omega
  rw [intChoose_of_neg _ hc1, zero_add] at htel
  calc
    ∑ s ∈ Finset.range (r + 1), intChoose ((s : ℤ) + c + (m : ℤ) - 1) ((s : ℤ) + c)
      = ∑ s ∈ Finset.range (r + 1), intChoose (c + (m : ℤ) - 1 + (s : ℤ)) (c + (s : ℤ)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 1 <;> ring
    _ = intChoose (c + (m : ℤ) - 1 + ((r + 1 : ℕ) : ℤ)) (c + ((r + 1 : ℕ) : ℤ) - 1) := htel
    _ = intChoose ((r : ℤ) + c + (m : ℤ)) ((r : ℤ) + c) := by
          congr 1 <;> push_cast <;> ring

/-- Exact necessary and sufficient condition for the unshifted diagonal Pascal identity:
for all `m r : ℕ` and `c : ℤ`, the sum equals `intChoose (r + c + m) (r + c)` if and only if
`c ≤ 0`. -/
theorem sum_intChoose_add_eq_iff (m r : ℕ) (c : ℤ) :
    (∑ s ∈ Finset.range (r + 1), intChoose ((s : ℤ) + c + (m : ℤ) - 1) ((s : ℤ) + c) =
      intChoose ((r : ℤ) + c + (m : ℤ)) ((r : ℤ) + c)) ↔ c ≤ 0 := by
  refine ⟨fun heq ↦ ?_, fun hc ↦ sum_intChoose_add m hc r⟩
  have htel := intChoose_add_sum_range (c + (m : ℤ) - 1) c (r + 1)
  have hsum :
      ∑ s ∈ Finset.range (r + 1), intChoose (c + (m : ℤ) - 1 + (s : ℤ)) (c + (s : ℤ)) =
        intChoose (c + (m : ℤ) - 1 + ((r + 1 : ℕ) : ℤ)) (c + ((r + 1 : ℕ) : ℤ) - 1) := by
    calc
      ∑ s ∈ Finset.range (r + 1), intChoose (c + (m : ℤ) - 1 + (s : ℤ)) (c + (s : ℤ))
        = ∑ s ∈ Finset.range (r + 1), intChoose ((s : ℤ) + c + (m : ℤ) - 1) ((s : ℤ) + c) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            congr 1 <;> ring
      _ = intChoose ((r : ℤ) + c + (m : ℤ)) ((r : ℤ) + c) := heq
      _ = intChoose (c + (m : ℤ) - 1 + ((r + 1 : ℕ) : ℤ)) (c + ((r + 1 : ℕ) : ℤ) - 1) := by
            congr 1 <;> push_cast <;> ring
  have hzero : intChoose (c + (m : ℤ) - 1) (c - 1) = 0 := by linarith
  rcases (intChoose_eq_zero_iff (c + (m : ℤ) - 1) (c - 1)).mp hzero with hc1 | ⟨_, hlt⟩ <;> omega

end IntChoose

/-! ### Inclusion–exclusion enumeration of exact-sum bounded weak compositions -/

section ExactBoundedWeakCompositions

/-- Whenever every coordinate capacity `b i` is at least the target total `a`, the capacity bound
is redundant and `boundedWeakCompositions b a` coincides with the set of all weak compositions
`boundedWeakCompositions (fun _ ↦ a) a`. -/
theorem boundedWeakCompositions_eq_const_self_of_forall_le {ι : Type*} [Fintype ι] {b : ι → ℕ}
    {a : ℕ} (hb : ∀ i, a ≤ b i) :
    boundedWeakCompositions b a = boundedWeakCompositions (fun _ : ι ↦ a) a := by
  ext x
  simp only [mem_boundedWeakCompositions_iff]
  refine ⟨fun ⟨_, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩,
    fun ⟨hle, hsum⟩ ↦ ⟨fun i ↦ (hle i).trans (hb i), hsum⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma card_boundedWeakCompositions_fin_succ_self (n a : ℕ) :
    #(boundedWeakCompositions (fun _ : Fin (n + 1) ↦ a) a) = (a + n).choose a := by
  induction n generalizing a with
  | zero =>
    have hset : boundedWeakCompositions (fun _ : Fin 1 ↦ a) a = {fun _ ↦ a} := by
      ext x
      simp only [mem_boundedWeakCompositions_iff, Fin.forall_fin_one, Fin.sum_univ_one,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hx⟩ ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ hx, fun h ↦ by simp [h]⟩
    rw [hset, Finset.card_singleton, add_zero, Nat.choose_self]
  | succ n ih =>
    let S : ℕ → Finset (Fin (n + 2) → ℕ) := fun k ↦
      (boundedWeakCompositions (fun _ : Fin (n + 1) ↦ a - k) (a - k)).image (Fin.cons k)
    have hpart :
        boundedWeakCompositions (fun _ : Fin (n + 2) ↦ a) a =
          (Finset.range (a + 1)).biUnion S := by
      ext x
      simp only [S, mem_boundedWeakCompositions_iff, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨hle, hsum⟩
        have hx0 : x 0 < a + 1 := Nat.lt_succ_of_le (hle 0)
        have htail_sum : ∑ i : Fin (n + 1), x i.succ = a - x 0 := by
          rw [Fin.sum_univ_succ] at hsum
          omega
        refine ⟨x 0, hx0, fun i ↦ x i.succ, ⟨fun j ↦ ?_, htail_sum⟩, Fin.cons_self_tail x⟩
        rw [← htail_sum]
        exact Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ x i.succ)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      · rintro ⟨k, hk, y, ⟨_, hysum⟩, rfl⟩
        have hsum : ∑ j : Fin (n + 2), Fin.cons k y j = a := by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          omega
        refine ⟨fun j ↦ ?_, hsum⟩
        rw [← hsum]
        exact Finset.single_le_sum (f := Fin.cons k y)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hdisj :
        ((Finset.range (a + 1) : Set ℕ)).PairwiseDisjoint S := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rcases Finset.mem_image.mp hx₁ with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨y₂, _, heq⟩
      have h0 := congrFun heq 0
      simpa using h0.symm
    rw [hpart, Finset.card_biUnion hdisj]
    have hcardS : ∀ k ∈ Finset.range (a + 1), #(S k) = (a - k + n).choose (a - k) := by
      intro k _
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (Fin.cons_right_injective (α := fun _ ↦ ℕ) k),
        ih (a - k)]
    rw [Finset.sum_congr rfl hcardS, ← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    have hreflect :
        ∑ j ∈ Finset.range (a + 1), (a - (a - j) + n).choose (a - (a - j)) =
          ∑ j ∈ Finset.range (a + 1), (j + n).choose n := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_sub_self hja, Nat.choose_symm_add]
    rw [hreflect, Nat.sum_range_add_choose]
    have hsymm : (a + n + 1).choose (n + 1) = (a + (n + 1)).choose a := by
      rw [show a + n + 1 = a + (n + 1) by omega]
      exact (Nat.choose_symm_add (a := a) (b := n + 1)).symm
    exact hsymm

/-- Stars-and-bars enumeration of unrestricted weak compositions of `a` indexed by any finite type
`ι` (including empty `ι`), expressed uniformly via `intChoose`:
`(#(boundedWeakCompositions (fun _ : ι ↦ a) a) : ℤ) = intChoose (a + Fintype.card ι - 1) a`. -/
theorem card_boundedWeakCompositions_const_self_int {ι : Type*} [Fintype ι] (a : ℕ) :
    (#(boundedWeakCompositions (fun _ : ι ↦ a) a) : ℤ) =
      intChoose ((a : ℤ) + (Fintype.card ι : ℤ) - 1) (a : ℤ) := by
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have hlt : ∑ _j : ι, a < a := by simpa using ha
      have hemp : boundedWeakCompositions (fun _ : ι ↦ a) a = ∅ :=
        boundedWeakCompositions_eq_empty_of_sum_lt hlt
      have hzero : intChoose ((a : ℤ) + 0 - 1) (a : ℤ) = 0 :=
        (intChoose_eq_zero_iff ((a : ℤ) + 0 - 1) (a : ℤ)).mpr (Or.inr ⟨by omega, by omega⟩)
      rw [hemp, Finset.card_empty, Nat.cast_zero, h0, Nat.cast_zero, hzero]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card ι = n + 1 := Nat.exists_eq_succ_of_ne_zero h0
    classical
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hn
    have hcard : #(boundedWeakCompositions (fun _ : ι ↦ a) a) = (a + n).choose a := by
      rw [← card_boundedWeakCompositions_equiv e.symm (fun _ : ι ↦ a) a]
      exact card_boundedWeakCompositions_fin_succ_self n a
    have harg : (a : ℤ) + (Fintype.card ι : ℤ) - 1 = ((a + n : ℕ) : ℤ) := by omega
    rw [hcard, harg, intChoose_natCast]

/-- Natural-number stars-and-bars cardinality formula for unrestricted weak compositions of `a`
on a nonempty finite index type `ι`. -/
theorem card_boundedWeakCompositions_const_self_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ℕ) :
    #(boundedWeakCompositions (fun _ : ι ↦ a) a) = (a + Fintype.card ι - 1).choose a := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hint := card_boundedWeakCompositions_const_self_int (ι := ι) a
  have harg : (a : ℤ) + (Fintype.card ι : ℤ) - 1 = ((a + Fintype.card ι - 1 : ℕ) : ℤ) := by omega
  rw [harg, intChoose_natCast] at hint
  exact Nat.cast_injective hint

/-- Natural-number stars-and-bars cardinality formula under `1 ≤ Fintype.card ι`. -/
theorem card_boundedWeakCompositions_const_self_of_card_pos {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) (a : ℕ) :
    #(boundedWeakCompositions (fun _ : ι ↦ a) a) = (a + Fintype.card ι - 1).choose a := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hι
  exact card_boundedWeakCompositions_const_self_nonempty a

private lemma card_lower_bound_weakCompositions {ι : Type*} [Fintype ι]
    (t : Finset ι) (b a : ℕ) (F : Finset (ι → ℕ))
    (hF : ∀ x, x ∈ F ↔ x ∈ boundedWeakCompositions (fun _ : ι ↦ a) a ∧ ∀ i ∈ t, b + 1 ≤ x i) :
    (#F : ℤ) =
      intChoose ((a : ℤ) - (#t : ℤ) * ((b : ℤ) + 1) + (Fintype.card ι : ℤ) - 1)
        ((a : ℤ) - (#t : ℤ) * ((b : ℤ) + 1)) := by
  classical
  by_cases hle : #t * (b + 1) ≤ a
  · let a' : ℕ := a - #t * (b + 1)
    have hbij : #F = #(boundedWeakCompositions (fun _ : ι ↦ a') a') := by
      refine Finset.card_bij
        (fun x _ i ↦ if i ∈ t then x i - (b + 1) else x i) ?_ ?_ ?_
      · intro x hx
        rcases (hF x).mp hx with ⟨hxU, hlow⟩
        rcases mem_boundedWeakCompositions_iff.mp hxU with ⟨_, hsum⟩
        have hite_sum : (∑ i : ι, if i ∈ t then b + 1 else 0) = #t * (b + 1) := by
          simp
        have hsum_split :
            (∑ i : ι, if i ∈ t then x i - (b + 1) else x i) + #t * (b + 1) = a := by
          have hpt :
              ∀ i : ι, (if i ∈ t then x i - (b + 1) else x i) + (if i ∈ t then b + 1 else 0) =
                x i := by
            intro i
            by_cases hi : i ∈ t
            · have hbi := hlow i hi
              simp [hi]
              omega
            · simp [hi]
          calc
            (∑ i : ι, if i ∈ t then x i - (b + 1) else x i) + #t * (b + 1)
              = (∑ i : ι, if i ∈ t then x i - (b + 1) else x i) +
                  ∑ i : ι, (if i ∈ t then b + 1 else 0) := by rw [hite_sum]
            _ = ∑ i : ι,
                  ((if i ∈ t then x i - (b + 1) else x i) + (if i ∈ t then b + 1 else 0)) :=
                (Finset.sum_add_distrib).symm
            _ = ∑ i : ι, x i := Finset.sum_congr rfl fun i _ ↦ hpt i
            _ = a := hsum
        have hsum' : (∑ i : ι, if i ∈ t then x i - (b + 1) else x i) = a' := by omega
        refine mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ ?_, hsum'⟩
        rw [← hsum']
        exact Finset.single_le_sum
          (f := fun k : ι ↦ if k ∈ t then x k - (b + 1) else x k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      · intro x₁ hx₁ x₂ hx₂ heq
        have hlow₁ := ((hF x₁).mp hx₁).2
        have hlow₂ := ((hF x₂).mp hx₂).2
        funext i
        have hi := congrFun heq i
        by_cases hit : i ∈ t
        · have h1 := hlow₁ i hit
          have h2 := hlow₂ i hit
          simp only [hit, ↓reduceIte] at hi
          omega
        · simpa [hit] using hi
      · intro z hz
        rcases mem_boundedWeakCompositions_iff.mp hz with ⟨_, hzsum⟩
        let x : ι → ℕ := fun i ↦ if i ∈ t then z i + (b + 1) else z i
        have hite_sum : (∑ i : ι, if i ∈ t then b + 1 else 0) = #t * (b + 1) := by
          simp
        have hxsum : ∑ i : ι, x i = a := by
          have hpt : ∀ i : ι, x i = z i + (if i ∈ t then b + 1 else 0) := by
            intro i
            by_cases hi : i ∈ t <;> simp [x, hi]
          calc
            ∑ i : ι, x i = ∑ i : ι, (z i + (if i ∈ t then b + 1 else 0)) :=
              Finset.sum_congr rfl fun i _ ↦ hpt i
            _ = (∑ i : ι, z i) + ∑ i : ι, (if i ∈ t then b + 1 else 0) :=
              Finset.sum_add_distrib
            _ = a' + #t * (b + 1) := by rw [hzsum, hite_sum]
            _ = a := Nat.sub_add_cancel hle
        have hxmem : x ∈ F := by
          refine (hF x).mpr ⟨mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ ?_, hxsum⟩,
            fun i hi ↦ ?_⟩
          · rw [← hxsum]
            exact Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          · simp [x, hi]
        refine ⟨x, hxmem, ?_⟩
        funext i
        by_cases hi : i ∈ t <;> simp [x, hi]
    rw [hbij, card_boundedWeakCompositions_const_self_int]
    have ha' : (a' : ℤ) = (a : ℤ) - (#t : ℤ) * ((b : ℤ) + 1) := by
      have : (#t * (b + 1) : ℕ) ≤ a := hle
      dsimp only [a']
      push_cast [this]
      ring
    rw [ha']
  · have hlt : a < #t * (b + 1) := not_le.mp hle
    have hemp : F = ∅ := by
      ext x
      simp only [hF, mem_boundedWeakCompositions_iff, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, hsum⟩ hlow
      have h1 : #t * (b + 1) ≤ ∑ i ∈ t, x i := by
        simpa using Finset.sum_le_sum fun i hi ↦ hlow i hi
      have h2 : ∑ i ∈ t, x i ≤ ∑ i : ι, x i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega
    have hneg : (a : ℤ) - (#t : ℤ) * ((b : ℤ) + 1) < 0 := by
      have : (a : ℤ) < ((#t * (b + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
      push_cast at this
      linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero, intChoose_of_neg _ hneg]

/-- Exact inclusion–exclusion cardinality formula for uniform-capacity bounded weak compositions
`boundedWeakCompositions (fun _ : ι ↦ b) a` over any finite index type `ι`:
`(#(boundedWeakCompositions (fun _ : ι ↦ b) a) : ℤ) = ∑ j ≤ |ι|, (-1)^j * C(|ι|, j) *
intChoose (a - j * (b + 1) + |ι| - 1) (a - j * (b + 1))`. -/
theorem card_boundedWeakCompositions_const_eq {ι : Type*} [Fintype ι] (b a : ℕ) :
    (#(boundedWeakCompositions (fun _ : ι ↦ b) a) : ℤ) =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (-1 : ℤ) ^ j * ((Fintype.card ι).choose j : ℤ) *
          intChoose ((a : ℤ) - (j : ℤ) * ((b : ℤ) + 1) + (Fintype.card ι : ℤ) - 1)
            ((a : ℤ) - (j : ℤ) * ((b : ℤ) + 1)) := by
  classical
  let U : Finset (ι → ℕ) := boundedWeakCompositions (fun _ : ι ↦ a) a
  let S : ι → Finset {x : ι → ℕ // x ∈ U} :=
    fun i ↦ Finset.univ.filter fun x ↦ b + 1 ≤ x.val i
  have hcompl :
      #((Finset.univ : Finset ι).inf fun i ↦ (S i)ᶜ) =
        #(boundedWeakCompositions (fun _ : ι ↦ b) a) := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      have hx' : ∀ i : ι, x.val i ≤ b := fun i ↦ by
        have hi := Finset.mem_inf.mp hx i (Finset.mem_univ i)
        have hnot : ¬ b + 1 ≤ x.val i := by simpa [S] using hi
        omega
      rcases mem_boundedWeakCompositions_iff.mp x.property with ⟨_, hsum⟩
      exact mem_boundedWeakCompositions_iff.mpr ⟨hx', hsum⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro y hy
      rcases mem_boundedWeakCompositions_iff.mp hy with ⟨hle, hsum⟩
      have hyU : y ∈ U := by
        refine mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ ?_, hsum⟩
        rw [← hsum]
        exact Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      refine ⟨⟨y, hyU⟩, Finset.mem_inf.mpr fun i _ ↦ ?_, rfl⟩
      have hnot : ¬ b + 1 ≤ y i := by
        have := hle i
        omega
      simpa [S] using hnot
  have hie := Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset ι) S
  rw [hcompl] at hie
  rw [hie]
  have hterms :
      ∑ t ∈ (Finset.univ : Finset ι).powerset, (-1 : ℤ) ^ #t * (#(t.inf S) : ℤ) =
        ∑ t ∈ (Finset.univ : Finset ι).powerset,
          (-1 : ℤ) ^ #t *
            intChoose ((a : ℤ) - (#t : ℤ) * ((b : ℤ) + 1) + (Fintype.card ι : ℤ) - 1)
              ((a : ℤ) - (#t : ℤ) * ((b : ℤ) + 1)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine card_lower_bound_weakCompositions t b a _ fun y ↦ ?_
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨y, hyU⟩, hyinf, rfl⟩
      refine ⟨hyU, fun i hi ↦ ?_⟩
      have h := Finset.mem_inf.mp hyinf i hi
      simpa [S] using h
    · rintro ⟨hyU, hlow⟩
      refine ⟨⟨y, hyU⟩, Finset.mem_inf.mpr fun i hi ↦ ?_, rfl⟩
      simpa [S] using hlow i hi
  rw [hterms,
    Finset.sum_powerset_apply_card (fun j : ℕ ↦
      (-1 : ℤ) ^ j *
        intChoose ((a : ℤ) - (j : ℤ) * ((b : ℤ) + 1) + (Fintype.card ι : ℤ) - 1)
          ((a : ℤ) - (j : ℤ) * ((b : ℤ) + 1))),
    Finset.card_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul]
  ring

/-- Truncated natural-number `Nat.choose` inclusion–exclusion formula for
`#(boundedWeakCompositions (fun _ : ι ↦ b) a)` over `0 ≤ j ≤ min |ι| (a / (b + 1))` when
`1 ≤ Fintype.card ι`. -/
theorem card_boundedWeakCompositions_const_eq_sum_min {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) (b a : ℕ) :
    (#(boundedWeakCompositions (fun _ : ι ↦ b) a) : ℤ) =
      ∑ j ∈ Finset.range (min (Fintype.card ι) (a / (b + 1)) + 1),
        (-1 : ℤ) ^ j * ((Fintype.card ι).choose j : ℤ) *
          (((a - j * (b + 1) + Fintype.card ι - 1).choose (a - j * (b + 1))) : ℤ) := by
  rw [card_boundedWeakCompositions_const_eq]
  have hsub :
      Finset.range (min (Fintype.card ι) (a / (b + 1)) + 1) ⊆
        Finset.range (Fintype.card ι + 1) := by
    refine Finset.range_mono ?_
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ a / (b + 1) := by
      have := Finset.mem_range.mp hj
      omega
    have hmul : j * (b + 1) ≤ a := (Nat.le_div_iff_mul_le (Nat.succ_pos b)).mp hjle
    have hpos_sum : 1 ≤ a - j * (b + 1) + Fintype.card ι := by omega
    have h1 : (a : ℤ) - (j : ℤ) * ((b : ℤ) + 1) + (Fintype.card ι : ℤ) - 1 =
        ((a - j * (b + 1) + Fintype.card ι - 1 : ℕ) : ℤ) := by
      push_cast [hpos_sum, hmul]
      ring
    have h2 : (a : ℤ) - (j : ℤ) * ((b : ℤ) + 1) = ((a - j * (b + 1) : ℕ) : ℤ) := by
      push_cast [hmul]
      ring
    rw [h1, h2, intChoose_natCast]
  · intro j hj hnot
    have hjdiv : a / (b + 1) < j := by
      have := Finset.mem_range.mp hj
      have := Finset.mem_range.not.mp hnot
      omega
    have hmul : a < j * (b + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mp hjdiv
    have hneg : (a : ℤ) - (j : ℤ) * ((b : ℤ) + 1) < 0 := by
      have : (a : ℤ) < ((j * (b + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hmul
      push_cast at this
      linarith
    simp [intChoose_of_neg _ hneg]

/-- Truncated natural-number `Nat.choose` inclusion–exclusion formula over
`0 ≤ j ≤ a / (b + 1)` with lower binomial index `Fintype.card ι - 1` when `1 ≤ Fintype.card ι`. -/
theorem card_boundedWeakCompositions_const_eq_sum_div {ι : Type*} [Fintype ι]
    (hι : 1 ≤ Fintype.card ι) (b a : ℕ) :
    (#(boundedWeakCompositions (fun _ : ι ↦ b) a) : ℤ) =
      ∑ j ∈ Finset.range (a / (b + 1) + 1),
        (-1 : ℤ) ^ j * ((Fintype.card ι).choose j : ℤ) *
          (((a - j * (b + 1) + Fintype.card ι - 1).choose (Fintype.card ι - 1)) : ℤ) := by
  rw [card_boundedWeakCompositions_const_eq_sum_min hι]
  have hsub :
      Finset.range (min (Fintype.card ι) (a / (b + 1)) + 1) ⊆
        Finset.range (a / (b + 1) + 1) := by
    refine Finset.range_mono ?_
    omega
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadd : a - j * (b + 1) + Fintype.card ι - 1 =
        (a - j * (b + 1)) + (Fintype.card ι - 1) := by omega
    rw [hadd, Nat.choose_symm_add]
  · intro j hj hnot
    have hjgt : Fintype.card ι < j := by
      have := Finset.mem_range.mp hj
      have := Finset.mem_range.not.mp hnot
      omega
    simp [Nat.choose_eq_zero_of_lt hjgt]

end ExactBoundedWeakCompositions

/-! ### Cumulative bounded weak compositions and polynomial finite-difference identity -/

section CumulativeBoundedWeakCompositions

/-- The finite set of cumulative capacity-bounded weak compositions `x : ι → ℕ` with strict
coordinate upper bound `∀ i, x i < q` and signed total-sum bound `(∑ i, x i : ℤ) ≤ r`. -/
noncomputable def boundedWeakCompositionsLE {ι : Type*} [Fintype ι] (q : ℕ) (r : ℤ) :
    Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ Finset.range q).filter fun x ↦ (∑ i, x i : ℤ) ≤ r

/-- Explicit `Fintype.piFinset`-filter formula for `Combinatorics.boundedWeakCompositionsLE`. -/
theorem boundedWeakCompositionsLE_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (r : ℤ) :
    boundedWeakCompositionsLE (ι := ι) q r =
      (Fintype.piFinset fun _ : ι ↦ Finset.range q).filter fun x ↦ (∑ i, x i : ℤ) ≤ r := by
  ext x
  classical
  simp [boundedWeakCompositionsLE]

/-- Membership characterization for `Combinatorics.boundedWeakCompositionsLE`: coordinate bounds
`∀ i, x i < q` together with total-sum inequality `(∑ i, x i : ℤ) ≤ r`. -/
@[simp, grind =]
theorem mem_boundedWeakCompositionsLE_iff {ι : Type*} [Fintype ι] {q : ℕ} {r : ℤ} {x : ι → ℕ} :
    x ∈ boundedWeakCompositionsLE q r ↔ (∀ i, x i < q) ∧ (∑ i, x i : ℤ) ≤ r := by
  classical
  simp [boundedWeakCompositionsLE]

/-- Whenever `r < 0`, `boundedWeakCompositionsLE q r` is empty. -/
@[simp]
theorem boundedWeakCompositionsLE_of_neg {ι : Type*} [Fintype ι] (q : ℕ) {r : ℤ} (hr : r < 0) :
    boundedWeakCompositionsLE (ι := ι) q r = ∅ := by
  ext x
  simp only [mem_boundedWeakCompositionsLE_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hsum
  rw [← Nat.cast_sum] at hsum
  have hnn : (0 : ℤ) ≤ ((∑ i, x i : ℕ) : ℤ) := Nat.cast_nonneg _
  omega

/-- At alphabet size `q = 0` over a nonempty index type `ι`, `boundedWeakCompositionsLE 0 r` is
empty. -/
@[simp]
theorem boundedWeakCompositionsLE_zero_left {ι : Type*} [Fintype ι] [Nonempty ι] (r : ℤ) :
    boundedWeakCompositionsLE (ι := ι) 0 r = ∅ := by
  ext x
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simp only [mem_boundedWeakCompositionsLE_iff, Nat.not_lt_zero, Finset.notMem_empty, iff_false,
    not_and]
  intro hall
  exact (hall i₀).elim

/-- At threshold `r = 0` and alphabet size `1 ≤ q`, `boundedWeakCompositionsLE q 0` consists
solely of the zero function `0`. -/
theorem boundedWeakCompositionsLE_zero_right {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 ≤ q) :
    boundedWeakCompositionsLE (ι := ι) q 0 = {0} := by
  ext x
  simp only [mem_boundedWeakCompositionsLE_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsum⟩
    rw [← Nat.cast_sum] at hsum
    have hz : ∑ i, x i = 0 := by omega
    funext i
    exact Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)
  · rintro rfl
    exact ⟨fun _ ↦ hq, by simp⟩

/-- Monotonicity of `boundedWeakCompositionsLE q r` in the upper sum threshold `r : ℤ`. -/
theorem boundedWeakCompositionsLE_mono_right {ι : Type*} [Fintype ι] (q : ℕ) {r₁ r₂ : ℤ}
    (hr : r₁ ≤ r₂) :
    boundedWeakCompositionsLE (ι := ι) q r₁ ⊆ boundedWeakCompositionsLE (ι := ι) q r₂ := by
  intro x hx
  rcases mem_boundedWeakCompositionsLE_iff.mp hx with ⟨hlt, hsum⟩
  exact mem_boundedWeakCompositionsLE_iff.mpr ⟨hlt, hsum.trans hr⟩

/-- Reindexing invariance of `#(boundedWeakCompositionsLE q r)` along an equivalence `e : ι ≃ κ`. -/
theorem card_boundedWeakCompositionsLE_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (q : ℕ) (r : ℤ) :
    #(boundedWeakCompositionsLE (ι := ι) q r) = #(boundedWeakCompositionsLE (ι := κ) q r) := by
  refine Finset.card_bij (fun x _ ↦ x ∘ e.symm) ?_ ?_ ?_
  · intro x hx
    rcases mem_boundedWeakCompositionsLE_iff.mp hx with ⟨hlt, hsum⟩
    refine mem_boundedWeakCompositionsLE_iff.mpr ⟨fun k ↦ hlt (e.symm k), ?_⟩
    have hsum_eq : ∑ k : κ, (x (e.symm k) : ℤ) = ∑ i : ι, (x i : ℤ) :=
      Fintype.sum_equiv e.symm (fun k ↦ (x (e.symm k) : ℤ)) (fun i ↦ (x i : ℤ)) fun _ ↦ rfl
    exact (le_of_eq hsum_eq).trans hsum
  · intro x₁ _ x₂ _ h
    funext i
    simpa using congrFun h (e i)
  · intro y hy
    rcases mem_boundedWeakCompositionsLE_iff.mp hy with ⟨hlt, hsum⟩
    refine ⟨y ∘ e, mem_boundedWeakCompositionsLE_iff.mpr ⟨fun i ↦ hlt (e i), ?_⟩, ?_⟩
    · have hsum_eq : ∑ i : ι, (y (e i) : ℤ) = ∑ k : κ, (y k : ℤ) :=
        Fintype.sum_equiv e (fun i ↦ (y (e i) : ℤ)) (fun k ↦ (y k : ℤ)) fun _ ↦ rfl
      exact (le_of_eq hsum_eq).trans hsum
    · funext k
      simp

/-- Above full box capacity `|ι| * (q - 1)` for `1 ≤ q`, every tuple in `{0, …, q - 1}^ι` satisfies
the sum constraint, so `boundedWeakCompositionsLE q r` equals the full box `Fintype.piFinset`. -/
theorem boundedWeakCompositionsLE_eq_piFinset_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 1 ≤ q) {r : ℤ} (hr : ((Fintype.card ι * (q - 1) : ℕ) : ℤ) ≤ r) :
    boundedWeakCompositionsLE (ι := ι) q r = Fintype.piFinset fun _ : ι ↦ Finset.range q := by
  ext x
  simp only [mem_boundedWeakCompositionsLE_iff, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_left_iff_imp]
  intro hlt
  have hsum_nat : ∑ i : ι, x i ≤ Fintype.card ι * (q - 1) := by
    calc
      ∑ i : ι, x i ≤ ∑ _i : ι, (q - 1) := Finset.sum_le_sum fun i _ ↦ by
        have := hlt i
        omega
      _ = Fintype.card ι * (q - 1) := by simp
  rw [← Nat.cast_sum]
  exact (Int.ofNat_le.mpr hsum_nat).trans hr

/-- Above full box capacity `|ι| * (q - 1)` for `1 ≤ q`, `#(boundedWeakCompositionsLE q r)` equals
`q ^ Fintype.card ι`. -/
theorem card_boundedWeakCompositionsLE_of_le {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 ≤ q) {r : ℤ}
    (hr : ((Fintype.card ι * (q - 1) : ℕ) : ℤ) ≤ r) :
    #(boundedWeakCompositionsLE (ι := ι) q r) = q ^ Fintype.card ι := by
  classical
  rw [boundedWeakCompositionsLE_eq_piFinset_of_le hq hr, Fintype.card_piFinset]
  simp

/-- For `1 ≤ q` and `0 ≤ r`, `boundedWeakCompositionsLE q r` decomposes as the disjoint union of
the exact-sum slices `boundedWeakCompositions (fun _ ↦ q - 1) s` for `0 ≤ s ≤ r.toNat`. -/
theorem boundedWeakCompositionsLE_eq_biUnion {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 ≤ q) {r : ℤ}
    (hr : 0 ≤ r) :
    boundedWeakCompositionsLE (ι := ι) q r =
      (Finset.range (r.toNat + 1)).biUnion
        fun s ↦ boundedWeakCompositions (fun _ : ι ↦ q - 1) s := by
  ext x
  simp only [mem_boundedWeakCompositionsLE_iff, Finset.mem_biUnion, Finset.mem_range,
    mem_boundedWeakCompositions_iff, ← Nat.cast_sum]
  constructor
  · rintro ⟨hlt, hsum⟩
    refine ⟨∑ i, x i, ?_, fun i ↦ ?_, rfl⟩
    · omega
    · have := hlt i
      omega
  · rintro ⟨s, hs, hle, hsum⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := hle i
      omega
    · omega

/-- For `1 ≤ q` and `0 ≤ r`, `#(boundedWeakCompositionsLE q r)` equals the sum of
`#(boundedWeakCompositions (fun _ ↦ q - 1) s)` over `0 ≤ s ≤ r.toNat`. -/
theorem card_boundedWeakCompositionsLE_eq_sum {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 ≤ q)
    {r : ℤ} (hr : 0 ≤ r) :
    #(boundedWeakCompositionsLE (ι := ι) q r) =
      ∑ s ∈ Finset.range (r.toNat + 1), #(boundedWeakCompositions (fun _ : ι ↦ q - 1) s) := by
  rw [boundedWeakCompositionsLE_eq_biUnion hq hr, Finset.card_biUnion]
  intro s₁ _ s₂ _ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [← (mem_boundedWeakCompositions_iff.mp hx₁).2, ← (mem_boundedWeakCompositions_iff.mp hx₂).2]

/-- Closed-form inclusion–exclusion formula for cumulative bounded weak compositions
`boundedWeakCompositionsLE q r` across all `1 ≤ q` and all `r : ℤ` (both `r < 0` and `0 ≤ r`,
including above total capacity):
`(#(boundedWeakCompositionsLE q r) : ℤ) = ∑ j ≤ |ι|, (-1)^j * C(|ι|, j) *
intChoose (|ι| + r - j * q) (r - j * q)`. -/
theorem card_boundedWeakCompositionsLE_eq {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 ≤ q) (r : ℤ) :
    (#(boundedWeakCompositionsLE (ι := ι) q r) : ℤ) =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (-1 : ℤ) ^ j * ((Fintype.card ι).choose j : ℤ) *
          intChoose ((Fintype.card ι : ℤ) + r - (j : ℤ) * (q : ℤ)) (r - (j : ℤ) * (q : ℤ)) := by
  by_cases hr : r < 0
  · rw [boundedWeakCompositionsLE_of_neg q hr, Finset.card_empty, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hneg : r - (j : ℤ) * (q : ℤ) < 0 := by
      have hjq : (0 : ℤ) ≤ (j : ℤ) * (q : ℤ) :=
        mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg q)
      linarith
    simp [intChoose_of_neg _ hneg]
  · have hnn : 0 ≤ r := not_lt.mp hr
    obtain ⟨ν, rfl⟩ : ∃ ν : ℕ, r = (ν : ℤ) := ⟨r.toNat, (Int.toNat_of_nonneg hnn).symm⟩
    rw [card_boundedWeakCompositionsLE_eq_sum hq hnn, Int.toNat_natCast, Nat.cast_sum]
    have hslice :
        ∀ s ∈ Finset.range (ν + 1),
          (#(boundedWeakCompositions (fun _ : ι ↦ q - 1) s) : ℤ) =
            ∑ j ∈ Finset.range (Fintype.card ι + 1),
              (-1 : ℤ) ^ j * ((Fintype.card ι).choose j : ℤ) *
                intChoose ((s : ℤ) + (-(j : ℤ) * (q : ℤ)) + (Fintype.card ι : ℤ) - 1)
                  ((s : ℤ) + (-(j : ℤ) * (q : ℤ))) := by
      intro s _
      rw [card_boundedWeakCompositions_const_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq1 : ((q - 1 : ℕ) : ℤ) + 1 = (q : ℤ) := by omega
      rw [hq1]
      congr 1
      congr 1 <;> ring
    rw [Finset.sum_congr rfl hslice, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hc : -(j : ℤ) * (q : ℤ) ≤ 0 := by
      have hjq : (0 : ℤ) ≤ (j : ℤ) * (q : ℤ) :=
        mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg q)
      linarith
    rw [sum_intChoose_add (Fintype.card ι) hc ν]
    congr 1
    congr 1 <;> ring

/-- Truncated natural-number `Nat.choose` formula for `#(boundedWeakCompositionsLE q (r : ℤ))`
when `1 ≤ q` and `r : ℕ`, summing over `0 ≤ j ≤ r / q`. -/
theorem card_boundedWeakCompositionsLE_natCast_eq_sum_div {ι : Type*} [Fintype ι] {q : ℕ}
    (hq : 1 ≤ q) (r : ℕ) :
    (#(boundedWeakCompositionsLE (ι := ι) q (r : ℤ)) : ℤ) =
      ∑ j ∈ Finset.range (r / q + 1),
        (-1 : ℤ) ^ j * ((Fintype.card ι).choose j : ℤ) *
          (((Fintype.card ι + (r - j * q)).choose (r - j * q)) : ℤ) := by
  rw [card_boundedWeakCompositionsLE_eq hq (r : ℤ)]
  by_cases hle : r / q ≤ Fintype.card ι
  · have hsub : Finset.range (r / q + 1) ⊆ Finset.range (Fintype.card ι + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j * q ≤ r :=
        (Nat.le_div_iff_mul_le hq).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have h1 : (Fintype.card ι : ℤ) + (r : ℤ) - (j : ℤ) * (q : ℤ) =
          ((Fintype.card ι + (r - j * q) : ℕ) : ℤ) := by
        push_cast [hjq]
        ring
      have h2 : (r : ℤ) - (j : ℤ) * (q : ℤ) = ((r - j * q : ℕ) : ℤ) := by
        push_cast [hjq]
        ring
      rw [h1, h2, intChoose_natCast]
    · intro j _ hnot
      have hjgt : r / q < j := by
        have := Finset.mem_range.not.mp hnot
        omega
      have hmul : r < j * q := (Nat.div_lt_iff_lt_mul hq).mp hjgt
      have hneg : (r : ℤ) - (j : ℤ) * (q : ℤ) < 0 := by
        have : (r : ℤ) < ((j * q : ℕ) : ℤ) := Int.ofNat_lt.mpr hmul
        push_cast at this
        linarith
      simp [intChoose_of_neg _ hneg]
  · have hsub : Finset.range (Fintype.card ι + 1) ⊆ Finset.range (r / q + 1) :=
      Finset.range_mono (by omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j * q ≤ r :=
        (Nat.le_div_iff_mul_le hq).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have h1 : (Fintype.card ι : ℤ) + (r : ℤ) - (j : ℤ) * (q : ℤ) =
          ((Fintype.card ι + (r - j * q) : ℕ) : ℤ) := by
        push_cast [hjq]
        ring
      have h2 : (r : ℤ) - (j : ℤ) * (q : ℤ) = ((r - j * q : ℕ) : ℤ) := by
        push_cast [hjq]
        ring
      rw [h1, h2, intChoose_natCast]
    · intro j _ hnot
      have hjgt : Fintype.card ι < j := by
        have := Finset.mem_range.not.mp hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hjgt]

private lemma sum_alternating_choose_intChoose_eq_pow_of_ge {n q ν : ℕ} (hq : 1 ≤ q)
    (hν : n * (q - 1) ≤ ν) :
    ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * (n.choose j : ℤ) *
        intChoose ((n : ℤ) + (ν : ℤ) - (j : ℤ) * (q : ℤ)) (n : ℤ) = (q : ℤ) ^ n := by
  have hcard := card_boundedWeakCompositionsLE_eq (ι := Fin n) hq (ν : ℤ)
  have hfull : #(boundedWeakCompositionsLE (ι := Fin n) q (ν : ℤ)) = q ^ n := by
    simpa [Fintype.card_fin] using
      card_boundedWeakCompositionsLE_of_le (ι := Fin n) hq
        (by simpa [Fintype.card_fin] using (Int.ofNat_le.mpr hν))
  rw [hfull, Fintype.card_fin, Nat.cast_pow] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hA : 0 ≤ (n : ℤ) + (ν : ℤ) - (j : ℤ) * (q : ℤ) := by
    have hmul : j * q ≤ n * q := Nat.mul_le_mul_right q hjle
    have hnq : n + n * (q - 1) = n * q := by
      cases q with
      | zero => omega
      | succ q' =>
        simp [Nat.mul_succ, Nat.add_comm]
    have hle_nat : j * q ≤ n + ν := by omega
    have hle_int : ((j * q : ℕ) : ℤ) ≤ ((n + ν : ℕ) : ℤ) := Int.ofNat_le.mpr hle_nat
    push_cast at hle_int
    linarith
  have hsymm := intChoose_eq_sub_of_nonneg hA ((ν : ℤ) - (j : ℤ) * (q : ℤ))
  have hdiff : ((n : ℤ) + (ν : ℤ) - (j : ℤ) * (q : ℤ)) - ((ν : ℤ) - (j : ℤ) * (q : ℤ)) =
      (n : ℤ) := by ring
  rw [hsymm, hdiff]

private lemma polynomial_eval_sum_range (m : ℕ) (g : ℕ → Polynomial ℤ) (x : ℤ) :
    (∑ j ∈ Finset.range m, g j).eval x = ∑ j ∈ Finset.range m, (g j).eval x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]

/-- Polynomial finite-difference binomial identity over `ℤ`: for all `n q : ℕ` and all `r : ℤ`,
`∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * intChoose (n + r - j * q) n =
(q : ℤ) ^ n`. -/
theorem sum_alternating_choose_intChoose_eq_pow (n q : ℕ) (r : ℤ) :
    ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * (n.choose j : ℤ) *
        intChoose ((n : ℤ) + r - (j : ℤ) * (q : ℤ)) (n : ℤ) = (q : ℤ) ^ n := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · push_cast
      have hconst :
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ j * (n.choose j : ℤ) * intChoose ((n : ℤ) + r - (j : ℤ) * 0) (n : ℤ) =
            (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ)) *
              intChoose ((n : ℤ) + r) (n : ℤ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      rw [hconst, Int.alternating_sum_range_choose_of_ne (Nat.ne_of_gt hn), zero_mul,
        zero_pow (Nat.ne_of_gt hn)]
  · let P : Polynomial ℤ :=
      (∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) *
          (descPochhammer ℤ n).comp (Polynomial.C ((n : ℤ) - (j : ℤ) * (q : ℤ)) + Polynomial.X)) -
        Polynomial.C ((n.factorial : ℤ) * (q : ℤ) ^ n)
    have heval : ∀ x : ℤ,
        P.eval x =
          (n.factorial : ℤ) *
            (∑ j ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ j * (n.choose j : ℤ) *
                intChoose ((n : ℤ) + x - (j : ℤ) * (q : ℤ)) (n : ℤ)) -
            (n.factorial : ℤ) * (q : ℤ) ^ n := by
      intro x
      dsimp only [P]
      rw [Polynomial.eval_sub, polynomial_eval_sum_range, Polynomial.eval_C, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_C, Polynomial.eval_X]
      have harg : (n : ℤ) - (j : ℤ) * (q : ℤ) + x = (n : ℤ) + x - (j : ℤ) * (q : ℤ) := by ring
      rw [harg, descPochhammer_eval_eq_prod_range, ← factorial_mul_intChoose_natCast]
      ring
    have hinf : Set.Infinite {x : ℤ | P.IsRoot x} := by
      let f : ℕ → ℤ := fun m ↦ ((n * (q - 1) + m : ℕ) : ℤ)
      have hinj : Function.Injective f := by
        intro m₁ m₂ hm
        have := Int.ofNat.inj hm
        omega
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨m, rfl⟩
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, heval]
      have hge : n * (q - 1) ≤ n * (q - 1) + m := Nat.le_add_right _ _
      rw [sum_alternating_choose_intChoose_eq_pow_of_ge hq hge, sub_self]
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
    have hr0 : P.eval r = 0 := by simp [hP0]
    rw [heval r, sub_eq_zero] at hr0
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hr0

end CumulativeBoundedWeakCompositions

/-! ### Concrete witnesses -/

/-- Concrete integer witness for `Combinatorics.intChoose`:
1. `intChoose (-3) 2 = 6` while `intChoose (-3) (-5) = 0`, witnessing upper-index negation and
   failure of reflection symmetry when `a < 0 ≤ b`;
2. `intChoose (-3) (-1) = 0 = intChoose (-3) (-2)`, witnessing the negative-index symmetry regime
   `a < b < 0` in `intChoose_eq_sub_iff`;
3. `intChoose 2 4 = 0`, witnessing vanishing on `0 ≤ a < b`;
4. At `m = 0`, `c = 1 > 0`, and `r = 1`, the diagonal sum `∑ s ∈ range 2, intChoose s (s + 1) = 0`
   differs from `intChoose 2 2 = 1`, witnessing sharpness of `c ≤ 0` in `sum_intChoose_add`. -/
private theorem exists_intChoose_witness :
    intChoose (-3) 2 = 6 ∧
      intChoose (-3) (-3 - 2) = 0 ∧
      intChoose (-3) 2 ≠ intChoose (-3) (-3 - 2) ∧
      intChoose (-3) (-1) = intChoose (-3) (-3 - (-1)) ∧
      intChoose 2 4 = 0 ∧
      (∑ s ∈ Finset.range 2, intChoose ((s : ℤ) + 1 + 0 - 1) ((s : ℤ) + 1)) = 0 ∧
      intChoose (1 + 1 + 0) (1 + 1) = 1 := by
  have hneg3_2 : intChoose (-3) 2 = 6 := by
    change intChoose (-3) ((2 : ℕ) : ℤ) = 6
    rw [intChoose_neg_left]
    have harg : (3 : ℤ) + ((2 : ℕ) : ℤ) - 1 = ((4 : ℕ) : ℤ) := by norm_num
    rw [harg, intChoose_natCast]
    decide
  have h2_4 : intChoose 2 4 = 0 :=
    (intChoose_eq_zero_iff 2 4).mpr (Or.inr ⟨by omega, by omega⟩)
  have h0_1 : intChoose 0 1 = 0 :=
    (intChoose_eq_zero_iff 0 1).mpr (Or.inr ⟨by omega, by omega⟩)
  have h1_2 : intChoose 1 2 = 0 :=
    (intChoose_eq_zero_iff 1 2).mpr (Or.inr ⟨by omega, by omega⟩)
  have h2_2 : intChoose 2 2 = 1 := by
    simpa using intChoose_natCast 2 2
  refine ⟨hneg3_2, by simp, by rw [hneg3_2]; simp, by simp, h2_4, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0_1, h1_2]
  · simpa using h2_2

/-- Concrete enumerative and polynomial-identity witness on the nontrivial index type `Fin 3` with
alphabet size `q = 3` (coordinate capacity `b = 2`):
1. Unrestricted weak compositions of `4` in `3` parts have count `15`, whereas bounding each part
   by `2` leaves `6` compositions (`15 - 9 = 6`);
2. Cumulative `3`-bounded weak compositions have count `0` at `r = -1`, `17` at `r = 3`
   (`20 - 3 = 17`), and `27 = 3 ^ 3` at full capacity `r = 6`;
3. At `n = 2`, `q = 3`, and `r = -5` (where all three upper indices `-3, -6, -9` are negative),
   the alternating polynomial sum evaluates to `6 - 42 + 45 = 9 = 3 ^ 2`. -/
private theorem exists_boundedCompositionFormula_witness_fin_three :
    Nontrivial (Fin 3) ∧
      #(boundedWeakCompositions (fun _ : Fin 3 ↦ 4) 4) = 15 ∧
      #(boundedWeakCompositions (fun _ : Fin 3 ↦ 2) 4) = 6 ∧
      #(boundedWeakCompositionsLE (ι := Fin 3) 3 (-1)) = 0 ∧
      #(boundedWeakCompositionsLE (ι := Fin 3) 3 3) = 17 ∧
      #(boundedWeakCompositionsLE (ι := Fin 3) 3 6) = 27 ∧
      (∑ j ∈ Finset.range 3,
        (-1 : ℤ) ^ j * ((2 : ℕ).choose j : ℤ) *
          intChoose ((2 : ℤ) + (-5) - (j : ℤ) * 3) 2) = 9 := by
  have hunr : #(boundedWeakCompositions (fun _ : Fin 3 ↦ 4) 4) = 15 := by
    rw [card_boundedWeakCompositions_const_self_nonempty 4, Fintype.card_fin]
    decide
  have hbnd : #(boundedWeakCompositions (fun _ : Fin 3 ↦ 2) 4) = 6 := by
    have h := card_boundedWeakCompositions_const_eq_sum_div (ι := Fin 3) (by simp) 2 4
    rw [Fintype.card_fin] at h
    have h6 : (#(boundedWeakCompositions (fun _ : Fin 3 ↦ 2) 4) : ℤ) = 6 := by
      rw [h]
      decide
    exact_mod_cast h6
  have hle_neg : #(boundedWeakCompositionsLE (ι := Fin 3) 3 (-1)) = 0 := by
    simp
  have hle_3 : #(boundedWeakCompositionsLE (ι := Fin 3) 3 3) = 17 := by
    have hq : 1 ≤ (3 : ℕ) := by decide
    have h := card_boundedWeakCompositionsLE_natCast_eq_sum_div (ι := Fin 3) hq 3
    rw [Fintype.card_fin] at h
    have h17 : (#(boundedWeakCompositionsLE (ι := Fin 3) 3 ((3 : ℕ) : ℤ)) : ℤ) = 17 := by
      rw [h]
      decide
    exact_mod_cast h17
  have hle_6 : #(boundedWeakCompositionsLE (ι := Fin 3) 3 6) = 27 := by
    have hq : 1 ≤ (3 : ℕ) := by decide
    have h := card_boundedWeakCompositionsLE_of_le (ι := Fin 3) hq (r := 6) (by simp)
    simpa using h
  have hpoly :
      (∑ j ∈ Finset.range 3,
        (-1 : ℤ) ^ j * ((2 : ℕ).choose j : ℤ) *
          intChoose ((2 : ℤ) + (-5) - (j : ℤ) * 3) 2) = 9 := by
    simpa using sum_alternating_choose_intChoose_eq_pow 2 3 (-5)
  exact ⟨inferInstance, hunr, hbnd, hle_neg, hle_3, hle_6, hpoly⟩

end Combinatorics
