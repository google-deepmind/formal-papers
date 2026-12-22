module

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.Set.Card
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Computability.AutomaticSequence.Cobham
import TauCeti.Data.Nat.Digits

/-!
# The Thue–Morse Sequence and Prouhet–Thue–Morse Power-Sum Identities

This module develops the binary Thue–Morse sequence `TauCeti.thueMorse : ℕ → Bool` and its
`±1`-valued companion `TauCeti.thueMorseSign : ℕ → ℤ`, establishing:
1. **Binary recurrences and dyadic block laws**: evaluation at `0`, `1`, `2 * n`, `2 * n + 1`,
   `2 ^ m * n`, `2 ^ m`, and `2 ^ m + r` (`r < 2 ^ m`), together with `(-1) ^ (Nat.digits 2 n).sum`
   characterization of `thueMorseSign`.
2. **Prolongable `2`-uniform morphism, exact `2`-kernel, and `2`-automaticity**:
   `thueMorseMorphism.fixedPoint false = thueMorse` for the `2`-letter prolongable Thue–Morse
   morphism `TauCeti.thueMorseMorphism`, and
   `kernel 2 thueMorse = {thueMorse, fun n ↦ !thueMorse n}` of cardinality `2`, yielding
   `IsAutomatic 2 thueMorse` and `IsAutomatic 2 thueMorseSign`.
3. **Non-periodicity and Cobham base dependence**: `thueMorse` is not eventually periodic and
   hence is not `b`-automatic in any base `b ≥ 2` multiplicatively independent of `2` (in
   particular, in any odd base `b ≥ 3`).
4. **Prouhet–Thue–Morse equal-power-sum identities and degree sharpness**: in any commutative ring
   `R`, `∑ n ∈ Finset.range (2 ^ N), (thueMorseSign n : R) * (α + n * β) ^ d = 0` for all `d < N`,
   giving equal `d`-th power sums over the `false` and `true` fibers of `thueMorse`, while at the
   critical degree `d = N` one has
   `∑ n ∈ Finset.range (2 ^ N), thueMorseSign n * (n : ℤ) ^ N = (-1) ^ N * 2 ^ (N.choose 2) * N!`.

## Main declarations

- `TauCeti.thueMorse`, `TauCeti.thueMorse_def`, `TauCeti.thueMorseSign`,
  `TauCeti.thueMorseSign_def`: the Boolean and `±1`-valued Thue–Morse sequences.
- `TauCeti.thueMorse_zero`, `TauCeti.thueMorse_one`, `TauCeti.thueMorse_two_mul`,
  `TauCeti.thueMorse_two_mul_add_one`, `TauCeti.thueMorse_two_pow_mul`,
  `TauCeti.thueMorse_two_pow_add`, `TauCeti.thueMorse_two_pow`: binary and dyadic recurrences.
- `TauCeti.thueMorseSign_zero`, `TauCeti.thueMorseSign_one`, `TauCeti.thueMorseSign_two_mul`,
  `TauCeti.thueMorseSign_two_mul_add_one`, `TauCeti.thueMorseSign_eq_neg_one_pow`,
  `TauCeti.thueMorseSign_sq`, `TauCeti.abs_thueMorseSign`, `TauCeti.thueMorseSign_two_pow_mul`,
  `TauCeti.thueMorseSign_two_pow_add`, `TauCeti.thueMorseSign_two_pow`: sign laws.
- `TauCeti.thueMorseMorphism`, `TauCeti.thueMorseMorphism_def`,
  `TauCeti.thueMorseMorphism_block`, `TauCeti.thueMorseMorphism_block_zero`,
  `TauCeti.thueMorseMorphism_block_one`, `TauCeti.isProlongable_thueMorseMorphism`,
  `TauCeti.fixedPoint_thueMorseMorphism`, `TauCeti.fixedPoint_thueMorseMorphism_apply`:
  prolongable `2`-uniform Thue–Morse morphism and fixed-point presentation.
- `TauCeti.kernel_thueMorse`, `TauCeti.ncard_kernel_thueMorse`, `TauCeti.isAutomatic_thueMorse`,
  `TauCeti.isAutomatic_thueMorseSign`: exact `2`-kernel and `2`-automaticity.
- `TauCeti.not_eventually_periodic_thueMorse`,
  `TauCeti.not_isAutomatic_thueMorse_of_mulIndep`,
  `TauCeti.not_isAutomatic_thueMorse_of_odd`: non-eventual-periodicity and base dependence.
- `TauCeti.sum_thueMorseSign_mul_add_pow_eq_zero`, `TauCeti.sum_thueMorseSign_mul_pow_eq_zero`,
  `TauCeti.sum_filter_not_thueMorse_add_pow_eq`, `TauCeti.sum_filter_not_thueMorse_pow_eq`,
  `TauCeti.sum_thueMorseSign_mul_pow_self`,
  `TauCeti.sum_thueMorseSign_mul_pow_self_ne_zero`: Prouhet–Thue–Morse identities and sharpness.

## References

* Zhi-Xiong Wen, Wen Wu, Jie-Meng Zhang, *On the regular sum-free sets*, arXiv:1405.6493 (2014)
  (source licensed under CC BY 3.0).
-/

public section

namespace TauCeti

/-! ### Definitions, binary recurrences, and dyadic block laws -/

/-- The **Thue–Morse sequence** `t : ℕ → Bool`, assigning to each `n : ℕ` the parity modulo `2`
of the sum `(Nat.digits 2 n).sum` of the binary digits of `n`. -/
def thueMorse (n : ℕ) : Bool :=
  decide ((Nat.digits 2 n).sum % 2 = 1)

/-- The `±1`-valued **Thue–Morse sign sequence** `ε_TM : ℕ → ℤ`, equal to `-1` when `thueMorse n`
is `true` and `1` when `thueMorse n` is `false`. -/
def thueMorseSign (n : ℕ) : ℤ :=
  if thueMorse n then -1 else 1

/-- Explicit binary digit-sum formula for `thueMorse`. -/
theorem thueMorse_def (n : ℕ) : thueMorse n = decide ((Nat.digits 2 n).sum % 2 = 1) := by
  rfl

/-- Explicit Boolean conditional formula for `thueMorseSign`. -/
theorem thueMorseSign_def (n : ℕ) : thueMorseSign n = if thueMorse n then -1 else 1 := by
  rfl

/-- The Thue–Morse sequence evaluates to `false` at $0$. -/
@[simp, grind =]
theorem thueMorse_zero : thueMorse 0 = false := by
  simp [thueMorse]

/-- The Thue–Morse sequence evaluates to `true` at $1$. -/
@[simp, grind =]
theorem thueMorse_one : thueMorse 1 = true := by
  simp [thueMorse]

/-- Appending a trailing zero binary digit preserves the Thue–Morse value. -/
@[simp, grind =]
theorem thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  have h := Nat.sum_digits_add_mul (b := 2) (j := 0) two_pos n
  rw [zero_add, zero_add] at h
  simp [thueMorse, h]

/-- Appending a trailing one binary digit negates the Thue–Morse value. -/
@[simp, grind =]
theorem thueMorse_two_mul_add_one (n : ℕ) : thueMorse (2 * n + 1) = !thueMorse n := by
  have h := Nat.sum_digits_add_mul (b := 2) (j := 1) one_lt_two n
  rw [add_comm 1 (2 * n)] at h
  rw [thueMorse_def, thueMorse_def, h]
  rcases Nat.mod_two_eq_zero_or_one (Nat.digits 2 n).sum with hs | hs <;>
    simp [Nat.add_mod, hs]

/-- Multiplying by `2 ^ m` shifts the binary expansion and preserves `thueMorse`. -/
theorem thueMorse_two_pow_mul (m n : ℕ) : thueMorse (2 ^ m * n) = thueMorse n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, thueMorse_two_mul, ih]

/-- Adding a leading `2 ^ m` bit above `r < 2 ^ m` negates `thueMorse r`. -/
theorem thueMorse_two_pow_add {m r : ℕ} (hr : r < 2 ^ m) :
    thueMorse (2 ^ m + r) = !thueMorse r := by
  induction m generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ m ih =>
    have hq : r / 2 < 2 ^ m := by
      rw [pow_succ] at hr
      omega
    have hdiv : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hr0 : r = 2 * (r / 2) := by omega
      have hsum : 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) := by
        rw [pow_succ']
        omega
      rw [hsum, thueMorse_two_mul, ih hq]
      conv_rhs => rw [hr0, thueMorse_two_mul]
    · have hr1 : r = 2 * (r / 2) + 1 := by omega
      have hsum : 2 ^ (m + 1) + r = 2 * (2 ^ m + r / 2) + 1 := by
        rw [pow_succ']
        omega
      rw [hsum, thueMorse_two_mul_add_one, ih hq, Bool.not_not]
      conv_rhs => rw [hr1, thueMorse_two_mul_add_one, Bool.not_not]

/-- At every power of two $2^m$, `thueMorse (2 ^ m) = true`. -/
@[simp, grind =]
theorem thueMorse_two_pow (m : ℕ) : thueMorse (2 ^ m) = true := by
  simpa using thueMorse_two_pow_add (m := m) (r := 0) (by positivity)

/-- The Thue–Morse sign evaluates to $1$ at $0$. -/
@[simp, grind =]
theorem thueMorseSign_zero : thueMorseSign 0 = 1 := by
  simp [thueMorseSign]

/-- The Thue–Morse sign evaluates to $-1$ at $1$. -/
@[simp, grind =]
theorem thueMorseSign_one : thueMorseSign 1 = -1 := by
  simp [thueMorseSign]

/-- Doubling an index preserves `thueMorseSign`. -/
@[simp, grind =]
theorem thueMorseSign_two_mul (n : ℕ) : thueMorseSign (2 * n) = thueMorseSign n := by
  simp [thueMorseSign]

/-- Odd-index recurrence `thueMorseSign (2 * n + 1) = -thueMorseSign n`. -/
@[simp, grind =]
theorem thueMorseSign_two_mul_add_one (n : ℕ) :
    thueMorseSign (2 * n + 1) = -thueMorseSign n := by
  rw [thueMorseSign_def, thueMorseSign_def, thueMorse_two_mul_add_one]
  cases thueMorse n <;> rfl

/-- The Thue–Morse sign equals `(-1) ^ s₂(n)` where `s₂(n)` is the binary digit sum of `n`. -/
theorem thueMorseSign_eq_neg_one_pow (n : ℕ) :
    thueMorseSign n = (-1 : ℤ) ^ (Nat.digits 2 n).sum := by
  rw [thueMorseSign_def, thueMorse_def]
  rcases Nat.mod_two_eq_zero_or_one (Nat.digits 2 n).sum with hs | hs
  · have heven : Even (Nat.digits 2 n).sum := Nat.even_iff.mpr hs
    simp [hs, heven.neg_one_pow]
  · have hodd : Odd (Nat.digits 2 n).sum := Nat.odd_iff.mpr hs
    simp [hs, hodd.neg_one_pow]

/-- Every value of `thueMorseSign` squares to $1$. -/
@[simp, grind =]
theorem thueMorseSign_sq (n : ℕ) : thueMorseSign n ^ 2 = 1 := by
  rw [thueMorseSign_def]
  cases thueMorse n <;> rfl

/-- Every value of `thueMorseSign` has absolute value $1$. -/
@[simp, grind =]
theorem abs_thueMorseSign (n : ℕ) : |thueMorseSign n| = 1 := by
  rw [thueMorseSign_def]
  cases thueMorse n <;> rfl

/-- Multiplying by `2 ^ m` preserves `thueMorseSign`. -/
theorem thueMorseSign_two_pow_mul (m n : ℕ) : thueMorseSign (2 ^ m * n) = thueMorseSign n := by
  rw [thueMorseSign_def, thueMorseSign_def, thueMorse_two_pow_mul]

/-- Adding `2 ^ m` above `r < 2 ^ m` negates `thueMorseSign r`. -/
theorem thueMorseSign_two_pow_add {m r : ℕ} (hr : r < 2 ^ m) :
    thueMorseSign (2 ^ m + r) = -thueMorseSign r := by
  rw [thueMorseSign_def, thueMorseSign_def, thueMorse_two_pow_add hr]
  cases thueMorse r <;> rfl

/-- At every power of two $2^m$, `thueMorseSign (2 ^ m) = -1`. -/
@[simp, grind =]
theorem thueMorseSign_two_pow (m : ℕ) : thueMorseSign (2 ^ m) = -1 := by
  simp [thueMorseSign]

/-! ### Uniform-morphism presentation, exact `2`-kernel, and `2`-automaticity -/

/-- The `2`-uniform **Thue–Morse morphism** `μ_TM : UniformMorphism 2 Bool` on `Bool`, mapping
each letter `b : Bool` to `b` at digit `0` and `!b` at digit `1` (word block `[b, !b]`). -/
def thueMorseMorphism : UniformMorphism 2 Bool where
  block b d := if (d : ℕ) = 0 then b else !b

/-- Explicit constructor formula for `thueMorseMorphism`. -/
theorem thueMorseMorphism_def :
    thueMorseMorphism = ⟨fun b d ↦ if (d : ℕ) = 0 then b else !b⟩ :=
  (rfl)

/-- Explicit block evaluation of `thueMorseMorphism` on `b : Bool` and `d : Fin 2`. -/
theorem thueMorseMorphism_block (b : Bool) (d : Fin 2) :
    thueMorseMorphism.block b d = if (d : ℕ) = 0 then b else !b :=
  (rfl)

/-- On digit `0`, `thueMorseMorphism` preserves the letter `b`. -/
@[simp, grind =]
theorem thueMorseMorphism_block_zero (b : Bool) : thueMorseMorphism.block b 0 = b :=
  (rfl)

/-- On digit `1`, `thueMorseMorphism` negates the letter `b`. -/
@[simp, grind =]
theorem thueMorseMorphism_block_one (b : Bool) : thueMorseMorphism.block b 1 = !b :=
  (rfl)

/-- The `2`-uniform Thue–Morse morphism `thueMorseMorphism` is prolongable at `false`. -/
theorem isProlongable_thueMorseMorphism : thueMorseMorphism.IsProlongable false := by
  simp

/-- The infinite morphic sequence generated by `thueMorseMorphism` from `false` equals the
Thue–Morse sequence `thueMorse`. -/
@[simp, grind =]
theorem fixedPoint_thueMorseMorphism : thueMorseMorphism.fixedPoint false = thueMorse := by
  symm
  refine (isProlongable_thueMorseMorphism.eq_fixedPoint_iff (by decide : 2 ≤ 2)).mpr
    ⟨thueMorse_zero, fun n ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp
  · simp

/-- Pointwise evaluation of the fixed point of `thueMorseMorphism` at `false`. -/
@[grind =]
theorem fixedPoint_thueMorseMorphism_apply (n : ℕ) :
    thueMorseMorphism.fixedPoint false n = thueMorse n :=
  congrFun fixedPoint_thueMorseMorphism n

/-- The `2`-kernel of `thueMorse` consists precisely of `thueMorse` and its pointwise negation. -/
theorem kernel_thueMorse : kernel 2 thueMorse = {thueMorse, fun n ↦ !thueMorse n} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine kernel_subset_of_mem_of_forall (by simp) ?_
    rintro b (rfl | rfl) d hd <;>
      (obtain rfl | rfl : d = 0 ∨ d = 1 := by omega) <;>
      simp
  · rintro b (rfl | rfl)
    · exact self_mem_kernel 2 thueMorse
    · simpa using apply_mul_add_mem_kernel (a := thueMorse) one_lt_two

/-- The `2`-kernel of `thueMorse` has cardinality `2`. -/
theorem ncard_kernel_thueMorse : (kernel 2 thueMorse).ncard = 2 := by
  have hne : thueMorse ≠ fun n ↦ !thueMorse n := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  rw [kernel_thueMorse, Set.ncard_pair hne]

/-- The Boolean Thue–Morse sequence is `2`-automatic. -/
theorem isAutomatic_thueMorse : IsAutomatic 2 thueMorse := by
  refine isAutomatic_of_finite_kernel le_rfl ?_
  rw [kernel_thueMorse]
  exact (Set.finite_singleton _).insert _

/-- The `±1`-valued Thue–Morse sign sequence is `2`-automatic. -/
theorem isAutomatic_thueMorseSign : IsAutomatic 2 thueMorseSign :=
  isAutomatic_thueMorse.map fun b ↦ if b then (-1 : ℤ) else 1

/-! ### Non-eventual-periodicity and Cobham base dependence -/

/-- The Thue–Morse sequence is not eventually periodic. -/
theorem not_eventually_periodic_thueMorse :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → thueMorse (n + p) = thueMorse n := by
  rintro ⟨N, p, hp, hper⟩
  let m : ℕ := N + p + 1
  have hm : N + p < 2 ^ m := (Nat.lt_succ_self (N + p)).trans Nat.lt_two_pow_self
  obtain ⟨r, hrp⟩ : ∃ r : ℕ, r + p = 2 ^ m :=
    ⟨2 ^ m - p, Nat.sub_add_cancel ((Nat.le_add_left p N).trans hm.le)⟩
  have hrN : N ≤ r := by omega
  have hrm : r < 2 ^ m := by omega
  have hrp2 : 2 ^ m + r + p = 2 ^ (m + 1) := by
    rw [add_assoc, hrp, pow_succ 2 m, mul_two]
  have h1 : thueMorse r = true := by
    have h := hper r hrN
    rw [hrp, thueMorse_two_pow] at h
    exact h.symm
  have h2 : thueMorse (2 ^ m + r) = true := by
    have h := hper (2 ^ m + r) (hrN.trans (Nat.le_add_left r (2 ^ m)))
    rw [hrp2, thueMorse_two_pow] at h
    exact h.symm
  rw [thueMorse_two_pow_add hrm, h1] at h2
  simp at h2

/-- By Cobham's theorem, `thueMorse` is not `b`-automatic in any base `b ≥ 2` that is
multiplicatively independent of `2`. -/
theorem not_isAutomatic_thueMorse_of_mulIndep {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (hind : ∀ m n, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) : ¬ IsAutomatic b thueMorse := fun hb_auto ↦
  not_eventually_periodic_thueMorse
    (isAutomatic_thueMorse.exists_periodic_tail le_rfl hb hind hb_auto)

/-- In particular, `thueMorse` is not `b`-automatic in any odd base `b ≥ 3`. -/
theorem not_isAutomatic_thueMorse_of_odd {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ¬ IsAutomatic b thueMorse := by
  refine not_isAutomatic_thueMorse_of_mulIndep (Nat.le_of_succ_le hb) fun m n hm _ hpow ↦ ?_
  have heven : Even (2 ^ m) := even_two.pow_of_ne_zero hm.ne'
  have hodd_pow : Odd (b ^ n) := hodd.pow
  rw [hpow] at heven
  exact (Nat.not_even_iff_odd.mpr hodd_pow) heven

/-! ### Prouhet–Thue–Morse equal-power-sum identities and degree sharpness -/

section ProuhetThueMorse

/-- Dyadic binomial step expressing the `2 ^ (N + 1)` signed power sum in terms of lower-degree
`2 ^ N` signed power sums. -/
private lemma sum_thueMorseSign_mul_add_pow_succ {R : Type*} [CommRing R] (α β : R) (N d : ℕ) :
    ∑ n ∈ Finset.range (2 ^ (N + 1)), (thueMorseSign n : R) * (α + n * β) ^ d =
      -∑ j ∈ Finset.range d, (d.choose j : R) * ((2 ^ N : R) * β) ^ (d - j) *
        ∑ r ∈ Finset.range (2 ^ N), (thueMorseSign r : R) * (α + r * β) ^ j := by
  have hsplit : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by
    rw [pow_succ', two_mul]
  rw [hsplit, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hterm :
      ∑ x ∈ Finset.range (2 ^ N),
          ((thueMorseSign x : R) * (α + x * β) ^ d +
            (thueMorseSign (2 ^ N + x) : R) * (α + ↑(2 ^ N + x) * β) ^ d) =
        ∑ r ∈ Finset.range (2 ^ N),
          -((thueMorseSign r : R) *
            ∑ j ∈ Finset.range d,
              (α + r * β) ^ j * ((2 ^ N : R) * β) ^ (d - j) * (d.choose j : R)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < 2 ^ N := Finset.mem_range.mp hr
    rw [thueMorseSign_two_pow_add hr', Int.cast_neg, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have hshift : α + ((2 : R) ^ N + (r : R)) * β = (α + r * β) + (2 ^ N : R) * β := by ring
    rw [hshift, add_pow (α + r * β) ((2 ^ N : R) * β) d, Finset.sum_range_succ, Nat.sub_self,
      pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    ring
  rw [hterm, Finset.sum_neg_distrib]
  congr 1
  calc
    ∑ r ∈ Finset.range (2 ^ N), (thueMorseSign r : R) *
        ∑ j ∈ Finset.range d,
          (α + r * β) ^ j * ((2 ^ N : R) * β) ^ (d - j) * (d.choose j : R)
      = ∑ r ∈ Finset.range (2 ^ N), ∑ j ∈ Finset.range d,
          (d.choose j : R) * ((2 ^ N : R) * β) ^ (d - j) *
            ((thueMorseSign r : R) * (α + r * β) ^ j) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ Finset.range d, ∑ r ∈ Finset.range (2 ^ N),
          (d.choose j : R) * ((2 ^ N : R) * β) ^ (d - j) *
            ((thueMorseSign r : R) * (α + r * β) ^ j) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range d, (d.choose j : R) * ((2 ^ N : R) * β) ^ (d - j) *
          ∑ r ∈ Finset.range (2 ^ N), (thueMorseSign r : R) * (α + r * β) ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]

/-- **Prouhet–Thue–Morse signed alternating power-sum theorem**: for any elements `α, β` of a
commutative ring `R` and any degree `d < N`, the `thueMorseSign`-weighted sum of `(α + n * β) ^ d`
over `0 ≤ n < 2 ^ N` vanishes. -/
theorem sum_thueMorseSign_mul_add_pow_eq_zero {R : Type*} [CommRing R] (α β : R) {N d : ℕ}
    (hd : d < N) :
    ∑ n ∈ Finset.range (2 ^ N), (thueMorseSign n : R) * (α + n * β) ^ d = 0 := by
  induction N generalizing d with
  | zero => exact False.elim (Nat.not_lt_zero d hd)
  | succ N ih =>
    rw [sum_thueMorseSign_mul_add_pow_succ, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjN : j < N := (Finset.mem_range.mp hj).trans_le (Nat.lt_succ_iff.mp hd)
    rw [ih hjN, mul_zero]

/-- Specializing `sum_thueMorseSign_mul_add_pow_eq_zero` to `α = 0` and `β = 1`, the signed `d`-th
power sum over `0 ≤ n < 2 ^ N` vanishes for every `d < N`. -/
theorem sum_thueMorseSign_mul_pow_eq_zero {R : Type*} [CommRing R] {N d : ℕ} (hd : d < N) :
    ∑ n ∈ Finset.range (2 ^ N), (thueMorseSign n : R) * (n : R) ^ d = 0 := by
  simpa using sum_thueMorseSign_mul_add_pow_eq_zero (0 : R) (1 : R) hd

/-- **Prouhet–Thue–Morse balanced-partition identity**: in any commutative ring `R`, for `d < N`,
the sum of `(α + n * β) ^ d` over indices `0 ≤ n < 2 ^ N` with `thueMorse n = false` equals the sum
over indices with `thueMorse n = true`. -/
theorem sum_filter_not_thueMorse_add_pow_eq {R : Type*} [CommRing R] (α β : R) {N d : ℕ}
    (hd : d < N) :
    ∑ n ∈ (Finset.range (2 ^ N)).filter (fun n ↦ !thueMorse n), (α + n * β) ^ d =
      ∑ n ∈ (Finset.range (2 ^ N)).filter (fun n ↦ thueMorse n), (α + n * β) ^ d := by
  rw [← sub_eq_zero, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (sum_thueMorseSign_mul_add_pow_eq_zero α β hd)
  rw [thueMorseSign_def]
  cases thueMorse n <;> simp

/-- In `ℕ`, for every `d < N`, the `d`-th power sums over the `false` and `true` fibers of
`thueMorse` on `0 ≤ n < 2 ^ N` are equal. -/
theorem sum_filter_not_thueMorse_pow_eq {N d : ℕ} (hd : d < N) :
    ∑ n ∈ (Finset.range (2 ^ N)).filter (fun n ↦ !thueMorse n), n ^ d =
      ∑ n ∈ (Finset.range (2 ^ N)).filter (fun n ↦ thueMorse n), n ^ d := by
  apply Nat.cast_injective (R := ℤ)
  simpa using sum_filter_not_thueMorse_add_pow_eq (0 : ℤ) (1 : ℤ) hd

private lemma sum_thueMorseSign_mul_add_pow_self_int (α : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.range (2 ^ N), thueMorseSign n * (α + n) ^ N =
      (-1 : ℤ) ^ N * 2 ^ (N.choose 2) * (N.factorial : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := sum_thueMorseSign_mul_add_pow_succ α (1 : ℤ) N (N + 1)
    simp only [Int.cast_id, mul_one] at hstep
    rw [hstep, Finset.sum_range_succ]
    have hlow :
        ∑ j ∈ Finset.range N, ((N + 1).choose j : ℤ) * ((2 : ℤ) ^ N) ^ (N + 1 - j) *
            ∑ r ∈ Finset.range (2 ^ N), thueMorseSign r * (α + r) ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hz := sum_thueMorseSign_mul_add_pow_eq_zero α (1 : ℤ) hjN
      simp only [Int.cast_id, mul_one] at hz
      rw [hz, mul_zero]
    rw [hlow, zero_add, ih, Nat.choose_succ_self_right, Nat.add_sub_self_left, pow_one,
      Nat.choose_succ_succ' N 1, Nat.choose_one_right, pow_add, Nat.factorial_succ]
    push_cast
    ring

/-- **Critical-degree evaluation of the Prouhet–Thue–Morse sum**: at `d = N`, the signed `N`-th
power sum over `0 ≤ n < 2 ^ N` equals `(-1) ^ N * 2 ^ (N.choose 2) * N!`. -/
theorem sum_thueMorseSign_mul_pow_self (N : ℕ) :
    ∑ n ∈ Finset.range (2 ^ N), thueMorseSign n * (n : ℤ) ^ N =
      (-1 : ℤ) ^ N * 2 ^ (N.choose 2) * (N.factorial : ℤ) := by
  simpa using sum_thueMorseSign_mul_add_pow_self_int 0 N

/-- Sharpness of the degree bound `d < N` in `sum_thueMorseSign_mul_pow_eq_zero`: at `d = N`, the
signed `N`-th power sum over `0 ≤ n < 2 ^ N` is nonzero for every `N : ℕ`. -/
theorem sum_thueMorseSign_mul_pow_self_ne_zero (N : ℕ) :
    ∑ n ∈ Finset.range (2 ^ N), thueMorseSign n * (n : ℤ) ^ N ≠ 0 := by
  rw [sum_thueMorseSign_mul_pow_self]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))) ?_
  exact Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero N)

end ProuhetThueMorse

end TauCeti
