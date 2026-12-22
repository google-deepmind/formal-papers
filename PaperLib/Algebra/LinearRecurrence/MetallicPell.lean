module

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.QuadraticOrder.PellUnits.PellFour

/-!
# Associate Horadam Sequences, Metallic Sequences, and Richaud--Degert Pell Equations

This module develops the associate companion sequence `LinearRecurrence.horadamAssoc` of a general
Horadam sequence `LinearRecurrence.horadam` over a commutative ring, specializes the theory to the
metallic (`k`-Fibonacci and `k`-Lucas) sequences `LinearRecurrence.kFib` and
`LinearRecurrence.kLucas`, and establishes via elementary Fermat descent the complete
parameterization of integer solutions to the Richaud--Degert signed `±4` Pell equations
`Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = ±4` for every integer `k ≥ 1` (without squarefreeness assumptions
on `k ^ 2 + 4`).

## Main declarations

* `LinearRecurrence.horadamAssoc`: the associate Horadam sequence
  `horadam (2 * b - s * a) (s * b + 2 * t * a) s t`, with companion relations
  `LinearRecurrence.two_mul_horadam_succ` and `LinearRecurrence.two_mul_horadamAssoc_succ`,
  generalized Cassini identity `LinearRecurrence.horadam_cassini`, and generalized Horadam--Pell
  norm identity `LinearRecurrence.horadamAssoc_sq_sub_discriminant_mul_horadam_sq`.
* `LinearRecurrence.kFib`, `LinearRecurrence.kLucas`: the `k`-Fibonacci and `k`-Lucas metallic
  sequences `lucasU k (-1)` and `lucasV k (-1)`, with specializations to `Nat.fib` and `Nat.lucas`,
  companion, norm, addition, duplication, symmetric-shift, and parameter-negation identities, and
  positivity bounds over `ℤ` (including `LinearRecurrence.kLucas_even_pos` for arbitrary `k : ℤ`).
* `LinearRecurrence.sq_sub_mul_sq_eq_four_of_nonneg_iff`,
  `LinearRecurrence.sq_sub_mul_sq_eq_neg_four_of_nonneg_iff`,
  `LinearRecurrence.sq_sub_mul_sq_eq_four_mul_neg_one_pow_of_nonneg_iff`,
  `LinearRecurrence.sq_sub_mul_sq_eq_four_mul_neg_one_pow_iff`,
  `LinearRecurrence.isPosSignedPellFourSol_kFib_kLucas_iff`,
  `LinearRecurrence.isNegSignedPellFourSol_kFib_kLucas_iff`,
  `LinearRecurrence.isSignedPellFourSol_kFib_kLucas_iff`: complete parameterizations of nonnegative
  and signed integer solutions to `Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = ±4` for `1 ≤ k`.
* `LinearRecurrence.not_exists_kFib_kLucas_neg_one_eq_one`,
  `LinearRecurrence.not_exists_kFib_kLucas_neg_one_eq_one_three`: sharpness witnesses showing that
  `1 ≤ k` cannot be omitted in the nonnegative Richaud--Degert Pell parameterizations.

## References

* Gérsica Freitas, Jean Lelis, Elaine Silva, *A Jacobi Symbol Criterion Involving $k$-Fibonacci
  and $k$-Lucas numbers and Integer Points on Elliptic Curves*, arXiv:2203.11755 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearRecurrence

/-! ### Associate Horadam sequence and generalized Horadam--Pell norm identity -/

section HoradamAssoc

variable {R : Type*} [CommRing R]

/-- The associate Horadam sequence `W^*_n(a, b; s, t)` over a commutative ring `R`, defined as
`horadam (2 * b - s * a) (s * b + 2 * t * a) s t`. -/
def horadamAssoc (a b s t : R) : ℕ → R :=
  horadam (2 * b - s * a) (s * b + 2 * t * a) s t

/-- Definitional unfolding of `LinearRecurrence.horadamAssoc` in terms of
`LinearRecurrence.horadam`. -/
theorem horadamAssoc_def (a b s t : R) :
    horadamAssoc a b s t = horadam (2 * b - s * a) (s * b + 2 * t * a) s t :=
  rfl

/-- Initial value `horadamAssoc a b s t 0 = 2 * b - s * a`. -/
@[simp, grind =]
theorem horadamAssoc_zero (a b s t : R) :
    horadamAssoc a b s t 0 = 2 * b - s * a :=
  horadam_zero _ _ s t

/-- Initial value `horadamAssoc a b s t 1 = s * b + 2 * t * a`. -/
@[simp, grind =]
theorem horadamAssoc_one (a b s t : R) :
    horadamAssoc a b s t 1 = s * b + 2 * t * a :=
  horadam_one _ _ s t

/-- Second-order recurrence `horadamAssoc a b s t (n + 2) = s * horadamAssoc a b s t (n + 1) +
t * horadamAssoc a b s t n`. -/
@[simp, grind =]
theorem horadamAssoc_add_two (a b s t : R) (n : ℕ) :
    horadamAssoc a b s t (n + 2) =
      s * horadamAssoc a b s t (n + 1) + t * horadamAssoc a b s t n :=
  horadam_add_two _ _ s t n

/-- Every associate Horadam sequence `horadamAssoc a b s t` solves `orderTwo s (-t)`. -/
theorem isSolution_orderTwo_horadamAssoc (a b s t : R) :
    (orderTwo s (-t)).IsSolution (horadamAssoc a b s t) :=
  isSolution_orderTwo_horadam _ _ s t

/-- At initial values `(a, b) = (0, 1)`, the associate Horadam sequence coincides with the
companion Lucas sequence `lucasV s (-t)`. -/
theorem horadamAssoc_zero_one_eq_lucasV (s t : R) (n : ℕ) :
    horadamAssoc 0 1 s t n = lucasV s (-t) n := by
  rw [horadamAssoc_def]
  have h0 : 2 * (1 : R) - s * 0 = 2 := by ring
  have h1 : s * (1 : R) + 2 * t * 0 = s := by ring
  rw [h0, h1, horadam_two_eq_lucasV]

/-- Functoriality of `LinearRecurrence.horadamAssoc` under ring homomorphisms. -/
theorem map_horadamAssoc {S : Type*} [CommRing S] (f : R →+* S) (a b s t : R) (n : ℕ) :
    f (horadamAssoc a b s t n) = horadamAssoc (f a) (f b) (f s) (f t) n := by
  rw [horadamAssoc_def, horadam_map, horadamAssoc_def]
  congr 1 <;> simp only [map_sub, map_add, map_mul, map_ofNat]

/-- Linear companion relation `2 * W_{n + 1} = s * W_n + W^*_n` over any commutative ring `R`. -/
theorem two_mul_horadam_succ (a b s t : R) (n : ℕ) :
    2 * horadam a b s t (n + 1) = s * horadam a b s t n + horadamAssoc a b s t n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [horadam_zero, horadam_one, horadamAssoc_zero]
    ring
  | one =>
    rw [show 1 + 1 = 0 + 2 from rfl, horadam_add_two, horadam_zero, horadam_one, horadamAssoc_one]
    ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 from rfl] at ih1
    calc
      2 * horadam a b s t (n + 3)
        = s * (2 * horadam a b s t (n + 2)) + t * (2 * horadam a b s t (n + 1)) := by
          rw [horadam_add_two a b s t (n + 1)]; ring
      _ = s * (s * horadam a b s t (n + 1) + horadamAssoc a b s t (n + 1)) +
            t * (s * horadam a b s t n + horadamAssoc a b s t n) := by rw [ih1, ih0]
      _ = s * horadam a b s t (n + 2) + horadamAssoc a b s t (n + 2) := by
          rw [horadam_add_two a b s t n, horadamAssoc_add_two a b s t n]; ring

/-- Dual linear companion relation `2 * W^*_{n + 1} = (s ^ 2 + 4 * t) * W_n + s * W^*_n` over any
commutative ring `R`. -/
theorem two_mul_horadamAssoc_succ (a b s t : R) (n : ℕ) :
    2 * horadamAssoc a b s t (n + 1) =
      (s ^ 2 + 4 * t) * horadam a b s t n + s * horadamAssoc a b s t n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [horadam_zero, horadamAssoc_zero, horadamAssoc_one]
    ring
  | one =>
    rw [show 1 + 1 = 0 + 2 from rfl, horadamAssoc_add_two, horadam_one, horadamAssoc_zero,
      horadamAssoc_one]
    ring
  | more n ih0 ih1 =>
    rw [show n + 1 + 1 = n + 2 from rfl] at ih1
    calc
      2 * horadamAssoc a b s t (n + 3)
        = s * (2 * horadamAssoc a b s t (n + 2)) + t * (2 * horadamAssoc a b s t (n + 1)) := by
          rw [horadamAssoc_add_two a b s t (n + 1)]; ring
      _ = s * ((s ^ 2 + 4 * t) * horadam a b s t (n + 1) + s * horadamAssoc a b s t (n + 1)) +
            t * ((s ^ 2 + 4 * t) * horadam a b s t n + s * horadamAssoc a b s t n) := by
          rw [ih1, ih0]
      _ = (s ^ 2 + 4 * t) * horadam a b s t (n + 2) + s * horadamAssoc a b s t (n + 2) := by
          rw [horadam_add_two a b s t n, horadamAssoc_add_two a b s t n]; ring

/-- **Generalized Cassini identity for Horadam sequences.** Over any commutative ring `R`,
`W_{n + 1} ^ 2 - W_{n + 2} * W_n = (b ^ 2 - s * a * b - t * a ^ 2) * (-t) ^ n`. -/
theorem horadam_cassini (a b s t : R) (n : ℕ) :
    horadam a b s t (n + 1) ^ 2 - horadam a b s t (n + 2) * horadam a b s t n =
      (b ^ 2 - s * a * b - t * a ^ 2) * (-t) ^ n := by
  induction n with
  | zero =>
    rw [zero_add, horadam_add_two, horadam_zero, horadam_one, pow_zero]
    ring
  | succ n ih =>
    calc
      horadam a b s t (n + 2) ^ 2 - horadam a b s t (n + 3) * horadam a b s t (n + 1)
        = horadam a b s t (n + 2) ^ 2 -
            (s * horadam a b s t (n + 2) + t * horadam a b s t (n + 1)) *
              horadam a b s t (n + 1) := by
          rw [horadam_add_two a b s t (n + 1)]
      _ = horadam a b s t (n + 2) *
            (horadam a b s t (n + 2) - s * horadam a b s t (n + 1)) -
            t * horadam a b s t (n + 1) ^ 2 := by ring
      _ = horadam a b s t (n + 2) *
            (s * horadam a b s t (n + 1) + t * horadam a b s t n -
              s * horadam a b s t (n + 1)) -
            t * horadam a b s t (n + 1) ^ 2 := by
          nth_rw 2 [horadam_add_two a b s t n]
      _ = (-t) * (horadam a b s t (n + 1) ^ 2 -
            horadam a b s t (n + 2) * horadam a b s t n) := by ring
      _ = (b ^ 2 - s * a * b - t * a ^ 2) * (-t) ^ (n + 1) := by
          rw [ih, pow_succ]
          ring

/-- **Generalized Horadam--Pell norm identity.** Over any commutative ring `R`,
`(W^*_n) ^ 2 - (s ^ 2 + 4 * t) * W_n ^ 2 = 4 * (b ^ 2 - s * a * b - t * a ^ 2) * (-t) ^ n`. -/
theorem horadamAssoc_sq_sub_discriminant_mul_horadam_sq (a b s t : R) (n : ℕ) :
    horadamAssoc a b s t n ^ 2 - (s ^ 2 + 4 * t) * horadam a b s t n ^ 2 =
      4 * (b ^ 2 - s * a * b - t * a ^ 2) * (-t) ^ n := by
  have hW : horadamAssoc a b s t n = 2 * horadam a b s t (n + 1) - s * horadam a b s t n := by
    linear_combination -(two_mul_horadam_succ a b s t n)
  calc
    horadamAssoc a b s t n ^ 2 - (s ^ 2 + 4 * t) * horadam a b s t n ^ 2
      = (2 * horadam a b s t (n + 1) - s * horadam a b s t n) ^ 2 -
          (s ^ 2 + 4 * t) * horadam a b s t n ^ 2 := by rw [hW]
    _ = 4 * (horadam a b s t (n + 1) ^ 2 -
          (s * horadam a b s t (n + 1) + t * horadam a b s t n) * horadam a b s t n) := by ring
    _ = 4 * (horadam a b s t (n + 1) ^ 2 -
          horadam a b s t (n + 2) * horadam a b s t n) := by
        rw [← horadam_add_two]
    _ = 4 * (b ^ 2 - s * a * b - t * a ^ 2) * (-t) ^ n := by
        rw [horadam_cassini]
        ring

end HoradamAssoc

/-! ### Metallic (`k`-Fibonacci and `k`-Lucas) sequences over commutative rings -/

section MetallicCommRing

variable {R : Type*} [CommRing R]

/-- The `k`-Fibonacci sequence `F_{k, n} = U_n(k, -1)` over a commutative ring `R`, satisfying
`F_{k, 0} = 0`, `F_{k, 1} = 1`, and `F_{k, n + 2} = k * F_{k, n + 1} + F_{k, n}`. -/
def kFib (k : R) (n : ℕ) : R :=
  lucasU k (-1) n

/-- The `k`-Lucas sequence `L_{k, n} = V_n(k, -1)` over a commutative ring `R`, satisfying
`L_{k, 0} = 2`, `L_{k, 1} = k`, and `L_{k, n + 2} = k * L_{k, n + 1} + L_{k, n}`. -/
def kLucas (k : R) (n : ℕ) : R :=
  lucasV k (-1) n

/-- Definitional unfolding of `LinearRecurrence.kFib` as `lucasU k (-1)`. -/
theorem kFib_def (k : R) (n : ℕ) : kFib k n = lucasU k (-1) n :=
  rfl

/-- Definitional unfolding of `LinearRecurrence.kLucas` as `lucasV k (-1)`. -/
theorem kLucas_def (k : R) (n : ℕ) : kLucas k n = lucasV k (-1) n :=
  rfl

/-- Initial value `kFib k 0 = 0`. -/
@[simp, grind =]
theorem kFib_zero (k : R) : kFib k 0 = 0 :=
  lucasU_zero k (-1)

/-- Initial value `kFib k 1 = 1`. -/
@[simp, grind =]
theorem kFib_one (k : R) : kFib k 1 = 1 :=
  lucasU_one k (-1)

/-- Second-order recurrence `kFib k (n + 2) = k * kFib k (n + 1) + kFib k n`. -/
@[simp, grind =]
theorem kFib_add_two (k : R) (n : ℕ) :
    kFib k (n + 2) = k * kFib k (n + 1) + kFib k n := by
  rw [kFib_def, kFib_def, kFib_def, lucasU_add_two]
  ring

/-- Initial value `kLucas k 0 = 2`. -/
@[simp, grind =]
theorem kLucas_zero (k : R) : kLucas k 0 = 2 :=
  lucasV_zero k (-1)

/-- Initial value `kLucas k 1 = k`. -/
@[simp, grind =]
theorem kLucas_one (k : R) : kLucas k 1 = k :=
  lucasV_one k (-1)

/-- Second-order recurrence `kLucas k (n + 2) = k * kLucas k (n + 1) + kLucas k n`. -/
@[simp, grind =]
theorem kLucas_add_two (k : R) (n : ℕ) :
    kLucas k (n + 2) = k * kLucas k (n + 1) + kLucas k n := by
  rw [kLucas_def, kLucas_def, kLucas_def, lucasV_add_two]
  ring

/-- Value `kFib k 2 = k`. -/
theorem kFib_two (k : R) : kFib k 2 = k := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, kFib_add_two, kFib_zero, kFib_one]
  ring

/-- Value `kLucas k 2 = k ^ 2 + 2`. -/
theorem kLucas_two (k : R) : kLucas k 2 = k ^ 2 + 2 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, kLucas_add_two, kLucas_zero, kLucas_one]
  ring

/-- The `k`-Fibonacci sequence `kFib k` solves `orderTwo k (-1)`. -/
theorem isSolution_orderTwo_kFib (k : R) :
    (orderTwo k (-1)).IsSolution (kFib k) :=
  isSolution_orderTwo_lucasU k (-1)

/-- The `k`-Lucas sequence `kLucas k` solves `orderTwo k (-1)`. -/
theorem isSolution_orderTwo_kLucas (k : R) :
    (orderTwo k (-1)).IsSolution (kLucas k) :=
  isSolution_orderTwo_lucasV k (-1)

/-- Identification of `kFib k` with the Horadam sequence `horadam 0 1 k 1`. -/
theorem kFib_eq_horadam (k : R) (n : ℕ) :
    kFib k n = horadam 0 1 k 1 n := by
  rw [kFib_def, ← horadam_zero_one_eq_lucasU]

/-- Identification of `kLucas k` with the associate Horadam sequence `horadamAssoc 0 1 k 1`. -/
theorem kLucas_eq_horadamAssoc (k : R) (n : ℕ) :
    kLucas k n = horadamAssoc 0 1 k 1 n := by
  rw [kLucas_def, ← horadamAssoc_zero_one_eq_lucasV]

/-- Functoriality of `LinearRecurrence.kFib` under ring homomorphisms. -/
theorem map_kFib {S : Type*} [CommRing S] (f : R →+* S) (k : R) (n : ℕ) :
    f (kFib k n) = kFib (f k) n := by
  rw [kFib_eq_horadam, horadam_map, map_zero, map_one, ← kFib_eq_horadam]

/-- Functoriality of `LinearRecurrence.kLucas` under ring homomorphisms. -/
theorem map_kLucas {S : Type*} [CommRing S] (f : R →+* S) (k : R) (n : ℕ) :
    f (kLucas k n) = kLucas (f k) n := by
  rw [kLucas_eq_horadamAssoc, map_horadamAssoc, map_zero, map_one, ← kLucas_eq_horadamAssoc]

/-- At `k = 1`, `kFib (1 : R) n` coincides with `Nat.fib n` cast into `R`. -/
@[simp]
theorem kFib_one_eq_fib (n : ℕ) : kFib (1 : R) n = (Nat.fib n : R) := by
  rw [kFib_def, lucasU_one_neg_one_eq_fib]

/-- At `k = 1`, `kLucas (1 : R) n` coincides with `Nat.lucas n` cast into `R`. -/
@[simp]
theorem kLucas_one_eq_lucas (n : ℕ) : kLucas (1 : R) n = (Nat.lucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [kLucas_zero, Nat.lucas_zero, Nat.cast_ofNat]
  | one =>
    rw [kLucas_one, Nat.lucas_one, Nat.cast_one]
  | more n ih0 ih1 =>
    rw [kLucas_add_two, Nat.lucas_add_two, ih0, ih1, Nat.cast_add]
    ring

/-- Companion linear relation `2 * F_{k, n + 1} = k * F_{k, n} + L_{k, n}`. -/
theorem two_mul_kFib_succ (k : R) (n : ℕ) :
    2 * kFib k (n + 1) = k * kFib k n + kLucas k n := by
  rw [kFib_def, kFib_def, kLucas_def]
  exact two_mul_lucasU_succ k (-1) n

/-- Dual companion linear relation `2 * L_{k, n + 1} = (k ^ 2 + 4) * F_{k, n} + k * L_{k, n}`. -/
theorem two_mul_kLucas_succ (k : R) (n : ℕ) :
    2 * kLucas k (n + 1) = (k ^ 2 + 4) * kFib k n + k * kLucas k n := by
  rw [kLucas_eq_horadamAssoc, kLucas_eq_horadamAssoc, kFib_eq_horadam]
  simpa only [mul_one] using two_mul_horadamAssoc_succ 0 1 k 1 n

/-- **Metallic Pell norm identity.** Over any commutative ring `R`,
`L_{k, n} ^ 2 - (k ^ 2 + 4) * F_{k, n} ^ 2 = 4 * (-1) ^ n`. -/
theorem kLucas_sq_sub_mul_kFib_sq (k : R) (n : ℕ) :
    kLucas k n ^ 2 - (k ^ 2 + 4) * kFib k n ^ 2 = 4 * (-1) ^ n := by
  have h := lucasV_sq_sub_discriminant_mul_lucasU_sq k (-1) n
  rw [← kLucas_def, ← kFib_def] at h
  have hd : k ^ 2 - 4 * (-1 : R) = k ^ 2 + 4 := by ring
  rwa [hd] at h

/-- **Addition law for `kFib`.** Over any commutative ring `R`,
`F_{k, m + n + 1} = F_{k, m + 1} * F_{k, n + 1} + F_{k, m} * F_{k, n}`. -/
theorem kFib_add_one (k : R) (m n : ℕ) :
    kFib k (m + n + 1) = kFib k (m + 1) * kFib k (n + 1) + kFib k m * kFib k n := by
  have h := lucasU_add_one k (-1) m n
  simp only [← kFib_def] at h
  linear_combination h

/-- **Duplication law for `kLucas`.** Over any commutative ring `R`,
`L_{k, 2 * n} = L_{k, n} ^ 2 - 2 * (-1) ^ n`. -/
theorem kLucas_two_mul (k : R) (n : ℕ) :
    kLucas k (2 * n) = kLucas k n ^ 2 - 2 * (-1) ^ n := by
  rw [kLucas_def, kLucas_def]
  exact lucasV_two_mul k (-1) n

/-- **Duplication law for `kFib`.** Over any commutative ring `R`,
`F_{k, 2 * n} = F_{k, n} * L_{k, n}`. -/
theorem kFib_two_mul (k : R) (n : ℕ) :
    kFib k (2 * n) = kFib k n * kLucas k n := by
  rw [kFib_def, kFib_def, kLucas_def]
  exact lucasU_two_mul k (-1) n

/-- **Sum-of-squares duplication law for `kLucas`.** Over any commutative ring `R`,
`2 * L_{k, 2 * n} = (k ^ 2 + 4) * F_{k, n} ^ 2 + L_{k, n} ^ 2`. -/
theorem two_mul_kLucas_two_mul (k : R) (n : ℕ) :
    2 * kLucas k (2 * n) = (k ^ 2 + 4) * kFib k n ^ 2 + kLucas k n ^ 2 := by
  linear_combination 2 * kLucas_two_mul k n + kLucas_sq_sub_mul_kFib_sq k n

/-- **Symmetric shift law for `kFib`.** Over any commutative ring `R` and all `s, m : ℕ`,
`F_{k, m + 2 * s} + (-1) ^ s * F_{k, m} = L_{k, s} * F_{k, m + s}`. -/
theorem kFib_add_two_mul_add (k : R) (s m : ℕ) :
    kFib k (m + 2 * s) + (-1) ^ s * kFib k m = kLucas k s * kFib k (m + s) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, zero_add, kFib_zero, mul_zero, add_zero, kFib_two_mul, mul_comm]
  | one =>
    cases s with
    | zero =>
      simp only [mul_zero, add_zero, pow_zero, kFib_one, kLucas_zero]
      ring
    | succ r =>
      have hidx : 1 + 2 * (r + 1) = (r + 1) + (r + 1) + 1 := by omega
      have hadd := kFib_add_one k (r + 1) (r + 1)
      have hcomp := two_mul_kFib_succ k (r + 1)
      rw [show r + 1 + 1 = r + 2 from rfl] at hadd hcomp
      have hrec := kFib_add_two k r
      have hcass := lucasU_sq_sub_mul k (-1) r
      simp only [← kFib_def] at hcass
      rw [hidx, hadd, kFib_one, show 1 + (r + 1) = r + 2 by omega, pow_succ]
      linear_combination kFib k (r + 2) * hcomp - kFib k (r + 2) * hrec + hcass
  | more m ih0 ih1 =>
    rw [show m + 1 + 2 * s = m + 2 * s + 1 by omega,
      show m + 1 + s = m + s + 1 by omega] at ih1
    rw [show m + 2 + 2 * s = (m + 2 * s) + 2 by omega,
      show m + 2 + s = (m + s) + 2 by omega,
      kFib_add_two, kFib_add_two, kFib_add_two]
    linear_combination k * ih1 + ih0

/-- **Symmetric shift law for `kLucas`.** Over any commutative ring `R` and all `s, m : ℕ`,
`L_{k, m + 2 * s} + (-1) ^ s * L_{k, m} = L_{k, s} * L_{k, m + s}`. -/
theorem kLucas_add_two_mul_add (k : R) (s m : ℕ) :
    kLucas k (m + 2 * s) + (-1) ^ s * kLucas k m = kLucas k s * kLucas k (m + s) := by
  have h1 := two_mul_kFib_succ k (m + 2 * s)
  have h2 := two_mul_kFib_succ k m
  have h3 := two_mul_kFib_succ k (m + s)
  have hF0 := kFib_add_two_mul_add k s m
  have hF1 := kFib_add_two_mul_add k s (m + 1)
  rw [show m + 1 + 2 * s = m + 2 * s + 1 by omega,
    show m + 1 + s = m + s + 1 by omega] at hF1
  linear_combination -h1 - (-1) ^ s * h2 + kLucas k s * h3 + 2 * hF1 - k * hF0

/-- Parameter negation law `F_{-k, n} = -((-1) ^ n * F_{k, n})` over any commutative ring `R`. -/
theorem kFib_neg (k : R) (n : ℕ) :
    kFib (-k) n = -((-1) ^ n * kFib k n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kFib_add_two, kFib_add_two, ih0, ih1, pow_succ, pow_succ]
    ring

/-- Parameter negation law `L_{-k, n} = (-1) ^ n * L_{k, n}` over any commutative ring `R`. -/
theorem kLucas_neg (k : R) (n : ℕ) :
    kLucas (-k) n = (-1) ^ n * kLucas k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kLucas_add_two, kLucas_add_two, ih0, ih1, pow_succ, pow_succ]
    ring

end MetallicCommRing

/-! ### Positivity bounds for metallic sequences over `ℤ` -/

section MetallicInt

/-- For `0 ≤ k` in `ℤ`, every `k`-Fibonacci number `kFib k n` is nonnegative. -/
theorem kFib_nonneg {k : ℤ} (hk : 0 ≤ k) (n : ℕ) : 0 ≤ kFib k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kFib_add_two]
    positivity

/-- For `0 ≤ k` in `ℤ`, every `k`-Lucas number `kLucas k n` is nonnegative. -/
theorem kLucas_nonneg {k : ℤ} (hk : 0 ≤ k) (n : ℕ) : 0 ≤ kLucas k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hk
  | more n ih0 ih1 =>
    rw [kLucas_add_two]
    positivity

/-- For `1 ≤ k` in `ℤ` and `1 ≤ n`, `kFib k n` is strictly positive. -/
theorem kFib_pos {k : ℤ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) : 0 < kFib k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hnn : 0 ≤ kFib k m := kFib_nonneg (by omega) m
    rw [show m + 1 + 1 = m + 2 from rfl, kFib_add_two]
    nlinarith

/-- For `1 ≤ k` in `ℤ` and all `n : ℕ`, `kLucas k n` is strictly positive. -/
theorem kLucas_pos {k : ℤ} (hk : 1 ≤ k) (n : ℕ) : 0 < kLucas k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [kLucas_one]
    omega
  | more n ih0 ih1 =>
    rw [kLucas_add_two]
    nlinarith

/-- For `1 ≤ k` in `ℤ` and all `n : ℕ`, `kFib k n ≤ kLucas k n`. -/
theorem kFib_le_kLucas {k : ℤ} (hk : 1 ≤ k) (n : ℕ) : kFib k n ≤ kLucas k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hk
  | more n ih0 ih1 =>
    rw [kFib_add_two, kLucas_add_two]
    nlinarith

/-- For every integer `k : ℤ` (of arbitrary sign) and every even index `n : ℕ`,
`2 ≤ kLucas k n`. -/
theorem two_le_kLucas_of_even (k : ℤ) {n : ℕ} (hn : Even n) : 2 ≤ kLucas k n := by
  have hnonneg : ∀ {j : ℤ}, 0 ≤ j → ∀ m : ℕ, 2 ≤ kLucas j (2 * m) := by
    intro j hj m
    induction m with
    | zero => simp
    | succ m ih =>
      have hodd : 0 ≤ kLucas j (2 * m + 1) := kLucas_nonneg hj (2 * m + 1)
      rw [show 2 * (m + 1) = (2 * m) + 2 by omega, kLucas_add_two]
      nlinarith
  rcases hn with ⟨m, rfl⟩
  rw [← two_mul]
  rcases le_or_gt 0 k with hk | hk
  · exact hnonneg hk m
  · have hneg := kLucas_neg (-k) (2 * m)
    rw [neg_neg, Even.neg_one_pow ⟨m, by omega⟩, one_mul] at hneg
    rw [hneg]
    exact hnonneg (by omega) m

/-- For every integer `k : ℤ` (of arbitrary sign) and every even index `n : ℕ`,
`0 < kLucas k n`. -/
theorem kLucas_even_pos (k : ℤ) {n : ℕ} (hn : Even n) : 0 < kLucas k n := by
  linarith [two_le_kLucas_of_even k hn]

/-! ### Complete Richaud--Degert signed `±4` Pell parameterization over `ℤ` -/

private lemma neg_one_pow_eq_one_iff {m : ℕ} : (-1 : ℤ) ^ m = 1 ↔ Even m := by
  rcases m.even_or_odd with hm | hm
  · simp [hm, hm.neg_one_pow]
  · simp [hm.neg_one_pow, Nat.not_even_iff_odd.mpr hm]

private lemma neg_one_pow_eq_neg_one_iff {m : ℕ} : (-1 : ℤ) ^ m = -1 ↔ Odd m := by
  rcases m.even_or_odd with hm | hm
  · simp [hm.neg_one_pow, Nat.not_odd_iff_even.mpr hm]
  · simp [hm, hm.neg_one_pow]

private lemma neg_one_pow_eq_neg_one_pow_iff {m n : ℕ} :
    (-1 : ℤ) ^ m = (-1 : ℤ) ^ n ↔ m % 2 = n % 2 := by
  rcases m.even_or_odd with hm | hm <;> rcases n.even_or_odd with hn | hn
  · simp [hm.neg_one_pow, hn.neg_one_pow, Nat.even_iff.mp hm, Nat.even_iff.mp hn]
  · simp [hm.neg_one_pow, hn.neg_one_pow, Nat.even_iff.mp hm, Nat.odd_iff.mp hn]
  · simp [hm.neg_one_pow, hn.neg_one_pow, Nat.odd_iff.mp hm, Nat.even_iff.mp hn]
  · simp [hm.neg_one_pow, hn.neg_one_pow, Nat.odd_iff.mp hm, Nat.odd_iff.mp hn]

private lemma exists_kFib_kLucas_of_sq_sub_mul_sq_aux (N : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    ∀ {X Y ε : ℤ}, X.toNat ≤ N → 0 ≤ X → 0 ≤ Y → (ε = 1 ∨ ε = -1) →
      Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = 4 * ε →
        ∃ m : ℕ, (-1 : ℤ) ^ m = ε ∧ X = kFib k m ∧ Y = kLucas k m := by
  induction N with
  | zero =>
    intro X Y ε hXN hX hY hε hPell
    have hX0 : X = 0 := by omega
    subst hX0
    rcases hε with rfl | rfl
    · have hY2 : Y = 2 := by nlinarith
      exact ⟨0, by simp, by simp, by simp [hY2]⟩
    · exfalso
      nlinarith
  | succ N ih =>
    intro X Y ε hXN hX hY hε hPell
    rcases eq_or_lt_of_le hX with hX0 | hXpos
    · subst hX0
      rcases hε with rfl | rfl
      · have hY2 : Y = 2 := by nlinarith
        exact ⟨0, by simp, by simp, by simp [hY2]⟩
      · exfalso
        nlinarith
    · have hX1 : 1 ≤ X := by omega
      by_cases hex : k = 1 ∧ X = 1 ∧ ε = 1
      · rcases hex with ⟨rfl, rfl, rfl⟩
        have hY3 : Y = 3 := by nlinarith
        exact ⟨2, by decide, by rw [kFib_two], by rw [kLucas_two, hY3]; norm_num⟩
      · have h2X' : (2 : ℤ) ∣ Y - k * X := by
          have hdiff : Y - k * X =
              2 * (2 * ε + 2 * X ^ 2) - Y * (Y - 1) + (k * X) * (k * X - 1) := by
            linear_combination hPell
          rw [hdiff]
          exact dvd_add (dvd_sub (dvd_mul_right 2 _) (Int.even_mul_pred_self Y).two_dvd)
            (Int.even_mul_pred_self (k * X)).two_dvd
        have h2Y' : (2 : ℤ) ∣ (k ^ 2 + 4) * X - k * Y := by
          have hid : (k ^ 2 + 4) * X - k * Y = 2 * (2 * X) - k * (Y - k * X) := by ring
          rw [hid]
          exact dvd_sub (dvd_mul_right 2 _) (dvd_mul_of_dvd_right h2X' k)
        set X' : ℤ := (Y - k * X) / 2
        set Y' : ℤ := ((k ^ 2 + 4) * X - k * Y) / 2
        have eX' : 2 * X' = Y - k * X := Int.mul_ediv_cancel' h2X'
        have eY' : 2 * Y' = (k ^ 2 + 4) * X - k * Y := Int.mul_ediv_cancel' h2Y'
        have hrecX : 2 * X = k * X' + Y' := by
          have h4 : 4 * X = 2 * (k * X' + Y') := by linear_combination -k * eX' - eY'
          omega
        have hrecY : 2 * Y = (k ^ 2 + 4) * X' + k * Y' := by
          have h4 : 4 * Y = 2 * ((k ^ 2 + 4) * X' + k * Y') := by
            linear_combination -(k ^ 2 + 4) * eX' - k * eY'
          omega
        have hnorm' : Y' ^ 2 - (k ^ 2 + 4) * X' ^ 2 = 4 * (-ε) := by
          have h4 : 4 * (Y' ^ 2 - (k ^ 2 + 4) * X' ^ 2) = 4 * (4 * (-ε)) := by
            calc
              4 * (Y' ^ 2 - (k ^ 2 + 4) * X' ^ 2)
                = (2 * Y') ^ 2 - (k ^ 2 + 4) * (2 * X') ^ 2 := by ring
              _ = ((k ^ 2 + 4) * X - k * Y) ^ 2 - (k ^ 2 + 4) * (Y - k * X) ^ 2 := by
                  rw [eX', eY']
              _ = 4 * (4 * (-ε)) := by linear_combination -4 * hPell
          omega
        have hε_lo : -1 ≤ ε := by rcases hε with rfl | rfl <;> omega
        have hε_hi : ε ≤ 1 := by rcases hε with rfl | rfl <;> omega
        have hX'_nonneg : 0 ≤ X' := by
          have hsq : 0 ≤ Y ^ 2 - (k * X) ^ 2 := by
            have hid : Y ^ 2 - (k * X) ^ 2 = 4 * (X ^ 2 + ε) := by linear_combination hPell
            rw [hid]
            nlinarith
          have hkX : 0 ≤ k * X := by positivity
          have hYkX : k * X ≤ Y := by nlinarith
          omega
        have hY'_nonneg : 0 ≤ Y' := by
          have hsq : 0 < ((k ^ 2 + 4) * X) ^ 2 - (k * Y) ^ 2 := by
            have hid : ((k ^ 2 + 4) * X) ^ 2 - (k * Y) ^ 2 =
                4 * ((k ^ 2 + 4) * X ^ 2 - k ^ 2 * ε) := by
              linear_combination -(k ^ 2) * hPell
            have h1 : 1 ≤ X ^ 2 := by nlinarith
            have h2 : k ^ 2 * ε ≤ k ^ 2 * X ^ 2 := by nlinarith
            rw [hid]
            linarith
          have hkx_pos : 0 < (k ^ 2 + 4) * X := by positivity
          have hkY : 0 ≤ k * Y := by positivity
          have hpos : k * Y < (k ^ 2 + 4) * X := by nlinarith
          omega
        have hX'_lt : X' < X := by
          have hkX2 : 1 ≤ k * X ^ 2 - ε := by
            rcases hε with rfl | rfl
            · rcases eq_or_lt_of_le hk with rfl | hk2
              · have hX2 : 2 ≤ X := by omega
                nlinarith
              · have hk2' : 2 ≤ k := by omega
                nlinarith
            · nlinarith
          have hsq : 0 < ((k + 2) * X) ^ 2 - Y ^ 2 := by
            have hid : ((k + 2) * X) ^ 2 - Y ^ 2 = 4 * (k * X ^ 2 - ε) := by
              linear_combination -hPell
            linarith
          have hk2X : 0 < (k + 2) * X := by positivity
          have hltY : Y < (k + 2) * X := by nlinarith
          linarith
        have hX'N : X'.toNat ≤ N := by omega
        have hε' : -ε = 1 ∨ -ε = -1 := by
          rcases hε with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (by norm_num)
        obtain ⟨m, hmε, hX'm, hY'm⟩ := ih hX'N hX'_nonneg hY'_nonneg hε' hnorm'
        refine ⟨m + 1, ?_, ?_, ?_⟩
        · rw [pow_succ, hmε]
          ring
        · have h2 := two_mul_kFib_succ k m
          rw [hX'm, hY'm] at hrecX
          omega
        · have h2 := two_mul_kLucas_succ k m
          rw [hX'm, hY'm] at hrecY
          omega

/-- **Nonnegative `+4` Richaud--Degert Pell parameterization.** For `1 ≤ k`, `0 ≤ X`, and `0 ≤ Y`
in `ℤ`, `Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = 4` holds if and only if `(X, Y) = (kFib k m, kLucas k m)`
for some even `m : ℕ`. -/
theorem sq_sub_mul_sq_eq_four_of_nonneg_iff {k X Y : ℤ} (hk : 1 ≤ k) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = 4 ↔ ∃ m : ℕ, Even m ∧ X = kFib k m ∧ Y = kLucas k m := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl, rfl⟩ := exists_kFib_kLucas_of_sq_sub_mul_sq_aux X.toNat hk le_rfl hX hY
      (Or.inl rfl) (by linarith)
    exact ⟨m, neg_one_pow_eq_one_iff.mp hm, rfl, rfl⟩
  · rintro ⟨m, hm, rfl, rfl⟩
    rw [kLucas_sq_sub_mul_kFib_sq, hm.neg_one_pow, mul_one]

/-- **Nonnegative `-4` Richaud--Degert Pell parameterization.** For `1 ≤ k`, `0 ≤ X`, and `0 ≤ Y`
in `ℤ`, `Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = -4` holds if and only if `(X, Y) = (kFib k m, kLucas k m)`
for some odd `m : ℕ`. -/
theorem sq_sub_mul_sq_eq_neg_four_of_nonneg_iff {k X Y : ℤ} (hk : 1 ≤ k) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) :
    Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = -4 ↔ ∃ m : ℕ, Odd m ∧ X = kFib k m ∧ Y = kLucas k m := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl, rfl⟩ := exists_kFib_kLucas_of_sq_sub_mul_sq_aux X.toNat hk le_rfl hX hY
      (Or.inr rfl) (by linarith)
    exact ⟨m, neg_one_pow_eq_neg_one_iff.mp hm, rfl, rfl⟩
  · rintro ⟨m, hm, rfl, rfl⟩
    rw [kLucas_sq_sub_mul_kFib_sq, hm.neg_one_pow]
    norm_num

/-- **Nonnegative alternating-sign Richaud--Degert Pell parameterization.** For `1 ≤ k`, `0 ≤ X`,
`0 ≤ Y` in `ℤ`, and `n : ℕ`, `Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = 4 * (-1) ^ n` holds if and only if
`(X, Y) = (kFib k m, kLucas k m)` for some `m : ℕ` with `m % 2 = n % 2`. -/
theorem sq_sub_mul_sq_eq_four_mul_neg_one_pow_of_nonneg_iff {k X Y : ℤ} (hk : 1 ≤ k) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (n : ℕ) :
    Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = 4 * (-1) ^ n ↔
      ∃ m : ℕ, m % 2 = n % 2 ∧ X = kFib k m ∧ Y = kLucas k m := by
  constructor
  · intro h
    have hε : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
      rcases n.even_or_odd with hn | hn
      · exact Or.inl hn.neg_one_pow
      · exact Or.inr hn.neg_one_pow
    obtain ⟨m, hm, rfl, rfl⟩ :=
      exists_kFib_kLucas_of_sq_sub_mul_sq_aux X.toNat hk le_rfl hX hY hε h
    exact ⟨m, neg_one_pow_eq_neg_one_pow_iff.mp hm, rfl, rfl⟩
  · rintro ⟨m, hmod, rfl, rfl⟩
    rw [kLucas_sq_sub_mul_kFib_sq, ← neg_one_pow_eq_neg_one_pow_iff.mpr hmod]

/-- **Complete Richaud--Degert `4 * (-1) ^ n` Pell parameterization over `ℤ`.** For `1 ≤ k` in `ℤ`
and `n : ℕ`, an integer pair `(X, Y)` satisfies `Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = 4 * (-1) ^ n` if and
only if `(X, Y) = (± kFib k m, ± kLucas k m)` for some `m : ℕ` with `m % 2 = n % 2`. -/
theorem sq_sub_mul_sq_eq_four_mul_neg_one_pow_iff {k X Y : ℤ} (hk : 1 ≤ k) (n : ℕ) :
    Y ^ 2 - (k ^ 2 + 4) * X ^ 2 = 4 * (-1) ^ n ↔
      ∃ m : ℕ, m % 2 = n % 2 ∧ (X = kFib k m ∨ X = -kFib k m) ∧
        (Y = kLucas k m ∨ Y = -kLucas k m) := by
  constructor
  · intro h
    have habs : |Y| ^ 2 - (k ^ 2 + 4) * |X| ^ 2 = 4 * (-1) ^ n := by
      rwa [sq_abs, sq_abs]
    obtain ⟨m, hmod, hX, hY⟩ := (sq_sub_mul_sq_eq_four_mul_neg_one_pow_of_nonneg_iff hk
      (abs_nonneg X) (abs_nonneg Y) n).mp habs
    refine ⟨m, hmod, ?_, ?_⟩
    · rcases abs_choice X with hX' | hX'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases abs_choice Y with hY' | hY'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · rintro ⟨m, hmod, hX, hY⟩
    have hX2 : X ^ 2 = kFib k m ^ 2 := by rcases hX with rfl | rfl <;> ring
    have hY2 : Y ^ 2 = kLucas k m ^ 2 := by rcases hY with rfl | rfl <;> ring
    rw [hX2, hY2, kLucas_sq_sub_mul_kFib_sq, ← neg_one_pow_eq_neg_one_pow_iff.mpr hmod]

/-- **Complete Richaud--Degert `+4` Pell parameterization over `ℤ`.** For `1 ≤ k`,
`Pell.IsPosSignedPellFourSol (k ^ 2 + 4) Y X` holds if and only if
`(X, Y) = (± kFib k m, ± kLucas k m)` for some even `m : ℕ`. -/
theorem isPosSignedPellFourSol_kFib_kLucas_iff {k X Y : ℤ} (hk : 1 ≤ k) :
    Pell.IsPosSignedPellFourSol (k ^ 2 + 4) Y X ↔
      ∃ m : ℕ, Even m ∧ (X = kFib k m ∨ X = -kFib k m) ∧
        (Y = kLucas k m ∨ Y = -kLucas k m) := by
  rw [Pell.isPosSignedPellFourSol_iff]
  have h0 := sq_sub_mul_sq_eq_four_mul_neg_one_pow_iff (X := X) (Y := Y) hk 0
  rw [pow_zero, mul_one] at h0
  rw [h0]
  refine exists_congr fun m ↦ ?_
  rw [Nat.zero_mod, ← Nat.even_iff]

/-- **Complete Richaud--Degert `-4` Pell parameterization over `ℤ`.** For `1 ≤ k`,
`Pell.IsNegSignedPellFourSol (k ^ 2 + 4) Y X` holds if and only if
`(X, Y) = (± kFib k m, ± kLucas k m)` for some odd `m : ℕ`. -/
theorem isNegSignedPellFourSol_kFib_kLucas_iff {k X Y : ℤ} (hk : 1 ≤ k) :
    Pell.IsNegSignedPellFourSol (k ^ 2 + 4) Y X ↔
      ∃ m : ℕ, Odd m ∧ (X = kFib k m ∨ X = -kFib k m) ∧
        (Y = kLucas k m ∨ Y = -kLucas k m) := by
  rw [Pell.isNegSignedPellFourSol_iff]
  have h1 := sq_sub_mul_sq_eq_four_mul_neg_one_pow_iff (X := X) (Y := Y) hk 1
  have h4 : (4 : ℤ) * (-1) ^ 1 = -4 := by norm_num
  rw [h4] at h1
  rw [h1]
  refine exists_congr fun m ↦ ?_
  have h1mod : 1 % 2 = 1 := rfl
  rw [h1mod, ← Nat.odd_iff]

/-- **Complete Richaud--Degert signed `±4` Pell parameterization over `ℤ`.** For `1 ≤ k`,
`Pell.IsSignedPellFourSol (k ^ 2 + 4) Y X` holds if and only if
`(X, Y) = (± kFib k m, ± kLucas k m)` for some `m : ℕ`. -/
theorem isSignedPellFourSol_kFib_kLucas_iff {k X Y : ℤ} (hk : 1 ≤ k) :
    Pell.IsSignedPellFourSol (k ^ 2 + 4) Y X ↔
      ∃ m : ℕ, (X = kFib k m ∨ X = -kFib k m) ∧ (Y = kLucas k m ∨ Y = -kLucas k m) := by
  rw [Pell.isSignedPellFourSol_def, isPosSignedPellFourSol_kFib_kLucas_iff hk,
    isNegSignedPellFourSol_kFib_kLucas_iff hk]
  constructor
  · rintro (⟨m, _, hX, hY⟩ | ⟨m, _, hX, hY⟩) <;> exact ⟨m, hX, hY⟩
  · rintro ⟨m, hX, hY⟩
    rcases m.even_or_odd with hm | hm
    · exact Or.inl ⟨m, hm, hX, hY⟩
    · exact Or.inr ⟨m, hm, hX, hY⟩

/-! ### Non-vacuity and sharpness witnesses over `ℤ` -/

/-- Non-squarefree Richaud--Degert `-4` Pell witness at `k = 2` (`k ^ 2 + 4 = 8`):
`(X, Y) = (5, 14) = (kFib 2 3, kLucas 2 3)` solves `14 ^ 2 - 8 * 5 ^ 2 = -4`. -/
theorem isNegSignedPellFourSol_kFib_kLucas_two_three :
    kFib (2 : ℤ) 3 = 5 ∧ kLucas (2 : ℤ) 3 = 14 ∧
      Pell.IsNegSignedPellFourSol ((2 : ℤ) ^ 2 + 4) 14 5 := by
  have hF : kFib (2 : ℤ) 3 = 5 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, kFib_add_two, kFib_two, kFib_one]
    norm_num
  have hL : kLucas (2 : ℤ) 3 = 14 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, kLucas_add_two, kLucas_two, kLucas_one]
    norm_num
  refine ⟨hF, hL, ?_⟩
  rw [isNegSignedPellFourSol_kFib_kLucas_iff (by norm_num)]
  exact ⟨3, by decide, Or.inl hF.symm, Or.inl hL.symm⟩

/-- Non-squarefree Richaud--Degert `+4` Pell witness at `k = 2` (`k ^ 2 + 4 = 8`):
`(X, Y) = (12, 34) = (kFib 2 4, kLucas 2 4)` solves `34 ^ 2 - 8 * 12 ^ 2 = 4`. -/
theorem isPosSignedPellFourSol_kFib_kLucas_two_four :
    kFib (2 : ℤ) 4 = 12 ∧ kLucas (2 : ℤ) 4 = 34 ∧
      Pell.IsPosSignedPellFourSol ((2 : ℤ) ^ 2 + 4) 34 12 := by
  rcases isNegSignedPellFourSol_kFib_kLucas_two_three with ⟨hF3, hL3, _⟩
  have hF4 : kFib (2 : ℤ) 4 = 12 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, kFib_add_two, hF3, kFib_two]
    norm_num
  have hL4 : kLucas (2 : ℤ) 4 = 34 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, kLucas_add_two, hL3, kLucas_two]
    norm_num
  refine ⟨hF4, hL4, ?_⟩
  rw [isPosSignedPellFourSol_kFib_kLucas_iff (by norm_num)]
  exact ⟨4, by decide, Or.inl hF4.symm, Or.inl hL4.symm⟩

private lemma eq_one_of_kFib_neg_one_eq_one {m : ℕ} (h : (1 : ℤ) = kFib (-1) m) : m = 1 := by
  match m with
  | 0 =>
    rw [kFib_zero] at h
    norm_num at h
  | 1 => rfl
  | 2 =>
    rw [kFib_two] at h
    norm_num at h
  | m' + 3 =>
    exfalso
    have hneg := kFib_neg (1 : ℤ) (m' + 3)
    rw [kFib_one_eq_fib] at hneg
    have h1 : kFib (-1 : ℤ) (m' + 3) = -((-1 : ℤ) ^ (m' + 3) * (Nat.fib (m' + 3) : ℤ)) := hneg
    rw [h1] at h
    have hfib_nat : 2 ≤ Nat.fib (m' + 3) := by
      have hm : Nat.fib 3 ≤ Nat.fib (m' + 3) := Nat.fib_mono (by omega)
      have hf3 : Nat.fib 3 = 2 := by decide
      omega
    have hfib : (2 : ℤ) ≤ (Nat.fib (m' + 3) : ℤ) := by exact_mod_cast hfib_nat
    rcases (m' + 3).even_or_odd with hm | hm
    · rw [hm.neg_one_pow, one_mul] at h
      linarith
    · rw [hm.neg_one_pow, neg_one_mul, neg_neg] at h
      linarith

/-- Sharpness of `1 ≤ k` in `sq_sub_mul_sq_eq_neg_four_of_nonneg_iff`: at `k = -1`, the nonnegative
pair `(X, Y) = (1, 1)` satisfies `1 ^ 2 - ((-1) ^ 2 + 4) * 1 ^ 2 = -4`, yet is not of the form
`(kFib (-1) m, kLucas (-1) m)` for any `m : ℕ`. -/
theorem not_exists_kFib_kLucas_neg_one_eq_one :
    (1 : ℤ) ^ 2 - ((-1 : ℤ) ^ 2 + 4) * (1 : ℤ) ^ 2 = -4 ∧
      ¬ ∃ m : ℕ, (1 : ℤ) = kFib (-1) m ∧ (1 : ℤ) = kLucas (-1) m := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨m, hF, hL⟩
  obtain rfl := eq_one_of_kFib_neg_one_eq_one hF
  rw [kLucas_one] at hL
  norm_num at hL

/-- Sharpness of `1 ≤ k` in `sq_sub_mul_sq_eq_four_of_nonneg_iff`: at `k = -1`, the nonnegative
pair `(X, Y) = (1, 3)` satisfies `3 ^ 2 - ((-1) ^ 2 + 4) * 1 ^ 2 = 4`, yet is not of the form
`(kFib (-1) m, kLucas (-1) m)` for any `m : ℕ`. -/
theorem not_exists_kFib_kLucas_neg_one_eq_one_three :
    (3 : ℤ) ^ 2 - ((-1 : ℤ) ^ 2 + 4) * (1 : ℤ) ^ 2 = 4 ∧
      ¬ ∃ m : ℕ, (1 : ℤ) = kFib (-1) m ∧ (3 : ℤ) = kLucas (-1) m := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨m, hF, hL⟩
  obtain rfl := eq_one_of_kFib_neg_one_eq_one hF
  rw [kLucas_one] at hL
  norm_num at hL

end MetallicInt

end LinearRecurrence
