module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.Polynomial.Dickson

import TauCeti.Algebra.LinearRecurrence.OrderTwo
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Second-Order Linear Recurrences, Binet Formulas, and Lucas Sequences

This file develops the algebraic theory of homogeneous second-order linear recurrences
`u (n + 2) = p * u (n + 1) - q * u n` and the associated Lucas sequences `lucasU p q` and
`lucasV p q` over an arbitrary commutative ring `R` (and over a field `K` where division appears),
working under standard Lean axioms. Topics covered include:

1. **Second-order recurrences and Binet formulas**: `LinearRecurrence.orderTwo`, its characteristic
   polynomial, and division-free, field-valued, and repeated-root Binet formulas.
2. **Lucas sequences and polynomial realizations**: `LinearRecurrence.lucasU` and
   `LinearRecurrence.lucasV`, ring-homomorphism compatibility, Dickson polynomial realizations
   `V_n(p, q) = D_1(n, q)(p)` and `U_{n + 1}(p, q) = D_2(n, q)(p)`, rescaled Chebyshev
   identification `V_n(p, 1) = C_n(p)`, and monicity and degree of `D_1(n, a)`.
3. **Ring identities, composition, and divisibility**: Cassini--Simson and discriminant identities,
   companion relations, addition, subtraction, and duplication laws, the Clebsch--Gordan product
   expansion, multiple recurrence and divisibility `d ∣ k → U_d ∣ U_k`, homogeneous scaling,
   Dickson and Lucas composition laws, quadratic parameter-shift identities, and specialization to
   `Nat.fib`.

## Main definitions

* `LinearRecurrence.orderTwo`: the second-order recurrence `u (n + 2) = p * u (n + 1) - q * u n`
  with coefficient tuple `![-q, p]` and characteristic polynomial `X ^ 2 - C p * X + C q`.
* `LinearRecurrence.lucasU`, `LinearRecurrence.lucasV`: the Lucas sequences of the first and
  second kinds with parameters `(p, q)`.

## Main results

* `LinearRecurrence.sub_mul_eq_of_isSolution_orderTwo`,
  `LinearRecurrence.eq_div_of_isSolution_orderTwo`,
  `LinearRecurrence.succ_eq_of_isSolution_orderTwo_sq`,
  `LinearRecurrence.mul_eq_of_isSolution_orderTwo_sq`: division-free, field-valued, and
  repeated-root Binet formulas for solutions of `orderTwo`.
* `LinearRecurrence.map_lucasU`, `LinearRecurrence.map_lucasV`: ring-homomorphism compatibility.
* `LinearRecurrence.lucasV_eq_dickson`, `LinearRecurrence.lucasU_succ_eq_dickson`,
  `LinearRecurrence.lucasV_one_eq_chebyshev_C`, `LinearRecurrence.monic_dickson_one`,
  `LinearRecurrence.natDegree_dickson_one`: Dickson and Chebyshev polynomial realizations.
* `LinearRecurrence.sub_mul_lucasU_eq_sub_pow`, `LinearRecurrence.lucasV_eq_add_pow`,
  `LinearRecurrence.lucasU_eq_of_repeated_root`, `LinearRecurrence.lucasV_eq_of_repeated_root`:
  symmetric-root and repeated-root closed forms for Lucas sequences.
* `LinearRecurrence.lucasU_sq_sub_mul`,
  `LinearRecurrence.lucasV_sq_sub_discriminant_mul_lucasU_sq`: the Cassini--Simson and
  discriminant identities.
* `LinearRecurrence.lucasU_add_add_mul_sub`, `LinearRecurrence.lucasV_add_add_mul_sub`,
  `LinearRecurrence.lucasU_add_sub_mul_sub`, `LinearRecurrence.lucasV_add_sub_mul_sub`,
  `LinearRecurrence.lucasU_add_one`, `LinearRecurrence.lucasU_two_mul`,
  `LinearRecurrence.lucasV_two_mul`, `LinearRecurrence.lucasV_two_mul_add_one`,
  `LinearRecurrence.lucasU_succ_mul_lucasU_succ`, `LinearRecurrence.lucasU_mul_add_two`,
  `LinearRecurrence.lucasU_dvd_lucasU_mul`, `LinearRecurrence.lucasU_dvd_of_dvd`: addition,
  subtraction, duplication, Clebsch--Gordan product expansion, and divisibility along multiples.
* `LinearRecurrence.lucasV_sq_mul`, `LinearRecurrence.dickson_one_mul`,
  `LinearRecurrence.lucasV_mul`, `LinearRecurrence.lucasV_two_mul_self_eq`,
  `LinearRecurrence.lucasV_two_mul_self_div_eq`, `LinearRecurrence.lucasU_one_neg_one_eq_fib`:
  scaling, Dickson and Lucas composition, quadratic parameter shift, and Fibonacci specialization.

## References

* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs, vol. 104, American Mathematical Society, 2003,
  DOI:10.1090/surv/104.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  DOI:10.1002/9781118033067.
* D. H. Lehmer, *An Extended Theory of Lucas' Functions*, Annals of Mathematics **31** (1930),
  no. 3, 419--448, DOI:10.2307/1968235.
* P. Ribenboim and W. L. McDaniel, *The Square Terms in Lucas Sequences*, Journal of Number
  Theory **58** (1996), no. 1, 104--123, DOI:10.1006/jnth.1996.0068.
* Robert Frontczak, Taras Goy, *Chebyshev-Fibonacci polynomial relations using generating
  functions*, arXiv:2103.08015 (2021) (source licensed under CC BY 4.0).

## Tags

linear recurrence, Lucas sequence, Binet formula, Dickson polynomial, Chebyshev polynomial
-/

public section

namespace LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Second-order linear recurrences -/

/-- The second-order homogeneous linear recurrence `u (n + 2) = p * u (n + 1) - q * u n`
over a commutative ring `R`, represented with order `2` and coefficient tuple `![-q, p]`. -/
@[expose]
def orderTwo (p q : R) : LinearRecurrence R :=
  ⟨2, ![-q, p]⟩

/-- Explicit structure representation of `orderTwo p q`. -/
theorem orderTwo_def (p q : R) : orderTwo p q = ⟨2, ![-q, p]⟩ :=
  rfl

@[simp, grind =]
theorem orderTwo_order (p q : R) : (orderTwo p q).order = 2 :=
  rfl

/-- The order of `orderTwo p q` is nonzero (`2 ≠ 0`), enabling numeral indexing into
`(orderTwo p q).coeffs`. -/
@[expose]
instance instNeZeroOrderOrderTwo (p q : R) : NeZero (orderTwo p q).order :=
  ⟨by simp⟩

@[simp, grind =]
theorem orderTwo_coeffs_zero (p q : R) : (orderTwo p q).coeffs 0 = -q :=
  rfl

@[simp, grind =]
theorem orderTwo_coeffs_one (p q : R) : (orderTwo p q).coeffs 1 = p :=
  rfl

/-- A sequence `u : ℕ → R` solves `orderTwo p q` if and only if
`u (n + 2) = p * u (n + 1) - q * u n` for all `n : ℕ`. -/
@[grind =]
theorem isSolution_orderTwo_iff (p q : R) {u : ℕ → R} :
    (orderTwo p q).IsSolution u ↔ ∀ n, u (n + 2) = p * u (n + 1) - q * u n := by
  unfold IsSolution
  refine forall_congr' fun n ↦ ?_
  rw [orderTwo_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, add_zero]
  exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by rw [h]; ring⟩

/-- The characteristic polynomial of `orderTwo p q` is `X ^ 2 - C p * X + C q`. -/
@[simp]
theorem charPoly_orderTwo (p q : R) :
    (orderTwo p q).charPoly =
      Polynomial.X ^ 2 - Polynomial.C p * Polynomial.X + Polynomial.C q := by
  rw [orderTwo_def, charPoly, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_neg, one_mul, pow_zero, mul_one, pow_one]
  ring

/-! ### Binet and repeated-root formulas over a commutative ring -/

/-- For any solution `u` of `orderTwo (α + β) (α * β)` over a commutative ring `R`, the shifted
difference `u (n + 1) - β * u n` forms a geometric progression with ratio `α`. -/
theorem sub_mul_eq_pow_mul_of_isSolution_orderTwo {α β : R} {u : ℕ → R}
    (hu : (orderTwo (α + β) (α * β)).IsSolution u) (n : ℕ) :
    u (n + 1) - β * u n = α ^ n * (u 1 - β * u 0) := by
  rw [isSolution_orderTwo_iff] at hu
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      u (n + 2) - β * u (n + 1)
        = ((α + β) * u (n + 1) - α * β * u n) - β * u (n + 1) := by rw [hu n]
      _ = α * (u (n + 1) - β * u n) := by ring
      _ = α * (α ^ n * (u 1 - β * u 0)) := by rw [ih]
      _ = α ^ (n + 1) * (u 1 - β * u 0) := by ring

/-- **Division-free Binet formula.** Over any commutative ring `R`, every solution `u` of
`orderTwo (α + β) (α * β)` satisfies
`(α - β) * u n = (u 1 - β * u 0) * α ^ n - (u 1 - α * u 0) * β ^ n`. -/
theorem sub_mul_eq_of_isSolution_orderTwo {α β : R} {u : ℕ → R}
    (hu : (orderTwo (α + β) (α * β)).IsSolution u) (n : ℕ) :
    (α - β) * u n = (u 1 - β * u 0) * α ^ n - (u 1 - α * u 0) * β ^ n := by
  have h₁ := sub_mul_eq_pow_mul_of_isSolution_orderTwo hu n
  have hu' : (orderTwo (β + α) (β * α)).IsSolution u := by
    rwa [add_comm, mul_comm]
  have h₂ := sub_mul_eq_pow_mul_of_isSolution_orderTwo hu' n
  calc
    (α - β) * u n = (u (n + 1) - β * u n) - (u (n + 1) - α * u n) := by ring
    _ = α ^ n * (u 1 - β * u 0) - β ^ n * (u 1 - α * u 0) := by rw [h₁, h₂]
    _ = (u 1 - β * u 0) * α ^ n - (u 1 - α * u 0) * β ^ n := by ring

/-- **Repeated-root Binet formula (shifted form).** Over any commutative ring `R`, every solution
`u` of `orderTwo (2 * α) (α ^ 2)` satisfies
`u (n + 1) = α ^ (n + 1) * u 0 + (n + 1 : R) * (u 1 - α * u 0) * α ^ n`. -/
theorem succ_eq_of_isSolution_orderTwo_sq {α : R} {u : ℕ → R}
    (hu : (orderTwo (2 * α) (α ^ 2)).IsSolution u) (n : ℕ) :
    u (n + 1) = α ^ (n + 1) * u 0 + (n + 1 : R) * (u 1 - α * u 0) * α ^ n := by
  have hu' : (orderTwo (α + α) (α * α)).IsSolution u := by
    rwa [← two_mul, ← sq]
  induction n with
  | zero =>
    simp only [zero_add, pow_one, Nat.cast_zero, pow_zero, mul_one, one_mul]
    ring
  | succ n ih =>
    have hstep := sub_mul_eq_pow_mul_of_isSolution_orderTwo hu' (n + 1)
    calc
      u (n + 2) = (u (n + 2) - α * u (n + 1)) + α * u (n + 1) := by ring
      _ = α ^ (n + 1) * (u 1 - α * u 0) +
            α * (α ^ (n + 1) * u 0 + (n + 1 : R) * (u 1 - α * u 0) * α ^ n) := by
          rw [hstep, ih]
      _ = α ^ (n + 2) * u 0 + ((n + 1 : ℕ) + 1 : R) * (u 1 - α * u 0) * α ^ (n + 1) := by
          push_cast
          ring

/-- **Repeated-root Binet formula (unshifted form).** Over any commutative ring `R`, every
solution `u` of `orderTwo (2 * α) (α ^ 2)` satisfies
`α * u n = α ^ (n + 1) * u 0 + (n : R) * (u 1 - α * u 0) * α ^ n`. -/
theorem mul_eq_of_isSolution_orderTwo_sq {α : R} {u : ℕ → R}
    (hu : (orderTwo (2 * α) (α ^ 2)).IsSolution u) (n : ℕ) :
    α * u n = α ^ (n + 1) * u 0 + (n : R) * (u 1 - α * u 0) * α ^ n := by
  have hu' : (orderTwo (α + α) (α * α)).IsSolution u := by
    rwa [← two_mul, ← sq]
  have h₁ := succ_eq_of_isSolution_orderTwo_sq hu n
  have h₂ := sub_mul_eq_pow_mul_of_isSolution_orderTwo hu' n
  calc
    α * u n = u (n + 1) - (u (n + 1) - α * u n) := by ring
    _ = (α ^ (n + 1) * u 0 + (n + 1 : R) * (u 1 - α * u 0) * α ^ n) -
          α ^ n * (u 1 - α * u 0) := by rw [h₂, h₁]
    _ = α ^ (n + 1) * u 0 + (n : R) * (u 1 - α * u 0) * α ^ n := by ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Binet formula for distinct roots.** Over a field `K`, if `α ≠ β`, every solution `u` of
`orderTwo (α + β) (α * β)` is given by
`u n = ((u 1 - β * u 0) * α ^ n - (u 1 - α * u 0) * β ^ n) / (α - β)`. -/
theorem eq_div_of_isSolution_orderTwo {α β : K} (hne : α ≠ β) {u : ℕ → K}
    (hu : (orderTwo (α + β) (α * β)).IsSolution u) (n : ℕ) :
    u n = ((u 1 - β * u 0) * α ^ n - (u 1 - α * u 0) * β ^ n) / (α - β) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, sub_mul_eq_of_isSolution_orderTwo hu n]

end Field

section Lucas

variable {R : Type*} [CommRing R]

/-! ### Lucas sequences `U_n(p, q)` and `V_n(p, q)` -/

/-- The Lucas sequence of the first kind `U_n(p, q)` over a commutative ring `R`, defined by
`U_0 = 0`, `U_1 = 1`, and `U_{n + 2} = p * U_{n + 1} - q * U_n`. -/
@[expose]
def lucasU (p q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => p * lucasU p q (n + 1) - q * lucasU p q n

/-- The Lucas sequence of the second kind `V_n(p, q)` over a commutative ring `R`, defined by
`V_0 = 2`, `V_1 = p`, and `V_{n + 2} = p * V_{n + 1} - q * V_n`. -/
@[expose]
def lucasV (p q : R) : ℕ → R
  | 0 => 2
  | 1 => p
  | n + 2 => p * lucasV p q (n + 1) - q * lucasV p q n

/-- Recursive unfolding equation for `lucasU`. -/
theorem lucasU_def (p q : R) (n : ℕ) :
    lucasU p q n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => p * lucasU p q (n + 1) - q * lucasU p q n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Recursive unfolding equation for `lucasV`. -/
theorem lucasV_def (p q : R) (n : ℕ) :
    lucasV p q n = match n with
      | 0 => 2
      | 1 => p
      | n + 2 => p * lucasV p q (n + 1) - q * lucasV p q n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem lucasU_zero (p q : R) : lucasU p q 0 = 0 :=
  rfl

@[simp, grind =]
theorem lucasU_one (p q : R) : lucasU p q 1 = 1 :=
  rfl

@[simp, grind =]
theorem lucasU_add_two (p q : R) (n : ℕ) :
    lucasU p q (n + 2) = p * lucasU p q (n + 1) - q * lucasU p q n :=
  rfl

/-- Evaluation `U_2(p, q) = p`. -/
theorem lucasU_two (p q : R) : lucasU p q 2 = p := by simp

/-- Evaluation `U_3(p, q) = p ^ 2 - q`. -/
theorem lucasU_three (p q : R) : lucasU p q 3 = p ^ 2 - q := by simp [sq]

@[simp, grind =]
theorem lucasV_zero (p q : R) : lucasV p q 0 = 2 :=
  rfl

@[simp, grind =]
theorem lucasV_one (p q : R) : lucasV p q 1 = p :=
  rfl

@[simp, grind =]
theorem lucasV_add_two (p q : R) (n : ℕ) :
    lucasV p q (n + 2) = p * lucasV p q (n + 1) - q * lucasV p q n :=
  rfl

/-- Evaluation `V_2(p, q) = p ^ 2 - 2 * q`. -/
theorem lucasV_two (p q : R) : lucasV p q 2 = p ^ 2 - 2 * q := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, lucasV_add_two, lucasV_one, lucasV_zero, sq, mul_comm q 2]

/-- Evaluation `V_3(p, q) = p ^ 3 - 3 * p * q`. -/
theorem lucasV_three (p q : R) : lucasV p q 3 = p ^ 3 - 3 * p * q := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, lucasV_add_two, lucasV_two, lucasV_one]
  ring

private lemma map_orderTwo_seq {S : Type*} [CommRing S] (f : R →+* S) (p q : R)
    {u : ℕ → R} {v : ℕ → S} (h0 : f (u 0) = v 0) (h1 : f (u 1) = v 1)
    (hu : ∀ k, u (k + 2) = p * u (k + 1) - q * u k)
    (hv : ∀ k, v (k + 2) = f p * v (k + 1) - f q * v k) (n : ℕ) :
    f (u n) = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 => rw [hu, map_sub, map_mul, map_mul, hv, ih0, ih1]

/-- Ring homomorphisms commute with `lucasU`. -/
@[simp]
theorem map_lucasU {S : Type*} [CommRing S] (f : R →+* S) (p q : R) (n : ℕ) :
    f (lucasU p q n) = lucasU (f p) (f q) n :=
  map_orderTwo_seq f p q (by simp) (by simp) (lucasU_add_two p q)
    (lucasU_add_two (f p) (f q)) n

/-- Ring homomorphisms commute with `lucasV`. -/
@[simp]
theorem map_lucasV {S : Type*} [CommRing S] (f : R →+* S) (p q : R) (n : ℕ) :
    f (lucasV p q n) = lucasV (f p) (f q) n :=
  map_orderTwo_seq f p q (by simp [map_ofNat]) (by simp) (lucasV_add_two p q)
    (lucasV_add_two (f p) (f q)) n

/-! ### Bridges to Dickson and Chebyshev polynomials -/

/-- Evaluation of the first-kind Dickson polynomial `Polynomial.dickson 1 q n` at `p` equals
`lucasV p q n`. -/
theorem lucasV_eq_dickson (p q : R) (n : ℕ) :
    lucasV p q n = (Polynomial.dickson 1 q n).eval p := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [lucasV_zero, Polynomial.dickson_zero, Nat.cast_one]
    norm_num
  | one => simp
  | more n ih0 ih1 =>
    simp only [lucasV_add_two, Polynomial.dickson_add_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, ih0, ih1]

/-- Evaluation of the second-kind Dickson polynomial `Polynomial.dickson 2 q n` at `p` equals
`lucasU p q (n + 1)`. -/
theorem lucasU_succ_eq_dickson (p q : R) (n : ℕ) :
    lucasU p q (n + 1) = (Polynomial.dickson 2 q n).eval p := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, lucasU_one, Polynomial.dickson_zero]
    norm_num
  | one => simp
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, lucasU_add_two, ih1, ih0]
    simp only [Polynomial.dickson_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]

/-- At `q = 1`, `lucasV p 1 n` equals `Polynomial.Chebyshev.C R n` evaluated at `p`. -/
theorem lucasV_one_eq_chebyshev_C (p : R) (n : ℕ) :
    lucasV p 1 n = (Polynomial.Chebyshev.C R n).eval p := by
  rw [lucasV_eq_dickson, Polynomial.dickson_one_one_eq_chebyshev_C]

private lemma monic_and_natDegree_dickson_one [Nontrivial R] (a : R) :
    ∀ {n : ℕ}, 1 ≤ n →
      (Polynomial.dickson 1 a n).Monic ∧ (Polynomial.dickson 1 a n).natDegree = n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [Polynomial.monic_X]
  | 2, _ => by
    have h2 : Polynomial.dickson 1 a 2 = Polynomial.X ^ 2 - Polynomial.C (2 * a) := by
      rw [Polynomial.dickson_two, Nat.cast_one]
      have h31 : (3 - 1 : Polynomial R) = Polynomial.C 2 := by
        rw [show (3 - 1 : Polynomial R) = 2 by norm_num, Polynomial.C_ofNat]
      rw [h31, ← Polynomial.C_mul, mul_comm a 2]
    rw [h2]
    have hlt : (Polynomial.C (2 * a) : Polynomial R).degree <
        (Polynomial.X ^ 2 : Polynomial R).degree := by
      calc (Polynomial.C (2 * a) : Polynomial R).degree ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by decide
        _ = (Polynomial.X ^ 2 : Polynomial R).degree := by simp
    exact ⟨(Polynomial.monic_X_pow 2).sub_of_left hlt,
      by rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]⟩
  | n + 3, _ => by
    obtain ⟨hm1, hd1⟩ := monic_and_natDegree_dickson_one a (n := n + 2) (by omega)
    obtain ⟨_, _⟩ := monic_and_natDegree_dickson_one a (n := n + 1) (by omega)
    rw [Polynomial.dickson_add_two]
    have hXmon : (Polynomial.X * Polynomial.dickson 1 a (n + 2)).Monic :=
      Polynomial.monic_X.mul hm1
    have hXdeg : (Polynomial.X * Polynomial.dickson 1 a (n + 2)).natDegree = n + 3 := by
      rw [Polynomial.monic_X.natDegree_mul hm1, Polynomial.natDegree_X, hd1]
      omega
    have hlt_nat : (Polynomial.C a * Polynomial.dickson 1 a (n + 1)).natDegree <
        (Polynomial.X * Polynomial.dickson 1 a (n + 2)).natDegree := by
      have h1 := Polynomial.natDegree_C_mul_le a (Polynomial.dickson 1 a (n + 1))
      omega
    exact ⟨hXmon.sub_of_left (Polynomial.degree_lt_degree hlt_nat),
      (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_nat).trans hXdeg⟩

/-- For `n ≥ 1`, the first-kind Dickson polynomial `Polynomial.dickson 1 a n` is monic. -/
theorem monic_dickson_one {a : R} {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.dickson 1 a n).Monic := by
  nontriviality R
  exact (monic_and_natDegree_dickson_one a hn).1

/-- Over a nontrivial commutative ring `R`, `Polynomial.dickson 1 a n` has degree `n` for all
`n ≥ 1`. -/
theorem natDegree_dickson_one [Nontrivial R] {a : R} {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.dickson 1 a n).natDegree = n :=
  (monic_and_natDegree_dickson_one a hn).2

/-- The Lucas sequence `lucasU p q` solves `orderTwo p q`. -/
theorem isSolution_orderTwo_lucasU (p q : R) :
    (orderTwo p q).IsSolution (lucasU p q) :=
  (isSolution_orderTwo_iff p q).mpr (lucasU_add_two p q)

/-- The companion Lucas sequence `lucasV p q` solves `orderTwo p q`. -/
theorem isSolution_orderTwo_lucasV (p q : R) :
    (orderTwo p q).IsSolution (lucasV p q) :=
  (isSolution_orderTwo_iff p q).mpr (lucasV_add_two p q)

private theorem eq_of_isSolution_orderTwo {p q : R} {u v : ℕ → R}
    (hu : (orderTwo p q).IsSolution u) (hv : (orderTwo p q).IsSolution v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ n, u n = v n := by
  rw [isSolution_orderTwo_iff] at hu hv
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 => rw [hu n, hv n, ih0, ih1]

/-- Every solution `u` of `orderTwo p q` expands in terms of `lucasU p q` via
`u (n + 1) = u 1 * lucasU p q (n + 1) - q * u 0 * lucasU p q n`. -/
theorem succ_eq_lucasU_of_isSolution_orderTwo {p q : R} {u : ℕ → R}
    (hu : (orderTwo p q).IsSolution u) (n : ℕ) :
    u (n + 1) = u 1 * lucasU p q (n + 1) - q * u 0 * lucasU p q n := by
  have hu_shift : (orderTwo p q).IsSolution (fun k ↦ u (k + 1)) := by
    rw [isSolution_orderTwo_iff] at hu ⊢
    exact fun k ↦ hu (k + 1)
  have hrhs : (orderTwo p q).IsSolution
      (fun k ↦ u 1 * lucasU p q (k + 1) - q * u 0 * lucasU p q k) := by
    rw [isSolution_orderTwo_iff]
    intro k
    have hU1 := lucasU_add_two p q (k + 1)
    have hU0 := lucasU_add_two p q k
    calc
      u 1 * lucasU p q (k + 3) - q * u 0 * lucasU p q (k + 2)
        = u 1 * (p * lucasU p q (k + 2) - q * lucasU p q (k + 1)) -
            q * u 0 * (p * lucasU p q (k + 1) - q * lucasU p q k) := by rw [hU1, hU0]
      _ = p * (u 1 * lucasU p q (k + 2) - q * u 0 * lucasU p q (k + 1)) -
            q * (u 1 * lucasU p q (k + 1) - q * u 0 * lucasU p q k) := by ring
  refine eq_of_isSolution_orderTwo hu_shift hrhs (by simp) ?_ n
  have hu0 := (isSolution_orderTwo_iff p q).mp hu 0
  have hU2 := lucasU_add_two p q 0
  simp only [zero_add, lucasU_zero, lucasU_one, mul_zero, sub_zero, mul_one] at hu0 hU2 ⊢
  rw [hu0, hU2]
  ring

/-- Expression of the companion Lucas sequence `V_{n + 1}` in terms of `U_{n + 1}` and `U_n`. -/
theorem lucasV_succ_eq (p q : R) (n : ℕ) :
    lucasV p q (n + 1) = p * lucasU p q (n + 1) - 2 * q * lucasU p q n := by
  have h := succ_eq_lucasU_of_isSolution_orderTwo (isSolution_orderTwo_lucasV p q) n
  rw [lucasV_zero, lucasV_one] at h
  rw [h]
  ring

/-- Companion linear relation `2 * U_{n + 1} = p * U_n + V_n` over any commutative ring `R`. -/
theorem two_mul_lucasU_succ (p q : R) (n : ℕ) :
    2 * lucasU p q (n + 1) = p * lucasU p q n + lucasV p q n := by
  have hlhs : (orderTwo p q).IsSolution (fun k ↦ 2 * lucasU p q (k + 1)) := by
    rw [isSolution_orderTwo_iff]
    intro k
    rw [lucasU_add_two p q (k + 1)]
    ring
  have hrhs : (orderTwo p q).IsSolution (fun k ↦ p * lucasU p q k + lucasV p q k) := by
    rw [isSolution_orderTwo_iff]
    intro k
    rw [lucasU_add_two p q k, lucasV_add_two p q k]
    ring
  refine eq_of_isSolution_orderTwo hlhs hrhs (by simp) ?_ n
  have hU2 := lucasU_add_two p q 0
  simp only [zero_add, lucasU_zero, lucasU_one, lucasV_one, mul_zero, sub_zero, mul_one] at hU2 ⊢
  rw [hU2]
  ring

/-- Companion linear relation `V_n = 2 * U_{n + 1} - p * U_n` over any commutative ring `R`. -/
theorem lucasV_eq_two_mul_lucasU_succ_sub (p q : R) (n : ℕ) :
    lucasV p q n = 2 * lucasU p q (n + 1) - p * lucasU p q n := by
  rw [two_mul_lucasU_succ]
  ring

/-- Symmetric-root evaluation `(α - β) * U_n(α + β, α * β) = α ^ n - β ^ n` over any
commutative ring `R`. -/
theorem sub_mul_lucasU_eq_sub_pow (α β : R) (n : ℕ) :
    (α - β) * lucasU (α + β) (α * β) n = α ^ n - β ^ n := by
  simpa using sub_mul_eq_of_isSolution_orderTwo (isSolution_orderTwo_lucasU (α + β) (α * β)) n

/-- Symmetric-root evaluation `V_n(α + β, α * β) = α ^ n + β ^ n` over any commutative ring `R`. -/
theorem lucasV_eq_add_pow (α β : R) (n : ℕ) :
    lucasV (α + β) (α * β) n = α ^ n + β ^ n := by
  have hpow : (orderTwo (α + β) (α * β)).IsSolution (fun k ↦ α ^ k + β ^ k) := by
    rw [isSolution_orderTwo_iff]
    intro k
    ring
  exact eq_of_isSolution_orderTwo (isSolution_orderTwo_lucasV (α + β) (α * β)) hpow
    (by norm_num) (by simp) n

/-- Repeated-root closed form for `lucasU`: for `n ≥ 1`, `U_n(2 * α, α ^ 2) = n * α ^ (n - 1)`. -/
theorem lucasU_eq_of_repeated_root (α : R) {n : ℕ} (hn : 1 ≤ n) :
    lucasU (2 * α) (α ^ 2) n = (n : R) * α ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := succ_eq_of_isSolution_orderTwo_sq
    (isSolution_orderTwo_lucasU (2 * α) (α ^ 2)) m
  simp only [lucasU_zero, mul_zero, zero_add, lucasU_one, sub_zero, mul_one,
    Nat.add_sub_cancel] at h ⊢
  push_cast
  exact h

/-- Repeated-root closed form for `lucasV`: `V_n(2 * α, α ^ 2) = 2 * α ^ n` for all `n : ℕ`. -/
theorem lucasV_eq_of_repeated_root (α : R) (n : ℕ) :
    lucasV (2 * α) (α ^ 2) n = 2 * α ^ n := by
  simpa only [two_mul, ← sq] using lucasV_eq_add_pow α α n

/-- **Cassini--Simson identity for Lucas sequences.** Over any commutative ring `R`,
`U_{n + 1}^2 - U_{n + 2} * U_n = q ^ n`. -/
theorem lucasU_sq_sub_mul (p q : R) (n : ℕ) :
    lucasU p q (n + 1) ^ 2 - lucasU p q (n + 2) * lucasU p q n = q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      lucasU p q (n + 2) ^ 2 - lucasU p q (n + 3) * lucasU p q (n + 1)
        = lucasU p q (n + 2) ^ 2 -
            (p * lucasU p q (n + 2) - q * lucasU p q (n + 1)) * lucasU p q (n + 1) := by
          rw [lucasU_add_two p q (n + 1)]
      _ = lucasU p q (n + 2) * (lucasU p q (n + 2) - p * lucasU p q (n + 1)) +
            q * lucasU p q (n + 1) ^ 2 := by ring
      _ = lucasU p q (n + 2) * (p * lucasU p q (n + 1) - q * lucasU p q n -
            p * lucasU p q (n + 1)) + q * lucasU p q (n + 1) ^ 2 := by
          nth_rw 2 [lucasU_add_two p q n]
      _ = q * (lucasU p q (n + 1) ^ 2 - lucasU p q (n + 2) * lucasU p q n) := by ring
      _ = q ^ (n + 1) := by rw [ih]; ring

/-- **Discriminant identity for Lucas sequences.** Over any commutative ring `R`,
`V_n^2 - (p^2 - 4 * q) * U_n^2 = 4 * q ^ n`. -/
theorem lucasV_sq_sub_discriminant_mul_lucasU_sq (p q : R) (n : ℕ) :
    lucasV p q n ^ 2 - (p ^ 2 - 4 * q) * lucasU p q n ^ 2 = 4 * q ^ n := by
  rw [lucasV_eq_two_mul_lucasU_succ_sub]
  calc
    (2 * lucasU p q (n + 1) - p * lucasU p q n) ^ 2 -
        (p ^ 2 - 4 * q) * lucasU p q n ^ 2
      = 4 * (lucasU p q (n + 1) ^ 2 -
          (p * lucasU p q (n + 1) - q * lucasU p q n) * lucasU p q n) := by ring
    _ = 4 * (lucasU p q (n + 1) ^ 2 - lucasU p q (n + 2) * lucasU p q n) := by
        rw [← lucasU_add_two p q n]
    _ = 4 * q ^ n := by rw [lucasU_sq_sub_mul p q n]

private lemma lucas_rec_add_sub_rec {p q sgn : R} {w f g : ℕ → R}
    (hw : ∀ k, w (k + 2) = p * w (k + 1) - q * w k)
    (hf : ∀ k, f (k + 2) = p * f (k + 1) - q * f k)
    (h0 : ∀ n, w n + sgn * w n = f 0 * g n)
    (h1 : ∀ n, 1 ≤ n → w (n + 1) + sgn * q * w (n - 1) = f 1 * g n)
    {m n : ℕ} (hmn : m ≤ n) :
    w (n + m) + sgn * q ^ m * w (n - m) = f m * g n := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simpa using h0 n
  | one =>
    simpa [pow_one, mul_assoc] using h1 n hmn
  | more m ih0 ih1 =>
    have hstep : w (n - m) = p * w (n - (m + 1)) - q * w (n - (m + 2)) := by
      have h := hw (n - (m + 2))
      rwa [show n - (m + 2) + 2 = n - m by omega,
        show n - (m + 2) + 1 = n - (m + 1) by omega] at h
    have hA : w (n + (m + 2)) + sgn * q ^ (m + 2) * w (n - (m + 2)) =
        p * (w (n + (m + 1)) + sgn * q ^ (m + 1) * w (n - (m + 1))) -
          q * (w (n + m) + sgn * q ^ m * w (n - m)) := by
      have hwadd := hw (n + m)
      rw [show n + m + 2 = n + (m + 2) by omega,
        show n + m + 1 = n + (m + 1) by omega] at hwadd
      have hq : q * w (n - (m + 2)) = p * w (n - (m + 1)) - w (n - m) := by
        linear_combination hstep
      calc w (n + (m + 2)) + sgn * q ^ (m + 2) * w (n - (m + 2))
        _ = (p * w (n + (m + 1)) - q * w (n + m)) +
              sgn * q ^ (m + 1) * (q * w (n - (m + 2))) := by
            rw [hwadd, pow_succ]; ring
        _ = (p * w (n + (m + 1)) - q * w (n + m)) +
              sgn * q ^ (m + 1) * (p * w (n - (m + 1)) - w (n - m)) := by rw [hq]
        _ = p * (w (n + (m + 1)) + sgn * q ^ (m + 1) * w (n - (m + 1))) -
              q * (w (n + m) + sgn * q ^ m * w (n - m)) := by
            rw [pow_succ]; ring
    rw [hA, ih1 (by omega), ih0 (by omega), hf m]
    ring

/-- Addition identity `U_{n + m} + q^m * U_{n - m} = V_m * U_n` for `m ≤ n`. -/
theorem lucasU_add_add_mul_sub (p q : R) {m n : ℕ} (hmn : m ≤ n) :
    lucasU p q (n + m) + q ^ m * lucasU p q (n - m) = lucasV p q m * lucasU p q n := by
  have h := lucas_rec_add_sub_rec (p := p) (q := q) (sgn := 1)
    (w := lucasU p q) (f := lucasV p q) (g := lucasU p q)
    (lucasU_add_two p q) (lucasV_add_two p q)
    (fun k ↦ by simp [two_mul])
    (fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [lucasU_add_two])
    hmn
  simpa only [one_mul] using h

/-- Addition identity `V_{n + m} + q^m * V_{n - m} = V_m * V_n` for `m ≤ n`. -/
theorem lucasV_add_add_mul_sub (p q : R) {m n : ℕ} (hmn : m ≤ n) :
    lucasV p q (n + m) + q ^ m * lucasV p q (n - m) = lucasV p q m * lucasV p q n := by
  have h := lucas_rec_add_sub_rec (p := p) (q := q) (sgn := 1)
    (w := lucasV p q) (f := lucasV p q) (g := lucasV p q)
    (lucasV_add_two p q) (lucasV_add_two p q)
    (fun k ↦ by simp [two_mul])
    (fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [lucasV_add_two])
    hmn
  simpa only [one_mul] using h

/-- Subtraction identity `U_{n + m} - q^m * U_{n - m} = U_m * V_n` for `m ≤ n`. -/
theorem lucasU_add_sub_mul_sub (p q : R) {m n : ℕ} (hmn : m ≤ n) :
    lucasU p q (n + m) - q ^ m * lucasU p q (n - m) = lucasU p q m * lucasV p q n := by
  have h := lucas_rec_add_sub_rec (p := p) (q := q) (sgn := -1)
    (w := lucasU p q) (f := lucasU p q) (g := lucasV p q)
    (lucasU_add_two p q) (lucasU_add_two p q)
    (fun k ↦ by simp)
    (fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, lucasU_add_two, lucasV_succ_eq]
      simp; ring)
    hmn
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h

/-- Subtraction identity `V_{n + m} - q^m * V_{n - m} = (p^2 - 4 * q) * U_m * U_n` for
`m ≤ n`. -/
theorem lucasV_add_sub_mul_sub (p q : R) {m n : ℕ} (hmn : m ≤ n) :
    lucasV p q (n + m) - q ^ m * lucasV p q (n - m) =
      (p ^ 2 - 4 * q) * lucasU p q m * lucasU p q n := by
  have h := lucas_rec_add_sub_rec (p := p) (q := q) (sgn := -1)
    (w := lucasV p q) (f := lucasU p q) (g := fun k ↦ (p ^ 2 - 4 * q) * lucasU p q k)
    (lucasV_add_two p q) (lucasU_add_two p q)
    (fun k ↦ by simp)
    (fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, lucasV_add_two, lucasV_succ_eq,
        lucasV_eq_two_mul_lucasU_succ_sub]
      simp; ring)
    hmn
  linear_combination h

/-- **Addition law for `lucasU`.** Over any commutative ring `R`,
`U_{m + n + 1} = U_{m + 1} * U_{n + 1} - q * U_m * U_n`. -/
theorem lucasU_add_one (p q : R) (m n : ℕ) :
    lucasU p q (m + n + 1) =
      lucasU p q (m + 1) * lucasU p q (n + 1) - q * lucasU p q m * lucasU p q n := by
  have hshift : (orderTwo p q).IsSolution (fun k ↦ lucasU p q (m + k)) := by
    rw [isSolution_orderTwo_iff]
    intro k
    simpa only [add_assoc] using lucasU_add_two p q (m + k)
  simpa only [add_zero, ← add_assoc] using succ_eq_lucasU_of_isSolution_orderTwo hshift n

/-- **Duplication law for `lucasU`.** Over any commutative ring `R`, `U_{2 * n} = U_n * V_n`. -/
theorem lucasU_two_mul (p q : R) (n : ℕ) :
    lucasU p q (2 * n) = lucasU p q n * lucasV p q n := by
  cases n with
  | zero => simp
  | succ m =>
    have hidx : 2 * (m + 1) = m + (m + 1) + 1 := by omega
    rw [hidx, lucasU_add_one p q m (m + 1), lucasU_add_two p q m, lucasV_succ_eq p q m]
    ring

/-- **Duplication law for `lucasV`.** Over any commutative ring `R`,
`V_{2 * n} = V_n ^ 2 - 2 * q ^ n`. -/
theorem lucasV_two_mul (p q : R) (n : ℕ) :
    lucasV p q (2 * n) = lucasV p q n ^ 2 - 2 * q ^ n := by
  cases n with
  | zero => norm_num
  | succ m =>
    have hidx : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    have hodd : 2 * m + 1 = m + m + 1 := by omega
    have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hcass := lucasU_sq_sub_mul p q m
    rw [lucasU_add_two p q m] at hcass
    calc
      lucasV p q (2 * (m + 1))
        = lucasV p q (2 * m + 1 + 1) := by rw [hidx]
      _ = p * lucasU p q (2 * (m + 1)) - 2 * q * lucasU p q (m + m + 1) := by
          rw [lucasV_succ_eq p q (2 * m + 1), h2, hodd]
      _ = p * (lucasU p q (m + 1) * lucasV p q (m + 1)) -
            2 * q * (lucasU p q (m + 1) * lucasU p q (m + 1) -
              q * lucasU p q m * lucasU p q m) := by
          rw [lucasU_two_mul p q (m + 1), lucasU_add_one p q m m]
      _ = (p * lucasU p q (m + 1) - 2 * q * lucasU p q m) ^ 2 -
            2 * (q * (lucasU p q (m + 1) ^ 2 -
              (p * lucasU p q (m + 1) - q * lucasU p q m) * lucasU p q m)) := by
          rw [lucasV_succ_eq p q m]
          ring
      _ = lucasV p q (m + 1) ^ 2 - 2 * q ^ (m + 1) := by
          rw [← lucasV_succ_eq p q m, hcass]
          ring

/-- Odd-index duplication formula `V_{2 * n + 1} = V_{n + 1} * V_n - p * q ^ n`. -/
theorem lucasV_two_mul_add_one (p q : R) (n : ℕ) :
    lucasV p q (2 * n + 1) = lucasV p q (n + 1) * lucasV p q n - p * q ^ n := by
  have h := lucasV_add_add_mul_sub p q (n := n + 1) (m := n) (Nat.le_succ n)
  rw [show n + 1 + n = 2 * n + 1 by omega, show n + 1 - n = 1 by omega, lucasV_one,
    mul_comm (lucasV p q n) (lucasV p q (n + 1))] at h
  linear_combination h

/-- **Clebsch--Gordan product expansion for `lucasU`.** Over any commutative ring `R`, for
`r ≤ s`, `U_{r + 1} * U_{s + 1} = ∑ i ∈ Finset.range (r + 1), q ^ i * U_{r + s - 2 * i + 1}`. -/
theorem lucasU_succ_mul_lucasU_succ {p q : R} {r s : ℕ} (hrs : r ≤ s) :
    lucasU p q (r + 1) * lucasU p q (s + 1) =
      ∑ i ∈ Finset.range (r + 1), q ^ i * lucasU p q (r + s - 2 * i + 1) := by
  have hd0 : lucasU p q (0 + 1) = 1 := by simp
  have hd1 : lucasU p q (1 + 1) = p := by simp
  have hd (n : ℕ) : lucasU p q (n + 2 + 1) =
      p * lucasU p q (n + 1 + 1) - q * lucasU p q (n + 1) :=
    lucasU_add_two p q (n + 1)
  exact TauCeti.linearRec₂_mul_eq_sum_pow_mul (d := fun n ↦ lucasU p q (n + 1))
    hd0 hd1 (Commute.all p q) hd hrs

/-- Multiple-index recurrence `U_{d * (r + 2)} = V_d * U_{d * (r + 1)} - q ^ d * U_{d * r}`. -/
theorem lucasU_mul_add_two (p q : R) (d r : ℕ) :
    lucasU p q (d * (r + 2)) =
      lucasV p q d * lucasU p q (d * (r + 1)) - q ^ d * lucasU p q (d * r) := by
  have h := lucasU_add_add_mul_sub p q (m := d) (n := d * (r + 1))
    (Nat.le_mul_of_pos_right d (Nat.succ_pos r))
  rw [show d * (r + 1) + d = d * (r + 2) by ring,
    show d * (r + 1) - d = d * r by rw [mul_add, mul_one, Nat.add_sub_cancel]] at h
  linear_combination h

/-- **Divisibility along multiples for `lucasU`.** Over any commutative ring `R` and all
`m, k : ℕ`, `lucasU p q m` divides `lucasU p q (m * k)`. -/
theorem lucasU_dvd_lucasU_mul (p q : R) (m k : ℕ) :
    lucasU p q m ∣ lucasU p q (m * k) := by
  cases m with
  | zero => simp
  | succ m' =>
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : (m' + 1) * (k + 1) = (m' + 1) * k + m' + 1 := by ring
      rw [hidx, lucasU_add_one p q ((m' + 1) * k) m']
      refine dvd_sub (dvd_mul_left _ _) ?_
      rcases ih with ⟨c, hc⟩
      exact ⟨q * c * lucasU p q m', by rw [hc]; ring⟩

/-- Divisibility along multiples: if `d ∣ k`, then `U_d ∣ U_k` in `R`. -/
theorem lucasU_dvd_of_dvd (p q : R) {d k : ℕ} (hdk : d ∣ k) :
    lucasU p q d ∣ lucasU p q k := by
  obtain ⟨r, rfl⟩ := hdk
  exact lucasU_dvd_lucasU_mul p q d r

/-- Homogeneous scaling identity `V_n(s * p, s ^ 2 * q) = s ^ n * V_n(p, q)`. -/
theorem lucasV_sq_mul (s p q : R) (n : ℕ) :
    lucasV (s * p) (s ^ 2 * q) n = s ^ n * lucasV p q n := by
  rw [lucasV_eq_dickson, lucasV_eq_dickson, Polynomial.dickson_sq_mul_eval_mul]

/-- Dickson composition law: `D_1(m * n, a) = D_1(m, a ^ n) ∘ D_1(n, a)` in `R[X]`. -/
theorem dickson_one_mul (a : R) (m n : ℕ) :
    Polynomial.dickson 1 a (m * n) =
      (Polynomial.dickson 1 (a ^ n) m).comp (Polynomial.dickson 1 a n) := by
  have hX : ∀ k : ℕ, lucasV (Polynomial.X : Polynomial R) (Polynomial.C a) k =
      Polynomial.dickson 1 a k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
      rw [lucasV_zero, Polynomial.dickson_zero, Nat.cast_one]
      norm_num
    | one => simp
    | more k ih0 ih1 =>
      rw [lucasV_add_two, Polynomial.dickson_add_two, ih0, ih1]
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [zero_mul, Polynomial.dickson_zero, Polynomial.dickson_zero, Nat.cast_one]
    have h31 : (3 - 1 : Polynomial R) = Polynomial.C 2 := by
      rw [show (3 - 1 : Polynomial R) = 2 by norm_num, Polynomial.C_ofNat]
    rw [h31, Polynomial.C_comp]
  | one => simp
  | more m ih0 ih1 =>
    have hadd := lucasV_add_add_mul_sub (Polynomial.X : Polynomial R) (Polynomial.C a)
      (m := n) (n := (m + 1) * n) (Nat.le_mul_of_pos_left n (Nat.succ_pos m))
    rw [show (m + 1) * n + n = (m + 2) * n by ring,
      show (m + 1) * n - n = m * n by rw [add_mul, one_mul, Nat.add_sub_cancel],
      hX, hX, hX, hX, ← Polynomial.C_pow] at hadd
    rw [Polynomial.dickson_add_two, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.C_comp, ← ih1, ← ih0]
    linear_combination hadd

/-- Multiplicative composition identity `V_{m * n}(p, q) = V_m(V_n(p, q), q ^ n)`. -/
theorem lucasV_mul (p q : R) (m n : ℕ) :
    lucasV p q (m * n) = lucasV (lucasV p q n) (q ^ n) m := by
  rw [lucasV_eq_dickson, lucasV_eq_dickson, lucasV_eq_dickson, dickson_one_mul,
    Polynomial.eval_comp]

/-- Ring-level quadratic parameter-shift identity `V_{2 * r}(y, y) = y ^ r * V_r(y - 2, 1)`. -/
theorem lucasV_two_mul_self_eq (y : R) (r : ℕ) :
    lucasV y y (2 * r) = y ^ r * lucasV (y - 2) 1 r := by
  rw [mul_comm 2 r, lucasV_mul, lucasV_two, show y ^ 2 - 2 * y = y * (y - 2) by ring,
    show y ^ 2 = y ^ 2 * 1 by ring, lucasV_sq_mul]

/-- At `(p, q) = (1, -1)`, the Lucas sequence `lucasU 1 (-1)` coincides with the Fibonacci
sequence `Nat.fib` cast into `R`. -/
@[simp]
theorem lucasU_one_neg_one_eq_fib (n : ℕ) :
    lucasU (1 : R) (-1) n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasU_add_two, Nat.fib_add_two, ih0, ih1]
    push_cast
    ring

end Lucas

section LucasField

variable {K : Type*} [Field K]

/-- Field-division quadratic parameter-shift identity: for `y ≠ 0`,
`V_{2 * r}(y, y) / y ^ r = V_r(y - 2, 1)`. -/
theorem lucasV_two_mul_self_div_eq {y : K} (hy : y ≠ 0) (r : ℕ) :
    lucasV y y (2 * r) / y ^ r = lucasV (y - 2) 1 r := by
  rw [div_eq_iff (pow_ne_zero r hy), lucasV_two_mul_self_eq, mul_comm]

end LucasField

/-! ### Non-vacuity and non-tautology witnesses on `ℤ` and `ℚ` -/

/-- Non-vacuous positive witness: `lucasU (3 : ℤ) 2` (`U_n = 2 ^ n - 1`) is a nonzero solution
of `orderTwo (3 : ℤ) 2` on the nontrivial carrier `ℤ`. -/
example : ∃ u : ℕ → ℤ, u ≠ 0 ∧ (orderTwo 3 2).IsSolution u :=
  ⟨lucasU 3 2, fun h ↦ by simpa using congrFun h 1, isSolution_orderTwo_lucasU 3 2⟩

/-- Non-tautology negative witness: the identity sequence `n ↦ (n : ℤ)` does not solve
`orderTwo (3 : ℤ) 2`. -/
example : ∃ u : ℕ → ℤ, ¬(orderTwo 3 2).IsSolution u := by
  refine ⟨fun n ↦ (n : ℤ), fun h ↦ ?_⟩
  have h0 := (isSolution_orderTwo_iff (3 : ℤ) 2).mp h 0
  norm_num at h0

/-- Active distinct-root witness on `ℚ` exercising `eq_div_of_isSolution_orderTwo`. -/
example (n : ℕ) : lucasU (3 : ℚ) 2 n = ((2 : ℚ) ^ n - 1) / (2 - 1) := by
  have hsol : (orderTwo ((2 : ℚ) + 1) (2 * 1)).IsSolution (lucasU 3 2) := by
    convert isSolution_orderTwo_lucasU (3 : ℚ) 2 using 2 <;> norm_num
  simpa using eq_div_of_isSolution_orderTwo (by norm_num : (2 : ℚ) ≠ 1) hsol n

/-- Non-tautology witness for `lucasU_dvd_lucasU_mul`: `U_4(1, -1) = 3` does not divide
`U_5(1, -1) = 5` in `ℤ`. -/
example : ¬(lucasU (1 : ℤ) (-1) 4 ∣ lucasU (1 : ℤ) (-1) 5) := by
  simp only [lucasU_one_neg_one_eq_fib]
  decide

end LinearRecurrence
