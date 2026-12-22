module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour

/-!
# Formal Square Roots of Power Series with Unit Constant Term

Over a commutative ring `R` in which `2` is invertible, every formal power series `f : R⟦X⟧`
with `constantCoeff f = 1` has a unique formal square root `PowerSeries.posSqrt f : R⟦X⟧` with
`constantCoeff (posSqrt f) = 1`. Its coefficients are defined by strong recursion on `n : ℕ`:

* `c 0 = 1`,
* `c (n + 1) = ⅟(2 : R) * (coeff (n + 1) f -`
  `∑ i ∈ Finset.Ico 1 (n + 1), c i * c (n + 1 - i))`.

More generally, uniqueness `PowerSeries.eq_of_sq_eq_of_constantCoeff` holds over any commutative
ring `R` whenever `D ^ 2 = f`, `E ^ 2 = f`, `constantCoeff D = constantCoeff E`, and
`IsUnit (2 * constantCoeff D)`, because `(D + E) * (D - E) = 0` and `D + E` is a unit in `R⟦X⟧`.
Differentiating `posSqrt f ^ 2 = f` gives the logarithmic derivative identity
`2 * f * d⁄dX (posSqrt f) = posSqrt f * d⁄dX f`, which extends to arbitrary square-root factors
`posSqrt f ^ m * H = g` and quadratic algebraic relations `P * H ^ 2 + Q * H + T = 0` or
`(A * H - B) ^ 2 = f`, yielding first-order linear differential equations free of square roots.

## Main declarations

* `PowerSeries.posSqrtCoeff`: recursive coefficient sequence of `PowerSeries.posSqrt`.
* `PowerSeries.posSqrt`: the canonical formal square root with constant coefficient `1`.
* `PowerSeries.posSqrt_sq`, `PowerSeries.posSqrt_mul_self`: `(posSqrt f) ^ 2 = f` whenever
  `constantCoeff f = 1`.
* `PowerSeries.isUnit_posSqrt`: `posSqrt f` is unconditionally a unit in `R⟦X⟧`.
* `PowerSeries.eq_of_sq_eq_of_constantCoeff`, `PowerSeries.eq_posSqrt_of_sq_eq`,
  `PowerSeries.eq_neg_posSqrt_of_sq_eq`, `PowerSeries.existsUnique_sq_eq`: uniqueness of square
  roots over arbitrary commutative rings (including rings with zero divisors).
* `PowerSeries.posSqrt_one`, `PowerSeries.posSqrt_C`, `PowerSeries.posSqrt_mul`,
  `PowerSeries.posSqrt_pow`, `PowerSeries.posSqrt_invOfUnit`, `PowerSeries.map_posSqrt`,
  `PowerSeries.rescale_posSqrt`: algebraic and functorial properties.
* `PowerSeries.derivative_posSqrt`, `PowerSeries.two_mul_self_mul_derivative_posSqrt`,
  `PowerSeries.two_mul_mul_derivative_of_posSqrt_pow_mul`,
  `PowerSeries.two_mul_mul_derivative_eq_mul_of_posSqrt_pow_mul`,
  `PowerSeries.two_mul_mul_derivative_of_posSqrt_mul`,
  `PowerSeries.two_mul_mul_derivative_eq_mul_of_posSqrt_mul`,
  `PowerSeries.two_mul_mul_derivative_of_sq_eq`,
  `PowerSeries.two_mul_mul_derivative_eq_mul_of_sq_eq`,
  `PowerSeries.two_mul_sub_mul_derivative_of_sq_eq`,
  `PowerSeries.linearODE_of_sub_sq_eq`, `PowerSeries.linearODE_of_add_sq_eq`,
  `PowerSeries.linearODE_of_sub_eq_posSqrt`, `PowerSeries.linearODE_of_add_eq_posSqrt`,
  `PowerSeries.linearODE_of_quadratic_eq`, `PowerSeries.linearODE_of_posSqrt_mul_add`:
  algebraic-to-holonomic ODE extraction.
* `PowerSeries.posSqrt_one_add_four_mul_X`, `PowerSeries.coeff_succ_posSqrt_one_add_four_mul_X`,
  `PowerSeries.posSqrt_one_sub_four_mul_X`, `PowerSeries.coeff_succ_posSqrt_one_sub_four_mul_X`:
  bridge to `TauCeti.sqrtOneAddFour` and `PowerSeries.catalanSeries`.
-/

@[expose] public section

namespace PowerSeries

section PosSqrtDef

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Recursive coefficient sequence of `PowerSeries.posSqrt f`, defined by strong recursion on `n`
via `c 0 = 1` and
`c (n + 1) = ⅟2 * (coeff (n + 1) f - ∑ i ∈ Finset.Ico 1 (n + 1), c i * c (n + 1 - i))`. -/
noncomputable def posSqrtCoeff (f : R⟦X⟧) : ℕ → R
  | 0 => 1
  | n + 1 =>
    ⅟(2 : R) * (coeff (n + 1) f -
      ∑ i ∈ (Finset.Ico 1 (n + 1)).attach,
        posSqrtCoeff f i.val * posSqrtCoeff f (n + 1 - i.val))
termination_by n => n
decreasing_by
  · exact (Finset.mem_Ico.mp i.property).2
  · have hi := Finset.mem_Ico.mp i.property
    omega

/-- The degree-`0` coefficient of `PowerSeries.posSqrtCoeff f` is `1`. -/
@[simp, grind =]
theorem posSqrtCoeff_zero (f : R⟦X⟧) : posSqrtCoeff f 0 = 1 := by
  rw [posSqrtCoeff]

/-- Strong recursion formula for the degree-`(n + 1)` coefficient of `PowerSeries.posSqrtCoeff`. -/
theorem posSqrtCoeff_succ (f : R⟦X⟧) (n : ℕ) :
    posSqrtCoeff f (n + 1) = ⅟(2 : R) * (coeff (n + 1) f -
      ∑ i ∈ Finset.Ico 1 (n + 1), posSqrtCoeff f i * posSqrtCoeff f (n + 1 - i)) := by
  rw [posSqrtCoeff]
  congr 2
  exact Finset.sum_attach (Finset.Ico 1 (n + 1))
    fun i ↦ posSqrtCoeff f i * posSqrtCoeff f (n + 1 - i)

/-- The canonical formal square root of `f : R⟦X⟧` with constant coefficient `1`, constructed by
coefficientwise strong recursion whenever `2` is invertible in `R`. When `constantCoeff f = 1`,
`posSqrt f ^ 2 = f`. -/
noncomputable def posSqrt (f : R⟦X⟧) : R⟦X⟧ :=
  mk (posSqrtCoeff f)

/-- Definitional expansion of `PowerSeries.posSqrt`. -/
theorem posSqrt_def (f : R⟦X⟧) : posSqrt f = mk (posSqrtCoeff f) := rfl

/-- Coefficient extraction for `PowerSeries.posSqrt`. -/
theorem coeff_posSqrt (f : R⟦X⟧) (n : ℕ) : coeff n (posSqrt f) = posSqrtCoeff f n :=
  coeff_mk n _

/-- The constant coefficient of `PowerSeries.posSqrt f` is `1`. -/
@[simp, grind =]
theorem constantCoeff_posSqrt (f : R⟦X⟧) : constantCoeff (posSqrt f) = 1 := by
  rw [posSqrt_def, constantCoeff_mk, posSqrtCoeff_zero]

/-- The degree-`0` coefficient of `PowerSeries.posSqrt f` is `1`. -/
@[simp]
theorem coeff_zero_posSqrt (f : R⟦X⟧) : coeff 0 (posSqrt f) = 1 := by
  rw [coeff_posSqrt, posSqrtCoeff_zero]

/-- Strong recursion formula for `coeff (n + 1) (PowerSeries.posSqrt f)`. -/
theorem coeff_succ_posSqrt (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (posSqrt f) = ⅟(2 : R) * (coeff (n + 1) f -
      ∑ i ∈ Finset.Ico 1 (n + 1), coeff i (posSqrt f) * coeff (n + 1 - i) (posSqrt f)) := by
  simp only [coeff_posSqrt, posSqrtCoeff_succ]

/-- Degree-`1` coefficient of `PowerSeries.posSqrt f`. -/
theorem coeff_one_posSqrt (f : R⟦X⟧) : coeff 1 (posSqrt f) = ⅟(2 : R) * coeff 1 f := by
  simp [coeff_succ_posSqrt]

/-- `PowerSeries.posSqrt f` is unconditionally a unit in `R⟦X⟧`. -/
theorem isUnit_posSqrt (f : R⟦X⟧) : IsUnit (posSqrt f) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_posSqrt]; exact isUnit_one)

end PosSqrtDef

section SquaringAndUniqueness

/-- Over any commutative ring `R`, two formal square roots `D, E : R⟦X⟧` of `f` with the same
constant coefficient satisfying `IsUnit (2 * constantCoeff D)` must be equal. -/
theorem eq_of_sq_eq_of_constantCoeff {R : Type*} [CommRing R] {D E f : R⟦X⟧}
    (hDE : constantCoeff D = constantCoeff E) (hu : IsUnit (2 * constantCoeff D))
    (hD : D ^ 2 = f) (hE : E ^ 2 = f) : D = E := by
  have hmul : (D + E) * (D - E) = 0 := by
    linear_combination hD - hE
  have hunit : IsUnit (D + E) := isUnit_iff_constantCoeff.mpr <| by
    rw [map_add, ← hDE, ← two_mul]
    exact hu
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hmul)

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Whenever `constantCoeff f = 1`, `PowerSeries.posSqrt f` squares to `f`. -/
theorem posSqrt_sq {f : R⟦X⟧} (hf : constantCoeff f = 1) : posSqrt f ^ 2 = f := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, hf]
  | succ n =>
    have hsplit : ∑ i ∈ Finset.range (n + 2),
          coeff i (posSqrt f) * coeff (n + 1 - i) (posSqrt f) =
        2 * coeff (n + 1) (posSqrt f) +
          ∑ i ∈ Finset.Ico 1 (n + 1),
            coeff i (posSqrt f) * coeff (n + 1 - i) (posSqrt f) := by
      rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_posSqrt, mul_one,
        ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), Nat.sub_zero,
        coeff_zero_posSqrt, one_mul]
      ring
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hsplit,
      coeff_succ_posSqrt, ← mul_assoc, mul_invOf_self, one_mul, sub_add_cancel]

/-- Whenever `constantCoeff f = 1`, `posSqrt f * posSqrt f = f`. -/
theorem posSqrt_mul_self {f : R⟦X⟧} (hf : constantCoeff f = 1) : posSqrt f * posSqrt f = f := by
  rw [← sq, posSqrt_sq hf]

/-- Any `S : R⟦X⟧` with `constantCoeff S = 1` and `S ^ 2 = f` equals `PowerSeries.posSqrt f`. -/
theorem eq_posSqrt_of_sq_eq {f S : R⟦X⟧} (hS0 : constantCoeff S = 1) (hS2 : S ^ 2 = f) :
    S = posSqrt f := by
  have hf : constantCoeff f = 1 := by
    rw [← hS2, map_pow, hS0, one_pow]
  exact eq_of_sq_eq_of_constantCoeff (by rw [hS0, constantCoeff_posSqrt])
    (by rw [hS0, mul_one]; exact isUnit_of_invertible (2 : R)) hS2 (posSqrt_sq hf)

/-- Any `S : R⟦X⟧` with `constantCoeff S = -1` and `S ^ 2 = f` equals
`-PowerSeries.posSqrt f`. -/
theorem eq_neg_posSqrt_of_sq_eq {f S : R⟦X⟧} (hS0 : constantCoeff S = -1) (hS2 : S ^ 2 = f) :
    S = -posSqrt f := by
  have hneg : -S = posSqrt f := eq_posSqrt_of_sq_eq (by simp [hS0]) (by simpa using hS2)
  linear_combination -hneg

/-- Characterization of `PowerSeries.posSqrt f` as the unique square root of `f` with constant
coefficient `1`. -/
theorem posSqrt_eq_iff {f S : R⟦X⟧} (hf : constantCoeff f = 1) :
    posSqrt f = S ↔ constantCoeff S = 1 ∧ S ^ 2 = f :=
  ⟨fun h ↦ h ▸ ⟨constantCoeff_posSqrt f, posSqrt_sq hf⟩,
    fun ⟨hS0, hS2⟩ ↦ (eq_posSqrt_of_sq_eq hS0 hS2).symm⟩

/-- Over any commutative ring in which `2` is invertible, every series `f` with
`constantCoeff f = 1` has a unique square root with constant coefficient `1`. -/
theorem existsUnique_sq_eq {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    ∃! S : R⟦X⟧, constantCoeff S = 1 ∧ S ^ 2 = f :=
  ⟨posSqrt f, ⟨constantCoeff_posSqrt f, posSqrt_sq hf⟩,
    fun _ ⟨h0, h2⟩ ↦ eq_posSqrt_of_sq_eq h0 h2⟩

/-- Over an integral domain in which `2` is invertible, any square root of `f` (with
`constantCoeff f = 1`) is either `posSqrt f` or `-posSqrt f`. -/
theorem eq_posSqrt_or_eq_neg_posSqrt_of_sq_eq [IsDomain R] {f S : R⟦X⟧}
    (hf : constantCoeff f = 1) (hS2 : S ^ 2 = f) :
    S = posSqrt f ∨ S = -posSqrt f :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hS2.trans (posSqrt_sq hf).symm)

/-- `PowerSeries.posSqrt (S ^ 2) = S` whenever `constantCoeff S = 1`. -/
theorem posSqrt_sq_self {S : R⟦X⟧} (hS : constantCoeff S = 1) : posSqrt (S ^ 2) = S :=
  (eq_posSqrt_of_sq_eq hS rfl).symm

/-- `PowerSeries.posSqrt (S ^ 2) = -S` whenever `constantCoeff S = -1`. -/
theorem posSqrt_neg_sq_self {S : R⟦X⟧} (hS : constantCoeff S = -1) : posSqrt (S ^ 2) = -S :=
  (eq_posSqrt_of_sq_eq (by simp [hS]) (neg_sq S)).symm

end SquaringAndUniqueness

section AlgebraicProperties

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- `PowerSeries.posSqrt` of the constant series `C r` is `1`. -/
@[simp]
theorem posSqrt_C (r : R) : posSqrt (C r) = 1 := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_posSqrt, coeff_C_of_ne_zero (Nat.succ_ne_zero n), coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    have hsum : ∑ i ∈ Finset.Ico 1 (n + 1),
        coeff i (posSqrt (C r)) * coeff (n + 1 - i) (posSqrt (C r)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_mem := Finset.mem_Ico.mp hi
      have hi1 : coeff i (posSqrt (C r)) = coeff i (1 : R⟦X⟧) := ih i hi_mem.2
      rw [hi1, coeff_one, ite_eq_right (by omega), zero_mul]
    rw [hsum, sub_zero, mul_zero]

/-- The formal square root of `1` is `1`. -/
@[simp]
theorem posSqrt_one : posSqrt (1 : R⟦X⟧) = 1 :=
  (eq_posSqrt_of_sq_eq constantCoeff_one (one_pow 2)).symm

/-- Multiplicativity of `PowerSeries.posSqrt` on series with constant coefficient `1`. -/
theorem posSqrt_mul {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    posSqrt (f * g) = posSqrt f * posSqrt g := by
  refine (eq_posSqrt_of_sq_eq ?_ ?_).symm
  · simp
  · rw [mul_pow, posSqrt_sq hf, posSqrt_sq hg]

/-- Compatibility of `PowerSeries.posSqrt` with natural-number powers. -/
theorem posSqrt_pow {f : R⟦X⟧} (hf : constantCoeff f = 1) (k : ℕ) :
    posSqrt (f ^ k) = posSqrt f ^ k := by
  refine (eq_posSqrt_of_sq_eq ?_ ?_).symm
  · simp
  · rw [← pow_mul, mul_comm k 2, pow_mul, posSqrt_sq hf]

/-- Compatibility of `PowerSeries.posSqrt` with `PowerSeries.invOfUnit`. -/
theorem posSqrt_invOfUnit {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    posSqrt (invOfUnit f 1) = invOfUnit (posSqrt f) 1 := by
  refine (eq_posSqrt_of_sq_eq (constantCoeff_invOfUnit _ 1) ?_).symm
  have hmul : f * (invOfUnit (posSqrt f) 1) ^ 2 = 1 := by
    calc
      f * (invOfUnit (posSqrt f) 1) ^ 2
          = (posSqrt f * invOfUnit (posSqrt f) 1) ^ 2 := by
            rw [mul_pow, posSqrt_sq hf]
      _ = 1 := by rw [mul_invOfUnit _ 1 (constantCoeff_posSqrt f), one_pow]
  calc
    (invOfUnit (posSqrt f) 1) ^ 2
        = invOfUnit f 1 * (f * (invOfUnit (posSqrt f) 1) ^ 2) := by
          rw [← mul_assoc, invOfUnit_mul f 1 (by simpa using hf), one_mul]
    _ = invOfUnit f 1 := by rw [hmul, mul_one]

/-- Naturality of `PowerSeries.posSqrt` under coefficient ring homomorphisms preserving
invertibility of `2`. -/
theorem map_posSqrt {S : Type*} [CommRing S] [Invertible (2 : S)] (φ : R →+* S) (f : R⟦X⟧) :
    map φ (posSqrt f) = posSqrt (map φ f) := by
  have hinv2 : φ (⅟(2 : R)) = ⅟(2 : S) := by
    have h2 : (2 : S) * φ (⅟(2 : R)) = 1 := by
      calc
        (2 : S) * φ (⅟(2 : R)) = φ 2 * φ (⅟(2 : R)) := by rw [map_ofNat]
        _ = φ (2 * ⅟(2 : R)) := (map_mul φ _ _).symm
        _ = 1 := by rw [mul_invOf_self, map_one]
    exact (invOf_eq_right_inv h2).symm
  ext n
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_map, coeff_succ_posSqrt, coeff_succ_posSqrt, map_mul, hinv2, map_sub, map_sum,
      ← coeff_map]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_mem := Finset.mem_Ico.mp hi
    rw [map_mul, ← coeff_map, ih i hi_mem.2, ← coeff_map, ih (n + 1 - i) (by omega)]

/-- Rescaling the indeterminate `X ↦ a * X` commutes with `PowerSeries.posSqrt`. -/
theorem rescale_posSqrt (a : R) (f : R⟦X⟧) : rescale a (posSqrt f) = posSqrt (rescale a f) := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero => simp [coeff_rescale]
  | succ n =>
    rw [coeff_rescale, coeff_succ_posSqrt, coeff_succ_posSqrt, coeff_rescale, mul_left_comm]
    congr 1
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_mem := Finset.mem_Ico.mp hi
    have hpow : a ^ (n + 1) = a ^ i * a ^ (n + 1 - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi_mem.2.le]
    rw [← ih i hi_mem.2, ← ih (n + 1 - i) (by omega), coeff_rescale, coeff_rescale, hpow]
    ring

end AlgebraicProperties

section CatalanBridge

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Over any commutative ring in which `2` is invertible, `posSqrt (1 + 4 * X)` equals the
canonical integer series `TauCeti.sqrtOneAddFour` mapped to `R⟦X⟧`. -/
theorem posSqrt_one_add_four_mul_X :
    posSqrt (1 + 4 * X : R⟦X⟧) = map (Int.castRingHom R) TauCeti.sqrtOneAddFour := by
  refine (eq_posSqrt_of_sq_eq ?_ ?_).symm
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      TauCeti.constantCoeff_sqrtOneAddFour, map_one]
  · rw [← map_pow, TauCeti.sqrtOneAddFour_sq, map_add, map_one, map_mul, map_ofNat, map_X]

/-- For every `n : ℕ`, the degree-`(n + 1)` coefficient of `posSqrt (1 + 4 * X)` equals
`2 * (-1) ^ n * catalan n`. -/
theorem coeff_succ_posSqrt_one_add_four_mul_X (n : ℕ) :
    coeff (n + 1) (posSqrt (1 + 4 * X : R⟦X⟧)) = 2 * (-1 : R) ^ n * (catalan n : R) := by
  rw [posSqrt_one_add_four_mul_X, coeff_map, TauCeti.coeff_succ_sqrtOneAddFour]
  simp

/-- Over any commutative ring in which `2` is invertible, `posSqrt (1 - 4 * X)` equals
`1 - 2 * X * catalanSeries.map (Nat.castRingHom R)`. -/
theorem posSqrt_one_sub_four_mul_X :
    posSqrt (1 - 4 * X : R⟦X⟧) = 1 - 2 * X * catalanSeries.map (Nat.castRingHom R) := by
  have hcat := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at hcat
  refine (eq_posSqrt_of_sq_eq (by simp) ?_).symm
  linear_combination 4 * X * hcat

/-- For every `n : ℕ`, the degree-`(n + 1)` coefficient of `posSqrt (1 - 4 * X)` equals
`-2 * catalan n`. -/
theorem coeff_succ_posSqrt_one_sub_four_mul_X (n : ℕ) :
    coeff (n + 1) (posSqrt (1 - 4 * X : R⟦X⟧)) = -(2 : R) * (catalan n : R) := by
  rw [posSqrt_one_sub_four_mul_X]
  simp [mul_assoc]

end CatalanBridge

section AlgebraicODE

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Differentiating `D ^ 2 = f` gives `2 * D * d⁄dX D = d⁄dX f`. -/
theorem two_mul_mul_derivative_of_sq_eq {D f : R⟦X⟧} (h : D ^ 2 = f) :
    2 * D * d⁄dX D = d⁄dX f := by
  have h' := congrArg d⁄dX h
  simpa [derivative_pow, Nat.cast_ofNat, mul_assoc] using h'

/-- Multiplying `2 * D * d⁄dX D = d⁄dX f` by `D` eliminates `D ^ 2` to give
`2 * f * d⁄dX D = D * d⁄dX f`. -/
theorem two_mul_mul_derivative_eq_mul_of_sq_eq {D f : R⟦X⟧} (h : D ^ 2 = f) :
    2 * f * d⁄dX D = D * d⁄dX f := by
  calc
    2 * f * d⁄dX D = D * (2 * D * d⁄dX D) := by rw [← h]; ring
    _ = D * d⁄dX f := by rw [two_mul_mul_derivative_of_sq_eq h]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Differentiating `(A * H - B) ^ 2 = f` gives
`2 * (A * H - B) * d⁄dX (A * H - B) = d⁄dX f`. -/
theorem two_mul_sub_mul_derivative_of_sq_eq {A B H f : R⟦X⟧} (h : (A * H - B) ^ 2 = f) :
    2 * (A * H - B) * d⁄dX (A * H - B) = d⁄dX f :=
  two_mul_mul_derivative_of_sq_eq h

/-- **Algebraic-to-holonomic linear ODE for `(A * H - B) ^ 2 = f`**: over any commutative ring `R`,
a solution `H` to `(A * H - B) ^ 2 = f` satisfies the first-order inhomogeneous linear differential
equation
`2 * f * A * d⁄dX H + (2 * f * d⁄dX A - A * d⁄dX f) * H = 2 * f * d⁄dX B - B * d⁄dX f`. -/
theorem linearODE_of_sub_sq_eq {A B H f : R⟦X⟧} (h : (A * H - B) ^ 2 = f) :
    2 * f * A * d⁄dX H + (2 * f * d⁄dX A - A * d⁄dX f) * H =
      2 * f * d⁄dX B - B * d⁄dX f := by
  have hd : 2 * f * d⁄dX (A * H - B) = (A * H - B) * d⁄dX f :=
    two_mul_mul_derivative_eq_mul_of_sq_eq h
  rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  linear_combination hd

/-- **Algebraic-to-holonomic linear ODE for `(A * H + B) ^ 2 = f`**: over any commutative ring `R`,
a solution `H` to `(A * H + B) ^ 2 = f` satisfies
`2 * f * A * d⁄dX H + (2 * f * d⁄dX A - A * d⁄dX f) * H = B * d⁄dX f - 2 * f * d⁄dX B`. -/
theorem linearODE_of_add_sq_eq {A B H f : R⟦X⟧} (h : (A * H + B) ^ 2 = f) :
    2 * f * A * d⁄dX H + (2 * f * d⁄dX A - A * d⁄dX f) * H =
      B * d⁄dX f - 2 * f * d⁄dX B := by
  have hsub := linearODE_of_sub_sq_eq (A := A) (B := -B) (H := H) (f := f) (by simpa using h)
  rw [map_neg] at hsub
  linear_combination hsub

/-- **Algebraic-to-holonomic linear ODE for `P * H ^ 2 + Q * H + T = 0`** over any commutative
ring `R` (without requiring `2` to be invertible):
`P * (Q ^ 2 - 4 * P * T) * d⁄dX H + ((Q ^ 2 - 2 * P * T) * d⁄dX P - P * Q * d⁄dX Q +`
`2 * P ^ 2 * d⁄dX T) * H = 2 * P * T * d⁄dX Q - Q * d⁄dX (P * T)`. -/
theorem linearODE_of_quadratic_eq {P Q T H : R⟦X⟧} (h : P * H ^ 2 + Q * H + T = 0) :
    P * (Q ^ 2 - 4 * P * T) * d⁄dX H +
        ((Q ^ 2 - 2 * P * T) * d⁄dX P - P * Q * d⁄dX Q + 2 * P ^ 2 * d⁄dX T) * H =
      2 * P * T * d⁄dX Q - Q * d⁄dX (P * T) := by
  have hd : d⁄dX (P * H ^ 2 + Q * H + T) = 0 := by rw [h, map_zero]
  simp only [map_add, Derivation.leibniz, derivative_pow, smul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one] at hd
  have hpt : d⁄dX (P * T) = P * d⁄dX T + T * d⁄dX P := by
    simp only [Derivation.leibniz, smul_eq_mul]
  rw [hpt]
  linear_combination P * (2 * P * H + Q) * hd -
    (4 * P ^ 2 * d⁄dX H + (2 * P * H - Q) * d⁄dX P + 2 * P * d⁄dX Q) * h

end CommRing

section PosSqrtODE

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Differential equation `2 * posSqrt f * d⁄dX (posSqrt f) = d⁄dX f` when
`constantCoeff f = 1`. -/
theorem derivative_posSqrt {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    2 * posSqrt f * d⁄dX (posSqrt f) = d⁄dX f :=
  two_mul_mul_derivative_of_sq_eq (posSqrt_sq hf)

/-- Linear differential equation `2 * f * d⁄dX (posSqrt f) = posSqrt f * d⁄dX f` when
`constantCoeff f = 1`. -/
theorem two_mul_self_mul_derivative_posSqrt {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    2 * f * d⁄dX (posSqrt f) = posSqrt f * d⁄dX f :=
  two_mul_mul_derivative_eq_mul_of_sq_eq (posSqrt_sq hf)

/-- Differentiating a power-square-root factor `g = posSqrt f ^ m * H`:
`2 * f * d⁄dX g = posSqrt f ^ m * (m • (d⁄dX f * H) + 2 * f * d⁄dX H)`. -/
theorem two_mul_mul_derivative_of_posSqrt_pow_mul {f H g : R⟦X⟧} {m : ℕ}
    (hf : constantCoeff f = 1) (h : posSqrt f ^ m * H = g) :
    2 * f * d⁄dX g = posSqrt f ^ m * (m • (d⁄dX f * H) + 2 * f * d⁄dX H) := by
  subst h
  cases m with
  | zero => simp
  | succ k =>
    have hpow : d⁄dX (posSqrt f ^ (k + 1) * H) =
        ((k + 1 : ℕ) : R⟦X⟧) * posSqrt f ^ k * d⁄dX (posSqrt f) * H +
          posSqrt f ^ (k + 1) * d⁄dX H := by
      rw [Derivation.leibniz, derivative_pow, smul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
      ring
    have hder := two_mul_self_mul_derivative_posSqrt hf
    rw [hpow, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc
      2 * f * (((k : R⟦X⟧) + 1) * posSqrt f ^ k * d⁄dX (posSqrt f) * H +
            posSqrt f ^ (k + 1) * d⁄dX H)
          = ((k : R⟦X⟧) + 1) * posSqrt f ^ k * (2 * f * d⁄dX (posSqrt f)) * H +
              posSqrt f ^ (k + 1) * (2 * f * d⁄dX H) := by ring
      _ = ((k : R⟦X⟧) + 1) * posSqrt f ^ k * (posSqrt f * d⁄dX f) * H +
              posSqrt f ^ (k + 1) * (2 * f * d⁄dX H) := by rw [hder]
      _ = posSqrt f ^ (k + 1) * (((k : R⟦X⟧) + 1) * (d⁄dX f * H) + 2 * f * d⁄dX H) := by
          rw [pow_succ]; ring

/-- Eliminating `posSqrt f ^ m` from `posSqrt f ^ m * H = g` yields the square-root-free linear
differential relation `2 * f * H * d⁄dX g = g * (m • (d⁄dX f * H) + 2 * f * d⁄dX H)`. -/
theorem two_mul_mul_derivative_eq_mul_of_posSqrt_pow_mul {f H g : R⟦X⟧} {m : ℕ}
    (hf : constantCoeff f = 1) (h : posSqrt f ^ m * H = g) :
    2 * f * H * d⁄dX g = g * (m • (d⁄dX f * H) + 2 * f * d⁄dX H) := by
  calc
    2 * f * H * d⁄dX g = H * (2 * f * d⁄dX g) := by ring
    _ = H * (posSqrt f ^ m * (m • (d⁄dX f * H) + 2 * f * d⁄dX H)) := by
        rw [two_mul_mul_derivative_of_posSqrt_pow_mul hf h]
    _ = (posSqrt f ^ m * H) * (m • (d⁄dX f * H) + 2 * f * d⁄dX H) := by ring
    _ = g * (m • (d⁄dX f * H) + 2 * f * d⁄dX H) := by rw [h]

/-- Specialization of `two_mul_mul_derivative_of_posSqrt_pow_mul` to `m = 1`:
for `posSqrt f * K = g`, `2 * f * d⁄dX g = posSqrt f * (d⁄dX f * K + 2 * f * d⁄dX K)`. -/
theorem two_mul_mul_derivative_of_posSqrt_mul {f K g : R⟦X⟧} (hf : constantCoeff f = 1)
    (h : posSqrt f * K = g) :
    2 * f * d⁄dX g = posSqrt f * (d⁄dX f * K + 2 * f * d⁄dX K) := by
  simpa using two_mul_mul_derivative_of_posSqrt_pow_mul (m := 1) hf (by simpa using h)

/-- Square-root-free differential relation for `posSqrt f * K = g`:
`2 * f * K * d⁄dX g = g * (d⁄dX f * K + 2 * f * d⁄dX K)`. -/
theorem two_mul_mul_derivative_eq_mul_of_posSqrt_mul {f K g : R⟦X⟧} (hf : constantCoeff f = 1)
    (h : posSqrt f * K = g) :
    2 * f * K * d⁄dX g = g * (d⁄dX f * K + 2 * f * d⁄dX K) := by
  simpa using two_mul_mul_derivative_eq_mul_of_posSqrt_pow_mul (m := 1) hf (by simpa using h)

/-- Linear ODE specialization when `A * H - B = posSqrt f` and `constantCoeff f = 1`. -/
theorem linearODE_of_sub_eq_posSqrt {A B H f : R⟦X⟧} (hf : constantCoeff f = 1)
    (h : A * H - B = posSqrt f) :
    2 * f * A * d⁄dX H + (2 * f * d⁄dX A - A * d⁄dX f) * H =
      2 * f * d⁄dX B - B * d⁄dX f :=
  linearODE_of_sub_sq_eq (by rw [h, posSqrt_sq hf])

/-- Linear ODE specialization when `A * H + B = posSqrt f` and `constantCoeff f = 1`. -/
theorem linearODE_of_add_eq_posSqrt {A B H f : R⟦X⟧} (hf : constantCoeff f = 1)
    (h : A * H + B = posSqrt f) :
    2 * f * A * d⁄dX H + (2 * f * d⁄dX A - A * d⁄dX f) * H =
      B * d⁄dX f - 2 * f * d⁄dX B :=
  linearODE_of_add_sq_eq (by rw [h, posSqrt_sq hf])

/-- First-order inhomogeneous linear ODE for `g = B + posSqrt f * K` (`constantCoeff f = 1`):
`2 * f * K * d⁄dX g - (d⁄dX f * K + 2 * f * d⁄dX K) * g` equals
`2 * f * K * d⁄dX B - B * (d⁄dX f * K + 2 * f * d⁄dX K)`. -/
theorem linearODE_of_posSqrt_mul_add {f K B g : R⟦X⟧} (hf : constantCoeff f = 1)
    (h : posSqrt f * K + B = g) :
    2 * f * K * d⁄dX g - (d⁄dX f * K + 2 * f * d⁄dX K) * g =
      2 * f * K * d⁄dX B - B * (d⁄dX f * K + 2 * f * d⁄dX K) := by
  have hsub : posSqrt f * K = g - B := eq_sub_of_add_eq h
  have hode := two_mul_mul_derivative_eq_mul_of_posSqrt_mul hf hsub
  rw [map_sub] at hode
  linear_combination hode

/-- Sign selection when `(A * H - B) ^ 2 = f`, `constantCoeff A = 0`, and `constantCoeff B = -1`:
then `A * H - B = posSqrt f`. -/
theorem sub_eq_posSqrt_of_constantCoeff_eq_neg_one {A B H f : R⟦X⟧}
    (hA : constantCoeff A = 0) (hB : constantCoeff B = -1) (h : (A * H - B) ^ 2 = f) :
    A * H - B = posSqrt f :=
  eq_posSqrt_of_sq_eq (by simp [hA, hB]) h

/-- Sign selection when `(A * H - B) ^ 2 = f`, `constantCoeff A = 0`, and `constantCoeff B = 1`:
then `B - A * H = posSqrt f`. -/
theorem sub_eq_posSqrt_of_constantCoeff_eq_one {A B H f : R⟦X⟧}
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 1) (h : (A * H - B) ^ 2 = f) :
    B - A * H = posSqrt f :=
  eq_posSqrt_of_sq_eq (by simp [hA, hB]) (by linear_combination h)

end PosSqrtODE

end AlgebraicODE

section Witnesses

/-- Over `ℚ`, the linear coefficient of `posSqrt (1 + 4 * X)` is `2`. -/
theorem coeff_one_posSqrt_one_add_four_mul_X_rat :
    coeff 1 (posSqrt (1 + 4 * X : ℚ⟦X⟧)) = 2 := by
  simpa using coeff_succ_posSqrt_one_add_four_mul_X (R := ℚ) 0

/-- Over `ℚ`, the quadratic coefficient of `posSqrt (1 + 4 * X)` is `-2`. -/
theorem coeff_two_posSqrt_one_add_four_mul_X_rat :
    coeff 2 (posSqrt (1 + 4 * X : ℚ⟦X⟧)) = -2 := by
  simpa using coeff_succ_posSqrt_one_add_four_mul_X (R := ℚ) 1

/-- Exact polynomial identity `posSqrt (1 - 2 * X + X ^ 2) = 1 - X` over `ℚ`. -/
theorem posSqrt_one_sub_two_mul_X_add_X_sq_rat :
    posSqrt (1 - 2 * X + X ^ 2 : ℚ⟦X⟧) = 1 - X := by
  refine (eq_posSqrt_of_sq_eq (by simp) ?_).symm
  ring

/-- Non-polynomial witness: every positive-degree coefficient of `posSqrt (1 + 4 * X : ℚ⟦X⟧)`
is nonzero. -/
theorem coeff_succ_posSqrt_one_add_four_mul_X_ne_zero_rat (n : ℕ) :
    coeff (n + 1) (posSqrt (1 + 4 * X : ℚ⟦X⟧)) ≠ 0 := by
  rw [coeff_succ_posSqrt_one_add_four_mul_X]
  have hcat_pos : 0 < catalan n := by
    have hmul := succ_mul_catalan_eq_centralBinom n
    have hcb : 0 < Nat.centralBinom n := Nat.choose_pos (by omega)
    rw [← hmul] at hcb
    exact Nat.pos_of_mul_pos_left hcb
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num)))
    (Nat.cast_ne_zero.mpr hcat_pos.ne')

/-- Sharpness witness: dropping `constantCoeff f = 1` falsifies `posSqrt f ^ 2 = f`, as shown by
`f = 2` in `ℚ⟦X⟧`. -/
theorem posSqrt_two_sq_ne_two_rat : posSqrt (2 : ℚ⟦X⟧) ^ 2 ≠ 2 := by
  intro h
  have hc := congrArg constantCoeff h
  simp only [map_pow, constantCoeff_posSqrt, one_pow] at hc
  rw [map_ofNat] at hc
  norm_num at hc

/-- Positive-characteristic witness over `ZMod 3` (where `2` is invertible since `2 * 2 = 1`),
confirming that `posSqrt` does not require characteristic zero. -/
theorem coeff_one_posSqrt_one_add_X_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, rfl, rfl⟩
    coeff 1 (posSqrt (1 + X : (ZMod 3)⟦X⟧)) = 2 := by
  intro _
  rw [coeff_one_posSqrt]
  have h1 : coeff 1 (1 + X : (ZMod 3)⟦X⟧) = 1 := by
    simp [coeff_one]
  rw [h1, mul_one]
  exact (invOf_eq_right_inv (rfl : (2 : ZMod 3) * 2 = 1)).symm

/-- Non-domain witness over `ℚ × ℚ`: uniqueness `eq_posSqrt_of_sq_eq` remains valid in the
presence of zero divisors whenever `2` is invertible. -/
theorem eq_posSqrt_rat_prod_rat :
    let _ : Invertible (2 : ℚ × ℚ) := ⟨((2⁻¹ : ℚ), (2⁻¹ : ℚ)),
      by ext <;> norm_num, by ext <;> norm_num⟩
    posSqrt ((1 + C (2, 0) * X : (ℚ × ℚ)⟦X⟧) ^ 2) = 1 + C (2, 0) * X := by
  intro _
  exact posSqrt_sq_self (by simp)

end Witnesses

end PowerSeries
