module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.RingTheory.PowerSeries.Sqrt

import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Formal $k$-th Roots of Power Series with Unit Constant Term

Over a commutative ring `R` in which a positive integer `k` is invertible, every formal power
series `f : R⟦X⟧` with `constantCoeff f = 1` admits a unique formal `k`-th root
`PowerSeries.posNthRoot k f : R⟦X⟧` with `constantCoeff (posNthRoot k f) = 1`. Its
coefficients are constructed by strong recursion on `n : ℕ`:

* `c 0 = 1`,
* `c (n + 1) = ⅟(k : R) * (coeff (n + 1) f - coeff (n + 1) ((∑ i < n + 1, C (c i) * X ^ i) ^ k))`.

More generally, uniqueness `PowerSeries.eq_of_pow_eq_of_constantCoeff` holds over any commutative
ring `R` whenever `D ^ k = f`, `E ^ k = f`, `constantCoeff D = constantCoeff E`, and
`IsUnit ((k : R) * constantCoeff D ^ (k - 1))`, via the geometric-sum factorization of
`D ^ k - E ^ k`.

## Main declarations

* `PowerSeries.eq_of_pow_eq_of_constantCoeff`: uniqueness of `k`-th roots with matching constant
  term over arbitrary commutative rings.
* `PowerSeries.posNthRootCoeff`, `PowerSeries.posNthRoot`: strong recursive coefficient sequence
  and canonical `k`-th root with constant coefficient `1`.
* `PowerSeries.posNthRoot_pow`, `PowerSeries.eq_posNthRoot_of_pow_eq`,
  `PowerSeries.posNthRoot_eq_iff`, `PowerSeries.existsUnique_pow_eq`,
  `PowerSeries.posNthRoot_pow_self`: power identity and unique characterization.
* `PowerSeries.posNthRoot_one`, `PowerSeries.posNthRoot_C`, `PowerSeries.posNthRoot_mul`,
  `PowerSeries.posNthRoot_pow_nat`, `PowerSeries.posNthRoot_invOfUnit`,
  `PowerSeries.posNthRoot_posNthRoot`, `PowerSeries.map_posNthRoot`,
  `PowerSeries.rescale_posNthRoot`, `PowerSeries.expand_posNthRoot`,
  `PowerSeries.posNthRoot_two_eq_posSqrt`: algebraic, functorial, and square-root compatibility
  identities.

## References

* Shakuan Frankson, *Finding an Isomorphism between the Riordan Group and a Subgroup of the
  Double Riordan Group*, arXiv:2410.10709 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

section Uniqueness

/-- Over any commutative ring `R`, two formal `k`-th roots `D, E : R⟦X⟧` of `f` (`k ≠ 0`) with
the same constant coefficient satisfying `IsUnit ((k : R) * constantCoeff D ^ (k - 1))` must be
equal. -/
theorem eq_of_pow_eq_of_constantCoeff {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0)
    {D E f : R⟦X⟧} (hDE : constantCoeff D = constantCoeff E)
    (hu : IsUnit ((k : R) * constantCoeff D ^ (k - 1))) (hD : D ^ k = f) (hE : E ^ k = f) :
    D = E := by
  rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
  let Q : R⟦X⟧ := ∑ j ∈ Finset.range (m + 1), D ^ j * E ^ (m - j)
  have hmul : Q * (D - E) = 0 := by
    have hgeom := geom_sum₂_mul D E (m + 1)
    simp only [Nat.add_sub_cancel] at hgeom
    rw [hgeom, hD, hE, sub_self]
  have hunit : IsUnit Q := isUnit_iff_constantCoeff.mpr <| by
    have hmap := RingHom.map_geom_sum₂ D E (m + 1) constantCoeff
    have hself := geom_sum₂_self (constantCoeff D) (m + 1)
    simp only [Nat.add_sub_cancel] at hmap hself hu
    dsimp [Q]
    rw [hmap, ← hDE, hself]
    exact hu
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hmul)

end Uniqueness

section PosNthRootDef

variable {R : Type*} [CommRing R]

/-- Recursive coefficient sequence of `PowerSeries.posNthRoot k f`, defined by strong recursion on
`n` via `c 0 = 1` and
`c (n + 1) = ⅟(k : R) * (coeff (n + 1) f - coeff (n + 1) ((∑ i < n + 1, C (c i) * X ^ i) ^ k))`.
-/
@[nolint unusedArguments]
noncomputable def posNthRootCoeff (k : ℕ) [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) : ℕ → R
  | 0 => 1
  | n + 1 =>
    ⅟(k : R) * (coeff (n + 1) f -
      coeff (n + 1)
        ((∑ i ∈ (Finset.range (n + 1)).attach,
          C (posNthRootCoeff k f i.val) * X ^ i.val) ^ k))
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp i.property

/-- The degree-`0` coefficient of `PowerSeries.posNthRootCoeff k f` is `1`. -/
@[simp, grind =]
theorem posNthRootCoeff_zero {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) :
    posNthRootCoeff k f 0 = 1 := by
  rw [posNthRootCoeff]

/-- Strong recursion formula for the degree-`(n + 1)` coefficient of
`PowerSeries.posNthRootCoeff`. -/
theorem posNthRootCoeff_succ {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) (n : ℕ) :
    posNthRootCoeff k f (n + 1) = ⅟(k : R) * (coeff (n + 1) f -
      coeff (n + 1)
        ((∑ i ∈ Finset.range (n + 1), C (posNthRootCoeff k f i) * X ^ i) ^ k)) := by
  rw [posNthRootCoeff,
    Finset.sum_attach (Finset.range (n + 1)) fun i ↦ C (posNthRootCoeff k f i) * X ^ i]

/-- The canonical formal `k`-th root of `f : R⟦X⟧` with constant coefficient `1`, constructed by
coefficientwise strong recursion when `k ≠ 0` is invertible in `R`. When `constantCoeff f = 1`,
`posNthRoot k f ^ k = f`. -/
noncomputable def posNthRoot (k : ℕ) [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) : R⟦X⟧ :=
  mk (posNthRootCoeff k f)

/-- Definitional expansion of `PowerSeries.posNthRoot`. -/
theorem posNthRoot_def {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) :
    posNthRoot k f = mk (posNthRootCoeff k f) := by
  rfl

/-- Coefficient extraction for `PowerSeries.posNthRoot`. -/
theorem coeff_posNthRoot {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) (n : ℕ) :
    coeff n (posNthRoot k f) = posNthRootCoeff k f n := by
  rw [posNthRoot_def, coeff_mk]

/-- The constant coefficient of `PowerSeries.posNthRoot k f` is `1`. -/
@[simp, grind =]
theorem constantCoeff_posNthRoot {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) :
    constantCoeff (posNthRoot k f) = 1 := by
  rw [posNthRoot_def, constantCoeff_mk, posNthRootCoeff_zero]

/-- The degree-`0` coefficient of `PowerSeries.posNthRoot k f` is `1`. -/
@[simp]
theorem coeff_zero_posNthRoot {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) :
    coeff 0 (posNthRoot k f) = 1 := by
  rw [coeff_posNthRoot, posNthRootCoeff_zero]

/-- Strong recursion formula for `coeff (n + 1) (PowerSeries.posNthRoot k f)`. -/
theorem coeff_succ_posNthRoot {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (posNthRoot k f) = ⅟(k : R) * (coeff (n + 1) f -
      coeff (n + 1)
        ((∑ i ∈ Finset.range (n + 1), C (coeff i (posNthRoot k f)) * X ^ i) ^ k)) := by
  simp only [coeff_posNthRoot, posNthRootCoeff_succ]

/-- Degree-`1` coefficient of `PowerSeries.posNthRoot k f`. -/
theorem coeff_one_posNthRoot {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) :
    coeff 1 (posNthRoot k f) = ⅟(k : R) * coeff 1 f := by
  rw [coeff_succ_posNthRoot, Finset.sum_range_one, coeff_zero_posNthRoot, map_one, pow_zero,
    mul_one, one_pow, coeff_one, ite_eq_right Nat.one_ne_zero, sub_zero]

/-- `PowerSeries.posNthRoot k f` is unconditionally a unit in `R⟦X⟧`. -/
theorem isUnit_posNthRoot {k : ℕ} [NeZero k] [Invertible (k : R)] (f : R⟦X⟧) :
    IsUnit (posNthRoot k f) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_posNthRoot]; exact isUnit_one)

end PosNthRootDef

section PowerAndUniqueness

variable {R : Type*} [CommRing R]

private lemma posNthRootCoeff_congr {k : ℕ} [NeZero k] [Invertible (k : R)]
    {f g : R⟦X⟧} (h : ∀ n : ℕ, coeff (n + 1) f = coeff (n + 1) g) :
    ∀ n : ℕ, posNthRootCoeff k f n = posNthRootCoeff k g n := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero => simp
  | succ n =>
    rw [posNthRootCoeff_succ, posNthRootCoeff_succ, h n]
    congr 4
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ih i (Finset.mem_range.mp hi)]

private lemma posNthRoot_congr {k : ℕ} [NeZero k] [Invertible (k : R)]
    {f g : R⟦X⟧} (h : ∀ n : ℕ, coeff (n + 1) f = coeff (n + 1) g) :
    posNthRoot k f = posNthRoot k g := by
  ext n
  rw [coeff_posNthRoot, coeff_posNthRoot]
  exact posNthRootCoeff_congr h n

private lemma posSqrt_congr [Invertible (2 : R)] {f g : R⟦X⟧}
    (h : ∀ n : ℕ, coeff (n + 1) f = coeff (n + 1) g) :
    posSqrt f = posSqrt g := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih =>
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_posSqrt, coeff_succ_posSqrt, h n]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_mem := Finset.mem_Ico.mp hi
    rw [ih i hi_mem.2, ih (n + 1 - i) (by omega)]

private lemma coe_trunc_eq_sum (S : R⟦X⟧) (m : ℕ) :
    (trunc m S : R⟦X⟧) = ∑ i ∈ Finset.range m, C (coeff i S) * X ^ i := by
  rw [trunc_apply, Nat.Ico_zero_eq_range, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial, monomial_eq_C_mul_X_pow]

private lemma coeff_succ_add_C_mul_X_pow_succ_pow {k : ℕ} [NeZero k] (P : R⟦X⟧)
    (hP : constantCoeff P = 1) (c : R) (n : ℕ) :
    coeff (n + 1) ((P + C c * X ^ (n + 1)) ^ k) = coeff (n + 1) (P ^ k) + (k : R) * c := by
  rw [add_comm P (C c * X ^ (n + 1)), add_pow, map_sum, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k),
    Finset.sum_eq_sum_Ico_succ_bot (by have := NeZero.pos k; omega)]
  have htail :
      ∑ j ∈ Finset.Ico 2 (k + 1),
        coeff (n + 1) ((C c * X ^ (n + 1)) ^ j * P ^ (k - j) * (k.choose j : R⟦X⟧)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hlt : n + 1 < (n + 1) * j := by nlinarith
    rw [mul_pow, ← pow_mul]
    have hmul : (C c ^ j * X ^ ((n + 1) * j)) * P ^ (k - j) * (k.choose j : R⟦X⟧) =
        (C c ^ j * P ^ (k - j) * (k.choose j : R⟦X⟧)) * X ^ ((n + 1) * j) := by ring
    rw [hmul, coeff_mul_X_pow', ite_eq_right (not_le_of_gt hlt)]
  have hj0 : coeff (n + 1) ((C c * X ^ (n + 1)) ^ 0 * P ^ (k - 0) * (k.choose 0 : R⟦X⟧)) =
      coeff (n + 1) (P ^ k) := by
    simp
  have hj1 : coeff (n + 1) ((C c * X ^ (n + 1)) ^ 1 * P ^ (k - 1) * (k.choose 1 : R⟦X⟧)) =
      (k : R) * c := by
    have hmul : (C c * X ^ (n + 1)) ^ 1 * P ^ (k - 1) * (k.choose 1 : R⟦X⟧) =
        (C c * P ^ (k - 1) * (k.choose 1 : R⟦X⟧)) * X ^ (n + 1) := by ring
    rw [hmul, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, constantCoeff_C, map_pow, hP,
      one_pow, mul_one, Nat.choose_one_right, map_natCast, mul_comm]
  rw [htail, add_zero, hj0, hj1]

variable {k : ℕ} [NeZero k] [Invertible (k : R)]

/-- Whenever `constantCoeff f = 1`, `PowerSeries.posNthRoot k f ^ k = f`. -/
theorem posNthRoot_pow {f : R⟦X⟧} (hf : constantCoeff f = 1) : posNthRoot k f ^ k = f := by
  ext m
  cases m with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, hf]
  | succ n =>
    let S := posNthRoot k f
    have htrunc : coeff (n + 1) (S ^ k) = coeff (n + 1) ((trunc (n + 2) S : R⟦X⟧) ^ k) := by
      rw [← coeff_coe_trunc_of_lt (Nat.lt_succ_self (n + 1)),
        ← trunc_trunc_pow S (n + 2) k, coeff_coe_trunc_of_lt (Nat.lt_succ_self (n + 1))]
    have hsplit : (trunc (n + 2) S : R⟦X⟧) =
        (trunc (n + 1) S : R⟦X⟧) + C (coeff (n + 1) S) * X ^ (n + 1) := by
      rw [trunc_succ S (n + 1), Polynomial.coe_add, Polynomial.coe_monomial,
        monomial_eq_C_mul_X_pow]
    have hP0 : constantCoeff (trunc (n + 1) S : R⟦X⟧) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_coe_trunc_of_lt (Nat.succ_pos n)]
      exact coeff_zero_posNthRoot f
    rw [htrunc, hsplit, coeff_succ_add_C_mul_X_pow_succ_pow _ hP0, coe_trunc_eq_sum]
    change coeff (n + 1) ((∑ i ∈ Finset.range (n + 1), C (coeff i S) * X ^ i) ^ k) +
        (k : R) * coeff (n + 1) S = coeff (n + 1) f
    rw [coeff_succ_posNthRoot, ← mul_assoc, mul_invOf_self, one_mul, add_sub_cancel]

/-- Any `S : R⟦X⟧` with `constantCoeff S = 1` and `S ^ k = f` equals
`PowerSeries.posNthRoot k f`. -/
theorem eq_posNthRoot_of_pow_eq {f S : R⟦X⟧} (hS0 : constantCoeff S = 1) (hSk : S ^ k = f) :
    S = posNthRoot k f := by
  have hf : constantCoeff f = 1 := by
    rw [← hSk, map_pow, hS0, one_pow]
  exact eq_of_pow_eq_of_constantCoeff (NeZero.ne k)
    (by rw [hS0, constantCoeff_posNthRoot])
    (by rw [hS0, one_pow, mul_one]; exact isUnit_of_invertible (k : R))
    hSk (posNthRoot_pow hf)

/-- Characterization of `PowerSeries.posNthRoot k f` as the unique `k`-th root of `f` with
constant coefficient `1`. -/
theorem posNthRoot_eq_iff {f S : R⟦X⟧} (hf : constantCoeff f = 1) :
    posNthRoot k f = S ↔ constantCoeff S = 1 ∧ S ^ k = f :=
  ⟨fun h ↦ h ▸ ⟨constantCoeff_posNthRoot f, posNthRoot_pow hf⟩,
    fun ⟨hS0, hSk⟩ ↦ (eq_posNthRoot_of_pow_eq hS0 hSk).symm⟩

/-- Over any commutative ring in which `k ≠ 0` is invertible, every series `f` with
`constantCoeff f = 1` has a unique `k`-th root with constant coefficient `1`. -/
theorem existsUnique_pow_eq {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    ∃! S : R⟦X⟧, constantCoeff S = 1 ∧ S ^ k = f :=
  ⟨posNthRoot k f, ⟨constantCoeff_posNthRoot f, posNthRoot_pow hf⟩,
    fun _ ⟨h0, hk⟩ ↦ eq_posNthRoot_of_pow_eq h0 hk⟩

/-- `PowerSeries.posNthRoot k (S ^ k) = S` whenever `constantCoeff S = 1`. -/
theorem posNthRoot_pow_self {S : R⟦X⟧} (hS : constantCoeff S = 1) :
    posNthRoot k (S ^ k) = S :=
  (eq_posNthRoot_of_pow_eq hS rfl).symm

end PowerAndUniqueness

section AlgebraicProperties

variable {R : Type*} [CommRing R] {k : ℕ} [NeZero k] [Invertible (k : R)]

/-- The formal `k`-th root of `1` is `1`. -/
@[simp]
theorem posNthRoot_one : posNthRoot k (1 : R⟦X⟧) = 1 :=
  (eq_posNthRoot_of_pow_eq constantCoeff_one (one_pow k)).symm

/-- `PowerSeries.posNthRoot k` of any constant series `C r` is `1`. -/
@[simp]
theorem posNthRoot_C (r : R) : posNthRoot k (C r) = 1 := by
  have h : posNthRoot k (C r) = posNthRoot k (1 : R⟦X⟧) := by
    refine posNthRoot_congr fun n ↦ ?_
    rw [coeff_C_of_ne_zero (Nat.succ_ne_zero n), coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
  rw [h, posNthRoot_one]

/-- Multiplicativity of `PowerSeries.posNthRoot k` on series with constant coefficient `1`. -/
theorem posNthRoot_mul {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    posNthRoot k (f * g) = posNthRoot k f * posNthRoot k g := by
  refine (eq_posNthRoot_of_pow_eq ?_ ?_).symm
  · simp
  · rw [mul_pow, posNthRoot_pow hf, posNthRoot_pow hg]

/-- Compatibility of `PowerSeries.posNthRoot k` with natural-number powers. -/
theorem posNthRoot_pow_nat {f : R⟦X⟧} (hf : constantCoeff f = 1) (m : ℕ) :
    posNthRoot k (f ^ m) = posNthRoot k f ^ m := by
  refine (eq_posNthRoot_of_pow_eq ?_ ?_).symm
  · simp
  · rw [← pow_mul, mul_comm m k, pow_mul, posNthRoot_pow hf]

/-- Compatibility of `PowerSeries.posNthRoot k` with `PowerSeries.invOfUnit`. -/
theorem posNthRoot_invOfUnit {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    posNthRoot k (invOfUnit f 1) = invOfUnit (posNthRoot k f) 1 := by
  refine (eq_posNthRoot_of_pow_eq (constantCoeff_invOfUnit _ 1) ?_).symm
  have hmul : f * (invOfUnit (posNthRoot k f) 1) ^ k = 1 := by
    calc
      f * (invOfUnit (posNthRoot k f) 1) ^ k
          = (posNthRoot k f * invOfUnit (posNthRoot k f) 1) ^ k := by
            rw [mul_pow, posNthRoot_pow hf]
      _ = 1 := by rw [mul_invOfUnit _ 1 (constantCoeff_posNthRoot f), one_pow]
  calc
    (invOfUnit (posNthRoot k f) 1) ^ k
        = invOfUnit f 1 * (f * (invOfUnit (posNthRoot k f) 1) ^ k) := by
          rw [← mul_assoc, invOfUnit_mul f 1 (by simpa using hf), one_mul]
    _ = invOfUnit f 1 := by rw [hmul, mul_one]

/-- Iterated formal roots compose multiplicatively:
`posNthRoot k (posNthRoot l f) = posNthRoot (k * l) f` whenever `constantCoeff f = 1`. -/
theorem posNthRoot_posNthRoot {l : ℕ} [NeZero l] [Invertible (l : R)]
    [Invertible ((k * l : ℕ) : R)] {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    posNthRoot k (posNthRoot l f) = posNthRoot (k * l) f := by
  refine eq_posNthRoot_of_pow_eq (constantCoeff_posNthRoot _) ?_
  rw [pow_mul, posNthRoot_pow (constantCoeff_posNthRoot _), posNthRoot_pow hf]

private lemma unitNorm_constantCoeff (f : R⟦X⟧) :
    constantCoeff (1 + (f - C (constantCoeff f))) = 1 := by
  simp

private lemma unitNorm_coeff_succ (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (1 + (f - C (constantCoeff f))) = coeff (n + 1) f := by
  simp [coeff_one, coeff_C_of_ne_zero (Nat.succ_ne_zero n)]

/-- Naturality of `PowerSeries.posNthRoot k` under coefficient ring homomorphisms preserving
invertibility of `k`. -/
theorem map_posNthRoot {S : Type*} [CommRing S] [Invertible (k : S)] (φ : R →+* S) (f : R⟦X⟧) :
    map φ (posNthRoot k f) = posNthRoot k (map φ f) := by
  let g : R⟦X⟧ := 1 + (f - C (constantCoeff f))
  have hg1 : posNthRoot k f = posNthRoot k g :=
    posNthRoot_congr fun n ↦ (unitNorm_coeff_succ f n).symm
  have hg2 : posNthRoot k (map φ f) = posNthRoot k (map φ g) := by
    refine posNthRoot_congr fun n ↦ ?_
    rw [coeff_map, coeff_map, unitNorm_coeff_succ]
  rw [hg1, hg2]
  refine eq_posNthRoot_of_pow_eq ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_posNthRoot, map_one]
  · rw [← map_pow, posNthRoot_pow (unitNorm_constantCoeff f)]

/-- Rescaling the indeterminate `X ↦ a * X` commutes with `PowerSeries.posNthRoot k`. -/
theorem rescale_posNthRoot (a : R) (f : R⟦X⟧) :
    rescale a (posNthRoot k f) = posNthRoot k (rescale a f) := by
  let g : R⟦X⟧ := 1 + (f - C (constantCoeff f))
  have hg1 : posNthRoot k f = posNthRoot k g :=
    posNthRoot_congr fun n ↦ (unitNorm_coeff_succ f n).symm
  have hg2 : posNthRoot k (rescale a f) = posNthRoot k (rescale a g) := by
    refine posNthRoot_congr fun n ↦ ?_
    rw [coeff_rescale, coeff_rescale, unitNorm_coeff_succ]
  rw [hg1, hg2]
  refine eq_posNthRoot_of_pow_eq ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_posNthRoot]
  · rw [← map_pow, posNthRoot_pow (unitNorm_constantCoeff f)]

/-- Expansion `X ↦ X ^ d` commutes unconditionally with `PowerSeries.posNthRoot k`. -/
theorem expand_posNthRoot (d : ℕ) (hd : d ≠ 0) (f : R⟦X⟧) :
    (posNthRoot k f).expand d hd = posNthRoot k (f.expand d hd) := by
  let g : R⟦X⟧ := 1 + (f - C (constantCoeff f))
  have hg1 : posNthRoot k f = posNthRoot k g :=
    posNthRoot_congr fun n ↦ (unitNorm_coeff_succ f n).symm
  have hg2 : posNthRoot k (f.expand d hd) = posNthRoot k (g.expand d hd) := by
    refine posNthRoot_congr fun n ↦ ?_
    rw [coeff_expand, coeff_expand]
    split_ifs with hdvd
    · have hpos : 0 < (n + 1) / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (Nat.pos_of_ne_zero hd)
      cases hq : (n + 1) / d with
      | zero => exact absurd hq hpos.ne'
      | succ m => exact (unitNorm_coeff_succ f m).symm
    · rfl
  rw [hg1, hg2]
  refine eq_posNthRoot_of_pow_eq ?_ ?_
  · rw [constantCoeff_expand, constantCoeff_posNthRoot]
  · rw [← map_pow, posNthRoot_pow (unitNorm_constantCoeff f)]

end AlgebraicProperties

section SqrtCompatibility

/-- When `k = 2` and `2` is invertible in `R`, `PowerSeries.posNthRoot 2` agrees unconditionally
with `PowerSeries.posSqrt`. -/
theorem posNthRoot_two_eq_posSqrt {R : Type*} [CommRing R] [Invertible (2 : R)] (f : R⟦X⟧) :
    posNthRoot 2 f = posSqrt f := by
  let g : R⟦X⟧ := 1 + (f - C (constantCoeff f))
  have hg1 : posNthRoot 2 f = posNthRoot 2 g :=
    posNthRoot_congr fun n ↦ (unitNorm_coeff_succ f n).symm
  have hg2 : posSqrt f = posSqrt g :=
    posSqrt_congr fun n ↦ (unitNorm_coeff_succ f n).symm
  rw [hg1, hg2]
  exact eq_posSqrt_of_sq_eq (constantCoeff_posNthRoot g)
    (posNthRoot_pow (unitNorm_constantCoeff f))

end SqrtCompatibility

section Witnesses

/-- Over `ℚ`, the degree-`1` coefficient of `posNthRoot 3 (1 + 3 * X)` is `1`. -/
theorem coeff_one_posNthRoot_one_add_three_mul_X_rat :
    coeff 1 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = 1 := by
  rw [coeff_one_posNthRoot]
  have h1 : coeff 1 (1 + 3 * X : ℚ⟦X⟧) = 3 := by
    simp [coeff_one]
  rw [h1]
  norm_num

/-- Over `ℚ`, the degree-`2` coefficient of `posNthRoot 3 (1 + 3 * X)` is `-1`. -/
theorem coeff_two_posNthRoot_one_add_three_mul_X_rat :
    coeff 2 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = -1 := by
  rw [coeff_succ_posNthRoot, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : coeff 0 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = 1 := coeff_zero_posNthRoot _
  have hc1 : coeff 1 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = 1 :=
    coeff_one_posNthRoot_one_add_three_mul_X_rat
  have hf2 : coeff 2 (1 + 3 * X : ℚ⟦X⟧) = 0 := by
    simp [coeff_one, coeff_X]
  rw [hc0, hc1, hf2]
  simp only [pow_zero, mul_one, one_mul, pow_one, map_one]
  have hcube : (1 + X : ℚ⟦X⟧) ^ 3 = 1 + 3 * X + 3 * X ^ 2 + X ^ 3 := by ring
  rw [hcube]
  have h2 : coeff 2 (1 + 3 * X + 3 * X ^ 2 + X ^ 3 : ℚ⟦X⟧) = 3 := by
    simp [coeff_one, coeff_X, coeff_X_pow]
  rw [h2]
  norm_num

/-- Over `ℚ`, the degree-`3` coefficient of `posNthRoot 3 (1 + 3 * X)` is `5 / 3`. -/
theorem coeff_three_posNthRoot_one_add_three_mul_X_rat :
    coeff 3 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = 5 / 3 := by
  rw [coeff_succ_posNthRoot, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : coeff 0 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = 1 := coeff_zero_posNthRoot _
  have hc1 : coeff 1 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = 1 :=
    coeff_one_posNthRoot_one_add_three_mul_X_rat
  have hc2 : coeff 2 (posNthRoot 3 (1 + 3 * X : ℚ⟦X⟧)) = -1 :=
    coeff_two_posNthRoot_one_add_three_mul_X_rat
  have hf3 : coeff 3 (1 + 3 * X : ℚ⟦X⟧) = 0 := by
    simp [coeff_one, coeff_X]
  rw [hc0, hc1, hc2, hf3]
  simp only [pow_zero, mul_one, pow_one, map_one, map_neg, neg_mul, one_mul]
  have hcube : (1 + X + -(X ^ 2 : ℚ⟦X⟧)) ^ 3 =
      1 + 3 * X - 5 * X ^ 3 + 3 * X ^ 5 - X ^ 6 := by ring
  rw [hcube]
  have h3 : coeff 3 (1 + 3 * X - 5 * X ^ 3 + 3 * X ^ 5 - X ^ 6 : ℚ⟦X⟧) = -5 := by
    simp [coeff_one, coeff_X, coeff_X_pow]
  rw [h3]
  norm_num

/-- Exact polynomial identity `posNthRoot 3 (1 + 3 * X + 3 * X ^ 2 + X ^ 3) = 1 + X` over `ℚ`. -/
theorem posNthRoot_one_add_X_cube_rat :
    posNthRoot 3 (1 + 3 * X + 3 * X ^ 2 + X ^ 3 : ℚ⟦X⟧) = 1 + X := by
  refine (eq_posNthRoot_of_pow_eq (by simp) ?_).symm
  ring

/-- Sharpness witness: dropping `constantCoeff f = 1` falsifies `posNthRoot k f ^ k = f`, as shown
by `k = 3` and `f = 2` in `ℚ⟦X⟧`. -/
theorem posNthRoot_two_cube_ne_two_rat : posNthRoot 3 (2 : ℚ⟦X⟧) ^ 3 ≠ 2 := by
  intro h
  have hc := congrArg constantCoeff h
  simp only [map_pow, constantCoeff_posNthRoot, one_pow] at hc
  rw [map_ofNat] at hc
  norm_num at hc

/-- Positive-characteristic witness over `ZMod 5` (where `3` is invertible since `3 * 2 = 1`),
confirming that `posNthRoot` does not require characteristic zero. -/
theorem coeff_one_posNthRoot_one_add_X_zmod_five :
    let _ : Invertible (3 : ZMod 5) := ⟨2, rfl, rfl⟩
    coeff 1 (posNthRoot 3 (1 + X : (ZMod 5)⟦X⟧)) = 2 := by
  intro _
  rw [coeff_one_posNthRoot]
  have h1 : coeff 1 (1 + X : (ZMod 5)⟦X⟧) = 1 := by
    simp [coeff_one]
  rw [h1, mul_one]
  exact (invOf_eq_right_inv (rfl : (3 : ZMod 5) * 2 = 1)).symm

/-- Non-domain witness over `ℚ × ℚ`: uniqueness `eq_posNthRoot_of_pow_eq` remains valid in the
presence of zero divisors whenever `k` is invertible. -/
theorem eq_posNthRoot_rat_prod_rat :
    let _ : Invertible (3 : ℚ × ℚ) := ⟨((3⁻¹ : ℚ), (3⁻¹ : ℚ)),
      by ext <;> norm_num, by ext <;> norm_num⟩
    posNthRoot 3 ((1 + C (3, 0) * X : (ℚ × ℚ)⟦X⟧) ^ 3) = 1 + C (3, 0) * X := by
  intro _
  exact posNthRoot_pow_self (by simp)

end Witnesses

end PowerSeries
