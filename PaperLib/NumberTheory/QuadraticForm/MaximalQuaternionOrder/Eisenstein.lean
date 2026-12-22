module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity

/-!
# The Eisenstein Maximal Quaternion Order

This module develops the Eisenstein maximal quaternion order `EisensteinQuaternion`
(`\mathcal{O}^{(3)}`) in the quaternion algebra `(-1, -3)/ℚ`: the free `ℤ`-lattice in basis
`(1, ω, i, ωi)` with `ω^2 = -1 - ω`, `i^2 = -1`, `i ω = (-1 - ω) i`, its associative `Ring` and
`StarRing` structures, canonical `ℤ`-star-algebra isomorphism
`EisensteinQuaternion.equivQuaternionAlgebra : EisensteinQuaternion ≃⋆ₐ[ℤ] ℍ[ℤ,-1,-1,-1]`,
integer reduced norm `EisensteinQuaternion.normSq` with its completed-square identity and
multiplicativity, coordinatewise integer divisibility `EisensteinQuaternion.CoordDvd`, finite norm
shells `EisensteinQuaternion.normShell` with `|normShell 1| = 12` and `|normShell 2| = 36`, right
norm-Euclidean division, and right greatest common divisors with left Bézout identities.

## Main declarations

* `EisensteinQuaternion`, `EisensteinQuaternion.equivProd`,
  `EisensteinQuaternion.equivProd_apply`, `EisensteinQuaternion.equivProd_symm_apply`: the
  Eisenstein maximal quaternion order `ℤ ⊕ ℤω ⊕ ℤi ⊕ ℤωi` and its nested-pair coordinate
  equivalence with `(ℤ × ℤ) × (ℤ × ℤ)`.
* `EisensteinQuaternion.instZero`, `EisensteinQuaternion.instOne`, `EisensteinQuaternion.instAdd`,
  `EisensteinQuaternion.instNeg`, `EisensteinQuaternion.instSub`, `EisensteinQuaternion.instMul`,
  `EisensteinQuaternion.instStar`, `EisensteinQuaternion.instRing`,
  `EisensteinQuaternion.instNontrivial`, `EisensteinQuaternion.instStarRing`: algebraic
  operations, associative unital ring structure, nontriviality, and quaternion-conjugation
  star-ring structure, with coordinate simp lemmas `a_zero`..`d_mul` and `a_intCast`..`d_intCast`.
* `EisensteinQuaternion.equivQuaternionAlgebra`,
  `EisensteinQuaternion.equivQuaternionAlgebra_def`,
  `EisensteinQuaternion.re_equivQuaternionAlgebra`,
  `EisensteinQuaternion.imI_equivQuaternionAlgebra`,
  `EisensteinQuaternion.imJ_equivQuaternionAlgebra`,
  `EisensteinQuaternion.imK_equivQuaternionAlgebra`,
  `EisensteinQuaternion.equivQuaternionAlgebra_symm_apply`: canonical `ℤ`-star-algebra isomorphism
  with `ℍ[ℤ,-1,-1,-1]` and its coordinate and inverse lemmas.
* `EisensteinQuaternion.normSq`, `EisensteinQuaternion.normSq_def`,
  `EisensteinQuaternion.normSq_zero`, `EisensteinQuaternion.normSq_one`,
  `EisensteinQuaternion.normSq_neg`, `EisensteinQuaternion.normSq_star`,
  `EisensteinQuaternion.normSq_intCast`, `EisensteinQuaternion.normSq_natCast`,
  `EisensteinQuaternion.four_mul_normSq`, `EisensteinQuaternion.normSq_nonneg`,
  `EisensteinQuaternion.normSq_eq_zero_iff`, `EisensteinQuaternion.normSq_pos_iff`,
  `EisensteinQuaternion.mul_star_self`, `EisensteinQuaternion.star_mul_self`,
  `EisensteinQuaternion.normSq_mul`: integer reduced norm, completed-square identity, positive
  definiteness, conjugate-product identities, and multiplicativity.
* `EisensteinQuaternion.CoordDvd`, `EisensteinQuaternion.coordDvd_def`,
  `EisensteinQuaternion.coordDvd_iff`, `EisensteinQuaternion.instDecidablePredCoordDvd`,
  `EisensteinQuaternion.coordDvd_iff_exists_mul`, `EisensteinQuaternion.intCast_mul_comm`,
  `EisensteinQuaternion.CoordDvd.mul_right`, `EisensteinQuaternion.CoordDvd.mul_left`,
  `EisensteinQuaternion.CoordDvd.add`, `EisensteinQuaternion.CoordDvd.star`,
  `EisensteinQuaternion.exists_coordDvd`, `EisensteinQuaternion.exists_not_coordDvd`:
  coordinatewise integer divisibility, decidability, centrality of integer scalars, closure
  lemmas, and positive/negative non-vacuity witnesses.
* `EisensteinQuaternion.normShell`, `EisensteinQuaternion.normShell_def`,
  `EisensteinQuaternion.mem_normShell_iff`, `EisensteinQuaternion.card_normShell_one`,
  `EisensteinQuaternion.card_normShell_two`, `EisensteinQuaternion.isUnit_iff_normSq_eq_one`,
  `EisensteinQuaternion.exists_normSq_sub_mul_lt`, `EisensteinQuaternion.exists_right_gcd_bezout`:
  finite norm shells, unit and dyadic shell cardinalities, two-sided unit criterion, right
  norm-Euclidean division, and right greatest common divisors with left Bézout identities.

## References

* Dandan Chen, Rong Chen, *Congruence modulo 4 for Andrews' integer partition with even parts
  below odd parts*, arXiv:2110.12682 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion

section IntHelpers

private lemma exists_int_round_two_mul {u m : ℤ} (hm : 0 < m) :
    ∃ q : ℤ, (u - 2 * m * q) ^ 2 ≤ m ^ 2 := by
  refine ⟨(u + m) / (2 * m), ?_⟩
  have hmod := Int.emod_nonneg (u + m) (by omega : (2 * m : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos (u + m) (by omega : 0 < 2 * m)
  have hdiv := Int.mul_ediv_add_emod (u + m) (2 * m)
  have h1 : -m ≤ u - 2 * m * ((u + m) / (2 * m)) := by omega
  have h2 : u - 2 * m * ((u + m) / (2 * m)) ≤ m := by omega
  nlinarith

private lemma exists_int_round_div {x m : ℤ} (hm : 0 < m) :
    ∃ q : ℤ, (2 * (x - m * q)) ^ 2 ≤ m ^ 2 := by
  obtain ⟨q, hq⟩ := exists_int_round_two_mul (u := 2 * x) hm
  exact ⟨q, by simpa [show 2 * (x - m * q) = 2 * x - 2 * m * q by ring] using hq⟩

end IntHelpers

/-! ### The Eisenstein maximal quaternion order -/

/-- The Eisenstein maximal quaternion order `ℤ ⊕ ℤω ⊕ ℤi ⊕ ℤωi` in `(-1, -3)/ℚ`
(`ω^2 = -1 - ω`, `i^2 = -1`, `i ω = (-1 - ω) i`), represented by integer coordinates
`(a, b, c, d)` corresponding to `a + b ω + c i + d ω i`. -/
@[ext]
structure EisensteinQuaternion where
  /-- Scalar (`1`) coordinate. -/
  a : ℤ
  /-- Coordinate along `ω`. -/
  b : ℤ
  /-- Coordinate along `i`. -/
  c : ℤ
  /-- Coordinate along `ω i`. -/
  d : ℤ
  deriving DecidableEq

namespace EisensteinQuaternion

/-- Coordinate equivalence between `EisensteinQuaternion` and `(ℤ × ℤ) × (ℤ × ℤ)`. -/
def equivProd : EisensteinQuaternion ≃ ((ℤ × ℤ) × (ℤ × ℤ)) where
  toFun x := ((x.a, x.b), (x.c, x.d))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `EisensteinQuaternion.equivProd` on an Eisenstein quaternion. -/
@[simp, grind =] theorem equivProd_apply (x : EisensteinQuaternion) :
    equivProd x = ((x.a, x.b), (x.c, x.d)) := rfl

/-- Evaluation of `EisensteinQuaternion.equivProd.symm` on a nested integer quadruple. -/
@[simp, grind =] theorem equivProd_symm_apply (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    equivProd.symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ := rfl

/-- Zero element `0 = ⟨0, 0, 0, 0⟩` of `EisensteinQuaternion`. -/
instance instZero : Zero EisensteinQuaternion := ⟨⟨0, 0, 0, 0⟩⟩

/-- Multiplicative identity `1 = ⟨1, 0, 0, 0⟩` of `EisensteinQuaternion`. -/
instance instOne : One EisensteinQuaternion := ⟨⟨1, 0, 0, 0⟩⟩

/-- Coordinatewise addition on `EisensteinQuaternion`. -/
instance instAdd : Add EisensteinQuaternion :=
  ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩

/-- Coordinatewise negation on `EisensteinQuaternion`. -/
instance instNeg : Neg EisensteinQuaternion := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c, -x.d⟩⟩

/-- Coordinatewise subtraction on `EisensteinQuaternion`. -/
instance instSub : Sub EisensteinQuaternion :=
  ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩

/-- Multiplication on `EisensteinQuaternion` induced by `ω^2 = -1 - ω`, `i^2 = -1`, and
`i ω = (-1 - ω) i`. -/
instance instMul : Mul EisensteinQuaternion where
  mul x y :=
    ⟨x.a * y.a - x.b * y.b - x.c * y.c + x.c * y.d - x.d * y.d,
      x.a * y.b + x.b * y.a - x.b * y.b + x.c * y.d - x.d * y.c,
      x.a * y.c - x.b * y.d + x.c * y.a - x.c * y.b + x.d * y.b,
      x.a * y.d + x.b * y.c - x.b * y.d - x.c * y.b + x.d * y.a⟩

/-- Quaternion conjugation `star ⟨a, b, c, d⟩ = ⟨a - b, -b, -c, -d⟩` on `EisensteinQuaternion`. -/
instance instStar : Star EisensteinQuaternion := ⟨fun x ↦ ⟨x.a - x.b, -x.b, -x.c, -x.d⟩⟩

/-- Scalar coordinate `a` of `0 : EisensteinQuaternion`. -/
@[simp, grind =] theorem a_zero : (0 : EisensteinQuaternion).a = 0 := rfl

/-- `ω`-coordinate `b` of `0 : EisensteinQuaternion`. -/
@[simp, grind =] theorem b_zero : (0 : EisensteinQuaternion).b = 0 := rfl

/-- `i`-coordinate `c` of `0 : EisensteinQuaternion`. -/
@[simp, grind =] theorem c_zero : (0 : EisensteinQuaternion).c = 0 := rfl

/-- `ω i`-coordinate `d` of `0 : EisensteinQuaternion`. -/
@[simp, grind =] theorem d_zero : (0 : EisensteinQuaternion).d = 0 := rfl

/-- Scalar coordinate `a` of `1 : EisensteinQuaternion`. -/
@[simp, grind =] theorem a_one : (1 : EisensteinQuaternion).a = 1 := rfl

/-- `ω`-coordinate `b` of `1 : EisensteinQuaternion`. -/
@[simp, grind =] theorem b_one : (1 : EisensteinQuaternion).b = 0 := rfl

/-- `i`-coordinate `c` of `1 : EisensteinQuaternion`. -/
@[simp, grind =] theorem c_one : (1 : EisensteinQuaternion).c = 0 := rfl

/-- `ω i`-coordinate `d` of `1 : EisensteinQuaternion`. -/
@[simp, grind =] theorem d_one : (1 : EisensteinQuaternion).d = 0 := rfl

/-- Scalar coordinate `a` of `x + y`. -/
@[simp, grind =] theorem a_add (x y : EisensteinQuaternion) : (x + y).a = x.a + y.a := rfl

/-- `ω`-coordinate `b` of `x + y`. -/
@[simp, grind =] theorem b_add (x y : EisensteinQuaternion) : (x + y).b = x.b + y.b := rfl

/-- `i`-coordinate `c` of `x + y`. -/
@[simp, grind =] theorem c_add (x y : EisensteinQuaternion) : (x + y).c = x.c + y.c := rfl

/-- `ω i`-coordinate `d` of `x + y`. -/
@[simp, grind =] theorem d_add (x y : EisensteinQuaternion) : (x + y).d = x.d + y.d := rfl

/-- Scalar coordinate `a` of `-x`. -/
@[simp, grind =] theorem a_neg (x : EisensteinQuaternion) : (-x).a = -x.a := rfl

/-- `ω`-coordinate `b` of `-x`. -/
@[simp, grind =] theorem b_neg (x : EisensteinQuaternion) : (-x).b = -x.b := rfl

/-- `i`-coordinate `c` of `-x`. -/
@[simp, grind =] theorem c_neg (x : EisensteinQuaternion) : (-x).c = -x.c := rfl

/-- `ω i`-coordinate `d` of `-x`. -/
@[simp, grind =] theorem d_neg (x : EisensteinQuaternion) : (-x).d = -x.d := rfl

/-- Scalar coordinate `a` of `x - y`. -/
@[simp, grind =] theorem a_sub (x y : EisensteinQuaternion) : (x - y).a = x.a - y.a := rfl

/-- `ω`-coordinate `b` of `x - y`. -/
@[simp, grind =] theorem b_sub (x y : EisensteinQuaternion) : (x - y).b = x.b - y.b := rfl

/-- `i`-coordinate `c` of `x - y`. -/
@[simp, grind =] theorem c_sub (x y : EisensteinQuaternion) : (x - y).c = x.c - y.c := rfl

/-- `ω i`-coordinate `d` of `x - y`. -/
@[simp, grind =] theorem d_sub (x y : EisensteinQuaternion) : (x - y).d = x.d - y.d := rfl

/-- Scalar coordinate `a` of `star x`. -/
@[simp, grind =] theorem a_star (x : EisensteinQuaternion) : (star x).a = x.a - x.b := rfl

/-- `ω`-coordinate `b` of `star x`. -/
@[simp, grind =] theorem b_star (x : EisensteinQuaternion) : (star x).b = -x.b := rfl

/-- `i`-coordinate `c` of `star x`. -/
@[simp, grind =] theorem c_star (x : EisensteinQuaternion) : (star x).c = -x.c := rfl

/-- `ω i`-coordinate `d` of `star x`. -/
@[simp, grind =] theorem d_star (x : EisensteinQuaternion) : (star x).d = -x.d := rfl

/-- Scalar coordinate `a` of the Eisenstein product `x * y`. -/
@[simp, grind =] theorem a_mul (x y : EisensteinQuaternion) :
    (x * y).a = x.a * y.a - x.b * y.b - x.c * y.c + x.c * y.d - x.d * y.d := rfl

/-- `ω`-coordinate `b` of the Eisenstein product `x * y`. -/
@[simp, grind =] theorem b_mul (x y : EisensteinQuaternion) :
    (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b + x.c * y.d - x.d * y.c := rfl

/-- `i`-coordinate `c` of the Eisenstein product `x * y`. -/
@[simp, grind =] theorem c_mul (x y : EisensteinQuaternion) :
    (x * y).c = x.a * y.c - x.b * y.d + x.c * y.a - x.c * y.b + x.d * y.b := rfl

/-- `ω i`-coordinate `d` of the Eisenstein product `x * y`. -/
@[simp, grind =] theorem d_mul (x y : EisensteinQuaternion) :
    (x * y).d = x.a * y.d + x.b * y.c - x.b * y.d - x.c * y.b + x.d * y.a := rfl

/-- Associative unital ring structure on `EisensteinQuaternion`. -/
instance instRing : Ring EisensteinQuaternion where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring

/-- `EisensteinQuaternion` has distinct `0` and `1`. -/
instance instNontrivial : Nontrivial EisensteinQuaternion :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg a h)⟩⟩

/-- Scalar coordinate `a` of an integer cast `(m : EisensteinQuaternion)`. -/
@[simp, grind =] theorem a_intCast (m : ℤ) : (m : EisensteinQuaternion).a = m := by
  induction m using Int.induction_on <;> simp_all

/-- `ω`-coordinate `b` of an integer cast `(m : EisensteinQuaternion)`. -/
@[simp, grind =] theorem b_intCast (m : ℤ) : (m : EisensteinQuaternion).b = 0 := by
  induction m using Int.induction_on <;> simp_all

/-- `i`-coordinate `c` of an integer cast `(m : EisensteinQuaternion)`. -/
@[simp, grind =] theorem c_intCast (m : ℤ) : (m : EisensteinQuaternion).c = 0 := by
  induction m using Int.induction_on <;> simp_all

/-- `ω i`-coordinate `d` of an integer cast `(m : EisensteinQuaternion)`. -/
@[simp, grind =] theorem d_intCast (m : ℤ) : (m : EisensteinQuaternion).d = 0 := by
  induction m using Int.induction_on <;> simp_all

/-- Star-ring structure on `EisensteinQuaternion` given by quaternion conjugation. -/
instance instStarRing : StarRing EisensteinQuaternion where
  star_involutive x := by ext <;> simp
  star_mul x y := by ext <;> simp <;> ring
  star_add x y := by ext <;> simp <;> ring

/-- Canonical `ℤ`-star-algebra isomorphism between `EisensteinQuaternion` and Mathlib's generalized
quaternion algebra `ℍ[ℤ,-1,-1,-1]`. -/
def equivQuaternionAlgebra : EisensteinQuaternion ≃⋆ₐ[ℤ] ℍ[ℤ,-1,-1,-1] where
  toFun x := ⟨x.a, x.b, x.c, x.d⟩
  invFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by ext <;> simp <;> ring
  map_add' _ _ := rfl
  map_smul' m x := by ext <;> simp [zsmul_eq_mul]
  map_star' x := by ext <;> simp [sub_eq_add_neg]

/-- Defining formula for `EisensteinQuaternion.equivQuaternionAlgebra`. -/
theorem equivQuaternionAlgebra_def (x : EisensteinQuaternion) :
    equivQuaternionAlgebra x = ⟨x.a, x.b, x.c, x.d⟩ := rfl

/-- Real coordinate of `equivQuaternionAlgebra x`. -/
@[simp, grind =] theorem re_equivQuaternionAlgebra (x : EisensteinQuaternion) :
    (equivQuaternionAlgebra x).re = x.a := rfl

/-- `imI` coordinate of `equivQuaternionAlgebra x`. -/
@[simp, grind =] theorem imI_equivQuaternionAlgebra (x : EisensteinQuaternion) :
    (equivQuaternionAlgebra x).imI = x.b := rfl

/-- `imJ` coordinate of `equivQuaternionAlgebra x`. -/
@[simp, grind =] theorem imJ_equivQuaternionAlgebra (x : EisensteinQuaternion) :
    (equivQuaternionAlgebra x).imJ = x.c := rfl

/-- `imK` coordinate of `equivQuaternionAlgebra x`. -/
@[simp, grind =] theorem imK_equivQuaternionAlgebra (x : EisensteinQuaternion) :
    (equivQuaternionAlgebra x).imK = x.d := rfl

/-- Evaluation of `EisensteinQuaternion.equivQuaternionAlgebra.symm`. -/
@[simp, grind =] theorem equivQuaternionAlgebra_symm_apply (q : ℍ[ℤ,-1,-1,-1]) :
    equivQuaternionAlgebra.symm q = ⟨q.re, q.imI, q.imJ, q.imK⟩ := rfl

/-- Integer reduced norm `a^2 - a b + b^2 + c^2 - c d + d^2` on `EisensteinQuaternion`. -/
def normSq (x : EisensteinQuaternion) : ℤ :=
  x.a ^ 2 - x.a * x.b + x.b ^ 2 + x.c ^ 2 - x.c * x.d + x.d ^ 2

/-- Defining formula for `EisensteinQuaternion.normSq`. -/
theorem normSq_def (x : EisensteinQuaternion) :
    x.normSq = x.a ^ 2 - x.a * x.b + x.b ^ 2 + x.c ^ 2 - x.c * x.d + x.d ^ 2 := rfl

/-- The reduced norm of `0 : EisensteinQuaternion` is `0`. -/
@[simp, grind =] theorem normSq_zero : (0 : EisensteinQuaternion).normSq = 0 := rfl

/-- The reduced norm of `1 : EisensteinQuaternion` is `1`. -/
@[simp, grind =] theorem normSq_one : (1 : EisensteinQuaternion).normSq = 1 := rfl

/-- Negation preserves the reduced norm on `EisensteinQuaternion`. -/
@[simp, grind =] theorem normSq_neg (x : EisensteinQuaternion) : (-x).normSq = x.normSq := by
  simp [normSq_def]

/-- Conjugation preserves the reduced norm on `EisensteinQuaternion`. -/
@[simp, grind =] theorem normSq_star (x : EisensteinQuaternion) : (star x).normSq = x.normSq := by
  simp [normSq_def]; ring

/-- The reduced norm of an integer cast `m : EisensteinQuaternion` is `m ^ 2`. -/
@[simp, grind =] theorem normSq_intCast (m : ℤ) : (m : EisensteinQuaternion).normSq = m ^ 2 := by
  simp [normSq_def]

/-- The reduced norm of a natural cast `n : EisensteinQuaternion` is `(n : ℤ) ^ 2`. -/
@[simp, grind =] theorem normSq_natCast (n : ℕ) :
    (n : EisensteinQuaternion).normSq = (n : ℤ) ^ 2 := by
  simpa using normSq_intCast (n : ℤ)

/-- Completed-square formula `4 * x.normSq = (2a - b)^2 + (2c - d)^2 + 3 b^2 + 3 d^2`. -/
theorem four_mul_normSq (x : EisensteinQuaternion) :
    4 * x.normSq = (2 * x.a - x.b) ^ 2 + (2 * x.c - x.d) ^ 2 + 3 * x.b ^ 2 + 3 * x.d ^ 2 := by
  rw [normSq_def]; ring

/-- The reduced norm on `EisensteinQuaternion` is nonnegative. -/
theorem normSq_nonneg (x : EisensteinQuaternion) : 0 ≤ x.normSq := by
  have h4 := four_mul_normSq x
  have : 0 ≤ (2 * x.a - x.b) ^ 2 + (2 * x.c - x.d) ^ 2 + 3 * x.b ^ 2 + 3 * x.d ^ 2 := by
    positivity
  omega

/-- An Eisenstein quaternion has reduced norm `0` if and only if it is `0`. -/
@[simp, grind =] theorem normSq_eq_zero_iff {x : EisensteinQuaternion} : x.normSq = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h4 := four_mul_normSq x; rw [h] at h4
  have nna := sq_nonneg (2 * x.a - x.b); have nnc := sq_nonneg (2 * x.c - x.d)
  have nnb := sq_nonneg x.b; have nnd := sq_nonneg x.d
  have hb0 : x.b = 0 := sq_eq_zero_iff.mp (by omega)
  have hd0 : x.d = 0 := sq_eq_zero_iff.mp (by omega)
  have ha0 : 2 * x.a - x.b = 0 := sq_eq_zero_iff.mp (by omega)
  have hc0 : 2 * x.c - x.d = 0 := sq_eq_zero_iff.mp (by omega)
  ext <;> dsimp <;> omega

/-- An Eisenstein quaternion has strictly positive reduced norm if and only if it is nonzero. -/
theorem normSq_pos_iff {x : EisensteinQuaternion} : 0 < x.normSq ↔ x ≠ 0 := by
  rw [← not_iff_not, not_not, ← normSq_eq_zero_iff]; have := normSq_nonneg x; omega

/-- Right conjugate-product identity `x * star x = (x.normSq : EisensteinQuaternion)`. -/
theorem mul_star_self (x : EisensteinQuaternion) :
    x * star x = (x.normSq : EisensteinQuaternion) := by
  ext <;> simp only [a_mul, b_mul, c_mul, d_mul, a_star, b_star, c_star, d_star,
    a_intCast, b_intCast, c_intCast, d_intCast, normSq_def] <;> ring

/-- Left conjugate-product identity `star x * x = (x.normSq : EisensteinQuaternion)`. -/
theorem star_mul_self (x : EisensteinQuaternion) :
    star x * x = (x.normSq : EisensteinQuaternion) := by
  ext <;> simp only [a_mul, b_mul, c_mul, d_mul, a_star, b_star, c_star, d_star,
    a_intCast, b_intCast, c_intCast, d_intCast, normSq_def] <;> ring

/-- Multiplicativity of the reduced norm on `EisensteinQuaternion`. -/
@[simp, grind =] theorem normSq_mul (x y : EisensteinQuaternion) :
    (x * y).normSq = x.normSq * y.normSq := by
  simp only [normSq_def, a_mul, b_mul, c_mul, d_mul]; ring

/-- Coordinatewise integer divisibility `m ∣ x` in `EisensteinQuaternion`. -/
def CoordDvd (m : ℤ) (x : EisensteinQuaternion) : Prop :=
  m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d

/-- Defining formula for `EisensteinQuaternion.CoordDvd`. -/
theorem coordDvd_def (m : ℤ) (x : EisensteinQuaternion) :
    CoordDvd m x = (m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d) := rfl

/-- Unfolding characterization of `EisensteinQuaternion.CoordDvd`. -/
@[simp, grind =] theorem coordDvd_iff {m : ℤ} {x : EisensteinQuaternion} :
    CoordDvd m x ↔ m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d := Iff.rfl

/-- Decidability of `EisensteinQuaternion.CoordDvd`. -/
instance instDecidablePredCoordDvd (m : ℤ) : DecidablePred (CoordDvd m) :=
  fun x ↦ inferInstanceAs (Decidable (m ∣ x.a ∧ m ∣ x.b ∧ m ∣ x.c ∧ m ∣ x.d))

/-- `CoordDvd m x` holds if and only if `x` is divisible by `(m : EisensteinQuaternion)`. -/
theorem coordDvd_iff_exists_mul {m : ℤ} {x : EisensteinQuaternion} :
    CoordDvd m x ↔ ∃ q : EisensteinQuaternion, x = (m : EisensteinQuaternion) * q := by
  refine ⟨fun ⟨⟨qa, ha⟩, ⟨qb, hb⟩, ⟨qc, hc⟩, ⟨qd, hd⟩⟩ ↦
    ⟨⟨qa, qb, qc, qd⟩, by ext <;> simp [ha, hb, hc, hd]⟩, ?_⟩
  rintro ⟨q, rfl⟩
  exact ⟨⟨q.a, by simp⟩, ⟨q.b, by simp⟩, ⟨q.c, by simp⟩, ⟨q.d, by simp⟩⟩

/-- Integer casts are central in `EisensteinQuaternion`. -/
theorem intCast_mul_comm (m : ℤ) (x : EisensteinQuaternion) :
    (m : EisensteinQuaternion) * x = x * (m : EisensteinQuaternion) := by ext <;> simp [mul_comm]

/-- Coordinatewise divisibility by `m` is preserved under right multiplication. -/
theorem CoordDvd.mul_right {m : ℤ} {x : EisensteinQuaternion} (hx : CoordDvd m x)
    (y : EisensteinQuaternion) : CoordDvd m (x * y) := by
  obtain ⟨q, rfl⟩ := coordDvd_iff_exists_mul.mp hx
  exact coordDvd_iff_exists_mul.mpr ⟨q * y, by rw [mul_assoc]⟩

/-- Coordinatewise divisibility by `m` is preserved under left multiplication. -/
theorem CoordDvd.mul_left {m : ℤ} {y : EisensteinQuaternion} (hy : CoordDvd m y)
    (x : EisensteinQuaternion) : CoordDvd m (x * y) := by
  obtain ⟨q, rfl⟩ := coordDvd_iff_exists_mul.mp hy
  exact coordDvd_iff_exists_mul.mpr ⟨x * q, by rw [← mul_assoc, ← intCast_mul_comm, mul_assoc]⟩

/-- Coordinatewise divisibility by `m` is preserved under addition. -/
theorem CoordDvd.add {m : ℤ} {x y : EisensteinQuaternion}
    (hx : CoordDvd m x) (hy : CoordDvd m y) : CoordDvd m (x + y) :=
  ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1, dvd_add hx.2.2.1 hy.2.2.1, dvd_add hx.2.2.2 hy.2.2.2⟩

/-- Coordinatewise divisibility by `m` is preserved under conjugation. -/
theorem CoordDvd.star {m : ℤ} {x : EisensteinQuaternion} (hx : CoordDvd m x) :
    CoordDvd m (star x) :=
  ⟨dvd_sub hx.1 hx.2.1, hx.2.1.neg_right, hx.2.2.1.neg_right, hx.2.2.2.neg_right⟩

/-- Positive non-vacuity witness for `EisensteinQuaternion.CoordDvd`. -/
theorem exists_coordDvd : ∃ x : EisensteinQuaternion, x ≠ 0 ∧ CoordDvd 2 x :=
  ⟨⟨2, 0, 0, 0⟩, by decide, by simp⟩

/-- Negative non-tautology witness for `EisensteinQuaternion.CoordDvd`. -/
theorem exists_not_coordDvd : ∃ x : EisensteinQuaternion, ¬ CoordDvd 2 x := ⟨1, by simp⟩

/-- The finite shell `{x : EisensteinQuaternion | x.normSq = n}` of Eisenstein quaternions of
reduced norm `n`. -/
def normShell (n : ℕ) : Finset EisensteinQuaternion :=
  let S := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).map equivProd.symm.toEmbedding).filter fun x ↦ x.normSq = (n : ℤ)

/-- Defining formula for `EisensteinQuaternion.normShell`. -/
theorem normShell_def (n : ℕ) :
    normShell n =
      (let S := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
      (((S ×ˢ S) ×ˢ (S ×ˢ S)).map equivProd.symm.toEmbedding).filter
        fun x ↦ x.normSq = (n : ℤ)) := rfl

/-- Membership in `EisensteinQuaternion.normShell n` is equivalent to `x.normSq = n`. -/
@[simp, grind =] theorem mem_normShell_iff {n : ℕ} {x : EisensteinQuaternion} :
    x ∈ normShell n ↔ x.normSq = n := by
  simp only [normShell, Finset.mem_filter]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun hn ↦ ⟨?_, hn⟩⟩
  rw [Finset.mem_map]; refine ⟨((x.a, x.b), (x.c, x.d)), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  have h4 := four_mul_normSq x; rw [hn] at h4
  have hsq4 : 4 * (n : ℤ) ≤ (2 * (n : ℤ)) ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      nlinarith
  have hB : 0 ≤ 2 * (n : ℤ) := by positivity
  have nna := sq_nonneg (2 * x.a - x.b); have nnc := sq_nonneg (2 * x.c - x.d)
  have nnb := sq_nonneg x.b; have nnd := sq_nonneg x.d
  obtain ⟨hb1, hb2⟩ := abs_le_of_sq_le_sq' (a := x.b) (by omega) hB
  obtain ⟨hd1, hd2⟩ := abs_le_of_sq_le_sq' (a := x.d) (by omega) hB
  obtain ⟨ha1, ha2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.a - x.b) (by omega) hB
  obtain ⟨hc1, hc2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.c - x.d) (by omega) hB
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩

private def eisensteinPairLeTwo : Finset (ℤ × ℤ) :=
  ({(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))

private lemma mem_eisensteinPairLeTwo_of_le_eight {a b : ℤ}
    (h : (2 * a - b) ^ 2 + 3 * b ^ 2 ≤ 8) : (a, b) ∈ eisensteinPairLeTwo := by
  have hb_bd : -1 ≤ b ∧ b ≤ 1 := by
    by_contra hbad
    have hb2 : 2 ≤ b ∨ b ≤ -2 := by omega
    rcases hb2 with h2 | h2 <;> nlinarith [sq_nonneg (2 * a - b)]
  have ha_bd : -2 ≤ 2 * a - b ∧ 2 * a - b ≤ 2 := by
    by_contra hbad
    have ha3 : 3 ≤ 2 * a - b ∨ 2 * a - b ≤ -3 := by omega
    rcases ha3 with h3 | h3 <;> nlinarith [sq_nonneg b]
  have hbc : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  simp only [eisensteinPairLeTwo, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases hbc with rfl | rfl | rfl
  · have hac : a = -1 ∨ a = 0 := by omega
    rcases hac with rfl | rfl <;> omega
  · have hac : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases hac with rfl | rfl | rfl <;> omega
  · have hac : a = 0 ∨ a = 1 := by omega
    rcases hac with rfl | rfl <;> omega

private lemma normShell_eq_filter_pairLeTwo {n : ℕ} (hn : n ≤ 2) :
    normShell n =
      ((eisensteinPairLeTwo ×ˢ eisensteinPairLeTwo).map equivProd.symm.toEmbedding).filter
        (fun x ↦ x.normSq = (n : ℤ)) := by
  ext x; rw [mem_normShell_iff, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [Finset.mem_map]; refine ⟨((x.a, x.b), (x.c, x.d)), ?_, rfl⟩
  have h4 := four_mul_normSq x; rw [h] at h4
  have nna := sq_nonneg (2 * x.a - x.b); have nnc := sq_nonneg (2 * x.c - x.d)
  have nnb := sq_nonneg x.b; have nnd := sq_nonneg x.d
  exact Finset.mem_product.mpr
    ⟨mem_eisensteinPairLeTwo_of_le_eight (by omega),
     mem_eisensteinPairLeTwo_of_le_eight (by omega)⟩

/-- The Eisenstein unit shell `normShell 1` has cardinality `12`. -/
@[simp, grind =] theorem card_normShell_one : (normShell 1).card = 12 := by
  rw [normShell_eq_filter_pairLeTwo (by decide)]; decide

/-- The dyadic Eisenstein norm shell `normShell 2` has cardinality `36`. -/
@[simp, grind =] theorem card_normShell_two : (normShell 2).card = 36 := by
  rw [normShell_eq_filter_pairLeTwo (by decide)]; decide

/-- An element of `EisensteinQuaternion` is a two-sided unit if and only if its reduced norm is
`1`. -/
theorem isUnit_iff_normSq_eq_one (x : EisensteinQuaternion) : IsUnit x ↔ x.normSq = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ isUnit_iff_exists.mpr
    ⟨star x, by rw [mul_star_self, hx, Int.cast_one], by rw [star_mul_self, hx, Int.cast_one]⟩⟩
  subst hu
  have hmul : (u : EisensteinQuaternion).normSq * (↑u⁻¹ : EisensteinQuaternion).normSq = 1 := by
    rw [← normSq_mul, u.mul_inv, normSq_one]
  have hnn := normSq_nonneg (u : EisensteinQuaternion)
  have hunit : IsUnit (u : EisensteinQuaternion).normSq := .of_mul_eq_one _ hmul
  rw [Int.isUnit_iff] at hunit; omega

private lemma exists_sub_intCast_mul_normSq_lt (z : EisensteinQuaternion) {m : ℤ} (hm : 0 < m) :
    ∃ q : EisensteinQuaternion, (z - (m : EisensteinQuaternion) * q).normSq < m ^ 2 := by
  obtain ⟨qb, hqb⟩ := exists_int_round_div (x := z.b) hm
  obtain ⟨qd, hqd⟩ := exists_int_round_div (x := z.d) hm
  set b' := z.b - m * qb; set d' := z.d - m * qd
  obtain ⟨qa, hqa⟩ := exists_int_round_two_mul (u := 2 * z.a - b') hm
  obtain ⟨qc, hqc⟩ := exists_int_round_two_mul (u := 2 * z.c - d') hm
  set w := z - (m : EisensteinQuaternion) * ⟨qa, qb, qc, qd⟩
  refine ⟨⟨qa, qb, qc, qd⟩, ?_⟩
  have hw : w = ⟨z.a - m * qa, b', z.c - m * qc, d'⟩ := by ext <;> simp [w, b', d']
  have h4 := four_mul_normSq w
  have ha : 2 * w.a - w.b = 2 * z.a - b' - 2 * m * qa := by rw [hw]; dsimp; ring
  have hc : 2 * w.c - w.d = 2 * z.c - d' - 2 * m * qc := by rw [hw]; dsimp; ring
  have hwb : w.b = b' := by rw [hw]
  have hwd : w.d = d' := by rw [hw]
  have hb : (2 * b') ^ 2 = 4 * b' ^ 2 := by ring
  have hd : (2 * d') ^ 2 = 4 * d' ^ 2 := by ring
  rw [ha, hc, hwb, hwd] at h4; nlinarith

/-- Right norm-Euclidean division in `EisensteinQuaternion`: for every `x` and `y ≠ 0`, there exists
`q` with `(x - q * y).normSq < y.normSq`. -/
theorem exists_normSq_sub_mul_lt (x : EisensteinQuaternion) {y : EisensteinQuaternion}
    (hy : y ≠ 0) : ∃ q : EisensteinQuaternion, (x - q * y).normSq < y.normSq := by
  have hy_pos : 0 < y.normSq := normSq_pos_iff.mpr hy
  obtain ⟨q, hq⟩ := exists_sub_intCast_mul_normSq_lt (x * star y) hy_pos
  refine ⟨q, ?_⟩
  have hmul : (x - q * y) * star y = x * star y - (y.normSq : EisensteinQuaternion) * q := by
    rw [sub_mul, mul_assoc, mul_star_self, intCast_mul_comm]
  have hnorm : (x - q * y).normSq * y.normSq < y.normSq ^ 2 := by
    calc (x - q * y).normSq * y.normSq
        = ((x - q * y) * star y).normSq := by rw [normSq_mul, normSq_star]
      _ < y.normSq ^ 2 := by rw [hmul]; exact hq
  nlinarith

private lemma exists_right_gcd_aux :
    ∀ n : ℕ, ∀ x y : EisensteinQuaternion, y.normSq.natAbs = n →
      ∃ d u v : EisensteinQuaternion, u * x + v * y = d ∧
        (∃ x', x = x' * d) ∧ ∃ y', y = y' * d := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn
    by_cases hy : y = 0
    · subst hy; exact ⟨x, 1, 0, by simp, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · obtain ⟨q, hq⟩ := exists_normSq_sub_mul_lt x hy; set r := x - q * y
      have hr_nn := normSq_nonneg r; have hy_nn := normSq_nonneg y
      obtain ⟨d, u, v, hbez, ⟨y', hy'⟩, ⟨r', hr'⟩⟩ := ih r.normSq.natAbs (by omega) y r rfl
      refine ⟨d, v, u - v * q, ?_, ⟨q * y' + r', ?_⟩, ⟨y', hy'⟩⟩
      · rw [sub_mul, mul_assoc, ← hbez]; ext <;> simp [r] <;> ring
      · have hxr : x = q * y + r := by simp [r]
        rw [hxr, hy', hr', add_mul, mul_assoc]

/-- Right greatest common divisors with left Bézout identities in `EisensteinQuaternion`: for all
`x, y : EisensteinQuaternion`, there exist `d, u, v` with `u * x + v * y = d` such that `d` divides
both `x` and `y` on the right. -/
theorem exists_right_gcd_bezout (x y : EisensteinQuaternion) :
    ∃ d u v : EisensteinQuaternion, u * x + v * y = d ∧
      (∃ x', x = x' * d) ∧ ∃ y', y = y' * d :=
  exists_right_gcd_aux y.normSq.natAbs x y rfl

end EisensteinQuaternion
