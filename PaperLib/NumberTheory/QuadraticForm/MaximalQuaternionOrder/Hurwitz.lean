module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity

/-!
# The Hurwitz Maximal Quaternion Order

This module develops the Hurwitz maximal quaternion order `HurwitzQuaternion` (`\mathcal{O}^{(2)}`)
in Hamilton's rational quaternion algebra `ℍ[ℚ]`: the free `ℤ`-lattice in basis `(1, i, j, ρ)` with
`ρ = (1 + i + j + k) / 2`, its associative `Ring` and `StarRing` structures, canonical injective
star-ring embedding `HurwitzQuaternion.toRatQuaternion : HurwitzQuaternion →+* ℍ[ℚ]`, integer
reduced norm `HurwitzQuaternion.normSq` with its completed-square identity and multiplicativity,
finite norm shells `HurwitzQuaternion.normShell` with the `24`-element unit shell
`(normShell 1).card = 24`, characterization of two-sided units, and right norm-Euclidean division.

## Main declarations

* `HurwitzQuaternion`: the Hurwitz maximal quaternion order `ℤ ⊕ ℤi ⊕ ℤj ⊕ ℤρ` in `ℍ[ℚ]`.
* `HurwitzQuaternion.instRing`, `HurwitzQuaternion.instStarRing`,
  `HurwitzQuaternion.toRatQuaternion`, `HurwitzQuaternion.toRatQuaternion_injective`,
  `HurwitzQuaternion.toRatQuaternion_star`: associative unital star-ring structure and canonical
  embedding into `ℍ[ℚ]`.
* `HurwitzQuaternion.normSq`, `HurwitzQuaternion.four_mul_normSq`,
  `HurwitzQuaternion.normSq_toRatQuaternion`, `HurwitzQuaternion.normSq_mul`: integer reduced norm,
  completed-square identity, compatibility with `Quaternion.normSq`, and multiplicativity.
* `HurwitzQuaternion.normShell`, `HurwitzQuaternion.card_normShell_one`,
  `HurwitzQuaternion.isUnit_iff_normSq_eq_one`, `HurwitzQuaternion.exists_normSq_sub_mul_lt`:
  finite norm shells, the `24`-element unit shell, unit criterion, and right norm-Euclidean
  division.

## References

* Ramazan Duran, Murat Guzeltepe, *An Algebraic Construction Technique for Codes over Hurwitz
  Integers*, arXiv:2206.14080 (2022) (source licensed under CC BY 4.0).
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

/-! ### The Hurwitz maximal quaternion order -/

/-- The Hurwitz maximal quaternion order `ℤ ⊕ ℤi ⊕ ℤj ⊕ ℤρ` (`ρ = (1 + i + j + k) / 2`) in `ℍ[ℚ]`,
represented by integer coordinates `(a, b, c, d)` corresponding to `a + b i + c j + d ρ`. -/
@[ext]
structure HurwitzQuaternion where
  /-- Scalar (`1`) coordinate. -/
  a : ℤ
  /-- Coordinate along `i`. -/
  b : ℤ
  /-- Coordinate along `j`. -/
  c : ℤ
  /-- Half-integer shift coordinate along `ρ = (1 + i + j + k) / 2`. -/
  d : ℤ
  deriving DecidableEq

namespace HurwitzQuaternion

/-- Coordinate equivalence between `HurwitzQuaternion` and `(ℤ × ℤ) × (ℤ × ℤ)`. -/
def equivProd : HurwitzQuaternion ≃ ((ℤ × ℤ) × (ℤ × ℤ)) where
  toFun x := ((x.a, x.b), (x.c, x.d))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `HurwitzQuaternion.equivProd` on a Hurwitz quaternion. -/
@[simp, grind =] theorem equivProd_apply (x : HurwitzQuaternion) :
    equivProd x = ((x.a, x.b), (x.c, x.d)) := rfl

/-- Evaluation of `HurwitzQuaternion.equivProd.symm` on a nested integer quadruple. -/
@[simp, grind =] theorem equivProd_symm_apply (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    equivProd.symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ := rfl

/-- Zero element `0 = ⟨0, 0, 0, 0⟩` of `HurwitzQuaternion`. -/
instance instZero : Zero HurwitzQuaternion := ⟨⟨0, 0, 0, 0⟩⟩

/-- Multiplicative identity `1 = ⟨1, 0, 0, 0⟩` of `HurwitzQuaternion`. -/
instance instOne : One HurwitzQuaternion := ⟨⟨1, 0, 0, 0⟩⟩

/-- Coordinatewise addition on `HurwitzQuaternion`. -/
instance instAdd : Add HurwitzQuaternion :=
  ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩

/-- Coordinatewise negation on `HurwitzQuaternion`. -/
instance instNeg : Neg HurwitzQuaternion := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c, -x.d⟩⟩

/-- Coordinatewise subtraction on `HurwitzQuaternion`. -/
instance instSub : Sub HurwitzQuaternion :=
  ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩

/-- Multiplication on `HurwitzQuaternion` induced by `i^2 = j^2 = -1` and
`ρ = (1 + i + j + k) / 2`. -/
instance instMul : Mul HurwitzQuaternion where
  mul x y :=
    ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d - x.b * y.c + x.c * y.b -
        x.b * y.d - x.d * y.c,
      x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c - x.b * y.c + x.c * y.b + x.d * y.b,
      x.a * y.c + x.c * y.a + x.d * y.b - x.b * y.d - x.b * y.c + x.c * y.b + x.c * y.d,
      x.a * y.d + x.d * y.a + x.d * y.d + 2 * x.b * y.c - 2 * x.c * y.b +
        x.b * y.d - x.c * y.d - x.d * y.b + x.d * y.c⟩

/-- Quaternion conjugation `star ⟨a, b, c, d⟩ = ⟨a + d, -b, -c, -d⟩` on `HurwitzQuaternion`. -/
instance instStar : Star HurwitzQuaternion := ⟨fun x ↦ ⟨x.a + x.d, -x.b, -x.c, -x.d⟩⟩

/-- Scalar coordinate `a` of `0 : HurwitzQuaternion`. -/
@[simp, grind =] theorem a_zero : (0 : HurwitzQuaternion).a = 0 := rfl

/-- `i`-coordinate `b` of `0 : HurwitzQuaternion`. -/
@[simp, grind =] theorem b_zero : (0 : HurwitzQuaternion).b = 0 := rfl

/-- `j`-coordinate `c` of `0 : HurwitzQuaternion`. -/
@[simp, grind =] theorem c_zero : (0 : HurwitzQuaternion).c = 0 := rfl

/-- `ρ`-coordinate `d` of `0 : HurwitzQuaternion`. -/
@[simp, grind =] theorem d_zero : (0 : HurwitzQuaternion).d = 0 := rfl

/-- Scalar coordinate `a` of `1 : HurwitzQuaternion`. -/
@[simp, grind =] theorem a_one : (1 : HurwitzQuaternion).a = 1 := rfl

/-- `i`-coordinate `b` of `1 : HurwitzQuaternion`. -/
@[simp, grind =] theorem b_one : (1 : HurwitzQuaternion).b = 0 := rfl

/-- `j`-coordinate `c` of `1 : HurwitzQuaternion`. -/
@[simp, grind =] theorem c_one : (1 : HurwitzQuaternion).c = 0 := rfl

/-- `ρ`-coordinate `d` of `1 : HurwitzQuaternion`. -/
@[simp, grind =] theorem d_one : (1 : HurwitzQuaternion).d = 0 := rfl

/-- Scalar coordinate `a` of `x + y`. -/
@[simp, grind =] theorem a_add (x y : HurwitzQuaternion) : (x + y).a = x.a + y.a := rfl

/-- `i`-coordinate `b` of `x + y`. -/
@[simp, grind =] theorem b_add (x y : HurwitzQuaternion) : (x + y).b = x.b + y.b := rfl

/-- `j`-coordinate `c` of `x + y`. -/
@[simp, grind =] theorem c_add (x y : HurwitzQuaternion) : (x + y).c = x.c + y.c := rfl

/-- `ρ`-coordinate `d` of `x + y`. -/
@[simp, grind =] theorem d_add (x y : HurwitzQuaternion) : (x + y).d = x.d + y.d := rfl

/-- Scalar coordinate `a` of `-x`. -/
@[simp, grind =] theorem a_neg (x : HurwitzQuaternion) : (-x).a = -x.a := rfl

/-- `i`-coordinate `b` of `-x`. -/
@[simp, grind =] theorem b_neg (x : HurwitzQuaternion) : (-x).b = -x.b := rfl

/-- `j`-coordinate `c` of `-x`. -/
@[simp, grind =] theorem c_neg (x : HurwitzQuaternion) : (-x).c = -x.c := rfl

/-- `ρ`-coordinate `d` of `-x`. -/
@[simp, grind =] theorem d_neg (x : HurwitzQuaternion) : (-x).d = -x.d := rfl

/-- Scalar coordinate `a` of `x - y`. -/
@[simp, grind =] theorem a_sub (x y : HurwitzQuaternion) : (x - y).a = x.a - y.a := rfl

/-- `i`-coordinate `b` of `x - y`. -/
@[simp, grind =] theorem b_sub (x y : HurwitzQuaternion) : (x - y).b = x.b - y.b := rfl

/-- `j`-coordinate `c` of `x - y`. -/
@[simp, grind =] theorem c_sub (x y : HurwitzQuaternion) : (x - y).c = x.c - y.c := rfl

/-- `ρ`-coordinate `d` of `x - y`. -/
@[simp, grind =] theorem d_sub (x y : HurwitzQuaternion) : (x - y).d = x.d - y.d := rfl

/-- Scalar coordinate `a` of `star x`. -/
@[simp, grind =] theorem a_star (x : HurwitzQuaternion) : (star x).a = x.a + x.d := rfl

/-- `i`-coordinate `b` of `star x`. -/
@[simp, grind =] theorem b_star (x : HurwitzQuaternion) : (star x).b = -x.b := rfl

/-- `j`-coordinate `c` of `star x`. -/
@[simp, grind =] theorem c_star (x : HurwitzQuaternion) : (star x).c = -x.c := rfl

/-- `ρ`-coordinate `d` of `star x`. -/
@[simp, grind =] theorem d_star (x : HurwitzQuaternion) : (star x).d = -x.d := rfl

/-- Scalar coordinate `a` of the Hurwitz product `x * y`. -/
@[simp, grind =] theorem a_mul (x y : HurwitzQuaternion) :
    (x * y).a = x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d - x.b * y.c + x.c * y.b -
      x.b * y.d - x.d * y.c := rfl

/-- `i`-coordinate `b` of the Hurwitz product `x * y`. -/
@[simp, grind =] theorem b_mul (x y : HurwitzQuaternion) :
    (x * y).b = x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c - x.b * y.c + x.c * y.b +
      x.d * y.b := rfl

/-- `j`-coordinate `c` of the Hurwitz product `x * y`. -/
@[simp, grind =] theorem c_mul (x y : HurwitzQuaternion) :
    (x * y).c = x.a * y.c + x.c * y.a + x.d * y.b - x.b * y.d - x.b * y.c + x.c * y.b +
      x.c * y.d := rfl

/-- `ρ`-coordinate `d` of the Hurwitz product `x * y`. -/
@[simp, grind =] theorem d_mul (x y : HurwitzQuaternion) :
    (x * y).d = x.a * y.d + x.d * y.a + x.d * y.d + 2 * x.b * y.c - 2 * x.c * y.b +
      x.b * y.d - x.c * y.d - x.d * y.b + x.d * y.c := rfl

/-- Associative unital ring structure on `HurwitzQuaternion`. -/
instance instRing : Ring HurwitzQuaternion where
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

/-- `HurwitzQuaternion` has distinct `0` and `1`. -/
instance instNontrivial : Nontrivial HurwitzQuaternion :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg a h)⟩⟩

/-- Scalar coordinate `a` of an integer cast `(m : HurwitzQuaternion)`. -/
@[simp, grind =] theorem a_intCast (m : ℤ) : (m : HurwitzQuaternion).a = m := by
  induction m using Int.induction_on <;> simp_all

/-- `i`-coordinate `b` of an integer cast `(m : HurwitzQuaternion)`. -/
@[simp, grind =] theorem b_intCast (m : ℤ) : (m : HurwitzQuaternion).b = 0 := by
  induction m using Int.induction_on <;> simp_all

/-- `j`-coordinate `c` of an integer cast `(m : HurwitzQuaternion)`. -/
@[simp, grind =] theorem c_intCast (m : ℤ) : (m : HurwitzQuaternion).c = 0 := by
  induction m using Int.induction_on <;> simp_all

/-- `ρ`-coordinate `d` of an integer cast `(m : HurwitzQuaternion)`. -/
@[simp, grind =] theorem d_intCast (m : ℤ) : (m : HurwitzQuaternion).d = 0 := by
  induction m using Int.induction_on <;> simp_all

/-- Star-ring structure on `HurwitzQuaternion` given by quaternion conjugation. -/
instance instStarRing : StarRing HurwitzQuaternion where
  star_involutive x := by ext <;> simp
  star_mul x y := by ext <;> simp <;> ring
  star_add x y := by ext <;> simp <;> ring

/-- Canonical ring embedding `HurwitzQuaternion →+* ℍ[ℚ]` sending `(a, b, c, d)` to
`a + b i + c j + d (1 + i + j + k) / 2`. -/
noncomputable def toRatQuaternion : HurwitzQuaternion →+* ℍ[ℚ] where
  toFun x := ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

/-- Defining formula for `HurwitzQuaternion.toRatQuaternion`. -/
theorem toRatQuaternion_def (x : HurwitzQuaternion) :
    toRatQuaternion x = ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2⟩ := rfl

/-- Real coordinate of `toRatQuaternion x`. -/
@[simp, grind =] theorem re_toRatQuaternion (x : HurwitzQuaternion) :
    (toRatQuaternion x).re = x.a + x.d / 2 := rfl

/-- `i`-coordinate of `toRatQuaternion x`. -/
@[simp, grind =] theorem imI_toRatQuaternion (x : HurwitzQuaternion) :
    (toRatQuaternion x).imI = x.b + x.d / 2 := rfl

/-- `j`-coordinate of `toRatQuaternion x`. -/
@[simp, grind =] theorem imJ_toRatQuaternion (x : HurwitzQuaternion) :
    (toRatQuaternion x).imJ = x.c + x.d / 2 := rfl

/-- `k`-coordinate of `toRatQuaternion x`. -/
@[simp, grind =] theorem imK_toRatQuaternion (x : HurwitzQuaternion) :
    (toRatQuaternion x).imK = x.d / 2 := rfl

/-- `HurwitzQuaternion.toRatQuaternion` is injective. -/
theorem toRatQuaternion_injective : Function.Injective toRatQuaternion := by
  intro x y h
  have hd := congrArg QuaternionAlgebra.imK h; have ha := congrArg QuaternionAlgebra.re h
  have hb := congrArg QuaternionAlgebra.imI h; have hc := congrArg QuaternionAlgebra.imJ h
  simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion,
    imK_toRatQuaternion] at ha hb hc hd
  ext <;> exact Int.cast_injective (α := ℚ) (by linarith)

/-- `HurwitzQuaternion.toRatQuaternion` commutes with `star`. -/
@[simp, grind =] theorem toRatQuaternion_star (x : HurwitzQuaternion) :
    toRatQuaternion (star x) = star (toRatQuaternion x) := by ext <;> simp <;> ring

/-- Integer reduced norm `a^2 + b^2 + c^2 + d^2 + a d + b d + c d` on `HurwitzQuaternion`. -/
def normSq (x : HurwitzQuaternion) : ℤ :=
  x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 + x.a * x.d + x.b * x.d + x.c * x.d

/-- Defining formula for `HurwitzQuaternion.normSq`. -/
theorem normSq_def (x : HurwitzQuaternion) :
    x.normSq = x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 + x.a * x.d + x.b * x.d + x.c * x.d := rfl

/-- The reduced norm of `0 : HurwitzQuaternion` is `0`. -/
@[simp, grind =] theorem normSq_zero : (0 : HurwitzQuaternion).normSq = 0 := rfl

/-- The reduced norm of `1 : HurwitzQuaternion` is `1`. -/
@[simp, grind =] theorem normSq_one : (1 : HurwitzQuaternion).normSq = 1 := rfl

/-- Negation preserves the reduced norm on `HurwitzQuaternion`. -/
@[simp, grind =] theorem normSq_neg (x : HurwitzQuaternion) : (-x).normSq = x.normSq := by
  simp [normSq_def]

/-- Conjugation preserves the reduced norm on `HurwitzQuaternion`. -/
@[simp, grind =] theorem normSq_star (x : HurwitzQuaternion) : (star x).normSq = x.normSq := by
  simp [normSq_def]; ring

/-- The reduced norm of an integer cast `m : HurwitzQuaternion` is `m ^ 2`. -/
@[simp, grind =] theorem normSq_intCast (m : ℤ) : (m : HurwitzQuaternion).normSq = m ^ 2 := by
  simp [normSq_def]

/-- Completed-square formula `4 * x.normSq = (2a + d)^2 + (2b + d)^2 + (2c + d)^2 + d^2`. -/
theorem four_mul_normSq (x : HurwitzQuaternion) :
    4 * x.normSq = (2 * x.a + x.d) ^ 2 + (2 * x.b + x.d) ^ 2 + (2 * x.c + x.d) ^ 2 + x.d ^ 2 := by
  rw [normSq_def]; ring

/-- The reduced norm on `HurwitzQuaternion` is nonnegative. -/
theorem normSq_nonneg (x : HurwitzQuaternion) : 0 ≤ x.normSq := by
  have h4 := four_mul_normSq x
  have : 0 ≤ (2 * x.a + x.d) ^ 2 + (2 * x.b + x.d) ^ 2 + (2 * x.c + x.d) ^ 2 + x.d ^ 2 := by
    positivity
  omega

/-- A Hurwitz quaternion has reduced norm `0` if and only if it is `0`. -/
@[simp, grind =] theorem normSq_eq_zero_iff {x : HurwitzQuaternion} : x.normSq = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h4 := four_mul_normSq x; rw [h] at h4
  have nna := sq_nonneg (2 * x.a + x.d); have nnb := sq_nonneg (2 * x.b + x.d)
  have nnc := sq_nonneg (2 * x.c + x.d); have nnd := sq_nonneg x.d
  have hd0 : x.d = 0 := sq_eq_zero_iff.mp (by omega)
  have ha0 : 2 * x.a + x.d = 0 := sq_eq_zero_iff.mp (by omega)
  have hb0 : 2 * x.b + x.d = 0 := sq_eq_zero_iff.mp (by omega)
  have hc0 : 2 * x.c + x.d = 0 := sq_eq_zero_iff.mp (by omega)
  ext <;> dsimp <;> omega

/-- A Hurwitz quaternion has strictly positive reduced norm if and only if it is nonzero. -/
theorem normSq_pos_iff {x : HurwitzQuaternion} : 0 < x.normSq ↔ x ≠ 0 := by
  rw [← not_iff_not, not_not, ← normSq_eq_zero_iff]; have := normSq_nonneg x; omega

/-- Compatibility of `HurwitzQuaternion.normSq` with `Quaternion.normSq` under `toRatQuaternion`. -/
@[simp, grind =] theorem normSq_toRatQuaternion (x : HurwitzQuaternion) :
    (toRatQuaternion x).normSq = (x.normSq : ℚ) := by
  rw [Quaternion.normSq_def', normSq_def]
  simp only [re_toRatQuaternion, imI_toRatQuaternion, imJ_toRatQuaternion, imK_toRatQuaternion]
  push_cast; ring

/-- Right conjugate-product identity `x * star x = (x.normSq : HurwitzQuaternion)`. -/
theorem mul_star_self (x : HurwitzQuaternion) :
    x * star x = (x.normSq : HurwitzQuaternion) := by
  ext <;> simp only [a_mul, b_mul, c_mul, d_mul, a_star, b_star, c_star, d_star,
    a_intCast, b_intCast, c_intCast, d_intCast, normSq_def] <;> ring

/-- Left conjugate-product identity `star x * x = (x.normSq : HurwitzQuaternion)`. -/
theorem star_mul_self (x : HurwitzQuaternion) :
    star x * x = (x.normSq : HurwitzQuaternion) := by
  ext <;> simp only [a_mul, b_mul, c_mul, d_mul, a_star, b_star, c_star, d_star,
    a_intCast, b_intCast, c_intCast, d_intCast, normSq_def] <;> ring

/-- Multiplicativity of the reduced norm on `HurwitzQuaternion`. -/
@[simp, grind =] theorem normSq_mul (x y : HurwitzQuaternion) :
    (x * y).normSq = x.normSq * y.normSq :=
  Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, ← normSq_toRatQuaternion, map_mul, map_mul,
      normSq_toRatQuaternion, normSq_toRatQuaternion])

/-- The finite shell `{x : HurwitzQuaternion | x.normSq = n}` of Hurwitz quaternions of reduced
norm `n`. -/
def normShell (n : ℕ) : Finset HurwitzQuaternion :=
  let S := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).map equivProd.symm.toEmbedding).filter fun x ↦ x.normSq = (n : ℤ)

/-- Defining formula for `HurwitzQuaternion.normShell`. -/
theorem normShell_def (n : ℕ) :
    normShell n =
      (let S := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
      (((S ×ˢ S) ×ˢ (S ×ˢ S)).map equivProd.symm.toEmbedding).filter
        fun x ↦ x.normSq = (n : ℤ)) := rfl

/-- Membership in `HurwitzQuaternion.normShell n` is equivalent to `x.normSq = n`. -/
@[simp, grind =] theorem mem_normShell_iff {n : ℕ} {x : HurwitzQuaternion} :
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
  have nna := sq_nonneg (2 * x.a + x.d); have nnb := sq_nonneg (2 * x.b + x.d)
  have nnc := sq_nonneg (2 * x.c + x.d); have nnd := sq_nonneg x.d
  obtain ⟨hd1, hd2⟩ := abs_le_of_sq_le_sq' (a := x.d) (by omega) hB
  obtain ⟨ha1, ha2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.a + x.d) (by omega) hB
  obtain ⟨hb1, hb2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.b + x.d) (by omega) hB
  obtain ⟨hc1, hc2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.c + x.d) (by omega) hB
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩

private def unitCandidates : Finset HurwitzQuaternion :=
  let S : Finset ℤ := {-1, 0, 1}
  insert ⟨-1, -1, -1, 2⟩ <| insert ⟨1, 1, 1, -2⟩ <|
    ((S ×ˢ S) ×ˢ (S ×ˢ S)).map equivProd.symm.toEmbedding

/-- The Hurwitz unit shell `normShell 1` has cardinality `24`. -/
@[simp, grind =] theorem card_normShell_one : (normShell 1).card = 24 := by
  have heq : normShell 1 = unitCandidates.filter (fun x ↦ x.normSq = 1) := by
    ext x; rw [mem_normShell_iff, Finset.mem_filter]
    refine ⟨fun h1 ↦ ⟨?_, h1⟩, fun ⟨_, h1⟩ ↦ h1⟩
    have h4 : (2 * x.a + x.d) ^ 2 + (2 * x.b + x.d) ^ 2 + (2 * x.c + x.d) ^ 2 + x.d ^ 2 = 4 := by
      have h := (four_mul_normSq x).symm; rw [h1] at h; simpa using h
    have nna := sq_nonneg (2 * x.a + x.d); have nnb := sq_nonneg (2 * x.b + x.d)
    have nnc := sq_nonneg (2 * x.c + x.d); have nnd := sq_nonneg x.d
    obtain ⟨hd1, hd2⟩ := abs_le_of_sq_le_sq' (a := x.d) (b := 2) (by omega) (by decide)
    obtain ⟨ha1, ha2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.a + x.d) (b := 2) (by omega) (by decide)
    obtain ⟨hb1, hb2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.b + x.d) (b := 2) (by omega) (by decide)
    obtain ⟨hc1, hc2⟩ := abs_le_of_sq_le_sq' (a := 2 * x.c + x.d) (b := 2) (by omega) (by decide)
    rw [unitCandidates, Finset.mem_insert, Finset.mem_insert]
    by_cases hd_eq2 : x.d = 2
    · left
      have ha0 : 2 * x.a + 2 = 0 := sq_eq_zero_iff.mp (by rw [hd_eq2] at h4 nna nnb nnc; omega)
      have hb0 : 2 * x.b + 2 = 0 := sq_eq_zero_iff.mp (by rw [hd_eq2] at h4 nna nnb nnc; omega)
      have hc0 : 2 * x.c + 2 = 0 := sq_eq_zero_iff.mp (by rw [hd_eq2] at h4 nna nnb nnc; omega)
      ext <;> dsimp <;> omega
    · right
      by_cases hd_eq_neg2 : x.d = -2
      · left
        have ha0 : 2 * x.a + -2 = 0 := sq_eq_zero_iff.mp
          (by rw [hd_eq_neg2] at h4 nna nnb nnc; omega)
        have hb0 : 2 * x.b + -2 = 0 := sq_eq_zero_iff.mp
          (by rw [hd_eq_neg2] at h4 nna nnb nnc; omega)
        have hc0 : 2 * x.c + -2 = 0 := sq_eq_zero_iff.mp
          (by rw [hd_eq_neg2] at h4 nna nnb nnc; omega)
        ext <;> dsimp <;> omega
      · right; rw [Finset.mem_map]
        have hx1 : -1 ≤ x.a ∧ x.a ≤ 1 := ⟨by omega, by omega⟩
        have hx2 : -1 ≤ x.b ∧ x.b ≤ 1 := ⟨by omega, by omega⟩
        have hx3 : -1 ≤ x.c ∧ x.c ≤ 1 := ⟨by omega, by omega⟩
        have hx4 : -1 ≤ x.d ∧ x.d ≤ 1 := ⟨by omega, by omega⟩
        have hmem {z : ℤ} (hz : -1 ≤ z ∧ z ≤ 1) : z ∈ ({-1, 0, 1} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        exact ⟨((x.a, x.b), (x.c, x.d)), Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hmem hx1, hmem hx2⟩,
           Finset.mem_product.mpr ⟨hmem hx3, hmem hx4⟩⟩, rfl⟩
  rw [heq]; decide

/-- An element of `HurwitzQuaternion` is a two-sided unit if and only if its reduced norm is `1`. -/
theorem isUnit_iff_normSq_eq_one (x : HurwitzQuaternion) : IsUnit x ↔ x.normSq = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ isUnit_iff_exists.mpr
    ⟨star x, by rw [mul_star_self, hx, Int.cast_one], by rw [star_mul_self, hx, Int.cast_one]⟩⟩
  subst hu
  have hmul : (u : HurwitzQuaternion).normSq * (↑u⁻¹ : HurwitzQuaternion).normSq = 1 := by
    rw [← normSq_mul, u.mul_inv, normSq_one]
  have hnn := normSq_nonneg (u : HurwitzQuaternion)
  have hunit : IsUnit (u : HurwitzQuaternion).normSq := .of_mul_eq_one _ hmul
  rw [Int.isUnit_iff] at hunit; omega

private lemma exists_sub_intCast_mul_normSq_lt (z : HurwitzQuaternion) {m : ℤ} (hm : 0 < m) :
    ∃ q : HurwitzQuaternion, (z - (m : HurwitzQuaternion) * q).normSq < m ^ 2 := by
  obtain ⟨qd, hqd⟩ := exists_int_round_div (x := z.d) hm; set d' := z.d - m * qd
  obtain ⟨qa, hqa⟩ := exists_int_round_two_mul (u := 2 * z.a + d') hm
  obtain ⟨qb, hqb⟩ := exists_int_round_two_mul (u := 2 * z.b + d') hm
  obtain ⟨qc, hqc⟩ := exists_int_round_two_mul (u := 2 * z.c + d') hm
  set w := z - (m : HurwitzQuaternion) * ⟨qa, qb, qc, qd⟩
  refine ⟨⟨qa, qb, qc, qd⟩, ?_⟩
  have hw : w = ⟨z.a - m * qa, z.b - m * qb, z.c - m * qc, d'⟩ := by ext <;> simp [w, d']
  have h4 := four_mul_normSq w
  have ha : 2 * w.a + w.d = 2 * z.a + d' - 2 * m * qa := by rw [hw]; dsimp; ring
  have hb : 2 * w.b + w.d = 2 * z.b + d' - 2 * m * qb := by rw [hw]; dsimp; ring
  have hc : 2 * w.c + w.d = 2 * z.c + d' - 2 * m * qc := by rw [hw]; dsimp; ring
  have hwd : w.d = d' := by rw [hw]
  have hd : (2 * d') ^ 2 = 4 * d' ^ 2 := by ring
  rw [ha, hb, hc, hwd] at h4; nlinarith

/-- Right norm-Euclidean division in `HurwitzQuaternion`: for every `x` and `y ≠ 0`, there exists
`q` with `(x - q * y).normSq < y.normSq`. -/
theorem exists_normSq_sub_mul_lt (x : HurwitzQuaternion) {y : HurwitzQuaternion} (hy : y ≠ 0) :
    ∃ q : HurwitzQuaternion, (x - q * y).normSq < y.normSq := by
  have hy_pos : 0 < y.normSq := normSq_pos_iff.mpr hy
  obtain ⟨q, hq⟩ := exists_sub_intCast_mul_normSq_lt (x * star y) hy_pos
  refine ⟨q, ?_⟩
  have hmul : (x - q * y) * star y = x * star y - (y.normSq : HurwitzQuaternion) * q := by
    rw [sub_mul, mul_assoc, mul_star_self]; ext <;> simp <;> ring
  have hnorm : (x - q * y).normSq * y.normSq < y.normSq ^ 2 := by
    calc (x - q * y).normSq * y.normSq
        = ((x - q * y) * star y).normSq := by rw [normSq_mul, normSq_star]
      _ < y.normSq ^ 2 := by rw [hmul]; exact hq
  nlinarith

end HurwitzQuaternion
