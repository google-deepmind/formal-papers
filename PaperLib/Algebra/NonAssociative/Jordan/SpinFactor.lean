module

public import PaperLib.Algebra.NonAssociative.Jordan.Peirce
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.LinearCombination

/-!
# Quadratic Spin Factors and Concrete Plane Witnesses

For a module `V` over a commutative ring `R` equipped with a symmetric `R`-bilinear form `B`,
`PaperLib.CommJordan.SpinFactor B` ($R \oplus V$) is a unital commutative Jordan `R`-algebra
(without assuming `2` is invertible), with canonical involution
`PaperLib.CommJordan.SpinFactor.conj`, quadratic norm `PaperLib.CommJordan.SpinFactor.norm`,
Jordan invertibility governed by $x.\mathrm{scalar}^2 - B(u, u) \in R^\times$, nonassociativity and
simplicity over fields when `B` is left-separating and $\dim V \ge 2$, and concrete witnesses on
$R \times R$ via `PaperLib.CommJordan.dotBilin`.

## Main declarations

- `PaperLib.CommJordan.SpinFactor`, `PaperLib.CommJordan.SpinFactor.mul_self`,
  `PaperLib.CommJordan.SpinFactor.conj`, `PaperLib.CommJordan.SpinFactor.norm`,
  `PaperLib.CommJordan.SpinFactor.instStarRing`,
  `PaperLib.CommJordan.SpinFactor.instTrivialStar`
- `PaperLib.CommJordan.SpinFactor.quadOp_apply`, `PaperLib.CommJordan.SpinFactor.norm_quadOp`,
  `PaperLib.CommJordan.SpinFactor.isJordanInverse_iff_eq`,
  `PaperLib.CommJordan.SpinFactor.isJordanInvertible_iff`,
  `PaperLib.CommJordan.SpinFactor.existsUnique_isJordanInverse_of_isUnit`,
  `PaperLib.CommJordan.SpinFactor.isJordanInverse_unique`
- `PaperLib.CommJordan.SpinFactor.exists_mul_assoc_ne`,
  `PaperLib.CommJordan.SpinFactor.ideal_eq_top_of_ne_bot`
- `PaperLib.CommJordan.dotBilin`, `PaperLib.CommJordan.exists_mul_assoc_ne_spinFactor_dotBilin`,
  `PaperLib.CommJordan.exists_ne_zero_not_isJordanInvertible_spinFactor_dotBilin`,
  `PaperLib.CommJordan.ideal_eq_top_spinFactor_dotBilin`,
  `PaperLib.CommJordan.exists_idempotent_nontrivial_peirce_spinFactor_dotBilin`

## References

* Per Bäck, Patrik Lundström, Johan Öinert, Johan Richter, *Ore extensions of abelian groups
  with operators*, arXiv:2410.16761 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CommJordan

open _root_.CommJordan

/-! ### 1. Quadratic spin factors, Jordan invertibility, and simplicity -/

/-- The quadratic spin factor $\mathrm{Spin}(V, B) = R \oplus V$ associated to an `R`-bilinear
form `B : LinearMap.BilinForm R V`, consisting of a scalar part `scalar : R` and a vector part
`vec : V`. -/
@[ext]
structure SpinFactor {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) where
  /-- The scalar component in `R`. -/
  scalar : R
  /-- The vector component in `V`. -/
  vec : V

namespace SpinFactor

section RingAndModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {B : LinearMap.BilinForm R V}

/-- Zero element $(0, 0)$ of `SpinFactor B`. -/
instance instZero : Zero (SpinFactor B) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity $(1, 0)$ of `SpinFactor B`. -/
instance instOne : One (SpinFactor B) := ⟨⟨1, 0⟩⟩

/-- Componentwise addition on `SpinFactor B`. -/
instance instAdd : Add (SpinFactor B) := ⟨fun x y ↦ ⟨x.scalar + y.scalar, x.vec + y.vec⟩⟩

/-- Componentwise negation on `SpinFactor B`. -/
instance instNeg : Neg (SpinFactor B) := ⟨fun x ↦ ⟨-x.scalar, -x.vec⟩⟩

/-- Componentwise subtraction on `SpinFactor B`. -/
instance instSub : Sub (SpinFactor B) := ⟨fun x y ↦ ⟨x.scalar - y.scalar, x.vec - y.vec⟩⟩

/-- Componentwise scalar multiplication by a monoid `S` acting on `R` and `V`. -/
instance instSMul {S : Type*} [SMul S R] [SMul S V] : SMul S (SpinFactor B) :=
  ⟨fun s x ↦ ⟨s • x.scalar, s • x.vec⟩⟩

/-- Spin-factor multiplication $(\alpha, u) \circ (\beta, v) = (\alpha\beta + B(u, v),
\alpha v + \beta u)$. -/
instance instMul : Mul (SpinFactor B) :=
  ⟨fun x y ↦ ⟨x.scalar * y.scalar + B x.vec y.vec, x.scalar • y.vec + y.scalar • x.vec⟩⟩

/-- Natural-number cast $(n, 0)$ in `SpinFactor B`. -/
instance instNatCast : NatCast (SpinFactor B) := ⟨fun n ↦ ⟨n, 0⟩⟩

/-- Integer cast $(z, 0)$ in `SpinFactor B`. -/
instance instIntCast : IntCast (SpinFactor B) := ⟨fun z ↦ ⟨z, 0⟩⟩

/-- The scalar component of `0 : SpinFactor B` is `0`. -/
@[simp, grind =] theorem zero_scalar : (0 : SpinFactor B).scalar = 0 := by rfl

/-- The vector component of `0 : SpinFactor B` is `0`. -/
@[simp, grind =] theorem zero_vec : (0 : SpinFactor B).vec = 0 := by rfl

/-- The scalar component of `1 : SpinFactor B` is `1`. -/
@[simp, grind =] theorem one_scalar : (1 : SpinFactor B).scalar = 1 := by rfl

/-- The vector component of `1 : SpinFactor B` is `0`. -/
@[simp, grind =] theorem one_vec : (1 : SpinFactor B).vec = 0 := by rfl

/-- The scalar component of a sum in `SpinFactor B`. -/
@[simp, grind =] theorem add_scalar (x y : SpinFactor B) :
    (x + y).scalar = x.scalar + y.scalar := by rfl

/-- The vector component of a sum in `SpinFactor B`. -/
@[simp, grind =] theorem add_vec (x y : SpinFactor B) : (x + y).vec = x.vec + y.vec := by rfl

/-- The scalar component of a negation in `SpinFactor B`. -/
@[simp, grind =] theorem neg_scalar (x : SpinFactor B) : (-x).scalar = -x.scalar := by rfl

/-- The vector component of a negation in `SpinFactor B`. -/
@[simp, grind =] theorem neg_vec (x : SpinFactor B) : (-x).vec = -x.vec := by rfl

/-- The scalar component of a difference in `SpinFactor B`. -/
@[simp, grind =] theorem sub_scalar (x y : SpinFactor B) :
    (x - y).scalar = x.scalar - y.scalar := by rfl

/-- The vector component of a difference in `SpinFactor B`. -/
@[simp, grind =] theorem sub_vec (x y : SpinFactor B) : (x - y).vec = x.vec - y.vec := by rfl

/-- The scalar component of a scalar multiple in `SpinFactor B`. -/
@[simp, grind =] theorem smul_scalar {S : Type*} [SMul S R] [SMul S V] (s : S) (x : SpinFactor B) :
    (s • x).scalar = s • x.scalar := by rfl

/-- The vector component of a scalar multiple in `SpinFactor B`. -/
@[simp, grind =] theorem smul_vec {S : Type*} [SMul S R] [SMul S V] (s : S) (x : SpinFactor B) :
    (s • x).vec = s • x.vec := by rfl

/-- The scalar component of a product in `SpinFactor B`. -/
@[simp, grind =] theorem mul_scalar (x y : SpinFactor B) :
    (x * y).scalar = x.scalar * y.scalar + B x.vec y.vec := by rfl

/-- The vector component of a product in `SpinFactor B`. -/
@[simp, grind =] theorem mul_vec (x y : SpinFactor B) :
    (x * y).vec = x.scalar • y.vec + y.scalar • x.vec := by rfl

/-- The scalar component of a natural-number cast in `SpinFactor B`. -/
@[simp, grind =] theorem natCast_scalar (n : ℕ) : (n : SpinFactor B).scalar = n := by rfl

/-- The vector component of a natural-number cast in `SpinFactor B` is `0`. -/
@[simp, grind =] theorem natCast_vec (n : ℕ) : (n : SpinFactor B).vec = 0 := by rfl

/-- The scalar component of an integer cast in `SpinFactor B`. -/
@[simp, grind =] theorem intCast_scalar (z : ℤ) : (z : SpinFactor B).scalar = z := by rfl

/-- The vector component of an integer cast in `SpinFactor B` is `0`. -/
@[simp, grind =] theorem intCast_vec (z : ℤ) : (z : SpinFactor B).vec = 0 := by rfl

/-- Additive abelian group structure on `SpinFactor B`. -/
instance instAddCommGroup : AddCommGroup (SpinFactor B) where
  add_assoc x y z := SpinFactor.ext (add_assoc x.scalar y.scalar z.scalar)
    (add_assoc x.vec y.vec z.vec)
  zero_add x := SpinFactor.ext (zero_add x.scalar) (zero_add x.vec)
  add_zero x := SpinFactor.ext (add_zero x.scalar) (add_zero x.vec)
  nsmul := (· • ·)
  nsmul_zero x := SpinFactor.ext (zero_nsmul x.scalar) (zero_nsmul x.vec)
  nsmul_succ n x := SpinFactor.ext (succ_nsmul x.scalar n) (succ_nsmul x.vec n)
  zsmul := (· • ·)
  zsmul_zero' x := SpinFactor.ext (SubNegMonoid.zsmul_zero' x.scalar)
    (SubNegMonoid.zsmul_zero' x.vec)
  zsmul_succ' n x := SpinFactor.ext (SubNegMonoid.zsmul_succ' n x.scalar)
    (SubNegMonoid.zsmul_succ' n x.vec)
  zsmul_neg' n x := SpinFactor.ext (SubNegMonoid.zsmul_neg' n x.scalar)
    (SubNegMonoid.zsmul_neg' n x.vec)
  neg_add_cancel x := SpinFactor.ext (neg_add_cancel x.scalar) (neg_add_cancel x.vec)
  add_comm x y := SpinFactor.ext (add_comm x.scalar y.scalar) (add_comm x.vec y.vec)
  sub_eq_add_neg x y := SpinFactor.ext (sub_eq_add_neg x.scalar y.scalar)
    (sub_eq_add_neg x.vec y.vec)

/-- Unital nonassociative ring structure on `SpinFactor B`. -/
instance instNonAssocRing : NonAssocRing (SpinFactor B) where
  left_distrib x y z := by
    refine SpinFactor.ext ?_ ?_
    · simp only [mul_scalar, add_scalar, add_vec, map_add]; ring
    · simp only [mul_vec, add_scalar, add_vec]; module
  right_distrib x y z := by
    refine SpinFactor.ext ?_ ?_
    · simp only [mul_scalar, add_scalar, add_vec, map_add, LinearMap.add_apply]; ring
    · simp only [mul_vec, add_scalar, add_vec]; module
  zero_mul x := by refine SpinFactor.ext ?_ ?_ <;> simp
  mul_zero x := by refine SpinFactor.ext ?_ ?_ <;> simp
  one_mul x := by refine SpinFactor.ext ?_ ?_ <;> simp
  mul_one x := by refine SpinFactor.ext ?_ ?_ <;> simp
  natCast_zero := SpinFactor.ext Nat.cast_zero rfl
  natCast_succ n := SpinFactor.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := SpinFactor.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := SpinFactor.ext (Int.cast_negSucc n) neg_zero.symm

/-- `R`-module structure on `SpinFactor B`. -/
instance instModule : Module R (SpinFactor B) where
  one_smul x := SpinFactor.ext (one_smul R x.scalar) (one_smul R x.vec)
  mul_smul r s x := SpinFactor.ext (mul_smul r s x.scalar) (mul_smul r s x.vec)
  smul_zero r := SpinFactor.ext (smul_zero r) (smul_zero r)
  smul_add r x y := SpinFactor.ext (smul_add r x.scalar y.scalar) (smul_add r x.vec y.vec)
  add_smul r s x := SpinFactor.ext (add_smul r s x.scalar) (add_smul r s x.vec)
  zero_smul x := SpinFactor.ext (zero_smul R x.scalar) (zero_smul R x.vec)

/-- `R`-scalar multiplication commutes with multiplication in `SpinFactor B`. -/
instance instSMulCommClass : SMulCommClass R (SpinFactor B) (SpinFactor B) where
  smul_comm r x y := by
    refine SpinFactor.ext ?_ ?_
    · simp only [smul_eq_mul, smul_scalar, mul_scalar, smul_vec, map_smul]; ring
    · simp only [smul_eq_mul, smul_vec, mul_vec, smul_scalar]; module

/-- `R`-scalar multiplication forms a scalar tower with multiplication in `SpinFactor B`. -/
instance instIsScalarTower : IsScalarTower R (SpinFactor B) (SpinFactor B) where
  smul_assoc r x y := by
    refine SpinFactor.ext ?_ ?_
    · simp only [smul_eq_mul, smul_scalar, mul_scalar, smul_vec, map_smul, LinearMap.smul_apply]
      ring
    · simp only [smul_eq_mul, smul_vec, mul_vec, smul_scalar]; module

/-- When `R` is nontrivial, `SpinFactor B` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SpinFactor B) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg scalar h)⟩⟩

/-- Rank-two quadratic equation $x \circ x = 2 \alpha x - (\alpha^2 - B(u, u)) 1$ in
`SpinFactor B` over any commutative ring `R`. -/
theorem mul_self (x : SpinFactor B) :
    x * x = (2 * x.scalar) • x - (x.scalar ^ 2 - B x.vec x.vec) • (1 : SpinFactor B) := by
  refine SpinFactor.ext ?_ ?_
  · simp only [mul_scalar, sub_scalar, smul_scalar, one_scalar, smul_eq_mul]; ring
  · simp only [mul_vec, sub_vec, smul_vec, one_vec, smul_zero, sub_zero]; module

/-- Canonical involution $\bar{x} = (\alpha, -u)$ on `SpinFactor B`. -/
def conj (x : SpinFactor B) : SpinFactor B := ⟨x.scalar, -x.vec⟩

/-- Definition of `PaperLib.CommJordan.SpinFactor.conj`. -/
theorem conj_def (x : SpinFactor B) : x.conj = ⟨x.scalar, -x.vec⟩ := by rfl

/-- The canonical involution fixes the scalar component of `SpinFactor B`. -/
@[simp, grind =] theorem conj_scalar (x : SpinFactor B) : x.conj.scalar = x.scalar := by rfl

/-- The canonical involution negates the vector component of `SpinFactor B`. -/
@[simp, grind =] theorem conj_vec (x : SpinFactor B) : x.conj.vec = -x.vec := by rfl

/-- The canonical involution on `SpinFactor B` is involutive. -/
@[simp] theorem conj_conj (x : SpinFactor B) : x.conj.conj = x := SpinFactor.ext rfl (neg_neg _)

/-- Quadratic norm $\Delta(\alpha, u) = \alpha^2 - B(u, u)$ on `SpinFactor B`. -/
def norm (x : SpinFactor B) : R := x.scalar ^ 2 - B x.vec x.vec

/-- Definition of `PaperLib.CommJordan.SpinFactor.norm`. -/
theorem norm_def :
    (norm : SpinFactor B → R) = fun x ↦ x.scalar ^ 2 - B x.vec x.vec := by rfl

/-- Pointwise formula $\Delta(\alpha, u) = \alpha^2 - B(u, u)$ for
`PaperLib.CommJordan.SpinFactor.norm`. -/
@[simp, grind =]
theorem norm_apply (x : SpinFactor B) : x.norm = x.scalar ^ 2 - B x.vec x.vec := by rfl

/-- The quadratic norm of `1 : SpinFactor B` is `1`. -/
theorem norm_one : (1 : SpinFactor B).norm = 1 := by simp

/-- The canonical involution preserves `PaperLib.CommJordan.SpinFactor.norm`. -/
theorem norm_conj (x : SpinFactor B) : x.conj.norm = x.norm := by simp

end RingAndModule

section CommJordanStructure

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {B : LinearMap.BilinForm R V} [Fact B.IsSymm]

/-- When `B` is symmetric, `SpinFactor B` is a commutative nonassociative ring. -/
instance instNonAssocCommRing : NonAssocCommRing (SpinFactor B) :=
  { (inferInstance : NonAssocRing (SpinFactor B)) with
    mul_comm := fun x y ↦ by
      have hB : B.IsSymm := Fact.out
      refine SpinFactor.ext ?_ (add_comm _ _)
      simp only [mul_scalar, hB.eq x.vec y.vec]; ring }

/-- Over any commutative ring `R` (without assuming `2` is invertible), `SpinFactor B` is a
commutative Jordan algebra whenever `B` is symmetric. -/
instance instIsCommJordan : IsCommJordan (SpinFactor B) where
  lmul_comm_rmul_rmul x y := by
    rw [mul_self x, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, mul_sub, mul_smul_comm,
      mul_smul_comm, mul_one, mul_sub, mul_smul_comm, mul_smul_comm, mul_comm (x * y) x,
      mul_comm x y]

/-- Trivial `StarRing` involution `star x = x` on a commutative `SpinFactor B` (distinct from the
canonical conjugation `PaperLib.CommJordan.SpinFactor.conj`). -/
instance instStarRing : StarRing (SpinFactor B) where
  star x := x
  star_involutive _ := rfl
  star_mul := mul_comm
  star_add _ _ := rfl

/-- When `B` is symmetric, `SpinFactor B` carries the trivial involution. -/
instance instTrivialStar : TrivialStar (SpinFactor B) := ⟨fun _ ↦ rfl⟩

/-- Explicit component formula for McCrimmon's quadratic operator $U_x(y)$ on `SpinFactor B`. -/
theorem quadOp_apply (x y : SpinFactor B) :
    _root_.CommJordan.quadOp R x y =
      ⟨(x.scalar ^ 2 + B x.vec x.vec) * y.scalar + 2 * x.scalar * B x.vec y.vec,
        (2 * x.scalar * y.scalar + 2 * B x.vec y.vec) • x.vec +
          (x.scalar ^ 2 - B x.vec x.vec) • y.vec⟩ := by
  refine SpinFactor.ext ?_ ?_
  · simp only [_root_.CommJordan.quadOp_apply, sub_scalar, smul_scalar, mul_scalar, mul_vec,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  · simp only [_root_.CommJordan.quadOp_apply, sub_vec, smul_vec, mul_vec, mul_scalar]; module

/-- On `SpinFactor B`, $U_x(\bar{x}) = \Delta(x) x$. -/
theorem quadOp_conj_self (x : SpinFactor B) :
    _root_.CommJordan.quadOp R x x.conj = x.norm • x := by
  refine SpinFactor.ext ?_ ?_
  · rw [quadOp_apply]
    simp only [conj_scalar, conj_vec, map_neg, smul_scalar, norm_apply, smul_eq_mul]; ring
  · rw [quadOp_apply]
    simp only [conj_scalar, conj_vec, map_neg, smul_vec, norm_apply]; module

/-- On `SpinFactor B`, $U_x(\bar{x} \circ \bar{x}) = \Delta(x)^2 \cdot 1$. -/
theorem quadOp_conj_mul_self (x : SpinFactor B) :
    _root_.CommJordan.quadOp R x (x.conj * x.conj) = (x.norm ^ 2) • (1 : SpinFactor B) := by
  refine SpinFactor.ext ?_ ?_
  · rw [quadOp_apply]
    simp only [mul_scalar, conj_scalar, conj_vec, mul_vec, map_neg, LinearMap.neg_apply, neg_neg,
      map_add, map_smul, smul_scalar, one_scalar, norm_apply, smul_eq_mul]; ring
  · rw [quadOp_apply]
    simp only [mul_scalar, conj_scalar, conj_vec, mul_vec, map_neg, LinearMap.neg_apply, neg_neg,
      map_add, map_smul, smul_eq_mul, smul_vec, one_vec, smul_zero]; module

/-- Composition law $U_{\bar{x}}(U_x(y)) = \Delta(x)^2 y$ on `SpinFactor B`. -/
theorem quadOp_conj_quadOp (x y : SpinFactor B) :
    _root_.CommJordan.quadOp R x.conj (_root_.CommJordan.quadOp R x y) = (x.norm ^ 2) • y := by
  refine SpinFactor.ext ?_ ?_
  · rw [quadOp_apply, quadOp_apply]
    simp only [conj_scalar, conj_vec, map_neg, LinearMap.neg_apply, neg_neg, map_add, map_smul,
      smul_eq_mul, smul_scalar, norm_apply]; ring
  · rw [quadOp_apply, quadOp_apply]
    simp only [conj_scalar, conj_vec, map_neg, LinearMap.neg_apply, neg_neg, map_add, map_smul,
      smul_eq_mul, smul_vec, norm_apply]; module

/-- Norm multiplicativity $\Delta(U_x(y)) = \Delta(x)^2 \Delta(y)$ on `SpinFactor B`. -/
theorem norm_quadOp (x y : SpinFactor B) :
    (_root_.CommJordan.quadOp R x y).norm = x.norm ^ 2 * y.norm := by
  have hB : B.IsSymm := Fact.out
  rw [norm_apply, quadOp_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.eq y.vec x.vec, norm_apply]
  ring

/-- When $\Delta(x) = x.\mathrm{scalar}^2 - B(u, u)$ is a unit in `R`, `y` is a Jordan inverse of
`x` if and only if $y = \Delta(x)^{-1} \bar{x}$. -/
theorem isJordanInverse_iff_eq {x : SpinFactor B}
    (hu : IsUnit (x.scalar ^ 2 - B x.vec x.vec)) (y : SpinFactor B) :
    IsJordanInverse R x y ↔ y = (↑hu.unit⁻¹ : R) • x.conj := by
  let u : Rˣ := hu.unit
  have hu_eq : (u : R) = x.norm := hu.unit_spec
  constructor
  · intro hy
    obtain ⟨hy1, -⟩ := (_root_.CommJordan.isJordanInverse_iff R x y).mp hy
    have h := congrArg (_root_.CommJordan.quadOp R x.conj) hy1
    have hconj : _root_.CommJordan.quadOp R x.conj x = x.norm • x.conj := by
      simpa only [conj_conj, norm_conj] using quadOp_conj_self x.conj
    rw [quadOp_conj_quadOp, hconj, ← hu_eq] at h
    calc
      y = (1 : R) • y := (one_smul R y).symm
      _ = ((↑u⁻¹ : R) * (↑u⁻¹ : R) * (u : R) ^ 2) • y := by
        rw [sq, ← mul_assoc, mul_assoc (↑u⁻¹ : R), u.inv_mul, mul_one, u.inv_mul]
      _ = ((↑u⁻¹ : R) * (↑u⁻¹ : R)) • ((u : R) ^ 2 • y) := by rw [smul_smul]
      _ = ((↑u⁻¹ : R) * (↑u⁻¹ : R)) • ((u : R) • x.conj) := by rw [h]
      _ = (↑u⁻¹ : R) • x.conj := by rw [smul_smul, mul_assoc, u.inv_mul, mul_one]
  · rintro rfl
    rw [_root_.CommJordan.isJordanInverse_iff]
    refine ⟨?_, ?_⟩
    · rw [map_smul, quadOp_conj_self, ← hu_eq, smul_smul, u.inv_mul, one_smul]
    · have hsq : ((↑u⁻¹ : R) • x.conj) * ((↑u⁻¹ : R) • x.conj) =
          ((↑u⁻¹ : R) ^ 2) • (x.conj * x.conj) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      rw [hsq, map_smul, quadOp_conj_mul_self, ← hu_eq, smul_smul, ← mul_pow, u.inv_mul,
        one_pow, one_smul]

/-- An element `x : SpinFactor B` is Jordan-invertible if and only if
$x.\mathrm{scalar}^2 - B(x.\mathrm{vec}, x.\mathrm{vec})$ is a unit in `R`. -/
theorem isJordanInvertible_iff (x : SpinFactor B) :
    IsJordanInvertible R x ↔ IsUnit (x.scalar ^ 2 - B x.vec x.vec) := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (_root_.CommJordan.isJordanInvertible_iff R x).mp hx
    obtain ⟨-, hy2⟩ := (_root_.CommJordan.isJordanInverse_iff R x y).mp hy
    have hnorm := congrArg norm hy2
    rw [norm_quadOp, norm_one, sq, mul_assoc, norm_apply] at hnorm
    exact ⟨⟨x.scalar ^ 2 - B x.vec x.vec, _, hnorm, by rw [mul_comm]; exact hnorm⟩, rfl⟩
  · intro hu
    exact (_root_.CommJordan.isJordanInvertible_iff R x).mpr
      ⟨(↑hu.unit⁻¹ : R) • x.conj, (isJordanInverse_iff_eq hu _).mpr rfl⟩

/-- Every Jordan-invertible element of `SpinFactor B` admits a unique Jordan inverse. -/
theorem existsUnique_isJordanInverse_of_isUnit {x : SpinFactor B}
    (hu : IsUnit (x.scalar ^ 2 - B x.vec x.vec)) :
    ∃! y, IsJordanInverse R x y :=
  ⟨(↑hu.unit⁻¹ : R) • x.conj, (isJordanInverse_iff_eq hu _).mpr rfl,
    fun y hy ↦ (isJordanInverse_iff_eq hu y).mp hy⟩

/-- Uniqueness of Jordan inverses in `SpinFactor B`. -/
theorem isJordanInverse_unique {x y₁ y₂ : SpinFactor B}
    (h₁ : IsJordanInverse R x y₁) (h₂ : IsJordanInverse R x y₂) : y₁ = y₂ := by
  have hu : IsUnit (x.scalar ^ 2 - B x.vec x.vec) :=
    (isJordanInvertible_iff x).mp ((_root_.CommJordan.isJordanInvertible_iff R x).mpr ⟨y₁, h₁⟩)
  rw [(isJordanInverse_iff_eq hu y₁).mp h₁, (isJordanInverse_iff_eq hu y₂).mp h₂]

end CommJordanStructure

section Simplicity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma exists_apply_ne_zero_of_separatingLeft {B : LinearMap.BilinForm K V}
    (hsep : B.SeparatingLeft) {u : V} (hu : u ≠ 0) : ∃ v : V, B u v ≠ 0 := by
  by_contra! hall
  exact hu (hsep u hall)

private lemma exists_not_smul_of_linearIndependent
    (hdim : ∃ u₁ u₂ : V, LinearIndependent K ![u₁, u₂]) (u : V) :
    ∃ z : V, ∀ c : K, z ≠ c • u := by
  obtain ⟨u₁, u₂, hli⟩ := hdim
  have hli' := Fintype.linearIndependent_iff.mp hli
  by_contra! hall
  obtain ⟨c₁, hc₁⟩ := hall u₁
  obtain ⟨c₂, hc₂⟩ := hall u₂
  by_cases hc₁0 : c₁ = 0
  · subst hc₁0
    rw [zero_smul] at hc₁
    have h10 : ∑ i : Fin 2, (![(1 : K), 0] i) • (![u₁, u₂] i) = 0 := by
      rw [Fin.sum_univ_two]; simp [hc₁]
    exact one_ne_zero (hli' ![(1 : K), 0] h10 0)
  · have hrel : ∑ i : Fin 2, (![c₂, -c₁] i) • (![u₁, u₂] i) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc₁, hc₂,
        smul_smul]
      module
    exact hc₁0 (neg_eq_zero.mp (hli' ![c₂, -c₁] hrel 1))

private lemma exists_ne_zero_orthogonal {B : LinearMap.BilinForm K V}
    (hdim : ∃ u₁ u₂ : V, LinearIndependent K ![u₁, u₂]) {u : V} (hu : u ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ B u w = 0 := by
  classical
  by_cases huu : B u u = 0
  · exact ⟨u, hu, huu⟩
  · obtain ⟨z, hz⟩ := exists_not_smul_of_linearIndependent hdim u
    refine ⟨z - ((B u u)⁻¹ * B u z) • u, fun hsub ↦ hz _ (sub_eq_zero.mp hsub), ?_⟩
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ huu, one_mul, sub_self]

variable {B : LinearMap.BilinForm K V} [Fact B.IsSymm]

/-- Over any field `K`, if `B` is symmetric and left-separating and `V` contains two `K`-linearly
independent vectors, then `SpinFactor B` is nonassociative. -/
theorem exists_mul_assoc_ne (hsep : B.SeparatingLeft)
    (hdim : ∃ u₁ u₂ : V, LinearIndependent K ![u₁, u₂]) :
    ∃ x y z : SpinFactor B, x * y * z ≠ x * (y * z) := by
  have hB : B.IsSymm := Fact.out
  obtain ⟨u₁, u₂, hli⟩ := hdim
  have hli' := Fintype.linearIndependent_iff.mp hli
  have hu₂ : u₂ ≠ 0 := fun h0 ↦ by
    have hsum : ∑ i : Fin 2, (![(0 : K), 1] i) • (![u₁, u₂] i) = 0 := by
      rw [Fin.sum_univ_two]; simp [h0]
    exact one_ne_zero (hli' ![(0 : K), 1] hsum 1)
  obtain ⟨w, hw⟩ := exists_apply_ne_zero_of_separatingLeft hsep hu₂
  refine ⟨⟨0, u₁⟩, ⟨0, w⟩, ⟨0, u₂⟩, fun heq ↦ ?_⟩
  have hvec := congrArg vec heq
  simp only [mul_vec, mul_scalar, zero_mul, zero_add, zero_smul, add_zero] at hvec
  have hrel : ∑ i : Fin 2, (![-B w u₂, B u₁ w] i) • (![u₁, u₂] i) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul]
    linear_combination (norm := abel) hvec
  have hbw : -B w u₂ = 0 := hli' ![-B w u₂, B u₁ w] hrel 0
  rw [hB.eq w u₂, neg_eq_zero] at hbw
  exact hw hbw

/-- Simplicity of quadratic spin factors: over a field `K`, if `B` is symmetric and
left-separating and `V` contains two `K`-linearly independent vectors, every nonzero `K`-submodule
`I` of `SpinFactor B` closed under multiplication equals `⊤`. -/
theorem ideal_eq_top_of_ne_bot (hsep : B.SeparatingLeft)
    (hdim : ∃ u₁ u₂ : V, LinearIndependent K ![u₁, u₂])
    {I : Submodule K (SpinFactor B)} (hI_ne : I ≠ ⊥)
    (hI_mul : ∀ ⦃x : SpinFactor B⦄, x ∈ I → ∀ y : SpinFactor B, x * y ∈ I) :
    I = ⊤ := by
  classical
  rw [Submodule.ne_bot_iff] at hI_ne
  obtain ⟨x, hxI, hx0⟩ := hI_ne
  suffices h1 : (1 : SpinFactor B) ∈ I by
    rw [eq_top_iff]
    intro y _
    simpa only [one_mul] using hI_mul h1 y
  by_cases hu : x.vec = 0
  · have hα : x.scalar ≠ 0 := fun hα0 ↦ hx0 (SpinFactor.ext hα0 hu)
    have hsmul : x.scalar⁻¹ • x ∈ I := I.smul_mem x.scalar⁻¹ hxI
    convert hsmul using 1
    refine SpinFactor.ext ?_ ?_
    · simp [inv_mul_cancel₀ hα]
    · simp [hu]
  · have hvec_mem : ∃ w₀ : V, w₀ ≠ 0 ∧ (⟨0, w₀⟩ : SpinFactor B) ∈ I := by
      by_cases hα : x.scalar = 0
      · refine ⟨x.vec, hu, ?_⟩
        have hx_eq : (⟨0, x.vec⟩ : SpinFactor B) = x := SpinFactor.ext hα.symm rfl
        rwa [hx_eq]
      · obtain ⟨w, hw0, huw⟩ := exists_ne_zero_orthogonal (B := B) hdim hu
        have hsmul : x.scalar⁻¹ • (x * ⟨0, w⟩) ∈ I := I.smul_mem x.scalar⁻¹ (hI_mul hxI ⟨0, w⟩)
        refine ⟨w, hw0, ?_⟩
        convert hsmul using 1
        refine SpinFactor.ext ?_ ?_
        · simp [huw]
        · simp [smul_smul, inv_mul_cancel₀ hα]
    obtain ⟨w₀, hw₀, hw₀I⟩ := hvec_mem
    obtain ⟨v, hv⟩ := exists_apply_ne_zero_of_separatingLeft hsep hw₀
    have h1_mem : (⟨0, w₀⟩ : SpinFactor B) * ⟨0, (B w₀ v)⁻¹ • v⟩ ∈ I :=
      hI_mul hw₀I ⟨0, (B w₀ v)⁻¹ • v⟩
    convert h1_mem using 1
    refine SpinFactor.ext ?_ ?_
    · simp [inv_mul_cancel₀ hv]
    · simp

end Simplicity

end SpinFactor

/-! ### 2. Concrete plane witnesses on $R \times R$ -/

section PlaneWitnesses

/-- The standard symmetric dot-product bilinear form
$B((a_1, a_2), (b_1, b_2)) = a_1 b_1 + a_2 b_2$ on $R \times R$. -/
def dotBilin (R : Type*) [CommRing R] : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun u v ↦ u.1 * v.1 + u.2 * v.2)
    (fun u₁ u₂ v ↦ by dsimp; ring)
    (fun r u v ↦ by dsimp; ring)
    (fun u v₁ v₂ ↦ by dsimp; ring)
    (fun r u v ↦ by dsimp; ring)

/-- Pointwise evaluation $B((a_1, a_2), (b_1, b_2)) = a_1 b_1 + a_2 b_2$ of
`PaperLib.CommJordan.dotBilin`. -/
@[simp, grind =]
theorem dotBilin_apply {R : Type*} [CommRing R] (u v : R × R) :
    dotBilin R u v = u.1 * v.1 + u.2 * v.2 := by rfl

/-- `PaperLib.CommJordan.dotBilin R` is symmetric over every commutative ring `R`. -/
theorem dotBilin_isSymm (R : Type*) [CommRing R] : (dotBilin R).IsSymm :=
  ⟨fun u v ↦ by simp only [dotBilin_apply]; ring⟩

/-- Scoped symmetry `Fact` instance equipping `SpinFactor (dotBilin R)` with `NonAssocCommRing`,
`IsCommJordan`, and `StarRing`. -/
scoped instance instFactDotBilinIsSymm (R : Type*) [CommRing R] : Fact (dotBilin R).IsSymm :=
  ⟨dotBilin_isSymm R⟩

/-- Over any commutative ring `R`, `PaperLib.CommJordan.dotBilin R` is left-separating. -/
theorem dotBilin_separatingLeft (R : Type*) [CommRing R] : (dotBilin R).SeparatingLeft := by
  intro u hu
  have h1 := hu (1, 0)
  have h2 := hu (0, 1)
  simp only [dotBilin_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact Prod.ext h1 h2

/-- Over any nontrivial commutative ring `R`, `SpinFactor (dotBilin R)` is a nontrivial
nonassociative commutative Jordan `R`-algebra. -/
theorem exists_mul_assoc_ne_spinFactor_dotBilin (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x y z : SpinFactor (dotBilin R), x * y * z ≠ x * (y * z) := by
  refine ⟨⟨0, (1, 0)⟩, ⟨0, (0, 1)⟩, ⟨0, (0, 1)⟩, fun h ↦ ?_⟩
  have hv := congrArg SpinFactor.vec h
  simp only [SpinFactor.mul_vec, SpinFactor.mul_scalar, dotBilin_apply, mul_zero, mul_one,
    add_zero, zero_add, zero_smul, one_smul] at hv
  exact zero_ne_one (congrArg Prod.fst hv)

/-- Over any nontrivial commutative ring `R`, `SpinFactor (dotBilin R)` contains a nonzero element
that is not Jordan-invertible, separating `_root_.CommJordan.IsJordanInvertible` from nonzero
elements. -/
theorem exists_ne_zero_not_isJordanInvertible_spinFactor_dotBilin
    (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x : SpinFactor (dotBilin R), x ≠ 0 ∧ ¬ IsJordanInvertible R x := by
  refine ⟨⟨1, (1, 0)⟩, fun h ↦ one_ne_zero (congrArg SpinFactor.scalar h), ?_⟩
  rw [SpinFactor.isJordanInvertible_iff]
  simp

/-- Over any commutative ring `R`, the standard basis vectors `(1, 0)` and `(0, 1)` of
`R × R` are linearly independent. -/
theorem dotBilin_exists_linearIndependent (R : Type*) [CommRing R] :
    ∃ u₁ u₂ : R × R, LinearIndependent R ![u₁, u₂] := by
  refine ⟨(1, 0), (0, 1), Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_⟩
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.smul_mk] at hg
  simp only [smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hg
  simp only [Prod.mk_eq_zero] at hg
  fin_cases i
  · exact hg.1
  · exact hg.2

/-- Over any field `K`, `SpinFactor (dotBilin K)` is a simple commutative Jordan algebra. -/
theorem ideal_eq_top_spinFactor_dotBilin {K : Type*} [Field K]
    {I : Submodule K (SpinFactor (dotBilin K))} (hI_ne : I ≠ ⊥)
    (hI_mul : ∀ ⦃x : SpinFactor (dotBilin K)⦄, x ∈ I →
      ∀ y : SpinFactor (dotBilin K), x * y ∈ I) :
    I = ⊤ :=
  SpinFactor.ideal_eq_top_of_ne_bot (dotBilin_separatingLeft K)
    (dotBilin_exists_linearIndependent K) hI_ne hI_mul

/-- Over any field `K` in which `2` is invertible, `SpinFactor (dotBilin K)` admits an idempotent
$e = (2^{-1}, (2^{-1}, 0))$ whose three Peirce submodules $J_1(e)$, $J_{1/2}(e)$, and $J_0(e)$ are
simultaneously nontrivial. -/
theorem exists_idempotent_nontrivial_peirce_spinFactor_dotBilin
    (K : Type*) [Field K] [Invertible (2 : K)] :
    ∃ e : SpinFactor (dotBilin K),
      IsIdempotentElem e ∧ peirceOne K e ≠ ⊥ ∧ peirceHalf K e ≠ ⊥ ∧ peirceZero K e ≠ ⊥ := by
  have hinv2 : (⅟(2 : K)) ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← mul_invOf_self (2 : K), h0, mul_zero])
  let e : SpinFactor (dotBilin K) := ⟨⅟(2 : K), (⅟(2 : K), 0)⟩
  have he : IsIdempotentElem e := by
    refine SpinFactor.ext ?_ (Prod.ext ?_ ?_)
    · simp only [SpinFactor.mul_scalar, dotBilin_apply, mul_zero, add_zero, ← two_mul, ← mul_assoc,
        mul_invOf_self, one_mul, e]
    · change ⅟(2 : K) * ⅟(2 : K) + ⅟(2 : K) * ⅟(2 : K) = ⅟(2 : K)
      rw [← two_mul, ← mul_assoc, mul_invOf_self, one_mul]
    · simp [e]
  refine ⟨e, he, ?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨e, (mem_peirceOne_iff K).mpr he.eq, fun h0 ↦ hinv2 (congrArg SpinFactor.scalar h0)⟩
  · rw [Submodule.ne_bot_iff]
    refine ⟨⟨0, (0, 1)⟩, ?_, fun h0 ↦ one_ne_zero (congrArg Prod.snd (congrArg SpinFactor.vec h0))⟩
    rw [mem_peirceHalf_iff]
    refine SpinFactor.ext ?_ (Prod.ext ?_ ?_) <;> simp [e]
  · rw [Submodule.ne_bot_iff]
    refine ⟨1 - e, ?_, fun h0 ↦ ?_⟩
    · rw [mem_peirceZero_iff, mul_sub, mul_one, he.eq, sub_self]
    · have hs := congrArg SpinFactor.scalar h0
      simp only [SpinFactor.sub_scalar, SpinFactor.one_scalar, SpinFactor.zero_scalar, e] at hs
      have h1 : (1 : K) = ⅟(2 : K) := sub_eq_zero.mp hs
      have h21 : (2 : K) = 1 := by
        calc
          (2 : K) = 2 * 1 := (mul_one 2).symm
          _ = 2 * ⅟(2 : K) := by rw [h1]
          _ = 1 := mul_invOf_self 2
      have : (1 : K) = 0 := by linear_combination h21 - (one_add_one_eq_two (R := K)).symm
      exact one_ne_zero this

end PlaneWitnesses

end PaperLib.CommJordan
