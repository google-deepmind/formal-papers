module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import TauCeti.Algebra.QuadraticAlgebra.DualNumber
public import TauCeti.Algebra.QuadraticAlgebra.Split
public import TauCeti.NumberTheory.QuadraticOrder.Product
import Mathlib.RingTheory.DualNumber

/-!
# Split-Complex Quadratic Algebras, Null Coordinates, Idempotents, and Characteristic Two

This module develops the split-complex quadratic algebra `SplitComplex R := QuadraticAlgebra R 1 0`
(the commutative $R$-algebra $R[\omega]/(\omega^2 - 1)$) across commutative semirings, arbitrary
commutative rings, rings with invertible $2$, fields of characteristic $\neq 2$, $\mathbb{Z}$, and
rings in which $2 = 0$, bridging to `TauCeti.Algebra.QuadraticAlgebra.Split`,
`TauCeti.Algebra.QuadraticAlgebra.DualNumber`, and `TauCeti.NumberTheory.QuadraticOrder.Product`.

## Main declarations

- `SplitComplex`: the split-complex quadratic algebra `QuadraticAlgebra R 1 0`.
- `SplitComplex.omega_mul_omega`, `SplitComplex.omega_sq`, `SplitComplex.omega_pow_even`,
  `SplitComplex.omega_pow_odd`, `SplitComplex.discr_eq_four`, `SplitComplex.star_mk`,
  `SplitComplex.norm_eq_re_sq_sub_im_sq`, `SplitComplex.norm_eq_sub_mul_add`,
  `SplitComplex.trace_eq_two_mul_re`, `SplitComplex.one_sub_omega_mul_one_add_omega`,
  `SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit`, `SplitComplex.mem_nonZeroDivisors_iff`,
  `SplitComplex.mem_nonZeroDivisors_iff_of_isDomain`: basic algebra, norm, trace, units, and
  non-zero-divisors.
- `SplitComplex.toNullCoordsAlgHom`, `SplitComplex.toNullCoordsAlgHom_injective_iff`,
  `SplitComplex.range_toNullCoordsAlgHom`, `SplitComplex.toNullCoordsAlgHom_surjective_iff`,
  `SplitComplex.toNullCoordsAlgHom_bijective_iff`: null-coordinate map and exact kernel, range
  (`TauCeti.QuadraticOrder.productSubalgebra 2`), injectivity, surjectivity, and bijectivity.
- `SplitComplex.toNullCoordsAlgEquiv`, `SplitComplex.toNullCoordsAlgEquiv_eq_trans_prodComm`,
  `SplitComplex.toNullCoordsFieldAlgEquiv`: null-coordinate isomorphisms and Layer 2 bridge.
- `SplitComplex.eMinus`, `SplitComplex.ePlus`, `SplitComplex.isIdempotentElem_eMinus`,
  `SplitComplex.isIdempotentElem_ePlus`, `SplitComplex.smul_eMinus_add_smul_ePlus_eq_iff`,
  `SplitComplex.eq_smul_eMinus_add_smul_ePlus`,
  `SplitComplex.pow_eq_smul_eMinus_add_smul_ePlus`: complementary orthogonal idempotents and
  unique Peirce / power decompositions.
- `SplitComplex.unitsEquivProd`, `SplitComplex.hyperbolicParam`,
  `SplitComplex.unitaryMulEquivUnits`, `SplitComplex.unitsEquivProd_toUnits`,
  `SplitComplex.norm_eq_one_int_iff`, `SplitComplex.isUnit_int_iff`: unit-group splitting,
  hyperbolic parametrization, unitary group isomorphism, and classification of integer units.
- `SplitComplex.algEquivDualNumberOfTwoEqZero`, `SplitComplex.one_add_omega_sq_of_two_eq_zero`,
  `SplitComplex.isNilpotent_iff_of_two_eq_zero`, `SplitComplex.not_isReduced_of_two_eq_zero`,
  `SplitComplex.isReduced_of_isRegular_two`, `SplitComplex.isReduced_iff`: dual-number
  isomorphism when $2 = 0$, nilpotents, and reducedness criteria.
- `SplitComplex.splitComplex_int_witness`, `SplitComplex.splitComplex_rat_witness`,
  `SplitComplex.splitComplex_zmod_two_witness`: concrete nontrivial witnesses over `ℤ`, `ℚ`,
  and `ZMod 2`.

## References

* Ognian Kassabov, Velichka Milousheva, *Minimal Timelike Surfaces in the Lorentz-Minkowski
  3-space and Their Canonical Parameters*, arXiv:2310.10129 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section SplitComplexDefs

/-- The algebra of split-complex numbers $R[\omega]/(\omega^2 - 1)$, realized as
`QuadraticAlgebra` at parameters $(1, 0)$ whose canonical generator `QuadraticAlgebra.omega`
satisfies $\omega^2 = 1 + 0 \cdot \omega = 1$. -/
abbrev SplitComplex (R : Type*) [Zero R] [One R] : Type _ :=
  QuadraticAlgebra R (1 : R) (0 : R)

end SplitComplexDefs

namespace SplitComplex

open scoped QuadraticAlgebra

/-! ### 1. Basic identities over a commutative semiring -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring $R$, the generator satisfies $\omega \cdot \omega = 1$. -/
lemma omega_mul_omega :
    (QuadraticAlgebra.omega : SplitComplex R) * QuadraticAlgebra.omega = 1 := by
  ext <;> simp

/-- Over a commutative semiring $R$, the split-imaginary generator satisfies $\omega^2 = 1$. -/
lemma omega_sq : (QuadraticAlgebra.omega : SplitComplex R) ^ 2 = 1 := by
  rw [sq, omega_mul_omega]

/-- Every even power of $\omega$ in `SplitComplex R` equals $1$. -/
lemma omega_pow_even (n : ℕ) : (QuadraticAlgebra.omega : SplitComplex R) ^ (2 * n) = 1 := by
  rw [pow_mul, omega_sq, one_pow]

/-- Every odd power of $\omega$ in `SplitComplex R` equals $\omega$. -/
lemma omega_pow_odd (n : ℕ) :
    (QuadraticAlgebra.omega : SplitComplex R) ^ (2 * n + 1) = QuadraticAlgebra.omega := by
  rw [pow_succ, omega_pow_even, one_mul]

/-- For any even natural number $n$, $\omega^n = 1$ in `SplitComplex R`. -/
lemma omega_pow_of_even {n : ℕ} (hn : Even n) :
    (QuadraticAlgebra.omega : SplitComplex R) ^ n = 1 := by
  rcases hn with ⟨k, rfl⟩; rw [← two_mul, omega_pow_even]

/-- For any odd natural number $n$, $\omega^n = \omega$ in `SplitComplex R`. -/
lemma omega_pow_of_odd {n : ℕ} (hn : Odd n) :
    (QuadraticAlgebra.omega : SplitComplex R) ^ n = QuadraticAlgebra.omega := by
  rcases hn with ⟨k, rfl⟩; exact omega_pow_odd k

/-- The discriminant of `SplitComplex R = QuadraticAlgebra R 1 0` is $4$. -/
lemma discr_eq_four : QuadraticAlgebra.discr (1 : R) 0 = 4 := by
  rw [QuadraticAlgebra.discr_def]; simp

end CommSemiring

/-! ### 2. Conjugation, norm, trace, units, and null coordinates over a commutative ring -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Split-complex conjugation `star` negates the split-imaginary component:
$(\psi + \omega s)^* = \psi - \omega s$. -/
lemma star_mk (x y : R) : star (⟨x, y⟩ : SplitComplex R) = ⟨x, -y⟩ := by
  ext <;> simp

/-- The quadratic norm of $z = \psi + \omega s \in \mathrm{SplitComplex}\,R$ is $\psi^2 - s^2$. -/
lemma norm_eq_re_sq_sub_im_sq (z : SplitComplex R) :
    QuadraticAlgebra.norm z = z.re ^ 2 - z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- The quadratic norm of $z = \psi + \omega s$ factors as $(\psi - s)(\psi + s)$. -/
lemma norm_eq_sub_mul_add (z : SplitComplex R) :
    QuadraticAlgebra.norm z = (z.re - z.im) * (z.re + z.im) := by
  rw [norm_eq_re_sq_sub_im_sq]
  ring

/-- The quadratic trace of $z = \psi + \omega s \in \mathrm{SplitComplex}\,R$ is $2\psi$. -/
lemma trace_eq_two_mul_re (z : SplitComplex R) :
    QuadraticAlgebra.trace z = 2 * z.re :=
  QuadraticAlgebra.trace_eq_two_mul_re z

/-- In `SplitComplex R`, the null elements $1 - \omega$ and $1 + \omega$ multiply to $0$. -/
lemma one_sub_omega_mul_one_add_omega :
    (1 - QuadraticAlgebra.omega : SplitComplex R) * (1 + QuadraticAlgebra.omega) = 0 := by
  ext <;> simp

/-- An element $z \in \mathrm{SplitComplex}\,R$ is a unit iff $z.\mathrm{re}^2 - z.\mathrm{im}^2$
is a unit in $R$. -/
lemma isUnit_iff_re_sq_sub_im_sq_isUnit (z : SplitComplex R) :
    IsUnit z ↔ IsUnit (z.re ^ 2 - z.im ^ 2) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, norm_eq_re_sq_sub_im_sq]

/-- An element $z \in \mathrm{SplitComplex}\,R$ is a unit iff both null coordinates are units. -/
lemma isUnit_iff_sub_and_add_isUnit (z : SplitComplex R) :
    IsUnit z ↔ IsUnit (z.re - z.im) ∧ IsUnit (z.re + z.im) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, norm_eq_sub_mul_add, IsUnit.mul_iff]

/-- The quadratic norm of the split-imaginary unit $\omega \in \mathrm{SplitComplex}\,R$ is $-1$. -/
lemma norm_omega : QuadraticAlgebra.norm (QuadraticAlgebra.omega : SplitComplex R) = -1 := by
  rw [norm_eq_re_sq_sub_im_sq]; simp

/-- Over any commutative ring $R$, $z \in \mathrm{SplitComplex}\,R$ is a non-zero-divisor iff
$z.\mathrm{re}^2 - z.\mathrm{im}^2$ is a non-zero-divisor in $R$. -/
lemma mem_nonZeroDivisors_iff (z : SplitComplex R) :
    z ∈ nonZeroDivisors (SplitComplex R) ↔ z.re ^ 2 - z.im ^ 2 ∈ nonZeroDivisors R := by
  rw [← QuadraticAlgebra.norm_mem_nonZeroDivisors_iff, norm_eq_re_sq_sub_im_sq]

/-- Over any commutative ring $R$, $z \in \mathrm{SplitComplex}\,R$ is a non-zero-divisor iff
both null coordinates $z.\mathrm{re} - z.\mathrm{im}$ and $z.\mathrm{re} + z.\mathrm{im}$ are
non-zero-divisors in $R$. -/
lemma mem_nonZeroDivisors_iff_sub_and_add (z : SplitComplex R) :
    z ∈ nonZeroDivisors (SplitComplex R) ↔
      z.re - z.im ∈ nonZeroDivisors R ∧ z.re + z.im ∈ nonZeroDivisors R := by
  rw [← QuadraticAlgebra.norm_mem_nonZeroDivisors_iff, norm_eq_sub_mul_add, mul_mem_nonZeroDivisors]

/-- Over a commutative ring $R$ with no zero divisors, $z \in \mathrm{SplitComplex}\,R$ has zero
norm iff $z.\mathrm{re} = z.\mathrm{im}$ or $z.\mathrm{re} = -z.\mathrm{im}$. -/
lemma norm_eq_zero_iff [NoZeroDivisors R] (z : SplitComplex R) :
    QuadraticAlgebra.norm z = 0 ↔ z.re = z.im ∨ z.re = -z.im := by
  rw [norm_eq_sub_mul_add, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Over an integral domain $R$, $z \in \mathrm{SplitComplex}\,R$ is a non-zero-divisor iff
$z.\mathrm{re} \neq z.\mathrm{im}$ and $z.\mathrm{re} \neq -z.\mathrm{im}$. -/
lemma mem_nonZeroDivisors_iff_of_isDomain [IsDomain R] (z : SplitComplex R) :
    z ∈ nonZeroDivisors (SplitComplex R) ↔ z.re ≠ z.im ∧ z.re ≠ -z.im := by
  rw [mem_nonZeroDivisors_iff, _root_.mem_nonZeroDivisors_iff_ne_zero, ← norm_eq_re_sq_sub_im_sq,
    ne_eq, norm_eq_zero_iff, not_or]

/-- An element $z \in \mathrm{SplitComplex}\,R$ is unitary iff $(z.\mathrm{re} - z.\mathrm{im})
(z.\mathrm{re} + z.\mathrm{im}) = 1$. -/
lemma mem_unitary_iff (z : SplitComplex R) :
    z ∈ unitary (SplitComplex R) ↔ (z.re - z.im) * (z.re + z.im) = 1 := by
  rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, norm_eq_sub_mul_add]

/-- The $R$-algebra homomorphism from `SplitComplex R` to null coordinates $R \times R$,
sending $\psi + \omega s \mapsto (\psi - s, \psi + s)$. -/
def toNullCoordsAlgHom : SplitComplex R →ₐ[R] R × R where
  toFun z := (z.re - z.im, z.re + z.im)
  map_one' := by ext <;> simp
  map_mul' z w := by
    ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero,
        Prod.mk_mul_mk] <;>
      ring
  map_zero' := by ext <;> simp
  map_add' z w := by
    ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Prod.mk_add_mk] <;> ring
  commutes' r := by ext <;> simp

/-- Explicit coordinate definition of `SplitComplex.toNullCoordsAlgHom`. -/
lemma toNullCoordsAlgHom_def (z : SplitComplex R) :
    toNullCoordsAlgHom z = (z.re - z.im, z.re + z.im) := rfl

/-- Coordinate formula for `SplitComplex.toNullCoordsAlgHom`. -/
@[simp, grind =]
lemma toNullCoordsAlgHom_apply (z : SplitComplex R) :
    toNullCoordsAlgHom z = (z.re - z.im, z.re + z.im) := rfl

/-- First coordinate of `SplitComplex.toNullCoordsAlgHom`. -/
lemma toNullCoordsAlgHom_fst (z : SplitComplex R) : (toNullCoordsAlgHom z).1 = z.re - z.im := rfl

/-- Second coordinate of `SplitComplex.toNullCoordsAlgHom`. -/
lemma toNullCoordsAlgHom_snd (z : SplitComplex R) : (toNullCoordsAlgHom z).2 = z.re + z.im := rfl

/-- Evaluating `SplitComplex.toNullCoordsAlgHom` on $\omega$ yields $(-1, 1)$. -/
lemma toNullCoordsAlgHom_omega :
    toNullCoordsAlgHom (QuadraticAlgebra.omega : SplitComplex R) = (-1, 1) := by
  ext <;> simp

/-- `SplitComplex.toNullCoordsAlgHom` intertwines `star` with `Prod.swap`. -/
lemma toNullCoordsAlgHom_star (z : SplitComplex R) :
    toNullCoordsAlgHom (star z) = Prod.swap (toNullCoordsAlgHom z) := by
  ext <;> simp [sub_eq_add_neg]

/-- The norm of $z \in \mathrm{SplitComplex}\,R$ is the product of its null coordinates. -/
lemma norm_eq_mul_toNullCoordsAlgHom (z : SplitComplex R) :
    QuadraticAlgebra.norm z = (toNullCoordsAlgHom z).1 * (toNullCoordsAlgHom z).2 :=
  norm_eq_sub_mul_add z

/-- The trace of $z \in \mathrm{SplitComplex}\,R$ is the sum of its null coordinates. -/
lemma trace_eq_add_toNullCoordsAlgHom (z : SplitComplex R) :
    QuadraticAlgebra.trace z = (toNullCoordsAlgHom z).1 + (toNullCoordsAlgHom z).2 := by
  rw [trace_eq_two_mul_re, toNullCoordsAlgHom_apply]
  ring

/-- Kernel criterion: `toNullCoordsAlgHom z = 0` iff `z.re = z.im` and `2 * z.re = 0`. -/
lemma toNullCoordsAlgHom_eq_zero_iff (z : SplitComplex R) :
    toNullCoordsAlgHom z = 0 ↔ z.re = z.im ∧ 2 * z.re = 0 := by
  rw [toNullCoordsAlgHom_apply, Prod.mk_eq_zero]
  exact ⟨fun ⟨hsub, hadd⟩ ↦ ⟨sub_eq_zero.mp hsub, by linear_combination hsub + hadd⟩,
    fun ⟨heq, h2⟩ ↦ ⟨sub_eq_zero.mpr heq, by linear_combination h2 - heq⟩⟩

/-- Over an arbitrary commutative ring $R$, `SplitComplex.toNullCoordsAlgHom` is injective iff $2$
is regular in $R$. -/
theorem toNullCoordsAlgHom_injective_iff :
    Function.Injective (toNullCoordsAlgHom (R := R)) ↔ IsRegular (2 : R) := by
  constructor
  · intro hinj
    have hleft : IsLeftRegular (2 : R) := fun a b hab ↦ by
      have heq : toNullCoordsAlgHom (⟨a, a⟩ : SplitComplex R) =
          toNullCoordsAlgHom (⟨b, b⟩ : SplitComplex R) := by
        ext
        · simp
        · simpa [two_mul] using hab
      exact congrArg QuadraticAlgebra.re (hinj heq)
    exact ⟨hleft, fun a b hab ↦ hleft (by simpa [mul_comm] using hab)⟩
  · intro h2 z w hzw
    have h1 : z.re - z.im = w.re - w.im := congrArg Prod.fst hzw
    have h2' : z.re + z.im = w.re + w.im := congrArg Prod.snd hzw
    ext
    · exact h2.left (by linear_combination h1 + h2')
    · exact h2.left (by linear_combination h2' - h1)

/-- Over an arbitrary commutative ring $R$, the range of `SplitComplex.toNullCoordsAlgHom` is the
congruence product subalgebra `TauCeti.QuadraticOrder.productSubalgebra 2`. -/
theorem range_toNullCoordsAlgHom :
    (toNullCoordsAlgHom (R := R)).range = TauCeti.QuadraticOrder.productSubalgebra (2 : R) := by
  ext p
  rw [AlgHom.mem_range, TauCeti.QuadraticOrder.mem_productSubalgebra]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z.im, by simp only [toNullCoordsAlgHom_apply]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨p.2 + k, -k⟩, ?_⟩
    ext
    · simp only [toNullCoordsAlgHom_apply]; linear_combination -hk
    · simp only [toNullCoordsAlgHom_apply]; ring

/-- A pair $(p_1, p_2) \in R \times R$ lies in the range of `toNullCoordsAlgHom` iff
$2 \mid p_1 - p_2$. -/
lemma mem_range_toNullCoordsAlgHom_iff (p : R × R) :
    p ∈ (toNullCoordsAlgHom (R := R)).range ↔ (2 : R) ∣ p.1 - p.2 := by
  rw [range_toNullCoordsAlgHom, TauCeti.QuadraticOrder.mem_productSubalgebra]

/-- Over an arbitrary commutative ring $R$, `SplitComplex.toNullCoordsAlgHom` is surjective iff $2$
is a unit in $R$. -/
theorem toNullCoordsAlgHom_surjective_iff :
    Function.Surjective (toNullCoordsAlgHom (R := R)) ↔ IsUnit (2 : R) := by
  constructor
  · intro hsurj
    obtain ⟨z, hz⟩ := hsurj (1, 0)
    have hmem : ((1 : R), (0 : R)) ∈ (toNullCoordsAlgHom (R := R)).range := ⟨z, hz⟩
    rw [mem_range_toNullCoordsAlgHom_iff, sub_zero] at hmem
    exact isUnit_iff_dvd_one.mpr hmem
  · intro h2 p
    have hmem : p ∈ (toNullCoordsAlgHom (R := R)).range := by
      rw [mem_range_toNullCoordsAlgHom_iff]
      exact h2.dvd
    exact hmem

/-- Over an arbitrary commutative ring $R$, `SplitComplex.toNullCoordsAlgHom` is bijective iff $2$
is a unit in $R$. -/
theorem toNullCoordsAlgHom_bijective_iff :
    Function.Bijective (toNullCoordsAlgHom (R := R)) ↔ IsUnit (2 : R) :=
  ⟨fun h ↦ toNullCoordsAlgHom_surjective_iff.mp h.2,
    fun h2 ↦ ⟨toNullCoordsAlgHom_injective_iff.mpr h2.isRegular,
      toNullCoordsAlgHom_surjective_iff.mpr h2⟩⟩

end CommRing

/-! ### 3. Null-coordinate isomorphism and orthogonal idempotents when `2` is invertible -/

section InvertibleTwo

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Over any commutative ring $R$ in which $2$ is invertible, the null-coordinate map
$\psi + \omega s \mapsto (\psi - s, \psi + s)$ is an $R$-algebra isomorphism
`SplitComplex R ≃ₐ[R] R × R` with inverse
$(r_1, r_2) \mapsto 2^{-1}(r_2 + r_1) + \omega \, 2^{-1}(r_2 - r_1)$. -/
def toNullCoordsAlgEquiv : SplitComplex R ≃ₐ[R] R × R where
  __ := toNullCoordsAlgHom
  invFun p := ⟨⅟(2 : R) * (p.2 + p.1), ⅟(2 : R) * (p.2 - p.1)⟩
  left_inv z := by
    ext <;> dsimp [toNullCoordsAlgHom]
    · linear_combination z.re * invOf_mul_self (2 : R)
    · linear_combination z.im * invOf_mul_self (2 : R)
  right_inv p := by
    ext <;> dsimp [toNullCoordsAlgHom]
    · linear_combination p.1 * invOf_mul_self (2 : R)
    · linear_combination p.2 * invOf_mul_self (2 : R)

/-- Explicit forward coordinate formula for `SplitComplex.toNullCoordsAlgEquiv`. -/
lemma toNullCoordsAlgEquiv_def (z : SplitComplex R) :
    toNullCoordsAlgEquiv z = (z.re - z.im, z.re + z.im) := rfl

/-- Forward coordinate formula for `SplitComplex.toNullCoordsAlgEquiv`. -/
@[simp, grind =]
lemma toNullCoordsAlgEquiv_apply (z : SplitComplex R) :
    toNullCoordsAlgEquiv z = (z.re - z.im, z.re + z.im) := rfl

/-- Underlying homomorphism of `SplitComplex.toNullCoordsAlgEquiv`. -/
lemma toNullCoordsAlgEquiv_toAlgHom :
    (toNullCoordsAlgEquiv.toAlgHom : SplitComplex R →ₐ[R] R × R) = toNullCoordsAlgHom := rfl

/-- Inverse coordinate formula for `SplitComplex.toNullCoordsAlgEquiv`. -/
@[simp, grind =]
lemma toNullCoordsAlgEquiv_symm_apply (p : R × R) :
    toNullCoordsAlgEquiv.symm p = ⟨⅟(2 : R) * (p.2 + p.1), ⅟(2 : R) * (p.2 - p.1)⟩ := rfl

/-- `SplitComplex.toNullCoordsAlgEquiv` intertwines `star` with `Prod.swap`. -/
lemma toNullCoordsAlgEquiv_star (z : SplitComplex R) :
    toNullCoordsAlgEquiv (star z) = Prod.swap (toNullCoordsAlgEquiv z) :=
  toNullCoordsAlgHom_star z

/-- The norm of $z$ equals the product of its coordinates under `toNullCoordsAlgEquiv`. -/
lemma norm_eq_mul_toNullCoordsAlgEquiv (z : SplitComplex R) :
    QuadraticAlgebra.norm z = (toNullCoordsAlgEquiv z).1 * (toNullCoordsAlgEquiv z).2 :=
  norm_eq_sub_mul_add z

/-- The trace of $z$ equals the sum of its coordinates under `toNullCoordsAlgEquiv`. -/
lemma trace_eq_add_toNullCoordsAlgEquiv (z : SplitComplex R) :
    QuadraticAlgebra.trace z = (toNullCoordsAlgEquiv z).1 + (toNullCoordsAlgEquiv z).2 :=
  trace_eq_add_toNullCoordsAlgHom z

/-- `SplitComplex.toNullCoordsAlgEquiv` agrees with `QuadraticAlgebra.algEquivProdOfSq` at the
unit $1$ composed with the coordinate transposition `RingEquiv.prodComm`. -/
theorem toNullCoordsAlgEquiv_eq_trans_prodComm :
    (toNullCoordsAlgEquiv (R := R)) =
      (QuadraticAlgebra.algEquivProdOfSq (1 : Rˣ) (by simp)).trans
        (AlgEquiv.ofCommutes (e := RingEquiv.prodComm) fun _ ↦ rfl) :=
  AlgEquiv.ext fun z ↦ by
    simp only [toNullCoordsAlgEquiv_apply, AlgEquiv.trans_apply,
      QuadraticAlgebra.algEquivProdOfSq_apply, Units.val_one, one_mul]
    rfl

/-- The negative null idempotent $e_- = 2^{-1}(1 - \omega) = \langle 2^{-1}, -2^{-1}\rangle$. -/
def eMinus : SplitComplex R := ⟨⅟(2 : R), -⅟(2 : R)⟩

/-- The positive null idempotent $e_+ = 2^{-1}(1 + \omega) = \langle 2^{-1}, 2^{-1}\rangle$. -/
def ePlus : SplitComplex R := ⟨⅟(2 : R), ⅟(2 : R)⟩

/-- Coordinate definition of `SplitComplex.eMinus`. -/
lemma eMinus_def : (eMinus : SplitComplex R) = ⟨⅟(2 : R), -⅟(2 : R)⟩ := rfl

/-- Coordinate definition of `SplitComplex.ePlus`. -/
lemma ePlus_def : (ePlus : SplitComplex R) = ⟨⅟(2 : R), ⅟(2 : R)⟩ := rfl

/-- Real component of the negative null idempotent `SplitComplex.eMinus`. -/
@[simp, grind =] lemma re_eMinus : (eMinus : SplitComplex R).re = ⅟(2 : R) := rfl

/-- Split-imaginary component of the negative null idempotent `SplitComplex.eMinus`. -/
@[simp, grind =] lemma im_eMinus : (eMinus : SplitComplex R).im = -⅟(2 : R) := rfl

/-- Real component of the positive null idempotent `SplitComplex.ePlus`. -/
@[simp, grind =] lemma re_ePlus : (ePlus : SplitComplex R).re = ⅟(2 : R) := rfl

/-- Split-imaginary component of the positive null idempotent `SplitComplex.ePlus`. -/
@[simp, grind =] lemma im_ePlus : (ePlus : SplitComplex R).im = ⅟(2 : R) := rfl

/-- Scalar-multiple presentation $e_- = 2^{-1} \cdot (1 - \omega)$. -/
lemma eMinus_eq_smul : (eMinus : SplitComplex R) = ⅟(2 : R) • (1 - QuadraticAlgebra.omega) := by
  ext <;> simp

/-- Scalar-multiple presentation $e_+ = 2^{-1} \cdot (1 + \omega)$. -/
lemma ePlus_eq_smul : (ePlus : SplitComplex R) = ⅟(2 : R) • (1 + QuadraticAlgebra.omega) := by
  ext <;> simp

/-- Under `SplitComplex.toNullCoordsAlgEquiv`, $e_-$ maps to $(1, 0)$. -/
lemma toNullCoordsAlgEquiv_eMinus :
    toNullCoordsAlgEquiv (eMinus : SplitComplex R) = (1, 0) := by
  ext
  · simp only [toNullCoordsAlgEquiv_apply, re_eMinus, im_eMinus, sub_neg_eq_add, ← two_mul,
      mul_invOf_self]
  · simp

/-- Under `SplitComplex.toNullCoordsAlgEquiv`, $e_+$ maps to $(0, 1)$. -/
lemma toNullCoordsAlgEquiv_ePlus :
    toNullCoordsAlgEquiv (ePlus : SplitComplex R) = (0, 1) := by
  ext
  · simp
  · simp only [toNullCoordsAlgEquiv_apply, re_ePlus, im_ePlus, ← two_mul, mul_invOf_self]

/-- The element `SplitComplex.eMinus` is idempotent: $e_- \cdot e_- = e_-$. -/
lemma isIdempotentElem_eMinus : IsIdempotentElem (eMinus : SplitComplex R) := by
  apply toNullCoordsAlgEquiv.injective
  rw [map_mul, toNullCoordsAlgEquiv_eMinus]
  ext <;> simp

/-- The element `SplitComplex.ePlus` is idempotent: $e_+ \cdot e_+ = e_+$. -/
lemma isIdempotentElem_ePlus : IsIdempotentElem (ePlus : SplitComplex R) := by
  apply toNullCoordsAlgEquiv.injective
  rw [map_mul, toNullCoordsAlgEquiv_ePlus]
  ext <;> simp

/-- The null idempotents sum to $1$: $e_- + e_+ = 1$. -/
lemma eMinus_add_ePlus : (eMinus : SplitComplex R) + ePlus = 1 := by
  apply toNullCoordsAlgEquiv.injective
  rw [map_add, map_one, toNullCoordsAlgEquiv_eMinus, toNullCoordsAlgEquiv_ePlus]
  ext <;> simp

/-- The null idempotents are orthogonal: $e_- \cdot e_+ = 0$. -/
lemma eMinus_mul_ePlus : (eMinus : SplitComplex R) * ePlus = 0 := by
  apply toNullCoordsAlgEquiv.injective
  rw [map_mul, map_zero, toNullCoordsAlgEquiv_eMinus, toNullCoordsAlgEquiv_ePlus]
  ext <;> simp

/-- The null idempotents are orthogonal: $e_+ \cdot e_- = 0$. -/
lemma ePlus_mul_eMinus : (ePlus : SplitComplex R) * eMinus = 0 := by
  rw [mul_comm, eMinus_mul_ePlus]

/-- Split-complex conjugation swaps $e_-$ to $e_+$. -/
lemma star_eMinus : star (eMinus : SplitComplex R) = ePlus := by ext <;> simp

/-- Split-complex conjugation swaps $e_+$ to $e_-$. -/
lemma star_ePlus : star (ePlus : SplitComplex R) = eMinus := by ext <;> simp

/-- Under `SplitComplex.toNullCoordsAlgEquiv`, the $R$-linear combination $u e_- + v e_+$ maps to
$(u, v)$. -/
lemma toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus (u v : R) :
    toNullCoordsAlgEquiv (u • (eMinus : SplitComplex R) + v • ePlus) = (u, v) := by
  rw [map_add, map_smul, map_smul, toNullCoordsAlgEquiv_eMinus, toNullCoordsAlgEquiv_ePlus]
  ext <;> simp

/-- Uniqueness of the Peirce decomposition along $e_-$ and $e_+$: an $R$-linear combination
$u e_- + v e_+$ equals $z \in \mathrm{SplitComplex}\,R$ iff $u = z.\mathrm{re} - z.\mathrm{im}$
and $v = z.\mathrm{re} + z.\mathrm{im}$. -/
theorem smul_eMinus_add_smul_ePlus_eq_iff (u v : R) (z : SplitComplex R) :
    u • (eMinus : SplitComplex R) + v • ePlus = z ↔ u = z.re - z.im ∧ v = z.re + z.im := by
  rw [← toNullCoordsAlgEquiv.injective.eq_iff, toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus,
    toNullCoordsAlgEquiv_apply, Prod.mk.injEq]

/-- Peirce decomposition of $z \in \mathrm{SplitComplex}\,R$ along $e_-$ and $e_+$:
$z = (z.\mathrm{re} - z.\mathrm{im}) e_- + (z.\mathrm{re} + z.\mathrm{im}) e_+$. -/
theorem eq_smul_eMinus_add_smul_ePlus (z : SplitComplex R) :
    z = (z.re - z.im) • eMinus + (z.re + z.im) • ePlus :=
  ((smul_eMinus_add_smul_ePlus_eq_iff _ _ z).mpr ⟨rfl, rfl⟩).symm

/-- Explicit power formula in `SplitComplex R` via $e_-$ and $e_+$:
$z^n = (z.\mathrm{re} - z.\mathrm{im})^n e_- + (z.\mathrm{re} + z.\mathrm{im})^n e_+$. -/
theorem pow_eq_smul_eMinus_add_smul_ePlus (z : SplitComplex R) (n : ℕ) :
    z ^ n = (z.re - z.im) ^ n • eMinus + (z.re + z.im) ^ n • ePlus := by
  apply toNullCoordsAlgEquiv.injective
  rw [map_pow, toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus]
  ext <;> simp

end InvertibleTwo

/-! ### 4. Null-coordinate isomorphism over fields of characteristic `≠ 2` -/

section Field

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Over any field $K$ with $2 \neq 0$, the null-coordinate map
$\psi + \omega s \mapsto (\psi - s, \psi + s)$ is a $K$-algebra isomorphism
`SplitComplex K ≃ₐ[K] K × K` with inverse
$(r_1, r_2) \mapsto \frac{r_2 + r_1}{2} + \omega \frac{r_2 - r_1}{2}$. -/
def toNullCoordsFieldAlgEquiv : SplitComplex K ≃ₐ[K] K × K where
  __ := toNullCoordsAlgHom
  invFun p := ⟨(p.2 + p.1) / 2, (p.2 - p.1) / 2⟩
  left_inv z := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext <;> dsimp [toNullCoordsAlgHom] <;> field_simp [h2] <;> ring
  right_inv p := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    ext <;> dsimp [toNullCoordsAlgHom] <;> field_simp [h2] <;> ring

/-- Explicit forward coordinate formula for `SplitComplex.toNullCoordsFieldAlgEquiv`. -/
lemma toNullCoordsFieldAlgEquiv_def (z : SplitComplex K) :
    toNullCoordsFieldAlgEquiv z = (z.re - z.im, z.re + z.im) := rfl

/-- Forward coordinate formula for `SplitComplex.toNullCoordsFieldAlgEquiv`. -/
@[simp, grind =]
lemma toNullCoordsFieldAlgEquiv_apply (z : SplitComplex K) :
    toNullCoordsFieldAlgEquiv z = (z.re - z.im, z.re + z.im) := rfl

/-- Underlying homomorphism of `SplitComplex.toNullCoordsFieldAlgEquiv`. -/
lemma toNullCoordsFieldAlgEquiv_toAlgHom :
    (toNullCoordsFieldAlgEquiv.toAlgHom : SplitComplex K →ₐ[K] K × K) = toNullCoordsAlgHom := rfl

/-- Inverse coordinate formula for `SplitComplex.toNullCoordsFieldAlgEquiv`. -/
@[simp, grind =]
lemma toNullCoordsFieldAlgEquiv_symm_apply (p : K × K) :
    toNullCoordsFieldAlgEquiv.symm p = ⟨(p.2 + p.1) / 2, (p.2 - p.1) / 2⟩ := rfl

/-- `SplitComplex.toNullCoordsFieldAlgEquiv` intertwines `star` with `Prod.swap`. -/
lemma toNullCoordsFieldAlgEquiv_star (z : SplitComplex K) :
    toNullCoordsFieldAlgEquiv (star z) = Prod.swap (toNullCoordsFieldAlgEquiv z) :=
  toNullCoordsAlgHom_star z

/-- The norm of $z$ equals the product of its coordinates under `toNullCoordsFieldAlgEquiv`. -/
lemma norm_eq_mul_toNullCoordsFieldAlgEquiv (z : SplitComplex K) :
    QuadraticAlgebra.norm z =
      (toNullCoordsFieldAlgEquiv z).1 * (toNullCoordsFieldAlgEquiv z).2 :=
  norm_eq_sub_mul_add z

/-- The trace of $z$ equals the sum of its coordinates under `toNullCoordsFieldAlgEquiv`. -/
lemma trace_eq_add_toNullCoordsFieldAlgEquiv (z : SplitComplex K) :
    QuadraticAlgebra.trace z =
      (toNullCoordsFieldAlgEquiv z).1 + (toNullCoordsFieldAlgEquiv z).2 :=
  trace_eq_add_toNullCoordsAlgHom z

end Field

/-! ### 5. Unit-group splitting, hyperbolic parametrization, and unitary group -/

section Unitary

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- Over a commutative ring $R$ with `2` invertible, `SplitComplex.toNullCoordsAlgEquiv` induces
a multiplicative isomorphism `(SplitComplex R)ˣ ≃* Rˣ × Rˣ`. -/
def unitsEquivProd : (SplitComplex R)ˣ ≃* Rˣ × Rˣ :=
  (Units.mapEquiv toNullCoordsAlgEquiv.toMulEquiv).trans MulEquiv.prodUnits

/-- Definitional unfolding of `SplitComplex.unitsEquivProd`. -/
lemma unitsEquivProd_def :
    unitsEquivProd (R := R) =
      (Units.mapEquiv toNullCoordsAlgEquiv.toMulEquiv).trans MulEquiv.prodUnits := rfl

/-- First coordinate of `SplitComplex.unitsEquivProd u` in `R`. -/
@[simp, grind =]
lemma unitsEquivProd_apply_fst (u : (SplitComplex R)ˣ) :
    ((unitsEquivProd u).1 : R) = (u : SplitComplex R).re - (u : SplitComplex R).im := rfl

/-- Second coordinate of `SplitComplex.unitsEquivProd u` in `R`. -/
@[simp, grind =]
lemma unitsEquivProd_apply_snd (u : (SplitComplex R)ˣ) :
    ((unitsEquivProd u).2 : R) = (u : SplitComplex R).re + (u : SplitComplex R).im := rfl

/-- Underlying split-complex element of `SplitComplex.unitsEquivProd.symm p`. -/
@[simp, grind =]
lemma coe_unitsEquivProd_symm_apply (p : Rˣ × Rˣ) :
    (unitsEquivProd.symm p : SplitComplex R) =
      ⟨⅟(2 : R) * ((p.2 : R) + (p.1 : R)), ⅟(2 : R) * ((p.2 : R) - (p.1 : R))⟩ := rfl

/-- Hyperbolic parametrization $u \mapsto \frac{u + u^{-1}}{2} + \frac{u - u^{-1}}{2}\,\omega$
from $R^\times$ into `SplitComplex R` when `2` is invertible. -/
def hyperbolicParam (u : Rˣ) : SplitComplex R :=
  ⟨⅟(2 : R) * ((u : R) + (u⁻¹ : Rˣ)), ⅟(2 : R) * ((u : R) - (u⁻¹ : Rˣ))⟩

/-- Definitional unfolding of `SplitComplex.hyperbolicParam`. -/
lemma hyperbolicParam_def (u : Rˣ) :
    hyperbolicParam u =
      ⟨⅟(2 : R) * ((u : R) + (u⁻¹ : Rˣ)), ⅟(2 : R) * ((u : R) - (u⁻¹ : Rˣ))⟩ := rfl

/-- Real coordinate of `SplitComplex.hyperbolicParam u`. -/
@[simp, grind =]
lemma re_hyperbolicParam (u : Rˣ) :
    (hyperbolicParam u).re = ⅟(2 : R) * ((u : R) + (u⁻¹ : Rˣ)) := rfl

/-- Imaginary coordinate of `SplitComplex.hyperbolicParam u`. -/
@[simp, grind =]
lemma im_hyperbolicParam (u : Rˣ) :
    (hyperbolicParam u).im = ⅟(2 : R) * ((u : R) - (u⁻¹ : Rˣ)) := rfl

/-- In null coordinates, `SplitComplex.hyperbolicParam u` equals `(u⁻¹, u)`. -/
lemma toNullCoordsAlgEquiv_hyperbolicParam (u : Rˣ) :
    toNullCoordsAlgEquiv (hyperbolicParam u) = (((u⁻¹ : Rˣ) : R), (u : R)) := by
  ext
  · change ⅟(2 : R) * ((u : R) + (u⁻¹ : Rˣ)) - ⅟(2 : R) * ((u : R) - (u⁻¹ : Rˣ)) = (u⁻¹ : Rˣ)
    linear_combination ((u⁻¹ : Rˣ) : R) * invOf_mul_self (2 : R)
  · change ⅟(2 : R) * ((u : R) + (u⁻¹ : Rˣ)) + ⅟(2 : R) * ((u : R) - (u⁻¹ : Rˣ)) = (u : R)
    linear_combination (u : R) * invOf_mul_self (2 : R)

/-- `SplitComplex.hyperbolicParam` maps $1 \in R^\times$ to $1 \in \mathrm{SplitComplex}\,R$. -/
lemma hyperbolicParam_one : hyperbolicParam (1 : Rˣ) = 1 := by
  apply toNullCoordsAlgEquiv.injective
  rw [toNullCoordsAlgEquiv_hyperbolicParam, map_one]; simp

/-- Every value of `SplitComplex.hyperbolicParam` has quadratic norm $1$. -/
lemma norm_hyperbolicParam (u : Rˣ) : QuadraticAlgebra.norm (hyperbolicParam u) = 1 := by
  rw [norm_eq_mul_toNullCoordsAlgEquiv, toNullCoordsAlgEquiv_hyperbolicParam]
  exact Units.inv_mul u

/-- Every value of `SplitComplex.hyperbolicParam` lies in `unitary (SplitComplex R)`. -/
lemma hyperbolicParam_mem_unitary (u : Rˣ) : hyperbolicParam u ∈ unitary (SplitComplex R) :=
  QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp (norm_hyperbolicParam u)

/-- `SplitComplex.hyperbolicParam` is multiplicative on $R^\times$. -/
lemma hyperbolicParam_mul (u v : Rˣ) :
    hyperbolicParam (u * v) = hyperbolicParam u * hyperbolicParam v := by
  apply toNullCoordsAlgEquiv.injective
  rw [map_mul, toNullCoordsAlgEquiv_hyperbolicParam, toNullCoordsAlgEquiv_hyperbolicParam,
    toNullCoordsAlgEquiv_hyperbolicParam]
  ext <;> simp [mul_comm]

/-- `SplitComplex.hyperbolicParam` intertwines unit inversion with split-complex conjugation. -/
lemma hyperbolicParam_inv (u : Rˣ) : hyperbolicParam u⁻¹ = star (hyperbolicParam u) := by
  apply toNullCoordsAlgEquiv.injective
  rw [toNullCoordsAlgEquiv_star, toNullCoordsAlgEquiv_hyperbolicParam,
    toNullCoordsAlgEquiv_hyperbolicParam, inv_inv]
  rfl

/-- Over a commutative ring $R$ in which $2$ is invertible, `unitary (SplitComplex R)` is
multiplicatively isomorphic to $R^\times$ via $u \mapsto u.\mathrm{re} + u.\mathrm{im}$, with
inverse `SplitComplex.hyperbolicParam`. -/
def unitaryMulEquivUnits : unitary (SplitComplex R) ≃* Rˣ where
  toFun u :=
    { val := u.val.re + u.val.im
      inv := u.val.re - u.val.im
      val_inv := by rw [mul_comm]; exact (mem_unitary_iff u.val).mp u.property
      inv_val := (mem_unitary_iff u.val).mp u.property }
  invFun v := ⟨hyperbolicParam v, hyperbolicParam_mem_unitary v⟩
  left_inv u := by
    apply Subtype.ext; apply toNullCoordsAlgEquiv.injective
    rw [toNullCoordsAlgEquiv_hyperbolicParam, toNullCoordsAlgEquiv_apply]; rfl
  right_inv v := by
    apply Units.ext
    simpa [toNullCoordsAlgEquiv_apply] using
      congrArg Prod.snd (toNullCoordsAlgEquiv_hyperbolicParam v)
  map_mul' u w := by
    apply Units.ext
    simpa [toNullCoordsAlgHom_apply] using
      congrArg Prod.snd (map_mul (toNullCoordsAlgHom (R := R)) u.val w.val)

/-- Underlying scalar formula for `SplitComplex.unitaryMulEquivUnits`. -/
lemma unitaryMulEquivUnits_def (u : unitary (SplitComplex R)) :
    (unitaryMulEquivUnits u : R) = u.val.re + u.val.im := rfl

/-- Underlying scalar value of `SplitComplex.unitaryMulEquivUnits u`. -/
@[simp, grind =]
lemma val_unitaryMulEquivUnits (u : unitary (SplitComplex R)) :
    (unitaryMulEquivUnits u : R) = u.val.re + u.val.im := rfl

/-- Underlying scalar value of `(SplitComplex.unitaryMulEquivUnits u)⁻¹`. -/
@[simp, grind =]
lemma val_inv_unitaryMulEquivUnits (u : unitary (SplitComplex R)) :
    (((unitaryMulEquivUnits u)⁻¹ : Rˣ) : R) = u.val.re - u.val.im := rfl

/-- Underlying split-complex element of `SplitComplex.unitaryMulEquivUnits.symm v`. -/
@[simp, grind =]
lemma val_unitaryMulEquivUnits_symm (v : Rˣ) :
    (unitaryMulEquivUnits.symm v : SplitComplex R) = hyperbolicParam v := rfl

/-- Under `SplitComplex.unitsEquivProd`, a hyperbolic norm-one element $z$ maps to the
anti-diagonal pair $((unitaryMulEquivUnits\,z)^{-1}, unitaryMulEquivUnits\,z)$. -/
theorem unitsEquivProd_toUnits (z : unitary (SplitComplex R)) :
    unitsEquivProd (Unitary.toUnits z) =
      ((unitaryMulEquivUnits z)⁻¹, unitaryMulEquivUnits z) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> simp

end Unitary

/-! ### 6. Norm-1 elements and units in `SplitComplex ℤ` -/

section IntUnits

/-- An integer split-complex number has norm $1$ iff it equals $1$ or $-1$. -/
theorem norm_eq_one_int_iff (z : SplitComplex ℤ) :
    QuadraticAlgebra.norm z = 1 ↔ z = 1 ∨ z = -1 := by
  rw [norm_eq_sub_mul_add]
  constructor
  · intro h
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact QuadraticAlgebra.ext (by simp only [QuadraticAlgebra.re_one]; linarith)
        (by simp only [QuadraticAlgebra.im_one]; linarith)
    · right
      exact QuadraticAlgebra.ext
        (by simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]; linarith)
        (by simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one]; linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- An integer split-complex number has norm $-1$ iff it equals $\omega$ or $-\omega$. -/
theorem norm_eq_neg_one_int_iff (z : SplitComplex ℤ) :
    QuadraticAlgebra.norm z = -1 ↔ z = QuadraticAlgebra.omega ∨ z = -QuadraticAlgebra.omega := by
  rw [norm_eq_sub_mul_add]
  constructor
  · intro h
    have h' : (z.im - z.re) * (z.re + z.im) = 1 := by linarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact QuadraticAlgebra.ext (by simp only [QuadraticAlgebra.re_omega]; linarith)
        (by simp only [QuadraticAlgebra.im_omega]; linarith)
    · right
      exact QuadraticAlgebra.ext
        (by simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_omega]; linarith)
        (by simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_omega]; linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- The units of `SplitComplex ℤ` are precisely $\pm 1$ and $\pm \omega$. -/
theorem isUnit_int_iff (z : SplitComplex ℤ) :
    IsUnit z ↔
      z = 1 ∨ z = -1 ∨ z = QuadraticAlgebra.omega ∨ z = -QuadraticAlgebra.omega := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff, norm_eq_one_int_iff,
    norm_eq_neg_one_int_iff, or_assoc]

end IntUnits

/-! ### 7. Characteristic two (`2 = 0`) and reducedness -/

section CharTwoAndReduced

variable {R : Type*} [CommRing R]

/-- When $2 = 0$ in a commutative ring $R$, `SplitComplex R` is isomorphic as an $R$-algebra to
`DualNumber R`, sending $\psi + \omega s \mapsto (\psi + s) + s\varepsilon$ and
$\omega \mapsto 1 + \varepsilon$, realized via `QuadraticAlgebra.algEquivDualNumberOfDoubleRoot`
at $r = 1$. -/
def algEquivDualNumberOfTwoEqZero (h2 : (2 : R) = 0) : SplitComplex R ≃ₐ[R] DualNumber R :=
  QuadraticAlgebra.algEquivDualNumberOfDoubleRoot (1 : R)
    (by rw [one_pow]; linear_combination h2) (by rw [mul_one, h2])

/-- Presentation of `SplitComplex.algEquivDualNumberOfTwoEqZero` via
`QuadraticAlgebra.algEquivDualNumberOfDoubleRoot` at $r = 1$. -/
lemma algEquivDualNumberOfTwoEqZero_def (h2 : (2 : R) = 0) :
    algEquivDualNumberOfTwoEqZero h2 =
      QuadraticAlgebra.algEquivDualNumberOfDoubleRoot (1 : R)
        (by rw [one_pow]; linear_combination h2) (by rw [mul_one, h2]) := rfl

/-- Explicit forward coordinate formula for `SplitComplex.algEquivDualNumberOfTwoEqZero`:
$\psi + \omega s \mapsto (\psi + s) + s\varepsilon$. -/
@[simp, grind =]
lemma algEquivDualNumberOfTwoEqZero_apply (h2 : (2 : R) = 0) (z : SplitComplex R) :
    algEquivDualNumberOfTwoEqZero h2 z =
      TrivSqZeroExt.inl (z.re + z.im) + z.im • DualNumber.eps := by
  ext <;> simp [algEquivDualNumberOfTwoEqZero_def]

/-- Scalar coordinate of `SplitComplex.algEquivDualNumberOfTwoEqZero`:
the first component of the image of $z$ is $z.\mathrm{re} + z.\mathrm{im}$. -/
lemma fst_algEquivDualNumberOfTwoEqZero (h2 : (2 : R) = 0) (z : SplitComplex R) :
    (algEquivDualNumberOfTwoEqZero h2 z).fst = z.re + z.im := by
  simp

/-- Dual coordinate of `SplitComplex.algEquivDualNumberOfTwoEqZero`:
the second component of the image of $z$ is $z.\mathrm{im}$. -/
lemma snd_algEquivDualNumberOfTwoEqZero (h2 : (2 : R) = 0) (z : SplitComplex R) :
    (algEquivDualNumberOfTwoEqZero h2 z).snd = z.im := by
  simp

/-- Explicit inverse coordinate formula for `SplitComplex.algEquivDualNumberOfTwoEqZero`:
$x + y\varepsilon \mapsto (x + y) + \omega y$. -/
@[simp, grind =]
lemma algEquivDualNumberOfTwoEqZero_symm_apply (h2 : (2 : R) = 0) (x : DualNumber R) :
    (algEquivDualNumberOfTwoEqZero h2).symm x = ⟨x.fst + x.snd, x.snd⟩ := by
  rw [algEquivDualNumberOfTwoEqZero_def,
    QuadraticAlgebra.algEquivDualNumberOfDoubleRoot_symm_apply, one_mul]
  ext
  · linear_combination -x.snd * h2
  · rfl

/-- When $2 = 0$ in $R$, `SplitComplex.algEquivDualNumberOfTwoEqZero` sends $\omega$ to
$1 + \varepsilon$. -/
lemma algEquivDualNumberOfTwoEqZero_omega (h2 : (2 : R) = 0) :
    algEquivDualNumberOfTwoEqZero h2 (QuadraticAlgebra.omega : SplitComplex R) =
      1 + DualNumber.eps := by
  simp

/-- When $2 = 0$ in $R$, the inverse of `SplitComplex.algEquivDualNumberOfTwoEqZero` sends
$\varepsilon$ to $1 + \omega$. -/
lemma algEquivDualNumberOfTwoEqZero_symm_eps (h2 : (2 : R) = 0) :
    (algEquivDualNumberOfTwoEqZero h2).symm DualNumber.eps =
      (1 + QuadraticAlgebra.omega : SplitComplex R) := by
  ext <;> simp

/-- When $2 = 0$ in a commutative ring $R$, the element $1 + \omega \in \mathrm{SplitComplex}\,R$
squares to $0$. -/
lemma one_add_omega_sq_of_two_eq_zero (h2 : (2 : R) = 0) :
    (1 + QuadraticAlgebra.omega : SplitComplex R) ^ 2 = 0 := by
  rw [← algEquivDualNumberOfTwoEqZero_symm_eps h2, ← map_pow, DualNumber.eps_pow_two, map_zero]

/-- When $2 = 0$ in a commutative ring $R$, an element $z \in \mathrm{SplitComplex}\,R$ is nilpotent
iff $z.\mathrm{re} + z.\mathrm{im}$ is nilpotent in $R$. -/
lemma isNilpotent_iff_of_two_eq_zero (h2 : (2 : R) = 0) (z : SplitComplex R) :
    IsNilpotent z ↔ IsNilpotent (z.re + z.im) := by
  rw [← IsNilpotent.map_iff (algEquivDualNumberOfTwoEqZero h2).injective,
    TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst, fst_algEquivDualNumberOfTwoEqZero]

/-- Over a reduced commutative ring $R$ with $2 = 0$, an element $z \in \mathrm{SplitComplex}\,R$
is nilpotent iff $z.\mathrm{re} = z.\mathrm{im}$. -/
lemma isNilpotent_iff_re_eq_im_of_two_eq_zero [IsReduced R] (h2 : (2 : R) = 0)
    (z : SplitComplex R) : IsNilpotent z ↔ z.re = z.im := by
  rw [isNilpotent_iff_of_two_eq_zero h2, isNilpotent_iff_eq_zero]
  exact ⟨fun h ↦ by linear_combination h - z.im * h2, fun h ↦ by linear_combination h + z.im * h2⟩

/-- Over any nontrivial commutative ring $R$ with $2 = 0$, `SplitComplex R` is not reduced. -/
theorem not_isReduced_of_two_eq_zero [Nontrivial R] (h2 : (2 : R) = 0) :
    ¬ IsReduced (SplitComplex R) :=
  QuadraticAlgebra.not_isReduced_of_double_root (1 : R)
    (by rw [one_pow]; linear_combination h2) (by rw [mul_one, h2])

/-- Over a reduced commutative ring $R$ in which $2$ is regular, `SplitComplex R` is reduced. -/
theorem isReduced_of_isRegular_two [IsReduced R] (h2 : IsRegular (2 : R)) :
    IsReduced (SplitComplex R) :=
  isReduced_of_injective (toNullCoordsAlgHom (R := R)) (toNullCoordsAlgHom_injective_iff.mpr h2)

/-- Over an arbitrary commutative ring $R$, `SplitComplex R` is reduced iff $R$ is reduced and
$2$ is regular in $R$. -/
theorem isReduced_iff : IsReduced (SplitComplex R) ↔ IsReduced R ∧ IsRegular (2 : R) := by
  constructor
  · intro hred
    have hR : IsReduced R :=
      isReduced_of_injective (algebraMap R (SplitComplex R))
        (fun a b hab ↦ congrArg QuadraticAlgebra.re hab)
    have hleft : IsLeftRegular (2 : R) := by
      intro a b hab
      have hsub : 2 * (a - b) = 0 := by linear_combination hab
      have hsq : (⟨a - b, a - b⟩ : SplitComplex R) ^ 2 = 0 := by
        ext
        · simp only [sq, QuadraticAlgebra.re_mul, one_mul, QuadraticAlgebra.re_zero]
          linear_combination (a - b) * hsub
        · simp only [sq, QuadraticAlgebra.im_mul, zero_mul, add_zero, QuadraticAlgebra.im_zero]
          linear_combination (a - b) * hsub
      have hzero : (⟨a - b, a - b⟩ : SplitComplex R) = 0 := IsReduced.eq_zero _ ⟨2, hsq⟩
      exact sub_eq_zero.mp (congrArg QuadraticAlgebra.re hzero)
    exact ⟨hR, ⟨hleft, fun a b hab ↦ hleft (by simpa [mul_comm] using hab)⟩⟩
  · rintro ⟨hR, h2⟩
    exact isReduced_of_isRegular_two h2

end CharTwoAndReduced

/-! ### 8. Concrete nontrivial witnesses over `ℤ`, `ℚ`, and `ZMod 2` -/

section Witnesses

/-- Concrete nontrivial witness over `ℤ`: `toNullCoordsAlgHom` is injective but not surjective
(missing `(1, 0)`), `SplitComplex ℤ` is reduced, `ω` is a unit, and `1 + ω` is not a unit. -/
theorem splitComplex_int_witness :
    Function.Injective (toNullCoordsAlgHom (R := ℤ)) ∧
      ¬ Function.Surjective (toNullCoordsAlgHom (R := ℤ)) ∧
      ((1 : ℤ), (0 : ℤ)) ∉ (toNullCoordsAlgHom (R := ℤ)).range ∧
      IsReduced (SplitComplex ℤ) ∧
      IsUnit (QuadraticAlgebra.omega : SplitComplex ℤ) ∧
      ¬ IsUnit (1 + QuadraticAlgebra.omega : SplitComplex ℤ) := by
  have hreg : IsRegular (2 : ℤ) := IsRegular.of_ne_zero (by norm_num)
  have hnu : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; norm_num
  refine ⟨toNullCoordsAlgHom_injective_iff.mpr hreg,
    fun h ↦ hnu (toNullCoordsAlgHom_surjective_iff.mp h), ?_,
    isReduced_of_isRegular_two hreg, ?_, ?_⟩
  · rw [mem_range_toNullCoordsAlgHom_iff]; norm_num
  · rw [isUnit_int_iff]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [isUnit_iff_re_sq_sub_im_sq_isUnit]; norm_num

/-- Concrete nontrivial witness over `ℚ`: `toNullCoordsAlgHom` is bijective, the orthogonal
idempotents `eMinus` and `ePlus` are distinct and nonzero, and `unitaryMulEquivUnits.symm` maps
the unit `2 : ℚˣ` to the nontrivial norm-$1$ element `⟨5 / 4, 3 / 4⟩`. -/
theorem splitComplex_rat_witness :
    Function.Bijective (toNullCoordsAlgHom (R := ℚ)) ∧
      (eMinus : SplitComplex ℚ) ≠ 0 ∧
      (ePlus : SplitComplex ℚ) ≠ 0 ∧
      (eMinus : SplitComplex ℚ) ≠ ePlus ∧
      (eMinus : SplitComplex ℚ) * ePlus = 0 ∧
      (unitaryMulEquivUnits.symm (Units.mk0 (2 : ℚ) two_ne_zero) : SplitComplex ℚ) =
        ⟨5 / 4, 3 / 4⟩ := by
  refine ⟨toNullCoordsAlgHom_bijective_iff.mpr (isUnit_iff_ne_zero.mpr two_ne_zero),
    ?_, ?_, ?_, eMinus_mul_ePlus, ?_⟩
  · intro h; have hre := congrArg QuadraticAlgebra.re h; simp at hre
  · intro h; have hre := congrArg QuadraticAlgebra.re h; simp at hre
  · intro h; have him := congrArg QuadraticAlgebra.im h
    simp only [im_eMinus, im_ePlus] at him; norm_num at him
  · ext <;>
      simp only [val_unitaryMulEquivUnits_symm, re_hyperbolicParam, im_hyperbolicParam,
        Units.val_mk0, Units.val_inv_eq_inv_val] <;>
      norm_num

/-- Concrete nontrivial witness over `ZMod 2`: `algEquivDualNumberOfTwoEqZero` sends `ω` to
`1 + ε`, the element `1 + ω` is nonzero yet squares to `0`, and `SplitComplex (ZMod 2)` is not
reduced. -/
theorem splitComplex_zmod_two_witness :
    algEquivDualNumberOfTwoEqZero (R := ZMod 2) CharTwo.two_eq_zero
        (QuadraticAlgebra.omega : SplitComplex (ZMod 2)) = 1 + DualNumber.eps ∧
      (1 + QuadraticAlgebra.omega : SplitComplex (ZMod 2)) ≠ 0 ∧
      (1 + QuadraticAlgebra.omega : SplitComplex (ZMod 2)) ^ 2 = 0 ∧
      ¬ IsReduced (SplitComplex (ZMod 2)) := by
  have h2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  refine ⟨algEquivDualNumberOfTwoEqZero_omega h2, ?_, one_add_omega_sq_of_two_eq_zero h2,
    not_isReduced_of_two_eq_zero h2⟩
  intro h; have hre := congrArg QuadraticAlgebra.re h; simp at hre

end Witnesses

end SplitComplex
