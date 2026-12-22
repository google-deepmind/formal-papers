module

public import PaperLib.RingTheory.PolynomialLaw.Basic
public import Mathlib.Algebra.GradedMonoid
public import TauCeti.RingTheory.PolynomialLaw.Power

/-!
# Algebra and Graded Monoid Structures on Algebra-Valued Polynomial Laws

For an associative unital `R`-algebra `A`, pointwise multiplication on each scalar extension
`S ⊗[R] A` and multiplicative identity `1 = PolynomialLaw.const R M 1` equip `M →ₚₗ[R] A` with
semiring, commutative semiring, ring, commutative ring, and `R`-algebra structures, together with an
`ℕ`-graded monoid structure on `PolynomialLaw.homogeneousSubmodule R M A`.

## Main declarations

* `PolynomialLaw.instSemiring`, `PolynomialLaw.instCommSemiring`, `PolynomialLaw.instRing`,
  `PolynomialLaw.instCommRing`, `PolynomialLaw.instAlgebra`: pointwise ring and `R`-algebra
  structures on `M →ₚₗ[R] A` for an associative `R`-algebra `A`, bridged to `PolynomialLaw.power`
  via `PolynomialLaw.power_comp_eq_pow`.
* `PolynomialLaw.groundAlgHom`, `PolynomialLaw.compRightAlgHom`: `R`-algebra homomorphisms of ground
  evaluation and precomposition.
* `PolynomialLaw.IsHomogeneousOfDegree.mul`, `PolynomialLaw.IsHomogeneousOfDegree.pow`,
  `PolynomialLaw.instGradedMonoidHomogeneousSubmodule`: graded multiplicativity and the `ℕ`-graded
  monoid structure on `PolynomialLaw.homogeneousSubmodule R M A`.

## References

* Francesca Balestrieri, *Degrees of closed points on hypersurfaces*, arXiv:2304.04562 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

open TensorProduct

namespace PolynomialLaw

/-! ### Algebra and graded monoid structure on `M →ₚₗ[R] A` -/

section AlgebraSemiring

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {A : Type*} [Semiring A] [Algebra R A]

/-- The multiplicative identity polynomial law `1 = const R M 1` into an `R`-algebra `A`. -/
instance instOne : One (M →ₚₗ[R] A) where
  one := const R M 1

theorem one_def : (1 : M →ₚₗ[R] A) = const R M 1 :=
  (rfl)

@[simp, grind =]
theorem const_one_eq_one : const R M (1 : A) = 1 :=
  (rfl)

/-- The component of `1 : M →ₚₗ[R] A` at a commutative `R`-algebra `S : Type u` is the constant
function `1`. -/
@[grind =]
theorem toFun'_one (S : Type u) [CommSemiring S] [Algebra R S] :
    (1 : M →ₚₗ[R] A).toFun' S = 1 := by
  ext x
  rw [one_def, const_toFun', Pi.one_apply, Algebra.TensorProduct.one_def]

/-- The component of `1 : M →ₚₗ[R] A` at an `R`-algebra in any universe is the constant function
`1`. -/
@[simp, grind =]
theorem toFun_one (S : Type*) [CommSemiring S] [Algebra R S] :
    (1 : M →ₚₗ[R] A).toFun S = 1 := by
  ext x
  exact const_toFun 1 S x

/-- Pointwise multiplication of polynomial laws valued in an associative `R`-algebra `A`. -/
instance instMul : Mul (M →ₚₗ[R] A) where
  mul f g :=
    { toFun' S _ _ x := f.toFun' S x * g.toFun' S x
      isCompat' φ := funext fun x ↦
        (map_mul (Algebra.TensorProduct.map φ (AlgHom.id R A)) (f.toFun' _ x) (g.toFun' _ x)).trans
          (congrArg₂ (· * ·) (f.isCompat_apply' φ x) (g.isCompat_apply' φ x)) }

theorem mul_def (f g : M →ₚₗ[R] A) (S : Type u) [CommSemiring S] [Algebra R S] :
    (f * g).toFun' S = f.toFun' S * g.toFun' S :=
  (rfl)

/-- Pointwise multiplication formula for `(f * g).toFun' S` at a commutative `R`-algebra
`S : Type u`. -/
@[grind =]
theorem toFun'_mul (f g : M →ₚₗ[R] A) (S : Type u) [CommSemiring S] [Algebra R S]
    (x : S ⊗[R] M) :
    (f * g).toFun' S x = f.toFun' S x * g.toFun' S x :=
  (rfl)

@[grind =]
theorem toFun_mul_apply (f g : M →ₚₗ[R] A) (S : Type*) [CommSemiring S] [Algebra R S]
    (x : S ⊗[R] M) :
    (f * g).toFun S x = f.toFun S x * g.toFun S x := by
  obtain ⟨k, φ, p, rfl⟩ := exists_lift x
  rw [← isCompat_apply, ← toFun'_eq_toFun, mul_def, Pi.mul_apply, toFun'_eq_toFun, toFun'_eq_toFun]
  exact (map_mul (Algebra.TensorProduct.map φ (AlgHom.id R A)) _ _).trans
    (congrArg₂ (· * ·) (f.isCompat_apply φ p) (g.isCompat_apply φ p))

/-- The component of `f * g` at an `R`-algebra in any universe is the pointwise product of the
components of `f` and `g`. -/
@[simp, grind =]
theorem toFun_mul (f g : M →ₚₗ[R] A) (S : Type*) [CommSemiring S] [Algebra R S] :
    (f * g).toFun S = f.toFun S * g.toFun S :=
  funext (toFun_mul_apply f g S)

@[simp, grind =]
theorem const_mul (a₁ a₂ : A) : const R M (a₁ * a₂) = const R M a₁ * const R M a₂ := by
  ext S _ _ x
  simp [const_toFun']

/-- Natural-number cast into `M →ₚₗ[R] A` via `const R M`. -/
instance instNatCast : NatCast (M →ₚₗ[R] A) where
  natCast n := const R M n

/-- Natural-number powers on `M →ₚₗ[R] A`, acting by `x ↦ f.toFun' S x ^ d` on each scalar
extension. -/
instance instPow : Pow (M →ₚₗ[R] A) ℕ where
  pow f d :=
    { toFun' S _ _ x := f.toFun' S x ^ d
      isCompat' φ := funext fun x ↦
        (map_pow (Algebra.TensorProduct.map φ (AlgHom.id R A)) (f.toFun' _ x) d).trans
          (congrArg (· ^ d) (f.isCompat_apply' φ x)) }

/-- Pointwise power formula for `(f ^ d).toFun' S` at a commutative `R`-algebra `S : Type u`. -/
@[grind =]
theorem pow_toFun' (f : M →ₚₗ[R] A) (d : ℕ) (S : Type u) [CommSemiring S] [Algebra R S]
    (x : S ⊗[R] M) :
    (f ^ d).toFun' S x = f.toFun' S x ^ d :=
  (rfl)

/-- Associative semiring structure on `M →ₚₗ[R] A` for an associative `R`-algebra `A`. -/
instance instSemiring : Semiring (M →ₚₗ[R] A) where
  toAddCommMonoid := inferInstance
  natCast n := const R M n
  natCast_zero := by
    change const R M ((0 : ℕ) : A) = 0
    rw [Nat.cast_zero, const_zero]
  natCast_succ n := by
    change const R M ((n + 1 : ℕ) : A) = const R M (n : A) + 1
    rw [Nat.cast_add, Nat.cast_one, const_add, const_one_eq_one]
  npow d f := f ^ d
  npow_zero f := by
    ext S _ _ x
    rw [pow_toFun', toFun'_one, Pi.one_apply, pow_zero]
  npow_succ d f := by
    ext S _ _ x
    exact pow_succ (f.toFun' S x) d
  left_distrib f g h := by
    ext S _ _ x
    exact mul_add (f.toFun' S x) (g.toFun' S x) (h.toFun' S x)
  right_distrib f g h := by
    ext S _ _ x
    exact add_mul (f.toFun' S x) (g.toFun' S x) (h.toFun' S x)
  zero_mul f := by
    ext S _ _ x
    exact zero_mul (f.toFun' S x)
  mul_zero f := by
    ext S _ _ x
    exact mul_zero (f.toFun' S x)
  mul_assoc f g h := by
    ext S _ _ x
    exact mul_assoc (f.toFun' S x) (g.toFun' S x) (h.toFun' S x)
  one_mul f := by
    ext S _ _ x
    rw [mul_def, Pi.mul_apply, toFun'_one, Pi.one_apply, one_mul]
  mul_one f := by
    ext S _ _ x
    rw [mul_def, Pi.mul_apply, toFun'_one, Pi.one_apply, mul_one]

/-- The component of `f ^ d` at an `R`-algebra in any universe raises `f.toFun S x` to the `d`th
power. -/
@[simp, grind =]
theorem pow_toFun (f : M →ₚₗ[R] A) (d : ℕ) (S : Type*) [CommSemiring S] [Algebra R S]
    (x : S ⊗[R] M) :
    (f ^ d).toFun S x = f.toFun S x ^ d := by
  induction d with
  | zero => simp
  | succ d ih => simp [pow_succ, ih]

/-- `R`-algebra structure on `M →ₚₗ[R] A` via constant polynomial laws `const R M ∘ algebraMap R A`,
compatible with the existing `R`-module structure. -/
instance instAlgebra : Algebra R (M →ₚₗ[R] A) where
  algebraMap :=
    { toFun r := const R M (algebraMap R A r)
      map_one' := by rw [map_one, const_one_eq_one]
      map_mul' r₁ r₂ := by rw [map_mul, const_mul]
      map_zero' := by rw [map_zero, const_zero]
      map_add' r₁ r₂ := by rw [map_add, const_add] }
  commutes' r f := by
    ext S _ _ x
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_def, Pi.mul_apply,
      const_toFun']
    rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.commutes]
  smul_def' r f := by
    ext S _ _ x
    simp only [smul_def, Pi.smul_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_def,
      Pi.mul_apply, const_toFun']
    rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.smul_def]

@[simp, grind =]
theorem algebraMap_eq_const (r : R) :
    algebraMap R (M →ₚₗ[R] A) r = const R M (algebraMap R A r) :=
  (rfl)

@[simp, grind =]
theorem ground_one : (1 : M →ₚₗ[R] A).ground = 1 := by
  ext m
  exact ground_const 1 m

@[simp, grind =]
theorem ground_mul (f g : M →ₚₗ[R] A) : (f * g).ground = f.ground * g.ground := by
  ext m
  rw [Pi.mul_apply, ground_apply, mul_def, Pi.mul_apply,
    ← one_tmul_ground_apply' (f := f), ← one_tmul_ground_apply' (f := g),
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.lid_tmul, _root_.one_smul]

@[simp, grind =]
theorem ground_pow (f : M →ₚₗ[R] A) (d : ℕ) : (f ^ d).ground = f.ground ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, ground_one]
  | succ d ih => rw [pow_succ, pow_succ, ground_mul, ih]

/-- Composing `TauCeti`'s `PolynomialLaw.power R A d` with `f : M →ₚₗ[R] A` yields `f ^ d`. -/
@[simp, grind =]
theorem power_comp_eq_pow (d : ℕ) (f : M →ₚₗ[R] A) :
    (power R A d).comp f = f ^ d := by
  ext S _ _ x
  rw [comp_toFun', Function.comp_apply, power_toFun', pow_toFun']

/-- `PolynomialLaw.power R A d` is the `d`th power of `PolynomialLaw.id` in the algebra
`A →ₚₗ[R] A`. -/
theorem power_eq_id_pow (d : ℕ) : power R A d = (id : A →ₚₗ[R] A) ^ d := by
  rw [← power_comp_eq_pow, comp_id]

@[simp, grind =]
theorem one_comp (f : M →ₚₗ[R] N) : (1 : N →ₚₗ[R] A).comp f = 1 :=
  const_comp 1 f

@[simp, grind =]
theorem mul_comp (g₁ g₂ : N →ₚₗ[R] A) (f : M →ₚₗ[R] N) :
    (g₁ * g₂).comp f = g₁.comp f * g₂.comp f := by
  ext
  rfl

/-- Evaluation on the ground module `PolynomialLaw.ground`, bundled as an `R`-algebra homomorphism
`(M →ₚₗ[R] A) →ₐ[R] (M → A)`. -/
def groundAlgHom : (M →ₚₗ[R] A) →ₐ[R] (M → A) where
  toFun := ground
  map_one' := ground_one
  map_mul' := ground_mul
  map_zero' := ground_zero
  map_add' := ground_add
  commutes' r := by
    ext m
    simp [algebraMap_eq_const]

@[simp, grind =]
theorem groundAlgHom_apply (f : M →ₚₗ[R] A) : groundAlgHom f = f.ground :=
  (rfl)

/-- Precomposition with a polynomial law `f : M →ₚₗ[R] N`, bundled as an `R`-algebra homomorphism
`(N →ₚₗ[R] A) →ₐ[R] (M →ₚₗ[R] A)`. -/
def compRightAlgHom (f : M →ₚₗ[R] N) : (N →ₚₗ[R] A) →ₐ[R] (M →ₚₗ[R] A) where
  toFun g := g.comp f
  map_one' := one_comp f
  map_mul' g₁ g₂ := mul_comp g₁ g₂ f
  map_zero' := zero_comp f
  map_add' g₁ g₂ := add_comp g₁ g₂ f
  commutes' r := const_comp (algebraMap R A r) f

@[simp, grind =]
theorem compRightAlgHom_apply (f : M →ₚₗ[R] N) (g : N →ₚₗ[R] A) :
    compRightAlgHom f g = g.comp f :=
  (rfl)

/-- The multiplicative identity `1 : M →ₚₗ[R] A` is homogeneous of degree `0`. -/
theorem isHomogeneousOfDegree_one_const : (1 : M →ₚₗ[R] A).IsHomogeneousOfDegree 0 :=
  isHomogeneousOfDegree_const 1

/-- The product of homogeneous polynomial laws of degrees `d₁` and `d₂` into an associative
`R`-algebra `A` is homogeneous of degree `d₁ + d₂`. -/
theorem IsHomogeneousOfDegree.mul {d₁ d₂ : ℕ} {f₁ f₂ : M →ₚₗ[R] A}
    (hf₁ : f₁.IsHomogeneousOfDegree d₁) (hf₂ : f₂.IsHomogeneousOfDegree d₂) :
    (f₁ * f₂).IsHomogeneousOfDegree (d₁ + d₂) := by
  rw [isHomogeneousOfDegree_iff]
  intro S _ _ s x
  change f₁.toFun' S (s • x) * f₂.toFun' S (s • x) =
    s ^ (d₁ + d₂) • (f₁.toFun' S x * f₂.toFun' S x)
  rw [hf₁.toFun'_smul, hf₂.toFun'_smul, smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_add]

/-- Raising a homogeneous polynomial law of degree `d` to the `k`th power yields a homogeneous
polynomial law of degree `d * k`. -/
theorem IsHomogeneousOfDegree.pow {d : ℕ} {f : M →ₚₗ[R] A}
    (hf : f.IsHomogeneousOfDegree d) (k : ℕ) :
    (f ^ k).IsHomogeneousOfDegree (d * k) :=
  power_comp_eq_pow k f ▸ (isHomogeneousOfDegree_power k).comp hf

/-- `homogeneousSubmodule R M A` contains `1` in degree `0`. -/
instance instGradedOneHomogeneousSubmodule :
    SetLike.GradedOne (homogeneousSubmodule R M A) where
  one_mem := mem_homogeneousSubmodule.mpr isHomogeneousOfDegree_one_const

/-- `homogeneousSubmodule R M A` is closed under multiplication of degrees. -/
instance instGradedMulHomogeneousSubmodule :
    SetLike.GradedMul (homogeneousSubmodule R M A) where
  mul_mem _ _ _ _ hf₁ hf₂ :=
    mem_homogeneousSubmodule.mpr ((mem_homogeneousSubmodule.mp hf₁).mul
      (mem_homogeneousSubmodule.mp hf₂))

/-- The homogeneous submodules `homogeneousSubmodule R M A` form an `ℕ`-graded monoid inside
`M →ₚₗ[R] A`. -/
instance instGradedMonoidHomogeneousSubmodule :
    SetLike.GradedMonoid (homogeneousSubmodule R M A) where

end AlgebraSemiring

section AlgebraCommSemiring

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {A : Type*} [CommSemiring A] [Algebra R A]

/-- Commutative semiring structure on `M →ₚₗ[R] A` when `A` is a commutative `R`-algebra. -/
instance instCommSemiring : CommSemiring (M →ₚₗ[R] A) where
  toSemiring := inferInstance
  mul_comm f g := by
    ext S _ _ x
    exact mul_comm (f.toFun' S x) (g.toFun' S x)

end AlgebraCommSemiring

section AlgebraRing

variable {R : Type u} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {A : Type*} [Ring A] [Algebra R A]

/-- Ring structure on `M →ₚₗ[R] A` when `R` is a commutative ring, `M` is an `R`-module, and `A`
is an associative `R`-algebra. -/
instance instRing : Ring (M →ₚₗ[R] A) where
  __ := instSemiring
  __ := (inferInstance : AddCommGroup (M →ₚₗ[R] A))
  intCast z := const R M z
  intCast_ofNat n := by
    change const R M ((n : ℤ) : A) = const R M (n : A)
    rw [Int.cast_natCast]
  intCast_negSucc n := by
    change const R M (Int.negSucc n : A) = -const R M ((n + 1 : ℕ) : A)
    rw [Int.cast_negSucc, const_neg]

end AlgebraRing

section AlgebraCommRing

variable {R : Type u} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {A : Type*} [CommRing A] [Algebra R A]

/-- Commutative ring structure on `M →ₚₗ[R] A` when `R` is a commutative ring, `M` is an
`R`-module, and `A` is a commutative `R`-algebra. -/
instance instCommRing : CommRing (M →ₚₗ[R] A) where
  toRing := inferInstance
  mul_comm := mul_comm

end AlgebraCommRing

/-! ### Non-vacuity and non-tautology witnesses on `ℤ` -/

section Witnesses

/-- Non-vacuity witness: `1 : ℤ →ₚₗ[ℤ] ℤ` is a nonzero polynomial law homogeneous of degree `0`
and not homogeneous of degree `1`. -/
theorem exists_isHomogeneousOfDegree_zero_and_not_one_int :
    ∃ f : ℤ →ₚₗ[ℤ] ℤ, f ≠ 0 ∧ f.IsHomogeneousOfDegree 0 ∧ ¬ f.IsHomogeneousOfDegree 1 := by
  have h10 : (1 : ℤ →ₚₗ[ℤ] ℤ) ≠ 0 := by
    intro h
    have h0 : (1 : ℤ →ₚₗ[ℤ] ℤ).ground 0 = (0 : ℤ →ₚₗ[ℤ] ℤ).ground 0 :=
      congrArg (fun g ↦ g.ground 0) h
    rw [ground_one, Pi.one_apply, ground_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  refine ⟨1, h10, isHomogeneousOfDegree_one_const, fun h1 ↦ ?_⟩
  exact h10 (h1.eq_zero_of_ne isHomogeneousOfDegree_one_const one_ne_zero)

/-- Non-tautology witness: the inhomogeneous polynomial law `1 + PolynomialLaw.id : ℤ →ₚₗ[ℤ] ℤ`
is neither homogeneous of degree `0` nor homogeneous of degree `1`. -/
theorem exists_not_isHomogeneousOfDegree_zero_and_one :
    ∃ f : ℤ →ₚₗ[ℤ] ℤ, ¬ f.IsHomogeneousOfDegree 0 ∧ ¬ f.IsHomogeneousOfDegree 1 := by
  refine ⟨1 + id, ?_, ?_⟩
  · intro h0
    have h := h0.ground_smul 0 1
    rw [_root_.zero_smul, pow_zero, _root_.one_smul, ground_add, Pi.add_apply, Pi.add_apply,
      ground_one, Pi.one_apply, Pi.one_apply, ground_id_apply, ground_id_apply] at h
    omega
  · intro h1
    have h := h1.ground_zero_of_ne_zero one_ne_zero
    rw [ground_add, Pi.add_apply, ground_one, Pi.one_apply, ground_id_apply] at h
    omega

end Witnesses

end PolynomialLaw
