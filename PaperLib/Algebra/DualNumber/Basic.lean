module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.Algebra.DualNumber.TensorProduct

import Mathlib.RingTheory.DualNumber

/-!
# Conjugation, Trace and Norm, Unit Decomposition, Nilpotents, and Coefficient Equivalences

This module develops foundational algebraic structure on the dual numbers `R[ε]` (`DualNumber R`)
over general rings and commutative rings, building on `Mathlib.Algebra.DualNumber`,
`Mathlib.RingTheory.DualNumber`, and `TauCeti.Algebra.DualNumber`:

1. **Dual conjugation (`DualNumber.conj`, `DualNumber.conjAlgEquiv`)**: the canonical involution
   `a + b ε ↦ a - b ε`, packaged over any `R`-algebra `A` (`[CommSemiring R] [Ring A]`) as a
   self-inverse `R`-algebra automorphism `A[ε] ≃ₐ[R] A[ε]`, with fixed-point criteria
   (`conj z = z ↔ 2 • z.snd = 0`, simplifying to `z.snd = 0` when `A` is `ℕ`-torsion-free or `2`
   is regular) and naturality with `AlgHom.dualNumberMap`.
2. **Norm and trace (`DualNumber.normMonoidHom`, `DualNumber.algebraTrace`)**: norm identity
   `z * conj z = inl (z.fst * z.fst)` for commuting coordinates, multiplicative norm homomorphism
   `R[ε] →* R` (`z ↦ z.fst ^ 2`), linear trace form `R[ε] →ₗ[R] R` (`z ↦ 2 • z.fst`), and agreement
   with `LinearMap.trace` and `LinearMap.det` of `LinearMap.mulLeft R z` computed on
   `TauCeti.dualNumberBasis R`, together with the quadratic Cayley–Hamilton identity
   `z ^ 2 - inl (algebraTrace R z) * z + inl (normMonoidHom R z) = 0`.
3. **Explicit unit-group decomposition (`DualNumber.expEps`, `DualNumber.unitsEquiv`)**: embedding
   `Multiplicative R →* R[ε]ˣ` (`b ↦ 1 + b ε`) and explicit multiplicative isomorphism
   `R[ε]ˣ ≃* Rˣ × Multiplicative R` over any commutative ring `R`.
4. **Nilpotents, nilradical, and non-zero-divisors**: over reduced semirings, `IsNilpotent z` is
   equivalent to `z.fst = 0` and to `ε ∣ z`, identifying `nilradical R[ε]` with `Ideal.span {ε}`
   and `TrivSqZeroExt.kerIdeal R R`; over nontrivial zero-divisor-free semirings (including
   integral domains), `z ∈ nonZeroDivisors R[ε] ↔ z.fst ≠ 0`.
5. **Coefficient algebra equivalences (`AlgEquiv.dualNumberCongr`)**: functoriality of `A ↦ A[ε]`
   on `AlgEquiv` via `AlgHom.dualNumberMap` and compatibility with base change
   `TauCeti.dualNumberAlgebraTensorAlgEquiv`.

## Main declarations

- `DualNumber.conj`, `DualNumber.conjAlgEquiv`: dual conjugation and its `R`-algebra automorphism.
- `DualNumber.conj_eq_self_iff`, `DualNumber.conj_eq_self_iff_snd_eq_zero`,
  `DualNumber.conj_eq_self_iff_of_isRegular_two`: fixed-point characterizations of
  `DualNumber.conj`.
- `DualNumber.mul_conj_of_commute`, `DualNumber.mul_conj`, `DualNumber.normMonoidHom`,
  `DualNumber.algebraTrace`, `DualNumber.trace_mulLeft`, `DualNumber.det_mulLeft`,
  `DualNumber.sq_sub_algebraTrace_mul_add_normMonoidHom`: norm and trace forms, left-multiplication
  trace/determinant formulas, and Cayley–Hamilton identity.
- `DualNumber.expEps`, `DualNumber.unitsEquiv`: infinitesimal exponential unit homomorphism and
  multiplicative decomposition `R[ε]ˣ ≃* Rˣ × Multiplicative R`.
- `DualNumber.isNilpotent_iff_fst_eq_zero`, `DualNumber.isNilpotent_iff_eps_dvd_of_isReduced`,
  `DualNumber.span_eps_eq_kerIdeal`, `DualNumber.nilradical_eq_span_eps`,
  `DualNumber.mem_nonZeroDivisors_iff`: nilpotent, nilradical, and non-zero-divisor criteria.
- `AlgEquiv.dualNumberCongr`, `AlgEquiv.dualNumberCongr_dualNumberAlgebraTensorAlgEquiv`:
  functoriality on `AlgEquiv` and compatibility with base change.
- `DualNumber.unitsEquiv_int_witness`, `DualNumber.isNilpotent_and_not_isNilpotent_int_witness`:
  concrete non-vacuity witnesses over `ℤ`.

## References

* Changjiang Bu, Yue Chu, Qingying Zhang, Jiang Zhou, *Perron-Frobenius theorem for dual tensors
  and its applications*, arXiv:2509.26202 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TrivSqZeroExt DualNumber
open scoped nonZeroDivisors TensorProduct

namespace DualNumber

/-! ### 1. Dual conjugation -/

section ConjNeg

variable {R : Type*}

/-- Dual conjugation `a + b ε ↦ a - b ε` on `R[ε]`, reversing the sign of the infinitesimal
coordinate while fixing the scalar coordinate. -/
def conj [Neg R] (z : R[ε]) : R[ε] :=
  ⟨z.fst, -z.snd⟩

/-- Explicit coordinate formula for `DualNumber.conj`. -/
theorem conj_def [Neg R] (z : R[ε]) : conj z = ⟨z.fst, -z.snd⟩ :=
  rfl

/-- Scalar coordinate of `DualNumber.conj z`. -/
@[simp, grind =]
theorem fst_conj [Neg R] (z : R[ε]) : (conj z).fst = z.fst :=
  rfl

/-- Infinitesimal coordinate of `DualNumber.conj z`. -/
@[simp, grind =]
theorem snd_conj [Neg R] (z : R[ε]) : (conj z).snd = -z.snd :=
  rfl

/-- Dual conjugation is an involution on any `InvolutiveNeg` carrier. -/
theorem conj_involutive [InvolutiveNeg R] : Function.Involutive (conj : R[ε] → R[ε]) := fun z ↦
  ext rfl (neg_neg z.snd)

/-- Applying `DualNumber.conj` twice recovers the original dual number. -/
@[simp, grind =]
theorem conj_conj [InvolutiveNeg R] (z : R[ε]) : conj (conj z) = z :=
  conj_involutive z

/-- `DualNumber.conj` fixes `0`. -/
@[simp, grind =]
theorem conj_zero [AddGroup R] : conj (0 : R[ε]) = 0 :=
  ext rfl neg_zero

/-- `DualNumber.conj` fixes scalar elements `inl a`. -/
@[simp, grind =]
theorem conj_inl [AddGroup R] (a : R) : conj (inl a : R[ε]) = inl a :=
  ext rfl neg_zero

/-- `DualNumber.conj` negates infinitesimal elements `inr b`. -/
@[simp, grind =]
theorem conj_inr [AddGroup R] (b : R) : conj (inr b : R[ε]) = inr (-b) :=
  rfl

/-- `DualNumber.conj` fixes `1`. -/
@[simp, grind =]
theorem conj_one [AddGroup R] [One R] : conj (1 : R[ε]) = 1 :=
  ext rfl neg_zero

/-- `DualNumber.conj` sends `ε` to `-ε`. -/
@[simp, grind =]
theorem conj_eps [AddGroup R] [One R] : conj (ε : R[ε]) = -ε :=
  ext neg_zero.symm rfl

/-- `DualNumber.conj` commutes with negation. -/
@[simp, grind =]
theorem conj_neg [AddGroup R] (z : R[ε]) : conj (-z) = -conj z :=
  rfl

/-- `DualNumber.conj` is additive. -/
@[simp, grind =]
theorem conj_add [AddCommGroup R] (z w : R[ε]) : conj (z + w) = conj z + conj w :=
  ext rfl (neg_add z.snd w.snd)

/-- `DualNumber.conj` preserves subtraction. -/
@[simp, grind =]
theorem conj_sub [AddCommGroup R] (z w : R[ε]) : conj (z - w) = conj z - conj w :=
  ext rfl (neg_sub' z.snd w.snd)

/-- `DualNumber.conj` commutes with scalar multiplication. -/
@[simp, grind =]
theorem conj_smul {S : Type*} [Monoid S] [AddGroup R] [DistribMulAction S R]
    (s : S) (z : R[ε]) : conj (s • z) = s • conj z :=
  ext rfl (smul_neg s z.snd).symm

/-- A dual number over an additive group is fixed by conjugation if and only if twice its
infinitesimal part vanishes (`2 • z.snd = 0`). -/
theorem conj_eq_self_iff [AddGroup R] {z : R[ε]} :
    conj z = z ↔ 2 • z.snd = 0 := by
  simp [TrivSqZeroExt.ext_iff, two_nsmul, neg_eq_iff_add_eq_zero]

/-- Over an `ℕ`-torsion-free additive commutative group, a dual number is fixed by conjugation
if and only if its infinitesimal coordinate vanishes. -/
theorem conj_eq_self_iff_snd_eq_zero [AddCommGroup R] [Module.IsTorsionFree ℕ R] {z : R[ε]} :
    conj z = z ↔ z.snd = 0 := by
  rw [conj_eq_self_iff, smul_eq_zero]
  simp

end ConjNeg

section ConjRing

variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- `DualNumber.conj` is multiplicative on `A[ε]`. -/
@[simp, grind =]
theorem conj_mul (z w : A[ε]) : conj (z * w) = conj z * conj w := by
  ext
  · rfl
  · simp [mul_neg, add_comm]

/-- `DualNumber.conj` commutes with natural-number powers. -/
@[simp, grind =]
theorem conj_pow (z : A[ε]) (n : ℕ) : conj (z ^ n) = conj z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, conj_mul, ih]

/-- When `2` is regular in a ring `A`, a dual number `z : A[ε]` is fixed by conjugation if and
only if its infinitesimal coordinate vanishes. -/
theorem conj_eq_self_iff_of_isRegular_two (h2 : IsRegular (2 : A)) {z : A[ε]} :
    conj z = z ↔ z.snd = 0 := by
  rw [conj_eq_self_iff, two_nsmul, ← two_mul]
  exact ⟨fun h ↦ h2.left (by simpa only [mul_zero] using h), fun h ↦ by simp [h]⟩

variable (R A) in
/-- Dual conjugation packaged as a self-inverse `R`-algebra automorphism `A[ε] ≃ₐ[R] A[ε]`. -/
def conjAlgEquiv : A[ε] ≃ₐ[R] A[ε] where
  toFun := conj
  invFun := conj
  left_inv := conj_involutive
  right_inv := conj_involutive
  map_mul' := conj_mul
  map_add' := conj_add
  map_smul' := conj_smul

/-- Pointwise evaluation of `DualNumber.conjAlgEquiv` equals `DualNumber.conj`. -/
@[simp, grind =]
theorem conjAlgEquiv_apply (z : A[ε]) : conjAlgEquiv R A z = conj z :=
  rfl

/-- `DualNumber.conjAlgEquiv` is its own inverse. -/
@[simp, grind =]
theorem conjAlgEquiv_symm : (conjAlgEquiv R A).symm = conjAlgEquiv R A :=
  rfl

/-- Dual conjugation commutes with coefficient algebra homomorphisms `AlgHom.dualNumberMap`. -/
@[simp, grind =]
theorem dualNumberMap_conj (f : A →ₐ[R] B) (z : A[ε]) :
    f.dualNumberMap (conj z) = conj (f.dualNumberMap z) := by
  ext <;> simp

/-- `AlgHom.dualNumberMap` commutes with `conjAlgEquiv` at the level of `AlgHom` composition. -/
theorem dualNumberMap_comp_conjAlgEquiv (f : A →ₐ[R] B) :
    f.dualNumberMap.comp (conjAlgEquiv R A).toAlgHom =
      (conjAlgEquiv R B).toAlgHom.comp f.dualNumberMap := by
  ext z <;> simp

end ConjRing

/-! ### 2. Norm, trace, and left-multiplication endomorphisms -/

section NormTrace

/-- Over any ring `R`, the product `z * conj z` of a dual number with commuting scalar and
infinitesimal coordinates equals `inl (z.fst * z.fst)`. -/
theorem mul_conj_of_commute {R : Type*} [Ring R] {z : R[ε]} (h : Commute z.fst z.snd) :
    z * conj z = inl (z.fst * z.fst) := by
  ext
  · rfl
  · simp [h.eq]

/-- Over a commutative ring `R`, `z * conj z = inl (z.fst ^ 2)`. -/
@[simp, grind =]
theorem mul_conj {R : Type*} [CommRing R] (z : R[ε]) :
    z * conj z = inl (z.fst ^ 2) := by
  rw [mul_conj_of_commute (Commute.all z.fst z.snd), sq]

/-- Over a commutative ring `R`, `conj z * z = inl (z.fst ^ 2)`. -/
@[simp, grind =]
theorem conj_mul_self {R : Type*} [CommRing R] (z : R[ε]) :
    conj z * z = inl (z.fst ^ 2) := by
  rw [mul_comm, mul_conj]

/-- Over any additive commutative group `R`, `z + conj z = inl (2 • z.fst)`. -/
@[simp, grind =]
theorem add_conj {R : Type*} [AddCommGroup R] (z : R[ε]) :
    z + conj z = inl (2 • z.fst) := by
  ext
  · simp [two_nsmul]
  · simp

/-- Over any additive commutative group `R`, `conj z + z = inl (2 • z.fst)`. -/
@[simp, grind =]
theorem conj_add_self {R : Type*} [AddCommGroup R] (z : R[ε]) :
    conj z + z = inl (2 • z.fst) := by
  rw [add_comm, add_conj]

/-- Multiplicative norm homomorphism `R[ε] →* R` sending `a + b ε` to `a ^ 2`. -/
def normMonoidHom (R : Type*) [CommSemiring R] : R[ε] →* R where
  toFun z := z.fst ^ 2
  map_one' := by simp
  map_mul' z w := by simp [mul_pow]

/-- Explicit formula for `DualNumber.normMonoidHom`. -/
theorem normMonoidHom_def (R : Type*) [CommSemiring R] (z : R[ε]) :
    normMonoidHom R z = z.fst ^ 2 :=
  rfl

/-- Evaluating `DualNumber.normMonoidHom R z` gives `z.fst ^ 2`. -/
@[simp, grind =]
theorem normMonoidHom_apply {R : Type*} [CommSemiring R] (z : R[ε]) :
    normMonoidHom R z = z.fst ^ 2 :=
  rfl

/-- `DualNumber.normMonoidHom` is invariant under dual conjugation. -/
@[simp, grind =]
theorem normMonoidHom_conj {R : Type*} [CommRing R] (z : R[ε]) :
    normMonoidHom R (conj z) = normMonoidHom R z :=
  rfl

/-- `R`-linear algebra trace `R[ε] →ₗ[R] R` sending `a + b ε` to `2 • a`. -/
def algebraTrace (R : Type*) [CommSemiring R] : R[ε] →ₗ[R] R :=
  2 • (fstHom R R R).toLinearMap

/-- Explicit formula for `DualNumber.algebraTrace`. -/
theorem algebraTrace_def (R : Type*) [CommSemiring R] (z : R[ε]) :
    algebraTrace R z = 2 • z.fst :=
  rfl

/-- Evaluating `DualNumber.algebraTrace R z` gives `2 • z.fst`. -/
@[simp, grind =]
theorem algebraTrace_apply {R : Type*} [CommSemiring R] (z : R[ε]) :
    algebraTrace R z = 2 • z.fst :=
  rfl

/-- `DualNumber.algebraTrace` is invariant under dual conjugation. -/
@[simp, grind =]
theorem algebraTrace_conj {R : Type*} [CommRing R] (z : R[ε]) :
    algebraTrace R (conj z) = algebraTrace R z :=
  rfl

/-- Relative to the ordered basis `TauCeti.dualNumberBasis R = (1, ε)`, the left-multiplication
matrix of `z = a + b ε : R[ε]` over any commutative semiring `R` is `![![a, 0], ![b, a]]`. -/
@[simp]
theorem leftMulMatrix_dualNumberBasis {R : Type*} [CommSemiring R] (z : R[ε]) :
    Algebra.leftMulMatrix (TauCeti.dualNumberBasis R) z =
      Matrix.of ![![z.fst, 0], ![z.snd, z.fst]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Algebra.leftMulMatrix_eq_repr_mul]

/-- Matrix of `LinearMap.mulLeft R z` in the ordered basis `TauCeti.dualNumberBasis R = (1, ε)`. -/
theorem toMatrix_dualNumberBasis_mulLeft {R : Type*} [CommSemiring R] (z : R[ε]) :
    LinearMap.toMatrix (TauCeti.dualNumberBasis R) (TauCeti.dualNumberBasis R)
        (LinearMap.mulLeft R z) =
      Matrix.of ![![z.fst, 0], ![z.snd, z.fst]] := by
  simp

/-- Over any commutative semiring `R`, the `LinearMap.trace` of left multiplication by `z : R[ε]`
equals `algebraTrace R z = 2 • z.fst`. -/
@[simp]
theorem trace_mulLeft {R : Type*} [CommSemiring R] (z : R[ε]) :
    LinearMap.trace R R[ε] (LinearMap.mulLeft R z) = algebraTrace R z := by
  rw [LinearMap.trace_eq_matrix_trace R (TauCeti.dualNumberBasis R)]
  simp [Matrix.trace, Fin.sum_univ_two, two_mul]

/-- Over any commutative ring `R`, the determinant of left multiplication by `z : R[ε]` equals
`normMonoidHom R z = z.fst ^ 2`. -/
@[simp]
theorem det_mulLeft {R : Type*} [CommRing R] (z : R[ε]) :
    LinearMap.det (LinearMap.mulLeft R z) = normMonoidHom R z := by
  rw [← LinearMap.det_toMatrix (TauCeti.dualNumberBasis R)]
  simp [Matrix.det_fin_two, sq]

/-- Quadratic Cayley–Hamilton identity on `R[ε]`: every dual number `z` over a commutative ring `R`
satisfies `z ^ 2 - inl (algebraTrace R z) * z + inl (normMonoidHom R z) = 0`. -/
theorem sq_sub_algebraTrace_mul_add_normMonoidHom {R : Type*} [CommRing R] (z : R[ε]) :
    z ^ 2 - inl (algebraTrace R z) * z + inl (normMonoidHom R z) = 0 := by
  ext <;> simp [sq] <;> ring

end NormTrace

/-! ### 3. Explicit unit-group decomposition -/

section Units

/-- Infinitesimal exponential homomorphism `Multiplicative R →* R[ε]ˣ` sending `b` to the unipotent
unit `1 + inr b = 1 + b ε` with inverse `1 - inr b = 1 - b ε`. -/
def expEps (R : Type*) [Ring R] : Multiplicative R →* R[ε]ˣ where
  toFun b := TauCeti.dualNumberUnit (Multiplicative.toAdd b)
  map_one' := TauCeti.dualNumberUnit_zero
  map_mul' _ _ := (TauCeti.dualNumberUnit_mul _ _).symm

/-- Explicit value of `expEps R b` in `R[ε]`. -/
theorem coe_expEps_def (R : Type*) [Ring R] (b : Multiplicative R) :
    ((expEps R b : R[ε]ˣ) : R[ε]) = 1 + inr (Multiplicative.toAdd b) :=
  TauCeti.coe_dualNumberUnit (Multiplicative.toAdd b)

/-- Underlying dual number of `DualNumber.expEps R b`. -/
@[simp, grind =]
theorem coe_expEps {R : Type*} [Ring R] (b : Multiplicative R) :
    ((expEps R b : R[ε]ˣ) : R[ε]) = 1 + inr (Multiplicative.toAdd b) :=
  TauCeti.coe_dualNumberUnit (Multiplicative.toAdd b)

/-- Underlying dual number of `(DualNumber.expEps R b)⁻¹`. -/
@[simp, grind =]
theorem coe_expEps_inv {R : Type*} [Ring R] (b : Multiplicative R) :
    (((expEps R b)⁻¹ : R[ε]ˣ) : R[ε]) = 1 - inr (Multiplicative.toAdd b) :=
  TauCeti.coe_dualNumberUnit_inv (Multiplicative.toAdd b)

/-- Scalar coordinate of `DualNumber.expEps R b`. -/
@[grind =]
theorem fst_coe_expEps {R : Type*} [Ring R] (b : Multiplicative R) :
    ((expEps R b : R[ε]ˣ) : R[ε]).fst = 1 := by
  simp

/-- Infinitesimal coordinate of `DualNumber.expEps R b`. -/
@[grind =]
theorem snd_coe_expEps {R : Type*} [Ring R] (b : Multiplicative R) :
    ((expEps R b : R[ε]ˣ) : R[ε]).snd = Multiplicative.toAdd b := by
  simp

/-- `DualNumber.expEps R` is injective for every ring `R`. -/
theorem expEps_injective (R : Type*) [Ring R] : Function.Injective (expEps R) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (TauCeti.dualNumberUnit_injective h)

/-- Explicit multiplicative isomorphism `R[ε]ˣ ≃* Rˣ × Multiplicative R` over a commutative ring
`R`, sending a unit `z` to `(Units.map fst z, ofAdd (z.1.fst⁻¹ * z.1.snd))` and `(u, b)` to
`(Units.map inl u) * expEps R b = u + (u * b) ε`. -/
def unitsEquiv (R : Type*) [CommRing R] : R[ε]ˣ ≃* Rˣ × Multiplicative R where
  toFun z :=
    (Units.map (fstHom R R R).toMonoidHom z,
      Multiplicative.ofAdd (↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹ * z.val.snd))
  invFun p := Units.map (inlHom R R).toMonoidHom p.1 * expEps R p.2
  left_inv z := by
    ext
    · simp
    · have hz : ((Units.map (fstHom R R R).toMonoidHom z : Rˣ) : R) = z.val.fst := rfl
      have hzi : z.val.fst * ↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹ = 1 :=
        hz ▸ Units.mul_inv (Units.map (fstHom R R R).toMonoidHom z)
      simp only [Units.val_mul, Units.coe_map, coe_expEps, snd_mul, snd_add, snd_one,
        snd_inr, toAdd_ofAdd, zero_add]
      change z.val.fst * (↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹ * z.val.snd) +
        0 * (1 + 0) = z.val.snd
      rw [zero_mul, add_zero, ← mul_assoc, hzi, one_mul]
  right_inv p := by
    rcases p with ⟨u, b⟩
    refine Prod.ext ?_ ?_
    · ext
      simp
    · apply Multiplicative.toAdd.injective
      simp [← mul_assoc]
  map_mul' z w := by
    refine Prod.ext (map_mul _ z w) ?_
    apply Multiplicative.toAdd.injective
    simp only [Prod.snd_mul, toAdd_mul, toAdd_ofAdd, map_mul, mul_inv_rev, Units.val_mul, snd_mul]
    have hz : ((Units.map (fstHom R R R).toMonoidHom z : Rˣ) : R) = z.val.fst := rfl
    have hw : ((Units.map (fstHom R R R).toMonoidHom w : Rˣ) : R) = w.val.fst := rfl
    have hzi : z.val.fst * ↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹ = 1 :=
      hz ▸ Units.mul_inv (Units.map (fstHom R R R).toMonoidHom z)
    have hwi : w.val.fst * ↑(Units.map (fstHom R R R).toMonoidHom w)⁻¹ = 1 :=
      hw ▸ Units.mul_inv (Units.map (fstHom R R R).toMonoidHom w)
    calc
      (↑(Units.map (fstHom R R R).toMonoidHom w)⁻¹ *
          ↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹) *
          (z.val.fst * w.val.snd + z.val.snd * w.val.fst)
        = ↑(Units.map (fstHom R R R).toMonoidHom w)⁻¹ *
            ((z.val.fst * ↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹) * w.val.snd) +
          ↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹ * z.val.snd *
            (w.val.fst * ↑(Units.map (fstHom R R R).toMonoidHom w)⁻¹) := by ring
      _ = ↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹ * z.val.snd +
          ↑(Units.map (fstHom R R R).toMonoidHom w)⁻¹ * w.val.snd := by
        rw [hzi, hwi, one_mul, mul_one, add_comm]

/-- Underlying ring element of the first component of `DualNumber.unitsEquiv R z`. -/
@[grind =]
theorem coe_unitsEquiv_apply_fst {R : Type*} [CommRing R] (z : R[ε]ˣ) :
    (((unitsEquiv R z).1 : Rˣ) : R) = z.val.fst :=
  rfl

/-- The first component of `DualNumber.unitsEquiv` is the scalar-part unit projection. -/
@[simp, grind =]
theorem unitsEquiv_apply_fst {R : Type*} [CommRing R] (z : R[ε]ˣ) :
    (unitsEquiv R z).1 = Units.map (fstHom R R R).toMonoidHom z :=
  rfl

/-- The second component of `DualNumber.unitsEquiv` sends `z` to `ofAdd (z.1.fst⁻¹ * z.1.snd)`. -/
@[simp, grind =]
theorem unitsEquiv_apply_snd {R : Type*} [CommRing R] (z : R[ε]ˣ) :
    (unitsEquiv R z).2 =
      Multiplicative.ofAdd (↑(Units.map (fstHom R R R).toMonoidHom z)⁻¹ * z.val.snd) :=
  rfl

/-- Explicit inverse formula for `DualNumber.unitsEquiv`. -/
theorem unitsEquiv_symm_apply {R : Type*} [CommRing R] (p : Rˣ × Multiplicative R) :
    (unitsEquiv R).symm p = Units.map (inlHom R R).toMonoidHom p.1 * expEps R p.2 :=
  rfl

/-- Underlying dual number of `(DualNumber.unitsEquiv R).symm (u, b)`. -/
@[simp, grind =]
theorem coe_unitsEquiv_symm_apply {R : Type*} [CommRing R] (u : Rˣ) (b : Multiplicative R) :
    (((unitsEquiv R).symm (u, b) : R[ε]ˣ) : R[ε]) =
      inl (u : R) + inr ((u : R) * Multiplicative.toAdd b) := by
  ext
  · simp [unitsEquiv_symm_apply]
  · simp [unitsEquiv_symm_apply]

/-! ### 4. Nilpotents, nilradical, and non-zero-divisors -/

/-- Over a reduced semiring `R`, a dual number `z : R[ε]` is nilpotent if and only if its scalar
coordinate vanishes. -/
@[simp, grind =]
theorem isNilpotent_iff_fst_eq_zero {R : Type*} [Semiring R] [IsReduced R] {z : R[ε]} :
    IsNilpotent z ↔ z.fst = 0 := by
  rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst, isNilpotent_iff_eq_zero]

/-- Over a reduced semiring `R`, a dual number `z : R[ε]` is nilpotent if and only if `ε ∣ z`
(generalizing `DualNumber.isNilpotent_iff_eps_dvd` from `DivisionSemiring` to `[Semiring R]
[IsReduced R]`). -/
theorem isNilpotent_iff_eps_dvd_of_isReduced {R : Type*} [Semiring R] [IsReduced R] {z : R[ε]} :
    IsNilpotent z ↔ ε ∣ z := by
  rw [isNilpotent_iff_fst_eq_zero, fst_eq_zero_iff_eps_dvd]

/-- Over any commutative semiring `R`, membership in `Ideal.span {ε}` is equivalent to vanishing of
the scalar coordinate. -/
@[simp, grind =]
theorem mem_span_eps_iff {R : Type*} [CommSemiring R] {z : R[ε]} :
    z ∈ Ideal.span ({ε} : Set R[ε]) ↔ z.fst = 0 := by
  rw [Ideal.mem_span_singleton, fst_eq_zero_iff_eps_dvd]

/-- Over any commutative semiring `R`, the principal ideal `Ideal.span {ε}` coincides with the
square-zero kernel ideal `TrivSqZeroExt.kerIdeal R R`. -/
theorem span_eps_eq_kerIdeal (R : Type*) [CommSemiring R] :
    Ideal.span ({ε} : Set R[ε]) = TrivSqZeroExt.kerIdeal R R := by
  ext z
  rw [mem_span_eps_iff, TrivSqZeroExt.kerIdeal, RingHom.mem_ker, AlgHom.coe_toRingHom,
    fstHom_apply]

/-- Over a reduced commutative semiring `R`, the nilradical of `R[ε]` is the principal ideal
generated by `ε`. -/
theorem nilradical_eq_span_eps (R : Type*) [CommSemiring R] [IsReduced R] :
    nilradical R[ε] = Ideal.span ({ε} : Set R[ε]) := by
  ext z
  rw [mem_nilradical, isNilpotent_iff_fst_eq_zero, mem_span_eps_iff]

/-- Over a nontrivial zero-divisor-free semiring `R` (`[Semiring R] [NoZeroDivisors R]
[Nontrivial R]`, including every integral domain), a dual number `z : R[ε]` is a non-zero-divisor
if and only if its scalar coordinate `z.fst` is nonzero. -/
@[simp, grind =]
theorem mem_nonZeroDivisors_iff {R : Type*} [Semiring R] [NoZeroDivisors R] [Nontrivial R]
    {z : R[ε]} :
    z ∈ R[ε]⁰ ↔ z.fst ≠ 0 := by
  rw [_root_.mem_nonZeroDivisors_iff]
  constructor
  · intro hz hfst
    have hmul : z * ε = 0 := by
      ext
      · simp
      · simp [hfst]
    exact eps_ne_zero (R := R) (hz.1 ε hmul)
  · intro hfst
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have h1 : z.fst * w.fst = 0 := by simpa only [fst_mul, fst_zero] using congrArg fst hw
      have hwfst : w.fst = 0 := (mul_eq_zero.mp h1).resolve_left hfst
      have h2 : z.fst * w.snd + z.snd * w.fst = 0 := by
        simpa only [snd_mul, snd_zero] using congrArg snd hw
      rw [hwfst, mul_zero, add_zero] at h2
      exact ext hwfst ((mul_eq_zero.mp h2).resolve_left hfst)
    · have h1 : w.fst * z.fst = 0 := by simpa only [fst_mul, fst_zero] using congrArg fst hw
      have hwfst : w.fst = 0 := (mul_eq_zero.mp h1).resolve_right hfst
      have h2 : w.fst * z.snd + w.snd * z.fst = 0 := by
        simpa only [snd_mul, snd_zero] using congrArg snd hw
      rw [hwfst, zero_mul, zero_add] at h2
      exact ext hwfst ((mul_eq_zero.mp h2).resolve_right hfst)

end Units

/-! ### 5. Coefficient algebra equivalences -/

end DualNumber

namespace AlgEquiv

section DualNumberCongr

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- An `R`-algebra equivalence `e : A ≃ₐ[R] B` induces an `R`-algebra equivalence
`e.dualNumberCongr : A[ε] ≃ₐ[R] B[ε]` applying `e` to both coordinates and fixing `ε`. -/
def dualNumberCongr (e : A ≃ₐ[R] B) : A[ε] ≃ₐ[R] B[ε] :=
  AlgEquiv.ofAlgHom e.toAlgHom.dualNumberMap e.symm.toAlgHom.dualNumberMap
    (by ext z <;> simp)
    (by ext z <;> simp)

/-- Explicit `AlgHom` underlying `AlgEquiv.dualNumberCongr`. -/
theorem dualNumberCongr_toAlgHom (e : A ≃ₐ[R] B) :
    e.dualNumberCongr.toAlgHom = e.toAlgHom.dualNumberMap :=
  rfl

/-- Scalar coordinate of `e.dualNumberCongr z`. -/
@[simp, grind =]
theorem dualNumberCongr_fst (e : A ≃ₐ[R] B) (z : A[ε]) :
    (e.dualNumberCongr z).fst = e z.fst :=
  e.toAlgHom.dualNumberMap_fst z

/-- Infinitesimal coordinate of `e.dualNumberCongr z`. -/
@[simp, grind =]
theorem dualNumberCongr_snd (e : A ≃ₐ[R] B) (z : A[ε]) :
    (e.dualNumberCongr z).snd = e z.snd :=
  e.toAlgHom.dualNumberMap_snd z

/-- `AlgEquiv.dualNumberCongr` commutes with `TrivSqZeroExt.inl`. -/
@[simp, grind =]
theorem dualNumberCongr_inl (e : A ≃ₐ[R] B) (a : A) :
    e.dualNumberCongr (inl a) = inl (e a) := by
  ext <;> simp

/-- `AlgEquiv.dualNumberCongr` commutes with `TrivSqZeroExt.inr`. -/
@[grind =]
theorem dualNumberCongr_inr (e : A ≃ₐ[R] B) (b : A) :
    e.dualNumberCongr (inr b) = inr (e b) := by
  ext <;> simp

/-- `AlgEquiv.dualNumberCongr` fixes the infinitesimal generator `ε`. -/
@[simp, grind =]
theorem dualNumberCongr_eps (e : A ≃ₐ[R] B) :
    e.dualNumberCongr ε = ε := by
  ext <;> simp

/-- The inverse of `e.dualNumberCongr` is `e.symm.dualNumberCongr`. -/
@[simp, grind =]
theorem dualNumberCongr_symm (e : A ≃ₐ[R] B) :
    e.dualNumberCongr.symm = e.symm.dualNumberCongr :=
  rfl

/-- `AlgEquiv.dualNumberCongr` preserves the identity algebra equivalence. -/
@[simp, grind =]
theorem dualNumberCongr_refl :
    (AlgEquiv.refl : A ≃ₐ[R] A).dualNumberCongr = AlgEquiv.refl := by
  ext z <;> simp

/-- `AlgEquiv.dualNumberCongr` preserves composition of algebra equivalences. -/
theorem dualNumberCongr_trans (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    (e₁.trans e₂).dualNumberCongr = e₁.dualNumberCongr.trans e₂.dualNumberCongr := by
  ext z <;> simp

/-- Base change `TauCeti.dualNumberAlgebraTensorAlgEquiv` intertwines tensoring an `R`-algebra
equivalence `e : S ≃ₐ[R] S'` on the left with `e.dualNumberCongr : S[ε] ≃ₐ[R] S'[ε]`. -/
theorem dualNumberCongr_dualNumberAlgebraTensorAlgEquiv
    {S S' : Type*} [CommSemiring S] [CommSemiring S'] [Algebra R S] [Algebra R S']
    (e : S ≃ₐ[R] S') (x : S ⊗[R] R[ε]) :
    e.dualNumberCongr (TauCeti.dualNumberAlgebraTensorAlgEquiv R S S x) =
      TauCeti.dualNumberAlgebraTensorAlgEquiv R S' S'
        (Algebra.TensorProduct.congr e AlgEquiv.refl x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s z =>
    ext <;> simp
  | add x y ihx ihy => simp [ihx, ihy]

end DualNumberCongr

end AlgEquiv

namespace DualNumber

/-! ### 6. Concrete non-vacuity witnesses -/

/-- Non-vacuity witness over `ℤ`: the nontrivial unipotent unit `1 + 3 ε : ℤ[ε]` decomposes under
`DualNumber.unitsEquiv ℤ` as `(1, Multiplicative.ofAdd 3)` and satisfies the norm-conjugate
identity `(1 + 3 ε) * conj (1 + 3 ε) = 1`. -/
theorem unitsEquiv_int_witness :
    ∃ u : ℤ[ε]ˣ, (u : ℤ[ε]).snd ≠ 0 ∧
      unitsEquiv ℤ u = (1, Multiplicative.ofAdd (3 : ℤ)) ∧
      (u : ℤ[ε]) * conj (u : ℤ[ε]) = 1 := by
  refine ⟨expEps ℤ (Multiplicative.ofAdd (3 : ℤ)), ?_, ?_, ?_⟩
  · rw [snd_coe_expEps, toAdd_ofAdd]
    omega
  · refine Prod.ext ?_ ?_
    · ext
      simp
    · apply Multiplicative.toAdd.injective
      rw [unitsEquiv_apply_snd, toAdd_ofAdd, snd_coe_expEps, toAdd_ofAdd]
      have hmap : Units.map (fstHom ℤ ℤ ℤ).toMonoidHom
          (expEps ℤ (Multiplicative.ofAdd (3 : ℤ))) = 1 := by
        ext
        simp
      rw [hmap, inv_one, Units.val_one, one_mul]
  · rw [mul_conj]
    ext <;> simp

/-- Non-vacuity and non-tautology witness over `ℤ`: `3 ε` is a nonzero nilpotent element of `ℤ[ε]`,
whereas `2 + 3 ε` is a non-zero-divisor and not nilpotent. -/
theorem isNilpotent_and_not_isNilpotent_int_witness :
    (∃ z : ℤ[ε], z ≠ 0 ∧ IsNilpotent z ∧ z ∉ (ℤ[ε])⁰) ∧
      (∃ w : ℤ[ε], ¬IsNilpotent w ∧ w ∈ (ℤ[ε])⁰) := by
  refine ⟨⟨inr (3 : ℤ), ?_, ?_, ?_⟩, ⟨inl (2 : ℤ) + inr (3 : ℤ), ?_, ?_⟩⟩
  · intro h
    have h3 : (3 : ℤ) = 0 := by simpa only [snd_inr, snd_zero] using congrArg snd h
    omega
  · simp
  · simp
  · simp
  · simp

end DualNumber
