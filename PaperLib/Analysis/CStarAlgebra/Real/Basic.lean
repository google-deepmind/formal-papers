module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.Algebra.StarSubalgebra
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Real $C^*$-Algebras: Definition, Positive-Unit Lemma, Examples, and Norm Uniqueness

This module introduces the typeclass `CStarAlgebra.RealCStarAlgebra` for unital real
$C^*$-algebras—complete unital normed real $*$-algebras satisfying both the $C^*$-identity
$\|x^* x\| = \|x\|^2$ and the real $C^*$-positivity axiom $\|a\|^2 \le \|a^* a + b^* b\|$—and
establishes their foundational algebraic, spectral, and norm-uniqueness properties without
complexification.

Specifically:
- **Positive-unit lemma (`CStarAlgebra.RealCStarAlgebra.isUnit_one_add_star_mul_self`):** every
  element of the form $1 + a^* a$ (and hence every Kaplansky element
  $1 + (e^* - e)(e - e^*)$) is invertible with inverse of norm at most $1$, proved elementarily
  via Palmer–Goodearl continuation along $t \mapsto 1 + t a^* a$.
- **Canonical instances and constructors:** `ℝ`, `ℂ`, the real quaternions `ℍ[ℝ]`,
  `CStarAlgebra.RealCStarAlgebra.ofCStarAlgebra` (avoiding any `NormedAlgebra ℝ ℂ` instance
  diamond), `CStarAlgebra.matrixRealCStarAlgebra` scoped to `Matrix.Norms.L2Operator` on
  `Matrix n n 𝕜` (using `Matrix.l2OpNormedAlgebraReal`), finite products (`Prod` and `Pi`), and
  closed real $*$-subalgebras (`CStarAlgebra.StarSubalgebra.realCStarAlgebra`).
- **Automatic isometry in finite dimensions:** every unital real $*$-algebra homomorphism from a
  finite-dimensional real $C^*$-algebra is contractive, every unital real $*$-algebra isomorphism
  between finite-dimensional real $C^*$-algebras is an isometry (`≃ₗᵢ[ℝ]`), and the same holds
  for finite-dimensional complex $C^*$-algebras via scalar restriction.

## Main declarations

- `CStarAlgebra.RealCStarAlgebra`
- `CStarAlgebra.RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add`
- `CStarAlgebra.RealCStarAlgebra.norm_sq_le_norm_add_star_mul_self`
- `CStarAlgebra.RealCStarAlgebra.norm_star_mul_self_le_add`
- `CStarAlgebra.RealCStarAlgebra.norm_star_mul_self_le_add'`
- `CStarAlgebra.RealCStarAlgebra.norm_sq_le_norm_mul_star_self_add`
- `CStarAlgebra.star_mul_self_add_star_mul_self_eq_zero`
- `CStarAlgebra.star_mul_self_add_star_mul_self_eq_zero_iff`
- `CStarAlgebra.RealCStarAlgebra.isSelfAdjoint_norm_sq`
- `CStarAlgebra.RealCStarAlgebra.isSelfAdjoint_norm_pow_two_pow`
- `CStarAlgebra.norm_star_mul_self_pow_two_pow`
- `CStarAlgebra.RealCStarAlgebra.isUnit_one_add_star_mul_self`
- `CStarAlgebra.RealCStarAlgebra.isUnit_one_add_mul_star_self`
- `CStarAlgebra.RealCStarAlgebra.isUnit_one_add_sub_star_mul_sub`
- `CStarAlgebra.RealCStarAlgebra.norm_ringInverse_one_add_star_mul_self_le_one`
- `CStarAlgebra.instRealCStarAlgebraReal`
- `CStarAlgebra.instRealCStarAlgebraComplex`
- `CStarAlgebra.instRealCStarAlgebraQuaternion`
- `CStarAlgebra.RealCStarAlgebra.ofCStarAlgebra`
- `CStarAlgebra.matrixRealCStarAlgebra`
- `CStarAlgebra.instRealCStarAlgebraProd`
- `CStarAlgebra.instRealCStarAlgebraPi`
- `CStarAlgebra.StarSubalgebra.realCStarAlgebra`
- `CStarAlgebra.norm_map_le_of_starAlgHom_of_finiteDimensional`
- `CStarAlgebra.norm_map_of_starAlgEquiv_of_finiteDimensional`
- `CStarAlgebra.isometry_of_starAlgEquiv_of_finiteDimensional`
- `CStarAlgebra.starAlgEquivToLinearIsometryEquiv`
- `CStarAlgebra.starAlgEquivToLinearIsometryEquiv_apply`
- `CStarAlgebra.starAlgEquivToLinearIsometryEquiv_symm_apply`
- `CStarAlgebra.complex_isometry_of_starAlgEquiv_of_finiteDimensional`

## References

* Bojan Kuzma, Sushil Singla, *Non-linear classification of finite-dimensional simple
  C^*-algebras*, arXiv:2407.21582 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Quaternion

namespace CStarAlgebra

/-! ### Definition and Basic Norm Inequalities -/

/-- A unital real $C^*$-algebra is a complete unital normed real $*$-algebra satisfying the
$C^*$-identity `‖star x * x‖ = ‖x‖ ^ 2` (`CStarRing`) together with the real $C^*$-positivity
axiom `‖a‖ ^ 2 ≤ ‖star a * a + star b * b‖`. -/
class RealCStarAlgebra (A : Type*) extends
    NormedRing A, StarRing A, CompleteSpace A, CStarRing A,
    NormedAlgebra ℝ A, StarModule ℝ A where
  /-- Real $C^*$-positivity axiom: `‖a‖ ^ 2 ≤ ‖star a * a + star b * b‖`. -/
  norm_sq_le_norm_star_mul_self_add :
    ∀ a b : A, ‖a‖ ^ 2 ≤ ‖star a * a + star b * b‖

section BasicLemmas

variable {A : Type*} [RealCStarAlgebra A]

/-- Symmetry of the real $C^*$-positivity axiom for the second summand:
`‖b‖ ^ 2 ≤ ‖star a * a + star b * b‖`. -/
theorem RealCStarAlgebra.norm_sq_le_norm_add_star_mul_self (a b : A) :
    ‖b‖ ^ 2 ≤ ‖star a * a + star b * b‖ := by
  simpa [add_comm] using RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add b a

/-- Monotonicity of the norm on sums of squares: `‖star a * a‖ ≤ ‖star a * a + star b * b‖`. -/
theorem RealCStarAlgebra.norm_star_mul_self_le_add (a b : A) :
    ‖star a * a‖ ≤ ‖star a * a + star b * b‖ := by
  rw [CStarRing.norm_star_mul_self, ← pow_two]
  exact RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add a b

/-- Monotonicity of the norm on sums of squares for the second summand:
`‖star b * b‖ ≤ ‖star a * a + star b * b‖`. -/
theorem RealCStarAlgebra.norm_star_mul_self_le_add' (a b : A) :
    ‖star b * b‖ ≤ ‖star a * a + star b * b‖ := by
  simpa [add_comm] using RealCStarAlgebra.norm_star_mul_self_le_add b a

/-- Real $C^*$-positivity in the `a * star a + b * star b` convention. -/
theorem RealCStarAlgebra.norm_sq_le_norm_mul_star_self_add (a b : A) :
    ‖a‖ ^ 2 ≤ ‖a * star a + b * star b‖ := by
  simpa [norm_star, star_star] using
    RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add (star a) (star b)

/-- A sum of squares `star a * a + star b * b` vanishes only when both `a = 0` and `b = 0`. -/
theorem star_mul_self_add_star_mul_self_eq_zero {a b : A}
    (h : star a * a + star b * b = 0) : a = 0 ∧ b = 0 := by
  have ha : ‖a‖ ^ 2 ≤ 0 := by
    simpa [h] using RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add a b
  have hb : ‖b‖ ^ 2 ≤ 0 := by
    simpa [h] using RealCStarAlgebra.norm_sq_le_norm_add_star_mul_self a b
  have ha0 : ‖a‖ = 0 := by nlinarith [norm_nonneg a]
  have hb0 : ‖b‖ = 0 := by nlinarith [norm_nonneg b]
  exact ⟨norm_eq_zero.mp ha0, norm_eq_zero.mp hb0⟩

/-- Equivalence characterizing when `star a * a + star b * b = 0` in a real $C^*$-algebra. -/
@[simp]
theorem star_mul_self_add_star_mul_self_eq_zero_iff (a b : A) :
    star a * a + star b * b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨star_mul_self_add_star_mul_self_eq_zero, by rintro ⟨rfl, rfl⟩; simp⟩

/-- Squaring preserves the norm of a self-adjoint element: `‖h ^ 2‖ = ‖h‖ ^ 2`. -/
theorem RealCStarAlgebra.isSelfAdjoint_norm_sq {h : A} (hh : IsSelfAdjoint h) :
    ‖h ^ 2‖ = ‖h‖ ^ 2 := by
  rw [pow_two, hh.norm_mul_self]

/-- Iterated squaring preserves the norm of a self-adjoint element:
`‖h ^ (2 ^ k)‖ = ‖h‖ ^ (2 ^ k)`. -/
theorem RealCStarAlgebra.isSelfAdjoint_norm_pow_two_pow {h : A} (hh : IsSelfAdjoint h) (k : ℕ) :
    ‖h ^ (2 ^ k)‖ = ‖h‖ ^ (2 ^ k) :=
  _root_.IsSelfAdjoint.norm_pow_two_pow hh k

/-- Iterated squaring formula for `star x * x`:
`‖(star x * x) ^ (2 ^ k)‖ = ‖x‖ ^ (2 ^ (k + 1))`. -/
theorem norm_star_mul_self_pow_two_pow (x : A) (k : ℕ) :
    ‖(star x * x) ^ (2 ^ k)‖ = ‖x‖ ^ (2 ^ (k + 1)) := by
  rw [(IsSelfAdjoint.star_mul_self x).norm_pow_two_pow k, CStarRing.norm_star_mul_self,
    ← pow_two, ← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ]

end BasicLemmas

/-! ### Palmer–Goodearl Positive-Unit Lemma -/

section PositiveUnit

variable {A : Type*} [RealCStarAlgebra A]

private lemma norm_inv_one_add_smul_le_one (a : A) {t : ℝ} (ht : 0 ≤ t)
    (hu : IsUnit (1 + t • (star a * a))) :
    ‖((hu.unit⁻¹ : Aˣ) : A)‖ ≤ 1 := by
  let v : Aˣ := hu.unit
  let u : A := (v⁻¹ : Aˣ)
  have hv_eq : (v : A) = 1 + t • (star a * a) := hu.unit_spec
  have hv_sa : IsSelfAdjoint (v : A) := by
    rw [hv_eq]
    refine (IsSelfAdjoint.one A).add ?_
    rw [IsSelfAdjoint, star_smul, star_trivial]
    exact congrArg (t • ·) (IsSelfAdjoint.star_mul_self a).star_eq
  have hvu : (v : A) * star u = 1 := by
    calc (v : A) * star u = star (v : A) * star u := by rw [hv_sa.star_eq]
      _ = star (u * (v : A)) := (star_mul u v).symm
      _ = star (1 : A) := by simp [u]
      _ = 1 := star_one A
  have hu_sa : star u = u := by
    calc star u = 1 * star u := (one_mul _).symm
      _ = (u * (v : A)) * star u := by simp [u]
      _ = u * ((v : A) * star u) := mul_assoc _ _ _
      _ = u := by rw [hvu, mul_one]
  let x : A := u
  let y : A := (Real.sqrt t • a) * u
  have hxy : star x * x + star y * y = u := by
    have hsq : (Real.sqrt t • star a) * (Real.sqrt t • a) = t • (star a * a) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt ht]
    have hsy : star y * y = u * (t • (star a * a)) * u := by
      simp only [y, star_mul, star_smul, star_trivial, hu_sa]
      calc (u * (Real.sqrt t • star a)) * ((Real.sqrt t • a) * u)
          = u * ((Real.sqrt t • star a) * (Real.sqrt t • a)) * u := by simp only [mul_assoc]
        _ = u * (t • (star a * a)) * u := by rw [hsq]
    calc star x * x + star y * y
        = u * u + u * (t • (star a * a)) * u := by simp [x, hu_sa, hsy]
      _ = (u * (1 + t • (star a * a))) * u := by rw [mul_add, mul_one, add_mul]
      _ = (u * (v : A)) * u := by rw [← hv_eq]
      _ = 1 * u := by simp [u]
      _ = u := one_mul u
  have hnorm_sq : ‖u‖ ^ 2 ≤ ‖u‖ := by
    simpa [hxy] using RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add x y
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · linarith
  · exact le_of_mul_le_mul_left (by simpa [pow_two, mul_one] using hnorm_sq) hu_pos

/-- In any unital real $C^*$-algebra, every element of the form `1 + star a * a` is invertible. -/
theorem RealCStarAlgebra.isUnit_one_add_star_mul_self (a : A) :
    IsUnit (1 + star a * a) := by
  by_cases hnt : Subsingleton A
  · exact (Subsingleton.elim (1 + star a * a) 1).symm ▸ isUnit_one
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hnt
  obtain ⟨N, hN⟩ := exists_nat_gt ‖star a * a‖
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (norm_nonneg _) hN
  have hstep : ∀ k : ℕ, IsUnit (1 + ((k : ℝ) / (N : ℝ)) • (star a * a)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hu_norm : ‖((ih.unit⁻¹ : Aˣ) : A)‖ ≤ 1 :=
        norm_inv_one_add_smul_le_one a hk_nonneg ih
      have hpos : 0 < ‖((ih.unit⁻¹ : Aˣ) : A)‖ := Units.norm_pos ih.unit⁻¹
      have hinv_ge : 1 ≤ ‖((ih.unit⁻¹ : Aˣ) : A)‖⁻¹ :=
        (one_le_inv₀ hpos).mpr hu_norm
      have hpert_lt :
          ‖((1 : ℝ) / (N : ℝ)) • (star a * a)‖ < ‖((ih.unit⁻¹ : Aˣ) : A)‖⁻¹ := by
        calc ‖((1 : ℝ) / (N : ℝ)) • (star a * a)‖
            = (N : ℝ)⁻¹ * ‖star a * a‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
          _ < (N : ℝ)⁻¹ * (N : ℝ) := mul_lt_mul_of_pos_left hN (inv_pos.mpr hN_pos)
          _ = 1 := inv_mul_cancel₀ hN_pos.ne'
          _ ≤ ‖((ih.unit⁻¹ : Aˣ) : A)‖⁻¹ := hinv_ge
      have hadd := (ih.unit.add (((1 : ℝ) / (N : ℝ)) • (star a * a)) hpert_lt).isUnit
      have heq : (ih.unit : A) + ((1 : ℝ) / (N : ℝ)) • (star a * a) =
          1 + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (star a * a) := by
        rw [ih.unit_spec, Nat.cast_add, Nat.cast_one, add_div, add_smul, add_assoc]
      exact heq ▸ hadd
  simpa [div_self hN_pos.ne'] using hstep N

/-- In any unital real $C^*$-algebra, every element of the form `1 + a * star a` is invertible. -/
theorem RealCStarAlgebra.isUnit_one_add_mul_star_self (a : A) :
    IsUnit (1 + a * star a) := by
  simpa [star_star] using RealCStarAlgebra.isUnit_one_add_star_mul_self (star a)

/-- In any unital real $C^*$-algebra, the Kaplansky element `1 + (star e - e) * (e - star e)` is
invertible. -/
theorem RealCStarAlgebra.isUnit_one_add_sub_star_mul_sub (e : A) :
    IsUnit (1 + (star e - e) * (e - star e)) := by
  have h : (star e - e) * (e - star e) = star (e - star e) * (e - star e) := by
    rw [star_sub, star_star]
  rw [h]
  exact RealCStarAlgebra.isUnit_one_add_star_mul_self (e - star e)

/-- The inverse of `1 + star a * a` in a unital real $C^*$-algebra has norm at most `1`. -/
theorem RealCStarAlgebra.norm_ringInverse_one_add_star_mul_self_le_one (a : A) :
    ‖Ring.inverse (1 + star a * a)‖ ≤ 1 := by
  have hu : IsUnit (1 + (1 : ℝ) • (star a * a)) := by
    simpa using RealCStarAlgebra.isUnit_one_add_star_mul_self a
  have hle := norm_inv_one_add_smul_le_one a zero_le_one hu
  have h1 : (hu.unit : A) = 1 + star a * a := by simp [one_smul]
  rw [← h1, Ring.inverse_unit]
  exact hle

end PositiveUnit

/-! ### Standard Instances and Constructors -/

section Instances

noncomputable section

/-- The real numbers `ℝ` form a unital real $C^*$-algebra. -/
instance instRealCStarAlgebraReal : RealCStarAlgebra ℝ where
  norm_sq_le_norm_star_mul_self_add a b := by
    have hnonneg : 0 ≤ a * a + b * b := add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)
    simp only [star_trivial]
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg b)

/-- The complex numbers `ℂ` form a unital real $C^*$-algebra with respect to `Complex.normedAlgebra`
and conjugation. -/
instance instRealCStarAlgebraComplex : RealCStarAlgebra ℂ where
  norm_sq_le_norm_star_mul_self_add a b := by
    have hmul : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [RCLike.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hmul a, hmul b, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The real quaternions `ℍ[ℝ]` form a unital real $C^*$-algebra. -/
instance instRealCStarAlgebraQuaternion : RealCStarAlgebra ℍ[ℝ] where
  star_smul r q := by ext <;> simp
  norm_sq_le_norm_star_mul_self_add q p := by
    have hmul : ∀ x : ℍ[ℝ], star x * x = ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) := fun x ↦ by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
    rw [hmul q, hmul p, ← Quaternion.coe_add, Quaternion.norm_coe, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Every unital complex $C^*$-algebra inherits a real $C^*$-algebra structure by restricting
scalars from `ℂ` to `ℝ`. Provided as an explicit constructor rather than a global instance to avoid
a `NormedAlgebra ℝ ℂ` diamond with `Complex.normedAlgebra`. -/
@[expose, instance_reducible] def RealCStarAlgebra.ofCStarAlgebra (A : Type*) [CStarAlgebra A] :
    RealCStarAlgebra A where
  toNormedAlgebra := NormedAlgebra.restrictScalars ℝ ℂ A
  toStarModule := StarModule.complexToReal
  norm_sq_le_norm_star_mul_self_add a b := by
    let : PartialOrder A := CStarAlgebra.spectralOrder A
    have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    have ha : 0 ≤ star a * a := star_mul_self_nonneg a
    have hb : 0 ≤ star b * b := star_mul_self_nonneg b
    calc ‖a‖ ^ 2 = ‖star a * a‖ := by rw [pow_two, CStarRing.norm_star_mul_self]
      _ ≤ ‖star a * a + star b * b‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right hb) ha

section Matrix

open scoped Matrix.Norms.L2Operator

/-- Square matrices `Matrix n n 𝕜` over `𝕜 = ℝ` or `ℂ` with the `ℓ²` operator norm form a unital
real $C^*$-algebra, scoped to `Matrix.Norms.L2Operator` and extending `Matrix.l2OpNormedAlgebraReal`
to avoid scalar-restriction algebra diamonds. -/
@[expose, instance_reducible] def matrixRealCStarAlgebra {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] : RealCStarAlgebra (Matrix n n 𝕜) where
  toNormedAlgebra := Matrix.l2OpNormedAlgebraReal
  toStarModule := ⟨fun r A ↦ by ext i j; simp [Matrix.star_apply, star_smul]⟩
  norm_sq_le_norm_star_mul_self_add A B := by
    let T : Matrix n n 𝕜 ≃⋆ₐ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
      Matrix.toEuclideanCLM
    have hvec : ∀ x : EuclideanSpace 𝕜 n,
        ‖T A x‖ ^ 2 ≤ ‖star A * A + star B * B‖ * ‖x‖ ^ 2 := by
      intro x
      have hinner :
          ((‖T A x‖ ^ 2 + ‖T B x‖ ^ 2 : ℝ) : 𝕜) =
            @inner 𝕜 _ _ x (T (star A * A + star B * B) x) := by
        rw [map_add, map_mul, map_mul, map_star, map_star]
        simp only [add_apply, mul_apply_eq_comp, inner_add_right,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      calc ‖T A x‖ ^ 2 ≤ ‖T A x‖ ^ 2 + ‖T B x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = ‖((‖T A x‖ ^ 2 + ‖T B x‖ ^ 2 : ℝ) : 𝕜)‖ := by
          rw [RCLike.norm_ofReal, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        _ = ‖@inner 𝕜 _ _ x (T (star A * A + star B * B) x)‖ := by rw [hinner]
        _ ≤ ‖x‖ * ‖T (star A * A + star B * B) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖T (star A * A + star B * B)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg x)
        _ = ‖star A * A + star B * B‖ * ‖x‖ ^ 2 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
          ring
    have hop : ‖T A‖ ≤ Real.sqrt ‖star A * A + star B * B‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsqrt := Real.sqrt_le_sqrt (hvec x)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
    rw [← Matrix.l2_opNorm_toEuclideanCLM (n := n) (𝕜 := 𝕜) A]
    have hsq := pow_le_pow_left₀ (norm_nonneg (T A)) hop 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at hsq

scoped[Matrix.Norms.L2Operator] attribute [instance] CStarAlgebra.matrixRealCStarAlgebra

end Matrix

/-- Binary direct products of unital real $C^*$-algebras form a unital real $C^*$-algebra. -/
instance instRealCStarAlgebraProd {A B : Type*} [RealCStarAlgebra A] [RealCStarAlgebra B] :
    RealCStarAlgebra (A × B) where
  norm_sq_le_norm_star_mul_self_add x y := by
    rw [Prod.norm_def]
    rcases le_total ‖x.1‖ ‖x.2‖ with h | h
    · rw [max_eq_right h]
      exact (RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add x.2 y.2).trans
        (le_max_right ‖(star x * x + star y * y).1‖ ‖(star x * x + star y * y).2‖)
    · rw [max_eq_left h]
      exact (RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add x.1 y.1).trans
        (le_max_left ‖(star x * x + star y * y).1‖ ‖(star x * x + star y * y).2‖)

/-- Finite products of unital real $C^*$-algebras form a unital real $C^*$-algebra. -/
instance instRealCStarAlgebraPi {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, RealCStarAlgebra (A i)] : RealCStarAlgebra (∀ i, A i) where
  norm_sq_le_norm_star_mul_self_add x y := by
    have hle : ‖x‖ ≤ Real.sqrt ‖star x * x + star y * y‖ := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      refine Real.le_sqrt_of_sq_le ?_
      exact (RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add (x i) (y i)).trans
        (norm_le_pi_norm (star x * x + star y * y) i)
    have hsq := pow_le_pow_left₀ (norm_nonneg x) hle 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at hsq

/-- A norm-closed real $*$-subalgebra (or any closed subring closed under `star` and `ℝ`-scalar
multiplication) of a unital real $C^*$-algebra is itself a unital real $C^*$-algebra. -/
@[expose, instance_reducible] def StarSubalgebra.realCStarAlgebra {S A : Type*}
    [RealCStarAlgebra A] [SetLike S A] [SubringClass S A] [SMulMemClass S ℝ A]
    [StarMemClass S A] (s : S) (hs : IsClosed (s : Set A)) : RealCStarAlgebra s where
  toCompleteSpace := hs.completeSpace_coe
  norm_mul_self_le x := CStarRing.norm_star_mul_self (x := (x : A)) |>.symm.le
  norm_sq_le_norm_star_mul_self_add a b :=
    RealCStarAlgebra.norm_sq_le_norm_star_mul_self_add (a : A) (b : A)

end

end Instances

/-! ### Finite-Dimensional Norm Uniqueness and Automatic Isometry -/

section FiniteDimensional

/-- Every unital real $*$-algebra homomorphism from a finite-dimensional real $C^*$-algebra to
any real $C^*$-algebra is norm-contractive. -/
theorem norm_map_le_of_starAlgHom_of_finiteDimensional {A B : Type*}
    [RealCStarAlgebra A] [RealCStarAlgebra B] [FiniteDimensional ℝ A]
    (φ : A →⋆ₐ[ℝ] B) (x : A) : ‖φ x‖ ≤ ‖x‖ := by
  have hcont : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  let L : A →L[ℝ] B := ⟨φ.toLinearMap, hcont⟩
  obtain ⟨C, hC_pos, hC⟩ := L.bound
  have hpow : ∀ k : ℕ, ‖φ x‖ ^ (2 ^ (k + 1)) ≤ C * ‖x‖ ^ (2 ^ (k + 1)) := by
    intro k
    calc ‖φ x‖ ^ (2 ^ (k + 1))
        = ‖(star (φ x) * φ x) ^ (2 ^ k)‖ := (norm_star_mul_self_pow_two_pow (φ x) k).symm
      _ = ‖φ ((star x * x) ^ (2 ^ k))‖ := by simp only [map_pow, map_mul, map_star]
      _ ≤ C * ‖(star x * x) ^ (2 ^ k)‖ := hC ((star x * x) ^ (2 ^ k))
      _ = C * ‖x‖ ^ (2 ^ (k + 1)) := by rw [norm_star_mul_self_pow_two_pow]
  have hroot : ∀ k : ℕ, ‖φ x‖ ≤ C ^ (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) * ‖x‖ := by
    intro k
    have hpow' :
        (‖φ x‖ ^ ((2 ^ (k + 1) : ℕ) : ℝ)) ≤
          C * (‖x‖ ^ ((2 ^ (k + 1) : ℕ) : ℝ)) := by
      simpa only [Real.rpow_natCast] using hpow k
    have hr :=
      Real.rpow_le_rpow (by positivity) hpow'
        (by positivity : (0 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹)
    have hexp_ne : ((2 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.rpow_rpow_inv (norm_nonneg _) hexp_ne,
      Real.mul_rpow hC_pos.le (by positivity),
      Real.rpow_rpow_inv (norm_nonneg _) hexp_ne] at hr
    exact hr
  have hexp_tend : Tendsto (fun k : ℕ ↦ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hhalf :
        Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ)) atTop (𝓝 (0 * (1 / 2 : ℝ))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at hhalf
    refine hhalf.congr fun k ↦ ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, one_div, inv_pow, mul_inv]
  have hrhs_tend :
      Tendsto (fun k : ℕ ↦ C ^ (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) * ‖x‖) atTop (𝓝 ‖x‖) := by
    have hcont_pow : ContinuousAt (fun t : ℝ ↦ C ^ t) 0 :=
      Real.continuousAt_const_rpow (ne_of_gt hC_pos)
    simpa using (hcont_pow.tendsto.comp hexp_tend).mul_const ‖x‖
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall hroot)

/-- Every unital real $*$-algebra isomorphism between finite-dimensional real $C^*$-algebras
preserves the norm. -/
theorem norm_map_of_starAlgEquiv_of_finiteDimensional {A B : Type*}
    [RealCStarAlgebra A] [RealCStarAlgebra B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (φ : A ≃⋆ₐ[ℝ] B) (x : A) : ‖φ x‖ = ‖x‖ := by
  refine le_antisymm (norm_map_le_of_starAlgHom_of_finiteDimensional φ.toStarAlgHom x) ?_
  simpa using norm_map_le_of_starAlgHom_of_finiteDimensional φ.symm.toStarAlgHom (φ x)

/-- Every unital real $*$-algebra isomorphism between finite-dimensional real $C^*$-algebras is an
isometry. -/
theorem isometry_of_starAlgEquiv_of_finiteDimensional {A B : Type*}
    [RealCStarAlgebra A] [RealCStarAlgebra B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (φ : A ≃⋆ₐ[ℝ] B) : Isometry φ :=
  AddMonoidHomClass.isometry_of_norm φ (norm_map_of_starAlgEquiv_of_finiteDimensional φ)

/-- A unital real $*$-algebra isomorphism between finite-dimensional real $C^*$-algebras bundled
as a real linear isometric equivalence. -/
noncomputable def starAlgEquivToLinearIsometryEquiv {A B : Type*}
    [RealCStarAlgebra A] [RealCStarAlgebra B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (φ : A ≃⋆ₐ[ℝ] B) : A ≃ₗᵢ[ℝ] B where
  toLinearEquiv := φ.toAlgEquiv.toLinearEquiv
  norm_map' := norm_map_of_starAlgEquiv_of_finiteDimensional φ

/-- Forward evaluation formula for `CStarAlgebra.starAlgEquivToLinearIsometryEquiv`. -/
@[simp]
theorem starAlgEquivToLinearIsometryEquiv_apply {A B : Type*}
    [RealCStarAlgebra A] [RealCStarAlgebra B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (φ : A ≃⋆ₐ[ℝ] B) (x : A) :
    starAlgEquivToLinearIsometryEquiv φ x = φ x := by
  rfl

/-- Inverse evaluation formula for `CStarAlgebra.starAlgEquivToLinearIsometryEquiv`. -/
@[simp]
theorem starAlgEquivToLinearIsometryEquiv_symm_apply {A B : Type*}
    [RealCStarAlgebra A] [RealCStarAlgebra B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (φ : A ≃⋆ₐ[ℝ] B) (y : B) :
    (starAlgEquivToLinearIsometryEquiv φ).symm y = φ.symm y := by
  rfl

/-- Every unital complex $*$-algebra isomorphism between finite-dimensional complex $C^*$-algebras
is an isometry. -/
theorem complex_isometry_of_starAlgEquiv_of_finiteDimensional {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (φ : A ≃⋆ₐ[ℂ] B) : Isometry φ := by
  let : RealCStarAlgebra A := RealCStarAlgebra.ofCStarAlgebra A
  let : RealCStarAlgebra B := RealCStarAlgebra.ofCStarAlgebra B
  have : FiniteDimensional ℝ A := .trans ℝ ℂ A
  have : FiniteDimensional ℝ B := .trans ℝ ℂ B
  exact isometry_of_starAlgEquiv_of_finiteDimensional (φ.restrictScalars ℝ)

end FiniteDimensional

end CStarAlgebra
