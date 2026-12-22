module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Square

/-!
# Euclidean Quadratic Forms and Grade Reduction in Real Inner-Product Clifford Algebras

This module equips any real inner product space `V` with its canonical positive-definite Euclidean
quadratic form `QuadraticForm.ofRealInner V` (`x ↦ ⟪x, x⟫ = ‖x‖ ^ 2`) and establishes the
grade-reduction and sandwich-power invariance identities in
`CliffordAlgebra (QuadraticForm.ofRealInner V)` (as well as over general commutative rings with `2`
invertible).

## Main declarations

- `QuadraticForm.ofRealInner`, `QuadraticForm.ofRealInner_def`,
  `QuadraticForm.ofRealInner_apply`, `QuadraticForm.ofRealInner_eq_norm_sq`,
  `QuadraticForm.polar_ofRealInner`, `QuadraticForm.associated_ofRealInner`,
  `QuadraticForm.isOrtho_ofRealInner_iff`, `QuadraticForm.posDef_ofRealInner`,
  `QuadraticForm.nondegenerate_ofRealInner`: canonical Euclidean quadratic form on `V`.
- `CliffordAlgebra.bivector_mul_ι`, `CliffordAlgebra.ι_mul_bivector`,
  `CliffordAlgebra.bivector_mul_ι_mem_range_ι`, `CliffordAlgebra.bivector_mul_ι_of_sq_eq_one`,
  `CliffordAlgebra.pow_ι_mul_ι_mul_ι_eq`, `CliffordAlgebra.pow_ι_mul_ι_mul_ι_mem_range_ι`:
  general bivector-vector grade-reduction and iterated sandwich-power identities over
  commutative rings with `2` invertible.
- `CliffordAlgebra.ι_sq_ofRealInner`, `CliffordAlgebra.ι_sq_one_of_norm_eq_one`,
  `CliffordAlgebra.norm_eq_one_iff_ι_sq_one`, `CliffordAlgebra.ι_mul_ι_ofRealInner`,
  `CliffordAlgebra.ι_mul_ι_mem_sup_bivector`, `CliffordAlgebra.bivector_mul_ι_ofRealInner`,
  `CliffordAlgebra.bivector_mul_self_ofRealInner`,
  `CliffordAlgebra.pow_ι_mul_ι_mul_ι_eq_of_norm_eq_one`,
  `CliffordAlgebra.pow_ι_mul_ι_mul_ι_mem_range_ι_ofRealInner`,
  `CliffordAlgebra.pow_ι_mul_ι_mul_ι_mem_range_ι_of_norm_eq_one`,
  `CliffordAlgebra.bivector_orthonormalBasis_mul_ι`,
  `CliffordAlgebra.bivector_orthonormalBasis_mul_ι_add_symm`,
  `CliffordAlgebra.sandwich_orthonormalBasis_eq`: Euclidean Clifford grade-reduction and
  orthonormal-basis coordinate formulas.

## References

* Orgest Zaka, *Vector Invariance and Structural Closure of Julia-Type Iterations in Clifford
  Algebra*, arXiv:2605.20252 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace QuadraticForm

section RealInnerProduct

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The canonical Euclidean quadratic form `x ↦ ⟪x, x⟫` on a real inner product space `V`. -/
@[expose]
noncomputable def ofRealInner : QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap (innerₗ V)

/-- Defining formula for `QuadraticForm.ofRealInner`. -/
theorem ofRealInner_def : ofRealInner V = LinearMap.BilinMap.toQuadraticMap (innerₗ V) :=
  rfl

variable {V}

/-- Evaluation of `QuadraticForm.ofRealInner` on `x : V` is `⟪x, x⟫`. -/
@[simp, grind =]
theorem ofRealInner_apply (x : V) : ofRealInner V x = ⟪x, x⟫ :=
  rfl

/-- `QuadraticForm.ofRealInner V x` equals the squared norm `‖x‖ ^ 2`. -/
theorem ofRealInner_eq_norm_sq (x : V) : ofRealInner V x = ‖x‖ ^ 2 := by
  rw [ofRealInner_apply, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]

/-- The polar form of `QuadraticForm.ofRealInner V` is `2 * ⟪x, y⟫`. -/
@[simp, grind =]
theorem polar_ofRealInner (x y : V) :
    QuadraticMap.polar (ofRealInner V) x y = 2 * ⟪x, y⟫ := by
  rw [ofRealInner_def, LinearMap.BilinMap.polar_toQuadraticMap, innerₗ_apply_apply,
    innerₗ_apply_apply, real_inner_comm y x, two_mul]

/-- The symmetric bilinear form associated to `QuadraticForm.ofRealInner V` is `innerₗ V`. -/
@[simp]
theorem associated_ofRealInner :
    QuadraticMap.associated (ofRealInner V) = innerₗ V := by
  rw [ofRealInner_def]
  exact QuadraticMap.associated_left_inverse' ℝ (flip_innerₗ V)

/-- Orthogonality for `QuadraticForm.ofRealInner V` coincides with `⟪x, y⟫ = 0`. -/
@[simp, grind =]
theorem isOrtho_ofRealInner_iff (x y : V) :
    (ofRealInner V).IsOrtho x y ↔ ⟪x, y⟫ = 0 := by
  rw [ofRealInner_def, LinearMap.BilinForm.toQuadraticMap_isOrtho (isSymm_inner (E := V)),
    innerₗ_apply_apply]

/-- `QuadraticForm.ofRealInner V` is positive definite on any real inner product space. -/
theorem posDef_ofRealInner : (ofRealInner V).PosDef := by
  intro x hx
  rw [ofRealInner_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

/-- `QuadraticForm.ofRealInner V` is nondegenerate on any real inner product space. -/
theorem nondegenerate_ofRealInner : (ofRealInner V).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_associated,
    associated_ofRealInner, LinearMap.ker_eq_bot]
  intro x y hxy
  have hsub : ⟪x - y, x - y⟫ = 0 := by
    rw [inner_sub_left, ← innerₗ_apply_apply, ← innerₗ_apply_apply, hxy, sub_self]
  rw [← ofRealInner_apply, ofRealInner_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
    at hsub
  exact hsub

end RealInnerProduct

end QuadraticForm

namespace CliffordAlgebra

section CommRing

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M)

/-- Multiplying `bivector Q x y` on the right by `ι Q y` reduces to the vector
`ι Q (Q y • x - (⅟(2 : R) * QuadraticMap.polar Q x y) • y)`. -/
theorem bivector_mul_ι (x y : M) :
    bivector Q x y * ι Q y =
      ι Q (Q y • x - (⅟(2 : R) * QuadraticMap.polar Q x y) • y) := by
  have hright := congrArg (· * ι Q y) (ι_mul_ι_eq_bivector_add Q x y)
  rw [mul_assoc, ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def, ← map_smul, add_mul,
    smul_mul_assoc, ← Algebra.smul_def, smul_smul, ← map_smul] at hright
  rw [map_sub]
  exact eq_sub_of_add_eq hright.symm

/-- Multiplying `ι Q y` on the right by `bivector Q y x` reduces to the vector
`ι Q (Q y • x - (⅟(2 : R) * QuadraticMap.polar Q x y) • y)`. -/
theorem ι_mul_bivector (x y : M) :
    ι Q y * bivector Q y x =
      ι Q (Q y • x - (⅟(2 : R) * QuadraticMap.polar Q x y) • y) := by
  have hleft := congrArg (ι Q y * ·) (ι_mul_ι_eq_bivector_add Q y x)
  rw [← mul_assoc, ι_sq_scalar, ← Algebra.smul_def, ← map_smul, mul_add, mul_smul_comm,
    ← Algebra.commutes, ← Algebra.smul_def, smul_smul, QuadraticMap.polar_comm Q y x,
    ← map_smul] at hleft
  rw [map_sub]
  exact eq_sub_of_add_eq hleft.symm

/-- Right multiplication of `bivector Q x y` by `ι Q y` lies in `LinearMap.range (ι Q)`. -/
theorem bivector_mul_ι_mem_range_ι (x y : M) :
    bivector Q x y * ι Q y ∈ LinearMap.range (ι Q) :=
  ⟨_, (bivector_mul_ι Q x y).symm⟩

/-- When `Q y = 1`, `bivector Q x y * ι Q y` equals the orthogonal rejection
`ι Q (x - (⅟(2 : R) * QuadraticMap.polar Q x y) • y)`. -/
theorem bivector_mul_ι_of_sq_eq_one {x y : M} (hy : Q y = 1) :
    bivector Q x y * ι Q y =
      ι Q (x - (⅟(2 : R) * QuadraticMap.polar Q x y) • y) := by
  rw [bivector_mul_ι, hy, one_smul]

/-- For every `p : ℕ`, `(ι Q x * ι Q y) ^ p * ι Q y` is an `R`-linear combination of `ι Q y`
and `bivector Q x y * ι Q y` (hence lies in `LinearMap.range (ι Q)`). -/
theorem pow_ι_mul_ι_mul_ι_eq (x y : M) (p : ℕ) :
    ∃ a b : R, (ι Q x * ι Q y) ^ p * ι Q y = a • ι Q y + b • (bivector Q x y * ι Q y) := by
  set s : R := ⅟(2 : R) * QuadraticMap.polar Q x y
  set d : R := s ^ 2 - Q x * Q y
  have hprod : ι Q x * ι Q y = algebraMap R (CliffordAlgebra Q) s + bivector Q x y := by
    rw [ι_mul_ι_eq_bivector_add, Algebra.smul_def, Algebra.commutes, ← map_mul,
      mul_comm (QuadraticMap.polar Q x y), add_comm]
  have hbiv_sq : bivector Q x y * bivector Q x y = algebraMap R (CliffordAlgebra Q) d :=
    bivector_mul_self x y
  induction p with
  | zero =>
    exact ⟨1, 0, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, hk⟩ := ih
    refine ⟨a * s + b * d, a + b * s, ?_⟩
    calc
      (ι Q x * ι Q y) ^ (k + 1) * ι Q y
        = (ι Q x * ι Q y) * ((ι Q x * ι Q y) ^ k * ι Q y) := by
            rw [pow_succ', mul_assoc]
      _ = (algebraMap R (CliffordAlgebra Q) s + bivector Q x y) *
            (a • ι Q y + b • (bivector Q x y * ι Q y)) := by
            rw [hk, hprod]
      _ = (a * s + b * d) • ι Q y + (a + b * s) • (bivector Q x y * ι Q y) := by
            rw [add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
              mul_smul_comm, mul_smul_comm, ← mul_assoc (bivector Q x y) (bivector Q x y),
              hbiv_sq, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
              smul_smul, smul_smul, smul_smul]
            module

/-- For every `p : ℕ`, `(ι Q x * ι Q y) ^ p * ι Q y` belongs to `LinearMap.range (ι Q)`. -/
theorem pow_ι_mul_ι_mul_ι_mem_range_ι (x y : M) (p : ℕ) :
    (ι Q x * ι Q y) ^ p * ι Q y ∈ LinearMap.range (ι Q) := by
  obtain ⟨a, b, hab⟩ := pow_ι_mul_ι_mul_ι_eq Q x y p
  rw [hab]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ y))
    (Submodule.smul_mem _ _ (bivector_mul_ι_mem_range_ι Q x y))

end CommRing

section RealInnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In `CliffordAlgebra (QuadraticForm.ofRealInner V)`, the square of a vector `ι Q x` is the
scalar `‖x‖ ^ 2`. -/
theorem ι_sq_ofRealInner (x : V) :
    ι (QuadraticForm.ofRealInner V) x * ι (QuadraticForm.ofRealInner V) x =
      algebraMap ℝ (CliffordAlgebra (QuadraticForm.ofRealInner V)) (‖x‖ ^ 2) := by
  rw [ι_sq_scalar, QuadraticForm.ofRealInner_eq_norm_sq]

/-- For a unit vector `n : V` (`‖n‖ = 1`), `ι (ofRealInner V) n` squares to `1`. -/
theorem ι_sq_one_of_norm_eq_one {n : V} (hn : ‖n‖ = 1) :
    ι (QuadraticForm.ofRealInner V) n * ι (QuadraticForm.ofRealInner V) n = 1 := by
  rw [ι_sq_ofRealInner, hn, one_pow, map_one]

/-- A vector `n : V` is a unit vector if and only if `ι (ofRealInner V) n` squares to `1`. -/
theorem norm_eq_one_iff_ι_sq_one (n : V) :
    ‖n‖ = 1 ↔ ι (QuadraticForm.ofRealInner V) n * ι (QuadraticForm.ofRealInner V) n = 1 := by
  refine ⟨ι_sq_one_of_norm_eq_one, fun h ↦ ?_⟩
  rw [ι_sq_ofRealInner, ← map_one (algebraMap ℝ (CliffordAlgebra (QuadraticForm.ofRealInner V)))]
    at h
  have hsq : ‖n‖ ^ 2 = 1 := algebraMap_injective (QuadraticForm.ofRealInner V) h
  nlinarith [norm_nonneg n]

/-- Geometric product decomposition `ι x * ι y = algebraMap ℝ _ ⟪x, y⟫ + bivector Q x y`
in `CliffordAlgebra (QuadraticForm.ofRealInner V)`. -/
theorem ι_mul_ι_ofRealInner (x y : V) :
    ι (QuadraticForm.ofRealInner V) x * ι (QuadraticForm.ofRealInner V) y =
      algebraMap ℝ (CliffordAlgebra (QuadraticForm.ofRealInner V)) ⟪x, y⟫ +
        bivector (QuadraticForm.ofRealInner V) x y := by
  rw [ι_mul_ι_eq_bivector_add, QuadraticForm.polar_ofRealInner, map_mul, ← Algebra.smul_def,
    smul_smul, invOf_mul_self, one_smul, add_comm]

/-- The geometric product `ι x * ι y` of two vectors in a real inner product space lies in the
direct sum of the scalar (grade-0) and bivector (grade-2) subspaces. -/
theorem ι_mul_ι_mem_sup_bivector (x y : V) :
    ι (QuadraticForm.ofRealInner V) x * ι (QuadraticForm.ofRealInner V) y ∈
      LinearMap.range (Algebra.linearMap ℝ (CliffordAlgebra (QuadraticForm.ofRealInner V))) ⊔
        LinearMap.range (bivectorExterior (QuadraticForm.ofRealInner V)) := by
  rw [ι_mul_ι_ofRealInner]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_left ⟨⟪x, y⟫, rfl⟩
  · exact Submodule.mem_sup_right
      ⟨exteriorPower.ιMulti ℝ 2 ![x, y], bivectorExterior_apply_ιMulti _ x y⟩

/-- **Grade reduction mechanism** in a real inner product space: when `‖n‖ = 1`, right
multiplication of the bivector `bivector Q x n` by `ι Q n` equals the orthogonal rejection
`ι Q (x - ⟪x, n⟫ • n)`. -/
theorem bivector_mul_ι_ofRealInner {x n : V} (hn : ‖n‖ = 1) :
    bivector (QuadraticForm.ofRealInner V) x n * ι (QuadraticForm.ofRealInner V) n =
      ι (QuadraticForm.ofRealInner V) (x - ⟪x, n⟫ • n) := by
  have hQ : QuadraticForm.ofRealInner V n = 1 := by
    rw [QuadraticForm.ofRealInner_eq_norm_sq, hn, one_pow]
  rw [bivector_mul_ι_of_sq_eq_one (QuadraticForm.ofRealInner V) hQ,
    QuadraticForm.polar_ofRealInner, ← mul_assoc, invOf_mul_self, one_mul]

/-- The square of `bivector (QuadraticForm.ofRealInner V) x y` is the scalar
`⟪x, y⟫ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2`. -/
theorem bivector_mul_self_ofRealInner (x y : V) :
    bivector (QuadraticForm.ofRealInner V) x y * bivector (QuadraticForm.ofRealInner V) x y =
      algebraMap ℝ (CliffordAlgebra (QuadraticForm.ofRealInner V))
        (⟪x, y⟫ ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [bivector_mul_self, QuadraticForm.polar_ofRealInner, ← mul_assoc, invOf_mul_self, one_mul,
    QuadraticForm.ofRealInner_eq_norm_sq, QuadraticForm.ofRealInner_eq_norm_sq]

/-- For a unit vector `n : V` (`‖n‖ = 1`) and every `p : ℕ`, `(ι Q x * ι Q n) ^ p * ι Q n`
lies in the real span of `ι Q n` and the orthogonal rejection `ι Q (x - ⟪x, n⟫ • n)`. -/
theorem pow_ι_mul_ι_mul_ι_eq_of_norm_eq_one {x n : V} (hn : ‖n‖ = 1) (p : ℕ) :
    ∃ a b : ℝ,
      (ι (QuadraticForm.ofRealInner V) x * ι (QuadraticForm.ofRealInner V) n) ^ p *
          ι (QuadraticForm.ofRealInner V) n =
        a • ι (QuadraticForm.ofRealInner V) n +
          b • ι (QuadraticForm.ofRealInner V) (x - ⟪x, n⟫ • n) := by
  obtain ⟨a, b, hab⟩ := pow_ι_mul_ι_mul_ι_eq (QuadraticForm.ofRealInner V) x n p
  refine ⟨a, b, ?_⟩
  rw [hab, bivector_mul_ι_ofRealInner hn]

/-- Iterated geometric-product sandwich power `(ι x * ι n) ^ p * ι n` in
`CliffordAlgebra (QuadraticForm.ofRealInner V)` lies in the grade-1 vector subspace for all
`p : ℕ`. -/
theorem pow_ι_mul_ι_mul_ι_mem_range_ι_ofRealInner (x n : V) (p : ℕ) :
    (ι (QuadraticForm.ofRealInner V) x * ι (QuadraticForm.ofRealInner V) n) ^ p *
        ι (QuadraticForm.ofRealInner V) n ∈
      LinearMap.range (ι (QuadraticForm.ofRealInner V)) :=
  pow_ι_mul_ι_mul_ι_mem_range_ι (QuadraticForm.ofRealInner V) x n p

/-- For a unit vector `n : V` (`‖n‖ = 1`) and every `p : ℕ`, `(ι Q x * ι Q n) ^ p * ι Q n`
belongs to `LinearMap.range (ι (QuadraticForm.ofRealInner V))`. -/
theorem pow_ι_mul_ι_mul_ι_mem_range_ι_of_norm_eq_one {x n : V} (hn : ‖n‖ = 1) (p : ℕ) :
    (ι (QuadraticForm.ofRealInner V) x * ι (QuadraticForm.ofRealInner V) n) ^ p *
        ι (QuadraticForm.ofRealInner V) n ∈
      LinearMap.range (ι (QuadraticForm.ofRealInner V)) := by
  obtain ⟨a, b, hab⟩ := pow_ι_mul_ι_mul_ι_eq_of_norm_eq_one hn p
  rw [hab]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ n))
    (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ (x - ⟪x, n⟫ • n)))

section OrthonormalBasis

variable {ιIdx : Type*} [Fintype ιIdx] (b : OrthonormalBasis ιIdx ℝ V)

/-- For distinct orthonormal basis vectors `b i` and `b j`, `bivector Q (b i) (b j) * ι Q (b j)`
equals `ι Q (b i)`. -/
theorem bivector_orthonormalBasis_mul_ι {i j : ιIdx} (hij : i ≠ j) :
    bivector (QuadraticForm.ofRealInner V) (b i) (b j) *
        ι (QuadraticForm.ofRealInner V) (b j) =
      ι (QuadraticForm.ofRealInner V) (b i) := by
  rw [bivector_mul_ι_ofRealInner (b.orthonormal.1 j), b.orthonormal.2 hij, zero_smul, sub_zero]

/-- For pairwise distinct orthonormal basis vectors `b i`, `b j`, `b k`, the trivector-bearing
sum `bivector Q (b i) (b j) * ι Q (b k) + bivector Q (b k) (b j) * ι Q (b i)` vanishes. -/
theorem bivector_orthonormalBasis_mul_ι_add_symm {i j k : ιIdx} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    bivector (QuadraticForm.ofRealInner V) (b i) (b j) *
        ι (QuadraticForm.ofRealInner V) (b k) +
      bivector (QuadraticForm.ofRealInner V) (b k) (b j) *
        ι (QuadraticForm.ofRealInner V) (b i) = 0 := by
  set Q := QuadraticForm.ofRealInner V
  have hij_o : Q.IsOrtho (b i) (b j) :=
    (QuadraticForm.isOrtho_ofRealInner_iff (b i) (b j)).mpr (b.orthonormal.2 hij)
  have hkj_o : Q.IsOrtho (b k) (b j) :=
    (QuadraticForm.isOrtho_ofRealInner_iff (b k) (b j)).mpr (b.orthonormal.2 hjk.symm)
  have hjk_o : Q.IsOrtho (b j) (b k) :=
    (QuadraticForm.isOrtho_ofRealInner_iff (b j) (b k)).mpr (b.orthonormal.2 hjk)
  have hik_o : Q.IsOrtho (b i) (b k) :=
    (QuadraticForm.isOrtho_ofRealInner_iff (b i) (b k)).mpr (b.orthonormal.2 hik)
  rw [bivector_eq_ι_mul_ι_of_isOrtho Q hij_o, bivector_eq_ι_mul_ι_of_isOrtho Q hkj_o]
  have h1 : ι Q (b i) * ι Q (b j) * ι Q (b k) = -(ι Q (b j) * ι Q (b i) * ι Q (b k)) := by
    rw [ι_mul_ι_comm_of_isOrtho hij_o, neg_mul]
  have h2 : ι Q (b j) * ι Q (b i) * ι Q (b k) = -(ι Q (b j) * ι Q (b k) * ι Q (b i)) := by
    rw [mul_assoc, ι_mul_ι_comm_of_isOrtho hik_o, mul_neg, mul_assoc]
  have h3 : ι Q (b j) * ι Q (b k) * ι Q (b i) = -(ι Q (b k) * ι Q (b j) * ι Q (b i)) := by
    rw [ι_mul_ι_comm_of_isOrtho hjk_o, neg_mul]
  rw [h1, h2, h3, neg_neg, neg_add_cancel]

/-- Explicit coordinate expansion of the quadratic sandwich `(ι x * ι (b i₀)) ^ 2 * ι (b i₀)` in
an orthonormal basis `b` of `V`. -/
theorem sandwich_orthonormalBasis_eq [DecidableEq ιIdx] (i₀ : ιIdx) (x : V) :
    (ι (QuadraticForm.ofRealInner V) x * ι (QuadraticForm.ofRealInner V) (b i₀)) ^ 2 *
        ι (QuadraticForm.ofRealInner V) (b i₀) =
      (⟪x, b i₀⟫ ^ 2 - ∑ k ∈ Finset.univ.erase i₀, ⟪x, b k⟫ ^ 2) •
          ι (QuadraticForm.ofRealInner V) (b i₀) +
        (2 : ℝ) •
          ∑ k ∈ Finset.univ.erase i₀,
            (⟪x, b i₀⟫ * ⟪x, b k⟫) • ι (QuadraticForm.ofRealInner V) (b k) := by
  set Q := QuadraticForm.ofRealInner V
  set s : ℝ := ⟪x, b i₀⟫
  have hb0 : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hprod : ι Q x * ι Q (b i₀) = algebraMap ℝ (CliffordAlgebra Q) s + bivector Q x (b i₀) :=
    ι_mul_ι_ofRealInner x (b i₀)
  have hbiv_sq :
      bivector Q x (b i₀) * bivector Q x (b i₀) =
        algebraMap ℝ (CliffordAlgebra Q) (s ^ 2 - ‖x‖ ^ 2) := by
    rw [bivector_mul_self_ofRealInner, hb0, one_pow, mul_one]
  have hexp :
      (ι Q x * ι Q (b i₀)) ^ 2 * ι Q (b i₀) =
        (2 * s ^ 2 - ‖x‖ ^ 2) • ι Q (b i₀) + (2 * s) • ι Q (x - s • b i₀) := by
    rw [sq, hprod, add_mul, mul_add, mul_add, add_mul, add_mul, add_mul]
    rw [← map_mul, ← Algebra.commutes s (bivector Q x (b i₀)), hbiv_sq]
    rw [mul_assoc (algebraMap ℝ (CliffordAlgebra Q) s) (bivector Q x (b i₀)) (ι Q (b i₀)),
      bivector_mul_ι_ofRealInner hb0]
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def]
    module
  have hnorm_sq : ‖x‖ ^ 2 = s ^ 2 + ∑ k ∈ Finset.univ.erase i₀, ⟪x, b k⟫ ^ 2 := by
    have hparseval : ∑ k : ιIdx, ‖⟪b k, x⟫‖ ^ 2 = ‖x‖ ^ 2 := b.sum_sq_norm_inner_right x
    have hsum : ∑ k : ιIdx, ⟪x, b k⟫ ^ 2 = ‖x‖ ^ 2 := by
      refine Eq.trans ?_ hparseval
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
    rw [← hsum, ← Finset.add_sum_erase Finset.univ (fun k ↦ ⟪x, b k⟫ ^ 2) (Finset.mem_univ i₀)]
  have hrej :
      ι Q (x - s • b i₀) = ∑ k ∈ Finset.univ.erase i₀, ⟪x, b k⟫ • ι Q (b k) := by
    have hx_eq : x = s • b i₀ + ∑ k ∈ Finset.univ.erase i₀, ⟪x, b k⟫ • b k := by
      have hrepr : ∑ k : ιIdx, ⟪b k, x⟫ • b k = x := b.sum_repr' x
      have hrepr' : ∑ k : ιIdx, ⟪x, b k⟫ • b k = x := by
        simpa only [real_inner_comm] using hrepr
      conv_lhs =>
        rw [← hrepr', ← Finset.add_sum_erase Finset.univ (fun k ↦ ⟪x, b k⟫ • b k)
          (Finset.mem_univ i₀)]
    conv_lhs => rw [hx_eq, add_sub_cancel_left, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ map_smul (ι Q) _ _
  rw [hexp, hnorm_sq, hrej, Finset.smul_sum, Finset.smul_sum]
  have hcoeff1 : 2 * s ^ 2 - (s ^ 2 + ∑ k ∈ Finset.univ.erase i₀, ⟪x, b k⟫ ^ 2) =
      s ^ 2 - ∑ k ∈ Finset.univ.erase i₀, ⟪x, b k⟫ ^ 2 := by
    ring
  rw [hcoeff1]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, mul_assoc]

end OrthonormalBasis

end RealInnerProduct

end CliffordAlgebra
