/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SpecialOrthogonalGroup
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.Quaternion.Basic
public import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal

import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Cross-Product Lie Algebra, Quaternionic Spinor Cover, and Stiefel Diffeomorphism of SO(3)

This module develops the three-dimensional Lie-theoretic and spinor geometry of
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. The cross-product Lie algebra isomorphism `Matrix.so3HatLinearEquiv` identifying
   `EuclideanSpace ℝ (Fin 3)` with
   $\mathfrak{so}(3) = \mathrm{skewAdjoint}(\mathrm{Mat}_{3\times 3}(\mathbb{R}))$,
   together with its cross-product action on $\mathbb{R}^3$ and commutator bracket identity.
2. The smooth ($C^\infty$) two-sheeted quaternionic adjoint spinor covering map
   `Quaternion.sphereToSO3` from `Metric.sphere (0 : ℍ[ℝ]) 1` onto $\mathrm{SO}(3)$, its
   antipodal fibers $\{q, -q\}$ with distinct sheets, its explicit infinitesimal formula
   $d\iota_{\pi_1(q)}(d(\pi_1)_q(v)) = \pi_1(q)\,\widehat{2\xi_{\mathrm{im}}}$, and its smooth
   immersion property.
3. The $\mathrm{SO}(3)$-equivariant $C^\infty$ diffeomorphism
   `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup` identifying the unit tangent bundle
   $\mathrm{UT}(\mathbb{S}^2) = V_2(\mathbb{R}^3)$ (`TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2`)
   with $\mathrm{SO}(3)$.

## Main definitions

* `Matrix.SpecialOrthogonalGroup.SO3Manifold.instChartedSpaceSO3`,
  `Matrix.SpecialOrthogonalGroup.SO3Manifold.instIsManifoldSO3`,
  `Matrix.SpecialOrthogonalGroup.SO3Manifold.instLieGroupSO3`: scoped three-dimensional manifold
  and real Lie group instances on `Matrix.specialOrthogonalGroup (Fin 3) ℝ` modeled on `𝓡 3`.
* `Matrix.so3Hat`, `Matrix.so3HatLinearEquiv`: cross-product hat map and $\mathbb{R}$-linear
  equivalence $\mathbb{R}^3 \simeq \mathfrak{so}(3)$.
* `Quaternion.sphereConjMatrix`, `Quaternion.sphereToSO3`: quaternionic conjugation matrix and
  adjoint covering map $\pi_1 \colon \mathbb{S}^3 \to \mathrm{SO}(3)$.
* `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup`: smooth diffeomorphism upgrading
  `TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup`.

## Main results

* `Matrix.so3Hat_mulVec`, `Matrix.so3Hat_mul_sub_mul`: cross-product action and Lie bracket
  isomorphism for `Matrix.so3Hat`.
* `Quaternion.sphereConjMatrix_mem_specialOrthogonalGroup`, `Quaternion.contMDiff_sphereToSO3`,
  `Quaternion.surjective_sphereToSO3`, `Quaternion.sphereToSO3_eq_one_iff`,
  `Quaternion.sphereToSO3_eq_iff`, `Quaternion.neg_ne_self_sphere`: smoothness, surjectivity,
  and exact two-point antipodal fiber characterization of `Quaternion.sphereToSO3`.
* `Quaternion.mvfderiv_subtypeVal_mfderiv_sphereToSO3`, `Quaternion.injective_mfderiv_sphereToSO3`,
  `Quaternion.isImmersion_sphereToSO3`: explicit differential formula, injectivity of `mfderiv`,
  and smooth immersion property of the quaternionic spinor cover.
* `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup_toHomeomorph`,
  `Matrix.coe_stiefelTwoDiffeomorphSpecialOrthogonalGroup_apply`,
  `Matrix.coe_stiefelTwoDiffeomorphSpecialOrthogonalGroup_symm_apply`,
  `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup_symm_one`,
  `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup_symm_mul_apply`: coordinate formulas and
  left $\mathrm{SO}(3)$-equivariance of the Stiefel diffeomorphism.

## References

* J. Stillwell, *Naive Lie Theory*, Undergraduate Texts in Mathematics, Springer, New York, 2008,
  doi:10.1007/978-0-387-78214-0.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics, vol. 98, Springer, Berlin, 1985, doi:10.1007/978-3-662-12918-0.
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics, vol. 222, Springer, Cham, 2015, doi:10.1007/978-3-319-13467-3.
* J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups*, Geometry and Computing,
  vol. 12, Springer, Cham, 2020, doi:10.1007/978-3-030-46040-2.
* Albert Chern, Sadashige Ishida, *Area formula for spherical polygons via prequantization*,
  arXiv:2303.14555 (2023) (source licensed under CC BY 4.0).

## Tags

SO(3), spinor cover, quaternions, cross product, Stiefel manifold, Lie group
-/

public section

open Function Set WithLp
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

/-! ### 1. Three-Dimensional `SO(3)` Scoped Manifold Structure and Cross-Product Lie Algebra -/

namespace Matrix

namespace SpecialOrthogonalGroup.SO3Manifold

open scoped SpecialOrthogonalGroup.CayleyManifold

/-- Three-dimensional charted space structure on `Matrix.specialOrthogonalGroup (Fin 3) ℝ`
modeled directly on `EuclideanSpace ℝ (Fin 3)` via `Nat.choose 3 2 = 3`. -/
@[instance_reducible]
noncomputable scoped instance instChartedSpaceSO3 :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (specialOrthogonalGroup (Fin 3) ℝ) :=
  CayleyManifold.instChartedSpaceSpecialOrthogonalGroup (n := Fin 3)

/-- Smooth three-dimensional boundaryless manifold structure on `SO(3)` modeled on `𝓡 3`. -/
scoped instance instIsManifoldSO3 :
    IsManifold (𝓡 3) ∞ (specialOrthogonalGroup (Fin 3) ℝ) :=
  CayleyManifold.instIsManifoldSpecialOrthogonalGroup (n := Fin 3)

/-- Smooth three-dimensional real Lie group structure on `SO(3)` modeled on `𝓡 3`. -/
scoped instance instLieGroupSO3 :
    LieGroup (𝓡 3) ∞ (specialOrthogonalGroup (Fin 3) ℝ) :=
  CayleyManifold.instLieGroupSpecialOrthogonalGroup (n := Fin 3)

end SpecialOrthogonalGroup.SO3Manifold

section SO3Hat

/-- The three-dimensional cross-product hat map $w \mapsto \widehat{w}$ from
`EuclideanSpace ℝ (Fin 3)` into `skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ)`. -/
@[expose]
def so3Hat : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) where
  toFun w := ⟨Matrix.of ![![0, -w 2, w 1], ![w 2, 0, -w 0], ![-w 1, w 0, 0]], by
    rw [mem_skewAdjoint_matrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_add' u w := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c w := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Definitional unfolding of `Matrix.so3Hat` in ambient $3 \times 3$ matrix coordinates. -/
theorem so3Hat_def (w : EuclideanSpace ℝ (Fin 3)) :
    (so3Hat w : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, -w 2, w 1], ![w 2, 0, -w 0], ![-w 1, w 0, 0]] :=
  rfl

/-- Ambient $3 \times 3$ matrix coercion of `Matrix.so3Hat w`. -/
@[simp, grind =]
theorem coe_so3Hat_apply (w : EuclideanSpace ℝ (Fin 3)) :
    (so3Hat w).val = Matrix.of ![![0, -w 2, w 1], ![w 2, 0, -w 0], ![-w 1, w 0, 0]] :=
  rfl

/-- Bundled $\mathbb{R}$-linear equivalence identifying `EuclideanSpace ℝ (Fin 3)` with
`skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ)` via `Matrix.so3Hat`. -/
@[expose]
noncomputable def so3HatLinearEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
  LinearEquiv.ofLinearMap so3Hat
    { toFun := fun A ↦ toLp 2 ![A.val 2 1, A.val 0 2, A.val 1 0]
      map_add' := fun A B ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c A ↦ by ext i; fin_cases i <;> simp }
    (LinearMap.ext fun A ↦ Subtype.ext <| by
      have hA : A.valᵀ = -A.val := mem_skewAdjoint_matrix_iff.mp A.property
      ext i j; have hij := congrFun₂ hA i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] at hij ⊢ <;> linarith)
    (LinearMap.ext fun w ↦ by ext i; fin_cases i <;> simp)

/-- Definitional unfolding of `Matrix.so3HatLinearEquiv` as a linear map. -/
theorem so3HatLinearEquiv_def : so3HatLinearEquiv.toLinearMap = so3Hat := rfl

/-- Evaluation of `Matrix.so3HatLinearEquiv` agrees with `Matrix.so3Hat`. -/
@[simp, grind =]
theorem so3HatLinearEquiv_apply (w : EuclideanSpace ℝ (Fin 3)) :
    so3HatLinearEquiv w = so3Hat w := rfl

/-- The inverse of `Matrix.so3HatLinearEquiv` extracts entries `(2, 1)`, `(0, 2)`, and `(1, 0)`. -/
@[simp, grind =]
theorem so3HatLinearEquiv_symm_apply (A : skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ)) :
    so3HatLinearEquiv.symm A = toLp 2 ![A.val 2 1, A.val 0 2, A.val 1 0] := rfl

/-- `Matrix.so3Hat w` acts on `ℝ³` as the cross product with `w`. -/
theorem so3Hat_mulVec (w v : EuclideanSpace ℝ (Fin 3)) :
    (so3Hat w).val *ᵥ ofLp v = ofLp w ⨯₃ ofLp v := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Coordinate recovery identity `-(so3Hat w).1 2 1 = -w 0`. -/
theorem neg_so3Hat_two_one (w : EuclideanSpace ℝ (Fin 3)) :
    -(so3Hat w).val 2 1 = -w 0 := by simp

/-- Commutator identity `[so3Hat u, so3Hat w] = so3Hat (u ⨯₃ w)`. -/
theorem so3Hat_mul_sub_mul (u w : EuclideanSpace ℝ (Fin 3)) :
    (so3Hat u).val * (so3Hat w).val - (so3Hat w).val * (so3Hat u).val =
      (so3Hat (toLp 2 (ofLp u ⨯₃ ofLp w))).val := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cross_apply] <;> ring

end SO3Hat

end Matrix

/-! ### 2. Quaternionic Spinor Double Cover $\mathbb{S}^3 \to \mathrm{SO}(3)$ -/

namespace Quaternion

/-- Theorem recording $\dim_{\mathbb{R}} \mathbb{H} = 3 + 1$, equipping
`Metric.sphere (0 : ℍ[ℝ]) 1` with its smooth three-dimensional stereographic manifold
structure when activated locally. -/
theorem fact_finrank_real_eq_three_add_one : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

/-- The $3 \times 3$ matrix of the quaternionic conjugation action $v \mapsto q v \bar{q}$ on
$\mathbf{i}, \mathbf{j}, \mathbf{k}$. -/
@[expose]
def sphereConjMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(q * ⟨0, 1, 0, 0⟩ * star q).imI, (q * ⟨0, 0, 1, 0⟩ * star q).imI,
        (q * ⟨0, 0, 0, 1⟩ * star q).imI],
      ![(q * ⟨0, 1, 0, 0⟩ * star q).imJ, (q * ⟨0, 0, 1, 0⟩ * star q).imJ,
        (q * ⟨0, 0, 0, 1⟩ * star q).imJ],
      ![(q * ⟨0, 1, 0, 0⟩ * star q).imK, (q * ⟨0, 0, 1, 0⟩ * star q).imK,
        (q * ⟨0, 0, 0, 1⟩ * star q).imK]]

private abbrev conjImMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ := sphereConjMatrix q

private def conjPolyMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
        2 * (q.imI * q.imJ - q.re * q.imK), 2 * (q.imI * q.imK + q.re * q.imJ)],
      ![2 * (q.imI * q.imJ + q.re * q.imK),
        q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imJ * q.imK - q.re * q.imI)],
      ![2 * (q.imI * q.imK - q.re * q.imJ),
        2 * (q.imJ * q.imK + q.re * q.imI), q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]]

private lemma conjImMatrix_eq_conjPolyMatrix (q : ℍ[ℝ]) :
    conjImMatrix q = conjPolyMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjImMatrix, sphereConjMatrix, conjPolyMatrix] <;> ring

private lemma conj_pure_eq_conjImMatrix_mulVec (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    q * (⟨0, v 0, v 1, v 2⟩ : ℍ[ℝ]) * star q =
      ⟨0, (conjImMatrix q *ᵥ v) 0, (conjImMatrix q *ᵥ v) 1, (conjImMatrix q *ᵥ v) 2⟩ := by
  rw [conjImMatrix_eq_conjPolyMatrix]
  ext <;> simp [conjPolyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma conjImMatrix_one : conjImMatrix 1 = 1 := by
  rw [conjImMatrix_eq_conjPolyMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjPolyMatrix]

private lemma conjImMatrix_mul (p q : ℍ[ℝ]) :
    conjImMatrix (p * q) = conjImMatrix p * conjImMatrix q := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  let ek : Fin 3 → ℝ := Pi.single k 1
  have hLHS := conj_pure_eq_conjImMatrix_mulVec (p * q) ek
  have hq := conj_pure_eq_conjImMatrix_mulVec q ek
  have hp := conj_pure_eq_conjImMatrix_mulVec p (conjImMatrix q *ᵥ ek)
  have hmul : (p * q) * (⟨0, ek 0, ek 1, ek 2⟩ : ℍ[ℝ]) * star (p * q) =
      p * (q * ⟨0, ek 0, ek 1, ek 2⟩ * star q) * star p := by rw [star_mul]; simp only [mul_assoc]
  rw [hmul, hq, hp] at hLHS
  ext i; rw [← Matrix.mulVec_mulVec]; fin_cases i
  · exact (congrArg QuaternionAlgebra.imI hLHS).symm
  · exact (congrArg QuaternionAlgebra.imJ hLHS).symm
  · exact (congrArg QuaternionAlgebra.imK hLHS).symm

private lemma normSq_eq_one_of_mem_sphere (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    Quaternion.normSq q.val = 1 := by
  rw [normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.mp q.property, mul_one]

private lemma star_mem_sphere {q : ℍ[ℝ]} (hq : q ∈ Metric.sphere (0 : ℍ[ℝ]) 1) :
    star q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_star, mem_sphere_zero_iff_norm.mp hq]

private lemma mul_star_self_of_mem_sphere (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    q.val * star q.val = 1 := by
  have hns : q.val.re ^ 2 + q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 = 1 := by
    simpa [normSq_def'] using normSq_eq_one_of_mem_sphere q
  ext
  · simp [sq] at hns ⊢; linarith
  · simp; ring
  · simp; ring
  · simp; ring

private lemma star_mul_self_of_mem_sphere (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    star q.val * q.val = 1 := by
  simpa using congrArg star (mul_star_self_of_mem_sphere ⟨star q.val, star_mem_sphere q.property⟩)

private lemma mul_mem_sphere {p q : ℍ[ℝ]} (hp : p ∈ Metric.sphere (0 : ℍ[ℝ]) 1)
    (hq : q ∈ Metric.sphere (0 : ℍ[ℝ]) 1) : p * q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp hp,
    mem_sphere_zero_iff_norm.mp hq, mul_one]

/-- For every $q \in \mathbb{S}^3 \subset \mathbb{H}$, `sphereConjMatrix q.1` lies in
$\mathrm{SO}(3)$. -/
theorem sphereConjMatrix_mem_specialOrthogonalGroup (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    sphereConjMatrix q.val ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  have hstar : conjImMatrix (star q.val) = (conjImMatrix q.val)ᵀ := by
    rw [conjImMatrix_eq_conjPolyMatrix, conjImMatrix_eq_conjPolyMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [conjPolyMatrix] <;> ring
  have hdet : (conjImMatrix q.val).det = Quaternion.normSq q.val ^ 3 := by
    rw [conjImMatrix_eq_conjPolyMatrix, Matrix.det_fin_three, normSq_def']
    simp [conjPolyMatrix]; ring
  refine ⟨?_, ?_⟩
  · rw [← hstar, ← conjImMatrix_mul, star_mul_self_of_mem_sphere q, conjImMatrix_one]
  · rw [hdet, normSq_eq_one_of_mem_sphere q, one_pow]

/-- The quaternionic adjoint covering map $\pi_1 \colon \mathbb{S}^3 \to \mathrm{SO}(3)$ sending
$q \in \mathbb{S}^3 \subset \mathbb{H}$ to the $3 \times 3$ matrix whose columns $0, 1, 2$ are the
$(\mathbf{i}, \mathbf{j}, \mathbf{k})$-coordinates of $q\mathbf{i}\bar{q}$, $q\mathbf{j}\bar{q}$,
and $q\mathbf{k}\bar{q}$. -/
@[expose]
def sphereToSO3 (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨sphereConjMatrix q.val, sphereConjMatrix_mem_specialOrthogonalGroup q⟩

private lemma coe_sphereToSO3_eq_conjImMatrix (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    (sphereToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) = conjImMatrix q.val := rfl

/-- Definitional unfolding of `Quaternion.sphereToSO3` in terms of the adjoint action on
$\mathbf{i}, \mathbf{j}, \mathbf{k}$. -/
theorem sphereToSO3_def (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    (sphereToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of
        ![![(q.val * ⟨0, 1, 0, 0⟩ * star q.val).imI, (q.val * ⟨0, 0, 1, 0⟩ * star q.val).imI,
            (q.val * ⟨0, 0, 0, 1⟩ * star q.val).imI],
          ![(q.val * ⟨0, 1, 0, 0⟩ * star q.val).imJ, (q.val * ⟨0, 0, 1, 0⟩ * star q.val).imJ,
            (q.val * ⟨0, 0, 0, 1⟩ * star q.val).imJ],
          ![(q.val * ⟨0, 1, 0, 0⟩ * star q.val).imK, (q.val * ⟨0, 0, 1, 0⟩ * star q.val).imK,
            (q.val * ⟨0, 0, 0, 1⟩ * star q.val).imK]] :=
  rfl

/-- `Quaternion.sphereToSO3` sends $1 \in \mathbb{S}^3$ to the identity in $\mathrm{SO}(3)$. -/
@[simp, grind =]
theorem sphereToSO3_one : sphereToSO3 ⟨1, by simp⟩ = 1 := Subtype.ext conjImMatrix_one

/-- `Quaternion.sphereToSO3` is invariant under the antipodal involution $q \mapsto -q$. -/
@[simp, grind =]
theorem sphereToSO3_neg (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    sphereToSO3 (-q) = sphereToSO3 q := by
  apply Subtype.ext
  change conjImMatrix (-q.val) = conjImMatrix q.val
  rw [conjImMatrix_eq_conjPolyMatrix, conjImMatrix_eq_conjPolyMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjPolyMatrix]

/-- `Quaternion.sphereToSO3` sends the antipodal quaternion $-1 \in \mathbb{S}^3$ to the identity
in $\mathrm{SO}(3)$. -/
theorem sphereToSO3_neg_one : sphereToSO3 (-⟨1, by simp⟩) = 1 := by
  rw [sphereToSO3_neg, sphereToSO3_one]

/-- Every unit quaternion $q \in \mathbb{S}^3$ is distinct from its antipode $-q$, witnessing that
every fiber $\{q, -q\}$ of `Quaternion.sphereToSO3` has two distinct points. -/
theorem neg_ne_self_sphere (q : Metric.sphere (0 : ℍ[ℝ]) 1) : -q ≠ q := by
  intro h
  have hval : -q.val = q.val := congrArg Subtype.val h
  have h2 : (2 : ℝ) • q.val = 0 :=
    (two_smul ℝ q.val).trans ((congrArg (· + q.val) hval).symm.trans (neg_add_cancel q.val))
  have h0 : q.val = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hn : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
  simp [h0] at hn

/-- The two kernel elements $-1$ and $1$ in $\mathbb{S}^3$ are distinct. -/
theorem neg_one_ne_one_sphere :
    (-⟨1, by simp⟩ : Metric.sphere (0 : ℍ[ℝ]) 1) ≠ ⟨1, by simp⟩ :=
  neg_ne_self_sphere ⟨1, by simp⟩

/-- Multiplicativity of `Quaternion.sphereToSO3` under quaternion multiplication on
$\mathbb{S}^3$. -/
@[simp, grind =]
theorem sphereToSO3_mul (q q' : Metric.sphere (0 : ℍ[ℝ]) 1)
    (hqq' : q.val * q'.val ∈ Metric.sphere (0 : ℍ[ℝ]) 1) :
    sphereToSO3 ⟨q.val * q'.val, hqq'⟩ = sphereToSO3 q * sphereToSO3 q' :=
  Subtype.ext (conjImMatrix_mul q.val q'.val)

/-- Action of `Quaternion.sphereToSO3 q` on `![v 0, v 1, v 2]` as conjugation on pure imaginary
quaternions. -/
theorem sphereToSO3_mulVec (q : Metric.sphere (0 : ℍ[ℝ]) 1) (v : Fin 3 → ℝ) :
    (sphereToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![v 0, v 1, v 2] =
      ![(q.val * ⟨0, v 0, v 1, v 2⟩ * star q.val).imI,
        (q.val * ⟨0, v 0, v 1, v 2⟩ * star q.val).imJ,
        (q.val * ⟨0, v 0, v 1, v 2⟩ * star q.val).imK] := by
  have h := conj_pure_eq_conjImMatrix_mulVec q.val ![v 0, v 1, v 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
  rw [coe_sphereToSO3_eq_conjImMatrix]
  ext i; fin_cases i
  · exact (congrArg QuaternionAlgebra.imI h).symm
  · exact (congrArg QuaternionAlgebra.imJ h).symm
  · exact (congrArg QuaternionAlgebra.imK h).symm

section SpinorManifold

attribute [local instance] fact_finrank_real_eq_three_add_one
open scoped Matrix.SpecialOrthogonalGroup.SO3Manifold

private noncomputable def quatCoordCLM (i : Fin 4) : ℍ[ℝ] →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap

open scoped Matrix.Norms.Elementwise in
private lemma contDiff_conjImMatrix {r : ℕ∞ω} : ContDiff ℝ r conjImMatrix := by
  have h0 : ContDiff ℝ r (fun q : ℍ[ℝ] ↦ q.re) := (quatCoordCLM 0).contDiff
  have h1 : ContDiff ℝ r (fun q : ℍ[ℝ] ↦ q.imI) := (quatCoordCLM 1).contDiff
  have h2 : ContDiff ℝ r (fun q : ℍ[ℝ] ↦ q.imJ) := (quatCoordCLM 2).contDiff
  have h3 : ContDiff ℝ r (fun q : ℍ[ℝ] ↦ q.imK) := (quatCoordCLM 3).contDiff
  rw [funext conjImMatrix_eq_conjPolyMatrix]
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [conjPolyMatrix, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> fun_prop

/-- The quaternionic adjoint covering map `Quaternion.sphereToSO3` is smooth ($C^\infty$). -/
theorem contMDiff_sphereToSO3 : ContMDiff (𝓡 3) (𝓡 3) ∞ sphereToSO3 := by
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  exact (Matrix.contMDiff_specialOrthogonalGroup_iff (n := Fin 3) le_rfl).mpr
    (contDiff_conjImMatrix.contMDiff.comp contMDiff_coe_sphere)

private lemma det_one_add_of_mem_specialOrthogonalGroup_three
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (1 + Q).det = 2 * (1 + Q.trace) := by
  have hadj : Q.adjugate = Qᵀ :=
    (Matrix.specialUnitaryGroup.star_eq_adjugate ⟨Q, hQ⟩).symm.trans <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdet : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
  have hchar : (1 + Q).det = 1 + Q.trace + Q.adjugate.trace + Q.det := by
    simp [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.adjugate_fin_three]; ring
  rw [hchar, hadj, Matrix.trace_transpose, hdet]; ring

private lemma norm_pure_unit {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(⟨0, a, b, c⟩ : ℍ[ℝ])‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_self, normSq_def']
  have h0 : (0 : ℝ) ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1 := by linarith
  rw [h0, Real.sqrt_one]

private lemma sphereToSO3_cayley (u : EuclideanSpace ℝ (Fin 3)) :
    ∃ q : Metric.sphere (0 : ℍ[ℝ]) 1,
      (sphereToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.orthCayley (Matrix.so3Hat u).val := by
  let p : ℍ[ℝ] := ⟨1, -u 0, -u 1, -u 2⟩
  have hnormSq : Quaternion.normSq p = 1 + u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [normSq_def']; simp [p, sq]
  have hpos : 0 < Quaternion.normSq p := by rw [hnormSq]; positivity
  have hp_ne : ‖p‖ ≠ 0 := fun h0 ↦ hpos.ne' (by rw [normSq_eq_norm_mul_self, h0, mul_zero])
  refine ⟨⟨‖p‖⁻¹ • p, by simp [norm_smul, inv_mul_cancel₀ hp_ne]⟩, ?_⟩
  have hsmul : conjImMatrix (‖p‖⁻¹ • p) = ‖p‖⁻¹ ^ 2 • conjImMatrix p := by
    rw [conjImMatrix_eq_conjPolyMatrix, conjImMatrix_eq_conjPolyMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [conjPolyMatrix] <;> ring
  have hpoly : conjImMatrix p * (1 + (Matrix.so3Hat u).val) =
      Quaternion.normSq p • (1 - (Matrix.so3Hat u).val) := by
    rw [conjImMatrix_eq_conjPolyMatrix, hnormSq]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [conjPolyMatrix, p] <;> ring
  have hu : IsUnit (1 + (Matrix.so3Hat u).val).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_one_add_of_mem_skewAdjoint (Matrix.so3Hat u).property)
  have hinv_sq : ‖p‖⁻¹ ^ 2 = (Quaternion.normSq p)⁻¹ := by
    rw [normSq_eq_norm_mul_self, ← sq, inv_pow]
  rw [coe_sphereToSO3_eq_conjImMatrix, hsmul, hinv_sq, Matrix.orthCayley_def]
  calc (Quaternion.normSq p)⁻¹ • conjImMatrix p
      = (Quaternion.normSq p)⁻¹ •
          ((conjImMatrix p * (1 + (Matrix.so3Hat u).val)) * (1 + (Matrix.so3Hat u).val)⁻¹) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (1 - (Matrix.so3Hat u).val) * (1 + (Matrix.so3Hat u).val)⁻¹ := by
          rw [hpoly, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- The quaternionic adjoint covering map `Quaternion.sphereToSO3` is surjective onto
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem surjective_sphereToSO3 : Surjective sphereToSO3 := by
  intro R
  -- Step 1: Four-chart Cayley covering of `SO(3)` via `{1, i, j, k}`.
  let e : Fin 4 → Metric.sphere (0 : ℍ[ℝ]) 1 :=
    ![⟨1, by simp⟩,
      ⟨⟨0, 1, 0, 0⟩, mem_sphere_zero_iff_norm.mpr (norm_pure_unit (by norm_num))⟩,
      ⟨⟨0, 0, 1, 0⟩, mem_sphere_zero_iff_norm.mpr (norm_pure_unit (by norm_num))⟩,
      ⟨⟨0, 0, 0, 1⟩, mem_sphere_zero_iff_norm.mpr (norm_pure_unit (by norm_num))⟩]
  have hdet (m : Fin 4) :
      (1 + ((sphereToSO3 (e m) * R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)).det =
        2 * (1 + ((conjPolyMatrix (e m).val * R.val) 0 0 + (conjPolyMatrix (e m).val * R.val) 1 1 +
          (conjPolyMatrix (e m).val * R.val) 2 2)) := by
    rw [det_one_add_of_mem_specialOrthogonalGroup_three (sphereToSO3 (e m) * R).property]
    simp only [Submonoid.coe_mul, coe_sphereToSO3_eq_conjImMatrix, conjImMatrix_eq_conjPolyMatrix,
      Matrix.trace_fin_three]
  have hsum : ∑ m : Fin 4, (1 + ((sphereToSO3 (e m) * R :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)).det = 8 := by
    simp_rw [hdet, Matrix.mul_apply, Fin.sum_univ_three]
    rw [Fin.sum_univ_four]; simp [e, conjPolyMatrix]; ring
  obtain ⟨m, -, hm⟩ : ∃ m ∈ Finset.univ,
      (1 + ((sphereToSO3 (e m) * R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)).det ≠ 0 := by
    by_contra! hall; rw [Finset.sum_eq_zero hall] at hsum; norm_num at hsum
  -- Step 2: Lift `sphereToSO3 (e m) * R` through the Cayley chart.
  have hunit : IsUnit (1 + ((sphereToSO3 (e m) * R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm)
  let A := (Matrix.orthCayleyEquiv (Fin 3)).symm ⟨sphereToSO3 (e m) * R, hunit⟩
  obtain ⟨q₀, hq₀⟩ := sphereToSO3_cayley (Matrix.so3HatLinearEquiv.symm A)
  have hq₀_eq : sphereToSO3 q₀ = sphereToSO3 (e m) * R := by
    apply Subtype.ext
    rw [hq₀, ← Matrix.so3HatLinearEquiv_apply, Matrix.so3HatLinearEquiv.apply_symm_apply,
      ← Matrix.orthCayleyEquiv_apply, Equiv.apply_symm_apply]
  -- Step 3: Left-translate the lift back by `star (e m)`.
  let em_inv : Metric.sphere (0 : ℍ[ℝ]) 1 := ⟨star (e m).val, star_mem_sphere (e m).property⟩
  have hmul_sphere : em_inv.val * q₀.val ∈ Metric.sphere (0 : ℍ[ℝ]) 1 :=
    mul_mem_sphere em_inv.property q₀.property
  refine ⟨⟨em_inv.val * q₀.val, hmul_sphere⟩, ?_⟩
  have hem_cancel : sphereToSO3 em_inv * sphereToSO3 (e m) = 1 := by
    rw [← sphereToSO3_mul em_inv (e m) (mul_mem_sphere em_inv.property (e m).property)]
    have h1 : (⟨em_inv.val * (e m).val, mul_mem_sphere em_inv.property (e m).property⟩ :
        Metric.sphere (0 : ℍ[ℝ]) 1) = ⟨1, by simp⟩ :=
      Subtype.ext (star_mul_self_of_mem_sphere (e m))
    rw [h1, sphereToSO3_one]
  rw [sphereToSO3_mul em_inv q₀ hmul_sphere, hq₀_eq, ← mul_assoc, hem_cancel, one_mul]

/-- Kernel characterization of `Quaternion.sphereToSO3`: $\pi_1(q) = I \iff q = 1 \text{ or }
q = -1$. -/
theorem sphereToSO3_eq_one_iff (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    sphereToSO3 q = 1 ↔ q = ⟨1, by simp⟩ ∨ q = -⟨1, by simp⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htr := congrArg Matrix.trace (congrArg Subtype.val h)
    have htrace : Matrix.trace (conjImMatrix q.val) =
        4 * q.val.re ^ 2 - Quaternion.normSq q.val := by
      rw [conjImMatrix_eq_conjPolyMatrix, Matrix.trace_fin_three, normSq_def']
      simp [conjPolyMatrix]; ring
    rw [coe_sphereToSO3_eq_conjImMatrix, OneMemClass.coe_one, htrace,
      normSq_eq_one_of_mem_sphere q, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat] at htr
    have hre : q.val.re ^ 2 = 1 := by linarith
    have hns : q.val.re ^ 2 + q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 = 1 := by
      simpa [normSq_def'] using normSq_eq_one_of_mem_sphere q
    have himI : q.val.imI = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg q.val.imJ, sq_nonneg q.val.imK]) (sq_nonneg _))
    have himJ : q.val.imJ = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg q.val.imI, sq_nonneg q.val.imK]) (sq_nonneg _))
    have himK : q.val.imK = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg q.val.imI, sq_nonneg q.val.imJ]) (sq_nonneg _))
    rcases sq_eq_one_iff.mp hre with h1 | hm1
    · left; exact Subtype.ext <| by ext <;> simp [h1, himI, himJ, himK]
    · right; exact Subtype.ext <| by ext <;> simp [hm1, himI, himJ, himK]
  · rcases h with rfl | rfl
    · exact sphereToSO3_one
    · rw [sphereToSO3_neg, sphereToSO3_one]

/-- Exact two-sheeted fiber characterization of `Quaternion.sphereToSO3`:
$\pi_1(q) = \pi_1(q') \iff q' = q \text{ or } q' = -q$. -/
theorem sphereToSO3_eq_iff (q q' : Metric.sphere (0 : ℍ[ℝ]) 1) :
    sphereToSO3 q = sphereToSO3 q' ↔ q' = q ∨ q' = -q := by
  let q_inv : Metric.sphere (0 : ℍ[ℝ]) 1 := ⟨star q.val, star_mem_sphere q.property⟩
  have hmem : q'.val * q_inv.val ∈ Metric.sphere (0 : ℍ[ℝ]) 1 :=
      mul_mem_sphere q'.property q_inv.property
  have hcancel : sphereToSO3 q * sphereToSO3 q_inv = 1 := by
    rw [← sphereToSO3_mul q q_inv (mul_mem_sphere q.property q_inv.property)]
    have h1 : (⟨q.val * q_inv.val, mul_mem_sphere q.property q_inv.property⟩ :
        Metric.sphere (0 : ℍ[ℝ]) 1) = ⟨1, by simp⟩ :=
      Subtype.ext (mul_star_self_of_mem_sphere q)
    rw [h1, sphereToSO3_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp1 : sphereToSO3 ⟨q'.val * q_inv.val, hmem⟩ = 1 := by
      rw [sphereToSO3_mul q' q_inv hmem, ← h, hcancel]
    rcases (sphereToSO3_eq_one_iff _).mp hp1 with hp | hp
    · left; apply Subtype.ext
      simpa [mul_assoc, q_inv, star_mul_self_of_mem_sphere q] using
        congrArg (· * q.val) (congrArg Subtype.val hp)
    · right; apply Subtype.ext
      simpa [mul_assoc, q_inv, star_mul_self_of_mem_sphere q] using
        congrArg (· * q.val) (congrArg Subtype.val hp)
  · rcases h with rfl | rfl
    · rfl
    · exact (sphereToSO3_neg q).symm

/-- Left-translating $d\iota_q(v)$ of $\mathbb{S}^3 \subset \mathbb{H}$ via $\bar{q}$ gives a
purely imaginary quaternion. -/
theorem re_star_mul_mvfderiv_subtypeVal_sphere (q : Metric.sphere (0 : ℍ[ℝ]) 1)
    (v : TangentSpace (𝓡 3) q) :
    (star q.val * mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v).re = 0 := by
  set h := mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v
  have horth : h ∈ (ℝ ∙ (q : ℍ[ℝ]))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 3) q]; exact LinearMap.mem_range_self _ v
  have hinner : ⟪(q : ℍ[ℝ]), h⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp horth
  rw [real_inner_comm, inner_def] at hinner
  have hcomm : (star q.val * h).re = (h * star q.val).re := by
    simp only [QuaternionAlgebra.re_mul]; ring
  exact hcomm.trans hinner

/-- Reconstruction $d\iota_q(v) = q\xi$ from $\xi = \bar{q}\,d\iota_q(v)$ for
$q \in \mathbb{S}^3$. -/
theorem mul_star_mul_mvfderiv_subtypeVal_sphere (q : Metric.sphere (0 : ℍ[ℝ]) 1)
    (v : TangentSpace (𝓡 3) q) :
    q.val * (star q.val * mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v) =
      mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v := by
  rw [← mul_assoc, mul_star_self_of_mem_sphere q, one_mul]

section SpinorNormDiff

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold

private noncomputable def conjImMatrixDeriv (p : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ Matrix.of
        ![![(h * ⟨0, 1, 0, 0⟩ * star p + p * ⟨0, 1, 0, 0⟩ * star h).imI,
            (h * ⟨0, 0, 1, 0⟩ * star p + p * ⟨0, 0, 1, 0⟩ * star h).imI,
            (h * ⟨0, 0, 0, 1⟩ * star p + p * ⟨0, 0, 0, 1⟩ * star h).imI],
          ![(h * ⟨0, 1, 0, 0⟩ * star p + p * ⟨0, 1, 0, 0⟩ * star h).imJ,
            (h * ⟨0, 0, 1, 0⟩ * star p + p * ⟨0, 0, 1, 0⟩ * star h).imJ,
            (h * ⟨0, 0, 0, 1⟩ * star p + p * ⟨0, 0, 0, 1⟩ * star h).imJ],
          ![(h * ⟨0, 1, 0, 0⟩ * star p + p * ⟨0, 1, 0, 0⟩ * star h).imK,
            (h * ⟨0, 0, 1, 0⟩ * star p + p * ⟨0, 0, 1, 0⟩ * star h).imK,
            (h * ⟨0, 0, 0, 1⟩ * star p + p * ⟨0, 0, 0, 1⟩ * star h).imK]]
      map_add' := fun h₁ h₂ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun c h ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }

private lemma norm_im_le_norm (x : ℍ[ℝ]) :
    ‖x.imI‖ ≤ ‖x‖ ∧ ‖x.imJ‖ ≤ ‖x‖ ∧ ‖x.imK‖ ≤ ‖x‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← linearIsometryEquivTuple.norm_map x]
    exact PiLp.norm_apply_le (linearIsometryEquivTuple x) 1
  · rw [← linearIsometryEquivTuple.norm_map x]
    exact PiLp.norm_apply_le (linearIsometryEquivTuple x) 2
  · rw [← linearIsometryEquivTuple.norm_map x]
    exact PiLp.norm_apply_le (linearIsometryEquivTuple x) 3

private lemma norm_conjImMatrix_le (h : ℍ[ℝ]) : ‖conjImMatrix h‖ ≤ ‖h‖ * ‖h‖ := by
  have hcol (e : ℍ[ℝ]) (he : ‖e‖ = 1) :
      ‖(h * e * star h).imI‖ ≤ ‖h‖ * ‖h‖ ∧
        ‖(h * e * star h).imJ‖ ≤ ‖h‖ * ‖h‖ ∧
        ‖(h * e * star h).imK‖ ≤ ‖h‖ * ‖h‖ := by
    have hnorm : ‖h * e * star h‖ = ‖h‖ * ‖h‖ := by
      rw [norm_mul, norm_mul, he, norm_star, mul_one]
    simpa only [hnorm] using norm_im_le_norm (h * e * star h)
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
  fin_cases j
  · have hb := hcol ⟨0, 1, 0, 0⟩ (norm_pure_unit (by norm_num))
    fin_cases i <;> dsimp [conjImMatrix, sphereConjMatrix]; exacts [hb.1, hb.2.1, hb.2.2]
  · have hb := hcol ⟨0, 0, 1, 0⟩ (norm_pure_unit (by norm_num))
    fin_cases i <;> dsimp [conjImMatrix, sphereConjMatrix]; exacts [hb.1, hb.2.1, hb.2.2]
  · have hb := hcol ⟨0, 0, 0, 1⟩ (norm_pure_unit (by norm_num))
    fin_cases i <;> dsimp [conjImMatrix, sphereConjMatrix]; exacts [hb.1, hb.2.1, hb.2.2]

private lemma hasFDerivAt_conjImMatrix (p : ℍ[ℝ]) :
    HasFDerivAt conjImMatrix (conjImMatrixDeriv p) p := by
  have h :
      let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
        Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
      HasFDerivAt conjImMatrix
        (⟨(conjImMatrixDeriv p).toLinearMap, (conjImMatrixDeriv p).continuous⟩ :
          ℍ[ℝ] →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) p := by
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
    dsimp only
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [continuous_norm.continuousAt.tendsto (x := (0 : ℍ[ℝ])) |>.eventually
        (by simpa using ge_mem_nhds hc)] with h hh
    have hrem : conjImMatrix (p + h) - conjImMatrix p -
        (⟨(conjImMatrixDeriv p).toLinearMap, (conjImMatrixDeriv p).continuous⟩ :
          ℍ[ℝ] →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) h = conjImMatrix h := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [conjImMatrix, sphereConjMatrix, conjImMatrixDeriv] <;> ring
    rw [hrem]
    exact (norm_conjImMatrix_le h).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg h))
  exact h

private lemma conjImMatrixDeriv_mul_pure (q : ℍ[ℝ]) {ξ : ℍ[ℝ]} (hre : ξ.re = 0) :
    conjImMatrixDeriv q (q * ξ) =
      conjImMatrix q * (Matrix.so3Hat (toLp 2 ![2 * ξ.imI, 2 * ξ.imJ, 2 * ξ.imK])).val := by
  rw [conjImMatrix_eq_conjPolyMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjImMatrixDeriv, conjPolyMatrix, hre] <;> ring

/-- Explicit infinitesimal formula for the quaternionic spinor cover: for any $q \in \mathbb{S}^3$
and $v \in T_q \mathbb{S}^3$, setting $\xi \coloneqq \bar{q}\,d\iota^{\mathbb{S}^3}_q(v)$ gives
$d\iota^{\mathrm{SO}(3)}_{\pi_1(q)}(d(\pi_1)_q(v)) = \pi_1(q)\,\widehat{2\xi_{\mathrm{im}}}$. -/
theorem mvfderiv_subtypeVal_mfderiv_sphereToSO3 (q : Metric.sphere (0 : ℍ[ℝ]) 1)
    (v : TangentSpace (𝓡 3) q) :
    let ξ : ℍ[ℝ] :=
      star q.val * mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v
    mvfderiv (𝓡 3)
      (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (sphereToSO3 q) (mfderiv (𝓡 3) (𝓡 3) sphereToSO3 q v) =
      (sphereToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) *
        (Matrix.so3Hat (toLp 2 ![2 * ξ.imI, 2 * ξ.imJ, 2 * ξ.imK])).val := by
  intro ξ
  have hmd_so : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (sphereToSO3 q) :=
    (Matrix.contMDiff_subtypeVal (n := Fin 3) (by simp : (1 : ℕ∞ω) ≤ ∞)
      (sphereToSO3 q)).mdifferentiableAt one_ne_zero
  have hmd_pi : MDifferentiableAt (𝓡 3) (𝓡 3) sphereToSO3 q :=
    ((ContMDiff.of_le contMDiff_sphereToSO3 (by simp : (1 : ℕ∞ω) ≤ ∞)) q).mdifferentiableAt
      one_ne_zero
  have hmd_sph : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
      (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q :=
    (contMDiff_coe_sphere (m := 1) q).mdifferentiableAt one_ne_zero
  have hfn : (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) ∘
      sphereToSO3 = conjImMatrix ∘ Subtype.val := funext coe_sphereToSO3_eq_conjImMatrix
  have hcomp :
      mvfderiv (𝓡 3)
          (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
          (sphereToSO3 q) (mfderiv (𝓡 3) (𝓡 3) sphereToSO3 q v) =
        (fderiv ℝ conjImMatrix q.val)
          (mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v) := by
    rw [← mvfderiv_comp_apply q hmd_so hmd_pi v, hfn]
    exact TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (hasFDerivAt_conjImMatrix q.val).differentiableAt hmd_sph v
  have hfd :
      (fderiv ℝ conjImMatrix q.val)
        (mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v) =
      conjImMatrixDeriv q.val
        (mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v) :=
    DFunLike.congr_fun (hasFDerivAt_conjImMatrix q.val).fderiv _
  rw [hcomp, hfd, ← mul_star_mul_mvfderiv_subtypeVal_sphere q v, coe_sphereToSO3_eq_conjImMatrix]
  exact conjImMatrixDeriv_mul_pure q.val (re_star_mul_mvfderiv_subtypeVal_sphere q v)

end SpinorNormDiff

/-- The manifold differential `mfderiv (𝓡 3) (𝓡 3) Quaternion.sphereToSO3 q` is injective at
every point $q \in \mathbb{S}^3$. -/
theorem injective_mfderiv_sphereToSO3 (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    Injective (mfderiv (𝓡 3) (𝓡 3) sphereToSO3 q) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  set ξ : ℍ[ℝ] :=
    star q.val * mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  have hderiv : mvfderiv (𝓡 3)
      (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (sphereToSO3 q) (mfderiv (𝓡 3) (𝓡 3) sphereToSO3 q v) =
      (sphereToSO3 q : Matrix (Fin 3) (Fin 3) ℝ) *
        (Matrix.so3Hat (toLp 2 ![2 * ξ.imI, 2 * ξ.imJ, 2 * ξ.imK])).val :=
    mvfderiv_subtypeVal_mfderiv_sphereToSO3 q v
  rw [hv, map_zero] at hderiv
  have hhat0 : (Matrix.so3Hat (toLp 2 ![2 * ξ.imI, 2 * ξ.imJ, 2 * ξ.imK])).val = 0 := by
    have h1 := congrArg (((sphereToSO3 q)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).val * ·)
      hderiv.symm
    have hcancel : ((sphereToSO3 q)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).val *
        (sphereToSO3 q).val = 1 :=
      congrArg Subtype.val (inv_mul_cancel (sphereToSO3 q))
    simpa [← Matrix.mul_assoc, hcancel] using h1
  have hI : ξ.imI = 0 := by simpa using congrFun₂ hhat0 2 1
  have hJ : ξ.imJ = 0 := by simpa using congrFun₂ hhat0 0 2
  have hK : ξ.imK = 0 := by simpa using congrFun₂ hhat0 1 0
  have hξ0 : ξ = 0 := by
    ext
    · exact re_star_mul_mvfderiv_subtypeVal_sphere q v
    · exact hI
    · exact hJ
    · exact hK
  have hmv0 : mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) q v = 0 := by
    rw [← mul_star_mul_mvfderiv_subtypeVal_sphere q v]
    change q.val * ξ = 0; rw [hξ0, mul_zero]
  exact injective_mvfderiv_subtypeVal_sphere q (hmv0.trans (map_zero _).symm)

/-- The quaternionic adjoint covering map `Quaternion.sphereToSO3` is a smooth ($C^\infty$)
immersion from $\mathbb{S}^3$ into $\mathrm{SO}(3)$. -/
theorem isImmersion_sphereToSO3 : Manifold.IsImmersion (𝓡 3) (𝓡 3) ∞ sphereToSO3 :=
  contMDiff_sphereToSO3.isImmersion_of_injective_mfderiv (by simp) injective_mfderiv_sphereToSO3

end SpinorManifold

end Quaternion

/-! ### 3. Smooth Diffeomorphism $\mathrm{UT}(\mathbb{S}^2) \simeq \mathrm{SO}(3)$ -/

namespace Matrix

noncomputable section StiefelDiffeomorph

open TauCeti TauCeti.Matrix.SpecialOrthogonalGroup
open scoped SpecialOrthogonalGroup.SO3Manifold

private lemma contMDiff_stiefelTwoHomeomorph :
    ContMDiff
      𝓘(ℝ, Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ)
      (𝓡 3) ∞ stiefelTwoHomeomorphSpecialOrthogonalGroup := by
  open scoped Matrix.Norms.Elementwise SpecialOrthogonalGroup.CayleyManifold in
  refine (_root_.Matrix.contMDiff_specialOrthogonalGroup_iff (n := Fin 3) le_rfl).mpr ?_
  have hcoe := contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin 3)) 2 (r := ∞)
  have hcoord (m : Fin 2) (k : Fin 3) :
      ContMDiff
        𝓘(ℝ, Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ)
        𝓘(ℝ) ∞
        (fun v : stiefel (EuclideanSpace ℝ (Fin 3)) 2 ↦ ofLp (v.val m) k) := by
    let projCLM : (Fin 2 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun f ↦ ofLp (f m) k
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact projCLM.contMDiff.comp hcoe
  have hcross (a b c d : Fin 3) :
      ContMDiff
        𝓘(ℝ, Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ)
        𝓘(ℝ) ∞
        (fun v : stiefel (EuclideanSpace ℝ (Fin 3)) 2 ↦
          ofLp (v.val 0) a * ofLp (v.val 1) b - ofLp (v.val 0) c * ofLp (v.val 1) d) :=
    ((hcoord 0 a).mul (hcoord 1 b)).sub ((hcoord 0 c).mul (hcoord 1 d))
  refine contMDiff_pi_module_iff.mpr fun i ↦ contMDiff_pi_module_iff.mpr fun j ↦ ?_
  change ContMDiff _ 𝓘(ℝ) ∞ (fun v : stiefel (EuclideanSpace ℝ (Fin 3)) 2 ↦
    (stiefelTwoHomeomorphSpecialOrthogonalGroup v : _root_.Matrix (Fin 3) (Fin 3) ℝ) i j)
  simp_rw [coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_apply, ofFrame_apply]
  fin_cases j
  · exact hcoord 0 i
  · exact hcoord 1 i
  · fin_cases i
    · exact hcross 1 2 2 1
    · exact hcross 2 0 0 2
    · exact hcross 0 1 1 0

private lemma contMDiff_stiefelTwoHomeomorph_symm :
    ContMDiff (𝓡 3)
      𝓘(ℝ, Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ)
      ∞ stiefelTwoHomeomorphSpecialOrthogonalGroup.symm := by
  have hcol (j : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun A : specialOrthogonalGroup (Fin 3) ℝ ↦
          toLp 2 ((A : _root_.Matrix (Fin 3) (Fin 3) ℝ).col j)) := by
    open scoped Matrix.Norms.Elementwise SpecialOrthogonalGroup.CayleyManifold in
    let colCLM : _root_.Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ toLp 2 (M.col j)
          map_add' := fun M N ↦ by ext i; simp
          map_smul' := fun c M ↦ by ext i; simp }
    open scoped Matrix.Norms.Elementwise SpecialOrthogonalGroup.CayleyManifold in
    exact colCLM.contMDiff.comp (_root_.Matrix.contMDiff_subtypeVal (n := Fin 3) le_rfl)
  have hcod : ContMDiff (𝓡 3)
      𝓘(ℝ, Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ) ∞
      (fun A : specialOrthogonalGroup (Fin 3) ℝ ↦
        (⟨![toLp 2 ((A : _root_.Matrix (Fin 3) (Fin 3) ℝ).col 0),
            toLp 2 ((A : _root_.Matrix (Fin 3) (Fin 3) ℝ).col 1)],
          coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_apply A ▸
            (stiefelTwoHomeomorphSpecialOrthogonalGroup.symm A).property⟩ :
          stiefel (EuclideanSpace ℝ (Fin 3)) 2)) := by
    refine ContMDiff.codRestrict_stiefel (E := EuclideanSpace ℝ (Fin 3)) (k := 2)
      (g := fun A : specialOrthogonalGroup (Fin 3) ℝ ↦
        (![toLp 2 ((A : _root_.Matrix (Fin 3) (Fin 3) ℝ).col 0),
          toLp 2 ((A : _root_.Matrix (Fin 3) (Fin 3) ℝ).col 1)] :
            Fin 2 → EuclideanSpace ℝ (Fin 3)))
      (contMDiff_pi_module_iff.mpr fun m ↦ ?_) _
    fin_cases m
    · exact hcol 0
    · exact hcol 1
  exact hcod.congr fun A ↦
    Subtype.ext (coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_apply A)

/-- **The unit tangent bundle of the round two-sphere is smoothly diffeomorphic to `SO(3)`.**
Upgrades `TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup` to a $C^\infty$ diffeomorphism
between `TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2` and
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
@[expose]
def stiefelTwoDiffeomorphSpecialOrthogonalGroup :
    stiefel (EuclideanSpace ℝ (Fin 3)) 2
      ≃ₘ⟮𝓘(ℝ, Fin (2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - (2 + 1).choose 2) → ℝ),
        𝓡 3⟯
      specialOrthogonalGroup (Fin 3) ℝ where
  toEquiv := stiefelTwoHomeomorphSpecialOrthogonalGroup.toEquiv
  contMDiff_toFun := by exact contMDiff_stiefelTwoHomeomorph
  contMDiff_invFun := by exact contMDiff_stiefelTwoHomeomorph_symm

/-- The underlying homeomorphism of `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup` is
`TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup`. -/
@[simp, grind =]
theorem stiefelTwoDiffeomorphSpecialOrthogonalGroup_toHomeomorph :
    stiefelTwoDiffeomorphSpecialOrthogonalGroup.toHomeomorph =
      stiefelTwoHomeomorphSpecialOrthogonalGroup :=
  Homeomorph.ext fun _ ↦ rfl

/-- `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup` sends `(x, v)` to `ofFrame x v`. -/
@[simp, grind =]
theorem coe_stiefelTwoDiffeomorphSpecialOrthogonalGroup_apply
    (v : stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    (stiefelTwoDiffeomorphSpecialOrthogonalGroup v : _root_.Matrix (Fin 3) (Fin 3) ℝ) =
      ofFrame (ofLp (v.val 0)) (ofLp (v.val 1)) :=
  coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_apply v

/-- The inverse of `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup` extracts the first two
columns of a rotation in `SO(3)`. -/
@[simp, grind =]
theorem coe_stiefelTwoDiffeomorphSpecialOrthogonalGroup_symm_apply
    (A : specialOrthogonalGroup (Fin 3) ℝ) :
    (stiefelTwoDiffeomorphSpecialOrthogonalGroup.symm A : Fin 2 → EuclideanSpace ℝ (Fin 3)) =
      ![toLp 2 ((A : _root_.Matrix (Fin 3) (Fin 3) ℝ).col 0),
        toLp 2 ((A : _root_.Matrix (Fin 3) (Fin 3) ℝ).col 1)] :=
  coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_apply A

/-- The identity rotation corresponds to the standard orthonormal 2-frame `(e₀, e₁)`. -/
theorem stiefelTwoDiffeomorphSpecialOrthogonalGroup_symm_one :
    (stiefelTwoDiffeomorphSpecialOrthogonalGroup.symm 1 : Fin 2 → EuclideanSpace ℝ (Fin 3)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] :=
  stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_one

/-- Left `SO(3)`-equivariance of `Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup.symm`. -/
theorem stiefelTwoDiffeomorphSpecialOrthogonalGroup_symm_mul_apply
    (g A : specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 2) :
    (stiefelTwoDiffeomorphSpecialOrthogonalGroup.symm (g * A) :
        Fin 2 → EuclideanSpace ℝ (Fin 3)) i =
      toLp 2 ((g : _root_.Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ofLp ((stiefelTwoDiffeomorphSpecialOrthogonalGroup.symm A :
          Fin 2 → EuclideanSpace ℝ (Fin 3)) i)) :=
  stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_mul_apply g A i

end StiefelDiffeomorph

end Matrix
