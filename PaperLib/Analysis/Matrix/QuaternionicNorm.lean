module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Quaternion.Basic
public import TauCeti.Algebra.Quaternion.ComplexMatrix

import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Quaternionic Matrix `ℓ²` Operator Norm and Singular Value Decomposition

This module equips matrices over Hamilton's quaternions `ℍ := ℍ[ℝ]` with the scoped `ℓ²`
operator norm (`Matrix.Norms.QuatL2Operator`) via complexification to `2 × 2` block complex
matrices, establishes `C*`-algebraic and operator-norm inequalities including Palmer's
inequality and unitary invariance, and proves the quaternionic singular value decomposition.

## Main declarations

- `Matrix.quatToComplexEquiv`, `Matrix.quatPiLpToComplexEquiv`: real-linear isometries
  identifying `ℍ` and `PiLp 2 (fun _ : n ↦ ℍ)` with `EuclideanSpace ℂ (Fin 2)` and
  `EuclideanSpace ℂ (n × Fin 2)`.
- `Matrix.inner_quatPiLpToComplexEquiv_re`, `Matrix.re_star_dotProduct_eq_inner`,
  `Matrix.inner_quatPiLpToComplexEquiv_re_eq_inner`: inner product correspondences.
- `Matrix.toComplexBlockMatrix`, `Matrix.toComplexBlockLinearMap`,
  `Matrix.toComplexBlockStarAlgHom`: injective `ℝ`-linear and `⋆`-algebra block embeddings.
- `Matrix.Norms.QuatL2Operator`: scoped `MetricSpace`, `NormedAddCommGroup`, `NormedSpace ℝ`,
  `NormedRing`, `NormedAlgebra ℝ`, and `CStarRing` instances on quaternionic matrices, with
  `C*`-identities, Palmer's inequality, diagonal norms, and unitary invariance.
- `Matrix.exists_unitary_mul_diagonal_mul_unitary_quaternion`: quaternionic singular value
  decomposition, with conjugate-transpose, operator-norm, and rank-one dyadic forms.

## References

* Bojan Kuzma, Sushil Singla, *Non-linear classification of finite-dimensional simple
  C^*-algebras*, arXiv:2407.21582 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Quaternion
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Matrix

/-! ### Complexification isometries -/

section Complexification

/-- Real-linear isometry identifying `ℍ` with `EuclideanSpace ℂ (Fin 2)` via column `0` of
`Quaternion.toComplexMatrix`. -/
@[expose]
def quatToComplexEquiv : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun q := !₂[(q.re : ℂ) + q.imI * Complex.I, -(q.imJ : ℂ) + q.imK * Complex.I]
  invFun v := ⟨(v 0).re, (v 0).im, -(v 1).re, (v 1).im⟩
  left_inv q := by ext <;> simp
  right_inv v := by ext a; fin_cases a <;> simp
  map_add' p q := by ext a; fin_cases a <;> simp [Complex.ext_iff]; ring
  map_smul' r q := by ext a; fin_cases a <;> simp [Complex.ext_iff]
  norm_map' q := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [← Complex.normSq_eq_norm_sq]
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [Complex.normSq_apply]; ring

theorem quatToComplexEquiv_def :
    quatToComplexEquiv =
      { toFun := fun q ↦ !₂[(q.re : ℂ) + q.imI * Complex.I, -(q.imJ : ℂ) + q.imK * Complex.I]
        invFun := fun v ↦ ⟨(v 0).re, (v 0).im, -(v 1).re, (v 1).im⟩
        left_inv := quatToComplexEquiv.left_inv, right_inv := quatToComplexEquiv.right_inv
        map_add' := quatToComplexEquiv.map_add', map_smul' := quatToComplexEquiv.map_smul'
        norm_map' := quatToComplexEquiv.norm_map' } := rfl

@[simp]
theorem quatToComplexEquiv_apply (q : ℍ) :
    quatToComplexEquiv q =
      !₂[(q.re : ℂ) + q.imI * Complex.I, -(q.imJ : ℂ) + q.imK * Complex.I] := rfl

@[simp]
theorem quatToComplexEquiv_symm_apply (v : EuclideanSpace ℂ (Fin 2)) :
    quatToComplexEquiv.symm v = ⟨(v 0).re, (v 0).im, -(v 1).re, (v 1).im⟩ := rfl

/-- The coordinates of `quatToComplexEquiv q` form column `0` of
`Quaternion.toComplexMatrix q`. -/
theorem quatToComplexEquiv_ofLp_eq_col (q : ℍ) (a : Fin 2) :
    (quatToComplexEquiv q).ofLp a = Quaternion.toComplexMatrix q a 0 := by
  fin_cases a <;> simp [Quaternion.toComplexMatrix_apply]

/-- Real-linear isometry identifying `PiLp 2 (fun _ : n ↦ ℍ)` with
`EuclideanSpace ℂ (n × Fin 2)`. -/
@[expose]
def quatPiLpToComplexEquiv (n : Type*) [Fintype n] :
    (PiLp 2 fun _ : n ↦ ℍ) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (n × Fin 2) where
  toFun x := WithLp.toLp 2 fun p : n × Fin 2 ↦ (quatToComplexEquiv (x p.1)).ofLp p.2
  invFun y := WithLp.toLp 2 fun i : n ↦
    quatToComplexEquiv.symm (WithLp.toLp 2 fun a : Fin 2 ↦ y (i, a))
  left_inv x := PiLp.ext fun i ↦ quatToComplexEquiv.symm_apply_apply (x i)
  right_inv y := PiLp.ext fun ⟨i, a⟩ ↦ congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v a)
    (quatToComplexEquiv.apply_symm_apply (WithLp.toLp 2 fun b ↦ y (i, b)))
  map_add' x y := PiLp.ext fun ⟨i, a⟩ ↦ by
    change (quatToComplexEquiv (x i + y i)).ofLp a =
      (quatToComplexEquiv (x i)).ofLp a + (quatToComplexEquiv (y i)).ofLp a
    rw [map_add]; rfl
  map_smul' r x := PiLp.ext fun ⟨i, a⟩ ↦ by
    change (quatToComplexEquiv (r • x i)).ofLp a = r • (quatToComplexEquiv (x i)).ofLp a
    rw [map_smul]; rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ a : Fin 2, ‖(quatToComplexEquiv (x i)).ofLp a‖ ^ 2 = ‖x i‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 _ (quatToComplexEquiv (x i)), quatToComplexEquiv.norm_map]

@[simp]
theorem quatPiLpToComplexEquiv_apply {n : Type*} [Fintype n]
    (x : PiLp 2 fun _ : n ↦ ℍ) (p : n × Fin 2) :
    quatPiLpToComplexEquiv n x p = quatToComplexEquiv (x p.1) p.2 := rfl

@[simp]
theorem quatPiLpToComplexEquiv_symm_apply {n : Type*} [Fintype n]
    (y : EuclideanSpace ℂ (n × Fin 2)) (i : n) :
    (quatPiLpToComplexEquiv n).symm y i =
      quatToComplexEquiv.symm (WithLp.toLp 2 fun a : Fin 2 ↦ y (i, a)) := rfl

private theorem quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f s

private theorem inner_quatToComplexEquiv_re (p q : ℍ) :
    RCLike.re ⟪quatToComplexEquiv p, quatToComplexEquiv q⟫_ℂ = (star p * q).re := by
  have h00 : ⟪quatToComplexEquiv p, quatToComplexEquiv q⟫_ℂ =
      Quaternion.toComplexMatrix (star p * q) 0 0 := by
    rw [map_mul, map_star, Matrix.mul_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, starRingEnd_apply, quatToComplexEquiv_ofLp_eq_col,
      Matrix.star_apply, mul_comm (Quaternion.toComplexMatrix q _ 0)]
  rw [h00, Quaternion.toComplexMatrix_apply]; simp

/-- The real part of the complex inner product on `quatPiLpToComplexEquiv n` equals the real
part of the quaternionic Hermitian dot product. -/
theorem inner_quatPiLpToComplexEquiv_re {n : Type*} [Fintype n]
    (x y : PiLp 2 fun _ : n ↦ ℍ) :
    RCLike.re ⟪quatPiLpToComplexEquiv n x, quatPiLpToComplexEquiv n y⟫_ℂ =
      (star x.ofLp ⬝ᵥ y.ofLp).re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, map_sum]
  simp only [dotProduct, Pi.star_apply, quat_re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_quatToComplexEquiv_re (x i) (y i), PiLp.inner_apply, map_sum]; rfl

/-- The real part of `star x.ofLp ⬝ᵥ y.ofLp` equals the real inner product on
`PiLp 2 (fun _ : n ↦ ℍ)`. -/
theorem re_star_dotProduct_eq_inner {n : Type*} [Fintype n]
    (x y : PiLp 2 fun _ : n ↦ ℍ) :
    (star x.ofLp ⬝ᵥ y.ofLp).re = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Pi.star_apply, quat_re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- The real part of the complex inner product on `quatPiLpToComplexEquiv n` equals the real
inner product on `PiLp 2 (fun _ : n ↦ ℍ)`. -/
theorem inner_quatPiLpToComplexEquiv_re_eq_inner {n : Type*} [Fintype n]
    (x y : PiLp 2 fun _ : n ↦ ℍ) :
    RCLike.re ⟪quatPiLpToComplexEquiv n x, quatPiLpToComplexEquiv n y⟫_ℂ = ⟪x, y⟫_ℝ := by
  rw [inner_quatPiLpToComplexEquiv_re, re_star_dotProduct_eq_inner]

end Complexification

/-! ### Block complex matrix representation -/

section BlockMatrix

/-- Complex `2 × 2`-block matrix representation of a quaternionic matrix `A : Matrix m n ℍ`. -/
@[expose]
def toComplexBlockMatrix {m n : Type*} (A : Matrix m n ℍ) :
    Matrix (m × Fin 2) (n × Fin 2) ℂ :=
  Matrix.of fun ia jb ↦ Quaternion.toComplexMatrix (A ia.1 jb.1) ia.2 jb.2

theorem toComplexBlockMatrix_def {m n : Type*} (A : Matrix m n ℍ) :
    toComplexBlockMatrix A =
      Matrix.of fun ia jb ↦ Quaternion.toComplexMatrix (A ia.1 jb.1) ia.2 jb.2 := rfl

@[simp]
theorem toComplexBlockMatrix_apply {m n : Type*} (A : Matrix m n ℍ)
    (ia : m × Fin 2) (jb : n × Fin 2) :
    toComplexBlockMatrix A ia jb = Quaternion.toComplexMatrix (A ia.1 jb.1) ia.2 jb.2 := rfl

@[simp]
theorem toComplexBlockMatrix_zero {m n : Type*} :
    toComplexBlockMatrix (0 : Matrix m n ℍ) = 0 := by ext ia jb; simp

@[simp]
theorem toComplexBlockMatrix_one {n : Type*} [DecidableEq n] :
    toComplexBlockMatrix (1 : Matrix n n ℍ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [toComplexBlockMatrix_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply]
  · simp [hij]

@[simp]
theorem toComplexBlockMatrix_add {m n : Type*} (A B : Matrix m n ℍ) :
    toComplexBlockMatrix (A + B) = toComplexBlockMatrix A + toComplexBlockMatrix B := by
  ext ia jb; simp

@[simp]
theorem toComplexBlockMatrix_sub {m n : Type*} (A B : Matrix m n ℍ) :
    toComplexBlockMatrix (A - B) = toComplexBlockMatrix A - toComplexBlockMatrix B := by
  ext ia jb; simp

@[simp]
theorem toComplexBlockMatrix_neg {m n : Type*} (A : Matrix m n ℍ) :
    toComplexBlockMatrix (-A) = -toComplexBlockMatrix A := by ext ia jb; simp

@[simp]
theorem toComplexBlockMatrix_smul_real {m n : Type*} (r : ℝ) (A : Matrix m n ℍ) :
    toComplexBlockMatrix (r • A) = r • toComplexBlockMatrix A := by ext ia jb; simp

@[simp]
theorem toComplexBlockMatrix_mul {m n l : Type*} [Fintype n]
    (A : Matrix m n ℍ) (B : Matrix n l ℍ) :
    toComplexBlockMatrix (A * B) = toComplexBlockMatrix A * toComplexBlockMatrix B := by
  ext ⟨i, a⟩ ⟨k, c⟩
  simp only [toComplexBlockMatrix_apply, Matrix.mul_apply, map_sum, map_mul,
    Matrix.sum_apply, Fintype.sum_prod_type]

@[simp]
theorem toComplexBlockMatrix_conjTranspose {m n : Type*} (A : Matrix m n ℍ) :
    toComplexBlockMatrix Aᴴ = (toComplexBlockMatrix A)ᴴ := by
  ext ⟨j, b⟩ ⟨i, a⟩
  simp only [toComplexBlockMatrix_apply, Matrix.conjTranspose_apply]
  rw [map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

theorem toComplexBlockMatrix_injective {m n : Type*} :
    Function.Injective (toComplexBlockMatrix (m := m) (n := n)) := fun _ _ hAB ↦
  Matrix.ext fun i j ↦ Quaternion.toComplexMatrix_injective <| Matrix.ext fun a b ↦ by
    simpa using congrFun (congrFun hAB (i, a)) (j, b)

/-- Matrix-vector multiplication intertwines `toComplexBlockMatrix` with
`quatPiLpToComplexEquiv`. -/
theorem toComplexBlockMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℍ) (x : PiLp 2 fun _ : n ↦ ℍ) :
    (toComplexBlockMatrix A) *ᵥ (quatPiLpToComplexEquiv n x).ofLp =
      (quatPiLpToComplexEquiv m (WithLp.toLp 2 (A *ᵥ x.ofLp))).ofLp := by
  ext ⟨i, a⟩
  calc ((toComplexBlockMatrix A) *ᵥ (quatPiLpToComplexEquiv n x).ofLp) (i, a)
      = ∑ j : n, ∑ b : Fin 2, Quaternion.toComplexMatrix (A i j) a b *
          Quaternion.toComplexMatrix (x.ofLp j) b 0 := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, toComplexBlockMatrix_apply,
            quatPiLpToComplexEquiv_apply, Fin.sum_univ_two, quatToComplexEquiv_ofLp_eq_col]
    _ = ∑ j : n, Quaternion.toComplexMatrix (A i j * x.ofLp j) a 0 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    _ = Quaternion.toComplexMatrix ((A *ᵥ x.ofLp) i) a 0 := by
          simp [Matrix.mulVec, dotProduct, map_sum, Matrix.sum_apply]
    _ = (quatPiLpToComplexEquiv m (WithLp.toLp 2 (A *ᵥ x.ofLp))).ofLp (i, a) := by
          simpa using (quatToComplexEquiv_ofLp_eq_col ((A *ᵥ x.ofLp) i) a).symm

/-- `toComplexBlockMatrix` bundled as an `ℝ`-linear map. -/
@[expose]
def toComplexBlockLinearMap {m n : Type*} :
    Matrix m n ℍ →ₗ[ℝ] Matrix (m × Fin 2) (n × Fin 2) ℂ where
  toFun := toComplexBlockMatrix
  map_add' := toComplexBlockMatrix_add
  map_smul' := toComplexBlockMatrix_smul_real

theorem toComplexBlockLinearMap_def {m n : Type*} :
    (toComplexBlockLinearMap (m := m) (n := n) : _ → _) = toComplexBlockMatrix := rfl

@[simp]
theorem toComplexBlockLinearMap_apply {m n : Type*} (A : Matrix m n ℍ) :
    toComplexBlockLinearMap A = toComplexBlockMatrix A := rfl

theorem toComplexBlockLinearMap_injective {m n : Type*} :
    Function.Injective (toComplexBlockLinearMap (m := m) (n := n)) :=
  toComplexBlockMatrix_injective

/-- `toComplexBlockMatrix` bundled as an injective `ℝ`-star-algebra homomorphism on square
matrices. -/
@[expose]
def toComplexBlockStarAlgHom {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℍ →⋆ₐ[ℝ] Matrix (n × Fin 2) (n × Fin 2) ℂ where
  toFun := toComplexBlockMatrix
  map_one' := toComplexBlockMatrix_one
  map_mul' := toComplexBlockMatrix_mul
  map_zero' := toComplexBlockMatrix_zero
  map_add' := toComplexBlockMatrix_add
  commutes' r := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.algebraMap_eq_diagonal, toComplexBlockMatrix_apply,
      Matrix.diagonal_apply, Prod.ext_iff, Pi.algebraMap_apply]
    by_cases hij : i = j
    · subst hij; simp only [true_and, ↓reduceIte]; rw [AlgHomClass.commutes]
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    · simp [hij]
  map_star' := toComplexBlockMatrix_conjTranspose

theorem toComplexBlockStarAlgHom_def {n : Type*} [Fintype n] [DecidableEq n] :
    (toComplexBlockStarAlgHom (n := n) : _ → _) = toComplexBlockMatrix := rfl

@[simp]
theorem toComplexBlockStarAlgHom_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ) : toComplexBlockStarAlgHom A = toComplexBlockMatrix A := rfl

theorem toComplexBlockStarAlgHom_injective {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (toComplexBlockStarAlgHom (n := n)) :=
  toComplexBlockMatrix_injective

end BlockMatrix

/-! ### Scoped `ℓ²` operator norm on `Matrix m n ℍ` -/

section QuatL2OpNorm

open scoped Matrix.Norms.L2Operator

private def fromComplexBlockMatrix {m n : Type*}
    (M : Matrix (m × Fin 2) (n × Fin 2) ℂ) : Matrix m n ℍ :=
  Matrix.of fun i j ↦
    ⟨(M (i, 0) (j, 0)).re, (M (i, 0) (j, 0)).im,
      -(M (i, 1) (j, 0)).re, (M (i, 1) (j, 0)).im⟩

private theorem fromComplexBlockMatrix_toComplexBlockMatrix {m n : Type*}
    (A : Matrix m n ℍ) : fromComplexBlockMatrix (toComplexBlockMatrix A) = A := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [fromComplexBlockMatrix, Quaternion.toComplexMatrix_apply]

private theorem continuous_toComplexBlockMatrix {m n : Type*} :
    Continuous (toComplexBlockMatrix (m := m) (n := n)) := by
  refine continuous_matrix fun ⟨i, a⟩ ⟨j, b⟩ ↦ ?_
  simp only [toComplexBlockMatrix_apply]
  let hc (f : ℍ → ℝ) (hf : Continuous f) :
      Continuous fun A : Matrix m n ℍ ↦ (f (A i j) : ℂ) :=
    Complex.continuous_ofReal.comp (hf.comp (continuous_apply_apply i j))
  fin_cases a <;> fin_cases b <;> simp only [Quaternion.toComplexMatrix_apply, Matrix.of_apply]
  · exact (hc _ continuous_re).add ((hc _ continuous_imI).mul continuous_const)
  · exact (hc _ continuous_imJ).add ((hc _ continuous_imK).mul continuous_const)
  · exact (hc _ continuous_imJ).neg.add ((hc _ continuous_imK).mul continuous_const)
  · exact (hc _ continuous_re).sub ((hc _ continuous_imI).mul continuous_const)

private theorem continuous_fromComplexBlockMatrix {m n : Type*} :
    Continuous (fromComplexBlockMatrix (m := m) (n := n)) := by
  refine continuous_matrix fun i j ↦ ?_
  have h : (fun M : Matrix (m × Fin 2) (n × Fin 2) ℂ ↦ fromComplexBlockMatrix M i j) =
      fun M ↦ Quaternion.linearIsometryEquivTuple.symm
        !₂[(M (i, 0) (j, 0)).re, (M (i, 0) (j, 0)).im,
          -(M (i, 1) (j, 0)).re, (M (i, 1) (j, 0)).im] := by funext M; simp [fromComplexBlockMatrix]
  rw [h]
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_))
  fin_cases k <;> fun_prop

/-- `toComplexBlockMatrix` is a topological inducing embedding from `Matrix m n ℍ` into
`Matrix (m × Fin 2) (n × Fin 2) ℂ`. -/
theorem isInducing_toComplexBlockMatrix {m n : Type*} :
    Topology.IsInducing (toComplexBlockMatrix (m := m) (n := n)) := by
  refine Topology.IsInducing.of_comp continuous_toComplexBlockMatrix
    continuous_fromComplexBlockMatrix ?_
  rw [show (fromComplexBlockMatrix (m := m) (n := n) ∘ toComplexBlockMatrix) = id from
    funext fromComplexBlockMatrix_toComplexBlockMatrix]
  exact Topology.IsInducing.id

/-- Auxiliary `NormedAddCommGroup` on `Matrix m n ℍ` induced by `toComplexBlockMatrix`. -/
@[expose, instance_reducible]
def quatL2OpNormedAddCommGroupAux {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    NormedAddCommGroup (Matrix m n ℍ) :=
  NormedAddCommGroup.induced (Matrix m n ℍ) (Matrix (m × Fin 2) (n × Fin 2) ℂ)
    toComplexBlockLinearMap toComplexBlockLinearMap_injective

/-- Auxiliary `NormedRing` on `Matrix n n ℍ` induced by `toComplexBlockStarAlgHom`. -/
@[expose, instance_reducible]
def quatL2OpNormedRingAux {n : Type*} [Fintype n] [DecidableEq n] :
    NormedRing (Matrix n n ℍ) :=
  NormedRing.induced (Matrix n n ℍ) (Matrix (n × Fin 2) (n × Fin 2) ℂ)
    toComplexBlockStarAlgHom toComplexBlockStarAlgHom_injective

/-- Metric space on `Matrix m n ℍ` for the `ℓ²` operator norm, preserving matrix uniformity. -/
@[expose, instance_reducible]
def instQuatL2OpMetricSpace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    MetricSpace (Matrix m n ℍ) := by
  let normed_add_comm_group : NormedAddCommGroup (Matrix m n ℍ) :=
    { (quatL2OpNormedAddCommGroupAux (m := m) (n := n)).replaceTopology
        (isInducing_toComplexBlockMatrix (m := m) (n := n)).eq_induced with
      norm := (quatL2OpNormedAddCommGroupAux (m := m) (n := n)).norm
      dist_eq := (quatL2OpNormedAddCommGroupAux (m := m) (n := n)).dist_eq }
  exact normed_add_comm_group.replaceUniformity <| by
    congr
    rw [← @IsUniformAddGroup.rightUniformSpace_eq _ (Matrix.instUniformSpace m n ℍ) _ _]
    rw [@IsUniformAddGroup.rightUniformSpace_eq _ PseudoEMetricSpace.toUniformSpace _ _]

scoped[Matrix.Norms.QuatL2Operator] attribute [instance] Matrix.instQuatL2OpMetricSpace

open scoped Matrix.Norms.QuatL2Operator

/-- `NormedAddCommGroup` on `Matrix m n ℍ` for the quaternionic `ℓ²` operator norm. -/
@[expose, instance_reducible]
def instQuatL2OpNormedAddCommGroup {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    NormedAddCommGroup (Matrix m n ℍ) where
  norm := (quatL2OpNormedAddCommGroupAux (m := m) (n := n)).norm
  dist_eq := (quatL2OpNormedAddCommGroupAux (m := m) (n := n)).dist_eq

scoped[Matrix.Norms.QuatL2Operator] attribute [instance] Matrix.instQuatL2OpNormedAddCommGroup

/-- The quaternionic `ℓ²` operator norm equals the `ℓ²` norm of `toComplexBlockMatrix A`. -/
theorem quatL2OpNorm_eq_toComplexBlockMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℍ) :
    ‖A‖ = open scoped Matrix.Norms.L2Operator in ‖toComplexBlockMatrix A‖ := rfl

/-- `NormedSpace ℝ` on `Matrix m n ℍ` for the quaternionic `ℓ²` operator norm. -/
@[expose, instance_reducible]
def instQuatL2OpNormedSpace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (Matrix m n ℍ) where
  norm_smul_le r A := by
    rw [quatL2OpNorm_eq_toComplexBlockMatrix, quatL2OpNorm_eq_toComplexBlockMatrix,
      toComplexBlockMatrix_smul_real]
    exact norm_smul_le r (toComplexBlockMatrix A)

scoped[Matrix.Norms.QuatL2Operator] attribute [instance] Matrix.instQuatL2OpNormedSpace

/-- `NormedRing` on `Matrix n n ℍ` for the quaternionic `ℓ²` operator norm. -/
@[expose, instance_reducible]
def instQuatL2OpNormedRing {n : Type*} [Fintype n] [DecidableEq n] :
    NormedRing (Matrix n n ℍ) where
  dist_eq := (quatL2OpNormedRingAux (n := n)).dist_eq
  norm_mul_le := (quatL2OpNormedRingAux (n := n)).norm_mul_le

scoped[Matrix.Norms.QuatL2Operator] attribute [instance] Matrix.instQuatL2OpNormedRing

/-- `NormedAlgebra ℝ` on `Matrix n n ℍ` for the quaternionic `ℓ²` operator norm. -/
@[expose, instance_reducible]
def instQuatL2OpNormedAlgebra {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℍ) where
  norm_smul_le := norm_smul_le

scoped[Matrix.Norms.QuatL2Operator] attribute [instance] Matrix.instQuatL2OpNormedAlgebra

/-- The quaternionic `ℓ²` operator norm makes `Matrix n n ℍ` a `C*`-ring. -/
theorem instQuatL2OpCStarRing {n : Type*} [Fintype n] [DecidableEq n] :
    CStarRing (Matrix n n ℍ) where
  norm_mul_self_le A := by
    refine le_of_eq (Eq.symm ?_)
    rw [Matrix.star_eq_conjTranspose, quatL2OpNorm_eq_toComplexBlockMatrix,
      quatL2OpNorm_eq_toComplexBlockMatrix, toComplexBlockMatrix_mul,
      toComplexBlockMatrix_conjTranspose]
    exact Matrix.l2_opNorm_conjTranspose_mul_self (toComplexBlockMatrix A)

scoped[Matrix.Norms.QuatL2Operator] attribute [instance] Matrix.instQuatL2OpCStarRing

/-- Submultiplicativity of the quaternionic `ℓ²` operator norm on `PiLp 2`. -/
theorem quatL2OpNorm_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℍ) (x : PiLp 2 fun _ : n ↦ ℍ) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← (quatPiLpToComplexEquiv m).norm_map, ← (quatPiLpToComplexEquiv n).norm_map,
    quatL2OpNorm_eq_toComplexBlockMatrix]
  have hmv := Matrix.l2_opNorm_mulVec (toComplexBlockMatrix A) (quatPiLpToComplexEquiv n x)
  rw [toComplexBlockMatrix_mulVec] at hmv; exact hmv

/-- Characterization of `‖A‖ ≤ r` by action on unit vectors in `PiLp 2`. -/
theorem quatL2OpNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℍ) {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ x : PiLp 2 fun _ : n ↦ ℍ, ‖x‖ = 1 → ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ r := by
  refine ⟨fun h x hx ↦ (quatL2OpNorm_mulVec A x).trans (by simpa [hx] using h), fun h ↦ ?_⟩
  rw [quatL2OpNorm_eq_toComplexBlockMatrix, Matrix.l2_opNorm_def]
  let T : EuclideanSpace ℂ (n × Fin 2) →L[ℂ] EuclideanSpace ℂ (m × Fin 2) :=
    ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m × Fin 2) (n := n × Fin 2)).trans
      LinearMap.toContinuousLinearMap) (toComplexBlockMatrix A)
  change ‖T‖ ≤ r
  refine ContinuousLinearMap.opNorm_le_bound T hr fun y ↦ ?_
  by_cases hy : y = 0
  · subst hy; simp
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u : EuclideanSpace ℂ (n × Fin 2) := (‖y‖⁻¹ : ℝ) • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
  set x : PiLp 2 fun _ : n ↦ ℍ := (quatPiLpToComplexEquiv n).symm u
  have hTu : ‖T u‖ ≤ r := by
    have h1 : T u = quatPiLpToComplexEquiv m (WithLp.toLp 2 (A *ᵥ x.ofLp)) := by
      have hmv := toComplexBlockMatrix_mulVec A x
      rw [(quatPiLpToComplexEquiv n).apply_symm_apply u] at hmv
      change WithLp.toLp 2 ((toComplexBlockMatrix A) *ᵥ u.ofLp) =
        quatPiLpToComplexEquiv m (WithLp.toLp 2 (A *ᵥ x.ofLp))
      rw [hmv, WithLp.toLp_ofLp]
    rw [h1, (quatPiLpToComplexEquiv m).norm_map]
    exact h x (by simpa [x] using hu)
  have hT : T y = ‖y‖ • T u := by
    rw [← ContinuousLinearMap.map_smul_of_tower]; congr 1; simp [u, smul_smul, hyn.ne']
  rw [hT, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), mul_comm]
  exact mul_le_mul_of_nonneg_right hTu (norm_nonneg y)

/-- Attainment of the quaternionic `ℓ²` operator norm on the unit sphere of `PiLp 2`. -/
theorem exists_norm_mulVec_eq_quatL2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℍ) :
    ∃ x : PiLp 2 fun _ : n ↦ ℍ, ‖x‖ = 1 ∧ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = ‖A‖ := by
  have hfd : FiniteDimensional ℝ (PiLp 2 fun _ : n ↦ ℍ) :=
    (quatPiLpToComplexEquiv n).symm.toLinearEquiv.finiteDimensional
  have hS_ne : (Metric.sphere (0 : PiLp 2 fun _ : n ↦ ℍ) 1).Nonempty :=
    ⟨WithLp.toLp 2 (Pi.single (Classical.arbitrary n) (1 : ℍ)), by simp⟩
  have hf_cont : Continuous fun x : PiLp 2 fun _ : n ↦ ℍ ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ :=
    Continuous.norm ((PiLp.continuous_toLp 2 _).comp
      (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _)))
  obtain ⟨x, hxS, hxmax⟩ :=
    (isCompact_sphere (0 : PiLp 2 fun _ : n ↦ ℍ) 1).exists_isMaxOn hS_ne hf_cont.continuousOn
  have hx : ‖x‖ = 1 := by simpa using hxS
  refine ⟨x, hx, le_antisymm (by simpa [hx] using quatL2OpNorm_mulVec A x) ?_⟩
  rw [quatL2OpNorm_le_iff A (norm_nonneg _)]
  exact fun y hy ↦ hxmax (by simpa using hy)

/-- Every entry of a quaternionic matrix is bounded in norm by its `ℓ²` operator norm. -/
theorem norm_apply_le_quatL2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℍ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let x : PiLp 2 fun _ : n ↦ ℍ := WithLp.toLp 2 (Pi.single j (1 : ℍ))
  have hx : ‖x‖ = 1 := by simp [x]
  have hmv : A *ᵥ x.ofLp = fun r ↦ A r j := by funext r; simp [x]
  have h1 : ‖A i j‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ := by
    simpa [hmv] using PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ x.ofLp)) i
  exact h1.trans (by simpa [hx] using quatL2OpNorm_mulVec A x)

/-- Conjugate transposition preserves the quaternionic `ℓ²` operator norm. -/
theorem quatL2OpNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℍ) : ‖Aᴴ‖ = ‖A‖ := by
  rw [quatL2OpNorm_eq_toComplexBlockMatrix, quatL2OpNorm_eq_toComplexBlockMatrix,
    toComplexBlockMatrix_conjTranspose]
  exact Matrix.l2_opNorm_conjTranspose (toComplexBlockMatrix A)

/-- The `C*`-identity `‖Aᴴ * A‖ = ‖A‖ * ‖A‖` for rectangular quaternionic matrices. -/
theorem quatL2OpNorm_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℍ) : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := by
  rw [quatL2OpNorm_eq_toComplexBlockMatrix, quatL2OpNorm_eq_toComplexBlockMatrix,
    toComplexBlockMatrix_mul, toComplexBlockMatrix_conjTranspose]
  exact Matrix.l2_opNorm_conjTranspose_mul_self (toComplexBlockMatrix A)

/-- Submultiplicativity of the quaternionic `ℓ²` operator norm for rectangular matrices. -/
theorem quatL2OpNorm_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] (A : Matrix m n ℍ) (B : Matrix n l ℍ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [quatL2OpNorm_eq_toComplexBlockMatrix, quatL2OpNorm_eq_toComplexBlockMatrix,
    quatL2OpNorm_eq_toComplexBlockMatrix, toComplexBlockMatrix_mul]
  exact Matrix.l2_opNorm_mul (toComplexBlockMatrix A) (toComplexBlockMatrix B)

/-- Palmer's inequality for quaternionic matrices: `‖A‖ ^ 2 ≤ ‖Aᴴ * A + Bᴴ * B‖`. -/
theorem quatL2OpNorm_sq_le_norm_conjTranspose_mul_self_add {m n l : Type*}
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq n]
    (A : Matrix m n ℍ) (B : Matrix l n ℍ) : ‖A‖ ^ 2 ≤ ‖Aᴴ * A + Bᴴ * B‖ := by
  by_cases hn : IsEmpty n
  · have hA : A = 0 := Matrix.ext fun i j ↦ (hn.false j).elim; simp [hA]
  have hne : Nonempty n := not_isEmpty_iff.mp hn
  obtain ⟨x, hx, hAx⟩ := exists_norm_mulVec_eq_quatL2OpNorm A
  let u : PiLp 2 fun _ : m ↦ ℍ := WithLp.toLp 2 (A *ᵥ x.ofLp)
  let v : PiLp 2 fun _ : l ↦ ℍ := WithLp.toLp 2 (B *ᵥ x.ofLp)
  let y : PiLp 2 fun _ : n ↦ ℍ := WithLp.toLp 2 ((Aᴴ * A + Bᴴ * B) *ᵥ x.ofLp)
  have hsum : star x.ofLp ⬝ᵥ y.ofLp = ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℍ) := by
    have hu := TauCeti.star_dotProduct_self_ofLp u; have hv := TauCeti.star_dotProduct_self_ofLp v
    calc star x.ofLp ⬝ᵥ y.ofLp
        = star x.ofLp ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ x.ofLp)) + star x.ofLp ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ x.ofLp)) := by
            simp [y, add_mulVec, dotProduct_add, mulVec_mulVec]
      _ = star (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) + star (B *ᵥ x.ofLp) ⬝ᵥ (B *ᵥ x.ofLp) := by
            rw [dotProduct_mulVec (star x.ofLp) Aᴴ, dotProduct_mulVec (star x.ofLp) Bᴴ,
              ← star_mulVec A, ← star_mulVec B]
      _ = ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℍ) := by
            push_cast; simpa [u, v] using congrArg₂ (· + ·) hu hv
  calc ‖A‖ ^ 2 = ‖u‖ ^ 2 := by rw [← hAx]
    _ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ⟪x, y⟫_ℝ := by rw [← re_star_dotProduct_eq_inner x y, hsum, Quaternion.re_coe]
    _ ≤ ‖Aᴴ * A + Bᴴ * B‖ := (real_inner_le_norm x y).trans
        (by simpa [hx] using quatL2OpNorm_mulVec (Aᴴ * A + Bᴴ * B) x)

/-- The `ℓ²` operator norm of a quaternionic diagonal matrix equals the sup norm of `d`. -/
theorem quatL2OpNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℍ) :
    ‖diagonal d‖ = ‖d‖ := by
  refine le_antisymm ?_ ?_
  · rw [quatL2OpNorm_le_iff _ (norm_nonneg d)]
    intro x hx
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg d)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hmul : ∀ i : n, ‖(diagonal d *ᵥ x.ofLp) i‖ ^ 2 ≤ ‖d‖ ^ 2 * ‖x.ofLp i‖ ^ 2 := fun i ↦ by
      rw [mulVec_diagonal, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_le_pi_norm d i)) (sq_nonneg _)
    calc ∑ i : n, ‖(diagonal d *ᵥ x.ofLp) i‖ ^ 2
        ≤ ∑ i : n, ‖d‖ ^ 2 * ‖x.ofLp i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hmul i
      _ = ‖d‖ ^ 2 * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
      _ = ‖d‖ ^ 2 := by simp [hx]
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i ↦ by simpa using norm_apply_le_quatL2OpNorm (diagonal d) i i

/-- The `ℓ²` operator norm of a real-valued diagonal matrix equals the sup norm of `d`. -/
theorem quatL2OpNorm_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    ‖diagonal (fun i ↦ (d i : ℍ))‖ = ‖d‖ := by
  rw [quatL2OpNorm_diagonal]; simp only [Pi.norm_def, Quaternion.nnNorm_coe]

/-- Left multiplication by a quaternionic unitary matrix preserves the `ℓ²` operator norm. -/
theorem quatL2OpNorm_unitary_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : unitary (Matrix m m ℍ)) (A : Matrix m n ℍ) :
    ‖U.val * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq, sq, ← quatL2OpNorm_conjTranspose_mul_self, ← quatL2OpNorm_conjTranspose_mul_self]
  have h : (U.val * A)ᴴ * (U.val * A) = Aᴴ * A := by
    rw [conjTranspose_mul, Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc U.valᴴ,
      ← star_eq_conjTranspose, U.property.1, Matrix.one_mul]
  rw [h]

/-- Right multiplication by a quaternionic unitary matrix preserves the `ℓ²` operator norm. -/
theorem quatL2OpNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℍ) (V : unitary (Matrix n n ℍ)) : ‖A * V.val‖ = ‖A‖ := by
  classical
  rw [← quatL2OpNorm_conjTranspose (A * V.val), conjTranspose_mul, ← star_eq_conjTranspose V.val]
  have hstar : (star V : unitary (Matrix n n ℍ)).val * Aᴴ = (star V.val) * Aᴴ := rfl
  rw [← hstar, quatL2OpNorm_unitary_mul (star V) Aᴴ, quatL2OpNorm_conjTranspose]

/-- Every unitary matrix in a nonempty quaternionic matrix ring has `ℓ²` operator norm `1`. -/
theorem quatL2OpNorm_unitary_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : unitary (Matrix n n ℍ)) : ‖U.val‖ = 1 :=
  CStarRing.norm_coe_unitary U

end QuatL2OpNorm

/-! ### Quaternionic singular value decomposition -/

section QuaternionicSVD

open scoped Matrix.Norms.QuatL2Operator

/-- Columns of a unitary matrix are orthonormal under `star u ⬝ᵥ v`. -/
theorem unitary_col_dotProduct {n α : Type*} [Fintype n] [DecidableEq n]
    [Semiring α] [StarRing α] (U : unitary (Matrix n n α)) (j k : n) :
    star (U.val.col j) ⬝ᵥ U.val.col k = if j = k then 1 else 0 := by
  have h : (U.valᴴ * U.val) j k = (1 : Matrix n n α) j k := by
    rw [← star_eq_conjTranspose, U.property.1]
  simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply,
    Matrix.one_apply] using h

/-- Rows of a unitary matrix are orthonormal under `u ⬝ᵥ star v`. -/
theorem unitary_row_dotProduct {n α : Type*} [Fintype n] [DecidableEq n]
    [Semiring α] [StarRing α] (U : unitary (Matrix n n α)) (i k : n) :
    U.val.row i ⬝ᵥ star (U.val.row k) = if i = k then 1 else 0 := by
  have h : (U.val * U.valᴴ) i k = (1 : Matrix n n α) i k := by
    rw [← star_eq_conjTranspose, U.property.2]
  simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.row_apply,
    Matrix.one_apply] using h

private def blockOne {n : ℕ} (W : Matrix (Fin n) (Fin n) ℍ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ :=
  Matrix.of (Fin.cases (Fin.cases 1 fun _ ↦ 0) fun i ↦ Fin.cases 0 fun j ↦ W i j)

private theorem matrix_succ_ext {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ}
    (h00 : A 0 0 = B 0 0) (h0j : ∀ j : Fin n, A 0 j.succ = B 0 j.succ)
    (hi0 : ∀ i : Fin n, A i.succ 0 = B i.succ 0)
    (hij : ∀ i j : Fin n, A i.succ j.succ = B i.succ j.succ) : A = B :=
  Matrix.ext fun i j ↦ Fin.cases (Fin.cases h00 h0j j) (fun i' ↦ Fin.cases (hi0 i') (hij i') j) i

private theorem blockOne_one {n : ℕ} : blockOne (1 : Matrix (Fin n) (Fin n) ℍ) = 1 := by
  apply matrix_succ_ext <;> simp [blockOne, Matrix.one_apply, eq_comm]

private theorem blockOne_conjTranspose {n : ℕ} (W : Matrix (Fin n) (Fin n) ℍ) :
    (blockOne W)ᴴ = blockOne Wᴴ := by
  apply matrix_succ_ext <;> simp [blockOne, Matrix.conjTranspose_apply]

private theorem blockOne_mul {n : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℍ) :
    blockOne W₁ * blockOne W₂ = blockOne (W₁ * W₂) := by
  apply matrix_succ_ext <;> simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem blockOne_mem_unitary {n : ℕ} {W : Matrix (Fin n) (Fin n) ℍ}
    (hW : W ∈ unitary (Matrix (Fin n) (Fin n) ℍ)) :
    blockOne W ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hW ⊢
  exact ⟨by rw [blockOne_conjTranspose, blockOne_mul, hW.1, blockOne_one],
    by rw [blockOne_conjTranspose, blockOne_mul, hW.2, blockOne_one]⟩

private theorem blockOne_mul_diagonal_mul_blockOne {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℍ) (a : ℍ) (v : Fin n → ℍ) :
    blockOne X * diagonal (Fin.cons a v) * blockOne Y =
      Matrix.of (Fin.cases (Fin.cases a fun _ ↦ 0) fun i ↦
        Fin.cases 0 fun j ↦ (X * diagonal v * Y) i j) := by
  have h1 : blockOne X * diagonal (Fin.cons a v) = Matrix.of (Fin.cases
      (Fin.cases a fun _ ↦ 0) fun i ↦ Fin.cases 0 fun j ↦ (X * diagonal v) i j) := by
    apply matrix_succ_ext <;> simp [blockOne, Matrix.mul_diagonal]
  rw [h1]
  apply matrix_succ_ext <;> simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem antitone_cons {n : ℕ} {a : ℝ} {d : Fin n → ℝ}
    (hanti : Antitone d) (hle : ∀ i : Fin n, d i ≤ a) : Antitone (Fin.cons a d) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact le_rfl
  · exact hle j'
  · exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
  · exact hanti (Fin.succ_le_succ_iff.mp hij)

/-- **Quaternionic Singular Value Decomposition**: every square quaternionic matrix `A` admits a
factorization `A = U * diagonal d * V` with `U, V` quaternionic unitary matrices and `d`
antitone and nonnegative. -/
theorem exists_unitary_mul_diagonal_mul_unitary_quaternion :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ),
      ∃ (U V : unitary (Matrix (Fin n) (Fin n) ℍ)) (d : Fin n → ℝ),
        Antitone d ∧ (∀ i, 0 ≤ d i) ∧ A = U.val * diagonal (fun i ↦ (d i : ℍ)) * V.val
  | 0, A =>
      ⟨1, 1, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Matrix.ext fun i ↦ Fin.elim0 i⟩
  | n + 1, A => by
      set σ₁ : ℝ := ‖A‖
      by_cases hσ : σ₁ = 0
      · have hA0 : A = 0 := Matrix.ext fun i j ↦ norm_eq_zero.mp <|
          le_antisymm (hσ ▸ norm_apply_le_quatL2OpNorm A i j) (norm_nonneg _)
        exact ⟨1, 1, 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, by simp [hA0]⟩
      have hσ_pos : 0 < σ₁ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hσ)
      obtain ⟨u₁, hu₁, hAu₁⟩ := exists_norm_mulVec_eq_quatL2OpNorm A
      set v₁ : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ := σ₁⁻¹ • WithLp.toLp 2 (A *ᵥ u₁.ofLp)
      have hv₁ : ‖v₁‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hσ_pos.le), hAu₁,
          inv_mul_cancel₀ hσ_pos.ne']
      obtain ⟨V₁, hV₁⟩ :=
        TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (n + 1)) hu₁
      obtain ⟨U₁, hU₁⟩ :=
        TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (n + 1)) hv₁
      have hV₁_vec : V₁.val *ᵥ Pi.single 0 1 = u₁.ofLp := by
        simpa [TauCeti.quaternionUnitaryIsometry_apply] using congrArg WithLp.ofLp hV₁
      have hU₁_vec : U₁.val *ᵥ Pi.single 0 1 = v₁.ofLp := by
        simpa [TauCeti.quaternionUnitaryIsometry_apply] using congrArg WithLp.ofLp hU₁
      set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ := U₁.valᴴ * A * V₁.val
      have hB_norm : ‖B‖ = σ₁ := by
        have hU₁s : U₁.valᴴ = (star U₁ : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)).val := rfl
        rw [show B = (U₁.valᴴ * A) * V₁.val from rfl, quatL2OpNorm_mul_unitary, hU₁s,
          quatL2OpNorm_unitary_mul]
      have hB_col0 : B *ᵥ Pi.single 0 1 = σ₁ • Pi.single (0 : Fin (n + 1)) (1 : ℍ) := by
        calc B *ᵥ Pi.single 0 1
            = U₁.valᴴ *ᵥ (A *ᵥ (V₁.val *ᵥ Pi.single 0 1)) := by
                rw [show B = U₁.valᴴ * A * V₁.val from rfl, mulVec_mulVec, mulVec_mulVec]
          _ = U₁.valᴴ *ᵥ (σ₁ • (U₁.val *ᵥ Pi.single 0 1)) := by
                rw [hV₁_vec, hU₁_vec]; simp [v₁, smul_smul, hσ_pos.ne']
          _ = σ₁ • (U₁.valᴴ *ᵥ (U₁.val *ᵥ Pi.single 0 1)) := mulVec_smul _ _ _
          _ = σ₁ • Pi.single 0 1 := by
                rw [mulVec_mulVec, ← star_eq_conjTranspose, U₁.property.1, one_mulVec]
      have hB00 : B 0 0 = (σ₁ : ℍ) := by
        simpa [mulVec_single, Quaternion.coe_mul_eq_smul, Algebra.smul_def] using
          congrFun hB_col0 0
      have hBi0 : ∀ i : Fin n, B i.succ 0 = 0 := fun i ↦ by
        simpa [mulVec_single, Fin.succ_ne_zero] using congrFun hB_col0 i.succ
      have hB0j : ∀ j : Fin n, B 0 j.succ = 0 := by
        let w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ := WithLp.toLp 2 (Bᴴ *ᵥ Pi.single 0 (1 : ℍ))
        have hbd : ‖w‖ ≤ σ₁ := by
          simpa [w, quatL2OpNorm_conjTranspose, hB_norm] using
            quatL2OpNorm_mulVec Bᴴ (WithLp.toLp 2 (Pi.single 0 (1 : ℍ)))
        have hsq : ‖B 0 0‖ ^ 2 + ∑ j : Fin n, ‖B 0 j.succ‖ ^ 2 ≤ σ₁ ^ 2 := by
          have h1 := (sq_le_sq₀ (norm_nonneg _) hσ_pos.le).2 hbd
          rw [PiLp.norm_sq_eq_of_L2 _ w, Fin.sum_univ_succ] at h1
          simpa [w, mulVec_single, conjTranspose_apply] using h1
        rw [hB00, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_nonneg hσ_pos.le] at hsq
        have hsum0 : ∑ j : Fin n, ‖B 0 j.succ‖ ^ 2 = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        exact fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum0 j (Finset.mem_univ j)))
      set B' : Matrix (Fin n) (Fin n) ℍ := Matrix.of fun i j ↦ B i.succ j.succ
      have hB'_norm : ‖B'‖ ≤ σ₁ := by
        rw [quatL2OpNorm_le_iff B' hσ_pos.le]
        intro y hy
        let y' : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ := WithLp.toLp 2 (Fin.cases 0 y.ofLp)
        have hy' : ‖y'‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]; simp [y', ← PiLp.norm_sq_eq_of_L2, hy]
        have hBy : ‖WithLp.toLp 2 (B *ᵥ y'.ofLp)‖ ≤ σ₁ := by
          simpa [hB_norm, hy'] using quatL2OpNorm_mulVec B y'
        refine le_trans (le_of_eq ?_) hBy
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
        have h0 : (B *ᵥ y'.ofLp) 0 = 0 := by
          simp only [mulVec, dotProduct, Fin.sum_univ_succ, y',
            Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hB0j j, zero_mul]
        have hcoord : ∀ i : Fin n, (B' *ᵥ y.ofLp) i = (B *ᵥ y'.ofLp) i.succ := fun i ↦ by
          simp [B', y', mulVec, dotProduct, Fin.sum_univ_succ]
        simp [h0, hcoord]
      obtain ⟨U', V', d', hanti', hd', hB'eq⟩ :=
        exists_unitary_mul_diagonal_mul_unitary_quaternion B'
      have hd'_le : ∀ i : Fin n, d' i ≤ σ₁ := fun i ↦ by
        have hdiag : diagonal (fun k ↦ (d' k : ℍ)) = U'.valᴴ * B' * V'.valᴴ := by
          calc diagonal (fun k ↦ (d' k : ℍ))
              = (U'.valᴴ * U'.val) * diagonal (fun k ↦ (d' k : ℍ)) * (V'.val * V'.valᴴ) := by
                  rw [← star_eq_conjTranspose U'.val, ← star_eq_conjTranspose V'.val,
                    U'.property.1, V'.property.2, one_mul, mul_one]
            _ = U'.valᴴ * B' * V'.valᴴ := by simp only [mul_assoc, hB'eq]
        have hU's : U'.valᴴ = (star U' : unitary (Matrix (Fin n) (Fin n) ℍ)).val := rfl
        have hV's : V'.valᴴ = (star V' : unitary (Matrix (Fin n) (Fin n) ℍ)).val := rfl
        have hnorm_d : ‖diagonal (fun k ↦ (d' k : ℍ))‖ ≤ σ₁ := by
          rw [hdiag, hU's, hV's, quatL2OpNorm_mul_unitary, quatL2OpNorm_unitary_mul]; exact hB'_norm
        simpa [abs_of_nonneg (hd' i)] using
          (norm_apply_le_quatL2OpNorm (diagonal (fun k ↦ (d' k : ℍ))) i i).trans hnorm_d
      set d : Fin (n + 1) → ℝ := Fin.cons σ₁ d'
      set U : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :=
        U₁ * ⟨blockOne U'.val, blockOne_mem_unitary U'.property⟩
      set V : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :=
        ⟨blockOne V'.val, blockOne_mem_unitary V'.property⟩ * star V₁
      refine ⟨U, V, d, antitone_cons hanti' hd'_le, Fin.cases hσ_pos.le hd', ?_⟩
      have hB_eq : B = blockOne U'.val * diagonal (fun i ↦ (d i : ℍ)) * blockOne V'.val := by
        have hdiag_cons :
            (fun i : Fin (n + 1) ↦ (d i : ℍ)) = Fin.cons (σ₁ : ℍ) (fun k ↦ (d' k : ℍ)) :=
          funext (Fin.cases (by simp [d]) fun k ↦ by simp [d])
        rw [hdiag_cons, blockOne_mul_diagonal_mul_blockOne, ← hB'eq]
        exact matrix_succ_ext hB00 hB0j hBi0 fun _ _ ↦ rfl
      calc A = U₁.val * B * V₁.valᴴ := by
            simp only [B, mul_assoc]
            rw [← star_eq_conjTranspose V₁.val, V₁.property.2, mul_one, ← mul_assoc U₁.val,
              ← star_eq_conjTranspose U₁.val, U₁.property.2, one_mul]
        _ = U.val * diagonal (fun i ↦ (d i : ℍ)) * V.val := by
            rw [hB_eq]; simp only [U, V, Submonoid.coe_mul, mul_assoc, Unitary.coe_star,
              star_eq_conjTranspose]

/-- Conjugate-transpose variant `A = U * diagonal d * Vᴴ` of the quaternionic singular value
decomposition. -/
theorem exists_unitary_mul_diagonal_mul_conjTranspose_unitary_quaternion {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℍ) :
    ∃ (U V : unitary (Matrix (Fin n) (Fin n) ℍ)) (d : Fin n → ℝ),
      Antitone d ∧ (∀ i, 0 ≤ d i) ∧ A = U.val * diagonal (fun i ↦ (d i : ℍ)) * V.valᴴ := by
  obtain ⟨U, V, d, hanti, hd, hA⟩ := exists_unitary_mul_diagonal_mul_unitary_quaternion A
  exact ⟨U, star V, d, hanti, hd, by simpa [Matrix.star_eq_conjTranspose] using hA⟩

/-- The `ℓ²` operator norm of a nonempty square quaternionic matrix equals its largest singular
value `d 0`. -/
theorem quatL2OpNorm_eq_svd_zero {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℍ}
    {U V : unitary (Matrix (Fin n) (Fin n) ℍ)} {d : Fin n → ℝ}
    (hanti : Antitone d) (hd : ∀ i, 0 ≤ d i)
    (hA : A = U.val * diagonal (fun i ↦ (d i : ℍ)) * V.val) : ‖A‖ = d 0 := by
  rw [hA, quatL2OpNorm_mul_unitary, quatL2OpNorm_unitary_mul, quatL2OpNorm_diagonal_real]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (hd 0)]
    exact fun i ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hd i)]; exact hanti (Fin.zero_le i)
  · simpa [Real.norm_eq_abs, abs_of_nonneg (hd 0)] using norm_le_pi_norm d 0

/-- Rank-one dyadic decomposition of `A = U * diagonal d * V` in terms of the columns of `U` and
the rows of `V`. -/
theorem eq_sum_vecMulVec_of_unitary_mul_diagonal_mul_unitary {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ} {U V : unitary (Matrix (Fin n) (Fin n) ℍ)} {d : Fin n → ℝ}
    (hA : A = U.val * diagonal (fun i ↦ (d i : ℍ)) * V.val) :
    A = ∑ i : Fin n, (d i : ℍ) • vecMulVec (U.val.col i) (V.val.row i) := by
  rw [hA]
  refine Matrix.ext fun r s ↦ ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.col_apply, Matrix.row_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, ← Quaternion.coe_mul_eq_smul]

/-- Rank-one dyadic decomposition of `A = U * diagonal d * Vᴴ` in terms of the columns of `U`
and the conjugate columns of `V`. -/
theorem eq_sum_vecMulVec_of_unitary_mul_diagonal_mul_conjTranspose_unitary {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℍ} {U V : unitary (Matrix (Fin n) (Fin n) ℍ)} {d : Fin n → ℝ}
    (hA : A = U.val * diagonal (fun i ↦ (d i : ℍ)) * V.valᴴ) :
    A = ∑ i : Fin n, (d i : ℍ) • vecMulVec (U.val.col i) (star (V.val.col i)) := by
  have h := eq_sum_vecMulVec_of_unitary_mul_diagonal_mul_unitary
    (U := U) (V := star V) (d := d) (by simpa [Matrix.star_eq_conjTranspose] using hA)
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 2

end QuaternionicSVD

end Matrix

end
