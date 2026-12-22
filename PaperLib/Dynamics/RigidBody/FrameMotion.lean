module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Data.Matrix.DotProduct

/-!
# Moving-Frame Kinematics on $\mathrm{SO}(3)$ and Relative Equilibria

Coordinate-free and matrix kinematics for moving orthonormal frames $R(t) \in \mathrm{SO}(3)$ on
$\mathbb{R}^3$, reusing `TauCeti.crossProductMatrix`, `Dynamics.skewAxialVec`, and
`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`:

1. **Hat-map conjugation and matrix exponential in $\mathrm{SO}(3)$**: conjugation equivariance
   $R \widehat{u} R^\top = \widehat{R u}$ over any commutative ring, preservation of
   $\mathrm{SO}(n)$ by skew-symmetric matrix exponentials via
   `Matrix.exp_mem_specialOrthogonalGroup_of_mem_so`, and entrywise exponential derivatives.
2. **Body and spatial angular velocities**: `Dynamics.bodySkewMat`, `Dynamics.spatialSkewMat`,
   `Dynamics.bodyAngularVel`, `Dynamics.spatialAngularVel`, and `Dynamics.matrixEntryDeriv`;
   skew-symmetry of $R^\top \dot{R}$ and $\dot{R} R^\top$ along orthogonal curves and
   $\omega(t) = R(t)\,\Omega(t)$.
3. **Moving-frame transport identities**: first- and second-order transport formulas
   $\dot{q} = R(\dot{Q} + \Omega \times Q)$ and
   $\ddot{q} = R(\ddot{Q} + 2\Omega \times \dot{Q} + \dot{\Omega} \times Q +
   \Omega \times (\Omega \times Q))$, rigid-body specializations, and the Jacobi cross-product
   identity $Q \times (\Omega \times (\Omega \times Q)) =
   \Omega \times (Q \times (\Omega \times Q))$.
4. **Rigid motions, relative equilibria, and frame reconstruction**:
   `Dynamics.IsRigidMotionOn`, `Dynamics.IsRigidMotion`, `Dynamics.IsRelativeEquilibrium`,
   exponential integration for constant body or spatial angular velocity, explicit Gram–Schmidt
   $\mathrm{SO}(3)$ frame reconstruction and $C^2$ frame lift for non-collinear rigid motions
   (`Dynamics.frameOfNoncollinear`), and pure-kinematic integration for collinear rigid motions
   with constant angular momentum.
5. **Nontriviality and sharpness witnesses**: positive and negative witnesses for
   `Dynamics.IsRigidMotion`, `Dynamics.IsRelativeEquilibrium`, and skew-symmetry of
   $R^\top \dot{R}$.

## Main declarations

- `Dynamics.transpose_mem_specialOrthogonalGroup`,
  `Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup`,
  `Dynamics.transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup`,
  `Dynamics.skewAxialVec_conj_of_mem_specialOrthogonalGroup`,
  `Dynamics.skewAxialVec_transpose_conj_of_mem_specialOrthogonalGroup`,
  `Dynamics.exp_mem_specialOrthogonalGroup_of_transpose_eq_neg`,
  `Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup`,
  `Dynamics.hasDerivAt_exp_smul_entry`, `Dynamics.hasDerivAt_exp_smul_crossProductMatrix_mulVec`
- `Dynamics.bodySkewMat`, `Dynamics.spatialSkewMat`, `Dynamics.bodyAngularVel`,
  `Dynamics.spatialAngularVel`, `Dynamics.matrixEntryDeriv`,
  `Dynamics.transpose_bodySkewMat_eq_neg`, `Dynamics.transpose_spatialSkewMat_eq_neg`,
  `Dynamics.crossProductMatrix_bodyAngularVel`, `Dynamics.crossProductMatrix_spatialAngularVel`,
  `Dynamics.spatialAngularVel_eq_mulVec_bodyAngularVel`
- `Dynamics.hasDerivAt_cross`, `Dynamics.hasDerivAt_dotProduct`, `Dynamics.hasDerivAt_const_mulVec`,
  `Dynamics.hasDerivAt_mulVec_of_bodyAngularVel`,
  `Dynamics.hasDerivAt_second_mulVec_of_bodyAngularVel`,
  `Dynamics.hasDerivAt_rigidBody_vel`, `Dynamics.hasDerivAt_rigidBody_accel`,
  `Dynamics.cross_cross_cross_eq_cross_cross`
- `Dynamics.IsRigidMotionOn`, `Dynamics.IsRigidMotion`, `Dynamics.IsRelativeEquilibrium`,
  `Dynamics.eq_mul_exp_of_deriv_eq_mul_const`, `Dynamics.eq_exp_mul_of_deriv_eq_const_mul`,
  `Dynamics.isRelativeEquilibrium_of_bodyAngularVel_const`,
  `Dynamics.isRigidMotion_of_isRelativeEquilibrium`,
  `Dynamics.eq_dotProduct_smul_of_cross_eq_zero`,
  `Dynamics.frameOfNoncollinear`, `Dynamics.frameOfNoncollinear_mem_specialOrthogonalGroup`,
  `Dynamics.exists_specialOrthogonal_frame_of_isRigidMotionOn`,
  `Dynamics.exists_specialOrthogonal_frame_c2_of_isRigidMotionOn`,
  `Dynamics.exists_specialOrthogonal_frame_c2_of_isRigidMotion`,
  `Dynamics.eq_exp_mulVec_of_hasDerivAt_cross`,
  `Dynamics.eq_exp_mulVec_of_unit_cross_deriv_eq_const`,
  `Dynamics.isRelativeEquilibrium_of_collinear_c1_rigidMotion`
- Witnesses: `Dynamics.isRigidMotion_and_isRelativeEquilibrium_exp`,
  `Dynamics.exists_isRelativeEquilibrium_nonconst`,
  `Dynamics.not_isRigidMotion_radialScaling`, `Dynamics.not_transpose_bodySkewMat_scaling`

## References

* Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu, *Equivalence of Rigid Motions and
  Relative Equilibria in the N-Body Problem on the Two-Sphere*, arXiv:2409.16545 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Dynamics

namespace Dynamics

open Matrix
open scoped Matrix

/-! ### 1. Hat-map conjugation and skew-symmetric matrix exponentials -/

section HatConjugation

variable {S : Type*} [CommRing S]

/-- The transpose of a special orthogonal matrix lies in `SO(n)`. -/
theorem transpose_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n S} (hR : R ∈ Matrix.specialOrthogonalGroup n S) :
    Rᵀ ∈ Matrix.specialOrthogonalGroup n S := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
    Matrix.transpose_transpose, Matrix.det_transpose]
  exact ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, hR.2⟩

/-- **Hat-map conjugation under `SO(3)`**: for `R ∈ SO(3)` and `u ∈ S³`,
`R * û * Rᵀ = (R *ᵥ u)^`. -/
theorem crossProductMatrix_conj_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) S}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) S) (u : Fin 3 → S) :
    R * TauCeti.crossProductMatrix S u * Rᵀ = TauCeti.crossProductMatrix S (R *ᵥ u) :=
  TauCeti.mul_crossProductMatrix_mul_transpose hR u

/-- Inverse-oriented **hat-map conjugation under `SO(3)`**: `Rᵀ * û * R = (Rᵀ *ᵥ u)^`. -/
theorem transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) S} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) S)
    (u : Fin 3 → S) :
    Rᵀ * TauCeti.crossProductMatrix S u * R = TauCeti.crossProductMatrix S (Rᵀ *ᵥ u) := by
  simpa only [Matrix.transpose_transpose] using
    crossProductMatrix_conj_of_mem_specialOrthogonalGroup
      (transpose_mem_specialOrthogonalGroup hR) u

/-- Axial-vector conjugation under `SO(3)`: if `Aᵀ = -A`, then
`skewAxialVec (R * A * Rᵀ) = R *ᵥ skewAxialVec A`. -/
theorem skewAxialVec_conj_of_mem_specialOrthogonalGroup [IsDomain S] [CharZero S]
    {R A : Matrix (Fin 3) (Fin 3) S} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) S)
    (hA : Aᵀ = -A) : skewAxialVec (R * A * Rᵀ) = R *ᵥ skewAxialVec A := by
  conv_lhs => rw [crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA,
    crossProductMatrix_conj_of_mem_specialOrthogonalGroup hR]
  exact skewAxialVec_crossProductMatrix _

/-- Inverse-oriented axial-vector conjugation under `SO(3)`: if `Aᵀ = -A`, then
`skewAxialVec (Rᵀ * A * R) = Rᵀ *ᵥ skewAxialVec A`. -/
theorem skewAxialVec_transpose_conj_of_mem_specialOrthogonalGroup [IsDomain S] [CharZero S]
    {R A : Matrix (Fin 3) (Fin 3) S} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) S)
    (hA : Aᵀ = -A) : skewAxialVec (Rᵀ * A * R) = Rᵀ *ᵥ skewAxialVec A := by
  conv_lhs => rw [crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA,
    transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup hR]
  exact skewAxialVec_crossProductMatrix _

end HatConjugation

section MatrixExponentialSO

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix exponential of any real skew-symmetric matrix lies in `SO(n)`. -/
theorem exp_mem_specialOrthogonalGroup_of_transpose_eq_neg {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    NormedSpace.exp A ∈ Matrix.specialOrthogonalGroup n ℝ :=
  Matrix.exp_mem_specialOrthogonalGroup_of_mem_so A ((LieAlgebra.Orthogonal.mem_so n ℝ A).mpr hA)

/-- For every `ω : Fin 3 → ℝ` and `t : ℝ`, `exp (t • ω^)` lies in `SO(3)`. -/
theorem exp_crossProductMatrix_mem_specialOrthogonalGroup (t : ℝ) (ω : Fin 3 → ℝ) :
    NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  exp_mem_specialOrthogonalGroup_of_transpose_eq_neg <| by
    rw [Matrix.transpose_smul, TauCeti.transpose_crossProductMatrix, smul_neg]

private def entryCLM (n : Type*) (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j, cont := continuous_id.matrix_elem i j }

/-- Entrywise derivative of `s ↦ NormedSpace.exp (s • A)` (right-multiplication form). -/
theorem hasDerivAt_exp_smul_entry (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) ((NormedSpace.exp (t • A) * A) i j) t :=
  open scoped Matrix.Norms.Operator in
  (entryCLM n i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)

private lemma hasDerivAt_exp_smul_entry' (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) ((A * NormedSpace.exp (t • A)) i j) t :=
  open scoped Matrix.Norms.Operator in
  (entryCLM n i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)

/-- Vector orbit derivative for a constant angular velocity `ω`:
`s ↦ exp (s • ω^) *ᵥ v` has derivative `ω ⨯₃ (exp (t • ω^) *ᵥ v)` at `t`. -/
theorem hasDerivAt_exp_smul_crossProductMatrix_mulVec (ω v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ ω) *ᵥ v)
      (ω ⨯₃ (NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ v)) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_exp_smul_entry' (TauCeti.crossProductMatrix ℝ ω) t i j).mul_const (v j)).congr_deriv
      ?_
  change ((TauCeti.crossProductMatrix ℝ ω *
      NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω)) *ᵥ v) i = _
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]

end MatrixExponentialSO

/-! ### 2. Body and spatial angular velocities on `SO(3)` -/

section AngularVelocity

/-- The body-frame angular-velocity skew matrix `Rᵀ * R'` associated to an attitude matrix `R`
and its time derivative `R'`. For `R ∈ O(3)`, this equals `R⁻¹ * R'`. -/
def bodySkewMat (R R' : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Rᵀ * R'

theorem bodySkewMat_def (R R' : Matrix (Fin 3) (Fin 3) ℝ) :
    bodySkewMat R R' = Rᵀ * R' := rfl

@[simp, grind =]
theorem bodySkewMat_apply (R R' : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    bodySkewMat R R' i j = (Rᵀ * R') i j := rfl

/-- The spatial-frame angular-velocity skew matrix `R' * Rᵀ` associated to an attitude matrix `R`
and its time derivative `R'`. For `R ∈ O(3)`, this equals `R' * R⁻¹`. -/
def spatialSkewMat (R R' : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := R' * Rᵀ

theorem spatialSkewMat_def (R R' : Matrix (Fin 3) (Fin 3) ℝ) :
    spatialSkewMat R R' = R' * Rᵀ := rfl

@[simp, grind =]
theorem spatialSkewMat_apply (R R' : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    spatialSkewMat R R' i j = (R' * Rᵀ) i j := rfl

/-- For `R ∈ O(3)`, `bodySkewMat R R' = R⁻¹ * R'`. -/
theorem bodySkewMat_eq_inv_mul {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : bodySkewMat R R' = R⁻¹ * R' := by
  rw [bodySkewMat_def, Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff _ _).mp hR)]

/-- For `R ∈ O(3)`, `spatialSkewMat R R' = R' * R⁻¹`. -/
theorem spatialSkewMat_eq_mul_inv {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : spatialSkewMat R R' = R' * R⁻¹ := by
  rw [spatialSkewMat_def, Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff _ _).mp hR)]

/-- The body angular velocity vector `Ω = (Rᵀ * R')^∨ = (R⁻¹ * R')^∨`. -/
def bodyAngularVel (R R' : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  skewAxialVec (bodySkewMat R R')

theorem bodyAngularVel_def (R R' : Matrix (Fin 3) (Fin 3) ℝ) :
    bodyAngularVel R R' = skewAxialVec (bodySkewMat R R') := rfl

@[simp, grind =]
theorem bodyAngularVel_apply (R R' : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    bodyAngularVel R R' i = skewAxialVec (bodySkewMat R R') i := rfl

/-- The spatial angular velocity vector `ω = (R' * Rᵀ)^∨ = (R' * R⁻¹)^∨`. -/
def spatialAngularVel (R R' : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  skewAxialVec (spatialSkewMat R R')

theorem spatialAngularVel_def (R R' : Matrix (Fin 3) (Fin 3) ℝ) :
    spatialAngularVel R R' = skewAxialVec (spatialSkewMat R R') := rfl

@[simp, grind =]
theorem spatialAngularVel_apply (R R' : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    spatialAngularVel R R' i = skewAxialVec (spatialSkewMat R R') i := rfl

/-- Entrywise derivative matrix `(d/dt) R(t)` of a matrix-valued curve `R : ℝ → Matrix m n ℝ`. -/
noncomputable def matrixEntryDeriv {m n : Type*} (R : ℝ → Matrix m n ℝ) (t : ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ R s i j) t

theorem matrixEntryDeriv_def {m n : Type*} (R : ℝ → Matrix m n ℝ) (t : ℝ) :
    matrixEntryDeriv R t = Matrix.of fun i j ↦ deriv (fun s ↦ R s i j) t := rfl

@[simp, grind =]
theorem matrixEntryDeriv_apply {m n : Type*} (R : ℝ → Matrix m n ℝ) (t : ℝ) (i : m) (j : n) :
    matrixEntryDeriv R t i j = deriv (fun s ↦ R s i j) t := rfl

/-- If `R` has entrywise derivative `R'` at `t`, then `matrixEntryDeriv R t = R'`. -/
theorem matrixEntryDeriv_eq {m n : Type*} {R : ℝ → Matrix m n ℝ} {R' : Matrix m n ℝ} {t : ℝ}
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) : matrixEntryDeriv R t = R' := by
  ext i j; exact (hR i j).deriv

private lemma hasDerivAt_transpose_mul_entry {m n : Type*} [Fintype m]
    {A B : ℝ → Matrix m n ℝ} {A' B' : Matrix m n ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i j : n) :
    HasDerivAt (fun s ↦ ((A s)ᵀ * B s) i j) ((A'ᵀ * B t + (A t)ᵀ * B') i j) t := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine (HasDerivAt.fun_sum fun k _ ↦ (hA k i).mul (hB k j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_self_mul_transpose_entry {n : Type*} [Fintype n]
    {R : ℝ → Matrix n n ℝ} {R' : Matrix n n ℝ} {t : ℝ}
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) (i j : n) :
    HasDerivAt (fun s ↦ (R s * (R s)ᵀ) i j) ((R' * (R t)ᵀ + R t * R'ᵀ) i j) t := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine (HasDerivAt.fun_sum fun k _ ↦ (hR i k).mul (hR j k)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]

/-- **Skew-symmetry of `Rᵀ * R'`**: if `R(s)ᵀ * R(s) = 1` near `t` and `R` has entrywise
derivative `R'` at `t`, then `(R(t)ᵀ * R')ᵀ = -(R(t)ᵀ * R')`. -/
theorem transpose_bodySkewMat_eq_neg {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, (R s)ᵀ * R s = 1)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    (bodySkewMat (R t) R')ᵀ = -bodySkewMat (R t) R' := by
  rw [eq_neg_iff_add_eq_zero, bodySkewMat_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i j
  have hzero : HasDerivAt (fun s ↦ ((R s)ᵀ * R s) i j) 0 t :=
    (hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq
      (hO.mono fun _ hs ↦ congrFun (congrFun hs i) j)
  exact (hasDerivAt_transpose_mul_entry hR hR i j).unique hzero

/-- **Skew-symmetry of `R' * Rᵀ`**: if `R(s) * R(s)ᵀ = 1` near `t` and `R` has entrywise
derivative `R'` at `t`, then `(R' * R(t)ᵀ)ᵀ = -(R' * R(t)ᵀ)`. -/
theorem transpose_spatialSkewMat_eq_neg {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s * (R s)ᵀ = 1)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    (spatialSkewMat (R t) R')ᵀ = -spatialSkewMat (R t) R' := by
  rw [eq_neg_iff_add_eq_zero, spatialSkewMat_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    add_comm]
  ext i j
  have hzero : HasDerivAt (fun s ↦ (R s * (R s)ᵀ) i j) 0 t :=
    (hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq
      (hO.mono fun _ hs ↦ congrFun (congrFun hs i) j)
  exact (hasDerivAt_self_mul_transpose_entry hR i j).unique hzero

/-- Skew-symmetry of `Rᵀ * R'` along any globally orthogonal curve `R : ℝ → O(3)`. -/
theorem transpose_bodySkewMat_eq_neg_of_mem {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    (bodySkewMat (R t) R')ᵀ = -bodySkewMat (R t) R' :=
  transpose_bodySkewMat_eq_neg
    (Filter.Eventually.of_forall fun s ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp (hO s)) hR

/-- Skew-symmetry of `R' * Rᵀ` along any globally orthogonal curve `R : ℝ → O(3)`. -/
theorem transpose_spatialSkewMat_eq_neg_of_mem {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    (spatialSkewMat (R t) R')ᵀ = -spatialSkewMat (R t) R' :=
  transpose_spatialSkewMat_eq_neg
    (Filter.Eventually.of_forall fun s ↦ (Matrix.mem_orthogonalGroup_iff _ _).mp (hO s)) hR

/-- Along an orthogonal curve, `(bodyAngularVel (R t) R')^ = R(t)ᵀ * R'`. -/
theorem crossProductMatrix_bodyAngularVel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, (R s)ᵀ * R s = 1)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    TauCeti.crossProductMatrix ℝ (bodyAngularVel (R t) R') = bodySkewMat (R t) R' :=
  (crossProductMatrix_skewAxialVec_of_transpose_eq_neg (transpose_bodySkewMat_eq_neg hO hR)).symm

/-- Along an orthogonal curve, `(spatialAngularVel (R t) R')^ = R' * R(t)ᵀ`. -/
theorem crossProductMatrix_spatialAngularVel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s * (R s)ᵀ = 1)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    TauCeti.crossProductMatrix ℝ (spatialAngularVel (R t) R') = spatialSkewMat (R t) R' :=
  (crossProductMatrix_skewAxialVec_of_transpose_eq_neg
    (transpose_spatialSkewMat_eq_neg hO hR)).symm

/-- Reconstruction of `R'` from body angular velocity:
`R' = R(t) * (bodyAngularVel (R t) R')^`. -/
theorem eq_mul_crossProductMatrix_bodyAngularVel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    R' = R t * TauCeti.crossProductMatrix ℝ (bodyAngularVel (R t) R') := by
  have h1 : R t * (R t)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hO.self_of_nhds
  rw [crossProductMatrix_bodyAngularVel
      (hO.mono fun _ hs ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp hs) hR,
    bodySkewMat_def, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- Reconstruction of `R'` from spatial angular velocity:
`R' = (spatialAngularVel (R t) R')^ * R(t)`. -/
theorem eq_crossProductMatrix_spatialAngularVel_mul {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    R' = TauCeti.crossProductMatrix ℝ (spatialAngularVel (R t) R') * R t := by
  have h1 : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hO.self_of_nhds
  rw [crossProductMatrix_spatialAngularVel
      (hO.mono fun _ hs ↦ (Matrix.mem_orthogonalGroup_iff _ _).mp hs) hR,
    spatialSkewMat_def, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **Spatial vs. body angular velocity**: along a differentiable `SO(3)` curve,
`spatialAngularVel (R t) R' = R(t) *ᵥ bodyAngularVel (R t) R'`. -/
theorem spatialAngularVel_eq_mulVec_bodyAngularVel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hSO : ∀ᶠ s in nhds t, R s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    spatialAngularVel (R t) R' = R t *ᵥ bodyAngularVel (R t) R' := by
  have hO := hSO.mono fun _ hs ↦ hs.1
  have h1 : R t * (R t)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hO.self_of_nhds
  have hconj : spatialSkewMat (R t) R' = R t * bodySkewMat (R t) R' * (R t)ᵀ := by
    rw [spatialSkewMat_def, bodySkewMat_def]
    calc R' * (R t)ᵀ = (R t * (R t)ᵀ) * R' * (R t)ᵀ := by rw [h1, Matrix.one_mul]
      _ = R t * ((R t)ᵀ * R') * (R t)ᵀ := by simp only [Matrix.mul_assoc]
  rw [spatialAngularVel_def, bodyAngularVel_def, hconj]
  exact skewAxialVec_conj_of_mem_specialOrthogonalGroup hSO.self_of_nhds
    (transpose_bodySkewMat_eq_neg
      (hO.mono fun _ hs ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp hs) hR)

/-- Inverse relation: `bodyAngularVel (R t) R' = (R t)ᵀ *ᵥ spatialAngularVel (R t) R'`. -/
theorem bodyAngularVel_eq_transpose_mulVec_spatialAngularVel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hSO : ∀ᶠ s in nhds t, R s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    bodyAngularVel (R t) R' = (R t)ᵀ *ᵥ spatialAngularVel (R t) R' := by
  rw [spatialAngularVel_eq_mulVec_bodyAngularVel hSO hR, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp hSO.self_of_nhds.1, Matrix.one_mulVec]

/-- If `R ∈ O(3)` and `R' = R * Ω^`, then `bodyAngularVel R R' = Ω`. -/
theorem bodyAngularVel_of_eq_mul_crossProductMatrix {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : Fin 3 → ℝ} (hO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR' : R' = R * TauCeti.crossProductMatrix ℝ Ω) : bodyAngularVel R R' = Ω := by
  rw [bodyAngularVel_def, bodySkewMat_def, hR', ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp hO, Matrix.one_mul, skewAxialVec_crossProductMatrix]

/-- If `R ∈ O(3)` and `R' = ω^ * R`, then `spatialAngularVel R R' = ω`. -/
theorem spatialAngularVel_of_eq_crossProductMatrix_mul {R R' : Matrix (Fin 3) (Fin 3) ℝ}
    {ω : Fin 3 → ℝ} (hO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR' : R' = TauCeti.crossProductMatrix ℝ ω * R) : spatialAngularVel R R' = ω := by
  rw [spatialAngularVel_def, spatialSkewMat_def, hR', Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hO, Matrix.mul_one, skewAxialVec_crossProductMatrix]

end AngularVelocity

/-! ### 3. Moving-frame kinematic transport identities -/

section KinematicTransport

/-- Product rule for the cross product `u s ⨯₃ v s` of two differentiable curves in `ℝ³`. -/
theorem hasDerivAt_cross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⨯₃ v s) (u' ⨯₃ v t + u t ⨯₃ v') t := by
  have hui := hasDerivAt_pi.mp hu
  have hvi := hasDerivAt_pi.mp hv
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  match k with
  | 0 => exact (((hui 1).mul (hvi 2)).sub ((hui 2).mul (hvi 1))).congr_deriv (by
      rw [Pi.add_apply, cross_apply, cross_apply]; dsimp; ring)
  | 1 => exact (((hui 2).mul (hvi 0)).sub ((hui 0).mul (hvi 2))).congr_deriv (by
      rw [Pi.add_apply, cross_apply, cross_apply]; dsimp; ring)
  | 2 => exact (((hui 0).mul (hvi 1)).sub ((hui 1).mul (hvi 0))).congr_deriv (by
      rw [Pi.add_apply, cross_apply, cross_apply]; dsimp; ring)

/-- Product rule for the dot product `u s ⬝ᵥ v s` of two differentiable vector curves. -/
theorem hasDerivAt_dotProduct {n : Type*} [Fintype n] {u v : ℝ → n → ℝ} {u' v' : n → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hui := hasDerivAt_pi.mp hu
  have hvi := hasDerivAt_pi.mp hv
  simp only [dotProduct]
  refine (HasDerivAt.fun_sum fun i _ ↦ (hui i).mul (hvi i)).congr_deriv ?_
  rw [Finset.sum_add_distrib]

/-- Product rule for a matrix curve `R` acting on a vector curve `Q`:
`s ↦ R(s) *ᵥ Q(s)` has derivative `R(t) *ᵥ Q' + R' *ᵥ Q(t)` at `t`. -/
theorem hasDerivAt_mulVec_frame {m n : Type*} [Fintype n]
    {R : ℝ → Matrix m n ℝ} {R' : Matrix m n ℝ} {Q : ℝ → n → ℝ} {Q' : n → ℝ} {t : ℝ}
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t)
    (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s ↦ R s *ᵥ Q s) (R t *ᵥ Q' + R' *ᵥ Q t) t := by
  rw [hasDerivAt_pi]
  intro i
  have hQc := hasDerivAt_pi.mp hQ
  simp only [Matrix.mulVec, dotProduct]
  refine (HasDerivAt.fun_sum fun j _ ↦ (hR i j).mul (hQc j)).congr_deriv ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_comm]

/-- Derivative of a constant matrix `M` acting on a differentiable vector curve `v`. -/
theorem hasDerivAt_const_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {v : ℝ → n → ℝ} {v' : n → ℝ} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M *ᵥ v s) (M *ᵥ v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hvi := hasDerivAt_pi.mp hv
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hvi j).const_mul (M i j)

/-- **First-order moving-frame transport**: if `R(t) * R(t)ᵀ = 1` and `R(t)ᵀ * R' = Ω^`, then
`s ↦ R(s) *ᵥ Q(s)` has derivative `R(t) *ᵥ (Q' + Ω ⨯₃ Q(t))` at `t`. -/
theorem hasDerivAt_mulVec_of_bodySkewMat_eq {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {Q : ℝ → Fin 3 → ℝ} {Q' Ω : Fin 3 → ℝ} {t : ℝ}
    (hO : R t * (R t)ᵀ = 1) (hSkew : (R t)ᵀ * R' = TauCeti.crossProductMatrix ℝ Ω)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s ↦ R s *ᵥ Q s) (R t *ᵥ (Q' + Ω ⨯₃ Q t)) t := by
  refine (hasDerivAt_mulVec_frame hR hQ).congr_deriv ?_
  have hR' : R' = R t * TauCeti.crossProductMatrix ℝ Ω := by
    rw [← hSkew, ← Matrix.mul_assoc, hO, Matrix.one_mul]
  rw [hR', ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_add]

/-- **First-order moving-frame transport along an orthogonal curve**:
`q'(t) = R(t) *ᵥ (Q'(t) + Ω(t) ⨯₃ Q(t))` where `Ω(t) = bodyAngularVel (R t) R'`. -/
theorem hasDerivAt_mulVec_of_bodyAngularVel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {Q : ℝ → Fin 3 → ℝ} {Q' : Fin 3 → ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun s ↦ R s *ᵥ Q s) (R t *ᵥ (Q' + bodyAngularVel (R t) R' ⨯₃ Q t)) t :=
  hasDerivAt_mulVec_of_bodySkewMat_eq
    ((Matrix.mem_orthogonalGroup_iff _ _).mp hO.self_of_nhds)
    (crossProductMatrix_bodyAngularVel
      (hO.mono fun _ hs ↦ (Matrix.mem_orthogonalGroup_iff' _ _).mp hs) hR).symm hR hQ

/-- **Second-order moving-frame transport**:
`(d/dt)(R(t) *ᵥ (Q'(t) + Ω(t) ⨯₃ Q(t))) =
R(t) *ᵥ (Q'' + 2 • (Ω(t) ⨯₃ Q'(t)) + Ω' ⨯₃ Q(t) + Ω(t) ⨯₃ (Ω(t) ⨯₃ Q(t)))`. -/
theorem hasDerivAt_second_mulVec_of_bodyAngularVel
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ}
    {Q Q' Ω : ℝ → Fin 3 → ℝ} {Q'' Ω' : Fin 3 → ℝ} {t : ℝ}
    (hO : R t * (R t)ᵀ = 1) (hSkew : (R t)ᵀ * R' = TauCeti.crossProductMatrix ℝ (Ω t))
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t)
    (hQ : HasDerivAt Q (Q' t) t) (hQ' : HasDerivAt Q' Q'' t) (hΩ : HasDerivAt Ω Ω' t) :
    HasDerivAt (fun s ↦ R s *ᵥ (Q' s + Ω s ⨯₃ Q s))
      (R t *ᵥ (Q'' + (2 : ℝ) • (Ω t ⨯₃ Q' t) + Ω' ⨯₃ Q t + Ω t ⨯₃ (Ω t ⨯₃ Q t))) t := by
  refine (hasDerivAt_mulVec_of_bodySkewMat_eq hO hSkew hR
    (hQ'.fun_add (hasDerivAt_cross hΩ hQ))).congr_deriv ?_
  congr 1
  simp only [map_add, two_smul]
  abel

/-- **Rigid-body velocity formula** (constant body vector `Q₀`):
`q'(t) = R(t) *ᵥ (Ω ⨯₃ Q₀) = ω ⨯₃ (R(t) *ᵥ Q₀)`. -/
theorem hasDerivAt_rigidBody_vel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {Q₀ : Fin 3 → ℝ} {t : ℝ}
    (hSO : ∀ᶠ s in nhds t, R s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) :
    HasDerivAt (fun s ↦ R s *ᵥ Q₀) (R t *ᵥ (bodyAngularVel (R t) R' ⨯₃ Q₀)) t ∧
      HasDerivAt (fun s ↦ R s *ᵥ Q₀) (spatialAngularVel (R t) R' ⨯₃ (R t *ᵥ Q₀)) t := by
  have hv := hasDerivAt_mulVec_of_bodyAngularVel (hSO.mono fun _ hs ↦ hs.1) hR
    (hasDerivAt_const t Q₀)
  simp only [zero_add] at hv
  refine ⟨hv, hv.congr_deriv ?_⟩
  rw [spatialAngularVel_eq_mulVec_bodyAngularVel hSO hR,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hSO.self_of_nhds]

/-- **Rigid-body acceleration formula** (constant body vector `Q₀`):
`q''(t) = R(t) *ᵥ (Ω'(t) ⨯₃ Q₀ + Ω(t) ⨯₃ (Ω(t) ⨯₃ Q₀))`. -/
theorem hasDerivAt_rigidBody_accel {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ} {Ω' Q₀ : Fin 3 → ℝ} {t : ℝ}
    (hO : R t * (R t)ᵀ = 1) (hSkew : (R t)ᵀ * R' = TauCeti.crossProductMatrix ℝ (Ω t))
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t) (hΩ : HasDerivAt Ω Ω' t) :
    HasDerivAt (fun s ↦ R s *ᵥ (Ω s ⨯₃ Q₀))
      (R t *ᵥ (Ω' ⨯₃ Q₀ + Ω t ⨯₃ (Ω t ⨯₃ Q₀))) t := by
  have h := hasDerivAt_second_mulVec_of_bodyAngularVel hO hSkew hR (hasDerivAt_const t Q₀)
    (hasDerivAt_const t (0 : Fin 3 → ℝ)) hΩ
  simpa only [zero_add, LinearMap.map_zero, smul_zero, add_zero] using h

/-- **Jacobi cross-product identity for rigid-body acceleration**:
`Q ⨯₃ (Ω ⨯₃ (Ω ⨯₃ Q)) = Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q))` over any commutative ring. -/
theorem cross_cross_cross_eq_cross_cross {S : Type*} [CommRing S] (Q Ω : Fin 3 → S) :
    Q ⨯₃ (Ω ⨯₃ (Ω ⨯₃ Q)) = Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q)) := by
  have hjac := jacobi_cross Q Ω (Ω ⨯₃ Q)
  have hlast : (Ω ⨯₃ Q) ⨯₃ (Q ⨯₃ Ω) = 0 := by
    rw [← cross_anticomm Ω Q, map_neg, cross_self, neg_zero]
  have hmid : Ω ⨯₃ ((Ω ⨯₃ Q) ⨯₃ Q) = -(Ω ⨯₃ (Q ⨯₃ (Ω ⨯₃ Q))) := by
    rw [← cross_anticomm Q (Ω ⨯₃ Q), map_neg]
  rw [hlast, add_zero, hmid] at hjac
  exact add_neg_eq_zero.mp hjac

end KinematicTransport

/-! ### 4. Rigid motions, relative equilibria, and frame reconstruction -/

section RigidMotionAndRelativeEquilibrium

/-- A configuration curve `q : ℝ → ι → Fin 3 → ℝ` is a **rigid motion** on `S ⊆ ℝ` if every
Gram inner product `q(s, i) ⬝ᵥ q(s, j)` is constant across `s ∈ S`. -/
def IsRigidMotionOn {ι : Type*} (S : Set ℝ) (q : ℝ → ι → Fin 3 → ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ i j, q s i ⬝ᵥ q s j = q t i ⬝ᵥ q t j

theorem isRigidMotionOn_def {ι : Type*} (S : Set ℝ) (q : ℝ → ι → Fin 3 → ℝ) :
    IsRigidMotionOn S q = (∀ s ∈ S, ∀ t ∈ S, ∀ i j, q s i ⬝ᵥ q s j = q t i ⬝ᵥ q t j) := rfl

@[simp, grind =]
theorem isRigidMotionOn_iff {ι : Type*} {S : Set ℝ} {q : ℝ → ι → Fin 3 → ℝ} :
    IsRigidMotionOn S q ↔ ∀ s ∈ S, ∀ t ∈ S, ∀ i j, q s i ⬝ᵥ q s j = q t i ⬝ᵥ q t j := Iff.rfl

/-- A global **rigid motion** on `ℝ` (`IsRigidMotionOn Set.univ q`). -/
def IsRigidMotion {ι : Type*} (q : ℝ → ι → Fin 3 → ℝ) : Prop :=
  IsRigidMotionOn Set.univ q

theorem isRigidMotion_def {ι : Type*} (q : ℝ → ι → Fin 3 → ℝ) :
    IsRigidMotion q = IsRigidMotionOn Set.univ q := rfl

@[simp, grind =]
theorem isRigidMotion_iff {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ} :
    IsRigidMotion q ↔ ∀ s t : ℝ, ∀ i j, q s i ⬝ᵥ q s j = q t i ⬝ᵥ q t j := by
  simp [isRigidMotion_def]

/-- Any motion of the form `q(t, i) = R(t) *ᵥ Q(i)` with `R(t) ∈ O(3)` is a rigid motion. -/
theorem isRigidMotionOn_of_orthogonal {ι : Type*} {S : Set ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hO : ∀ t ∈ S, R t ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (Q : ι → Fin 3 → ℝ) : IsRigidMotionOn S (fun t i ↦ R t *ᵥ Q i) := by
  intro s hs t ht i j
  have h1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hO s hs)
  have h2 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hO t ht)
  simp only [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h1, h2,
    Matrix.one_mulVec]

/-- A configuration curve `q : ℝ → ι → Fin 3 → ℝ` is a **relative equilibrium** if there exists a
constant angular velocity `ω : Fin 3 → ℝ` such that `q(t, i) = exp(t • ω^) *ᵥ q(0, i)`. -/
def IsRelativeEquilibrium {ι : Type*} (q : ℝ → ι → Fin 3 → ℝ) : Prop :=
  ∃ ω : Fin 3 → ℝ, ∀ t i,
    q t i = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ q 0 i

theorem isRelativeEquilibrium_def {ι : Type*} (q : ℝ → ι → Fin 3 → ℝ) :
    IsRelativeEquilibrium q =
      (∃ ω : Fin 3 → ℝ, ∀ t i,
        q t i = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ q 0 i) := rfl

@[simp, grind =]
theorem isRelativeEquilibrium_iff {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ} :
    IsRelativeEquilibrium q ↔
      ∃ ω : Fin 3 → ℝ, ∀ t i,
        q t i = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ q 0 i := Iff.rfl

/-- Equivalence between `IsRelativeEquilibrium` and skew-symmetric matrix exponential form
`q(t, i) = exp(t • ξ) *ᵥ q(0, i)` with `ξᵀ = -ξ`. -/
theorem isRelativeEquilibrium_iff_exists_skew {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ} :
    IsRelativeEquilibrium q ↔
      ∃ ξ : Matrix (Fin 3) (Fin 3) ℝ, ξᵀ = -ξ ∧
        ∀ t i, q t i = NormedSpace.exp (t • ξ) *ᵥ q 0 i :=
  ⟨fun ⟨ω, hω⟩ ↦ ⟨TauCeti.crossProductMatrix ℝ ω, TauCeti.transpose_crossProductMatrix ω, hω⟩,
   fun ⟨ξ, hξ, hq⟩ ↦ ⟨skewAxialVec ξ, fun t i ↦ by
     rw [← crossProductMatrix_skewAxialVec_of_transpose_eq_neg hξ]; exact hq t i⟩⟩

/-- Every relative equilibrium is a rigid motion. -/
theorem isRigidMotion_of_isRelativeEquilibrium {ι : Type*} {q : ℝ → ι → Fin 3 → ℝ}
    (hq : IsRelativeEquilibrium q) : IsRigidMotion q := by
  obtain ⟨ω, hω⟩ := isRelativeEquilibrium_iff.mp hq
  rw [show q = fun t i ↦ NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ q 0 i from
    funext fun t ↦ funext fun i ↦ hω t i]
  exact isRigidMotionOn_of_orthogonal
    (fun t _ ↦ (exp_crossProductMatrix_mem_specialOrthogonalGroup t ω).1) (q 0)

/-- **Exponential integration for constant body skew matrix**: on an open preconnected set
`S ⊆ ℝ` containing `t₀`, if `R` has entrywise derivative `R t * A`, then
`R(t) = R(t₀) * exp((t - t₀) • A)` on `S`. -/
theorem eq_mul_exp_of_deriv_eq_mul_const {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {R : ℝ → Matrix n n ℝ} {A : Matrix n n ℝ}
    (hR : ∀ t ∈ S, ∀ i j, HasDerivAt (fun s ↦ R s i j) ((R t * A) i j) t) :
    ∀ t ∈ S, R t = R t₀ * NormedSpace.exp ((t - t₀) • A) := by
  let F : ℝ → Matrix n n ℝ := fun s ↦ R s * NormedSpace.exp (-(s - t₀) • A)
  have hF_deriv : ∀ t ∈ S, ∀ i j, HasDerivAt (fun s ↦ F s i j) 0 t := fun t ht i j ↦ by
    have hE : ∀ k l, HasDerivAt (fun s ↦ NormedSpace.exp (-(s - t₀) • A) k l)
        (((-A) * NormedSpace.exp (-(t - t₀) • A)) k l) t := fun k l ↦ by
      have hcomp := (hasDerivAt_exp_smul_entry' A (-(t - t₀)) k l).comp t
        ((hasDerivAt_id t).sub_const t₀).fun_neg
      refine hcomp.congr_deriv ?_
      simp only [Matrix.neg_mul, Matrix.neg_apply, mul_neg, mul_one]
    refine (HasDerivAt.fun_sum fun k _ ↦ (hR t ht i k).mul (hE k j)).congr_deriv ?_
    have hsum : ((R t * A) * NormedSpace.exp (-(t - t₀) • A) +
        R t * ((-A) * NormedSpace.exp (-(t - t₀) • A))) i j = 0 := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, add_neg_cancel, Matrix.zero_apply,
        Matrix.mul_assoc]
    simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hsum
  have hF_const : ∀ t ∈ S, F t = F t₀ := fun t ht ↦ by
    ext i j
    exact hSo.is_const_of_deriv_eq_zero hSc
      (fun s hs ↦ (hF_deriv s hs i j).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hF_deriv s hs i j).deriv) ht ht₀
  have hFt0 : F t₀ = R t₀ := by
    simp only [F, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
  intro t ht
  have hexp : NormedSpace.exp (-((t - t₀) • A)) * NormedSpace.exp ((t - t₀) • A) = 1 := by
    open scoped Matrix.Norms.Operator in
    rw [← Matrix.exp_add_of_commute (-((t - t₀) • A)) ((t - t₀) • A)
      (Commute.refl ((t - t₀) • A)).neg_left, neg_add_cancel, NormedSpace.exp_zero]
  calc R t = F t * NormedSpace.exp ((t - t₀) • A) := by
          simp only [F, Matrix.mul_assoc, neg_smul, hexp, Matrix.mul_one]
    _ = R t₀ * NormedSpace.exp ((t - t₀) • A) := by rw [hF_const t ht, hFt0]

/-- **Exponential integration for constant spatial skew matrix**: on an open preconnected set
`S ⊆ ℝ` containing `t₀`, if `R` has entrywise derivative `A * R t`, then
`R(t) = exp((t - t₀) • A) * R(t₀)` on `S`. -/
theorem eq_exp_mul_of_deriv_eq_const_mul {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {R : ℝ → Matrix n n ℝ} {A : Matrix n n ℝ}
    (hR : ∀ t ∈ S, ∀ i j, HasDerivAt (fun s ↦ R s i j) ((A * R t) i j) t) :
    ∀ t ∈ S, R t = NormedSpace.exp ((t - t₀) • A) * R t₀ := by
  have hRt : ∀ t ∈ S, ∀ i j, HasDerivAt (fun s ↦ (R s)ᵀ i j) (((R t)ᵀ * Aᵀ) i j) t :=
    fun t ht i j ↦ (hR t ht j i).congr_deriv (by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  intro t ht
  have h := congrArg Matrix.transpose
    (eq_mul_exp_of_deriv_eq_mul_const hSo hSc ht₀ hRt t ht)
  simpa only [Matrix.transpose_transpose, Matrix.transpose_mul, ← Matrix.transpose_smul,
    ← Matrix.exp_transpose] using h

/-- **Relative equilibrium criterion (constant body angular velocity)**: if `R : ℝ → SO(3)`
has constant body angular velocity `Ω` everywhere, then `R(t) = R(0) * exp(t • Ω^)` and
`q(t, i) = R(t) *ᵥ Q(i)` is a relative equilibrium with spatial angular velocity `ω = R(0) *ᵥ Ω`. -/
theorem isRelativeEquilibrium_of_bodyAngularVel_const {ι : Type*}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    {Ω : Fin 3 → ℝ} (hΩ : ∀ t, bodyAngularVel (R t) (R' t) = Ω) (Q : ι → Fin 3 → ℝ) :
    (∀ t, R t = R 0 * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ Ω)) ∧
      IsRelativeEquilibrium (fun t i ↦ R t *ᵥ Q i) := by
  have hderiv : ∀ t ∈ Set.univ, ∀ i j,
      HasDerivAt (fun s ↦ R s i j) ((R t * TauCeti.crossProductMatrix ℝ Ω) i j) t := by
    intro t _ i j
    have hR' := eq_mul_crossProductMatrix_bodyAngularVel
      (Filter.Eventually.of_forall fun s ↦ (hSO s).1) (hR t)
    rw [hΩ t] at hR'
    simpa only [hR'] using hR t i j
  have hR_exp : ∀ t, R t = R 0 * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ Ω) := fun t ↦ by
    simpa only [sub_zero] using eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
      (Set.mem_univ 0) hderiv t (Set.mem_univ t)
  refine ⟨hR_exp, R 0 *ᵥ Ω, fun t i ↦ ?_⟩
  have h1 := (Matrix.mem_orthogonalGroup_iff _ _).mp (hSO 0).1
  have h2 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hSO 0).1
  have hconj : R 0 * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ Ω) * (R 0)ᵀ =
      NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ (R 0 *ᵥ Ω)) := by
    have hconj_exp : R 0 * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ Ω) * (R 0)ᵀ =
        NormedSpace.exp (R 0 * (t • TauCeti.crossProductMatrix ℝ Ω) * (R 0)ᵀ) :=
      (Matrix.exp_units_conj ⟨R 0, (R 0)ᵀ, h1, h2⟩ _).symm
    rw [hconj_exp, Matrix.mul_smul, Matrix.smul_mul,
      crossProductMatrix_conj_of_mem_specialOrthogonalGroup (hSO 0)]
  dsimp only
  calc R t *ᵥ Q i = (R 0 * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ Ω) *
        ((R 0)ᵀ * R 0)) *ᵥ Q i := by rw [hR_exp t, h2, Matrix.mul_one]
    _ = ((R 0 * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ Ω) * (R 0)ᵀ) * R 0) *ᵥ Q i := by
        simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ (R 0 *ᵥ Ω)) *ᵥ (R 0 *ᵥ Q i) := by
        rw [hconj, Matrix.mulVec_mulVec]

/-- Collinear projection onto a unit vector `u` (`u ⬝ᵥ u = 1`): if `v ⨯₃ u = 0`, then
`v = (v ⬝ᵥ u) • u`. -/
theorem eq_dotProduct_smul_of_cross_eq_zero {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (huv : v ⨯₃ u = 0) : v = (v ⬝ᵥ u) • u := by
  have hnorm : v ⬝ᵥ v - (v ⬝ᵥ u) ^ 2 = 0 := by
    have hc := cross_dot_cross v u v u
    rw [huv, zero_dotProduct, hu, mul_one, dotProduct_comm u v, ← sq] at hc; exact hc.symm
  have hd : (v - (v ⬝ᵥ u) • u) ⬝ᵥ (v - (v ⬝ᵥ u) • u) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu, dotProduct_comm u v]; linarith [hnorm]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hd)

/-- Explicit Gram–Schmidt `SO(3)` frame matrix attached to a non-collinear pair `(u, v)`. -/
noncomputable def frameOfNoncollinear (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let nu := Real.sqrt (u ⬝ᵥ u); let e₁ := nu⁻¹ • u
  let w := v - (v ⬝ᵥ e₁) • e₁; let nw := Real.sqrt (w ⬝ᵥ w)
  TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame e₁ (nw⁻¹ • w)

theorem frameOfNoncollinear_def (u v : Fin 3 → ℝ) :
    frameOfNoncollinear u v =
      let nu := Real.sqrt (u ⬝ᵥ u); let e₁ := nu⁻¹ • u
      let w := v - (v ⬝ᵥ e₁) • e₁; let nw := Real.sqrt (w ⬝ᵥ w)
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame e₁ (nw⁻¹ • w) := rfl

private lemma dotProduct_self_pos_of_cross_ne_zero {u v : Fin 3 → ℝ} (huv : u ⨯₃ v ≠ 0) :
    0 < u ⬝ᵥ u :=
  (Matrix.dotProduct_self_nonneg _).lt_of_ne'
    (mt dotProduct_self_eq_zero.mp fun hu ↦ huv (by simp [hu]))

private lemma inv_sq_sqrt_mul_self {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * x) = 1 := by
  calc (Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * x) = (Real.sqrt x ^ 2)⁻¹ * x := by ring
    _ = x⁻¹ * x := by rw [Real.sq_sqrt hx.le]
    _ = 1 := inv_mul_cancel₀ hx.ne'

private lemma cross_sub_proj_pos {u v : Fin 3 → ℝ} {c α : ℝ} (hc : 0 < c) (huv : u ⨯₃ v ≠ 0) :
    0 < (v - α • (c⁻¹ • u)) ⬝ᵥ (v - α • (c⁻¹ • u)) := by
  apply dotProduct_self_pos_of_cross_ne_zero (v := c⁻¹ • u)
  intro h0
  have h1 : (c⁻¹ • u) ⨯₃ (v - α • (c⁻¹ • u)) = c⁻¹ • (u ⨯₃ v) := by
    simp only [map_sub, map_smul, LinearMap.smul_apply, cross_self, smul_zero, sub_zero]
  have h2 : u ⨯₃ v = -(c • ((v - α • (c⁻¹ • u)) ⨯₃ (c⁻¹ • u))) := by
    rw [← cross_anticomm (c⁻¹ • u) _, h1, smul_neg, neg_neg, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  exact huv (by rw [h2, h0, smul_zero, neg_zero])

private lemma exists_frame_constants_of_isRigidMotionOn {ι : Type*}
    {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S) {q : ℝ → ι → Fin 3 → ℝ}
    (hq_rigid : IsRigidMotionOn S q) {i₀ i₁ : ι} (hcross : q t₀ i₀ ⨯₃ q t₀ i₁ ≠ 0) :
    ∃ nu α nw : ℝ, 0 < nu ∧ 0 < nw ∧
      let e₁ : ℝ → Fin 3 → ℝ := fun t ↦ nu⁻¹ • q t i₀
      let w : ℝ → Fin 3 → ℝ := fun t ↦ q t i₁ - α • e₁ t
      let e₂ : ℝ → Fin 3 → ℝ := fun t ↦ nw⁻¹ • w t
      (∀ t ∈ S, e₁ t ⬝ᵥ e₁ t = 1) ∧ (∀ t ∈ S, e₂ t ⬝ᵥ e₂ t = 1) ∧
      (∀ t ∈ S, e₁ t ⬝ᵥ e₂ t = 0) ∧
      (∀ t ∈ S, frameOfNoncollinear (q t i₀) (q t i₁) =
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (e₁ t) (e₂ t)) := by
  have hu_pos := dotProduct_self_pos_of_cross_ne_zero hcross
  set nu := Real.sqrt (q t₀ i₀ ⬝ᵥ q t₀ i₀)
  have hnu_pos : 0 < nu := Real.sqrt_pos.mpr hu_pos
  let e₁ : ℝ → Fin 3 → ℝ := fun t ↦ nu⁻¹ • q t i₀
  have he₁_const : ∀ t ∈ S, e₁ t ⬝ᵥ e₁ t = 1 := fun t ht ↦ by
    simp only [e₁, dotProduct_smul, smul_dotProduct, smul_eq_mul, hq_rigid t ht t₀ ht₀ i₀ i₀]
    exact inv_sq_sqrt_mul_self hu_pos
  have hve₁_const : ∀ t ∈ S, q t i₁ ⬝ᵥ e₁ t = q t₀ i₁ ⬝ᵥ e₁ t₀ := fun t ht ↦ by
    simp only [e₁, dotProduct_smul, smul_eq_mul, hq_rigid t ht t₀ ht₀ i₁ i₀]
  set α := q t₀ i₁ ⬝ᵥ e₁ t₀
  let w : ℝ → Fin 3 → ℝ := fun t ↦ q t i₁ - α • e₁ t
  have hw_pos : 0 < w t₀ ⬝ᵥ w t₀ := cross_sub_proj_pos hnu_pos hcross
  set nw := Real.sqrt (w t₀ ⬝ᵥ w t₀)
  let e₂ : ℝ → Fin 3 → ℝ := fun t ↦ nw⁻¹ • w t
  have hww : ∀ t ∈ S, w t ⬝ᵥ w t = w t₀ ⬝ᵥ w t₀ := fun t ht ↦ by
    simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, e₁, hq_rigid t ht t₀ ht₀]
  refine ⟨nu, α, nw, hnu_pos, Real.sqrt_pos.mpr hw_pos, he₁_const, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change (nw⁻¹ • w t) ⬝ᵥ (nw⁻¹ • w t) = 1
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hww t ht]
    exact inv_sq_sqrt_mul_self hw_pos
  · have hwe : w t ⬝ᵥ e₁ t = 0 := by
      simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, he₁_const t ht, mul_one,
        ← hve₁_const t ht, sub_self]
    change e₁ t ⬝ᵥ (nw⁻¹ • w t) = 0
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hwe, mul_zero]
  · rw [frameOfNoncollinear_def]
    dsimp only
    have h1 : Real.sqrt (q t i₀ ⬝ᵥ q t i₀) = nu := by rw [hq_rigid t ht t₀ ht₀ i₀ i₀]
    rw [show (Real.sqrt (q t i₀ ⬝ᵥ q t i₀))⁻¹ • q t i₀ = e₁ t by rw [h1], hve₁_const t ht,
      show Real.sqrt ((q t i₁ - α • e₁ t) ⬝ᵥ (q t i₁ - α • e₁ t)) = nw from
        congrArg Real.sqrt (hww t ht)]

/-- If `u ⨯₃ v ≠ 0`, `frameOfNoncollinear u v` lies in `SO(3)`. -/
theorem frameOfNoncollinear_mem_specialOrthogonalGroup {u v : Fin 3 → ℝ} (huv : u ⨯₃ v ≠ 0) :
    frameOfNoncollinear u v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let q : ℝ → Bool → Fin 3 → ℝ := fun _ b ↦ cond b u v
  obtain ⟨_, _, _, _, _, h1, h2, h12, hF⟩ := exists_frame_constants_of_isRigidMotionOn
    (q := q) (Set.mem_univ (0 : ℝ)) (fun _ _ _ _ _ _ ↦ rfl) (i₀ := true) (i₁ := false) huv
  rw [show frameOfNoncollinear u v = frameOfNoncollinear (q 0 true) (q 0 false) from rfl,
    hF 0 trivial]
  exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr
    ⟨h1 0 trivial, h2 0 trivial, h12 0 trivial⟩

private lemma mulVec_ofFrame_eq_self {e₁ e₂ z : Fin 3 → ℝ}
    (h1 : e₁ ⬝ᵥ e₁ = 1) (h2 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame e₁ e₂ *ᵥ
      ![z ⬝ᵥ e₁, z ⬝ᵥ e₂, z ⬝ᵥ (e₁ ⨯₃ e₂)] = z := by
  set F := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame e₁ e₂
  have hFFt := (Matrix.mem_orthogonalGroup_iff _ _).mp
    (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨h1, h2, h12⟩).1
  have hFt : Fᵀ *ᵥ z = ![z ⬝ᵥ e₁, z ⬝ᵥ e₂, z ⬝ᵥ (e₁ ⨯₃ e₂)] := by
    ext j; fin_cases j <;> simp [F, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum, dotProduct,
      Fin.sum_univ_three, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, mul_comm]
  rw [← hFt, Matrix.mulVec_mulVec, hFFt, Matrix.one_mulVec]

private lemma cross_ne_zero_on_of_isRigidMotionOn {ι : Type*}
    {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S) {q : ℝ → ι → Fin 3 → ℝ}
    (hq_rigid : IsRigidMotionOn S q) {i₀ i₁ : ι} (hcross : q t₀ i₀ ⨯₃ q t₀ i₁ ≠ 0) :
    ∀ t ∈ S, q t i₀ ⨯₃ q t i₁ ≠ 0 := fun t ht hzero ↦ by
  have hnorm : (q t i₀ ⨯₃ q t i₁) ⬝ᵥ (q t i₀ ⨯₃ q t i₁) =
      (q t₀ i₀ ⨯₃ q t₀ i₁) ⬝ᵥ (q t₀ i₀ ⨯₃ q t₀ i₁) := by
    simp only [cross_dot_cross, hq_rigid t ht t₀ ht₀]
  rw [hzero, zero_dotProduct] at hnorm
  exact hcross (dotProduct_self_eq_zero.mp hnorm.symm)

private lemma continuousOn_cross {S : Set ℝ} {u v : ℝ → Fin 3 → ℝ}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ u s ⨯₃ v s) S :=
  continuousOn_pi.mpr fun a ↦ match a with
    | 0 => ((continuousOn_pi.mp hu 1).mul (continuousOn_pi.mp hv 2)).sub
      ((continuousOn_pi.mp hu 2).mul (continuousOn_pi.mp hv 1))
    | 1 => ((continuousOn_pi.mp hu 2).mul (continuousOn_pi.mp hv 0)).sub
      ((continuousOn_pi.mp hu 0).mul (continuousOn_pi.mp hv 2))
    | 2 => ((continuousOn_pi.mp hu 0).mul (continuousOn_pi.mp hv 1)).sub
      ((continuousOn_pi.mp hu 1).mul (continuousOn_pi.mp hv 0))

/-- **Non-collinear rigid-motion frame reconstruction**: if `q` is continuous and satisfies
`IsRigidMotionOn S q` on a preconnected set `S` containing `t₀`, and `q(t₀, i₀) ⨯₃ q(t₀, i₁) ≠ 0`,
then `R(t) := frameOfNoncollinear (q t i₀) (q t i₁) * (frameOfNoncollinear (q t₀ i₀) (q t₀ i₁))ᵀ`
lies in `SO(3)`, satisfies `R(t₀) = 1`, and satisfies `q(t, k) = R(t) *ᵥ q(t₀, k)` on `S`. -/
theorem exists_specialOrthogonal_frame_of_isRigidMotionOn {ι : Type*}
    {S : Set ℝ} (hSc : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {q : ℝ → ι → Fin 3 → ℝ} (hq_cont : ∀ k, ContinuousOn (fun t ↦ q t k) S)
    (hq_rigid : IsRigidMotionOn S q) {i₀ i₁ : ι} (hcross : q t₀ i₀ ⨯₃ q t₀ i₁ ≠ 0) :
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      frameOfNoncollinear (q t i₀) (q t i₁) * (frameOfNoncollinear (q t₀ i₀) (q t₀ i₁))ᵀ
    (∀ t ∈ S, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      R t₀ = 1 ∧ ∀ t ∈ S, ∀ k, q t k = R t *ᵥ q t₀ k := by
  intro R
  have hF_SO : ∀ t ∈ S,
      frameOfNoncollinear (q t i₀) (q t i₁) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun t ht ↦ frameOfNoncollinear_mem_specialOrthogonalGroup
      (cross_ne_zero_on_of_isRigidMotionOn ht₀ hq_rigid hcross t ht)
  have hRt₀_SO := hF_SO t₀ ht₀
  have hRt₀_inv : (frameOfNoncollinear (q t₀ i₀) (q t₀ i₁))ᵀ ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    transpose_mem_specialOrthogonalGroup hRt₀_SO
  refine ⟨fun t ht ↦ Submonoid.mul_mem _ (hF_SO t ht) hRt₀_inv,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hRt₀_SO.1, ?_⟩
  obtain ⟨nu, α, nw, _, _, he₁_const, he₂_const, he₁₂_const, hF_eq⟩ :=
    exists_frame_constants_of_isRigidMotionOn ht₀ hq_rigid hcross
  let e₁ : ℝ → Fin 3 → ℝ := fun t ↦ nu⁻¹ • q t i₀
  let w : ℝ → Fin 3 → ℝ := fun t ↦ q t i₁ - α • e₁ t
  let e₂ : ℝ → Fin 3 → ℝ := fun t ↦ nw⁻¹ • w t
  intro t ht k
  have hc1 : ∀ s ∈ S, q s k ⬝ᵥ e₁ s = q t₀ k ⬝ᵥ e₁ t₀ := fun s hs ↦ by
    simp only [e₁, dotProduct_smul, smul_eq_mul, hq_rigid s hs t₀ ht₀]
  have hc2 : ∀ s ∈ S, q s k ⬝ᵥ e₂ s = q t₀ k ⬝ᵥ e₂ t₀ := fun s hs ↦ by
    simp only [e₂, w, dotProduct_smul, dotProduct_sub, smul_eq_mul, e₁, hq_rigid s hs t₀ ht₀]
  have hc3_sq : ∀ s ∈ S, (q s k ⬝ᵥ (e₁ s ⨯₃ e₂ s)) ^ 2 = (q t₀ k ⬝ᵥ (e₁ t₀ ⨯₃ e₂ t₀)) ^ 2 := by
    have hid : ∀ r ∈ S, (q r k ⬝ᵥ e₁ r) ^ 2 + (q r k ⬝ᵥ e₂ r) ^ 2 +
        (q r k ⬝ᵥ (e₁ r ⨯₃ e₂ r)) ^ 2 = q r k ⬝ᵥ q r k := fun r hr ↦ by
      have hdecomp := mulVec_ofFrame_eq_self (z := q r k)
        (he₁_const r hr) (he₂_const r hr) (he₁₂_const r hr)
      have hF_orth := (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr
        ⟨he₁_const r hr, he₂_const r hr, he₁₂_const r hr⟩).1
      have hnorm : q r k ⬝ᵥ q r k =
          ![q r k ⬝ᵥ e₁ r, q r k ⬝ᵥ e₂ r, q r k ⬝ᵥ (e₁ r ⨯₃ e₂ r)] ⬝ᵥ
            ![q r k ⬝ᵥ e₁ r, q r k ⬝ᵥ e₂ r, q r k ⬝ᵥ (e₁ r ⨯₃ e₂ r)] := by
        conv_lhs => rw [← hdecomp]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' _ _).mp hF_orth, Matrix.one_mulVec]
      rw [hnorm]; simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sq]
    intro s hs
    have h1 := hid s hs
    rw [hc1 s hs, hc2 s hs, hq_rigid s hs t₀ ht₀ k k] at h1
    linarith [hid t₀ ht₀]
  have hc3 : q t k ⬝ᵥ (e₁ t ⨯₃ e₂ t) = q t₀ k ⬝ᵥ (e₁ t₀ ⨯₃ e₂ t₀) := by
    by_cases h0 : q t₀ k ⬝ᵥ (e₁ t₀ ⨯₃ e₂ t₀) = 0
    · have hsq := hc3_sq t ht; rw [h0, zero_pow two_ne_zero] at hsq
      exact (sq_eq_zero_iff.mp hsq).trans h0.symm
    · let f : ℝ → ℝ := fun s ↦ q s k ⬝ᵥ (e₁ s ⨯₃ e₂ s)
      have hf_cont : ContinuousOn f S := by
        have he1c : ContinuousOn e₁ S := (continuousOn_const (c := nu⁻¹)).smul (hq_cont i₀)
        have he2c : ContinuousOn e₂ S := (continuousOn_const (c := nw⁻¹)).smul
          ((hq_cont i₁).sub ((continuousOn_const (c := α)).smul he1c))
        have hcoord : ∀ a : Fin 3, ContinuousOn (fun s ↦ q s k a * (e₁ s ⨯₃ e₂ s) a) S :=
          fun a ↦ (continuousOn_pi.mp (hq_cont k) a).mul
            (continuousOn_pi.mp (continuousOn_cross he1c he2c) a)
        simpa only [f, dotProduct, Fin.sum_univ_three] using
          ((hcoord 0).fun_add (hcoord 1)).fun_add (hcoord 2)
      have hne0 : ∀ s ∈ S, f s ≠ 0 := fun s hs hfs ↦ by
        have hsq := hc3_sq s hs; change f s ^ 2 = f t₀ ^ 2 at hsq
        rw [hfs, zero_pow two_ne_zero] at hsq; exact h0 (sq_eq_zero_iff.mp hsq.symm)
      have hsame : ¬ (f t = -f t₀) := by
        rcases hSc.mapsTo_Ioi_or_Iio hf_cont hne0 with hpos | hneg
        · have h1 : 0 < f t := hpos ht; have h2 : 0 < f t₀ := hpos ht₀; intro h; linarith
        · have h1 : f t < 0 := hneg ht; have h2 : f t₀ < 0 := hneg ht₀; intro h; linarith
      exact (eq_or_eq_neg_of_sq_eq_sq _ _ (hc3_sq t ht)).resolve_right hsame
  have hproj : (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (e₁ t₀) (e₂ t₀))ᵀ *ᵥ q t₀ k =
      ![q t k ⬝ᵥ e₁ t, q t k ⬝ᵥ e₂ t, q t k ⬝ᵥ (e₁ t ⨯₃ e₂ t)] := by
    rw [hc1 t ht, hc2 t ht, hc3]
    ext j; fin_cases j <;> simp [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum, dotProduct,
      Fin.sum_univ_three, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]
  have hRt : R t = TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (e₁ t) (e₂ t) *
      (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (e₁ t₀) (e₂ t₀))ᵀ := by
    simp only [R, hF_eq t ht, hF_eq t₀ ht₀]; rfl
  rw [hRt, ← Matrix.mulVec_mulVec, hproj]
  exact (mulVec_ofFrame_eq_self (he₁_const t ht) (he₂_const t ht) (he₁₂_const t ht)).symm

private def frameCols (c₀ c₁ c₂ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![c₀, c₁, c₂])ᵀ

private lemma ofFrame_eq_frameCols (u v : Fin 3 → ℝ) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v = frameCols u v (u ⨯₃ v) := by
  ext i j
  fin_cases j <;> simp [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, frameCols]

private lemma hasDerivAt_frameCols_mul_const
    {c₀ c₁ c₂ : ℝ → Fin 3 → ℝ} {c₀' c₁' c₂' : Fin 3 → ℝ} {C : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (h0 : HasDerivAt c₀ c₀' t) (h1 : HasDerivAt c₁ c₁' t) (h2 : HasDerivAt c₂ c₂' t) :
    ∀ i j, HasDerivAt (fun s ↦ (frameCols (c₀ s) (c₁ s) (c₂ s) * C) i j)
      ((frameCols c₀' c₁' c₂' * C) i j) t := fun i j ↦ by
  simp only [frameCols, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact (((hasDerivAt_pi.mp h0 i).mul_const (C 0 j)).fun_add
    ((hasDerivAt_pi.mp h1 i).mul_const (C 1 j))).fun_add
    ((hasDerivAt_pi.mp h2 i).mul_const (C 2 j))

private lemma hasDerivAt_ofFrame_mul_const
    {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {C : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    ∀ i j, HasDerivAt
      (fun s ↦ (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (u s) (v s) * C) i j)
      ((frameCols u' v' (u' ⨯₃ v t + u t ⨯₃ v') * C) i j) t := by
  simp only [ofFrame_eq_frameCols]
  exact hasDerivAt_frameCols_mul_const hu hv (hasDerivAt_cross hu hv)

/-- **$C^2$ non-collinear rigid-motion frame lift**: on an open preconnected set `S ⊆ ℝ`
containing `t₀`, any $C^2$ rigid motion `q` with `q(t₀, i₀) ⨯₃ q(t₀, i₁) ≠ 0` lifts to a $C^2$
curve `R : ℝ → SO(3)` with `R(t₀) = 1`, `q(t, k) = R(t) *ᵥ q(t₀, k)`, $C^1$ body angular velocity
`Ω(t) = bodyAngularVel (R t) (R' t)`, and the standard rigid-body kinematic equations on `S`. -/
theorem exists_specialOrthogonal_frame_c2_of_isRigidMotionOn {ι : Type*}
    {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    {q q' q'' : ℝ → ι → Fin 3 → ℝ}
    (hq_deriv : ∀ t ∈ S, ∀ k, HasDerivAt (fun s ↦ q s k) (q' t k) t)
    (hq'_deriv : ∀ t ∈ S, ∀ k, HasDerivAt (fun s ↦ q' s k) (q'' t k) t)
    (hq_rigid : IsRigidMotionOn S q) {i₀ i₁ : ι} (hcross : q t₀ i₀ ⨯₃ q t₀ i₁ ≠ 0) :
    ∃ (R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Ω Ω' : ℝ → Fin 3 → ℝ),
      (∀ t ∈ S, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧ R t₀ = 1 ∧
      (∀ t ∈ S, ∀ k, q t k = R t *ᵥ q t₀ k) ∧
      (∀ t ∈ S, ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t) ∧
      (∀ t ∈ S, Ω t = bodyAngularVel (R t) (R' t)) ∧
      (∀ t ∈ S, HasDerivAt Ω (Ω' t) t) ∧
      (∀ t ∈ S, ∀ k, q' t k = R t *ᵥ (Ω t ⨯₃ q t₀ k)) ∧
      (∀ t ∈ S, ∀ k, q'' t k = R t *ᵥ (Ω' t ⨯₃ q t₀ k + Ω t ⨯₃ (Ω t ⨯₃ q t₀ k))) := by
  have hlift := exists_specialOrthogonal_frame_of_isRigidMotionOn hSc ht₀
    (fun k t ht ↦ (hq_deriv t ht k).continuousAt.continuousWithinAt) hq_rigid hcross
  obtain ⟨nu, α, nw, _, _, _, _, _, hF_eq⟩ :=
    exists_frame_constants_of_isRigidMotionOn ht₀ hq_rigid hcross
  let e₁ : ℝ → Fin 3 → ℝ := fun t ↦ nu⁻¹ • q t i₀
  let e₁' : ℝ → Fin 3 → ℝ := fun t ↦ nu⁻¹ • q' t i₀
  let e₁'' : ℝ → Fin 3 → ℝ := fun t ↦ nu⁻¹ • q'' t i₀
  let e₂ : ℝ → Fin 3 → ℝ := fun t ↦ nw⁻¹ • (q t i₁ - α • e₁ t)
  let e₂' : ℝ → Fin 3 → ℝ := fun t ↦ nw⁻¹ • (q' t i₁ - α • e₁' t)
  let e₂'' : ℝ → Fin 3 → ℝ := fun t ↦ nw⁻¹ • (q'' t i₁ - α • e₁'' t)
  let F₀ := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (e₁ t₀) (e₂ t₀)
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (e₁ t) (e₂ t) * F₀ᵀ
  let R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun t ↦ frameCols (e₁' t) (e₂' t) (e₁' t ⨯₃ e₂ t + e₁ t ⨯₃ e₂' t) * F₀ᵀ
  let R'' : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
    frameCols (e₁'' t) (e₂'' t)
      ((e₁'' t ⨯₃ e₂ t + e₁' t ⨯₃ e₂' t) + (e₁' t ⨯₃ e₂' t + e₁ t ⨯₃ e₂'' t)) * F₀ᵀ
  let Ω : ℝ → Fin 3 → ℝ := fun t ↦ bodyAngularVel (R t) (R' t)
  let Ω' : ℝ → Fin 3 → ℝ := fun t ↦ skewAxialVec ((R' t)ᵀ * R' t + (R t)ᵀ * R'' t)
  have hR_eq : ∀ t ∈ S, R t = frameOfNoncollinear (q t i₀) (q t i₁) *
      (frameOfNoncollinear (q t₀ i₀) (q t₀ i₁))ᵀ :=
    fun t ht ↦ by rw [hF_eq t ht, hF_eq t₀ ht₀]
  have he₁_d : ∀ t ∈ S, HasDerivAt e₁ (e₁' t) t := fun t ht ↦ (hq_deriv t ht i₀).const_smul nu⁻¹
  have he₁'_d : ∀ t ∈ S, HasDerivAt e₁' (e₁'' t) t := fun t ht ↦ (hq'_deriv t ht i₀).const_smul nu⁻¹
  have he₂_d : ∀ t ∈ S, HasDerivAt e₂ (e₂' t) t := fun t ht ↦
    ((hq_deriv t ht i₁).fun_sub ((he₁_d t ht).const_smul α)).const_smul nw⁻¹
  have he₂'_d : ∀ t ∈ S, HasDerivAt e₂' (e₂'' t) t := fun t ht ↦
    ((hq'_deriv t ht i₁).fun_sub ((he₁'_d t ht).const_smul α)).const_smul nw⁻¹
  have hR_d : ∀ t ∈ S, ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t :=
    fun t ht ↦ hasDerivAt_ofFrame_mul_const (he₁_d t ht) (he₂_d t ht)
  have hR'_d : ∀ t ∈ S, ∀ i j, HasDerivAt (fun s ↦ R' s i j) (R'' t i j) t := fun t ht ↦
    hasDerivAt_frameCols_mul_const (he₁'_d t ht) (he₂'_d t ht)
      ((hasDerivAt_cross (he₁'_d t ht) (he₂_d t ht)).fun_add
        (hasDerivAt_cross (he₁_d t ht) (he₂'_d t ht)))
  have hΩ_d : ∀ t ∈ S, HasDerivAt Ω (Ω' t) t := fun t ht ↦ by
    have hM := hasDerivAt_transpose_mul_entry (hR_d t ht) (hR'_d t ht)
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · simpa [Ω, Ω', bodyAngularVel_def, bodySkewMat_def] using (hM 1 2).fun_neg
    · simpa [Ω, Ω', bodyAngularVel_def, bodySkewMat_def] using hM 0 2
    · simpa [Ω, Ω', bodyAngularVel_def, bodySkewMat_def] using (hM 0 1).fun_neg
  have hR_SO : ∀ t ∈ S, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun t ht ↦ by rw [hR_eq t ht]; exact hlift.1 t ht
  have hq_R : ∀ t ∈ S, ∀ k, q t k = R t *ᵥ q t₀ k :=
    fun t ht k ↦ by rw [hR_eq t ht]; exact hlift.2.2 t ht k
  have hq'_R : ∀ t ∈ S, ∀ k, q' t k = R t *ᵥ (Ω t ⨯₃ q t₀ k) := fun t ht k ↦
    (hq_deriv t ht k).unique (((hasDerivAt_rigidBody_vel (Q₀ := q t₀ k)
      (Filter.eventually_of_mem (hSo.mem_nhds ht) hR_SO) (hR_d t ht)).1).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hSo.mem_nhds ht) fun s hs ↦ hq_R s hs k))
  have hq''_R : ∀ t ∈ S, ∀ k, q'' t k = R t *ᵥ (Ω' t ⨯₃ q t₀ k + Ω t ⨯₃ (Ω t ⨯₃ q t₀ k)) :=
    fun t ht k ↦ by
      have hnhds := hSo.mem_nhds ht
      have hSkew_t := (crossProductMatrix_bodyAngularVel (Filter.eventually_of_mem hnhds fun s hs ↦
        (Matrix.mem_orthogonalGroup_iff' _ _).mp (hR_SO s hs).1) (hR_d t ht)).symm
      exact (hq'_deriv t ht k).unique ((hasDerivAt_rigidBody_accel (Q₀ := q t₀ k)
        ((Matrix.mem_orthogonalGroup_iff _ _).mp (hR_SO t ht).1) hSkew_t (hR_d t ht)
        (hΩ_d t ht)).congr_of_eventuallyEq (Filter.Eventually.mono hnhds fun s hs ↦ hq'_R s hs k))
  exact ⟨R, R', Ω, Ω', hR_SO, by rw [hR_eq t₀ ht₀]; exact hlift.2.1, hq_R, hR_d,
    fun _ _ ↦ rfl, hΩ_d, hq'_R, hq''_R⟩

/-- Global (`S = Set.univ`, `t₀ = 0`) version of
`exists_specialOrthogonal_frame_c2_of_isRigidMotionOn`. -/
theorem exists_specialOrthogonal_frame_c2_of_isRigidMotion {ι : Type*}
    {q q' q'' : ℝ → ι → Fin 3 → ℝ}
    (hq_deriv : ∀ t k, HasDerivAt (fun s ↦ q s k) (q' t k) t)
    (hq'_deriv : ∀ t k, HasDerivAt (fun s ↦ q' s k) (q'' t k) t)
    (hq_rigid : IsRigidMotion q) {i₀ i₁ : ι} (hcross : q 0 i₀ ⨯₃ q 0 i₁ ≠ 0) :
    ∃ (R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Ω Ω' : ℝ → Fin 3 → ℝ),
      (∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧ R 0 = 1 ∧
      (∀ t k, q t k = R t *ᵥ q 0 k) ∧
      (∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t) ∧
      (∀ t, Ω t = bodyAngularVel (R t) (R' t)) ∧ (∀ t, HasDerivAt Ω (Ω' t) t) ∧
      (∀ t k, q' t k = R t *ᵥ (Ω t ⨯₃ q 0 k)) ∧
      (∀ t k, q'' t k = R t *ᵥ (Ω' t ⨯₃ q 0 k + Ω t ⨯₃ (Ω t ⨯₃ q 0 k))) := by
  obtain ⟨R, R', Ω, Ω', hSO, hR0, hqR, hRd, hΩ, hΩd, hq'R, hq''R⟩ :=
    exists_specialOrthogonal_frame_c2_of_isRigidMotionOn isOpen_univ isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) (fun t _ ↦ hq_deriv t) (fun t _ ↦ hq'_deriv t) hq_rigid hcross
  exact ⟨R, R', Ω, Ω', fun t ↦ hSO t trivial, hR0, fun t k ↦ hqR t trivial k,
    fun t i j ↦ hRd t trivial i j, fun t ↦ hΩ t trivial, fun t ↦ hΩd t trivial,
    fun t k ↦ hq'R t trivial k, fun t k ↦ hq''R t trivial k⟩

/-- **Exponential integration of constant-axis rotation**: if `f'(t) = ω ⨯₃ f(t)` everywhere on
`ℝ`, then `f(t) = exp(t • ω^) *ᵥ f(0)` for all `t`. -/
theorem eq_exp_mulVec_of_hasDerivAt_cross {f : ℝ → Fin 3 → ℝ} {ω : Fin 3 → ℝ}
    (hf : ∀ t, HasDerivAt f (ω ⨯₃ f t) t) :
    ∀ t, f t = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ f 0 := by
  let A := TauCeti.crossProductMatrix ℝ ω
  let g : ℝ → Fin 3 → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s
  have hg_deriv : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have hE : ∀ i j, HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • A) i j)
        ((NormedSpace.exp ((-t) • A) * (-A)) i j) t := fun i j ↦ by
      have hcomp := (hasDerivAt_exp_smul_entry A (-t) i j).comp t (hasDerivAt_id t).fun_neg
      exact hcomp.congr_deriv (by simp only [Matrix.neg_apply, mul_neg, mul_one])
    refine (hasDerivAt_mulVec_frame hE (hf t)).congr_deriv ?_
    calc NormedSpace.exp ((-t) • A) *ᵥ (ω ⨯₃ f t) + (NormedSpace.exp ((-t) • A) * (-A)) *ᵥ f t
        = (NormedSpace.exp ((-t) • A) * A + NormedSpace.exp ((-t) • A) * (-A)) *ᵥ f t := by
          rw [← TauCeti.crossProductMatrix_mulVec (R := ℝ) ω (f t), Matrix.mulVec_mulVec,
            ← Matrix.add_mulVec]
      _ = 0 := by simp
  have hg_const : ∀ t, g t = g 0 := fun t ↦ by
    ext i
    exact is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_pi.mp (hg_deriv s) i).differentiableAt)
      (fun s ↦ (hasDerivAt_pi.mp (hg_deriv s) i).deriv) t 0
  have hg0 : g 0 = f 0 := by
    simp only [g, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  intro t
  have hexp : NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A)) = 1 := by
    open scoped Matrix.Norms.Operator in
    rw [← Matrix.exp_add_of_commute (t • A) (-(t • A)) (Commute.refl (t • A)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  calc f t = (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A))) *ᵥ f t := by
          rw [hexp, Matrix.one_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ g t := by
        rw [← Matrix.mulVec_mulVec]; simp only [g, neg_smul]
    _ = NormedSpace.exp (t • A) *ᵥ f 0 := by rw [hg_const t, hg0]

/-- If a differentiable unit-vector curve `u : ℝ → S²` satisfies `u(t) ⨯₃ u'(t) = ω` for a
constant `ω`, then `u(t) = exp(t • ω^) *ᵥ u(0)` for all `t`. -/
theorem eq_exp_mulVec_of_unit_cross_deriv_eq_const {u u' : ℝ → Fin 3 → ℝ} {ω : Fin 3 → ℝ}
    (hu_unit : ∀ t, u t ⬝ᵥ u t = 1) (hu_deriv : ∀ t, HasDerivAt u (u' t) t)
    (hcross : ∀ t, u t ⨯₃ u' t = ω) :
    ∀ t, u t = NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ω) *ᵥ u 0 := by
  refine eq_exp_mulVec_of_hasDerivAt_cross fun t ↦ ?_
  have hut : u' t ⬝ᵥ u t = 0 := by
    have hdot : HasDerivAt (fun s ↦ u s ⬝ᵥ u s) (2 * (u' t ⬝ᵥ u t)) t :=
      (hasDerivAt_dotProduct (hu_deriv t) (hu_deriv t)).congr_deriv (by
        rw [dotProduct_comm (u t) (u' t), two_mul])
    have hzero : HasDerivAt (fun s ↦ u s ⬝ᵥ u s) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hu_unit)
    linarith [hdot.unique hzero]
  have hvel : ω ⨯₃ u t = u' t := by
    rw [← hcross t, cross_cross_eq_smul_sub_smul, hu_unit t, one_smul, hut, zero_smul, sub_zero]
  exact (hu_deriv t).congr_deriv hvel.symm

/-- **Collinear $C^1$ rigid-motion criterion**: every $C^1$ collinear rigid motion
(`q 0 j ⨯₃ q 0 k = 0` for all `j, k`) with positive masses `m i > 0` and conserved angular momentum
`∑ i, m i • (q t i ⨯₃ q' t i) = c` is a relative equilibrium (including `c = 0`). -/
theorem isRelativeEquilibrium_of_collinear_c1_rigidMotion {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {q q' : ℝ → ι → Fin 3 → ℝ} {c : Fin 3 → ℝ}
    (hq_deriv : ∀ t k, HasDerivAt (fun s ↦ q s k) (q' t k) t) (hq_rigid : IsRigidMotion q)
    (hcoll : ∀ j k, q 0 j ⨯₃ q 0 k = 0) (hc : ∀ t, ∑ i, m i • (q t i ⨯₃ q' t i) = c) :
    IsRelativeEquilibrium q := by
  by_cases hall0 : ∀ i, q 0 i = 0
  · refine ⟨0, fun t i ↦ ?_⟩
    have hnorm : q t i ⬝ᵥ q t i = 0 := by
      rw [isRigidMotion_iff.mp hq_rigid t 0 i i, hall0 i, zero_dotProduct]
    rw [dotProduct_self_eq_zero.mp hnorm, hall0 i, map_zero, smul_zero, NormedSpace.exp_zero,
      Matrix.one_mulVec]
  · push Not at hall0
    obtain ⟨i₀, hi₀⟩ := hall0
    have hq0_pos : 0 < q 0 i₀ ⬝ᵥ q 0 i₀ :=
      (Matrix.dotProduct_self_nonneg _).lt_of_ne' (mt dotProduct_self_eq_zero.mp hi₀)
    set r₀ := Real.sqrt (q 0 i₀ ⬝ᵥ q 0 i₀)
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hq0_pos
    let u : ℝ → Fin 3 → ℝ := fun t ↦ r₀⁻¹ • q t i₀
    let u' : ℝ → Fin 3 → ℝ := fun t ↦ r₀⁻¹ • q' t i₀
    have hu_unit : ∀ t, u t ⬝ᵥ u t = 1 := fun t ↦ by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        isRigidMotion_iff.mp hq_rigid t 0 i₀ i₀]
      exact inv_sq_sqrt_mul_self hq0_pos
    have hu_deriv : ∀ t, HasDerivAt u (u' t) t := fun t ↦ (hq_deriv t i₀).const_smul r₀⁻¹
    let α : ι → ℝ := fun j ↦ q 0 j ⬝ᵥ u 0
    have hq0_eq : ∀ j, q 0 j = α j • u 0 := fun j ↦
      eq_dotProduct_smul_of_cross_eq_zero (hu_unit 0)
        (by simp only [u, map_smul, hcoll j i₀, smul_zero])
    have hq_eq : ∀ t j, q t j = α j • u t := fun t j ↦ by
      have hd : (q t j - α j • u t) ⬝ᵥ (q t j - α j • u t) =
          (q 0 j - α j • u 0) ⬝ᵥ (q 0 j - α j • u 0) := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          u, isRigidMotion_iff.mp hq_rigid t 0]
      rw [hq0_eq j, sub_self, zero_dotProduct] at hd
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hd)
    have hq'_eq : ∀ t j, q' t j = α j • u' t := fun t j ↦
      (hq_deriv t j).unique (((hu_deriv t).const_smul (α j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ hq_eq s j))
    set I₀ : ℝ := ∑ j, m j * α j ^ 2
    have hI₀_pos : 0 < I₀ := by
      have hα₀ : α i₀ = r₀ := by
        have hq₀ : q 0 i₀ = r₀ • u 0 := by simp [u, smul_smul, hr₀_pos.ne']
        simp [α, hq₀, smul_dotProduct, hu_unit 0]
      exact lt_of_lt_of_le (by rw [hα₀]; exact mul_pos (hm i₀) (sq_pos_of_pos hr₀_pos))
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i₀))
    have hcross_const : ∀ t, u t ⨯₃ u' t = I₀⁻¹ • c := fun t ↦ by
      have hc_eq : c = I₀ • (u t ⨯₃ u' t) := by
        calc c = ∑ j, m j • (q t j ⨯₃ q' t j) := (hc t).symm
          _ = ∑ j, (m j * α j ^ 2) • (u t ⨯₃ u' t) := Finset.sum_congr rfl fun j _ ↦ by
              rw [hq_eq t j, hq'_eq t j]; simp only [map_smul, LinearMap.smul_apply, smul_smul]
              congr 1; ring
          _ = I₀ • (u t ⨯₃ u' t) := by rw [← Finset.sum_smul]
      rw [hc_eq, smul_smul, inv_mul_cancel₀ hI₀_pos.ne', one_smul]
    have hu_exp := eq_exp_mulVec_of_unit_cross_deriv_eq_const hu_unit hu_deriv hcross_const
    exact ⟨I₀⁻¹ • c, fun t i ↦ by rw [hq_eq t i, hq0_eq i, hu_exp t, ← Matrix.mulVec_smul]⟩

end RigidMotionAndRelativeEquilibrium

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Positive witness: rotation about the `z`-axis via `exp (t • ![0, 0, 1]^)` is both a rigid
motion and a relative equilibrium. -/
theorem isRigidMotion_and_isRelativeEquilibrium_exp {ι : Type*} (Q : ι → Fin 3 → ℝ) :
    let q : ℝ → ι → Fin 3 → ℝ :=
      fun t i ↦ NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ![0, 0, 1]) *ᵥ Q i
    IsRigidMotion q ∧ IsRelativeEquilibrium q := by
  intro q
  refine ⟨isRigidMotionOn_of_orthogonal
    (fun t _ ↦ (exp_crossProductMatrix_mem_specialOrthogonalGroup t ![0, 0, 1]).1) Q,
    ![0, 0, 1], fun t i ↦ ?_⟩
  simp only [q, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Nontrivial non-constant positive witness for `IsRigidMotion` and `IsRelativeEquilibrium`
with initial configuration `![1, 0, 0]` and nonzero velocity `![0, 1, 0]` at `t = 0`. -/
theorem exists_isRelativeEquilibrium_nonconst :
    ∃ q : ℝ → Fin 2 → Fin 3 → ℝ,
      IsRigidMotion q ∧ IsRelativeEquilibrium q ∧
        q 0 0 ≠ 0 ∧ HasDerivAt (fun t ↦ q t 0) ![0, 1, 0] 0 := by
  let Q : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
  let q : ℝ → Fin 2 → Fin 3 → ℝ :=
    fun t i ↦ NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ ![0, 0, 1]) *ᵥ Q i
  refine ⟨q, (isRigidMotion_and_isRelativeEquilibrium_exp Q).1,
    (isRigidMotion_and_isRelativeEquilibrium_exp Q).2, ?_, ?_⟩
  · simp only [q, Q, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    intro h0; have h00 := congrFun h0 0; simp at h00
  · have h := hasDerivAt_exp_smul_crossProductMatrix_mulVec ![0, 0, 1] (![1, 0, 0] : Fin 3 → ℝ) 0
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at h
    refine h.congr_deriv ?_; ext i; fin_cases i <;> simp

/-- Negative witness on a nontrivial index set: radial scaling is neither a rigid motion nor a
relative equilibrium. -/
theorem not_isRigidMotion_radialScaling :
    let q : ℝ → Fin 2 → Fin 3 → ℝ :=
      fun t i ↦ if i = 0 then (t + 1) • ![1, 0, 0] else ![0, 1, 0]
    ¬ IsRigidMotion q ∧ ¬ IsRelativeEquilibrium q := by
  intro q
  have hnrig : ¬ IsRigidMotion q := fun h ↦ by
    have h01 := isRigidMotion_iff.mp h 0 1 0 0
    simp [q, dotProduct, Fin.sum_univ_three] at h01
    norm_num at h01
  exact ⟨hnrig, fun hre ↦ hnrig (isRigidMotion_of_isRelativeEquilibrium hre)⟩

/-- Negative witness for skew-symmetry: the non-orthogonal scaling curve
`R(t) = (t + 1) • 1` has `bodySkewMat (R 0) (R' 0) = 1`, which is NOT skew-symmetric. -/
theorem not_transpose_bodySkewMat_scaling :
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ (t + 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let R' : Matrix (Fin 3) (Fin 3) ℝ := 1
    (∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) 0) ∧
      (bodySkewMat (R 0) R')ᵀ ≠ -bodySkewMat (R 0) R' := by
  refine ⟨fun i j ↦ ?_, fun heq ↦ ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)
    simpa only [Matrix.smul_apply, smul_eq_mul, one_mul] using
      h1.mul_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  · have h00 := congrFun (congrFun heq 0) 0; simp [bodySkewMat_def] at h00; norm_num at h00

end Witnesses

end Dynamics
