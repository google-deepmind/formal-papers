module

public import PaperLib.Algebra.Quaternion.RotationCover
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Three-Dimensional Attitude Rotations, Axis–Angle Quaternions, and Kinematics

Real Hamilton quaternion representation of three-dimensional proper rotations $\mathrm{SO}(3)$,
continuous-time rigid-body attitude kinematics, and the geodesic attitude angle on $\mathrm{SO}(3)$:

1. **Pure quaternion vector embedding** (`Quaternion.pureOfVec`, `Quaternion.vecOfQuat`):
   coordinate identification between $\mathbb{R}^3$ and pure Hamilton quaternions, norm-square
   isometry, and the pure Hamilton product formula in terms of dot and cross products.
2. **Axis–angle quaternions** (`Quaternion.axisAngle`): Hamilton half-angle parametrization
   $\cos(\theta/2) + \sin(\theta/2)\,u$, unit norm for unit axes, conjugation/periodicity laws, and
   composition along a common unit axis.
3. **Hamilton rotation matrix and double cover** (`Quaternion.rotMatrix`, `Quaternion.toSO3Hom`):
   homogeneous degree-$2$ rotation matrix on $\mathbb{H}[\mathbb{R}]$, unconditional conjugation
   identity $\mathrm{pure}(R(q)v) = q\,\mathrm{pure}(v)\,\overline{q}$, multiplicativity,
   orthogonality, determinant $\mathrm{nrd}(q)^3$, trace $4q_{\mathrm{re}}^2 - \mathrm{nrd}(q)$,
   double cover homomorphism $\mathrm{U}(\mathbb{H}[\mathbb{R}]) \to \mathrm{SO}(3)$ with kernel
   $\{\pm 1\}$, dot- and cross-product preservation, and Rodrigues' rotation formula.
4. **Attitude kinematic matrix and continuous-time derivatives** (`Quaternion.kinematicMatrix`):
   the $4 \times 3$ kinematic operator $W(q)$ satisfying
   $W(q)\omega \leftrightarrow q\,\mathrm{pure}(\omega)$, exact orthogonality and Gram identities,
   tangential projection norm, Cauchy–Schwarz directional bound, norm preservation, unconditional
   matrix kinematics $\dot{R} = R\widehat{\omega}$, and signed-dot-product attitude-error rate.
5. **Geodesic attitude angle** (`Quaternion.attitudeAngle`): the $\mathrm{SO}(3)$ geodesic angle
   $2\arccos|q_1 \cdot q_2| \in [0, \pi]$, double-cover invariance, zero-angle characterization,
   axis–angle evaluation, and trace identity
   $1 + 2\cos\Theta(q_1, q_2) = \mathrm{tr}(R(q_1)^\top R(q_2))$.
6. **Nontrivial witnesses**: quarter-turn about $e_3$, antipodal double-cover collision, and
   non-unit matrix failure to lie in $\mathrm{SO}(3)$.

## Main declarations

* `Quaternion.pureOfVec`, `Quaternion.vecOfQuat`, `Quaternion.pureOfVec_mul_pureOfVec`:
  embedding of `Fin 3 → ℝ` into pure quaternions and its Hamilton product.
* `Quaternion.axisAngle`, `Quaternion.normSq_axisAngle`, `Quaternion.axisAngle_mul_axisAngle`:
  Hamilton axis–angle quaternion and same-axis composition.
* `Quaternion.rotMatrix`, `Quaternion.pureOfVec_rotMatrix_mulVec`, `Quaternion.toSO3Hom`,
  `Quaternion.toSO3Hom_eq_one_iff`, `Quaternion.rotMatrix_axisAngle_mulVec`:
  3×3 Hamilton rotation matrix, double cover `unitary ℍ[ℝ] →* SO(3)`, and Rodrigues' formula.
* `Quaternion.kinematicMatrix`, `Quaternion.finFourLinearEquiv_kinematicMatrix_mulVec`,
  `Quaternion.kinematicMatrix_transpose_mul_self`,
  `Quaternion.dotProduct_kinematicMatrix_transpose_mulVec`,
  `Quaternion.hasDerivAt_dotProduct_self_of_kinematics`,
  `Quaternion.hasDerivAt_rotMatrix_of_kinematics`,
  `Quaternion.hasDerivAt_one_sub_abs_dotProduct_of_kinematics`:
  kinematic matrix `W(q)`, Gram/projection identities, and continuous-time attitude kinematics.
* `Quaternion.attitudeAngle`, `Quaternion.attitudeAngle_eq_zero_iff`,
  `Quaternion.one_add_two_mul_cos_attitudeAngle`: geodesic attitude angle and trace formula.
-/

public section

open scoped Matrix Quaternion

namespace Quaternion

/-! ### 1. Pure quaternion vector embedding -/

/-- Embed a three-dimensional vector `v : Fin 3 → ℝ` as the pure quaternion `⟨0, v 0, v 1, v 2⟩`. -/
def pureOfVec (v : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨0, v 0, v 1, v 2⟩

/-- Extract the imaginary vector part `![q.imI, q.imJ, q.imK]` of a real quaternion `q`. -/
def vecOfQuat (q : ℍ[ℝ]) : Fin 3 → ℝ :=
  ![q.imI, q.imJ, q.imK]

theorem pureOfVec_def (v : Fin 3 → ℝ) : pureOfVec v = ⟨0, v 0, v 1, v 2⟩ := (rfl)

theorem vecOfQuat_def (q : ℍ[ℝ]) : vecOfQuat q = ![q.imI, q.imJ, q.imK] := (rfl)

@[simp, grind =] theorem pureOfVec_re (v : Fin 3 → ℝ) : (pureOfVec v).re = 0 := (rfl)

@[simp, grind =] theorem pureOfVec_imI (v : Fin 3 → ℝ) : (pureOfVec v).imI = v 0 := (rfl)

@[simp, grind =] theorem pureOfVec_imJ (v : Fin 3 → ℝ) : (pureOfVec v).imJ = v 1 := (rfl)

@[simp, grind =] theorem pureOfVec_imK (v : Fin 3 → ℝ) : (pureOfVec v).imK = v 2 := (rfl)

@[simp, grind =] theorem vecOfQuat_apply_zero (q : ℍ[ℝ]) : vecOfQuat q 0 = q.imI := (rfl)

@[simp, grind =] theorem vecOfQuat_apply_one (q : ℍ[ℝ]) : vecOfQuat q 1 = q.imJ := (rfl)

@[simp, grind =] theorem vecOfQuat_apply_two (q : ℍ[ℝ]) : vecOfQuat q 2 = q.imK := (rfl)

@[simp, grind =] theorem vecOfQuat_pureOfVec (v : Fin 3 → ℝ) : vecOfQuat (pureOfVec v) = v := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem pureOfVec_vecOfQuat {q : ℍ[ℝ]} (hq : q.re = 0) :
    pureOfVec (vecOfQuat q) = q := by
  ext <;> simp [hq]

@[simp, grind =] theorem pureOfVec_zero : pureOfVec 0 = 0 := by
  ext <;> simp

@[simp, grind =] theorem pureOfVec_add (u v : Fin 3 → ℝ) :
    pureOfVec (u + v) = pureOfVec u + pureOfVec v := by
  ext <;> simp

@[simp, grind =] theorem pureOfVec_neg (v : Fin 3 → ℝ) : pureOfVec (-v) = -pureOfVec v := by
  ext <;> simp

@[simp, grind =] theorem pureOfVec_smul (c : ℝ) (v : Fin 3 → ℝ) :
    pureOfVec (c • v) = c • pureOfVec v := by
  ext <;> simp

@[simp, grind =] theorem vecOfQuat_zero : vecOfQuat 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem vecOfQuat_add (q₁ q₂ : ℍ[ℝ]) :
    vecOfQuat (q₁ + q₂) = vecOfQuat q₁ + vecOfQuat q₂ := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem vecOfQuat_neg (q : ℍ[ℝ]) : vecOfQuat (-q) = -vecOfQuat q := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem vecOfQuat_smul (c : ℝ) (q : ℍ[ℝ]) :
    vecOfQuat (c • q) = c • vecOfQuat q := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem star_pureOfVec (v : Fin 3 → ℝ) : star (pureOfVec v) = -pureOfVec v := by
  ext <;> simp

/-- The reduced norm of `pureOfVec v` equals the Euclidean squared norm `v ⬝ᵥ v`. -/
@[simp, grind =] theorem normSq_pureOfVec (v : Fin 3 → ℝ) :
    Quaternion.normSq (pureOfVec v) = dotProduct v v := by
  rw [normSq_def', dotProduct, Fin.sum_univ_three]
  simp only [pureOfVec_re, pureOfVec_imI, pureOfVec_imJ, pureOfVec_imK]
  ring

/-- The pure-quaternion embedding `Quaternion.pureOfVec` is injective. -/
theorem pureOfVec_injective : Function.Injective pureOfVec := fun u v huv ↦ by
  have h := congrArg vecOfQuat huv
  simpa using h

/-- Pure Hamilton product formula: `pureOfVec u * pureOfVec v = ⟨-(u ⬝ᵥ v), u ⨯₃ v⟩`. -/
theorem pureOfVec_mul_pureOfVec (u v : Fin 3 → ℝ) :
    pureOfVec u * pureOfVec v = ⟨-(dotProduct u v), (u ⨯₃ v) 0, (u ⨯₃ v) 1, (u ⨯₃ v) 2⟩ := by
  ext <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-! ### 2. Axis–angle quaternion -/

/-- Hamilton axis–angle quaternion for rotation by angle `θ` about axis `u : Fin 3 → ℝ`:
`⟨cos (θ / 2), u 0 * sin (θ / 2), u 1 * sin (θ / 2), u 2 * sin (θ / 2)⟩`. -/
noncomputable def axisAngle (θ : ℝ) (u : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨Real.cos (θ / 2), u 0 * Real.sin (θ / 2), u 1 * Real.sin (θ / 2), u 2 * Real.sin (θ / 2)⟩

theorem axisAngle_def (θ : ℝ) (u : Fin 3 → ℝ) :
    axisAngle θ u =
      ⟨Real.cos (θ / 2), u 0 * Real.sin (θ / 2), u 1 * Real.sin (θ / 2),
        u 2 * Real.sin (θ / 2)⟩ := (rfl)

@[simp, grind =] theorem axisAngle_re (θ : ℝ) (u : Fin 3 → ℝ) :
    (axisAngle θ u).re = Real.cos (θ / 2) := (rfl)

@[simp, grind =] theorem axisAngle_imI (θ : ℝ) (u : Fin 3 → ℝ) :
    (axisAngle θ u).imI = u 0 * Real.sin (θ / 2) := (rfl)

@[simp, grind =] theorem axisAngle_imJ (θ : ℝ) (u : Fin 3 → ℝ) :
    (axisAngle θ u).imJ = u 1 * Real.sin (θ / 2) := (rfl)

@[simp, grind =] theorem axisAngle_imK (θ : ℝ) (u : Fin 3 → ℝ) :
    (axisAngle θ u).imK = u 2 * Real.sin (θ / 2) := (rfl)

@[simp, grind =] theorem axisAngle_zero (u : Fin 3 → ℝ) : axisAngle 0 u = 1 := by
  ext <;> simp

@[simp, grind =] theorem axisAngle_two_pi (u : Fin 3 → ℝ) : axisAngle (2 * Real.pi) u = -1 := by
  have hpi : 2 * Real.pi / 2 = Real.pi := by ring
  ext <;> simp [hpi]

@[simp, grind =] theorem star_axisAngle (θ : ℝ) (u : Fin 3 → ℝ) :
    star (axisAngle θ u) = axisAngle (-θ) u := by
  have hneg : -θ / 2 = -(θ / 2) := by ring
  ext <;> simp [hneg]

/-- Negating the rotation angle conjugates the axis–angle quaternion. -/
theorem axisAngle_neg (θ : ℝ) (u : Fin 3 → ℝ) : axisAngle (-θ) u = star (axisAngle θ u) :=
  (star_axisAngle θ u).symm

@[simp, grind =] theorem axisAngle_add_two_pi (θ : ℝ) (u : Fin 3 → ℝ) :
    axisAngle (θ + 2 * Real.pi) u = -axisAngle θ u := by
  have hadd : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  ext <;> simp [hadd, Real.cos_add_pi, Real.sin_add_pi]

/-- For a unit axis `u` (`u ⬝ᵥ u = 1`), `axisAngle θ u` has reduced norm `1`. -/
theorem normSq_axisAngle {u : Fin 3 → ℝ} (hu : dotProduct u u = 1) (θ : ℝ) :
    Quaternion.normSq (axisAngle θ u) = 1 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  rw [normSq_def']
  simp only [axisAngle_re, axisAngle_imI, axisAngle_imJ, axisAngle_imK]
  calc Real.cos (θ / 2) ^ 2 + (u 0 * Real.sin (θ / 2)) ^ 2 +
        (u 1 * Real.sin (θ / 2)) ^ 2 + (u 2 * Real.sin (θ / 2)) ^ 2
      = Real.cos (θ / 2) ^ 2 + (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * Real.sin (θ / 2) ^ 2 := by ring
    _ = Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 := by rw [hu', one_mul]
    _ = 1 := Real.cos_sq_add_sin_sq (θ / 2)

/-- For a unit axis `u`, `axisAngle θ u` lies in the unit quaternion group `unitary ℍ[ℝ]`. -/
theorem axisAngle_mem_unitary {u : Fin 3 → ℝ} (hu : dotProduct u u = 1) (θ : ℝ) :
    axisAngle θ u ∈ unitary ℍ[ℝ] :=
  (mem_unitary_iff_normSq_eq_one _).mpr (normSq_axisAngle hu θ)

/-- Rotations about the same unit axis `u` compose by adding angles. -/
theorem axisAngle_mul_axisAngle {u : Fin 3 → ℝ} (hu : dotProduct u u = 1) (θ₁ θ₂ : ℝ) :
    axisAngle θ₁ u * axisAngle θ₂ u = axisAngle (θ₁ + θ₂) u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have hhalf : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  ext
  · simp [hhalf, Real.cos_add]
    linear_combination -Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * hu'
  · simp [hhalf, Real.sin_add]; ring
  · simp [hhalf, Real.sin_add]; ring
  · simp [hhalf, Real.sin_add]; ring

/-! ### 3. 3×3 Hamilton rotation matrix and double cover `U(ℍ[ℝ]) →* SO(3)` -/

/-- Homogeneous degree-$2$ Hamilton rotation matrix `rotMatrix q : Matrix (Fin 3) (Fin 3) ℝ`
representing conjugation `v ↦ q * pureOfVec v * star q` on pure quaternions. -/
def rotMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
        2 * (q.imI * q.imJ - q.re * q.imK),
        2 * (q.imI * q.imK + q.re * q.imJ)],
      ![2 * (q.imI * q.imJ + q.re * q.imK),
        q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
        2 * (q.imJ * q.imK - q.re * q.imI)],
      ![2 * (q.imI * q.imK - q.re * q.imJ),
        2 * (q.imJ * q.imK + q.re * q.imI),
        q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]]

theorem rotMatrix_def (q : ℍ[ℝ]) :
    rotMatrix q =
      Matrix.of
        ![![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
            2 * (q.imI * q.imJ - q.re * q.imK),
            2 * (q.imI * q.imK + q.re * q.imJ)],
          ![2 * (q.imI * q.imJ + q.re * q.imK),
            q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
            2 * (q.imJ * q.imK - q.re * q.imI)],
          ![2 * (q.imI * q.imK - q.re * q.imJ),
            2 * (q.imJ * q.imK + q.re * q.imI),
            q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]] := (rfl)

@[simp, grind =] theorem rotMatrix_zero_zero (q : ℍ[ℝ]) :
    rotMatrix q 0 0 = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := (rfl)

@[simp, grind =] theorem rotMatrix_zero_one (q : ℍ[ℝ]) :
    rotMatrix q 0 1 = 2 * (q.imI * q.imJ - q.re * q.imK) := (rfl)

@[simp, grind =] theorem rotMatrix_zero_two (q : ℍ[ℝ]) :
    rotMatrix q 0 2 = 2 * (q.imI * q.imK + q.re * q.imJ) := (rfl)

@[simp, grind =] theorem rotMatrix_one_zero (q : ℍ[ℝ]) :
    rotMatrix q 1 0 = 2 * (q.imI * q.imJ + q.re * q.imK) := (rfl)

@[simp, grind =] theorem rotMatrix_one_one (q : ℍ[ℝ]) :
    rotMatrix q 1 1 = q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2 := (rfl)

@[simp, grind =] theorem rotMatrix_one_two (q : ℍ[ℝ]) :
    rotMatrix q 1 2 = 2 * (q.imJ * q.imK - q.re * q.imI) := (rfl)

@[simp, grind =] theorem rotMatrix_two_zero (q : ℍ[ℝ]) :
    rotMatrix q 2 0 = 2 * (q.imI * q.imK - q.re * q.imJ) := (rfl)

@[simp, grind =] theorem rotMatrix_two_one (q : ℍ[ℝ]) :
    rotMatrix q 2 1 = 2 * (q.imJ * q.imK + q.re * q.imI) := (rfl)

@[simp, grind =] theorem rotMatrix_two_two (q : ℍ[ℝ]) :
    rotMatrix q 2 2 = q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2 := (rfl)

/-- For a unit quaternion `q` (`normSq q = 1`), the diagonal entries of `rotMatrix q` simplify to
`1 - 2 * (q.imJ ^ 2 + q.imK ^ 2)`, `1 - 2 * (q.imI ^ 2 + q.imK ^ 2)`, and
`1 - 2 * (q.imI ^ 2 + q.imJ ^ 2)`. -/
theorem rotMatrix_eq_one_sub_two_sq {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    rotMatrix q =
      Matrix.of
        ![![1 - 2 * (q.imJ ^ 2 + q.imK ^ 2),
            2 * (q.imI * q.imJ - q.re * q.imK),
            2 * (q.imI * q.imK + q.re * q.imJ)],
          ![2 * (q.imI * q.imJ + q.re * q.imK),
            1 - 2 * (q.imI ^ 2 + q.imK ^ 2),
            2 * (q.imJ * q.imK - q.re * q.imI)],
          ![2 * (q.imI * q.imK - q.re * q.imJ),
            2 * (q.imJ * q.imK + q.re * q.imI),
            1 - 2 * (q.imI ^ 2 + q.imJ ^ 2)]] := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    simpa [normSq_def'] using hq
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Unconditional conjugation identity: for every `q : ℍ[ℝ]` and `v : Fin 3 → ℝ`,
`pureOfVec (rotMatrix q *ᵥ v) = q * pureOfVec v * star q`. -/
theorem pureOfVec_rotMatrix_mulVec (q : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    pureOfVec (rotMatrix q *ᵥ v) = q * pureOfVec v * star q := by
  ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

@[simp, grind =] theorem rotMatrix_one : rotMatrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem rotMatrix_neg (q : ℍ[ℝ]) : rotMatrix (-q) = rotMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem rotMatrix_star (q : ℍ[ℝ]) : rotMatrix (star q) = (rotMatrix q)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Multiplicativity of the Hamilton rotation matrix:
`rotMatrix (q₁ * q₂) = rotMatrix q₁ * rotMatrix q₂`. -/
@[simp, grind =] theorem rotMatrix_mul (q₁ q₂ : ℍ[ℝ]) :
    rotMatrix (q₁ * q₂) = rotMatrix q₁ * rotMatrix q₂ := by
  refine Matrix.ext_of_mulVec_single fun i ↦ pureOfVec_injective ?_
  rw [← Matrix.mulVec_mulVec, pureOfVec_rotMatrix_mulVec, pureOfVec_rotMatrix_mulVec,
    pureOfVec_rotMatrix_mulVec, star_mul]
  simp only [mul_assoc]

private lemma rotMatrix_coe (r : ℝ) : rotMatrix (r : ℍ[ℝ]) = r ^ 2 • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Left orthogonality identity: `(rotMatrix q)ᵀ * rotMatrix q = normSq q ^ 2 • 1`. -/
theorem rotMatrix_transpose_mul_self (q : ℍ[ℝ]) :
    (rotMatrix q)ᵀ * rotMatrix q = Quaternion.normSq q ^ 2 • 1 := by
  have hsq : star q * q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
    ext
    · simp only [re_mul, re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
        QuaternionAlgebra.imK_star, re_coe, normSq_def']; ring
    · simp; ring
    · simp; ring
    · simp; ring
  rw [← rotMatrix_star, ← rotMatrix_mul, hsq, rotMatrix_coe]

/-- Right orthogonality identity: `rotMatrix q * (rotMatrix q)ᵀ = normSq q ^ 2 • 1`. -/
theorem rotMatrix_mul_transpose_self (q : ℍ[ℝ]) :
    rotMatrix q * (rotMatrix q)ᵀ = Quaternion.normSq q ^ 2 • 1 := by
  have hsq : q * star q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
    ext
    · simp only [re_mul, re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
        QuaternionAlgebra.imK_star, re_coe, normSq_def']; ring
    · simp; ring
    · simp; ring
    · simp; ring
  rw [← rotMatrix_star, ← rotMatrix_mul, hsq, rotMatrix_coe]

/-- Determinant of the Hamilton rotation matrix: `det (rotMatrix q) = normSq q ^ 3`. -/
theorem det_rotMatrix (q : ℍ[ℝ]) : (rotMatrix q).det = Quaternion.normSq q ^ 3 := by
  rw [Matrix.det_fin_three, normSq_def']
  simp only [rotMatrix_zero_zero, rotMatrix_zero_one, rotMatrix_zero_two,
    rotMatrix_one_zero, rotMatrix_one_one, rotMatrix_one_two,
    rotMatrix_two_zero, rotMatrix_two_one, rotMatrix_two_two]
  ring

/-- Trace of the Hamilton rotation matrix: `trace (rotMatrix q) = 4 * q.re ^ 2 - normSq q`. -/
theorem trace_rotMatrix (q : ℍ[ℝ]) :
    Matrix.trace (rotMatrix q) = 4 * q.re ^ 2 - Quaternion.normSq q := by
  rw [Matrix.trace_fin_three, normSq_def']
  simp only [rotMatrix_zero_zero, rotMatrix_one_one, rotMatrix_two_two]
  ring

/-- Every unit quaternion maps into the special orthogonal group `SO(3)`. -/
theorem rotMatrix_mem_specialOrthogonalGroup {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    rotMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff', rotMatrix_transpose_mul_self, hq]; simp
  · rw [det_rotMatrix, hq]; norm_num

/-- The quaternionic double-cover group homomorphism `unitary ℍ[ℝ] →* SO(3)`. -/
def toSO3Hom : unitary ℍ[ℝ] →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun q := ⟨rotMatrix q.val, rotMatrix_mem_specialOrthogonalGroup
    ((mem_unitary_iff_normSq_eq_one q.val).mp q.property)⟩
  map_one' := Subtype.ext rotMatrix_one
  map_mul' q₁ q₂ := Subtype.ext (rotMatrix_mul q₁.val q₂.val)

theorem toSO3Hom_def (q : unitary ℍ[ℝ]) :
    (toSO3Hom q : Matrix (Fin 3) (Fin 3) ℝ) = rotMatrix q.val := (rfl)

@[simp, grind =] theorem toSO3Hom_val (q : unitary ℍ[ℝ]) :
    (toSO3Hom q).val = rotMatrix q.val := (rfl)

/-- Kernel characterization of `toSO3Hom`: `toSO3Hom q = 1 ↔ q = 1 ∨ q = -1`. -/
theorem toSO3Hom_eq_one_iff (q : unitary ℍ[ℝ]) : toSO3Hom q = 1 ↔ q = 1 ∨ q = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htr := congrArg Matrix.trace (congrArg Subtype.val h)
    have hn : Quaternion.normSq q.val = 1 := (mem_unitary_iff_normSq_eq_one q.val).mp q.property
    simp only [toSO3Hom_val, OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat] at htr
    rw [trace_rotMatrix, hn] at htr
    have hre : q.val.re ^ 2 = 1 := by linarith
    have hn' : q.val.re ^ 2 + q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 = 1 := by
      simpa [normSq_def'] using hn
    have himI : q.val.imI = 0 := by nlinarith [sq_nonneg q.val.imJ, sq_nonneg q.val.imK]
    have himJ : q.val.imJ = 0 := by nlinarith [sq_nonneg q.val.imI, sq_nonneg q.val.imK]
    have himK : q.val.imK = 0 := by nlinarith [sq_nonneg q.val.imI, sq_nonneg q.val.imJ]
    rcases sq_eq_one_iff.mp hre with h1 | hm1
    · left; exact Subtype.ext <| by ext <;> simp [h1, himI, himJ, himK]
    · right
      exact Subtype.ext <| by
        ext <;> simp [Unitary.coe_neg, OneMemClass.coe_one, hm1, himI, himJ, himK]
  · rcases h with rfl | rfl
    · exact toSO3Hom.map_one
    · exact Subtype.ext <| by simp [Unitary.coe_neg, OneMemClass.coe_one]

@[grind =] theorem mem_ker_toSO3Hom_iff (q : unitary ℍ[ℝ]) :
    q ∈ toSO3Hom.ker ↔ q = 1 ∨ q = -1 :=
  MonoidHom.mem_ker.trans (toSO3Hom_eq_one_iff q)

/-- Exact two-to-one fiber characterization: `toSO3Hom q₁ = toSO3Hom q₂ ↔ q₁ = q₂ ∨ q₁ = -q₂`. -/
theorem toSO3Hom_eq_iff (q₁ q₂ : unitary ℍ[ℝ]) :
    toSO3Hom q₁ = toSO3Hom q₂ ↔ q₁ = q₂ ∨ q₁ = -q₂ := by
  have h1 : toSO3Hom q₁ = toSO3Hom q₂ ↔ toSO3Hom (q₁ * q₂⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
  rw [h1, toSO3Hom_eq_one_iff]
  constructor
  · rintro (heq | hneg)
    · left; exact mul_inv_eq_one.mp heq
    · right
      calc q₁ = (q₁ * q₂⁻¹) * q₂ := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = (-1) * q₂ := by rw [hneg]
        _ = -q₂ := Subtype.ext <| by simp
  · rintro (rfl | rfl)
    · left; exact mul_inv_cancel q₁
    · right; exact Subtype.ext <| by simp

/-- For a unit quaternion `q`, `rotMatrix q` preserves the Euclidean dot product on `ℝ³`. -/
theorem dotProduct_rotMatrix_mulVec {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (u v : Fin 3 → ℝ) :
    dotProduct (rotMatrix q *ᵥ u) (rotMatrix q *ᵥ v) = dotProduct u v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    rotMatrix_transpose_mul_self, hq]
  simp

/-- For a unit quaternion `q`, `rotMatrix q` preserves the 3D cross product. -/
theorem rotMatrix_mulVec_crossProduct {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (u v : Fin 3 → ℝ) :
    rotMatrix q *ᵥ (u ⨯₃ v) = (rotMatrix q *ᵥ u) ⨯₃ (rotMatrix q *ᵥ v) :=
  (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup
    (rotMatrix_mem_specialOrthogonalGroup hq) u v).symm

/-- Rodrigues' rotation formula for `rotMatrix (axisAngle θ u)` about a unit axis `u`. -/
theorem rotMatrix_axisAngle_mulVec {u : Fin 3 → ℝ} (hu : dotProduct u u = 1)
    (θ : ℝ) (v : Fin 3 → ℝ) :
    rotMatrix (axisAngle θ u) *ᵥ v =
      Real.cos θ • v + Real.sin θ • (u ⨯₃ v) + ((1 - Real.cos θ) * dotProduct u v) • u := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rwa [h2] at h
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rwa [h2] at h
  have h1sub : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2), hcos]
  rw [h1sub, hcos, hsin]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.vecHead,
      Matrix.vecTail]
    linear_combination -Real.sin (θ / 2) ^ 2 * v 0 * hu'
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.vecHead,
      Matrix.vecTail]
    linear_combination -Real.sin (θ / 2) ^ 2 * v 1 * hu'
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.vecHead,
      Matrix.vecTail]
    linear_combination -Real.sin (θ / 2) ^ 2 * v 2 * hu'

/-- Every axis–angle rotation about a unit axis `u` fixes `u`. -/
theorem rotMatrix_axisAngle_mulVec_self {u : Fin 3 → ℝ} (hu : dotProduct u u = 1) (θ : ℝ) :
    rotMatrix (axisAngle θ u) *ᵥ u = u := by
  rw [rotMatrix_axisAngle_mulVec hu θ u, cross_self, hu, smul_zero, add_zero, mul_one,
    ← add_smul, add_sub_cancel, one_smul]

/-! ### 4. Attitude kinematic matrix `W(q)` and continuous-time kinematics -/

/-- Attitude kinematic matrix `W(q) : Matrix (Fin 4) (Fin 3) ℝ` representing right multiplication by
a pure angular-velocity quaternion:
`finFourLinearEquiv (kinematicMatrix q *ᵥ ω) = q * pureOfVec ω`. -/
def kinematicMatrix (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of
    ![![-q.imI, -q.imJ, -q.imK],
      ![q.re, -q.imK, q.imJ],
      ![q.imK, q.re, -q.imI],
      ![-q.imJ, q.imI, q.re]]

theorem kinematicMatrix_def (q : ℍ[ℝ]) :
    kinematicMatrix q =
      Matrix.of
        ![![-q.imI, -q.imJ, -q.imK],
          ![q.re, -q.imK, q.imJ],
          ![q.imK, q.re, -q.imI],
          ![-q.imJ, q.imI, q.re]] := (rfl)

@[simp, grind =] theorem kinematicMatrix_zero_zero (q : ℍ[ℝ]) : kinematicMatrix q 0 0 = -q.imI :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_zero_one (q : ℍ[ℝ]) : kinematicMatrix q 0 1 = -q.imJ :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_zero_two (q : ℍ[ℝ]) : kinematicMatrix q 0 2 = -q.imK :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_one_zero (q : ℍ[ℝ]) : kinematicMatrix q 1 0 = q.re := (rfl)

@[simp, grind =] theorem kinematicMatrix_one_one (q : ℍ[ℝ]) : kinematicMatrix q 1 1 = -q.imK :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_one_two (q : ℍ[ℝ]) : kinematicMatrix q 1 2 = q.imJ := (rfl)

@[simp, grind =] theorem kinematicMatrix_two_zero (q : ℍ[ℝ]) : kinematicMatrix q 2 0 = q.imK :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_two_one (q : ℍ[ℝ]) : kinematicMatrix q 2 1 = q.re := (rfl)

@[simp, grind =] theorem kinematicMatrix_two_two (q : ℍ[ℝ]) : kinematicMatrix q 2 2 = -q.imI :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_three_zero (q : ℍ[ℝ]) : kinematicMatrix q 3 0 = -q.imJ :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_three_one (q : ℍ[ℝ]) : kinematicMatrix q 3 1 = q.imI :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_three_two (q : ℍ[ℝ]) : kinematicMatrix q 3 2 = q.re :=
  (rfl)

@[simp, grind =] theorem kinematicMatrix_zero : kinematicMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem kinematicMatrix_neg (q : ℍ[ℝ]) :
    kinematicMatrix (-q) = -kinematicMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem kinematicMatrix_add (q₁ q₂ : ℍ[ℝ]) :
    kinematicMatrix (q₁ + q₂) = kinematicMatrix q₁ + kinematicMatrix q₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem kinematicMatrix_smul (c : ℝ) (q : ℍ[ℝ]) :
    kinematicMatrix (c • q) = c • kinematicMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Under `finFourLinearEquiv`, `kinematicMatrix q *ᵥ ω` equals the Hamilton product
`q * pureOfVec ω`. -/
theorem finFourLinearEquiv_kinematicMatrix_mulVec (q : ℍ[ℝ]) (ω : Fin 3 → ℝ) :
    finFourLinearEquiv (kinematicMatrix q *ᵥ ω) = q * pureOfVec ω := by
  ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Exact orthogonality of `W(q)ᵀ` to `q`:
`(kinematicMatrix q)ᵀ *ᵥ finFourLinearEquiv.symm q = 0`. -/
theorem kinematicMatrix_transpose_mulVec_self (q : ℍ[ℝ]) :
    (kinematicMatrix q)ᵀ *ᵥ finFourLinearEquiv.symm q = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Every kinematic velocity `W(q) *ᵥ ω` is orthogonal to `q` in `ℝ⁴`. -/
theorem dotProduct_self_kinematicMatrix_mulVec (q : ℍ[ℝ]) (ω : Fin 3 → ℝ) :
    dotProduct (finFourLinearEquiv.symm q) (kinematicMatrix q *ᵥ ω) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, kinematicMatrix_transpose_mulVec_self,
    zero_dotProduct]

/-- Column Gram identity for the kinematic matrix:
`(kinematicMatrix q)ᵀ * kinematicMatrix q = normSq q • 1`. -/
theorem kinematicMatrix_transpose_mul_self (q : ℍ[ℝ]) :
    (kinematicMatrix q)ᵀ * kinematicMatrix q = Quaternion.normSq q • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, normSq_def'] <;> ring

/-- Squared norm of the tangential projection `(kinematicMatrix q)ᵀ *ᵥ p`:
`‖W(q)ᵀ p‖² = normSq q * ‖p‖² - (q · p)²`. -/
theorem dotProduct_kinematicMatrix_transpose_mulVec (q : ℍ[ℝ]) (p : Fin 4 → ℝ) :
    dotProduct ((kinematicMatrix q)ᵀ *ᵥ p) ((kinematicMatrix q)ᵀ *ᵥ p) =
      Quaternion.normSq q * dotProduct p p - (dotProduct (finFourLinearEquiv.symm q) p) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three,
    Fin.sum_univ_four, normSq_def', finFourLinearEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, kinematicMatrix_zero_zero, kinematicMatrix_zero_one,
    kinematicMatrix_zero_two, kinematicMatrix_one_zero, kinematicMatrix_one_one,
    kinematicMatrix_one_two, kinematicMatrix_two_zero, kinematicMatrix_two_one,
    kinematicMatrix_two_two, kinematicMatrix_three_zero, kinematicMatrix_three_one,
    kinematicMatrix_three_two]
  ring

/-- Cauchy–Schwarz directional bound on `p · (W(q) *ᵥ ω)`. -/
theorem sq_dotProduct_kinematicMatrix_mulVec_le (q : ℍ[ℝ]) (p : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    (dotProduct p (kinematicMatrix q *ᵥ ω)) ^ 2 ≤
      (Quaternion.normSq q * dotProduct p p - (dotProduct (finFourLinearEquiv.symm q) p) ^ 2) *
        dotProduct ω ω := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← dotProduct_kinematicMatrix_transpose_mulVec]
  set a : Fin 3 → ℝ := (kinematicMatrix q)ᵀ *ᵥ p
  have hcs : (dotProduct a ω) ^ 2 ≤ dotProduct a a * dotProduct ω ω := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (a 0 * ω 1 - a 1 * ω 0), sq_nonneg (a 0 * ω 2 - a 2 * ω 0),
      sq_nonneg (a 1 * ω 2 - a 2 * ω 1)]
  exact hcs

/-- Norm preservation along continuous-time quaternion attitude kinematics:
if `q'(t) = (1 / 2) • (W(q(t)) *ᵥ ω)`, then `(d/dt)(q(t) · q(t)) = 0`. -/
theorem hasDerivAt_dotProduct_self_of_kinematics {q : ℝ → Fin 4 → ℝ} {ω : Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω)) t) :
    HasDerivAt (fun s ↦ dotProduct (q s) (q s)) 0 t := by
  have hc : ∀ i : Fin 4,
      HasDerivAt (fun s ↦ q s i)
        ((1 / 2 : ℝ) * (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) i) t := fun i ↦
    hasDerivAt_pi.mp hq i
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 4, q s i * q s i)
      (∑ i : Fin 4,
        ((1 / 2 : ℝ) * (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) i * q t i +
          q t i * ((1 / 2 : ℝ) * (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) i))) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hc i).fun_mul (hc i)
  refine hsum.congr_deriv ?_
  have horth := dotProduct_self_kinematicMatrix_mulVec (finFourLinearEquiv (q t)) ω
  rw [LinearEquiv.symm_apply_apply] at horth
  calc
    (∑ i : Fin 4,
      ((1 / 2 : ℝ) * (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) i * q t i +
        q t i * ((1 / 2 : ℝ) * (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) i)))
      = dotProduct (q t) (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := horth

/-- Unconditional matrix attitude kinematics: if `q'(t) = (1 / 2) • (W(q(t)) *ᵥ ω)`, then
`(d/dt)(rotMatrix (q(t))) = rotMatrix (q(t)) * crossProductMatrix ℝ ω` (with no unit-norm
assumption on `q`). -/
theorem hasDerivAt_rotMatrix_of_kinematics {q : ℝ → Fin 4 → ℝ} {ω : Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω)) t) :
    HasDerivAt (fun s ↦ rotMatrix (finFourLinearEquiv (q s)))
      (rotMatrix (finFourLinearEquiv (q t)) * TauCeti.crossProductMatrix ℝ ω) t := by
  have hc : ∀ k : Fin 4,
      HasDerivAt (fun s ↦ q s k)
        ((1 / 2 : ℝ) * (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) k) t := fun k ↦
    hasDerivAt_pi.mp hq k
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have hsq : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * f') t := fun hf ↦
    ((hf.fun_mul hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ sq _)).congr_deriv (by ring)
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [rotMatrix_zero_zero, finFourLinearEquiv_apply]
    refine ((((hsq h0).fun_add (hsq h1)).fun_sub (hsq h2)).fun_sub (hsq h3)).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 0, 1 =>
    simp only [rotMatrix_zero_one, finFourLinearEquiv_apply]
    refine (((h1.fun_mul h2).fun_sub (h0.fun_mul h3)).const_mul 2).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 0, 2 =>
    simp only [rotMatrix_zero_two, finFourLinearEquiv_apply]
    refine (((h1.fun_mul h3).fun_add (h0.fun_mul h2)).const_mul 2).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 1, 0 =>
    simp only [rotMatrix_one_zero, finFourLinearEquiv_apply]
    refine (((h1.fun_mul h2).fun_add (h0.fun_mul h3)).const_mul 2).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 1, 1 =>
    simp only [rotMatrix_one_one, finFourLinearEquiv_apply]
    refine ((((hsq h0).fun_sub (hsq h1)).fun_add (hsq h2)).fun_sub (hsq h3)).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 1, 2 =>
    simp only [rotMatrix_one_two, finFourLinearEquiv_apply]
    refine (((h2.fun_mul h3).fun_sub (h0.fun_mul h1)).const_mul 2).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 2, 0 =>
    simp only [rotMatrix_two_zero, finFourLinearEquiv_apply]
    refine (((h1.fun_mul h3).fun_sub (h0.fun_mul h2)).const_mul 2).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 2, 1 =>
    simp only [rotMatrix_two_one, finFourLinearEquiv_apply]
    refine (((h2.fun_mul h3).fun_add (h0.fun_mul h1)).const_mul 2).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring
  | 2, 2 =>
    simp only [rotMatrix_two_two, finFourLinearEquiv_apply]
    refine ((((hsq h0).fun_sub (hsq h1)).fun_sub (hsq h2)).fun_add (hsq h3)).congr_deriv ?_
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      TauCeti.crossProductMatrix_apply]; ring

/-- Rate of change of the attitude error `1 - |q_goal · q(t)|` along quaternion kinematics when
`q_goal · q(t) ≠ 0`. -/
theorem hasDerivAt_one_sub_abs_dotProduct_of_kinematics {q : ℝ → Fin 4 → ℝ}
    {q_goal : Fin 4 → ℝ} {ω : Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω)) t)
    (hne : dotProduct q_goal (q t) ≠ 0) :
    HasDerivAt (fun s ↦ 1 - |dotProduct q_goal (q s)|)
      (-(1 / 2 : ℝ) * (if 0 < dotProduct q_goal (q t) then 1 else -1) *
        dotProduct q_goal (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω)) t := by
  have hg : HasDerivAt (fun s ↦ dotProduct q_goal (q s))
      ((1 / 2 : ℝ) * dotProduct q_goal (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω)) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 4, q_goal i * q s i)
        (∑ i : Fin 4,
          q_goal i * ((1 / 2 : ℝ) * (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω) i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hq i).const_mul (q_goal i)
    refine hsum.congr_deriv ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have habs : HasDerivAt (fun s ↦ |dotProduct q_goal (q s)|)
        ((-1 : ℝ) * ((1 / 2 : ℝ) *
          dotProduct q_goal (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω))) t :=
      HasDerivAt.comp t (hasDerivAt_abs_neg hlt) hg
    refine ((hasDerivAt_const t (1 : ℝ)).fun_sub habs).congr_deriv ?_
    simp [not_lt.mpr hlt.le]
  · have habs : HasDerivAt (fun s ↦ |dotProduct q_goal (q s)|)
        ((1 : ℝ) * ((1 / 2 : ℝ) *
          dotProduct q_goal (kinematicMatrix (finFourLinearEquiv (q t)) *ᵥ ω))) t :=
      HasDerivAt.comp t (hasDerivAt_abs_pos hgt) hg
    refine ((hasDerivAt_const t (1 : ℝ)).fun_sub habs).congr_deriv ?_
    simp [hgt]

/-! ### 5. Geodesic attitude angle on `SO(3)` -/

/-- Geodesic attitude angle `2 * arccos |q₁ · q₂|` between two quaternions on `SO(3)`. -/
noncomputable def attitudeAngle (q₁ q₂ : ℍ[ℝ]) : ℝ :=
  2 * Real.arccos |dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)|

theorem attitudeAngle_def (q₁ q₂ : ℍ[ℝ]) :
    attitudeAngle q₁ q₂ =
      2 * Real.arccos |dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)| :=
  (rfl)

/-- The geodesic attitude angle is always nonnegative. -/
theorem attitudeAngle_nonneg (q₁ q₂ : ℍ[ℝ]) : 0 ≤ attitudeAngle q₁ q₂ :=
  mul_nonneg (by norm_num) (Real.arccos_nonneg _)

/-- The geodesic attitude angle is bounded above by `π`. -/
theorem attitudeAngle_le_pi (q₁ q₂ : ℍ[ℝ]) : attitudeAngle q₁ q₂ ≤ Real.pi := by
  rw [attitudeAngle_def]
  have hle : Real.arccos |dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)| ≤
      Real.pi / 2 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith [Real.arcsin_nonneg.mpr
      (abs_nonneg (dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)))]
  linarith

/-- Symmetry of the geodesic attitude angle. -/
theorem attitudeAngle_comm (q₁ q₂ : ℍ[ℝ]) : attitudeAngle q₁ q₂ = attitudeAngle q₂ q₁ := by
  rw [attitudeAngle_def, attitudeAngle_def, dotProduct_comm]

@[simp, grind =] theorem attitudeAngle_neg_left (q₁ q₂ : ℍ[ℝ]) :
    attitudeAngle (-q₁) q₂ = attitudeAngle q₁ q₂ := by
  rw [attitudeAngle_def, attitudeAngle_def, map_neg, neg_dotProduct, abs_neg]

@[simp, grind =] theorem attitudeAngle_neg_right (q₁ q₂ : ℍ[ℝ]) :
    attitudeAngle q₁ (-q₂) = attitudeAngle q₁ q₂ := by
  rw [attitudeAngle_def, attitudeAngle_def, map_neg, dotProduct_neg, abs_neg]

private lemma dotProduct_symm_eq_re_star_mul (q₁ q₂ : ℍ[ℝ]) :
    dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂) = (star q₁ * q₂).re := by
  simp [dotProduct, Fin.sum_univ_four]

private lemma abs_dotProduct_symm_le_one {q₁ q₂ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) (h₂ : Quaternion.normSq q₂ = 1) :
    |dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)| ≤ 1 := by
  have hv₁ : dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₁) = 1 := by
    rw [dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, h₁]
  have hv₂ : dotProduct (finFourLinearEquiv.symm q₂) (finFourLinearEquiv.symm q₂) = 1 := by
    rw [dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, h₂]
  set v₁ := finFourLinearEquiv.symm q₁
  set v₂ := finFourLinearEquiv.symm q₂
  have hsq : (dotProduct v₁ v₂) ^ 2 ≤ 1 := by
    have h1' : v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2 + v₁ 3 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_four, sq] using hv₁
    have h2' : v₂ 0 ^ 2 + v₂ 1 ^ 2 + v₂ 2 ^ 2 + v₂ 3 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_four, sq] using hv₂
    have hd : dotProduct v₁ v₂ = v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 + v₁ 2 * v₂ 2 + v₁ 3 * v₂ 3 := by
      simp [dotProduct, Fin.sum_univ_four]
    rw [hd]
    nlinarith [sq_nonneg (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0), sq_nonneg (v₁ 0 * v₂ 2 - v₁ 2 * v₂ 0),
      sq_nonneg (v₁ 0 * v₂ 3 - v₁ 3 * v₂ 0), sq_nonneg (v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1),
      sq_nonneg (v₁ 1 * v₂ 3 - v₁ 3 * v₂ 1), sq_nonneg (v₁ 2 * v₂ 3 - v₁ 3 * v₂ 2)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every unit quaternion has attitude angle `0` from itself. -/
theorem attitudeAngle_self {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) : attitudeAngle q q = 0 := by
  rw [attitudeAngle_def, dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, hq, abs_one,
    Real.arccos_one, mul_zero]

/-- Two unit quaternions have zero geodesic attitude angle if and only if they coincide up to
sign (represent the same rotation in `SO(3)`). -/
theorem attitudeAngle_eq_zero_iff {q₁ q₂ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) (h₂ : Quaternion.normSq q₂ = 1) :
    attitudeAngle q₁ q₂ = 0 ↔ q₁ = q₂ ∨ q₁ = -q₂ := by
  have habs : |dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)| ≤ 1 :=
    abs_dotProduct_symm_le_one h₁ h₂
  have h1 : dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₁) = 1 := by
    rw [dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, h₁]
  have h2 : dotProduct (finFourLinearEquiv.symm q₂) (finFourLinearEquiv.symm q₂) = 1 := by
    rw [dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, h₂]
  have hge_iff :
      1 ≤ |dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)| ↔
        |dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)| = 1 :=
    ⟨fun h ↦ le_antisymm habs h, ge_of_eq⟩
  rw [attitudeAngle_def, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Real.arccos_eq_zero, hge_iff, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro (hd | hd)
    · left
      have hdiff : dotProduct (finFourLinearEquiv.symm (q₁ - q₂))
          (finFourLinearEquiv.symm (q₁ - q₂)) = 0 := by
        rw [map_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, dotProduct_comm
          (finFourLinearEquiv.symm q₂), hd]
        ring
      rw [dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, normSq_eq_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    · right
      have hsum : dotProduct (finFourLinearEquiv.symm (q₁ + q₂))
          (finFourLinearEquiv.symm (q₁ + q₂)) = 0 := by
        rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, dotProduct_comm
          (finFourLinearEquiv.symm q₂), hd]
        ring
      rw [dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, normSq_eq_zero] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
  · rintro (rfl | rfl)
    · left; exact h1
    · right; rw [map_neg, neg_dotProduct, h2]

/-- For `|θ| ≤ π`, the geodesic attitude angle from `axisAngle θ u` to `1` equals `|θ|`. -/
theorem attitudeAngle_axisAngle_one (u : Fin 3 → ℝ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    attitudeAngle (axisAngle θ u) 1 = |θ| := by
  rw [attitudeAngle_def]
  have hd : dotProduct (finFourLinearEquiv.symm (axisAngle θ u)) (finFourLinearEquiv.symm 1) =
      Real.cos (θ / 2) := by
    simp [dotProduct, Fin.sum_univ_four]
  rw [hd]
  have hcos_eq : Real.cos (θ / 2) = Real.cos (|θ| / 2) := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, neg_div, Real.cos_neg]
  have hcos_nonneg : 0 ≤ Real.cos (|θ| / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ, Real.pi_pos], by linarith⟩
  rw [hcos_eq, abs_of_nonneg hcos_nonneg,
    Real.arccos_cos (by linarith [abs_nonneg θ]) (by linarith [Real.pi_pos])]
  ring

/-- Trace–angle identity on `SO(3)`: for unit quaternions `q₁, q₂`,
`1 + 2 * cos (attitudeAngle q₁ q₂) = trace ((rotMatrix q₁)ᵀ * rotMatrix q₂)`. -/
theorem one_add_two_mul_cos_attitudeAngle {q₁ q₂ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) (h₂ : Quaternion.normSq q₂ = 1) :
    1 + 2 * Real.cos (attitudeAngle q₁ q₂) = Matrix.trace ((rotMatrix q₁)ᵀ * rotMatrix q₂) := by
  have habs := abs_dotProduct_symm_le_one h₁ h₂
  rw [attitudeAngle_def, Real.cos_two_mul,
    Real.cos_arccos (by linarith [abs_nonneg (dotProduct (finFourLinearEquiv.symm q₁)
      (finFourLinearEquiv.symm q₂))]) habs,
    sq_abs, dotProduct_symm_eq_re_star_mul, ← rotMatrix_star, ← rotMatrix_mul, trace_rotMatrix,
    map_mul, normSq_star, h₁, h₂, mul_one]
  ring

/-! ### 6. Positive and negative witnesses -/

/-- Positive witness: a quarter-turn about `e₃` rotates `e₁` to `e₂`. -/
theorem rotMatrix_axisAngle_pi_div_two_e3_e1 :
    rotMatrix (axisAngle (Real.pi / 2) ![0, 0, 1]) *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
  have hu : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![0, 0, 1] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [rotMatrix_axisAngle_mulVec hu (Real.pi / 2) ![1, 0, 0], Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply]

/-- Double-cover witness: `axisAngle π e₃` and its negation are distinct unit quaternions mapping
to the same 3×3 rotation matrix. -/
theorem axisAngle_pi_ne_neg_and_rotMatrix_eq :
    axisAngle Real.pi ![0, 0, 1] ≠ -axisAngle Real.pi ![0, 0, 1] ∧
      rotMatrix (axisAngle Real.pi ![0, 0, 1]) = rotMatrix (-axisAngle Real.pi ![0, 0, 1]) := by
  refine ⟨fun h ↦ ?_, (rotMatrix_neg _).symm⟩
  have hk := congrArg QuaternionAlgebra.imK h
  simp [Real.sin_pi_div_two] at hk
  norm_num at hk

/-- Negative witness: the non-unit scalar quaternion `2` does not map into `SO(3)`. -/
theorem rotMatrix_two_not_mem_specialOrthogonalGroup :
    rotMatrix (2 : ℍ[ℝ]) ∉ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro hmem
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp hmem).2
  rw [det_rotMatrix] at hdet
  have hn : Quaternion.normSq (2 : ℍ[ℝ]) = 4 := by
    rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) from rfl, normSq_coe]; norm_num
  rw [hn] at hdet
  norm_num at hdet

end Quaternion
