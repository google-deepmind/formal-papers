module

public import PaperLib.Analysis.Matrix.StrohFamily
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Stroh Matrix Pencils, Trigonometric Rotation, and Barnett–Lothe Integrals

Given real square matrices `T R Q : Matrix n n ℝ`, this module develops the planar rotational
acoustic pencil `(strohRotatedT, strohRotatedR, strohRotatedQ)`, the `2n × 2n` complex Stroh block
operator `strohBlock`, rotational positive definiteness `IsRotationalPosDef`, and the
Barnett–Lothe integral matrices `barnettLotheH` and `barnettLotheS` under standard Lean axioms.

## Main declarations

- **Rotated coefficients, Stroh block operator, and Barnett–Lothe integrals**:
  `Matrix.strohRotatedT`, `Matrix.strohRotatedR`, `Matrix.strohRotatedQ`, `Matrix.strohBlock`,
  `Matrix.strohRotatedBlock`, `Matrix.strohLeftFactor`, `Matrix.strohRightFactor`,
  `Matrix.IsRotationalPosDef`, `Matrix.barnettLotheH`, `Matrix.barnettLotheS`.
- **Symmetry, periodicity, skew-Hamiltonian identity, and trigonometric rotation law**:
  `Matrix.isSymm_strohRotatedT`, `Matrix.isSymm_strohRotatedQ`, `Matrix.strohRotatedT_zero`,
  `Matrix.strohRotatedR_zero`, `Matrix.strohRotatedQ_zero`, `Matrix.strohRotatedT_pi_div_two`,
  `Matrix.strohRotatedR_pi_div_two`, `Matrix.strohRotatedQ_pi_div_two`,
  `Matrix.strohRotatedQ_eq_strohRotatedT_add_pi_div_two`, `Matrix.strohRotatedT_add_pi`,
  `Matrix.strohRotatedR_add_pi`, `Matrix.strohRotatedQ_add_pi`,
  `Matrix.isRotationalPosDef_iff_forall`, `Matrix.strohLeftFactor_mul_strohBlock`,
  `Matrix.conjTranspose_strohBlock_mul_symplectic_add`,
  `Matrix.strohRotatedBlock_mul_cos_add_I_sin_smul`.
- **Real-line quadratic pencil equivalence and imaginary-axis spectral exclusion**:
  `Matrix.isRotationalPosDef_iff_Ioo_neg_pi_div_two`, `Matrix.isRotationalPosDef_iff_pencil`,
  `Matrix.isRotationalPosDef_iff_pencil_add`, `Matrix.IsRotationalPosDef.posDef_left`,
  `Matrix.IsRotationalPosDef.posDef_right`,
  `Matrix.IsRotationalPosDef.det_complex_pencil_add_ne_zero`,
  `Matrix.IsRotationalPosDef.det_complex_pencil_sub_ne_zero`,
  `Matrix.IsRotationalPosDef.re_ne_zero_of_mem_spectrum_strohBlock`.
- **Barnett–Lothe positive definiteness, openness, and parametric continuity**:
  `Matrix.isSymm_barnettLotheH`, `Matrix.IsRotationalPosDef.isSymm_barnettLotheH`,
  `Matrix.IsRotationalPosDef.posDef_barnettLotheH`,
  `Matrix.IsRotationalPosDef.isUnit_barnettLotheH`,
  `Matrix.IsRotationalPosDef.posDef_inv_barnettLotheH`,
  `Matrix.IsRotationalPosDef.barnettLotheH_eq_pi_smul_fuMielkeH`,
  `Matrix.IsRotationalPosDef.barnettLotheS_eq_neg_pi_smul_fuMielkeS`,
  `Matrix.IsRotationalPosDef.eventually_nhds`,
  `Matrix.IsRotationalPosDef.continuousAt_barnettLotheH`,
  `Matrix.IsRotationalPosDef.continuousAt_barnettLotheS`.
- **Two-dimensional witnesses and sharpness**:
  `Matrix.strohCoupledWitnessR`, `Matrix.isRotationalPosDef_one_strohCoupledWitnessR_four`,
  `Matrix.not_isRotationalPosDef_one_zero_neg_one`,
  `Matrix.I_mem_spectrum_strohBlock_one_zero_neg_one`.

## References

- A. N. Stroh, *Steady state problems in anisotropic elasticity*, J. Math. Phys. 41 (1962),
  77–103.
- D. M. Barnett and J. Lothe, *Synthesis of the sextic and the integral formalism for
  dislocations, Greens functions, and surface waves in anisotropic elastic solids*, Phys. Norv. 7
  (1973), 13–19.
- A. Mielke and P. Sprenger, *Quasiconvexity at the boundary and a simple variational formulation
  of Agmon's condition*, J. Elasticity 51 (1998), 23–41.
- Y. B. Fu and A. Mielke, *A new identity for the surface-impedance matrix and its application to
  the determination of surface-wave speeds*, Proc. R. Soc. Lond. A 458 (2002), 2523–2543.
* Marius Apetrii, Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff,
  *Propagation of Love waves in linear elastic isotropic Cosserat materials*, arXiv:2505.11103
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace Matrix

/-! ### 1. Rotated Acoustic Matrices, Stroh Block Operator, and Barnett–Lothe Integrals -/

section RotatedDefs

variable {n : Type*}

/-- The rotated leading Stroh coefficient matrix
`cos² θ • T - (sin θ cos θ) • (R + Rᵀ) + sin² θ • Q`. -/
@[expose] noncomputable def strohRotatedT (T R Q : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  strohFamilyT T Q R θ

theorem strohRotatedT_def (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedT T R Q θ =
      Real.cos θ ^ 2 • T - (Real.sin θ * Real.cos θ) • (R + Rᵀ) + Real.sin θ ^ 2 • Q := by
  rw [strohRotatedT, strohFamilyT]

@[simp, grind =]
theorem strohRotatedT_apply (T R Q : Matrix n n ℝ) (θ : ℝ) (i j : n) :
    strohRotatedT T R Q θ i j =
      Real.cos θ ^ 2 * T i j - Real.sin θ * Real.cos θ * (R i j + R j i) +
        Real.sin θ ^ 2 * Q i j := by
  rw [strohRotatedT, strohFamilyT]; rfl

/-- The rotated coupling Stroh coefficient matrix
`cos² θ • R + (sin θ cos θ) • (T - Q) - sin² θ • Rᵀ`. -/
@[expose] noncomputable def strohRotatedR (T R Q : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  strohFamilyR T Q R θ

theorem strohRotatedR_def (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedR T R Q θ =
      Real.cos θ ^ 2 • R + (Real.sin θ * Real.cos θ) • (T - Q) - Real.sin θ ^ 2 • Rᵀ := by
  rw [strohRotatedR, strohFamilyR]

@[simp, grind =]
theorem strohRotatedR_apply (T R Q : Matrix n n ℝ) (θ : ℝ) (i j : n) :
    strohRotatedR T R Q θ i j =
      Real.cos θ ^ 2 * R i j + Real.sin θ * Real.cos θ * (T i j - Q i j) -
        Real.sin θ ^ 2 * R j i := by
  rw [strohRotatedR, strohFamilyR]; rfl

/-- The rotated complementary Stroh coefficient matrix
`cos² θ • Q + (sin θ cos θ) • (R + Rᵀ) + sin² θ • T`. -/
@[expose] noncomputable def strohRotatedQ (T R Q : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  strohFamilyQ T Q R θ

theorem strohRotatedQ_def (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedQ T R Q θ =
      Real.cos θ ^ 2 • Q + (Real.sin θ * Real.cos θ) • (R + Rᵀ) + Real.sin θ ^ 2 • T := by
  rw [strohRotatedQ, strohFamilyQ]

@[simp, grind =]
theorem strohRotatedQ_apply (T R Q : Matrix n n ℝ) (θ : ℝ) (i j : n) :
    strohRotatedQ T R Q θ i j =
      Real.cos θ ^ 2 * Q i j + Real.sin θ * Real.cos θ * (R i j + R j i) +
        Real.sin θ ^ 2 * T i j := by
  rw [strohRotatedQ, strohFamilyQ]; rfl

/-- Rotational positive definiteness of `(T, R, Q)`: `strohRotatedT T R Q θ` is symmetric positive
definite for every angle `θ ∈ [0, π]`. -/
def IsRotationalPosDef (T R Q : Matrix n n ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, (strohRotatedT T R Q θ).PosDef

theorem isRotationalPosDef_def (T R Q : Matrix n n ℝ) :
    IsRotationalPosDef T R Q = ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, (strohRotatedT T R Q θ).PosDef := by
  rw [IsRotationalPosDef]

@[simp, grind =]
theorem isRotationalPosDef_iff {T R Q : Matrix n n ℝ} :
    IsRotationalPosDef T R Q ↔ ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, (strohRotatedT T R Q θ).PosDef := by
  rw [IsRotationalPosDef]

end RotatedDefs

section PencilFactorDefs

variable {n : Type*} [DecidableEq n]

/-- The left block-triangular pencil factor `[[T, 0], [-i R, 1]]` of the Stroh matrix. -/
noncomputable def strohLeftFactor (T R : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (T.map (algebraMap ℝ ℂ)) 0
    ((-Complex.I) • R.map (algebraMap ℝ ℂ)) 1

theorem strohLeftFactor_def (T R : Matrix n n ℝ) :
    strohLeftFactor T R =
      Matrix.fromBlocks (T.map (algebraMap ℝ ℂ)) 0
        ((-Complex.I) • R.map (algebraMap ℝ ℂ)) 1 := by
  rw [strohLeftFactor]

/-- The right linear pencil factor `[[i Rᵀ, 1], [Q, 0]]` of the Stroh matrix. -/
noncomputable def strohRightFactor (R Q : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (Complex.I • Rᵀ.map (algebraMap ℝ ℂ)) 1
    (Q.map (algebraMap ℝ ℂ)) 0

theorem strohRightFactor_def (R Q : Matrix n n ℝ) :
    strohRightFactor R Q =
      Matrix.fromBlocks (Complex.I • Rᵀ.map (algebraMap ℝ ℂ)) 1
        (Q.map (algebraMap ℝ ℂ)) 0 := by
  rw [strohRightFactor]

end PencilFactorDefs

section BlockAndIntegralDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `2n × 2n` complex Stroh block matrix associated with `(T, R, Q)`, with blocks
`[[i T⁻¹ Rᵀ, T⁻¹], [Q - R T⁻¹ Rᵀ, i R T⁻¹]]`. -/
noncomputable def strohBlock (T R Q : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks
    (Complex.I • (T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ))
    (T⁻¹.map (algebraMap ℝ ℂ))
    ((Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ))
    (Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ))

theorem strohBlock_def (T R Q : Matrix n n ℝ) :
    strohBlock T R Q =
      Matrix.fromBlocks
        (Complex.I • (T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ))
        (T⁻¹.map (algebraMap ℝ ℂ))
        ((Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ))
        (Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ)) := by
  rw [strohBlock]

/-- The rotated `2n × 2n` complex Stroh block matrix at angle `θ`. -/
noncomputable def strohRotatedBlock (T R Q : Matrix n n ℝ) (θ : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  strohBlock (strohRotatedT T R Q θ) (strohRotatedR T R Q θ) (strohRotatedQ T R Q θ)

theorem strohRotatedBlock_def (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedBlock T R Q θ =
      strohBlock (strohRotatedT T R Q θ) (strohRotatedR T R Q θ) (strohRotatedQ T R Q θ) := by
  rw [strohRotatedBlock]

/-- The Barnett–Lothe compliance integral matrix `H(T, R, Q) = ∫ θ in 0..π, (T_θ)⁻¹`. -/
noncomputable def barnettLotheH (T R Q : Matrix n n ℝ) : Matrix n n ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (strohRotatedT T R Q θ)⁻¹

theorem barnettLotheH_def (T R Q : Matrix n n ℝ) :
    barnettLotheH T R Q = ∫ θ in (0 : ℝ)..Real.pi, (strohRotatedT T R Q θ)⁻¹ := by
  rw [barnettLotheH]

/-- The Barnett–Lothe coupling integral matrix `S(T, R, Q) = ∫ θ in 0..π, (T_θ)⁻¹ * (R_θ)ᵀ`. -/
noncomputable def barnettLotheS (T R Q : Matrix n n ℝ) : Matrix n n ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ

theorem barnettLotheS_def (T R Q : Matrix n n ℝ) :
    barnettLotheS T R Q =
      ∫ θ in (0 : ℝ)..Real.pi, (strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ := by
  rw [barnettLotheS]

end BlockAndIntegralDefs

/-! ### 2. Symmetry, Periodicity, Skew-Hamiltonian Structure, and Trigonometric Rotation Law -/

section TrigAndPeriodicity

variable {n : Type*}

/-- `strohRotatedT T R Q θ` is symmetric whenever `T` and `Q` are symmetric. -/
theorem isSymm_strohRotatedT {T R Q : Matrix n n ℝ} (hT : T.IsSymm) (hQ : Q.IsSymm) (θ : ℝ) :
    (strohRotatedT T R Q θ).IsSymm := by
  apply Matrix.ext; intro i j
  simp only [transpose_apply, strohRotatedT_apply, hT.apply, hQ.apply, add_comm (R j i) (R i j)]

/-- `strohRotatedQ T R Q θ` is symmetric whenever `T` and `Q` are symmetric. -/
theorem isSymm_strohRotatedQ {T R Q : Matrix n n ℝ} (hT : T.IsSymm) (hQ : Q.IsSymm) (θ : ℝ) :
    (strohRotatedQ T R Q θ).IsSymm := by
  apply Matrix.ext; intro i j
  simp only [transpose_apply, strohRotatedQ_apply, hT.apply, hQ.apply, add_comm (R j i) (R i j)]

/-- At angle `θ = 0`, `strohRotatedT T R Q 0 = T`. -/
@[simp]
theorem strohRotatedT_zero (T R Q : Matrix n n ℝ) : strohRotatedT T R Q 0 = T :=
  strohFamilyT_zero T Q R

/-- At angle `θ = 0`, `strohRotatedR T R Q 0 = R`. -/
@[simp]
theorem strohRotatedR_zero (T R Q : Matrix n n ℝ) : strohRotatedR T R Q 0 = R :=
  strohFamilyR_zero T Q R

/-- At angle `θ = 0`, `strohRotatedQ T R Q 0 = Q`. -/
@[simp]
theorem strohRotatedQ_zero (T R Q : Matrix n n ℝ) : strohRotatedQ T R Q 0 = Q :=
  strohFamilyQ_zero T Q R

/-- At angle `θ = π / 2`, `strohRotatedT T R Q (π / 2) = Q`. -/
@[simp]
theorem strohRotatedT_pi_div_two (T R Q : Matrix n n ℝ) :
    strohRotatedT T R Q (Real.pi / 2) = Q := by
  apply Matrix.ext; intro i j; simp [strohRotatedT_apply]

/-- At angle `θ = π / 2`, `strohRotatedR T R Q (π / 2) = -Rᵀ`. -/
@[simp]
theorem strohRotatedR_pi_div_two (T R Q : Matrix n n ℝ) :
    strohRotatedR T R Q (Real.pi / 2) = -Rᵀ := by
  apply Matrix.ext; intro i j; simp [strohRotatedR_apply]

/-- At angle `θ = π / 2`, `strohRotatedQ T R Q (π / 2) = T`. -/
@[simp]
theorem strohRotatedQ_pi_div_two (T R Q : Matrix n n ℝ) :
    strohRotatedQ T R Q (Real.pi / 2) = T := by
  apply Matrix.ext; intro i j; simp [strohRotatedQ_apply]

/-- Shifting the rotation angle by `π / 2` turns `strohRotatedT` into `strohRotatedQ`. -/
theorem strohRotatedQ_eq_strohRotatedT_add_pi_div_two (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedQ T R Q θ = strohRotatedT T R Q (θ + Real.pi / 2) :=
  (strohFamilyT_add_pi_div_two T Q R θ).symm

/-- `strohRotatedT T R Q` is `π`-periodic in `θ`. -/
@[simp]
theorem strohRotatedT_add_pi (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedT T R Q (θ + Real.pi) = strohRotatedT T R Q θ :=
  strohFamilyT_add_pi T Q R θ

/-- `strohRotatedR T R Q` is `π`-periodic in `θ`. -/
@[simp]
theorem strohRotatedR_add_pi (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedR T R Q (θ + Real.pi) = strohRotatedR T R Q θ :=
  strohFamilyR_add_pi T Q R θ

/-- `strohRotatedQ T R Q` is `π`-periodic in `θ`. -/
@[simp]
theorem strohRotatedQ_add_pi (T R Q : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedQ T R Q (θ + Real.pi) = strohRotatedQ T R Q θ :=
  strohFamilyQ_add_pi T Q R θ

/-- `Function.Periodic` wrapper for `strohRotatedT T R Q` with period `π`. -/
theorem periodic_strohRotatedT (T R Q : Matrix n n ℝ) :
    Function.Periodic (strohRotatedT T R Q) Real.pi :=
  strohRotatedT_add_pi T R Q

/-- `Function.Periodic` wrapper for `strohRotatedR T R Q` with period `π`. -/
theorem periodic_strohRotatedR (T R Q : Matrix n n ℝ) :
    Function.Periodic (strohRotatedR T R Q) Real.pi :=
  strohRotatedR_add_pi T R Q

/-- `Function.Periodic` wrapper for `strohRotatedQ T R Q` with period `π`. -/
theorem periodic_strohRotatedQ (T R Q : Matrix n n ℝ) :
    Function.Periodic (strohRotatedQ T R Q) Real.pi :=
  strohRotatedQ_add_pi T R Q

/-- By `π`-periodicity, rotational positive definiteness on `[0, π]` is equivalent to positive
definiteness of `strohRotatedT T R Q θ` for all real angles `θ`. -/
theorem isRotationalPosDef_iff_forall {T R Q : Matrix n n ℝ} :
    IsRotationalPosDef T R Q ↔ ∀ θ : ℝ, (strohRotatedT T R Q θ).PosDef := by
  constructor
  · intro hrot θ
    let k : ℤ := ⌊θ / Real.pi⌋
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle : (k : ℝ) * Real.pi ≤ θ := (le_div_iff₀ hpi).mp (Int.floor_le (θ / Real.pi))
    have hlt : θ < ((k : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (θ / Real.pi))
    have hmem : θ - (k : ℝ) * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith, by linarith⟩
    have hper := (periodic_strohRotatedT T R Q).int_mul k (θ - (k : ℝ) * Real.pi)
    rw [sub_add_cancel] at hper
    rw [hper]
    exact hrot _ hmem
  · exact fun h θ _ ↦ h θ

/-- If `IsRotationalPosDef T R Q` holds, then `strohRotatedT T R Q θ` is positive definite for
every `θ : ℝ`. -/
theorem IsRotationalPosDef.posDef {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q)
    (θ : ℝ) : (strohRotatedT T R Q θ).PosDef :=
  isRotationalPosDef_iff_forall.mp hrot θ

private lemma map_real_conjTranspose (M : Matrix n n ℝ) :
    (M.map (algebraMap ℝ ℂ))ᴴ = Mᵀ.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [conjTranspose_apply]

private lemma map_real_sub (A B : Matrix n n ℝ) :
    (A - B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) - B.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j; simp

private lemma map_real_add (A B : Matrix n n ℝ) :
    (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j; simp

private lemma map_real_smul (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).map (algebraMap ℝ ℂ) = (c : ℂ) • A.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j; simp

private lemma cos_smul_strohRotatedT_add_sin_smul_transpose {T R Q : Matrix n n ℝ}
    (hT : T.IsSymm) (hQ : Q.IsSymm) (θ : ℝ) :
    Real.cos θ • strohRotatedT T R Q θ + Real.sin θ • (strohRotatedR T R Q θ)ᵀ =
      Real.cos θ • T - Real.sin θ • R := by
  apply Matrix.ext; intro i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, transpose_apply,
    strohRotatedT_apply, strohRotatedR_apply, hT.apply, hQ.apply, smul_eq_mul]
  linear_combination (Real.cos θ * T i j - Real.sin θ * R i j) * Real.cos_sq_add_sin_sq θ

private lemma cos_smul_strohRotatedR_add_sin_smul_strohRotatedQ (T R Q : Matrix n n ℝ) (θ : ℝ) :
    Real.cos θ • strohRotatedR T R Q θ + Real.sin θ • strohRotatedQ T R Q θ =
      Real.sin θ • T + Real.cos θ • R := by
  apply Matrix.ext; intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, strohRotatedR_apply, strohRotatedQ_apply,
    smul_eq_mul]
  linear_combination (Real.sin θ * T i j + Real.cos θ * R i j) * Real.cos_sq_add_sin_sq θ

private lemma cos_smul_transpose_sub_sin_smul_strohRotatedT {T R Q : Matrix n n ℝ}
    (hT : T.IsSymm) (hQ : Q.IsSymm) (θ : ℝ) :
    Real.cos θ • (strohRotatedR T R Q θ)ᵀ - Real.sin θ • strohRotatedT T R Q θ =
      Real.cos θ • Rᵀ - Real.sin θ • Q := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, transpose_apply, strohRotatedR_apply,
    strohRotatedT_apply, hT.apply, hQ.apply, smul_eq_mul]
  linear_combination (Real.cos θ * R j i - Real.sin θ * Q i j) * Real.cos_sq_add_sin_sq θ

private lemma cos_smul_strohRotatedQ_sub_sin_smul_strohRotatedR (T R Q : Matrix n n ℝ) (θ : ℝ) :
    Real.cos θ • strohRotatedQ T R Q θ - Real.sin θ • strohRotatedR T R Q θ =
      Real.sin θ • Rᵀ + Real.cos θ • Q := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, transpose_apply,
    strohRotatedQ_apply, strohRotatedR_apply, smul_eq_mul]
  linear_combination (Real.sin θ * R j i + Real.cos θ * Q i j) * Real.cos_sq_add_sin_sq θ

end TrigAndPeriodicity

section BlockIdentities

private lemma map_real_mul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  apply Matrix.ext; intro i j
  simp [Matrix.mul_apply]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At angle `θ = 0`, `strohRotatedBlock T R Q 0 = strohBlock T R Q`. -/
@[simp]
theorem strohRotatedBlock_zero (T R Q : Matrix n n ℝ) :
    strohRotatedBlock T R Q 0 = strohBlock T R Q := by
  simp [strohRotatedBlock_def]

private noncomputable def strohLeftInvFactor (T R : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (T⁻¹.map (algebraMap ℝ ℂ)) 0
    (Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ)) 1

private lemma strohLeftInvFactor_mul_strohLeftFactor {T R : Matrix n n ℝ} (hT : IsUnit T) :
    strohLeftInvFactor T R * strohLeftFactor T R = 1 := by
  have hdet : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT
  have hinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
  rw [strohLeftInvFactor, strohLeftFactor_def, fromBlocks_multiply]
  have h11 : T⁻¹.map (algebraMap ℝ ℂ) * T.map (algebraMap ℝ ℂ) = 1 := by
    rw [← map_real_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _)]
  have h21 :
      Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ) * T.map (algebraMap ℝ ℂ) +
        1 * (-Complex.I) • R.map (algebraMap ℝ ℂ) = 0 := by
    rw [smul_mul_assoc, ← map_real_mul, Matrix.mul_assoc, hinv, Matrix.mul_one, Matrix.one_mul,
      neg_smul, add_neg_cancel]
  rw [h11, h21]
  simp [fromBlocks_one]

private lemma strohLeftInvFactor_mul_strohRightFactor (T R Q : Matrix n n ℝ) :
    strohLeftInvFactor T R * strohRightFactor R Q = strohBlock T R Q := by
  rw [strohLeftInvFactor, strohRightFactor_def, strohBlock_def, fromBlocks_multiply]
  have h11 :
      T⁻¹.map (algebraMap ℝ ℂ) * (Complex.I • Rᵀ.map (algebraMap ℝ ℂ)) =
        Complex.I • (T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) := by
    rw [mul_smul_comm, ← map_real_mul]
  have h21 :
      Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ) * (Complex.I • Rᵀ.map (algebraMap ℝ ℂ)) +
        1 * Q.map (algebraMap ℝ ℂ) = (Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) := by
    rw [Matrix.one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
      ← map_real_mul, map_real_sub]
    abel
  rw [h11, h21]
  simp

/-- **Left block factorization of the Stroh matrix**: when `T` is invertible,
`strohLeftFactor T R * strohBlock T R Q = strohRightFactor R Q`. -/
theorem strohLeftFactor_mul_strohBlock {T : Matrix n n ℝ} (R Q : Matrix n n ℝ) (hT : IsUnit T) :
    strohLeftFactor T R * strohBlock T R Q = strohRightFactor R Q := by
  have hdet : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT
  have hmul : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  rw [strohLeftFactor_def, strohBlock_def, strohRightFactor_def, fromBlocks_multiply]
  have h11 :
      T.map (algebraMap ℝ ℂ) * (Complex.I • (T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ)) =
        Complex.I • Rᵀ.map (algebraMap ℝ ℂ) := by
    rw [mul_smul_comm, ← map_real_mul, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  have h12 : T.map (algebraMap ℝ ℂ) * T⁻¹.map (algebraMap ℝ ℂ) = 1 := by
    rw [← map_real_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h21 :
      (-Complex.I) • R.map (algebraMap ℝ ℂ) * (Complex.I • (T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ)) +
        1 * (Q - R * T⁻¹ * Rᵀ).map (algebraMap ℝ ℂ) = Q.map (algebraMap ℝ ℂ) := by
    have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
    rw [Matrix.one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hI, one_smul, ← map_real_mul,
      ← Matrix.mul_assoc, map_real_sub]
    abel
  have h22 :
      (-Complex.I) • R.map (algebraMap ℝ ℂ) * T⁻¹.map (algebraMap ℝ ℂ) +
        1 * (Complex.I • (R * T⁻¹).map (algebraMap ℝ ℂ)) = 0 := by
    rw [Matrix.one_mul, smul_mul_assoc, ← map_real_mul, neg_smul, neg_add_cancel]
  rw [h11, h12, h21, h22]
  simp

/-- **Skew-Hamiltonian identity for the Stroh matrix**: when `T` and `Q` are symmetric,
`(strohBlock T R Q)ᴴ * J + J * strohBlock T R Q = 0` for the canonical symplectic block matrix
`J = fromBlocks 0 1 (-1) 0` (using Lean's `Matrix.transpose_nonsing_inv`). -/
theorem conjTranspose_strohBlock_mul_symplectic_add {T R Q : Matrix n n ℝ} (hT : T.IsSymm)
    (hQ : Q.IsSymm) :
    (strohBlock T R Q)ᴴ * Matrix.fromBlocks (0 : Matrix n n ℂ) 1 (-1) 0 +
      Matrix.fromBlocks (0 : Matrix n n ℂ) 1 (-1) 0 * strohBlock T R Q = 0 := by
  have hTinv_symm : (T⁻¹)ᵀ = T⁻¹ := by
    rw [transpose_nonsing_inv, hT.eq]
  have hTR_tr : (T⁻¹ * Rᵀ)ᵀ = R * T⁻¹ := by
    rw [transpose_mul, transpose_transpose, hTinv_symm]
  have hRT_tr : (R * T⁻¹)ᵀ = T⁻¹ * Rᵀ := by
    rw [transpose_mul, hTinv_symm]
  have hSchur_tr : (Q - R * T⁻¹ * Rᵀ)ᵀ = Q - R * T⁻¹ * Rᵀ := by
    rw [transpose_sub, hQ.eq, transpose_mul, transpose_mul, transpose_transpose, hTinv_symm,
      Matrix.mul_assoc]
  rw [strohBlock_def, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add]
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_I, map_real_conjTranspose,
    hTR_tr, hTinv_symm, hSchur_tr, hRT_tr]
  simp [neg_smul, fromBlocks_zero]

/-- **Exact trigonometric rotation law for the Stroh block matrix**: when `T` and `Q` are
symmetric and both `T` and `strohRotatedT T R Q θ` are invertible,
`N_θ * (cos θ • 1 + (i sin θ) • N) = cos θ • N + (i sin θ) • 1`. -/
theorem strohRotatedBlock_mul_cos_add_I_sin_smul {T R Q : Matrix n n ℝ} (θ : ℝ) (hT : T.IsSymm)
    (hQ : Q.IsSymm) (hTu : IsUnit T) (hTθu : IsUnit (strohRotatedT T R Q θ)) :
    strohRotatedBlock T R Q θ *
        (Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) +
          (Complex.I * Real.sin θ) • strohBlock T R Q) =
      Real.cos θ • strohBlock T R Q +
        (Complex.I * Real.sin θ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  set Tθ := strohRotatedT T R Q θ
  set Rθ := strohRotatedR T R Q θ
  set Qθ := strohRotatedQ T R Q θ
  set L₀ := strohLeftFactor T R
  set K₀ := strohRightFactor R Q
  set Lθ := strohLeftFactor Tθ Rθ
  set Kθ := strohRightFactor Rθ Qθ
  set N := strohBlock T R Q
  set W : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    Matrix.fromBlocks (c • (1 : Matrix n n ℂ)) (-(Complex.I * s) • 1)
      (-(Complex.I * s) • 1) (c • 1)
  have hc_smul : ∀ M : Matrix (n ⊕ n) (n ⊕ n) ℂ, Real.cos θ • M = c • M := fun M ↦ by
    apply Matrix.ext; intro a b; simp [c]
  rw [hc_smul 1, hc_smul N]
  have hWL : W * L₀ = c • Lθ - (Complex.I * s) • Kθ := by
    dsimp only [L₀, Lθ, Kθ]
    rw [strohLeftFactor_def, strohLeftFactor_def, strohRightFactor_def, fromBlocks_multiply,
      sub_eq_add_neg, fromBlocks_smul, fromBlocks_smul, fromBlocks_neg, fromBlocks_add]
    have h11 :
        c • (1 : Matrix n n ℂ) * T.map (algebraMap ℝ ℂ) +
          (-(Complex.I * s) • (1 : Matrix n n ℂ)) * ((-Complex.I) • R.map (algebraMap ℝ ℂ)) =
        c • Tθ.map (algebraMap ℝ ℂ) +
          -((Complex.I * s) • (Complex.I • Rθᵀ.map (algebraMap ℝ ℂ))) := by
      have hre := congrArg (fun M : Matrix n n ℝ ↦ M.map (algebraMap ℝ ℂ))
        (cos_smul_strohRotatedT_add_sin_smul_transpose (R := R) hT hQ θ)
      rw [map_real_add, map_real_sub, map_real_smul, map_real_smul, map_real_smul,
        map_real_smul] at hre
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul]
      have hI1 : -Complex.I * -(Complex.I * s) = -s := by
        calc -Complex.I * -(Complex.I * s) = (Complex.I * Complex.I) * s := by ring
          _ = -s := by rw [Complex.I_mul_I]; ring
      have hI2 : (Complex.I * s) * Complex.I = -s := by
        calc (Complex.I * s) * Complex.I = (Complex.I * Complex.I) * s := by ring
          _ = -s := by rw [Complex.I_mul_I]; ring
      rw [hI1, hI2, neg_smul, neg_smul, neg_neg]
      simpa [c, s, Tθ, Rθ, sub_eq_add_neg] using hre.symm
    have h21 :
        (-(Complex.I * s) • (1 : Matrix n n ℂ)) * T.map (algebraMap ℝ ℂ) +
          c • (1 : Matrix n n ℂ) * ((-Complex.I) • R.map (algebraMap ℝ ℂ)) =
        c • ((-Complex.I) • Rθ.map (algebraMap ℝ ℂ)) +
          -((Complex.I * s) • Qθ.map (algebraMap ℝ ℂ)) := by
      have hre := congrArg (fun M : Matrix n n ℝ ↦ (-Complex.I) • M.map (algebraMap ℝ ℂ))
        (cos_smul_strohRotatedR_add_sin_smul_strohRotatedQ T R Q θ)
      simp only [map_real_add, map_real_smul, smul_add, smul_smul] at hre
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul]
      have hlhs : -(Complex.I * s) • T.map (algebraMap ℝ ℂ) =
          (-Complex.I * s) • T.map (algebraMap ℝ ℂ) := by congr 1; ring
      have hrhs : (c * -Complex.I) • Rθ.map (algebraMap ℝ ℂ) +
          -((Complex.I * s) • Qθ.map (algebraMap ℝ ℂ)) =
          (-Complex.I * c) • Rθ.map (algebraMap ℝ ℂ) +
            (-Complex.I * s) • Qθ.map (algebraMap ℝ ℂ) := by
        rw [← neg_smul]; congr 1 <;> congr 1 <;> ring
      rw [hlhs, hrhs]
      simpa [c, s, Rθ, Qθ] using hre.symm
    rw [h11, h21]
    simp
  have hWK : W * K₀ = c • Kθ - (Complex.I * s) • Lθ := by
    dsimp only [K₀, Kθ, Lθ]
    rw [strohRightFactor_def, strohRightFactor_def, strohLeftFactor_def, fromBlocks_multiply,
      sub_eq_add_neg, fromBlocks_smul, fromBlocks_smul, fromBlocks_neg, fromBlocks_add]
    have h11 :
        c • (1 : Matrix n n ℂ) * (Complex.I • Rᵀ.map (algebraMap ℝ ℂ)) +
          (-(Complex.I * s) • (1 : Matrix n n ℂ)) * Q.map (algebraMap ℝ ℂ) =
        c • (Complex.I • Rθᵀ.map (algebraMap ℝ ℂ)) +
          -((Complex.I * s) • Tθ.map (algebraMap ℝ ℂ)) := by
      have hre := congrArg (fun M : Matrix n n ℝ ↦ Complex.I • M.map (algebraMap ℝ ℂ))
        (cos_smul_transpose_sub_sin_smul_strohRotatedT (R := R) hT hQ θ)
      simp only [map_real_sub, map_real_smul, smul_sub, smul_smul] at hre
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul]
      have hlhs : (Complex.I * c) • Rᵀ.map (algebraMap ℝ ℂ) +
          (-(Complex.I * s)) • Q.map (algebraMap ℝ ℂ) =
          (Complex.I * c) • Rᵀ.map (algebraMap ℝ ℂ) -
            (Complex.I * s) • Q.map (algebraMap ℝ ℂ) := by
        rw [sub_eq_add_neg, ← neg_smul]
      have hrhs : (c * Complex.I) • Rθᵀ.map (algebraMap ℝ ℂ) +
          -((Complex.I * s) • Tθ.map (algebraMap ℝ ℂ)) =
          (Complex.I * c) • Rθᵀ.map (algebraMap ℝ ℂ) -
            (Complex.I * s) • Tθ.map (algebraMap ℝ ℂ) := by
        rw [← sub_eq_add_neg]; congr 1; congr 1; ring
      rw [hlhs, hrhs]
      simpa [c, s, Tθ, Rθ] using hre.symm
    have h21 :
        (-(Complex.I * s) • (1 : Matrix n n ℂ)) * (Complex.I • Rᵀ.map (algebraMap ℝ ℂ)) +
          c • (1 : Matrix n n ℂ) * Q.map (algebraMap ℝ ℂ) =
        c • Qθ.map (algebraMap ℝ ℂ) +
          -((Complex.I * s) • ((-Complex.I) • Rθ.map (algebraMap ℝ ℂ))) := by
      have hre := congrArg (fun M : Matrix n n ℝ ↦ M.map (algebraMap ℝ ℂ))
        (cos_smul_strohRotatedQ_sub_sin_smul_strohRotatedR T R Q θ)
      rw [map_real_sub, map_real_add, map_real_smul, map_real_smul, map_real_smul,
        map_real_smul] at hre
      simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul]
      have hI1 : Complex.I * -(Complex.I * s) = s := by
        calc Complex.I * -(Complex.I * s) = -(Complex.I * Complex.I) * s := by ring
          _ = s := by rw [Complex.I_mul_I]; ring
      have hI2 : (Complex.I * s) * -Complex.I = s := by
        calc (Complex.I * s) * -Complex.I = -(Complex.I * Complex.I) * s := by ring
          _ = s := by rw [Complex.I_mul_I]; ring
      rw [hI1, hI2]
      simpa [c, s, Rθ, Qθ, sub_eq_add_neg] using hre.symm
    rw [h11, h21]
    simp
  have hrel : (c • Lθ - (Complex.I * s) • Kθ) * N = c • Kθ - (Complex.I * s) • Lθ := by
    rw [← hWL, Matrix.mul_assoc, strohLeftFactor_mul_strohBlock R Q hTu, hWK]
  have hKL : Kθ * (c • 1 + (Complex.I * s) • N) = Lθ * (c • N + (Complex.I * s) • 1) := by
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc] at hrel
    rw [Matrix.mul_add, Matrix.mul_add, mul_smul_comm, Matrix.mul_one, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, Matrix.mul_one]
    have hadd := congrArg (· + ((Complex.I * s) • (Kθ * N) + (Complex.I * s) • Lθ)) hrel
    abel_nf at hadd ⊢
    exact hadd.symm
  calc strohRotatedBlock T R Q θ * (c • 1 + (Complex.I * s) • N)
      = (strohLeftInvFactor Tθ Rθ * Kθ) * (c • 1 + (Complex.I * s) • N) := by
          rw [strohRotatedBlock_def, strohLeftInvFactor_mul_strohRightFactor]
    _ = strohLeftInvFactor Tθ Rθ * (Kθ * (c • 1 + (Complex.I * s) • N)) := by
          rw [Matrix.mul_assoc]
    _ = strohLeftInvFactor Tθ Rθ * (Lθ * (c • N + (Complex.I * s) • 1)) := by
          rw [hKL]
    _ = (strohLeftInvFactor Tθ Rθ * Lθ) * (c • N + (Complex.I * s) • 1) := by
          rw [← Matrix.mul_assoc]
    _ = c • N + (Complex.I * s) • 1 := by
          rw [strohLeftInvFactor_mul_strohLeftFactor hTθu, Matrix.one_mul]

end BlockIdentities

/-! ### 3. Real-Line Pencil Equivalence and Exclusion of Imaginary Stroh Eigenvalues -/

section PencilEquivalence

variable {n : Type*}

/-- Under `IsRotationalPosDef T R Q`, the leading matrix `T` is symmetric positive definite. -/
theorem IsRotationalPosDef.posDef_left {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    T.PosDef := by
  simpa using hrot 0 ⟨le_rfl, Real.pi_nonneg⟩

/-- Under `IsRotationalPosDef T R Q`, the complementary matrix `Q` is symmetric positive
definite. -/
theorem IsRotationalPosDef.posDef_right {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    Q.PosDef := by
  have hmem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simpa using hrot (Real.pi / 2) hmem

/-- Under `IsRotationalPosDef T R Q`, `T` is symmetric. -/
theorem IsRotationalPosDef.isSymm_left {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    T.IsSymm :=
  isHermitian_iff_isSymm.mp hrot.posDef_left.isHermitian

/-- Under `IsRotationalPosDef T R Q`, `Q` is symmetric. -/
theorem IsRotationalPosDef.isSymm_right {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    Q.IsSymm :=
  isHermitian_iff_isSymm.mp hrot.posDef_right.isHermitian

/-- Characterization of `IsRotationalPosDef T R Q` via open angles `φ ∈ (-π/2, π/2)` shifted by
`θ = φ + π/2`. -/
theorem isRotationalPosDef_iff_Ioo_neg_pi_div_two {T R Q : Matrix n n ℝ} :
    IsRotationalPosDef T R Q ↔
      T.PosDef ∧
        ∀ φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
          (Real.sin φ ^ 2 • T + (Real.sin φ * Real.cos φ) • (R + Rᵀ) +
            Real.cos φ ^ 2 • Q).PosDef := by
  have hshift (φ : ℝ) :
      strohRotatedT T R Q (φ + Real.pi / 2) =
        Real.sin φ ^ 2 • T + (Real.sin φ * Real.cos φ) • (R + Rᵀ) + Real.cos φ ^ 2 • Q := by
    rw [← strohRotatedQ_eq_strohRotatedT_add_pi_div_two, strohRotatedQ_def]
    abel
  constructor
  · intro hrot
    refine ⟨hrot.posDef_left, fun φ hφ ↦ ?_⟩
    rw [← hshift φ]
    exact hrot (φ + Real.pi / 2) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  · rintro ⟨hT, hφ⟩ θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | hgt
    · simpa using hT
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · have hpi : strohRotatedT T R Q Real.pi = T := by
          simpa using strohRotatedT_add_pi T R Q 0
        rwa [hpi]
      · have hmem : θ - Real.pi / 2 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
          ⟨by linarith, by linarith⟩
        have heq : θ - Real.pi / 2 + Real.pi / 2 = θ := sub_add_cancel θ (Real.pi / 2)
        rw [← heq, hshift]
        exact hφ _ hmem

/-- **Real-line quadratic pencil equivalence (positive sign)**: `IsRotationalPosDef T R Q` holds
if and only if `T` is positive definite and `r² • T + r • (R + Rᵀ) + Q` is positive definite for
every `r : ℝ`. -/
theorem isRotationalPosDef_iff_pencil_add {T R Q : Matrix n n ℝ} :
    IsRotationalPosDef T R Q ↔
      T.PosDef ∧ ∀ r : ℝ, (r ^ 2 • T + r • (R + Rᵀ) + Q).PosDef := by
  rw [isRotationalPosDef_iff_forall]
  exact (strohFamilyT_posDef_iff_pencil_posDef T Q R).trans
    ⟨fun ⟨hT, _, hP⟩ ↦ ⟨hT, hP⟩, fun ⟨hT, hP⟩ ↦ ⟨hT, by simpa using hP 0, hP⟩⟩

/-- **Real-line quadratic pencil equivalence**: `IsRotationalPosDef T R Q` holds if and only if
`T` is positive definite and `r² • T - r • (R + Rᵀ) + Q` is positive definite for every `r : ℝ`. -/
theorem isRotationalPosDef_iff_pencil {T R Q : Matrix n n ℝ} :
    IsRotationalPosDef T R Q ↔
      T.PosDef ∧ ∀ r : ℝ, (r ^ 2 • T - r • (R + Rᵀ) + Q).PosDef := by
  rw [isRotationalPosDef_iff_pencil_add]
  refine and_congr_right' ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have hneg := h (-r)
    have heq : (-r) ^ 2 • T + (-r) • (R + Rᵀ) + Q = r ^ 2 • T - r • (R + Rᵀ) + Q := by
      rw [neg_sq, neg_smul, sub_eq_add_neg]
    rwa [heq] at hneg
  · have hneg := h (-r)
    have heq : (-r) ^ 2 • T - (-r) • (R + Rᵀ) + Q = r ^ 2 • T + r • (R + Rᵀ) + Q := by
      rw [neg_sq, neg_smul, sub_neg_eq_add]
    rwa [heq] at hneg

/-- Under `IsRotationalPosDef T R Q`, `r² • T - r • (R + Rᵀ) + Q` is positive definite for all
`r : ℝ`. -/
theorem IsRotationalPosDef.posDef_pencil_sub {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (r : ℝ) :
    (r ^ 2 • T - r • (R + Rᵀ) + Q).PosDef :=
  (isRotationalPosDef_iff_pencil.mp hrot).2 r

/-- Under `IsRotationalPosDef T R Q`, `r² • T + r • (R + Rᵀ) + Q` is positive definite for all
`r : ℝ`. -/
theorem IsRotationalPosDef.posDef_pencil_add {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (r : ℝ) :
    (r ^ 2 • T + r • (R + Rᵀ) + Q).PosDef :=
  (isRotationalPosDef_iff_pencil_add.mp hrot).2 r

end PencilEquivalence

section ImaginaryAxisExclusion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Under `IsRotationalPosDef T R Q`, `T` is invertible. -/
theorem IsRotationalPosDef.isUnit_left {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    IsUnit T :=
  hrot.posDef_left.isUnit

/-- Under `IsRotationalPosDef T R Q`, `Q` is invertible. -/
theorem IsRotationalPosDef.isUnit_right {T R Q : Matrix n n ℝ} (hrot : IsRotationalPosDef T R Q) :
    IsUnit Q :=
  hrot.posDef_right.isUnit

/-- Under `IsRotationalPosDef T R Q`, the complexified quadratic pencil
`r² T_ℂ + r (R + Rᵀ)_ℂ + Q_ℂ` has nonzero determinant for every real `r`. -/
theorem IsRotationalPosDef.det_complex_pencil_add_ne_zero {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (r : ℝ) :
    ((r : ℂ) ^ 2 • T.map (algebraMap ℝ ℂ) + (r : ℂ) • (R + Rᵀ).map (algebraMap ℝ ℂ) +
      Q.map (algebraMap ℝ ℂ)).det ≠ 0 := by
  have hpd := hrot.posDef_pencil_add r
  have hmap :
      (r : ℂ) ^ 2 • T.map (algebraMap ℝ ℂ) + (r : ℂ) • (R + Rᵀ).map (algebraMap ℝ ℂ) +
        Q.map (algebraMap ℝ ℂ) =
      (algebraMap ℝ ℂ).mapMatrix (r ^ 2 • T + r • (R + Rᵀ) + Q) := by
    apply Matrix.ext; intro i j; simp
  rw [hmap, ← RingHom.map_det, ne_eq, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
  exact hpd.det_pos.ne'

/-- Under `IsRotationalPosDef T R Q`, the complexified quadratic pencil
`r² T_ℂ - r (R + Rᵀ)_ℂ + Q_ℂ` has nonzero determinant for every real `r`. -/
theorem IsRotationalPosDef.det_complex_pencil_sub_ne_zero {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (r : ℝ) :
    ((r : ℂ) ^ 2 • T.map (algebraMap ℝ ℂ) - (r : ℂ) • (R + Rᵀ).map (algebraMap ℝ ℂ) +
      Q.map (algebraMap ℝ ℂ)).det ≠ 0 := by
  have hpd := hrot.posDef_pencil_sub r
  have hmap :
      (r : ℂ) ^ 2 • T.map (algebraMap ℝ ℂ) - (r : ℂ) • (R + Rᵀ).map (algebraMap ℝ ℂ) +
        Q.map (algebraMap ℝ ℂ) =
      (algebraMap ℝ ℂ).mapMatrix (r ^ 2 • T - r • (R + Rᵀ) + Q) := by
    apply Matrix.ext; intro i j; simp
  rw [hmap, ← RingHom.map_det, ne_eq, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
  exact hpd.det_pos.ne'

/-- **Exclusion of purely imaginary Stroh eigenvalues**: under `IsRotationalPosDef T R Q`, every
spectral value `μ ∈ spectrum ℂ (strohBlock T R Q)` satisfies `μ.re ≠ 0`. -/
theorem IsRotationalPosDef.re_ne_zero_of_mem_spectrum_strohBlock {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (strohBlock T R Q)) :
    μ.re ≠ 0 := by
  intro hre
  let r : ℝ := μ.im
  have hμ_eq : μ = Complex.I * (r : ℂ) := by
    apply Complex.ext <;> simp [r, hre]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hz_ker
  have hLN : strohLeftFactor T R *ᵥ (strohBlock T R Q *ᵥ z) = strohRightFactor R Q *ᵥ z := by
    rw [mulVec_mulVec, strohLeftFactor_mul_strohBlock R Q hrot.isUnit_left]
  rw [← hz_ker, mulVec_smul, hμ_eq] at hLN
  let u : n → ℂ := z ∘ Sum.inl
  let v : n → ℂ := z ∘ Sum.inr
  have hz_sum : Sum.elim u v = z := Sum.elim_comp_inl_inr z
  rw [← hz_sum, strohLeftFactor_def, strohRightFactor_def, fromBlocks_mulVec,
    fromBlocks_mulVec] at hLN
  simp only [zero_mulVec, add_zero, one_mulVec, smul_mulVec] at hLN
  have htop :
      (Complex.I * (r : ℂ)) • (T.map (algebraMap ℝ ℂ) *ᵥ u) =
        Complex.I • (Rᵀ.map (algebraMap ℝ ℂ) *ᵥ u) + v := by
    ext i
    simpa using congrFun hLN (Sum.inl i)
  have hbot :
      (Complex.I * (r : ℂ)) • (-(Complex.I • (R.map (algebraMap ℝ ℂ) *ᵥ u)) + v) =
        Q.map (algebraMap ℝ ℂ) *ᵥ u := by
    ext i
    simpa using congrFun hLN (Sum.inr i)
  have hv :
      v = (Complex.I * (r : ℂ)) • (T.map (algebraMap ℝ ℂ) *ᵥ u) -
        Complex.I • (Rᵀ.map (algebraMap ℝ ℂ) *ᵥ u) :=
    eq_sub_of_add_eq' htop.symm
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hz_ne
    rw [← hz_sum, hv, hu0]
    simp
  have hpen :
      ((r : ℂ) ^ 2 • T.map (algebraMap ℝ ℂ) - (r : ℂ) • (R + Rᵀ).map (algebraMap ℝ ℂ) +
        Q.map (algebraMap ℝ ℂ)) *ᵥ u = 0 := by
    rw [hv] at hbot
    ext i
    have hi := congrFun hbot i
    simp only [add_mulVec, sub_mulVec, smul_mulVec, map_real_add, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi +
      ((r : ℂ) ^ 2 * (T.map (algebraMap ℝ ℂ) *ᵥ u) i -
        (r : ℂ) * (R.map (algebraMap ℝ ℂ) *ᵥ u) i -
        (r : ℂ) * (Rᵀ.map (algebraMap ℝ ℂ) *ᵥ u) i) * (Complex.I_mul_I)
  have hdet0 :
      ((r : ℂ) ^ 2 • T.map (algebraMap ℝ ℂ) - (r : ℂ) • (R + Rᵀ).map (algebraMap ℝ ℂ) +
        Q.map (algebraMap ℝ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hpen⟩
  exact hrot.det_complex_pencil_sub_ne_zero r hdet0

end ImaginaryAxisExclusion

/-! ### 4. Barnett–Lothe Positive Definiteness, Openness, and Parametric Continuity -/

section BarnettLothe

private noncomputable def matrixTransposeLI {n : Type*} [Fintype n] :
    Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' := Matrix.norm_transpose

private noncomputable def matrixEntryCLM {n : Type*} [Fintype n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private noncomputable def matrixQuadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ where
  toFun M := v ⬝ᵥ M *ᵥ v
  map_add' M N := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c M := by simp [Matrix.smul_mulVec, dotProduct_smul]
  cont := Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)

section FixedTriple

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `barnettLotheH T R Q` is symmetric whenever `T` and `Q` are symmetric. -/
theorem isSymm_barnettLotheH {T R Q : Matrix n n ℝ} (hT : T.IsSymm) (hQ : Q.IsSymm) :
    (barnettLotheH T R Q).IsSymm := by
  rw [IsSymm, barnettLotheH_def]
  have hcomm :=
    LinearIsometry.intervalIntegral_comp_comm matrixTransposeLI
      (fun θ : ℝ ↦ (strohRotatedT T R Q θ)⁻¹) (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
  refine hcomm.symm.trans ?_
  have hfun :
      (fun θ : ℝ ↦ matrixTransposeLI (strohRotatedT T R Q θ)⁻¹) =
        fun θ : ℝ ↦ (strohRotatedT T R Q θ)⁻¹ := by
    funext θ
    change ((strohRotatedT T R Q θ)⁻¹)ᵀ = (strohRotatedT T R Q θ)⁻¹
    rw [transpose_nonsing_inv, (isSymm_strohRotatedT hT hQ θ).eq]
  rw [hfun]

/-- Under `IsRotationalPosDef T R Q`, `θ ↦ (strohRotatedT T R Q θ)⁻¹` is continuous on `ℝ`. -/
theorem IsRotationalPosDef.continuous_inv_strohRotatedT {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    Continuous fun θ : ℝ ↦ (strohRotatedT T R Q θ)⁻¹ :=
  continuous_strohFamilyT_inv hrot.posDef

/-- Entrywise integral representation of `barnettLotheH T R Q` under rotational positive
definiteness. -/
theorem IsRotationalPosDef.barnettLotheH_apply {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (i j : n) :
    barnettLotheH T R Q i j = ∫ θ in (0 : ℝ)..Real.pi, (strohRotatedT T R Q θ)⁻¹ i j := by
  rw [barnettLotheH_def]
  exact ((matrixEntryCLM i j).intervalIntegral_comp_comm
    (hrot.continuous_inv_strohRotatedT.intervalIntegrable 0 Real.pi)).symm

/-- Entrywise integral representation of `barnettLotheS T R Q` under rotational positive
definiteness. -/
theorem IsRotationalPosDef.barnettLotheS_apply {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (i j : n) :
    barnettLotheS T R Q i j =
      ∫ θ in (0 : ℝ)..Real.pi, ((strohRotatedT T R Q θ)⁻¹ * (strohRotatedR T R Q θ)ᵀ) i j := by
  rw [barnettLotheS_def]
  have hint :=
    (hrot.continuous_inv_strohRotatedT.mul
      (continuous_strohFamilyR T Q R).matrix_transpose).intervalIntegrable (μ := volume) 0 Real.pi
  exact ((matrixEntryCLM i j).intervalIntegral_comp_comm hint).symm

/-- Under `IsRotationalPosDef T R Q`, `barnettLotheH T R Q = Real.pi • fuMielkeH T Q R`. -/
theorem IsRotationalPosDef.barnettLotheH_eq_pi_smul_fuMielkeH {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    barnettLotheH T R Q = Real.pi • fuMielkeH T Q R := by
  apply Matrix.ext; intro i j
  rw [hrot.barnettLotheH_apply i j, Matrix.smul_apply, fuMielkeH_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  rfl

/-- Under `IsRotationalPosDef T R Q`, `barnettLotheS T R Q = (-Real.pi) • fuMielkeS T Q R`. -/
theorem IsRotationalPosDef.barnettLotheS_eq_neg_pi_smul_fuMielkeS {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    barnettLotheS T R Q = (-Real.pi) • fuMielkeS T Q R := by
  apply Matrix.ext; intro i j
  rw [hrot.barnettLotheS_apply i j, Matrix.smul_apply, fuMielkeS_apply, smul_eq_mul,
    neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  rfl

/-- Quadratic-form integral representation of `barnettLotheH T R Q` under rotational positive
definiteness. -/
theorem IsRotationalPosDef.dotProduct_barnettLotheH_mulVec {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) (v : n → ℝ) :
    v ⬝ᵥ barnettLotheH T R Q *ᵥ v =
      ∫ θ in (0 : ℝ)..Real.pi, v ⬝ᵥ (strohRotatedT T R Q θ)⁻¹ *ᵥ v := by
  rw [barnettLotheH_def]
  exact ((matrixQuadFormCLM v).intervalIntegral_comp_comm
    (hrot.continuous_inv_strohRotatedT.intervalIntegrable 0 Real.pi)).symm

/-- Under `IsRotationalPosDef T R Q`, `barnettLotheH T R Q` is symmetric. -/
theorem IsRotationalPosDef.isSymm_barnettLotheH {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (barnettLotheH T R Q).IsSymm :=
  Matrix.isSymm_barnettLotheH hrot.isSymm_left hrot.isSymm_right

/-- **Positive definiteness of the Barnett–Lothe matrix `H`**: under `IsRotationalPosDef T R Q`,
`barnettLotheH T R Q` is symmetric positive definite. -/
theorem IsRotationalPosDef.posDef_barnettLotheH {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (barnettLotheH T R Q).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr hrot.isSymm_barnettLotheH) fun v hv ↦ ?_
  rw [star_trivial, hrot.dotProduct_barnettLotheH_mulVec v]
  have hcont : Continuous fun θ : ℝ ↦ v ⬝ᵥ (strohRotatedT T R Q θ)⁻¹ *ᵥ v :=
    (matrixQuadFormCLM v).continuous.comp hrot.continuous_inv_strohRotatedT
  refine intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable 0 Real.pi)
    (fun θ ↦ ?_) Real.pi_pos
  simpa only [star_trivial] using (hrot.posDef θ).inv.dotProduct_mulVec_pos hv

/-- Under `IsRotationalPosDef T R Q`, `barnettLotheH T R Q` is invertible. -/
theorem IsRotationalPosDef.isUnit_barnettLotheH {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    IsUnit (barnettLotheH T R Q) :=
  hrot.posDef_barnettLotheH.isUnit

/-- Under `IsRotationalPosDef T R Q`, `(barnettLotheH T R Q)⁻¹` is symmetric positive definite. -/
theorem IsRotationalPosDef.posDef_inv_barnettLotheH {T R Q : Matrix n n ℝ}
    (hrot : IsRotationalPosDef T R Q) :
    (barnettLotheH T R Q)⁻¹.PosDef :=
  hrot.posDef_barnettLotheH.inv

end FixedTriple

section ParametricContinuity

private lemma continuousAt_matrix_of_apply {X m n α : Type*} [TopologicalSpace X]
    [TopologicalSpace α] {f : X → Matrix m n α} {x₀ : X}
    (hf : ∀ i j, ContinuousAt (fun x ↦ f x i j) x₀) : ContinuousAt f x₀ := by
  have hpi : ContinuousAt (fun x ↦ fun i j ↦ f x i j) x₀ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ hf i j
  have hof : Continuous (Matrix.of : (m → n → α) → Matrix m n α) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact hof.continuousAt.comp hpi

private lemma continuousAt_fst_entry {P n : Type*} [TopologicalSpace P] {M : P → Matrix n n ℝ}
    {p₀ : P} (hM : ContinuousAt M p₀) (θ : ℝ) (i j : n) :
    ContinuousAt (fun z : P × ℝ ↦ M z.1 i j) (p₀, θ) := by
  change ContinuousAt ((fun A : Matrix n n ℝ ↦ A i j) ∘ M ∘ Prod.fst) (p₀, θ)
  exact (continuous_id.matrix_elem i j).continuousAt.comp (hM.comp continuous_fst.continuousAt)

private lemma continuousAt_uncurry_strohRotatedT {P n : Type*} [TopologicalSpace P]
    {T R Q : P → Matrix n n ℝ} {p₀ : P} (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀)
    (hQ : ContinuousAt Q p₀) (θ : ℝ) :
    ContinuousAt (fun z : P × ℝ ↦ strohRotatedT (T z.1) (R z.1) (Q z.1) z.2) (p₀, θ) := by
  refine continuousAt_matrix_of_apply fun i j ↦ ?_
  simp only [strohRotatedT_apply]
  have hTi := continuousAt_fst_entry hT θ i j
  have hRij := continuousAt_fst_entry hR θ i j
  have hRji := continuousAt_fst_entry hR θ j i
  have hQi := continuousAt_fst_entry hQ θ i j
  have hcos : ContinuousAt (fun z : P × ℝ ↦ Real.cos z.2) (p₀, θ) :=
    (Real.continuous_cos.comp continuous_snd).continuousAt
  have hsin : ContinuousAt (fun z : P × ℝ ↦ Real.sin z.2) (p₀, θ) :=
    (Real.continuous_sin.comp continuous_snd).continuousAt
  exact (((hcos.pow 2).mul hTi).sub ((hsin.mul hcos).mul (hRij.add hRji))).add
    ((hsin.pow 2).mul hQi)

private lemma continuousAt_uncurry_strohRotatedR {P n : Type*} [TopologicalSpace P]
    {T R Q : P → Matrix n n ℝ} {p₀ : P} (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀)
    (hQ : ContinuousAt Q p₀) (θ : ℝ) :
    ContinuousAt (fun z : P × ℝ ↦ strohRotatedR (T z.1) (R z.1) (Q z.1) z.2) (p₀, θ) := by
  refine continuousAt_matrix_of_apply fun i j ↦ ?_
  simp only [strohRotatedR_apply]
  have hTi := continuousAt_fst_entry hT θ i j
  have hRij := continuousAt_fst_entry hR θ i j
  have hRji := continuousAt_fst_entry hR θ j i
  have hQi := continuousAt_fst_entry hQ θ i j
  have hcos : ContinuousAt (fun z : P × ℝ ↦ Real.cos z.2) (p₀, θ) :=
    (Real.continuous_cos.comp continuous_snd).continuousAt
  have hsin : ContinuousAt (fun z : P × ℝ ↦ Real.sin z.2) (p₀, θ) :=
    (Real.continuous_sin.comp continuous_snd).continuousAt
  exact (((hcos.pow 2).mul hRij).add ((hsin.mul hcos).mul (hTi.sub hQi))).sub
    ((hsin.pow 2).mul hRji)

/-- **Openness of rotational positive definiteness**: if `p ↦ (T p, R p, Q p)` is continuous at
`p₀` on a topological space `P`, `T p` and `Q p` are symmetric near `p₀`, and
`IsRotationalPosDef (T p₀) (R p₀) (Q p₀)` holds, then `IsRotationalPosDef (T p) (R p) (Q p)` holds
on a neighborhood of `p₀`. -/
theorem IsRotationalPosDef.eventually_nhds {P n : Type*} [TopologicalSpace P] [Finite n]
    {T R Q : P → Matrix n n ℝ} {p₀ : P} (hrot₀ : IsRotationalPosDef (T p₀) (R p₀) (Q p₀))
    (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀) (hQ : ContinuousAt Q p₀)
    (hTsymm : ∀ᶠ p in 𝓝 p₀, (T p).IsSymm) (hQsymm : ∀ᶠ p in 𝓝 p₀, (Q p).IsSymm) :
    ∀ᶠ p in 𝓝 p₀, IsRotationalPosDef (T p) (R p) (Q p) := by
  cases nonempty_fintype n
  let U : Set (Matrix n n ℝ) :=
    {M | ∀ x : n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)}
  have hU_open : IsOpen U := TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℝ)
  have hevU : ∀ᶠ p in 𝓝 p₀, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      strohRotatedT (T p) (R p) (Q p) θ ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
    have hmem : strohRotatedT (T p₀) (R p₀) (Q p₀) θ ∈ U := fun x hx ↦ by
      simpa only [RCLike.re_to_real] using (hrot₀ θ hθ).dotProduct_mulVec_pos hx
    exact (continuousAt_uncurry_strohRotatedT hT hR hQ θ).eventually (hU_open.mem_nhds hmem)
  filter_upwards [hevU, hTsymm, hQsymm] with p hp hTp hQp θ hθ
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_strohRotatedT hTp hQp θ)) fun x hx ↦ ?_
  simpa only [RCLike.re_to_real] using hp θ hθ x hx

private lemma continuousAt_intervalIntegral_of_jointly_continuousAt {P E : Type*}
    [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P → ℝ → E} {p₀ : P}
    (hF_cont_p₀ : ContinuousOn (F p₀) (Set.Icc 0 Real.pi))
    (hF_int_near : ∀ᶠ p in 𝓝 p₀, ContinuousOn (F p) (Set.Icc 0 Real.pi))
    (hF_joint : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ContinuousAt (fun z : P × ℝ ↦ F z.1 z.2 - F p₀ z.2) (p₀, θ)) :
    ContinuousAt (fun p ↦ ∫ θ in (0 : ℝ)..Real.pi, F p θ) p₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (Real.pi + 1)
  have hpi1 : 0 < Real.pi + 1 := by linarith [Real.pi_pos]
  have hδ : 0 < δ := div_pos hε hpi1
  have hunif : ∀ᶠ p in 𝓝 p₀, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖F p θ - F p₀ θ‖ < δ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
    have hnorm : ContinuousAt (fun z : P × ℝ ↦ ‖F z.1 z.2 - F p₀ z.2‖) (p₀, θ) :=
      continuous_norm.continuousAt.comp (hF_joint θ hθ)
    have hval : ‖F p₀ θ - F p₀ θ‖ < δ := by simp [hδ]
    exact hnorm.eventually (gt_mem_nhds hval)
  have h_int₀ : IntervalIntegrable (F p₀) volume 0 Real.pi :=
    (Set.uIcc_of_le Real.pi_nonneg ▸ hF_cont_p₀).intervalIntegrable
  filter_upwards [hF_int_near, hunif] with p hp_cont hp_bound
  have h_int_p : IntervalIntegrable (F p) volume 0 Real.pi :=
    (Set.uIcc_of_le Real.pi_nonneg ▸ hp_cont).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub h_int_p h_int₀]
  have hle :
      ‖∫ θ in (0 : ℝ)..Real.pi, (F p θ - F p₀ θ)‖ ≤ δ * |Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
      rw [Set.uIoc_of_le Real.pi_nonneg] at hθ
      exact (hp_bound θ ⟨hθ.1.le, hθ.2⟩).le
  rw [sub_zero, abs_of_pos Real.pi_pos] at hle
  have hδ_lt : δ * Real.pi < ε := by
    have hlt : δ * Real.pi < δ * (Real.pi + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one Real.pi) hδ
    have heq : δ * (Real.pi + 1) = ε := div_mul_cancel₀ ε hpi1.ne'
    linarith
  exact hle.trans_lt hδ_lt

private lemma eventually_det_strohRotatedT_ne_zero {P n : Type*} [TopologicalSpace P]
    [Fintype n] [DecidableEq n] {T R Q : P → Matrix n n ℝ} {p₀ : P}
    (hrot₀ : IsRotationalPosDef (T p₀) (R p₀) (Q p₀))
    (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀) (hQ : ContinuousAt Q p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (strohRotatedT (T p) (R p) (Q p) θ).det ≠ 0 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
  have hdet_cont : ContinuousAt
      (fun z : P × ℝ ↦ (strohRotatedT (T z.1) (R z.1) (Q z.1) z.2).det) (p₀, θ) :=
    continuous_id.matrix_det.continuousAt.comp (continuousAt_uncurry_strohRotatedT hT hR hQ θ)
  exact hdet_cont.eventually_ne (hrot₀ θ hθ).det_pos.ne'

/-- **Parametric continuity of `barnettLotheH`**: if `p ↦ (T p, R p, Q p)` is continuous at `p₀`
and `IsRotationalPosDef (T p₀) (R p₀) (Q p₀)` holds, then `p ↦ barnettLotheH (T p) (R p) (Q p)` is
continuous at `p₀`. -/
theorem IsRotationalPosDef.continuousAt_barnettLotheH {P n : Type*} [TopologicalSpace P]
    [Fintype n] [DecidableEq n] {T R Q : P → Matrix n n ℝ} {p₀ : P}
    (hrot₀ : IsRotationalPosDef (T p₀) (R p₀) (Q p₀))
    (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀) (hQ : ContinuousAt Q p₀) :
    ContinuousAt (fun p ↦ barnettLotheH (T p) (R p) (Q p)) p₀ := by
  refine continuousAt_intervalIntegral_of_jointly_continuousAt
    hrot₀.continuous_inv_strohRotatedT.continuousOn ?_ fun θ hθ ↦ ?_
  · filter_upwards [eventually_det_strohRotatedT_ne_zero hrot₀ hT hR hQ] with p hp
    intro θ hθ
    exact ((continuous_strohFamilyT (T p) (Q p) (R p)).continuousAt.matrix_inv
      (hp θ hθ)).continuousWithinAt
  · have hleft : ContinuousAt
        (fun z : P × ℝ ↦ (strohRotatedT (T z.1) (R z.1) (Q z.1) z.2)⁻¹) (p₀, θ) :=
      (continuousAt_uncurry_strohRotatedT hT hR hQ θ).matrix_inv (hrot₀ θ hθ).det_pos.ne'
    have hright : ContinuousAt
        (fun z : P × ℝ ↦ (strohRotatedT (T p₀) (R p₀) (Q p₀) z.2)⁻¹) (p₀, θ) :=
      (hrot₀.continuous_inv_strohRotatedT.comp continuous_snd).continuousAt
    exact hleft.sub hright

/-- **Parametric continuity of `barnettLotheS`**: if `p ↦ (T p, R p, Q p)` is continuous at `p₀`
and `IsRotationalPosDef (T p₀) (R p₀) (Q p₀)` holds, then `p ↦ barnettLotheS (T p) (R p) (Q p)` is
continuous at `p₀`. -/
theorem IsRotationalPosDef.continuousAt_barnettLotheS {P n : Type*} [TopologicalSpace P]
    [Fintype n] [DecidableEq n] {T R Q : P → Matrix n n ℝ} {p₀ : P}
    (hrot₀ : IsRotationalPosDef (T p₀) (R p₀) (Q p₀))
    (hT : ContinuousAt T p₀) (hR : ContinuousAt R p₀) (hQ : ContinuousAt Q p₀) :
    ContinuousAt (fun p ↦ barnettLotheS (T p) (R p) (Q p)) p₀ := by
  have hcont₀ : Continuous fun θ : ℝ ↦
      (strohRotatedT (T p₀) (R p₀) (Q p₀) θ)⁻¹ * (strohRotatedR (T p₀) (R p₀) (Q p₀) θ)ᵀ :=
    hrot₀.continuous_inv_strohRotatedT.mul
      (continuous_strohFamilyR (T p₀) (Q p₀) (R p₀)).matrix_transpose
  refine continuousAt_intervalIntegral_of_jointly_continuousAt hcont₀.continuousOn ?_ fun θ hθ ↦ ?_
  · filter_upwards [eventually_det_strohRotatedT_ne_zero hrot₀ hT hR hQ] with p hp
    intro θ hθ
    exact (((continuous_strohFamilyT (T p) (Q p) (R p)).continuousAt.matrix_inv (hp θ hθ)).mul
      (continuous_strohFamilyR (T p) (Q p) (R p)).matrix_transpose.continuousAt).continuousWithinAt
  · have hinv : ContinuousAt
        (fun z : P × ℝ ↦ (strohRotatedT (T z.1) (R z.1) (Q z.1) z.2)⁻¹) (p₀, θ) :=
      (continuousAt_uncurry_strohRotatedT hT hR hQ θ).matrix_inv (hrot₀ θ hθ).det_pos.ne'
    have hRtr : ContinuousAt
        (fun z : P × ℝ ↦ (strohRotatedR (T z.1) (R z.1) (Q z.1) z.2)ᵀ) (p₀, θ) :=
      continuous_id.matrix_transpose.continuousAt.comp
        (continuousAt_uncurry_strohRotatedR hT hR hQ θ)
    have hright : ContinuousAt
        (fun z : P × ℝ ↦
          (strohRotatedT (T p₀) (R p₀) (Q p₀) z.2)⁻¹ *
            (strohRotatedR (T p₀) (R p₀) (Q p₀) z.2)ᵀ) (p₀, θ) :=
      (hcont₀.comp continuous_snd).continuousAt
    exact (hinv.mul hRtr).sub hright

end ParametricContinuity

end BarnettLothe

/-! ### 5. Two-Dimensional Coupled Witness and Sharpness Counterexample -/

section Witnesses

/-- Skew-symmetric `2 × 2` coupling matrix `![![0, 1], ![-1, 0]]` providing a coupled Stroh
witness on `Fin 2`. -/
def strohCoupledWitnessR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

theorem strohCoupledWitnessR_def :
    strohCoupledWitnessR = Matrix.of ![![0, 1], ![-1, 0]] := by
  rw [strohCoupledWitnessR]

/-- The coupled `Fin 2` triple `(1, ![![0, 1], ![-1, 0]], 4 • 1)` is rotationally positive
definite, with `strohRotatedT = (1 + 3 sin² θ) • 1` and nontrivial Schur complement `3 • 1`. -/
theorem isRotationalPosDef_one_strohCoupledWitnessR_four :
    IsRotationalPosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1) ∧
      (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        strohCoupledWitnessR * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * strohCoupledWitnessRᵀ =
          (3 : ℝ) • 1 := by
  constructor
  · intro θ _
    have hrot_eq :
        strohRotatedT (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1) θ =
          (1 + 3 * Real.sin θ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [strohRotatedT_apply, strohCoupledWitnessR_def] <;>
        linear_combination Real.cos_sq_add_sin_sq θ
    rw [hrot_eq]
    have hpos : 0 < 1 + 3 * Real.sin θ ^ 2 := by positivity
    exact PosDef.one.smul hpos
  · rw [inv_one, Matrix.mul_one]
    apply Matrix.ext; intro i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [strohCoupledWitnessR_def] <;> norm_num

private theorem re_ne_zero_of_mem_spectrum_strohCoupledWitness :
    (∀ μ ∈ spectrum ℂ
        (strohBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1)),
      μ.re ≠ 0) ∧
      (barnettLotheH (1 : Matrix (Fin 2) (Fin 2) ℝ) strohCoupledWitnessR ((4 : ℝ) • 1)).PosDef :=
  let hrot := isRotationalPosDef_one_strohCoupledWitnessR_four.1
  ⟨fun _ hμ ↦ hrot.re_ne_zero_of_mem_spectrum_strohBlock hμ, hrot.posDef_barnettLotheH⟩

/-- **Sharpness counterexample**: `(1, 0, -1)` on `Fin 2` has positive definite `T = 1` yet fails
`IsRotationalPosDef` at `θ = π / 2`. -/
theorem not_isRotationalPosDef_one_zero_neg_one :
    ¬ IsRotationalPosDef (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1) := by
  intro hrot
  have hQ := hrot.posDef_right
  have hv : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hpos := hQ.dotProduct_mulVec_pos hv
  rw [neg_mulVec, one_mulVec, dotProduct_neg] at hpos
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, Fin.isValue, cons_val_zero,
    cons_val_one] at hpos
  linarith

/-- **Imaginary eigenvalue counterexample**: without `IsRotationalPosDef`, `strohBlock 1 0 (-1)` on
`Fin 2` admits the purely imaginary spectral value `Complex.I` (`Complex.I.re = 0`). -/
theorem I_mem_spectrum_strohBlock_one_zero_neg_one :
    Complex.I ∈ spectrum ℂ (strohBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1)) ∧
      Complex.I.re = 0 := by
  refine ⟨?_, Complex.I_re⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  let u : Fin 2 → ℂ := ![1, 0]
  let v : Fin 2 → ℂ := ![Complex.I, 0]
  refine ⟨Sum.elim u v, ?_, ?_⟩
  · intro hz
    have h0 : (Sum.elim u v) (Sum.inl 0) = 0 := congrFun hz (Sum.inl 0)
    simp [u] at h0
  · have hblock :
        strohBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1) =
          Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 (-1) 0 := by
      rw [strohBlock_def, inv_one, transpose_zero, Matrix.mul_zero, zero_mul, zero_mul, sub_zero]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = 1 :=
        Matrix.map_one _ (map_zero _) (map_one _)
      have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = 0 :=
        Matrix.map_zero _ (map_zero _)
      have hn1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = -1 := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp
      rw [h1, h0, hn1, smul_zero]
    rw [hblock, sub_mulVec, smul_mulVec, one_mulVec, fromBlocks_mulVec]
    simp only [zero_mulVec, one_mulVec, neg_mulVec, zero_add, add_zero]
    ext k
    rcases k with i | i <;> fin_cases i <;> simp [u, v]

end Witnesses

end Matrix
