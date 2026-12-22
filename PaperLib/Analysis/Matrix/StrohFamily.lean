/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Rotated Stroh Matrix Family, Cayley–Stroh Identity, and Möbius Integrals

This module defines the rotated Stroh–Fu–Mielke matrix family associated with real square
matrices `X, Y, Z : Matrix n n ℝ`, together with the Barnett–Lothe integral matrices `H, S, L`,
the averaged Stroh matrix `N̄`, the surface impedance matrix `M`, and the surface decay matrix `E`.
It establishes periodicity and quarter-turn shift identities, the equivalence between uniform
positive definiteness of `T(θ)` and positive definiteness of the quadratic matrix pencil
`r² X + r (Z + Zᵀ) + Y`, continuity of `T`, `R`, `Q`, `T⁻¹`, and `N`, the Cayley–Stroh identity,
and the scalar Möbius integrals on `[0, π]`.

## Main declarations

- **Rotated Stroh family and Barnett–Lothe definitions**: `Matrix.strohFamilyT`,
  `Matrix.strohFamilyR`, `Matrix.strohFamilyQ`, `Matrix.strohMatrix`,
  `Matrix.strohRotatedMatrix`, `Matrix.fuMielkeH`, `Matrix.fuMielkeS`,
  `Matrix.fuMielkeL`, `Matrix.fuMielkeAvg`, `Matrix.surfaceImpedanceMatrix`,
  `Matrix.surfaceDecayMatrix`, periodicity and quarter-turn shift identities, and
  `Matrix.strohFamilyT_posDef_iff_pencil_posDef`.
- **Continuity of the rotated Stroh family**: `Matrix.continuous_strohFamilyT`,
  `Matrix.continuous_strohFamilyR`, `Matrix.continuous_strohFamilyQ`,
  `Matrix.continuous_strohFamilyT_inv`, and `Matrix.continuous_strohRotatedMatrix`.
- **Cayley–Stroh identity**: `Matrix.strohRotatedMatrix_mul_cos_add_sin` and
  `Matrix.isUnit_cos_add_sin_strohMatrix`.
- **Scalar Möbius integrals**: `Matrix.cos_add_sin_mul_ne_zero`,
  `Matrix.integral_mobius_eq_sign_I`, and `Matrix.integral_mobius_nilpotent_eq_zero`.

## References

* Emilian Bulgariu, Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, *Rayleigh waves in
  isotropic elastic materials with micro-voids*, arXiv:2309.16147 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Rotated Stroh Tensors and Barnett–Lothe Integrals -/

section Definitions

variable {n : Type*}

/-- The rotated acoustic tensor `T(θ) = cos²θ · X - sinθ cosθ · (Z + Zᵀ) + sin²θ · Y`. -/
@[expose] noncomputable def strohFamilyT (X Y Z : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  (Real.cos θ ^ 2) • X - (Real.sin θ * Real.cos θ) • (Z + Zᵀ) + (Real.sin θ ^ 2) • Y

/-- The rotated coupling tensor `R(θ) = cos²θ · Z + sinθ cosθ · (X - Y) - sin²θ · Zᵀ`. -/
@[expose] noncomputable def strohFamilyR (X Y Z : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  (Real.cos θ ^ 2) • Z + (Real.sin θ * Real.cos θ) • (X - Y) - (Real.sin θ ^ 2) • Zᵀ

/-- The rotated dual acoustic tensor `Q(θ) = cos²θ · Y + sinθ cosθ · (Z + Zᵀ) + sin²θ · X`. -/
@[expose] noncomputable def strohFamilyQ (X Y Z : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  (Real.cos θ ^ 2) • Y + (Real.sin θ * Real.cos θ) • (Z + Zᵀ) + (Real.sin θ ^ 2) • X

lemma strohFamilyT_def (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyT X Y Z θ =
      (Real.cos θ ^ 2) • X - (Real.sin θ * Real.cos θ) • (Z + Zᵀ) + (Real.sin θ ^ 2) • Y := rfl

lemma strohFamilyR_def (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyR X Y Z θ =
      (Real.cos θ ^ 2) • Z + (Real.sin θ * Real.cos θ) • (X - Y) - (Real.sin θ ^ 2) • Zᵀ := rfl

lemma strohFamilyQ_def (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyQ X Y Z θ =
      (Real.cos θ ^ 2) • Y + (Real.sin θ * Real.cos θ) • (Z + Zᵀ) + (Real.sin θ ^ 2) • X := rfl

@[simp]
lemma strohFamilyT_zero (X Y Z : Matrix n n ℝ) : strohFamilyT X Y Z 0 = X := by
  simp [strohFamilyT]

@[simp]
lemma strohFamilyR_zero (X Y Z : Matrix n n ℝ) : strohFamilyR X Y Z 0 = Z := by
  simp [strohFamilyR]

@[simp]
lemma strohFamilyQ_zero (X Y Z : Matrix n n ℝ) : strohFamilyQ X Y Z 0 = Y := by
  simp [strohFamilyQ]

@[simp]
lemma strohFamilyT_add_pi (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyT X Y Z (θ + Real.pi) = strohFamilyT X Y Z θ := by
  simp [strohFamilyT, Real.cos_add_pi, Real.sin_add_pi]

@[simp]
lemma strohFamilyR_add_pi (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyR X Y Z (θ + Real.pi) = strohFamilyR X Y Z θ := by
  simp [strohFamilyR, Real.cos_add_pi, Real.sin_add_pi]

@[simp]
lemma strohFamilyQ_add_pi (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyQ X Y Z (θ + Real.pi) = strohFamilyQ X Y Z θ := by
  simp [strohFamilyQ, Real.cos_add_pi, Real.sin_add_pi]

/-- Quarter-turn shift of `strohFamilyT`: `T(θ + π / 2) = Q(θ)`. -/
@[simp]
lemma strohFamilyT_add_pi_div_two (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyT X Y Z (θ + Real.pi / 2) = strohFamilyQ X Y Z θ := by
  rw [strohFamilyT, strohFamilyQ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simp only [neg_sq, mul_neg, neg_smul, sub_neg_eq_add, mul_comm (Real.cos θ) (Real.sin θ)]
  abel

/-- Quarter-turn shift of `strohFamilyQ`: `Q(θ + π / 2) = T(θ)`. -/
@[simp]
lemma strohFamilyQ_add_pi_div_two (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohFamilyQ X Y Z (θ + Real.pi / 2) = strohFamilyT X Y Z θ := by
  rw [strohFamilyQ, strohFamilyT, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simp only [neg_sq, mul_neg, neg_smul, ← sub_eq_add_neg, mul_comm (Real.cos θ) (Real.sin θ)]
  abel

/-- Quarter-turn shift of `strohFamilyR` for symmetric `X` and `Y`. -/
lemma strohFamilyR_add_pi_div_two {X Y : Matrix n n ℝ} (Z : Matrix n n ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (θ : ℝ) :
    strohFamilyR X Y Z (θ + Real.pi / 2) = -(strohFamilyR X Y Z θ)ᵀ := by
  rw [strohFamilyR, strohFamilyR, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_transpose, hX.eq, hY.eq,
    neg_sq, mul_neg, neg_smul, sub_neg_eq_add, neg_sub, smul_sub,
    mul_comm (Real.cos θ) (Real.sin θ)]
  abel

/-- Positive definiteness of `T(θ)` for all `θ ∈ ℝ` is equivalent to positive definiteness of `X`,
`Y`, and the quadratic matrix pencil `r² X + r (Z + Zᵀ) + Y` for all `r ∈ ℝ`. -/
theorem strohFamilyT_posDef_iff_pencil_posDef (X Y Z : Matrix n n ℝ) :
    (∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) ↔
      X.PosDef ∧ Y.PosDef ∧ ∀ r : ℝ, ((r ^ 2) • X + r • (Z + Zᵀ) + Y).PosDef := by
  constructor
  · intro hT
    refine ⟨by simpa using hT 0, ?_, ?_⟩
    · have hpi := hT (Real.pi / 2)
      simpa [strohFamilyT] using hpi
    · intro r
      set α := Real.arctan r
      set θ := Real.pi / 2 + α
      have hcos_pos : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r⟩
      have hsin_eq : Real.sin α = r * Real.cos α := by
        have ht : Real.tan α = r := Real.tan_arctan r
        rw [Real.tan_eq_sin_div_cos] at ht
        exact (div_eq_iff hcos_pos.ne').mp ht
      have hTθ : strohFamilyT X Y Z θ =
          (Real.cos α ^ 2) • ((r ^ 2) • X + r • (Z + Zᵀ) + Y) := by
        have hc : Real.cos θ = -(r * Real.cos α) := by
          rw [show θ = α + Real.pi / 2 by ring, Real.cos_add_pi_div_two, hsin_eq]
        have hs : Real.sin θ = Real.cos α := by
          rw [show θ = α + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
        ext i j
        rw [strohFamilyT, hc, hs]
        dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
        simp only [smul_eq_mul]
        ring
      have hpos : 0 < (Real.cos α ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hcos_pos)
      have hscaled := (hT θ).smul hpos
      rw [hTθ, smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hcos_pos).ne', one_smul] at hscaled
      exact hscaled
  · rintro ⟨hX, _, hP⟩ θ
    by_cases hs : Real.sin θ = 0
    · have hc2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      have hTθ : strohFamilyT X Y Z θ = X := by
        simp [strohFamilyT, hs, hc2]
      simpa [hTθ] using hX
    · set r := -(Real.cos θ / Real.sin θ)
      have hc : Real.cos θ = -(r * Real.sin θ) := by
        simp only [r, neg_mul, neg_neg, div_mul_cancel₀ _ hs]
      have hTθ : strohFamilyT X Y Z θ =
          (Real.sin θ ^ 2) • ((r ^ 2) • X + r • (Z + Zᵀ) + Y) := by
        ext i j
        rw [strohFamilyT, hc]
        dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
        simp only [smul_eq_mul]
        ring
      rw [hTθ]
      exact (hP r).smul (sq_pos_of_ne_zero hs)

/-- Continuity of `θ ↦ strohFamilyT X Y Z θ`. -/
theorem continuous_strohFamilyT (X Y Z : Matrix n n ℝ) :
    Continuous (strohFamilyT X Y Z) := by
  unfold strohFamilyT
  fun_prop

/-- Continuity of `θ ↦ strohFamilyR X Y Z θ`. -/
theorem continuous_strohFamilyR (X Y Z : Matrix n n ℝ) :
    Continuous (strohFamilyR X Y Z) := by
  unfold strohFamilyR
  fun_prop

/-- Continuity of `θ ↦ strohFamilyQ X Y Z θ`. -/
theorem continuous_strohFamilyQ (X Y Z : Matrix n n ℝ) :
    Continuous (strohFamilyQ X Y Z) := by
  unfold strohFamilyQ
  fun_prop

variable [Fintype n] [DecidableEq n]

/-- The `2n × 2n` Stroh matrix associated with `(X, Y, Z)`. -/
@[expose] noncomputable def strohMatrix (X Y Z : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (-(X⁻¹ * Zᵀ)) X⁻¹ (Z * X⁻¹ * Zᵀ - Y) (-(Z * X⁻¹))

/-- The rotated `2n × 2n` Stroh matrix `N(θ) = N(T(θ), Q(θ), R(θ))`. -/
@[expose] noncomputable def strohRotatedMatrix (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  strohMatrix (strohFamilyT X Y Z θ) (strohFamilyQ X Y Z θ) (strohFamilyR X Y Z θ)

/-- The Barnett–Lothe integral matrix `H = π⁻¹ ∫₀^π T(θ)⁻¹ dθ`. -/
@[expose] noncomputable def fuMielkeH (X Y Z : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (strohFamilyT X Y Z θ)⁻¹ i j

/-- The Barnett–Lothe integral matrix `S = -π⁻¹ ∫₀^π T(θ)⁻¹ R(θ)ᵀ dθ`. -/
@[expose] noncomputable def fuMielkeS (X Y Z : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦
    -(Real.pi⁻¹) *
      ∫ θ in (0 : ℝ)..Real.pi, ((strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ) i j

/-- The Barnett–Lothe integral matrix `L = -π⁻¹ ∫₀^π (R(θ) T(θ)⁻¹ R(θ)ᵀ - Q(θ)) dθ`. -/
@[expose] noncomputable def fuMielkeL (X Y Z : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦
    -(Real.pi⁻¹) *
      ∫ θ in (0 : ℝ)..Real.pi,
        (strohFamilyR X Y Z θ * (strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ -
          strohFamilyQ X Y Z θ) i j

/-- The averaged Stroh matrix `N̄ = fromBlocks S H (-L) Sᵀ`. -/
@[expose] noncomputable def fuMielkeAvg (X Y Z : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (fuMielkeS X Y Z) (fuMielkeH X Y Z)
    (-(fuMielkeL X Y Z)) (fuMielkeS X Y Z)ᵀ

/-- The complex surface impedance matrix `M = H⁻¹ + i H⁻¹ S`. -/
@[expose] noncomputable def surfaceImpedanceMatrix (X Y Z : Matrix n n ℝ) : Matrix n n ℂ :=
  ((fuMielkeH X Y Z)⁻¹).map Complex.ofReal +
    Complex.I • (((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z).map Complex.ofReal)

/-- The complex surface decay matrix `E = X⁻¹ (M + i Zᵀ)`. -/
@[expose] noncomputable def surfaceDecayMatrix (X Y Z : Matrix n n ℝ) : Matrix n n ℂ :=
  (X⁻¹).map Complex.ofReal * (surfaceImpedanceMatrix X Y Z + Complex.I • (Zᵀ).map Complex.ofReal)

lemma strohMatrix_def (X Y Z : Matrix n n ℝ) :
    strohMatrix X Y Z =
      Matrix.fromBlocks (-(X⁻¹ * Zᵀ)) X⁻¹ (Z * X⁻¹ * Zᵀ - Y) (-(Z * X⁻¹)) := rfl

lemma strohRotatedMatrix_def (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedMatrix X Y Z θ =
      strohMatrix (strohFamilyT X Y Z θ) (strohFamilyQ X Y Z θ) (strohFamilyR X Y Z θ) := rfl

lemma fuMielkeH_apply (X Y Z : Matrix n n ℝ) (i j : n) :
    fuMielkeH X Y Z i j =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (strohFamilyT X Y Z θ)⁻¹ i j := rfl

lemma fuMielkeS_apply (X Y Z : Matrix n n ℝ) (i j : n) :
    fuMielkeS X Y Z i j =
      -(Real.pi⁻¹) *
        ∫ θ in (0 : ℝ)..Real.pi, ((strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ) i j := rfl

lemma fuMielkeL_apply (X Y Z : Matrix n n ℝ) (i j : n) :
    fuMielkeL X Y Z i j =
      -(Real.pi⁻¹) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (strohFamilyR X Y Z θ * (strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ -
            strohFamilyQ X Y Z θ) i j := rfl

lemma fuMielkeAvg_def (X Y Z : Matrix n n ℝ) :
    fuMielkeAvg X Y Z =
      Matrix.fromBlocks (fuMielkeS X Y Z) (fuMielkeH X Y Z)
        (-(fuMielkeL X Y Z)) (fuMielkeS X Y Z)ᵀ := rfl

lemma surfaceImpedanceMatrix_def (X Y Z : Matrix n n ℝ) :
    surfaceImpedanceMatrix X Y Z =
      ((fuMielkeH X Y Z)⁻¹).map Complex.ofReal +
        Complex.I • (((fuMielkeH X Y Z)⁻¹ * fuMielkeS X Y Z).map Complex.ofReal) := rfl

lemma surfaceDecayMatrix_def (X Y Z : Matrix n n ℝ) :
    surfaceDecayMatrix X Y Z =
      (X⁻¹).map Complex.ofReal *
        (surfaceImpedanceMatrix X Y Z + Complex.I • (Zᵀ).map Complex.ofReal) := rfl

@[simp]
lemma strohRotatedMatrix_zero (X Y Z : Matrix n n ℝ) :
    strohRotatedMatrix X Y Z 0 = strohMatrix X Y Z := by
  simp [strohRotatedMatrix]

@[simp]
lemma strohRotatedMatrix_add_pi (X Y Z : Matrix n n ℝ) (θ : ℝ) :
    strohRotatedMatrix X Y Z (θ + Real.pi) = strohRotatedMatrix X Y Z θ := by
  simp [strohRotatedMatrix]

/-- Continuity of `θ ↦ (strohFamilyT X Y Z θ)⁻¹` when `T(θ) ≻ 0` for all `θ`. -/
theorem continuous_strohFamilyT_inv {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    Continuous (fun θ ↦ (strohFamilyT X Y Z θ)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hT_cont := continuous_strohFamilyT X Y Z
  have hdet : (strohFamilyT X Y Z θ).det ≠ 0 := (hT θ).det_pos.ne'
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hT_cont.matrix_det.continuousAt.inv₀ hdet).smul hT_cont.matrix_adjugate.continuousAt

/-- Continuity of `θ ↦ strohRotatedMatrix X Y Z θ` when `T(θ) ≻ 0` for all `θ`. -/
theorem continuous_strohRotatedMatrix {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) :
    Continuous (strohRotatedMatrix X Y Z) := by
  have hTinv := continuous_strohFamilyT_inv hT
  have hR := continuous_strohFamilyR X Y Z
  have hQ := continuous_strohFamilyQ X Y Z
  refine continuous_matrix fun a b ↦ ?_
  rcases a with i | i <;> rcases b with j | j
  · change Continuous (fun θ ↦ (-((strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ)) i j)
    exact (hTinv.mul hR.matrix_transpose).neg.matrix_elem i j
  · change Continuous (fun θ ↦ (strohFamilyT X Y Z θ)⁻¹ i j)
    exact hTinv.matrix_elem i j
  · change Continuous (fun θ ↦
      (strohFamilyR X Y Z θ * (strohFamilyT X Y Z θ)⁻¹ * (strohFamilyR X Y Z θ)ᵀ -
        strohFamilyQ X Y Z θ) i j)
    exact (((hR.mul hTinv).mul hR.matrix_transpose).sub hQ).matrix_elem i j
  · change Continuous (fun θ ↦ (-(strohFamilyR X Y Z θ * (strohFamilyT X Y Z θ)⁻¹)) i j)
    exact (hR.mul hTinv).neg.matrix_elem i j

end Definitions

/-! ### Cayley–Stroh Identity -/

section CayleyStroh

private lemma isSymm_X_of_strohFamilyT_posDef {n : Type*} {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) : X.IsSymm := by
  have hX : X.PosDef := by simpa using hT 0
  simpa [isHermitian_iff_isSymm] using hX.isHermitian

private lemma isSymm_Y_of_strohFamilyT_posDef {n : Type*} {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) : Y.IsSymm := by
  have hY : Y.PosDef := by simpa [strohFamilyT] using hT (Real.pi / 2)
  simpa [isHermitian_iff_isSymm] using hY.isHermitian

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_inv_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp hA.isUnit)

private lemma inv_mul_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_isUnit_det A |>.mp hA.isUnit)

/-- The Cayley–Stroh identity `N(θ) (cos θ · I + sin θ · N(0)) = cos θ · N(0) - sin θ · I`. -/
theorem strohRotatedMatrix_mul_cos_add_sin {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) (θ : ℝ) :
    strohRotatedMatrix X Y Z θ *
        (Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + Real.sin θ • strohMatrix X Y Z) =
      Real.cos θ • strohMatrix X Y Z - Real.sin θ • 1 := by
  have hXpos : X.PosDef := by simpa using hT 0
  have hXsymm : Xᵀ = X := (isSymm_X_of_strohFamilyT_posDef hT).eq
  have hYsymm : Yᵀ = Y := (isSymm_Y_of_strohFamilyT_posDef hT).eq
  have hXX : X * X⁻¹ = 1 := mul_inv_of_posDef hXpos
  have hTT : strohFamilyT X Y Z θ * (strohFamilyT X Y Z θ)⁻¹ = 1 := mul_inv_of_posDef (hT θ)
  have hTT' : (strohFamilyT X Y Z θ)⁻¹ * strohFamilyT X Y Z θ = 1 := inv_mul_of_posDef (hT θ)
  set c := Real.cos θ with hc_def
  set s := Real.sin θ with hs_def
  set T := strohFamilyT X Y Z θ
  set R := strohFamilyR X Y Z θ
  set Q := strohFamilyQ X Y Z θ
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq θ
    linarith
  have hRT : Rᵀ = (c ^ 2) • Zᵀ + (s * c) • (X - Y) - (s ^ 2) • Z := by
    simp only [R, strohFamilyR, transpose_sub, transpose_add, transpose_smul,
      transpose_transpose, hXsymm, hYsymm, ← hc_def, ← hs_def]
  have h12_aux : s • (Rᵀ + Z) = c • X - c • T := by
    ext i j
    rw [hRT]
    dsimp only [T, strohFamilyT]
    rw [← hc_def, ← hs_def]
    dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp only [smul_eq_mul]
    linear_combination (c * X i j - s * Z i j) * hcs
  have h11_aux : c • (Zᵀ - Rᵀ) + s • (T - Y) = 0 := by
    ext i j
    rw [hRT]
    dsimp only [T, strohFamilyT]
    rw [← hc_def, ← hs_def]
    dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply]
    simp only [smul_eq_mul]
    linear_combination (-c * Zᵀ i j + s * Y i j) * hcs
  have h22_aux : c • (R - Z) - s • X = -(s • Q) := by
    ext i j
    dsimp only [R, Q, strohFamilyR, strohFamilyQ]
    rw [← hc_def, ← hs_def]
    dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]
    simp only [smul_eq_mul]
    linear_combination (c * Z i j + s * X i j) * hcs
  have h21_aux : c • (Y - Q) + s • (R + Zᵀ) = 0 := by
    ext i j
    dsimp only [R, Q, strohFamilyR, strohFamilyQ]
    rw [← hc_def, ← hs_def]
    dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply]
    simp only [smul_eq_mul]
    linear_combination (-c * Y i j - s * Zᵀ i j) * hcs
  set L : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks T 0 R 1
  set Linv : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks T⁻¹ 0 (-(R * T⁻¹)) 1
  have hLinvL : Linv * L = 1 := by
    simp only [Linv, L, fromBlocks_multiply, hTT', mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, neg_mul, Matrix.mul_assoc, neg_add_cancel, fromBlocks_one]
  suffices hmul :
      L * (strohRotatedMatrix X Y Z θ * (c • 1 + s • strohMatrix X Y Z)) =
        L * (c • strohMatrix X Y Z - s • 1) by
    calc strohRotatedMatrix X Y Z θ * (c • 1 + s • strohMatrix X Y Z)
        = (Linv * L) * (strohRotatedMatrix X Y Z θ * (c • 1 + s • strohMatrix X Y Z)) := by
          rw [hLinvL, one_mul]
      _ = Linv * (L * (strohRotatedMatrix X Y Z θ * (c • 1 + s • strohMatrix X Y Z))) := by
          rw [Matrix.mul_assoc]
      _ = Linv * (L * (c • strohMatrix X Y Z - s • 1)) := by rw [hmul]
      _ = (Linv * L) * (c • strohMatrix X Y Z - s • 1) := by rw [Matrix.mul_assoc]
      _ = c • strohMatrix X Y Z - s • 1 := by rw [hLinvL, one_mul]
  have hLN : L * strohRotatedMatrix X Y Z θ = Matrix.fromBlocks (-Rᵀ) 1 (-Q) 0 := by
    change L * strohMatrix T Q R = Matrix.fromBlocks (-Rᵀ) 1 (-Q) 0
    simp only [L, strohMatrix, fromBlocks_multiply, mul_neg, zero_mul, neg_zero, add_zero, one_mul]
    rw [fromBlocks_inj]
    refine ⟨?_, hTT, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, hTT, one_mul]
    · rw [← Matrix.mul_assoc R T⁻¹ Rᵀ]
      abel
    · abel
  rw [← Matrix.mul_assoc, hLN]
  have hRHS_expand :
      c • strohMatrix X Y Z - s • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        Matrix.fromBlocks (c • (-(X⁻¹ * Zᵀ)) - s • 1) (c • X⁻¹)
          (c • (Z * X⁻¹ * Zᵀ - Y)) (c • (-(Z * X⁻¹)) - s • 1) := by
    rw [strohMatrix, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_smul, fromBlocks_smul,
      fromBlocks_neg, fromBlocks_add]
    simp only [smul_zero, neg_zero, add_zero, ← sub_eq_add_neg]
  have hLHS_expand :
      c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + s • strohMatrix X Y Z =
        Matrix.fromBlocks (c • 1 + s • (-(X⁻¹ * Zᵀ))) (s • X⁻¹)
          (s • (Z * X⁻¹ * Zᵀ - Y)) (c • 1 + s • (-(Z * X⁻¹))) := by
    rw [strohMatrix, ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
    simp
  rw [hLHS_expand, hRHS_expand, fromBlocks_multiply, fromBlocks_multiply]
  have h12 : (-Rᵀ) * (s • X⁻¹) + 1 * (c • 1 + s • -(Z * X⁻¹)) = T * (c • X⁻¹) + 0 := by
    rw [add_zero, one_mul, mul_smul_comm, smul_neg, Matrix.mul_smul, neg_mul, smul_neg,
      ← sub_eq_add_neg, ← add_sub_assoc]
    have hkey : -(s • (Rᵀ * X⁻¹)) + c • 1 - s • (Z * X⁻¹) = c • 1 - (s • (Rᵀ + Z)) * X⁻¹ := by
      rw [smul_mul_assoc, add_mul, smul_add]
      abel
    rw [hkey, h12_aux, sub_mul, smul_mul_assoc, smul_mul_assoc, hXX]
    abel
  have h11 :
      (-Rᵀ) * (c • 1 + s • -(X⁻¹ * Zᵀ)) + 1 * (s • (Z * X⁻¹ * Zᵀ - Y)) =
        T * (c • -(X⁻¹ * Zᵀ) - s • 1) + 0 := by
    have hkey : s • ((Rᵀ + Z) * X⁻¹ * Zᵀ) = c • Zᵀ - c • (T * X⁻¹ * Zᵀ) := by
      rw [← smul_mul_assoc, ← smul_mul_assoc, h12_aux, sub_mul, sub_mul,
        smul_mul_assoc, smul_mul_assoc, hXX, one_mul, smul_mul_assoc, smul_mul_assoc,
        Matrix.mul_assoc]
    have hkey' : c • Zᵀ - c • Rᵀ - s • Y = -(s • T) := by
      have h0 : c • Zᵀ - c • Rᵀ + (s • T - s • Y) = 0 := by
        simpa only [smul_sub] using h11_aux
      exact eq_neg_of_add_eq_zero_left (by abel_nf at h0 ⊢; exact h0)
    calc (-Rᵀ) * (c • 1 + s • -(X⁻¹ * Zᵀ)) + 1 * (s • (Z * X⁻¹ * Zᵀ - Y))
        = -(c • Rᵀ) + s • ((Rᵀ + Z) * X⁻¹ * Zᵀ) - s • Y := by
          simp only [one_mul, mul_add, mul_sub, mul_smul_comm, mul_neg, neg_mul, neg_neg,
            mul_one, add_mul, smul_add, smul_sub, smul_neg, Matrix.mul_assoc]
          abel
      _ = -(c • Rᵀ) + (c • Zᵀ - c • (T * X⁻¹ * Zᵀ)) - s • Y := by rw [hkey]
      _ = (c • Zᵀ - c • Rᵀ - s • Y) - c • (T * X⁻¹ * Zᵀ) := by abel
      _ = -(s • T) - c • (T * X⁻¹ * Zᵀ) := by rw [hkey']
      _ = T * (c • -(X⁻¹ * Zᵀ) - s • 1) + 0 := by
          simp only [add_zero, mul_sub, mul_smul_comm, mul_neg, smul_neg, mul_one, Matrix.mul_assoc]
          abel
  have h22 : (-Q) * (s • X⁻¹) + 0 = R * (c • X⁻¹) + 1 * (c • -(Z * X⁻¹) - s • 1) := by
    have hkey : c • (R * X⁻¹) - c • (Z * X⁻¹) - s • 1 = (c • (R - Z) - s • X) * X⁻¹ := by
      rw [sub_mul, smul_mul_assoc, sub_mul, smul_mul_assoc, smul_sub, hXX]
    calc (-Q) * (s • X⁻¹) + 0
        = (-(s • Q)) * X⁻¹ := by
          simp only [add_zero, neg_mul, mul_smul_comm, smul_neg, smul_mul_assoc]
      _ = (c • (R - Z) - s • X) * X⁻¹ := by rw [← h22_aux]
      _ = c • (R * X⁻¹) - c • (Z * X⁻¹) - s • 1 := hkey.symm
      _ = R * (c • X⁻¹) + 1 * (c • -(Z * X⁻¹) - s • 1) := by
          simp only [one_mul, mul_smul_comm, smul_neg]
          abel
  have h21 :
      (-Q) * (c • 1 + s • -(X⁻¹ * Zᵀ)) + 0 =
        R * (c • -(X⁻¹ * Zᵀ) - s • 1) + 1 * (c • (Z * X⁻¹ * Zᵀ - Y)) := by
    have hsQ : s • Q = c • (Z - R) + s • X := by
      have h0 := congrArg Neg.neg h22_aux
      simp only [neg_neg, neg_sub, smul_sub] at h0
      rw [← h0, smul_sub]
      abel
    have hkey : s • (Q * X⁻¹ * Zᵀ) = c • ((Z - R) * X⁻¹ * Zᵀ) + s • Zᵀ := by
      rw [← smul_mul_assoc, ← smul_mul_assoc, hsQ, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hXX, smul_mul_assoc, one_mul]
    have hkey' : -(c • Q) + s • Zᵀ = -(s • R) - c • Y := by
      have h0 : c • Y - c • Q + (s • R + s • Zᵀ) = 0 := by
        simpa only [smul_sub, smul_add] using h21_aux
      have h1 : -(c • Q) + s • Zᵀ + (s • R + c • Y) = 0 := by abel_nf at h0 ⊢; exact h0
      have h2 := eq_neg_of_add_eq_zero_left h1
      abel_nf at h2 ⊢; exact h2
    calc (-Q) * (c • 1 + s • -(X⁻¹ * Zᵀ)) + 0
        = -(c • Q) + s • (Q * X⁻¹ * Zᵀ) := by
          simp only [add_zero, mul_add, mul_smul_comm, mul_neg, neg_mul, neg_neg, smul_neg,
            mul_one, Matrix.mul_assoc]
      _ = -(c • Q) + (c • ((Z - R) * X⁻¹ * Zᵀ) + s • Zᵀ) := by rw [hkey]
      _ = (-(c • Q) + s • Zᵀ) + c • ((Z - R) * X⁻¹ * Zᵀ) := by abel
      _ = (-(s • R) - c • Y) + c • ((Z - R) * X⁻¹ * Zᵀ) := by rw [hkey']
      _ = R * (c • -(X⁻¹ * Zᵀ) - s • 1) + 1 * (c • (Z * X⁻¹ * Zᵀ - Y)) := by
          simp only [one_mul, mul_sub, sub_mul, mul_smul_comm, mul_neg, smul_neg, mul_one,
            smul_sub, Matrix.mul_assoc]
          abel
  congr 1
  · simpa only [zero_mul, add_zero] using h11
  · simpa only [zero_mul, add_zero] using h12
  · simpa only [zero_mul, add_zero] using h21
  · simpa only [zero_mul, add_zero] using h22

/-- Invertibility of `cos θ · I + sin θ · N(0)` for all `θ ∈ ℝ`. -/
theorem isUnit_cos_add_sin_strohMatrix {X Y Z : Matrix n n ℝ}
    (hT : ∀ θ : ℝ, (strohFamilyT X Y Z θ).PosDef) (θ : ℝ) :
    IsUnit (Real.cos θ • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + Real.sin θ • strohMatrix X Y Z) := by
  set c := Real.cos θ
  set s := Real.sin θ
  set A := c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) + s • strohMatrix X Y Z
  set B := c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - s • strohRotatedMatrix X Y Z θ
  have hBA : B * A = 1 := by
    calc B * A
        = c • A - s • (strohRotatedMatrix X Y Z θ * A) := by
          simp only [B, sub_mul, smul_mul_assoc, one_mul]
      _ = c • (c • 1 + s • strohMatrix X Y Z) - s • (c • strohMatrix X Y Z - s • 1) := by
          rw [strohRotatedMatrix_mul_cos_add_sin hT θ]
      _ = (c ^ 2 + s ^ 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
          simp only [smul_add, smul_sub, smul_smul, add_smul, sq]
          rw [mul_comm s c]
          abel
      _ = 1 := by
          have hcs : c ^ 2 + s ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
          rw [hcs, one_smul]
  exact isUnit_iff_exists_inv.mpr ⟨B, mul_eq_one_comm.mp hBA⟩

end CayleyStroh

/-! ### Scalar Möbius Integrals -/

section MobiusIntegrals

/-- For `lam ∈ ℂ` with `lam.im ≠ 0`, `cos θ + sin θ · lam ≠ 0` for all `θ ∈ ℝ`. -/
theorem cos_add_sin_mul_ne_zero {lam : ℂ} (hlam : lam.im ≠ 0) (θ : ℝ) :
    (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam ≠ 0 := by
  intro h
  have him : Real.sin θ * lam.im = 0 := by
    have h0 := congrArg Complex.im h
    simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_add, zero_mul, add_zero] using h0
  have hsin : Real.sin θ = 0 := (mul_eq_zero.mp him).resolve_right hlam
  have hcos : Real.cos θ = 0 := by
    have h0 := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, hsin, zero_mul, sub_zero, add_zero] using h0
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos] at h1
  norm_num at h1

private lemma mobius_denom_pos {a b : ℝ} (hb : b ≠ 0) (θ : ℝ) :
    0 < (Real.cos θ + a * Real.sin θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
  have hnonneg : 0 ≤ (Real.cos θ + a * Real.sin θ) ^ 2 + (b * Real.sin θ) ^ 2 := by positivity
  refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
  intro h0
  have h1 : (Real.cos θ + a * Real.sin θ) ^ 2 = 0 := by nlinarith [sq_nonneg (b * Real.sin θ)]
  have h2 : (b * Real.sin θ) ^ 2 = 0 := by nlinarith [sq_nonneg (Real.cos θ + a * Real.sin θ)]
  have hsin : Real.sin θ = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp h2)).resolve_left hb
  have hcos : Real.cos θ = 0 := by
    have := sq_eq_zero_iff.mp h1
    simpa [hsin] using this
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos] at hsc
  norm_num at hsc

private lemma integral_mobius_re {a b : ℝ} (hb : b ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi,
      ((a * Real.cos θ - Real.sin θ) * (Real.cos θ + a * Real.sin θ) +
          b ^ 2 * Real.sin θ * Real.cos θ) /
        ((Real.cos θ + a * Real.sin θ) ^ 2 + (b * Real.sin θ) ^ 2) = 0 := by
  let D : ℝ → ℝ := fun θ ↦ (Real.cos θ + a * Real.sin θ) ^ 2 + (b * Real.sin θ) ^ 2
  let F : ℝ → ℝ := fun θ ↦ (2 : ℝ)⁻¹ * Real.log (D θ)
  have hDpos : ∀ θ, 0 < D θ := mobius_denom_pos hb
  have hDderiv : ∀ θ, HasDerivAt D
      (2 * ((a * Real.cos θ - Real.sin θ) * (Real.cos θ + a * Real.sin θ) +
        b ^ 2 * Real.sin θ * Real.cos θ)) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.cos t + a * Real.sin t)
        (-Real.sin θ + a * Real.cos θ) θ :=
      (Real.hasDerivAt_cos θ).add ((Real.hasDerivAt_sin θ).const_mul a)
    have h2 : HasDerivAt (fun t ↦ b * Real.sin t) (b * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul b
    have h3 := (h1.pow 2).add (h2.pow 2)
    convert h3 using 1
    ring
  have hFderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F
        (((a * Real.cos θ - Real.sin θ) * (Real.cos θ + a * Real.sin θ) +
            b ^ 2 * Real.sin θ * Real.cos θ) / D θ) θ := fun θ _ ↦ by
    have hlog : HasDerivAt (fun t ↦ Real.log (D t))
        ((2 * ((a * Real.cos θ - Real.sin θ) * (Real.cos θ + a * Real.sin θ) +
          b ^ 2 * Real.sin θ * Real.cos θ)) / D θ) θ :=
      (hDderiv θ).log (hDpos θ).ne'
    convert hlog.const_mul (2 : ℝ)⁻¹ using 1
    ring
  have hcont : Continuous (fun θ ↦
      ((a * Real.cos θ - Real.sin θ) * (Real.cos θ + a * Real.sin θ) +
          b ^ 2 * Real.sin θ * Real.cos θ) / D θ) := by
    refine Continuous.div ?_ ?_ (fun θ ↦ (hDpos θ).ne') <;> fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv (hcont.intervalIntegrable 0 Real.pi)]
  simp [F, D]

private lemma integral_mobius_im {a b : ℝ} (hb : b ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi,
      b / ((Real.cos θ + a * Real.sin θ) ^ 2 + (b * Real.sin θ) ^ 2) =
    if 0 < b then Real.pi else -Real.pi := by
  let D : ℝ → ℝ := fun θ ↦ (Real.cos θ + a * Real.sin θ) ^ 2 + (b * Real.sin θ) ^ 2
  let g : ℝ → ℝ := fun θ ↦ b / D θ
  have hDpos : ∀ θ, 0 < D θ := mobius_denom_pos hb
  have hg_cont : Continuous g :=
    continuous_const.div (by fun_prop) (fun θ ↦ (hDpos θ).ne')
  have hg_per : Function.Periodic g Real.pi := fun θ ↦ by
    simp only [g, D, Real.cos_add_pi, Real.sin_add_pi]
    congr 1; ring
  have hshift : ∫ θ in (0 : ℝ)..Real.pi, g θ =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), g θ := by
    have h1 := hg_per.intervalIntegral_add_eq (-(Real.pi / 2)) 0
    have heq1 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    have heq2 : (0 : ℝ) + Real.pi = Real.pi := by ring
    rw [heq1, heq2] at h1
    exact h1.symm
  rw [hshift]
  let u : ℝ → ℝ := fun θ ↦ (a + (a ^ 2 + b ^ 2) * Real.tan θ) / b
  let F : ℝ → ℝ := fun θ ↦ Real.arctan (u θ)
  have hab : 0 < a ^ 2 + b ^ 2 := by positivity
  have hFderiv : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt F (g θ) θ := by
    intro θ hθ
    have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
    have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := Real.hasDerivAt_tan hcos
    have hu : HasDerivAt u (((a ^ 2 + b ^ 2) * (1 / Real.cos θ ^ 2)) / b) θ :=
      ((htan.const_mul (a ^ 2 + b ^ 2)).const_add a).div_const b
    have hcomp := hu.arctan
    convert hcomp using 1
    have hD_ne : D θ ≠ 0 := (hDpos θ).ne'
    have hden : 1 + (u θ) ^ 2 = ((a ^ 2 + b ^ 2) / (b ^ 2 * Real.cos θ ^ 2)) * D θ := by
      simp only [u, D, Real.tan_eq_sin_div_cos]
      field_simp [hb, hcos]
      ring
    rw [hden]
    simp only [g]
    field_simp [hb, hcos, hab.ne', hD_ne]
  have hu_top : Filter.Tendsto u (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (if 0 < b then Filter.atTop else Filter.atBot) := by
    have ht : Filter.Tendsto Real.tan (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
        Filter.atTop := Real.tendsto_tan_pi_div_two
    have h1 : Filter.Tendsto (fun θ ↦ a + (a ^ 2 + b ^ 2) * Real.tan θ)
        (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ a (Filter.Tendsto.const_mul_atTop hab ht)
    split_ifs with hbp
    · exact Filter.Tendsto.atTop_div_const hbp h1
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb
      have := Filter.Tendsto.const_mul_atTop_of_neg (inv_neg_iff.mpr hbn) h1
      simpa [u, div_eq_inv_mul] using this
  have hu_bot : Filter.Tendsto u (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))))
      (if 0 < b then Filter.atBot else Filter.atTop) := by
    have ht : Filter.Tendsto Real.tan (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))))
        Filter.atBot := Real.tendsto_tan_neg_pi_div_two
    have h1 : Filter.Tendsto (fun θ ↦ a + (a ^ 2 + b ^ 2) * Real.tan θ)
        (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2)))) Filter.atBot :=
      Filter.tendsto_atBot_add_const_left _ a (Filter.Tendsto.const_mul_atBot hab ht)
    split_ifs with hbp
    · exact Filter.Tendsto.atBot_div_const hbp h1
    · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb
      have := Filter.Tendsto.const_mul_atBot_of_neg (inv_neg_iff.mpr hbn) h1
      simpa [u, div_eq_inv_mul] using this
  have hF_top : Filter.Tendsto F (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds (if 0 < b then Real.pi / 2 else -(Real.pi / 2))) := by
    split_ifs with hbp
    · rw [ite_eq_left hbp] at hu_top
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hu_top
    · rw [ite_eq_right hbp] at hu_top
      exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hu_top
  have hF_bot : Filter.Tendsto F (nhdsWithin (-(Real.pi / 2)) (Set.Ioi (-(Real.pi / 2))))
      (nhds (if 0 < b then -(Real.pi / 2) else Real.pi / 2)) := by
    split_ifs with hbp
    · rw [ite_eq_left hbp] at hu_bot
      exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hu_bot
    · rw [ite_eq_right hbp] at hu_bot
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hu_bot
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hFderiv
    (hg_cont.intervalIntegrable _ _) hF_bot hF_top]
  split_ifs <;> ring

/-- The scalar Möbius integral evaluates to `i · sgn(Im lam)`. -/
theorem integral_mobius_eq_sign_I {lam : ℂ} (hlam : lam.im ≠ 0) :
    (Real.pi⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi,
          ((Real.cos θ : ℂ) * lam - (Real.sin θ : ℂ)) /
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) =
      if 0 < lam.im then Complex.I else -Complex.I := by
  let f : ℝ → ℂ := fun θ ↦
    ((Real.cos θ : ℂ) * lam - (Real.sin θ : ℂ)) /
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam)
  have hf_cont : Continuous f := by
    refine Continuous.div ?_ ?_ (cos_add_sin_mul_ne_zero hlam) <;> fun_prop
  have hfre : ∀ θ, (f θ).re =
      ((lam.re * Real.cos θ - Real.sin θ) * (Real.cos θ + lam.re * Real.sin θ) +
          lam.im ^ 2 * Real.sin θ * Real.cos θ) /
        ((Real.cos θ + lam.re * Real.sin θ) ^ 2 + (lam.im * Real.sin θ) ^ 2) := fun θ ↦ by
    simp only [f, Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  have hfim : ∀ θ, (f θ).im =
      lam.im / ((Real.cos θ + lam.re * Real.sin θ) ^ 2 + (lam.im * Real.sin θ) ^ 2) := fun θ ↦ by
    have hsc := Real.sin_sq_add_cos_sq θ
    simp only [f, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
      zero_mul, sub_zero, add_zero, zero_add]
    have hden : (Real.cos θ + Real.sin θ * lam.re) * (Real.cos θ + Real.sin θ * lam.re) +
        (Real.sin θ * lam.im) * (Real.sin θ * lam.im) =
          (Real.cos θ + lam.re * Real.sin θ) ^ 2 + (lam.im * Real.sin θ) ^ 2 := by ring
    rw [← sub_div, hden]
    congr 1
    linear_combination lam.im * hsc
  have hint : IntervalIntegrable f MeasureTheory.volume 0 Real.pi :=
    hf_cont.intervalIntegrable 0 Real.pi
  have hI_re : (∫ θ in (0 : ℝ)..Real.pi, f θ).re = 0 := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    simpa only [hfre] using integral_mobius_re hlam
  have hI_im : (∫ θ in (0 : ℝ)..Real.pi, f θ).im = if 0 < lam.im then Real.pi else -Real.pi := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    simpa only [hfim] using integral_mobius_im hlam
  rw [← Complex.ofReal_inv]
  suffices ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, f θ =
      if 0 < lam.im then Complex.I else -Complex.I from this
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hI_re, mul_zero, zero_mul,
      sub_self]
    split_ifs <;> simp only [Complex.I_re, Complex.neg_re, neg_zero]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hI_re, hI_im, zero_mul,
      add_zero]
    split_ifs <;> simp only [Complex.I_im, Complex.neg_im, mul_neg,
      inv_mul_cancel₀ Real.pi_ne_zero]

/-- Vanishing of the nilpotent Möbius integrals for `j ≥ 1`. -/
theorem integral_mobius_nilpotent_eq_zero {lam : ℂ} (hlam : lam.im ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∫ θ in (0 : ℝ)..Real.pi,
      ((Real.sin θ : ℂ) ^ (j - 1)) /
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1) = 0 := by
  let q : ℝ → ℂ := fun θ ↦ (Real.sin θ : ℂ) / ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam)
  let F : ℝ → ℂ := fun θ ↦ ((j : ℂ)⁻¹) * (q θ) ^ j
  have hne : ∀ θ, (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam ≠ 0 := cos_add_sin_mul_ne_zero hlam
  have hqderiv : ∀ θ, HasDerivAt q (1 / ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ 2) θ := by
    intro θ
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
      (Real.hasDerivAt_sin θ).ofReal_comp
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      simpa using (Real.hasDerivAt_cos θ).ofReal_comp
    have hden : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ) + (Real.sin t : ℂ) * lam)
        (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * lam) θ :=
      hcos.add (hsin.mul_const lam)
    have hdiv := hsin.div hden (hne θ)
    convert hdiv using 1
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    congr 1
    linear_combination -hsc
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hFderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F
        (((Real.sin θ : ℂ) ^ (j - 1)) /
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1)) θ := by
    intro θ _
    have hpow := (hqderiv θ).pow j
    have hmul := hpow.const_mul ((j : ℂ)⁻¹)
    convert hmul using 1
    have hpow_eq : j - 1 + 2 = j + 1 := by omega
    simp only [q, div_pow, ← mul_assoc, inv_mul_cancel₀ hj0, one_mul]
    rw [div_mul_div_comm, mul_one, ← pow_add, hpow_eq]
  have hcont : Continuous (fun θ : ℝ ↦
      ((Real.sin θ : ℂ) ^ (j - 1)) /
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * lam) ^ (j + 1)) := by
    refine Continuous.div ?_ ?_ (fun θ ↦ pow_ne_zero _ (hne θ)) <;> fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv (hcont.intervalIntegrable 0 Real.pi)]
  have hj_ne : j ≠ 0 := by omega
  simp [F, q, zero_pow hj_ne]

end MobiusIntegrals

end Matrix
