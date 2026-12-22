module

public import PaperLib.Analysis.PDE.ZeroCurvature
public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Null Curves, Anti-Diagonal Moving Frames, Serret–Frenet Matrices, and 3D Null Cross Products

This module develops the differential geometry and moving-frame calculus of null curves equipped
with anti-diagonal pseudo-Euclidean (Darboux) frames under standard Lean axioms:

1. **Anti-diagonal metric (`antiDiagMatrix`, `antiDiagBilin`, `antiDiagContBilin`,
   `antiDiagInner`)**: involution `g * g = 1`, symmetry, unit/determinant invertibility
   (`det^2 = 1`), bilinear nondegeneracy, curve product rule, and the explicit Lorentzian isometry
   `antiDiag3IsoLorentz` identifying `(Fin 3 → ℝ, antiDiagInner 3)` with Minkowski `3`-space
   `signedInner (pseudoEuclideanSign 3 1)` (and sign-flipped `lorentzCrossSign`).
2. **Null curves, moving frames, and zero curvature in `(V, B)`**: `IsNullCurveAt`,
   `IsAntiDiagFrame`, linear independence via `det_antiDiagMatrix_ne_zero`, metric-compatibility
   skew-symmetry (`Λ * g + g * Λᵀ = 0`), the general `N`-dimensional null Serret–Frenet matrix
   `nullFrenetMat` (including the `N = 3` matrix and general-`N` row equations), and zero-curvature
   compatibility (`Matrix.IsZeroCurvatureAt Λ M s t`) both in abstract `(V, B)` and via
   `Matrix.isZeroCurvatureAt_of_fundamentalMatrix_det_ne_zero`.
3. **Three-dimensional null cross product (`nullCross3`)**: bilinearity, mixed determinant identity
   `antiDiagInner 3 (nullCross3 u v) w = Matrix.det ![u, v, w]`, orthogonality, antisymmetry,
   Jacobi and Lagrange identities, and the universal Darboux cross-product rules for any
   positively oriented (`det = 1`) anti-diagonal frame.
4. **Non-vacuity and failure witnesses**: a nontrivial null helix in `M_3` with nonzero curvature
   and torsion, a `det = 1` Darboux cross-product witness, a `det = -1` orientation-sharpness
   witness, and a negative non-null and non-frame witness.

## Main declarations

- `PseudoEuclidean.antiDiagMatrix`, `PseudoEuclidean.antiDiagBilin`,
  `PseudoEuclidean.antiDiagContBilin`, `PseudoEuclidean.antiDiagInner`,
  `PseudoEuclidean.antiDiag3IsoLorentz`
- `PseudoEuclidean.IsNullCurveAt`, `PseudoEuclidean.IsAntiDiagFrame`,
  `PseudoEuclidean.antiDiagFrame_deriv_skew`, `PseudoEuclidean.nullFrenetSkewMat`,
  `PseudoEuclidean.nullFrenetMat`, `PseudoEuclidean.nullFrenetMat_row_mid`,
  `PseudoEuclidean.isZeroCurvatureAt_of_antiDiagFrame`,
  `PseudoEuclidean.isZeroCurvatureAt_of_antiDiagFrame_matrix`
- `PseudoEuclidean.nullCross3`, `PseudoEuclidean.nullCross3Bilin`,
  `PseudoEuclidean.hasDerivAt_nullCross3`, `PseudoEuclidean.antiDiagInner_nullCross3_eq_det`,
  `PseudoEuclidean.nullCross3_darboux_t_n`, `PseudoEuclidean.nullCross3_darboux_t_b`,
  `PseudoEuclidean.nullCross3_darboux_n_b`, `PseudoEuclidean.nullCross3_darboux_n_t`,
  `PseudoEuclidean.nullCross3_darboux_b_t`, `PseudoEuclidean.nullCross3_darboux_b_n`

## References

* Metin Gürses, Asli Pekcan, *Moving null curves and integrability*, arXiv:2401.12841 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix Topology

namespace PseudoEuclidean

/-! ### 1. Anti-Diagonal Metric and Lorentzian Isometry -/

section AntiDiagMetric

/-- The `N × N` anti-diagonal (exchange) matrix with `1` on the anti-diagonal
`(i : ℕ) + (j : ℕ) + 1 = N` and `0` elsewhere. -/
def antiDiagMatrix (N : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j : Fin N ↦ if (i : ℕ) + (j : ℕ) + 1 = N then (1 : R) else 0

/-- Definitional unfolding of `PseudoEuclidean.antiDiagMatrix`. -/
theorem antiDiagMatrix_def (N : ℕ) (R : Type*) [Zero R] [One R] :
    antiDiagMatrix N R =
      Matrix.of fun i j : Fin N ↦ if (i : ℕ) + (j : ℕ) + 1 = N then (1 : R) else 0 := by rfl

/-- Entry formula for `PseudoEuclidean.antiDiagMatrix`. -/
@[simp, grind =]
theorem antiDiagMatrix_apply (N : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin N) :
    antiDiagMatrix N R i j = if (i : ℕ) + (j : ℕ) + 1 = N then (1 : R) else 0 := by rfl

/-- Symmetry under transpose of `PseudoEuclidean.antiDiagMatrix`. -/
@[simp, grind =]
theorem transpose_antiDiagMatrix (N : ℕ) (R : Type*) [Zero R] [One R] :
    (antiDiagMatrix N R)ᵀ = antiDiagMatrix N R := by
  ext i j
  simp only [Matrix.transpose_apply, antiDiagMatrix_apply, add_comm (j : ℕ) (i : ℕ)]

/-- `PseudoEuclidean.antiDiagMatrix` is symmetric. -/
theorem isSymm_antiDiagMatrix (N : ℕ) (R : Type*) [Zero R] [One R] :
    (antiDiagMatrix N R).IsSymm :=
  transpose_antiDiagMatrix N R

/-- `PseudoEuclidean.antiDiagMatrix` is an involution: `g * g = 1`. -/
@[simp]
theorem antiDiagMatrix_mul_self (N : ℕ) (R : Type*) [NonAssocSemiring R] :
    antiDiagMatrix N R * antiDiagMatrix N R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · have hi : (i : ℕ) + (Fin.rev i : ℕ) + 1 = N := by simp [Fin.val_rev]; omega
    have hj : ((Fin.rev i : ℕ) + (j : ℕ) + 1 = N) ↔ i = j := by
      simp only [Fin.val_rev, Fin.ext_iff]; omega
    rw [antiDiagMatrix_apply, antiDiagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      one_mul]
    simp only [hj]
  · intro k _ hki
    have hne : (i : ℕ) + (k : ℕ) + 1 ≠ N := by
      intro h; apply hki; apply Fin.ext; simp [Fin.val_rev]; omega
    rw [antiDiagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ (Fin.rev i)) hi

/-- `PseudoEuclidean.antiDiagMatrix` is a unit over any semiring. -/
theorem isUnit_antiDiagMatrix (N : ℕ) (R : Type*) [Semiring R] :
    IsUnit (antiDiagMatrix N R) :=
  ⟨⟨antiDiagMatrix N R, antiDiagMatrix N R,
    antiDiagMatrix_mul_self N R, antiDiagMatrix_mul_self N R⟩, rfl⟩

/-- Squared determinant `(det (antiDiagMatrix N R)) ^ 2 = 1` over any commutative ring. -/
theorem det_sq_antiDiagMatrix (N : ℕ) (R : Type*) [CommRing R] :
    (antiDiagMatrix N R).det ^ 2 = 1 := by
  rw [sq, ← Matrix.det_mul, antiDiagMatrix_mul_self, Matrix.det_one]

/-- Nonvanishing of `det (antiDiagMatrix N R)` over any nontrivial commutative ring. -/
theorem det_antiDiagMatrix_ne_zero (N : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (antiDiagMatrix N R).det ≠ 0 := by
  intro h
  have hsq := det_sq_antiDiagMatrix N R
  rw [h, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

/-- Explicit `3 × 3` anti-diagonal matrix `![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]`. -/
theorem antiDiagMatrix_three (R : Type*) [Zero R] [One R] :
    antiDiagMatrix 3 R = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Algebraic bilinear form associated to `antiDiagMatrix N ℝ` on `Fin N → ℝ`. -/
def antiDiagBilin (N : ℕ) : LinearMap.BilinForm ℝ (Fin N → ℝ) :=
  Matrix.toBilin' (antiDiagMatrix N ℝ)

/-- Definitional unfolding of `PseudoEuclidean.antiDiagBilin`. -/
theorem antiDiagBilin_def (N : ℕ) :
    antiDiagBilin N = Matrix.toBilin' (antiDiagMatrix N ℝ) := by rfl

/-- Coordinate sum formula for `PseudoEuclidean.antiDiagBilin`. -/
@[simp, grind =]
theorem antiDiagBilin_apply (N : ℕ) (u v : Fin N → ℝ) :
    antiDiagBilin N u v = ∑ i : Fin N, u i * v (Fin.rev i) := by
  rw [antiDiagBilin_def, Matrix.toBilin'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.rev i)]
  · have hsum : (i : ℕ) + (Fin.rev i : ℕ) + 1 = N := by simp [Fin.val_rev]; omega
    rw [antiDiagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
    ring
  · intro j _ hji
    have hne : (i : ℕ) + (j : ℕ) + 1 ≠ N := by
      intro h; apply hji; apply Fin.ext; simp [Fin.val_rev]; omega
    rw [antiDiagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    ring
  · intro hi; exact absurd (Finset.mem_univ (Fin.rev i)) hi

/-- Symmetry of `PseudoEuclidean.antiDiagBilin`. -/
theorem isSymm_antiDiagBilin (N : ℕ) : (antiDiagBilin N).IsSymm :=
  Matrix.isSymm_toBilin'_iff_isSymm.mpr (transpose_antiDiagMatrix N ℝ)

/-- Nondegeneracy of `PseudoEuclidean.antiDiagBilin`. -/
theorem nondegenerate_antiDiagBilin (N : ℕ) : (antiDiagBilin N).Nondegenerate := by
  refine Matrix.Nondegenerate.toBilin' ?_
  rw [Matrix.nondegenerate_iff_forall_vecMul_and_mulVec_eq_zero]
  have hdet := det_antiDiagMatrix_ne_zero N ℝ
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero hdet hv⟩
  have hv' : (antiDiagMatrix N ℝ)ᵀ *ᵥ v = 0 := by rwa [Matrix.mulVec_transpose]
  rw [transpose_antiDiagMatrix] at hv'
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hv'

/-- Continuous bilinear form on `Fin N → ℝ` induced by `antiDiagMatrix N ℝ`. -/
noncomputable def antiDiagContBilin (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (antiDiagBilin N) N fun u v ↦ by
    rw [antiDiagBilin_apply]
    calc |∑ i : Fin N, u i * v (Fin.rev i)|
        ≤ ∑ i : Fin N, |u i * v (Fin.rev i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, ‖u‖ * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v (Fin.rev i))
            (abs_nonneg _) (norm_nonneg _)
      _ = (N : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

/-- Definitional identification of `antiDiagContBilin` with `antiDiagBilin`. -/
theorem antiDiagContBilin_toBilinForm (N : ℕ) (u v : Fin N → ℝ) :
    antiDiagContBilin N u v = antiDiagBilin N u v := by
  exact LinearMap.mkContinuous₂_apply _ _ u v

/-- Coordinate sum formula for `PseudoEuclidean.antiDiagContBilin`. -/
@[simp, grind =]
theorem antiDiagContBilin_apply (N : ℕ) (u v : Fin N → ℝ) :
    antiDiagContBilin N u v = ∑ i : Fin N, u i * v (Fin.rev i) := by
  rw [antiDiagContBilin_toBilinForm, antiDiagBilin_apply]

/-- Anti-diagonal inner product `⟨u, v⟩ = ∑ i, u i * v (Fin.rev i)` on `Fin N → ℝ`. -/
noncomputable def antiDiagInner (N : ℕ) (u v : Fin N → ℝ) : ℝ := antiDiagContBilin N u v

/-- Definitional unfolding of `PseudoEuclidean.antiDiagInner`. -/
theorem antiDiagInner_def (N : ℕ) (u v : Fin N → ℝ) :
    antiDiagInner N u v = antiDiagContBilin N u v := by rfl

/-- Coordinate sum formula for `PseudoEuclidean.antiDiagInner`. -/
@[simp, grind =]
theorem antiDiagInner_apply (N : ℕ) (u v : Fin N → ℝ) :
    antiDiagInner N u v = ∑ i : Fin N, u i * v (Fin.rev i) := by
  exact antiDiagContBilin_apply N u v

/-- Explicit `3`-dimensional anti-diagonal inner product `u 0 * v 2 + u 1 * v 1 + u 2 * v 0`. -/
theorem antiDiagInner_three (u v : Fin 3 → ℝ) :
    antiDiagInner 3 u v = u 0 * v 2 + u 1 * v 1 + u 2 * v 0 := by
  rw [antiDiagInner_apply, Fin.sum_univ_three]
  simp [Fin.rev]

/-- Symmetry of `PseudoEuclidean.antiDiagInner`. -/
theorem antiDiagInner_comm (N : ℕ) (u v : Fin N → ℝ) :
    antiDiagInner N u v = antiDiagInner N v u := by
  simpa [antiDiagInner_def, antiDiagContBilin_toBilinForm] using (isSymm_antiDiagBilin N).eq u v

/-- Left additivity of `PseudoEuclidean.antiDiagInner`. -/
theorem antiDiagInner_add_left (N : ℕ) (u₁ u₂ v : Fin N → ℝ) :
    antiDiagInner N (u₁ + u₂) v = antiDiagInner N u₁ v + antiDiagInner N u₂ v :=
  (antiDiagContBilin N).map_add₂ u₁ u₂ v

/-- Left subtractivity of `PseudoEuclidean.antiDiagInner`. -/
theorem antiDiagInner_sub_left (N : ℕ) (u₁ u₂ v : Fin N → ℝ) :
    antiDiagInner N (u₁ - u₂) v = antiDiagInner N u₁ v - antiDiagInner N u₂ v :=
  (antiDiagContBilin N).map_sub₂ u₁ u₂ v

/-- Left scalar homogeneity of `PseudoEuclidean.antiDiagInner`. -/
theorem antiDiagInner_smul_left (N : ℕ) (c : ℝ) (u v : Fin N → ℝ) :
    antiDiagInner N (c • u) v = c * antiDiagInner N u v := by
  rw [antiDiagInner_def, ContinuousLinearMap.map_smul₂, smul_eq_mul, antiDiagInner_def]

/-- Right scalar homogeneity of `PseudoEuclidean.antiDiagInner`. -/
theorem antiDiagInner_smul_right (N : ℕ) (c : ℝ) (u v : Fin N → ℝ) :
    antiDiagInner N u (c • v) = c * antiDiagInner N u v := by
  rw [antiDiagInner_def, map_smul, smul_eq_mul, antiDiagInner_def]

/-- Left separation of `PseudoEuclidean.antiDiagInner`. -/
theorem eq_zero_of_forall_antiDiagInner (N : ℕ) {u : Fin N → ℝ}
    (hu : ∀ v : Fin N → ℝ, antiDiagInner N u v = 0) : u = 0 :=
  (nondegenerate_antiDiagBilin N).1 u fun v ↦ by
    simpa only [← antiDiagContBilin_toBilinForm, ← antiDiagInner_def] using hu v

/-- Product rule for differentiating a continuous bilinear pairing `B (u s) (v s)`. -/
theorem hasDerivAt_contBilin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {u v : ℝ → V} {u' v' : V} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ B (u s) (v s)) (B u' (v t) + B (u t) v') t :=
  (B.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

/-- Product rule for differentiating `antiDiagInner N (u s) (v s)` along curves. -/
theorem hasDerivAt_antiDiagInner (N : ℕ) {u v : ℝ → Fin N → ℝ} {u' v' : Fin N → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ antiDiagInner N (u s) (v s))
      (antiDiagInner N u' (v t) + antiDiagInner N (u t) v') t :=
  hasDerivAt_contBilin (antiDiagContBilin N) hu hv

/-- Linear equivalence from `(Fin 3 → ℝ, antiDiagInner 3)` to Minkowski `3`-space
`(Fin 3 → ℝ, signedInner ![1, 1, -1])`, sending `u ↦ ![(u 0 + u 2)/√2, u 1, (u 2 - u 0)/√2]`. -/
noncomputable def antiDiag3IsoLorentz : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u := ![(u 0 + u 2) / Real.sqrt 2, u 1, (u 2 - u 0) / Real.sqrt 2]
  invFun w := ![(w 0 - w 2) / Real.sqrt 2, w 1, (w 0 + w 2) / Real.sqrt 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring
  left_inv u := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i
    fin_cases i
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta]
      field_simp; rw [hsq]; ring
    · simp
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk]
      field_simp; rw [hsq]; ring
  right_inv w := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i
    fin_cases i
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta]
      field_simp; rw [hsq]; ring
    · simp
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk]
      field_simp; rw [hsq]; ring

/-- Evaluation formula for `PseudoEuclidean.antiDiag3IsoLorentz`. -/
@[simp, grind =]
theorem antiDiag3IsoLorentz_apply (u : Fin 3 → ℝ) :
    antiDiag3IsoLorentz u =
      ![(u 0 + u 2) / Real.sqrt 2, u 1, (u 2 - u 0) / Real.sqrt 2] := by rfl

/-- Evaluation formula for `PseudoEuclidean.antiDiag3IsoLorentz.symm`. -/
@[simp, grind =]
theorem antiDiag3IsoLorentz_symm_apply (w : Fin 3 → ℝ) :
    antiDiag3IsoLorentz.symm w =
      ![(w 0 - w 2) / Real.sqrt 2, w 1, (w 0 + w 2) / Real.sqrt 2] := by rfl

/-- Explicit signature vector `pseudoEuclideanSign 3 1 = ![1, 1, -1]`. -/
theorem pseudoEuclideanSign_three_one : pseudoEuclideanSign 3 1 = ![1, 1, -1] := by
  ext i; fin_cases i <;> norm_num [pseudoEuclideanSign_apply]

/-- `antiDiag3IsoLorentz` is an isometry from `(Fin 3 → ℝ, antiDiagInner 3)` to Lorentzian
Minkowski `3`-space `(Fin 3 → ℝ, signedInner (pseudoEuclideanSign 3 1))`. -/
theorem signedInner_antiDiag3IsoLorentz (u v : Fin 3 → ℝ) :
    signedInner (pseudoEuclideanSign 3 1) (antiDiag3IsoLorentz u) (antiDiag3IsoLorentz v) =
      antiDiagInner 3 u v := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [pseudoEuclideanSign_three_one, signedInner_apply, Fin.sum_univ_three, antiDiagInner_three]
  simp only [antiDiag3IsoLorentz_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  rw [hsq]
  ring

/-- Inverse isometry identifying `antiDiagInner 3` on `antiDiag3IsoLorentz.symm` with
`signedInner (pseudoEuclideanSign 3 1)`. -/
theorem antiDiagInner_antiDiag3IsoLorentz_symm (w z : Fin 3 → ℝ) :
    antiDiagInner 3 (antiDiag3IsoLorentz.symm w) (antiDiag3IsoLorentz.symm z) =
      signedInner (pseudoEuclideanSign 3 1) w z := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (signedInner_antiDiag3IsoLorentz (antiDiag3IsoLorentz.symm w) (antiDiag3IsoLorentz.symm z)).symm

/-- Reversing coordinates after `antiDiag3IsoLorentz` identifies `-antiDiagInner 3` with
`signedInner lorentzCrossSign`. -/
theorem signedInner_lorentzCrossSign_antiDiag3IsoLorentz (u v : Fin 3 → ℝ) :
    signedInner lorentzCrossSign
        (fun i ↦ antiDiag3IsoLorentz u (Fin.rev i))
        (fun i ↦ antiDiag3IsoLorentz v (Fin.rev i)) = -antiDiagInner 3 u v := by
  rw [← signedInner_antiDiag3IsoLorentz u v, pseudoEuclideanSign_three_one, signedInner_apply,
    signedInner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [Fin.rev]
  ring

end AntiDiagMetric

/-! ### 2. Null Curves, Anti-Diagonal Frames, Serret–Frenet Matrices, and Zero Curvature -/

section MovingFrames

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A curve `γ : ℝ → V` is null (isotropic) at `s` with respect to `B` if
`B (deriv γ s) (deriv γ s) = 0`. -/
def IsNullCurveAt (B : V →L[ℝ] V →L[ℝ] ℝ) (γ : ℝ → V) (s : ℝ) : Prop :=
  B (deriv γ s) (deriv γ s) = 0

/-- Definitional unfolding of `PseudoEuclidean.IsNullCurveAt`. -/
theorem isNullCurveAt_def (B : V →L[ℝ] V →L[ℝ] ℝ) (γ : ℝ → V) (s : ℝ) :
    IsNullCurveAt B γ s = (B (deriv γ s) (deriv γ s) = 0) := by rfl

/-- Equivalence unfolding `PseudoEuclidean.IsNullCurveAt`. -/
@[simp, grind =]
theorem isNullCurveAt_iff {B : V →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ → V} {s : ℝ} :
    IsNullCurveAt B γ s ↔ B (deriv γ s) (deriv γ s) = 0 := by rfl

/-- Nullity at `s` deduced from an explicit velocity vector `HasDerivAt γ v s`. -/
theorem IsNullCurveAt.of_hasDerivAt {B : V →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ → V} {v : V} {s : ℝ}
    (hγ : HasDerivAt γ v s) (hv : B v v = 0) : IsNullCurveAt B γ s := by
  rw [isNullCurveAt_iff, hγ.deriv, hv]

/-- A frame `e : Fin N → V` is an anti-diagonal (null/Darboux) frame with respect to `B` if its
Gram matrix equals `antiDiagMatrix N ℝ`: `B (e a) (e b) = antiDiagMatrix N ℝ a b`. -/
def IsAntiDiagFrame {N : ℕ} (B : V →L[ℝ] V →L[ℝ] ℝ) (e : Fin N → V) : Prop :=
  ∀ a b : Fin N, B (e a) (e b) = antiDiagMatrix N ℝ a b

/-- Definitional unfolding of `PseudoEuclidean.IsAntiDiagFrame`. -/
theorem isAntiDiagFrame_def {N : ℕ} (B : V →L[ℝ] V →L[ℝ] ℝ) (e : Fin N → V) :
    IsAntiDiagFrame B e = (∀ a b : Fin N, B (e a) (e b) = antiDiagMatrix N ℝ a b) := by rfl

/-- Equivalence unfolding `PseudoEuclidean.IsAntiDiagFrame`. -/
@[simp, grind =]
theorem isAntiDiagFrame_iff {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {e : Fin N → V} :
    IsAntiDiagFrame B e ↔ ∀ a b : Fin N, B (e a) (e b) = antiDiagMatrix N ℝ a b := by rfl

/-- Pairwise pairing formula of an anti-diagonal frame. -/
theorem IsAntiDiagFrame.apply {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {e : Fin N → V}
    (he : IsAntiDiagFrame B e) (a b : Fin N) : B (e a) (e b) = antiDiagMatrix N ℝ a b := by
  exact he a b

/-- Opposite-index pairing `B (e a) (e (Fin.rev a)) = 1` of an anti-diagonal frame. -/
theorem IsAntiDiagFrame.apply_rev {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {e : Fin N → V}
    (he : IsAntiDiagFrame B e) (a : Fin N) : B (e a) (e (Fin.rev a)) = 1 := by
  have hsum : (a : ℕ) + (Fin.rev a : ℕ) + 1 = N := by simp [Fin.val_rev]; omega
  rw [he.apply, antiDiagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]

/-- Every anti-diagonal frame `e : Fin N → V` is linearly independent over `ℝ`. -/
theorem IsAntiDiagFrame.linearIndependent {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {e : Fin N → V}
    (he : IsAntiDiagFrame B e) : LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hmul : antiDiagMatrix N ℝ *ᵥ c = 0 := by
    ext i
    have hi := congr_arg (fun v ↦ B v (e i)) hc
    rw [map_zero, zero_apply, map_sum] at hi
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, he.apply] at hi
    simpa only [Matrix.mulVec, dotProduct, antiDiagMatrix_apply, add_comm (i : ℕ), Pi.zero_apply,
      mul_comm] using hi
  exact congr_fun (Matrix.eq_zero_of_mulVec_eq_zero (det_antiDiagMatrix_ne_zero N ℝ) hmul) a

/-- Determinant identity `E.det ^ 2 = 1` for a matrix whose rows form an anti-diagonal frame. -/
theorem det_sq_eq_one_of_isAntiDiagFrame {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : IsAntiDiagFrame (antiDiagContBilin N) E) : E.det ^ 2 = 1 := by
  have hgram : E * antiDiagMatrix N ℝ * Eᵀ = antiDiagMatrix N ℝ := by
    ext a b
    have ha := hE.apply a b
    rw [antiDiagContBilin_apply] at ha
    have hlhs : ∑ j : Fin N, (E * antiDiagMatrix N ℝ) a j * Eᵀ j b =
        ∑ j : Fin N, E a (Fin.rev j) * E b j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_eq_single (Fin.rev j)]
      · have hsum : (Fin.rev j : ℕ) + (j : ℕ) + 1 = N := by simp [Fin.val_rev]; omega
        rw [antiDiagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h), mul_one]
      · intro k _ hkj
        have hne : (k : ℕ) + (j : ℕ) + 1 ≠ N := by
          intro h; apply hkj; apply Fin.ext; simp [Fin.val_rev]; omega
        rw [antiDiagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ (Fin.rev j)) hj
    rw [Matrix.mul_apply, hlhs, ← ha]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by simp [Fin.revPerm]
  have hdet := congr_arg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hsq : E.det ^ 2 * (antiDiagMatrix N ℝ).det = 1 * (antiDiagMatrix N ℝ).det := by
    linear_combination hdet
  exact mul_right_cancel₀ (det_antiDiagMatrix_ne_zero N ℝ) hsq

/-- Nonvanishing determinant for a matrix whose rows form an anti-diagonal frame. -/
theorem det_ne_zero_of_isAntiDiagFrame {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : IsAntiDiagFrame (antiDiagContBilin N) E) : E.det ≠ 0 := by
  intro h
  have hsq := det_sq_eq_one_of_isAntiDiagFrame hE
  rw [h, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

/-- **Metric-compatibility skew-symmetry**: differentiating an anti-diagonal frame
`e : ℝ → Fin N → V` near `s` satisfying `(e · a)'(s) = ∑ b, Λ a b • e s b` forces
`Λ * antiDiagMatrix N ℝ + antiDiagMatrix N ℝ * Λᵀ = 0`. -/
theorem antiDiagFrame_deriv_skew {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ} {e : ℝ → Fin N → V}
    {Λ : Matrix (Fin N) (Fin N) ℝ} {s : ℝ}
    (hframe : ∀ᶠ r in 𝓝 s, IsAntiDiagFrame B (e r))
    (hderiv : ∀ a : Fin N, HasDerivAt (fun r ↦ e r a) (∑ b : Fin N, Λ a b • e s b) s) :
    Λ * antiDiagMatrix N ℝ + antiDiagMatrix N ℝ * Λᵀ = 0 := by
  have hs := hframe.self_of_nhds
  ext a c
  have hconst : HasDerivAt (fun r ↦ B (e r a) (e r c)) 0 s := by
    refine (hasDerivAt_const s (antiDiagMatrix N ℝ a c)).congr_of_eventuallyEq ?_
    exact hframe.mono fun r hr ↦ hr.apply a c
  have hprod := hasDerivAt_contBilin B (hderiv a) (hderiv c)
  have hzero : B (∑ b : Fin N, Λ a b • e s b) (e s c) +
      B (e s a) (∑ d : Fin N, Λ c d • e s d) = 0 := hprod.unique hconst
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hs.apply] at hzero
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.zero_apply, mul_comm (Λ c _)] using hzero

/-- Equivalent skew-symmetry of `Λ * antiDiagMatrix N ℝ`. -/
theorem transpose_mul_antiDiagMatrix_of_skew {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ * antiDiagMatrix N ℝ + antiDiagMatrix N ℝ * Λᵀ = 0) :
    (Λ * antiDiagMatrix N ℝ)ᵀ = -(Λ * antiDiagMatrix N ℝ) := by
  rw [Matrix.transpose_mul, transpose_antiDiagMatrix]
  exact eq_neg_of_add_eq_zero_right hΛ

/-- Equivalent skew-symmetry of `antiDiagMatrix N ℝ * Λ`. -/
theorem transpose_antiDiagMatrix_mul_of_skew {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ * antiDiagMatrix N ℝ + antiDiagMatrix N ℝ * Λᵀ = 0) :
    (antiDiagMatrix N ℝ * Λ)ᵀ = -(antiDiagMatrix N ℝ * Λ) := by
  have hconj := congr_arg (fun X ↦ antiDiagMatrix N ℝ * X * antiDiagMatrix N ℝ) hΛ
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at hconj
  rw [Matrix.mul_assoc, Matrix.mul_assoc, antiDiagMatrix_mul_self, Matrix.mul_one,
    ← Matrix.mul_assoc (antiDiagMatrix N ℝ) (antiDiagMatrix N ℝ), antiDiagMatrix_mul_self,
    Matrix.one_mul] at hconj
  rw [Matrix.transpose_mul, transpose_antiDiagMatrix]
  exact eq_neg_of_add_eq_zero_right hconj

/-- Standard `N × N` skew-symmetric tridiagonal matrix for null Serret–Frenet frames, with
superdiagonal entries `κ` at `(0, 1)` and `τ i` at `(i + 1, i + 2)` for `i + 2 < N`. -/
def nullFrenetSkewMat {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if (i : ℕ) + 1 = (j : ℕ) then if (i : ℕ) = 0 then κ else τ ((i : ℕ) - 1)
    else if (j : ℕ) + 1 = (i : ℕ) then -(if (j : ℕ) = 0 then κ else τ ((j : ℕ) - 1))
    else 0

/-- Definitional unfolding of `PseudoEuclidean.nullFrenetSkewMat`. -/
theorem nullFrenetSkewMat_def {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) :
    nullFrenetSkewMat (N := N) κ τ = Matrix.of fun i j : Fin N ↦
      if (i : ℕ) + 1 = (j : ℕ) then if (i : ℕ) = 0 then κ else τ ((i : ℕ) - 1)
      else if (j : ℕ) + 1 = (i : ℕ) then -(if (j : ℕ) = 0 then κ else τ ((j : ℕ) - 1))
      else 0 := by rfl

/-- Entry formula for `PseudoEuclidean.nullFrenetSkewMat`. -/
@[simp, grind =]
theorem nullFrenetSkewMat_apply {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) (i j : Fin N) :
    nullFrenetSkewMat κ τ i j =
      if (i : ℕ) + 1 = (j : ℕ) then if (i : ℕ) = 0 then κ else τ ((i : ℕ) - 1)
      else if (j : ℕ) + 1 = (i : ℕ) then -(if (j : ℕ) = 0 then κ else τ ((j : ℕ) - 1))
      else 0 := by rfl

/-- Skew-symmetry `(nullFrenetSkewMat κ τ)ᵀ = -nullFrenetSkewMat κ τ`. -/
@[simp, grind =]
theorem transpose_nullFrenetSkewMat {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) :
    (nullFrenetSkewMat (N := N) κ τ)ᵀ = -nullFrenetSkewMat κ τ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, nullFrenetSkewMat_apply, nullFrenetSkewMat_apply]
  split_ifs <;> first | omega | ring

/-- Standard `N`-dimensional null Serret–Frenet matrix `nullFrenetSkewMat κ τ * antiDiagMatrix N ℝ`.
-/
def nullFrenetMat {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  nullFrenetSkewMat κ τ * antiDiagMatrix N ℝ

/-- Definitional unfolding of `PseudoEuclidean.nullFrenetMat`. -/
theorem nullFrenetMat_def {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) :
    nullFrenetMat (N := N) κ τ = nullFrenetSkewMat κ τ * antiDiagMatrix N ℝ := by rfl

/-- Entry formula `nullFrenetMat κ τ i j = nullFrenetSkewMat κ τ i (Fin.rev j)`. -/
@[simp, grind =]
theorem nullFrenetMat_apply {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) (i j : Fin N) :
    nullFrenetMat κ τ i j = nullFrenetSkewMat κ τ i (Fin.rev j) := by
  rw [nullFrenetMat_def, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · have hsum : (Fin.rev j : ℕ) + (j : ℕ) + 1 = N := by simp [Fin.val_rev]; omega
    rw [antiDiagMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hsum h), mul_one]
  · intro k _ hkj
    have hne : (k : ℕ) + (j : ℕ) + 1 ≠ N := by
      intro h; apply hkj; apply Fin.ext; simp [Fin.val_rev]; omega
    rw [antiDiagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ (Fin.rev j)) hj

/-- Metric compatibility `Λ * g + g * Λᵀ = 0` for `nullFrenetMat κ τ`. -/
theorem nullFrenetMat_metric_compat {N : ℕ} (κ : ℝ) (τ : ℕ → ℝ) :
    nullFrenetMat κ τ * antiDiagMatrix N ℝ +
      antiDiagMatrix N ℝ * (nullFrenetMat (N := N) κ τ)ᵀ = 0 := by
  rw [nullFrenetMat_def, Matrix.mul_assoc, antiDiagMatrix_mul_self, Matrix.mul_one,
    Matrix.transpose_mul, transpose_antiDiagMatrix, transpose_nullFrenetSkewMat,
    ← Matrix.mul_assoc, antiDiagMatrix_mul_self, Matrix.one_mul, add_neg_cancel]

/-- Explicit `3 × 3` null Serret–Frenet matrix `![![0, κ, 0], ![τ 0, 0, -κ], ![0, -τ 0, 0]]`. -/
theorem nullFrenetMat_three (κ : ℝ) (τ : ℕ → ℝ) :
    nullFrenetMat (N := 3) κ τ =
      Matrix.of ![![0, κ, 0], ![τ 0, 0, -κ], ![0, -τ 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]

private lemma sum_nullFrenetMat_eq_sum_rev {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (κ : ℝ) (τ : ℕ → ℝ) (e : Fin N → W) (a : Fin N) :
    ∑ b : Fin N, nullFrenetMat κ τ a b • e b =
      ∑ c : Fin N, nullFrenetSkewMat κ τ a c • e (Fin.rev c) := by
  simp only [nullFrenetMat_apply]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun c ↦ by simp

/-- General-`N` first row (`a = 0`) of the null Serret–Frenet expansion: `e₀' = κ • e_{N - 2}`. -/
theorem nullFrenetMat_row_zero {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W] (hN : 2 ≤ N)
    (κ : ℝ) (τ : ℕ → ℝ) (e : Fin N → W) :
    ∑ b : Fin N, nullFrenetMat κ τ ⟨0, by omega⟩ b • e b = κ • e ⟨N - 2, by omega⟩ := by
  rw [sum_nullFrenetMat_eq_sum_rev, Finset.sum_eq_single ⟨1, by omega⟩]
  · have hr : Fin.rev (⟨1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := by
      ext; simp [Fin.val_rev]
    simp [nullFrenetSkewMat_apply, hr]
  · intro c _ hne
    have h1 : ¬ ((0 : ℕ) + 1 = (c : ℕ)) := fun h ↦ hne (Fin.ext (by dsimp; omega))
    have h2 : ¬ ((c : ℕ) + 1 = (0 : ℕ)) := by omega
    rw [nullFrenetSkewMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- General-`N` second row (`a = 1`) of the null Serret–Frenet expansion:
`e₁' = τ 0 • e_{N - 3} - κ • e_{N - 1}`. -/
theorem nullFrenetMat_row_one {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W] (hN : 3 ≤ N)
    (κ : ℝ) (τ : ℕ → ℝ) (e : Fin N → W) :
    ∑ b : Fin N, nullFrenetMat κ τ ⟨1, by omega⟩ b • e b =
      τ 0 • e ⟨N - 3, by omega⟩ - κ • e ⟨N - 1, by omega⟩ := by
  rw [sum_nullFrenetMat_eq_sum_rev]
  have hsum : ∀ c : Fin N,
      nullFrenetSkewMat κ τ ⟨1, by omega⟩ c • e (Fin.rev c) =
        (if c = ⟨2, by omega⟩ then τ 0 • e ⟨N - 3, by omega⟩ else 0) +
        (if c = ⟨0, by omega⟩ then -(κ • e ⟨N - 1, by omega⟩) else 0) := by
    intro c
    by_cases h2 : c = ⟨2, by omega⟩
    · subst h2
      have hr : Fin.rev (⟨2, by omega⟩ : Fin N) = ⟨N - 3, by omega⟩ := by
        ext; simp [Fin.val_rev]
      simp [nullFrenetSkewMat_apply, hr]
    · by_cases h0 : c = ⟨0, by omega⟩
      · subst h0
        have hr : Fin.rev (⟨0, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := by
          ext; simp [Fin.val_rev]
        simp [nullFrenetSkewMat_apply, hr]
      · have h12 : ¬ ((1 : ℕ) + 1 = (c : ℕ)) := fun h ↦ h2 (Fin.ext (by dsimp; omega))
        have h21 : ¬ ((c : ℕ) + 1 = (1 : ℕ)) := fun h ↦ h0 (Fin.ext (by dsimp; omega))
        rw [nullFrenetSkewMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h12),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h21), zero_smul,
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h0), add_zero]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (sub_eq_add_neg _ _).symm

/-- General-`N` interior row (`2 ≤ a`, `a + 2 ≤ N`) of the null Serret–Frenet expansion:
`e_a' = τ (a - 1) • e_{N - a - 2} - τ (a - 2) • e_{N - a}`. -/
theorem nullFrenetMat_row_mid {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W] {a : ℕ}
    (ha2 : 2 ≤ a) (haN : a + 2 ≤ N) (κ : ℝ) (τ : ℕ → ℝ) (e : Fin N → W) :
    ∑ b : Fin N, nullFrenetMat κ τ ⟨a, by omega⟩ b • e b =
      τ (a - 1) • e ⟨N - a - 2, by omega⟩ - τ (a - 2) • e ⟨N - a, by omega⟩ := by
  rw [sum_nullFrenetMat_eq_sum_rev]
  have hsum : ∀ c : Fin N,
      nullFrenetSkewMat κ τ ⟨a, by omega⟩ c • e (Fin.rev c) =
        (if c = ⟨a + 1, by omega⟩ then τ (a - 1) • e ⟨N - a - 2, by omega⟩ else 0) +
        (if c = ⟨a - 1, by omega⟩ then -(τ (a - 2) • e ⟨N - a, by omega⟩) else 0) := by
    intro c
    by_cases hp : c = ⟨a + 1, by omega⟩
    · subst hp
      have hr : Fin.rev (⟨a + 1, by omega⟩ : Fin N) = ⟨N - a - 2, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hne : (⟨a + 1, by omega⟩ : Fin N) ≠ ⟨a - 1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have ha0 : a ≠ 0 := by omega
      simp [nullFrenetSkewMat_apply, hr, hne, ha0]
    · by_cases hm : c = ⟨a - 1, by omega⟩
      · subst hm
        have hr : Fin.rev (⟨a - 1, by omega⟩ : Fin N) = ⟨N - a, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        have h1 : ¬ (a + 1 = a - 1) := by omega
        have h2 : a - 1 + 1 = a := by omega
        have h3 : a - 1 ≠ 0 := by omega
        have h4 : a - 1 - 1 = a - 2 := by omega
        simp [nullFrenetSkewMat_apply, hr, hp, h1, h2, h3, h4]
      · have hc1 : ¬ (a + 1 = (c : ℕ)) := fun h ↦ hp (Fin.ext h.symm)
        have hc2 : ¬ ((c : ℕ) + 1 = a) := fun h ↦ hm (Fin.ext (by dsimp; omega))
        rw [nullFrenetSkewMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hc1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc2), zero_smul,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (sub_eq_add_neg _ _).symm

/-- General-`N` last row (`a = N - 1`, `N ≥ 3`) of the null Serret–Frenet expansion:
`e_{N - 1}' = -(τ (N - 3) • e₁)`. -/
theorem nullFrenetMat_row_last {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W] (hN : 3 ≤ N)
    (κ : ℝ) (τ : ℕ → ℝ) (e : Fin N → W) :
    ∑ b : Fin N, nullFrenetMat κ τ ⟨N - 1, by omega⟩ b • e b =
      -(τ (N - 3) • e ⟨1, by omega⟩) := by
  rw [sum_nullFrenetMat_eq_sum_rev, Finset.sum_eq_single ⟨N - 2, by omega⟩]
  · have hr : Fin.rev (⟨N - 2, by omega⟩ : Fin N) = ⟨1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have h1 : N - 1 + 1 ≠ N - 2 := by omega
    have h2 : N - 2 + 1 = N - 1 := by omega
    have h3 : N - 2 ≠ 0 := by omega
    have h4 : N - 2 - 1 = N - 3 := by omega
    simp [nullFrenetSkewMat_apply, h1, h2, h3, h4, hr]
  · intro c _ hne
    have hc : (c : ℕ) ≠ N - 2 := fun h ↦ hne (Fin.ext h)
    have hsup : ¬ (N - 1 + 1 = (c : ℕ)) := by omega
    have hsub : ¬ ((c : ℕ) + 1 = N - 1) := fun h ↦ hc (by omega)
    rw [nullFrenetSkewMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hsup),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hsub), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Alternative zero-curvature formulation `∂_t Λ - ∂_s M = M * Λ - Λ * M`. -/
theorem isZeroCurvatureAt_iff_entrywiseDeriv_sub {N : ℕ}
    (Λ M : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    Matrix.IsZeroCurvatureAt Λ M s t ↔
      (∀ i j, DifferentiableAt ℝ (fun r ↦ Λ s r i j) t) ∧
      (∀ i j, DifferentiableAt ℝ (fun y ↦ M y t i j) s) ∧
      Matrix.entrywiseDeriv (fun r ↦ Λ s r) t - Matrix.entrywiseDeriv (fun y ↦ M y t) s =
        M s t * Λ s t - Λ s t * M s t := by
  rw [Matrix.isZeroCurvatureAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.adCommutator_apply]
  constructor <;> intro h <;> ext i j <;> have hij := congr_fun (congr_fun h i) j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢ <;> linear_combination hij

private lemma mixed_deriv_comm_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f fs ft : ℝ → ℝ → F) {s t : ℝ} {fst fts : F}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (s, t))
    (hfs : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun y ↦ f y p.2) (fs p.1 p.2) p.1)
    (hft : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), HasDerivAt (fun r ↦ f p.1 r) (ft p.1 p.2) p.2)
    (hfst : HasDerivAt (fun r ↦ fs s r) fst t)
    (hfts : HasDerivAt (fun y ↦ ft y t) fts s) : fst = fts := by
  let u : ℝ × ℝ → F := Function.uncurry f
  have hsymm : fderiv ℝ (fderiv ℝ u) (s, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hu_diff : ∀ᶠ p in 𝓝 (s, t), DifferentiableAt ℝ u p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hdfs : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), fderiv ℝ u p (1, 0) = fs p.1 p.2 := by
    filter_upwards [hu_diff, hfs] with p hp hps
    have hcurve : HasDerivAt (fun y ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.1 hcurve
    exact hcomp.unique hps
  have hdft : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), fderiv ℝ u p (0, 1) = ft p.1 p.2 := by
    filter_upwards [hu_diff, hft] with p hp hpt
    have hcurve : HasDerivAt (fun r ↦ (p.1, r)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.2 hcurve
    exact hcomp.unique hpt
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ u) (s, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_tend : Filter.Tendsto (fun r : ℝ ↦ (s, r)) (𝓝 t) (𝓝 (s, t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hs_tend : Filter.Tendsto (fun y : ℝ ↦ (y, t)) (𝓝 s) (𝓝 (s, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hd_st : HasDerivAt (fun r ↦ fderiv ℝ u (s, r) (1, 0))
      (fderiv ℝ (fderiv ℝ u) (s, t) (0, 1) (1, 0)) t := by
    have hcurve : HasDerivAt (fun r ↦ (s, r)) (0, 1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    exact ((ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (s, t)
      hdf_diff.hasFDerivAt).comp_hasDerivAt t hcurve
  have hd_ts : HasDerivAt (fun y ↦ fderiv ℝ u (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1)) s := by
    have hcurve : HasDerivAt (fun y ↦ (y, t)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    exact ((ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (s, t)
      hdf_diff.hasFDerivAt).comp_hasDerivAt s hcurve
  have hfst_eq : fderiv ℝ (fderiv ℝ u) (s, t) (0, 1) (1, 0) = fst :=
    (hd_st.congr_of_eventuallyEq ((ht_tend.eventually hdfs).mono fun _ h ↦ h.symm)).unique hfst
  have hfts_eq : fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1) = fts :=
    (hd_ts.congr_of_eventuallyEq ((hs_tend.eventually hdft).mono fun _ h ↦ h.symm)).unique hfts
  exact hfst_eq.symm.trans (hsymm.trans hfts_eq)

/-- **Zero-curvature compatibility theorem for anti-diagonal moving frames in `(V, B)`**: if
`e : ℝ → ℝ → Fin N → V` is `C^2` near `(s, t)`, forms an `IsAntiDiagFrame B (e p.1 p.2)` near
`(s, t)`, and satisfies `∂_s e = Λ e` and `∂_t e = M e` near `(s, t)`, then
`Matrix.IsZeroCurvatureAt Λ M s t`. -/
theorem isZeroCurvatureAt_of_antiDiagFrame {N : ℕ} {B : V →L[ℝ] V →L[ℝ] ℝ}
    {e : ℝ → ℝ → Fin N → V} {Λ M : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ} {s t : ℝ}
    (he : ContDiffAt ℝ 2 (Function.uncurry e) (s, t))
    (hframe : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), IsAntiDiagFrame B (e p.1 p.2))
    (hes : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      ∀ a : Fin N, HasDerivAt (fun y ↦ e y p.2 a) (∑ b : Fin N, Λ p.1 p.2 a b • e p.1 p.2 b) p.1)
    (het : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      ∀ a : Fin N, HasDerivAt (fun r ↦ e p.1 r a) (∑ b : Fin N, M p.1 p.2 a b • e p.1 p.2 b) p.2) :
    Matrix.IsZeroCurvatureAt Λ M s t := by
  have he_a : ∀ a : Fin N, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ e p.1 p.2 a) (s, t) :=
    fun a ↦ contDiffAt_pi.mp he a
  have hdiff_ea : ∀ a : Fin N, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ e p.1 p.2 a) (s, t) :=
    fun a ↦ (he_a a).differentiableAt (by simp)
  have he_ev : ∀ a : Fin N, ∀ᶠ p in 𝓝 (s, t),
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ e q.1 q.2 a) p :=
    fun a ↦ ((he_a a).eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have extract_coeff (a b : Fin N) (v : ℝ × ℝ) (F : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ)
      (hF : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
        fderiv ℝ (fun q : ℝ × ℝ ↦ e q.1 q.2 a) p v =
          ∑ c : Fin N, F p.1 p.2 a c • e p.1 p.2 c) :
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2 a b) (s, t) := by
    have heq : (fun p : ℝ × ℝ ↦ F p.1 p.2 a b) =ᶠ[𝓝 (s, t)]
        fun p ↦ B (fderiv ℝ (fun q : ℝ × ℝ ↦ e q.1 q.2 a) p v) (e p.1 p.2 (Fin.rev b)) := by
      filter_upwards [hframe, hF] with p hp hFp
      rw [hFp, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single b]
      · rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp.apply_rev, mul_one]
      · intro c _ hcb
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp.apply]
        have hne : (c : ℕ) + (Fin.rev b : ℕ) + 1 ≠ N := by
          intro h; apply hcb; apply Fin.ext; simp [Fin.val_rev] at h; omega
        rw [antiDiagMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hfd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ e q.1 q.2 a) p v)
        (s, t) :=
      ((ContinuousLinearMap.apply ℝ V v).differentiableAt).comp (s, t)
        (((he_a a).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hB : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ B (fderiv ℝ (fun q : ℝ × ℝ ↦ e q.1 q.2 a) p v) (e p.1 p.2 (Fin.rev b)))
        (s, t) :=
      (B.differentiableAt.comp (s, t) hfd).clm_apply (hdiff_ea (Fin.rev b))
    exact hB.congr_of_eventuallyEq heq
  have hΛ_diff : ∀ a b : Fin N, DifferentiableAt ℝ (fun r ↦ Λ s r a b) t := fun a b ↦ by
    have hF : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
        fderiv ℝ (fun q : ℝ × ℝ ↦ e q.1 q.2 a) p (1, 0) =
          ∑ c : Fin N, Λ p.1 p.2 a c • e p.1 p.2 c := by
      filter_upwards [he_ev a, hes] with p hp hps
      have hcurve : HasDerivAt (fun y ↦ (y, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.1 hcurve
      exact hcomp.unique (hps a)
    exact (extract_coeff a b (1, 0) Λ hF).comp t
      ((differentiableAt_const s).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have hM_diff : ∀ a b : Fin N, DifferentiableAt ℝ (fun y ↦ M y t a b) s := fun a b ↦ by
    have hF : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
        fderiv ℝ (fun q : ℝ × ℝ ↦ e q.1 q.2 a) p (0, 1) =
          ∑ c : Fin N, M p.1 p.2 a c • e p.1 p.2 c := by
      filter_upwards [he_ev a, het] with p hp hpt
      have hcurve : HasDerivAt (fun r ↦ (p.1, r)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.2 hcurve
      exact hcomp.unique (hpt a)
    exact (extract_coeff a b (0, 1) M hF).comp s
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const t))
  refine Matrix.isZeroCurvatureAt_iff.mpr ⟨hΛ_diff, hM_diff, ?_⟩
  ext a c
  have hfst : HasDerivAt (fun r ↦ ∑ b : Fin N, Λ s r a b • e s r b)
      (∑ b : Fin N, (deriv (fun r ↦ Λ s r a b) t • e s t b +
        Λ s t a b • (∑ d : Fin N, M s t b d • e s t d))) t := by
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    exact ((hΛ_diff a b).hasDerivAt.fun_smul (het.self_of_nhds b)).congr_deriv (add_comm _ _)
  have hfts : HasDerivAt (fun y ↦ ∑ b : Fin N, M y t a b • e y t b)
      (∑ b : Fin N, (deriv (fun y ↦ M y t a b) s • e s t b +
        M s t a b • (∑ d : Fin N, Λ s t b d • e s t d))) s := by
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    exact ((hM_diff a b).hasDerivAt.fun_smul (hes.self_of_nhds b)).congr_deriv (add_comm _ _)
  have hcomm := mixed_deriv_comm_of_contDiffAt (fun y r ↦ e y r a)
    (fun y r ↦ ∑ b : Fin N, Λ y r a b • e y r b)
    (fun y r ↦ ∑ b : Fin N, M y r a b • e y r b) (he_a a)
    (hes.mono fun p hp ↦ hp a) (het.mono fun p hp ↦ hp a) hfst hfts
  have hlin : ∑ d : Fin N, (Matrix.entrywiseDeriv (fun r ↦ Λ s r) t a d +
      Matrix.adCommutator (Λ s t) (M s t) a d -
      Matrix.entrywiseDeriv (fun y ↦ M y t) s a d) • e s t d = 0 := by
    simp only [Matrix.entrywiseDeriv_apply, Matrix.adCommutator_apply, Matrix.sub_apply,
      Matrix.mul_apply, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_smul]
    have h1 : (∑ x : Fin N, ∑ d : Fin N, (Λ s t a d * M s t d x) • e s t x) =
        ∑ d : Fin N, ∑ x : Fin N, Λ s t a d • (M s t d x • e s t x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_smul]
    have h2 : (∑ x : Fin N, ∑ d : Fin N, (M s t a d * Λ s t d x) • e s t x) =
        ∑ d : Fin N, ∑ x : Fin N, M s t a d • (Λ s t d x • e s t x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_smul]
    simp only [Finset.sum_add_distrib, Finset.smul_sum] at hcomm
    rw [h1, h2, sub_eq_zero]
    calc
      (∑ d : Fin N, deriv (fun r ↦ Λ s r a d) t • e s t d +
          (∑ d : Fin N, ∑ x : Fin N, Λ s t a d • (M s t d x • e s t x) -
            ∑ d : Fin N, ∑ x : Fin N, M s t a d • (Λ s t d x • e s t x)))
        = (∑ d : Fin N, deriv (fun r ↦ Λ s r a d) t • e s t d +
            ∑ d : Fin N, ∑ x : Fin N, Λ s t a d • (M s t d x • e s t x)) -
            ∑ d : Fin N, ∑ x : Fin N, M s t a d • (Λ s t d x • e s t x) := by abel
      _ = (∑ b : Fin N, deriv (fun y ↦ M y t a b) s • e s t b +
            ∑ b : Fin N, ∑ d : Fin N, M s t a b • (Λ s t b d • e s t d)) -
            ∑ d : Fin N, ∑ x : Fin N, M s t a d • (Λ s t d x • e s t x) := by rw [hcomm]
      _ = ∑ d : Fin N, deriv (fun y ↦ M y t a d) s • e s t d := by abel
  have hcoeff := (Fintype.linearIndependent_iff.mp hframe.self_of_nhds.linearIndependent) _ hlin c
  simpa [Matrix.add_apply] using sub_eq_zero.mp hcoeff

/-- Matrix-row specialization of zero-curvature compatibility via
`Matrix.isZeroCurvatureAt_of_fundamentalMatrix_det_ne_zero`. -/
theorem isZeroCurvatureAt_of_antiDiagFrame_matrix {N : ℕ}
    {E Λ M : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ} {s t : ℝ}
    (hE : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ 2 (Function.uncurry E) (s, t))
    (hframe : IsAntiDiagFrame (antiDiagContBilin N) (E s t))
    (hE_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      Matrix.HasEntryDerivAt (fun y ↦ E y p.2) (Λ p.1 p.2 * E p.1 p.2) p.1 ∧
      Matrix.HasEntryDerivAt (fun r ↦ E p.1 r) (M p.1 p.2 * E p.1 p.2) p.2)
    (hΛ : ∀ i j, DifferentiableAt ℝ (fun r ↦ Λ s r i j) t)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y t i j) s) :
    Matrix.IsZeroCurvatureAt Λ M s t :=
  Matrix.isZeroCurvatureAt_of_fundamentalMatrix_det_ne_zero hE
    (det_ne_zero_of_isAntiDiagFrame hframe) hE_deriv hΛ hM

end MovingFrames

/-! ### 3. Three-Dimensional Null Cross Product and Darboux Frame Rules -/

section NullCross3

/-- Three-dimensional null cross product adapted to `antiDiagInner 3`:
`![u 0 * v 1 - u 1 * v 0, -(u 0 * v 2 - u 2 * v 0), u 1 * v 2 - u 2 * v 1]`. -/
def nullCross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0 * v 1 - u 1 * v 0, -(u 0 * v 2 - u 2 * v 0), u 1 * v 2 - u 2 * v 1]

/-- Definitional unfolding of `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_def (u v : Fin 3 → ℝ) : nullCross3 u v =
    ![u 0 * v 1 - u 1 * v 0, -(u 0 * v 2 - u 2 * v 0), u 1 * v 2 - u 2 * v 1] := by rfl

/-- Coordinate `0` of `PseudoEuclidean.nullCross3`. -/
@[simp, grind =]
theorem nullCross3_apply_zero (u v : Fin 3 → ℝ) :
    nullCross3 u v 0 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Coordinate `1` of `PseudoEuclidean.nullCross3`. -/
@[simp, grind =]
theorem nullCross3_apply_one (u v : Fin 3 → ℝ) :
    nullCross3 u v 1 = -(u 0 * v 2 - u 2 * v 0) := by rfl

/-- Coordinate `2` of `PseudoEuclidean.nullCross3`. -/
@[simp, grind =]
theorem nullCross3_apply_two (u v : Fin 3 → ℝ) :
    nullCross3 u v 2 = u 1 * v 2 - u 2 * v 1 := by rfl

/-- Antisymmetry `nullCross3 u v = -nullCross3 v u`. -/
theorem nullCross3_antisymm (u v : Fin 3 → ℝ) : nullCross3 u v = -nullCross3 v u := by
  ext i; fin_cases i <;> simp <;> ring

/-- Alternating vanishing `nullCross3 u u = 0`. -/
@[simp, grind =]
theorem nullCross3_self (u : Fin 3 → ℝ) : nullCross3 u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Left zero vanishing of `PseudoEuclidean.nullCross3`. -/
@[simp, grind =]
theorem nullCross3_zero_left (v : Fin 3 → ℝ) : nullCross3 0 v = 0 := by
  ext i; fin_cases i <;> simp

/-- Right zero vanishing of `PseudoEuclidean.nullCross3`. -/
@[simp, grind =]
theorem nullCross3_zero_right (u : Fin 3 → ℝ) : nullCross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Bundled `ℝ`-bilinear map realizing `PseudoEuclidean.nullCross3`. -/
def nullCross3Bilin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ nullCross3
    (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring)

/-- Evaluation formula for `PseudoEuclidean.nullCross3Bilin`. -/
@[simp, grind =]
theorem nullCross3Bilin_apply (u v : Fin 3 → ℝ) : nullCross3Bilin u v = nullCross3 u v := by rfl

/-- Left additivity of `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    nullCross3 (u₁ + u₂) v = nullCross3 u₁ v + nullCross3 u₂ v := by
  exact nullCross3Bilin.map_add₂ u₁ u₂ v

/-- Right additivity of `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    nullCross3 u (v₁ + v₂) = nullCross3 u v₁ + nullCross3 u v₂ := by
  exact map_add (nullCross3Bilin u) v₁ v₂

/-- Left scalar homogeneity of `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    nullCross3 (c • u) v = c • nullCross3 u v := by
  exact nullCross3Bilin.map_smul₂ c u v

/-- Right scalar homogeneity of `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    nullCross3 u (c • v) = c • nullCross3 u v := by
  exact map_smul (nullCross3Bilin u) c v

/-- Left negation compatibility of `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_neg_left (u v : Fin 3 → ℝ) :
    nullCross3 (-u) v = -nullCross3 u v := by
  exact nullCross3Bilin.map_neg₂ u v

/-- Right negation compatibility of `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_neg_right (u v : Fin 3 → ℝ) :
    nullCross3 u (-v) = -nullCross3 u v := by
  exact map_neg (nullCross3Bilin u) v

/-- Product rule for differentiating `nullCross3 (u s) (v s)` along curves in `Fin 3 → ℝ`. -/
theorem hasDerivAt_nullCross3 {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ nullCross3 (u s) (v s)) (nullCross3 u' (v t) + nullCross3 (u t) v') t := by
  have hu_c : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) t := hasDerivAt_pi.mp hu
  have hv_c : ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i) (v' i) t := hasDerivAt_pi.mp hv
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, nullCross3_apply_zero]
    exact (((hu_c 0).mul (hv_c 1)).sub ((hu_c 1).mul (hv_c 0))).congr_deriv (by ring)
  · simp only [Fin.mk_one, Pi.add_apply, nullCross3_apply_one]
    exact (((hu_c 0).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 0))).fun_neg.congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, Pi.add_apply, nullCross3_apply_two]
    exact (((hu_c 1).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 1))).congr_deriv (by ring)

/-- Mixed product determinant identity `antiDiagInner 3 (nullCross3 u v) w = det ![u, v, w]`. -/
theorem antiDiagInner_nullCross3_eq_det (u v w : Fin 3 → ℝ) :
    antiDiagInner 3 (nullCross3 u v) w = Matrix.det ![u, v, w] := by
  rw [antiDiagInner_three, Matrix.det_fin_three (![u, v, w] : Matrix (Fin 3) (Fin 3) ℝ)]
  simp [nullCross3_apply_zero, nullCross3_apply_one, nullCross3_apply_two]; ring

/-- Left orthogonality `antiDiagInner 3 (nullCross3 u v) u = 0`. -/
theorem antiDiagInner_nullCross3_left (u v : Fin 3 → ℝ) :
    antiDiagInner 3 (nullCross3 u v) u = 0 := by
  rw [antiDiagInner_nullCross3_eq_det, Matrix.det_fin_three (![u, v, u] : Matrix (Fin 3) (Fin 3) ℝ)]
  simp; ring

/-- Right orthogonality `antiDiagInner 3 (nullCross3 u v) v = 0`. -/
theorem antiDiagInner_nullCross3_right (u v : Fin 3 → ℝ) :
    antiDiagInner 3 (nullCross3 u v) v = 0 := by
  rw [antiDiagInner_nullCross3_eq_det, Matrix.det_fin_three (![u, v, v] : Matrix (Fin 3) (Fin 3) ℝ)]
  simp; ring

/-- Double null cross product identity
`nullCross3 (nullCross3 u v) w = antiDiagInner 3 v w • u - antiDiagInner 3 u w • v`. -/
theorem nullCross3_nullCross3_left (u v w : Fin 3 → ℝ) :
    nullCross3 (nullCross3 u v) w =
      antiDiagInner 3 v w • u - antiDiagInner 3 u w • v := by
  rw [antiDiagInner_three, antiDiagInner_three]
  ext i
  fin_cases i <;> simp <;> ring

/-- Jacobi identity for `PseudoEuclidean.nullCross3`. -/
theorem nullCross3_jacobi (u v w : Fin 3 → ℝ) :
    nullCross3 (nullCross3 u v) w + nullCross3 (nullCross3 v w) u +
      nullCross3 (nullCross3 w u) v = 0 := by
  simp only [nullCross3_nullCross3_left, antiDiagInner_comm 3 v w, antiDiagInner_comm 3 w u,
    antiDiagInner_comm 3 u v]
  module

/-- Lagrange identity for `PseudoEuclidean.nullCross3`:
`antiDiagInner 3 (nullCross3 u v) (nullCross3 u v) =
  (antiDiagInner 3 u v) ^ 2 - antiDiagInner 3 u u * antiDiagInner 3 v v`. -/
theorem antiDiagInner_nullCross3_self (u v : Fin 3 → ℝ) :
    antiDiagInner 3 (nullCross3 u v) (nullCross3 u v) =
      (antiDiagInner 3 u v) ^ 2 - antiDiagInner 3 u u * antiDiagInner 3 v v := by
  simp only [antiDiagInner_three, nullCross3_apply_zero, nullCross3_apply_one,
    nullCross3_apply_two]
  ring

private lemma eq_of_antiDiagInner_frame {t n b x y : Fin 3 → ℝ}
    (hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b])
    (ht : antiDiagInner 3 x t = antiDiagInner 3 y t)
    (hn : antiDiagInner 3 x n = antiDiagInner 3 y n)
    (hb : antiDiagInner 3 x b = antiDiagInner 3 y b) : x = y := by
  have hspan : Submodule.span ℝ (Set.range ![t, n, b]) = ⊤ :=
    hf.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  refine sub_eq_zero.mp (eq_zero_of_forall_antiDiagInner 3 fun w ↦ ?_)
  have hw : w ∈ Submodule.span ℝ (Set.range ![t, n, b]) := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · change antiDiagInner 3 (x - y) t = 0
      rw [antiDiagInner_sub_left, sub_eq_zero]
      exact ht
    · change antiDiagInner 3 (x - y) n = 0
      rw [antiDiagInner_sub_left, sub_eq_zero]
      exact hn
    · change antiDiagInner 3 (x - y) b = 0
      rw [antiDiagInner_sub_left, sub_eq_zero]
      exact hb
  · intro u₁ u₂ _ _ h₁ h₂
    rw [antiDiagInner_comm, antiDiagInner_add_left, antiDiagInner_comm 3 u₁,
      antiDiagInner_comm 3 u₂, h₁, h₂, add_zero]
  · intro c u _ hu
    rw [antiDiagInner_smul_right, hu, mul_zero]

/-- Universal Darboux cross-product rule `t × n = t` for any positively oriented anti-diagonal
frame `![t, n, b]`. -/
theorem nullCross3_darboux_t_n {t n b : Fin 3 → ℝ}
    (hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b])
    (hdet : Matrix.det ![t, n, b] = 1) : nullCross3 t n = t := by
  refine eq_of_antiDiagInner_frame hf ?_ ?_ ?_
  · have h00 : antiDiagInner 3 t t = 0 := by
      rw [antiDiagInner_def]; exact (hf 0 0).trans (by simp)
    rw [antiDiagInner_nullCross3_left, h00]
  · have h01 : antiDiagInner 3 t n = 0 := by
      rw [antiDiagInner_def]; exact (hf 0 1).trans (by simp)
    rw [antiDiagInner_nullCross3_right, h01]
  · have h02 : antiDiagInner 3 t b = 1 := by
      rw [antiDiagInner_def]; exact (hf 0 2).trans (by simp)
    rw [antiDiagInner_nullCross3_eq_det, hdet, h02]

/-- Universal Darboux cross-product rule `t × b = -n` for any positively oriented anti-diagonal
frame `![t, n, b]`. -/
theorem nullCross3_darboux_t_b {t n b : Fin 3 → ℝ}
    (hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b])
    (hdet : Matrix.det ![t, n, b] = 1) : nullCross3 t b = -n := by
  refine eq_of_antiDiagInner_frame hf ?_ ?_ ?_
  · have h10 : antiDiagInner 3 n t = 0 := by
      rw [antiDiagInner_def]; exact (hf 1 0).trans (by simp)
    rw [antiDiagInner_nullCross3_left, antiDiagInner_def, map_neg, neg_apply,
      ← antiDiagInner_def, h10, neg_zero]
  · have h11 : antiDiagInner 3 n n = 1 := by
      rw [antiDiagInner_def]; exact (hf 1 1).trans (by simp)
    have hdet' := hdet
    rw [Matrix.det_fin_three (![t, n, b] : _)] at hdet'
    rw [antiDiagInner_nullCross3_eq_det, Matrix.det_fin_three (![t, b, n] : _),
      antiDiagInner_def, map_neg, neg_apply, ← antiDiagInner_def, h11]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hdet' ⊢
    linear_combination -hdet'
  · have h12 : antiDiagInner 3 n b = 0 := by
      rw [antiDiagInner_def]; exact (hf 1 2).trans (by simp)
    rw [antiDiagInner_nullCross3_right, antiDiagInner_def, map_neg, neg_apply,
      ← antiDiagInner_def, h12, neg_zero]

/-- Universal Darboux cross-product rule `n × b = b` for any positively oriented anti-diagonal
frame `![t, n, b]`. -/
theorem nullCross3_darboux_n_b {t n b : Fin 3 → ℝ}
    (hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b])
    (hdet : Matrix.det ![t, n, b] = 1) : nullCross3 n b = b := by
  refine eq_of_antiDiagInner_frame hf ?_ ?_ ?_
  · have h20 : antiDiagInner 3 b t = 1 := by
      rw [antiDiagInner_def]; exact (hf 2 0).trans (by simp)
    have hdet' := hdet
    rw [Matrix.det_fin_three (![t, n, b] : _)] at hdet'
    rw [antiDiagInner_nullCross3_eq_det, Matrix.det_fin_three (![n, b, t] : _), h20]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hdet' ⊢
    linear_combination hdet'
  · have h21 : antiDiagInner 3 b n = 0 := by
      rw [antiDiagInner_def]; exact (hf 2 1).trans (by simp)
    rw [antiDiagInner_nullCross3_left, h21]
  · have h22 : antiDiagInner 3 b b = 0 := by
      rw [antiDiagInner_def]; exact (hf 2 2).trans (by simp)
    rw [antiDiagInner_nullCross3_right, h22]

/-- Universal Darboux cross-product rule `n × t = -t` for any positively oriented anti-diagonal
frame `![t, n, b]`. -/
theorem nullCross3_darboux_n_t {t n b : Fin 3 → ℝ}
    (hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b])
    (hdet : Matrix.det ![t, n, b] = 1) : nullCross3 n t = -t := by
  rw [nullCross3_antisymm, nullCross3_darboux_t_n hf hdet]

/-- Universal Darboux cross-product rule `b × t = n` for any positively oriented anti-diagonal
frame `![t, n, b]`. -/
theorem nullCross3_darboux_b_t {t n b : Fin 3 → ℝ}
    (hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b])
    (hdet : Matrix.det ![t, n, b] = 1) : nullCross3 b t = n := by
  rw [nullCross3_antisymm, nullCross3_darboux_t_b hf hdet, neg_neg]

/-- Universal Darboux cross-product rule `b × n = -b` for any positively oriented anti-diagonal
frame `![t, n, b]`. -/
theorem nullCross3_darboux_b_n {t n b : Fin 3 → ℝ}
    (hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b])
    (hdet : Matrix.det ![t, n, b] = 1) : nullCross3 b n = -b := by
  rw [nullCross3_antisymm, nullCross3_darboux_n_b hf hdet]

end NullCross3

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive null-helix witness in `M_3`: an explicit `C^∞` null curve `γ` with `det = 1`
anti-diagonal Darboux frame `(t, n, b)` solving the `3D` null Serret–Frenet equations with
nonzero curvature `κ = 1` and torsion `τ = -1 / 2`. -/
theorem exists_nullHelix_antiDiagFrame_frenet :
    ∃ (γ : ℝ → Fin 3 → ℝ) (e : ℝ → Fin 3 → Fin 3 → ℝ),
      (∀ s, IsNullCurveAt (antiDiagContBilin 3) γ s) ∧
      (∀ s, IsAntiDiagFrame (antiDiagContBilin 3) (e s)) ∧
      (∀ s, Matrix.det (e s) = 1) ∧
      (∀ s a, HasDerivAt (fun r ↦ e r a)
        (∑ c : Fin 3, nullFrenetMat (N := 3) 1 (fun _ ↦ (-1 / 2 : ℝ)) a c • e s c) s) := by
  let γ : ℝ → Fin 3 → ℝ :=
    fun s ↦ antiDiag3IsoLorentz.symm ![Real.sin s, Real.cos s, s]
  let t : ℝ → Fin 3 → ℝ :=
    fun s ↦ antiDiag3IsoLorentz.symm ![Real.cos s, -Real.sin s, 1]
  let n : ℝ → Fin 3 → ℝ :=
    fun s ↦ antiDiag3IsoLorentz.symm ![-Real.sin s, -Real.cos s, 0]
  let b : ℝ → Fin 3 → ℝ :=
    fun s ↦ antiDiag3IsoLorentz.symm ![1 / 2 * Real.cos s, -(1 / 2) * Real.sin s, -1 / 2]
  let e : ℝ → Fin 3 → Fin 3 → ℝ := fun s ↦ ![t s, n s, b s]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hγ_deriv : ∀ s, HasDerivAt γ (t s) s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [γ, t] using (((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).div_const
        (Real.sqrt 2)).congr_deriv (by ring)
    · simpa [γ, t] using (Real.hasDerivAt_cos s).congr_deriv (by ring)
    · simpa [γ, t] using (((Real.hasDerivAt_sin s).add (hasDerivAt_id s)).div_const
        (Real.sqrt 2)).congr_deriv (by ring)
  refine ⟨γ, e, ?_, ?_, ?_, ?_⟩
  · intro s
    refine IsNullCurveAt.of_hasDerivAt (hγ_deriv s) ?_
    change antiDiagInner 3 (t s) (t s) = 0
    rw [antiDiagInner_antiDiag3IsoLorentz_symm, pseudoEuclideanSign_three_one, signedInner_apply,
      Fin.sum_univ_three]
    have hsc := Real.sin_sq_add_cos_sq s
    simp; nlinarith
  · intro s i j
    change antiDiagInner 3 (e s i) (e s j) = antiDiagMatrix 3 ℝ i j
    have hsc := Real.sin_sq_add_cos_sq s
    fin_cases i <;> fin_cases j <;>
      · dsimp [e, t, n, b]
        rw [antiDiagInner_antiDiag3IsoLorentz_symm, pseudoEuclideanSign_three_one,
          signedInner_apply, Fin.sum_univ_three]
        simp; nlinarith
  · intro s
    rw [Matrix.det_fin_three (e s)]
    have hsc := Real.sin_sq_add_cos_sq s
    dsimp [e, t, n, b]
    simp only [antiDiag3IsoLorentz_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith
  · intro s a
    have ht : HasDerivAt t (n s) s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp [t, n] <;>
        simp only [antiDiag3IsoLorentz_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact (((Real.hasDerivAt_cos s).sub (hasDerivAt_const s 1)).div_const
          (Real.sqrt 2)).congr_deriv (by ring)
      · exact (Real.hasDerivAt_sin s).fun_neg
      · exact (((Real.hasDerivAt_cos s).add (hasDerivAt_const s 1)).div_const
          (Real.sqrt 2)).congr_deriv (by ring)
    have hn : HasDerivAt n ((-1 / 2 : ℝ) • t s - b s) s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp [t, n, b] <;>
        simp only [antiDiag3IsoLorentz_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact (((Real.hasDerivAt_sin s).fun_neg.sub (hasDerivAt_const s 0)).div_const
          (Real.sqrt 2)).congr_deriv (by ring)
      · exact (Real.hasDerivAt_cos s).fun_neg.congr_deriv (by ring)
      · exact (((Real.hasDerivAt_sin s).fun_neg.add (hasDerivAt_const s 0)).div_const
          (Real.sqrt 2)).congr_deriv (by ring)
    have hb : HasDerivAt b ((1 / 2 : ℝ) • n s) s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> dsimp [n, b] <;>
        simp only [antiDiag3IsoLorentz_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact ((((Real.hasDerivAt_cos s).const_mul (1 / 2)).sub
          (hasDerivAt_const s (-1 / 2))).div_const (Real.sqrt 2)).congr_deriv (by ring)
      · exact ((Real.hasDerivAt_sin s).const_mul (-(1 / 2))).congr_deriv (by ring)
      · exact ((((Real.hasDerivAt_cos s).const_mul (1 / 2)).add
          (hasDerivAt_const s (-1 / 2))).div_const (Real.sqrt 2)).congr_deriv (by ring)
    have hb' : HasDerivAt b (-((-1 / 2 : ℝ) • n s)) s := by
      rw [← neg_smul]
      norm_num
      exact hb
    rw [nullFrenetMat_three]
    fin_cases a
    · simpa [e, Fin.sum_univ_three] using ht
    · simpa [e, Fin.sum_univ_three, sub_eq_add_neg] using hn
    · simpa [e, Fin.sum_univ_three] using hb'

/-- Positive `nullCross3` frame witness: the standard coordinate frame `![e₀, e₁, e₂]` is a
positively oriented anti-diagonal frame satisfying `e₀ × e₁ = e₀`, `e₀ × e₂ = -e₁`, and
`e₁ × e₂ = e₂`. -/
theorem exists_isAntiDiagFrame_nullCross3 :
    ∃ t n b : Fin 3 → ℝ, IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b] ∧
      Matrix.det ![t, n, b] = 1 ∧
      nullCross3 t n = t ∧ nullCross3 t b = -n ∧ nullCross3 n b = b := by
  let t : Fin 3 → ℝ := Pi.single 0 1
  let n : Fin 3 → ℝ := Pi.single 1 1
  let b : Fin 3 → ℝ := Pi.single 2 1
  have hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b] := fun i j ↦ by
    rw [antiDiagContBilin_apply]
    fin_cases i <;> fin_cases j <;> simp [t, n, b, Fin.sum_univ_three, Fin.rev]
  have hdet : Matrix.det ![t, n, b] = 1 := by
    rw [Matrix.det_fin_three (![t, n, b] : Matrix (Fin 3) (Fin 3) ℝ)]
    simp [t, n, b]
  exact ⟨t, n, b, hf, hdet, nullCross3_darboux_t_n hf hdet,
    nullCross3_darboux_t_b hf hdet, nullCross3_darboux_n_b hf hdet⟩

/-- Orientation sharpness witness: reversing `n ↦ -n` preserves `IsAntiDiagFrame` while flipping
`det = -1` and `nullCross3 t (-n) = -t ≠ t`. -/
theorem exists_neg_det_antiDiagFrame_nullCross3_ne :
    ∃ t n b : Fin 3 → ℝ, IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b] ∧
      Matrix.det ![t, n, b] = -1 ∧ nullCross3 t n ≠ t := by
  let t : Fin 3 → ℝ := Pi.single 0 1
  let n : Fin 3 → ℝ := -Pi.single 1 1
  let b : Fin 3 → ℝ := Pi.single 2 1
  have hf : IsAntiDiagFrame (antiDiagContBilin 3) ![t, n, b] := fun i j ↦ by
    rw [antiDiagContBilin_apply]
    fin_cases i <;> fin_cases j <;> simp [t, n, b, Fin.sum_univ_three, Fin.rev]
  have hdet : Matrix.det ![t, n, b] = -1 := by
    rw [Matrix.det_fin_three (![t, n, b] : Matrix (Fin 3) (Fin 3) ℝ)]
    simp [t, n, b]
  refine ⟨t, n, b, hf, hdet, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  simp [t, n] at h0
  norm_num at h0

/-- Negative non-tautology witness: the zero frame fails `IsAntiDiagFrame` and the curve
`s ↦ ![s, 0, s]` fails `IsNullCurveAt (antiDiagContBilin 3)` at `0`. -/
theorem exists_not_isAntiDiagFrame_and_not_isNullCurveAt :
    (∃ e : Fin 3 → Fin 3 → ℝ, ¬ IsAntiDiagFrame (antiDiagContBilin 3) e) ∧
      (∃ γ : ℝ → Fin 3 → ℝ, ¬ IsNullCurveAt (antiDiagContBilin 3) γ 0) := by
  refine ⟨⟨0, fun h ↦ ?_⟩, ⟨fun s ↦ ![s, 0, s], fun h ↦ ?_⟩⟩
  · have h02 := h 0 2
    simp at h02
  · have hd : HasDerivAt (fun s : ℝ ↦ ![s, (0 : ℝ), s]) ![1, 0, 1] 0 := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact hasDerivAt_id 0
      · exact hasDerivAt_const 0 0
      · exact hasDerivAt_id 0
    rw [isNullCurveAt_iff, hd.deriv, ← antiDiagInner_def, antiDiagInner_three] at h
    norm_num at h

end Witnesses

end PseudoEuclidean
