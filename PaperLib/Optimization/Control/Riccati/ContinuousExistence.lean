module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Continuous-Time Stabilizability, Lyapunov Positivity, and Kleinman–Newton CARE Existence

This module develops the existence, uniqueness, strict positive definiteness, and Loewner
comparison theory for continuous-time algebraic Riccati equations (CARE) over `ℝ`, together with
continuous-time stabilizability, detectability, and Lyapunov stability/positivity criteria on
arbitrary finite index types:

1. **Continuous-time stabilizability, detectability, and spectral-shift invariance**:
   - `Matrix.IsContinuousStabilizable` and `Matrix.IsContinuousDetectable` with complete `_def`,
     `@[grind =] _iff`, Hurwitz-triviality, and transpose-duality APIs
     (`Matrix.isContinuousDetectable_iff_isContinuousStabilizable_transpose`,
     `Matrix.isContinuousStabilizable_iff_isContinuousDetectable_transpose`).
   - Spectral-shift Hurwitz criteria (`Matrix.isHurwitzStable_add_smul_one_iff`,
     `Matrix.isHurwitzStable_add_smul_one_of_lt`), plus shift, negation, and nonzero-scaling
     invariance of `Matrix.IsObservable`, `Matrix.IsControllable`,
     `Matrix.IsContinuousStabilizable`, and `Matrix.IsContinuousDetectable`.
   - Kleinman–Bass Gramian feedback proof of `Matrix.IsControllable.isContinuousStabilizable` and
     transpose-dual `Matrix.IsObservable.isContinuousDetectable`.
2. **Continuous-time Lyapunov stability, monotonicity, and positivity criteria**:
   - Strict Lyapunov Hurwitz criteria (`Matrix.isHurwitzStable_of_posDef_lyapunov`,
     `Matrix.isHurwitzStable_of_posDef_lyapunov_right`).
   - Detectable semidefinite Lyapunov stability
     (`Matrix.isHurwitzStable_of_posSemidef_lyapunov_of_isContinuousDetectable`).
   - Hurwitz Lyapunov monotonicity/positivity
     (`Matrix.IsHurwitzStable.posSemidef_of_lyapunov_nonpos`,
     `Matrix.IsHurwitzStable.posSemidef_of_lyapunov_right_nonpos`,
     `Matrix.posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable`).
3. **CARE stabilization, Riccati comparison, Kleinman–Newton existence, and filtering duality**:
   - Detectable CARE closed-loop stabilization
     (`Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos`).
   - Riccati Loewner comparison theorems
     (`Matrix.posSemidef_sub_of_isContinuousARE_of_lyapunov_feedback`,
     `Matrix.posSemidef_sub_of_isStabilizingCARE_of_isHurwitzStable_residual_nonpos`,
     `Matrix.posSemidef_sub_of_isStabilizingCARE_of_residual_nonpos`).
   - Kleinman–Newton step, sequence convergence, CARE existence, uniqueness, and strict positive
     definiteness (`Matrix.kleinman_step_isHurwitzStable`, `Matrix.kleinman_step_posSemidef_sub`,
     `Matrix.kleinman_seq_convergence`,
     `Matrix.existsUnique_isStabilizingCARE_of_isContinuousStabilizable`,
     `Matrix.existsUnique_posDef_isContinuousARE_of_isObservable`, and the dual filtering CARE
     theorem `Matrix.existsUnique_posDef_dualCARE_of_isControllable`).
4. **Concrete `Fin 2` witnesses**:
   - Positive example: controllable and observable `Fin 2` CARE existence, positive definiteness,
     and Riccati comparison.
   - Sharpness example: stabilizable-but-not-controllable `Fin 2` pair where a spectral shift
     destroys stabilizability and eliminates all positive semidefinite CARE solutions.

All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.IsContinuousStabilizable`, `Matrix.isContinuousStabilizable_def`,
  `Matrix.isContinuousStabilizable_iff`, `Matrix.isContinuousStabilizable_iff_exists_sub`,
  `Matrix.IsHurwitzStable.isContinuousStabilizable`,
  `Matrix.isContinuousStabilizable_of_isUnit_right`,
  `Matrix.IsContinuousDetectable`, `Matrix.isContinuousDetectable_def`,
  `Matrix.isContinuousDetectable_iff`, `Matrix.isContinuousDetectable_iff_exists_sub`,
  `Matrix.IsHurwitzStable.isContinuousDetectable`,
  `Matrix.isContinuousDetectable_of_isUnit_right`,
  `Matrix.isContinuousDetectable_iff_isContinuousStabilizable_transpose`,
  `Matrix.isContinuousStabilizable_iff_isContinuousDetectable_transpose`.
- `Matrix.isHurwitzStable_add_smul_one_iff`, `Matrix.isHurwitzStable_add_smul_one_of_lt`,
  `Matrix.isObservable_add_smul_one_iff`, `Matrix.isControllable_add_smul_one_iff`,
  `Matrix.isObservable_neg_iff`, `Matrix.isControllable_neg_iff`,
  `Matrix.isObservable_smul_right_iff`, `Matrix.isControllable_smul_right_iff`,
  `Matrix.isContinuousStabilizable_smul_right_iff`,
  `Matrix.isContinuousDetectable_smul_right_iff`,
  `Matrix.IsControllable.isContinuousStabilizable`,
  `Matrix.IsObservable.isContinuousDetectable`.
- `Matrix.isHurwitzStable_of_posDef_lyapunov`,
  `Matrix.isHurwitzStable_of_posDef_lyapunov_right`,
  `Matrix.isHurwitzStable_of_posSemidef_lyapunov_of_isContinuousDetectable`,
  `Matrix.IsHurwitzStable.posSemidef_of_lyapunov_nonpos`,
  `Matrix.IsHurwitzStable.posSemidef_of_lyapunov_right_nonpos`,
  `Matrix.posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable`,
  `Matrix.exists_tendsto_of_posSemidef_antitone_bddBelow`.
- `Matrix.lyapunov_feedback_eq_careResidual_add_sq`,
  `Matrix.lyapunov_careClosedLoop_eq_careResidual`,
  `Matrix.posDef_of_isHurwitzStable_sub_mul_lyapunov_of_isObservable`,
  `Matrix.isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos`,
  `Matrix.posSemidef_sub_of_isContinuousARE_of_lyapunov_feedback`,
  `Matrix.posSemidef_sub_of_isStabilizingCARE_of_isHurwitzStable_residual_nonpos`,
  `Matrix.posSemidef_sub_of_isStabilizingCARE_of_residual_nonpos`,
  `Matrix.kleinman_step_isHurwitzStable`, `Matrix.kleinman_step_posSemidef_sub`,
  `Matrix.kleinman_seq_convergence`,
  `Matrix.existsUnique_isStabilizingCARE_of_isContinuousStabilizable`,
  `Matrix.existsUnique_posDef_isContinuousARE_of_isObservable`,
  `Matrix.existsUnique_posDef_dualCARE_of_isControllable`.

## References

- W. M. Wonham, *On a Matrix Riccati Equation of Stochastic Control*, SIAM Journal on Control
  6 (1968), 681–697, DOI: 10.1137/0306044.
- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Birkhäuser Basel, 2003, DOI: 10.1007/978-3-0348-8081-7.
* Alexey Peregudin, Igor Furtat, *New Dualities in Linear Systems and Optimal Output Control
  under Bounded Disturbances*, arXiv:2302.09413 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Matrix

namespace Matrix

/-! ### Private Algebraic, Complexification, and Positivity Helpers -/

section PrivateHelpers

variable {n m p : Type*}

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_transpose_mul_mul [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_mul_transpose [Fintype n] (M : Matrix m n ℝ)
    {S : Matrix n n ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma posSemidef_transpose_mul_self [Fintype m] (M : Matrix m n ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma posSemidef_mul_transpose_self [Fintype m] (M : Matrix n m ℝ) :
    (M * Mᵀ).PosSemidef := by
  simpa only [transpose_transpose] using posSemidef_transpose_mul_self Mᵀ

private lemma re_star_dotProduct_map_mulVec [Fintype n] (S : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, mulVec, map_apply, Complex.coe_algebraMap, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posSemidef_re_map_nonneg [Fintype n] {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (z : n → ℂ) :
    0 ≤ (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ z)).re := by
  rw [re_star_dotProduct_map_mulVec]
  exact add_nonneg (by simpa using hS.dotProduct_mulVec_nonneg (fun i ↦ (z i).re))
    (by simpa using hS.dotProduct_mulVec_nonneg (fun i ↦ (z i).im))

private lemma posDef_re_map_pos [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef)
    {z : n → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ z)).re := by
  rw [re_star_dotProduct_map_mulVec]
  set u : n → ℝ := fun i ↦ (z i).re
  set v : n → ℝ := fun i ↦ (z i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hu_nn : 0 ≤ u ⬝ᵥ (S *ᵥ u) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (by simpa using hS.dotProduct_mulVec_pos hu) hv_nn
  · exact add_pos_of_nonneg_of_pos hu_nn (by simpa using hS.dotProduct_mulVec_pos hv)

private lemma re_star_dotProduct_lyapunov_eigenvector [Fintype n] {A P : Matrix n n ℝ}
    {μ : ℂ} {z : n → ℂ} (hAz : (A.map (algebraMap ℝ ℂ)) *ᵥ z = μ • z) :
    (star z ⬝ᵥ (((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      2 * μ.re * (star z ⬝ᵥ ((P.map (algebraMap ℝ ℂ)) *ᵥ z)).re := by
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let Pℂ : Matrix n n ℂ := P.map (algebraMap ℝ ℂ)
  have hmap_sum : (Aᵀ * P + P * A).map (algebraMap ℝ ℂ) = Aℂᴴ * Pℂ + Pℂ * Aℂ := by
    ext i j
    simp [Aℂ, Pℂ, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : star z ⬝ᵥ ((Pℂ * Aℂ) *ᵥ z) = μ * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by
    rw [← mulVec_mulVec, hAz, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : star z ⬝ᵥ ((Aℂᴴ * Pℂ) *ᵥ z) = starRingEnd ℂ μ * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star, hAz, star_smul,
      smul_dotProduct, smul_eq_mul, RCLike.star_def]
  rw [hmap_sum, add_mulVec, dotProduct_add, h1, h2, ← add_mul, add_comm (starRingEnd ℂ μ) μ,
    Complex.add_conj]
  exact Complex.re_ofReal_mul (2 * μ.re) (star z ⬝ᵥ (Pℂ *ᵥ z))

private lemma re_star_dotProduct_transpose_mul_self [Fintype n] [Fintype p]
    (C : Matrix p n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ (((Cᵀ * C).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      ∑ a : p, Complex.normSq (((C.map (algebraMap ℝ ℂ)) *ᵥ z) a) := by
  let Cℂ : Matrix p n ℂ := C.map (algebraMap ℝ ℂ)
  have hmap : (Cᵀ * C).map (algebraMap ℝ ℂ) = Cℂᴴ * Cℂ := by
    ext i j
    simp [Cℂ, Matrix.mul_apply]
  rw [hmap, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma exists_pos_posSemidef_sub_smul_one [Finite m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix m m ℝ)).PosSemidef := by
  have := Fintype.ofFinite m
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hR.isHermitian.isSymm.sub (isSymm_one.smul μ)) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

end PrivateHelpers

/-! ### 1. Continuous-Time Stabilizability, Detectability, and Spectral-Shift Invariance -/

section StabilizableDetectableDefs

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- A real matrix pair `(A, B)` is **continuously stabilizable** if there exists a state-feedback
gain matrix `K : Matrix m n ℝ` such that `A + B * K` is Hurwitz stable. -/
@[expose] def IsContinuousStabilizable [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, (A + B * K).IsHurwitzStable

/-- Definitional unfolding of `Matrix.IsContinuousStabilizable`. -/
theorem isContinuousStabilizable_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsContinuousStabilizable A B = ∃ K : Matrix m n ℝ, (A + B * K).IsHurwitzStable := rfl

/-- Characterization of `Matrix.IsContinuousStabilizable`. -/
@[grind =]
theorem isContinuousStabilizable_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsContinuousStabilizable A B ↔ ∃ K : Matrix m n ℝ, (A + B * K).IsHurwitzStable := Iff.rfl

/-- Subtractive-feedback characterization of `Matrix.IsContinuousStabilizable`:
`(A, B)` is continuously stabilizable iff `A - B * K` is Hurwitz stable for some `K`. -/
theorem isContinuousStabilizable_iff_exists_sub [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsContinuousStabilizable A B ↔ ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable := by
  rw [isContinuousStabilizable_iff]
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨-K, by simpa [sub_eq_add_neg] using hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨-K, by simpa [sub_eq_add_neg] using hK⟩⟩

/-- Every Hurwitz-stable matrix `A` forms a continuously stabilizable pair `(A, B)` via `K = 0`. -/
theorem IsHurwitzStable.isContinuousStabilizable [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) : IsContinuousStabilizable A B :=
  ⟨0, by simpa using hA⟩

/-- If `B : Matrix n n ℝ` is invertible (`IsUnit B`), then `(A, B)` is continuously stabilizable
via `K = -B⁻¹ * (A + 1)`. -/
theorem isContinuousStabilizable_of_isUnit_right (A : Matrix n n ℝ) {B : Matrix n n ℝ}
    (hB : IsUnit B) : IsContinuousStabilizable A B := by
  rw [isContinuousStabilizable_iff_exists_sub]
  refine ⟨B⁻¹ * (A + 1), ?_⟩
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hcl : A - B * (B⁻¹ * (A + 1)) = -1 := by
    rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]; abel
  rw [hcl]
  exact isHurwitzStable_neg_one

/-- A real matrix pair `(A, C)` is **continuously detectable** if there exists an output-injection
gain matrix `L : Matrix n p ℝ` such that `A + L * C` is Hurwitz stable. -/
@[expose] def IsContinuousDetectable [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  ∃ L : Matrix n p ℝ, (A + L * C).IsHurwitzStable

/-- Definitional unfolding of `Matrix.IsContinuousDetectable`. -/
theorem isContinuousDetectable_def [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsContinuousDetectable A C = ∃ L : Matrix n p ℝ, (A + L * C).IsHurwitzStable := rfl

/-- Characterization of `Matrix.IsContinuousDetectable`. -/
@[grind =]
theorem isContinuousDetectable_iff [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsContinuousDetectable A C ↔ ∃ L : Matrix n p ℝ, (A + L * C).IsHurwitzStable := Iff.rfl

/-- Subtractive-injection characterization of `Matrix.IsContinuousDetectable`:
`(A, C)` is continuously detectable iff `A - L * C` is Hurwitz stable for some `L`. -/
theorem isContinuousDetectable_iff_exists_sub [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsContinuousDetectable A C ↔ ∃ L : Matrix n p ℝ, (A - L * C).IsHurwitzStable := by
  rw [isContinuousDetectable_iff]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨-L, by simpa [sub_eq_add_neg] using hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨-L, by simpa [sub_eq_add_neg] using hL⟩⟩

/-- Every Hurwitz-stable matrix `A` forms a continuously detectable pair `(A, C)` via `L = 0`. -/
theorem IsHurwitzStable.isContinuousDetectable [Fintype p] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) : IsContinuousDetectable A C :=
  ⟨0, by simpa using hA⟩

/-- **Continuous detectability–stabilizability transpose duality**: `(A, C)` is continuously
detectable if and only if `(Aᵀ, Cᵀ)` is continuously stabilizable. -/
theorem isContinuousDetectable_iff_isContinuousStabilizable_transpose [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsContinuousDetectable A C ↔ IsContinuousStabilizable Aᵀ Cᵀ := by
  rw [isContinuousDetectable_iff, isContinuousStabilizable_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨Lᵀ, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨Kᵀ, ?_⟩⟩
  · have htr := hL.transpose
    rwa [transpose_add, transpose_mul] at htr
  · have htr := hK.transpose
    simpa [transpose_add, transpose_mul] using htr

/-- **Continuous stabilizability–detectability transpose duality**: `(A, B)` is continuously
stabilizable if and only if `(Aᵀ, Bᵀ)` is continuously detectable. -/
theorem isContinuousStabilizable_iff_isContinuousDetectable_transpose [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsContinuousStabilizable A B ↔ IsContinuousDetectable Aᵀ Bᵀ := by
  rw [isContinuousDetectable_iff_isContinuousStabilizable_transpose,
    transpose_transpose, transpose_transpose]

/-- If `C : Matrix n n ℝ` is invertible (`IsUnit C`), then `(A, C)` is continuously detectable. -/
theorem isContinuousDetectable_of_isUnit_right (A : Matrix n n ℝ) {C : Matrix n n ℝ}
    (hC : IsUnit C) : IsContinuousDetectable A C := by
  rw [isContinuousDetectable_iff_isContinuousStabilizable_transpose]
  have hC_det : IsUnit Cᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det C).mp hC
  exact isContinuousStabilizable_of_isUnit_right Aᵀ ((Matrix.isUnit_iff_isUnit_det Cᵀ).mpr hC_det)

end StabilizableDetectableDefs

section ShiftScalingInvariance

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Spectral-shift characterization of Hurwitz stability**: `A + c • 1` is Hurwitz stable if and
only if every complex eigenvalue `μ` of `A` satisfies `μ.re + c < 0`. -/
theorem isHurwitzStable_add_smul_one_iff (A : Matrix n n ℝ) (c : ℝ) :
    (A + c • (1 : Matrix n n ℝ)).IsHurwitzStable ↔
      ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → μ.re + c < 0 := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  have hmap : (A + c • (1 : Matrix n n ℝ)).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  constructor
  · intro h μ v hv hAv
    have hshift : ((A + c • (1 : Matrix n n ℝ)).map (algebraMap ℝ ℂ)) *ᵥ v = (μ + c) • v := by
      rw [hmap, add_mulVec, hAv, smul_mulVec, one_mulVec, add_smul]
    simpa using h (μ + c) v hv hshift
  · intro h z v hv hzv
    have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = (z - c) • v := by
      rw [hmap, add_mulVec, smul_mulVec, one_mulVec] at hzv
      rw [sub_smul]
      exact eq_sub_of_add_eq hzv
    have hre := h (z - c) v hv hAv
    simpa using hre

/-- If every complex eigenvalue `μ` of `A` satisfies `μ.re ≤ r` and `c < -r`, then `A + c • 1` is
Hurwitz stable. -/
theorem isHurwitzStable_add_smul_one_of_lt {A : Matrix n n ℝ} {r c : ℝ}
    (hspec : ∀ (μ : ℂ) (v : n → ℂ), v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → μ.re ≤ r)
    (hc : c < -r) :
    (A + c • (1 : Matrix n n ℝ)).IsHurwitzStable :=
  (isHurwitzStable_add_smul_one_iff A c).mpr fun μ v hv hAv ↦ by linarith [hspec μ v hv hAv]

/-- **Spectral-shift invariance of observability over `ℝ`**: `(A + c • 1, C)` is observable if and
only if `(A, C)` is observable. -/
theorem isObservable_add_smul_one_iff [Finite p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (c : ℝ) :
    IsObservable (A + c • (1 : Matrix n n ℝ)) C ↔ IsObservable A C := by
  rw [isObservable_real_iff_pbh, isObservable_real_iff_pbh]
  have hmap : (A + c • (1 : Matrix n n ℝ)).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  constructor
  · intro h μ v hv hAv
    refine h (μ + c) v hv ?_
    rw [hmap, add_mulVec, hAv, smul_mulVec, one_mulVec, add_smul]
  · intro h μ v hv hAv
    refine h (μ - c) v hv ?_
    rw [hmap, add_mulVec, smul_mulVec, one_mulVec] at hAv
    rw [sub_smul]
    exact eq_sub_of_add_eq hAv

/-- **Spectral-shift invariance of controllability over `ℝ`**: `(A + c • 1, B)` is controllable if
and only if `(A, B)` is controllable. -/
theorem isControllable_add_smul_one_iff [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (c : ℝ) :
    IsControllable (A + c • (1 : Matrix n n ℝ)) B ↔ IsControllable A B := by
  rw [isControllable_iff_isObservable_transpose_field,
    isControllable_iff_isObservable_transpose_field, transpose_add, transpose_smul, transpose_one]
  exact isObservable_add_smul_one_iff Aᵀ Bᵀ c

/-- **Negation invariance of observability over `ℝ`**: `(-A, C)` is observable iff `(A, C)` is. -/
theorem isObservable_neg_iff [Finite p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsObservable (-A) C ↔ IsObservable A C := by
  rw [isObservable_real_iff_pbh, isObservable_real_iff_pbh]
  have hmap : (-A).map (algebraMap ℝ ℂ) = -(A.map (algebraMap ℝ ℂ)) := by
    ext i j; simp
  constructor
  · intro h μ v hv hAv
    refine h (-μ) v hv ?_
    rw [hmap, neg_mulVec, hAv, neg_smul]
  · intro h μ v hv hAv
    refine h (-μ) v hv ?_
    rw [hmap, neg_mulVec] at hAv
    rw [neg_smul]
    exact neg_eq_iff_eq_neg.mp hAv

/-- **Negation invariance of controllability over `ℝ`**: `(-A, B)` is controllable iff `(A, B)` is.
-/
theorem isControllable_neg_iff [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsControllable (-A) B ↔ IsControllable A B := by
  rw [isControllable_iff_isObservable_transpose_field,
    isControllable_iff_isObservable_transpose_field, transpose_neg]
  exact isObservable_neg_iff Aᵀ Bᵀ

/-- **Nonzero scaling invariance of observability over `ℝ`**: for `s ≠ 0`, `(A, s • C)` is
observable if and only if `(A, C)` is observable. -/
theorem isObservable_smul_right_iff (A : Matrix n n ℝ) (C : Matrix p n ℝ) {s : ℝ} (hs : s ≠ 0) :
    IsObservable A (s • C) ↔ IsObservable A C := by
  simp_rw [isObservable_iff_forall_eq_zero, Matrix.smul_mul, Matrix.smul_mulVec, smul_eq_zero,
    or_iff_right hs]

/-- **Nonzero scaling invariance of controllability over `ℝ`**: for `s ≠ 0`, `(A, s • B)` is
controllable if and only if `(A, B)` is controllable. -/
theorem isControllable_smul_right_iff [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {s : ℝ}
    (hs : s ≠ 0) :
    IsControllable A (s • B) ↔ IsControllable A B := by
  rw [isControllable_iff_isObservable_transpose_field,
    isControllable_iff_isObservable_transpose_field, transpose_smul]
  exact isObservable_smul_right_iff Aᵀ Bᵀ hs

/-- **Nonzero scaling invariance of continuous stabilizability**: for `s ≠ 0`, `(A, s • B)` is
continuously stabilizable if and only if `(A, B)` is continuously stabilizable. -/
theorem isContinuousStabilizable_smul_right_iff [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    IsContinuousStabilizable A (s • B) ↔ IsContinuousStabilizable A B := by
  rw [isContinuousStabilizable_iff, isContinuousStabilizable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨s • K, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨s⁻¹ • K, ?_⟩⟩
  · simpa [Matrix.smul_mul, Matrix.mul_smul] using hK
  · simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs] using hK

/-- **Nonzero scaling invariance of continuous detectability**: for `s ≠ 0`, `(A, s • C)` is
continuously detectable if and only if `(A, C)` is continuously detectable. -/
theorem isContinuousDetectable_smul_right_iff [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    IsContinuousDetectable A (s • C) ↔ IsContinuousDetectable A C := by
  rw [isContinuousDetectable_iff_isContinuousStabilizable_transpose,
    isContinuousDetectable_iff_isContinuousStabilizable_transpose, transpose_smul]
  exact isContinuousStabilizable_smul_right_iff Aᵀ Cᵀ hs

end ShiftScalingInvariance

/-! ### 2. Continuous-Time Lyapunov Stability, Monotonicity, and Positivity Criteria -/

section LyapunovCriteria

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Strict continuous Lyapunov Hurwitz criterion (left form)**: if `P` and `-(Aᵀ * P + P * A)`
are both positive definite, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posDef_lyapunov {A P : Matrix n n ℝ}
    (hP : P.PosDef) (hlyap : (-(Aᵀ * P + P * A)).PosDef) : A.IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro μ z hz hAz
  have hp : 0 < (star z ⬝ᵥ ((P.map (algebraMap ℝ ℂ)) *ᵥ z)).re := posDef_re_map_pos hP hz
  have hq : 0 < (star z ⬝ᵥ (((-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ)) *ᵥ z)).re :=
    posDef_re_map_pos hlyap hz
  have hneg :
      (star z ⬝ᵥ (((-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
        -(star z ⬝ᵥ (((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)) *ᵥ z)).re := by
    have hm : (-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ) =
        -((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)) := by ext i j; simp
    rw [hm, neg_mulVec, dotProduct_neg, Complex.neg_re]
  rw [hneg, re_star_dotProduct_lyapunov_eigenvector hAz] at hq
  nlinarith

/-- **Strict continuous Lyapunov Hurwitz criterion (right/transpose form)**: if `P` and
`-(A * P + P * Aᵀ)` are both positive definite, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posDef_lyapunov_right {A P : Matrix n n ℝ}
    (hP : P.PosDef) (hlyap : (-(A * P + P * Aᵀ)).PosDef) : A.IsHurwitzStable := by
  have hAt : Aᵀ.IsHurwitzStable :=
    isHurwitzStable_of_posDef_lyapunov hP (by simpa [transpose_transpose] using hlyap)
  simpa using hAt.transpose

/-- **Detectable semidefinite continuous Lyapunov criterion**: if `P` is positive semidefinite,
`-(Aᵀ * P + P * A) - Cᵀ * C` is positive semidefinite, and `(A, C)` is continuously detectable,
then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posSemidef_lyapunov_of_isContinuousDetectable [Fintype p]
    {A P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hP : P.PosSemidef) (hlyap : (-(Aᵀ * P + P * A) - Cᵀ * C).PosSemidef)
    (hdet : IsContinuousDetectable A C) :
    A.IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro μ z hz hAz
  by_contra! hμ_nonneg
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let Cℂ : Matrix p n ℂ := C.map (algebraMap ℝ ℂ)
  let Pℂ : Matrix n n ℂ := P.map (algebraMap ℝ ℂ)
  let W : Matrix n n ℝ := -(Aᵀ * P + P * A) - Cᵀ * C
  let Wℂ : Matrix n n ℂ := W.map (algebraMap ℝ ℂ)
  have hp_nn : 0 ≤ (star z ⬝ᵥ (Pℂ *ᵥ z)).re := posSemidef_re_map_nonneg hP z
  have hw_nn : 0 ≤ (star z ⬝ᵥ (Wℂ *ᵥ z)).re := posSemidef_re_map_nonneg hlyap z
  have hsum_nn : 0 ≤ ∑ a : p, Complex.normSq ((Cℂ *ᵥ z) a) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hdecomp : -(Aᵀ * P + P * A) = Cᵀ * C + W := by dsimp only [W]; abel
  have hmap_neg : (-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ) =
      (Cᵀ * C).map (algebraMap ℝ ℂ) + Wℂ := by
    rw [hdecomp]
    ext i j
    simp [Wℂ]
  have hneg_re :
      (star z ⬝ᵥ (((-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
        -(2 * μ.re * (star z ⬝ᵥ (Pℂ *ᵥ z)).re) := by
    have hm : (-(Aᵀ * P + P * A)).map (algebraMap ℝ ℂ) =
        -((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)) := by ext i j; simp
    rw [hm, neg_mulVec, dotProduct_neg, Complex.neg_re,
      re_star_dotProduct_lyapunov_eigenvector hAz]
  have hbal :
      -(2 * μ.re * (star z ⬝ᵥ (Pℂ *ᵥ z)).re) =
        (∑ a : p, Complex.normSq ((Cℂ *ᵥ z) a)) + (star z ⬝ᵥ (Wℂ *ᵥ z)).re := by
    rw [← hneg_re, hmap_neg, add_mulVec, dotProduct_add, Complex.add_re,
      re_star_dotProduct_transpose_mul_self]
  have hsum_zero : ∑ a : p, Complex.normSq ((Cℂ *ᵥ z) a) = 0 := by nlinarith
  have hCz : Cℂ *ᵥ z = 0 := by
    ext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Complex.normSq_nonneg ((Cℂ *ᵥ z) b)).mp hsum_zero a (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp ha
  obtain ⟨L, hL⟩ := isContinuousDetectable_iff.mp hdet
  have hALCz : ((A + L * C).map (algebraMap ℝ ℂ)) *ᵥ z = μ • z := by
    have hmapL : (A + L * C).map (algebraMap ℝ ℂ) =
        Aℂ + L.map (algebraMap ℝ ℂ) * Cℂ := by
      ext i j; simp [Aℂ, Cℂ, Matrix.mul_apply]
    rw [hmapL, add_mulVec, ← mulVec_mulVec, hCz, mulVec_zero, add_zero]
    exact hAz
  have hμ_lt : μ.re < 0 := (isHurwitzStable_iff_forall_eigenvector _).mp hL μ z hz hALCz
  linarith

/-- **Hurwitz continuous Lyapunov monotonicity (right form)**: if `A` is Hurwitz stable,
`X` is symmetric, and `-(A * X + X * Aᵀ)` is positive semidefinite, then `X` is positive
semidefinite. -/
theorem IsHurwitzStable.posSemidef_of_lyapunov_right_nonpos {A X : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hX : X.IsSymm) (hlyap : (-(A * X + X * Aᵀ)).PosSemidef) :
    X.PosSemidef := by
  open scoped MatrixOrder in
  let S : Matrix n n ℝ := CFC.sqrt (-(A * X + X * Aᵀ))
  have hSS : S * Sᵀ = -(A * X + X * Aᵀ) := hlyap.sqrt_mul_transpose_sqrt
  have heq_lyap : A * X + X * Aᵀ = -(S * Sᵀ) := by rw [hSS, neg_neg]
  have hXeq : X = infiniteControllabilityGramian A S :=
    hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq heq_lyap
  have hsymm_eq : Xᵀ = X := hX.eq
  rw [← hsymm_eq, hXeq, transpose_infiniteControllabilityGramian]
  exact posSemidef_infiniteControllabilityGramian A S

/-- **Hurwitz continuous Lyapunov monotonicity (left form)**: if `A` is Hurwitz stable,
`X` is symmetric, and `-(Aᵀ * X + X * A)` is positive semidefinite, then `X` is positive
semidefinite. -/
theorem IsHurwitzStable.posSemidef_of_lyapunov_nonpos {A X : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hX : X.IsSymm) (hlyap : (-(Aᵀ * X + X * A)).PosSemidef) :
    X.PosSemidef :=
  hA.transpose.posSemidef_of_lyapunov_right_nonpos hX (by simpa [transpose_transpose] using hlyap)

/-- **Observable continuous Lyapunov positivity**: if `A` is Hurwitz stable, `P` is positive
semidefinite, `-(Aᵀ * P + P * A) - Cᵀ * C` is positive semidefinite, and `(A, C)` is observable,
then `P` is positive definite. -/
theorem posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable [Fintype p]
    {A P : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hA : A.IsHurwitzStable) (hP : P.PosSemidef)
    (hlyap : (-(Aᵀ * P + P * A) - Cᵀ * C).PosSemidef) (hobs : IsObservable A C) :
    P.PosDef := by
  let W : Matrix n n ℝ := infiniteControllabilityGramian Aᵀ Cᵀ
  have hW_pos : W.PosDef :=
    hA.transpose.posDef_infiniteControllabilityGramian
      (isObservable_iff_isControllable_transpose_field.mp hobs)
  have hW_lyap : Aᵀ * W + W * A = -(Cᵀ * C) := by
    simpa [transpose_transpose] using
      hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Cᵀ
  have hdiff_lyap : (-(Aᵀ * (P - W) + (P - W) * A)).PosSemidef := by
    have heq : -(Aᵀ * (P - W) + (P - W) * A) = -(Aᵀ * P + P * A) - Cᵀ * C := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have h1 : Aᵀ * P - Aᵀ * W + (P * A - W * A) = (Aᵀ * P + P * A) - (Aᵀ * W + W * A) := by abel
      rw [h1, hW_lyap]
      abel
    rw [heq]
    exact hlyap
  have hdiff_psd : (P - W).PosSemidef :=
    hA.posSemidef_of_lyapunov_nonpos
      (hP.isHermitian.isSymm.sub (isSymm_infiniteControllabilityGramian Aᵀ Cᵀ)) hdiff_lyap
  exact posDef_of_posDef_of_posSemidef_sub hW_pos hdiff_psd

end LyapunovCriteria

/-- **Loewner-antitone matrix convergence**: any sequence `P : ℕ → Matrix n n ℝ` with
`(P k - P (k + 1)).PosSemidef` and `(P k - L).PosSemidef` for all `k` converges entrywise to a
limit `P_inf` satisfying `(P k - P_inf).PosSemidef` for all `k` and `(P_inf - L).PosSemidef`. -/
theorem exists_tendsto_of_posSemidef_antitone_bddBelow {n : Type*} {P : ℕ → Matrix n n ℝ}
    {L : Matrix n n ℝ} (hanti : ∀ k, (P k - P (k + 1)).PosSemidef)
    (hbdd : ∀ k, (P k - L).PosSemidef) :
    ∃ P_inf : Matrix n n ℝ,
      Tendsto P atTop (𝓝 P_inf) ∧
        (∀ k, (P k - P_inf).PosSemidef) ∧ (P_inf - L).PosSemidef := by
  let Q : ℕ → Matrix n n ℝ := fun k ↦ -P k
  have hmono : ∀ k, (Q (k + 1) - Q k).PosSemidef := fun k ↦ by
    simpa [Q, sub_eq_add_neg, add_comm] using hanti k
  have hbddQ : ∀ k, (-L - Q k).PosSemidef := fun k ↦ by
    simpa [Q, sub_eq_add_neg, add_comm] using hbdd k
  refine ⟨-loewnerLim Q, ?_, fun k ↦ ?_, ?_⟩
  · have hlim := (tendsto_loewnerLim hmono hbddQ).neg
    simpa [Q] using hlim
  · simpa [Q, sub_eq_add_neg, add_comm] using posSemidef_loewnerLim_sub hmono hbddQ k
  · simpa [Q, sub_eq_add_neg, add_comm] using posSemidef_sub_loewnerLim hmono hbddQ

section KleinmanBass

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Kleinman–Bass Gramian stabilization**: every controllable real pair `(A, B)` is continuously
stabilizable. -/
theorem IsControllable.isContinuousStabilizable [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) : IsContinuousStabilizable A B := by
  let β : ℝ := 1 + ∑ i : n, ∑ j : n, |A i j|
  have hβ_pos : 0 < β := by
    have hnn : 0 ≤ ∑ i : n, ∑ j : n, |A i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [β]; linarith
  let M : Matrix n n ℝ := -(A + β • (1 : Matrix n n ℝ))
  have hM_hurw : M.IsHurwitzStable := by
    refine isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
    have hdiag : M i i = -A i i - β := by simp [M]; ring
    have hoff : M.offDiagRowSum i = ∑ j ∈ Finset.univ.erase i, |A i j| := by
      rw [offDiagRowSum_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [M, hji, Real.norm_eq_abs]
    have hrow_le : ∑ j : n, |A i j| ≤ ∑ a : n, ∑ j : n, |A a j| :=
      Finset.single_le_sum (f := fun a : n ↦ ∑ j : n, |A a j|)
        (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hsplit : |A i i| + ∑ j ∈ Finset.univ.erase i, |A i j| = ∑ j : n, |A i j| :=
      Finset.add_sum_erase Finset.univ (fun j ↦ |A i j|) (Finset.mem_univ i)
    have hneg_le : -A i i ≤ |A i i| := neg_le_abs (A i i)
    rw [hdiag, hoff]
    dsimp [β]
    linarith
  have hM_ctrl : IsControllable M B := by
    dsimp only [M]
    rwa [isControllable_neg_iff, isControllable_add_smul_one_iff]
  let W : Matrix n n ℝ := infiniteControllabilityGramian M B
  have hW_pos : W.PosDef := hM_hurw.posDef_infiniteControllabilityGramian hM_ctrl
  have hW_symm : W.IsSymm := isSymm_infiniteControllabilityGramian M B
  have hW_inv_symm : W⁻¹.IsSymm := hW_symm.inv
  have hW_lyap : M * W + W * Mᵀ = -(B * Bᵀ) :=
    hM_hurw.mul_infiniteControllabilityGramian_add_mul_transpose B
  have hAW : A * W + W * Aᵀ + (2 * β) • W = B * Bᵀ := by
    have hMt : Mᵀ = -Aᵀ - β • (1 : Matrix n n ℝ) := by
      dsimp only [M]; rw [transpose_neg, transpose_add, transpose_smul, transpose_one]; abel
    have hM_eq : M = -A - β • (1 : Matrix n n ℝ) := by dsimp only [M]; abel
    rw [hMt, hM_eq] at hW_lyap
    have h1 : (-A - β • (1 : Matrix n n ℝ)) * W + W * (-Aᵀ - β • (1 : Matrix n n ℝ)) =
        -(A * W + W * Aᵀ + (2 * β) • W) := by
      have h2β : (2 * β) • W = β • W + β • W := by rw [two_mul, add_smul]
      rw [h2β, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [h1] at hW_lyap
    exact neg_inj.mp hW_lyap
  let K : Matrix m n ℝ := -(Bᵀ * W⁻¹)
  refine ⟨K, ?_⟩
  have hWW_inv : W⁻¹ * W = 1 :=
    Matrix.nonsing_inv_mul W ((isUnit_iff_isUnit_det W).mp hW_pos.isUnit)
  have hW_W_inv : W * W⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp hW_pos.isUnit)
  have hcl_lyap : -((A + B * K) * W + W * (A + B * K)ᵀ) = (2 * β) • W + B * Bᵀ := by
    have hBKW : B * K * W = -(B * Bᵀ) := by
      dsimp only [K]
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc B (Bᵀ * W⁻¹) W,
        Matrix.mul_assoc Bᵀ W⁻¹ W, hWW_inv, Matrix.mul_one]
    have hWKBt : W * (B * K)ᵀ = -(B * Bᵀ) := by
      dsimp only [K]
      rw [transpose_mul, transpose_neg, transpose_mul, transpose_transpose, hW_inv_symm.eq,
        Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW_W_inv,
        Matrix.one_mul]
    rw [Matrix.add_mul, transpose_add, Matrix.mul_add, hBKW, hWKBt]
    have h2 : A * W + -(B * Bᵀ) + (W * Aᵀ + -(B * Bᵀ)) =
        (A * W + W * Aᵀ + (2 * β) • W) - (2 * β) • W - 2 • (B * Bᵀ) := by
      rw [two_nsmul]; abel
    rw [h2, hAW, two_nsmul]
    abel
  refine isHurwitzStable_of_posDef_lyapunov_right hW_pos ?_
  rw [hcl_lyap]
  exact (hW_pos.smul (by linarith)).add_posSemidef (posSemidef_mul_transpose_self B)

/-- **Observability implies continuous detectability**: every observable real pair `(A, C)` is
continuously detectable. -/
theorem IsObservable.isContinuousDetectable [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : IsObservable A C) : IsContinuousDetectable A C :=
  isContinuousDetectable_iff_isContinuousStabilizable_transpose.mpr
    (isObservable_iff_isControllable_transpose_field.mp hobs).isContinuousStabilizable

end KleinmanBass

/-! ### 3. CARE Stabilization, Riccati Comparison, and Kleinman–Newton Existence -/

section CARECalcHelpers

variable {n m p : Type*} [Fintype n] [Fintype m]

/-- **Continuous Lyapunov identity for an arbitrary feedback gain `K`**: relating the CARE
residual `careResidual A B R⁻¹ Q Y` to `(A - B * K)ᵀ * Y + Y * (A - B * K) + Q + Kᵀ * R * K`. -/
theorem lyapunov_feedback_eq_careResidual_add_sq [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} (Q : Matrix n n ℝ)
    {Y : Matrix n n ℝ} (K : Matrix m n ℝ) (hR : R.PosDef) (hY : Y.IsSymm) :
    (A - B * K)ᵀ * Y + Y * (A - B * K) + Q + Kᵀ * R * K =
      careResidual A B R⁻¹ Q Y +
        (K - careGain B R Y)ᵀ * R * (K - careGain B R Y) := by
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hRinv_symm : R⁻¹.IsSymm := hRsymm.inv
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  set G : Matrix m n ℝ := careGain B R Y
  have hGt : Gᵀ = Y * B * R⁻¹ := by
    dsimp only [G]
    rw [careGain_def, transpose_mul, transpose_mul, transpose_transpose, hY.eq, hRinv_symm.eq,
      Matrix.mul_assoc]
  have hRG : R * G = Bᵀ * Y := by
    dsimp only [G]
    rw [careGain_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRRinv, Matrix.one_mul]
  have hGtR : Gᵀ * R = Y * B := by
    rw [hGt, Matrix.mul_assoc, hRinvR, Matrix.mul_one]
  have hYBG : Y * B * G = Y * B * R⁻¹ * Bᵀ * Y := by
    dsimp only [G]; rw [careGain_def]; simp only [Matrix.mul_assoc]
  have hexp : (K - G)ᵀ * R * (K - G) = Kᵀ * R * K - Kᵀ * (Bᵀ * Y) - (Y * B) * K +
      Y * B * R⁻¹ * Bᵀ * Y := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc Kᵀ R G, hRG, hGtR, hYBG]
    abel
  rw [hexp, careResidual_def, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc Kᵀ Bᵀ Y, ← Matrix.mul_assoc Y B K]
  abel

/-- **Closed-loop Lyapunov identity for the Riccati gain `K = careGain B R Y`**:
`A_clᵀ * Y + Y * A_cl + Q + Kᵀ * R * K = careResidual A B R⁻¹ Q Y`. -/
theorem lyapunov_careClosedLoop_eq_careResidual [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} (Q : Matrix n n ℝ)
    {Y : Matrix n n ℝ} (hR : R.PosDef) (hY : Y.IsSymm) :
    (careClosedLoop A B R Y)ᵀ * Y + Y * careClosedLoop A B R Y + Q +
        (careGain B R Y)ᵀ * R * careGain B R Y =
      careResidual A B R⁻¹ Q Y := by
  have h := lyapunov_feedback_eq_careResidual_add_sq A B Q (careGain B R Y) hR hY
  rw [sub_self, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at h
  simpa only [careClosedLoop_def] using h

/-- Augmented-output Lyapunov inequality and detectability lift for a closed-loop matrix
`A - B * K` satisfying `-( (A - B * K)ᵀ * P + P * (A - B * K) ) ≥ Cᵀ * C + Kᵀ * R * K`. -/
private lemma isHurwitzStable_sub_mul_of_posSemidef_lyapunov_augmented
    [DecidableEq n] [Fintype p] {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef)
    (hlyap : (-((A - B * K)ᵀ * P + P * (A - B * K)) - (Cᵀ * C + Kᵀ * R * K)).PosSemidef)
    (hdet : IsContinuousDetectable A C) :
    (A - B * K).IsHurwitzStable := by
  classical
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one hR
  have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  let D : Matrix (p ⊕ m) n ℝ := fromRows C (Real.sqrt μ • K)
  have hDTD : Dᵀ * D = Cᵀ * C + μ • (Kᵀ * K) := by
    dsimp only [D]
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hD_lyap : (-((A - B * K)ᵀ * P + P * (A - B * K)) - Dᵀ * D).PosSemidef := by
    have hKdiff : Kᵀ * (R - μ • (1 : Matrix m m ℝ)) * K = Kᵀ * R * K - μ • (Kᵀ * K) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hsplit : -((A - B * K)ᵀ * P + P * (A - B * K)) - Dᵀ * D =
        (-((A - B * K)ᵀ * P + P * (A - B * K)) - (Cᵀ * C + Kᵀ * R * K)) +
          Kᵀ * (R - μ • (1 : Matrix m m ℝ)) * K := by
      rw [hDTD, hKdiff]; abel
    rw [hsplit]
    exact hlyap.add (posSemidef_transpose_mul_mul K hRμ)
  have hdetD : IsContinuousDetectable (A - B * K) D := by
    obtain ⟨L, hL⟩ := isContinuousDetectable_iff.mp hdet
    refine ⟨fromCols L ((Real.sqrt μ)⁻¹ • B), ?_⟩
    have hLD : fromCols L ((Real.sqrt μ)⁻¹ • B) * D = L * C + B * K := by
      dsimp only [D]
      rw [fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hsqrt_ne, one_smul]
    have hcl : (A - B * K) + fromCols L ((Real.sqrt μ)⁻¹ • B) * D = A + L * C := by
      rw [hLD]; abel
    rwa [hcl]
  exact isHurwitzStable_of_posSemidef_lyapunov_of_isContinuousDetectable hP hD_lyap hdetD

/-- Augmented-output observability lift: if `(A, C)` is observable and `μ > 0`, then
`(A - B * K, fromRows C (√μ • K))` is observable. -/
private lemma isObservable_sub_mul_fromRows [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {K : Matrix m n ℝ}
    {μ : ℝ} (hμ_pos : 0 < μ) (hobs : IsObservable A C) :
    IsObservable (A - B * K) (fromRows C (Real.sqrt μ • K)) := by
  have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  let D : Matrix (p ⊕ m) n ℝ := fromRows C (Real.sqrt μ • K)
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have hCA_and_KA : ∀ k : ℕ, C *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 ∧
      K *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 := fun k ↦ by
    have hDk : D *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 := by simpa only [mulVec_mulVec] using hx k
    dsimp only [D] at hDk
    rw [fromRows_mulVec] at hDk
    have hinl : C *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 :=
      funext fun i ↦ by simpa using congrFun hDk (Sum.inl i)
    have hinr : (Real.sqrt μ • K) *ᵥ (((A - B * K) ^ k) *ᵥ x) = 0 :=
      funext fun j ↦ by simpa using congrFun hDk (Sum.inr j)
    rw [smul_mulVec] at hinr
    exact ⟨hinl, (smul_eq_zero.mp hinr).resolve_left hsqrt_ne⟩
  have hpow_eq : ∀ k : ℕ, ((A - B * K) ^ k) *ᵥ x = (A ^ k) *ᵥ x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (A - B * K) *ᵥ (((A - B * K) ^ k) *ᵥ x) = A *ᵥ (((A - B * K) ^ k) *ᵥ x) := by
        rw [sub_mulVec, ← mulVec_mulVec, (hCA_and_KA k).2, mulVec_zero, sub_zero]
      rw [pow_succ', ← mulVec_mulVec, hstep, ih, mulVec_mulVec, ← pow_succ']
  refine (isObservable_iff_forall_eq_zero.mp hobs) x fun k ↦ ?_
  rw [← mulVec_mulVec, ← hpow_eq k]
  exact (hCA_and_KA k).1

/-- **Observable closed-loop Lyapunov positivity**: if `R.PosDef`, `P.PosSemidef`,
`A - B * K` is Hurwitz stable, `-((A - B * K)ᵀ * P + P * (A - B * K)) - (Cᵀ * C + Kᵀ * R * K)`
is positive semidefinite, and `(A, C)` is observable, then `P` is strictly positive definite. -/
theorem posDef_of_isHurwitzStable_sub_mul_lyapunov_of_isObservable [DecidableEq n] [Fintype p]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hK : (A - B * K).IsHurwitzStable)
    (hlyap : (-((A - B * K)ᵀ * P + P * (A - B * K)) - (Cᵀ * C + Kᵀ * R * K)).PosSemidef)
    (hobs : IsObservable A C) : P.PosDef := by
  classical
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one hR
  let D : Matrix (p ⊕ m) n ℝ := fromRows C (Real.sqrt μ • K)
  have hDTD : Dᵀ * D = Cᵀ * C + μ • (Kᵀ * K) := by
    dsimp only [D]
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hD_lyap : (-((A - B * K)ᵀ * P + P * (A - B * K)) - Dᵀ * D).PosSemidef := by
    have hKdiff : Kᵀ * (R - μ • (1 : Matrix m m ℝ)) * K = Kᵀ * R * K - μ • (Kᵀ * K) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hsplit : -((A - B * K)ᵀ * P + P * (A - B * K)) - Dᵀ * D =
        (-((A - B * K)ᵀ * P + P * (A - B * K)) - (Cᵀ * C + Kᵀ * R * K)) +
          Kᵀ * (R - μ • (1 : Matrix m m ℝ)) * K := by
      rw [hDTD, hKdiff]; abel
    rw [hsplit]
    exact hlyap.add (posSemidef_transpose_mul_mul K hRμ)
  exact posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable hK hP hD_lyap
    (isObservable_sub_mul_fromRows hμ_pos hobs)

end CARECalcHelpers

section CAREStabilizationAndComparison

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **CARE closed-loop stabilization from nonpositive Riccati residual**: if `R.PosDef`,
`Y.PosSemidef`, `(-(careResidual A B R⁻¹ (Cᵀ * C) Y)).PosSemidef`, and `(A, C)` is continuously
detectable, then `careClosedLoop A B R Y` is Hurwitz stable. -/
theorem isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {Y : Matrix n n ℝ}
    (hR : R.PosDef) (hY : Y.PosSemidef)
    (hres : (-(careResidual A B R⁻¹ (Cᵀ * C) Y)).PosSemidef)
    (hdet : IsContinuousDetectable A C) :
    (careClosedLoop A B R Y).IsHurwitzStable := by
  have hlyap_eq := lyapunov_careClosedLoop_eq_careResidual A B (Cᵀ * C) hR hY.isHermitian.isSymm
  have hlyap : (-((A - B * careGain B R Y)ᵀ * Y + Y * (A - B * careGain B R Y)) -
      (Cᵀ * C + (careGain B R Y)ᵀ * R * careGain B R Y)).PosSemidef := by
    have heq : -((A - B * careGain B R Y)ᵀ * Y + Y * (A - B * careGain B R Y)) -
        (Cᵀ * C + (careGain B R Y)ᵀ * R * careGain B R Y) =
        -(careResidual A B R⁻¹ (Cᵀ * C) Y) := by
      rw [← hlyap_eq, careClosedLoop_def]; abel
    rw [heq]; exact hres
  rw [careClosedLoop_def]
  exact isHurwitzStable_sub_mul_of_posSemidef_lyapunov_augmented hR hY hlyap hdet

/-- **Feedback-Lyapunov Riccati comparison**: if `X` solves the CARE `IsContinuousARE A B R Q X`,
`R.PosDef`, `A + B * K` is Hurwitz stable, and `P_K` is a symmetric solution of the closed-loop
Lyapunov equation `(A + B * K)ᵀ * P_K + P_K * (A + B * K) + Q + Kᵀ * R * K = 0`, then
`(P_K - X).PosSemidef`. -/
theorem posSemidef_sub_of_isContinuousARE_of_lyapunov_feedback
    {A Q X P_K : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hX : IsContinuousARE A B R Q X) (hPK_symm : P_K.IsSymm)
    (hK_hurw : (A + B * K).IsHurwitzStable)
    (hPK_lyap : (A + B * K)ᵀ * P_K + P_K * (A + B * K) + Q + Kᵀ * R * K = 0) :
    (P_K - X).PosSemidef := by
  obtain ⟨hX_symm, hX_res⟩ := hX
  have hX_id := lyapunov_feedback_eq_careResidual_add_sq A B Q (-K) hR hX_symm
  rw [hX_res, zero_add, Matrix.mul_neg, sub_neg_eq_add, transpose_neg, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg] at hX_id
  have hdiff_lyap : -((A + B * K)ᵀ * (P_K - X) + (P_K - X) * (A + B * K)) =
      (-K - careGain B R X)ᵀ * R * (-K - careGain B R X) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (A + B * K)ᵀ * P_K + P_K * (A + B * K) = -(Q + Kᵀ * R * K) := by
      have := hPK_lyap; exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using this)
    have h2 : (A + B * K)ᵀ * X + X * (A + B * K) =
        (-K - careGain B R X)ᵀ * R * (-K - careGain B R X) - (Q + Kᵀ * R * K) := by
      have := hX_id; exact eq_sub_of_add_eq (by simpa only [add_assoc] using this)
    have h3 : -((A + B * K)ᵀ * P_K - (A + B * K)ᵀ * X + (P_K * (A + B * K) - X * (A + B * K))) =
        ((A + B * K)ᵀ * X + X * (A + B * K)) - ((A + B * K)ᵀ * P_K + P_K * (A + B * K)) := by abel
    rw [h3, h1, h2]
    abel
  refine hK_hurw.posSemidef_of_lyapunov_nonpos (hPK_symm.sub hX_symm) ?_
  rw [hdiff_lyap]
  exact posSemidef_transpose_mul_mul (-K - careGain B R X) hR.posSemidef

/-- **General Riccati Loewner comparison (stabilizing closed-loop form)**: if `R.PosDef`,
`X` is a symmetric CARE solution for `(A, B, R, Q)`, `Y` is symmetric with
`(-(careResidual A B R⁻¹ Q Y)).PosSemidef`, and `careClosedLoop A B R Y` is Hurwitz stable, then
`(Y - X).PosSemidef`. -/
theorem posSemidef_sub_of_isStabilizingCARE_of_isHurwitzStable_residual_nonpos
    {A Q X Y : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hX : IsContinuousARE A B R Q X) (hY_symm : Y.IsSymm)
    (hres : (-(careResidual A B R⁻¹ Q Y)).PosSemidef)
    (hY_hurw : (careClosedLoop A B R Y).IsHurwitzStable) :
    (Y - X).PosSemidef := by
  obtain ⟨hX_symm, hX_res⟩ := hX
  set KY : Matrix m n ℝ := careGain B R Y
  have hY_id := lyapunov_careClosedLoop_eq_careResidual A B Q hR hY_symm
  have hX_id := lyapunov_feedback_eq_careResidual_add_sq A B Q KY hR hX_symm
  rw [hX_res, zero_add] at hX_id
  have hdiff_lyap : -((careClosedLoop A B R Y)ᵀ * (Y - X) + (Y - X) * careClosedLoop A B R Y) =
      -(careResidual A B R⁻¹ Q Y) + (KY - careGain B R X)ᵀ * R * (KY - careGain B R X) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (careClosedLoop A B R Y)ᵀ * Y + Y * careClosedLoop A B R Y =
        careResidual A B R⁻¹ Q Y - (Q + KYᵀ * R * KY) := by
      have := hY_id; dsimp only [KY]; exact eq_sub_of_add_eq (by simpa only [add_assoc] using this)
    have h2 : (careClosedLoop A B R Y)ᵀ * X + X * careClosedLoop A B R Y =
        (KY - careGain B R X)ᵀ * R * (KY - careGain B R X) - (Q + KYᵀ * R * KY) := by
      rw [careClosedLoop_def]
      exact eq_sub_of_add_eq (by simpa only [add_assoc] using hX_id)
    have h3 : -((careClosedLoop A B R Y)ᵀ * Y - (careClosedLoop A B R Y)ᵀ * X +
          (Y * careClosedLoop A B R Y - X * careClosedLoop A B R Y)) =
        ((careClosedLoop A B R Y)ᵀ * X + X * careClosedLoop A B R Y) -
          ((careClosedLoop A B R Y)ᵀ * Y + Y * careClosedLoop A B R Y) := by abel
    rw [h3, h1, h2]
    abel
  refine hY_hurw.posSemidef_of_lyapunov_nonpos (hY_symm.sub hX_symm) ?_
  rw [hdiff_lyap]
  exact hres.add (posSemidef_transpose_mul_mul (KY - careGain B R X) hR.posSemidef)

/-- **Detectable Riccati Loewner comparison theorem**: if `R.PosDef`, `X` is a stabilizing CARE
solution for `(A, B, R, Cᵀ * C)`, `Y.PosSemidef`,
`(-(careResidual A B R⁻¹ (Cᵀ * C) Y)).PosSemidef`, and `(A, C)` is continuously detectable, then
`(Y - X).PosSemidef`. -/
theorem posSemidef_sub_of_isStabilizingCARE_of_residual_nonpos [Fintype p]
    {A X Y : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hX : IsStabilizingCARE A B R (Cᵀ * C) X) (hY : Y.PosSemidef)
    (hres : (-(careResidual A B R⁻¹ (Cᵀ * C) Y)).PosSemidef)
    (hdet : IsContinuousDetectable A C) :
    (Y - X).PosSemidef :=
  posSemidef_sub_of_isStabilizingCARE_of_isHurwitzStable_residual_nonpos hR hX.1
    hY.isHermitian.isSymm hres
    (isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos hR hY hres hdet)

end CAREStabilizationAndComparison

/-! ### 4. Kleinman–Newton CARE Existence, Positive Definiteness, and Dual Filtering CARE -/

section KleinmanNewtonExistence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Kleinman–Newton closed-loop stabilization step**: if `R.PosDef`, `(A, C)` is continuously
detectable, `P.PosSemidef`, and `(A - B * K)ᵀ * P + P * (A - B * K) + Cᵀ * C + Kᵀ * R * K = 0`,
then the updated closed-loop matrix `A - B * careGain B R P` is Hurwitz stable. -/
theorem kleinman_step_isHurwitzStable [DecidableEq m] [Fintype p]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hR : R.PosDef) (hdet : IsContinuousDetectable A C) (hP : P.PosSemidef)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Cᵀ * C + Kᵀ * R * K = 0) :
    (A - B * careGain B R P).IsHurwitzStable := by
  have hres_eq : -(careResidual A B R⁻¹ (Cᵀ * C) P) =
      (K - careGain B R P)ᵀ * R * (K - careGain B R P) := by
    have hid := lyapunov_feedback_eq_careResidual_add_sq A B (Cᵀ * C) K hR hP.isHermitian.isSymm
    rw [hlyap] at hid
    exact add_eq_zero_iff_neg_eq.mp hid.symm
  have hres_psd : (-(careResidual A B R⁻¹ (Cᵀ * C) P)).PosSemidef := by
    rw [hres_eq]
    exact posSemidef_transpose_mul_mul (K - careGain B R P) hR.posSemidef
  simpa only [careClosedLoop_def] using
    isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos hR hP hres_psd hdet

/-- **Kleinman–Newton Loewner descent step**: if `R.PosDef`, `P` and `P'` are symmetric,
`K' := careGain B R P` makes `A - B * K'` Hurwitz stable, and `P` and `P'` solve the respective
policy-evaluation Lyapunov equations for `K` and `K'`, then `(P - P').PosSemidef`. -/
theorem kleinman_step_posSemidef_sub [DecidableEq m]
    {A Q P P' : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hP : P.IsSymm) (hP' : P'.IsSymm)
    (hK' : (A - B * careGain B R P).IsHurwitzStable)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K = 0)
    (hlyap' : (A - B * careGain B R P)ᵀ * P' + P' * (A - B * careGain B R P) +
      Q + (careGain B R P)ᵀ * R * careGain B R P = 0) :
    (P - P').PosSemidef := by
  set K' : Matrix m n ℝ := careGain B R P
  have hres_eq : -(careResidual A B R⁻¹ Q P) = (K - K')ᵀ * R * (K - K') := by
    have hid := lyapunov_feedback_eq_careResidual_add_sq A B Q K hR hP
    rw [hlyap] at hid
    exact add_eq_zero_iff_neg_eq.mp hid.symm
  have hres_psd : (-(careResidual A B R⁻¹ Q P)).PosSemidef := by
    rw [hres_eq]
    exact posSemidef_transpose_mul_mul (K - K') hR.posSemidef
  have hP_K'_id := lyapunov_careClosedLoop_eq_careResidual A B Q hR hP
  have hdiff_lyap : -((A - B * K')ᵀ * (P - P') + (P - P') * (A - B * K')) =
      -(careResidual A B R⁻¹ Q P) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (A - B * K')ᵀ * P + P * (A - B * K') =
        careResidual A B R⁻¹ Q P - (Q + K'ᵀ * R * K') := by
      rw [careClosedLoop_def] at hP_K'_id
      exact eq_sub_of_add_eq (by simpa only [K', add_assoc] using hP_K'_id)
    have h2 : (A - B * K')ᵀ * P' + P' * (A - B * K') = -(Q + K'ᵀ * R * K') :=
      eq_neg_of_add_eq_zero_left (by simpa only [K', add_assoc] using hlyap')
    have h3 : -((A - B * K')ᵀ * P - (A - B * K')ᵀ * P' + (P * (A - B * K') - P' * (A - B * K'))) =
        ((A - B * K')ᵀ * P' + P' * (A - B * K')) - ((A - B * K')ᵀ * P + P * (A - B * K')) := by abel
    rw [h3, h1, h2]
    abel
  exact hK'.posSemidef_of_lyapunov_nonpos (hP.sub hP') (hdiff_lyap ▸ hres_psd)

/-- **Unified Kleinman–Newton sequence convergence theorem**: for any sequences `Kseq` and `Pseq`
satisfying `Kseq (k + 1) = careGain B R (Pseq k)` and solving the closed-loop Lyapunov equation
with `(Pseq k).PosSemidef` whenever `A - B * Kseq k` is Hurwitz stable, under `R.PosDef`,
`IsContinuousDetectable A C`, and `(A - B * Kseq 0).IsHurwitzStable`, every closed-loop matrix
`A - B * Kseq k` is Hurwitz stable, `Pseq` is Loewner-antitone and positive semidefinite, and
`(Pseq, Kseq)` converges to `(Pstar, careGain B R Pstar)` where `Pstar` is positive semidefinite
and satisfies `IsStabilizingCARE A B R (Cᵀ * C) Pstar`. -/
theorem kleinman_seq_convergence [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    {Kseq : ℕ → Matrix m n ℝ} {Pseq : ℕ → Matrix n n ℝ}
    (hR : R.PosDef) (hdet : IsContinuousDetectable A C)
    (hK₀ : (A - B * Kseq 0).IsHurwitzStable)
    (hK_succ : ∀ k, Kseq (k + 1) = careGain B R (Pseq k))
    (hP_step : ∀ k, (A - B * Kseq k).IsHurwitzStable →
      (Pseq k).PosSemidef ∧
        (A - B * Kseq k)ᵀ * Pseq k + Pseq k * (A - B * Kseq k) +
          Cᵀ * C + (Kseq k)ᵀ * R * Kseq k = 0) :
    (∀ k, (A - B * Kseq k).IsHurwitzStable) ∧
      (∀ k, (Pseq k).PosSemidef) ∧
      (∀ k, (A - B * Kseq k)ᵀ * Pseq k + Pseq k * (A - B * Kseq k) +
        Cᵀ * C + (Kseq k)ᵀ * R * Kseq k = 0) ∧
      (∀ k, (Pseq k - Pseq (k + 1)).PosSemidef) ∧
      ∃ Pstar : Matrix n n ℝ, Pstar.PosSemidef ∧ IsStabilizingCARE A B R (Cᵀ * C) Pstar ∧
        Tendsto Pseq atTop (𝓝 Pstar) ∧ Tendsto Kseq atTop (𝓝 (careGain B R Pstar)) := by
  have hK_hurw : ∀ k, (A - B * Kseq k).IsHurwitzStable := fun k ↦ by
    induction k with
    | zero => exact hK₀
    | succ k ih =>
      obtain ⟨hPk_psd, hPk_lyap⟩ := hP_step k ih
      rw [hK_succ k]
      exact kleinman_step_isHurwitzStable hR hdet hPk_psd hPk_lyap
  have hP_psd : ∀ k, (Pseq k).PosSemidef := fun k ↦ (hP_step k (hK_hurw k)).1
  have hP_lyap : ∀ k, (A - B * Kseq k)ᵀ * Pseq k + Pseq k * (A - B * Kseq k) +
      Cᵀ * C + (Kseq k)ᵀ * R * Kseq k = 0 := fun k ↦ (hP_step k (hK_hurw k)).2
  have hP_anti : ∀ k, (Pseq k - Pseq (k + 1)).PosSemidef := fun k ↦ by
    have hK1 : (A - B * careGain B R (Pseq k)).IsHurwitzStable := by
      rw [← hK_succ k]; exact hK_hurw (k + 1)
    have hlyap1 : (A - B * careGain B R (Pseq k))ᵀ * Pseq (k + 1) +
        Pseq (k + 1) * (A - B * careGain B R (Pseq k)) +
        Cᵀ * C + (careGain B R (Pseq k))ᵀ * R * careGain B R (Pseq k) = 0 := by
      rw [← hK_succ k]; exact hP_lyap (k + 1)
    exact kleinman_step_posSemidef_sub hR (hP_psd k).isHermitian.isSymm
      (hP_psd (k + 1)).isHermitian.isSymm hK1 (hP_lyap k) hlyap1
  obtain ⟨Pstar, hP_lim, -, hPstar_psd⟩ :=
    exists_tendsto_of_posSemidef_antitone_bddBelow (L := 0) hP_anti
      (fun k ↦ by simpa using hP_psd k)
  rw [sub_zero] at hPstar_psd
  have hK_lim_succ : Tendsto (fun k ↦ Kseq (k + 1)) atTop (𝓝 (careGain B R Pstar)) := by
    have hcont : Continuous (fun X : Matrix n n ℝ ↦ R⁻¹ * Bᵀ * X) :=
      continuous_const.matrix_mul continuous_id
    simpa only [Function.comp_def, hK_succ, careGain_def] using (hcont.tendsto Pstar).comp hP_lim
  have hK_lim : Tendsto Kseq atTop (𝓝 (careGain B R Pstar)) :=
    (tendsto_add_atTop_iff_nat 1).mp hK_lim_succ
  have hP_lim_succ : Tendsto (fun k ↦ Pseq (k + 1)) atTop (𝓝 Pstar) :=
    hP_lim.comp (tendsto_add_atTop_nat 1)
  have hlyap_lim :
      (A - B * careGain B R Pstar)ᵀ * Pstar + Pstar * (A - B * careGain B R Pstar) +
        Cᵀ * C + (careGain B R Pstar)ᵀ * R * careGain B R Pstar = 0 := by
    have hcont : Continuous fun p : Matrix m n ℝ × Matrix n n ℝ ↦
        (A - B * p.1)ᵀ * p.2 + p.2 * (A - B * p.1) + Cᵀ * C + p.1ᵀ * R * p.1 := by
      fun_prop
    have hlim := (hcont.tendsto (careGain B R Pstar, Pstar)).comp
      (hK_lim_succ.prodMk_nhds hP_lim_succ)
    exact tendsto_nhds_unique (hlim.congr fun k ↦ hP_lyap (k + 1)) tendsto_const_nhds
  have hcare_res : careResidual A B R⁻¹ (Cᵀ * C) Pstar = 0 := by
    rw [← lyapunov_careClosedLoop_eq_careResidual A B (Cᵀ * C) hR hPstar_psd.isHermitian.isSymm,
      careClosedLoop_def]
    exact hlyap_lim
  have hcare : IsContinuousARE A B R (Cᵀ * C) Pstar := ⟨hPstar_psd.isHermitian.isSymm, hcare_res⟩
  have hcl_hurw : (careClosedLoop A B R Pstar).IsHurwitzStable :=
    isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos hR hPstar_psd
      (by rw [hcare_res, neg_zero]; exact PosSemidef.zero) hdet
  exact ⟨hK_hurw, hP_psd, hP_lyap, hP_anti, Pstar, hPstar_psd, ⟨hcare, hcl_hurw⟩, hP_lim, hK_lim⟩

/-- **Kleinman–Newton existence and uniqueness of the stabilizing CARE solution**: if `R.PosDef`,
`(A, B)` is continuously stabilizable, and `(A, C)` is continuously detectable, then there exists a
unique matrix `P : Matrix n n ℝ` satisfying `P.PosSemidef ∧ IsStabilizingCARE A B R (Cᵀ * C) P`. -/
theorem existsUnique_isStabilizingCARE_of_isContinuousStabilizable [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) (hdet : IsContinuousDetectable A C) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ IsStabilizingCARE A B R (Cᵀ * C) P := by
  obtain ⟨K₀, hK₀⟩ := isContinuousStabilizable_iff_exists_sub.mp hstab
  open scoped MatrixOrder in
  let P_op : Matrix m n ℝ → Matrix n n ℝ := fun K ↦
    infiniteControllabilityGramian (A - B * K)ᵀ (CFC.sqrt (Cᵀ * C + Kᵀ * R * K))
  let Kseq : ℕ → Matrix m n ℝ := fun k ↦ Nat.rec K₀ (fun _ K ↦ careGain B R (P_op K)) k
  let Pseq : ℕ → Matrix n n ℝ := fun k ↦ P_op (Kseq k)
  have hstep : ∀ k, (A - B * Kseq k).IsHurwitzStable →
      (Pseq k).PosSemidef ∧
        (A - B * Kseq k)ᵀ * Pseq k + Pseq k * (A - B * Kseq k) +
          Cᵀ * C + (Kseq k)ᵀ * R * Kseq k = 0 := fun k hK ↦ by
    open scoped MatrixOrder in
    have hQK_psd : (Cᵀ * C + (Kseq k)ᵀ * R * Kseq k).PosSemidef :=
      (posSemidef_transpose_mul_self C).add (posSemidef_transpose_mul_mul (Kseq k) hR.posSemidef)
    have hlyap := hK.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
      (CFC.sqrt (Cᵀ * C + (Kseq k)ᵀ * R * Kseq k))
    rw [transpose_transpose, hQK_psd.sqrt_mul_transpose_sqrt] at hlyap
    refine ⟨posSemidef_infiniteControllabilityGramian _ _, ?_⟩
    change (A - B * Kseq k)ᵀ * P_op (Kseq k) + P_op (Kseq k) * (A - B * Kseq k) +
      Cᵀ * C + (Kseq k)ᵀ * R * Kseq k = 0
    rw [add_assoc, hlyap, neg_add_cancel]
  obtain ⟨-, -, -, -, Pstar, hPstar_psd, hPstar_stab, -, -⟩ :=
    kleinman_seq_convergence (Kseq := Kseq) (Pseq := Pseq) hR hdet hK₀ (fun _ ↦ rfl) hstep
  exact ⟨Pstar, ⟨hPstar_psd, hPstar_stab⟩, fun P ⟨_, hP_stab⟩ ↦
    eq_of_isStabilizingCARE hR.isHermitian.isSymm hP_stab hPstar_stab⟩

/-- **Existence, uniqueness, and strict positive definiteness of the CARE solution under
observability**: if `R.PosDef`, `(A, B)` is continuously stabilizable, and `(A, C)` is observable,
then there exists a unique `P : Matrix n n ℝ` with `P.PosDef ∧ IsContinuousARE A B R (Cᵀ * C) P`,
and this unique `P` is automatically stabilizing (`IsStabilizingCARE A B R (Cᵀ * C) P`). -/
theorem existsUnique_posDef_isContinuousARE_of_isObservable [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : IsContinuousStabilizable A B) (hobs : IsObservable A C) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ IsContinuousARE A B R (Cᵀ * C) P) ∧
      ∀ P : Matrix n n ℝ, P.PosDef → IsContinuousARE A B R (Cᵀ * C) P →
        IsStabilizingCARE A B R (Cᵀ * C) P := by
  have hdet : IsContinuousDetectable A C := hobs.isContinuousDetectable
  obtain ⟨Pstar, ⟨hPstar_psd, hPstar_stab⟩, huniq⟩ :=
    existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab hdet
  have hPstar_pos : Pstar.PosDef := by
    have hlyap_eq := lyapunov_careClosedLoop_eq_careResidual A B (Cᵀ * C) hR
      hPstar_psd.isHermitian.isSymm
    rw [hPstar_stab.1.2, careClosedLoop_def] at hlyap_eq
    have hlyap_psd : (-((A - B * careGain B R Pstar)ᵀ * Pstar +
        Pstar * (A - B * careGain B R Pstar)) -
        (Cᵀ * C + (careGain B R Pstar)ᵀ * R * careGain B R Pstar)).PosSemidef := by
      have h1 : -((A - B * careGain B R Pstar)ᵀ * Pstar +
          Pstar * (A - B * careGain B R Pstar)) =
          Cᵀ * C + (careGain B R Pstar)ᵀ * R * careGain B R Pstar :=
        neg_eq_iff_add_eq_zero.mpr (by simpa only [add_assoc] using hlyap_eq)
      rw [h1, sub_self]
      exact PosSemidef.zero
    have hcl_hurw : (A - B * careGain B R Pstar).IsHurwitzStable := by
      simpa only [careClosedLoop_def] using hPstar_stab.2
    exact posDef_of_isHurwitzStable_sub_mul_lyapunov_of_isObservable
      hR hPstar_psd hcl_hurw hlyap_psd hobs
  have hall_stab : ∀ P : Matrix n n ℝ, P.PosDef → IsContinuousARE A B R (Cᵀ * C) P →
      IsStabilizingCARE A B R (Cᵀ * C) P := fun P hP hcare ↦
    ⟨hcare, isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos hR hP.posSemidef
      (by rw [hcare.2, neg_zero]; exact PosSemidef.zero) hdet⟩
  refine ⟨⟨Pstar, ⟨hPstar_pos, hPstar_stab.1⟩, fun P ⟨hP_pos, hP_care⟩ ↦ ?_⟩, hall_stab⟩
  exact huniq P ⟨hP_pos.posSemidef, hall_stab P hP_pos hP_care⟩

/-- **Dual filtering CARE existence, uniqueness, positive definiteness, and stabilization**: if
`R.PosDef`, `(A, B)` is controllable, and `(A, C)` is continuously detectable, then there exists a
unique `P : Matrix n n ℝ` with `P.PosDef` solving the dual filtering CARE
`A * P + P * Aᵀ - P * Cᵀ * R⁻¹ * C * P + B * Bᵀ = 0`, and its filter error matrix
`A - P * Cᵀ * R⁻¹ * C` is Hurwitz stable. -/
theorem existsUnique_posDef_dualCARE_of_isControllable [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix p p ℝ}
    (hR : R.PosDef) (hctrl : IsControllable A B) (hdet : IsContinuousDetectable A C) :
    (∃! P : Matrix n n ℝ, P.PosDef ∧ A * P + P * Aᵀ - P * Cᵀ * R⁻¹ * C * P + B * Bᵀ = 0) ∧
      ∀ P : Matrix n n ℝ, P.PosDef →
        A * P + P * Aᵀ - P * Cᵀ * R⁻¹ * C * P + B * Bᵀ = 0 →
        (A - P * Cᵀ * R⁻¹ * C).IsHurwitzStable := by
  have hstab' : IsContinuousStabilizable Aᵀ Cᵀ :=
    isContinuousDetectable_iff_isContinuousStabilizable_transpose.mp hdet
  have hobs' : IsObservable Aᵀ Bᵀ :=
    isControllable_iff_isObservable_transpose_field.mp hctrl
  obtain ⟨⟨Pstar, ⟨hPstar_pos, hPstar_care⟩, huniq⟩, hall_stab⟩ :=
    existsUnique_posDef_isContinuousARE_of_isObservable hR hstab' hobs'
  have hres_iff : ∀ P : Matrix n n ℝ,
      careResidual Aᵀ Cᵀ R⁻¹ (Bᵀᵀ * Bᵀ) P =
        A * P + P * Aᵀ - P * Cᵀ * R⁻¹ * C * P + B * Bᵀ := fun P ↦ by
    simp only [careResidual_def, transpose_transpose]
  have hcl_tr : ∀ P : Matrix n n ℝ, P.IsSymm →
      (careClosedLoop Aᵀ Cᵀ R P)ᵀ = A - P * Cᵀ * R⁻¹ * C := fun P hP ↦ by
    rw [careClosedLoop_def, careGain_def, transpose_sub, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, transpose_transpose, transpose_transpose, hP.eq,
      hR.isHermitian.isSymm.inv.eq]
    simp only [Matrix.mul_assoc]
  refine ⟨⟨Pstar, ⟨hPstar_pos, by rw [← hres_iff Pstar]; exact hPstar_care.2⟩,
      fun P ⟨hP_pos, hP_eq⟩ ↦ huniq P ⟨hP_pos, hP_pos.isHermitian.isSymm,
        by rw [hres_iff P]; exact hP_eq⟩⟩, fun P hP_pos hP_eq ↦ ?_⟩
  have hP_care : IsContinuousARE Aᵀ Cᵀ R (Bᵀᵀ * Bᵀ) P :=
    ⟨hP_pos.isHermitian.isSymm, by rw [hres_iff P]; exact hP_eq⟩
  have hstab_cl := (hall_stab P hP_pos hP_care).2.transpose
  rwa [hcl_tr P hP_pos.isHermitian.isSymm] at hstab_cl

end KleinmanNewtonExistence

/-! ### 5. Concrete `Fin 2` Positive and Sharpness Witnesses -/

section FinTwoWitnesses

/- Positive `Fin 2` CARE existence, positivity, and comparison witness: for
`(A, B, C, R) = (I₂, I₂, I₂, I₂)`, the pair is controllable and observable, the unique positive
definite CARE solution is `P_* = (1 + √2) • I₂` (which is stabilizing), and any supersolution
`Y = 3 • I₂` satisfies `(Y - P_*).PosSemidef`. -/
example :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := (1 + Real.sqrt 2 : ℝ) • I2
    let Y : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • I2
    IsControllable I2 I2 ∧ IsObservable I2 I2 ∧
      IsContinuousStabilizable I2 I2 ∧ IsContinuousDetectable I2 I2 ∧
      Pstar.PosDef ∧ IsStabilizingCARE I2 I2 I2 (I2ᵀ * I2) Pstar ∧
      (∃! P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ IsContinuousARE I2 I2 I2 (I2ᵀ * I2) P) ∧
      (Y - Pstar).PosSemidef := by
  intro I2 Pstar Y
  have hobs : IsObservable I2 I2 := by
    rw [isObservable_iff_forall_eq_zero]
    intro x hx
    simpa [I2] using hx 0
  have hctrl : IsControllable I2 I2 := by
    rw [isControllable_iff_isObservable_transpose_field]
    simpa [I2] using hobs
  have hstab : IsContinuousStabilizable I2 I2 := hctrl.isContinuousStabilizable
  have hdet : IsContinuousDetectable I2 I2 := hobs.isContinuousDetectable
  have hR : I2.PosDef := PosDef.one
  have hPstar_pos : Pstar.PosDef := PosDef.one.smul (by positivity)
  have hPstar_stab : IsStabilizingCARE I2 I2 I2 (I2ᵀ * I2) Pstar := by
    simpa [I2, Pstar] using isStabilizingCARE_sqrtTwo_smul_one_fin_two
  have hex : ∃! P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ IsContinuousARE I2 I2 I2 (I2ᵀ * I2) P :=
    (existsUnique_posDef_isContinuousARE_of_isObservable hR hstab hobs).1
  have hY_psd : Y.PosSemidef := (PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).posSemidef
  have hY_res : (-(careResidual I2 I2 I2⁻¹ (I2ᵀ * I2) Y)).PosSemidef := by
    have hcalc : -(careResidual I2 I2 I2⁻¹ (I2ᵀ * I2) Y) = (2 : ℝ) • I2 := by
      rw [careResidual_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [I2, Y] <;> norm_num
    rw [hcalc]
    exact (PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  have hcomp : (Y - Pstar).PosSemidef :=
    posSemidef_sub_of_isStabilizingCARE_of_residual_nonpos hR hPstar_stab hY_psd hY_res hdet
  exact ⟨hctrl, hobs, hstab, hdet, hPstar_pos, hPstar_stab, hex, hcomp⟩

/- Sharpness witness on `Fin 2` separating stabilizability from controllability under spectral
shifts: for `A = -I₂` and `B = [1; 0]`, `(A, B)` is continuously stabilizable yet not
controllable; after shifting to `A + 2 • I₂ = I₂`, `(A + 2 • I₂, B)` is no longer continuously
stabilizable and the shifted CARE with `Q = I₂`, `R = I₁` admits no positive semidefinite
solution. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let Ashift : Matrix (Fin 2) (Fin 2) ℝ := A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    IsContinuousStabilizable A B ∧
      ¬ IsControllable A B ∧
      ¬ IsContinuousStabilizable Ashift B ∧
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef →
        ¬ IsContinuousARE Ashift B (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) P := by
  intro A B Ashift
  have hA_hurw : A.IsHurwitzStable := isHurwitzStable_neg_one
  have hstab : IsContinuousStabilizable A B := hA_hurw.isContinuousStabilizable B
  have hshift_eq : Ashift = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ashift, A] <;> norm_num
  have hnctrl : ¬ IsControllable A B := by
    rw [isControllable_iff_isObservable_transpose_field, isObservable_iff_forall_eq_zero]
    intro h
    let e₁ : Fin 2 → ℝ := Pi.single 1 1
    have he₁ : e₁ = 0 := h e₁ fun k ↦ by
      ext j
      fin_cases j
      have hAt : Aᵀ = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [A]
      rw [hAt, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
      simp [B, e₁]
    exact (one_ne_zero (α := ℝ)) (by simpa [e₁] using congrFun he₁ (1 : Fin 2))
  have hnstab_shift : ¬ IsContinuousStabilizable Ashift B := by
    rw [hshift_eq, isContinuousStabilizable_iff]
    rintro ⟨K, hK⟩
    have hKt : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + B * K)ᵀ.IsHurwitzStable := hK.transpose
    let e₁ : Fin 2 → ℂ := Pi.single 1 1
    have he₁_ne : e₁ ≠ 0 :=
      fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa [e₁] using congrFun h0 (1 : Fin 2))
    have hKt_eig : ((((1 : Matrix (Fin 2) (Fin 2) ℝ) + B * K)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ e₁ =
        (1 : ℂ) • e₁ := by
      ext i
      fin_cases i <;>
        simp [B, e₁, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    have hre := (isHurwitzStable_iff_forall_eigenvector _).mp hKt 1 e₁ he₁_ne hKt_eig
    norm_num at hre
  have hno_psd : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef →
      ¬ IsContinuousARE Ashift B (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) P := by
    intro P hP_psd hcare
    have hdet_shift : IsContinuousDetectable Ashift (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine ⟨-(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_⟩
      have heq : Ashift + (-(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 1 =
          -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hshift_eq, Matrix.mul_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [heq]
      exact isHurwitzStable_neg_one
    have hres_psd :
        (-(careResidual Ashift B (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
          ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) P)).PosSemidef := by
      have h0 : careResidual Ashift B (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
          ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) P = 0 := by
        simpa [transpose_one, Matrix.mul_one] using hcare.2
      rw [h0, neg_zero]
      exact PosSemidef.zero
    have hcl_hurw : (careClosedLoop Ashift B (1 : Matrix (Fin 1) (Fin 1) ℝ) P).IsHurwitzStable :=
      isHurwitzStable_careClosedLoop_of_posSemidef_residual_nonpos PosDef.one hP_psd hres_psd
        hdet_shift
    exact hnstab_shift ⟨-careGain B (1 : Matrix (Fin 1) (Fin 1) ℝ) P, by
      simpa only [careClosedLoop_def, Matrix.mul_neg, sub_eq_add_neg] using hcl_hurw⟩
  exact ⟨hstab, hnctrl, hnstab_shift, hno_psd⟩

end FinTwoWitnesses

end Matrix
