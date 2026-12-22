/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.KarlsonWalden

/-!
# Sketched Karlson–Waldén Estimators and Subspace-Embedding Bounds

Sketched single-right-hand-side Karlson–Waldén backward-error estimator
`Matrix.sketchedKarlsonWaldenVec`, its variational Rayleigh-quotient characterization
`Matrix.sketchedKarlsonWaldenVec_eq_sSup`, and multiplicative `(1 ± η)⁻¹` comparison bounds under
`η`-subspace embeddings (`Matrix.sketchedKarlsonWaldenVec_bounds_of_embedding`).

## Main definitions

- `Matrix.sketchedKarlsonWaldenVec`: sketched single-right-hand-side Karlson–Waldén backward-error
  estimator `‖(CFC.sqrt ((S * A)ᵀ * (S * A) + ‖r‖₂² • 1))⁻¹ *ᵥ (Aᵀ *ᵥ r)‖₂`.

## Main results

- `Matrix.sketchedKarlsonWaldenVec_def`, `Matrix.sketchedKarlsonWaldenVec_nonneg`: definitional
  identity and nonnegativity.
- `Matrix.sketchedKarlsonWaldenVec_one`, `Matrix.sketchedKarlsonWaldenVec_zero_rhs`: identity
  sketch specialization to `Matrix.karlsonWaldenVec` and vanishing at `r = 0`.
- `Matrix.sketchedKarlsonWaldenVec_eq_sSup`: variational Rayleigh-quotient formula.
- `Matrix.sketchedKarlsonWaldenVec_bounds_of_embedding`: two-sided `(1 ± η)⁻¹` comparison bounds
  under an `η`-subspace embedding for `A`.

## References

- R. Karlson and B. Waldén, *Estimation of optimal backward perturbation bounds for the linear
  least squares problem*, BIT Numerical Mathematics **37** (1997), 862–869,
  `doi:10.1007/bf02510356`.
- N. Halko, P.-G. Martinsson, and J. A. Tropp, *Finding structure with randomness: probabilistic
  algorithms for constructing approximate matrix decompositions*, SIAM Review **53** (2011),
  no. 2, 217–288, `doi:10.1137/090771806`.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, Philadelphia, PA,
  2002, `doi:10.1137/1.9780898718027`.
- Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, Philadelphia, PA, 1996,
  `doi:10.1137/1.9781611971484`.
* Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward
  Error*, arXiv:2605.09211 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-- Sketched single-right-hand-side Karlson–Waldén estimator:
`‖WithLp.toLp 2 ((CFC.sqrt ((S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ (Aᵀ *ᵥ r))‖`.
-/
@[expose]
noncomputable def sketchedKarlsonWaldenVec {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ) : ℝ :=
  ‖WithLp.toLp 2
    ((CFC.sqrt ((S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ (Aᵀ *ᵥ r))‖

/-- Definitional formula for `Matrix.sketchedKarlsonWaldenVec`. -/
theorem sketchedKarlsonWaldenVec_def {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ) :
    sketchedKarlsonWaldenVec A r S =
      ‖WithLp.toLp 2
        ((CFC.sqrt ((S * A)ᵀ * (S * A) + (‖WithLp.toLp 2 r‖ ^ 2) • 1))⁻¹ *ᵥ
          (Aᵀ *ᵥ r))‖ := rfl

/-- Nonnegativity of `Matrix.sketchedKarlsonWaldenVec`. -/
theorem sketchedKarlsonWaldenVec_nonneg {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ) :
    0 ≤ sketchedKarlsonWaldenVec A r S :=
  norm_nonneg _

/-- With the identity sketch `S = 1`, `Matrix.sketchedKarlsonWaldenVec` recovers
`Matrix.karlsonWaldenVec`. -/
@[simp, grind =]
theorem sketchedKarlsonWaldenVec_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) :
    sketchedKarlsonWaldenVec A r (1 : Matrix m m ℝ) = karlsonWaldenVec A r := by
  rw [sketchedKarlsonWaldenVec_def, Matrix.one_mul, karlsonWaldenVec_eq_cfcSqrt]

/-- When `r = 0`, `Matrix.sketchedKarlsonWaldenVec A 0 S = 0`. -/
@[simp, grind =]
theorem sketchedKarlsonWaldenVec_zero_rhs {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (S : Matrix s m ℝ) :
    sketchedKarlsonWaldenVec A 0 S = 0 := by
  rw [sketchedKarlsonWaldenVec_def, mulVec_zero, mulVec_zero, WithLp.toLp_zero, norm_zero]

/-- Variational Rayleigh-quotient formula for `Matrix.sketchedKarlsonWaldenVec`:
`sketchedKarlsonWaldenVec A r S =
sup_{‖p‖₂ = 1} |p ⬝ᵥ (Aᵀ *ᵥ r)| / √(‖S *ᵥ (A *ᵥ p)‖₂ ^ 2 + ‖r‖₂ ^ 2)`. -/
theorem sketchedKarlsonWaldenVec_eq_sSup {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ) :
    sketchedKarlsonWaldenVec A r S =
      sSup {x : ℝ | ∃ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
        x = |dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)} := by
  have hG : ((S * A)ᵀ * (S * A)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (S * A)
  have hquad : ∀ p : n → ℝ,
      dotProduct p (((S * A)ᵀ * (S * A)) *ᵥ p) = ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ^ 2 := by
    intro p
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      ← mulVec_mulVec, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hr0 : ‖WithLp.toLp 2 r‖ = 0 → Aᵀ *ᵥ r = 0 := fun h0 ↦ by
    have hr : r = 0 := by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp h0)
    rw [hr, mulVec_zero]
  rw [sketchedKarlsonWaldenVec_def,
    cfcSqrt_inv_mulVec_norm_eq_sSup hG (norm_nonneg (WithLp.toLp 2 r)) hr0]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩ <;> rw [hquad]

private lemma rayleigh_quotient_bounds_of_embedding {a b sa c η : ℝ}
    (hb : 0 < b) (hsa : 0 ≤ sa) (hc : 0 ≤ c) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hlo : (1 - η) * a ≤ sa) (hhi : sa ≤ (1 + η) * a) :
    (1 + η)⁻¹ * (c / Real.sqrt (a ^ 2 + b ^ 2)) ≤ c / Real.sqrt (sa ^ 2 + b ^ 2) ∧
      c / Real.sqrt (sa ^ 2 + b ^ 2) ≤ (1 - η)⁻¹ * (c / Real.sqrt (a ^ 2 + b ^ 2)) := by
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hden1 : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb))
  have hden2 : 0 < Real.sqrt (sa ^ 2 + b ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb))
  have hupper_den : Real.sqrt (sa ^ 2 + b ^ 2) ≤ (1 + η) * Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq h1p.le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hsa2 : sa ^ 2 ≤ (1 + η) ^ 2 * a ^ 2 := by
      calc sa ^ 2 ≤ ((1 + η) * a) ^ 2 := pow_le_pow_left₀ hsa hhi 2
        _ = (1 + η) ^ 2 * a ^ 2 := by ring
    have hb2 : b ^ 2 ≤ (1 + η) ^ 2 * b ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg b) (by nlinarith)
    linarith
  have hlower_den : (1 - η) * Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (sa ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq h1m.le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hsa2 : (1 - η) ^ 2 * a ^ 2 ≤ sa ^ 2 := by
      calc (1 - η) ^ 2 * a ^ 2 = ((1 - η) * a) ^ 2 := by ring
        _ ≤ sa ^ 2 := pow_le_pow_left₀ (by nlinarith) hlo 2
    have hb2 : (1 - η) ^ 2 * b ^ 2 ≤ b ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg b) (by nlinarith)
    linarith
  constructor
  · rw [inv_mul_eq_div, div_div, mul_comm _ (1 + η),
      div_le_div_iff₀ (mul_pos h1p hden1) hden2]
    exact mul_le_mul_of_nonneg_left hupper_den hc
  · rw [inv_mul_eq_div, div_div, mul_comm _ (1 - η),
      div_le_div_iff₀ hden2 (mul_pos h1m hden1)]
    exact mul_le_mul_of_nonneg_left hlower_den hc

private lemma bddAbove_karlsonWaldenVec_set {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {r : m → ℝ} (hrpos : 0 < ‖WithLp.toLp 2 r‖) :
    BddAbove {x : ℝ | ∃ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
      x = |dotProduct p (Aᵀ *ᵥ r)| /
        Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)} := by
  refine ⟨‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / ‖WithLp.toLp 2 r‖, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hden : ‖WithLp.toLp 2 r‖ ≤
      Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hnum : |dotProduct p (Aᵀ *ᵥ r)| ≤ ‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ := by
    have hin : |dotProduct p (Aᵀ *ᵥ r)| =
        |⟪WithLp.toLp 2 p, WithLp.toLp 2 (Aᵀ *ᵥ r)⟫_ℝ| := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hin]
    simpa only [hp, one_mul] using
      abs_real_inner_le_norm (WithLp.toLp 2 p) (WithLp.toLp 2 (Aᵀ *ᵥ r))
  exact div_le_div₀ (norm_nonneg _) hnum hrpos hden

/-- **Subspace-embedding comparison bound for `Matrix.sketchedKarlsonWaldenVec`**: if `S` is an
`η`-subspace embedding for `A` (`0 ≤ η < 1` and `(1 - η) * ‖A *ᵥ p‖ ≤ ‖S *ᵥ (A *ᵥ p)‖ ≤
(1 + η) * ‖A *ᵥ p‖`), then
`(1 + η)⁻¹ * karlsonWaldenVec A r ≤ sketchedKarlsonWaldenVec A r S ≤
(1 - η)⁻¹ * karlsonWaldenVec A r`. -/
theorem sketchedKarlsonWaldenVec_bounds_of_embedding {s m n : Type*} [Fintype s] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (r : m → ℝ) (S : Matrix s m ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hS_lo : ∀ p : n → ℝ, (1 - η) * ‖WithLp.toLp 2 (A *ᵥ p)‖ ≤ ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖)
    (hS_hi : ∀ p : n → ℝ, ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ≤ (1 + η) * ‖WithLp.toLp 2 (A *ᵥ p)‖) :
    (1 + η)⁻¹ * karlsonWaldenVec A r ≤ sketchedKarlsonWaldenVec A r S ∧
      sketchedKarlsonWaldenVec A r S ≤ (1 - η)⁻¹ * karlsonWaldenVec A r := by
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · -- Step 1: Establish positivity of `‖r‖₂`, `1 - η`, and `1 + η`, plus pointwise bounds.
    have hrpos : 0 < ‖WithLp.toLp 2 r‖ :=
      norm_pos_iff.mpr fun h0 ↦ hr0 (by simpa using congrArg WithLp.ofLp h0)
    have h1m : 0 < 1 - η := sub_pos.mpr hη1
    have h1p : 0 < 1 + η := by linarith
    have hpoint : ∀ p : n → ℝ,
        (1 + η)⁻¹ * (|dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)) ≤
        |dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) ∧
        |dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2) ≤
        (1 - η)⁻¹ * (|dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (A *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)) :=
      fun p ↦ rayleigh_quotient_bounds_of_embedding hrpos (norm_nonneg _) (abs_nonneg _)
        hη0 hη1 (hS_lo p) (hS_hi p)
    -- Step 2: Bound the unsketched and sketched Rayleigh sets from above.
    have hbdd1 := bddAbove_karlsonWaldenVec_set A hrpos
    have hbdd2 : BddAbove {x : ℝ | ∃ p : n → ℝ, ‖WithLp.toLp 2 p‖ = 1 ∧
        x = |dotProduct p (Aᵀ *ᵥ r)| /
          Real.sqrt (‖WithLp.toLp 2 (S *ᵥ (A *ᵥ p))‖ ^ 2 + ‖WithLp.toLp 2 r‖ ^ 2)} := by
      refine ⟨(1 - η)⁻¹ * karlsonWaldenVec A r, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (hpoint p).2.trans (mul_le_mul_of_nonneg_left
        (le_csSup hbdd1 ⟨p, hp, rfl⟩) (inv_nonneg.mpr h1m.le))
    -- Step 3: Pass to `sSup` in both directions.
    have hskw_nn : 0 ≤ sketchedKarlsonWaldenVec A r S := sketchedKarlsonWaldenVec_nonneg A r S
    rw [karlsonWaldenVec_def, sketchedKarlsonWaldenVec_eq_sSup]
    rw [sketchedKarlsonWaldenVec_eq_sSup] at hskw_nn
    constructor
    · rw [← le_div_iff₀' (inv_pos.mpr h1p), div_inv_eq_mul, mul_comm]
      refine Real.sSup_le ?_ (mul_nonneg h1p.le hskw_nn)
      rintro _ ⟨p, hp, rfl⟩
      have h1 := (hpoint p).1
      rw [← le_div_iff₀' (inv_pos.mpr h1p), div_inv_eq_mul, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (le_csSup hbdd2 ⟨p, hp, rfl⟩) h1p.le)
    · refine Real.sSup_le ?_
        (mul_nonneg (inv_nonneg.mpr h1m.le) (karlsonWaldenVec_nonneg A r))
      rintro _ ⟨p, hp, rfl⟩
      exact (hpoint p).2.trans (mul_le_mul_of_nonneg_left
        (le_csSup hbdd1 ⟨p, hp, rfl⟩) (inv_nonneg.mpr h1m.le))

end Matrix
