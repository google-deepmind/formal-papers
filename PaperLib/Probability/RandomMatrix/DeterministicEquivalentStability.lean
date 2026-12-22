module

public import PaperLib.Probability.RandomMatrix.DeterministicEquivalent

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stability, Rank-One Resolvents, and Operator-Norm Bounds for Deterministic Equivalents

Rank-one Sherman--Morrison resolvent stability bounds, Loewner and operator-norm bounds for
shifted positive-semidefinite resolvents, and perturbation stability of the deterministic-equivalent
fixed-point system (`ProbabilityTheory.detEquivResolvent` and
`ProbabilityTheory.detEquivFixedPoint`), proved entirely under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.posDef_add_ofReal_smul_one`,
  `PaperLib.ProbabilityTheory.isUnit_add_ofReal_smul_one`,
  `PaperLib.ProbabilityTheory.opNorm_inv_add_ofReal_smul_one_le`,
  `PaperLib.ProbabilityTheory.inv_add_ofReal_smul_one_le_inv_smul_one`: positivity, invertibility,
  Euclidean operator-norm bound, and Loewner bound for `(A + σ² I)⁻¹`.
* `PaperLib.ProbabilityTheory.re_dotProduct_inv_posDef_mulVec_nonneg`,
  `PaperLib.ProbabilityTheory.im_dotProduct_inv_posDef_mulVec_eq_zero`,
  `PaperLib.ProbabilityTheory.re_dotProduct_inv_sq_posDef_le`: quadratic-form properties and
  squared-resolvent domination.
* `PaperLib.ProbabilityTheory.one_add_mul_dotProduct_inv_posDef_ne_zero`,
  `PaperLib.ProbabilityTheory.norm_one_add_mul_dotProduct_inv_posDef_ge_one`,
  `PaperLib.ProbabilityTheory.inv_add_smul_vecMulVec_posDef`,
  `PaperLib.ProbabilityTheory.vecMulVec_mul_inv_add_smul_vecMulVec_posDef`,
  `PaperLib.ProbabilityTheory.norm_trace_mul_inv_sub_rankOne_le`,
  `PaperLib.ProbabilityTheory.norm_trace_mul_inv_sub_rankOne_replace_le`: positive-definite
  rank-one Sherman--Morrison identities and trace perturbation bounds.
* `PaperLib.ProbabilityTheory.detEquivResolvent_opNorm_le`,
  `PaperLib.ProbabilityTheory.detEquivFixedPoint_le_of_opNorm_le`,
  `PaperLib.ProbabilityTheory.norm_normalized_trace_mul_detEquivResolvent_sub_le`,
  `PaperLib.ProbabilityTheory.detEquivFixedPoint_dist_le`: operator-norm bounds and fixed-point
  stability for the deterministic-equivalent system.

## References

* J. Hoydis, S. ten Brink, and M. Debbah, *Massive MIMO in the UL/DL of Cellular Networks: How Many
  Antennas Do We Need?*, IEEE Journal on Selected Areas in Communications 31(2) (2013), 160--171.
* S. Wagner, R. Couillet, M. Debbah, and D. T. M. Slock, *Large System Analysis of Linear Precoding
  in Correlated MISO Broadcast Channels Under Limited Feedback*, IEEE Transactions on Information
  Theory 58(7) (2012), 4509--4537.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013).
* Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, et
  al., *Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware
  Impairments*, arXiv:2107.02626 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ProbabilityTheory Matrix
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.ProbabilityTheory

/-! ### 1. Positivity, Operator-Norm, and Loewner Bounds for Shifted Resolvents -/

private lemma ofReal_smul_eq_real_smul {n : Type*} (c : ℝ) (A : Matrix n n ℂ) :
    (c : ℂ) • A = c • A := by
  ext i j
  simp [Complex.real_smul]

private lemma posDef_ofReal_smul_one {n : Type*} [DecidableEq n]
    {c : ℝ} (hc : 0 < c) : ((c : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
  rw [ofReal_smul_eq_real_smul]
  exact Matrix.PosDef.one.smul hc

private lemma posSemidef_ofReal_smul {n : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  rw [ofReal_smul_eq_real_smul]
  exact hA.smul hc

private lemma posSemidef_sum {ι n : Type*} (s : Finset ι)
    {A : ι → Matrix n n ℂ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hA a (by simp)).add (ih fun i hi ↦ hA i (by simp [hi]))

/-- Adding a positive real scalar multiple of the identity to a positive semidefinite complex
matrix yields a positive definite matrix. -/
theorem posDef_add_ofReal_smul_one {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    (A + (σSq : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
  rw [add_comm]
  exact (posDef_ofReal_smul_one hσ).add_posSemidef hA

/-- Adding a positive real scalar multiple of the identity to a positive semidefinite complex
matrix yields an invertible matrix. -/
theorem isUnit_add_ofReal_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    IsUnit (A + (σSq : ℂ) • (1 : Matrix n n ℂ)) :=
  (posDef_add_ofReal_smul_one hA hσ).isUnit

/-- Euclidean operator-norm bound `‖(A + σ² I)⁻¹‖ ≤ σ⁻²` for positive semidefinite `A` and
`σ² > 0`. -/
theorem opNorm_inv_add_ofReal_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A + (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹‖ ≤ σSq⁻¹ := by
  set X : Matrix n n ℂ := A + (σSq : ℂ) • (1 : Matrix n n ℂ)
  have hX_pd : X.PosDef := posDef_add_ofReal_smul_one hA hσ
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun w ↦ ?_
  set v : EuclideanSpace ℂ n := Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹ w
  have hXv : Matrix.toEuclideanCLM (𝕜 := ℂ) A v + (σSq : ℂ) • v = w := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) X v = w := by
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) X * Matrix.toEuclideanCLM (𝕜 := ℂ) X⁻¹) w = w
      rw [← map_mul, Matrix.mul_nonsing_inv _ hX_pd.det_pos.ne'.isUnit, map_one]
      rfl
    simpa only [X, map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self] using h1
  have hAv_nn : 0 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re := by
    rw [show ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]
    exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v.ofLp)).1
  have hinner :
      (⟪v, w⟫_ℂ).re = (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ).re + σSq * ‖v‖ ^ 2 := by
    rw [← hXv, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hsq : σSq * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w‖ := by
    linarith [(Complex.re_le_norm _).trans (norm_inner_le_norm v w)]
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    exact mul_nonneg (inv_nonneg.mpr hσ.le) (norm_nonneg w)
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    exact (le_inv_mul_iff₀ hσ).mpr (by nlinarith)

/-- Loewner upper bound `(A + σ² I)⁻¹ ≤ σ⁻² I` for positive semidefinite `A` and `σ² > 0`. -/
theorem inv_add_ofReal_smul_one_le_inv_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) :
    (A + (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹ ≤ ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have hle : ((σSq : ℂ) • (1 : Matrix n n ℂ)) ≤ A + (σSq : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Matrix.le_iff, add_sub_cancel_right]
    exact hA
  have hinv : (((σSq : ℝ) : ℂ) • (1 : Matrix n n ℂ))⁻¹ =
      ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]
  rw [← hinv]
  exact (posDef_ofReal_smul_one hσ).inv_le_inv hle

/-! ### 2. Quadratic Forms and Rank-One Sherman--Morrison Stability -/

/-- The real part of the trace `tr(A * B)` is nonnegative for positive semidefinite complex
matrices `A` and `B`. -/
theorem re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  classical
  have hS : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hSS : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace = (CFC.sqrt B * A * CFC.sqrt B).trace := by
    conv_lhs => rw [← hSS]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hsq : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa [hS, Matrix.mul_assoc] using hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [htr, Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hsq.diag_nonneg (i := i))).1

/-- The imaginary part of the trace `tr(A * B)` vanishes for positive semidefinite complex matrices
`A` and `B`. -/
theorem im_trace_mul_eq_zero_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.isHermitian.eq,
      hA.isHermitian.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The real part of the quadratic form `uᴴ P⁻¹ u` is nonnegative for positive definite `P`. -/
theorem re_dotProduct_inv_posDef_mulVec_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) (u : n → ℂ) :
    0 ≤ (star u ⬝ᵥ (P⁻¹ *ᵥ u)).re :=
  (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP.inv.posSemidef).2 u)).1

/-- The imaginary part of the quadratic form `uᴴ P⁻¹ u` vanishes for positive definite `P`. -/
theorem im_dotProduct_inv_posDef_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) (u : n → ℂ) :
    (star u ⬝ᵥ (P⁻¹ *ᵥ u)).im = 0 :=
  ((Complex.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP.inv.posSemidef).2 u)).2).symm

/-- Quadratic form bound `uᴴ R₀² u ≤ σ⁻² uᴴ R₀ u` for `R₀ = (A + σ² I)⁻¹` with `A ≥ 0` and
`σ² > 0`. -/
theorem re_dotProduct_inv_sq_posDef_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {σSq : ℝ} (hσ : 0 < σSq) (u : n → ℂ) :
    let R₀ := (A + (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹
    (star u ⬝ᵥ ((R₀ * R₀) *ᵥ u)).re ≤ σSq⁻¹ * (star u ⬝ᵥ (R₀ *ᵥ u)).re := by
  intro R₀
  have hR₀_pd : R₀.PosDef := (posDef_add_ofReal_smul_one hA hσ).inv
  set S : Matrix n n ℂ := CFC.sqrt R₀
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R₀)).isHermitian.eq
  have hSS : S * S = R₀ := CFC.sqrt_mul_sqrt_self R₀ hR₀_pd.posSemidef.nonneg
  have hSRS : Sᴴ * R₀ * S = R₀ * R₀ := by
    rw [hS_herm, ← hSS]
    simp only [Matrix.mul_assoc]
  have hS_mul : Sᴴ * S = R₀ := by rw [hS_herm, hSS]
  have hquad : star u ⬝ᵥ ((R₀ * R₀) *ᵥ u) = star (S *ᵥ u) ⬝ᵥ (R₀ *ᵥ (S *ᵥ u)) := by
    rw [← hSRS, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hself : star u ⬝ᵥ (R₀ *ᵥ u) = star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
    rw [← hS_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hle := inv_add_ofReal_smul_one_le_inv_smul_one hA hσ
  have hdiff := (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hle)).2 (S *ᵥ u))).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hdiff
  rw [hquad, hself]
  linarith

/-- For positive definite `P` and `c ≥ 0`, `‖1 + c * (uᴴ P⁻¹ u)‖ ≥ 1`. -/
theorem norm_one_add_mul_dotProduct_inv_posDef_ge_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℂ) :
    1 ≤ ‖1 + (c : ℂ) * (star u ⬝ᵥ (P⁻¹ *ᵥ u))‖ := by
  have hre : 0 ≤ (star u ⬝ᵥ (P⁻¹ *ᵥ u)).re := re_dotProduct_inv_posDef_mulVec_nonneg hP u
  have hre1 : 1 ≤ (1 + (c : ℂ) * (star u ⬝ᵥ (P⁻¹ *ᵥ u))).re := by
    rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    nlinarith
  exact hre1.trans (Complex.re_le_norm _)

/-- For positive definite `P` and `c ≥ 0`, `1 + c * (uᴴ P⁻¹ u) ≠ 0`. -/
theorem one_add_mul_dotProduct_inv_posDef_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℂ) :
    1 + (c : ℂ) * (star u ⬝ᵥ (P⁻¹ *ᵥ u)) ≠ 0 := by
  intro h0
  have h1 := norm_one_add_mul_dotProduct_inv_posDef_ge_one hP hc u
  rw [h0, norm_zero] at h1
  linarith

/-- Positive-definite Sherman--Morrison formula for `(P + c u uᴴ)⁻¹` when `P > 0` and `c ≥ 0`. -/
theorem inv_add_smul_vecMulVec_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℂ) :
    (P + (c : ℂ) • Matrix.vecMulVec u (star u))⁻¹ =
      P⁻¹ - ((c : ℂ) / (1 + (c : ℂ) * (star u ⬝ᵥ (P⁻¹ *ᵥ u)))) •
        Matrix.vecMulVec (P⁻¹ *ᵥ u) (star u ᵥ* P⁻¹) :=
  Matrix.sherman_morrison_inv_add_smul_vecMulVec hP.isUnit (c : ℂ)
    (one_add_mul_dotProduct_inv_posDef_ne_zero hP hc u)

/-- Rank-one push-through identity `u uᴴ (P + c u uᴴ)⁻¹ = (1 + c uᴴ P⁻¹ u)⁻¹ u uᴴ P⁻¹`. -/
theorem vecMulVec_mul_inv_add_smul_vecMulVec_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℂ) :
    Matrix.vecMulVec u (star u) * (P + (c : ℂ) • Matrix.vecMulVec u (star u))⁻¹ =
      (1 + (c : ℂ) * (star u ⬝ᵥ (P⁻¹ *ᵥ u)))⁻¹ • (Matrix.vecMulVec u (star u) * P⁻¹) := by
  set q : ℂ := star u ⬝ᵥ (P⁻¹ *ᵥ u)
  set d : ℂ := 1 + (c : ℂ) * q
  have hd : d ≠ 0 := one_add_mul_dotProduct_inv_posDef_ne_zero hP hc u
  have hmul :
      Matrix.vecMulVec u (star u) * Matrix.vecMulVec (P⁻¹ *ᵥ u) (star u ᵥ* P⁻¹) =
        q • (Matrix.vecMulVec u (star u) * P⁻¹) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, q,
      dotProduct, Matrix.vecMul]
    calc ∑ k : n, u i * star u k * ((P⁻¹ *ᵥ u) k * ∑ l : n, star u l * P⁻¹ l j)
        = (∑ k : n, star u k * (P⁻¹ *ᵥ u) k) * (u i * ∑ l : n, star u l * P⁻¹ l j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k : n, star u k * (P⁻¹ *ᵥ u) k) * ∑ k : n, u i * star u k * P⁻¹ k j := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcoef : (1 : ℂ) - ((c : ℂ) / d) * q = d⁻¹ := by
    dsimp only [d] at hd ⊢
    field_simp
    ring
  rw [inv_add_smul_vecMulVec_posDef hP hc u, Matrix.mul_sub, Matrix.mul_smul, hmul, smul_smul]
  nth_rewrite 1 [← one_smul ℂ (Matrix.vecMulVec u (star u) * P⁻¹)]
  rw [← sub_smul, hcoef]

private lemma trace_mul_vecMulVec_star {n : Type*} [Fintype n]
    (W : Matrix n n ℂ) (v : n → ℂ) :
    (W * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (W *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one trace perturbation bound for shifted positive-semidefinite resolvents. -/
theorem norm_trace_mul_inv_sub_rankOne_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {σSq c : ℝ} (hσ : 0 < σSq) (hc : 0 ≤ c)
    (u : n → ℂ) (W : Matrix n n ℂ) :
    ‖(W * ((A + (c : ℂ) • Matrix.vecMulVec u (star u) + (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹ -
      (A + (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * σSq⁻¹ := by
  set P : Matrix n n ℂ := A + (σSq : ℂ) • (1 : Matrix n n ℂ)
  have hP : P.PosDef := posDef_add_ofReal_smul_one hA hσ
  set q : ℂ := star u ⬝ᵥ (P⁻¹ *ᵥ u)
  have hq_re : 0 ≤ q.re := re_dotProduct_inv_posDef_mulVec_nonneg hP u
  have hq_im : q.im = 0 := im_dotProduct_inv_posDef_mulVec_eq_zero hP u
  have hq_eq : q = (q.re : ℂ) := Complex.ext rfl hq_im
  set v : n → ℂ := P⁻¹ *ᵥ u
  have hv_star : star u ᵥ* P⁻¹ = star v := by
    rw [show v = P⁻¹ *ᵥ u from rfl, Matrix.star_mulVec, hP.inv.isHermitian.eq]
  have hsub : (A + (c : ℂ) • Matrix.vecMulVec u (star u) + (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹ -
      P⁻¹ = (-((c : ℂ) / (1 + (c : ℂ) * q))) • Matrix.vecMulVec v (star v) := by
    rw [add_right_comm, inv_add_smul_vecMulVec_posDef hP hc u, hv_star, sub_sub_cancel_left,
      neg_smul]
  rw [hsub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_neg,
    trace_mul_vecMulVec_star W v]
  have hden : 0 < 1 + c * q.re := by nlinarith
  have hcoef_eq : (c : ℂ) / (1 + (c : ℂ) * q) = ((c / (1 + c * q.re) : ℝ) : ℂ) := by
    rw [hq_eq]
    push_cast
    rfl
  have hcoef_norm : ‖(c : ℂ) / (1 + (c : ℂ) * q)‖ = c / (1 + c * q.re) := by
    rw [hcoef_eq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc hden.le)]
  set ve : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hquad_norm : ‖star v ⬝ᵥ (W *ᵥ v)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * ‖ve‖ ^ 2 := by
    have hinner : star v ⬝ᵥ (W *ᵥ v) = ⟪ve, Matrix.toEuclideanCLM (𝕜 := ℂ) W ve⟫_ℂ := by
      simp [ve, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans_eq
        (by ring))
  have hve_sq : ‖ve‖ ^ 2 ≤ σSq⁻¹ * q.re := by
    have hid : ⟪ve, ve⟫_ℂ = star v ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h1 : ((‖ve‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
      rw [← hid, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : ‖ve‖ ^ 2 = (star v ⬝ᵥ v).re := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re h1
    have h3 : star v ⬝ᵥ v = star u ⬝ᵥ ((P⁻¹ * P⁻¹) *ᵥ u) := by
      rw [← hv_star, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    rw [h2, h3]
    exact re_dotProduct_inv_sq_posDef_le hA hσ u
  have hfrac : (c * q.re) / (1 + c * q.re) ≤ 1 := (div_le_one hden).mpr (by linarith)
  calc ‖(c : ℂ) / (1 + (c : ℂ) * q)‖ * ‖star v ⬝ᵥ (W *ᵥ v)‖
      ≤ (c / (1 + c * q.re)) * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * (σSq⁻¹ * q.re)) := by
        rw [hcoef_norm]
        exact mul_le_mul_of_nonneg_left
          (hquad_norm.trans (mul_le_mul_of_nonneg_left hve_sq (norm_nonneg _)))
          (div_nonneg hc hden.le)
    _ = (‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * σSq⁻¹) * ((c * q.re) / (1 + c * q.re)) := by
        ring
    _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * σSq⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * σSq⁻¹ := mul_one _

/-- Rank-one replacement trace perturbation bound for shifted positive-semidefinite resolvents. -/
theorem norm_trace_mul_inv_sub_rankOne_replace_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {σSq c : ℝ} (hσ : 0 < σSq) (hc : 0 ≤ c)
    (u u' : n → ℂ) (W : Matrix n n ℂ) :
    ‖(W * ((A + (c : ℂ) • Matrix.vecMulVec u (star u) + (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹ -
      (A + (c : ℂ) • Matrix.vecMulVec u' (star u') +
        (σSq : ℂ) • (1 : Matrix n n ℂ))⁻¹)).trace‖ ≤
      2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * σSq⁻¹ := by
  set P : Matrix n n ℂ := A + (σSq : ℂ) • (1 : Matrix n n ℂ)
  set X : Matrix n n ℂ := A + (c : ℂ) • Matrix.vecMulVec u (star u) + (σSq : ℂ) • 1
  set X' : Matrix n n ℂ := A + (c : ℂ) • Matrix.vecMulVec u' (star u') + (σSq : ℂ) • 1
  have hsplit : (W * (X⁻¹ - X'⁻¹)).trace =
      (W * (X⁻¹ - P⁻¹)).trace - (W * (X'⁻¹ - P⁻¹)).trace := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub]
    congr 2
    abel
  rw [hsplit]
  have h1 := norm_trace_mul_inv_sub_rankOne_le hA hσ hc u W
  have h2 := norm_trace_mul_inv_sub_rankOne_le hA hσ hc u' W
  linarith [norm_sub_le (W * (X⁻¹ - P⁻¹)).trace (W * (X'⁻¹ - P⁻¹)).trace]

/-! ### 3. Deterministic-Equivalent Resolvent and Fixed-Point Stability -/

private lemma detEquivBase_posSemidef {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (he : ∀ i, 0 ≤ e i) :
    ((((1 / (M : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, (((1 / (1 + e i) : ℝ) : ℂ) • R i)) +
      S).PosSemidef :=
  (posSemidef_ofReal_smul (by positivity)
    (posSemidef_sum Finset.univ fun i _ ↦
      posSemidef_ofReal_smul (by have := he i; positivity) (hR i))).add hS

/-- Operator-norm bound `‖T(e)‖ ≤ σ⁻²` for the deterministic-equivalent resolvent. -/
theorem detEquivResolvent_opNorm_le {M K : ℕ} {R : Fin K → Matrix (Fin M) (Fin M) ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} {σSq : ℝ} {e : Fin K → ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    (he : ∀ i, 0 ≤ e i) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (detEquivResolvent R S σSq e)‖ ≤ σSq⁻¹ := by
  rw [detEquivResolvent_def, detEquivResolventInv_def]
  exact opNorm_inv_add_ofReal_smul_one_le (detEquivBase_posSemidef hR hS he) hσ

/-- Operator-norm upper bound on `detEquivFixedPoint`. -/
theorem detEquivFixedPoint_le_of_opNorm_le {M K : ℕ} (hM : 1 ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ} {σSq C_R : ℝ}
    (hR : ∀ i, (R i).PosSemidef)
    (hR_norm : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i)‖ ≤ C_R)
    (hS : S.PosSemidef) (hσ : 0 < σSq) (i : Fin K) :
    detEquivFixedPoint R S σSq i ≤ max C_R 0 * σSq⁻¹ := by
  set eStar := detEquivFixedPoint R S σSq
  have heStar_nn : ∀ j, 0 ≤ eStar j := detEquivFixedPoint_nonneg hM hR hS hσ
  rw [show eStar i = detEquivFixedPointMap R S σSq eStar i from
    detEquivFixedPoint_eq hM hR hS hσ i, detEquivFixedPointMap_def]
  set T := detEquivResolvent R S σSq eStar
  have htr : ‖(R i * T).trace‖ ≤ (M : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i * T)‖ := by
    open scoped Matrix.Norms.L2Operator in
    have h := Matrix.norm_trace_le_card_mul_l2_opNorm (R i * T)
    rwa [Fintype.card_fin, ← Matrix.l2_opNorm_toEuclideanCLM] at h
  have hnorm_prod : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i * T)‖ ≤ max C_R 0 * σSq⁻¹ := by
    rw [map_mul]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((hR_norm i).trans (le_max_left _ _))
      (detEquivResolvent_opNorm_le hR hS hσ heStar_nn) (norm_nonneg _) (le_max_right _ _)
  calc (1 / (M : ℝ)) * (R i * T).trace.re
      ≤ (1 / (M : ℝ)) * ‖(R i * T).trace‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)
    _ ≤ (1 / (M : ℝ)) * ((M : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i * T)‖) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i * T)‖ := by field_simp
    _ ≤ max C_R 0 * σSq⁻¹ := hnorm_prod

/-- Normalized trace perturbation bound for `detEquivResolvent` under coordinate perturbations. -/
theorem norm_normalized_trace_mul_detEquivResolvent_sub_le {M K : ℕ} (hM : 1 ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S Q : Matrix (Fin M) (Fin M) ℂ}
    {σSq C_R d : ℝ} (hR : ∀ i, (R i).PosSemidef)
    (hR_norm : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i)‖ ≤ C_R)
    (hS : S.PosSemidef) (hσ : 0 < σSq) {e e' : Fin K → ℝ}
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, 0 ≤ e' i) (hd : 0 ≤ d)
    (hdiff : ∀ i, |e i - e' i| ≤ d) :
    ‖((1 / (M : ℝ) : ℝ) : ℂ) *
        (Q * (detEquivResolvent R S σSq e - detEquivResolvent R S σSq e')).trace‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * (σSq⁻¹) ^ 2 * ((K : ℝ) / (M : ℝ)) * max C_R 0 * d := by
  set A₁ : Matrix (Fin M) (Fin M) ℂ :=
    (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, (((1 / (1 + e i) : ℝ) : ℂ) • R i)) + S
  set A₂ : Matrix (Fin M) (Fin M) ℂ :=
    (((1 / (M : ℝ) : ℝ) : ℂ) • ∑ i : Fin K, (((1 / (1 + e' i) : ℝ) : ℂ) • R i)) + S
  have hA₁ : A₁.PosSemidef := detEquivBase_posSemidef hR hS he
  have hA₂ : A₂.PosSemidef := detEquivBase_posSemidef hR hS he'
  rw [detEquivResolvent_def, detEquivResolvent_def, detEquivResolventInv_def,
    detEquivResolventInv_def]
  have hbase := norm_normalized_trace_mul_resolvent_sub_le Q hA₁ hA₂ hσ
  have hsub_eq : A₁ - A₂ = ((1 / (M : ℝ) : ℝ) : ℂ) •
      ∑ i : Fin K, (((1 / (1 + e i) - 1 / (1 + e' i) : ℝ) : ℂ) • R i) := by
    simp only [A₁, A₂]
    rw [add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, Complex.ofReal_sub]
  have hnorm_diff :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A₁ - A₂)‖ ≤
        ((K : ℝ) / (M : ℝ)) * max C_R 0 * d := by
    rw [hsub_eq, map_smul, map_sum, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsum_le :
        ‖∑ i : Fin K, Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((((1 / (1 + e i) - 1 / (1 + e' i) : ℝ) : ℂ) • R i))‖ ≤
          (K : ℝ) * (max C_R 0 * d) := by
      refine (norm_sum_le Finset.univ _).trans ?_
      have hterm : ∀ i : Fin K,
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              ((((1 / (1 + e i) - 1 / (1 + e' i) : ℝ) : ℂ) • R i))‖ ≤
            max C_R 0 * d := fun i ↦ by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have h1e : 1 ≤ 1 + e i := by linarith [he i]
        have h1e' : 1 ≤ 1 + e' i := by linarith [he' i]
        have hprod_ge : 1 ≤ (1 + e i) * (1 + e' i) := by nlinarith
        have hprod_pos : 0 < (1 + e i) * (1 + e' i) := by positivity
        have hfrac_eq : 1 / (1 + e i) - 1 / (1 + e' i) =
            (e' i - e i) / ((1 + e i) * (1 + e' i)) := by
          field_simp
          ring
        have habs_le : |1 / (1 + e i) - 1 / (1 + e' i)| ≤ d := by
          rw [hfrac_eq, abs_div, abs_of_pos hprod_pos, abs_sub_comm]
          exact (div_le_self (abs_nonneg _) hprod_ge).trans (hdiff i)
        calc |1 / (1 + e i) - 1 / (1 + e' i)| * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R i)‖
            ≤ d * max C_R 0 := mul_le_mul habs_le ((hR_norm i).trans (le_max_left _ _))
              (norm_nonneg _) hd
          _ = max C_R 0 * d := mul_comm _ _
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
    calc (1 / (M : ℝ)) * ‖∑ i : Fin K, Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((((1 / (1 + e i) - 1 / (1 + e' i) : ℝ) : ℂ) • R i))‖
        ≤ (1 / (M : ℝ)) * ((K : ℝ) * (max C_R 0 * d)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((K : ℝ) / (M : ℝ)) * max C_R 0 * d := by ring
  have hQ_pos : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * (σSq⁻¹) ^ 2 := by positivity
  calc ‖((1 / (M : ℝ) : ℝ) : ℂ) * (Q * ((A₁ + (σSq : ℂ) • 1)⁻¹ - (A₂ + (σSq : ℂ) • 1)⁻¹)).trace‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * (σSq⁻¹) ^ 2 *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A₁ - A₂)‖ := hbase
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * (σSq⁻¹) ^ 2 *
          (((K : ℝ) / (M : ℝ)) * max C_R 0 * d) := mul_le_mul_of_nonneg_left hnorm_diff hQ_pos
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * (σSq⁻¹) ^ 2 *
          ((K : ℝ) / (M : ℝ)) * max C_R 0 * d := by ring

private lemma re_trace_mul_le_of_le {M : ℕ} {R A B : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) (hAB : A ≤ B) : (R * A).trace.re ≤ (R * B).trace.re := by
  have h0 := re_trace_mul_nonneg_of_posSemidef hR (Matrix.le_iff.mp hAB)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h0
  linarith

private lemma detEquivFixedPointMap_le_mul_of_one_add_le {M K : ℕ}
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ} {σSq m : ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    {u v : Fin K → ℝ} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (hm : 1 ≤ m)
    (huv : ∀ j, 1 + u j ≤ m * (1 + v j)) (j : Fin K) :
    detEquivFixedPointMap R S σSq u j ≤ m * detEquivFixedPointMap R S σSq v j := by
  have hm_pos : 0 < m := by linarith
  set vhat : Fin K → ℝ := fun k ↦ m * v k + (m - 1)
  have hu_le : ∀ k, u k ≤ vhat k := fun k ↦ by
    have := huv k
    dsimp only [vhat]
    linarith
  have hmono := detEquivFixedPointMap_mono hR hS hσ hu hu_le j
  set X : Matrix (Fin M) (Fin M) ℂ := detEquivResolventInv R S σSq v
  set Y : Matrix (Fin M) (Fin M) ℂ := detEquivResolventInv R S σSq vhat
  have hX_pd : X.PosDef := detEquivResolventInv_posDef hR hS hσ hv
  set A : Matrix (Fin M) (Fin M) ℂ := ((m⁻¹ : ℝ) : ℂ) • X
  have hA_pd : A.PosDef := by
    rw [show A = m⁻¹ • X from ofReal_smul_eq_real_smul _ _]
    exact hX_pd.smul (inv_pos.mpr hm_pos)
  have hAY : A ≤ Y := by
    rw [Matrix.le_iff]
    have hdiff : Y - A = ((1 - m⁻¹ : ℝ) : ℂ) •
        (S + (σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      ext r c
      simp only [Y, A, X, detEquivResolventInv_def, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_add]
      have hsum_eq :
          (∑ k : Fin K, 1 / ((1 : ℂ) + (vhat k : ℂ)) * R k r c) =
            (m : ℂ)⁻¹ * ∑ k : Fin K, 1 / ((1 : ℂ) + (v k : ℂ)) * R k r c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1vk : (1 : ℂ) + (v k : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (by linarith [hv k])
        have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
        have hvhat_eq : (1 : ℂ) + (vhat k : ℂ) = (m : ℂ) * ((1 : ℂ) + (v k : ℂ)) := by
          push_cast [vhat]
          ring
        rw [hvhat_eq]
        field_simp
      linear_combination (1 / (M : ℂ)) * hsum_eq
    rw [hdiff]
    exact posSemidef_ofReal_smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hm))
      (hS.add (posDef_ofReal_smul_one hσ).posSemidef)
  have hAinv : A⁻¹ = (m : ℂ) • X⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [show A = ((m⁻¹ : ℝ) : ℂ) • X from rfl, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_nonsing_inv _ hX_pd.det_pos.ne'.isUnit, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hm_pos.ne', Complex.ofReal_one, one_smul]
  have hYinv_le : detEquivResolvent R S σSq vhat ≤ (m : ℂ) • detEquivResolvent R S σSq v := by
    rw [detEquivResolvent_def, detEquivResolvent_def, ← hAinv]
    exact hA_pd.inv_le_inv hAY
  have htr_le := re_trace_mul_le_of_le (hR j) hYinv_le
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at htr_le
  have hF_le : detEquivFixedPointMap R S σSq vhat j ≤ m * detEquivFixedPointMap R S σSq v j := by
    rw [detEquivFixedPointMap_def, detEquivFixedPointMap_def]
    linarith [mul_le_mul_of_nonneg_left htr_le (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))]
  exact hmono.trans hF_le

/-- Fixed-point stability bound: any nonnegative vector `e` with residual `‖e - F(e)‖_∞ ≤ ε`
(`0 ≤ ε < 1`) satisfies `|e_i - e⋆_i| ≤ (ε / (1 - ε)) * (1 + B)` whenever `e, e⋆ ≤ B`. -/
theorem detEquivFixedPoint_dist_le {M K : ℕ} (hM : 1 ≤ M)
    {R : Fin K → Matrix (Fin M) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ} {σSq B ε : ℝ}
    (hR : ∀ i, (R i).PosSemidef) (hS : S.PosSemidef) (hσ : 0 < σSq)
    {e : Fin K → ℝ} (he : ∀ i, 0 ≤ e i) (heB : ∀ i, e i ≤ B)
    (hfB : ∀ i, detEquivFixedPoint R S σSq i ≤ B)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hmap : ∀ i, |e i - detEquivFixedPointMap R S σSq e i| ≤ ε) (i : Fin K) :
    |e i - detEquivFixedPoint R S σSq i| ≤ (ε / (1 - ε)) * (1 + B) := by
  cases K with
  | zero => exact i.elim0
  | succ K' =>
    set eStar : Fin (K' + 1) → ℝ := detEquivFixedPoint R S σSq
    have heStar_nn : ∀ j, 0 ≤ eStar j := detEquivFixedPoint_nonneg hM hR hS hσ
    have heStar_fp : ∀ j, eStar j = detEquivFixedPointMap R S σSq eStar j :=
      detEquivFixedPoint_eq hM hR hS hσ
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hB_nn : 0 ≤ B := (he i).trans (heB i)
    -- Step 1: Upper bound `e_i - eStar_i ≤ ε * (1 + B)`.
    let ratio₁ : Fin (K' + 1) → ℝ := fun j ↦ (1 + e j) / (1 + eStar j)
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_max_image Finset.univ ratio₁ ⟨0, Finset.mem_univ 0⟩
    set m₁ : ℝ := max 1 (ratio₁ j₁)
    have hm₁_ge1 : 1 ≤ m₁ := le_max_left _ _
    have huv₁ : ∀ j, 1 + e j ≤ m₁ * (1 + eStar j) := fun j ↦ by
      have hpos : 0 < 1 + eStar j := by linarith [heStar_nn j]
      exact (div_le_iff₀ hpos).mp ((hj₁ j (Finset.mem_univ j)).trans (le_max_right _ _))
    have hm₁_le : m₁ ≤ 1 + ε := by
      rcases eq_or_lt_of_le hm₁_ge1 with hm₁_eq | hm₁_gt
      · linarith
      · have hm₁_att : m₁ = ratio₁ j₁ := by
          rcases max_choice 1 (ratio₁ j₁) with h | h
          · exact False.elim (hm₁_gt.ne' h)
          · exact h
        have h1j₁ : 0 < 1 + eStar j₁ := by linarith [heStar_nn j₁]
        have he_att : e j₁ = m₁ * eStar j₁ + (m₁ - 1) := by
          have hdiv : 1 + e j₁ = m₁ * (1 + eStar j₁) := ((eq_div_iff h1j₁.ne').mp hm₁_att).symm
          linarith
        have hres : e j₁ ≤ detEquivFixedPointMap R S σSq e j₁ + ε := by
          linarith [(abs_le.mp (hmap j₁)).2]
        have hscale := detEquivFixedPointMap_le_mul_of_one_add_le hR hS hσ he heStar_nn hm₁_ge1
          huv₁ j₁
        rw [← heStar_fp j₁] at hscale
        linarith
    have hupper : e i - eStar i ≤ (ε / (1 - ε)) * (1 + B) := by
      have h1 : e i - eStar i ≤ ε * (1 + eStar i) := by
        have := (huv₁ i).trans (mul_le_mul_of_nonneg_right hm₁_le (by linarith [heStar_nn i]))
        linarith
      have h2 : ε * (1 + eStar i) ≤ ε * (1 + B) :=
        mul_le_mul_of_nonneg_left (by linarith [hfB i]) hε0
      have h3 : ε * (1 + B) ≤ (ε / (1 - ε)) * (1 + B) := by
        have h1ε_le : ε ≤ ε / (1 - ε) := le_div_self hε0 h1ε_pos (by linarith)
        exact mul_le_mul_of_nonneg_right h1ε_le (by linarith)
      exact h1.trans (h2.trans h3)
    -- Step 2: Lower bound `eStar_i - e_i ≤ (ε / (1 - ε)) * (1 + B)`.
    let ratio₂ : Fin (K' + 1) → ℝ := fun j ↦ (1 + eStar j) / (1 + e j)
    obtain ⟨j₂, _, hj₂⟩ := Finset.exists_max_image Finset.univ ratio₂ ⟨0, Finset.mem_univ 0⟩
    set m₂ : ℝ := max 1 (ratio₂ j₂)
    have hm₂_ge1 : 1 ≤ m₂ := le_max_left _ _
    have huv₂ : ∀ j, 1 + eStar j ≤ m₂ * (1 + e j) := fun j ↦ by
      have hpos : 0 < 1 + e j := by linarith [he j]
      exact (div_le_iff₀ hpos).mp ((hj₂ j (Finset.mem_univ j)).trans (le_max_right _ _))
    have hm₂_le : m₂ ≤ (1 - ε)⁻¹ := by
      rcases eq_or_lt_of_le hm₂_ge1 with hm₂_eq | hm₂_gt
      · rw [← hm₂_eq]
        exact one_le_inv₀ h1ε_pos |>.mpr (by linarith)
      · have hm₂_att : m₂ = ratio₂ j₂ := by
          rcases max_choice 1 (ratio₂ j₂) with h | h
          · exact False.elim (hm₂_gt.ne' h)
          · exact h
        have h1j₂ : 0 < 1 + e j₂ := by linarith [he j₂]
        have heStar_att : eStar j₂ = m₂ * e j₂ + (m₂ - 1) := by
          have hdiv : 1 + eStar j₂ = m₂ * (1 + e j₂) := ((eq_div_iff h1j₂.ne').mp hm₂_att).symm
          linarith
        have hres : detEquivFixedPointMap R S σSq e j₂ ≤ e j₂ + ε := by
          linarith [(abs_le.mp (hmap j₂)).1]
        have hscale := detEquivFixedPointMap_le_mul_of_one_add_le hR hS hσ heStar_nn he hm₂_ge1
          huv₂ j₂
        rw [← heStar_fp j₂] at hscale
        have hmul_le : m₂ * detEquivFixedPointMap R S σSq e j₂ ≤ m₂ * (e j₂ + ε) :=
          mul_le_mul_of_nonneg_left hres (by linarith)
        have hprod : m₂ * (1 - ε) ≤ 1 := by linarith
        rw [← one_div, le_div_iff₀ h1ε_pos]
        exact hprod
    have hlower : eStar i - e i ≤ (ε / (1 - ε)) * (1 + B) := by
      have h1 : 1 + eStar i ≤ (1 - ε)⁻¹ * (1 + e i) :=
        (huv₂ i).trans (mul_le_mul_of_nonneg_right hm₂_le (by linarith [he i]))
      have h2 : eStar i - e i ≤ ((1 - ε)⁻¹ - 1) * (1 + e i) := by linarith
      have hcoef : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by
        field_simp
        ring
      rw [hcoef] at h2
      have h3 : (ε / (1 - ε)) * (1 + e i) ≤ (ε / (1 - ε)) * (1 + B) :=
        mul_le_mul_of_nonneg_left (by linarith [heB i]) (div_nonneg hε0 h1ε_pos.le)
      exact h2.trans h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 4. Nontrivial Finite-Dimensional Witness -/

/-- Concrete `2 × 2` witness demonstrating `detEquivFixedPoint_dist_le` with `M = K = 2`,
`R₀ = diag(2, 0)`, `R₁ = diag(0, 2)`, `S = 0`, `σ² = 1`, `e = ![1, 1]`, `ε = 1/3`, `B = 2`. -/
example :
    let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.diagonal ![2, 0], Matrix.diagonal ![0, 2]]
    let S : Matrix (Fin 2) (Fin 2) ℂ := 0
    ∀ i : Fin 2, |((![1, 1] : Fin 2 → ℝ) i) - detEquivFixedPoint R S 1 i| ≤
      ((1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) * (1 + 2) := by
  intro R S i
  have hR : ∀ j : Fin 2, (R j).PosSemidef := fun j ↦ by
    fin_cases j <;> exact Matrix.PosSemidef.diagonal fun k ↦ by fin_cases k <;> simp
  have hR_norm : ∀ j : Fin 2, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (R j)‖ ≤ 2 := fun j ↦ by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    fin_cases j <;>
    · dsimp [R]
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ by
        fin_cases k <;> norm_num
  have hfB : ∀ j : Fin 2, detEquivFixedPoint R S 1 j ≤ 2 := fun j ↦ by
    simpa using detEquivFixedPoint_le_of_opNorm_le (by norm_num : 1 ≤ 2) hR
      hR_norm Matrix.PosSemidef.zero (by norm_num : (0 : ℝ) < 1) j
  have hTinv : detEquivResolventInv R S 1 ![1, 1] =
      Matrix.diagonal ![(3 / 2 : ℂ), (3 / 2 : ℂ)] := by
    rw [detEquivResolventInv_def]
    ext a b
    fin_cases a <;> fin_cases b <;> simp only [R, S, Fin.sum_univ_two]
    all_goals norm_num
  have hT : detEquivResolvent R S 1 ![1, 1] =
      Matrix.diagonal ![(2 / 3 : ℂ), (2 / 3 : ℂ)] := by
    rw [detEquivResolvent_def, hTinv]
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hmap : ∀ j : Fin 2,
      |((![1, 1] : Fin 2 → ℝ) j) - detEquivFixedPointMap R S 1 ![1, 1] j| ≤ 1 / 3 := fun j ↦ by
    rw [detEquivFixedPointMap_def, hT]
    fin_cases j <;>
    · simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
      norm_num
  exact detEquivFixedPoint_dist_le (by norm_num : 1 ≤ 2) hR Matrix.PosSemidef.zero (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num) hfB
    (by norm_num) (by norm_num) hmap i

end PaperLib.ProbabilityTheory
