/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Kiefer–Wolfowitz D-Optimal Design and Batson–Spielman–Srivastava Spectral Sparsification

This module establishes two classical finite-dimensional matrix-analytic theorems under standard
Lean axioms:

1. **Kiefer–Wolfowitz D-optimal design** (`PaperLib.Matrix.exists_kieferWolfowitz_weights`): on
   any finite spanning subset `S` of `EuclideanSpace ℝ (Fin k)` (`1 ≤ k`), there exist
   probability weights `p : S → ℝ` whose weighted outer-product matrix `M` is positive definite
   and satisfies `w ⬝ᵥ (M⁻¹ *ᵥ w) ≤ k` for all `w ∈ S`, with equality wherever `0 < p w`.
2. **Batson–Spielman–Srivastava spectral sparsification**
   (`PaperLib.Matrix.exists_bss_spectralSparsifier`): any weighted isotropic decomposition
   `∑ i, c i • vecMulVec (u i) (u i) = 1` of unit vectors in `EuclideanSpace ℝ (Fin k)` admits
   an `8 * k`-sparse conic combination `H` satisfying `1 ⪯ H ⪯ 9 • 1` with total weight `≤ 9 * k`.
3. **Sparse quadratic-form majorization**
   (`PaperLib.Matrix.exists_quadraticForm_johnSparsifier`): every finite set `S` in
   `EuclideanSpace ℝ (Fin d)` contains a subset `S₀` of cardinality at most `8 * k` (where `k` is
   the dimension of `span ℝ S`) that majorizes every positive-semidefinite quadratic form on `S`
   up to a factor `9 * k`.

## Main declarations

- `PaperLib.Matrix.exists_kieferWolfowitz_weights`: Kiefer–Wolfowitz D-optimal design theorem.
- `PaperLib.Matrix.exists_bss_spectralSparsifier`: Batson–Spielman–Srivastava weighted spectral
  sparsification theorem.
- `PaperLib.Matrix.exists_quadraticForm_johnSparsifier`: `8k`-point quadratic-form majorization
  corollary.

## References

- J. Kiefer and J. Wolfowitz, *The equivalence of two extremum problems*, Canad. J. Math. 12
  (1960), 363–366.
- J. D. Batson, D. A. Spielman, and N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J.
  Comput. 41 (2012), no. 6, 1704–1721.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace PaperLib.Matrix

/-! ### 1. Matrix Determinant, Spectral, and Sherman–Morrison Helpers -/

private lemma continuous_finset_sum_aux {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hat
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : n → ℝ) (z : m → ℝ) :
    (A *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (Aᵀ *ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) (z : n → ℝ) :
    y ⬝ᵥ (A *ᵥ z) = (Aᵀ *ᵥ y) ⬝ᵥ z := by
  rw [dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]

private lemma mulVec_vecMulVec_eq {ι : Type*} [Fintype ι] (u v x : ι → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma mul_vecMulVec_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma vecMulVec_mul_eq {ι : Type*} [Fintype ι] (u v : ι → ℝ) (A : Matrix ι ι ℝ) :
    Matrix.vecMulVec u v * A = Matrix.vecMulVec u (Aᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma vecMulVec_mul_vecMulVec_eq {ι : Type*} [Fintype ι] (u₁ v₁ u₂ v₂ : ι → ℝ) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (v₁ ⬝ᵥ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma trace_mul_vecMulVec_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (A * Matrix.vecMulVec u v).trace = v ⬝ᵥ (A *ᵥ u) := by
  rw [mul_vecMulVec_eq, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma det_one_add_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ℝ) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  have h := TauCeti.det_one_sub_vecMulVec (-u) v
  simpa only [Matrix.neg_vecMulVec, sub_neg_eq_add, dotProduct_neg] using h

private lemma det_add_smul_vecMulVec_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (c : ℝ) (v : Fin k → ℝ) :
    (M + c • Matrix.vecMulVec v v).det = M.det * (1 + c * (v ⬝ᵥ (M⁻¹ *ᵥ v))) := by
  let _ : Invertible M := hM.isUnit.invertible
  have hfac : M + c • Matrix.vecMulVec v v =
      M * (1 + Matrix.vecMulVec (c • (M⁻¹ *ᵥ v)) v) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    rw [mul_vecMulVec_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, Matrix.one_mulVec, Matrix.smul_vecMulVec]
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec, dotProduct_smul, smul_eq_mul]

private lemma posDef_of_posSemidef_of_det_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) (hdet : 0 < M.det) : M.PosDef := by
  refine hM.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
  refine lt_of_le_of_ne (hM.eigenvalues_nonneg i) ?_
  intro hi
  have hprod : M.det = ∏ j, hM.isHermitian.eigenvalues j :=
    hM.isHermitian.det_eq_prod_eigenvalues
  have hzero : ∏ j, hM.isHermitian.eigenvalues j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi.symm
  linarith

private lemma deriv_le_zero_of_le_one_on_Ioo {g : ℝ → ℝ} {d δ : ℝ} (hδ : 0 < δ)
    (hg0 : g 0 = 1) (hgd : HasDerivAt g d 0) (hle : ∀ t ∈ Set.Ioo 0 δ, g t ≤ 1) : d ≤ 0 := by
  have htend : Filter.Tendsto (slope g 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
      nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hgd).mono_left hsub
    have hslope : slope g 0 = fun t ↦ t⁻¹ • (g (0 + t) - g 0) := by
      funext t; simp [slope_def_field, div_eq_inv_mul]
    rwa [hslope]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope g 0 t ≤ 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_pos
    rw [slope_def_field, sub_zero, hg0]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ⟨ht_pos, ht_lt⟩)) ht_pos.le
  exact le_of_tendsto htend hev

private lemma posSemidef_vecMulVec_self_real {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  cases nonempty_fintype ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, mulVec_vecMulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm,
      ← sq]
    exact sq_nonneg _

private lemma posSemidef_smul_real {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul]
    have hM_sym : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
    rw [hM_sym]
  · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (by simpa [star_trivial] using hM.dotProduct_mulVec_nonneg x)

private lemma posDef_smul_real {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_smul_real hM.posSemidef hc.le).isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx)

private lemma posDef_one_real {k : ℕ} : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, Matrix.one_mulVec]
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))

private lemma dotProduct_self_eq_norm_sq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]

private lemma spectral_diag_conj {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) :
    ∃ U : Matrix (Fin k) (Fin k) ℝ,
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  refine ⟨(hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ), ?_, ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := hM.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using h

private lemma conj_unitary_isHermitian {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private lemma conj_unitary_posDef {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hUU : U * Uᵀ = 1) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) :
    (U * Matrix.diagonal d * Uᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨conj_unitary_isHermitian U d, fun x hx ↦ ?_⟩
  let y : Fin k → ℝ := Uᵀ *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (U * Uᵀ) *ᵥ x := by rw [hUU]
      _ = U *ᵥ y := (Matrix.mulVec_mulVec x U Uᵀ).symm
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  have hdot : star x ⬝ᵥ ((U * Matrix.diagonal d * Uᵀ) *ᵥ x) = ∑ i, d i * y i ^ 2 := by
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [dotProduct_mulVec_eq]
    change y ⬝ᵥ (Matrix.diagonal d *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 := by
    by_contra! hall; exact hy_ne (funext hall)
  have hpos : 0 < d i₀ * y i₀ ^ 2 := mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    (Finset.mem_univ i₀))

private lemma conj_unitary_inv {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    (U * Matrix.diagonal d * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
      = U * (Matrix.diagonal d * ((Uᵀ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹))) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᵀ := by
        rw [hU2, Matrix.one_mul]
    _ = U * 1 * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
          rw [← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hd i)
        rw [h1]
    _ = 1 := by rw [Matrix.mul_one, hU1]

private lemma conj_unitary_mul {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ} (hU2 : Uᵀ * U = 1)
    (d e : Fin k → ℝ) :
    (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal e * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ d i * e i) * Uᵀ := by
  calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal e * Uᵀ)
      = U * (Matrix.diagonal d * ((Uᵀ * U) * Matrix.diagonal e)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal e) * Uᵀ := by rw [hU2, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i ↦ d i * e i) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]

private lemma conj_unitary_trace {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ} (hU2 : Uᵀ * U = 1)
    (d : Fin k → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.trace_diagonal]

private lemma exists_sqrt_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ, R.PosDef ∧ R * R = M ∧ R⁻¹ * R⁻¹ = M⁻¹ := by
  obtain ⟨U, hU1, hU2, hspec⟩ := spectral_diag_conj hM.isHermitian
  let lam := hM.isHermitian.eigenvalues
  let R := U * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Uᵀ
  have hsqrt_pos : ∀ i, 0 < Real.sqrt (lam i) := fun i ↦ Real.sqrt_pos.mpr (hM.eigenvalues_pos i)
  have hR_pos : R.PosDef := conj_unitary_posDef hU1 hsqrt_pos
  have hRR : R * R = M := by
    rw [conj_unitary_mul hU2]
    have hsq : (fun i ↦ Real.sqrt (lam i) * Real.sqrt (lam i)) = lam := by
      ext i; exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
    rw [hsq, ← hspec]
  have hRR_inv : R⁻¹ * R⁻¹ = M⁻¹ := by
    rw [conj_unitary_inv hU1 hU2 (fun i ↦ (hsqrt_pos i).ne'), conj_unitary_mul hU2]
    have hsq_inv : (fun i ↦ (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹) =
        fun i ↦ (lam i)⁻¹ := by
      ext i; rw [← mul_inv, Real.mul_self_sqrt (hM.eigenvalues_pos i).le]
    rw [hsq_inv, hspec, conj_unitary_inv hU1 hU2 (fun i ↦ (hM.eigenvalues_pos i).ne')]
  exact ⟨R, hR_pos, hRR, hRR_inv⟩

private lemma posDef_sub_smul_vecMulVec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (v : Fin k → ℝ) (ht : t * (v ⬝ᵥ (M⁻¹ *ᵥ v)) < 1) :
    (M - t • Matrix.vecMulVec v v).PosDef := by
  obtain ⟨R, hR_pos, hRR, hRR_inv⟩ := exists_sqrt_of_posDef hM
  let _ : Invertible R := hR_pos.isUnit.invertible
  have hRsym : Rᵀ = R := by
    simpa [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hR_pos.isHermitian
  let w : Fin k → ℝ := R⁻¹ *ᵥ v
  have hv_eq : v = R *ᵥ w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hww : w ⬝ᵥ w = v ⬝ᵥ (M⁻¹ *ᵥ v) := by
    have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hR_pos.isHermitian.inv
    calc w ⬝ᵥ w = (R⁻¹ *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ v) := rfl
      _ = v ⬝ᵥ ((R⁻¹)ᵀ *ᵥ (R⁻¹ *ᵥ v)) := mulVec_dotProduct_eq R⁻¹ v (R⁻¹ *ᵥ v)
      _ = v ⬝ᵥ (M⁻¹ *ᵥ v) := by rw [hRinv_sym, Matrix.mulVec_mulVec, hRR_inv]
  have hfac : M - t • Matrix.vecMulVec v v = R * (1 - t • Matrix.vecMulVec w w) * R := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hRR]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_eq, vecMulVec_mul_eq, hRsym, ← hv_eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsym : (M - t • Matrix.vecMulVec v v).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul]
    have hM_sym : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
    have hv_sym : (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [hM_sym, hv_sym]
  refine ⟨hsym, fun x hx ↦ ?_⟩
  let y : Fin k → ℝ := R *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (R⁻¹ * R) *ᵥ x := by rw [Matrix.inv_mul_of_invertible]
      _ = R⁻¹ *ᵥ y := (Matrix.mulVec_mulVec x R⁻¹ R).symm
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  have hquad : star x ⬝ᵥ ((M - t • Matrix.vecMulVec v v) *ᵥ x) =
      y ⬝ᵥ y - t * (w ⬝ᵥ y) ^ 2 := by
    rw [hfac, star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq, hRsym,
      ← Matrix.mulVec_mulVec]
    change y ⬝ᵥ ((1 - t • Matrix.vecMulVec w w) *ᵥ y) = _
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec_eq,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sq]
    rw [dotProduct_comm y w]
  have hcs : (w ⬝ᵥ y) ^ 2 ≤ (w ⬝ᵥ w) * (y ⬝ᵥ y) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w y
  have hyy_pos : 0 < y ⬝ᵥ y := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 := by
      by_contra! hall; exact hy_ne (funext hall)
    have h0 : 0 < y i₀ * y i₀ := mul_self_pos.mpr hi₀
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (y i))
      (Finset.mem_univ i₀))
  have hbound : (1 - t * (w ⬝ᵥ w)) * (y ⬝ᵥ y) ≤ y ⬝ᵥ y - t * (w ⬝ᵥ y) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcs ht0]
  have hpos : 0 < (1 - t * (w ⬝ᵥ w)) * (y ⬝ᵥ y) :=
    mul_pos (sub_pos.mpr (hww ▸ ht)) hyy_pos
  rw [hquad]
  linarith

private lemma inv_add_smul_vecMulVec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (α : ℝ) (v : Fin k → ℝ) (hden : 1 + α * (v ⬝ᵥ (M⁻¹ *ᵥ v)) ≠ 0) :
    (M + α • Matrix.vecMulVec v v)⁻¹ =
      M⁻¹ - (α / (1 + α * (v ⬝ᵥ (M⁻¹ *ᵥ v)))) •
        Matrix.vecMulVec (M⁻¹ *ᵥ v) (M⁻¹ *ᵥ v) := by
  let _ : Invertible M := hM.isUnit.invertible
  set β : ℝ := v ⬝ᵥ (M⁻¹ *ᵥ v)
  set c : ℝ := α / (1 + α * β)
  have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.inv
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.mul_inv_of_invertible]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [vecMulVec_mul_vecMulVec_eq, mul_vecMulVec_eq, vecMulVec_mul_eq, hMinv_sym,
    Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  dsimp [c, β]
  have hden' : 1 + α * (v ⬝ᵥ (M⁻¹ *ᵥ v)) ≠ 0 := hden
  field_simp [hden']
  ring

/-! ### 2. Kiefer–Wolfowitz D-Optimal Design -/

/-- **Kiefer–Wolfowitz D-Optimal Design**: on any finite spanning subset `S` of
`EuclideanSpace ℝ (Fin k)` (`1 ≤ k`), there exists a probability weight vector `p : S → ℝ` whose
weighted outer-product matrix `M = ∑ w : S, p w • vecMulVec w.1.ofLp w.1.ofLp` is positive
definite and satisfies `w ⬝ᵥ (M⁻¹ *ᵥ w) ≤ k` for all `w ∈ S`, with equality whenever `0 < p w`.
-/
theorem exists_kieferWolfowitz_weights {k : ℕ} (hk : 1 ≤ k)
    (S : Finset (EuclideanSpace ℝ (Fin k)))
    (hspan : Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin k))) = ⊤) :
    ∃ p : S → ℝ,
      (∀ w, 0 ≤ p w) ∧
      (∑ w, p w) = 1 ∧
      let M : Matrix (Fin k) (Fin k) ℝ := ∑ w : S, p w • Matrix.vecMulVec w.val.ofLp w.val.ofLp
      M.PosDef ∧
      (∀ w : S, w.val.ofLp ⬝ᵥ (M⁻¹ *ᵥ w.val.ofLp) ≤ k) ∧
      (∀ w : S, 0 < p w → w.val.ofLp ⬝ᵥ (M⁻¹ *ᵥ w.val.ofLp) = k) := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    subst hS_empty
    simp only [Finset.coe_empty, Submodule.span_empty] at hspan
    let e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
    have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk⟩) hmem
    simp [e₀] at h0
  let _ : Nonempty S := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
  let Δ : Set (S → ℝ) := {p | (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1}
  let p_unif : S → ℝ := fun _ ↦ (S.card : ℝ)⁻¹
  have hp_unif : p_unif ∈ Δ := by
    refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
    simp only [p_unif, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne')
  have hΔ_compact : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : S ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))) ?_ ?_
    · have h1 : IsClosed {p : S → ℝ | ∀ w, 0 ≤ p w} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun w ↦ isClosed_le continuous_const (continuous_apply w)
      have h2 : IsClosed {p : S → ℝ | ∑ w, p w = 1} :=
        isClosed_eq (continuous_finset_sum_aux Finset.univ (fun (w : S) (p : S → ℝ) ↦ p w)
          (fun w _ ↦ continuous_apply w)) continuous_const
      exact h1.inter h2
    · intro p hp w _
      refine ⟨hp.1 w, ?_⟩
      simpa only [hp.2] using Finset.single_le_sum (fun u _ ↦ hp.1 u) (Finset.mem_univ w)
  let M_of : (S → ℝ) → Matrix (Fin k) (Fin k) ℝ :=
    fun p ↦ ∑ w : S, p w • Matrix.vecMulVec w.val.ofLp w.val.ofLp
  have hM_cont : Continuous fun p ↦ (M_of p).det := by
    refine Continuous.matrix_det ?_
    exact continuous_finset_sum_aux Finset.univ _ fun w _ ↦
      (continuous_apply w).smul continuous_const
  obtain ⟨p, hpΔ, hp_max⟩ := hΔ_compact.exists_isMaxOn ⟨p_unif, hp_unif⟩ hM_cont.continuousOn
  have hM_psd : ∀ q : S → ℝ, (∀ w, 0 ≤ q w) → (M_of q).PosSemidef := by
    intro q hq
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun w _ ↦ ?_
    exact posSemidef_smul_real (posSemidef_vecMulVec_self_real w.val.ofLp) (hq w)
  have hM_unif_pos : (M_of p_unif).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hM_psd p_unif hp_unif.1).isHermitian, fun x hx ↦ ?_⟩
    have hdot_expand : ∀ q : S → ℝ,
        star x ⬝ᵥ (M_of q *ᵥ x) = ∑ w : S, q w * (w.val.ofLp ⬝ᵥ x) ^ 2 := by
      intro q
      simp only [M_of, star_trivial, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [mulVec_vecMulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]
    have hnonneg : 0 ≤ star x ⬝ᵥ (M_of p_unif *ᵥ x) := by
      rw [hdot_expand]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hp_unif.1 w) (sq_nonneg _)
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    have hsum_zero : ∑ w : S, p_unif w * (w.val.ofLp ⬝ᵥ x) ^ 2 = 0 := by
      rw [← hdot_expand, ← hzero]
    have hcard_pos : (0 : ℝ) < (S.card : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr hS_ne.card_pos)
    have hterm_zero : ∀ w : S, w.val.ofLp ⬝ᵥ x = 0 := by
      intro w
      have hw : p_unif w * (w.val.ofLp ⬝ᵥ x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦
          mul_nonneg (hp_unif.1 u)
            (sq_nonneg (u.val.ofLp ⬝ᵥ x)))).mp hsum_zero w (Finset.mem_univ w)
      rcases mul_eq_zero.mp hw with hp0 | hsq0
      · exact absurd hp0 hcard_pos.ne'
      · exact sq_eq_zero_iff.mp hsq0
    let x' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
    have horth : ∀ w ∈ (S : Set (EuclideanSpace ℝ (Fin k))), inner ℝ x' w = 0 := by
      intro w hw
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hterm_zero ⟨w, hw⟩
    have hmem_span : x' ∈ Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin k))) :=
      hspan ▸ Submodule.mem_top
    have hself : inner ℝ x' x' = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ inner ℝ x' y = 0)
        horth (inner_zero_right x') (fun y z _ _ hy hz ↦ by rw [inner_add_right, hy, hz, add_zero])
        (fun a y _ hy ↦ by rw [inner_smul_right, hy, mul_zero]) hmem_span
    exact hx (congrArg WithLp.ofLp (inner_self_eq_zero.mp hself))
  have hM_det_pos : 0 < (M_of p).det :=
    lt_of_lt_of_le hM_unif_pos.det_pos (hp_max hp_unif)
  have hM_pos : (M_of p).PosDef :=
    posDef_of_posSemidef_of_det_pos (hM_psd p hpΔ.1) hM_det_pos
  set M : Matrix (Fin k) (Fin k) ℝ := M_of p
  have hupper : ∀ v : S, v.val.ofLp ⬝ᵥ (M⁻¹ *ᵥ v.val.ofLp) ≤ k := by
    intro v
    set α : ℝ := v.val.ofLp ⬝ᵥ (M⁻¹ *ᵥ v.val.ofLp)
    have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ (k - 1) * (1 + (α - 1) * t) ≤ 1 := by
      intro t ht
      let pt : S → ℝ := fun w ↦ (1 - t) * p w + if w = v then t else 0
      have hpt : pt ∈ Δ := by
        refine ⟨fun w ↦ ?_, ?_⟩
        · dsimp only [pt]
          have h1 : 0 ≤ (1 - t) * p w := mul_nonneg (sub_nonneg.mpr ht.2.le) (hpΔ.1 w)
          split_ifs <;> linarith [ht.1]
        · simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hpΔ.2, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      have hM_pt : M_of pt =
          (1 - t) • (M + (t / (1 - t)) • Matrix.vecMulVec v.val.ofLp v.val.ofLp) := by
        have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
        simp only [M_of, pt, add_smul, Finset.sum_add_distrib]
        have hsum1 : (∑ w : S, ((1 - t) * p w) • Matrix.vecMulVec w.val.ofLp w.val.ofLp) =
            (1 - t) • M := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [smul_smul]
        have hsum2 : (∑ w : S, (if w = v then t else 0) • Matrix.vecMulVec w.val.ofLp w.val.ofLp) =
            t • Matrix.vecMulVec v.val.ofLp v.val.ofLp := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [hwv]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        rw [hsum1, hsum2, smul_add, smul_smul, mul_div_cancel₀ _ ht1]
      have hdet_pt : (M_of pt).det =
          M.det * ((1 - t) ^ (k - 1) * (1 + (α - 1) * t)) := by
        rw [hM_pt, Matrix.det_smul, Fintype.card_fin, det_add_smul_vecMulVec_of_posDef hM_pos]
        have hk_split : (1 - t) ^ k = (1 - t) ^ (k - 1) * (1 - t) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
        rw [hk_split]
        have hfac : (1 - t) * (1 + t / (1 - t) * α) = 1 + (α - 1) * t := by
          field_simp [ht1]; ring
        calc ((1 - t) ^ (k - 1) * (1 - t)) * (M.det * (1 + t / (1 - t) * α))
            = M.det * ((1 - t) ^ (k - 1) * ((1 - t) * (1 + t / (1 - t) * α))) := by ring
          _ = M.det * ((1 - t) ^ (k - 1) * (1 + (α - 1) * t)) := by rw [hfac]
      have hle_det : (M_of pt).det ≤ M.det := hp_max hpt
      rw [hdet_pt] at hle_det
      exact (mul_le_iff_le_one_right hM_det_pos).mp hle_det
    let g₁ : ℝ → ℝ := fun t ↦ (1 - t) ^ (k - 1) * (1 + (α - 1) * t)
    have hderiv1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (k - 1)) (-(k - 1 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_sub 1
      have hpow := hlin.pow (k - 1)
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      refine hpow.congr_deriv ?_
      simp [hk1]
    have hderiv2 : HasDerivAt (fun t : ℝ ↦ 1 + (α - 1) * t) (α - 1) 0 := by
      have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul (α - 1)).const_add 1
      refine hlin.congr_deriv ?_
      ring
    have hderiv : HasDerivAt g₁ (α - (k : ℝ)) 0 := by
      have hm := hderiv1.mul hderiv2
      refine hm.congr_deriv ?_
      simp only [sub_zero, one_pow, mul_zero, add_zero, one_mul, mul_one]
      ring
    have hd_nonpos : α - (k : ℝ) ≤ 0 :=
      deriv_le_zero_of_le_one_on_Ioo zero_lt_one (by simp [g₁]) hderiv hbound
    linarith
  refine ⟨p, hpΔ.1, hpΔ.2, hM_pos, hupper, ?_⟩
  intro v hv_pos
  set α : ℝ := v.val.ofLp ⬝ᵥ (M⁻¹ *ᵥ v.val.ofLp)
  have hle : α ≤ k := hupper v
  have hpv_le : p v ≤ 1 := by
    simpa only [hpΔ.2] using Finset.single_le_sum (fun u _ ↦ hpΔ.1 u) (Finset.mem_univ v)
  by_cases hpv1 : p v = 1
  · have hp_other : ∀ w : S, w ≠ v → p w = 0 := by
      intro w hwv
      have hsum : ∑ u ∈ Finset.univ.erase v, p u = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ v)
        linarith [hpΔ.2, hpv1]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hpΔ.1 u).mp hsum w
        (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩)
    have hM_eq : M = Matrix.vecMulVec v.val.ofLp v.val.ofLp := by
      change (∑ w : S, p w • Matrix.vecMulVec w.val.ofLp w.val.ofLp) = _
      rw [Finset.sum_eq_single v]
      · simp [hpv1]
      · intro w _ hwv; simp [hp_other w hwv]
      · intro hv_mem; exact absurd (Finset.mem_univ v) hv_mem
    have hk1 : k = 1 := by
      by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      let v0 : Fin k → ℝ := v.val.ofLp
      have hdot_single : ∀ i : Fin k, v0 ⬝ᵥ Pi.single i 1 = v0 i := by
        intro i
        simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hz : ∃ z : Fin k → ℝ, z ≠ 0 ∧ v0 ⬝ᵥ z = 0 := by
        by_cases hv0 : v0 ⟨0, hk⟩ = 0
        · refine ⟨Pi.single ⟨0, hk⟩ 1, ?_, ?_⟩
          · intro hz0
            have h0 := congrFun hz0 ⟨0, hk⟩
            simp at h0
          · rw [hdot_single, hv0]
        · let z : Fin k → ℝ :=
            v0 ⟨1, hk2⟩ • Pi.single ⟨0, hk⟩ 1 - v0 ⟨0, hk⟩ • Pi.single ⟨1, hk2⟩ 1
          refine ⟨z, ?_, ?_⟩
          · intro hz0
            have h1 := congrFun hz0 ⟨1, hk2⟩
            have hne : (⟨1, hk2⟩ : Fin k) ≠ ⟨0, hk⟩ := by simp [Fin.ext_iff]
            simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              hne, ↓reduceIte, mul_zero, mul_one, zero_sub, Pi.zero_apply, neg_eq_zero] at h1
            exact hv0 h1
          · simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_single]
            ring
      obtain ⟨z, hz_ne, hz_dot⟩ := hz
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 hz_ne
      dsimp only [v0] at hz_dot
      rw [hM_eq, mulVec_vecMulVec_eq, dotProduct_smul, smul_eq_mul, hz_dot, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    subst hk1
    have hv0_ne : v.val.ofLp 0 ≠ 0 := by
      intro h0
      have h0' : ∀ i : Fin 1, v.val.ofLp i = 0 := fun i ↦ by fin_cases i; exact h0
      have h1ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 h1ne
      rw [hM_eq] at hpos
      simp [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, h0'] at hpos
    have hM_inv : M⁻¹ = Matrix.of fun _ _ ↦ ((v.val.ofLp 0) ^ 2)⁻¹ := by
      have h0eq : ∀ a : Fin 1, v.val.ofLp a = v.val.ofLp 0 := fun a ↦ by fin_cases a; rfl
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp only [hM_eq, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sq,
        h0eq]
      field_simp [hv0_ne]
    simp only [α, hM_inv, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Nat.cast_one]
    field_simp [hv0_ne]
  · have hpv_lt : p v < 1 := lt_of_le_of_ne hpv_le hpv1
    have hδ : 0 < p v / (1 - p v) := div_pos hv_pos (sub_pos.mpr hpv_lt)
    have hbound : ∀ s ∈ Set.Ioo (0 : ℝ) (p v / (1 - p v)),
        (1 + s) ^ (k - 1) * (1 - (α - 1) * s) ≤ 1 := by
      intro s hs
      let qs : S → ℝ := fun w ↦ (1 + s) * p w - if w = v then s else 0
      have hqs : qs ∈ Δ := by
        refine ⟨fun w ↦ ?_, ?_⟩
        · by_cases hwv : w = v
          · subst hwv
            simp only [qs, ↓reduceIte]
            have hlt : s * (1 - p w) < p w := (lt_div_iff₀ (sub_pos.mpr hpv_lt)).mp hs.2
            linarith
          · simp only [qs, hwv, ↓reduceIte, sub_zero]
            exact mul_nonneg (by linarith [hs.1]) (hpΔ.1 w)
        · simp only [qs, Finset.sum_sub_distrib, ← Finset.mul_sum, hpΔ.2, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      have hM_qs : M_of qs =
          (1 + s) • (M + (-(s / (1 + s))) • Matrix.vecMulVec v.val.ofLp v.val.ofLp) := by
        have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
        simp only [M_of, qs, sub_smul, Finset.sum_sub_distrib]
        have hsum1 : (∑ w : S, ((1 + s) * p w) • Matrix.vecMulVec w.val.ofLp w.val.ofLp) =
            (1 + s) • M := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [smul_smul]
        have hsum2 : (∑ w : S, (if w = v then s else 0) • Matrix.vecMulVec w.val.ofLp w.val.ofLp) =
            s • Matrix.vecMulVec v.val.ofLp v.val.ofLp := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [hwv]
          · intro hv_mem; exact absurd (Finset.mem_univ v) hv_mem
        rw [hsum1, hsum2, smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ hs1, neg_smul,
          sub_eq_add_neg]
      have hdet_qs : (M_of qs).det =
          M.det * ((1 + s) ^ (k - 1) * (1 - (α - 1) * s)) := by
        rw [hM_qs, Matrix.det_smul, Fintype.card_fin, det_add_smul_vecMulVec_of_posDef hM_pos]
        have hk_split : (1 + s) ^ k = (1 + s) ^ (k - 1) * (1 + s) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
        rw [hk_split]
        have hfac : (1 + s) * (1 + -(s / (1 + s)) * α) = 1 - (α - 1) * s := by
          field_simp [hs1]; ring
        calc ((1 + s) ^ (k - 1) * (1 + s)) * (M.det * (1 + -(s / (1 + s)) * α))
            = M.det * ((1 + s) ^ (k - 1) * ((1 + s) * (1 + -(s / (1 + s)) * α))) := by ring
          _ = M.det * ((1 + s) ^ (k - 1) * (1 - (α - 1) * s)) := by rw [hfac]
      have hle_det : (M_of qs).det ≤ M.det := hp_max hqs
      rw [hdet_qs] at hle_det
      exact (mul_le_iff_le_one_right hM_det_pos).mp hle_det
    let g₂ : ℝ → ℝ := fun s ↦ (1 + s) ^ (k - 1) * (1 - (α - 1) * s)
    have hderiv1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (k - 1)) ((k - 1 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add 1
      have hpow := hlin.pow (k - 1)
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      refine hpow.congr_deriv ?_
      simp [hk1]
    have hderiv2 : HasDerivAt (fun s : ℝ ↦ 1 - (α - 1) * s) (-(α - 1)) 0 := by
      have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul (α - 1)).const_sub 1
      refine hlin.congr_deriv ?_
      ring
    have hderiv : HasDerivAt g₂ ((k : ℝ) - α) 0 := by
      have hm := hderiv1.mul hderiv2
      refine hm.congr_deriv ?_
      simp only [add_zero, one_pow, mul_zero, sub_zero, one_mul, mul_one]
      ring
    have hd_nonpos : (k : ℝ) - α ≤ 0 :=
      deriv_le_zero_of_le_one_on_Ioo hδ (by simp [g₂]) hderiv hbound
    linarith

/-! ### 3. Batson–Spielman–Srivastava Weighted Spectral Sparsification -/

private lemma bss_step {k m : ℕ} (hk : 1 ≤ k) (u : Fin m → EuclideanSpace ℝ (Fin k))
    (hu : ∀ i, ‖u i‖ = 1) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hiso : ∑ i, c i • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1)
    {A : Matrix (Fin k) (Fin k) ℝ} {lb ub : ℝ}
    (hPl : (A - lb • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef)
    (hPu : (ub • (1 : Matrix (Fin k) (Fin k) ℝ) - A).PosDef)
    (htrl : (A - lb • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.trace ≤ 1 / 4)
    (htru : (ub • (1 : Matrix (Fin k) (Fin k) ℝ) - A)⁻¹.trace ≤ 1 / 4) :
    ∃ (j : Fin m) (t : ℝ), 0 < t ∧
      let A' := A + t • Matrix.vecMulVec (u j).ofLp (u j).ofLp
      (A' - (lb + 1) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef ∧
      ((ub + 4) • (1 : Matrix (Fin k) (Fin k) ℝ) - A').PosDef ∧
      (A' - (lb + 1) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.trace ≤ 1 / 4 ∧
      ((ub + 4) • (1 : Matrix (Fin k) (Fin k) ℝ) - A')⁻¹.trace ≤ 1 / 4 := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set Pl : Matrix (Fin k) (Fin k) ℝ := A - lb • 1
  set Pu : Matrix (Fin k) (Fin k) ℝ := ub • 1 - A
  set Ml : Matrix (Fin k) (Fin k) ℝ := A - (lb + 1) • 1
  set Mu : Matrix (Fin k) (Fin k) ℝ := (ub + 4) • 1 - A
  obtain ⟨Ul, hUl1, hUl2, hPl_spec⟩ := spectral_diag_conj hPl.isHermitian
  obtain ⟨Uu, hUu1, hUu2, hPu_spec⟩ := spectral_diag_conj hPu.isHermitian
  let ν := hPl.isHermitian.eigenvalues
  let μ := hPu.isHermitian.eigenvalues
  have hν_pos : ∀ i, 0 < ν i := hPl.eigenvalues_pos
  have hμ_pos : ∀ i, 0 < μ i := hPu.eigenvalues_pos
  have hPl_inv : Pl⁻¹ = Ul * Matrix.diagonal (fun i ↦ (ν i)⁻¹) * Ulᵀ := by
    rw [hPl_spec]
    exact conj_unitary_inv hUl1 hUl2 (fun i ↦ (hν_pos i).ne')
  have hPu_inv : Pu⁻¹ = Uu * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Uuᵀ := by
    rw [hPu_spec]
    exact conj_unitary_inv hUu1 hUu2 (fun i ↦ (hμ_pos i).ne')
  have htrl_sum : ∑ i, (ν i)⁻¹ ≤ 1 / 4 := by
    rwa [hPl_inv, conj_unitary_trace hUl2] at htrl
  have _htru_sum : ∑ i, (μ i)⁻¹ ≤ 1 / 4 := by
    rwa [hPu_inv, conj_unitary_trace hUu2] at htru
  have hν_ge : ∀ i, 4 ≤ ν i := by
    intro i
    have hi : (ν i)⁻¹ ≤ 1 / 4 :=
      (Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hν_pos j).le) (Finset.mem_univ i)).trans
        htrl_sum
    have h4 : (4 : ℝ)⁻¹ ≥ (ν i)⁻¹ := by norm_num at hi ⊢; exact hi
    exact (inv_le_inv₀ (hν_pos i) (by norm_num)).mp h4
  have hMl_spec : Ml = Ul * Matrix.diagonal (fun i ↦ ν i - 1) * Ulᵀ := by
    have h1 : (1 : Matrix (Fin k) (Fin k) ℝ) = Ul * Matrix.diagonal (fun _ ↦ 1) * Ulᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUl1]
    calc Ml = Pl - 1 := by simp only [Ml, Pl, add_smul, one_smul]; abel
      _ = Ul * Matrix.diagonal (fun i ↦ ν i - 1) * Ulᵀ := by
        rw [hPl_spec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        dsimp only [ν]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hMu_spec : Mu = Uu * Matrix.diagonal (fun i ↦ μ i + 4) * Uuᵀ := by
    have h4 : (4 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) =
        Uu * Matrix.diagonal (fun _ ↦ 4) * Uuᵀ := by
      have hdiag : Matrix.diagonal (fun _ : Fin k ↦ (4 : ℝ)) = (4 : ℝ) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUu1]
    calc Mu = Pu + (4 : ℝ) • 1 := by simp only [Mu, Pu, add_smul]; abel
      _ = Uu * Matrix.diagonal (fun i ↦ μ i + 4) * Uuᵀ := by
        rw [hPu_spec, h4, ← Matrix.add_mul, ← Matrix.mul_add]
        dsimp only [μ]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hMl_pos : Ml.PosDef := by
    rw [hMl_spec]
    exact conj_unitary_posDef hUl1 fun i ↦ by linarith [hν_ge i]
  have hMu_pos : Mu.PosDef := by
    rw [hMu_spec]
    exact conj_unitary_posDef hUu1 fun i ↦ by linarith [hμ_pos i]
  have hMl_inv : Ml⁻¹ = Ul * Matrix.diagonal (fun i ↦ (ν i - 1)⁻¹) * Ulᵀ := by
    rw [hMl_spec]
    exact conj_unitary_inv hUl1 hUl2 fun i ↦ by linarith [hν_ge i]
  have hMu_inv : Mu⁻¹ = Uu * Matrix.diagonal (fun i ↦ (μ i + 4)⁻¹) * Uuᵀ := by
    rw [hMu_spec]
    exact conj_unitary_inv hUu1 hUu2 fun i ↦ by linarith [hμ_pos i]
  set ΔΦu : ℝ := Pu⁻¹.trace - Mu⁻¹.trace
  set ΔΦl : ℝ := Ml⁻¹.trace - Pl⁻¹.trace
  have hΔΦu_eq : ΔΦu = ∑ i, 4 / (μ i * (μ i + 4)) := by
    simp only [ΔΦu, hPu_inv, hMu_inv, conj_unitary_trace hUu2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hμ0 : μ i ≠ 0 := (hμ_pos i).ne'
    have hμ4 : μ i + 4 ≠ 0 := by linarith [hμ_pos i]
    field_simp [hμ0, hμ4]; ring
  have hΔΦl_eq : ΔΦl = ∑ i, 1 / (ν i * (ν i - 1)) := by
    simp only [ΔΦl, hMl_inv, hPl_inv, conj_unitary_trace hUl2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hν0 : ν i ≠ 0 := (hν_pos i).ne'
    have hν1 : ν i - 1 ≠ 0 := by linarith [hν_ge i]
    field_simp [hν0, hν1]; ring
  have hΔΦu_pos : 0 < ΔΦu := by
    rw [hΔΦu_eq]
    exact Finset.sum_pos
      (fun i _ ↦ div_pos (by norm_num) (mul_pos (hμ_pos i) (by linarith [hμ_pos i])))
      Finset.univ_nonempty
  have hΔΦl_pos : 0 < ΔΦl := by
    rw [hΔΦl_eq]
    exact Finset.sum_pos (fun i _ ↦ div_pos one_pos (mul_pos (hν_pos i) (by linarith [hν_ge i])))
      Finset.univ_nonempty
  let U_fn : Fin m → ℝ := fun i ↦
    ((u i).ofLp ⬝ᵥ (Mu⁻¹ *ᵥ (Mu⁻¹ *ᵥ (u i).ofLp))) / ΔΦu + (u i).ofLp ⬝ᵥ (Mu⁻¹ *ᵥ (u i).ofLp)
  let L_fn : Fin m → ℝ := fun i ↦
    ((u i).ofLp ⬝ᵥ (Ml⁻¹ *ᵥ (Ml⁻¹ *ᵥ (u i).ofLp))) / ΔΦl - (u i).ofLp ⬝ᵥ (Ml⁻¹ *ᵥ (u i).ofLp)
  have htrace_iso : ∀ B : Matrix (Fin k) (Fin k) ℝ,
      ∑ i : Fin m, c i * ((u i).ofLp ⬝ᵥ (B *ᵥ (u i).ofLp)) = B.trace := by
    intro B
    have hterm : ∀ i : Fin m, c i * ((u i).ofLp ⬝ᵥ (B *ᵥ (u i).ofLp)) =
        (B * (c i • Matrix.vecMulVec (u i).ofLp (u i).ofLp)).trace := by
      intro i
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec_eq]
    simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum, hiso, Matrix.mul_one]
  have hMu2_tr : (Mu⁻¹ * Mu⁻¹).trace = ∑ i, (μ i + 4)⁻¹ ^ 2 := by
    rw [hMu_inv, conj_unitary_mul hUu2, conj_unitary_trace hUu2]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hMl2_tr : (Ml⁻¹ * Ml⁻¹).trace = ∑ i, (ν i - 1)⁻¹ ^ 2 := by
    rw [hMl_inv, conj_unitary_mul hUl2, conj_unitary_trace hUl2]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hU_sum_le : ∑ i : Fin m, c i * U_fn i ≤ 1 / 2 := by
    have hsum : ∑ i : Fin m, c i * U_fn i = (Mu⁻¹ * Mu⁻¹).trace / ΔΦu + Mu⁻¹.trace := by
      simp only [U_fn, mul_add, Finset.sum_add_distrib, mul_div_assoc', ← Finset.sum_div]
      simp_rw [Matrix.mulVec_mulVec]
      rw [htrace_iso (Mu⁻¹ * Mu⁻¹), htrace_iso Mu⁻¹]
    have h1 : 4 * (Mu⁻¹ * Mu⁻¹).trace ≤ ΔΦu := by
      rw [hMu2_tr, hΔΦu_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hμi := hμ_pos i
      have hμ4 : 0 < μ i + 4 := by linarith
      have hsq : 4 * (μ i + 4)⁻¹ ^ 2 * (μ i * (μ i + 4)) = 4 * (μ i / (μ i + 4)) := by
        field_simp [hμ4.ne']
      rw [le_div_iff₀ (mul_pos hμi hμ4), hsq]
      have hle1 : μ i / (μ i + 4) ≤ 1 := (div_le_one hμ4).mpr (by linarith)
      linarith
    have _h2 : Mu⁻¹.trace ≤ 1 / 4 := by
      have _hlt : Mu⁻¹.trace ≤ Pu⁻¹.trace := by
        rw [hMu_inv, hPu_inv, conj_unitary_trace hUu2, conj_unitary_trace hUu2]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (inv_le_inv₀ (by linarith [hμ_pos i]) (hμ_pos i)).mpr (by linarith)
      linarith
    have h1' : (Mu⁻¹ * Mu⁻¹).trace / ΔΦu ≤ 1 / 4 := by
      rw [div_le_iff₀ hΔΦu_pos]; linarith
    linarith
  have hL_sum_ge : 2 / 3 ≤ ∑ i : Fin m, c i * L_fn i := by
    have hsum : ∑ i : Fin m, c i * L_fn i = (Ml⁻¹ * Ml⁻¹).trace / ΔΦl - Ml⁻¹.trace := by
      simp only [L_fn, mul_sub, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
      simp_rw [Matrix.mulVec_mulVec]
      rw [htrace_iso (Ml⁻¹ * Ml⁻¹), htrace_iso Ml⁻¹]
    have h1 : ΔΦl ≤ (Ml⁻¹ * Ml⁻¹).trace := by
      rw [hMl2_tr, hΔΦl_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hνi := hν_ge i
      have hν1 : 0 < ν i - 1 := by linarith
      rw [one_div, inv_pow, inv_le_inv₀ (mul_pos (hν_pos i) hν1) (sq_pos_of_pos hν1)]
      nlinarith
    have h2 : Ml⁻¹.trace ≤ 1 / 3 := by
      have hle : Ml⁻¹.trace ≤ (4 / 3 : ℝ) * Pl⁻¹.trace := by
        rw [hMl_inv, hPl_inv, conj_unitary_trace hUl2, conj_unitary_trace hUl2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hνi := hν_ge i
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by linarith) (hν_pos i)]
        linarith
      linarith
    have h1' : 1 ≤ (Ml⁻¹ * Ml⁻¹).trace / ΔΦl := (one_le_div hΔΦl_pos).mpr h1
    linarith
  obtain ⟨j, hj_lt⟩ : ∃ j : Fin m, U_fn j < L_fn j := by
    by_contra! hall
    have hle : ∑ i : Fin m, c i * L_fn i ≤ ∑ i : Fin m, c i * U_fn i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hall i) (hc i).le
    linarith
  have huj_ne : (u j).ofLp ≠ 0 := by
    intro h0
    have hnorm := hu j
    have hnorm0 : ‖u j‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [show ∀ a, (u j) a = 0 from fun a ↦ congrFun h0 a]
    linarith
  have hMu_inv_pos : (Mu⁻¹).PosDef := hMu_pos.inv
  have hMl_inv_pos : (Ml⁻¹).PosDef := hMl_pos.inv
  have hu_Mu_pos : 0 < (u j).ofLp ⬝ᵥ (Mu⁻¹ *ᵥ (u j).ofLp) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hMu_inv_pos).2 huj_ne
  have hu_Mu2_pos : 0 < (u j).ofLp ⬝ᵥ (Mu⁻¹ *ᵥ (Mu⁻¹ *ᵥ (u j).ofLp)) := by
    have hsym : (Mu⁻¹)ᵀ = Mu⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hMu_pos.isHermitian.inv
    have hvec_ne : Mu⁻¹ *ᵥ (u j).ofLp ≠ 0 := by
      intro h0
      have h0' := congrArg (fun z ↦ (u j).ofLp ⬝ᵥ z) h0
      simp only [dotProduct_zero] at h0'
      linarith
    have hdot : (u j).ofLp ⬝ᵥ (Mu⁻¹ *ᵥ (Mu⁻¹ *ᵥ (u j).ofLp)) =
        (Mu⁻¹ *ᵥ (u j).ofLp) ⬝ᵥ (Mu⁻¹ *ᵥ (u j).ofLp) := by
      rw [mulVec_dotProduct_eq, hsym]
    rw [hdot]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, (Mu⁻¹ *ᵥ (u j).ofLp) i₀ ≠ 0 := by
      by_contra! hall; exact hvec_ne (funext hall)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀))
  have hU_pos : 0 < U_fn j := add_pos (div_pos hu_Mu2_pos hΔΦu_pos) hu_Mu_pos
  let t : ℝ := (U_fn j)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hU_pos
  refine ⟨j, t, ht_pos, ?_⟩
  dsimp only
  set v : Fin k → ℝ := (u j).ofLp
  set A' := A + t • Matrix.vecMulVec v v
  have hA'_l : A' - (lb + 1) • 1 = Ml + t • Matrix.vecMulVec v v := by
    simp only [A', Ml]; abel
  have hA'_u : (ub + 4) • 1 - A' = Mu - t • Matrix.vecMulVec v v := by
    simp only [A', Mu]; abel
  have hMl'_pos : (A' - (lb + 1) • 1).PosDef := by
    rw [hA'_l]
    exact hMl_pos.add_posSemidef (posSemidef_smul_real (posSemidef_vecMulVec_self_real v) ht_pos.le)
  have htu_lt : t * (v ⬝ᵥ (Mu⁻¹ *ᵥ v)) < 1 := by
    have hlt : v ⬝ᵥ (Mu⁻¹ *ᵥ v) < U_fn j := by
      simp only [U_fn, v]; linarith [div_pos hu_Mu2_pos hΔΦu_pos]
    calc t * (v ⬝ᵥ (Mu⁻¹ *ᵥ v)) < t * U_fn j := mul_lt_mul_of_pos_left hlt ht_pos
      _ = 1 := inv_mul_cancel₀ hU_pos.ne'
  have hMu'_pos : ((ub + 4) • 1 - A').PosDef := by
    rw [hA'_u]
    exact posDef_sub_smul_vecMulVec hMu_pos ht_pos.le v htu_lt
  have hMu'_tr : ((ub + 4) • 1 - A')⁻¹.trace ≤ 1 / 4 := by
    rw [hA'_u, sub_eq_add_neg, ← neg_smul]
    have hden : 1 + (-t) * (v ⬝ᵥ (Mu⁻¹ *ᵥ v)) ≠ 0 := by linarith
    rw [inv_add_smul_vecMulVec hMu_pos (-t) v hden, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_vecMulVec, smul_eq_mul]
    have hnorm_sq : (Mu⁻¹ *ᵥ v) ⬝ᵥ (Mu⁻¹ *ᵥ v) = v ⬝ᵥ (Mu⁻¹ *ᵥ (Mu⁻¹ *ᵥ v)) := by
      have hsym : (Mu⁻¹)ᵀ = Mu⁻¹ := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hMu_pos.isHermitian.inv
      rw [mulVec_dotProduct_eq, hsym]
    rw [hnorm_sq]
    have hdiff : -t / (1 + -t * (v ⬝ᵥ (Mu⁻¹ *ᵥ v))) * (v ⬝ᵥ (Mu⁻¹ *ᵥ (Mu⁻¹ *ᵥ v))) = -ΔΦu := by
      have hU_eq : U_fn j = (v ⬝ᵥ (Mu⁻¹ *ᵥ (Mu⁻¹ *ᵥ v))) / ΔΦu + v ⬝ᵥ (Mu⁻¹ *ᵥ v) := rfl
      have h1 : 1 - t * (v ⬝ᵥ (Mu⁻¹ *ᵥ v)) =
          t * ((v ⬝ᵥ (Mu⁻¹ *ᵥ (Mu⁻¹ *ᵥ v))) / ΔΦu) := by
        have htU : t * U_fn j = 1 := inv_mul_cancel₀ hU_pos.ne'
        rw [hU_eq, mul_add] at htU
        linarith
      rw [show 1 + -t * (v ⬝ᵥ (Mu⁻¹ *ᵥ v)) = 1 - t * (v ⬝ᵥ (Mu⁻¹ *ᵥ v)) by ring, h1]
      field_simp [ht_pos.ne', hΔΦu_pos.ne', hu_Mu2_pos.ne']
    rw [hdiff]
    linarith [htru]
  have hMl'_tr : (A' - (lb + 1) • 1)⁻¹.trace ≤ 1 / 4 := by
    rw [hA'_l]
    have hv_Ml_nn : 0 ≤ v ⬝ᵥ (Ml⁻¹ *ᵥ v) := by
      simpa [star_trivial] using hMl_inv_pos.posSemidef.dotProduct_mulVec_nonneg v
    have hden_pos : 0 < 1 + t * (v ⬝ᵥ (Ml⁻¹ *ᵥ v)) := by
      linarith [mul_nonneg ht_pos.le hv_Ml_nn]
    rw [inv_add_smul_vecMulVec hMl_pos t v hden_pos.ne', Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_vecMulVec, smul_eq_mul]
    have hnorm_sq : (Ml⁻¹ *ᵥ v) ⬝ᵥ (Ml⁻¹ *ᵥ v) = v ⬝ᵥ (Ml⁻¹ *ᵥ (Ml⁻¹ *ᵥ v)) := by
      have hsym : (Ml⁻¹)ᵀ = Ml⁻¹ := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hMl_pos.isHermitian.inv
      rw [mulVec_dotProduct_eq, hsym]
    rw [hnorm_sq]
    have hdiff_ge : ΔΦl ≤ t / (1 + t * (v ⬝ᵥ (Ml⁻¹ *ᵥ v))) * (v ⬝ᵥ (Ml⁻¹ *ᵥ (Ml⁻¹ *ᵥ v))) := by
      have hL_eq : L_fn j = (v ⬝ᵥ (Ml⁻¹ *ᵥ (Ml⁻¹ *ᵥ v))) / ΔΦl - v ⬝ᵥ (Ml⁻¹ *ᵥ v) := rfl
      have htL : 1 < t * L_fn j := by
        calc 1 = t * U_fn j := (inv_mul_cancel₀ hU_pos.ne').symm
          _ < t * L_fn j := mul_lt_mul_of_pos_left hj_lt ht_pos
      rw [hL_eq, mul_sub] at htL
      have h1 : 1 + t * (v ⬝ᵥ (Ml⁻¹ *ᵥ v)) <
          t * ((v ⬝ᵥ (Ml⁻¹ *ᵥ (Ml⁻¹ *ᵥ v))) / ΔΦl) := by linarith
      rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hden_pos]
      have hle' := mul_le_mul_of_nonneg_left h1.le hΔΦl_pos.le
      calc ΔΦl * (1 + t * (v ⬝ᵥ (Ml⁻¹ *ᵥ v)))
          ≤ ΔΦl * (t * ((v ⬝ᵥ (Ml⁻¹ *ᵥ (Ml⁻¹ *ᵥ v))) / ΔΦl)) := hle'
        _ = (v ⬝ᵥ (Ml⁻¹ *ᵥ (Ml⁻¹ *ᵥ v))) * t := by field_simp [hΔΦl_pos.ne']
    linarith [htrl]
  exact ⟨hMl'_pos, hMu'_pos, hMl'_tr, hMu'_tr⟩

/-- **Batson–Spielman–Srivastava Weighted Spectral Sparsifier**: given unit vectors
`u : Fin m → EuclideanSpace ℝ (Fin k)` (`1 ≤ k`) and weights `c : Fin m → ℝ` with `0 < c i`
forming an isotropic decomposition `∑ i, c i • vecMulVec (u i).ofLp (u i).ofLp = 1`, there exist
`8 * k` indices `j : Fin (8 * k) → Fin m` and positive weights `t : Fin (8 * k) → ℝ` such that
`1 ⪯ ∑ r, t r • vecMulVec (u (j r)).ofLp (u (j r)).ofLp ⪯ 9 • 1` and `∑ r, t r ≤ 9 * k`. -/
theorem exists_bss_spectralSparsifier {k m : ℕ} (hk : 1 ≤ k)
    (u : Fin m → EuclideanSpace ℝ (Fin k)) (hu : ∀ i, ‖u i‖ = 1)
    (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hiso : ∑ i, c i • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1) :
    ∃ (j : Fin (8 * k) → Fin m) (t : Fin (8 * k) → ℝ),
      (∀ r, 0 < t r) ∧
      let H : Matrix (Fin k) (Fin k) ℝ :=
        ∑ r, t r • Matrix.vecMulVec (u (j r)).ofLp (u (j r)).ofLp
      (H - 1).PosSemidef ∧
      ((9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) - H).PosSemidef ∧
      (∑ r, t r) ≤ 9 * (k : ℝ) := by
  have hind : ∀ r : ℕ, ∃ (j : Fin r → Fin m) (t : Fin r → ℝ),
      (∀ i, 0 < t i) ∧
      let A : Matrix (Fin k) (Fin k) ℝ :=
        ∑ i, t i • Matrix.vecMulVec (u (j i)).ofLp (u (j i)).ofLp
      (A - (-4 * (k : ℝ) + (r : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef ∧
      ((4 * (k : ℝ) + 4 * (r : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) - A).PosDef ∧
      (A - (-4 * (k : ℝ) + (r : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.trace ≤ 1 / 4 ∧
      ((4 * (k : ℝ) + 4 * (r : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) - A)⁻¹.trace ≤ 1 / 4 := by
    intro r
    induction r with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_, ?_, ?_, ?_⟩
      · have hpos4k : (0 : ℝ) < 4 * (k : ℝ) := by positivity
        have heq : (∑ i : Fin 0, (Fin.elim0 i : ℝ) •
            Matrix.vecMulVec (u (Fin.elim0 i)).ofLp (u (Fin.elim0 i)).ofLp) -
            (-4 * (k : ℝ) + ((0 : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) =
            (4 * (k : ℝ)) • 1 := by
          simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, add_zero, zero_sub]
          module
        rw [heq]
        exact posDef_smul_real posDef_one_real hpos4k
      · have hpos4k : (0 : ℝ) < 4 * (k : ℝ) := by positivity
        have heq : (4 * (k : ℝ) + 4 * ((0 : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) -
            (∑ i : Fin 0, (Fin.elim0 i : ℝ) •
              Matrix.vecMulVec (u (Fin.elim0 i)).ofLp (u (Fin.elim0 i)).ofLp) =
            (4 * (k : ℝ)) • 1 := by
          simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero,
            sub_zero]
        rw [heq]
        exact posDef_smul_real posDef_one_real hpos4k
      · have heq : (∑ i : Fin 0, (Fin.elim0 i : ℝ) •
            Matrix.vecMulVec (u (Fin.elim0 i)).ofLp (u (Fin.elim0 i)).ofLp) -
            (-4 * (k : ℝ) + ((0 : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) =
            (4 * (k : ℝ)) • 1 := by
          simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, add_zero, zero_sub]
          module
        rw [heq]
        have hinv : ((4 * (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = (4 * (k : ℝ))⁻¹ • 1 := by
          refine Matrix.inv_eq_right_inv ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
            mul_inv_cancel₀ (by positivity), one_smul]
        rw [hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]
        norm_num
      · have heq : (4 * (k : ℝ) + 4 * ((0 : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) -
            (∑ i : Fin 0, (Fin.elim0 i : ℝ) •
              Matrix.vecMulVec (u (Fin.elim0 i)).ofLp (u (Fin.elim0 i)).ofLp) =
            (4 * (k : ℝ)) • 1 := by
          simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero,
            sub_zero]
        rw [heq]
        have hinv : ((4 * (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = (4 * (k : ℝ))⁻¹ • 1 := by
          refine Matrix.inv_eq_right_inv ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
            mul_inv_cancel₀ (by positivity), one_smul]
        rw [hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]
        norm_num
    | succ r ih =>
      obtain ⟨j_prev, t_prev, ht_prev, hPl, hPu, htrl, htru⟩ := ih
      obtain ⟨j_new, t_new, ht_new, hPl', hPu', htrl', htru'⟩ :=
        bss_step hk u hu c hc hiso hPl hPu htrl htru
      let j_next : Fin (r + 1) → Fin m := Fin.snoc (α := fun _ ↦ Fin m) j_prev j_new
      let t_next : Fin (r + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) t_prev t_new
      refine ⟨j_next, t_next, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa [t_next] using ht_new
        | cast i => simpa [t_next] using ht_prev i
      · have hsum_snoc :
            (∑ i : Fin (r + 1), t_next i •
              Matrix.vecMulVec (u (j_next i)).ofLp (u (j_next i)).ofLp) =
            (∑ i : Fin r, t_prev i •
              Matrix.vecMulVec (u (j_prev i)).ofLp (u (j_prev i)).ofLp) +
            t_new • Matrix.vecMulVec (u j_new).ofLp (u j_new).ofLp := by
          rw [Fin.sum_univ_castSucc]
          simp [j_next, t_next, Fin.snoc_castSucc, Fin.snoc_last]
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
        rw [hsum_snoc, hcast]
        have hl_eq : -4 * (k : ℝ) + ((r : ℝ) + 1) = (-4 * (k : ℝ) + (r : ℝ)) + 1 := by ring
        have hu_eq : 4 * (k : ℝ) + 4 * ((r : ℝ) + 1) = (4 * (k : ℝ) + 4 * (r : ℝ)) + 4 := by ring
        rw [hl_eq, hu_eq]
        exact ⟨hPl', hPu', htrl', htru'⟩
  obtain ⟨j, t, ht_pos, hPl, hPu, _, _⟩ := hind (8 * k)
  let t_tilde : Fin (8 * k) → ℝ := fun r ↦ t r / (4 * (k : ℝ))
  have hk_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
  have ht_tilde_pos : ∀ r, 0 < t_tilde r := fun r ↦ div_pos (ht_pos r) hk_pos
  set A := ∑ r : Fin (8 * k), t r • Matrix.vecMulVec (u (j r)).ofLp (u (j r)).ofLp
  set H := ∑ r : Fin (8 * k), t_tilde r • Matrix.vecMulVec (u (j r)).ofLp (u (j r)).ofLp
  have hH_eq : H = (4 * (k : ℝ))⁻¹ • A := by
    simp only [H, t_tilde, A, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul]
  have hPl_eq : A - (-4 * (k : ℝ) + ((8 * k : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) =
      (4 * (k : ℝ)) • (H - 1) := by
    rw [hH_eq, smul_sub, smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring_nf
  have hPu_eq : (4 * (k : ℝ) + 4 * ((8 * k : ℕ) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) - A =
      (4 * (k : ℝ)) • ((9 : ℝ) • 1 - H) := by
    rw [hH_eq, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring_nf
  have hH_lower : (H - 1).PosSemidef := by
    rw [hPl_eq] at hPl
    have hsmul := posSemidef_smul_real hPl.posSemidef (inv_pos.mpr hk_pos).le
    rwa [smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul] at hsmul
  have hH_upper : ((9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) - H).PosSemidef := by
    rw [hPu_eq] at hPu
    have hsmul := posSemidef_smul_real hPu.posSemidef (inv_pos.mpr hk_pos).le
    rwa [smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul] at hsmul
  have htr_u : ∀ i, (Matrix.vecMulVec (u i).ofLp (u i).ofLp).trace = 1 := by
    intro i
    rw [Matrix.trace_vecMulVec, dotProduct_self_eq_norm_sq, hu i, one_pow]
  have hH_tr : H.trace = ∑ r : Fin (8 * k), t_tilde r := by
    simp only [H, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, htr_u, mul_one]
  have htr_nonneg : 0 ≤ ((9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) - H).trace := by
    rw [hH_upper.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hH_upper.eigenvalues_nonneg i
  have hsum_le : ∑ r : Fin (8 * k), t_tilde r ≤ 9 * (k : ℝ) := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      hH_tr] at htr_nonneg
    linarith
  exact ⟨j, t_tilde, ht_tilde_pos, hH_lower, hH_upper, hsum_le⟩

/-! ### 4. Sparse Quadratic-Form Majorization on Finite Sets -/

private lemma quadForm_posSemidef_le_trace {k : ℕ} {A_tilde : Matrix (Fin k) (Fin k) ℝ}
    (hA : A_tilde.PosSemidef) {y : Fin k → ℝ} (hy : y ⬝ᵥ y ≤ 1) :
    y ⬝ᵥ (A_tilde *ᵥ y) ≤ A_tilde.trace := by
  obtain ⟨U, hU1, hU2, hA_spec⟩ := spectral_diag_conj hA.isHermitian
  let lam := hA.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hA.eigenvalues_nonneg
  let z := Uᵀ *ᵥ y
  have hdot_y : y ⬝ᵥ (A_tilde *ᵥ y) = ∑ i, lam i * z i ^ 2 := by
    rw [hA_spec]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [dotProduct_comm y, mulVec_dotProduct_eq U (Matrix.diagonal lam *ᵥ z) y, dotProduct_comm]
    change z ⬝ᵥ (Matrix.diagonal lam *ᵥ z) = _
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hz_sum : ∑ i, z i ^ 2 = y ⬝ᵥ y := by
    calc ∑ i, z i ^ 2 = z ⬝ᵥ z := by simp only [dotProduct, sq]
      _ = (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) := rfl
      _ = y ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ y)) := by rw [mulVec_dotProduct_eq, Matrix.transpose_transpose]
      _ = y ⬝ᵥ ((U * Uᵀ) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ y := by rw [hU1, Matrix.one_mulVec]
  have hz_le : ∀ i, z i ^ 2 ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun l _ ↦ sq_nonneg (z l)) (Finset.mem_univ i)).trans (hz_sum ▸ hy)
  have htr_eq : A_tilde.trace = ∑ i, lam i := by rw [hA_spec, conj_unitary_trace hU2]
  rw [hdot_y, htr_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa using mul_le_mul_of_nonneg_left (hz_le i) (hlam_nn i)

private lemma trace_posSemidef_mul_le_of_one_le {k : ℕ} {H A_tilde : Matrix (Fin k) (Fin k) ℝ}
    (hH_lower : (H - 1).PosSemidef) (hA : A_tilde.PosSemidef) :
    A_tilde.trace ≤ (H * A_tilde).trace := by
  obtain ⟨U, _, hU2, hA_spec⟩ := spectral_diag_conj hA.isHermitian
  let lam := hA.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hA.eigenvalues_nonneg
  have htr_eq : A_tilde.trace = ∑ i, lam i := by rw [hA_spec, conj_unitary_trace hU2]
  have hHtr_eq : (H * A_tilde).trace = ∑ i, lam i * ((U.col i) ⬝ᵥ (H *ᵥ U.col i)) := by
    rw [hA_spec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (H * U * Matrix.diagonal lam) Uᵀ]
    simp only [← Matrix.mul_assoc]
    have hdiag_tr : ((Uᵀ * H * U) * Matrix.diagonal lam).trace =
        ∑ i, lam i * (Uᵀ * H * U) i i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiag_tr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htr_eq, hHtr_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcol_norm : (U.col i) ⬝ᵥ (U.col i) = 1 := by
    have h := congrFun (congrFun hU2 i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, Matrix.col_apply]
      using h
  have hH_col : 1 ≤ (U.col i) ⬝ᵥ (H *ᵥ U.col i) := by
    have h0 := hH_lower.dotProduct_mulVec_nonneg (U.col i)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg,
      hcol_norm] at h0
    exact h0
  simpa using mul_le_mul_of_nonneg_left hH_col (hlam_nn i)

/-- **Sparse Quadratic-Form Majorization**: every finite set `S : Finset (EuclideanSpace ℝ (Fin d))`
contains a subset `S₀ ⊆ S` with `S₀.card ≤ 8 * k`, where
`k = Module.finrank ℝ (Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d))))`, such that for
every positive-semidefinite matrix `A : Matrix (Fin d) (Fin d) ℝ`,
`w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ 9 * k * sup_{v ∈ S₀} (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp))` for all `w ∈ S`. -/
theorem exists_quadraticForm_johnSparsifier {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ S₀ ⊆ S,
      S₀.card ≤
        8 * Module.finrank ℝ (Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ (A : Matrix (Fin d) (Fin d) ℝ), A.PosSemidef → ∀ w ∈ S,
        w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤
          9 * (Module.finrank ℝ (Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) : ℝ) *
            (if h : S₀.Nonempty then S₀.sup' h (fun v ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) else 0) := by
  classical
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  set k : ℕ := Module.finrank ℝ V
  by_cases hk0 : k = 0
  · refine ⟨∅, Finset.empty_subset S, by simp [hk0], fun A _ w hw ↦ ?_⟩
    have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.mp hk0
    have hw_V : w ∈ V := Submodule.subset_span hw
    rw [hV_bot, Submodule.mem_bot] at hw_V
    simp [hw_V, hk0]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let b : OrthonormalBasis (Fin k) ℝ V := stdOrthonormalBasis ℝ V
  let Φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := b.repr
  let S' : Finset (EuclideanSpace ℝ (Fin k)) :=
    S.attach.image fun w ↦ Φ ⟨w.val, Submodule.subset_span w.property⟩
  have hS'_span : Submodule.span ℝ (S' : Set (EuclideanSpace ℝ (Fin k))) = ⊤ := by
    have himg : (S' : Set (EuclideanSpace ℝ (Fin k))) =
        Φ.toLinearMap ''
          ((fun w : V ↦ (w : EuclideanSpace ℝ (Fin d))) ⁻¹'
            (S : Set (EuclideanSpace ℝ (Fin d)))) := by
      ext z
      simp only [S', Finset.coe_image, Finset.coe_attach, Set.mem_image, Set.mem_univ,
        true_and, Set.mem_preimage, Finset.mem_coe]
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩
        exact ⟨⟨w, Submodule.subset_span hw⟩, hw, rfl⟩
      · rintro ⟨⟨w, hwV⟩, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
    have hpre_span : Submodule.span ℝ
        ((fun w : V ↦ (w : EuclideanSpace ℝ (Fin d))) ⁻¹'
          (S : Set (EuclideanSpace ℝ (Fin d)))) = ⊤ := by
      apply Submodule.map_injective_of_injective V.subtype_injective
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      have himgS : V.subtype '' ((fun w : V ↦ (w : EuclideanSpace ℝ (Fin d))) ⁻¹'
          (S : Set (EuclideanSpace ℝ (Fin d)))) = (S : Set (EuclideanSpace ℝ (Fin d))) := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Finset.mem_coe, Submodule.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Submodule.subset_span hx, hx⟩⟩
      rw [himgS]
    rw [himg, ← Submodule.map_span, hpre_span, Submodule.map_top]
    exact LinearEquiv.range Φ.toLinearEquiv
  obtain ⟨p, hp_nn, _hp_sum, hM_pos, hM_le, hM_eq⟩ :=
    exists_kieferWolfowitz_weights hk S' hS'_span
  set M : Matrix (Fin k) (Fin k) ℝ := ∑ z : S', p z • Matrix.vecMulVec z.val.ofLp z.val.ofLp
  obtain ⟨R, hR_pos, hRR, hRR_inv⟩ := exists_sqrt_of_posDef hM_pos
  let _ : Invertible R := hR_pos.isUnit.invertible
  have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_pos.isHermitian.inv
  let B : Matrix (Fin k) (Fin k) ℝ := (Real.sqrt k)⁻¹ • R⁻¹
  have hB_sym : Bᵀ = B := by simp [B, hRinv_sym]
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hBB : Bᵀ * B = (k : ℝ)⁻¹ • M⁻¹ := by
    rw [hB_sym]
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRR_inv]
    rw [← mul_inv, Real.mul_self_sqrt hk_real_pos.le]
  have hBMB : B * M * Bᵀ = (k : ℝ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [hB_sym]
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hRMR : R⁻¹ * M * R⁻¹ = 1 := by
      rw [← hRR]
      calc R⁻¹ * (R * R) * R⁻¹ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    rw [hRMR, ← mul_inv, Real.mul_self_sqrt hk_real_pos.le]
  let Binv : Matrix (Fin k) (Fin k) ℝ := Real.sqrt k • R
  have _hB_Binv : B * Binv = 1 := by
    simp only [B, Binv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.inv_mul_of_invertible]
    rw [mul_comm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hk_real_pos), one_smul]
  have hBinv_B : Binv * B = 1 := by
    simp only [B, Binv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_inv_of_invertible]
    rw [mul_comm, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hk_real_pos), one_smul]
  let S_supp : Finset S' := Finset.univ.filter fun z ↦ 0 < p z
  let e_supp : Fin S_supp.card ≃ S_supp := S_supp.equivFin.symm
  let u : Fin S_supp.card → EuclideanSpace ℝ (Fin k) :=
    fun i ↦ WithLp.toLp 2 (B *ᵥ (e_supp i).val.val.ofLp)
  let c : Fin S_supp.card → ℝ := fun i ↦ (k : ℝ) * p (e_supp i).val
  have hu_norm_sq : ∀ z : S', (B *ᵥ z.val.ofLp) ⬝ᵥ (B *ᵥ z.val.ofLp) ≤ 1 := by
    intro z
    have hdot : (B *ᵥ z.val.ofLp) ⬝ᵥ (B *ᵥ z.val.ofLp) =
        z.val.ofLp ⬝ᵥ ((Bᵀ * B) *ᵥ z.val.ofLp) := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
    rw [hdot, hBB, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    calc (k : ℝ)⁻¹ * (z.val.ofLp ⬝ᵥ (M⁻¹ *ᵥ z.val.ofLp))
        ≤ (k : ℝ)⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_left (hM_le z) (inv_nonneg.mpr hk_real_pos.le)
      _ = 1 := inv_mul_cancel₀ hk_real_pos.ne'
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    have hi_pos : 0 < p (e_supp i).val := (Finset.mem_filter.mp (e_supp i).property).2
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [← dotProduct_self_eq_norm_sq (u i)]
      have hdot : (u i).ofLp ⬝ᵥ (u i).ofLp =
          (e_supp i).val.val.ofLp ⬝ᵥ ((Bᵀ * B) *ᵥ (e_supp i).val.val.ofLp) := by
        change (B *ᵥ (e_supp i).val.val.ofLp) ⬝ᵥ (B *ᵥ (e_supp i).val.val.ofLp) = _
        rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      rw [hdot, hBB, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hM_eq _ hi_pos]
      exact inv_mul_cancel₀ hk_real_pos.ne'
    have hnn := norm_nonneg (u i)
    nlinarith
  have hc : ∀ i, 0 < c i := fun i ↦ mul_pos hk_real_pos (Finset.mem_filter.mp (e_supp i).property).2
  have hiso : ∑ i, c i • Matrix.vecMulVec (u i).ofLp (u i).ofLp = 1 := by
    have hsum_equiv : (∑ i : Fin S_supp.card, c i • Matrix.vecMulVec (u i).ofLp (u i).ofLp) =
        ∑ z ∈ S_supp, ((k : ℝ) * p z) •
          Matrix.vecMulVec (B *ᵥ z.val.ofLp) (B *ᵥ z.val.ofLp) := by
      rw [← Finset.sum_coe_sort S_supp
        (fun z ↦ ((k : ℝ) * p z) • Matrix.vecMulVec (B *ᵥ z.val.ofLp) (B *ᵥ z.val.ofLp)),
        ← Equiv.sum_comp e_supp]
    have hsum_all : (∑ z ∈ S_supp, ((k : ℝ) * p z) •
          Matrix.vecMulVec (B *ᵥ z.val.ofLp) (B *ᵥ z.val.ofLp)) =
        ∑ z : S', ((k : ℝ) * p z) •
          Matrix.vecMulVec (B *ᵥ z.val.ofLp) (B *ᵥ z.val.ofLp) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz_not ↦ ?_
      have hz0 : p z = 0 := by
        by_contra hne
        exact hz_not (Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          lt_of_le_of_ne (hp_nn z) (Ne.symm hne)⟩)
      simp [hz0]
    have hfactor : ∀ z : S', ((k : ℝ) * p z) •
          Matrix.vecMulVec (B *ᵥ z.val.ofLp) (B *ᵥ z.val.ofLp) =
        B * (((k : ℝ) * p z) • Matrix.vecMulVec z.val.ofLp z.val.ofLp) * Bᵀ := by
      intro z
      calc ((k : ℝ) * p z) • Matrix.vecMulVec (B *ᵥ z.val.ofLp) (B *ᵥ z.val.ofLp)
          = ((k : ℝ) * p z) • (B * Matrix.vecMulVec z.val.ofLp z.val.ofLp * Bᵀ) := by
            rw [mul_vecMulVec_eq, vecMulVec_mul_eq, Matrix.transpose_transpose]
        _ = B * (((k : ℝ) * p z) • Matrix.vecMulVec z.val.ofLp z.val.ofLp) * Bᵀ := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum_equiv, hsum_all]
    simp_rw [hfactor, ← Matrix.sum_mul, ← Matrix.mul_sum]
    have hM_k : (∑ z : S', ((k : ℝ) * p z) • Matrix.vecMulVec z.val.ofLp z.val.ofLp) =
        (k : ℝ) • M := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [smul_smul]
    rw [hM_k, Matrix.mul_smul, Matrix.smul_mul, hBMB, smul_smul,
      mul_inv_cancel₀ hk_real_pos.ne', one_smul]
  obtain ⟨j, t, ht_pos, hH_lower, _, ht_sum⟩ :=
    exists_bss_spectralSparsifier hk u hu c hc hiso
  set H : Matrix (Fin k) (Fin k) ℝ :=
    ∑ r, t r • Matrix.vecMulVec (u (j r)).ofLp (u (j r)).ofLp
  have hpre' : ∀ z : S', ∃ v : S, Φ ⟨v.val, Submodule.subset_span v.property⟩ = z.val := by
    intro z
    obtain ⟨w, _, hzw⟩ := Finset.mem_image.mp z.property
    exact ⟨w, hzw⟩
  let pick : S' → S := fun z ↦ (hpre' z).choose
  have hpick : ∀ z : S', Φ ⟨(pick z).val, Submodule.subset_span (pick z).property⟩ = z.val :=
    fun z ↦ (hpre' z).choose_spec
  let v_of : Fin (8 * k) → S := fun r ↦ pick (e_supp (j r)).val
  let S₀ : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image fun r ↦ (v_of r).val
  have hS₀_sub : S₀ ⊆ S := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact (v_of r).property
  have hS₀_card : S₀.card ≤ 8 * k := by
    calc S₀.card ≤ (Finset.univ : Finset (Fin (8 * k))).card := Finset.card_image_le
      _ = 8 * k := Finset.card_fin _
  have hS₀_ne : S₀.Nonempty := by
    refine ⟨(v_of ⟨0, by omega⟩).val, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  refine ⟨S₀, hS₀_sub, hS₀_card, fun A hA w hwS ↦ ?_⟩
  let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    V.subtype.comp (Φ.symm.toLinearMap)
  let T_lin : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun y ↦ (T (WithLp.toLp 2 (Binv *ᵥ y))).ofLp
      map_add' := fun y₁ y₂ ↦ by
        simp only [Matrix.mulVec_add]
        have h : WithLp.toLp 2 (Binv *ᵥ y₁ + Binv *ᵥ y₂) =
            WithLp.toLp 2 (Binv *ᵥ y₁) + WithLp.toLp 2 (Binv *ᵥ y₂) := rfl
        rw [h, map_add]
        rfl
      map_smul' := fun r y ↦ by
        simp only [Matrix.mulVec_smul, RingHom.id_apply]
        have h : WithLp.toLp 2 (r • (Binv *ᵥ y)) = r • WithLp.toLp 2 (Binv *ᵥ y) := rfl
        rw [h, map_smul]
        rfl }
  let M_T : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun a b ↦ T_lin (Pi.single b 1) a
  have hMT_mulVec : ∀ y : Fin k → ℝ,
      M_T *ᵥ y = (T (WithLp.toLp 2 (Binv *ᵥ y))).ofLp := by
    intro y
    have hy : y = ∑ b : Fin k, y b • Pi.single b (1 : ℝ) := by
      ext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro b _ hbl
        simp [hbl.symm]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hsum_T : T_lin (∑ b : Fin k, y b • Pi.single b (1 : ℝ)) =
        ∑ b : Fin k, y b • T_lin (Pi.single b 1) := by
      simp only [map_sum, map_smul]
    ext a
    calc (M_T *ᵥ y) a = ∑ b : Fin k, T_lin (Pi.single b 1) a * y b := rfl
      _ = ∑ b : Fin k, (y b • T_lin (Pi.single b 1)) a := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [mul_comm]
      _ = (∑ b : Fin k, y b • T_lin (Pi.single b 1)) a := (Finset.sum_apply a _ _).symm
      _ = T_lin (∑ b : Fin k, y b • Pi.single b 1) a := by rw [← hsum_T]
      _ = (T (WithLp.toLp 2 (Binv *ᵥ y))).ofLp a := by rw [← hy]; rfl
  have hMT_pullback : ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ V),
      M_T *ᵥ (B *ᵥ (Φ ⟨x, hx⟩).ofLp) = x.ofLp := by
    intro x hx
    rw [hMT_mulVec, Matrix.mulVec_mulVec, hBinv_B, Matrix.one_mulVec]
    have hcoe : (WithLp.toLp 2 (Φ ⟨x, hx⟩).ofLp) = Φ ⟨x, hx⟩ := rfl
    rw [hcoe]
    simp [T]
  let A_tilde : Matrix (Fin k) (Fin k) ℝ := M_Tᵀ * A * M_T
  have hA_tilde_psd : A_tilde.PosSemidef := by
    simpa [A_tilde, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same M_T
  have hquad_pull : ∀ (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ V),
      x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
        (B *ᵥ (Φ ⟨x, hx⟩).ofLp) ⬝ᵥ (A_tilde *ᵥ (B *ᵥ (Φ ⟨x, hx⟩).ofLp)) := by
    intro x hx
    set y := B *ᵥ (Φ ⟨x, hx⟩).ofLp
    calc x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)
        = (M_T *ᵥ y) ⬝ᵥ (A *ᵥ (M_T *ᵥ y)) := by rw [hMT_pullback x hx]
      _ = y ⬝ᵥ (M_Tᵀ *ᵥ (A *ᵥ (M_T *ᵥ y))) := mulVec_dotProduct_eq M_T y (A *ᵥ (M_T *ᵥ y))
      _ = y ⬝ᵥ (A_tilde *ᵥ y) := by simp only [A_tilde, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hquad_le_tr : ∀ y : Fin k → ℝ, y ⬝ᵥ y ≤ 1 → y ⬝ᵥ (A_tilde *ᵥ y) ≤ A_tilde.trace :=
    fun _ hy ↦ quadForm_posSemidef_le_trace hA_tilde_psd hy
  have htr_le_H : A_tilde.trace ≤ (H * A_tilde).trace :=
    trace_posSemidef_mul_le_of_one_le hH_lower hA_tilde_psd
  have hHA_eq : (H * A_tilde).trace =
      ∑ r : Fin (8 * k), t r * ((v_of r).val.ofLp ⬝ᵥ (A *ᵥ (v_of r).val.ofLp)) := by
    simp only [H, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [Matrix.trace_mul_comm, trace_mul_vecMulVec_eq]
    have hu_eq : (u (j r)).ofLp =
      B *ᵥ (Φ ⟨(v_of r).val, Submodule.subset_span (v_of r).property⟩).ofLp := by
      simp only [u, v_of, hpick]
    rw [hu_eq, ← hquad_pull (v_of r).val (Submodule.subset_span (v_of r).property)]
  set M_sup := S₀.sup' hS₀_ne fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
  have hM_sup_nn : 0 ≤ M_sup := by
    obtain ⟨v0, hv0⟩ := hS₀_ne
    have h0 : 0 ≤ v0.ofLp ⬝ᵥ (A *ᵥ v0.ofLp) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_nonneg v0.ofLp
    exact h0.trans (Finset.le_sup' (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) hv0)
  have hHA_le : (H * A_tilde).trace ≤ 9 * (k : ℝ) * M_sup := by
    rw [hHA_eq]
    have hsum1 : ∑ r : Fin (8 * k), t r * ((v_of r).val.ofLp ⬝ᵥ (A *ᵥ (v_of r).val.ofLp)) ≤
        ∑ r : Fin (8 * k), t r * M_sup := by
      refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (ht_pos r).le
      exact Finset.le_sup' (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp))
        (Finset.mem_image_of_mem (fun r : Fin (8 * k) ↦ (v_of r).val) (Finset.mem_univ r))
    rw [← Finset.sum_mul] at hsum1
    exact hsum1.trans (mul_le_mul_of_nonneg_right ht_sum hM_sup_nn)
  let zw : S' := ⟨Φ ⟨w, Submodule.subset_span hwS⟩,
    Finset.mem_image.mpr ⟨⟨w, hwS⟩, Finset.mem_attach S _, rfl⟩⟩
  have hw_le_tr : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) ≤ A_tilde.trace := by
    rw [hquad_pull w (Submodule.subset_span hwS)]
    exact hquad_le_tr (B *ᵥ zw.val.ofLp) (hu_norm_sq zw)
  simp only [hS₀_ne, ↓reduceDIte]
  exact hw_le_tr.trans (htr_le_H.trans hHA_le)

end PaperLib.Matrix

end
