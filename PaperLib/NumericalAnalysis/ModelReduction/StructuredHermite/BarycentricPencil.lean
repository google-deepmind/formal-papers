/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.BarycentricRational
public import PaperLib.NumericalAnalysis.Approximation.BarycentricRational
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bidiagonal Pencil Realizations and Shifted Series of Barycentric Rationals

This module constructs the $(n + 1) \times (n + 1)$ bidiagonal linear matrix pencil realization
$D(t, w) + s E_n$ of a scalar barycentric rational function $r_{t, f, w}(s)$ and establishes its
determinant identity, exact determinant and spectral equivalence with the $(n + 2) \times (n + 2)$
Nakatsukasa–Sète–Trefethen bordered arrowhead pencil (`RatFunc.barycentricPencilE`,
`RatFunc.barycentricPencilB`), exact rational evaluation off and at support nodes, shifted
resolvent realization around $s_0 \in \mathbb{C}$, $\ell^\infty$-operator-norm Neumann series, and
exact iterated complex derivative formulas via matrix powers.

## Main declarations

* `Complex.barycentricPencilD`, `Complex.bidiagonalBarycentricPencilE` (with transparent
  compatibility alias `Complex.barycentricPencilE`, distinct from the $(|\iota| + 1) \times
  (|\iota| + 1)$ bordered arrowhead matrix `RatFunc.barycentricPencilE`),
  `Complex.barycentricPencilA`, `Complex.barycentricPencilB`: bidiagonal barycentric pencil
  matrices and boundary vectors.
* `Complex.det_barycentricPencilD_add_smul`, `Complex.isUnit_barycentricPencilD_add_smul_iff`,
  `Complex.isUnit_barycentricPencilD_add_smul_iff_barycentricDen_ne_zero`,
  `Complex.isUnit_barycentricPencilD_add_smul_support_iff`: determinant identity and unit criteria.
* `Complex.barycentricDenPoly_eq_ratFunc_barycentricClearPoly`,
  `Complex.det_barycentricPencilD_add_smul_eq_neg_one_pow_mul_det_arrowhead`,
  `Complex.isUnit_barycentricPencilD_add_smul_iff_isUnit_arrowhead`,
  `Complex.not_isUnit_barycentricPencilD_add_smul_iff_exists_arrowhead_eigenvector`: exact
  determinant, nonsingularity, and generalized-eigenvalue comparison with the bordered arrowhead
  pencil in `PaperLib.NumericalAnalysis.Approximation.BarycentricRational`.
* `Complex.barycentricPencil_eval_of_notMem_range`, `Complex.barycentricPencil_eval`: exact
  resolvent realization of `Complex.barycentricEval` off and at support points.
* `Complex.barycentricShiftedD`, `Complex.barycentricShiftedB`, `Complex.barycentricShiftedEval`,
  `Complex.barycentricPencilD_add_smul_eq_mul_one_sub`,
  `Complex.isUnit_one_sub_barycentricShiftedD_iff`,
  `Complex.barycentricShiftedEval_eq_pencil_eval`,
  `Complex.barycentricShiftedEval_eq_barycentricEval`: shifted resolvent realization.
* `Complex.analyticAt_dotProduct_one_sub_smul_inv_mulVec`,
  `Complex.hasSum_dotProduct_one_sub_smul_inv_mulVec`,
  `Complex.isUnit_and_hasSum_dotProduct_one_sub_smul_inv_mulVec`,
  `Complex.iteratedDeriv_dotProduct_one_sub_smul_inv_mulVec`,
  `Complex.analyticAt_barycentricShiftedEval`, `Complex.hasSum_barycentricShiftedEval`,
  `Complex.isUnit_and_hasSum_barycentricShiftedEval`,
  `Complex.iteratedDeriv_barycentricShiftedEval`, `Complex.analyticAt_barycentricEval`,
  `Complex.iteratedDeriv_barycentricEval`: analyticity, Neumann series, and Taylor derivatives.
* `Complex.barycentricPencil_fin2_witness`, `Complex.not_isUnit_barycentricPencil_fin2_witness`,
  `Complex.barycentricPencil_arrowhead_bridge_fin2_witness`: concrete `Fin 2` positive,
  pole-sharpness, and arrowhead-comparison witnesses.

## Formalization notes

None.

## References

* Quirin Aumann, Steffen W. R. Werner, *Structured model order reduction for vibro-acoustic
  problems using interpolation and balancing methods*, arXiv:2201.06518 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Matrix Polynomial Set Topology

namespace Complex

/-! ### Bidiagonal Barycentric Pencil Matrices and Vectors -/

section Definitions

/-- The $(n + 1) \times (n + 1)$ bidiagonal barycentric matrix $D(t, w)$ with top row $w_j$ and
difference rows having $-t_r$ at $r$, $t_{r + 1}$ at $r + 1$, and $0$ elsewhere. -/
def barycentricPencilD {n : ℕ} (t w : Fin (n + 1) → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.cases (w j)
    (fun r ↦ if j = r.castSucc then -t r.castSucc else if j = r.succ then t r.succ else 0) i

/-- Definitional formula for `Complex.barycentricPencilD`. -/
theorem barycentricPencilD_def {n : ℕ} (t w : Fin (n + 1) → ℂ) :
    barycentricPencilD t w = Matrix.of fun i j ↦ Fin.cases (w j)
      (fun r ↦ if j = r.castSucc then -t r.castSucc else if j = r.succ then t r.succ else 0) i := by
  rfl

/-- Row `0` of `Complex.barycentricPencilD` records the barycentric weights `w`. -/
@[simp, grind =] theorem barycentricPencilD_zero {n : ℕ} (t w : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) : barycentricPencilD t w 0 j = w j := by simp [barycentricPencilD_def]

/-- Row `r.succ` of `Complex.barycentricPencilD` has `-t r.castSucc` at `r.castSucc`, `t r.succ` at
`r.succ`, and `0` elsewhere. -/
@[simp, grind =] theorem barycentricPencilD_succ {n : ℕ} (t w : Fin (n + 1) → ℂ) (r : Fin n)
    (j : Fin (n + 1)) : barycentricPencilD t w r.succ j =
      if j = r.castSucc then -t r.castSucc else if j = r.succ then t r.succ else 0 := by
  simp [barycentricPencilD_def]

/-- The $(n + 1) \times (n + 1)$ bidiagonal descriptor matrix $E_n$ with zero top row and rows
$r + 1$ having $1$ at $r$, $-1$ at $r + 1$, and $0$ elsewhere. Unlike `RatFunc.barycentricPencilE`
(the $(|\iota| + 1) \times (|\iota| + 1)$ Nakatsukasa–Sète–Trefethen bordered arrowhead matrix
$E_{t, \beta}$ on `Option ι` encoding support points and weights),
`Complex.bidiagonalBarycentricPencilE n` is a constant $(n + 1) \times (n + 1)$ bidiagonal
difference matrix on `Fin (n + 1)` acting as the frequency multiplier in $D(t, w) + s E_n$. -/
def bidiagonalBarycentricPencilE (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.cases 0
    (fun r ↦ if j = r.castSucc then 1 else if j = r.succ then -1 else 0) i

/-- Definitional formula for `Complex.bidiagonalBarycentricPencilE`. -/
theorem bidiagonalBarycentricPencilE_def (n : ℕ) :
    bidiagonalBarycentricPencilE n = Matrix.of fun i j ↦ Fin.cases 0
      (fun r ↦ if j = r.castSucc then 1 else if j = r.succ then -1 else 0) i := by rfl

/-- Row `0` of `Complex.bidiagonalBarycentricPencilE` vanishes identically. -/
@[simp, grind =] theorem bidiagonalBarycentricPencilE_zero (n : ℕ) (j : Fin (n + 1)) :
    bidiagonalBarycentricPencilE n 0 j = 0 := by simp [bidiagonalBarycentricPencilE_def]

/-- Row `r.succ` of `Complex.bidiagonalBarycentricPencilE` has `1` at `r.castSucc`, `-1` at
`r.succ`, and `0` elsewhere. -/
@[simp, grind =] theorem bidiagonalBarycentricPencilE_succ {n : ℕ} (r : Fin n)
    (j : Fin (n + 1)) :
    bidiagonalBarycentricPencilE n r.succ j =
      if j = r.castSucc then 1 else if j = r.succ then -1 else 0 := by
  simp [bidiagonalBarycentricPencilE_def]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `Complex.bidiagonalBarycentricPencilE`. Distinct from
`RatFunc.barycentricPencilE`, which is the $(|\iota| + 1) \times (|\iota| + 1)$ Nakatsukasa–Sète–
Trefethen bordered arrowhead matrix $E_{t, \beta}$ on `Option ι`. -/
abbrev barycentricPencilE (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  bidiagonalBarycentricPencilE n

/-- Definitional formula for `Complex.barycentricPencilE`. -/
theorem barycentricPencilE_def (n : ℕ) :
    barycentricPencilE n = Matrix.of fun i j ↦ Fin.cases 0
      (fun r ↦ if j = r.castSucc then 1 else if j = r.succ then -1 else 0) i := by rfl

/-- Row `0` of `Complex.barycentricPencilE` vanishes identically. -/
theorem barycentricPencilE_zero (n : ℕ) (j : Fin (n + 1)) :
    barycentricPencilE n 0 j = 0 :=
  bidiagonalBarycentricPencilE_zero n j

/-- Row `r.succ` of `Complex.barycentricPencilE` has `1` at `r.castSucc`, `-1` at `r.succ`, and `0`
elsewhere. -/
theorem barycentricPencilE_succ {n : ℕ} (r : Fin n) (j : Fin (n + 1)) :
    barycentricPencilE n r.succ j =
      if j = r.castSucc then 1 else if j = r.succ then -1 else 0 :=
  bidiagonalBarycentricPencilE_succ r j

/-- Value-weight output vector $a(f, w)_j = w_j f_j$ for the bidiagonal barycentric realization. -/
def barycentricPencilA {n : ℕ} (f w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := fun j ↦ w j * f j

/-- Definitional formula for `Complex.barycentricPencilA`. -/
theorem barycentricPencilA_def {n : ℕ} (f w : Fin (n + 1) → ℂ) :
    barycentricPencilA f w = fun j ↦ w j * f j := by rfl

/-- Entrywise evaluation of `Complex.barycentricPencilA`. -/
@[simp, grind =] theorem barycentricPencilA_apply {n : ℕ} (f w : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) : barycentricPencilA f w j = w j * f j := by rfl

/-- First standard basis vector $b_n = e_0 \in \mathbb{C}^{n + 1}$. -/
def barycentricPencilB (n : ℕ) : Fin (n + 1) → ℂ := fun j ↦ if j = 0 then 1 else 0

/-- Definitional formula for `Complex.barycentricPencilB`. -/
theorem barycentricPencilB_def (n : ℕ) :
    barycentricPencilB n = fun j ↦ if j = 0 then 1 else 0 := by rfl

/-- Entry `0` of `Complex.barycentricPencilB` is `1`. -/
@[simp, grind =] theorem barycentricPencilB_zero (n : ℕ) : barycentricPencilB n 0 = 1 := by rfl

/-- Entry `r.succ` of `Complex.barycentricPencilB` is `0`. -/
@[simp, grind =] theorem barycentricPencilB_succ {n : ℕ} (r : Fin n) :
    barycentricPencilB n r.succ = 0 := by simp [barycentricPencilB_def]

end Definitions

/-! ### Determinant Identity and Exact Barycentric Realization -/

section DeterminantAndEval

private lemma barycentricPencil_add_smul_succ_apply {n : ℕ} (t w : Fin (n + 1) → ℂ) (s : ℂ)
    (r : Fin n) (j : Fin (n + 1)) :
    (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) r.succ j =
      if j = r.castSucc then s - t r.castSucc else if j = r.succ then -(s - t r.succ) else 0 := by
  simp only [Matrix.add_apply, Matrix.smul_apply, barycentricPencilD_succ,
    bidiagonalBarycentricPencilE_succ, smul_eq_mul]
  split_ifs <;> ring

private lemma barycentricPencil_submatrix_succ_eq {m : ℕ} (t w : Fin (m + 2) → ℂ) (s : ℂ)
    (k : Fin (m + 1)) :
    ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1)).submatrix
        (Fin.succ ∘ Fin.succ) (Fin.succ ∘ k.succAbove)) =
      (barycentricPencilD (t ∘ Fin.succ) (w ∘ Fin.succ) +
        s • bidiagonalBarycentricPencilE m).submatrix Fin.succ k.succAbove := by
  ext u c
  simp only [Matrix.submatrix_apply, Function.comp_apply, barycentricPencil_add_smul_succ_apply,
    ← Fin.succ_castSucc, Fin.succ_inj]

private lemma det_submatrix_barycentricPencil_succ :
    ∀ {n : ℕ} (t w : Fin (n + 1) → ℂ) (s : ℂ) (j : Fin (n + 1)),
      ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n).submatrix
          Fin.succ j.succAbove).det =
        (-1 : ℂ) ^ n * (-1 : ℂ) ^ (j : ℕ) * ∏ r : Fin n, (s - t (j.succAbove r))
  | 0, _, _, _, j => by simp [Fin.eq_zero j]
  | m + 1, t, w, s, j => by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · let M := (barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1)).submatrix
        Fin.succ (0 : Fin (m + 2)).succAbove
      change M.det = _
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
      · have h00 : M 0 0 = -(s - t ((0 : Fin (m + 2)).succAbove 0)) := by
          change (barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1))
            (0 : Fin (m + 1)).succ ((0 : Fin (m + 2)).succAbove 0) = _
          rw [Fin.succAbove_zero, barycentricPencil_add_smul_succ_apply]; simp
        have hsub : M.submatrix Fin.succ ((0 : Fin (m + 1)).succAbove) =
            (barycentricPencilD (t ∘ Fin.succ) (w ∘ Fin.succ) +
              s • bidiagonalBarycentricPencilE m).submatrix
                Fin.succ (0 : Fin (m + 1)).succAbove := by
          simpa only [M, Matrix.submatrix_submatrix, Fin.succAbove_zero] using
            barycentricPencil_submatrix_succ_eq t w s 0
        rw [Fin.val_zero, pow_zero, one_mul, h00, hsub,
          det_submatrix_barycentricPencil_succ (t ∘ Fin.succ) (w ∘ Fin.succ) s 0,
          Fin.prod_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.succAbove_zero, Function.comp_apply,
          pow_succ]
        ring
      · intro c _ hc0
        obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero hc0
        have h0 : M 0 u.succ = 0 := by
          change (barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1))
            (0 : Fin (m + 1)).succ ((0 : Fin (m + 2)).succAbove u.succ) = 0
          rw [Fin.succAbove_zero, barycentricPencil_add_smul_succ_apply]
          split_ifs with h1 h2
          · exact absurd h1 (Fin.succ_ne_zero _)
          · exact absurd (Fin.succ_inj.mp h2) (Fin.succ_ne_zero u)
          · rfl
        rw [h0, mul_zero, zero_mul]
      · exact fun h ↦ (h (Finset.mem_univ 0)).elim
    · let M := (barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1)).submatrix
        Fin.succ k.succ.succAbove
      change M.det = _
      have hk0 : k.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
      · have h00 : M 0 0 = s - t (k.succ.succAbove 0) := by
          change (barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1))
            (0 : Fin (m + 1)).succ (k.succ.succAbove 0) = _
          rw [hk0, barycentricPencil_add_smul_succ_apply]; simp
        have hsucc : k.succ.succAbove ∘ Fin.succ = Fin.succ ∘ k.succAbove :=
          funext fun c ↦ Fin.succ_succAbove_succ k c
        have hsub : M.submatrix ((0 : Fin (m + 1)).succAbove) Fin.succ =
            (barycentricPencilD (t ∘ Fin.succ) (w ∘ Fin.succ) +
              s • bidiagonalBarycentricPencilE m).submatrix Fin.succ k.succAbove := by
          rw [Fin.succAbove_zero]
          change (barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1)).submatrix
            (Fin.succ ∘ Fin.succ) (k.succ.succAbove ∘ Fin.succ) = _
          rw [hsucc]; exact barycentricPencil_submatrix_succ_eq t w s k
        have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (k : ℕ) =
            (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (k.succ : ℕ) := by
          rw [Fin.val_succ, pow_succ, pow_succ]; ring
        rw [Fin.val_zero, pow_zero, one_mul, h00, hsub,
          det_submatrix_barycentricPencil_succ (t ∘ Fin.succ) (w ∘ Fin.succ) s k,
          Fin.prod_univ_succ, hsign]
        simp only [Function.comp_apply, Fin.succ_succAbove_succ]; ring
      · intro i _ hi0
        obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        have h0 : M u.succ 0 = 0 := by
          change (barycentricPencilD t w + s • bidiagonalBarycentricPencilE (m + 1))
            u.succ.succ (k.succ.succAbove 0) = 0
          rw [hk0, barycentricPencil_add_smul_succ_apply]
          split_ifs with h1 h2
          · rw [← Fin.succ_castSucc] at h1; exact absurd h1.symm (Fin.succ_ne_zero _)
          · exact absurd h2.symm (Fin.succ_ne_zero _)
          · rfl
        rw [h0, mul_zero, zero_mul]
      · exact fun h ↦ (h (Finset.mem_univ 0)).elim

/-- Exact determinant identity $\det(D(t, w) + s E_n) = (-1)^n p_{\mathrm{den}}(t, w; s)$. -/
theorem det_barycentricPencilD_add_smul {n : ℕ} (t w : Fin (n + 1) → ℂ) (s : ℂ) :
    (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n).det =
      (-1 : ℂ) ^ n * (barycentricDenPoly t w).eval s := by
  rw [Matrix.det_succ_row_zero]
  have hterm : ∀ j : Fin (n + 1),
      (-1 : ℂ) ^ (j : ℕ) * (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) 0 j *
        ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n).submatrix
          Fin.succ j.succAbove).det =
        (-1 : ℂ) ^ n * (w j * ∏ r ∈ Finset.univ.erase j, (s - t r)) := fun j ↦ by
    have h0j : (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) 0 j = w j := by simp
    rw [h0j, det_submatrix_barycentricPencil_succ t w s j]
    have hprod : ∏ r : Fin n, (s - t (j.succAbove r)) = ∏ r ∈ Finset.univ.erase j, (s - t r) := by
      have herase : Finset.univ.erase j = Finset.univ.map (Fin.succAboveEmb j) := by
        rw [Fin.univ_succAbove n j, Finset.erase_cons]
      rw [herase, Finset.prod_map]; rfl
    have hsq : (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (j : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hprod]
    linear_combination (-1 : ℂ) ^ n * w j * (∏ r ∈ Finset.univ.erase j, (s - t r)) * hsq
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [barycentricDenPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X]

/-- The pencil $D(t, w) + s E_n$ is a unit iff `(barycentricDenPoly t w).eval s ≠ 0`. -/
theorem isUnit_barycentricPencilD_add_smul_iff {n : ℕ} (t w : Fin (n + 1) → ℂ) (s : ℂ) :
    IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) ↔
      (barycentricDenPoly t w).eval s ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_barycentricPencilD_add_smul]
  exact mul_ne_zero_iff_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- Away from `Set.range t`, $D(t, w) + s E_n$ is a unit iff `barycentricDen t w s ≠ 0`. -/
theorem isUnit_barycentricPencilD_add_smul_iff_barycentricDen_ne_zero {n : ℕ}
    {t w : Fin (n + 1) → ℂ} {s : ℂ} (hs : s ∉ Set.range t) :
    IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) ↔
      barycentricDen t w s ≠ 0 := by
  rw [isUnit_barycentricPencilD_add_smul_iff, eval_barycentricDenPoly_eq t w hs]
  exact mul_ne_zero_iff_left
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr fun h ↦ hs ⟨j, h.symm⟩)

private lemma eval_barycentricDenPoly_support {n : ℕ} (t w : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    (barycentricDenPoly t w).eval (t k) = w k * ∏ j ∈ Finset.univ.erase k, (t k - t j) := by
  rw [barycentricDenPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X]
  refine Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmk.symm, Finset.mem_univ k⟩) (sub_self _),
    mul_zero]

/-- For injective `t`, $D(t, w) + t_k E_n$ is a unit iff `w k ≠ 0`. -/
theorem isUnit_barycentricPencilD_add_smul_support_iff {n : ℕ} {t w : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) (k : Fin (n + 1)) :
    IsUnit (barycentricPencilD t w + t k • bidiagonalBarycentricPencilE n) ↔ w k ≠ 0 := by
  rw [isUnit_barycentricPencilD_add_smul_iff, eval_barycentricDenPoly_support]
  exact mul_ne_zero_iff_right
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hj)).symm)

private lemma mulVec_barycentricPencil_succ {n : ℕ} (t w : Fin (n + 1) → ℂ) (s : ℂ)
    (z : Fin (n + 1) → ℂ) (r : Fin n) :
    ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) *ᵥ z) r.succ =
      (s - t r.castSucc) * z r.castSucc - (s - t r.succ) * z r.succ := by
  simp only [Matrix.mulVec, dotProduct, barycentricPencil_add_smul_succ_apply]
  have hsplit : ∀ j : Fin (n + 1),
      (if j = r.castSucc then s - t r.castSucc else if j = r.succ then -(s - t r.succ) else 0) *
          z j =
        (if j = r.castSucc then (s - t r.castSucc) * z j else 0) +
          (if j = r.succ then -((s - t r.succ) * z j) else 0) := fun j ↦ by
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) (ne_of_lt r.castSucc_lt_succ)
    · ring
    · ring
    · ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma barycentricPencil_inv_mulVec_equations {n : ℕ} {t w : Fin (n + 1) → ℂ} {s : ℂ}
    (hs : IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)) :
    (∑ j, w j *
        ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ
          barycentricPencilB n) j = 1) ∧
    ∀ j, (s - t j) *
        ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ
          barycentricPencilB n) j =
      (s - t 0) *
        ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ
          barycentricPencilB n) 0 := by
  let A := barycentricPencilD t w + s • bidiagonalBarycentricPencilE n
  let z := A⁻¹ *ᵥ barycentricPencilB n
  have hAz : A *ᵥ z = barycentricPencilB n := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hs),
      Matrix.one_mulVec]
  refine ⟨by simpa [A, z, Matrix.mulVec, dotProduct] using congrFun hAz 0,
    Fin.induction rfl fun r ih ↦ ?_⟩
  have hr := congrFun hAz r.succ
  rw [mulVec_barycentricPencil_succ, barycentricPencilB_succ, sub_eq_zero] at hr
  exact hr.symm.trans ih

/-- Off `Set.range t`, whenever $D(t, w) + s E_n$ is nonsingular, the pencil quadratic form
evaluates to `barycentricEval t f w s`. -/
theorem barycentricPencil_eval_of_notMem_range {n : ℕ} {t : Fin (n + 1) → ℂ}
    (f : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℂ} {s : ℂ} (hs_mem : s ∉ Set.range t)
    (hs : IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)) :
    barycentricPencilA f w ⬝ᵥ
        ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ
          barycentricPencilB n) =
      barycentricEval t f w s := by
  obtain ⟨hsum, hconst⟩ := barycentricPencil_inv_mulVec_equations hs
  set z := (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ barycentricPencilB n
  have hne : ∀ j, s ≠ t j := fun j hj ↦ hs_mem ⟨j, hj.symm⟩
  let c : ℂ := (s - t 0) * z 0
  have hzj : ∀ j, z j = c / (s - t j) := fun j ↦
    eq_div_of_mul_eq (sub_ne_zero.mpr (hne j)) (by rw [mul_comm]; exact hconst j)
  have hden_c : c * barycentricDen t w s = 1 := by
    rw [barycentricDen_def, Finset.mul_sum, ← hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hzj j]; ring
  have hnum_c : barycentricPencilA f w ⬝ᵥ z = c * barycentricNum t f w s := by
    rw [dotProduct, barycentricNum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [barycentricPencilA_apply, hzj j]; ring
  rw [hnum_c, barycentricEval_of_forall_ne hne, eq_div_iff (right_ne_zero_of_mul_eq_one hden_c)]
  linear_combination barycentricNum t f w s * hden_c

/-- For injective `t`, at *every* `s : ℂ` where $D(t, w) + s E_n$ is nonsingular (both away from
and at support nodes), the pencil quadratic form equals `barycentricEval t f w s`. -/
theorem barycentricPencil_eval {n : ℕ} {t : Fin (n + 1) → ℂ} (ht : Function.Injective t)
    (f : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℂ} {s : ℂ}
    (hs : IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)) :
    barycentricPencilA f w ⬝ᵥ
        ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ
          barycentricPencilB n) =
      barycentricEval t f w s := by
  by_cases hs_mem : s ∈ Set.range t
  · obtain ⟨k, rfl⟩ := hs_mem
    have hwk : w k ≠ 0 := (isUnit_barycentricPencilD_add_smul_support_iff ht k).mp hs
    obtain ⟨hsum, hconst⟩ := barycentricPencil_inv_mulVec_equations hs
    set z :=
      (barycentricPencilD t w + t k • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ barycentricPencilB n
    have hc0 : (t k - t 0) * z 0 = 0 := by
      have hk := hconst k; rwa [sub_self, zero_mul, eq_comm] at hk
    have hz_ne : ∀ j, j ≠ k → z j = 0 := fun j hjk ↦ by
      have hj := hconst j; rw [hc0] at hj
      exact (mul_eq_zero.mp hj).resolve_left (sub_ne_zero.mpr (ht.ne hjk.symm))
    have hwk_zk : w k * z k = 1 := by
      rw [← hsum, Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hz_ne j hjk, mul_zero])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    rw [barycentricEval_support ht hwk, dotProduct, Finset.sum_eq_single k
      (fun j _ hjk ↦ by rw [hz_ne j hjk, mul_zero]) (fun hk ↦ (hk (Finset.mem_univ k)).elim),
      barycentricPencilA_apply]
    linear_combination f k * hwk_zk
  · exact barycentricPencil_eval_of_notMem_range f hs_mem hs

end DeterminantAndEval

/-! ### Comparison with the Nakatsukasa–Sète–Trefethen Arrowhead Pencil -/

section ArrowheadComparison

/-- The complex barycentric denominator polynomial `Complex.barycentricDenPoly t w` agrees
definitionally with the cleared polynomial `RatFunc.barycentricClearPoly t w`. -/
theorem barycentricDenPoly_eq_ratFunc_barycentricClearPoly {n : ℕ} (t w : Fin (n + 1) → ℂ) :
    barycentricDenPoly t w = RatFunc.barycentricClearPoly t w := by
  rw [barycentricDenPoly_def, RatFunc.barycentricClearPoly_def]

/-- Exact determinant bridge between the $(n + 1) \times (n + 1)$ bidiagonal pencil
$D(t, w) + s E_n$ and the $(n + 2) \times (n + 2)$ Nakatsukasa–Sète–Trefethen bordered arrowhead
pencil $s B_{\mathrm{arrow}} - E_{\mathrm{arrow}}(t, w)$ (`RatFunc.barycentricPencilB`,
`RatFunc.barycentricPencilE`):
$\det(D(t, w) + s E_n) = (-1)^{n + 1} \det(s B_{\mathrm{arrow}} - E_{\mathrm{arrow}}(t, w))$. -/
theorem det_barycentricPencilD_add_smul_eq_neg_one_pow_mul_det_arrowhead {n : ℕ}
    (t w : Fin (n + 1) → ℂ) (s : ℂ) :
    (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n).det =
      (-1 : ℂ) ^ (n + 1) *
        (s • (RatFunc.barycentricPencilB : Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℂ) -
          RatFunc.barycentricPencilE t w).det := by
  rw [det_barycentricPencilD_add_smul, barycentricDenPoly_eq_ratFunc_barycentricClearPoly,
    RatFunc.det_zsmul_barycentricPencilB_sub_E, pow_succ]
  ring

/-- The $(n + 1) \times (n + 1)$ bidiagonal pencil $D(t, w) + s E_n$ is nonsingular if and only if
the $(n + 2) \times (n + 2)$ bordered arrowhead pencil
$s B_{\mathrm{arrow}} - E_{\mathrm{arrow}}(t, w)$ is nonsingular. -/
theorem isUnit_barycentricPencilD_add_smul_iff_isUnit_arrowhead {n : ℕ}
    (t w : Fin (n + 1) → ℂ) (s : ℂ) :
    IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) ↔
      IsUnit (s •
        (RatFunc.barycentricPencilB : Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℂ) -
        RatFunc.barycentricPencilE t w) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, det_barycentricPencilD_add_smul_eq_neg_one_pow_mul_det_arrowhead]
  exact mul_ne_zero_iff_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The $(n + 1) \times (n + 1)$ bidiagonal pencil $D(t, w) + s E_n$ is singular if and only if
$s$ is a generalized eigenvalue of the $(n + 2) \times (n + 2)$ Nakatsukasa–Sète–Trefethen
bordered arrowhead pencil `(RatFunc.barycentricPencilE t w, RatFunc.barycentricPencilB)`. -/
theorem not_isUnit_barycentricPencilD_add_smul_iff_exists_arrowhead_eigenvector {n : ℕ}
    (t w : Fin (n + 1) → ℂ) (s : ℂ) :
    ¬ IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) ↔
      ∃ v : Option (Fin (n + 1)) → ℂ,
        v ≠ 0 ∧ RatFunc.barycentricPencilE t w *ᵥ v = s • (RatFunc.barycentricPencilB *ᵥ v) := by
  rw [isUnit_barycentricPencilD_add_smul_iff, not_not,
    barycentricDenPoly_eq_ratFunc_barycentricClearPoly,
    RatFunc.exists_barycentricPencil_eigenvector_iff]

end ArrowheadComparison

/-! ### Shifted Resolvent Realization and Taylor--Neumann Coefficients -/

section ShiftedResolvent

/-- Shifted barycentric system matrix $\widetilde{D}(t, w; s_0) = -(D(t, w) + s_0 E_n)^{-1} E_n$. -/
noncomputable def barycentricShiftedD {n : ℕ} (t w : Fin (n + 1) → ℂ) (s₀ : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  -(barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)⁻¹ *
    bidiagonalBarycentricPencilE n

/-- Definitional formula for `Complex.barycentricShiftedD`. -/
theorem barycentricShiftedD_def {n : ℕ} (t w : Fin (n + 1) → ℂ) (s₀ : ℂ) :
    barycentricShiftedD t w s₀ =
      -(barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)⁻¹ *
        bidiagonalBarycentricPencilE n := by rfl

/-- Shifted barycentric input vector $\tilde{b}(t, w; s_0) = (D(t, w) + s_0 E_n)^{-1} b_n$. -/
noncomputable def barycentricShiftedB {n : ℕ} (t w : Fin (n + 1) → ℂ) (s₀ : ℂ) : Fin (n + 1) → ℂ :=
  (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ barycentricPencilB n

/-- Definitional formula for `Complex.barycentricShiftedB`. -/
theorem barycentricShiftedB_def {n : ℕ} (t w : Fin (n + 1) → ℂ) (s₀ : ℂ) :
    barycentricShiftedB t w s₀ =
      (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ
        barycentricPencilB n := by rfl

/-- Shifted resolvent evaluation
$\psi(s) = a(f, w)^{\mathsf{T}} (I_{n + 1} - (s - s_0) \widetilde{D})^{-1} \tilde{b}$. -/
noncomputable def barycentricShiftedEval {n : ℕ} (t f w : Fin (n + 1) → ℂ) (s₀ s : ℂ) : ℂ :=
  barycentricPencilA f w ⬝ᵥ
    ((1 - (s - s₀) • barycentricShiftedD t w s₀)⁻¹ *ᵥ barycentricShiftedB t w s₀)

/-- Definitional formula for `Complex.barycentricShiftedEval`. -/
theorem barycentricShiftedEval_def {n : ℕ} (t f w : Fin (n + 1) → ℂ) (s₀ s : ℂ) :
    barycentricShiftedEval t f w s₀ s =
      barycentricPencilA f w ⬝ᵥ
        ((1 - (s - s₀) • barycentricShiftedD t w s₀)⁻¹ *ᵥ barycentricShiftedB t w s₀) := by rfl

/-- At $s = s_0$, `barycentricShiftedEval` equals `barycentricPencilA ⬝ᵥ barycentricShiftedB`. -/
@[simp, grind =] theorem barycentricShiftedEval_self {n : ℕ} (t f w : Fin (n + 1) → ℂ) (s₀ : ℂ) :
    barycentricShiftedEval t f w s₀ s₀ =
      barycentricPencilA f w ⬝ᵥ barycentricShiftedB t w s₀ := by simp [barycentricShiftedEval_def]

/-- Factorization $D(t, w) + s E_n = D_0 (I_{n + 1} - (s - s_0) \widetilde{D})$ for nonsingular
$D_0 = D(t, w) + s_0 E_n$. -/
theorem barycentricPencilD_add_smul_eq_mul_one_sub {n : ℕ} {t w : Fin (n + 1) → ℂ} {s₀ : ℂ}
    (h₀ : IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)) (s : ℂ) :
    barycentricPencilD t w + s • bidiagonalBarycentricPencilE n =
      (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n) *
        (1 - (s - s₀) • barycentricShiftedD t w s₀) := by
  let D₀ := barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n
  have hmul : D₀ * D₀⁻¹ = 1 := Matrix.mul_nonsing_inv D₀ (D₀.isUnit_iff_isUnit_det.mp h₀)
  change barycentricPencilD t w + s • bidiagonalBarycentricPencilE n =
    D₀ * (1 - (s - s₀) • barycentricShiftedD t w s₀)
  rw [barycentricShiftedD_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc, hmul, Matrix.one_mul, smul_neg, sub_neg_eq_add]
  ext i j; simp only [D₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- When $D(t, w) + s_0 E_n$ is nonsingular, $I_{n + 1} - (s - s_0) \widetilde{D}$ is nonsingular
iff $D(t, w) + s E_n$ is nonsingular. -/
theorem isUnit_one_sub_barycentricShiftedD_iff {n : ℕ} {t w : Fin (n + 1) → ℂ} {s₀ : ℂ}
    (h₀ : IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)) (s : ℂ) :
    IsUnit (1 - (s - s₀) • barycentricShiftedD t w s₀) ↔
      IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n) := by
  let D₀ := barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n
  have hdet₀ : D₀.det ≠ 0 := isUnit_iff_ne_zero.mp (D₀.isUnit_iff_isUnit_det.mp h₀)
  rw [barycentricPencilD_add_smul_eq_mul_one_sub h₀ s, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  exact (mul_ne_zero_iff_left hdet₀).symm

/-- When $D(t, w) + s_0 E_n$ is nonsingular, `barycentricShiftedEval` agrees with the unshifted
bidiagonal pencil quadratic form. -/
theorem barycentricShiftedEval_eq_pencil_eval {n : ℕ} {t : Fin (n + 1) → ℂ}
    (f : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℂ} {s₀ : ℂ}
    (h₀ : IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)) (s : ℂ) :
    barycentricShiftedEval t f w s₀ s =
      barycentricPencilA f w ⬝ᵥ
        ((barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)⁻¹ *ᵥ
          barycentricPencilB n) := by
  rw [barycentricPencilD_add_smul_eq_mul_one_sub h₀ s, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec,
    ← barycentricShiftedB_def, ← barycentricShiftedEval_def]

/-- When `t` is injective and both $D(t, w) + s_0 E_n$ and $D(t, w) + s E_n$ are nonsingular,
`barycentricShiftedEval t f w s₀ s = barycentricEval t f w s`. -/
theorem barycentricShiftedEval_eq_barycentricEval {n : ℕ} {t : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) (f : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℂ} {s₀ s : ℂ}
    (h₀ : IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n))
    (hs : IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE n)) :
    barycentricShiftedEval t f w s₀ s = barycentricEval t f w s := by
  rw [barycentricShiftedEval_eq_pencil_eval f h₀ s, barycentricPencil_eval ht f hs]

/-! ### General Affine Matrix-Resolvent Series and Iterated Derivatives -/

section GeneralAffineResolvent

open scoped Matrix.Norms.Operator

/-- Under `Matrix.Norms.Operator`, if `‖(s - s₀) • M‖ < 1`, then `1 - (s - s₀) • M` is a unit and
the Neumann power series converges to `a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b)`. -/
theorem isUnit_and_hasSum_dotProduct_one_sub_smul_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (a b : I → ℂ) {s₀ s : ℂ}
    (h : ‖(s - s₀) • M‖ < 1) :
    IsUnit (1 - (s - s₀) • M) ∧
      HasSum (fun ℓ : ℕ ↦ (s - s₀) ^ ℓ * (a ⬝ᵥ ((M ^ ℓ) *ᵥ b)))
        (a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b)) := by
  have : CompleteSpace (Matrix I I ℂ) := FiniteDimensional.completeSpace ℂ _
  refine ⟨isUnit_one_sub_of_norm_lt_one h, ?_⟩
  let φLin : Matrix I I ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ a ⬝ᵥ (X *ᵥ b)
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c X ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
  have hgeom : HasSum (fun ℓ : ℕ ↦ ((s - s₀) • M) ^ ℓ) ((1 - (s - s₀) • M)⁻¹) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, NormedRing.inverse_one_sub ((s - s₀) • M) h]
    exact (summable_geometric_of_norm_lt_one h).hasSum
  refine (φLin.toContinuousLinearMap.hasSum hgeom).congr_fun fun ℓ ↦ ?_
  change (s - s₀) ^ ℓ * (a ⬝ᵥ ((M ^ ℓ) *ᵥ b)) = a ⬝ᵥ ((((s - s₀) • M) ^ ℓ) *ᵥ b)
  rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Scalar Neumann power-series convergence for an affine matrix resolvent quadratic form under
`‖(s - s₀) • M‖ < 1` in `Matrix.Norms.Operator`. -/
theorem hasSum_dotProduct_one_sub_smul_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (a b : I → ℂ) {s₀ s : ℂ}
    (h : ‖(s - s₀) • M‖ < 1) :
    HasSum (fun ℓ : ℕ ↦ (s - s₀) ^ ℓ * (a ⬝ᵥ ((M ^ ℓ) *ᵥ b)))
      (a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b)) :=
  (isUnit_and_hasSum_dotProduct_one_sub_smul_inv_mulVec M a b h).2

private lemma hasFPowerSeriesAt_dotProduct_one_sub_smul_inv_mulVec {I : Type*} [Fintype I]
    [DecidableEq I] (M : Matrix I I ℂ) (a b : I → ℂ) (s₀ : ℂ) :
    HasFPowerSeriesAt (fun s ↦ a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b))
      (FormalMultilinearSeries.ofScalars ℂ (fun ℓ : ℕ ↦ a ⬝ᵥ ((M ^ ℓ) *ᵥ b))) s₀ := by
  rw [hasFPowerSeriesAt_iff']
  have hcont : Continuous (fun s : ℂ ↦ ‖(s - s₀) • M‖) :=
    continuous_norm.comp ((continuous_id.sub continuous_const).smul continuous_const)
  have hev : ∀ᶠ s in 𝓝 s₀, ‖(s - s₀) • M‖ < 1 := by
    refine hcont.tendsto s₀ |>.eventually (gt_mem_nhds ?_); simp
  filter_upwards [hev] with s hs
  simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] using
    hasSum_dotProduct_one_sub_smul_inv_mulVec M a b hs

end GeneralAffineResolvent

/-- The affine resolvent quadratic form `s ↦ a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b)` is complex-analytic
at `s₀`. -/
theorem analyticAt_dotProduct_one_sub_smul_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (a b : I → ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s ↦ a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b)) s₀ :=
  (hasFPowerSeriesAt_dotProduct_one_sub_smul_inv_mulVec M a b s₀).analyticAt

/-- Exact Taylor derivative formula `iteratedDeriv ℓ (fun s ↦ a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b)) s₀
= ℓ! * (a ⬝ᵥ ((M ^ ℓ) *ᵥ b))`. -/
theorem iteratedDeriv_dotProduct_one_sub_smul_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (a b : I → ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    iteratedDeriv ℓ (fun s ↦ a ⬝ᵥ ((1 - (s - s₀) • M)⁻¹ *ᵥ b)) s₀ =
      (ℓ.factorial : ℂ) * (a ⬝ᵥ ((M ^ ℓ) *ᵥ b)) := by
  obtain ⟨r, hr⟩ := hasFPowerSeriesAt_dotProduct_one_sub_smul_inv_mulVec M a b s₀
  have hfact := hr.factorial_smul (1 : ℂ) ℓ
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul] using hfact.symm

/-! ### Specializations to `barycentricShiftedEval` and `barycentricEval` -/

/-- `barycentricShiftedEval t f w s₀` is complex-analytic at `s₀`. -/
theorem analyticAt_barycentricShiftedEval {n : ℕ} (t f w : Fin (n + 1) → ℂ) (s₀ : ℂ) :
    AnalyticAt ℂ (barycentricShiftedEval t f w s₀) s₀ := by
  exact analyticAt_dotProduct_one_sub_smul_inv_mulVec
    (barycentricShiftedD t w s₀) (barycentricPencilA f w) (barycentricShiftedB t w s₀) s₀

section ShiftedSeriesNorm

open scoped Matrix.Norms.Operator

/-- Under `Matrix.Norms.Operator`, whenever `‖(s - s₀) • barycentricShiftedD t w s₀‖ < 1`, the
shifted matrix `1 - (s - s₀) • barycentricShiftedD t w s₀` is a unit and the Neumann power series
converges to `barycentricShiftedEval t f w s₀ s`. -/
theorem isUnit_and_hasSum_barycentricShiftedEval {n : ℕ} (t f w : Fin (n + 1) → ℂ) {s₀ s : ℂ}
    (h : ‖(s - s₀) • barycentricShiftedD t w s₀‖ < 1) :
    IsUnit (1 - (s - s₀) • barycentricShiftedD t w s₀) ∧
      HasSum (fun ℓ : ℕ ↦ (s - s₀) ^ ℓ * (barycentricPencilA f w ⬝ᵥ
        ((barycentricShiftedD t w s₀ ^ ℓ) *ᵥ barycentricShiftedB t w s₀)))
        (barycentricShiftedEval t f w s₀ s) := by
  exact isUnit_and_hasSum_dotProduct_one_sub_smul_inv_mulVec
    (barycentricShiftedD t w s₀) (barycentricPencilA f w) (barycentricShiftedB t w s₀) h

/-- Under `Matrix.Norms.Operator`, whenever `‖(s - s₀) • barycentricShiftedD t w s₀‖ < 1`, the
Taylor--Neumann series converges to `barycentricShiftedEval t f w s₀ s`. -/
theorem hasSum_barycentricShiftedEval {n : ℕ} (t f w : Fin (n + 1) → ℂ) {s₀ s : ℂ}
    (h : ‖(s - s₀) • barycentricShiftedD t w s₀‖ < 1) :
    HasSum (fun ℓ : ℕ ↦ (s - s₀) ^ ℓ * (barycentricPencilA f w ⬝ᵥ
      ((barycentricShiftedD t w s₀ ^ ℓ) *ᵥ barycentricShiftedB t w s₀)))
      (barycentricShiftedEval t f w s₀ s) :=
  (isUnit_and_hasSum_barycentricShiftedEval t f w h).2

end ShiftedSeriesNorm

/-- Exact Taylor derivative extraction for `barycentricShiftedEval`: the `ℓ`-th complex derivative
at `s₀` equals `ℓ! * (a(f, w) ⬝ᵥ (D̃ ^ ℓ *ᵥ b̃))`. -/
theorem iteratedDeriv_barycentricShiftedEval {n : ℕ} (t f w : Fin (n + 1) → ℂ) (s₀ : ℂ) (ℓ : ℕ) :
    iteratedDeriv ℓ (barycentricShiftedEval t f w s₀) s₀ =
      (ℓ.factorial : ℂ) * (barycentricPencilA f w ⬝ᵥ
        ((barycentricShiftedD t w s₀ ^ ℓ) *ᵥ barycentricShiftedB t w s₀)) := by
  exact iteratedDeriv_dotProduct_one_sub_smul_inv_mulVec
    (barycentricShiftedD t w s₀) (barycentricPencilA f w) (barycentricShiftedB t w s₀) s₀ ℓ

private lemma eventuallyEq_barycentricShiftedEval {n : ℕ} {t : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) (f : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℂ} {s₀ : ℂ}
    (h₀ : IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)) :
    barycentricShiftedEval t f w s₀ =ᶠ[𝓝 s₀] barycentricEval t f w := by
  open scoped Matrix.Norms.Operator in
  have hcont : Continuous (fun s : ℂ ↦ ‖(s - s₀) • barycentricShiftedD t w s₀‖) :=
    continuous_norm.comp ((continuous_id.sub continuous_const).smul continuous_const)
  open scoped Matrix.Norms.Operator in
  have hev : ∀ᶠ s in 𝓝 s₀, ‖(s - s₀) • barycentricShiftedD t w s₀‖ < 1 := by
    refine hcont.tendsto s₀ |>.eventually (gt_mem_nhds ?_); simp
  open scoped Matrix.Norms.Operator in
  filter_upwards [hev] with s hs
  exact barycentricShiftedEval_eq_barycentricEval ht f h₀
    ((isUnit_one_sub_barycentricShiftedD_iff h₀ s).mp (isUnit_one_sub_of_norm_lt_one hs))

/-- For injective `t`, `barycentricEval t f w` is complex-analytic at every nonsingular shift `s₀`
(including support nodes `s₀ = t k` with `w k ≠ 0`). -/
theorem analyticAt_barycentricEval {n : ℕ} {t : Fin (n + 1) → ℂ} (ht : Function.Injective t)
    (f : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℂ} {s₀ : ℂ}
    (h₀ : IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)) :
    AnalyticAt ℂ (barycentricEval t f w) s₀ :=
  (analyticAt_barycentricShiftedEval t f w s₀).congr (eventuallyEq_barycentricShiftedEval ht f h₀)

/-- For injective `t` and nonsingular shift `s₀`, the `ℓ`-th complex derivative of
`barycentricEval t f w` at `s₀` equals `ℓ! * (a(f, w) ⬝ᵥ (D̃ ^ ℓ *ᵥ b̃))`. -/
theorem iteratedDeriv_barycentricEval {n : ℕ} {t : Fin (n + 1) → ℂ} (ht : Function.Injective t)
    (f : Fin (n + 1) → ℂ) {w : Fin (n + 1) → ℂ} {s₀ : ℂ}
    (h₀ : IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE n)) (ℓ : ℕ) :
    iteratedDeriv ℓ (barycentricEval t f w) s₀ =
      (ℓ.factorial : ℂ) * (barycentricPencilA f w ⬝ᵥ
        ((barycentricShiftedD t w s₀ ^ ℓ) *ᵥ barycentricShiftedB t w s₀)) := by
  rw [← (eventuallyEq_barycentricShiftedEval ht f h₀).iteratedDeriv_eq ℓ]
  exact iteratedDeriv_barycentricShiftedEval t f w s₀ ℓ

end ShiftedResolvent

/-! ### Concrete `Fin 2` (`n = 1`) Benchmark Witnesses -/

section Witnesses

private lemma eval_barycentricDenPoly_fin2_example (s : ℂ) :
    (barycentricDenPoly ![1, 2] ![1, 1]).eval s = 2 * s - 3 := by
  rw [barycentricDenPoly_def, ← Polynomial.coe_evalRingHom, map_sum, Fin.sum_univ_two]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1]
  simp only [map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma mulVec_barycentricPencilD_fin2 (t w v : Fin 2 → ℂ) :
    barycentricPencilD t w *ᵥ v = ![w 0 * v 0 + w 1 * v 1, -t 0 * v 0 + t 1 * v 1] := by
  ext i; refine Fin.cases ?_ (fun r ↦ ?_) i
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_one]; simp
  · rw [Fin.eq_zero r, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_one,
      barycentricPencilD_succ, barycentricPencilD_succ]; simp

private lemma mulVec_bidiagonalBarycentricPencilE_fin2 (v : Fin 2 → ℂ) :
    bidiagonalBarycentricPencilE 1 *ᵥ v = ![0, v 0 - v 1] := by
  ext i; refine Fin.cases ?_ (fun r ↦ ?_) i
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_one]; simp
  · rw [Fin.eq_zero r, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_one,
      bidiagonalBarycentricPencilE_succ, bidiagonalBarycentricPencilE_succ]; simp [sub_eq_add_neg]

/-- Positive `Fin 2` (`n = 1`) benchmark witness for `t = ![1, 2]`, `w = ![1, 1]`, `f = ![2, 4]`,
and shift `s₀ = 0`: verifies nonsingularity of $D + 0 \cdot E_1$, exact pencil and barycentric
evaluations at support nodes (`s = 1, 2`) and non-support points (`s = 0, 3`), and exact shifted
Taylor derivatives at `s₀ = 0` for orders `ℓ = 0, 1, 2` (`8 / 3`, `-2 / 9`, `-8 / 27`). -/
theorem barycentricPencil_fin2_witness :
    let t : Fin 2 → ℂ := ![1, 2]
    let w : Fin 2 → ℂ := ![1, 1]
    let f : Fin 2 → ℂ := ![2, 4]
    IsUnit (barycentricPencilD t w + (0 : ℂ) • bidiagonalBarycentricPencilE 1) ∧
      barycentricPencilA f w ⬝ᵥ
        ((barycentricPencilD t w + (1 : ℂ) • bidiagonalBarycentricPencilE 1)⁻¹ *ᵥ
          barycentricPencilB 1) = 2 ∧
      barycentricEval t f w 1 = 2 ∧
      barycentricPencilA f w ⬝ᵥ
        ((barycentricPencilD t w + (2 : ℂ) • bidiagonalBarycentricPencilE 1)⁻¹ *ᵥ
          barycentricPencilB 1) = 4 ∧
      barycentricEval t f w 2 = 4 ∧
      barycentricShiftedEval t f w 0 0 = 8 / 3 ∧ barycentricEval t f w 0 = 8 / 3 ∧
      barycentricPencilA f w ⬝ᵥ
        ((barycentricPencilD t w + (3 : ℂ) • bidiagonalBarycentricPencilE 1)⁻¹ *ᵥ
          barycentricPencilB 1) = 10 / 3 ∧
      barycentricEval t f w 3 = 10 / 3 ∧
      iteratedDeriv 0 (barycentricShiftedEval t f w 0) 0 = 8 / 3 ∧
      iteratedDeriv 1 (barycentricShiftedEval t f w 0) 0 = -2 / 9 ∧
      iteratedDeriv 2 (barycentricShiftedEval t f w 0) 0 = -8 / 27 := by
  intro t w f
  have ht : Function.Injective t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
  have hunit : ∀ s : ℂ, 2 * s - 3 ≠ 0 →
      IsUnit (barycentricPencilD t w + s • bidiagonalBarycentricPencilE 1) := fun s hs ↦ by
    rwa [isUnit_barycentricPencilD_add_smul_iff, eval_barycentricDenPoly_fin2_example]
  have hunit0 := hunit 0 (by norm_num); have hunit1 := hunit 1 (by norm_num)
  have hunit2 := hunit 2 (by norm_num); have hunit3 := hunit 3 (by norm_num)
  have heval1 : barycentricEval t f w 1 = 2 := barycentricEval_support ht (k := 0) (by simp [w])
  have heval2 : barycentricEval t f w 2 = 4 := barycentricEval_support ht (k := 1) (by simp [w])
  have heval0 : barycentricEval t f w 0 = 8 / 3 := by
    have hne0 : ∀ k : Fin 2, (0 : ℂ) ≠ t k := fun k ↦ by fin_cases k <;> norm_num [t]
    rw [barycentricEval_of_forall_ne hne0, barycentricNum_def, barycentricDen_def,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [t, w, f]
  have heval3 : barycentricEval t f w 3 = 10 / 3 := by
    have hne3 : ∀ k : Fin 2, (3 : ℂ) ≠ t k := fun k ↦ by fin_cases k <;> norm_num [t]
    rw [barycentricEval_of_forall_ne hne3, barycentricNum_def, barycentricDen_def,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [t, w, f]
  have hshift0 : barycentricShiftedEval t f w 0 0 = 8 / 3 := by
    rw [barycentricShiftedEval_eq_barycentricEval ht f hunit0 hunit0, heval0]
  let D₀ := barycentricPencilD t w + (0 : ℂ) • bidiagonalBarycentricPencilE 1
  have hD₀ : D₀ = barycentricPencilD t w := by simp [D₀]
  have hdet0 : IsUnit D₀.det := D₀.isUnit_iff_isUnit_det.mp hunit0
  have hb0 : barycentricShiftedB t w 0 = ![2 / 3, 1 / 3] := by
    have hmul : D₀ *ᵥ (![2 / 3, 1 / 3] : Fin 2 → ℂ) = barycentricPencilB 1 := by
      rw [hD₀, mulVec_barycentricPencilD_fin2]
      ext i; fin_cases i <;> norm_num [t, w, barycentricPencilB_def]
    rw [barycentricShiftedB_def, ← hmul]
    change D₀⁻¹ *ᵥ (D₀ *ᵥ ![2 / 3, 1 / 3]) = ![2 / 3, 1 / 3]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D₀ hdet0, Matrix.one_mulVec]
  have hstep : ∀ u v : Fin 2 → ℂ, D₀ *ᵥ v = -(bidiagonalBarycentricPencilE 1 *ᵥ u) →
      barycentricShiftedD t w 0 *ᵥ u = v := fun u v huv ↦ by
    rw [barycentricShiftedD_def, neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_neg, ← huv]
    change D₀⁻¹ *ᵥ (D₀ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D₀ hdet0, Matrix.one_mulVec]
  have hb1 : barycentricShiftedD t w 0 *ᵥ barycentricShiftedB t w 0 = ![1 / 9, -1 / 9] := by
    rw [hb0]; refine hstep _ _ ?_
    rw [hD₀, mulVec_barycentricPencilD_fin2, mulVec_bidiagonalBarycentricPencilE_fin2]
    ext i; fin_cases i <;> norm_num [t, w]
  have hb2 : (barycentricShiftedD t w 0 ^ 2) *ᵥ barycentricShiftedB t w 0 = ![2 / 27, -2 / 27] := by
    rw [sq, ← Matrix.mulVec_mulVec, hb1]; refine hstep _ _ ?_
    rw [hD₀, mulVec_barycentricPencilD_fin2, mulVec_bidiagonalBarycentricPencilE_fin2]
    ext i; fin_cases i <;> norm_num [t, w]
  refine ⟨hunit0, ?_, heval1, ?_, heval2, hshift0, heval0, ?_, heval3, ?_, ?_, ?_⟩
  · rw [barycentricPencil_eval ht f hunit1, heval1]
  · rw [barycentricPencil_eval ht f hunit2, heval2]
  · rw [barycentricPencil_eval ht f hunit3, heval3]
  · rw [iteratedDeriv_zero]; exact hshift0
  · rw [iteratedDeriv_barycentricShiftedEval, pow_one, hb1, dotProduct, Fin.sum_univ_two]
    norm_num [w, f]
  · rw [iteratedDeriv_barycentricShiftedEval, hb2, dotProduct, Fin.sum_univ_two]
    norm_num [Nat.factorial, w, f]

/-- Sharpness `Fin 2` (`n = 1`) witness: for `t = ![1, 2]` and `w = ![1, 1]`, at the pole
`s₀ = 3 / 2` both `(barycentricDenPoly t w).eval (3 / 2) = 0` and `barycentricDen t w (3 / 2) = 0`,
so $D(t, w) + (3 / 2) E_1$ is singular (`¬ IsUnit`). -/
theorem not_isUnit_barycentricPencil_fin2_witness :
    let t : Fin 2 → ℂ := ![1, 2]
    let w : Fin 2 → ℂ := ![1, 1]
    let s₀ : ℂ := 3 / 2
    s₀ ∉ Set.range t ∧ (barycentricDenPoly t w).eval s₀ = 0 ∧ barycentricDen t w s₀ = 0 ∧
      ¬ IsUnit (barycentricPencilD t w + s₀ • bidiagonalBarycentricPencilE 1) := by
  intro t w s₀
  have hmem : s₀ ∉ Set.range t := by rintro ⟨k, hk⟩; fin_cases k <;> norm_num [t, s₀] at hk
  have hpoly : (barycentricDenPoly t w).eval s₀ = 0 := by
    rw [eval_barycentricDenPoly_fin2_example]; norm_num [s₀]
  have hden : barycentricDen t w s₀ = 0 := by
    rw [barycentricDen_def, Fin.sum_univ_two]; norm_num [t, w, s₀]
  exact ⟨hmem, hpoly, hden, fun hu ↦ ((isUnit_barycentricPencilD_add_smul_iff t w s₀).mp hu) hpoly⟩

/-- Concrete `Fin 2` (`n = 1`) comparison witness between the $2 \times 2$ bidiagonal pencil
$D(t, w) + s E_1$ and the $3 \times 3$ bordered arrowhead pencil
$s B_{\mathrm{arrow}} - E_{\mathrm{arrow}}(t, w)$ for `t = ![1, 2]`, `w = ![1, 1]`: records the
strict dimension distinction (`Fintype.card (Fin 2) = 2 ≠ 3 = Fintype.card (Option (Fin 2))`),
matching nonsingularity and determinant value `3` at `s = 0`, and simultaneous singularity /
generalized-eigenvalue detection at the pole `s = 3 / 2`. -/
theorem barycentricPencil_arrowhead_bridge_fin2_witness :
    let t : Fin 2 → ℂ := ![1, 2]
    let w : Fin 2 → ℂ := ![1, 1]
    Fintype.card (Fin 2) = 2 ∧ Fintype.card (Option (Fin 2)) = 3 ∧
      (barycentricPencilD t w + (0 : ℂ) • bidiagonalBarycentricPencilE 1).det = 3 ∧
      ((0 : ℂ) • (RatFunc.barycentricPencilB : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) -
        RatFunc.barycentricPencilE t w).det = 3 ∧
      IsUnit ((0 : ℂ) • (RatFunc.barycentricPencilB : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) -
        RatFunc.barycentricPencilE t w) ∧
      ∃ v : Option (Fin 2) → ℂ,
        v ≠ 0 ∧
          RatFunc.barycentricPencilE t w *ᵥ v =
            (3 / 2 : ℂ) • (RatFunc.barycentricPencilB *ᵥ v) := by
  intro t w
  have hdet0 : (barycentricPencilD t w + (0 : ℂ) • bidiagonalBarycentricPencilE 1).det = 3 := by
    rw [det_barycentricPencilD_add_smul, eval_barycentricDenPoly_fin2_example]; norm_num
  have harrow0 :
      ((0 : ℂ) • (RatFunc.barycentricPencilB : Matrix (Option (Fin 2)) (Option (Fin 2)) ℂ) -
        RatFunc.barycentricPencilE t w).det = 3 := by
    rw [RatFunc.det_zsmul_barycentricPencilB_sub_E,
      ← barycentricDenPoly_eq_ratFunc_barycentricClearPoly,
      eval_barycentricDenPoly_fin2_example]
    norm_num
  refine ⟨by decide, by decide, hdet0, harrow0, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rw [harrow0]; norm_num))
  · exact (not_isUnit_barycentricPencilD_add_smul_iff_exists_arrowhead_eigenvector t w (3 / 2)).mp
      not_isUnit_barycentricPencil_fin2_witness.2.2.2

end Witnesses

end Complex
