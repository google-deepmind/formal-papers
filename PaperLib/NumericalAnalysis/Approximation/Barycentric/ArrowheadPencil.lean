module

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Evaluation
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Bordered Arrowhead Pencils, Pole--Zero Determinants, and Simple-Pole Residues

This module formalizes the `(m + 1) × (m + 1)` bordered arrowhead matrix pencil underlying the
Chebfun / AAA `prz` pole, residue, and zero computation on top of the canonical
`PaperLib.NumericalAnalysis.Approximation.Barycentric.{Basic,Calculus,Loewner,Evaluation}`
carriers (without duplicating `hasDerivAt_barycentricDen` or `hasDerivAt_barycentricNum`):

1. **Bordered arrowhead matrices (`barycentricArrowheadMass`, `barycentricArrowheadMatrix`)**:
   indexed on `Fin (m + 1)` with border row/column `0` and support indices `j.succ` (`j : Fin m`),
   complementing the `N × N` reduced pencils `barycentricPolePencilA`/`barycentricPolePencilB` in
   `PaperLib.NumericalAnalysis.Approximation.Barycentric.Basic`.
2. **Exact division-free ring-level determinant identity**: over any `[CommRing R]`, iterated
   Laplace expansion along row `0` and row `j` of each `m × m` minor proves
   `(x • barycentricArrowheadMass m R - barycentricArrowheadMatrix z w).det =
   -∑ j, w j * ∏ k ≠ j, (x - z k)` (identifying over fields with
   `-(barycentricDenPoly Finset.univ z w).eval x` and `-(barycentricNumPoly Finset.univ z w f).eval
   x`), alongside `(barycentricArrowheadMass m R).det = 0`.
3. **Generalized eigenvalue characterizations and root-count bounds over `[Field 𝕜]`**: exact
   equivalence between vanishing pencil determinant, nontrivial generalized eigenvectors
   `barycentricArrowheadMatrix z w *ᵥ v = x • (barycentricArrowheadMass m 𝕜 *ᵥ v)`, and roots of
   `barycentricDenPoly Finset.univ z w` (and off-support zeros of `barycentricDen Finset.univ z w`
   with explicit generalized eigenvector `Fin.cons 1 fun j ↦ (x - z j)⁻¹`), non-singularity at
   active support nodes, and `roots.card ≤ m - 1` when `barycentricDenPoly Finset.univ z w ≠ 0`.
4. **Simple-pole residue limit on canonical `barycentricPolyQuot` / `barycentricQuot`**: over any
   `[NontriviallyNormedField 𝕜]`, reusing `hasDerivAt_barycentricDen` and
   `hasDerivAt_barycentricNum`, proves
   `Tendsto (fun x ↦ (x - p) * barycentricQuot s z w f x) (𝓝[≠] p)
   (𝓝 (barycentricPoleResidue s z w f p))` and the matching `barycentricPolyQuot` limit.

## Main declarations

All public declarations below live in `namespace PaperLib.NumericalAnalysis`:

* `PaperLib.NumericalAnalysis.barycentricArrowheadMass`,
  `PaperLib.NumericalAnalysis.barycentricArrowheadMatrix`: `(m + 1) × (m + 1)` mass matrix `B` and
  bordered arrowhead matrix `E`.
* `PaperLib.NumericalAnalysis.det_barycentricArrowheadMass`,
  `PaperLib.NumericalAnalysis.det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix`,
  `PaperLib.NumericalAnalysis.det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_mul`:
  exact determinant identities.
* `det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.exists_barycentricArrowheadMatrix_mulVec_eq_smul_iff`,
  `PaperLib.NumericalAnalysis.exists_barycentricArrowheadMatrix_mul_mulVec_eq_smul_iff`,
  `PaperLib.NumericalAnalysis.barycentricArrowheadMatrix_mulVec_cons_inv`,
  `det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_node_ne_zero`,
  `PaperLib.NumericalAnalysis.card_roots_barycentricDenPoly_le`,
  `PaperLib.NumericalAnalysis.barycentricDenPoly_ne_zero_and_card_roots_le`: generalized eigenvalue
  equivalences, active-node non-singularity, and root-count bound.
* `PaperLib.NumericalAnalysis.barycentricPoleResidue`,
  `PaperLib.NumericalAnalysis.tendsto_sub_mul_barycentricQuot_nhdsNE`,
  `PaperLib.NumericalAnalysis.tendsto_sub_mul_barycentricPolyQuot_nhdsNE`: simple-pole residue
  quotient and deleted-neighborhood limit.

## References

* Toby Driscoll, Yuji Nakatsukasa, Lloyd N. Trefethen, *AAA Rational Approximation on a
  Continuum*, arXiv:2305.03677 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Polynomial
open scoped Finset Matrix Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Bordered Arrowhead Matrices -/

section Defs

/-- The `(m + 1) × (m + 1)` bordered mass matrix `B` with `0` in row/column `0` and the `m × m`
identity block on `(i.succ, j.succ)`. -/
def barycentricArrowheadMass (m : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of <|
    Fin.cases (Fin.cases 0 fun _ ↦ 0) fun i ↦ Fin.cases 0 fun j ↦ if i = j then 1 else 0

/-- The `(m + 1) × (m + 1)` bordered arrowhead matrix `E` with `(0, 0) ↦ 0`, `(0, j.succ) ↦ w j`,
`(i.succ, 0) ↦ 1`, and `(i.succ, j.succ) ↦ if i = j then z i else 0`. -/
def barycentricArrowheadMatrix {m : ℕ} {R : Type*} [Zero R] [One R] (z w : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of <|
    Fin.cases (Fin.cases 0 w) fun i ↦ Fin.cases 1 fun j ↦ if i = j then z i else 0

/-- Definitional expansion of `PaperLib.NumericalAnalysis.barycentricArrowheadMass`. -/
theorem barycentricArrowheadMass_def (m : ℕ) (R : Type*) [Zero R] [One R] :
    barycentricArrowheadMass m R =
      Matrix.of (Fin.cases (Fin.cases 0 fun _ ↦ 0) fun i ↦
        Fin.cases 0 fun j ↦ if i = j then 1 else 0) := by rfl

/-- Definitional expansion of `PaperLib.NumericalAnalysis.barycentricArrowheadMatrix`. -/
theorem barycentricArrowheadMatrix_def {m : ℕ} {R : Type*} [Zero R] [One R] (z w : Fin m → R) :
    barycentricArrowheadMatrix z w =
      Matrix.of (Fin.cases (Fin.cases 0 w) fun i ↦
        Fin.cases 1 fun j ↦ if i = j then z i else 0) := by rfl

section EntrySimp

variable {m : ℕ} {R : Type*} [Zero R] [One R]

@[simp, grind =]
theorem barycentricArrowheadMass_zero_left (k : Fin (m + 1)) :
    barycentricArrowheadMass m R 0 k = 0 := by
  cases k using Fin.cases <;> rfl

@[simp, grind =]
theorem barycentricArrowheadMass_succ_zero (i : Fin m) :
    barycentricArrowheadMass m R i.succ 0 = 0 := by rfl

@[simp, grind =]
theorem barycentricArrowheadMass_succ_succ (i j : Fin m) :
    barycentricArrowheadMass m R i.succ j.succ = if i = j then 1 else 0 := by rfl

@[simp, grind =]
theorem barycentricArrowheadMatrix_zero_zero (z w : Fin m → R) :
    barycentricArrowheadMatrix z w 0 0 = 0 := by rfl

@[simp, grind =]
theorem barycentricArrowheadMatrix_zero_succ (z w : Fin m → R) (j : Fin m) :
    barycentricArrowheadMatrix z w 0 j.succ = w j := by rfl

@[simp, grind =]
theorem barycentricArrowheadMatrix_succ_zero (z w : Fin m → R) (i : Fin m) :
    barycentricArrowheadMatrix z w i.succ 0 = 1 := by rfl

@[simp, grind =]
theorem barycentricArrowheadMatrix_succ_succ (z w : Fin m → R) (i j : Fin m) :
    barycentricArrowheadMatrix z w i.succ j.succ = if i = j then z i else 0 := by rfl

end EntrySimp

end Defs

/-! ### 2. Exact Ring-Level Determinant Identity -/

section CommRingDet

variable {R : Type*} [CommRing R]

/-- Since row `0` of `barycentricArrowheadMass m R` vanishes identically,
`(barycentricArrowheadMass m R).det = 0`. -/
@[simp, grind =]
theorem det_barycentricArrowheadMass (m : ℕ) : (barycentricArrowheadMass m R).det = 0 := by
  rw [Matrix.det_succ_row_zero]
  simp

private theorem det_minor_barycentricArrowhead {n : ℕ} (z w : Fin (n + 1) → R) (x : R)
    (j : Fin (n + 1)) :
    ((x • barycentricArrowheadMass (n + 1) R - barycentricArrowheadMatrix z w).submatrix
        Fin.succ j.succ.succAbove).det =
      (-1 : R) ^ (j : ℕ) * (-1) * ∏ k ∈ Finset.univ.erase j, (x - z k) := by
  let M := x • barycentricArrowheadMass (n + 1) R - barycentricArrowheadMatrix z w
  let C := M.submatrix Fin.succ j.succ.succAbove
  change C.det = _
  rw [Matrix.det_succ_row C j, Fin.sum_univ_succ]
  have hC_zero : C j 0 = -1 := by simp [C, M]
  have hC_succ : ∀ r : Fin n, C j r.succ = 0 := fun r ↦ by
    have hne : j ≠ j.succAbove r := (Fin.succAbove_ne j r).symm
    simp [C, M, Fin.succ_succAbove_succ, hne]
  have htail :
      (∑ r : Fin n, (-1 : R) ^ (j + r.succ : ℕ) * C j r.succ *
          (C.submatrix j.succAbove r.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hC_succ r, mul_zero, zero_mul]
  rw [htail, add_zero, Fin.val_zero, add_zero, hC_zero]
  have hsub_diag :
      C.submatrix j.succAbove (0 : Fin (n + 1)).succAbove =
        Matrix.diagonal fun a : Fin n ↦ x - z (j.succAbove a) := by
    ext a b
    simp only [C, M, Fin.succAbove_zero, submatrix_apply, Fin.succ_succAbove_succ, diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : j.succAbove a ≠ j.succAbove b :=
        fun h ↦ hab (Fin.succAbove_right_injective h)
      simp [hab, hne]
  have hprod :
      (∏ a : Fin n, (x - z (j.succAbove a))) = ∏ k ∈ Finset.univ.erase j, (x - z k) := by
    rw [Fin.univ_succAbove n j, Finset.erase_cons, Finset.prod_map]; rfl
  rw [hsub_diag, Matrix.det_diagonal, hprod]

/-- **Exact ring-level determinant identity for the bordered arrowhead pencil**: over any
commutative ring `R`, `(x • barycentricArrowheadMass m R - barycentricArrowheadMatrix z w).det =
-∑ j : Fin m, w j * ∏ k ∈ Finset.univ.erase j, (x - z k)`. -/
theorem det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_ring {m : ℕ}
    (z w : Fin m → R) (x : R) :
    (x • barycentricArrowheadMass m R - barycentricArrowheadMatrix z w).det =
      -∑ j : Fin m, w j * ∏ k ∈ Finset.univ.erase j, (x - z k) := by
  cases m with
  | zero =>
    rw [Matrix.det_succ_row_zero]; simp
  | succ n =>
    let M := x • barycentricArrowheadMass (n + 1) R - barycentricArrowheadMatrix z w
    change M.det = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hM00 : M 0 0 = 0 := by simp [M]
    have hM0s : ∀ j : Fin (n + 1), M 0 j.succ = -w j := fun j ↦ by simp [M]
    rw [hM00, mul_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM0s j, det_minor_barycentricArrowhead z w x j]
    simp only [Fin.val_succ, pow_succ]
    have hsign : (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      ((-1 : R) ^ (j : ℕ) * -1) * -w j *
          ((-1 : R) ^ (j : ℕ) * -1 * ∏ k ∈ Finset.univ.erase j, (x - z k))
        = ((-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ)) *
            -(w j * ∏ k ∈ Finset.univ.erase j, (x - z k)) := by ring
      _ = -(w j * ∏ k ∈ Finset.univ.erase j, (x - z k)) := by rw [hsign, one_mul]

end CommRingDet

/-! ### 3. Determinant and Eigenvalue Identities against `barycentricDenPoly` -/

section FieldEigenvalues

variable {𝕜 : Type*} [Field 𝕜] {m : ℕ}

/-- **Exact determinant identity for the bordered arrowhead pole pencil** against canonical
`barycentricDenPoly Finset.univ z w`. -/
theorem det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix
    (z w : Fin m → 𝕜) (x : 𝕜) :
    (x • barycentricArrowheadMass m 𝕜 - barycentricArrowheadMatrix z w).det =
      -(barycentricDenPoly Finset.univ z w).eval x := by
  rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_ring,
    barycentricDenPoly_def, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]

/-- **Exact determinant identity for the bordered arrowhead zero pencil** against canonical
`barycentricNumPoly Finset.univ z w f`. -/
theorem det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_mul
    (z w f : Fin m → 𝕜) (x : 𝕜) :
    (x • barycentricArrowheadMass m 𝕜 - barycentricArrowheadMatrix z (fun j ↦ w j * f j)).det =
      -(barycentricNumPoly Finset.univ z w f).eval x := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix z (fun j ↦ w j * f j) x

/-- Finite generalized eigenvalue determinant criterion: `(x • B - E).det = 0` iff
`(barycentricDenPoly Finset.univ z w).eval x = 0`. -/
theorem det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff
    (z w : Fin m → 𝕜) (x : 𝕜) :
    (x • barycentricArrowheadMass m 𝕜 - barycentricArrowheadMatrix z w).det = 0 ↔
      (barycentricDenPoly Finset.univ z w).eval x = 0 := by
  rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix, neg_eq_zero]

/-- Zero-pencil determinant criterion: `(x • B - E_{w * f}).det = 0` iff
`(barycentricNumPoly Finset.univ z w f).eval x = 0`. -/
theorem det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_mul_eq_zero_iff
    (z w f : Fin m → 𝕜) (x : 𝕜) :
    (x • barycentricArrowheadMass m 𝕜 -
        barycentricArrowheadMatrix z (fun j ↦ w j * f j)).det = 0 ↔
      (barycentricNumPoly Finset.univ z w f).eval x = 0 := by
  rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_mul, neg_eq_zero]

/-- Generalized eigenvector characterization of `barycentricDenPoly` roots: there exists a nonzero
vector `v : Fin (m + 1) → 𝕜` satisfying
`barycentricArrowheadMatrix z w *ᵥ v = x • (barycentricArrowheadMass m 𝕜 *ᵥ v)` iff
`(barycentricDenPoly Finset.univ z w).eval x = 0`. -/
theorem exists_barycentricArrowheadMatrix_mulVec_eq_smul_iff (z w : Fin m → 𝕜) (x : 𝕜) :
    (∃ v : Fin (m + 1) → 𝕜, v ≠ 0 ∧
        barycentricArrowheadMatrix z w *ᵥ v = x • (barycentricArrowheadMass m 𝕜 *ᵥ v)) ↔
      (barycentricDenPoly Finset.univ z w).eval x = 0 := by
  rw [← det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm]

/-- Generalized eigenvector characterization of `barycentricNumPoly` roots. -/
theorem exists_barycentricArrowheadMatrix_mul_mulVec_eq_smul_iff (z w f : Fin m → 𝕜) (x : 𝕜) :
    (∃ v : Fin (m + 1) → 𝕜, v ≠ 0 ∧
        barycentricArrowheadMatrix z (fun j ↦ w j * f j) *ᵥ v =
          x • (barycentricArrowheadMass m 𝕜 *ᵥ v)) ↔
      (barycentricNumPoly Finset.univ z w f).eval x = 0 := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact exists_barycentricArrowheadMatrix_mulVec_eq_smul_iff z (fun j ↦ w j * f j) x

/-- Off the support nodes (`∀ j, x ≠ z j`), `(x • B - E).det = 0` iff
`barycentricDen Finset.univ z w x = 0`. -/
theorem det_arrowhead_sub_eq_zero_iff_barycentricDen
    {z : Fin m → 𝕜} (w : Fin m → 𝕜) {x : 𝕜} (hx : ∀ j, x ≠ z j) :
    (x • barycentricArrowheadMass m 𝕜 - barycentricArrowheadMatrix z w).det = 0 ↔
      barycentricDen Finset.univ z w x = 0 := by
  have hx' : x ∉ z '' ↑(Finset.univ : Finset (Fin m)) := by
    rintro ⟨j, -, hj⟩; exact hx j hj.symm
  rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff,
    barycentricDenPoly_eval_eq_zero_iff w hx']

/-- Off the support nodes (`∀ j, x ≠ z j`), `(x • B - E_{w * f}).det = 0` iff
`barycentricNum Finset.univ z w f x = 0`. -/
theorem det_arrowhead_sub_mul_eq_zero_iff_barycentricNum
    {z : Fin m → 𝕜} (w f : Fin m → 𝕜) {x : 𝕜} (hx : ∀ j, x ≠ z j) :
    (x • barycentricArrowheadMass m 𝕜 -
        barycentricArrowheadMatrix z (fun j ↦ w j * f j)).det = 0 ↔
      barycentricNum Finset.univ z w f x = 0 := by
  have hx' : x ∉ z '' ↑(Finset.univ : Finset (Fin m)) := by
    rintro ⟨j, -, hj⟩; exact hx j hj.symm
  rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_mul_eq_zero_iff,
    barycentricNumPoly_eval_eq_zero_iff w f hx']

/-- Explicit off-support generalized eigenvector: when `∀ j, x ≠ z j` and
`barycentricDen Finset.univ z w x = 0`, the nonzero vector `Fin.cons 1 (fun j ↦ (x - z j)⁻¹)`
satisfies `barycentricArrowheadMatrix z w *ᵥ v = x • (barycentricArrowheadMass m 𝕜 *ᵥ v)`. -/
theorem barycentricArrowheadMatrix_mulVec_cons_inv {z w : Fin m → 𝕜} {x : 𝕜}
    (hx : ∀ j, x ≠ z j) (hd : barycentricDen Finset.univ z w x = 0) :
    let v : Fin (m + 1) → 𝕜 := Fin.cons 1 fun j ↦ (x - z j)⁻¹
    v ≠ 0 ∧ barycentricArrowheadMatrix z w *ᵥ v = x • (barycentricArrowheadMass m 𝕜 *ᵥ v) := by
  dsimp only
  let v : Fin (m + 1) → 𝕜 := Fin.cons 1 fun j ↦ (x - z j)⁻¹
  refine ⟨fun h0 ↦ one_ne_zero (α := 𝕜) (by simpa [v] using congrFun h0 0), ?_⟩
  ext k
  refine Fin.cases ?_ ?_ k
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, barycentricArrowheadMatrix_zero_zero,
      Fin.cons_zero, mul_one, zero_add, barycentricArrowheadMatrix_zero_succ, Fin.cons_succ,
      Pi.smul_apply, barycentricArrowheadMass_zero_left, zero_mul, Finset.sum_const_zero,
      smul_zero]
    rw [barycentricDen_def] at hd
    simpa [div_eq_mul_inv] using hd
  · intro i
    have hsub : x - z i ≠ 0 := sub_ne_zero_of_ne (hx i)
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, barycentricArrowheadMatrix_succ_zero,
      Fin.cons_zero, mul_one, barycentricArrowheadMatrix_succ_succ, Fin.cons_succ, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
      barycentricArrowheadMass_succ_zero, zero_add, barycentricArrowheadMass_succ_succ, one_mul,
      smul_eq_mul]
    calc
      1 + z i * (x - z i)⁻¹ = (x - z i) * (x - z i)⁻¹ + z i * (x - z i)⁻¹ := by
        rw [mul_inv_cancel₀ hsub]
      _ = x * (x - z i)⁻¹ := by ring

/-- Active support nodes are never generalized eigenvalues of the pole pencil: if `z` is injective
and `w j ≠ 0`, then `(z j • barycentricArrowheadMass m 𝕜 - barycentricArrowheadMatrix z w).det ≠
0`. -/
theorem det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_node_ne_zero
    {z w : Fin m → 𝕜} (hz : Function.Injective z) {j : Fin m} (hw : w j ≠ 0) :
    (z j • barycentricArrowheadMass m 𝕜 - barycentricArrowheadMatrix z w).det ≠ 0 := by
  rw [Ne, det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff,
    barycentricDenPoly_eval_node z w (Finset.mem_univ j)]
  refine mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
  exact sub_ne_zero_of_ne (hz.ne (Finset.ne_of_mem_erase hk).symm)

/-- Cardinality bound on finite generalized eigenvalues (counted with multiplicity): whenever
`barycentricDenPoly s z w ≠ 0`, `(barycentricDenPoly s z w).roots.card ≤ #s - 1`. -/
theorem card_roots_barycentricDenPoly_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {z w : ι → 𝕜} (hq : barycentricDenPoly s z w ≠ 0) :
    (barycentricDenPoly s z w).roots.card ≤ #s - 1 := by
  have hlt : ((barycentricDenPoly s z w).roots.card : WithBot ℕ) < #s :=
    lt_of_le_of_lt (Polynomial.card_roots hq) (barycentricDenPoly_degree_lt s z w)
  exact Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hlt)

/-- When `z` is injective on `s` and some weight `w j` (`j ∈ s`) is nonzero,
`barycentricDenPoly s z w ≠ 0` and its finite root multiset has cardinality at most `#s - 1`. -/
theorem barycentricDenPoly_ne_zero_and_card_roots_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {z w : ι → 𝕜} (hz : Set.InjOn z s) {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) :
    barycentricDenPoly s z w ≠ 0 ∧ (barycentricDenPoly s z w).roots.card ≤ #s - 1 := by
  have hq : barycentricDenPoly s z w ≠ 0 := barycentricDenPoly_ne_zero hz hj hw
  exact ⟨hq, card_roots_barycentricDenPoly_le hq⟩

end FieldEigenvalues

/-! ### 4. Simple-Pole Residue Formula on Canonical Barycentric Quotients -/

section Residue

/-- Simple-pole residue quotient
`barycentricNum s z w f p / (-∑ j ∈ s, w j / (p - z j) ^ 2)` at an off-support simple pole `p`. -/
def barycentricPoleResidue {𝕜 ι : Type*} [Field 𝕜] (s : Finset ι) (z w f : ι → 𝕜) (p : 𝕜) : 𝕜 :=
  barycentricNum s z w f p / (-∑ j ∈ s, w j / (p - z j) ^ 2)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.barycentricPoleResidue`. -/
theorem barycentricPoleResidue_def {𝕜 ι : Type*} [Field 𝕜] (s : Finset ι) (z w f : ι → 𝕜)
    (p : 𝕜) :
    barycentricPoleResidue s z w f p =
      barycentricNum s z w f p / (-∑ j ∈ s, w j / (p - z j) ^ 2) := by rfl

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

/-- **Simple-pole residue limit** (unwrapped form on `barycentricQuot`), reusing
`hasDerivAt_barycentricDen` and `hasDerivAt_barycentricNum` from `Barycentric.Calculus`. -/
theorem tendsto_sub_mul_barycentricQuot_nhdsNE_raw {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    {p : 𝕜} (hp : p ∉ z '' ↑s) (hden : barycentricDen s z w p = 0)
    (hderiv : -∑ j ∈ s, w j / (p - z j) ^ 2 ≠ 0) :
    Tendsto (fun x ↦ (x - p) * barycentricQuot s z w f x) (𝓝[≠] p)
      (𝓝 (barycentricNum s z w f p / (-∑ j ∈ s, w j / (p - z j) ^ 2))) := by
  have hN : Tendsto (barycentricNum s z w f) (𝓝[≠] p) (𝓝 (barycentricNum s z w f p)) :=
    (hasDerivAt_barycentricNum s w f hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (slope (barycentricDen s z w) p) (𝓝[≠] p)
      (𝓝 (-∑ j ∈ s, w j / (p - z j) ^ 2)) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_barycentricDen s w hp)
  have hD : Tendsto (fun x ↦ barycentricDen s z w x / (x - p)) (𝓝[≠] p)
      (𝓝 (-∑ j ∈ s, w j / (p - z j) ^ 2)) :=
    hslope.congr fun x ↦ by simp [slope_def_field, hden]
  refine (hN.div hD hderiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  change barycentricNum s z w f x / (barycentricDen s z w x / (x - p)) =
    (x - p) * barycentricQuot s z w f x
  rw [barycentricQuot_def, div_div_eq_mul_div, mul_comm (barycentricNum s z w f x) (x - p),
    mul_div_assoc]

/-- **Simple-pole residue limit** on `barycentricQuot` expressed via `barycentricPoleResidue`. -/
theorem tendsto_sub_mul_barycentricQuot_nhdsNE {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜)
    {p : 𝕜} (hp : p ∉ z '' ↑s) (hden : barycentricDen s z w p = 0)
    (hderiv : -∑ j ∈ s, w j / (p - z j) ^ 2 ≠ 0) :
    Tendsto (fun x ↦ (x - p) * barycentricQuot s z w f x) (𝓝[≠] p)
      (𝓝 (barycentricPoleResidue s z w f p)) := by
  rw [barycentricPoleResidue_def]
  exact tendsto_sub_mul_barycentricQuot_nhdsNE_raw f hp hden hderiv

/-- **Simple-pole residue limit** on `barycentricPolyQuot` (raw form). -/
theorem tendsto_sub_mul_barycentricPolyQuot_nhdsNE_raw [DecidableEq ι] {s : Finset ι}
    {z w : ι → 𝕜} (f : ι → 𝕜) {p : 𝕜} (hp : p ∉ z '' ↑s)
    (hden : barycentricDen s z w p = 0) (hderiv : -∑ j ∈ s, w j / (p - z j) ^ 2 ≠ 0) :
    Tendsto (fun x ↦ (x - p) * barycentricPolyQuot s z w f x) (𝓝[≠] p)
      (𝓝 (barycentricNum s z w f p / (-∑ j ∈ s, w j / (p - z j) ^ 2))) := by
  have hlim := tendsto_sub_mul_barycentricQuot_nhdsNE_raw f hp hden hderiv
  refine hlim.congr' ?_
  have hall : (⋂ j ∈ s, {x : 𝕜 | x ≠ z j}) ∈ 𝓝 p :=
    (Filter.biInter_finset_mem s).mpr fun j hj ↦
      isOpen_ne.mem_nhds fun h ↦ hp ⟨j, hj, h.symm⟩
  filter_upwards [nhdsWithin_le_nhds hall] with x hx
  have hx_notMem : x ∉ z '' ↑s := fun ⟨j, hj, hxj⟩ ↦
    Set.mem_iInter₂.mp hx j hj hxj.symm
  rw [barycentricPolyQuot_eq_barycentricQuot w f hx_notMem]

/-- **Simple-pole residue limit** on `barycentricPolyQuot` via `barycentricPoleResidue`. -/
theorem tendsto_sub_mul_barycentricPolyQuot_nhdsNE [DecidableEq ι] {s : Finset ι}
    {z w : ι → 𝕜} (f : ι → 𝕜) {p : 𝕜} (hp : p ∉ z '' ↑s)
    (hden : barycentricDen s z w p = 0) (hderiv : -∑ j ∈ s, w j / (p - z j) ^ 2 ≠ 0) :
    Tendsto (fun x ↦ (x - p) * barycentricPolyQuot s z w f x) (𝓝[≠] p)
      (𝓝 (barycentricPoleResidue s z w f p)) := by
  rw [barycentricPoleResidue_def]
  exact tendsto_sub_mul_barycentricPolyQuot_nhdsNE_raw f hp hden hderiv

end Residue

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete two-node pole-pencil and simple-pole residue witness on `z = ![-1, 1]`, `w = ![1, 1]`,
`f = ![0, 1]`: `(x • B - E).det = -2 * x` locates the unique finite generalized eigenvalue at
`p = 0 ∉ {-1, 1}`, with `barycentricPoleResidue Finset.univ z w f 0 = 1 / 2` and deleted limit
`Tendsto (fun x ↦ x * barycentricPolyQuot Finset.univ z w f x) (𝓝[≠] 0) (𝓝 (1 / 2))`. -/
private theorem barycentric_fin_two_arrowhead_pole_residue_witness :
    let z : Fin 2 → ℝ := ![-1, 1]
    let w : Fin 2 → ℝ := ![1, 1]
    let f : Fin 2 → ℝ := ![0, 1]
    (∀ x : ℝ, (x • barycentricArrowheadMass 2 ℝ - barycentricArrowheadMatrix z w).det = -2 * x) ∧
      barycentricPoleResidue Finset.univ z w f 0 = 1 / 2 ∧
      Tendsto (fun x : ℝ ↦ x * barycentricPolyQuot Finset.univ z w f x) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  dsimp only
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hdet : ∀ x : ℝ,
      (x • barycentricArrowheadMass 2 ℝ - barycentricArrowheadMatrix ![-1, 1] ![1, 1]).det =
        -2 * x := by
    intro x
    rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix, barycentricDenPoly_def,
      Fin.sum_univ_two, he0, he1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Finset.prod_singleton,
      Polynomial.eval_sub, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hres : barycentricPoleResidue Finset.univ ![-1, (1 : ℝ)] ![1, 1] ![0, 1] 0 = 1 / 2 := by
    rw [barycentricPoleResidue_def, barycentricNum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hp : (0 : ℝ) ∉ ![-1, (1 : ℝ)] '' ↑(Finset.univ : Finset (Fin 2)) := by
    rintro ⟨j, -, hj⟩; fin_cases j <;> norm_num at hj
  have hd : barycentricDen Finset.univ ![-1, (1 : ℝ)] ![1, 1] 0 = 0 := by
    rw [barycentricDen_def, Fin.sum_univ_two]; norm_num
  have hderiv : -∑ j : Fin 2, (![1, (1 : ℝ)] j) / (0 - ![-1, (1 : ℝ)] j) ^ 2 ≠ 0 := by
    rw [Fin.sum_univ_two]; norm_num
  refine ⟨hdet, hres, ?_⟩
  have hlim := tendsto_sub_mul_barycentricPolyQuot_nhdsNE ![0, (1 : ℝ)] hp hd hderiv
  rw [hres] at hlim
  simpa using hlim

end Witnesses

end PaperLib.NumericalAnalysis
