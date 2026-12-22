module

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import PaperLib.NumericalAnalysis.Approximation.CubicBSpline

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Boundary-Modified Cubic B-Splines of Babu, Han, and Asharaf

Develops the boundary-modified cubic B-splines $\tilde{C}_j(a, h, s)$ of Babu, Han, and Asharaf
(2022) on uniform grids $s_k = a + k h$ ($M \ge 7$):

1. **Boundary-modified basis and regularity**: `BSpline.modifiedCubic`, branch identities at left,
   interior, and right nodes, and $C^2(\mathbb{R})$ regularity `BSpline.contDiff_modifiedCubic`.
2. **Collocation and derivative matrices and centrosymmetry**: dimensionless matrices
   `BSpline.modifiedCubicCollocMatrix` ($\mathbf{A}_M$) and `BSpline.modifiedCubicDerivMatrix`
   ($\mathbf{B}_M$), grid scaling identities `BSpline.modifiedCubic_node_eq` and
   `BSpline.deriv_modifiedCubic_node_eq`, centrosymmetry of $\mathbf{A}_M$
   (`BSpline.modifiedCubicCollocMatrix_isCentrosymmetric`,
   `BSpline.modifiedCubicCollocMatrix_centrosymmetric`) in terms of `Matrix.IsCentrosymmetric` and
   `PaperLib.Matrix.reversal`, and skew-centrosymmetry
   $J \mathbf{B}_M J = -\mathbf{B}_M$ (`BSpline.modifiedCubicDerivMatrix_skewCentrosymmetric`).
3. **Cubic polynomial reproduction**: `BSpline.exists_modifiedCubic_rep_of_natDegree_le_three`,
   showing that every polynomial $P \in \mathbb{R}[X]$ of degree $\le 3$ admits an exact
   representation $\sum_{j = 0}^M d_j \tilde{C}_j(a, h, s) = P(s)$ on $[a, a + M h]$ for $M \ge 7$.

## Main declarations

* `BSpline.modifiedCubic`, `BSpline.modifiedCubic_def`, `BSpline.modifiedCubic_apply`,
  `BSpline.modifiedCubic_zero`, `BSpline.modifiedCubic_one`, `BSpline.modifiedCubic_two`,
  `BSpline.modifiedCubic_three`, `BSpline.modifiedCubic_interior`,
  `BSpline.modifiedCubic_sub_three`, `BSpline.modifiedCubic_sub_two`,
  `BSpline.modifiedCubic_sub_one`, `BSpline.modifiedCubic_last`, `BSpline.contDiff_modifiedCubic`.
* `BSpline.modifiedCubicCollocMatrix`, `BSpline.modifiedCubicCollocMatrix_def`,
  `BSpline.modifiedCubicCollocMatrix_apply`, `BSpline.modifiedCubicDerivMatrix`,
  `BSpline.modifiedCubicDerivMatrix_def`, `BSpline.modifiedCubicDerivMatrix_apply`.
* `BSpline.modifiedCubic_node_eq`, `BSpline.deriv_modifiedCubic_node_eq`,
  `BSpline.modifiedCubicCollocMatrix_isCentrosymmetric`,
  `BSpline.modifiedCubicCollocMatrix_centrosymmetric`,
  `BSpline.modifiedCubicDerivMatrix_skewCentrosymmetric`.
* `BSpline.exists_modifiedCubic_rep_of_natDegree_le_three`.

## References

* Nizamudheen V, Riyasudheen TK, Noufal Asharaf, Shefeeq T, *Modified Cubic B-spline Based
  Differential Quadrature Methods for Time-fractional Black-Scholes Equation*, arXiv:2508.06780
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Polynomial
open scoped ContDiff Matrix Topology

namespace BSpline

/-! ### 1. Babu–Han–Asharaf Boundary-Modified Cubic B-Splines and Matrices -/

/-- The boundary-modified cubic B-splines $\tilde{C}_j(a, h, s)$ ($j \in \mathrm{Fin}(M + 1)$) of
Babu, Han, and Asharaf (2022), eliminating the external splines $C_{-1}$ and $C_{M + 1}$ via
fourth-order boundary modifications at $j \in \{0, 1, 2, 3\}$ and
$j \in \{M - 3, M - 2, M - 1, M\}$. -/
noncomputable def modifiedCubic (M : ℕ) (a h : ℝ) (j : Fin (M + 1)) (s : ℝ) : ℝ :=
  if j.val = 0 then cardinalCubic a h 0 s + 4 * cardinalCubic a h (-1) s
  else if j.val = 1 then
    cardinalCubic a h 1 s - (7 / 2 : ℝ) * cardinalCubic a h (-1) s +
      (5 / 8 : ℝ) * cardinalCubic a h 0 s
  else if j.val = 2 then
    cardinalCubic a h 2 s + (88 / 37 : ℝ) * cardinalCubic a h (-1) s -
      (21 / 37 : ℝ) * cardinalCubic a h 0 s - (4 / 37 : ℝ) * cardinalCubic a h 1 s
  else if j.val = 3 then
    cardinalCubic a h 3 s - cardinalCubic a h (-1) s +
      (1 / 4 : ℝ) * cardinalCubic a h 0 s - (1 / 4 : ℝ) * cardinalCubic a h 2 s
  else if j.val = M - 3 then
    cardinalCubic a h ((M : ℤ) - 3) s - cardinalCubic a h ((M : ℤ) + 1) s +
      (1 / 4 : ℝ) * cardinalCubic a h (M : ℤ) s -
      (1 / 4 : ℝ) * cardinalCubic a h ((M : ℤ) - 2) s
  else if j.val = M - 2 then
    cardinalCubic a h ((M : ℤ) - 2) s + (88 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s -
      (21 / 37 : ℝ) * cardinalCubic a h (M : ℤ) s -
      (4 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) - 1) s
  else if j.val = M - 1 then
    cardinalCubic a h ((M : ℤ) - 1) s - (7 / 2 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s +
      (5 / 8 : ℝ) * cardinalCubic a h (M : ℤ) s
  else if j.val = M then
    cardinalCubic a h (M : ℤ) s + 4 * cardinalCubic a h ((M : ℤ) + 1) s
  else cardinalCubic a h (j.val : ℤ) s

/-- Unapplied definitional equality for `BSpline.modifiedCubic`. -/
theorem modifiedCubic_def (M : ℕ) (a h : ℝ) (j : Fin (M + 1)) :
    modifiedCubic M a h j = fun s ↦
      if j.val = 0 then cardinalCubic a h 0 s + 4 * cardinalCubic a h (-1) s
      else if j.val = 1 then
        cardinalCubic a h 1 s - (7 / 2 : ℝ) * cardinalCubic a h (-1) s +
          (5 / 8 : ℝ) * cardinalCubic a h 0 s
      else if j.val = 2 then
        cardinalCubic a h 2 s + (88 / 37 : ℝ) * cardinalCubic a h (-1) s -
          (21 / 37 : ℝ) * cardinalCubic a h 0 s - (4 / 37 : ℝ) * cardinalCubic a h 1 s
      else if j.val = 3 then
        cardinalCubic a h 3 s - cardinalCubic a h (-1) s +
          (1 / 4 : ℝ) * cardinalCubic a h 0 s - (1 / 4 : ℝ) * cardinalCubic a h 2 s
      else if j.val = M - 3 then
        cardinalCubic a h ((M : ℤ) - 3) s - cardinalCubic a h ((M : ℤ) + 1) s +
          (1 / 4 : ℝ) * cardinalCubic a h (M : ℤ) s -
          (1 / 4 : ℝ) * cardinalCubic a h ((M : ℤ) - 2) s
      else if j.val = M - 2 then
        cardinalCubic a h ((M : ℤ) - 2) s + (88 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s -
          (21 / 37 : ℝ) * cardinalCubic a h (M : ℤ) s -
          (4 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) - 1) s
      else if j.val = M - 1 then
        cardinalCubic a h ((M : ℤ) - 1) s - (7 / 2 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s +
          (5 / 8 : ℝ) * cardinalCubic a h (M : ℤ) s
      else if j.val = M then
        cardinalCubic a h (M : ℤ) s + 4 * cardinalCubic a h ((M : ℤ) + 1) s
      else cardinalCubic a h (j.val : ℤ) s := by
  delta modifiedCubic
  rfl

/-- Applied definitional equality for `BSpline.modifiedCubic`. -/
theorem modifiedCubic_apply (M : ℕ) (a h : ℝ) (j : Fin (M + 1)) (s : ℝ) :
    modifiedCubic M a h j s =
      if j.val = 0 then cardinalCubic a h 0 s + 4 * cardinalCubic a h (-1) s
      else if j.val = 1 then
        cardinalCubic a h 1 s - (7 / 2 : ℝ) * cardinalCubic a h (-1) s +
          (5 / 8 : ℝ) * cardinalCubic a h 0 s
      else if j.val = 2 then
        cardinalCubic a h 2 s + (88 / 37 : ℝ) * cardinalCubic a h (-1) s -
          (21 / 37 : ℝ) * cardinalCubic a h 0 s - (4 / 37 : ℝ) * cardinalCubic a h 1 s
      else if j.val = 3 then
        cardinalCubic a h 3 s - cardinalCubic a h (-1) s +
          (1 / 4 : ℝ) * cardinalCubic a h 0 s - (1 / 4 : ℝ) * cardinalCubic a h 2 s
      else if j.val = M - 3 then
        cardinalCubic a h ((M : ℤ) - 3) s - cardinalCubic a h ((M : ℤ) + 1) s +
          (1 / 4 : ℝ) * cardinalCubic a h (M : ℤ) s -
          (1 / 4 : ℝ) * cardinalCubic a h ((M : ℤ) - 2) s
      else if j.val = M - 2 then
        cardinalCubic a h ((M : ℤ) - 2) s + (88 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s -
          (21 / 37 : ℝ) * cardinalCubic a h (M : ℤ) s -
          (4 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) - 1) s
      else if j.val = M - 1 then
        cardinalCubic a h ((M : ℤ) - 1) s - (7 / 2 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s +
          (5 / 8 : ℝ) * cardinalCubic a h (M : ℤ) s
      else if j.val = M then
        cardinalCubic a h (M : ℤ) s + 4 * cardinalCubic a h ((M : ℤ) + 1) s
      else cardinalCubic a h (j.val : ℤ) s := by
  delta modifiedCubic
  rfl

/-- Branch formula for $\tilde{C}_0$. -/
theorem modifiedCubic_zero {M : ℕ} (a h : ℝ) {j : Fin (M + 1)} (hj : j.val = 0) (s : ℝ) :
    modifiedCubic M a h j s = cardinalCubic a h 0 s + 4 * cardinalCubic a h (-1) s := by
  rw [modifiedCubic_apply]; simp [hj]

/-- Branch formula for $\tilde{C}_1$. -/
theorem modifiedCubic_one {M : ℕ} (a h : ℝ) {j : Fin (M + 1)} (hj : j.val = 1) (s : ℝ) :
    modifiedCubic M a h j s =
      cardinalCubic a h 1 s - (7 / 2 : ℝ) * cardinalCubic a h (-1) s +
        (5 / 8 : ℝ) * cardinalCubic a h 0 s := by
  rw [modifiedCubic_apply]; simp [hj]

/-- Branch formula for $\tilde{C}_2$. -/
theorem modifiedCubic_two {M : ℕ} (a h : ℝ) {j : Fin (M + 1)} (hj : j.val = 2) (s : ℝ) :
    modifiedCubic M a h j s =
      cardinalCubic a h 2 s + (88 / 37 : ℝ) * cardinalCubic a h (-1) s -
        (21 / 37 : ℝ) * cardinalCubic a h 0 s - (4 / 37 : ℝ) * cardinalCubic a h 1 s := by
  rw [modifiedCubic_apply]; simp [hj]

/-- Branch formula for $\tilde{C}_3$. -/
theorem modifiedCubic_three {M : ℕ} (a h : ℝ) {j : Fin (M + 1)} (hj : j.val = 3) (s : ℝ) :
    modifiedCubic M a h j s =
      cardinalCubic a h 3 s - cardinalCubic a h (-1) s +
        (1 / 4 : ℝ) * cardinalCubic a h 0 s - (1 / 4 : ℝ) * cardinalCubic a h 2 s := by
  rw [modifiedCubic_apply]; simp [hj]

/-- Interior branch formula $\tilde{C}_j = C_j$ for $4 \le j \le M - 4$. -/
theorem modifiedCubic_interior {M : ℕ} (a h : ℝ) {j : Fin (M + 1)}
    (hjlo : 4 ≤ j.val) (hjhi : j.val ≤ M - 4) (s : ℝ) :
    modifiedCubic M a h j s = cardinalCubic a h (j.val : ℤ) s := by
  rw [modifiedCubic_apply]
  simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, show j.val ≠ 2 by omega,
    show j.val ≠ 3 by omega, show j.val ≠ M - 3 by omega, show j.val ≠ M - 2 by omega,
    show j.val ≠ M - 1 by omega, show j.val ≠ M by omega]

/-- Branch formula for $\tilde{C}_{M - 3}$ ($7 \le M$). -/
theorem modifiedCubic_sub_three {M : ℕ} (hM : 7 ≤ M) (a h : ℝ) {j : Fin (M + 1)}
    (hj : j.val = M - 3) (s : ℝ) :
    modifiedCubic M a h j s =
      cardinalCubic a h ((M : ℤ) - 3) s - cardinalCubic a h ((M : ℤ) + 1) s +
        (1 / 4 : ℝ) * cardinalCubic a h (M : ℤ) s -
        (1 / 4 : ℝ) * cardinalCubic a h ((M : ℤ) - 2) s := by
  rw [modifiedCubic_apply]
  simp [hj, show M - 3 ≠ 0 by omega, show M - 3 ≠ 1 by omega,
    show M - 3 ≠ 2 by omega, show M - 3 ≠ 3 by omega]

/-- Branch formula for $\tilde{C}_{M - 2}$ ($7 \le M$). -/
theorem modifiedCubic_sub_two {M : ℕ} (hM : 7 ≤ M) (a h : ℝ) {j : Fin (M + 1)}
    (hj : j.val = M - 2) (s : ℝ) :
    modifiedCubic M a h j s =
      cardinalCubic a h ((M : ℤ) - 2) s + (88 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s -
        (21 / 37 : ℝ) * cardinalCubic a h (M : ℤ) s -
        (4 / 37 : ℝ) * cardinalCubic a h ((M : ℤ) - 1) s := by
  rw [modifiedCubic_apply]
  simp [hj, show M - 2 ≠ 0 by omega, show M - 2 ≠ 1 by omega,
    show M - 2 ≠ 2 by omega, show M - 2 ≠ 3 by omega, show M - 2 ≠ M - 3 by omega]

/-- Branch formula for $\tilde{C}_{M - 1}$ ($7 \le M$). -/
theorem modifiedCubic_sub_one {M : ℕ} (hM : 7 ≤ M) (a h : ℝ) {j : Fin (M + 1)}
    (hj : j.val = M - 1) (s : ℝ) :
    modifiedCubic M a h j s =
      cardinalCubic a h ((M : ℤ) - 1) s - (7 / 2 : ℝ) * cardinalCubic a h ((M : ℤ) + 1) s +
        (5 / 8 : ℝ) * cardinalCubic a h (M : ℤ) s := by
  rw [modifiedCubic_apply]
  simp [hj, show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega,
    show M - 1 ≠ 2 by omega, show M - 1 ≠ 3 by omega,
    show M - 1 ≠ M - 3 by omega, show M - 1 ≠ M - 2 by omega]

/-- Branch formula for $\tilde{C}_M$ ($7 \le M$). -/
theorem modifiedCubic_last {M : ℕ} (hM : 7 ≤ M) (a h : ℝ) {j : Fin (M + 1)}
    (hj : j.val = M) (s : ℝ) :
    modifiedCubic M a h j s =
      cardinalCubic a h (M : ℤ) s + 4 * cardinalCubic a h ((M : ℤ) + 1) s := by
  rw [modifiedCubic_apply]
  simp [hj, show M ≠ 0 by omega, show M ≠ 1 by omega,
    show M ≠ 2 by omega, show M ≠ 3 by omega,
    show M ≠ M - 3 by omega, show M ≠ M - 2 by omega, show M ≠ M - 1 by omega]

/-- Every boundary-modified cubic B-spline `BSpline.modifiedCubic M a h j` belongs to
$C^2(\mathbb{R})$. -/
theorem contDiff_modifiedCubic {M : ℕ} (a h : ℝ) (j : Fin (M + 1)) :
    ContDiff ℝ 2 (modifiedCubic M a h j) := by
  rw [modifiedCubic_def]
  have hc : ∀ k : ℤ, ContDiff ℝ 2 (cardinalCubic a h k) := fun k ↦ contDiff_cardinalCubic a h k
  split_ifs
  · exact (hc 0).add (contDiff_const.mul (hc (-1)))
  · exact ((hc 1).sub (contDiff_const.mul (hc (-1)))).add (contDiff_const.mul (hc 0))
  · exact (((hc 2).add (contDiff_const.mul (hc (-1)))).sub
      (contDiff_const.mul (hc 0))).sub (contDiff_const.mul (hc 1))
  · exact (((hc 3).sub (hc (-1))).add (contDiff_const.mul (hc 0))).sub
      (contDiff_const.mul (hc 2))
  · exact (((hc ((M : ℤ) - 3)).sub (hc ((M : ℤ) + 1))).add
      (contDiff_const.mul (hc (M : ℤ)))).sub (contDiff_const.mul (hc ((M : ℤ) - 2)))
  · exact (((hc ((M : ℤ) - 2)).add (contDiff_const.mul (hc ((M : ℤ) + 1)))).sub
      (contDiff_const.mul (hc (M : ℤ)))).sub (contDiff_const.mul (hc ((M : ℤ) - 1)))
  · exact ((hc ((M : ℤ) - 1)).sub (contDiff_const.mul (hc ((M : ℤ) + 1)))).add
      (contDiff_const.mul (hc (M : ℤ)))
  · exact (hc (M : ℤ)).add (contDiff_const.mul (hc ((M : ℤ) + 1)))
  · exact hc (j.val : ℤ)

/-- The dimensionless collocation matrix $\mathbf{A}_M$ with entries
$(\mathbf{A}_M)_{j, i} = \tilde{C}_j(0, 1, i)$. -/
noncomputable def modifiedCubicCollocMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun j i ↦ modifiedCubic M 0 1 j (i.val : ℝ)

/-- Unapplied definitional equality for `BSpline.modifiedCubicCollocMatrix`. -/
theorem modifiedCubicCollocMatrix_def (M : ℕ) :
    modifiedCubicCollocMatrix M = Matrix.of fun j i ↦ modifiedCubic M 0 1 j (i.val : ℝ) := by
  delta modifiedCubicCollocMatrix
  rfl

/-- Applied definitional equality for `BSpline.modifiedCubicCollocMatrix`. -/
@[simp]
theorem modifiedCubicCollocMatrix_apply (M : ℕ) (j i : Fin (M + 1)) :
    modifiedCubicCollocMatrix M j i = modifiedCubic M 0 1 j (i.val : ℝ) := by
  delta modifiedCubicCollocMatrix
  rfl

/-- The dimensionless first-derivative matrix $\mathbf{B}_M$ with entries
$(\mathbf{B}_M)_{j, i} = \tilde{C}_j'(0, 1, i)$. -/
noncomputable def modifiedCubicDerivMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun j i ↦ deriv (modifiedCubic M 0 1 j) (i.val : ℝ)

/-- Unapplied definitional equality for `BSpline.modifiedCubicDerivMatrix`. -/
theorem modifiedCubicDerivMatrix_def (M : ℕ) :
    modifiedCubicDerivMatrix M = Matrix.of fun j i ↦ deriv (modifiedCubic M 0 1 j) (i.val : ℝ) := by
  delta modifiedCubicDerivMatrix
  rfl

/-- Applied definitional equality for `BSpline.modifiedCubicDerivMatrix`. -/
@[simp]
theorem modifiedCubicDerivMatrix_apply (M : ℕ) (j i : Fin (M + 1)) :
    modifiedCubicDerivMatrix M j i = deriv (modifiedCubic M 0 1 j) (i.val : ℝ) := by
  delta modifiedCubicDerivMatrix
  rfl

/-- Grid invariance $\tilde{C}_j(a, h, a + i h) = (\mathbf{A}_M)_{j, i}$ for all $h > 0$. -/
theorem modifiedCubic_node_eq {M : ℕ} {a h : ℝ} (hh : 0 < h) (j i : Fin (M + 1)) :
    modifiedCubic M a h j (a + (i.val : ℝ) * h) = modifiedCubicCollocMatrix M j i := by
  have hcard : ∀ k : ℤ, cardinalCubic a h k (a + (i.val : ℝ) * h) =
      cardinalCubic 0 1 k (i.val : ℝ) := by
    intro k
    rw [cardinalCubic_affine a h k (a + (i.val : ℝ) * h), cardinalCubic_affine 0 1 k (i.val : ℝ)]
    congr 1; field_simp [hh.ne']; ring
  rw [modifiedCubicCollocMatrix_apply, modifiedCubic_apply, modifiedCubic_apply]
  simp_rw [hcard]

/-- Grid scaling $h\,\tilde{C}_j'(a, h, a + i h) = (\mathbf{B}_M)_{j, i}$ for all $h > 0$. -/
theorem deriv_modifiedCubic_node_eq {M : ℕ} {a h : ℝ} (hh : 0 < h) (j i : Fin (M + 1)) :
    h * deriv (modifiedCubic M a h j) (a + (i.val : ℝ) * h) = modifiedCubicDerivMatrix M j i := by
  have hfun : modifiedCubic M a h j = fun s ↦ modifiedCubic M 0 1 j ((s - a) / h) := by
    ext s
    have hcard : ∀ k : ℤ, cardinalCubic a h k s = cardinalCubic 0 1 k ((s - a) / h) := by
      intro k
      rw [cardinalCubic_affine a h k s, cardinalCubic_affine 0 1 k ((s - a) / h)]
      congr 1; field_simp [hh.ne']; ring
    rw [modifiedCubic_apply, modifiedCubic_apply]
    simp_rw [hcard]
  rw [hfun]
  have hd_ref : HasDerivAt (modifiedCubic M 0 1 j)
      (deriv (modifiedCubic M 0 1 j) (i.val : ℝ)) (i.val : ℝ) :=
    ((contDiff_modifiedCubic 0 1 j).differentiable (by decide) _).hasDerivAt
  have hd_aff : HasDerivAt (fun s ↦ (s - a) / h) (1 / h) (a + (i.val : ℝ) * h) := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id (a + (i.val : ℝ) * h)).sub_const a).div_const h
  have heval : (a + (i.val : ℝ) * h - a) / h = (i.val : ℝ) := by field_simp [hh.ne']; ring
  have hcomp : HasDerivAt (fun s ↦ modifiedCubic M 0 1 j ((s - a) / h))
      (deriv (modifiedCubic M 0 1 j) (i.val : ℝ) * (1 / h)) (a + (i.val : ℝ) * h) := by
    have hd_ref' : HasDerivAt (modifiedCubic M 0 1 j)
        (deriv (modifiedCubic M 0 1 j) (i.val : ℝ)) ((a + (i.val : ℝ) * h - a) / h) :=
      heval.symm ▸ hd_ref
    exact hd_ref'.comp (a + (i.val : ℝ) * h) hd_aff
  rw [hcomp.deriv, modifiedCubicDerivMatrix_apply]
  field_simp [hh.ne']

private lemma modifiedCubic_rev_eq {M : ℕ} (hM : 7 ≤ M) (j : Fin (M + 1)) (x : ℝ) :
    modifiedCubic M 0 1 j.rev ((M : ℝ) - x) = modifiedCubic M 0 1 j x := by
  have hrev_val : j.rev.val = M - j.val := by have h1 := Fin.val_rev j; omega
  have href : ∀ k : ℤ, cardinalCubic 0 1 ((M : ℤ) - k) ((M : ℝ) - x) =
      cardinalCubic 0 1 k x := fun k ↦ by simpa using cardinalCubic_reflect 0 1 M k x
  have href' : ∀ k : ℤ, cardinalCubic 0 1 k ((M : ℝ) - x) =
      cardinalCubic 0 1 ((M : ℤ) - k) x := fun k ↦ by
    simpa [sub_sub_cancel] using href ((M : ℤ) - k)
  by_cases hj0 : j.val = 0
  · rw [modifiedCubic_last hM 0 1 (by omega), modifiedCubic_zero 0 1 hj0]
    have h1 := href 0; have h2 := href (-1)
    simp only [sub_zero, sub_neg_eq_add] at h1 h2; rw [h1, h2]
  by_cases hj1 : j.val = 1
  · rw [modifiedCubic_sub_one hM 0 1 (by omega), modifiedCubic_one 0 1 hj1]
    have h1 := href 1; have h2 := href (-1); have h3 := href 0
    simp only [sub_neg_eq_add, sub_zero] at h1 h2 h3; rw [h1, h2, h3]
  by_cases hj2 : j.val = 2
  · rw [modifiedCubic_sub_two hM 0 1 (by omega), modifiedCubic_two 0 1 hj2]
    have h1 := href 2; have h2 := href (-1); have h3 := href 0; have h4 := href 1
    simp only [sub_neg_eq_add, sub_zero] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  by_cases hj3 : j.val = 3
  · rw [modifiedCubic_sub_three hM 0 1 (by omega), modifiedCubic_three 0 1 hj3]
    have h1 := href 3; have h2 := href (-1); have h3 := href 0; have h4 := href 2
    simp only [sub_neg_eq_add, sub_zero] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  by_cases hjm3 : j.val = M - 3
  · rw [modifiedCubic_three 0 1 (by omega), modifiedCubic_sub_three hM 0 1 hjm3]
    have h1 := href' 3; have h2 := href' (-1); have h3 := href' 0; have h4 := href' 2
    simp only [sub_neg_eq_add, sub_zero] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  by_cases hjm2 : j.val = M - 2
  · rw [modifiedCubic_two 0 1 (by omega), modifiedCubic_sub_two hM 0 1 hjm2]
    have h1 := href' 2; have h2 := href' (-1); have h3 := href' 0; have h4 := href' 1
    simp only [sub_neg_eq_add, sub_zero] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  by_cases hjm1 : j.val = M - 1
  · rw [modifiedCubic_one 0 1 (by omega), modifiedCubic_sub_one hM 0 1 hjm1]
    have h1 := href' 1; have h2 := href' (-1); have h3 := href' 0
    simp only [sub_neg_eq_add, sub_zero] at h1 h2 h3; rw [h1, h2, h3]
  by_cases hjm0 : j.val = M
  · rw [modifiedCubic_zero 0 1 (by omega), modifiedCubic_last hM 0 1 hjm0]
    have h1 := href' 0; have h2 := href' (-1)
    simp only [sub_zero, sub_neg_eq_add] at h1 h2; rw [h1, h2]
  have hj_lo : 4 ≤ j.val := by omega
  have hj_hi : j.val ≤ M - 4 := by omega
  have hjr_lo : 4 ≤ j.rev.val := by omega
  have hjr_hi : j.rev.val ≤ M - 4 := by omega
  rw [modifiedCubic_interior 0 1 hjr_lo hjr_hi, modifiedCubic_interior 0 1 hj_lo hj_hi]
  have hcast : (j.rev.val : ℤ) = (M : ℤ) - (j.val : ℤ) := by omega
  rw [hcast]
  exact href (j.val : ℤ)

/-- Centrosymmetry of the collocation matrix $\mathbf{A}_M$ for all $M \ge 7$. -/
theorem modifiedCubicCollocMatrix_isCentrosymmetric {M : ℕ} (hM : 7 ≤ M) :
    (modifiedCubicCollocMatrix M).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]
  intro j i
  rw [modifiedCubicCollocMatrix_apply, modifiedCubicCollocMatrix_apply]
  have hi_nat : i.rev.val = M - i.val := by have h1 := Fin.val_rev i; omega
  have hi : (i.rev.val : ℝ) = (M : ℝ) - (i.val : ℝ) := by
    rw [hi_nat, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  rw [hi]
  exact (modifiedCubic_rev_eq hM j (i.val : ℝ)).symm

/-- Reversal-conjugation centrosymmetry $J \mathbf{A}_M J = \mathbf{A}_M$ for all $M \ge 7$. -/
theorem modifiedCubicCollocMatrix_centrosymmetric {M : ℕ} (hM : 7 ≤ M) :
    PaperLib.Matrix.reversal (M + 1) ℝ * modifiedCubicCollocMatrix M *
        PaperLib.Matrix.reversal (M + 1) ℝ =
      modifiedCubicCollocMatrix M :=
  (Matrix.isCentrosymmetric_iff_reversal_mul_reversal _).mp
    (modifiedCubicCollocMatrix_isCentrosymmetric hM)

/-- Skew-centrosymmetry $J \mathbf{B}_M J = -\mathbf{B}_M$ for all $M \ge 7$. -/
theorem modifiedCubicDerivMatrix_skewCentrosymmetric {M : ℕ} (hM : 7 ≤ M) :
    PaperLib.Matrix.reversal (M + 1) ℝ * modifiedCubicDerivMatrix M *
        PaperLib.Matrix.reversal (M + 1) ℝ =
      -modifiedCubicDerivMatrix M := by
  ext j i
  rw [PaperLib.Matrix.reversal_mul_mul_reversal, Matrix.submatrix_apply, Matrix.neg_apply,
    modifiedCubicDerivMatrix_apply, modifiedCubicDerivMatrix_apply]
  have hi_nat : i.rev.val = M - i.val := by have h1 := Fin.val_rev i; omega
  have hi : (i.rev.val : ℝ) = (M : ℝ) - (i.val : ℝ) := by
    rw [hi_nat, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  rw [hi]
  have hfun : modifiedCubic M 0 1 j = modifiedCubic M 0 1 j.rev ∘ HSub.hSub (M : ℝ) :=
    funext fun x ↦ (modifiedCubic_rev_eq hM j x).symm
  rw [hfun]
  have hd_rev : HasDerivAt (modifiedCubic M 0 1 j.rev)
      (deriv (modifiedCubic M 0 1 j.rev) ((M : ℝ) - (i.val : ℝ))) ((M : ℝ) - (i.val : ℝ)) :=
    ((contDiff_modifiedCubic 0 1 j.rev).differentiable (by decide) _).hasDerivAt
  have hd_sub : HasDerivAt (HSub.hSub (M : ℝ)) (-1) (i.val : ℝ) := by
    convert (hasDerivAt_const (i.val : ℝ) (M : ℝ)).sub (hasDerivAt_id (i.val : ℝ)) using 1
    · funext x; simp
    · norm_num
  have hcomp := hd_rev.comp (i.val : ℝ) hd_sub
  rw [hcomp.deriv]; ring

/-! ### 2. Cubic Polynomial Reproduction on $[a, a + M h]$ -/

private lemma cubic_poly_fourth_diff_zero (Q : ℝ[X]) (hQ : Q.natDegree ≤ 3) (x : ℝ) :
    Q.eval (x - 1) - 4 * Q.eval x + 6 * Q.eval (x + 1) - 4 * Q.eval (x + 2) +
      Q.eval (x + 3) = 0 := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  ring

private lemma modifiedCubic_recombine {M : ℕ} (hM : 7 ≤ M) (a h : ℝ) (c : ℤ → ℝ)
    (hL : c (-1) = 4 * c 0 - 6 * c 1 + 4 * c 2 - c 3)
    (hR : c ((M : ℤ) + 1) = 4 * c (M : ℤ) - 6 * c ((M : ℤ) - 1) +
      4 * c ((M : ℤ) - 2) - c ((M : ℤ) - 3)) (s : ℝ) :
    let d : Fin (M + 1) → ℝ := fun j ↦
      if j.val = 0 then c 0 - (5 / 8 : ℝ) * c 1 + (1 / 2 : ℝ) * c 2 - (1 / 8 : ℝ) * c 3
      else if j.val = 1 then c 1 + (4 / 37 : ℝ) * c 2 + (1 / 37 : ℝ) * c 3
      else if j.val = 2 then c 2 + (1 / 4 : ℝ) * c 3
      else if j.val = M - 2 then c ((M : ℤ) - 2) + (1 / 4 : ℝ) * c ((M : ℤ) - 3)
      else if j.val = M - 1 then
        c ((M : ℤ) - 1) + (4 / 37 : ℝ) * c ((M : ℤ) - 2) + (1 / 37 : ℝ) * c ((M : ℤ) - 3)
      else if j.val = M then
        c (M : ℤ) - (5 / 8 : ℝ) * c ((M : ℤ) - 1) + (1 / 2 : ℝ) * c ((M : ℤ) - 2) -
          (1 / 8 : ℝ) * c ((M : ℤ) - 3)
      else c (j.val : ℤ)
    ∑ j : Fin (M + 1), d j * modifiedCubic M a h j s =
      ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1), c k * cardinalCubic a h k s := by
  intro d
  have hRHS : ∑ k ∈ Finset.Icc (-1 : ℤ) ((M : ℤ) + 1), c k * cardinalCubic a h k s =
      (c (-1) * cardinalCubic a h (-1) s + c 0 * cardinalCubic a h 0 s +
        c 1 * cardinalCubic a h 1 s + c 2 * cardinalCubic a h 2 s +
        c 3 * cardinalCubic a h 3 s) +
      (∑ k ∈ Finset.Icc (4 : ℤ) ((M : ℤ) - 4), c k * cardinalCubic a h k s) +
      (c ((M : ℤ) - 3) * cardinalCubic a h ((M : ℤ) - 3) s +
        c ((M : ℤ) - 2) * cardinalCubic a h ((M : ℤ) - 2) s +
        c ((M : ℤ) - 1) * cardinalCubic a h ((M : ℤ) - 1) s +
        c (M : ℤ) * cardinalCubic a h (M : ℤ) s +
        c ((M : ℤ) + 1) * cardinalCubic a h ((M : ℤ) + 1) s) := by
    have hpart : Finset.Icc (-1 : ℤ) ((M : ℤ) + 1) =
        ({-1, 0, 1, 2, 3} : Finset ℤ) ∪ Finset.Icc (4 : ℤ) ((M : ℤ) - 4) ∪
          ({(M : ℤ) - 3, (M : ℤ) - 2, (M : ℤ) - 1, (M : ℤ), (M : ℤ) + 1} : Finset ℤ) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hpart, Finset.sum_union, Finset.sum_union]
    · simp only [Finset.sum_insert (by simp : (-1 : ℤ) ∉ ({0, 1, 2, 3} : Finset ℤ)),
        Finset.sum_insert (by simp : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
        Finset.sum_insert (by simp : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
        Finset.sum_insert (by simp : (2 : ℤ) ∉ ({3} : Finset ℤ)),
        Finset.sum_insert (by simp; omega :
          (M : ℤ) - 3 ∉ ({(M : ℤ) - 2, (M : ℤ) - 1, (M : ℤ), (M : ℤ) + 1} : Finset ℤ)),
        Finset.sum_insert (by simp; omega :
          (M : ℤ) - 2 ∉ ({(M : ℤ) - 1, (M : ℤ), (M : ℤ) + 1} : Finset ℤ)),
        Finset.sum_insert (by simp; omega :
          (M : ℤ) - 1 ∉ ({(M : ℤ), (M : ℤ) + 1} : Finset ℤ)),
        Finset.sum_insert (by simp :
          (M : ℤ) ∉ ({(M : ℤ) + 1} : Finset ℤ)),
        Finset.sum_singleton]
      ring
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc] at hk1 hk2; omega
  have hLHS : ∑ j : Fin (M + 1), d j * modifiedCubic M a h j s =
      (d ⟨0, by omega⟩ * modifiedCubic M a h ⟨0, by omega⟩ s +
        d ⟨1, by omega⟩ * modifiedCubic M a h ⟨1, by omega⟩ s +
        d ⟨2, by omega⟩ * modifiedCubic M a h ⟨2, by omega⟩ s +
        d ⟨3, by omega⟩ * modifiedCubic M a h ⟨3, by omega⟩ s) +
      (∑ k ∈ Finset.Icc (4 : ℤ) ((M : ℤ) - 4), c k * cardinalCubic a h k s) +
      (d ⟨M - 3, by omega⟩ * modifiedCubic M a h ⟨M - 3, by omega⟩ s +
        d ⟨M - 2, by omega⟩ * modifiedCubic M a h ⟨M - 2, by omega⟩ s +
        d ⟨M - 1, by omega⟩ * modifiedCubic M a h ⟨M - 1, by omega⟩ s +
        d ⟨M, by omega⟩ * modifiedCubic M a h ⟨M, by omega⟩ s) := by
    let S_L : Finset (Fin (M + 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    let S_R : Finset (Fin (M + 1)) :=
      {⟨M - 3, by omega⟩, ⟨M - 2, by omega⟩, ⟨M - 1, by omega⟩, ⟨M, by omega⟩}
    let S_I : Finset (Fin (M + 1)) := Finset.univ.filter fun j ↦ 4 ≤ j.val ∧ j.val ≤ M - 4
    have huniv : (Finset.univ : Finset (Fin (M + 1))) = S_L ∪ S_I ∪ S_R := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, S_L, S_I, S_R, true_iff, true_and, Fin.ext_iff]
      omega
    rw [huniv, Finset.sum_union, Finset.sum_union]
    · have hSL : ∑ j ∈ S_L, d j * modifiedCubic M a h j s =
          d ⟨0, by omega⟩ * modifiedCubic M a h ⟨0, by omega⟩ s +
            d ⟨1, by omega⟩ * modifiedCubic M a h ⟨1, by omega⟩ s +
            d ⟨2, by omega⟩ * modifiedCubic M a h ⟨2, by omega⟩ s +
            d ⟨3, by omega⟩ * modifiedCubic M a h ⟨3, by omega⟩ s := by
        simp only [S_L]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]),
          Finset.sum_insert (by simp [Fin.ext_iff]),
          Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
        ring
      have hSR : ∑ j ∈ S_R, d j * modifiedCubic M a h j s =
          d ⟨M - 3, by omega⟩ * modifiedCubic M a h ⟨M - 3, by omega⟩ s +
            d ⟨M - 2, by omega⟩ * modifiedCubic M a h ⟨M - 2, by omega⟩ s +
            d ⟨M - 1, by omega⟩ * modifiedCubic M a h ⟨M - 1, by omega⟩ s +
            d ⟨M, by omega⟩ * modifiedCubic M a h ⟨M, by omega⟩ s := by
        simp only [S_R]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_singleton]
        ring
      have hSI : ∑ j ∈ S_I, d j * modifiedCubic M a h j s =
          ∑ k ∈ Finset.Icc (4 : ℤ) ((M : ℤ) - 4), c k * cardinalCubic a h k s := by
        refine Finset.sum_bij (fun j _ ↦ (j.val : ℤ))
          (fun j hj ↦ by
            simp only [S_I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ Fin.ext (by exact_mod_cast h))
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
            refine ⟨⟨k.toNat, by omega⟩, ?_, by omega⟩
            simp only [S_I, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun j hj ↦ ?_)
        simp only [S_I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hd_j : d j = c (j.val : ℤ) := by
          dsimp [d]; simp [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, show j.val ≠ 2 by
              omega,
            show j.val ≠ M - 2 by omega, show j.val ≠ M - 1 by omega, show j.val ≠ M by omega]
        rw [hd_j, modifiedCubic_interior a h hj.1 hj.2]
      rw [hSL, hSR, hSI]
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [S_L, S_I, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff] at hj1 hj2; omega
    · rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [S_L, S_I, S_R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hj1 hj2; omega
  rw [hLHS, hRHS, hL, hR]
  have hd0 : d ⟨0, by omega⟩ =
      c 0 - (5 / 8 : ℝ) * c 1 + (1 / 2 : ℝ) * c 2 - (1 / 8 : ℝ) * c 3 := by simp [d]
  have hd1 : d ⟨1, by omega⟩ = c 1 + (4 / 37 : ℝ) * c 2 + (1 / 37 : ℝ) * c 3 := by simp [d]
  have hd2 : d ⟨2, by omega⟩ = c 2 + (1 / 4 : ℝ) * c 3 := by simp [d]
  have hd3 : d ⟨3, by omega⟩ = c 3 := by
    dsimp [d]
    simp [show (3 : ℕ) ≠ M - 2 by omega, show (3 : ℕ) ≠ M - 1 by omega, show (3 : ℕ) ≠ M by omega]
  have hdm3 : d ⟨M - 3, by omega⟩ = c ((M : ℤ) - 3) := by
    dsimp [d]
    simp [show M - 3 ≠ 0 by omega, show M - 3 ≠ 1 by omega, show M - 3 ≠ 2 by omega,
      show M - 3 ≠ M - 2 by omega, show M - 3 ≠ M - 1 by omega, show M - 3 ≠ M by omega,
      Nat.cast_sub (by omega : 3 ≤ M)]
  have hdm2 : d ⟨M - 2, by omega⟩ = c ((M : ℤ) - 2) + (1 / 4 : ℝ) * c ((M : ℤ) - 3) := by
    dsimp [d]; simp [show M - 2 ≠ 0 by omega, show M - 2 ≠ 1 by omega, show M - 2 ≠ 2 by omega]
  have hdm1 : d ⟨M - 1, by omega⟩ =
      c ((M : ℤ) - 1) + (4 / 37 : ℝ) * c ((M : ℤ) - 2) + (1 / 37 : ℝ) * c ((M : ℤ) - 3) := by
    dsimp [d]; simp [show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega, show M - 1 ≠ 2 by omega,
      show M - 1 ≠ M - 2 by omega]
  have hdm0 : d ⟨M, by omega⟩ =
      c (M : ℤ) - (5 / 8 : ℝ) * c ((M : ℤ) - 1) + (1 / 2 : ℝ) * c ((M : ℤ) - 2) -
        (1 / 8 : ℝ) * c ((M : ℤ) - 3) := by
    dsimp [d]; simp [show M ≠ 0 by omega, show M ≠ 1 by omega, show M ≠ 2 by omega,
      show M ≠ M - 2 by omega, show M ≠ M - 1 by omega]
  rw [hd0, hd1, hd2, hd3, hdm3, hdm2, hdm1, hdm0,
    modifiedCubic_zero a h rfl, modifiedCubic_one a h rfl,
    modifiedCubic_two a h rfl, modifiedCubic_three a h rfl,
    modifiedCubic_sub_three hM a h rfl, modifiedCubic_sub_two hM a h rfl,
    modifiedCubic_sub_one hM a h rfl, modifiedCubic_last hM a h rfl]
  ring

/-- **Cubic polynomial reproduction**: for every $M \ge 7$, $h > 0$, and polynomial
$P \in \mathbb{R}[X]$ with $\deg P \le 3$, there exist coefficients $d_0, \dots, d_M \in \mathbb{R}$
such that $\sum_{j = 0}^M d_j \tilde{C}_j(a, h, s) = P(s)$ identically on $[a, a + M h]$. -/
theorem exists_modifiedCubic_rep_of_natDegree_le_three {M : ℕ} (hM : 7 ≤ M) {a h : ℝ}
    (hh : 0 < h) (P : ℝ[X]) (hP : P.natDegree ≤ 3) :
    ∃ d : Fin (M + 1) → ℝ, ∀ s ∈ Set.Icc a (a + (M : ℝ) * h),
      ∑ j : Fin (M + 1), d j * modifiedCubic M a h j s = P.eval s := by
  obtain ⟨Q, hQ, hrep⟩ := exists_cardinalCubic_rep_of_natDegree_le_three (a := a) hh M P hP
  have hL : Q.eval ((-1 : ℤ) : ℝ) =
      4 * Q.eval ((0 : ℤ) : ℝ) - 6 * Q.eval ((1 : ℤ) : ℝ) +
        4 * Q.eval ((2 : ℤ) : ℝ) - Q.eval ((3 : ℤ) : ℝ) := by
    have h4 := cubic_poly_fourth_diff_zero Q hQ 0
    simp only [zero_sub, zero_add] at h4
    push_cast
    linarith [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, show (3 : ℝ) = (1 : ℝ) + 2 by norm_num]
  have hR : Q.eval (((M : ℤ) + 1 : ℤ) : ℝ) =
      4 * Q.eval ((M : ℤ) : ℝ) - 6 * Q.eval (((M : ℤ) - 1 : ℤ) : ℝ) +
        4 * Q.eval (((M : ℤ) - 2 : ℤ) : ℝ) - Q.eval (((M : ℤ) - 3 : ℤ) : ℝ) := by
    have h4 := cubic_poly_fourth_diff_zero Q hQ ((M : ℝ) - 2)
    push_cast
    have he1 : (M : ℝ) - 2 - 1 = (M : ℝ) - 3 := by ring
    have he2 : (M : ℝ) - 2 + 1 = (M : ℝ) - 1 := by ring
    have he3 : (M : ℝ) - 2 + 2 = (M : ℝ) := by ring
    have he4 : (M : ℝ) - 2 + 3 = (M : ℝ) + 1 := by ring
    rw [he1, he2, he3, he4] at h4
    linarith
  let c : ℤ → ℝ := fun k ↦ Q.eval (k : ℝ)
  refine ⟨fun j ↦
    if j.val = 0 then c 0 - (5 / 8 : ℝ) * c 1 + (1 / 2 : ℝ) * c 2 - (1 / 8 : ℝ) * c 3
    else if j.val = 1 then c 1 + (4 / 37 : ℝ) * c 2 + (1 / 37 : ℝ) * c 3
    else if j.val = 2 then c 2 + (1 / 4 : ℝ) * c 3
    else if j.val = M - 2 then c ((M : ℤ) - 2) + (1 / 4 : ℝ) * c ((M : ℤ) - 3)
    else if j.val = M - 1 then
      c ((M : ℤ) - 1) + (4 / 37 : ℝ) * c ((M : ℤ) - 2) + (1 / 37 : ℝ) * c ((M : ℤ) - 3)
    else if j.val = M then
      c (M : ℤ) - (5 / 8 : ℝ) * c ((M : ℤ) - 1) + (1 / 2 : ℝ) * c ((M : ℤ) - 2) -
        (1 / 8 : ℝ) * c ((M : ℤ) - 3)
    else c (j.val : ℤ), fun s hs ↦ ?_⟩
  rw [modifiedCubic_recombine hM a h c hL hR s, hrep s hs]

end BSpline
