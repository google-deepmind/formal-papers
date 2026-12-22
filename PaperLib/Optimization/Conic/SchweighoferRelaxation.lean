module

public import PaperLib.Optimization.Conic.RealZeroPolynomial
public import PaperLib.Optimization.Conic.SchweighoferLForm
public import PaperLib.Optimization.Conic.Spectrahedron

import PaperLib.Optimization.Conic.RealZeroStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Schweighofer's Spectrahedral Relaxation of Rigidly Convex Sets

This module constructs Schweighofer's spectrahedral relaxation associated with a multivariate real
polynomial and proves the inclusion of the rigidly convex set for every real-zero polynomial in
finitely many variables over standard Lean axioms:

1. **Degree-one mold matrix, Schweighofer pencil, and spectrahedron**: symmetric matrices
   `MvPolynomial.degreeOneMoldMatrix`, `MvPolynomial.schweighoferConstMatrix`,
   `MvPolynomial.schweighoferCoordMatrix`, affine matrix pencil `MvPolynomial.schweighoferPencil`,
   spectrahedron `MvPolynomial.schweighoferSpectrahedron`, and quadratic-form representation
   `MvPolynomial.dotProduct_schweighoferPencil_mulVec`.
2. **Schweighofer's spectrahedral relaxation theorem
   (`MvPolynomial.IsRealZero.rigidlyConvexSet_subset_schweighoferSpectrahedron`)**: for every
   real-zero polynomial `p : MvPolynomial σ ℝ` in finitely many variables `[Fintype σ]`, its closed
   rigidly convex set `p.rigidlyConvexSet` is contained in `schweighoferSpectrahedron p`, proved via
   two-variable pullback reduction, bivariate half-plane stability along nonvanishing rays, and the
   univariate Pick--Markov second-moment inequality, together with exactness on `1 + X i`.

## Main declarations

* `MvPolynomial.degreeOneMoldMatrix`, `MvPolynomial.schweighoferConstMatrix`,
  `MvPolynomial.schweighoferCoordMatrix`, `MvPolynomial.schweighoferPencil`,
  `MvPolynomial.schweighoferSpectrahedron`, `MvPolynomial.dotProduct_schweighoferPencil_mulVec`.
* `MvPolynomial.IsRealZero.rigidlyConvexSet_subset_schweighoferSpectrahedron`,
  `MvPolynomial.IsRealZero.zero_mem_schweighoferSpectrahedron`,
  `MvPolynomial.IsRealZero.posSemidef_schweighoferConstMatrix`,
  `MvPolynomial.schweighoferSpectrahedron_one_add_X`,
  `MvPolynomial.schweighoferSpectrahedron_one_add_X_eq_rigidlyConvexSet`.

## References

* Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining spectrahedral
  relaxations of Eulerian rigidly convex sets*, arXiv:2507.18434 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace MvPolynomial

/-! ### 1. Mold Matrix, Schweighofer Pencil, and Spectrahedron -/

section MoldAndSpectrahedron

variable {σ : Type*}

/-- The degree-one mold matrix on `Option σ × Option σ` with entries
`(r, s) ↦ Option.elim' 1 X r * Option.elim' 1 X s` (`none` represents `1`, `some i` represents
`X i`). -/
noncomputable def degreeOneMoldMatrix (σ : Type*) :
    Matrix (Option σ) (Option σ) (MvPolynomial σ ℝ) :=
  Matrix.of fun r s ↦ Option.elim' 1 X r * Option.elim' 1 X s

/-- Definitional formula for `MvPolynomial.degreeOneMoldMatrix`. -/
theorem degreeOneMoldMatrix_def (σ : Type*) :
    degreeOneMoldMatrix σ = Matrix.of fun r s ↦ Option.elim' 1 X r * Option.elim' 1 X s := by rfl

/-- Entry `(r, s)` of `MvPolynomial.degreeOneMoldMatrix σ`. -/
@[simp, grind =]
theorem degreeOneMoldMatrix_apply (r s : Option σ) :
    degreeOneMoldMatrix σ r s = Option.elim' 1 X r * Option.elim' 1 X s := by rfl

/-- `MvPolynomial.degreeOneMoldMatrix σ` is symmetric. -/
theorem isSymm_degreeOneMoldMatrix (σ : Type*) : (degreeOneMoldMatrix σ).IsSymm := by
  ext r s; simp [mul_comm]

/-- Constant matrix `B^{(0)}` of Schweighofer's linear matrix pencil for `p : MvPolynomial σ ℝ`,
with `(r, s)` entry `schweighoferLForm p (degreeOneMoldMatrix σ r s)`. -/
noncomputable def schweighoferConstMatrix (p : MvPolynomial σ ℝ) :
    Matrix (Option σ) (Option σ) ℝ :=
  Matrix.of fun r s ↦ schweighoferLForm p (degreeOneMoldMatrix σ r s)

/-- Definitional formula for `MvPolynomial.schweighoferConstMatrix`. -/
theorem schweighoferConstMatrix_def (p : MvPolynomial σ ℝ) :
    schweighoferConstMatrix p =
      Matrix.of fun r s ↦ schweighoferLForm p (degreeOneMoldMatrix σ r s) := by rfl

/-- Entry `(r, s)` of `MvPolynomial.schweighoferConstMatrix p`. -/
@[simp, grind =]
theorem schweighoferConstMatrix_apply (p : MvPolynomial σ ℝ) (r s : Option σ) :
    schweighoferConstMatrix p r s = schweighoferLForm p (degreeOneMoldMatrix σ r s) := by rfl

/-- `MvPolynomial.schweighoferConstMatrix p` is symmetric. -/
theorem isSymm_schweighoferConstMatrix (p : MvPolynomial σ ℝ) :
    (schweighoferConstMatrix p).IsSymm := by ext r s; simp [mul_comm]

/-- Scaling `p` by a nonzero constant preserves `schweighoferConstMatrix`. -/
theorem schweighoferConstMatrix_C_mul {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial σ ℝ) :
    schweighoferConstMatrix (C c * p) = schweighoferConstMatrix p := by
  ext r s; simp [schweighoferLForm_C_mul hc]

/-- Coordinate matrix `B^{(i)}` (`i : σ`) of Schweighofer's linear matrix pencil for `p`, with
`(r, s)` entry `schweighoferLForm p (X i * degreeOneMoldMatrix σ r s)`. -/
noncomputable def schweighoferCoordMatrix (p : MvPolynomial σ ℝ) (i : σ) :
    Matrix (Option σ) (Option σ) ℝ :=
  Matrix.of fun r s ↦ schweighoferLForm p (X i * degreeOneMoldMatrix σ r s)

/-- Definitional formula for `MvPolynomial.schweighoferCoordMatrix`. -/
theorem schweighoferCoordMatrix_def (p : MvPolynomial σ ℝ) (i : σ) :
    schweighoferCoordMatrix p i =
      Matrix.of fun r s ↦ schweighoferLForm p (X i * degreeOneMoldMatrix σ r s) := by rfl

/-- Entry `(r, s)` of `MvPolynomial.schweighoferCoordMatrix p i`. -/
@[simp, grind =]
theorem schweighoferCoordMatrix_apply (p : MvPolynomial σ ℝ) (i : σ) (r s : Option σ) :
    schweighoferCoordMatrix p i r s = schweighoferLForm p (X i * degreeOneMoldMatrix σ r s) := by
  rfl

/-- Every coordinate matrix `MvPolynomial.schweighoferCoordMatrix p i` is symmetric. -/
theorem isSymm_schweighoferCoordMatrix (p : MvPolynomial σ ℝ) (i : σ) :
    (schweighoferCoordMatrix p i).IsSymm := by ext r s; simp [mul_comm (Option.elim' 1 X r)]

/-- Scaling `p` by a nonzero constant preserves `schweighoferCoordMatrix`. -/
theorem schweighoferCoordMatrix_C_mul {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial σ ℝ) (i : σ) :
    schweighoferCoordMatrix (C c * p) i = schweighoferCoordMatrix p i := by
  ext r s; simp [schweighoferLForm_C_mul hc]

section FiniteVars

variable [Fintype σ]

/-- Schweighofer's affine linear matrix pencil
`B(a) = B^{(0)} + ∑ i : σ, a i • B^{(i)}` on `Option σ × Option σ`. -/
noncomputable def schweighoferPencil (p : MvPolynomial σ ℝ) (a : σ → ℝ) :
    Matrix (Option σ) (Option σ) ℝ :=
  Matrix.lmiEval (schweighoferConstMatrix p) (schweighoferCoordMatrix p) a

/-- Definitional formula for `MvPolynomial.schweighoferPencil`. -/
theorem schweighoferPencil_def (p : MvPolynomial σ ℝ) (a : σ → ℝ) :
    schweighoferPencil p a =
      Matrix.lmiEval (schweighoferConstMatrix p) (schweighoferCoordMatrix p) a := by rfl

/-- Evaluating `schweighoferPencil p` at `0` recovers `schweighoferConstMatrix p`. -/
@[simp]
theorem schweighoferPencil_zero (p : MvPolynomial σ ℝ) :
    schweighoferPencil p 0 = schweighoferConstMatrix p := by simp [schweighoferPencil_def]

/-- `MvPolynomial.schweighoferPencil p a` is symmetric for every `a : σ → ℝ`. -/
theorem isSymm_schweighoferPencil (p : MvPolynomial σ ℝ) (a : σ → ℝ) :
    (schweighoferPencil p a).IsSymm :=
  Matrix.isSymm_lmiEval (isSymm_schweighoferConstMatrix p) (isSymm_schweighoferCoordMatrix p) a

/-- Scaling `p` by a nonzero constant preserves `schweighoferPencil`. -/
theorem schweighoferPencil_C_mul {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial σ ℝ) (a : σ → ℝ) :
    schweighoferPencil (C c * p) a = schweighoferPencil p a := by
  rw [schweighoferPencil_def, schweighoferPencil_def, schweighoferConstMatrix_C_mul hc,
    show schweighoferCoordMatrix (C c * p) = schweighoferCoordMatrix p from
      _root_.funext (schweighoferCoordMatrix_C_mul hc p)]

/-- **Quadratic-form identity for Schweighofer's pencil**: for any `a : σ → ℝ` and
`v : Option σ → ℝ`, `dotProduct v ((schweighoferPencil p a).mulVec v)` equals
`schweighoferLForm p ((1 + ∑ i, C (a i) * X i) * (C (v none) + ∑ i, C (v (some i)) * X i) ^ 2)`. -/
theorem dotProduct_schweighoferPencil_mulVec (p : MvPolynomial σ ℝ) (a : σ → ℝ)
    (v : Option σ → ℝ) :
    dotProduct v ((schweighoferPencil p a).mulVec v) =
      schweighoferLForm p
        ((1 + ∑ i : σ, C (a i) * X i) *
          (C (v none) + ∑ i : σ, C (v (some i)) * X i) ^ 2) := by
  have hv_lin : (C (v none) + ∑ i : σ, C (v (some i)) * X i : MvPolynomial σ ℝ) =
      ∑ r : Option σ, C (v r) * Option.elim' 1 X r := by
    rw [Fintype.sum_option, Option.elim'_none, mul_one]; rfl
  have hv_sq : (∑ r : Option σ, C (v r) * Option.elim' 1 X r : MvPolynomial σ ℝ) ^ 2 =
      ∑ r : Option σ, ∑ s : Option σ, C (v r * v s) * degreeOneMoldMatrix σ r s := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [C_mul, degreeOneMoldMatrix_apply]; ring
  rw [hv_lin, hv_sq, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [map_sum]; simp_rw [map_sum]
  rw [dotProduct]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec_apply, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.row_apply, schweighoferPencil_def, Matrix.lmiEval_apply, schweighoferConstMatrix_apply]
  have hpoly : (1 + ∑ i : σ, C (a i) * X i) * (C (v r * v s) * degreeOneMoldMatrix σ r s) =
      (v r * v s) • degreeOneMoldMatrix σ r s +
        ∑ i : σ, (a i * (v r * v s)) • (X i * degreeOneMoldMatrix σ r s) := by
    rw [add_mul, one_mul, Finset.sum_mul, C_eq_smul_one, smul_mul_assoc, one_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [C_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]; congr 1; ring
  rw [hpoly, map_add, map_sum]; simp only [map_smul, smul_eq_mul, schweighoferCoordMatrix_apply]
  rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]; congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Schweighofer's spectrahedron `{a : σ → ℝ | (schweighoferPencil p a).PosSemidef}` associated
with `p : MvPolynomial σ ℝ`. -/
noncomputable def schweighoferSpectrahedron (p : MvPolynomial σ ℝ) : Set (σ → ℝ) :=
  Matrix.spectrahedron (schweighoferConstMatrix p) (schweighoferCoordMatrix p)

/-- Definitional equality for `MvPolynomial.schweighoferSpectrahedron`. -/
theorem schweighoferSpectrahedron_def (p : MvPolynomial σ ℝ) :
    schweighoferSpectrahedron p =
      Matrix.spectrahedron (schweighoferConstMatrix p) (schweighoferCoordMatrix p) := by rfl

/-- Membership in `MvPolynomial.schweighoferSpectrahedron p` means `(schweighoferPencil p a)` is
positive semidefinite. -/
@[simp, grind =]
theorem mem_schweighoferSpectrahedron_iff {p : MvPolynomial σ ℝ} {a : σ → ℝ} :
    a ∈ schweighoferSpectrahedron p ↔ (schweighoferPencil p a).PosSemidef := by rfl

/-- `MvPolynomial.schweighoferSpectrahedron p` is closed in `σ → ℝ`. -/
theorem isClosed_schweighoferSpectrahedron (p : MvPolynomial σ ℝ) :
    IsClosed (schweighoferSpectrahedron p) :=
  Matrix.isClosed_spectrahedron _ _

/-- `MvPolynomial.schweighoferSpectrahedron p` is convex in `σ → ℝ`. -/
theorem convex_schweighoferSpectrahedron (p : MvPolynomial σ ℝ) :
    Convex ℝ (schweighoferSpectrahedron p) :=
  Matrix.convex_spectrahedron _ _

/-- Scaling `p` by a nonzero constant preserves `schweighoferSpectrahedron`. -/
theorem schweighoferSpectrahedron_C_mul {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial σ ℝ) :
    schweighoferSpectrahedron (C c * p) = schweighoferSpectrahedron p := by
  ext a; simp [schweighoferPencil_C_mul hc]

end FiniteVars

end MoldAndSpectrahedron

/-! ### 2. Schweighofer's Spectrahedral Relaxation Theorem -/

section RelaxationTheorem

private noncomputable def pickMarkovMoment (g₀ g₁ : Polynomial ℝ) : ℝ :=
  let m := g₀.natDegree
  let r0 := fun k ↦ if k ≤ m then g₀.coeff (m - k) else 0
  let r1 := fun k ↦ if k + 1 ≤ m then g₁.coeff (m - 1 - k) else 0
  r1 2 - r1 1 * r0 1 - r1 0 * r0 2 + r1 0 * r0 1 ^ 2

private lemma pickMarkovMoment_add (g₀ g₁ g₂ : Polynomial ℝ) :
    pickMarkovMoment g₀ (g₁ + g₂) = pickMarkovMoment g₀ g₁ + pickMarkovMoment g₀ g₂ := by
  simp only [pickMarkovMoment, Polynomial.coeff_add]; split_ifs <;> ring

private lemma pickMarkovMoment_smul (g₀ : Polynomial ℝ) (c : ℝ) (g₁ : Polynomial ℝ) :
    pickMarkovMoment g₀ (Polynomial.C c * g₁) = c * pickMarkovMoment g₀ g₁ := by
  dsimp [pickMarkovMoment]; split_ifs <;> simp [Polynomial.coeff_C_mul] <;> ring

private lemma pickMarkovMoment_sum {ι : Type*} (s : Finset ι) (g₀ : Polynomial ℝ)
    (f : ι → Polynomial ℝ) :
    pickMarkovMoment g₀ (∑ i ∈ s, f i) = ∑ i ∈ s, pickMarkovMoment g₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pickMarkovMoment]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pickMarkovMoment_add, ih]

private lemma coeff_X_sub_C_mul_gen (lam : ℝ) (p : Polynomial ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C lam) * p).coeff k =
      (if k = 0 then 0 else p.coeff (k - 1)) - lam * p.coeff k := by
  rcases k with _ | k <;> simp [Polynomial.coeff_X_sub_C_mul]

private lemma pickMarkovMoment_eq_of_deg {g₀ g₁ : Polynomial ℝ} {m : ℕ} (hm : g₀.natDegree = m)
    (h1 : 1 ≤ m) :
    pickMarkovMoment g₀ g₁ =
      (if 3 ≤ m then g₁.coeff (m - 3) else 0) -
        (if 2 ≤ m then g₁.coeff (m - 2) else 0) * g₀.coeff (m - 1) -
        g₁.coeff (m - 1) * (if 2 ≤ m then g₀.coeff (m - 2) else 0) +
        g₁.coeff (m - 1) * g₀.coeff (m - 1) ^ 2 := by
  dsimp [pickMarkovMoment]; rw [hm]
  rw [ite_eq_left h1, ite_eq_left (by omega : 0 + 1 ≤ m),
    show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega]

private lemma pickMarkovMoment_mul_linear_of_monic (g₀ g₁ : Polynomial ℝ) (hmon : g₀.Monic)
    (hdeg : g₁ = 0 ∨ g₁.natDegree < g₀.natDegree) (lam : ℝ) :
    pickMarkovMoment ((Polynomial.X - Polynomial.C lam) * g₀)
      ((Polynomial.X - Polynomial.C lam) * g₁) = pickMarkovMoment g₀ g₁ := by
  set m := g₀.natDegree
  have hm_eq : g₀.natDegree = m := rfl
  have hdeg_mul : ((Polynomial.X - Polynomial.C lam) * g₀).natDegree = m + 1 := by
    rw [(Polynomial.monic_X_sub_C lam).natDegree_mul' hmon.ne_zero, Polynomial.natDegree_X_sub_C,
      add_comm]
  have hg1_m : g₁.coeff m = 0 := by
    rcases hdeg with rfl | hlt
    · simp
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hlead : g₀.coeff m = 1 := hmon.coeff_natDegree
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · have hg1_0 : g₁ = 0 := by rcases hdeg with rfl | hlt <;> [rfl; omega]
    simp [pickMarkovMoment, hdeg_mul, hm0, hg1_0]
  · rw [pickMarkovMoment_eq_of_deg hdeg_mul (by omega : 1 ≤ m + 1),
      pickMarkovMoment_eq_of_deg hm_eq hm1]
    have h01 : ((Polynomial.X - Polynomial.C lam) * g₀).coeff m = g₀.coeff (m - 1) - lam := by
      rw [coeff_X_sub_C_mul_gen, ite_eq_right hm1.ne', hlead, mul_one]
    have h10 : ((Polynomial.X - Polynomial.C lam) * g₁).coeff m = g₁.coeff (m - 1) := by
      rw [coeff_X_sub_C_mul_gen, ite_eq_right hm1.ne', hg1_m, mul_zero, sub_zero]
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
      show m + 1 - 3 = m - 2 by omega, h01, h10]
    by_cases hm2 : 2 ≤ m
    · have h02 : ((Polynomial.X - Polynomial.C lam) * g₀).coeff (m - 1) =
          g₀.coeff (m - 2) - lam * g₀.coeff (m - 1) := by
        rw [coeff_X_sub_C_mul_gen, ite_eq_right (by omega : m - 1 ≠ 0),
          show m - 1 - 1 = m - 2 by omega]
      have h11 : ((Polynomial.X - Polynomial.C lam) * g₁).coeff (m - 1) =
          g₁.coeff (m - 2) - lam * g₁.coeff (m - 1) := by
        rw [coeff_X_sub_C_mul_gen, ite_eq_right (by omega : m - 1 ≠ 0),
          show m - 1 - 1 = m - 2 by omega]
      simp_rw [ite_eq_left (by omega : 2 ≤ m + 1), ite_eq_left hm2]
      rw [h02, h11]
      by_cases hm3 : 3 ≤ m
      · have h12 : ((Polynomial.X - Polynomial.C lam) * g₁).coeff (m - 2) =
            g₁.coeff (m - 3) - lam * g₁.coeff (m - 2) := by
          rw [coeff_X_sub_C_mul_gen, ite_eq_right (by omega : m - 2 ≠ 0),
            show m - 2 - 1 = m - 3 by omega]
        simp_rw [ite_eq_left (by omega : 3 ≤ m + 1), ite_eq_left hm3]
        rw [h12]; ring
      · have h12 : ((Polynomial.X - Polynomial.C lam) * g₁).coeff (m - 2) =
            -(lam * g₁.coeff (m - 2)) := by
          rw [coeff_X_sub_C_mul_gen, ite_eq_left (by omega : m - 2 = 0), zero_sub]
        simp_rw [ite_eq_left (by omega : 3 ≤ m + 1), ite_eq_right hm3]
        rw [h12]; ring
    · have h02 : ((Polynomial.X - Polynomial.C lam) * g₀).coeff (m - 1) =
          -(lam * g₀.coeff (m - 1)) := by
        rw [coeff_X_sub_C_mul_gen, ite_eq_left (by omega : m - 1 = 0), zero_sub]
      have h11 : ((Polynomial.X - Polynomial.C lam) * g₁).coeff (m - 1) =
          -(lam * g₁.coeff (m - 1)) := by
        rw [coeff_X_sub_C_mul_gen, ite_eq_left (by omega : m - 1 = 0), zero_sub]
      simp_rw [ite_eq_left (by omega : 2 ≤ m + 1), ite_eq_right (by omega : ¬ 3 ≤ m + 1),
        ite_eq_right hm2, ite_eq_right (by omega : ¬ 3 ≤ m)]
      rw [h02, h11]; ring

private lemma pickMarkovMoment_X_sub_C_mul_self (lam : ℝ) (h : Polynomial ℝ) (hh : h.Monic) :
    pickMarkovMoment ((Polynomial.X - Polynomial.C lam) * h) h = lam ^ 2 := by
  set n := h.natDegree
  have hdeg_mul : ((Polynomial.X - Polynomial.C lam) * h).natDegree = n + 1 := by
    rw [(Polynomial.monic_X_sub_C lam).natDegree_mul' hh.ne_zero, Polynomial.natDegree_X_sub_C,
      add_comm]
  have hlead : h.coeff n = 1 := hh.coeff_natDegree
  rw [pickMarkovMoment_eq_of_deg hdeg_mul (by omega : 1 ≤ n + 1),
    show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega]
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · have h01 : ((Polynomial.X - Polynomial.C lam) * h).coeff 0 = -lam := by
      rw [coeff_X_sub_C_mul_gen, ite_eq_left rfl, ← hn0, hlead, zero_sub, mul_one]
    rw [hn0] at hlead ⊢
    simp [hlead, h01]
  · have h01 : ((Polynomial.X - Polynomial.C lam) * h).coeff n = h.coeff (n - 1) - lam := by
      rw [coeff_X_sub_C_mul_gen, ite_eq_right hn1.ne', hlead, mul_one]
    simp_rw [ite_eq_left (by omega : 2 ≤ n + 1)]
    rw [h01]
    by_cases hn2 : 2 ≤ n
    · have h02 : ((Polynomial.X - Polynomial.C lam) * h).coeff (n - 1) =
          h.coeff (n - 2) - lam * h.coeff (n - 1) := by
        rw [coeff_X_sub_C_mul_gen, ite_eq_right (by omega : n - 1 ≠ 0),
          show n - 1 - 1 = n - 2 by omega]
      simp_rw [ite_eq_left (by omega : 3 ≤ n + 1)]
      rw [h02, hlead]; ring
    · have h02 : ((Polynomial.X - Polynomial.C lam) * h).coeff (n - 1) =
          -(lam * h.coeff (n - 1)) := by
        rw [coeff_X_sub_C_mul_gen, ite_eq_left (by omega : n - 1 = 0), zero_sub]
      simp_rw [ite_eq_right (by omega : ¬ 3 ≤ n + 1)]
      rw [show n - 1 = 0 by omega, show (0 : ℕ) = n - 1 by omega, hlead, h02]; ring

private lemma complex_exp_mul_I_im_pos {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_add]
  exact mul_pos hε (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)

private lemma im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma multiset_sum_nonpos {s : Multiset ℝ} (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private lemma tendsto_ray_complex (lam : ℝ) (z : ℂ) :
    Tendsto (fun ε : ℝ ↦ (lam : ℂ) + (ε : ℂ) * z) (𝓝[>] (0 : ℝ)) (𝓝 (lam : ℂ)) := by
  have h := (tendsto_const_nhds (x := (lam : ℂ)) (f := 𝓝[>] (0 : ℝ))).add
    (((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).mul (tendsto_const_nhds (x := z)))
  simpa using h

private lemma pickMarkovMoment_nonneg :
    ∀ (m : ℕ) (g₀ g₁ : Polynomial ℝ), g₀.Monic → g₀.natDegree = m →
      (g₁ = 0 ∨ g₁.natDegree < m) →
      (∀ z : ℂ, z ∈ (g₀.map (algebraMap ℝ ℂ)).roots → z.im = 0) →
      (∀ u₀ : ℂ, 0 < u₀.im →
        ((g₁.map (algebraMap ℝ ℂ)).eval u₀ / (g₀.map (algebraMap ℝ ℂ)).eval u₀).im ≤ 0) →
      0 ≤ pickMarkovMoment g₀ g₁
  | m, g₀, g₁, hg0_mon, hg0_deg, hg1_deg, hroots_real, him => by
    classical
    by_cases hg1_zero : g₁ = 0
    · subst hg1_zero; simp [pickMarkovMoment]
    have hm_pos : 0 < m := by rcases hg1_deg with rfl | hlt <;> [exact absurd rfl hg1_zero; omega]
    let f₀ : Polynomial ℂ := g₀.map (algebraMap ℝ ℂ)
    let f₁ : Polynomial ℂ := g₁.map (algebraMap ℝ ℂ)
    have hf0_mon : f₀.Monic := hg0_mon.map (algebraMap ℝ ℂ)
    have hf0_ne : f₀ ≠ 0 := hf0_mon.ne_zero
    by_cases hcommon : ∃ lam : ℝ, g₀.IsRoot lam ∧ g₁.IsRoot lam
    · obtain ⟨lam, hlam0, hlam1⟩ := hcommon
      let q₀ : Polynomial ℝ := g₀ /ₘ (Polynomial.X - Polynomial.C lam)
      let q₁ : Polynomial ℝ := g₁ /ₘ (Polynomial.X - Polynomial.C lam)
      have hq0_eq : (Polynomial.X - Polynomial.C lam) * q₀ = g₀ :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hlam0
      have hq1_eq : (Polynomial.X - Polynomial.C lam) * q₁ = g₁ :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hlam1
      have hq0_mon : q₀.Monic :=
        (Polynomial.monic_X_sub_C lam).of_mul_monic_left (hq0_eq ▸ hg0_mon)
      have hq0_deg : q₀.natDegree = m - 1 := by
        have hdm := (Polynomial.monic_X_sub_C lam).natDegree_mul' hq0_mon.ne_zero
        rw [hq0_eq, hg0_deg, Polynomial.natDegree_X_sub_C] at hdm; omega
      have hq1_deg : q₁ = 0 ∨ q₁.natDegree < q₀.natDegree := by
        by_cases hq1_0 : q₁ = 0
        · exact Or.inl hq1_0
        · right; have hdm := (Polynomial.monic_X_sub_C lam).natDegree_mul' hq1_0
          rw [hq1_eq, Polynomial.natDegree_X_sub_C] at hdm
          rcases hg1_deg with h0 | hlt <;> [exact absurd h0 hg1_zero; omega]
      have hq0_roots : ∀ z : ℂ, z ∈ (q₀.map (algebraMap ℝ ℂ)).roots → z.im = 0 := fun z hz ↦ by
        apply hroots_real
        rw [Polynomial.mem_roots hf0_ne, Polynomial.IsRoot]
        change f₀.eval z = 0
        rw [show f₀ = (Polynomial.X - Polynomial.C lam).map (algebraMap ℝ ℂ) *
            q₀.map (algebraMap ℝ ℂ) by rw [← Polynomial.map_mul, hq0_eq], Polynomial.eval_mul,
          (Polynomial.mem_roots (hq0_mon.map (algebraMap ℝ ℂ)).ne_zero).mp hz, mul_zero]
      have hq_im : ∀ u₀ : ℂ, 0 < u₀.im →
          ((q₁.map (algebraMap ℝ ℂ)).eval u₀ /
            (q₀.map (algebraMap ℝ ℂ)).eval u₀).im ≤ 0 := fun u₀ hu₀ ↦ by
        have hlin_ne : u₀ - (lam : ℂ) ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; simp at this; linarith
        have hdiv_eq : (q₁.map (algebraMap ℝ ℂ)).eval u₀ / (q₀.map (algebraMap ℝ ℂ)).eval u₀ =
            f₁.eval u₀ / f₀.eval u₀ := by
          dsimp [f₀, f₁]
          rw [← hq1_eq, ← hq0_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul,
            Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            show (algebraMap ℝ ℂ) lam = (lam : ℂ) from rfl, mul_div_mul_left _ _ hlin_ne]
        rw [hdiv_eq]; exact him u₀ hu₀
      have hih := pickMarkovMoment_nonneg (m - 1) q₀ q₁ hq0_mon hq0_deg
        (hq0_deg.symm ▸ hq1_deg) hq0_roots hq_im
      rwa [← hq0_eq, ← hq1_eq, pickMarkovMoment_mul_linear_of_monic q₀ q₁ hq0_mon hq1_deg lam]
    · push Not at hcommon
      have hg0_splits : g₀.Splits :=
        (IsAlgClosed.splits f₀).of_splits_map_of_injective (algebraMap ℝ ℂ).injective
          fun a ha ↦ ⟨a.re, Complex.ext rfl (hroots_real a ha).symm⟩
      have hf0_nodup : f₀.roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]; intro ζ
        by_cases hζ_mem : ζ ∈ f₀.roots
        · set lam : ℝ := ζ.re
          have hζ_eq : ζ = (lam : ℂ) := Complex.ext rfl (by simp [lam, hroots_real ζ hζ_mem])
          have hlam0 : g₀.IsRoot lam := by
            have hmem := Polynomial.isRoot_of_mem_roots (hζ_eq ▸ hζ_mem)
            change (g₀.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ lam) = 0 at hmem
            rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hmem
            exact Complex.ofReal_eq_zero.mp hmem
          have hmult_eq : f₀.rootMultiplicity (lam : ℂ) = g₀.rootMultiplicity lam := by
            rw [← Polynomial.count_roots, ← Polynomial.count_roots,
              show f₀.roots = Multiset.map (algebraMap ℝ ℂ) g₀.roots from
                hg0_splits.roots_map (algebraMap ℝ ℂ),
              show (lam : ℂ) = (algebraMap ℝ ℂ) lam from rfl,
              Multiset.count_map_eq_count' _ _ (algebraMap ℝ ℂ).injective]
          rw [hζ_eq, Polynomial.count_roots]; by_contra hgt; push Not at hgt
          set r : ℕ := g₀.rootMultiplicity lam
          have hr2 : 2 ≤ r := by omega
          obtain ⟨Q_real, hQ_eq_real, hQ_ndvd⟩ :=
            Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g₀ hg0_mon.ne_zero lam
          let Q : Polynomial ℂ := Q_real.map (algebraMap ℝ ℂ)
          have hQ_eq : f₀ = (Polynomial.X - Polynomial.C (lam : ℂ)) ^ r * Q := by
            dsimp [f₀, Q]; rw [hQ_eq_real, Polynomial.map_mul, Polynomial.map_pow,
              Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
          have hQ_real_ne0 : Q_real.eval lam ≠ 0 :=
            fun hQ0 ↦ hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr hQ0)
          have hQ_ne0 : Q.eval (lam : ℂ) ≠ 0 := by
            dsimp [Q]
            rw [show (lam : ℂ) = algebraMap ℝ ℂ lam from rfl, Polynomial.eval_map,
              Polynomial.eval₂_hom]
            exact Complex.ofReal_ne_zero.mpr hQ_real_ne0
          let c₀ : ℝ := g₁.eval lam / Q_real.eval lam
          have hc0_ne : c₀ ≠ 0 := div_ne_zero (hcommon lam hlam0) hQ_real_ne0
          have him_le : ∀ (θ : ℝ), 0 < θ → θ < Real.pi →
              ((c₀ : ℂ) * Complex.exp (-((r : ℂ) * (θ : ℂ) * Complex.I))).im ≤ 0 := by
            intro θ hθ0 hθpi
            let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
            have hu_lim := tendsto_ray_complex lam z
            have hc0_eq : f₁.eval (lam : ℂ) / Q.eval (lam : ℂ) = (c₀ : ℂ) := by
              dsimp [f₁, Q, c₀]
              rw [Polynomial.eval_map, Polynomial.eval_map,
                show (lam : ℂ) = algebraMap ℝ ℂ lam from rfl,
                Polynomial.eval₂_hom, Polynomial.eval₂_hom, Complex.ofReal_div]; rfl
            have hdiv_lim : Tendsto
                (fun ε : ℝ ↦ f₁.eval ((lam : ℂ) + (ε : ℂ) * z) /
                  Q.eval ((lam : ℂ) + (ε : ℂ) * z)) (𝓝[>] (0 : ℝ)) (𝓝 (c₀ : ℂ)) := by
              rw [← hc0_eq]
              exact ((f₁.continuous.tendsto (lam : ℂ)).comp hu_lim).div
                ((Q.continuous.tendsto (lam : ℂ)).comp hu_lim) hQ_ne0
            have hev : (fun ε : ℝ ↦ (ε : ℂ) ^ r *
                (f₁.eval ((lam : ℂ) + (ε : ℂ) * z) / f₀.eval ((lam : ℂ) + (ε : ℂ) * z))) =ᶠ[
                  𝓝[>] (0 : ℝ)]
                fun ε : ℝ ↦ (f₁.eval ((lam : ℂ) + (ε : ℂ) * z) /
                  Q.eval ((lam : ℂ) + (ε : ℂ) * z)) *
                  Complex.exp (-((r : ℂ) * (θ : ℂ) * Complex.I)) := by
              filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
              have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
              have hf0_val : f₀.eval ((lam : ℂ) + (ε : ℂ) * z) =
                  (ε : ℂ) ^ r * Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) *
                    Q.eval ((lam : ℂ) + (ε : ℂ) * z) := by
                conv_lhs => rw [hQ_eq]
                simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left, mul_pow, z]
                rw [← Complex.exp_natCast_mul]; congr 2
                rw [mul_assoc, mul_comm (r : ℂ), mul_assoc]
              rw [hf0_val, div_eq_mul_inv, div_eq_mul_inv]
              have hexp_ne : Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) ≠ 0 :=
                Complex.exp_ne_zero _
              field_simp [hε_ne, hexp_ne]
              rw [mul_assoc, ← Complex.exp_add]; simp
            have hlim := (hdiv_lim.mul tendsto_const_nhds).congr' hev.symm
            refine le_of_tendsto (Complex.continuous_im.tendsto _ |>.comp hlim) ?_
            filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
            have hu_im : 0 < ((lam : ℂ) + (ε : ℂ) * z).im := by
              rw [Complex.add_im, Complex.ofReal_im, zero_add]
              exact complex_exp_mul_I_im_pos hε hθ0 hθpi
            change ((ε : ℂ) ^ r * _).im ≤ 0
            rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]
            exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hε r).le (him _ hu_im)
          have hr2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have h1 := him_le (Real.pi / (2 * (r : ℝ))) (by positivity)
            (div_lt_self Real.pi_pos (by linarith))
          have h2 := him_le (3 * Real.pi / (2 * (r : ℝ))) (by positivity)
            ((div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (r : ℝ))).mpr (by nlinarith [Real.pi_pos]))
          have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have harg1 : -((r : ℂ) * ((Real.pi / (2 * (r : ℝ)) : ℝ) : ℂ) * Complex.I) =
              ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hr_ne]
          have harg2 : -((r : ℂ) * ((3 * Real.pi / (2 * (r : ℝ)) : ℝ) : ℂ) * Complex.I) =
              ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hr_ne]
          have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
            rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
              Real.cos_pi_div_two, neg_zero]
          have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
            rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
              Real.sin_pi_div_two]
          rw [harg1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
          rw [harg2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, hcos3, hsin3] at h2
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.add_re,
            Complex.mul_re] at h1 h2
          have hc1 : -c₀ ≤ 0 := by simpa using h1
          have hc2 : c₀ ≤ 0 := by simpa using h2
          exact hc0_ne (le_antisymm hc2 (neg_nonpos.mp hc1))
        · rw [Polynomial.count_roots, Polynomial.rootMultiplicity_eq_zero]
          · omega
          · intro hr; exact hζ_mem ((Polynomial.mem_roots hf0_ne).mpr hr)
      have hg0_nodup : g₀.roots.Nodup := by
        rw [hg0_splits.roots_map (algebraMap ℝ ℂ),
          Multiset.nodup_map_iff_of_injective (algebraMap ℝ ℂ).injective] at hf0_nodup
        exact hf0_nodup
      let S : Finset ℝ := g₀.roots.toFinset
      have hS_val : S.val = g₀.roots := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hg0_nodup]
      have hg0_prod : g₀ = ∏ lam ∈ S, (Polynomial.X - Polynomial.C lam) := by
        rw [hg0_splits.eq_prod_roots_of_monic hg0_mon, ← hS_val]
        exact (Finset.prod_eq_multiset_prod S (fun x ↦ Polynomial.X - Polynomial.C x)).symm
      have hS_card : S.card = m := by
        change S.val.card = m; rw [hS_val, ← hg0_splits.natDegree_eq_card_roots, hg0_deg]
      have hg1_deg_lt : g₁.degree < (S.card : WithBot ℕ) := by
        rw [hS_card]; rcases hg1_deg with rfl | hlt
        · simp
        · exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
      let w : ℝ → ℝ := fun lam ↦ g₁.eval lam / ∏ μ ∈ S.erase lam, (lam - μ)
      have hg1_interp : g₁ =
          ∑ lam ∈ S, Polynomial.C (w lam) * ∏ μ ∈ S.erase lam, (Polynomial.X - Polynomial.C μ) := by
        have h := Lagrange.eq_interpolate (s := S) (v := id) (f := g₁) (Set.injOn_id _) hg1_deg_lt
        rwa [Lagrange.interpolate_eq_sum] at h
      have hw_nonneg : ∀ lam ∈ S, 0 ≤ w lam := by
        intro lam hlam
        let h_lam : Polynomial ℝ := ∏ μ ∈ S.erase lam, (Polynomial.X - Polynomial.C μ)
        have hg0_fac : g₀ = (Polynomial.X - Polynomial.C lam) * h_lam := by
          rw [hg0_prod, ← Finset.mul_prod_erase S _ hlam]
        have hh_lam_ne : h_lam.eval lam ≠ 0 := by
          rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
          intro μ hμ; rw [Finset.mem_erase] at hμ; simp [sub_ne_zero.mpr hμ.1.symm]
        have hw_eq : w lam = g₁.eval lam / h_lam.eval lam := by
          dsimp [w, h_lam]; rw [Polynomial.eval_prod]
          exact congrArg (g₁.eval lam / ·) (Finset.prod_congr rfl fun μ _ ↦ by simp)
        have hf0_fac : f₀ =
            (Polynomial.X - Polynomial.C (lam : ℂ)) * (h_lam.map (algebraMap ℝ ℂ)) := by
          dsimp [f₀]; rw [hg0_fac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C]; rfl
        have hu_lim := tendsto_ray_complex lam Complex.I
        have hval : f₁.eval (lam : ℂ) / (h_lam.map (algebraMap ℝ ℂ)).eval (lam : ℂ) =
            (w lam : ℂ) := by
          rw [hw_eq]; dsimp [f₁]
          rw [Polynomial.eval_map, Polynomial.eval_map,
            show (lam : ℂ) = algebraMap ℝ ℂ lam from rfl,
            Polynomial.eval₂_hom, Polynomial.eval₂_hom, Complex.ofReal_div]; rfl
        have hh_ne_c : (h_lam.map (algebraMap ℝ ℂ)).eval (lam : ℂ) ≠ 0 := by
          rw [Polynomial.eval_map, show (lam : ℂ) = algebraMap ℝ ℂ lam from rfl,
            Polynomial.eval₂_hom]
          exact Complex.ofReal_ne_zero.mpr hh_lam_ne
        have hdiv_lim : Tendsto
            (fun ε : ℝ ↦ f₁.eval ((lam : ℂ) + (ε : ℂ) * Complex.I) /
              (h_lam.map (algebraMap ℝ ℂ)).eval ((lam : ℂ) + (ε : ℂ) * Complex.I))
            (𝓝[>] (0 : ℝ)) (𝓝 (w lam : ℂ)) := by
          rw [← hval]
          exact ((f₁.continuous.tendsto (lam : ℂ)).comp hu_lim).div
            (((h_lam.map (algebraMap ℝ ℂ)).continuous.tendsto (lam : ℂ)).comp hu_lim) hh_ne_c
        have hev : (fun ε : ℝ ↦ (ε : ℂ) *
            (f₁.eval ((lam : ℂ) + (ε : ℂ) * Complex.I) /
              f₀.eval ((lam : ℂ) + (ε : ℂ) * Complex.I))) =ᶠ[𝓝[>] (0 : ℝ)]
            fun ε : ℝ ↦ (f₁.eval ((lam : ℂ) + (ε : ℂ) * Complex.I) /
              (h_lam.map (algebraMap ℝ ℂ)).eval ((lam : ℂ) + (ε : ℂ) * Complex.I)) *
              (-Complex.I) := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
          have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
          rw [hf0_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, add_sub_cancel_left]
          field_simp [hε_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
        have hlim : Tendsto
            (fun ε : ℝ ↦ (ε : ℂ) * (f₁.eval ((lam : ℂ) + (ε : ℂ) * Complex.I) /
              f₀.eval ((lam : ℂ) + (ε : ℂ) * Complex.I)))
            (𝓝[>] (0 : ℝ)) (𝓝 (-((w lam : ℂ) * Complex.I))) := by
          refine ((hdiv_lim.mul tendsto_const_nhds).congr' hev.symm).trans ?_; rw [mul_neg]
        have hlim_im : (-((w lam : ℂ) * Complex.I)).im ≤ 0 := by
          refine le_of_tendsto (Complex.continuous_im.tendsto _ |>.comp hlim) ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
          have hneg := him _ (by simp [hε] : 0 < ((lam : ℂ) + (ε : ℂ) * Complex.I).im)
          change ((ε : ℂ) * _).im ≤ 0
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_nonpos_of_nonneg_of_nonpos hε.le hneg
        simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at hlim_im
        linarith
      rw [hg1_interp, pickMarkovMoment_sum]
      refine Finset.sum_nonneg fun lam hlam ↦ ?_
      rw [pickMarkovMoment_smul]
      let h_lam : Polynomial ℝ := ∏ μ ∈ S.erase lam, (Polynomial.X - Polynomial.C μ)
      have hh_mon : h_lam.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun μ _ ↦ Polynomial.monic_X_sub_C μ
      have hg0_fac : g₀ = (Polynomial.X - Polynomial.C lam) * h_lam := by
        rw [hg0_prod, ← Finset.mul_prod_erase S _ hlam]
      rw [show (∏ μ ∈ S.erase lam, (Polynomial.X - Polynomial.C μ) : Polynomial ℝ) = h_lam from
          rfl, hg0_fac, pickMarkovMoment_X_sub_C_mul_self lam h_lam hh_mon]
      exact mul_nonneg (hw_nonneg lam hlam) (sq_nonneg lam)

private lemma finsupp_degree_fin2_option (m : Option (Fin 2) →₀ ℕ) :
    m.degree = m none + m (some 0) + m (some 1) := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _ : m.support ⊆ Finset.univ)
      (fun _ _ hk ↦ Finsupp.notMem_support_iff.mp hk),
    Fintype.sum_option, Fin.sum_univ_two]
  ring

private lemma eval_slice_aeval_X0 (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    Polynomial.eval₂ (algebraMap ℝ ℂ) z (aeval ![Polynomial.X, 0] P : Polynomial ℝ) =
      eval ![z, 0] (P.map (algebraMap ℝ ℂ)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h₁ h₂ => rw [map_add, Polynomial.eval₂_add, map_add, eval_add, h₁, h₂]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Polynomial.eval₂_mul, map_mul, map_X, eval_mul, eval_X, hp]
    fin_cases i <;> simp

private lemma coordSlice_eval_zero_eq (P : MvPolynomial (Fin 2) ℝ) (u₀ : ℂ) :
    (coordSlice 1 ![u₀, 0] (P.map (algebraMap ℝ ℂ))).eval 0 =
      ((aeval ![Polynomial.X, 0] P).map (algebraMap ℝ ℂ)).eval u₀ := by
  rw [eval_coordSlice, eval_map, Polynomial.eval_map]
  have hev : (eval₂ (algebraMap ℝ ℂ) (Function.update ![u₀, 0] 1 0)) P =
      eval ![u₀, 0] (P.map (algebraMap ℝ ℂ)) := by
    rw [← eval_map]
    refine congrArg (fun g ↦ eval g (P.map (algebraMap ℝ ℂ))) (funext fun i ↦ ?_)
    fin_cases i <;> simp
  rw [hev, ← eval_slice_aeval_X0 P u₀]

private lemma pderiv_map_real_complex (j : Fin 2) (R : MvPolynomial (Fin 2) ℝ) :
    pderiv j (R.map (algebraMap ℝ ℂ)) = (pderiv j R).map (algebraMap ℝ ℂ) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h₁ h₂ => rw [map_add, Derivation.map_add, Derivation.map_add, map_add, h₁, h₂]
  | mul_X p i hp =>
    rw [map_mul, map_X, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, map_X, hp, pderiv_X,
      pderiv_X]
    by_cases hi : i = j <;> simp [hi]

private lemma coeff_shifted_binom_sum (c : ℕ → ℝ) (v₀ : ℝ) (n j : ℕ) (hj : j < n) :
    (∑ k ∈ Finset.range n,
        Polynomial.C (c k) * (Polynomial.X + Polynomial.C v₀) ^ (n - 1 - k)).coeff (n - 1 - j) =
      ∑ k ∈ Finset.range (j + 1), c k * v₀ ^ (j - k) * ((n - 1 - k).choose (j - k) : ℝ) := by
  rw [Polynomial.finsetSum_coeff, ← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ n))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
      ← Nat.choose_symm (by omega : j - k ≤ n - 1 - k),
      show n - 1 - k - (j - k) = n - 1 - j by omega,
      show n - 1 - k - (n - 1 - j) = j - k by omega, mul_assoc]
  · intro k hk hnot
    have hkn : k < n := Finset.mem_range.mp hk
    have hjk : j < k := by rw [Finset.mem_range] at hnot; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Polynomial.natDegree_pow_X_add_C]; omega), mul_zero]

private lemma mon_g0_eval (v₀ : ℝ) (Q : MvPolynomial (Option (Fin 2)) ℝ)
    (m : Option (Fin 2) →₀ ℕ) :
    let s : Option (Fin 2) → MvPolynomial (Fin 2) ℝ := Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]
    (aeval ![Polynomial.X, 0] (aeval s (monomial m (Q.coeff m))) : Polynomial ℝ) =
      if m (some 0) = 0 then
        Polynomial.C (Q.coeff m) * (Polynomial.X + Polynomial.C v₀) ^ (m none)
      else 0 := by
  classical
  intro s
  rw [aeval_monomial, algebraMap_eq, map_mul, aeval_C, Polynomial.algebraMap_eq]
  have hm_prod : (aeval ![Polynomial.X, 0] : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ)
      (m.prod fun k e ↦ s k ^ e) =
      if m (some 0) = 0 then (Polynomial.X + Polynomial.C v₀) ^ (m none) else 0 := by
    rw [Finsupp.prod, map_prod]
    have hsub : m.support ⊆ ({none, some 0, some 1} : Finset (Option (Fin 2))) := fun k _ ↦ by
      rcases k with _ | i <;> [exact Finset.mem_insert_self _ _; fin_cases i <;> simp]
    rw [Finset.prod_subset hsub
      (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, pow_zero, map_one]),
      Finset.prod_insert (by simp), Finset.prod_pair (by decide)]
    simp only [map_pow, s, Option.elim'_none, Option.elim'_some, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, aeval_X, aeval_C, Polynomial.algebraMap_eq,
      Matrix.cons_val_fin_one, map_one, one_pow, mul_one, add_zero]
    by_cases h0 : m (some 0) = 0
    · rw [ite_eq_left h0, h0, pow_zero, mul_one]
    · rw [ite_eq_right h0, zero_pow h0, mul_zero]
  rw [hm_prod]; split_ifs <;> simp

private lemma mon_g1_eval (v₀ : ℝ) (Q : MvPolynomial (Option (Fin 2)) ℝ)
    (m : Option (Fin 2) →₀ ℕ) :
    let s : Option (Fin 2) → MvPolynomial (Fin 2) ℝ := Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]
    (aeval ![Polynomial.X, 0] (pderiv 1 (aeval s (monomial m (Q.coeff m)))) : Polynomial ℝ) =
      if m (some 0) = 0 then
        Polynomial.C ((m none : ℝ) * Q.coeff m) * (Polynomial.X + Polynomial.C v₀) ^ (m none - 1)
      else if m (some 0) = 1 then
        Polynomial.C (Q.coeff m) * (Polynomial.X + Polynomial.C v₀) ^ (m none)
      else 0 := by
  classical
  intro s
  rw [aeval_monomial, algebraMap_eq, pderiv_C_mul, map_mul, aeval_C, Polynomial.algebraMap_eq]
  have hpd : pderiv 1 (m.prod fun k e ↦ s k ^ e) =
      (m none : MvPolynomial (Fin 2) ℝ) * s none ^ (m none - 1) * s (some 0) ^ m (some 0) *
        s (some 1) ^ m (some 1) +
      (m (some 0) : MvPolynomial (Fin 2) ℝ) * s none ^ (m none) * s (some 0) ^ (m (some 0) - 1) *
        s (some 1) ^ m (some 1) := by
    have hsub : m.support ⊆ ({none, some 0, some 1} : Finset (Option (Fin 2))) := fun k _ ↦ by
      rcases k with _ | i <;> [exact Finset.mem_insert_self _ _; fin_cases i <;> simp]
    rw [Finsupp.prod, Finset.prod_subset hsub (fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero]),
      Finset.prod_insert (by simp), Finset.prod_pair (by decide)]
    have pd_none : pderiv (1 : Fin 2) (s none) = 1 := by simp [s]
    have pd_0 : pderiv (1 : Fin 2) (s (some 0)) = 1 := by simp [s]
    have pd_1 : pderiv (1 : Fin 2) (s (some 1)) = 0 := by simp [s]
    rw [pderiv_mul, pderiv_mul, pderiv_pow, pderiv_pow, pderiv_pow, pd_none, pd_0, pd_1]; ring
  rw [hpd, map_add]
  have hs_n :
      (aeval ![Polynomial.X, 0] (s none) : Polynomial ℝ) = Polynomial.X + Polynomial.C v₀ := by
    simp [s]
  have hs_0 : (aeval ![Polynomial.X, 0] (s (some 0)) : Polynomial ℝ) = 0 := by simp [s]
  have hs_1 : (aeval ![Polynomial.X, 0] (s (some 1)) : Polynomial ℝ) = 1 := by simp [s]
  have hnat : ∀ n : ℕ, (aeval ![Polynomial.X, 0] (n : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ) =
      Polynomial.C (n : ℝ) := fun n ↦ by simp
  simp only [map_mul, map_pow, hnat, hs_n, hs_0, hs_1, one_pow, mul_one]
  by_cases h0 : m (some 0) = 0
  · rw [ite_eq_left h0, h0, pow_zero, mul_one, Nat.cast_zero, Polynomial.C_0, zero_mul, zero_mul,
      add_zero, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul, mul_comm (Q.coeff m)]
  · rw [ite_eq_right h0, zero_pow h0, mul_zero, zero_add]
    by_cases h1 : m (some 0) = 1
    · rw [ite_eq_left h1, h1, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
        ← mul_assoc, ← Polynomial.C_mul, mul_one]
    · rw [ite_eq_right h1, zero_pow (by omega : m (some 0) - 1 ≠ 0), mul_zero, mul_zero]

private lemma g0_sum_expansion {d : ℕ} (q : MvPolynomial (Fin 2) ℝ) (v₀ : ℝ) :
    let Q := optionHomogenize d q
    let s : Option (Fin 2) → MvPolynomial (Fin 2) ℝ := Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]
    (aeval ![Polynomial.X, 0] (aeval s Q) : Polynomial ℝ) =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (q.coeff (Finsupp.single 1 k)) *
          (Polynomial.X + Polynomial.C v₀) ^ (d - k) := by
  classical
  intro Q s
  let f₀ : ℕ → Option (Fin 2) →₀ ℕ :=
    fun k ↦ Finsupp.single none (d - k) + Finsupp.single (some 1) k
  have hcoeff_g0 : ∀ k ∈ Finset.range (d + 1), Q.coeff (f₀ k) = q.coeff (Finsupp.single 1 k) :=
      fun k hk ↦ by
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [Q]; rw [coeff_optionHomogenize]
    have hdeg : (f₀ k).degree = d := by rw [finsupp_degree_fin2_option]; simp [f₀]; omega
    rw [ite_eq_left hdeg]; congr 1; ext i; fin_cases i <;> simp [f₀]
  let U : Finset (Option (Fin 2) →₀ ℕ) := Q.support ∪ (Finset.range (d + 1)).image f₀
  have hL : (aeval ![Polynomial.X, 0] (aeval s Q) : Polynomial ℝ) =
      ∑ m ∈ U, (aeval ![Polynomial.X, 0] (aeval s (monomial m (Q.coeff m)))) := by
    conv_lhs => rw [← Q.support_sum_monomial_coeff, map_sum, map_sum]
    exact Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
      rw [notMem_support_iff.mp hm, monomial_zero, map_zero, map_zero]
  have hR : (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (q.coeff (Finsupp.single 1 k)) * (Polynomial.X + Polynomial.C v₀) ^ (d - k)) =
      ∑ m ∈ U, (aeval ![Polynomial.X, 0] (aeval s (monomial m (Q.coeff m)))) := by
    rw [← Finset.sum_subset (Finset.subset_union_right : (Finset.range (d + 1)).image f₀ ⊆ U)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [mon_g0_eval v₀ Q (f₀ k), ite_eq_left (by simp [f₀]), hcoeff_g0 k hk]; simp [f₀]
      · intro a _ b _ hab; have hv := DFunLike.congr_fun hab (some 1); simpa [f₀] using hv
    · intro m hm hnot; rw [mon_g0_eval v₀ Q m]
      by_cases hm0 : m (some 0) = 0
      · exfalso; apply hnot
        have hmQ := (Finset.mem_union.mp hm).resolve_right hnot
        have hm_deg : m.degree = d := by
          have hnz := mem_support_iff.mp hmQ
          dsimp [Q] at hnz; rw [coeff_optionHomogenize] at hnz
          by_cases h : m.degree = d
          · exact h
          · rw [ite_eq_right h] at hnz; exact absurd rfl hnz
        have hm_sum : m.degree = m none + m (some 0) + m (some 1) := finsupp_degree_fin2_option m
        refine Finset.mem_image.mpr ⟨m (some 1), Finset.mem_range.mpr (by omega), ?_⟩
        ext (_ | i)
        · simp [f₀]; omega
        · fin_cases i <;> simp [f₀, hm0]
      · rw [ite_eq_right hm0]
  exact hL.trans hR.symm

private lemma g1_sum_expansion {d : ℕ} (q : MvPolynomial (Fin 2) ℝ) (v₀ : ℝ) :
    let Q := optionHomogenize d q
    let s : Option (Fin 2) → MvPolynomial (Fin 2) ℝ := Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]
    (aeval ![Polynomial.X, 0] (pderiv 1 (aeval s Q)) : Polynomial ℝ) =
      ∑ k ∈ Finset.range d,
        Polynomial.C (((d - k : ℕ) : ℝ) * q.coeff (Finsupp.single 1 k) +
          q.coeff (Finsupp.single 0 1 + Finsupp.single 1 k)) *
          (Polynomial.X + Polynomial.C v₀) ^ (d - 1 - k) := by
  classical
  intro Q s
  let fA : ℕ → Option (Fin 2) →₀ ℕ :=
    fun k ↦ Finsupp.single none (d - k) + Finsupp.single (some 1) k
  let fB : ℕ → Option (Fin 2) →₀ ℕ := fun k ↦
    Finsupp.single none (d - 1 - k) + Finsupp.single (some 0) 1 + Finsupp.single (some 1) k
  let U : Finset (Option (Fin 2) →₀ ℕ) :=
    Q.support ∪ ((Finset.range d).image fA ∪ (Finset.range d).image fB)
  have hcoeff_A : ∀ k ∈ Finset.range d, Q.coeff (fA k) = q.coeff (Finsupp.single 1 k) :=
      fun k hk ↦ by
    have hkd : k < d := Finset.mem_range.mp hk
    dsimp [Q]; rw [coeff_optionHomogenize]
    have hdegA : (fA k).degree = d := by rw [finsupp_degree_fin2_option]; simp [fA]; omega
    rw [ite_eq_left hdegA]; congr 1; ext i; fin_cases i <;> simp [fA]
  have hcoeff_B : ∀ k ∈ Finset.range d,
      Q.coeff (fB k) = q.coeff (Finsupp.single 0 1 + Finsupp.single 1 k) := fun k hk ↦ by
    have hkd : k < d := Finset.mem_range.mp hk
    dsimp [Q]; rw [coeff_optionHomogenize]
    have hdegB : (fB k).degree = d := by rw [finsupp_degree_fin2_option]; simp [fB]; omega
    rw [ite_eq_left hdegB]; congr 1; ext i; fin_cases i <;> simp [fB]
  have hL : (aeval ![Polynomial.X, 0] (pderiv 1 (aeval s Q)) : Polynomial ℝ) =
      ∑ m ∈ U, (aeval ![Polynomial.X, 0] (pderiv 1 (aeval s (monomial m (Q.coeff m))))) := by
    conv_lhs => rw [← Q.support_sum_monomial_coeff, map_sum, map_sum, map_sum]
    exact Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
      rw [notMem_support_iff.mp hm, monomial_zero, map_zero, map_zero, map_zero]
  have hdisj : Disjoint ((Finset.range d).image fA) ((Finset.range d).image fB) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
    have hv := DFunLike.congr_fun heq (some 0); simp [fA, fB] at hv
  have hR : (∑ k ∈ Finset.range d,
      Polynomial.C (((d - k : ℕ) : ℝ) * q.coeff (Finsupp.single 1 k) +
        q.coeff (Finsupp.single 0 1 + Finsupp.single 1 k)) *
        (Polynomial.X + Polynomial.C v₀) ^ (d - 1 - k)) =
      ∑ m ∈ U, (aeval ![Polynomial.X, 0] (pderiv 1 (aeval s (monomial m (Q.coeff m))))) := by
    rw [← Finset.sum_subset (Finset.subset_union_right :
        (Finset.range d).image fA ∪ (Finset.range d).image fB ⊆ U)]
    · rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : k < d := Finset.mem_range.mp hk
        rw [mon_g1_eval v₀ Q (fA k), ite_eq_left (by simp [fA]), hcoeff_A k hk,
          mon_g1_eval v₀ Q (fB k), ite_eq_right (by simp [fB]), ite_eq_left (by simp [fB]),
          hcoeff_B k hk]
        have hAn : (fA k) none = d - k := by
          simp [fA, Finsupp.single_eq_of_ne (by decide : (none : Option (Fin 2)) ≠ some 1)]
        have hBn : (fB k) none = d - 1 - k := by
          simp [fB, Finsupp.single_eq_of_ne (by decide : (none : Option (Fin 2)) ≠ some 0),
            Finsupp.single_eq_of_ne (by decide : (none : Option (Fin 2)) ≠ some 1)]
        rw [hAn, hBn, show d - k - 1 = d - 1 - k by omega, Polynomial.C_add, add_mul]
      · intro a _ b _ hab; have hv := DFunLike.congr_fun hab (some 1); simpa [fB] using hv
      · intro a _ b _ hab; have hv := DFunLike.congr_fun hab (some 1); simpa [fA] using hv
    · intro m hm hnot
      have hmQ := (Finset.mem_union.mp hm).resolve_right hnot
      have hm_deg : m.degree = d := by
        have hnz := mem_support_iff.mp hmQ
        dsimp [Q] at hnz; rw [coeff_optionHomogenize] at hnz
        by_cases h : m.degree = d
        · exact h
        · rw [ite_eq_right h] at hnz; exact absurd rfl hnz
      have hm_sum : m.degree = m none + m (some 0) + m (some 1) := finsupp_degree_fin2_option m
      rw [mon_g1_eval v₀ Q m]; split_ifs with hm0 hm1
      · by_cases hmn : m none = 0
        · simp [hmn]
        · exfalso; apply hnot; refine Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨m (some 1), Finset.mem_range.mpr (by omega), ?_⟩)
          ext (_ | i)
          · simp [fA]; omega
          · fin_cases i <;> simp [fA, hm0]
      · exfalso; apply hnot; refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨m (some 1), Finset.mem_range.mpr (by omega), ?_⟩)
        ext (_ | i)
        · simp [fB]; omega
        · fin_cases i <;> simp [fB, hm1]
      · rfl
  exact hL.trans hR.symm

private lemma bivariate_g0_eval_eq (d : ℕ) (q : MvPolynomial (Fin 2) ℝ) (v₀ : ℝ) (z : ℂ) :
    let Q := optionHomogenize d q
    let s : Option (Fin 2) → MvPolynomial (Fin 2) ℝ := Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]
    ((aeval ![Polynomial.X, 0] (aeval s Q) : Polynomial ℝ).map (algebraMap ℝ ℂ)).eval z =
      aeval (Option.elim' (z + (v₀ : ℂ)) ![0, 1]) Q := by
  intro Q s
  rw [Polynomial.eval_map, eval_slice_aeval_X0, eval_map, ← aeval_def]
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, hp]
    cases k with
    | none => simp [s]
    | some i => fin_cases i <;> simp [s]

private lemma bivariate_slice_pickMarkov_nonneg {d : ℕ} (hd1 : 1 ≤ d)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q.IsRealZero) (hq0 : eval 0 q = 1)
    (hd : q.totalDegree = d) (hray : ∀ r ∈ Set.Icc (0 : ℝ) 1, eval ![r, 0] q ≠ 0) (v₀ : ℝ) :
    0 ≤ schweighoferLForm q ((1 + X 0) * (C v₀ + X 1) ^ 2) := by
  classical
  let Q : MvPolynomial (Option (Fin 2)) ℝ := optionHomogenize d q
  let s : Option (Fin 2) → MvPolynomial (Fin 2) ℝ :=
    Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]
  let R : MvPolynomial (Fin 2) ℝ := aeval s Q
  let g₀ : Polynomial ℝ := aeval ![Polynomial.X, 0] R
  let g₁ : Polynomial ℝ := aeval ![Polynomial.X, 0] (pderiv 1 R)
  have hR_stab : (R.map (algebraMap ℝ ℂ)).IsHalfPlaneStable :=
    isHalfPlaneStable_bivariate_of_realZero_ray hq hq0 hd.le hray v₀
  let c0 : ℕ → ℝ := fun k ↦ q.coeff (Finsupp.single 1 k)
  let c1 : ℕ → ℝ := fun k ↦ q.coeff (Finsupp.single 0 1 + Finsupp.single 1 k)
  have hc0_zero : c0 0 = 1 := by
    dsimp [c0]; rw [Finsupp.single_zero, ← constantCoeff_eq, ← eval_zero, hq0]
  have hq_deg_le : ∀ m ∈ q.support, m 0 + m 1 ≤ d := fun m hm ↦ by
    have := (le_totalDegree hm).trans_eq hd
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
  have hq_coeff_zero_gt : ∀ m : Fin 2 →₀ ℕ, d < m 0 + m 1 → q.coeff m = 0 := fun m hm ↦ by
    by_contra hne; exact absurd (hq_deg_le m (mem_support_iff.mpr hne)) (by omega)
  have hg0_sum : g₀ = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (c0 k) * (Polynomial.X + Polynomial.C v₀) ^ (d - k) := g0_sum_expansion q v₀
  have hg1_sum : g₁ = ∑ k ∈ Finset.range d,
      Polynomial.C (((d - k : ℕ) : ℝ) * c0 k + c1 k) *
        (Polynomial.X + Polynomial.C v₀) ^ (d - 1 - k) := g1_sum_expansion q v₀
  have hg0_lead : g₀ = (Polynomial.X + Polynomial.C v₀) ^ d +
      ∑ x ∈ Finset.range d,
        Polynomial.C (c0 (x + 1)) * (Polynomial.X + Polynomial.C v₀) ^ (d - (x + 1)) := by
    rw [hg0_sum, Finset.sum_range_succ']
    simp only [Nat.sub_zero, hc0_zero, Polynomial.C_1, one_mul, add_comm]
  have hg0_deg_lt : (∑ x ∈ Finset.range d,
      Polynomial.C (c0 (x + 1)) * (Polynomial.X + Polynomial.C v₀) ^ (d - (x + 1))).degree <
      ((Polynomial.X + Polynomial.C v₀) ^ d).degree := by
    rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_add_C v₀).pow d).ne_zero,
      Polynomial.natDegree_pow_X_add_C]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
      fun x hx ↦ ?_)
    have hxd : x < d := Finset.mem_range.mp hx
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_add_C v₀).pow _).ne_zero,
      Polynomial.natDegree_pow_X_add_C]
    have hlt_sub : ((d - (x + 1) : ℕ) : WithBot ℕ) < (d : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.sub_lt hd1 (Nat.succ_pos x))
    refine lt_of_le_of_lt ?_ hlt_sub
    simpa using add_le_add_left Polynomial.degree_C_le ((d - (x + 1) : ℕ) : WithBot ℕ)
  have hg0_monic : g₀.Monic := by
    rw [hg0_lead, Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' hg0_deg_lt]
    exact (Polynomial.monic_X_add_C v₀).pow d
  have hg0_deg : g₀.natDegree = d := by
    rw [hg0_lead, Polynomial.natDegree_add_eq_left_of_degree_lt hg0_deg_lt,
      Polynomial.natDegree_pow_X_add_C]
  have hg1_deg : g₁ = 0 ∨ g₁.natDegree < d := by
    by_cases h0 : g₁ = 0
    · exact Or.inl h0
    · right; rw [hg1_sum]
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_).trans_lt
        (Nat.sub_lt hd1 one_pos)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_pow_X_add_C]; exact Nat.sub_le _ _
  have hroots_real : ∀ z : ℂ, z ∈ (g₀.map (algebraMap ℝ ℂ)).roots → z.im = 0 := by
    intro z hz
    rw [Polynomial.mem_roots (hg0_monic.map (algebraMap ℝ ℂ)).ne_zero, Polynomial.IsRoot] at hz
    change (g₀.map (algebraMap ℝ ℂ)).eval z = 0 at hz
    rw [bivariate_g0_eval_eq d q v₀ z] at hz
    have hsub : (q.map (algebraMap ℝ ℂ)).support ⊆ q.support :=
      support_map_subset (algebraMap ℝ ℂ) q
    have hdegQ : (q.map (algebraMap ℝ ℂ)).totalDegree ≤ d :=
      (Finset.sup_mono hsub : (q.map (algebraMap ℝ ℂ)).totalDegree ≤ q.totalDegree).trans hd.le
    by_cases hzv : z + (v₀ : ℂ) = 0
    · have hz_eq : z = ((-v₀ : ℝ) : ℂ) := by push_cast; exact eq_neg_of_add_eq_zero_left hzv
      rw [hz_eq, Complex.ofReal_im]
    · have hev_q : aeval (Option.elim' (z + (v₀ : ℂ)) ![0, 1]) Q =
          (z + (v₀ : ℂ)) ^ d *
            aeval (fun i : Fin 2 ↦ (z + (v₀ : ℂ))⁻¹ * (![(0 : ℝ), 1] i : ℂ)) q := by
        dsimp [Q]
        rw [aeval_def, ← eval_map,
          show (optionHomogenize d q).map (algebraMap ℝ ℂ) =
            optionHomogenize d (q.map (algebraMap ℝ ℂ)) from
              map_optionHomogenize (algebraMap ℝ ℂ) d q,
          eval_optionHomogenize_of_ne_zero hdegQ _ hzv, eval_map, ← aeval_def]
        congr 1; congr 1; ext i; fin_cases i <;> simp [div_eq_inv_mul]
      rw [hev_q, mul_eq_zero] at hz
      have him_inv := hq.im_eq_zero_of_aeval_eq_zero ![0, 1] (z + (v₀ : ℂ))⁻¹
        (hz.resolve_left (pow_ne_zero d hzv))
      have him_zv : (z + (v₀ : ℂ)).im = 0 := by
        by_contra hne
        have hinv0 : ((z + (v₀ : ℂ))⁻¹).im ≠ 0 := by
          rw [Complex.inv_im, div_ne_zero_iff]
          exact ⟨neg_ne_zero.mpr hne, (Complex.normSq_pos.mpr hzv).ne'⟩
        exact hinv0 him_inv
      simpa using him_zv
  have hg_im_nonpos : ∀ u₀ : ℂ, 0 < u₀.im →
      ((g₁.map (algebraMap ℝ ℂ)).eval u₀ / (g₀.map (algebraMap ℝ ℂ)).eval u₀).im ≤ 0 := by
    intro u₀ hu₀
    let h : Polynomial ℂ := coordSlice 1 ![u₀, 0] (R.map (algebraMap ℝ ℂ))
    have hh_stab : h.IsHalfPlaneStable := by
      refine hR_stab.coordSlice 1 fun j hj ↦ ?_
      fin_cases j
      · simpa using hu₀
      · exact absurd rfl hj
    have hh0_eq : h.eval 0 = (g₀.map (algebraMap ℝ ℂ)).eval u₀ := coordSlice_eval_zero_eq R u₀
    have hh_deriv_eq : h.derivative.eval 0 = (g₁.map (algebraMap ℝ ℂ)).eval u₀ := by
      dsimp [h]; rw [eval_derivative_coordSlice, pderiv_map_real_complex]
      have hconst := coordSlice_eval_zero_eq (pderiv 1 R) u₀
      rw [eval_coordSlice] at hconst; simpa using hconst
    have hg0_ne : (g₀.map (algebraMap ℝ ℂ)).eval u₀ ≠ 0 := by
      intro h0
      linarith
        [hroots_real u₀ ((Polynomial.mem_roots (hg0_monic.map (algebraMap ℝ ℂ)).ne_zero).mpr h0)]
    have hh0_ne : h.eval 0 ≠ 0 := hh0_eq ▸ hg0_ne
    rw [← hh_deriv_eq, ← hh0_eq, Polynomial.eval_derivative_div_eval_eq_sum_roots hh0_ne,
      im_multiset_sum]
    refine multiset_sum_nonpos fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hy
    have hr_im : r.im ≤ 0 := hh_stab.im_le_zero_of_mem_roots hr_mem
    have hinv_eq : ((0 - r)⁻¹).im = r.im / Complex.normSq r := by
      rw [zero_sub, Complex.inv_im, Complex.neg_im, Complex.normSq_neg, neg_neg]
    rw [hinv_eq]; exact div_nonpos_of_nonpos_of_nonneg hr_im (Complex.normSq_nonneg r)
  have hmoment := pickMarkovMoment_nonneg d g₀ g₁ hg0_monic hg0_deg hg1_deg hroots_real hg_im_nonpos
  have hcoeff_id : pickMarkovMoment g₀ g₁ = schweighoferLForm q ((1 + X 0) * (C v₀ + X 1) ^ 2) := by
    have hg0_c : ∀ j < d + 1, g₀.coeff (d - j) =
        ∑ k ∈ Finset.range (j + 1), c0 k * v₀ ^ (j - k) * ((d - k).choose (j - k) : ℝ) := by
      intro j hj; have h := coeff_shifted_binom_sum c0 v₀ (d + 1) j hj
      simp only [Nat.add_one_sub_one] at h; rwa [hg0_sum]
    have hg1_c : ∀ j < d, g₁.coeff (d - 1 - j) =
        ∑ k ∈ Finset.range (j + 1),
          (((d - k : ℕ) : ℝ) * c0 k + c1 k) * v₀ ^ (j - k) * ((d - 1 - k).choose (j - k) : ℝ) := by
      intro j hj; rw [hg1_sum]
      exact coeff_shifted_binom_sum (fun k ↦ ((d - k : ℕ) : ℝ) * c0 k + c1 k) v₀ d j hj
    rw [pickMarkovMoment_eq_of_deg hg0_deg hd1]
    have hr0_1 : g₀.coeff (d - 1) = (d : ℝ) * v₀ + c0 1 := by
      rw [hg0_c 1 (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, hc0_zero, one_mul, pow_one, Nat.choose_one_right, Nat.sub_self,
        pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]; ring
    have hr1_0 : g₁.coeff (d - 1) = (d : ℝ) + c1 0 := by
      have h := hg1_c 0 hd1; rw [Nat.sub_zero, Finset.sum_range_one] at h; rw [h]; simp [hc0_zero]
    have hr0_2 : (if 2 ≤ d then g₀.coeff (d - 2) else 0) =
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * v₀ ^ 2 + ((d : ℝ) - 1) * v₀ * c0 1 + c0 2 := by
      rcases Nat.lt_or_ge d 2 with hd_lt2 | hd2
      · have hd_eq1 : d = 1 := by omega
        subst hd_eq1; have hc0_2 : c0 2 = 0 := hq_coeff_zero_gt _ (by simp)
        rw [ite_eq_right (by omega : ¬ 2 ≤ 1), hc0_2]; push_cast; ring
      · rw [ite_eq_left hd2, hg0_c 2 (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [Nat.sub_zero, hc0_zero, one_mul, Nat.choose_one_right, Nat.sub_self, pow_zero,
          Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one, show 2 - 1 = 1 by rfl,
          Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    have hr1_1 : (if 2 ≤ d then g₁.coeff (d - 2) else 0) =
        (d : ℝ) * ((d : ℝ) - 1) * v₀ + ((d : ℝ) - 1) * c0 1 +
          ((d : ℝ) - 1) * v₀ * c1 0 + c1 1 := by
      rcases Nat.lt_or_ge d 2 with hd_lt2 | hd2
      · have hd_eq1 : d = 1 := by omega
        subst hd_eq1; have hc1_1 : c1 1 = 0 := hq_coeff_zero_gt _ (by simp)
        rw [ite_eq_right (by omega : ¬ 2 ≤ 1), hc1_1]; push_cast; ring
      · rw [ite_eq_left hd2, show d - 2 = d - 1 - 1 by omega, hg1_c 1 hd2,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, hc0_zero, mul_one, pow_one, Nat.choose_one_right, Nat.sub_self,
          pow_zero, Nat.choose_zero_right, Nat.cast_one,
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    have hr1_2 : (if 3 ≤ d then g₁.coeff (d - 3) else 0) =
        ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 2) * v₀ ^ 2 +
          ((d : ℝ) - 1) * ((d : ℝ) - 2) * v₀ * c0 1 + ((d : ℝ) - 2) * c0 2 +
          (((d : ℝ) - 1) * ((d : ℝ) - 2) / 2) * v₀ ^ 2 * c1 0 +
          ((d : ℝ) - 2) * v₀ * c1 1 + c1 2 := by
      rcases Nat.lt_trichotomy d 2 with hd_lt2 | rfl | hd3
      · have hd_eq1 : d = 1 := by omega
        subst hd_eq1
        have hc0_2 : c0 2 = 0 := hq_coeff_zero_gt _ (by simp)
        have hc1_1 : c1 1 = 0 := hq_coeff_zero_gt _ (by simp)
        have hc1_2 : c1 2 = 0 := hq_coeff_zero_gt _ (by simp)
        rw [ite_eq_right (by omega : ¬ 3 ≤ 1), hc0_2, hc1_1, hc1_2]; push_cast; ring
      · have hc1_2 : c1 2 = 0 := hq_coeff_zero_gt _ (by simp)
        rw [ite_eq_right (by omega : ¬ 3 ≤ 2), hc1_2]; push_cast; ring
      · rw [ite_eq_left (by omega : 3 ≤ d), show d - 3 = d - 1 - 2 by omega, hg1_c 2 hd3,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, hc0_zero, mul_one, Nat.cast_choose_two, Nat.choose_one_right,
          Nat.sub_self, pow_zero, pow_one, show 2 - 1 = 1 by rfl, Nat.choose_zero_right,
          Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d),
          Nat.cast_ofNat, show d - 1 - 1 = d - 2 by omega]; ring
    have hexp : ((1 + X (0 : Fin 2)) * (C v₀ + X 1) ^ 2 : MvPolynomial (Fin 2) ℝ) =
        C (v₀ ^ 2) + (2 * v₀) • X 1 + X 1 ^ 2 + (v₀ ^ 2) • X 0 + (2 * v₀) • (X 0 * X 1) +
          X 1 ^ 2 * X 0 := by
      simp only [smul_eq_C_mul, C_pow, C_mul, map_ofNat]; ring
    rw [hexp, map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      schweighoferLForm_C, schweighoferLForm_X hq0 1, schweighoferLForm_X_sq hq0 1,
      schweighoferLForm_X hq0 0, schweighoferLForm_X_mul_X hq0 (by decide : (0 : Fin 2) ≠ 1),
      schweighoferLForm_X_sq_mul_X hq0 (by decide : (1 : Fin 2) ≠ 0),
      hr0_1, hr0_2, hr1_0, hr1_1, hr1_2, hd]
    rw [show Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 1 =
        Finsupp.single 0 1 + Finsupp.single 1 1 from add_comm _ _,
      show Finsupp.single (1 : Fin 2) 2 + Finsupp.single 0 1 =
        Finsupp.single 0 1 + Finsupp.single 1 2 from add_comm _ _]
    dsimp [c0, c1, smul_eq_mul]; rw [Finsupp.single_zero, add_zero]; ring
  rwa [← hcoeff_id]

section MainTheorems

variable {σ : Type*}

private lemma aeval_linear_eval_zero {τ : Type*} [Fintype τ] (M : σ → τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    eval 0 (aeval (fun i ↦ ∑ j : τ, C (M i j) * X j) p) = eval 0 p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add f g hf hg => rw [map_add, eval_add, eval_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, aeval_X, eval_mul, eval_sum, hf, Finset.sum_eq_zero (fun j _ ↦ by simp),
      mul_zero, eval_mul, eval_X, Pi.zero_apply, mul_zero]

private lemma aeval_linear_eval_ray (a w : σ → ℝ) (p : MvPolynomial σ ℝ) (r : ℝ) :
    eval ![r, 0] (aeval (fun i ↦ C (a i) * X 0 + C (w i) * X 1) p) = eval (r • a) p := by
  induction p using MvPolynomial.induction_on with
  | C s => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add f g hf hg => rw [map_add, eval_add, eval_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, aeval_X, eval_mul, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_X, eval_X,
      hf, eval_mul, eval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, Pi.smul_apply,
      smul_eq_mul]; ring

/-- **Schweighofer's spectrahedral relaxation theorem**: for every real-zero polynomial
`p : MvPolynomial σ ℝ` in finitely many variables, its closed rigidly convex set
`p.rigidlyConvexSet` is contained in Schweighofer's spectrahedron `schweighoferSpectrahedron p`. -/
theorem IsRealZero.rigidlyConvexSet_subset_schweighoferSpectrahedron [Fintype σ]
    {p : MvPolynomial σ ℝ} (hp : p.IsRealZero) :
    p.rigidlyConvexSet ⊆ schweighoferSpectrahedron p := by
  have hp0_pos : 0 < eval 0 p := hp.eval_zero_pos
  let c : ℝ := (eval 0 p)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hp0_pos
  have hc : c ≠ 0 := hc_pos.ne'
  let p₁ : MvPolynomial σ ℝ := C c * p
  have hp₁ : p₁.IsRealZero := hp.C_mul hc_pos
  have hp₁0 : eval 0 p₁ = 1 := by
    dsimp [p₁, c]; rw [map_mul, eval_C, inv_mul_cancel₀ hp0_pos.ne']
  rw [← rigidlyConvexSet_C_mul p hc, ← schweighoferSpectrahedron_C_mul hc p]
  change p₁.rigidlyConvexSet ⊆ schweighoferSpectrahedron p₁
  rw [← closure_openRigidlyConvexSet hp₁]
  refine closure_minimal ?_ (isClosed_schweighoferSpectrahedron p₁)
  intro a ha_open
  rw [mem_openRigidlyConvexSet_iff] at ha_open
  rw [mem_schweighoferSpectrahedron_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_schweighoferPencil p₁ a), fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_schweighoferPencil_mulVec]
  let v₀ : ℝ := v none
  let w : σ → ℝ := fun i ↦ v (some i)
  let M : σ → Fin 2 → ℝ := fun i j ↦ if j = 0 then a i else w i
  let q : MvPolynomial (Fin 2) ℝ := aeval (fun i ↦ ∑ j : Fin 2, C (M i j) * X j) p₁
  let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
    aeval (fun j ↦ ∑ i : σ, C (M i j) * X i)
  have hψ_eval : ψ ((1 + X 0) * (C v₀ + X 1) ^ 2) =
      (1 + ∑ i : σ, C (a i) * X i) * (C v₀ + ∑ i : σ, C (w i) * X i) ^ 2 := by
    simp only [map_mul, map_pow, map_add, map_one, algHom_C, algebraMap_eq, aeval_X, ψ, M]; simp
  have hq_rz : q.IsRealZero := hp₁.aeval_linear M
  have hq0 : eval 0 q = 1 := (aeval_linear_eval_zero M p₁).trans hp₁0
  have hq_deg : q.totalDegree ≤ p₁.totalDegree := by
    dsimp [q]
    have hmon_le : ∀ m ∈ p₁.support,
        (aeval (fun i ↦ ∑ j : Fin 2, C (M i j) * X j) (monomial m (p₁.coeff m))).totalDegree ≤
          m.sum fun _ e ↦ e := fun m _ ↦ by
      rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
      refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (totalDegree_pow _ _).trans ?_
      have hlin : (∑ j : Fin 2, C (M i j) * X j).totalDegree ≤ 1 := by
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, totalDegree_X, zero_add]
      nlinarith
    conv_lhs => rw [← p₁.support_sum_monomial_coeff, map_sum]
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦
      (hmon_le m hm).trans (le_totalDegree hm))
  have hray : ∀ r ∈ Set.Icc (0 : ℝ) 1, eval ![r, 0] q ≠ 0 := fun r hr ↦ by
    have hq_eq : q = aeval (fun i ↦ C (a i) * X 0 + C (w i) * X 1) p₁ := by
      dsimp [q]; exact congrArg (fun g ↦ aeval g p₁) (funext fun i ↦ by simp [M, Fin.sum_univ_two])
    rw [hq_eq, aeval_linear_eval_ray]
    simpa [eval_rayPoly] using ha_open r hr
  have hpull := schweighoferLForm_aeval_linear M (hp₁0 ▸ one_ne_zero) ((1 + X 0) * (C v₀ + X 1) ^ 2)
  change schweighoferLForm p₁ (ψ ((1 + X 0) * (C v₀ + X 1) ^ 2)) =
    ((p₁.totalDegree : ℝ) - (q.totalDegree : ℝ)) * eval 0 ((1 + X 0) * (C v₀ + X 1) ^ 2) +
      schweighoferLForm q ((1 + X 0) * (C v₀ + X 1) ^ 2) at hpull
  rw [hψ_eval] at hpull
  have hev0_f : eval 0 ((1 + X (0 : Fin 2)) * (C v₀ + X 1) ^ 2 : MvPolynomial (Fin 2) ℝ) =
      v₀ ^ 2 := by simp
  have hL_ge : 0 ≤ schweighoferLForm p₁
      ((1 + ∑ i : σ, C (a i) * X i) * (C v₀ + ∑ i : σ, C (w i) * X i) ^ 2) := by
    rw [hpull, hev0_f]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hq_deg)) (sq_nonneg v₀)) ?_
    rcases Nat.eq_zero_or_pos q.totalDegree with hq_zero | hq_pos
    · have hq_eq : q = 1 := by
        have hC := totalDegree_eq_zero_iff_eq_C.mp hq_zero
        have hc1 : q.coeff 0 = 1 := by
          simpa using (hC ▸ hq0 : eval 0 (C (q.coeff 0) : MvPolynomial (Fin 2) ℝ) = 1)
        rw [hC, hc1, map_one]
      have hL1 : schweighoferLForm (1 : MvPolynomial (Fin 2) ℝ)
          ((1 + X 0) * (C v₀ + X 1) ^ 2) = 0 := by
        have hq1_eval : eval 0 (1 : MvPolynomial (Fin 2) ℝ) = 1 := by simp
        have hexp : ((1 + X (0 : Fin 2)) * (C v₀ + X 1) ^ 2 : MvPolynomial (Fin 2) ℝ) =
            C (v₀ ^ 2) + (2 * v₀) • X 1 + X 1 ^ 2 + (v₀ ^ 2) • X 0 + (2 * v₀) • (X 0 * X 1) +
              X 1 ^ 2 * X 0 := by
          simp only [smul_eq_C_mul, C_pow, MvPolynomial.C_mul, _root_.map_ofNat]; ring
        rw [hexp, map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
          schweighoferLForm_C, schweighoferLForm_X hq1_eval 1, schweighoferLForm_X_sq hq1_eval 1,
          schweighoferLForm_X hq1_eval 0,
          schweighoferLForm_X_mul_X hq1_eval (by decide : (0 : Fin 2) ≠ 1),
          schweighoferLForm_X_sq_mul_X hq1_eval (by decide : (1 : Fin 2) ≠ 0)]
        have hne : ∀ (a : Fin 2 →₀ ℕ), a ≠ 0 → (1 : MvPolynomial (Fin 2) ℝ).coeff a = 0 :=
          fun a ha ↦ by rw [coeff_one, ite_eq_right ha]
        simp only [totalDegree_one,
          hne (Finsupp.single 1 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
          hne (Finsupp.single 1 2) (Finsupp.single_ne_zero.mpr (by decide)),
          hne (Finsupp.single 0 1) (Finsupp.single_ne_zero.mpr one_ne_zero),
          hne (Finsupp.single 0 1 + Finsupp.single 1 1) (fun h ↦ by
            have := DFunLike.congr_fun h 0; simp at this),
          hne (Finsupp.single 1 1 + Finsupp.single 0 1) (fun h ↦ by
            have := DFunLike.congr_fun h 0; simp at this),
          hne (Finsupp.single 1 2 + Finsupp.single 0 1) (fun h ↦ by
            have := DFunLike.congr_fun h 0; simp at this)]
        ring
      rw [hq_eq, hL1]
    · exact bivariate_slice_pickMarkov_nonneg hq_pos hq_rz hq0 rfl hray v₀
  simpa [v₀, w] using hL_ge

/-- Every real-zero polynomial `p : MvPolynomial σ ℝ` in finitely many variables satisfies
`0 ∈ schweighoferSpectrahedron p`. -/
theorem IsRealZero.zero_mem_schweighoferSpectrahedron [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : p.IsRealZero) : (0 : σ → ℝ) ∈ schweighoferSpectrahedron p :=
  hp.rigidlyConvexSet_subset_schweighoferSpectrahedron
    (openRigidlyConvexSet_subset_rigidlyConvexSet p (zero_mem_openRigidlyConvexSet hp))

/-- Every real-zero polynomial `p : MvPolynomial σ ℝ` in finitely many variables has positive
semidefinite constant mold matrix `schweighoferConstMatrix p`. -/
theorem IsRealZero.posSemidef_schweighoferConstMatrix [Finite σ] {p : MvPolynomial σ ℝ}
    (hp : p.IsRealZero) : (schweighoferConstMatrix p).PosSemidef := by
  let _ := Fintype.ofFinite σ
  have hz := hp.zero_mem_schweighoferSpectrahedron
  rw [mem_schweighoferSpectrahedron_iff, schweighoferPencil_zero] at hz
  exact hz

private lemma schweighoferLForm_one_add_X (i : σ) (f : MvPolynomial σ ℝ) :
    schweighoferLForm (1 + X i : MvPolynomial σ ℝ) f =
      eval (fun j ↦ by classical exact if j = i then 1 else 0) f := by
  classical
  have hp0 : eval 0 (1 + X i : MvPolynomial σ ℝ) = 1 := by simp
  have hdeg : (1 + X i : MvPolynomial σ ℝ).totalDegree = 1 := by
    have h1 : (1 : MvPolynomial σ ℝ).totalDegree = 0 := totalDegree_one
    have hX : (X i : MvPolynomial σ ℝ).totalDegree = 1 := totalDegree_X i
    rw [totalDegree_add_eq_right_of_totalDegree_lt (by omega), hX]
  conv_lhs => rw [← f.support_sum_monomial_coeff]
  conv_rhs => rw [← f.support_sum_monomial_coeff]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hmon_eq : monomial α (f.coeff α) = f.coeff α • monomial α 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hev_mon : eval (fun j ↦ if j = i then (1 : ℝ) else 0) (monomial α (f.coeff α)) =
      f.coeff α * ∏ j ∈ α.support, (if j = i then (1 : ℝ) else 0) ^ α j := by
    rw [eval_monomial, Finsupp.prod]
  rw [hev_mon, hmon_eq, map_smul, smul_eq_mul]; congr 1
  by_cases hα : α = 0
  · subst hα; simp [hdeg]
  · have hlog := coeff_neg_formalLog_eq_schweighoferLForm (hp0 ▸ one_ne_zero) hα
    rw [hp0, inv_one, map_one, one_mul, map_add, map_one, aeval_X] at hlog
    let u : MvPowerSeries σ ℝ :=
      ((1 + (-X i : MvPolynomial σ ℝ) : MvPolynomial σ ℝ) : MvPowerSeries σ ℝ)
    have hu_sub : u - 1 = (-1 : ℝ) • MvPowerSeries.X i := by
      dsimp [u]
      rw [MvPolynomial.coe_one, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_neg,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, add_sub_cancel_left,
        neg_one_smul]
    have hsubst : PowerSeries.HasSubst (u - 1) := by
      apply PowerSeries.HasSubst.of_constantCoeff_zero
      rw [hu_sub, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_smul,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_X, mul_zero]
    have hcoeff_log : MvPowerSeries.coeff α (-MvPowerSeries.formalLog u) =
        if α = Finsupp.single i (α i) then (1 : ℝ) / (α i : ℝ) else 0 := by
      rw [map_neg, MvPowerSeries.formalLog_def, PowerSeries.coeff_subst hsubst]
      have hterm : ∀ d : ℕ,
          (PowerSeries.coeff d (PowerSeries.log ℝ)) • MvPowerSeries.coeff α ((u - 1) ^ d) =
          if d = α i ∧ α = Finsupp.single i (α i) then -((1 : ℝ) / (α i : ℝ)) else 0 := by
        intro d
        rw [PowerSeries.coeff_log, hu_sub, smul_pow, MvPowerSeries.coeff_smul,
          MvPowerSeries.coeff_X_pow]
        by_cases hd0 : d = 0
        · subst hd0
          rw [ite_eq_left rfl, zero_smul,
            ite_eq_right (fun h ↦ hα (h.2.trans (by rw [h.1.symm, Finsupp.single_zero])))]
        · rw [ite_eq_right hd0, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
            eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
          by_cases hmatch : α = Finsupp.single i d
          · have hdi : d = α i := by rw [hmatch, Finsupp.single_eq_same]
            subst hdi; rw [ite_eq_left hmatch, mul_one, ite_eq_left ⟨rfl, hmatch⟩]
            have hpow : (-1 : ℝ) ^ (α i) * (-1 : ℝ) ^ (α i + 1) = -1 := by
              rw [← pow_add, show α i + (α i + 1) = 2 * α i + 1 by omega, pow_add, pow_mul,
                neg_one_sq, one_pow, one_mul, pow_one]
            rw [div_mul_eq_mul_div, mul_comm ((-1 : ℝ) ^ (α i + 1)), hpow, neg_div, one_div]
          · rw [ite_eq_right hmatch, mul_zero, mul_zero,
              ite_eq_right (by rintro ⟨rfl, h⟩; exact hmatch h)]
      simp_rw [hterm]
      by_cases hα_sing : α = Finsupp.single i (α i)
      · rw [finsum_eq_single _ (α i) (fun d hd ↦ ite_eq_right (fun h ↦ hd h.1)),
          ite_eq_left ⟨rfl, hα_sing⟩, ite_eq_left hα_sing, neg_neg]
      · rw [show (fun x ↦ if x = α i ∧ α = Finsupp.single i (α i)
            then -((1 : ℝ) / (α i : ℝ)) else 0) = fun _ ↦ 0 from
            funext fun d ↦ ite_eq_right (fun h ↦ hα_sing h.2),
          finsum_zero, neg_zero, ite_eq_right hα_sing]
    have hsum_ne : (α.sum fun _ k ↦ k) ≠ 0 := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hα
      exact (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
        (Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hj)).ne'
    rw [hcoeff_log] at hlog
    by_cases hα_sing : α = Finsupp.single i (α i)
    · have hαi_pos : 0 < α i := by
        by_contra h0; have hz : α i = 0 := by omega
        rw [hz, Finsupp.single_zero] at hα_sing; exact hα hα_sing
      have hsupp_eq : α.support = {i} := by
        conv_lhs => rw [hα_sing]; exact Finsupp.support_single i hαi_pos.ne'
      have hsum_eq : (α.sum fun _ k ↦ k) = α i := by
        conv_lhs => rw [hα_sing]; exact Finsupp.sum_single_index rfl
      rw [ite_eq_left hα_sing, hsum_eq, hsupp_eq, Nat.multinomial_singleton, Nat.cast_one,
        mul_one] at hlog
      have hL1 : schweighoferLForm (1 + X i : MvPolynomial σ ℝ) (monomial α 1) = 1 :=
        mul_left_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr hαi_pos.ne'))
          (hlog.symm.trans (mul_one _).symm)
      rw [hL1, hsupp_eq, Finset.prod_singleton, ite_eq_left rfl, one_pow]
    · have hne_coeff : (1 / ((α.sum fun _ k ↦ k : ℕ) : ℝ)) *
          (Nat.multinomial α.support α : ℝ) ≠ 0 :=
        mul_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.mpr hsum_ne))
          (Nat.cast_ne_zero.mpr (Nat.multinomial_pos α.support α).ne')
      rw [ite_eq_right hα_sing] at hlog
      have hL0 : schweighoferLForm (1 + X i : MvPolynomial σ ℝ) (monomial α 1) = 0 :=
        mul_left_cancel₀ hne_coeff (hlog.symm.trans (mul_zero _).symm)
      have hex_other : ∃ j ∈ α.support, j ≠ i := by
        by_contra hnone; push Not at hnone; apply hα_sing; ext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Finsupp.single_eq_of_ne hj]
          exact Finsupp.notMem_support_iff.mp fun hm ↦ hj (hnone j hm)
      obtain ⟨j, hj_supp, hji⟩ := hex_other
      have hj_pos : 0 < α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_supp)
      rw [hL0, Finset.prod_eq_zero hj_supp (by simp [hji, zero_pow hj_pos.ne'])]

/-- Explicit witness: for any indeterminate `i : σ`, Schweighofer's spectrahedron for `1 + X i`
equals the half-space `{a : σ → ℝ | -1 ≤ a i}`. -/
theorem schweighoferSpectrahedron_one_add_X [Fintype σ] (i : σ) :
    schweighoferSpectrahedron (1 + X i : MvPolynomial σ ℝ) = {a : σ → ℝ | -1 ≤ a i} := by
  classical
  ext a
  rw [mem_schweighoferSpectrahedron_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun ha ↦
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_schweighoferPencil (1 + X i) a), fun v ↦ ?_⟩⟩
  · have hv := hquad (fun r ↦ Option.elim' (1 : ℝ) (fun _ ↦ 0) r)
    rw [star_trivial, dotProduct_schweighoferPencil_mulVec, schweighoferLForm_one_add_X] at hv
    simp only [map_mul, map_pow, map_add, map_one, map_sum, eval_C, eval_X,
      Option.elim'_none, Option.elim'_some, add_zero, one_pow, mul_one,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
    change -1 ≤ a i; linarith
  · rw [star_trivial, dotProduct_schweighoferPencil_mulVec, schweighoferLForm_one_add_X]
    simp only [map_mul, map_pow, map_add, map_one, map_sum, eval_C, eval_X,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_nonneg (by linarith [Set.mem_ofPred_eq.mp ha]) (sq_nonneg _)

/-- Exactness of Schweighofer's relaxation on `1 + X i`:
`schweighoferSpectrahedron (1 + X i) = (1 + X i).rigidlyConvexSet`. -/
theorem schweighoferSpectrahedron_one_add_X_eq_rigidlyConvexSet [Fintype σ] (i : σ) :
    schweighoferSpectrahedron (1 + X i : MvPolynomial σ ℝ) =
      (1 + X i : MvPolynomial σ ℝ).rigidlyConvexSet := by
  rw [schweighoferSpectrahedron_one_add_X, rigidlyConvexSet_one_add_X]

end MainTheorems

end RelaxationTheorem

end MvPolynomial
