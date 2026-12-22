/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Mahalanobis Norms, Precision-Matrix Ellipsoids, and Epigraph Cones

For finite-dimensional real Euclidean spaces `EuclideanSpace ℝ ι` and precision matrices
`A : Matrix ι ι ℝ`, this module develops precision-matrix Mahalanobis quadratic forms,
Mahalanobis norms, closed Mahalanobis balls, their identification with quadratic and factorized
ellipsoids, Cholesky whitening representations, epigraph-cone convexity, and exact Lebesgue volume:

1. **Precision-matrix Mahalanobis norms and quadratic expansions**:
   `PaperLib.EuclideanSpace.mahalanobisNormSq A z = z.ofLp ⬝ᵥ A *ᵥ z.ofLp` and
   `PaperLib.EuclideanSpace.mahalanobisNorm A z = √(mahalanobisNormSq A z)`, inner-product
   identification with `A.toEuclideanLin`, zero/negation/scaling identities, nonnegativity
   (`PosSemidef`), strict positivity and definiteness (`PosDef`), Mahalanobis Cauchy–Schwarz and
   triangle inequalities, and single- and multi-center quadratic shift expansions for symmetric
   matrices.
2. **Closed Mahalanobis balls, ellipsoid equivalence, Cholesky whitening, and epigraph cones**:
   `PaperLib.EuclideanSpace.mahalanobisBall r c A = {x | mahalanobisNormSq A (x - c) ≤ r ^ 2}`,
   norm-based membership (`PosSemidef`), center membership, zero-radius singleton collapse
   (`PosDef`), radius monotonicity, identification with `Matrix.quadraticEllipsoid c (r ^ 2 • A⁻¹)`
   and `Convex.IsEllipsoid` for positive radii, closedness, convexity, compactness, Cholesky
   whitening `H * Hᵀ = A` reducing `mahalanobisNorm A z` to `‖Hᵀ.toEuclideanLin z‖`, and
   convexity of the Mahalanobis epigraph cone `{(r, x) | 0 ≤ r ∧ x ∈ mahalanobisBall r c A}`.
3. **Exact Lebesgue volume and `Fin 2` witnesses**:
   exact $d$-dimensional Lebesgue volume
   `volume.real (mahalanobisBall r c A) =`
   `(r ^ Fintype.card ι / √A.det) * volume.real (closedBall 0 1)`
   for all `0 ≤ r` (including `r = 0` in both empty and nonempty index types), together with
   concrete `Fin 2` anisotropic positive-definite and symmetric indefinite examples.

## Main declarations

- `PaperLib.EuclideanSpace.mahalanobisNormSq`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_def`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_eq_inner`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_zero`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_neg`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_smul`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_nonneg`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_pos`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_eq_zero_iff`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_sub_eq_quad`,
  `PaperLib.EuclideanSpace.sum_smul_mahalanobisNormSq_sub`.
- `PaperLib.EuclideanSpace.mahalanobisNorm`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_def`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_zero`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_neg`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_smul`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_nonneg`,
  `PaperLib.EuclideanSpace.sq_mahalanobisNorm`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_eq_zero_iff`,
  `PaperLib.EuclideanSpace.mahalanobis_inner_le`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_add_le`.
- `PaperLib.EuclideanSpace.mahalanobisBall`,
  `PaperLib.EuclideanSpace.mahalanobisBall_def`,
  `PaperLib.EuclideanSpace.mem_mahalanobisBall_iff`,
  `PaperLib.EuclideanSpace.mem_mahalanobisBall_iff_norm_le`,
  `PaperLib.EuclideanSpace.center_mem_mahalanobisBall`,
  `PaperLib.EuclideanSpace.mahalanobisBall_zero_eq_singleton`,
  `PaperLib.EuclideanSpace.mahalanobisBall_mono`,
  `PaperLib.EuclideanSpace.mahalanobisBall_eq_quadraticEllipsoid`,
  `PaperLib.EuclideanSpace.isEllipsoid_mahalanobisBall`,
  `PaperLib.EuclideanSpace.convex_mahalanobisBall`,
  `PaperLib.EuclideanSpace.isClosed_mahalanobisBall`,
  `PaperLib.EuclideanSpace.isCompact_mahalanobisBall`.
- `PaperLib.EuclideanSpace.exists_factor_mul_transpose_self_posDef`,
  `PaperLib.EuclideanSpace.mahalanobisNormSq_eq_norm_sq_transpose`,
  `PaperLib.EuclideanSpace.mahalanobisNorm_eq_norm_transpose`,
  `PaperLib.EuclideanSpace.mem_mahalanobisBall_iff_norm_transpose_le`,
  `PaperLib.EuclideanSpace.convex_mahalanobisCone`,
  `PaperLib.EuclideanSpace.volume_real_mahalanobisBall`.

## References

- P. C. Mahalanobis, *On the generalized distance in statistics*, Proc. Nat. Inst. Sci. India 2
  (1936), no. 1, 49–55.
- R. De Maesschalck, D. Jouan-Rimbaud, and D. L. Massart, *The Mahalanobis distance*,
  Chemometrics and Intelligent Laboratory Systems 50 (2000), no. 1, 1–18,
  DOI `10.1016/s0169-7439(99)00047-7`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013, DOI `10.1017/cbo9781139003858`.

All results are proved under standard Lean axioms.
* Barbara Giunti, Sean Hill, Felix X. -F. Ye, *Minimal intersection radius for $n$ growing,
  non-homogeneous ellipsoids in $\mathbb{R}^d$*, arXiv:2606.01548 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Matrix Metric MeasureTheory
open scoped InnerProductSpace Pointwise

namespace PaperLib.EuclideanSpace

/-! ### Precision-Matrix Mahalanobis Norms and Quadratic Expansions -/

section MahalanobisNorm

variable {ι : Type*} [Fintype ι]

/-- The squared Mahalanobis norm $z^\top A z$ of `z : EuclideanSpace ℝ ι` with respect to a
precision matrix `A : Matrix ι ι ℝ`. -/
@[expose] noncomputable def mahalanobisNormSq (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  z.ofLp ⬝ᵥ A *ᵥ z.ofLp

/-- Definitional expansion of `PaperLib.EuclideanSpace.mahalanobisNormSq`. -/
theorem mahalanobisNormSq_def (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    mahalanobisNormSq A z = z.ofLp ⬝ᵥ A *ᵥ z.ofLp :=
  rfl

/-- The Mahalanobis norm $\sqrt{z^\top A z}$ of `z : EuclideanSpace ℝ ι` with respect to a
precision matrix `A : Matrix ι ι ℝ`. -/
@[expose] noncomputable def mahalanobisNorm (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  √(mahalanobisNormSq A z)

/-- Definitional expansion of `PaperLib.EuclideanSpace.mahalanobisNorm`. -/
theorem mahalanobisNorm_def (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    mahalanobisNorm A z = √(mahalanobisNormSq A z) :=
  rfl

/-- Inner-product expression for `PaperLib.EuclideanSpace.mahalanobisNormSq` via
`Matrix.toEuclideanLin`. -/
theorem mahalanobisNormSq_eq_inner [DecidableEq ι] {A : Matrix ι ι ℝ}
    {z : EuclideanSpace ℝ ι} :
    mahalanobisNormSq A z = ⟪z, A.toEuclideanLin z⟫_ℝ :=
  (Matrix.inner_toEuclideanLin_eq_dotProduct A z z).symm

/-- At `z = 0`, `PaperLib.EuclideanSpace.mahalanobisNormSq` evaluates to `0`. -/
@[simp]
theorem mahalanobisNormSq_zero (A : Matrix ι ι ℝ) : mahalanobisNormSq A 0 = 0 := by
  simp [mahalanobisNormSq_def]

/-- At `z = 0`, `PaperLib.EuclideanSpace.mahalanobisNorm` evaluates to `0`. -/
@[simp]
theorem mahalanobisNorm_zero (A : Matrix ι ι ℝ) : mahalanobisNorm A 0 = 0 := by
  simp [mahalanobisNorm_def]

/-- Negation invariance of `PaperLib.EuclideanSpace.mahalanobisNormSq`. -/
@[simp]
theorem mahalanobisNormSq_neg (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    mahalanobisNormSq A (-z) = mahalanobisNormSq A z := by
  simp [mahalanobisNormSq_def, mulVec_neg]

/-- Negation invariance of `PaperLib.EuclideanSpace.mahalanobisNorm`. -/
@[simp]
theorem mahalanobisNorm_neg (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    mahalanobisNorm A (-z) = mahalanobisNorm A z := by
  simp [mahalanobisNorm_def]

/-- Quadratic scaling of `PaperLib.EuclideanSpace.mahalanobisNormSq` under scalar
multiplication. -/
theorem mahalanobisNormSq_smul (A : Matrix ι ι ℝ) (c : ℝ) (z : EuclideanSpace ℝ ι) :
    mahalanobisNormSq A (c • z) = c ^ 2 * mahalanobisNormSq A z := by
  simp only [mahalanobisNormSq_def, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Absolute homogeneity of `PaperLib.EuclideanSpace.mahalanobisNorm` under scalar
multiplication. -/
theorem mahalanobisNorm_smul (A : Matrix ι ι ℝ) (c : ℝ) (z : EuclideanSpace ℝ ι) :
    mahalanobisNorm A (c • z) = |c| * mahalanobisNorm A z := by
  rw [mahalanobisNorm_def, mahalanobisNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, mahalanobisNorm_def]

/-- Nonnegativity of `PaperLib.EuclideanSpace.mahalanobisNormSq` for any positive semidefinite
matrix `A`. -/
theorem mahalanobisNormSq_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {z : EuclideanSpace ℝ ι} : 0 ≤ mahalanobisNormSq A z := by
  simpa only [mahalanobisNormSq_def, star_trivial] using hA.dotProduct_mulVec_nonneg z.ofLp

/-- Nonnegativity of `PaperLib.EuclideanSpace.mahalanobisNorm` for every matrix `A` and vector
`z`. -/
theorem mahalanobisNorm_nonneg (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    0 ≤ mahalanobisNorm A z :=
  Real.sqrt_nonneg _

/-- Squaring `PaperLib.EuclideanSpace.mahalanobisNorm` recovers
`PaperLib.EuclideanSpace.mahalanobisNormSq` when `A` is positive semidefinite. -/
theorem sq_mahalanobisNorm {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {z : EuclideanSpace ℝ ι} :
    mahalanobisNorm A z ^ 2 = mahalanobisNormSq A z :=
  Real.sq_sqrt (mahalanobisNormSq_nonneg hA)

/-- Strict positivity of `PaperLib.EuclideanSpace.mahalanobisNormSq` at nonzero vectors when `A`
is positive definite. -/
theorem mahalanobisNormSq_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {z : EuclideanSpace ℝ ι}
    (hz : z ≠ 0) : 0 < mahalanobisNormSq A z := by
  have hz' : z.ofLp ≠ 0 := fun h ↦ hz (WithLp.ofLp_injective 2 h)
  simpa only [mahalanobisNormSq_def, star_trivial] using hA.dotProduct_mulVec_pos hz'

/-- For positive definite `A`, `mahalanobisNormSq A z = 0` holds if and only if `z = 0`. -/
theorem mahalanobisNormSq_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {z : EuclideanSpace ℝ ι} : mahalanobisNormSq A z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hz
    exact (mahalanobisNormSq_pos hA hz).ne' h
  · rintro rfl
    exact mahalanobisNormSq_zero A

/-- For positive definite `A`, `mahalanobisNorm A z = 0` holds if and only if `z = 0`. -/
theorem mahalanobisNorm_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {z : EuclideanSpace ℝ ι} : mahalanobisNorm A z = 0 ↔ z = 0 := by
  rw [mahalanobisNorm_def, Real.sqrt_eq_zero (mahalanobisNormSq_nonneg hA.posSemidef),
    mahalanobisNormSq_eq_zero_iff hA]

/-- **Mahalanobis Cauchy–Schwarz inequality**: for positive definite `A`,
`|x.ofLp ⬝ᵥ A *ᵥ y.ofLp| ≤ mahalanobisNorm A x * mahalanobisNorm A y`. -/
theorem mahalanobis_inner_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x y : EuclideanSpace ℝ ι) :
    |x.ofLp ⬝ᵥ A *ᵥ y.ofLp| ≤ mahalanobisNorm A x * mahalanobisNorm A y := by
  have hcs := hA.star_dotProduct_mulVec_mul_le x.ofLp y.ofLp
  simp only [star_trivial] at hcs
  have hsq : (x.ofLp ⬝ᵥ A *ᵥ y.ofLp) ^ 2 ≤
      mahalanobisNormSq A x * mahalanobisNormSq A y := by
    simpa only [sq, mahalanobisNormSq_def] using hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mahalanobisNormSq_nonneg hA.posSemidef)] at hsqrt

private lemma dotProduct_mulVec_comm_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : ι → ℝ) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  rw [dotProduct_mulVec]
  nth_rw 1 [← hA.eq]
  rw [vecMul_transpose, dotProduct_comm]

/-- **Mahalanobis triangle inequality**: for positive definite `A`,
`mahalanobisNorm A (x + y) ≤ mahalanobisNorm A x + mahalanobisNorm A y`. -/
theorem mahalanobisNorm_add_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x y : EuclideanSpace ℝ ι) :
    mahalanobisNorm A (x + y) ≤ mahalanobisNorm A x + mahalanobisNorm A y := by
  refine (sq_le_sq₀ (mahalanobisNorm_nonneg A (x + y))
    (add_nonneg (mahalanobisNorm_nonneg A x) (mahalanobisNorm_nonneg A y))).mp ?_
  rw [sq_mahalanobisNorm hA.posSemidef]
  have hsymm : A.IsSymm := hA.isHermitian.isSymm
  have hexp : mahalanobisNormSq A (x + y) =
      mahalanobisNormSq A x + 2 * (x.ofLp ⬝ᵥ A *ᵥ y.ofLp) + mahalanobisNormSq A y := by
    simp only [mahalanobisNormSq_def, WithLp.ofLp_add, mulVec_add, dotProduct_add,
      add_dotProduct]
    rw [dotProduct_mulVec_comm_of_isSymm hsymm y.ofLp x.ofLp]
    ring
  have hcs : x.ofLp ⬝ᵥ A *ᵥ y.ofLp ≤ mahalanobisNorm A x * mahalanobisNorm A y :=
    (le_abs_self _).trans (mahalanobis_inner_le hA x y)
  have hsqx : mahalanobisNormSq A x = mahalanobisNorm A x ^ 2 :=
    (sq_mahalanobisNorm hA.posSemidef).symm
  have hsqy : mahalanobisNormSq A y = mahalanobisNorm A y ^ 2 :=
    (sq_mahalanobisNorm hA.posSemidef).symm
  nlinarith

/-- Quadratic expansion of `mahalanobisNormSq A (x - c)` for a symmetric matrix `A`. -/
theorem mahalanobisNormSq_sub_eq_quad {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x c : EuclideanSpace ℝ ι) :
    mahalanobisNormSq A (x - c) =
      mahalanobisNormSq A x + 2 * ((-A *ᵥ c.ofLp) ⬝ᵥ x.ofLp) + mahalanobisNormSq A c := by
  simp only [mahalanobisNormSq_def, WithLp.ofLp_sub, mulVec_sub, dotProduct_sub,
    sub_dotProduct, neg_mulVec, neg_dotProduct]
  rw [dotProduct_mulVec_comm_of_isSymm hA c.ofLp x.ofLp, dotProduct_comm (A *ᵥ c.ofLp) x.ofLp]
  ring

/-- Weighted multi-center quadratic shift identity for symmetric matrices `A i`. -/
theorem sum_smul_mahalanobisNormSq_sub {κ : Type*} (s : Finset κ) (w : κ → ℝ)
    (c : κ → EuclideanSpace ℝ ι) (A : κ → Matrix ι ι ℝ)
    (hA : ∀ i ∈ s, (A i).IsSymm) (x y : EuclideanSpace ℝ ι) :
    ∑ i ∈ s, w i * mahalanobisNormSq (A i) (x - c i) =
      ∑ i ∈ s, w i * mahalanobisNormSq (A i) (x - y) +
        2 * ((∑ i ∈ s, w i • (A i *ᵥ (y - c i).ofLp)) ⬝ᵥ (x - y).ofLp) +
        ∑ i ∈ s, w i * mahalanobisNormSq (A i) (y - c i) := by
  have hterm : ∀ i ∈ s,
      w i * mahalanobisNormSq (A i) (x - c i) =
        w i * mahalanobisNormSq (A i) (x - y) +
          2 * ((w i • (A i *ᵥ (y - c i).ofLp)) ⬝ᵥ (x - y).ofLp) +
          w i * mahalanobisNormSq (A i) (y - c i) := by
    intro i hi
    have hsplit : (x - c i).ofLp = (x - y).ofLp + (y - c i).ofLp := by
      rw [← WithLp.ofLp_add, sub_add_sub_cancel]
    simp only [mahalanobisNormSq_def, hsplit, mulVec_add, dotProduct_add, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec_comm_of_isSymm (hA i hi) (y - c i).ofLp (x - y).ofLp,
      dotProduct_comm (A i *ᵥ (y - c i).ofLp) (x - y).ofLp]
    ring
  have hsum : (∑ i ∈ s, w i • (A i *ᵥ (y - c i).ofLp)) ⬝ᵥ (x - y).ofLp =
      ∑ i ∈ s, (w i • (A i *ᵥ (y - c i).ofLp)) ⬝ᵥ (x - y).ofLp := by
    simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum]

end MahalanobisNorm

/-! ### Closed Mahalanobis Balls, Ellipsoid Equivalence, Cholesky Whitening, and Volume -/

section MahalanobisBall

variable {ι : Type*} [Fintype ι]

/-- The closed Mahalanobis ball $\{x \mid (x - c)^\top A (x - c) \le r^2\}$ centered at `c`
with precision matrix `A` and radius `r`. -/
@[expose] def mahalanobisBall (r : ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | mahalanobisNormSq A (x - c) ≤ r ^ 2}

/-- Definitional expansion of `PaperLib.EuclideanSpace.mahalanobisBall`. -/
theorem mahalanobisBall_def (r : ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    mahalanobisBall r c A = {x | mahalanobisNormSq A (x - c) ≤ r ^ 2} :=
  rfl

/-- Membership characterization for `PaperLib.EuclideanSpace.mahalanobisBall`. -/
@[simp, grind =]
theorem mem_mahalanobisBall_iff {r : ℝ} {c x : EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ} :
    x ∈ mahalanobisBall r c A ↔ mahalanobisNormSq A (x - c) ≤ r ^ 2 :=
  Iff.rfl

/-- Norm-based membership characterization for `PaperLib.EuclideanSpace.mahalanobisBall` when
`A` is positive semidefinite and `0 ≤ r`. -/
theorem mem_mahalanobisBall_iff_norm_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {c x : EuclideanSpace ℝ ι} :
    x ∈ mahalanobisBall r c A ↔ mahalanobisNorm A (x - c) ≤ r := by
  rw [mem_mahalanobisBall_iff, ← sq_mahalanobisNorm hA,
    sq_le_sq₀ (mahalanobisNorm_nonneg A (x - c)) hr]

/-- The center `c` belongs to `PaperLib.EuclideanSpace.mahalanobisBall r c A` for every
`0 ≤ r`. -/
theorem center_mem_mahalanobisBall {c : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix ι ι ℝ} : c ∈ mahalanobisBall r c A := by
  rw [mem_mahalanobisBall_iff, sub_self, mahalanobisNormSq_zero]
  exact pow_nonneg hr 2

/-- For positive definite `A`, the zero-radius Mahalanobis ball collapses to `{c}`. -/
theorem mahalanobisBall_zero_eq_singleton {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ ι} : mahalanobisBall 0 c A = {c} := by
  ext x
  rw [mem_mahalanobisBall_iff, zero_pow two_ne_zero, Set.mem_singleton_iff]
  refine ⟨fun h ↦ sub_eq_zero.mp ((mahalanobisNormSq_eq_zero_iff hA).mp
    (le_antisymm h (mahalanobisNormSq_nonneg hA.posSemidef))), fun h ↦ ?_⟩
  rw [h, sub_self, mahalanobisNormSq_zero]

/-- Radius monotonicity of `PaperLib.EuclideanSpace.mahalanobisBall` for nonnegative radii. -/
theorem mahalanobisBall_mono {c : EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ} {r₁ r₂ : ℝ}
    (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) : mahalanobisBall r₁ c A ⊆ mahalanobisBall r₂ c A := by
  intro x hx
  rw [mem_mahalanobisBall_iff] at hx ⊢
  exact hx.trans (pow_le_pow_left₀ h1 h12 2)

/-- Identification of a positive-radius Mahalanobis ball with `Matrix.quadraticEllipsoid`. -/
theorem mahalanobisBall_eq_quadraticEllipsoid [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) :
    mahalanobisBall r c A = Matrix.quadraticEllipsoid c (r ^ 2 • A⁻¹) := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hA_det : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hinv : (r ^ 2 • A⁻¹)⁻¹ = (r ^ 2)⁻¹ • A := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hr2_pos.ne', one_smul,
      Matrix.nonsing_inv_mul A hA_det]
  ext x
  rw [mem_mahalanobisBall_iff, Matrix.mem_quadraticEllipsoid_iff, hinv,
    Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mahalanobisNormSq_def, inv_mul_le_one₀ hr2_pos]

/-- Every positive-definite matrix `A` admits a factor `H` with `H * Hᵀ = A`. -/
theorem exists_factor_mul_transpose_self_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ H : Matrix ι ι ℝ, H * Hᵀ = A := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hAf : (A.submatrix e.symm e.symm).PosSemidef := hA.posSemidef.submatrix e.symm
  obtain ⟨L, -, -, hL⟩ := hAf.exists_isLowerTriangular_mul_transpose_self
  refine ⟨L.submatrix e e, ?_⟩
  have hmul : L.submatrix e e * (L.submatrix e e)ᵀ = (L * Lᵀ).submatrix e e := by
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul_equiv L Lᵀ e e e]
  rw [hmul, ← hL]
  ext i j
  simp

private lemma isUnit_of_mul_transpose_eq_posDef [DecidableEq ι] {H A : Matrix ι ι ℝ}
    (hH : H * Hᵀ = A) (hA : A.PosDef) : IsUnit H := by
  have hdet : H.det ≠ 0 := by
    intro h0
    have hAdet : A.det = 0 := by rw [← hH, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
    exact hA.det_pos.ne' hAdet
  exact (Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Every positive-radius Mahalanobis ball with positive definite precision matrix `A` is an
affine ellipsoid (`Convex.IsEllipsoid`). -/
theorem isEllipsoid_mahalanobisBall {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) :
    Convex.IsEllipsoid (mahalanobisBall r c A) := by
  classical
  let P : Matrix ι ι ℝ := r ^ 2 • A⁻¹
  have hP : P.PosDef := hA.inv.smul (sq_pos_of_pos hr)
  obtain ⟨E, hE⟩ := exists_factor_mul_transpose_self_posDef hP
  have hEu : IsUnit E := isUnit_of_mul_transpose_eq_posDef hE hP
  let _ : Invertible E := hEu.invertible
  let T : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    { E.toEuclideanLin with
      invFun := E⁻¹.toEuclideanLin
      left_inv := fun u ↦ by
        change E⁻¹.toEuclideanLin (E.toEuclideanLin u) = u
        rw [← Matrix.mul_toEuclideanLin_apply, Matrix.inv_mul_of_invertible,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      right_inv := fun u ↦ by
        change E.toEuclideanLin (E⁻¹.toEuclideanLin u) = u
        rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_inv_of_invertible,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] }
  rw [mahalanobisBall_eq_quadraticEllipsoid hA hr,
    Matrix.quadraticEllipsoid_eq_factorizedEllipsoid c hP hE.symm,
    Matrix.factorizedEllipsoid_def]
  refine Convex.isEllipsoid_iff_exists_linearEquiv_add.mpr ⟨T, c, ?_⟩
  congr 1
  funext u
  exact add_comm c (E.toEuclideanLin u)

/-- Every Mahalanobis ball with positive definite precision matrix `A` is convex. -/
theorem convex_mahalanobisBall {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ ι} (r : ℝ) : Convex ℝ (mahalanobisBall r c A) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have heq : mahalanobisBall r c A = mahalanobisBall (-r) c A := by
      ext x
      simp
    rw [heq]
    exact (isEllipsoid_mahalanobisBall hA (neg_pos.mpr hr)).convex
  · rw [mahalanobisBall_zero_eq_singleton hA]
    exact convex_singleton c
  · exact (isEllipsoid_mahalanobisBall hA hr).convex

/-- Every Mahalanobis ball `PaperLib.EuclideanSpace.mahalanobisBall r c A` is closed. -/
theorem isClosed_mahalanobisBall (c : EuclideanSpace ℝ ι) (r : ℝ) (A : Matrix ι ι ℝ) :
    IsClosed (mahalanobisBall r c A) := by
  classical
  rw [mahalanobisBall_def]
  simp_rw [mahalanobisNormSq_eq_inner]
  have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ ⟪x - c, A.toEuclideanLin (x - c)⟫_ℝ :=
    (continuous_id.sub continuous_const).inner
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  exact isClosed_le hcont continuous_const

/-- Every Mahalanobis ball with positive definite precision matrix `A` is compact. -/
theorem isCompact_mahalanobisBall {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (r : ℝ) (c : EuclideanSpace ℝ ι) : IsCompact (mahalanobisBall r c A) := by
  classical
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have heq : mahalanobisBall r c A = mahalanobisBall (-r) c A := by
      ext x
      simp
    rw [heq, mahalanobisBall_eq_quadraticEllipsoid hA (neg_pos.mpr hr)]
    exact Matrix.isCompact_quadraticEllipsoid c (hA.inv.smul (sq_pos_of_pos (neg_pos.mpr hr)))
  · rw [mahalanobisBall_zero_eq_singleton hA]
    exact isCompact_singleton
  · rw [mahalanobisBall_eq_quadraticEllipsoid hA hr]
    exact Matrix.isCompact_quadraticEllipsoid c (hA.inv.smul (sq_pos_of_pos hr))

/-- Whitened squared Euclidean norm identity: if `H * Hᵀ = A`, then
`mahalanobisNormSq A z = ‖Hᵀ.toEuclideanLin z‖ ^ 2`. -/
theorem mahalanobisNormSq_eq_norm_sq_transpose [DecidableEq ι] {H A : Matrix ι ι ℝ}
    (hH : H * Hᵀ = A) (z : EuclideanSpace ℝ ι) :
    mahalanobisNormSq A z = ‖Hᵀ.toEuclideanLin z‖ ^ 2 := by
  have hHT : (Hᵀ)ᵀ * Hᵀ = A := by rw [Matrix.transpose_transpose, hH]
  rw [mahalanobisNormSq_eq_inner, ← hHT, Matrix.inner_transpose_mul_self_toEuclideanLin]

/-- Whitened Euclidean norm identity: if `H * Hᵀ = A`, then
`mahalanobisNorm A z = ‖Hᵀ.toEuclideanLin z‖`. -/
theorem mahalanobisNorm_eq_norm_transpose [DecidableEq ι] {H A : Matrix ι ι ℝ}
    (hH : H * Hᵀ = A) (z : EuclideanSpace ℝ ι) :
    mahalanobisNorm A z = ‖Hᵀ.toEuclideanLin z‖ := by
  rw [mahalanobisNorm_def, mahalanobisNormSq_eq_norm_sq_transpose hH z,
    Real.sqrt_sq (norm_nonneg _)]

/-- Whitened ball membership equivalence: if `H * Hᵀ = A` and `0 ≤ r`, then
`x ∈ mahalanobisBall r c A ↔ ‖Hᵀ.toEuclideanLin (x - c)‖ ≤ r`. -/
theorem mem_mahalanobisBall_iff_norm_transpose_le [DecidableEq ι] {H A : Matrix ι ι ℝ}
    (hH : H * Hᵀ = A) {r : ℝ} (hr : 0 ≤ r) (x c : EuclideanSpace ℝ ι) :
    x ∈ mahalanobisBall r c A ↔ ‖Hᵀ.toEuclideanLin (x - c)‖ ≤ r := by
  rw [mem_mahalanobisBall_iff, mahalanobisNormSq_eq_norm_sq_transpose hH (x - c),
    sq_le_sq₀ (norm_nonneg _) hr]

/-- **Convexity of the Mahalanobis epigraph cone**: for positive definite `A`, the cone
`{(r, x) | 0 ≤ r ∧ x ∈ mahalanobisBall r c A}` is convex in `ℝ × EuclideanSpace ℝ ι`. -/
theorem convex_mahalanobisCone {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) :
    Convex ℝ {p : ℝ × EuclideanSpace ℝ ι | 0 ≤ p.1 ∧ p.2 ∈ mahalanobisBall p.1 c A} := by
  rintro ⟨r₁, x₁⟩ ⟨hr₁, hx₁⟩ ⟨r₂, x₂⟩ ⟨hr₂, hx₂⟩ a b ha hb hab
  have hr : 0 ≤ a • r₁ + b • r₂ := by
    rw [smul_eq_mul, smul_eq_mul]
    positivity
  refine ⟨hr, ?_⟩
  change a • x₁ + b • x₂ ∈ mahalanobisBall (a • r₁ + b • r₂) c A
  rw [mem_mahalanobisBall_iff_norm_le hA.posSemidef hr]
  have hsub : a • x₁ + b • x₂ - c = a • (x₁ - c) + b • (x₂ - c) := by
    calc a • x₁ + b • x₂ - c
        = a • x₁ + b • x₂ - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x₁ - c) + b • (x₂ - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]
  have hn₁ : mahalanobisNorm A (x₁ - c) ≤ r₁ :=
    (mem_mahalanobisBall_iff_norm_le hA.posSemidef hr₁).mp hx₁
  have hn₂ : mahalanobisNorm A (x₂ - c) ≤ r₂ :=
    (mem_mahalanobisBall_iff_norm_le hA.posSemidef hr₂).mp hx₂
  calc mahalanobisNorm A (a • (x₁ - c) + b • (x₂ - c))
      ≤ mahalanobisNorm A (a • (x₁ - c)) + mahalanobisNorm A (b • (x₂ - c)) :=
        mahalanobisNorm_add_le hA _ _
    _ = a * mahalanobisNorm A (x₁ - c) + b * mahalanobisNorm A (x₂ - c) := by
        rw [mahalanobisNorm_smul, mahalanobisNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r₁ + b * r₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hn₁ ha) (mul_le_mul_of_nonneg_left hn₂ hb)
    _ = a • r₁ + b • r₂ := rfl

/-- **Lebesgue volume of a precision-matrix Mahalanobis ball**: for positive definite `A`,
center `c`, and `0 ≤ r`, `volume.real (mahalanobisBall r c A)` equals
`(r ^ Fintype.card ι / √A.det) * volume.real (closedBall 0 1)`. -/
theorem volume_real_mahalanobisBall [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (mahalanobisBall r c A) =
      (r ^ Fintype.card ι / √A.det) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [mahalanobisBall_zero_eq_singleton hA]
    by_cases hι : IsEmpty ι
    · have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero
      have hdet : A.det = 1 := Matrix.det_isEmpty
      have hc_univ : ({c} : Set (EuclideanSpace ℝ ι)) = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y c
      have hb_univ : Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ by
          rw [Subsingleton.elim y 0]
          exact Metric.mem_closedBall_self zero_le_one
      rw [hcard, pow_zero, hdet, Real.sqrt_one, div_one, one_mul, hc_univ, hb_univ]
    · have : Nonempty ι := not_isEmpty_iff.mp hι
      have hcard : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
      rw [zero_pow hcard, zero_div, zero_mul, ← Metric.closedBall_zero (x := c), measureReal_def,
        _root_.EuclideanSpace.volume_closedBall ι c 0, ENNReal.ofReal_zero, zero_pow hcard,
        zero_mul, ENNReal.toReal_zero]
  · obtain ⟨H, hH⟩ := exists_factor_mul_transpose_self_posDef hA
    let E : Matrix ι ι ℝ := r • (Hᵀ)⁻¹
    have hE : r ^ 2 • A⁻¹ = E * Eᵀ := by
      rw [Matrix.transpose_smul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, ← Matrix.mul_inv_rev, hH]
    have hP : (r ^ 2 • A⁻¹).PosDef := hA.inv.smul (sq_pos_of_pos hr_pos)
    have hball_eq : mahalanobisBall r c A =
        c +ᵥ (E.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ ι) 1) := by
      rw [mahalanobisBall_eq_quadraticEllipsoid hA hr_pos,
        Matrix.quadraticEllipsoid_eq_factorizedEllipsoid c hP hE, Matrix.factorizedEllipsoid_def]
      ext y
      simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_vadd_set,
        vadd_eq_add]
      exact ⟨fun ⟨u, hu, huy⟩ ↦ ⟨E.toEuclideanLin u, ⟨u, hu, rfl⟩,
          by rw [← huy, add_comm]⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, huy⟩ ↦ ⟨u, hu, by rw [← huy, add_comm]⟩⟩
    rw [hball_eq, measureReal_def, measure_vadd]
    change (volume ((E.toEuclideanLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ''
        Metric.closedBall (0 : EuclideanSpace ℝ ι) 1)).toReal = _
    rw [volume.addHaar_image_linearMap
        (E.toEuclideanLin : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def,
      Matrix.toEuclideanLin, LinearMap.det_toLpLin]
    congr 1
    have hHdet_sq : A.det = H.det ^ 2 := by
      rw [← hH, Matrix.det_mul, Matrix.det_transpose, sq]
    have hsqrt : √A.det = |H.det| := by
      rw [hHdet_sq, Real.sqrt_sq_eq_abs]
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv,
      abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _), abs_inv, ← div_eq_mul_inv, hsqrt]

end MahalanobisBall

/-! ### Concrete `Fin 2` Positive and Negative Examples -/

section Fin2Examples

-- Concrete `Fin 2` anisotropic Mahalanobis ball example: for `A = diag(4, 1)`, the unit
-- vectors `x₁ = (0, 1)` and `x₂ = (1, 0)` satisfy `‖x₁‖ = ‖x₂‖`, `x₁ ∈ mahalanobisBall 1 0 A`,
-- `x₂ ∉ mahalanobisBall 1 0 A`, and `volume.real (mahalanobisBall 1 0 A)` equals half the
-- unit-disk area.
example :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧ ‖x₁‖ = ‖x₂‖ ∧ x₁ ∈ mahalanobisBall 1 0 A ∧
        x₂ ∉ mahalanobisBall 1 0 A ∧
        volume.real (mahalanobisBall 1 0 A) =
          (1 / 2 : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (4 : ℝ) else 1)
  let x₁ : EuclideanSpace ℝ (Fin 2) := _root_.EuclideanSpace.single 1 (1 : ℝ)
  let x₂ : EuclideanSpace ℝ (Fin 2) := _root_.EuclideanSpace.single 0 (1 : ℝ)
  have hA : A.PosDef := Matrix.PosDef.diagonal fun k ↦ by
    fin_cases k
    all_goals norm_num
  have hnorm : ‖x₁‖ = ‖x₂‖ := by simp [x₁, x₂]
  have hx₁ : x₁ ∈ mahalanobisBall 1 0 A := by
    rw [mem_mahalanobisBall_iff, mahalanobisNormSq_def]
    simp [x₁, A, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hx₂ : x₂ ∉ mahalanobisBall 1 0 A := by
    rw [mem_mahalanobisBall_iff, mahalanobisNormSq_def]
    simp [x₂, A, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hvol : volume.real (mahalanobisBall 1 0 A) =
      (1 / 2 : ℝ) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [volume_real_mahalanobisBall hA 0 zero_le_one, Fintype.card_fin, one_pow]
    have hdet : A.det = 4 := by simp [A, Matrix.det_diagonal]
    rw [hdet, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨A, x₁, x₂, hA, hnorm, hx₁, hx₂, hvol⟩

-- Concrete `Fin 2` symmetric indefinite example showing that without positive semidefiniteness
-- `mahalanobisNormSq` can be strictly negative and `mahalanobisBall 0 0 B` need not collapse to
-- `{0}`.
example :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      B.IsSymm ∧ mahalanobisNormSq B z < 0 ∧ z ≠ 0 ∧ z ∈ mahalanobisBall 0 0 B := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else -1)
  let z : EuclideanSpace ℝ (Fin 2) := _root_.EuclideanSpace.single 1 (1 : ℝ)
  have hB : B.IsSymm := Matrix.isSymm_diagonal _
  have hneg : mahalanobisNormSq B z < 0 := by
    rw [mahalanobisNormSq_def]
    simp [z, B, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hz : z ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [z] at h1
  have hball : z ∈ mahalanobisBall 0 0 B := by
    rw [mem_mahalanobisBall_iff, sub_zero, zero_pow two_ne_zero]
    exact hneg.le
  exact ⟨B, z, hB, hneg, hz, hball⟩

end Fin2Examples

end PaperLib.EuclideanSpace
