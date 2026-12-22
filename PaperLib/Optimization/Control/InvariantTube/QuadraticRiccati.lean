/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Quadratic Forms on Euclidean Space and Positive-Definite Stabilizing DARE Theory

This module develops real matrix quadratic forms `PaperLib.Matrix.quadForm` on
`EuclideanSpace ℝ n` together with their calculus, convexity, and positive-definite stabilizing
discrete-time algebraic Riccati equation (DARE) theory. All results are proved under standard Lean
axioms:

1. **Quadratic forms on `EuclideanSpace ℝ n`**: definition `PaperLib.Matrix.quadForm`, bridges to
   `Matrix.toQuadraticForm'` and `dotProduct`, algebraic linearity (`0`, `-`, `+`, `•`),
   semidefinite/definite positivity and uniform quadratic bounds via
   `TauCeti.exists_uniform_quadratic_bounds`, Fréchet derivative, gradient, arbitrary-order
   `ContDiff ℝ k`, `ConvexOn`, and `StrongConvexOn` (including empty index types `IsEmpty n`),
   as well as separable sums on `EuclideanSpace ℝ (n ⊕ m)`.
2. **Stabilizing DARE under `Q.PosDef`, `R.PosDef`, and `IsStabilizable`**: observability from
   full-rank Gram factorizations `Q = Lᵀ * L`, existence and uniqueness of the stabilizing DARE
   solution `PaperLib.Matrix.existsUnique_isStabilizingDARE_of_posDef`, strict positive definiteness
   `PaperLib.Matrix.posDef_of_isStabilizingDARE`, closed-loop Lyapunov identity
   `PaperLib.Matrix.closedLoop_lyapunov_eq_of_isStabilizingDARE`, and one-step terminal-cost
   cancellation `PaperLib.Matrix.quadForm_dare_one_step_eq_zero`.
3. **Concrete `Fin 2` witnesses**: positive golden-ratio DARE and `2`-strong-convexity witness
   alongside negative semidefinite-not-definite and indefinite nonconvex witnesses.

## Main definitions

- `PaperLib.Matrix.quadForm`: real quadratic form `⟪x, Q x⟫_ℝ` on `EuclideanSpace ℝ n`.

## Main results

- `PaperLib.Matrix.quadForm_def`, `PaperLib.Matrix.quadForm_apply`,
  `PaperLib.Matrix.quadForm_eq_toQuadraticForm'`, `PaperLib.Matrix.quadForm_eq_dotProduct`,
  `PaperLib.Matrix.quadForm_zero`, `PaperLib.Matrix.quadForm_neg`,
  `PaperLib.Matrix.quadForm_add`, `PaperLib.Matrix.quadForm_smul`,
  `PaperLib.Matrix.quadForm_sub`, `PaperLib.Matrix.quadForm_transpose`,
  `PaperLib.Matrix.quadForm_transpose_mul_mul`, `PaperLib.Matrix.quadForm_nonneg`,
  `PaperLib.Matrix.quadForm_pos`, `PaperLib.Matrix.quadForm_eq_zero_iff`,
  `PaperLib.Matrix.exists_pos_mul_norm_sq_le_quadForm`,
  `PaperLib.Matrix.exists_quadForm_le_pos_mul_norm_sq`.
- `PaperLib.Matrix.hasFDerivAt_quadForm_sub`, `PaperLib.Matrix.hasGradientAt_quadForm_sub`,
  `PaperLib.Matrix.contDiff_quadForm_sub`, `PaperLib.Matrix.convexOn_quadForm_sub`,
  `PaperLib.Matrix.strongConvexOn_quadForm_sub`, `PaperLib.Matrix.quadForm_fromBlocks`,
  `PaperLib.Matrix.hasGradientAt_quadForm_sum`, `PaperLib.Matrix.contDiff_quadForm_sum`,
  `PaperLib.Matrix.strongConvexOn_quadForm_sum`.
- `PaperLib.Matrix.isObservable_of_transpose_mul_self_posDef`,
  `PaperLib.Matrix.existsUnique_isStabilizingDARE_of_posDef`,
  `PaperLib.Matrix.posDef_of_isStabilizingDARE`,
  `PaperLib.Matrix.closedLoop_lyapunov_eq_of_isStabilizingDARE`,
  `PaperLib.Matrix.quadForm_dare_one_step_eq_zero`.
- `PaperLib.Matrix.goldenRatio_dare_quadForm_witness_fin_two`,
  `PaperLib.Matrix.not_strongConvexOn_quadForm_diagonal_fin_two`,
  `PaperLib.Matrix.not_convexOn_quadForm_diagonal_fin_two`.

## References

- F. Borrelli, A. Bemporad, and M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, `doi:10.1017/9781139061759`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511810817`.
- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, `doi:10.1137/1.9781611970777`.
- D. A. Bini, B. Iannazzo, and B. Meini, *Numerical Solution of Algebraic Riccati Equations*,
  SIAM, 2011, `doi:10.1137/1.9781611972092`.
- D. Q. Mayne, M. M. Seron, and S. V. Raković, *Robust model predictive control of constrained
  linear systems with bounded disturbances*, Automatica 41 (2005), 219–224,
  `doi:10.1016/j.automatica.2004.08.019`.
* Dinesh Patra, Tanish Jain, Ashish R. Hota, *Robust Receding Horizon Games with Additive
  Uncertainty*, arXiv:2607.04213 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.Matrix
open scoped Matrix RealInnerProductSpace

namespace PaperLib.Matrix

/-! ### Part 1: Quadratic forms on Euclidean space -/

section QuadFormBasic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real quadratic form `⟪x, Q x⟫_ℝ` attached to a square matrix `Q : Matrix n n ℝ` on
`EuclideanSpace ℝ n`. -/
@[expose]
noncomputable def quadForm (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  inner ℝ x (Q.toEuclideanLin x)

/-- Definitional function equality for `PaperLib.Matrix.quadForm`. -/
theorem quadForm_def (Q : Matrix n n ℝ) :
    quadForm Q = fun x ↦ inner ℝ x (Q.toEuclideanLin x) := rfl

/-- Evaluation formula for `PaperLib.Matrix.quadForm`. -/
@[simp, grind =]
lemma quadForm_apply (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm Q x = inner ℝ x (Q.toEuclideanLin x) := rfl

/-- Equivalence between `PaperLib.Matrix.quadForm Q x` and Mathlib's `Q.toQuadraticForm' x`. -/
theorem quadForm_eq_toQuadraticForm' (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm Q x = Q.toQuadraticForm' x := by
  rw [quadForm_apply, toQuadraticForm'_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]

/-- Dot-product expression `x ⬝ᵥ (Q *ᵥ x)` for `PaperLib.Matrix.quadForm Q x`. -/
theorem quadForm_eq_dotProduct (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm Q x = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  rw [quadForm_eq_toQuadraticForm', toQuadraticForm'_apply]

/-- Quadratic form of the zero matrix vanishes identically. -/
lemma quadForm_zero (x : EuclideanSpace ℝ n) :
    quadForm (0 : Matrix n n ℝ) x = 0 := by
  simp [quadForm_apply]

/-- Quadratic form of `-Q` is the negation of `PaperLib.Matrix.quadForm Q`. -/
lemma quadForm_neg (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (-Q) x = -quadForm Q x := by
  simp [quadForm_apply]

/-- Additivity of `PaperLib.Matrix.quadForm` in the matrix argument. -/
lemma quadForm_add (Q₁ Q₂ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (Q₁ + Q₂) x = quadForm Q₁ x + quadForm Q₂ x := by
  simp [quadForm_apply, inner_add_right]

/-- Scalar homogeneity of `PaperLib.Matrix.quadForm` in the matrix argument. -/
lemma quadForm_smul (c : ℝ) (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (c • Q) x = c * quadForm Q x := by
  simp [quadForm_apply, real_inner_smul_right]

/-- Subtractivity of `PaperLib.Matrix.quadForm` in the matrix argument. -/
theorem quadForm_sub (Q₁ Q₂ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (Q₁ - Q₂) x = quadForm Q₁ x - quadForm Q₂ x := by
  rw [sub_eq_add_neg, quadForm_add, quadForm_neg, sub_eq_add_neg]

/-- Transposition preserves `PaperLib.Matrix.quadForm`. -/
theorem quadForm_transpose (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm Qᵀ x = quadForm Q x := by
  rw [quadForm_apply, inner_toEuclideanLin_eq_inner_transpose, transpose_transpose,
    real_inner_comm, quadForm_apply]

/-- Congruence identity `quadForm (Mᵀ * S * M) x = quadForm S (M.toEuclideanLin x)`. -/
theorem quadForm_transpose_mul_mul {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (Mᵀ * S * M) x = quadForm S (M.toEuclideanLin x) := by
  rw [quadForm_apply, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply,
    inner_toEuclideanLin_eq_inner_transpose, transpose_transpose, quadForm_apply]

/-- Nonnegativity of `PaperLib.Matrix.quadForm Q` for positive semidefinite `Q`. -/
theorem quadForm_nonneg {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ n) :
    0 ≤ quadForm Q x := by
  rw [quadForm_eq_dotProduct]
  simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `PaperLib.Matrix.quadForm Q x` for positive definite `Q` and `x ≠ 0`. -/
theorem quadForm_pos {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    0 < quadForm Q x := by
  rw [quadForm_eq_dotProduct]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hx'

/-- Definiteness characterization `quadForm Q x = 0 ↔ x = 0` for positive definite `Q`. -/
theorem quadForm_eq_zero_iff {Q : Matrix n n ℝ} (hQ : Q.PosDef) (x : EuclideanSpace ℝ n) :
    quadForm Q x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ by_contra fun hx ↦ (quadForm_pos hQ hx).ne' h, fun h ↦ ?_⟩
  simp [h]

/-- Uniform positive lower quadratic bound for any positive definite matrix `Q`, including
empty index types `IsEmpty n`. -/
theorem exists_pos_mul_norm_sq_le_quadForm {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ a > 0, ∀ x : EuclideanSpace ℝ n, a * ‖x‖ ^ 2 ≤ quadForm Q x := by
  obtain ⟨a, _, ha, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  refine ⟨a, ha, fun x ↦ ?_⟩
  rw [quadForm_eq_toQuadraticForm']
  exact (hbds () x).1

/-- Uniform positive upper quadratic bound for any positive definite matrix `Q`. -/
theorem exists_quadForm_le_pos_mul_norm_sq {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ b > 0, ∀ x : EuclideanSpace ℝ n, quadForm Q x ≤ b * ‖x‖ ^ 2 := by
  obtain ⟨_, b, _, hb, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  refine ⟨b, hb, fun x ↦ ?_⟩
  rw [quadForm_eq_toQuadraticForm']
  exact (hbds () x).2

end QuadFormBasic

section QuadFormCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma quadForm_sub_convex_comb_eq {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x₀ x y : EuclideanSpace ℝ n) {a b : ℝ} (hab : a + b = 1) :
    a * quadForm Q (x - x₀) + b * quadForm Q (y - x₀) - quadForm Q ((a • x + b • y) - x₀) =
      a * b * quadForm Q (x - y) := by
  let u : EuclideanSpace ℝ n := x - x₀
  let v : EuclideanSpace ℝ n := y - x₀
  have hcomb : (a • x + b • y) - x₀ = a • u + b • v := by
    calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • u + b • v := by
        dsimp only [u, v]
        rw [add_smul, smul_sub, smul_sub]
        abel
  have huv : u - v = x - y := by
    dsimp only [u, v]
    abel
  have hlin : quadForm Q (a • u + b • v) =
      a ^ 2 * quadForm Q u + 2 * a * b * inner ℝ u (Q.toEuclideanLin v) +
        b ^ 2 * quadForm Q v := by
    simp only [quadForm_apply, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      inner_toEuclideanLin_comm_of_isSymm hQ v u]
    ring
  have hdiff : quadForm Q (u - v) =
      quadForm Q u - 2 * inner ℝ u (Q.toEuclideanLin v) + quadForm Q v := by
    simpa only [quadForm_apply] using inner_sub_toEuclideanLin_sub_of_isSymm hQ u v
  rw [hcomb, hlin, ← huv, hdiff]
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  rw [ha]
  ring

private lemma strongConvexOn_quadForm_sub_of_forall_le {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {c : ℝ} (hc : ∀ z : EuclideanSpace ℝ n, c * ‖z‖ ^ 2 ≤ quadForm Q z)
    (x₀ : EuclideanSpace ℝ n) :
    StrongConvexOn Set.univ (2 * c) (fun x ↦ quadForm Q (x - x₀)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb := quadForm_sub_convex_comb_eq hQ x₀ x y hab
  have hbound : (2 * c) / 2 * ‖x - y‖ ^ 2 ≤ quadForm Q (x - y) := by
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hc (x - y)
  have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg ha hb)
  dsimp only
  simp only [smul_eq_mul]
  linarith

/-- Fréchet derivative of `x ↦ PaperLib.Matrix.quadForm Q (x - x₀)` for symmetric `Q`. -/
theorem hasFDerivAt_quadForm_sub {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x₀ x : EuclideanSpace ℝ n) :
    HasFDerivAt (fun y ↦ quadForm Q (y - x₀))
      ((2 : ℝ) • innerSL ℝ (Q.toEuclideanLin (x - x₀))) x := by
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Q.toEuclideanLin.toContinuousLinearMap
  have hdiff : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ Q.toEuclideanLin (y - x₀)) L x := by
    simpa [L, Function.comp_def] using L.hasFDerivAt.comp x hdiff
  refine (hdiff.inner ℝ hL).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, L, LinearMap.coe_toContinuousLinearMap',
    smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_toEuclideanLin_comm_of_isSymm hQ (x - x₀) v, real_inner_comm]
  ring

/-- Gradient of `x ↦ PaperLib.Matrix.quadForm Q (x - x₀)` for symmetric `Q`. -/
theorem hasGradientAt_quadForm_sub {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (x₀ x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y ↦ quadForm Q (y - x₀)) ((2 : ℝ) • Q.toEuclideanLin (x - x₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_quadForm_sub hQ x₀ x).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, real_inner_smul_left]

/-- Arbitrary-order smoothness `ContDiff ℝ k` of `x ↦ PaperLib.Matrix.quadForm Q (x - x₀)` for
any `k : WithTop ℕ∞` and any matrix `Q`. -/
theorem contDiff_quadForm_sub (k : WithTop ℕ∞) (Q : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) :
    ContDiff ℝ k (fun x ↦ quadForm Q (x - x₀)) := by
  have hsub : ContDiff ℝ k (fun x : EuclideanSpace ℝ n ↦ x - x₀) :=
    contDiff_id.sub contDiff_const
  exact hsub.inner ℝ (Q.toEuclideanLin.toContinuousLinearMap.contDiff.comp hsub)

/-- Convexity of `x ↦ PaperLib.Matrix.quadForm Q (x - x₀)` on `Set.univ` for positive
semidefinite `Q`. -/
theorem convexOn_quadForm_sub {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (x₀ : EuclideanSpace ℝ n) :
    ConvexOn ℝ Set.univ (fun x ↦ quadForm Q (x - x₀)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb := quadForm_sub_convex_comb_eq (isHermitian_iff_isSymm.mp hQ.isHermitian) x₀ x y hab
  have hnn : 0 ≤ a * b * quadForm Q (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg hQ (x - y))
  simp only [smul_eq_mul]
  linarith

/-- Strong convexity of `x ↦ PaperLib.Matrix.quadForm Q (x - x₀)` on `Set.univ` for positive
definite `Q`, holding uniformly across all finite index types `n` including `IsEmpty n`. -/
theorem strongConvexOn_quadForm_sub {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (x₀ : EuclideanSpace ℝ n) :
    ∃ m > 0, StrongConvexOn Set.univ m (fun x ↦ quadForm Q (x - x₀)) := by
  obtain ⟨a, ha, hle⟩ := exists_pos_mul_norm_sq_le_quadForm hQ
  exact ⟨2 * a, by linarith,
    strongConvexOn_quadForm_sub_of_forall_le (isHermitian_iff_isSymm.mp hQ.isHermitian) hle x₀⟩

end QuadFormCalculus

private lemma posDef_fromBlocks_diag {n m : Type*} [Finite n] [Finite m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) :
    (fromBlocks Q 0 0 R).PosDef := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  classical
  refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.fromBlocks hQ.1 (by simp) hR.1) fun z hz ↦ ?_
  have hsplit : star z ⬝ᵥ (fromBlocks Q 0 0 R *ᵥ z) =
      (z ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (R *ᵥ (z ∘ Sum.inr)) := by
    rw [← Sum.elim_comp_inl_inr z, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, Function.comp_def, star_trivial,
      sumElim_dotProduct_sumElim]
    simp
  rw [hsplit]
  have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (z ∘ Sum.inl)) := by
    simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
  have h2 : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (R *ᵥ (z ∘ Sum.inr)) := by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
  by_cases hl : z ∘ Sum.inl = 0
  · have hr : z ∘ Sum.inr ≠ 0 := by
      intro hr
      apply hz
      ext i
      rcases i with i | j
      · exact congrFun hl i
      · exact congrFun hr j
    exact add_pos_of_nonneg_of_pos h1
      (by simpa only [star_trivial] using hR.dotProduct_mulVec_pos hr)
  · exact add_pos_of_pos_of_nonneg
      (by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hl) h2

section QuadFormSeparableSum

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Decomposition of the block-diagonal quadratic form
`PaperLib.Matrix.quadForm (Matrix.fromBlocks Q 0 0 R)` on `EuclideanSpace ℝ (n ⊕ m)` into the
separable sum over `(EuclideanSpace.sumEquivProd x).1` and
`(EuclideanSpace.sumEquivProd x).2`. -/
theorem quadForm_fromBlocks (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : EuclideanSpace ℝ (n ⊕ m)) :
    quadForm (fromBlocks Q 0 0 R) x =
      quadForm Q (EuclideanSpace.sumEquivProd x).1 +
        quadForm R (EuclideanSpace.sumEquivProd x).2 := by
  rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct, quadForm_eq_dotProduct]
  have hof : x.ofLp = Sum.elim (EuclideanSpace.sumEquivProd x).1.ofLp
      (EuclideanSpace.sumEquivProd x).2.ofLp := by
    ext i
    rcases i with i | j <;> rfl
  rw [hof]
  simp [fromBlocks_mulVec, sumElim_dotProduct_sumElim]

private lemma quadForm_sum_eq_fromBlocks (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (s₀ : EuclideanSpace ℝ n) (v₀ : EuclideanSpace ℝ m) :
    (fun y : EuclideanSpace ℝ (n ⊕ m) ↦
      quadForm Q ((EuclideanSpace.sumEquivProd y).1 - s₀) +
        quadForm R ((EuclideanSpace.sumEquivProd y).2 - v₀)) =
      fun y ↦ quadForm (fromBlocks Q 0 0 R) (y - EuclideanSpace.sumEquivProd.symm (s₀, v₀)) := by
  ext y
  rw [quadForm_fromBlocks]
  simp

private lemma toEuclideanLin_fromBlocks_sub (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (s₀ : EuclideanSpace ℝ n) (v₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ (n ⊕ m)) :
    (fromBlocks Q 0 0 R).toEuclideanLin (x - EuclideanSpace.sumEquivProd.symm (s₀, v₀)) =
      EuclideanSpace.sumEquivProd.symm
        (Q.toEuclideanLin ((EuclideanSpace.sumEquivProd x).1 - s₀),
          R.toEuclideanLin ((EuclideanSpace.sumEquivProd x).2 - v₀)) := by
  have hy : (x - EuclideanSpace.sumEquivProd.symm (s₀, v₀)).ofLp =
      Sum.elim ((EuclideanSpace.sumEquivProd x).1 - s₀).ofLp
        ((EuclideanSpace.sumEquivProd x).2 - v₀).ofLp := by
    ext k
    rcases k with k | l <;> rfl
  ext i
  rw [toEuclideanLin, toLpLin_apply, hy]
  rcases i with i | j
  · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl]
    change (Q *ᵥ ((EuclideanSpace.sumEquivProd x).1 - s₀).ofLp) i =
      (Q.toEuclideanLin ((EuclideanSpace.sumEquivProd x).1 - s₀)) i
    rfl
  · simp only [fromBlocks_mulVec, zero_mulVec, zero_add, Sum.elim_inr]
    change (R *ᵥ ((EuclideanSpace.sumEquivProd x).2 - v₀).ofLp) j =
      (R.toEuclideanLin ((EuclideanSpace.sumEquivProd x).2 - v₀)) j
    rfl

/-- Gradient of the separable quadratic sum
`x ↦ PaperLib.Matrix.quadForm Q ((EuclideanSpace.sumEquivProd x).1 - s₀) +`
`PaperLib.Matrix.quadForm R ((EuclideanSpace.sumEquivProd x).2 - v₀)`
on `EuclideanSpace ℝ (n ⊕ m)` for symmetric `Q` and `R`. -/
theorem hasGradientAt_quadForm_sum {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (s₀ : EuclideanSpace ℝ n) (v₀ : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ (n ⊕ m)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (n ⊕ m) ↦
        quadForm Q ((EuclideanSpace.sumEquivProd y).1 - s₀) +
          quadForm R ((EuclideanSpace.sumEquivProd y).2 - v₀))
      (EuclideanSpace.sumEquivProd.symm
        ((2 : ℝ) • Q.toEuclideanLin ((EuclideanSpace.sumEquivProd x).1 - s₀),
          (2 : ℝ) • R.toEuclideanLin ((EuclideanSpace.sumEquivProd x).2 - v₀))) x := by
  have hgrad := hasGradientAt_quadForm_sub
    (IsSymm.fromBlocks hQ (transpose_zero : (0 : Matrix n m ℝ)ᵀ = (0 : Matrix m n ℝ)) hR)
    (EuclideanSpace.sumEquivProd.symm (s₀, v₀)) x
  have hgradEq :
      (2 : ℝ) • (fromBlocks Q 0 0 R).toEuclideanLin
          (x - EuclideanSpace.sumEquivProd.symm (s₀, v₀)) =
        EuclideanSpace.sumEquivProd.symm
          ((2 : ℝ) • Q.toEuclideanLin ((EuclideanSpace.sumEquivProd x).1 - s₀),
            (2 : ℝ) • R.toEuclideanLin ((EuclideanSpace.sumEquivProd x).2 - v₀)) := by
    rw [toEuclideanLin_fromBlocks_sub Q R s₀ v₀ x, ← map_smul, Prod.smul_mk]
  rwa [← quadForm_sum_eq_fromBlocks Q R s₀ v₀, hgradEq] at hgrad

/-- Arbitrary-order smoothness `ContDiff ℝ k` of the separable quadratic sum on
`EuclideanSpace ℝ (n ⊕ m)` for any `k : WithTop ℕ∞` and any matrices `Q, R`. -/
theorem contDiff_quadForm_sum (k : WithTop ℕ∞) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (s₀ : EuclideanSpace ℝ n) (v₀ : EuclideanSpace ℝ m) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (n ⊕ m) ↦
      quadForm Q ((EuclideanSpace.sumEquivProd x).1 - s₀) +
        quadForm R ((EuclideanSpace.sumEquivProd x).2 - v₀)) := by
  rw [quadForm_sum_eq_fromBlocks]
  exact contDiff_quadForm_sub k (fromBlocks Q 0 0 R) (EuclideanSpace.sumEquivProd.symm (s₀, v₀))

/-- Strong convexity on `Set.univ` of the separable quadratic sum on `EuclideanSpace ℝ (n ⊕ m)`
when `Q.PosDef` and `R.PosDef`. -/
theorem strongConvexOn_quadForm_sum {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (s₀ : EuclideanSpace ℝ n) (v₀ : EuclideanSpace ℝ m) :
    ∃ μ > 0, StrongConvexOn Set.univ μ (fun x : EuclideanSpace ℝ (n ⊕ m) ↦
      quadForm Q ((EuclideanSpace.sumEquivProd x).1 - s₀) +
        quadForm R ((EuclideanSpace.sumEquivProd x).2 - v₀)) := by
  rw [quadForm_sum_eq_fromBlocks]
  exact strongConvexOn_quadForm_sub (posDef_fromBlocks_diag hQ hR)
    (EuclideanSpace.sumEquivProd.symm (s₀, v₀))

end QuadFormSeparableSum

/-! ### Part 2: Stabilizing DARE under `Q.PosDef`, `R.PosDef`, and `IsStabilizable` -/

section StabilizingDAREPosDef

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- If `Q = Lᵀ * L` and `Q` is positive definite, then `(A, L)` is observable for every
state matrix `A : Matrix n n ℝ`. -/
theorem isObservable_of_transpose_mul_self_posDef [Fintype p]
    {A : Matrix n n ℝ} {Q : Matrix n n ℝ} {L : Matrix p n ℝ}
    (hQ : Q.PosDef) (hQL : Q = Lᵀ * L) :
    IsObservable A L := by
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  have hLx : L *ᵥ x = 0 := by simpa using hx 0
  have hQx : Q *ᵥ x = 0 := by rw [hQL, ← mulVec_mulVec, hLx, mulVec_zero]
  exact hQ.mulVec_injective (by simpa using hQx)

variable [Fintype m] [DecidableEq m]

/-- **Existence and uniqueness of the stabilizing DARE solution under `Q.PosDef`, `R.PosDef`, and
`IsStabilizable`**: without assuming any `LinearOrder` on `n`, positive definiteness of `Q`
provides a Gram factorization `Q = Lᵀ * L` with `(A, L)` observable (hence detectable). -/
theorem existsUnique_isStabilizingDARE_of_posDef
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : IsStabilizable A B) :
    ∃! P : Matrix n n ℝ, IsStabilizingDARE A B Q R P := by
  obtain ⟨L, hQL⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hQ.posSemidef
  rw [conjTranspose_eq_transpose_of_trivial] at hQL
  have hobs : IsObservable A L := isObservable_of_transpose_mul_self_posDef hQ hQL
  simpa only [← hQL] using existsUnique_isStabilizingDARE hR hstab hobs.isDetectable

/-- Any stabilizing DARE solution `P` under `Q.PosDef` and `R.PosDef` is strictly positive
definite (`P.PosDef`), since `P - Q = Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) ≥ 0`. -/
theorem posDef_of_isStabilizingDARE
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P) :
    P.PosDef := by
  obtain ⟨hP_psd, hdare, -⟩ := isStabilizingDARE_iff.mp hP
  let K := lqrGain A B R P
  have hstein := steinLinearMap_of_dare hQ.posSemidef hR hP_psd hdare
  rw [steinLinearMap_apply] at hstein
  have hsub : P - Q = Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) := by
    have h1 : P = Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) :=
      eq_add_of_sub_eq hstein
    conv_lhs => rw [h1]
    abel
  have hsub_psd : (P - Q).PosSemidef := by
    rw [hsub]
    have hK : (Kᵀ * R * K).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hR.posSemidef.conjTranspose_mul_mul_same K
    have hA : ((A - B * K)ᵀ * P * (A - B * K)).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hP_psd.conjTranspose_mul_mul_same (A - B * K)
    exact hK.add hA
  exact posDef_of_posDef_of_posSemidef_sub hQ hsub_psd

/-- Closed-loop Lyapunov identity and Schur stability for any stabilizing DARE solution `P` with
negated feedback gain `Kf = -lqrGain A B R P` and closed-loop matrix `Φf = A + B * Kf`. -/
theorem closedLoop_lyapunov_eq_of_isStabilizingDARE
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P) :
    let Kf := -lqrGain A B R P
    let Φf := A + B * Kf
    Φf = A - B * lqrGain A B R P ∧
      Φf.IsSchurStable ∧
      P = Q + Kfᵀ * R * Kf + Φfᵀ * P * Φf := by
  intro Kf Φf
  obtain ⟨hP_psd, hdare, hstab⟩ := isStabilizingDARE_iff.mp hP
  have hΦ : Φf = A - B * lqrGain A B R P := by
    dsimp only [Φf, Kf]
    rw [_root_.Matrix.mul_neg, sub_eq_add_neg]
  have hschur : Φf.IsSchurStable := by rwa [hΦ]
  have hj := riccatiStep_eq_joseph A B hQ hR hP_psd
  rw [hdare] at hj
  have hKeq : Kfᵀ * R * Kf = (lqrGain A B R P)ᵀ * R * lqrGain A B R P := by
    dsimp only [Kf]
    simp only [transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_neg, neg_neg]
  refine ⟨hΦ, hschur, ?_⟩
  rw [hΦ, hKeq]
  exact hj

/-- **Single-step terminal-cost Lyapunov cancellation**: along the steady-state affine terminal
law `v = vStar + Kf (s - sStar)` around `(sStar, vStar)` satisfying `A sStar + B vStar = sStar`,
the stage cost plus terminal-cost difference vanishes identically. -/
theorem quadForm_dare_one_step_eq_zero
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : IsStabilizingDARE A B Q R P)
    {sStar : EuclideanSpace ℝ n} {vStar : EuclideanSpace ℝ m}
    (hss : A.toEuclideanLin sStar + B.toEuclideanLin vStar = sStar) (s : EuclideanSpace ℝ n) :
    let Kf := -lqrGain A B R P
    let sPlus := A.toEuclideanLin s + B.toEuclideanLin (vStar + Kf.toEuclideanLin (s - sStar))
    quadForm Q (s - sStar) +
      quadForm R ((vStar + Kf.toEuclideanLin (s - sStar)) - vStar) +
      quadForm P (sPlus - sStar) - quadForm P (s - sStar) = 0 := by
  intro Kf sPlus
  let Φf := A + B * Kf
  have hlyap := (closedLoop_lyapunov_eq_of_isStabilizingDARE hQ hR hP).2.2
  have hstep : sPlus - sStar = Φf.toEuclideanLin (s - sStar) := by
    dsimp only [sPlus, Φf]
    calc A.toEuclideanLin s + B.toEuclideanLin (vStar + Kf.toEuclideanLin (s - sStar)) - sStar
        = A.toEuclideanLin s + B.toEuclideanLin (vStar + Kf.toEuclideanLin (s - sStar)) -
            (A.toEuclideanLin sStar + B.toEuclideanLin vStar) := by rw [hss]
      _ = (A.toEuclideanLin s - A.toEuclideanLin sStar) +
            (B.toEuclideanLin vStar + B.toEuclideanLin (Kf.toEuclideanLin (s - sStar)) -
              B.toEuclideanLin vStar) := by rw [map_add]; abel
      _ = A.toEuclideanLin (s - sStar) + (B * Kf).toEuclideanLin (s - sStar) := by
            rw [← map_sub, add_sub_cancel_left, mul_toEuclideanLin_apply]
      _ = (A + B * Kf).toEuclideanLin (s - sStar) := by
            rw [map_add, LinearMap.add_apply]
  rw [add_sub_cancel_left, hstep, ← quadForm_transpose_mul_mul Kf R (s - sStar),
    ← quadForm_transpose_mul_mul Φf P (s - sStar), ← quadForm_add, ← quadForm_add]
  have hPeq : Q + Kfᵀ * R * Kf + Φfᵀ * P * Φf = P := hlyap.symm
  rw [hPeq, sub_self]

end StabilizingDAREPosDef

/-! ### Part 3: Concrete witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- **Positive witness on `Fin 2`**: for `(A, B, Q, R) = (1, 1, 1, 1)`, the golden-ratio DARE
solution `((1 + √5) / 2) • 1` is positive definite (`PosDef`), satisfies the closed-loop
Lyapunov identity and Schur stability of
`PaperLib.Matrix.closedLoop_lyapunov_eq_of_isStabilizingDARE`, and
`PaperLib.Matrix.quadForm (1 : Matrix (Fin 2) (Fin 2) ℝ)` is `2`-strongly convex on
`Set.univ`. -/
theorem goldenRatio_dare_quadForm_witness_fin_two :
    let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := ((1 + √5) / 2 : ℝ) • One2
    let Kf := -lqrGain One2 One2 One2 P
    let Φf := One2 + One2 * Kf
    P.PosDef ∧
      Φf = One2 - One2 * lqrGain One2 One2 One2 P ∧
      Φf.IsSchurStable ∧
      P = One2 + Kfᵀ * One2 * Kf + Φfᵀ * P * Φf ∧
      StrongConvexOn Set.univ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ quadForm One2 x) := by
  intro One2 P Kf Φf
  have hdare : IsStabilizingDARE One2 One2 One2 One2 P :=
    isStabilizingDARE_goldenRatio_smul_one_fin_two
  have hP_pos : P.PosDef := posDef_of_isStabilizingDARE PosDef.one PosDef.one hdare
  obtain ⟨hΦ, hstab, hlyap⟩ :=
    closedLoop_lyapunov_eq_of_isStabilizingDARE PosDef.one.posSemidef PosDef.one hdare
  have hsc : StrongConvexOn Set.univ 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ quadForm One2 x) := by
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin 2), 1 * ‖z‖ ^ 2 ≤ quadForm One2 z := fun z ↦ by
      dsimp only [One2]
      rw [one_mul, quadForm_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq]
    simpa only [sub_zero, mul_one] using
      strongConvexOn_quadForm_sub_of_forall_le isSymm_one hnorm 0
  exact ⟨hP_pos, hΦ, hstab, hlyap, hsc⟩

/-- **First negative witness on `Fin 2`**: for `Q = Matrix.diagonal ![1, (0 : ℝ)]`, `Q` is
positive semidefinite but not positive definite, has a nonzero null vector `x ≠ 0` with
`PaperLib.Matrix.quadForm Q x = 0`, and `PaperLib.Matrix.quadForm Q` fails
`StrongConvexOn Set.univ m` for every `m > 0`. -/
theorem not_strongConvexOn_quadForm_diagonal_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.diagonal ![1, (0 : ℝ)]
    Q.PosSemidef ∧
      ¬ Q.PosDef ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧ quadForm Q x = 0) ∧
      ∀ m : ℝ, 0 < m → ¬ StrongConvexOn Set.univ m (fun x ↦ quadForm Q x) := by
  intro Q
  have hpsd : Q.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hnot_pd : ¬ Q.PosDef := by
    rw [posDef_diagonal_iff]
    intro h
    have h1 := h 1
    norm_num at h1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [e₁] at h1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hquad_e₁ : quadForm Q e₁ = 0 := by
    rw [quadForm_eq_dotProduct]
    simp [Q, e₁, dotProduct, mulVec_diagonal]
  have hnot_sc : ∀ m : ℝ, 0 < m → ¬ StrongConvexOn Set.univ m (fun x ↦ quadForm Q x) := by
    intro m hm hsc
    have hineq := hsc.2 (Set.mem_univ e₁) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : quadForm Q ((1 / 2 : ℝ) • e₁ + (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2))) =
        0 := by
      rw [smul_zero, add_zero, quadForm_apply, map_smul, inner_smul_left, inner_smul_right]
      have hquad0 : inner ℝ e₁ (Q.toEuclideanLin e₁) = 0 := by
        simpa [quadForm_apply] using hquad_e₁
      rw [hquad0]
      ring
    have hzero : quadForm Q (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp
    dsimp only at hineq
    rw [hmid, hquad_e₁, hzero, sub_zero, he₁_norm] at hineq
    norm_num at hineq
    linarith
  exact ⟨hpsd, hnot_pd, ⟨e₁, he₁_ne, hquad_e₁⟩, hnot_sc⟩

/-- **Second negative witness on `Fin 2`**: for the indefinite diagonal matrix
`Q = Matrix.diagonal ![1, (-1 : ℝ)]`, `Q` is symmetric but not positive semidefinite, and
`PaperLib.Matrix.quadForm Q` is not convex on `Set.univ`. -/
theorem not_convexOn_quadForm_diagonal_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.diagonal ![1, (-1 : ℝ)]
    Q.IsSymm ∧
      ¬ Q.PosSemidef ∧
      ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ quadForm Q x) := by
  intro Q
  have hsymm : Q.IsSymm := isSymm_diagonal _
  have hnot_psd : ¬ Q.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro h
    have h1 := h 1
    norm_num at h1
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ quadForm Q x) := by
    intro hconv
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hineq := hconv.2 (Set.mem_univ e₁) (Set.mem_univ (-e₁))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : ((1 / 2 : ℝ) • e₁ + (1 / 2 : ℝ) • (-e₁)) = 0 := by
      rw [smul_neg, ← sub_eq_add_neg, sub_self]
    have hquad_e₁ : quadForm Q e₁ = -1 := by
      rw [quadForm_eq_dotProduct]
      simp [Q, e₁, dotProduct, mulVec_diagonal]
    have hquad_neg : quadForm Q (-e₁) = -1 := by
      rw [quadForm_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      simpa [quadForm_apply] using hquad_e₁
    have hquad_zero : quadForm Q (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp
    dsimp only at hineq
    rw [hmid, hquad_zero, hquad_e₁, hquad_neg] at hineq
    norm_num at hineq
  exact ⟨hsymm, hnot_psd, hnot_conv⟩

end FinTwoWitnesses

end PaperLib.Matrix
