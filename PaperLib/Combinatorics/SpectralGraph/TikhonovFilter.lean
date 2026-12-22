/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Tikhonov Graph Filtering, Neumann Polynomial Approximation, and Multi-View Decoupling

This module develops the linear-algebraic and operator-norm foundations of Tikhonov-regularized
graph signal filtering, truncated Neumann series approximation, and multi-view convex-combination
decoupling for positive semidefinite matrices $0 \preceq P \preceq I$ and $0 \preceq L \preceq I$:

1. **Smoothness-regularized quadratic minimization**: the Tikhonov objective
   `Matrix.smoothnessObj` and closed-form candidate `Matrix.smoothnessMinimizer`, completion of
   squares (`Matrix.smoothnessObj_sub_eq`), strict positive definiteness of $I + \lambda L$ for
   $L \succeq 0$ and $\lambda \ge 0$ (`Matrix.posDef_one_add_smul_of_posSemidef`), global
   optimality and uniqueness (`Matrix.isMin_smoothnessMinimizer_of_posDef`,
   `Matrix.smoothnessObj_lt_of_ne_smoothnessMinimizer_of_posDef`,
   `Matrix.eq_smoothnessMinimizer_of_isMin_of_posDef`,
   `Matrix.isMin_smoothnessMinimizer_of_posSemidef`), and row-vector symmetry
   (`Matrix.vecMul_inv_one_add_smul_eq_mulVec`).
2. **Contraction bounds and finite Neumann approximation**: unit operator-norm bounds for
   $0 \preceq P \preceq I$, $I - P$, and $(I + \lambda L)^{-1}$
   (`Matrix.l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub`,
   `Matrix.l2_opNorm_one_sub_le_one_of_posSemidef_of_posSemidef_one_sub`,
   `Matrix.l2_opNorm_inv_one_add_smul_le_one`), truncated Neumann polynomials `Matrix.neumannPoly`
   and identity-separated residual polynomials `Matrix.neumannPolyNoConst`, the exact telescoping
   remainder identity (`Matrix.inv_one_add_smul_sub_neumannPoly_eq`), and the $\ell^2$
   approximation bound (`Matrix.l2Norm_neumannPoly_mulVec_sub_minimizer_le`).
3. **Multi-view convex-combination decoupling and Lipschitz continuity**: closure of the order
   interval $[0, I]$ under convex combinations (`Matrix.posSemidef_sum_smul`,
   `Matrix.posSemidef_one_sub_sum_smul`), the second-order decoupling bound
   $\|(I + \lambda \sum_m w_m L_m)^{-1} - \sum_m w_m (I + \lambda L_m)^{-1}\| \le 2\lambda^2$
   (`Matrix.l2_opNorm_inv_agg_sub_convex_inv_le`), the combined multi-view polynomial filter bound
   (`Matrix.l2Norm_convexNeumannPoly_mulVec_sub_minimizer_le`), separated identity-baseline form
   (`Matrix.sum_smul_neumannPoly_eq_smul_one_add_noConst`), $\lambda \to 0^+$ Lipschitz bounds and
   convergence (`Matrix.l2Norm_smoothnessMinimizer_sub_le`,
   `Matrix.l2Norm_smoothnessMinimizer_sub_le_of_le_one`,
   `Matrix.tendsto_smoothnessMinimizer_zero`), and concrete sharpness witnesses on `Fin 1` and
   non-diagonal `Fin 2` matrices.

## Main declarations

- `Matrix.smoothnessObj`, `Matrix.smoothnessObj_def`, `Matrix.smoothnessObj_zero_lam`,
  `Matrix.smoothnessObj_eq_dotProduct`
- `Matrix.smoothnessMinimizer`, `Matrix.smoothnessMinimizer_def`,
  `Matrix.smoothnessMinimizer_zero_lam`, `Matrix.mulVec_smoothnessMinimizer_eq_of_isUnit`
- `Matrix.smoothnessObj_sub_eq`, `Matrix.posDef_one_add_smul_of_posSemidef`
- `Matrix.isMin_smoothnessMinimizer_of_posDef`,
  `Matrix.smoothnessObj_lt_of_ne_smoothnessMinimizer_of_posDef`,
  `Matrix.eq_smoothnessMinimizer_of_isMin_of_posDef`,
  `Matrix.isMin_smoothnessMinimizer_of_posSemidef`,
  `Matrix.vecMul_inv_one_add_smul_eq_mulVec`
- `Matrix.l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub`,
  `Matrix.l2_opNorm_one_sub_le_one_of_posSemidef_of_posSemidef_one_sub`,
  `Matrix.l2_opNorm_inv_one_add_smul_le_one`
- `Matrix.neumannPoly`, `Matrix.neumannPoly_def`, `Matrix.neumannPoly_zero`,
  `Matrix.neumannPolyNoConst`, `Matrix.neumannPolyNoConst_def`,
  `Matrix.neumannPolyNoConst_zero`, `Matrix.neumannPoly_eq_smul_one_add_noConst`
- `Matrix.inv_one_add_smul_sub_neumannPoly_eq_of_one_add_ne_zero`,
  `Matrix.inv_one_add_smul_sub_neumannPoly_eq`,
  `Matrix.l2_opNorm_inv_one_add_smul_sub_neumannPoly_le`,
  `Matrix.l2Norm_neumannPoly_mulVec_sub_minimizer_le`
- `Matrix.posSemidef_sum_smul`, `Matrix.posSemidef_one_sub_sum_smul`,
  `Matrix.inv_one_add_smul_sub_one_sub_smul_eq`,
  `Matrix.l2_opNorm_inv_one_add_smul_sub_one_sub_smul_le`,
  `Matrix.l2_opNorm_inv_agg_sub_convex_inv_le`,
  `Matrix.l2Norm_convexNeumannPoly_mulVec_sub_minimizer_le`,
  `Matrix.sum_smul_neumannPoly_eq_smul_one_add_noConst`
- `Matrix.l2Norm_smoothnessMinimizer_sub_le`,
  `Matrix.l2Norm_smoothnessMinimizer_sub_le_of_le_one`,
  `Matrix.tendsto_smoothnessMinimizer_zero`
- `Matrix.exists_not_bddBelow_smoothnessObj_of_neg_weight_fin1`,
  `Matrix.not_bddBelow_smoothnessObj_neg_one_fin1`,
  `Matrix.not_bddBelow_smoothnessObj_of_lt_neg_one_fin1`,
  `Matrix.posSemidef_and_one_sub_nonDiag_fin2`

## References

* Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, Won-Yong Shin, *Leveraging Member-Group
  Relations via Multi-View Graph Filtering for Effective Group Recommendation*, arXiv:2502.09050
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Smoothness-Regularized Quadratic Minimization -/

section SmoothnessMinimization

/-- The Tikhonov smoothness-regularized quadratic objective
`∑ i, (s i - r i) ^ 2 + lam * (s ⬝ᵥ (L *ᵥ s))`. -/
def smoothnessObj {V : Type*} [Fintype V] (L : Matrix V V ℝ) (r : V → ℝ) (lam : ℝ)
    (s : V → ℝ) : ℝ :=
  ∑ i, (s i - r i) ^ 2 + lam * (s ⬝ᵥ (L *ᵥ s))

/-- Definitional unfolding of `Matrix.smoothnessObj`. -/
theorem smoothnessObj_def {V : Type*} [Fintype V] (L : Matrix V V ℝ) (r : V → ℝ) (lam : ℝ)
    (s : V → ℝ) :
    smoothnessObj L r lam s = ∑ i, (s i - r i) ^ 2 + lam * (s ⬝ᵥ (L *ᵥ s)) :=
  rfl

/-- At `lam = 0`, `Matrix.smoothnessObj` reduces to the squared Euclidean discrepancy. -/
@[simp]
theorem smoothnessObj_zero_lam {V : Type*} [Fintype V] (L : Matrix V V ℝ) (r s : V → ℝ) :
    smoothnessObj L r 0 s = ∑ i, (s i - r i) ^ 2 := by
  simp [smoothnessObj_def]

/-- Expression of `Matrix.smoothnessObj` as a sum of dot products. -/
theorem smoothnessObj_eq_dotProduct {V : Type*} [Fintype V] (L : Matrix V V ℝ) (r : V → ℝ)
    (lam : ℝ) (s : V → ℝ) :
    smoothnessObj L r lam s = (s - r) ⬝ᵥ (s - r) + lam * (s ⬝ᵥ (L *ᵥ s)) := by
  simp only [smoothnessObj_def, dotProduct, Pi.sub_apply, sq]

/-- The closed-form candidate `(1 + lam • L)⁻¹ *ᵥ r` for minimizing the Tikhonov smoothness
objective `Matrix.smoothnessObj`. -/
noncomputable def smoothnessMinimizer {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (r : V → ℝ) (lam : ℝ) : V → ℝ :=
  (1 + lam • L)⁻¹ *ᵥ r

/-- Definitional unfolding of `Matrix.smoothnessMinimizer`. -/
theorem smoothnessMinimizer_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (r : V → ℝ) (lam : ℝ) :
    smoothnessMinimizer L r lam = (1 + lam • L)⁻¹ *ᵥ r :=
  rfl

/-- At `lam = 0`, `Matrix.smoothnessMinimizer` returns the reference signal `r`. -/
@[simp]
theorem smoothnessMinimizer_zero_lam {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (r : V → ℝ) :
    smoothnessMinimizer L r 0 = r := by
  simp [smoothnessMinimizer_def]

/-- Completion-of-squares identity for `Matrix.smoothnessObj`: when `L` is symmetric and
`(1 + lam • L) *ᵥ sStar = r`, `smoothnessObj L r lam s` decomposes as the value at `sStar` plus
the quadratic form of `1 + lam • L` at `s - sStar`. -/
theorem smoothnessObj_sub_eq {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsSymm) (r : V → ℝ) (lam : ℝ)
    {sStar : V → ℝ} (hsStar : (1 + lam • L) *ᵥ sStar = r) (s : V → ℝ) :
    smoothnessObj L r lam s =
      smoothnessObj L r lam sStar + (s - sStar) ⬝ᵥ ((1 + lam • L) *ᵥ (s - sStar)) := by
  set u : V → ℝ := s - sStar
  have hs : s = sStar + u := by
    ext i
    simp [u]
  have hsym : sStar ⬝ᵥ (L *ᵥ u) = u ⬝ᵥ (L *ᵥ sStar) := hL.dotProduct_mulVec_comm
  have hcross : u ⬝ᵥ (sStar - r) + lam * (u ⬝ᵥ (L *ᵥ sStar)) = 0 := by
    have hlin : (sStar - r) + lam • (L *ᵥ sStar) = 0 := by
      ext i
      have hi := congrFun hsStar i
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    calc
      u ⬝ᵥ (sStar - r) + lam * (u ⬝ᵥ (L *ᵥ sStar))
          = u ⬝ᵥ ((sStar - r) + lam • (L *ᵥ sStar)) := by
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = u ⬝ᵥ 0 := by rw [hlin]
      _ = 0 := dotProduct_zero u
  rw [smoothnessObj_eq_dotProduct, smoothnessObj_eq_dotProduct, hs]
  have h1 : (sStar + u - r) ⬝ᵥ (sStar + u - r) =
      (sStar - r) ⬝ᵥ (sStar - r) + 2 * (u ⬝ᵥ (sStar - r)) + u ⬝ᵥ u := by
    have hsplit : sStar + u - r = (sStar - r) + u := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (sStar - r) u]
    ring
  have h2 : (sStar + u) ⬝ᵥ (L *ᵥ (sStar + u)) =
      sStar ⬝ᵥ (L *ᵥ sStar) + 2 * (u ⬝ᵥ (L *ᵥ sStar)) + u ⬝ᵥ (L *ᵥ u) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  have h3 : u ⬝ᵥ ((1 + lam • L) *ᵥ u) = u ⬝ᵥ u + lam * (u ⬝ᵥ (L *ᵥ u)) := by
    rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h1, h2, h3]
  linarith

/-- Adding a nonnegative multiple of a positive semidefinite matrix to the identity yields a
positive definite matrix. -/
theorem posDef_one_add_smul_of_posSemidef {V : Type*} [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 + lam • L).PosDef :=
  PosDef.one.add_posSemidef (hL.smul hlam)

/-- Applying `1 + lam • L` to `Matrix.smoothnessMinimizer L r lam` recovers `r` whenever
`1 + lam • L` is a unit. -/
theorem mulVec_smoothnessMinimizer_eq_of_isUnit {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} {lam : ℝ} (hu : IsUnit (1 + lam • L)) (r : V → ℝ) :
    (1 + lam • L) *ᵥ smoothnessMinimizer L r lam = r := by
  have hdet : IsUnit (1 + lam • L).det := (isUnit_iff_isUnit_det _).mp hu
  rw [smoothnessMinimizer_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- When `L` is symmetric and `1 + lam • L` is positive definite,
`Matrix.smoothnessMinimizer L r lam` globally minimizes `Matrix.smoothnessObj L r lam`. -/
theorem isMin_smoothnessMinimizer_of_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsSymm) (r : V → ℝ) {lam : ℝ}
    (hpd : (1 + lam • L).PosDef) (s : V → ℝ) :
    smoothnessObj L r lam (smoothnessMinimizer L r lam) ≤ smoothnessObj L r lam s := by
  have hsStar := mulVec_smoothnessMinimizer_eq_of_isUnit hpd.isUnit r
  rw [smoothnessObj_sub_eq hL r lam hsStar s]
  have hnn : 0 ≤ (s - smoothnessMinimizer L r lam) ⬝ᵥ
      ((1 + lam • L) *ᵥ (s - smoothnessMinimizer L r lam)) := by
    simpa only [star_trivial] using
      hpd.posSemidef.dotProduct_mulVec_nonneg (s - smoothnessMinimizer L r lam)
  linarith

/-- Under the hypotheses of `Matrix.isMin_smoothnessMinimizer_of_posDef`, any vector distinct from
`Matrix.smoothnessMinimizer L r lam` has strictly larger objective value. -/
theorem smoothnessObj_lt_of_ne_smoothnessMinimizer_of_posDef
    {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsSymm) (r : V → ℝ) {lam : ℝ}
    (hpd : (1 + lam • L).PosDef) {s : V → ℝ}
    (hs : s ≠ smoothnessMinimizer L r lam) :
    smoothnessObj L r lam (smoothnessMinimizer L r lam) < smoothnessObj L r lam s := by
  have hsStar := mulVec_smoothnessMinimizer_eq_of_isUnit hpd.isUnit r
  rw [smoothnessObj_sub_eq hL r lam hsStar s]
  have hpos : 0 < (s - smoothnessMinimizer L r lam) ⬝ᵥ
      ((1 + lam • L) *ᵥ (s - smoothnessMinimizer L r lam)) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hs)
  linarith

/-- Uniqueness of the global minimizer of `Matrix.smoothnessObj L r lam` when `L` is symmetric and
`1 + lam • L` is positive definite. -/
theorem eq_smoothnessMinimizer_of_isMin_of_posDef
    {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsSymm) (r : V → ℝ) {lam : ℝ}
    (hpd : (1 + lam • L).PosDef) {s : V → ℝ}
    (hs : ∀ u, smoothnessObj L r lam s ≤ smoothnessObj L r lam u) :
    s = smoothnessMinimizer L r lam := by
  by_contra hne
  have hlt := smoothnessObj_lt_of_ne_smoothnessMinimizer_of_posDef hL r hpd hne
  have hle := hs (smoothnessMinimizer L r lam)
  linarith

/-- When `L` is positive semidefinite and `0 ≤ lam`, `Matrix.smoothnessMinimizer L r lam`
globally minimizes `Matrix.smoothnessObj L r lam`. -/
theorem isMin_smoothnessMinimizer_of_posSemidef
    {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) (r : V → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (s : V → ℝ) :
    smoothnessObj L r lam (smoothnessMinimizer L r lam) ≤ smoothnessObj L r lam s :=
  isMin_smoothnessMinimizer_of_posDef hL.isHermitian.isSymm r
    (posDef_one_add_smul_of_posSemidef hL hlam) s

/-- For symmetric `L`, row-vector multiplication by `(1 + lam • L)⁻¹` agrees with column-vector
multiplication. -/
theorem vecMul_inv_one_add_smul_eq_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.IsSymm) (r : V → ℝ) (lam : ℝ) :
    r ᵥ* (1 + lam • L)⁻¹ = (1 + lam • L)⁻¹ *ᵥ r := by
  have hsym : ((1 + lam • L)⁻¹).IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (isSymm_one.add (hL.smul lam)).eq]
  rw [← mulVec_transpose, hsym.eq]

end SmoothnessMinimization

/-! ### 2. L2 Operator Norm Contraction and Finite Neumann Approximation -/

section NeumannApproximation

open scoped Matrix.Norms.L2Operator

private lemma l2Norm_toLp_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (r : V → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ r)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 r‖ := by
  rw [← toEuclideanCLM_toLp (𝕜 := ℝ) A r, ← l2_opNorm_toEuclideanCLM (𝕜 := ℝ) A]
  exact (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 r)

/-- Any real matrix `P` satisfying `0 ⪯ P ⪯ 1` (`P.PosSemidef` and `(1 - P).PosSemidef`) has
Euclidean operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) :
    ‖P‖ ≤ 1 := by
  rw [hP.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  set v : EuclideanSpace ℝ V := hP.isHermitian.eigenvectorBasis i
  have hv_sq : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hnorm : ‖v‖ = 1 := hP.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hsq : ∑ j, (v j) ^ 2 = 1 :=
      (EuclideanSpace.real_norm_sq_eq v).symm.trans (by rw [hnorm, one_pow])
    simpa only [dotProduct, ← sq] using hsq
  have hnonneg : 0 ≤ hP.isHermitian.eigenvalues i := hP.eigenvalues_nonneg i
  have hquad : 0 ≤ v.ofLp ⬝ᵥ ((1 - P) *ᵥ v.ofLp) := by
    simpa only [star_trivial] using h1P.dotProduct_mulVec_nonneg v.ofLp
  have heig : P *ᵥ v.ofLp = hP.isHermitian.eigenvalues i • v.ofLp := by
    simpa [v] using hP.isHermitian.mulVec_eigenvectorBasis i
  rw [sub_mulVec, one_mulVec, dotProduct_sub, heig, dotProduct_smul, smul_eq_mul, hv_sq,
    mul_one] at hquad
  rw [Real.norm_of_nonneg hnonneg]
  linarith

/-- If `P.PosSemidef` and `(1 - P).PosSemidef`, then `1 - P` also has Euclidean operator norm at
most `1`. -/
theorem l2_opNorm_one_sub_le_one_of_posSemidef_of_posSemidef_one_sub
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) :
    ‖1 - P‖ ≤ 1 :=
  l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub h1P (by simpa only [sub_sub_cancel] using hP)

/-- For any positive semidefinite matrix `L` and `0 ≤ lam`, the resolvent `(1 + lam • L)⁻¹` has
Euclidean operator norm at most `1`. -/
theorem l2_opNorm_inv_one_add_smul_le_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖(1 + lam • L)⁻¹‖ ≤ 1 := by
  have hpd := posDef_one_add_smul_of_posSemidef hL hlam
  have hdet : IsUnit (1 + lam • L).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  set x : EuclideanSpace ℝ V := toEuclideanCLM (𝕜 := ℝ) (1 + lam • L)⁻¹ y
  have hxy : (1 + lam • L) *ᵥ x.ofLp = y.ofLp := by
    simp only [x, ofLp_toEuclideanCLM, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hquad : ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ ((1 + lam • L) *ᵥ x.ofLp) := by
    have hLnn : 0 ≤ x.ofLp ⬝ᵥ (L *ᵥ x.ofLp) := by
      simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg x.ofLp
    have hxsq : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      simpa only [dotProduct, ← sq] using EuclideanSpace.real_norm_sq_eq x
    rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hxsq]
    nlinarith
  have hcs : x.ofLp ⬝ᵥ y.ofLp ≤ ‖x‖ * ‖y‖ := by
    have hinner : x.ofLp ⬝ᵥ y.ofLp = @inner ℝ _ _ x y := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hinner]
    exact real_inner_le_norm x y
  have hmul : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖y‖ := by
    calc
      ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
      _ ≤ x.ofLp ⬝ᵥ ((1 + lam • L) *ᵥ x.ofLp) := hquad
      _ = x.ofLp ⬝ᵥ y.ofLp := by rw [hxy]
      _ ≤ ‖x‖ * ‖y‖ := hcs
  rcases eq_or_ne ‖x‖ 0 with hx0 | hxne
  · rw [hx0]
    exact norm_nonneg y
  · exact le_of_mul_le_mul_left hmul (lt_of_le_of_ne (norm_nonneg x) hxne.symm)

/-- The truncated Neumann polynomial filter of order `K` associated with transition matrix `P`
and regularization weight `lam`:
`(1 + lam)⁻¹ • ∑ k ∈ Finset.range (K + 1), (lam / (1 + lam)) ^ k • P ^ k`. -/
noncomputable def neumannPoly {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (lam : ℝ) (K : ℕ) : Matrix V V ℝ :=
  (1 + lam)⁻¹ • ∑ k ∈ Finset.range (K + 1), (lam / (1 + lam)) ^ k • P ^ k

/-- Definitional unfolding of `Matrix.neumannPoly`. -/
theorem neumannPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (lam : ℝ) (K : ℕ) :
    neumannPoly P lam K =
      (1 + lam)⁻¹ • ∑ k ∈ Finset.range (K + 1), (lam / (1 + lam)) ^ k • P ^ k :=
  rfl

/-- The higher-order part (degrees `1` through `K`) of the truncated Neumann polynomial filter
`Matrix.neumannPoly`. -/
noncomputable def neumannPolyNoConst {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (lam : ℝ) (K : ℕ) : Matrix V V ℝ :=
  (1 + lam)⁻¹ • ∑ k ∈ Finset.Icc 1 K, (lam / (1 + lam)) ^ k • P ^ k

/-- Definitional unfolding of `Matrix.neumannPolyNoConst`. -/
theorem neumannPolyNoConst_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (lam : ℝ) (K : ℕ) :
    neumannPolyNoConst P lam K =
      (1 + lam)⁻¹ • ∑ k ∈ Finset.Icc 1 K, (lam / (1 + lam)) ^ k • P ^ k :=
  rfl

/-- At `K = 0`, `Matrix.neumannPoly` reduces to the scaled identity `(1 + lam)⁻¹ • 1`. -/
@[simp]
theorem neumannPoly_zero {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (lam : ℝ) :
    neumannPoly P lam 0 = (1 + lam)⁻¹ • 1 := by
  simp [neumannPoly_def]

/-- At `K = 0`, `Matrix.neumannPolyNoConst` vanishes. -/
@[simp]
theorem neumannPolyNoConst_zero {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (lam : ℝ) :
    neumannPolyNoConst P lam 0 = 0 := by
  simp [neumannPolyNoConst_def]

/-- Decomposition of `Matrix.neumannPoly` into its zero-order identity baseline `(1 + lam)⁻¹ • 1`
and higher-order residual `Matrix.neumannPolyNoConst`. -/
theorem neumannPoly_eq_smul_one_add_noConst {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (lam : ℝ) (K : ℕ) :
    neumannPoly P lam K = (1 + lam)⁻¹ • 1 + neumannPolyNoConst P lam K := by
  rw [neumannPoly_def, neumannPolyNoConst_def]
  have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
  rw [hrange, Finset.sum_insert hnot, pow_zero, pow_zero, one_smul, smul_add]

/-- Exact algebraic remainder identity for the truncated Neumann polynomial approximation of
`(1 + lam • (1 - P))⁻¹` whenever `1 + lam ≠ 0` and `1 + lam • (1 - P)` is a unit. -/
theorem inv_one_add_smul_sub_neumannPoly_eq_of_one_add_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) {lam : ℝ} (hlam : 1 + lam ≠ 0)
    (hu : IsUnit (1 + lam • (1 - P))) (K : ℕ) :
    (1 + lam • (1 - P))⁻¹ - neumannPoly P lam K =
      (lam / (1 + lam)) ^ (K + 1) • P ^ (K + 1) * (1 + lam • (1 - P))⁻¹ := by
  set c : ℝ := 1 + lam
  set α : ℝ := lam / c
  set A : Matrix V V ℝ := 1 + lam • (1 - P)
  set S : Matrix V V ℝ := ∑ k ∈ Finset.range (K + 1), α ^ k • P ^ k
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hu
  have hcα : c * α = lam := mul_div_cancel₀ lam hlam
  have hA_fac : A = c • (1 - α • P) := by
    simp only [A, c, α, smul_sub, smul_smul, hcα, add_smul, one_smul]
    abel
  have htele : S * (1 - α • P) = 1 - α ^ (K + 1) • P ^ (K + 1) := by
    calc
      S * (1 - α • P) = S - S * (α • P) := by rw [mul_sub, mul_one]
      _ = (∑ k ∈ Finset.range (K + 1), α ^ k • P ^ k) -
            ∑ k ∈ Finset.range (K + 1), α ^ (k + 1) • P ^ (k + 1) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_mul_smul_comm, ← pow_succ, ← pow_succ]
      _ = ∑ k ∈ Finset.range (K + 1), (α ^ k • P ^ k - α ^ (k + 1) • P ^ (k + 1)) := by
          rw [Finset.sum_sub_distrib]
      _ = α ^ 0 • P ^ 0 - α ^ (K + 1) • P ^ (K + 1) := by
          exact Finset.sum_range_sub' (fun k ↦ α ^ k • P ^ k) (K + 1)
      _ = 1 - α ^ (K + 1) • P ^ (K + 1) := by simp
  have hprod : neumannPoly P lam K * A = 1 - α ^ (K + 1) • P ^ (K + 1) := by
    rw [neumannPoly_def, hA_fac, smul_mul_smul_comm]
    change (c⁻¹ * c) • (S * (1 - α • P)) = _
    rw [inv_mul_cancel₀ hlam, one_smul, htele]
  have hdiff_mul : (A⁻¹ - neumannPoly P lam K) * A = α ^ (K + 1) • P ^ (K + 1) := by
    rw [sub_mul, nonsing_inv_mul _ hdet, hprod, sub_sub_cancel]
  calc
    A⁻¹ - neumannPoly P lam K = ((A⁻¹ - neumannPoly P lam K) * A) * A⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (α ^ (K + 1) • P ^ (K + 1)) * A⁻¹ := by rw [hdiff_mul]

/-- Exact algebraic remainder identity for the truncated Neumann polynomial approximation of
`(1 + lam • (1 - P))⁻¹` when `0 ≤ lam` and `1 + lam • (1 - P)` is a unit. -/
theorem inv_one_add_smul_sub_neumannPoly_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hu : IsUnit (1 + lam • (1 - P))) (K : ℕ) :
    (1 + lam • (1 - P))⁻¹ - neumannPoly P lam K =
      (lam / (1 + lam)) ^ (K + 1) • P ^ (K + 1) * (1 + lam • (1 - P))⁻¹ :=
  inv_one_add_smul_sub_neumannPoly_eq_of_one_add_ne_zero P (by linarith) hu K

/-- Operator-norm error bound for the truncated Neumann polynomial approximation of
`(1 + lam • (1 - P))⁻¹` when `0 ⪯ P ⪯ 1` and `0 ≤ lam`. -/
theorem l2_opNorm_inv_one_add_smul_sub_neumannPoly_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (K : ℕ) :
    ‖(1 + lam • (1 - P))⁻¹ - neumannPoly P lam K‖ ≤ (lam / (1 + lam)) ^ (K + 1) := by
  have hu : IsUnit (1 + lam • (1 - P)) := (posDef_one_add_smul_of_posSemidef h1P hlam).isUnit
  rw [inv_one_add_smul_sub_neumannPoly_eq P hlam hu K]
  have hP_norm : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub hP h1P
  have hinv_norm : ‖(1 + lam • (1 - P))⁻¹‖ ≤ 1 := l2_opNorm_inv_one_add_smul_le_one h1P hlam
  have hα_nn : 0 ≤ lam / (1 + lam) := div_nonneg hlam (by linarith)
  have hpow_le : ‖P ^ (K + 1)‖ ≤ 1 := by
    calc
      ‖P ^ (K + 1)‖ ≤ ‖P‖ ^ (K + 1) := norm_pow_le' P (Nat.succ_pos K)
      _ ≤ 1 ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg P) hP_norm (K + 1)
      _ = 1 := one_pow (K + 1)
  calc
    ‖(lam / (1 + lam)) ^ (K + 1) • P ^ (K + 1) * (1 + lam • (1 - P))⁻¹‖
        ≤ ‖(lam / (1 + lam)) ^ (K + 1) • P ^ (K + 1)‖ * ‖(1 + lam • (1 - P))⁻¹‖ :=
          l2_opNorm_mul _ _
    _ = |(lam / (1 + lam)) ^ (K + 1)| * ‖P ^ (K + 1)‖ * ‖(1 + lam • (1 - P))⁻¹‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ = (lam / (1 + lam)) ^ (K + 1) * ‖P ^ (K + 1)‖ * ‖(1 + lam • (1 - P))⁻¹‖ := by
          rw [abs_of_nonneg (pow_nonneg hα_nn _)]
    _ ≤ (lam / (1 + lam)) ^ (K + 1) * 1 * 1 := by
          gcongr
    _ = (lam / (1 + lam)) ^ (K + 1) := by ring

/-- Euclidean `L²` approximation bound for applying the truncated Neumann polynomial filter
`Matrix.neumannPoly P lam K` to a signal `r` versus the exact Tikhonov minimizer
`Matrix.smoothnessMinimizer (1 - P) r lam`. -/
theorem l2Norm_neumannPoly_mulVec_sub_minimizer_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (r : V → ℝ) (K : ℕ) :
    ‖WithLp.toLp 2 (neumannPoly P lam K *ᵥ r - smoothnessMinimizer (1 - P) r lam)‖ ≤
      (lam / (1 + lam)) ^ (K + 1) * ‖WithLp.toLp 2 r‖ := by
  have hvec : WithLp.toLp 2 (neumannPoly P lam K *ᵥ r - smoothnessMinimizer (1 - P) r lam) =
      -WithLp.toLp 2 (((1 + lam • (1 - P))⁻¹ - neumannPoly P lam K) *ᵥ r) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [smoothnessMinimizer_def, sub_mulVec]
  rw [hvec, norm_neg]
  calc
    ‖WithLp.toLp 2 (((1 + lam • (1 - P))⁻¹ - neumannPoly P lam K) *ᵥ r)‖
        ≤ ‖(1 + lam • (1 - P))⁻¹ - neumannPoly P lam K‖ * ‖WithLp.toLp 2 r‖ :=
          l2Norm_toLp_mulVec_le _ r
    _ ≤ (lam / (1 + lam)) ^ (K + 1) * ‖WithLp.toLp 2 r‖ :=
          mul_le_mul_of_nonneg_right
            (l2_opNorm_inv_one_add_smul_sub_neumannPoly_le hP h1P hlam K) (norm_nonneg _)

end NeumannApproximation

/-! ### 3. Multi-View Convex-Combination Decoupling and Lipschitz Continuity -/

section MultiViewDecoupling

open scoped Matrix.Norms.L2Operator

private lemma one_sub_sum_smul {V ι : Type*} [DecidableEq V] [Fintype ι]
    {w : ι → ℝ} (hw_sum : ∑ m, w m = 1) (M : ι → Matrix V V ℝ) :
    1 - ∑ m, w m • M m = ∑ m, w m • (1 - M m) := by
  calc
    (1 - ∑ m, w m • M m : Matrix V V ℝ)
        = (∑ m, w m) • (1 : Matrix V V ℝ) - ∑ m, w m • M m := by rw [hw_sum, one_smul]
    _ = ∑ m, w m • (1 : Matrix V V ℝ) - ∑ m, w m • M m := by rw [Finset.sum_smul]
    _ = ∑ m, (w m • (1 : Matrix V V ℝ) - w m • M m) := by rw [Finset.sum_sub_distrib]
    _ = ∑ m, w m • (1 - M m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [smul_sub]

/-- A nonnegative weighted sum of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_sum_smul {V ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ m, 0 ≤ w m) {L : ι → Matrix V V ℝ}
    (hL : ∀ m, (L m).PosSemidef) :
    (∑ m, w m • L m).PosSemidef :=
  posSemidef_sum Finset.univ fun m _ ↦ (hL m).smul (hw m)

/-- A convex combination of matrices `L m` satisfying `(1 - L m).PosSemidef` also satisfies
`(1 - ∑ m, w m • L m).PosSemidef`. -/
theorem posSemidef_one_sub_sum_smul {V ι : Type*} [DecidableEq V] [Fintype ι]
    {w : ι → ℝ} (hw : ∀ m, 0 ≤ w m) (hw_sum : ∑ m, w m = 1)
    {L : ι → Matrix V V ℝ} (hL : ∀ m, (1 - L m).PosSemidef) :
    (1 - ∑ m, w m • L m).PosSemidef := by
  rw [one_sub_sum_smul hw_sum L]
  exact posSemidef_sum_smul hw hL

/-- Second-order algebraic expansion `(1 + lam • A)⁻¹ - (1 - lam • A) = lam ^ 2 • A * A *
(1 + lam • A)⁻¹` whenever `1 + lam • A` is a unit. -/
theorem inv_one_add_smul_sub_one_sub_smul_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (lam : ℝ) (hu : IsUnit (1 + lam • A)) :
    (1 + lam • A)⁻¹ - (1 - lam • A) = lam ^ 2 • A * A * (1 + lam • A)⁻¹ := by
  have hdet : IsUnit (1 + lam • A).det := (isUnit_iff_isUnit_det _).mp hu
  have hmul : ((1 + lam • A)⁻¹ - (1 - lam • A)) * (1 + lam • A) = lam ^ 2 • A * A := by
    rw [sub_mul, nonsing_inv_mul _ hdet, sub_mul, one_mul, mul_add, mul_one,
      smul_mul_smul_comm, ← sq]
    simp only [smul_mul_assoc]
    abel
  calc
    (1 + lam • A)⁻¹ - (1 - lam • A)
        = (((1 + lam • A)⁻¹ - (1 - lam • A)) * (1 + lam • A)) * (1 + lam • A)⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = lam ^ 2 • A * A * (1 + lam • A)⁻¹ := by rw [hmul]

/-- Second-order operator-norm bound `‖(1 + lam • A)⁻¹ - (1 - lam • A)‖ ≤ lam ^ 2` when
`0 ⪯ A ⪯ 1` and `0 ≤ lam`. -/
theorem l2_opNorm_inv_one_add_smul_sub_one_sub_smul_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) (h1A : (1 - A).PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖(1 + lam • A)⁻¹ - (1 - lam • A)‖ ≤ lam ^ 2 := by
  have hu : IsUnit (1 + lam • A) := (posDef_one_add_smul_of_posSemidef hA hlam).isUnit
  rw [inv_one_add_smul_sub_one_sub_smul_eq A lam hu]
  have hA_norm : ‖A‖ ≤ 1 := l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub hA h1A
  have hinv_norm : ‖(1 + lam • A)⁻¹‖ ≤ 1 := l2_opNorm_inv_one_add_smul_le_one hA hlam
  calc
    ‖lam ^ 2 • A * A * (1 + lam • A)⁻¹‖
        ≤ ‖lam ^ 2 • A * A‖ * ‖(1 + lam • A)⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ (‖lam ^ 2 • A‖ * ‖A‖) * ‖(1 + lam • A)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (lam ^ 2 * ‖A‖ * ‖A‖) * ‖(1 + lam • A)⁻¹‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg lam)]
    _ ≤ (lam ^ 2 * 1 * 1) * 1 := by gcongr
    _ = lam ^ 2 := by ring

/-- Multi-view decoupling bound: for any convex combination `∑ m, w m • L m` of operators
satisfying `0 ⪯ L m ⪯ 1` and `0 ≤ lam`, the aggregated inverse differs from the convex
combination of individual inverses by at most `2 * lam ^ 2` in Euclidean operator norm. -/
theorem l2_opNorm_inv_agg_sub_convex_inv_le
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {w : ι → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (hw_sum : ∑ m, w m = 1)
    {L : ι → Matrix V V ℝ} (hL_psd : ∀ m, (L m).PosSemidef)
    (hL_le : ∀ m, (1 - L m).PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖(1 + lam • ∑ m, w m • L m)⁻¹ - ∑ m, w m • (1 + lam • L m)⁻¹‖ ≤ 2 * lam ^ 2 := by
  set L_agg : Matrix V V ℝ := ∑ m, w m • L m
  have hagg_psd : L_agg.PosSemidef := posSemidef_sum_smul hw_nn hL_psd
  have hagg_le : (1 - L_agg).PosSemidef := posSemidef_one_sub_sum_smul hw_nn hw_sum hL_le
  have hlin : (1 - lam • L_agg : Matrix V V ℝ) = ∑ m, w m • (1 - lam • L m) := by
    have hmul : lam • L_agg = ∑ m, w m • (lam • L m) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ smul_comm lam (w m) (L m)
    rw [hmul, one_sub_sum_smul hw_sum (fun m ↦ lam • L m)]
  have hsplit : (1 + lam • L_agg)⁻¹ - ∑ m, w m • (1 + lam • L m)⁻¹ =
      ((1 + lam • L_agg)⁻¹ - (1 - lam • L_agg)) -
        ∑ m, w m • ((1 + lam • L m)⁻¹ - (1 - lam • L m)) := by
    have hsum_sub :
        ∑ m, w m • ((1 + lam • L m)⁻¹ - (1 - lam • L m)) =
          ∑ m, w m • (1 + lam • L m)⁻¹ - ∑ m, w m • (1 - lam • L m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ smul_sub _ _ _
    rw [hsum_sub, ← hlin]
    abel
  have hterm1 : ‖(1 + lam • L_agg)⁻¹ - (1 - lam • L_agg)‖ ≤ lam ^ 2 :=
    l2_opNorm_inv_one_add_smul_sub_one_sub_smul_le hagg_psd hagg_le hlam
  have hterm2 : ‖∑ m, w m • ((1 + lam • L m)⁻¹ - (1 - lam • L m))‖ ≤ lam ^ 2 := by
    calc
      ‖∑ m, w m • ((1 + lam • L m)⁻¹ - (1 - lam • L m))‖
          ≤ ∑ m, ‖w m • ((1 + lam • L m)⁻¹ - (1 - lam • L m))‖ := norm_sum_le _ _
      _ = ∑ m, w m * ‖(1 + lam • L m)⁻¹ - (1 - lam • L m)‖ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hw_nn m)]
      _ ≤ ∑ m, w m * lam ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
              (l2_opNorm_inv_one_add_smul_sub_one_sub_smul_le (hL_psd m) (hL_le m) hlam)
              (hw_nn m)
      _ = (∑ m, w m) * lam ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = lam ^ 2 := by rw [hw_sum, one_mul]
  rw [hsplit]
  calc
    ‖((1 + lam • L_agg)⁻¹ - (1 - lam • L_agg)) -
          ∑ m, w m • ((1 + lam • L m)⁻¹ - (1 - lam • L m))‖
        ≤ ‖(1 + lam • L_agg)⁻¹ - (1 - lam • L_agg)‖ +
            ‖∑ m, w m • ((1 + lam • L m)⁻¹ - (1 - lam • L m))‖ := norm_sub_le _ _
    _ ≤ lam ^ 2 + lam ^ 2 := add_le_add hterm1 hterm2
    _ = 2 * lam ^ 2 := by ring

/-- Combined multi-view polynomial filter bound: for weights `w` with `0 ≤ w m`, `∑ m, w m = 1`,
and operators `0 ⪯ P m ⪯ 1`, applying `∑ m, w m • neumannPoly (P m) lam (K m)` approximates the
aggregated Tikhonov minimizer `Matrix.smoothnessMinimizer (1 - ∑ m, w m • P m) r lam` within
`(2 * lam ^ 2 + ∑ m, w m * (lam / (1 + lam)) ^ (K m + 1)) * ‖WithLp.toLp 2 r‖`. -/
theorem l2Norm_convexNeumannPoly_mulVec_sub_minimizer_le
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {w : ι → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (hw_sum : ∑ m, w m = 1)
    {P : ι → Matrix V V ℝ} (hP_psd : ∀ m, (P m).PosSemidef)
    (h1P_psd : ∀ m, (1 - P m).PosSemidef)
    (K : ι → ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (r : V → ℝ) :
    ‖WithLp.toLp 2
        ((∑ m, w m • neumannPoly (P m) lam (K m)) *ᵥ r -
          smoothnessMinimizer (1 - ∑ m, w m • P m) r lam)‖ ≤
      (2 * lam ^ 2 + ∑ m, w m * (lam / (1 + lam)) ^ (K m + 1)) * ‖WithLp.toLp 2 r‖ := by
  let L : ι → Matrix V V ℝ := fun m ↦ 1 - P m
  have hL_le : ∀ m, (1 - L m).PosSemidef := fun m ↦ by
    simpa only [L, sub_sub_cancel] using hP_psd m
  have hL_agg : (1 - ∑ m, w m • P m : Matrix V V ℝ) = ∑ m, w m • L m :=
    one_sub_sum_smul hw_sum P
  set A : Matrix V V ℝ := ∑ m, w m • neumannPoly (P m) lam (K m)
  set B : Matrix V V ℝ := ∑ m, w m • (1 + lam • (1 - P m))⁻¹
  set C : Matrix V V ℝ := (1 + lam • (1 - ∑ m, w m • P m))⁻¹
  have hAB : ‖A - B‖ ≤ ∑ m, w m * (lam / (1 + lam)) ^ (K m + 1) := by
    have hdiff : A - B =
        ∑ m, w m • (neumannPoly (P m) lam (K m) - (1 + lam • (1 - P m))⁻¹) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ (smul_sub _ _ _).symm
    rw [hdiff]
    calc
      ‖∑ m, w m • (neumannPoly (P m) lam (K m) - (1 + lam • (1 - P m))⁻¹)‖
          ≤ ∑ m, ‖w m • (neumannPoly (P m) lam (K m) - (1 + lam • (1 - P m))⁻¹)‖ :=
            norm_sum_le _ _
      _ = ∑ m, w m * ‖(1 + lam • (1 - P m))⁻¹ - neumannPoly (P m) lam (K m)‖ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hw_nn m), norm_sub_rev]
      _ ≤ ∑ m, w m * (lam / (1 + lam)) ^ (K m + 1) := by
            refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
              (l2_opNorm_inv_one_add_smul_sub_neumannPoly_le (hP_psd m) (h1P_psd m) hlam (K m))
              (hw_nn m)
  have hBC : ‖B - C‖ ≤ 2 * lam ^ 2 := by
    rw [norm_sub_rev]
    simpa only [C, B, L, hL_agg] using
      l2_opNorm_inv_agg_sub_convex_inv_le hw_nn hw_sum h1P_psd hL_le hlam
  have hAC : ‖A - C‖ ≤ 2 * lam ^ 2 + ∑ m, w m * (lam / (1 + lam)) ^ (K m + 1) := by
    calc
      ‖A - C‖ = ‖(A - B) + (B - C)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖A - B‖ + ‖B - C‖ := norm_add_le _ _
      _ ≤ (∑ m, w m * (lam / (1 + lam)) ^ (K m + 1)) + 2 * lam ^ 2 := add_le_add hAB hBC
      _ = 2 * lam ^ 2 + ∑ m, w m * (lam / (1 + lam)) ^ (K m + 1) := add_comm _ _
  have hvec : WithLp.toLp 2 (A *ᵥ r - smoothnessMinimizer (1 - ∑ m, w m • P m) r lam) =
      WithLp.toLp 2 ((A - C) *ᵥ r) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [smoothnessMinimizer_def, sub_mulVec, C]
  rw [hvec]
  exact (l2Norm_toLp_mulVec_le (A - C) r).trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg _))

/-- Separated identity-baseline representation for convex combinations of truncated Neumann
polynomial filters. -/
theorem sum_smul_neumannPoly_eq_smul_one_add_noConst
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {w : ι → ℝ} (hw_sum : ∑ m, w m = 1)
    (P : ι → Matrix V V ℝ) (lam : ℝ) (K : ι → ℕ) :
    ∑ m, w m • neumannPoly (P m) lam (K m) =
      (1 + lam)⁻¹ • 1 + ∑ m, w m • neumannPolyNoConst (P m) lam (K m) := by
  simp_rw [neumannPoly_eq_smul_one_add_noConst, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, hw_sum, one_smul]

/-- Explicit Lipschitz bound in `lam ≥ 0` for `Matrix.smoothnessMinimizer L r lam - r` when
`L.PosSemidef`. -/
theorem l2Norm_smoothnessMinimizer_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) (r : V → ℝ) :
    ‖WithLp.toLp 2 (smoothnessMinimizer L r lam - r)‖ ≤
      lam * ‖L‖ * ‖WithLp.toLp 2 r‖ := by
  have hu : IsUnit (1 + lam • L) := (posDef_one_add_smul_of_posSemidef hL hlam).isUnit
  have hdet : IsUnit (1 + lam • L).det := (isUnit_iff_isUnit_det _).mp hu
  have hid : (1 + lam • L)⁻¹ - 1 = -(lam • L) * (1 + lam • L)⁻¹ := by
    have hmul : ((1 + lam • L)⁻¹ - 1) * (1 + lam • L) = -(lam • L) := by
      rw [sub_mul, nonsing_inv_mul _ hdet, one_mul]
      abel
    calc
      (1 + lam • L)⁻¹ - 1 = (((1 + lam • L)⁻¹ - 1) * (1 + lam • L)) * (1 + lam • L)⁻¹ := by
            rw [Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = -(lam • L) * (1 + lam • L)⁻¹ := by rw [hmul]
  have hop : ‖(1 + lam • L)⁻¹ - 1‖ ≤ lam * ‖L‖ := by
    rw [hid]
    calc
      ‖-(lam • L) * (1 + lam • L)⁻¹‖ ≤ ‖-(lam • L)‖ * ‖(1 + lam • L)⁻¹‖ := l2_opNorm_mul _ _
      _ = lam * ‖L‖ * ‖(1 + lam • L)⁻¹‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg hlam]
      _ ≤ lam * ‖L‖ * 1 :=
            mul_le_mul_of_nonneg_left (l2_opNorm_inv_one_add_smul_le_one hL hlam) (by positivity)
      _ = lam * ‖L‖ := mul_one _
  have hvec : WithLp.toLp 2 (smoothnessMinimizer L r lam - r) =
      WithLp.toLp 2 (((1 + lam • L)⁻¹ - 1) *ᵥ r) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [smoothnessMinimizer_def, sub_mulVec, one_mulVec]
  rw [hvec]
  exact (l2Norm_toLp_mulVec_le ((1 + lam • L)⁻¹ - 1) r).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

/-- Simplified Lipschitz bound `‖WithLp.toLp 2 (smoothnessMinimizer L r lam - r)‖ ≤ lam *
‖WithLp.toLp 2 r‖` when `0 ⪯ L ⪯ 1` and `0 ≤ lam`. -/
theorem l2Norm_smoothnessMinimizer_sub_le_of_le_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) (h1L : (1 - L).PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (r : V → ℝ) :
    ‖WithLp.toLp 2 (smoothnessMinimizer L r lam - r)‖ ≤
      lam * ‖WithLp.toLp 2 r‖ := by
  have hL_norm : ‖L‖ ≤ 1 := l2_opNorm_le_one_of_posSemidef_of_posSemidef_one_sub hL h1L
  calc
    ‖WithLp.toLp 2 (smoothnessMinimizer L r lam - r)‖
        ≤ lam * ‖L‖ * ‖WithLp.toLp 2 r‖ := l2Norm_smoothnessMinimizer_sub_le hL hlam r
    _ ≤ lam * 1 * ‖WithLp.toLp 2 r‖ := by gcongr
    _ = lam * ‖WithLp.toLp 2 r‖ := by rw [mul_one]

open scoped Topology in
/-- As `lam → 0⁺` (`𝓝[≥] 0`), `Matrix.smoothnessMinimizer L r lam` converges to `r` whenever
`L.PosSemidef`. -/
theorem tendsto_smoothnessMinimizer_zero {V : Type*} [Fintype V] [DecidableEq V]
    {L : Matrix V V ℝ} (hL : L.PosSemidef) (r : V → ℝ) :
    Filter.Tendsto (fun lam ↦ smoothnessMinimizer L r lam) (𝓝[≥] 0) (𝓝 r) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ‖L‖ * ‖WithLp.toLp 2 r‖ + 1
  have hC_pos : 0 < C := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hC_pos))] with lam hlam_nn hball
  have hlam0 : 0 ≤ lam := hlam_nn
  have hlam_lt : lam < ε / C := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hlam0] using hball
  have hcoord : |smoothnessMinimizer L r lam i - r i| ≤
      ‖WithLp.toLp 2 (smoothnessMinimizer L r lam - r)‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 (smoothnessMinimizer L r lam - r)) i
  have hbound : ‖WithLp.toLp 2 (smoothnessMinimizer L r lam - r)‖ ≤ lam * ‖L‖ * ‖WithLp.toLp 2 r‖ :=
    l2Norm_smoothnessMinimizer_sub_le hL hlam0 r
  rw [Real.dist_eq]
  calc
    |smoothnessMinimizer L r lam i - r i|
        ≤ lam * (‖L‖ * ‖WithLp.toLp 2 r‖) := hcoord.trans (hbound.trans_eq (mul_assoc _ _ _))
    _ ≤ lam * C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hlam0
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hlam_lt hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

end MultiViewDecoupling

/-! ### 4. Concrete `Fin 1` Sharpness Witnesses and `Fin 2` Example -/

section SharpnessAndExamples

private lemma quadratic_neg_lt_bound (c b0 B : ℝ) (hc : 0 < c) :
    ∃ t : ℝ, -(c * t ^ 2) - 2 * b0 * t + b0 ^ 2 < B := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|B| + |b0| ^ 2 + 2 * |b0| + 1) / c)
  have ht1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hdiv : 0 < (|B| + |b0| ^ 2 + 2 * |b0| + 1) / c := by positivity
    have hn_pos : (0 : ℝ) < n := hdiv.trans hn
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hn_pos)
  refine ⟨(n : ℝ), ?_⟩
  have hmain : |B| + |b0| ^ 2 + 2 * |b0| + 1 < c * (n : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hn
  have hdiff : |B| + |b0| ^ 2 + 1 < c * (n : ℝ) - 2 * |b0| := by linarith
  have hmul : 1 * (|B| + |b0| ^ 2 + 1) ≤ (n : ℝ) * (c * (n : ℝ) - 2 * |b0|) :=
    mul_le_mul ht1 hdiff.le (by positivity) (by positivity)
  have hlin : -2 * b0 * (n : ℝ) ≤ 2 * |b0| * (n : ℝ) := by
    have : -b0 ≤ |b0| := neg_le_abs b0
    nlinarith
  have hB : -|B| ≤ B := neg_abs_le B
  have hb0 : b0 ^ 2 = |b0| ^ 2 := (sq_abs b0).symm
  nlinarith [hmul, hlin, hB, hb0]

/-- Parametric `Fin 1` sharpness witness: for `L = -1` and any `lam > 1`, `Matrix.smoothnessObj`
is unbounded below for every reference signal `r`. -/
theorem not_bddBelow_smoothnessObj_neg_one_fin1 {lam : ℝ} (hlam : 1 < lam)
    (r : Fin 1 → ℝ) (B : ℝ) :
    ∃ s : Fin 1 → ℝ, smoothnessObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) r lam s < B := by
  obtain ⟨t, ht⟩ := quadratic_neg_lt_bound (lam - 1) (r 0) B (sub_pos.mpr hlam)
  refine ⟨fun _ ↦ t, ?_⟩
  have hval : smoothnessObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) r lam (fun _ ↦ t) =
      -((lam - 1) * t ^ 2) - 2 * r 0 * t + (r 0) ^ 2 := by
    simp [smoothnessObj_def, dotProduct, mulVec]
    ring
  exact hval.trans_lt ht

/-- Sharpness witness showing that for `L = -1` (violating `PosSemidef`), `Matrix.smoothnessObj`
can be unbounded below even for `lam > 0`. -/
theorem exists_not_bddBelow_smoothnessObj_of_neg_weight_fin1 (r : Fin 1 → ℝ) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ B : ℝ, ∃ s : Fin 1 → ℝ, smoothnessObj (-1 : Matrix (Fin 1) (Fin 1) ℝ) r lam s < B :=
  ⟨2, zero_lt_two, not_bddBelow_smoothnessObj_neg_one_fin1 one_lt_two r⟩

/-- Sharpness witness for `0 ≤ lam`: even when `L = 1` (so `L.PosSemidef`), if `lam < -1`,
`Matrix.smoothnessObj` is unbounded below on `Fin 1`. -/
theorem not_bddBelow_smoothnessObj_of_lt_neg_one_fin1 {lam : ℝ} (hlam : lam < -1)
    (r : Fin 1 → ℝ) (B : ℝ) :
    ∃ s : Fin 1 → ℝ, smoothnessObj (1 : Matrix (Fin 1) (Fin 1) ℝ) r lam s < B := by
  obtain ⟨t, ht⟩ := quadratic_neg_lt_bound (-(1 + lam)) (r 0) B (by linarith)
  refine ⟨fun _ ↦ t, ?_⟩
  have hval : smoothnessObj (1 : Matrix (Fin 1) (Fin 1) ℝ) r lam (fun _ ↦ t) =
      -(-(1 + lam) * t ^ 2) - 2 * r 0 * t + (r 0) ^ 2 := by
    simp [smoothnessObj_def, dotProduct, mulVec]
    ring
  exact hval.trans_lt ht

/-- Non-diagonal `Fin 2` non-vacuity example: the symmetric stochastic transition matrix with
diagonal entries `1 / 2` and off-diagonal entries `1 / 4` satisfies `P.PosSemidef` and
`(1 - P).PosSemidef`. -/
theorem posSemidef_and_one_sub_nonDiag_fin2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ)
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  intro P
  have hsymP : P.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hsym1P : (1 - P).IsHermitian := isHermitian_one.sub hsymP
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hsymP fun x ↦ ?_,
      PosSemidef.of_dotProduct_mulVec_nonneg hsym1P fun x ↦ ?_⟩
  · have hq : star x ⬝ᵥ P *ᵥ x =
        (1 / 4 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      simp [P, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    positivity
  · have hq : star x ⬝ᵥ (1 - P) *ᵥ x =
        (1 / 4 : ℝ) * (x 0 - x 1) ^ 2 + (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      simp [P, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    positivity

end SharpnessAndExamples

end Matrix
