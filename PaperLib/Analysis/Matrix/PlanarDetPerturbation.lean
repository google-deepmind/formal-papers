/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.Queueing.HypoexponentialRate

import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Planar Determinant Perturbation, Weighted Cauchy–Binet, and Weighted $\ell^\infty$ Resolvents

This module develops three matrix-analytic tools on finite real (and commutative-ring) matrices:

1. **Planar $2 \times 2$ determinant perturbation**: nuclear-norm invariance of the planar cofactor
   matrix (`Matrix.nuclearNorm_cofactorFinTwo`), the planar nuclear-to-spectral bound
   $\|A\|_* \le 2 \|A\|_{2 \to 2}$ (`Matrix.nuclearNorm_fin_two_le_two_mul_l2_opNorm`), the cofactor
   trace-pairing bound $|\langle \mathrm{cof}(A), E \rangle_{\mathrm{F}}| \le 2 \|A\| \|E\|$
   (`Matrix.abs_frobInner_cofactorFinTwo_le`), the planar Hadamard spectral bound
   $|\det E| \le \|E\|^2$ (`Matrix.abs_det_fin_two_le_l2_opNorm_sq`), sharp quadratic determinant
   perturbation bounds (`Matrix.abs_det_add_sub_det_le_fin_two`,
   `Matrix.abs_det_sub_det_le_fin_two`), and an equality sharpness witness along scalar dilations
   of the identity (`Matrix.det_add_sub_det_eq_bound_fin_two_one`).
2. **Two-dimensional weighted Cauchy–Binet formula**: doubled and ordered-pair Gram determinant
   expansions for $V^{\mathsf{T}} \mathrm{diag}(\beta) V$ over an arbitrary commutative ring
   (`Matrix.two_mul_det_transpose_mul_diagonal_mul_fin_two`,
   `Matrix.det_transpose_mul_diagonal_mul_fin_two`).
3. **Weighted $\ell^\infty$ norm, nonnegative contractive resolvents, and Collatz–Wielandt
   weights**:
   the positive-weight supremum norm `Matrix.weightedInfNorm` with complete algebraic and comparison
   API, weighted-contraction Neumann-series invertibility, monotonicity, and resolvent bounds
   (`Matrix.isUnit_one_sub_of_weighted_bound`, `Matrix.hasSum_pow_inv_one_sub_of_weighted_bound`,
   `Matrix.inv_one_sub_mono_of_weighted_bound`, `Matrix.weightedInfNorm_inv_one_sub_mulVec_le`),
   unweighted $\ell^\infty$ specializations (`Matrix.linftyOpNorm_inv_one_sub_le`), existence of
   normalized strictly positive Collatz–Wielandt weight vectors strictly above the spectral radius
   (`Matrix.exists_pos_weight_mulVec_le_of_perronRoot_lt`), and the $2 \times 2$ upper Jordan
   endpoint non-attainment witness (`Matrix.finTwoJordanUpper`,
   `Matrix.perronRoot_finTwoJordanUpper`, `Matrix.finTwoJordanUpper_weighted_ratio_gt`).

## Main declarations

- **Planar determinant perturbation**: `Matrix.nuclearNorm_cofactorFinTwo`,
  `Matrix.nuclearNorm_fin_two_le_two_mul_l2_opNorm`, `Matrix.abs_frobInner_cofactorFinTwo_le`,
  `Matrix.abs_det_fin_two_le_l2_opNorm_sq`, `Matrix.abs_det_add_sub_det_le_fin_two`,
  `Matrix.abs_det_sub_det_le_fin_two`, `Matrix.det_add_sub_det_eq_bound_fin_two_one`.
- **Weighted Cauchy–Binet**: `Matrix.two_mul_det_transpose_mul_diagonal_mul_fin_two`,
  `Matrix.det_transpose_mul_diagonal_mul_fin_two`.
- **Weighted $\ell^\infty$ norm & contractive resolvents**: `Matrix.weightedInfNorm` (`_def`,
  `_nonneg`, `_zero`, `_neg`, `_smul`, `_add_le`, `_eq_zero_iff`, `abs_div_le_weightedInfNorm`,
  `abs_le_weightedInfNorm_mul`, `_le_iff`, `_one_eq_pi_norm`),
  `Matrix.linftyOpNorm_le_of_entrywise_le`, `Matrix.weightedInfNorm_mulVec_le_of_mulVec_le`,
  `Matrix.pow_mulVec_le_of_weighted_bound`, `Matrix.perronRoot_le_of_mulVec_le`,
  `Matrix.isUnit_one_sub_of_weighted_bound`, `Matrix.hasSum_pow_inv_one_sub_of_weighted_bound`,
  `Matrix.inv_one_sub_isEntrywiseNonneg_of_weighted_bound`,
  `Matrix.one_le_inv_one_sub_of_weighted_bound`, `Matrix.inv_one_sub_mono_of_weighted_bound`,
  `Matrix.inv_one_sub_mulVec_le_of_weighted_bound`, `Matrix.weightedInfNorm_inv_one_sub_mulVec_le`.
- **Unweighted $\ell^\infty$ specializations**: `Matrix.mulVec_one_le_of_linftyOpNorm_le`,
  `Matrix.isUnit_one_sub_of_linftyOpNorm_le`, `Matrix.hasSum_pow_inv_one_sub_of_linftyOpNorm_le`,
  `Matrix.inv_one_sub_isEntrywiseNonneg_of_linftyOpNorm_le`,
  `Matrix.one_le_inv_one_sub_of_linftyOpNorm_le`, `Matrix.inv_one_sub_mono_of_linftyOpNorm_le`,
  `Matrix.linftyOpNorm_inv_one_sub_le`.
- **Collatz–Wielandt weights & sharpness**: `Matrix.exists_pos_weight_mulVec_le_of_perronRoot_lt`,
  `Matrix.finTwoJordanUpper`, `Matrix.finTwoJordanUpper_def`, `Matrix.finTwoJordanUpper_apply`,
  `Matrix.isEntrywiseNonneg_finTwoJordanUpper`, `Matrix.perronRoot_finTwoJordanUpper`,
  `Matrix.finTwoJordanUpper_weighted_ratio_gt`.

## References

* Dongdong Liu, Ting Hu, Xifu Liu, *Restarted Nonnegativity Preserving Tensor Splitting Methods
  via Relaxed Anderson Acceleration for Solving Multi-linear Systems*, arXiv:2211.10857 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open Filter
open scoped Matrix NNReal Topology

/-! ### 1. Planar $2 \times 2$ determinant perturbation -/

section PlanarDetPerturbation

open scoped Matrix.Norms.L2Operator

private lemma col_sq_sum_le_l2_opNorm_sq (A : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    A 0 j ^ 2 + A 1 j ^ 2 ≤ ‖A‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hle : ‖A.toEuclideanLin e‖ ≤ ‖A‖ := by
    have h := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm e
    simpa [Matrix.l2_opNorm_def, he_norm] using h
  have happly (i : Fin 2) : A.toEuclideanLin e i = A i j := by
    change (A *ᵥ e.ofLp) i = A i j
    have hof : e.ofLp = Pi.single j (1 : ℝ) := by
      ext k
      simp [e, EuclideanSpace.single, Pi.single_apply]
    rw [hof, Matrix.mulVec_single_one]
    rfl
  have hcol : ‖A.toEuclideanLin e‖ ^ 2 = A 0 j ^ 2 + A 1 j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, happly 0, happly 1, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  rw [← hcol]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- The planar cofactor operator preserves the matrix nuclear norm:
$\|\mathrm{cof}(A)\|_* = \|A\|_*$. -/
theorem nuclearNorm_cofactorFinTwo (A : Matrix (Fin 2) (Fin 2) ℝ) :
    nuclearNorm (cofactorFinTwo A) = nuclearNorm A := by
  rw [cofactorFinTwo_eq_rotQuarterFinTwo_conj,
    nuclearNorm_mul_transpose_of_transpose_mul_self rotQuarterFinTwo_transpose_mul_self,
    nuclearNorm_mul_left_of_transpose_mul_self rotQuarterFinTwo_transpose_mul_self]

/-- On $2 \times 2$ real matrices, the nuclear norm is bounded by twice the Euclidean spectral
operator norm: $\|A\|_* \le 2 \|A\|_{2 \to 2}$. -/
theorem nuclearNorm_fin_two_le_two_mul_l2_opNorm (A : Matrix (Fin 2) (Fin 2) ℝ) :
    nuclearNorm A ≤ 2 * ‖A‖ := by
  have hfr_sq : (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) ≤ 2 * ‖A‖ ^ 2 := by
    have h1 : (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) =
        A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
      rw [← frobInner_self_eq_norm_sq, frobInner_self_fin_two]
    rw [h1]
    linarith [col_sq_sum_le_l2_opNorm_sq A 0, col_sq_sum_le_l2_opNorm_sq A 1]
  have hrank : (A.rank : ℝ) ≤ 2 := by
    exact_mod_cast (A.rank_le_card_width.trans_eq (Fintype.card_fin 2))
  have hle_fr : nuclearNorm A ≤ √(A.rank : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖) :=
    nuclearNorm_le_sqrt_rank_mul_frobenius A
  refine le_of_sq_le_sq ?_ (by positivity)
  calc nuclearNorm A ^ 2
      ≤ (√(A.rank : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖)) ^ 2 :=
        pow_le_pow_left₀ (nuclearNorm_nonneg A) hle_fr 2
    _ = (A.rank : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ 2 * (2 * ‖A‖ ^ 2) := by
        exact mul_le_mul hrank hfr_sq (by positivity) (by positivity)
    _ = (2 * ‖A‖) ^ 2 := by ring

/-- Cofactor trace-pairing bound on $2 \times 2$ real matrices:
$|\langle \mathrm{cof}(A), E \rangle_{\mathrm{F}}| \le 2 \|A\|_{2 \to 2} \|E\|_{2 \to 2}$. -/
theorem abs_frobInner_cofactorFinTwo_le (A E : Matrix (Fin 2) (Fin 2) ℝ) :
    |frobInner (cofactorFinTwo A) E| ≤ 2 * ‖A‖ * ‖E‖ := by
  have htr : frobInner (cofactorFinTwo A) E = (Eᵀ * cofactorFinTwo A).trace := by
    rw [frobInner_def, Matrix.trace_mul_comm]
  rw [htr]
  calc |(Eᵀ * cofactorFinTwo A).trace|
      ≤ ‖E‖ * nuclearNorm (cofactorFinTwo A) :=
        abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm E (cofactorFinTwo A)
    _ = ‖E‖ * nuclearNorm A := by rw [nuclearNorm_cofactorFinTwo]
    _ ≤ ‖E‖ * (2 * ‖A‖) :=
        mul_le_mul_of_nonneg_left (nuclearNorm_fin_two_le_two_mul_l2_opNorm A) (norm_nonneg E)
    _ = 2 * ‖A‖ * ‖E‖ := by ring

/-- Planar Hadamard spectral bound: for every $2 \times 2$ real matrix $E$,
$|\det E| \le \|E\|_{2 \to 2}^2$. -/
theorem abs_det_fin_two_le_l2_opNorm_sq (E : Matrix (Fin 2) (Fin 2) ℝ) :
    |E.det| ≤ ‖E‖ ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, Matrix.det_fin_two]
  have hlag : (E 0 0 * E 1 1 - E 0 1 * E 1 0) ^ 2 ≤
      (E 0 0 ^ 2 + E 1 0 ^ 2) * (E 0 1 ^ 2 + E 1 1 ^ 2) := by
    nlinarith [sq_nonneg (E 0 0 * E 0 1 + E 1 0 * E 1 1)]
  have hc0 := col_sq_sum_le_l2_opNorm_sq E 0
  have hc1 := col_sq_sum_le_l2_opNorm_sq E 1
  calc (E 0 0 * E 1 1 - E 0 1 * E 1 0) ^ 2
      ≤ (E 0 0 ^ 2 + E 1 0 ^ 2) * (E 0 1 ^ 2 + E 1 1 ^ 2) := hlag
    _ ≤ ‖E‖ ^ 2 * ‖E‖ ^ 2 := mul_le_mul hc0 hc1 (by positivity) (by positivity)
    _ = (‖E‖ ^ 2) ^ 2 := by ring

/-- Sharp quadratic determinant increment bound for $2 \times 2$ real matrices:
$|\det(A + E) - \det A| \le 2 \|A\|_{2 \to 2} \|E\|_{2 \to 2} + \|E\|_{2 \to 2}^2$. -/
theorem abs_det_add_sub_det_le_fin_two (A E : Matrix (Fin 2) (Fin 2) ℝ) :
    |(A + E).det - A.det| ≤ 2 * ‖A‖ * ‖E‖ + ‖E‖ ^ 2 := by
  rw [det_add_sub_fin_two]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_frobInner_cofactorFinTwo_le A E) (abs_det_fin_two_le_l2_opNorm_sq E))

/-- Sharp quadratic determinant perturbation bound for $2 \times 2$ real matrices:
$|\det H - \det \widehat{H}| \le 2 \|\widehat{H}\|_{2 \to 2} \|H - \widehat{H}\|_{2 \to 2} +
\|H - \widehat{H}\|_{2 \to 2}^2$. -/
theorem abs_det_sub_det_le_fin_two (H Hhat : Matrix (Fin 2) (Fin 2) ℝ) :
    |H.det - Hhat.det| ≤ 2 * ‖Hhat‖ * ‖H - Hhat‖ + ‖H - Hhat‖ ^ 2 := by
  simpa only [add_sub_cancel] using abs_det_add_sub_det_le_fin_two Hhat (H - Hhat)

private lemma l2_opNorm_one_fin_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [Matrix.l2_opNorm_def]
  have hid : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hid]
  exact ContinuousLinearMap.norm_id

/-- Sharpness witness for `Matrix.abs_det_add_sub_det_le_fin_two`: for $A = I_2$ and $E = t I_2$
with $t \ge 0$, equality holds in the quadratic determinant perturbation bound. -/
theorem det_add_sub_det_eq_bound_fin_two_one {t : ℝ} (ht : 0 ≤ t) :
    |((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • 1).det - (1 : Matrix (Fin 2) (Fin 2) ℝ).det| =
      2 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ * ‖t • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
        ‖t • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 := by
  have hnorm_t : ‖t • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht, l2_opNorm_one_fin_two, mul_one]
  rw [l2_opNorm_one_fin_two, hnorm_t, Matrix.det_one, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hval : (1 + t) * (1 + t) - 0 - 1 = 2 * t + t ^ 2 := by ring
  rw [hval, abs_of_nonneg (by nlinarith)]

end PlanarDetPerturbation

/-! ### 2. Two-dimensional weighted Cauchy–Binet formula -/

section WeightedCauchyBinet

private lemma transpose_mul_diagonal_mul_apply {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (V : Matrix m n R) (β : m → R) (i j : n) :
    (Vᵀ * Matrix.diagonal β * V) i j = ∑ r : m, β r * V r i * V r j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- **Doubled 2D weighted Cauchy–Binet formula** over any commutative ring:
$2 \det(V^{\mathsf{T}} \mathrm{diag}(\beta) V) =
\sum_{r, t} \beta_r \beta_t (V_{r, 0} V_{t, 1} - V_{r, 1} V_{t, 0})^2$. -/
theorem two_mul_det_transpose_mul_diagonal_mul_fin_two {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (V : Matrix m (Fin 2) R) (β : m → R) :
    2 * (Vᵀ * Matrix.diagonal β * V).det =
      ∑ r : m, ∑ t : m, β r * β t * (V r 0 * V t 1 - V r 1 * V t 0) ^ 2 := by
  rw [Matrix.det_fin_two, transpose_mul_diagonal_mul_apply, transpose_mul_diagonal_mul_apply,
    transpose_mul_diagonal_mul_apply, transpose_mul_diagonal_mul_apply]
  have h1 : (∑ r : m, β r * V r 0 * V r 0) * (∑ t : m, β t * V t 1 * V t 1) =
      ∑ r : m, ∑ t : m, β r * β t * (V r 0 * V t 1) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h2 : (∑ r : m, β r * V r 0 * V r 0) * (∑ t : m, β t * V t 1 * V t 1) =
      ∑ r : m, ∑ t : m, β r * β t * (V r 1 * V t 0) ^ 2 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h3 : (∑ r : m, β r * V r 0 * V r 1) * (∑ t : m, β t * V t 1 * V t 0) =
      ∑ r : m, ∑ t : m, β r * β t * (V r 0 * V t 1 * (V r 1 * V t 0)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hsplit : 2 * ((∑ r : m, β r * V r 0 * V r 0) * (∑ t : m, β t * V t 1 * V t 1) -
      (∑ r : m, β r * V r 0 * V r 1) * (∑ t : m, β t * V t 1 * V t 0)) =
      (∑ r : m, ∑ t : m, β r * β t * (V r 0 * V t 1) ^ 2) +
        (∑ r : m, ∑ t : m, β r * β t * (V r 1 * V t 0) ^ 2) -
        2 * (∑ r : m, ∑ t : m, β r * β t * (V r 0 * V t 1 * (V r 1 * V t 0))) := by
    rw [← h1, ← h2, ← h3]
    ring
  rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- **Ordered-pair 2D weighted Cauchy–Binet formula** over any commutative ring and finite linearly
ordered index type:
$\det(V^{\mathsf{T}} \mathrm{diag}(\beta) V) =
\sum_{r < t} \beta_r \beta_t (V_{r, 0} V_{t, 1} - V_{r, 1} V_{t, 0})^2$. -/
theorem det_transpose_mul_diagonal_mul_fin_two {m R : Type*} [Fintype m] [LinearOrder m]
    [LocallyFiniteOrderTop m] [CommRing R] (V : Matrix m (Fin 2) R) (β : m → R) :
    (Vᵀ * Matrix.diagonal β * V).det =
      ∑ r : m, ∑ t ∈ Finset.Ioi r, β r * β t * (V r 0 * V t 1 - V r 1 * V t 0) ^ 2 := by
  let f : m → m → R := fun r t ↦
    β r * β t * (V r 0 * V r 0 * (V t 1 * V t 1) - V r 0 * V r 1 * (V t 1 * V t 0))
  have hdet : (Vᵀ * Matrix.diagonal β * V).det = ∑ r : m, ∑ t : m, f r t := by
    rw [Matrix.det_fin_two, transpose_mul_diagonal_mul_apply, transpose_mul_diagonal_mul_apply,
      transpose_mul_diagonal_mul_apply, transpose_mul_diagonal_mul_apply]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [f]
    ring
  have hpart (r : m) : ∑ t : m, f r t =
      (∑ t ∈ Finset.univ.filter (· < r), f r t) + (∑ t ∈ Finset.Ioi r, f r t) := by
    have huniv : (Finset.univ : Finset m) =
        insert r (Finset.univ.filter (· < r) ∪ Finset.Ioi r) := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy t r with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hr_not : r ∉ Finset.univ.filter (· < r) ∪ Finset.Ioi r := by
      simp
    have hdisj : Disjoint (Finset.univ.filter (· < r)) (Finset.Ioi r) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi] at ht1 ht2
      exact lt_asymm ht1 ht2
    have hdiag : f r r = 0 := by dsimp only [f]; ring
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hr_not, hdiag, zero_add, Finset.sum_union hdisj]
  have hswap : ∑ r : m, ∑ t ∈ Finset.univ.filter (· < r), f r t =
      ∑ r : m, ∑ t ∈ Finset.Ioi r, f t r := by
    calc ∑ r : m, ∑ t ∈ Finset.univ.filter (· < r), f r t
        = ∑ r : m, ∑ t : m, if t < r then f r t else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_filter]
      _ = ∑ t : m, ∑ r : m, if t < r then f r t else 0 := Finset.sum_comm
      _ = ∑ t : m, ∑ r ∈ Finset.Ioi t, f r t := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_filter]
            congr 1
            ext r
            simp
  rw [hdet]
  simp_rw [hpart]
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [f]
  ring

end WeightedCauchyBinet

/-! ### 3. Weighted $\ell^\infty$ norm and nonnegative contractive resolvents -/

section WeightedInfNorm

variable {m : Type*} [Fintype m]

/-- The positive-weight $\ell^\infty$ norm $\|v\|_{\infty, \eta} = \max_r |v_r / \eta_r|$ on
finite-dimensional real vectors `m → ℝ`. -/
noncomputable def weightedInfNorm (η v : m → ℝ) : ℝ :=
  ((Finset.univ.sup fun r ↦ ‖v r / η r‖₊ : ℝ≥0) : ℝ)

/-- Definitional formula for `Matrix.weightedInfNorm`. -/
theorem weightedInfNorm_def (η v : m → ℝ) :
    weightedInfNorm η v = ((Finset.univ.sup fun r ↦ ‖v r / η r‖₊ : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `Matrix.weightedInfNorm`. -/
theorem weightedInfNorm_nonneg (η v : m → ℝ) : 0 ≤ weightedInfNorm η v :=
  NNReal.coe_nonneg _

/-- Characterization of upper bounds on `Matrix.weightedInfNorm` for `0 ≤ C`. -/
theorem weightedInfNorm_le_iff {η v : m → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    weightedInfNorm η v ≤ C ↔ ∀ r, |v r / η r| ≤ C := by
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  change ((Finset.univ.sup fun r ↦ ‖v r / η r‖₊ : ℝ≥0) : ℝ) ≤ (Cnn : ℝ) ↔ _
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ ?_⟩
  · have hr := h r (Finset.mem_univ r)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at hr
    exact hr
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact h r

/-- Coordinatewise ratio bound $|v_r / \eta_r| \le \|v\|_{\infty, \eta}$. -/
theorem abs_div_le_weightedInfNorm (η v : m → ℝ) (r : m) :
    |v r / η r| ≤ weightedInfNorm η v :=
  (weightedInfNorm_le_iff (weightedInfNorm_nonneg η v)).mp le_rfl r

/-- Weighted coordinatewise bound $|v_r| \le \|v\|_{\infty, \eta}\, \eta_r$ for strictly positive
weights $\eta_r > 0$. -/
theorem abs_le_weightedInfNorm_mul {η : m → ℝ} (hη : ∀ r, 0 < η r) (v : m → ℝ) (r : m) :
    |v r| ≤ weightedInfNorm η v * η r := by
  have h := abs_div_le_weightedInfNorm η v r
  rw [abs_div, abs_of_pos (hη r), div_le_iff₀ (hη r)] at h
  exact h

@[simp, grind =]
theorem weightedInfNorm_zero (η : m → ℝ) : weightedInfNorm η 0 = 0 := by
  refine le_antisymm ?_ (weightedInfNorm_nonneg η 0)
  rw [weightedInfNorm_le_iff le_rfl]
  intro r
  simp

@[simp, grind =]
theorem weightedInfNorm_neg (η v : m → ℝ) : weightedInfNorm η (-v) = weightedInfNorm η v := by
  rw [weightedInfNorm_def, weightedInfNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun r _ ↦ ?_
  simp [neg_div]

@[simp, grind =]
theorem weightedInfNorm_smul (η : m → ℝ) (c : ℝ) (v : m → ℝ) :
    weightedInfNorm η (c • v) = |c| * weightedInfNorm η v := by
  refine le_antisymm ?_ ?_
  · rw [weightedInfNorm_le_iff (mul_nonneg (abs_nonneg c) (weightedInfNorm_nonneg η v))]
    intro r
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_div_le_weightedInfNorm η v r) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      rw [weightedInfNorm_le_iff (div_nonneg (weightedInfNorm_nonneg η (c • v)) hpos.le)]
      intro r
      rw [le_div_iff₀' hpos]
      simpa only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, abs_mul] using
        abs_div_le_weightedInfNorm η (c • v) r

/-- Subadditivity (triangle inequality) of `Matrix.weightedInfNorm`. -/
theorem weightedInfNorm_add_le (η u v : m → ℝ) :
    weightedInfNorm η (u + v) ≤ weightedInfNorm η u + weightedInfNorm η v := by
  rw [weightedInfNorm_le_iff (add_nonneg (weightedInfNorm_nonneg η u) (weightedInfNorm_nonneg η v))]
  intro r
  rw [Pi.add_apply, add_div]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_div_le_weightedInfNorm η u r) (abs_div_le_weightedInfNorm η v r))

/-- Definiteness of `Matrix.weightedInfNorm` for everywhere nonzero weights. -/
theorem weightedInfNorm_eq_zero_iff {η : m → ℝ} (hη : ∀ r, η r ≠ 0) {v : m → ℝ} :
    weightedInfNorm η v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ by simp [h]⟩
  have hle : |v r / η r| ≤ 0 := h ▸ abs_div_le_weightedInfNorm η v r
  have h0 : v r / η r = 0 := abs_nonpos_iff.mp hle
  exact (div_eq_zero_iff.mp h0).resolve_right (hη r)

/-- With constant unit weights $\eta \equiv 1$, `Matrix.weightedInfNorm` coincides with the
standard $\ell^\infty$ norm on `m → ℝ`. -/
@[simp, grind =]
theorem weightedInfNorm_one_eq_pi_norm (v : m → ℝ) :
    weightedInfNorm (fun _ ↦ 1) v = ‖v‖ := by
  rw [weightedInfNorm_def, Pi.norm_def]
  simp only [div_one]

end WeightedInfNorm

section WeightedResolvent

variable {m : Type*} [Fintype m]

private lemma nonneg_of_mulVec_le_of_pos {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hM0 : M.IsEntrywiseNonneg) (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) (r : m) :
    0 ≤ q := by
  have h1 : 0 ≤ (M *ᵥ η) r := hM0.mulVec_nonneg (fun j ↦ (hη j).le) r
  have h2 : 0 ≤ q * η r := h1.trans (hMη r)
  exact nonneg_of_mul_nonneg_left h2 (hη r)

private lemma mulVec_le_of_entrywise_le {M W : Matrix m m ℝ} {η : m → ℝ}
    (hη : ∀ j, 0 ≤ η j) (hMW : ∀ i j, M i j ≤ W i j) (r : m) :
    (M *ᵥ η) r ≤ (W *ᵥ η) r :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hMW r j) (hη j)

/-- Entrywise monotonicity of `Matrix.linftyOpNorm` on entrywise nonnegative matrices. -/
theorem linftyOpNorm_le_of_entrywise_le {M W : Matrix m m ℝ}
    (hM0 : M.IsEntrywiseNonneg) (hMW : ∀ i j, M i j ≤ W i j) :
    M.linftyOpNorm ≤ W.linftyOpNorm := by
  rw [linftyOpNorm_def, linftyOpNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
    (Finset.le_sup (f := fun r : m ↦ ∑ c : m, ‖W r c‖₊) (Finset.mem_univ i))
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg (hM0 i j),
    Real.norm_of_nonneg ((hM0 i j).trans (hMW i j))]
  exact hMW i j

/-- Weighted $\ell^\infty$ operator bound: if `M` is entrywise nonnegative and satisfies
$M \eta \le q \eta$ for a strictly positive weight vector $\eta$, then
$\|M v\|_{\infty, \eta} \le q \|v\|_{\infty, \eta}$ for every $v : m \to \mathbb{R}$. -/
theorem weightedInfNorm_mulVec_le_of_mulVec_le {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hM0 : M.IsEntrywiseNonneg) (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r)
    (v : m → ℝ) :
    weightedInfNorm η (M *ᵥ v) ≤ q * weightedInfNorm η v := by
  cases isEmpty_or_nonempty m with
  | inl _ =>
    have h1 : weightedInfNorm η (M *ᵥ v) = 0 := by
      rw [weightedInfNorm_def]
      simp
    have h2 : weightedInfNorm η v = 0 := by
      rw [weightedInfNorm_def]
      simp
    rw [h1, h2, mul_zero]
  | inr _ =>
    obtain ⟨r₀⟩ := ‹Nonempty m›
    have hq0 : 0 ≤ q := nonneg_of_mulVec_le_of_pos hη hM0 hMη r₀
    rw [weightedInfNorm_le_iff (mul_nonneg hq0 (weightedInfNorm_nonneg η v))]
    intro r
    rw [abs_div, abs_of_pos (hη r), div_le_iff₀ (hη r)]
    calc |(M *ᵥ v) r|
        = |∑ j : m, M r j * v j| := rfl
      _ ≤ ∑ j : m, |M r j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : m, M r j * |v j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hM0 r j)]
      _ ≤ ∑ j : m, M r j * (weightedInfNorm η v * η j) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (abs_le_weightedInfNorm_mul hη v j) (hM0 r j)
      _ = weightedInfNorm η v * (M *ᵥ η) r := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ weightedInfNorm η v * (q * η r) :=
            mul_le_mul_of_nonneg_left (hMη r) (weightedInfNorm_nonneg η v)
      _ = q * weightedInfNorm η v * η r := by ring

/-- For an entrywise nonnegative matrix `W` with `W.linftyOpNorm ≤ q`, every row sum is bounded by
`q * 1`. -/
theorem mulVec_one_le_of_linftyOpNorm_le {W : Matrix m m ℝ} {q : ℝ}
    (hW : W.IsEntrywiseNonneg) (hq : W.linftyOpNorm ≤ q) (r : m) :
    (W *ᵥ fun _ ↦ (1 : ℝ)) r ≤ q * 1 := by
  rw [mul_one, Matrix.mulVec, dotProduct]
  have hsum : (∑ j : m, W r j * 1) = ((∑ j : m, ‖W r j‖₊ : ℝ≥0) : ℝ) := by
    simp only [mul_one, NNReal.coe_sum, coe_nnNorm]
    refine Finset.sum_congr rfl fun j _ ↦ (Real.norm_of_nonneg (hW r j)).symm
  rw [hsum]
  refine le_trans ?_ hq
  rw [linftyOpNorm_def, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun i : m ↦ ∑ j : m, ‖W i j‖₊) (Finset.mem_univ r)

end WeightedResolvent

section WeightedResolventPow

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Iterated weighted contraction bound: if `M` is entrywise nonnegative and $M \eta \le q \eta$
with $\eta > 0$, then $(M^k \eta)_r \le q^k \eta_r$ for every $k \in \mathbb{N}$ and $r \in m$. -/
theorem pow_mulVec_le_of_weighted_bound {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hM0 : M.IsEntrywiseNonneg) (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) :
    ∀ (k : ℕ) (r : m), ((M ^ k) *ᵥ η) r ≤ q ^ k * η r := by
  intro k
  induction k with
  | zero =>
    intro r
    simp
  | succ k ih =>
    intro r
    have hq0 : 0 ≤ q := nonneg_of_mulVec_le_of_pos hη hM0 hMη r
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    calc (M *ᵥ ((M ^ k) *ᵥ η)) r
        = ∑ j : m, M r j * ((M ^ k) *ᵥ η) j := rfl
      _ ≤ ∑ j : m, M r j * (q ^ k * η j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hM0 r j)
      _ = q ^ k * (M *ᵥ η) r := by
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ q ^ k * (q * η r) := mul_le_mul_of_nonneg_left (hMη r) (pow_nonneg hq0 k)
      _ = q * q ^ k * η r := by ring

end WeightedResolventPow

section WeightedPerron

variable {m : Type*} [Fintype m]

/-- **Collatz–Wielandt upper bound**: if `M` is entrywise nonnegative and $M \eta \le q \eta$ for a
strictly positive vector $\eta$ and $q \ge 0$, then `M.perronRoot ≤ q`. -/
theorem perronRoot_le_of_mulVec_le {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq0 : 0 ≤ q) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) :
    M.perronRoot ≤ q := by
  classical
  cases isEmpty_or_nonempty m with
  | inl _ =>
    rw [perronRoot_eq_zero_of_isEmpty]
    exact hq0
  | inr _ =>
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := lt_of_le_of_lt hq0 hθ
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ ∑ j : m, η i / η j
    have hratio_lt : q / θ < 1 := (div_lt_one hθ_pos).mpr hθ
    have hlim : Tendsto (fun n : ℕ ↦ C * (q / θ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0 hθ_pos.le) hratio_lt).const_mul C
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
    have hn : 0 < N + 1 := Nat.succ_pos N
    have hrow : ∀ i : m, ∑ j : m, (M ^ (N + 1)) i j < θ ^ (N + 1) := fun i ↦ by
      have hterm (j : m) : (M ^ (N + 1)) i j ≤ (η i / η j) * q ^ (N + 1) := by
        have h1 : (M ^ (N + 1)) i j * η j ≤ ((M ^ (N + 1)) *ᵥ η) i := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.single_le_sum
            (fun l _ ↦ mul_nonneg ((hM0.pow (N + 1)) i l) (hη l).le) (Finset.mem_univ j)
        have h2 := h1.trans (pow_mulVec_le_of_weighted_bound hη hM0 hMη (N + 1) i)
        rw [div_mul_eq_mul_div, le_div_iff₀ (hη j)]
        linarith
      have hsum_le : ∑ j : m, (M ^ (N + 1)) i j ≤ C * q ^ (N + 1) := by
        calc ∑ j : m, (M ^ (N + 1)) i j
            ≤ ∑ j : m, (η i / η j) * q ^ (N + 1) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (∑ j : m, η i / η j) * q ^ (N + 1) := (Finset.sum_mul _ _ _).symm
          _ ≤ C * q ^ (N + 1) :=
              mul_le_mul_of_nonneg_right
                (Finset.le_sup' (f := fun x : m ↦ ∑ j : m, η x / η j) (Finset.mem_univ i))
                (pow_nonneg hq0 _)
      have hlt1 : C * (q / θ) ^ (N + 1) < 1 := hN (N + 1) (Nat.le_succ N)
      have hlt2 : C * q ^ (N + 1) < θ ^ (N + 1) := by
        have hpos : 0 < θ ^ (N + 1) := pow_pos hθ_pos _
        rw [div_pow, mul_div_assoc', div_lt_one hpos] at hlt1
        exact hlt1
      exact hsum_le.trans_lt hlt2
    have hlt := perronRoot_lt_of_pow_rowSum_lt hM0 hn hrow
    exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg M) hθ_pos.le hn.ne').mp hlt)

private lemma perronRoot_lt_one_of_weighted_bound {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) :
    M.perronRoot < 1 := by
  cases isEmpty_or_nonempty m with
  | inl _ => rw [perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  | inr _ =>
    obtain ⟨r₀⟩ := ‹Nonempty m›
    have hq0 : 0 ≤ q := nonneg_of_mulVec_le_of_pos hη hM0 hMη r₀
    exact (perronRoot_le_of_mulVec_le hη hq0 hM0 hMη).trans_lt hq1

end WeightedPerron

section WeightedResolventInv

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If `M` is entrywise nonnegative and $M \eta \le q \eta$ for $\eta > 0$ and $q < 1$, then
`1 - M` is a unit. -/
theorem isUnit_one_sub_of_weighted_bound {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) :
    IsUnit ((1 : Matrix m m ℝ) - M) :=
  isUnit_one_sub_of_perronRoot_lt_one (perronRoot_lt_one_of_weighted_bound hη hq1 hM0 hMη)

/-- Under a weighted contraction bound $M \eta \le q \eta$ ($q < 1$, $\eta > 0$, $M \ge 0$), the
Neumann series $\sum_{k=0}^\infty M^k$ converges to $(1 - M)^{-1}$. -/
theorem hasSum_pow_inv_one_sub_of_weighted_bound {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) :
    HasSum (fun k : ℕ ↦ M ^ k) ((1 : Matrix m m ℝ) - M)⁻¹ :=
  hasSum_pow_inv_one_sub_of_perronRoot_lt_one (perronRoot_lt_one_of_weighted_bound hη hq1 hM0 hMη)

/-- Under a weighted contraction bound $M \eta \le q \eta$ ($q < 1$, $\eta > 0$, $M \ge 0$), the
resolvent $(1 - M)^{-1}$ is entrywise nonnegative. -/
theorem inv_one_sub_isEntrywiseNonneg_of_weighted_bound {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) :
    ((1 : Matrix m m ℝ) - M)⁻¹.IsEntrywiseNonneg :=
  inv_one_sub_nonneg_of_perronRoot_lt_one hM0 (perronRoot_lt_one_of_weighted_bound hη hq1 hM0 hMη)

/-- Under a weighted contraction bound $M \eta \le q \eta$ ($q < 1$, $\eta > 0$, $M \ge 0$), the
resolvent $(1 - M)^{-1}$ entrywise dominates the identity matrix. -/
theorem one_le_inv_one_sub_of_weighted_bound {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) (i j : m) :
    (1 : Matrix m m ℝ) i j ≤ ((1 : Matrix m m ℝ) - M)⁻¹ i j := by
  have hhas : HasSum (fun k : ℕ ↦ (M ^ k) i j) (((1 : Matrix m m ℝ) - M)⁻¹ i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp (hasSum_pow_inv_one_sub_of_weighted_bound hη hq1 hM0 hMη) i) j
  rw [← hhas.tsum_eq]
  simpa only [pow_zero] using hhas.summable.le_tsum 0 fun k _ ↦ hM0.pow k i j

private lemma pow_le_pow_of_entrywise_le {M₁ M₂ : Matrix m m ℝ}
    (hM₁ : M₁.IsEntrywiseNonneg) (hM₁₂ : ∀ i j, M₁ i j ≤ M₂ i j) :
    ∀ (k : ℕ) (i j : m), (M₁ ^ k) i j ≤ (M₂ ^ k) i j := by
  intro k
  have hM₂ : M₂.IsEntrywiseNonneg := fun i j ↦ (hM₁ i j).trans (hM₁₂ i j)
  induction k with
  | zero =>
    intro i j
    simp
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul (ih i l) (hM₁₂ l j) (hM₁ l j) (hM₂.pow k i l)

/-- **Entrywise monotonicity of the resolvent** under a weighted contraction bound: if
$0 \le M_1 \le M_2$ entrywise and $M_2 \eta \le q \eta$ ($q < 1$, $\eta > 0$), then
$(1 - M_1)^{-1} \le (1 - M_2)^{-1}$ entrywise. -/
theorem inv_one_sub_mono_of_weighted_bound {M₁ M₂ : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM₁ : M₁.IsEntrywiseNonneg)
    (hM₁₂ : ∀ i j, M₁ i j ≤ M₂ i j) (hM₂η : ∀ r, (M₂ *ᵥ η) r ≤ q * η r) (i j : m) :
    ((1 : Matrix m m ℝ) - M₁)⁻¹ i j ≤ ((1 : Matrix m m ℝ) - M₂)⁻¹ i j := by
  have hM₂ : M₂.IsEntrywiseNonneg := fun a b ↦ (hM₁ a b).trans (hM₁₂ a b)
  have hM₁η : ∀ r, (M₁ *ᵥ η) r ≤ q * η r := fun r ↦
    (mulVec_le_of_entrywise_le (fun l ↦ (hη l).le) hM₁₂ r).trans (hM₂η r)
  have h1 : HasSum (fun k : ℕ ↦ (M₁ ^ k) i j) (((1 : Matrix m m ℝ) - M₁)⁻¹ i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp (hasSum_pow_inv_one_sub_of_weighted_bound hη hq1 hM₁ hM₁η) i) j
  have h2 : HasSum (fun k : ℕ ↦ (M₂ ^ k) i j) (((1 : Matrix m m ℝ) - M₂)⁻¹ i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp (hasSum_pow_inv_one_sub_of_weighted_bound hη hq1 hM₂ hM₂η) i) j
  exact hasSum_le (fun k ↦ pow_le_pow_of_entrywise_le hM₁ hM₁₂ k i j) h1 h2

/-- Weighted resolvent-vector bound: under $M \ge 0$, $\eta > 0$, $q < 1$, and $M \eta \le q \eta$,
$((1 - M)^{-1} \eta)_r \le (1 - q)^{-1} \eta_r$ for every $r \in m$. -/
theorem inv_one_sub_mulVec_le_of_weighted_bound {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) (r : m) :
    (((1 : Matrix m m ℝ) - M)⁻¹ *ᵥ η) r ≤ (1 - q)⁻¹ * η r := by
  have hq0 : 0 ≤ q := nonneg_of_mulVec_le_of_pos hη hM0 hMη r
  have hhas_mat := hasSum_pow_inv_one_sub_of_weighted_bound hη hq1 hM0 hMη
  have hhas_vec : HasSum (fun k : ℕ ↦ ((M ^ k) *ᵥ η) r)
      ((((1 : Matrix m m ℝ) - M)⁻¹ *ᵥ η) r) := by
    have hterm (j : m) :
        HasSum (fun k : ℕ ↦ (M ^ k) r j * η j) ((((1 : Matrix m m ℝ) - M)⁻¹ r j) * η j) :=
      (Pi.hasSum.mp (Pi.hasSum.mp hhas_mat r) j).mul_right (η j)
    simpa only [Matrix.mulVec, dotProduct] using hasSum_sum fun j _ ↦ hterm j
  have hhas_geom : HasSum (fun k : ℕ ↦ q ^ k * η r) ((1 - q)⁻¹ * η r) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_right (η r)
  exact hasSum_le (fun k ↦ pow_mulVec_le_of_weighted_bound hη hM0 hMη k r) hhas_vec hhas_geom

/-- Weighted $\ell^\infty$ operator-norm bound for the resolvent: under $M \ge 0$, $\eta > 0$,
$q < 1$, and $M \eta \le q \eta$,
$\|(1 - M)^{-1} v\|_{\infty, \eta} \le (1 - q)^{-1} \|v\|_{\infty, \eta}$. -/
theorem weightedInfNorm_inv_one_sub_mulVec_le {M : Matrix m m ℝ} {η : m → ℝ} {q : ℝ}
    (hη : ∀ r, 0 < η r) (hq1 : q < 1) (hM0 : M.IsEntrywiseNonneg)
    (hMη : ∀ r, (M *ᵥ η) r ≤ q * η r) (v : m → ℝ) :
    weightedInfNorm η (((1 : Matrix m m ℝ) - M)⁻¹ *ᵥ v) ≤ (1 - q)⁻¹ * weightedInfNorm η v :=
  weightedInfNorm_mulVec_le_of_mulVec_le hη
    (inv_one_sub_isEntrywiseNonneg_of_weighted_bound hη hq1 hM0 hMη)
    (inv_one_sub_mulVec_le_of_weighted_bound hη hq1 hM0 hMη) v

/-! ### 4. Unweighted $\ell^\infty$ operator-norm specializations -/

/-- If `M` is entrywise nonnegative with `M.linftyOpNorm ≤ q` and `q < 1`, then `1 - M` is a unit.
-/
theorem isUnit_one_sub_of_linftyOpNorm_le {M : Matrix m m ℝ} {q : ℝ}
    (hM0 : M.IsEntrywiseNonneg) (hq : M.linftyOpNorm ≤ q) (hq1 : q < 1) :
    IsUnit ((1 : Matrix m m ℝ) - M) :=
  isUnit_one_sub_of_weighted_bound (fun _ ↦ zero_lt_one) hq1 hM0
    (mulVec_one_le_of_linftyOpNorm_le hM0 hq)

/-- If `M` is entrywise nonnegative with `M.linftyOpNorm ≤ q` and `q < 1`, then the Neumann series
$\sum_{k=0}^\infty M^k$ converges to $(1 - M)^{-1}$. -/
theorem hasSum_pow_inv_one_sub_of_linftyOpNorm_le {M : Matrix m m ℝ} {q : ℝ}
    (hM0 : M.IsEntrywiseNonneg) (hq : M.linftyOpNorm ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ ↦ M ^ k) ((1 : Matrix m m ℝ) - M)⁻¹ :=
  hasSum_pow_inv_one_sub_of_weighted_bound (fun _ ↦ zero_lt_one) hq1 hM0
    (mulVec_one_le_of_linftyOpNorm_le hM0 hq)

/-- If `M` is entrywise nonnegative with `M.linftyOpNorm ≤ q` and `q < 1`, then $(1 - M)^{-1}$ is
entrywise nonnegative. -/
theorem inv_one_sub_isEntrywiseNonneg_of_linftyOpNorm_le {M : Matrix m m ℝ} {q : ℝ}
    (hM0 : M.IsEntrywiseNonneg) (hq : M.linftyOpNorm ≤ q) (hq1 : q < 1) :
    ((1 : Matrix m m ℝ) - M)⁻¹.IsEntrywiseNonneg :=
  inv_one_sub_isEntrywiseNonneg_of_weighted_bound (fun _ ↦ zero_lt_one) hq1 hM0
    (mulVec_one_le_of_linftyOpNorm_le hM0 hq)

/-- If `M` is entrywise nonnegative with `M.linftyOpNorm ≤ q` and `q < 1`, then $(1 - M)^{-1}$
entrywise dominates the identity matrix. -/
theorem one_le_inv_one_sub_of_linftyOpNorm_le {M : Matrix m m ℝ} {q : ℝ}
    (hM0 : M.IsEntrywiseNonneg) (hq : M.linftyOpNorm ≤ q) (hq1 : q < 1) (i j : m) :
    (1 : Matrix m m ℝ) i j ≤ ((1 : Matrix m m ℝ) - M)⁻¹ i j :=
  one_le_inv_one_sub_of_weighted_bound (fun _ ↦ zero_lt_one) hq1 hM0
    (mulVec_one_le_of_linftyOpNorm_le hM0 hq) i j

/-- Entrywise monotonicity of $(1 - M)^{-1}$ under an unweighted $\ell^\infty$ contraction bound:
if $0 \le M_1 \le M_2$ and $\|M_2\|_\infty \le q < 1$, then $(1 - M_1)^{-1} \le (1 - M_2)^{-1}$
entrywise. -/
theorem inv_one_sub_mono_of_linftyOpNorm_le {M₁ M₂ : Matrix m m ℝ} {q : ℝ}
    (hM₁ : M₁.IsEntrywiseNonneg) (hM₁₂ : ∀ i j, M₁ i j ≤ M₂ i j)
    (hq : M₂.linftyOpNorm ≤ q) (hq1 : q < 1) (i j : m) :
    ((1 : Matrix m m ℝ) - M₁)⁻¹ i j ≤ ((1 : Matrix m m ℝ) - M₂)⁻¹ i j :=
  inv_one_sub_mono_of_weighted_bound (fun _ ↦ zero_lt_one) hq1 hM₁ hM₁₂
    (mulVec_one_le_of_linftyOpNorm_le (fun a b ↦ (hM₁ a b).trans (hM₁₂ a b)) hq) i j

/-- Unweighted $\ell^\infty$ resolvent norm bound: if $M \ge 0$ satisfies $\|M\|_\infty \le q < 1$,
then $\|(1 - M)^{-1}\|_\infty \le (1 - q)^{-1}$. -/
theorem linftyOpNorm_inv_one_sub_le {M : Matrix m m ℝ} {q : ℝ}
    (hM0 : M.IsEntrywiseNonneg) (hq : M.linftyOpNorm ≤ q) (hq1 : q < 1) :
    ((1 : Matrix m m ℝ) - M)⁻¹.linftyOpNorm ≤ (1 - q)⁻¹ := by
  have hnonneg := inv_one_sub_isEntrywiseNonneg_of_linftyOpNorm_le hM0 hq hq1
  have hinv_pos : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
  let C : ℝ≥0 := ⟨(1 - q)⁻¹, hinv_pos⟩
  rw [linftyOpNorm_def]
  change ((Finset.univ.sup fun i : m ↦ ∑ j : m, ‖((1 : Matrix m m ℝ) - M)⁻¹ i j‖₊ : ℝ≥0) : ℝ) ≤
    (C : ℝ)
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  intro r _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  have hsum : (∑ j : m, (‖((1 : Matrix m m ℝ) - M)⁻¹ r j‖₊ : ℝ)) =
      (((1 : Matrix m m ℝ) - M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) r := by
    simp only [Matrix.mulVec, dotProduct, mul_one, coe_nnNorm]
    refine Finset.sum_congr rfl fun j _ ↦ Real.norm_of_nonneg (hnonneg r j)
  rw [hsum]
  change (((1 : Matrix m m ℝ) - M)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) r ≤ (1 - q)⁻¹
  simpa only [mul_one] using
    inv_one_sub_mulVec_le_of_weighted_bound (fun _ ↦ zero_lt_one) hq1 hM0
      (mulVec_one_le_of_linftyOpNorm_le hM0 hq) r

end WeightedResolventInv

/-! ### 5. Collatz–Wielandt positive weight existence -/

section CollatzWielandt

variable {m : Type*} [Fintype m]

/-- **Collatz–Wielandt positive weight existence**: for any entrywise nonnegative matrix `W` on a
nonempty finite index type and any $q > \rho(W)$, there exists a strictly positive weight vector
$\eta : m \to \mathbb{R}$ normalized by $\max_r \eta_r = 1$ such that $(W \eta)_r \le q \eta_r$
for all $r \in m$. -/
theorem exists_pos_weight_mulVec_le_of_perronRoot_lt [Nonempty m] {W : Matrix m m ℝ}
    (hW : W.IsEntrywiseNonneg) {q : ℝ} (hq : W.perronRoot < q) :
    ∃ η : m → ℝ, (∀ r, 0 < η r) ∧ (∀ r, η r ≤ 1) ∧ (∃ r₀, η r₀ = 1) ∧
      (∀ r, (W *ᵥ η) r ≤ q * η r) := by
  classical
  have hq_pos : 0 < q := lt_of_le_of_lt (perronRoot_nonneg W) hq
  let R : Matrix m m ℝ := (q • (1 : Matrix m m ℝ) - W)⁻¹
  have hunit : IsUnit (q • (1 : Matrix m m ℝ) - W) := isUnit_smul_one_sub_of_perronRoot_lt hq
  have hR_nn : R.IsEntrywiseNonneg := inv_smul_one_sub_nonneg_of_perronRoot_lt hW hq
  have hmul : (q • (1 : Matrix m m ℝ) - W) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  let v : m → ℝ := R *ᵥ fun _ ↦ (1 : ℝ)
  have hv_nn : ∀ r, 0 ≤ v r := hR_nn.mulVec_nonneg fun _ ↦ zero_le_one
  have hWv_nn : ∀ r, 0 ≤ (W *ᵥ v) r := hW.mulVec_nonneg hv_nn
  have hrel : ∀ r, q * v r - (W *ᵥ v) r = 1 := fun r ↦ by
    have h := congrFun (congrArg (fun A ↦ A *ᵥ fun _ : m ↦ (1 : ℝ)) hmul) r
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    simpa only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  have hv_pos : ∀ r, 0 < v r := fun r ↦ by
    have hqv : 0 < q * v r := by linarith [hrel r, hWv_nn r]
    exact pos_of_mul_pos_right hqv hq_pos.le
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hr₀_pos : 0 < v r₀ := hv_pos r₀
  let η : m → ℝ := (v r₀)⁻¹ • v
  refine ⟨η, fun r ↦ mul_pos (inv_pos.mpr hr₀_pos) (hv_pos r), fun r ↦ ?_,
    ⟨r₀, inv_mul_cancel₀ hr₀_pos.ne'⟩, fun r ↦ ?_⟩
  · change (v r₀)⁻¹ * v r ≤ 1
    rw [← div_eq_inv_mul, div_le_one hr₀_pos]
    exact hmax r (Finset.mem_univ r)
  · have hWv_le : (W *ᵥ v) r ≤ q * v r := by linarith [hrel r]
    have hsmul : (W *ᵥ η) r = (v r₀)⁻¹ * (W *ᵥ v) r := by
      simp [η, Matrix.mulVec_smul]
    rw [hsmul]
    calc (v r₀)⁻¹ * (W *ᵥ v) r
        ≤ (v r₀)⁻¹ * (q * v r) := mul_le_mul_of_nonneg_left hWv_le (inv_nonneg.mpr hr₀_pos.le)
      _ = q * η r := by simp [η]; ring

end CollatzWielandt

/-! ### 6. Spectral-radius endpoint non-attainment witness -/

section EndpointWitness

/-- The $2 \times 2$ upper Jordan block $\begin{pmatrix} r & 1 \\ 0 & r \end{pmatrix}$. -/
def finTwoJordanUpper (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then r else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional formula for `Matrix.finTwoJordanUpper`. -/
theorem finTwoJordanUpper_def (r : ℝ) :
    finTwoJordanUpper r =
      Matrix.of fun i j ↦ if i = j then r else if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.finTwoJordanUpper`. -/
@[simp, grind =]
theorem finTwoJordanUpper_apply (r : ℝ) (i j : Fin 2) :
    finTwoJordanUpper r i j = if i = j then r else if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- For `0 ≤ r`, `Matrix.finTwoJordanUpper r` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_finTwoJordanUpper {r : ℝ} (hr : 0 ≤ r) :
    (finTwoJordanUpper r).IsEntrywiseNonneg := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hr]

private lemma pow_finTwoJordanUpper (r : ℝ) (k : ℕ) :
    (finTwoJordanUpper r) ^ (k + 1) =
      Matrix.of fun i j ↦
        if i = j then r ^ (k + 1)
        else if i = 0 ∧ j = 1 then ((k : ℝ) + 1) * r ^ k
        else 0 := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

/-- For every `r ≥ 0`, the upper Jordan block `Matrix.finTwoJordanUpper r` has Perron root `r`. -/
theorem perronRoot_finTwoJordanUpper {r : ℝ} (hr : 0 ≤ r) :
    (finTwoJordanUpper r).perronRoot = r := by
  have hnn : (finTwoJordanUpper r).IsEntrywiseNonneg := isEntrywiseNonneg_finTwoJordanUpper hr
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := lt_of_le_of_lt hr hθ
    rcases hr.eq_or_lt with rfl | hr_pos
    · have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ((finTwoJordanUpper 0) ^ 2) i j < θ ^ 2 := fun i ↦ by
        rw [pow_finTwoJordanUpper 0 1, Fin.sum_univ_two]
        fin_cases i <;> simp [pow_pos hθ_pos 2]
      have hlt := perronRoot_lt_of_pow_rowSum_lt hnn (by omega : 0 < 2) hrow
      exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg _) hθ_pos.le (by omega)).mp hlt)
    · have hratio : 1 < θ / r := (one_lt_div hr_pos).mpr hθ
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (r + 1)) / (θ / r) ^ n) atTop (𝓝 0) := by
        have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hratio
        have h2 : Tendsto (fun n : ℕ ↦ (r + 1) / (θ / r) ^ n) atTop (𝓝 0) := by
          simpa only [pow_zero, one_div, mul_zero, ← div_eq_mul_inv] using
            (tendsto_pow_const_div_const_pow_of_one_lt 0 hratio).const_mul (r + 1)
        have hadd := h1.add h2
        simpa only [add_zero, pow_one, add_div] using hadd
      obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hθ_pos)).exists_forall_of_atTop
      have hn : 0 < N + 1 := Nat.succ_pos N
      have hrow : ∀ i : Fin 2,
          ∑ j : Fin 2, ((finTwoJordanUpper r) ^ (N + 1)) i j < θ ^ (N + 1) := fun i ↦ by
        rw [pow_finTwoJordanUpper r N, Fin.sum_univ_two]
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.of_apply, ↓reduceIte, Fin.isValue, zero_ne_one, and_self]
          have hltN : ((N : ℝ) + (r + 1)) / (θ / r) ^ N < θ := hN N le_rfl
          have hpos_div : 0 < (θ / r) ^ N := pow_pos (div_pos hθ_pos hr_pos) N
          rw [div_lt_iff₀ hpos_div, div_pow] at hltN
          have hrN : 0 < r ^ N := pow_pos hr_pos N
          have hmul := mul_lt_mul_of_pos_right hltN hrN
          rw [mul_div_assoc', div_mul_cancel₀ _ hrN.ne'] at hmul
          have hlhs : r ^ (N + 1) + ((N : ℝ) + 1) * r ^ N =
              ((N : ℝ) + (r + 1)) * r ^ N := by rw [pow_succ]; ring
          have hrhs : θ * θ ^ N = θ ^ (N + 1) := by rw [pow_succ']
          linarith
        · simp only [Fin.mk_one, Matrix.of_apply, Fin.isValue, one_ne_zero, false_and, ↓reduceIte,
            zero_add]
          exact pow_lt_pow_left₀ hθ hr hn.ne'
      have hlt := perronRoot_lt_of_pow_rowSum_lt hnn hn hrow
      exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg _) hθ_pos.le hn.ne').mp hlt)
  · refine le_perronRoot_of_le_rowSum hnn hr fun i ↦ ?_
    fin_cases i <;> simp [Fin.sum_univ_two]

/-- **Spectral-radius endpoint non-attainment witness**: for the upper Jordan block
`Matrix.finTwoJordanUpper r` and any strictly positive weight vector $\eta : \mathrm{Fin}\, 2 \to
\mathbb{R}$, the weighted ratio at coordinate $0$ strictly exceeds $r$. -/
theorem finTwoJordanUpper_weighted_ratio_gt (r : ℝ) {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) :
    r < ((finTwoJordanUpper r) *ᵥ η) 0 / η 0 := by
  rw [lt_div_iff₀ (hη 0)]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, finTwoJordanUpper_apply, ↓reduceIte,
    Fin.isValue, zero_ne_one, and_self, one_mul]
  linarith [hη 1]

end EndpointWitness

end Matrix
