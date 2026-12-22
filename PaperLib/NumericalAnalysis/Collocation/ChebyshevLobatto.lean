module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.SpecialFunctions.Artanh

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Chebyshev–Lobatto Spectral Collocation and Mapped Differentiation

This module develops the algebraic and analytic theory of Chebyshev–Lobatto spectral collocation
matrices on `[-1, 1]`, their exact discrete cosine transform (DCT) inversion, modal and physical
Chebyshev–Lobatto differentiation matrices over `ℝ` and `ℂ`, mapped collocation via `C¹` monotone
diffeomorphisms onto `(-1, 1)` (specializing to the hyperbolic tangent mapping `x ↦ tanh (a * x)`),
and concrete non-vacuity and aliasing-failure witnesses.

## Main declarations

* **Nodes and weights**: `Polynomial.Chebyshev.chebyshevLobattoAscNode` (`_def`, `_eq_cos`,
  `_mem_Icc`, `_eq_neg`, `_zero`, `_last`, `_mem_Ioo`),
  `Polynomial.Chebyshev.clenshawCurtisNode_last`, `Polynomial.Chebyshev.clenshawCurtisNode_rev`,
  `Polynomial.Chebyshev.strictMono_chebyshevLobattoAscNode`,
  `Polynomial.Chebyshev.injective_chebyshevLobattoAscNode`,
  `Polynomial.Chebyshev.lobattoEndpointWeight` (`_def`, `_zero`, `_last`, `_interior`, `_pos`,
  `_ne_zero`, `_rev`).
* **Evaluation & DCT matrices**: `Polynomial.Chebyshev.chebyshevEvalMatrix` (`_def`, `_apply`,
  `_eq_cos`), `Polynomial.Chebyshev.chebyshevDCTMatrix` (`_def`, `_apply`),
  `Polynomial.Chebyshev.chebyshevEvalAscMatrix` (`_def`, `_apply`, `_eq_rev`, `_eq_negOnePow_mul`),
  `Polynomial.Chebyshev.chebyshevDCTAscMatrix` (`_def`, `_apply`, `_eq_rev`),
  `Polynomial.Chebyshev.sum_two_div_lobattoEndpointWeight_mul_cos_eq_ite`,
  `Polynomial.Chebyshev.sum_two_div_lobattoEndpointWeight_mul_cos_mul_cos_eq_ite`,
  `Polynomial.Chebyshev.chebyshevDCTMatrix_mul_chebyshevEvalMatrix`,
  `Polynomial.Chebyshev.chebyshevEvalMatrix_mul_chebyshevDCTMatrix`,
  `Polynomial.Chebyshev.chebyshevDCTAscMatrix_mul_chebyshevEvalAscMatrix`,
  `Polynomial.Chebyshev.chebyshevEvalAscMatrix_mul_chebyshevDCTAscMatrix`,
  `Polynomial.Chebyshev.eq_sum_chebyshevDCTMatrix_mulVec`,
  `Polynomial.Chebyshev.eval_eq_sum_chebyshevDCTMatrix_mulVec`,
  `Polynomial.Chebyshev.eq_sum_chebyshevDCTAscMatrix_mulVec`,
  `Polynomial.Chebyshev.eval_eq_sum_chebyshevDCTAscMatrix_mulVec`.
* **Differentiation matrices**: `Polynomial.Chebyshev.chebyshevModalDiffMatrix` (`_def`, `_apply`,
  `_eq_zero_of_le`, `_eq_zero_of_even_sub`), `Polynomial.Chebyshev.derivative_T_eq_sum_modal`,
  `Polynomial.Chebyshev.chebyshevEvalMatrix_mulVec_chebyshevModalDiffMatrix`,
  `Polynomial.Chebyshev.chebyshevLobattoDiffMatrix` (`_def`),
  `Polynomial.Chebyshev.chebyshevLobattoAscDiffMatrix` (`_def`, `_apply_eq_rev`),
  `Polynomial.Chebyshev.chebyshevLobattoDiffMatrix_mulVec_eval`,
  `Polynomial.Chebyshev.chebyshevLobattoAscDiffMatrix_mulVec_eval`,
  `Polynomial.Chebyshev.chebyshevLobattoDiffMatrix_map_ofReal_mulVec_eval`,
  `Polynomial.Chebyshev.chebyshevLobattoAscDiffMatrix_map_ofReal_mulVec_eval`.
* **Mapped collocation & `tanh` map**: `Polynomial.Chebyshev.hasDerivAt_comp_of_hasDerivAt_inv`,
  `Polynomial.Chebyshev.hasDerivAt_of_comp_inv_eventuallyEq`,
  `Polynomial.Chebyshev.hasDerivAt_mapped_chebyshevLobattoAscDiffMatrix`,
  `Polynomial.Chebyshev.hasDerivAt_of_comp_inv_mapped_chebyshevLobattoAscDiffMatrix`,
  `Polynomial.Chebyshev.hasDerivAt_comp_of_hasDerivAt_inv_complex`,
  `Polynomial.Chebyshev.hasDerivAt_of_comp_inv_eventuallyEq_complex`,
  `Polynomial.Chebyshev.hasDerivAt_of_comp_inv_mapped_chebyshevLobattoAscDiffMatrix_complex`,
  `Polynomial.Chebyshev.hasDerivAt_tanh_mul`,
  `Polynomial.Chebyshev.hasDerivAt_tanh_mul_div_cosh_sq`,
  `Polynomial.Chebyshev.strictMono_tanh_mul`, `Polynomial.Chebyshev.bijOn_tanh_mul`,
  `Polynomial.Chebyshev.range_tanh_mul`, `Polynomial.Chebyshev.tanh_mul_artanh_div`,
  `Polynomial.Chebyshev.artanh_tanh_mul_div`,
  `Polynomial.Chebyshev.hasDerivAt_tanh_mul_at_artanh_div`,
  `Polynomial.Chebyshev.hasDerivAt_tanh_mapped_chebyshevLobattoAscDiffMatrix`,
  `Polynomial.Chebyshev.hasDerivAt_tanh_mapped_chebyshevLobattoAscDiffMatrix_complex`.
* **Witnesses**: `Polynomial.Chebyshev.chebyshevLobattoDiffMatrix_two_T_two`,
  `Polynomial.Chebyshev.chebyshevLobattoDiffMatrix_two_explicit_witness`,
  `Polynomial.Chebyshev.chebyshevLobattoDiffMatrix_one_X_sq_ne_derivative`,
  `Polynomial.Chebyshev.hasDerivAt_tanh_mapped_witness`.

## References

* Shikun Cui, Zhen Wang, *Numerical inverse scattering transform for the derivative nonlinear
  Schrodinger equation*, arXiv:2309.03106 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Matrix Polynomial

namespace Polynomial.Chebyshev

/-! ### Ascending Chebyshev–Lobatto Nodes and Endpoint Weights -/

section NodesAndWeights

/-- The $(n + 1)$ Chebyshev–Lobatto nodes in ascending order on $[-1, 1]$, obtained by reversing
`clenshawCurtisNode n`: $\chi_j = x_{n - j}^{\mathrm{CC}} = \cos((n - j)\pi / n)$. -/
noncomputable def chebyshevLobattoAscNode (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  clenshawCurtisNode n j.rev

/-- Definitional unfolding of `chebyshevLobattoAscNode` as the reversed Clenshaw–Curtis node. -/
theorem chebyshevLobattoAscNode_def (n : ℕ) (j : Fin (n + 1)) :
    chebyshevLobattoAscNode n j = clenshawCurtisNode n j.rev :=
  rfl

/-- Explicit cosine formula for `chebyshevLobattoAscNode`:
`chebyshevLobattoAscNode n j = cos ((n - j) * π / n)`. -/
theorem chebyshevLobattoAscNode_eq_cos (n : ℕ) (j : Fin (n + 1)) :
    chebyshevLobattoAscNode n j = Real.cos (((n - (j : ℕ) : ℕ) : ℝ) * Real.pi / n) := by
  rw [chebyshevLobattoAscNode_def, clenshawCurtisNode_eq_cos, Fin.val_rev,
    show n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) by omega]

/-- Every ascending Chebyshev–Lobatto node lies in $[-1, 1]$. -/
theorem chebyshevLobattoAscNode_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    chebyshevLobattoAscNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  clenshawCurtisNode_mem_Icc n j.rev

/-- For $n \ge 1$, the last descending Clenshaw–Curtis node equals $-1$. -/
@[simp, grind =]
theorem clenshawCurtisNode_last {n : ℕ} (hn : 1 ≤ n) :
    clenshawCurtisNode n (Fin.last n) = -1 := by
  rw [clenshawCurtisNode_def, Fin.val_last]
  exact node_eq_neg_one (Nat.pos_iff_ne_zero.mp hn)

/-- Reflection symmetry of descending Clenshaw–Curtis nodes for $n \ge 1$:
`clenshawCurtisNode n j.rev = -clenshawCurtisNode n j`. -/
theorem clenshawCurtisNode_rev {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    clenshawCurtisNode n j.rev = -clenshawCurtisNode n j := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [clenshawCurtisNode_eq_cos, clenshawCurtisNode_eq_cos, Fin.val_rev]
  have hcast : ((n + 1 - ((j : ℕ) + 1) : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
    rw [show n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) by omega, Nat.cast_sub hj_le]
  rw [hcast]
  have hang : ((n : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ) =
      Real.pi - (j : ℝ) * Real.pi / (n : ℝ) := by
    field_simp
  rw [hang, Real.cos_pi_sub]

/-- For $n \ge 1$, `chebyshevLobattoAscNode n j = -clenshawCurtisNode n j`. -/
theorem chebyshevLobattoAscNode_eq_neg {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    chebyshevLobattoAscNode n j = -clenshawCurtisNode n j :=
  clenshawCurtisNode_rev hn j

/-- For $n \ge 1$, the zeroth ascending Chebyshev–Lobatto node equals $-1$. -/
@[simp, grind =]
theorem chebyshevLobattoAscNode_zero {n : ℕ} (hn : 1 ≤ n) :
    chebyshevLobattoAscNode n 0 = -1 := by
  rw [chebyshevLobattoAscNode_def, Fin.rev_zero, clenshawCurtisNode_last hn]

/-- The last ascending Chebyshev–Lobatto node equals $1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem chebyshevLobattoAscNode_last (n : ℕ) :
    chebyshevLobattoAscNode n (Fin.last n) = 1 := by
  rw [chebyshevLobattoAscNode_def, Fin.rev_last, clenshawCurtisNode_zero]

/-- The ascending Chebyshev–Lobatto nodes are strictly increasing on `Fin (n + 1)`. -/
theorem strictMono_chebyshevLobattoAscNode (n : ℕ) :
    StrictMono (chebyshevLobattoAscNode n) := by
  intro i j hij
  exact strictAnti_clenshawCurtisNode n (Fin.rev_lt_rev.mpr hij)

/-- The ascending Chebyshev–Lobatto nodes are pairwise distinct on `Fin (n + 1)`. -/
theorem injective_chebyshevLobattoAscNode (n : ℕ) :
    Function.Injective (chebyshevLobattoAscNode n) :=
  (strictMono_chebyshevLobattoAscNode n).injective

/-- Every strictly interior ascending Chebyshev–Lobatto node ($0 < j < n$) lies in the open
interval $(-1, 1)$. -/
theorem chebyshevLobattoAscNode_mem_Ioo {n : ℕ} {j : Fin (n + 1)}
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    chebyshevLobattoAscNode n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hn : 1 ≤ n := by omega
  have h0_lt : (0 : Fin (n + 1)) < j := Fin.mk_lt_mk.mpr hj0
  have hj_lt : j < Fin.last n := Fin.mk_lt_mk.mpr hjn
  refine ⟨?_, ?_⟩
  · calc (-1 : ℝ) = chebyshevLobattoAscNode n 0 := (chebyshevLobattoAscNode_zero hn).symm
      _ < chebyshevLobattoAscNode n j := strictMono_chebyshevLobattoAscNode n h0_lt
  · calc chebyshevLobattoAscNode n j < chebyshevLobattoAscNode n (Fin.last n) :=
          strictMono_chebyshevLobattoAscNode n hj_lt
      _ = 1 := chebyshevLobattoAscNode_last n

/-- Endpoint multiplicity weight $c_k$ on `Fin (n + 1)`: equal to $2$ at the endpoints
$k = 0$ and $k = n$, and $1$ at strictly interior indices $0 < k < n$. -/
def lobattoEndpointWeight (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  if (k : ℕ) = 0 ∨ (k : ℕ) = n then 2 else 1

/-- Definitional formula for `lobattoEndpointWeight`. -/
theorem lobattoEndpointWeight_def (n : ℕ) (k : Fin (n + 1)) :
    lobattoEndpointWeight n k = if (k : ℕ) = 0 ∨ (k : ℕ) = n then 2 else 1 :=
  rfl

/-- At index $0$, the endpoint multiplicity weight equals $2$. -/
@[simp, grind =]
theorem lobattoEndpointWeight_zero (n : ℕ) : lobattoEndpointWeight n 0 = 2 := by
  simp [lobattoEndpointWeight_def]

/-- At index `Fin.last n`, the endpoint multiplicity weight equals $2$. -/
@[simp, grind =]
theorem lobattoEndpointWeight_last (n : ℕ) : lobattoEndpointWeight n (Fin.last n) = 2 := by
  simp [lobattoEndpointWeight_def]

/-- At any strictly interior index ($0 < k < n$), the endpoint multiplicity weight equals $1$. -/
theorem lobattoEndpointWeight_interior {n : ℕ} {k : Fin (n + 1)}
    (hk0 : (k : ℕ) ≠ 0) (hkn : (k : ℕ) ≠ n) :
    lobattoEndpointWeight n k = 1 := by
  simp [lobattoEndpointWeight_def, hk0, hkn]

/-- Every endpoint multiplicity weight is strictly positive. -/
theorem lobattoEndpointWeight_pos (n : ℕ) (k : Fin (n + 1)) :
    0 < lobattoEndpointWeight n k := by
  rw [lobattoEndpointWeight_def]
  split_ifs <;> norm_num

/-- Every endpoint multiplicity weight is nonzero. -/
theorem lobattoEndpointWeight_ne_zero (n : ℕ) (k : Fin (n + 1)) :
    lobattoEndpointWeight n k ≠ 0 :=
  (lobattoEndpointWeight_pos n k).ne'

/-- Reversing the index preserves `lobattoEndpointWeight`:
`lobattoEndpointWeight n k.rev = lobattoEndpointWeight n k`. -/
@[simp, grind =]
theorem lobattoEndpointWeight_rev (n : ℕ) (k : Fin (n + 1)) :
    lobattoEndpointWeight n k.rev = lobattoEndpointWeight n k := by
  have hk_le : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hiff : (k.rev : ℕ) = 0 ∨ (k.rev : ℕ) = n ↔ (k : ℕ) = 0 ∨ (k : ℕ) = n := by
    rw [Fin.val_rev]
    omega
  simp only [lobattoEndpointWeight_def, hiff]

end NodesAndWeights

/-! ### Vandermonde–Chebyshev Evaluation and DCT Matrices -/

section EvaluationAndDCT

/-- Chebyshev–Lobatto Vandermonde evaluation matrix at descending nodes `clenshawCurtisNode n`,
with $(j, k)$-entry $T_k(x_j^{\mathrm{CC}})$. -/
noncomputable def chebyshevEvalMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (j k : Fin (n + 1)) ↦ (T ℝ (k : ℕ)).eval (clenshawCurtisNode n j)

/-- Definitional formula for `chebyshevEvalMatrix`. -/
theorem chebyshevEvalMatrix_def (n : ℕ) :
    chebyshevEvalMatrix n =
      Matrix.of fun (j k : Fin (n + 1)) ↦ (T ℝ (k : ℕ)).eval (clenshawCurtisNode n j) :=
  rfl

/-- Entrywise evaluation formula for `chebyshevEvalMatrix`. -/
@[simp, grind =]
theorem chebyshevEvalMatrix_apply (n : ℕ) (j k : Fin (n + 1)) :
    chebyshevEvalMatrix n j k = (T ℝ (k : ℕ)).eval (clenshawCurtisNode n j) :=
  rfl

/-- Trigonometric entry formula for `chebyshevEvalMatrix`:
`chebyshevEvalMatrix n j k = cos (k * j * π / n)`. -/
theorem chebyshevEvalMatrix_eq_cos (n : ℕ) (j k : Fin (n + 1)) :
    chebyshevEvalMatrix n j k = Real.cos (((k : ℕ) : ℝ) * ((j : ℕ) : ℝ) * Real.pi / n) := by
  rw [chebyshevEvalMatrix_apply, clenshawCurtisNode_eq_cos, T_real_cos, Int.cast_natCast]
  ring_nf

/-- Discrete cosine transform (DCT-I) modal analysis matrix at descending Chebyshev–Lobatto nodes,
with $(k, j)$-entry $\frac{2}{n \, c_k c_j} \cos(k j \pi / n)$. -/
noncomputable def chebyshevDCTMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k j ↦
    (2 / ((n : ℝ) * lobattoEndpointWeight n k * lobattoEndpointWeight n j)) *
      Real.cos (((k : ℕ) : ℝ) * ((j : ℕ) : ℝ) * Real.pi / n)

/-- Definitional formula for `chebyshevDCTMatrix`. -/
theorem chebyshevDCTMatrix_def (n : ℕ) :
    chebyshevDCTMatrix n = Matrix.of fun k j ↦
      (2 / ((n : ℝ) * lobattoEndpointWeight n k * lobattoEndpointWeight n j)) *
        Real.cos (((k : ℕ) : ℝ) * ((j : ℕ) : ℝ) * Real.pi / n) :=
  rfl

/-- Entrywise formula for `chebyshevDCTMatrix`. -/
@[simp, grind =]
theorem chebyshevDCTMatrix_apply (n : ℕ) (k j : Fin (n + 1)) :
    chebyshevDCTMatrix n k j =
      (2 / ((n : ℝ) * lobattoEndpointWeight n k * lobattoEndpointWeight n j)) *
        Real.cos (((k : ℕ) : ℝ) * ((j : ℕ) : ℝ) * Real.pi / n) :=
  rfl

/-- Chebyshev–Lobatto Vandermonde evaluation matrix at ascending nodes
`chebyshevLobattoAscNode n`, with $(j, k)$-entry $T_k(\chi_j)$. -/
noncomputable def chebyshevEvalAscMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (j k : Fin (n + 1)) ↦ (T ℝ (k : ℕ)).eval (chebyshevLobattoAscNode n j)

/-- Definitional formula for `chebyshevEvalAscMatrix`. -/
theorem chebyshevEvalAscMatrix_def (n : ℕ) :
    chebyshevEvalAscMatrix n =
      Matrix.of fun (j k : Fin (n + 1)) ↦ (T ℝ (k : ℕ)).eval (chebyshevLobattoAscNode n j) :=
  rfl

/-- Entrywise evaluation formula for `chebyshevEvalAscMatrix`. -/
@[simp, grind =]
theorem chebyshevEvalAscMatrix_apply (n : ℕ) (j k : Fin (n + 1)) :
    chebyshevEvalAscMatrix n j k = (T ℝ (k : ℕ)).eval (chebyshevLobattoAscNode n j) :=
  rfl

/-- Row-reversal identification between ascending and descending evaluation matrices. -/
theorem chebyshevEvalAscMatrix_eq_rev (n : ℕ) (j k : Fin (n + 1)) :
    chebyshevEvalAscMatrix n j k = chebyshevEvalMatrix n j.rev k :=
  rfl

/-- Parity sign relation between ascending and descending evaluation matrices for $n \ge 1$:
`chebyshevEvalAscMatrix n j k = (-1) ^ (k : ℕ) * chebyshevEvalMatrix n j k`. -/
theorem chebyshevEvalAscMatrix_eq_negOnePow_mul {n : ℕ} (hn : 1 ≤ n) (j k : Fin (n + 1)) :
    chebyshevEvalAscMatrix n j k = (-1 : ℝ) ^ (k : ℕ) * chebyshevEvalMatrix n j k := by
  rw [chebyshevEvalAscMatrix_apply, chebyshevLobattoAscNode_eq_neg hn, T_eval_neg,
    Int.cast_negOnePow, zpow_natCast, chebyshevEvalMatrix_apply]

/-- Discrete cosine transform modal analysis matrix at ascending Chebyshev–Lobatto nodes,
with $(k, j)$-entry $\frac{2}{n \, c_k c_j} \cos(k (n - j) \pi / n)$. -/
noncomputable def chebyshevDCTAscMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k j ↦
    (2 / ((n : ℝ) * lobattoEndpointWeight n k * lobattoEndpointWeight n j)) *
      Real.cos (((k : ℕ) : ℝ) * ((j.rev : ℕ) : ℝ) * Real.pi / n)

/-- Definitional formula for `chebyshevDCTAscMatrix`. -/
theorem chebyshevDCTAscMatrix_def (n : ℕ) :
    chebyshevDCTAscMatrix n = Matrix.of fun k j ↦
      (2 / ((n : ℝ) * lobattoEndpointWeight n k * lobattoEndpointWeight n j)) *
        Real.cos (((k : ℕ) : ℝ) * ((j.rev : ℕ) : ℝ) * Real.pi / n) :=
  rfl

/-- Entrywise formula for `chebyshevDCTAscMatrix`. -/
@[simp, grind =]
theorem chebyshevDCTAscMatrix_apply (n : ℕ) (k j : Fin (n + 1)) :
    chebyshevDCTAscMatrix n k j =
      (2 / ((n : ℝ) * lobattoEndpointWeight n k * lobattoEndpointWeight n j)) *
        Real.cos (((k : ℕ) : ℝ) * ((j.rev : ℕ) : ℝ) * Real.pi / n) :=
  rfl

/-- Column-reversal identification between ascending and descending DCT matrices. -/
theorem chebyshevDCTAscMatrix_eq_rev (n : ℕ) (k j : Fin (n + 1)) :
    chebyshevDCTAscMatrix n k j = chebyshevDCTMatrix n k j.rev := by
  simp only [chebyshevDCTAscMatrix_apply, chebyshevDCTMatrix_apply, lobattoEndpointWeight_rev]

private lemma sum_two_div_lobattoEndpointWeight_mul {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), (2 / lobattoEndpointWeight n j) * g j =
      2 * (∑ j : Fin (n + 1), g j) - g 0 - g (Fin.last n) := by
  have hpt : ∀ j : Fin (n + 1), (2 / lobattoEndpointWeight n j) * g j =
      2 * g j - (if j = 0 then g 0 else 0) - (if j = Fin.last n then g (Fin.last n) else 0) := by
    have hne : n ≠ 0 := by omega
    intro j
    by_cases hj0 : (j : ℕ) = 0 <;> by_cases hjn : (j : ℕ) = n
    · omega
    · have hjeq : j = 0 := Fin.ext hj0
      simp [hjeq, hne]; ring
    · have hjeq : j = Fin.last n := Fin.ext hjn
      simp [hjeq, hne]; ring
    · have hjne0 : j ≠ 0 := fun h ↦ hj0 (by simp [h])
      have hjnen : j ≠ Fin.last n := fun h ↦ hjn (by simp [h])
      rw [lobattoEndpointWeight_interior hj0 hjn]
      simp [hjne0, hjnen]
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- **Exact Lobatto-weighted discrete cosine orthogonality sum**: for $n \ge 1$ and any
integer frequency $0 \le m \le 2n$,
$\sum_{j=0}^n \frac{2}{c_j} \cos(m j \pi / n)$ equals $2n$ if $m \in \{0, 2n\}$ and $0$
otherwise. Proved directly via the telescoping sine-difference identity. -/
theorem sum_two_div_lobattoEndpointWeight_mul_cos_eq_ite {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    ∑ j : Fin (n + 1), (2 / lobattoEndpointWeight n j) *
        Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / n) =
      if m = 0 ∨ m = 2 * n then 2 * (n : ℝ) else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [sum_two_div_lobattoEndpointWeight_mul hn]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
    Fin.val_last]
  have hlast : (m : ℝ) * (n : ℝ) * Real.pi / (n : ℝ) = (m : ℝ) * Real.pi := by
    field_simp
  rw [hlast]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, true_or, ↓reduceIte]
    push_cast
    ring
  · rcases eq_or_ne m (2 * n) with rfl | hm2n
    · have h2n : ∀ j : Fin (n + 1),
          Real.cos (((2 * n : ℕ) : ℝ) * (j : ℝ) * Real.pi / n) = 1 := fun j ↦ by
        have hang : ((2 * n : ℕ) : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) =
            ((2 * (j : ℕ) : ℕ) : ℝ) * Real.pi := by
          push_cast; field_simp
        rw [hang, Real.cos_nat_mul_pi]
        simp
      have h2n_end : Real.cos (((2 * n : ℕ) : ℝ) * Real.pi) = 1 := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.cos_nat_mul_pi (2 * n)
      simp_rw [h2n]
      rw [h2n_end]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        or_true, ↓reduceIte]
      push_cast
      ring
    · simp only [hm0, hm2n, or_self, ↓reduceIte]
      have hm_lt : m < 2 * n := lt_of_le_of_ne hm hm2n
      set θ : ℝ := (m : ℝ) * Real.pi / (n : ℝ)
      have hθ_pos : 0 < θ / 2 := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        dsimp [θ]; positivity
      have hθ_lt : θ / 2 < Real.pi := by
        dsimp [θ]
        rw [div_div, div_lt_iff₀ (by positivity)]
        have hmR : (m : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hm_lt
        nlinarith [Real.pi_pos]
      have hsin_ne : Real.sin (θ / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
      have htel : ∀ j : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((j : ℝ) * θ) =
          Real.sin (((j + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((j : ℝ) * θ - θ / 2) := by
        intro j
        have h1 : (((j + 1 : ℕ) : ℝ) * θ - θ / 2) = (j : ℝ) * θ + θ / 2 := by
          push_cast; ring
        have h2 : ((j : ℝ) * θ - θ / 2) = (j : ℝ) * θ - θ / 2 := rfl
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      have hsum_cos : 2 * Real.sin (θ / 2) *
          (∑ j : Fin (n + 1), Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / n)) =
          (1 + Real.cos ((m : ℝ) * Real.pi)) * Real.sin (θ / 2) := by
        have harg : ∀ j : Fin (n + 1),
            (m : ℝ) * (j : ℝ) * Real.pi / (n : ℝ) = (j : ℝ) * θ := fun j ↦ by
          dsimp [θ]; ring
        simp_rw [harg]
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Real.cos ((j : ℝ) * θ)), Finset.mul_sum,
          Finset.sum_congr rfl fun j _ ↦ htel j,
          Finset.sum_range_sub (fun j : ℕ ↦ Real.sin ((j : ℝ) * θ - θ / 2)) (n + 1)]
        have htop : (((n + 1 : ℕ) : ℝ) * θ - θ / 2) = (m : ℝ) * Real.pi + θ / 2 := by
          dsimp [θ]; push_cast; field_simp; ring
        have hbot : ((0 : ℕ) : ℝ) * θ - θ / 2 = -(θ / 2) := by simp
        rw [htop, hbot, Real.sin_add, Real.sin_nat_mul_pi, Real.sin_neg]
        ring
      have hprod_eq : Real.sin (θ / 2) *
          (2 * (∑ j : Fin (n + 1), Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / n)) -
            1 - Real.cos ((m : ℝ) * Real.pi)) = 0 := by
        linear_combination hsum_cos
      exact (mul_eq_zero.mp hprod_eq).resolve_left hsin_ne

/-- Pairwise Lobatto-weighted discrete cosine orthogonality over `Fin (n + 1)` for $n \ge 1$:
$\sum_{j=0}^n \frac{2}{c_j} \cos(k_1 j \pi / n) \cos(k_2 j \pi / n)$ equals $n \, c_{k_1}$
when $k_1 = k_2$ and $0$ otherwise. -/
theorem sum_two_div_lobattoEndpointWeight_mul_cos_mul_cos_eq_ite {n : ℕ} (hn : 1 ≤ n)
    (k₁ k₂ : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (2 / lobattoEndpointWeight n j) *
        (Real.cos (((k₁ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n) *
          Real.cos (((k₂ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n)) =
      if k₁ = k₂ then (n : ℝ) * lobattoEndpointWeight n k₁ else 0 := by
  let m₁ : ℕ := (k₁ : ℕ) + (k₂ : ℕ)
  let m₂ : ℕ := ((k₁ : ℤ) - (k₂ : ℤ)).natAbs
  have hk₁_le : (k₁ : ℕ) ≤ n := Nat.lt_succ_iff.mp k₁.isLt
  have hk₂_le : (k₂ : ℕ) ≤ n := Nat.lt_succ_iff.mp k₂.isLt
  have hm₁_le : m₁ ≤ 2 * n := by dsimp [m₁]; omega
  have hm₂_le : m₂ ≤ 2 * n := by dsimp [m₂]; omega
  have hprod : ∀ j : Fin (n + 1),
      2 * (Real.cos (((k₁ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n) *
        Real.cos (((k₂ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n)) =
        Real.cos ((m₁ : ℝ) * (j : ℝ) * Real.pi / n) +
          Real.cos ((m₂ : ℝ) * (j : ℝ) * Real.pi / n) := fun j ↦ by
    set α : ℝ := ((k₁ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n
    set β : ℝ := ((k₂ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n
    have hadd : α + β = (m₁ : ℝ) * (j : ℝ) * Real.pi / n := by
      dsimp [α, β, m₁]; push_cast; ring
    have hsub : Real.cos (α - β) = Real.cos ((m₂ : ℝ) * (j : ℝ) * Real.pi / n) := by
      rcases Int.natAbs_eq ((k₁ : ℤ) - (k₂ : ℤ)) with h | h
      · have hcast : (m₂ : ℝ) = ((k₁ : ℕ) : ℝ) - ((k₂ : ℕ) : ℝ) := by
          have hz : ((m₂ : ℕ) : ℤ) = (k₁ : ℤ) - (k₂ : ℤ) := h.symm
          exact_mod_cast hz
        rw [hcast]
        congr 1; dsimp [α, β]; ring
      · have hcast : (m₂ : ℝ) = ((k₂ : ℕ) : ℝ) - ((k₁ : ℕ) : ℝ) := by
          have hz : ((m₂ : ℕ) : ℤ) = (k₂ : ℤ) - (k₁ : ℤ) := by omega
          exact_mod_cast hz
        rw [hcast, ← Real.cos_neg (α - β)]
        congr 1; dsimp [α, β]; ring
    rw [← hadd, ← hsub, Real.cos_add, Real.cos_sub]
    ring
  have hsum2 : 2 * (∑ j : Fin (n + 1), (2 / lobattoEndpointWeight n j) *
      (Real.cos (((k₁ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n) *
        Real.cos (((k₂ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n))) =
      (∑ j : Fin (n + 1), (2 / lobattoEndpointWeight n j) *
        Real.cos ((m₁ : ℝ) * (j : ℝ) * Real.pi / n)) +
      (∑ j : Fin (n + 1), (2 / lobattoEndpointWeight n j) *
        Real.cos ((m₂ : ℝ) * (j : ℝ) * Real.pi / n)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, ← hprod j]
    ring
  rw [sum_two_div_lobattoEndpointWeight_mul_cos_eq_ite hn hm₁_le,
    sum_two_div_lobattoEndpointWeight_mul_cos_eq_ite hn hm₂_le] at hsum2
  by_cases hkk : k₁ = k₂
  · subst hkk
    have hm₂_eq : m₂ = 0 := by dsimp [m₂]; omega
    have hm₁_iff : m₁ = 0 ∨ m₁ = 2 * n ↔ (k₁ : ℕ) = 0 ∨ (k₁ : ℕ) = n := by
      dsimp [m₁]; omega
    simp only [hm₂_eq, true_or, ↓reduceIte, hm₁_iff] at hsum2 ⊢
    rw [lobattoEndpointWeight_def]
    split_ifs at hsum2 ⊢ <;> linarith
  · have hm₂_ne0 : m₂ ≠ 0 := by
      dsimp [m₂]
      intro h0
      exact hkk (Fin.ext (by omega))
    have hm₂_ne2n : m₂ ≠ 2 * n := by dsimp [m₂]; omega
    have hm₁_ne0 : m₁ ≠ 0 := by
      dsimp [m₁]
      intro h0
      exact hkk (Fin.ext (by omega))
    have hm₁_ne2n : m₁ ≠ 2 * n := by
      dsimp [m₁]
      intro h0
      exact hkk (Fin.ext (by omega))
    simp only [hm₁_ne0, hm₁_ne2n, hm₂_ne0, hm₂_ne2n, or_self, ↓reduceIte, add_zero, hkk]
      at hsum2 ⊢
    linarith

/-- **Left DCT inversion on descending nodes**: for $n \ge 1$,
`chebyshevDCTMatrix n * chebyshevEvalMatrix n = 1`. -/
theorem chebyshevDCTMatrix_mul_chebyshevEvalMatrix {n : ℕ} (hn : 1 ≤ n) :
    chebyshevDCTMatrix n * chebyshevEvalMatrix n = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  ext k₁ k₂
  rw [Matrix.mul_apply]
  have hterm : ∀ j : Fin (n + 1),
      chebyshevDCTMatrix n k₁ j * chebyshevEvalMatrix n j k₂ =
        (1 / ((n : ℝ) * lobattoEndpointWeight n k₁)) *
          ((2 / lobattoEndpointWeight n j) *
            (Real.cos (((k₁ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n) *
              Real.cos (((k₂ : ℕ) : ℝ) * (j : ℝ) * Real.pi / n))) := fun j ↦ by
    rw [chebyshevDCTMatrix_apply, chebyshevEvalMatrix_eq_cos]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
    sum_two_div_lobattoEndpointWeight_mul_cos_mul_cos_eq_ite hn k₁ k₂]
  have hw_ne : lobattoEndpointWeight n k₁ ≠ 0 := lobattoEndpointWeight_ne_zero n k₁
  by_cases hkk : k₁ = k₂
  · subst hkk
    simp only [↓reduceIte, Matrix.one_apply_eq]
    field_simp
  · simp [hkk, Matrix.one_apply_ne hkk]

/-- **Right DCT inversion on descending nodes**: for $n \ge 1$,
`chebyshevEvalMatrix n * chebyshevDCTMatrix n = 1`. -/
theorem chebyshevEvalMatrix_mul_chebyshevDCTMatrix {n : ℕ} (hn : 1 ≤ n) :
    chebyshevEvalMatrix n * chebyshevDCTMatrix n = 1 :=
  mul_eq_one_comm.mp (chebyshevDCTMatrix_mul_chebyshevEvalMatrix hn)

/-- **Left DCT inversion on ascending nodes**: for $n \ge 1$,
`chebyshevDCTAscMatrix n * chebyshevEvalAscMatrix n = 1`. -/
theorem chebyshevDCTAscMatrix_mul_chebyshevEvalAscMatrix {n : ℕ} (hn : 1 ≤ n) :
    chebyshevDCTAscMatrix n * chebyshevEvalAscMatrix n = 1 := by
  have hmul : chebyshevDCTAscMatrix n * chebyshevEvalAscMatrix n =
      chebyshevDCTMatrix n * chebyshevEvalMatrix n := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, chebyshevDCTAscMatrix_eq_rev, chebyshevEvalAscMatrix_eq_rev]
    exact Equiv.sum_comp Fin.revPerm
      (fun j ↦ chebyshevDCTMatrix n k₁ j * chebyshevEvalMatrix n j k₂)
  rw [hmul, chebyshevDCTMatrix_mul_chebyshevEvalMatrix hn]

/-- **Right DCT inversion on ascending nodes**: for $n \ge 1$,
`chebyshevEvalAscMatrix n * chebyshevDCTAscMatrix n = 1`. -/
theorem chebyshevEvalAscMatrix_mul_chebyshevDCTAscMatrix {n : ℕ} (hn : 1 ≤ n) :
    chebyshevEvalAscMatrix n * chebyshevDCTAscMatrix n = 1 :=
  mul_eq_one_comm.mp (chebyshevDCTAscMatrix_mul_chebyshevEvalAscMatrix hn)

private lemma eval_vec_eq_chebyshevEvalMatrix_mulVec {n : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    (fun j : Fin (n + 1) ↦ P.eval (clenshawCurtisNode n j)) =
      chebyshevEvalMatrix n *ᵥ
        (fun k : Fin (n + 1) ↦
          chebyshevReprCoeff n P (Polynomial.mem_degreeLE.mpr
            (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hP))) k) := by
  have hp : P ∈ Polynomial.degreeLE ℝ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hP))
  ext j
  rw [Matrix.mulVec_apply, dotProduct, eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.row_apply, chebyshevEvalMatrix_apply, mul_comm]

/-- **Exact Chebyshev modal expansion from descending nodal samples**: for $n \ge 1$ and any real
polynomial $P$ of degree at most $n$, $P$ equals the Chebyshev combination whose coefficients are
`chebyshevDCTMatrix n *ᵥ (fun j ↦ P.eval (clenshawCurtisNode n j))`. -/
theorem eq_sum_chebyshevDCTMatrix_mulVec {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]} (hP : P.natDegree ≤ n) :
    P = ∑ k : Fin (n + 1),
      Polynomial.C ((chebyshevDCTMatrix n *ᵥ (fun j ↦ P.eval (clenshawCurtisNode n j))) k) *
        T ℝ (k : ℕ) := by
  have hp : P ∈ Polynomial.degreeLE ℝ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hP))
  have hcoeff : chebyshevDCTMatrix n *ᵥ (fun j ↦ P.eval (clenshawCurtisNode n j)) =
      fun k : Fin (n + 1) ↦ chebyshevReprCoeff n P hp k := by
    rw [eval_vec_eq_chebyshevEvalMatrix_mulVec hP, Matrix.mulVec_mulVec,
      chebyshevDCTMatrix_mul_chebyshevEvalMatrix hn, Matrix.one_mulVec]
  rw [hcoeff]
  exact eq_sum_chebyshevReprCoeff_mul_T hp

/-- **Exact nodal interpolation recovery at descending Chebyshev–Lobatto nodes**: for $n \ge 1$,
every real polynomial $P$ of degree at most $n$ is recovered pointwise on $\mathbb{R}$ from its
values at `clenshawCurtisNode n`. -/
theorem eval_eq_sum_chebyshevDCTMatrix_mulVec {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hP : P.natDegree ≤ n) (x : ℝ) :
    P.eval x = ∑ k : Fin (n + 1),
      (chebyshevDCTMatrix n *ᵥ (fun j ↦ P.eval (clenshawCurtisNode n j))) k *
        (T ℝ (k : ℕ)).eval x := by
  conv_lhs => rw [eq_sum_chebyshevDCTMatrix_mulVec hn hP]
  simp [Polynomial.eval_finsetSum]

/-- **Exact Chebyshev modal expansion from ascending nodal samples**: for $n \ge 1$ and any real
polynomial $P$ of degree at most $n$, $P$ equals the Chebyshev combination with coefficients
`chebyshevDCTAscMatrix n *ᵥ (fun j ↦ P.eval (chebyshevLobattoAscNode n j))`. -/
theorem eq_sum_chebyshevDCTAscMatrix_mulVec {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hP : P.natDegree ≤ n) :
    P = ∑ k : Fin (n + 1),
      Polynomial.C
          ((chebyshevDCTAscMatrix n *ᵥ (fun j ↦ P.eval (chebyshevLobattoAscNode n j))) k) *
        T ℝ (k : ℕ) := by
  have hvec : chebyshevDCTAscMatrix n *ᵥ (fun j ↦ P.eval (chebyshevLobattoAscNode n j)) =
      chebyshevDCTMatrix n *ᵥ (fun j ↦ P.eval (clenshawCurtisNode n j)) := by
    ext k
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, chebyshevDCTAscMatrix_eq_rev,
      chebyshevLobattoAscNode_def]
    exact Equiv.sum_comp Fin.revPerm
      (fun j ↦ chebyshevDCTMatrix n k j * P.eval (clenshawCurtisNode n j))
  rw [hvec]
  exact eq_sum_chebyshevDCTMatrix_mulVec hn hP

/-- **Exact nodal interpolation recovery at ascending Chebyshev–Lobatto nodes**: for $n \ge 1$,
every real polynomial $P$ of degree at most $n$ is recovered pointwise on $\mathbb{R}$ from its
values at `chebyshevLobattoAscNode n`. -/
theorem eval_eq_sum_chebyshevDCTAscMatrix_mulVec {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hP : P.natDegree ≤ n) (x : ℝ) :
    P.eval x = ∑ k : Fin (n + 1),
      (chebyshevDCTAscMatrix n *ᵥ (fun j ↦ P.eval (chebyshevLobattoAscNode n j))) k *
        (T ℝ (k : ℕ)).eval x := by
  conv_lhs => rw [eq_sum_chebyshevDCTAscMatrix_mulVec hn hP]
  simp [Polynomial.eval_finsetSum]

end EvaluationAndDCT

/-! ### Modal and Physical Chebyshev–Lobatto Differentiation Matrices -/

section DifferentiationMatrices

/-- Modal Chebyshev differentiation matrix $D^{(m)}_n$ mapping the modal Chebyshev coefficient
vector $(a_0, \dots, a_n)$ of $P$ to the modal Chebyshev coefficient vector of $P'$: its $(k, p)$
entry is $p / (1 \text{ if } k = 0 \text{ else } \tfrac{1}{2})$ when $k < p$ and $p - k$ is odd,
and $0$ otherwise. -/
def chebyshevModalDiffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (k p : Fin (n + 1)) ↦
    if (k : ℕ) < (p : ℕ) ∧ ((p : ℕ) - (k : ℕ)) % 2 = 1 then
      (if (k : ℕ) = 0 then ((p : ℕ) : ℝ) else 2 * ((p : ℕ) : ℝ))
    else 0

/-- Definitional formula for `chebyshevModalDiffMatrix`. -/
theorem chebyshevModalDiffMatrix_def (n : ℕ) :
    chebyshevModalDiffMatrix n = Matrix.of fun (k p : Fin (n + 1)) ↦
      if (k : ℕ) < (p : ℕ) ∧ ((p : ℕ) - (k : ℕ)) % 2 = 1 then
        (if (k : ℕ) = 0 then ((p : ℕ) : ℝ) else 2 * ((p : ℕ) : ℝ))
      else 0 :=
  rfl

/-- Entrywise formula for `chebyshevModalDiffMatrix`. -/
@[simp, grind =]
theorem chebyshevModalDiffMatrix_apply (n : ℕ) (k p : Fin (n + 1)) :
    chebyshevModalDiffMatrix n k p =
      if (k : ℕ) < (p : ℕ) ∧ ((p : ℕ) - (k : ℕ)) % 2 = 1 then
        (if (k : ℕ) = 0 then ((p : ℕ) : ℝ) else 2 * ((p : ℕ) : ℝ))
      else 0 :=
  rfl

/-- Strict upper triangularity of `chebyshevModalDiffMatrix`: entries vanish whenever $p \le k$. -/
theorem chebyshevModalDiffMatrix_eq_zero_of_le {n : ℕ} {k p : Fin (n + 1)}
    (hpk : (p : ℕ) ≤ (k : ℕ)) :
    chebyshevModalDiffMatrix n k p = 0 := by
  have hnot : ¬ (k : ℕ) < (p : ℕ) := Nat.not_lt.mpr hpk
  simp [chebyshevModalDiffMatrix_apply, hnot]

/-- Parity vanishing of `chebyshevModalDiffMatrix`: entries vanish whenever $p - k$ is even. -/
theorem chebyshevModalDiffMatrix_eq_zero_of_even_sub {n : ℕ} {k p : Fin (n + 1)}
    (heven : ((p : ℕ) - (k : ℕ)) % 2 = 0) :
    chebyshevModalDiffMatrix n k p = 0 := by
  simp [chebyshevModalDiffMatrix_apply, heven]

private lemma U_eq_sum_T {R : Type*} [CommRing R] (m : ℕ) :
    U R (m : ℤ) = ∑ k ∈ Finset.range (m + 1),
      (if ((m + 1) - k) % 2 = 1 then (if k = 0 then (1 : R) else (2 : R)) else 0) •
        T R (k : ℕ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat, two_mul]
  | more m ih1 _ =>
    have hrec : U R ((m + 2 : ℕ) : ℤ) = 2 * T R ((m + 2 : ℕ) : ℤ) + U R (m : ℤ) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using U_eq_two_mul_T_add_U R (m : ℤ)
    rw [hrec, ih1]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : (m + 2 + 1 - (m + 2)) % 2 = 1 := by omega
    have hpen : (m + 2 + 1 - (m + 1)) % 2 = 0 := by omega
    simp only [hlast, hpen, zero_ne_one, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, zero_smul, add_zero]
    have hcongr : ∑ k ∈ Finset.range (m + 1),
        (if (m + 2 + 1 - k) % 2 = 1 then (if k = 0 then (1 : R) else (2 : R)) else 0) •
          T R (k : ℕ) =
        ∑ k ∈ Finset.range (m + 1),
          (if (m + 1 - k) % 2 = 1 then (if k = 0 then (1 : R) else (2 : R)) else 0) •
            T R (k : ℕ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m + 1 := Finset.mem_range.mp hk
      have hmod : (m + 2 + 1 - k) % 2 = (m + 1 - k) % 2 := by omega
      rw [hmod]
    rw [hcongr, show (2 : R) • T R ((m + 2 : ℕ) : ℤ) = 2 * T R ((m + 2 : ℕ) : ℤ) by
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]]
    ring

/-- **Modal Chebyshev derivative identity**: over any commutative ring $R$ and for every
$p \in \mathbb{N}$,
$(T_p)' = \sum_{k < p,\; p - k \text{ odd}} c_k \, p \, T_k$, where $c_0 = 1$ and $c_k = 2$ for
$k \ge 1$. -/
theorem derivative_T_eq_sum_modal {R : Type*} [CommRing R] (p : ℕ) :
    (T R (p : ℕ)).derivative =
      ∑ k ∈ Finset.range p,
        (if (p - k) % 2 = 1 then (if k = 0 then (p : R) else 2 * (p : R)) else 0) •
          T R (k : ℕ) := by
  cases p with
  | zero => simp
  | succ m =>
    have hd : (T R ((m + 1 : ℕ) : ℤ)).derivative = ((m + 1 : ℕ) : R) • U R (m : ℤ) := by
      rw [T_derivative_eq_U]
      simp [Polynomial.smul_eq_C_mul]
    rw [hd, U_eq_sum_T m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    split_ifs <;> simp [mul_comm]

private lemma derivative_T_eq_sum_modal_fin {R : Type*} [CommRing R] {n : ℕ} (p : Fin (n + 1)) :
    (T R (p : ℕ)).derivative =
      ∑ k : Fin (n + 1),
        (if (k : ℕ) < (p : ℕ) ∧ ((p : ℕ) - (k : ℕ)) % 2 = 1 then
          (if (k : ℕ) = 0 then ((p : ℕ) : R) else 2 * ((p : ℕ) : R))
        else 0) • T R (k : ℕ) := by
  rw [derivative_T_eq_sum_modal (R := R) (p : ℕ)]
  let f : ℕ → R[X] := fun k ↦
    (if ((p : ℕ) - k) % 2 = 1 then
      (if k = 0 then ((p : ℕ) : R) else 2 * ((p : ℕ) : R)) else 0) • T R k
  have h1 : (∑ k ∈ Finset.range (p : ℕ), f k) =
      ∑ k ∈ Finset.range (n + 1), if k < (p : ℕ) then f k else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have hp_le : (p : ℕ) ≤ n + 1 := Nat.le_of_lt p.isLt
    exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [f]
  by_cases hlt : (k : ℕ) < (p : ℕ)
  · simp [hlt]
  · simp [hlt]

/-- Action of `chebyshevEvalMatrix n *ᵥ chebyshevModalDiffMatrix n` on any modal Chebyshev
coefficient vector `coeffs` computes the nodal values of `(∑ p, coeffs p • T ℝ p).derivative`
at `clenshawCurtisNode n`. -/
theorem chebyshevEvalMatrix_mulVec_chebyshevModalDiffMatrix (n : ℕ) (coeffs : Fin (n + 1) → ℝ) :
    chebyshevEvalMatrix n *ᵥ (chebyshevModalDiffMatrix n *ᵥ coeffs) =
      fun j ↦ (∑ p : Fin (n + 1), coeffs p • T ℝ (p : ℕ)).derivative.eval
        (clenshawCurtisNode n j) := by
  ext j
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_p : (∑ x : Fin (n + 1), ∑ x_1 : Fin (n + 1),
        chebyshevEvalMatrix n j x_1 * (chebyshevModalDiffMatrix n x_1 x * coeffs x)) =
      ∑ p : Fin (n + 1), coeffs p * (T ℝ (p : ℕ)).derivative.eval (clenshawCurtisNode n j) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [derivative_T_eq_sum_modal_fin (R := ℝ) p, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_smul, smul_eq_mul, chebyshevModalDiffMatrix_apply,
      chebyshevEvalMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum_p, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Polynomial.eval_smul, smul_eq_mul]

/-- Physical Chebyshev–Lobatto spectral differentiation matrix on descending nodes:
$D_n = V_n D^{(m)}_n C_n$. -/
noncomputable def chebyshevLobattoDiffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  chebyshevEvalMatrix n * chebyshevModalDiffMatrix n * chebyshevDCTMatrix n

/-- Definitional formula for `chebyshevLobattoDiffMatrix`. -/
theorem chebyshevLobattoDiffMatrix_def (n : ℕ) :
    chebyshevLobattoDiffMatrix n =
      chebyshevEvalMatrix n * chebyshevModalDiffMatrix n * chebyshevDCTMatrix n :=
  rfl

/-- Physical Chebyshev–Lobatto spectral differentiation matrix on ascending nodes:
$D_n^{\mathrm{asc}} = V_n^{\mathrm{asc}} D^{(m)}_n C_n^{\mathrm{asc}}$. -/
noncomputable def chebyshevLobattoAscDiffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  chebyshevEvalAscMatrix n * chebyshevModalDiffMatrix n * chebyshevDCTAscMatrix n

/-- Definitional formula for `chebyshevLobattoAscDiffMatrix`. -/
theorem chebyshevLobattoAscDiffMatrix_def (n : ℕ) :
    chebyshevLobattoAscDiffMatrix n =
      chebyshevEvalAscMatrix n * chebyshevModalDiffMatrix n * chebyshevDCTAscMatrix n :=
  rfl

/-- Row-and-column reversal identification between ascending and descending Chebyshev–Lobatto
differentiation matrices:
`chebyshevLobattoAscDiffMatrix n j₁ j₂ = chebyshevLobattoDiffMatrix n j₁.rev j₂.rev`. -/
theorem chebyshevLobattoAscDiffMatrix_apply_eq_rev (n : ℕ) (j₁ j₂ : Fin (n + 1)) :
    chebyshevLobattoAscDiffMatrix n j₁ j₂ = chebyshevLobattoDiffMatrix n j₁.rev j₂.rev := by
  simp only [chebyshevLobattoAscDiffMatrix_def, chebyshevLobattoDiffMatrix_def,
    Matrix.mul_apply, chebyshevEvalAscMatrix_eq_rev, chebyshevDCTAscMatrix_eq_rev]

/-- **Exact real spectral differentiation at descending Chebyshev–Lobatto nodes**: for $n \ge 1$
and every real polynomial $P$ with $P.\mathrm{natDegree} \le n$, multiplying
`chebyshevLobattoDiffMatrix n` by the nodal values of $P$ returns the exact nodal values of $P'$. -/
theorem chebyshevLobattoDiffMatrix_mulVec_eval {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hP : P.natDegree ≤ n) (j : Fin (n + 1)) :
    (chebyshevLobattoDiffMatrix n *ᵥ (fun i ↦ P.eval (clenshawCurtisNode n i))) j =
      P.derivative.eval (clenshawCurtisNode n j) := by
  have hP_eq : (∑ p : Fin (n + 1),
      (chebyshevDCTMatrix n *ᵥ (fun i ↦ P.eval (clenshawCurtisNode n i))) p •
        T ℝ (p : ℕ)) = P := by
    simpa only [Polynomial.smul_eq_C_mul] using (eq_sum_chebyshevDCTMatrix_mulVec hn hP).symm
  rw [chebyshevLobattoDiffMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, chebyshevEvalMatrix_mulVec_chebyshevModalDiffMatrix]
  exact congrArg (fun Q : ℝ[X] ↦ Q.derivative.eval (clenshawCurtisNode n j)) hP_eq

/-- **Exact real spectral differentiation at ascending Chebyshev–Lobatto nodes**: for $n \ge 1$
and every real polynomial $P$ with $P.\mathrm{natDegree} \le n$, multiplying
`chebyshevLobattoAscDiffMatrix n` by the ascending nodal values of $P$ returns the exact ascending
nodal values of $P'$. -/
theorem chebyshevLobattoAscDiffMatrix_mulVec_eval {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hP : P.natDegree ≤ n) (j : Fin (n + 1)) :
    (chebyshevLobattoAscDiffMatrix n *ᵥ (fun i ↦ P.eval (chebyshevLobattoAscNode n i))) j =
      P.derivative.eval (chebyshevLobattoAscNode n j) := by
  have hrev : (chebyshevLobattoAscDiffMatrix n *ᵥ
        (fun i ↦ P.eval (chebyshevLobattoAscNode n i))) j =
      (chebyshevLobattoDiffMatrix n *ᵥ (fun i ↦ P.eval (clenshawCurtisNode n i))) j.rev := by
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
      chebyshevLobattoAscDiffMatrix_apply_eq_rev, chebyshevLobattoAscNode_def]
    exact Equiv.sum_comp Fin.revPerm
      (fun i ↦ chebyshevLobattoDiffMatrix n j.rev i * P.eval (clenshawCurtisNode n i))
  rw [hrev, chebyshevLobattoDiffMatrix_mulVec_eval hn hP j.rev, chebyshevLobattoAscNode_def]

private lemma matrix_map_ofReal_mul {m p q : Type*} [Fintype p]
    (A : Matrix m p ℝ) (B : Matrix p q ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma chebyshevEvalMatrix_map_ofReal_mulVec_chebyshevModalDiffMatrix (n : ℕ)
    (coeffs : Fin (n + 1) → ℂ) :
    (chebyshevEvalMatrix n).map Complex.ofReal *ᵥ
        ((chebyshevModalDiffMatrix n).map Complex.ofReal *ᵥ coeffs) =
      fun j ↦ (∑ p : Fin (n + 1), coeffs p • T ℂ (p : ℕ)).derivative.eval
        (clenshawCurtisNode n j : ℂ) := by
  ext j
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_p : (∑ x : Fin (n + 1), ∑ x_1 : Fin (n + 1),
        (chebyshevEvalMatrix n).map Complex.ofReal j x_1 *
          ((chebyshevModalDiffMatrix n).map Complex.ofReal x_1 x * coeffs x)) =
      ∑ p : Fin (n + 1),
        coeffs p * (T ℂ (p : ℕ)).derivative.eval (clenshawCurtisNode n j : ℂ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [derivative_T_eq_sum_modal_fin (R := ℂ) p, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_smul, smul_eq_mul, Matrix.map_apply,
      chebyshevModalDiffMatrix_apply, chebyshevEvalMatrix_apply, complex_ofReal_eval_T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp <;> ring
  rw [hsum_p, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Polynomial.eval_smul, smul_eq_mul]

/-- **Exact complex spectral differentiation at descending Chebyshev–Lobatto nodes**: for $n \ge 1$
and every complex polynomial $P \in \mathbb{C}[X]$ with $P.\mathrm{natDegree} \le n$, the
complexified matrix `(chebyshevLobattoDiffMatrix n).map Complex.ofReal` differentiates $P$ exactly
at `clenshawCurtisNode n`. -/
theorem chebyshevLobattoDiffMatrix_map_ofReal_mulVec_eval {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (j : Fin (n + 1)) :
    ((chebyshevLobattoDiffMatrix n).map Complex.ofReal *ᵥ
        (fun i ↦ P.eval (clenshawCurtisNode n i : ℂ))) j =
      P.derivative.eval (clenshawCurtisNode n j : ℂ) := by
  have hp : P ∈ Polynomial.degreeLE ℂ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hP))
  let c : Fin (n + 1) → ℂ := fun k ↦ chebyshevReprCoeff n P hp k
  have hP_eq : P = ∑ k : Fin (n + 1), c k • T ℂ (k : ℕ) := by
    simpa only [c, Polynomial.smul_eq_C_mul] using eq_sum_chebyshevReprCoeff_mul_T hp
  have hvec : (fun i : Fin (n + 1) ↦ P.eval (clenshawCurtisNode n i : ℂ)) =
      (chebyshevEvalMatrix n).map Complex.ofReal *ᵥ c := by
    ext i
    rw [Matrix.mulVec_apply, dotProduct, eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.row_apply, Matrix.map_apply, chebyshevEvalMatrix_apply, complex_ofReal_eval_T,
      mul_comm]
  have hid : (chebyshevDCTMatrix n).map Complex.ofReal *
      (chebyshevEvalMatrix n).map Complex.ofReal = 1 := by
    rw [← matrix_map_ofReal_mul, chebyshevDCTMatrix_mul_chebyshevEvalMatrix hn]
    ext i j
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hCc : (chebyshevDCTMatrix n).map Complex.ofReal *ᵥ
      ((chebyshevEvalMatrix n).map Complex.ofReal *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, hid, Matrix.one_mulVec]
  rw [chebyshevLobattoDiffMatrix_def, matrix_map_ofReal_mul, matrix_map_ofReal_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvec, hCc,
    chebyshevEvalMatrix_map_ofReal_mulVec_chebyshevModalDiffMatrix]
  exact congrArg (fun Q : ℂ[X] ↦ Q.derivative.eval (clenshawCurtisNode n j : ℂ)) hP_eq.symm

/-- **Exact complex spectral differentiation at ascending Chebyshev–Lobatto nodes**: for $n \ge 1$
and every complex polynomial $P \in \mathbb{C}[X]$ with $P.\mathrm{natDegree} \le n$, the
complexified matrix `(chebyshevLobattoAscDiffMatrix n).map Complex.ofReal` differentiates $P$
exactly at `chebyshevLobattoAscNode n`. -/
theorem chebyshevLobattoAscDiffMatrix_map_ofReal_mulVec_eval {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (j : Fin (n + 1)) :
    ((chebyshevLobattoAscDiffMatrix n).map Complex.ofReal *ᵥ
        (fun i ↦ P.eval (chebyshevLobattoAscNode n i : ℂ))) j =
      P.derivative.eval (chebyshevLobattoAscNode n j : ℂ) := by
  have hrev : ((chebyshevLobattoAscDiffMatrix n).map Complex.ofReal *ᵥ
        (fun i ↦ P.eval (chebyshevLobattoAscNode n i : ℂ))) j =
      ((chebyshevLobattoDiffMatrix n).map Complex.ofReal *ᵥ
        (fun i ↦ P.eval (clenshawCurtisNode n i : ℂ))) j.rev := by
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.map_apply,
      chebyshevLobattoAscDiffMatrix_apply_eq_rev, chebyshevLobattoAscNode_def]
    exact Equiv.sum_comp Fin.revPerm
      (fun i ↦ ((chebyshevLobattoDiffMatrix n j.rev i : ℝ) : ℂ) *
        P.eval (clenshawCurtisNode n i : ℂ))
  rw [hrev, chebyshevLobattoDiffMatrix_map_ofReal_mulVec_eval hn hP j.rev,
    chebyshevLobattoAscNode_def]

end DifferentiationMatrices

/-! ### Mapped Collocation and the Hyperbolic Tangent Domain Map -/

section MappedCollocation

/-- **Mapped polynomial chain rule (direct composition form)**: if $H(H^{-1}(\chi)) = \chi$,
$H$ has derivative $H'(H^{-1}(\chi))$ at $H^{-1}(\chi)$, and $f(y) = P(H(y))$ on a neighborhood
of $H^{-1}(\chi)$, then $f$ has derivative $H'(H^{-1}(\chi)) \, P'(\chi)$ at $H^{-1}(\chi)$. -/
theorem hasDerivAt_comp_of_hasDerivAt_inv {H Hinv H' f : ℝ → ℝ} {P : ℝ[X]} {χ : ℝ}
    (hHHinv : H (Hinv χ) = χ) (hH : HasDerivAt H (H' (Hinv χ)) (Hinv χ))
    (hf : ∀ᶠ y in 𝓝 (Hinv χ), f y = P.eval (H y)) :
    HasDerivAt f (H' (Hinv χ) * P.derivative.eval χ) (Hinv χ) := by
  have hcomp : HasDerivAt (fun y ↦ P.eval (H y)) (P.derivative.eval (H (Hinv χ)) * H' (Hinv χ))
      (Hinv χ) :=
    (P.hasDerivAt (H (Hinv χ))).comp (Hinv χ) hH
  rw [hHHinv, mul_comm] at hcomp
  exact hcomp.congr_of_eventuallyEq hf

/-- **Mapped polynomial chain rule (inverse-chart form)**: if $H$ and $H^{-1}$ satisfy
$H(H^{-1}(\chi)) = \chi$ and $H^{-1}(H(y)) = y$ near $H^{-1}(\chi)$, $H$ has derivative
$H'(H^{-1}(\chi))$ at $H^{-1}(\chi)$, and $(f \circ H^{-1})(z) = P(z)$ on a neighborhood of
$\chi$, then $f$ has derivative $H'(H^{-1}(\chi)) \, P'(\chi)$ at $H^{-1}(\chi)$. -/
theorem hasDerivAt_of_comp_inv_eventuallyEq {H Hinv H' f : ℝ → ℝ} {P : ℝ[X]} {χ : ℝ}
    (hHHinv : H (Hinv χ) = χ) (hHinvH : ∀ᶠ y in 𝓝 (Hinv χ), Hinv (H y) = y)
    (hH : HasDerivAt H (H' (Hinv χ)) (Hinv χ))
    (hf : ∀ᶠ z in 𝓝 χ, (f ∘ Hinv) z = P.eval z) :
    HasDerivAt f (H' (Hinv χ) * P.derivative.eval χ) (Hinv χ) := by
  have hf_pull : ∀ᶠ y in 𝓝 (Hinv χ), f (Hinv (H y)) = P.eval (H y) := by
    have ht : Filter.Tendsto H (𝓝 (Hinv χ)) (𝓝 χ) := by
      simpa only [hHHinv] using hH.continuousAt.tendsto
    exact ht.eventually hf
  have hf_eq : ∀ᶠ y in 𝓝 (Hinv χ), f y = P.eval (H y) := by
    filter_upwards [hHinvH, hf_pull] with y hy1 hy2
    simpa only [Function.comp_apply, hy1] using hy2
  exact hasDerivAt_comp_of_hasDerivAt_inv hHHinv hH hf_eq

/-- **Mapped Chebyshev–Lobatto spectral differentiation (direct form)**: for $n \ge 1$, a node
index $j$ with $H(H^{-1}(\chi_j)) = \chi_j$, and any polynomial $P$ of degree at most $n$
agreeing locally with $f \circ H^{-1}$ via $f(y) = P(H(y))$ near $H^{-1}(\chi_j)$, the exact
derivative of $f$ at $H^{-1}(\chi_j)$ equals $H'(H^{-1}(\chi_j))$ times the $j$-th entry of
`chebyshevLobattoAscDiffMatrix n *ᵥ (fun i ↦ P.eval (chebyshevLobattoAscNode n i))`. -/
theorem hasDerivAt_mapped_chebyshevLobattoAscDiffMatrix {n : ℕ} (hn : 1 ≤ n)
    {H Hinv H' f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n) (j : Fin (n + 1))
    (hHHinv : H (Hinv (chebyshevLobattoAscNode n j)) = chebyshevLobattoAscNode n j)
    (hH : HasDerivAt H (H' (Hinv (chebyshevLobattoAscNode n j)))
      (Hinv (chebyshevLobattoAscNode n j)))
    (hf : ∀ᶠ y in 𝓝 (Hinv (chebyshevLobattoAscNode n j)), f y = P.eval (H y)) :
    HasDerivAt f
      (H' (Hinv (chebyshevLobattoAscNode n j)) *
        (chebyshevLobattoAscDiffMatrix n *ᵥ
          (fun i ↦ P.eval (chebyshevLobattoAscNode n i))) j)
      (Hinv (chebyshevLobattoAscNode n j)) := by
  rw [chebyshevLobattoAscDiffMatrix_mulVec_eval hn hP j]
  exact hasDerivAt_comp_of_hasDerivAt_inv hHHinv hH hf

/-- **Mapped Chebyshev–Lobatto spectral differentiation (inverse-chart form on $(-1, 1)$)**:
for $n \ge 1$, any strictly interior node $0 < j < n$, any map $H$ with inverse $H^{-1}$ on
$(-1, 1)$ satisfying $H(H^{-1}(\chi)) = \chi$ on $(-1, 1)$ and $H^{-1}(H(y)) = y$ on
$\mathbb{R}$, and any polynomial $P$ of degree at most $n$ such that $(f \circ H^{-1})(z) = P(z)$
near $\chi_j = \mathrm{chebyshevLobattoAscNode}\; n\; j$, the derivative of $f$ at
$H^{-1}(\chi_j)$ equals
$H'(H^{-1}(\chi_j)) \cdot (D_n^{\mathrm{asc}} P(\chi))_j$. -/
theorem hasDerivAt_of_comp_inv_mapped_chebyshevLobattoAscDiffMatrix {n : ℕ} (hn : 1 ≤ n)
    {H Hinv H' f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n) {j : Fin (n + 1)}
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n)
    (hHHinv : ∀ χ ∈ Set.Ioo (-1 : ℝ) 1, H (Hinv χ) = χ)
    (hHinvH : ∀ y : ℝ, Hinv (H y) = y)
    (hH : HasDerivAt H (H' (Hinv (chebyshevLobattoAscNode n j)))
      (Hinv (chebyshevLobattoAscNode n j)))
    (hf : ∀ᶠ z in 𝓝 (chebyshevLobattoAscNode n j), (f ∘ Hinv) z = P.eval z) :
    HasDerivAt f
      (H' (Hinv (chebyshevLobattoAscNode n j)) *
        (chebyshevLobattoAscDiffMatrix n *ᵥ
          (fun i ↦ P.eval (chebyshevLobattoAscNode n i))) j)
      (Hinv (chebyshevLobattoAscNode n j)) := by
  rw [chebyshevLobattoAscDiffMatrix_mulVec_eval hn hP j]
  exact hasDerivAt_of_comp_inv_eventuallyEq
    (hHHinv _ (chebyshevLobattoAscNode_mem_Ioo hj0 hjn))
    (Eventually.of_forall hHinvH) hH hf

/-- **Complex-valued mapped polynomial chain rule (direct composition form)**: if
$H(H^{-1}(\chi)) = \chi$, $H$ has derivative $H'(H^{-1}(\chi))$ at $H^{-1}(\chi)$, and
$f(y) = P(H(y))$ on a neighborhood of $H^{-1}(\chi)$ for $f : \mathbb{R} \to \mathbb{C}$ and
$P \in \mathbb{C}[X]$, then $f$ has derivative $H'(H^{-1}(\chi)) P'(\chi)$ at $H^{-1}(\chi)$. -/
theorem hasDerivAt_comp_of_hasDerivAt_inv_complex {H Hinv H' : ℝ → ℝ} {f : ℝ → ℂ}
    {P : ℂ[X]} {χ : ℝ} (hHHinv : H (Hinv χ) = χ)
    (hH : HasDerivAt H (H' (Hinv χ)) (Hinv χ))
    (hf : ∀ᶠ y in 𝓝 (Hinv χ), f y = P.eval (H y : ℂ)) :
    HasDerivAt f ((H' (Hinv χ) : ℂ) * P.derivative.eval (χ : ℂ)) (Hinv χ) := by
  have hcomp : HasDerivAt (fun y : ℝ ↦ P.eval (H y : ℂ))
      ((H' (Hinv χ) : ℂ) • P.derivative.eval (H (Hinv χ) : ℂ)) (Hinv χ) := by
    simpa only [Function.comp_def] using
      (P.hasDerivAt (H (Hinv χ) : ℂ)).scomp (Hinv χ) hH.ofReal_comp
  rw [hHHinv, smul_eq_mul] at hcomp
  exact hcomp.congr_of_eventuallyEq hf

/-- **Complex-valued mapped polynomial chain rule (inverse-chart form)**: if
$H(H^{-1}(\chi)) = \chi$ and $H^{-1}(H(y)) = y$ near $H^{-1}(\chi)$, $H$ has derivative
$H'(H^{-1}(\chi))$ at $H^{-1}(\chi)$, and $(f \circ H^{-1})(z) = P(z)$ near $\chi$ for
$f : \mathbb{R} \to \mathbb{C}$ and $P \in \mathbb{C}[X]$, then $f$ has derivative
$H'(H^{-1}(\chi)) P'(\chi)$ at $H^{-1}(\chi)$. -/
theorem hasDerivAt_of_comp_inv_eventuallyEq_complex {H Hinv H' : ℝ → ℝ} {f : ℝ → ℂ}
    {P : ℂ[X]} {χ : ℝ} (hHHinv : H (Hinv χ) = χ)
    (hHinvH : ∀ᶠ y in 𝓝 (Hinv χ), Hinv (H y) = y)
    (hH : HasDerivAt H (H' (Hinv χ)) (Hinv χ))
    (hf : ∀ᶠ z in 𝓝 χ, (f ∘ Hinv) z = P.eval (z : ℂ)) :
    HasDerivAt f ((H' (Hinv χ) : ℂ) * P.derivative.eval (χ : ℂ)) (Hinv χ) := by
  have ht : Filter.Tendsto H (𝓝 (Hinv χ)) (𝓝 χ) := by
    simpa only [hHHinv] using hH.continuousAt.tendsto
  have hf_eq : ∀ᶠ y in 𝓝 (Hinv χ), f y = P.eval (H y : ℂ) := by
    filter_upwards [hHinvH, ht.eventually hf] with y hy1 hy2
    simpa only [Function.comp_apply, hy1] using hy2
  exact hasDerivAt_comp_of_hasDerivAt_inv_complex hHHinv hH hf_eq

/-- **Complex-valued mapped Chebyshev–Lobatto differentiation (inverse-chart form on $(-1, 1)$)**:
for $n \ge 1$, $0 < j < n$, $P \in \mathbb{C}[X]$ with $P.\mathrm{natDegree} \le n$, and
$f : \mathbb{R} \to \mathbb{C}$ satisfying $(f \circ H^{-1})(z) = P(z)$ near $\chi_j$,
the derivative of $f$ at $H^{-1}(\chi_j)$ equals
$H'(H^{-1}(\chi_j)) \cdot (D_n^{\mathrm{asc},\mathbb{C}} P(\chi))_j$. -/
theorem hasDerivAt_of_comp_inv_mapped_chebyshevLobattoAscDiffMatrix_complex {n : ℕ} (hn : 1 ≤ n)
    {H Hinv H' : ℝ → ℝ} {f : ℝ → ℂ} {P : ℂ[X]} (hP : P.natDegree ≤ n) {j : Fin (n + 1)}
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n)
    (hHHinv : ∀ χ ∈ Set.Ioo (-1 : ℝ) 1, H (Hinv χ) = χ) (hHinvH : ∀ y : ℝ, Hinv (H y) = y)
    (hH : HasDerivAt H (H' (Hinv (chebyshevLobattoAscNode n j)))
      (Hinv (chebyshevLobattoAscNode n j)))
    (hf : ∀ᶠ z in 𝓝 (chebyshevLobattoAscNode n j), (f ∘ Hinv) z = P.eval (z : ℂ)) :
    HasDerivAt f
      ((H' (Hinv (chebyshevLobattoAscNode n j)) : ℂ) *
        ((chebyshevLobattoAscDiffMatrix n).map Complex.ofReal *ᵥ
          (fun i ↦ P.eval (chebyshevLobattoAscNode n i : ℂ))) j)
      (Hinv (chebyshevLobattoAscNode n j)) := by
  rw [chebyshevLobattoAscDiffMatrix_map_ofReal_mulVec_eval hn hP j]
  exact hasDerivAt_of_comp_inv_eventuallyEq_complex
    (hHHinv _ (chebyshevLobattoAscNode_mem_Ioo hj0 hjn))
    (Eventually.of_forall hHinvH) hH hf

/-- Derivative of the rescaled hyperbolic tangent $y \mapsto \tanh(a y)$ in $\mathrm{sech}^2$ form:
`a / Real.cosh (a * x) ^ 2`. -/
theorem hasDerivAt_tanh_mul_div_cosh_sq (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (a * y)) (a / Real.cosh (a * x) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hcomp := (Real.hasDerivAt_tanh (a * x)).comp x hlin
  refine hcomp.congr_deriv ?_
  ring

/-- Derivative of the rescaled hyperbolic tangent $y \mapsto \tanh(a y)$ in polynomial-in-$\tanh$
form: `a * (1 - Real.tanh (a * x) ^ 2)`. -/
theorem hasDerivAt_tanh_mul (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (a * y)) (a * (1 - Real.tanh (a * x) ^ 2)) x := by
  refine (hasDerivAt_tanh_mul_div_cosh_sq a x).congr_deriv ?_
  rw [Real.one_sub_tanh_sq (a * x)]
  ring

/-- For $a > 0$, $y \mapsto \tanh(a y)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_tanh_mul {a : ℝ} (ha : 0 < a) :
    StrictMono (fun y ↦ Real.tanh (a * y)) :=
  Real.tanh_strictMono.comp (strictMono_id.const_mul ha)

/-- For $a > 0$, $y \mapsto \tanh(a y)$ restricts to a bijection from $\mathbb{R}$ onto
$(-1, 1)$. -/
theorem bijOn_tanh_mul {a : ℝ} (ha : 0 < a) :
    Set.BijOn (fun y ↦ Real.tanh (a * y)) Set.univ (Set.Ioo (-1 : ℝ) 1) := by
  have hlin : Set.BijOn (fun y : ℝ ↦ a * y) Set.univ Set.univ :=
    (Equiv.mulLeft₀ a ha.ne').bijective.bijOn_univ
  exact Real.tanh_bijOn.comp hlin

/-- For $a > 0$, the range of $y \mapsto \tanh(a y)$ is $(-1, 1)$. -/
theorem range_tanh_mul {a : ℝ} (ha : 0 < a) :
    Set.range (fun y ↦ Real.tanh (a * y)) = Set.Ioo (-1 : ℝ) 1 := by
  rw [← Set.image_univ]
  exact (bijOn_tanh_mul ha).image_eq

/-- Right inverse identity for $y \mapsto \tanh(a y)$ and $\chi \mapsto \mathrm{artanh}(\chi) / a$
on $(-1, 1)$ when $a \ne 0$. -/
theorem tanh_mul_artanh_div {a χ : ℝ} (ha : a ≠ 0) (hχ : χ ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.tanh (a * (Real.artanh χ / a)) = χ := by
  rw [mul_div_cancel₀ _ ha, Real.tanh_artanh hχ]

/-- Left inverse identity for $y \mapsto \tanh(a y)$ and $\chi \mapsto \mathrm{artanh}(\chi) / a$
on $\mathbb{R}$ when $a \ne 0$. -/
theorem artanh_tanh_mul_div {a x : ℝ} (ha : a ≠ 0) :
    Real.artanh (Real.tanh (a * x)) / a = x := by
  rw [Real.artanh_tanh, mul_div_cancel_left₀ _ ha]

/-- Derivative of $y \mapsto \tanh(a y)$ evaluated at the inverse point
$x = \mathrm{artanh}(\chi) / a$ for $\chi \in (-1, 1)$ and $a \ne 0$:
`HasDerivAt (fun y ↦ Real.tanh (a * y)) (a * (1 - χ ^ 2)) (Real.artanh χ / a)`. -/
theorem hasDerivAt_tanh_mul_at_artanh_div {a χ : ℝ} (ha : a ≠ 0) (hχ : χ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y ↦ Real.tanh (a * y)) (a * (1 - χ ^ 2)) (Real.artanh χ / a) := by
  have hd := hasDerivAt_tanh_mul a (Real.artanh χ / a)
  rwa [tanh_mul_artanh_div ha hχ] at hd

/-- **Hyperbolic tangent mapped Chebyshev–Lobatto differentiation**: for $n \ge 1$, $a \ne 0$,
any strictly interior node $\chi_j = \mathrm{chebyshevLobattoAscNode}\; n\; j$ ($0 < j < n$), and
any polynomial $P$ of degree at most $n$ satisfying $(f \circ (\mathrm{artanh} \cdot / a)) = P$
near $\chi_j$, $f$ has derivative at $\mathrm{artanh}(\chi_j) / a$ equal to
$a (1 - \chi_j^2) (D_n^{\mathrm{asc}} P(\chi))_j$. -/
theorem hasDerivAt_tanh_mapped_chebyshevLobattoAscDiffMatrix {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ n) {j : Fin (n + 1)}
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n)
    (hf : ∀ᶠ z in 𝓝 (chebyshevLobattoAscNode n j),
      (f ∘ (fun χ ↦ Real.artanh χ / a)) z = P.eval z) :
    HasDerivAt f
      (a * (1 - chebyshevLobattoAscNode n j ^ 2) *
        (chebyshevLobattoAscDiffMatrix n *ᵥ
          (fun i ↦ P.eval (chebyshevLobattoAscNode n i))) j)
      (Real.artanh (chebyshevLobattoAscNode n j) / a) := by
  have hχ_mem : chebyshevLobattoAscNode n j ∈ Set.Ioo (-1 : ℝ) 1 :=
    chebyshevLobattoAscNode_mem_Ioo hj0 hjn
  have hres := hasDerivAt_of_comp_inv_mapped_chebyshevLobattoAscDiffMatrix hn hP hj0 hjn
    (H := fun y ↦ Real.tanh (a * y)) (Hinv := fun χ ↦ Real.artanh χ / a)
    (H' := fun y ↦ a * (1 - Real.tanh (a * y) ^ 2))
    (fun _ hχ ↦ tanh_mul_artanh_div ha hχ)
    (fun _ ↦ artanh_tanh_mul_div ha)
    (hasDerivAt_tanh_mul a (Real.artanh (chebyshevLobattoAscNode n j) / a))
    hf
  rwa [tanh_mul_artanh_div ha hχ_mem] at hres

/-- **Complex-valued hyperbolic tangent mapped Chebyshev–Lobatto differentiation**: for $n \ge 1$,
$a \ne 0$, strictly interior node $0 < j < n$, $P \in \mathbb{C}[X]$ with
$P.\mathrm{natDegree} \le n$, and $f : \mathbb{R} \to \mathbb{C}$ satisfying
$(f \circ (\mathrm{artanh} \cdot / a))(z) = P(z)$ near $\chi_j$, $f$ has derivative at
$\mathrm{artanh}(\chi_j) / a$ equal to
$a (1 - \chi_j^2) (D_n^{\mathrm{asc},\mathbb{C}} P(\chi))_j$. -/
theorem hasDerivAt_tanh_mapped_chebyshevLobattoAscDiffMatrix_complex {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℂ} {P : ℂ[X]} (hP : P.natDegree ≤ n) {j : Fin (n + 1)}
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n)
    (hf : ∀ᶠ z in 𝓝 (chebyshevLobattoAscNode n j),
      (f ∘ (fun χ ↦ Real.artanh χ / a)) z = P.eval (z : ℂ)) :
    HasDerivAt f
      (((a * (1 - chebyshevLobattoAscNode n j ^ 2) : ℝ) : ℂ) *
        ((chebyshevLobattoAscDiffMatrix n).map Complex.ofReal *ᵥ
          (fun i ↦ P.eval (chebyshevLobattoAscNode n i : ℂ))) j)
      (Real.artanh (chebyshevLobattoAscNode n j) / a) := by
  have hχ_mem : chebyshevLobattoAscNode n j ∈ Set.Ioo (-1 : ℝ) 1 :=
    chebyshevLobattoAscNode_mem_Ioo hj0 hjn
  have hres := hasDerivAt_of_comp_inv_mapped_chebyshevLobattoAscDiffMatrix_complex hn hP hj0 hjn
    (H := fun y ↦ Real.tanh (a * y)) (Hinv := fun χ ↦ Real.artanh χ / a)
    (H' := fun y ↦ a * (1 - Real.tanh (a * y) ^ 2))
    (fun _ hχ ↦ tanh_mul_artanh_div ha hχ)
    (fun _ ↦ artanh_tanh_mul_div ha)
    (hasDerivAt_tanh_mul a (Real.artanh (chebyshevLobattoAscNode n j) / a))
    hf
  rwa [tanh_mul_artanh_div ha hχ_mem] at hres

end MappedCollocation

/-! ### Non-Vacuity and Aliasing Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness at $n = 2$, $P = T_2$**: for every node $j \in \mathrm{Fin}\; 3$,
`(chebyshevLobattoDiffMatrix 2 *ᵥ (fun i ↦ (T ℝ 2).eval (clenshawCurtisNode 2 i))) j` equals
`4 * clenshawCurtisNode 2 j`. -/
theorem chebyshevLobattoDiffMatrix_two_T_two (j : Fin 3) :
    (chebyshevLobattoDiffMatrix 2 *ᵥ (fun i ↦ (T ℝ 2).eval (clenshawCurtisNode 2 i))) j =
      4 * clenshawCurtisNode 2 j := by
  have hdeg : (T ℝ 2).natDegree ≤ 2 := by simp
  rw [chebyshevLobattoDiffMatrix_mulVec_eval (by omega) hdeg j]
  have hd : (T ℝ 2).derivative = 4 * Polynomial.X := by
    rw [T_two]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, Polynomial.derivative_one, sub_zero, Polynomial.C_ofNat]
    ring
  rw [hd, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

/-- Concrete numerical witness at $n = 2$: evaluating $T_2$ at the descending nodes
$(1, 0, -1)$ yields `(1, -1, 1)`, and `chebyshevLobattoDiffMatrix 2` maps `![1, -1, 1]` to
`(4, 0, -4)`. -/
theorem chebyshevLobattoDiffMatrix_two_explicit_witness :
    (fun i : Fin 3 ↦ (T ℝ 2).eval (clenshawCurtisNode 2 i)) = ![1, -1, 1] ∧
      chebyshevLobattoDiffMatrix 2 *ᵥ ![1, -1, 1] = ![4, 0, -4] := by
  have hnodes : clenshawCurtisNode 2 0 = 1 ∧ clenshawCurtisNode 2 1 = 0 ∧
      clenshawCurtisNode 2 2 = -1 := by
    refine ⟨clenshawCurtisNode_zero 2, ?_, clenshawCurtisNode_last (by omega)⟩
    rw [clenshawCurtisNode_eq_cos]
    simp only [Fin.val_one, Nat.cast_one, one_mul, Nat.cast_ofNat, Real.cos_pi_div_two]
  have heval : (fun i : Fin 3 ↦ (T ℝ 2).eval (clenshawCurtisNode 2 i)) = ![1, -1, 1] := by
    ext i
    fin_cases i <;> simp [hnodes.1, hnodes.2.1, hnodes.2.2, T_two] <;> norm_num
  refine ⟨heval, ?_⟩
  ext j
  rw [← heval, chebyshevLobattoDiffMatrix_two_T_two j]
  fin_cases j <;> simp [hnodes.1, hnodes.2.1, hnodes.2.2]

/-- **Aliasing sharpness witness at $n = 1$, $P = X^2$**: the degree hypothesis
$P.\mathrm{natDegree} \le n$ in `chebyshevLobattoDiffMatrix_mulVec_eval` is sharp. At $n = 1$,
$X^2$ agrees with $1$ on the nodes $\{-1, 1\}$, so `chebyshevLobattoDiffMatrix 1` returns $0$ at
node $0$ whereas $(X^2)'(1) = 2 \ne 0$. -/
theorem chebyshevLobattoDiffMatrix_one_X_sq_ne_derivative :
    (chebyshevLobattoDiffMatrix 1 *ᵥ
        (fun i ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval (clenshawCurtisNode 1 i))) 0 = 0 ∧
      ((Polynomial.X : ℝ[X]) ^ 2).derivative.eval (clenshawCurtisNode 1 0) = 2 ∧
      (chebyshevLobattoDiffMatrix 1 *ᵥ
        (fun i ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval (clenshawCurtisNode 1 i))) 0 ≠
        ((Polynomial.X : ℝ[X]) ^ 2).derivative.eval (clenshawCurtisNode 1 0) := by
  have hnodes : clenshawCurtisNode 1 0 = 1 ∧ clenshawCurtisNode 1 1 = -1 :=
    ⟨clenshawCurtisNode_zero 1, clenshawCurtisNode_last (by omega)⟩
  have hagree : (fun i : Fin 2 ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval (clenshawCurtisNode 1 i)) =
      (fun i : Fin 2 ↦ (1 : ℝ[X]).eval (clenshawCurtisNode 1 i)) := by
    ext i
    fin_cases i <;> simp [hnodes.1, hnodes.2]
  have hdiff0 : (chebyshevLobattoDiffMatrix 1 *ᵥ
      (fun i ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval (clenshawCurtisNode 1 i))) 0 = 0 := by
    have h1 : (1 : ℝ[X]).natDegree ≤ 1 := by simp
    rw [hagree, chebyshevLobattoDiffMatrix_mulVec_eval (by omega) h1]
    simp
  have htrue : ((Polynomial.X : ℝ[X]) ^ 2).derivative.eval (clenshawCurtisNode 1 0) = 2 := by
    simp [hnodes.1]
    norm_num
  refine ⟨hdiff0, htrue, ?_⟩
  rw [hdiff0, htrue]
  norm_num

/-- **Active non-vacuity witness for mapped Chebyshev–Lobatto differentiation**: for $n = 2$,
scaling $a = 1$, interior node $j = 1$ ($\chi_1 = 0$, $x_1 = \mathrm{artanh}(0) = 0$), $P = X$,
and $f = \tanh$, all hypotheses of `hasDerivAt_tanh_mapped_chebyshevLobattoAscDiffMatrix` hold
and yield `HasDerivAt Real.tanh 1 0`. -/
theorem hasDerivAt_tanh_mapped_witness :
    HasDerivAt Real.tanh
      (1 * (1 - chebyshevLobattoAscNode 2 1 ^ 2) *
        (chebyshevLobattoAscDiffMatrix 2 *ᵥ
          (fun i ↦ (Polynomial.X : ℝ[X]).eval (chebyshevLobattoAscNode 2 i))) 1)
      (Real.artanh (chebyshevLobattoAscNode 2 1) / 1) ∧
      chebyshevLobattoAscNode 2 1 = 0 ∧
      1 * (1 - chebyshevLobattoAscNode 2 1 ^ 2) *
        (chebyshevLobattoAscDiffMatrix 2 *ᵥ
          (fun i ↦ (Polynomial.X : ℝ[X]).eval (chebyshevLobattoAscNode 2 i))) 1 = 1 := by
  have hnode : chebyshevLobattoAscNode 2 1 = 0 := by
    rw [chebyshevLobattoAscNode_eq_cos]
    simp only [Fin.val_one, Nat.reduceSub, Nat.cast_one, one_mul, Nat.cast_ofNat,
      Real.cos_pi_div_two]
  have hP : (Polynomial.X : ℝ[X]).natDegree ≤ 2 := by simp
  have hf : ∀ᶠ z in 𝓝 (chebyshevLobattoAscNode 2 1),
      (Real.tanh ∘ (fun χ ↦ Real.artanh χ / 1)) z = (Polynomial.X : ℝ[X]).eval z := by
    filter_upwards [isOpen_Ioo.mem_nhds (chebyshevLobattoAscNode_mem_Ioo (by decide) (by decide))]
      with z hz
    simp [Real.tanh_artanh hz]
  have hd := hasDerivAt_tanh_mapped_chebyshevLobattoAscDiffMatrix (n := 2) (by omega)
    (a := 1) one_ne_zero hP (j := 1) (by decide) (by decide) hf
  have hval : 1 * (1 - chebyshevLobattoAscNode 2 1 ^ 2) *
      (chebyshevLobattoAscDiffMatrix 2 *ᵥ
        (fun i ↦ (Polynomial.X : ℝ[X]).eval (chebyshevLobattoAscNode 2 i))) 1 = 1 := by
    rw [chebyshevLobattoAscDiffMatrix_mulVec_eval (by omega) hP 1, hnode]
    simp
  exact ⟨hd, hnode, hval⟩

end Witnesses

end Polynomial.Chebyshev
