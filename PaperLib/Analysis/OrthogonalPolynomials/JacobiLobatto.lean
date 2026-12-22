module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.NumericalAnalysis.Approximation.Lagrange

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gauss–Jacobi–Lobatto Quadrature Nodes, Weights, Asymptotics, and Error Estimates

Develops the `(n + 2)`-point Gauss–Jacobi–Lobatto quadrature rule on `[-1, 1]` relative to the
classical Jacobi weight `w_{α, β}(t) = (1 - t)^α (1 + t)^β` (`-1 < α`, `-1 < β`):

1. **Quadrature nodes**: `PaperLib.Polynomial.gaussJacobiLobattoNode α β n` consisting of the
   endpoints `-1` and `1` together with the `n` strictly increasing interior zeros
   `jacobiZero (α + 1) (β + 1) n` of `P_n^{(α + 1, β + 1)}`, with strict monotonicity, endpoint
   membership in `[-1, 1]`, and reflection symmetry `α ↔ β`.
2. **Quadrature weights and degree-`(2n + 1)` exactness**:
   `PaperLib.Polynomial.gaussJacobiLobattoWeight` and `PaperLib.Polynomial.gaussJacobiLobattoError`,
   degree-`(2n + 1)` polynomial exactness, total weight mass `jacobiNormSq α β 0`, alternative
   integral and Gauss–Jacobi representations of the endpoint and interior weights, closed-form Gamma
   formulas for `w_0` and `w_{n + 1}`, strict positivity of all weights, and two-sided
   `Θ((n + 1)^{-(2β + 2)})` and `Θ((n + 1)^{-(2α + 2)})` endpoint-weight bounds via
   `Real.shiftedGammaRatio`.
3. **Uniform-norm error estimates and benchmarks**: best-approximation error estimate
   `|e_n(f)| ≤ 2 (∫_{-1}^1 w_{α, β}(t) dt) E_{2n + 1}(f)_∞`, concrete trapezoidal (`n = 0`),
   Simpson (`n = 1`), and asymmetric (`α = 1, β = 0`) weight evaluations, and degree-`(2n + 2)`
   sharpness for every `n : ℕ`.

## Main declarations

* `PaperLib.Polynomial.gaussJacobiLobattoNode`, `PaperLib.Polynomial.gaussJacobiLobattoNode_def`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_zero`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_last`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_castSucc_succ`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_succ_castSucc`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_interior`,
  `PaperLib.Polynomial.strictMono_gaussJacobiLobattoNode`,
  `PaperLib.Polynomial.injective_gaussJacobiLobattoNode`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_mem_Icc`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_interior_mem_Ioo`,
  `PaperLib.Polynomial.eval_jacobiPoly_gaussJacobiLobattoNode_interior`,
  `PaperLib.Polynomial.eval_nodal_jacobiPoly_gaussJacobiLobattoNode`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_eq_neg_rev`.
* `PaperLib.Polynomial.gaussJacobiLobattoWeight`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_def`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_eq_rev`,
  `PaperLib.Polynomial.gaussJacobiLobattoError`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_def`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_zero`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_add`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_neg`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_sub`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_smul`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_congr`,
  `PaperLib.Polynomial.sum_gaussJacobiLobattoWeight_mul_eval_eq_integral`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_poly_eq_zero`,
  `PaperLib.Polynomial.sum_gaussJacobiLobattoWeight`,
  `PaperLib.Polynomial.sum_gaussJacobiLobattoWeight_eq_integral`.
* `PaperLib.Polynomial.gaussJacobiLobattoWeight_zero_eq_integral`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_last_eq_integral`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_interior_eq_gaussJacobiWeight`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_interior_eq_integral_basis_sq`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_zero_succ`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_zero_eq_gamma`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_last_eq_gamma`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_pos`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoWeight_zero_bounds`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoWeight_last_bounds`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoWeight_zero_bounds_of_pos`,
  `PaperLib.Polynomial.exists_pos_gaussJacobiLobattoWeight_last_bounds_of_pos`.
* `PaperLib.Polynomial.abs_gaussJacobiLobattoError_le_of_bound`,
  `PaperLib.Polynomial.abs_gaussJacobiLobattoError_le_of_poly`,
  `PaperLib.Polynomial.abs_gaussJacobiLobattoError_le_bestUniformError`,
  `PaperLib.Polynomial.abs_gaussJacobiLobattoError_le_bestUniformError_of_continuousOn`.
* Examples and sharpness: `PaperLib.Polynomial.gaussJacobiLobattoNode_legendre_zero`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_legendre_zero`,
  `PaperLib.Polynomial.gaussJacobiLobattoNode_legendre_one`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_legendre_one`,
  `PaperLib.Polynomial.gaussJacobiLobattoWeight_one_zero_zero`,
  `PaperLib.Polynomial.gaussJacobiLobattoError_sharp`.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society, 1975.
* P. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. **18** (1979), no. 213.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace PaperLib.Polynomial

section Nodes

/-- The `(n + 2)` Gauss–Jacobi–Lobatto nodes on `[-1, 1]` for Jacobi parameters `(α, β)`:
`-1`, followed by the `n` zeros `jacobiZero (α + 1) (β + 1) n` of `P_n^{(α + 1, β + 1)}`,
followed by `1`. -/
def gaussJacobiLobattoNode (α β : ℝ) (n : ℕ) : Fin (n + 2) → ℝ :=
  Fin.cons (-1) (Fin.snoc (jacobiZero (α + 1) (β + 1) n) 1)

/-- Definitional unfolding of `PaperLib.Polynomial.gaussJacobiLobattoNode`. -/
theorem gaussJacobiLobattoNode_def (α β : ℝ) (n : ℕ) :
    gaussJacobiLobattoNode α β n =
      Fin.cons (-1) (Fin.snoc (jacobiZero (α + 1) (β + 1) n) 1) :=
  (rfl)

/-- The initial Gauss–Jacobi–Lobatto node is always `-1`. -/
@[simp, grind =]
theorem gaussJacobiLobattoNode_zero (α β : ℝ) (n : ℕ) :
    gaussJacobiLobattoNode α β n 0 = -1 := by
  simp [gaussJacobiLobattoNode_def]

/-- The final Gauss–Jacobi–Lobatto node is always `1`. -/
@[simp, grind =]
theorem gaussJacobiLobattoNode_last (α β : ℝ) (n : ℕ) :
    gaussJacobiLobattoNode α β n (Fin.last (n + 1)) = 1 := by
  rw [gaussJacobiLobattoNode_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- For `k : Fin n`, the `(k + 1)`-th Gauss–Jacobi–Lobatto node (indexed by `k.castSucc.succ`)
is `jacobiZero (α + 1) (β + 1) n k`. -/
theorem gaussJacobiLobattoNode_castSucc_succ (α β : ℝ) (n : ℕ) (k : Fin n) :
    gaussJacobiLobattoNode α β n k.castSucc.succ = jacobiZero (α + 1) (β + 1) n k := by
  simp [gaussJacobiLobattoNode_def]

/-- For `k : Fin n`, the `(k + 1)`-th Gauss–Jacobi–Lobatto node (indexed by `k.succ.castSucc`)
is `jacobiZero (α + 1) (β + 1) n k`. -/
theorem gaussJacobiLobattoNode_succ_castSucc (α β : ℝ) (n : ℕ) (k : Fin n) :
    gaussJacobiLobattoNode α β n k.succ.castSucc = jacobiZero (α + 1) (β + 1) n k := by
  rw [← Fin.succ_castSucc, gaussJacobiLobattoNode_castSucc_succ]

/-- Interior node identification for any `j : Fin (n + 2)` with `j.val ≠ 0` and `j.val ≠ n + 1`. -/
theorem gaussJacobiLobattoNode_interior (α β : ℝ) {n : ℕ} {j : Fin (n + 2)}
    (hj0 : j.val ≠ 0) (hjn : j.val ≠ n + 1) :
    gaussJacobiLobattoNode α β n j =
      jacobiZero (α + 1) (β + 1) n ⟨j.val - 1, by omega⟩ := by
  have hj : j = (⟨j.val - 1, by omega⟩ : Fin n).castSucc.succ := by
    ext; simp; omega
  conv_lhs => rw [hj]
  exact gaussJacobiLobattoNode_castSucc_succ α β n _

/-- Strict monotonicity of the `(n + 2)` Gauss–Jacobi–Lobatto nodes for `-1 < α` and `-1 < β`. -/
theorem strictMono_gaussJacobiLobattoNode {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    StrictMono (gaussJacobiLobattoNode α β n) := by
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  have hsnoc : StrictMono (Fin.snoc (jacobiZero (α + 1) (β + 1) n) (1 : ℝ)) := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      rcases Fin.eq_castSucc_of_ne_last hij.ne with ⟨k, rfl⟩
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (jacobiZero_mem_Ioo hα1 hβ1 n k).2
    | cast j' =>
      rcases Fin.eq_castSucc_of_ne_last (lt_trans hij (Fin.castSucc_lt_last j')).ne with
        ⟨i', rfl⟩
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact strictMono_jacobiZero hα1 hβ1 n (Fin.castSucc_lt_castSucc_iff.mp hij)
  rw [gaussJacobiLobattoNode_def]
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    rcases Fin.eq_succ_of_ne_zero hij.ne' with ⟨m, rfl⟩
    rw [Fin.cons_zero, Fin.cons_succ]
    induction m using Fin.lastCases with
    | last => rw [Fin.snoc_last]; norm_num
    | cast k => rw [Fin.snoc_castSucc]; exact (jacobiZero_mem_Ioo hα1 hβ1 n k).1
  | succ i' =>
    rcases Fin.eq_succ_of_ne_zero (lt_of_le_of_lt (Fin.zero_le _) hij).ne' with ⟨j', rfl⟩
    rw [Fin.cons_succ, Fin.cons_succ]
    exact hsnoc (Fin.succ_lt_succ_iff.mp hij)

/-- Pairwise distinctness of the `(n + 2)` Gauss–Jacobi–Lobatto nodes for `-1 < α` and
`-1 < β`. -/
theorem injective_gaussJacobiLobattoNode {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    Function.Injective (gaussJacobiLobattoNode α β n) :=
  (strictMono_gaussJacobiLobattoNode hα hβ n).injective

/-- Every Gauss–Jacobi–Lobatto node lies in `[-1, 1]` for `-1 < α` and `-1 < β`. -/
theorem gaussJacobiLobattoNode_mem_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (j : Fin (n + 2)) :
    gaussJacobiLobattoNode α β n j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmono := (strictMono_gaussJacobiLobattoNode hα hβ n).monotone
  exact ⟨by simpa using hmono (Fin.zero_le j),
    by simpa using hmono (Fin.le_last j)⟩

/-- Every interior Gauss–Jacobi–Lobatto node lies in `(-1, 1)` for `-1 < α` and `-1 < β`. -/
theorem gaussJacobiLobattoNode_interior_mem_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin n) :
    gaussJacobiLobattoNode α β n k.castSucc.succ ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [gaussJacobiLobattoNode_castSucc_succ]
  exact jacobiZero_mem_Ioo (by linarith) (by linarith) n k

/-- Every interior Gauss–Jacobi–Lobatto node is a root of `P_n^{(α + 1, β + 1)}`. -/
@[simp]
theorem eval_jacobiPoly_gaussJacobiLobattoNode_interior {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin n) :
    (jacobiPoly ℝ (α + 1) (β + 1) n).eval (gaussJacobiLobattoNode α β n k.castSucc.succ) = 0 := by
  rw [gaussJacobiLobattoNode_castSucc_succ]
  exact eval_jacobiZero (by linarith) (by linarith) n k

/-- Every Gauss–Jacobi–Lobatto node is a root of `(1 - X ^ 2) * P_n^{(α + 1, β + 1)}`. -/
theorem eval_nodal_jacobiPoly_gaussJacobiLobattoNode {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (j : Fin (n + 2)) :
    ((1 - X ^ 2) * jacobiPoly ℝ (α + 1) (β + 1) n).eval (gaussJacobiLobattoNode α β n j) = 0 := by
  induction j using Fin.cases with
  | zero => simp
  | succ m =>
    induction m using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, gaussJacobiLobattoNode_last]
      simp
    | cast k =>
      rw [eval_mul, eval_jacobiPoly_gaussJacobiLobattoNode_interior hα hβ n k, mul_zero]

/-- Reflection symmetry of Gauss–Jacobi–Lobatto nodes under `α ↔ β`:
`gaussJacobiLobattoNode α β n j = -gaussJacobiLobattoNode β α n j.rev`. -/
theorem gaussJacobiLobattoNode_eq_neg_rev {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (j : Fin (n + 2)) :
    gaussJacobiLobattoNode α β n j = -gaussJacobiLobattoNode β α n j.rev := by
  induction j using Fin.cases with
  | zero =>
    have hrev : (0 : Fin (n + 2)).rev = Fin.last (n + 1) := by ext; simp
    rw [hrev, gaussJacobiLobattoNode_zero, gaussJacobiLobattoNode_last]
  | succ m =>
    induction m using Fin.lastCases with
    | last =>
      have hrev : (Fin.last (n + 1)).rev = 0 := by ext; simp
      rw [Fin.succ_last, hrev, gaussJacobiLobattoNode_last, gaussJacobiLobattoNode_zero]
      ring
    | cast k =>
      have hrev : k.castSucc.succ.rev = k.rev.castSucc.succ := by
        ext
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hrev, gaussJacobiLobattoNode_castSucc_succ, gaussJacobiLobattoNode_castSucc_succ,
        jacobiZero_eq_neg_jacobiZero_rev (by linarith) (by linarith) n k]

end Nodes

section WeightsAndExactness

/-- The `j`-th Gauss–Jacobi–Lobatto quadrature weight on `n + 2` nodes for `jacobiWeight α β`:
`∫_{-1}^1 w_{α, β}(x) ℓ_j(x) dx`, where `ℓ_j` is the Lagrange fundamental polynomial for
`gaussJacobiLobattoNode α β n`. -/
def gaussJacobiLobattoWeight (α β : ℝ) (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    jacobiWeight α β x * (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).eval x

/-- Definitional unfolding of `PaperLib.Polynomial.gaussJacobiLobattoWeight`. -/
theorem gaussJacobiLobattoWeight_def (α β : ℝ) (n : ℕ) (j : Fin (n + 2)) :
    gaussJacobiLobattoWeight α β n j =
      ∫ x in (-1 : ℝ)..1,
        jacobiWeight α β x * (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).eval x :=
  (rfl)

private lemma jacobiWeight_neg (α β x : ℝ) :
    jacobiWeight α β (-x) = jacobiWeight β α x := by
  simp only [jacobiWeight_def, sub_neg_eq_add]
  rw [show (1 : ℝ) + (-x) = 1 - x by ring, mul_comm]

private lemma eval_lagrangeBasis_gaussJacobiLobattoNode_neg {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) (j : Fin (n + 2)) (x : ℝ) :
    (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).eval (-x) =
      (Lagrange.basis Finset.univ (gaussJacobiLobattoNode β α n) j.rev).eval x := by
  let P : ℝ[X] := (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).comp (-X)
  have hLdeg :
      (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).degree =
        ((n + 1 : ℕ) : WithBot ℕ) := by
    have hinj : Set.InjOn (gaussJacobiLobattoNode α β n) (Finset.univ : Finset (Fin (n + 2))) :=
      (injective_gaussJacobiLobattoNode hα hβ n).injOn
    simpa using Lagrange.degree_basis hinj (mem_univ j)
  have hPdeg : P.degree < #(Finset.univ : Finset (Fin (n + 2))) := by
    have hle : P.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
      have hnd : P.natDegree ≤ n + 1 := by
        dsimp [P]
        rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
        exact natDegree_le_of_degree_le hLdeg.le
      exact degree_le_natDegree.trans (by exact_mod_cast hnd)
    simpa using hle.trans_lt (by exact_mod_cast Nat.lt_succ_self (n + 1))
  have hinj' : Set.InjOn (gaussJacobiLobattoNode β α n) (Finset.univ : Finset (Fin (n + 2))) :=
    (injective_gaussJacobiLobattoNode hβ hα n).injOn
  have hinj : Set.InjOn (gaussJacobiLobattoNode α β n) (Finset.univ : Finset (Fin (n + 2))) :=
    (injective_gaussJacobiLobattoNode hα hβ n).injOn
  have hPeq : P = Lagrange.basis Finset.univ (gaussJacobiLobattoNode β α n) j.rev := by
    have hinterp := Lagrange.eq_interpolate_of_eval_eq
      (fun i : Fin (n + 2) ↦ if i = j.rev then (1 : ℝ) else 0) hinj' hPdeg (fun i _ ↦ by
        dsimp [P]
        have hnode : -gaussJacobiLobattoNode β α n i = gaussJacobiLobattoNode α β n i.rev := by
          rw [gaussJacobiLobattoNode_eq_neg_rev hα hβ n i.rev, Fin.rev_rev]
        rw [eval_comp, eval_neg, eval_X, hnode]
        by_cases hij : i = j.rev
        · subst hij
          simp [Fin.rev_rev, Lagrange.eval_basis_self hinj (mem_univ j)]
        · have hij' : j ≠ i.rev := fun h ↦ hij (by rw [h, Fin.rev_rev])
          simp [hij, Lagrange.eval_basis_of_ne hij' (mem_univ i.rev)])
    rw [hinterp, Lagrange.interpolate_apply, Finset.sum_eq_single j.rev]
    · simp
    · intro i _ hi; simp [hi]
    · intro hj; exact absurd (mem_univ j.rev) hj
  simpa [P, eval_comp] using congrArg (eval x) hPeq

/-- Reflection symmetry of Gauss–Jacobi–Lobatto weights under `α ↔ β`:
`gaussJacobiLobattoWeight α β n j = gaussJacobiLobattoWeight β α n j.rev`. -/
theorem gaussJacobiLobattoWeight_eq_rev {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (j : Fin (n + 2)) :
    gaussJacobiLobattoWeight α β n j = gaussJacobiLobattoWeight β α n j.rev := by
  rw [gaussJacobiLobattoWeight_def, gaussJacobiLobattoWeight_def]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun x ↦ jacobiWeight α β x *
      (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).eval x)
    (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at hneg
  rw [← hneg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [jacobiWeight_neg, eval_lagrangeBasis_gaussJacobiLobattoNode_neg hα hβ n j x]

/-- Quadrature error of the `(n + 2)`-point Gauss–Jacobi–Lobatto rule on `[-1, 1]` relative to
`jacobiWeight α β`:
`e_n(f) = ∫_{-1}^1 w_{α, β}(t) f(t) dt - ∑ j, w_j f(t_j)`. -/
def gaussJacobiLobattoError (α β : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (-1 : ℝ)..1, jacobiWeight α β t * f t) -
    ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j)

/-- Definitional unfolding of `PaperLib.Polynomial.gaussJacobiLobattoError`. -/
theorem gaussJacobiLobattoError_def (α β : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    gaussJacobiLobattoError α β n f =
      (∫ t in (-1 : ℝ)..1, jacobiWeight α β t * f t) -
        ∑ j : Fin (n + 2),
          gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j) :=
  (rfl)

/-- Zero-function specialization of `PaperLib.Polynomial.gaussJacobiLobattoError`. -/
@[simp, grind =]
theorem gaussJacobiLobattoError_zero (α β : ℝ) (n : ℕ) :
    gaussJacobiLobattoError α β n (fun _ ↦ 0) = 0 := by
  simp [gaussJacobiLobattoError_def]

/-- Additivity of the Gauss–Jacobi–Lobatto quadrature error for functions continuous on
`[-1, 1]`. -/
theorem gaussJacobiLobattoError_add {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    gaussJacobiLobattoError α β n (fun t ↦ f t + g t) =
      gaussJacobiLobattoError α β n f + gaussJacobiLobattoError α β n g := by
  have hif := intervalIntegrable_jacobiWeight_mul hα hβ hf
  have hig := intervalIntegrable_jacobiWeight_mul hα hβ hg
  simp only [gaussJacobiLobattoError_def, jacobiWeight_def] at *
  have hfun : (fun t ↦ (1 - t) ^ α * (1 + t) ^ β * (f t + g t)) =
      fun t ↦ (1 - t) ^ α * (1 + t) ^ β * f t + (1 - t) ^ α * (1 + t) ^ β * g t := by
    ext t; ring
  rw [hfun, intervalIntegral.integral_add hif hig]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- Negation of the integrand negates the Gauss–Jacobi–Lobatto quadrature error. -/
theorem gaussJacobiLobattoError_neg (α β : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    gaussJacobiLobattoError α β n (fun t ↦ -f t) = -gaussJacobiLobattoError α β n f := by
  simp only [gaussJacobiLobattoError_def, mul_neg, intervalIntegral.integral_neg,
    Finset.sum_neg_distrib]
  ring

/-- Subtractivity of the Gauss–Jacobi–Lobatto quadrature error for functions continuous on
`[-1, 1]`. -/
theorem gaussJacobiLobattoError_sub {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    gaussJacobiLobattoError α β n (fun t ↦ f t - g t) =
      gaussJacobiLobattoError α β n f - gaussJacobiLobattoError α β n g := by
  have h := gaussJacobiLobattoError_add hα hβ n hf hg.neg
  have hneg : gaussJacobiLobattoError α β n (-g) = -gaussJacobiLobattoError α β n g :=
    gaussJacobiLobattoError_neg α β n g
  dsimp only [Pi.neg_apply] at h
  simp_rw [sub_eq_add_neg]
  rw [h, hneg, ← sub_eq_add_neg]

/-- Scalar homogeneity of the Gauss–Jacobi–Lobatto quadrature error. -/
theorem gaussJacobiLobattoError_smul (α β : ℝ) (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    gaussJacobiLobattoError α β n (fun t ↦ c * f t) = c * gaussJacobiLobattoError α β n f := by
  simp only [gaussJacobiLobattoError_def]
  have hfun : (fun t ↦ jacobiWeight α β t * (c * f t)) =
      fun t ↦ c * (jacobiWeight α β t * f t) := by ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise agreement on `[-1, 1]` implies equality of Gauss–Jacobi–Lobatto quadrature errors. -/
theorem gaussJacobiLobattoError_congr {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {f g : ℝ → ℝ} (hfg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f t = g t) :
    gaussJacobiLobattoError α β n f = gaussJacobiLobattoError α β n g := by
  rw [gaussJacobiLobattoError_def, gaussJacobiLobattoError_def]
  congr 1
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [hfg t ht]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfg _ (gaussJacobiLobattoNode_mem_Icc hα hβ n j)]

private lemma one_sub_sq_mul_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - t ^ 2) * jacobiWeight α β t = jacobiWeight (α + 1) (β + 1) t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht1 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [jacobiWeight_def, jacobiWeight_def]
  rcases eq_or_lt_of_le h1t with h10 | h1pos
  · have ht_eq : t = 1 := by linarith
    subst ht_eq
    norm_num [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  · rcases eq_or_lt_of_le ht1 with h20 | h2pos
    · have ht_eq : t = -1 := by linarith
      subst ht_eq
      norm_num [Real.zero_rpow (by linarith : β + 1 ≠ 0)]
    · rw [Real.rpow_add h1pos, Real.rpow_add h2pos, Real.rpow_one, Real.rpow_one]
      ring

private lemma one_sub_mul_jacobiWeight {α : ℝ} (hα : -1 < α) (β : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - t) * jacobiWeight α β t = jacobiWeight (α + 1) β t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [jacobiWeight_def, jacobiWeight_def]
  rcases eq_or_lt_of_le h1t with h10 | h1pos
  · have ht_eq : t = 1 := by linarith
    subst ht_eq
    norm_num [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  · rw [Real.rpow_add h1pos, Real.rpow_one]; ring

/-- **Degree-`(2n + 1)` exactness of Gauss–Jacobi–Lobatto quadrature**: for `-1 < α`, `-1 < β`,
and every real polynomial `p` of degree at most `2 * n + 1`,
`∑ j, w_j p(t_j) = ∫_{-1}^1 w_{α, β}(x) p(x) dx`. -/
theorem sum_gaussJacobiLobattoWeight_mul_eval_eq_integral {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n + 1) :
    ∑ j : Fin (n + 2),
        gaussJacobiLobattoWeight α β n j * p.eval (gaussJacobiLobattoNode α β n j) =
      ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * p.eval x := by
  let P : ℝ[X] := jacobiPoly ℝ (α + 1) (β + 1) n
  let R : ℝ[X] := (1 - X ^ 2) * P
  have hPne : P ≠ 0 := jacobiPoly_ne_zero_of_gt_neg_one (by linarith) (β + 1) n
  have h1X2_ne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (eval (0 : ℝ)) h0; norm_num at hv
  have h1X2_deg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
    have hX2 : (X ^ 2 : ℝ[X]).natDegree = 2 := by simp
    have h1 : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by simp
    rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2 - 1) by ring, natDegree_neg,
      natDegree_sub_eq_left_of_natDegree_lt h1, hX2]
  have hRne : R ≠ 0 := mul_ne_zero h1X2_ne hPne
  have hRnatDeg : R.natDegree = n + 2 := by
    rw [natDegree_mul h1X2_ne hPne, h1X2_deg,
      natDegree_jacobiPoly_of_gt_neg_one (by linarith) (by linarith) n]
    omega
  have hRdeg : R.degree = ((n + 2 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hRne, hRnatDeg]
  let q : ℝ[X] := p / R
  let r : ℝ[X] := p % R
  have hp_div : R * q + r = p := EuclideanDomain.div_add_mod p R
  have hr_deg : r.degree < (n + 2 : ℕ) := by
    simpa [hRdeg] using degree_mod_lt p hRne
  have hq_deg : q.degree < (n : ℕ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hRq_eq : R * q = p - r := eq_sub_of_add_eq hp_div
      have hr_nat : r.natDegree < n + 2 := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [degree_eq_natDegree hr0] at hr_deg; exact_mod_cast hr_deg
      have hRq_nat : (R * q).natDegree ≤ 2 * n + 1 := by
        rw [hRq_eq]; exact (natDegree_sub_le p r).trans (max_le hp (by omega))
      rw [natDegree_mul hRne hq0, hRnatDeg] at hRq_nat
      rw [degree_eq_natDegree hq0]
      exact_mod_cast (by omega : q.natDegree < n)
  have hRq_int : ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * (R * q).eval x = 0 := by
    have hcongr : ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * (R * q).eval x =
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) * q.eval x * P.eval x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hw := one_sub_sq_mul_jacobiWeight hα hβ hx
      simp only [R, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
      calc jacobiWeight α β x * ((1 - x ^ 2) * P.eval x * q.eval x)
          = ((1 - x ^ 2) * jacobiWeight α β x) * q.eval x * P.eval x := by ring
        _ = (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) * q.eval x * P.eval x := by
            rw [hw, jacobiWeight_def]
    rw [hcongr]
    exact integral_jacobiWeight_mul_poly_eq_zero (by linarith) (by linarith) n hq_deg
  have hinj : Set.InjOn (gaussJacobiLobattoNode α β n) (Finset.univ : Finset (Fin (n + 2))) :=
    (injective_gaussJacobiLobattoNode hα hβ n).injOn
  have hr_interp : r = ∑ j : Fin (n + 2),
      C (p.eval (gaussJacobiLobattoNode α β n j)) *
        Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j := by
    have hr_card : r.degree < #(Finset.univ : Finset (Fin (n + 2))) := by simpa using hr_deg
    rw [Lagrange.eq_interpolate_of_eval_eq
      (fun j ↦ p.eval (gaussJacobiLobattoNode α β n j)) hinj hr_card]
    · rfl
    · intro j _
      have hev := congrArg (eval (gaussJacobiLobattoNode α β n j)) hp_div
      have hRj : R.eval (gaussJacobiLobattoNode α β n j) = 0 :=
        eval_nodal_jacobiPoly_gaussJacobiLobattoNode hα hβ n j
      simp only [eval_add, eval_mul, hRj, zero_mul, zero_add] at hev
      exact hev
  have hsplit : (fun x ↦ jacobiWeight α β x * p.eval x) =
      fun x ↦ jacobiWeight α β x * (R * q).eval x + jacobiWeight α β x * r.eval x := by
    ext x; rw [← hp_div, eval_add, mul_add]
  have hintRq : IntervalIntegrable (fun x ↦ jacobiWeight α β x * (R * q).eval x) volume (-1) 1 :=
    by simpa [jacobiWeight_def, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul hα hβ (R * q).continuous.continuousOn
  have hintr : IntervalIntegrable (fun x ↦ jacobiWeight α β x * r.eval x) volume (-1) 1 :=
    by simpa [jacobiWeight_def, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul hα hβ r.continuous.continuousOn
  rw [hsplit, intervalIntegral.integral_add hintRq hintr, hRq_int, zero_add]
  have hr_fun : (fun x ↦ jacobiWeight α β x * r.eval x) =
      fun x ↦ ∑ j : Fin (n + 2), p.eval (gaussJacobiLobattoNode α β n j) *
        (jacobiWeight α β x *
          (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).eval x) := by
    ext x
    rw [hr_interp, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C]; ring
  rw [hr_fun, intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← gaussJacobiLobattoWeight_def, mul_comm]
  · intro j _
    have hLcont : ContinuousOn
        (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).eval (Set.Icc (-1) 1) :=
      (Lagrange.basis Finset.univ (gaussJacobiLobattoNode α β n) j).continuous.continuousOn
    simpa [jacobiWeight_def, mul_assoc] using
      (intervalIntegrable_jacobiWeight_mul hα hβ hLcont).const_mul _

/-- Vanishing of `gaussJacobiLobattoError α β n` on every polynomial of degree at most
`2 * n + 1`. -/
theorem gaussJacobiLobattoError_poly_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n + 1) :
    gaussJacobiLobattoError α β n (fun t ↦ p.eval t) = 0 := by
  rw [gaussJacobiLobattoError_def, sum_gaussJacobiLobattoWeight_mul_eval_eq_integral hα hβ n hp,
    sub_self]

/-- The sum of the `(n + 2)` Gauss–Jacobi–Lobatto quadrature weights equals `jacobiNormSq α β 0`.
-/
theorem sum_gaussJacobiLobattoWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j = jacobiNormSq α β 0 := by
  have h := sum_gaussJacobiLobattoWeight_mul_eval_eq_integral hα hβ n (p := 1) (by simp)
  simpa [jacobiNormSq_def, jacobiPoly_zero] using h

/-- The sum of the `(n + 2)` Gauss–Jacobi–Lobatto quadrature weights equals
`∫ t in (-1 : ℝ)..1, jacobiWeight α β t`. -/
theorem sum_gaussJacobiLobattoWeight_eq_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j =
      ∫ t in (-1 : ℝ)..1, jacobiWeight α β t := by
  have h := sum_gaussJacobiLobattoWeight_mul_eval_eq_integral hα hβ n (p := 1) (by simp)
  simpa using h

end WeightsAndExactness

section WeightRepresentationsAndAsymptotics

/-- Alternative integral representation of the left endpoint weight `w_0`:
`w_0 = (1 / 2) * ∫_{-1}^1 (P_n^{(α+1, β+1)}(t) / P_n^{(α+1, β+1)}(-1)) w_{α+1, β}(t) dt`. -/
theorem gaussJacobiLobattoWeight_zero_eq_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    gaussJacobiLobattoWeight α β n 0 =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
        ((jacobiPoly ℝ (α + 1) (β + 1) n).eval t /
          (jacobiPoly ℝ (α + 1) (β + 1) n).eval (-1)) * jacobiWeight (α + 1) β t := by
  let P : ℝ[X] := jacobiPoly ℝ (α + 1) (β + 1) n
  have hPneg_ne : P.eval (-1) ≠ 0 := by
    have hsign := eval_neg_one_jacobiPoly_sign (α + 1) (by linarith : -1 < β + 1) n
    intro h0
    change (jacobiPoly ℝ (α + 1) (β + 1) n).eval (-1) = 0 at h0
    rw [h0, mul_zero] at hsign
    exact lt_irrefl 0 hsign
  let Q : ℝ[X] := C (2 * P.eval (-1))⁻¹ * (1 - X) * P
  have hQdeg : Q.natDegree ≤ 2 * n + 1 := by
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hPdeg : P.natDegree ≤ n := natDegree_jacobiPoly_le ℝ (α + 1) (β + 1) n
    have h1 := (natDegree_C_mul_le (2 * P.eval (-1))⁻¹ (1 - X)).trans h1X
    exact natDegree_mul_le.trans (by omega)
  have hquad := sum_gaussJacobiLobattoWeight_mul_eval_eq_integral hα hβ n hQdeg
  have hQ0 : Q.eval (gaussJacobiLobattoNode α β n 0) = 1 := by
    rw [gaussJacobiLobattoNode_zero]
    simp only [Q, eval_mul, eval_C, eval_sub, eval_one, eval_X]
    field_simp [hPneg_ne]
    ring
  have hQ_else : ∀ j : Fin (n + 2), j ≠ 0 →
      Q.eval (gaussJacobiLobattoNode α β n j) = 0 := fun j hj ↦ by
    rcases Fin.eq_succ_of_ne_zero hj with ⟨m, rfl⟩
    induction m using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, gaussJacobiLobattoNode_last]
      simp [Q]
    | cast k =>
      have hk0 : P.eval (gaussJacobiLobattoNode α β n k.castSucc.succ) = 0 :=
        eval_jacobiPoly_gaussJacobiLobattoNode_interior hα hβ n k
      simp [Q, hk0]
  rw [Finset.sum_eq_single 0] at hquad
  · rw [hQ0, mul_one] at hquad
    rw [hquad, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hw := one_sub_mul_jacobiWeight hα β ht
    simp only [Q, eval_mul, eval_C, eval_sub, eval_one, eval_X]
    calc jacobiWeight α β t * ((2 * P.eval (-1))⁻¹ * (1 - t) * P.eval t)
        = (2 : ℝ)⁻¹ * (P.eval t / P.eval (-1) * ((1 - t) * jacobiWeight α β t)) := by ring
      _ = (1 / 2 : ℝ) * (P.eval t / P.eval (-1) * jacobiWeight (α + 1) β t) := by
          rw [hw, one_div]
  · intro j _ hj; rw [hQ_else j hj, mul_zero]
  · intro h0; exact absurd (mem_univ 0) h0

/-- Alternative integral representation of the right endpoint weight `w_{n + 1}`:
`w_{n + 1} = (1 / 2) * ∫_{-1}^1 (P_n^{(α+1, β+1)}(t) / P_n^{(α+1, β+1)}(1)) w_{α, β+1}(t) dt`. -/
theorem gaussJacobiLobattoWeight_last_eq_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
        ((jacobiPoly ℝ (α + 1) (β + 1) n).eval t /
          (jacobiPoly ℝ (α + 1) (β + 1) n).eval 1) * jacobiWeight α (β + 1) t := by
  have hrev : (Fin.last (n + 1)).rev = 0 := by ext; simp
  rw [gaussJacobiLobattoWeight_eq_rev hα hβ n (Fin.last (n + 1)), hrev,
    gaussJacobiLobattoWeight_zero_eq_integral hβ hα n]
  congr 1
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun t ↦ ((jacobiPoly ℝ (β + 1) (α + 1) n).eval t /
      (jacobiPoly ℝ (β + 1) (α + 1) n).eval (-1)) * jacobiWeight (β + 1) α t)
    (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at hneg
  rw [← hneg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [jacobiPoly_eval_neg ℝ (β + 1) (α + 1) n t,
    jacobiPoly_eval_neg ℝ (β + 1) (α + 1) n 1, jacobiWeight_neg]
  have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpow]

/-- Exact relation between interior Gauss–Jacobi–Lobatto weights for `(α, β)` and the `n`-point
Gauss–Jacobi weights for `(α + 1, β + 1)`:
`w_{k + 1} = λ_{n, k}^{(α + 1, β + 1)} / (1 - (x_{n, k}^{(α + 1, β + 1)})^2)`. -/
theorem gaussJacobiLobattoWeight_interior_eq_gaussJacobiWeight {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    gaussJacobiLobattoWeight α β n k.castSucc.succ =
      gaussJacobiWeight (α + 1) (β + 1) n k / (1 - jacobiZero (α + 1) (β + 1) n k ^ 2) := by
  let L : ℝ[X] := Lagrange.basis Finset.univ (jacobiZero (α + 1) (β + 1) n) k
  let Q : ℝ[X] := (1 - X ^ 2) * L
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  have hinj : Set.InjOn (jacobiZero (α + 1) (β + 1) n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hα1 hβ1 n).injective.injOn
  have hLdeg : L.natDegree ≤ n - 1 := by
    have hd := Lagrange.degree_basis hinj (mem_univ k)
    simp only [card_univ, Fintype.card_fin] at hd
    exact natDegree_le_of_degree_le hd.le
  have hQdeg : Q.natDegree ≤ 2 * n + 1 := by
    have hn : 0 < n := Fin.pos k
    have h1X2 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
      have hX2 : (X ^ 2 : ℝ[X]).natDegree = 2 := by simp
      have h1 : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by simp
      rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2 - 1) by ring, natDegree_neg,
        natDegree_sub_eq_left_of_natDegree_lt h1, hX2]
    exact natDegree_mul_le.trans (by omega)
  have hquad := sum_gaussJacobiLobattoWeight_mul_eval_eq_integral hα hβ n hQdeg
  have hQ_else : ∀ j : Fin (n + 2), j ≠ k.castSucc.succ →
      Q.eval (gaussJacobiLobattoNode α β n j) = 0 := fun j hj ↦ by
    induction j using Fin.cases with
    | zero => simp [Q]
    | succ m =>
      induction m using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, gaussJacobiLobattoNode_last]
        simp [Q]
      | cast i =>
        have hik : i ≠ k := fun h ↦ hj (by rw [h])
        rw [gaussJacobiLobattoNode_castSucc_succ, eval_mul]
        have hLi : L.eval (jacobiZero (α + 1) (β + 1) n i) = 0 :=
          Lagrange.eval_basis_of_ne hik.symm (mem_univ i)
        rw [hLi, mul_zero]
  have hQk : Q.eval (gaussJacobiLobattoNode α β n k.castSucc.succ) =
      1 - jacobiZero (α + 1) (β + 1) n k ^ 2 := by
    rw [gaussJacobiLobattoNode_castSucc_succ, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
      Lagrange.eval_basis_self hinj (mem_univ k), mul_one]
  rw [Finset.sum_eq_single k.castSucc.succ] at hquad
  · rw [hQk] at hquad
    have hint : ∫ x in (-1 : ℝ)..1, jacobiWeight α β x * Q.eval x =
        gaussJacobiWeight (α + 1) (β + 1) n k := by
      rw [gaussJacobiWeight_def]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hw := one_sub_sq_mul_jacobiWeight hα hβ hx
      simp only [Q, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
      calc jacobiWeight α β x * ((1 - x ^ 2) * L.eval x)
          = ((1 - x ^ 2) * jacobiWeight α β x) * L.eval x := by ring
        _ = jacobiWeight (α + 1) (β + 1) x * L.eval x := by rw [hw]
    have hx_mem := jacobiZero_mem_Ioo hα1 hβ1 n k
    have hden : 1 - jacobiZero (α + 1) (β + 1) n k ^ 2 ≠ 0 := by
      nlinarith [hx_mem.1, hx_mem.2]
    rw [hint] at hquad
    exact eq_div_of_mul_eq hden hquad
  · intro j _ hj; rw [hQ_else j hj, mul_zero]
  · intro hk; exact absurd (mem_univ _) hk

/-- Weighted `L²` basis representation of interior Gauss–Jacobi–Lobatto weights:
`w_{k + 1} = (∫_{-1}^1 w_{α+1, β+1}(x) ℓ_k(x)^2 dx) / (1 - (x_{n, k}^{(α+1, β+1)})^2)`. -/
theorem gaussJacobiLobattoWeight_interior_eq_integral_basis_sq {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    gaussJacobiLobattoWeight α β n k.castSucc.succ =
      (∫ x in (-1 : ℝ)..1, jacobiWeight (α + 1) (β + 1) x *
        (Lagrange.basis Finset.univ (jacobiZero (α + 1) (β + 1) n) k).eval x ^ 2) /
          (1 - jacobiZero (α + 1) (β + 1) n k ^ 2) := by
  rw [gaussJacobiLobattoWeight_interior_eq_gaussJacobiWeight hα hβ n k,
    gaussJacobiWeight_eq_integral_basis_sq (by linarith) (by linarith) n k]

private lemma ringChoose_add_succ_ratio {a : ℝ} (ha : -1 < a) (m : ℕ) :
    Ring.choose (a + (m : ℝ)) m / Ring.choose (a + ((m + 1 : ℕ) : ℝ)) (m + 1) =
      ((m : ℝ) + 1) / ((m : ℝ) + a + 1) := by
  have h2 := Ring.choose_smul_choose (a + ((m + 1 : ℕ) : ℝ)) (show 1 ≤ m + 1 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at h2
  have hsub : a + ((m + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = a + (m : ℝ) := by push_cast; ring
  rw [hsub] at h2
  have hpos1 : 0 < Ring.choose (a + ((m + 1 : ℕ) : ℝ)) (m + 1) := by
    have hmul : (((m + 1)! : ℕ) : ℝ) * Ring.choose (a + ((m + 1 : ℕ) : ℝ)) (m + 1) =
        (ascPochhammer ℝ (m + 1)).eval (a + 1) := by
      have h' : (((m + 1)! : ℕ) : ℝ) * Ring.multichoose (a + 1) (m + 1) =
          (ascPochhammer ℕ (m + 1)).smeval (a + 1) := by
        simpa [nsmul_eq_mul] using
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer (a + 1) (m + 1)
      rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h'
      rw [show a + 1 + ((m + 1 : ℕ) : ℝ) - 1 = a + ((m + 1 : ℕ) : ℝ) by push_cast; ring] at h'
      exact h'
    have hpoch : 0 < (ascPochhammer ℝ (m + 1)).eval (a + 1) := by
      clear h2 hmul
      induction (m + 1) with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval]
        exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hfac : (0 : ℝ) < (((m + 1)! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact pos_of_mul_pos_right (hmul.symm ▸ hpoch) hfac.le
  have hden : (m : ℝ) + a + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have heq : (m : ℝ) + a + 1 = a + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [heq]
  have h2' : ((m : ℝ) + 1) * Ring.choose (a + ((m + 1 : ℕ) : ℝ)) (m + 1) =
      (a + ((m + 1 : ℕ) : ℝ)) * Ring.choose (a + (m : ℝ)) m := by
    exact_mod_cast h2
  rw [heq] at hden
  rw [div_eq_div_iff hpos1.ne' hden]
  linear_combination -h2'

/-- Recurrence step for the left endpoint Gauss–Jacobi–Lobatto weight:
`w_0(n + 1) = ((n + 1) * (n + α + 2) / ((n + β + 2) * (n + α + β + 3))) * w_0(n)`. -/
theorem gaussJacobiLobattoWeight_zero_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    gaussJacobiLobattoWeight α β (n + 1) 0 =
      (((n : ℝ) + 1) * ((n : ℝ) + α + 2) / (((n : ℝ) + β + 2) * ((n : ℝ) + α + β + 3))) *
        gaussJacobiLobattoWeight α β n 0 := by
  rw [gaussJacobiLobattoWeight_zero_eq_integral hα hβ (n + 1),
    gaussJacobiLobattoWeight_zero_eq_integral hα hβ n]
  have hshift := congrArg (fun p : ℝ[X] ↦
    ∫ t in (-1 : ℝ)..1, jacobiWeight (α + 1) β t * p.eval t)
    (jacobiPoly_param_shift_beta_cleared ℝ (α + 1) (β + 1) n)
  have hLHS0 : ∫ t in (-1 : ℝ)..1, jacobiWeight (α + 1) β t *
      (C (2 * ((n : ℝ) + 1) + (α + 1) + (β + 1)) *
        jacobiPoly ℝ (α + 1) (β + 1 - 1) (n + 1)).eval t = 0 := by
    have hfun : (fun t ↦ jacobiWeight (α + 1) β t *
        (C (2 * ((n : ℝ) + 1) + (α + 1) + (β + 1)) *
          jacobiPoly ℝ (α + 1) (β + 1 - 1) (n + 1)).eval t) =
        fun t ↦ (2 * ((n : ℝ) + 1) + (α + 1) + (β + 1)) *
          ((1 - t) ^ (α + 1) * (1 + t) ^ β * (1 : ℝ[X]).eval t *
            (jacobiPoly ℝ (α + 1) β (n + 1)).eval t) := by
      ext t
      simp only [eval_mul, eval_C, eval_one, jacobiWeight_def, add_sub_cancel_right]
      ring
    have hdeg1 : (1 : ℝ[X]).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_one]; exact_mod_cast Nat.succ_pos n
    rw [hfun, intervalIntegral.integral_const_mul,
      integral_jacobiWeight_mul_poly_eq_zero (by linarith) hβ (n + 1) (Q := 1) hdeg1, mul_zero]
  have hint1 : IntervalIntegrable (fun t ↦ jacobiWeight (α + 1) β t *
      (C ((n : ℝ) + 1 + (α + 1) + (β + 1)) *
        jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t) volume (-1) 1 := by
    simpa [jacobiWeight_def, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul (by linarith : -1 < α + 1) hβ
        (C ((n : ℝ) + 1 + (α + 1) + (β + 1)) *
          jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).continuous.continuousOn
  have hint2 : IntervalIntegrable (fun t ↦ jacobiWeight (α + 1) β t *
      (C ((n : ℝ) + 1 + (α + 1)) *
        jacobiPoly ℝ (α + 1) (β + 1) n).eval t) volume (-1) 1 := by
    simpa [jacobiWeight_def, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul (by linarith : -1 < α + 1) hβ
        (C ((n : ℝ) + 1 + (α + 1)) * jacobiPoly ℝ (α + 1) (β + 1) n).continuous.continuousOn
  have hRHS : ∫ t in (-1 : ℝ)..1, jacobiWeight (α + 1) β t *
      (C ((n : ℝ) + 1 + (α + 1) + (β + 1)) * jacobiPoly ℝ (α + 1) (β + 1) (n + 1) +
        C ((n : ℝ) + 1 + (α + 1)) * jacobiPoly ℝ (α + 1) (β + 1) n).eval t =
      ((n : ℝ) + α + β + 3) * (∫ t in (-1 : ℝ)..1,
          (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t * jacobiWeight (α + 1) β t) +
        ((n : ℝ) + α + 2) * (∫ t in (-1 : ℝ)..1,
          (jacobiPoly ℝ (α + 1) (β + 1) n).eval t * jacobiWeight (α + 1) β t) := by
    have hsplit : (fun t ↦ jacobiWeight (α + 1) β t *
        (C ((n : ℝ) + 1 + (α + 1) + (β + 1)) * jacobiPoly ℝ (α + 1) (β + 1) (n + 1) +
          C ((n : ℝ) + 1 + (α + 1)) * jacobiPoly ℝ (α + 1) (β + 1) n).eval t) =
        fun t ↦ jacobiWeight (α + 1) β t *
          (C ((n : ℝ) + 1 + (α + 1) + (β + 1)) * jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t +
          jacobiWeight (α + 1) β t *
            (C ((n : ℝ) + 1 + (α + 1)) * jacobiPoly ℝ (α + 1) (β + 1) n).eval t := by
      ext t; simp only [eval_add, mul_add]
    have hc1 : (fun t ↦ jacobiWeight (α + 1) β t *
        (C ((n : ℝ) + 1 + (α + 1) + (β + 1)) *
          jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t) =
        fun t ↦ ((n : ℝ) + α + β + 3) *
          ((jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t * jacobiWeight (α + 1) β t) := by
      ext t; simp only [eval_mul, eval_C]; ring
    have hc2 : (fun t ↦ jacobiWeight (α + 1) β t *
        (C ((n : ℝ) + 1 + (α + 1)) * jacobiPoly ℝ (α + 1) (β + 1) n).eval t) =
        fun t ↦ ((n : ℝ) + α + 2) *
          ((jacobiPoly ℝ (α + 1) (β + 1) n).eval t * jacobiWeight (α + 1) β t) := by
      ext t; simp only [eval_mul, eval_C]; ring
    rw [hsplit, intervalIntegral.integral_add hint1 hint2, hc1, hc2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hLHS0, hRHS] at hshift
  have hI_rel : ∫ t in (-1 : ℝ)..1,
      (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t * jacobiWeight (α + 1) β t =
      -(((n : ℝ) + α + 2) / ((n : ℝ) + α + β + 3)) *
        ∫ t in (-1 : ℝ)..1,
          (jacobiPoly ℝ (α + 1) (β + 1) n).eval t * jacobiWeight (α + 1) β t := by
    have hden : (n : ℝ) + α + β + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul : ((n : ℝ) + α + β + 3) * (∫ t in (-1 : ℝ)..1,
        (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t * jacobiWeight (α + 1) β t) =
        -((n : ℝ) + α + 2) * (∫ t in (-1 : ℝ)..1,
          (jacobiPoly ℝ (α + 1) (β + 1) n).eval t * jacobiWeight (α + 1) β t) := by
      linear_combination -hshift
    calc ∫ t in (-1 : ℝ)..1,
          (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t * jacobiWeight (α + 1) β t
        = (((n : ℝ) + α + β + 3) * (∫ t in (-1 : ℝ)..1,
            (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t * jacobiWeight (α + 1) β t)) /
            ((n : ℝ) + α + β + 3) := by field_simp [hden]
      _ = (-((n : ℝ) + α + 2) * (∫ t in (-1 : ℝ)..1,
            (jacobiPoly ℝ (α + 1) (β + 1) n).eval t * jacobiWeight (α + 1) β t)) /
            ((n : ℝ) + α + β + 3) := by rw [hmul]
      _ = -(((n : ℝ) + α + 2) / ((n : ℝ) + α + β + 3)) *
            ∫ t in (-1 : ℝ)..1,
              (jacobiPoly ℝ (α + 1) (β + 1) n).eval t * jacobiWeight (α + 1) β t := by ring
  have hI1 : ∫ t in (-1 : ℝ)..1,
      ((jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t /
        (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval (-1)) * jacobiWeight (α + 1) β t =
      ((jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval (-1))⁻¹ *
        ∫ t in (-1 : ℝ)..1,
          (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval t * jacobiWeight (α + 1) β t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hI0 : ∫ t in (-1 : ℝ)..1,
      ((jacobiPoly ℝ (α + 1) (β + 1) n).eval t /
        (jacobiPoly ℝ (α + 1) (β + 1) n).eval (-1)) * jacobiWeight (α + 1) β t =
      ((jacobiPoly ℝ (α + 1) (β + 1) n).eval (-1))⁻¹ *
        ∫ t in (-1 : ℝ)..1,
          (jacobiPoly ℝ (α + 1) (β + 1) n).eval t * jacobiWeight (α + 1) β t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hP0_ne : (jacobiPoly ℝ (α + 1) (β + 1) n).eval (-1) ≠ 0 := by
    have hs := eval_neg_one_jacobiPoly_sign (α + 1) (by linarith : -1 < β + 1) n
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have hP1_ne : (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval (-1) ≠ 0 := by
    have hs := eval_neg_one_jacobiPoly_sign (α + 1) (by linarith : -1 < β + 1) (n + 1)
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have hP_ratio : (jacobiPoly ℝ (α + 1) (β + 1) n).eval (-1) /
      (jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval (-1) =
      -(((n : ℝ) + 1) / ((n : ℝ) + β + 2)) := by
    rw [eval_neg_one_jacobiPoly, eval_neg_one_jacobiPoly, pow_succ]
    have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hch := ringChoose_add_succ_ratio (by linarith : -1 < β + 1) n
    rw [show (n : ℝ) + (β + 1) + 1 = (n : ℝ) + β + 2 by ring] at hch
    calc ((-1 : ℝ) ^ n * Ring.choose (β + 1 + (n : ℝ)) n) /
          ((-1 : ℝ) ^ n * -1 * Ring.choose (β + 1 + ((n + 1 : ℕ) : ℝ)) (n + 1))
        = -(Ring.choose (β + 1 + (n : ℝ)) n /
            Ring.choose (β + 1 + ((n + 1 : ℕ) : ℝ)) (n + 1)) := by
          field_simp [hpow]
      _ = -(((n : ℝ) + 1) / ((n : ℝ) + β + 2)) := by rw [hch]
  rw [hI1, hI0, hI_rel]
  have hβ2 : (n : ℝ) + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hαβ3 : (n : ℝ) + α + β + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq_inv : ((jacobiPoly ℝ (α + 1) (β + 1) (n + 1)).eval (-1))⁻¹ =
      -(((n : ℝ) + 1) / ((n : ℝ) + β + 2)) *
        ((jacobiPoly ℝ (α + 1) (β + 1) n).eval (-1))⁻¹ := by
    rw [← hP_ratio]; field_simp [hP0_ne, hP1_ne]
  rw [heq_inv]
  field_simp [hβ2, hαβ3]

/-- **Closed-form Gamma formula for the left endpoint weight `w_0`**: for `-1 < α`, `-1 < β`, and
`n : ℕ`,
`w_0 = 2^(α + β + 1) * Γ(β + 1) * Γ(β + 2) * n! * Γ(n + α + 2) / (Γ(n + β + 2) * Γ(n + α + β + 3))`.
-/
theorem gaussJacobiLobattoWeight_zero_eq_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    gaussJacobiLobattoWeight α β n 0 =
      2 ^ (α + β + 1) * Real.Gamma (β + 1) * Real.Gamma (β + 2) * (n ! : ℝ) *
        Real.Gamma ((n : ℝ) + α + 2) /
        (Real.Gamma ((n : ℝ) + β + 2) * Real.Gamma ((n : ℝ) + α + β + 3)) := by
  induction n with
  | zero =>
    rw [gaussJacobiLobattoWeight_zero_eq_integral hα hβ 0]
    simp only [jacobiPoly_zero, eval_one, div_self one_ne_zero, one_mul, Nat.cast_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, zero_add]
    have hint : ∫ t in (-1 : ℝ)..1, jacobiWeight (α + 1) β t = jacobiNormSq (α + 1) β 0 := by
      simp [jacobiNormSq_def, jacobiPoly_zero]
    rw [hint, jacobiNormSq_zero_eq (by linarith) hβ, ProbabilityTheory.beta]
    have hΓβ2 : Real.Gamma (β + 2) = (β + 1) * Real.Gamma (β + 1) := by
      rw [show β + 2 = (β + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hΓα2 : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
      rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have h2 : (2 : ℝ) ^ (α + 1 + β + 1) = 2 * 2 ^ (α + β + 1) := by
      rw [show α + 1 + β + 1 = (α + β + 1) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
      ring
    have hΓβ1_ne : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓβ2_ne : Real.Gamma (β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓαβ3_ne : Real.Gamma (α + β + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [show α + 1 + 1 = α + 2 by ring, show α + 2 + (β + 1) = α + β + 3 by ring, h2]
    field_simp [hΓβ2_ne, hΓαβ3_ne]
  | succ m ih =>
    rw [gaussJacobiLobattoWeight_zero_succ hα hβ m, ih]
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hfac : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hΓα : Real.Gamma (((m + 1 : ℕ) : ℝ) + α + 2) =
        ((m : ℝ) + α + 2) * Real.Gamma ((m : ℝ) + α + 2) := by
      rw [show ((m + 1 : ℕ) : ℝ) + α + 2 = ((m : ℝ) + α + 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]
    have hΓβ : Real.Gamma (((m + 1 : ℕ) : ℝ) + β + 2) =
        ((m : ℝ) + β + 2) * Real.Gamma ((m : ℝ) + β + 2) := by
      rw [show ((m + 1 : ℕ) : ℝ) + β + 2 = ((m : ℝ) + β + 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]
    have hΓαβ : Real.Gamma (((m + 1 : ℕ) : ℝ) + α + β + 3) =
        ((m : ℝ) + α + β + 3) * Real.Gamma ((m : ℝ) + α + β + 3) := by
      rw [show ((m + 1 : ℕ) : ℝ) + α + β + 3 = ((m : ℝ) + α + β + 3) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]
    have hΓmβ_ne : Real.Gamma ((m : ℝ) + β + 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hΓmαβ_ne : Real.Gamma ((m : ℝ) + α + β + 3) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hβ2_ne : (m : ℝ) + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hαβ3_ne : (m : ℝ) + α + β + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hfac, hΓα, hΓβ, hΓαβ]
    field_simp [hΓmβ_ne, hΓmαβ_ne, hβ2_ne, hαβ3_ne]

/-- **Closed-form Gamma formula for the right endpoint weight `w_{n + 1}`**: for `-1 < α`,
`-1 < β`, and `n : ℕ`, `w_{n + 1}` equals
`2^(α + β + 1) * Γ(α + 1) * Γ(α + 2) * n! * Γ(n + β + 2) / (Γ(n + α + 2) * Γ(n + α + β + 3))`.
-/
theorem gaussJacobiLobattoWeight_last_eq_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) =
      2 ^ (α + β + 1) * Real.Gamma (α + 1) * Real.Gamma (α + 2) * (n ! : ℝ) *
        Real.Gamma ((n : ℝ) + β + 2) /
        (Real.Gamma ((n : ℝ) + α + 2) * Real.Gamma ((n : ℝ) + α + β + 3)) := by
  have hrev : (Fin.last (n + 1)).rev = 0 := by ext; simp
  rw [gaussJacobiLobattoWeight_eq_rev hα hβ n (Fin.last (n + 1)), hrev,
    gaussJacobiLobattoWeight_zero_eq_gamma hβ hα n, add_comm β α,
    show (n : ℝ) + β + α + 3 = (n : ℝ) + α + β + 3 by ring]

/-- **Strict positivity of all Gauss–Jacobi–Lobatto quadrature weights** for `-1 < α` and
`-1 < β`. -/
theorem gaussJacobiLobattoWeight_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (j : Fin (n + 2)) :
    0 < gaussJacobiLobattoWeight α β n j := by
  induction j using Fin.cases with
  | zero =>
    rw [gaussJacobiLobattoWeight_zero_eq_gamma hα hβ n]
    refine div_pos ?_ (mul_pos
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    refine mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
      (Nat.cast_pos.mpr n.factorial_pos))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  | succ m =>
    induction m using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, gaussJacobiLobattoWeight_last_eq_gamma hα hβ n]
      refine div_pos ?_ (mul_pos
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      refine mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
        (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))
        (Nat.cast_pos.mpr n.factorial_pos))
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    | cast k =>
      rw [gaussJacobiLobattoWeight_interior_eq_gaussJacobiWeight hα hβ n k]
      have hx := jacobiZero_mem_Ioo (by linarith : -1 < α + 1) (by linarith : -1 < β + 1) n k
      exact div_pos (gaussJacobiWeight_pos (by linarith) (by linarith) n k)
        (by nlinarith [hx.1, hx.2])

private lemma gaussJacobiLobattoWeight_zero_eq_shiftedGammaRatio {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) :
    gaussJacobiLobattoWeight α β n 0 =
      (2 ^ (α + β + 1) * Real.Gamma (β + 1) * Real.Gamma (β + 2)) *
        ((Real.shiftedGammaRatio (β + 2) 1 n)⁻¹ *
          (Real.shiftedGammaRatio (α + β + 3) (α + 2) n)⁻¹) := by
  rw [gaussJacobiLobattoWeight_zero_eq_gamma hα hβ n,
    ← Real.Gamma_nat_eq_factorial, Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def]
  have h1 : (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2 : (β + 2) + (n : ℝ) = (n : ℝ) + β + 2 := by ring
  have h3 : (α + 2) + (n : ℝ) = (n : ℝ) + α + 2 := by ring
  have h4 : (α + β + 3) + (n : ℝ) = (n : ℝ) + α + β + 3 := by ring
  rw [inv_div, inv_div, h1, h2, h3, h4]
  have hgam1 : Real.Gamma ((n : ℝ) + 1) = Real.Gamma ((n + 1 : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hgam1]
  ring_nf

/-- **Two-sided asymptotic bounds for the left endpoint weight `w_0`**:
for `-1 < α` and `-1 < β`, there exist constants `0 < c₁, c₂` independent of `n` such that
`c₁ * (n + 1) ^ (-(2 * β + 2)) ≤ w_0 ≤ c₂ * (n + 1) ^ (-(2 * β + 2))` for all `n : ℕ`. -/
theorem exists_pos_gaussJacobiLobattoWeight_zero_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (-(2 * β + 2)) ≤ gaussJacobiLobattoWeight α β n 0 ∧
        gaussJacobiLobattoWeight α β n 0 ≤ c₂ * ((n : ℝ) + 1) ^ (-(2 * β + 2)) := by
  obtain ⟨a₁, ha₁, hlo1⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio_nat (a := β + 2) (b := 1)
    zero_lt_one (by linarith)
  obtain ⟨A₁, hA₁, hhi1_real⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow (a := β + 2) (b := 1)
    zero_lt_one (by linarith)
  obtain ⟨a₂, ha₂, hlo2⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio_nat (a := α + β + 3)
    (b := α + 2) (by linarith) (by linarith)
  obtain ⟨A₂, hA₂, hhi2_real⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow (a := α + β + 3)
    (b := α + 2) (by linarith) (by linarith)
  set K : ℝ := 2 ^ (α + β + 1) * Real.Gamma (β + 1) * Real.Gamma (β + 2)
  have hK : 0 < K := mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨K * (A₁⁻¹ * A₂⁻¹), by positivity, K * (a₁⁻¹ * a₂⁻¹), by positivity, fun n ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_pow : ((n : ℝ) + 1) ^ (-(2 * β + 2)) =
      (((n : ℝ) + 1) ^ (β + 1))⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹ := by
    rw [← Real.rpow_neg hn1.le, ← Real.rpow_add hn1]
    congr 1; ring
  have hr1_pos : 0 < Real.shiftedGammaRatio (β + 2) 1 n :=
    Real.shiftedGammaRatio_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr2_pos : 0 < Real.shiftedGammaRatio (α + β + 3) (α + 2) n :=
    Real.shiftedGammaRatio_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hhi1 : Real.shiftedGammaRatio (β + 2) 1 n ≤ A₁ * ((n : ℝ) + 1) ^ (β + 1) := by
    simpa [show β + 2 - 1 = β + 1 by ring] using hhi1_real n (Nat.cast_nonneg n)
  have hhi2 : Real.shiftedGammaRatio (α + β + 3) (α + 2) n ≤ A₂ * ((n : ℝ) + 1) ^ (β + 1) := by
    simpa [show α + β + 3 - (α + 2) = β + 1 by ring] using hhi2_real n (Nat.cast_nonneg n)
  have hlo1' : a₁ * ((n : ℝ) + 1) ^ (β + 1) ≤ Real.shiftedGammaRatio (β + 2) 1 n := by
    simpa [show β + 2 - 1 = β + 1 by ring] using hlo1 n
  have hlo2' : a₂ * ((n : ℝ) + 1) ^ (β + 1) ≤ Real.shiftedGammaRatio (α + β + 3) (α + 2) n := by
    simpa [show α + β + 3 - (α + 2) = β + 1 by ring] using hlo2 n
  have hinv_lo1 : A₁⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹ ≤ (Real.shiftedGammaRatio (β + 2) 1 n)⁻¹ := by
    rw [mul_comm A₁⁻¹, ← mul_inv_rev]
    exact inv_anti₀ hr1_pos hhi1
  have hinv_lo2 : A₂⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹ ≤
      (Real.shiftedGammaRatio (α + β + 3) (α + 2) n)⁻¹ := by
    rw [mul_comm A₂⁻¹, ← mul_inv_rev]
    exact inv_anti₀ hr2_pos hhi2
  have hinv_hi1 : (Real.shiftedGammaRatio (β + 2) 1 n)⁻¹ ≤ a₁⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹ := by
    rw [mul_comm a₁⁻¹, ← mul_inv_rev]
    exact inv_anti₀ (mul_pos ha₁ (Real.rpow_pos_of_pos hn1 _)) hlo1'
  have hinv_hi2 : (Real.shiftedGammaRatio (α + β + 3) (α + 2) n)⁻¹ ≤
      a₂⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹ := by
    rw [mul_comm a₂⁻¹, ← mul_inv_rev]
    exact inv_anti₀ (mul_pos ha₂ (Real.rpow_pos_of_pos hn1 _)) hlo2'
  rw [gaussJacobiLobattoWeight_zero_eq_shiftedGammaRatio hα hβ n]
  change _ ≤ K * _ ∧ K * _ ≤ _
  constructor
  · calc K * (A₁⁻¹ * A₂⁻¹) * ((n : ℝ) + 1) ^ (-(2 * β + 2))
        = K * ((A₁⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹) *
            (A₂⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹)) := by rw [hinv_pow]; ring
      _ ≤ K * ((Real.shiftedGammaRatio (β + 2) 1 n)⁻¹ *
            (Real.shiftedGammaRatio (α + β + 3) (α + 2) n)⁻¹) := by
          gcongr
  · calc K * ((Real.shiftedGammaRatio (β + 2) 1 n)⁻¹ *
            (Real.shiftedGammaRatio (α + β + 3) (α + 2) n)⁻¹)
        ≤ K * ((a₁⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹) *
            (a₂⁻¹ * (((n : ℝ) + 1) ^ (β + 1))⁻¹)) := by
          gcongr
      _ = K * (a₁⁻¹ * a₂⁻¹) * ((n : ℝ) + 1) ^ (-(2 * β + 2)) := by rw [hinv_pow]; ring

/-- **Two-sided asymptotic bounds for the right endpoint weight `w_{n + 1}`**:
for `-1 < α` and `-1 < β`, there exist constants `0 < c₁, c₂` independent of `n` such that
`c₁ * (n + 1) ^ (-(2 * α + 2)) ≤ w_{n + 1} ≤ c₂ * (n + 1) ^ (-(2 * α + 2))` for all `n : ℕ`. -/
theorem exists_pos_gaussJacobiLobattoWeight_last_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (-(2 * α + 2)) ≤ gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ∧
        gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ≤
          c₂ * ((n : ℝ) + 1) ^ (-(2 * α + 2)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := exists_pos_gaussJacobiLobattoWeight_zero_bounds hβ hα
  refine ⟨c₁, hc₁, c₂, hc₂, fun n ↦ ?_⟩
  have hrev : (Fin.last (n + 1)).rev = 0 := by ext; simp
  simpa [gaussJacobiLobattoWeight_eq_rev hα hβ n (Fin.last (n + 1)), hrev] using hbd n

/-- `n ^ (-(2 * β + 2))` version of `exists_pos_gaussJacobiLobattoWeight_zero_bounds` for
`1 ≤ n`. -/
theorem exists_pos_gaussJacobiLobattoWeight_zero_bounds_of_pos {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ (-(2 * β + 2)) ≤ gaussJacobiLobattoWeight α β n 0 ∧
        gaussJacobiLobattoWeight α β n 0 ≤ c₂ * (n : ℝ) ^ (-(2 * β + 2)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := exists_pos_gaussJacobiLobattoWeight_zero_bounds hα hβ
  have hexp : -(2 * β + 2) < 0 := by linarith
  refine ⟨c₁ * 2 ^ (-(2 * β + 2)), by positivity, c₂, hc₂, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow_lo :
      2 ^ (-(2 * β + 2)) * (n : ℝ) ^ (-(2 * β + 2)) ≤ ((n : ℝ) + 1) ^ (-(2 * β + 2)) := by
    rw [← Real.mul_rpow (by norm_num) hn_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2n hexp.le
  have hpow_hi : ((n : ℝ) + 1) ^ (-(2 * β + 2)) ≤ (n : ℝ) ^ (-(2 * β + 2)) :=
    Real.rpow_le_rpow_of_nonpos hn_pos h1n hexp.le
  obtain ⟨hlo, hhi⟩ := hbd n
  exact ⟨(mul_le_mul_of_nonneg_left hpow_lo hc₁.le).trans hlo |>.trans_eq' (by ring),
    hhi.trans (mul_le_mul_of_nonneg_left hpow_hi hc₂.le)⟩

/-- `n ^ (-(2 * α + 2))` version of `exists_pos_gaussJacobiLobattoWeight_last_bounds` for
`1 ≤ n`. -/
theorem exists_pos_gaussJacobiLobattoWeight_last_bounds_of_pos {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ (-(2 * α + 2)) ≤ gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ∧
        gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ≤ c₂ * (n : ℝ) ^ (-(2 * α + 2)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := exists_pos_gaussJacobiLobattoWeight_last_bounds hα hβ
  have hexp : -(2 * α + 2) < 0 := by linarith
  refine ⟨c₁ * 2 ^ (-(2 * α + 2)), by positivity, c₂, hc₂, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow_lo :
      2 ^ (-(2 * α + 2)) * (n : ℝ) ^ (-(2 * α + 2)) ≤ ((n : ℝ) + 1) ^ (-(2 * α + 2)) := by
    rw [← Real.mul_rpow (by norm_num) hn_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2n hexp.le
  have hpow_hi : ((n : ℝ) + 1) ^ (-(2 * α + 2)) ≤ (n : ℝ) ^ (-(2 * α + 2)) :=
    Real.rpow_le_rpow_of_nonpos hn_pos h1n hexp.le
  obtain ⟨hlo, hhi⟩ := hbd n
  exact ⟨(mul_le_mul_of_nonneg_left hpow_lo hc₁.le).trans hlo |>.trans_eq' (by ring),
    hhi.trans (mul_le_mul_of_nonneg_left hpow_hi hc₂.le)⟩

end WeightRepresentationsAndAsymptotics

section ErrorEstimates

/-- Uniform-supremum bound for `gaussJacobiLobattoError`: if `f` is continuous on `[-1, 1]` and
`|f t| ≤ M` on `[-1, 1]`, then
`|e_n(f)| ≤ 2 * (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M`. -/
theorem abs_gaussJacobiLobattoError_le_of_bound {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ M) :
    |gaussJacobiLobattoError α β n f| ≤
      2 * (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M := by
  have hint_w : IntervalIntegrable (jacobiWeight α β) volume (-1) 1 := by
    have hfun : jacobiWeight α β = fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ β * (1 : ℝ) := by
      ext x; rw [jacobiWeight_def, mul_one]
    rw [hfun]
    exact intervalIntegrable_jacobiWeight_mul hα hβ continuousOn_const
  have hint_wf : IntervalIntegrable (fun t ↦ jacobiWeight α β t * f t) volume (-1) 1 := by
    simpa [jacobiWeight_def] using intervalIntegrable_jacobiWeight_mul hα hβ hf
  have h1 : |∫ t in (-1 : ℝ)..1, jacobiWeight α β t * f t| ≤
      (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M := by
    calc |∫ t in (-1 : ℝ)..1, jacobiWeight α β t * f t|
        ≤ ∫ t in (-1 : ℝ)..1, |jacobiWeight α β t * f t| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (-1 : ℝ)..1, jacobiWeight α β t * M := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint_wf.abs (hint_w.mul_const M)
            fun t ht ↦ ?_
          rw [abs_mul, abs_of_nonneg (jacobiWeight_nonneg α β ht)]
          exact mul_le_mul_of_nonneg_left (hM t ht) (jacobiWeight_nonneg α β ht)
      _ = (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M := intervalIntegral.integral_mul_const M _
  have h2 : |∑ j : Fin (n + 2),
      gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j)| ≤
      (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M := by
    calc |∑ j : Fin (n + 2),
            gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j)|
        ≤ ∑ j : Fin (n + 2),
            |gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (n + 2),
            gaussJacobiLobattoWeight α β n j * |f (gaussJacobiLobattoNode α β n j)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_pos (gaussJacobiLobattoWeight_pos hα hβ n j)]
      _ ≤ ∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j * M := by
          gcongr with j
          · exact (gaussJacobiLobattoWeight_pos hα hβ n j).le
          · exact hM _ (gaussJacobiLobattoNode_mem_Icc hα hβ n j)
      _ = (∑ j : Fin (n + 2), gaussJacobiLobattoWeight α β n j) * M := (Finset.sum_mul _ _ _).symm
      _ = (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M := by
          rw [sum_gaussJacobiLobattoWeight_eq_integral hα hβ n]
  rw [gaussJacobiLobattoError_def]
  calc |(∫ t in (-1 : ℝ)..1, jacobiWeight α β t * f t) -
          ∑ j : Fin (n + 2),
            gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j)|
      ≤ |∫ t in (-1 : ℝ)..1, jacobiWeight α β t * f t| +
          |∑ j : Fin (n + 2),
            gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j)| :=
        abs_sub _ _
    _ ≤ (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M +
          (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M := add_le_add h1 h2
    _ = 2 * (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) * M := by ring

/-- Polynomial comparison error bound for Gauss–Jacobi–Lobatto quadrature: for any `f` continuous
on `[-1, 1]` and any polynomial `P` of degree at most `2 * n + 1`,
`|e_n(f)| ≤ 2 * (∫ t in (-1 : ℝ)..1, w_{α, β}(t) dt) * sup_{t ∈ [-1, 1]} |f t - P.eval t|`. -/
theorem abs_gaussJacobiLobattoError_le_of_poly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * n + 1) :
    |gaussJacobiLobattoError α β n f| ≤
      2 * (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) *
        sSup ((fun t : ℝ ↦ |f t - P.eval t|) '' Set.Icc (-1 : ℝ) 1) := by
  have hsub : gaussJacobiLobattoError α β n f =
      gaussJacobiLobattoError α β n (fun t ↦ f t - P.eval t) := by
    rw [gaussJacobiLobattoError_sub hα hβ n hf P.continuous.continuousOn,
      gaussJacobiLobattoError_poly_eq_zero hα hβ n hP, sub_zero]
  have hcont : ContinuousOn (fun t : ℝ ↦ |f t - P.eval t|) (Set.Icc (-1) 1) :=
    (hf.sub P.continuous.continuousOn).abs
  have hbdd : BddAbove ((fun t : ℝ ↦ |f t - P.eval t|) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  rw [hsub]
  exact abs_gaussJacobiLobattoError_le_of_bound hα hβ n (hf.sub P.continuous.continuousOn)
    fun t ht ↦ le_csSup hbdd (Set.mem_image_of_mem _ ht)

/-- **Uniform-norm Gauss–Jacobi–Lobatto error estimate** for
`f : C(Set.Icc (-1 : ℝ) 1, ℝ)` extended constantly outside `[-1, 1]` via `Set.projIcc`:
`|e_n(f)| ≤ 2 * (∫ t in (-1 : ℝ)..1, w_{α, β}(t) dt) * E_{2n + 1}(f)_∞`. -/
theorem abs_gaussJacobiLobattoError_le_bestUniformError {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    |gaussJacobiLobattoError α β n (fun t ↦ f (Set.projIcc (-1) 1 (by norm_num) t))| ≤
      2 * (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) *
        Polynomial.bestUniformError (-1) 1 (2 * n + 1) f := by
  obtain ⟨P, hPdeg, hPerr⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (2 * n + 1) f
  have hPnat : P.natDegree ≤ 2 * n + 1 := natDegree_le_of_degree_le (mem_degreeLE.mp hPdeg)
  have hf_cont : Continuous (fun t : ℝ ↦ f (Set.projIcc (-1) 1 (by norm_num) t)) :=
    f.continuous.comp continuous_projIcc
  have hsub : gaussJacobiLobattoError α β n (fun t ↦ f (Set.projIcc (-1) 1 (by norm_num) t)) =
      gaussJacobiLobattoError α β n
        (fun t ↦ f (Set.projIcc (-1) 1 (by norm_num) t) - P.eval t) := by
    rw [gaussJacobiLobattoError_sub hα hβ n hf_cont.continuousOn P.continuous.continuousOn,
      gaussJacobiLobattoError_poly_eq_zero hα hβ n hPnat, sub_zero]
  rw [hsub, ← hPerr]
  exact abs_gaussJacobiLobattoError_le_of_bound hα hβ n
    (hf_cont.continuousOn.sub P.continuous.continuousOn) fun t ht ↦ by
      have hp : Set.projIcc (-1 : ℝ) 1 (by norm_num) t = ⟨t, ht⟩ :=
        Set.projIcc_of_mem (by norm_num) ht
      change |f (Set.projIcc (-1) 1 (by norm_num) t) - P.eval t| ≤
        ‖f - P.toContinuousMapOn (Set.Icc (-1) 1)‖
      rw [hp]
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (f - P.toContinuousMapOn (Set.Icc (-1) 1)) ⟨t, ht⟩

/-- **Uniform-norm Gauss–Jacobi–Lobatto error estimate** directly for any function
`f : ℝ → ℝ` satisfying `ContinuousOn f (Set.Icc (-1) 1)`. -/
theorem abs_gaussJacobiLobattoError_le_bestUniformError_of_continuousOn {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    |gaussJacobiLobattoError α β n f| ≤
      2 * (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) *
        Polynomial.bestUniformError (-1) 1 (2 * n + 1) ⟨fun t ↦ f t.val, hf.domRestrict⟩ := by
  let fMap : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.val, hf.domRestrict⟩
  have hcongr : gaussJacobiLobattoError α β n f =
      gaussJacobiLobattoError α β n (fun t ↦ fMap (Set.projIcc (-1) 1 (by norm_num) t)) :=
    gaussJacobiLobattoError_congr hα hβ n fun t ht ↦ by
      have hp : Set.projIcc (-1 : ℝ) 1 (by norm_num) t = ⟨t, ht⟩ :=
        Set.projIcc_of_mem (by norm_num) ht
      rw [hp]
      rfl
  rw [hcongr]
  exact abs_gaussJacobiLobattoError_le_bestUniformError hα hβ n fMap

end ErrorEstimates

section BenchmarksAndSharpness

/-- Concrete `n = 0`, Legendre `(0, 0)` Gauss–Jacobi–Lobatto nodes (trapezoidal rule on `[-1, 1]`):
`t_0 = -1`, `t_1 = 1`. -/
theorem gaussJacobiLobattoNode_legendre_zero :
    gaussJacobiLobattoNode 0 0 0 0 = -1 ∧ gaussJacobiLobattoNode 0 0 0 1 = 1 :=
  ⟨gaussJacobiLobattoNode_zero 0 0 0, gaussJacobiLobattoNode_last 0 0 0⟩

/-- Concrete `n = 0`, Legendre `(0, 0)` Gauss–Jacobi–Lobatto weights: `w_0 = 1` and `w_1 = 1`. -/
theorem gaussJacobiLobattoWeight_legendre_zero :
    gaussJacobiLobattoWeight 0 0 0 0 = 1 ∧ gaussJacobiLobattoWeight 0 0 0 1 = 1 := by
  constructor
  · rw [gaussJacobiLobattoWeight_zero_eq_gamma (by norm_num) (by norm_num) 0]
    norm_num [Real.Gamma_one, Real.Gamma_two, show (0 : ℝ) + 0 + 3 = 3 by norm_num,
      show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  · rw [show (1 : Fin 2) = Fin.last 1 by rfl,
      gaussJacobiLobattoWeight_last_eq_gamma (by norm_num) (by norm_num) 0]
    norm_num [Real.Gamma_one, Real.Gamma_two, show (0 : ℝ) + 0 + 3 = 3 by norm_num,
      show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

/-- Concrete `n = 1`, Legendre `(0, 0)` Gauss–Jacobi–Lobatto nodes (Simpson's rule on `[-1, 1]`):
`t_0 = -1`, `t_1 = 0`, `t_2 = 1`. -/
theorem gaussJacobiLobattoNode_legendre_one :
    gaussJacobiLobattoNode 0 0 1 0 = -1 ∧
      gaussJacobiLobattoNode 0 0 1 1 = 0 ∧
      gaussJacobiLobattoNode 0 0 1 2 = 1 := by
  refine ⟨gaussJacobiLobattoNode_zero 0 0 1, ?_, gaussJacobiLobattoNode_last 0 0 1⟩
  have hev := eval_jacobiPoly_gaussJacobiLobattoNode_interior (α := 0) (β := 0)
    (by norm_num) (by norm_num) 1 0
  rw [show (0 : ℝ) + 1 = 1 by norm_num, jacobiPoly_one] at hev
  simp only [eval_add, eval_mul, eval_C, eval_X] at hev
  change gaussJacobiLobattoNode 0 0 1 (0 : Fin 1).castSucc.succ = 0
  linarith

/-- Concrete `n = 1`, Legendre `(0, 0)` Gauss–Jacobi–Lobatto weights (Simpson's rule on `[-1, 1]`):
`w_0 = 1 / 3`, `w_1 = 4 / 3`, `w_2 = 1 / 3`. -/
theorem gaussJacobiLobattoWeight_legendre_one :
    gaussJacobiLobattoWeight 0 0 1 0 = 1 / 3 ∧
      gaussJacobiLobattoWeight 0 0 1 1 = 4 / 3 ∧
      gaussJacobiLobattoWeight 0 0 1 2 = 1 / 3 := by
  have hw0 : gaussJacobiLobattoWeight 0 0 1 0 = 1 / 3 := by
    rw [gaussJacobiLobattoWeight_zero_eq_gamma (by norm_num) (by norm_num) 1]
    norm_num [Real.Gamma_one, Real.Gamma_two, show (1 : ℝ) + 0 + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (1 : ℝ) + 0 + 0 + 3 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have hw2 : gaussJacobiLobattoWeight 0 0 1 2 = 1 / 3 := by
    rw [show (2 : Fin 3) = Fin.last 2 by rfl,
      gaussJacobiLobattoWeight_last_eq_gamma (by norm_num) (by norm_num) 1]
    norm_num [Real.Gamma_one, Real.Gamma_two, show (1 : ℝ) + 0 + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (1 : ℝ) + 0 + 0 + 3 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have hsum := sum_gaussJacobiLobattoWeight (α := 0) (β := 0) (by norm_num) (by norm_num) 1
  rw [Fin.sum_univ_three, hw0, hw2, jacobiNormSq_zero_zero] at hsum
  exact ⟨hw0, by linarith, hw2⟩

/-- Asymmetric `n = 0`, `(α, β) = (1, 0)` endpoint weights: `w_0 = 4 / 3` and `w_1 = 2 / 3`. -/
theorem gaussJacobiLobattoWeight_one_zero_zero :
    gaussJacobiLobattoWeight 1 0 0 0 = 4 / 3 ∧ gaussJacobiLobattoWeight 1 0 0 1 = 2 / 3 := by
  constructor
  · rw [gaussJacobiLobattoWeight_zero_eq_gamma (by norm_num) (by norm_num) 0]
    norm_num [Real.Gamma_one, Real.Gamma_two,
      show (0 : ℝ) + 1 + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (0 : ℝ) + 1 + 0 + 3 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  · rw [show (1 : Fin 2) = Fin.last 1 by rfl,
      gaussJacobiLobattoWeight_last_eq_gamma (by norm_num) (by norm_num) 0]
    norm_num [Real.Gamma_one, Real.Gamma_two,
      show (0 : ℝ) + 1 + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (0 : ℝ) + 1 + 0 + 3 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

/-- **Sharpness of degree-`(2n + 1)` exactness** for every `n : ℕ` and `-1 < α`, `-1 < β`:
the degree-`(2n + 2)` polynomial `(1 - X ^ 2) * (P_n^{(α + 1, β + 1)})^2` vanishes at every
Gauss–Jacobi–Lobatto node while its quadrature error equals `jacobiNormSq (α + 1) (β + 1) n > 0`.
-/
theorem gaussJacobiLobattoError_sharp {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    let p : ℝ[X] := (1 - X ^ 2) * jacobiPoly ℝ (α + 1) (β + 1) n ^ 2
    p.natDegree = 2 * n + 2 ∧
      gaussJacobiLobattoError α β n (fun t ↦ p.eval t) = jacobiNormSq (α + 1) (β + 1) n ∧
      gaussJacobiLobattoError α β n (fun t ↦ p.eval t) ≠ 0 := by
  intro p
  have hPne : jacobiPoly ℝ (α + 1) (β + 1) n ≠ 0 :=
    jacobiPoly_ne_zero_of_gt_neg_one (by linarith) (β + 1) n
  have h1X2_ne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (eval (0 : ℝ)) h0; norm_num at hv
  have h1X2_deg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
    have hX2 : (X ^ 2 : ℝ[X]).natDegree = 2 := by simp
    have h1 : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by simp
    rw [show (1 - X ^ 2 : ℝ[X]) = -(X ^ 2 - 1) by ring, natDegree_neg,
      natDegree_sub_eq_left_of_natDegree_lt h1, hX2]
  have hp_deg : p.natDegree = 2 * n + 2 := by
    dsimp only [p]
    rw [natDegree_mul h1X2_ne (pow_ne_zero 2 hPne), h1X2_deg, natDegree_pow,
      natDegree_jacobiPoly_of_gt_neg_one (by linarith) (by linarith) n]
    omega
  have hp_sum : ∑ j : Fin (n + 2),
      gaussJacobiLobattoWeight α β n j * p.eval (gaussJacobiLobattoNode α β n j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hr := eval_nodal_jacobiPoly_gaussJacobiLobattoNode hα hβ n j
      have hpe : p.eval (gaussJacobiLobattoNode α β n j) =
          ((1 - X ^ 2) * jacobiPoly ℝ (α + 1) (β + 1) n).eval
            (gaussJacobiLobattoNode α β n j) *
            (jacobiPoly ℝ (α + 1) (β + 1) n).eval (gaussJacobiLobattoNode α β n j) := by
        simp only [p, eval_mul, sq]; ring
      rw [hpe, hr, zero_mul, mul_zero]
  have hp_int : ∫ t in (-1 : ℝ)..1, jacobiWeight α β t * p.eval t =
      jacobiNormSq (α + 1) (β + 1) n := by
    rw [jacobiNormSq_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hw := one_sub_sq_mul_jacobiWeight hα hβ ht
    simp only [p, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    linear_combination ((jacobiPoly ℝ (α + 1) (β + 1) n).eval t ^ 2) * hw
  have herr : gaussJacobiLobattoError α β n (fun t ↦ p.eval t) =
      jacobiNormSq (α + 1) (β + 1) n := by
    rw [gaussJacobiLobattoError_def, hp_int, hp_sum, sub_zero]
  exact ⟨hp_deg, herr, herr ▸ jacobiNormSq_ne_zero (by linarith) (by linarith) n⟩

end BenchmarksAndSharpness

end PaperLib.Polynomial
